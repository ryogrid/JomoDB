#include "buffer_pool.hpp"

#include <algorithm>
#include <cassert>
#include <system_error>
#include <utility>

namespace jomodb {

// ------------------------------------------------------------------
// PageGuard
// ------------------------------------------------------------------

PageGuard::PageGuard(BufferPool* pool, std::size_t frame, PageId page_id,
                     LatchMode mode)
    : pool_(pool), frame_(frame), page_id_(page_id) {
    // Deferred: the latch is taken by acquire() once the guard is
    // fully constructed, so a throwing lock acquisition cannot leak
    // the pin get_frame has already taken.
    if (mode == LatchMode::kRead) {
        read_lock_ = std::shared_lock<std::shared_mutex>(
            pool_->frames_[frame]->latch, std::defer_lock);
    } else {
        write_lock_ = std::unique_lock<std::shared_mutex>(
            pool_->frames_[frame]->latch, std::defer_lock);
    }
}

void PageGuard::acquire() {
    if (write_lock_.mutex() != nullptr) {
        write_lock_.lock();
    } else {
        read_lock_.lock();
    }
}

PageGuard::PageGuard(PageGuard&& other) noexcept
    : pool_(other.pool_),
      frame_(other.frame_),
      page_id_(other.page_id_),
      read_lock_(std::move(other.read_lock_)),
      write_lock_(std::move(other.write_lock_)),
      dirty_requested_(other.dirty_requested_) {
    other.pool_ = nullptr;
    other.dirty_requested_ = false;
}

PageGuard& PageGuard::operator=(PageGuard&& other) noexcept {
    if (this != &other) {
        release();
        pool_ = other.pool_;
        frame_ = other.frame_;
        page_id_ = other.page_id_;
        read_lock_ = std::move(other.read_lock_);
        write_lock_ = std::move(other.write_lock_);
        dirty_requested_ = other.dirty_requested_;
        other.pool_ = nullptr;
        other.dirty_requested_ = false;
    }
    return *this;
}

PageGuard::~PageGuard() { release(); }

void PageGuard::release() {
    if (pool_ == nullptr) return;
    BufferPool* pool = pool_;
    pool_ = nullptr;
    // Unlatch, then unpin (04 section 3); the dirty flag is applied
    // under the pool mutex together with the unpin.
    read_lock_ = std::shared_lock<std::shared_mutex>{};
    write_lock_ = std::unique_lock<std::shared_mutex>{};
    pool->unpin(frame_, dirty_requested_);
    dirty_requested_ = false;
}

std::span<std::byte, kPageSize> PageGuard::bytes() {
    assert(pool_ != nullptr);
    return pool_->frame_bytes(frame_);
}

std::span<const std::byte, kPageSize> PageGuard::bytes() const {
    assert(pool_ != nullptr);
    return pool_->frames_[frame_]->image;
}

// ------------------------------------------------------------------
// BufferPool
// ------------------------------------------------------------------

BufferPool::BufferPool(DiskManager& disk, std::size_t frame_count,
                       WalFlushHook wal_flush_hook)
    : disk_(disk),
      wal_flush_hook_(std::move(wal_flush_hook)),
      meta_(frame_count) {
    assert(frame_count >= 1);
    frames_.reserve(frame_count);
    for (std::size_t i = 0; i < frame_count; ++i) {
        frames_.push_back(std::make_unique<Frame>());
    }
}

std::optional<std::size_t> BufferPool::pick_victim_locked() {
    const std::size_t frame_count = frames_.size();
    // Two revolutions always suffice: the first clears every ref bit
    // it passes, so the second finds any unpinned frame (04
    // section 4). Ending the loop means every frame is pinned.
    for (std::size_t steps = 0; steps < 2 * frame_count; ++steps) {
        const std::size_t idx = clock_hand_;
        clock_hand_ = (clock_hand_ + 1) % frame_count;
        FrameMeta& meta = meta_[idx];
        if (meta.pin_count > 0) continue;  // in use; ref_bit untouched
        if (meta.ref_bit) {
            meta.ref_bit = false;  // second chance
            continue;
        }
        return idx;
    }
    return std::nullopt;
}

Result<void> BufferPool::write_back_frame(std::size_t frame) {
    PageId page_id;
    {
        std::lock_guard<std::mutex> lock(mutex_);
        page_id = *meta_[frame].page_id;
    }
    // The frame is read-latched during the write (04 section 5):
    // the copy, the WAL hook, the checksum seal and the disk write
    // all happen under the read latch, so no writer can change the
    // image mid-write.
    std::shared_lock<std::shared_mutex> read_lock(frames_[frame]->latch);
    PageImage copy = frames_[frame]->image;
    // WAL rule (04 section 5): flush the WAL up to the page's LSN
    // before the page itself is written. Phase 1's hook is a no-op.
    const Lsn lsn = TreePage(copy).page_lsn();
    if (wal_flush_hook_) {
        auto flushed = wal_flush_hook_(lsn);
        if (!flushed) return flushed;
    }
    TreePage(copy).seal_checksum();
    auto written = disk_.write_page(page_id, copy);
    if (!written) return written;
    {
        // The dirty flag is cleared under the pool mutex while the
        // read latch is still held (Phase 4 audit, finding F3):
        // the next writer can only acquire the write latch after
        // this latch is released, which is after the clear, so its
        // mark-dirty (applied at unpin) always lands after the
        // clear. Clearing after unlatching would race it — a
        // modification in between would be marked clean without
        // ever reaching the disk. Taking the pool mutex under the
        // latch is safe here: no path holds the pool mutex while
        // acquiring a latch (fetch pins under the mutex and
        // latches only after releasing it), so the order
        // latch -> pool mutex has no cycle.
        std::lock_guard<std::mutex> lock(mutex_);
        if (meta_[frame].page_id == page_id) meta_[frame].dirty = false;
    }
    read_lock.unlock();
    return Result<void>::ok();
}

void BufferPool::unpin(std::size_t frame, bool mark_dirty) {
    std::lock_guard<std::mutex> lock(mutex_);
    FrameMeta& meta = meta_[frame];
    if (mark_dirty) meta.dirty = true;
    assert(meta.pin_count > 0);
    meta.pin_count -= 1;
}

Result<PageGuard> BufferPool::fetch(PageId page_id, LatchMode mode) {
    return get_frame(page_id, mode, /*create=*/false);
}

Result<PageGuard> BufferPool::new_page(PageId page_id, LatchMode mode) {
    // The caller is about to overwrite the whole page; a read latch
    // would make that a data race by contract, so reject it here
    // instead of latching in the wrong mode.
    if (mode != LatchMode::kWrite) {
        return Result<PageGuard>::error(Error::InvalidArgument);
    }
    return get_frame(page_id, mode, /*create=*/true);
}

Result<PageGuard> BufferPool::get_frame(PageId page_id, LatchMode mode,
                                        bool create) {
    while (true) {
        std::size_t frame;
        {
            std::unique_lock<std::mutex> lock(mutex_);
            const auto it = page_table_.find(page_id);
            if (it != page_table_.end()) {
                frame = it->second;
                FrameMeta& meta = meta_[frame];
                if (meta.loading || meta.evicting) {
                    // Another fetch is loading this page (or evicting
                    // its frame's old page): wait, then start over —
                    // the frame may have been remapped meanwhile.
                    load_cv_.wait(lock, [&] {
                        return !meta_[frame].loading &&
                               !meta_[frame].evicting;
                    });
                    continue;
                }
                meta.pin_count += 1;
                meta.ref_bit = true;
                lock.unlock();
                PageGuard guard(this, frame, page_id, mode);
                try {
                    guard.acquire();
                } catch (const std::system_error&) {
                    // The pin above must not leak: detach the guard
                    // (its destructor then unpins nothing) and unpin
                    // here.
                    guard.pool_ = nullptr;
                    unpin(frame, /*mark_dirty=*/false);
                    return Result<PageGuard>::error(Error::Io);
                }
                if (create) {
                    // Defensive: new_page on an already-cached page
                    // (Phase 2 always passes a fresh PageId). Zero it
                    // under the write latch; the dirty flag goes
                    // through the guard, like any other write.
                    auto bytes = guard.bytes();
                    std::fill(bytes.begin(), bytes.end(), std::byte{0});
                    guard.mark_dirty();
                }
                return Result<PageGuard>::ok(std::move(guard));
            }

            // Miss: choose a victim and reserve it. The victim's old
            // page stays mapped while eviction is in progress, so a
            // concurrent fetch of that page waits on the evicting
            // flag instead of loading a second, stale copy (04
            // section 3). The new page is claimed in the page table
            // at the same moment, before the write-back: without
            // the claim, a concurrent miss for the same page would
            // take its own victim and load a second copy, and the
            // later remap would orphan the first frame — whose
            // guard is still handed out, so its caller's writes
            // would go to a frame the table no longer names and be
            // lost (Phase 4 audit, finding F1). A fetch of the new
            // page now finds the claim and waits on the same flags.
            const auto victim = pick_victim_locked();
            if (!victim) {
                return Result<PageGuard>::error(Error::BufferFull);
            }
            frame = *victim;
            FrameMeta& meta = meta_[frame];
            const std::optional<PageId> old_page = meta.page_id;
            const bool old_dirty = meta.dirty;
            meta.evicting = true;
            meta.pin_count = 1;
            page_table_[page_id] = frame;  // the claim
            lock.unlock();

            if (old_page && old_dirty) {
                auto written = write_back_frame(frame);
                if (!written) {
                    std::lock_guard<std::mutex> cleanup_lock(mutex_);
                    page_table_.erase(page_id);  // release the claim
                    meta_[frame].evicting = false;
                    meta_[frame].pin_count = 0;
                    load_cv_.notify_all();
                    return Result<PageGuard>::error(written.error(),
                                                    written.error_code());
                }
            }

            {
                std::lock_guard<std::mutex> remap_lock(mutex_);
                if (old_page) page_table_.erase(*old_page);
                page_table_[page_id] = frame;
                FrameMeta& m = meta_[frame];
                m.page_id = page_id;
                m.loading = true;
                m.evicting = false;
                m.dirty = false;
                m.ref_bit = false;
            }
        }

        // Eviction/loading path (no pool mutex held): fill the frame.
        Result<void> loaded = Result<void>::ok();
        if (create) {
            frames_[frame]->image.fill(std::byte{0});
        } else {
            auto read = disk_.read_page(page_id, frames_[frame]->image);
            if (!read) {
                loaded = read;
            } else if (!TreePage::verify_checksum(frames_[frame]->image)) {
                loaded = Result<void>::error(Error::Corrupt);
            }
        }
        {
            std::lock_guard<std::mutex> lock(mutex_);
            FrameMeta& meta = meta_[frame];
            meta.loading = false;
            if (loaded) {
                meta.ref_bit = true;
                if (create) meta.dirty = true;
            } else {
                page_table_.erase(page_id);
                meta.page_id = std::nullopt;
                meta.pin_count = 0;
            }
            load_cv_.notify_all();
        }
        if (!loaded) {
            return Result<PageGuard>::error(loaded.error(),
                                            loaded.error_code());
        }
        PageGuard guard(this, frame, page_id, mode);
        try {
            guard.acquire();
        } catch (const std::system_error&) {
            // Same pin-leak guard as the hit path: the frame stays
            // mapped and loaded; only the pin is dropped.
            guard.pool_ = nullptr;
            unpin(frame, /*mark_dirty=*/false);
            return Result<PageGuard>::error(Error::Io);
        }
        return Result<PageGuard>::ok(std::move(guard));
    }
}

Result<void> BufferPool::flush_all() {
    Result<void> first_error = Result<void>::ok();
    for (std::size_t frame = 0; frame < frames_.size(); ++frame) {
        bool pinned = false;
        {
            std::lock_guard<std::mutex> lock(mutex_);
            FrameMeta& meta = meta_[frame];
            // write_back_frame requires the frame pinned by the
            // caller, so pin it here. Frames being loaded or evicted
            // are skipped: their write-back (if any) is owned by the
            // fetch in progress, and pinning them could deadlock
            // against it.
            if (meta.page_id.has_value() && meta.dirty && !meta.loading &&
                !meta.evicting) {
                meta.pin_count += 1;
                pinned = true;
            }
        }
        if (!pinned) continue;
        auto written = write_back_frame(frame);
        if (!written && first_error) first_error = written;
        std::lock_guard<std::mutex> lock(mutex_);
        meta_[frame].pin_count -= 1;
    }
    return first_error;
}

}  // namespace jomodb
