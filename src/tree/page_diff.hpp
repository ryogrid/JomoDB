// Page-image diffing for the physiological WAL (design 03
// section 2.2): the byte spans that turn one page image into
// another. Shared by the runtime write path (src/core/tx.cpp,
// which turns diffs into Update and CLR records) and by crash
// recovery (src/recovery/recovery.cpp, whose undo writes CLRs
// through the same mechanism).
#pragma once

#include <cstddef>
#include <cstdint>
#include <vector>

#include "storage/page.hpp"
#include "wal/log_record.hpp"

namespace jomodb {

// The byte spans in which `after` differs from `before`. Every
// span this writer produces is an equal-length overwrite (the
// before and after ranges have the same length): page edits
// never move bytes within the page image the WAL sees, they
// rewrite ranges in place. (The codec also admits length-
// changing spans; recovery applies both forms — see
// recovery.cpp's splice.) The page stamp field is first
// normalised to the before-image's stamp in both images: the
// stamp is written separately (it becomes the modifying
// record's LSN) and never appears inside a span, which is what
// lets redo apply spans to a page whose stamp has since moved
// on. Runs of differing bytes separated by at most kCoalesceGap
// unchanged bytes are merged into one span — page edits cluster
// (header fields, a slot, a cell), and each span costs a fixed
// 6-byte header in the record. If the span list would encode
// larger than a single whole-page span, it collapses to one:
// the whole page as a single span always satisfies the record
// size bound of 03 section 2.3.
inline std::vector<LogSpan> diff_page_spans(const PageImage& before,
                                            const PageImage& after_image) {
    constexpr std::size_t kCoalesceGap = 16;
    PageImage after = after_image;
    TreePage(after).set_page_lsn(TreePage::page_lsn_of(before));

    std::vector<LogSpan> spans;
    std::size_t i = 0;
    while (i < kPageSize) {
        if (after[i] == before[i]) {
            ++i;
            continue;
        }
        const std::size_t start = i;
        std::size_t last_diff = i;
        ++i;
        while (i < kPageSize) {
            if (after[i] != before[i]) {
                last_diff = i;
                ++i;
                continue;
            }
            if (i - last_diff > kCoalesceGap) break;
            ++i;
        }
        LogSpan span;
        span.offset = static_cast<std::uint16_t>(start);
        span.before.assign(before.begin() + start,
                           before.begin() + last_diff + 1);
        span.after.assign(after.begin() + start,
                          after.begin() + last_diff + 1);
        spans.push_back(std::move(span));
    }
    std::size_t encoded = 0;
    for (const LogSpan& span : spans) {
        encoded += 6 + span.before.size() + span.after.size();
    }
    if (encoded > 6 + 2 * kPageSize) {
        LogSpan whole;
        whole.offset = 0;
        whole.before.assign(before.begin(), before.end());
        whole.after.assign(after.begin(), after.end());
        return {std::move(whole)};
    }
    return spans;
}

}  // namespace jomodb
