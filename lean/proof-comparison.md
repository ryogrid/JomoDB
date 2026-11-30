# JomoDB 証明の2系統比較 — master 系統と openrouter-lene 系統

作成：2026-12-01。対象は `ryogrid/JomoDB` の Lean 証明の2つの系統である。

- **master 系統**：`master` ブランチ head `3e9f088c`（証明ラウンド1–8）
- **lene 系統**：`openrouter-lene` ブランチ head `a8bb86d3`（証明ラウンド1–25。コミット `1827f83` はこのブランチ上の「TODO-PROOF: risk 6 confirmed by Ryo (Theorem A adopted form)」）

両系統はラウンド3のコミット `ff9d003a` まで履歴を共有し、そこから独立に発展した。本書は、どちらが精緻（実装に忠実）か、証明を通すための仮定や条件の利用が少ないか、証明の戦略にどのような違いがあるかを評価する。

## 0. 前提：証明対象は同一である

- 実装ファイル（`lean/JomoDB/**`、`lean/Cli/Main.lean`、`lean/native/posix_io.c`、`lean/JomoDB.lean` の計18ファイル）は、分岐点・master head・lene head の3者で**バイト単位で一致**する（blob SHA で全数確認）。どちらの系統も証明のために実装を変更していない。
- モデル（`Proofs/Model.lean`）の操作意味論（`State`、`Step`、`SpecState`/`specStep`、ロック表、`recover`/`recoverRebuild`/`committedStateFrom`、`DurableStateOk` の定義本体）は両系統で同一である。両系統の `Model.lean` の差分は6 hunk のみで、文（statement）の変更は定理 B の採用に伴う1件だけである（§7）。
- 両系統とも、元の定理 A・定理 B の字義通りの主張は**偽**であることを反例で示し、採用形に置き換えている。両系統とも `sorry` なし、追加の公理なし、`native_decide` なしでカーネル検査を通る（lene 系統については本書作成時に実ビルドで再検証した）。

### 数値の対照（実測値）

| 項目 | master 系統 | lene 系統 |
|---|---|---|
| `lake build` | 緑、197 jobs | 緑、167 jobs |
| 公理監査 | 222 定理 | 260 エントリ（259 定理 ＋ 定義 `CodeRefinesModel` 1件） |
| 監査プロファイル | 188×[propext, Classical.choice, Quot.sound]、14×[propext, Quot.sound]、18×[propext]、2×公理なし | 199×[同・完全集合]、34×[propext, Quot.sound]、20×[propext]、7×公理なし |
| テストスイート | 1,281,142 checks / 0 failures | 1,281,142 checks / 0 failures（同一） |
| `Proofs/` の規模 | 40ファイル、39,346行 | 25ファイル、33,129行 |
| TODO-PROOF.md の未チェック | **3件** | **0件**（ただし一部は「分離により閉じた」もの。§6） |

監査件数が lene 系統に多いのは、定理の粒度が細かいことと、監査対象に定義1件を含むためであり、それ自体は証明の強さの差を意味しない。

## 1. 評価の要約

- **精緻さ（実装への忠実さ）：総合では master 系統が上。** 決め手は4点ある。(a) WAL 規則から `DurableStateOk` を導出する抽象系を実際に構築したこと（lene 系統は仮定として置く）。(b) 木不変条件を checker が検査する単一の述語のまま修理し、保存を内部 root の場合まで完結させたこと（lene 系統は述語が3層に分裂する）。(c) 定理 B の rebuild 目標を実装の定義どおり `committedStateFrom []` に置き、前提を増やさなかったこと。(d) 偽であった `SegConsistent` の置換物を証明経路に組み込み、定理の前提から消したこと。
- **仮定の少なさ：定理 A では lene 系統、定理 B と最終形では master 系統。** lene 系統の定理 A の前提（`ContentConsistent`、`BeginFresh`）は master 系統の前提（`NodupKeys`、トレース長の界）より弱く、必要な性質により近い。一方、lene 系統の定理 B は前提が5つあり、実装への適用形（最終形）は11項目を束ねた単一前提 `CodeRefinesModel` に依存する。master 系統の前提は分散しているが、各々に導出系・監査・反証が付随し、「何を仮定し、何を証明したか」の境界が項目ごとに検査できる。
- **戦略の違い：** master 系統は「モデルとコードのずれは、ずれを生む機構（WAL 規則、検証、不変条件）を抽象系として再構築し、その中で導出する」逐次解消型。lene 系統は「モデル定理を弱い前提で整えた後、コードとの対応を単一の refinement 仮定に集約する」集約型である。

以下、各論点の根拠を示す。

## 2. 定理 A（隔離性、ANSI REPEATABLE READ）の比較

### 2.1 反証

両系統とも、字義通りの定理 A を**重複キー初期内容による有限の反例**で反証した（質に差はない）。master 系統は初期内容 `[(#[1],#[5]), (#[1],#[9])]` に対する begin＋scan の2ステップ実行（`theoremA_false`）、lene 系統は同型の反例（`theoremA_literal_false`、Isolation.lean:2125）である。

tx-id の UInt64 ラップについては、反例には 2^64 ステップのトレースが必要で有限の反例項は原理的に作れない。扱いは異なる。

- master 系統：内容対応（content correspondence）がラップで崩れる仕組みを、IsolationContent.lean 冒頭に反証論証として prose で明示記録し、それをトレース長の界を置く理由とした（機械検査された `¬` 定理ではない）。
- lene 系統：ラップを `BeginFresh` 前提で回避し、記録は「2^64 回未満の begin では自動的に成り立つ」という注記に留まる（seed レベルのラップ反例 `txIdSeed_wrap_counterexample` は両系統が共有する初期の成果物）。

ラップが定理のどこを壊すかを特定したのは master 系統の扱いの方が精密である。ただし前提の設計自体は lene 系統が優る（次節）。

### 2.2 前提の比較

結論は両系統とも同一である（`NoDirtyReads init tr ∧ NoNonRepeatableReads tr`、ファントムを許す ANSI REPEATABLE READ）。前提は次のとおり。

| 前提 | master 系統（`theoremA_strongest_true`） | lene 系統（`TheoremAAdopted`、Isolation.lean:3520） |
|---|---|---|
| プラットフォーム仮定 | `PlatformMutexAtomicity` | `PlatformMutexAtomicity`（同一） |
| 初期内容 | `NodupKeys init`：キーのリストが `Nodup` | `ContentConsistent init`：`∀ e ∈ c, contentLookup c e.1 = some e.2` |
| tx-id 再利用の排除 | トレース長の界 `tr.length + 1 < 2^64` | `BeginFresh`：トレース中の各 `.begin tx` の到達状態で `tx` が未登録（`s.txs tx = none`） |

- `ContentConsistent` は `NodupKeys` より**厳密に弱い**。`NodupKeys` が重複を全面排除するのに対し、`ContentConsistent` が排除するのは「同じキーに異なる値」の重複だけで、同値の重複 `[(k,v),(k,v)]` は許す。反例を殺すのに必要なのは後者だけであり、lene 系統の前提の方が必要十分に近い。
- `BeginFresh` は長さ界より**弱く（許容的で）**、かつ意味論的に的確である。長さ界は begin 以外のラベルが多い長いトレースまで排除する十分条件だが、`BeginFresh` は「生きている incarnation の id を再利用しない」という、隔離性の証明が実際に消費する性質そのものである。2^64 回を超える begin を含むトレースでも、再利用がなければ満たされる。
- 実装がこれらを保証する根拠は両系統で同じ地位にある。id の割当ては逐次的（`Db.lean` の mutex 内 fetch-add、open 時の seed は `max meta.nextTxId (maxTxId + 1)`）で、再利用はラップ時に限る。つまり両系統の前提とも「現実的な begin 回数は 2^64 未満」という物理的範囲でのみ実装に裏付けられ、差は表現の精密さだけである。
- 読取り安定性については、master 系統は「任意の開始状態からの形は偽」であることを独立に反証し、`WriteSetHeld`（初期状態で真、全ステップで保存されるため最終定理の前提には現れない）形で証明した。lene 系統は同等の内容を不変条件束の内部に取り込む。実質は同等で、master 系統の方が「なぜ弱い形が必要か」が透明である。

**小結（定理 A）：前提の弱さ・的確さでは lene 系統が優る。** ただし差は実務上小さい。両系統の前提とも実装では構成上成り立ち、結論は同一である。

## 3. 定理 B（回復可能性）の比較

### 3.1 反証の網羅性

字義通りの定理 B への反証は、master 系統が網羅的である。

- master 系統は機械検査済みの反例を複数持つ：rebuild 節が任意の `init` に対して偽（空実行・非空 init）、recover の**リスト等号が順序だけで崩れる**こと（abort の undo が復元キーを再 cons するため。`init = []` の場合も含む）、到達可能な `DurableStateOk` がモデルの `Step.flushDb` の過近似により偽であること、そして実行 segment に対する `SegConsistent` の反証。
- lene 系統の `theoremB_not_holds`（RedoUndo.lean:453）は rebuild 節の反例**1件のみ**で、証人は master 系統の同反例と同一である。recover のリスト等号が崩れることは機械検査されておらず、両節の lookup 単位への書き換えは「Content は canonical でない」という prose の主張に依存している。`SegConsistent` の反証は lene 系統も実行レベルで持つので、その点は互角である。

### 3.2 主張形の比較

| 項目 | master 系統（採用後の `Model.TheoremB`） | lene 系統（`TheoremBAdoptedSegFirst`、SegConsistent.lean:1588） |
|---|---|---|
| recover の等号 | lookup 単位（キーごと） | lookup 単位（同一） |
| rebuild の目標 | `committedStateFrom [] recs` への**リスト等号** | `committedStateFrom init recs` への lookup 単位の等号 |
| 前提 | Execution、長さ界、`WellFormed`、`DurableStateOk` | Execution、`DurableStateOk`、`SegFirst`、`CheckpointStartOk`、`RebuildCoversInit` |

- rebuild 目標について：実装の D8(b) rebuild は空のファイルから再生するので、`[]` を起点とするのが定義そのものである。master 系統はそれに合わせ、しかもリスト等号のまま（lookup 単位に弱めずに）証明した。lene 系統は任意の `init` を目標に残す代わりに、前提 `RebuildCoversInit`（初期内容のうち空起点の fold と食い違うキーは、prefix 中のコミット済み更新で書き換えられていること）を買っている。同ファイル自身が認めるとおり、この前提は `init = []`（実装の場合）では自動的に成り立つ。つまり lene 系統は、実装では起きない一般性のために前提を1つ余分に払っている。
- `CheckpointStartOk` は lene 系統が追加した前提で、「checkpoint 時点の内容 `S` は durable な DB 内容とは別物である」という区別に基づく。この区別自体は概念的に正確である。master 系統は同じ内容を `DurableStateOk` の条項1（checkpoint アンカー）と、その導出系の checkpoint ステップ（全 tx の静止＋全書戻し）で担い、独立の前提にはしていない。

### 3.3 `SegConsistent` の扱い（前提の削減）

元の `SegConsistent`（segment 中の全 Update レコードの before-image が、全レコードを適用した進化内容と一致すること）は、実行 segment に対して偽である（rollback を挟むと2番目の更新の実 before-image が `none` になるのに、進化内容は旧値を保持する）。両系統ともこの反証に到達し、置換を用意した。

- lene 系統は `SegFirst`（各キーについて segment 中**最初の** Update の before-image のみ正しいこと）を定義し、これが真に弱いこと（`segConsistent_imp_segFirst`）と、モデル WAL の suffix については実行から**導出できる**こと（`segFirst_of_execution`、静止状態から）を証明した。これは本物の前提削減である。ただし、採用形の定理が実際に消費するのは durable なバイト列を checkpoint の replay 開始位置で切った segment に対する `SegFirst` であり、そちらは導出されておらず、前提として残る（後述の `CodeRefinesModel` の一項目にもなる）。
- master 系統は置換物を `WalInv` 不変条件パッケージの `Honest` 項目として実行から導出し、定理 B の証明経路そのものに組み込んだため、segment 条件は前提に一切現れない。

**小結（定理 B）：master 系統の方が前提が少なく、主張も実装に忠実である**（rebuild のリスト等号と `[]` 起点）。lene 系統の `SegFirst` への弱化と導出可能性の特定は優れた部分成果だが、最終形では前提に残っている。

## 4. ドリフトポイント別：モデルと実装のずれの扱い

### 4.1 `Step.flushDb` と WAL 規則 → `DurableStateOk`（最大の差）

モデルの `Step.flushDb` は内容を無条件に durable へコピーするが、実装は WAL 規則を強制する（`Db.lean` が `log.flushUpTo` を書戻し hook として設定し、`BufferPool.lean:168` がページ書出しの前に `walFlushHook (pageLsn)` を呼ぶ）。このずれの扱いが両系統で最も大きく異なる。

- master 系統：`DurableStateOk` は定理 B の前提として残す一方、実装水準の抽象書戻し系（`WbReach`／`WbReach2`）を構築して**導出**した。書戻しステップの側条件は「キーへの全 Update が flushed prefix 内にあること」で、これは WAL 規則そのものの写しである。拡張系では tx の書込み・commit・abort・checkpoint（静止条件付き）まで含み、条項1も checkpoint 前 prefix のコミット済み状態をアンカーとする本物の形で証明した。残るのは「実際の IO 実行がこの抽象ステップに従う」という prose レベルの対応ほか、名前付きの残差4点である。
- lene 系統：導出はない。`DurableStateOk` は refinement 前提 `CodeRefinesModel` の `durableOk` フィールドとして、他の10項目と一緒に仮定される。`WalBridge`／`WalAnalysis` は decode 側の橋（canonical なレコード列のバイト像を decode すると元に戻ること）を証明するが、WAL 規則から `DurableStateOk` への含意はどこにもない。

判定：master 系統は「仮定を、規則を実質として含む系の中で定理に変えた」。lene 系統は「仮定を1個にまとめた」だけであり、束ねたことで項目ごとの検証可能性も下がっている。

### 4.2 `analyzeWal` の IO ループと純粋 fold

- lene 系統の `WalAnalysis` はループの純粋骨格の写し取りが細かい。レコードと `totalLength` と残余を保持する decode ステップ、5つのループ変数の転写、HashMap を membership（contains）同値で抽象化する明示的な扱い、IO エラー分岐がモデル外であること等の GAP の列挙がある。
- master 系統の `AnalysisTie` は純粋 fold `analyzeFold` を定義し、その5出力を Stage 5 の特徴付けと等しいと証明して、モデルの `decodeValidPrefix` に直接結線した。残差は「IO ループが fold を実行する」という1点に絞って明記される。
- ただし lene 系統のこの成果も、最終形では `CodeRefinesModel` の `wal_decode`／`replayStart_eq` フィールドとして仮定に再吸収される。

判定：粒度は lene 系統、残差の小ささの明示は master 系統で、実質は互角。

### 4.3 木（B-link tree）と不変条件

両系統とも、元の `TreeInv` には同じ2つの欠陥があることを見つけた。(1) `i3_link` が右リンク先に source の routed high の継承を要求するが、checker はそれを検査しておらず、実際の split 後の木では成り立たない。(2) 内部ページの separator キーが自ページの routed range 内にあることを言う項目がなく、葉チェーンのソート済み性が偽になる反例がある。修正の方向（`i3_link` の存在量化、separator 範囲の追加）も両系統で同一である。違いは修正の置き方にある。

- master 系統：`TreeInv` **本体を修理**した（存在量化版 `i3_link` と新項目 `i2_sep_range` を取り込み）。保存定理はこの単一の修理済み不変条件に対して証明され、split の post、root split の leaf 側・internal 側の両ケースまで完結した。葉チェーンのソート済み性も追加前提なしでこの不変条件から出る。
- lene 系統：元の `TreeInv` はそのまま残し、横に層を追加した。保存用に `i3_link` を弱めた複写 `TreeInvW`（ただし `i2_sep_range` は持たない）、範囲条件は別述語 `PageRanges` のまま統合されず、ソート済み性は「元の `TreeInv` ＋ `PageRanges`」を前提に証明される。root split の保存は leaf ケースのみで、internal root は gap として記録されている。split post の保存も `UniqueRoutes` 等の名前付き追加仮説を伴う。なお反例証拠の具体性（6ページのカーネル検査済み witness 等）は lene 系統が丁寧である。

判定：checker が検査するのは単一の不変条件であり、それを修理して保存まで完結させた master 系統が忠実である。lene 系統は「保存できない元の述語＋弱めた述語＋別置きの範囲条件」の3層に分裂し、弱めた述語は separator 範囲の保証を欠く。

IO な `Tree` 操作（`Tree.put`/`erase`、`partial def` の `locateLoop`）と抽象木の接続は、**両系統とも証明していない**。純粋な `leafLowerBound` の特徴付けは両系統とも実装関数自体について証明済みで同等である。違いは未証明部分の残し方で、master 系統は候補となる主張の形（`locateLoop_spec`、`tree_ops_model`）を正確な命題として書き出し、欠けている部品（Tree 操作に対する IO refinement 関係が存在しないこと）を特定して開いたままにする。lene 系統はそれらを `CodeRefinesModel` の `exec` 項目の中に名前なしで含める（§6）。

### 4.4 scan のラッチ結合とロック規律

`PlatformMutexAtomicity` の定義は両系統で同一であり、scan の copy-out 時の per-key S ロック取得や葉ラッチ保持中のコピーを証明した系統はどちらにもない（プラットフォーム仮定の内側にある）。

- master 系統：モデル水準で scan の完了点順序（`scanOk_no_other_writer` 等）を定理化し、原子的な `Step.scanOk` が健全な抽象である理由を残した。ラッチ結合自体はコード水準の規律として記録。
- lene 系統：`TxDiscipline` が per-tx ライフサイクルを28コンストラクタの純粋抽象として写し、`LockFacts` が stripe 状態機械を証明するなど、コード写像（CODE MAP）の粒度が細かい。ただし IO 実行への transfer は refinement 義務と明記され、最終的には `CodeRefinesModel` に吸収される。

判定：互角。証明可能な部分を定理化した分だけ master 系統が僅かに上。

## 5. 主張の弱体化の監査（まとめ表）

「弱体化」が実装の実際の振る舞いに一致する（＝真の性質である）かどうかを基準に、主な弱体化・前提を並べる。

| 項目 | master 系統 | lene 系統 | 判定 |
|---|---|---|---|
| A：初期内容の前提 | `NodupKeys`（重複を全面排除） | `ContentConsistent`（異なる値の重複のみ排除） | lene が弱い（仮定が少ない）。実装は両方を満たす |
| A：id 再利用の前提 | トレース長の界（十分条件） | `BeginFresh`（必要な性質そのもの） | lene が弱く的確 |
| A：読取り安定性 | 任意開始形を反証し `WriteSetHeld` 形で証明（前提には現れない） | 不変条件束の内部に取り込み | 実質同等。透明性は master |
| B：recover 等号 | lookup 単位（リスト等号は反証済み） | lookup 単位 | 両者とも実装に一致 |
| B：rebuild 目標 | `committedStateFrom []`、リスト等号、前提追加なし | `committedStateFrom init`、lookup 単位、`RebuildCoversInit` が前提 | master が実装の定義に忠実 |
| B：segment 条件 | `Honest` を実行から導出し前提から除去 | `SegFirst` に弱化し導出も示すが、採用形では前提に残る | master が仮定が少ない |
| B：checkpoint | `DurableStateOk` 条項1と導出系で担う | `CheckpointStartOk` を独立前提に追加 | 区別は正確だが前提は lene が1つ多い |
| B：その他の前提 | `WellFormed`（形式核の証明＋全 append site 監査付き）、長さ界 | なし（代わりに上の3前提） | 前提の総数と付随物の差は §3.2 のとおり |
| 木不変条件 | 修理済みの単一 `TreeInv` | `TreeInvW`＋別置き `PageRanges` | master（§4.3） |
| refinement の束ね | なし（残差は項目ごとに名前付き） | `CodeRefinesModel` 1個に11項目 | 透明性は master（§6） |

## 6. refinement 層と残存項目 — 最大の戦略差

どちらの系統も、「実際の IO 実行がモデルのステップに従う」こと自体は証明していない。Lean core には `IO` の形式意味論がないため、これは原理的に定理にできない部分を含む。差は、その事実をどう置くかにある。

- **master 系統**は残差を項目ごとに名前付きで残す。TODO-PROOF.md の未チェックは3件（Stage 0 の refinement 論証そのもの、Stage 2 項目6(c)、Cluster D）で、いずれも同じ1つの欠落（Tree 操作に対する IO refinement 関係の不在、`partial def` から等式補題が得られないこと）に立つ。各残差には導出系・監査・反証が付随し、証明済み／未証明の境界が項目ごとに検査できる。
- **lene 系統**は残差を `Proofs/Refinement.lean` の `CodeRefinesModel` に集約する。これは `CodeRunRefines` の11フィールド（trace がモデル実行であること、`DurableStateOk`、DB 内容がモデルの durable 内容と一致すること、WAL バイト列がモデルの durable WAL のバイト像と一致すること、decode の橋、`ContentConsistent`、`BeginFresh`、`SegFirst`、`CheckpointStartOk`、`RebuildCoversInit`、replay 開始位置の一致）の連言を、全てのコード実行について主張する単一の前提である。公理ではなく `def` であり、消費するのは `theoremA_of_refinement`／`theoremB_of_refinement` の2定理だけである。TODO の全チェックは、この前提への「分離（isolation）により閉じた」と明記して閉じられている。
  - この置き方の長所：前提が1箇所に名前付きで集まり、最終形の主張（実装の実行についての定理 A・B）が短く書ける。IO 意味論の欠如という、プラットフォーム性を持つ部分については正当な方法である。
  - 短所：束ねられた11項目の中には、プラットフォーム性とは言えない実装規律（`DurableStateOk`、`SegFirst` の durable 区間の instance、証明書類）が含まれ、それらは原理的には導出の対象である（master 系統はその一部を実際に導出した）。束ねることで項目ごとの検証可能性と、「どこまで証明できたか」の粒度は下がる。
  - 記録上の小さな残件：Cluster F の `treeInv_singleton` の再述署名は、lene 系統の TODO で "pending confirmation" とされたまま確認の記録がない（定理自体は証明済みで、master 系統も同じ再述に到達している）。

## 7. 戦略の違い（構造面）

- **主張の置き場所**：master 系統は定理 B の採用形を `Model.lean` 本体に書き込んだ（元の字義形は反例モジュールに原文保存）。定理 A は原文を保持し、最強形を別定理として併記した。lene 系統は `Model.lean` を分岐後一切変更せず、反証と採用形（`TheoremBAdopted`／`TheoremBAdoptedSegFirst`／`TheoremAAdopted`）を別モジュールに置く。lene 系統の方式は「元の主張と採用形が常に対照できる」明快さがあり、master 系統の方式は「モデルの正本が常に現在の採用形である」一貫性がある。
- **モジュール構成と粒度**：master 系統は少数モジュールに大きな定理を置く構成（40ファイル）。lene 系統は機能別モジュール（`Isolation`、`TreeChain`、`SegConsistent`、`WalAnalysis` 等、25ファイル）に分け、ラウンドを細かく刻む（25ラウンド）。監査件数の差（222 対 259）は主にこの粒度の差である。
- **弱化の設計 vs 前提の除去**：lene 系統は前提を意味論的に最小化する設計に優れる（`ContentConsistent`、`BeginFresh`、`SegFirst`）。master 系統は前提を導出に置き換えて消すことに優れる（`DurableStateOk` の抽象系導出、`Honest` による segment 条件の除去、`WellFormed` の形式核）。lene 系統の弱い前提は、将来 master 系統の証明に取り込む価値がある独立した成果である。
- **記録の哲学**：master 系統は未完を未完として残す（未チェック3件）。lene 系統は分離して閉じる（未チェック0件）。どちらの TODO も方法を明記しており、隠蔽と呼べるものはないが、読み手が「証明済みの範囲」を誤解しにくいのは master 系統の記録である。なお lene 系統は、非専門家向けの日本語アブストラクト（`lean/PROOF_ABSTRACT_JA.md`）を別途持ち、読み手への案内という点では lene 系統が厚い。

## 8. 総合評価

1. **精緻さ（実装への忠実さ）は master 系統が上。** WAL 規則→`DurableStateOk` の導出、checker 忠実な単一不変条件への修理と保存の完結、rebuild 目標の定義どおりの形、segment 条件の前提からの除去が根拠である。lene 系統が上回るのは `analyzeWal` のループ骨格の写し取りの細かさと、反例 witness の具体性である。
2. **仮定の少なさは論点による。** 定理 A のモデル水準では lene 系統（`ContentConsistent` と `BeginFresh` は master 系統の前提より弱い）。定理 B では master 系統（前提4つに対して lene 系統は5つで、rebuild の一般性のための前提を含む）。実装への適用形では、lene 系統は形式上「前提1個」だが実質11項目の連言であり、その中には master 系統が導出した項目が含まれる。したがって全体としては master 系統の方が「証明で肩代わりできていない仮定」は少ない。
3. **同格の点**：両系統とも `sorry`・追加公理・`native_decide` なしでカーネル検査を通り、テストスイートは同一（1,281,142 / 0）。両系統とも元の主張の反証を隠さず記録している。
4. **評価の限界**：本書は両系統のファイルの精読と、lene 系統については実ビルドによる記録値の再検証（167 jobs 緑、監査260エントリ、テスト一致）に基づく。`CodeRefinesModel` の各項目や master 系統の prose 残差の正しさ自体は、人手によるコード監査の範囲であり、機械検査されたものではない。
