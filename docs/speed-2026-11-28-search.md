# 探索（caylex-backtrack / caylex-search）の高速化（2026-11-28）

基準: `a5be4ca`（作業開始時の HEAD）。依頼は「群論計算機の方の caylex を高速化する」こと。担当は `crates/caylex-backtrack` と `crates/caylex-search` に限った（`caylex-bsgs` と `caylex-permutation` は別のエージェントが同時に変更している）。方針は、答えを一切変えないこと、まず測ってから手を入れることである。

以下、**事実**（測定・テスト・差分で確かめたこと）、**推論**（コードからの証明）、**推測**を区別して書く。

## 1. 測定の方法

- **ハーネス。** 公開 API だけを使う自作の負荷集（スクラッチパッドの `harness/main.rs`、リポジトリには入れていない）を、基準のスナップショット（`git archive` で展開）と作業木の両方にリンクした。対象は、共通部分 8 件（M24 とその共役の共通部分を含む）、中心化群 4 件、正規化群 5 件、集合・タプルの安定化群と Transporter 9 件（S300・S200 の半分の集合、M24 の 12 点集合、PGL(2,61) の 31 点集合、AGL(1,127) など）、複合オブジェクトと `ExtraVertexRefiner` 4 件、`canonical_in_group` 5 件の計 35 件。
- **主な指標は命令数**（`valgrind --tool=callgrind`、`--toggle-collect` で探索の呼び出しだけを数える。入力の構築は含まない）。決定的なので、他のエージェントが同時に走らせていても揺れない。
- **壁時計**は旧・新を交互に 3 回走らせ、各回は 3 標本の中央値、その 3 回の中央値をとった（§5.2、負荷平均を併記）。
- **同値性の確認**（§4）は、全負荷の要約（位数、生成元の列のハッシュ、RBase、相対正準ラベルとコードのハッシュ、`SearchStats` の全カウンタ。時間とピークメモリは除く）のバイト比較による。

## 2. 律速の特定（事実）

基準での命令数の内訳（callgrind、自己時間、関数名で集計）。

| 負荷 | 総命令数 | 上位 |
|---|---:|---|
| `normalizer-S96-S6wrS16` | 66.9 億 | `Tracer::emit` 29%、`labels` 27%、`split_from_point` 14%、`split_by_key_into` 13%、`verify_right_orbital` 7%、`filter_candidates` 5% |
| `intersect-AGL101-conj`（1万節点） | 15.9 億 | `Level::transversal`（bsgs）27%、`Partition::split_at` 26%、`Partition::rollback` 24% |
| `setstab-S200-half`（2万節点） | 9.4 億 | `Tracer::emit` 18%、`labels` 16%、`compact_arena`（bsgs）10%、`filter_candidates` 9%、`split_by_key_into` 8%、`GroupSession::refine` 8%、`OrbitPartition::union` 6% |
| `intersect-M24-conj`（1002万節点） | 897 億 | `PrefixSifter::set_images`（bsgs）、`split_by_key_into` と挿入ソート、`Level::transversal`（bsgs）、`labels`、`GroupSession::refine` |
| 小さな負荷の大半（1 ms 未満） | — | 結果の群の構成（`add_generator_within` など、bsgs）が 20〜56% |

ここから読み取れたこと:

1. **セルを多数の部分に割ると二乗の費用がかかる。** `split_at` は割るたびに残り全体の `cell_of` を書き換え、`rollback` も戻すたびに残り全体を書き換える。長さ `m` のセルを単集合に割ると `O(m²)` になる。AGL(1,101) の共通部分では 1 節点ごとに 100 点のセルを 2 群ぶん割るので、これが半分を占めた。
2. **トレースの1事象あたりの固定費が大きい。** 群 Refiner（`GroupSession`）と正規化群の Refiner は、各節点で全セル（単集合を含む）の事象を出す。正しさの要件なので事象そのものは減らせない（[前々回の文書](overgroup-and-search-2026-11-27.md) §5）。一方で、事象は40バイトの値として `Vec` に積まれていた。部分群探索では、参照トレースを作った後にこの中身を読む者がいない。1事象は約60命令かかっていた。
3. **正規化群の Refiner は、1 節点ごとに `O(d²)` の照合と `O(n·d)` の候補の検査をしていた。** 前者は親の節点で済んだ照合のやり直しで、後者は分岐するセルの外の点まで検査していた。
4. **bsgs 側の費用**（`set_images` と `transversal`、`rebase` の `compact_arena`、結果の群の構成）は担当外なので手を入れていない（§7 の提案）。

## 3. 変更と正しさの根拠（推論）

### 3.1 `Partition`: 部分ごとに一度だけ `cell_of` を書く（`lib.rs`）

- **分割。** `split_by_values` と `split_by_key_into` は、旧来と同じ順に（左から、残りを切る形で）分割を記録する。ただし `cell_of` の書き換えは `split_unlabelled` から外し、全部の切断の後で各部分に一度だけ行う。点の最終的な `cell_of` は、旧来も新しくても自分の部分の先頭である。切断の途中で `cell_of` を読む処理はない（`split_unlabelled` が読むのは `lengths` だけ）。したがって最終状態は同じである。記録（`splits_since` が返す列。Hopcroft の再生や `NormalizerSession` が使う）も同じ。
- **巻き戻し。** 分割 `e` を戻すと、`new_start..start+old_len` の `cell_of` を `start` にする。次に戻す分割 `e'`（チェックポイントより上）の範囲がこの範囲を含むなら、書き込みを省く。
  - 主張: 省いても最終状態は同じ。
  - 証明: 点 `x` の最終値は、`x` を範囲に含む分割のうち最後に戻すものが書く値である。その分割が省かれることはない。仮に省かれたなら、その次に戻す分割が `x` を含み、「最後」に反するからである。書く値（`start`）は状態によらない。巻き戻しの途中で `cell_of` を読む処理もない。
  - 左から切った鎖は右から戻すので、各段が一つ前の段に含まれる。費用は `O(m²)` から `O(m)` になる。
- **`u32` の鍵による整列。** `(key << 32) | vertex` を `u64` として整列する。比較は整数で済み、鍵を間接に引かない。部分の集合、部分の順序（鍵の昇順）、記録される分割は、鍵で整列するどの方法でも同じである。違いは**部分の中の点の順序**だけで、新しい方法では点の昇順になる。`Partition` の文書はこの順序を「意図的に未規定」としており、巻き戻しも復元しない。つまり探索の履歴によって既に変わる量であり、結果がこれに依存してはならない。そのうえで、依存しないことを差分で確かめた（§4。グラフ側の構造的コード、有向グラフのコード、followup の全統計も含む）。旧来の `sort_unstable_by` の順序は標準ライブラリの実装に依存していた。新しい順序は実装によらず決まる。
- `branching_cell` は、大きさ 2 のセルを見つけた時点で走査をやめる。セルは位置の順に訪れ、2 は非単集合の最小の大きさなので、最初の大きさ 2 のセルが「最小で、同じ大きさなら最初」の答えである。
- 試験: `batched_labelling_keeps_every_invariant_through_splits_and_rollbacks` は、多部分の分割、個別化、入れ子の巻き戻しを無作為に混ぜる。各手順の後に、`cell_of`、`positions`、`lengths`、`next`、`cell_count` の不変条件と `branching_cell` を一から検査する。記録された分割の列と、巻き戻し後の論理的な分割も照合する。

### 3.2 トレース: 記録の停止と単集合の連続の一括比較（`trace.rs`、`search.rs`）

- **記録の停止（`Tracer::stop_recording`）。** `current` の中身を読むのは `set_symmetry` と `set_best` だけである。部分群探索と Transporter 探索では、`build_rbase` が参照トレースを設定する。その後は、`leaf` が参照を設定するのは `rbase` が `None` のときだけで、最良トレースは正準モードでしか設定しない。したがって `build_rbase` の後は記録をやめ、長さ `len` だけを数える。比較、チェックポイント、巻き戻しは `len` で行うので、`emit` の答えは変わらない。誤用は `set_symmetry`・`set_best` の `assert!` で捕まる（release でも同じ）。試験 `unrecorded_trace_compares_like_a_recorded_one` は、記録する追跡器としない追跡器に無作為な事象列とチェックポイントと巻き戻しを与え、答え、長さ、`symmetry_possible` が毎回一致することを確かめる。
- **`emit` のインライン化**（`#[inline(always)]`）。事象の型が呼び出し側で決まるので、比較が特殊化される。
- **単集合の連続（`Tracer::emit_singleton_cells`）。** `labels` が均一なセルの事象も出すとき（`split_by_labels_and_trace`）、単集合のセルが連続する区間は一つのループで比較する。
  - 条件: 何も記録しておらず、最良トレースとの比較が決着している（`canonical_cmp != Equal`、または最良がない）。このとき 1 事象が変えるのは `len` と `symmetry_possible` だけで、後者は真から偽にしか変わらない（`&=`）。答えは `!enabled || symmetry_possible || c` の形で、`c = canonical_mode && canonical_cmp != Greater` は区間を通して一定である。
  - したがって、`symmetry_possible` が真の間だけ参照と比べれば、`emit` を一つずつ呼ぶのと同じ答えと状態になる。条件を満たさないときは `emit` を一つずつ呼ぶ。
  - 鍵は比較しないときも読む（`emit` が鍵の範囲外で落ちるのと同じ振る舞いを保つ）。
  - 試験 `singleton_runs_emit_exactly_like_single_events` は、記録の有無、trace pruning、正準モードで最良が等しい・大きい・ない場合、参照が一致・途中で不一致・ない場合の全組合せ（96通り）と、3つの開始位置で、一括版と1事象ずつの版の答え、終了位置、`len`、`current`、`symmetry_possible`、`canonical_cmp` を照合する。
  - `labels` の単集合の判定には `next - cell == 1` を使う。セルは位置の連続な区間で、`next[c] = c + lengths[c]` が常に成り立つ（`split_unlabelled` と `rollback` で保たれる。上の試験でも検査している）。単集合は割れないので、旧来の `split_by_key_into` を呼んでも `parts` は空で、均一の事象だけが出る。

### 3.3 候補の印を分岐するセルに限る（`search.rs` の `enter`、`GroupSession::filter_candidates`）

`frame.allowed` は、旧来は全点を真にしてからセッションに渡していた。今回は分岐するセルの点だけを真にする。探索が読むのは候補の項だけなので、結果は変わらない。`GroupSession` は真の項だけを検査し（結果は旧来の `&=` と同じ）、`NormalizerSession` は元から偽の項を飛ばしていた。これで、1 節点あたり `O(n·d)` の正規化群の候補検査は `O(|セル|·d)` になった。`RefinerSession::filter_candidates` の文書に入口の約束を書いた（§6）。

### 3.4 正規化群のセッション（`caylex-search/src/lib.rs`）

- **照合の持ち越し。** 右側の `refine` は、旧来は毎回、空の状態から接頭辞の全対 `(i, j ≤ i)` の軌道対クラスを照合していた（`O(d²)`）。
  - 左側は、クラスに番号を「出会った順」に振る。走査は対 `(i, j ≤ i)` の順である。したがって最初の `k` 点の対に対応する期待値の先頭 `k(k+1)` 項は、左の最初の `k` 点だけで決まる。
  - 照合は、割り当てを一つずつ足していく決定的な手続きである。最初の `k` 段の後の状態は、右の点 `..k` と左の点 `..k` だけで決まる。
  - そこで、段ごとの `refine_log` の位置（`right_marks`）と、その段の右と左の点を保持する。次の呼び出しでは、両方が一致する最長の接頭辞まで戻してから、残りの段だけを照合する。到達する状態は、空から照合した場合と同じである。
  - 失敗した呼び出しは、通った段まで戻す。分割と連鎖で足した割り当ては、毎回呼び出しの終わりに戻す（旧来の `clear_refine` と同じ効果）。左側の `refine` は、旧来どおり全部を消す（持ち越しも消える）。
  - 左の点を鍵に含めるので、左の段がどう呼ばれても健全である（現行のエンジンでは RBase の1本の道しか呼ばない）。
- **軌道対の行を一度で作る。** `split_from_point` の2つの鍵の列（`u` から出る対と、`u` に入る対）は、`u` と `refine_forward` だけで決まる。1回目の分割はこれらを変えない。そこで一つの走査で両方を作る。入る側は転置表 `incoming` の行として連続に読む。表は `u32` にした（クラス数は `n² ≤ 10^6`）。鍵の値は旧来と同じである。

### 3.5 小さなもの

- `OrbitPartition::union_permutation` と `union_conjugated` は不動点を飛ばす（`union(i, i)` は何も変えない）。
- `GroupSession::refine` の右側の鍵は、二重の添字ではなく `zip` で写す。

## 4. 同値性の確認（事実）

- **全負荷の要約**（35件。位数、生成元の列、RBase、Transporter の有無と元、相対正準ラベルとコード、`SearchStats` の全カウンタ）は、基準とバイト単位で一致した。
- **無作為な差分。** 次の2種類で、計 18,000 件の結果が基準とバイト単位で一致した。対象は、共通部分、中心化群、正規化群、集合・タプルの安定化群、集合の Transporter、複合オブジェクトの安定化群、`canonical_in_group`（グラフ、集合、`ExtraVertexRefiner`）の10演算と、枝刈り設定4通りである（node limit に達した 81 件はエラー文まで一致）。
  - 次数 3〜12 の無作為な群 300 組（12,000件）。
  - 花輪積・その基底群・共役・正則巡回群からなる、次数 6〜15 の群 150 組（6,000件）。
- **グラフ側**（`Partition` の変更はグラフの探索にも効く）。`benchmarks/followup` を `new-api,digraph-api` で旧・新とも組み、次を比べた。結果はすべて一致した。
  - `--structural-codes` の 60 件と `--digraph-codes` の 69 件（正準コードと位数）。
  - 全295の事例×モードの答え、節点数、葉数、汎用探索の回数と最大規模、分解の節点数。
- **既存の試験**（§8）はすべて通った。

## 5. 測定結果

### 5.1 命令数（callgrind、探索の呼び出しのみ）

| 負荷 | 旧（百万命令） | 新（百万命令） | 比 |
|---|---:|---:|---:|
| `intersect-wr-nested` | 0.1 | 0.1 | 1.000 |
| `intersect-crossing` | 0.5 | 0.5 | 0.930 |
| `intersect-S4wrS6-conj` | 3.8 | 3.4 | 0.884 |
| `intersect-S5wrS4-conj` | 2.8 | 2.5 | 0.888 |
| `intersect-S16wrS2-conj` | 18.8 | 15.9 | 0.846 |
| `intersect-AGL101-conj` | 1,592.5 | 835.2 | 0.524 |
| `centralizer-S10` | 0.5 | 0.5 | 0.958 |
| `centralizer-S48-elt` | 29.2 | 27.6 | 0.945 |
| `centralizer-wr-elt` | 3.0 | 2.6 | 0.887 |
| `normalizer-C3xC3` | 0.1 | 0.1 | 1.000 |
| `normalizer-S24-C6` | 3.2 | 2.4 | 0.735 |
| `normalizer-wr-small` | 2.5 | 1.8 | 0.700 |
| `normalizer-S96-S6wrS16` | 6,686.9 | 1,979.5 | 0.296 |
| `centralizer-S60-inv` | 38.1 | 32.2 | 0.845 |
| `intersect-AGL61-mixed` | 86.4 | 57.4 | 0.664 |
| `setstab-M24-12` | 35.5 | 34.2 | 0.963 |
| `intersect-M24-conj` | 89,724.6 | 73,900.6 | 0.824 |
| `setstab-PGL2-61` | 669.6 | 500.1 | 0.747 |
| `normalizer-S20-D10reg` | 1.2 | 0.9 | 0.816 |
| `setstab-S300-half` | 2,973.4 | 1,571.0 | 0.528 |
| `setstab-S200-half` | 939.3 | 524.9 | 0.559 |
| `setstab-S2wrS16` | 5.6 | 4.9 | 0.878 |
| `setstab-S4wrS8` | 5.2 | 4.3 | 0.839 |
| `setstab-AGL127` | 122.9 | 71.0 | 0.578 |
| `tuplestab-S4wrS8` | 5.7 | 4.8 | 0.843 |
| `settrans-S4wrS8` | 5.5 | 5.4 | 0.980 |
| `structstab-3reg40` | 18.5 | 18.1 | 0.974 |
| `structstab-petersen` | 0.9 | 0.9 | 0.987 |
| `structstab-hyper12` | 0.5 | 0.5 | 0.999 |
| `extra-subdiv-4reg30` | 18.1 | 17.0 | 0.941 |
| `canon-S30-4reg` | 2.0 | 2.0 | 0.973 |
| `canon-wr-3reg24` | 4.7 | 4.7 | 1.001 |
| `canon-wr-empty16` | 23.9 | 23.9 | 0.998 |
| `canon-AGL31-set` | 2.3 | 2.2 | 0.926 |
| `canon-S12-extra` | 0.8 | 0.8 | 0.998 |
| 合計 | 103,028.7 | 79,653.8 | 0.773 |
| 合計（M24 の共通部分を除く） | 13,304.1 | 5,753.2 | 0.432 |

読み方（事実）:

- 大きく減ったのは、多部分の分割、トレースの事象、正規化群の照合が律速だった負荷である。正規化群（S96、0.30）、S200・S300 の集合安定化群（0.53〜0.56）、AGL 型の共通部分と集合安定化群（0.52〜0.66）がこれに当たる。
- M24 の共通部分（1002万節点）は 0.82 にとどまる。新しいコードでは、命令の約 34% が bsgs の `set_images` と `transversal` にある（§7.2）。
- 1 ms 未満の小さな負荷は 0.84〜1.00 である。費用の中心が結果の群の構成（bsgs）にあるためである。
- `canon-wr-3reg24` は +0.1%（468.0万 → 468.5万命令）で、唯一わずかに増えた。正準探索は記録を止めないので、トレースの変更の恩恵がない。増分は `Partition` の作業領域の確保と、`split_by_key_into` の分岐の追加によると見ている（推測。命令差 4,790 で、内訳は測っていない）。

### 5.2 壁時計（旧・新を交互に3回、中央値）

release ビルド（ハーネスは `lto = "thin"`、`codegen-units = 1`）。各回は 1 回の暖機の後に 3 標本をとり、その中央値を使う。旧→新の順に交互に 3 回走らせ、3 回の値の中央値を載せた。測定中の負荷平均（1分）は 5.97〜7.05 だった（4コアの機を、他の2つのエージェントのビルドと測定と共有している）。

| 負荷 | 旧（ms） | 新（ms） | 比 |
|---|---:|---:|---:|
| `intersect-wr-nested` | 0.005 | 0.007 | 1.44 |
| `intersect-crossing` | 0.053 | 0.065 | 1.23 |
| `intersect-S4wrS6-conj` | 0.383 | 0.453 | 1.18 |
| `intersect-S5wrS4-conj` | 0.289 | 0.318 | 1.10 |
| `intersect-S16wrS2-conj` | 2.109 | 1.844 | 0.87 |
| `intersect-AGL101-conj` | 128.489 | 64.669 | 0.50 |
| `centralizer-S10` | 0.096 | 0.115 | 1.20 |
| `centralizer-S48-elt` | 2.418 | 2.598 | 1.07 |
| `centralizer-wr-elt` | 0.298 | 0.340 | 1.14 |
| `normalizer-C3xC3` | 0.008 | 0.013 | 1.58 |
| `normalizer-S24-C6` | 0.294 | 0.290 | 0.99 |
| `normalizer-wr-small` | 0.226 | 0.209 | 0.93 |
| `normalizer-S96-S6wrS16` | 528.358 | 182.407 | 0.35 |
| `centralizer-S60-inv` | 5.010 | 3.174 | 0.63 |
| `intersect-AGL61-mixed` | 8.302 | 4.013 | 0.48 |
| `setstab-M24-12` | 3.516 | 2.266 | 0.64 |
| `intersect-M24-conj` | 7,563.589 | 7,027.842 | 0.93 |
| `setstab-PGL2-61` | 56.030 | 40.286 | 0.72 |
| `normalizer-S20-D10reg` | 0.126 | 0.110 | 0.87 |
| `setstab-S300-half` | 283.930 | 181.460 | 0.64 |
| `setstab-S200-half` | 92.692 | 48.902 | 0.53 |
| `setstab-S2wrS16` | 0.662 | 0.467 | 0.71 |
| `setstab-S4wrS8` | 0.647 | 0.436 | 0.67 |
| `setstab-AGL127` | 10.317 | 4.304 | 0.42 |
| `tuplestab-S4wrS8` | 0.681 | 0.473 | 0.70 |
| `settrans-S4wrS8` | 0.742 | 0.511 | 0.69 |
| `structstab-3reg40` | 1.961 | 1.647 | 0.84 |
| `structstab-petersen` | 0.121 | 0.093 | 0.77 |
| `structstab-hyper12` | 0.055 | 0.044 | 0.81 |
| `extra-subdiv-4reg30` | 2.005 | 1.649 | 0.82 |
| `canon-S30-4reg` | 0.267 | 0.207 | 0.77 |
| `canon-wr-3reg24` | 0.519 | 0.431 | 0.83 |
| `canon-wr-empty16` | 2.283 | 1.871 | 0.82 |
| `canon-AGL31-set` | 0.228 | 0.174 | 0.76 |
| `canon-S12-extra` | 0.080 | 0.078 | 0.97 |

読み方（事実と推測）:

- 10 ms を超える負荷の比は、命令数の比とおおむね合う。たとえば `normalizer-S96-S6wrS16` は 0.35（命令数 0.30）、`intersect-AGL101-conj` は 0.50（0.52）、`setstab-S200-half` は 0.53（0.56）である。
- 1 ms 未満の負荷では、比が 0.42〜1.58 に散らばる。命令数がほぼ同じもの（`normalizer-C3xC3` は 1.000、`intersect-wr-nested` は 1.000）にも 1.4〜1.6 が出ている。したがって、この範囲の差は負荷の揺れである（推測。上の命令数が決定的な指標）。

## 6. 振る舞いの変化

- **答え、生成元の列、探索統計（`SearchStats` のカウンタ。`elapsed_ns` と `peak_memory_bytes` を除く）は変わらない**（§4）。正準コードの版（`CANONICAL_CODE_VERSION`、`STRUCTURAL_CANONICAL_CODE_VERSION`、`RELATIVE_CANONICAL_CODE_VERSION = 3`）も上げていない。
- **部分の中の点の順序**（`Partition::cell`、`Partition::vertices` が返す、分割されたセルの内部の順序）は、点の昇順になった。文書上は未規定の量で、結果には現れない（§3.1、§4）。
- **`filter_candidates` の入口の `allowed`**: 分岐するセルの外の点は偽で渡す（旧来は真）。探索はセルの外を読まないので結果は変わらない。外部のセッションが外の点の値を見ていた場合だけ、見える値が変わる。文書に書いた。
- **`peak_memory_bytes`**（探索が保持するメモリの下界。終了時には常に、途中ではメモリ制限があるときに計る）の値が変わる。
  - 減る分: 部分群探索と Transporter 探索は、参照トレースの設定後にトレースを保持しなくなった。
  - 増える分: `Partition` の整列用の作業領域、正規化群のセッションの第2の鍵の列と照合の持ち越し。
  - どちらも実際に確保している量の変化なので、意図した変化である。CLI の例（事実）: `search datasets/audit2-transitive-intersection.json` は 8,210 から 6,266 バイト、`graph datasets/cycle6.json` は 3,210 から 3,250 バイトになった。同じ8つのデータセットについて、CLI の出力のほかの項目（`elapsed_ns` を除く）は旧版と一致した。
- `NormalizerRefiner` の軌道対の表は、`usize` の1枚から `u32` の2枚（転置を含む）になった。メモリは同じである。
- **見つけた誤り**: なし。差分（§4）でも既存の試験でも、基準の答えと食い違う入力は見つからなかった。

## 7. 採らなかった案と、担当外への提案

### 7.1 試して採らなかった案（事実）

- **単集合のループを `zip` の反復子で書く案。** 添字の範囲検査を消す狙いだったが、`normalizer-S96-S6wrS16` で 19.96 億から 21.26 億命令（+6.5%）に悪化したので戻した。`len` と `symmetry_possible` を局所変数に移す書き換えは、命令数をほぼ変えなかった（29.53 億 → 29.57 億。照合の持ち越しを入れる前の測定）。読みやすさのために残した。
- 事象を減らす変更（単集合の均一事象を省く、正規化群の前の点からの再分割を省く）は採らなかった。部分群探索では、事象の比較が枝刈りを担う（正しさの要件、[前々回の文書](overgroup-and-search-2026-11-27.md) §5）。正準探索では、正準コードが変わる。
- `ExtraVertexRefiner` の色の精製を、親の安定な色から始めて差分だけ計算する案。署名はハッシュで、クラスの中の順序はその値で決まる。途中の色の番号付けが変わると衝突のしかたと色の値が変わり、トレースと正準コード（`canonical_in_group` で使う）が変わりうる。厳密に同じ結果を保証できないので、見送った。

### 7.2 担当外（bsgs）の律速と提案（推測を含む）

- **`PrefixSifter::set_images` と `Level::transversal`。** 右側の各節点で、新しい像に対する代表元を Schreier 木からたどり直す。新しいコードでは、AGL(1,101) の共通部分の約 61%、PGL(2,61) の集合安定化群の約 57%、M24 の共通部分の約 34% を占め、いずれも最大の費用である。小さな段の代表元を表として持つ（予算つき）か、浅い木にすれば大きく減る見込みがある（推測）。
- **`rebase` の `compact_arena`。** `GroupSession` の左側は、RBase の各深さで `rebase` を呼ぶ。S200 の集合安定化群では、198回で 9,100 万命令（新しいコードで全体の 17%）かかる。1点ずつ伸びる基底の変更が、毎回 arena 全体を詰め直している。
- **結果の群の構成**（`with_base_and_exact_order_from` → `add_generator_within`）。1 ms 未満の負荷の大半で、20〜56% を占める。

## 8. 検証（最終コード）

すべて作業木（コミット後のコード）で実行した。

| 項目 | 結果 |
|---|---|
| `cargo fmt --all -- --check` | 通過 |
| `cargo clippy --workspace --all-targets -- -D warnings` | 通過 |
| `cargo test --workspace --locked --release` | 90 個のテストバイナリ、591 件通過、失敗 0（19分。負荷平均 7〜13 の中でビルドを含む） |
| `cargo test --workspace --locked`（debug） | 589 件通過、失敗 0、無視 2（`deep_search` の1件と `caylex-cap` の `cosieve_limit`。どちらも元から debug では除外） |

新しい単体試験（`caylex-backtrack`）:

- `batched_labelling_keeps_every_invariant_through_splits_and_rollbacks`（§3.1）
- `unrecorded_trace_compares_like_a_recorded_one`（§3.2）
- `singleton_runs_emit_exactly_like_single_events`（§3.2）

既存の `full_comparison_handles_prefix_lengths_and_shared_reference` は、`current.pop()` で直接トレースを縮めていた。長さを `len` で数えるようにしたので、同じ状況をチェックポイントへの巻き戻しで作るように書き換えた（検査している内容は同じ）。

未実施: GAP の照合（この環境に GAP がない）。
