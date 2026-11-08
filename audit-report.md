# Caylex 第2回厳格監査レポート（改善後評価 ＋ 対Vole/GAP差別化戦略・優先順位）

## 1. 改善成果の総括（前回P0〜P2の達成状況）

前回の監査で指摘した主要ボトルネックに対し、劇的な改善が確認できました（[review-comparison-2026-11-08.json](file:///c:/Users/feruy/Desktop/Caylex/docs/validation/review-comparison-2026-11-08.json)、[gap-comparison-review-2026-11-08.json](file:///c:/Users/feruy/Desktop/Caylex/docs/validation/gap-comparison-review-2026-11-08.json)）。

| 指標 / ケース | 改善前 (Rust) | **改善後 (Rust)** | GAP 4.16.1 | 監査評価 |
| :--- | ---: | ---: | ---: | :--- |
| **`S12` BSGS構築** | `116.3 µs` (1,318関係) | **`13.7 µs` (85関係)** | `253.1 µs` | **8.5倍高速化（対GAP 18.5倍高速）** |
| **`S24` BSGS構築** | `2,954.2 µs` (29,318関係) | **`72.2 µs` (319関係)** | `2,677.5 µs` | **40.9倍高速化（対GAP 37.1倍高速）** |
| **`A16` BSGS構築** | `488.3 µs` (6,645関係) | **`67.7 µs` (143関係)** | `398.6 µs` | **7.2倍高速化（GAPへの敗北を逆転し5.9倍高速）** |
| **`S8^3` BSGS構築** | `743.3 µs` (4,736関係) | **`56.8 µs` (417関係)** | `393.0 µs` | **13.1倍高速化（対GAP 6.9倍高速）** |
| **`C257` 深い所属判定** | `5,812 ns` | **`146 ns`** | `14,919 ns` | **39.8倍高速化（対GAP 102倍高速）** |
| **`A16` 非接頭辞安定化群** | `746.3 µs` | **`45.8 µs`** | `18.3 µs` | **16.3倍高速化**（まだGAPが2.5倍速い） |
| **`edgeless-10` グラフ探索** | `4,069.0 µs` | **`114.2 µs`** | — | **35.6倍高速化**（ただし葉数が `10` → `46` に増加） |

### 特に高く評価できる設計変更
1. **真の増分Schreier–Sims ([crates/caylex-bsgs/src/lib.rs](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L106-L131), [390-417行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L390-L417))**:
   * [`Level::add_generator`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L106-L131) が既存のSchreier木の代表元を変えずに新しい辺のみをBFS展開し、`checked: Vec<usize>` カーソルで検査済みペアの再検査を完全に排除できています。
   * レベル $i$ から生じたSchreier残余を `i + 1..=depth` にのみ追加する不変条件（[409行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L409)）と、`level.generators` に片方向のみを入れてBFS時に逆元辺も辿る設計（[117-118行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L117-L118)）により、`S24` のSchreier候補数が `29,318` → `319`（**約1/92**）に激減しています。
2. **`Partition` のZero-Alloc化と単方向リスト化 ([crates/caylex-backtrack/src/lib.rs](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/lib.rs#L24-L168))**:
   * `next: Vec<usize>` によるセル境界の連結リスト化、`Undo::Swap` の廃止、[`SparseSet`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/lib.rs#L186-L209) を用いた [`Scratch`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L70-L94) により、ホットループ内のヒープ確保と $O(n)$ ゼロクリアが排除されています。
3. **BSGS非依存の [`caylex-backtrack`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/lib.rs) と [`caylex-search`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs) の分離**:
   * 探索中のBSGS再構築が完全に排除され（`group_rebuilds = 1`）、[`OrbitPartition`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/orbits.rs#L6-L13) のSmall-to-Large併合による $O(1)$ 判定に置き換わっています。

---

## 2. 今回の改善で新たに露呈した課題・残存ボトルネック（厳格監査）

改善後のコードと実測データを精査すると、**5つの重大な課題（うち2つは性能・メモリの回帰、3つはスケーラビリティの限界）** が見つかりました。

---

### 【課題1 / 最重要】`caylex-search`: [`GroupRefiner`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L37-L63) と [`NormalizerRefiner`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L227-L270) が深さ1以降で一切分割を行わない（推移群で $O(n!)$ 爆発）

* **該当箇所**: [`GroupRefiner::refine`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L55-L57)、[`NormalizerRefiner::refine`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L245-L247)
* **問題点**:
  * [`GroupRefiner::new`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L43-L49) は構築時に一度だけ群 $G$ 全体の軌道ラベル `self.colors` を計算し、`refine` では毎回その静的な `self.colors` で分割するだけです。
  * もし $G, H \le S_n$ が**推移群（transitive group）**（例：巡回群 $C_n$、二面体群 $D_n$、交代群 $A_n$ など）であれば、`self.colors` はすべて `0`（単一軌道）になります。
  * その結果、探索木で頂点を個別化（individualize）しても、**`GroupRefiner::refine` は深さ $1 \dots n$ で完全にNo-op（何もしない）** になり、葉に到達して初めて `contains_with_workspace` で棄却します。
  * たとえば $n = 14$ で位数 $14$ の2つの推移群 $G, H$（共通部分が自明群 $\{1\}$）に対して `intersection(&g, &h)` を呼ぶと、枝刈りが一切効かず **$14! = 871\text{億}$ 個の葉を全探索しようとして `SearchLimit` で破綻**します。
* **本来のRust×BSGS統合設計（Leon / Voleの `InGroup` 相当）**:
  * Caylexは同一メモリ空間に [`PermutationGroup`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L299) を持っています。
  * `RBase` の構築時に固定点列 $B = (b_0, \dots, b_{k-1})$ が決まったら、[`group.rebased(&rbase.points)`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L554) を1回呼ぶだけで、探索木の深さ $d$ とBSGSのレベル $d$ を一致させられます。
  * 探索木の深さ $d$ で左側の基底点 $b_d$ が右側の点 $y_d$ に写るとき、それまでの部分写像をBSGSの横断元でsiftした剰余 $u$ について **$y_d^{u^{-1}} \in \text{levels}[d].\text{orbit}$ でなければその場で枝刈り（`return false`）** でき、さらに点安定化群 $G^{(d+1)}$ の軌道（またはSchreierグラフ）で残りのセルを細分化できます。これを入れて初めて、GAPやVoleに匹敵・凌駕する部分群探索エンジンになります。

---

### 【課題2 / 重要】`caylex-bsgs`: `Transversals` の無条件永続保持によるメモリ86倍膨張と、`S24` / `A16` 所属判定の2.4〜2.9倍の速度回帰

* **該当箇所**: [`Level::grow_cache`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L135-L169)、[`PermutationGroup::refresh_caches`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L418-L438)、[`Level::strip`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L194-L212)
* **実測データに表れている回帰**:
  1. **`C257` の構築時間とメモリ**:
     * 構築時間が `30.8 µs` → **`50.9 µs` に悪化**し、`storage_bytes_lower_bound` が `6,228 B` → **`536,668 B`（86倍）** に膨張しています（[review-comparison-2026-11-08.json](file:///c:/Users/feruy/Desktop/Caylex/docs/validation/review-comparison-2026-11-08.json#L44-L53)）。
     * 原因1: 以前は「非木辺のSchreier候補数が少ない場合はキャッシュを作らない」分岐がありましたが、新コードの [`refresh_caches`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L418-L438) は非木辺がたった1本しかない $C_{257}$ でも $257 \times 257 \times 2 \times 4 = 528\text{ KiB}$ のテーブルを無条件に構築しています。
     * 原因2: **`cache.forward`（前向き横断元テーブル、全体の半分＝264 KiB）は構築完了後の `contains()` / `sift()` では一切使われない**にもかかわらず、`Level` 内に永続保持されています。
  2. **`S24` と `A16` の所属判定（`membership`）の悪化**:
     * `S24` の所属判定が `51 ns` → **`121 ns`（2.4倍悪化）**、`A16` が `40 ns` → **`115 ns`（2.9倍悪化）** しています（[gap-comparison-review-2026-11-08.json](file:///c:/Users/feruy/Desktop/Caylex/docs/validation/gap-comparison-review-2026-11-08.json#L56-L86)）。
     * 原因: [`seed`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L381-L389) で第1生成元 $g_0 = (0\ 1\ \dots\ 23)$ を入れた時点で `levels[0].orbit` のサイズが24に達するため、第2生成元 $g_1 = (0\ 1)$ が `levels[0]` でsiftされてしまい、**元の疎な生成元 $g_1 = (0\ 1)$ ではなく密な残余 $g_1 g_0^{-1}$ が深さ1に追加**されます。その結果、各レベルのSchreier木が深くなり、かつ `sift` 時に `query` が浅いレベルで単位元に落ちず全23レベルで `strip` の配列書き換えが走っています。
     * さらに、[`sift`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L249-L258) において、浅い木（たとえば `edge` 1本で `base` に到達する点）では `arena` 上の生成元1つを参照する方が、各レベル固有の巨大な `cache.inverse`（`S24` で計28.7 KiB）を辿るよりもL1キャッシュヒット率が高くなります。

---

### 【課題3 / 重要】`caylex-backtrack`: 非RBase枝（Coset探索）での「1解発見時の早期バックトラック」が欠落している

* **該当箇所**: [`Search::visit`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L331-L407)
* **実測データに表れている現象**:
  * [review-comparison-2026-11-08.json](file:///c:/Users/feruy/Desktop/Caylex/docs/validation/review-comparison-2026-11-08.json#L105-L113) の `edgeless-10`（$S_{10}$）において、訪問ノード数が `55` → **`175`**、訪問葉数が `10` → **`46`（$\binom{10}{2} + 1$）** に増えています。
* **原因**:
  * バックトラック探索において、RBase（第1分岐の列 `self.prefix == rbase.points[..depth]`）上のノードは安定化群列 $G^{(d)}$ の「Special Node」です。
  * Special Node（深さ $d$）において2番目以降の分岐候補 $c$ に進んだ部分木（`on_rbase == false`）の目的は、**「$b_d$ を $c$ に写す剰余類代表元（coset representative）を1つ見つけること（およびCanonical探索では `best` を更新し得る枝だけを見ること）」** です。その剰余類内の他の元は、すでにRBase経路で発見された安定化群 $G^{(d+1)}$ の生成元との積ですべて生成されるため、探索する必要がありません。
  * Voleの [`simple_search_recurse`](file:///c:/Users/feruy/Desktop/Caylex/.reference/vole/rust/src/vole/search/mod.rs#L190-L194) にある以下の短絡帰還が現在の [`Search::visit`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L382-L404) にはありません：
    ```rust
    // Vole: RBase上から外れた部分木で解が1つ見つかったら、直ちにRBase上の分岐ノードまで戻る
    if !first_branch_in && ret != SolutionFound::None {
        state.restore_state();
        return ret;
    }
    ```
  * また、深さ $d$ で発見された生成元をその深さの `frame.orbits` に反映すれば、`edgeless-10` の葉数は理論最小値の **10葉**（RBase 1葉 + 各深さの互換 9葉）に収束します。

---

### 【課題4 / 中程度】`caylex-backtrack`: [`refine_csr`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L152-L193) の全セル再投入と [`Tracer::rollback`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/trace.rs#L68-L83) の $O(|T|)$ 再比較

1. **[`RefinementContext::refine_csr`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L159-L160) と [`Search::refine`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L261-L285) の重複走査**:
   * `refine_csr` が呼ばれるたびに `self.scratch.queue.extend(p.cells())` で**既存の全セル**をキューに投入しています。さらに `Search::refine` の外側の `loop` が「セル数が増えなくなるまで」回るため、`refine_csr` 内部のキューが空になって不動点に達した後、**必ずもう1周 `r.refine()` が呼ばれて全セル・全辺をもう一度走査**しています。
   * 頂点を1つ `individualize` した直後は、すでに前回の不動点で等分割（equitable）だったグラフに対しては「新しく分割されたセル」だけを初期splitterキューに入れれば十分です（ただしトレースの一貫性を保つため、単一Refiner時や新設セル追跡時に無駄な2周目を省く設計が望ましいです）。
2. **[`Tracer::rollback`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/trace.rs#L68-L83) のスライス全比較**:
   * バックトラックのロールバックごとに `self.current == t[..self.current.len()]` と `self.current[..common].cmp(&best[..common])` という **$O(\text{trace\_len})$ のベクタ比較**を行っています。
   * `symmetry_possible` は単調減少（一度 `false` になったら子孫ではずっと `false`）なので、探索フレームに `(trace_mark, symmetry_possible)` を保存すれば $O(1)$ で復元できます。`best` が部分木内で更新された場合でも、更新された `best` は現在の `self.current[..mark]` を必ずプレフィックスとして共有しているため、ロールバック時点（`mark`）での `canonical_cmp` は常に `Ordering::Equal` になり、スライス再比較は一切不要です。

---

### 【課題5 / 中程度】`caylex-graph`: [`ColoredDigraph`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/lib.rs#L227-L313) の色別CSR分割による $O(C \cdot n)$ メモリ消費

* **該当箇所**: [`ColoredDigraph::new`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/lib.rs#L232-L260)、[`CentralizerRefiner::new`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L202-L214)
* **問題点**:
  * 辺の色ごとに独立した `(u32, Csr, Csr)` を生成しているため、色数が $C$ のとき長さ $n+1$ の `offsets: Vec<usize>` が **$2C$ 本** 確保されます。
  * また [`ColoredDigraph::refine`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/lib.rs#L300-L311) でも色ごとに別々に `refine_csr`（全セルのキュー投入＋走査）を $2C$ 回呼び出しています。
  * 1つのCSR配列に `(neighbor: u32, color: u32)`（または並列配列 `neighbors: Vec<u32>`, `edge_colors: Vec<u32>`）を持たせれば、`offsets` は出辺・入辺の2本だけで済み、1パスの走査で全色分のハッシュ／カウントを集計できます。

---

## 3. Vole および GAP の構造的欠点と、Caylex が搭載すべき差別化機能

現行の `.reference/vole` の実装および GAP 4.16.1 のアーキテクチャを監査すると、両者には設計上の明確な欠点・不在機能が存在します。Caylex は**「単一プロセス・Pure Rust（`unsafe` 禁止）・BSGSとグラフ精製バックトラックの同一メモリ空間統合」**という独自の強みを活かし、以下の欠点を解消・凌駕する機能を搭載すべきです。

---

### 3.1 Vole の構造的欠点・制限事項（コード監査に基づく）

1. **Rust側にBSGSを持たず、群制約のたびにGAPサブプロセスへJSONパイプ通信（IPC）する致命的ボトルネック**
   * **根拠箇所**: [`GapRefiner::generic_refine`](file:///c:/Users/feruy/Desktop/Caylex/.reference/vole/rust/src/vole/refiners/gaprefiner.rs#L73-L81)、[`GapRefiner::check`](file:///c:/Users/feruy/Desktop/Caylex/.reference/vole/rust/src/vole/refiners/gaprefiner.rs#L196-L198)、[`GapRefiner::Backtrack`](file:///c:/Users/feruy/Desktop/Caylex/.reference/vole/rust/src/vole/refiners/gaprefiner.rs#L223-L230)
   * **欠点**: VoleのRustエンジンはグラフと集合/タプルのRefinerしかネイティブ実装しておらず、Schreier–Sims（BSGS）を一切持っていません。そのため、群所属（`InGroup`）や正規化群（`Normaliser`）を扱う際は、探索木の**各ノードの精製（`begin`/`fixed`/`changed`）・葉の検査（`check`）・バックトラック（`save_state`/`restore_state`）のたびにGAPプロセスへJSON文字列をパイプ送受信**しています。
   * これにより、① GAP環境なしでは単体ライブラリとして動作しない、② ノードごとにIPCとシリアライズの巨大なオーバーヘッドが発生する、という構造的限界があります。
2. **`VoleFind.Canonical` における生成元指定群（`InGroup`）やTransporter併用の禁止**
   * **根拠箇所**: [`interface.gi` 114-143行目](file:///c:/Users/feruy/Desktop/Caylex/.reference/vole/gap/interface.gi#L114-L143)
   * **欠点**: Voleは正準化（`VoleFind.Canonical`）において、`Constraint.InGroup(H)` や `LargestMovedPoint`、さらにはTransporter制約を追加引数に渡すことを明示的にエラーとして拒否しています。また、Caylexの現在の [`canonical_search`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L482-L498) も対称群 $S_n$ 全体での構造正準化に限定されており、「与えられた部分群 $G \le S_n$ の作用のもとでの正準代表元（$G$-軌道正準化）」を直接求める機能がありません。
3. **拡張領域（Extended Domain）における重複グラフ排除の未完成**
   * **根拠箇所**: [`GapRefiner::generic_refine` 111-120行目](file:///c:/Users/feruy/Desktop/Caylex/.reference/vole/rust/src/vole/refiners/gaprefiner.rs#L111-L120)
   * **欠点**: Voleは集合族（`SetSet`）やGAPからの動的グラフ返却時に分割の領域を拡張（`extend_partition`）して補助頂点を追加しますが、`gaprefiner.rs` 内のコメント（`/* Have to accept all graphs (for now), as we graphs can have ordering of the extra vertices, while being "the same" */`）にある通り、補助頂点の並び順の違いによりハッシュ重複排除（`seen_results`）が機能せずコメントアウトされており、同一構造のグラフが探索中に重複追加され続ける欠点があります。
4. **`Rc` と単一通信パイプへの依存によるシングルスレッド制限（`!Send`, `!Sync`）**
   * **根拠箇所**: [`simple.rs`](file:///c:/Users/feruy/Desktop/Caylex/.reference/vole/rust/src/vole/refiners/simple.rs#L9-L14)
   * **欠点**: Voleはデータ構造に `Rc` を多用し、かつ単一のGAP通信チャネルに依存するため、マルチスレッドでの並列バックトラック探索や大量グラフの並列バッチ処理が不可能です。

---

### 3.2 GAP の構造的欠点・不在機能

1. **標準カーネル単体ではグラフ同型・正準化・有向グラフ精製を持たず、外部C/C++/Rustバイナリの継ぎ接ぎに依存**
   * GAP本体にはグラフのPartition Backtrackがなく、グラフ同型や高度なバックトラックには `Digraphs`（C言語の `bliss`/`nauty`）、`Ferret`（C++）、`Vole`（Rust）を別途ビルド・連携させる必要があります。Windows環境やWasm、組込用途での単一バイナリ配布が極めて困難です。
2. **深いSchreier木の所属判定（Sift）の遅さと、確率的Schreier–Simsへの依存**
   * GAPのSchreierベクトルは毎回木をルートまで辿って置換積を計算するため、深い木（`C257` など）の所属判定で **`14.9 µs`（Caylexの `146 ns` と比べて約102倍遅い）** かかります。また高次数では高速化のため乱択アルゴリズム（`random` オプション）に頼ることが多く、決定論的な再現性と最悪ケース保証が犠牲になりがちです。
3. **探索の安全なリソース制限・中断機構と、ハッシュ可能な正準証明書（Canonical Certificate）の欠如**
   * GAPは単一巨大ヒープと独自GCで動作するため、「ノード数上限・深さ上限で安全に打ち切って `Result` で返す」機構や、グラフ・組合せ構造の正準形をそのまま `HashMap` / DB のキーとして保存できるコンパクトなバイナリ証明書（Caylexの `canonical_code: Vec<u64>`）を標準提供していません。

---

### 3.3 Vole / GAP の欠点を突き、両者を凌駕するために Caylex に追加すべき機能

| 機能カテゴリ | 搭載すべき具体機能 | 解決する Vole / GAP の欠点・優位性 |
| :--- | :--- | :--- |
| **① ゼロIPC・BSGS直結の動的群Refiner** | **[`GroupRefiner`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L62) / [`NormalizerRefiner`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L252) の深さ同期BSGS化**<br>RBase確定時に `group.rebased(&rbase.points)` を1回構築し、探索深さ $d$ ごとに (a) 部分写像の横断元siftによる即時枝刈り、(b) 安定化群 $G^{(d)}$ の軌道・Schreier有向グラフによる動的セル分割をインプロセスで実行する。 | **Vole最大の欠点（GAPとのIPC通信）を完全解消**。プロセス間通信ゼロ・同一L1/L2キャッシュ内で群の軌道精製とグラフ精製が融合し、推移群の交差・正規化群でも $O(n!)$ 爆発を防ぐ。 |
| **② 部分群 $G \le S_n$ 相対正準化 & Coset完全対応** | **`canonical_in_group(group, refiners)` および `coset_search` の統合提供**<br>対称群 $S_n$ 全体だけでなく、任意の置換群 $G \le S_n$（または複数の群の交差）の作用のもとでの構造（グラフ・集合・タプル）の正準代表元と安定化群を同時に求めるAPIを追加する。また `intersection` 等の結果として代表元＋部分群の組（右剰余類 `RightCoset`）を直接扱えるようにする。 | **Voleがエラーとして拒否する「`InGroup` 制約付きの正準化」をネイティブ実現**。対称性を持つ代数系や化学異性体・符号理論における「許容変換群 $G$ の下での同値類代表元」を単一APIで計算可能になる。 |
| **③ 順序非依存の集合族・分割Refiner（ハイパーグラフ対応）** | **`SetSetRefiner`（集合の集合）・`SetTupleRefiner`・`PartitionRefiner`（順序付き/無順序分割の安定化・輸送）**<br>Voleのように補助頂点の順序揺れでハッシュが壊れる動的グラフ追加ではなく、二部グラフCSR（元の頂点 $\leftrightarrow$ ブロック頂点、ブロック頂点はサイズ等で初期色分け）を静的に構築して同時に等分割精製する。 | **Voleの `gaprefiner.rs` にある拡張領域の重複グラフ問題を回避**しつつ、ブロック系（Block System）・ハイパーグラフ・組合せデザイン（BIBD等）の同型判定と安定化群計算をPure Rustで完結させる。 |
| **④ 完全 `Send + Sync` 化と並列探索 / バッチ処理** | **`Refiner` トレイトからの内部可変性（`RefCell`）排除と並列探索**<br>[`GroupRefiner`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L65) 内の `RefCell<MembershipWorkspace>` を探索エンジン側の [`Scratch`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L70) に移動し、全 `Refiner` と `PermutationGroup`（すでに `Arc` ベース）を完全 `Send + Sync` にする。その上でRBaseのトップレベル分岐の並列探索機能を設ける。 | **Vole（`Rc`＋単一パイプ）やGAP（シングルスレッドGC）では不可能なマルチコア並列化**を実現。数千個のグラフの並列正準化や、巨大対称群での分岐探索がコア数に比例してスケールする。 |
| **⑤ 生成元積への分解（Factorization / SLP）とSGS簡約** | **Schreier木を用いた元の語表現（Word / Straight-Line Program）抽出とJerrumフィルタ**<br>`contains()` だけでなく、群の元 $g \in G$ を入力生成元の積（またはSLP）として具体的に書き下す `factorize(&self, p)`（ルービックキューブ等のパズル解法や構成的群論に直結）と、各段の生成元数を最大 $n-1$ 個に抑えるJerrumフィルタを追加する。 | GAPでもSLP抽出は重く、Voleにはそもそも存在しない機能。**「所属するかどうか」だけでなく「どの生成元の列で到達できるか（最短に近い構成的証明）」**をナノ〜マイクロ秒で返せるようになる。 |

---

## 4. 総合優先順位ロードマップ（既存課題の修正 ＋ Vole/GAP凌駕機能）

現在の回帰・ボトルネック修正と、Vole/GAPに対する決定的な優位性を確立するための機能追加を統合した優先順位は以下の通りです。

| 優先度 | 区分 | 対象クレート | 実装・改善項目 | 期待される効果・Vole/GAPに対する優位性 |
| :--- | :--- | :--- | :--- | :--- |
| **P0** | **必須修正 + Vole凌駕** | [`caylex-search`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs)<br>[`caylex-backtrack`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs) | **インプロセスBSGS直結の動的 [`GroupRefiner`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L62) / [`NormalizerRefiner`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L252)**<br>RBase構築後に `rebased` でBSGSの基底を探索木に揃え、深さ $d$ ごとの横断元siftによる中間枝刈りと安定化群 $G^{(d)}$ の軌道分割（および軌道グラフ精製）を実行する。 | 推移群での $O(n!)$ 爆発を解消すると同時に、**Vole最大の弱点であるGAPプロセス間通信（IPC）なしのネイティブ群精製**を達成。 |
| **P1** | **性能・メモリ回帰修正** | [`caylex-bsgs`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs) | **横断元キャッシュの省メモリ化と浅い木の直接走査**<br>構築完了後に不要な `cache.forward` を破棄（または非木辺数に応じた適応的保持）し、浅い木では `cache.inverse` ではなく直接辺を辿る。また `seed` での初期生成元投入順を改善する。 | `C257` のメモリ膨張（86倍）を解消しつつ、`S24` / `A16` の所属判定を `40–50 ns` 台へ回復（**深・浅すべての所属判定でGAPを圧倒**）。 |
| **P1** | **探索速度改善** | [`caylex-backtrack`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs) | **非RBase枝（Coset探索）での1解発見時早期バックトラックと [`Tracer::rollback`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/trace.rs#L68) の $O(1)$ 化**<br>RBase上から外れた部分木で解が1つ見つかったら直ちにRBase分岐点まで戻る短絡帰還を入れ、トレース巻き戻しのスライス再比較を廃止する。 | `edgeless-10` の葉数が `46` → 理論最小値 `10` に減少し、高対称グラフ・群探索のノード数が激減。 |
| **P1** | **スレッド安全化** | [`caylex-search`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs)<br>[`caylex-backtrack`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs) | **`RefCell<MembershipWorkspace>` の `Scratch` 移管による全 `Refiner` の `Send + Sync` 化**<br>Refinerを完全不変化し、マルチスレッド環境での共有とトップレベル分岐の並列化を可能にする。 | **Vole（`Rc`・単一IPC）やGAP（単一スレッドGC）には不可能なマルチスレッド並列探索・並列バッチ処理**を解禁。 |
| **P2** | **Vole/GAPにない機能** | [`caylex-search`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs)<br>[`caylex-backtrack`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs) | **部分群 $G \le S_n$ の作用下の相対正準化（`canonical_in_group`）と `RightCoset` API**<br>任意の許容群 $G$ 内でグラフ・集合・タプルを正準化する機能と、Transporter探索で1解だけでなく剰余類全体（代表元＋安定化群）を返す機能を追加する。 | **Voleが `VoleFind.Canonical` で禁止している `InGroup` 制約付き正準化**を単一Rust関数で実現。 |
| **P2** | **表現力拡張** | [`caylex-search`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs)<br>[`caylex-graph`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/lib.rs) | **`SetSetRefiner`（集合族 / ハイパーグラフ）・`PartitionRefiner` の実装と [`ColoredDigraph`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/lib.rs#L227) の単一CSR統合**<br>二部グラフ表現による順序非依存の集合族・分割Refinerを追加し、多色有向グラフのCSRを1本に統合する。 | **Voleの拡張頂点重複バグを回避**しつつ、ブロック系やハイパーグラフ、多色有向グラフの高速・省メモリ探索を実現。 |
| **P2** | **GAP逆転** | [`caylex-bsgs`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs) | **隣接基底交換（Sims Base Swap）または浅い生成元優先の [`rebased`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L554) 最適化** | 唯一GAPが先行している `A16-nonprefix-stabilizer`（`45.8 µs` vs GAP `18.3 µs`）でGAPを逆転し、**全ベンチマーク項目での完全勝利**を達成。 |
| **P3** | **構成的群論機能** | [`caylex-bsgs`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs) | **生成元積への分解（`factorize` / Straight-Line Program）と Jerrum フィルタによる強い生成系（SGS）の最小化** | Voleに存在せずGAPでも高コストな**「元の構成的分解（パズル解法・変換手順導出）」**を超高速提供し、大規模群のSGSサイズも最小化。 |
