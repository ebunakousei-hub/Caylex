# Caylex Version 4（audit3改修・グラフ実現理論統合後）第4回厳格監査レポート

## 1. Version 4（`audit3`）の到達点と高く評価できる成果

前回の第3回監査で指摘した最優先課題（RBase短縮・性能回帰解消・多色CSRのハッシュ表排除・`ColoredDigraphTransporter`・軌道API）に加え、ご提唱の**グラフ実現理論（`rust_drlib` / `condense` / `caylex-realization`）のワークスペース統合**までが一気に完遂されており、131件のRustテストとGAP 4.16.1による200件の実現理論照合（[realization-gap-audit3-2026-11-08.json](file:///c:/Users/feruy/Desktop/Caylex/docs/validation/realization-gap-audit3-2026-11-08.json)）を通過している点を高く評価します。

| 評価項目 | Version 3 (`audit2`) | **Version 4 (`audit3`)** | 改善内容・監査評価 |
| :--- | ---: | ---: | :--- |
| **`C300` 正則巡回群の交差 (`depth_limit: 2`)** | `DepthLimit` エラーで破綻 | **RBase長 `1` / `< 30` ノードで完走** | **[`GroupSession::refine`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L114-L143) による動的セル分割でP0解決** |
| **`C14` 推移群の交差 (`intersection`)** | `54.5 µs` (`41`節 / `82`精製) | **`22.5 µs` (`17`節 / `34`精製)** | **2.4倍高速化・ノード数 58% 削減** |
| **`C14` 推移群の正規化群 (`normalizer`)** | `60.1 µs` (`56`節 / `112`精製) | **`22.2 µs` (`9`節 / `25`精製)** | **[`regular_cyclic_normalizer`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L865)（Holomorph構成）により 2.7倍高速化** |
| **`colors1024` 多色有向グラフ構築 / 解析** | `57.5 µs` / `634.5 µs` | **`26.3 µs` / `238.8 µs`** | **[`refine_colored_csr`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L315) の `HashMap` 廃止＋離散停止で 2.66倍高速化** |
| **無向グラフ `grid-4x4` / `regular-12` / `cycle-20`** | `27.9 µs` / `37.5 µs` / `20.0 µs` | **`8.3 µs` / `11.0 µs` / `11.8 µs`** | **[`is_root()`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L175) 制限と遅延初期化により回帰を完全解消し過去最速** |
| **BSGS構築 `D128` / `S8^3` / `A16-stabilizer`** | `137.6 µs` / `59.6 µs` / `45.7 µs` | **`105.8 µs` / `56.7 µs` / `41.6 µs`** | **[`compact_cache`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L238) の `copy_within` インプレース化でアロケーション削減** |
| **グラフ実現理論 (`caylex-realization`)** | 未統合（外部リポジトリ） | **10クレート構成へ統合＋GAP 200件照合** | **[`FiniteGraph::from_graph6`](file:///c:/Users/feruy/Desktop/Caylex/crates/condense/src/realize/graph.rs#L54) の列順バグ修正と境界検証も達成** |

---

## 2. 【厳格監査：正当性・アルゴリズム・統合面】Version 4 に残る7つの重大・中程度の課題

コード・アルゴリズム・統合境界をさらに厳しい基準で精査すると、**特定設定下で誤った枝刈りを起こし得る正当性バグが1件**、**実現理論とCaylexコアエンジンの結合におけるアルゴリズム上のボトルネックが2件**、**探索・BSGSの重複計算が3件**、および**リポジトリ整合性の問題が1件**確認されました。

---

### 【課題1 / 最重要（正当性バグ＆不要計算）】[`Search::leaf`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L706-L766) が `self.tracer.symmetry_possible` を検査せずに `r.check(&p)` を呼び、偽の `coset_pruning` と `rejected_leaves` 汚染を引き起こす

* **該当箇所**: [`crates/caylex-backtrack/src/search.rs` 706-766行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L706-L766)、[`crates/caylex-backtrack/src/trace.rs` 123-137行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/trace.rs#L123-L137)
* **問題の本質（2つの現象）**:
  1. **`trace_pruning: false` かつ `coset_pruning: true` のときに誤った `coset_pruning`（探索打ち切り）が発火する正当性バグ**:
     * [`Search::visit`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L696) の `if found && (self.single || (self.config.coset_pruning && !on_rbase)) { break; }` は、「現在の部分木 `self.prefix` $(\gamma_0, \dots, \gamma_{d-1})$ の下で、RBase の個別化列 $(\beta_0, \dots, \beta_{d-1})$ を $(\gamma_0, \dots, \gamma_{d-1})$ に写す自己同型 $p$ が見つかった」ことを前提としています。
     * ところが [`Search::leaf`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L725-L729) は、葉の頂点並び `order` と RBase 葉の頂点並び `reference.order` の位置ごとの対応 `images[reference.order[i]] = order[i]` を作り、`self.tracer.symmetry_possible`（RBase と同じセル開始位置 `start` で個別化されたか）を一切確認せずに `r.check(&p)` だけを判定して `Ok(valid)` を返しています。
     * `trace_pruning: false` のとき（または異なるトレースを経由した葉で）、途中深さで RBase と異なるオフセットのセルが個別化されると、`images[beta_j] != gamma_j` であるにもかかわらず、たまたま最終的な `order` が自己同型（`valid == true`）になるケースが存在します。このとき $p$ は `self.prefix` の剰余類代表元ではないのに `found = true` が返り、**`coset_pruning` が親ノードのループを不正に `break` して真の自己同型や正準葉を取りこぼします**。
  2. **通常の正準化探索（`canonical_search`）で、より良い正準候補の葉に到達するたびに無駄な自己同型判定が走り、`stats.rejected_leaves` が不正にカウントアップされる**:
     * `canonical_search` では、RBase 葉と異なる軌道（`symmetry_possible == false`）であっても、トレースが RBase より辞書式に小さい枝（`canonical_cmp != Ordering::Greater`）は正準形候補として葉まで探索されます。
     * この葉は RBase 葉とは別軌道にあるため、`reference.order -> order` の写像 `p` は原理的に自己同型になり得ません。しかし現在の `leaf()` は `symmetry_possible == false` でも毎回 `Permutation::new` と `is_automorphism(&p)`（$O(m \log d)$）を実行し、当然 `valid == false` となって **749行目で `self.stats.rejected_leaves += 1` を加算**しています（正準候補として採用された正常な葉が「棄却された葉」として記録されています）。
* **解決策**:
  * [`Tracer`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/trace.rs#L98) は `trace_pruning: false` のときも内部で `symmetry_possible` を正確に更新しています。
  * `leaf()` で `self.tracer.symmetry_possible`（および念のため `reference.points.iter().zip(&self.prefix).all(|(&a, &b)| images[a as usize] == b)`）が真のときのみ `r.check(&p)` を評価・生成元追加・`rejected_leaves` 計上を行うようにすれば、正当性バグと不要な $O(m \log d)$ 検査の両方が一挙に解消します。

---

### 【課題2 / 重要（アルゴリズム効率）】[`CentralizerRefiner`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L310-L341) と [`ColoredDigraph`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/colored.rs#L69) が「自己ループ（不動点）」と「巡回置換長」を初期頂点色に反映しないため、根での精製が無力化する

* **該当箇所**: [`crates/caylex-search/src/lib.rs` 314-326行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L314-L326)、[`crates/caylex-graph/src/colored.rs` 75-94行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/colored.rs#L75-L94)
* **問題の本質**:
  * [`CentralizerRefiner::new`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L314) は各生成元 $g_i$ の作用 $(v, g_i(v), i)$ を有向辺として `ColoredDigraph::new(vec![0; n], &arcs)` に渡しています。
  * しかし置換 $g_i$ は全単射であるため、任意の頂点 $w$ は全体セル $C_0 = \{0, \dots, n-1\}$（および $g_i$-サイクルの任意の合併セル）に対して**常に「色 $i$ の入辺1本・出辺1本」**を持ちます。
  * その結果、[`refine_colored_csr`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L315)（1次元Weisfeiler–Leman精製）は、**不動点（長さ1の自己ループ $(v, v, i)$）も、互換（2-サイクル）も、長さ $k$ のサイクルも、根ノードではすべて同じ署名 `[((0, i), 1), ((1, i), 1)]` とみなして1つもセルを分割できません**。
  * たとえば $g = (0\ 1)(2\ 3\ 4)(5)$ の中心化群を求める際、本来なら根の時点で $\{0, 1\}$（周期2）・$\{2, 3, 4\}$（周期3）・$\{5\}$（周期1）に分かれるはずが、単一セル $\{0..5\}$ のまま分岐が始まり、深さ0で `0` の像として周期3の `2` や不動点 `5` まで試行してしまいます。
* **解決策**:
  1. [`CentralizerRefiner::new`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L314) で、各頂点 $v$ が各生成元 $g_i$ において属する**サイクルの長さのタプル** `(cycle_len(g_0, v), cycle_len(g_1, v), ...)` を計算して初期頂点色 `colors` に設定する。
  2. [`ColoredDigraph`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/colored.rs#L69) でも、自己ループ `(v, v, c)` は1-WLでは他頂点からの辺 `(u, v, c)` と区別されないため、自己ループの色多重集合を初期頂点不変量（または `is_root()` でのラベル分割）に組み込む。

---

### 【課題3 / 重要（実現理論のエンジン統合度）】[`caylex-realization`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-realization/src/lib.rs) が `Aut(host)` 計算後のコピー軌道・制限作用計算で Caylex の [`set_stabilizer`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L668) を使わず、`drlib` の全コピーBFSと `u128` 飽和・素朴Schreier–Simsに依存している

* **該当箇所**: [`crates/caylex-realization/src/lib.rs` 54-156行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-realization/src/lib.rs#L54-L156)、[`crates/drlib/src/theory/analyse.rs` 79-153行目](file:///c:/Users/feruy/Desktop/Caylex/crates/drlib/src/theory/analyse.rs#L79-L153)
* **厳格な評価（4つの問題点）**:
  1. **位数 $> 2^{128}-1$（$35 \le n \le 64$）のホストで `to_native_group` と `orbit_presheaf` が `drlib` の素朴な Schreier–Sims を再実行してしまう**:
     * [`to_native_group`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-realization/src/lib.rs#L54-L60) と [`orbit_presheaf`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-realization/src/lib.rs#L145-L155) は、`group.order().to_u128()` が `None`（たとえば $n = 35 \le 64$ の空グラフや完全グラフでは $35! \approx 1.03 \times 10^{40} > \text{u128::MAX}$）のとき、`PermGroup::with_known_order(..., u128::MAX)` ではなく `PermGroup::new(...)`（`order_hint: None`）を呼んでいます。
     * すると直後の [`analyse.rs` 79行目 `res.aut_size = a.order()`](file:///c:/Users/feruy/Desktop/Caylex/crates/drlib/src/theory/analyse.rs#L79) で `order_hint` が無いため、**`drlib` 側のキャッシュなし素朴 Schreier–Sims（[`PermGroup::schreier_sims`](file:///c:/Users/feruy/Desktop/Caylex/crates/drlib/src/kernel/perm.rs#L198)、残余が出るたびに全段の横断元 `u, ui` を一から再構築する実装）が $S_{35}$〜$S_{64}$ に対して一から走り、しかも結果は `u128::MAX` に飽和するだけ**という大きな無駄が発生します。
  2. **コピー軌道 $A \cdot S_0$ の全列挙（BFS + `HashMap`）を行っており、Caylex の [`set_stabilizer`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L668) を活用していない**:
     * [`analyse.rs` 108-153行目](file:///c:/Users/feruy/Desktop/Caylex/crates/drlib/src/theory/analyse.rs#L108-L153) は、初期コピー $S_0 = \text{im}(f_0)$ の $A$-軌道 $A \cdot S_0$ を `HashMap<Vec<u32>, usize>` と `tvec` で全列挙してコピー推移性 `(T)` と制限作用 $H$ を求めています。
     * しかし Caylex には [`set_stabilizer(&automorphisms, &s0, config)`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L668) と任意精度の [`GroupOrder`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-core/src/lib.rs) があります。軌道・安定化群定理により、
       $$|\text{Aut}(B) \cdot S_0| = \frac{|\text{Aut}(B)|}{|\text{Stab}_{\text{Aut}(B)}(S_0)|}$$
       ですから、**コピー軌道を1つも列挙せずに** $|\text{Aut}(B)| == \text{ncopies} \times |\text{Stab}_{\text{Aut}(B)}(S_0)|$（多倍長整数の厳密一致）で推移性 `(T)` を判定でき、$\text{Stab}_{\text{Aut}(B)}(S_0)$ の生成元を $f_0$ で引き戻すだけで直ちに $H \le \text{Aut}(Y)$ の生成系が得られます。これにより、`u128` 飽和問題も大規模コピー軌道のメモリ爆発も同時に解決します。
  3. **[`caylex_realization::check`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-realization/src/lib.rs#L111-L117) が $H$ の全要素（最大 $7! = 5,040$ 個）を生成元リストとして `PermGroup::new` に渡している**:
     * `request.group().elements()`（`condense` 側で全列挙された要素集合）をすべて `generators` として `PermGroup::new` に投入しているため、`types_match` 内で `b.h.elements(usize::MAX)` が呼ばれた際に `levels[i].gens` が最大5,039個の生成元を抱えて Schreier ペア検査を行っています。
  4. **`caylex dr` サブコマンド群（`profile`, `joint`, `scan`, `target`）および `TupleOrbits` が依然として `drlib` 内部の旧 `aut.rs` / `perm.rs` を使っている**:
     * `caylex realize` は `caylex-graph` で `Aut(host)` を計算しますが、`caylex dr ...` は `rust_drlib` の CLI をそのまま呼び出しているため、Caylex の BSGS や Refiner エンジンを経由していません。

---

### 【課題4 / 中程度（探索・BSGS の重複計算）】[`GroupSession`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L93-L148) の重複 Rebase と、[`Search::refine`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L492-L536) における単項 Refiner の無駄な再キューイング

* **該当箇所**: [`crates/caylex-search/src/lib.rs` 122-148行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L122-L148)、[`crates/caylex-backtrack/src/search.rs` 524-534行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L524-L534)
* **問題点**:
  1. **RBase 構築中と `prepare` での二重 BSGS 再構築**:
     * [`GroupSession::refine`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L123-L127) は左 RBase の各深さ $d = 0, \dots, k-1$ で毎回 `self.left_stabilizers[d].point_stabilizer(prefix[d])`（内部で `rebased` を呼ぶ）を実行して $k$ 個の `PermutationGroup` を作り、さらに RBase 完成直後の [`GroupSession::prepare`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L145) で**もう一度最初から `self.group.rebased(&rbase.points)` を構築**しています（しかも不要になった `left_stabilizers` をドロップせず最後まで保持しています）。
  2. **同一ノード内での `GroupRefiner` / `SetRefiner` / `TupleRefiner` / `NormalizerRefiner` の再実行**:
     * [`Search::refine`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L524-L534) では、ある Refiner `i` でセル分割が起きると、他のすべての Refiner `j != i` を `refiner_queue` に再投入しています。
     * しかし `GroupRefiner`（`GroupSession::refine`）の分割キーは `self.prefix` のみに依存し、`SetRefiner` / `TupleRefiner` / `NormalizerRefiner` の分割キーは根（`is_root()`）のみに依存します。したがって、**同じ探索ノード内（`self.prefix` が不変の間）で他の Refiner がセルを分割しても、これらの Refiner を再実行して新たなセル分割が起きることは数学的にあり得ません**。
     * にもかかわらず、たとえば `intersection(&g, &h)` では第2群 `h` がセルを割るたびに第1群 `g` の `GroupSession::refine` が再実行され、`split_by_labels_and_trace` が全セルを走査して冗長な `TraceEvent::Cell` を出力しています。

---

### 【課題5 / 中程度（BSGS）】[`PermutationGroup::seed`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L482-L501) が、基底点 `base[0]` を動かさない生成元まで `levels[0]` に追加し続けている

* **該当箇所**: [`crates/caylex-bsgs/src/lib.rs` 488-499行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L488-L499)
* **問題点**:
  * Version 4 で `compact_cache` はインプレース化されましたが、`seed()` の `if depth > 0 { ... self.levels[0].add_generator(id, ...); 1 }` は未修正のまま残っています。
  * これにより、[`rebased`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L681) や直積群 `S8^3` において、`levels[0..depth]` の基底点を一切動かさずに素通りした生成元 `id`（`residue == id`）までもが `levels[0]` と `levels[1..=depth]` の全段に重複登録され、上段の Schreier ペア検査数を増やしています。
  * **注意点**: [`tests/audit3.rs` 37行目 `generators_fixing_the_root_must_still_extend_its_group`](file:///c:/Users/feruy/Desktop/Caylex/tests/audit3.rs#L37-L48) が示す通り、`orbits()` が `stabilizer_orbit_labels(0)`（`levels[0].generators` のみを見る）を使っているため、`levels[0].generators` には全生成元を入れるか、または **`orbits()` 側は `self.original`（あるいは全段の `self.strong`）から軌道を計算し、`levels[i].generators` には「段 `0..i` の基底点を固定する生成元」のみを入れる**ように役割を分離するのが最もクリーンで高速です。

---

### 【課題6 / 軽微（APIの一貫性）】[`ColoredDigraph::isomorphism_to`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/colored.rs#L124-L134) と [`ColoredDigraphTransporter`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/colored.rs#L140-L161) の事前検査・`is_stabilizer` 実装漏れ

* **該当箇所**: [`crates/caylex-graph/src/colored.rs` 124-161行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/colored.rs#L124-L161)
* **問題点**:
  1. 無向 [`Graph::isomorphism_to`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/lib.rs#L141-L145) は探索前に辺数一致を $O(1)$ で検査していますが、[`ColoredDigraph::isomorphism_to`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/colored.rs#L124-L134) は辺数不一致（例：`tests/audit3.rs` 115行目の5辺グラフと1辺グラフ）でもそのまま `transporter_search` を起動して葉またはトレース不一致まで探索しています。
  2. [`GraphTransporter::is_stabilizer`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/lib.rs#L199-L201) は `self.left == self.right` を返しますが、[`ColoredDigraphTransporter::is_stabilizer`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/colored.rs#L159-L161) は常に `false` を返します（`ColoredDigraph` に `PartialEq, Eq` が derive されていないため）。

---

### 【課題7 / 重要（ドキュメント・検証記録・境界仕様）】[`docs/audit3.md`](file:///c:/Users/feruy/Desktop/Caylex/README.md#L119) の欠落、検証バイナリSHA-256の不整合、Clippy警告、および非正規 `graph6` ヘッダ

1. **`README.md` からリンクされている `docs/audit3.md` が存在しない**:
   * [`README.md` 119行目](file:///c:/Users/feruy/Desktop/Caylex/README.md#L119) と [146行目](file:///c:/Users/feruy/Desktop/Caylex/README.md#L146) に `[docs/audit3.md](docs/audit3.md)` へのリンクがありますが、`docs/audit3.md` ファイル自体が未作成（リンク切れ）です。
2. **最終ソース変更時刻と検証記録（SHA-256）の不一致**:
   * [`crates/caylex-backtrack/src/search.rs`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs) の最終更新時刻（`14:14:59`）が、`target/release/caylex.exe`（`14:09:36`）および [`checks-audit3-2026-11-08.json`](file:///c:/Users/feruy/Desktop/Caylex/docs/validation/checks-audit3-2026-11-08.json)（`14:09:43`）よりも後になっています。
   * また、GAP照合4ファイル（[`gap-audit3-2026-11-08.json`](file:///c:/Users/feruy/Desktop/Caylex/docs/validation/gap-audit3-2026-11-08.json) 等）の `engine_executable_sha256`（`a84a3d71...`）と [`checks-audit3-2026-11-08.json`](file:///c:/Users/feruy/Desktop/Caylex/docs/validation/checks-audit3-2026-11-08.json) の `engine_executable_sha256`（`e274eab3...`）が一致していません。
3. **ワークスペース全体の `cargo clippy --workspace --all-targets -- -D warnings` が通らない**:
   * [`checks-audit3-2026-11-08.json` 93行目](file:///c:/Users/feruy/Desktop/Caylex/docs/validation/checks-audit3-2026-11-08.json#L93) に記録されている通り、取り込んだ `condense` と `rust_drlib` に既存の Clippy 警告が残っているため、`-p` でクレートを限定しないと `clippy` が失敗します。
4. **4バイト非正規 `graph6` ヘッダ（`~???` 等、$n < 63$）の通過とキャッシュ文字列の不一致**:
   * [`FiniteGraph::from_graph6`](file:///c:/Users/feruy/Desktop/Caylex/crates/condense/src/realize/graph.rs#L54) と [`NativeGraph::from_graph6`](file:///c:/Users/feruy/Desktop/Caylex/crates/drlib/src/kernel/graph.rs#L251) は、`b[0] == '~'`（4バイトヘッダ）のときに復号された頂点数 $n$ が $n \ge 63$ であることを検査していません。そのため `~???`（$n=0$ の非正規4バイト表現）がエラーにならず通過し、しかも `FiniteGraph` は入力文字列をそのまま `graph6: Some(encoded)` に保持するため、正規表現 `?` と `graph6()` の返り値が食い違います。

---

## 3. 次のステップへの優先順位（Version 5 完成に向けたロードマップ）

| 優先度 | カテゴリ | 対象 | 実装・改善項目 | 期待される効果 |
| :--- | :--- | :--- | :--- | :--- |
| **P0** | **正当性バグ修正** | [`caylex-backtrack`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs) | **[`Search::leaf`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L706) での `symmetry_possible` 検査の追加**<br>RBase とトレースが一致しない葉（`!self.tracer.symmetry_possible`）では `r.check(&p)` と `rejected_leaves` 加算を行わず、`coset_pruning` 用の `true` を返さない。 | `trace_pruning: false` 時の偽 `coset_pruning` バグを根絶し、`canonical_search` での無駄な葉自己同型検査と `rejected_leaves` 汚染を解消。 |
| **P0** | **ドキュメント・検証整合性** | `docs/audit3.md`<br>`docs/validation/*`<br>`crates/{drlib,condense}` | **① `docs/audit3.md` の作成、② 最新バイナリでの検証JSON再生成（SHA-256統一）、③ `drlib`/`condense` の Clippy 警告解消、④ 非正規 `graph6` ヘッダ（4バイトで $n < 63$）の拒否** | リンク切れゼロ、全ワークスペースでの `cargo clippy --workspace -- -D warnings` 通過、および検証ハッシュの完全一致を達成。 |
| **P1** | **実現理論の真のエンジン統合** | [`caylex-realization`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-realization/src/lib.rs)<br>[`drlib`](file:///c:/Users/feruy/Desktop/Caylex/crates/drlib/src/theory/analyse.rs) | **① `to_native_group` / `orbit_presheaf` で位数 $> \text{u128::MAX}$ のとき `with_known_order(..., u128::MAX)` を渡す**<br>**② コピー推移性 `(T)` と制限作用 $H$ を全コピーBFSではなく Caylex の [`set_stabilizer`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L668) ＋ [`GroupOrder`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-core/src/lib.rs) で直接計算する** | $n \ge 35$ での素朴 Schreier–Sims 再計算を防止し、コピー数が多いホストでもコピー軌道を1つも列挙せずに実現判定が可能になる。 |
| **P1** | **精製・探索の高速化** | [`caylex-search`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs)<br>[`caylex-backtrack`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs) | **① [`CentralizerRefiner::new`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L314) で各生成元のサイクル長タプルを初期頂点色に設定**<br>**② `GroupSession` の重複 rebase 排除と、同一ノード内での単項 Refiner の再キューイング抑止** | 中心化群探索で根ノードからサイクル長別にセルが即座に分割され、複合 Refiner 探索での冗長なラベル走査が半減する。 |
| **P2** | **実用機能拡充** | [`caylex-search`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs)<br>[`caylex-bsgs`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs)<br>[`caylex-graph`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/lib.rs) | **① 部分群 $G \le S_n$ 内での相対正準化 (`canonical_in_group`)**<br>**② 生成元積への分解 (`factorize`)**<br>**③ [`caylex_graph::Graph`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/lib.rs#L44) 本体への `from_graph6` / `to_graph6` 実装（$n > 64$ 対応）** | Vole/GAPに対する実用上の決定的な差別化機能（群制約付き正準化・構成的群論・大規模 `graph6` 直接入出力）が揃う。 |
