# Caylex Version 3（audit2改修後）第3回厳格監査レポート：技術・アルゴリズム面および実用面の総合評価

## 1. Version 3（`audit2`）の到達点と高く評価できる成果

前回の監査（P0〜P2）に対し、アーキテクチャの根幹に関わる5つの大改修がすべて高い品質で実装され、43件のテストとGAP 4.16.1との完全照合（[transitive-gap-audit2-2026-11-08.json](file:///c:/Users/feruy/Desktop/Caylex/docs/validation/transitive-gap-audit2-2026-11-08.json)、[audit2-comparison-2026-11-08.json](file:///c:/Users/feruy/Desktop/Caylex/docs/validation/audit2-comparison-2026-11-08.json)）を通過している点を高く評価します。

| 評価項目 | Version 2 (改修前) | **Version 3 (改修後)** | GAP 4.16.1 | 監査評価 |
| :--- | ---: | ---: | ---: | :--- |
| **`C14` 推移群の交差 (`intersection`)** | `1,000` ノード上限破綻 | **`41` ノード / `1` 葉 (`68.2 µs`)** | — | **P0解決（指数爆発を克服・IPCゼロ）** |
| **`C14` 推移群の正規化群 (`normalizer`)** | `3,000` ノード上限破綻 | **`56` ノード / `3` 葉 (`51.7 µs`)** | — | **P0解決（Orbital双方向整合による枝刈り）** |
| **`C257` BSGS構築 / 保持メモリ** | `55.8 µs` / `536,668 B` | **`19.7 µs` / `10,332 B`** | `114.7 µs` | **メモリ 1/52 に削減・対GAP 5.8倍高速** |
| **`S12` / `S24` 所属判定 (`membership`)** | `68 ns` / `73 ns` | **`17 ns` / `22 ns`** | `426 ns` / `845 ns` | **3.3〜4.0倍高速化（対GAP 25〜38倍高速）** |
| **`C257` 深い所属判定（正例 / 混合）** | `132 ns` / `116 ns` | **`75 ns` / `58 ns`** | `17,853 ns` / `16,181 ns` | **約2倍高速化（対GAP 238〜279倍高速）** |
| **`edgeless-10` 空グラフ探索** | `114.5 µs` (`175`節/`46`葉) | **`42.1 µs` (`55`節/`10`葉)** | — | **2.7倍高速化・理論最小葉数 `10` に収束** |
| **`colors1024` 多色有向グラフ構築/解析** | `819 µs` / `27,927 µs` (`1.07 MB`) | **`36.7 µs` / `625 µs` (`17.7 KB`)** | — | **構築22倍・解析45倍高速化、メモリ 1/60** |
| **スレッド安全性と並列化** | `RefCell` により `!Sync` | **`Refiner: Send + Sync` + [`analyze_parallel`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/lib.rs#L262)** | 単一スレッド | **Vole/GAPに不可能なマルチスレッド共有を達成** |

---

## 2. 【厳格監査：アルゴリズム・実装面】Version 3 に残る6つの技術的課題と性能回帰の真因

コードと実測データを厳しく精査すると、**「なぜ一部のベンチマーク（`D128`, `S8^3`, `regular-12`, `grid-4x4`）で速度回帰が起きたのか」**の明確な原因と、**中〜大規模問題で破綻し得るアルゴリズム上のボトルネック**が6点浮かび上がります。

---

### 【技術課題1 / 最重要】[`GroupRefiner`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L65) と [`NormalizerRefiner`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L326) が `Partition` のセル自体を分割しないため、推移群で RBase 長が常に $n-1$ まで伸びる

* **該当箇所**: [`Search::build_rbase`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L487-L527)、[`GroupSession::prepare`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L108-L115)、[`GroupSession::filter_candidates`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L116-L147)
* **問題の本質**:
  * 現在の実装は、左RBase構築時（[`build_rbase`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L487)）には静的な `GroupRefiner::refine`（深さ0の軌道ラベルのみ）しか呼ばず、RBase確定後に `filter_candidates` で分岐候補をマスクしています。
  * その結果、推移群（たとえば位数14の巡回群 $C_{14}$）では、1点 $b_0 = 0$ を個別化しても `Partition` の残り13点が一切分割されず、**本来なら基底長 `1`（$G_0 = \{1\}$）で終わるはずの群に対して、RBaseが長さ $n - 1 = 13$（$B = (0, 1, \dots, 12)$）まで無理やり延長**されています。
* **引き起こされる3つの深刻な問題**:
  1. **$n > 256$ の推移群で即座に `DepthLimit` エラーになる**:
     * たとえば $C_{300}$（位数300の正則巡回群、BSGSの段数はたった1段）に対して `intersection` や `normalizer` を呼ぶと、RBaseが深さ299まで作られようとするため、既定の `depth_limit: 256`（[`SearchConfig::default`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L84)）を超えて **`Error::DepthLimit` で失敗**します。
  2. **準備フェーズの $O(n^2)$ メモリ・時間コスト**:
     * RBase長が $n-1$ になるため、[`RBase::partitions`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/trace.rs#L86) と [`GroupSession::labels`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L110-L112) が深さごとに長さ $n$ のベクタを生成し、$\Theta(n^2)$ のヒープ確保とUnion-Find走査を行っています。
  3. **毎ノードでの `HashMap` 挿入と深さ $n$ の無駄な下降**:
     * `C14-intersection` で解は単位元1つだけなのに `41` ノードも訪問しているのは、深さ1で残りの候補が1通りに決まっているにもかかわらず、深さ13の葉まで1点ずつ個別化しながら降りているためです。さらにその各深さで [`GroupSession::filter_candidates`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L129-L139) が `HashMap<(usize, u32), i32>` に $2n$ 回挿入しています。
* **解決策**:
  * **動的セル分割の `refine` への統合**: 左側（`Side::Left`）では現在の個別化プレフィックスに対応する点安定化群 $G^{(d)}$ の軌道ラベル `labels[d][v]` で `Partition` を直接分割し、右側（`Side::Right`）では [`PrefixSifter`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L889) の逆代表元 $r^{-1}$ で引き戻した軌道ラベル `labels[d][r_inv[y]]` で `Partition` を直接分割します。
  * これにより、$C_{14}$ は点 `0` を個別化した瞬間に全セルがサイズ1（離散分割）になり、**RBase長は `13` → `1`、訪問ノード数は `41` → `3`、`HashMap` も不要**になります。

---

### 【技術課題2 / 重要】`S8^3`（+38%遅化）・`A16-nonprefix-stabilizer`（+15%遅化）・`D128`（+62%遅化）の BSGS 性能回帰の真因

Version 3 で `C257` や `S12`/`S24` が高速化した一方、`D128` と `S8^3` と `A16-nonprefix-stabilizer` が遅くなった原因は、[`crates/caylex-bsgs/src/lib.rs`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs) の以下の2箇所にあります。

1. **[`PermutationGroup::seed`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L477-L496) が、上段の基底点を動かさない生成元まで無条件に `levels[0]` に追加している**:
   ```rust
   // crates/caylex-bsgs/src/lib.rs:483-494
   let first = if depth > 0 {
       if !self.strong.contains(&id) && !self.strong.contains(&self.arena.inverse(id)) {
           self.strong.push(id);
       }
       if Arc::make_mut(&mut self.levels[0]).add_generator(id, &self.arena) {
           self.stats.orbit_extensions += 1;
       }
       1
   } else {
       0
   };
   self.insert_residue(residue, first, depth)?;
   ```
   * **何が起きているか**: `S24` のように第2生成元 $g_1 = (0\ 1)$ が `levels[0]`（$b_0 = 0$）で実際に `strip` されて密な残余に変わった場合は、元の疎な $g_1$ を `levels[0]` に入れ、残余を `1..=depth` に入れるのが有効です。
   * **しかし**、`S8^3` のように第2・第3ブロック $\{8..15\}, \{16..23\}$ のみを動かす生成元や、[`rebased`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L676-L695) で既存の強い生成系 `self.strong`（下段の基底点しか動かさない生成元が多数含まれる）を投入する場合、それらは **`levels[0..depth]` の基底点を一切動かさずに（一度も `strip` されずに）素通りして `depth > 0` に到達**します。
   * このとき `residue` は元の生成元 `id` と完全に同一であるにもかかわらず、上記コードは **`id` を `levels[0]` に入れ、かつ同じ置換を `1..=depth` にも入れています**。つまり「段 `i` の基底点を固定する生成元は段 `0..i` に入れない」というせっかくの不変条件が `seed()` で壊れており、`rebased`（`A16-nonprefix-stabilizer`）や `S8^3` で上段の生成元数が水増しされています。
   * **修正法**: `sift` が「最初に `image != level.base` となって `strip` が発生した段 `first_moved_level`」を返すようにし、一度も `strip` されずに `depth` に達した場合は `insert_residue(residue, depth, depth)` のみを呼ぶ（`0..depth` には一切入れない）だけで解決します。
2. **[`Level::compact_cache`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L238-L262) が構築完了時に `inverse` テーブルを全行再アロケーション＆メモリコピーしている**:
   * `D128` の構築時間が `90.6 µs` → `147.0 µs` に増えた主因は、`grow_cache` で128 KiBのテーブルを作った直後に、`finish_storage()` の `compact_cache()` で**もう一度新しい `Vec<u32>`（約63 KiB）をヒープ確保して1行ずつコピー**しているためです。
   * `forward` は `Vec::new()` でドロップするだけでよく、`inverse` は最初から `grow_cache` 時に深さ2以上の点のみ格納（またはインプレースでコンパクション）すれば、余分なヒープ確保とコピーを完全にゼロにできます。

---

### 【技術課題3 / 重要】無向グラフ `regular-12`（2.3倍遅化）・`grid-4x4`（1.45倍遅化）の回帰原因

ノード数が同じ（または減っている）にもかかわらず、小規模無向グラフの実行時間が `16.3 µs` → `37.5 µs` に増えた原因は、[`caylex-backtrack`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs) に追加された3つの固定オーバーヘッドです：

1. **全深さ・全ノードでの冗長な [`split_by_labels(p, &self.colors, 0)`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/lib.rs#L168) 走査**:
   * [`Graph::refine`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/lib.rs#L168)、[`ColoredDigraph::refine`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/colored.rs#L139)、[`SetRefiner::refine`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L201) 等は、初期頂点色 `self.colors` による分割を**探索木のすべてのノードで毎回実行**しています。
   * 静的な頂点色は根ノード（`frontier.is_none()` のとき）で一度分割すれば、深さ1以降では絶対にそれ以上セルを分割しません。`if ctx.is_root() { ctx.split_by_labels(...) }` に制限するだけで、深さ1以降の全セル走査が消えます。
2. **無向グラフ探索でも [`Scratch::new`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L131-L132) が多色グラフ用の `colored_counts: HashMap` と `signatures: Vec<Vec<(u64, u32)>>`（$n$ 個のベクタ）を毎回初期化・クリアしている**:
   * `signatures` は `refine_colored_csr` が初めて呼ばれたときに遅延初期化（Lazy Init）すべきです。
3. **Canonical探索（`self.canonical == true`）では使わない [`self.reference_partitions.push(self.partition.cell_assignment())`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L538-L541) を最初の枝の各深さで毎回クローン確保している**:
   * `reference_partitions` は `!self.canonical && self.config.dynamic_constraints` のとき（[`build_rbase`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L494) 内）でのみ必要であり、[`visit`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L538) 内の `if self.rbase.is_none()` でのクローンは完全に不要です。

---

### 【技術課題4 / 中程度】[`NormalizerSession::filter_candidates`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L484-L525) の毎ノード $O(d^2)$ 再計算

* **該当箇所**: [`crates/caylex-search/src/lib.rs` 488-499行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L488-L499)
* **問題点**:
  * 各ノードで `self.rollback(0)` を呼び、`ctx.left_prefix` の全ペア $(i, j)$ について2重ループ $O(d^2)$ で orbital 対応表 `self.forward` / `self.inverse` を一から再構築しています。
  * [`PrefixSifter`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L918-L924) と同様に、前回の `right_prefix` との共通プレフィックス `common` までだけ `rollback` し、増分された深さだけを登録するようにすれば、ノードあたりの前処理が $O(d^2)$ → **$O(d)$** に削減されます。

---

### 【技術課題5 / 中程度】[`RefinementContext::refine_colored_csr`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L278-L358) の `HashMap` ボトルネック

* **該当箇所**: [`crates/caylex-backtrack/src/search.rs` 297-313行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L297-L313)
* **問題点**:
  * `colors1024-analyze` は1ノード・1葉・1,024辺の精製1回に `625 µs`（1辺あたり約 `610 ns`）かかっています。
  * 原因は302行目の `*self.scratch.colored_counts.entry((w, color)).or_default() += 1;` で、1辺ごとに標準 `HashMap`（SipHash）を叩いているためです。
  * `colored_counts: HashMap` を使わず、`self.scratch.signatures[w].push((color, 1))` と直接ベクタに追記し、311行目の `signatures[v].sort_unstable()` の直後に同じ `color` の連続要素をインプレースで合算（`dedup_by` 相当のRun-Length集約）すれば、**ハッシュ計算が完全にゼロになり、定数倍がさらに5〜10倍高速化**します。

---

### 【技術課題6 / 軽微】[`ColoredDigraph::append_code`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/colored.rs#L145-L167) の毎葉アロケーション

* **該当箇所**: [`crates/caylex-graph/src/colored.rs` 148-166行目](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/colored.rs#L148-L166)
* **問題点**:
  * 正準化探索の各葉で `position: Vec<u32>` と `edges: Vec<(u32, u32, u32)>` を毎回ヒープ確保してソートしており、また1辺あたり `u64` を3ワード（24バイト）出力しています。$(a, b)$ を1つの `u64` にパック（`((a as u64) << 32) | (b as u64)`）すればコード長とソートコストを33%削減できます。

---

## 3. 【実用面の厳格評価】実戦投入・ユーザー体験（API / CLI / 応用）から見た課題

アルゴリズムの正確性・速度だけでなく、**「数学者・アルゴリズムエンジニア・化学/組合せ最適化のユーザーが実際にCaylexをライブラリやCLIとして使うとき」**の実用面から評価すると、以下の4点が不足しています。

---

### 【実用課題A / 最重要】「部分群 $G \le S_n$ 内での相対正準化」と「グラフ×群制約の合成API（および `ColoredDigraphTransporter`）」の不在

* **実用上のボトルネック**:
  1. **部分群 $G \le S_n$ の作用のもとでの正準化（Relative Canonicalization）がない**:
     * 現在の [`canonical_search`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L718-L734) は対称群 $S_n$ 全体での正準化のみをサポートし、`GroupRefiner` を渡すとエラーになります。
     * しかし実用上（分子のキラル異性体判定、結晶対称性、盤面や回路の許容対称群 $G$ 下での同値類代表元計算）では、**「与えられた群 $G \le S_n$ の元だけを作用させて得られる正準形（$G$-Canonical Labeling）」**が最も求められます。
     * Version 3 で [`PrefixSifter`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L889) と [`RefinerSession`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L54) が完成したため、`canonical_search` 内でアンビエント群 $G$ の `GroupSession` による候補フィルタ（`sifter.allows_next`）を有効化するだけで、**Voleが明示的にエラーとして諦めている「生成元指定群 $G$ 内での正準化」**を簡単に実現できます。
  2. **`ColoredDigraphTransporter` が存在しない**:
     * 無向グラフには [`GraphTransporter`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/lib.rs#L180) がありますが、[`ColoredDigraph`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/colored.rs#L69) には `isomorphism_to` も `ColoredDigraphTransporter` も実装されていません。これでは有向グラフや辺色付きグラフの同型判定・群制約付きTransporter探索ができません。

---

### 【実用課題B / 重要】日常的な群論クエリ（全軌道分解・推移性・原始性・生成元分解 Factorization・ランダム元）の不在

現在の [`PermutationGroup`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L359) はBSGSエンジンとして非常に優秀ですが、実用ライブラリとしてユーザーが群を構築した後に呼びたい以下の基本メソッドが欠けています：

1. **`orbits(&self) -> Vec<Vec<u32>>` / `is_transitive(&self) -> bool`**:
   * 1点の軌道 `orbit(point)` はありますが、領域全体の軌道分解や推移性判定（内部の `orbit_labels` 相当）が公開APIにありません。
2. **`factorize(&self, p: &Permutation) -> Result<Option<Vec<(usize, i32)>>>`（元の生成元積への分解 / Schreier Word）**:
   * `contains(p)` が `true` のとき、「どの入力生成元をどの順で掛け合わせれば `p` になるか」を返す機能です。パズル解法（ルービックキューブ等）や構成的群論、変換手順の合成において最も実用価値が高い機能です。
3. **`is_primitive(&self)` / `minimal_block_system(&self)`（ブロック系・非原始性判定）**:
   * 推移群が保存する非自明な分割（Block System）をAtkinsonのアルゴリズムで $O(n^2)$ で求める機能と、そのブロック系を保存する [`PartitionRefiner`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs)（または集合族 `SetSetRefiner`）があれば、群の構造解析力が一気にGAP水準に引き上がります。
4. **`random_element(&self, seed_or_rng)`**:
   * 完成したBSGSの各段の軌道から1点ずつ選んで横断元の積を作ることで、群の元を完全一様かつ $O(k \cdot n)$ でサンプリングできます。

---

### 【実用課題C / 中程度】CLI・入出力の人間工学（サイクル表記入出力、Transporterの全解＝右剰余類返却）

1. **CLI（[`caylex-cli`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-cli/src/main.rs)）が置換のサイクル表記（Cycle Notation）を受け付けない**:
   * 現在、Rust APIには [`Permutation::from_cycles`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-permutation/src/lib.rs) があるのに、CLIのJSONパーサー（[`permutation()`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-cli/src/main.rs#L29-L31)）は長さ $n$ の1次元配列 `[1, 2, 3, 0]` しか受け付けません。
   * 次数 $n = 100$ で互換 `(0, 1)` を1つ入力するのに100要素の配列を書くのは実用上困難です。JSON要素が配列の配列 `[[0, 1], [2, 3, 4]]` であれば `from_cycles(degree, ...)` として解釈するフォールバックを入れるだけで、CLIの使い勝手が劇的に向上します。
2. **CLIの `search` コマンドにグラフ同型・並列解析・複合制約がない**:
   * CLIでは単一の `operation`（`"intersection"`, `"normalizer"`, `"set_stabilizer"` 等）しか指定できず、[`SearchProblem`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L541) の強みである「複数のRefiner（群＋グラフ＋集合＋タプル）の自由な組み合わせ」や「右剰余類（代表元＋安定化群）の一括取得」がCLIから利用できません。

---

## 4. 次のステップへの優先順位（Version 4 ロードマップ）

技術面のボトルネック・回帰解消と、実用面の機能拡充を合わせた優先順位は以下の通りです。

| 優先度 | カテゴリ | 対象 | 実装・改善項目 | 期待される効果 |
| :--- | :--- | :--- | :--- | :--- |
| **P0** | **アルゴリズム根本改善** | [`caylex-search`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs)<br>[`caylex-backtrack`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs) | **動的群軌道による `Partition` の直接分割（RBase短縮）**<br>`filter_candidates` による事後マスクだけでなく、深さ $d$ の安定化群軌道（右側は $r^{-1}$ 引き戻し）で `Partition` のセル自体を分割する。 | 推移群（$C_n$ 等）でRBase長が $n-1 \to O(\text{base\_len})$ に激減し、**$n > 256$ での `DepthLimit` 破綻と $O(n^2)$ 準備コストを完全解消**。 |
| **P0** | **性能回帰の解消** | [`caylex-bsgs`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs)<br>[`caylex-backtrack`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs) | **BSGSと無向グラフの速度回帰修正**<br>① [`seed()`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L477) で上段を動かさない生成元を `levels[0]` に入れない。<br>② [`compact_cache()`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs#L238) の再確保・コピーを廃止。<br>③ `split_by_labels` を根ノード限定にし、`Scratch::signatures` の遅延初期化と `reference_partitions` の不要クローンを排除。 | **`D128`, `S8^3`, `A16-nonprefix-stabilizer`, `regular-12`, `grid-4x4` のすべての速度回帰を解消**し、全ベンチマークで過去最速を更新。 |
| **P1** | **実用キラー機能** | [`caylex-graph`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-graph/src/colored.rs)<br>[`caylex-search`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs) | **`ColoredDigraphTransporter` / `isomorphism_to` の実装と、部分群 $G \le S_n$ 相対正準化 (`canonical_in_group`)**<br>色付き有向グラフの同型・輸送Refinerを追加し、任意の許容群 $G$ の作用の下での正準代表元計算を解禁する。 | **Voleが禁止している「群 $G$ 制約付き正準化」**を実現し、有向・無向グラフの全操作が対称群でも部分群でも統一的に利用可能になる。 |
| **P1** | **高速化** | [`caylex-backtrack`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs)<br>[`caylex-search`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs) | **[`refine_colored_csr`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-backtrack/src/search.rs#L278) の `HashMap` 廃止（ソート＋Run-Length集約）と、[`NormalizerSession`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-search/src/lib.rs#L484) の差分ロールバック化** | 多色有向グラフ解析（`colors1024-analyze`）を `625 µs` → `100 µs` 以下へさらに高速化し、正規化群探索のノードあたりコストを $O(d^2) \to O(d)$ に削減。 |
| **P2** | **実用群論API & CLI** | [`caylex-bsgs`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-bsgs/src/lib.rs)<br>[`caylex-cli`](file:///c:/Users/feruy/Desktop/Caylex/crates/caylex-cli/src/main.rs) | **実用API（`orbits`, `is_transitive`, `factorize`, `SetSetRefiner`）と CLI のサイクル表記入力対応** | 構成的群論（生成元積への分解）、ハイパーグラフ・ブロック系探索、および人間・外部ツールからのCLI操作性が大幅に向上。 |
