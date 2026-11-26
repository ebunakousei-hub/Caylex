# リファクタリングと厳密監査（2026-11-26）

基準: `HEAD = e63887b`（凍結 `.reference/before-refactor-audit-2026-11-26`）。範囲は `caylex-core`, `caylex-permutation`, `caylex-bsgs`（本人が全行を読んだ）と、`caylex-backtrack` / `caylex-search` / `caylex-graph` / ワークスペース構成（独立した監査エージェント3件、読み取り専用で差分テストを実施）。事実（コード・テスト・実測で確認）と推測を区別して書く。

## 1. 修正したもの（局所的、公開APIの変更なし）

### 1.1 共役による基底変更が原子的でなかった（正しさの欠陥、修正済み）

- 事実: `rebase.rs` の `conjugate_tail` は第 `position` 段以降を1段ずつ置き換え、各段の前で `checkpoint()?` を呼んでいた。資源制限がループの途中で発火すると、共役済みの段と未共役の段が混在する。これはどの安定化群鎖でもない（前段は `base^t` の安定化群、後段は元の `base` の安定化群）。`rebase` の文書「エラー後も同じ群の完全な鎖」に反する。
- 再現: 既存の `audit/tests/rebase_atomicity.rs`（Sym(1500)、時間制限を1〜400ms で掃引）が HEAD で失敗した（48回の中断のうち39回で自群の元を拒否）。
- 修正: 新しい尾部を別の `Vec` に作り、全段が完成してから一括して差し替える。arena への追加は無害なので残る。
- 回帰テスト: `rebase::tests::interrupted_conjugation_leaves_the_old_complete_chain`。旧コードでは失敗、修正後は通過することを確認した。release では Sym(1000) で約20回中断する。debug は giant 証明ごとに `verify` が走るため次数160にした。

### 1.2 `verify()` が「厳密な検査」になっていなかった（監査の欠陥、修正済み）

- 事実（前回監査の所見 2.1）: 第 `i` 段を自段の生成元 `S_i` だけで検査していた。基底 `(0,1)`、`S_0={(0 1)}`、`S_1={(1 2)}` の鎖は全検査を通る。しかし受理集合 `{1,(0 1),(1 2),(1 2)(0 1)}` は群ではない。
- 事実（所見 2.2）: `generators()` が鎖の群を生成するかを検査していなかった（e63887b が直した安定化群の欠陥は `verify` を通っていた）。
- 修正: `U_i = S_i ∪ S_{i+1} ∪ …` に対して、深い段から順に次の4点を検査する。
  - `base[..i]` を固定すること
  - 軌道の閉性
  - 木の辺が `U_i` に属すること
  - `U_i` の全 Schreier 元が下段で受理されること
- 論証: `A_{i+1}=<U_{i+1}>` を帰納法の仮定とする。
  - Schreier 条件から `A_i u ⊆ A_i` がすべての `u∈U_i` について成り立つ。`A_i` は単位元を含むので `A_i ⊇ <U_i>`。
  - 木の語から `A_i ⊆ <U_i>`。
  - よって `A_0=<U_0>` は群で、位数は `∏|orbit_i|`。
  - 最後に、`generators()` の鎖を位数上界つきで再構成し、位数が一致することを確かめる。`verify` は鎖の作り方に依存しなくなった。
- `contains` は巡回座標で答えることがあり、その部分は監査の対象外なので、`verify` では直接篩う。
- 回帰テスト: `verify_tests::verify_rejects_a_chain_whose_levels_are_not_nested`、`verify_tests::verify_rejects_generators_of_a_proper_subgroup`。
- 代償（事実、release、1回あたり）: 直接鎖や giant 鎖（`S_{i+1} ⊆ S_i`）では増えない。増分構築の鎖では関係の数が増える。

| 群 | 旧 | 新 |
|---|---|---|
| Sym(64) | 4,156 関係 / 1.4 ms | 87,424 関係 / 24 ms |
| wr(8,8) | 0.6 ms | 3.9 ms |
| 乱択2生成元（次数70） | 128 ms | 133 ms |

  安価な十分条件（`S_{i+1}` だけを追加で検査する案など）は、帰納法が閉じないことを確かめたので採らなかった。debug では証明つきの鎖を毎回 `verify` するため、debug テストの所要時間が増える（§4）。

### 1.3 資源予算つきの `adjoin_generator` が arena 全体を毎回複製していた（性能、修正済み）

- 事実: 予算が有効なとき、バックアップとして `self.clone()` を取っていた。このバックアップが arena の `Arc` を共有するので、直後の `Arc::make_mut` が全置換を深く複製していた（1回あたり O(|arena|·n)）。`normal_closure` は共役元ごとに `adjoin_generator` を呼ぶ。
- 修正: arena は追記専用で ID は不変なので、バックアップは arena を持たない。失敗時は、成長した arena の上に旧状態を戻す。

### 1.4 `GroupSession` のエラーの握りつぶし（堅牢性、修正済み）

`caylex-search` の `GroupSession` は `check` しか実装しておらず、所属判定のエラーを `false`（葉の棄却）に変えていた。葉を落とすと位数証明書が過少計数になる。`try_check` を実装して、エラーが探索を中断するようにした。現状の `contains_with_workspace` は次数の不一致でしかエラーを返さないので、実害は確認されていない（推測）。

### 1.5 重複の除去（挙動は不変）

- `GroupOrder`:
  - `from_u128` を十進9桁の limb への直接分解にした。
  - `multiply_u128` は、`multiply_order` と同じ学校算の積を二重に持っていたのをやめ、`multiply_order` を呼ぶようにした。
- `Permutation`:
  - 重複検出のビット集合（スタック/ヒープ）を `PointSet` に統合した。
  - 次数の検査を `check_same_degree` に統合した。
  - 3か所の巡回の走査を `cycle_lengths` に統合した。
- BSGS:
  - `strip` と `inverse_image` の逆代表元の行の探索を `inverse_row` に統合した。
  - `stabilizer_orbit_labels` / `stabilizer_orbit_sizes` / `minimal_block_systems` の union-find を `find_root` / `stabilizer_orbit_forest` に統合した。
- `transitivity` と `canonical_tuple` は、段ごとに `rebased`（群の複製とキャッシュの再構築）を呼んでいたのを、その場の `rebase` にした。

## 2. 検証して正しいと判断したもの

### 2.1 BSGS（本人が行ごとに対応させた）

- 剰余を `first..=depth` の段だけに入れる規則。種の場合（`use_seed_tree` で根に種を入れ、剰余は `start+1..`）と、Schreier の場合（`i+1..`）の両方を確かめた。
- 部分鎖の軌道長の積 `≤ |G|`。条件は `S_i ⊆ G^(i)` だけで、入れ子は不要。等号なら完全。
- `direct_strong_chain` の論証。段 `i` は深さ `≥ i` の全生成元を持つので、`S_j ⊆ S_i` が成り立つ。
- 可換な関係の省略（`close_limited`）。キャッシュの鍵が軌道長だけで十分な理由は次のとおり。
  - 木は点の追加でしか変わらないので、軌道長が同じなら木も同じ。
  - `false` は辺の上位集合に対しても `false` のまま。
- giant 判定（`random.rs`）:
  - Jordan の定理の条件 `m/2 < p ≤ m−3`。
  - 推移性と `p > m/2` から原始性が出る（ブロック数 `m/b < p`）。
  - 他の巡回の長さは `< p` なので互いに素で、冪が `p`-巡回になる。
  - 偶奇は生成元の符号で決まる。
  - 非自明な軌道がただ一つであることの判定。
- `reduce_random_levels`（`|<R_i>| ≥ |Δ_i||G^(i+1)|`）、種のフィルタ（Jerrum の後で根の軌道が一致すること）、`swap_adjacent_base` の目標軌道長。
- `canonical_tuple` と `RightCoset::new` の貪欲な辞書式最小化。各段で、確定した接頭辞の安定化群の軌道から最小を選べば最適になる。
- Atkinson の部分軌道による削減。`C(0,α)` は G 不変なので、`g∈G_0` で写した `C(0,α^g)` と一致する。
- `normal_closure` の停止条件。

### 2.2 部分置換バックトラック（監査エージェント）

- 規約を守る Refiner については、同変性・正準順序・位数計数のいずれにも欠陥は見つからなかった。
- 差分テスト（いずれも 0 件の失敗）:
  - ランダムな着色グラフ400個（n ≤ 7）× 枝刈り設定16通り × ランダムな再ラベル。|Aut| を総当たりと照合し、正準コードの不変性も確かめた。
  - `canonical_in_group` を11の群で確かめた。
  - set / centralizer / normalizer の位数。
  - 既知のグラフ（Petersen、Q5〜Q7、Shrikhande と 4×4 rook は区別される、など）。
- 点のラベルに依存する選択は、探索順だけに影響する。対象は RBase の頂点がセルの最小であること、候補をラベルで並べること。
- トレースによる枝刈りが切るのは `Greater` だけ。`close_prefix` の上限512は枝刈りを弱めるだけで、結果は変えない。

### 2.3 構造的正準コード（監査エージェント）

- 約950万回の構造解析で 0 件の失敗。
- 無向グラフ n ≤ 7 の全ラベル付きグラフで、同型類の数（1, 2, 4, 11, 34, 156, 1044）が OEIS A000088 と一致した。
- 有向グラフ n ≤ 5 の同型類の数が A000273 と一致した。
- 着色グラフ、ループ、弧のラベル（`u32::MAX` を含む）、約360頂点までの素な代入。
- wreath 積と `(∏Aut(M_i))⋊Aut(Q)` の位数式は厳密だった。生成元は毎回検査されていた。

## 3. 設計の変更を要する所見（未着手、判断を仰ぐ）

1. **位数証明書が Refiner の同変性を無検査で信頼している**（正しさ、P0）
   - 探索が数えた位数（と構造の積公式）は `with_base_and_order_bound` に上界として渡される。
   - 健全であるには「計数 ≥ |<生成元>|」が必要で、それは計数が厳密であることを意味する。
   - `Refiner` / `RefinerSession` は公開された拡張点である。規約を破る実装（ラベルに依存して右側の節点を殺すもの）を作ると、release では「計数3、真の |<生成元>| = 6」の鎖が証明済みとして返り、`(1 2)` を拒否した（事実、監査エージェントの再現。前回監査の outcome B と同じ）。
   - debug と `audit-certificates` では検出される。
   - 案:
     - (a) 利用者定義の Refiner が入る探索では、計数を上界として使わない。
     - (b) release でも証明の直後に `audit_sample` を数回行う。確率的な検査で、費用は篩数回。
     - (c) 契約を文書で明示するだけにする。
2. **再帰の深さが経路長に比例する**（堅牢性、P1）
   - `search.rs` の `visit` は再帰で、`depth_limit` の既定値は `usize::MAX`。
   - 辺のない n = 1500 のグラフで、1MiB の主スレッド（Windows の既定）がスタック溢れで**プロセスごと異常終了**した（事実）。エラーとして返らない。
   - 構造パスの `MAX_DEPTH = 160` は正しさには影響しない。ただ、超えると汎用探索に落ちて、1602頂点で31秒かかる（事実）。
   - 修正は明示的なスタックによる反復化で、内部の大きな書き直しになる。
3. **公開 API の衛生**（拡張性、P2）
   - `#[non_exhaustive]` が皆無である。そのため、`Error` / `SearchConfig` / `SearchStats` / `BuildStats` / `GraphResult` に何かを足すたびに破壊的変更になる。
   - `Error` は全層が共有する単一の enum で、文字列のバリアントが多い。
   - `RBase` の公開フィールドを通じて、トレースの形式が事実上の公開 API になっている。
   - `TraceEvent` は再エクスポートされていないのに `RefinementContext::emit` が公開されている。
   - `Refiner` に `refine`/`try_refine` などの二重の対がある。
   - facade が `drlib` の clap CLI 型まで再公開している。
   - `drlib` / `condense` は panic する adapter であり、グラフ表現が3種類、graph6 の構文解析器が3つある。
   - 資源予算はスレッドローカルの隠れた大域状態で、`analyze_parallel` のメモリ上限の説明は誤りである（事実）。
4. **性能**（P2〜P3、ベンチマークの回を要する）
   - 軌道閉包をノードごとに作り直している（`frame.sifter` を毎回消す）。
   - 葉では、トレースが既に `Greater` でもコードを全部作っている。
   - `ExtraVertexRefiner` は毎ノード全体を再着色する。
   - 探索のフレームは O(n²) のメモリを使う。
   - 置換は個別に確保した `Box<[u32]>` である。

5. **共役による基底変更が段の生成元の共有を壊す**（設計、P1、既存の問題）
   - 事実: `conjugate_tail` が共役するのは `position..` の段だけである。そのため、第 `position−1` 段と第 `position` 段が共有していた生成元が、別々の ID（元の置換とその共役）に分かれる。
   - 深いその場での基底変更を繰り返すと、`S_{i+1} ⊆ S_i` が集合としても成り立たなくなる。`U_i` は約 `Σ_j |S_j|` に膨らみ、`strong_generators()` も同じように膨らむ。
   - §1.2 の健全な `verify` の費用はこれに比例する。`deep_in_place_rebasing_keeps_the_arena_small`（Sym(120) を118回基底変更）では、debug で 0.9 s から 130 s になった。
   - 標準の BSGS の約束 `S^(i) = S ∩ G^(i)`（段の生成元が入れ子）を構成で保てば、`U_i = S_i` となり、検査の費用は元に戻る。ただしそれは、「上段に生成元を積まない」という現在の設計判断を覆す。

## 4. 検証

- fmt、clippy `-D warnings` はともに通過した。警告は `drlib` の未使用の `serde` だけで、これは既存。
- release: ワークスペース全テストが通過した。
- debug: ワークスペース全テストが通過した。
- 前回監査の `audit/tests/rebase_atomicity.rs` は修正後に通過した。
- 所要時間（`verify` 強化の影響）:

| 対象 | 基準 | 修正後 |
|---|---|---|
| debug ワークスペース全体（逐次） | 97 s | 444 s |
| debug `caylex-bsgs` 単体 | 61 s | 241 s |
| release `caylex-bsgs` 単体 | 3 s | 31 s |

  - debug ワークスペース全体の 444 s は、反復を減らす前の値。
  - debug `caylex-bsgs` の 241 s は、重い基底変更テストの debug での反復を 3 から 1 に減らした後の値。release では全反復を実行する。
  - 他のクレートの所要時間は変わらない。
- `validate_workspace.py` とベンチマークは、設計判断（§3）の後に実行する。

## 5. 続き（同日）: 判断を受けての実装

依頼者の判断は次のとおり。

- §3-1 は release でも抜き取り検査を行う。
- §3-2 は探索を反復化する。
- 入れ子を構成で保証する案は、§5.4 の訂正を踏まえて再判断を待つ。

### 5.1 位数上界で証明した鎖の抜き取り検査（§3-1、実装済み）

- `with_base_and_order_bound` は、上界が閉包を打ち切った鎖（`known_order_early_exits > 0`）について、`CERTIFIED_AUDIT_SAMPLES = 12` 個の `<generators>` の乱択元を篩う。
- 偽の上界で証明された鎖が受理する集合は群の半分以下である。したがって見逃しは1回あたり確率 `1/2` 以下、12回で `2^-12` 以下になる。正しい鎖は必ず全部を受理する。
- 結果（事実）:
  - S4 で上界1〜23はすべて `Error::Verification` になった。以前は4と12が通っていた。
  - 規約を破る Refiner（許される葉を1つ殺すもの）は、release でも debug でもエラーになった。以前は release で「位数3」の鎖を返していた。
- 回帰テスト: `verify_tests::false_order_bounds_are_rejected_not_certified`、`tests/certificates.rs`。
- 既存の `tests/structure.rs` の `sampled_audit_accepts_complete_chains_and_rejects_false_certificates` は、旧来の契約（偽の上界の鎖が返る）を前提にしていた。新しい契約（構成時にエラー）に合わせて更新した。

### 5.2 探索の反復化（§3-2、実装済み）

- `search.rs` の再帰 `visit` を、明示的な `Node` スタックに置き換えた。各段の役割は次のとおり。
  - `enter`: 精密化し、候補を列挙する。
  - `descend`: 次の候補を個別化する。
  - `ascend`: 個別化を戻し、子の答えを記録する。
  - `complete`: 位数を掛ける。
- 段ごとの操作、統計の加算、その順序は再帰版と同一である。
- 同値性（事実）: 次の480行の出力が、旧スナップショットとバイト単位で一致した。
  - 対象: グラフ7個 × 枝刈り設定16通り、群5個 × 16通り × 5演算（set stabilizer, intersection, centralizer, normalizer, set transporter）。
  - 内容: `SearchStats` の全カウンタ（`elapsed_ns` を除く）、位数、基底、正準コード、ラベル、ノード上限のエラー32件。
  - 2つのブランチをマージした後のツリーでも一致した。
- 回帰テスト: `tests/deep_search.rs`（辺のない2000頂点のグラフ、1MiB スタックのスレッド、release のみ）。旧コードはスタック溢れで異常終了した（確認済み）。新コードは12.5秒で `|Aut| = 2000!` を返した。
- debug では除外した。証明つきの `Sym(n)` を debug で `verify` すると約 `n^5` かかり、探索そのものを圧倒するためである。

### 5.3 並行セッションの成果（`main` にマージ済み）

- `claude/extra-vertex-incremental-20b480`（`8f847de`）:
  - `ExtraVertexRefiner` をクラスごとの再着色にし、バッファを再利用するようにした。
  - 16設定すべてでバイト単位で同一。大きな入力で24〜58%速くなった。
- `claude/structural-depth-d6c372`（`2ae8859`）:
  - 構造パス（無向・有向）を明示的な作業スタックにし、`MAX_DEPTH = 160` を撤廃した。
  - 400段（1602頂点）は25.5秒から1.26秒になった。
  - **`STRUCTURAL_CANONICAL_CODE_VERSION` を 5 から 6 に上げた**。コードが変わるのは、v5 で汎用探索に落ちていたグラフだけである。
- `claude/checkpoint-fault-injection-dde0ad`（`616bb59`、後からマージ）。決定的な故障注入（`FaultInjection`）を入れた。
  - このブランチ単独では、`rebase` の掃引が Sym(64) の250個のチェックポイント中2番目で失敗する。これは §1.1 の欠陥の独立した再現になっている。
  - §1.1 の修正と重ねると4種類すべて通過する。

### 5.4 訂正と新たに露見した性能の崖

- **訂正**: §3 で「入れ子を構成で保証すれば `verify` の費用は元に戻る見込み」と書いたが、誤りだった。
  - 健全な検査の費用は `Σ|orbit_i|·|S^(i)|` が下限で、入れ子にしても減らない。
  - 入れ子化で解消できるのは、深い基底変更の後の ID の断片化（§3-5）だけである。
  - その代償は、全段を共役すること（祖先の段のキャッシュと共有を失う。探索の熱い経路で毎回起きる）。
- **性能の崖（事実、既存の問題）**: orbit pruning を切ると、同値な葉や命中した葉のたびに `self.generators.contains(&g)`（線形）を通して生成元が積み増される。そのため費用は葉数の2乗になる。
  - 辺のない70頂点の正準化（設定5）が44分以上終わらなかった。
  - Sym(12) の set stabilizer も同様だった。
  - 新旧で同じ挙動。既定の設定（orbit pruning は有効）では起きない。
  - 修正の方向は2つある。生成元の重複判定をハッシュにすること、そして発見済みの群（または BSGS）による所属判定で冗長な生成元を捨てること。

### 5.5 全体の検証（3ブランチをマージした後の作業ツリー）

`validate_workspace.py --date 2026-11-26 --label refactor-audit` は全項目を通過した（608秒）。束縛ハッシュは `fe854aa1…`。

- fmt と clippy `-D warnings` を通過した。
- debug と release のテストを通過した（270件 / 271件）。
- `audit-certificates` のテストを通過した（38件）。
- 全ベンチマークのハーネスの fmt と clippy を通過した。
- GAP の12スイートを通過した: gap, refiners, transitive, realization, large-order, continued, filters, operations, structural, structure, extra-vertices, resources。
- `tests/interruption.rs`（決定的な故障注入）は release で2.4秒、debug で16.5秒。

未実施: 性能の回帰の測定（`benchmark_followup.py` による前後比較）。探索の反復化、`verify` の強化、抜き取り検査の費用の評価は、ベンチマークの回で行う。

### 5.6 ベンチマークの回（`benchmark_followup.py`、11モード、396件、15回、60 ms）

結果は `docs/validation/followup-2026-11-26-refactor-audit.{json,csv}` にある（32分、`passed: true`）。

- 構造コードの一致検査を通過した。探索ノード数は396件すべてで一致した。
- **探索の反復化は費用中立**（事実）。抜き取り検査が走らない（確保回数が同じ）件の幾何平均は次のとおり。

| モード | 幾何平均 |
|---|---|
| generic | 0.98 |
| member | 1.012 |
| op | 1.001 |
| chain（`same`） | 1.05〜1.07 |

- **回帰の原因は抜き取り検査（§5.1）**（事実）。
  - 確保回数は、構成ごとにちょうど +16 だった（作業領域）。
  - 該当件の幾何平均:

| モード | 幾何平均 |
|---|---|
| chain-structural | 1.71 |
| chain-generic | 1.65 |
| structural | 1.17 |
| realize | 1.13 |
| generic | 1.10 |
| digraph-structural | 1.08 |

  - 最悪の件は `thr2000` の鎖の構成で、3.6 µs から 80 µs（22倍）になった。
  - 直接鎖（`direct_strong_chain`）は O(n) の置換積2回程度の費用で済む。そのため、乱択元を1つ作るだけでも数倍になる。費用を「篩数回」と見積もったのは、構成の費用との比較が抜けていた。
- 取りうる方向:
  - (a) このまま、全経路で検査する。
  - (b) 組み込みの Refiner と構造の公式（監査と差分テストで検証済み）は信頼して検査を省き、利用者定義の Refiner が関わる探索だけで検査する。
  - (c) 標本数を減らす。それでも乱択元1つで O(n) かかるので、数倍は残る。
