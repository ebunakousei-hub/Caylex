# Caylex 7（7.0.0）

**7.0.0 の変更（互換性を壊す版）:** 等分割精製に Hopcroft の規則（分割前から安定だったセルの部分のうち最大のものを再投入しない）を入れ、密なグラフや非連結和の探索を大きく速くしました。等分割として得られる集合は同じですが、セルの順序と精製トレースが変わるため、**正準コードの版が `CANONICAL_CODE_VERSION` 5→6、`STRUCTURAL_CANONICAL_CODE_VERSION` 6→7、`RELATIVE_CANONICAL_CODE_VERSION` 2→3 に上がりました。保存済みの正準キーは再生成してください。** 群の位数・生成する群・同型判定の答えは変わりません。あわせて、`verify` の上群による検証を直積・花輪積へ広げ、葉の自己同型判定を無向グラフ・色付き有向グラフとも印付けの `O(n+m)` にしました。根拠・同値性の検証・測定は [docs/release-7.0.0.md](docs/release-7.0.0.md) にあります。

**2026-11-28 の高速化（答え・正準コードの版は不変）:** 置換群の層では、右剰余類の正準代表元を群ごとに一度だけ作る辞書式の鎖で求め（`PermutationGroup::right_coset_minimum` を追加、温まった状態で 1.8〜394 倍）、逆行の配置と `factorize` の篩を改めました。Refiner 探索では、セルの多分割と巻き戻しの `O(m²)` の書き換え、部分群探索で誰も読まないトレースの記録、正規化群のセッションの再照合をなくし、探索の命令数を正規化群で 0.30 倍、集合安定化群・共通部分で 0.52〜0.82 倍にしました。返す群・生成元の列・Transporter・正準ラベルとコード・探索の統計（`peak_memory_bytes` を除く）は旧版と一致します。退行（`build/S256` が 0.87 倍など）と根拠・測定は [docs/speed-2026-11-28-bsgs.md](docs/speed-2026-11-28-bsgs.md) と [docs/speed-2026-11-28-search.md](docs/speed-2026-11-28-search.md) にあります。


Rustで独自設計した、有限置換群とRefinerによるバックトラック計算エンジンです。GAPを結果照合と性能比較の基準として使います。増分Schreier–Simsに加え、群の共通部分・中心化群・正規化群・集合/タプルの安定化群とTransporter、無向グラフおよび頂点/辺色付き有向グラフの自己同型・正準化を実装しています。ユーザーのグラフ実現理論（rust_drlib / condense）もワークスペースに取り込み、自己同型・正準化・タプル軌道をCaylexへ統合しました。0.6.4では、探索が証明した群位数によるBSGSの認証、連結成分・補成分・双子頂点による構造分解、探索を要しない群演算の判定、正則初等可換群の正規化群（`AGL(d,p)`）を加えました。0.6.5では、強生成系として渡された生成元を篩わずに一段一回の木探索で鎖に入れる直接構築、孤立頂点・支配頂点の連鎖（閾値グラフ型の入れ子）を誘導部分グラフを作らずに剥がす構造分解、CLIの `structure` / `isomorphic` コマンドを加えました。0.6.6では、素な節での極大強モジュールによるモジュラー分解、頂点・弧に色のある有向グラフの構造的解析（弱連結成分・双子・極大強モジュール・普遍頂点の剥離）、巨大群（`Alt(n)` を含む群）の判定と既知の位数で認証する乱択Schreier–Sims、位数で認証した鎖をリリースビルドでも検査する機能 `audit-certificates` と抽出検査 `audit_sample`、基底の長い群・小さな群での鎖構築の固定費の削減を加えました（[docs/followup-2026-11-16.md](docs/followup-2026-11-16.md)）。根拠・測定・限界は [docs/sgs-2026-11-16.md](docs/sgs-2026-11-16.md)、0.6.4の構造分解は [docs/structure-2026-11-10.md](docs/structure-2026-11-10.md) にあります。構造的群演算・整数演算・列挙APIの追加監査は [docs/api-audit-2026-11-09.md](docs/api-audit-2026-11-09.md) にあります。0.6.2の最適化・数学的根拠・実時間とメモリ比較は [docs/optimization-2026-11-09.md](docs/optimization-2026-11-09.md) にあります。入力・色付きAPIなどの監査対応は [docs/v6-review.md](docs/v6-review.md) を参照してください。

0.6.6のRelease比較は同じCPUに固定し、各版を9回測定しました。構造解析の所要時間は次の中央値です。

| 入力 | 0.6.5 µs | 0.6.6 CSR µs | 0.6.6 最終 µs | 旧版/最終 | CSR/最終の95%区間 |
|---|---:|---:|---:|---:|---:|
| `C5[P4[P4]]` | 1,888.43 | 425.93 | 366.92 | 5.15× | 1.14–1.16× |
| `G12[gnp8]` | 2,353.41 | 526.51 | 499.12 | 4.72× | 0.98–1.13× |
| `Petersen[C5]` | 556.50 | 189.18 | 133.15 | 4.18× | 1.39–1.44× |
| `cycle20` | 19.58 | 28.69 | 20.35 | 0.96× | 1.20–1.44× |
| `tree64` | 38.64 | 65.53 | 48.23 | 0.80× | 1.15–1.39× |

CSR列は64頂点以下の専用経路を無効にした0.6.6です。専用経路の効果と旧版から増えた認識負荷をそれぞれ確認できます。 [測定条件と全結果](docs/followup-2026-11-16.md#6-測定)

その後の追加測定では、非自明なモジュールのない木・サイクルで探索を省くことで、`tree64` が48.75→35.43 µs、`tree128` が162.02→101.90 µs、`cycle96` が167.07→120.76 µsに短縮しました。56グラフの変更前後で構造的正準コードと群位数が一致しました。 [追加測定と正当性の根拠](docs/followup-2026-11-16.md#9-木とサイクルのモジュール探索を省く)

0.6.6の最終検証ではDebug／Release各251テストと、認証機能を有効にしたReleaseの37テストが成功しました。GAP 4.16.1と無向グラフ280件、同型判定185組、複合安定化群51件、Transporter100件、追加頂点の射影11件を照合しました。構造的正準コードは版5です（有向グラフのモジュラー分解と普遍頂点の剥離を追加。無向グラフのコードは版3と同一）。 [検証とハッシュ](docs/validation/checks-deep-search-2026-11-17.json)

## すぐに実行

このフォルダーには検証済みの実行ファイルが生成されています。PowerShellで:

```powershell
.\target\release\caylex.exe demo
.\target\release\caylex.exe group datasets/s4.json
.\target\release\caylex.exe graph datasets/cycle6.json
.\target\release\caylex.exe structure datasets/cycle6.json
.\target\release\caylex.exe isomorphic datasets/isomorphic-petersen.json
.\target\release\caylex.exe structure datasets/structure-digraph.json
.\target\release\caylex.exe canonical datasets/relative-dihedral-path4.json
.\target\release\caylex.exe factorize datasets/factorization-input-slp.json
.\target\release\caylex.exe search datasets/intersection.json
.\target\release\caylex.exe search datasets/audit2-transitive-intersection.json
.\target\release\caylex.exe realize datasets/realization-edge-cycle4.json
.\target\release\caylex.exe dr profile --probe A_ --host Cl
.\target\release\caylex.exe --time-limit-ms 5000 --memory-limit-bytes 67108864 group datasets/s4.json
```

`demo` は `S4` の位数 `24`、`(0 2)` の所属 `true`、点 `0` の安定化群の位数 `6` を返します。6頂点のサイクルの自己同型群の位数は `12` です。

## ビルド

通常のRust環境では:

```sh
cargo build --release --workspace --locked
cargo run --release -p caylex-cli -- demo
cargo test --workspace --locked
```

このWindows環境にはMSVCのリンカーがなく、インストール済みのGNU版Rustで検証しました:

```powershell
cargo +stable-x86_64-pc-windows-gnu build --release --workspace --locked --offline
cargo +stable-x86_64-pc-windows-gnu test --workspace --locked --offline
```

Rustの宣言上の最小バージョンは1.85、実際の検証環境はRust 1.100.0 / Windows GNUです。`--offline` は依存クレートがローカルにある場合に使えます。数学アルゴリズムはワークスペース内部のクレートで実装し、Windowsのプロセス資源制御には `windows-sys` を使います。実現理論とCLIは `anyhow`、`clap`、`serde`、`serde_json` も使います。依存はCargo.lockで固定しています。

## Rust API

```rust
use caylex::{Permutation, PermutationGroup, Result};

fn main() -> Result<()> {
    let cycle = Permutation::from_cycles(4, &[&[0, 1, 2, 3]])?;
    let swap = Permutation::from_cycles(4, &[&[0, 1]])?;
    let g = PermutationGroup::new(4, vec![cycle, swap])?;
    assert_eq!(g.order().to_string(), "24");
    assert!(g.contains(&Permutation::from_cycles(4, &[&[0, 2]])?)?);
    assert_eq!(g.point_stabilizer(0)?.order().to_string(), "6");
    g.verify()?;
    Ok(())
}
```

置換演算は `compose`、`compose_into`、`inverse`、符号付き `pow`。群APIは `order`、`contains`、作業バッファを再利用する `contains_with_workspace`、`orbit`、`point_stabilizer`、`pointwise_stabilizer`、`strong_generators`、`verify` を提供します。`orbits` / `is_transitive` は全軌道分解と推移性、`elements(limit)` は位数上限を守る全要素列挙です。`factorize` / `evaluate_word` は強生成系の符号付き語、`factorize_in_input_generators` / `evaluate_input_slp` は元の入力生成元列上のSLP（`InputGeneratorSlp`）、`canonical_tuple` はタプルの最小像とその写像、`right_coset` は右剰余類（`RightCoset`）の辞書式最小代表元と証人を返します。`jerrum_filter` / `jerrum_reduced_generators` は無閉路森により生成系を最大 `degree - 1` 個へ圧縮し、`with_adjacent_base_swap` は隣接基底点を局所交換します。`adjoin_generator` は既存の木と検査済み関係を保持して群を拡張し、`rebased` は一般の非プレフィックス指定も隣接交換の繰り返しで整列し、交換範囲外の段とキャッシュを共有します。Jerrumフィルタは高冗長な初期生成系と各段の完成した生成系にも適用し、SLP証明を維持します。SLP抽出は到達可能な命令だけを扱い、評価時は使い終えた中間置換を解放します。

点はすべて **0始まり**、積は **GAPの右作用規約**です。`p.compose(q)` は `p` の後に `q` を作用させ、`(p*q)[x] = q[p[x]]`。次数を固定し、異なる次数の置換を暗黙に拡張しません。GAPとの比較スクリプトが1始まりへの変換を担当します。位数はオーバーフローしない十進多倍長整数で、JSONでは文字列です。

## CLIの入力

JSONコマンドはファイル、または標準入力 `-` を受け取ります。入力は8MiBまでで、読み込み・解析を含めて既定30秒の監視ワーカー内で処理し、Windowsでは256MiBの枠も適用します。全体のCLIフラグで時間・メモリ枠を変更できます。単一オブジェクトでも、その配列による一括処理でも使えます。

```json
{
  "degree": 4,
  "generators": [[1, 2, 3, 0], [1, 0, 2, 3]],
  "queries": [[2, 1, 0, 3]],
  "stabilizer_points": [0],
  "verify": true
}
```

生成元と照会は像の配列です。任意の基底の先頭を `base` で指定できます。`transversal_cache_bytes` は**構築時の全段合計の密な代表元配列予算**で、既定値は8MiBです。完成後は前向きの表を捨て、深さ1を超える経路の逆代表元だけを圧縮して保持します。`0` なら密な表を使わず木の経路を辿ります。正則巡回群は別途O(n)の座標配列で所属を判定します。完成後の表の量は `retained_transversal_bytes` で確認できます。

```json
{
  "degree": 6,
  "colors": [0, 0, 0, 0, 0, 0],
  "edges": [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 0]],
  "node_limit": 1000000,
  "depth_limit": 256,
  "orbit_pruning": true
}
```

`graph` は単純無向グラフで、`colors` の省略時は全頂点が同色です。ループ・重複辺・範囲外頂点はエラーになります。`digraph` では `edges` に `[始点,終点,辺色]` を指定し、有向ループや異なる色の並行辺も扱えます。

`graph6` コマンドは `{"degree":4,"edges":[[0,1]]}` をエンコードし、`{"graph6":"Cl"}` をデコードして再出力します。`graph` も `graph6` 入力と `return_graph6:true` に対応します。`canonical` は指定した `generators` の群内で `object`（graph / digraph / set / tuple）を相対正準化します。`factorize` は `permutation` を強生成系の語と元の入力生成元上のSLPへ分解します。入力例・SLPの添字規約は [docs/continuation.md](docs/continuation.md#新しいjson-cli) にあります。

`structure` は `graph` と同じ入力（`edges` / `colors` / `graph6`、探索上限）で `Graph::analyze_structural` を実行し、自己同型群の位数・素因数分解（`order_factorization`）・生成元、正準ラベル、`canonical_code_kind:"structural"` の正準コードと `canonical_code_version`（構造的正準コードの版、現在 **7**）、分解の内訳 `structure` を返します。`"directed": true` を付けると `digraph` と同じ入力（`[始点,終点,辺色]`）で `ColoredDigraph::analyze_structural` を実行します。構造的コードは `graph` のコードと比較できません。`isomorphic` は `{"left":グラフ,"right":グラフ}` を受け取り、`isomorphic` と、左の各頂点を右の像へ写す `isomorphism`（非同型なら `null`）を返します。返す写像は出力前に色と全辺で再検査します。

完了時に自己同型群、元の頂点から正準位置への置換、正準コード、RBase、探索統計を返します。`canonical_code_version` は **6** です（7.0.0 の Hopcroft 精製で 5 から上がりました。版5のキーは再生成してください）。多色精製トレースは、分割が離散になった時点で、その分割を生んだセルのイベントを記録し終えて直ちに終了します。コード4以前のキー、および旧ネイティブ実現エンジンのハッシュトレースによるキーは再生成してください。`trace_pruning:false`、`orbit_pruning:false`、`coset_pruning:false` で枝刈りを無効にしても、v5の同じ正準化規則を使います。

上限到達時は非ゼロ終了し、途中結果を完全な結果として返しません。ノード数（既定100万）・深さ（既定は制限なし。探索の深さは次数を超えません。0.6.6の途中までの既定値256は、次数の大きい対称な入力を拒んでいました）に加え、JSONの `time_limit_ms` / `memory_limit_bytes` で、前処理用の外側の枠の内に要求ごとの独立ワーカーを制限します。前処理も同じ上限にするには全体のCLIフラグを使います。コマンド全体には `--time-limit-ms` / `--memory-limit-bytes` を使います。WindowsではJob Objectでワーカーと子孫のプライベートコミットを制限し、親が後処理・JSON生成まで実時間を監視します。`resources` に実プロセス計測値を返します。ライブラリAPIは入れ子の協調チェックです。他OSのハードメモリ制限を含む境界は [資源制限の仕様](docs/v6-review.md#入力と資源制限) にあります。

`perm` の入力例は `{"left":[1,0,2],"right":[0,2,1],"exponent":-3}`。積・左置換の逆元・左置換の冪を返します。成功時は標準出力にJSON、エラー時は標準エラーに診断を出力します。

`search` の例は [datasets/intersection.json](datasets/intersection.json)。`operation` は `intersection`、`centralizer`、`normalizer`、`set_stabilizer`、`tuple_stabilizer`、`set_transporter`、`tuple_transporter`。最初の3つは `other_generators`、安定化群は `points`、Transporterは `left` / `right` を受け取ります。Transporterが存在しない場合の `permutation` は `null` です。

複合オブジェクトには `structure_stabilizer`（`object`）と `structure_transporter`（`left` / `right`）を使います。数値は0始まりの点、`{"const":k}` は置換で動かない定数です。`{"set":[...]}` と `{"tuple":[...]}` は入れ子にできます。集合は重複と順序を無視し、タプルは両方を保持します。例えば、辺の集合 `{"set":[{"set":[0,1]},{"set":[1,2]}]}` の安定化群を指定した置換群の中で計算できます。

`extra_vertex_stabilizer` は `vertex_colors` と `arcs`（`[始点, 終点, 弧色]`）を取り、最初の `degree` 個の頂点上の置換のうち、追加頂点を追加頂点へ写す自己同型に延長できるものを返します。Rustでは `ExtraVertexRefiner` を `SearchProblem` に合成でき、複合オブジェクトの安定化群Refinerは `canonical_in_group` にも渡せます。

`Graph::from_graph6` / `to_graph6` は64頂点を超えるgraph6にも対応します。

Rustでは `SearchProblem` に `GroupRefiner`、`SetRefiner`、`TupleRefiner`、`Graph`、`GraphTransporter`、`ColoredDigraph`、`CentralizerRefiner`、`NormalizerRefiner` を組み合わせられます。例は [tests/refiners.rs](tests/refiners.rs) にあります。部分群探索には左右が同じ構造のRefinerを使い、異なる構造間では `transporter` を使います。

`GroupRefiner` は参照パスの安定化群軌道でPartition自体を分割し、右側では部分写像の逆代表元でラベルを引き戻します。確定したRBaseに合わせたBSGSを準備し、候補ごとのBSGS再構築を避けます。`NormalizerRefiner` は正則巡回群ならアフィン変換から正規化群を構成し、それ以外では順序対軌道の対応を途中で検査します。`dynamic_constraints:false` で途中の群制約を無効にできます。Refinerは `Send + Sync`、作業領域は探索ごとの `RefinerSession` が所有します。`analyze_parallel(&[&dyn Refiner], workers, config)` は独立した構造の正準化を入力順で返す並列バッチAPIです。外側のResourceScopeは元の期限のまま自動継承し、独自スレッドには `ResourceContext::capture` / `enter` を使います。

`canonical_in_group` は、群の軌道による動的分割と構造Refinerの精製・正確なトレース比較を単一の探索木で実行します。葉のラベルを右剰余類で正規化して、必ず指定群内の写像を返します。事前の安定化群探索と、その後の全剰余類列挙は行いません。`TupleRefiner` の重複位置パターンも正準コードに含まれます。

### 構造を利用する経路（0.6.4）

```rust
use caylex::{Graph, SearchConfig, STRUCTURAL_CANONICAL_CODE_VERSION};

// 6個のC5の非連結和：Aut = D5 wr S6、位数 10^6 * 6!。
let edges: Vec<(u32, u32)> = (0..6)
    .flat_map(|c| (0..5).map(move |v| (5 * c + v, 5 * c + (v + 1) % 5)))
    .collect();
let graph = Graph::new(vec![0; 30], &edges)?;
let result = graph.analyze_structural(SearchConfig::default())?;
assert_eq!(result.automorphisms.order().to_string(), "720000000");
assert_eq!(result.structure.union_nodes, 1);
assert_eq!(result.structure.largest_generic_search, 5);
assert_eq!(STRUCTURAL_CANONICAL_CODE_VERSION, 7);
```

`Graph::analyze_structural` は、連結成分・補グラフの成分・双子頂点の類で再帰的に分解し、分解できない部分にだけ汎用探索を使います。同型な成分はwreath積、双子の類は対称群として組み立て、生成元は元の頂点上の置換として返します。各生成元が自己同型であることを検査し、BSGSは積公式の位数で認証します。どの規則が使われたかは `structure`（`StructureStats`）に入ります。構造認識で分解できなかった片は、全体を汎用探索します。`node_limit` は全ての汎用探索の合計に対する上限です。

0.6.5では、孤立頂点を持つ片（和）と支配頂点を持つ片（結び）が交互に続く連鎖を、次数を差分更新しながら反復的に剥がします。残りが一つの成分（または補成分）であることを支配頂点（または孤立頂点）の存在で確かめた段だけを剥がし、作る節と子は再帰と同一です。閾値グラフ全体で誘導部分グラフの複製は高々一回になり、深さの上限（160）にも数えません。剥がした節の数は `structure.peeled_nodes` に入ります。

0.6.6では、どの規則も当てはまらない片（それ自身も補グラフも連結で双子が無い）について、極大強モジュールを分割精製で求めます。商は素グラフで、モジュールの正準コードで色付けして汎用探索に渡し、自己同型群を `(∏Aut(M_i)) ⋊ Aut(商)` として組み立てます（`structure.module_nodes`）。色精製が離散になる片（自己同型群が自明）ではモジュールを探しません。この判定は同型不変なので、正準コードの不変性は保たれます。

`ColoredDigraph::analyze_structural` は頂点・弧に色のある有向グラフ（ループと異なる色の並行弧を含む）を弱連結成分と双子類（両向きの弧の色の集合が等しく、他の全ての頂点との弧の色が等しい頂点の組）で再帰的に分解し、さらに極大強モジュール（両向きの弧の色の組を「ラベル」として、外の各頂点が全体に同じラベルを持つ頂点集合）で分解します。他の全ての頂点に一つのラベルを持つ頂点の連鎖は、残りを複製せずに反復で剥がします（深さの上限に数えない）。根が完全（子の間が一つの対称なラベル）なら成分と同じく同型な子の花輪積、線形（子が一列に並び、前から後ろへ一つの非対称なラベル）なら子の群の直積、素なら商を子のコードで色付けして探索します（`StructureStats::join_nodes`・`linear_nodes`・`module_nodes`）。コードは同じ版番号の下で有向グラフ同士でだけ比較できます。

**構造的正準コードの互換性:** `analyze_structural` の `canonical_code` は `STRUCTURAL_CANONICAL_CODE_VERSION = 7` に従います。版6との違いは、汎用探索（素な商や分解できない片）のコードが `CANONICAL_CODE_VERSION = 6` の精製を使うことです。`benchmarks/followup` の60件では、コードが変わったのは汎用探索を経たグラフだけでした（観察で、証明ではありません。版6のキーはすべて再生成してください）。版5との違いは分解を再帰ではなく明示的な作業スタックで辿ること（入れ子の深さに上限がなく、深さを理由に一般探索へ切り替えない）で、版5の解析で `depth_fallbacks > 0` だった無向グラフ・有向グラフだけのコードが変わります（版6では `depth_fallbacks` は常に0です）。版4と版5の違いは有向グラフの普遍頂点の連鎖を反復で剥がすこと（剥離は深さの上限に数えない）で、版4の解析で `depth_fallbacks > 0` だった有向グラフだけのコードが変わります。無向グラフのコードは版4と同一です。版3と版4の違いは有向グラフ（`ColoredDigraph`）だけで、版4の解析で `module_nodes`・`linear_nodes`・`join_nodes` のいずれかが正になる有向グラフのコードが変わります。無向グラフのコードは版3と同一です。版2と版3の違いは、版3の解析で `module_nodes > 0` となるグラフだけで、それ以外のグラフのコードは版2と同一です。版1と版2の違いは、版1の解析で `depth_fallbacks > 0` だったグラフ（深さ160を超える入れ子）だけです。`analyze` の `CANONICAL_CODE_VERSION = 6` のコードとは代表元の選び方が異なり、互いに比較できません。同じAPIのコード同士では、等しいことと同型であることが同値です。`analyze` のコードと正準ラベルの規則は7.0.0で変わりました（Hopcroft 精製）。

`Graph::isomorphism_to` は、節点数を `2n+64` に制限した直接のTransporter探索を先に行い、制限内に同型を見つけるか探索木を尽くせばそれを答えとします。制限に達した場合だけ両方の構造的正準形を比べます。返る写像は従来と異なる（同じく正しい）同型になることがあります。

探索結果のBSGSは、探索が参照パス上で数えた正確な群位数で完全性を証明します（`PermutationGroup::with_base_and_exact_order`）。呼び出し側が証明した上界を使う `with_base_and_order_bound` も公開しています。上界は推定ではなく定理でなければなりません。デバッグビルドでは認証した鎖を完全なSchreier検査にかけます。0.6.5から、この二つはまず生成元を与えられた基底の強生成系とみなし、各段に「それより前の基底点を固定する生成元」を入れて一回ずつ木探索します（点ごとの「その点を動かす生成元」の表で探索するので、疎な生成元では軌道×動かす生成元数で済みます）。軌道長の積が位数に達すれば鎖は完全で、篩もSchreier生成元の検査も行いません（`BuildStats::direct_strong_chains`）。達しなければ従来の構築に戻ります。完成後に残す逆代表元表（深さ2以上の経路）は親の行からの一回の引き写しで直接作り、前向きの表と圧縮は経由しません。

`verify` は鎖の作り方に依存しない厳密な検査です。生成元から、軌道ごとの直積・ブロック系の花輪積・原始因子（`Sym`、`Alt`、またはSchreier検査済みの小さな鎖）を組み合わせて、生成された群を含み位数の分かる群 `K` を作ります。鎖の位数が `|K|`（全生成元が偶置換なら `|K ∩ Alt|` も可）と一致すれば、各代表元が `K` に属することを確かめるだけで、受理集合が `K` そのものであることが数え上げから従います（`VerificationMethod::Overgroup`、構造は `VerificationReport::overgroup`、例 `Group(10) wr Sym(8)`）。一致しない群と、Schreier関係が少なく直接の検査の方が安い小さな鎖は、従来どおりSchreier閉包で検査します（`SchreierClosure`）。証明・反例テスト・測定は [docs/fast-verification-2026-11-26.md](docs/fast-verification-2026-11-26.md) と [docs/overgroup-and-search-2026-11-27.md](docs/overgroup-and-search-2026-11-27.md) にあります。

位数による認証はRefinerの同変性を前提にします。契約を破るユーザー定義Refinerに備えて、Cargoの機能 `audit-certificates`（`caylex` または `caylex-bsgs`）を有効にすると、リリースビルドでも認証した全ての鎖に完全なSchreier検査を行います（`PermutationGroup::CERTIFICATES_AUDITED`）。安価な確率的検査として `PermutationGroup::audit_sample(標本数, 種)` は生成された群の乱元（product replacement）を篩い、不完全な鎖を高い確率で検出します（証明ではありません）。

`intersection` は一方が他方を含むとき、`normalizer` は `G` が `H` を正規化するとき、`centralizer` は両者の生成元が全て可換なとき、探索せずに答えを返します（`stats.early_exits == 1`、`nodes == 0`、`group_rebuilds == 0`）。`NormalizerRefiner` は正則初等可換群（階数2以上）に対し `PermutationGroup::regular_elementary_abelian_normalizer` で `AGL(d,p)` を構成します。`PermutationGroup::order_factorization` は各段の軌道長を分解して群位数の素因数分解を返し、`minimal_block_systems` は点安定化群の軌道ごとに一点だけを調べます。

**部分群相対正準キーの互換性:** 相対正準化の選択規則は `(精製トレース, 構造コード)` となり、`RELATIVE_CANONICAL_CODE_VERSION = 3` です（7.0.0 で 2 から上がりました）。従来の `canonical_in_group` で保存したキーは再生成してください。相対正準化の群軌道精製は正準順序の一部なので、`dynamic_constraints:false` でも維持します。

最新の改善と検証結果は [docs/v6-review.md](docs/v6-review.md)、相対正準化を共通探索へ移した設計は [docs/supplement-p0.md](docs/supplement-p0.md) にまとめています。`caylex dr analyse` / `profile` / `joint` もCaylexの完全自己同型群と集合安定化群に接続し、`joint` は一つの自己同型群を共有します。

## 圏論の層（`category/`）

C-set の同型・自己同型群・正準形から始める圏論の計算機を、エンジンとは別のフォルダ [`category/`](category/README.md) に置いています。依存は `category/` → `crates/` の一方向だけで、エンジン（`crates/` とファサード `caylex`）は圏論のクレートを参照も再公開もしません。

## 設計と検証

11個の機能クレートと最上位の `caylex` ファサードに分離しています:

| クレート | 内容 |
|---|---|
| `caylex-resource` | プロセスメモリ計測と独立ワーカーのOS制限。Win32 FFIを隔離 |
| `caylex-core` | エラー、次数検証、正確な群位数 |
| `caylex-permutation` | 検証済み `Box<[u32]>` 置換 |
| `caylex-bsgs` | 生成元arena、Schreier木、決定的Schreier–Sims、巨大群の判定と位数で認証する乱択Schreier–Sims、所属・安定化群 |
| `caylex-backtrack` | 分割、疎集合、Refiner、精製トレース、RBase、軌道配列。BSGSに依存しない探索 |
| `caylex-graph` | 無向/辺色付き有向CSRグラフのRefiner、正準化、探索完了後のBSGS構築 |
| `caylex-search` | 群所属・集合・タプル等のRefinerと、群演算のAPI |
| `caylex-cli` | JSONインターフェースと `dr` コマンド |
| `caylex-realization` | Caylexの群・グラフと実現理論の接続、有限ホストの解析・判定 |
| `rust_drlib` | 取り込んだ実現理論、軌道前層、同時実現、探索 |
| `condense` | 取り込んだ検証済みグラフ型・実現クラス・互換CLI |

現行の改修と制約は [docs/v6-review.md](docs/v6-review.md)、実現理論の使い方は [docs/realization.md](docs/realization.md)、先行段階の不変条件は [docs/design.md](docs/design.md)、Voleの参照箇所と依存ライセンスは [licenses/README.md](licenses/README.md) にあります。Voleはコミットを固定してソースを読み、構造を参考にしました。Caylex中核は独自実装です。実現理論の取り込み元にはMITの表示を保持しています。

```powershell
python scripts/verify_gap.py --random-cases 128 --output results/gap.json
python scripts/verify_refiners_gap.py --output results/refiners-gap.json
python scripts/verify_audit2_gap.py --output results/transitive-gap.json
python scripts/verify_realization_gap.py --output results/realization-gap.json
python -X utf8 scripts/validate_v5.py --date 2026-11-09 --label review --benchmark-report docs/validation/performance-review-2026-11-09.json
```

GAPのコンソール実行ファイルとDigraphsが必要です。WindowsのGAP標準配置は自動検出し、それ以外は `--gap <実行ファイル>` または `GAP_BIN` を指定します。`--caylex` で比較するバイナリも指定できます。Digraphsなしでは明示的に `--skip-graphs` を指定し、レポートにもスキップを記録します。

改修後のGAP 4.16.1照合: 139群・1112所属照会・392点安定化群・128置換演算ケース・134無向グラフが一致しました。追加で60件の群演算結果、24件のTransporter、20件の辺色付き有向グラフを照合しています。さらに推移群の回帰問題を含む10件の群計算が一致しました。[中核の結果](docs/validation/gap-review-2026-11-09.json)、[Refinerの結果](docs/validation/refiners-gap-review-2026-11-09.json)、[推移群の結果](docs/validation/transitive-gap-review-2026-11-09.json)。実現解析200件（非空コピー型145件）、相対安定化群30件、入力SLP3件もGAPと一致しました。[実現理論](docs/validation/realization-gap-review-2026-11-09.json)、[相対正準化とSLP](docs/validation/continued-gap-review-2026-11-09.json)。Debug・Release各184件（doctest含む）が成功し、fmtと全ターゲットClippyも通過しています。0.6.5ではDebug・Release各219件が成功し、上記の全GAP照合（構造的コード版2の155対を含む）を同じ最終バイナリで再実行して一致しました（[検証manifest](docs/validation/checks-sgs-2026-11-16.json)）。{{README_066}}Rust側では実現理論の全6頂点グラフの総当たり検査に加え、共役した3種類の群それぞれで全1,024グラフの相対正準化を独立な全列挙と照合しています。

## 性能測定

```powershell
New-Item -ItemType Directory -Path results -Force | Out-Null
cargo +stable-x86_64-pc-windows-gnu bench --bench engine --locked --offline |
    Set-Content results/rust.csv -Encoding utf8
python scripts/benchmark_gap.py --rust-csv results/rust.csv --output results/comparison.json
cargo +stable-x86_64-pc-windows-gnu bench --bench workloads --locked --offline |
    Set-Content results/workloads.csv -Encoding utf8
python scripts/benchmark_deep_gap.py --rust-csv results/workloads.csv --output results/deep-gap.json
```

Linux等では通常の `cargo bench --bench engine --locked > results/rust.csv` を使えます。両実装が同じ [JSON生成元](datasets/benchmark_groups.json) を読み、起動・入力処理を除外して構築と所属判定を分離します。既定は7回の中央値です。変更する場合は `CAYLEX_BENCH_REPEATS` と `--repeats` を同じ値にします。

現行の仕様・検証と制約は [docs/v6-review.md](docs/v6-review.md)、前段階の測定記録は [docs/audit4.md](docs/audit4.md)、[docs/audit3.md](docs/audit3.md)、[docs/audit2.md](docs/audit2.md) にあります。最終バイナリとソース・全GAPレポートの対応は [検証manifest](docs/validation/checks-review-2026-11-09.json) で確認できます。V5の測定ではS8^3の候補検査数を418から172へ減らしました。0.6.1では同じハーネスで19ケースを各9回測定し、高冗長S6の構築を元V6の791µsから230µsへ改善しました。V5より遅いケースも残るため、[全試行とメモリ比較](docs/validation/performance-review-2026-11-09.json) に全結果を保存しています。`storage_bytes_lower_bound` は主要配列の格納量の下限、`peak_transversal_cache_bytes` は構築中の代表元配列の最大値です。Vec容量・allocator・プロセスRSSを表すものではありません。Rust化による一般的な高速化は主張しません。

## 現在の範囲

基本的な群演算を共通のRefiner探索に接続していますが、一般に大規模入力へ適するとは限りません。群所属には動的セル分割を使います。一般の正規化群には不完全なorbital制約と葉での厳密な判定を使い、orbital表は100万順序対までです。正則巡回群の正規化群は別の厳密な経路で構成します。任意の群で短いRBaseや多項式時間を保証するものではありません。入力生成元上のSLP分解（`InputGeneratorSlp`）、Jerrumフィルタ（`jerrum_filter`）、局所隣接基底交換（`with_adjacent_base_swap`）、右剰余類API（`RightCoset`）、部分群相対正準化（`canonical_in_group`）を備えます。Voleの深さ付きグローバル軌道管理・一般のグラフスタック、近線形のモジュラー分解、位数が分からず巨大群でもない群の乱択BSGSとその厳密な検査（Schreier–Todd–Coxeter–Simsなど）、外部証明書、Todd–Coxeter、Knuth–Bendix、行列群、単一探索木の並列化は未実装です。実現解析ではCaylexの集合安定化群と任意精度の位数を使い、コピー軌道のBFSを避けます。取り込んだ `PermGroup` のBSGSもCaylexへ接続しました。グラフ正準化とTupleOrbitsもCaylexへ統合しました。ハードメモリ制限はWindowsのみ実装し、他OSでは要求を明示的に拒否します。全ワークスペースはMITで、取り込み元の著作権表示を保持し、各パッケージは `publish = false` にしています。
