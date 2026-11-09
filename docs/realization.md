# グラフの実現理論とCaylex

ユーザーの `C:\Users\feruy\Desktop\graphtheory\rust` にあるRust実装を、Caylexのワークスペースに組み込んだ。外部フォルダーへのpath依存や実行時の参照はない。取り込み元は変更していない。

| 配置 | 内容 |
|---|---|
| `crates/drlib` (`rust_drlib`) | コピー、型 `(H,pi)`、実現解析、軌道前層、同時実現、全探索・coset探索・DPLL |
| `crates/condense` (`condense`) | 検証済み有限グラフ・誘導埋め込み・実現クラス、コピー列挙、従来CLIと外部drscan接続 |
| `crates/caylex-realization` | Caylexのグラフ・置換群との変換、Caylexの完全自己同型群を使う解析・判定 |

最上位ライブラリからは `caylex::realization` として利用する。取り込み元のMITライセンスと著作権表示を両パッケージに保存し、元ファイルのSHA-256を [取り込み記録](../licenses/realization-origin.json) に記録した。取り込み元の実装・数学的成果をCaylexの新規成果として主張しない。

## まず使う

```powershell
cargo +stable-x86_64-pc-windows-gnu build --release --workspace --locked --offline
.\target\release\caylex.exe realize datasets/realization-edge-cycle4.json
.\target\release\caylex.exe realize datasets/realization-check.json
.\target\release\caylex.exe dr profile --probe A_ --host Cl
.\target\release\caylex.exe dr joint --probes Bo,Bw --host Cz
.\target\release\condense.exe dr analyse --probe A_ --host Cl
```

最初の入力では、プローブは辺 `K2` (`A_`)、ホストは4サイクル (`Cl`)。コピー数4、完全自己同型群の位数8、コピーへの推移性と頂点被覆がともに真、制限作用の群は位数2、融合分割は `[0,0]` になる。

`caylex realize` は既存のJSON方式で、単一入力・入力配列・標準入力 `-` を受け付ける。

```json
{
  "operation": "analyze",
  "probe_graph6": "A_",
  "host_graph6": "Cl",
  "node_limit": 1000000,
  "depth_limit": 256
}
```

コピー数と自己同型群位数は十進文字列。出力の `marking` はプローブからホストへの一つの誘導埋め込みで、`subgroup_generators` と `fusion_partition` はこの同じマーキングを使う。コピーに推移的でない場合も観測された作用を出力するが、`copy_transitive:false` が示すとおり、それを要求クラスの実現とは判定しない。

指定した型の判定には `operation: "check"` を使う。

```json
{
  "operation": "check",
  "host_graph6": "Cl",
  "spec": {
    "realization_class": "R1+",
    "probe_graph6": "A_",
    "subgroup_generators": [[1, 0]],
    "fusion_partition": [0, 0]
  }
}
```

`R(Y,H)`、`R1(Y,H)`、`R+(Y,H,pi)`、`R1+(Y,H,pi)` を区別する。`1` は頂点被覆を要求し、`+` は指定融合分割を要求する。省略した条件が偽であることは要求しない。Hとpiを別々に照合せず、Aut(Y)による一つの同時共役で比較する。結果はこのホストに関するものであり、`matches:false` を全ホストでの非実現可能性とは解釈しない。

## Rust API

```rust
use caylex::{realization as dr, SearchConfig};

let probe = dr::from_graph6("A_")?;
let host = dr::from_graph6("Cl")?;
let analysis = dr::analyze(&probe, &host, SearchConfig::default())?;
assert_eq!(analysis.result.ncopies, 4);
assert!(analysis.result.t && analysis.result.c1);
assert_eq!(analysis.automorphisms.order().to_string(), "8");
```

`analyze` はCaylexでホストの**完全**自己同型群とコピーの集合安定化群を計算する。群位数の厳密な積の比較でコピー推移性を判定し、安定化群の生成元を制限してHを得る。コピー軌道の全体BFSは行わない。非連結プローブで補グラフを探索するときも、補グラフの自己同型群は同じなので使える。任意の部分群を完全自己同型群の代用として実現解析へ渡すことはしない。

`to_native_graph` / `from_native_graph`、`to_native_group` / `from_native_group` で相互変換する。置換の像はともに0始まりで、ネイティブ群計算とCaylexはGAPの右作用規約。`condense` の検証済み型にある別の合成APIは元の仕様を保持しており、変換は合成の呼び出しではなく像配列によって行う。

型付き要求は `TypeSpec::validate` が返す `RealizationRequest` を `check` へ渡す。グラフ、群、融合の整合性検証を省略しない。

軌道前層は `orbit_presheaf(&native_host, &caylex_group, limit)` で構築する。全生成元がホストの自己同型かを検査する。このAPIでは意図的に任意の部分群 `G <= Aut(B)` を許し、`Emb(A,B)/G` を扱う。ホストは呼び出し側が所有する。得た前層を `native::category::Realization::from_analysis`、`profile`、`check_naturality` へ接続できる。

## 元の機能と境界

`caylex dr analyse` / `profile` / `joint` はCaylexの完全自己同型群と集合安定化群で解析し、`joint` では一つの完全自己同型群を共有する。出力は `backend:"caylex"` と厳密な十進文字列 `aut_order` を含む。`profile` の前層・TupleOrbitsは取り込んだ理論を使う。

残りの `caylex dr` コマンドと `condense dr` はネイティブの互換CLIを呼ぶ。`types`、`joint-scan`、`scan`、`missing`、`target`、`verify`、`config` を保持した。`--help` で各オプションを確認できる。V5では `PermGroup` の基底・所属・点安定化群・全要素列挙もCaylexへ接続した。V6では互換経路のグラフ自己同型・正準化もCaylexの厳密トレースへ移し、TupleOrbitsの安定化群と輸送もCaylex BSGSへ接続した。旧ハッシュトレースによるネイティブ正準キーは再生成する。`native::aut::CANONICAL_BACKEND_VERSION` は2。小規模な独立閉包やGAPも引き続き照合に使う。

`condense realize copies` は予算付きの独立なコピー列挙。予算到達時の不完全フラグを保持する。従来の `condense realize analyze/check` は外部drscan用の互換経路で、必要なら `--backend` または `CONDENSE_DRSCAN` を指定する。Caylexには外部のdrscan・GAP・nautyの実行ファイルを同梱しない。`caylex realize` の有限ホスト判定には外部実行ファイルは不要である。大きなグラフの生成にはネイティブCLIが任意で `geng` を使う。

`analyze(&Graph, &Graph, ...)` と `caylex realize` はプローブ1〜7頂点、ホスト64頂点以下、単純無向の無色グラフを扱う。Caylexグラフの頂点色が異なる場合は、無断で色を捨てずエラーにする。`analyze_native` / `analyze_family` および上記3つの `caylex dr` コマンドにはホスト64頂点の制限はない。プローブは1〜7頂点で、探索上限・整数仕様・列挙費用が適用される。コピー計数の上限となる順序付き埋め込み数がu128を超える場合は計数前に拒否する。

ライブラリの `SearchConfig` は外側のResourceScopeを維持する協調チェックであり、任意のネイティブ再帰を強制停止しない。CLIの `--time-limit-ms` / `--memory-limit-bytes` は独立ワーカーでコピー計数・前層・後処理まで監視する。Windowsのメモリ制限はOSによるプライベートコミットの上限。仕様は [現行の資源制限](v6-review.md#入力と資源制限) を参照。取り込み元の群位数APIはu128で飽和する仕様を保持し、Caylex自身の群位数は任意精度のままにしている。接続APIのホスト上限64では64!もu128を超え得るので、公開する完全群位数はCaylex側を使う。互換APIの飽和表示値は群位数の証明・安定化群の割り算に使わず、内部計算はCaylexの任意精度のまま行う。完全・空ホストのコピー計数には適合する場合に二項係数を使う。

共通RefinerはSend+Syncだが、取り込み元の軌道前層・tupleキャッシュにはRc/RefCellを使う型も残る。実現理論全体のスレッド共有や一つの前層計算の並列化は追加していない。

## 統合時に修正した入力境界

取り込み元の `FiniteGraph::from_graph6` は上三角を行順に読む箇所があり、ネイティブ実装とgraph6の標準の列順で辺ラベルが食い違った。Caylex内のコピーでは列順へ修正した。自己同型群や融合を指定する入力ではラベルの一致が必要なので、単なる同型性のテストでは足りない。

ネイティブgraph6パーサーも、確保前に文字範囲、宣言次数と長さ、末尾paddingを検証するようにした。短い不正ヘッダーで大きな配列を作ったり、バイトの減算でpanicしたりしない。5頂点以下の全1,100グラフを全ての辺ラベルまで両モデルと照合し、64頂点の長いヘッダーも検査している。

## 検証

元の79テストをワークスペースで実行する。追加の統合テストでは、小規模ホストに対するネイティブ解析、Caylex接続解析、独立な部分集合列挙を比較し、四つの実現クラス、同時マーキング、前層の自然性、入力拒否と上限エラーを確認する。

```powershell
cargo +stable-x86_64-pc-windows-gnu test --workspace --locked --offline
cargo +stable-x86_64-pc-windows-gnu test --release --workspace --locked --offline
python scripts/verify_realization_gap.py --output results/realization-gap.json
```

GAP照合は、独立に列挙した誘導コピーに対して、GAP/Digraphsの完全自己同型群、コピーへの推移性、コピーの集合安定化群の制限作用H、同じマーキングの融合piを検査する。[検証記録](validation/realization-gap-review-2026-11-09.json) を参照。有限ホストの確認を一般的な存在・非存在や算術的実現の証明とはしない。

現行の変更、Debug・Release各184件の検査とGAP照合、検証manifestは [v6-review.md](v6-review.md) を参照。大位数の実現解析も独立に照合している。

色付きグラフの完全な正準形には `native::aut::try_canonical_colored_form` が返す `CanonicalColoredGraph` を使う。旧 `try_canonical_form` のSome(colors)は拒否する。自己同型部分群の包含は `verify_automorphism_subgroup`、完全群との等号は `try_verify_full_automorphism_group` で検査する。詳細は [レビュー対応](v6-review.md#色付き正準形と検証api) を参照。
