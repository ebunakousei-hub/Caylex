# 現行実装を再監査した改修（2026-11-09）

ユーザーが進めたV5のソースを基準に、残っていた探索葉の無駄、BSGSの重複関係、CLIの接続を改善した。バージョンは0.5.0 / engine 5。通常の正準コードは5、部分群相対正準コードは2を維持する。今回の改修でキーの選択規則は変更していない。

## 既存の改善を維持

改修開始時点で `canonical_in_group` は `CanonicalAction` を介して共通Searchに統合されていた。動的な群軌道分割と構造精製・トレースを一つの探索木で使い、右側の像を代表元で引き戻し、葉のラベルを右剰余類で正規化する。旧 `CosetSearch` のノードごとの再構築には戻していない。

`canonical_tuple` のBFSと次段への一回の基底変更、局所隣接基底交換、入力生成元上のSLP、自己ループ色署名、時間・主要配列メモリの探索上限も既存の実装を保持した。改修開始時のRustソース・マニフェスト等は `.reference/before-continuation-2026-11-09` に保存している。

## 今回修正した箇所

### 葉での不要な置換生成・所属検査

`Search::leaf` の `self.single` による適格条件の迂回を除去した。Transporterでも参照トレースとの一致可能性、トレース長、基底プレフィックスの対応を先に確認する。参照順序の逆配列を一度作って使い、条件を満たす葉だけで像配列・置換を作り、Refinerの厳密な判定を呼ぶ。`rejected_leaves` はその判定が実際に拒否した場合だけ加算する。

回帰例は同じ6頂点3正則の `K3,3` と三角柱グラフ。`trace_pruning:false` でも葉まで到達しつつ、非対応なトレースから置換や葉の検査を作らないことを確認した。

### 正当性を保つSchreier関係の省略

「基底点を固定する入力生成元を上段から削除する」変更は採用していない。例えば `(0 1)` の群に `(1 2)` を加えると、後者は点0を固定するが、点0の軌道を3点へ広げるために必要である。全体の `orbits()` の計算法を変えるだけでは、この問題は解決しない。

代わりに、基底点を固定する生成元 `s` がその段のSchreier木の全辺ラベルと可換かを検査する。可換なら全横断元 `t_x` とも可換であり、各関係 `t_x s t_x^-1` は基底点で処理済みの `s` に等しい。基底点の関係をsiftした後、残る同一関係を省略する。判定を段・生成元ごとに記憶し、軌道が成長した場合には可換という判定を再検査する。

同じ [生成元データ](../datasets/benchmark_groups.json) と改修開始時のReleaseバイナリで比較した候補検査数:

| 群 | 改修前 | 改修後 | 可換性で省略した関係 |
|---|---:|---:|---:|
| S12 | 84 | 84 | 0 |
| S24 | 318 | 318 | 0 |
| A16 | 143 | 143 | 0 |
| C257 | 1 | 1 | 0 |
| D128 | 129 | 129 | 0 |
| S8^3 | 418 | 172 | 246 |

これは操作数の比較であり、実時間の高速化率ではない。可換性検査自体にも費用がある。[比較記録](validation/relations-continuation-2026-11-09.json) は両バイナリと入力のSHA-256を含む。追加テストでは、非連結な直積の全要素、基底変更後のSLP、生成元の追加によるS6への拡張も検証した。

### 実現理論の3コマンドを中核へ接続

`caylex dr analyse` / `profile` / `joint` はCaylexの完全自己同型群と集合安定化群を使う。コピー全体の軌道BFSで推移性を判定せず、厳密な群位数と集合安定化群の位数の積で判定する。`joint` はホストの完全自己同型群を一度だけ求め、各プローブで共有する。

JSON出力の `backend` は `"caylex"`、`aut_order` は任意精度の十進文字列。`profile` の軌道前層・TupleOrbitsや型の処理は取り込んだ実現理論を使う。残りの `dr` コマンドと `condense dr` は従来の互換経路を保持する。

新しい `analyze_native` / `analyze_family` はホスト64頂点という互換モデルの制限を持たないが、プローブは1〜7頂点で、計算量と探索上限に従う。JSONの `caylex realize` と `analyze(&Graph, &Graph, ...)` は引き続きホスト64頂点まで。コピー計数に必要な順序付き埋め込み数の上限がu128を超える入力は、計数前にエラーにする。SearchConfigの資源制限は各Caylex探索に適用され、ネイティブのコピー計数全体やOSのRSSを制限するものではない。

## 新しいJSON CLI

各コマンドはJSONファイル、標準入力 `-`、要求の配列に対応する。点・SLPの参照は0始まりで、積はGAPの右作用規約。

```powershell
.\target\release\caylex.exe canonical datasets/relative-dihedral-path4.json
.\target\release\caylex.exe factorize datasets/factorization-input-slp.json
'{"degree":4,"edges":[[0,1],[1,2],[2,3],[3,0]]}' | .\target\release\caylex.exe graph6 -
'{"graph6":"Cl","return_graph6":true}' | .\target\release\caylex.exe graph -
```

`canonical` は外側の `degree` / `generators` と、内側の `object` を受け取る。`object.kind` は `graph`（既定）、`digraph`、`set`、`tuple`。グラフは既存と同じ `edges` / `colors`、集合・タプルは `points` を指定する。内側で省略した次数は外側から継承し、次数の矛盾や不正なkindの型はエラーにする。返す `canonical_label` は指定群内にあり、`stabilizer_generators` は指定群内の構造安定化群を生成する。上のD4とパスの例では安定化群の位数は2。

相対コードには `canonical_code_kind:"relative"` と `canonical_code_version:2` を付ける。固定した同じ作用群についてキーを比較し、通常のグラフ正準コード5とは混ぜない。探索上限到達時に部分結果を完全な結果として返さない。

`factorize` は `member`、`strong_word`、`strong_generators`、`input_slp`、評価結果 `evaluation` を返す。`strong_word` は返却した強生成系への符号付き1始まり参照。入力生成元上のSLPでは、単位元・重複を含め元の生成元位置を保ち、`input(index)`、`identity`、`compose(left,right)`、`inverse(value)` を命令順に評価して `output` の命令を結果とする。生成元と命令の添字は0始まり。非所属なら `member:false`、語とSLPはnull。長大な積の語への展開はしない。

`graph6` は既存の頂点ラベルを保ってエンコード・デコードする。正準ラベルの計算は `graph` で行う。`graph` / `canonical` の無向グラフ入力も `graph6` 文字列を受け付ける。`edges` / `colors` との併記や次数の不一致はエラー。複数の頂点色をgraph6へ無断で落とさない。300頂点の往復も検査した。

## 最終検証

GNU Rust 1.99.1、GAP 4.16.1 / Digraphsで実行。Debug・Release各165件（doctest含む）、fmt、全ターゲットClippyの警告ゼロが成功した。

Rustの追加検査では、共役したD5・A5・S3×S2について、5頂点の全1,024グラフずつ、計3,072入力を相対正準化した。独立な群要素全列挙と比べて安定化群の位数、コードと群軌道の対応、すべての群要素による移し替えでのコード不変性、群内の返却ラベルおよび実際の輸送写像を検証した。枝刈りを無効にした比較も含む。

GAPによる独立照合:

| 対象 | 照合数 | 記録 |
|---|---|---|
| BSGS・置換・無向グラフ | 139群、1,112所属、392安定化群、128置換、134グラフ | [中核](validation/gap-continuation-2026-11-09.json) |
| Refiner | 60部分群、24Transporter、20有向色付きグラフ | [Refiner](validation/refiners-gap-continuation-2026-11-09.json) |
| 推移群の回帰問題 | 10件の群の等号 | [推移群](validation/transitive-gap-continuation-2026-11-09.json) |
| 実現解析 | 200件、うち非空の型145件 | [実現理論](validation/realization-gap-continuation-2026-11-09.json) |
| 大位数・自己ループ | K35上のK7等、35!を用いた解析と制限作用 | [大位数](validation/large-order-gap-continuation-2026-11-09.json) |
| 相対正準化・分解 | 30安定化群の等号・ラベル所属、3入力SLPの評価 | [追加照合](validation/continued-gap-continuation-2026-11-09.json) |

[検証manifest](validation/checks-continuation-2026-11-09.json) にソース・実行ファイル・各GAPレポートのSHA-256をまとめた。同じソースとバイナリで全照合を通った後にのみmanifestを作成する。再実行:

```powershell
python -X utf8 scripts/validate_workspace.py --date 2026-11-09
python -X utf8 scripts/compare_relations.py --before .reference/continuation-baseline-target/release/caylex.exe --output docs/validation/relations-continuation-2026-11-09.json
```

群論エンジンの未実装領域と一般的な制限は [README](../README.md#現在の範囲)、実現理論の境界は [realization.md](realization.md) を参照。GAPに対する一律の高速化や、大きな群に対する多項式時間は主張しない。
