# Caylex category — 圏論の計算機

このフォルダは、Caylex の上に建てる**圏論の層**である。置換群とグラフの計算エンジン（リポジトリ直下の `crates/`）とは、次の規則で分けている。

## 分離の規則

1. **場所。** 圏論のクレートとその文書は `category/` の下にだけ置く。`crates/` には置かない。クレート名は `caylex-cset` のように、何の圏論的対象を扱うかで付ける。
2. **依存の向き。** `category/*` は `crates/*`（`caylex-core`、`caylex-permutation`、`caylex-bsgs`、`caylex-graph` など）に依存してよい。逆は禁止する。エンジンは圏論を知らない。ファサード `caylex` も圏論のクレートを再公開しない。
3. **エンジンを変えない。** 圏論の都合でエンジンの API や挙動を変えたくなったら、まず提案として文書に書く。変更するなら、エンジン側の変更として別に扱う。エンジンの正準コードの版や性能の保証を、圏論の側から崩さないためである。
4. **層ごとのエラーと版。**
   - 各クレートは自分の `Error`（`#[non_exhaustive]`、エンジンのエラーは `Engine` として包む）を持つ。
   - 正準コードには自分の版（`CSET_CANONICAL_CODE_VERSION` など）を持つ。そのうえで、依存するエンジンのコードの版を併記する。
5. **検査を通った値だけを作れる型。**
   - スキーマや C-set のように公理や等式を満たすべき値は、検査する構築子（`SchemaBuilder::build`、`ValidatedCSet::new`）からしか作れないようにする。
   - 計算結果の同型写像は、返す前に定義どおりに検算する。

ワークスペースは共有している（`Cargo.toml` の `members = ["crates/*", "category/caylex-*"]`）。fmt、clippy、テストは一括で回る。

## 構成

| パス | 内容 | 状態 |
|---|---|---|
| [`docs/architecture.md`](docs/architecture.md) | 設計（帰着の数学、クレート構成、証明書、ロードマップ） | 2026-11-26 の改訂案 |
| [`caylex-cset/`](caylex-cset) | C 固定の（属性つき）C-set の同型、自己同型群、正準形 | Phase 1 の核を実装（2026-11-27、[記録](docs/phase1-2026-11-27.md)） |
| [`caylex-fincat/`](caylex-fincat) | 合成表を持つ有限圏、Aut(C)、正準形、骨格による同値判定。置換群の `BG` と、そこから出る関手（`G`-集合を含む）を射の列挙なしに扱う | Phase 1b を実装（2026-11-27、[記録](docs/phase1b-2026-11-27.md)）。格納・検証・Aut(C) を再設計し、`BG` を追加（同日、[記録](docs/performance-2026-11-27.md)）。三項構造の細分化器、分岐セルの選択、`Aut(BG)` と `BG ≅ BH` をエンジン側に実装（同日、[記録](../docs/autgroup-2026-11-27.md)）。関手、自然変換、copresheaf、`Δ`・`Σ`・`Π` の移送、要素の圏、同値性の判定を追加し、生成系を既約な射から選ぶようにした（同日、[記録](docs/functors-2026-11-27.md)） |
| [`caylex-fpcat/`](caylex-fpcat) | 有限表示圏（無限でもよい）：Knuth–Bendix 完備化による語の問題と合流の証明書、hom 集合の大きさ（無限の判定を含む）、Todd–Coxeter による列挙、表示の間の関手、`Δ` と `Σ` の移送 | Phase 2〜3 の核を実装（2026-11-27、[記録](docs/functors-2026-11-27.md)）。`Π`、停止しない表示の扱い、外部実装との照合は残る |
| `caylex-homsearch/` | C-set 準同型の制約充足 | 未着手（Phase 4） |

進捗と検証の記録は [`docs/`](docs) に置く。調査（外部の文書や実装の確認、測定、不具合の原因の追跡）は、結論だけでなく、問い、方法、観測、解釈を分けて md に残す（例：[`docs/investigations-2026-11-27.md`](docs/investigations-2026-11-27.md)）。
