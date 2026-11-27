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
| [`caylex-fincat/`](caylex-fincat) | 合成表を持つ有限圏、Aut(C)、正準形、骨格による同値判定。置換群の `BG` と、そこから出る関手（`G`-集合を含む）を射の列挙なしに扱う | Phase 1b を実装（2026-11-27、[記録](docs/phase1b-2026-11-27.md)）。格納・検証・Aut(C) を再設計し、`BG` を追加（同日、[記録](docs/performance-2026-11-27.md)）。三項構造の細分化器、分岐セルの選択、`Aut(BG)` と `BG ≅ BH` をエンジン側に実装（同日、[記録](../docs/autgroup-2026-11-27.md)） |
| `caylex-fpcat/` | 有限表示圏、語の問題、Kan 拡張 | 未着手（Phase 2〜3） |
| `caylex-homsearch/` | C-set 準同型の制約充足 | 未着手（Phase 4） |

進捗と検証の記録は [`docs/`](docs) に置く。
