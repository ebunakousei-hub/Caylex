# 参照ソースと依存関係

## Vole

参照: [peal/vole](https://github.com/peal/vole)、コミット `37df59049f4e40ce9b1dde3ca4a0544984dba2dc`。取得した `LICENSE` と `rust/Cargo.toml` の指定は **MPL-2.0**。作業用の取得先 `.reference/vole` は `.gitignore` に含め、Cargo依存や配布用ソースにはしていない。

| 読んだソース | 設計への反映 |
|---|---|
| [perm/mod.rs](https://github.com/peal/vole/blob/37df59049f4e40ce9b1dde3ca4a0544984dba2dc/rust/src/perm/mod.rs) | 像配列と逆元保持のコストを検討。Caylexは固定次数の `u32` 配列、arena内の逆元ペア、GAPの右作用規約を選択 |
| [partition_stack.rs](https://github.com/peal/vole/blob/37df59049f4e40ce9b1dde3ca4a0544984dba2dc/rust/src/vole/partition_stack.rs) | 頂点・逆位置・セル情報の配列と、splitの巻き戻し |
| [backtracking.rs](https://github.com/peal/vole/blob/37df59049f4e40ce9b1dde3ca4a0544984dba2dc/rust/src/vole/backtracking.rs) | 保存・復元の責務。Caylexはセル境界のsplitだけを巻き戻し、セル内移動は戻さない |
| [search/mod.rs](https://github.com/peal/vole/blob/37df59049f4e40ce9b1dde3ca4a0544984dba2dc/rust/src/vole/search/mod.rs) | 洗練・分岐・解の検査の分離 |
| [solutions.rs](https://github.com/peal/vole/blob/37df59049f4e40ce9b1dde3ca4a0544984dba2dc/rust/src/vole/solutions.rs) | 発見済み自己同型を軌道へ統合する。Caylexは探索中にBSGSを作らず、完了後に1回作る |
| [unionfind.rs](https://github.com/peal/vole/blob/37df59049f4e40ce9b1dde3ca4a0544984dba2dc/rust/src/datastructures/unionfind.rs) | 配列での軌道照会の参考。Caylexは深さ付き親木とは異なり、各ノードの固定プレフィックスに対するフラットラベルとsmall-to-large統合を独自実装 |
| [trace.rs](https://github.com/peal/vole/blob/37df59049f4e40ce9b1dde3ca4a0544984dba2dc/rust/src/vole/trace.rs) | symmetry/canonicalの両可能性がなくなった枝を精製途中に落とす。Caylexはハッシュでなく厳密なイベント列を比較 |
| [refiner_store.rs](https://github.com/peal/vole/blob/37df59049f4e40ce9b1dde3ca4a0544984dba2dc/rust/src/vole/refiners/refiner_store.rs) | 共通Refinerで群所属・集合/タプル・グラフ等を合成。Voleの全refinerや追加頂点は未実装 |

このコミットの `rust/src/perm/stabchain.rs` は主に構造体と未実装箇所であり、完成したSchreier–Simsの移植元にはしていない。CaylexのBSGSは、Schreier生成元の閉包とsiftを数学的定義から独自実装した。上表もソースのコピーや行単位の翻訳を表すものではない。

数学的背景: Jefferson, Pfeiffer, Waldecker, Wilson, [Permutation group algorithms based on directed graphs](https://arxiv.org/abs/2106.13132)。Voleの機能・速度と同等であるとは主張しない。

## GAP / Digraphs

GAP 4.16.1を外部プロセスとして実行。GAPのローカル `lib/stbc.gi` のライセンス指定は `GPL-2.0-or-later`。本体へのコード取り込みやGAPへのリンクは行っていない。GAPの作用規約、安定化群列と確実性オプションについて、同梱リファレンス第43章を確認した。

`StabChain(G, rec(random:=1000))` は確実性保証付きの検証を指定する。これは乱数禁止の指定ではなく、高次数ではseedを固定したランダム化構築と正確な検証を組み合わせる。グラフはインストール済みDigraphsの `AutomorphismGroup` と比較する。GAP本体・Digraphs・その依存ライブラリは本プロジェクトの配布物に含めない。

## ユーザーの実現理論

`C:\Users\feruy\Desktop\graphtheory\rust` の `drlib` と `condense` を、ユーザーの依頼により `crates/` へ取り込んだ。両Cargo.tomlはMITを指定し、元の `LICENSE`（Copyright (c) 2026 ebunakousei-hub）をそれぞれのディレクトリに保存した。[取り込み記録](realization-origin.json) に元ファイルのSHA-256を保存する。元プロジェクトは変更していない。パーサーの境界修正・ワークスペース設定・rustfmtを適用した。新しい接続層は `caylex-realization`。実現理論の数学的成果は取り込み元に由来する。

## Cargo依存

群計算・グラフ探索の数学アルゴリズムは内部実装。V6のOS資源制御では `windows-sys` を直接使う。実現理論の取り込みに伴い `anyhow`、`clap`、`serde` 等を追加した。以下はCargo.lockとローカルのCargoメタデータから取得した全29外部パッケージで、必ずしも全てが各バイナリへ組み込まれるわけではない。[機械可読の一覧](dependencies.json) も保存した。

| パッケージ | バージョン | SPDX指定 |
|---|---|---|
| anstream | 1.0.0 | MIT OR Apache-2.0 |
| anstyle | 1.0.14 | MIT OR Apache-2.0 |
| anstyle-parse | 1.0.0 | MIT OR Apache-2.0 |
| anstyle-query | 1.1.5 | MIT OR Apache-2.0 |
| anstyle-wincon | 3.0.11 | MIT OR Apache-2.0 |
| anyhow | 1.0.104 | MIT OR Apache-2.0 |
| clap | 4.6.7 | MIT OR Apache-2.0 |
| clap_builder | 4.6.7 | MIT OR Apache-2.0 |
| clap_derive | 4.6.7 | MIT OR Apache-2.0 |
| clap_lex | 1.1.1 | MIT OR Apache-2.0 |
| colorchoice | 1.0.5 | MIT OR Apache-2.0 |
| heck | 0.5.0 | MIT OR Apache-2.0 |
| is_terminal_polyfill | 1.70.2 | MIT OR Apache-2.0 |
| itoa | 1.0.18 | MIT OR Apache-2.0 |
| memchr | 2.8.3 | Unlicense OR MIT |
| once_cell_polyfill | 1.70.2 | MIT OR Apache-2.0 |
| proc-macro2 | 1.0.107 | MIT OR Apache-2.0 |
| quote | 1.0.47 | MIT OR Apache-2.0 |
| serde | 1.0.229 | MIT OR Apache-2.0 |
| serde_core | 1.0.229 | MIT OR Apache-2.0 |
| serde_derive | 1.0.229 | MIT OR Apache-2.0 |
| serde_json | 1.0.154 | MIT OR Apache-2.0 |
| strsim | 0.11.1 | MIT |
| syn | 3.0.9 | MIT OR Apache-2.0 |
| unicode-ident | 1.0.27 | (MIT OR Apache-2.0) AND Unicode-3.0 |
| utf8parse | 0.2.2 | Apache-2.0 OR MIT |
| windows-link | 0.2.1 | MIT OR Apache-2.0 |
| windows-sys | 0.61.2 | MIT OR Apache-2.0 |
| zmij | 1.0.23 | MIT |

Caylex自身を含む全12ワークスペースパッケージはMIT。ルートの [LICENSE](../LICENSE) と [NOTICE](../NOTICE) に配布条件と取り込み元の帰属を記載した。公開レジストリへのpublishは無効のままとし、取り込んだ二つのパッケージのMIT表示は保持する。
