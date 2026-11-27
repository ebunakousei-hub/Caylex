# 調査の記録：関手の層の実装中に行った調査（2026-11-27）

[functors-2026-11-27.md](functors-2026-11-27.md) の実装の途中で行った調査を、結論だけでなく、問い、方法、観測、解釈の順に残す。観測は事実として書く（取得した頁の文字列、測った時間、テストの出力）。解釈と推測はそれと分けて書く。同じ日の以前の調査の所在は §5 にまとめた。

## 1. Catlab の文書調査

### 1.1 問いと方法

問いは、Catlab（AlgebraicJulia）と比べて、関手まわりで欠けている機能は何か、である。

2026-11-27 07:00 UTC ごろに、次の6頁を `curl` で取得した（いずれも HTTP 200）。HTML からタグを除いたテキストで用語の出現を数え、文脈を読んだ。数えた用語と結果は付録 A にある。並行して、サブエージェントにも同じ頁を読ませ、その報告と照合した。

| 番号 | 頁 | 生成の記載（頁の末尾） |
|---|---|---|
| 1 | `https://algebraicjulia.github.io/Catlab.jl/dev/apis/categorical_algebra/` | Documenter 1.20.0、2026-11-24、Julia 1.13.4。ソースのコミット `d1ea121e76d39c323c60a8a8fa9da5fa813f2988` |
| 2 | `https://algebraicjulia.github.io/Catlab.jl/dev/generated/sketches/cat_elements/` | 同上 |
| 3 | `https://algebraicjulia.github.io/DataMigrations.jl/dev/` | Documenter 1.17.0、2026-04-17、Julia 1.12.6 |
| 4 | `https://algebraicjulia.github.io/DataMigrations.jl/dev/api/` | 同上。ソースのコミット `101902fd79c196866029a655742c5ea1f5ceb00d` |
| 5 | `https://algebraicjulia.github.io/DataMigrations.jl/dev/generated/migrations_intro/` | 同上 |
| 6 | `https://algebraicjulia.github.io/ACSets.jl/dev/` | Documenter 1.17.0、2026-06-10、Julia 1.10.0 |

どの頁にも、パッケージの版の番号は書かれていない。

### 1.2 観測

**関手の検査。** 頁4 の `@finfunctor` の docstring に次の文がある（原文のまま）。

> purports to allow the user to check that a proposed functor satisfies relations in the domain, but this functionality doesn't yet exist (and the problem is undecidable in general.) Thus the only check is that the source and target of the image of an arrow are the image of its source and target.

型名の出現は次のとおりである。

- `FinFunctor` は頁2 に1回、頁5 に21回現れる。頁1 には現れない。
- `FinDomFunctor` は頁4 に3回、頁5 に16回現れる。頁4 の `force(F::FinDomFunctor, params, …)` は、部分的に定義された関手の射の写像を、関数で埋めるものである。
- `is_functorial` と `FinTransformation` は、6頁のどこにも現れない。

**自然性。** 頁1 の `Catlab.CategoricalAlgebra.Cats.Transformations.is_natural` は「Check naturality condition for a purported ACSetTransformation」と書かれており、C-set の射についてのものである。`naturality_failures` も頁1 に3回現れる。

**ヒゲ。** whiskering は頁4 に2回現れ、いずれもデータ移送の文脈である（`DiagramHom` を `X` でヒゲ付けする記述、および `param_compose`）。

**移送。** 頁1 に `migrate — Method Apply a Δ migration by simple precomposition.` と `DataMigrationFunctor` がある。`Sigma`、`SigmaMigration`、`Kan` は6頁に0回である。`Σ` は頁1 に3回現れるが、いずれも `chase(I::ACSet, Σ::AbstractDict, n::Int)` の引数名と、その説明の図式の中であり、`Σ` 移送ではない。`Π` は0回である。

**要素の圏と米田。** `elements` は頁2 に23回現れる（要素の圏の解説頁）。`yoneda` は頁4 に2回で、`colimit_representables` と `@acset_colim` の docstring の中である。

**準同型。** `homomorphism` は、頁1 で chase の説明（埋め込み依存性の照合とキャッシュの TODO）、頁2 と頁6 で散文に現れる。準同型を列挙する関数の docstring は、6頁にはない。

**語の問題、hom 集合、同値性。** `Knuth`、`Todd`、`word problem`、`e-graph` は6頁に0回である。`FinCat` については、頁1 に「A FinCat extends a category by having a finite set of Hom generators」とある。関数としては `is_free`、`is_discrete`、`decompose` がある。`faithful` は頁1 の具体圏（concrete category）の定義にだけ現れる。

**chase。** 頁1 に `chase(I, Σ, n)` があり、「This may not terminate, so a bound n on the number of iterations is required」と書かれている。結果は、成功か打ち切りかを示す真偽値とともに返る。

### 1.3 以前の読みとの食い違い

このセッションの前半では、頁1 だけを読み、「FinFunctor、FinDomFunctor は文書に載っていない」と要約していた。サブエージェントは「型名として現れる」と報告した。数え直すと、両者は読んだ頁が違うだけで矛盾しない。頁1 には `FinFunctor` が0回で、型名が現れるのは頁2、4、5 である。

[functors-2026-11-27.md](functors-2026-11-27.md) §1.2 の表は、6頁全体の観測（型名はある）に合わせてある。

### 1.4 解釈と限界

確かめられたのは、次の二点である。

1. Catlab は関手の等式の検査が存在しないと明記している。
2. `Σ`・`Π` の移送、語の問題、hom 集合の大きさ、関手の充満・忠実・同値の判定は、この6頁に載っていない。

ただし、6頁に載っていないことは Catlab にないことを意味しない。ACSets.jl の API 一覧や、Catlab の他のモジュールの頁は読んでいない。私の記憶では、以前の版の Catlab に `SigmaMigrationFunctor` と `homomorphisms` があった。これは確かめていない推測として扱う。GitHub 上の Catlab のソースは、このセッションの GitHub のアクセス範囲（このリポジトリだけ）の外なので読んでいない。

## 2. 実行環境の調査

**外部実装。** `which julia gap kbprog` は何も返さなかった。Julia（Catlab）、GAP、kbmag はこの環境にない。したがって、外部実装との速度と結果の照合はしていない。正しさは、既知の値と、内部の独立な算法どうしの照合で確かめた（[functors-2026-11-27.md](functors-2026-11-27.md) §4）。

**clippy。** CI と同じ clippy 0.1.100 を手元で使っている（前の作業で `rustup update stable` により揃えた）。

**drlib の警告。** `cargo clippy --workspace` は `crates/drlib/Cargo.toml` について「unused dependency `serde`」と警告する。このファイルは今回触れておらず、履歴上は以前のスナップショットのコミット（`f7273f8` ほか）から存在する。マニフェストの警告なので `-D warnings` では失敗にならない。この警告があるまま PR #8 の CI（コミット `c67a074` の時点）が緑であったことと合わせ、既存の警告で、CI を落とさないと判断した。手元で変更前に戻して再現する試みは、ビルドのキャッシュのため警告が再表示されず、確証にはなっていない。

**ブランチの削除。** 前の作業でリモートのブランチを削除しようとしたところ、git のプロキシが 403 を返した。再試行はせず、手動での削除を依頼した。

## 3. 性能の調査

`cargo run --release -p caylex-fpcat --example functors` の測定で見つけた律速を、一つずつ原因まで追った。数値は release ビルドでの値である。

### 3.1 `to_fincat` が Todd–Coxeter より 19 倍遅い

**症状。** S7（5040 射）で、`Rewriting::to_fincat` に 22.8 s、`enumerate_category`（Todd–Coxeter）に 1.2 s かかった。

**原因。** `to_fincat` は、合成可能な組（`5040² ≈ 2540` 万）ごとに、二つの語を連接し、簡約し、`(u32, Vec<u32>)` をキーとするハッシュ表を引いていた。

**修正。** 生成射の右作用 `f ; g` を、射と生成射の組ごとに一度の簡約で表にする。合成はその表を語に沿ってたどるだけにする（正しさの根拠は [functors-2026-11-27.md](functors-2026-11-27.md) §3.4）。

**結果。** 0.94 s（別の実行では 1.11 s）。残りの時間は `ValidatedFinCat::from_fn` の表の構築と Light の検定の分だと推測しているが、内訳は測っていない。

### 3.2 鎖の上の関手の検査と `left_kan` が遅い

**症状。** 鎖400（射 80200）で、`FinFunctor::new` に 9.8 s、表現可能関手の `left_kan` に 18.3 s かかった。鎖の生成系は隣接する 399 本の矢で足りるので、検査は `m · 399` 程度で済むはずである。

**仮説と確認。** 生成系が大きすぎると仮定した。変更前のコミット（`a89b7fb`）を別の作業木に取り出し、同じ測定をした。`generating_set().len()` は 4950（鎖100）、19900（鎖200）、79800（鎖400）であり、恒等射以外のすべての射が生成元になっていた。

**原因。** 旧来の貪欲法は、射を添字の順（`(a, b)` の辞書順）に見ていた。`(0, 2)` を見る時点では `(1, 2)` がまだ選ばれていないので、`(0, 2)` は合成として表せず、生成元になる。同じことが、すべての `(a, b)` で起きる。

その結果、次のことが起きていた。

- `FinFunctor::new` は、すべての `f` について生成元の全体をなめていた（`m · |S| ≈ 64` 億回の比較）。
- 鎖の構築では、Light の検定の費用が三つ組の総数まで膨らんでいた。三つ組の数が `8(P + m)` を超えるので、生成系を使う経路が選ばれていたからである。

**修正。** 既約な射を先に選び、構築時に `O(P + m)` で一度だけ計算する（証明は [functors-2026-11-27.md](functors-2026-11-27.md) §2.3）。検査は `generators_leaving(cod f)` だけをなめる。

**結果。** 同じ小さなプログラムで新旧を測った（付録 C）。

| 圏 | 旧 `\|S\|` | 新 `\|S\|` | 構築 s | `FinFunctor::new` s | `left_kan` s |
|---|---|---|---|---|---|
| 鎖100 | 4950 | 99 | 0.030 → 0.003 | 0.035 → 0.0001 | 0.071 → 0.001 |
| 鎖200 | 19900 | 199 | 0.437 → 0.019 | 0.587 → 0.0002 | 1.13 → 0.003 |
| 鎖400 | 79800 | 399 | 7.42 → 0.109 | 9.14 → 0.0013 | 18.3 → 0.015 |

**回帰の確認。** `caylex-fincat` の既存の測定（`--example scale`）を取り直し、最新の記録（[../../docs/autgroup-2026-11-27.md](../../docs/autgroup-2026-11-27.md) §7.4）と比べた。

| 圏 | 構築 s（記録 → 今回） | 解析 s（記録 → 今回） | MiB（記録 → 今回） |
|---|---|---|---|
| BC1024 | 0.011 → 0.014 | 0.400 → 0.401 | 35 → 35 |
| B(C2^8) | 0.002 → 0.002 | 0.117 → 0.149 | 6 → 6 |
| B(S6) | 0.035 → 0.040 | 0.175 → 0.179 | 18 → 18 |
| chain60 | 0.004 → 0.001 | 0.004 → 0.006 | 4 → 4 |
| codiscrete60 | 0.002 → 0.003 | 0.927 → 0.950 | 25 → 25 |
| subsets60 | 0.000 → 0.000 | 0.002 → 0.003 | 3 → 3 |

解析は生成系を使わない（`analysis.rs` と `refine.rs` は `generating_set` を呼ばない）。したがって、解析の時間の差は測定の揺らぎ（§3.6）と考える。B(C2^8) は 27% 増えており、揺らぎとしては大きめだが、繰り返しの測定はしていない。構築の時間は、群では表をもう一度なめる分（既約性の判定）だけ増え、鎖では Light の検定が軽くなった分だけ減った。これは推測で、内訳は測っていない。

### 3.3 全対象の hom 集合の大きさが二乗の時間になる

**症状。** 対象 10000、矢 15000 のランダムなグラフ上の自由圏で、`hom_size(0, b)` をすべての `b` について呼ぶと 17.4 s かかった（対象 1000 では 0.12 s）。

**原因。** `hom_size(a, b)` は呼ばれるたびに、`a` からの歩みのグラフと強連結成分を作り直していた。一回が状態数に比例し、それを `n` 回繰り返すので `O(n²)` になる。

**修正。** `hom_sizes(a)` を加え、すべての `b` について一度の計算で答える。

**結果。** 0.0024 s（別の実行では 0.0030 s）。

### 3.4 `is_finite` も同じ形をしていた

`is_finite` は、すべての対象 `a` について歩みのグラフを作り直していた。そこで、すべての対象を根とする一度の計算に改めた。閉路を通って届く状態が一つでもあれば、その根からの hom 集合が無限である。根が複数あっても、この判定は変わらない。この項は単独では測っていない。

### 3.5 例の名前の衝突

**症状。** 変更後に `./target/release/examples/scale Functor` を実行すると、表の見出しすら出なかった。

**原因。** `caylex-fincat` と `caylex-fpcat` の両方に `scale` という名の例があった。`cargo test -p caylex-fincat` が fincat 側の `scale` で同じ名の実行ファイルを上書きしており、その `scale` には `Functor` に合う場合がない。

**修正。** fpcat 側の例を `functors` に改名した。

### 3.6 測定の揺らぎ

同じ測定を2回行った結果は次のとおりで、20% 程度揺らいだ。

| 測定 | 1回目 s | 2回目 s |
|---|---|---|
| S7 の `to_fincat` | 0.94 | 1.11 |
| `⟨s₁⟩ → S6` の `Σ` | 0.44 | 0.50 |
| 鎖400 の `left_kan` | 0.0141 | 0.0109 |

記録の数値は桁と比で読むべきである。数十倍以上の改善の判断は、この揺らぎで変わらない。

## 4. 正しさの調査

### 4.1 ランダムな照合で出た不一致

**症状。** ランダムな表示300個について、Knuth–Bendix の正規形による語の分割と、Todd–Coxeter の表現可能関手での行き先による分割が一致するかを照合するテストを書いた。最初の実行で不一致が出た。

診断の出力（事実）は次のとおりである。

- **表示。** 対象2個。生成射は `a: 0 → 1`、`b: 1 → 0`、`c: 0 → 1`。対象 0 での等式は `c = aba` と `1 = cbcb`。
- **完備化の結果。** 規則は `aba → c`、`cbcb → ε`、`cba → abc`、`abcbc → a`。
- **Todd–Coxeter の表現可能関手。** 大きさ `[4, 4]`、表 `[[1,0,3,2],[2,1,0,3],[0,3,2,1]]`。
- **衝突。** 語 `abc` は要素番号 3 に行き、正規形は `abc` である。同じ番号 3 の既知の正規形は `abcb` であった。

**解釈。** `abc` は対象 1 で終わり、`abcb` は対象 0 で終わる。番号 3 は、対象ごとに振った番号である。テストが要素を番号だけで比べ、対象を見ていなかったことが原因で、二つの算法の誤りではない。

**修正と結果。** 要素を（終わりの対象、番号）の組で比べるように直した。その後は300個すべてで一致した。

内訳は次のとおりである。

- 有限：98個。分割の一致と、有限圏の同型を確かめた。
- 無限：184個。長さ3以下の正規形の一覧が、総当たりで簡約した類と一致することを確かめた。
- 規則数の上限（200）で完備化を打ち切ったもの：18個。

テストは、有限と無限がそれぞれ20個以上あることも確かめる。

### 4.2 証明書の穴の点検

各構成が何を検算し、何を算法に頼るかを点検した。

**Todd–Coxeter。** 出力は、C-set の公理と関係式で検算されていた。しかし、すべての要素が生成元から到達されることは検算していなかった。これがないと「出力は表示された C-set の商である」と言えないので、検算を加えた（作用に沿った深さ優先探索、費用は表の大きさに比例）。余計な同一視がないことは、算法の不変条件に依るまま残る。

**Knuth–Bendix。** 「等しくない」の答えは、検算された証明書（停止性、局所合流、等式の合流）だけに依る。「等しい」の答えは、各規則が等式から導かれたという構成に依る。導出を記録しないかぎり独立には検算できないので、文書に明記し、残る課題とした。

### 4.3 `Σ` の単位の普遍性をどう確かめるか

普遍性は全称命題なので、テストでは次の三つを確かめる。

1. 単位 `X → Δ_F Σ` が `C`-set の写像であること。
2. その像が `Σ` を生成すること。
3. `Σ` の大きさが、有限圏の側の余極限の公式による `Σ_F X` と等しいこと。

これで十分である理由は次のとおりである。1 と普遍性により、真の `Σ_F X` から `Σ` への写像が誘導される。2 により、その写像は全射である。3 により有限集合の大きさが等しいので、全射は全単射になる。

## 5. 以前の調査の所在

同じ日の以前の調査は、次の文書にある。

- [performance-2026-11-27.md](performance-2026-11-27.md)：有限圏の格納・検証・`Aut(C)` の旧実装の審査と、律速の特定（探索の統計など）。
- [../../docs/autgroup-2026-11-27.md](../../docs/autgroup-2026-11-27.md)：大きな置換群の `Aut(G)` と群の同型判定。
- [phase1-2026-11-27.md](phase1-2026-11-27.md)、[phase1b-2026-11-27.md](phase1b-2026-11-27.md)：`caylex-cset` と `caylex-fincat` の最初の実装。
- [optimization-2026-11-27.md](optimization-2026-11-27.md)：この記録の後の高速化の回。二つの審査エージェントによるコード審査、gdb によるスタックの抜き取り（E7 の完備化の律速の特定）、修正の前後の測定と、新旧を交互に測った揺らぎの確認を記す。

## 付録 A：Catlab の6頁での用語の出現数

大文字と小文字を区別して数えた。0 の用語は省いた。

| 頁 | 出現した用語（回数） |
|---|---|
| 1 | `is_natural` 1、`naturality_failures` 3、`elements` 4、`homomorphism` 3、`chase` 4、`migrate` 7、`DataMigrationFunctor` 1、`is_free` 1、`is_discrete` 1、`decompose` 1、`faithful` 1、`full` 2、`equivalen` 2、`colimit` 5、`limit` 15、`Σ` 3、`Δ` 1 |
| 2 | `FinFunctor` 1、`elements` 23、`homomorphism` 5、`DataMigrationFunctor` 1、`full` 1、`equivalen` 1、`Δ` 2 |
| 3 | なし |
| 4 | `FinDomFunctor` 3、`yoneda` 2、`representable` 4、`migrate` 9、`undecidable` 1、`full` 4、`equivalen` 1、`whisker` 2、`colimit` 9、`limit` 18 |
| 5 | `FinFunctor` 21、`FinDomFunctor` 16、`migrate` 3、`colimit` 1、`limit` 3 |
| 6 | `homomorphism` 2、`colimit` 1、`limit` 2 |

次の用語は、6頁のすべてで 0 回であった：`is_functorial`、`FinTransformation`、`Sigma`、`SigmaMigration`、`Pi`、`Π`、`Kan`、`Knuth`、`Todd`、`word problem`、`e-graph`、`egraph`、`horizontal`、`is_homomorphic`。

`full`、`equivalen`、`limit` は部分一致で数えたので、`fully` や `colimit` の中の出現も含む。

## 付録 B：`--example functors` の出力（最終の実行）

```text
| KB S4 complete + count | 24 | 7 | 0.0001 |
| KB S4 to_fincat | 24 | | 0.0001 |
| TC S4 enumerate_category | 24 | | 0.0001 |
| KB S5 complete + count | 120 | 13 | 0.0001 |
| KB S5 to_fincat | 120 | | 0.0007 |
| TC S5 enumerate_category | 120 | | 0.0007 |
| KB S6 complete + count | 720 | 21 | 0.0003 |
| KB S6 to_fincat | 720 | | 0.0223 |
| TC S6 enumerate_category | 720 | | 0.0233 |
| KB S7 complete + count | 5040 | 31 | 0.0006 |
| KB S7 to_fincat | 5040 | | 1.1146 |
| TC S7 enumerate_category | 5040 | | 1.2043 |
| KB S8 complete + count | 40320 | 43 | 0.0006 |
| Sigma S5, |X| = 1000 | 60000 | | 0.0450 |
| Sigma S6, |X| = 1000 | 360000 | | 0.4982 |
| Sigma S7, |X| = 200 | 504000 | | 1.1129 |
| Hom free1000 (1500 edges), all hom(0, b) | 540 infinite | | 0.0003 |
| Hom free10000 (15000 edges), all hom(0, b) | 5659 infinite | | 0.0030 |
| Functor chain100 new (171700 pairs) | 5050 | | 0.0001 |
| Functor chain100 is_full + is_faithful | | | 0.0001 |
| Functor chain100 left_kan of C(0, -) | 100 | | 0.0009 |
| Functor chain200 new (1353400 pairs) | 20100 | | 0.0002 |
| Functor chain200 is_full + is_faithful | | | 0.0005 |
| Functor chain200 left_kan of C(0, -) | 200 | | 0.0027 |
| Functor chain400 new (10746800 pairs) | 80200 | | 0.0013 |
| Functor chain400 is_full + is_faithful | | | 0.0010 |
| Functor chain400 left_kan of C(0, -) | 400 | | 0.0109 |
```

## 付録 C：生成系の新旧の比較（同じプログラム）

列は、圏、射の数、`|S|`、構築 s、`generating_set` s、`FinFunctor::new` s、`left_kan` s である。旧はコミット `a89b7fb` の作業木、新はその後の作業木で実行した。

```text
旧 | chain100 | 5050 | 4950 | 0.0296 | 0.0174 | 0.0348 | 0.0710 |
旧 | chain200 | 20100 | 19900 | 0.4370 | 0.2608 | 0.5865 | 1.1265 |
旧 | chain400 | 80200 | 79800 | 7.4158 | 4.4565 | 9.1449 | 18.3161 |
新 | chain100 | 5050 | 99 | 0.0029 | 0.0000 | 0.0001 | 0.0011 |
新 | chain200 | 20100 | 199 | 0.0190 | 0.0000 | 0.0002 | 0.0033 |
新 | chain400 | 80200 | 399 | 0.1088 | 0.0000 | 0.0013 | 0.0146 |
```

新版の `generating_set` は構築時に計算した集合を返すだけなので、0 s と出る。その計算の費用は、構築の時間に含まれる。
