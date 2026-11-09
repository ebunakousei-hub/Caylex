# V6：5段階の改修（2026-11-09）

リリースは **0.6.0 / engine 6**。ユーザーの現行実装を基準に改修し、開始時のソースを `.reference/before-five-steps-2026-11-09` に保存した。

## Step 1：構成的群論とBSGS

`gen` の予約語問題は開始時点ですでに修正されていた。Jerrumフィルタは、過大な初期生成系と完成した各段の生成系に統合した。基底の先頭i点を固定する段では、生成元数が `degree - i - 1` を超えたときにフィルタを適用する。群全体の生成系を単純に小さくするだけでは強生成系の性質を保てないため、各段の部分群を個別に保つ。

フィルタで作る積・逆元にはSLP命令を記録し、元の入力列上の証明を維持する。単位元や重複入力の位置も変えない。完了した段の生成する部分群を保って木を作り直し、不要になった強生成元を整理する。隣接交換の外側にある段は共有を続ける。通常の非冗長な生成系で、無条件に全段を再構築するものではない。

SLP評価は各中間値の参照回数を数え、最後に使った置換の配列を解放する。共有DAGを長い語へ展開しない。

検証では、次数0〜5の対称群の全要素を入力生成元にして、全要素のSLP評価、各隣接基底交換、逆順への再基底化を確認した。右剰余類は固定点を含む非可換群について独立な全列挙の辞書式最小値・証人と比較した。追加GAP照合は次数0〜6、最大721入力、7群の等号・21安定化群の等号・7入力SLPの評価を含む。

## Step 2：探索とNormalizer

相対正準化は開始時点で共通Searchに移されていた。その構造精製・厳密トレース・右剰余類の正規化を維持し、`PrefixSifter` で正準プレフィックスから現在の像への延長を検査し、その逆写像で安定化群の軌道色を引き戻す。旧来の全剰余類列挙や、探索ノードごとのフルBSGS再構築は導入しない。

Normalizerの動的セル分割も既存の `NormalizerSession::refine` を維持した。追加した根の署名は、各頂点に関するorbitalの大きさ・出次数・入次数の**ソート済み多重集合**を使う。Normalizerはorbitalの名前を置換できるため、名前そのものを固定色としては扱わない。プレフィックスのorbital対応と新しい単点セルからの連鎖精製、葉での厳密な共役検査も使う。

探索内の `sift_prefix` には複数段の代表元の積・逆元を閉じる処理を追加した。プレフィックスを固定すると証明できた残余だけを軌道統合に使う。BSGSに依存しない設計を保ち、一回の強化は512積までに制限する。上限に達した場合は枝刈りが弱くなるだけで、葉の正確な判定は省略しない。`SearchStats.prefix_closure_products` で費用を確認できる。

10頂点の空グラフは、剰余類ショートカットを無効にしても旧38葉から10葉へ減った。位数10!と正準コードの一致を確認している。共役したD5・A5・S3×S2のそれぞれで、5頂点の全1,024グラフの相対正準化も引き続き検証する。

## Step 3：資源制限

### コマンド全体の強制制限

```powershell
.\target\release\caylex.exe --time-limit-ms 5000 --memory-limit-bytes 67108864 group datasets/s4.json
.\target\release\caylex.exe dr profile --probe A_ --host Cl --time-limit-ms 5000 --memory-limit-bytes 67108864
```

制限付きCLIは独立ワーカーを起動し、親プロセスが単調時計で期限を監視する。ワーカー内の入力読み込み、BSGS、精製、相対正準化、後処理、JSON生成を含めて監視する。成功を確認するまで標準出力を公開しない。期限超過、ワーカーの異常終了、メモリ確保失敗は非ゼロ終了とし、完全な結果を装った部分JSONを返さない。配列入力でも、後の要求が失敗した際に先行結果を標準出力へ漏らさない。

**Windowsのハードメモリ制限**にはJob Objectの `PROCESS_MEMORY` と `JOB_MEMORY` を使い、ワーカーと子孫のプライベートコミットを制限する。確保後の配列サイズの推定に頼らず、OSが上限を超えるコミットを拒否する。Jobの設定に失敗した場合も、無制限のまま続行しない。ワーカー終了時には子孫も終了する。

メモリ量はRustの配列だけでなくランタイムや呼び出し側の確保も含む絶対量。Windowsの指標はRSSではなくプライベートコミットである。Linuxのプロセス計測はRSS/HWMだが、ハードメモリ制限バックエンドは未実装なので、そのCLI要求を明示的に拒否する。Windowsで検証したOS境界を他OSでの保証としない。

50ms指定の停止検査では、親プロセスの起動・回収を含む外部観測時間は約68.7msだった（詳細はOS資源制限レポート）。実時間監視にはOSのスケジューリング遅延がある。ハードリアルタイムシステムの終了時刻保証ではない。親側の入力処理まで制限したい場合は上記のコマンド全体のフラグを使う。JSONの `time_limit_ms` / `memory_limit_bytes` は入力解析後の要求ごとにワーカーを設ける。監視親自身のバッファはワーカーのメモリ上限の外側で、別途上限を設けている。

制限付きJSONの成功結果は `resources` に経過時間、現在・ピークのプロセスメモリ、`memory_metric`、`supervised` を返す。ピーク値はプロセス起動後の値である。従来の `peak_memory_bytes` は探索用配列の推定統計として残し、OSの強制上限の根拠には使わない。

### Rust API

`ResourceScope` は同一スレッドの入れ子の期限を保持し、探索後のBSGS構築や再基底化でも外側の期限をリセットしない。`PermutationGroup::with_resource_limits` も提供する。SearchConfig付きの高水準APIは外側のscopeを設ける。ライブラリ内の方式は協調チェックであり、任意の呼び出し元コードを強制停止しない。OSによる停止・確保拒否が必要な計算は制限付きCLIワーカーを使う。

Win32 FFIは新しい `caylex-resource` の一つのモジュールに隔離し、各unsafeブロックの安全条件を記載した。群論・探索のクレートは引き続きunsafe禁止である。[MicrosoftのJob Objects仕様](https://learn.microsoft.com/en-us/windows/win32/procthread/job-objects)、[メモリ上限の構造体](https://learn.microsoft.com/en-us/windows/win32/api/winnt/ns-winnt-jobobject_extended_limit_information)に従う。

## Step 4：実現理論のバックエンド統合

`rust_drlib::aut` の独立したグラフ探索と64-bitハッシュトレースを除去した。無向・頂点色付きグラフは `caylex-graph::Graph`、複数の辺色レイヤーは `ColoredDigraph` で自己同型群を求める。正準化は共通の厳密なイベントトレースを使う。`canonical_form_with_aut` は検証した既知の自己同型生成元を探索へ渡し、初期枝刈りに利用する。既知の部分群の完全性は仮定しない。

`TupleOrbits` の独立Simsフィルタ・Schreier生成元構築も除去し、Caylexの群・点安定化群・タプル輸送へ接続した。正準プレフィックスのキャッシュと、一点を軌道最小値へ送る証人のキャッシュは保持する。前層の誘導埋め込みを全体列挙せずに求める既存のAPIも保持した。

既存の戻り値を変えない互換APIに加え、`try_automorphism_group`、`try_automorphism_group_layers`、`try_canonical_form`、`TupleOrbits::try_new` / `try_canonical_in_place` / `try_canonical_embeddings` は失敗をResultで返す。互換APIは失敗時にpanicするため、上限を扱うライブラリ呼び出しにはtry APIを使う。

**キーの互換性:** Caylex本体の通常コード5・相対コード2は維持する。従来のネイティブハッシュトレースが選んだ正準キーは再生成が必要。`native::aut::CANONICAL_BACKEND_VERSION = 2` とし、統合された実現CLI出力にも `native_canonical_backend_version` を付ける。

## Step 5：ライセンスと検証の整合性

全12ワークスペースパッケージにMIT・著者・説明等のメタデータを設定し、ルートに [LICENSE](../LICENSE) と [NOTICE](../NOTICE) を追加した。取り込んだ実現理論の元のMIT著作権表示は保持する。全29外部依存のライセンス一覧と取り込みファイルのSHA-256を更新した。レジストリへの公開は引き続き無効。

```powershell
python -X utf8 scripts/validate_v5.py --date 2026-11-09 --label steps
```

`validate_v5.py` は履歴上の入口名を保って現行ワークスペースの検証を呼ぶ。fmt、全ターゲットClippy、Debug/Releaseテスト、Releaseビルド、GAPの全7スイートとOS資源制限検査を順に実行する。開始・終了のソースとバイナリの一致を確認した後にだけmanifestを発行する。ハッシュ対象はRust・Cargoに加えて、検証スクリプト、JSON入力データ、ライセンス・取り込み記録も含む。過去版のレポートは保持する。

検証環境はGNU Rust 1.99.1 / Windows、GAP 4.16.1 / Digraphs。Debug・Release各174件（doctestを含む）。元の全6頂点グラフの独立な総当たり検査、正準形156クラスの検査、制限付きCLIの異常系も含む。

| 照合対象 | 記録 |
|---|---|
| 139群・1,112所属照会・392安定化群・128置換・134グラフ | [中核](validation/gap-steps-2026-11-09.json) |
| 60群演算・24Transporter・20色付き有向グラフ | [Refiner](validation/refiners-gap-steps-2026-11-09.json) |
| 10推移群問題 | [推移群](validation/transitive-gap-steps-2026-11-09.json) |
| 実現解析200件、非空の型145件 | [実現理論](validation/realization-gap-steps-2026-11-09.json) |
| 大位数・自己ループ・制限作用 | [大位数](validation/large-order-gap-steps-2026-11-09.json) |
| 相対安定化群30件・入力SLP3件 | [相対正準化](validation/continued-gap-steps-2026-11-09.json) |
| 高冗長入力7群・21安定化群・入力SLP7件 | [フィルタ](validation/filters-gap-steps-2026-11-09.json) |
| 50msの処理期限と、64MiB上限で400MB要求の拒否 | [OS資源制限](validation/resources-steps-2026-11-09.json) |

[最終manifest](validation/checks-steps-2026-11-09.json) が現行ソース、両実行ファイル、上記全レポートを結び付ける。一般の群で高速化する保証や、GAPの全機能を置き換えたという主張はしない。未実装領域は [README](../README.md#現在の範囲) を参照。
