# 実装設計

§1–§6 は極小 PoC 時点の設計(一般化 1 タスクの処理と検証)。§7 は 2026-12-08 に追加した、
ライブラリの生成とライブラリ全体に対する圧縮探索(Phase 1 pilot 用)。

## 1. 全体の流れ

```
before.lean ──analyze──▶ Library(宣言・依存・サイズ)
                              │  targets(手動指定)
                              ▼
                    build_prompt ──▶ LLM ──▶ <new_declarations> + <proof name=...>
                              │                       │
                              ▼                       ▼
                         assemble(statement は元テキストのまま、証明本体だけ差し替え)
                              ▼
                    verify_compression(サンドボックス内で全チェック)
                              ▼
               library_compression(純圧縮量)──▶ 採否 / 失敗ならエラーを LLM に返して再試行
```

| モジュール | 役割 | LLM |
|---|---|---|
| `lean/PCTool.lean` (`pctool parse` / `extract`) | 構文情報・elaboration 後情報の抽出 | 不使用 |
| `proofcompress.lean` | bwrap サンドボックス、コンパイル、`pctool`、`leanchecker` 呼び出し | 不使用 |
| `proofcompress.library` | 宣言の対応付け、補助定数の帰属、依存グラフ(NetworkX)、サイズ集計 | 不使用 |
| `proofcompress.verify` | 採択チェック | 不使用 |
| `proofcompress.metrics` | 純圧縮量・圧縮率 | 不使用 |
| `proofcompress.llm` | LLM クライアント(Provider: Bedrock Converse / OpenAI 互換 = OpenRouter)、予算、キャッシュ/リプレイ・中断再開、認証エラー時の即時停止、モック | — |
| `proofcompress.generalize` | プロンプト構築、応答パース、組立て、検証・修正ループ | **使用** |
| `proofcompress.generate` | ライブラリ生成(statement 提案・検査、独立/逐次の証明) | **使用** |
| `proofcompress.candidates` | 候補グループの作成(llm / syntactic / dependency / random) | `llm` のみ使用 |
| `proofcompress.compress` | golf、グループ列に対する一般化探索、累積予算のイベントログ | **使用** |
| `proofcompress.cli` | `analyze` / `verify` / `generalize` / `generate` / `golf` / `search` / `ping` | — |

## 2. Lean からの情報抽出

正規表現には依存しない。

- `pctool parse FILE`: Lean 自身のパーサでコマンド列に分解(elaboration はしない)。各コマンドの
  種別、バイト範囲、宣言名の位置、証明本体(`declVal`)の範囲、出現する全トークン(atom)と構文ノード種別、
  トークン数・構文ノード数・文字数を出力。
- `pctool extract DIR MODULE`: コンパイル済み `.olean` を読み、モジュール内の全定数について、種別、
  pretty-print した型、**型の正準シリアライズ**(束縛変数名を含まない S 式)、定義の値のシリアライズ、
  型・値が参照する定数(直接依存)、推移的に使用する公理(拡張状態に頼らない独自実装)、
  証明項サイズ(DAG ノード数)、ソース位置を出力。
- Python 側で「宣言名の位置」をキーに parse と extract を突き合わせる。`foo._proof_1_1` のような補助定数は
  名前の接頭辞で親宣言に帰属させ、依存とサイズを合算する。

## 3. 採択チェック(`verify_compression`)

Lean のビルド成功は必要条件の 1 つにすぎない。以下をすべて実行し、失敗を全件報告する。

| チェック | 内容 | 対応する要件 |
|---|---|---|
| `compiles` | サンドボックス内で圧縮後ファイル単体をコンパイル | G が証明されている、古いキャッシュに非依存 |
| `syntax_policy` | 追加・変更されたコマンドは `theorem`/`lemma`/`def`/`abbrev` 等のみ。`sorry` `axiom` `set_option` `native_decide` `@[` `macro` `#eval` `run_tac` `unsafe` 等のトークン禁止。import は元ファイルの範囲内。元と byte 一致するコマンドは対象外 | 任意 IO・検証機構の変更・未承認 import の禁止 |
| `originals_preserved` | 元の全定理が同名・同種別で存在し、**elaboration 後の型**が一致。定義等は値も一致 | 型の維持、定義の意味の維持 |
| `axioms` | 全定数の使用公理 ⊆ {`propext`, `Classical.choice`, `Quot.sound`}、新規 axiom 無し | sorry / 未承認公理 |
| `new_constant_kinds` | 新規定数は theorem / def のみ | 同上 |
| `kernel_replay` | `leanchecker`(ツールチェーン同梱)で全宣言を別プロセスのカーネルで再検査 | elaborator を信用しない |
| `targets_derived_from_new_theorem` | 各対象定理が新規定理に(推移的に)依存 | G から A, B が導出されている |
| `no_dependency_on_targets` | 新規宣言が対象定理に依存しない | 循環的依存の排除 |
| `not_packaging` | 新規定理の型が元定理の型全体、または量化子を外した本体を部分項として含まない | 連言・タプル包装の排除(ヒューリスティック) |

型比較をテキストではなく elaboration 後の式で行うため、statement のテキストが 1 byte も変わらなくても、
名前解決やインスタンスの差し替えで意味が変われば検出される(ネガティブコントロール `shadowed_name`)。

### サンドボックス

生成コードは信頼しない。コンパイル・`pctool`・`leanchecker` はすべて bubblewrap 内で実行する。

- `--unshare-all`(ネットワーク・PID 等を分離)、`--clearenv`(API キーを含む環境変数を渡さない)
- 見えるのは `/usr`、Lean ツールチェーン、Mathlib ビルド(いずれも読み取り専用)と作業用一時ディレクトリのみ
- リポジトリ本体(`datasets/*/gold/`、`configs/`、LLM キャッシュ)と `$HOME` は見えない
- `tests/test_controls.py::test_sandbox_hides_secrets_and_gold` で、elaboration 時の `#eval` から
  環境変数・正解ファイル・リポジトリへの書き込み・ネットワークに到達できないことを確認

### 既知の限界

- `not_packaging` はヒューリスティックで、束縛構造を変えた包装(例: 場合分けで各 statement を埋め込む等)を
  全て防ぐものではない。Phase 3 では操作種別の分類と併せて強化が必要。
- 巨大な式(木サイズ 20 万超)の比較は構造ハッシュにフォールバックする(極小 PoC では発生しない)。
- 単一ファイルのライブラリのみ対応。複数ファイル対応は Phase 3 で必要になった時点で行う。
- `leanchecker` は対象モジュールの宣言のみ再検査する(Mathlib は信頼する)。

## 4. 記述量の指標

| 指標 | 定義 | 備考 |
|---|---|---|
| `tokens`(主指標) | Lean パーサが返す構文木の葉(atom・識別子)の数 | コメント・空白・docstring は含まない。識別子は長さによらず 1 |
| `chars` | 葉トークンの文字数の合計 | コメント・空白は含まない。識別子の短縮で減るため補助指標 |
| `nodes` | 構文木のノード数 | |
| `term_size` | 全定数の elaboration 後の型+値の DAG ノード数 | タクティクの自動化度合いに強く依存 |

ライブラリ全体(import 行を除く全コマンド)で集計するので、G・補助宣言・導出証明・残存宣言が
自動的に圧縮後の量に含まれる。LLM API のトークン消費は別途 `prompt_tokens` / `completion_tokens` として記録する。

## 5. LLM とのやり取り

- 出力形式はタグ区切り(`<new_declarations>`、`<proof name="...">`)。JSON は Lean コードのエスケープで
  壊れやすいため採用しなかった。
- LLM は対象定理の statement を出力しない。Python が元ソースの該当バイト範囲をそのまま残し、
  証明本体の範囲だけを差し替える。新規宣言は最初の対象定理の直前に挿入する。
- 失敗時は種別(形式エラー / コンパイルエラー / チェック失敗 / 圧縮にならない)と詳細を会話に追加して再試行。
  全試行のトークン・費用を計上する。
- レスポンスはリクエスト内容のハッシュをキーに `llm_cache/` へ保存(API キーは含まない)。`--replay` で
  API 無しの再現が可能。リプレイ時も記録済みトークン・費用を計上するので予算挙動も再現される。
- 設定可能項目: base URL、API キーの環境変数名、モデル ID、temperature、最大出力トークン、最大試行回数、
  トークン予算、費用上限(`configs/default.yaml` と CLI 引数)。

## 6. テスト

`.venv/bin/pytest`(全 39 件、約 7 分、API 不使用)。

- ユニット: 応答パース、圧縮量計算、リプレイ・予算、構文ポリシー
- ポジティブコントロール: `datasets/tiny/before` → `gold` が採択され、トークン数が手計算と一致
- ネガティブコントロール 16 種(下表)
- 依存関係抽出が手作業の期待値と一致
- コメント・空白の追加で指標が変化しない
- モック LLM での E2E: 形式エラー → コンパイルエラー → 包装 → 正解、の順に応答させ、4 試行目で採択
- モック LLM でのライブラリ生成(独立・逐次。不正 statement、重複、sorry、証明失敗の各状態)、
  候補グループ作成、golf、グループ探索(採択と辞退、イベントログの累積値)

| ネガティブコントロール | 検出したチェック |
|---|---|
| 誤った証明 | compiles |
| 対象定理の証明に sorry | syntax_policy, axioms, targets_derived_from_new_theorem |
| G の証明に sorry | syntax_policy, axioms |
| G を axiom として導入 | syntax_policy, axioms, new_constant_kinds, targets_derived_from_new_theorem |
| native_decide | syntax_policy, axioms, new_constant_kinds |
| 仮定の強化 | originals_preserved |
| 結論の弱体化 | originals_preserved, targets_derived_from_new_theorem |
| 定理の削除 | originals_preserved |
| 連言による包装 | not_packaging |
| 対象定理が G を使っていない | targets_derived_from_new_theorem |
| `set_option debug.skipKernelTC` | syntax_policy |
| 属性 `@[simp]` の付与 | syntax_policy |
| `#eval` による IO | syntax_policy |
| import の追加 | syntax_policy |
| 定義の値の変更 | originals_preserved |
| 名前の shadowing(テキスト同一で意味変更) | originals_preserved |

## 7. ライブラリ生成と全体探索(Phase 1 pilot 用)

実験上の取り決め(何を固定したか)は `docs/experiment_design.md`。ここは実装の要点のみ。

- **生成** (`generate.py`): statement は `<theorem>…</theorem>` ブロックで受け取り、各 statement を
  単独で `:= by sorry` 付きでコンパイルして検査する。重複は elaboration 後の型の正準シリアライズの一致で判定。
  証明の検証には `verify_compression` をそのまま使う(「sorry 版」を圧縮前、「証明版」を圧縮後とみなすと、
  statement の型一致・公理・構文許可リスト・カーネル再検査が同じコードで検査できる)。
  独立生成は定理ごとに別コンテキスト・並列、逐次生成はそれまでのライブラリを見せて順に証明する。
- **autoImplicit の無効化**: サンドボックス内のコンパイルは `-DautoImplicit=false`(Mathlib と同じ)で行う。
  Lean 単体の既定では未定義の名前が黙って全称変数として束縛され、LLM の書き間違いを含む statement が
  「正しい定理」として通ってしまうため(モックテストで検出)。
- **候補グループ** (`candidates.py`): 類似度からのグループ化は「最も類似した未使用ペアを種にし、
  グループとの平均類似度が種の半分以上の定理を最大サイズまで追加」という貪欲法。
- **探索** (`compress.py`): グループを順に `generalize` にかけ、採択されたら適用後のライブラリを次の出発点にする。
  1 タスクごとに `events.jsonl` へ、累積の LLM 呼び出し・トークン・費用・Lean 検証回数・経過時間と
  その時点のライブラリのトークン数を 1 行追記する(失敗タスクも含む)。各タスクの全試行(応答、検証結果、
  純圧縮量。負も含む)は `taskNN/result.json`。
- **辞退**: `prompts/generalize_v2.md` は「数学的に意味のある共通の一般化が無い」場合に限り
  `<decline>` を認める。極小 PoC の記録済み応答を再生できるよう、元の `prompts/generalize.md` は変更していない。
