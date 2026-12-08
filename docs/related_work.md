# ProofCompress 関連研究調査 (一次情報ベース)

調査日: 2026-12-07

> **2026-12-08 追記**: 研究目的の変更(`research_plan.md`)に伴い、実証研究としての重複確認を
> `related_work_empirical.md` に追加した。そこで確認した **LeanLean**(ETH Zurich SRI Lab、2026-10 preprint。
> 実リポジトリの導入コスト込み純トークン削減を、主定理の保存を検証した上で測る公開ベンチマーク)は、
> 本文書の新規性候補 (2)(4) に実質的に重なる。したがって本文書 §5 の「(2)(4) に直接対応する先行研究は
> 見つからなかった」という趣旨の記述は**現在は成り立たない**。(1)–(4) の技術要素は新規性として主張しない。
> 以下の本文は 2026-12-07 時点の調査記録としてそのまま残す。

## 0. 読み方と確認レベル

本文書は、各論文の arXiv abstract ページ / arXiv HTML 全文 / 出版社 PDF を実際に取得して確認した内容だけを記載している。記憶による補完はしていない。各論文に「確認レベル」を付けた。

- **全文**: HTML または PDF の本文を通読、もしくは主要節 (手法・実験・限界) を読んだ
- **部分**: abstract 全文 + 本文の該当箇所をキーワード検索して前後を読んだ
- **abstract**: arXiv abstract のみ
- **検索のみ**: Web 検索結果の要約しか見ていない (一次情報は未確認)

注意: HTML をテキスト化する際に数式 (MathML) を落としたため、数式で書かれた定義・数値の一部は読めていない。該当箇所は「未確認事項」に列挙した。

ProofCompress の新規性候補は以下の 4 点として参照する。

1. AI 生成定理群を対象とした cross-theorem generalization (複数定理 A, B, C を包含する新しい一般定理 G の合成)
2. G の statement + proof の導入コストを含めた library 全体の net description length 会計
3. 候補選択戦略 (random / 構文類似 / 依存グラフ類似) の、同一 LLM token budget 下での比較
4. 上記の公開ベンチマーク

## 1. 概要

- 指定 9 件の URL はすべて、指定されたタイトルの論文に解決した (タイトル不一致なし)。
- 指定 9 件の中に、ProofCompress 全体 (1)〜(4) を包含する研究は**無い**。
- ただし追加検索で見つかった **DreamProver (arXiv:2604.26311, 2026-04)** と **VeriBase (arXiv:2611.01743, 2026-11)** は、論点 (1) の「AI 生成の Lean 定理群を横断して、LLM がより一般的な補題/定理を合成し、証明する」部分と実質的に重なる。論点 (1) を「AI 生成定理に対する cross-theorem generalization そのもの」として主張するのは難しく、主張の絞り込みが必要である。
- 論点 (2) の「抽象化の導入コストを含めた corpus/library 全体の圧縮を目的関数にする」という考え方は、DreamCoder (library の記述長 + 書き換え後プログラムの記述長) で既出である。Stitch と TacMiner も corpus 圧縮を目的関数にするが、TacMiner の定義と報告値は抽象化の定義コストを含まないことを PDF で確認した (Stitch の式は未確認)。REFACTOR は library の node 削減を事後的に報告している。新しいと言えるのは「Lean 4 の定理ライブラリで、LLM が合成した一般定理の statement + proof のコストを計上し、採否判定に使う」という具体化の部分である。
- 論点 (3) (同一 token budget 下での候補選択戦略比較) と論点 (4) (この課題設定の公開ベンチマーク) に直接対応する先行研究は、今回の調査範囲では見つからなかった。ただし「等しい計算予算での比較が必要」という主張は Berlot-Attwell らが既に行っており、DreamProver には意味クラスタリング有無の ablation がある。
- Proof-Refactor (arXiv:2606.03743) は「AI 生成 Lean 証明 + LLM による一般化された helper 設計」という点で近いが、単一ファイル・単一証明単位であり、library レベルと長さ指標を明示的に対象外としている。

## 2. 指定論文 (個別)

### 2.1 REFACTOR: Learning to Extract Theorems from Proofs (arXiv:2402.17032)

- 著者・日付: Zhou, Wu, Li, Grosse / 2024-02-26。確認レベル: **部分** (abstract 全文 + 本文 §5.4, §5.5, Appendix A.3, Appendix B 付近)
- 証明支援系: Metamath (set.mm, 27220 定理)。データは人間が書いた証明。
- 手法: GNN による proof tree 上の node 単位 2 値分類。人間の証明中の定理適用を展開 (expand) して学習データを作り、「どの連結部分木が定理として切り出せるか」を予測する。LLM は使わない。
- 変換対象: 抽出自体は**単一の証明木**から行う。抽出された定理を library 全体にマッチングして書き換える (refactoring procedure)。
- 新しい statement の合成か: **既存証明の部分木を切り出す**方式であり、複数定理を包含する一般定理を新規に合成するわけではない。
- 指標: 人間が使った定理の再現率 (19.6%)、新定理の使用回数、「nodes saved」(Table 5: 合計 407,539 nodes、元データセット由来の 16 定理で 32,413 nodes)、下流 prover (Holophrasm) の成績。
- 本文の重要な記述: 「This improvement in compression is striking, as REFACTOR didn't explicitly consider compression as an objective.」つまり圧縮は目的関数ではなく事後的な観測。
- ProofCompress との関係:
  - (1) 対象は人間の Metamath 証明で、単一証明からの部分証明抽出。cross-theorem の一般定理合成ではない。重なりは小さい。
  - (2) library 全体の node 数削減を報告している点は重なる。ただし「nodes saved」に新定理自体のサイズを差し引いているかは読めた範囲では確認できなかった (未確認事項)。採否判定には使っていない。
  - (3)(4) 該当なし。なお Appendix に、複数証明を横断して頻出部分を取る記号的圧縮 baseline (Vyskočil et al. 2010 類似) との比較がある。

### 2.2 Automatically Generalizing Proofs and Statements (ITP 2025, LIPIcs 352, 12:1–12:18)

- 著者: Gandhi, Tadipatri, Gowers。DOI は Dagstuhl DROPS の同題論文に解決。確認レベル: **部分** (abstract 全文 + PDF 本文の該当箇所)
- 証明支援系: Lean 4。tactic `autogeneralize c in thm` として実装。
- 手法: Olivier Pons のアルゴリズムを拡張した**記号的**な proof term 変換。証明中の定数 (例: 17, 2) の出現を抽象化し、その定数に暗黙に依存する仮定を抽出して一般化された statement と証明を得る。LLM は使わない。本文では LLM ベースの一般化を「risky」(hallucination により真である保証がない) と位置付けている。
- 変換対象: **単一の定理とその証明**。複数定理の共通一般化ではない。
- 指標: 圧縮や長さの定量評価は見当たらない (アルゴリズム記述と例が中心)。
- 本文の重要な記述: 「it is unlikely that any proof-generalization algorithm would be useful when applied to results in Lean's mathlib, since proofs there are already designed to be as general as possible.」(§7)。人間が整備した library では一般化余地が小さいという指摘であり、ProofCompress が AI 生成 library を対象とする動機付けに使える。
- ProofCompress との関係:
  - (1) 「証明から一般定理を得る」点は共通するが、単一証明・記号的・定数の抽象化に限定。cross-theorem でも AI 生成対象でもない。
  - (2)(3)(4) 該当なし。
  - 一般化候補 G の生成器 (LLM 以外の baseline) として利用・比較できる可能性がある。

### 2.3 ProofOptimizer (arXiv:2510.15700)

- 著者・日付: Gu, Piotrowski, Gloeckle, Yang, Markosyan / 2025-10-17。確認レベル: **部分** (abstract 全文 + 序論・関連研究・Appendix の該当箇所)
- 証明支援系: Lean 4。データは AI 生成証明 (Goedel-Prover-V2 による miniF2F / PutnamBench の証明、Seed-Prover の IMO 2025 証明)。
- 手法: expert iteration と RL で証明簡約モデルを学習 (LLM)。推論時は反復的 shortening。
- 変換対象: **単一の証明**。Seed-Prover の証明は補題群に分かれているが、各 sub-lemma を個別に短縮する。
- 指標: Lean token 数による proof length (87% / 57% / 49% 削減)、heartbeats、下流 prover の成績。
- 本文の重要な記述 (Appendix): 「our setup does not consider the space of structure-level simplifications, as we retain all sub-theorem statements from the original proof and only simplify their proofs. In addition, as our proof length metric only measures the length of proofs, it does not take into account unnecessarily long or redundant sub-theorem statements.」
- ProofCompress との関係:
  - (1) 一般定理の合成なし。定理間の共有構造は扱わない。
  - (2) 長さは証明単位。statement のコストや新規補題の導入コストは計上しないと本文が明言している。
  - (3)(4) 該当なし。
  - 証明内部の golfing は ProofCompress と直交する。ProofCompress の「圧縮」が単なる golfing で説明できないことを示すための baseline として必要になる。

### 2.4 Proof-Refactor (arXiv:2606.03743) — 全文精読

- 著者・日付: Fu, Liu, Wang, Yuan / 2026-06-02 (v1)。確認レベル: **全文** (HTML 全文。Appendix の Lean 例と rubric は見出しと一部のみ)
- 証明支援系: Lean 4。データは AI 生成証明 (Claude Code + DeepSeek-V4-Pro で生成した PutnamBench 96 件、Axiom の Putnam2025 12 件)。
- 手法: Claude Code + lean-lsp-mcp による 4 段階 agent。
  1. Extraction: 外部モデルが tactic block を選び、自作の `extract` tactic で standalone theorem (scaffold) に切り出す
  2. Helper Design: 「reads each scaffold together with its owner declaration, and then groups scaffolds by similarity」とし、外部モデル (Gemini 3.1 Pro) が group ごとに helper 宣言を設計する。scaffold をそのまま使わず、より一般的で library 風の statement に書き直す
  3. Proving: helper と scaffold を証明
  4. Proof Repair: helper を使って元の証明を書き直し、scaffold を削除
- 変換対象: **単一の self-contained な Lean ファイル (1 問題 = 1 インスタンス)**。scaffold の類似グルーピングは同一ファイル内の断片に対するものである。
- 新しい statement の合成か: **合成する**。Putnam 1968 B6 の事例では、局所的な断片を `Rat.exists_mem_open_not_mem_compact` や `tendsto_of_mem_ball_one_div_succ` のような一般的補題に一般化している。ただし出発点は 1 つの証明内の断片であり、「別々の定理 A, B, C を包含する G」ではない。
- 指標: rubric ベースの LLM-as-a-judge (structure / signature quality / tactic quality / reuse / human readability の 5 軸)。人手レビュー 28 問との pairwise 一致率 75.0%。長さは副次的診断のみで、ファイル全体の word count の削減率 (PutnamBench 6.5%、Putnam2025 4.5%)。
- 本文の重要な記述:
  - 目的について: 「Proof-Refactor does not include a dedicated length-minimization stage」「These length-based diagnostics are used only as secondary measures」
  - 単一指標への懐疑: 「proof length may reward golfing rather than readability, and the number of introduced lemmas may reward fake modularity」
  - 限界 (§7 Scope): 「each evaluation instance is a self-contained Lean file, and the refactored environment only adds new declarations. The pipeline does not edit existing library declarations, reorganize projects, change imports, or perform multi-file refactoring, so our experiments do not establish project- or library-level scalability.」
  - 失敗モード: 「The design phase may also reject useful problem-specific lemmas when it applies the generality criterion too strictly.」
- ProofCompress との関係:
  - (1) 「AI 生成の Lean 証明」「LLM が一般化された helper statement を設計して証明し、元証明を書き直す」という機構は強く重なる。相違点は、対象が単一証明内の断片であり、複数の独立した定理を横断しないこと。library レベルは明示的に future work とされている。
  - (2) ファイル全体の word count を測っているため、helper のコストは結果的に計上されている。しかし目的関数でも採否基準でもなく、長さ最適化を意図的に退けている。ProofCompress の net description length 採否判定とは立場が逆である。
  - (3) 候補選択戦略の比較はない (外部モデル有無の ablation のみ)。token budget を揃えた比較もない。コストは「single end-to-end pass より高い」と述べるのみ。
  - (4) 評価データは使っているが、ベンチマークとしての公開を主張してはいない (コードは GitHub 公開と記載)。
  - 留意点: Proof-Refactor は「長さ指標は golfing や fake modularity を報酬化しうる」と批判している。ProofCompress は description length を主指標にするので、この批判への応答 (net 会計が fake modularity を罰すること、可読性の副次評価など) を用意する必要がある。

### 2.5 DreamCoder (arXiv:2006.08381)

- 著者・日付: Ellis ら / 2020-06-15。確認レベル: **部分** (abstract 全文 + 本文の description length 言及箇所)
- 対象: DSL (λ 計算) プログラムのコーパス。証明支援系ではない。LLM なし (neural recognition model + 記号的 refactoring)。
- 手法: wake-sleep。abstraction sleep で、タスク横断の共通構造を library に追加する。本文では library の学習が「minimizing the description length of the library plus the description lengths of refactorings of programs found during waking」と等価と説明されている。
- ProofCompress との関係:
  - (2) 「抽象化の導入コスト (library の記述長) + それを使って書き直した corpus の記述長」を最小化するという MDL 会計の**原型**である。論点 (2) の概念的新規性は主張できない。
  - (1) 複数プログラム横断の抽象化という構図は同じ。ただし対象は型付き λ 項で、抽象化は構文的 refactoring から導出され、定理の証明義務は発生しない。
  - (3)(4) 該当なし。

### 2.6 Top-Down Synthesis for Library Learning / Stitch (arXiv:2211.16605)

- 著者・日付: Bowers ら / 2022-11-29。確認レベル: **部分** (abstract 全文 + 序論の utility 説明)
- 対象: DSL プログラムのコーパス。LLM なし。
- 手法: corpus-guided top-down synthesis。本文: 「a good abstraction is one which minimizes the size of the corpus when rewritten with the abstraction」。評価指標は compressivity。
- ProofCompress との関係:
  - (2) corpus 圧縮を utility とする先行研究。utility の厳密な式 (抽象化自体のサイズ項の扱い) は数式が落ちたため未確認。
  - (1) 構文的 anti-unification 型の抽象化であり、G の正しさは書き換えの定義から自動的に従う。ProofCompress では G を独立に証明する必要があり、G が A, B, C の構文的共通部分とは限らない点が異なる。
  - 構文類似に基づく候補選択 baseline の実装参考になる。

### 2.7 Lemma Mining over HOL Light (arXiv:1310.2797)

- 著者・日付: Kaliszyk, Urban / 2013-10-10。確認レベル: **部分** (abstract 全文 + 本文 §5 付近の一部)
- 証明支援系: HOL Light (core library と Flyspeck の proof trace)。人間が書いた library。LLM なし。
- 手法: kernel レベルの inference graph (DAG) 上で、補題の有用性を推定する基準 (直接計算、epcllemma 流、PageRank) を定義し、上位数千の中間補題に名前を付けて再利用可能にする。
- 新しい statement の合成か: **しない**。既に推論過程に現れた中間 statement を選抜して名前を付けるだけである。
- 指標: 追加補題の有無による自動証明 (ATP) 成功率の比較。library サイズの削減ではない。
- ProofCompress との関係:
  - 依存グラフ/推論グラフに基づく補題候補の選抜の先行例である。依頼者の方針どおり、依存グラフに基づく候補探索を新規アルゴリズムとして主張すべきでない根拠になる。
  - (1)(2)(4) 該当なし。(3) 複数の選抜基準を比較しているが、LLM token budget の概念はない。

### 2.8 Anti-unification and Generalization: A Survey (arXiv:2302.00277)

- 著者・日付: Cerna, Kutsia / 2023-02-01 (v5: 2023-06-03)。確認レベル: **abstract** (本文は取得したが精読していない)
- 内容: anti-unification (一般化計算、unification の双対) の研究と応用の初のサーベイと分類枠組み。
- ProofCompress との関係: 複数の項の least general generalization を求める理論的基盤。statement レベルの構文的一般化 baseline の理論的根拠として引用すべきものであり、重複リスクはない。

### 2.9 LeanDojo (arXiv:2306.15626)

- 著者・日付: Yang ら / 2023-06-27。確認レベル: **abstract**
- 内容: Lean のデータ抽出・対話ツールキット、premise 注釈、ReProver (retrieval-augmented prover)、mathlib 由来 98,734 定理のベンチマーク (novel premises split)。
- ProofCompress との関係: 依存関係 (premise) 抽出のインフラとして利用できる。課題設定の重複はない。ベンチマーク (4) としても、証明生成の評価であり圧縮・一般化の評価ではない。

## 3. 追加検索で見つかった関連研究

### 3.1 DreamProver (arXiv:2604.26311, 2026-04-29) — 最重要

- 著者: Zhang, Sun, Bi, Geng, Ma, Li, Si。「Preprint. Under review.」と表示。確認レベル: **全文** (PDF 全 30 ページ。本文 §1〜§6、Appendix A〜F を通読。Appendix D/E の Lean コード例と F の prompt は代表箇所を読んだ)
- 証明支援系: Lean 4。LLM 使用 (GPT-5.3-Codex、Gemini 2.5 Pro、Gemini 3.1 Pro を backbone として評価)。
- 手法 (wake-sleep、各 domain で 5 サイクル。Appendix A):
  - wake (§3.1): 訓練集合 (既存ベンチマークから各 domain 100 問程度) の定理を、現在の lemma library を使って LLM に直接証明させる。証明できない場合は LLM が proof sketch を生成し、`sorry` で残った中間 goal を standalone な定理として切り出す (再帰的分解、最大深さ 3)。「a theorem is learnable by the system if it can be directly proved by the set of currently learned lemmas」であり、learnable な定理が「collected and subject to the evolving process in the sleep stage」となる。
  - sleep (§3.2): 各定理に LLM で自然言語説明を付け、「The embeddings are obtained using a sentence transformer ..., and distances are measured using cosine similarity ... We then apply the K-Means algorithm for clustering, where the number of clusters is determined using the elbow method」。その後「DreamProver then performs abstraction over each cluster, where the grouped theorems and their corresponding descriptions are provided as input context to an LLM to generate candidate lemmas that can be used to prove the theorems in the cluster.」
  - 候補の検証 (§3.2): 「we measure the structural similarity ... between each candidate lemma and the theorems in the cluster, and retain a lemma if its maximum similarity exceeds a predefined threshold」。式木 (簡約した一階論理式木) の整合度による**類似度の足切り**である。
  - library 更新 (§3.2): (1) 使用頻度の低い補題の忘却 (「removes those that are least frequently used once the library reaches its maximum capacity」「maintains a concise lemma library of fewer than 100 lemmas」)、(2) tree edit distance による重複除去、(3) 残った候補を LLM の直接 prompting で形式証明。
- 依頼された 4 点への回答:
  - **(a) クラスタ内の元定理の証明を、合成補題からの導出に書き換えて再検証するか: しない。** §3.2 の採否は構造類似度の閾値と、補題自体が証明できるかどうかだけで決まる。全文 (Appendix 含む) を `rewrit / replace / re-prov / refactor` で検索しても、該当する工程の記述は無い。補題が実際に使われるかどうかは、次の wake サイクルと推論時に LLM が自発的に使った回数として事後的に観測されるだけである (§4.3 Table 2: Lemma Usage)。Appendix F.3 の抽象化 prompt も「Please propose new general theorems that are closely related to the above theorems ... can be used to prove the above theorems」「Do NOT prove any theorem」と statement の提案だけを求めている。
  - **(b) 記述長 / library サイズ / net 圧縮の指標: 無い。** 全文に description length / MDL の語は現れない。library サイズに関する記述は、容量上限 (100 補題未満)、Table 2 の補題数 (Inequality 41、Number Theory 75、Combinatorics 39)、ablation での「The excessive library size further reduces performance」のみ。proof length (§4.2、Appendix C の Table 8/9) は**未見のテスト問題に対して生成した証明の平均長**を baseline と比べたもので、補題の statement・証明のコストを加えた会計ではない。Appendix E の例では使用した補題の証明は `<proof>` と省略表示されている。proof length の単位 (行数か token 数か) は明記されていない。
  - **(c) クラスタ入力は完全な AI 生成の証明済み定理か、中間 subgoal か: 主に中間 subgoal (証明済みのもの)。** 入力は wake で集めた learnable theorems で、訓練定理そのものが直接証明できた場合のそれと、LLM が proof sketch から切り出した中間定理のうち証明できたものから成る。Figure 1 の例では `theorem_sum_sq`、`theorem_abc_bound` といった切り出し subgoal が Learnable Theorems として並ぶ。Appendix F.3 の注釈 prompt は入力を「a subgoal in a problem that you are going to prove」と呼び、抽象化 prompt は「a set of theorems that you proved」と呼ぶ。訓練問題の statement 自体は既存ベンチマーク (AIPS、FormalMATH、LeanGeo-Bench、FormalML) 由来で、AI 生成なのは subgoal の statement と全ての証明である。
  - **(d) クラスタ形成と、選択戦略の同一予算比較: embedding ベースのみ。戦略間比較は無い。** クラスタは LLM 生成の自然言語説明の sentence embedding に対する K-Means で作る。依存グラフは使わない。構造類似度と tree edit distance は候補補題の検証と重複除去に使うだけである。§4.3 Table 3 の ablation は「- library optimization」(76)、「- cluster evolving」(53)、「No library」(55)、「+ retrieval (LEGO-Prover)」(61) vs 本体 (104) の 5 条件で、指標は不等式 3 ベンチマークの解けた問題数。random / 構文 / 依存グラフといったクラスタリング・選択戦略同士の比較ではなく、条件間で token budget を揃えたという記述も無い。予算の統制は試行回数の上限 (Appendix A) と、baseline との出力 token 数比較 (Table 5〜7) にとどまる。
- 指標: 未見定理の証明成功数 (Hilbert 比で平均 61% 改善と記載)、出力 token 数、テスト証明の長さ、補題使用統計 (訓練集合由来の補題の 58% がテストで再利用、証明できた定理の 71% に寄与と記載)。
- ProofCompress との関係:
  - (1) **強く重なる**。「AI が生成・証明した複数の Lean 定理をまとめ、LLM がそれらを証明できる一般補題を合成し、独立に証明する」という中核機構が既にある。
  - 残る差分: 元定理を G からの導出に置換して検証する工程が無いこと、採否が類似度の閾値であること、目的が未見問題の証明成功率であること、記述長会計が無いこと、候補選択戦略の比較が無いこと。これらは全文を読んだ上で確定した。
  - なお、合成された補題は Appendix D の例を見る限り AM-GM、Cauchy-Schwarz、Titu の補題といった既知の定理が中心で、本文も「the proposed lemmas are typically well-known theorems with clean and concise forms」と述べている。

### 3.2 VeriBase (arXiv:2611.01743, 2026-11-01)

- 著者: Zhang, Li, Chen, Zhou, Xie, Yao。確認レベル: **全文** (PDF 本文 §1〜§9 を通読。図表の数値は PDF テキスト抽出で一部崩れている)
- 証明支援系: Lean 4。対象はソフトウェア検証タスク (仕様が与えられ、コード実装とその正しさの証明を生成する)。LLM agent 使用 (構築は Claude Code + DeepSeek V4 Pro、評価は 3 種の backend)。素材は LLM が解いた検証タスクの成功解。
- 手法 (3 段階):
  - Proving (§3.1): 各タスクを agent が解き、Lean で検証された解を得る。
  - Generalization (§3.2): **タスク内**の一般化。コードは refactoring (関数の切り出し) と refinement (固定の型・演算をパラメータ化) を行う。定理は proof refactoring と theorem refinement を行う。
  - Harvesting (§3.3): **タスク横断**の統合。候補宣言を library に Add / Skip / Merge し、必要なら library レベルの refactoring を行う。
- 依頼された 4 点への回答:
  - **(a) 元の証明を新しい定理からの導出に書き換えて再検証するか: タスク内では行う。タスク横断では、元の解を統合後の library で書き直すことはしない。**
    - タスク内 (§3.2.2): 「For each selected fact, the agent makes the variables and premises on which the fact depends explicit in a named theorem and reconstructs its proof. The agent then replaces the original proof fragment with an application of that theorem, supplying the corresponding arguments and hypotheses. Finally, VeriBase invokes Lean to check the refactored proof.」refinement 後も「The agent reconstructs the proofs of the refined auxiliary theorems and updates any dependent proofs, and then invokes Lean to verify both the refined theorems and their dependent proofs.」元の target theorem の statement は変えない。これは 1 つの証明から切り出した補題を一般化して元証明に戻す操作で、Proof-Refactor と同型である。
    - タスク横断 (§3.3): Merge は「existing declarations overlap with the candidate but do not subsume it」の場合に「incorporates the functionality or properties into the existing interface and updates dependent declarations」。さらに「the harvester may extract code shared by several declarations, rewrite existing declarations against a more general interface, or move related declarations into a common module」「After processing a batch, the harvester compiles the affected modules; unsuccessful edits are repaired or rolled back」。書き換えと再検証の対象は **library 内の宣言**であり、素材となった各タスクの解 (target theorem の証明) を統合後の library から導出し直す工程は記述されていない。library は「fixed during evaluation」で、別のテストタスクを解く際の参照物として使われる。
    - Figure 5 の例は、片側 range についての定理を既存の両側 range の定理へ一般化して統合するもので、複数タスク由来の重複定理を 1 つの一般形にまとめる操作に当たる。ただし判断は agent に委ねられ、「A, B, C を G の系として導出して検証する」という形の受理条件は無い。
  - **(b) 記述長 / library サイズ / net 圧縮の指標: 無い。** 指標は §5.1 で task success rate、average completion time、average API cost の 3 つと明記されている。library の大きさは記述的に報告されるだけである (general library は 4,848 宣言、「about 54K lines of Lean 4 code」。§4、§4.1)。§5.4 (RQ3) の「library size」は library 構築に使ったタスク数 (100 / 500 / 4,191) と成功率の関係である。§5.5 Table 4 は harvesting が宣言数を減らすことを示すが (w/o Harvesting 17,145 宣言 → Full 5,940 宣言)、論拠は「producing a smaller library with less retrieval noise」であり、圧縮量を目的や採否基準にはしていない。新定理の導入コストを差し引く会計も無い。
  - **(c) 入力は完全な AI 生成の証明済み定理か、中間 subgoal か: 両方。** 素材は Lean で検証済みの完全なタスク解 (AI 生成のコード + target theorem の証明)。ただし library に入る定理候補は、その証明内部の `have` などから切り出して一般化した補助定理である (§3.2.2)。タスクの仕様を符号化する宣言は候補から除外される (§3.3)。タスクの仕様と target theorem の statement はベンチマーク由来である。
  - **(d) 候補のまとめ方と、選択戦略の同一予算比較: embedding 類似度による頻度足切り + agent による探索。戦略間比較は無い。** 「For each extracted declaration, VeriBase generates a short description and embeds it using all-MiniLM-L6-v2. We define the cross-task frequency of a candidate as the number of distinct task files containing a declaration whose description embedding has similarity above a predefined threshold to the candidate. Candidates below a minimum frequency are removed」(閾値 0.8、最小頻度 3。§4)。その後は source-task 単位の batch ごとに、agent が library の module 階層と宣言名・内容を検索して重複を探す。依存関係は batch 内の処理順 (code → theorems) の決定に使うだけで、類似候補の探索には使わない。§5.5 の ablation (Raw Solution Retrieval、w/o Code、w/o Theorems、w/o Generalization、w/o Harvesting) は「test tasks, backend LLM, retrieval scoring, and per-task inference budget remain fixed across settings」と推論時の予算は揃えているが、比較対象は pipeline の構成要素であって候補選択戦略ではなく、library 構築側の予算を揃えた比較でもない。
- その他: 構築コストは general library で約 $431 (proving を除くと約 $62) と報告 (§4.3)。コードと library は GitHub で公開と記載 (§9)。関連研究で DreamProver を引用し、差分を「coordinated transformation of executable code and its associated theorems」と位置付けている (§7.1)。
- ProofCompress との関係:
  - (1) AI 生成の Lean 解から補助定理を切り出して一般化し、タスク横断で重複を統合して依存宣言を更新・再コンパイルする。機構は近い。相違点は、領域がソフトウェア検証でコード中心 (code-first) であること、統合が agent の裁量による Add/Skip/Merge であること、元の解を G から導出し直す検証が無いこと。
  - (2) 該当なし (確定)。
  - (3) 該当なし (確定)。
  - (4) library とコードは公開だが、一般化・圧縮課題のベンチマークではない。

### 3.3 Automated Discovery of Tactic Libraries / TacMiner (arXiv:2503.24036)

- 著者: Xin, Xin, Poesia, Goodman, Chen, Dillig。PDF のヘッダに「Proc. ACM Program. Lang., Vol. 9, No. OOPSLA2, Article 343. Publication date: October 2025」と表示。確認レベル: **部分** (abstract 全文、PDF の §1、§5、§6.1〜6.2 の定義、§8 の設定と RQ2 を読んだ。§3〜§4、§6.3 以降の詳細、§8.4〜8.5、Appendix は未読)
- 証明支援系: Rocq (Coq)。Ltac のみ対応と記載。データは人間が書いた証明 918 件 (CoqArt、CompCert、BigNums など)。発見アルゴリズムは記号的 (LLM なし)。LLM (Copra) は下流評価でのみ使用。
- 手法: Tactic Dependence Graph (TDG) 上で、複数証明に共通する同型部分グラフを探索して custom tactic を学習し、証明を書き直す。baseline は Peano の anti-unification 方式。
- 圧縮目的の正確な定義 (PDF から確認):
  - Definition 5.1: 目的関数 O(τ, Π) を最大化する tactic τ を求める。O は `f(Π, Refactor(Π, τ))` の形で書けるものとする。
  - Definition 5.2 (Compression power): 「Given proof corpus and tactic τ, let Π′ = {π′ | π ∈ Π ∧ π′ = Refactor(π, τ)}. Then, the compression power of τ modulo Π」は `CP(τ, Π) = Σ_{π∈Π} Size(π) / Σ_{π′∈Π′} Size(π′)`。分母は書き換え後の**証明**のサイズの総和だけで、**tactic 定義自体のサイズは含まれない**。
  - Definition 5.3: library 合成は、各ステップで最大圧縮の tactic を 1 つずつ選ぶ逐次問題として定義 (集合としての最適化は適用順序依存のため採らないと Remark に記載)。
  - Definition 6.5 (Effectiveness): `E(Ψ, Π) = (Size(G) − 1) × F(Ψ, Π)`。F は候補を corpus 内で適用できる回数。本文の「we also need to take into account the size of the tactic」は、「when an embedding of the tactic is used for contracting the proof, the size of the proof shrinks by Size(G) −1」という**適用 1 回あたりの削減量**として tactic のサイズを使うという意味であり、定義コストを差し引く罰則項ではない。
- 報告値に tactic 定義コストは含まれるか: **含まれない**。§8.3 の圧縮率は Definition 5.2 の CP であり、しかも 65% の証明で tactic を学習し、残り 35% の**テスト集合の証明**を書き換えたときの値である。「Across all benchmarks, the compression power of TacMiner is 1.35 for TacMiner vs 1.1 for Peano—this means that ... the size of the proof corpus can be reduced by 26%」。学習した tactic の定義サイズを加えた net 値は報告されていない。証明サイズの単位は tactic 適用数 (Table 2 の説明「average proof size in terms of the number of tactic applications」)。
- ProofCompress との関係:
  - 依存グラフに基づく cross-proof の共通構造発見と、corpus 圧縮を目的関数にする点は既出である。依存グラフ類似による候補探索を新規アルゴリズムとして主張できない根拠になる。
  - (2) については、TacMiner の目的関数と報告値は**抽象化の導入コストを含まない**。初版で「抽象化サイズ込みの圧縮」と書いたのは誤読だったので訂正する。導入コスト込みの会計の先行例として挙げられるのは DreamCoder (library の記述長 + 書き換え後プログラムの記述長) であり、TacMiner ではない。
  - 相違点: 抽象化されるのは tactic (証明手続き) で定理 statement ではなく、証明義務は生じない。Rocq・人間の証明・LLM 不使用。

### 3.4 Library learning への批判 (Berlot-Attwell ら)

- 「Library Learning Doesn't: The Curious Case of the Single-Use "Library"」(arXiv:2410.20274, 2024-10-26)。確認レベル: **abstract + 本文一部**。LEGO-Prover (Isabelle) と TroVE を分析し、「function reuse is extremely infrequent on miniF2F and MATH」と報告。
- 「LLM Library Learning Fails: A LEGO-Prover Case Study」(arXiv:2504.03048, 2025-04-03)。確認レベル: **abstract**。「the improvements in task accuracy vanish once computational cost is accounted for」とし、「ensuring that an equal computational budget is used for baselines」を含むより厳格な評価基準を要求している。
- ProofCompress との関係: 論点 (3) の「同一 token budget での比較」は、この批判が要求する評価基準に沿ったものであり、動機付けとして引用すべきである。同時に、「等しい計算予算で比較すべき」という方法論上の主張自体は ProofCompress の独自性ではない。また、補題の再利用が実際には稀という知見は、ProofCompress の採否基準 (実際に A, B, C の証明が G を使って短くなったことを検証する) の意義を支える。

### 3.5 LEGO-Prover (arXiv:2310.00656, 2023-10-01)

- 確認レベル: **abstract + 本文一部** (§3.3 Evolver の冒頭)
- 証明支援系: Isabelle (批判論文側の記述で確認)。LLM 使用。証明過程で生成された補題 (AI 生成) を skill library に蓄積し、evolver が LLM への prompting で skill を変形して再利用性を高める (「The lemmas extracted from the prover are mostly problem-specific ... The objective of the evolver is to create or refine these skills」)。
- 指標: miniF2F の pass rate。
- ProofCompress との関係: (1) AI 生成補題の LLM による一般化という点で先行するが、個別 skill の変形であって複数定理を包含する G の合成ではない。既存証明の書き換えや圧縮会計もない。3.4 の批判により有効性に疑義が出ている。

### 3.6 証明最適化 / golfing 系 (単一証明)

- **ImProver** (arXiv:2410.04753, 2024-10-07)。確認レベル: **abstract + 一部**。Lean の証明を任意指標 (長さ、可読性など) で書き換える LLM agent。単一証明単位。
- **ImProver 2** (arXiv:2605.22885, 2026-05-21)。確認レベル: **abstract + 一部**。Lean 4。指標は length (tactic 数)、dependencies (明示的に参照する外部補題数)、modularity (証明内の独立 subproof 数)。単一の定理・証明を入力とする定式化。
- **Lean Refactor** (arXiv:2605.20244, 2026-05-18)。確認レベル: **abstract + 一部**。retrieval-augmented agent による多目的 refactoring (長さ、コンパイルコスト、バージョン互換)。競技系で 70% 超、研究リポジトリで 20% 超の token 圧縮と記載。Appendix の `proof_length` は宣言の証明部分の token 数を測る実装であり、証明単位の指標と読める。
- ProofCompress との関係: いずれも定理間の共有構造や一般定理の合成は扱わない (読んだ範囲では)。(1)〜(4) の重複は小さいが、「証明内 golfing だけで同等の library 縮小が得られないこと」を示す baseline として必須である。

### 3.7 検索結果の要約のみで確認したもの (一次情報未読)

- Divide and Abstract (Min ら, ICLR 2026 と表示): corpus 全体から共通概念を抽出して再利用可能な抽象として形式化する autoformalization 手法とされる。DreamProver の関連研究でも言及あり。
- MathlibLemma (arXiv:2602.02561): Mathlib に欠けている folklore 補題の生成とベンチマーク (4,028 件の Lean statement)。補題の追加であり統合・圧縮ではないとされる。
- Strat2Rocq (arXiv:2510.10131): LLM 生成の自然言語証明から再利用可能補題を抽出して Rocq に追加するとされる。
- Librarian「Refactoring Codebases through ...」(arXiv:2506.11058): コードベースの refactoring で MDL が好ましい refactoring と最もよく相関すると報告しているとされる (証明ではなくコード)。
- 「How Far Apart Are Two Proofs?」(arXiv:2611.31811): Lean/Mathlib での証明の非類似度指標。重複議論の検出や補題切り出し候補の発見を用途に挙げているとされる。
- ATLAS (arXiv:2502.05567): abstract を確認した。autoformalization 用の並列コーパス生成であり、本課題とは無関係と判断した。

## 4. 比較表

| 研究 | 証明支援系 / 対象 | データ | LLM | 変換単位 | 新しい一般 statement の合成 | 主指標 | 導入コスト込みの全体圧縮 |
|---|---|---|---|---|---|---|---|
| REFACTOR | Metamath | 人間 | なし (GNN) | 単一証明から抽出 → library に適用 | なし (部分木の切り出し) | 抽出精度、nodes saved、prover 成績 | library の node 削減を報告 (目的関数ではない。新定理コストの扱いは未確認) |
| Gandhi ら ITP 2025 | Lean 4 | 人間 (例題) | なし | 単一証明 | あり (記号的、定数の抽象化) | 定性的 | なし |
| ProofOptimizer | Lean 4 | AI 生成 | あり (学習) | 単一証明 | なし | 証明の token 長 | なし (statement と補題コストは対象外と明言) |
| Proof-Refactor | Lean 4 | AI 生成 | あり (agent) | 単一ファイル内の証明断片 | あり (helper 宣言) | rubric (LLM judge) | ファイル word count を副次診断として報告のみ |
| DreamCoder | DSL プログラム | 合成タスク | なし | corpus 横断 | 構文的抽象化 | タスク成功、記述長 | あり (library + 書き換え後プログラムの記述長) |
| Stitch | DSL プログラム | 既存 corpus | なし | corpus 横断 | 構文的抽象化 | compressivity | corpus 圧縮が utility (式の詳細は未確認) |
| Lemma Mining (HOL Light) | HOL Light | 人間 | なし | library の推論グラフ | なし (既存中間補題の選抜) | ATP 成功率 | なし |
| Anti-unification Survey | 理論 | — | — | — | — | — | — |
| LeanDojo | Lean | 人間 (mathlib) | あり (prover) | — | なし | 証明成功率 | なし |
| DreamProver | Lean 4 | AI 生成 (証明済みの中間 subgoal が中心) | あり | 定理クラスタ横断 (説明文 embedding の K-Means) | **あり (クラスタごとに一般補題)**。元定理の証明の置換・再検証は無し | 証明成功数、token、テスト証明の長さ | なし (全文で確認。容量上限と忘却のみ) |
| VeriBase | Lean 4 (ソフトウェア検証) | AI 生成 (完全なタスク解から補助定理を切り出し) | あり | タスク内 + タスク横断 (embedding 頻度足切り + agent 探索) | あり (refinement と Merge)。タスク内は元証明を置換・再検証、横断は library 内宣言のみ更新 | タスク成功率、時間、API コスト | なし (全文で確認。宣言数・行数は記述的報告のみ) |
| TacMiner | Rocq | 人間 | 発見は記号的 | 証明 corpus 横断 (依存グラフ) | tactic の合成 (定理ではない) | compression power = Σ Size(π) / Σ Size(π′) | **なし** (tactic 定義コストは分母に含まれない。報告値は held-out テスト証明の圧縮) |
| LEGO-Prover | Isabelle | AI 生成 | あり | 個別 skill | 個別補題の変形 | pass rate | なし |
| ImProver / ImProver 2 / Lean Refactor | Lean 4 | 人間 + AI 生成 | あり | 単一証明 | なし | 長さ、modularity など | なし |
| **ProofCompress (構想)** | Lean 4 | AI 生成 | あり | 複数定理 → 一般定理 G → 各証明を G から導出 | あり | library 全体の net description length | あり (採否基準) |

## 5. 重複リスク評価

評価は「ProofCompress の新規性主張を、その研究が既に行っているとして否定されるリスク」を示す。

| 研究 | リスク | 理由 |
|---|---|---|
| DreamProver | **高** (論点 1) / 低 (論点 2, 3, 4) | (全文確認後も評価は変わらず) AI が生成・証明した Lean の中間定理群を embedding でクラスタリングし、LLM がクラスタを証明できる一般補題を合成・証明する。論点 (1) の機構がほぼ既出。元証明の置換検証、記述長会計、選択戦略の比較はいずれも無いと確定。論点 (3) は「クラスタリング有無」の ablation があるだけなので 低〜中 から 低 に下げた |
| VeriBase | **中〜高** (論点 1) / 低 (その他) | (全文確認により暫定を外した。評価は変わらず) AI 生成 Lean 解から補助定理を切り出して一般化し、タスク横断で重複を Merge して依存宣言を更新・再コンパイルする。タスク内では元証明を新定理の適用に置換して再検証する。ただし領域はソフトウェア検証でコード中心、統合は agent の裁量、指標は成功率・時間・コストで、圧縮会計も選択戦略比較も無い |
| Proof-Refactor | **中** | AI 生成 Lean 証明に対し LLM が一般化 helper を設計・証明して元証明を書き直す点が近い。ただし単一ファイル限定で、library レベルは future work と明記。長さ最適化を意図的に退けており、(2)(3) は重ならない |
| TacMiner | **中** (依存グラフ探索と corpus 圧縮目的) / **低〜中** (論点 2。中から引き下げ) / 低 (論点 1) | 依存グラフによる cross-proof 共通構造発見と corpus 圧縮目的は既出。ただし compression power は tactic 定義コストを含まず、報告値もテスト証明の圧縮なので、「導入コスト込みの net 会計」の先行例にはならない。対象は Rocq の tactic で、定理 statement の合成や LLM は無い |
| DreamCoder / Stitch | **中** (論点 2 の概念) / 低 (その他) | library の記述長 + 書き換え後 corpus の記述長という MDL 会計の原型。プログラム領域であり、証明義務を伴う一般定理ではない |
| REFACTOR | **低〜中** | library 圧縮を報告しているが目的関数ではない。Metamath・人間の証明・単一証明からの抽出 |
| Berlot-Attwell ら (2 本) | **低〜中** (論点 3 の方法論) | 等しい計算予算での比較の必要性を既に主張。候補選択戦略の比較自体は行っていない |
| LEGO-Prover | **低〜中** | AI 生成補題の LLM による一般化の先行例だが、個別補題の変形で、圧縮会計なし。有効性に批判あり |
| Gandhi ら ITP 2025 | **低** | 単一証明の記号的一般化。LLM・cross-theorem・圧縮いずれも無い |
| ProofOptimizer | **低** | 単一証明の短縮。構造レベルの簡約と statement コストは対象外と明言 |
| ImProver / ImProver 2 / Lean Refactor | **低** | 単一証明の最適化 |
| Lemma Mining over HOL Light | **低** | 既存中間補題の選抜。新規アルゴリズムとして主張しない依存グラフ探索の先行例 |
| Anti-unification Survey | **低** | 理論的背景 |
| LeanDojo | **低** | インフラ |

### 論点別のまとめ

- **(1) cross-theorem generalization over AI-generated theorems**: この表現のままでは DreamProver (および VeriBase) により新規性を主張しにくい。残る差分は「G を使って元の定理 A, B, C の証明を実際に短い導出に置き換え、Lean で検証する」「置換後の library 全体が net で縮むときだけ採用する」という圧縮志向の受理基準と、目的 (証明成功率ではなく library の保守性・冗長性削減) である。
- **(2) 導入コスト込みの library レベル net 圧縮会計**: 概念は DreamCoder で既出 (Stitch も corpus 圧縮を utility とするが式は未確認)。TacMiner、DreamProver、VeriBase はいずれも導入コスト込みの会計を行っていないことを確認した。したがって「証明ライブラリに対して、新しい定理の statement + proof のコストを差し引いた net 圧縮を採否基準にする」研究は、今回確認した範囲では見つかっていない。主張は「MDL 的会計という既知の考え方を、LLM 合成の一般定理を含む Lean 定理 library に適用した」という形にとどめるべきである。記述長の定義 (token 数、項サイズなど) を明確にしないと、既存研究の指標との差が不明確になる。
- **(3) 同一 token budget 下での候補選択戦略比較**: 直接の先行例は見つからなかった。DreamProver と VeriBase はどちらも embedding 類似度だけを使い、選択戦略同士の比較を報告していないことを全文で確認した。4 論点の中では最も主張しやすい。ただし DreamProver のクラスタリング有無の ablation と、Berlot-Attwell らの「等しい計算予算で比較すべき」という方法論的主張には言及が必要。
- **(4) 公開ベンチマーク**: 「複数定理の共通一般化 + net 圧縮」を課題とするベンチマークは、検索した範囲では見つからなかった。ただし検索は網羅的ではない。

## 6. 未確認事項

一次情報から確認できなかった点、および確認が浅い点を列挙する。

1. **数式の欠落**: HTML → テキスト変換で数式を落としたため、以下は地の文からの理解にとどまる。
   - REFACTOR の序論にある library 削減量の具体値 (本文では「approximately k nodes」の数値部分が欠落。Table 5 の数値は読めた)
   - REFACTOR の「nodes saved」が、新規定理自体のサイズを差し引いた net 値かどうか
   - Stitch の utility 関数の厳密な式 (抽象化自体のサイズ項の扱い)
   - (解消) TacMiner の compression power の定義と報告値の扱いは PDF で確認した (§3.3)。残る未確認は、Size(π) の形式的定義の箇所 (Table 2 の説明から tactic 適用数と読めるが、定義文は特定していない)
   - DreamCoder の目的関数の式
   - (解消) DreamProver の数値は PDF で確認した
2. **読んだ範囲が限定的な論文**:
   - DreamProver: 全文確認済み。残る未確認は、proof length の単位 (行数か token 数か明記なし)、構造類似度の閾値と library 容量上限の具体値、Appendix D/E の Lean 例の全件。コードが公開されているかは本文から確認できなかったので、実装が論文の記述と一致するかも未確認
   - VeriBase: 全文確認済み。残る未確認は、PDF テキスト抽出で崩れた表 (Table 2、Table 3 の一部の数値)、公開リポジトリの中身 (prompt、Merge の実際の挙動)。「元のタスク解を統合後の library で書き直さない」という判断は、本文にその工程の記述が無いことに基づく
   - TacMiner: §3〜§4、§6.3 以降、§8.4〜8.5、Appendix は未読
   - Lean Refactor / ImProver 2 / ImProver: abstract とキーワード周辺のみ。複数証明を横断する共有補題の導入を全く行わないとまでは断定できない
   - Proof-Refactor: Appendix A の Lean 例と rubric 全文は未読
   - Anti-unification Survey、LeanDojo: abstract のみ
   - DreamCoder、Stitch、Lemma Mining over HOL Light、LEGO-Prover、Library Learning Doesn't: abstract と本文の一部のみ
   - LLM Library Learning Fails (arXiv:2504.03048): abstract のみ
3. **一次情報を開いていないもの** (検索結果の要約のみ): Divide and Abstract、MathlibLemma、Strat2Rocq、Librarian (arXiv:2506.11058)、「How Far Apart Are Two Proofs?」(arXiv:2611.31811)、EACL 2026 の library learning 批判論文、TroVE、LILO、Peano、Vyskočil et al. 2010 (REFACTOR が baseline として引用する証明圧縮研究)。
4. **出版状況**: Proof-Refactor が ICML 2026 の virtual サイトに掲載されているという検索結果があったが、ページ自体は開いていない。Divide and Abstract の会議 (ICLR 2026 / ICML 2026 の両方が検索結果に出た) も未確認。
5. **版の差異**: arXiv の最新版を取得したが、版ごとの差分は確認していない。
6. **検索の網羅性**: Web 検索は standard モードで 9 クエリを実行した (extended 検索は未使用)。2026 年後半の未索引の preprint、査読中の論文、arXiv 以外 (OpenReview、workshop) は漏れている可能性がある。「該当する先行研究が見つからなかった」という記述は、この範囲内での結果である。特に論点 (3)(4) の「先行例なし」は、投稿前に OpenReview と arXiv の直接検索で再確認することを勧める。

## 7. 参照 URL

- REFACTOR: https://arxiv.org/abs/2402.17032
- Automatically Generalizing Proofs and Statements: https://doi.org/10.4230/LIPIcs.ITP.2025.12
- ProofOptimizer: https://arxiv.org/abs/2510.15700
- Proof-Refactor: https://arxiv.org/abs/2606.03743
- DreamCoder: https://arxiv.org/abs/2006.08381
- Stitch: https://arxiv.org/abs/2211.16605
- Lemma Mining over HOL Light: https://arxiv.org/abs/1310.2797
- Anti-unification and Generalization: A Survey: https://arxiv.org/abs/2302.00277
- LeanDojo: https://arxiv.org/abs/2306.15626
- DreamProver: https://arxiv.org/abs/2604.26311
- VeriBase: https://arxiv.org/abs/2611.01743
- TacMiner: https://arxiv.org/abs/2503.24036
- Library Learning Doesn't: https://arxiv.org/abs/2410.20274
- LLM Library Learning Fails: https://arxiv.org/abs/2504.03048
- LEGO-Prover: https://arxiv.org/abs/2310.00656
- ImProver: https://arxiv.org/abs/2410.04753
- ImProver 2: https://arxiv.org/abs/2605.22885
- Lean Refactor: https://arxiv.org/abs/2605.20244
- ATLAS: https://arxiv.org/abs/2502.05567
