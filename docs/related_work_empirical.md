# ProofCompress 追加先行研究調査: 「生成過程と一般化可能性・圧縮可能性」という実証的問いについて

調査日: 2026-12-08。`docs/related_work.md`(2026-12-07、圧縮・一般化アルゴリズムの調査)の続編であり、そこに書いた内容は繰り返さない。

対象とする問い:

- **RQ1**: 自然に AI が生成した Lean 4 形式証明ライブラリには、どの程度の cross-theorem 一般化可能性(複数定理を包含する一般定理 G を導入し、G の導入コスト込みでライブラリ全体の記述長が減る余地)があるか。
- **RQ2**: 生成過程(各定理を独立に生成 / 過去の定理・証明を参照しながら逐次生成 / 一般化を促して逐次生成 / 人間が作成・整理)によって、その余地はどう変わるか。

## 0. 調査範囲と方法

### 0.1 確認レベルの定義

- **[本文確認]**: PDF または HTML の本文を取得して読んだ。次の 2 種類を区別する。
  - (直読): PDF をテキスト化し、自分で該当箇所を読んだ。
  - (要約経由): ページ取得ツールが本文を読み、こちらの質問に答えた結果を使った。このツールは小型モデルによる要約を返し、長い原文の引用はできない。数値や記述の転記ミスがありうる。
- **[アブストラクト確認]**: arXiv の abs ページ、または会議の公式ページを取得した(要約経由)。本文は読んでいない。
- **[検索結果の要約のみ]**: Web 検索の結果要約に出てきただけで、一次情報は開いていない。
- **[実装確認]**: 公開リポジトリの README、ファイル一覧、メタデータ(ライセンス、更新日、toolchain ファイル)を GitHub の公開 API と raw ファイルで取得した。コードは実行していない。ソースコードの中身も精読していない。

### 0.2 使った検索クエリ(Web 検索、計 21 本。うち 2 本は extended モード)

1. `LeanLean Lean proof library compression 2026 arXiv`
2. `"LeanLean" benchmark compressing Lean codebases Rögnvaldsson Szegedy`(extended)
3. `DreamProver GitHub code wake-sleep theorem proving Lean 4 lemma library`
4. `VeriBase GitHub Lean 4 verified library software verification harvesting generalization`
5. `redundancy duplication analysis of AI-generated Lean formal mathematics library autoformalization structural properties`
6. `LLM-generated code vs human-written code clones duplication redundancy empirical study`
7. `Mathlib dependency network analysis empirical study formal mathematics library graph structure`
8. `compression minimum description length mathematics interestingness formal proofs Mathlib compressibility`
9. `skill library accumulation LLM agents independent vs incremental generation redundancy reuse analysis of learned library structure`
10. `Archive of Formal Proofs duplicate lemmas redundancy detection empirical analysis Isabelle library clones`
11. `"It Compiles. Now What?" Assessing Research-Level Autoformalization Beyond Correctness arXiv Ilin LeanEval structural audit`
12. `does generation process affect library structure: LLM theorem proving with accumulated lemma library versus independent proving, redundancy compressibility of resulting Lean proofs empirical comparison`(extended)
13. `GitClear AI copilot code quality duplicated code blocks increase refactoring "moved" code decline report`
14. `LLM-generated code lacks abstraction reuse "code reuse" functions redundancy measurement benchmark library learning refactoring compressibility MDL`
15. `AI-generated Lean proofs style analysis versus human Mathlib proofs "have" statements long proofs lack of lemma reuse statistics Aryal OR "Euclid" 2026`
16. `Tau Ceti Lean library AI-generated OR "atlas-lean" Meta AI-generated Lean library how generated agents`
17. `"Mining the Archive of Formal Proofs" Blanchette Haslbeck Matichuk Nipkow statistics size dependencies proof style`
18. `LLM agents building mathematical theory incrementally vs one-shot each theorem independently Lean library "from scratch" reuse of earlier lemmas ablation without access to previous proofs redundancy`
19. `Kolmogorov complexity OR "description length" OR compressibility of proof corpus Lean Mathlib statistics "proof terms" sharing subterm duplication study`
20. `near-duplicate lemmas across AI-generated Lean proofs same lemma reproved repeatedly redundancy across problems analysis "re-prove" helper lemmas miniF2F generated proofs corpus`
21. GitHub のリポジトリ名検索(公開 API): `DreamProver` / `VeriBase` / `lean-census`

### 0.3 調べていない範囲

- OpenReview はブラウザ検証で遮断され、本文を取得できなかった。
- X(旧 Twitter)、Zulip、Google Scholar、Semantic Scholar の引用グラフは調べていない。
- arXiv のサイト内検索は使っていない(Web 検索エンジン経由のみ)。
- 2026 年 11 月下旬以降の preprint は検索エンジンに未収録の可能性がある。

## 1. 結論の要約

1. **RQ2(独立生成 vs 逐次生成で、できあがった Lean ライブラリの一般化可能性・圧縮可能性がどう違うか)を統制して比較した研究は、今回の範囲では見つからなかった。** 近いものは次の 3 系統で、いずれも問いの一部しか扱っていない。
   - Berlot-Attwell らの LEGO-Prover ablation(`related_work.md` §3.4 に既出)。定理間の共有を切った条件と比べているが、指標は正答率と再利用回数で、成果物の圧縮可能性ではない。
   - ContinualSkillBench(arXiv:2608.03874)。逐次実行と独立実行を比べ、スキルの蓄積と再利用を報告するが、対象は一般のエージェントタスクである。
   - RepoReuse(arXiv:2609.35357)。逐次的にコードを足していくと重複実装が増えることを測るが、対象は通常のソフトウェアである。
2. **RQ1 の周辺は 2026 年 9〜11 月に急速に埋まった。** 特に次の 3 件は、問いの立て方と測定装置の両方で本研究に近い。
   - **LeanLean**(ETH Zurich SRI Lab、2026-10 公開の preprint)。実在のベンチマークである。64 個の実リポジトリについて「保護された主定理を保ったまま、リポジトリ全体の Lean トークン数をどれだけ減らせるか」を測る。追加した補題のコストは総トークン数に含まれるので、**導入コスト込みの純圧縮**になっている。
   - **Lean Census**(arXiv:2611.28430、2026-11-21)。AI 生成 4 ライブラリと人間作成 2 ライブラリを Mathlib と比べる分布分析。再利用度、1 回しか使われない宣言の割合、圧縮後ビット数などを測る。
   - **Aryal**(arXiv:2610.25357、2026-10-18)。AI 生成証明と Mathlib の「論理的圧縮」の実現率を比べる(31% 対 73%)。ただし証明 1 本の内部での測定である。
3. **重大な重複の有無**:
   - 新しい実証的問い(RQ1・RQ2)そのものと全面的に重なる研究は確認できなかった。
   - ただし **LeanLean は、CLAUDE.md の旧主張候補 (2)「導入コスト込みの純圧縮量評価」と (4)「公開ベンチマーク」に実質的に重なる**。これは `related_work.md` の「(2)(4) に直接対応する先行研究は見つからなかった」という記述を更新すべき発見であり、主張範囲の再検討が必要と考える(§4.1)。
   - RQ1 のうち「AI 生成ライブラリは人間作成より冗長・再利用が少ない」という記述的な部分は、Lean Census と Aryal が既に報告している。残る差分は「複数定理を包含する一般定理 G の導入による圧縮余地」を直接測ることと、生成過程を統制することである。
4. Lean Census と Aryal はどちらも、**AI ライブラリがどう生成されたか(独立か逐次か)を記述も統制もしていない**。Aryal は「異なる事例にまたがる抽象化はこの指標では見えない」ことを未解決問題として挙げている(要約経由)。RQ2 と G 導入による測定は、この空白に対応する。

## 2. 観点別の文献

### 2.1 AI 生成形式数学ライブラリの構造的性質・冗長性の分析

**Lean Census: A Distributional Analysis of AI-Generated Lean Code**(Asher, Pellegrino / arXiv:2611.28430 / 2026-11-21)[本文確認(要約経由)] [実装確認]

- 対象: 人間作成の CSLib(4,776 宣言)、PhysLib(13,915 宣言)。AI 生成の FormalFrontier(44 ライブラリの集合、38,365 宣言)、Tau Ceti(366,101 宣言)、CSLib Frontier(109,786 宣言)、Atlas(84,645 宣言)。参照は Mathlib(254,173 宣言)とその分野別の内訳。
- 本文の指標: 定理あたりの inline claim 数(`have`/`suffices`)、tactic ステップ数、statement と証明のトークン長、明示引数 3 個以上の定理の割合、宣言の被使用回数、依存の高さ、instance の割合、private 宣言の割合。
- 主な数値: inline claim は AI 0.81〜3.22 対 人間 0.21〜0.64。証明長の中央値は AI 22〜49 トークン対 人間 10〜17。private 宣言は AI 14〜37% 対 人間 1〜4%。Atlas では本文の 61% が「ちょうど 1 回だけ使われる宣言」にあり、Mathlib は 31%。
- Appendix A の候補指標(Table 3): 定理あたり圧縮後証明ビット数(人間 305・561、AI 654〜1176)、「repeated proof text」(人間 CSLib 8%・PhysLib 6%、AI 0〜2%)、「theorems stated twice」(各 0〜2%)、reuse score、single-use theorems(Mathlib 29%、Atlas 53%)、unwrapped length。ただし **これらの定義は本文に書かれていない**と要約ツールは報告した。repeated proof text はむしろ人間側が高く、「AI の方が冗長」とは単純に言えない。
- 本研究との関係:
  - 生成過程の比較は無い。AI ライブラリの作り方(独立か、ライブラリ参照ありか)は記述されていない。著者は「分野を統制していない」「著者性の効果を推定するものではない」と明記している。
  - 一般化可能性は測っていない。inline claim を独立した補題にできるかを測る統計は「今後」とされている。
  - 関連研究として Aksenov ら、Blanchette ら、Aryal、Berlot-Attwell ら、REFACTOR、Proof-Refactor、DreamCoder を引用。LeanLean、Lean Pool、DreamProver には言及なし。
- 実装: `project-numina/lean-census`(Python + Lean の抽出器)。対象ライブラリとコミットは `corpora.toml` に固定。GitHub API 上ライセンスは未設定。

**Studying proof data with proof theory: the case of AI-generated mathematics**(Aryal / arXiv:2610.25357 / 2026-10-18)[本文確認(要約経由、前半約 6 割のみ)]

- 対象: OpenAI の `openai/math` から無作為に選んだ 96 プロジェクト(約 36,000 定理)、ほかに小規模な AI コーパス 3 種。人間側は Mathlib(約 143,000 証明)と人間の研究プロジェクト 11 件。
- 指標: 各証明の cut-free 形(中間主張をすべて展開した形)を基準に、「繰り返し現れる部分証明に名前を付ければ得られる圧縮」のうち実際に実現されている割合。OpenAI 31% 対 Mathlib 73%。自動化 tactic を呼ばない証明に限ると 55% 対 86%。
- 重要な限定: **証明 1 本の内部**での、**完全一致する**部分証明の繰り返しだけを数える。証明をまたぐ重複補題や、複数定理を包含する一般補題の余地は測らない。著者は異なる事例にまたがる抽象化が見えないことを未解決問題としている。
- 生成過程の比較は無い。統制しているのはコンパイル方式だけである。
- 本研究との関係: 「AI の証明は人間より圧縮の実現率が低い」という記述的結果は先行する。本研究の G 導入は、この論文が「見えない」とした cross-theorem の抽象化を測るものと位置付けられる。

**It Compiles. Now What? Assessing Research-Level Autoformalization Beyond Correctness**(Ilin, Wang, Cabral, Gessler, Mahns / NeurIPS 2026 workshop poster)[アブストラクト確認]

- LeanEval ベンチマークに対する自律生成解 208 件(約 420 万行、21 万宣言)を、人間の形式化プロジェクトと比べる構造監査。観点は証明スタイル、依存グラフ、import、文書化、**コード再利用**、計算効率。
- 再利用・重複の具体的な指標と数値は未確認(OpenReview の本文を取得できなかった。arXiv 版は検索で見つからなかった)。

**Structural Coverage: Do AI Provers Use Mathlib the Way Mathematicians Do?**(Balaji / NeurIPS 2026 MATH-AI workshop)[アブストラクト確認]

- 機械生成の Lean 証明 29,750 件と Mathlib の宣言 70,086 件で、使われる premise の分布を比べる。機械側は 1,127 premise しか使わず、`sq_nonneg` 1 つが premise 出現の 27.0% を占める。
- 本研究との関係: AI 生成証明群は使う道具が極端に偏る。これは「同じ補題に帰着する定理が多い」ことを示唆し、一般化余地の間接的な証拠になりうる。圧縮や一般定理は扱っていない。

**Lean Pool: An AI-Maintained Archive of Formalized Mathematics**(Ilin / arXiv:2609.25199 / 2026-09-21)[本文確認(要約経由、前半約 45% のみ)]

- 211 プロジェクト(人間 70、AI 102、混合 39)、約 320 万行を集めたリポジトリ。AI エージェントが保守と最適化を行う。
- 「library-wide compression」の PR で 45,217 行削除、などの行数削減を報告。重複率、圧縮率、定理の一般化・統合の件数は報告されていない(読んだ範囲では)。由来別の品質比較もしていない。
- リポジトリ `github.com/Vilin97/lean-pool` は論文に記載があるが、今回は開いていない。

### 2.2 AI 生成コードと人間作成コードの冗長性比較(ソフトウェア工学)

- **More Code, Less Reuse**(Huang ら / arXiv:2601.21276 / 2026-01-29)[アブストラクト確認]。エージェント作成の pull request は既存コードの再利用機会を見逃し、人間より冗長性が高いと報告。埋め込みに基づく冗長性スコアを使う点は検索結果の要約のみで確認。
- **Do Coding Agents Reuse Existing Code or Reinvent the Wheel? / RepoReuse**(Ma ら / arXiv:2609.35357 / 2026-09-28)[アブストラクト確認]。要求が順に届く多ターン設定で、再利用率とターンをまたぐ構造的冗長性を測る。5 ターン目までにタスク系列の 50.8% が重複ロジックを含む。テスト合格率はほぼ変わらない。**逐次生成で冗長性が蓄積する**という、RQ2 のソフトウェア版に当たる知見である。ただし独立生成との比較条件があるかは未確認。
- **GitClear のレポート**[検索結果の要約のみ]。2 億行超の変更を分析し、5 行以上の重複ブロックが 2024 年に増え、移動(リファクタリングの代理指標)が減ったとされる。コード分析製品の販売元による報告であり、査読論文ではない。Lean Census も GitClear を引用している。
- **Cotroneo ら**(arXiv:2508.21634)、**Needle in the Repo**(arXiv:2603.27745)、**A Taxonomy of Inefficiencies in LLM-Generated Python Code**(arXiv:2503.06327)[いずれも検索結果の要約のみ]。LLM 生成コードは反復的である、テスト合格は保守性の代理にならない、といった主張とされる。

### 2.3 独立生成と逐次生成による知識構造の違い

- **ContinualSkillBench**(Guan ら / arXiv:2608.03874 / 2026-08-04、v3 は 2026-10-15)[アブストラクト確認]。5 領域 × 100 タスク。逐次実行は概ね成績を上げるが、「文脈とフィードバックを保持するだけ」と「明示的なスキルライブラリを保守する」の平均成績がほぼ同じ。弱いモデルはスキルを多く蓄積するが再利用が少ない。独立実行ベースラインの詳細はアブストラクトからは分からない。
- **Berlot-Attwell ら**(arXiv:2410.20274、arXiv:2504.03048)。`related_work.md` §3.4 に既出。今回の検索結果の要約では、LEGO-Prover から定理間共有を除いた ablation が基準とほぼ同じ成績だったとされる [検索結果の要約のみ。本文の該当箇所は未読]。
- **SkillX、TDAG、SkillGraph、Ratchet、SELM、SkillBrew**(arXiv:2604.04804、2402.10178、2605.12039、2605.22148、2610.24630 ほか)[検索結果の要約のみ]。スキルライブラリの冗長性を抑える手法の提案とされる。成果物の構造を生成過程別に比べる実証研究ではない。どの arXiv ID がどの名称に対応するかは個別に確認していない。
- 形式数学については、「同じ問題集合・同じモデルで、独立生成と逐次生成のライブラリを作り、圧縮可能性を比べる」研究は見つからなかった(クエリ 12、18)。

### 2.4 LLM 生成物の再利用可能性・抽象化可能性の測定

- **Librarian / Refactoring Codebases through Library Design**(Kovacic, Chiu, Lee, Zhao, Ellis / arXiv:2506.11058 / 2025-05-26)[アブストラクト確認]。`related_work.md` では検索のみだったものを abs で確認した。複数ファイルを共有ライブラリへリファクタリングするベンチマーク MiniCode と手法 Librarian。「Minimum Description Length が好ましいリファクタリングと最もよく相関する」と述べる。MDL の計算方法は未確認。本研究が MDL を測定装置に使う根拠として引用できる。
- **ReGAL**(arXiv:2401.16467)[検索結果の要約のみ]。LLM 生成プログラムをリファクタリングして再利用可能な抽象を発見する。
- **Automatic Goal Clone Detection in Rocq / clone-finder**(Ghanbari / arXiv:2504.19129 / ECOOP 2025)[アブストラクト確認]。Rocq の 40 プロジェクトで、α 同値な証明ゴールの重複を 1 プロジェクト平均 27.73 件検出。分類に「generalization」(一方が他方の一般化)がある。人間の証明が対象。

### 2.5 形式数学ライブラリの探索的データ分析・重複検出

- **The Network Structure of Mathlib**(Li, Peng, Severini, Shafto / arXiv:2604.24797 / 2026-04-26)[アブストラクト確認]。約 308,000 宣言、840 万辺の多層依存グラフ。名前空間の分類と論理的依存のずれ、import した範囲のうち実際に使うのは中央値 1.6% など。
- **Hashing Theorems Modulo Rewrites and Binder Permutation ...**(Leßmann, Henniger, Poesia, Amin / arXiv:2611.29603 / 2026-11-22)[本文確認(要約経由)]。Lean core・Batteries・Mathlib の 286,264 statement を、引数の並べ替えと curry 化を除いて同値判定する。2 個以上のメンバーを持つ同値類が 7,525(計 15,834 statement)。冗長な証明 1,747 件、うち意図的な API の対と自動判定されなかったものが 873 件(手作業の確認はしていないと記載)。Mathlib の既存 linter は独立な対の 58.6% を見逃す。AI 生成ライブラリには適用していない。Lean v4.35.0-rc2。成果物は Zenodo の Docker イメージ。
  - 本研究との関係: 人間が整理した Mathlib でも「同値な statement の重複」は 5% 程度ある。本研究の対照群(人間作成)でも圧縮余地がゼロとは限らないことを示す。また、同値判定は「連言包装でない真の一般化」と「単なる重複除去」を分ける前処理に使える可能性がある。
- **Mining the Archive of Formal Proofs**(Blanchette, Haslbeck, Matichuk, Nipkow / CICM 2015)[検索結果の要約のみ]。Isabelle AFP の規模・依存・証明スタイルの分析。重複の分析を含むかは未確認。
- **How Far Apart Are Two Proofs?**(Nikolaou / arXiv:2611.31811 / 2026-11-24)[アブストラクト確認]。19 種の証明非類似度指標。用途に AI 証明の重複検出を挙げる。Mathlib での検証は 3 定理 19 証明と小規模。
- **TheoremGraph**(arXiv:2606.25363)[検索結果の要約のみ]。25 個の Lean ライブラリの依存グラフとされる。

### 2.6 MDL・圧縮を数学や知識構造の分析に使う研究

- **Compression is all you need: Modeling Mathematics**(Aksenov, Bodnia, Freedman, Mulligan / arXiv:2603.20396 / 2026-03-20)[アブストラクト確認]。人間の数学は、定義・補題・定理の入れ子による圧縮可能性で特徴付けられると主張する。Mathlib で、展開後の長さ(unwrapped length)は深さとともに指数的に伸びるが、展開前の長さ(wrapped length)はほぼ一定と報告。AI 生成ライブラリとの比較は無い(アブストラクトの範囲では)。LeanLean と Lean Census がともに動機として引用している。本研究の理論的背景として必須の引用である。
- **What makes a theorem interesting?**(Gangloff / arXiv:2611.02905)[アブストラクト確認]。statement・証明・依存の構造的特徴で「数学者が選ぶ定理」を予測する。アブストラクトに圧縮・記述長への言及は無い。
- Bengio & Malkin(arXiv:2403.04571)、Herrmann & Schmidhuber(2026)[検索結果の要約のみ]。圧縮や記述長で数学的価値を定式化する議論とされる。
- Mathlib や AI 生成コーパスの Kolmogorov 複雑性を直接推定する研究は見つからなかった(クエリ 19)。

## 3. DreamProver・VeriBase・LeanLean: 論文記述と公開実装

### 3.1 DreamProver

- 論文記述: `related_work.md` §3.1 のとおり(全文確認済み)。変更なし。
- 公開実装 [実装確認]: GitHub のリポジトリ名検索で 2 件見つかった。**論文や arXiv ページから公式リンクとして辿ったものではない**ので、公式性は「著者名との一致」からの推定にとどまる。
  - `sunjia72/DreamProver`: README が「COLM 2026 論文のコード」と名乗り、OpenReview の PDF にリンクする。著者 7 名の BibTeX あり。作成 2026-10-08、最終 push 2026-10-17。Python パッケージ `src/dreamprover/`(`learning/sleep.py`、`filtering.py`、`update.py`、`lean/structural.py` など)。README の手順は Lean **v4.15.0** + Mathlib、検証は Kimina サーバ。ライセンスファイル無し(API 上も未設定)。README のモデル名は論文の backbone と異なる。
  - `youyuan-zhang/DreamProver`: 第一著者と同名のアカウント。最終 push 2025-12-11。README 無し、ライセンス無し。`lean_utils/evolve.py`、`dream/build_library.py`、実行結果らしきディレクトリを含む。`lean-toolchain` は v4.15.0。研究途中のスナップショットと思われるが、推測である。
- 未確認: 「COLM 2026 採択」は README の記載だけで、会議側のページでは確認していない。実装が論文の記述(元定理の置換・再検証をしない等)と一致するかは、コードを読んでいないので未確認。ライセンスが無いため、再利用の可否は著者への確認が要る。

### 3.2 VeriBase

- 論文記述: `related_work.md` §3.2 のとおり(全文確認済み)。変更なし。
- 公開実装 [実装確認]: `zzhisthebest/Veribase`。README が arXiv:2611.01743 にリンクし、著者 6 名を列挙する。作成 2026-11-01、最終 push 2026-11-03。
  - 内容: 生成済みの general ライブラリ(`libraries/general/`)、ベンチマーク別ライブラリ 4 種、構築・評価スクリプト(`prove.py`、`proof-generalize.py`、`harvest.py`、`test.py`)、エージェント指示(`source/.claude/agents/`)。
  - Lean バージョン: general・Verina・FVAPPS・VeriContest は **Lean 4.18.0**(`source/lean-toolchain` でも確認)。VeriSoftBench は 4.24.0。
  - ライセンス: 独自部分は MIT。構築・評価ソースは Apache-2.0、VeriSoftBench の一部は LGPL-2.1 と README に記載。
  - README は harvesting の類似度閾値 0.80、最小頻度 3 を記載しており、論文 §4 と一致する。
- 未確認: リポジトリが論文 §9 に書かれた URL と同一かは照合していない。Merge の実際の挙動と prompt の中身は読んでいない。

### 3.3 LeanLean

**正体**: 「LeanLean: Benchmarking Repository-Scale Lean Proof Compression」。著者は Rögnvaldsson, Mündler-Sasahara, Dekoninck, Vechev(ETH Zurich)。`lean4lean` とは別物である。

- 見つけた経路: クエリ 1 では arXiv に該当が無く、SNS 投稿の転載ページだけが出た。クエリ 2(extended)で、研究室の出版ページ、公式サイト、GitHub、alphaXiv のページが見つかった。
- **arXiv ID は確認できなかった。** 研究室ページと README は arXiv へのリンクを持たず、alphaXiv のページの識別子は標準の arXiv ID 形式ではない。alphaXiv 上の投稿日は 2026-10-04。PDF はリポジトリ内 `leanlean.pdf` と研究室サイトにあり、「Preprint」と表示されている。

**論文の記述** [本文確認(直読): アブストラクト、§1、§2 の一部、§3.1〜3.2、§3 の評価手順、§4.1〜4.2 の一部、§5、§6、Appendix E の一部。Appendix A〜D・F の大半は未読]

- 課題: Palomar Registry から手作業で選んだ 64 個の実リポジトリ(最大約 17.4 万行)。各リポジトリで、`Challenge.lean` に書かれた主定理(protected results)を保ったまま、12 時間以内にコード量を減らす。
- 前処理: 主定理の依存閉包の外にある宣言(dead code)をあらかじめ除く。依存グラフは `.olean`、`.ilean`、文字列検索の 3 つから作る。
- 検証: `leanprover/comparator`(Lean Comparator)で、主定理が許可された公理のもとで厳密に証明されていることを確認する。失敗した提出は 0 点。
- 指標: リポジトリ内 `.lean` ファイルの Lean トークン数(コメント・import・空白を除く)の相対削減 `1 − T_after / T_before`。**追加した宣言もトークン数に入るので純削減である**。Appendix E には「各適用が 2 トークン、共有 helper が 95 トークン」「追加した辞書のコスト 11,807 トークンを引いた純削減 30,651 トークン」といった会計の例がある。
- 結果: 最良モデルの平均圧縮スコア 48.3%。最大 16 リポジトリでは約 21%。圧縮の内訳は 6 分類(dead code、deleted declarations、added declarations、proof rewrite、automation rewrite、syntax optimization)で、最大の寄与は「依存されていた宣言を、証明の組み替えによって不要にして削除する」こと。
- 一般化に関する記述: 既定のプロンプトは「再利用可能な共通 helper の抽出」を指示している。事例として、helper 補題 4 本を追加して使い回す例、2 つの証明に共通する計算を transport lemma について抽象化した共有 helper にまとめる例がある。ただし「複数定理を包含する一般定理の導入」を独立の分類としては集計していない(added declarations に含まれる)。
- 限界の記述: トークン数は保守性の近似にすぎない。構文的な短縮(マクロや記法の大量定義、整数表の文字列符号化)でも点が上がり、頑健に禁止する方法は無いと述べる。Comparator を通ったが主定理を空虚にした提出が 1 件あり、手動で 0 点にしている。
- **書かれていないこと**: 64 リポジトリが AI 生成か人間作成かの区別、由来別の圧縮率、生成過程との関係。本文を `AI-generated / human-written / provenance / autoformaliz` で検索したが、データの由来を述べる箇所は無かった。Palomar Registry のトップページにも由来の記録についての記述は無かった [要約経由]。

**公開実装** [実装確認]

- `eth-sri/lean-lean`: MIT ライセンス。作成 2026-09-28、最終 push 2026-11-27。Python 3.11+、uv、Docker、tmux が必要。前処理(`lean-strip` v1.0.0)、評価ハーネス(Codex、Claude Code など 5 種)、後処理(Comparator による検証、トークン数、heartbeat、圧縮分類)を含む。
- データ: Hugging Face `eth-sri/lean-lean`(最終更新 2026-10-04、ライセンス表示は `other`)。ベンチマーク版の名前は `leanlean_20260914`。
- Lean バージョン: 単一のバージョンには固定されていない。論文は「repository-specific Lean toolchain」でコンパイルすると述べる。各リポジトリの具体的なバージョンは確認していない。
- 派生: MathArena の「LeanLean October」(2026-11-06 の記事)[要約経由]。2026 年 10 月に初コミットのある 32 リポジトリ、100 万トークン超の区分を追加、1 回 12 時間・100 ドル上限。ここでも由来(AI か人間か)の区別は無い。スコアは記事内の表と図で一部食い違うと要約ツールが報告しており、数値は引用しない。
- 注意: SNS 転載ページにあったスコア(64.3% など)は論文の数値(48.3%)と一致せず、どの版・どのモデルの値か確認できなかった。

## 4. 本研究の問いとの重複リスク評価

評価は「その研究が既に同じ問いに答えている、と査読者に指摘されるリスク」を表す。

| 研究 | RQ1(AI 生成ライブラリの cross-theorem 一般化可能性) | RQ2(独立 vs 逐次) | 根拠 |
|---|---|---|---|
| LeanLean | **中** | 小 | 実リポジトリの導入コスト込み純圧縮率を測っている。ただし由来を区別せず、圧縮手段は何でもよく(証明の単純化、削除、構文短縮)、一般定理 G による分だけを切り出していない。生成過程の比較は無い |
| Lean Census | **中** | 小 | AI 対人間で再利用度・single-use 率・圧縮ビット数を比較済み。一般化可能性は測っておらず、因果的な主張を明示的に避けている。生成過程は未記述 |
| Aryal 2610.25357 | **中** | 小 | AI 対 Mathlib で圧縮の実現率を比較済み。証明内部・完全一致のみで、cross-theorem の抽象化は未解決問題と明記 |
| It Compiles. Now What? | 小〜中(本文未読のため暫定) | 小 | AI 生成解と人間プロジェクトのコード再利用を比較する。指標の詳細は未確認 |
| Hashing Theorems 2611.29603 | 小 | 小 | Mathlib 内の同値 statement の重複検出。AI 生成物は対象外。一般化ではなく同値 |
| RepoReuse / More Code, Less Reuse | 小 | **中**(類推として) | 逐次生成で重複が蓄積すること、エージェントが再利用を見逃すことを通常のコードで示す。形式証明ではなく、圧縮可能性も測らない |
| ContinualSkillBench | 小 | **小〜中** | 逐次と独立を比べ、スキル蓄積と再利用を報告。対象は一般タスクで、成果物の圧縮可能性は測らない |
| Berlot-Attwell ら | 小 | **小〜中** | 定理間共有の有無を ablation したが、指標は正答率と再利用回数 |
| Aksenov ら | 小 | 小 | 圧縮で人間の数学を特徴付ける理論と Mathlib での検証。AI 生成との比較は無い(abs の範囲) |
| DreamProver / VeriBase | 小(RQ として)| 小 | 手法研究。成果物の一般化可能性を生成過程別に測る研究ではない(`related_work.md` 参照) |

### 4.1 重大な重複に当たるかの判断

- **RQ1・RQ2 に対して**: 重大な重複は確認できなかった。ただし RQ1 のリスクは「中」が 3 件並ぶ。「AI 生成の Lean ライブラリは人間作成より冗長で再利用が少ない」とだけ述べる結果では、Lean Census と Aryal の再確認にとどまる。差分として立つのは次の 3 点である。
  1. 一般定理 G を実際に導入し、元定理を G から再導出して検証した上での**純圧縮量**を測ること(Aryal が見えないとした部分、Lean Census が測っていない部分)。
  2. **生成過程を統制**すること(同じ問題集合・同じモデルで独立/逐次/一般化促進を作り分ける)。既存の比較はすべて、分野も作り方も異なる既成ライブラリの観察比較である。
  3. G による圧縮と、golfing・削除・構文短縮による圧縮を分けること(LeanLean はこれらを合算する)。
- **旧主張候補 (2)(4) に対して**: LeanLean は「Lean ライブラリ全体の、導入コスト込みの純トークン削減を、主定理の保存を検証した上で測る公開ベンチマーク」であり、(2) と (4) に実質的に重なる。CLAUDE.md の「重大な先行研究重複が判明したら作業を止めて報告」に該当しうるので、ユーザーの判断を仰ぐべき事項として報告する。研究目的を実証研究に変更した後は (2)(4) の比重が下がるため、致命的とは考えないが、主張文言の修正は必要である。
- **測定装置としての含意**: LeanLean の経験は本研究の設計に直接関わる。
  - トークン数を最小化させると、マクロや記法の大量定義のような構文的近道が出る。本研究の構文許可リスト(`macro` 等の拒否)はこの対策として妥当だが、明記して比較可能にすべきである。
  - 主定理だけを保護する LeanLean と、全定理の elaboration 後の型一致を要求する本研究では、「圧縮可能性」の定義が異なる。補助補題を削除できる前者の方が大きな値が出る。数値を並べるときは注意が要る。
  - LeanLean のデータセットとハーネス(MIT)は、既成ライブラリ側の測定に再利用できる可能性がある。ただし由来ラベルが無いので、AI/人間の区別は自前で付ける必要がある。

## 5. 未確認事項

1. **LeanLean**: arXiv ID の有無。Appendix A〜D・F の大半。64 リポジトリの由来(AI 生成か人間作成か)。各リポジトリの Lean バージョン。Comparator が statement の同一性をどう判定するかの詳細。Hugging Face データセットのライセンス条件(`other` の中身)。
2. **Lean Census**: 本文は要約ツール経由でしか読んでいない。Appendix A の各指標の定義は「本文に無い」と報告されたが、実装(`lean-census compress`)を読めば分かる可能性がある。コードは未読。要約ツールは本文 §5.2 と Table 3 の数値に不整合があると報告したが、原文で確かめていない。
3. **Aryal 2610.25357**: 本文の後半約 4 割は未読。ここに cross-proof の分析がある可能性を排除できていない。
4. **It Compiles. Now What?**: 本文未取得。コード再利用の指標と結果が RQ1 にどこまで踏み込むか不明。投稿前に必ず確認すべきである。
5. **Lean Pool**: 本文の後半約 55% は未読。「library-wide compression」PR の具体的な手段(重複除去や一般化を含むか)は不明。
6. **DreamProver の実装**: 2 つのリポジトリの公式性、COLM 2026 採択の事実、コードと論文記述の一致。
7. **VeriBase の実装**: 論文記載の URL との照合、スクリプトと prompt の中身。
8. **AI ライブラリの生成過程**: Tau Ceti は「人間がロードマップを書き、AI が PR を作り、AI が敵対的レビューをする」とされる [検索結果の要約のみ]。Atlas(`facebookresearch/atlas-lean`)、CSLib Frontier、FormalFrontier、`openai/math` の生成過程は調べていない。これらが独立生成か逐次生成かは、既成ライブラリを RQ2 の観察データに使えるかを左右する。
9. **検索結果の要約のみの文献**: GitClear、Cotroneo ら、Needle in the Repo、ReGAL、スキルライブラリ系 6 件、Mining the AFP、TheoremGraph、Bengio & Malkin、Herrmann & Schmidhuber、Li らの「Euclid 証明の AI スタイル」(Lean Census が引用。該当論文を特定できなかった)、ProofJudge(arXiv:2608.20432)、Proof Perplexity(arXiv:2610.22612)。
10. **網羅性**: §0.3 のとおり。特に RQ2 について「見つからなかった」は 21 クエリの範囲での結果であり、不存在の証明ではない。workshop 論文と 2026 年 11 月下旬以降の preprint は漏れている可能性が高い。

## 6. URL 一覧

LeanLean 関連

- 研究室の出版ページ: https://www.sri.inf.ethz.ch/publications/rognvaldsson2026leanlean
- PDF: https://files.sri.inf.ethz.ch/website/papers/rognvaldsson2026leanlean.pdf
- 公式サイト: https://leanleanbench.com/
- コード: https://github.com/eth-sri/lean-lean
- データ: https://huggingface.co/datasets/eth-sri/lean-lean
- alphaXiv のページ: https://www.alphaxiv.org/abs/2611.leanlean
- LeanLean October: https://matharena.ai/leanlean_october/
- Palomar Registry: https://palomar-registry.org/
- Lean Comparator: https://github.com/leanprover/comparator
- SNS 転載ページ(二次情報): https://digg.com/ai/95jtkfae

DreamProver・VeriBase の実装

- https://github.com/sunjia72/DreamProver
- https://github.com/youyuan-zhang/DreamProver
- https://github.com/zzhisthebest/Veribase

AI 生成形式数学の分析

- Lean Census: https://arxiv.org/abs/2611.28430 / https://github.com/project-numina/lean-census
- Aryal: https://arxiv.org/abs/2610.25357
- It Compiles. Now What?: https://neurips.cc/virtual/2026/171515 / https://openreview.net/forum?id=5xTutqw6LQ
- Structural Coverage: https://neurips.cc/virtual/2026/168505
- Lean Pool: https://arxiv.org/abs/2609.25199
- LeanPolish(単一証明の圧縮。abs のみ確認、本文書では扱わず): https://arxiv.org/abs/2609.38384

ライブラリ分析・重複検出・圧縮

- The Network Structure of Mathlib: https://arxiv.org/abs/2604.24797
- Hashing Theorems Modulo Rewrites and Binder Permutation: https://arxiv.org/abs/2611.29603
- How Far Apart Are Two Proofs?: https://arxiv.org/abs/2611.31811
- Compression is all you need: https://arxiv.org/abs/2603.20396
- What makes a theorem interesting?: https://arxiv.org/abs/2611.02905
- Automatic Goal Clone Detection in Rocq: https://arxiv.org/abs/2504.19129
- Mining the Archive of Formal Proofs: https://www21.in.tum.de/~nipkow/pubs/cicm15.html
- Ablation and the Meno(abs のみ確認。証明集団の埋め込み分析で、本問いとの関係は薄い): https://arxiv.org/abs/2604.22519

ソフトウェア工学・スキルライブラリ

- More Code, Less Reuse: https://arxiv.org/abs/2601.21276
- RepoReuse: https://arxiv.org/abs/2609.35357
- Librarian: https://arxiv.org/abs/2506.11058
- ContinualSkillBench: https://arxiv.org/abs/2608.03874
- ReGAL: https://arxiv.org/abs/2401.16467
- Library Learning Doesn't: https://arxiv.org/abs/2410.20274
- LLM Library Learning Fails: https://arxiv.org/abs/2504.03048
- GitClear(2026 年版): https://gitclear.com/the_ai_code_quality_maintainability_gap
