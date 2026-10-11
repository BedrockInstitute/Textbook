# Glossary evidence: pending terms (2026-10-08)

Read-only research. No repository file was edited.

## Method

- Counts: `scratchpad/terms/count.py` reads every chapter listed in
  `site/reading-catalog.json`, keeps only lines inside `<!--en-->`, `<!--zh-->`,
  `<!--ja-->` groups outside code fences, and strips inline code spans. It reports
  regex hits per chapter in catalog order. English is case-insensitive. A count
  is a count of matches, not of distinct concepts; collisions are noted below.
- Literature: zh/ja Wikipedia (REST/`action=query` API: interlanguage links,
  extracts and full-text `"phrase"` search), university lecture notes (PDFs
  downloaded to `scratchpad/terms/dl/` and read with `pdftotext`), and the
  Chinese and Japanese translations of *Theorem Proving in Lean 4* (TPIL).
- The web search tool returns English-biased summaries. It found few CJK pages,
  so most CJK evidence came from direct fetches. A negative search does not prove
  absence.
- Catalog chapter numbers: Base.Prelude 1, Base.DoubleNegationSheaf 3,
  Base.SheafAccessibility 5, FOL.Hyperdoctrine 7, FOL.Semantics 9, FOL.ZFModel 12,
  FOL.Coding 20, V.Hierarchy 21, V.Presentation 22, V.Constructions 23, V.Coding 25,
  L.Ordinal 28, L.Coding.* 42-72, L.Hierarchy 73.

Shared sources used below:

- [TPIL-zh] Chinese TPIL, `Lean-zh/tp-lean-zh`, files
  `book/TPiLZh/InductionAndRecursion.lean`, `InductiveTypes.lean` and
  `QuantifiersEquality.lean` (fetched with `gh api`).
- [TPIL-ja] Japanese TPIL:
  https://aconite-ac.github.io/theorem_proving_in_lean4_ja/induction_and_recursion.html ,
  `.../inductive_types.html` and `.../quantifiers_and_equality.html`.
- [Fudan-WW] Wang Wei, Fudan logic summer school notes:
  https://logic.fudan.edu.cn/doc/Event/2024/summer/FMOA0727.pdf
- [Fudan-YRZ] Yang Ruizhi，多宇宙观：https://logic.fudan.edu.cn/doc/_yrz/multi.pdf

---

## 1. foundation (axiom of)

- **Decision:** reader term. Replace the current `regularity` entry; the owner
  has chosen "foundation".
- **en** foundation (`forms_en`: axiom of foundation). **zh** 基础公理. **ja** 基礎の公理.
- **Attested.**
  - zh: https://zh.wikipedia.org/wiki/正则性公理 says「正则公理 (也叫做基础公理) 是 Zermelo-Fraenkel 集合论的公理之一」.
    zh 序数 page：「正规公理 (基础公理)」.
  - ja: https://ja.wikipedia.org/wiki/正則性公理 says「正則性公理 (…axiom of regularity) または基礎の公理 (…axiom of foundation)」.
    Other ja Wikipedia articles (元 (数学)，集合の圏，公理的集合論) also use 基礎の公理.
  - The en/zh/ja interlanguage titles are Axiom of regularity / 正则性公理 / 正則性公理.
    The foundation names are attested alternatives, not the headword.
- **Current book usage** (axiom sense only, all in FOL.ZFModel, V.Model,
  L.Axioms.Basic, L.Model):
  - en: "regularity" 10 (FOL.ZFModel 6, L.Axioms.Basic 4); "foundation" as the
    axiom about 6 (FOL.ZFModel 3, V.Model 2, L.Model 1).
  - zh：正则公理 10，基础公理 1 (V.Model), plus the bare table cell 基础 (V.Model).
  - ja：正則性公理 4, bare 正則性 6，基礎の公理 1 (V.Model), plus the bare table cell 基礎.
  - About 21 prose spans per language need conversion. Other uses of "foundation"
    (Origin, Base.Impredicativity "predicative foundation") mean a mathematical
    foundation and must stay.
- **`introduced_in`:** FOL.ZFModel (field `foundation`, section "Why regularity
  lives at the meta level").
- **`avoid`:** `zh:正则公理`, `ja:正則性公理`. Do not avoid bare `ja:正則性`, which
  will occur for regular cardinals. `en:regularity` is safe today: all 10 hits
  are the axiom. Recheck before adding it, because "regularity of a cardinal"
  can appear later.
- **Pitfalls:**
  - Use `matching = "explicit"`, or auto-match only the full compounds. zh 基础
    occurs 44 more times in other senses (数学基础，共同基础). ja 基礎 occurs 336
    times, mostly in 基礎型 (underlying type) and 基礎モデル (ground model).
  - The V.Model axiom-ledger tables use the bare short forms 基础 / 基礎. They
    need either the full name or an ignore marker.
  - The note on the existing entry says the book does not use "foundation". That
    note becomes false and must be rewritten.

## 2. well-founded; infinite descent

- **Decision:** reader terms. Entries exist (`well-founded` 良基/整礎，`infinite descent` 无穷下降/無限降下) but have no id or `introduced_in`.
- **Attested.**
  - Interlanguage: Well-founded relation / 良基关系 / 整礎関係. Proof by infinite
    descent / 无穷递降法 / 無限降下法.
  - zh 良基关系 page：「不包含可数的无穷降链」. ja 整礎関係 page：「無限降下列をもたない」.
  - [Fudan-YRZ] uses 良基 and 非良基. [TPIL-zh] uses 良基关系，良基递归.
    [TPIL-ja] uses 整礎.
- **Current book usage:** fully parallel.
  - en well-founded 41 / zh 良基 43 / ja 整礎 43.
  - well-foundedness 24 / 良基性 24 / 整礎性 25.
  - infinite descent 9 / 无穷下降 9 (无限下降 0) / 無限降下 8.
- **`introduced_in`:** Base.SheafAccessibility for both.
- **`avoid`:** none found.
- **Pitfalls:**
  - zh 下降 also occurs in L.Coding.Descent (18), about code descent.
  - ja 整列 (well-order, 25) is a different concept. Do not merge it with 整礎.
  - The literature compounds are 无穷降链 / 無限降下列. The book's 无穷下降 is
    acceptable and consistent.

## 3. accessibility / accessible

- **Decision:** reader term. Chapter Base.SheafAccessibility; code `Acc♯`.
- **en** accessibility (`forms_en`: accessible, Accessibility). **zh** 可及性
  (`forms_zh`：可及). **ja** 到達可能性 (`forms_ja`：到達可能).
- **Attested and partly composed.**
  - The same English word in modal logic:
    - zh Wikipedia 克里普克语义：「R 叫做可及关系」.
    - ja Wikipedia has an article titled 到達可能性関係 (英：accessibility relation).
      様相論理 uses 到達関係.
    - Interlanguage: Accessibility relation / 可及关系 / 到達可能性関係.
  - The well-founded accessibility predicate itself:
    - [TPIL-zh] line 988 renders it「`x` 是从下方可访问的，即它的所有前驱都是可访问的」(可访问).
    - [TPIL-ja] renders it アクセス可能.
    - No zh or ja source using 可及 / 到達可能 for `Acc` was verified. A search
      snippet attributes「x : T 可及」to a Zhihu Coq set-theory series
      (https://zhuanlan.zhihu.com/p/551647120), but the fetch returned 403, so it
      is unverified and may be the project owner's own writing.
  - Queries：「可及性谓词」，「可达性谓词」，「到達可能性述語」，「Coq Acc 可及良基」，「Acc 到達可能整礎」.
  - Status：可及 / 到達可能 are attested renderings of "accessibility"
    (relation sense). Their application to `Acc` is composed.
- **Current book usage:** en accessib- 72 / zh 可及 78 / ja 到達可能 76. The
  alternatives 可达，可访问，可及 (ja)，アクセス all occur 0 times. The catalog
  title is 层化可及性 / 層化された到達可能性.
- **`introduced_in`:** Base.SheafAccessibility.
- **`avoid`:** none in the book. Candidates to keep out are `zh:可访问` and
  `ja:アクセス可能` (the TPIL renderings).
- **Pitfalls:**
  - Inaccessible cardinal is 不可達基數 / 到達不能基数. The ja stem matches; the
    zh stem differs (可达 vs 可及).
  - ja 到達可能性 is also graph reachability.
  - zh 可及 occurs in ordinary prose (触手可及)，so automatic matching should be
    checked.

## 4. bisimulation

- **Decision:** reader term. V.Hierarchy, V.Presentation.
- **en** bisimulation (`forms_en`: bisimulations, bisimilar, bisimilarity).
  **zh** 互模拟. **ja** 双模倣.
- **Attested.**
  - zh Wikipedia Π演算，进程演算 and Up to：「互模拟 (英语：Bisimulation)」.
  - Paper：多项式程序模型的互模拟等价，https://jdxb.bjtu.edu.cn/CN/Y2011/V35/I5/73 .
  - ja Wikipedia title 双模倣性 (Bisimulation), via interlanguage and
    https://www.weblio.jp/content/Bisimulation .
- **Current book usage:** en bisimula- 24, bisimilar 15 / zh 互模拟 40 / ja 双模倣 40.
  The alternatives 双模拟，互模仿，双模擬，バイシミュ all occur 0 times.
- **`introduced_in`:** V.Hierarchy.
- **`avoid`:** optional `zh:双模拟`, `ja:双模擬` (0 occurrences now).
- **Pitfalls:** ja 双模倣 is the relation and 双模倣性 the property or relation
  name. Both are fine.

## 5. gluing

- **Decision:** reader term. Sheaf `glue` constructor.
- **en** gluing (`forms_en`: glue, glues, glued). **zh** 粘合. **ja** 貼り合わせ
  (`forms_ja`：貼り合わせる，貼り合わされる，貼り合わせ可能).
- **Attested.**
  - zh Wikipedia 层 (数学)：「这样的截面称作截面 s_i 的粘合 (gluing)」，「都可唯一地粘合起来」.
  - ja Wikipedia 層 (数学)：「局所的なデータの貼り合わせ可能性によって定式化される」.
- **Current book usage:** en glu(e|ing) 179 / zh 粘合 179 / ja 貼り合 178. The
  only stray is zh 拼合 1 (Base.SheafAccessibility). 黏合，贴合，貼合，張り合 all
  occur 0 times.
- **`introduced_in`:** Base.DoubleNegationSheaf.
- **`avoid`:** `zh:黏合` optional. 拼合 is ordinary Chinese ("assemble"); review
  the one occurrence rather than banning it.
- **Pitfalls:** none. The existing `sheaf` recap already uses 粘合 / 貼り合わ.

## 6. eliminator

- **Decision:** reader term (HIT and inductive-type elimination).
- **en** eliminator (`forms_en`: eliminators). **zh** 消去子. **ja** 除去子.
- **Attested and composed.**
  - Elimination rule:
    - zh 消去法则 (https://simplopedia.org/tutorial-type-theory.html) and
      消去规则 ([TPIL-zh] InductiveTypes l.106).
    - ja 除去規則 (https://ja.wikipedia.org/wiki/自然演繹) and 除去則 ([TPIL-ja]).
      J-STAGE uses 帰納型消去規則
      (https://www.jstage.jst.go.jp/article/jpssj/53/2/53_95/_article/-char/ja/).
  - The eliminator itself:
    - zh: [TPIL-zh] l.778 uses 消去器，with 递归器 for recursor.
    - ja: [TPIL-ja] uses エリミネータ，with 再帰子 for recursor.
  - No zh or ja source for 消去子 / 除去子 was found. Queries：「消去子」eliminator，「除去子」eliminator; zh and ja Wikipedia full-text search gives 0 relevant hits.
  - Status: composed from the elimination-rule stem plus the book's 构造子 / 構成子
    pattern (`constructor` entry). zh 消去器 is the attested alternative.
- **Current book usage:**
  - en eliminator 17. zh 消去子 17 (consistent).
  - ja drift：除去子 11 (Base.Prelude, Base.DoubleNegationSheaf, V.Hierarchy,
    V.Presentation) and 消去子 6 (Base.Prelude 1, FOL.Manipulation.ConstantMapping 1,
    Relabelling 2, ConstantOccurrences 2).
  - ja 除去 overall 147 vs 消去 25, which favours 除去子. It also matches the
    `stable-proposition` note (二重否定除去).
- **`introduced_in`:** Base.Prelude.
- **`avoid`:** `ja:消去子`, `zh:除去子` (0 now), `ja:エリミネータ` (0).
- **Pitfalls:** zh 消去 / ja 除去 also translate the verb "eliminate"
  (消去到…). Match only the compound 子 form.

## 7. ordered pair; Kuratowski pair

- **Decision:** reader term (ordered pair). Kuratowski pair can be a form or
  note of the same entry.
- **en** ordered pair (`forms_en`: ordered pairs, Kuratowski pair, Kuratowski
  ordered pair). **zh** 有序对. **ja** 順序対.
- **Attested.**
  - Interlanguage: Ordered pair / 有序对 / 順序対.
  - zh 有序对 page：「在公理化集合论中，有序对 (a,b) 通常定义为库拉托夫斯基对」.
  - ja 順序対 page keeps the Latin name：「Kuratowski (1921) は…順序対 (a, b) の定義を提唱した」.
  - [Fudan-WW] and [Fudan-YRZ] use 有序对.
- **Current book usage:**
  - en "ordered pair" 50; Kuratowski 39 in each language, always written in Latin.
  - zh 有序对 356. zh uses it even where en says just "pair"; en `\bpairs?\b` has 992 hits.
  - ja 順序対 197. ja uses bare 対 more often.
  - zh bare 序对 82, mostly type-theoretic Σ pairs in Base and FOL chapters
    (Base.DoubleNegationSheaf, FOL.Hyperdoctrine, FOL.Coding).
  - Not found：库拉托夫斯基 0，クラトフスキ 0.
- **`introduced_in`:** V.Coding (Kuratowski pair `pr` defined).
  FOL.ZFStructure has one informal "ordered pair of carrier elements".
- **`avoid`:** none. Writing Kuratowski in Latin in all three languages is
  consistent; keep it.
- **Pitfalls:**
  - zh 序对 is used for host Σ pairs. The glossary already names those 依值对
    (`dependent-pair`).
  - An automatic 有序对 link should not fire on bare 序对. Decide whether Base
    and FOL prose should say 依值对 or 序对 for Σ pairs.
  - The `pair atom` entry (对原子) is separate.

## 8. singleton

- **Decision:** reader term.
- **en** singleton (`forms_en`: singletons). **zh** 单元素集 (`forms_zh`：单元素集合).
  **ja** 一元集合 or 単集合 (coordinator choice; see below).
- **Attested.**
  - zh Wikipedia 单元素集合 (interlanguage of Singleton)：「单元素集合是由唯一一个元素组成的集合」.
  - ja Wikipedia 単集合 (headword)：「単集合 (…singleton；単元集合、単項集合、一元集合) あるいは単位集合」.
    All four ja forms are attested；単集合 is the headword.
  - zh 单点集 is attested in topology (zh Wikipedia 乌雷松度量化定理，球面).
- **Current book usage:**
  - zh drift：单元素集 40 (V.Constructions, V.Coding, L.Axioms.Basic,
    L.Coding.CodeConstructibility, L.Coding.PinnedRecursion) vs 单点集 33
    (FOL.ZFModel 1, L.Axioms.Numerals 2, L.Coding.PairFormulas 22,
    L.Coding.Environment 1, Model 1, Expressions 2, EnvironmentTower 4).
  - ja drift：一元集合 40 (same chapters as zh 单元素集) vs 単集合 26
    (L.Coding.PairFormulas 22, Environment 1, Model 1, Expressions 2) vs
    単元集合 6 (L.Axioms.Numerals 2, L.Coding.EnvironmentTower 4).
- **`introduced_in`:** V.Constructions (section "The empty set, singletons and
  pairs"). FOL.ZFModel has one passing mention.
- **`avoid`:** `zh:单点集`. For ja, avoid whichever forms are not chosen:
  `ja:単元集合` and either `ja:単集合` or `ja:一元集合`. The majority form
  (一元集合，40) minimises edits; the headword (単集合) is better attested.
- **Pitfalls:**
  - ja 単項 means unary or monomial. The book also writes 単項の環境 for
    "one-entry environment" (see §20).
  - zh 单元素 also occurs in 单元素类型 (FOL.Manipulation.ConstantBounding, the
    unit type).

## 9. presentation

- **Decision:** reader term. The existing entry lacks `id`, `audience` and `introduced_in`.
- **en** presentation (`forms_en`: presentations, presented). **zh** 呈现. **ja** 提示.
- **Composed** (as the existing note already says). The closest attested
  mathematical use is group presentation: zh Wikipedia 群的展示 (「展示是定义群的一种方法」)，ja Wikipedia 群の表示. The book avoids zh 表示 / ja 表現 because those render
  `representation`. No source was found for presentation in the HIT sense.
  Queries: interlanguage of Presentation of a group; zh/ja Wikipedia search.
- **Current book usage:**
  - en presentation 116, presented 91. zh 呈现 221 (also used for the verb). ja 提示 195.
  - ja drift: FOL.Semantics renders "formula presentation" as 論理式による表示 (6×表示)，while zh there has 公式呈现.
  - en Base.Prelude 2 ("convenient presentation") is ordinary English.
- **`introduced_in`:** V.Hierarchy, where the presentation `sett X ix` of a set is
  introduced. FOL.Semantics has an earlier related sense (a formula presenting a
  predicate). Decide whether that is the same entry.
- **`avoid`:** `ja:表示` only if FOL.Semantics is brought into line. 表示 also means
  "display" in ja prose (Base.Prelude 10), so prefer a review over a global avoid.
- **Pitfalls:** zh 呈现 is also an ordinary verb ("shows"), so automatic matching
  would over-link. Prefer explicit matching, or auto with an audit.

## 10. realizer

- **Decision:** reader term within the ZF-model chapters (a set realizing a class).
- **en** realizer (`forms_en`: realizers, realize, realizes). **zh** 实现者. **ja** 実現者.
- **Composed.**
  - The attested terms 实现子 / 実現子 belong to realizability, a different sense:
    - ja Wikipedia 実現可能性 (論理学)：「実現子」(realizer）.
    - zh Wikipedia 广群：「集合的可计算实现子」. Interlanguage: Realizability / 可实现性 /
      実現可能性 (論理学).
  - No source uses realizer for the set that realizes a class. Queries：「实现子」，「実現子」，realizer「可实现性」，zh/ja Wikipedia full text.
  - Keeping 实现者 / 実現者 separates the book's notion from the realizability
    realizer. That separation is an argument for the current choice.
- **Current book usage:** en realizer 44 / zh 实现者 44 / ja 実現者 43 (FOL.ZFModel 15,
  L.Axioms.Basic 20/19, L.Axioms.Numerals 7, L.Axioms.Infinity 2). Consistent.
- **`introduced_in`:** FOL.ZFModel.
- **`avoid`:** `zh:实现子`, `ja:実現子` (0 now). They would import the realizability meaning.
- **Pitfalls:** the verb forms 实现 / 実現 (「realize」，「implement」) are frequent.
  Match only 实现者 / 実現者.

## 11. trichotomy

- **Decision:** reader term (ordinals, naturals).
- **en** trichotomy. **zh** 三歧性 (book) or 三分律 (Wikipedia). **ja** 三分律.
- **Attested.**
  - zh Wikipedia 三分律 (interlanguage of Trichotomy (mathematics); redirect
    三一律 (數學))：「在数学中，三分律…」.
  - ja Wikipedia 全順序 lists「三分律：a < b または b < a または a = b の何れか一つのみが成立」.
    超現実数 gives「三分律 (三択律)」.
  - zh 三歧性：Wikipedia full-text search gives 0 hits. A search snippet attributes
    三歧性 to a CSDN note on 拟线序 (https://blog.csdn.net/shulianghan/article/details/109063634)，but the fetch failed (HTTP 521). It may follow the Chinese discrete-mathematics
    textbook tradition. Unverified.
- **Current book usage:**
  - zh 三歧性 17 (V.Coding 2, L.Ordinal 2, L.WellOrder.Base 13). 三分律 0.
  - ja drift：三分律 4 (V.Coding 2, L.Ordinal 2) vs 三分性 13 (L.WellOrder.Base).
  - en trichotomy 18 (also L.GCH.BelowSuccessorCardinal 1 and L.GCH.OrderType 1,
    which have no zh/ja hit, so they were rendered differently).
- **`introduced_in`:** V.Coding (natural-number trichotomy `m ≟ n`). Ordinal
  trichotomy is in L.Ordinal.
- **`avoid`:** `ja:三分性` if 三分律 is chosen. For zh, either keep 三歧性 (17
  consistent, weak attestation) or switch to the attested 三分律 (17 edits).
- **Pitfalls:** none.

## 12. predecessor

- **Decision:** reader term. The book has two senses: relational ("y < x",
  accessibility, Mostowski collapse) and ordinal (σ = δ⁺).
- **en** predecessor (`forms_en`: predecessors). **zh** 前驱 (`forms_zh`：前驱元).
  **ja** 前者 (ordinal) / 先行元 (relational).
- **Attested.**
  - zh: Wikipedia 良序关系 gives「有两个元素缺乏前驱元：零和一」(ordinal sense).
    Λ演算 gives「前驱元(predecessesor）PRED」. [TPIL-zh] l.989 gives「它的所有前驱都是可访问的」(relational sense).
  - ja: Wikipedia 原始再帰関数 gives「後者関数の反対の動作をする前者関数 (Predecessor Function)」.
    後者関数 gives 後者. [TPIL-ja] uses「`x` の全ての前者がアクセス可能」(relational
    sense). No source was found for 先行元 (Wikipedia search gives only unrelated
    compounds), so it is composed.
- **Current book usage:**
  - en 42. zh 前驱 43 (consistent across both senses).
  - ja relational sense in Base.SheafAccessibility：先行元 8.
  - ja relational sense in L.Mostowski：前者たち.
  - ja ordinal sense in L.Ordinal.Stages and L.Choice.FirstIntersectionStage:
    前者 (heading 順序数の前者). EnvironmentTower also uses 前者.
  - ja 前者 total 63, which includes many「the former」(前者は…，後者は…).
- **`introduced_in`:** Base.SheafAccessibility.
- **`avoid`:** none safe to ban. 前者 (「the former」) cannot go on an avoid list.
- **Pitfalls:**
  - ja 前者 means "the former" (Base.Prelude 4, L.Constructible, Hierarchy and
    others). Use `matching = "explicit"` for ja, or `auto_languages = ["en","zh"]`.
  - Decide whether the relational sense keeps 先行元 (composed, unambiguous) or
    follows TPIL-ja 前者.
  - The `successor` entry is 后继 / 後者. zh 前驱 vs 后继 is not a perfect pair, but
    前驱/后继 is standard Chinese CS usage.

## 13. witness

- **Decision:** reader term (existential witness).
- **en** witness (`forms_en`: witnesses, witnessing). **zh** 见证. **ja** 証人.
- **Attested.**
  - zh: [TPIL-zh] QuantifiersEquality l.884 gives「它隐藏了断言主体的见证」.
    Fudan set-theory lecture (http://logic.fudan.edu.cn/doc/Course/2019/mathlogic/Lecture17.pdf)
    uses 见证 as a verb：「x 是 ⊂-最小的见证无穷公理成立的集合」.
  - ja: Keio notes (http://web.sfc.keio.ac.jp/~mukai/modular/completeness.pdf) give「個体定数 b1, b2, …を加えます．これらを証人 (witness) とよぶ」. [TPIL-ja] gives「主張本体の証人」.
- **Current book usage:**
  - en witness 523 / zh 见证 514 (证人 0).
  - ja 証人 357. ja 証拠 269 renders "evidence" (en evidence 78), not "witness":
    Base.SheafAccessibility has en evidence 42 / ja 証拠 43. A full ja witness
    audit is a review task; ja 証拠 also exceeds en "evidence" in FOL.LevyHierarchy
    (36 vs en evidence 2, witness 32).
- **`introduced_in`:** Base.Prelude (witness of a Σ / existential).
- **`avoid`:** none. 証拠 is the book's word for "evidence" and must stay.
- **Pitfalls:**
  - Distinguish witness (见证 / 証人) from evidence (证据 / 証拠).
  - FOL.LevyHierarchy and FOL.Absoluteness may render witness as 証拠 in ja.
    Spot-check before enforcing.

## 14. closure; closed under

- **Decision:** reader terms; split into two.
  - "closed under" (property): zh 封闭，ja 閉じている / 閉性.
  - "closure" (the smallest closed superset, e.g. subformula closure): zh 闭包，ja 閉包.
- **Attested.**
  - zh Wikipedia 闭包 (数学) gives「在这个运算下闭合…这个最小闭合集合被称为 S 的…闭包」；封闭性 redirects there.
  - [Fudan-WW] gives「可加前截是对加法封闭的前截」and 可定义闭包，Skolem 闭包.
    [Fudan-YRZ] gives「在…下封闭」，封闭性.
  - ja Wikipedia 閉性 (interlanguage of Closure (mathematics)) gives「…について閉じている…閉性 (closure property)」. 閉包作用素 and 推移閉包 name the closure object.
- **Current book usage:**
  - en closure 128, closed under 34.
  - zh 封闭 148，闭合 9，闭包 56 (L.Coding.CodeConstructibility 25,
    SubformulaClosure 19, CodeShape 10, CodeSet 2). zh correctly uses 闭包 for「subformula closure」(子公式闭包) and 封闭性 for closedness (对子码封闭).
  - ja 閉じ 87，閉性 43，閉包 97.
  - ja collision: ja uses 閉包 for both senses. L.Coding.Closure (title
    部分符号に閉じた定義域，body 閉包データ，閉包の要求) and L.Coding.SlotClosure (title
    充足関係スロットの閉包性) use 閉包 where zh has 封闭性. SubformulaClosure's title is
    部分式についての閉包 (en "Closure under subformulas", zh 对子公式封闭).
- **`introduced_in`:** "closed under" in Base.Prelude ("closure principles",
  `isPropΠ` closure). "closure" as an object in L.Coding.CodeConstructibility
  (section "The subformula closure").
- **`avoid`:** none for zh；闭合 (9) is attested and acceptable. For ja, a review
  should replace 閉包 by 閉性 or 閉じていること where the sense is closedness. Not
  machine-enforceable.
- **Pitfalls:** zh 封闭 never means the closure set; ja 閉包 should not mean the
  property.

## 15. single-valued

- **Decision:** reader term (relations and functional graphs).
- **en** single-valued (`forms_en`: single-valuedness). **zh** 单值. **ja** 一価.
- **Attested.**
  - Interlanguage: Multivalued function / 多值函数 / 多価関数.
  - zh 多值函数 gives「将原来定义的函数称为单值函数」.
  - ja 関数 (数学) gives「一価関数 (single-valued function)」.
  - ja 単値 occurs only outside mathematics (Wikipedia：単値記憶素子).
- **Current book usage:**
  - en 22 (L.Coding.Model 11, EnvironmentSet 6, SatisfactionTable 1,
    L.Recursion.Graph 2, SatisfactionClauseSemantics 1, L.Coding.Injection 1).
  - zh 单值 26 = 22 + Base.InternalClassical 4.
  - ja 一価 24 = 20 + Base.InternalClassical 4; ja 単値 2 (L.Recursion.Graph,
    lemma `sv`) is drift.
- **`introduced_in`:** L.Coding.Model.
- **`avoid`:** `ja:単値`.
- **Pitfalls:** this is the main collision found.
  - In Base.InternalClassical (lines 191-238, 608-610), zh 单值性 and ja 一価性 render
    univalence. ja 一価性公理 is attested for univalence (Wikipedia Lean
    (証明アシスタント))，so the ja reading is legitimate.
  - zh 单值性 on Wikipedia means monodromy (interlanguage Monodromy / 单值性).
    zh univalence is 泛等 (泛等基础，泛等公理，in zh Wikipedia 同伦类型论).
  - So zh 单值性 for univalence clashes with both monodromy and single-valued.
    The glossary has no univalence entry yet; consider one (zh 泛等性 / ja 一価性).
  - Make single-valued explicit-match in ja, or auto in zh only after univalence
    is fixed.

## 16. approximation

- **Decision:** local name (L.Coding.HierarchySequence and L.Hierarchy only: a
  function recording values below a stage). No entry; keep the renderings.
- **en** approximation. **zh** 逼近. **ja** 近似.
- **Attested** as words: Approximation theory / 逼近理论 / 近似法. zh Wikipedia 完全偏序
  uses「逼近序列…(逼近) 计算的极限」，the closest sense (approximants of a recursion).
- **Current book usage:** en 40 / zh 逼近 43 (近似 0) / ja 近似 42. Consistent.
- **`avoid`:** `zh:近似` optional.
- **Pitfalls:** none.

## 17. numeral (existing entry)

- **Decision:** reader term. The entry exists (数码 / 数項)；add `id` and `introduced_in`.
- **Current book usage:** en numeral 392 / zh 数码 393 / ja 数項 389.
- **`introduced_in`:** FOL.ZFModel (field `numeral`, von Neumann naturals).
- **Drift:** FOL.Coding uses "numeral" (9) for the injective map `encℕ : ℕ → S`
  (tags are numerals). There zh writes 数字 (11) and ja writes 数 (bare), not
  数码 / 数項. This is arguably a different object (an arbitrary injective code of
  ℕ, not von Neumann). Decide whether FOL.Coding should say 数码 / 数項 or keep a
  descriptive word.
- **Pitfalls:** zh 数字 also means "digit" (Base.Prelude 2). Do not avoid it globally.

## 18. arity (existing entry)

- **Decision:** reader term. The entry exists (元数 / アリティ)；add `id` and
  `introduced_in`.
- **Attested** (beyond the existing note): interlanguage Arity / 元数 / アリティ.
- **Current book usage:** en arity 337 / zh 元数 354 / ja アリティ 351. 項数 0.
- **`introduced_in`:** FOL.Hyperdoctrine has the first mention ("formulas of every
  arity"). The substantive definition is FOL.Semantics ("The arity `arity` counts
  available variable positions"). Suggest FOL.Semantics, or FOL.Hyperdoctrine
  if the first use counts.
- **`avoid`:** none.

## 19. L.Coding vocabulary: code, key, tag, payload, slot, frame, container, carrier

| en | zh (count) | ja (count) | Entry? | Notes |
| --- | --- | --- | --- | --- |
| (formula) code | 码 / 公式码 24; verb 编码 188 | 符号 683 / 論理式の符号 46; verb 符号化 | Reader term; covered conceptually by `Gödel numbering` (哥德尔数 / ゲーデル数) | Introduced FOL.Coding. ja コード 57 means source code (Base.Prelude 24). zh 码 is a substring of 编码 and 代码. ja 符号 also means "sign", so match it explicitly. Composed noun, from the 符号化 pattern of `coded injection`. |
| key | 键 602 (excluding 关键) | 鍵 580；キー 18 drift | Exists (`key`, L.Choice sense); widen its note to the L.Coding sense (arity paired with a code) | ja drift: L.Coding.CodeShape title 整形式な構成子キーの認識，SatisfactionGraph 9 (キー集合)，UniformSatisfaction 6, DefinablePowerSet 2. Add `avoid = ["ja:キー"]`, scoped carefully: ja キーワード (Base.Prelude 3) is unrelated and would collide, so prefer a review or an exact `キー集合` avoid. zh 键 sits inside 关键 10 times. First L.Coding use: L.Coding.Expressions; L.Choice.CanonicalNames 20. |
| tag | 标签 500 | タグ 497 | Local name of the coding (no entry) | Introduced FOL.Coding. Attested zh 标签联合 (tagged union, zh Wikipedia). zh 标记 15 means "mark", not tag. |
| payload | 载荷 258 | ペイロード 256 | Local name | zh Wikipedia headword is 负载 (计算机)；载荷 is the usual engineering word (有效载荷). Keep 载荷 (consistent)；负载 0. ja ペイロード attested (ja Wikipedia ペイロード (コンピュータ)). |
| slot | 槽位 155 (槽 167) | スロット 162；枠 in FOL chapters | Local name | ja drift: FOL.Manipulation.ParameterAbstraction (22) and FOL.ZFModel (3) render "variable slot" as 枠. zh FOL.ZFModel writes 自由变元槽 (槽 without 位). |
| frame | 框架 105 | フレーム 62；枠 ~45 | Exists (`frame` 框架 / フレーム) | ja drift: L.Coding.CodeShape (26, heading 二つのペイロードの枠)，SatisfactionClauses (6) and SatisfactionClauseSemantics (13) use 枠 for frame, while L.Coding.Closure uses フレーム 44. ja 枠 thus renders both slot and frame. Add `introduced_in = "L.Coding.Closure"`. |
| container | 容器 90 | 容器 88；コンテナ 1 | Local name (`container` lemma: a set holding both coordinates) | ja drift：コンテナ 1 (L.Coding.EnvironmentTower). L.Recursion (en 2) has no ja 容器 hit, so it was rendered otherwise. Attested as the data-type term：容器 (数据类型) / コンテナ (データ型). |
| carrier | 载体 261 | 台 263 | Exists (`carrier`) | No drift (担体 0，キャリア 0). |

## 20. Tables, entries and environments (L.Hierarchy, L.Coding): local names

| en | zh | ja | Status |
| --- | --- | --- | --- |
| table | 表 | 表 | Local. Consistent. `satisfaction table` has an entry. Main chapters: L.Coding.SatisfactionTable, PinnedRecursion, L.Hierarchy (82), L.Choice.OrderTable. |
| entry (of a table or environment) | 条目 385; drift 表项 82 (L.Coding.PinnedRecursion 67, HierarchySequence 10, SatisfactionGraph 2, DefinablePowerSet 2, UniformSatisfaction 1) | 項目 503 (consistent) | Local. Recommend 条目 throughout. zh 项 also renders「term」(词项)，so 表项 is also a weaker choice. |
| bundle | 束 (L.Hierarchy 29, L.WellOrder.Base 9) | 束 (L.Hierarchy 30); L.WellOrder.Base heading 狭義整列順序の構造 | Local. **Pitfall:** ja 束 is the standard word for *lattice* (interlanguage Lattice (order) / 格 / 束 (束論))，and the book already writes 結び半束 (join-semilattice, Base.Prelude l.90). ja ファイバー束 = fibre bundle. zh 束 is free of the lattice reading (lattice = 格)，but zh 束 sits inside 约束 and 结束. Consider ja 組 / 一式 / 構造 (composed). |
| tower / environment tower | 塔 / 环境塔 14 | 塔 / 環境の塔 14 | Local. Consistent. zh 塔 also appears in FOL.Hyperdoctrine (4, another sense). |
| cons image | cons 像 8 | cons 像 8 | Local. Consistent (L.Coding.EnvironmentTower). |
| base entry | 基条目 11 | 基底の項目 11 | Local. Consistent. |
| bound set / bounding set | 界集 15 (SatisfactionClauses 6, SatisfactionClauseSemantics 4, L.Hierarchy 5) | drift：上限の集合 (SatisfactionClauses) vs 界集合 5 (L.Hierarchy) | Local. en has "bounding set" 9 and "bound set" 1 (L.Coding.CodeSet, a different phrase). ja should unify. 界集合 parallels zh 界集；上限の集合 suggests a supremum. |
| one-entry environment | drift：单项环境 14 (L.Coding.DefinablePowerSet) vs 单条目环境 1 (FOL.Manipulation.ParameterAbstraction) | drift：単項の環境 14 vs 一項環境 1 | Local. Recommend zh 单条目环境 (matches entry = 条目) and ja 一項目の環境 (matches entry = 項目). 単項 reads as "unary" or "monomial". |

## 21. L reflection chapters: local names

| en | zh | ja | Status |
| --- | --- | --- | --- |
| answering stage | 应答层 18 | 応答段階 18 | Local. Consistent (L.ExistentialReflection 17, FormulaReflection 1). It follows stage = 层 / 段階. |
| ladder | 梯子 19 | 梯子 19 | Local. Consistent. |
| cover / covering | 覆盖 56 | 被覆 41，覆う 8 | Not a reflection-chapter term: en "cover" does not occur in L.ExistentialReflection or L.FormulaReflection. Used in V.Hierarchy (mutual covering of presentations, 16) and L.Choice.FiniteStageOrders (onto / covering condition, 18). Ordinary mathematical word; ja 被覆 matches sheaf usage (ja Wikipedia 層). No entry needed. |
| step ordinal | 步骤序数 15 | 一段 11 (no 順序数) | Local. Only L.FormulaReflection. ja drift in kind：一段 drops "ordinal". A descriptive ja form such as 一段の順序数 would parallel zh. Composed either way. |
| liftable property | 可提升 6 | 持ち上げ可能 6 | Local. Consistent (L.FormulaReflection). |

---

## Summary

| Term | Decision | en / zh / ja | Attested or composed | introduced_in |
| --- | --- | --- | --- | --- |
| foundation (axiom) | reader; replaces `regularity` | foundation / 基础公理 / 基礎の公理 | attested (zh/ja Wikipedia) | FOL.ZFModel |
| well-founded | reader (entry exists) | well-founded / 良基 / 整礎 | attested | Base.SheafAccessibility |
| infinite descent | reader (entry exists) | infinite descent / 无穷下降 / 無限降下 | attested (无穷降链，無限降下列) | Base.SheafAccessibility |
| accessibility | reader | accessibility / 可及性 / 到達可能性 | attested for「accessibility」(可及关系，到達可能性関係)；applied to `Acc` composed | Base.SheafAccessibility |
| bisimulation | reader | bisimulation / 互模拟 / 双模倣 | attested | V.Hierarchy |
| gluing | reader | gluing / 粘合 / 貼り合わせ | attested | Base.DoubleNegationSheaf |
| eliminator | reader | eliminator / 消去子 / 除去子 | composed (rule stems attested; TPIL：消去器，エリミネータ)；ja drift 消去子 6 | Base.Prelude |
| ordered pair (Kuratowski) | reader | ordered pair / 有序对 / 順序対 | attested | V.Coding |
| singleton | reader | singleton / 单元素集 / 一元集合 or 単集合 | attested; zh and ja drift | V.Constructions |
| presentation | reader (add id) | presentation / 呈现 / 提示 | composed; ja drift 表示 in FOL.Semantics | V.Hierarchy |
| realizer | reader | realizer / 实现者 / 実現者 | composed; avoid realizability 实现子 / 実現子 | FOL.ZFModel |
| trichotomy | reader | trichotomy / 三歧性 or 三分律 / 三分律 | ja and zh 三分律 attested；三歧性 weakly attested; ja drift 三分性 13 | V.Coding |
| predecessor | reader | predecessor / 前驱 / 前者 (先行元 relational) | attested (前驱元，前者関数，TPIL)；先行元 composed | Base.SheafAccessibility |
| witness | reader | witness / 见证 / 証人 | attested (TPIL-zh, Keio notes) | Base.Prelude |
| closed under / closure | reader (two senses) | closed under：封闭 / 閉じている (閉性)；closure：闭包 / 閉包 | attested; ja misuses 閉包 for closedness | Base.Prelude / L.Coding.CodeConstructibility |
| single-valued | reader | single-valued / 单值 / 一価 | attested; collides with univalence (zh 单值性，ja 一価性) | L.Coding.Model |
| approximation | local | approximation / 逼近 / 近似 | attested as words | (none) |
| numeral | reader (entry exists) | numeral / 数码 / 数項 | attested (existing note) | FOL.ZFModel |
| arity | reader (entry exists) | arity / 元数 / アリティ | attested | FOL.Semantics (first mention FOL.Hyperdoctrine) |
| code (formula code) | reader via Gödel numbering | code / 码 / 符号 | composed from 编码 / 符号化 | FOL.Coding |
| key | entry exists; widen | key / 键 / 鍵 | owner-ruled; ja drift キー 18 | L.Coding.Expressions |
| tag, payload, slot, container | local | 标签 / タグ；载荷 / ペイロード；槽位 / スロット；容器 / 容器 | attested as CS words; ja drift 枠，コンテナ | (none) |
| frame | entry exists | frame / 框架 / フレーム | attested (existing note); ja drift 枠 ~45 | L.Coding.Closure |
| carrier | entry exists | carrier / 载体 / 台 | attested; no drift | Base.Prelude |
| table, entry, tower, cons image, base entry | local | 表，条目，塔，cons 像，基条目 / 表，項目，塔，cons 像，基底の項目 | composed; zh drift 表项 82 | (none) |
| bundle | local | bundle / 束 / 束 | composed; ja 束 = lattice clash | (none) |
| bounding set | local | 界集 / 界集合 (drift 上限の集合) | composed | (none) |
| one-entry environment | local | 单条目环境 / 一項目の環境 (current drift 单项环境，単項の環境) | composed | (none) |
| answering stage, ladder, liftable | local | 应答层，梯子，可提升 / 応答段階，梯子，持ち上げ可能 | composed; consistent | (none) |
| step ordinal | local | 步骤序数 / 一段 | composed; ja omits "ordinal" | (none) |
| cover | not needed | 覆盖 / 被覆 | ordinary word | (none) |
