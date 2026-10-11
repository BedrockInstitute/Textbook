# Terminology decisions for the owner (2026-10-11)

Read-only research. No chapter, glossary or catalog file was edited. This memo
answers the open terminology items of `TASKS.md` §5 and §18 and groups them
into multiple-choice rounds. Each decision lists its options with the
recommended one first; each option has a one-line consequence (spans and files
that change). Section 6 lists consistency fixes that need no owner choice.

## 1. Method

- **Snapshot.** Counts were taken on 2026-10-11 in the `research/resizing`
  worktree. HEAD moved from 3e492ec0 to c67405f1 during the session, and other
  agents had uncommitted edits in six chapters (FOL.Absoluteness,
  FOL.Manipulation.Renaming, FOL.ZFModel, FOL.ZFStructure, L.Model, V.Model).
  Recount before executing any rename.
- **Counter.** `scan.py` in the session scratchpad (`tq/`, not in Git) reads
  every `src/**/*.lagda.md`, in catalog order, keeps only lines inside
  `<!--en-->`, `<!--zh-->` and `<!--ja-->` groups outside code fences, and
  replaces inline code spans by a blank. A count is a count of regex matches
  per language, written `N/Mf` (N matches in M files). English matching is
  case-insensitive. Term markers such as `[层]{.term-ref #stage}` are counted
  by their identifier.
- **Sense checks.** Where a rendering can carry two senses, the per-file
  counts were compared across the three languages and sample sentences were
  read with their English counterparts (`pair.py` in the same scratchpad).
- **Literature.** zh and ja Wikipedia through the MediaWiki API (raw wikitext,
  interlanguage links, redirects and full-text search), Yang Ruizhi's
  Fudan note (PDF, `pdftotext`), and the evidence already recorded in
  `term-evidence-2026-10-08.md` and `dev/literature/stage-level-hierarchy.md`.
  A negative search is not proof of absence.

## 2. Decision list at a glance

| # | Question | Recommended | Alternatives |
| --- | --- | --- | --- |
| D1 | zh rendering of *stage* | 阶段 | 阶层，keep 层，级 |
| D2 | function domain vs structure domain | split：定义域 / 定義域 for functions and recursions; en `domain` explicit | keep 论域 in recursion chapters; status quo |
| D3 | ja 前者 (predecessor vs "the former") | keep 前者；rewrite 13 sentences; style rule | relational sense 先行元；book-wide anaphora ban |
| D4 | ja witness 証人 vs 証拠 | split by sense | 証人 everywhere; status quo |
| D5 | ja *bundle* (束 = lattice) | バンドル | 組；keep 束 |
| D6 | *numeral* in FOL.Coding | 数码 / 数項 | descriptive phrase; keep 数字 / 数 |
| D7 | *presentation* in FOL.Semantics (ja 表示) | 提示 | keep 表示 as a second sense |
| D8 | ja *tally* (Latin in one chapter) | 一覧 | タリー；keep Latin |
| D9 | zh *order data* (序数据 reads as 序数 + 据) | 次序数据 | 序的数据；keep |
| D10 | bare 基础 / 基礎 in axiom lists and ledger tables | keep short forms | full name for foundation only; full names for all |
| D11 | ja title of L.Coding.SubformulaClosure | 部分式について閉じていること | keep 部分式についての閉包 |
| D12 | the fourteen unregistered renderings | 4 reader terms, 3 advisory, 7 unregistered | register all; register none |
| D13 | reader-term upgrades (15 entries) | upgrade all, with per-language matching | upgrade a subset |
| D14 | further candidates (8) | 2 advisory, 1 explicit reader term, rest unregistered | |

Rounds for the owner: **Round 1** D1 to D4 (book-wide), **Round 2** D5 to D11
(local names), **Round 3** D12 to D14 (glossary registration).

---

## 3. Round 1: book-wide renderings

### D1. zh rendering of *stage* (now 层，shared with *sheaf*)

**Occurrences (zh prose).**

- Explicit stage markers `{.term-ref #stage}` 1304/49f, plus the one
  `term-intro`.
- Stage compounds：诞生层 190/6f，首现层 127/2f，层索引 67/16f，有限层 58/5f，极限层
  55/10f，充分层 30/6f，后继层 8/4f，层序 8/4f，超充分层 7/4f，可构造层 (without 级) 5/5f.
- Union of markers and compounds: 1861 spans in 52 chapters.
- Catalog: 14 chapter titles and descriptions use stage-sense 层 (L.Stage,
  L.ExistentialReflection, L.Coding.NumeralBound, seven L.Choice chapters, four
  L.GCH chapters), the part label 可构造层与公理 on 16 chapters and the
  `constructible-axioms` route title, and 3 route descriptions.
- For comparison, sheaf-sense markers `{.term-ref #sheaf}` 223/43f, and 层化
  1531/106f.

**Glossary state.** `stage` zh 层 (explicit matching), with 8 composed stage
entries (`stage-index`, `birth-stage`, `limit-stage`, `finite-stage`,
`first-appearance-stage`, `successor-stage`, `adequate-stage`,
`superadequate-stage`) and 11 recaps that contain `#stage`. `sheaf` zh 层 is
explicit in zh and en, automatic in ja. History: the glossary rendering was
阶段 / 阶段索引 from ab50c7ad (2026-09-07) until the owner chose 层 on
2026-09-10, citing Yang Ruizhi's「每一层结构 Lα」. The sheaf vocabulary arrived on
2026-10-06 and created the collision.

**Collision check for the candidates.**

- 阶 alone: zh 一阶 / 二阶 / 高阶 (first-order, higher inductive) 60/29f, and 阶
  is the attested zh word for *rank*: zh Wikipedia 冯·诺伊曼全集「集合A的階 (rank，或稱遺傳等級)」；Yang「阶 (rank)」. The book renders rank as 秩 (116/6f). Rejected.
- 阶段：used today 21/7f in the ordinary sense "phase of a proof" (L.CardinalAbove
  8, L.GCH.OrderType 3, StageCountingTools 3 and others). English uses
  *stage* in that sense too, so this mirrors the source and needs no rewrite
  while `stage` stays explicit. No glossary entry uses 阶段.
- 阶层：attested for V_α in zh Wikipedia, but contains 层 (the visual
  collision remains) and in mainland usage first reads as "social class".
- 级：collides with 级别 (Lévy level index, 23/2f) and 等级 (universe level,
  572/117f).
- 层级 (hierarchy)，等级 (universe level)，级别 (Lévy level)，秩 (rank): all
  stay distinct under 阶段.

**Literature.**

- zh Wikipedia 冯·诺伊曼全集 (Traditional Chinese text) names each V_α both ways：「後繼階層」「極限階層」in the definition, and「注意所有個別階段V_α本身都是集合」，「馮·諾伊曼階層特定階段的集合」. https://zh.wikipedia.org/wiki/冯·诺伊曼全集
- zh Wikipedia 策梅洛集合论：「ZFC集合论的累积层次Vα」.
- Yang Ruizhi，多宇宙观幻觉，p. 2：「每一层结构 Lα」. https://logic.fudan.edu.cn/doc/_yrz/multi.pdf
- ja Wikipedia フォン・ノイマン宇宙 calls each V_α「各 α の階層」and rank 階数；the
  book's ja 段階 is unchanged by this decision.

**Options.**

1. **阶段** (compounds 诞生阶段，首现阶段，阶段索引，有限阶段，极限阶段，充分阶段，超充分阶段，后继阶段，阶段序，应答阶段，可构造阶段).
   Consequence: about 1861 spans in 52 chapters, 14 catalog titles plus the part
   label and 3 route strings, 9 glossary entries and 11 recaps,
   `stage-level-hierarchy.md`; zh 层 then means only sheaf (plus ordinary words).
2. **阶层.** Consequence: same scope as option 1；层 still appears inside every
   stage word.
3. **Keep 层 with explicit markers.** Consequence: no file changes; every bare
   stage-sense 层 keeps needing a `#stage` marker, and chapter titles (which
   cannot carry markers) stay ambiguous.
4. **级** (第 α 级). Consequence: same scope as option 1, plus a new clash with
   级别 and 等级.

**Recommendation: option 1，阶段.** It is directly attested for an individual
V_α in zh Wikipedia, it is the same pair of morphemes as ja 段階，it was the
book's own rendering before 2026-09-10, and it collides with none of hierarchy,
level, universe level or rank. Yang's 每一层结构 is a descriptive phrase, not a
term definition. After the rename, zh `sheaf` could become automatic with
`auto_exclude_zh` for 底层，层级，层谱，预层 and the nesting words; that is a
follow-up measurement, not part of this decision. Keep `stage` explicit,
because both English *stage* and zh 阶段 also mean "phase".

### D2.「domain of a function」(定义域 / 定義域) versus *domain* (论域 / 論域)

**Occurrences.** zh 定义域 290/42f，论域 93/13f; ja 定義域 295/42f，論域
89/11f; en `domain` 446/59f, of which "constant domain" 49/13f and "code
domain" 7/2f.

**The split is not consistent.** Reading every 论域 in context:

| Sense | zh 论域 | ja 論域 | Chapters |
| --- | --- | --- | --- |
| domain of a structure or of quantification (correct) | 11 | 8 | Base.Prelude 6/6, FOL.Manipulation.Relabelling 1/0, Relativization 2/0, L.Coding.SatisfactionBridge 1/1, L.GCH.Assembly 1/1 |
| domain of a recursion, graph or function (should be 定义域 / 定義域) | 82 | 81 | L.Recursion 16/16, L.Recursion.Graph 24/24, L.GCH.OrderType 22/22, L.GCH.ConstructibleHull 9/8, L.GCH.OmegaRecursion 5/6, L.GCH.StageCountingTools 3/2, L.Coding.CodeSet 2/2, L.Coding.EnvironmentTower 1/1 |

: zh and ja 论域 / 論域 by sense; counts are zh/ja

Examples of the second row: L.Recursion:21「`Recursion` 由一个论域和一个公式组成，该公式在论域的每一点上恰有一个值」(en "a domain together with a formula that has exactly one value at each point of the domain");
L.GCH.OrderType:2224「图的论域恰好是」；the small-domain principle `smallDom` is
rendered 小论域原理 (L.Coding.CodeSet:69, EnvironmentTower:105).

**English mislinks.** The `domain` entry is `matching = "auto"` in all
languages and its notes say "Automatic matching also covers the same English
word in other contexts, such as function domain and code domain". So up to
390 English uses of a function's domain after Base.Prelude link to a recap
that says "The type over which variables range". GLOSSARY.md allows `auto` only
when the rendering has the same technical meaning everywhere.

**Literature.** Interlanguage links: Domain of a function / 定义域 / 定義域；Domain of discourse / 论域 / 議論領域 (ja Wikipedia's headword；論域 is the
book's established ja choice and is not at issue).

**Options.**

1. **Split and record.** Rewrite the second row to 定义域 / 定義域 (82 zh and 81 ja
   spans in 8 chapters；小论域原理 becomes 小定义域原理)；set
   `auto_languages = ["zh", "ja"]` on `domain` and rewrite its note; add an
   advisory entry「domain (of a function)」定义域 / 定義域 without `avoid`.
   Consequence: 8 chapters and 1 glossary entry change, 1 entry added.
2. **Keep 论域 for recursions** (read the index set of a recursion as the domain
   over which it ranges) and only fix the English auto-link. Consequence: 1
   glossary entry changes; zh and ja keep two words for the domain of a graph
   (定义域 in L.Coding，论域 in L.Recursion).
3. **Status quo.** Consequence: none; English mislinks remain.

**Recommendation: option 1.** A `Recursion` defines a function `val` on its
domain, and the book already writes 定义域 for the domain of a graph in L.Coding
(the environment chapters). The structure sense stays where the quantifiers
range.

### D3. ja 前者：predecessor versus "the former"

**Occurrences.** en predecessor 189/17f, zh 前驱 193/17f, ja 前者 233/43f. The
excess (about 44) is anaphoric "the former". ja 先行元 0 (the glossary now
lists it under `avoid`). Senses in English: relational (accessibility,
Mostowski collapse, recursion tables) about 150 spans in 12 chapters; ordinal or
numeral (L.Ordinal.Stages, L.Choice.FirstIntersectionStage,
EnvironmentTower, EarliestDisagreement) about 40. The same problem exists for
後者 (successor and "the latter"): ja 後者 604 versus en successor 550, and the
parameter boilerplate「後者は、本書が Cubical Agda に加えて仮定する…」occurs in 43
chapters.

**Glossary state.** `predecessor` zh 前驱，ja 前者，advisory, with `avoid = ["ja:先行元"]`
and the note "write so the context is unambiguous". TPIL-ja writes「x の全ての前者」for `Acc`; ja Wikipedia 原始再帰関数 has 前者関数.

**Ambiguous sentences and proposed rewrites (keep 前者).**

Base.SheafAccessibility:

- :170「`acc f`{.Agda} では、前者の証拠 `f y r`{.Agda} での `rec`{.Agda} の値に `step`{.Agda} を適用する。」(前者の証拠 reads as "the evidence of the former") →「`acc f`{.Agda} では、各前者 `y`{.Agda} についての証拠 `f y r`{.Agda} での `rec`{.Agda} の値に `step`{.Agda} を適用する。」
- :183「…`trunc`{.Agda} は `Y x`{.Agda} が集合であるという事実に対応し、後者は二つのパスの間の正方形を埋める。」→「…対応し、この事実が二つのパスの間の正方形を埋める。」
- :285「貼り合わせで与えられた証拠は反論不能な仮定のもとでのその断片で定まり、`acc`{.Agda} で与えられた証拠は前者の証拠で定まる。」(after two clauses，前者 reads as "the first one") →「…`acc`{.Agda} で与えられた証拠は前者たちについての証拠で定まる。」
- :313「各前者の証拠 `f y r`{.Agda}」→「各前者 `y`{.Agda} についての証拠 `f y r`{.Agda}」(optional).
- :340「`ihf`{.Agda} により二つの前者の証拠の族は各点で等しく」(ambiguous between two predecessors
  and two families) →「前者についての証拠の二つの族は、`ihf`{.Agda} により各点で等しく」
- :406「まず任意の `a`{.Agda} から前者の証拠を取り出す。」→「まず任意の `a`{.Agda} から、前者たちについての証拠を取り出す。」
- :540「変換した前者の証拠に `acc`{.Agda} を適用すればよい。」→「前者たちについての証拠を変換し、それに `acc`{.Agda} を適用すればよい。」

L.Mostowski:

- :23「…各点をその前者たちの崩壊値の集合に送る。…後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、…」→「Ω♯ リサイズは、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、…」
- :146「後者の帰属には `sett`{.Agda} が与える特徴づけがある。」(follows 前者たち) →「明示的な像への帰属には `sett`{.Agda} が与える特徴づけがある。」
- :195「証人は添字 `(r , rp)`{.Agda} とパス `refl`{.Agda} であり、後者は `col r`{.Agda} がこの添字で当たることを記録する。」→「…であり、このパスは `col r`{.Agda} がこの添字で当たることを記録する。」
- :220「そこで `map♯`{.Agda} が添字のデータを、前者と必要な等式として付け替える。」("the former and the
  required equation") →「…添字のデータを、前者 `r ≺ p`{.Agda} と必要な等式の組として付け替える。」
- :324「補助関数 `outer`{.Agda} は、そのような前者を扱う。」→「…そのような前者 `r`{.Agda} を扱う。」(optional).
- :384「`col-in`{.Agda} は前者から要素を与え、`col-out`{.Agda} は要素から、層化存在量化の意味で前者を返す。」(前者から reads as "from the former") →「`col-in`{.Agda} は各前者 `r ≺ p`{.Agda} から要素を与え、`col-out`{.Agda} は要素から、層化存在量化の意味で前者を返す。」

Lines 56 (前者が同じ二つの点)，246, 273, 311, 336 and 350 carry a variable or
`r ≺ p` next to 前者 and read correctly.

**Options.**

1. **Keep 前者 for both senses; rewrite the 13 sentences above; add a style rule**
   to `site/STYLE-i18n.md`: in a ja chapter that uses 前者 / 後者 as predecessor /
   successor, do not use them for "the former / the latter"; name the referent.
   Consequence: 2 chapters and 1 style file; about 100 candidate lines in 15 other
   predecessor chapters are reviewed under the rule as those chapters are edited.
2. **Relational sense becomes 先行元** (composed), ordinal sense keeps 前者.
   Consequence: about 147 ja spans in 12 chapters; drop `ja:先行元` from `avoid`;
   anaphoric 前者 / 後者 remain wherever no relational predecessor occurs.
3. **Ban anaphoric 前者 / 後者 in all ja prose.** Consequence: about 27「前者は」lines in 18 chapters, the 43-chapter boilerplate, and the remaining 後者 anaphora
   (zh has 193 parallel 后者 uses, so expect a similar number in ja) across
   roughly 90 chapters.

**Recommendation: option 1.** It follows the attested ja usage (TPIL-ja,
前者関数)，keeps the 前者 / 後者 pair aligned with the glossary's successor 後者，and fixes exactly the sentences that misread. The boilerplate「後者は、本書が…」is unambiguous because the next words name a principle, so it can wait for
option 3 if the owner wants a clean sweep.

### D4. ja *witness*：証人 versus 証拠

**Occurrences.** en witness 1159/89f, evidence 102/27f; zh 见证 1185/89f,
证据 104/26f; ja 証人 1000/76f，証拠 292/40f. Chapters where ja 証拠 clearly
exceeds en *evidence* (en witness / evidence → ja 証人 / 証拠)：

| Chapter | en w / e | ja 証人 / 証拠 | Sense of *witness* there |
| --- | --- | --- | --- |
| L.ExistentialReflection | 40 / 0 | 0 / 43 | existential witness |
| L.FormulaReflection | 13 / 0 | 0 / 13 | existential witness |
| L.Coding.Model | 14 / 1 | 0 / 15 | existential witness |
| L.Coding.Expressions | 10 / 1 | 0 / 11 | bounded existential witness |
| L.Coding.Closure | 10 / 0 | 0 / 10 | existential witness |
| FOL.ZFModel | 7 / 4 | 0 / 18 | witnesses for the axioms |
| FOL.Absoluteness | 18 / 4 | 11 / 13 | mixed (Σ₁ witnesses and transfer of witnesses) |
| FOL.LevyHierarchy | 30 / 2 | 0 / 34 | inductive Lévy-class witness (certificate datum) |
| FOL.Manipulation.Relativization | 9 / 0 | 0 / 11 | Lévy-class witness |
| FOL.Manipulation.ConstantBounding | 11 / 4 | 1 / 16 | Lévy-class witness |
| FOL.Hyperdoctrine | 4 / 0 | 1 / 3 | definability witness |
| FOL.ZFStructure, FOL.Coding, L.Cardinal | 5 / 1 | 1 / 11 | mixed |

: Chapters where ja renders English witness as 証拠

**Glossary state.** `witness` zh 见证，ja 証人，advisory. Its note distinguishes
evidence (证据 / 証拠). For English "inductive witnesses", the `levy-hierarchy` recap_ja
already writes「帰納的な証拠で記録する」.

**Options.**

1. **Split by sense.** Existential witness = 証人；a Lévy-class or definability
   witness (an inductive datum certifying a property of a formula) may stay 証拠.
   Record the split in the `witness` note. Consequence: about 95 ja spans in the
   first seven rows (plus the existential part of FOL.Absoluteness), 8 chapters.
2. **証人 for every English *witness*.** Consequence: about 160 ja spans in 14
   chapters and the `levy-hierarchy` recap.
3. **Status quo.** Consequence: none; ja reflection and coding chapters keep
   calling existential witnesses "evidence".

**Recommendation: option 1.** The reflection chapters are about existential
witnesses in the exact sense of the glossary entry, while the Lévy witness is
proof-like data, for which 証拠 is a fair reading and is what the recap already
says. zh keeps 见证 throughout.

---

## 4. Round 2: local names

### D5. ja *bundle* (束 also means *lattice*)

**Occurrences.** en bundle 35/2f (L.Hierarchy 26, L.WellOrder.Base 9, Agda
record `Bundle`). ja bundle-sense 束 34 (L.Hierarchy 30 including the heading「## 束」，L.WellOrder.Base 4). ja 束 for lattice: Base.Prelude「結び半束をなす」.
zh 束 (L.Hierarchy 29, L.WellOrder.Base 9) has no lattice reading (lattice = 格)
and stays.

**Literature.** ja Wikipedia 束 (束論) is the headword for lattice；ファイバー束
is fibre bundle.

**Options.**

1. **バンドル.** Consequence: 34 ja spans in 2 chapters; matches the Agda name and
   the book's katakana for coding data (ペイロード，タグ，スロット，フレーム).
2. **組.** Consequence: 34 spans in 2 chapters; accurate (a bundle is a tuple) but
   generic (ja 組 already 252/65f).
3. **Keep 束.** Consequence: none; the lattice reading stays.

**Recommendation: option 1.**

### D6. *numeral* in FOL.Coding (zh 数字，ja 数)

**Occurrences.** FOL.Coding: en numeral 9, zh 数字 11, ja bare 数 about 10. The
glossary `numeral` (数码 / 数項) is 840/53f in zh and 828/52f in ja.

**Finding.** `encℕ` is a module parameter of FOL.Coding, and V.Coding
instantiates it with the von Neumann numerals `#_` (V.Coding:46「第二个操作由数码 `#_` 提供」，heading「数码是单射的」/「数項は単射である」). The abstract slot is exactly where the
numerals go.

**Options.**

1. **数码 / 数項.** Consequence: about 11 zh and 10 ja spans in 1 chapter; the
   `numeral` note gains "also the abstract numeral map of FOL.Coding".
2. **A descriptive phrase** (自然数的编码 / 自然数の符号). Consequence: the same spans,
   and a new local phrase.
3. **Keep 数字 / 数.** Consequence: none; zh 数字 also means "digit" (Base.Prelude).

**Recommendation: option 1.** If `numeral` becomes an automatic reader term
(D13) introduced in FOL.ZFModel, confirm that FOL.Coding reaches FOL.ZFModel in
the prerequisite graph, or use explicit `term-ref` there.

### D7. *presentation* in FOL.Semantics (ja 表示)

**Occurrences.** FOL.Semantics (section「論理式によって表示される述語」，record
`FormulaPredicate`, constructor `presented`): ja 表示 6, zh 呈现 6, en
presentation / presented 5. Elsewhere ja 提示 504/60f.

**Glossary collision.** ja 表示 is the canonical ja rendering of `denotation`,
and zh 表示 renders `representation`. ja 表示 also means "display" (Base.Prelude 10).

**Options.**

1. **提示** in FOL.Semantics (「論理式による提示」「論理式によって提示される述語」).
   Consequence: 6 ja spans in 1 chapter.
2. **Keep 表示 as a second sense** and record it. Consequence: 1 glossary note;
   ja 表示 keeps three meanings.

**Recommendation: option 1.** zh already uses 呈现 in both chapters.

### D8. ja *tally*

**Occurrences.** en tally 30/2f (L.Choice.FiniteStageOrders 23, record `Tally`;
L.GCH.StageCountingTools 7). zh 清单 consistently (with「(tally)」at the
definition). ja: FiniteStageOrders writes the Latin word 22 times (「このような一覧を tally と呼ぶ」，heading「## 一覧」)，StageCountingTools writes 一覧 7. The `finite-stage` recap_ja
already says「全要素を含む有限な一覧」.

**Options.**

1. **一覧.** Consequence: 22 ja spans in 1 chapter.
2. **タリー.** Consequence: 22 spans in 1 chapter and 7 in StageCountingTools.
3. **Keep Latin.** Consequence: none; the only Latin common noun left in ja prose.

**Recommendation: option 1.**

### D9. zh *order data* (序数据)

**Occurrences.** en "order data" 32/5f (L.Choice.StageOrders 28). zh 序数据
35/6f，序的数据 1. ja 順序データ 36/6f.

**Finding.** In chapters full of ordinals，序数据 parses as 序数 + 据 ("ordinal
data"); for example the heading「取值于[层]{.term-ref #sheaf}的序数据」(L.Choice.StageOrders:237).

**Options.**

1. **次序数据.** Consequence: 35 zh spans in 6 chapters (the book already writes 次序
   for order in 元层次序).
2. **序的数据.** Consequence: the same spans.
3. **Keep 序数据.** Consequence: none.

**Recommendation: option 1.**

### D10. Bare 基础 / 基礎 in axiom lists and ledger tables

**Occurrences.** The short form occurs in the same six places in each language:

- zh: V.Model:1021「| 基础 | 无 | `foundationV` |」；L.Model:268「| 外延、基础、空集、配对、并 | 不再需要 | `L⊨Basic` |」；L.Model:49, FOL.ZFModel:676, :678, :771 (prose lists such as「外延、基础、空集、配对、无穷与替换」).
- ja: V.Model:1037「| 基礎 | なし | `foundationV` |」；L.Model:284「| 外延性、基礎、空集合、対、和集合 | それ以上は不要 | `L⊨Basic` |」；L.Model:53, FOL.ZFModel:682, :684, :777.

Every item in these lists is a short axiom name (外延，空集，配对，并，无穷)，and
English writes "foundation" bare in the same places.

**Glossary state.** `foundation` 基础公理 / 基礎の公理，advisory; its note already
says that "the ledger tables in V.Model abbreviate them". No `avoid` targets
bare 基础.

**Options.**

1. **Keep the short forms**; extend the `foundation` note to the prose lists.
   Consequence: 1 glossary note.
2. **Full name for foundation only** (基础公理 / 基礎の公理). Consequence: 6 spans per
   language in 3 chapters; the lists become uneven.
3. **Full names for every axiom in these lists.** Consequence: about 6 lines per
   language in 3 chapters, each with 5 to 8 items.

**Recommendation: option 1.** The column header or the list frame (公理) names
the category, as in English.

### D11. ja title of L.Coding.SubformulaClosure

en「Closure under subformulas」，zh「对子公式封闭」，ja「部分式についての閉包」(catalog
title and H1). The chapter proves that the subformula closure (the object,
ja 閉包 correctly in the body) satisfies `closedAt` (the property).

1. **部分式について閉じていること** (property, like zh). Consequence: H1 and catalog
   `title` / `description` in ja.
2. **Keep 部分式についての閉包** (object reading). Consequence: none.

**Recommendation: option 1**, together with the ja closedness fix F7.

---

## 5. Round 3: glossary registration

### D12. The fourteen renderings of TASKS §18

All counts are en / zh / ja. "Consistent" means the per-file counts match
across the three languages after the noted drift.

| Term | Rendering | Counts | Drift found | Literature | Recommendation |
| --- | --- | --- | --- | --- | --- |
| small copy | 小副本 / 小さな複製 | 207/24f, 213/23f, 210/24f | zh 小的副本 1 (L.Axioms.Power:112) | composed | reader term, `introduced_in` Base.InternalLEM, auto |
| least witness | 最小见证 / 最小の証人 | 113/8f, 98/7f, 117/8f | zh 极小见证 18 (L.WellOrder.Base 16, FiniteStageOrders 2); zh 极小 37 in WellOrder.Base where en says least (en minimal 1) | composed | advisory, `avoid = ["zh:极小见证"]` |
| payload | 载荷 / ペイロード | 376/18f, 380/17f, 376/16f | none | zh 负载 is the Wikipedia headword; ja ペイロード attested | reader term, FOL.Coding, auto |
| tag | 标签 / タグ | 768/30f, 784/30f, 781/30f | zh 标记 for "tagged" in L.Coding.Environment (3); ja ラベル 1 (L.Coding.SatisfactionTable:58); zh Base.Prelude 标签 3 in the ordinary sense (Bool labels) | zh 标签联合 (tagged union) attested | reader term, FOL.Coding; zh auto needs the 3 Prelude uses reworded (they precede FOL.Coding) |
| environment tower | 环境塔 / 環境の塔 | 22/9f, 31/9f, 24/9f | none | composed | reader term, L.Coding.EnvironmentTower, auto (already cited in the `adequate-stage` recap) |
| approximation | 逼近 / 近似 | 79/4f, 86/4f, 85/4f | none | words attested | unregistered (local to 4 chapters) |
| closure step | 闭包步骤 / 閉包の一ステップ | 21/2f, 23/2f, 21/2f | none | composed | unregistered (2 chapters; covered by `closure`) |
| start set | 起始集合 / 始集合 | 56/6f, 59/6f, 60/6f | none | composed | unregistered (Skolem-hull chapters) |
| default element | 默认元素 / 既定の要素 | 16/3f, 13/2f, 13/2f | FiniteSequenceCoding says「default value」(默认值 / 既定値)，a different noun | composed | unregistered |
| pigeonhole principle | 鸽笼原理 / 鳩の巣原理 | 9/3f, 9/3f, 9/3f | none (the argument form 鸽笼论证 / 鳩の巣の議論 once) | zh Wikipedia headword 鴿巢原理，鸽笼原理 redirects there; ja 鳩の巣原理 | advisory, `avoid = ["zh:抽屉原理"]` |
| diagonal set | 对角线集合 / 対角線集合 | 7/1f each | none | composed (对角论证法，対角線論法) | unregistered |
| transversal | 横截集 / 横断集合 | 9/1f each | none | no zh or ja article; it is the choice set of FOL.ZFModel (`choice set` 选择集 / 選択集合，6/2f) | unregistered; add "transversal" to the `choice set` note |
| generator | 生成元 / 生成元 | 13/4f, 12/3f, 12/3f | HIT "generators" in Base.Prelude is a different sense (ja 生成子) | attested word | unregistered |
| Hartogs ordinal | Hartogs 序数 / Hartogs 順序数 | 16/1f each (5 "Hartogs ordinal") | none | zh Wikipedia 哈特格斯数，ja ハルトークス数；the book keeps surnames in Latin | advisory, recording the Latin-surname convention |

: Registration proposal for the fourteen renderings

**Options.**

1. **As in the table**: 4 reader terms (small copy, payload, tag, environment
   tower), 3 advisory (least witness, pigeonhole, Hartogs), 7 unregistered.
   Consequence: 7 glossary entries; 4 `term-intro` triples in Base.InternalLEM,
   FOL.Coding (2) and L.Coding.EnvironmentTower; 3 Base.Prelude rewordings.
2. **Register all fourteen** (local ones advisory). Consequence: 14 entries.
3. **Register none.** Consequence: none; drift stays unguarded.

**Recommendation: option 1.** Reader terms are the concepts a reader meets
across many chapters; the advisory entries exist to carry an `avoid` item or a
naming convention.

### D13. Reader-term upgrades

Each upgrade adds `id`, `audience = "reader"`, `introduced_in`, `matching`
and three recaps, plus one `term-intro` per language. Counts are en / zh / ja.

| Entry | Counts | `introduced_in` | Matching | Notes |
| --- | --- | --- | --- | --- |
| accessibility | 221/16f, 234/16f, 229/16f | Base.SheafAccessibility | auto | longer 层化可及性 / 層化された到達可能性 wins |
| bisimulation | 39/2f, 40/2f, 40/2f | V.Hierarchy | auto | |
| gluing | 199/26f, 200/26f, 198/26f | Base.DoubleNegationSheaf | auto | |
| eliminator | 20/10f each | Base.Prelude | auto | ja drift 消去子 fixed (0) |
| singleton | 85/15f, 87/15f, 86/15f | V.Constructions | auto | FOL.ZFModel has one earlier passing use: 1 `term-ref` per language |
| ordered pair | 200/32f, 1097/48f, 760/42f | V.Coding | auto | zh / ja use it for every pair of `pr`; uses before V.Coding (en FOL.ZFStructure, zh FOL.Coding 1) need `term-ref` |
| realizer | 45/4f, 45/4f, 44/4f | FOL.ZFModel | auto | |
| trichotomy | 145/23f, 137/23f, 142/23f | V.Coding | auto | zh 三歧性 and ja 三分性 now 0 |
| predecessor | 189/17f, 193/17f, 233/43f | Base.SheafAccessibility | auto in en, zh; explicit in ja | ja 前者 also "the former" (D3); first ja hit is Base.Prelude in that sense |
| witness | 1159/89f, 1185/89f, 1000/76f | Base.Prelude | auto | ja per D4 |
| closure | 215/31f, 81/7f, 160/16f | L.Coding.CodeConstructibility | explicit in en; auto in zh, ja after F7 | en "closure" mostly means closedness (Base.Prelude "closure principles") |
| univalence | 5/3f, 4/2f, 4/2f | Base.DoubleNegationSheaf | auto in en, zh; explicit in ja | ja 一価性 also renders single-valuedness (48 uses in 12 L chapters) |
| presentation (id) | 522/65f, 530/61f, 504/60f | V.Hierarchy | explicit | zh 呈现 is also an ordinary verb; en "presented" ordinary in Base |
| numeral (id) | 827/53f, 840/53f, 828/52f | FOL.ZFModel | auto | see D6 for FOL.Coding |
| arity (id) | 671/41f, 633/35f, 629/34f | FOL.Hyperdoctrine | auto | first use; the definition is in FOL.Semantics |

: Proposed reader-term upgrades

**Options.**

1. **Upgrade all fifteen as in the table.** Consequence: 15 glossary entries, 15
   `term-intro` triples in 9 chapters, about 8 `term-ref` conversions (singleton,
   ordered pair) and 4 ja `term-ref` markers for univalence.
2. **Upgrade only the twelve unambiguous ones** (skip predecessor, closure,
   presentation until D3, F7 and D7 are done). Consequence: 12 entries now, 3 later.

**Recommendation: option 1**, executed after D3, D4, D7 and F7, so that each
entry's matching mode is set on clean prose. Run `check-term-introductions.py`
after each upgrade, because prerequisite edges come from imports.

### D14. More candidates from the batch reports

| Candidate | Status now | Recommendation |
| --- | --- | --- |
| hereditarily finite set | 1/1f in each language (L.Choice.CanonicalNames); zh 遗传有限，ja 遺伝的有限. zh Wikipedia headword 继承有限集合，ja 遺伝的有限集合 | unregistered (one use) |
| name (canonical name) | a defined notion in L.Choice.*; zh 名字 526/50f and ja 名前 683/69f are mostly Agda names | reader term, explicit matching, `introduced_in` L.Choice.CanonicalNames |
| level of a limit member | resolved on 2026-10-08 as `first-appearance-stage` (zh 首现层 127/2f, ja 水準 140/7f, auto in zh only); zh 层次 now 4 unrelated uses | no action; if D1 option 1 passes, zh becomes 首现阶段 |
| tally | see D8 | advisory after D8, `avoid = ["ja:タリー"]` if 一覧 is chosen |
| mask | 掩码 / マスク，39/2f in each language | unregistered |
| binder | 约束子 / 束縛子，en 78/24f; zh drift 约束词 5 (FOL.LevyHierarchy 1, FOL.Manipulation.ConstantMapping 4) | advisory, `avoid = ["zh:约束词"]` (fix F4) |
| order data | see D9 | unregistered after D9 |
| step order | drift in both languages, see F5 | unregistered after F5 |

: Further candidate terms

---

## 6. Consistency fixes (no owner choice needed)

Each fix follows an existing glossary ruling or a clear majority. Counts are
spans to change.

- **F1. zh least witness.** 极小见证 → 最小见证 (18 in L.WellOrder.Base and
  L.Choice.FiniteStageOrders); in L.WellOrder.Base also 极小元 → 最小元 where en says
  "least" (about 21 more 极小 uses). English uses "minimal" once there.
- **F2. zh entry.** 表项 → 条目 (98 in 8 chapters: L.Coding.PinnedRecursion 67,
  HierarchySequence 10, L.Choice.InternalWellOrder 8, L.GCH.HullCounting 5,
  EarliestDisagreement 3, SatisfactionGraph 2, DefinablePowerSet 2,
  UniformSatisfaction 1). 条目 is 763/34f; ja 項目 is consistent.
- **F3. One-entry environment.** zh 单项环境 → 单条目环境 and ja 単項の環境 →
  一項目の環境 (26 each in L.Coding.DefinablePowerSet and
  L.GCH.DefinablePowerSetDescription); FOL.Manipulation.ParameterAbstraction
  already has 单条目环境，and ja 一項環境 there becomes 一項目の環境. ja 単項 reads as
  "unary" (the `singleton` note says the same).
- **F4. zh binder.** 约束词 → 约束子 (5 in 2 chapters).
- **F5. Step order.** zh 步序 → 步进序 and ja 一歩の順序 → ステップ順序 in
  L.Choice.InternalWellOrder (9 each), matching L.Choice.StageOrderAdequacy (18
  each) and the step vocabulary of L.Hierarchy (步进 36，ステップ 39).
- **F6. Tag and small copy drift.** zh 标记条目 / 标记的有序对 → 标签 forms in
  L.Coding.Environment (3); ja ラベル → タグ in L.Coding.SatisfactionTable:58; zh
  小的副本 → 小副本 in L.Axioms.Power:112.
- **F7. ja closedness written 閉包.** The `closure` and `closed under` entries
  already separate 閉包 (the closure set) from 閉性 / 閉じている. About 78 ja spans
  use 閉包 for closedness, where zh writes 封闭：L.Coding.CodeDomainAdequacy 40
  (閉包の性質，閉包の部分)，SlotClosure 15 (閉包の要求)，CodeDomain 8, L.Coding.Closure 7
  (閉包のデータ，閉包の要求，閉包の論理式)，NumeralBound 3, SatisfactionGraph 2,
  UniformSatisfaction 1, SatisfactionDescription 1, CodeSet 1. Rewrite to 閉性
  (閉性の要求，閉性の部分，閉性のデータ). SubformulaClosure keeps 閉包 for the closure
  object, except「七つの閉包条件」→「七つの閉性条件」；its title is D11.
- **F8. Stale glossary entries.** `layer` (层 / 層) describes the `isLayer`
  predicate, which no longer exists in `src/`; `producer` and `stage-bounded`
  (循阶的) have no English prose use. Removing them takes a third meaning off zh 层.
- **F9. `domain` note.** Whatever D2 decides, the current note's claim that
  automatic matching "also covers" function domains should be rewritten; it
  records a mislink as intended behavior.

---

## 7. Sources

- zh Wikipedia，冯·诺伊曼全集 (raw wikitext, 2026-10-11): https://zh.wikipedia.org/wiki/冯·诺伊曼全集
- zh Wikipedia，策梅洛集合论 (search snippet「累积层次Vα」)：https://zh.wikipedia.org/wiki/策梅洛集合论
- ja Wikipedia，フォン・ノイマン宇宙 (raw wikitext): https://ja.wikipedia.org/wiki/フォン・ノイマン宇宙
- Yang Ruizhi，多宇宙观幻觉，p. 2: https://logic.fudan.edu.cn/doc/_yrz/multi.pdf
- en Wikipedia interlanguage links (API, 2026-10-11): Pigeonhole principle → 鴿巢原理 / 鳩の巣原理；Hartogs number → 哈特格斯数 / ハルトークス数；Domain of a function → 定义域 / 定義域；Domain of discourse → 论域 / 議論領域；Closure (mathematics) → 闭包 (数学) / 閉性；Tagged union → 标签联合；Univalent foundations → 泛等基础；Hereditarily finite set →
  继承有限集合 / 遺伝的有限集合；Law of trichotomy → 三分律；Singleton (mathematics) →
  单元素集合 / 単集合. Transversal (combinatorics) has no zh or ja article.
- zh Wikipedia redirects：鸽笼原理 and 鸽巢原理 → 鴿巢原理；抽屉原理 and 横截集 have no page.
- Earlier evidence: `dev/resizing/stage3/reports/term-evidence-2026-10-08.md`,
  `dev/literature/stage-level-hierarchy.md`, and commit ab50c7ad for the former
  stage rendering 阶段.

---

## 8. D1 follow-up: stage as rank

The owner asked whether *stage* could be unified with the set-theoretic term
*rank* (zh 秩，ja ランク or 階数) in all three languages. Same snapshot and
counter as section 1.

### What the two words denote in the book

**Stage.** `Lset : S → S` (L.Constructible:311) is defined by recursion on
membership, `LsetStep α rec = ⋃ᶠ ⟪ α ⟫ (λ m → 𝒟ₒ (rec …))`, and accepts any set
of `V♯` as its index; ordinal indices are imposed only when `L` is defined. A
stage is the **set** `Lset α`. Two ordinals are attached to a constructible set
`x`: `stage x hx`, the least index with `x ∈ Lset α` (L.Stage), and
`birth x p`, with `x ∈ Lset (sucV (birth x p))` (L.Choice.StageOrders:129, 170).

- Prose counts: en `stages?` 2019/61f (this includes the ordinary sense
  "phase of a proof"); zh stage markers and stage compounds 1861/52f; ja 段階
  2101/82f after removing 段階的，一段階 and similar.
- The book has no `V_α`. `V♯` is a higher inductive type, and no chapter
  defines a cumulative stage of `V♯`. Outside L, en *stage* occurs only in
  FOL.ZFStructure 1, FOL.LevyHierarchy 1, FOL.ZFModel 1 and
  FOL.Manipulation.ConstantBounding 8, all as phases or as forward references
  to L stages.
- `isLayer` was an inductive closure predicate of the old L tower ("the empty
  set is a layer; applying `𝒟` to a layer gives a layer", five constructors).
  It was removed at the W7 cutover (e3d06bac, 2026-10-07); only the stale
  glossary entry `layer` remains (fix F8).

**Rank.** L.Rank (title "Von Neumann rank", zh「Von Neumann 秩」，ja「von Neumann ランク」)
defines the **ordinal** `rank : V♯ → V♯` by recursion on membership, "the union
of the successors of the ranks of its elements", with `rank-mono`, `rank-ord`,
`rank-upper` and `rank-fix`. It is imported by L.Ordinal.Stages,
L.Coding.Descent, L.Coding.FormulaRecovery and L.GCH.SkolemHull. The glossary
has no `rank` entry.

| Sense | en | zh 秩 | ja | Chapters |
| --- | --- | --- | --- | --- |
| von Neumann rank of a set (an ordinal) | 98 | 105 | 105 | L.Rank, L.Ordinal.Stages, L.Coding.Descent, L.Coding.FormulaRecovery, L.GCH.SkolemHull |
| rank of a table entry (the number of entries below it) | 10 | 11 | 11 | L.Choice.FiniteStageOrders |

: Uses of rank in the book

ja rank is itself split：ランク 89/5f (L.Rank 39, L.Coding.Descent 27,
L.Choice.FiniteStageOrders 11, L.Ordinal.Stages 10, L.GCH.SkolemHull 2) and
階数 27/2f (L.Coding.FormulaRecovery 23, L.Coding.Descent 4). L.Coding.Descent
uses both words.

### Standard usage

- **Rank is an ordinal assigned to a set.**
  - ja Wikipedia フォン・ノイマン宇宙：「整礎集合の階数 (rank) は、その集合の全ての要素の階数より大きい最小の順序数として帰納的に定義される」，and「V_α は階数 α 未満の集合全てによる集合である」.
  - zh Wikipedia 冯·诺伊曼全集：「使得 A ⊆ V_α 的最小序数 α 稱為集合 A 的階 (rank，或稱遺傳等級)」.
    Yang Ruizhi writes「阶 (rank)」. zh Wikipedia 叠 (数学) writes「集合的秩」，so 秩 is
    also attested for the set-theoretic sense.
- **The L analogue of rank is again an ordinal, not L_α.**
  - ja Wikipedia 構成可能集合：「構成可能集合 x に対して、x ∈ L_{α+1} をみたす最小の順序数 α を x の L-階数 (L-rank) といい、これを ρ (x) で表す。」
  - Paulson, *The Relative Consistency of the Axiom of Choice Mechanized Using
    Isabelle/ZF* (arXiv:2104.12674, §6.9.2): "Kunen (VI 1.7) defines ρ(x) to
    denote the least α such that x ∈ L_{α+1}", formalized as
    `lrank(x) == μi. x ∈ Lset(succ(i))`. The same paper calls the `Lset(i)`
    "the levels L_α of the constructible hierarchy". The book's `Lset` name
    follows this formalization. Kunen's ρ(x) is exactly the book's `birth x p`,
    and `stage x hx` is ρ(x) + 1.
- **L_α is called a stage or a level.** en Wikipedia *Constructible universe*:
  "L can be thought of as being built in 'stages' … The stages are indexed by
  ordinals", and "The stage L_{α+1} = Def(L_α)". ja literature writes L_α within
  the L-階層 (Yasuda, `stage-level-hierarchy.md`). No source found calls L_α a
  rank，秩 or 階数.
- **V_α is sometimes called a rank.** Large-cardinal usage says
  *rank-into-rank* for embeddings j: V_λ → V_λ (en Wikipedia *Rank-into-rank*:
  "A set of rank < λ is one of the elements of the set V_λ"). This metonymy is
  limited to V and is not used for L.
- Not verified directly: the wording in Jech, Kunen, Kanamori and Devlin's
  *Constructibility*, and the Japanese books of 田中一之 and 渕野昌. They were not
  available online, and Kunen is cited above only through Paulson. My
  recollection is that all four English books define rank as an ordinal and
  call L_α a level or a stage of the hierarchy; treat this as unverified.

### Collisions if stage became rank

1. **The same sentence would use rank twice for two different objects.**
   L.Ordinal.Stages:246, lemma `rank-Lset`: "Every element `x` of the stage
   `Lset α` has `rank x ∈ᵗ α`". It would become "every element of the rank
   `Lset α` has rank in `α`". The same shape occurs in L.Ordinal.Stages:244 and
   L.GCH.SkolemHull:2991 (`∅∈λ`). This lemma is the bridge that relates the two
   notions, so it cannot be avoided by rewording.
2. **Literature inversion.** In the L literature, rank (L-rank, L-階数，ρ) is
   the ordinal that the book calls the birth stage, and V_α is "the sets of rank
   below α". Calling the set `Lset α` a rank would make "the rank of x" and "the
   rank in which x appears" denote different objects, and the second would
   contradict ja Wikipedia's L-階数.
3. **The type of the object changes.** A stage is a set. `rank x` and
   `stage x hx` are ordinals. Readers already need the stage / stage index
   distinction (the glossary recaps stress it); the word "rank" sits on the
   index side of that line.
4. **Code would diverge from prose.** Agda names stay unless the owner asks:
   `Lset`, `stage`, `stage-mem`, `rank`, `rank-Lset`, and the modules L.Stage,
   L.Ordinal.Stages, L.Choice.StageOrders, L.Choice.FiniteStageOrders and
   L.Choice.LimitStageOrder. Prose saying "rank" for `Lset α` next to a function
   `rank` that returns an ordinal would be the worst mismatch in the book.
5. **A third sense.** L.Choice.FiniteStageOrders already uses rank (秩 / ランク)
   for the position count of a table entry (10 en uses).
6. **English or zh/ja only.** English *stage* is the standard word and has no
   collision in English, so the motive (the zh collision with sheaf) does not
   apply to en or ja. Changing only zh to 秩 makes zh say "rank" where en and ja
   say stage, and places the stage and the von Neumann rank on the same zh
   word in the 5 chapters listed above.

### Options

1. **(c) zh 阶段** (D1 option 1, unchanged). Consequence: about 1861 zh spans in
   52 chapters, 14 zh catalog titles plus the part label and 3 route strings, 9
   glossary entries (zh field) and 11 zh recaps; en and ja unchanged; no Agda
   renaming.
2. **(d) Keep 层 with explicit markers.** Consequence: no changes; the zh
   stage/sheaf collision stays, managed by markers.
3. **(b) zh only 秩 for stage.** Consequence: the same zh scope as (c), plus the
   von Neumann rank (105 zh spans in 5 chapters) and the entry rank (11) need a
   new zh word (for example 阶，which collides with 一阶 / 高阶)；zh diverges
   from en and ja.
4. **(a) rank in all three languages.** Consequence: about 1900 en, 1861 zh and
   2100 ja spans in about 60 chapters; 14 catalog titles in each language plus the
   part label "Constructible stages and the axioms" and its translations; 9
   glossary entries renamed in all languages (stage index becomes "rank index",
   birth stage "birth rank" and so on); the existing von Neumann rank needs a
   new name in all three languages; Agda module and function names (`L.Stage`,
   `stage`, `StageOrders`) then contradict the prose, unless the owner also
   orders a code rename.

A better option was not found. 层次 already occurs 4 times as a generic word and reads as「level」；级 and 阶 collide as shown in D1.

**Recommendation: (c), zh 阶段，with rank kept for the ordinal.** Rank means an
ordinal assigned to a set in every source found (von Neumann rank, L-rank ρ(x)
= the book's birth stage), and never the set L_α. Unifying stage with rank
would make the central lemma `rank-Lset` self-contradictory in prose and
would invert the standard L-rank. Consider instead:

- an advisory, or reader, glossary entry `rank` (zh 秩，ja per F10) with
  `introduced_in` L.Rank, whose note says that the L-rank of the literature is
  the book's birth stage;
- the stage recaps saying that L_α is not a rank, and that its index is close
  to the L-rank.

**F10 (new consistency fix).** ja rank is split between ランク (89) and 階数 (27).
ja Wikipedia uses 階数 (rank) and L-階数 (L-rank); the book's L.Rank title
uses ランク. Unify to one word：階数 (attested; about 89 spans in 5 chapters plus
the L.Rank catalog title) or ランク (27 spans in 2 chapters). This is a small
owner choice; the recommendation is 階数，because it matches the ja L-rank
literature that the glossary note would cite.

## Owner decisions (2026-10-11)

- D1: keep 层 for *stage* in zh. Neither 阶段 nor rank. Explicit `term-ref #stage` links keep disambiguating it from *sheaf*.
- D2: take the recommendation. Use 定义域 / 定義域 for the domains of recursions and functions, make the en `domain` entry explicit, and record the distinction in the glossary.
- D3: keep ja 前者 for predecessor, rewrite the 13 ambiguous sentences, and add a style rule.
- D4: split by sense. Use 証人 for existential witnesses and keep 証拠 for Lévy-class certificate data.
- D5 to D11: take every recommendation.
  - D5: ja バンドル
  - D6: zh 数码 and ja 数項
  - D7: ja 提示
  - D8: ja 一覧
  - D9: zh 次序数据
  - D10: keep the short forms 基础 / 基礎
  - D11: ja title 部分式について閉じていること
- D12: register in three tiers, as recommended.
- D13: upgrade all 15 entries to reader terms, with the recommended matching modes.
- D14: take the recommendation.
- F1 to F9: apply all of them.
- F10: unify ja rank on 階数.
- Since D1 keeps the zh rendering of stage, the proposed `rank` glossary entry is optional. Add it with the note that the literature's L-rank is the book's birth stage, because it does not depend on D1.
