# Automatic phrases for explicit glossary terms (2026-10-11)

Read-only research. Only this file was written. It proposes `auto_phrases_<lang>`
lists for every reader term whose bare form is explicit in at least one language,
reports the measured collisions, and lists the few automatic mislinks found in the
other direction.

## 1. Method

- **Snapshot.** Counts were taken on 2026-10-11 in the `research/resizing`
  worktree, with uncommitted edits by the terminology agent in 64 chapters,
  `site/glossary.toml`, `site/reading-catalog.json` and `site/STYLE-i18n.md`.
  The glossary already contains the D2, D13 and D14 entries (`domain` with
  `auto_languages = ["zh", "ja"]`, `predecessor`, `closure`, `univalence`,
  `presentation`, `canonical-name`, `rank`, `tag` and the other new reader terms),
  and the F3 and F7 rewrites are already visible in the chapters. Recount before
  applying anything.
- **Corpus.** Every `src/**/*.lagda.md`, in catalog order. For each language
  only the lines inside that language's group are kept, outside code fences. The
  Outcrop `build_protected` mask removes inline code, Agda attributes, link
  targets, URLs, math and HTML; chapter titles (`#` lines) and gloss markers are
  masked as well. A `term-ref` or `term-intro` marker is flattened to its label,
  so a phrase such as `下一[层]{.term-ref #stage}` is still found and counted
  as "marked".
- **Matcher.** The scan uses a copy of the in-progress Outcrop
  `core/term_matching.py` (`TermMatcher`): one alternation per language,
  leftmost match first and, at one position, longest first; English at word
  boundaries and case-insensitive. A matched span is consumed, so nothing
  shorter or later inside it can link. Text inside a marker is not scanned.
  Each proposal is simulated against the current glossary, and the difference
  in links is counted.
- **Columns.** *new* = unmarked occurrences that would gain a link; *marked* =
  occurrences that already carry a marker for the term (usually on the bare
  form only, so the marker could be widened or removed); *displaced* = links of
  another entry that the phrase would take over; *prereq* = new bare uses in a
  chapter whose prerequisite closure lacks the term's `introduced_in` chapter
  (or before the `term-intro` in that chapter). `Origin` is a preview node and
  is exempt, as in `check-term-introductions.py`.
- **Not run.** No Agda and no site build. The Outcrop lint does not yet read
  `auto_phrases_*`, so the prerequisite figures are the simulation's.

## 2. Recommended phrases

Tier A has no measured collision. Rows marked † need one small fix listed in
the notes. Tier B (section 4.3) needs an owner decision.

| Term | Lang | Phrases (tier A) | New | Marked |
| --- | --- | --- | --- | --- |
| `sheaf` | zh | `双重否定层`, `¬¬-层`, `层逻辑`, `层的逻辑`, `层性质` | 3 | 18 |
| `sheaf` | en | double-negation sheaf(s), ¬¬-sheaf(s), sheaf logic †, logic of sheaves, sheaf condition, sheaf property | 25 | 1 |
| `stage` | en | answering stage(s), constructible stage(s), next stage, least stage, earliest stage, common stage † | 111 | 0 |
| `stage` | zh | `应答层`, `可构造层` | 0 | 29 |
| `stage` | ja | `応答段階`, `構成可能段階`, `次の段階`, `最小の段階`, `共通の段階` † | 95 | 0 |
| `stage-index` | en, ja | least stage index, least stage indices; `最小の段階の添字` (guards `least stage` / `最小の段階`) | 1 / 4 | 0 / 1 |
| `hierarchy` | en | ambient hierarchy | 13 | 0 |
| `hierarchy` | zh | `外围层级`, `环境层级` (drift, see section 7) | 8 | 5 |
| `proposition` | en | membership proposition(s), small proposition(s), underlying proposition(s), empty proposition | 48 | 0 |
| `proposition` | zh | `成员关系命题`, `小命题`, `底层命题`, `空命题` | 43 | 0 |
| `proposition` | ja | `帰属命題`, `帰属の命題`, `小さな命題`, `基礎命題` | 39 | 0 |
| `class` | en | transitive class, constructible class | 21 | 0 |
| `class` | zh, ja | `传递类`; `推移的クラス` | 19 / 18 | 0 |
| `variable-environment` | en | one-entry environment, canonical environment, projected environment, empty environment, extended environment †, parameter environment | 157 | 0 |
| `variable-environment` | zh | `单条目环境`, `典范环境`, `空环境`, `非空环境`, `参数环境` | 68 | 0 |
| `variable-environment` | ja | `一項目の環境`, `正準環境`, `正準な環境`, `空の環境`, `パラメータ環境` | 63 | 0 |
| `substitution` | en | identity substitution, weakening substitution, lifted substitution | 8 | 0 |
| `substitution` | zh, ja | `恒等代入`, `提升后的代入`, `提升后代入`; `恒等代入`, `持ち上げた代入` | 7 / 7 | 0 |
| `predecessor` | ja | `前者たち`, `各前者`, `すべての前者` | 29 | 1 |
| `closure` | en | subformula closure | 12 | 1 |
| `presentation` | en | small presentation(s), canonical presentation(s) | 44 | 0 |
| `presentation` | zh | `小呈现`, `典范呈现` | 42 | 0 |
| `presentation` | ja | `小さな提示`, `正準な提示`, `標準的な提示` | 43 | 0 |
| `canonical-name` | en | least name(s), canonical name(s) | 77 | 0 |
| `canonical-name` | zh, ja | `最小名字`, `典范名字`; `最小の名前` | 92 / 90 | 0 |
| `object-sentence` | ja | `一階の文` (optional) | 1 | 0 |

: Tier A phrases; counts are occurrences in the snapshot

Totals for tier A: about 520 new links in English, 282 in Chinese and 389 in
Japanese, and 52 Chinese occurrences whose bare-form marker could be widened to
the phrase. Tier B adds 39 new Chinese links and covers 356 existing `#stage`
markers.

Notes to the † rows:

- `sheaf logic`: two new uses in FOL.Hyperdoctrine (:275, :415), which does not
  reach Base.DoubleNegationSheaf. Mark them `[sheaf logic]{.term-ref #sheaf}`
  (a reference may show a phrase label), as zh and ja already mark `层逻辑` /
  `層の論理` there.
- `common stage` / `共通の段階`: one generic use each in
  FOL.Manipulation.ConstantBounding (en :30 "certificates written against
  different stages are brought to a common stage"; ja :44), before any L
  chapter. Reword that sentence or add `auto_exclude_en = ["brought to a common
  stage"]` and the ja equivalent; otherwise drop the phrase.
- `extended environment`: one use in FOL.ZFStructure:394, which does not reach
  FOL.Semantics. Mark it.
- Plural English phrases must contain an audited form. `variable-environment`
  has no `forms_en`, so "one-entry environments" (1 use) is rejected by the new
  schema check until `forms_en = ["environments"]` is added. The other plurals
  are covered by existing `forms_en`.

## 3. Hazards measured for every candidate

1. **Leftmost wins over longest.** A phrase that starts earlier than an
   automatic term consumes the overlap. Measured cases:
   - `host propositions` / `宿主命题` / `宿主的命题` / `ホストの命题` take the
     `host-environment` link in 20 places (FOL.Hyperdoctrine, FOL.ZFStructure,
     FOL.Semantics). Rejected.
   - `投影后环境` (11), `投影后的环境` (4) and `射影後の環境` (4) take the
     `projection` link. Owner decision (section 8); the English "projected
     environment" has no such conflict and is in tier A.
   - `least stage` takes `stage index` in "the least stage index"
     (L.GCH.HullCounting:2809), and `最小の段階` takes `段階の添字` in 4 places
     (L.Recursion:155, L.GCH.HullCounting:2821, L.GCH.StageInjection:534,
     L.GCH.BoundedSubset:150). Fix: give `stage-index` the phrases "least stage
     index", "least stage indices" and `最小の段階の添字`, which then win at the
     same position. Simulated: no displacement remains.
2. **Chinese phrases ending in `层`.** Any such phrase is followed in some
   sentences by `层化…`, `层级`, `层索引` or `层谱`, and then it takes the first
   character of that word. Measured: `同一个层化存在量化` (L.Choice.FiniteStageOrders:535),
   `这一层化存在量化` (L.Choice.NameComparisonAdequacy:21), three `每个层化存在量化`,
   `每个层索引` (L.Axioms.Power:190), `每个层外部分` and `每个层内部分`
   (Base.Resizing:773), and `最小层索引` (L.GCH.HullCounting:2815). Every
   zh phrase proposed here was checked for a following `化`, `级`, `谱`, `次`,
   `面` or `索`; tier A has none, and tier B needs the `stage-index` phrase
   `最小层索引`.
3. **Chapter-order prerequisites.** A phrase is a bare automatic use, so the
   lint will require the term's introduction chapter. Only the four uses in
   the † notes fail.
4. **Phrase versus separate term.** `层宇宙` is the zh form of
   `universe-of-sheaves`, so it cannot be a `sheaf` phrase (the new schema check
   rejects it). Section 5.1 proposes making that entry automatic instead.
   `可构造层` is consumed inside `可构造层级` (25 occurrences, correct); it gains
   no link now but lets authors drop the 11 `可构造[层]{.term-ref #stage}` markers.

## 4. Term by term

### 4.1 sheaf (explicit in en and zh)

- **zh phrases.** `双重否定层` (4 marked, 1 new in Origin), `层逻辑` (7 marked),
  `层的逻辑` (6 marked, 1 new: V.CantorBernstein:45 heading), `层性质` (1 marked,
  1 new: L.GCH.HullCounting:643), `¬¬-层` (0 now; the glossary note prescribes
  it). Rejected: `层族` (5 of 10 occurrences are `#stage`, as in
  L.Coding.NumeralBound:153 `把[层]族实例化为 Lset`), `层性` (1 use, covered by
  `层性质`), `层条件` (0).
- **Bare zh 层 is not a candidate.** Besides stage and sheaf it means layer:
  `内层` 163 and `外层` 139 (inner and outer structure, environment, witness,
  quantifier; FOL.Absoluteness, L.Choice.*), `底层` 312, `层面` 27, and
  `各层` for the layers of a nested statement (L.Choice.InternalWellOrder:273).
- **English.** Bare "sheaf" has no other sense in the book: of 1683 unmarked
  uses, about 1420 are inside "sheaf existential(s)" (automatic already), and
  all 264 others
  (including "sheaf of members", "sheaf logic", "sheaf condition") mean the
  sheaf. Making en automatic (`auto_languages = ["en", "ja"]`) adds 360 links.
  Cost: 10 prerequisite failures, 7 in Base.DoubleNegationSheaf before the en
  `term-intro` at :364 (:19 five times, :98, the heading at :360) and 3 in
  FOL.Hyperdoctrine (:23, :275, :415). This reverses part of the 2026-10-06
  ruling, so it is an owner decision; the en phrases in section 2 are the
  fallback.

### 4.2 stage (explicit in all languages)

- **English.** Fixed phrases with no collision: "answering stage(s)" (18, the
  `pickStage` notion of L.ExistentialReflection), "constructible stage(s)" (11),
  "next stage" (35), "least stage" (25), "earliest stage" (8), "common stage"
  (14, one † use). Bare "stage" collides in FOL.ZFStructure:45 ("At this stage
  the field is just a binary relation"), FOL.LevyHierarchy:119 ("At this stage
  the check simply mirrors"), FOL.ZFModel:43 ("develops that road in stages")
  and 8 generic uses in FOL.Manipulation.ConstantBounding, so it stays explicit.
- **Chinese.** Tier A: `应答层` (18 marked) and `可构造层` (11 marked, see
  section 3). The other fixed stage compounds (`诞生层`, `极限层`, `有限层`,
  `后继层`, `充分层`, `层索引`, `首现层`) are already terms.
- **Japanese.** `応答段階` (18), `構成可能段階` (7), `次の段階` (42), `最小の段階`
  (13 after the `stage-index` guard), `共通の段階` (15, one †); all 95 new
  uses read as L_α. Bare `段階` is not a candidate: it also means a step or a
  phase inside L chapters, as in `帰納段階` (34 uses in 14 chapters),
  `帰納法の各段階を集める。最初の段階は…` (L.Coding.CodeConstructibility:593) and
  `最後の段階では` (L.Coding.SatisfactionBridge:985). Rejected for the same
  reason: `最初の段階`, `この段階`, `各段階`, `ある段階`.

### 4.3 stage, tier B: Chinese determiner phrases (owner decision)

The zh text marks `#stage` 1305 times, mostly on a bare `层` after a determiner.
Whole-phrase links would cover the determiner (`该层`, not `该[层]`). They are
listed separately because they are anaphoric rather than fixed compounds.

| Phrase | Marked | New | Collisions |
| --- | --- | --- | --- |
| `该层` | 211 | 26 | V.Presentation:749 `该层由 isSheaf⟪⟫ 提供`is `#sheaf`; `该层级` and `该层索引` occur once each (marked) |
| `下一层` | 44 | 0 | none |
| `某一层` / `某个层` | 17 / 16 | 5 / 1 | none |
| `最早层` / `最早的层` / `更早的层` | 12 / 6 / 9 | 0 / 1 / 0 | none |
| `每一层` | 11 | 0 | none |
| `最小层` / `最小的层` | 9 / 3 | 4 / 1 | needs the `stage-index` phrase `最小层索引` |
| `同一层` / `共同的层` / `前一层` | 8 / 5 / 4 | 0 | none |

: Tier B zh phrases for stage

Rejected determiner phrases, with the collision:

- `各层`: L.Choice.InternalWellOrder:273 `从内向外给它的各层命名`, :486, :997
  (layers of a nested statement).
- `这一层`: L.InjectionComposition:1380 `所以在这一层，复合律只需要一行`("at this
  level"), L.Coding.Injection:213, and `这一层化存在量化` (section 3).
- `同一个层`: `同一个层化存在量化` (section 3); 4 other uses are correct.
- `每个层`: Base.Resizing:773 `每个层外部分都是不可反驳的`and `每个层内部分`
  (the parts of a proposition inside and outside the sheaves), `每个层索引`
  (L.Axioms.Power:190) and three `每个层化存在量化`.

If tier B is accepted, `该层` should go with the risk noted: an unmarked
`该层级` or `该层索引` written later would be linked as a stage.

### 4.4 hierarchy (explicit in en and zh)

- **Phrases.** "ambient hierarchy" (13, all `V♯`); zh `外围层级` (5 marked, 3
  new) and `环境层级` (5 new). ja `周囲の階層` is already linked through the
  automatic `階層`.
- **Bare English** collides: Base.Prelude:991 ("a hierarchy that measures how
  many such levels", the homotopy levels), FOL.LevyHierarchy:217 and :257 (the
  Lévy hierarchy), and "Lévy-hierarchy witness" in
  FOL.Manipulation.ConstantBounding:56, where the hyphen lets bare "hierarchy"
  match.
- **Bare Chinese** `层级` would add 105 links with one collision:
  L.GCH.CardinalSquareLaw:726 `提升到层级 ℓ-suc ℓ 的空类型`, which is a universe
  level and should read `等级` under the 2026-10-08 ruling anyway. After that
  fix, zh could join ja as automatic (owner decision; the current note keeps zh
  explicit on purpose).

### 4.5 proposition (explicit in all languages)

- **Phrases** naming an instance: membership proposition (21, zh
  `成员关系命题` 27, ja `帰属命題` 6 + `帰属の命題` 15), small proposition (12,
  `小命题` 11, `小さな命題` 12), underlying proposition (11, `底层命题` 1,
  `基礎命題` 6), empty proposition (4, `空命题` 4).
- **Rejected:** host propositions / `宿主命题` / `ホストの命題` (section 3);
  `命题宇宙`, `命题族`, `命题值` (they name a universe, a family or a value, not a
  proposition).
- **Bare form, measured again.** With the longer automatic terms (`零化命题`,
  `命题截断`, `命题降级`, `不可反驳命题`, `稳定命题` and their ja counterparts)
  consuming their spans, the 2026-09-12 collision share no longer holds:
  - en: 807 new links, no compound collision (the word boundary excludes
    "propositional"); 2 prerequisite failures before the intro
    (Base.Prelude:76, :150).
  - zh: 967 new; different concepts `逆命题` 9, `全称命题` 4, `存在命题` 3,
    `命题联结词` 7 (23, 2.4%); compounds whose head is not the proposition
    `命题性` 22, `命题宇宙` 18, `命题族` 12, `命题值` 7, `命题外延` 3 (62, 6.4%).
  - ja: 918 new; `命題性` 22, `命題の宇宙` 14, `命題の族` 13, `命題値` 9, `命題的` 11.
  English could become automatic now; zh and ja would need `auto_exclude_*`
  for the 23 clear collisions and a decision on the compounds. Owner decision.

### 4.6 class (explicit in all languages)

- **Phrases:** transitive class (18), `传递类` (19), `推移的クラス` (18);
  constructible class (3, en only).
- **Bare en and ja** collide with the complexity classes of the Lévy hierarchy:
  FOL.LevyHierarchy:22 "its own complexity class", FOL.Absoluteness:52 "the
  inductive class of formulas", "the class Δ₀" (FOL.ZFModel:313, V.Model:379),
  ja `複雑さのクラス`, `Δ₀ クラス` (about 10 uses per language). zh `类` is
  inside `类型` everywhere.

### 4.7 variable-environment (explicit in all languages)

- **Phrases:** see section 2. All 288 new uses denote a variable environment.
  `非空环境` (L.Coding.Expressions:97) is added because otherwise `空环境`
  would link inside it.
- **Owner decision:** "coded environment" (12) names a set that codes an
  environment, not an environment; not proposed. `投影后环境` / `射影後の環境`
  see section 3.
- **Bare form** is not viable: 31 to 37 prerequisite failures per language and
  the host sense in Base.Prelude.

### 4.8 Small entries: universe-of-sheaves, definite-description, reindexing, mere-existence, weakening

For these the bare form itself has no or almost no collision, so a phrase
would not help; making the entry automatic would. All are owner decisions,
because the entries were registered explicit on purpose.

| Entry | Lang | New | Collisions | Prerequisite failures |
| --- | --- | --- | --- | --- |
| `universe-of-sheaves` | en, zh, ja | 3 each | none | none |
| `definite-description` | en, zh, ja | 6, 6, 9 | none | 1 each: the heading `## Definite description`precedes the intro (Base.DoubleNegationSheaf:1032) |
| `reindexing` | en, zh, ja | 21, 24, 25 | none | 2 each: FOL.Hyperdoctrine:419, :445 precede the intro at :536 |
| `mere-existence` | en, ja | 9, 10 | none | none |
| `mere-existence` | zh | 83 | Base.Prelude:1266 `仅仅存在两个方向的函数还不够`(also before the intro) | 1 |
| `weakening` | zh | 18 | none | none |
| `weakening` | ja | 16 | V.CantorBernstein:682 `この弱化は不可逆である` | none |
| `weakening` | en | 12 | Base.Resizing:1079, FOL.Manipulation.ConstantBounding:26, V.CantorBernstein:678 | 2 |

: Entries whose bare form could be automatic

Suggested exclusions if accepted: `auto_exclude_zh = ["仅仅存在两个方向的函数"]` for
`mere-existence`, `auto_exclude_ja = ["この弱化は不可逆"]` for `weakening`.
English `weakening` stays explicit.

### 4.9 substitution (explicit in all languages)

- **Phrases:** identity substitution (2), weakening substitution (1), lifted
  substitution (5); zh `恒等代入` (2), `提升后的代入` (4), `提升后代入` (1); ja
  `恒等代入` (2), `持ち上げた代入` (5).
- **Owner decision:** substitution lemma / `代入引理` / `代入補題` (7 each)
  names a lemma, not a substitution; the schema accepts it, but the recap would
  describe the wrong object.
- **Bare zh and ja** `代入` is also the verb "substitute, rewrite along an
  equation": L.GCH.AdequateStages:608 `沿等式代入就得到结论`, L.GCH.OrderType:2468,
  L.GCH.StageCountingTools:1265, L.GCH.CondensationTransfer:668, and
  FOL.Manipulation.ParameterAbstraction:280 (about 6 per language). Stays
  explicit.

### 4.10 Entries with no useful phrase

- `object-sentence` (ja `文`): only about 13 Japanese uses denote a sentence,
  matching zh `句子` 13 (L.GCH.CondensationTransfer 8, FOL.ZFModel 2); everything else is `構文`,
  `本文`, `文字`, `文献`. Only `一階の文` (1) qualifies. Mark the rest.
- `first-appearance-stage`: ja `水準` collides with the generic "level" in 11
  places outside the two owning chapters, for example
  FOL.Manipulation.ConstantMapping:127 `構文の水準に属する法則`, the heading
  `## 意味の水準`(FOL.Manipulation.Relabelling:71) and L.InjectionComposition:1382
  `この水準では`. English "first-appearance stage(s)" has no collision: 117
  new links, 4 prerequisite failures (uses before the intro at
  L.Choice.FiniteStageOrders:2614). Owner decision: add `en` to
  `auto_languages`.
- `domain` (en explicit after D2): the structure sense occurs about 11 times
  (Base.Prelude 6, Relativization 2, Relabelling 1, SatisfactionBridge 1,
  Assembly 1), always as "a domain" or "the domain"; no fixed phrase exists
  ("domain of a structure", "domain of discourse": 0; "empty domain" means an
  empty constant domain). Mark those uses.
- `predecessor` (ja `前者` explicit): the three phrases in section 2 are free
  of the "the former" sense in all 29 new uses. `その前者` (9) is not proposed:
  it reads as "that predecessor" in L.Mostowski but is the anaphora pattern
  that D3 rewrites.
- `closure` (en explicit): only "subformula closure" (13) denotes the closure
  object as a fixed phrase. Bare "closure" mostly means closedness ("closure
  clause", "closure property", "closure under", "Closure under g ∘ f").
- `univalence` (ja `一価性` explicit): 48 of 52 uses mean single-valuedness of a
  graph (L.Coding.Model, L.GCH.FiniteSequenceCoding and others); the 4
  univalence uses in Base.DoubleNegationSheaf and Base.InternalLEM are marked.
  `一価性公理` does not occur.
- `rank` (explicit): no fixed phrase. Bare "rank" / `秩` / `階数` collides only
  in L.Choice.FiniteStageOrders (10 en, 11 zh, 11 ja), where it is the
  position count of a table entry. If that chapter renamed its notion, the
  entry could become automatic (105 / 113 / 114 links).
- `canonical-name`: "least name(s)" / `最小名字` / `最小の名前` (74 / 89 / 90)
  are the canonical least names of L.Choice; bare name / `名字` / `名前` stays
  explicit because most uses are Agda names.
- `structure-isomorphism`: 7 uses per language, 3 marked. Its audited forms
  include bare `isomorphism` / `同构` / `同型`, which are automatic forms of
  `type-isomorphism`, so neither automatic matching nor a phrase that only
  repeats the full name is available. Leave explicit.
- `tag` is now automatic in all languages; no phrase needed.

## 5. Related glossary changes

1. `universe-of-sheaves`: automatic in all languages (section 4.8), instead of
   a `sheaf` phrase `层宇宙`.
2. `stage-index`:
   `auto_phrases_en = ["least stage index", "least stage indices"]`,
   `auto_phrases_ja = ["最小の段階の添字"]`, and with tier B
   `auto_phrases_zh = ["最小层索引"]`.
3. `variable-environment`: `forms_en = ["environments"]`.

## 6. Reverse direction: automatic links that are wrong

Probed by aggregating every current automatic link by its neighbouring
characters, then reading the unusual compounds. This is a targeted audit, not
an exhaustive one.

- **zh `arity` (`元数`) inside `三元数据`.** L.Choice.FiniteStageOrders:400
  `局部函数 step 对这个三元数据作此重定位`. Add `auto_exclude_zh = ["元数据"]`.
- **ja `sheaf` (`層`) in the layer sense.** Four uses survived the 2026-10-08
  rewrite: L.Choice.InternalWellOrder:488 `それらが各層の順に満たす節`, :938
  `証人の組をもう一層延ばす`, :999 `射影が各層の節を順に選び出す`, and
  L.Coding.CodeDomainAdequacy:3327 `等式は三層で組み立てられる`. Rewrite them with
  `段` / `重` as in that ruling, or add
  `auto_exclude_ja = ["各層の", "もう一層", "三層で"]`. (`各層化存在量化` in L.Coding.Environment:1214 is correct: the
  longer `層化存在量化` wins.)
- Checked and found correct: en "context" after this/same, en "field",
  "witness" (including the verb "witnesses that"), "host", "gluing",
  "accessibility"; ja `台` in kanji contexts (`台上`, `台全体`); zh `语境` and ja
  `文脈` after demonstratives; zh `闭包` and ja `閉包` (no closedness use is left
  after F7).

## 7. Drift found while counting

| Concept | Variants | Suggestion |
| --- | --- | --- |
| ambient hierarchy | zh `外围层级` 8, `环境层级` 5 | one form; `环境层级` also reads as "environment hierarchy" |
| canonical environment | ja `正準環境` 15, `正準な環境` 2 | one form |
| canonical presentation | ja `正準な提示` 17, `標準的な提示` 3 | one form |
| membership proposition | ja `帰属の命題` 15, `帰属命題` 6 | one form |
| host proposition | zh `宿主的命题` 5, `宿主命题` 2 | one form |
| projected environment | zh `投影后环境` 11, `投影后的环境` 4 | one form |
| lifted substitution | zh `提升后的代入` 4, `提升后代入` 1 | one form |
| extended environment | en 79; zh `扩张后的环境` about 50, `扩张的环境` 16, `扩张环境` 6, `扩展的环境` 5, `扩展环境` 4 | normalize zh and ja before adding phrases |

: Rendering drift noticed in phrase candidates

The phrase lists in section 2 include both variants where they exist, so they
work before or after a normalization; drop the losing variant afterwards.

## 8. Items for the owner

1. Accept tier A (section 2), with the four † fixes.
2. Tier B zh determiner phrases for `stage` (section 4.3): accept all, accept
   all but `该层`, or none.
3. `sheaf`: make English automatic (360 links, 10 prerequisite fixes) or keep
   the English phrases only.
4. Make `universe-of-sheaves`, `definite-description`, `reindexing`,
   `mere-existence` (with one zh exclusion) and zh/ja `weakening` (one ja
   exclusion) automatic.
5. `first-appearance-stage`: add `en` to `auto_languages`.
6. `proposition`: make English automatic now (807 links); decide whether zh
   and ja follow with exclusions.
7. `hierarchy`: make zh automatic after fixing L.GCH.CardinalSquareLaw:726.
8. `projected environment` in zh and ja (`投影后环境`, `射影後の環境`): accept the
   loss of the `projection` link or leave unlinked.
9. `substitution lemma` / `代入引理` / `代入補題` as `substitution` phrases.
10. `rank`: rename the table-entry rank of L.Choice.FiniteStageOrders, or keep
    the entry explicit.

## 9. TOML for tier A

```toml
# sheaf
auto_phrases_en = ["double-negation sheaf", "double-negation sheaves", "¬¬-sheaf", "¬¬-sheaves", "sheaf logic", "logic of sheaves", "sheaf condition", "sheaf property"]
auto_phrases_zh = ["双重否定层", "¬¬-层", "层逻辑", "层的逻辑", "层性质"]
# stage
auto_phrases_en = ["answering stage", "answering stages", "constructible stage", "constructible stages", "next stage", "least stage", "earliest stage", "common stage"]
auto_phrases_zh = ["应答层", "可构造层"]
auto_phrases_ja = ["応答段階", "構成可能段階", "次の段階", "最小の段階", "共通の段階"]
# stage-index
auto_phrases_en = ["least stage index", "least stage indices"]
auto_phrases_ja = ["最小の段階の添字"]
# hierarchy
auto_phrases_en = ["ambient hierarchy"]
auto_phrases_zh = ["外围层级", "环境层级"]
# proposition
auto_phrases_en = ["membership proposition", "membership propositions", "small proposition", "small propositions", "underlying proposition", "underlying propositions", "empty proposition"]
auto_phrases_zh = ["成员关系命题", "小命题", "底层命题", "空命题"]
auto_phrases_ja = ["帰属命題", "帰属の命題", "小さな命題", "基礎命題"]
# class
auto_phrases_en = ["transitive class", "constructible class"]
auto_phrases_zh = ["传递类"]
auto_phrases_ja = ["推移的クラス"]
# variable-environment (plus forms_en = ["environments"])
auto_phrases_en = ["one-entry environment", "canonical environment", "projected environment", "empty environment", "extended environment", "parameter environment"]
auto_phrases_zh = ["单条目环境", "典范环境", "空环境", "非空环境", "参数环境"]
auto_phrases_ja = ["一項目の環境", "正準環境", "正準な環境", "空の環境", "パラメータ環境"]
# substitution
auto_phrases_en = ["identity substitution", "weakening substitution", "lifted substitution"]
auto_phrases_zh = ["恒等代入", "提升后的代入", "提升后代入"]
auto_phrases_ja = ["恒等代入", "持ち上げた代入"]
# predecessor
auto_phrases_ja = ["前者たち", "各前者", "すべての前者"]
# closure
auto_phrases_en = ["subformula closure"]
# presentation
auto_phrases_en = ["small presentation", "small presentations", "canonical presentation", "canonical presentations"]
auto_phrases_zh = ["小呈现", "典范呈现"]
auto_phrases_ja = ["小さな提示", "正準な提示", "標準的な提示"]
# canonical-name
auto_phrases_en = ["least name", "least names", "canonical name", "canonical names"]
auto_phrases_zh = ["最小名字", "典范名字"]
auto_phrases_ja = ["最小の名前"]
# tier B, only if accepted (stage, zh; stage-index, zh)
# auto_phrases_zh = ["下一层", "该层", "同一层", "最早层", "最早的层", "更早的层", "每一层", "某一层", "某个层", "前一层", "最小层", "最小的层", "共同的层"]
# auto_phrases_zh = ["最小层索引"]
```

Scripts and raw outputs (not in Git) are in the session scratchpad,
`autophrase-scan/`: `corpus.py` (extraction), `evaluate.py` (simulation),
`tm_snapshot.py` (copy of the matcher), `final.json` / `final.out` (tier A and
B), `bare/*.txt` (bare-form simulations).

## 10. Applied (2026-10-11, after the owner's approval)

Applied on top of commit 9ae74ef5 (Outcrop 1a448b3), with the committed
Outcrop matcher. Only `site/glossary.toml`, prose in 18 chapters and this
section changed. In every changed chapter the concatenated Agda fence lines are
identical to HEAD.

### Glossary

- Tier A phrases of section 9 for `sheaf`, `stage`, `stage-index`,
  `hierarchy`, `proposition`, `class`, `variable-environment`, `substitution`,
  `predecessor`, `closure`, `presentation`, `canonical-name` and
  `object-sentence`, plus the tier B zh `stage` phrases and the guard
  `最小层索引`.
- Also registered: `投影后环境`, `投影后的环境`, `射影後の環境`
  (`variable-environment`, taking over the `projection` link there);
  "substitution lemma", `代入引理`, `代入補題` (`substitution`); `二重否定層`
  (`sheaf`, so that the three languages link the whole phrase). `代换引理` does
  not occur in the book and would not contain the form `代入`, so it was not
  added.
- `variable-environment`: `forms_en = ["environments"]`.
- Automatic matching: `sheaf` en (`auto_languages = ["en", "ja"]`),
  `proposition` en (`auto_languages = ["en"]`), `hierarchy` zh
  (`["zh", "ja"]`), `first-appearance-stage` en (`["en", "zh"]`), `weakening`
  zh and ja with `auto_exclude_ja = ["この弱化は不可逆"]`, and in all languages
  `universe-of-sheaves`, `definite-description`, `reindexing`, `mere-existence`
  (with `auto_exclude_zh = ["仅仅存在两个方向的函数"]`) and `rank` (with
  `auto_exclude_ja = ["段階数"]`, the number of steps in
  L.GCH.FiniteSequenceCoding:632). The notes of the changed entries record the
  ruling.
- Reverse fix: `arity` `auto_exclude_zh = ["元数据"]`.

### Prose

- Introduction order, with explicit `term-ref` markers: Base.DoubleNegationSheaf
  (en sheaf, 7 uses before the definition, including the heading
  `## Sheaves`; the `## Definite description` heading in all three
  languages), Base.Prelude (en propositions, 2), FOL.Hyperdoctrine (en sheaves
  and sheaf logic, 3; substitution lemma in all three languages, 1 each;
  reindexing in all three languages, 2 each), FOL.ZFStructure:394 (extended
  environment), L.Choice.FiniteStageOrders:2549 (en first-appearance stage, 4).
- FOL.Manipulation.ConstantBounding: the generic "brought to a common stage"
  became "brought to a common one", and `共通の段階へ` became `共通のものへ`
  (zh keeps its explicit marker).
- L.GCH.CardinalSquareLaw:726 zh: `提升到层级` became `提升到等级` (a universe
  level).
- V.Presentation:749 zh: `该[层]由 isSheaf⟪⟫ 提供` became
  `它的层性质由 isSheaf⟪⟫ 提供`.
- ja layer uses of `層` became `段`: the four listed in section 6 and 21 more
  found after the change, in L.Choice.InternalWellOrder (the layers `Six` to
  `One` of a nested statement and their continuations, 19 in all),
  L.CantorBernstein:57 (`二つの段`), L.GCH.SatisfactionDescription:94 and
  L.GCH.HierarchyDescription:86 (`段をなして`), L.GCH.AdequateStages:282
  (`二つの段`), L.GCH.FiniteSequenceCoding:540 (`一段ずつ`) and
  L.Coding.CodeDomainAdequacy:3327 (`三段で`). Every remaining automatic ja
  `層` link was read and denotes a sheaf.
- L.Choice.FiniteStageOrders: the count of entries below a table entry, formerly
  "rank" (`秩` / `階数`), is now "height" (`高度` / `高さ`) in prose, 18 lines.
  The Agda identifiers `rank` and `rank-<` keep their names.
- Double-negation sheaves (item 6): the markers inside
  `double-negation [sheaves]`, `双重否定[层]` and `二重否定[層]` were removed,
  so the registered phrase links as a whole. This touched Origin
  (src/Origin.lagda.md lines 30, 40, 50, 60: one marker each), FOL.ZFModel:75
  and Base.InternalLEM:572.

### New automatic links

Counted with the committed `TermMatcher` over the extraction of section 1
(current prose, old versus new glossary), not with a site build: en 16507 to
18352 (+1845), zh 18780 to 19438 (+658), ja 18171 to 18719 (+548). The
largest gains are en `proposition` 805, en `sheaf` 348, en
`variable-environment` 157, en `first-appearance-stage` 113, en `stage` 110,
zh `hierarchy` 104, `rank` 95 / 102 / 102, ja `stage` 94 and `canonical-name`
77 / 92 / 90. Links taken over: zh `projection` 15 and ja 4 (the projected
environment phrases), ja `sheaf` 3 (`層の宇宙`), zh `arity` 1 (`元数据`).
