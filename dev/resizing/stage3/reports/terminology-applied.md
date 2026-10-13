# Terminology decisions applied (2026-10-11)

This report records how the owner decisions of `terminology-decisions.md`
(section "Owner decisions (2026-10-11)") were applied in the `research/resizing`
worktree, starting from HEAD 19e66544. Counts were taken on this tree with the
scratch tools named in the method section; the memo's own counts were a
snapshot of an older HEAD and were not reused.

## Scope and guarantees

- Writable files only: 66 chapters under `src/`, `site/glossary.toml`,
  `site/reading-catalog.json`, `site/STYLE-i18n.md` and this report.
  `src/Origin.lagda.md` was not touched. A scan of Origin found none of the
  renderings changed below, so Origin needs no term change.
- Prose only. A script that extracts every `agda` fence from HEAD and from the
  working file reports 66 changed chapter files and 0 changed code lines.
- Git state was not changed. No Agda process was started except by the final
  `make check`.
- An Outcrop refactor was in progress in the submodule working tree during
  this task. Every gate was therefore run with `PYTHONPATH` set to a clean
  snapshot of Outcrop HEAD (`scratchpad/outcrop-head/src`), which takes
  precedence over the editable install. The results below are against that
  snapshot, not against the submodule working tree.

## Per decision

| Item | Change | Count |
| --- | --- | --- |
| D1 | none (zh stage stays `层`) | 0 |
| D2 | zh `论域` to `定义域`, ja `論域` to `定義域` for recursion, graph and function domains (L.Recursion, L.Recursion.Graph, L.GCH.OrderType, L.GCH.ConstructibleHull, L.GCH.OmegaRecursion, L.GCH.StageCountingTools, L.Coding.CodeSet, L.Coding.EnvironmentTower), including `小定义域原理` / `小さな定義域の原理` | 82 zh, 81 ja in 8 chapters |
| D2 | glossary: `domain` gets `auto_languages = ["zh", "ja"]` (English explicit) and a rewritten note (F9); new advisory entry "domain of a function" (`定义域` / `定義域`) | 2 entries |
| D3 | the 13 ja sentences of the memo rewritten (Base.SheafAccessibility 7, L.Mostowski 6) | 13 |
| D3 | further ja anaphora where `前者` / `後者` could read as predecessor / successor, mostly case splits on `sucV` written `前者の場合` / `後者の場合` (now `第一の場合` / `第二の場合` or the named referent): V.Coding, L.Axioms.Numerals (2), L.Coding.EnvironmentTower, L.Choice.StageOrderAdequacy (2), L.Ordinal (2), L.Choice.FirstIntersectionStage, L.Coding.Environment, L.Ordinal.SquareLaw, L.GCH.HierarchyDescription, L.Choice.EarliestDisagreement, L.GCH.StageCountingTools, L.GCH.SkolemHull | 15 sentences in 12 chapters |
| D3 | style rule added to `site/STYLE-i18n.md` (after the CJK house-style paragraph) | 1 paragraph |
| D4 | ja `証拠` to `証人` for existential witnesses: L.ExistentialReflection 43, L.FormulaReflection 13, L.Coding.Model 14, L.Coding.Expressions 10, L.Coding.Closure 10, FOL.ZFModel 6, FOL.Absoluteness 1; Lévy-class and definability witnesses keep `証拠` (FOL.LevyHierarchy, FOL.Absoluteness, FOL.Manipulation.*, FOL.Hyperdoctrine, FOL.Coding); `witness` note records the split | 97 spans in 7 chapters |
| D5 | ja bundle `束` to `バンドル` (L.Hierarchy 30 including the heading, L.WellOrder.Base 8; the memo counted 4 in L.WellOrder.Base) | 38 |
| D6 | FOL.Coding numeral: zh `数字` to `数码` (11), ja `数` to `数項` (10; "as numbers" stays `数`); `numeral` note extended | 21 |
| D7 | FOL.Semantics ja `表示` to `提示`, including the section heading | 6 |
| D8 | L.Choice.FiniteStageOrders ja tally to `一覧`; the definition now reads `このような並びを一覧` (tally) `と呼ぶ`, matching zh `清单` (tally) | 22 |
| D9 | zh `序数据` to `次序数据` (L.Choice.StageOrders 29 including `序的数据`, five other chapters 1 each); `顺序数据` in L.GCH.CardinalSquareLaw (order datum `OrdIs`) left as is | 33 |
| D10 | short forms kept; `foundation` note extended to the L.Model and FOL.ZFModel lists | note only |
| D11 | L.Coding.SubformulaClosure ja H1 and catalog title / description: `部分式について閉じていること` | 3 strings |
| D12 | reader terms `small-copy`, `payload`, `tag`, `environment-tower`; advisory "least witness" (avoid zh `极小见证`), "pigeonhole principle" (avoid zh `抽屉原理`), "Hartogs ordinal"; "transversal" added to the `choice set` note | 7 entries |
| D13 | 15 entries upgraded to reader terms with ids `accessibility`, `bisimulation`, `gluing`, `eliminator`, `singleton`, `ordered-pair`, `realizer`, `trichotomy`, `predecessor` (auto en, zh; explicit ja), `witness`, `closure` (explicit en; auto zh, ja), `univalence` (auto en, zh; explicit ja), `presentation` (explicit), `numeral`, `arity` | 15 entries |
| D14 | reader term `canonical-name` (en name, explicit, L.Choice.CanonicalNames); advisory "binder" (avoid zh `约束词`) and "tally" (avoid ja `タリー`) | 3 entries |
| rank | reader term `rank` (`秩` / `階数`), explicit, introduced in L.Rank; note and recap say the literature's L-rank is the book's birth stage `birth x p` | 1 entry |

: Changes per decision

### Term introductions and references

- 21 new reader terms, each with three recaps and one `term-intro` per
  language in its `introduced_in` chapter (63 introductions). Each intro sits at
  the first bare occurrence in that language, except `gluing` (zh and ja
  introduced in the paragraph aligned with English "Gluing and separation", with
  3 earlier verb uses per language turned into forward `term-ref` markers) and
  `presentation` (introduced in the V.Hierarchy paragraph on presentations).
- Explicit `term-ref` markers were added where an automatic term is used in a
  chapter whose prerequisites do not include the introducing chapter:
  `numeral` 189 (FOL.Coding, V.Constructions, V.Coding, L.Ordinal,
  L.Ordinal.SquareLaw, L.Coding.Environment, L.Coding.Descent), `arity` 52
  (FOL.LevyHierarchy, FOL.Manipulation.ConstantMapping,
  FOL.Manipulation.ConstantOccurrences), `trichotomy` 34 (L.WellOrder.Base),
  `singleton` 3 (FOL.ZFModel), `ordered-pair` 2 (FOL.ZFStructure en,
  FOL.Coding zh), and 3 ja `univalence` references (Base.DoubleNegationSheaf,
  Base.InternalLEM).
- To keep `tag` automatic, the ordinary uses of tag outside the coding were
  reworded: zh `标签` to `标记` for the Bool labels of Base.Prelude (3), and
  "constructor tags" / "bare tag" to "constructors" / "bare flag" in
  L.WellOrder.Base (2 per language).
- Three lines of FOL.Manipulation.ConstantOccurrences had legacy bare variables
  `n` and `k`; editing them for the `arity` markers required wrapping these in
  `{.Agda}` spans.

### Consistency fixes

| Fix | Change | Count |
| --- | --- | --- |
| F1 | zh `极小` to `最小` in L.WellOrder.Base where English says least (one "minimality" kept as `极小性`); `极小见证` to `最小见证` in L.Choice.FiniteStageOrders | 36 + 2 |
| F2 | zh `表项` to `条目` in 8 chapters | 98 |
| F3 | zh `单项环境` to `单条目环境` (26); ja `単項の環境` / `一項環境` to `一項目の環境` (27) | 53 |
| F4 | zh `约束词` to `约束子` (4); the two `约束词项` (bounding term) became `作为界的词项`, so the new avoid item does not fire on them | 6 |
| F5 | L.Choice.InternalWellOrder zh `一步序` to `步进序`, ja `一歩の順序` to `ステップ順序` | 9 + 9 |
| F6 | zh `标记` to `标签` forms in L.Coding.Environment (5, one more than the memo), ja `ラベル` to `タグ` in L.Coding.SatisfactionTable, zh `小的副本` to `小副本` in L.Axioms.Power | 7 |
| F7 | ja `閉包` for closedness to `閉性` in L.Coding.CodeDomainAdequacy 40, SlotClosure 15, CodeDomain 8, Closure 7, NumeralBound 3, SatisfactionGraph 2, UniformSatisfaction 1, L.GCH.SatisfactionDescription 1, CodeSet 1; SubformulaClosure `七つの閉性条件`; L.GCH.SkolemHull heading `最小の証人について集合を閉じる` (not in the memo) | 80 |
| F8 | glossary entries `layer`, `producer`, `stage-bounded` removed; no source, script or site file referenced them (the Outcrop test fixtures use their own glossaries) | 3 entries |
| F9 | `domain` note rewritten | 1 note |
| F10 | ja `ランク` to `階数` in L.Rank (including H1), L.Coding.Descent, L.Ordinal.Stages, L.Choice.FiniteStageOrders, L.GCH.SkolemHull; catalog title / description of L.Rank; `フォン・ノイマン・階数` became `フォン・ノイマンの階数` | 89 + 2 |

: Consistency fixes

## Gates

All commands ran from the worktree root with
`PYTHONPATH=<scratchpad>/outcrop-head/src`.

| Command | Exit |
| --- | --- |
| `scripts/gate/check-glossary.py --check` | 0 |
| `scripts/gate/check-term-introductions.py` | 0 (123 reader terms) |
| `scripts/gate/lint-prose.py --check` | 0 |
| `make lint-agda-gate fences-gate diagrams-gate reading-order-gate routes-gate chapters-gate i18n-gate site-lint-gate docs-prose-gate glossary-extras-gate` (run one by one) | 0 each |
| code-identity script | 0 changed code lines |
| `check-literary-exposition.py --check`, each of the 66 changed chapters, against a `git archive HEAD` export | same exit code as HEAD for every chapter (19 fail at HEAD and now); summed per-file error counts equal |
| `make check LOCAL_PARALLEL=0` | 2: typecheck of the Origin closure, `site-lint` (0 errors, 49 pre-existing warnings), docs prose, glossary extras, SPDX, assumptions and the 92 Bedrock tests passed; the only failures are 3 errors in Outcrop's own test suite, whose working-tree tests (mid-refactor, importing the new `term_matching`) ran against the HEAD snapshot code |
| Outcrop HEAD tests (`git archive` of `outcrop` HEAD, tests and code together) | 0 (616 tests) |

: Gate results

## Open questions for the owner

1. **Volume of explicit references.** D13 assumed about 8 `term-ref`
   conversions. Keeping `numeral`, `arity` and `trichotomy` automatic with the
   recommended introducing chapters needed 275 markers, because those chapters'
   imports do not reach FOL.ZFModel, FOL.Hyperdoctrine or V.Coding. This is the
   mechanism GLOSSARY.md documents for cross-route lookups, and readers see the
   same links as automatic matching, but the owner may prefer another option:
   introduce `numeral` in V.Constructions (98 uncovered uses instead of 189),
   switch these entries to explicit matching, or add imports. Each is a small
   change from the present state.
2. **Further `前者` / `後者` anaphora.** The style rule now covers several dozen more
   anaphoric `前者` / `後者` lines in other chapters that are not about ordinals or
   relations (for example L.GCH.SkolemHull, L.Coding.CodeDomainAdequacy,
   L.GCH.HullCounting). They were left for review as those chapters are edited,
   as option 1 of D3 says.
3. **arity drift in FOL.Manipulation.ConstantMapping.** zh and ja write `个数` /
   `個数` (number of free variables) where English says arity (6 uses); the
   chapter therefore has English `arity` references only. Not in the memo.
4. **Label versus tag.** In L.Coding.SatisfactionTable English says "label" for
   the key of a table entry; zh already wrote `标签` and F6 made ja `タグ`, so the
   automatic `tag` link now also appears there. The owner may prefer `键` / `鍵`
   wording in that sentence instead.
5. **ordered pair note.** The existing note says the Kuratowski pair is not
   written Kuratowski `对` / Kuratowski `の順序対`, while V.Coding writes Kuratowski
   `有序对` / Kuratowski `の順序対`. The new recaps follow the chapter. The note may
   need rewording.

## Method

Scratch tools (session scratchpad, `terms/`, not in Git): `scan.py` counts a
regular expression per language group outside fences and inline code;
`pair.py` and `paras.py` align en, zh and ja paragraphs; `repl.py`,
`parasub.py` and `sub.py` apply scoped or exact replacements; `firstocc.py`
and `mark.py` place markers using Outcrop's own `prerequisite_occurrences`;
`gloss_apply.py` rewrote the glossary after re-reading it in the same process
and refused to write if the file had changed; `codeid.py` compares Agda fences
with HEAD.
