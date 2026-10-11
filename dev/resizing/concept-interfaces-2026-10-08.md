# Concept-interface survey (2026-10-08)

This is a read-only survey for the concept-interface optimization round that
follows the refactor; nothing here has been changed yet. It was measured at
`ee113da3` from the compiler highlighting in `_build/html`, where every
identifier links to its definition site.

- **Uses.** A use is any reference outside the definition's own clause heads
  and fixity/syntax declarations. Clause heads are recognized conservatively,
  so the dead list may miss some dead code but should not contain live code.
  Every deletion must still be confirmed by a typecheck.
- **Duplicates.** Signatures and bodies are compared after whitespace
  normalization.

## A. Identical duplicates (consolidation candidates)

| Group | Copies | Modules | Note |
| --- | ---: | --- | --- |
| Fin shifts `sh2` … `sh6` | 8, 4, 3, 2, 3 | L.Hierarchy, L.Choice.*, L.Coding.HierarchySequence, L.Coding.DefinablePowerSet | bodies identical within each size |
| Fin constants `i2` … `i6` | 4 each | L.GCH.ConstructibleHull, StageCountingTools, FiniteSequenceCoding, HullCounting | two further variants differ |
| `recP` (path recursion out of `∥_∥♯` into `V♯`) | 4 + 3 | L.Coding.UniformSatisfaction, DefinablePowerSet, L.GCH.DefinablePowerSetDescription, OmegaRecursion / three Choice modules | two body variants |
| `PathΩ` | 5 | L.Coding.EnvironmentSet, SatisfactionTable, SatisfactionBridge, SatisfactionClauseSemantics, PinnedRecursion | |
| `isSetΩ` | 3 | V.Presentation, V.Constructions, L.CardinalAbove | |
| `decode-code→`, `decode-code←` | 2 | V.Constructions, L.CardinalAbove | |
| `numS-fst`, `memS`, `memS-fst`, `prS-fst` | 2 | L.Choice.EarliestDisagreement, L.Choice.LimitStageOrder | |
| `pair-singleton`, `sub₁`, `sub₂` | 2–3 | L.Axioms.Basic, L.Coding.CodeConstructibility, L.Coding.Model | |
| table-reading block (`approx`, `holds`, `fc`, `read`, `only`, `vals`, `ents`, `go`) | 2 | L.Hierarchy, L.Choice.OrderTable | near-copy, partly renamed; a larger refactor |

Same-name definitions such as `step`, `read`, `into` and `go` are mostly
unrelated local helpers and are not listed.

## B. Definitions used nowhere (88)

**Named results to keep.** These have exposition value or are cited in the
charter or README. Some appear as unused only because nothing downstream
consumes them.

- Base: `internal-double-negation` (an internal corollary, by owner decision),
  `stable↔null`, `isSheaf𝔅` and `null→isSheaf`/`isSheaf→null` in
  DoubleNegationSheaf.
- `no-descent`, which the charter cites.
- `σ₁-up` in FOL.Absoluteness.
- `cantor-bernstein` and `∃bijection` (V), and `mutual-inj→bijection` (L).
- `square-law-L` and `β-spec`.

**Legacy left by the cutover.**

- FOL.ZFStructure: the batch-1 hProp compatibility view. The plan kept
  `ZFStructureₕ`, the hProp `_∈ᵗ_`, `Transitive` and `hPropTruth` for the
  then 96 consumers of `hPropView`. After the cutover nothing outside the
  chapter uses them, since every consumer goes through `TruthView` and
  `sheafTruth`. `_↾_` is still used by four modules.
- FOL.ZFModel: `∅`, `ω`, `pair-spec`.
- FOL.Semantics: `presented` and the field `reading`.
- FOL.Coding: `c-con`, `c-∈`.
- FOL.LevyHierarchy: `δ-¬`, `δ-⊤`.
- FOL.Manipulation.Renaming: `renameTm`, now a substitution.
- L.WellOrder.Base: `leastOfFormula`, `natOrder`.

**Unused local helpers.** About 60 helpers in L.* left over from porting,
for example:

- `w9`, `us`, `i7`, `oneOf`, `table`, `incl`;
- `isPropFib` in L.Coding.Injection and L.GCH.OrderType;
- `nullΣ`, `pixL`, `hullStep-suc` and `hullStep-in` in ConstructibleHull;
- `Δ₀-sucAtL`, `Δ₀-sndEx`, `Δ₀-sndAll` and `Δ₀-bothAll` in Quantification;
- `read`/`fill` in DefinableInjection.

The full list is reproduced by `dev/resizing/def_usage.py` after `make site`; `dev/resizing/prelude_usage.py` produced the Prelude table.

## C. FOL.Hyperdoctrine surface that nothing consumes

- Substitution algebra: `ids`, `_⨾_`, `pair`, `wk-lift`, `pair-⨾`.
- The `Definable` combinators `mem-at`, `eq-at`, `bottom`, `and`, `or`, `imp`,
  `exists`, `every`, `reindex`. `Definable` itself is used only by them.
- `isPropIsBoolean`, `transfer`.

Everything else is consumed: the record fields, `⟦_⟧`, `sub-lemma`,
`Morphism`, `preservation(-up)`, `exact→up`, `TarskiVaught` and `elementary`.
Options are to keep these parts as exposition of the interface (the plan
listed the `Definable` combinators), or to remove them until a consumer
exists.

## D. Naming

- Proofs that something is a null proposition overwhelmingly use the prefix
  `null` (`nullΠ`, `null∧`, `nullIsL`, `nullPath`, about 45 names). The
  exceptions are `isNullAcc♯` and `isNull∥∥♯`. Renaming them to `nullAcc♯`
  and `null∥∥♯` would make the rule uniform.
- `Ω♯ ℓ = hProp♯ ℓ (ℓ-suc ℓ)` is a level specialization, not a duplicate
  concept.
- `-in`/`-out` pairs (166 names) consistently mean the two directions of an
  adequacy equivalence; no change proposed.
