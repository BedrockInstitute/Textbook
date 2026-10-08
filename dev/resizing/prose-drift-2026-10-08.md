# Prose drift after the cutover (2026-10-08)

Working inventory for the stage-3 prose rewrite, which the owner does
separately. Each chapter that exists on `main` is compared with the current
checkout, at `8969a58f`. *Code changed* and *prose changed* are the share of
`main`'s nonblank Agda lines, or English prose lines, that no longer appear
in order (difflib matching).

## Kept prose that may no longer match the code

These chapters kept most of their `main` prose while their code changed. Read
them first: some sentences now describe the retired host-classical design.
For example, FOL.ZFModel explains regularity as the host `WellFounded`, but the
field is now `foundation : WellFounded♯`.

| Chapter | `main` English prose lines | Code changed | Prose changed |
| --- | ---: | ---: | ---: |
| FOL.Absoluteness | 31 | 77% | 48% |
| FOL.Semantics | 41 | 57% | 22% |
| L.WellOrder.Base | 35 | 55% | 0% |
| FOL.ZFModel | 55 | 43% | 11% |
| FOL.Manipulation.Relativization | 26 | 35% | 12% |
| FOL.Manipulation.Relabelling | 26 | 19% | 4% |

A name check also finds prose references to names that no longer exist:
`SWO`, `pa₀` and `HostLeast.leastOf` in L.WellOrder.Base.

## Prose replaced by an opening paragraph

The stage-2 overlay was code only, so these chapters lost their `main` prose;
each now has a one-paragraph trilingual opening. The `main` prose remains
available as source material (`git show main:src/<path>`).

| Chapter | `main` English prose lines | Code changed |
| --- | ---: | ---: |
| L.Choice.NameComparison | 1171 | 39% |
| L.Choice.NameComparisonAdequacy | 835 | 27% |
| L.Coding.SatisfactionBridge | 555 | 31% |
| L.Hierarchy | 507 | 50% |
| L.Choice.LimitStageOrder | 465 | 50% |
| L.Axioms.Separation | 463 | 45% |
| L.GCH.ConstructibleHull | 328 | 41% |
| L.Choice.EarliestDisagreement | 253 | 44% |
| L.Axioms.Full | 250 | 53% |
| L.GCH.SkolemHull | 236 | 68% |
| L.GCH.CardinalSquareLaw | 234 | 53% |
| L.Axioms.Power | 232 | 53% |
| L.Coding.CodeDomainAdequacy | 226 | 37% |
| L.GCH.HullCounting | 224 | 49% |
| L.GCH.CondensationTransfer | 195 | 46% |
| L.Choice.FiniteStageOrders | 194 | 52% |
| L.GCH.OrderType | 171 | 38% |
| L.Choice.FirstIntersectionStage | 165 | 75% |
| L.GCH.StageCountingTools | 164 | 51% |
| L.Coding.SatisfactionClauseSemantics | 159 | 37% |
| L.Coding.HierarchySequence | 157 | 49% |
| L.Choice.StageOrderAdequacy | 155 | 62% |
| L.Coding.DefinablePowerSet | 154 | 41% |
| L.GCH.FiniteSequenceCoding | 154 | 41% |
| L.GCH.HierarchyDescription | 150 | 31% |
| L.Coding.UniformSatisfaction | 149 | 31% |
| L.Coding.PinnedRecursion | 148 | 28% |
| L.Coding.SatisfactionGraph | 138 | 25% |
| L.Choice.OrderTable | 131 | 67% |
| L.Choice.Transversal | 127 | 61% |
| L.Choice.CanonicalNames | 125 | 54% |
| L.ExistentialReflection | 123 | 66% |
| L.Coding.EnvironmentTower | 123 | 43% |
| L.Coding.CodeShape | 120 | 33% |
| L.CardinalAbove | 118 | 74% |
| L.FormulaReflection | 118 | 42% |
| L.Axioms.Basic | 111 | 69% |
| L.Coding.CodeSet | 111 | 48% |
| L.Coding.Environment | 101 | 60% |
| L.Choice.InternalWellOrder | 100 | 54% |
| L.Choice.StageOrders | 98 | 77% |
| L.GCH.SuccessorIntoPowerSet | 98 | 62% |
| L.GCH.AdequateStages | 95 | 58% |
| L.GCH.OmegaRecursion | 95 | 45% |
| L.Coding.Model | 94 | 37% |
| V.Model | 93 | 95% |
| L.Coding.CodeConstructibility | 92 | 43% |
| L.InjectionComposition | 91 | 62% |
| L.Coding.Expressions | 88 | 20% |
| L.GCH.DefinablePowerSetDescription | 83 | 45% |
| L.GCH.StageInjection | 82 | 41% |
| L.Ordinal.Stages | 71 | 66% |
| L.Ordinal.SquareLaw | 71 | 60% |
| L.GCH.Assembly | 71 | 56% |
| L.Coding.EnvironmentSet | 70 | 52% |
| L.Coding.Closure | 65 | 38% |
| V.Collapse | 62 | 69% |
| L.Coding.Satisfaction | 61 | 49% |
| L.GCH.LeastWitnessMap | 58 | 42% |
| L.Constructible | 55 | 71% |
| L.Coding.SlotClosure | 54 | 32% |
| L.Coding.SubformulaClosure | 53 | 53% |
| L.GCH.BoundedSubset | 53 | 47% |
| L.Cardinal | 52 | 56% |
| L.Coding.SatisfactionTable | 50 | 32% |
| L.GCH.SatisfactionDescription | 49 | 51% |
| L.Ordinal | 48 | 62% |
| L.Coding.CodeDomain | 48 | 9% |
| L.Coding.PairFormulas | 46 | 72% |
| L.Definability | 44 | 67% |
| L.Coding.Quantification | 43 | 37% |
| L.Axioms.Numerals | 41 | 51% |
| L.Coding.FormulaRecovery | 39 | 30% |
| V.CantorBernstein | 38 | 56% |
| L.Coding.EnvironmentAgreement | 36 | 47% |
| L.Recursion | 36 | 43% |
| V.Coding | 35 | 72% |
| L.Coding.SatisfactionClauses | 35 | 8% |
| L.Recursion.Graph | 33 | 44% |
| L.Coding.Injection | 32 | 43% |
| L.Rank | 31 | 69% |
| L.DefinableInjection | 31 | 51% |
| L.Ordinal.Linear | 30 | 77% |
| L.Stage | 30 | 61% |
| V.Hierarchy | 28 | 88% |
| L.GCH.CardinalRepresentative | 28 | 87% |
| FOL.Manipulation.Renaming | 26 | 80% |
| L.Absoluteness | 23 | 37% |
| L.GCH.BelowSuccessorCardinal | 21 | 72% |
| L.Coding.NumeralBound | 19 | 67% |
| L.Mostowski | 18 | 62% |
| L.Coding.SatisfactionGraphSet | 17 | 44% |

92 chapters, 12,400 English prose lines on `main`.
