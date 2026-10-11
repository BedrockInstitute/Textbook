# Porting the forcing tree onto the new src

Staging tree for the port of `../current/` onto the LEM-free `src`. The plan and the owner
decisions are in `dev/forcing-sheafification-assessment-2026-10.md` (section 7 is binding). This
file records the interface decisions that later waves must follow.

## Build

- New-src interfaces: `_build/next-typecheck/` (copy of `src` plus `bedrock.agda-lib`). Only the
  `Base` and `FOL` chapters are built so far, from `_build/next-typecheck/entry/SrcEntry.agda`
  (5.8 s wall). Extend that entry when a wave first imports `V` or `L`.
- Check modules with `check.py` (logs in `_build/forcing-validation/next/`). Timing tools used for
  the wave gates are in `_build/forcing-validation/next/tools/` (`measure.py` takes a legacy control
  tree through the `TREE`, `SRC`, `ENTRY` and `ENTRYDIR` variables).
- Module names equal the names in `current/` where a module corresponds.

## Interface decisions

1. Structures are `ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)`. Semantics is
   `FOL.Semantics 𝒮 (sheafTruth _)`, the spelling `src` itself uses (C-31).
2. Open the fields with `open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )` and the sheaf
   connectives with `open Connectives {ℓ} {ℓ-suc ℓ}`. Use `TruthView` only for `Transitive`
   (as `Transitive (λ s → (s ∈ˢ A) .fst)`).
3. Levels: carrier-level types that were `Type ℓ` are `Type (ℓ-suc ℓ)`; records holding paths of
   truth values (`ParameterSyntax.Semantics.Parameters`) are `Type (ℓ-suc (ℓ-suc ℓ))`; numerals
   are indexed by `Lift {ℓ-zero} {ℓ-suc ℓ} ℕ`.
4. Truncations: statements use `∥_∥♯[ ℓ ]`. `rec₁ ⟨ X ⟩isProp` becomes `recΩ X`. A path goal in
   the carrier is never eliminated with `rec₁ (isSetS x y)`: use `rec≡ reflect realize` from
   `Forcing.Extraction`, or `rec♯` with `null≡ reflect realize` (combine with `null∧` for products
   of paths, see `PairProperties.triple-injective`).
5. Extract bridge: `Forcing.Extraction.uniquely 𝒮 sheafS ext` (opaque) turns a sheaf existential
   of a set into `isContr (SetOf Q)`. The carrier's sheaf property is a hypothesis
   `sheafS : isSheaf ℓ S`, never a field of `OrdinaryZFC`. Signatures that changed:
   - `OrdinaryOperations.FromTheory reflect models sheafS`
   - `OrdinaryOperations.FromZFC model sheafS`
   - `Choice.WithEquality reflect sheafS` (`HasUniqueChoice` is now `∥ … ∥♯[ ℓ ]`;
     `unique-intersections` is opaque)
   Every other `rec₁ isPropIsContr` site in `current/` (extension operations, ordinary naturals)
   must go through the same bridge with the extension carrier's sheaf property.
6. Classical steps: `lem : LEM ℓ` becomes `nr : NullResizing ℓ`, taken only where consumed. Use
   `Forcing.ClassicalSheaf` (`byCases♯`, `stable♯`, `byCases≡`) through
   `open import Forcing.ClassicalSheaf using ( … )` and call `byCases♯ nr …`; do not apply the
   module. It reuses `Base.ResizedLEM.Classical`. Changed signatures:
   `Foundation.WithInduction induction nr`, `EntryInduction.WithInduction.entry-minimum nr`.
   A `with lem` case split becomes `byCases♯` or `stable♯` with typed branches (E-2).
7. Formula readings at built trees: a reading of a composite formula is proved by composing the
   readings of its parts (`cong`, `cong₂`), and a reading through `unary` or `binary` is
   `unary-reading … ∙ X-reading …`, never a fresh `refl` against the evaluator (C-15, C-28).
   This took `AtomicSyntax` from 1.85 s to 0.73 s and `AtomicClosure` from 1.75 s to 0.39 s.
8. Records are read by projection, not by `with`: `where open Parameters (parameterize ι φ)
   renaming ( size to m; values to δ; body to ψ )` (E-2, E-4). This took
   `OrdinaryOperations` from 0.48 s to 0.26 s.
9. New generic modules (research-tree candidates for `src` at merge time):
   `Forcing.SheafQuotient` (`_/♯_` with explicit levels, `rec/♯`, `elimProp/♯`, `elimNull/♯`,
   `[]-surjective`, `Universal`, `Effective`, instance `AtΩ♯⁺`) and `Forcing.Surjective`
   (`StrongHom`, `Onto.elementary`); its hyperdoctrine modules are private and restricted.
10. The D3 layer stays atom-free; none of the modules above imports `NullResizing` except
    `ClassicalSheaf`, `Foundation` and `EntryInduction`.
11. `Forcing.FiniteSyntax.Along f cover` takes a sheaf cover
    `cover : (b : B) → ∥ Σ[ a ∶ A ] f a ≡ b ∥♯[ ℓ₀ ]` (`ℓ₀` implicit, inferred from `cover`), as
    `[]-surjective` delivers it; `lift-term` and `lift-formula` return `∥ … ∥♯[ ℓ₀ ]`.
12. `Forcing.AtomicWitness` no longer imports `Definability`: `defined-witness`, `defined-bad` and
    `defined-counterexample` are removed. Whoever owns `Defined` rebuilds them from
    `witnessAt`/`witness-reading`, `badAt`/`bad-reading` and `Coding.unary`/`unary-reading`, as the
    legacy bodies did. `AtOrder.negative-bad-dense nr …` takes `nr : NullResizing ℓ` where it took
    `lem`; it is the only `nr` consumer in the module.
13. A path between truth values under a sheaf truncation (`rec₁ (isSetHProp A B)` in `current/`)
    becomes `rec♯ (_ , isSetHProp♯ ℓ (ℓ-suc ℓ) _ _) (λ P d → sepSheaf (isSheafHProp♯ {ℓ} {ℓ-suc ℓ}) P d _ _)`.
14. Refines 7: a reading whose two sides are definitionally equal (a reading at variable
    positions, or one through `instantiate` of a built schema) is `Ω♯⁺≡ (λ h → h) (λ h → h)`,
    not `refl` and not `instantiate-reading`. The identity maps compare only the underlying types,
    never the nullness proofs that `refl` must also compare. Measured: `FunctionSyntax` CheckRHS
    436 ms (`refl`) against 150 ms; `AtomicValueGraphs` graph readings 1,623 ms
    (`instantiate-reading`, C-16) against 192 ms; `CardinalSyntax` 0.87 s against 0.18 s
    (legacy 0.53 s). A helper `⟨ A ⟩♯ ≡ ⟨ B ⟩♯ → A ≡ B` applied to `refl` was slower (198 ms).
15. Sheaf property of the carrier through the ordinary library: every `FromTheory` telescope
    `(models : ModelsZF)` becomes `(models : ModelsZF) (sheafS : isSheaf ℓ S)`, every
    `FromZFC (model : OrdinaryZFC)` becomes `FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S)`,
    and applications pass `sheafS` right after `models` or `model` (then `choice`, then `nr`):
    `OrdinaryNaturals.FromTheory 𝒮 reflect realize models sheafS`, `BoundedInduction.FromZFC 𝒮
    model sheafS nr`. A second structure brings its own: `GroundNaturals.FromTheory … target-models
    target-sheaf nr …`, `GroundNaturals.FromZFC ground sheafS extension target-sheaf nr …`,
    `GroundOrdinals.WithEmbedding … target-models target-sheaf …`. Data extracted from a sheaf
    existential uses `extract sheafS` (`OrdinaryNaturals.hasNaturals`, abstract) and is sealed
    (`OrdinalMaximum.OnOrdinal.witness`, opaque).
16. Other changed signatures: `OrdinalMaximum.WithEquality reflect realize sheafS`;
    `MinimalSelection.WithSeparation reflect realize separate` (`realize` added);
    `StrongTheory.FromModel` takes membership induction from `Sheafified.induction` on the model's
    `foundation`; `DefinableValueImages.AtGraph.graph-reading` ends in `v ≡♯ value s t`
    (`∥ v ≡ value s t ∥♯ₚ[ ℓ ]`); `Nonzero` (`BooleanDensity`, `InternalBooleanFilter`) is
    `(Zero ⇒ ⊥) , null⇒ ℓ Zero ⊥ (null⊥ ℓ)` on the host path proposition `Zero`.
17. `InternalBooleanDecision` has no `decision`/`decision-next` (a host data decision, guard 8):
    `WithLEM nr` provides `next-exists : ⟨ ∃̃[ G ∶ S ] Next F (fst b) G ⟩♯`, and `next-unique`,
    `StepGood`, `next-good` now sit in `AtAlgebra` without `nr`. Its consumer
    `InternalBooleanRecursion` used `decision` only under a truncation; port it to `next-exists`.
18. A case split on a host proposition that is not null (a path in `Pt B`) uses
    `Base.ResizedLEM.Classical.byCases nr Q Z nZ` (negative branch `⟨ ¬ Q ⟩`, into `⊥₀`); a path
    goal in `S` is made null by `null≡ reflect realize` (`BooleanPredicateClauses`). A data choice
    by cases moves under the truncation it feeds (`FiniteDeletion` `total`: `byCases♯` inside
    `recΩ`).
19. A record field whose type is a path between heavy elements of a Σ carrier (`Pt completion`) is
    filled at the field site through `≤-antisym _ _ forward backward`, so only first components are
    compared (C-18): `RegularOpen` `complement` 1,301 ms to below 20 ms, module 2.15 s to 0.82 s
    (legacy 1.71 s).
20. M-11 is not applied to the six-field `WithOperations` telescopes (cheap fields; bundling small
    telescopes measured null, M-11 limits) nor to `OrdinaryTheory.FromOperations` (one consumer,
    `StrongTheory`).

## Wave status

- Wave 0: `SheafQuotient`, `Surjective`, `Extraction`, `ClassicalSheaf`.
- Wave 1: the import closure of `Forcing.Coding`, `Forcing.OrdinaryTheory`,
  `Forcing.OrdinaryOperations`, `Forcing.ConditionOrder` and `Forcing.Names` (19 modules,
  1,978 nonblank lines legacy, 2,072 ported). No module of the closure belongs to the core that D3
  replaces. Gate passed: every module within its bound; slice module sum 4.68 s against 5.30 s in
  `cost/modules.tsv` and 5.53 s for a same-session cold control of the legacy slice.
- Not done yet: bundling the wide telescopes of `OrdinaryTheory.FromOperations` and the
  `WithOperations` modules into records (M-11); it changes consumers, so it belongs to the wave
  that ports them.

## Track A log

- Track B prerequisites passed the gate (same-session legacy control in parentheses, seconds):
  `Forcing.Relations` 0.21 (0.16), `Forcing.Generic` 0.07 (0.05), `Forcing.AtomicEquivalence` 1.57
  (1.57), `Forcing.AtomicWitness` 0.60 (1.25, without the three `defined-*` of decision 12),
  `Forcing.FiniteSyntax` 0.09 (0.10), `Forcing.RegularOpenSyntax` 0.36 (0.24). Lines 683 legacy,
  650 ported. Measured with one other Agda process running.
- Stopped after 90 modules (all checked in dependency order, no postulates, holes or pragmas):
  9,427 nonblank lines legacy, 9,671 ported. Gate (measure.py, two cold runs each, minimum, mostly
  with one other Agda process running, legacy control in the same session): module sum 33.68 s
  legacy against 31.92 s ported (0.95; 0.97 without `AtomicWitness`); no module above its bound.
  Done: the six above; depth 1 to 5 of `free` in `graph-now.json` except the Compatibility, K10,
  K11 and K15 modules (they need `V`/`L` chapters in `_build/next-typecheck`, not built yet), their
  dependents `Forcing.CardinalPredicateAlignment` and `Forcing.OrdinaryModelTransport`, and
  `Forcing.QuotientNameEquivalence`, `Forcing.QuotientPresentation` (host set quotients; port
  onto `_/♯_` together with Track B's `GenericQuotient`; removed from `next/` unported).
- Next for a successor (101 free modules left, list from `graph-now.json` `free` minus `next/`):
  depth 6 and up of the ordinary library (`Forcing.TransitiveHull`, `OrdinalRanks`,
  `WellOrderCollapse`, `UnionBounds`, `SurjectionBounds`, `InternalBooleanRecursion` per decision
  17, then Cohen/CCC, names, geology), then extend the `_build/next-typecheck` entry with `V`/`L`
  for Compatibility, K10, K11, K15. Tools in the Track A scratch directory
  (`…/scratchpad/sheafify/trackA/`): `batch.sh` (codemod, `with nr` rewrite, import pruning,
  readings per decision 14, check), `topo.py`, `mkentry.sh`, `gate.py`, `legacy-prof.sh`, and a
  legacy control tree `legacy-tree/` for `measure.py` (`TREE`, with `SRC` the port1 legacy root).
