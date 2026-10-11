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
21. `CheckForcing.WithOperations`, `CheckMembership.WithOperations` and
    `NameMapConstruction.WithOperations` take `(sheafS : isSheaf ℓ S)` as their last parameter (after
    `collect`); `checkWitness` and `result` are `extract sheafS …`, opaque (S-1). Their consumers above
    the core (`CheckAbsoluteness`, `NameValueGraphs`, `GroundEmbedding`, `CheckFormulas`,
    `InfinityForcing`, `CheckRelationForcing`, `CheckBounded`, `RegularOpenNames`) append `sheafS`.
22. `InternalBooleanRecursion.WithPredecessors` exports `Decisions` (with `next-unique`, `next-good`,
    `StepGood`) and `NextValues = Decisions.WithLEM nr using ( next-exists )`; `step-total` maps over
    `next-exists` (decision 17).
23. E-8: a `rec₁ squash₁` site is ported as `recΩ G` with its goal `G` named (a local `target`), not as
    the codemod's `rec♯ ∥ _ ∥♯ₚ[ ℓ ] (null∥∥♯ _)`, whose target is left to unification. Measured
    (definition profiles, ms, legacy in parentheses): `GroundHierarchy` 2,666 to 2,018 (2,158),
    `SmallSets` 8,138 to 4,350 (7,111), `SimultaneousCover` 5,214 to 3,237, `GroundCoding` 3,803 to
    2,805. Predecessor modules in `next/` still carrying the pattern can be revisited the same way.
24. Decision 14 also covers `unary-reading`/`binary-reading`/`instantiate-reading` of a built schema
    and the Compatibility bridges proved by `cong₂`/`⊨-rename` chains (`IsSuccCardinal-bridge`,
    `CH-agrees`, …): they are `Ω♯⁺≡ (λ h → h) (λ h → h)`. A path between `Ω♯⁺` values obtained from
    another path is carried by the underlying types, `carried e = Ω♯⁺≡ (transport e) (transport (sym
    e))` (P-4; `OrdinarySemanticInvariants`). Measured: `NameMapConstruction` 2,395 to 1,658 ms
    (1,882), `InternalBooleanUltrafilter` 2,806 to 1,986 (2,247; three unconsumed readings deleted,
    M-14), `CardinalSyntax` 2,460 to 1,106 (1,808), `OrdinarySemanticInvariants` 2,313 to 1,347
    (1,743).
25. A module over two structures takes each structure's sheaf property
    (`OrdinarySemanticInvariants.FromZFC model sheafS target-sheaf nr`, as decision 15). Host
    truncations in hypotheses become `∥ … ∥♯[ ℓ ]` (decision 4): `K11.SemanticTransport` `onto`,
    `Forcing.OrdinaryModelTransport.onto`, `K11.Elementarity.Witness`, the `ChoiceSet` hypotheses of
    `Compatibility.OrdinaryTheory`. `K11.Elementarity` restricts along `λ x → fst (P x)` (src `_↾_`
    takes host classes) and takes `nr` only for `dne` (`byCases♯`). `Compatibility.TruthAlgebra`
    keeps its generic field names; its `hPropAlgebra` uses the Prelude's `_∧_`/`_∨_`.
26. `V` and `L` interfaces: `_build/next-typecheck/entry/SrcEntryVL.agda` (built once, 139 s wall,
    exit 0) adds the `V`/`L` chapters the remaining K10/K11/K15 modules import, including
    `L.Model` and `L.GCH.Theorem`. L instance modules take `(nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ)`
    as consumed; `K10.LCollection` takes both (`L.ExistentialReflection nr Ω♯r`), uses `V♯`, `_∈ᵗ_`
    from `TruthView 𝒮ᵥ` and `Lset-trans` (the old `layer-trans (Lset-layer σ)`).

27. D3 is the definition of the forcing relation (Track B). `FormulaCode.Parameters.WithConstants.Forces`
    is the D3 relation on raw ground data: environments `Vec S n`, conditions in `S`, quantifiers
    over names guarded by `Name B` (`All`), negation `Neg` and implication `Imp` in Kripke form
    (`Imp P Q p = ∀̃ q. Below q p ⇒̃ (P q ⇒̃ Q q)`), disjunction and existence negative, as in the old
    `forceCode`. It is `opaque`; consumers use the readings. The generic doctrine
    (`Forcing.Doctrine.*`) lives on positive conditions `Cond` and valid names `Name♯`;
    `Truth.…WithConstants.agree` identifies `Forces φ (vec ρ) (fst c)` with the doctrine's `⟦ φ ⟧`.
    `forceCode` is kept as the code of `Forces` (`code-reading`), so definability is
    `defined-forces`. Changed readings: `implication-reading` is now Kripke; a proof that relied on
    `Forces = Code (forceCode φ)` appends `∙ code-reading φ γ p`.
28. One spelling for objects that reach compared positions (C-1, C-31). `Frame` takes its `Site`,
    its constants `K` and `ι` as parameters (`Frame L 𝔖 K ι ℓA`), not as fields; genericity is a
    `Filter` parameter plus a `Meets 𝒻` record; the K-free sheaf quotient is built once
    (`Doctrine.Quotient.AtFilter`, applied in `GenericQuotient`) and the forcing theorem is stated
    `Into` a given structure with a given strong homomorphism. Measured: `forcing-truth` walled past
    150 s (2 to 3 GB) while one side spelled `Frame.K frame` and the other `K`, and while two
    independently built quotient structures met; 1.4 s after the change. Comparing two
    hyperdoctrine records is a wall; compare `⟦ φ ⟧` by induction instead (`Quotient…bridge`).
29. Restrict every module application with `using`, also module aliases that re-export
    (`Extension`, `Quotient`): `GenericQuotient` 1.59 to 0.29 s, `GenericExtensionality` 2.12 to
    0.54 s, `Truth` 4.52 to 1.40 s (cold module time).
30. Atoms in the core. Atom-free: `Doctrine.{Frame,Regular,Generic}`, `Doctrine.Quotient.AtFilter`,
    `FormulaCode`, `FormulaRegularity` (`regular` keeps positive-density closure), `Logic` outside
    `WithSeparation`, `GenericQuotient`, `FormulaInference.implication-{intro,elim}`. `nr` is taken
    where `lem` was (`Definability.…AtGeneric nr U generic`, `GenericExtensionality.AtGeneric nr …`,
    `Truth.AtGeneric nr …`, `FormulaInference.{existential,disjunction}-density nr`) and in three D3
    places: negative genericity from `Generic.meets` (`Logic.WithSeparation`), regularity of the
    atoms in the D3 sense (`Truth.memReg`/`eqReg`: ¬¬-closure of a positive `∃̃` needs ¬¬-stability of
    `Ω♯⁺`), and realization in the sheaf model (`Doctrine.Realize.WithResizing`,
    `Doctrine.Quotient.AtGeneric.Into`). Refines 10: the D3 truth lemma is atom-free; its realization
    in `sheafTruth` semantics is not.
31. The generic extension carrier is the sheaf quotient `_/♯_` of `ValidName` by forced equality in
    negative form (`NameEquality = Gt (eqF s t)`, `NameMembership = Gt (memF s t)`), so the
    congruence needs only the filter. `value-equality` is a path of `Ω♯⁺` (the structure's `≈ˢ`
    against `NameEquality`), `representative`, `lift-environment`, `lift-formula`, `literal-truth`
    use `∥ … ∥♯[ ℓ ]`. `Truth.formula-eval`/`Evaluation` are gone (use `regular` and `forcing-truth`).
32. `FormulaForcingClauses` and `FormulaRenaming` are folded into `FormulaCode`: `Clauses.X` and
    `Inference.Clauses.X` become `Compiled.X`; `forces-rename ρ φ γ δ agree p` takes src's
    `renameFo` and `agree : (i : Fin n) → lookup (ρ i) γ ≡ lookup i δ`; `forces-sub` is the general
    substitution lemma. `implication-elim φ ψ γ p positive` no longer takes `lem` and two `Regular`
    arguments. Pilot ports in the Track B scratch directory (`pilot/`, codemod of Track A plus these
    edits) check: `EmptyForcing`, `PairingForcing`, `ExtensionalityForcing`, `NameSeparations`.

33. `Compatibility.ForcingNotion` is over `Ω♯⁺` (`Cond : Type (ℓ-suc ℓ)`, sheaf connectives,
    `nonempty : ∥ Cond ∥♯[ ℓ ]`, its own `Ω`, `⋀`, `⋁` as in `CardinalSyntax`); `antichain` ends in
    `∥ p ≡ q ∥♯ₚ[ ℓ ]`. `no-host-generic nr` uses `byCases♯`: no decision-free proof exists, since in
    presheaves on an atomless poset the canonical filter meets every internal dense subset (a dense
    subpresheaf can avoid the cone above a stage only by incompatible conditions, which are not dense
    below it). `Compatibility.CompletionCertificate 𝒮 ext reflect realize` replaces `paths` by the
    usual `reflect`/`realize` pair; `positiveᴮ` is as in decision 16; host-path decisions use
    `Base.ResizedLEM.Classical.byCases nr` with a `≤ᴮ` goal (decision 18), the rest `byCases♯ nr`.
34. K11 L instances, without host decisions: `K11.NatCoding.Decoder.Into encode inj sY f default`
    decodes a code into a sheaf `Y` by `caseSheaf` on the (propositional) fiber, `decode-encode` is
    `caseSheaf-yes` (atom-free; no `Trees`). `K11.LWitness nr Ω♯r`: least witness at
    `pickStage` under `orderAt` with `L.WellOrder.Base.Least nr`. `K11.LSkolemHull nr Ω♯r`: `choose` is
    `caseSheaf` along an `nr` small copy of `γ ⊨ ∃̇ matrix φ` (`choose-spec` by `caseSheaf-yes`),
    formula codes are `FOL.Coding` at `Lift ℕ` through `mapFo lift`, `Hull : S → Ω♯⁺ ℓ`,
    `enumeration` by `Decoder.Into`, `covers` in `∥ … ∥♯[ ℓ ]`, `well-founded` is `WellFounded♯`.
    `K11.LCountableTransitive nr Ω♯r` exports `sheafS` (the ground carrier is a sheaf);
    `inverse-data` is `extract` of the Skolem-hull fiber, opaque (S-1). `K11.CountablePoset 𝒮 sheafS
    nr enumeration covers carrier` (`covers` in `∥ … ∥♯[ ℓ ]`, `_≤_` into `Ω♯⁺ ℓ`): `condition` and
    `dense` are `caseSheaf` along `nr` small copies; `step` is the `extract` of the condition at the
    least candidate index (`natOrder`, `leastExists` with `nr`), sealed as `stepData` (S-5).
35. K15: `PairComparison`, `OrdinalComparison`, `OmegaPowerComparison`, `OmegaCardinal` take `Ω♯r`
    only (`ord-tri` no longer needs `lem`; `ord-agrees` ends in `IsOrdₚ , nullIsOrd`).
    `OmegaPowerComparison` no longer defines `ωʟ` (import it from `L.Axioms.Infinity`); its power-set
    part is `Power (hasPower : PowerSet)`, atom-free. `OmegaCardinal` picks the finitely many numeral
    indices under one `∥ … ∥♯` and ends in `absurd♯`; `Internal nr`. `InjectionComparison nr Ω♯r`
    (`Relation` needs `nr`). `LOmegaContinuum nr Ω♯r` has no `Main`: `L-gchω`, `L-GCHωsent` take only
    `IsCardinalL ωʟ`; it passes `isZFModel.hasPower (L⊨ZF nr Ω♯r)` to `Power`.

36. Consumers above the D3 core (wave 2). The facade sufficed; no adapter module was needed.
    - `implication-elim φ ψ γ p positive` (decision 32) frees `nr` where it was the only consumer, and
      the minimal-assumption rule drops it: `ExtensionalityForcing.AtOrder B R z order` (no `nr`),
      `PowerForcing.{subset-elim,subset-power-member,all-forcing,power-forcing}` (atom-free),
      `CheckBounded.AtTerm.{universal-out,universal-reading}`, `ReplacementSchema…functional-reading`.
      Their consumers above wave 2 drop the `nr` argument.
    - A proof by induction on the formula (`FormulaCongruence.forces-congr-below`) unfolds
      `Compiled.Forces` and follows the D3 clauses with three local lemmas (`implication-local`,
      `negative-local` as its instance at `⊥̃`, `all-local`) instead of the old code-level lemmas;
      `Local` is `Type (ℓ-suc (ℓ-suc ℓ))`. A reading proved through codes appends `code-reading`
      (`CollectionWitnesses.force-formula-reading`, `FormulaConstantMapping.forcing-mapping`).
    - `CheckFormulas.WithOperations` and `InfinityForcing.WithOperations` take `sheafS` last (after
      `collect`, resp. `infinity`), and pass it to `CheckSuccessors`/`CheckFormulas` (decision 21).
    - `K11.GenericBridge 𝒮 sheafS nr enumeration covers` (`covers` in `∥ … ∥♯[ ℓ ]`), as
      `K11.CountablePoset` (decision 34).
    - `RegularOpenCompletion`: `Nonzero` as in decision 16; the `Dec (lem …)` splits are `byCases♯ nr`.
      `Forcing.CompletionCertificate` applies `Compatibility.CompletionCertificate 𝒮 extensional
      reflect realize`; that record spells its lattice fields `⊓-lb₁ … ⊓-⊔-dist`, while
      `Forcing.BooleanAlgebra` spells them `∧̃-lb₁ … ∧̃-∨̃-dist` (codemod rename), so record
      literals that convert one into the other name the fields explicitly.
    - Codemod pitfall: `readfix.py` also rewrites `-reading … = refl` on paths in `S`
      (`CheckBounded.weaken-reading`); those stay `refl`.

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
- Second shift (86 modules, all checked in dependency order, no postulates, holes or pragmas):
  10,602 nonblank lines legacy, 10,783 ported. Gate (`measure.py`, two cold runs each, minimum,
  same-session legacy control; latest run per module after the fixes of decisions 23 and 24): module
  sum 61.73 s legacy against 37.09 s ported (0.60), no module above its bound; largest gains
  `Geology.CandidateSyntax` 19.00 to 2.92 s, `SimultaneousCover` 5.92 to 2.17, `SmallSets` 6.59 to 3.48.
  Done: the rest of the ordinary library, Cohen/CCC, names, geology and alignment modules of `free`
  (`TransitiveHull` … `GeneralizedContinuum`, `InternalBooleanRecursion` per decision 17), the
  Compatibility modules except `ForcingNotion` and `CompletionCertificate`, `K11.SemanticTransport`,
  `K11.Elementarity`, `Forcing.OrdinaryModelTransport`, `Forcing.CardinalPredicateAlignment`, and
  `K10.LCollection` (first L instance, on the new `SrcEntryVL` interfaces).
- Stopped here; 13 modules of `free` remain (besides `QuotientNameEquivalence`, `QuotientPresentation`, `GenericQuotient`):
  - `Compatibility.ForcingNotion`, `Compatibility.CompletionCertificate`: a host-hProp forcing notion
    whose `no-host-generic` decides `a ∈ᴾ G` with `LEM ℓ` on host props (guard 8). Options: instantiate
    `TruthAlgebra` at `Ω♯⁺` and use `byCases♯ nr`, or prove it without a decision since its goal is
    `⊥`. `CompletionCertificate`'s `paths` hypothesis becomes a path to `(x ≡ y , isSetS x y)` made
    null by `null≡`.
  - `K11.NatCoding`, `K11.LSkolemHull`, `K11.LCountableTransitive`, `K11.CountablePoset`,
    `K11.LWitness`: host data decisions (`Decoder` decides `∥ Fiber n ∥₁` with LEM; `choose` decides
    satisfaction to produce data). Proposed redesign, atom-free: L's carrier is a sheaf, so `choose`
    is `caseSheaf` (src `Base.DoubleNegationSheaf`, with `caseSheaf-yes`/`-no`), and the decoder can
    be replaced by `caseSheaf` on the fiber with its positive β-law where `decode-encode` is used.
  - `K15.InjectionComparison`, `OmegaPowerComparison`, `OrdinalComparison`, `PairComparison`,
    `OmegaCardinal`, `LOmegaContinuum`: L API adaptation as in decision 26 (codemod drafts, unchecked,
    in the Track A scratch directory `unported/`).
  Tools added to the Track A scratch directory: `ready.py` (ready set), `prep.sh` (codemod without
  check), `next-prof.sh`/`top.sh` (definition profiles), `nametarget.py` (decision 23), `idbridge.py`
  (decision 24), `gate-s2.sh` (both measure runs and `gate.py`).

- Third shift: the 13 remaining `free` modules, all checked (no postulates, holes or pragmas): 2,445
  nonblank lines legacy, 2,210 ported. Gate (`measure.py`, two cold runs each, minimum, same-session
  legacy control, no other Agda process): module sum 8.05 s legacy against 5.93 s ported (0.74), no
  module above its bound. `K11.LCountableTransitive` 2.65 to 0.22 s; `Compatibility.CompletionCertificate`
  is the tight one (2.72 to 3.07 s, 1.13; an earlier session measured 2.48 to 2.86 s, at the bound,
  overhead spread over all sections); `K11.CountablePoset` 0.22 to 0.32 s and `K15.OrdinalComparison`
  0.09 to 0.10 s are within the +0.3 s allowance. Decisions 33 to 35. Atoms: `nr` in
  `ForcingNotion.no-host-generic`, `CompletionCertificate` (where `lem` was), `LWitness`,
  `LSkolemHull`, `LCountableTransitive`, `CountablePoset`, `OmegaCardinal.Internal`,
  `InjectionComparison`, `LOmegaContinuum`; `Ω♯r` in every K11/K15 L instance; `NatCoding`,
  `ForcingNotion` (except `no-host-generic`) and `OmegaPowerComparison.Power` atom-free.
  All of `free` is now ported except `QuotientNameEquivalence`, `QuotientPresentation` (Track B).
  Gate files: Track A scratch `s5.txt`, `S5-gate.txt`.
- Decision 23 backported where the unnamed `rec♯ ∥ _ ∥♯ₚ[ ℓ ] (null∥∥♯ _)` target remained in
  earlier ports (definition profiles, ms): `Geology.PairProperties` `typed` 129 to 23,
  `small-from-cover` 134 to 20 (module 0.30 s legacy, 0.17 s now); `Geology.Uniqueness` `tests` 63 to
  18, `small-subset` 26 to below 10 (0.15 s legacy, 0.12 s now). Their nine `Geology` dependents
  recheck. Left as is: one nested site each in `Lexicographic`, `GroundHierarchy`, `Codes`,
  `Regularity`, `Hessenberg` (one or two sites, inside arguments), and the remaining sites of
  `SmallSets` and `SimultaneousCover` (second shift, already gated after decision 23).

## Track B log

- D3 core done (13 modules, all `--safe`, no postulates, holes or pragmas; checked together through
  a Track B entry): generic `Forcing.Doctrine.{Frame,Regular,Generic,Realize,Quotient}` (probes
  P1 to P3 with records, M-11) and the ground instance and facade `Forcing.{Definability,
  FormulaCode,Logic,FormulaRegularity,FormulaInference,GenericQuotient,GenericExtensionality,Truth}`.
  `FormulaForcingClauses` and `FormulaRenaming` have no successor (decision 32).
- Gate (`measure.py`, two cold runs each, mean, no other Agda process): module sum 10.33 s against
  18.45 s for the replaced modules (`cost/modules.tsv`: the 8 core modules 17.54 s,
  `GenericQuotient` 0.42 s, `GenericExtensionality` 0.49 s). Per module (legacy in parentheses):
  `Doctrine.Frame` 0.17, `Doctrine.Regular` 0.40, `Doctrine.Generic` 1.20, `Doctrine.Realize`
  0.52, `Doctrine.Quotient` 1.57 (all new), `Definability` 0.56 (0.80), `FormulaCode` 1.39 (0.62;
  with the folded `FormulaForcingClauses` 0.11 and `FormulaRenaming` 7.77: 8.50), `Logic` 1.69
  (0.35; now also the ground D3 frame and admissibility), `FormulaRegularity` 0.49 (0.37),
  `FormulaInference` 0.11 (0.18), `GenericQuotient` 0.29 (0.42), `GenericExtensionality` 0.54
  (0.49), `Truth` 1.40 (7.34). Lines: 1,686 nonblank against 1,397 for the ten legacy modules;
  the generic doctrine is 528 of them, the ground instance and facade 1,158.
- Facade API (what the 168 modules above the core import):
  - `Forcing.FormulaCode 𝒮`: `impCode`, `negCode`, `allCode`, `someCode`; `Parameters B R z`:
    `Imp`, `Neg`, `All`, `frame`, `Code`, `defined-code`, `imp-reading`, `neg-reading`,
    `all-reading`, `some-reading` (they take the target and a pointwise reading, decision 7);
    `.WithConstants K ι`: `weaken` (= `wkₜ`), `termCode`, `term-reading`, `memCode`, `eqCode`,
    `code-mem-reading`, `code-eq-reading`, `forceCode`, `Forces`, `mem-reading`, `eq-reading`,
    `conjunction-reading`, `disjunction-reading`, `implication-reading`, `negative-reading`,
    `falsity-reading`, `universal-reading`, `existential-reading`, `existential-duality`,
    `bounded-universal-reading`, `bounded-existential-reading`, `code-reading`, `code-forces`,
    `defined-forces`, `forces-sub`, `forces-rename`; `empty-constants`.
  - `Forcing.Definability 𝒮`: `Defined` (`formula`, `forward`, `backward`, `reading`),
    `from-reading`, `defined-disjunction`, `defined-congr`, `Incompatible`, `defined-equality`,
    `defined-membership`, `incompatibleFormula(-reading)`; `AtOrder B R z order`:
    `defined-negative`, `defined-incompatible`, `.WithSeparation separate`: `conditionSet(-reading)`,
    `.AtGeneric nr U generic`: `Compatible`, `global-density`, `generic-pick`, `decide-density`,
    `generic-decide`, `generic-negative`, `generic-dense`, `generic-conjunction`.
  - `Forcing.Logic 𝒮`: `ValidName B`; `AtOrder B R z order`: `Regular` (`lower`, `closed`),
    `implication-regular`, `negative-regular`, `false-regular`, `conjunction-regular`, `AllNames`,
    `all-regular`; D3 ground instance `Cond`, `Name♯`, `Below♯`, `memF`, `eqF`, `site`, `vec`,
    `lookup-vec`, `kripke≡`, `all≡`, `filter U f`, `Ground K ν` (`Adm`, `term-vec`, `frame`),
    `WithSeparation separate nr U 𝒢` (`meet`, `meets K ν`).
  - `Forcing.FormulaRegularity 𝒮`: `WithOperations ops .AtOrder B R z order` (`module Logic`,
    `module Codes`) `.WithConstants K ι constants` (`module Compiled`, `Named`,
    `regular φ γ named`); `FromZFC model sheafS`.
  - `Forcing.FormulaInference 𝒮`: `AtOrder B R z order .WithConstants K ι`: `module Compiled`,
    `implication-intro`, `implication-elim`, `Witnesses`, `existential-from-density`,
    `existential-density nr`, `disjunction-from-density`, `disjunction-density nr`.
  - `Forcing.GenericQuotient 𝒮`: `WithOperations ops` (`Equivalence`, `Names`, `Supports`)
    `.AtFilter B R z order U filter` / `.AtGeneric … generic`: `ValidName`, `isSetValidName`, `𝒻`,
    `NameEquality`, `NameMembership`, `congruence`, `Carrier`, `value`, `membership`, `structure`,
    `value-equality`, `value-membership`, `representative`, `point`.
  - `Forcing.GenericExtensionality 𝒮`: `defined-witness`, `defined-bad`; `WithOperations ops
    .AtGeneric nr B R z order U generic`: the quotient names above, `positive-above`,
    `accepted-above`, `member-entry`, `equal-at`, `EntryValue`, `value-entry-reading`,
    `value-extensional`, `extensional`.
  - `Forcing.Truth 𝒮`: `WithOperations ops .AtGeneric nr B R z order U generic`: the quotient names,
    `extensional`, `value-entry-reading`, `names`, `values`, `EnvVal`, `env-cons`, `env-values`,
    `lift-environment`, `names-vec`, `.WithConstants K ν` (`module Compiled`, `module Model`,
    `termName`, `agree`, `gt-truth`, `forcing-truth`, `canonical-truth`), `lift-formula`,
    `literal-truth`.
  - Generic layer for new work: `Forcing.Doctrine.Frame` (`NegLogic`, `Site`, `Frame`, `Filter`,
    `oneSite`, `oneFrame`), `.Regular F` (`Pred`, `Neg`, `Reg`, connectives, `Doctrine memReg eqReg`
    with `forcing` and `boolean`), `.Generic F` (`Meets`, `AtGeneric`: `generic`, `truth`),
    `.Realize` (`sheafLogic`, `Names … .WithConstants ι .WithResizing nr …`: `realize`),
    `.Quotient` (`AtFilter`: `Congruence`, `Q`, `𝒬`, `WithConstants … classes`; `AtGeneric …
    .Into 𝒮 ι𝒮`: `forcing-theorem nr h`).
- Not done: the consumers above the core (pilots only, decision 32); `QuotientNameEquivalence` and
  `QuotientPresentation` (Track A left them for the sheaf quotient; port against
  `GenericQuotient`); the value morphism of probe P1 (`Probe2.Values`) as the D3 replacement of the
  Boolean-value and ultrafilter modules (stage 3); `Logic` at 1.69 s spends about 1.0 s in the two
  atom readings of the admissibility witness (`reads-∈`, `reads-≈`: a `MemForce`/`EqForce` with
  differently spelled arguments is unfolded, C-1).

## Wave 2 log

- Port-now set of `dev/forcing-categorical-architecture-2026-10.md` (31 modules: the 30 `Forcing.*`
  modules and `K11.GenericBridge`), all checked in dependency order, `--safe`, no postulates, holes
  or pragmas; the four Track B pilots and `FoundationForcing` (its leftover `rec₁ target-isProp`
  sites became `recΩ target`, E-8) are included. Lines: 3,758 nonblank legacy, 3,818 ported.
  Decision 36. Atoms: `nr` only where `lem` was and is still consumed (`existential-density`,
  `disjunction-density`, `byCases♯`); new atom-free: `PowerForcing`, `ExtensionalityForcing`.
- Gate (`measure.py`, two cold runs each, minimum, same-session legacy control, mostly one other
  Agda process running; bound 1.1× or legacy + 0.3 s under 2 s): module sum 22.68 s legacy against
  22.54 s ported (0.99), no module above its bound. Largest gains `SeparationSchema` 0.82 to 0.40 s,
  `FoundationForcing` 1.35 to 0.83, `CheckBounded` 1.80 to 1.10 (Kripke `implication-elim`, no
  regularity arguments). Highest ratios, within the +0.3 s allowance: `RegularOpenExamples` 0.16 to
  0.22, `NamePowers` 0.26 to 0.36, `NameUnions` 0.06 to 0.08, `RegularOpenDensity` 0.93 to 1.17,
  `CheckFormulas` 0.36 to 0.45; `CompletionCertificate` 2.77 to 2.99 (1.08). Gate files in the
  session scratch `sheafify/wave2/` (`W2-gate.txt`, `mods.txt`, tools `ck.sh`, `w2fix.py`,
  `impelim.py`, `gate.sh`).
