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

37. `Forcing.ExtensionModel 𝒮` replaces `ExtensionTheory` and the other `Extension*` (layer 3).
    `WithOperations reflect realize ground-extensional pairing separate unite power induction collect
    infinity sheafS` (no well-order; `sheafS` last, decision 21) `.AtGeneric nr B R z order U generic`
    exports the `Truth` quotient names (`ValidName`, `Carrier`, `value`, `membership`, `structure`,
    `value-equality`, `value-membership`, `representative`, `point`, `extensional` (explicit
    arguments), `value-entry-reading`, `names`, `values`, `EnvVal`, `env-cons`, `env-values`,
    `lift-environment`, `names-vec`, `lift-formula`, `literal-truth`, `module WithConstants`), and
    `module Theory`, `sheafQ`, `GT-⊤`, `modelsZF`, `hasEmpty`, `hasPair`, `hasUnion`, `hasPower`,
    `hasSeparation`, `hasReplacement`, `hasCollection`, `hasInfinity`, `hasFoundation` (the
    `OrdinaryOperations.FromTheory` forms) and `FoundationWitness` (= `Foundation.Minimum` of the
    extension). Choice is a nested module: `.WithChoice well-order` gives `modelsZFC`, `hasChoice`,
    `hasUniqueChoice`, `ordinaryZFC`. A consumer of legacy `ExtensionTheory.WithOperations … wo` drops
    `wo` from the application, appends `sheafS`, and reads choice from `Extension.WithChoice wo`; a
    consumer of `ExtensionInfinity` (ZF only) needs no choice at all. `AtPoint nr B R z order π` is
    `AtGeneric … (Point.U π) (Point.generic π)`; `Point` has the constructor `mkPoint`. Measured: the
    choice part as a second module layer over the ZF layer cost 1.85 s against 0.82 s for one layer
    with the nested `WithChoice` (cold module time; `DeadCode` and copies, no definition above 35 ms).
    Removed hand-built names with no successor here: `emptyName`, `pairName`, `orderedName`,
    `ordered-name-value`, `source-value`, `CheckedValue`/`checked-membership` (moved to
    `GroundEmbedding.AtGeneric`, the only consumer). `FOL.ZFModel.isZFModel` is not emitted: it needs
    numerals with `NumeralSuc`, ω as their set and `WellFounded♯` foundation, a bridge module of its
    own (no consumer yet).

38. Membership and equality of the generic extension are negative (`Gt`, decision 31). A consumer
    that read them positively uses `GroundEmbedding.AtGeneric`'s `member-at s t p hp forced`
    (`gt-in`), `member-witness s t T member k` and `equal-witness s t T equal k` (into a null `T`,
    by `stable♯ nr` and `gt-out`); `GroundEmbedding.injective` is proved this way.
    `GroundEmbedding.WithOperations` appends `sheafS` (after `infinity`); its `Extension` is
    `ExtensionModel.WithOperations…AtGeneric` (ZF layer) and it owns `CheckedValue`,
    `checked-membership`. `CheckForcing.FromTheory` now passes `sheafS` to `WithOperations` (its
    exports took `sheafS` as an extra argument before).
39. One instantiation chain for the extension (C-31). Every consumer reaches the quotient through
    `GroundEmbedding.FromZFC`/`FromTheory` at the same `model` (directly or through
    `GenericFunction`, `PossibleValueTruth`, `NameValueGraphs`, `CohenFamily`); then two structures
    reached by different modules are equal by `refl` at no cost, membership agreements are `λ _ _ →
    refl`, and `QuotientPresentation` is not needed (`CohenFamily`, `CohenNotCH`,
    `CohenGroundBoundary` dropped it; `CohenFamily`'s `Extension` is `GenericFunction`'s, its choice
    part `module Choice = Extension.WithChoice hasWellOrder`; `NameValueGraphs` likewise exports
    `Choice`). Measured: with `NameValueGraphs` on `GroundEmbedding.WithOperations` over its own
    `OrdinaryOperations.FromZFC` copies, `structureᶜ ≡ structureⁿ` by `refl` did not finish in 100 s;
    through `GroundEmbedding.FromZFC` it costs below 10 ms (`CohenOrdinals` 0.38 s).
40. I-7 at the quotient: write the endpoints of `subst ⟨_⟩♯ p x` (or route it through a helper
    with a named statement) when they are statements over the extension, and split `Ω♯⁺≡ (recΩ …)
    (λ …)` into typed helpers. Measured (definition profiles): `NameValueGraphs` `include` past
    300 s to 66 ms, `output-pair` 2,972 to below 10 ms; `CohenFamily` `law`/`injective` past 100 s to
    0.7 s (`entry-law` with `RowFiber`); `GroundEmbedding` `checked-value-reading` 13,841 ms to below
    10 ms. A statement passed between modules keeps the producer's named type: `CohenNotCH` exports
    `NotContinuum` (from `Continuum.FromZFC.not-continuum`) and defines `OnSecondHartogs`'s
    `NotContinuumSentence` as `OnCardinal`'s; `CohenGenericConsequences` reuses them and spells its
    own sentences and readings with one explicit empty map `⊥₀-rec {A = ZFStructure.S
    Extension.structure}` and `sheafTruth (ZFStructure.S Extension.structure)`: 17.9 s to 0.81 s.
41. Name a heavily used extension structure once as a definition (`K11.LGeneric`: `model :
    ZFStructure …; model = Extension.structure`) and pass that name to every module application and
    statement. A definition is not inlined in bodies; a copy (also a `renaming` of a copy) is (C-31).
    Measured on one fact (`model-hartogs-law`): 901 ms with the renamed copy, 54 ms with the
    definition; `LGeneric` 17.9 s to 2.3 s.
42. Δ₀ absoluteness along a transitive embedding is generic: `Geology.GroundTransfer.Embedded 𝒯 ι ιᵀ
    g g-con g-∈ g-≈ members` (`Pullback.Along` + `Morphism.preservation`, as `FOL.Absoluteness`)
    gives `transfer`; `GroundTransfer` no longer goes through `forcing-truth`, `CheckAbsoluteness`,
    `FormulaRegularity`. Spell `sheafTruth (ZFStructure.S 𝒯)` as in `Pullback`: a private alias `T =
    ZFStructure.S 𝒯` made two `Semantic` hyperdoctrines meet (past 60 s; 0.76 s without it).
    `GroundTransfer.AtGeneric.Truth` also exports `sheafQ` and `module WithChoice`; extension models
    over it are `Truth.WithChoice.ordinaryZFC hasWellOrder` (no structure path, `SmallForcing.Vmodel`).
43. A fact re-exported from another chain keeps the producer's named statement (C-31, decision 40):
    `K11.LCohen` states `GenericFunction`, `CohenRealFamilyInjection`, `EmbeddedOmegaNatural`,
    `CohenRealFamilyPower` as `CohenFamily`'s `GenericFunctionLaw`, `FamilyInjection`,
    `EmbeddedOmegaNatural`, `FamilyPowerLaw` (same structure by decision 39, so the same
    propositions); `K11.LCohenGroundBoundary` states its witnesses over the supplier's
    `Extension`/`Ground`. Restating them over `model` through `OrdinarySemanticInvariants` walled
    (past 40 s each; `Fibers.Family` over `Choice.ordinaryZFC` is compared field by field).

44. `Doctrine.Generic`: `Meets memReg eqReg 𝒻` with `G-meets₂ : (a b : S.Pred n) …` and `G-meets : (ψ : Formula K (suc n)) …` through `⟦_⟧`; `Decides 𝒻`, `meets₂ : Decides → G-meets₂`; `Quotient.AtGeneric` takes `Meets memReg eqReg 𝒻`. Supersedes section B on `G-meets₂`.
45. `Forcing.Point 𝒮 .AtOrder B R z order`: `NamedEnv`, `Meeting`, `record Meets U filter (decide; meets)`, `record Point (U; filter; meets)` with `mkPoint`, `FromGeneric separate nr U generic .meets`. `Logic.WithSeparation` deleted; `Logic` imports neither `NullResizing` nor `Definability`.
46. One `Forcing.Truth`, three layers. `AtOrder nr B R z order .WithConstants K ν` (ν : K → Name♯): `Compiled`, `memReg`, `eqReg`, `⟦_⟧ᴾ`, `⟦_⟧ᴰ`, `agree`, `negative`, the only definitions of these (one chain, decisions 39/41; `frame`/`Pred` come from `Logic.Ground K ν`, spelled with the same `B R z order`). `AtMeets nr B R z order U filter m` is primary (quotient names, `names` … `lift-formula`, `WithConstants` with `gt-truth`, `forcing-truth`, `canonical-truth`, `literal-truth`); `AtPoint … π = AtMeets … (Point.U π) (Point.filter π) (Point.meets π)`. `Truth.AtGeneric` is removed (its only consumer was `ExtensionModel`). L4a's `TruthAtOrder.agda` is not a separate module; `Values.Boolean` consumes `Truth.AtOrder`.
47. Values: `Forcing.Values F` (frame-generic `Codes`, `AtCodes`: `value`, `codes : Iso Code (Pred 0)`, `⊤ᶜ/⊥ᶜ/∧ᶜ/⇒ᶜ/∨ᶜ`, `value-*` laws, `value-top`, `valid-top`, `AtFilter.factor/top-true`, `AtDoctrine.law-*`); `Forcing.Values.Ground 𝒮 .AtOrder separate B R z order K ν` (`Witness`, `Select`, `RegularOpen extensional power .algebra`, P-site codes `Pt completion`); `Forcing.Values.Boolean 𝒮 .WithOperations … .AtAlgebra nr B L Cm Kc R reading .WithConstants K ν` (`algebra` with `Code = Pt B`, `top : ⊤ᶜ ≡ ⊤ᴮ`, `validity-reading`); both `coded` opaque. `pairing-top` is the shape of every axiom top.
48. `ExtensionModel.WithOperations … .AtOrder nr B R z order` holds the generic-free table `valid : (a : ZFAxiom) → Valid (zfSentence a)` and `.WithChoice well-order .valid-choice`; `AtMeets` applies GT-⊤ to it. Export lists of `AtMeets`/`AtPoint`/`AtGeneric` as decision 37; `AtGeneric` additionally re-exports `extensional`, `value-entry-reading` from `GenericExtensionality.AtGeneric` (same quotient chain).
49. `Validity.valid-true U filter φ` takes the filter.
50. Points in conversion positions (decision 28): a consumer that constructs its point applies `AtMeets … U filter meets` to the components; `AtPoint` only for a point that is a module parameter. Legacy-shape facts are named lemmas over `U` (`accepted : U (fst (value φ (names γ))) ≡ Truth U (Forces φ (names γ))`, then `accepted ∙ forcing-truth`); the inline composition over `Point.U π` walled past 40 s, the named form 10 ms (session scratch `sheafify/layer4b/OrdinaryQuotient.{full,accepted}.agda`). Using `AtMeets` on components should remove the conversion entirely: estimate, to be measured.
51. `UltrafilterPoint.AtAlgebra reflect realize extensional separate nr B L Cm Kc R reading`: `order`, `z`, `Principal P h regular` (`⋁P`, `upper`, `attained`, via `BooleanDensity.OnSet.sup-dense`), `decide`, `Fullness`, `AtUltrafilter U filter decides fullness .point`, `FromValues value value-reading .fullness`. `decides` is a hypothesis only (C-23).
52. K13: `OrdinaryQuotient.FromZFC model sheafS nr .AtAlgebra … .AtUltrafilter U filter decides` with no `fullness` parameter: fullness is supplied inside from the rebased `FormulaFullnessConstruction … WithWitnesses hasCollection hasWellOrder .fullness` (shape `∥ Σ t. Name B t × value φ (t ∷ γ) ≡ value (∃̇ φ) γ ∥♯`) through `UltrafilterPoint.FromValues` at `Values.Boolean`; `literal-truth` restated in value form through `accepted`. Witnesses `boolean-model-truth`, `literal-truth`, `modelsZFC`, `ordinaryZFC` keep their names; `modelsZFC` and `ordinaryZFC` keep their statements, and `boolean-model-truth`/`literal-truth` take the valid-name environment directly (`boolean-value φ γ` for legacy `boolean-value φ (names γ)`) with `∥…∥♯[ ℓ ]` for `∥…∥₁` (legacy took `model lem`; ported `model sheafS nr`). `FormulaFullness` and `OrdinaryUltrafilter` get no successor. The scratch `fullness` parameter is not acceptable for the `ordinary-truth` remap.
    Implementation (wave 4b): the value map of `Values.Boolean` is indexed by environments of names (`Env ν n`), so `UltrafilterPoint.FromValues` takes `value : Formula Name♯ n → Env (λ (x : Name♯) → x) n → Pt B` and `value-reading … ρ p hp : ((p , fst hp) ≤ᴮ value φ ρ) ≡ Named.Forces φ (Logic.vec ρ) p`, and its `fullness` hypothesis is `∥ Σ[ x ∶ Name♯ ] value φ (cons (λ (x : Name♯) → x) x ρ) ≡ value (∃̇ φ) ρ ∥♯[ ℓ ]` (the L4b `Vec S`-indexed form cannot be instantiated with `Values.Boolean`). `FormulaFullnessConstruction.WithOperations … .AtAlgebra nr B L Cm Kc R reading .WithConstants K ν` exports `value`, `⟦_⟧ᴾ`, `_∋_`, `value-reading`, `Fullness φ ρ` in that form and `.WithWitnesses collect wellOrders .fullness` (opaque); its pool is collected over the definable set of conditions that force some named instance (no image of the value map, no `valueFormula`), and the existential bound is `value-∃-ub/lub`. `BooleanMixing.…OnSelection W supported φ .WithConstants K ν .branch-member` is the mixing lemma on codes (`value ψ (s∷ρ) ∋ c ≡ value ψ (mixed∷ρ) ∋ c` below a selected `p`, by `FormulaCongruence.forces-congr-below`); `FormulaBooleanCongruence`/`FormulaBooleanQuantifiers` have no successor. `OrdinaryQuotient` is stated at variable level, `WithOperations reflect realize extensional pairing separate unite power induction collect infinity sheafS wellOrders nr`, and `FromZFC model sheafS nr` is the one application `module AtAlgebra … = WithOperations.AtAlgebra … B L Cm Kc R reading` (an `open WithOperations … public` copy cost 1.98 s against 0.99 s). `WithConstants K ν` adds `boolean-value φ γ = value ⟦ φ ⟧ᴾ (λ i → lookup i γ)` (environments of valid names, not `names γ`) and `accepted`.
    Measured walls (C-31, decision 50): the ∃ law of `Values` typed at Truth's `⟦ ∃̇ φ ⟧ᴾ` (`value-∃-ub ⟦ φ ⟧ᴾ ρ` against `Values.Ground`'s `D.∃ᶠ`) 88.9 s; routed through `value-in`/`value-out` with a local `Doctrine.Regular (Logic.Ground.frame K ν) using ( ∃ᶠ )` 31 ms. Reading lemmas between the `Values.Boolean` and `Truth` chains with explicit statements at `FromZFC` level (concrete `Sets.*`) walled past 60 to 300 s (3 to 8 GB); the same at `WithOperations` level 11 to 35 ms. `accepted` with an inline `where` reading and `Filter.proper filter _ u` walled past 60 s also at variable level; as named `member`/`forward`/`backward` lemmas 20 to 35 ms.
53. L5 does not absorb fullness: fullness is what makes the ultrafilter a point (layer 4). `UltrafilterConsequence` consumes the closed `OrdinaryQuotient.AtUltrafilter` and K12b.
54. `OrdinaryQuotient.…AtUltrafilter` exports `sheafQ` and `GT-⊤ : (φ : Sentence) → V.Valid φ → ⟨ Pure._⊨_ [] φ ⟩♯` (stated for a variable sentence, `ExtensionModel.AtMeets`'s), both in its `Extension` and public; `GroundEmbedding.…AtGeneric.Extension` adds `GT-⊤` (it had `sheafQ`). A concrete sentence is reached by applying GT-⊤, never by restating it at that sentence (L5 wall 4).
55. Decision 41 for the R2 Cohen chain (C-31, one chain). `CohenBooleanRows.…OnCardinal` defines `B`, `R`, `z`, `order`, `reading`, `b`, `hb` once (from its `Density`/`Weighted`); `CohenBooleanGraph`, `CohenBooleanFibers`, `CohenBooleanSeparation`, `CohenBooleanNotCH`, `K11.CountableCohenPresentations` take them from `Family`, never from `Family.Density` or `Family.Weighted`. Re-exports are `open M public using ( module X )`, not `module X = M.X using (…)` copies (`Checks`, `Density`, `Family`, `Graph`, `Cohen`, `Weighted`), so every statement in the chain names the same copy. `Fibers`' `Compiled` is its own `FormulaInference` chain at these `B R z`; `Forces` is opaque, so cross-chain uses (`BooleanEntryValues`, `BooleanFiberRules`, `BooleanContinuum`) compare arguments only and the legacy `from-X = id` coercions are unnecessary (removed in `Fibers` and `NotCH`). Measured (definition profiles, ms): `Fibers` `entry-member-reading` 894 → 298 (legacy 651), `row-inclusion` 527 → 76 (391); module `Fibers` 3.22 → 1.38 s, `Graph` 1.83 → 1.53 s. `Graph.row-membership` is two maps under `Ω♯⁺≡` instead of `cong (λ Q → Dense Q p) (funExt …)` (462 → 244 ms).
56. R2 ¬CH is one validity fact. `CohenBooleanNotCH.FromZFC model sheafS nr .OnCardinal κ .WithReading reading` exports `valid : ⟨ Hartogs κ H ⟩♯ → Validity.AtOrder.Valid 𝒮 B R (fst (Lattice.⊥ᴮ Algebra.lattice)) notContinuumSentence` (`noName`, `WithConstants … .not-continuum` as legacy). `CohenBooleanValues.…WithReading reading` holds the value form at `CohenCompletion`'s algebra: `noName`, `ε : Env noName 0`, `value φ = Values.Boolean…WithConstants ⊥₀ noName .value ⟦ φ ⟧ᴾ` (environment `Env noName n` for legacy `Vec S n`), `not-continuum-top : ⟨ Hartogs κ H ⟩♯ → value notContinuumSentence ε ≡ ⊤ᴮ` by `validity-reading`, and re-exports `valid`. Model facts (`CohenOrdinaryNotCH`, `K11.CountableCohenPresentations`) apply GT-⊤ through a private lemma at a variable sentence and one `refl` sentence path `notContinuumSentence 𝒮 ≡ notContinuumSentence structure`. The extension structure is a definition (`structure = Quotient.structure`, decision 41) and its semantics is spelled `FOL.Semantics.At structure (sheafTruth (ZFStructure.S structure)) ⊥₀ (⊥₀-rec {A = ZFStructure.S structure})` (decision 40). Measured walls: GT-⊤ against `notContinuumSentence structure` with `structure` re-exported as a copy, past 150 s and 4.7 GB; with the definition 42 ms. `K14.LCohenModel`'s abstract `not-continuum` typed `⟨ Continuum structure ⇒̃ ⊥̃ ⟩♯` 3.9 s, typed by the named `NotContinuum` below 10 ms (so also `K14.LCohenContinuum`'s `NotOmegaContinuum`, `NotGeneralizedContinuum`); `K15.SemanticIndependence` with `sheafTruth _`/`⊥₀-rec` in the record field 4.0 s per Cohen record, with the explicit spelling and a `subst` along a sentence path (`along`) below 10 ms.
57. K14/K15 L instances take `(nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ)` for `lem : LEM (ℓ-suc ℓ)` (decision 26): `ground = K10.LOrdinaryZFC.ordinaryZFC nr Ω♯r`, sheaf property `isSheafL`. `K14.LCohenModel` re-exports `structure`, `Carrier`, `modelsZFC`, `ordinaryZFC`, `sheafQ`, `negativeSentence`, `Model` from `CohenOrdinaryNotCH` (one chain); `inhabitant`, `equality-reflects`, `equality-realizes` are the fields of `ordinaryZFC`. `K11.CountableCohenPresentations.FromZFC model sheafS nr enumeration covers` (`covers` in `∥ … ∥♯[ ℓ ]`): both generics come from `K11.GenericBridge … .WithSeparation hasSeparation .AtOrder` (the construction behind `K11.LGeneric.OnPositiveOrder`), the Boolean one on B⁺ = `CohenBooleanRows`'s `B R z order` with base `Density.principal Cohen.base` (owner decision); `boolean-not-continuum` is GT-⊤ of `CohenBooleanNotCH`'s `valid` at that generic. `K11.CountableRegularOpen` and `CohenQuotient` have no successor.
58. Deleted exports with no consumer in `current/` or `next/` and no acceptance witness (M-14; one-line re-applications at the `next/` spelling):
    - `CohenCompletion.…OnCardinal`: `Values`, `Logical`, `Quantifiers`, `Sentences` = `Forcing.Values.Boolean.WithOperations 𝒮 (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model) Operations.extensional Operations.hasPair Operations.hasSeparation Operations.hasUnion Operations.hasPower .AtAlgebra nr B lattice complement complete R (Orders.entry-reading B) using ( module WithConstants )` (the value laws are in `WithConstants`); `FormulaPools`, `Maximum.WithConstants K ν` = `Forcing.FormulaFullnessConstruction.WithOperations 𝒮 … .AtAlgebra nr B lattice complement complete R (Orders.entry-reading B) .WithConstants K ν using ( Fullness; module WithWitnesses )`; `SentenceMaximum`, `sentence-fullness φ` = that module at `⊥₀ noName`, `.WithWitnesses Operations.hasCollection (Forcing.OrdinaryWellOrder.FromZFC.hasWellOrder 𝒮 model sheafS nr) .fullness φ ε` (statement `Fullness φ ε`, decision 52's form).
    - `CohenBooleanNotCH.…WithReading`: `value`, `not-continuum-top` (now in `CohenBooleanValues`, decision 56; NotCH 1.63 → 1.01 s without them).
    - `CohenOrdinaryNotCH.…AtUltrafilter`: `inhabitant = OrdinaryZFC.point ordinaryZFC`; `equality-reflects`/`equality-realizes` = the fields of `ordinaryZFC`; `not-continuum-top` (legacy boolean-value form at the quotient) = `CohenBooleanValues.…not-continuum-top` at the same algebra.
59. `Forcing.PushPoint.FromZFC model sheafS nr .AtOrder P T w given` (B⁺ = RO(P) from `RegularOpenDensity`, re-exported `B R z order principal`): `forward U u = (u ∈ˢ B) ∧̃ Truth U (λ p → p ∈ˢ u)`, `backward U p = Positive P w p ∧̃ U (principal p)`; `Push U generic` (`recover`, `image-filter`, `pushed : Generic B R z (forward U)`), `Pull U generic` (`local`, `preimage-filter`, `pulled : Generic P T w (backward U)`); `pushPoint : (U) → Generic P T w U → Point` on the B⁺ site and `pullPoint : (U) → Generic B R z U → Point` on the P site, both `mkPoint` of the filter and `Point.FromGeneric.meets`; `source-roundtrip`, `target-roundtrip` with the legacy statements (abstract); `WithConstants K ν` (`ν : K → ValidName P`) re-exports the P-site `value`, `⟦_⟧ᴾ`, `Compiled` and has `AtGeneric U generic .generic-value φ ρ : Truth U (Compiled.Forces φ (vec ρ)) ≡ forward U (fst (value ⟦ φ ⟧ᴾ ρ))` (valid-name environments `Env ν n`; no name translation, decision 3). A B⁺-point does not give a P-generic (an ultrafilter meets only regular definable families), so `pullPoint` takes a B⁺-generic. The backward meeting uses `Witness D u = ∃̃ p. Positive P w p ∧̃ ((p ∷ u ∷ []) ⊨ graphFormula ∧̃ D p)` with the graph formula read directly (`principal-only` decodes, `principal-total` encodes): no graph-equality lemma, no `reflect`, no successor of `RegularOpenMapSyntax`; cones are defined by `principalFormula` with reading `Ω♯⁺≡ (λ h → h) (λ h → h)` (decision 14). `RegularOpenRefinement`'s `refine`/`refine-two` and the map lemmas are private here.
60. `forcing-value` lives in `Forcing.Values.Ground.AtOrder separate B R z order K ν .RegularOpen extensional power .WithTruth reflect realize pairing unite nr` (`AtOrder` and `RegularOpen` stay atom-free; `WithTruth` applies `Truth.WithOperations.AtOrder.WithConstants` with the same `separate`/`power` and re-exports `⟦_⟧ᴾ`, `Compiled`, `principal`): `forcing-member φ ρ c : Compiled.Forces φ (vec ρ) (fst c) ≡ value ⟦ φ ⟧ᴾ ρ ∋ c` (`agree` then `reads`) and `forcing-value φ ρ c : … ≡ (principal (fst c) ≤ᴮ value ⟦ φ ⟧ᴾ ρ)` (then `principal-bound`), for `c : Cond` (legacy: `p`, `Positive P w p`, `γ : Vec S n`, `Named P γ`). Values.Ground 0.29 → 0.36 s; its 30 dependents recheck unchanged.
61. E-1/I-7 at the value map: `generic-value` written as one `Ω♯⁺≡ (λ t → snd (value …) , map♯ … t) (λ { (_ , t) → map♯ … t })` with a `where` lemma did not finish in 120 s (killed at 700 MB); each piece as a separately typed definition (membership of `fst (value …)` in `B`, the member path, either direction) checked in milliseconds, and the final form with typed private `member`/`into`/`out` costs 19 ms each.
62. `Forcing.NonseparativeExamples.FromZFC model sheafS nr` ports `TrivialForcingExamples`: `OnSet B b hb` (`order`, `U`, `generic` abstract; `Extension`, `Ground`, `Fixed` and its `onto … Transport` from `InternalGenericRealization`, one chain), `GenericCorrespondence = PushPoint.AtOrder B R B order using ( … )`, `BooleanQuotient = ExtensionModel.WithOperations … .AtPoint nr … (pushPoint U generic) using ( Carrier; structure; value; modelsZF; GT-⊤; module WithChoice )` (legacy: the name-translation quotient at the image generic); `AtPoint p` (`only` by `rec≡`); `TwoConditions` re-exports `distinct`, `identified` from `RegularOpenExamples.TwoConditions nr`. `Trivial`/`Example` applications of `OnSet` are restricted with `using` (decision 29).

63. `Forcing.ValueLaws 𝒮 .WithOperations reflect realize extensional pairing separate unite power .AtAlgebra nr B L Cm Kc R reading` is the compiler witness (remap `compiler`): `Interface = Compatibility.FormulaLaws.AtAlgebra 𝒮 extensional B L Cm (Name B)`, `noName : ⊥* → Interface.Name`, `value φ ν = Values.Boolean…WithConstants ⊥* noName .value ⟦ φ ⟧ᴾ (env ν)` with `env` recursive through `cons` (so `env (σ ∷ ν)` is `cons noName σ (env ν)` definitionally and the quantifier laws need no transport), `codes` re-exported from `Values.AtCodes` (`Iso (Pt B) (Pred 0)`), and `laws : Interface.AtValues.InterpLaws Atomic.equality Atomic.membership value` with the atomic values of `Forcing.AtomicBoolean` (its first consumer). Proofs at positive conditions: `∧` by `∧̃-glb`; `⇒` by `⇒̃ᴮ-curry`/`⇒̃ᴮ-mp` and `positive-bound`; `∨` by Kripke negation = Boolean complement (`refute`, `clash`) and De Morgan; quantifiers by `value-∃-ub/lub`, `value-∀-lb/glb` through a `value-out`/`value-in` round trip (definitional `.fst`, decision 52); bounded quantifiers through `row-∃`/`row-∀`. Differences from legacy `FormulaCompilerAlignment`: no `FromZFC model lem` (re-application: `module AtAlgebra B L Cm Kc R reading = WithOperations.AtAlgebra (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model) Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower nr B L Cm Kc R reading` with `Sets = OrdinaryOperations.FromTheory 𝒮 equality-reflects models sheafS`, as `OrdinaryQuotient.FromZFC`); no `AtNames IsName names-agree` (fixed at `IsName = Name B`; any `IsName ≡ Name B` pointwise transports the record); `interp`, `describes`, `codeOf` dropped (owner decision); `codes` is the value-code isomorphism, not the legacy `Env k → Vec S k` projection. `Compatibility.CompilerInterface` now has no consumer in `next/` (M-14 candidate).
64. E-1, I-7 and C-4 at atomic values: `code-ext` with inline lambdas over where-bound `s t` cost 270 ms (`law-∈`) and 250 ms (`law-≐`); one typed `atomic φ ν u reading` at a variable formula plus `member i j ν s t p q` (argument paths in, `membership s t` out) costs 30 + 80 ms. `row-∃`/`row-∀` comparing `membership (fst (lookup zero (σ ∷ ν))) …` with `membership (fst σ) …` unfold `membership` into its `supᴮ` of a separated condition set (A-1, C-1): 290 ms each; with `member … (fst σ) (fst (lookup i ν)) refl (env-lookup i ν)` 24 ms. Module 2.36 → 1.22 s.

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

## Wave 3a log

- EXTENSIONMODEL READY (2026-10-11): `Forcing.ExtensionModel` (all 15 axioms through GT-⊤ and
  `OrdinaryOperations.FromTheory`, API in decision 37), with `Forcing.Point`, `Forcing.Validity`,
  `Forcing.OneCondition` (P = 1 instance) and the validity modules it needs: `UnionForcing`,
  `MinSelection`, `NameChoices`, `ChoiceForcing`, `ChoiceSchema`. All `--safe`, checked. Gate
  (measure.py, two cold runs, minimum, same-session legacy control): `ExtensionModel` 0.95 s (138
  lines) + `Point` 0.00 (12) + `Validity` 0.03 (20) = 0.98 s and 170 lines against the eight
  `Extension*` modules 11.72 s and 826 lines (0.08×, 0.21×). Ported: `UnionForcing` 0.67 to 0.68,
  `MinSelection` 0.21 to 0.27, `NameChoices` 0.40 to 0.45, `ChoiceForcing` 0.82 to 0.79,
  `ChoiceSchema` 0.83 to 0.85 (all within bound). `nr` enters `ExtensionModel` only as the argument
  of `Truth.AtGeneric` and of the per-axiom validity lemmas that take it; `ChoiceSchema`'s
  `disjoint-out`/`use` no longer take `nr` (decision 36).
- Ported the non-geology, non-L modules of PORT-after-L3 against `ExtensionModel` (22 modules
  with the five above; all `--safe`, checked; no postulates, holes or pragmas): `GroundEmbedding`,
  `GenericFunction`, `GenericName`, `PossibleValueTruth`, `CheckRelationName`,
  `CheckRelationForcing`, `NameValueGraphs`, `ExistentialExamples`, `InternalGenericRealization`,
  `NoNewOrdinals`, `CCCSetCover`, `CCCCardinals`, `CohenFamily`, `CohenNotCH`,
  `CohenGenericConsequences`, `CohenOrdinals`, `CohenGroundBoundary`. Decisions 38 to 40. Lines:
  2,870 nonblank legacy, 3,037 ported (`NameValueGraphs` +65: the pair-name readings that lived in
  `ExtensionOperations`; `GroundEmbedding` +49: `CheckedValue` and the `Gt` helpers).
  Other changes: `InternalGenericRealization`'s fiber is `extract sheafS` (null by `sepSheaf
  sheafQ`); `NameValueGraphs` uses a null ground path `_≡ᴳ_` (`null≡`), `GraphReading` at
  `ℓ-suc (ℓ-suc ℓ)` and `exists` in `∥ … ∥♯[ ℓ ]`; `CohenFamily.row-injective` by `byCases♯ nr`.
- Gate (`measure.py`, two cold runs each, minimum, same-session legacy control; one other Agda
  process running in most runs; bound 1.1× or legacy + 0.3 s under 2 s; files `g1-gate.txt`,
  `g1-next.json`, `g1-legacy.json` in the session scratch `sheafify/wave3a/`): no module above its
  bound. `ExtensionModel` 0.95 + `Point` 0.00 + `Validity` 0.02 = 0.98 s, 170 lines, against the eight
  `Extension*` 11.62 s, 826 lines (0.08×, 0.21×). Ported modules (legacy → ported, s):
  `GroundEmbedding` 10.64 → 2.46, `NameValueGraphs` 6.07 → 1.61, `CohenFamily` 4.88 → 4.52,
  `InternalGenericRealization` 3.85 → 1.46, `GenericFunction` 2.53 → 1.52, `NoNewOrdinals` 2.34 →
  1.53, `CohenNotCH` 2.23 → 2.18; the rest below 1 s, highest ratios within the allowance:
  `CohenGenericConsequences` 0.65 → 0.87, `CheckRelationName` 0.20 → 0.27, `CCCCardinals` 0.49 →
  0.63, `MinSelection` 0.21 → 0.26. Sum of the gated set 51.93 s legacy, 24.28 s ported (with
  `OneCondition` 0.17 s, new).
- Atoms: `nr` only where `lem` was and is consumed (`Truth.AtGeneric`, the per-axiom lemmas,
  `stable♯` in the `Gt` helpers, `byCases♯` in `CohenFamily`, `existential-density`); none new.
- Stopped here: the PORT-after-L3 list of this wave is complete. Not done: `CohenFamily` spends
  about 0.5 s each in `row-member`'s `law`, `forward`, `backward` (spelling of `Fibers`' semantics
  `At (ZFStructure.S structure)` against `At Carrier`, untested); `FOL.ZFModel.isZFModel` is not
  emitted (decision 37). Tools in `sheafify/wave3a/`: `ck.sh`, `try.sh` (check with definition
  profile, no interface deletion), `gate.sh`/`gate.py`/`mkentry.py`, `pathfix.py`, `extfix.py`.

## Wave 3b log

- Legacy profiles of the three copy walls (same-session control in the session scratch
  `sheafify/wave3b/legacy-tree`, `--profile=definitions` and `--profile=internal`, ms):
  - `K10.LOrdinaryZFC` (78 lines, 5,549 module ms): no definition above noise; internal profile
    `Deserialization` 3,389, `Serialization` 2,900, `InterfaceInstantiateFull` 1,538, `DeadCode`
    785, `Typing` 387. Mechanism A-5/M-6: 27 public module applications of the ordinary library at
    `𝒮ʟ` plus imports of `GroundEmbedding`, `GenericFunction`, `CohenFamily`. Consumers
    (`K11.LGroundTheory`, `K14.LCohenGround`, `K15.LContinuum`) use only `modelsZF`, `modelsZFC`,
    `ordinaryZFC`. Cure (M-14) applied: the 27 applications and their imports are deleted; ported
    module 5.26 s to 0.011 s (below). It no longer depends on the layer-3 modules.
  - `Geology.GroundDefinability` (49 lines, 11,986 ms): `ground-definable` 7,690, its `reading`
    3,947, `Miscellaneous` 3,105. Two mechanisms. (a) C-31: `ground-definable` substs the
    statement of `Definability`'s chain (`VCand.GroundPredicate`, a module copy over
    `Reflection.Truth.structure`) into a statement over GroundDefinability's own `GroundReflect`
    application; every leaf of the unfolded predicate compares two spellings of the extension
    structure. Taking the structure from `Definability`'s chain alone changed nothing (7,401 ms):
    the copy name in the module argument against the inlined body form is the wall. (b)
    `groundFormula 𝒮` against `groundFormula V` (`CandidateSyntax` takes the structure as a module
    parameter, so the two built trees are compared node by node): `reading` by `ground-reading`
    3,642 ms against 1,514 ms by direct evaluation. Cure, measured on the legacy copy: state the
    headline in `Definability.AtGeneric` as the producer's named statement (C-31): a module
    application `VSem = FOL.Semantics.At Reflection.Truth.structure ⊥₀ emptyV` beside `VCand` (same
    copy-form argument), `_⊨ⱽ_` re-exported from it, `Ground`, `formula-reading` at
    `CandidateSyntax.groundFormula 𝒮` (no second tree), `ground-definable-formula` (below 0.12 s);
    `GroundDefinability` only re-exports. Result: `GroundDefinability` 11,986 to 89 ms,
    `Definability` 1,947 to 3,261 ms (the new `formula-reading` 1,434 ms by legacy `refl`; in
    `next/` it is decision 14, `ground-reading` there costs 320 ms); pair 13.93 to 3.35 s.
  - `K11.LCohen` (166 lines, 27,272 ms, 7.3 GB peak): `Miscellaneous` 25,316, definitions
    `cohen-real-family-injection` 7,294, `cohen-real-family-power` 740, the two
    `embedded-*-hartogs-canonical` 627 and 615, `embedded-first-hartogs` 356. Prefix cuts (module
    ms, peak): through `module Cohen` 1,270 / 1.0 GB; adding `module Generic =
    K11.LGeneric.OnPositiveOrder …` 8,713 / 3.8 GB; all applications 11,128 / 4.4 GB; all but the
    final transfers 12,279 / 4.8 GB. Wall 1 (A-5, M-6, C-31 last bullets): `LGeneric` re-exports
    `ExtensionTheory.AtGeneric` unrestricted (`module Extension where open … public`), so every
    application of `OnPositiveOrder` copies the whole extension theory; 23 of its 39 ordinary-library
    applications have no consumer. Restricting `Extension` with `using` (the 25 names its users read):
    `LGeneric` 3,067 to 1,801 ms, `LCohen` 27,272 to 18,756 ms and 7.3 to 3.4 GB; deleting the 23
    dead applications: `LGeneric` 1,400 ms, `LCohen` unchanged. Wall 2 (C-31, two chains): the
    final transfers compare the `CohenFamily` chain's statements (`FamilyInjection`, a
    `FunctionSyntax` copy over its own `Extension.structure`) with `OrdinarySemanticInvariants` over
    `LCohen`'s spelling `Family.Extension.structure`. Neither the named `injection`/`TargetInjection`
    (13,111 ms) nor a body application of the lemma (12,591 ms) helped: the two chains themselves are
    the wall (legacy `LCohen` bridges four: `LGeneric`, `CohenFamily`, `CohenFamily`'s
    `GenericFunction`, `CohenNotCH`'s `CCCCardinals`).
- Cure plan for the port (applies decisions 23, 24, 29 and C-31):
  - `K11.LGeneric`: `module Extension = ExtensionModel….AtGeneric nr … using ( … )` with only the
    names its users read (decision 29), choice from `Extension.WithChoice`; delete the 23 unconsumed
    applications (M-14).
  - `K11.LCohen`: one chain. Take the extension, `Family` and the conclusion from the
    `CohenNotCH` chain (`Conclusion.Family`, `Conclusion.Extension`, which re-export `CohenFamily`'s),
    and drop `Theory.CohenFamily`, `QuotientPresentation`, `Agreement`, `Invariants`, `Transfer`
    wherever the layer-3 port makes the presentations coincide (all chains now end in
    `ExtensionModel.AtGeneric` at the same arguments); bridge to `LGeneric`'s `model` only where an
    acceptance witness needs it (`model-ordinary-zfc`, `model-not-continuum`), and through one
    generic invariance lemma per predicate (C-31). Readings `Ω♯⁺≡ (λ h → h) (λ h → h)` (decisions 14,
    24); named goals for `recΩ` (decision 23); `using` on every application (decision 29).
  - `Geology.Definability`/`GroundDefinability`: the producer's named statement as measured above.
  - Not yet decided: deleting `LCohen`'s exports without consumer or acceptance witness
    (`generic-coordinate(-unique)`, `generic-rows-split`, `ground-common-extension`,
    `ground-*-bound`, `ground-cohen-ccc`, `ground-embed-*`, `generic-function`,
    `cohen-real-family-*`, `embedded-*`) is an M-14 option that needs the owner; the port keeps them.
- Ported now (all imports already in `next/`): `K10.LOrdinaryZFC nr Ω♯r` (11 nonblank lines; legacy 78)
  and `K15.LContinuum nr Ω♯r` (44; legacy 42; `isSheafL` passed to the alignment modules, decision
  15). Gate (`measure.py`, two cold runs, minimum, same-session legacy control, bound 1.1× or legacy
  + 0.3 s under 2 s): `K10.LOrdinaryZFC` 5.26 to 0.01 s, `K15.LContinuum` 0.31 to 0.48 s (within
  the allowance). Atoms: both take `nr` (`StrongTheory.FromModel`, `L⊨ZFC`, alignment) and `Ω♯r`
  (`𝒮ʟ`). Gate files in the session scratch `sheafify/wave3b/` (`G1-gate.txt`, tools `gate.sh`,
  `lprof.sh`, `bisect.sh`, `pchk.sh`).
- (Withdrawn: the request for `names; EnvVal` in `GroundEmbedding`'s `Extension`. `GroundTransfer`
  no longer needs them, see below.)
- Phase 2 done: all 18 modules ported and checked in `next/` (`--safe`, no postulates, holes,
  pragmas or `Dec`/`lem`): 2,823 nonblank lines legacy, 2,719 ported. Decisions 41 to 43.
  - `K11.LGeneric` reaches the extension through `GroundEmbedding.FromZFC Ground.structure
    Theory.ordinaryZFC Ground.sheafS nr` (decision 39; its own `ExtensionModel` application over
    `LGroundOperations` made `LCohen`'s `refl` agreements wall past 120 s, since `ordinaryZFC` is
    abstract); 23 unconsumed applications deleted (M-14). `K11.LGroundTheory` keeps only the
    consumed applications (now with `CohenFamily`). `K11.LCohen` takes `Cohen` and the conclusion
    from `CohenNotCH`, `Family` from `Theory.CohenFamily`, no `QuotientPresentation`, invariance
    lemmas with `λ _ _ → refl`.
  - `Geology.GroundTransfer` restated through `Pullback.Along` (decision 42); `GroundDefinability`
    is a re-export of `Definability`'s named statement (`_⊨ⱽ_` from `VSem`, `Ground`,
    `formula-reading` by `Ω♯⁺≡ (λ h → h) (λ h → h)`, `ground-definable-formula`); `CohenGround`
    reads the generic set from `GenericName` directly; `SmallApproximation` reads membership with
    `member-at`/`member-witness` (decision 38); `byCases♯`/`stable♯ nr` for the old `Dec` splits;
    named `recΩ` targets (decision 23) in `GroundReflect`, `GroundClosure` (3.15 to 2.51 s),
    `GroundCandidate`, `SmallApproximation`.
- Gate (`measure.py`, two cold runs, minimum, same-session legacy control, no other Agda process of
  this wave; bound 1.1× or legacy + 0.3 s under 2 s; seconds legacy → ported): `GroundTransfer` 1.57
  → 0.78, `GroundReflect` 1.61 → 0.75, `GroundClosure` 2.42 → 2.43, `SmallForcing` 0.82 → 0.68,
  `SmallApproximation` 4.13 → 4.26, `GroundCodes` 4.45 → 5.05 (1.14, OVER), `GroundCandidate` 3.16
  → 3.21, `Definability` 1.85 → 4.45 (OVER, see below), `GroundDefinability` 11.51 → 0.10,
  `CohenGround` 1.31 → 0.61, `K10.LOrdinaryZFC` 5.31 → 0.00, `K11.LGroundTheory` 1.39 → 0.55,
  `LGroundOperations` 0.03 → 0.02, `LGeneric` 2.87 → 2.29, `LCohen` 25.49 → 8.56,
  `LCohenGroundBoundary` 0.71 → 0.27, `Geology.LCohenGround` 0.55 → 0.23, `K15.LContinuum` 0.32 →
  0.51 (allowance). Slice 69.49 → 34.72 s (0.50). Gate files `sheafify/wave3b/ALL-gate.txt`.
  - `Definability` carries the moved reading of `GroundDefinability` (M-18): pair 13.37 → 4.55 s.
    `formula-reading` costs 2.1 s, a floor of evaluating `groundFormula` at the concrete extension
    (each atom projects the quotient structure); a generic reading at an abstract structure (0.35 s)
    instantiated by module application cost 3.5 s, `ground-reading` at V 5.3 s total; not adopted.
  - `GroundCodes` +0.6 s spread over `matrix-transfer` (979 against 729 ms) and readings at
    `Reflection.Truth.structure`. Next cure to try (decision 41 for geology): one definition for the
    extension structure in `GroundReflect.AtGeneric`, used by `V`, `VC` and every geology consumer.
  - Atoms: `nr` only for all geology modules (`GroundDefinability`, `CohenGround`: `nr`);
    `Geology.LCohenGround` and the K10/K11/K15 L modules take `nr` and `Ω♯r`.
- Stopping point: all assigned modules ported; open items are the two bounds above (owner decision
  or the decision-41 cure for geology) and the unconsumed `LCohen`/`LGeneric` exports (M-14, owner).

## Wave 4a log

- WAVE 4A LANDED (2026-10-11): decisions 44 to 51 are in `next/`, which checks (304 modules, `--safe`, no
  postulates, holes or pragmas, no warnings). Details, gates and deleted names follow.
- Ported from the L4b scratch tree: `Doctrine.Generic`, `Doctrine.Quotient`, `Logic`, `Point`, `Validity`,
  `OneCondition`, `Truth` (with L4a's `TruthAtOrder` as `Truth.AtOrder`, no separate module),
  `ExtensionModel`, new `UltrafilterPoint`; from L4a: `Values`, `Values.Ground`, `Values.Boolean` (on
  `Truth.AtOrder`). `ExtensionModel.WithOperations … .AtOrder nr B R z order` exports `V`, the abstract
  `valid` table and `WithChoice well-order .valid-choice` (abstract); `AtMeets` reads them through one
  private `Order = AtOrder nr B R z order` and keeps `modelsZF`/`modelsZFC` abstract. `OrdinaryQuotient`
  is not in `next/` (wave 4b).
- `K11.LCohen` and `K11.LGeneric` reduced to what `next/` consumes and the acceptance witnesses need;
  `family-structure-model : Family.Extension.structure ≡ model` by `refl` (25 ms, definition profile).
  The four `LCohen` laws are deleted with the other unconsumed exports (re-applications below; they
  would be stated over `Family.Extension.structure`, which `family-structure-model` identifies with
  `model`). `K11.LGroundTheory` now has six applications without a consumer (`Cohen`, `OmegaCardinal`,
  `FiniteProducts`, `CountableBounds`, `CohenCCC`, `CohenCoordinates`): an M-14 candidate, not applied.
- Gate (`measure.py`, two cold runs each, minimum, module ms of `--profile=modules`; same-session
  control on the committed tree; mostly no other Agda process; seconds legacy / committed / new):
  `Doctrine.Generic` new / 1.19 / 1.15, `Doctrine.Quotient` new / 1.56 / 1.55, `Logic` 0.35 / 1.62 /
  1.47, `Point` stub / 0.00 / 0.10, `Validity` new / 0.02 / 0.02, `OneCondition` new / 0.16 / 0.16,
  `Truth` 7.34 / 1.27 / 1.73, `ExtensionModel` 11.72 (eight `Extension*`) / 0.90 / 1.29,
  `UltrafilterPoint` new / 0.27, `Values` 0.35, `Values.Ground` 0.28, `Values.Boolean` 0.90,
  `K11.LGeneric` 2.86 / 2.26 / 0.25, `K11.LCohen` 24.46 / 8.13 / 5.87; consumers `GroundEmbedding`
  9.35 / 2.26 / 2.23, `CohenFamily` 4.63 / 4.15 / 4.27, `LCohenGroundBoundary` 0.70 / 0.26 / 0.25,
  `Geology.LCohenGround` 0.51 / 0.22 / 0.19. Every module with a legacy counterpart is within its
  legacy bound except `Logic`, which since Track B holds the D3 ground frame (committed 1.62 s against
  legacy 0.35 s, see Track B log) and drops 0.15 s here. Above the
  committed value: `Truth` +0.45 s (it now holds the `Meets`-to-doctrine conversion that was
  `Logic.WithSeparation`, and `AtOrder`, which L4a measured at 0.45 s as `TruthAtOrder`) and
  `ExtensionModel` +0.39 s (all `Miscellaneous`: the `AtMeets` application inside `AtGeneric` and
  the `GenericExtensionality.AtGeneric` re-export of decision 48; no definition above 31 ms); the
  probe tree measured the same (1.72, 1.24).
- Families. F1 {`Values` ×3}: 287 lines, 1.53 s against 1,498 lines, 17.93 s legacy (the probe's
  394 lines, 2.08 s included `TruthAtOrder`, now `Truth.AtOrder`: +46 lines, +0.45 s in `Truth`).
  F2 without `OrdinaryQuotient` (wave 4b): `Point` 66 + `UltrafilterPoint` 93 lines and the deltas
  `Truth` +46, `ExtensionModel` +13, `Logic` −38, `Doctrine.Generic` +10 = 190 lines; seconds 0.10 +
  0.27 + 0.45 + 0.39 − 0.15 − 0.04 = 1.03 s; bound 390 lines, 5.4 s against 557 lines, 6.73 s legacy.
- Whole tree, cold (one process, interfaces of `next/` removed, src warm; entry of all modules):
  304 modules 176.3 s and 176.9 s wall (2.7 / 2.4 GB peak); same-session committed tree (300 modules)
  178.6 s, with another agent's Agda process running during part of each run.
- Atoms: `nr` in `Truth.AtOrder` (`memReg`/`eqReg`), `Point.FromGeneric`, `ExtensionModel.AtOrder`
  (per-axiom lemmas), `Values.Boolean.AtAlgebra`, `UltrafilterPoint.AtAlgebra` (`sup-dense`);
  atom-free: `Doctrine.Generic`, `Logic`, `Point.AtOrder`, `Validity`, `Values`, `Values.Ground`.
  `K11.LCohen`/`LGeneric` keep `nr` and `Ω♯r`.
- Deleted exports (M-14, owner decision 2026-10-11; nothing in `next/` consumes them and no requirement
  of `dev/forcing-acceptance/acceptance.json` names them; the legacy tree has no other consumer either).
  Each line is the re-application at the committed `7feaf94f` spelling; a name marked (+u) also needs
  the listed names added back to the `using` list it reads from.
  - `K11.LCohen` (consumers read only `first/second-hartogs(-reading)`, `Generic`, `Ground`, `Theory`;
    witnesses `model-ordinary-zfc`, `model-not-continuum`; kept with their lemmas:
    `embedded-first/second-hartogs-canonical`, `embedded-first/second-hartogs`,
    `embedded-omega-canonical`, `ground-embed`, `Embedded*Hartogs`, `ModelNotContinuum`):
    - `module Cohen` (now private, `using ( base; base-positive; carrier; order; relation )`): public
      `module Cohen = NonCHκ.Cohen using ( …; common-extension; coordinate; coordinate-member; coordinates; module AtGeneric )`.
    - `module Coordinates = Cohen.AtGeneric Generic.filter Generic.generic using ( coordinate-value; unique-value )`.
    - `module Rows = Theory.CohenCoordinates.OnCardinal second-hartogs using ( module AtGeneric )` (+u `Theory`: `CohenCoordinates`).
    - `module Splitting = Rows.AtGeneric Generic.filter Generic.generic using ( rows-split )`.
    - `module Countable = Theory.CountableBounds.OnNaturals Theory.Naturals.ω Theory.Naturals.omega-natural using ( countable-product-bound; countable-union-bound; omega-square-bound )` (+u `CountableBounds`).
    - `module FamilyCardinal`, `module Invariants`, `module Transfer`: now private, same applications.
    - `ground-omega-cardinal = Theory.OmegaCardinal.omega-cardinal` (+u `OmegaCardinal`).
    - `generic-coordinate i n hi hn = Coordinates.coordinate-value (Cohen.coordinate i n) Theory.Cohen.zero-bit (Cohen.coordinate-member i n hi hn) Theory.Cohen.zero-member` (+u `Theory`: `Cohen`).
    - `generic-coordinate-unique p q i n y t = Coordinates.unique-value p q (Cohen.coordinate i n) y t`.
    - `generic-rows-split = Splitting.rows-split`.
    - `ground-common-extension = Cohen.common-extension`.
    - `ground-finite-square-bound = Theory.FiniteProducts.OnNaturals.finite-square-bound Theory.Naturals.ω Theory.Naturals.omega-natural` (+u `FiniteProducts`).
    - `ground-omega-square-bound = Countable.omega-square-bound`; `ground-countable-product-bound = Countable.countable-product-bound`; `ground-countable-union-bound = Countable.countable-union-bound`.
    - `ground-cohen-ccc = Theory.CohenCCC.OnCardinal.countable-chain-condition second-hartogs` (+u `CohenCCC`).
    - `ground-embed-injective = Family.Ground.injective`; `ground-embed-membership a b = Family.ground-membership a b` (+u `Family`: `ground-membership`).
    - Restored by the coordinator (owner decision: the four laws stay, stated over
      `Family.Extension.structure`, with the witness `family-structure-model`): the graph renamings
      `generic-function-graph`, `cohen-family-power`, `cohen-family-graph` and the four laws
      `GenericFunction`, `CohenRealFamilyInjection`, `EmbeddedOmegaNatural`, `CohenRealFamilyPower`
      with `generic-function`, `cohen-real-family-injection`, `embedded-omega-natural`,
      `cohen-real-family-power` are exported again.
    - `Generic.Extension` (re-export of `LGeneric`'s `Extension`): +u `Generic`: `module Extension`.
  - `K11.LGeneric` (its only consumer is `LCohen`; kept: `Ground`, `OnPositiveOrder` with `filter`,
    `generic`, `Extension` (`Carrier; structure; sheafQ; module Theory; module WithChoice`), `model`,
    `model-ordinary-zfc`, `Naturals`, `Hartogs`, `model-hartogs(-law)`, `model-omega(-natural)`,
    `model-first/second-hartogs`). In `OnPositiveOrder`, `X` below stands for the committed
    application `Forcing.X.FromZFC model model-ordinary-zfc Extension.sheafQ [nr] using ( … )`:
    - `module OnCarrier carrier` (`Poset`, `WithOrder … .ExtensionFilter`) = `K11.CountablePoset Ground.structure Ground.sheafS nr Ground.enumeration Ground.covers carrier .WithOrder order reflexive transitive base`.
    - `module Filter`, `generic-pick`, `generic-decide`, `generic-negative`, `generic-dense`, `generic-conjunction` = `Separated.AtOrder B R z order base base-positive` (+u those names).
    - `Extension` names `ValidName; value; membership; value-membership; representative; point; extensional; module WithConstants; modelsZF; hasEmpty; hasPair; hasUnion; hasPower; hasSeparation; hasCollection; hasInfinity; hasFoundation; FoundationWitness`: +u `Extension`.
    - `model-extensional = Extension.extensional`; `module Formulas K ν = Extension.WithConstants K ν using ( module Compiled; module Model; termName; agree; gt-truth; forcing-truth; canonical-truth )`.
    - `model-empty = Extension.hasEmpty`; `model-pair = Extension.hasPair`; `model-union = Extension.hasUnion`; `model-foundation = Extension.hasFoundation`; `model-collection = Extension.hasCollection`; `model-infinity = Extension.hasInfinity`; `model-separation = Extension.hasSeparation`; `model-power = Extension.hasPower`; `model-zf = Extension.modelsZF`.
    - `model-choice = Chosen.hasChoice`; `model-choice-unique = Chosen.hasUniqueChoice` (type from `Forcing.Choice.WithEquality model (λ x y equal → equal) Extension.sheafQ`); `model-zfc = Chosen.modelsZFC` (+u `Chosen`).
    - `model-point = Extension.point (℩ Operations.hasEmpty) (λ q hq → subst ⟨_⟩♯ (℩-spec Operations.hasEmpty q) hq)` (+u `Operations`: `hasEmpty`).
    - Module applications `BoundedInduction`, `Induction`, `Choice`, `Ordinals`, `OrderInduction`, `OrderRecursion`, `OrderTypes`, `Enumerations`, `WellOrders`, `Cardinals`, `Cantor`, `Continuum`, `OmegaCardinal`, `OmegaProducts` (each `X`, from `OrdinaryX`/`WellOrderX`/`X` of `Forcing`), `OmegaRecursionSyntax = Forcing.RecursionSyntax.WithRelation model (Forcing.WellOrderRecursion.predecessorFormula model model-omega model-omega-order) using ( Graph; Operator )`; `Naturals` +u `omega-transitive`, `Hartogs` +u `cardinal-above; hartogs-cardinal; not-injection`.
    - `model-subset-choice = Choice.hasSelectors`; `model-family-choice = Choice.hasFamilyChoice`; `model-well-order = WellOrders.hasWellOrder`; `model-ordinal-enumeration = Enumerations.hasEnumerations`; `model-membership-induction = Induction.membership-induction`.
    - `model-hartogs-no-injection A = Hartogs.not-injection (model-hartogs A) A (model-hartogs-law A)`.
    - `model-omega-ordinal = Ordinals.omega-ordinal`; `model-omega-cardinal = OmegaCardinal.omega-cardinal`; `model-omega-square-bound = OmegaProducts.OnNaturals.omega-square-bound model-omega model-omega-natural`; `model-countable-product-bound = OmegaProducts.OnNaturals.countable-product-bound model-omega model-omega-natural`.
    - `model-first-hartogs-cardinal = Hartogs.hartogs-cardinal model-first-hartogs model-omega (model-hartogs-law model-omega)`; `model-second-hartogs-cardinal = Hartogs.hartogs-cardinal model-second-hartogs model-first-hartogs (model-hartogs-law model-first-hartogs)`.
    - `model-first-hartogs-successor = Cardinals.hartogs-successor model-omega model-omega-ordinal`; `model-second-hartogs-successor = Cardinals.hartogs-successor model-first-hartogs (fst model-first-hartogs-cardinal)`.
    - `model-first-hartogs-small α member = fst (snd (model-hartogs-law model-omega) α (Ordinals.member-ordinal model-first-hartogs α (fst model-first-hartogs-cardinal) member)) member`.
    - `model-real-set = Cantor.power model-omega`; `model-real-set-power = Cantor.power-law model-omega`; `model-real-set-not-countable = Cantor.no-power-injection model-omega model-real-set model-real-set-power`; `model-continuum-equivalence = Continuum.continuum-equivalence`.
    - `model-hartogs-bounds = fst (Hartogs.cardinal-above model-omega model-omega-ordinal) , fst (Hartogs.cardinal-above model-first-hartogs (fst model-first-hartogs-cardinal))`.
    - `model-omega-order = Ordinals.membership-graph model-omega`; `model-omega-well-order = Ordinals.omega-coded-well-order`; `model-omega-order-induction = OrderInduction.formula-induction model-omega model-omega-order model-omega-well-order`.
    - `model-omega-recursion φ operator = OrderRecursion.On.complete model-omega model-omega-order model-omega-well-order φ operator`; `model-omega-order-type = OrderTypes.On.hasOrderType model-omega model-omega-order model-omega-well-order`; `model-natural-membership-induction = BoundedInduction.formula-induction model-omega Naturals.omega-transitive`.
- Stopping point: step 1 and 2 of wave 4a done, `next/` checks. Not done here: `OrdinaryQuotient`
  (wave 4b), the `LGroundTheory` M-14 candidate above. Gate files in the session scratch
  `sheafify/wave4a/` (`m-new.txt`, `m-base2.txt`, `logs/cold*.time`, tools `measure.py`, `chk.sh`,
  `cold.sh`).

## Wave 4b log

- Rebased in the session scratch `sheafify/wave4b/tree` (copy of the L4b tree with L4a's `Values*` on
  `Truth.AtOrder`, and wave 4a's final `Values*`, `UltrafilterPoint`, `ExtensionModel`): `RegularOpenRelation`
  (codemod port), `BooleanMixing` (on `Values.Boolean` codes and `FormulaCongruence`), `FormulaFullnessConstruction`
  (pool and existential part re-derived from `value-∃-ub/lub`), `OrdinaryQuotient` per decision 52, and
  `UltrafilterPoint.FromValues` in environment form (decision 52). All `--safe`, no postulates, holes or pragmas.
- Gate (`measure.py`, two cold runs each, minimum, module ms of `--profile=modules`, no other Agda process;
  seconds legacy (`cost/modules.tsv`) → new; lines nonblank legacy → new): `RegularOpenRelation` 0.48 → 0.61
  (allowance), 110 → 113; `BooleanMixing` 1.89 → 0.50, 86 → 70; `FormulaFullnessConstruction` 2.45 → 1.61
  (bound 2.7), 172 → 159; `OrdinaryQuotient` 0.20 → 0.99, 125 → 105; `UltrafilterPoint` 0.27 (wave 4a) → 0.32,
  93 → 101. No successor: `FormulaBooleanCongruence` (105, 1.29), `FormulaFullness` (31, 0.04),
  `OrdinaryUltrafilter` (74, 1.32); the pool part of `FormulaBooleanQuantifiers` (163, 1.71).
- Family F2: wave 4a's 190 lines / 1.03 s, plus `OrdinaryQuotient` 105 / 0.99 and the `FromValues` delta
  +8 / +0.05 = 303 lines / 2.07 s; bound 390 / 5.4 against legacy 557 / 6.73.
- Atoms: `nr` in `BooleanMixing.AtAlgebra`, `FormulaFullnessConstruction.AtAlgebra` (both through
  `Values.Boolean.AtAlgebra`), `OrdinaryQuotient` (`WithOperations … nr`, `FromZFC model sheafS nr`), and
  `RegularOpenRelation.FromZFC model sheafS nr` (where `lem` was); `sheafS` in `OrdinaryQuotient` and
  `RegularOpenRelation`. No `fullness` parameter anywhere.
- Landed in `next/` by the coordinator (the agent's write into `next/` was denied by the permission
  system; the owner approved landing it).

## Hygiene log

- Scope: the three modules above their gate after wave 3 (`Geology.GroundCodes`, `Geology.Definability`,
  `Forcing.CohenFamily`); behavior-preserving, no statement, export name or assumption changed except one
  added export (`GroundReflect.FromZFC.AtGeneric.𝒱`, decision 41) and the respelling of `SmallForcing`'s
  `bridge`/`Vmodel` types to `Reflection.𝒱` (definitionally the same structure). Originals and the
  working tree are in the session scratch `sheafify/hygiene/` (`orig/`, `control/`, `work/`, logs).
- Mechanism common to all three (C-31, measured with `refl` probes in `Definability`): module-application
  arguments are stored in body (inlined) form, while a qualified copy name written in a signature stays a
  copy. When the two meet under a heavy head (`GroundPredicate`, `Fiber`, an evaluator), the checker does not
  compare the arguments first: it unfolds the whole proposition, and every atom projects the extension
  structure. `VCand.GroundPredicate x p ≡ Geology.Candidate.GroundPredicate Reflection.𝒱 x p` by `refl`
  costs 2.2 s; the same with the inlined `GroundReflect.FromZFC.AtGeneric.𝒱 …` argument below 10 ms.
- `GroundCodes`: `matrix-transfer` (1,061 ms) is `Ω♯⁺≡ (λ h → h) (λ h → h) ∙ transfer … ∙ Ω♯⁺≡ (λ h → h)
  (λ h → h)` (decision 14), 103 ms. Decision 41 for geology: `GroundReflect.AtGeneric` defines
  `𝒱 = Transfer.Truth.structure` once; `V`, `VC`, `_⊆ᵛ_` and every `Reflection.Truth.structure` in
  `GroundClosure`, `GroundCandidate`, `GroundCodes`, `Definability`, `SmallForcing` use `Reflection.𝒱`;
  `SmallForcing` takes `Truth` from `GroundReflect` (its own `GroundTransfer` application deleted, one chain).
- `Definability`: `formula-reading` (2,192 ms, the "floor" of wave 3b) now reuses the abstract
  `CandidateSyntax.ground-reading` at `Reflection.𝒱` (inlined argument, so it matches `VSem`/`VCand`),
  carried along `uniform 𝒯 : groundFormula 𝒯 ≡ groundFormula 𝒮` and along a where-lemma
  `at : (p q : V.S) → p ≡ q → …` applied to `parameter-path : embed parameter ≡ embed parameter`, whose
  signature supplies the copy-form `embed parameter` of the statement (a body argument would be inlined
  and unfold the whole reading again: 3.2 s). Cost about 110 ms (`uniform` 61, `at` 50).
- `CohenFamily`: wave 3a's guess (`At (ZFStructure.S structure)` against `At Carrier`) is worth about
  0.1 s per definition; `Semantics` is respelled to Fibers' form anyway. The rest: `law` restated `Fiber`
  in its signature (copy names) against `RowFiber`'s body (inlined), 616 ms even at variables. Cure: one
  private `member-at (o F W x y z D)` at variables, with the fiber law typed through a module application
  `Fibered = Forcing.Fibers Extension.structure using ( Fiber )`; `row-member` applies it once (317 ms for
  the copy/inlined boundary). `law`+`forward`+`backward` 1,762 ms to 468 ms with `row-member`. Tried and
  rejected: a named `RowLaw` (law 1,252 ms), metas for `x y z` (2.3 s).
- Gate (`measure.py`, two cold runs, minimum, module ms of `--profile=modules`, same session; legacy is
  the wave 3b legacy tree; one other Agda process in some runs; seconds legacy / committed / new):
  `GroundCodes` 4.57 / 5.66 / 4.24, `Definability` 1.85 / 4.48 / 2.19 (bound 2.15, 0.04 over; with
  `GroundDefinability` 13.50 / 4.58 / 2.30), `CohenFamily` 5.01 / 4.97 / 3.58; changed consumers
  `GroundReflect` 1.73 / 0.77 / 0.75, `SmallForcing` 0.87 / 0.70 / 1.17 (at the +0.3 s allowance),
  `GroundClosure` 2.54 / 2.62 / 2.29, `GroundCandidate` 3.39 / 3.63 / 3.42; unchanged consumers within
  0.03 s of committed (`CohenNotCH` 2.59, `CohenGenericConsequences` 0.99 (legacy 0.69, at the allowance
  before and after), `K11.LCohen` 7.48, the rest below 0.8). Sum of the 19 measured modules 36.92 s
  committed, 31.79 s new. `SmallForcing` pays `δᵛ-law`/`Dᵛ-law` (+0.65 s profile: `CCCCardinals`' fact over
  the original structure against `Hartogs` at `𝒱`); keeping it on its own `GroundTransfer` chain with only
  `Vmodel` at `𝒱` measured `SmallForcing` 0.69 but `Definability` 3.16, `GroundCandidate` 3.64 (worse in sum).
  Files: `sheafify/hygiene/g-{work,control,legacy}.json`, `g-v2.json`.
- Rechecked in `next/` with `check.py` (exit 0 each): the seven changed modules and every consumer:
  `GroundDefinability`, `CohenGround`, `Geology.LCohenGround`, `CohenNotCH`, `CohenGenericConsequences`,
  `CohenOrdinals`, `CohenGroundBoundary`, `K11.{LGroundOperations,LGroundTheory,LGeneric,LCohen,LCohenGroundBoundary}`.

## Wave 5x log

- DECISION 54 LANDED (2026-10-11): `GT-⊤` and `sheafQ` in `OrdinaryQuotient.AtUltrafilter` (its `Extension`
  and public) and `GT-⊤` in `GroundEmbedding`'s `Extension`. Rechecked the 35 modules of `next/` that import
  either transitively (one entry, 39 modules checked, exit 0, 56.6 s, 2.6 GB).
- FIBERRULES READY (2026-10-11): the L5 modules `UltrafilterConsequence`, `BooleanFiberRules`,
  `BooleanCheckFunctions`, `BooleanCheckCardinality` are in `next/` byte-identical to the passed probe
  (`check` exit 0). API: `UltrafilterConsequence.FromZFC model sheafS nr .AtAlgebra B L Cm Kc R reading`
  (`ValidName`, `.WithConstants K ν`: `Compiled`, `Named`, `Consequence`, `forcing-on-names`); the other three
  take the same `FromZFC model sheafS nr .AtAlgebra …` telescope as legacy.
- ENTRYVALUES READY (2026-10-11): `BooleanCheckNaturals`, `BooleanCheckOrdinals`, `BooleanContinuum`,
  `BooleanFunctionRules`, `BooleanCheckPairs`, `BooleanEntryValues` are in `next/` (`check` exit 0; gate below).
  Telescopes as legacy with `model lem` → `model sheafS nr`; `Consequence` hypotheses take `𝒯 target sheafT ι η`;
  `Named` comes from `UltrafilterConsequence` (legacy `Values.Formulas`). `BooleanCheckPairs` needed no
  cure: `CheckAbsoluteness.WithOperations` takes `sheafS` (decision 21), `checked-pair` 141 ms.
- HARTOGSPRESERVATION AND CONTINUUM LANDED (2026-10-11): with `BooleanInjectionBound`, `BooleanCardinalBound`,
  `BooleanHartogsBounds`, `BooleanHartogsPreservation` the chain is complete (14 modules, all `--safe`, no
  postulates, holes, pragmas, `Dec` or `lem`; `check.py` exit 0 each). `cardinal-preservation`'s witnesses
  `first-hartogs`/`second-hartogs` keep their statements up to the branch-wide substitutions. Other changes:
  `CheckBounded.WithOperations` takes `sheafS`; `AtTerm.universal-out` no longer takes `nr` (decision 36);
  `BooleanCardinalBound.…Inference` exports `module Compiled` (legacy `module Clauses`, decision 32). Codemod
  pitfall (as decision 36): `readfix.py` also rewrites `-reading … = refl` between `Formula`s behind `opaque`
  aliases (`value-formula-reading`, `injection-formula-reading`, `injection-body-reading`,
  `predecessor-body-reading`); those stay `refl`.
- Gate (`measure.py`, two cold runs, minimum, module ms of `--profile=modules`, one other Agda process in some
  runs; same-session legacy control in the session scratch `sheafify/wave5x/legacy`; seconds legacy → new, lines
  nonblank legacy → new): `UltrafilterConsequence` (for `BooleanModelTransfer`) 1.18 → 0.60, 105 → 92;
  `BooleanFiberRules` 0.22 → 0.19, 59 → 60; `BooleanCheckFunctions` 0.48 → 0.35, 90 → 92;
  `BooleanCheckCardinality` 0.22 → 0.24, 101 → 99; `BooleanCheckNaturals` 0.27 → 0.18, 77 → 79;
  `BooleanCheckOrdinals` 0.28 → 0.17, 77 → 79; `BooleanContinuum` 0.41 → 0.35, 78 → 80; `BooleanFunctionRules`
  0.37 → 0.30, 114 → 116; `BooleanCheckPairs` 4.64 → 0.40, 82 → 84; `BooleanEntryValues` 0.26 → 0.28, 82 → 84;
  `BooleanInjectionBound` 0.99 → 1.04, 256 → 258; `BooleanCardinalBound` 0.24 → 0.26, 108 → 110;
  `BooleanHartogsBounds` 0.10 → 0.11, 58 → 60; `BooleanHartogsPreservation` 0.45 → 0.53 (+0.3 s allowance),
  156 → 158. No module above its bound. Chain 10.12 → 5.00 s, 1,443 → 1,451 lines. Files `sheafify/wave5x/`
  (`m-new.txt`, `m-legacy.txt`, tools `ck.sh`, `measure.py`, `bmt.py`, `cm/`).
- Atoms: `nr` and `sheafS` in every `FromZFC model sheafS nr` (where `lem` was); `nr` is consumed through
  `UltrafilterConsequence` (`stable♯`, `BooleanOrderReflection`, `OrdinaryQuotient`), `CheckFormulaLifting`,
  `CheckForcing`, `OrdinaryInduction`, the `Consequence` proofs (`NaturalCriteria`, `OrdinalCriteria`,
  `Continuum`, `OrdinaryHartogs` at the target) and `existential-density`. No `Ω♯r`. Stopping point: wave 5x done.

## Wave 5y log

- Landed and checked in `next/` (`check.py` exit 0 each, `--safe`, no postulates, holes, pragmas, `Dec`,
  `lem` or warnings): `CohenCompletion`, `CohenCompletionCCC`, `CohenBooleanRows`, `CohenBooleanGraph`,
  `CohenBooleanFibers`, `CohenBooleanSeparation`, `CohenBooleanNotCH`, `CohenBooleanValues`, `CohenOrdinaryNotCH`,
  `K14.{LCohenGround,LCohenModel,LCohenContinuum,LCohenCompatibility,LCohenCertificate}`,
  `K15.SemanticIndependence`, `K11.CountableCohenPresentations`. Decisions 55 to 58. No successor:
  `CohenQuotient`, `K11.CountableRegularOpen` (owner decision).
- Gate (`measure.py`, two cold runs each, minimum, module ms of `--profile=modules`, no other Agda process during
  the final runs; same-session legacy control in the session scratch `sheafify/wave5y/legacy`; seconds legacy →
  new, lines nonblank legacy → new): `CohenCompletion` 1.50 → 0.36, 92 → 65; `CohenCompletionCCC` 0.24 → 0.08,
  30 → 31; `CohenBooleanRows` 0.96 → 1.02 (+0.3 s allowance), 111 → 129; `CohenBooleanGraph` 1.42 → 1.53
  (allowance), 85 → 87; `CohenBooleanFibers` 2.74 → 1.38, 165 → 147; `CohenBooleanSeparation` 3.44 → 1.48,
  245 → 232; `CohenBooleanNotCH` 1.19 → 1.01, 116 → 92; `CohenBooleanValues` 0.10 → 0.23 (allowance), 46 → 60;
  `CohenOrdinaryNotCH` 0.24 → 0.13, 57 → 54; `K14.LCohenGround` 0.11 → 0.11, 61 → 60; `K14.LCohenModel` 4.50 →
  0.24, 77 → 60; `K14.LCohenContinuum` 0.83 → 0.07, 29 → 36; `K14.LCohenCompatibility` 0.65 → 0.06, 28 → 31;
  `K14.LCohenCertificate` 0.90 → 0.93, 23 → 24; `K15.SemanticIndependence` 0.15 → 0.30 (allowance), 51 → 58;
  `K11.CountableCohenPresentations` 0.26 → 1.10, 37 → 72, as a family with the dropped `CohenQuotient` (7.67 s,
  45 lines) and `K11.CountableRegularOpen` (0.08 s, 35 lines): 8.00 → 1.10 s, 117 → 72 lines. Chains: R2 Cohen
  (nine `Forcing` modules) 11.81 → 7.21 s, 947 → 897 lines; K14/K15 (six) 7.14 → 1.71 s, 269 → 269 lines; all
  sixteen with the two dropped 26.95 → 10.02 s, 1,333 → 1,238 lines. Files `sheafify/wave5y/` (`g-legacy.txt`,
  `final-new.txt`, tools `measure.py`, `chk.sh`, `lchk.sh`).
- Statements: as legacy up to the branch-wide substitutions, except (all unconsumed or accepted remaps)
  `CohenBooleanValues`/`K14.LCohenGround` `value : PureFormula n → Env noName n → Pt B` and
  `not-continuum-top : value notContinuumSentence ε ≡ ⊤ᴮ` (legacy `Vec S n`, `[]`; `l-algebra` remap of the
  architecture doc); `CohenBooleanNotCH` adds `valid`, `noName`; `K14.LCohenModel.not-continuum : NotContinuum`
  and `K14.LCohenContinuum.not-{omega,generalized}-continuum : Not{Omega,Generalized}Continuum` (named types
  unfolding to the legacy ones, decision 56); `K14.LCohenModel.structure` and the other model names are
  re-exports of `CohenOrdinaryNotCH`'s; model semantics spelled with `sheafTruth (ZFStructure.S structure)` and
  `⊥₀-rec {A = ZFStructure.S structure}`, also in `K15.SemanticIndependence.OrdinaryModel.satisfies`;
  `K11.CountableCohenPresentations.Generic` exports `filter`, `generic` (legacy `poset-filter`, `poset-generic`),
  the Boolean side is `BooleanGeneric`, `boolean-model`, `NotContinuumSentence` (legacy `Correspondence.*`).
  Re-exported modules (`Checks`, `Density`, `Family`, `Graph`, `Cohen`, `Weighted`) are now the producers'
  modules, supersets of the legacy restricted copies.
- Atoms: `sheafS` and `nr` in every `FromZFC model sheafS nr` where `lem` was; `nr` consumed through the Cohen
  poset, `RegularOpenRelation`, `OrdinaryHartogs`, the Boolean check chain, `Values.Boolean`, `OrdinaryQuotient`,
  `GroundEmbedding` and `stable♯` (`Separation`'s `equality-or-contradiction`); K14/K15 take `nr` and `Ω♯r` (L);
  `K11.CountableCohenPresentations` takes `sheafS` and `nr`, no `Ω♯r`. Stopping point: wave 5y done.

## Wave 6p log

- Landed and checked in `next/` (`check.py` exit 0 each, `--safe`, no postulates, holes, pragmas, `Dec`, `lem` or
  warnings): `Forcing.PushPoint` (new), `Forcing.NonseparativeExamples` (new), `Forcing.Values.Ground` (`WithTruth`,
  `forcing-member`, `forcing-value`). The 30 modules of `next/` that import `Values.Ground` transitively recheck in one
  entry (exit 0, 21.4 s, 1.5 GB). Decisions 59 to 62.
- Gate (`measure.py`, two cold runs each, minimum, module ms of `--profile=modules`, no other Agda process; same-session
  control for `Values.Ground` as a renamed copy of the committed file): `PushPoint` 0.92 s, 200 lines;
  `NonseparativeExamples` 0.42 s, 74 lines; `Values.Ground` 0.29 → 0.36 s, 74 → 90 lines. Wave 6p part of the family:
  290 lines, 1.42 s. Legacy family (`cost/modules.tsv`, eleven modules incl. the compiler and law alignments of wave 6v):
  727 lines, 15.70 s; bound 0.7× / 0.8× = 508 lines, 12.56 s, so `ValueLaws` has 218 lines and 11.1 s left.
- Atoms: `PushPoint` and `NonseparativeExamples` take `model sheafS nr` (for `model lem`); `nr` consumed through
  `RegularOpenDensity`, `WithClassical.regularize-dense`, `Definability…AtGeneric`, `Point.FromGeneric`, `Values.Ground.WithTruth`
  (`Truth.AtOrder`), `InternalGenericRealization`, `ExtensionModel.AtPoint`. No `Ω♯r`. Stopping point: wave 6p done.

## Wave 6v log

- Landed and checked in `next/` (`check.py` exit 0, `--safe`, no postulates, holes, pragmas, `Dec`, `lem` or warnings):
  `Forcing.ValueLaws` (new, 145 nonblank lines), witnesses `codes`, `laws` (decisions 63, 64). No existing module changed.
- Gate (`measure.py`, two cold runs, minimum, module ms of `--profile=modules`, no other Agda process; same-session legacy
  control in the session scratch `sheafify/wave6v/legacy`): `ValueLaws` 1.22 s against `FormulaLawAlignment` 3.57 s +
  `FormulaCompilerAlignment` 0.22 s (0.32×), 145 against 153 lines (0.95×). Family with wave 6p: 290 + 145 = 435 lines,
  1.42 + 1.22 = 2.64 s against 727 lines, 15.70 s legacy (`cost/modules.tsv`): 0.60× lines, 0.17× seconds (bound 508,
  12.56). Files `sheafify/wave6v/` (`m-new.txt`, `m-legacy.txt`, tools `chk.sh`, `measure.py`, versions `ValueLaws.v*.agda`).
- Atoms: `nr` only (through `Values.Boolean.AtAlgebra`, `AtomicBoolean.AtAlgebra`, `BooleanPredicateClauses.positive-bound`);
  no `sheafS` (no `FromZFC`), no `Ω♯r`. Stopping point: wave 6v done.

## Route-2 interface decisions

Binding for every route-2 lane (`dev/forcing-route2-migration-2026-10.md`, owner decisions 1 to 14 of
2026-10-13). They supersede the decisions named in each item where they conflict.

65. Reading (design 4.1, owner decision 1). The whole tree reads truth values stably: structures
    `ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))`, semantics `FOL.Semantics 𝒮 (stableTruth _)`,
    `TruthView 𝒮 (stableTruth _)`, models `FOL.ZFModel 𝒮 stableTruth` (qualified
    `FOL.ZFModel.X 𝒮 stableTruth`), paths of truth values `Ω♯≡`. Supersedes 1, 2 (connectives), 4.
66. One connective import (owner decision 13). A tree module writes one line
    `open import Forcing.Stable using ( … )` and neither opens `Connectives` nor imports connectives
    from `Base.InternalClassical`. `Forcing.Stable` is atom-free and has no module parameter: its
    definitions are level-polymorphic, and `⊤̃ ⊥̃ _∧̃_ _⇒̃_ ¬̃_ ∀̃[]-syntax ∀̃[∶]-syntax` are copies of
    `Connectives {ℓ-suc ℓ} {ℓ-suc ℓ}` with `ℓ` implicit and inferred from the arguments (copies are
    inlined, so they meet `stableTruth`'s own connectives syntactically, C-31). A nullary connective
    with no expected type to fix its level is written `⊥̃ {ℓ}` / `⊤̃ {ℓ}` (`⟨ ⊥̃ {ℓ} ⟩♯`; I-4).
    Exports: the connectives above, `_∨̄_ ∃̄[]-syntax ∃̄[∶]-syntax ¬¬♯` (re-exported from
    `Base.InternalClassical`), `lowerSheaf`, `stable`, `byCases`, `byCases≡`, `rec¬¬`, `∣_∣¬¬`, `map¬¬`,
    `bind¬¬`, `absurd¬¬`, `strong→weak`. No `decide`: a decision into a described type along a
    level-(ℓ+1) proposition is `caseSheaf P describes f g` with `caseSheaf-yes`/`caseSheaf-no` (no alias
    for existing vocabulary). Marks: tilde = strong, macron = weak, only where they differ.
    `lowerSheaf` was removed in R6 (no consumer; R6 cleanup log); the `lowerSheaf describes` sites
    of 69 and 76 have none left.
67. Truncations (design 2.2, owner decision 8). `∥ X ∥♯[ ℓ ]` is `⟨ ¬¬♯ X ⟩♯`; `∥ X ∥♯ₚ[ ℓ ] , null∥∥♯ _`
    is `¬¬♯ X`; `∣ x ∣♯`, `recΩ`, `map♯`, `bind♯`, `absurd♯` are `∣ x ∣¬¬`, `rec¬¬`, `map¬¬`, `bind¬¬`,
    `absurd¬¬`; `rec♯ (E .fst) (E .snd)` is `rec¬¬ E`; `rec♯ ∥ X ∥♯ₚ[ ℓ ] (null∥∥♯ _)` is
    `rec¬¬ (¬¬♯ X)` (name the target where it is compared, E-8, refines 23). `rec¬¬` and `stable` take a
    target of any level. A strong form stays only where `src` supplies it and the tree consumes it as
    data (`isSheafL`, `Sheafified` accessibility), converted by `strong→weak`. Supersedes 4, 11 (level),
    13, 31 (truncations).
68. Classical steps (design 3). `byCases♯ nr` is `byCases` and `stable♯ nr` is `stable`, with the same
    branch types (`byCases Q Z f g`, negative branch `⟨ ¬̃ Q ⟩♯ → ⟨ Z ⟩♯`; `Q : Ω♯ (ℓ-suc ℓ)`).
    `byCases≡ st Q f g` takes `st : Stable≡ Y` (the ground's from `Forcing.Extraction.stable≡ reflect
    realize`) and the same negative branch. Host-path decisions (decision 18,
    `Base.ResizedLEM.Classical.byCases nr`, 5 sites) become `byCases≡` on the stable identity of the
    ground. `Forcing.ClassicalSheaf` has no importer (retired in R6). Supersedes 6, 18, 33 (atom).
69. Assumptions (owner decisions 2, 3). `NullResizing` is gone. Every telescope `(sheafS : isSheaf ℓ S)
    (nr : NullResizing ℓ)` becomes `(describes : isSheaf (ℓ-suc ℓ) S)` at the position of `sheafS`; the
    argument order of decisions 15, 21, 25 is otherwise kept, with `nr` deleted. Other sheaf hypotheses
    (`target-sheaf`, `sheafQ`) keep their names at `isSheaf (ℓ-suc ℓ)`. At a `src` consumer along a
    level-ℓ proposition use `lowerSheaf describes`. L instances take `(ds : Description ℓ)
    (Ω♯r : Ω♯Resizing ℓ)` (`nr Ω♯r` becomes `ds Ω♯r`) and supply `describesL ds` where they supplied
    `isSheafL nr`; `describesL` is defined once in `K10.LOrdinaryZFC` from `L.Stage.stableIsL` (design
    5), and a module keeps `ds` only where it is consumed. Supersedes 6, 15 (`sheafS`), 21, 25, 26,
    34 (atoms), 57.
70. `Forcing.Extraction 𝒮` (design 4.2, 5): `stable≡ reflect realize : Stable≡ S`; `rec≡ reflect realize`
    (same shape, `¬¬` input); `null≡ reflect realize x y : isNull (ℓ-suc ℓ) ((x ≡ y) , isSetS x y)`;
    `Describes Q b` (named level-(ℓ+1) description); opaque `extracts : isSheaf (ℓ-suc ℓ) S → Extracts
    (stableTruth S)` and `uniquely : isSheaf (ℓ-suc ℓ) S → Extensionality → (Q : S → Ω♯ (ℓ-suc ℓ)) →
    ⟨ ¬¬♯ (SetOf Q) ⟩♯ → isContr (SetOf Q)` (through `Describes`). `extract sheafS (λ v → fst (P v))
    (λ v → snd (P v)) unique t` is `extracts describes P unique t`, sealed at birth as before (S-1).
    Supersedes 5.
71. Hand-built truth values carry nullness one level up: `isNull (ℓ-suc ℓ)`, `null∧ (ℓ-suc ℓ)`,
    `null⇒ (ℓ-suc ℓ) Zero ⊥ (null⊥ (ℓ-suc ℓ))` (refines 16), `isSetHProp♯ (ℓ-suc ℓ) (ℓ-suc ℓ)`,
    `isSheafHProp♯ {ℓ-suc ℓ} {ℓ-suc ℓ}`. Decisions 14 and 24 read `Ω♯≡ (λ h → h) (λ h → h)`.
72. Names from the new `src` (design 2.1): `𝒮̄ʟ` for `𝒮ʟ`; `L.Constructible._⊨̄_` for `_⊨_`;
    `V.Ordinal`, `V.Ordinal.Linear` for `L.Ordinal`, `L.Ordinal.Linear`, and `IsOrd`, `IsOrdₚ`,
    `nullIsOrd`, `isTransV` come from `V.Ordinal {ℓ} Ω♯r`; `Base.InternalClassical` for
    `Base.InternalLEM`; least witnesses in L by `L.Choice.FiniteStageOrders.leastExistsˢ` with
    `stable-small ds`, then `L.WellOrder.Base.extractLeast` (no `Least`). The codemod renames `𝒮ᵥ` to
    `𝒮̃ᵥ` (the same strong structure); where a stable reading of `V♯` is wanted use
    `V.Description.𝒮̄ᵥ`. `FOL.ZFStructure.Pullback 𝒮₁ 𝒮₂ (stableTruth (S 𝒮₁)) (stableTruth (S 𝒮₂))
    (stableUniform (S 𝒮₁) (S 𝒮₂)) ι₁ ι₂`.
73. `Forcing.Surjective`: `g-onto : (y) → ⟨ ¬¬♯ (Σ[ x ∶ S 𝒮₁ ] (g x ≡ y)) ⟩♯`; `∃-commutes` by
    `bind¬¬`/`map¬¬`, `∀-commutes` by `rec¬¬` into the stable target; `elementary` unchanged.
74. Layers above (design 4.2, binding for R2 and R3): `Doctrine.Realize` instantiates the D3 doctrine at
    `stableLogic` (`WithResizing nr` becomes `Realization`: `stable`, `NegOr→∨̄`, `Sem.boolean
    classical`); `Doctrine.{Frame, Regular, Generic}` unchanged; `Doctrine.Quotient.Into` drops `nr`;
    `Truth.AtOrder` drops `nr` (`memReg`/`eqReg` by `stable`), `Generic.Truth U P = ∃̄[ p ] U p ∧̃ P p`,
    `Point.Meets.decide` ends in `∨̄`, `Values.Boolean.AtAlgebra` and `OrdinaryQuotient` drop `nr`
    (`decides` in `∨̄`, `fullness` in `¬¬`), `ExtensionModel.AtOrder` drops `nr`. Statements keep their
    names and shapes up to the marks.
75. Extension carrier (owner decisions 4, 5, 14): the Scott subclass of the ground in the new
    `Forcing.ScottCarrier` (R2), `describesQ = isSheafΣnull describes IsScott …`, behind the unchanged
    `GenericQuotient` interface (`value`, `value-equality`, `representative`, membership). Ranks,
    stages, `scott` and `IsScott` appear only in `Forcing.ScottCarrier` and the facade (R2 grep gate).
    `Geology.GroundHierarchy` moves to `Forcing.` (M-17, R1b). `Forcing.SheafQuotient` stays unchanged
    until it is retired in R6.
76. Sites the codemod leaves (a rule that needs reading per site is not a regex): `rec♯` with a named
    target or a path target (use `rec¬¬` into a stable truth value, `rec≡`, or `Ω♯≡`), strong
    truncations at another level (`Forcing.FiniteSyntax.Along` at `ℓ₀`) or in `hProp` form, `nr` used as
    a function (small copies: decide along the level-(ℓ+1) proposition with `caseSheaf … describes`),
    host-path decisions (decision 68), `Classical.excluded-middle` and `WithResizing` (decision 74),
    `src` sheaf consumers handed `describes` (`lowerSheaf describes` or a level-(ℓ+1) proposition),
    sheaf-property definitions now typed at `isSheaf (ℓ-suc ℓ)`, `Pullback` sites, `𝒮̃ᵥ` with
    `stableTruth`, the V.Ordinal name moves, `describesL ds` (R1c), and the `where open Connectives` of
    `Doctrine.Realize`. The list with file and line is `route2-forcing/r0/manual-sites.tsv` in the
    coordinator's scratch.
77. Adopted by the coordinator (2026-10-13; proposed by lane A). State the results of `∣_∣¬¬`, `map¬¬` and `bind¬¬` in the unfolded form
    `(∥ Y ∥₁ → ⊥₀) → ⊥₀` (definitionally `⟨ ¬¬♯ Y ⟩♯`; bodies unchanged). Cause: a target `⟨ ¬¬♯ ?Y ⟩♯`
    has a defined head, so Agda checks the arguments before the target and infers the payload `?Y`
    from an untyped tuple or a pattern lambda (I-7); the old HIT target `∥ ?Y ∥♯[ ℓ ]` was a data type and
    fixed `?Y` from the expected type first. A Π target is rigid and is unified first. Evidence (lane A,
    one process, own interface removed, imports warm): with the codemod's `Forcing.Stable`,
    `Forcing.AtomicEquivalence` 57.13 s (baseline 1.167; `symmetric` 51.6 s alone), `UnionForcing` 1.875
    (0.659), `PairingForcing` 0.887 (0.381), `AtomicRegularity` 0.534 (0.157), `AtomicLocality` 1.403
    (0.630); with the unfolded result types in a scratch copy of the tree and nothing else changed: 1.251,
    0.673, 0.398, 0.159, 0.641, and 14 measured modules within 0.97x to 1.11x of the baseline. Every
    consumer checked unchanged. Until it is applied, a site can be cured by writing the payload type
    (`witness : Σ[ F ∶ S ] ⟨ … ⟩♯`, then `∣ witness ∣¬¬`), but that is per site and the profile shows
    the cost spread over every `map¬¬` chain (6x to 7x on `left`, `right`, `flip-bisim`).
78. D3 core interfaces after lane A (refines 74, 75). `Forcing.Doctrine.Realize`: `stableLogic ℓ` (was
    `sheafLogic`; `Forcing.OneCondition` still names `sheafLogic` and needs the rename);
    `Names.WithConstants.Realization memReg eqReg` (was `WithResizing`, no `nr`), with `∨̄→NegOr`,
    `∃̄→NegEx`, `NegOr→∨̄`. `Forcing.Doctrine.Quotient.AtFilter` keeps `_≈ᴳ_`, `_∈ᴳ_`, `R.𝒩` and
    `Congruence`, whose field `equivalence` is now `BinaryRelation.isEquivRel (λ x y → ⟨ x ≈ᴳ y ⟩♯)` of
    `Cubical.Relation.Binary.Base` (fields `reflexive`, `symmetric`, `transitive`, explicit arguments;
    the `isEquivRel♯` of `Forcing.SheafQuotient` takes a relation null at level ℓ and no longer fits).
    The carrier `Q`, `membership`, `𝒬` and `value-equality` are gone; `classes` moved to
    `AtFilter.WithCarrier 𝒬 value value-membership value-equality representative .WithConstants ι`, which
    takes the facade's data (`value-membership`, `value-equality` as paths of truth values,
    `representative` in `¬¬` form) and returns the `StrongHom`. What `GenericQuotient` must provide (R2):
    `structure`, `value`, those three facts, and a `Congruence` record with the new field names; `Truth`
    builds `classes` through `WithCarrier` (it uses `AtFilter.WithConstants.classes … congruence ν` today).
    `Forcing.FiniteSyntax.Along f cover` takes `cover : (b) → ⟨ ¬¬♯ (Σ[ a ∶ A ] f a ≡ b) ⟩♯` and returns
    `¬¬` lifts (no level `ℓ₀`). A path target from a `¬¬` existence over a carrier described at
    `ℓ-suc ℓ` is `sepSheaf describes ∥ _ ∥ₚ h x y (rec₁ (isSetS x y) …)` (`Forcing.Choice`; the same with
    `isSheafHProp♯ {ℓ-suc ℓ} {ℓ-suc ℓ}` for truth values in `Forcing.AtomicEquivalence.unfold`).

79. `describesL` (refines 69, which named `K10.LOrdinaryZFC`): defined once in the new module
    `K10.LDescribes {ℓ} (Ω♯r : Ω♯Resizing ℓ)`, `describesL : Description ℓ → isSheaf (ℓ-suc ℓ)
    (ZFStructure.S 𝒮̄ʟ)`, `describesL ds = isSheafΣnull ds isL λ x → stable→null (ℓ-suc ℓ) (isL x)
    (stableIsL ds x)` (`L.Stage`). No lane-B module consumes it (none passes a ground sheaf hypothesis
    over L). Consumers write `open import K10.LDescribes {ℓ} Ω♯r using ( describesL )` and keep the
    codemod's `describesL ds`; where an L instance still hands `isSheafL` to a `FromZFC`/`WithOperations`
    telescope (`K14.LCohenCertificate:19,34`, `K14.LCohenGround:36,70-73`) it becomes `describesL ds`.
80. Host-path decisions (refines 68 for the five sites of design section 3). A decision on a path of
    Boolean points needs no principle and no `Ω♯` proposition: into a truth value `Z` write
    `stable Z λ nz → …` (the former negative branch, its path hypothesis refuted through `nz`), into a
    path of the ground write `stable≡ reflect realize x y λ ne → …` (`Forcing.Extraction`). `byCases≡`
    takes an `Ω♯` proposition and does not fit a path proposition. Applied in
    `Compatibility.CompletionCertificate` (2), `Forcing.BooleanDensity` (1),
    `Forcing.BooleanPredicateClauses` (2).
81. `K11.LWitness.select φ γ : ⟨ γ ⊨̄ ∃̇ φ ⟩♯ → Σ[ x ∶ S ] ⟨ (x ∷ γ) ⊨̄ φ ⟩♯` over `𝒮̄ʟ` (stable on both
    sides; the strong `SatEx` argument is gone), as `K11.LSkolemHull` and `K14.LCohenModel` already
    call it. Inside: the stage `pickStage`/`pickWitness` of `L.ExistentialReflection ds Ω♯r`, then the
    `src` recipe `extractLeast … (leastExistsˢ (orderAt α oα) ⟪ Lset α ⟫≃ predicate (λ x → stable-small
    ds _ (stable⊨ φ _)) …)`, sealed at birth (`least`, S-1), with `L.Model.agree ds Ω♯r` at entry and
    exit. The strong predicate `(element x ∷ γ) ⊨̃ φ : Ω♯⁺ ℓ` stays inside the module (strong-form
    boundary of 67: `leastExistsˢ` and `pickWitness` supply and consume it).

82. L instances at the strong-form boundary (refines 67, 72; lane B2). Over `𝒮̄ʟ = 𝒮̄ᵥ ↾ isL` the atoms are
    the opaque stable atoms of `V.Description`: `⟨ x ∈ˢ y ⟩♯` is no longer definitionally `fst x ∈ᵗ fst y`
    and `⟨ x ≈ˢ y ⟩♯` is no longer a path. Where a strong `src` L lemma is fed or read, convert with
    `V.Description.{∈→, ∈←, ≈→, ≈←}`. Write the strong membership of `V♯` as `⟨ x ∈ y ⟩♯`
    (`V.Hierarchy._∈_`): `TruthView 𝒮̃ᵥ (stableTruth V♯)` is ill-typed and `TruthView 𝒮̃ᵥ (sheafTruth V♯)`
    names `sheafTruth`. Weaken `src` outputs by `strong→weak`; produce a strong membership from a weak
    hypothesis by `V.Description.stable∈`, a strong existential over L by `L.Stage.stable∃L ds`. Where
    `src` states the stable form, use it instead of converting the strong lemma: `L.Model.L⊨Basic Ω♯r`
    (`extensional`, `numeral-zero`, `numeral-suc`) and `L.Model.agree ds Ω♯r` for `⊨̃`/`⊨̄`. Strong
    eliminators (`recΩ`, `map♯`, `rec♯`, `∣_∣♯`) stay only on strong data from `src` into strong `src`
    inputs. Binding for the K14 consumers in R5.

83. Description hypotheses after the extension design (owner decisions 2, 3, 4, 7, 8 of
    `dev/forcing-route2-extension-2026-10.md`; refines 69, 70, 79; binding for phase 4).
    - Weak form. A module whose description hypothesis is only passed on, or consumed at formula
      level, binds `(describes : DefinableDescription)` (`open import Forcing.Extraction 𝒮 using
      ( DefinableDescription )`); a hypothesis on another structure `𝒯` keeps its name and takes
      `Forcing.Extraction.DefinableDescription 𝒯` (`target-sheaf`, `sheafT`, and the quantified
      `isSheaf (ℓ-suc ℓ) (ZFStructure.S 𝒯) →` of consequence types such as
      `Forcing.UltrafilterConsequence` and the Boolean rule modules). Argument sites are unchanged.
      A unique definable set is extracted by `describes φ unique exists` with `φ : Formula S 1`
      (a `…At` formula through `Forcing.Coding.unary` reads definitionally, as in
      `OrdinalMaximum.witness`, `CheckForcing.checkWitness`, `NameMapConstruction.result`);
      `Extraction.uniquely describes ext Q φ reading` for a `SetOf`. Separatedness of a carrier
      with stable atoms needs no hypothesis: `reflect` after `rec¬¬` into the atom
      (`Choice.WithEquality.same`).
    - Full form. Only a module that extracts a host predicate, decides into the carrier
      (`caseSheaf`, `isSheafΣnull`, `sepSheaf` on the carrier) or passes the hypothesis to such a
      module binds `(describesHost : isSheaf (ℓ-suc ℓ) S)` and passes `fromSheaf describesHost`
      where a weak-form module is applied. Below the core: `K11.CountablePoset`,
      `K11.GenericBridge`, and `K11.LCountableTransitive`, which defines `describesHost` and
      exports `describes = fromSheaf describesHost`. Above the core:
      `InternalGenericRealization` (`fiber`); `K11.LGeneric` passes `Ground.describesHost` to
      `K11.GenericBridge` and keeps `Ground.describes` elsewhere. `GroundEmbedding` takes the weak
      form (`CheckForcing` is weak).
    - L instances pass `definableL ds` (`K10.LDescribes`) where a weak-form module is applied and
      `describesL ds` only where the full form is consumed (`K11.LSkolemHull`,
      `K11.LCountableTransitive`). In `K14.{LCohenCertificate, LCohenGround, LCohenModel}` the ordinary
      library and `Cohen` take `definableL ds` (also where `isSheafL` is still written);
      `CohenCompletion` and `CompletionCertificate` (not yet ported) take it unless they keep the
      full form under this rule.
    - Gate (phase 4): `route2-forcing/laneB3/reach2.py` on the tree finds no
      `isSheaf (ℓ-suc ℓ)` binder in a module reached from an extension site.
84. Extension carrier (extension design decisions 1, 5, 6; supersedes 75 and the carrier part of 78;
    lane A3). `Forcing.QuotientCarrier N R equiv` (new) is the set quotient
    `N / (λ x y → ⟨ R x y ⟩♯)` of `Cubical.HITs.SetQuotients` for a stable equivalence relation:
    `Q`, `stable≡Q`, `representative` (unfolded `¬¬` form, 77), `classes`, `Rel`, `rel-lookup`,
    `elimPropVec`, `Rec.recVec`; `Structure mem left right` gives `membership` (`rec2` into `Ω♯`),
    identity as the path type (nullness from `stable≡Q`), `structure`, `value-membership` (`refl`),
    `value-equality`, `Sat ψ ν x` (constants `λ i → [ lookup i ν ]`) and
    `WithIota ι-name ι-resp ι-spec .definable : DefinableDescription structure` (Probe A).
    `Forcing.GenericQuotient.WithOperations.AtFilter` is the facade: the names of 78 unchanged
    (`ValidName`, `Carrier`, `value`, `membership`, `structure`, `value-equality`, `value-membership`,
    `representative`, `point`, `congruence`, `𝒻`, `isSetValidName`, `NameEquality`, `NameMembership`)
    plus `stable-identity : Stable≡ Carrier`, `Sat`, `Rel`, `rel-lookup`, `module WithIota`.
    Separatedness of the carrier is `stable-identity` (`GenericExtensionality.extensional`). `Truth`
    builds `classes` through `Doctrine.Quotient.AtFilter.WithCarrier`. Decision-6 grep gate: `[_]`,
    `eq/`, `recVec`, `ι-name` and the `SetQuotients` import occur only in `QuotientCarrier`,
    `GenericQuotient` and `IotaName`. `Forcing.SheafQuotient` and `Forcing.ClassicalSheaf` are deleted;
    `ExtensionModel` and `UltrafilterConsequence` (phase 4) still import `isSheaf/♯` from the former
    and take `IotaName`'s `definable` instead.
85. The ι-name (extension design section 3 (b), owner decision 5; lane A3).
    `Forcing.IotaName.FromZFC model describes .AtGeneric B R z order U generic`, with the ground's weak
    form `describes : DefinableDescription`, exports `ι-name`, `ι-resp`, `ι-spec` in the shape of
    `WithIota` and `definable : Forcing.Extraction.DefinableDescription structure`; also `Sol`, `Θ`,
    `θ`, `θ-reading` and `module Iota ψ ν` (`E`, `membership-E`). For `ψ : Formula (Fin k) 1` and
    names `ν`: `Dom = { r ∈ B | ∃ y. Name B y ∧ r ⊩ ψ(y) }`; the bound is the least stage `V_m`
    (`Geology.ClosurePoint.VStage`, `m` an ordinal) that holds, for each `r ∈ Dom`, a name `y` with
    `r ⊩ ψ(y)`: unique by `trichotomy` and `vstage-unique`, existing by collection over `Dom`,
    `rank-stage` and foundation on `{ β ∈ m₀ + 1 | Good β }`, extracted by `describes` and sealed at
    birth (opaque `stage`, S-1). `W` is the set of names in that stage, and
    `E = comprehend W B (p ⊩ θ(a))` with `θ(z) = ∃x. (ψ x ∧ ∀y. ψ y → y = x) ∧ z ∈ x`.
    `membership-E : w ∈ [E] ≡ Θ w` uses `value-entry-reading` and `canonical-truth`; `ι-spec` and
    `ι-resp` follow by `extensional` (Probe B). `forceAt` is opaque: transparent, the conversion
    between a module copy of `comprehend` and the original unfolded the forcing code of `θ` (`entry-E`
    6.1 s; sealed, under 10 ms). Scope: generic filters only. At a `Meets` point that is not generic
    (`UltrafilterPoint.AtUltrafilter`, a Boolean ultrapower) the entry reading of names is false in
    general (a mixed name over a maximal antichain missed by the ultrafilter), so this construction
    gives no `ι-spec` for `ExtensionModel.AtMeets`/`AtPoint`, `OrdinaryQuotient.AtUltrafilter`,
    `CohenOrdinaryNotCH.AtUltrafilter` or `K14.LCohenModel`; see the lane A3 open items.

86. The ι-name at every `Meets` point (coordinator, phase 4; lane A4). `Forcing.IotaName` proves the
    ι-name's specification at the forcing level, `1 ⊩ ∀w (w ∈ E ↔ θ w)` (`AtOrder.Iota.membership-forced`),
    and derives `membership-E` at any `Meets` point from `Truth.AtMeets`'s `canonical-truth`, with
    carrier extensionality from the forced extensionality sentence; `AtMeets` exports `definable`, and
    `AtGeneric` is its instance at `FromGeneric.meets`. No generic hypothesis enters the L or ultrafilter
    routes. `IotaName` is ZF level (`WithOperations ops models describes`, `FromZFC` wrapper); 432 lines,
    3.16 s. Details in the lane A4 log.

87. The extension's description principle (decision 86; lane A4). `Forcing.ExtensionModel.AtMeets` (and
    `AtGeneric`, `AtPoint`) export `describesQ : Forcing.Extraction.DefinableDescription structure`
    (`Forcing.IotaName.WithOperations.AtMeets.definable`) in place of `sheafQ`, typed by the named
    statement `Described = Forcing.Extraction.DefinableDescription structure` (C-31: a consumer that
    applies a `DefinableDescription 𝒯` binder at a body-written `structure` otherwise unfolds the
    description at every leaf; `UltrafilterConsequence.reached` 426 ms to under 30 ms); the name `sheafQ` is gone,
    and so is `isSheaf/♯`. Re-exports follow: `OrdinaryQuotient.…AtUltrafilter`,
    `CohenOrdinaryNotCH.…AtUltrafilter`, `K14.LCohenModel` export `describesQ`. Consumers replace
    `Extension.sheafQ` (and `Reflection.Truth.sheafQ`, `sheafQ` in `using` lists) by `describesQ`;
    argument positions are unchanged (the weak binder of 83). `ExtensionModel.AtGeneric` still
    re-exports `extensional` and `value-entry-reading` from `GenericExtensionality`.

88. A rigid head for `DefinableDescription` (proposed by lane B4, applied 2026-10-14 by the
    coordinator in record form; names are placeholders for the owner). `Forcing.Extraction` keeps the
    Π type transparent and exported as `Describing`, and makes `DefinableDescription` a one-field record
    `record DefinableDescription where constructor describing; field describe : Describing`, opened
    publicly (`describe` is importable from `Forcing.Extraction 𝒮`). Eliminate by `describe describes …`
    (`uniquely`, `OrdinaryNaturals`, `NameMapConstruction`, `CheckForcing`, `Choice`, `OrdinalMaximum`,
    `IotaName`); introduce by the copattern `d .describe φ … = …` (`fromSheaf`,
    `QuotientCarrier.WithIota.definable`) or by `describing`. Argument positions are unchanged.
    Cause (Q-1, C-1, A-1): a consumer that passes `Extension.describesQ` to a library module compares
    `DefinableDescription` at two convertible spellings of the structure; transparent, both sides
    unfolded to the Π with `_⊨_` and `stableTruth (S _)` (0.21 to 0.78 s per site, `ProbeB4/DQ2`,
    `LGen5`, `LGen7`). The record head is rigid, so only the structure arguments are compared, as with
    the opaque seal B4 proposed, without an `opaque`/`unfolding` block. Record against seal (gate,
    own interface removed, imports warm, minimum of two): `K11.LGeneric` 0.402 against 0.393 s,
    `Geology.SmallForcing` 1.178 against 1.184 s, `Geology.Definability` 2.107 against 2.016 s; all three
    pass their bounds, so the seal was not applied. Lane A4's retyping of `describesQ` in
    `CohenOrdinaryNotCH` is kept: without it the module plus `K14.LCohenContinuum` and
    `K14.LCohenCompatibility` take 0.411 s against 0.387 s with it (minimum of five). Figures in the
    decision-88 log.

89. A facade exports real definitions, not module-application copies (coordinator, 2026-10-14; class-2
    diagnosis). Cause (C-31, A-5, M-6): `Forcing.GenericQuotient.WithOperations.AtFilter` exported
    `membership`, `structure`, `value-membership` and `value-equality` by `open Carried public`, with
    `Carried = Classes.Structure …` and `Classes = Forcing.QuotientCarrier …`. Agda inlines a copy in a
    body, so every consumer use of `Extension.structure` or `membership` expanded to
    `QuotientCarrier.Structure.structure` with six arguments (`ValidName`, `NameEquality`, the
    equivalence, `NameMembership`, two congruence lambdas), each carrying the 14 facade parameters;
    the retired `SheafQuotient` facade exported real definitions, so inlining stopped at
    `AtFilter.structure` and its parameters. The bigger terms cost in every conversion, in
    serialization, dead-code analysis and `InstantiateFull` (probe `CF2`: 0.899 s on the old tree,
    3.332 s on the new, 0.806 s cured; conversion counts +17 % while the time doubled). Rule: a facade
    over a nested module application re-exports only what must stay a copy and wraps every other
    export in a real definition. Cure: `open Carried public` keeps `Sat` and `module WithIota`;
    `membership`, `structure`, `value-membership`, `value-equality` are definitions whose reading
    statements are restated in facade terms (definitionally the same; +13 −1 lines, no consumer
    edits). Did not pay (S-15): sealing `membership`, `stable≡Q` or `value-equality` (`CohenFamily`
    5.35 to 5.30 s); naming the congruence arguments (4.97 s). `identity` cannot be sealed: consumers
    rely on `⟨ x ≈ y ⟩♯` being `x ≡ y` definitionally. The eight class-2 misses and two class-1
    modules of 88 (gate seconds, baseline / before / after): `NameValueGraphs` 1.541 / 1.911 / 1.564,
    `CohenFamily` 3.071 / 5.351 / 2.861, `NoNewOrdinals` 1.612 / 2.386 / 1.581, `CohenNotCH` 2.237 / 3.829 / 2.111,
    `CohenGenericConsequences` 0.834 / 1.783 / 0.777, `InternalGenericRealization` 1.715 / 2.317 /
    1.706, `K11.LCohen` 7.495 / 11.603 / 7.312, `K11.CountableCohenPresentations` 1.098 / 1.465 /
    0.834, `K11.LGeneric` 0.279 / 0.399 / 0.249, `Geology.Definability` 2.304 / 2.060 / 2.073. All 74
    facade dependents with a baseline pass; their slice is 69.7 s against 74.4 s (0.94x), highest
    ratio 1.12 (`K11.LGroundOperations`, 0.018 s).

Open item (coordinator or owner decision; not settled by the design): the `src` syntax lemmas
`FOL.Manipulation.Renaming.Sat` (`⊨-rename`), `FOL.Manipulation.Relabelling` (`⊨-map`, `embed-⊨`),
`FOL.Manipulation.ParameterAbstraction` (`⊨-abs`), `FOL.Manipulation.Relativization.Correct` and
`FOL.Coding` are still stated for `ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)` with `sheafTruth`. The tree in the
stable reading cannot apply them (14 sites in 10 modules, among them `Compatibility.CardinalSyntax`,
`Forcing.OrdinaryTheory`, `Forcing.Collection`, `Forcing.EntryInduction`, `Forcing.Truth`, upstream of
most of R1a). Their proofs are generic over the truth-value object (`FOL.Semantics.Agree` already
is), so either `src` takes a truth-value parameter there, as `FOL.Semantics` and `FOL.ZFModel` do, or
the tree carries stable copies. `FOL.Coding` uses only the carrier; `K11.LSkolemHull` can keep its code
carrier over `Ω♯⁺ ℓ-zero`.

## Route-2 lane R0 log

- New-`src` build root `_build/route2-typecheck/` (`bedrock.agda-lib` from `next-typecheck`, `src/` =
  the 123 `.lagda.md` of `src` at `e16e0d27`, `entry/SrcEntry.agda` importing the 46 `src` modules
  the ported tree uses, including `V.Description`, `V.Ordinal`, `V.Ordinal.Linear`, `V.Rank`,
  `Base.InternalClassical`, `L.Choice.FiniteStageOrders`). One process, `--safe`, timeout 900:
  exit 0, 141.5 s wall, peak RSS 1.75 GB (1,751,662,592 bytes), 122 `src` modules checked.
  `_build/next-typecheck/` untouched.
- Tools (`_build/forcing-validation/next/tools/`): `check.py` now includes `_build/route2-typecheck/src`
  (only change); `run2.sh` (`run.sh` against the new `src`); `gate.py [-n R] Module …` (own interface
  removed, imports warm, `--profile=modules`, minimum of R runs, table against the coordinator's
  baseline, slice sum, exit 1 on a gate failure, 2 on a stop); `codemod2.py` (`--dry`, `--head`,
  `--apply-head`; applied from the committed sources, idempotent: a second run changes nothing).
- `Forcing.Stable` (new, 41 nonblank lines), `Forcing.Extraction` (rewritten, 33), `Forcing.Surjective`
  (`¬¬` onto, 65): `--safe`, no postulate, hole, pragma or `trustMe`. Module times (`gate.py -n 2`):
  0.040 s, 0.048 s (baseline 0.027), 0.394 s (0.348): 0.48 s together.
- Codemod over 330 of the 336 other modules (excluded: the three above, `Forcing.SheafQuotient`,
  `Forcing.ClassicalSheaf`): nonblank lines 40,239 to 40,075 for the 341 committed files. No `Ω♯⁺`,
  `sheafTruth`, `NullResizing` binder, `Base.ResizedLEM` or `ClassicalSheaf` import is left in a
  codemodded module; one `open Connectives` is left (`Doctrine.Realize`, a `where` clause, R2).
  Manual sites: 109 (decision 76 and the open item).
- Smoke test (one process at a time, timeout 300): 25 codemodded modules of depth 0 and 1 attempted,
  14 pass. Failures: 6 from the open item (`Compatibility.CardinalSyntax`, `Forcing.Collection`
  directly; `Compatibility.{CodedRelations, ContinuumSyntax, FiniteSyntax, OrdinaryTheory}` through
  `CardinalSyntax`), and one each at listed manual sites: `Forcing.FiniteSyntax` (strong cover at
  `ℓ₀`), `K11.CountablePoset` (`nr` small copy), `K11.LWitness` (`Least`), `K15.OmegaCardinal`
  (`𝒮̃ᵥ` with `stableTruth`), `Forcing.Choice` (`rec♯` with a path target). `Forcing.SheafQuotient`
  (unchanged) checks against the new `src`.
- Gate of the 14 passing modules plus `Extraction`, `Surjective`, `SheafQuotient` (`gate.py -n 2`): every
  module passes its bound; slice sum 3.269 s against 2.931 s (1.12x, above the 1.10x slice bound;
  largest ratios `Compatibility.ForcingNotion` 1.38x, `K11.SemanticTransport` 1.18x,
  `Forcing.BooleanAlgebra` 1.17x, all under the 0.3 s allowance). Unchanged sources measure 0.99x to
  1.02x, so the method agrees with the baseline's.

## Route-2 lane A log

Phase 1 (2026-10-13): the 36 modules of `route2-forcing/laneA.txt`. All 36 check (`check.py`, one
process, `--safe`, timeout 300); none mentions `NullResizing`, `Base.ResizedLEM`, `sheafTruth`, `Ω♯⁺`,
a strong truncation, `Connectives`, `ClassicalSheaf`, `SheafQuotient`, a postulate, a hole or a pragma
(grep). Times: `gate.py -n 2` on the tree as it stands ("tree"), and the same method on a scratch copy
of the tree that differs only by decision 77 in `Forcing.Stable` ("77"). Baseline sum of the 36:
16.803 s; tree 76.904 s (4.58x; 19.772 s or 1.26x without `AtomicEquivalence`); with 77: 16.825 s
(1.00x), every module within its bound.

| Module | Base s | Tree s | Ratio | With 77 s | Edits beyond the codemod |
| --- | ---: | ---: | ---: | ---: | --- |
| `AxiomSyntax` | 0.078 | 0.078 | 1.00 | 0.076 | none |
| `Coding` | 0.336 | 0.369 | 1.10 | 0.350 | none |
| `Doctrine.Frame` | 0.160 | 0.167 | 1.04 | 0.173 | none |
| `FiniteSyntax` | 0.075 | 0.112 | 1.49 | 0.070 | `Along` on a `¬¬` cover (strong truncation at `ℓ₀`) |
| `AtomicSyntax` | 0.735 | 0.843 | 1.15 | 0.763 | none |
| `Choice` | 0.057 | 0.058 | 1.02 | 0.055 | path target: `sepSheaf describes ∥ _ ∥ₚ` |
| `Doctrine.Regular` | 0.385 | 0.380 | 0.99 | 0.383 | none |
| `Infinity` | 0.059 | 0.074 | 1.25 | 0.063 | none |
| `AtomicClosure` | 0.399 | 0.389 | 0.97 | 0.385 | none |
| `ConditionOrder` | 0.066 | 0.085 | 1.29 | 0.070 | none |
| `Doctrine.Generic` | 1.252 | 1.265 | 1.01 | 1.175 | none |
| `Doctrine.Realize` | 0.515 | 0.391 | 0.76 | 0.363 | `stableLogic`, `Realization`, `classical` (78) |
| `Generic` | 0.064 | 0.067 | 1.05 | 0.063 | none |
| `PairProperties` | 0.211 | 0.231 | 1.09 | 0.211 | named target `Target : Ω♯ (ℓ-suc ℓ)` for `rec¬¬` |
| `Definability` | 0.553 | 0.741 | 1.34 | 0.561 | none |
| `Doctrine.Quotient` | 1.570 | 1.569 | 1.00 | 1.477 | carrier out, `WithCarrier`, `isEquivRel` (78) |
| `Products` | 0.331 | 0.556 | 1.68 | 0.355 | none |
| `AtomicLocality` | 0.630 | 1.403 | 2.23 STOP | 0.641 | none |
| `Relations` | 0.184 | 0.211 | 1.15 | 0.186 | none |
| `AtomicRegularity` | 0.157 | 0.534 | 3.40 STOP | 0.156 | none |
| `Names` | 0.206 | 0.395 | 1.92 | 0.225 | none |
| `AtomicEquivalence` | 1.167 | 57.132 | 48.96 STOP | 1.312 | truth-value path: `sepSheaf isSheafHProp♯ ∥ _ ∥ₚ` |
| `FormulaCode` | 1.327 | 1.243 | 0.94 | 1.245 | none |
| `AtomicWitness` | 0.537 | 0.866 | 1.61 FAIL | 0.577 | none |
| `FormulaConstantMapping` | 1.918 | 1.919 | 1.00 | 2.045 | none |
| `FormulaInference` | 0.106 | 0.147 | 1.39 | 0.118 | codemod defect `: →` (2 sites) |
| `Logic` | 1.468 | 1.410 | 0.96 | 1.342 | `stableLogic` |
| `NameSeparations` | 0.228 | 0.224 | 0.98 | 0.227 | none |
| `Validity` | 0.022 | 0.029 | 1.32 | 0.026 | none |
| `EmptyForcing` | 0.134 | 0.154 | 1.15 | 0.147 | none |
| `NamePowers` | 0.340 | 0.390 | 1.15 | 0.373 | none |
| `NameUnions` | 0.070 | 0.078 | 1.11 | 0.074 | none |
| `PairingForcing` | 0.381 | 0.887 | 2.33 STOP | 0.447 | codemod defect `: →` (3 sites) |
| `Point` | 0.103 | 0.180 | 1.75 | 0.106 | none |
| `UltrafilterPoint` | 0.320 | 0.452 | 1.41 | 0.305 | none |
| `UnionForcing` | 0.659 | 1.875 | 2.85 STOP | 0.680 | none |

- Diagnosis of the stops (Part 0, Q-1 then I-7): per-definition profile of `AtomicEquivalence`: `symmetric`
  51.6 s of 60.7 s, `OnSupport.left` 5.1 s; the committed module against the old `src`: `left` 92 ms,
  `right` 122 ms, `flip-bisim` 65 ms, `symmetric` under 22 ms. Writing the payload type of the
  `∣ … ∣¬¬` tuple in `symmetric` took it to under 50 ms, and in `left` from 4.8 s to 0.7 s; giving
  `map¬¬` a Π result type locally took `flip-bisim` from 468 to 88 ms. Hence decision 77; the per-site
  experiments were reverted, so the tree holds the plain port and the stops stand until 77 is applied.
- Decisions added: 77 (proposal for `Forcing.Stable`), 78 (D3 core interfaces). Open needs for
  modules outside lane A: `Forcing.OneCondition` (`sheafLogic`), `Forcing.GenericQuotient` and
  `Forcing.Truth` (decision 78), and the codemod defect `: →` left by a deleted `nr` binder in
  `Forcing.CollectionSchema:176`, `Forcing.CheckAbsoluteness:121`, `Forcing.ReplacementSchema:216`.
- Stopping point: the list is done. Gate-blocked on decision 77: `AtomicLocality`, `AtomicRegularity`,
  `AtomicEquivalence`, `AtomicWitness`, `PairingForcing`, `UnionForcing` (and the slice sum). After 77
  is applied, re-run `gate.py -n 2` on the 36 modules; nothing else is pending in lane A.

## Route-2 lane B log

- Scope: the 55 modules of `route2-forcing/laneB.txt` plus the new `K10.LDescribes`. All 56 check
  (`check.py` under `timeout 300`, one process, `--safe`); no postulate, hole, pragma, `trustMe`, `Dec`,
  `NullResizing`, `Base.ResizedLEM`, `sheafTruth` or warning. The only strong form left is the
  `Ω♯⁺ ℓ` predicate inside `K11.LWitness` (decision 81).
- Gate after decision 77 (`gate.py -n 2`, all 55 with a baseline): every module passes; slice sum
  16.976 s against 17.596 s (0.96x). Table below (new = that run).
- Before decision 77 the same modules measured a slice of 1.15x to 1.19x with `gate.py`. Diagnosis (Q-1,
  C-1, I-7): per definition the cost sat in `map¬¬` chains (`NameConstruction.adjoin-support` 27 ms legacy,
  149 ms new; `AtomicExtensionality…right` 29 ms, 249 ms). In a probe copy of `NameConstruction`,
  writing `{Y}` cut `adjoin-support` to 84 ms, `{X}` alone did nothing, and the eliminators stated with
  the unfolded type `(∥ Y ∥₁ → ⊥₀) → ⊥₀` gave 25 ms (the hProp spelling `⟨ ¬ ¬ ∥ Y ∥ₚ ⟩` 137 ms):
  the same cause as decision 77, which removed it. Part of the earlier excess was also contention with
  the other lane's process: a same-session paired run of the legacy sources (copies of the baseline tree
  and the legacy `src` interfaces in the lane's scratch, `pairgate.py`) put `CompletionCertificate` at
  1.05x where `gate.py` read 1.14x to 1.16x.
- Stopping point: the list is done; nothing pending in lane B. Consumers outside the list that must
  follow decisions 79 and 81 when they are unblocked: `K10.LOrdinaryZFC`, `K11.LSkolemHull`,
  `K11.LCountableTransitive`, `K14.{LCohenCertificate, LCohenGround, LCohenModel}`, `K15.LContinuum`
  (import `describesL`; `isSheafL` as a ground hypothesis becomes `describesL ds`).

| Module | Baseline s | New s | Ratio | Edits beyond the codemod |
| --- | ---: | ---: | ---: | --- |
| `Compatibility.TruthAlgebra` | 0.015 | 0.013 | 0.87 | codemod only |
| `Forcing.BooleanAlgebra` | 0.086 | 0.092 | 1.07 | codemod only |
| `Forcing.Transitivity` | 0.018 | 0.019 | 1.06 | codemod only |
| `K10.DefinableFixedPoint` | 0.120 | 0.130 | 1.08 | codemod only |
| `K11.CountablePoset` | 0.333 | 0.253 | 0.76 | rework (design 3, decision 11): `Case` removed, `caseSheaf` along level-(ℓ+1) propositions with `sheafC`/`describes`; local `Least`, `least` (¬¬ least index by `WFI.induction <-wellfounded` and `byCases`); `Steps` in `¬¬♯`; `stableC` by `sepSheaf`; `stepData` by `sheaf→extraction Condition sheafC` (opaque) |
| `K11.LWitness` | 0.053 | 0.067 | 1.26 | `src` least-witness recipe, `select` in the stable reading (decision 81) |
| `K11.NatCoding` | 0.069 | 0.053 | 0.77 | codemod only |
| `K11.SemanticTransport` | 0.245 | 0.251 | 1.02 | codemod only |
| `K15.OmegaCardinal` | 0.130 | 0.117 | 0.90 | `TruthView 𝒮̃ᵥ (stableTruth V♯)` (ill-typed) replaced by `⟨ δ ∈ ω ⟩♯` of `V.Hierarchy._∈_`; `strong→weak` at the two `src` inputs (`∈#-elim`, `ω→`) |
| `Compatibility.CompilerInterface` | 0.026 | 0.026 | 1.00 | codemod only |
| `Compatibility.ForcingNotion` | 0.123 | 0.138 | 1.12 | codemod only |
| `Forcing.BooleanImplication` | 0.268 | 0.277 | 1.03 | codemod only |
| `Forcing.CheckSyntax` | 0.136 | 0.141 | 1.04 | codemod only |
| `Forcing.DefinableValueImages` | 0.144 | 0.143 | 0.99 | codemod only |
| `Forcing.NameMapSyntax` | 0.229 | 0.205 | 0.90 | codemod only |
| `Forcing.OrdinalPairSyntax` | 0.098 | 0.101 | 1.03 | codemod only |
| `Forcing.OrdinalSyntax` | 0.085 | 0.084 | 0.99 | codemod only |
| `Forcing.PowerSyntax` | 0.031 | 0.029 | 0.94 | codemod only |
| `Forcing.RecursionSyntax` | 0.252 | 0.275 | 1.09 | codemod only |
| `Forcing.WellOrder` | 0.121 | 0.126 | 1.04 | codemod only |
| `K11.Elementarity` | 0.301 | 0.255 | 0.85 | codemod only |
| `Compatibility.CompletionCertificate` | 2.795 | 2.777 | 0.99 | two host-path decisions by `stable` (decision 80) |
| `Compatibility.FormulaLaws` | 0.126 | 0.129 | 1.02 | codemod only |
| `Forcing.BooleanInfinitary` | 0.159 | 0.163 | 1.03 | codemod only |
| `Forcing.FunctionSyntax` | 0.187 | 0.199 | 1.06 | codemod only |
| `Forcing.OrderTypeSyntax` | 0.125 | 0.125 | 1.00 | codemod only |
| `Forcing.OrdinalMaximum` | 0.179 | 0.174 | 0.97 | codemod only |
| `Forcing.Values` | 0.382 | 0.362 | 0.95 | codemod only |
| `Forcing.AtomicValueGraphs` | 3.427 | 3.537 | 1.03 | codemod only |
| `Forcing.CardinalSyntax` | 0.172 | 0.170 | 0.99 | codemod only |
| `Forcing.ChainCondition` | 0.124 | 0.126 | 1.02 | codemod only |
| `Forcing.FiniteSets` | 0.059 | 0.061 | 1.03 | codemod only |
| `Forcing.FunctionRenaming` | 0.029 | 0.028 | 0.97 | codemod only |
| `Forcing.GroundFunctions` | 0.278 | 0.272 | 0.98 | codemod only |
| `Forcing.HartogsSyntax` | 0.215 | 0.222 | 1.03 | codemod only |
| `Forcing.RegularOpenSyntax` | 0.268 | 0.253 | 0.94 | codemod only |
| `Forcing.UltrafilterAcceptance` | 0.221 | 0.218 | 0.99 | codemod only |
| `Forcing.BinaryRelations` | 0.140 | 0.140 | 1.00 | codemod only |
| `Forcing.HartogsTransport` | 0.014 | 0.014 | 1.00 | codemod only |
| `K11.GenericBridge` | 0.300 | 0.243 | 0.81 | codemod only |
| `Forcing.BooleanOrder` | 0.166 | 0.165 | 0.99 | codemod only |
| `Forcing.BooleanDensity` | 0.238 | 0.228 | 0.96 | one host-path decision by `stable` with a typed helper `zero≤` (decision 80) |
| `Forcing.BooleanSupremum` | 0.065 | 0.070 | 1.08 | codemod only |
| `Forcing.PossibleValueSyntax` | 0.501 | 0.509 | 1.02 | codemod only |
| `Forcing.AtomicBoolean` | 0.284 | 0.292 | 1.03 | `rec♯` into a path of truth values replaced by `Ω♯≡` of two `rec¬¬` with a typed `read` |
| `Forcing.BooleanPredicateClauses` | 0.189 | 0.172 | 0.91 | host-path decisions by `stable` and `stable≡` (decision 80); `stableTruth` moved into the pre-declaration import (the codemod used it in the telescope before importing it) |
| `Forcing.NameAtomicComparison` | 1.988 | 1.587 | 0.80 | codemod only |
| `Forcing.NameConstruction` | 0.239 | 0.237 | 0.99 | codemod only |
| `Forcing.NameRoundtripSyntax` | 0.432 | 0.298 | 0.69 | codemod only |
| `Forcing.NameWeights` | 0.187 | 0.194 | 1.04 | codemod only |
| `Forcing.PossibleCoverSyntax` | 0.452 | 0.455 | 1.01 | codemod only |
| `Forcing.AtomicExtensionality` | 0.149 | 0.140 | 0.94 | codemod only |
| `Forcing.GraphOperations` | 0.115 | 0.119 | 1.03 | codemod only |
| `Forcing.NameCollections` | 0.229 | 0.221 | 0.97 | codemod only |
| `Forcing.NamePairs` | 0.279 | 0.281 | 1.01 | codemod only |
| `K10.LDescribes` | - | 0.010 | - | new (decision 79), 11 nonblank lines |

## Route-2 lane A2 log

Phase 2 (2026-10-13): the 19 modules of `route2-forcing/A2.txt`, the move of `Geology.GroundHierarchy`
to `Forcing.GroundHierarchy`, the new `Forcing.ScottCarrier`. Times: `gate.py -n 2` (own interface
removed, imports warm, minimum of two runs). A module is announced as soon as it passes its gate.

| Module | Base s | New s | Ratio | Edits beyond the codemod |
| --- | ---: | ---: | ---: | --- |
| `Collection` | 0.049 | 0.053 | 1.08 | `Renaming.Sat 𝒮 (stableTruth _) ι` |
| `EntryInduction` | 0.105 | 0.104 | 0.99 | `Renaming.Sat 𝒮 (stableTruth _) id` |
| `ParameterSyntax` | 0.276 | 0.267 | 0.97 | `⊨-map 𝒮 (stableTruth _)` (2) |
| `Foundation` | 0.053 | 0.058 | 1.09 | codemod only |
| `OrdinaryTheory` | 0.521 | 0.582 | 1.12 | `Renaming.Sat 𝒮 (stableTruth _)` (2), `⊨-map 𝒮 (stableTruth _)` (2) |
| `OrdinaryOperations` | 0.281 | 0.276 | 0.98 | codemod only |
| `BoundedInduction` | 0.079 | 0.089 | 1.13 | codemod only |
| `OrdinaryNaturals` | 0.333 | 0.372 | 1.12 | codemod only |
| `SetFunctions` | 0.360 | 0.387 | 1.08 | codemod only |
| `ProductBounds` | 0.419 | 0.443 | 1.06 | codemod only |
| `DefinableRecursion` | 0.654 | 0.708 | 1.08 | codemod only |
| `OrdinaryOrdinals` | 0.437 | 0.460 | 1.05 | codemod only |
| `BoundedRecursion` | 0.025 | 0.028 | 1.12 | codemod only |
| `TransitiveHull` | 0.350 | 0.405 | 1.16 | codemod only (within baseline + 0.3 s) |
| `OrdinalRanks` | 0.467 | 0.486 | 1.04 | codemod only |
| `GroundHierarchy` (moved) | 0.980 | 0.909 | 0.93 | `Geology.GroundHierarchy` moved to `Forcing.GroundHierarchy` (M-17), module line only; baseline of the old name |

- `Geology.GroundHierarchy` is now `Forcing.GroundHierarchy` (file moved, stale interface removed).
  Its six consumers `Geology.{ClosurePoint, Definability, GroundClosure, GroundCodes, GroundCoding,
  GroundCandidate}` were re-pointed on the import lines and the `private module Hierarchy =
  Forcing.GroundHierarchy.FromZFC …` lines only (nothing else changed there).

- Slice of the 16 gated modules: 5.627 s against 5.389 s (1.04x); every module within its bound.
  `dev/forcing-acceptance/acceptance.json` still names `Geology/GroundHierarchy.agda` (R6).
- STOP at item 3 (`Forcing.ScottCarrier`), design stop rule; items 4 and 5 (`GenericQuotient`,
  `GenericExtensionality`, `Truth`) not started, since their carrier is the open question. The Scott
  carrier cannot be built over the abstract ground from `(model : OrdinaryZFC) (describes : isSheaf
  (ℓ-suc ℓ) S)`. The Scott set of a class is `{ v ∈ stage | Mem x v }` with `Mem x v` built from
  `_≈ᴳ_ = Gt (eqF …)`, which depends on the generic predicate `U`; the ground offers separation only
  for formulas of `Formula S 1` (`OrdinaryOperations.hasSeparation`, `Generic.WithSeparation`), and
  `U` is no formula. No tree module supplies separation by an arbitrary stable predicate (grep), the
  ingredient design section 6 lists as present. Nor can any hypothesis on the ground supply it
  consistently with generic filters: in a classical host, take a countable ground `M` (it satisfies
  `OrdinaryZFC` and, classically, `describes`), Cohen forcing coded with all conditions of one rank,
  and an `M`-generic `U` (Rasiowa-Sikorski). With `x_p = {(∅̌ , p)}`, `x_p ≈ᴳ 1̌` iff `U p`, and all
  `x_p` and `1̌` have the minimal rank of their class, so `U = { p ∈ B | x_p ∈ scott 1̌ }` would be a
  set of `M` by formula separation with the parameter `scott 1̌ ∈ M`; a generic over an atomless
  order is never a ground set (it misses the dense set `B ∖ U`). So `scott` with the specification
  of round 6 (G1) exists only for grounds with separation by host predicates (round 6 instantiated it
  at `V♯` with `sr`), which excludes L as a ground whenever the host has a generic over L.
  Re-plan needed (coordinator, owner): options seen here, none tried: (a) keep the HIT
  `ValidName /♯ ≈ᴳ` behind the facade (about 50 lines: the former `Doctrine.Quotient` carrier
  block, R♯ by `lowerNull`, carrier identity `Ω♯`-valued through P6's `stable≡Q`); it gives no
  `isSheaf (ℓ-suc ℓ) Carrier`, which `ExtensionModel`, `GroundEmbedding`, `K11.LGeneric`,
  `OrdinaryQuotient` and geology consume; (b) replace the extension's `describes` by extraction of
  formula-defined, uniquely existing sets obtained through the forcing theorem and fullness
  (mixing), if every consumer of `describesQ` uses `extracts` only on formula predicates (not
  checked); (c) a ground hypothesis of predicate separation, which by the argument above makes every
  generic over an atomless order contradictory.

- announced: Forcing.Collection
- announced: Forcing.EntryInduction
- announced: Forcing.ParameterSyntax
- announced: Forcing.Foundation
- announced: Forcing.OrdinaryTheory
- announced: Forcing.OrdinaryOperations
- announced: Forcing.BoundedInduction
- announced: Forcing.OrdinaryNaturals
- announced: Forcing.SetFunctions
- announced: Forcing.ProductBounds
- announced: Forcing.DefinableRecursion
- announced: Forcing.OrdinaryOrdinals
- announced: Forcing.BoundedRecursion
- announced: Forcing.TransitiveHull
- announced: Forcing.OrdinalRanks
- announced: Forcing.GroundHierarchy (was Geology.GroundHierarchy)

## Route-2 lane B2 log

Phase 2 (2026-10-13): the 124 modules of `route2-forcing/nonabove.txt`. All 124 check (`check.py` under
`timeout 300`, one process, `--safe`), started in dependency order as lane A announced the ordinary
library. No module of the list mentions `NullResizing`, `Base.ResizedLEM`, `Base.InternalLEM`,
`sheafTruth`, `ClassicalSheaf`, `SheafQuotient`, `open Connectives`, `Dec`, `lem`, a postulate, a hole, a
pragma or `trustMe` (grep). The only strong-form names are at the `src` boundary of the L instances
(decision 82): `Ω♯⁺ ℓ` for the predicate of `L.InjectionComposition.Relation` in
`K15.InjectionComparison`, and `∣_∣♯`, `map♯`, `recΩ`, `rec♯` on strong data that `src` supplies and
consumes there.

Edits beyond the codemod, by kind (count of modules):

- `src` G1 signatures, `(stableTruth _)` after the structure: `Renaming.Sat` (`Compatibility.CardinalSyntax`),
  `⊨-map` (`Forcing.{Fibers, FiniteInduction, CoverBounds}`), `⊨-map`, `embed-⊨`, `⊨-abs`
  (`K11.LSkolemHull`): 5.
- `byCases≡ isSetS describes` (codemod defect) to `byCases≡ (stable≡ reflect realize)` (decision 68):
  `Forcing.CCCFibers`, 1.
- `Forcing.StrongTheory`: the membership-induction predicate is null at `ℓ` by `stable→null ℓ … (stable …)`
  (a stable truth value is null at every level); `hasChoice` reads `src`'s new choice field, whose cells
  are `∃!ˢ` truth values rather than contractible fibres: 1.
- L instances at the `src` boundary (decision 82): opaque stable atoms through `∈→ ∈← ≈→ ≈←`, strong
  membership of `V♯` written `⟨ x ∈ y ⟩♯`, `IsOrd` from `V.Ordinal`, `strong→weak` on `src` outputs,
  `stable∈` or `stable∃L ds` where a strong target must be produced from a weak input, the stable
  records `L⊨Basic Ω♯r` (`extensional`, `numeral-zero`, `numeral-suc`) and `L.Model.agree ds Ω♯r`
  where the strong `src` lemma has a stable counterpart: `K10.{LCollection, LOrdinaryZFC}`,
  `K11.{LSkolemHull, LCountableTransitive}`, `K15.{OrdinalComparison, PairComparison,
  OmegaPowerComparison, InjectionComparison, LOmegaContinuum, LContinuum}`: 10.
- Statement changes (all in L instances, no consumer outside the module except as noted):
  - `K15.OrdinalComparison.ord-agrees`: right side `IsOrdₚ (fst α) , stable→null (ℓ-suc ℓ) _
    (stableIsOrd (fst α))` (was `nullIsOrd`, a level-`ℓ` nullness that no longer fits `Ω♯ (ℓ-suc ℓ)`).
  - `K15.InjectionComparison.Compare.injectable-to`: result `⟨ ¬¬♯ (Σ[ F ∶ S ] InjCode F a b) ⟩♯`
    instead of the strong `InjL a b` (weak to strong is not free for this data); its only consumer
    `cardinal-from` eliminates it into `⊥`.
  - `K15.OmegaPowerComparison.isPowerSet-pins` keeps `⟨ p ≈ˢ 𝒫 a ⟩♯` (now opaque); its consumer
    `K15.LOmegaContinuum.power-pin` reads it with `≈→`.
  - `K11.LSkolemHull.choose`: `caseSheaf (fst (γ ⊨̄ ∃̇ matrix φ)) (describesL ds)` along the stable
    truth value (design 3; the `nr` small copy `small` is gone); the enumeration's sheaf is
    `isSheafΣnull (describesL ds) Hull`; `well-founded` runs `foundationL` on the strong relation
    `λ y z → ⟨ fst y ∈ fst z ⟩♯`.
  - `K11.LCountableTransitive`: `structure = 𝒮̄ᵥ ↾ (λ x → fst (x ∈ ground))` (was `𝒮̃ᵥ`, ill-typed
    against its declared `Ω♯ (ℓ-suc ℓ)`); `describes = isSheafΣnull ds … (stable→null (ℓ-suc ℓ) _
    (stable∈ x ground))` (was a level-`ℓ` sheaf under the level-`(ℓ+1)` type); `inverse-data` by
    `sheaf→extraction` from the weak `embedding-onto` (opaque, as before).
  - `K15.InjectionComparison.Repair.P` is a hand-built strong conjunction (`_∧_` with `null∧ ℓ`), the
    predicate type `L.InjectionComposition.Relation` takes.

Gate (`gate.py -n 2`, own interface removed, imports warm, minimum of two runs):

| Module | Base s | New s | Ratio | Edits beyond the codemod |
| --- | ---: | ---: | ---: | --- |
| `Compatibility.CardinalSyntax` | 0.623 | 0.654 | 1.05 | `Renaming.Sat 𝒮 (stableTruth _) id` |
| `Compatibility.CodedRelations` | 0.071 | 0.071 | 1.00 | codemod only |
| `Compatibility.ContinuumSyntax` | 0.401 | 0.444 | 1.11 | codemod only |
| `Compatibility.FiniteSyntax` | 0.092 | 0.092 | 1.00 | codemod only |
| `Compatibility.OrdinaryTheory` | 0.075 | 0.074 | 0.99 | codemod only |
| `K10.LCollection` | 0.065 | 0.072 | 1.11 | 82: `agree ds Ω♯r` both ways, `∈→`/`∈←`, `IsOrd` from `V.Ordinal` |
| `K15.InjectionComparison` | 0.693 | 0.746 | 1.08 | 82: rewrite at the boundary; strong `Repair.P`; `stable∃L ds` in `from-injection`; `injectable-to` in `¬¬` form |
| `K15.OmegaPowerComparison` | 0.152 | 0.151 | 0.99 | 82: `L⊨Basic Ω♯r` (`extensional`, `numeral-zero`, `numeral-suc`); `ω-specL` read through `∈→`/`∈←` |
| `K15.OrdinalComparison` | 0.106 | 0.118 | 1.11 | 82: atoms through `∈→ ∈← ≈→ ≈←`; `ord-agrees` nullness by `stableIsOrd` |
| `K15.PairComparison` | 0.142 | 0.166 | 1.17 | 82: atoms converted; strong membership targets by `stable∈` (local `rec∈`) |
| `Compatibility.ChainConditions` | 0.074 | 0.087 | 1.18 | codemod only |
| `Compatibility.MapSyntax` | 0.051 | 0.056 | 1.10 | codemod only |
| `K11.LSkolemHull` | 0.486 | 0.447 | 0.92 | `choose` by `caseSheaf … (describesL ds)` (`small` gone); `⊨-map`/`embed-⊨`/`⊨-abs` with `stableTruth`; enumeration sheaf `describesL ds`; strong relation for `foundationL` |
| `K15.LOmegaContinuum` | 0.465 | 0.473 | 1.02 | 82: `strong→weak` on `L⊨GCH`; `≈→` in `power-pin` |
| `K11.LCountableTransitive` | 0.237 | 0.240 | 1.01 | 82: `𝒮̄ᵥ ↾`; `describes` from `ds`; `L⊨Basic` `extensional`; `inverse-data` by `sheaf→extraction` |
| `Forcing.OrdinaryModelTransport` | 0.073 | 0.084 | 1.15 | codemod only |
| `Forcing.StrongTheory` | 0.100 | 0.088 | 0.88 | induction predicate null at `ℓ` by `stable→null`; `hasChoice` from `src`'s `∃!ˢ` cells |
| `Geology.PairProperties` | 0.181 | 0.182 | 1.01 | codemod only |
| `Forcing.GroundOrdinals` | 0.186 | 0.206 | 1.11 | codemod only |
| `Forcing.InternalBooleanFilter` | 0.240 | 0.266 | 1.11 | codemod only |
| `Forcing.MinimalSelection` | 0.568 | 0.631 | 1.11 | codemod only |
| `Forcing.RegularOpen` | 0.754 | 0.843 | 1.12 | codemod only |
| `Forcing.WellOrderInduction` | 0.094 | 0.107 | 1.14 | codemod only |
| `Geology.Relations` | 0.142 | 0.150 | 1.06 | codemod only |
| `K10.LOrdinaryZFC` | 0.011 | 0.013 | 1.18 | 82: `reflect`/`realize` through `≈→`/`≈←` |
| `Forcing.BoundedFunctionSyntax` | 0.206 | 0.212 | 1.03 | codemod only |
| `Forcing.CanonicalPairOrder` | 1.053 | 1.255 | 1.19 | codemod only |
| `Forcing.Cantor` | 0.179 | 0.204 | 1.14 | codemod only |
| `Forcing.CardinalPredicateAlignment` | 0.277 | 0.301 | 1.09 | codemod only |
| `Forcing.GroundNaturals` | 0.287 | 0.315 | 1.10 | codemod only |
| `Forcing.InternalBooleanChains` | 0.332 | 0.354 | 1.07 | codemod only |
| `Forcing.InternalBooleanExtension` | 0.426 | 0.461 | 1.08 | codemod only |
| `Forcing.OrderPullback` | 0.309 | 0.358 | 1.16 | codemod only |
| `Forcing.SubsetOrder` | 0.073 | 0.073 | 1.00 | codemod only |
| `Geology.Uniqueness` | 0.124 | 0.122 | 0.98 | codemod only |
| `Forcing.InternalBooleanDecision` | 0.457 | 0.498 | 1.09 | codemod only |
| `Forcing.NameFamilies` | 0.191 | 0.199 | 1.04 | codemod only |
| `Forcing.Mixing` | 0.472 | 0.538 | 1.14 | codemod only |
| `Forcing.CheckRecursion` | 1.279 | 1.414 | 1.11 | codemod only |
| `Forcing.Fibers` | 0.237 | 0.265 | 1.12 | `⊨-map 𝒮 (stableTruth _)` (1) |
| `Forcing.FiniteDeletion` | 0.463 | 0.489 | 1.06 | codemod only |
| `Forcing.NameMapRecursion` | 0.454 | 0.435 | 0.96 | codemod only |
| `Forcing.OrdinalInjection` | 0.478 | 0.531 | 1.11 | codemod only |
| `Forcing.OrdinaryChoice` | 0.552 | 0.644 | 1.17 | codemod only |
| `Forcing.RecursionRange` | 0.184 | 0.208 | 1.13 | codemod only |
| `Geology.Operations` | 0.471 | 0.452 | 0.96 | codemod only |
| `Forcing.CheckProperties` | 0.208 | 0.232 | 1.12 | codemod only |
| `Forcing.EnumerationStep` | 0.313 | 0.345 | 1.10 | codemod only |
| `Forcing.InternalBooleanRecursion` | 0.467 | 0.512 | 1.10 | codemod only |
| `Forcing.OmegaCardinal` | 0.379 | 0.391 | 1.03 | codemod only |
| `Forcing.OrdinalSubsetCases` | 0.020 | 0.020 | 1.00 | codemod only |
| `Forcing.OrdinaryFinite` | 0.272 | 0.295 | 1.08 | codemod only |
| `Forcing.RelationFibers` | 0.185 | 0.205 | 1.11 | codemod only |
| `Forcing.Uniformization` | 0.248 | 0.269 | 1.08 | codemod only |
| `Forcing.WellOrderRecursion` | 0.073 | 0.073 | 1.00 | codemod only |
| `Geology.Lexicographic` | 0.699 | 0.653 | 0.93 | codemod only |
| `Forcing.CCCFibers` | 0.752 | 0.743 | 0.99 | `byCases≡ (stable≡ reflect realize)` (codemod defect) |
| `Forcing.ChainConditionTransfer` | 0.220 | 0.264 | 1.20 | codemod only |
| `Forcing.FiniteAvoidance` | 0.090 | 0.094 | 1.04 | codemod only |
| `Forcing.FiniteInduction` | 0.184 | 0.203 | 1.10 | `⊨-map 𝒮 (stableTruth _)` (4) |
| `Forcing.GreedyIndependent` | 0.496 | 0.532 | 1.07 | codemod only |
| `Forcing.SurjectionBounds` | 0.104 | 0.109 | 1.05 | codemod only |
| `Forcing.UnionBounds` | 0.595 | 0.654 | 1.10 | codemod only |
| `Forcing.WellOrderCollapse` | 0.529 | 0.569 | 1.08 | codemod only |
| `Geology.Codes` | 0.983 | 0.872 | 0.89 | codemod only |
| `Geology.SimultaneousCover` | 2.289 | 2.206 | 0.96 | codemod only |
| `Forcing.CoverBounds` | 0.212 | 0.230 | 1.08 | `⊨-map 𝒮 (stableTruth _)` (1) |
| `Forcing.FiniteInitialOrder` | 0.218 | 0.214 | 0.98 | codemod only |
| `Forcing.FinitePredicateAlignment` | 0.174 | 0.157 | 0.90 | codemod only |
| `Forcing.FiniteUnions` | 0.477 | 0.487 | 1.02 | codemod only |
| `Forcing.InitialOrderBounds` | 0.217 | 0.226 | 1.04 | codemod only |
| `Forcing.OrderTypeFunctions` | 0.212 | 0.236 | 1.11 | codemod only |
| `Forcing.OrdinaryInduction` | 0.031 | 0.031 | 1.00 | codemod only |
| `Geology.CodeUniqueness` | 0.664 | 0.607 | 0.91 | codemod only |
| `Forcing.CCCPossibleCover` | 0.175 | 0.177 | 1.01 | codemod only |
| `Forcing.CheckForcing` | 0.560 | 0.602 | 1.07 | codemod only |
| `Forcing.FiniteProducts` | 0.496 | 0.567 | 1.14 | codemod only |
| `Forcing.InternalNameValues` | 0.274 | 0.261 | 0.95 | codemod only |
| `Forcing.NameMapConstruction` | 0.663 | 0.591 | 0.89 | codemod only |
| `Forcing.NameMapProperties` | 0.118 | 0.100 | 0.85 | codemod only |
| `Forcing.OrdinalPredicateAlignment` | 0.169 | 0.149 | 0.88 | codemod only |
| `Forcing.OrdinaryHartogs` | 0.536 | 0.566 | 1.06 | codemod only |
| `Forcing.OrdinaryProfileAlignment` | 0.071 | 0.065 | 0.92 | codemod only |
| `Forcing.PartialFunctions` | 0.668 | 0.690 | 1.03 | codemod only |
| `Geology.SmallSets` | 3.516 | 3.476 | 0.99 | codemod only |
| `Forcing.CCCDenseBound` | 0.073 | 0.076 | 1.04 | codemod only |
| `Forcing.CheckMembership` | 0.249 | 0.261 | 1.05 | codemod only |
| `Forcing.FiniteFunctionOrder` | 0.271 | 0.295 | 1.09 | codemod only |
| `Forcing.OmegaProducts` | 0.112 | 0.117 | 1.04 | codemod only |
| `Forcing.OrdinalCriteria` | 0.105 | 0.103 | 0.98 | codemod only |
| `Forcing.OrdinalEnumeration` | 0.247 | 0.259 | 1.05 | codemod only |
| `Forcing.OrdinarySemanticInvariants` | 0.349 | 0.331 | 0.95 | codemod only |
| `Forcing.PartialMapAlignment` | 0.164 | 0.144 | 0.88 | codemod only |
| `Geology.BoundedSets` | 0.124 | 0.101 | 0.81 | codemod only |
| `Forcing.BoundedConstantMapping` | 0.025 | 0.026 | 1.04 | codemod only |
| `Forcing.CheckSuccessors` | 0.206 | 0.228 | 1.11 | codemod only |
| `Forcing.Cohen` | 0.150 | 0.156 | 1.04 | codemod only |
| `Forcing.CountableBounds` | 0.081 | 0.084 | 1.04 | codemod only |
| `Forcing.FiniteMapPresentation` | 0.382 | 0.361 | 0.95 | codemod only |
| `Forcing.NaturalCriteria` | 0.145 | 0.150 | 1.03 | codemod only |
| `Forcing.OrdinaryWellOrder` | 0.229 | 0.225 | 0.98 | codemod only |
| `Geology.Candidate` | 0.055 | 0.049 | 0.89 | codemod only |
| `Forcing.CohenCoordinates` | 0.558 | 0.643 | 1.15 | codemod only |
| `Forcing.CountableInsert` | 0.140 | 0.145 | 1.04 | codemod only |
| `Forcing.InternalBooleanUltrafilter` | 0.717 | 0.762 | 1.06 | codemod only |
| `Forcing.MaximalAntichains` | 0.279 | 0.306 | 1.10 | codemod only |
| `Forcing.OrdinaryCardinals` | 0.205 | 0.211 | 1.03 | codemod only |
| `Forcing.PartialFunctionCCC` | 1.205 | 1.211 | 1.00 | codemod only |
| `Geology.CandidateSyntax` | 3.071 | 2.815 | 0.92 | codemod only |
| `Forcing.CCCEquivalence` | 0.339 | 0.345 | 1.02 | codemod only |
| `Forcing.CohenCCC` | 0.055 | 0.052 | 0.95 | codemod only |
| `Forcing.Continuum` | 0.470 | 0.472 | 1.00 | codemod only |
| `Forcing.FirstHartogsProducts` | 0.115 | 0.117 | 1.02 | codemod only |
| `Forcing.InternalBooleanSupplier` | 0.082 | 0.083 | 1.01 | codemod only |
| `Geology.GroundCoding` | 1.572 | 1.422 | 0.90 | codemod only |
| `Geology.Hessenberg` | 1.251 | 1.059 | 0.85 | codemod only |
| `Forcing.BooleanOrderReflection` | 0.099 | 0.110 | 1.11 | codemod only |
| `Forcing.HartogsProductObstructions` | 0.041 | 0.043 | 1.05 | codemod only |
| `Forcing.OmegaContinuum` | 0.295 | 0.282 | 0.96 | codemod only |
| `Geology.ClosurePoint` | 2.047 | 1.901 | 0.93 | codemod only |
| `Geology.Regularity` | 0.707 | 0.683 | 0.97 | codemod only |
| `Forcing.ContinuumPredicateAlignment` | 0.060 | 0.053 | 0.88 | codemod only |
| `Forcing.GeneralizedContinuum` | 0.331 | 0.338 | 1.02 | codemod only |
| `K15.LContinuum` | 0.562 | 0.566 | 1.01 | `describesL` import (79) |

Every module passes its bound. Slice of the 124: 51.047 s against 50.311 s (1.015x); largest ratios
`Forcing.ChainConditionTransfer` 1.20, `Forcing.CanonicalPairOrder` 1.19, `Compatibility.ChainConditions`
1.18, `K10.LOrdinaryZFC` 1.18, all within the 0.3 s allowance. Measured in five runs while the other
lane and another session held Agda slots.

Open items (all deferred until the decision to merge into main; the full list, with the owner decisions and record tasks, is in `research/forcing/STATUS.md`, section "Deferred until the decision to merge into main"):
- Design decision 6 (`StrongTheory.FromModel` reads replacement from `isZFModel.hasReplacement` and
  drops `collection` for it) is not applied: `Forcing.OrdinaryTheory.FromOperations` still takes
  `collect`, so `FromModel` keeps its `collection` argument.
- The open item above on the `src` syntax lemmas is settled by `src` G1 (`af9f7490`): the uses in
  this list (five modules) pass `(stableTruth _)`.
- Stopping point: the list is done. Nothing pending in lane B2 except what the gate table marks.

## Route-2 lane A3 log

Phase 3 (2026-10-13): the extension carrier (R2) and the ι-name (R2b), extension design
`dev/forcing-route2-extension-2026-10.md`. Times: `gate.py -n 2` (own interface removed, imports warm,
minimum of two runs).

| Module | Base s | New s | Ratio | Lines (nonblank) | Change |
| --- | ---: | ---: | ---: | ---: | --- |
| `Extraction` | 0.027 | 0.107 | 3.96 | 63 | `DefinableDescription`, `describesFormula`, `describes-reading`; opaque `fromSheaf`; `uniquely` formula-level (within baseline + 0.3 s) |
| `QuotientCarrier` (new) | 0.141 | 0.291 | 2.06 | 121 | Probe A's content (84); budgeted against the retired `SheafQuotient` (within + 0.3 s) |
| `GenericQuotient` | 0.290 | 0.291 | 1.00 | 90 | facade over `QuotientCarrier` (84) |
| `GenericExtensionality` | 0.541 | 0.513 | 0.95 | 123 | `extensional` by `stable-identity` instead of `rec♯`/`sep`/`squash` |
| `Truth` | 1.775 | 1.826 | 1.03 | 231 | `classes` through `WithCarrier` (78) |
| `IotaName` (new) | - | 2.087 | - | 264 (322 lines) | ι-name (85); gate: under 6 s and 450 lines |
| `SheafQuotient`, `ClassicalSheaf` | 0.141, 0.018 | - | - | - | deleted with their interfaces |

Slice of the four modules with a baseline: 2.737 s against 2.633 s (1.04x). Every module checks
with `check.py` (one process, `--safe`, exit 0); none mentions a postulate, hole, pragma, `trustMe`,
`rec♯`, `Ω♯⁺`, `sheafTruth`, `NullResizing`, `SheafQuotient` or `ClassicalSheaf` (grep).

- Diagnosis (Q-1): the first `IotaName` measured 8.08 s, of which `entry-E` 6.1 s; split into typed
  steps, the cost sat in the conversion of `Construction.entry-reading`'s type, whose module-copy
  `comprehend` differs syntactically from the original and forced Agda to unfold
  `instantiate … (forceCode (θ ψ))`. Sealing `forceAt` at birth (S-1) took the module to 2.09 s.
- Open items:
  - Meets points (85): the extension at an ultrafilter point (`OrdinaryQuotient.AtUltrafilter`,
    `CohenOrdinaryNotCH.AtUltrafilter`, hence `K14.LCohenModel` and the milestones `ordinary-truth`,
    `l-final-model`) has no `DefinableDescription` from this construction. Options: a forcing-level
    proof of `1 ⊩ ∀w (w ∈ E ↔ θ(w))` (then `membership-E` follows from the truth lemma at any
    `Meets` point); or a generic in those routes. Coordinator or owner decision.
  - `IotaName` imports `Geology.ClosurePoint` for `VStage`, `vstageAt`, `vstage-reading`,
    `rank-stage`, `vstage-unique`; moving them into `Forcing.GroundHierarchy` (lane B's file) is an
    R6 item.
  - Phase 4: `ExtensionModel` and `UltrafilterConsequence` import the deleted `Forcing.SheafQuotient`
    (`isSheaf/♯`); `ExtensionModel.AtGeneric` takes `IotaName…AtGeneric.definable`.
- Stopping point: items 1 to 5 of the phase-3 brief are done.

- `Forcing.Extraction` (for lane B): `DefinableDescription = (φ : Formula S 1) → Unique (λ x → (x ∷ []) ⊨ φ)
  → ⟨ ¬¬♯ (Σ[ x ∶ S ] ⟨ (x ∷ []) ⊨ φ ⟩♯) ⟩♯ → Σ[ x ∶ S ] ⟨ (x ∷ []) ⊨ φ ⟩♯` with `_⊨_` of `At S id`;
  `fromSheaf : isSheaf (ℓ-suc ℓ) S → DefinableDescription`; `uniquely describes ext Q φ reading nn`
  with `reading : (x : S) → (x ∷ []) ⊨ φ ≡ Q x` (the old `uniquely describes ext Q nn` plus `φ` and
  `reading`); `extracts` unchanged (full form).
- announced: Forcing.Extraction

## Route-2 lane B3 log

Phase 3 (2026-10-13): the weak description hypothesis on the ported library (extension design,
owner decisions 2, 3, 4, 7, 8), started after `announced: Forcing.Extraction`. 115 modules changed.
All 232 ported modules check through one entry module importing them (one process, `--safe`,
timeout 900, exit 0); the changed modules also with `check.py`. No changed module mentions a
postulate, hole, pragma, `trustMe`, `NullResizing`, `Base.ResizedLEM`, `Base.InternalLEM`,
`sheafTruth`, `SheafQuotient` or `ClassicalSheaf` (grep); `extract`/`extracts` are gone from them.

Changes by kind (modules):

- Binder `(describes : isSheaf (ℓ-suc ℓ) S)` to `(describes : DefinableDescription)` with
  `open import Forcing.Extraction 𝒮 using ( DefinableDescription )`, `isSheaf` dropped from the
  imports where unused (codemod `route2-forcing/laneB3/codemod.py`): 107 modules, 168 binders.
  Argument sites unchanged.
- Binders on another structure, by hand: `Forcing.GroundNaturals` (`describes`, and `target-sheaf :
  TargetExtraction.DefinableDescription` on `𝒩`, two telescopes), `Forcing.GroundOrdinals`
  (`target-sheaf : Forcing.Extraction.DefinableDescription 𝒩`), `Forcing.OrdinarySemanticInvariants`
  (`describes` on `𝒜`, `target-sheaf` on `ℬ`): 3 modules, 7 binders.
- Formula-level primitive sites: `OrdinaryOperations.FromTheory` (six `uniquely` calls with
  `⊥̇`, the pair, union and power formulas, read by `refl`; separation through `mapFo ι φ` and
  `⊨-map`; replacement through `renameFo swap (mapFo ι φ)`, `Sat.⊨-rename` and `⊨-map`);
  `OrdinaryNaturals.hasNaturals` (`describes (naturalAt zero)`); `OrdinalMaximum.witness`
  (`unary (maximumAt …)`); `Choice.WithEquality` (`center` by `describes` on
  `(var zero ∈̇ con C) ∧̇ (var zero ∈̇ con a)`; `same` by `reflect` after `rec¬¬` into the atom
  `y ≈ˢ x`, no `sepSheaf`, no new parameter): 4 modules.
- Optional decision 7, done: `CheckForcing.checkWitness` (`unary (checkAt …)`) and
  `NameMapConstruction.result` (`unary (mappedAt …)`), one line each, read definitionally.
- Full form kept as `describesHost` (renamed): `K11.CountablePoset`, `K11.GenericBridge` (passes
  it to `CountablePoset` only), `K11.LCountableTransitive` (defines `describesHost`, exports
  `describes = fromSheaf describesHost` for its weak consumers): 3 modules.
- `K10.LDescribes.definableL ds = fromSheaf (describesL ds)`; `K15.LContinuum` passes
  `definableL ds` (2 sites): 2 modules.

Reach (`route2-forcing/laneB3/reach2.py`, precise: an extension site's own hypothesis, then each
reached module's own `describes`/`target-sheaf`): 39 site modules, 142 modules reached, 0 ported
modules reached that bind `isSheaf (ℓ-suc ℓ)`. The design's `extreach.py`, adapted
(`laneB3/reach.py`, follows every hypothesis line of a site module, including the ground's):
2 ported binders reached, `K11.CountablePoset` and `K11.GenericBridge`, both ground-side
(`describesHost`), through `K11.LGeneric`'s `Ground.describes` line.

Gate (`gate.py -n 2`):

| Module | Base s | New s | Ratio | Change |
| --- | ---: | ---: | ---: | --- |
| `Choice` | 0.057 | 0.057 | 1.00 | `center` by `describes`; `same` by `reflect` after `rec¬¬` |
| `K11.CountablePoset` | 0.333 | 0.237 | 0.71 | full form renamed `describesHost` |
| `OrdinalMaximum` | 0.179 | 0.182 | 1.02 | `witness` by `unary (maximumAt …)` |
| `K11.GenericBridge` | 0.300 | 0.241 | 0.80 | full form renamed `describesHost` |
| `OrdinaryOperations` | 0.281 | 0.312 | 1.11 | six `uniquely` sites formula-level |
| `BoundedInduction` | 0.079 | 0.081 | 1.03 | binder |
| `OrdinaryNaturals` | 0.333 | 0.353 | 1.06 | `hasNaturals` by `describes (naturalAt zero)` |
| `SetFunctions` | 0.360 | 0.357 | 0.99 | binder |
| `ProductBounds` | 0.419 | 0.418 | 1.00 | binder |
| `DefinableRecursion` | 0.654 | 0.658 | 1.01 | binder |
| `OrdinaryOrdinals` | 0.437 | 0.421 | 0.96 | binder |
| `BoundedRecursion` | 0.025 | 0.024 | 0.96 | binder |
| `OrdinalRanks` | 0.467 | 0.443 | 0.95 | binder |
| `TransitiveHull` | 0.350 | 0.352 | 1.01 | binder |
| `K11.LCountableTransitive` | 0.237 | 0.223 | 0.94 | `describesHost`; exports `describes = fromSheaf describesHost` |
| `Geology.PairProperties` | 0.181 | 0.168 | 0.93 | binder |
| `GroundOrdinals` | 0.186 | 0.186 | 1.00 | `target-sheaf` on `𝒩` |
| `InternalBooleanFilter` | 0.240 | 0.244 | 1.02 | binder |
| `MinimalSelection` | 0.568 | 0.573 | 1.01 | binder |
| `RegularOpen` | 0.754 | 0.760 | 1.01 | binder |
| `WellOrderInduction` | 0.094 | 0.094 | 1.00 | binder |
| `BoundedFunctionSyntax` | 0.206 | 0.188 | 0.91 | binder |
| `CanonicalPairOrder` | 1.053 | 1.124 | 1.07 | binder |
| `Cantor` | 0.179 | 0.178 | 0.99 | binder |
| `CardinalPredicateAlignment` | 0.277 | 0.267 | 0.96 | binder |
| `GroundNaturals` | 0.287 | 0.279 | 0.97 | binders on `𝒮` and `𝒩` (4) |
| `InternalBooleanChains` | 0.332 | 0.316 | 0.95 | binder |
| `InternalBooleanExtension` | 0.426 | 0.436 | 1.02 | binder |
| `OrderPullback` | 0.309 | 0.330 | 1.07 | binder |
| `SubsetOrder` | 0.073 | 0.065 | 0.89 | binder |
| `Geology.Uniqueness` | 0.124 | 0.109 | 0.88 | binder |
| `InternalBooleanDecision` | 0.457 | 0.447 | 0.98 | binder |
| `Mixing` | 0.472 | 0.480 | 1.02 | binder |
| `Fibers` | 0.237 | 0.234 | 0.99 | binder |
| `FiniteDeletion` | 0.463 | 0.453 | 0.98 | binder |
| `OrdinalInjection` | 0.478 | 0.483 | 1.01 | binder |
| `OrdinaryChoice` | 0.552 | 0.584 | 1.06 | binder |
| `RecursionRange` | 0.184 | 0.185 | 1.01 | binder |
| `Geology.Operations` | 0.471 | 0.399 | 0.85 | binder |
| `EnumerationStep` | 0.313 | 0.305 | 0.97 | binder |
| `InternalBooleanRecursion` | 0.467 | 0.481 | 1.03 | binder |
| `OmegaCardinal` | 0.379 | 0.356 | 0.94 | binder |
| `OrdinalSubsetCases` | 0.020 | 0.018 | 0.90 | binder |
| `OrdinaryFinite` | 0.272 | 0.262 | 0.96 | binder |
| `RelationFibers` | 0.185 | 0.187 | 1.01 | binder |
| `Uniformization` | 0.248 | 0.241 | 0.97 | binder |
| `WellOrderRecursion` | 0.073 | 0.064 | 0.88 | binder |
| `Geology.Lexicographic` | 0.699 | 0.598 | 0.86 | binder |
| `CCCFibers` | 0.752 | 0.680 | 0.90 | binder |
| `ChainConditionTransfer` | 0.220 | 0.246 | 1.12 | binder |
| `FiniteAvoidance` | 0.090 | 0.084 | 0.93 | binder |
| `FiniteInduction` | 0.184 | 0.180 | 0.98 | binder |
| `GreedyIndependent` | 0.496 | 0.489 | 0.99 | binder |
| `SurjectionBounds` | 0.104 | 0.101 | 0.97 | binder |
| `UnionBounds` | 0.595 | 0.593 | 1.00 | binder |
| `WellOrderCollapse` | 0.529 | 0.518 | 0.98 | binder |
| `Geology.Codes` | 0.983 | 0.805 | 0.82 | binder |
| `Geology.SimultaneousCover` | 2.289 | 2.013 | 0.88 | binder |
| `CoverBounds` | 0.212 | 0.211 | 1.00 | binder |
| `FiniteInitialOrder` | 0.218 | 0.203 | 0.93 | binder |
| `FinitePredicateAlignment` | 0.174 | 0.143 | 0.82 | binder |
| `FiniteUnions` | 0.477 | 0.470 | 0.99 | binder |
| `InitialOrderBounds` | 0.217 | 0.204 | 0.94 | binder |
| `OrderTypeFunctions` | 0.212 | 0.212 | 1.00 | binder |
| `OrdinaryInduction` | 0.031 | 0.031 | 1.00 | binder |
| `Geology.CodeUniqueness` | 0.664 | 0.554 | 0.83 | binder |
| `CCCPossibleCover` | 0.175 | 0.164 | 0.94 | binder |
| `CheckForcing` | 0.560 | 0.657 | 1.17 | decision 7: `unary (checkAt …)` |
| `FiniteProducts` | 0.496 | 0.519 | 1.05 | binder |
| `InternalNameValues` | 0.274 | 0.235 | 0.86 | binder |
| `NameMapConstruction` | 0.663 | 0.737 | 1.11 | decision 7: `unary (mappedAt …)` |
| `NameMapProperties` | 0.118 | 0.096 | 0.81 | binder |
| `OrdinalPredicateAlignment` | 0.169 | 0.141 | 0.83 | binder |
| `OrdinaryHartogs` | 0.536 | 0.533 | 0.99 | binder |
| `OrdinaryProfileAlignment` | 0.071 | 0.060 | 0.85 | binder |
| `PartialFunctions` | 0.668 | 0.635 | 0.95 | binder |
| `Geology.SmallSets` | 3.516 | 3.226 | 0.92 | binder |
| `CCCDenseBound` | 0.073 | 0.071 | 0.97 | binder |
| `CheckMembership` | 0.249 | 0.248 | 1.00 | binder |
| `FiniteFunctionOrder` | 0.271 | 0.271 | 1.00 | binder |
| `OmegaProducts` | 0.112 | 0.100 | 0.89 | binder |
| `OrdinalCriteria` | 0.105 | 0.094 | 0.90 | binder |
| `OrdinalEnumeration` | 0.247 | 0.252 | 1.02 | binder |
| `OrdinarySemanticInvariants` | 0.349 | 0.318 | 0.91 | binders on `𝒜` and `ℬ` |
| `PartialMapAlignment` | 0.164 | 0.139 | 0.85 | binder |
| `Geology.BoundedSets` | 0.124 | 0.098 | 0.79 | binder |
| `CheckSuccessors` | 0.206 | 0.204 | 0.99 | binder |
| `Cohen` | 0.150 | 0.143 | 0.95 | binder |
| `CountableBounds` | 0.081 | 0.076 | 0.94 | binder |
| `FiniteMapPresentation` | 0.382 | 0.349 | 0.91 | binder |
| `NaturalCriteria` | 0.145 | 0.138 | 0.95 | binder |
| `OrdinaryWellOrder` | 0.229 | 0.210 | 0.92 | binder |
| `CohenCoordinates` | 0.558 | 0.602 | 1.08 | binder |
| `CountableInsert` | 0.140 | 0.134 | 0.96 | binder |
| `InternalBooleanUltrafilter` | 0.717 | 0.706 | 0.98 | binder |
| `MaximalAntichains` | 0.279 | 0.276 | 0.99 | binder |
| `OrdinaryCardinals` | 0.205 | 0.198 | 0.97 | binder |
| `PartialFunctionCCC` | 1.205 | 1.141 | 0.95 | binder |
| `CCCEquivalence` | 0.339 | 0.330 | 0.97 | binder |
| `CohenCCC` | 0.055 | 0.054 | 0.98 | binder |
| `Continuum` | 0.470 | 0.466 | 0.99 | binder |
| `FirstHartogsProducts` | 0.115 | 0.113 | 0.98 | binder |
| `InternalBooleanSupplier` | 0.082 | 0.082 | 1.00 | binder |
| `Geology.GroundCoding` | 1.572 | 1.395 | 0.89 | binder |
| `Geology.Hessenberg` | 1.251 | 1.048 | 0.84 | binder |
| `BooleanOrderReflection` | 0.099 | 0.103 | 1.04 | binder |
| `HartogsProductObstructions` | 0.041 | 0.043 | 1.05 | binder |
| `OmegaContinuum` | 0.295 | 0.279 | 0.95 | binder |
| `Geology.ClosurePoint` | 2.047 | 1.845 | 0.90 | binder |
| `Geology.Regularity` | 0.707 | 0.643 | 0.91 | binder |
| `ContinuumPredicateAlignment` | 0.060 | 0.051 | 0.85 | binder |
| `GeneralizedContinuum` | 0.331 | 0.320 | 0.97 | binder |
| `K15.LContinuum` | 0.562 | 0.536 | 0.95 | `definableL ds` (2) |
| `K10.LDescribes` | - | 0.011 | - | `definableL` |
| `GroundHierarchy` | - | 0.839 | - | binder; baseline under `Geology.GroundHierarchy` 0.980 |

Every module passes its bound (113 with a baseline; `K10.LDescribes` 0.011 s and `Forcing.GroundHierarchy`
0.839 s have none under these names). Slice of the 113: 43.269 s against 45.480 s (0.95x); largest
ratios `CheckForcing` 1.17, `ChainConditionTransfer` 1.12, `OrdinaryOperations` 1.11,
`NameMapConstruction` 1.11, all within the 0.3 s allowance.

- Decision added: 83 (binder rule for phase 4).
- Phase-4 consumers that must follow 83: `K11.LGeneric` (`Ground.describesHost` to
  `K11.GenericBridge`; `Ground.describes` stays for the rest), `InternalGenericRealization`
  (`describesHost`), `K14.{LCohenCertificate, LCohenGround, LCohenModel}` (`definableL ds`, also for
  the remaining `isSheafL`), the `sheafT`/`target-sheaf` quantifiers of the Boolean rule modules and
  `UltrafilterConsequence`, and every `sheafQ` site (lane A's extension `DefinableDescription`).
- Stopping point: items 1 to 4 are done; nothing pending in lane B3.

## Route-2 lane B4 log

Phase 4 (2026-10-13): the 59 modules of `route2-forcing/laneB4.txt`, in dependency order. Times:
`gate.py -n 2` (own interface removed, imports warm, minimum of two runs). Each module checks with
`check.py` (one process, `--safe`, timeout 300, exit 0, no warning).

| Module | Base s | New s | Ratio | Edits beyond the codemod |
| --- | ---: | ---: | ---: | --- |
| `CheckFormulas` | 0.417 | 0.406 | 0.97 | binder (83) |
| `CollectionWitnesses` | 0.730 | 0.729 | 1.00 | none |
| `FormulaCongruence` | 0.608 | 0.601 | 0.99 | binder (83) |
| `FormulaRegularity` | 0.477 | 0.439 | 0.92 | binder (83) |
| `FoundationForcing` | 0.807 | 0.736 | 0.91 | none |
| `OneCondition` | 0.192 | 0.158 | 0.82 | `sheafLogic` to `stableLogic` (78) |
| `ExtensionalityForcing` | 0.455 | 0.448 | 0.98 | none |
| `FormulaTransport` | 0.114 | 0.111 | 0.97 | none |
| `MinSelection` | 0.264 | 0.267 | 1.01 | none |
| `SeparationForcing` | 0.655 | 0.651 | 0.99 | none |
| `CheckBounded` | 0.955 | 0.982 | 1.03 | binder (83) |
| `CollectionForcing` | 0.857 | 0.817 | 0.95 | none |
| `InfinityForcing` | 0.799 | 0.811 | 1.02 | binder (83) |
| `NameChoices` | 0.453 | 0.445 | 0.98 | none |
| `PowerNormalization` | 0.232 | 0.220 | 0.95 | none |
| `ReplacementBounds` | 0.928 | 0.978 | 1.05 | none |
| `SeparationSchema` | 0.372 | 0.370 | 0.99 | none |
| `CheckAbsoluteness` | 1.168 | 1.138 | 0.97 | binder (83); codemod defect `: →` |
| `ChoiceForcing` | 0.777 | 0.783 | 1.01 | none |
| `CollectionSchema` | 0.805 | 0.839 | 1.04 | codemod defect `: →` |
| `PowerForcing` | 0.704 | 0.697 | 0.99 | none |
| `ReplacementImages` | 0.598 | 0.596 | 1.00 | none |
| `CheckFormulaLifting` | 0.167 | 0.154 | 0.92 | binder (83) |
| `ChoiceSchema` | 0.900 | 0.868 | 0.96 | none |
| `ReplacementSchema` | 1.111 | 1.114 | 1.00 | codemod defect `: →` |

Slice of the first 25: 15.358 s against 15.545 s (0.99x).

- announced: Forcing.CheckFormulas
- announced: Forcing.CollectionWitnesses
- announced: Forcing.FormulaCongruence
- announced: Forcing.FormulaRegularity
- announced: Forcing.FoundationForcing
- announced: Forcing.OneCondition
- announced: Forcing.ExtensionalityForcing
- announced: Forcing.FormulaTransport
- announced: Forcing.MinSelection
- announced: Forcing.SeparationForcing
- announced: Forcing.CheckBounded
- announced: Forcing.CollectionForcing
- announced: Forcing.InfinityForcing
- announced: Forcing.NameChoices
- announced: Forcing.PowerNormalization
- announced: Forcing.ReplacementBounds
- announced: Forcing.SeparationSchema
- announced: Forcing.CheckAbsoluteness
- announced: Forcing.ChoiceForcing
- announced: Forcing.CollectionSchema
- announced: Forcing.PowerForcing
- announced: Forcing.ReplacementImages
- announced: Forcing.CheckFormulaLifting
- announced: Forcing.ChoiceSchema
- announced: Forcing.ReplacementSchema

Upper modules (lane-A dependency `ExtensionModel` announced 2026-10-13 23:32). All 32 check; gate run
with no other Agda process on the machine (a first run under contention read the same figures):

| Module | Base s | New s | Ratio | Edits beyond the codemod |
| --- | ---: | ---: | ---: | --- |
| `GroundEmbedding` | 2.233 | 1.962 | 0.88 | binder (83); `describesQ` (87) |
| `GenericFunction` | 1.428 | 1.670 | 1.17 | binder (83) |
| `NameValueGraphs` | 1.541 | 1.920 | 1.25 FAIL | binder (83); `describesQ` re-export |
| `PossibleValueTruth` | 0.363 | 0.385 | 1.06 | binder (83); `describesQ` re-export |
| `Geology.GroundTransfer` | 0.821 | 0.865 | 1.05 | binder (83); `Pullback` with `stableTruth`/`stableUniform` (72) |
| `Geology.SmallApproximation` | 4.640 | 4.319 | 0.93 | binder (83) |
| `CCCSetCover` | 0.881 | 1.030 | 1.17 | binder (83); `describesQ` |
| `CheckRelationName` | 0.237 | 0.246 | 1.04 | binder (83) |
| `CohenFamily` | 3.071 | 5.408 | 1.76 FAIL | binder (83); `describesQ` |
| `ExistentialExamples` | 0.291 | 0.286 | 0.98 | binder (83); `describesQ` re-export |
| `GenericName` | 0.365 | 0.381 | 1.04 | binder (83); `describesQ` re-export |
| `NoNewOrdinals` | 1.612 | 2.369 | 1.47 FAIL | binder (83); `describesQ` |
| `Geology.GroundReflect` | 0.790 | 0.791 | 1.00 | binder (83) |
| `CCCCardinals` | 0.553 | 0.714 | 1.29 | binder (83); `describesQ` |
| `CheckRelationForcing` | 0.341 | 0.362 | 1.06 | binder (83) |
| `Geology.GroundClosure` | 2.513 | 2.166 | 0.86 | binder (83) |
| `K11.LGroundTheory` | 0.682 | 0.936 | 1.37 | `reflect`/`realize` through `≈→`/`≈←` (82) |
| `CohenNotCH` | 2.237 | 3.688 | 1.65 FAIL | binder (83); `describesQ`; named `embedded-injection` (E-8, I-7: the untyped `∣ … ∣¬¬` under `subst` ran past 300 s) |
| `Geology.SmallForcing` | 1.209 | 2.508 | 2.07 STOP | binder (83); `describesQ` |
| `K11.LGroundOperations` | 0.016 | 0.017 | 1.06 | none |
| `CohenGenericConsequences` | 0.834 | 1.780 | 2.13 STOP | binder (83); `describesQ` |
| `CohenOrdinals` | 0.363 | 0.392 | 1.08 | binder (83); `describesQ` re-export |
| `Geology.GroundCandidate` | 3.725 | 3.747 | 1.01 | binder (83); `describesQ` |
| `Geology.GroundCodes` | 4.421 | 4.679 | 1.06 | binder (83); `describesQ` |
| `K11.LGeneric` | 0.279 | 1.860 | 6.67 STOP | `describesQ`; `Ground.describesHost` to `GenericBridge` (83) |
| `CohenGroundBoundary` | 0.341 | 0.384 | 1.13 | binder (83); `describesQ` re-export |
| `Geology.Definability` | 2.304 | 2.708 | 1.18 FAIL | binder (83); `describesQ` |
| `K11.LCohen` | 7.495 | 11.207 | 1.50 FAIL | none |
| `Geology.GroundDefinability` | 0.102 | 0.091 | 0.89 | binder (83); codemod defect `(Ω♯ (ℓ-suc ℓ)′)` to `(Ω♯ (ℓ-suc ℓ′))` |
| `K11.LCohenGroundBoundary` | 0.248 | 0.335 | 1.35 | none |
| `Geology.CohenGround` | 0.759 | 0.630 | 0.83 | binder (83) |
| `Geology.LCohenGround` | 0.213 | 0.198 | 0.93 | none |

Slice of the 32: 60.034 s against 46.908 s (1.28x, FAIL). 23 pass; FAIL `NameValueGraphs` (1.25),
`CohenFamily` (1.76), `NoNewOrdinals` (1.47), `CohenNotCH` (1.65), `Definability` (1.18), `K11.LCohen`
(1.50); STOP `SmallForcing` (2.07), `CohenGenericConsequences` (2.13), `K11.LGeneric` (6.67).

Diagnosis (Q-1 per definition and `--profile=internal`; the legacy tree's interfaces copied into the
lane's scratch `laneB4/old` for paired profiles of the committed sources):
- Class 1, module applications that receive `Extension.describesQ`: each such application or argument
  site compares the transparent `DefinableDescription` at two spellings of the structure and unfolds
  both (proposal 88). `K11.LGeneric`: 0.75 s for each of its two applications (`Naturals`, `Hartogs`),
  nothing in definitions. With 88 in a scratch copy: `LGeneric` 0.393 s, `SmallForcing` 1.184 s,
  `Definability` 2.016 s, all within their bounds.
- Class 2, the extension's terms are heavier: the same definitions take about twice as long as in the
  committed tree (`CohenFamily` `Typing.CheckRHS` 1.39 to 2.59 s: `row-member` 274 to 547 ms,
  `row-reading` 236 to 379 ms, `same` 187 to 377 ms, `edge` 151 to 334 ms; `CohenNotCH` 0.42 to 1.19 s,
  `embedded-first-hartogs` 208 to 356 ms, `embedded-second-hartogs` 166 to 403 ms), and serialization
  and dead-code passes grow (`NameValueGraphs` serialization 0.18 to 0.38 s; `CohenNotCH` 0.88 to
  1.03 s and 0.23 to 0.51 s) at equal interface sizes. The compared atoms are the set-quotient
  carrier's `membership` (`rec2` with its two congruence proofs) and the copied structures of two
  module chains (`OrdinarySemanticInvariants` with `refl` fields in `CohenNotCH`). Sealing
  `QuotientCarrier.Structure.membership` (with `value-membership` under `unfolding`; three sites in
  `GenericExtensionality` and two in `GroundEmbedding` then read through `value-membership`) on top of
  88, in the same scratch copy: `CohenFamily` 4.92 s, `CohenNotCH` 3.60, `NoNewOrdinals` 2.22,
  `CohenGenericConsequences` 1.64, `K11.LCohen` 10.12, `NameValueGraphs` 1.85, `SmallForcing` 0.82,
  `Definability` 1.83, `LGeneric` 0.36: not enough for class 2. No local spelling cure was found in
  the consumers (their definitions use the extension's readings as they did before); the cost sits in
  the carrier (`QuotientCarrier`, `GenericQuotient`, lane A3's modules). Open for the coordinator.

- announced: Forcing.GroundEmbedding
- announced: Forcing.GenericFunction
- announced: Forcing.PossibleValueTruth
- announced: Geology.GroundTransfer
- announced: Geology.SmallApproximation
- announced: Forcing.CCCSetCover
- announced: Forcing.CheckRelationName
- announced: Forcing.ExistentialExamples
- announced: Forcing.GenericName
- announced: Geology.GroundReflect
- announced: Forcing.CCCCardinals
- announced: Forcing.CheckRelationForcing
- announced: Geology.GroundClosure
- announced: K11.LGroundTheory
- announced: K11.LGroundOperations
- announced: Forcing.CohenOrdinals
- announced: Geology.GroundCandidate
- announced: Geology.GroundCodes
- announced: Forcing.CohenGroundBoundary
- announced: Geology.GroundDefinability
- announced: K11.LCohenGroundBoundary
- announced: Geology.CohenGround
- announced: Geology.LCohenGround
- checked, not announced (gate FAIL, diagnosed above; no further lane-B4 edit planned, so lane A can
  build on it if the coordinator accepts the class-2 regression): Forcing.NameValueGraphs

Last two modules (after `CohenBooleanRows`, `CohenBooleanNotCH`, `K14.LCohenModel` and
`K14.LCohenContinuum` were announced):

| Module | Base s | New s | Ratio | Edits beyond the codemod |
| --- | ---: | ---: | ---: | --- |
| `K11.CountableCohenPresentations` | 1.098 | 1.430 | 1.30 FAIL | full form `describesHost` passed to `GenericBridge`, private `describes = fromSheaf describesHost` for the rest (83); `BooleanModel` spelled at `Boolean.structure` with `(stableTruth _)` instead of the alias `boolean-model` (C-31: `models` 3.42 s to 0.03 s; the whole module 4.42 s to 1.43 s) |
| `K15.SemanticIndependence` | 0.323 | 0.325 | 1.01 | none |

`CountableCohenPresentations` is 0.03 s above its bound (1.398 s); its definitions are now faster
than in the committed tree (`models` 356 ms there), and the remainder is in module applications and
serialization (`Typing` without `CheckRHS` 0.63 s against 0.46 s, serialization 0.18 against 0.05 s):
class 2 above. Witnesses `poset-not-continuum`, `boolean-not-continuum` unchanged.

- announced: K15.SemanticIndependence
- checked, not announced (gate FAIL): K11.CountableCohenPresentations

Closing (lane B4):
- All 59 modules of `laneB4.txt` check with `check.py` (one process, `--safe`, timeout 300, exit 0, no
  warning); no postulate, hole, pragma, `trustMe`, `Dec`, `lem`, `NullResizing`, `Base.ResizedLEM`,
  `Base.InternalLEM`, `sheafTruth`, `SheafQuotient`, `ClassicalSheaf`, `sheafQ`, `Ω♯⁺`, `rec♯`, `recΩ` or
  `open Connectives` in them (grep). `route2-forcing/laneB3/reach2.py` on the tree: 39 site modules, 146
  reached, 0 reached modules binding `isSheaf (ℓ-suc ℓ)`.
- Gate: 49 of 59 pass. Lane B4 slice (59 with a baseline): 77.147 s against 63.874 s (1.21x). Below
  `ExtensionModel` (25): 0.99x. Above: the classes of the diagnosis; proposal 88 cures class 1.
- Design decision 6 (`StrongTheory.FromModel` reads replacement from `isZFModel.hasReplacement`): not
  applied, for R6. `OrdinaryTheory.FromOperations` (not a lane-B4 file) takes `collect` and derives
  both the collection sentence and replacement from it; `FromModel` must keep `collection` for the
  collection sentence, so reading replacement from the record needs a `replace` parameter in
  `FromOperations` first. `StrongTheory` unchanged.
- Acceptance witnesses: every witness of the 59 modules keeps its module and name; statements changed
  only by the branch-wide substitutions.
- Stopping point: the list is done. Open: proposal 88 (coordinator), class-2 regression of the
  set-quotient carrier (10 modules over their gate: `NameValueGraphs`, `CohenFamily`, `NoNewOrdinals`,
  `CohenNotCH`, `SmallForcing`, `CohenGenericConsequences`, `K11.LGeneric`, `Geology.Definability`,
  `K11.LCohen`, and `K11.CountableCohenPresentations` by 0.03 s), decision 6 for R6.

## Route-2 lane A4 log

Phase 4 (2026-10-13): decision 86 in `Forcing.IotaName`, the `VStage` move, and the 44 modules of
`route2-forcing/laneA4.txt`, in dependency order. Times: `gate.py` (own interface removed, imports
warm). Each module also checks with `check.py`-equivalent flags (one process, `--safe`, timeout 300).

| Module | Base s | New s | Ratio | Edits beyond the codemod |
| --- | ---: | ---: | ---: | --- |
| `GroundHierarchy` | 0.839 (B3) | 1.408 | - | receives `VStage`, `vstageAt`, `vstage-reading`, `stages-agree`, `vstage-total`, `vstage-unique`, `vstage-match`, `rank-stage` |
| `Geology.ClosurePoint` | 2.047 | 1.265 | 0.62 | the block above removed; re-exports `VStage`, `vstage-match`, `rank-stage` |
| `IotaName` | 2.087 (A3) | 2.781 | - | decision 86: forcing-level specification, `AtMeets`; 418 lines (345 nonblank) |
| `GroundHierarchy` (again) | 0.839 (B3) | 1.732 | - | `FromTheory equality-reflects equality-realizes models describes` (ZF level) with `FromZFC` wrapper; `rank-stage` by ∈-induction and collection, no `OrdinalRanks`/`OrdinalSubsetCases` (see note) |
| `IotaName` (again) | 2.087 (A3) | 3.162 | - | `WithOperations` (ops, `models : ModelsZF`, `describes`) with `FromZFC` wrapper; 432 lines (357 nonblank) |
| `RegularOpenCompletion` | 0.709 | 0.681 | 0.96 | binder (83) |
| `CohenCompletion` | 0.374 | 0.342 | 0.91 | binder (83) |
| `CompletionCertificate` | 2.705 | 2.494 | 0.92 | binder (83) |
| `RegularOpenCCC` | 0.232 | 0.215 | 0.93 | binder (83) |
| `RegularOpenDensity` | 1.075 | 1.042 | 0.97 | binder (83) |
| `RegularOpenExamples` | 0.222 | 0.182 | 0.82 | binder (83) |
| `Values.Ground` | 0.357 | 0.360 | 1.01 | none |
| `CohenCompletionCCC` | 0.077 | 0.069 | 0.90 | binder (83) |
| `PushPoint` | 1.074 | 0.882 | 0.82 | binder (83) |
| `Values.Boolean` | 0.881 | 0.812 | 0.92 | none |
| `BooleanMixing` | 0.480 | 0.485 | 1.01 | none |
| `ValueLaws` | 1.385 | 1.172 | 0.85 | none |
| `FormulaFullnessConstruction` | 1.584 | 1.511 | 0.95 | none |
| `ExtensionModel` | 1.237 | 1.387 | 1.12 | binder (83); `describesQ` from `IotaName.WithOperations…AtMeets.definable` (87); `ground-models` rebuilt by `OrdinaryTheory.FromOperations` (empty from `separate B ⊥̇`, foundation from `induction`); `SheafQuotient` import gone |
| `OrdinaryQuotient` | 0.991 | 0.961 | 0.97 | binder (83); re-exports `describesQ` (87) |
| `UltrafilterConsequence` | 0.561 | 0.596 | 1.06 | binder (83); `Consequence` quantifies `Forcing.Extraction.DefinableDescription 𝒯`; passes `Point.describesQ`; `SheafQuotient` import gone |
| `BooleanCheckFunctions` | 0.352 | 0.369 | 1.05 | binder (83) |
| `BooleanCheckNaturals` | 0.179 | 0.189 | 1.06 | binder (83) |
| `BooleanCheckOrdinals` | 0.166 | 0.174 | 1.05 | binder (83) |
| `BooleanContinuum` | 0.346 | 0.377 | 1.09 | binder (83); `⊨-rename 𝒯 (stableTruth _)` |
| `BooleanFiberRules` | 0.178 | 0.183 | 1.03 | binder (83) |
| `BooleanFunctionRules` | 0.287 | 0.310 | 1.08 | binder (83) |
| `BooleanCheckCardinality` | 0.239 | 0.243 | 1.02 | binder (83) |
| `BooleanCheckPairs` | 0.396 | 0.427 | 1.08 | binder (83) |
| `BooleanEntryValues` | 0.273 | 0.294 | 1.08 | binder (83) |
| `BooleanInjectionBound` | 1.032 | 1.078 | 1.04 | binder (83) |
| `BooleanCardinalBound` | 0.275 | 0.291 | 1.06 | binder (83) |
| `BooleanHartogsBounds` | 0.106 | 0.123 | 1.16 | binder (83) (within baseline + 0.3 s) |
| `BooleanHartogsPreservation` | 0.491 | 0.501 | 1.02 | binder (83) |
| `RegularOpenRelation` | 0.591 | 0.609 | 1.03 | binder (83) |
| `CohenBooleanRows` | 1.028 | 0.987 | 0.96 | binder (83) |
| `CohenBooleanGraph` | 1.399 | 1.365 | 0.98 | binder (83) |
| `CohenBooleanFibers` | 1.452 | 1.252 | 0.86 | binder (83) |
| `CohenBooleanSeparation` | 1.444 | 1.333 | 0.92 | binder (83) |
| `CohenBooleanNotCH` | 1.064 | 0.910 | 0.86 | binder (83) |
| `CohenBooleanValues` | 0.227 | 0.215 | 0.95 | binder (83) |
| `CohenOrdinaryNotCH` | 0.123 | 0.847 | 6.89 | **over budget (STOP rule), diagnosed, kept**: binder (83); `describesQ : DefinableDescription structure` retyped at the module's own `structure` alias (545 ms, see note) |
| `K14.LCohenGround` | 0.113 | 0.105 | 0.93 | `definableL ds` for `describesL ds`/`isSheafL` (83); `stableTruth` import moved before use |
| `K14.LCohenCertificate` | 1.039 | 1.127 | 1.08 | `definableL ds` (83) |
| `K14.LCohenModel` | 0.271 | 0.215 | 0.79 | `definableL ds` (83); re-exports `describesQ` (87) |
| `K14.LCohenContinuum` | 0.067 | 0.056 | 0.84 | `describesQ` (87) |
| `K14.LCohenCompatibility` | 0.056 | 0.054 | 0.96 | `describesQ` (87) |
| `InternalGenericRealization` | 1.715 | 2.425 | 1.41 | **FAIL, recorded** (coordinator: class-1 mechanism of 88): full form `describesHost` (83), `fromSheaf describesHost` to the weak modules; `fiber` by `Forcing.Extraction.extracts describesHost (λ a → embed a Model.≈ˢ y)` (the extension's identity is its stable atom, no `sepSheaf`); `Extension.describesQ` (87). Profile: `AtGraphs.all` 396 ms (entry induction from `OrdinaryInduction.FromTheory Extension.structure … Extension.describesQ`), `bound-reading` 228 ms |
| `NonseparativeExamples` | 0.424 | 0.531 | 1.25 | full form `describesHost` (passes it to `InternalGenericRealization`), `(fromSheaf describesHost)` at the other applications (within baseline + 0.3 s) |

- Move (item 2): `VStage`, `vstageAt`, `vstage-reading`, `rank-stage`, `vstage-unique` and their
  helpers `stages-agree`, `vstage-total`, `vstage-match` (with `agreeSchema`, `rankStageSchema`) are
  now in `Forcing.GroundHierarchy` (`VStage` written with `Graph … ∧̃ Coverage …` in place of
  `Geology.ClosurePoint.Stages`, definitionally the same; `OnOrdinal.Stages` would clash with a
  top-level `Stages`). The pair sums 2.673 s against 2.684 s before. `Geology.ClosurePoint` keeps
  `Stages` and re-exports `VStage` (top level) and `vstage-match`, `rank-stage` (`FromZFC`) for
  `Geology.Definability`, whose body names `Geology.ClosurePoint.VStage` and `Points.rank-stage`
  (lane B's body; the re-exports can go in R6). No `Forcing.*` module imports `Geology.*` (grep).
- Decision 86 (item 1), done. `Forcing.IotaName.FromZFC model describes`:
  - `AtOrder B R z order .Iota ψ ν` builds `E` (unchanged construction) and proves
    `membership-forced : (x : S) → Name B x → (p : S) → Positive B z p → MemForce B R z p x (fst E) ≡
    Forces (θ ψ) (x ∷ []) p`, i.e. every condition forces `∀w (w ∈ E ↔ θ w)`. (→): an entry `⟨a , b⟩`
    of `E` below which `r ⊩ x = a` gives `r ⊩ θ(a)` by lowering, then `r ⊩ θ(x)` by
    `FormulaCongruence.forces-congr-below`; density closes by `FormulaRegularity.regular`. (←): below
    `p ⊩ θ(x)`, the forced `∃ y` gives `r ⊩ ψ(y) ∧ unique ∧ x ∈ y`; `r ∈ Dom`, so the stage holds `y′`
    with `r ⊩ ψ(y′)`, uniqueness gives `r ⊩ y′ = y`, so `r ⊩ x ∈ y′`; its entries `⟨a , b⟩` with
    `s ⊩ x = a` lie in the transitive stage, hence `a ∈ W`, `s ⊩ θ(a)`, `⟨a , s⟩ ∈ E`, and `s ⊩ x ∈ E`
    (`membership-entry`, `membership-left`); `membership-dense` closes.
  - `AtMeets B R z order U filter m` (any `Meets` point): `membership-E` from `membership-forced` and
    `Truth.AtMeets.WithConstants.canonical-truth` (for `var₀ ∈̇ var₁` and `θ ψ`); carrier extensionality
    from the forced extensionality sentence (`ExtensionalityForcing`, `Validity.valid-true`), no
    `GenericExtensionality`; then `ι-name`, `ι-resp`, `ι-spec`, `definable` as before.
  - `AtGeneric … = AtMeets … (FromGeneric.meets …)`. `θ` is top level now (syntax only). No generic
    hypothesis enters the ultrafilter routes. New lane-B imports: `FormulaRegularity`,
    `FormulaCongruence`, `ExtensionalityForcing` (announced by B4).
- Parameters of the ι-name (found at `ExtensionModel`). `ExtensionModel.WithOperations` has the ground's
  operations, `induction`, `collect`, `infinity` and `describes`, but no `OrdinaryZFC` (its caller
  `GroundEmbedding.FromTheory` has only `ModelsZF`, no choice), and its `structure` is built from the
  operations it receives, so `describesQ` must come from an ι-name over the same operations.
  `Forcing.IotaName.WithOperations` therefore takes the operations (for the quotient, the truth lemma and
  `NameConstruction`) plus `models : ModelsZF` and `describes` (for the ground construction of the
  stage); `FromZFC` instantiates it. The ground construction needs `rank-stage` at ZF level, so
  `Forcing.GroundHierarchy` became `FromTheory … models describes` with a `FromZFC` wrapper (its
  consumers unchanged), and `rank-stage` is now proved by membership induction on "x lies in some
  stage", collection over the members, the union `σ` of the collected ordinals and the stage `V_{σ+1}`
  (`OnOrdinal.AtStages.in-stage`, `vstage-match`), instead of through `OrdinalRanks.AtHull` and
  `OrdinalSubsetCases`, which exist only as `FromZFC` and are not lane A's files. `ExtensionModel`
  rebuilds the ground's `ModelsZF` from its operations (`OrdinaryTheory.FromOperations`).
- announced: Forcing.RegularOpenCompletion
- announced: Forcing.CohenCompletion
- announced: Forcing.CompletionCertificate
- announced: Forcing.RegularOpenCCC
- announced: Forcing.RegularOpenDensity
- announced: Forcing.RegularOpenExamples
- announced: Forcing.Values.Ground
- announced: Forcing.CohenCompletionCCC
- announced: Forcing.PushPoint
- announced: Forcing.Values.Boolean
- announced: Forcing.BooleanMixing
- announced: Forcing.ValueLaws
- announced: Forcing.FormulaFullnessConstruction
- announced: Forcing.IotaName (decision 86; not on either list)
- announced: Forcing.ExtensionModel (exports `describesQ`, decision 87)
- announced: Forcing.OrdinaryQuotient
- Probe for consumers of `describesQ` (lane A4 scratch `laneA4/probe/ProbeA4/{M,G}.agda`, 2026-10-14):
  from `ExtensionModel.WithOperations.AtMeets` and `.AtGeneric`, passing `Extension.describesQ` to
  `OrdinaryNaturals.FromTheory Extension.structure … Extension.modelsZF Extension.describesQ`, both as a
  module application (`N.ω`) and as a fully applied function in a body, costs under the profile
  threshold (module totals 2.16 s and 2.14 s, all in imports). The slow case met in this lane was a
  body application through the longer `OrdinaryQuotient.…AtUltrafilter` chain before `Described`
  existed (426 ms per use).
- announced: Forcing.UltrafilterConsequence
- announced: Forcing.BooleanCheckFunctions
- announced: Forcing.BooleanCheckNaturals
- announced: Forcing.BooleanCheckOrdinals
- announced: Forcing.BooleanContinuum
- announced: Forcing.BooleanFiberRules
- announced: Forcing.BooleanFunctionRules
- announced: Forcing.BooleanCheckCardinality
- announced: Forcing.BooleanCheckPairs
- announced: Forcing.BooleanEntryValues
- announced: Forcing.BooleanInjectionBound
- announced: Forcing.BooleanCardinalBound
- announced: Forcing.BooleanHartogsBounds
- announced: Forcing.BooleanHartogsPreservation
- `CohenOrdinaryNotCH` overrun, diagnosis (Q-1, C-1/C-31). The module defines a real alias
  `structure = Quotient.structure` (pre-existing; removing it and re-exporting `Quotient.structure` made
  the module run past the 300 s timeout, so the alias is load-bearing). `describesQ` re-exported from
  `Quotient` is typed at the other spelling, and every K14 consumer that applies an ordinary-library
  lemma to `structure ordinaryZFC describesQ` then unfolds `DefinableDescription` at each leaf:
  `K14.LCohenContinuum` 2.86 s and `K14.LCohenCompatibility` 4.35 s against baselines 0.067 and 0.056.
  Retyping `describesQ : DefinableDescription structure` once in `CohenOrdinaryNotCH` (545 ms) brings
  them to 0.056 and 0.054. Measured alternatives: `describesQ` typed `DefinableDescription structure`
  without `Described` in `ExtensionModel` (retype 250 ms, module 0.517 s, but `UltrafilterConsequence`
  0.959 s FAIL); retype in `K14.LCohenModel` instead (0.890 s STOP); transport along
  `refl : Quotient.structure ≡ structure` (no gain, the two spellings of the structure compare in
  about 250 ms by record eta). Chain `ExtensionModel … K14.LCohenCompatibility`: 4.08 s against
  3.31 s. A rigid head would remove the cost class: `Forcing.Extraction.DefinableDescription` as a
  one-field record (a phase-3 module, not lane A's; coordinator decision).
- Note for lane B: between about 00:45 and 01:10 (2026-10-14) `ExtensionModel.describesQ` was briefly typed without `Described` for the measurements above; it is back to `describesQ : Described` (decision 87). Times of `ExtensionModel` consumers taken in that window may differ.
- announced: Forcing.RegularOpenRelation
- announced: Forcing.CohenBooleanRows
- announced: Forcing.CohenBooleanGraph
- announced: Forcing.CohenBooleanFibers
- announced: Forcing.CohenBooleanSeparation
- announced: Forcing.CohenBooleanNotCH
- announced: Forcing.CohenBooleanValues
- announced: Forcing.CohenOrdinaryNotCH (over budget, see note)
- announced: K14.LCohenGround
- announced: K14.LCohenCertificate
- announced: K14.LCohenModel
- announced: K14.LCohenContinuum
- announced: K14.LCohenCompatibility
- announced: Forcing.InternalGenericRealization (over the time gate, see table)
- announced: Forcing.NonseparativeExamples
- Phase 4 lane A done: items 1 to 3, all 44 modules of `laneA4.txt` check (one process each,
  `--safe`, no warning in the gate logs). Slice of the 44 plus `Geology.ClosurePoint` (latest gate run
  each): 30.988 s against 31.324 s (0.99x); with `Forcing.GroundHierarchy` against the baseline of
  `Geology.GroundHierarchy`: 32.720 s against 32.304 s (1.01x); `IotaName` (new) 3.162 s. Over the
  per-module bound: `CohenOrdinaryNotCH` (0.847, STOP rule, diagnosed above) and
  `InternalGenericRealization` (2.425, 1.41x). `reach2.py` on the tree: 146 modules reached, 0 binding
  `isSheaf (ℓ-suc ℓ)`. Forbidden constructs (postulate, holes, pragmas, `trustMe`, `NullResizing`,
  `sheafTruth`, `SheafQuotient`, `isSheaf/♯`, `sheafQ`, `describesL`, `isSheafL`): none in the lane's
  files (grep). Decision-6 gate: `SetQuotients`, `recVec`, `eq/`, `ι-name` only in `QuotientCarrier`,
  `GenericQuotient`, `IotaName`.

## Route-2 decision 88 log

2026-10-14. `gate.py` (own interface removed, imports warm); before: committed tree, minimum of two;
after: record form, minimum of two (the `CohenOrdinaryNotCH` chain also minimum of five). Whole tree
(343 modules, entry `route2-forcing/verify88/Phase88All.agda`, one process, `--safe`, timeout 3000):
exit 0, 192.8 s, 274 modules rechecked, peak RSS 3.85 GB, no warning.

| Module | Base s | Before s | After s | Ratio | Verdict |
| --- | ---: | ---: | ---: | ---: | --- |
| `K11.LGeneric` | 0.279 | 1.989 | 0.402 | 1.44 | PASS (was STOP) |
| `Geology.SmallForcing` | 1.209 | 2.543 | 1.178 | 0.97 | PASS (was STOP) |
| `Geology.Definability` | 2.304 | 2.727 | 2.107 | 0.91 | PASS (was FAIL) |
| `InternalGenericRealization` | 1.715 | 2.406 | 2.296 | 1.34 | FAIL |
| `CohenGenericConsequences` | 0.834 | 1.898 | 1.753 | 2.10 | STOP |
| `CohenOrdinaryNotCH` | 0.123 | 0.852 | 0.274 | 2.23 | PASS (was STOP) |
| `K14.LCohenModel` | 0.271 | - | 0.232 | 0.86 | PASS |
| `K14.LCohenContinuum` | 0.067 | 0.057 | 0.063 | 0.94 | PASS |
| `K14.LCohenCompatibility` | 0.056 | 0.052 | 0.050 | 0.89 | PASS |
| `K11.CountableCohenPresentations` | 1.098 | 1.450 | 1.459 | 1.33 | FAIL |
| `Extraction` | 0.027 | 0.106 | 0.108 | 4.00 | PASS |
| `QuotientCarrier` | - | 0.294 | 0.318 | - | no baseline |
| `OrdinaryNaturals` | 0.333 | 0.360 | 0.379 | 1.14 | PASS |
| `NameMapConstruction` | 0.663 | 0.742 | 0.749 | 1.13 | PASS |
| `CheckForcing` | 0.560 | 0.666 | 0.664 | 1.19 | PASS |
| `Choice` | 0.057 | 0.060 | 0.058 | 1.02 | PASS |
| `OrdinalMaximum` | 0.179 | 0.186 | 0.180 | 1.01 | PASS |
| `IotaName` | - | 3.238 | 3.366 | - | no baseline |

- `CohenOrdinaryNotCH` without the retyping of `describesQ` (`open Quotient public using ( … describesQ )`):
  0.269 s, `K14.LCohenContinuum` 0.079 s, `K14.LCohenCompatibility` 0.063 s (sum 0.411 s against 0.387 s
  with the retyping; minimum of five each). The retyping no longer costs (the module is 0.274 s
  against 0.852 s before), so it stays.
- Left over the gate: `InternalGenericRealization`, `CohenGenericConsequences`,
  `K11.CountableCohenPresentations`; moved by at most 0.15 s, so their remaining cost is class 2 (lane
  B4 diagnosis, set-quotient carrier), not class 1.

## Route-2 R6 cleanup log

2026-10-14. M-14 names that suggested assumptions the tree no longer makes (design R6 row).

- `Forcing.Stable`: `lowerSheaf` deleted (no consumer), with the imports only it used
  (`isSheaf`, `isIrrefutable`, `isSheafFrom`, `glueSheaf`, `glueSheaf-β`, `sepSheaf`, `liftHProp`).
- Flattened parameter-free wrappers (wrapper line removed, body dedented, names unchanged):
  `RegularOpenCompletion.…AtOrder.WithClassical` (`regularize-dense`, `dense-reading`,
  `principal-dense`, `compatibility-reading`), `InternalBooleanExtension.…AtAlgebra.WithLEM`
  (`maximal-decides`), `InternalBooleanDecision.…AtAlgebra.WithLEM` (`maximal-ultrafilter`,
  `next-exists`). No name clash.
- Consumers: `module WithClassical`/`module WithLEM` in `using` lists replaced by the names used,
  and the aliases `Classical` (`RegularOpenDensity`, `CompletionCertificate`, `PushPoint`), `Density`
  (`RegularOpenCCC`) and `NextValues` (`InternalBooleanRecursion`) removed in favour of the
  restricted application they aliased; `InternalBooleanDecision` reads `Extension.maximal-decides`;
  `CohenCompletion` drops its unused `module WithClassical`. No acceptance witness is affected.
- Gate (own interface removed, imports warm, minimum of two), seconds: `RegularOpenCompletion` 0.694
  (base 0.709), `InternalBooleanExtension` 0.430 (0.426), `InternalBooleanDecision` 0.444 (0.457),
  `InternalBooleanRecursion` 0.435 (0.467), `RegularOpenDensity` 1.058 (1.075),
  `CompletionCertificate` 2.563 (2.705), `RegularOpenCCC` 0.213 (0.232), `CohenCompletion` 0.352
  (0.374), `PushPoint` 0.883 (1.074), `Stable` 0.023 (no baseline); slice 7.072 against 7.519 (0.94x).
- Whole tree with decision 89 applied (343 modules, entry `route2-forcing/verifyR6/PhaseR6All.agda`,
  one process, `--safe`, timeout 3000): exit 0, 152.8 s, 254 modules rechecked, peak RSS 2.78 GB,
  no warning. `acceptance.py verify`: 343 sources, 37 requirements, 0 problems (its gate record is
  stale for the new source set until `regress`).

## Route-2 closing summary

What the tree is now (343 modules; design `dev/forcing-route2-migration-2026-10.md`, revised by
`dev/forcing-route2-extension-2026-10.md`):

- Foundation. `src` is the branch's route-2 `src` (merged from `research/resizing`, with the
  generic `FOL.Manipulation` semantics of G1); `check.py` reads its interfaces from
  `_build/route2-typecheck/src` (the Build section at the top describes the first campaign).
  Truth values are stable (`Ω♯ (ℓ-suc ℓ)`, `stableTruth`), classical steps are free, and
  `NullResizing`, `Base.ResizedLEM`, `Base.InternalLEM`, `sheafTruth`, `SheafQuotient` and `/♯`
  occur nowhere (`dev/forcing-acceptance/acceptance.py` forbids them).
- Assumptions. Abstract theorems take an ordinary ZF(C) ground (`OrdinaryZFC`, or `ModelsZF` with
  operations) and one description hypothesis: `describes : DefinableDescription` on the extension
  path, `describesHost : isSheaf (ℓ-suc ℓ) S` only where a host predicate is extracted or a
  decision lands in the ground (`InternalGenericRealization`, `NonseparativeExamples`,
  `K11.{CountablePoset, GenericBridge, LCountableTransitive, CountableCohenPresentations}`). The L
  instances take `(ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)` and pass `definableL ds` or
  `describesL ds` (`K10.LDescribes`).
- Carrier. The extension is the set quotient `ValidName / ≈ᴳ` (`Forcing.QuotientCarrier`) behind
  the unchanged `Forcing.GenericQuotient` facade. The HIT quotient of `Forcing.SheafQuotient` and
  `Forcing.ClassicalSheaf` are deleted; the Scott carrier was refuted over a ground with a supplied
  generic (lane A2) and not written.
- ι-name. `Forcing.IotaName` builds, for a formula with name parameters, the canonical name `E`
  of its unique solution and proves that every condition forces `∀w (w ∈ E ↔ θ w)`. Hence the
  extension's `DefinableDescription` (`ExtensionModel.describesQ`) is a theorem at every `Meets`
  point, generic or ultrafilter, with no hypothesis on the extension.
- Modules. New: `Forcing.{Stable, QuotientCarrier, IotaName}`, `K10.LDescribes`. Deleted:
  `Forcing.{SheafQuotient, ClassicalSheaf}`. Moved: `Geology.GroundHierarchy` to
  `Forcing.GroundHierarchy`. Rewritten: `Forcing.{Extraction, Surjective}`. Cleaned in R6:
  `Forcing.Stable.lowerSheaf` removed; the parameter-free wrappers `WithClassical`
  (`RegularOpenCompletion`) and `WithLEM` (`InternalBooleanExtension`, `InternalBooleanDecision`)
  flattened into their parents (R6 cleanup log).

Decisions 65 to 89, grouped:

- Reading and vocabulary: 65 stable reading throughout; 66 one connective import,
  `Forcing.Stable`; 67 strong truncations become `¬¬♯` and its eliminators; 68 `byCases` and
  `stable` replace the `nr` steps; 71 hand-built truth values null one level up; 72 names from the
  new `src`; 77 `¬¬` eliminators stated with an unfolded Π result type.
- Assumptions: 69 `describes` replaces `sheafS` and `nr`, L instances take `ds Ω♯r`; 70
  `Forcing.Extraction`; 79 `describesL` in `K10.LDescribes`; 80 host-path decisions by `stable`
  and `stable≡`; 81 `K11.LWitness.select` by the `src` least-witness recipe; 82 L instances at the
  strong-form boundary; 83 weak `DefinableDescription` against full `describesHost`; 88
  `DefinableDescription` as a one-field record (rigid head).
- Layers and carrier: 73 `¬¬`-onto surjections; 74 D3 layers on `stableLogic`; 75 Scott carrier
  (superseded by 84); 76 the manual sites of the codemod; 78 D3 core interfaces; 84 set-quotient
  carrier; 85 the ι-name; 86 forcing-level specification of `E` and `AtMeets`; 87 `ExtensionModel` exports `describesQ`;
  89 the `GenericQuotient` facade exports real definitions, not module-application copies.

Settled open items: the `src` syntax lemmas (G1); the ultrafilter (`Meets`) routes' description
principle (86); the codemod defects `: →`; the class-1 gate misses (88); the class-2 gate misses
(89); the M-14 names `lowerSheaf`, `WithClassical`, `WithLEM` (R6 cleanup log).

Open items:

- Design decision 6 (`StrongTheory.FromModel` reads replacement from `isZFModel.hasReplacement`)
  is not applied: `OrdinaryTheory.FromOperations` takes `collect` and needs a `replace` parameter
  first (lanes B2, B4).
- Design decision 7 (`ExtensionModel` emits `FOL.ZFModel.isZFModel`) stays deferred until a
  consumer exists.
- `Geology.ClosurePoint` re-exports `VStage`, `vstage-match` and `rank-stage` for
  `Geology.Definability`; re-point that consumer to `Forcing.GroundHierarchy` and drop the
  re-exports (lane A4).
- Placeholder names for the owner's naming review: `DefinableDescription`, `Describing`,
  `describing`, `describe`, `describesHost`, `definableL`, `describesQ`, `Described` (extension
  design decision 4, decision 88); the `¬¬` eliminators `rec¬¬`, `map¬¬`, `bind¬¬`, `∣_∣¬¬`,
  `absurd¬¬` as `src` candidates (design decision 12).

Figures (R6 measurement):

| Quantity | Route 2 | Before (341 modules, old `src`) |
| --- | ---: | ---: |
| Whole-tree cold check (one process, tree against warm `src` interfaces; median of three) | 190.2 s (190.1, 190.2, 190.6) | 193.6 s |
| Peak RSS (median of three; largest) | 2.92 GB; 3.66 GB | 2.99 GB |
| Nonblank lines of the `.agda` files | 40,646 (343 files) | 40,239 (341 files) |
| `acceptance.py regress` (343 sources, interfaces retained) | exit 0, 438.6 s | exit 0, 439.0 s |
