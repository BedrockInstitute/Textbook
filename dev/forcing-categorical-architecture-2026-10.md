# Forcing in categorical layers: architecture decisions for layers 3 to 6

Date: 2026-10-11. Status: architecture decided by a Fable 5.1 subagent (read-only study, no
Agda run). Owner decisions (2026-10-11): 1, 2, 3 and 5 accepted as recommended; on 4 the owner
allows rewriting the ¬CH routes, including in the doctrine's internal logic, provided the theorem
statements and the strength of their assumptions do not change and the road does not narrow. Companion to
[forcing-sheafification-assessment-2026-10.md](forcing-sheafification-assessment-2026-10.md)
(section 9 lists the layers). Paths: `N` = `research/forcing/active/next`, `B` =
`research/forcing/active/current`. Figures come from the legacy profile (`cost/modules.tsv`,
session scratch), the `PORTING.md` logs and Track B's gate, or are marked as estimates.

## Summary

1. Layer 3 ("names as the initial ZF-algebra") means: names are the ground's coded names
   (`ValidName`, `N/Forcing/Logic.agda:36-37`); their algebra is the existing name constructions
   plus ∈-induction on names; the one generic theorem is a **generic transfer theorem (GT)**: a
   sentence valid in the forcing doctrine (`H₁.⊤ ≤ H₁.⟦φ⟧`) is true in the quotient along every
   point. The per-axiom validity proofs (the `*Forcing` modules, 22 modules, 3,192 lines, 18.9 s)
   stay as the mathematics and are ported; the per-axiom *transfer* (`Extension*`, `Boolean*`,
   `BooleanModelTransfer`, `UltrafilterTruth`: 32 modules, 2,881 lines, 35.2 s) is replaced by GT
   plus one `ExtensionModel` module and the value map. No single theorem proves ZF for names in
   one stroke: neither algebraic set theory nor `src/V/Model.lagda.md` has one (`V.Model` proves
   the axioms one by one, lines 232-949).
2. Layer 4: a **point** is `(Filter, Meets)` of `Forcing.Doctrine.Frame`/`Generic`, with
   `Meets.G-meets` weakened to formula-indexed families. The generic filter and the ultrafilter
   are two instances; the ultrafilter is a point of the site B⁺ = RO(P)⁺, not of P. The probe's
   value map makes Boolean values, the generic correspondence and "value = ⊤" one theorem.
3. Layers 5 and 6: ¬CH does not get shorter by itself. Both routes stay (semantic at points;
   Boolean-valued for arbitrary internal grounds), rebased on the value map and GT; cardinal
   preservation stays in both forms because a non-generic ultrafilter does not restrict to a
   P-generic. Geology and L stay set-theoretic and are ported with hygiene on three copy walls.
4. Of the 168 modules above the D3 core: 9 done, 105 port (31 now, 40 after the layer-3 probe,
   7 after layer 4, 27 rebased), 32 replaced, 22 dropped after an acceptance remap. Legacy
   18,337 lines / 246.1 s; projection 14.7 to 15.4 k lines / 115 to 175 s (estimate).

## A. Layer 3: names and the generic transfer theorem

**Meaning.** The forcing tripos's sheaf topos is never formed; the ground is an internal ordinary
ZFC structure. The content of "initial ZF-algebra" is: carrier `ValidName`, the hereditarily
P-labelled ground sets with the site `Logic.AtOrder.site`; algebra structure the name
constructions (`NamePairs`, `NameUnions`, `NameSeparations`, `NamePowers`, `NameCollections`,
`NameFamilies`, check names) and the atoms `memF`, `eqF` as regular sieves; initiality is
membership induction on names (`Forcing.EntryInduction`) and definable recursion
(`CheckRecursion`, `DefinableRecursion`, `InternalNameValues`). No abstract "ZF-algebra" record
is added: no consumer needs the universal property, and small-maps axioms are not what an
internal ZFC ground provides.

**GT.** For a frame `F = Logic.Ground.frame K ν`, the doctrine `H₁` of admissible regular sieves,
a point `π`, the sheaf quotient `𝒬 = ValidName /♯ ≈ᴳ` with its strong homomorphism, and
`nr : NullResizing ℓ`: for every `φ : Formula K n` and environment `ρ`,
`Gt (⟦φ⟧_{H₁} .fst ρ) ≡ ⟦φ⟧_𝒬 (λ i → [ρ i])`. This is already
`Doctrine.Quotient.AtGeneric.Into.forcing-theorem`. Corollaries:

- **GT-⊤.** `H₁.⊤ ≤ H₁.⟦φ⟧` implies `⟨ [] ⊨𝒬 φ ⟩♯` (about 10 lines over `Truth.forcing-truth`).
- **GT-value.** With the value map, `H₁.⊤ ≤ a` iff `value a ρ ≡ ⊤ᶜ`.

**ExtensionModel**, written once: from the 15 validity facts (`ZFAxiom`, `ZFCAxiom` in
`N/Forcing/AxiomSyntax.agda:138-160`) delivered by the `*Forcing` modules, GT-⊤ gives
`ModelsZFC 𝒬`; the operation form comes from `OrdinaryOperations.FromTheory reflect models
sheafS`, since `_/♯_` is a sheaf. It replaces `ExtensionOperations`, `ExtensionSeparation`,
`ExtensionTheory` and the other `Extension*`, the `Boolean*` axiom modules, `BooleanAxiomValues`,
`BooleanValidity`, `PureBooleanValidity`, `FormulaValueInterpretation`, `BooleanModelTransfer`
and the per-axiom part of `OrdinaryQuotient`. `GenericExtensionality`'s value extensionality may
become deletable later (M-14), decided by the probe's numbers.

**Interface.**

- `Forcing.Point 𝒮` (atom-free): fields `U`, `filter : Generic.Filter …`, and `meets` for every
  frame over the ground; supplier `fromGeneric` = `Logic.WithSeparation.meets` (takes `separate`
  and `nr`); `fromUltrafilter` is layer 4.
- `Forcing.Validity 𝒮`: `Valid φ` in the shape the `*Forcing` modules produce,
  `valid→⊤≤` through `Truth.agree`, `GT-⊤`, `GT-value`.
- `Forcing.ExtensionModel 𝒮 … .AtPoint nr … π`: exports `structure`, `modelsZF`, `modelsZFC`,
  `ordinaryZFC` and the operations, with the export names of `ExtensionTheory`, so consumers
  (`NoNewOrdinals`, `GroundEmbedding`, `CohenFamily`, `NameValueGraphs`, `K11.LGeneric`) port by
  renaming the application. Bundle its wide telescope into a record (M-11) once consumers port.
- `nr` enters only at `Truth.memReg/eqReg`, `Logic.WithSeparation`, `Definability.AtGeneric`,
  `Realize.WithResizing` and `Quotient.Into`; the doctrine layer stays atom-free.

**Coverage.** P = 1: `oneSite`/`oneFrame` with `Realize` already says "validity in the
one-condition doctrine = truth in 𝒮"; a 20-line sanity instance pins the spelling. Cohen: the
point is `fromGeneric` of the Cohen generic. Ultrafilter quotient: a point of B⁺ (layer 4).
Symmetric names (later): `Frame` is a parameter, so a symmetric frame `Adm' a = Adm a ×
Invariant a` fits `Point`, GT and `ExtensionModel`'s shape; the per-axiom validity proofs must be
redone with hereditarily symmetric names, which is where choice fails.

**Sharing with V♯.** Nothing of `V.Model`'s per-axiom proofs transfers (HIT elimination against
ground-internal recursion). Shared: the ledger records `isZF₀Model`/`ZFLift`/`assemble`
(`ExtensionModel` should also emit `FOL.ZFModel.isZFModel`); `_/♯_`, `Surjective`, `Realize` as
src candidates; the P = 1 instance as the formal link (V♯ with `sheafTruth` is the one-condition
case of `Realize.sheafLogic`). A "V♯ is a quotient of host names over 1" theorem has no consumer.

**Probe (extensionality and pairing).** Scratch files `Forcing/Point.agda`,
`Forcing/Validity.agda`, `Forcing/ExtensionModel.agda` (only `extensional` and `hasPair`),
consuming the checked pilots `ExtensionalityForcing` and `PairingForcing`. Legacy comparable for
the replaced part: about 190 to 220 lines and 1.2 to 1.6 s. Acceptance criteria (failing any
means falling back to the mechanical port of `Extension*`/`Boolean*`):

1. `--safe`; `nr` only through `Truth.AtGeneric`; `Point` and `Validity` atom-free.
2. `extensional` and `hasPair` in `FOL.ZFModel`'s spelling, obtained from GT-⊤ at the
   sentences, not by hand proofs.
3. The three new modules check cold in at most 1.5 s together, with at most 250 lines.
4. Marginal cost: adding `hasUnion` costs at most 20 lines and 0.15 s in `ExtensionModel` (this
   decides whether replacing `Extension*` (826 lines, 10.8 s) and `Boolean*` (548 lines, 4.5 s)
   pays).
5. No record comparison in a conversion position (decision 28); readings as identity `Ω♯⁺≡`
   (decision 14); `using` on every module application (decision 29).
6. The P = 1 instance checks and returns the ground's `OrdinaryZFC` up to `Surjective` with
   `g = id`.

## B. Layer 4: points and values

**Point.** `Point = (Filter, Meets)`; weaken `Meets.G-meets` to formula-indexed families
`⟦ψ⟧` (the truth lemma uses Tarski-Vaught only there; `Logic.WithSeparation.meets` proves the
stronger form anyway); keep `G-meets₂` for all admissible pairs. Reason: an ultrafilter on the
completion meets only congruent families (fullness through the mixing lemma); formula families
are congruent. On B⁺ every regular sieve is principal (`a q ⇔ q ≤ ⋁a`), which gives `G-meets₂`
from `decides`; this principal-sieve lemma is the layer-4 probe's risk. An ultrafilter on RO(P)
does not restrict to a P-generic, so the ultrafilter point lives on B⁺ with B⁺-names, as legacy
K13 does.

**Ultrafilter point.** `Forcing.UltrafilterPoint` (150 to 300 lines, estimate) builds a `Point`
from an ultrafilter with `decides` and fullness (`OrdinaryUltrafilter`, rebased). `Truth` and
`ExtensionModel` at that point give K13 and replace `UltrafilterTruth`, `UltrafilterQuantifiers`,
`OrdinaryQuotient`, `BooleanModelTransfer`; requirement `ordinary-truth` is remapped with its
witness names kept.

**Values.** The probe's value map becomes `Forcing.Values` with two ground instances: the
P-site with coded regular-open subsets (from `RegularOpenCompletion`/`RegularOpenDensity`, 150 to
300 lines) and the B⁺-site with `Code = Pt B`. Add `value-top`; the K4 compiler laws become the
value laws.

| Legacy | Lines / s | Successor |
| --- | --- | --- |
| `FormulaBoolean*` (4), `BooleanValidity`, `BooleanAxiomValues`, the 11 `Boolean*` axiom modules, `PureBooleanValidity`, `FormulaValueInterpretation`, `RegularOpenValues` | 1,498 / 17.93 | `Forcing.Values` (250 to 400 lines, 1 to 3 s, estimate) and GT-value |
| `UltrafilterTruth`, `UltrafilterQuantifiers`, `BooleanModelTransfer`, `OrdinaryQuotient` | 557 / 6.45 | `UltrafilterPoint` plus `Truth`/`ExtensionModel` instances (210 to 420 lines, estimate) |
| 17 `RegularOpen*` correspondence modules, `CohenQuotient`, `K11.CountableRegularOpen`, `TrivialForcingExamples`, `FormulaLawAlignment`, `FormulaCompilerAlignment` | 1,676 / 33.52 | dropped after remap: `generic-correspondence` to `Forcing.Points.pushPoint`; `quotient-correspondence` to `generic-value` (isomorphism dropped); `boolean-values` to `forcing-value`; `nonseparative` to a 40 to 80-line instance; `compiler` to the value laws |

Kept and rebased: `RegularOpenCompletion`, `RegularOpenDensity`, `RegularOpenCCC`,
`RegularOpenExamples`, `RegularOpenRelation`, `FormulaFullness`, `FormulaFullnessConstruction`,
`BooleanMixing`, `OrdinaryUltrafilter`. A general `DenseEmbedding` module (500 to 900 lines) is
the future home for the dropped K5 content, intermediate models and iterations; build it when a
consumer appears.

## C. Layers 5 and 6

Two ¬CH routes exist. R1, semantic at a generic point (`CohenFamily`, `CCCSetCover`,
`CCCCardinals`, `CohenNotCH`, `CohenGenericConsequences`, `CohenOrdinals`,
`CohenGroundBoundary`), feeds K10 and K11. R2, Boolean-valued and internal (`BooleanCheck*`,
`BooleanHartogs*`, `BooleanContinuum`, `CohenBoolean*`, `CohenOrdinaryNotCH`,
`CohenCompletion*`: 23 modules, about 2,200 lines, 24 s), feeds K14. Keep both: an arbitrary
internal ground has no generic points, and the ultrafilter point does not restrict to a
P-generic. Rebase R2 on the value map and GT; port R1 against `Point.fromGeneric`; audit R2 for
duplicates of the ported ordinary library (`BooleanCheckPairs`, `CohenBooleanSeparation` first).

Geology and L stay set-theoretic and are ported after the layer-3 wave. `GroundEmbedding` stays
the embedding at a point. `Geology.GroundTransfer` may be restated through `Pullback.Along` and
`FOL.Absoluteness` only if its profile shows a gain. `GroundDefinability` (49 lines, 11.1 s),
`K11.LCohen` (166 lines, 24.5 s) and `K10.LOrdinaryZFC` (78 lines, 5.1 s) are module-application
copy walls (A-5, M-6, C-31), to be cured during their port with decisions 23, 24 and 29.

## D. Classification of the 168 modules above the D3 core

| Class | Modules | Legacy lines / s |
| --- | ---: | --- |
| Done (D3 core, `AtomicWitness`) | 9 | 1,265 / 18.50 |
| Port now | 31 | 3,758 / 21.16 |
| Port after the layer-3 gate | 40 | 5,693 / 104.72 |
| Port after layer 4 (K11 presentations, K14, K15 headline) | 7 | 306 / 7.14 |
| Port, rebased on values and GT | 27 | 2,758 / 25.83 |
| Replace by GT and `ExtensionModel` (`Extension*`) | 8 | 826 / 10.81 |
| Replace by `Values` and GT-value | 20 | 1,498 / 17.93 |
| Replace by `UltrafilterPoint` | 4 | 557 / 6.45 |
| Drop after acceptance remap | 22 | 1,676 / 33.52 |

Port now: `CheckAbsoluteness`, `CheckBounded`, `CheckFormulaLifting`, `CheckFormulas`,
`CollectionForcing`, `CollectionSchema`, `CollectionWitnesses`, `CompletionCertificate`,
`EmptyForcing`, `ExtensionalityForcing`, `FormulaCongruence`, `FormulaConstantMapping`,
`FormulaTransport`, `FoundationForcing`, `InfinityForcing`, `NamePowers`, `NameSeparations`,
`NameUnions`, `PairingForcing`, `PowerForcing`, `PowerNormalization`, `RegularOpenCCC`,
`RegularOpenCompletion`, `RegularOpenDensity`, `RegularOpenExamples`, `ReplacementBounds`,
`ReplacementImages`, `ReplacementSchema`, `SeparationForcing`, `SeparationSchema`,
`K11.GenericBridge`. The full lists of the other classes are in the appendix.

Projection: replacements and drop successors 900 to 1,600 lines and 7 to 17 s against 4,557 lines
and 68.7 s legacy (net −2.9 to −3.7 k lines, −52 to −62 s); ported classes ×1.02 lines and ×0.6
to ×0.95 seconds (Track A measured); whole set about 14.7 to 15.4 k lines and 115 to 175 s
from 18.3 k lines and 246 s. Estimates.

## E. Order and gates

1. Now, in parallel: port the 31 port-now modules; run the layer-3 probe.
2. Gate L3 (criteria in A). Pass: `ExtensionModel` for all 15 axioms, delete `Extension*`, port
   the 40 dependent modules including geology and L. Fail: port `Extension*` mechanically and
   keep GT as a corollary.
3. Probes L4a (`Values` with both instances and `value-top`; at most 400 lines and 3 s) and L4b
   (weakened `Meets`, principal sieves on B⁺, `UltrafilterPoint`, K13's witnesses; at most 450
   lines and 5 s). Then the 27 rebased modules, the layer-4 replacements, the 7 dependents.
4. The remaps, `acceptance.json` updates and the 22 deletions.
5. Per-wave gate: cold check, paired runs, `--profile=modules`; ported modules at most 1.1× legacy;
   each replacement family at most 0.8× the replaced seconds and 0.7× the lines.

New hazards: `ExtensionModel` must not re-elaborate the `*Forcing` telescopes per axiom (A-4,
A-7, M-11); the principal-sieve lemma keeps `⋁a` in variable position (C-10); the B⁺ value
instance must not weld `decides` into returned data (C-23, E-2); `Logic` spends about 1.0 s in
`reads-∈`/`reads-≈` (C-1), to be fixed before wave 3 multiplies its applications.

## F. Literature

Verified by web search: Hyland, Johnstone, Pitts, "Tripos theory" (1980); Pitts, "Tripos theory
in retrospect" (2002); Joyal, Moerdijk, *Algebraic Set Theory* (1995); Awodey, Butz, Simpson,
Streicher, "Relating first-order set theories, toposes and categories of classes" (2014);
Fourman, Scott, "Sheaves and logic" (1979); Mac Lane, Moerdijk, *Sheaves in Geometry and Logic*,
chapter VI; Bell, *Set Theory: Boolean-Valued Models and Independence Proofs* (3rd ed., 2005);
Fourman, "Sheaf models for set theory" (1980); Streicher, "Forcing for IZF in sheaf toposes"
(2009); Kunen (1980); Blass, Scedrov, "Freyd's models for the independence of the axiom of
choice" (1989). From memory, unverified: section numbers inside Mac Lane and Moerdijk VI and
Kunen VII, Hayashi's "On set theories in toposes", Jech's chapter numbers, Rasiowa-Sikorski for
K11, and the Laver and Woodin ground-definability citations.

Our formulation: `FOL.Hyperdoctrine` is a Lawvere-style first-order hyperdoctrine, formally not a
tripos (no generic predicate). Layer 1 is closest to the category of classes of Awodey, Butz,
Simpson and Streicher, without small-maps axioms. Layer 2 is the RO(P)-valued semantics restricted
to definable classes; the topos is never formed. Layer 3 uses Kunen-style P-names; GT is the
Boolean form of the forcing theorem.

## Decisions for the owner (answered 2026-10-11, see the status line)

1. Layer 3 means GT plus `ExtensionModel`; the per-axiom validity proofs stay. Recommended:
   accept, run the probe before deleting anything.
2. `Point = (Filter, Meets)` with formula-indexed `G-meets`; the ultrafilter quotient is a point
   of B⁺. Recommended: accept; the principal-sieve lemma is the risk.
3. Drop the name-level P to RO(P) translation and the quotient isomorphism (19 modules, about
   1,700 lines, 33 s legacy) with the remaps in B; defer `DenseEmbedding`. Recommended: drop.
4. ¬CH keeps both routes, rebased; no doctrine-internal rewrite. Recommended: accept.
5. Order: port-now wave in parallel with the layer-3 probe; gates as in E. Recommended: accept.

## Appendix: classification lists

- PORT-now (31): CheckAbsoluteness, CheckBounded, CheckFormulaLifting, CheckFormulas, CollectionForcing, CollectionSchema, CollectionWitnesses, CompletionCertificate, EmptyForcing, ExtensionalityForcing, FormulaCongruence, FormulaConstantMapping, FormulaTransport, FoundationForcing, InfinityForcing, NamePowers, NameSeparations, NameUnions, PairingForcing, PowerForcing, PowerNormalization, RegularOpenCCC, RegularOpenCompletion, RegularOpenDensity, RegularOpenExamples, ReplacementBounds, ReplacementImages, ReplacementSchema, SeparationForcing, SeparationSchema, K11.GenericBridge.
- PORT-after-L3 (40): CCCCardinals, CCCSetCover, CheckRelationForcing, CheckRelationName, ChoiceForcing, ChoiceSchema, CohenFamily, CohenGenericConsequences, CohenGroundBoundary, CohenNotCH, CohenOrdinals, ExistentialExamples, GenericFunction, GenericName, GroundEmbedding, InternalGenericRealization, MinSelection, NameChoices, NameValueGraphs, NoNewOrdinals, PossibleValueTruth, UnionForcing, Geology.{CohenGround, Definability, GroundCandidate, GroundClosure, GroundCodes, GroundDefinability, GroundReflect, GroundTransfer, LCohenGround, SmallApproximation, SmallForcing}, K10.LOrdinaryZFC, K11.{LCohen, LCohenGroundBoundary, LGeneric, LGroundOperations, LGroundTheory}, K15.LContinuum.
- PORT-after-L4 (7): K11.CountableCohenPresentations, K14.{LCohenCertificate, LCohenCompatibility, LCohenContinuum, LCohenGround, LCohenModel}, K15.SemanticIndependence.
- PORT-rebase (27): BooleanCheckFunctions, BooleanCheckNaturals, BooleanCheckOrdinals, BooleanCheckCardinality, BooleanCheckPairs, BooleanEntryValues, BooleanInjectionBound, BooleanCardinalBound, BooleanHartogsBounds, BooleanHartogsPreservation, BooleanContinuum, BooleanFiberRules, BooleanFunctionRules, CohenBooleanRows, CohenBooleanGraph, CohenBooleanFibers, CohenBooleanSeparation, CohenBooleanNotCH, CohenBooleanValues, CohenOrdinaryNotCH, CohenCompletion, CohenCompletionCCC, RegularOpenRelation, FormulaFullness, FormulaFullnessConstruction, BooleanMixing, OrdinaryUltrafilter.
- REPLACE-L3 (8): ExtensionOperations, ExtensionSeparation, ExtensionPower, ExtensionFoundation, ExtensionCollection, ExtensionInfinity, ExtensionChoice, ExtensionTheory.
- REPLACE-L4 Values (20): FormulaBoolean, FormulaBooleanClauses, FormulaBooleanCongruence, FormulaBooleanQuantifiers, BooleanValidity, BooleanAxiomValues, BooleanEmpty, BooleanPairing, BooleanExtensionality, BooleanFoundation, BooleanInfinity, BooleanUnion, BooleanPower, BooleanSeparation, BooleanCollection, BooleanReplacement, BooleanChoice, PureBooleanValidity, FormulaValueInterpretation, RegularOpenValues.
- REPLACE-L4 UltrafilterPoint (4): UltrafilterTruth, UltrafilterQuantifiers, BooleanModelTransfer, OrdinaryQuotient.
- DROP-AFTER-REMAP (22): RegularOpenMapSyntax, RegularOpenNames, RegularOpenRefinement, RegularOpenAtomicMatches, RegularOpenGenericBackward, RegularOpenGenericForward, RegularOpenRoundtripEntries, RegularOpenEquality, RegularOpenGenericCorrespondence, RegularOpenNameRoundtrip, RegularOpenMembership, RegularOpenPredicateTransport, RegularOpenFilterComparison, RegularOpenFormulas, RegularOpenTruth, RegularOpenQuotientNames, RegularOpenQuotient, CohenQuotient, K11.CountableRegularOpen, TrivialForcingExamples, FormulaLawAlignment, FormulaCompilerAlignment.

Prefix `Forcing.` omitted.

## Gate L3 result (2026-10-11)

The layer-3 probe passed all six criteria (scratch probe, `--safe`): `Point` 11 lines, `Validity`
20 lines, `ExtensionModel` with extensionality and pairing 56 lines (0.23 s), the P = 1 instance
60 lines (0.16 s); adding union cost 6 lines and 0.05 s. `nr` enters `ExtensionModel` only through
`Truth.AtGeneric`. Findings for the full version: `Point` is `(U, Generic)` in layer 3 because
`Truth.AtGeneric` is keyed on `Generic` (a `Truth.AtPoint` variant belongs to layer 4); write
every class and level implicit explicitly and use one spelling of the empty constant map (three
walls above 40 s otherwise, handbook I-7, A-3, C-1); define `models : ModelsZF` once and open
`OrdinaryOperations.FromTheory` instead of restating readings (estimate 100 to 140 lines, 0.6 to
1.0 s for 15 axioms, replacing 826 lines and 10.8 s). `GenericExtensionality` stays: its
`value-entry-reading` has consumers outside `Extension*`.

## Layers 5 and 6 revisited after layer 3 (2026-10-11)

Decided by a Fable 5.1 subagent (read-only, no Agda run) under the owner's ¬CH condition
(statements and assumption strength unchanged, the road does not narrow). Line and second targets
are estimates against `cost/modules.tsv`.

1. **Both routes stay; the duplication is essential.** R1 needs genericity for ground-definable
   dense sets (`CohenFamily` `Splitting.rows-split` through `Generic.meets`; `CCCSetCover` through
   `Definability`'s `meets (conditionSet …)`). A ground-internal ultrafilter does not meet those
   sets, so R1 cannot run at K14's point. R2 is a validity proof (every positive condition has a
   witnessing refinement) and uses points only to transfer Tarskian consequences
   (`BooleanModelTransfer` `Consequence`, `forcing-on-names`). Proving those consequences in the
   doctrine's internal logic would re-prove the ordinary library against `FOL.Hyperdoctrine`,
   which has no deductive calculus: a third proof, no gain.
2. **Where "valid once, two points" pays.** R2's `CohenBooleanNotCH.not-continuum` is
   `Validity.Valid notContinuumSentence` on the B⁺ site. Then K14 `models-not-continuum` is GT-⊤
   at the ultrafilter point (`CohenOrdinaryNotCH` 57 lines to about 15), `l-algebra`'s
   `not-continuum-top` is `Values.value-top` of the same `Valid`, and the remap of
   `countable-constructor.boolean-not-continuum` runs the site-agnostic `K11.LGeneric.OnPositiveOrder`
   on B⁺ and applies GT-⊤ (40 to 80 lines). K10 stays on P: moving it to B⁺ would change its
   statement.
3. **Module plan.** Keep and rebase the 27: the 22 R2 modules (2,285 lines, 19.7 s legacy) plus
   `RegularOpenRelation`, `FormulaFullness(Construction)`, `BooleanMixing`, `OrdinaryUltrafilter`
   (473 lines, 6.2 s), target 2,350 to 2,550 lines and 13 to 19 s. Expected walls:
   `BooleanCheckPairs` (decision 14), `CohenBooleanSeparation` and `CohenBooleanFibers` (`from-X =
   id` coercions between `Compiled.Forces` copies, C-31, cure decision 41). Replace
   `BooleanModelTransfer` by `Forcing.UltrafilterConsequence` keeping the `Consequence` /
   `forcing-on-names` API (8 R2 consumers), proved by regularity, K12b `OnSeed.extend`,
   `UltrafilterPoint`, `ExtensionModel.AtPoint` and GT (60 to 150 lines). Shrink
   `CohenOrdinaryNotCH` and `CohenBooleanValues`. Drop nothing beyond decision 3. R1 untouched.
4. **Statements and atoms.** No headline (K10 `supplied-non-ch`, `cardinal-preservation`; K11
   `l-countable-client`, `l-ground-boundary`; K13 `ordinary-truth`; K14 `l-algebra`,
   `l-certificate`, `l-final-model`; K15 `semantic-independence`) changes statement or atoms.
   `l-algebra` keeps `value φ [] ≡ ⊤ᴮ` with `value` the layer-4 map (accepted remap).
5. **Road.** Two routes keep two doors: points (countable transitive models, geology, other
   forcings) and validity on complete Boolean algebras (arbitrary grounds, iterations). Moving K11
   to B⁺ would couple the countable route to completions and delete nothing: rejected. Factoring
   `CohenFamily`'s P-specific inputs into one interface record would widen the road further; not
   before a consumer exists.
6. **Probe L5** (after L4a and L4b, before the 27-module rebase): (a) `UltrafilterConsequence`
   with the legacy API, at most 150 lines and 1.5 s; (b) pilots `BooleanFiberRules` and
   `BooleanCheckCardinality` + `BooleanCheckFunctions` at most 1.1× legacy lines and seconds; (c)
   from a hypothesis `Valid notContinuumSentence` on B⁺: `models-not-continuum` at the ultrafilter
   point, `value-top`, and the same at a B⁺-generic, at most 60 lines and 0.5 s; (d) `boolean-model-truth`
   as a one-liner, `injection-consequence` and `separated-injection` through `forcing-on-names`.
   Order after L5: `RegularOpenRelation`, fullness, mixing, `OrdinaryUltrafilter`,
   `CohenCompletion(CCC)`, the Boolean check and rule chain, the `CohenBoolean` chain, NotCH and
   values; then the 7 post-L4 modules (`K11.CountableCohenPresentations` needs owner sign-off: its
   Boolean generic would be built from an enumeration of B⁺ instead of the image of the P-generic);
   then the remaps and deletions.
7. **Wave 3b questions.** (a) Delete (M-14) the `K11.LCohen` and `K11.LGeneric` exports that
   nothing consumes and no acceptance witness names; keep `embedded-first/second-hartogs-canonical`
   (the K11 scope names the canonical Hartogs identification); record deleted names in
   `PORTING.md` as one-line re-applications. (b) `LCohen`'s four laws stated over
   `Family.Extension.structure` are the same propositions as over `model` (definitional, decision
   39); add the witness `family-structure-model : Family.Extension.structure ≡ model` by `refl`
   rather than restating the laws (the measured 40 s wall).

## Layer 4 probes and port decisions (2026-10-11)

Both probes passed (scratch, `--safe`, independently rechecked cold). L4a `Forcing.Values`: 394
lines, 2.08 s against the bound 400 lines / 3 s; `codes : Iso Code (Pred 0)`, `value-top`,
`valid-top`, the value laws, P-site and B⁺ instances; `BooleanValidity`'s theorem in 7 lines
(legacy 61) and `BooleanPairing` in 6 (legacy 47). The B⁺ principal-sieve lemma is the ported
`BooleanDensity.OnSet.sup-dense`, so section B's risk did not materialize. L4b points: about 290
lines, new modules 0.92 s, existing modules +0.59 s net, consumers within 1.07×; the scratch
tree (303 modules) checks cold in 168.4 s. `UltrafilterTruth`, `UltrafilterQuantifiers`,
`OrdinaryQuotient`, `OrdinaryUltrafilter` (526 lines, 6.69 s) become 163 lines and 0.83 s.

Decided by a Fable 5.1 subagent from the probe code:

- Section B is amended: `G-meets₂` ranges over regular admissible pairs (`Pred`s), the only pairs
  any consumer passes (an ultrafilter meets no more); the point axiom is "decides regular
  definable families", from which `G-meets₂` is derived; `Point` is keyed on `order`. Neither
  narrows the road: other frames, products and geology enter at `Doctrine.Generic.Meets` or
  `ExtensionModel.AtGeneric`, and the R1/R2 split is untouched. `Logic` becomes atom-free again.
- Interface decisions 44 to 53 go into `PORTING.md`: one `Truth` with three layers (`AtOrder`
  generic-free, `AtMeets` primary, `AtPoint` alias); one `Values` family; the generic-free `valid`
  table in `ExtensionModel.AtOrder`; points in conversion positions as components (`AtMeets`), with
  legacy-shape facts as named lemmas over `U` (an inline composition over `Point.U π` walled past
  40 s, the named form 10 ms); K13's `OrdinaryQuotient` takes no `fullness` parameter, fullness
  comes from the rebased `FormulaFullnessConstruction` through the value laws, so its witnesses
  keep their statements and assumption strength.
- Waves: 4a ports the merged layer-4 interface into `next/`; 4b rebases `RegularOpenRelation`,
  `BooleanMixing`, `FormulaFullnessConstruction` and closes `OrdinaryQuotient`. Then L5, the 22 R2
  rebases, and the deletions with remap, each after its last consumer is rebased. Gates
  unchanged; family F2 (points) bound 390 lines and 5.4 s.

Owner decisions (2026-10-11): delete the unconsumed `K11.LCohen`/`K11.LGeneric` exports with
one-line re-applications recorded in `PORTING.md` (keep the canonical Hartogs identification);
`K11.CountableCohenPresentations` builds its Boolean generic from an enumeration of B⁺; the four
`LCohen` laws stay stated over `Family.Extension.structure` with a `refl` witness
`family-structure-model`.

## L5 result (2026-10-11)

Scratch probe, `--safe`, statements and atoms (`nr`, `sheafS`) as legacy except the branch-wide
substitutions. (a) `Forcing.UltrafilterConsequence` replaces `BooleanModelTransfer` with its API
(`Consequence`, `forcing-on-names`) in 92 lines and 0.64 s (legacy 105 lines, 1.15 s; bound 150
lines, 1.5 s); its proof needs no value map: regularity, `BooleanOrderReflection.contains-point`,
one application of `OrdinaryQuotient.AtUltrafilter` and GT in both directions. (b) Pilots
`BooleanFiberRules` 0.19 s (legacy 0.22), `BooleanCheckFunctions` 0.38 (0.47),
`BooleanCheckCardinality` 0.26 (0.22, inside the +0.3 s allowance). (c) The ¬CH wiring from one
`Valid notContinuumSentence` at the ultrafilter point, by `value-top`, and at a B⁺-generic took
114 lines and 0.66 s against the estimated 60 lines and 0.5 s; the statements and proofs are about
20 lines, the rest is the `WithOperations` telescope and imports. Accepted by the coordinator: the
bound was an estimate for new wiring, and the real accounting is the R2 family against legacy.
(d) `boolean-model-truth` is a one-liner; `injection-consequence` and `separated-injection` go
through `forcing-on-names`. Recurring walls with cures: an `_` in a where-helper's type (bind the
implicit), `subst` of `canonical-truth` against a consumer's spelling (named path at a variable
formula), `⊥₀-rec` through two chains (one named empty map), GT-⊤ at a concrete sentence (state
for a variable sentence, then instantiate). Amendment: `OrdinaryQuotient.AtUltrafilter` and
`GroundEmbedding`'s `Extension` export `GT-⊤` (and `sheafQ`), so `CohenOrdinaryNotCH` shrinks as
planned; the B⁺-generic needs only `L`, `R`, `reading` and a positive base.
