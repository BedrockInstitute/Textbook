# The extension's description principle without NullResizing: design

Date: 2026-10-13. Designer: a Fable 5.1 subagent, read-only outside `D/ext/`. Brief:
`D/brief-extension.md`. Revisions read: the design `W/dev/forcing-route2-migration-2026-10.md`,
`T/PORTING.md` decisions 65 to 81 and the four route-2 lane logs, the previous tree at `ff21a89c`
(exported to `D/ext/old/`, 341 `.agda` files), the ported modules of `T` as they stand (19 paths
modified or moved by lane A2, `git status`), the new `src` at `W/src`, round 6's
`ScottGround.agda`, and the design's probe `D/probe/StableGround.agda`.

Marks: **[C]** checked in Agda in this round (probe named) or read in the named source; **[E]**
estimate; **[L]** an earlier round's record.

## 0. Summary

1. **A2's argument is correct.** Scott's trick with round 6's specification needs separation of
   the ground by the host predicate `Mem x`, which mentions the generic through `≈ᴳ = Gt (eqF …)`.
   An `OrdinaryZFC` ground separates by `Formula S 1` only, and no ground hypothesis can supply
   host-predicate separation consistently with a generic over an atomless order: the Scott set of
   `1̌` would put `U` into the ground. Round 6's F1 was valid exactly for grounds with
   stable-predicate separation (`V♯` under `sr`), and such a ground has no generic over an
   atomless order, so F1 never applies to an extension with a supplied generic (section 1).
2. **The full description principle of the extension is out of reach, and not needed.** For the
   quotient carrier, `isSheaf (ℓ-suc ℓ) Carrier` is exactly extraction for all host predicates on
   `Carrier` [C, Probe A (A2)]; no construction from a described ground reaches it, and every
   subclass-of-the-ground carrier is dead by A2's argument. But the inventory (section 2) shows
   that **every consumer at the extension extracts a set defined by a formula with carrier
   parameters, uniquely existing**: the six operations of `OrdinaryOperations.FromTheory`, `ω`,
   `OrdinalMaximum`, `Choice.WithEquality`; separatedness is free from stable identity; nothing
   glues or decides into the extension's carrier.
3. **Recommendation: one first-order principle, a theorem for the extension.** Define, for any
   `ZFStructure` of the tree, the *definable description principle*
   `DefinableDescription 𝒮 = (φ : Formula S 1) → Unique (⊨ φ) → ¬¬ (Σ x. ⊨ φ x) → Σ x. ⊨ φ x`
   ("the model's own ι-terms denote"). It is implied by the sheaf form (so `V♯` and `L` have it
   from `ds`), and it is a **theorem for V[G]** from the ground's: a canonical *ι-name*
   `E_ψ = { (z , q) ∈ W_ψ × B | q ⊩ (∃! x ψ ∧ ∀ x (ψ x → z ∈ x)) }` (a separation of the ground,
   definable through the definability of forcing, choice-free, no mixing, no well-order) handles
   name parameters, and recursion of the set quotient over vectors of classes handles class
   parameters [C, Probe A (A3), (A4); Probe B (B1) to (B3) for the ι-name's specification]. The
   carrier is the plain set quotient `ValidName / ≈ᴳ` of `Cubical.HITs.SetQuotients`; the HIT
   `Forcing.SheafQuotient` and its ℓ-gluing were only ever needed for `nr`, and `Forcing.ScottCarrier`
   is not written.
4. **Ledger.** Unchanged and slightly better: abstract theorems take hypotheses on the supplied
   ground only; the ordinary library on the extension path takes the *weaker* first-order
   principle; the full sheaf form remains the ground's hypothesis where a host predicate is
   extracted or a decision lands in the ground (`InternalGenericRealization.fiber`,
   `K11.CountablePoset`, the L modules); every milestone keeps `(ds : Description ℓ)
   (Ω♯r : Ω♯Resizing ℓ)` at L, through `definableL ds = fromSheaf (describesL ds)`; no global
   principle anywhere (section 6).
5. **Cost.** [E] New `Forcing.QuotientCarrier` (about 150 lines, Probe A's content) and
   `Forcing.IotaName` (300 to 450 lines, the ground-side construction); `Forcing.Extraction`
   +25; six formula readings in `OrdinaryOperations` (+60) and four one-site changes; the type of
   the `describes` binder in about 155 modules (regex) plus `fromSheaf describes` in about six
   boundary modules; `SheafQuotient` retired (−125). Net +400 to +650 lines; the ScottCarrier's
   250 to 350 are not spent. Time: the ι-name module 3 to 6 s cold [E]; everything else neutral.

## 1. Question 1: A2's argument

**The argument, verified by reading.**

- `_≈ᴳ_` is `Gt (eqF x y)` of `Forcing.Doctrine.Quotient.AtFilter` [C, `T/Forcing/Doctrine/
  Quotient.agda:30`], and `Gt f = Π (λ p → G p ⇒ (f p ⇒ ⊥)) ⇒ ⊥` of `Forcing.Doctrine.Frame.Filter`
  [C, `Frame.agda:104`], where `G` is the filter, in `Forcing.GenericQuotient` the generic predicate
  `U` [C, `old/Forcing/GenericQuotient.agda:53-55`]. So `Mem x v = Name v ∧ ∀ h. R x (v , h) ∧ Min
  x (v , h)` of round 6 [C, `ScottGround.agda:60-61`] depends on `U`.
- Round 6 takes `sep : (a : S) (Q : S → Ω⁺) → Σ[ s ∶ S ] ((v : S) → (v ∈ˢ s) ≡ ((v ∈ˢ a) ∧⁺ Q v))`
  for an arbitrary host predicate `Q` as a parameter [C, `ScottGround.agda:41`] and uses it at
  `Q = Mem x` [C, line 104]. Its only instance is `V♯` with `predSeparation⁺ sr` [C, lines
  221-232]. The tree's grounds separate by `Formula S 1` (`OrdinaryOperations.hasSeparation`,
  `Generic.WithSeparation`) and no tree module supplies separation by a stable host predicate
  [C, grep of `old/` and `T/`: no occurrence of a separation whose predicate is not read from a
  formula].
- The counterexample. Let `e` be the empty name and `1` the top condition; `x_p = {⟨e , p⟩}` and
  `1̌ = {⟨e , 1⟩}` (`Forcing.Coding.Entry`/`KPair`). Their classes: `val x_p = {∅}` iff `U p`, else
  `∅`; `val 1̌ = {∅}`. So `x_p ≈ᴳ 1̌ ⟺ U p` for positive `p`. With all conditions coded at one
  rank, every `x_p` and `1̌` has the minimal rank of the class of `1̌`, hence is a member of
  `scott 1̌` by round 6's `ψ` [C, `ScottGround.agda:63-65`]; so `U = { p ∈ B | x_p ∈ scott 1̌ }` is
  a set of the ground by formula separation with the parameter `scott 1̌`. A generic over an
  atomless order is never a ground set: `B ∖ U` is dense (below any `p` two incompatible
  conditions lie, at most one in `U`) and would be met. This is the standard argument; it uses
  only that the ground is a model inside a classical host with a generic (Rasiowa-Sikorski for a
  countable ground), so it refutes the *consistency* of a host-predicate-separation hypothesis
  with the tree's generics, not merely its provability.

**Verdict.** A2 is right on all three points: the Scott set with round 6's specification does
not exist over an abstract ground; no ground hypothesis can supply it consistently with
generics; round 6's F1 was valid only for grounds with stable-predicate separation, in the
record only `V♯` under `sr` (which, by the same argument, has no generic over an atomless order
in any host, consistent with the usual fact that `V` has no `V`-generic).

**What A2 does not show, stated precisely.** `isSheaf (ℓ-suc ℓ) (ValidName / ≈ᴳ)` is not
refuted: in a classical host it holds (every set is a sheaf for the ¬¬-topology). It is
unprovable by the routes considered because it is exactly `Extraction Carrier` [C, Probe A (A2),
8 lines through `effective`], and extraction for a host predicate on classes needs a name as
data for a ¬¬-unique *class*, which needs a canonical representative. The two canonical
representatives of the literature are Scott's set (refuted here) and the least name in a global
well-order, which an `OrdinaryZFC` ground lacks and which, even at `L`, orders names
independently of `U` while the classes depend on `U`. More generally, no host function
`canon : ValidName → S` constant and injective on `≈ᴳ`-classes can exist as a ground element
determined by the class: it would be `U`-dependent, and the only way `U` enters a ground element
is a decision `caseSheaf (U q) describes` (one condition at a time), never the set
`{ q ∈ B | U q }`. So every carrier of the form "a stable subclass of the ground" (the Scott
carrier, or any canonical-representative subclass, which is what makes `isSheafΣnull describes`
apply) is dead over a ground with a supplied generic, and the quotient is the carrier.

## 2. Question 2: consumer inventory

Method: the 341 files at `ff21a89c` were exported to `D/ext/old/` and scanned with
`D/ext/sheafgraph.py` (every line naming a sheaf hypothesis: the primitives it applies and the
modules it passes the hypothesis to), `D/ext/sheafreach.py` (transitive closure: which primitive
sites each extension consumer reaches) and `D/ext/extreach.py` (which binders are reachable from
a `sheafQ`/`sheafT`/`target-sheaf` site). The module regex follows qualified names on the same
line; a local alias hides an edge (one found: `Choice.WithEquality … sheafQ` in
`ExtensionModel:150`, added by hand). Counts [C]: 180 modules bind a sheaf hypothesis
(`sheafS`, `target-sheaf`, `sheafT`, `sheafQ`, `sheafC`); 39 name an extension-instantiated one;
155 binders are reachable from an extension site (154 by the script plus `Forcing.Choice`);
25 are never reached (`CCCEquivalence`, `CompletionCertificate`, `EnumerationStep`,
`FiniteMapPresentation`, `FinitePredicateAlignment`, `FormulaCongruence`, `GeneralizedContinuum`,
`GreedyIndependent`, `InternalBooleanChains`, `InternalBooleanExtension`, `MaximalAntichains`,
`MinimalSelection`, `Mixing`, `NameMapConstruction`, `NameMapProperties`,
`NonseparativeExamples`, `OmegaContinuum`, `PartialMapAlignment`, `PushPoint`, `RecursionRange`,
`RegularOpen`, `RegularOpenExamples`, `Geology.CohenGround`, `Geology.GroundDefinability`,
`K11.CountableCohenPresentations`).

### 2.1 Where a sheaf hypothesis is consumed by a primitive (old tree, every site the scan found)

| Site | Primitive on | Predicate extracted | Class | Where instantiated |
| --- | --- | --- | --- | --- |
| `OrdinaryOperations.FromTheory.uniquely` (`:44-45`, used by `hasEmpty`, `hasPair`, `hasUnion`, `hasPower`, `separateWithConstants`, `replaceWithConstants`) | `Extraction.uniquely sheafS` | `SetOf Q` with `Q` the reading of an axiom core with parameters (`separationCore`, `replacementCore`, …) | 1: formula with parameters, unique by extensionality | ground and extension (`ExtensionModel:139`, every `FromZFC … sheafQ`) |
| `OrdinaryNaturals.hasNaturals` (`:158`) | `extract sheafS` | `NaturalNumbers A = Inductive A ∧ ∀ B. Inductive B ⇒ A ⊆ B` (`inductiveAt` reading, `Infinity.agda:37`) | 1, parameter-free | ground and extension (`K11.LGeneric:45`, `CohenGenericConsequences:40`, geology) |
| `OrdinalMaximum.witness` (`:76`) | `extract sheafS` | `Maximum a b m` (`maximumAt`, `OrdinalPairSyntax.agda:39`) | 1, parameters `a b` | extension through `OrdinaryCardinals`/`Regularity`/`CohenNotCH` (reach table) |
| `Choice.WithEquality.center` (`:55`) and the `sepSheaf sheafS` of `same` (`:50`) | `extract`, `sepSheaf` | `(x ∈ C) ∧ (x ∈ a)`; separatedness of `x ≡ y` | 1, parameters `C a`; separatedness is `Stable≡` | extension (`ExtensionModel:150`, `hasUniqueChoice`) |
| `CheckForcing.checkWitness` (`:83`) | `extract sheafS` | `Check b x t` (`checkAt`, `CheckSyntax.agda:62`) | 1, parameters `b x` | ground only (`GroundEmbedding:59`) |
| `NameMapConstruction.result` (`:177`) | `extract sheafS` | `Mapped K x v` (`mappedAt`, `NameMapSyntax.agda:85`) | 1, parameters `K x` | ground only (never reached from an extension site) |
| `InternalGenericRealization.fiber` (`:207-208`) | `extract sheafS` on the ground, `sepSheaf Extension.sheafQ` | `embed a ≡ y` for a class `y` | 3: host predicate on the ground (mentions `U` through `y`); the extension part is separatedness only | ground's hypothesis; milestone `trivial-ground` |
| `K11.CountablePoset` (`sheafC = isSheafΣnull describes …`, `caseSheaf`, `extract`) | decisions into the carrier | conditions chosen along level-(ℓ+1) propositions | 4: decisions | abstract countable ground, instantiated at L only |
| `K11.LCountableTransitive`, `K11.LSkolemHull`, `K11.NatCoding` | `isSheafΣnull`, `caseSheaf`, `sepSheaf`, `extract` | L-side | 2/4 | L |
| `AtomicEquivalence`, `AtomicBoolean` | `sepSheaf isSheafHProp♯` | truth values, not the carrier | none | everywhere, free |

Classification of the brief: class 1 (formula with parameters, uniquely existing) covers every
extension-side site; class 2 (ground object pushed through the embedding) does not occur as an
extraction (`GroundEmbedding.embed` is `value ∘ checkName`, data by construction); class 3
(arbitrary host predicate) occurs only on the ground (`fiber`); class 4 (decisions) only on the
ground (K11). Separatedness of the extension (`sepSheaf sheafQ`, two sites: `Choice:50`,
`InternalGenericRealization:208`) is `Stable≡ Carrier`, free [C, Probe A (A1)].

### 2.2 Consumers of the extension's property and the milestones they lead to

The 39 modules naming `sheafQ`/`sheafT`/`target-sheaf` reach, through the hypothesis, only the
sites of 2.1: `OrdinaryOperations.uniquely`, `OrdinaryNaturals.extract`, `OrdinalMaximum.extract`,
`Choice.WithEquality`, and (on the ground side of the same modules) `CheckForcing` [C,
`sheafreach.py` output for 33 roots]. By milestone of `dev/forcing-acceptance/acceptance.json`
(37 requirements, witnesses unchanged; `sheafQ` is not a witness anywhere [C]):

| Requirement (module) | Consumer of the extension's property | What is extracted at the extension | Needs |
| --- | --- | --- | --- |
| `extension-zfc` (`ExtensionModel`: `modelsZF`, `modelsZFC`, `ordinaryZFC`) | `Operations = OrdinaryOperations.FromTheory structure … modelsZF sheafQ`; `ordinaryZFC.point = ℩ hasEmpty`; `UniqueChoice = Choice.WithEquality … sheafQ` | the empty set of V[G] (`hasEmpty`); the other operations are exported, not consumed by the witnesses | class 1 (`hasEmpty` could even be `point`, the empty name's class) |
| `ordinary-truth` (`OrdinaryQuotient`: `boolean-model-truth`, `literal-truth`, `modelsZFC`, `ordinaryZFC`) | `Extension = Models.AtMeets …` re-exports `sheafQ`; `ordinaryZFC` through `WithChoice` | as above | class 1 |
| `l-final-model` (`K14.LCohenModel`: `structure`, `inhabitant`, `modelsZFC`, `ordinaryZFC`, `models-not-continuum`), `semantic-independence` (`K15.SemanticIndependence`) | `CohenOrdinaryNotCH.FromZFC…AtUltrafilter … sheafQ` (`:47`) | as above; `not-continuum` is an internal sentence transferred by `GT-⊤` | class 1 |
| `historical-sentences` (`K14.LCohenCompatibility`), `K14.LCohenContinuum` | `OrdinaryProfileAlignment.FromZFC.ordinaryZFC structure ordinaryZFC sheafQ nr`, `ContinuumPredicateAlignment…sentence-reading … sheafQ nr` | `ω` and Hartogs numbers of V[G] as data (reach: `OrdinaryNaturals`, `OrdinaryOperations`) | class 1 |
| `l-countable-client` (`K11.LCohen` through `K11.LGeneric`) | `OrdinaryNaturals.FromZFC model … sheafQ` (`:45`), `OrdinaryHartogs.FromZFC … sheafQ nr` (`:46`) | `ω`, `hartogs : Carrier → Carrier` (formula-definable sets with a parameter) | class 1 |
| `l-ground-boundary` (`K11.LCohenGroundBoundary`: `no-new-ordinals`, `generic-name-reading`), `ordinal-coverage` (`NoNewOrdinals`) | `OrdinaryOrdinals.FromZFC … sheafQ nr`, `OrdinaryInduction.FromZFC … sheafQ nr`, `OrdinalSubsetCases`, `GroundOrdinals.WithEmbedding … sheafQ` | the ordinary library's definable sets; decisions by `nr` are free now | class 1 |
| `supplied-non-ch` (`CohenGenericConsequences`), `cohen-family` (`CohenFamily`), `ccc` route (`CCCCardinals`, `CCCSetCover`), `CohenNotCH`, `CohenOrdinals`, `CohenGroundBoundary` | `OrdinaryNaturals`, `OrdinaryHartogs`, `Continuum.FromZFC … sheafQ nr`, `Fibers.FromZFC … sheafQ`, `OrdinaryCardinals.FromTheory … sheafQ nr` | `ω`, Hartogs, cardinal bounds (definable) | class 1 |
| `cardinal-preservation` (`BooleanHartogsPreservation`), the Boolean consequence rules (`BooleanContinuum`, `BooleanFiberRules`, `BooleanCheck*`, `BooleanFunctionRules`) | `(𝒯 : ZFStructure) (target : OrdinaryZFC) (sheafT : isSheaf …)` quantified over every target model, instantiated at the extension by the R2 route | `OrdinalCriteria`, `NaturalCriteria`, `SetFunctions`, `RelationFibers` through `OrdinaryOperations`/`OrdinaryNaturals` | class 1 |
| `check-membership` (`GroundEmbedding`: `ground-membership`, `injective`) | `Quotients = ExtensionModel.WithOperations … sheafS` (ground hypothesis passed down); `omega-natural` uses `Extension.sheafQ nr` (`:214`) | `ω` of V[G] | class 1 at the extension; `CheckForcing` on the ground is class 1 too (`checkAt`) |
| `trivial-ground` (`InternalGenericRealization`: `onto`, `inverse`, `isomorphism`, `Transport`) | `fiber` (`:207`) | the ground element under a class: host predicate **on the ground** | the ground's full sheaf form (unchanged hypothesis); the extension contributes separatedness only |
| `generic-name` (`GenericName`), `existential-example` (`ExistentialExamples`), `generic-correspondence`/`quotient-correspondence` (`PushPoint`) | re-export `sheafQ`; `hasEmpty`/`hasPair` of the extension; `PushPoint` is ground-side | class 1 or nothing | class 1 |
| Geology (`SmallForcing`, `GroundCandidate`, `Definability`, `GroundCodes`, `GroundTransfer`: `Reflection.Truth.sheafQ nr`, 12 sites) | `OrdinaryHartogs`, `OrdinaryCardinals`, `OrdinaryOrdinals`, `OrdinaryNaturals`, `Regularity`, `BoundedSets`, `CodeUniqueness`, `OrdinaryOperations` at `Reflection.𝒱` | definable sets of V[G] | class 1; intermediate, not a milestone |
| `fullness`, `ultrafilter-*`, `completion`, `compiler`, `poset-clauses`, `boolean-values`, `cohen-*`, `l-algebra`, `l-certificate`, `l-continuum`, `l-gch-omega`, `l-vocabulary-comparisons`, `representation`, `nonseparative`, `countable-constructor` | ground side or L side only | none at the extension | none |

**Finding.** No milestone and no intermediate result extracts a host predicate from the
extension, glues into it, or decides into it. The extension needs exactly: stable identity
(free) and definable definite description.

## 3. Question 3: options

| Option | Carrier | Extension's extraction | Lines [E] | Readability | Assumptions | Milestones |
| --- | --- | --- | --- | --- | --- | --- |
| (a) HIT behind the facade, only what the HIT gives | `ValidName /♯ ≈ᴳ` | none beyond separatedness: `isSheaf ℓ` plus `Stable≡`; no extraction at ℓ+1 | +50 (carrier block) | as today | none | **loses** `extension-zfc`'s `ordinaryZFC` (needs `hasEmpty`), all of `K11.LGeneric`, K14, K15, geology, `NoNewOrdinals`, `CohenFamily`: everything in 2.2 except `modelsZF`/`modelsZFC` and `literal-truth`. Rejected |
| (b) formula-level extraction from the forcing theorem | quotient | `DefinableDescription` as a theorem: ι-name for name parameters, quotient recursion for class parameters | +400 to +650 net | one principle, one theorem; the library's proofs unchanged, their hypothesis weakened | none new | all preserved (section 2.2) |
| (b′) (b) with mixing or a well-order | quotient | fullness gives a witness name only in `¬¬` form; a well-order of a rank-bounded set exists only in `¬¬` form and is not unique, so the least name is not ¬¬-unique and `describes` cannot extract it | | | | not a route: no canonical name (answer to the brief's question) |
| (c) operations by name constructions | quotient | `NamePairs`, `NameUnions`, `NamePowers`, `NameSeparations` through quotient recursion; replacement still needs the rank bound (the ground's collection is a sentence, its witness exists only in `¬¬` form) | +350 to +600, plus a second code path for the extension's `OrdinaryOperations`, `OrdinaryNaturals`, `OrdinalMaximum`, `Choice` | two derivations of the same operations | none new | preserved, but every later definable set (Hartogs, cardinals, …) would need its own construction or the ι-name anyway |
| (d) one host principle, carrier independent | any | "every set with stable identity that is an ℓ-sheaf is an (ℓ+1)-sheaf" is `SheafLift ℓ`, which is `NullResizing ℓ` [C, `Base.Resizing:1117-1225`, `NullResizing↔SheafLift`]; "every structure of the tree is described" is a hypothesis on V[G], not on the supplied ground | 0 | one line | **`nr`** again, or a ledger break | preserved, at the ledger's expense. Rejected |
| (d′) one first-order principle, carrier independent (recommended, see section 4) | quotient | `DefinableDescription 𝒮` defined once for any `ZFStructure`; `V♯` and `L` have it from `ds`; V[G] has it as a theorem | as (b) | one definition, parametric in the structure; the hypothesis name `describes` keeps its reading "the ground is described" | none new | all preserved |
| (e) a bigger carrier that is a sheaf one level up | the ¬¬-sheafification of the quotient (`Σ[ P ∶ Q → Ω♯ ] Unique P × ¬¬ Solves P`) | full | | | universe bump: `P : Q → Ω♯ (ℓ-suc ℓ)` lives at ℓ+2, no `sr` for the carrier | [L, round 3 `Regress.agda`]. Rejected |

**(b) in detail: how a canonical name is obtained.** Let `ψ` be a formula whose constants are
names (after `parameterize`: a template `ψ₀ : Formula (Fin k) 1` and `ν : Vec ValidName k`),
and `θ(z) := ∃! x ψ ∧ ∀ x (ψ x → z ∈ x)`.

1. *Rank bound.* `D := { r ∈ B | ∃ y. Name y ∧ r ⊩ ψ(y) }` is a ground set (full separation; the
   forcing relation of a fixed formula is a ground formula by `Forcing.Definability`/`FormulaCode.
   defined-code`, the pattern of `CollectionWitnesses.forceFormula`). For `r ∈ D` the least ordinal
   `ρ_r` with a witness in the stage `V_{ρ_r}` (`Forcing.GroundHierarchy` stages, ground ordinals
   ¬¬-trichotomous and ∈-well-founded by `OrdinaryOrdinals` and `MembershipInduction`) is a
   definable, unique set, hence data by the ground's description principle (its *definable* form
   suffices); replacement over `D` and a union give `ρ* ≥ ρ_r`. `W := { z ∈ V_{ρ*} | Name z }`.
2. *The ι-name.* `E := { ⟨z , q⟩ ∈ W × B | q ⊩ θ(z) }`, a separation of a product by a definable
   predicate (`Products.cartesian`, `NameSeparations`-style root), a name with the support of
   `W` plus itself. It depends on `ψ`, `B`, `ρ*` only: no condition of `U`, no choice.
3. *Specification.* For every class `w`: `w ∈ [E] ⟺ ∃̄ z ∈ W. ∃̄ q ∈ U. q ⊩ θ(z) ∧ [z] ≡ w` (the
   extension's membership reading of a name, `GenericExtensionality.value-entry-reading`, with
   `E`'s entry reading) `⟺ ∃̄ z ∈ W. θ [z] ∧ [z] ≡ w` (the truth lemma `Truth.AtMeets.forcing-truth`
   for `θ` with name constants) `⟺ θ w` provided `W` covers the elements of the solution: if
   V[G] ⊨ ∃! x ψ then some `r ∈ U ∩ D` (`Definability.AtGeneric.generic-pick`: `D` is dense
   below a condition forcing `∃ x ψ`, by the doctrine's reading of `∃`), its witness of least rank
   has rank `≤ ρ*`, and the elements of its value are values of names of smaller rank, in `W`.
   Hence `[E]` is the unique solution when there is one, and `∅` otherwise [C, Probe B (B1), (B2)].
4. *Compatibility.* If `ν ~ ν'` pointwise (`≈ᴳ`), the two formulas have the same solutions in
   V[G] (`FormulaCongruence` at the generic), so `[E_ν] ≡ [E_ν']` unconditionally by step 3
   [C, Probe B (B3)]. Therefore `ν ↦ [E_ν]` descends to `Vec Carrier k → Carrier` by recursion of
   the set quotient over vectors of classes [C, Probe A (A3)], and the class parameters of the
   original `φ : Formula Carrier 1` are handled without any name for them as data [C, Probe A (A4)].

The answer to the brief's question on mixing and well-orders: neither is used, and neither can
be: a mixed name depends on a choice function that exists only in `¬¬` form, and the least name
in a well-order depends on the well-order, which is not unique; a ¬¬-unique object is needed for
`describes`, and the ι-name is one because it is a separation.

## 4. Recommendation

**Principle.** In `Forcing.Extraction 𝒮` (or a new leaf `Forcing.Description 𝒮`), for every
`𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))`:

```
DefinableDescription : Type (ℓ-suc ℓ)
DefinableDescription = (φ : Formula S 1) → Unique (λ x → (x ∷ []) ⊨ φ)
                     → ⟨ ¬¬♯ (Σ[ x ∶ S ] ⟨ (x ∷ []) ⊨ φ ⟩♯) ⟩♯ → Σ[ x ∶ S ] ⟨ (x ∷ []) ⊨ φ ⟩♯
fromSheaf : isSheaf (ℓ-suc ℓ) S → DefinableDescription          -- extracts describes (⊨ φ)
uniquely  : DefinableDescription → Extensionality → (Q : S → Ω♯ (ℓ-suc ℓ)) (φ : Formula S 1)
          → ((x : S) → ((x ∷ []) ⊨ φ) ≡ Q x) → ⟨ ¬¬♯ (SetOf Q) ⟩♯ → isContr (SetOf Q)
```

`uniquely` goes through the definable description formula
`∀̇ ((var₀ ∈̇ var₁ ⇒̇ φ↑) ∧̇ (φ↑ ⇒̇ var₀ ∈̇ var₁))` [C, Probe A (A5), 30 lines including the
reading lemma through `Renaming.Sat.⊨-rename`]. The relation to the book's principles: `Description
ℓ = isSheaf (ℓ-suc ℓ) V♯` gives `DefinableDescription 𝒮̄ᵥ` and, through `describesL ds`,
`DefinableDescription 𝒮̄ʟ`; `nr` gives the full sheaf form of every ℓ-sheaf set with stable
identity (`SheafLift`), which is the old route; `sr` gives neither (small copies, used nowhere on
the extension path after decisions 65 to 81). The owner's generality rule is met: one definition,
parametric in the structure, read uniformly as "the model's definite descriptions denote"; the
assumption in the ledger stays `ds` at L.

**Carrier.** `Forcing.GenericQuotient` keeps its interface (`value`, `value-equality`,
`value-membership`, `representative` in `¬¬` form, `membership`, `structure`, `point`; decision
14/75) over `Carrier = ValidName / (λ x y → ⟨ x ≈ᴳ y ⟩♯)` of `Cubical.HITs.SetQuotients`:
`membership` by `rec`/`rec2` into `Ω♯` (a set), `value-equality` by `effective` and `eq/`,
`representative` by `[]surjective`, `_≈ˢ_` the identity type with nullness from `Stable≡`
[C, Probe A (A1)]. It also exports, for the extension's own constructions only, `recVec`/`elimPropVec`
(Probe A (A3)) and `describesQ : DefinableDescription structure`. `Forcing.Doctrine.Quotient.
WithCarrier` already takes exactly these data (decision 78). `Forcing.SheafQuotient` has no
consumer and is retired (owner decision 5); `Forcing.ScottCarrier` is not written and decision
75's grep gate is void.

**The theorem for V[G].** `Forcing.IotaName 𝒮` (new, ground side, at a filter with the truth
lemma available, i.e. inside `Truth.AtMeets`'s hypotheses): the construction of section 3 (b),
exporting `ι-name`, `ι-resp`, `ι-spec` in the shape of Probe A's `WithIota`. `ExtensionModel.
AtMeets` defines `describesQ = QuotientCarrier.definable ι-name ι-resp ι-spec` and passes it where
it passed `sheafQ`.

**The ordinary library.** Modules on the extension path (the 155 binders of section 2) take
`(describes : DefinableDescription 𝒮)` instead of `(describes : isSheaf (ℓ-suc ℓ) S)`; the 371
argument sites are unchanged. The four primitive sites become formula-level:
`OrdinaryOperations.FromTheory`'s six `uniquely` calls supply the axiom core formulas and their
existing readings (`separation-reading`, `replacement-reading`, the pairing/union/power cores);
`OrdinaryNaturals.hasNaturals` supplies `inductiveAt`-based `NaturalNumbers`; `OrdinalMaximum.
witness` supplies `maximumAt`; `Choice.WithEquality` supplies `(var ∈̇ con C) ∧̇ (var ∈̇ con a)`
and takes `Stable≡ S` (or `realize`) for its separatedness instead of `sepSheaf describes`
(lane A's `Choice:51` must change, it is on the extension path). Optional, for uniformity:
`CheckForcing.checkWitness` and `NameMapConstruction.result` through `checkAt`/`mappedAt`.

**The ground.** Modules that extract a host predicate or decide into the ground keep
`(describes : isSheaf (ℓ-suc ℓ) S)` and pass `fromSheaf describes` down: `InternalGenericRealization`
(`fiber`), `GroundEmbedding` (if `CheckForcing` keeps the full form), `K11.CountablePoset`,
`K11.LCountableTransitive`, `K11.LSkolemHull`, `K11.NatCoding`'s consumers. L instances: `K10.
LDescribes` adds `definableL ds = fromSheaf (describesL ds)` and the instances pass it where the
weak form is taken. Naming is an owner decision (section 8): the recommendation keeps the
hypothesis name `describes` for the weak form on the extension path and names the full form
distinctly in the few ground-side modules (for example `describesHost`), so the reading "the
ground is described" stays uniform.

**Waves (changes to design section 8).** R2 adds `Forcing.QuotientCarrier` (Probe A's content)
and the set-quotient `GenericQuotient`, then `GenericExtensionality` and `Truth` on `WithCarrier`
as planned; `Forcing.ScottCarrier` and the `GroundHierarchy` move's rationale disappear (the move
is harmless and done). A new wave R2b, after R2 and before R3a: `Forcing.IotaName`, `Forcing.
Extraction`'s `DefinableDescription`/`fromSheaf`/`uniquely`, the four library sites, the binder
codemod with `fromSheaf describes` at the boundary modules, `K10.LDescribes.definableL`. Gate: the
ι-name module under 6 s cold and under 450 lines; the codemod leaves no `isSheaf (ℓ-suc ℓ)`
binder in a module reachable from an extension site (`extreach.py` on the ported tree). R3a
onward unchanged in content; `acceptance.json` witnesses unchanged; `acceptance.py verify` adds
`SheafQuotient` and `/♯` to the forbidden constructs after R6.

**Risks.** (1) The rank bound: the least witness rank per condition is a definable description
over the ground's ordinals through the stage formula of `GroundHierarchy` (geology used it);
if `OrdinalRanks`' rank graphs are needed as a function, seal it at birth (S-1), as the design
already planned for the Scott carrier [E, the largest unknown]. (2) The definability of
`q ⊩ θ(z)`: `θ` contains `∃! x ψ` with `ψ`'s name constants; `FormulaCode.Parameters.WithConstants`
handles constants from any `K`, and `CollectionWitnesses.forceFormula` shows the pattern [C by
reading]. (3) The truth-lemma instance: `Truth.AtMeets.WithConstants K ν` with `K` the
constants of `θ` [C by reading of `forcing-truth`'s statement]. (4) Elaboration cost of the
`¬¬` chains in the ι-name module: decision 77's unfolded result types apply; name the targets
(E-8).

## 5. Question 3, anything better: the choice between (b) and (c)

(c) is (b) specialised to four formulas with the roots the forcing proofs already contain
(`pairRoot`, `unionRoot`, `separationRoot`, the power root), but replacement, `ω` and every later
definable set (Hartogs numbers, cardinal bounds, `OrdinalMaximum`) would still need the ι-name or a
second construction each, and the extension's `OrdinaryOperations` would become a second code
path beside `FromTheory`. (b) with the first-order principle leaves every proof of the ordinary
library as it is and changes only a hypothesis type. It is the recommendation. A later
optimisation may replace the ι-name by the explicit roots inside `OrdinaryOperations` at the
extension if the ι-name's elaboration cost is noticed; nothing in the interface depends on it.

## 6. Question 4: ledger

Under the recommendation:

- Abstract forcing and geology theorems take `(model : OrdinaryZFC)` and one of
  `(describes : DefinableDescription 𝒮)` (the ordinary library and everything on the extension
  path) or `(describes : isSheaf (ℓ-suc ℓ) S)` (host-predicate extraction or decisions into the
  ground: `InternalGenericRealization`, `K11.CountablePoset`, the K11 L modules). Both are
  properties of the supplied ground; the extension's `DefinableDescription` is a theorem. No
  global principle, no hypothesis on V[G].
- Every milestone keeps `(ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)` at L: `describesL ds` where
  the full form is taken, `definableL ds = fromSheaf (describesL ds)` where the weak form is
  taken; `Ω♯r` consumed only in the L instances as before.
- Exceptions: none. Theorems whose hypothesis becomes *weaker* than in the design: the 155
  modules of section 2 (including `ExtensionModel`, `OrdinaryQuotient`, the Boolean consequence
  rules, geology). Theorems whose hypothesis is unchanged: the ground-side full-form modules.
- `nr`, `NullResizing`, `Base.ResizedLEM`, `SheafQuotient`, `/♯` absent from the tree after R6.

## 7. Question 5: probes

Runner `D/ext/probe/check.sh` (pinned `W/_build/outcrop-agda/bin/outcrop-agda`, `--no-libraries
--safe --cubical --guardedness --no-import-sorts -WnoUnsupportedIndexedMatch`, `AGDA_DIR=W/_build/
agda-home`, `GHCRTS="-A64m -I0 -M8g"`, `timeout 600`, `-i W/_build/route2-typecheck/src` read
only, `-i D/ext/probe`, cubical from `W/_build/dependencies/cubical-0.9`); `D/ext/probe/run.sh`
waits until no Agda process runs machine-wide, then starts one. Interfaces of my copies and
probes landed under `D/ext/probe/` only; no `.agdai` under `W/_build/route2-typecheck/_build` or
the cubical `_build` was modified during the runs (`find -mmin`, 0 files) [C]. Copies from `T`,
unchanged: `Forcing/{Stable, AxiomSyntax, ParameterSyntax}.agda`. No postulate, hole, pragma or
`trustMe` in the probes (`grep`, exit 1) [C].

| Probe | Lines (nonblank) | Result | Content |
| --- | ---: | --- | --- |
| `QuotientDescription.agda` (A) | 217 (176) | exit 0, 1 s wall (imports warm; the three copies checked in the same run) | (A1) `stable≡Q : Stable≡ (N / R)` from `effective`, 4 lines; (A2) `describes↔extraction`, the full form is `Extraction Q`; (A3) `elimPropVec`, `Rec.recVec` with its computation rule over `Vec Q k`; (A4) `Transfer.WithIota.definable : DefinableDescription` from `ι-name`, `ι-resp`, `ι-spec`, through `ParameterSyntax.formula` and `⊨-map`; `fromExtraction`; (A5) `describesFormula`, `describes-reading` (through `Renaming.Sat.⊨-rename`), `uniquely` in the shape `OrdinaryOperations` consumes |
| `IotaName.agda` (B) | 97 (78) | exit 0, 1 s wall (imports warm; imports A) | (B1) `membership : (w ∈ᴳ [E]) ≡ Θ w` from the truth lemma, the entry reading of `E` and the coverage of `W`; (B2) `solves : Unique P → ¬¬ Solves P → P [E]` (the `ι-spec` of A); (B3) `Compare.same : [E] ≡ [E']` for pointwise equal predicates, no side condition (the `ι-resp` of A) |

What the probes establish: the carrier side of the recommendation is complete at the abstract
level (A), and the ι-name's specification follows from three inputs that exist in the tree in
the stated form (B). What they do not establish: the ground-side construction of the three inputs
(`E` as a separation name with its entry reading, the truth-lemma instance for `θ`, the rank bound
`ρ*` and the coverage of `W`), which is the content of `Forcing.IotaName` and reuses `Definability`,
`FormulaCode`, `CollectionWitnesses`' formula patterns, `GroundHierarchy`, `OrdinalRanks`,
`OrdinaryOrdinals`, `Products`, `NameSeparations`, `Truth.forcing-truth` and `GenericExtensionality.
value-entry-reading`; and any timing. A2's refutation is a meta-argument about a classical host
with a generic and is verified by reading, not by Agda.

## 8. Owner decisions

| # | Decision | Recommendation |
| --- | --- | --- |
| 1 | Carrier: the plain set quotient `ValidName / ≈ᴳ` (`Cubical.HITs.SetQuotients`) behind the unchanged `GenericQuotient` facade, instead of the Scott subclass (design decision 4) and instead of keeping the HIT | **Accept.** The Scott carrier is refuted over any ground with a supplied generic; the HIT's ℓ-gluing served `nr` only |
| 2 | The extension's description principle: `DefinableDescription`, a theorem for V[G] (section 4), not `isSheaf (ℓ-suc ℓ) Carrier` | **Accept.** The full form is extraction for all host predicates and has no construction; no consumer needs it |
| 3 | The ordinary library's hypothesis on the extension path (155 modules): `describes : DefinableDescription 𝒮` instead of `isSheaf (ℓ-suc ℓ) S`; the full form kept where a host predicate is extracted or a decision lands in the ground | **Accept.** Weaker hypotheses, same proofs, argument sites unchanged |
| 4 | Names: `DefinableDescription` for the type; hypothesis name `describes` kept for the weak form; the full form's name in the few ground-side modules (`describesHost` proposed); `definableL` beside `describesL` | Owner's naming review; the research-tree names are placeholders |
| 5 | `Forcing.IotaName` as a new ground-side module (300 to 450 lines) in a wave R2b between R2 and R3a, with the gate of section 4 | **Accept** |
| 6 | `Forcing.SheafQuotient` retired (as decided) and `Forcing.ScottCarrier` not written; decision 75 and the R2 grep gate replaced by: no module outside `GenericQuotient` and `IotaName` mentions `[_]`, `eq/`, `recVec` or `ι-name` | **Accept** |
| 7 | `CheckForcing` and `NameMapConstruction` moved to the weak form through `checkAt`/`mappedAt` (so that only `InternalGenericRealization` and K11 keep the full form on the abstract side) | **Accept**, optional in R2b, otherwise R6 |
| 8 | The level-(ℓ+1) `Describes` of decision 70 becomes the definable `describesFormula`; `Forcing.Extraction.extracts` stays for the full form | **Accept** |

## 9. Files

- `DESIGN-EXTENSION.md` (this file).
- `probe/QuotientDescription.agda`, `probe/IotaName.agda`, `probe/check.sh`, `probe/run.sh`,
  `probe/runA.log`, `probe/runB.log`, `probe/Forcing/{Stable, AxiomSyntax, ParameterSyntax}.agda`
  (unchanged copies of `T`), interfaces beside them.
- `old/`: the 341 sources at `ff21a89c`; `sheafgraph.py`, `sheafgraph.txt`, `sheafreach.py`,
  `extreach.py`: the inventory tools and their output.
