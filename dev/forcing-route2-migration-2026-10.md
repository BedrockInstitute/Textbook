# Migrating the forcing tree onto the route-2 foundation: design

Date: 2026-10-13. Designer: a Fable 5.1 subagent, read-only on both worktrees. For the owner's
approval; nothing here is implemented.

**Owner decisions (2026-10-13).** Decisions 1 to 4 accepted; 5 retire `Forcing.SheafQuotient`;
6 to 12 as recommended; 13 and 14 (readability) added and accepted.

**Revision (owner, 2026-10-13).** Section 6 and decisions 4 and 14 are superseded by
`dev/forcing-route2-extension-2026-10.md`: the Scott-subclass carrier is impossible over a ground
with a supplied generic (lane A2's counterexample). The extension carrier is the set quotient
`ValidName / ≈ᴳ` behind the unchanged `GenericQuotient` facade; the extension's principle is
`DefinableDescription`, a theorem for V[G] by canonical ι-names (`Forcing.IotaName`, wave R2b);
modules on the extension path take that weaker hypothesis. The owner accepted all eight
recommendations of its section 8 (names of decision 4 are placeholders pending a naming review). Implementation (R0 onward) not yet started: the owner reads this design
first. The working directory with the census files and the probe is the coordinator's scratch
`route2-forcing/`.

Marks: **[C]** checked in Agda in this round (probe named) or read in the actual source at the
named revision; **[E]** estimate; **[L]** literature or an earlier round's record (the record is
named; its checks were made by that round, not re-run here).

Revisions: `W` = `research/forcing` at `e16e0d27` (merge of `research/resizing` `7bc0f015`);
old `src` = first parent `ff21a89c`, still present as the tree's interface copy
`W/_build/next-typecheck/src` (file set and `Base/ResizedLEM.lagda.md` identical to `HEAD^1`,
[C]); tree `W/research/forcing/active/next` (341 modules, 40,239 nonblank lines by my count of
`.agda` files, matching the recorded figure; cold 187.3 s against the old `src`, recorded
2026-10-12 in `dev/forcing-sheafification-assessment-2026-10.md`).

## 0. Summary and recommendation

1. **Reading.** Move the whole tree to the stable reading: structures
   `ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))`, semantics `stableTruth`, connectives `∧̃ ⇒̃ ¬̃ ∀̃`
   shared and `∨̄ ∃̄` for disjunction and existence, the forcing doctrine instantiated at a
   `stableLogic`. Do not mirror option C (strong doctrine, transfer by agreement): over an
   abstract ground the agreement lemma is exactly the hypothesis the stable reading makes
   unnecessary, and every `nr` of the tree is a decision on a truth value that the stable reading
   decides for free. The L instances then plug `L⊨ZFC ds Ω♯r : isZFCModel 𝒮̄ʟ` in directly,
   because `src` states it in the stable reading already [C].
2. **Assumptions.** `NullResizing` disappears from the tree. Every abstract theorem takes, in
   place of `(sheafS : isSheaf ℓ S) (nr : NullResizing ℓ)`, the one hypothesis
   `describes : isSheaf (ℓ-suc ℓ) S` (the ground's own description principle); concrete
   instances over L take `(ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)` and supply
   `describesL ds` in two lines from `src`'s `stableIsL`. The census of the 1,632 `nr` tokens
   (227 modules) finds no genuine gap: 64 `byCases♯`, 18 `stable♯`, 5 host-path `byCases`, the
   two density lemmas, `memReg`/`eqReg`, the realization and the forcing theorem are pure logic
   on stable truth values [C for the primitives, probe `StableGround.agda` P2]; the K11 host
   decisions become case analysis into a described type along any level-(ℓ+1) proposition
   [C, P3]; the K11 least-witness searches follow the `src` recipe under `ds` [E]. `Ω♯r` stays
   confined to the L instances.
3. **Ground interface.** `OrdinaryZFC` (point, reflect, realize, ZFC as internal sentences) is
   unchanged; the sheaf property moves one level up: `describes : isSheaf (ℓ-suc ℓ) S`, from
   which the tree derives `Extracts (stableTruth S)`, `isSheaf ℓ S` (lowering) and stable
   identity [C, P1, P4]. `FOL.ZFModel`'s new internal-hypothesis `Replacement` is the data form
   of the tree's `replacement` sentence; `StrongTheory.FromModel` reads it from the record, and
   `ExtensionModel` can emit `isZFModel` for the extension at about 40 lines when a consumer
   appears [E].
4. **Extension carrier.** Replace the HIT quotient `N /♯ ≈ᴳ` by the Scott subclass of the ground
   (round 6, F1). The quotient at test level ℓ has stable identity, so its description
   principle is exactly an extraction principle for the quotient [C, P6], and no structure of the
   quotient supplies that extraction without the ground's ranks (argued in section 6); adding a
   level-(ℓ+1) gluing constructor bumps the universe [L, round 3 `Regress.agda`]. The Scott
   subclass inherits the description principle by one application of `isSheafΣnull` [C, P5] and
   its ingredients (ranks, stages, trichotomy) already exist in the ordinary library and geology
   (`Forcing.OrdinalRanks`, `Geology.GroundHierarchy`, `Forcing.OrdinaryOrdinals`) [C by reading].
   Estimated cost 250 to 350 new lines; the HIT module is retired or kept as a `src` candidate.
5. **Waves.** Eight waves (R0 to R7), in dependency order, one implementer each, coordinator
   verification, gates at 1.15x the per-module baseline measured in R0 (no baseline exists on
   disk), the acceptance switch last. Expected: lines +100 to +400 (40.3 to 40.7 k) [E, 65 %];
   cold time within ±10 % of 187 s [E, 55 %], the uncertainty being the conversion cost of `¬¬♯`
   bodies against the HIT's constructor heads.

## 1. What changed in `src` (verified against `W/src`)

| Claim of the resizing session | Verified | Notes |
| --- | --- | --- |
| Milestones assume `(ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)`; `NullResizing` a parameter nowhere | [C] | `L.Model`: `module _ (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)` gives `agree`, `liftL`, `L⊨ZF`, `L⊨ZFC`; `L.GCH.Theorem {ℓ} ds Ω♯r`; `NullResizing` occurs in `Base.Resizing` and `V.Description.NullResizing→Description` only |
| `Description ℓ = isSheaf (ℓ-suc ℓ) V♯` in `V.Description`; `Description→StableResizing` | [C] | also `describe : Description ℓ → Extracts (stableTruth V♯)`, `stable-small`, `module LeastOrdinal (Ω♯r)` with `describeLeastOrd` |
| Model truth values stable (`stableTruth`, `Ω♯ (ℓ-suc ℓ)`); L internal chapters strong (`sheafTruth`, `Ω♯⁺ ℓ`); `L.Model` transfers by `agree`/`agreeΔ₀` | [C] | `𝒮̄ʟ : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))`, `𝒮̃ʟ : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)` in `L.Constructible`; `L⊨ZFC : isZFCModel` of `FOL.ZFModel 𝒮̄ʟ stableTruth` |
| Marks `∨̃/∨̄`, `∃̃/∃̄`, `⊨̃/⊨̄`, `⟦_⟧̃/⟦_⟧̄`, `𝒮̃ᵥ/𝒮̄ᵥ`, `𝒮̃ʟ/𝒮̄ʟ`; `∧̃ ⇒̃ ¬̃ ∀̃` shared; `¬¬♯` the same-level reflector | [C] | `_∨̄_`, `∃̄[]-syntax`, `¬¬♯`, `classical`, `Stable≡`, `Extraction`, `sheaf→extraction`, `isSheaf↔Extraction` in `Base.InternalClassical`; `Connectives {ℓ₀} {ℓ}` keeps two levels; `Ω♯⁺`, `Ω♯⁺≡`, `recΩ` restored (TASKS 21.4) |
| Renames `Base.InternalLEM → Base.InternalClassical`; `Base.ResizedLEM` dissolved; `L.Ordinal → V.Ordinal`, `L.Ordinal.Linear → V.Ordinal.Linear`, `L.Rank → V.Rank`; `describeLeastOrd` in `V.Description.LeastOrdinal` | [C] | `git diff --name-status -M HEAD^1 HEAD -- src/`: 5 removed, 5 added, 127 files changed (+16,701/−10,680); 123 modules before and after |
| `FOL.ZFModel` takes a family of truth-value objects; Replacement has an internal hypothesis and a data conclusion | [C] | `module FOL.ZFModel {ℓ} {Ω} (𝒮 : ZFStructure (ℓ-suc ℓ) Ω) (𝒯 : (X : Type (ℓ-suc ℓ)) → TruthValues X Ω (ℓ-suc ℓ))`; `Replacement = (a) (φ : Formula S 2) → ⟨ ∀[x] (x ∈ˢ a) ⇒ ∃!ˢ (λ y → (y ∷ x ∷ []) ⊨ φ) ⟩ → isContr (SetOf (λ y → ∃[x] (x ∈ˢ a) ∧ …))`; `replacement-from-data : Extracts (𝒯 S) → (≈ reflects) → data form → Replacement`; `ZFLift`/`BasicLift` no longer indexed by the base record; `isZF₀Model` lost `hasSeparation₀`, `hasReplacement`; `ZFLift` gained `hasReplacement` |

Additional facts the design relies on [C]:

- `isSheafL : isSheaf ℓ (Σ V♯ isL)` is unchanged (still the level-ℓ sheaf property).
  `L.Model` derives, privately, `extractsL : Extracts (stableTruth S)` from `isSheafL` and
  `stable∃L ds`; `L.Stage` exports `stableIsL : Description ℓ → (x) → ¬¬ isL x → isL x`
  (module `_ (ds : Description ℓ)`), used by `L.Axioms.Power` through `stable-small ds`.
- `L.WellOrder.Base` has no `Least`; it has `leastExistsBy`, `leastExists` (taking a strong
  decision hypothesis `∥ Q ⊎ ¬ Q ∥♯[ ℓ ]`) and `extractLeast : isSet A → isSheaf ℓ A → …`.
  The L chapters obtain least elements under `ds` by `L.Choice.FiniteStageOrders.leastExistsˢ`
  (small copies of the predicate from `stable-small ds`) followed by `extractLeast`
  (`L.Choice.Transversal:353`, `L.GCH.SkolemHull:240`, `L.GCH.Assembly:356`).
- `Base.DoubleNegationSheaf` keeps `caseSheaf`/`caseSheaf-yes`/`caseSheaf-no` for any test level
  `ℓ₀`, `isSheafΣnull`, `isSheafFrom`, `extract`; `Base.Resizing` has `liftHProp`, `lowerNull`.
- `stableTruth`'s `isClassical` is `classical` (free); `Extracts` matches `Extraction` up to
  spelling; `FOL.ZFStructure.Pullback` takes two truth-value objects and an `Agree`.

## 2. API delta (question 1)

Method: every `import` statement of the 341 modules was parsed (`api_delta.py`, output
`api-delta.tsv`, `imports.json` in this directory); each imported name was looked up as a
definition in the new `src` module and, through `open import … public`, its re-exports, then in
the old `src` (`git show HEAD^1:…`). 41 `src` modules are imported; 193 distinct (module, name)
pairs occur in `using`/`renaming` lists or as qualified uses. False positives of the lookup
(constructors of `FOL.Syntax`, the HIT `V♯`, `∥_∥♯[_]`, Cubical re-exports of `Base.Prelude`) were
discounted by reading.

### 2.1 Modules and names that vanished or moved

| Old import | Files | New home or replacement |
| --- | ---: | --- |
| `Base.ResizedLEM` (`module Classical`: `excluded-middle`, `byCases`) | 6 | none; the stable reading needs no decision principle. Successors in a new tree module `Forcing.Stable` (section 4.2): `stable = null→stable`, `byCases`, `byCases≡`, `rec¬¬`, `map¬¬`, `bind¬¬`, `∣_∣¬¬` [C, P2] |
| `Base.InternalLEM.null→stableˢ` | 1 | `Base.InternalClassical.null→stableˢ` (same statement) |
| `L.Constructible.𝒮ʟ` | 16 | `𝒮̄ʟ` (stable reading; the structure `L⊨ZFC` is stated over). `𝒮̃ʟ` only if a strong-form fact is read from an L chapter |
| `L.Constructible._⊨_` | 4 | `_⊨̄_` (the strong `_⊨̃_` where an L chapter's fact is consumed, then `agree ds Ω♯r` transfers) |
| `L.Constructible.{IsOrd, IsOrdₚ, nullIsOrd, isTransV}` | 4, 1, 1, 1 | `V.Ordinal {ℓ} Ω♯r` |
| `L.Ordinal.{#∈ω, ∈#-elim, mem-ord, ω-ord}` | 1 each | `V.Ordinal {ℓ} Ω♯r` |
| `L.Ordinal.Linear.{Tri, ord-tri}` | 1, 2 | `V.Ordinal.Linear {ℓ} Ω♯r` |
| `L.WellOrder.Base.Least nr` (`leastOf`) | 1 (`K11.LWitness`) | `L.Choice.FiniteStageOrders.leastExistsˢ (orderAt α oα) … (λ x → stable-small ds …)` then `L.WellOrder.Base.extractLeast` with `isSheafΣnull isSheafV♯ …`; consumes `ds` (instance) [E, recipe read in `L.Choice.Transversal`] |
| `V.Hierarchy.𝒮ᵥ` | 7 | `V.Description.𝒮̄ᵥ` (stable) or `V.Hierarchy.𝒮̃ᵥ` (strong) |
| `L.ExistentialReflection {ℓ} nr Ω♯r` | 2 | `{ℓ} ds Ω♯r`; exports used (`SatEx`, `Single`, `indexEnv`, `pickStage`, `pickStage-ord`, `pickWitness`) exist |
| `L.Model.{L⊨ZF, L⊨ZFC} nr Ω♯r` | 2 | `ds Ω♯r`, now records of `FOL.ZFModel 𝒮̄ʟ stableTruth` |
| `L.GCH.Theorem.L⊨GCH nr Ω♯r`, `L.InjectionComposition nr Ω♯r` | 1, 1 | `ds Ω♯r` |

Every other imported L/V name (`Lset`, `Lset-trans`, `Lset-mono`, `Lset→isL`, `L≡`, `isL`,
`isL-trans`, `isSheafL`, `nullIsL`, `LsetS`, `extensionalL`, `foundationL`, `∅ʟ`, `ωʟ`, `ω-specL`,
`numeralL*`, `pairʟ*`, `InjCode`, `InjL`, `IsCardinalL`, `SuccCardL`, `_↪_`, `Mem`, `orderAt`,
`injAt*`, `stage*`, `Relation`, `GCHStatement`, `IsLeast`, `leastExists`, `natOrder`, the
`V.Constructions`, `V.Coding`, `V.Presentation`, `V.Collapse`, `V.Hierarchy` names and
`Base.SheafAccessibility.Sheafified`) still exists with its old name [C, table]. Their module
parameters are unchanged except where listed above.

### 2.2 Structural changes that touch almost every module

| Change in `src` | Tree occurrences (files) | Port rule |
| --- | --- | --- |
| `FOL.ZFModel 𝒮` now `FOL.ZFModel 𝒮 𝒯` | 207 import lines (202 files) | `FOL.ZFModel 𝒮 stableTruth` |
| `FOL.Semantics 𝒮 (sheafTruth _)` | 249 (228) | `(stableTruth _)` |
| `ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)` | 323 (310) | `ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))` |
| `open Connectives {ℓ} {ℓ-suc ℓ}` | 308 (307) | `open Connectives {ℓ-suc ℓ} {ℓ-suc ℓ} using ( ⊤̃; ⊥̃; _∧̃_; _⇒̃_; ¬̃_; ∀̃… )` plus `open import Base.InternalClassical using ( _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯ )` |
| `Ω♯⁺ ℓ`, `Ω♯⁺≡` | 2,025 (318), 645 (168) | `Ω♯ (ℓ-suc ℓ)`, `Ω♯≡` (same level `Type (ℓ-suc (ℓ-suc ℓ))`, so no record or telescope level changes) |
| `∃̃`, `∨̃` | 1,158 (225), 422 (138) | `∃̄`, `∨̄` |
| `∥ X ∥♯[ ℓ ]`, `∥ X ∥♯ₚ[ ℓ ]`, `∣ x ∣♯`, `recΩ`, `map♯`, `bind♯`, `absurd♯`, `rec♯` | 82 (30), 56 (20), 1,484 (204), 1,806 (203), 879 (176), 16 (4), 26 (4), 76 (27) | `⟨ ¬¬♯ X ⟩♯` (or `¬¬♯ X` as a truth value), `∣ x ∣¬¬`, `rec¬¬`, `map¬¬`, `bind¬¬`, `absurd¬¬` from `Forcing.Stable`; a strong form is kept only where `src` supplies it (`Sheafified` foundation, `isSheafL`), then `strong→weak = ∥∥♯→¬¬` |
| `sheafS : isSheaf ℓ S` hypotheses and the arguments `sheafS nr` | 247 (177), 371 (132) | `describes : isSheaf (ℓ-suc ℓ) S`; the `nr` argument disappears; `extract sheafS …` becomes `extracts` of `Forcing.Extraction` (section 5) |
| `nr : NullResizing ℓ` parameters and uses | 1,632 tokens (227 files); 277 binders (199 files, 27 at the top of a file) | deleted; replacements in section 3 |
| `Base.ResizedLEM.Classical`, `Forcing.ClassicalSheaf` (46 direct importers) | 6, 46 | `Forcing.Stable` (no parameter) |

Affected modules: 341 of 341 (every module imports `Base.Prelude` and 310 declare a structure
over `Ω♯⁺ ℓ`; the 31 that do not still open `Connectives` or import a changed facade). The
change is a reading change applied by one codemod plus the decisions of section 4, not 341
hand ports: the previous campaign's `codemod1.py`/`readfix.py` pattern (Track A tools) applies.

## 3. Assumptions: census and ledger (question 2)

Counts are over the 341 `.agda` files of the tree [C, `grep`]: 227 modules mention `nr`
(the brief's "about 200"); 199 bind `nr : NullResizing` somewhere; **27** bind it at the top of
the file (the brief says 21; the list is in `nr-top.txt`: `Forcing.{BooleanDensity,
BooleanPredicateClauses, ClassicalSheaf, OneCondition}`, `Geology.LCohenGround`, `K10.{LCollection,
LOrdinaryZFC}`, 12 K11 modules, 5 K14, 4 K15); 172 bind it in an inner `module` telescope.

| Pattern | Occurrences | What it does today | In the stable reading | Status |
| --- | ---: | --- | --- | --- |
| `byCases♯ nr Q Z f g` (`Forcing.ClassicalSheaf`) | 64 (36 files) | decision on `Q : Ω♯⁺ ℓ` into a null target `Z` | `byCases Q Z f g = stable Z (λ nz → nz (g (λ q → nz (f q))))`: pure logic, no principle | free [C, P2] |
| `stable♯ nr Q nn` | 18 (12 files) | ¬¬-stability of `Q : Ω♯⁺ ℓ` | `null→stable Q nn` | free [C, P2] |
| `byCases≡ setY sY Q` | 4 (2 files) | decision into a path of a sheaf | `byCases≡ (stable≡ Y)`; the targets are the ground and `Pt B`, which have stable identity from `reflect`/`realize` | free [C, P2, P4] |
| `Classical.byCases nr ((u ≡ ⊥ᴮ) , isSetPt …)` (host paths in `Pt B`) | 5 (`BooleanDensity:94`, `BooleanPredicateClauses:46,76`, `Compatibility.CompletionCertificate:374,525`) | decision on a path between ground elements | the path is stable (`stable≡` of the ground, `Σ≡Prop`), so `byCases≡` | free [C, P4] |
| `Completion.WithClassical nr` (`compatibility-reading`, `principal-dense`, `regularize-dense`) | 4 modules | density arguments in the regular-open completion | all conclusions are stable truth values | free [E, same pattern] |
| `FormulaInference.{existential,disjunction}-density nr` | 8 + 3 | ¬¬-closure of a positive `∃̃`/`∨̃` | `∃̄`, `∨̄` are ¬¬-closed by definition | free [L, round 2 `StableForcingTruth` B1] |
| `Truth.AtOrder nr` (`memReg`, `eqReg`) | 2 definitions, every `Truth`/`ExtensionModel`/`Values` telescope | regularity of the atoms needs stability of `Ω♯⁺` | `stable` | free [C, P2] |
| `Doctrine.Realize.WithResizing nr` (`stable`, `reg`, `NegOr→∨̃`, `∃-obligation`, `Sem.boolean (excluded-middle nr)`) | 1 module | realization of the one-condition doctrine in sheaf semantics | `stableLogic`, `null→stable`, `Sem.boolean classical` | free [C, P7 for the logic; L, round 2 B3] |
| `Doctrine.Quotient.AtGeneric.Into.forcing-theorem nr h` | 1 | the forcing theorem | atom-free | free [L, round 2 B4] |
| `Point.FromGeneric separate nr U generic` (`Definability…AtGeneric nr`: `generic-pick`, `generic-decide`, `Compatible`, …) | 1 + 7 | negative genericity from a generic filter | decisions on stable values | free [E, same pattern] |
| `Values.Boolean.AtAlgebra nr`, `UltrafilterPoint.AtAlgebra … nr` (`sup-dense`), `BooleanMixing`, `FormulaFullnessConstruction`, `OrdinaryQuotient … nr` | 5 modules and their `AtAlgebra` consumers | Boolean-value laws, principal sieves, fullness | decisions on stable values; `decides : (b) → ⟨ U b ∨̄ U (¬ᴮ b) ⟩♯` | free [E] |
| `Foundation.WithInduction induction nr`, `EntryInduction…entry-minimum nr` | 2 | the foundation sentence and entry minima from ∈-induction | induction into stable (hence null) predicates proves the ¬¬ statements | free [E, standard] |
| `isSheafL nr`, `Ground.sheafS nr`, `Extension.sheafQ nr`, `Reflection.Truth.sheafQ nr`, `sheafT nr`, `target-sheaf nr` | 20 + 13 + 13 + 11 + 5 + … (the 371 `sheafS nr` pairs) | the pair of arguments `(sheafS) (nr)` of a `FromZFC`/`WithOperations` telescope | one argument `describes` | parameter change, no logic |
| `K11.LWitness` (`Least nr`), `K11.LSkolemHull.choose` (`caseSheaf` along an `nr` small copy), `K11.LCountableTransitive`, `K10.LCollection`, K14/K15 (`L⊨ZFC nr Ω♯r`, `isSheafL`) | 27 top-level modules | L instances | `ds Ω♯r`; least witnesses by the `src` recipe (`leastExistsˢ`, `stable-small ds`, `extractLeast`); `choose` by `caseSheaf P describesL` along the stable truth value itself (no small copy) | instance, consumes `ds` [E; P3 for the decision] |
| `K11.CountablePoset 𝒮 sheafS nr …` (`caseSheaf` along `nr` small copies; `leastExists natOrder (λ Q → byCases …)`; `step` sealed) | 1 module (abstract countable ground) | choice of conditions along decisions; least index in ℕ | decisions along the level-(ℓ+1) proposition into `S` with `describes` [C, P3]; the least index exists in ¬¬ form by induction on ℕ (its predicate `IsLeast` is a stable conjunction), and only the condition at that index is extracted, as a uniquely described element of `S` [E, 30 to 60 lines of rework] | rework, not a gap |
| `Compatibility.ForcingNotion.no-host-generic nr` | 1 | `byCases♯ nr (a ∈ᴾ G)` on an `Ω♯⁺`-valued notion (decision 33) | `byCases` | free [C, P2] |
| `K15.OmegaCardinal.Internal nr`, `InjectionComparison nr`, `LOmegaContinuum nr` | 3 | decisions and `L⊨ZF nr Ω♯r` | `ds` | instance |
| Geology (`GroundDefinability`, `CohenGround`, … 28 modules, `nr` through `FromZFC … nr`) | 28 | decisions and the ordinary library in V[G] | free; V[G]'s description principle from the carrier (section 6) | free [E] |

**Ledger after the port.** Abstract forcing and geology theorems take no global principle: their
only hypotheses are on the supplied ground (`model : OrdinaryZFC`, `describes : isSheaf (ℓ-suc ℓ) S`,
and the usual structural data), and `Ω♯r` is consumed nowhere outside the L instances (it is
consumed nowhere in the abstract part today either, decision 5 of the assessment, [C, grep: 24
files import `Ω♯Resizing`, all K10/K11/K14/K15 and `Geology.LCohenGround`]). Concrete instances
over L take `(ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)`. The target ledger holds. **Exceptions:
none found.** Items that are rework rather than gaps: `K11.CountablePoset` (above), and any site
where a strong truncation was *produced* from a decision and consumed by `extract` (the codemod
turns both ends weak; `extract sheafS` sites become `extracts`, 21 occurrences in 10 files [C,
grep]). A residual risk [E, 10 %]: a decision whose target is a *data* type rather than a truth
value (the previous port already removed those, decisions 17, 34, 36; `Dec` occurs 0 times [C]).

## 4. The truth reading of the forcing doctrine (question 3)

### 4.1 Decision: the stable reading throughout

The two candidates:

- **Mirror option C**: doctrine and ordinary library stay in `Ω♯⁺ ℓ` with `sheafTruth`; the
  final model theorems are transferred to the stable reading by an agreement lemma. The transfer
  needs, over the ground, "every sheaf existential with stable body is stable"; over L this is
  `stable∃L ds` (least stages), over an abstract `OrdinaryZFC` ground it is a new hypothesis
  that is not a property of the ground's sets but of the host's propositions, exactly the shape
  `NullResizing` had. The 64 `byCases♯ nr` and 18 `stable♯ nr` would each need a small copy or
  this hypothesis. And the L instance would have to transfer `L⊨ZFC` back to `𝒮̃ʟ`, which `src`
  does not export (the strong-form records are assembled only in the stable reading [C,
  `L.Model`]).
- **Stable reading**: `Ω♯ (ℓ-suc ℓ)` everywhere in the tree. Classical logic on the model's truth
  values is free (`classical`, `null→stable`); the D3 doctrine is generic over a `NegLogic` and
  instantiates at `stableLogic` with the same text [C, P7; L, round 2: "D3 doctrine reused
  byte-identically", truth lemma for all formulas with no atom]; `L⊨ZFC ds Ω♯r : isZFCModel 𝒮̄ʟ`
  is already in this reading. The cost moves entirely to extraction, which the ground hypothesis
  of section 5 pays.

Adopt the stable reading. Keep a strong form only where `src` supplies one and the tree consumes
it as data (`isSheafL`, `Sheafified` accessibility, the `src` L lemmas read through `agree`).

### 4.2 Consequences by layer

- **`Forcing.Stable`** (new, atom-free, about 60 lines, a `src` candidate; also the single
  connective facade of decision 13): `stable`, `byCases`,
  `byCases≡`, `rec¬¬`, `map¬¬`, `bind¬¬`, `∣_∣¬¬`, `absurd¬¬`, `strong→weak`, `lowerSheaf`
  [C, P1, P2]. Replaces `Forcing.ClassicalSheaf` (23 lines).
- **`Forcing.Extraction 𝒮`**: `rec≡`, `null≡` keep their shape (stable identity of the ground);
  `uniquely` takes `describes` and a `¬¬`-existing set, and goes through the level-(ℓ+1)
  description `Describes Q b = ∀̃ x. (x ∈ b ⇒̃ Q x) ∧̃ (Q x ⇒̃ x ∈ b)` because `IsSetOf Q b` itself
  lives at level ℓ+2 [C, P4]. Consumers (`OrdinaryOperations.FromTheory`, `Choice.WithEquality`,
  `CheckForcing`, `NameMapConstruction`, `OrdinalMaximum`, `MinimalSelection`: decisions 5, 15,
  16, 21) change only the hypothesis name and level.
- **`Forcing.Doctrine.Realize`**: `sheafLogic` becomes `stableLogic` [C, P7]; `WithResizing nr`
  becomes `Realization` with `stable = null→stable`, `NegOr→∨̄`, `Sem.boolean classical` [L,
  round 2 B3]. `Doctrine.{Frame, Regular, Generic}` unchanged [C, headers: generic over `NegLogic`].
- **`Forcing.Doctrine.Quotient`**: `AtFilter` keeps `_≈ᴳ_`, `_∈ᴳ_`, `Congruence`, `R.𝒩` and
  `WithConstants.classes`; the carrier `Q`, `𝒬` and `membership` leave for the ground facade
  (section 6); `Into 𝒮 ι𝒮 (h : StrongHom)` drops `nr`.
- **`Forcing.Surjective`**: `g-onto : (y) → ⟨ ¬¬♯ (Σ x. g x ≡ y) ⟩♯`; `∃-commutes`/`∀-commutes`
  go through `rec¬¬`/`map¬¬` into stable targets [L, round 2 B4].
- **`Forcing.Truth`**: `AtOrder` loses `nr`; `memReg`/`eqReg` by `stable`; `AtMeets`:
  `lift-environment`, `lift-formula`, `literal-truth` in `¬¬` form; `gt-truth` by `stable`;
  `forcing-truth`/`canonical-truth` keep their statements; `Into.forcing-theorem` without `nr`.
- **`Forcing.Generic`**: `Truth U P = ∃̄[ p ] U p ∧̃ P p` (equal to `Gt`, [L, round 2 B1]).
- **`Forcing.Point`**: `Meets.decide` ends in `∨̄`; `FromGeneric` loses `nr`.
- **Values layer** (`Values`, `Values.Ground`, `Values.Boolean`, `ValueLaws`): generic over the
  doctrine; `AtAlgebra nr` loses `nr`; statements unchanged except `∨̃`/`∃̃` marks.
- **`OrdinaryQuotient`** (K13): `WithOperations … describes wellOrders` (no `nr`);
  `AtUltrafilter U filter decides` with `decides` in `∨̄`; `fullness` hypothesis in `¬¬`;
  `boolean-model-truth`, `literal-truth`, `modelsZFC`, `ordinaryZFC`, `GT-⊤`, `sheafQ` keep names;
  `sheafQ : isSheaf (ℓ-suc ℓ) Carrier` (section 6).
- **`ExtensionModel`**: `AtOrder` loses `nr`; `AtMeets`'s `OrdinaryOperations.FromTheory
  structure … modelsZF describesQ`; `WithChoice` as today.
- **¬CH routes.** R1 (semantic at a generic point): `CohenFamily.row-injective` by `byCases`,
  `CCCSetCover` through `Definability…AtGeneric` without `nr`; statements unchanged. R2
  (Boolean-valued validity): `CohenBooleanNotCH.valid`, `CohenBooleanValues.not-continuum-top`,
  `CohenOrdinaryNotCH` unchanged in statement; `K14.LCohenModel.not-continuum : NotContinuum =
  ⟨ Continuum structure ⇒̃ ⊥̃ ⟩♯` keeps its text in `Ω♯ (ℓ-suc ℓ)`; `K15.SemanticIndependence`'s
  `OrdinaryModel.structure : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))`, `satisfies` spelled with
  `stableTruth (ZFStructure.S structure)`; `constructible.zfc = K15.LContinuum.ground ds Ω♯r`
  from `L⊨ZFC ds Ω♯r` without any transfer. Both routes stay (architecture decision 4).
- **Acceptance record** (`dev/forcing-acceptance/acceptance.json`, 37 requirements, 341 sources):
  requirement ids and witness names are unchanged; `final_instance.parameters` becomes
  `["ds : Description ℓ", "Ω♯r : Ω♯Resizing ℓ"]` and `host` names the description principle;
  witness statements change by the branch-wide substitutions (`∥ … ∥♯[ ℓ ]` to `¬¬`, `isSheaf ℓ`
  to `isSheaf (ℓ-suc ℓ)`, `∨̃/∃̃` to `∨̄/∃̄`, `nr` gone); `acceptance.py verify` adds
  `NullResizing`, `Base.ResizedLEM`, `Base.InternalLEM` and `sheafTruth` to the forbidden
  constructs after the switch; the gate is re-recorded. Only line 10 of the file mentions `nr`
  [C, grep].

## 5. The ground interface (question 4)

**Form.** `(model : OrdinaryZFC) (describes : isSheaf (ℓ-suc ℓ) S)` replaces
`(model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ)` in every `FromZFC`, and
`(describes : isSheaf (ℓ-suc ℓ) S)` replaces `(sheafS : isSheaf ℓ S)` in every `WithOperations`
(decisions 15, 21). `OrdinaryZFC` itself (point, `equality-reflects`, `equality-realizes`,
`axioms : ModelsZFC`) is unchanged; the sheaf property stays a hypothesis, never a field (decision
5 of the port). Name: `describes`, by analogy with `ds : Description ℓ`.

**What it yields** [C, probe `StableGround.agda`, module `Ground`]:

| Derived | From | Used by |
| --- | --- | --- |
| `extracts : Extracts (stableTruth S)` | `sheaf→extraction S describes` | `uniquely`, `OrdinaryNaturals.hasNaturals`, `checkWitness`, `OrdinalMaximum.witness`, `replacement-from-data` |
| `sheafS : isSheaf ℓ S` | `lowerSheaf describes` (P1) | every present `caseSheaf`/`glueSheaf`/`sepSheaf` site along level-ℓ propositions (`K11.NatCoding`, `isSheafΣnull isSheafV♯ …`) |
| `stable≡ : Stable≡ S` | `reflect`, `realize`, `stable (x ≈ˢ y)` | `rec≡`, `null≡`, `byCases≡`, paths in `Pt B` |
| `decide : (P : hProp (ℓ-suc ℓ)) → (P → S) → (¬ P → S) → S` with `decide-yes/no` | `caseSheaf P describes` (P3) | the K11 host decisions, without small copies |
| `isSheaf (ℓ-suc ℓ)` of every stable subclass (`ValidName B`, the Scott carrier, names over it) | `isSheafΣnull describes` (P5) | section 6 |

Why `isSheaf (ℓ-suc ℓ) S` and not `Extracts (stableTruth S)`: for a set with stable identity the
two are equivalent (`isSheaf↔Extraction`, [C]), the ground has stable identity, and the sheaf
form gives the gluing used by `decide` and `isSheafΣnull` directly. It is also the form of
`Description` itself, so the L instance is the instance `describesL`.

**The L instance** [C by reading, two lines]:
`describesL ds = isSheafΣnull ds (isL) (λ x → stable→null (ℓ-suc ℓ) (isL x) (stableIsL ds x))`
with `stableIsL` from `L.Stage` and `ds : Description ℓ = isSheaf (ℓ-suc ℓ) V♯`. (`L.Model`'s
private `extractsL` is the extraction form of the same fact; nothing from `src` needs exporting.)
`K10.LOrdinaryZFC ds Ω♯r` then passes `(L⊨ZFC ds Ω♯r)` and `describesL ds` where it passes
`(L⊨ZFC nr Ω♯r)`, `nr` and `isSheafL` today.

**Relation to `FOL.ZFModel`.** The tree's `OrdinaryZFC` is ZFC as internal sentences
(`ModelsZFC = (axiom : ZFCAxiom) → ⟨ [] ⊨ zfcSentence axiom ⟩♯`), the record `isZFCModel` is the
data form. Bridges:

- Record to sentences: `Forcing.StrongTheory.FromModel strong reflect realize collection`
  (today also `nr`). The tree's replacement sentence is `Functional φ γ ⇒̃ ∀ a ∃ b ∀ y (y ∈ b ⇔
  Image φ γ a y)` (uniqueness only, image of a partial function) and is currently derived from
  `collect : HasCollection` plus separation [C, `Forcing.OrdinaryTheory.FromOperations.replacement`].
  With the new `isZFModel.hasReplacement` (hypothesis `∀ x ∈ a. ∃!ˢ y. φ`, conclusion
  `isContr (SetOf image)`), the replacement sentence follows from the record after separating
  the domain `{x ∈ a | ∃ y. φ}` (about 25 lines), so `FromModel` no longer needs `collection`
  for replacement. The collection *sentence* of `ModelsZF` still needs `HasCollection`
  (`K10.LCollection`, from `L.ExistentialReflection ds Ω♯r`), as today.
- Sentences to record: `OrdinaryOperations.FromTheory 𝒮 reflect models describes` gives the
  operations as data; `replacement-from-data extracts reflect` gives `Replacement`; numerals,
  `ω` and `Foundation = Sheafified.WellFounded♯ _∈ᵗ_ ℓ` (unchanged, about the type `_∈ᵗ_`
  [C]) come from `OrdinaryNaturals` and the membership induction `ExtensionModel` already
  derives. So `ExtensionModel` can emit `isZFModel` for the extension (decision 37 left it out
  for lack of a consumer): about 40 lines, optional [E].

## 6. The extension carrier (question 5)

**Today.** `Carrier = ValidName /♯ ≈ᴳ`, the HIT `_/♯_` of `Forcing.SheafQuotient` with gluing
along `hProp ℓ`; `sheafQ : isSheaf ℓ Carrier` (`isSheaf/♯`); `representative` in `∥ … ∥♯[ ℓ ]`;
63 occurrences of `/♯` in 4 files, 5 direct importers [C].

**What the stable reading needs.** The ordinary library at the extension (`GroundEmbedding.FromZFC
… Extension.sheafQ`, `K11.LGeneric`'s 14 applications, `OrdinaryQuotient.AtUltrafilter`,
geology's `Reflection.Truth.sheafQ`: the 29 `sheafQ nr` pairs [C]) consumes the extension's
`describes`, i.e. `isSheaf (ℓ-suc ℓ) Carrier`. K14/K15 alone would not need it (their ¬CH
statement is an internal sentence transferred by GT-⊤ and `inhabitant` is a constructed point),
but K10's cardinal preservation, K11 and geology run the ordinary library in V[G].

**The quotient cannot supply it** [C for the first two steps, argument for the third]:

1. `Stable≡ (A /♯ R)` holds for a stable relation `R` [C, P6, `stable≡Q`: 8 lines through
   `elimNull/♯`, `sep` and `effective`].
2. Hence `isSheaf (ℓ-suc ℓ) (A /♯ R) ⟺ Extraction (A /♯ R)` [C, P6, `describes↔extraction`]:
   the missing lemma is exactly "a ¬¬-uniquely described class has a representative as data".
3. Pulling a unique `φ` back along `[_]` gives a predicate on names whose solutions form a whole
   `≈ᴳ`-class, so `Extraction N` does not apply; a canonical member of the class needs a
   selection (minimal rank: Scott's trick, or a global well-order, which an abstract ZFC ground
   lacks); and the step back from a Scott set `s₀ : S` to an element of `A /♯ R` must glue along
   the level-(ℓ+1) proposition "some name of `s₀` represents the class", which an ℓ-sheaf cannot
   do. Adding that gluing constructor to the HIT puts it at level ℓ+2 [L, round 3 `Regress.agda`,
   expected universe error]. So the lemma is not short; it is unavailable without changing the
   carrier.

**The Scott subclass** (round 6, F1) [L, `ScottGround.agda` G1 to G3, 232 lines, checked by that
round; C here for the inheritance step]: `Carrier = Σ[ s ∶ S ] ⟨ IsScott s ⟩♯` with
`IsScott s = ∃̄[ x ∶ ValidName ] (scott x ≈ˢ s)`, `value = cls`, membership pulled back along
`cls`, `value-equality` from `related`/`effective`, `representative` in `¬¬` form, and
`describesQ = isSheafΣnull describes (IsScott) (stability)` [C, P5], names over it again described
[C, P5 `Next`]. The forcing theorem is unaffected: `Doctrine.Quotient.AtGeneric.Into` already
takes any target structure with a strong homomorphism from names, and `cls` is one.

**Ingredients and cost.** Scott's trick over an abstract ground needs: ranks of ground sets as
ordinals, ∈-trichotomy of ordinals, a stage set containing every set of a given rank,
separation by stable predicates, ∈-induction and extraction. The tree has them:
`Forcing.OrdinalRanks` (rank graphs on transitive hulls, `CompleteGraph`, `exists`, `rank-drop`,
`entry-drop`; 218 lines), `Forcing.OrdinaryOrdinals` (trichotomy, 275 lines),
`Geology.GroundHierarchy` (the cumulative hierarchy by definable recursion: `cumulative-operator`,
`OnOrdinal θ … Stages`; 354 lines), `TransitiveHull`, `BoundedRecursion` [C by reading of headers
and exports]. `GroundHierarchy` moves to `Forcing.` (M-17) since the carrier is below geology.
New module `Forcing.ScottCarrier 𝒮` (abstract over ranks, stages, trichotomy supplied by those
modules): 250 to 350 lines, 1 to 3 s [E, from the probe's 232 lines and the tree's usual
instantiation overhead]; the rank function as data from `CompleteGraph`'s `exists` and `extracts`
costs about 40 of those lines [E]. `Forcing.SheafQuotient` (125 lines) then has no consumer:
retire it (M-14) or keep it as the `src` candidate it was declared to be (assessment decision 4);
owner decision 5 below.

**Alternative considered and rejected.** Keeping the HIT and adding "the extension is described"
as a hypothesis of every V[G] theorem: it is not a property of the supplied ground, so it
breaks the ledger target.

## 7. Probe results

One probe, `probe/StableGround.agda` (211 lines, 165 nonblank), checked against the copy of
`W/src` under `D/src` plus the two tree modules it imports copied under `D/probe/Forcing/`
(`Doctrine/Frame.agda`, `SheafQuotient.agda`, unchanged). Runner `probe/check.sh` (pinned
`W/_build/outcrop-agda/bin/outcrop-agda`, `--no-libraries --safe --cubical --guardedness
--no-import-sorts -WnoUnsupportedIndexedMatch`, `AGDA_DIR=W/_build/agda-home`,
`GHCRTS="-A64m -I0 -M8g"`, `timeout 600`, cubical from `W/_build/dependencies/cubical-0.9`
read-only, one Agda process, no other Agda process on the machine before each run; interfaces
written under `D/src/_build` and `D/probe/_build` only).

| Run | Result |
| --- | --- |
| cold, with `Base.{Prelude, DoubleNegationSheaf, InternalClassical, Resizing}`, `FOL.{Syntax, Hyperdoctrine, ZFStructure}` | exit 0, 5 s wall |
| the probe alone (its interface removed, imports warm) | exit 0, 1 s wall |

No postulates, holes, pragmas or `trustMe` (`grep` exit 1 on the forbidden patterns). Contents:
P1 `lowerSheaf`; P2 `stable`, `byCases`, `byCases≡`, `rec¬¬`, `∣_∣¬¬`, `map¬¬`, `bind¬¬`,
`strong→weak`; P3 `decide`, `decide-yes`, `decide-no`; P4 `Ground`: `extracts`, `sheafS`,
`stable≡`, `rec≡`, `Sets.uniquely` (from `¬¬ (SetOf Q)` to `isContr (SetOf Q)`); P5 `Subclass`:
`describesQ'`, `extractsQ'`, `Next.describesN`; P6 `Quotient`: `stable≡Q`,
`describes↔extraction`; P7 `stableLogic : NegLogic (ℓ-suc (ℓ-suc ℓ)) (ℓ-suc ℓ) (ℓ-suc ℓ)`.

Not re-run here, cited as [L] from `dev/resizing/stable-truth-2026-10-12/` (HANDOFF and probe
files, checked by that round against an older `src` with probe-local names): round 2
`StableForcingTruth.agda` (truth lemma, realization and the quotient step in the stable reading,
no atom); round 6 `ScottGround.agda` (G1 Scott's trick over an abstract ground, G2 the carrier
as a stable subclass, G3 iteration). Their logic is what sections 4 and 6 reuse; P5 to P7 here
re-check the parts that touch the new `src` names.

## 8. Waves (question 6)

Pattern as the previous campaign (PORTING.md waves): staging in `next/`, one implementer per
wave with an explicit brief, writable paths limited to the wave's modules plus `PORTING.md`,
coordinator verification, no Git state changes by implementers, `check.py` logs under
`_build/forcing-validation/next/`, decisions appended to `PORTING.md` from number 65.

**Gates (all waves).** Per module: cold module time (`measure.py` pattern: own interface removed,
imports warm, `--profile=modules`, two runs, minimum) at most 1.15x its R0 baseline, or baseline
+0.3 s when under 2 s; wave sum at most 1.10x the baseline sum of the same modules; `--safe`, no
postulate, hole, pragma, `Dec`, `lem`, `NullResizing`, `Base.ResizedLEM`, warning. Stop rules:
a module above 2x its baseline or above 60 s, a heap wall (exit 251), or a run past the 600 s
timeout stops the wave for diagnosis in the handbook's triage order (Part 0: Q-1 profile per
definition, then C-1 two spellings, S-1 sealing at birth, E-8 named truncation targets, I-7
written types; the previous campaign's decisions 14, 23, 24, 28, 29, 31, 40, 41 remain in force).
Budget per wave: the implementer runs at most one Agda process, counts `outcrop-agda` processes
before each run (H-13), and stops at the wave's hour budget without a green gate. Wall time per
whole-tree check: at most 2x the current cold figure (375 s) before it counts as a defect.

| Wave | Content | Modules (lines) | Implementer | Gate and budget | Stop rule beyond the common ones |
| --- | --- | --- | --- | --- | --- |
| R0 | Baseline: per-module cold times of the current tree against `_build/next-typecheck/src` (none exist on disk; `sheafify/commitcheck8/tree` is the committed copy); new `src` interfaces under `_build/next-typecheck/` (Base, FOL, then V, L: `SrcEntryVL` took 139 s before); `Forcing.Stable`, which also re-exports the whole stable connective vocabulary (`⊤̃ ⊥̃ ∧̃ ⇒̃ ¬̃ ∀̃` from `Connectives {ℓ-suc ℓ} {ℓ-suc ℓ}`, `∨̄ ∃̄ ¬¬♯` from `Base.InternalClassical`) so that every tree module opens one import (decision 13), with the codemod targeting that one line; `Forcing.Extraction` rewritten; `Forcing.Surjective` on `¬¬` onto; the codemod (`Ω♯⁺`, `Ω♯⁺≡`, `∃̃`, `∨̃`, `∥∥♯`, `∣∣♯`, `recΩ`, `map♯`, `sheafTruth`, `FOL.ZFModel 𝒮`, `Connectives`, `sheafS`/`nr` telescopes, the section 2.1 renames) applied to a scratch copy and dry-run on wave R1's slice; PORTING decisions 65 to about 72 recording the rules of sections 4 to 6 | 3 new or rewritten (about 170) | Opus | the three modules check cold under 1 s together; baseline table of 341 modules recorded; codemod dry run reports untouched `Ω♯⁺` sites; no tree module in the dry run imports `Connectives` or `Base.InternalClassical` directly for connectives; 1 day | a codemod rule that needs reading per site is a decision, not a regex: record it and stop that rule |
| R1a | Core-independent `Forcing.*`: ordinary library (sets, naturals, ordinals, ranks, Hartogs, cardinals, choice, well-orders), names, coding, atoms, syntax, finite maps, Boolean algebra and regular-open completion, in dependency order | 168 (17,719) | Sonnet for the mechanical slice, Opus for any module failing twice or above its gate | per-module gates; sum ≤ 1.10x; 3 to 4 days | more than 10 % of a day's modules needing a non-codemod edit of the same new kind: stop, add the decision, resume |
| R1b | Core-independent geology (17: `GroundHierarchy`, `SmallSets`, `Codes`, …) and all of `Compatibility` (12: `ForcingNotion`, `CompletionCertificate`, `TruthAlgebra`, …; none imports the D3 core) | 29 (5,807) | Sonnet, Opus escalation | as R1a; 1 day | `GroundHierarchy`'s move to `Forcing.` is in this wave (M-17), with its geology consumers re-pointed |
| R1c | Core-independent L modules on the new V/L interfaces: `K10.{DefinableFixedPoint, LCollection, LOrdinaryZFC}`, `K11.{CountablePoset, Elementarity, LCountableTransitive, LSkolemHull, LWitness, NatCoding, SemanticTransport}`, `K15.{InjectionComparison, LContinuum, LOmegaContinuum, OmegaCardinal, OmegaPowerComparison, OrdinalComparison, PairComparison}`: `ds Ω♯r`, `𝒮̄ʟ`, `describesL`, the least-witness recipe, `CountablePoset` rework | 17 (1,477) | Opus | per-module gates (the baseline of these modules was measured with another Agda process running in the previous campaign; re-measure in R0); 1 to 2 days | `K11.CountablePoset` above 1.5x after the rework: accept up to 2x with a recorded reason (it is 0.32 s today) |
| R2 | D3 core on `stableLogic`: `Doctrine.{Realize, Quotient}`, `Definability`, `FormulaCode`, `Logic`, `FormulaRegularity`, `FormulaInference`, `GenericQuotient` (becomes the Scott-carrier facade, keeping its present interface `value`, `value-equality`, `representative`, `membership`; decision 14), `GenericExtensionality`, `Truth`, `Point`, `Validity`; new `Forcing.ScottCarrier`; `SheafQuotient` retired or kept | 15 + 1 new (1,790 + about 300) | Opus (Fable review of the carrier module and its encapsulation, decision 14, before the wave closes) | core sum ≤ 1.10x the baseline of the 15 (10.3 s in the Track B log) plus 3 s for the carrier; no module outside `Forcing.ScottCarrier` and the facade mentions ranks, stages, `scott` or `IsScott` (grep); 2 days | the carrier module above 5 s or above 400 lines: stop and re-plan (likely cause: rank extraction at a concrete hull, C-10/S-1) |
| R3a | Validity proofs, `ExtensionModel`, `MinSelection`, `NameChoices`, the `Check*` and `RegularOpen*` modules above the core, and `Forcing.CompletionCertificate` | 36 (4,650) | Sonnet, Opus escalation | per-module gates; 2 days | none |
| R3b | ¬CH routes: R1 (`CohenFamily`, `CCC*`, `GroundEmbedding`, `NameValueGraphs`, …, 20) and R2 (`Values*`, `UltrafilterPoint`, `OrdinaryQuotient`, `Boolean*`, `CohenBoolean*`, `CohenOrdinaryNotCH`, 32) | 52 (5,929) | Opus | per-module gates; the C-31 chains of decisions 39 to 41, 55, 56 must stay one chain; 2 to 3 days | any `refl` agreement past 10 s (the wave-3b walls) |
| R4 | Geology above the core (`GroundTransfer`, `GroundReflect`, `GroundClosure`, `GroundCandidate`, `GroundCodes`, `Definability`, `GroundDefinability`, `SmallForcing`, `SmallApproximation`, `CohenGround`, `LCohenGround`) | 11 (2,177) | Opus | per-module gates; the hygiene-log cures (`Reflection.𝒱`, named statements) stay; 1 day | none |
| R5 | L instances above the core: `K11.{GenericBridge, LGroundOperations, LGroundTheory, LGeneric, LCohen, LCohenGroundBoundary, CountableCohenPresentations}`, `K14.*` (5), `K15.SemanticIndependence` | 13 (690) | Opus | per-module gates; the acceptance witnesses named in `acceptance.json` present; 1 day | none |
| R6 | Acceptance switch: `acceptance.json` (`final_instance`, forbidden constructs, gate), `acceptance.py verify` then `regress` (full regression, one process), whole-tree cold measurement (three runs, median, peak RSS), `PORTING.md` wave logs and the closing summary, `research/forcing/{AGENTS.md, STATUS.md}` wording, M-14 deletions (`ClassicalSheaf`, `SheafQuotient` if retired, any unconsumed `WithClassical`), figures recorded in `dev/forcing-sheafification-assessment-2026-10.md`'s result table | records | Opus | `acceptance.py verify` 0 problems; `regress` exit 0; cold time and lines reported against the targets below; 1 day | none |
| R7 | Hand-off: one local commit of the tree and records (no push), notification to the owner | none | coordinator | none | none |

Order between R1c and R2: R1c needs the new V/L interfaces only; R2 needs R1a (ranks, ordinals,
`BoundedRecursion`) and R1b (`GroundHierarchy`). R1b and R1c can run in parallel if two Agda
slots are free (H-13: two processes machine-wide at most, so not alongside another agent's job).

**Expected effects.**

| Quantity | Now | After | Confidence |
| --- | --- | --- | --- |
| Nonblank lines | 40,239 | 40,300 to 40,700: codemod neutral; `nr` telescopes −60 to −120; `ClassicalSheaf` −23, `Realize.WithResizing` −20, `SheafQuotient` −125 if retired; `Forcing.Stable` +60, `ScottCarrier` +250 to +350, `describesL`/`StrongTheory` replacement +40, K11 reworks ±30 | 65 % [E] |
| Cold check (one process, tree against warm `src` interfaces) | 187.3 s | 170 to 205 s. Down: HIT eliminations (`rec♯`, `recΩ` on `∥∥♯` with `squash♯`/`irrefutable♯` clauses) become λ-terms; `isSheafHProp♯` gluing proofs leave `Ω♯⁺≡` sites. Up: `¬¬♯ X` unfolds to `¬ ¬ ∥ X ∥ₚ`, so two spellings of an existential compare their `Σ` bodies where the HIT compared constructor arguments (same class, C-1 applies as before); the carrier adds about 2 s; `src` V/L interfaces are larger (loading floor A-10, not in the figure) | 55 % within ±10 %, 25 % faster, 20 % slower [E] |
| Peak RSS | 2.6 GB | 2.3 to 3.0 GB | [E] |
| Modules | 341 | 340 to 342 | [C by plan] |

## 9. Owner decisions (question 7)

| # | Decision | Recommendation |
| --- | --- | --- |
| 1 | Reading of the forcing doctrine and the whole tree: stable reading throughout, or mirror option C (strong doctrine, transfer by agreement) | **Stable throughout.** Mirror C needs an agreement hypothesis on every abstract ground and an unexported transfer of `L⊨ZFC` (section 4.1) |
| 2 | Ground hypothesis: `describes : isSheaf (ℓ-suc ℓ) S` as one parameter (name included), replacing `sheafS` and `nr` | **Accept**, name `describes`; `Extracts` and `isSheaf ℓ S` derived, never taken (section 5) |
| 3 | Ledger: abstract theorems take no principle; L instances `(ds)(Ω♯r)`; `NullResizing`, `Base.ResizedLEM` forbidden in the tree by `acceptance.py` | **Accept**; no exception found (section 3) |
| 4 | Extension carrier: Scott subclass of the ground (new `Forcing.ScottCarrier`, `GroundHierarchy` moved to `Forcing.`) instead of the HIT quotient | **Accept** (section 6); the HIT cannot be described at the next level |
| 5 | `Forcing.SheafQuotient` after the switch: retire (M-14) or keep as a `src` candidate | **Retire** from the tree; its text stays in Git and in `dev/findings` if the owner wants the `src` candidate recorded |
| 6 | `StrongTheory.FromModel` reads replacement from `isZFModel.hasReplacement` (drops `collection` for replacement; collection sentence still from `K10.LCollection`) | **Accept** (about 25 lines; section 5) |
| 7 | `ExtensionModel` emits `FOL.ZFModel.isZFModel` for the extension (optional, no consumer) | **Defer** until a consumer exists (M-14) |
| 8 | Strong forms in the tree: keep `∥ … ∥♯[ ℓ ]` only where `src` supplies it and the tree consumes it as data; everything else weak | **Accept**; prose rule "strong form where a construction gives it" (TASKS 21.5) applies to the tree |
| 9 | Implementer models: Opus for R0, R1c, R2, R3b, R4, R5, R6; Sonnet for the mechanical slices R1a, R1b, R3a with Opus escalation on a second failure or a gate miss | **Accept** (memory: mechanical work to Sonnet with full briefs, coordinator verification) |
| 10 | Budget: about 14 to 17 implementer-days across R0 to R6; stop the campaign if R1a's first 40 modules exceed 1.10x in sum or need more than 10 % non-codemod edits of a kind not in sections 4 to 6 | **Accept** |
| 11 | `K11.CountablePoset` rework (least index in `¬¬` form, extraction of the condition) rather than a strong-decision hypothesis | **Accept** |
| 12 | Naming of the ¬¬ eliminators (`rec¬¬`, `map¬¬`, `bind¬¬`, `∣_∣¬¬`, `absurd¬¬`) in `Forcing.Stable`, as `src` candidates beside `¬¬♯` | **Accept**; research-tree names, promoted to `src` only with the owner's naming review |
| 13 | Readability: one import for the stable connectives. `Forcing.Stable` re-exports `⊤̃ ⊥̃ ∧̃ ⇒̃ ¬̃ ∀̃`, `∨̄ ∃̄ ¬¬♯` and the ¬¬ eliminators; tree modules do not open `Connectives` or import connectives from `Base.InternalClassical` themselves | **Accepted** (owner, 2026-10-13); done in R0, checked in the R0 gate |
| 14 | Readability: the Scott carrier stays behind the extension facade. Ranks, stages and Scott's trick live only in `Forcing.ScottCarrier`; `GenericQuotient` keeps its present interface (`value`, `value-equality`, `representative`, membership), so consumers still read an element of V[G] as the class of a name | **Accepted** (owner, 2026-10-13); R2 gate (grep) and Fable review before R2 closes |

## 10. Risks and open items

- **Conversion cost of `¬¬♯` bodies** [E]: the largest unknown in the time figure. Mitigation:
  R1a measures it on the ordinary library first (the most `recΩ`-dense slice, 1,806 sites), and
  the per-module gate catches regressions module by module; `Ω♯≡ (λ h → h) (λ h → h)` readings
  (decision 14) and named `rec¬¬` targets (decision 23) remain the standard cures.
- **The rank function as data** [E]: `OrdinalRanks` gives rank *graphs* on transitive hulls with
  `exists` in the strong form; turning them into `rank : S → S` uses `extracts` at a concrete
  hull, a C-10/S-1 site. Seal it at birth (S-1) in `ScottCarrier`.
- **`Forcing.Surjective.Onto.elementary`** with `¬¬` onto: the round-2 probe proved the quotient
  step with `¬¬`-surjectivity [L]; the `∀-commutes` direction eliminates `g-onto` into a stable
  target, which is what `rec¬¬` does.
- **`K11.LWitness` and the canonical well-order** [E]: `leastExistsˢ` wants small copies of the
  predicate on the stage's members; `stable-small ds` gives them once the truth value is stable
  (`stable⊨` of `L.ExistentialReflection`); the recipe is the one `L.GCH.SkolemHull:240` uses.
- **Baseline measurements** [C that none exist]: the gates of this plan depend on R0 producing
  them with the old `src` interfaces still at `_build/next-typecheck/src`; do not rebuild that
  directory with the new `src` before the baseline is recorded (use a second directory).
- **Nothing in `src` changes.** The design needs no edit on `research/resizing`; `extractsL`
  stays private. If the owner later wants `Forcing.Stable`'s eliminators or `lowerSheaf` in
  `src`, that is a separate request.
- **Not covered by the probe**: the Scott construction itself against the tree's rank and stage
  modules (cited from round 6 at the abstract level), the truth lemma on `stableLogic` (cited
  from round 2), and any timing. Both cited probes were checked by their rounds, not re-run here.

## Files in this directory

- `DESIGN.md` (this file); `brief-design.md` (the brief).
- `api_delta.py`, `api-delta.tsv`, `imports.json`: the import-name delta (section 2).
- `src-modules.txt`, `old-src-modules.txt`, `src-import-counts.txt`, `forcing-files.txt`,
  `nr-top.txt`, `nr-inner.txt`, `graph.json`: census inputs (sections 2, 3, 8).
- `zfmodel_diff.py`: the code-level diff of `FOL.ZFModel`.
- `src/`: copy of `W/src` (`.lagda.md` only) for the probe; `probe/StableGround.agda`,
  `probe/check.sh`, `probe/Forcing/{Doctrine/Frame,SheafQuotient}.agda` (unchanged copies);
  interfaces under `src/_build` and `probe/_build`.
