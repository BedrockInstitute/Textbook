# Route 2 on research/resizing: final form (design round)

Date: 2026-10-12. Author: the design subagent (Fable 5.1), on the worktree
`.worktrees/resizing` at `700b537e`, scratch tree `_build/route2-design/` (a copy of the staged
`_build/typecheck/src` with its 123 interfaces). Probes: `dev/findings/resizing/probes/*.agda`, runner
`dev/findings/resizing/probes/check.sh`. Every probe was checked with the pinned compiler, `--safe --cubical
--guardedness`, one Agda process, `GHCRTS="-A64m -I0 -M8g"`, `timeout 600`, Agda's own exit code.

Legend: [C] checked in Agda (probe named); [E] estimate or reading of the code without a check;
[L] literature. Line references are to the present `src/` of this worktree.

## 0. Summary and the one decision the owner must take

Route 2 as adopted (carrier `Build V₀ (≡)`, truth values `Ω♯ (ℓ-suc ℓ)`, assumptions `sr` and
`Ω♯r` only) cannot prove the Replacement axiom, and for the same reason cannot run the reflection
and collection arguments of `L`. The obstruction is exact and isolated:

- The sheafified carrier has free extraction (E) because each of its elements is, up to ¬¬, the
  image of a `V₀` set [C, `Completion.agda`, `SheafifiedV.agda`]. A *family* of such elements,
  indexed by a small type, has a family of representatives only up to one ¬¬ per index. To
  collect the family into a set one needs the shift `(∀ x. ¬¬ P x) → ¬¬ ∀ x. P x` for the
  ℓ-null propositions `P x = "y x has a representative"`. This shift, `DNS♯`, follows from
  `nr` [C, `ReplacementGap.agda` R1]; under `DNS♯` collection holds, and with `sr` the data form
  of Replacement holds on the sheafified carrier [C, R2 and R3].
- Without `DNS♯` the only missing step is that lift [C by inspection of R2: the hypothesis `h`
  is exactly what `DNS♯` consumes]. No argument from `sr` and `Ω♯r` produces it: both are
  statements about single propositions, and the lift is a statement about a small family of
  ℓ-null propositions that are not stable [E; a countermodel would need a predicative model of
  the type theory, which the repository does not have, see `open-problems.md` §3 and §7].
- The same lift is needed wherever `L` iterates a ¬¬-unique choice over a small index: the stage
  sequence `Gₙ` of `FormulaReflection`, the sup of witness stages of `ExistentialReflection`, the
  internal ω-recursions of the GCH chapters [E by reading `L/ExistentialReflection:359-374`,
  `L/Axioms/Full:176-275`].

So route 2 needs one principle beyond `sr` and `Ω♯r`. Two candidates were checked:

| Principle | Statement | Place | Buys |
| --- | --- | --- | --- |
| `DNS♯ ℓ` | for `X : Type ℓ` and `P : X → hProp (ℓ-suc ℓ)` with every `P x` null at `ℓ`: `(∀ x. ¬¬ P x) → ¬¬ ∀ x. P x` | `nr → DNS♯` [C R1]; relation to `sr` open | Replacement on `Build V₀` [C R3]; still needs the carrier change and the member-data issue G1 |
| `Description ℓ` | `isSheaf (ℓ-suc ℓ) V₀`: the universe glues along irrefutable propositions of its own level | `nr → Description → sr` [C, `Description.agda` D2]; strictness open | extraction on `V₀` itself [C D1]; `η : V₀ ≃ Build V₀` [C `SheafifiedV` F5]; least ordinals as data [C D5]; collection of ¬¬-unique values on `V₀` [C `DescriptionV.agda` V3] |

**Recommendation.** Adopt `Description` and keep the present HIT as the carrier, under its present
name `V♯`. Move the truth values to the stable reading `Ω♯ (ℓ-suc ℓ)`. Then:

- `V⊨ZF` takes `(sr : StableResizing ℓ) (Ω♯r : Ω♯Resizing ℓ)` and no description principle
  [C for separation, union, power, pairing, empty set in `StableTruth.agda`; E for replacement,
  which keeps its data hypothesis and the present `sett` image; foundation unchanged].
- `L⊨ZFC` and `L⊨GCH` take `(ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)`; `sr` is derived
  (`Description→StableResizing`) and passed to the chapters that consume only it.
- The completion becomes a theorem, not a carrier: `Description` holds exactly when the
  sheafification map `η` is an equivalence [C one direction, F5; E the converse, which is the
  statement that `Build V₀` is an `(ℓ-suc ℓ)`-sheaf, C1]. The research chapter on the completion
  records that Replacement on the completion needs `DNS♯`, which is the reason the book assumes
  `Description` instead.
- The member-data issue G1 and the level issue G3 disappear, because no carrier changes.
  Foundation keeps its present field `WellFounded♯ _∈ᵗ_ ℓ` (G2); ∈-induction into stable
  predicates is a corollary.

`NullResizing` leaves the milestones, as the owner wants. It stays defined, as the condition on the
factorization of `↑⁺` and as `LEM♯⁺` (section 8).

If the owner prefers route 2 unchanged (sheafified carrier), the assumptions must be
`(sr) (Ω♯r) (dns : DNS♯ ℓ)`, three parameters, with the migration of sections 1 to 5 of the
handoff plan and the open issue G1. Section 9 gives that variant's delta. The rest of this
document is written for the recommended form.

## 1. Module layout and names

New or changed chapters, in catalog order (each imports only earlier chapters; every definition
reaches Origin through the milestones or through Origin's research section, see decision D4).

| Position | Chapter | Content |
| --- | --- | --- |
| after `Base.ResizedLEM` (new) | `Base.StableLogic` | the stable reading at one level: `Ω⁺♯ ℓ = Ω♯ (ℓ-suc ℓ)` as a name, `stable`, `mk`, the connectives `∧⁺ ⇒⁺ ∨⁺ ¬⁺ ∀⁺ ∃⁺` with `∨⁺ = ¬¬⊎` and `∃⁺ = ¬¬Σ`, `Ω⁺♯≡`, `isSetΩ⁺♯`, `Stable≡`, `Identity` (stable identity as a truth value), and `classical : (A : Ω⁺♯ ℓ) → ⟨ A ∨⁺ ¬⁺ A ⟩♯` with no assumption [C, `StableLogic.agda` without the forcing part] |
| `Base.Resizing`, `Base.ResizedLEM`, `Base.InternalLEM` (rewritten) | the resizing chapters | section 8 |
| `FOL.ZFStructure` (changed) | | `stableTruth : (S : Type (ℓ-suc ℓ)) → TruthValues S (Ω⁺♯ ℓ) (ℓ-suc ℓ)` next to `sheafTruth` [C, `stableTruth` in `StableLogic.agda`]; `Pullback` generalized over the truth values |
| `FOL.ZFModel` (changed) | | parameterized by `𝒯 : TruthValues S Ω (ℓ-suc ℓ)`, section 2 |
| `FOL.Absoluteness` (changed) | | `Single` parameterized by the truth values; Δ₀ absoluteness in both readings |
| after `V.Presentation` (new) | `V.Description` | the stable atoms `≈⁺ ∈⁺` of `V♯` from its small copies (`locallySmall`, `∈-small`) [C, `StableTruth.agda` (1)], `𝒮⁺ : ZFStructure (ℓ-suc ℓ) (Ω⁺♯ ℓ)`, `Description ℓ = isSheaf (ℓ-suc ℓ) V♯`, the extraction `describe` (Russell's ι: a ¬¬-unique set exists), `Description↔Extraction`, `NullResizing→Description`, `Description→StableResizing` [C, `Description.agda` D1, D2], the least ordinal of a ¬¬-inhabited stable class as data [C D5], collection of ¬¬-unique values over a presented set [C, `DescriptionV.agda` V3], decisions of stable questions from `sr` [C V4] |
| `V.Model` (rewritten) | | the axioms in the stable reading, `V⊨ZF (sr) (Ω♯r)`, section 2 |
| after `V.Model` (new, research) | `V.Completion` | the generic completion `Build` of a setoid with `Ω⁺♯`-valued equality [C, `Completion.agda` C1 to C5], its universal property as a theorem [E, about 50 lines, L: Swan 2024 Def 3.2, Thm 3.4], `V⁺ = Build V♯ (≡)`, the elementary embedding `η` and `agree` [C, `SheafifiedV.agda` F3], `Description ↔ isEquiv η` [C one direction], `DNS♯ → Replacement on V⁺` [C, `ReplacementGap.agda` R3] |
| `L.*` | | names unchanged; telescopes `(ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)`, `(sr : StableResizing ℓ) (Ω♯r : …)` or `(Ω♯r : …)` by consumption, section 3 |

Names (final proposal, decision D2):

- `V♯` stays the HIT. No `V₀`. The probes' `V⁺` becomes the research chapter's name for the
  completion.
- `Ω⁺♯ ℓ` for `Ω♯ (ℓ-suc ℓ)`: the prose already calls it Ω⁺♯ (`Base.Resizing` "Stable
  propositions one level up", the composite Ω⁺♯-resizing). The stable connectives carry a
  superscript `⁺` as the layer marker of the stable reading; the tilde forms stay with the sheaf
  reading `hProp♯ ℓ₀ ℓ`. At one level `∧⁺ ⇒⁺ ∀⁺` coincide with `∧̃ ⇒̃ ∀̃` of
  `Connectives {ℓ-suc ℓ} {ℓ-suc ℓ}`; `∨⁺ ∃⁺` are the ¬¬ forms and stay at level `ℓ-suc ℓ`,
  where `∨̃ ∃̃` would go one level up [C by the types in `StableLogic.agda`].
- `Description ℓ`, parameter `ds`. Reader name: the description principle. `describe` is the
  extraction (the probes' `E-V⁺`, `ex`). No `η`, `realizeᵥ`, `extend` in the book proper; they
  live in `V.Completion`.
- `IrrefutableResizing ℓ` for the ♭ invariance cell (section 8); `Ω♭Invariance` is its
  equivalent form.

## 2. Statements, ledgers and records

### 2.1 FOL.ZFModel

Generalize the module over the truth values. Present header (`FOL/ZFModel:28`):
`module FOL.ZFModel {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ))`, with `sheafTruth` fixed at line 38.
New header:

```
module FOL.ZFModel {ℓ ℓΩ} {Ω : Type ℓΩ} (𝒮 : ZFStructure (ℓ-suc ℓ) Ω)
                   (𝒯 : TruthValues (ZFStructure.S 𝒮) Ω (ℓ-suc ℓ)) where
```

`FOL.Semantics` is already generic (`FOL/Semantics:28`) and needs no change. Field by field:

- `IsSetOf`, `SetOf`, `Extensionality`, `℩`, `_⊆ˢ_`, `EmptySet`, `Pairing`, `Union`,
  `Separation`, `SeparationΔ₀`, `Replacement`, `PowerSet`, `NumeralZero`, `NumeralSuc`,
  `Infinity`: replace `∧̃ ∨̃ ∃̃ ∀̃ ⊥̃ Ω♯⁺≡ isSetHProp♯` by the fields of `𝒯` (`T._∧_` and so on).
  The shapes do not change. `Replacement` keeps its data hypothesis
  `((x : S) → T.⟨ x ∈ˢ a ⟩ → isContr (Σ[ y ∶ S ] T.⟨ (y ∷ x ∷ []) ⊨ φ ⟩))`.
- `Foundation = Sheafified.WellFounded♯ _∈ᵗ_ ℓ` is unchanged: `_∈ᵗ_` comes from
  `TruthView 𝒮 𝒯` and for the stable reading on `V♯` it is the same type as today
  (`∈⁺ x y = mk ((x ∈ y) .fst) …`, so `⟨ ∈⁺ x y ⟩♯` is `(x ∈ y) .fst`'s carrier [C,
  `StableTruth.agda` line `∈⁺`]). G2: the owner's answer "∈-induction into stable predicates"
  becomes a derived lemma of `V.Description`; the stronger field stays (decision D7).
- `hasSeparation₀ : (a : S) (Q : S → Ω♯ ℓ) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ↑⁺ (Q x)))`
  mentions `Ω♯ ℓ` and `↑⁺`, which have no meaning for a generic `Ω`. Recommendation (decision
  D6): remove the field from `isZF₀Model` and keep the statement as the theorem `separationZ₀`
  of `V.Model`, in the ledger row "separation by small conditions". The alternative is a third
  module parameter `small : Ω♯ ℓ → Ω`.
- `isZFCModel.hasChoice`: replace the three `∥ … ∥♯[ ℓ ]` by `T.⟨ T.∃[ … ] ⟩` with
  Ω-valued bodies (`T.⟨ y ∈ˢ x ⟩` is already Ω-valued; the pair `(⟨ z ∈ˢ x ⟩ × ⟨ z ∈ˢ y ⟩)`
  becomes `(z ∈ˢ x) T.∧ (z ∈ˢ y)`). In the stable reading the choice set is then asserted as
  `¬¬Σ`; under `Description` the transversal of `L.Choice.Transversal` is data, so the field is
  satisfied by `∃-intro` [E].
- Ledger records: `isZF₀Model` (without `hasSeparation₀`), `ZFLift`, `assemble`,
  `isBasicModel`, `BasicLift`, `assembleBasic` keep their fields and their joins.

### 2.2 V♯

In `V.Model`, with `module Model = FOL.ZFModel 𝒮⁺ (stableTruth V♯)`:

```
V⊨ZF₀ : isZF₀Model                                   -- no assumption
liftV : StableResizing ℓ → Ω♯Resizing ℓ → ZFLift
V⊨ZF  : StableResizing ℓ → Ω♯Resizing ℓ → isZFModel
V⊨ZF sr Ω♯r = assemble V⊨ZF₀ (liftV sr Ω♯r)
```

| Axiom | Consumes | Evidence |
| --- | --- | --- |
| extensionality | none | `ext⁺` [C, `StableTruth.agda`] |
| foundation | none | `foundationV`, unchanged [C by the type identity above] |
| empty set, pairing | none | `empty⁺`, `pairing⁺` [C (5)] |
| separation by small conditions and Δ₀ formulas | none | `separate₀` with `liftΩ♯` in place of `↑⁺`; Δ₀ formulas have small copies in the stable reading because bounded `∃⁺` over a presented set is `¬¬` of a small Σ [E, the analogue of `V/Model:537-586` with `¬¬→∥∥♯₀`] |
| replacement | none | the present `replacementZ` with `Ω⁺♯`-valued specification: the hypothesis is data, the image is `sett X F` [E, same proof shape as `V/Model:710-902`] |
| infinity, numerals | none | as today [E] |
| union, power set | Ω♯-resizing | `Lift⁺.union⁺`, `power⁺` [C (4)] |
| separation for every formula | stable resizing | `separation⁺` [C (3)]; tight: separation by every stable predicate implies `sr` [C (6)] |

### 2.3 L

`L.Model`:

```
module _ (Ω♯r : Ω♯Resizing ℓ) where
  L⊨Basic : isBasicModel                             -- Ω♯r
module _ (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
  liftL : BasicLift
  L⊨ZF  : isZFModel
  L⊨ZF = assembleBasic (L⊨Basic Ω♯r) liftL
  L⊨ZFC : isZFCModel
  isInnerModelL : isInnerModel Ω♯r isL
```

`L.GCH.Theorem {ℓ} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)`, `L⊨GCH : GCHStatement (L⊨ZF ds Ω♯r)`.

| Part of L | Consumes | Evidence |
| --- | --- | --- |
| the construction (`Lset`, `isL`, `𝒮ʟ`) | Ω♯r | unchanged |
| `L⊨Basic`: extensionality, foundation, empty set, pairing, union, Δ₀ separation, numerals, infinity | Ω♯r | the present proofs realize the same sets; the specification in the stable reading follows from the sheaf one because membership is stable and the Δ₀ readings agree [E; the pattern is `pairing⁺` of `StableTruth.agda`] |
| power set | sr (from `ds`) | `rsz v = sr (isL₀ v)` where `isL₀` is the stable class [C, `DescriptionV.agda` V5]; the subset formula `subFo` (`L/Axioms/Power:101`) is Δ₀, so Δ₀ separation suffices [E] |
| separation and replacement for every formula | ds | reflection in the stable reading: `pick` is `Least` on a ¬¬-inhabited stable class [C D5]; decisions of `SatEx⁺` from `sr` [C V4]; the stability of `⊨⁺ χ` at `L/FormulaReflection:870` is free [C `stable`] |
| choice | ds | through the internal well-order, which uses full separation and replacement |
| GCH | ds | section 3, the six classical-decision sites |

`isL` and the stable class `isL₀ a = ∃⁺ λ α → Ord α ∧⁺ ∈⁺ a (Lset α)` agree under `Description`
(the least stage is data by D5, so `¬¬Σ` gives `∥Σ∥♯`) [E, 20 lines]. The internal chapters keep
`isL`.

Origin keeps its three re-export lines (`src/Origin.lagda.md:66,78,90`) and adds a research
section (decision D4). Theorem 0 reads "under stable resizing and Ω♯-resizing", Theorems 1 and 2
"under the description principle and Ω♯-resizing".

### 2.4 Hyperdoctrine, Semantics, Absoluteness

- `FOL.Hyperdoctrine`: no change. `TruthValues` already has arbitrary `Ω` and `ℓT`; the stable
  reading's instance `truthX`/`stableTruth` type-checks against it [C].
- `FOL.Semantics`: no change [C, used by `SheafifiedV.Elementary` with the stable instance].
- `FOL.ZFStructure.Pullback` (`FOL/ZFStructure:724`) fixes `Ω♯⁺ ℓ` and `sheafTruth`: add the
  truth-value object as a parameter. `FOL.Absoluteness.Single` (`FOL/Absoluteness:92`) likewise;
  its `Δ₀-obligation` uses `map♯` for the bounded existential, which becomes `T.∃-elim` and
  `T.∃-intro` [E, mechanical].

## 3. Census of `nr` in the present `src/`

Method: every `nr` token in Agda fences (`census.py`, scratchpad), 317 lines: 58 parameter
declarations (57 chapters), 229 pass-throughs (imports and module applications), 30 applications.
Consumption sites outside the assembly and the two Base research chapters: 13.

| Site | Pattern | What `nr` does | Route-2 replacement |
| --- | --- | --- | --- |
| `V/Model:999` `separationNullResizing` | small copy | copy of `(x ∷ []) ⊨ φ` | `separation⁺ sr` [C StableTruth (3)] |
| `L/Axioms/Power:144` `rsz v = nr (isL v) …` | small copy | copy of the class | `sr (isL₀ v)` [C V5] |
| `L/CardinalAbove:644,657` `small`, `smallEquiv` | small copy | generic copies of null propositions, used at `:793` for `Good R` (well-founded relations on a small presentation) | `sr` on the stable reading of `Good` [E; `Good R` must be checked to be stable or made so by reading its existentials as `¬¬`] |
| `L/ExistentialReflection:331` `byCases (SatEx ψ ρ)` | classical decision | decides the sheaf existential of a witness | `decide` on `SatEx⁺` from `sr` [C V4] |
| `L/ExistentialReflection:361` `leastOrd … nr` | least element | copies of `AnswersWitness` for the search | `Least` on the stable predicate, data from `ds` [C D5] |
| `L/FormulaReflection:870` `null→stableˢ … (nr …)` | stability | `⊨ χ` stable at `ℓ-suc ℓ` | free: `⊨⁺ χ` is stable [C] |
| `L/GCH/Assembly:321`, `L/GCH/CardinalRepresentative:227`, `L/WellOrder/Base:476` `Classical.byCases nr Q` | classical decision | decides `Smaller P a`, a sheaf existential over a well-ordered presentation | the least element as data from `ds` on the stable subtype, no decision needed [C of the pattern on the completion, `LSheafified.agda` A5; E for the `V♯` version with `Names.restrict`] |
| `L/GCH/BelowSuccessorCardinal:278` `byCases Ex` | classical decision | decides a bounded sheaf existential whose body `InjL` is unbounded | `decide` on `Ex⁺` from `sr`; the goal `InjL α' κ` must be read stably (section 3.1) |
| `L/GCH/HullCounting:2849` `leastOrd … nr` | least element | as `ExistentialReflection:361` | `Least` from `ds` [C D5] |
| `L/GCH/LeastWitnessMap:268` `WO.Least nr` | least element | the module `Least` of `WellOrder.Base` | the `ds` version of `Least` |
| `L/Model:196-198,393`, `L/GCH/Theorem:94-107` | assembly | telescopes | `(ds) (Ω♯r)` |
| `Base/Resizing:120-327`, `Base/ResizedLEM:116,981-996` | research | equivalences of `nr` | stay (section 8) |

The 44 remaining chapters that take `nr` do so only to pass it on (`param-files.txt`,
scratchpad): 15 import `hasSeparationL` or `hasReplacementL` from `L.Axioms.Full`, the rest import
those. They drop the parameter when their imports do.

### 3.1 The propagation of the stable reading (G1 resolved, and the real risk)

G1 as stated in the handoff (members of `η v` are only ¬¬-images) does not arise: the carrier is
unchanged, `⟪_⟫` and the 50 chapters using it (`grep`, scratchpad) are untouched, and every
recursion (`Lset`, codes, Mostowski, rank) stays as it is.

What propagates instead is the reading of unbounded existentials. The internal cardinal notions
are sheaf existentials over all of `L`: `InjL a b = ∥ Σ[ F ∶ S ] InjCode F a b ∥♯[ ℓ ]`
(`L/Cardinal:295`), and `IsCardinalL`, `SuccCardL`, `GCHStatement` (`L/GCH:115`) are built on
it. In the sheaf reading these are null but not stable, and deciding or extracting from them is
what consumed `nr`. In route 2 they are read as `InjL⁺ a b = ¬¬ Σ F. InjCode F a b` [E]. The
consequences, chapter by chapter, are mechanical but numerous:

- a proof `rec♯ Goal nGoal …` from a sheaf-mere hypothesis into a null goal becomes
  `stable Goal λ k → …` from a ¬¬ hypothesis into a stable goal (the ¬¬ monad replaces the
  `∥_∥♯` monad); this requires the goal to be stable, which holds for every `Ω⁺♯`-valued goal
  and for membership (`∈-small`);
- a data extraction `extract isSheafL φ nφ unique t` from `t : ∥ Σ y. φ y ∥♯[ ℓ ]` becomes
  `describe` (E restricted to `L` by `Names.restrict`, [C `ExtractionTransfer.agda` A1]) from
  `¬¬ Σ`, which needs `φ` stable; the 20 extraction sites found (`grep extract`, scratchpad) all
  extract along membership or along `Ω♯⁺`-valued predicates, which are stable when their
  existentials are read as `¬¬` [E];
- a well-foundedness proof that eliminates a sheaf-mere comparison into `Acc♯` cannot take a
  ¬¬ comparison, because `Acc♯` is null but not known to be stable. The canonical order
  (`L.Choice.*`) proves `wf∙` from stage data, not from `InjL`-like existentials [E by the
  chapter summaries]; it is on the `nr` path only through `L.Axioms.Full`.

Rule for the implementer: the sheaf reading stays wherever no `nr` site is upstream; every
existential downstream of a former `nr` site that reaches the milestones is read as `¬¬`. The
audit of wave W3a (section 5) decides it chapter by chapter; the stop rule is a consumer that
needs a sheaf-mere fact from a ¬¬ one into a null, non-stable goal.

## 4. The fate of `NullResizing` and the material around it

- `NullResizing` stays an Agda definition in `Base.Resizing`, no longer an atom of the table but
  the condition that the composite `↑⁺ = (Ω⁺♯→Ω♯⁺) ∘ liftΩ♯` is an equivalence [C,
  `AtomMap.agda` M3, with the three equivalences already in `src`]. It is not a parameter of any
  chapter outside the two research chapters.
- `Base.ResizedLEM` stays, reorganized (section 8.3): `NullResizing ↔ LEM♯⁺`,
  `StableResizing ↔ WLEM♯⁺`, the external map `LEM`, `WLEM`, `bit`, `bit♯`, the factorization.
  `Classical.byCases` loses its five consumers; keep it as research with one sentence saying what
  replaced it.
- `Base.InternalLEM` stays; its closing section "Where the free reasoning stops" is rewritten
  (section 8.4).
- `CoveredResizing` is demoted (decision D3): it follows from the ♭ invariance cell [C M1], the
  converse is open, and `coveredNull→hasSize` keeps its one consumer story as a lemma.
- The glossary entries `null-resizing`, `sheaf-omega-resizing`, `internal-excluded-middle`
  change their notes and recaps; nothing is deleted.
- `site/assumption-policy.json`: no pattern change is required. Optionally add a rule that
  `NullResizing` is a module parameter only in `Base.Resizing` and `Base.ResizedLEM` [E; the gate
  script would need a `forbidden_parameters` list].

## 5. Wave plan, budgets and stop rules

Baseline: `make typecheck-cold` 123 to 132 s for 26,922 code lines (`TASKS.md` §20), about
4.6 to 4.9 ms per line, peak RSS 1.55 to 1.68 GiB. Budget rule for every new or rewritten
module: cold time of the module alone, dependencies warm (Q-8), at most 2 times its line count
times 4.9 ms; whole-tree cold at most the baseline plus 10 % after each wave. A run that exceeds
its budget is a defect, not a reason to wait (Q-24); profile per definition (Q-1), classify (Q-4),
one change at a time (Q-11). One Agda process from the implementer, machine total below two
(Q-13, H-13), `timeout` on every run (T-7), exit code read (Q-22). A heap wall is never rerun
unchanged (H-6, X-3); the known wall is a transparent stable atom copied through a module
application (A-5, M-6): seal `∈⁺`, `≈⁺` and every relation that crosses a module application
with `opaque` where it is born, with its read lemmas inside the seal (S-1, S-7), as the probe
`SheafifiedV.agda` does (8 GB in 157 s unsealed, 1 s sealed, round 3). Re-evaluate seals after
each wave (S-16), re-measure consumers (Q-20).

| Wave | Content | Checkpoint |
| --- | --- | --- |
| W0 | `Base.StableLogic`; the resizing chapters (section 8); glossary and policy text | the Base closure cold, budget by lines; `make check` green; assumption gate green |
| W1 | `FOL.ZFStructure` (`stableTruth`, generic `Pullback`), `FOL.ZFModel` over `𝒯`, `FOL.Absoluteness` over `𝒯`; all present consumers still instantiate `sheafTruth` | behavior-preserving: whole tree cold within +5 %; Origin's statements unchanged at this point |
| W2 | `V.Description`; `V.Model` in the stable reading; `V⊨ZF (sr) (Ω♯r)`; Origin Theorem 0 | probe first the two [E] rows of 2.2 (replacement data form, Δ₀ small copies) as scratch modules; V cold within 2 times its present rate |
| W3a | audit: for each use of `hasSeparationL`, `hasReplacementL`, `leastOf`, `leastOrd`, `extract`, `rec♯` on the `nr` path, classify the predicate as bounded (readings agree) or unbounded (stable reading downstream); write the list into `dev/resizing/` | stop rule: a consumer needing a sheaf-mere fact into a null non-stable goal; escalate with the site |
| W3 | reflection in the stable reading (`ExistentialReflection`, `FormulaReflection`, `Axioms.Full`, `Axioms.Power`), `L⊨Basic` specifications, `L.Model`, `Transversal`; drop `nr` from the pass-through chapters | `L⊨ZF (ds) (Ω♯r)` and `L⊨ZFC`; L cold within +10 % of today |
| W4 | the six classical-decision sites and the cardinal layer in the stable reading (`L.Cardinal`, `CardinalAbove`, `WellOrder.Base.Least`, `LeastWitnessMap`, the GCH chain); `L⊨GCH (ds) (Ω♯r)` | probe first: the `ds` version of `WellOrder.Base.Least` on `V♯` (port of A5) and `CardinalRepresentative` end to end; whole tree cold at most 400 s absolute, stop near 8 GB |
| W5 | `V.Completion` (research), Origin research section, README, `AGENTS.md`, catalog | `make milestone-lint` green; site build and links |

Human-reviewed chapters: the catalog has exactly one chapter with `human_reviewed: true`,
`FOL.Syntax`, which no wave touches. No flag changes. The six strict opening chapters are
rewritten substantively in W0 (`Base.Resizing`, `Base.ResizedLEM`, `Base.InternalLEM`); their
inline-LaTeX strictness and the `STYLE-i18n` list apply.

## 6. Policy and prose

### 6.1 AGENTS.md, proposed text of the assumption rules

Replace the paragraph "On this branch the milestones are stated under two resizing atoms …" and
the list "Account for every use of an assumption" by:

> On this branch the milestones assume no excluded middle and no choice principle. Classical
> logic is free: the model's truth values are the stable propositions one level up,
> `Ω⁺♯ ℓ = Ω♯ (ℓ-suc ℓ)`, read with `∨ = ¬¬⊎` and `∃ = ¬¬Σ`, and every truth value satisfies
> excluded middle with no assumption. What costs an assumption is size and existence:
>
> 1. **Size.** Two resizing atoms, `StableResizing ℓ` (`sr`: every stable proposition one level
>    up has a copy at level `ℓ`) and `Ω♯Resizing ℓ` (`Ω♯r`: the small truth values form a small
>    type). Together they say that `Ω♯ (ℓ-suc ℓ)` is essentially small; the book takes them as
>    two parameters for the ledger.
> 2. **Existence.** The description principle `Description ℓ` (`ds`): the cumulative hierarchy
>    `V♯` is a double-negation sheaf at the level of its own propositions, so a set that is
>    unique up to double negation exists. It implies stable resizing and follows from null
>    resizing. Only `L` consumes it.
>
> `V⊨ZF` takes `(sr) (Ω♯r)`; `L⊨ZFC` and `L⊨GCH` take `(ds) (Ω♯r)`. Every module, lemma and
> theorem takes exactly the part it transitively consumes: nothing; `Ω♯r`; `sr`; `ds` (which
> supplies `sr`); never two where one suffices, never a parameter for uniformity. Prefer, in this
> order: reasoning at a single level, which is free; small copies (`hasSize ℓ`, `byCasesˢ`,
> `null→stableˢ`), which turn bounded statements into same-level ones; stable resizing, where a
> stable proposition quantifies over the whole universe; the description principle, where a set
> is known to exist only up to double negation. `NullResizing` is research content of
> `Base.Resizing` and `Base.ResizedLEM` and is a module parameter nowhere else.
>
> Every model theorem comes with a ledger, proved in code as a weak record, a lift record and an
> `assemble` step, marking per axiom: none; `Ω♯r`; `sr`; `ds`.

The proved ledgers paragraph is replaced by the two tables of section 2.

### 6.2 Glossary

New entries (the zh and ja renderings go through the owner's terminology process; proposals
composed from the existing entries for stable proposition, null resizing and sheafified are in
the coordinator's hands, not in this English file): stable reading; description principle;
completion, the sheafification of a setoid (research chapter only); irrefutable resizing;
invariance and smallness, the two questions. Changed:
`null-resizing` (no longer an assumption), `stable-resizing` (now an assumption of Theorem 0),
`sheaf-omega-resizing`, `omega-plus-sharp-resizing` (now the book's size assumption as one
principle), `internal-excluded-middle` (the stable reading gives it at every level for free),
`covered-resizing` (demoted).

### 6.3 Origin, README, catalog

Origin's preface: "Classical logic is not assumed here; it is free in the stable reading of
double-negation sheaves. Beyond Cubical Agda the metatheory uses two resizing principles, which
say that the stable propositions one level up are small, and one existence principle, which says
that a set described uniquely up to double negation exists; the theorems below record which of
them each result uses." Theorem statements as in section 2.3. README lines 32 to 40 change
accordingly. Catalog: add `Base.StableLogic`, `V.Description`, `V.Completion` with trilingual
titles; routes "common-foundations" and "ambient-model" gain them.

## 7. Risks and open points for the owner

| Id | Point | Recommendation |
| --- | --- | --- |
| D1 | Assumption set: route 2 as adopted cannot prove Replacement without `DNS♯` (section 0). Choose: (A) `Description` on the present carrier, (B) sheafified carrier plus `DNS♯`, (C) keep `nr`. | (A). It is one principle, single and intuitive (definite descriptions denote), between `nr` and `sr`, and it makes the completion an equivalence rather than a new carrier. |
| D2 | Names: `Description`/`ds`, `Ω⁺♯ ℓ`, the `⁺` marker for the stable connectives, `describe`, `IrrefutableResizing`. | As listed in section 1. |
| D3 | `CoveredResizing`: atom or lemma. | Lemma; the ♭ column's invariance cell is `IrrefutableResizing`. |
| D4 | Research chapters (`V.Completion`, `Base.ResizedLEM` once `nr` leaves) must reach Origin (`make milestone-lint`). | Origin gets a fourth block "Research" re-exporting named results (`Description↔Completion`, `NullResizing↔LEM♯⁺`, `StableResizing↔WLEM♯⁺`); the instance exception already covers Origin's layout. |
| D5 | `GCHStatement` ends in `∥ Σ δ … ∥♯[ ℓ ]` with `InjL` sheaf-mere. In the stable reading `InjL⁺` is `¬¬Σ`, and the successor cardinal `δ` is unique, so under `ds` the statement can be data `Σ[ δ ] (SuccCardL⁺ δ κ × InjL⁺ (𝒫 κ) δ × InjL⁺ δ (𝒫 κ))`. | State it as data; it is stronger in the witness and weaker only in the reading of the internal injections. |
| D6 | `hasSeparation₀` in the generic record. | Remove the field; keep `separationZ₀` as a V theorem in the ledger. |
| D7 | G2. | Keep `WellFounded♯ _∈ᵗ_ ℓ`; derive ∈-induction into stable predicates. |
| R0 | Replacement and collection on the sheafified carrier need `DNS♯` [C that `DNS♯` suffices; E that nothing weaker does]. | Resolved by D1 (A). |
| R1 | Propagation of the stable reading through the cardinal and GCH layer (section 3.1): about 40 chapters change their existential forms. | Mechanical; W3a audit before W4; probe `CardinalRepresentative` first. |
| R2 | `Description` strictly between `nr` and `sr` is open; if `Description ⟺ nr`, nothing is gained. | Record as open problem Q8 with the evidence: `nr → Description → sr` [C]; `Description` gives small copies of `¬¬A` for every ℓ-null `A` (glue the decision of `A` into `V♯`, read `∅ ∈ s`), not of `A` [E]; conjecture strict, 65 %. |
| R3 | Performance: stable atoms copied through module applications walled at 8 GB (round 3). | Seal at birth (S-1); budget per module (Q-29). |
| R4 | The six strict Base chapters are rewritten; strict inline-LaTeX and figure rules apply. | Figure of the 2x2 map in `site/` recipes style; no inline LaTeX. |

## 8. Presentation of the resizing chapters

The coordinator's four hypotheses, checked against the definitions and in `AtomMap.agda`.

### 8.1 Two topologies in the present map [C by the definitions]

`NullResizing ℓ = (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → hasSize ℓ A` (`Base/Resizing:98`) and
`CoveredResizing ℓ = (P : hProp (ℓ-suc ℓ)) → ∥ ⟨ P ⟩ ∥♯[ ℓ ] → hasSize ℓ P` (`:1045`) test
propositions of level `ℓ-suc ℓ` with the irrefutable propositions of level `ℓ`.
`StableResizing ℓ = (A : hProp (ℓ-suc ℓ)) → isNull (ℓ-suc ℓ) A → hasSize ℓ A` (`:307`),
`Ω♯Resizing ℓ = isEssSmall (Ω♯ ℓ)` (`:445`) and `Ω♭Resizing ℓ = isEssSmall (Ω♭ ℓ)` (`:1071`) use
each level's own topology. That is why stable resizing "shares a cell" with null resizing in the
present figure. The new map uses one topology per level: `Ω♯ ℓ` and `Ω♭ ℓ` at every level.

### 8.2 The regular 2x2 map [C, `AtomMap.agda`]

Rows: Voevodsky's two questions about a universe of truth values, invariance (the lift from `ℓ`
to `ℓ-suc ℓ` is an equivalence) and smallness (essentially small). Columns: the inner part
`¬¬A : Ω♯` and the outer part `(¬¬A → A) : Ω♭` of `split` (`Base/Resizing:748`).

| | ♯ (inner parts, `Ω♯ ℓ`) | ♭ (outer parts, `Ω♭ ℓ`) |
| --- | --- | --- |
| invariance: the lift is an equivalence | `StableResizing ℓ` ⟺ `isEquiv liftΩ♯` [C, in src] | `IrrefutableResizing ℓ` ⟺ `isEquiv liftΩ♭` [C M1] |
| smallness: essentially small | `Ω♯Resizing ℓ` | `Ω♭Resizing ℓ` |

`IrrefutableResizing ℓ = (P : hProp (ℓ-suc ℓ)) → isIrrefutable P → hasSize ℓ P`. It implies
`CoveredResizing` [C M1]; the converse is open (the gap is `¬¬P → ∥P∥♯[ℓ]` for a level-`ℓ-suc ℓ`
proposition, the stability of a null proposition, the same gap as between `nr` and `sr`;
assessment: not provable from `CoveredResizing`, 60 %).

Joins (composite principles as conjunctions of cells):

| Principle | Smallness of | Cells | Evidence |
| --- | --- | --- | --- |
| propositional resizing | each proposition one level up | `sr` and `IrrefutableResizing` | [C M2, through `split`]; the present decomposition `nr` and `CoveredResizing` also holds and is coarser |
| Ω-resizing | `hProp ℓ` | `Ω♯r` and `Ω♭r` | [C M5, through `hProp≃ΣΩ♭`] |
| Ω⁺♯-resizing | `Ω♯ (ℓ-suc ℓ)` | `sr` and `Ω♯r` | [C M4; the key step is `⟨ T ⟩ ≃ (T ≡ ⊤)`] |
| Ω⁺-resizing | `hProp (ℓ-suc ℓ)` | all four | [E: `hProp (ℓ-suc ℓ) ≃ Σ[ R ∶ Ω♯ (ℓ-suc ℓ) ] (⟨ R ⟩♯ → Ω♭ (ℓ-suc ℓ))` at the next level; the Σ is small by M4 and `sr` on `⟨ R ⟩♯`, the fibre by `IrrefutableResizing` (`Ω♭ ℓ ≃ Ω♭ (ℓ-suc ℓ)`) and `Ω♭r`; conversely smallness of `hProp (ℓ-suc ℓ)` gives propositional resizing by the `(T ≡ ⊤)` trick, hence `sr` and `IrrefutableResizing`, and the two smallness cells by M4 and the ♭ lift] |

de Jong and Escardó [L, LMCS 19:2 (2023), Definitions 2.4 and 2.5, Prop. 2.7]: their
propositional resizing is row 1, their Ω-resizing is row 4 (`Ω⁺-resizing` here), their
Ω¬¬-resizing is the ♯ column's smallness cell; Prop. 2.7 (excluded middle gives Ω-resizing, weak
excluded middle gives Ω¬¬-resizing) is `LEM→…` and `WLEM→Ω♯Resizing` of `Base.ResizedLEM`.

The book's assumption is the ♯ column: Voevodsky's two questions for Ω¬¬, one principle
(`Ω♯ (ℓ-suc ℓ)` is essentially small at `ℓ`), split into `sr` and `Ω♯r` for the ledger [C M4].
With the recommendation of section 0 the book also assumes `Description`, which is not a cell of
this map: it is a statement about the universe of sets, not about truth values.

Independence of the four cells (assessment, no model in the repository; confidence in the
assessment):

| Claim | Assessment | Reason |
| --- | --- | --- |
| `sr ⇏ Ω♯r` | not provable, 70 % | `open-problems.md` Q2 |
| `Ω♯r ⇏ sr` | not provable, 65 % | smallness of `Bool♯` says nothing about an unstable-looking proposition one level up |
| ♯ column ⇏ ♭ column | not provable, 75 % | `WLEM (ℓ-suc ℓ)` gives both ♯ cells (`WLEM→Ω♯Resizing` [C in src]; a stable proposition is decided by `WLEM` into `⊥` or `⊤`, [E]) and nothing about outer parts; Q6's sheaf topos over the line is the candidate model |
| ♭ column ⇏ ♯ column | not provable, 60 % | no implication from outer parts to the smallness of `Bool♯` is visible; no candidate model |
| `LEM (ℓ-suc ℓ)` ⟹ all four | holds | every proposition is `⊤` or `⊥` [E; `LEM→Ω♭Resizing`, `LEM→CoveredResizing` in src] |

### 8.3 Null resizing as the factorization theorem [C M3]

`↑⁺ : Ω♯ ℓ → Ω♯⁺ ℓ` factors as `Ω⁺♯→Ω♯⁺ ∘ liftΩ♯` (`factor`, definitional on the carrier).
`sr` ⟺ the first map is an equivalence (in src); `nr` ⟺ the composite is (in src); `nr` ⟺ the
second map, an embedding (`isEmbeddingΩ⁺♯→Ω♯⁺`), is an equivalence, that is
`Ω♯⁺ ℓ = Ω♯ (ℓ-suc ℓ)`: every null proposition is stable at its own level (in src,
`Base/ResizedLEM:980-1054`). The second step alone forces the first (`second-forces-first`), as
double-negation elimination forces excluded middle. This is the precise form of "no complement X
with `sr` and X equal to `nr`": the complement that `split` suggests is the second step, and the
second step is `nr` itself. `NullResizing ⟺ LEM♯⁺` and `StableResizing ⟺ WLEM♯⁺` stay as
research content, now placed as the two readings of the same factorization.

### 8.4 Narrative: logic is free, size costs [C, `StableLogic.agda`]

In the stable reading every truth value satisfies excluded middle with no assumption
(`classical`), at every level. Resizing is only the two questions about `Ω¬¬`. Existence is the
third thing, and it is where the book's one non-resizing principle enters.

### 8.5 Proposed outline of the three chapters

`Base.InternalLEM` (title unchanged):

1. Irrefutable existence at a single level (`¬¬→∥∥♯₀`), as now.
2. Excluded middle inside the sheaf: `LEM♯`, `excluded-middle₀`, `byCases₀`, as now.
3. The sheafified Booleans and `Bool♯≃Ω♯`, as now.
4. Size: `hasSize`, `isEssSmall`, as now.
5. Reasoning with small copies, as now.
6. Where size enters (rewritten): the truth values of set theory sit one level above their
   tests; in the stable reading their logic is still classical (forward pointer to
   `Base.StableLogic`), but a proposition without a small copy cannot be a test, and a set that is
   unique up to double negation need not exist. These are the three questions the next chapters
   answer: size (two cells), existence (the description principle, in `V.Description`), and the
   meaning of the old null resizing (`Base.ResizedLEM`).

`Base.Resizing` (title unchanged):

1. Two questions about a universe of truth values: invariance and smallness, with
   `hProp ℓ` as the first example (propositional resizing, Ω-resizing, de Jong and Escardó).
2. The inner part and the outer part: `split`, `irrefutableOuter`, `Ω♯`, `Ω♭`, `innerPart`,
   `Fibre`, `byFibres`, `fibre≃`, `hProp≃ΣΩ♭` (moved up from the present section "Two atoms
   outside the sheaf").
3. The ♯ column: `liftΩ♯`, `StableResizing`, `StableResizing↔isEquivLiftΩ♯`; `Ω♯Resizing`,
   `Encoding` (codes).
4. The ♭ column: `liftΩ♭`, `IrrefutableResizing`, `IrrefutableResizing↔Ω♭Invariance`,
   `CoveredResizing` as a lemma (`IrrefutableResizing→CoveredResizing`, `coveredNull→hasSize`);
   `Ω♭Resizing`.
5. The map: the 2x2 table and figure (columns ♯ and ♭, rows invariance and smallness, no arrow
   inside the table); the composite table with the four joins and the de Jong and Escardó
   correspondence; the open independence questions in one sentence each.
6. Null resizing: `lowerNull`, `Ω⁺♯→Ω♯⁺`, `isEmbeddingΩ⁺♯→Ω♯⁺`, `NullResizing`, `factor`,
   `NullResizing↔isEquiv↑⁺`, `NullResizing→StableResizing`, with the explanation of the mixed
   topology.
7. The book's assumption: the ♯ column, as one principle and as two parameters, and the
   forward pointer to the description principle.
8. Recap.

`Base.ResizedLEM` (title "Excluded middle one level up", unchanged):

1. The two readings of a universe one level up: the sheaf reading (`Ω♯⁺ ℓ`, tests at `ℓ`)
   and the stable reading (`Ω♯ (ℓ-suc ℓ)`, tests at `ℓ-suc ℓ`); `LEM♯⁺`, `WLEM♯⁺`.
2. Excluded middle in the sheaf reading is null resizing: `Classical.excluded-middle`,
   `byCases`, `LEM♯⁺→NullResizing`, `LEM♯⁺↔NullResizing`.
3. Weak excluded middle in the sheaf reading is stable resizing: `StableResizing↔WLEM♯⁺`.
4. The factorization, read twice: `NullResizing→isEquivΩ⁺♯→Ω♯⁺` and the converse (moved from
   "The atoms on the chain"), `second-forces-first`.
5. External excluded middle: `LEM`, `WLEM`, `bit`, `bit♯`, the equivalences, `LEM→isNull`,
   `LEM→Ω♭Resizing`, `WLEM→Ω♯Resizing`, `lowerLEM`, `lowerWLEM`, `LEM↔LEM×LEM♯⁺`,
   `WLEM↔WLEM×WLEM♯⁺`, as now.
6. Recap: in the stable reading none of this costs anything (pointer to `Base.StableLogic`).

Figure: a 2x2 grid with the four cells, column headers ♯ and ♭, row headers invariance and
smallness, and below it the factorization `Ω♯ ℓ → Ω♯ (ℓ-suc ℓ) → Ω♯⁺ ℓ` with the three labels
`sr`, `nr`, `nr`. The present figure's arrow `NullResizing→StableResizing` moves to the
factorization. Code added: `liftΩ♭`, `IrrefutableResizing`, the four equivalences of M1, M2, M4,
M5 (about 150 lines, 1 s cold on warm dependencies [C]); code removed: nothing.

## 9. The delta for route 2 unchanged (sheafified carrier)

If the owner keeps the sheafified carrier: add `DNS♯ ℓ` to `Base.StableLogic` (it mentions only
`hProp` and `isNull`), take `(sr) (Ω♯r) (dns)` in `V.Model` and in every `L` chapter on the
reflection and collection paths; `V⊨ZF` Replacement from R3; Foundation per G2 (`∈ᵥ-induction`
[C `LSheafified.agda` A2]); G3 with the `sr`-small copy `PowerL.rsz` [C A6]; G1 as in the
handoff (`extend`, `realizeᵥ` [C A1, F3]) wherever a member feeds a recursion, which is the
unbounded work item of that variant. Everything in sections 3.1, 5 and 8 applies unchanged.

## 10. Probe log

All in `_build/route2-design/probe/`, now in `dev/findings/resizing/probes/`. Command:
`_build/route2-design/check.sh probe/<Name>.agda` (writes interfaces under the scratch tree only).
Exit codes are Agda's own; seconds are wall clock with the `src` interfaces warm (copied from
`_build/typecheck`) and the probe cold at its first check.

| Probe | Origin | Exit | Seconds | Establishes |
| --- | --- | --- | --- | --- |
| `StableLogic.agda` | round 3, forcing-doctrine part removed | 0 | 2 | stable connectives, `stableTruth`, `classical`, the quotient carrier |
| `ExtractionTransfer.agda` | round 3 | 0 | 1 | A0 to A3 |
| `StableTruth.agda` | round 3 | 0 | 3 | the stable reading on `V♯`: separation from `sr`, union and power from `Ω♯r`, pairing and empty free, tightness, `nr → E → sr` |
| `UniformCollapse.agda` | round 3 | 0 | 1 | uniform E is `nr` |
| `Completion.agda` | round 3 | 0 | 0 | `Build`, C1 to C5 |
| `Description.agda` | round 3 | 0 | 0 | D1 to D5 |
| `SheafifiedV.agda` | round 3 | 0 | 2 | F1, F3, F5 |
| `LSheafified.agda` | round 4 | 0 | 3 | A1 to A6 |
| `AtomMap.agda` | new | 0 | 1 | M1 to M5 (section 8) |
| `ReplacementGap.agda` | new | 0 | 1 | R1 to R3 (section 0) |
| `DescriptionV.agda` | new | 0 | 1 | V1 to V5 (sections 0, 2, 3) |

Not checked, marked [E] above: the stable-reading forms of replacement (data), Δ₀ small
copies, numerals and infinity on `V♯`; the `V♯` version of the least element of a well-order on
a stable subtype; `isL ≃ isL₀` under `Description`; the generic `FOL.ZFModel` and
`FOL.Absoluteness`; Ω⁺-resizing as the join of the four cells; the universal property of `Build`.
