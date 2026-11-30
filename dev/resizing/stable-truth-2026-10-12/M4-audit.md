# Wave M4 audit: the cardinal and GCH layer

Date: 2026-10-13. Worktree `.worktrees/resizing` at `a4895a3d`. Written before any edit to `src/`.
Line numbers refer to that commit. Baseline cold typecheck (`make typecheck-cold`, module profile):
123.67 s (`_build/m4/cold-before.log`).

## 0. Result of the audit

No stop-rule hit. Every direct use of `nr` in L is replaced by the `ds` tools of M3 or by a
gluing in the hierarchy as a sheaf one level up (which is what `ds` says). No consumer needs a
sheaf-mere fact from a `¬¬` fact into a null, non-stable goal: the six classical decisions and
the three least-element searches all decide or search stable predicates, and the one non-stable
proposition on the list (well-foundedness in `L.CardinalAbove`) is only ever used to build a set,
so its gluing target is `V♯`, a sheaf at `ℓ-suc ℓ` under `ds`.

The stabilities used, all from M3 or derived from it here:

| Predicate | Stable because | Tool |
| --- | --- | --- |
| satisfaction `γ ⊨ φ` on `L` | M3 consequence 1 | `stable⊨` (`L.ExistentialReflection`, `ds`) |
| membership `x ∈ᵗ y` | small copies | `V.Description.Stable.stable∈` |
| `IsOrd` | memberships | `stableIsOrd` (`L.Stage`) |
| `IsCardinalL κ` | a function into `⊥₀` | free |
| `InjCode F a b` | three satisfactions and a membership clause | new `stableInjCode` (`L.InjectionComposition`, `ds`) |
| `InjL a b` | sheaf existential over `L` with a stable body | new `stableInjL` from `stable∃L` |
| `¬ ¬ Good R` (Hartogs) | a double negation | free |

## 1. Direct sites of `nr`

| Site | Pattern | Predicate | Class | Replacement |
| --- | --- | --- | --- | --- |
| `L/CardinalAbove:644,657` `small`, `smallEquiv` (used at `:793` for `WFR`) | small copy of a null proposition | `Good R` = transitive × `WellFounded♯` (accessibility, null at `ℓ`, not stable) | the copy indexes a family of ordinals for `boundingOrd` | index by the `sr` copy of the stable `¬ ¬ Good R`; the collapse image `Col.ot` (which needs real `Good R`) is glued in `V♯` along the irrefutable `Good R` (`glueSheaf ds`); its ordinality is stable (`stableIsOrd`); in the final contradiction a real proof of `Good R` exists, and `glueSheaf-β` identifies the glued image with the collapse. Chapter takes `ds` and `Ω♯r`. |
| `L/WellOrder/Base:459-476` `module Least nr` (`Classical.byCases nr`) | least element as data on a carrier at `ℓ-suc ℓ` | any | generic | deleted; its only consumer (`L/GCH/LeastWitnessMap`) uses `leastExistsˢ` (`L.Choice.FiniteStageOrders`, as `L.Choice.Transversal` already does) with `sr` copies, then `extractLeast`. `L.WellOrder.Base` imports no resizing. |
| `L/GCH/LeastWitnessMap:269` `WO.Least nr` | least element as data | `Good x c = (memS c ∷ x ∷ []) ⊨ P` on `Mγ = Mem (Lset γ)` | bounded (stage) | `leastExistsˢ (orderAt γ oγ) ⟪ Lset γ ⟫≃` with copies `sr` of `Good x c`, stable by `stable⊨`; then `extractLeast` as before |
| `L/GCH/Assembly:321` `Classical.byCases nr` into `leastExists` | classical decision for the search | `Good b = IsCardinalL (up b) × κ ∈ᵗ up b` on `⟪ sucV θ ⟫` | bounded (small presentation) | `leastExistsˢ w (idEquiv _)` with `sr` copies; `Good` is stable without `ds` (negation, `stable∈`), the copies need `sr` |
| `L/GCH/CardinalRepresentative:227` `Classical.byCases nr` into `leastExists` | classical decision for the search | `Good b = InjL α (upL b)` on `⟪ sucV α ⟫` | bounded (small presentation), body unbounded | `leastExistsˢ LC.w (idEquiv _)` with `sr` copies; stability `stableInjL` |
| `L/GCH/BelowSuccessorCardinal:67,278` `byCases Ex` | classical decision | `Ex = ∃ γ ∈ a. InjL α' γ` into the goal `InjL α' κ` | goal stable | no decision: the goal `InjL α' κ` is stable (`stableInjL`); under its negation `α'` is a cardinal, which `not-card` refutes. `Ex` is deleted. |
| `L/GCH/HullCounting:2850` `leastOrd … nr` | small copies for the least stage | `HoldsAt n σ = ∃ F ∈ Lset σ. InjCode F (hullStep n) κ` | sheaf ∃ over `L`, stable body | copies `sr` of `HoldsAt n σ`, stable by `stable∃L` with `stable∈` and `stableInjCode`; `leastOrd` unchanged |
| `L/GCH/Theorem:94-107` `sheafModelL` | assembly | | | deleted; `L⊨GCH : GCHStatement (L⊨ZF ds Ω♯r)` |

No other direct use: `grep` of every `nr` token outside imports and module headers in `src/L`,
`src/V`, `src/FOL`, `src/Origin.lagda.md` gives exactly the seven lines above
(`CardinalAbove:644,657`, `BelowSuccessorCardinal:67`, `WellOrder/Base:476`,
`CardinalRepresentative:228`, `Assembly:322`, `HullCounting:2850`, `LeastWitnessMap:269`).

## 2. `GCHStatement` and the model

`GCHStatement` (`L.GCH`) is stated for a model of ZF over the constructible structure and reads
only its power-set operation `𝒫`. Change: the model is one of the stable reading,
`FOL.ZFModel Stable.𝒮ʟ stableTruth` (the vocabulary of `L⊨ZF`), instead of
`FOL.ZFModel 𝒮ʟ sheafTruth`. The carrier is the same type, and the body of the statement is
unchanged (the internal notions `IsOrd`, `IsCardinalL`, `SuccCardL`, `InjL` and the outer sheaf
existential stay in the sheaf reading, as the internal chapters of L do; by `agree` the two
readings coincide on `L`).

The chain that uses the model (`L.GCH.Assembly`: `SuccIntoPower`, `zStrongest`, `z-strongest`,
`stage-landing`, `power-into-succ`, `gch-from-internal-bill`; `L.GCH.SuccessorIntoPowerSet`:
`into-power`, `Cantor`, `succ-into-power`) takes the stable model. The two places that read the
power-set specification (`z-strongest.y⊆κ`, `into-power`) convert memberships with
`Stable.∈←`/`∈→`, as `L.Model.liftL` does. `agree` itself is not needed: only the atomic power-set
specification is read.

## 3. Module parameters after M4

- `ds` replaces `nr` in `L.CardinalAbove` and in the 21 `L.GCH.*` chapters that took `nr`; each
  consumes `ds` transitively (all import `ds` chapters) and `Ω♯r`. The 66 bridge imports become
  plain `ds` arguments.
- `L.WellOrder.Base` takes no assumption (its module `Least` is deleted).
- `L.GCH.Theorem {ℓ} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)`.
- `NullResizing` remains a module parameter in no chapter outside `Base.*`. It still occurs in
  `V.Description` as the theorem `NullResizing→Description` (M5 decides its place).

## 4. New names

`stableInjCode`, `stableInjL` (`L.InjectionComposition`); `image`, `image-β`, `image-ord` and the
private `irr` (`L.CardinalAbove.Hartogs`; the glued collapse image); `goodCopy` (three local lemmas, in
`L.GCH.LeastWitnessMap`, `L.GCH.CardinalRepresentative.Search`, `L.GCH.Assembly.Reduce`);
`stableHoldsAt`, `copyAt` (`L.GCH.HullCounting`); the module abbreviations `Sh`, `SV` in
`L.GCH.Assembly` and `SV` in `L.GCH.SuccessorIntoPowerSet`. `isPropInjCode` moves from
`L.GCH.StageCountingTools` to `L.InjectionComposition` (needed by `stableInjL`). Deleted:
`WellOrder.Base.Least`, `Least.leastOf`, `CardinalAbove.nullGood`, `BelowSuccessorCardinal.Ex`,
`GCH.Theorem.sheafModelL`. No new name carries `⁺` or `ˢ`.

## 5. Implementation notes (added after the edits)

- Searches over a small carrier (`Assembly`, `CardinalRepresentative`) and over a stage
  (`LeastWitnessMap`) all use `leastExistsˢ` of `L.Choice.FiniteStageOrders` with `sr` copies of a
  stable predicate, as `L.Choice.Transversal` already did. No `ds` version of `WellOrder.Base.Least`
  was needed; the module is deleted and `L.WellOrder.Base` imports no resizing. Its theorem
  `leastExists` (decisions from an internal excluded middle hypothesis) has no consumer any more and
  is kept as a general statement (M5 may remove it).
- `CardinalAbove` uses `ds` twice, both as the sheaf property one level up: the `sr` copy of
  `¬ ¬ Good R` (through `Description→StableResizing`) and the gluing `glueSheaf ds`.
- `GCHStatement`: only the model type changed (from `FOL.ZFModel 𝒮ʟ sheafTruth` to
  `FOL.ZFModel Stable.𝒮ʟ stableTruth`); `agree` is not needed, because the chain reads only the
  power-set specification, converted with `Stable.∈←`/`∈→`.
- Prose: the parameter sentence "the other, null resizing, is not needed here" of the 41 chapters
  that take `Ω♯r` alone (36 in L, 5 in V) now names the description principle; in the eight of them
  that precede `V.Description` the term is an explicit `term-ref`. `L.Definability` no longer
  attributes its small copies to null resizing (they come from bounded quantifiers, as its code
  shows). `L.WellOrder.Base` marks `small copy` and `internal excluded middle` explicitly, since
  `Base.InternalLEM` is no longer among its prerequisites.
- Remaining mentions of `NullResizing` outside `Base.*`: the theorem `NullResizing→Description` in
  `V.Description` (not a parameter) and `src/README.md` (outside this wave's writable paths; M5).
