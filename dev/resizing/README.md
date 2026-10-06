# V𝔅 ⊨ classical ZF + Collection (research, `research/resizing`)

Temporary research development following `~/Agentic/fusion-plan-notes.md`
(fusion plan, layer L0 and the first L3 step). It is independent of `src/`.
It is plain `.agda` and depends only on cubical 0.9.

## Main theorem

`Model.V𝔅⊨ZF : ΩResizing (ℓ-suc ℓ) ℓ → isClassicalZFModel`

The only hypothesis is `ΩResizing (ℓ-suc ℓ) ℓ`. It has the same shape as
Bedrock's `Base.Impredicativity`. The development uses no LEM, no form of
choice, no postulate, no termination pragma and no hole. Every file checks
under `--safe`.

`isClassicalZFModel` is a counterpart of Bedrock's `FOL.ZFModel.isZFModel`.
Truth values are null propositions `TV ℓ = NProp ℓ (ℓ-suc ℓ)`. The record
has these fields:

| Field | Content |
| --- | --- |
| `excluded-middle` | `γ ⊨ φ ∨̇ ¬̇ φ` for every formula (the semantics is classical) |
| `extensional` | constructive, no resizing |
| `foundation` | ∈-induction for every null predicate (classical schema form) |
| `hasEmpty`, `hasPair`, `hasUnion`, `hasPower` | `isContr (SetOf …)` |
| `hasSeparation` | for every formula. `Constructions.separate` accepts any null predicate. |
| `numeral`, `hasInfinity` | ω = {numeral n}, read with the sheaf existential (avoids the Markov trap) |
| `hasReplacement` | needs only ¬¬-existence (`∃ᶜ`) and uniqueness. The values come from `extract`. |
| `hasCollection` | new compared with Bedrock: least rank by `least`, then a union of stages `V_{α+1}` |

## Files

| File | Content |
| --- | --- |
| `Null`, `VB`, `VBExt`, `Sharp`, `USheaf` | Layer 0, copied verbatim from Appendix A of the notes (do not edit) |
| `Resizing` | `ΩResizing`, codes `Ω`, `decode`, and per-proposition `rsz` |
| `Logic` | `TV`, the connectives on null propositions, `∈-ind` for null predicates |
| `Universe` | additions on top of `USheaf`: null props ↔ sheaves, `isSheafV𝔅`, `caseSheaf` and `caseU` (classical case distinction into types) |
| `Presentation` | `elimProp` with a glue case. Proves that `Mem v` is essentially small; this is a proposition by univalence. Gives the canonical `⟪ v ⟫`, `mem` and `represents`. |
| `Constructions` | pair, `⋃ᶠ`/`⋃`, separation, `𝒫`, succ, numerals, ω, and their membership specifications |
| `Recursion` | `R v = ⋃_{y∈v} G (R y)` by direct HIT recursion into V𝔅; `rank`, `Vh` |
| `Ordinal` | ordinals, `rank-ord`, trichotomy (classical inside 𝔅), `LeastOrd.least` |
| `Collection` | the bounding lemma `y ∈ Vh (succ (rank y))`, Collection, Replacement |
| `Semantics` | Bedrock-style syntax, the ¬¬-valued `_⊨_`, excluded middle, double negation |
| `Model` | the record and `V𝔅⊨ZF` |

## Key definitions

`USheaf` (layer 0) is the authoritative source of `isSheaf`, `U¬¬` and
`isSheafU¬¬`. Its `U¬¬ ℓ₀ ℓ` has carriers in `Type (ℓ-max ℓ₀ ℓ)`, so gluing,
which is a Π over a dense `P`, stays inside the universe. `Universe` only adds
consumers of these definitions.

## Layer 1: first-order hyperdoctrines (notes §10)

| File | Content |
| --- | --- |
| `L1/Hyperdoctrine` | the interface; formula interpretation; the substitution lemma; `Definable` and its closure combinators; fibre algebra (Frobenius, distributivity, `∀≡¬∃¬` for Boolean fibres); `Morphism` with the class-parameterized `preservation` (exact) and `preservation-up` (one-sided); `∀-from-∃` and `Elementary` (Boolean fibres plus the Tarski–Vaught condition give preservation of every formula) |
| `L1/Semantic` | `TruthValues` over a carrier S (∃/∀ along S only, eliminators only into truth values). Builds the semantic hyperdoctrine `P n = (Fin n → S) → Ω`, a `FormulaPredicate` and `definable→fp`. Proves the Vec-based satisfaction `⊨ᵥ` and its agreement with `⟦_⟧` once for all instances. |
| `L1/NegNeg` | **acceptance 1**: Ω¬¬ semantics of V𝔅; `agrees` with `Semantics._⊨_`; Boolean under `ΩResizing` (module parameter). Also `SubclassTransfer`: the Ω¬¬ counterpart of `SatTransfer` between subclasses of V𝔅, which needs only `ΩResizing`. |
| `L1/Abs0` | **acceptance 2**: Bedrock's `abs₀` from `preservation` at class `Δ₀` (`abs₀≡Bedrock`); also `σ₁-up` from `preservation-up` at `Σ₁`, and `fromBedrock : FOL.Semantics.FormulaPredicate → ...` |
| `L1/SatTransfer` | Bedrock's `SatTransfer.Along.agree`, with identical hypotheses (`at∈`, `at≐`, `Witness`) and conclusion, generalized from `𝒮ᵥ` to any `ZFStructureₕ`. It is derived from `Elementary.elementary`: `Witness` is the Tarski–Vaught condition, and LEM serves only to make the hProp fibres Boolean. |
| `L1/Toy` | **acceptance 3**: fibres = the two-element Boolean algebra, reindexing = id, ∃ = ∀ = id |

How the design meets the four requirements of §10.3:

1. **Quantifiers.** Fibres need only ∃ ⊣ wk ⊣ ∀ along projections, with
   Beck–Chevalley. No joins over arbitrary host types are required. In
   `TruthValues` this is ∃/∀ over the carrier only.
2. **Definability.** `Definable a = Σ φ, ⟦ φ ⟧ ≡ a` is closed under all
   connectives, both quantifiers and reindexing (by `sub-lemma`). For
   semantic instances, `FormulaPredicate` mirrors Bedrock's record, and
   `fromBedrock` converts the existing ones.
3. **Formula classes.** The preservation theorems take a class `C` and a map
   `C φ → Obligation φ`. The obligations are commutation with the quantifiers
   that occur in φ.
4. **Levels.** The interface has independent explicit levels: `ℓK` for
   constants, `ℓP` for fibre elements and `ℓ≤` for the order. The instances
   use (ℓ+2, ℓ+1) for Ω¬¬, (ℓ+1, ℓ) for hProp and (0, 0) for the toy. Nothing
   forces the fibres above the carrier.

Probe findings for the refactor:

- **Boolean is a property, not part of the core.** Bedrock's semantics is
  hProp-valued and therefore intuitionistic, so `abs₀` and `σ₁-up` are
  instances of the Heyting-level theorems. Only Ω¬¬ (and later B) is Boolean.
- **One constant type per morphism is enough.** The target interprets the
  constants through the map, `ι = g`. With this, `SatTransfer` fits
  `Morphism` without its `mapFo` and renaming lemmas: `Witness g` is the ∃
  obligation, the restriction pattern is the same as in `abs₀`, and
  `K5.Truth` (`sat ≡ Uof ∘ val`) is a morphism into hProp whose ∃
  obligation is join-prime.
- **Where LEM enters `SatTransfer`.** Its ∀ case uses `dne`. `∀-from-∃`
  proves that in Boolean fibres the ∀ obligation follows from the ∃
  obligation at the negation. So the only use of LEM in `L1/SatTransfer` is
  `hProp-classical`, which makes the hProp fibres Boolean. In Ω¬¬ fibres
  that step needs only `ΩResizing`. `NegNeg.Classical.SubclassTransfer`
  checks this: Tarski–Vaught implies elementarity, with no LEM.
- **Literal cross-check of `SatTransfer` not done.** `L.GCH.SkolemHull`
  imports a large part of the `L.*` closure, so the generic version is not
  compared with Bedrock's by import. It states the same types with `𝒮ᵥ`
  generalized; instantiating it at `𝒮ᵥ` gives Bedrock's statement.
- **Not covered yet** (notes §2.4): closure of `Definable` under internal
  recursion and the least-element operator. These need model-specific
  structure.
- **Cost.** A clean check of layer 0, `V𝔅 ⊨ ZF`, layer 1 and the Bedrock
  modules it imports takes about 5–6 s, with a peak RSS of about 500 MB.
  `FOL.Semantics` imports `Base.Classical` for the *definition* of LEM; no
  module here assumes it.

## Notes and open points

- **Host-level `Acc` is not claimed.** `foundation` is ∈-induction for null
  predicates. This is enough for all classical reasoning, including `least`:
  the `Least` module of the notes needs `WellFounded _<_`, but here
  `LeastOrd` uses only the null schema. Whether `Acc _∈ₜ_` itself holds
  without LEM is open. In the glue case, ∈-induction needs `Acc` to be null.
  This bears on the notes' claim that V𝔅 is in the "Transitive layer".
- `opaque` is essential. Before `⟪_⟫`/`mem` and the Collection/Replacement
  constructions were made opaque, `Collection` ran for more than 10 minutes
  and `Model` ran out of an 8 GB heap: membership in `sett` reduces and
  unfolds the `extract`/`small` terms. With `opaque`, the whole development
  checked from scratch in about 2 s, with a peak RSS of about 300 MB
  (before layer 1 was added).
- Not done yet: a first-order statement of Foundation (an ∈-minimal element),
  the formula form of Infinity, and the two model layers (Ordinary and
  Transitive). The hyperdoctrine of layer 1 replaces the `TruthAlgebra` idea
  of the notes (§10).

## Checking

```sh
cd dev/resizing && ./check.sh Everything.agda   # layer 0, V𝔅 ⊨ ZF, layer 1
```

`check.sh` uses the main checkout's compiler `_build/outcrop-agda/bin/outcrop-agda`,
this worktree's `src/` (for `FOL.*`), the cubical-0.9 dependency, and `GHCRTS="-A64m -I0 -M8g"`. It passes Bedrock's
flags. Interfaces go to the ignored `_build/` of this worktree.
