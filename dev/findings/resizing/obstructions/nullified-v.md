# V♯ is not the nullification of V

Date: 2026-10-14. Probe [NullifiedV.agda](../probes/NullifiedV.agda) (`--safe`, `check.sh` exit 0, 3 s
against the staged source of 2026-10-13).

## Question

The sheaf hierarchy `V♯` is a dedicated HIT: the constructors of the HoTT-book hierarchy `V`
(`sett`, `seteq`, truncation), with the truncated witnesses of `seteq` replaced by the sheaf existential
`∥_∥♯[ ℓ ]`, plus `glue`, `glue-β` and `sep`, which make it a sheaf for the irrefutable propositions of
level `ℓ`. A reader may take the gluing constructors for an ad hoc device. The canonicity question asked
whether they are explained by one universal property of the library: is `V♯` the nullification `○V` of
the cubical library's `V` at the family of irrefutable propositions of level `ℓ`
(`Cubical.HITs.Nullification`, Rijke, Shulman and Spitters 2020)? If so, `V♯` would be "the
¬¬-sheafification of `V`" as a type, with no choice made.

## Verdict

1. The comparison exists. The book's `isSheaf ℓ` is the library's `isNull` for that family
   (`isSheaf→isNull`, `isNull→isSheaf`), so `V♯` is `○`-modal, the canonical `ι : V → V♯`
   (`sett ↦ sett`, `∥∥₁ ↦ ∥∥♯`) extends to `ι̂ : ○V → V♯`, and `ι̂ ∘ η = ι` definitionally.
2. `ι̂` is not provably injective, so `V♯ ≃ ○V` is not provable. Injectivity of `ι̂` implies the double
   negation shift at level `ℓ` (`injective→Shift`): for every `A : Type ℓ` and `Q : A → hProp ℓ`,
   `(∀ a. ¬¬ Q a) → ¬¬ ∀ a. Q a`. Over `ℕ` this is DNS (`injective→DNS`, `equiv→DNS`), which fails in the
   topos of sheaves on ℚ (countably many dense opens with empty intersection: each `¬¬ Uₙ` is everything,
   `¬¬ ⋂ Uₙ` is empty), so no proof exists in homotopy type theory, and for Cubical Agda the same
   caveat applies as for the other sheaf-model refutations of this directory.
3. The reason is the one behind the stable reading: `○` does not commute with `Π` over small types. A
   `V♯`-set presented by `ix : X → V♯` has no local presentation `X → V` in `V`; equivalently, two
   `V`-sets whose members agree pointwise up to `¬¬` are equal in `V♯` but not locally equal in `V`.
   `V♯` is the sheafification of `V` as an algebra for the small-powerset functor (the initial
   ZF-algebra of the ¬¬-subuniverse, in the sense of Joyal and Moerdijk), not as a type.

## The argument of (2)

| Step | Probe name | Content |
| --- | --- | --- |
| sets | `X A`, `Y A Q` | `X A = { {∅} : a ∈ A }` and `Y A Q = { {∅ ∣ Q a} : a ∈ A }` in `V` |
| in `V♯` | `one≡`, `ιX≡ιY` | `{∅ ∣ P} = {∅}` under `P`, so under `¬¬ Q a` the sheaf existential of `seteq` is satisfied: `ι (X A) ≡ ι (Y A Q)` with no assumption |
| in `○V` | `locallyEqual`, `η≡→¬¬≡` | "locally equal to `x`" is a null proposition, so it extends along `η` by `N.rec` into `hProp♯ ℓ (ℓ-suc ℓ)` (`isSheafHProp♯`); `η x ≡ η y` gives `¬¬ (x ≡ y)` |
| in `V` | `X≡Y→Q` | `{∅ ∣ Q a} ∈ Y A Q`, hence `∈ X A`, hence `= {∅}`, hence `∅ ∈ {∅ ∣ Q a}`, hence `Q a` |
| together | `injective→Shift` | injectivity of `ι̂` turns `ι (X A) ≡ ι (Y A Q)` into `¬¬ (X A ≡ Y A Q)`, hence `¬¬ ∀ a. Q a` |

The shift proved here quantifies over arbitrary small propositions; the `DNS♯` of
[description-and-replacement.md](../principles/description-and-replacement.md) quantifies over null
propositions one level up. Neither is recorded as implying the other, and whether model K refutes the
shift at level `ℓ` is not recorded; the refutation above uses a different model.

## Consequence for the exposition

The canonicity statement that holds is the one the HIT already states: `V♯` is the hierarchy `V` of the
HoTT book interpreted in the subuniverse of sheaves, with `∥_∥₁` interpreted as `∥_∥♯[ ℓ ]` and
`glue`/`sep` spelling out that the result lies in the subuniverse. That is a sentence for the intro of
`V.Hierarchy`, not a theorem to add. The sentence "`V♯` is the sheafification of `V`" should not be
written: as a type it is false, and the probe shows where it fails.

A positive refinement remains open: the sub-HIT of `V♯` whose index types are sheaves should be
equivalent to `V♯` (every `X → V♯` factors through the nullification of `X` with the same image). It
would show that `V♯` is literally the book's `V` built from sheaves, and it needs no assumption. It is
not needed for the ledger and is not scheduled.

## References

- Rijke, Shulman, Spitters, Modalities in homotopy type theory, LMCS 2020: nullification, lex
  modalities; the universe of null types is null for a family of propositions
  (`Cubical.HITs.Nullification.Topological`).
- Joyal, Moerdijk, Algebraic set theory, 1995: `V` as the initial ZF-algebra; sheafification of
  ZF-algebras is along the algebra structure, not along the carrier.
- Fourman, Sheaf models for set theory, 1980; Streicher, Forcing for IZF in sheaf toposes, 2009: the
  cumulative hierarchy of a sheaf topos is built from sheaves directly.
- E1 (`dev/resizing/stable-truth-2026-10-12/E1-single-reading.md`) and
  [strong-reading-under-description.md](../principles/strong-reading-under-description.md) for the
  reading of existentials that this failure explains.
