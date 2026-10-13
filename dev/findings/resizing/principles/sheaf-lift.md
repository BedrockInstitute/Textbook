# The sheaf lift: one question, several carriers

Status: 2026-10-12. Probe: [SheafLift.agda](../probes/SheafLift.agda). Related:
[description-and-replacement.md](description-and-replacement.md),
[resizing-map.md](resizing-map.md), [stable-reading.md](stable-reading.md).

## The question

For a type `X : Type (ℓ-suc ℓ)`, ask whether it is a ¬¬-sheaf for the irrefutable propositions
of its own level, `isSheaf (ℓ-suc ℓ) X` (`Base.DoubleNegationSheaf`). The condition lowers:
`isSheaf (ℓ-suc ℓ₀) X → isSheaf ℓ₀ X` (`lowerSheaf`) [C], so a sheaf one level up is in
particular a sheaf at `ℓ`, and the question is whether the sheaf property lifts.

## Instances

| Carrier | Sheaf one level up is equivalent to | Evidence |
| --- | --- | --- |
| `Ω♯ ℓ` (small truth values) | `StableResizing ℓ` | `sr⟺sheafΩ♯` [C] |
| `V♯` (the cumulative hierarchy) | `Description` (by definition; equivalently `Extraction V♯`) | [C, Description D1] |
| every stable-identity ℓ-sheaf set, uniformly | `NullResizing ℓ` | `UniformCollapse` U2 [C] |
| `Ω⁺`-valued classes and their stable subclasses | holds with no assumption | `Description` D4 [C] |
| `hProp ℓ` | `LEM ℓ × StableResizing ℓ` | `sheafHProp⟺lem×sr` [C] |
| `Ω♭ ℓ` | `LEM ℓ` (and so does `isSheaf ℓ (Ω♭ ℓ)`) | `sheafΩ♭⟺lem` [C] |

The first three rows are one definition applied to growing carriers, `Ω♯ ℓ` embedded in `V♯`
as the truth-value sets `{∅ | T}` (`Ω♯≃TV`) [C], and `V♯` among the stable-identity ℓ-sheaf
sets. The principles grow with them: `nr → Description → sr`, now also
`nr → Description → isSheaf (ℓ-suc ℓ) (Ω♯ ℓ) → sr` arrow by arrow
(`description→sheafΩ♯`, `sheafΩ♯→sr`, `description→sr''`) [C], and directly
`nr→sheafΩ♯` [C]. `Description ⇏ nr` in model K [E].

The last two rows show that the carriers outside the sheaf do not give propositional resizing:
on `hProp ℓ` and `Ω♭ ℓ` the lifted condition separates `⊤` from any proposition an irrefutable
one implies, which is double-negation elimination at `ℓ`, that is `LEM ℓ` (`Base.InternalClassical`).
Propositional resizing (equivalently `IrrefutableResizing`, see the resizing map) implies `nr`
and hence every row above, but is not the sheaf lift of any of these carriers [E].

## The generic step

`Separated.sr` [C]: a carrier `X` of level `ℓ-suc ℓ` that glues along irrefutable propositions
of its own level (`Sheaf⁺ X`), with two points and a predicate `S : X → hProp ℓ` true at one and
false at the other, gives `StableResizing ℓ`. For a stable `A` one level up, glue the two points
along the irrefutable proposition `A ⊎ ¬A`; `S` at the glued point is the small copy of `A`, and
the backward direction uses the stability of `A`. No extraction, no stable identity and no
separate distinctness proof are needed. Instances: `Ω♯ ℓ` (`⊤♯`, `⊥♯`, `S = fst`), `V♯` under
`Description` (`{∅}`, `∅`, `S = ∈-small ∅`, which reproduces `description→sr`), `hProp ℓ`.

## Transport

`isSheafEquiv : X ≃ Y → isSheaf ℓ₀ Y → isSheaf ℓ₀ X` [C]. With `liftΩ♯ : Ω♯ ℓ ≃ Ω♯ (ℓ-suc ℓ)`
under `sr` (`StableResizing→isEquivLiftΩ♯`, in src) and the free sheaf property of
`Ω♯ (ℓ-suc ℓ)` at its own level (`isSheafHProp♯`), this gives `sr→sheafΩ♯`.

Not probed: carriers of level `ℓ+2`, such as `Ω♯⁺ ℓ`.
