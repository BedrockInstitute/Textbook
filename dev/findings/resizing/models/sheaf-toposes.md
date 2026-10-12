# Sheaf toposes mentioned as models and countermodels

Status: 2026-10-12, [E] throughout: candidates named during the resizing
investigation (2026-10-09 and 2026-10-12), none constructed or checked item by
item for the book's type theory (HITs, `--guardedness`, induction-recursion).
Compare [kripke-constant-small-universe.md](kripke-constant-small-universe.md),
which is worked out in more detail.

| Topos | What it is claimed to witness | Reservation |
| --- | --- | --- |
| `Sh(ℝ)`, sheaves on the real line | Ω⁺-resizing (all four cells of the [resizing map](../principles/resizing-map.md)) with the failure of De Morgan's law, so the book's atoms imply neither `WLEM` nor `LEM`; confidence 85 percent | the subobject classifier is small in a topos model, and De Morgan fails there, which is standard [L: Johnstone, Elephant, D4.6]; the transfer to Cubical Agda needs a cubical sheaf model with the book's HITs and guardedness, not checked |
| `Sh(Spec ℤ)` with a constant small universe | refutes `DNS♯` through the closed points and validates `Description` | the constant small universe is closed under Π only for a locally connected space; argued in [kripke-constant-small-universe.md](kripke-constant-small-universe.md), "The obstruction this family reveals" |
| sheaves on an extremally disconnected space | would refute `Description` (regular opens are clopen, locally constant functions with infinitely many values do not glue) | not locally connected, so its constant universe is not closed under Π: the candidate fails at the universe, not at the atoms |
| any topos model (presheaf, sheaf, type-theoretic model topos) | validates propositional resizing, hence `nr`, hence every principle below it | useless for separating `nr` from the weaker principles; a separation needs a classical small level with a non-classical large level (model K) or a predicative small level |

The first row records the old questions Q6 and Q7 of the resizing
investigation (2026-10-09): "the book's assumption implies neither `WLEM`
nor `LEM`" and "`nr`, `Ω♯r` and the like imply neither". Both are
believed to hold with the reservation stated; they are not open questions in
the sense of [open-questions.md](../open-questions.md), since the expected
answer and its witness are known, but the witness is unverified for this type
theory.
