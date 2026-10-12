# Classical set theory over a constructive metatheory: a two-principle design

Status: 2026-10-12. A design guide for formalization projects that build models of classical
set theory (ZF, ZFC, an inner model such as L) inside a constructive univalent metatheory
(homotopy type theory, Cubical Agda or similar) without assuming excluded middle or choice in
the metatheory. It records a design that needs exactly two principles beyond the type theory,
how to explain them, and the pitfalls met on the way. It is independent of any particular code
base; the results marked as checked were checked in Cubical Agda (`--safe`) in one such
project, and those marked as estimates were not.

Marks: **[checked]** machine-checked; **[estimate]** an argument or a model sketch, not
checked; **[literature]** quoted from a cited source.

## 1. The problem

A classical model needs classical logic for its truth values, but the metatheory has none. The
usual move is to read the model's logic inside the double-negation (¬¬) sheaves, where
classical logic holds internally. Two costs remain:

- **Size.** Truth values of a model whose carrier lives at universe level `ℓ+1` live one level
  up from the propositions that test them; comparing them needs copies one level down.
- **Existence.** A set that the model describes uniquely "up to double negation" need not exist
  as data, while inner-model constructions (least stages, least witnesses) and Replacement need
  it as data.

The design below assigns one principle to each cost and nothing else.

## 2. Vocabulary

Fix a level `ℓ`; write `ℓ⁺` for the next level.

| Notion | Meaning |
| --- | --- |
| irrefutable proposition | `P` with `¬¬P` |
| null proposition at level `k` | `Q` such that for every irrefutable `P : hProp k`, `(P → Q) → Q` |
| `Ω¬¬ k` | the propositions at level `k` that are null at level `k`, equivalently ¬¬-stable |
| sheaf at level `k` | a type `X` such that for every irrefutable `P : hProp k` the constant map `X → (P → X)` is an equivalence |
| `isSheaf⁺ X` | for `X : Type ℓ⁺`, being a sheaf at level `ℓ⁺` ("a sheaf one level up") |
| stable identity | `¬¬(x ≡ y) → x ≡ y` for all `x y` |
| `Extraction X` | for every predicate `φ : X → Ω¬¬ ℓ⁺` with at most one solution and `¬¬∃ y. φ y`, a solution as data |
| copy | `hasSize ℓ P`: a proposition at level `ℓ` equivalent to `P` |
| essentially small | `isEssSmall A`: a type at level `ℓ` equivalent to `A` |

## 3. Logic is free (no principle)

1. **Same-level classical logic.** For truth values in `Ω¬¬ k` tested by irrefutable
   propositions of the same level `k`, internal excluded middle holds with no assumption, and
   the sheaf existential coincides with `¬¬∃` [checked].
2. **The stable reading.** Take the model's truth values to be `Ω¬¬ ℓ⁺`, tested at their own
   level `ℓ⁺`. Use `∧`, `⇒`, `∀` as usual and the double-negation forms `∨ = ¬¬⊎`, `∃ = ¬¬Σ`;
   these are equivalent to the same-level sheaf connectives and keep the truth values at level
   `ℓ⁺` (the sheaf existential itself would land one level higher). Excluded middle holds for
   every truth value, again with no assumption [checked].

The alternative reading, truth values at `ℓ⁺` tested by propositions of level `ℓ`, makes
internal excluded middle exactly as strong as a resizing principle (below, `NullResizing`)
[checked]. Prefer the stable reading: it moves every cost out of logic.

## 4. Size: the grid of resizing principles

Ask three questions of a universe of truth values, for all propositions and for the stable
ones:

| | Is it Bool? | Is it invariant one level up? | Is it small? |
| --- | --- | --- | --- |
| all propositions | `LEM` (`hProp ≃ Bool`) | `PropResizing` (the lift `hProp ℓ → hProp ℓ⁺` is an equivalence) | `ΩResizing` (`hProp ℓ` essentially small) |
| stable propositions | `WLEM` (`Ω¬¬ ≃ Bool`) | `StableResizing` (the lift `Ω¬¬ ℓ → Ω¬¬ ℓ⁺` is an equivalence) | `Ω¬¬Resizing` (`Ω¬¬ ℓ` essentially small) |

- In each column the top row implies the bottom row; in each row excluded middle implies both
  resizings of its row (across levels by lowering `LEM ℓ⁺` to `LEM ℓ`) [checked].
- The first column is not provable and is not assumed; it is the familiar anchor. The middle
  and right columns of the top row are the principles of the literature [literature: de Jong and
  Escardó, *On small types in univalent foundations*, LMCS 19(2), 2023; their Ω¬¬-resizing is the
  bottom-right cell].
- Each characterization "is an equivalence" ⟺ principle is short [checked].
- A warning about decompositions: every top-row principle is equivalent to its restriction to
  irrefutable propositions alone (`¬¬P → P` for all `P` gives `LEM`; copies of all irrefutable
  propositions give `PropResizing`; smallness of the type of irrefutable propositions gives
  `ΩResizing`), because `P ⊎ ¬P` is irrefutable and `P` is recovered from it [checked]. So the
  only principles strictly below the top row in each column are the stable ones. Do not look for
  an "outer part" principle that complements the stable row: it collapses to the top row.

**The size principle to assume is `Ω¬¬Resizing`** (bottom right). It gives small codes for the
model's atomic truth values and pays for Union, Power Set and the construction of L.

## 5. Existence: the sheaf lift

The middle column has a second reading that turns it into a statement about objects:

| Object `X` | `isSheaf⁺ X` is equivalent to | Status |
| --- | --- | --- |
| `Ω¬¬ ℓ` (the small truth values) | `StableResizing` | [checked] |
| the model's carrier `V` (the ¬¬-sheaf cumulative hierarchy) | **`Description`**, by definition | assumed |
| every set at level `ℓ⁺` with stable identity that is a sheaf at level `ℓ` (uniformly) | `NullResizing`: every proposition at level `ℓ⁺` that is null at level `ℓ` has a copy | [checked] |

- For a set with stable identity, `isSheaf⁺ X ⟺ Extraction X` [checked]: being a sheaf one level
  up is the same as "a uniquely described element exists". The same-level version (sheaves
  admit definite descriptions) costs nothing [checked]; the lift is the whole content.
- Implications: `PropResizing → NullResizing → Description → StableResizing` [checked]. The
  second step instantiates the uniform lift at `V`; the third embeds `Ω¬¬ ℓ` into `V` as the
  sets `{∅ | P}`.
- `Description` is strictly weaker than `NullResizing` [estimate: a Kripke model over `(ℕ, ≥)`
  with a constant small universe satisfies `StableResizing`, `Ω¬¬Resizing` and `Description` and
  refutes `NullResizing`].

**The existence principle to assume is `Description`**: the cumulative hierarchy is a sheaf one
level up, equivalently every set described uniquely up to double negation exists. It is not a
resizing principle and not a statement about logic; it is a property of the carrier.

## 6. The assumption and its ledger

Assume `(Description) (Ω¬¬Resizing)`. `StableResizing` is derived from `Description` and passed
to the parts that need only it. A ledger per axiom, proved in code by a weak-model record, a
lift record and an assembling step, keeps the accounting honest.

| Axiom of `V ⊨ ZF` (stable reading) | Consumes | Status |
| --- | --- | --- |
| extensionality, empty set, pairing, foundation | nothing | [checked], foundation by the carrier's own induction |
| infinity | nothing | [estimate] |
| separation for every formula | `StableResizing` | [checked]; separation by every stable predicate implies `StableResizing` [checked] |
| union, power set | `Ω¬¬Resizing` | [checked] |
| replacement (internal hypothesis, data conclusion) | `Description` | [checked] through the data form of collection below |

For L and similar inner models: the construction consumes `Ω¬¬Resizing`; least stages and least
witnesses as data, reflection, choice through a definable well-order and GCH consume
`Description` (least elements of ¬¬-inhabited stable classes of ordinals exist as data
[checked]); the small copy needed for the power set consumes `StableResizing` [checked for the
pattern].

## 7. Pitfalls

1. **Replacement's hypothesis.** If the record states Replacement with a data hypothesis
   ("for every member there is a contractible type of values"), it is free on the carrier, but
   in the stable reading it is strictly weaker than the first-order schema, whose hypothesis is
   internal (`∀ x ∈ a. ∃! y. φ`, with `∃ = ¬¬Σ`). State the hypothesis internally. The schema is
   then exactly the principle "a member-indexed family of ¬¬-represented sets is ¬¬-collected
   by a set" (call it ImageShift) [checked], which `Description` implies [checked]. Without the
   size principles ImageShift does not give `Description` [estimate, a Kripke fork model]; with
   them it is open. Assuming ImageShift instead of `Description` amounts to assuming Replacement
   itself, and the inner-model proofs that use least witnesses as data then have to be redone
   inside the ¬¬ logic, where ambient recursion over ¬¬-steps needs a double-negation shift over
   ℕ that fails in natural models [estimate].
2. **Do not change the carrier to its ¬¬-completion.** Replacing the cumulative hierarchy by its
   truth-value-level ¬¬-sheafification (classes that are ¬¬-singletons) makes extraction free
   for single elements, but Replacement on the completion is again ImageShift [checked], the
   completion lives one universe level up, and members of completed sets are only ¬¬-images.
   Under `Description` the completion map is an equivalence, so nothing is gained.
3. **Do not mix test levels in one principle family.** A principle about level-`ℓ⁺`
   propositions tested by level-`ℓ` propositions and one tested at their own level look alike
   and are not; naming them by what they give copies of ("null" at a stated level versus
   "stable") keeps them apart.
4. **Uniform versions collapse.** "Every ℓ-sheaf set with stable identity is a sheaf one level
   up", "extraction for every such set", and "every level-`ℓ⁺` proposition null at `ℓ` is
   stable" are each equivalent to `NullResizing` [checked]. A principle is weaker only when it
   names one carrier.
5. **Universe bumps.** A gluing constructor along level-`ℓ⁺` propositions cannot be added to a
   level-`ℓ⁺` inductive type; the type moves up and the problem recurs [checked, a universe
   error]. This is why existence is assumed, not constructed.
6. **Performance.** Stable atoms (`∈`, `≈` read in `Ω¬¬ ℓ⁺`) that stay transparent and are
   copied through module applications can exhaust memory; sealing them where they are defined,
   with their specification inside the seal, brought one check from an 8 GB wall to one second.

## 8. Suggested exposition

Three chapters, each answering one question and ending with one summary figure, then one figure
that joins the three:

1. **Double-negation sheaves.** Tests (irrefutable propositions), null propositions, sheaves, the
   sheaf existential, case distinction into sheaves, the universe of sheaves, definite
   description at a single level. Figure: tests on top; propositions and types side by side; rows
   for definition, construction, elimination.
2. **Internal classical logic.** What needs no principle and what does: same-level excluded
   middle; external `LEM`, `WLEM` and their "is Bool" characterizations (not provable, the
   contrast); reasoning with a given copy; the stable reading one level up; extraction one level
   up and its equivalence with `isSheaf⁺`. Figure: rows logic and extraction, columns same level,
   with a copy, one level up; an extra row for the external principles.
3. **Resizing principles.** Essential smallness; the chain `Bool → truth values at ℓ → truth
   values at ℓ⁺` for all and for stable propositions; the grid of section 4 with its
   implications; the sheaf lift of section 5 in the middle column; the assumption. Figures: the
   chain; the middle column with copies on one side and sheaf lifts on the other; the grid with
   the middle column expanded.

The carrier-specific principle (`Description`) is stated where the carrier is defined.

## 9. Open questions

| Question | Assessment |
| --- | --- |
| With `StableResizing` and `Ω¬¬Resizing`, does ImageShift give `Description`? | open, 85 % no |
| Do `StableResizing` and `Ω¬¬Resizing` give ImageShift or `Description`? | open, 70 to 75 % no; in presheaf and sheaf models with a small universe pulled back from a resizing level, `StableResizing` forces `Description`, so a countermodel must be predicative at the small level (candidate: cubical assemblies with predicative universes) |
| Does `Description` give `Ω¬¬Resizing`? | not studied |
| Is `StableResizing` independent of `Ω¬¬Resizing` in the other direction? | `Ω¬¬Resizing ⇏ StableResizing` [estimate, model]; the converse is open |

## References

- T. de Jong, M. H. Escardó, *On small types in univalent foundations*, LMCS 19(2), 2023,
  arXiv:2111.00482.
- E. Rijke, M. Shulman, B. Spitters, *Modalities in homotopy type theory*, LMCS 16(1), 2020
  (null types and the universe bump of sheafification).
- A. Swan, *Oracle modalities*, arXiv:2406.05818 (the 0-truncated ¬¬-sheafification and its
  universal property).
- T. Uemura, *Cubical assemblies, a univalent and impredicative universe and a failure of
  propositional resizing*, TYPES 2018, arXiv:1803.06649 (the open predicative case relevant to
  the countermodel question).
- S. Mac Lane, I. Moerdijk, *Sheaves in geometry and logic*, chapter V (the associated sheaf of
  a separated object).
