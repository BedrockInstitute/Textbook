# The strong reading of `V♯` under the description principle

Status: 2026-10-13, `research/resizing` at b2d14747. Probe:
[StrongReadingV.agda](../probes/StrongReadingV.agda) (exit 0, 8 s, interfaces of
`make typecheck` reused). Marks: [C] checked in Agda, [E] an estimate on paper;
the brief's `[checked]` and `[estimate]`.

Question (option D of `dev/resizing/stage3/TASKS.md`, section 21.4): can the model
theorems be stated in the strong (sheaf) reading again, with the assumptions
`(ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)` unchanged? For `L` this is known
(`L.Stage.stable∃L`, `L.ExistentialReflection.stable⊨`, `L.Model.agree`). This
note settles the case of `V♯`.

## 1. Main lemma: a sheaf existential over `V♯` with a stable body is stable [C]

`stable∃V` (probe, S2). Under `ds` and `Ω♯r`, for `A : V♯ → Ω♯⁺ ℓ` with
`¬¬ A y → A y` for every `y`,

```
¬¬ ∥ Σ[ y ∶ V♯ ] ⟨ A y ⟩♯ ∥♯[ ℓ ]  →  ∥ Σ[ y ∶ V♯ ] ⟨ A y ⟩♯ ∥♯[ ℓ ].
```

Proof idea, the argument of `stable∃L` with the rank in place of the constructible
stage:

1. **Stages** (probe, S1). `Vstage : V♯ → V♯` by `∈-rec` on the hierarchy,
   `Vstage x = ⋃ᶠ ⟪ x ⟫ (λ m → 𝒫V (Vstage (⟪ x ⟫↪ m)))`, sealed with its
   computation rule (S-1). `rankBelow : rank y ∈ᵗ α → y ∈ᵗ Vstage α` by
   `∈-induction` on `y`, for every `α`, with no ordinal hypothesis: a member `z`
   of `y` has `rank z ∈ᵗ rank y` (`rank-mono`), so `z ∈ᵗ Vstage (rank y)` by the
   induction hypothesis, hence `y ∈ᵗ 𝒫V (Vstage (rank y))`, and `rank y` is a
   member of `α`. The book supplies `rank`, `rank-mono`, `rank-ord` (`V.Rank`,
   parameterized by `Ω♯r`), `∈-rec`, `∈-induction` (`V.Hierarchy`) and `𝒫V`,
   `⋃ᶠ` (`V.Constructions`, `Ω♯r`). Missing was only `Vstage` and `rankBelow`
   (18 code lines).
2. **The least stage as data.** `Here σ = ¬¬ ∃ y. rank y ∈ᵗ σ × A y`, a stable
   predicate on `V♯`. From the hypothesis, `¬¬` some ordinal satisfies it (the
   successor of the rank of a witness, `suc-ord`, `self∈sucV`). Then
   `L.Stage.describeLeastOrd Here ds` gives the least such ordinal `α` as data:
   this is the D5 pattern, and it is the only use of `ds` beyond small copies.
   `describeLeastOrd` is generic over `V♯` (its module parameter is any
   `P : V♯ → Ω♯⁺ ℓ`); nothing of `L` enters.
3. **Bounding and gluing.** `X = ∥ Σ z. z ∈ᵗ Vstage α × A z ∥♯[ ℓ ]` has a small
   copy by `∃∈-small` (`V.Presentation`, `Ω♯r`) and the small copies
   `stable-small ds` of the stable body; a null proposition with a small copy is
   stable (`null→stableˢ`). `Here α` gives `¬¬ X` through `rankBelow`, so `X`
   holds, and `map♯` forgets the bound.

Consequently (probe, S3):

- `stable⊨`: the sheaf satisfaction `γ ⊨ φ` of every formula over `V♯` is stable
  [C]. Atoms by `stable∈`, `stable≡V♯`; `∧ ⇒ ∀ ∀∈ ⊥` pointwise; `∨` by
  `∨̃-small` with the small copies of both sides; `∃`, `∃∈` by `stable∃V`.
- `agree`: the sheaf and the stable satisfaction agree on every formula [C]
  (`V.Model.agreeΔ₀` for the atoms, `stable⊨` for the `∨`/`∃` directions).
- `lem⊨`: `⟨ γ ⊨ φ ∨̇ (φ ⇒̇ ⊥̇) ⟩♯` for every formula, in the sheaf reading [C].

Assumptions: `ds` and `Ω♯r`, as for `stable∃L`. `Ω♯r` enters through
`describeLeastOrd` (trichotomy and `∃∈-small` need presentations), `𝒫V` and
`∃∈-small`; whether `ds` alone suffices was not probed [E, open as for `L`].

## 2. Consequence: `V♯ ⊨ ZF` in the strong reading from `(ds)(Ω♯r)` [C]

`V⊨ZF-sheaf : Description ℓ → Ω♯Resizing ℓ → isZFModel 𝒮̃ᵥ sheafTruth` (probe, S4).
Ledger:

| Axiom | Consumes | Evidence |
| --- | --- | --- |
| extensionality, foundation | nothing | `extensionalV`, `foundationV` (`V.Hierarchy`) |
| empty set, pairing, numerals, infinity | nothing | the sheaf-reading proofs of `V.Model` at 823f7357 (wave M1), verbatim |
| replacement (internal hypothesis, data conclusion) | nothing | `replacement-from-data (sheafExtracts isSheafV♯)` and the data form `replacementZ` of wave M1 (its `nullSetOf` rewritten with `Ω♯⁺≡` and the null structure in place of `sepHProp♯`) |
| union, power set | `Ω♯r` | `⋃`, `𝒫V` with their membership characterizations |
| separation for every formula | `ds` through section 1 | `separateˢ` (`V.Constructions`) with the small copies `stable-small ds (stable⊨ φ)` |
| excluded middle for every formula | `ds` | `lem⊨`, a corollary of `stable⊨` |

So the replacement row is free in the strong reading (extraction is the sheaf
condition of `V♯` at level `ℓ`, no assumption), exactly as before route 2, and
`ds` is consumed only by separation, through the stability of every formula.
This matches the expected ledger of the brief.

## 3. Obstruction

None: the main lemma falls. The one step that needs more than small copies is the
least ordinal as data (step 2), which is `ds`. For separation alone a weaker
statement suffices: the formula in question needs only its own `stable⊨`, and a
`Δ₀` formula needs no `ds` at all (`V.Model.Δ₀-small`, as `separationΔ₀` shows in
both readings).

## 4. Size of option D [E]

Code lines are nonblank Agda lines of the tree at b2d14747, counted per section,
and the module names below are those of that tree. Since then wave W2
(435aff97) took the first option of the structural cost: the ordinal theory and
the rank live in `V.Ordinal`, `V.Ordinal.Linear` and `V.Rank`. Wave W3
(05f6b08a) removed the `Stable` modules and named the two forms apart: the
structures are `𝒮̃ᵥ` and `𝒮̃ʟ` in the strong form and `𝒮̄ᵥ` and `𝒮̄ʟ` in the
stable reading, with satisfaction `_⊨̃_` and `_⊨̄_`.

What D removes or replaces:

- `V.Model` (336 lines, stable reading): back to the M1 shape (272 lines) plus the
  probe's S1 to S3 and separation (about 95 lines): the stable-reading pieces
  (`agreeΔ₀` 31, the `SV.∈→`/`∈←` conversions in each axiom, `foundationZ`,
  `separationStableResizing`, the stable `nullSetOf`) go, about 100 lines; net
  about plus 30. `Δ₀-small` stays (`L.GCH.SkolemHull` uses it).
- `L.Model` (179 lines, transfer to the stable reading): back to the pre-M3
  shape with `ds` for `nr` (67 lines at dd879cce): `extensionalSt`,
  `transferSetOf`, `foundationSt`, `agreeΔ₀`, `L⊨Basic` (66), `agree`,
  `extractsL`, `imageL`, `liftL` (68) go; `isInnerModel.zf` returns to
  `sheafTruth`. Net about minus 110.
- The stable model structures: `V.Description.Stable` (24), `L.Constructible.Stable`
  (9), `stableTruth` and `stableUniform` (`FOL.ZFStructure`, 15), and `describe`
  typed by `Extracts (stableTruth V♯)`, whose one consumer
  `L.Stage.describeLeastOrd` would use `Description↔Extraction` directly (about
  5 lines). About minus 55.
- The cardinal and GCH layer reads the model over `Stable.𝒮ʟ` in 6 chapters
  (`L.Choice.Transversal` 14 plumbing lines, `L.GCH.Assembly` 6,
  `L.GCH.SuccessorIntoPowerSet` 4, `L.InjectionComposition` 2,
  `L.GCH.HullCounting` 2, `L.GCH` 2): `ModelL` returns to `𝒮ʟ sheafTruth` and
  the `SV` conversions go. About minus 30, and the statements of `L⊨ZFC`,
  `L⊨GCH`, `isInnerModelL` and `V⊨ZF` change reading (assumptions unchanged).

What stays: `L.Stage.stableIsL`, `stable∃L` (30) and
`L.ExistentialReflection.stable⊨` (19) are used by `pick` (the reflection
step itself), not only by the model transfer; the generic truth-value family of
`FOL` (wave M1) is harmless.

Net code: about minus 170 plus 95, that is minus 50 to minus 80 lines, before the
structural cost below.

The structural cost: `V.Model` in the strong reading needs `rank` and
`describeLeastOrd`, which live in `L.Rank` and `L.Stage` and depend on `IsOrd`
(`L.Constructible`, 29 lines before `Lset`), `L.Ordinal` (104) and
`L.Ordinal.Linear` (87); with `L.Rank` (65) and the generic part of `L.Stage`
(`LeastOrd` to `describeLeastOrd`, 59) this is 344 code lines of ordinal theory
on `V♯` that would have to precede `V.Model`. Either these move to `V.*`
chapters (a relocation with new module names, catalog and route updates, not a
rewrite) or `V.Model` imports `L.Stage` and the model theorem of `V♯` comes after
the ordinal chapters of `L` in every reading route. Both change the chapter order;
the owner decides.

Prose: the trilingual prose of every chapter whose statements change reading
(`V.Model`, `L.Model`, `V.Description`, `FOL.ZFStructure`, `L.Constructible`,
`L.GCH`, `L.GCH.Assembly`, `L.GCH.SuccessorIntoPowerSet`, `L.Choice.Transversal`,
`L.GCH.Theorem`, `Origin`), the Base figures and glossary entries that present
the two readings, `site/project.json` and the README metric paragraphs. This is
work of the scale of waves M6 and M7, several times the code delta.

## 5. Relation to the existing notes

[stable-reading.md](stable-reading.md) records the agreement of the two readings
under `nr`; this note gives it under `ds` and `Ω♯r`, for every formula over
`V♯`, and so completes the assessment that section 21.2 of the task list left
open for `V`: with `(ds)(Ω♯r)` the strong reading is available for `V♯` and `L`
alike, and the choice between the readings is editorial, not mathematical.
