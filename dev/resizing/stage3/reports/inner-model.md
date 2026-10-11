# The constructible universe as an inner model of V♯

Owner request (2026-10-11): Origin's Theorems 1 and 2 call the constructible
universe "an inner model of `V♯`", but no chapter defined or proved this.
This change defines the notion and proves the claim in the body of the book.
Origin is unchanged.

## Placement

Both the definition and the theorem live in `src/L/Model.lagda.md`, in a new
last section before the recap, "The constructible universe inside the
hierarchy". No new chapter was added.

Reasons for this home:

- The theorem needs `L⊨ZF`, which is proved in `L.Model`, and the definition
  sits directly before it, so the notion is introduced where it is first used.
- `L.Model` has two dependents (`L.GCH.Theorem`, `Origin`); `L.Constructible`
  and `L.Ordinal.Stages` have dozens (M-17). Editing either of those would
  re-elaborate most of the `L` tree. `L.Model` already sits in Origin's
  import closure, so `make milestone-lint` is unaffected.
- No new lemma was needed: `isL-trans` (`L.Constructible`) and `isL-ord`
  (`L.Ordinal.Stages`) already state transitivity and that every ordinal is
  constructible.

## Statements

In a fold `module _ (Ω♯r : Ω♯Resizing ℓ) where`:

```agda
  open L.Constructible {ℓ} Ω♯r using ( IsOrd )

  record isInnerModel (M : V♯ → hProp (ℓ-suc ℓ)) : Type (ℓ-suc (ℓ-suc ℓ)) where
    field
      transitive : Transitive M
      ordinals   : (α : V♯) → IsOrd α → α ∈ᶜ M
      zf         : FOL.ZFModel.isZFModel (𝒮ᵥ ↾ M)
```

`Transitive` is opened at top level from `TruthView 𝒮ᵥ (sheafTruth V♯)`, as
`L.Constructible` does. The field names follow the record conventions of
`STYLE-agda.md`: property fields are bare words, and `zf` matches the field of
the same role in `isZFCModel`.

In a fold `module _ (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where`:

```agda
  isInnerModelL : isInnerModel Ω♯r isL
  isInnerModelL = record
    { transitive = isL-trans
    ; ordinals   = isL-ord
    ; zf         = L⊨ZF nr Ω♯r }
```

From outside the folds the types read
`isInnerModel : Ω♯Resizing ℓ → (V♯ → hProp (ℓ-suc ℓ)) → Type (ℓ-suc (ℓ-suc ℓ))` and
`isInnerModelL : (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) → isInnerModel Ω♯r (L.Constructible.isL Ω♯r)`.
The `zf` field typechecks against `L⊨ZF` because `𝒮ʟ` is by definition
`𝒮ᵥ ↾ isL`.

## Assumptions

- `isInnerModelL` takes exactly the assumptions of `L⊨ZF`, namely
  `NullResizing ℓ` and `Ω♯Resizing ℓ`, in the same order. Nothing was added.
- Ledger reading, stated in the prose and the recap: `transitive`
  (`isL-trans`) and `ordinals` (`isL-ord`) come from chapters that take only
  Ω♯-resizing; null resizing is consumed only by the `zf` field, through
  `L⊨ZF`.
- The definition `isInnerModel` takes `Ω♯r` only because the ordinal
  predicate `IsOrd` is declared inside `L.Constructible`, whose module
  parameter is `Ω♯r`. `IsOrd` itself is built from `isTransV` and
  `Transitive` over `𝒮ᵥ` and never uses the instance. The chapter says so in
  one sentence. To make the definition assumption-free, `IsOrd` (with
  `isTransV`) would have to move to an assumption-free home. That is a
  separate refactor with a high re-check cost, and it was not done here.

## Glossary

`site/glossary.toml`: the advisory entry `inner model`
is now a reader term (the Chinese and Japanese renderings are unchanged):

- `id = "inner-model"`, `audience = "reader"`, `introduced_in = "L.Model"`;
- `matching = "auto"`, `forms_en = ["inner models"]`, `show_original = ["zh"]`
  (as for the other set-theory reader terms);
- three recaps: a transitive class of the cumulative hierarchy `V♯` that
  contains every ordinal and whose restricted structure is a model of ZF; the
  constructible universe is one;
- `presence = true` is kept; the notes record the change.

The `term-intro` span is at the definition, in the first paragraph of the new
section, in all three languages. The opening paragraph of `L.Model` names the
result with a forward `term-ref`, which the term gate allows within the same
chapter.

Consistency of existing uses: Origin uses the term three times in each
language (the preface "forcing, inner models and the structure of V", and
Theorems 1 and 2, "an inner model of V♯"). Origin is the configured preview
chapter, so the prerequisite rule skips it. Automatic matching links all
three occurrences in each language (checked with the term matcher), and no
`term-ref` marker was needed. Origin is unchanged. The README trio (root,
`docs/zh`, `docs/ja`) uses the same renderings in the same sense, and the
rendering of the definition agrees with the classical one (Jech: a transitive
class that contains all ordinals and satisfies ZF).

`site/reading-catalog.json` is unchanged: the description of `L.Model`
equals its title, as for most chapters.

## Timings

Measured per Q-8: own interface moved aside, dependencies warm,
`GHCRTS="-A64m -I0 -M8g"`, a `Checking L.Model` line required. The baseline
run shared the machine with one Agda process of another worktree (Q-13); the
runs after the change had no other Agda process at their start.

| Run | Seconds | Exit |
| --- | --- | --- |
| `L.Model` cold, before the change | 2.47 | 0 |
| `L.Model` cold, after (three runs) | 2.06, 2.03, 2.05 | 0 |
| `make typecheck LOCAL_PARALLEL=0` (rechecks `L.GCH.Theorem`, `Origin`) | 3.32 | 0 |
| `make site-backend LOCAL_PARALLEL=0` (HTML for 3 modules, type extraction) | 107.28 | 0 |
: Typecheck and backend timings

The figures are close to the load floor, so the difference before and after
is within the noise; the new section costs no measurable time.

## Gates

| Command | Exit |
| --- | --- |
| `make check LOCAL_PARALLEL=0` | 0 |
| `make milestone-lint` | 0 (122 source modules consumed by Origin) |
| `outcrop lint --config site/project.json --project-root .` | 0 (0 errors) |
| `check-literary-exposition.py --check src/L/Model.lagda.md` | 0 (0 errors) |
| `lint-prose.py --check`, `lint-agda.py --check`, `check-glossary.py --check` | 0 |
| `check-term-introductions.py`, `check-chapter-framework.py`, `check-assumptions.py` | 0 |
: Gate results

After `make site-backend`, the inline-scope inventory reports `fresh`
evidence for every chapter, including `L.Model`, `L.GCH.Theorem` and
`Origin`. The only unresolved tokens in `L.Model` are placeholders that
existed before this change (`Δ₀`) and the prose variable `x`, which the
`ignore` policy for placeholders skips.

## Suggestion for Origin

Origin's statements of Theorems 1 and 2 now refer to a proved notion. The
owner may want Origin to re-export the theorem beside Theorem 1, for example
`open import L.Model public using ( L⊨ZFC; isInnerModelL )`, so that the
phrase "an inner model of V♯" is backed by a visible result. This change
does not do that; Origin's wording, statements and imports are unchanged.
