# Named axioms in the ZF assumption ledger (2026-10-11)

Scope: the owner-approved change "give each axiom's type a name once and have every record
refer to the names" in `src/FOL/ZFModel.lagda.md`, with the matching prose. Working tree:
`research/resizing` at `4a5ec864` plus the uncommitted edits below. Handbook rule IDs refer
to `dev/cubical-agda-performance.md`.

## Result

| metric | before (`4a5ec864`) | after |
|---|---|---|
| nonblank Agda code lines (`count-agda.py`) | 27,128 | **27,101** (-27) |
| `make typecheck-cold`, real (Agda) | 145.46 s (previous report) | **144.29 s** (one run) |
| peak RSS (`/usr/bin/time -l make typecheck-cold`) | 1.40-1.59 GiB (previous runs) | **1,622,278,144 B = 1.51 GiB** |

- Lines: -27 against the target of about -30. The twelve named types cost 29 lines;
  `setOf-unique`, the records and the two `assemble` functions save 56.
- Time: -1.17 s (-0.8 %), inside the noise band (Q-10: max(0.5 s, 5 %)). Flat.
- Peak RSS: inside the recorded noisy range (H-14). Flat.

## Named types

All are transparent top-level definitions in the parameterized module `FOL.ZFModel`, defined
before `isZFModel`.

| name | type | statement |
|---|---|---|
| `Extensionality` | `Type (ℓ-suc (ℓ-suc ℓ))` | sets with the same members are equal |
| `Foundation` | `Type (ℓ-suc ℓ)` | `Sheafified.WellFounded♯ _∈ᵗ_ ℓ` |
| `EmptySet` | `Type (ℓ-suc (ℓ-suc ℓ))` | the constantly false class has a unique realizer |
| `Pairing` | `Type (ℓ-suc (ℓ-suc ℓ))` | every `a`, `b` have a unique pair |
| `Union` | `Type (ℓ-suc (ℓ-suc ℓ))` | every `a` has a unique union |
| `Separation` | `Type (ℓ-suc (ℓ-suc ℓ))` | separation by every `Formula S 1` |
| `SeparationΔ₀` | `Type (ℓ-suc (ℓ-suc ℓ))` | separation by a formula with a `Δ₀` proof |
| `Replacement` | `Type (ℓ-suc (ℓ-suc ℓ))` | the image of a functional `Formula S 2` is a set |
| `PowerSet` | `Type (ℓ-suc (ℓ-suc ℓ))` | every `a` has a unique power set |
| `NumeralZero` | `(ℕ → S) → Type (ℓ-suc ℓ)` | the zeroth numeral of a chain has no members |
| `NumeralSuc` | `(ℕ → S) → Type (ℓ-suc ℓ)` | the successor equation of a chain, both directions |
| `Infinity` | `(ℕ → S) → Type (ℓ-suc (ℓ-suc ℓ))` | the class of elements equal to a numeral of the chain is a set |

Formulation choices:

- The infinity group takes the chain as an explicit argument, bound with the name `numeral`
  in each clause. Each body is then the old field type unchanged, and the record reads
  `numeral-zero : NumeralZero numeral`. An anonymous `module _ (numeral : ℕ → S)` was not
  used: it adds a line and the submodule fold markup and saves nothing.
- `Infinity` inlines the class of numerals. That class had one consumer per record (the
  field `hasInfinity`), so by the naming rule of `site/STYLE-agda.md` ("a name with zero or
  one consumer is inlined") it is not named. The three record-local copies of `isNumeral`
  are therefore removed. No module under `src/` used `isZFModel.isNumeral`,
  `isZF₀Model.isNumeral` or `isBasicModel.isNumeral` (checked with `grep -rn isNumeral src/`,
  whose only other hits are the separate `isNumeralL` of `L.Axioms.Infinity`). The notes field
  of the glossary entry "numeral" in `site/glossary.toml` still says "class isNumeral"; it is
  a human-only note, and `site/` was outside the writable scope.
- Separation by small conditions (`hasSeparation₀`) and choice (`hasChoice`) each occur in
  one record only, so they stay stated in place, by the same rule.
- `Extensionality` is defined just before `setOf-unique`, which now takes it as its
  hypothesis (`setOf-unique : Extensionality → ...`). This removes the last restatement of
  the extensionality type in the chapter.

## Shape of the records

```agda
record isZFModel : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    extensional    : Extensionality
    foundation     : Foundation
    hasEmpty       : EmptySet
    hasPair        : Pairing
    hasUnion       : Union
    hasSeparation  : Separation
    hasReplacement : Replacement
    hasPower       : PowerSet
    numeral        : ℕ → S
    numeral-zero   : NumeralZero numeral
    numeral-suc    : NumeralSuc numeral
    hasInfinity    : Infinity numeral
```

followed by the unchanged derived operations (`∅`, `pair`, `pair-spec`, `⋃`, `_∪_`,
`separate`, `separate-spec`, `𝒫`, `ω`, `_∩_`, `∩-spec`). The field order is unchanged; the
numeral fields now sit directly after the others because no record-local definition is
needed between them.

- `isZF₀Model`: `extensional`, `foundation`, `hasEmpty`, `hasPair`, `hasSeparation₀` (inline
  type, unchanged), `hasSeparationΔ₀ : SeparationΔ₀`, `hasReplacement`, and the four numeral
  fields.
- `ZFLift (zf₀ : isZF₀Model)`: `hasUnion : Union`, `hasSeparation : Separation`,
  `hasPower : PowerSet`. The parameter `zf₀` is still unused by any field; it is left as it
  is, as the brief asked.
- `isBasicModel`: `extensional`, `foundation`, `hasEmpty`, `hasPair`, `hasUnion`,
  `hasSeparationΔ₀ : SeparationΔ₀`, and the four numeral fields.
- `BasicLift (zb : isBasicModel)`: `hasSeparation`, `hasReplacement`, `hasPower`.

Every record name, field name and field order is unchanged. No consumer needed any edit,
not even an import-list change.

## The assemble functions

Both now build the record from modules (Agda's record-construction-from-modules syntax),
which is a built-in elaboration, not a generic layer (M-7, M-16 do not apply):

```agda
assemble zf₀ lf = record { isZF₀Model zf₀ hiding ( hasSeparation₀; hasSeparationΔ₀ ) ; ZFLift lf }
assembleBasic zb lf = record { isBasicModel zb hiding ( hasSeparationΔ₀ ) ; BasicLift lf }
```

Each field of `isZFModel` is taken from the definition of the same name. This is sound
here because the records share field names and named axiom types. The `hiding` lists are
not required by Agda (a scratch probe showed that unused names in such a module are
ignored); they are kept so that the dropped restricted separations are visible. Each
function went from 17 lines (16 in one fence, which the literary gate flagged) to 2.

## Verification

- Statement preservation (Q-21). A temporary probe module, placed in the staged tree and
  removed afterwards, ascribed to every field projection of `isZFModel` (and to
  `hasSeparation₀`, `hasSeparationΔ₀` of `isZF₀Model`) its pre-change inline type, including
  `hasInfinity : isContr (SetOf isNumeral)` with the old class, and checked by `refl` that
  `assemble` and `assembleBasic` return the fields of the right part (`hasPair`,
  `hasSeparation`, `hasInfinity`, `hasUnion`, `hasReplacement`). Agda exit 0. A negative
  control (the zero equation ascribed at `numeral (suc zero)`) failed with `UnequalTerms`,
  Agda exit 42. The theorems re-exported by `Origin` have unchanged types (`isZFModel`,
  `isZFCModel` and the resizing parameters), and their records' field types are
  definitionally the old ones.
- Safety: the chapter keeps `--safe`; no postulate, hole or pragma was added.
- Per-module cold checks (Q-8: own interface removed, dependencies warm, `Checking` line
  present, exit 0), two runs each in reversed order:

  | module | before | after |
  |---|---|---|
  | `FOL.ZFModel` | 0.87 s, 0.84 s; 278 MiB | 0.74 s, 0.74 s; 243 MiB |
  | `V.Model` | 1.22 s, 1.22 s; 294 MiB | 1.21 s, 1.22 s; 294 MiB |
  | `L.Model` | 1.98 s, 1.99 s; 458 MiB | 2.00 s, 1.99 s; 473 MiB |

  All deltas are below the Q-10 floor (0.5 s), so no module is slower in a measurable way.
  The 16 wholesale applications of `FOL.ZFModel` (`module Model` in `V.Model`, `module
  ModelL` in 15 chapters of `L`) now copy 12 more cheap definitions and 3 fewer
  record-local ones (A-5, M-6); the whole-tree cold figure shows no
  cost from this.

## Prose

`src/FOL/ZFModel.lagda.md` (en, zh, ja):

- Introduction: the chapter now "states each axiom once as a named type" and ends with the
  ledger records that reuse the names.
- The realizer-uniqueness passage: extensionality is introduced and named
  (`Extensionality`) before `setOf-unique`.
- "Subsets": the power-set field became the power-set axiom.
- New section "The axioms": the teaching that used to sit between the fields of
  `isZFModel` now precedes each named type (foundation, empty set and pairing, union and
  separation, `Δ₀` separation, replacement, power set).
- "Infinity" moved before the record; its four paragraphs now explain `NumeralZero`,
  `NumeralSuc` and `Infinity`, and the chain is described as the argument of these types.
- "The axioms, as a record": rewritten as the assembled list, in three fences of at most
  five lines, with short connecting prose. The old summary paragraph that re-read every
  class was dropped, since each class is now read where its axiom is defined.
- "The derived operations": the power set operation and `ω` (moved from the old infinity
  section) each have their own paragraph and fence; a filler paragraph about a trailing
  blank line was removed.
- "The assumption-free core and its lift" and "The basic axioms and their lift": each
  record is said to reuse the named axioms instead of "each field stated exactly as in
  `isZFModel`"; `assemble` and `assembleBasic` are described as built from the two modules.
  Every fence now has preceding trilingual prose.
- "Recap": names the single statement of each axiom and the reuse by the ledger records.
- A corrupted Japanese word for "schema" in the old record section was rewritten correctly.

`src/V/Model.lagda.md` and `src/L/Model.lagda.md`: the paragraph that introduces the records
of `FOL.ZFModel` now says that the axioms are named types and that the records use them. No
code changed in either file.

## Gates

| command | exit |
|---|---|
| `make typecheck LOCAL_PARALLEL=0` (after the code edit) | 0 |
| `make check` | 0 (an earlier run exited 2 on a term-introduction error, fixed) |
| `make milestone-lint` | 0 |
| `.venv/bin/python scripts/gate/check-glossary.py --check` | 0 |
| `check-literary-exposition.py --check src/FOL/ZFModel.lagda.md` | 0 (5 findings at HEAD, 0 now) |
| `check-literary-exposition.py --check src/V/Model.lagda.md` | 1 (the same 2 fence-size findings as at HEAD) |
| `check-literary-exposition.py --check src/L/Model.lagda.md` | 0 (0 findings, as at HEAD) |
| `.venv/bin/python scripts/gate/lint-prose.py` on the three chapters | 0 |
| `/usr/bin/time -l make typecheck-cold` | 0 (144.29 s, 1.51 GiB) |

## Files

- `src/FOL/ZFModel.lagda.md`
- `src/V/Model.lagda.md` (prose only)
- `src/L/Model.lagda.md` (prose only)
- `dev/resizing/stage3/reports/ledger-names.md` (this report)

## Possible follow-up (not done)

The consumers still state some lemma types inline, for example `unionZ`, `powerZ` and
`separationNullResizing` in `V.Model` and the `has...L` lemmas in `L.Axioms.*`. They could
use the named types and lose a few more lines. That changes the statements of those lemmas
(definitionally equal), so it was left out of this scope.
