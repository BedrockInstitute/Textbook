# Fence-size splits (TASKS section 3 item 1 and section 7 follow-up)

Date: 2026-10-11. Branch `research/resizing`, based on HEAD `c406e58c`.

## Scope and method

The literary audit (`scripts/gate/check-literary-exposition.py --json`) reported
119 findings at HEAD, all of rule `fence-size`, in 32 chapters. Every one of
them was split; no fence was left as indivisible.

Each oversized Agda fence was closed and reopened at a meaningful step, and a
new trilingual language group (en, zh, ja) was inserted to explain that step.
The steps used were:

- path-chain steps (`∙` links) and the separate equations of a chain;
- nested `recΩ` / `bind♯` / `map♯` layers and the witness each layer opens;
- tuple and record components (witness fields, conjuncts, record fields);
- hypothesis groups of long type signatures, split between a block of
  hypotheses and the conclusion, with prose that explains the binding order
  of environments or the role of the hypotheses;
- clause groups of ten-constructor case tables, split by constructor family
  (atomic formulas, propositional connectives and falsity, quantifiers);
- the point constructors and the path constructors of the higher inductive
  type `Acc♯`.

Where the existing paragraph before a fence already narrated the whole term,
it was redistributed over the new pieces rather than duplicated. Terminology
follows each chapter's existing usage and `site/glossary.toml`; existing
`term-ref` and `gloss` markers were kept. No inline LaTeX was added. In
`L.Coding.EnvironmentTower` the Japanese prose names the predecessor entry as
`entryS j` instead of using the ambiguous word for predecessor as anaphora.

Splitting happens inside `where`, `let`, `λ { }`, `opaque` and `data`
blocks; literate Agda treats the prose between fences as whitespace, so the
original indentation carries the layout.

## Code identity

A script extracted every ```` ```agda ```` fence body from `git show HEAD:<file>`
and from the worktree file, joined the lines (fence lines excluded, blank
lines and indentation kept) and compared them byte for byte. All 32 touched
chapters are identical. The whole-book audit reports the same total
`code_chars` before and after (1334022).

## Findings per chapter (`--check`, HEAD export / now)

The before figures come from a `git archive HEAD` export of `src`, `scripts`
and `site`, audited with the exported script.

- `Base/SheafAccessibility`: 1 / 0
- `L/Axioms/Basic`: 2 / 0
- `L/Axioms/Numerals`: 2 / 0
- `L/Axioms/Separation`: 2 / 0
- `L/Choice/CanonicalNames`: 2 / 0 (`accAtParam`, `nameOrder`)
- `L/Choice/StageOrders`: 2 / 0 (`toSWO`, `pullOrder`)
- `L/Coding/CodeConstructibility`: 3 / 0
- `L/Coding/CodeDomain`: 1 / 0
- `L/Coding/CodeSet`: 2 / 0
- `L/Coding/CodeShape`: 6 / 0
- `L/Coding/DefinablePowerSet`: 2 / 0
- `L/Coding/Environment`: 12 / 0
- `L/Coding/EnvironmentAgreement`: 1 / 0
- `L/Coding/EnvironmentSet`: 5 / 0
- `L/Coding/EnvironmentTower`: 12 / 0
- `L/Coding/FormulaRecovery`: 5 / 0
- `L/Coding/PairFormulas`: 1 / 0
- `L/Coding/Satisfaction`: 2 / 0
- `L/Coding/SatisfactionBridge`: 9 / 0
- `L/Coding/SatisfactionClauseSemantics`: 13 / 0
- `L/Coding/SatisfactionGraph`: 7 / 0 (`NN`, `numTags`, `nums-out`, `ν'`)
- `L/Coding/SatisfactionTable`: 2 / 0
- `L/Coding/SlotClosure`: 6 / 0
- `L/Coding/SubformulaClosure`: 1 / 0
- `L/Coding/UniformSatisfaction`: 3 / 0
- `L/Definability`: 1 / 0 (the `someS` proof; the former 53-line opaque
  block no longer appears in the audit)
- `L/FormulaReflection`: 4 / 0
- `L/Hierarchy`: 1 / 0 (the `read` step of `only`)
- `L/Ordinal/Linear`: 3 / 0
- `L/Recursion/Graph`: 2 / 0
- `V/Coding`: 2 / 0
- `V/Model`: 2 / 0

Whole book: 119 findings before, 0 after; 8702 fences before, 8940 after.

## Known cases not in the current audit

`L.Hierarchy` `tableBuild`, `L.Model`, `L.Stage` `smallSmaller`,
`FOL.ZFModel` (`assembleBasic` and the records) and `Base.InternalClassical`
are listed in TASKS but produced no finding at HEAD, so they needed no work.

## Indivisible exceptions

None. Every reported fence was split at a meaningful step.

## Gates

All exit 0 on the final tree: `glossary-gate`, `term-gate`,
`lint-prose-gate`, `i18n-gate`, `chapters-gate`, `fences-gate`,
`diagrams-gate`, `site-lint-gate`, `lint-prose.py --check --docs-only`, and
`GHCRTS="-A64m -I0 -M8g" make check LOCAL_PARALLEL=0` (pure typecheck of the
Origin closure, all lint gates, 632 unit tests).
