# Assessment: can a different definition of V♯ reduce the resizing atoms?

`W = <forcing worktree>` (branch
`research/forcing`, contains the merged LEM-free foundation of `research/resizing`).
`S = <scratchpad>/vsharp` (your only writable place).

## Owner's question (translated, binding)

"Assess read-only, and with probes in temporary files, whether we can change the definition of
V♯ (change the definition of our model) so as to use fewer resizing principles. Not by changing
the statements of the final theorems, but by changing the definition of the model from the
bottom up."

So: the final theorems (`V⊨ZF` in `src/V/Model.lagda.md`, `L⊨ZFC`, `L⊨GCH` re-exported by
`src/Origin.lagda.md`, and the forcing endpoints K10 to K15 in
`W/research/forcing/active/next/`, see `W/dev/forcing-acceptance/acceptance.json`) keep their
statements as text (same names, same formula of ZF/ZFC/GCH/not-CH, same kind of structure
interface `ZFStructure`), but V♯, its membership/equality, the structure's truth-value level, the
sheaf layer or L's construction may be redefined. Say explicitly when a redefinition changes what
a statement means (e.g. a different level of `ZFStructure`), and whether that would still count as
"the same statement"; flag those cases for the owner instead of deciding them.

## Current state (verify in the code)

- Atoms (`src/Base/Resizing.lagda.md`): `NullResizing ℓ` (every null proposition at level
  ℓ-suc ℓ has a level-ℓ copy), `Ω♯Resizing ℓ`; also defined: `StableResizing`, `CoveredResizing`,
  `Ω♭Resizing`. The book assumes `nr` and `Ω♯r`. `LEM♯⁺ ⟺ NullResizing` (`Base.ResizedLEM`).
- `V♯ : Type (ℓ-suc ℓ)` (`src/V/Hierarchy.lagda.md:77`), `isSheafV♯`; structures are
  `ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)` with `Ω♯⁺ ℓ = hProp♯ ℓ (ℓ-suc ℓ)` (sheaf propositions of level
  ℓ-suc ℓ for the level-ℓ ¬¬-topology, `src/Base/DoubleNegationSheaf.lagda.md:1124`).
- Proved ledgers (root `AGENTS.md`, "Account for every use of an assumption", and the recaps of
  `V.Model` and `L.Model`): V♯: `V⊨ZF₀` needs nothing; union and power consume `Ω♯r`; separation
  for every formula consumes `nr`. L: construction consumes `Ω♯r` (L⊨Basic); full separation,
  replacement, power, choice and GCH consume `nr`.
- Forcing (`W/research/forcing/active/next/`): the D3 doctrine (`Forcing/Doctrine/*`, `Logic`,
  `FormulaCode`, `Values`, `Point`, `Validity`) is atom-free; `nr` enters through
  `Forcing/ClassicalSheaf.agda` (`excluded-middle` from `Base.ResizedLEM`'s `Classical nr`,
  giving `stable♯`, `byCases♯` on `Ω♯⁺ ℓ`), the atomic regularity `memReg`/`eqReg` and the truth
  lemma in `Forcing/Truth.agda` (lines 55-81, 249-256), realization in `sheafTruth`
  (`Doctrine/Realize`, `Doctrine/Quotient`), `ExtensionModel`. L instances add `Ω♯r`.
  `PORTING.md` there records decisions 1 to 64.
- Earlier research on this exact theme exists; read it first and do not repeat it:
  `W/dev/resizing/` (README.md, open-problems.md, predicative-probe/, internal-resizing/,
  literature/, concept-interfaces-2026-10-08.md, hyperdoctrine-forcing-study.md,
  stage3/TASKS.md if present), `W/dev/forcing-sheafification-assessment-2026-10.md`,
  `W/dev/forcing-categorical-architecture-2026-10.md`. Also `W/AGENTS.md` (owner rules: one
  carrier V♯; atomic assumptions; per-axiom ledger; minimal assumptions; order of preference:
  single-level reasoning, small copies such as `hasSize ℓ`, `byCasesˢ`, `null→stableˢ`, then null
  resizing).

## Questions to answer

1. For each consumer of `nr` and `Ω♯r` (V⊨ZF union/power/full separation; L construction and
   its nr axioms and GCH; the forcing uses listed above), classify the use as (a) intrinsic to
   impredicativity (e.g. separation for formulas quantifying over the whole universe, which no
   predicative definition of V♯ can avoid), (b) an artefact of the current level choices (e.g.
   truth values in `Ω♯⁺ ℓ` rather than a small `Ω♯ ℓ`; membership/equality of V♯ not locally
   small; classical reasoning needed only because propositions sit one level up), or (c)
   unclear. Cite file:line.
2. Candidate redefinitions, each with what it would save and what it would cost. At least
   consider: a locally small V♯ (membership and equality valued in level-ℓ sheaf propositions,
   e.g. via a bisimulation defined by recursion, as for the HoTT-book cumulative hierarchy, or an
   Aczel-style W-type presentation followed by ¬¬-sheafification); small truth values for atomic
   formulas with only quantified formulas at the large level; a structure whose truth values
   are `Ω♯ ℓ` where LEM♯ is constructive; changing the sheaf topology level (`isSheaf ℓ`) used
   for V♯; any option from the earlier research notes. For each: which ledger entries (V, L,
   forcing) drop or change atoms, which stay, what the statements become, how many modules of
   `src/` and of the forcing tree would change (estimate), and whether it narrows the road.
3. Run probes in `S/` only for the most promising one or two candidates, to settle the
   decisive technical question (e.g. "is membership of the redefined V♯ provably small without
   resizing", "does the forcing truth lemma go through at the small level without `nr`", "does
   union/power still need `Ω♯r`"). Keep each probe small (a few hundred lines at most).

## Rules for probes

- Copy whatever `src` chapters you need into `S/` (e.g. `rsync` of `W/src` into `S/src`) and
  modify only the copies. Never write into `W/` (no tracked file, no `W/_build`, no
  `W/_build/dependencies`). You may read interfaces in `W/_build/next-typecheck/` only by putting
  `W/_build/next-typecheck/src` on the include path for unmodified chapters; if any check would
  recompile a module there, stop and use a copy in `S/` instead.
- Compiler `W/_build/outcrop-agda/bin/outcrop-agda`, flags `--safe --cubical --guardedness
  --no-import-sorts -WnoUnsupportedIndexedMatch`, never without `--safe`; `GHCRTS="-A64m -I0
  -M8g"`, `AGDA_DIR=W/_build/agda-home`, `-i W/_build/dependencies/cubical-0.9`. One Agda process
  at a time; before each run check that fewer than two run machine-wide
  (`ps -axo comm | grep -cE '(install/bin/agda|outcrop-agda)$'`). `timeout 600` per run; a run
  that exceeds its budget is a finding to diagnose (`W/dev/cubical-agda-performance.md`), not a
  reason to wait longer.
- No postulates, holes, `TERMINATING` or other pragmas that bypass checks in anything you report
  as established; a probe may leave a clearly marked open goal only if you report it as open.
- No Git commands that change state.

## Return (inline, at most 1,200 words)

Verdict first: can redefining V♯ reduce the atoms, by how much, and for which theorems. Then the
classification table (question 1), the candidates (question 2) with your recommendation, the
probe results (files in `S/`, lines, seconds, what was proved and what stayed open), the list of
statements whose meaning would change (for the owner), risks, and a staged plan if you
recommend going ahead. Distinguish verified facts (file:line, checked probes) from estimates and
from literature recalled from memory.
