# Brief: does ImageShift follow from StableResizing and Ω♯Resizing?

Date: 2026-10-12. Coordinator: the research/resizing session. Model: Fable 5.1.
Owner decision: before choosing the book's assumptions (decision D1 of `../design/DESIGN.md`),
settle whether `ImageShift` is derivable from `sr` and `Ω♯r`, or give a countermodel.

## Background (read completely)

- `../HANDOFF.md`, including "Correction after round 5".
- `../design/DESIGN.md` sections 0, 2 and 7 (R0, D1), and the probes `../design/probes/ReplacementGap.agda`,
  `Description.agda`, `DescriptionV.agda`, `Completion.agda`, `SheafifiedV.agda`, `StableTruth.agda`,
  `AtomMap.agda` (checked copies live in `_build/route2-design/probe/`).
- `../probes/round5/Replacement.agda`: the definition of `ImageShift` and the proofs
  `ImageShift ⟺ Replacement on V⁺`, `Description → ImageShift`, `nr → ImageShift`,
  `DNS → ImageShift`. It was checked against forcing's `src/` (ff21a89c), not against this tree.
- `dev/resizing/open-problems.md` (Q2 to Q7: the same need for a predicative countermodel),
  `src/Base/Resizing.lagda.md`, `src/Base/ResizedLEM.lagda.md`, `src/Base/InternalLEM.lagda.md`,
  `src/Base/DoubleNegationSheaf.lagda.md`.

Known: `nr → Description → sr` and `nr → DNS♯ → ImageShift`, `Description → ImageShift` [C].
Any model where propositional resizing holds (every topos model) satisfies `nr`, so a
countermodel to `sr ∧ Ω♯r → ImageShift` must be predicative: `nr` must fail in it.

## Questions

1. **Reduction.** Port `ImageShift` to this tree and find its simplest equivalent form. Candidates:
   `DNS♯` (the double-negation shift over `X : Type ℓ` for level-(ℓ+1) propositions null at ℓ),
   a restriction of it to the propositions that actually occur ("this ¬¬-singleton class is
   represented"), a ¬¬-collection principle. Prove the equivalences you can [C].
2. **Position.** Settle as many arrows as possible among `nr`, `Description`, `ImageShift`, `DNS♯`,
   `sr`, `Ω♯r`, `sr ∧ Ω♯r`, and their conjunctions: in particular whether `ImageShift ∧ sr`
   (or `∧ Ω♯r`) implies `Description` or `nr`. If `ImageShift` plus the size atoms gives back
   `Description`, option (b) collapses into option (a); say so.
3. **Derivation attempt.** Try seriously to derive `ImageShift` (or `DNS♯` restricted as in 1) from
   `sr` and `Ω♯r`, e.g. through small copies of the stable parts, codes for `Ω♯ ℓ`, or the
   sheaf property of `V♯` at level ℓ. Record exactly where each attempt stops.
4. **Countermodel.** If no derivation, look for a model of the relevant type theory (enough of
   HoTT with the book's HITs; it is acceptable to argue for a fragment that suffices to interpret
   the statements, saying which) in which `sr` and `Ω♯r` hold and `ImageShift` (or `DNS♯`) fails.
   Survey the literature (predicative models: realizability, Kripke/Beth and sheaf models over
   predicative sites, setoid and cubical models in predicative metatheories, models of CZF,
   failures of the double-negation shift; Swan, Uemura, Coquand, van den Berg–Moerdijk, Rathjen,
   Aczel, Shulman, de Jong–Escardó and others). Give a precise construction or a precise reason
   why the obvious candidates fail, with confidence.
5. **Recommendation** for D1 in the light of 1 to 4.

Deliver `../imageshift/REPORT.md` (English, no CJK, no em dashes; mark [C] checked with file,
[E] estimate, [L] literature with exact references). Agda files in `_build/route2-design/probe/`
with copies in `../imageshift/probes/`.

## Rules

- Writable paths only: `dev/resizing/stable-truth-2026-10-12/imageshift/` and
  `_build/route2-design/` (its `src/` is a prose-stripped copy of this tree's `src/` with warm
  interfaces; runner `_build/route2-design/check.sh probe/<Name>.agda`, run from anywhere, path
  relative to the scratch tree). Do not edit `src/`, `site/`, `AGENTS.md` or anything else. Never
  change Git state.
- Agda: at most ONE process from you; before each start the machine total (`agda` and
  `outcrop-agda`) must be below 2 (the runner checks; if busy, wait and retry, never kill other
  processes). `GHCRTS="-A64m -I0 -M8g"` exactly; `timeout` on every run; read Agda's own exit code;
  a heap wall is not rerun unchanged (seal with `opaque`, `dev/cubical-agda-performance.md` S-1,
  S-2, S-5). `--safe`, no postulate, hole, TERMINATING or trustMe. Do not check the Origin closure.
- Be honest about confidence; a clear "open, with these obstructions" is an acceptable result.
- Final message: short summary (answer to each question with [C]/[E]/[L]), the report path, probe
  files with check commands, exit codes and seconds.
