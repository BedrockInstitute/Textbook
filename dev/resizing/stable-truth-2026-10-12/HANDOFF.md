# Stable truth and the sheafified V♯: handoff to research/resizing

Date: 2026-10-12. Written by the research/forcing session for the session that owns
`research/resizing`. Status: research complete through four rounds of probes and a literature
survey; owner decisions recorded below; the final concrete form and the migration of `src/`
are to be settled and carried out on `research/resizing` first, and only then extended to
`research/forcing`. Probes were checked in scratch copies of `src/` identical to the forcing
worktree's `src/` at `ff21a89c` (`--safe --cubical --guardedness`, pinned compiler, one Agda
process); they are not yet part of any build. Architecture decisions in this campaign were
made by Fable 5.1 subagents, as the owner asked.

## Owner decisions (2026-10-12)

1. Route 2 is adopted: the model's carrier becomes the ¬¬-sheafification of the present V♯ HIT
   at the truth-value level, and truth values move to the stable reading `Ω♯ (ℓ-suc ℓ)`
   (negative translation: ∃ = ¬¬Σ, ∨ = ¬¬⊎). The NEW model keeps the name `V♯`; the present HIT
   gets an auxiliary name (proposal: `V₀`). The owner does not regard this as a change of the
   theorem statements.
2. The rule "every assumption is a resizing atom" is lifted, but any principle actually adopted
   must be intuitive, principled and single (not one extraction principle per carrier). Route 2
   needs no new principle: external assumptions are only `sr` (StableResizing) and `Ω♯r`.
3. Set-theoretic geology, including the mantle, is a future target.
4. Work order: settle the final form and migrate `src/` on `research/resizing`, then extend to
   `research/forcing` (its staging tree `research/forcing/active/next/`, 341 modules).

Owner answers on research/resizing (2026-10-12): G2, Foundation is stated as ∈-induction into
stable predicates; G3, keep the level-(ℓ+2) completion and use the `sr`-small level-(ℓ+1) copy
where today's levels are needed. Process: a Fable 5.1 design round settles the final form
against the present `research/resizing` `src/` (which differs from forcing's `ff21a89c` copy in
121 files) and goes to the owner for approval before `src/` changes.

Owner decisions on research/resizing (2026-10-12, after the design, ImageShift, F3 and sheaf-lift
rounds): existence principle `Description = isSheaf (ℓ-suc ℓ) V♯` (sheaf condition as the
definition; ImageShift not assumed); the book assumes `(Description)(Ω♯r)` with `sr` derived and
`NullResizing` out of the milestones; Replacement in `FOL.ZFModel` takes an internal hypothesis and
keeps a data conclusion; the resizing map is a chain plus a complement (invariance) and two cells
(smallness), `CoveredResizing` stays an atom. Open: placement of `Base.StableLogic`, Agda
definitions of composites, and which charts enter the book.

Owner decisions (2026-10-12): `PropResizing`, `ΩResizing` and the uniform sheaf lift get Agda definitions in the book; naming scheme 4 (copy-form names NullResizing, StableResizing kept; predicate `isSheaf⁺ X = isSheaf (ℓ-suc ℓ) X`; uniform lift `SheafLift` with `NullResizing ↔ SheafLift`; `Description = isSheaf⁺ V♯`; `StableResizing ⟺ isSheaf⁺ (Ω♯ ℓ)`); LEM, WLEM, bit, bit♯, small copies, `Stable≡`, `Extraction` and `isSheaf⁺ ⟺ Extraction` move to InternalClassical; layout option 2: three Base chapters (DoubleNegationSheaf, InternalClassical, Resizing), the sheaf lift is the last part of Resizing (no `Base.SheafLift`).

Chapter plan under review (2026-10-12): Base keeps three chapters for this subject:
`Base.DoubleNegationSheaf` (minus `Ω♯⁺`, `↑⁺`), `Base.InternalClassical` (renamed from
`Base.InternalLEM` by the owner; en "Internal classical logic";
absorbs the stable reading and the external LEM/WLEM anchors), `Base.Resizing` (en "Resizing principles"; the 2x3 grid
LEM/PropResizing/ΩResizing over WLEM/StableResizing/Ω♯Resizing, the sheaf lift); `Base.ResizedLEM`
is dissolved; V gains `V.Description`. The rename touches the assumption policy (`chapter_names`,
`allowed_modules`), its tests, AGENTS.md, site docs, browser tests and the catalog.

## Findings

Moved on 2026-10-12 to `dev/findings/resizing/` (notes `principles/stable-reading.md`,
`principles/description-and-replacement.md`, `principles/resizing-map.md`, the model and
obstruction notes, and `open-questions.md`), with the probes in
`dev/findings/resizing/probes/` (the forcing-doctrine probes in `probes/forcing/`, checked only
on `research/forcing` at `ff21a89c`). The design issues G1 to G3 of the round-4 plan are
discussed in `design/DESIGN.md`.

## Proposed plan (Fable, round 4; to be revised on research/resizing)

- Layout: `Base.StableLogic` (Ω⁺, connectives, `stableTruth`, `classical`); `Base.Completion`
  (generic `Build`, plus the universal property); `V.Hierarchy` keeps the HIT as `V₀` with atoms
  sealed `opaque`; `V.Sheafified` defines `V♯ = Build V₀ (≡)`, η, `agree`, `realizeᵥ`, `pull`,
  `extend`, `∈ᵥ-induction`, subclass extraction. Recursive constructions (`Lset`, codes,
  Mostowski, rank) stay on `V₀`; model-facing chapters move to V♯.
- Waves: W0 Base.StableLogic, Base.Completion, generalize `FOL.ZFModel`/`FOL.Absoluteness` over
  `TruthValues`; W1 `V₀`, V.Sheafified, `V⊨ZF (sr) (Ω♯r)`; W2 L construction, L⊨Basic, separation;
  W3 the 58 `nr` chapters, `L⊨ZFC`/`L⊨GCH (sr) (Ω♯r)`, Origin; then (research/forcing) W4 the
  forcing tree, W5 geology and the mantle.
- Gates: W0 cold ≤ 197.05 s + 10 % (`make typecheck-cold`, dev/resizing/stage3/TASKS.md:373);
  W1 V cold ≤ 2× the per-line rate; W3 cold ≤ 400 s; stop near 8 GB.
- Prose and policy to change: `AGENTS.md` (the book's assumption becomes `sr` and `Ω♯r`;
  "classical logic holds inside the ¬¬-sheaves at ℓ"), Origin Theorems 1–3 wording,
  `Base.Resizing` recap, `Base.ResizedLEM` exposition, `L.Constructible` introduction,
  `README.md`, reading catalog, glossary (stable proposition, stable reading, completion);
  `site/assumption-policy.json` needs no pattern change (optionally forbid `NullResizing` as a
  module parameter).

## Files here

- `briefs/`: the briefs of rounds 1 to 5, the literature survey, the design round and the
  ImageShift round.
- `design/DESIGN.md`: the design round on `research/resizing`.
- The ImageShift and F3 rounds: results in `dev/findings/resizing/`.

## Correction after round 5 (2026-10-12): Replacement

Route 2 as first adopted does not give Replacement from `sr` and `Ω♯r`: Replacement on the
completion, and the internal Replacement schema on `V♯` in the stable reading, are both
equivalent to `ImageShift`. Details, proofs and the open questions are in
`dev/findings/resizing/principles/description-and-replacement.md` and
`dev/findings/resizing/open-questions.md`; the owner decision D1 is open.
