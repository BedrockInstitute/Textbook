# Brief: final form of route 2 on research/resizing (design round)

Date: 2026-10-12. Coordinator: the research/resizing session. Model: Fable 5.1.

## Situation

The owner adopted route 2 (see `../HANDOFF.md`, read it completely first): the model carrier
`V♯` becomes the truth-value-level ¬¬-sheafification of the present V♯ HIT (the HIT gets an
auxiliary name, proposal `V₀`), truth values move to the stable reading `Ω♯ (ℓ-suc ℓ)`
(∃ = ¬¬Σ, ∨ = ¬¬⊎), and the milestones assume only `StableResizing` (`sr`) and `Ω♯Resizing`
(`Ω♯r`); `NullResizing` leaves the milestones. The owner does not count this as a change of
theorem statements. The rule "every assumption is a resizing atom" is lifted, but any adopted
principle must be intuitive, principled and single; route 2 should need none.

Owner answers (2026-10-12):
- G2: Foundation is stated as ∈-induction into stable predicates (replacing
  `WellFounded♯ _∈ᵗ_ ℓ`, `FOL.ZFModel`).
- G3: keep the level-(ℓ+2) completion; where today's levels are needed (L, and later L[G] on
  research/forcing), use the `sr`-small level-(ℓ+1) copy, provided as a lemma.

The probes in `../probes/round1..4` were checked against forcing's `src/` at `ff21a89c`. The
present research/resizing `src/` differs from it in 121 files (about 2,700 more lines here:
ledgers, `Base.ResizedLEM`, prose). 60 files mention `NullResizing`; 58 take `(nr : NullResizing ℓ)`.

## Task

Settle the final concrete form of route 2 against the present `src/` of this worktree, so that
the owner can approve it and Opus/Sonnet can implement it without further architecture choices.
This is design work plus validating probes; do not change `src/`.

Deliver `../design/DESIGN.md` (English, no CJK, no em dashes; mark each claim [C] checked in
Agda with file, [E] estimate, [L] literature) covering:

1. Module layout and names: new chapters (e.g. `Base.StableLogic`, `Base.Completion`,
   `V.Sheafified`), what stays on `V₀`, what moves to `V♯`, final names (`V₀` or better, `Build`,
   `η`, `realizeᵥ`, `extend`, `∈ᵥ-induction`, the `sr`-small copy), and where each sits in the
   catalog order (chapters import only earlier chapters; every definition must reach Origin).
2. Exact new statements of `V⊨ZF`, `L⊨ZFC`, `L⊨GCH` and Origin's re-exports, with the new
   ledgers (per axiom: none / `Ω♯r` / `sr`), and the changes to `FOL.ZFModel` records
   (`isZF₀Model`, `ZFLift`, `assemble`, `isBasicModel`, `BasicLift`, `assembleBasic`,
   Foundation per G2) and to `FOL.Hyperdoctrine`/`FOL.Semantics`/`FOL.Absoluteness`
   (generalization over `TruthValues`).
3. A census of every `nr` consumption site in the present `src/` (file:line), classified
   (small copy, least element, classical decision, other) with the route-2 replacement for each,
   and the G1 member-data issue (`⟪_⟫` users) resolved concretely.
4. The fate of `NullResizing` and the material around it (`Base.Resizing`, `Base.ResizedLEM`,
   `Base.InternalLEM`): what stays as research content, what is reworded, what is removed.
5. Wave plan with checkpoints, cold-check budgets and stop rules (handbook rule IDs), and which
   human-reviewed chapters (`site/reading-catalog.json`) are substantively rewritten (their
   `human_reviewed` will be set false).
6. Policy and prose changes: `AGENTS.md` assumption sections, `site/assumption-policy.json`,
   glossary entries (stable proposition, stable reading, completion, ...), Origin wording,
   README; give the proposed new English text of the AGENTS.md assumption rules.
7. Risks and open points needing an owner decision, each with a recommendation.

Validate the form by porting the decisive probes (at least `Completion`, `SheafifiedV`,
`StableLogic`, `LSheafified`, plus the `∈ᵥ-induction` Foundation and the `sr`-small copy of G3)
onto a scratch copy of the present `src/` and checking them.

## Rules

- Read first: `../HANDOFF.md`, the probes, `AGENTS.md`, `dev/cubical-agda-performance.md`
  (cite rule IDs), `dev/resizing/stage3/TASKS.md` §16–20, `dev/resizing/open-problems.md`,
  `site/STYLE-agda.md`, and the real definitions in `src/` (Base.Resizing, Base.ResizedLEM,
  Base.InternalLEM, Base.DoubleNegationSheaf, FOL.*, V.*, L.Model, L.Constructible,
  L.WellOrder.Base, L.GCH.Theorem, Origin). Existing prose is not proof.
- Writable paths only: `dev/resizing/stable-truth-2026-10-12/design/` and the ignored scratch
  tree `_build/route2-design/` (copy `src/` there; put probes beside it). Do not edit `src/`,
  `site/`, `AGENTS.md` or anything else. Never change Git state (no add, commit, stash, checkout).
- Agda: pinned compiler `_build/outcrop-agda/bin/outcrop-agda`, pattern of
  `../probes/check-example.sh` (W = this worktree). At most ONE Agda process from you, and before
  each start check that the machine total (`agda` and `outcrop-agda`) is below 2; if busy, wait
  and retry, never kill other processes. `GHCRTS="-A64m -I0 -M8g"` exactly, never raised.
  Wall-clock `timeout` on every run; read Agda's own exit code. A run hitting the heap limit is
  not rerun unchanged: apply the handbook (seal with `opaque`, S-1/S-2/S-5). `--safe`, no
  postulate, hole, TERMINATING or trustMe.
- Do not check the complete Origin closure; check only the probe modules and their imports.
- Final message: a short summary (decisions, [C]/[E] status, owner questions), the path of
  DESIGN.md, and the probe files with their check commands, exit codes and seconds.
