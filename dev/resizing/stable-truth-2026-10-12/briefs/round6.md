# Round 6: class forcing, the mantle and the natural extensions of set-theoretic geology under route A

`W = <forcing worktree>` (branch
`research/forcing`, HEAD ff21a89c). `R = <resizing worktree>`
(branch `research/resizing`, read only). `S6 = <scratchpad>/vsharp6`
(your only writable place).

Read first:
- `R/dev/resizing/stable-truth-2026-10-12/design/DESIGN.md` (route A is its recommendation,
  decision D1 (A): `Description ℓ = isSheaf (ℓ-suc ℓ) V♯` on the present HIT carrier, truth values
  in the stable reading `Ω♯ (ℓ-suc ℓ)` with `∃⁺ = ¬¬Σ`, `∨⁺ = ¬¬⊎`; ledger `V⊨ZF (sr) (Ω♯r)`,
  `L⊨ZFC` and `L⊨GCH` `(ds : Description ℓ) (Ω♯r)`, `sr` derived) and its probes in
  `design/probes/` (especially `Description.agda`, `DescriptionV.agda`, `ReplacementGap.agda`,
  `StableTruth.agda`, `SheafifiedV.agda`).
- `R/dev/resizing/stable-truth-2026-10-12/imageshift/REPORT.md` (ImageShift is equivalent to the
  internal stable-reading Replacement schema on the HIT; Description → RepShift → ImageShift;
  `sr ∧ Ω♯r → ImageShift` open).
- `W/dev/resizing/stable-truth-2026-10-12/HANDOFF.md`, section "Correction after round 5", which
  summarizes round 5 (the same check for route 2) and `W/dev/resizing/stable-truth-2026-10-12/briefs/round5.md`
  for the full target list. Round-5 probes: `W/dev/resizing/stable-truth-2026-10-12/probes/round5/{ClassLogic,Replacement}.agda`;
  round-4 mantle probe: `probes/round4/`.
- The forcing tree `W/research/forcing/active/next/` (forcing doctrine, `Forcing.*`, `K11`, the
  geology modules) for what exists today; it is stated under `NullResizing` and `Ω♯Resizing`.

The research/resizing session owns the src/ migration; do not touch src/ of either worktree or
the research/resizing branch.

## Question (owner)

Round 5 checked class forcing and the targets at the natural frontier of set-theoretic geology
under route 2 (sheafified carrier); round 4 checked the mantle. Do the same check for route A:
carrier the present HIT `V♯`, one principle `Description` (with `Ω♯r`) wherever the present design
uses `NullResizing`, `V⊨ZF` itself under `sr` and `Ω♯r` only. How does route A affect these
targets, compared with route 2 and with the present design (sheaf reading, `NullResizing`)?

Targets: all eight of round 5 (class forcing and GBC/KM, class-forcing grounds, ground and
bedrock axioms and inner mantles and the mantle as a ground, Bukovský and Grigorieff, Vopěnka,
HOD and the generic mantle, the generic multiverse, choiceless geology, other natural targets such
as κ-cc grounds and iterated grounds), plus the mantle itself (uniform ground definability,
downward directedness, the mantle as an intersection over grounds).

Points specific to route A to settle:
1. Which arguments iterate a ¬¬-unique choice over a small or class-sized index (rank suprema,
   Scott's trick, covering functions, ground enumerations by parameters, Vopěnka algebra
   construction, HOD by ordinal definability) and whether `Description` at level ℓ suffices or a
   higher level, `DNS♯`, or `NullResizing` is needed.
2. Class extraction and KM comprehension: classes are `V♯ → Ω♯ (ℓ-suc ℓ)` at level ℓ+1 or ℓ+2;
   does a quantifier over classes need `Description` or `StableResizing` one level up
   (`Description (ℓ-suc ℓ)` on what carrier?), and is a single-level principle enough?
3. The forcing extensions themselves: a generic extension's carrier (names modulo forcing
   equivalence, or the forcing tripos's ZF-algebra) must satisfy the principles the book assumes of
   `V♯` if geology iterates forcing (grounds of grounds, extensions of extensions). Does
   `Description` transfer from the ground to a generic extension, and to a ground (inner model)?
   Compare: `NullResizing` transfers trivially (a statement about the metatheory's universe), while
   `Description` is a property of one carrier. This is the owner's generality condition ("not one
   E for V and another for the ground"); flag any target that needs a second principle.
4. Whether any target needs `Description` for a carrier other than `V♯` (L, HOD, grounds,
   extensions, class-sized Boolean-valued models), and whether that follows from `Description` on
   `V♯` (for definable inner models, presumably by restriction) or is new.

For each target: (a) carriers and objects needed; (b) whether route A with `Description` and
`Ω♯r` suffices; (c) what more is needed, stated precisely; (d) the same for route 2 (from round 5)
and the present design; (e) a confidence mark. Flag every case where route A needs a principle
beyond `Description` and `Ω♯r` at level ℓ, or a per-carrier principle.

## Probes

Optional, only to settle a decisive question (for example: `Description` transfers to a generic
extension's carrier or to a definable inner model; class extraction under `Description`; whether
a class-indexed collection needs `Description (ℓ-suc ℓ)`). Write only in S6 (copy `R/src` or
`W/src` and the probe files you need into S6, following the layout of the round-5 scratch
`.../scratchpad/vsharp5`: `check.sh`, `probe.agda-lib`, `logs/`); never write into W, R or their
`_build`; `--safe` always (never run Agda without it, never write `_build/dependencies`); use the
pinned compiler `W/_build/outcrop-agda/bin/outcrop-agda`; `GHCRTS="-A64m -I0 -M8g"`; one Agda
process at a time and fewer than two machine-wide (check `pgrep -fl agda` first; another session may
be running Agda; wait, do not kill); `timeout 600`; seal transparent relations with `opaque` across
module applications; no postulates, holes or pragmas in anything reported as established; no Git
commands that change state. Web search and fetch are allowed for literature; cite URLs and say
whether you read the source.

## Return (inline, at most 1,500 words)

A table over the targets (carriers, route A needs, route 2 needs, present design needs, flags,
confidence), then the details for every flagged case, the probe results (files, lines, seconds),
and a short recommendation for the owner on what to decide now (if anything) so that route A does
not narrow these roads. Distinguish checked facts [C], estimates [E] and literature [L read /
abstract / memory].
