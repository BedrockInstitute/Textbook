# Round 4: route 2 adopted; L on the sheafified V♯, refactor plan, the mantle

`W = <forcing worktree>`.
`S4 = <scratchpad>/vsharp4` (your only writable place).
Earlier rounds: `.../scratchpad/vsharp/`, `.../vsharp2/`, `.../vsharp3/` (reuse `src/` copies,
`check.sh`, and the probes `Completion.agda`, `SheafifiedV.agda`, `Description.agda`,
`Scott.agda`, `StableLogic.agda`, `StableForcingTruth.agda`).

## Owner decisions (2026-10-12, binding)

- Route 2 is adopted: the model's carrier becomes the ¬¬-sheafification of the present V♯ at
  the truth-value level (your `Completion V♯ (≡)`, called V⁺ so far), with truth values in the
  stable reading `Ω♯ (ℓ-suc ℓ)`. External assumptions: only `sr` (StableResizing) and `Ω♯r`.
- The present definition of V♯ may be replaced outright: the NEW model keeps the name `V♯`
  (the present HIT gets an auxiliary name). The owner does not regard this as a change of the
  theorem statements (V⊨ZF, L⊨ZFC, L⊨GCH, K10 to K15 keep their names and meaning).
- Set-theoretic geology, including the mantle, is a future target of the owner.

## Tasks

A. L on the new V♯ (the one unverified link). In S4, build the smallest slice that decides
   whether L, L⊨ZFC, L⊨GCH and K14 need only `sr` and `Ω♯r` once the carrier is the
   sheafified V♯: define `isL` (or reuse the stage construction through the elementary embedding
   of the auxiliary HIT into the new V♯), show L is a stable subclass with extraction for free,
   and re-do the two hardest extraction patterns from your round-3 audit on it: the least
   ordinal (`L/ExistentialReflection:361`, `L/GCH/HullCounting:2870`, `leastOrd … nr`) and the
   least element of a set well-order (`L/WellOrder/Base:459-476`, `Least nr`), plus the small
   copy of `isL` (`L/Axioms/Power:144`). Report any step that still needs `nr` or anything beyond
   `sr` and `Ω♯r`.
B. Refactor plan (architecture decision, you decide): replacing V♯ in `src/` (V, L, FOL.ZFModel,
   Origin, Base.* as needed) and then the forcing tree (`W/research/forcing/active/next/`, 341
   modules) and geology. Give: the new module layout and names (the auxiliary HIT, the
   completion, where the stable truth values and the `Completion` construction live), the order
   of waves with gates (lines, seconds against `make typecheck-cold` / the forcing paired-run
   baselines: forcing tree 187.3 s cold, 40,239 lines), the assumption ledger per milestone, the
   performance hazards you already met (the 8 GB copy wall; S-1 sealing), which branch should
   carry the `src/` change (`research/resizing` owns the foundation and was back-merged into
   `research/forcing`; read `W/AGENTS.md` "Branches and worktrees" and the memory-free facts in
   the repo), and what in the book's prose and `site/` must change (chapters that state "classical
   logic holds inside the ¬¬-sheaves at ℓ", the assumption gate policy `site/assumption-policy.json`
   and the atomic-assumption rule in `W/AGENTS.md`, which now must admit `sr` as an assumed atom
   of the book). Estimates marked as such.
C. The mantle (the owner asks why round 3 flagged it). Explain precisely. The coordinator's view:
   with uniform ground definability (`Geology.GroundDefinability`: one fixed `groundFormula :
   PureFormula 2` with a set parameter; the Laver/Woodin-style theorem already proved), "x lies in
   every ground" is a first-order formula quantifying over set parameters r, hence an Ω⁺-valued
   predicate on V♯, a stable subclass with extraction for free; the flag would only apply to a
   second-order definition (intersection over arbitrary classes) or to extracting a class defined
   by an impredicative condition. Confirm or refute against the code, and list what a mantle
   formalization would need (e.g. "r codes a ground" as a formula, downward directedness of
   grounds, the mantle ⊨ ZFC, the generic mantle via the forcing relation), flagging every step
   that would need more than `sr`, `Ω♯r` and the stable reading.

## Rules

As before (`.../vsharp/brief.md` "Rules for probes"): write only in S4; never write into W or
its `_build`; `--safe` always; one Agda process at a time, fewer than two machine-wide;
`timeout 600` per run; seal transparent relations crossing module applications (`opaque`,
handbook S-1) to avoid the 8 GB wall; no postulates, holes or pragmas in anything reported as
established; no Git commands that change state.

## Return (inline, at most 1,500 words)

A: verdict with files, lines, seconds and the exact remaining gaps. B: the plan (waves, gates,
ledger, branch, prose/policy changes). C: the mantle analysis with flags. Distinguish checked
facts, estimates and literature recalled from memory.
