# Round 3: the description axiom for V♯ as the single extraction principle

`W = <forcing worktree>`.
`S3 = <scratchpad>/vsharp3` (your only writable place).
Your earlier rounds: `.../scratchpad/vsharp/` (StableTruth, Agree) and `.../scratchpad/vsharp2/`
(StableLogic, ExtractionTransfer, StableForcingTruth); reuse their `src/` copies and `check.sh`
pattern (point the include path at them read-only, or copy into S3).

## Owner decisions and requirements (2026-10-12, binding)

- The owner lifts the rule that every assumption must be one of the resizing atoms.
- But the extraction principle that is actually adopted must have an equivalent formulation
  that is intuitive, principled and general-purpose: ONE principle, not one E for V♯ and
  another for each ground or carrier.
- Owner input from another session (claim, about 80% confidence, propositional-form principles
  only): NullResizing is irreducible over StableResizing (StableResizing ⟺ WLEM♯⁺, NullResizing
  ⟺ LEM♯⁺, both in `src/Base/ResizedLEM.lagda.md`); NullDenseTrue alone is NullResizing.

## The coordinator's proposal to test

1. Uniform collapse: "every ℓ-sheaf set with stable identity is an (ℓ+1)-sheaf" (sheafhood lifts
   one level), or E for every such carrier, implies NullResizing, because a null proposition Q
   is an ℓ-sheaf (`null→isSheaf`) with trivially stable identity and E with φ = const ⊤ gives
   ¬¬Q → Q (NullDenseTrue). Prove this in Agda.
2. Hence the principle must speak about the universe of sets only: the description axiom
   "a set uniquely determined in the ¬¬ sense exists", equivalently `Sheaf⁺ V♯` (V♯ is a ¬¬-sheaf
   at its own level). State it once for V♯ and derive E for: subclasses cut out by stable
   predicates (L; ground classes; names), checked in `ExtractionTransfer` (A1).
3. Quotients without a global well-order (your `NameStable` obligation): test Scott's trick.
   Represent each class of names (or any class-sized equivalence class of sets, e.g. an
   ultrapower) by the SET of its members of least rank, so the quotient becomes a subclass of
   V♯ and inherits E from the one axiom. Check whether this needs only the description axiom,
   `sr` (separation by the stable predicate) and the rank function already in `src/V`
   (look for ranks/V_α in `src/V/*` and `W/research/forcing/active/next/Geology/GroundHierarchy.agda`),
   and no well-order. If it works, `NameStable` is no longer needed.
4. Carriers that are classes valued in Ω⁺ (e.g. class names, `V♯ → Ω⁺`): check that they are
   (ℓ+1)-sheaves for free (Ω⁺ is a sheaf at its own level; function types into sheaves are
   sheaves), so they need no principle.

## Tasks

A. Probes in S3 for items 1 to 4 (small, `--safe`; anything open must be reported as open).
B. L and GCH audit: the real extraction sites (from your first report: `L/Axioms/Power:144`,
   `ExistentialReflection:361`, `GCH/HullCounting:2870`, `FormulaReflection:848`,
   `CardinalAbove:645`, `WellOrder/Base:459-476`, `GCH/{BelowSuccessorCardinal:66,
   CardinalRepresentative:227, Assembly:322, LeastWitnessMap:268}`; re-verify the list): for each,
   does it need only the description axiom and `sr` (and `Ω♯r` where the ledger already has it)
   in the stable reading? Probe the one or two hardest sites.
C. Forcing ground: estimate the change from abstract `ZFStructure` grounds (with `isSheaf ℓ S`)
   to grounds that are classes of V♯ (or Scott-trick quotients), in modules and lines of
   `W/research/forcing/active/next/`, and whether it narrows the road.
D. Foresight (the owner's explicit question): list the natural future formalization targets in
   forcing and set-theoretic geology (at least: generic extensions of grounds without a global
   well-order, Boolean-valued models V^B and Boolean ultrapowers, iterations and products, class
   forcing, symmetric extensions and permutation models, the generic multiverse and mantle,
   large-cardinal ultrapowers and inner models such as L[U] and HOD, countable transitive
   models, theorems quantifying over arbitrary abstract models, non-well-founded set theories or
   models without Foundation, set theory with atoms, multiple universe levels). For each, say
   which carrier it needs and whether that carrier gets extraction from the single description
   axiom (subclass, Scott's trick, Ω⁺-valued class), needs nothing (relational statements,
   Boolean-valued truth without a quotient), or would need a genuinely different principle.
   Flag every case of the last kind.

## Rules

As in `.../scratchpad/vsharp/brief.md` "Rules for probes": write only in S3; never write into W
or its `_build`; `--safe` always; one Agda process at a time, fewer than two machine-wide;
`timeout 600` per run; no postulates, holes or pragmas in anything reported as established; no
Git commands that change state.

## Return (inline, at most 1,500 words)

Verdicts for items 1 to 4 with files, lines and seconds; the audit table (B); the estimate (C);
the foresight table (D) with the flagged cases; your recommendation on adopting the description
axiom, its exact Agda statement and the resulting ledger for V⊨ZF, L⊨ZFC, L⊨GCH, K10 to K15 and
geology. Distinguish checked facts, estimates and literature recalled from memory.
