# Round 5: class forcing and the natural extensions of set-theoretic geology under route 2

`W = <forcing worktree>` (branch
`research/forcing`, HEAD ff21a89c). `S5 = <scratchpad>/vsharp5` (your only writable place).
Read first: `W/dev/resizing/stable-truth-2026-10-12/HANDOFF.md` (route 2, findings, owner
decisions; G2: Foundation as ∈-induction into stable predicates; G3: keep the level-(ℓ+2)
completion, use the sr-small level-(ℓ+1) copy where today's levels are needed) and its
`probes/round3/{Completion,Description,Scott,SheafifiedV}.agda`, `probes/round4/LSheafified.agda`.
The research/resizing session now owns the src/ migration; do not touch src/ or that branch.

## Question (owner)

Round 4 checked the mantle only. Check class forcing and the other targets at the natural
frontier of set-theoretic geology: how does route 2 (carrier = ¬¬-sheafification of V₀ at the
truth-value level, truth values Ω♯ (ℓ-suc ℓ), assumptions only StableResizing and Ω♯Resizing)
affect them, compared with the present design (sheaf reading, NullResizing)?

Targets, at least:
1. Class forcing: class names as Ω⁺-valued predicates on V♯ (level ℓ+2 objects); class-generic
   extensions; the forcing theorem for class forcing (definability and truth lemma), which can
   fail over GBC in general and holds for pretame forcings or under ETR_Ord / Kelley–Morse
   (literature: Holy, Krapf, Lücke, Njegomir, Schlicht; Gitman, Hamkins et al.; recall from
   memory and verify on the web if you can, citing URLs); second-order frameworks: GBC
   (predicative class comprehension) versus KM (impredicative comprehension: classes defined by
   quantifying over all classes); what each needs in our setting (a quantifier over
   `V♯ → Ω⁺` lives at level ℓ+2; is StableResizing one level up, or something else, required?;
   is class extraction ("a class unique up to ¬¬ exists") free for classes valued in Ω⁺?).
2. Grounds via class forcing (not uniformly definable in general) versus set-forcing grounds.
3. The ground axiom and the bedrock axiom, inner mantles, the mantle as a ground under large
   cardinals (Usuba: extendible), strongly downward directed grounds.
4. Bukovský's characterization of set-forcing grounds (uniform covering), Grigorieff's
   intermediate model theorem.
5. Vopěnka's theorem (every set is generic over HOD), the Vopěnka algebra, generic HOD, the
   generic mantle; HOD needs definability of satisfaction for V_α (truth predicates) and
   ordinal definability.
6. The generic multiverse (quantification over generic extensions of V via the forcing relation
   or Boolean values), multiverse truth.
7. Choiceless geology (grounds of ZF models, symmetric extensions, Usuba's work), since route 2's
   models may be studied without AC.
8. Anything else in this neighbourhood you consider natural (e.g. κ-cc grounds, Laver
   indestructibility, iterated ground constructions).

For each target: (a) carriers and objects needed (sets of V♯, stable subclasses, Ω⁺-valued
classes, classes of classes, quotients); (b) whether extraction, comprehension and the truth
lemma come from route 2's single construction with only `sr` and `Ω♯r`; (c) what more is needed
(e.g. resizing one level up, a truth predicate, a second-order framework), stated as precisely
as you can; (d) the same question for the present design, to see whether route 2 is better,
equal or worse there; (e) a confidence mark. Flag every case where route 2 needs a principle
beyond `sr` and `Ω♯r` (possibly at a higher level) or narrows the road.

## Probes

Optional, only to settle a decisive question (for example: class extraction for Ω⁺-valued
classes; whether impredicative class comprehension needs StableResizing at level ℓ+1; the
level at which a class-forcing truth lemma lives). Write only in S5 (copy `W/src` and the probe
files you need into S5); never write into W or its `_build`; `--safe` always; one Agda process at
a time and fewer than two machine-wide (another session may be running Agda; wait, do not
kill); `timeout 600`; seal transparent relations with `opaque` across module applications; no
postulates, holes or pragmas in anything reported as established; no Git commands that change
state. Web search and fetch are allowed for literature; cite URLs and say whether you read the
source.

## Return (inline, at most 1,500 words)

A table over the targets (carriers, route 2 needs, present design needs, flags, confidence),
then the details for every flagged case, the probe results (files, lines, seconds), and a short
recommendation for the owner on what to decide now (if anything) so that route 2 does not
narrow these roads. Distinguish checked facts, estimates and literature (read / abstract /
memory).
