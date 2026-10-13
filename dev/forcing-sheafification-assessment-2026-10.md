# Sheafifying the forcing research: assessment

Date: 2026-10-11. Status: assessment complete; the owner accepted all five recommendations in
section 7 on 2026-10-11 (D3 conditional on probes P1 to P3). The tier-1 prune is done.
The port is complete in the staging root `research/forcing/active/next/` (interface decisions
1 to 58 in its `PORTING.md`; layers 3 to 6 in
[forcing-categorical-architecture-2026-10.md](forcing-categorical-architecture-2026-10.md)):
every legacy module has a ported module or a named successor. On 2026-10-12 the acceptance
record moved to `next/` (eight requirements remapped with the owner's approval; 341 sources,
37 requirements, 0 problems, gate recorded) and the legacy tree `current/` was removed. See
"Result" in section 6.
Branch `research/forcing` after the back-merge of `research/resizing` (`1c722596`).
Present proof status lives in [research/forcing/STATUS.md](../research/forcing/STATUS.md).

## 1. Question

After the merge, `src` is LEM-free: classical logic holds inside the ¬¬-sheaf layer (`Ω♯`),
and the book assumes the atoms `NullResizing` and `Ω♯Resizing`. The forcing research tree
(445 modules, 47,271 nonblank lines) still targets the old `src` (`Base.Classical`, `LEM`
parameters, `ZFStructureₕ`). The owner asked to port ("sheafify") all of it, with priority on
forcing as sheafification beyond ¬¬, under three tests: real gains, no road narrowing, and
measured gains in lines and build seconds.

Four Opus assessments were made: a port inventory, a design study with Agda probes, a profiled
cost model, and an adversarial review of the three. Their data and probes are session-local;
the conclusions are recorded here.

## 2. Baseline (measured)

One profiled cold check of the old tree against the old `src` interfaces: 410.76 s wall,
7.08 GiB, module sum 404.0 s (an earlier unprofiled run gave 425.56 s; treat 405 to 426 s as the
band). The seconds are concentrated in instantiation modules, not in the Boolean or forcing
layers:

| Cluster | Seconds |
| --- | ---: |
| Geology | 71.9 |
| Cohen, CCC, cardinals | 68.0 |
| L instance (K10, K11, K14, K15) | 66.1 |
| Names and evaluation | 44.5 |
| Boolean algebra, regular open | 37.1 |
| Axiom transfer | 35.0 |
| Forcing relation and truth | 30.9 |

The four slowest modules (`K11.LCohen`, `Geology.CandidateSyntax`,
`Geology.GroundDefinability`, `Forcing.GroundEmbedding`) take 63.3 s in 631 lines. The
Boolean-algebra core checks in 0.89 s.

Reachability from the headline results (K15 semantic CH independence, `Geology.LCohenGround`)
and the 37 acceptance modules leaves 66 modules, 4,290 lines and 56.4 s outside every closure
(tier 1). A further 59 modules, 5,480 lines and 54.9 s are needed only by acceptance
milestones (tier 2).

## 3. Forcing beyond ¬¬: what it can and cannot mean

- The forcing translation is already the double-negation translation relative to the condition
  order: `forceCode` builds ∨ and ∃ as negations of negations
  (`Forcing/FormulaCode.agda:167,170`). That is the ¬¬ (dense) topology of presheaves on P;
  for P = 1 it is the book's ¬¬.
- A dense host topology whose sheaves satisfy excluded middle is ¬¬ (proved in a probe). So
  classical forcing cannot be a second host topology; it has to be internal to a ground that
  sees P as a set. Host-level `V^{RO(P)}` adds nothing over the ground `V♯`.
- Arbitrary ordinary ZFC grounds (L in K14 and K15, every geology ground) must stay supported.

Designs considered:

| Design | Verdict | Reason |
| --- | --- | --- |
| D1. Nucleus layer generalizing `Base.DoubleNegationSheaf` and `V♯` | Never | Probed: works without changing `src` consumers, but no consumer; about 900 of 1,300 lines are ¬¬-specific (density, Booleanness, smallness). |
| D2. Host Boolean-valued `V^B` generalizing `V♯` | Never as a replacement | 3 to 5 k lines, a new ZF proof, cannot reach internal grounds. |
| D3. Forcing doctrine: admissible regular sieves on the condition order, as an instance of `FOL.Hyperdoctrine` | Recommended | Probed (below). |
| Kripke-indexed hyperdoctrines, order-based `TruthValues` | Never | No consumer. |

## 4. D3, the forcing doctrine

`Pred n` is the admissible, environment-indexed, `Neg ∘ Neg`-closed sieves, with
`Neg f p = Π q ≤ p. ¬ f q`; ∨ and ∃ are the negative ones, as in `forceCode`. It is a
`FOL.Hyperdoctrine` instance with a constructive `isBoolean`. The generic point
`act a = ¬ ∀ p ∈ G. ¬ a p` is a `Morphism` into the one-condition doctrine, and the truth lemma
for every formula is `Morphism.Elementary.elementary`. Admissibility is uniform definability
through `src`'s `Def`, which is what keeps arbitrary internal grounds supported.

Probes, all `--safe`, exit 0, no excluded middle, no resizing atom: doctrine 189 lines 2.2 s;
generic point and truth lemma 145 lines 5.1 s; admissibility from `Def` 59 lines 0.08 s;
instances at host `hProp` and at `Ω♯⁺` with large carriers, plus the P = 1 bridge `toΩ♯`,
0.19 s.

Honest scope (adversarial review):

- The truth lemma is atom-free relative to the name setoid and to negatively stated genericity.
  The atom `NullResizing` moves to three places: deriving negative genericity from ordinary
  genericity (the generic suppliers), realizing the one-condition doctrine in the quotient model
  with `sheafTruth`, and the ordinary ZFC library. Every theorem endpoint keeps `nr`.
- Of the 93 places where the old tree applies `LEM`, D3 removes about 17 to 28; about 65 to 76
  remain and become `nr` case splits (22 atomic ones are free at `V♯` and L by local smallness).
- Its line savings overlap with the hyperdoctrine deduplication (`Coding.instantiate`,
  `Definability.Defined`, `FormulaRenaming`, the two truth lemmas); they are counted once below.

Links probed after the review (all `--safe`, exit 0, 943 lines together, 8.1 s cold):

- (P1) Value map to coded regular-open sets: 176 lines, 0.55 s, no atom. An admissible regular
  sieve determines a regular code whose membership on positive conditions is the sieve; the map
  sends ⊤ ⊥ ∧ ¬ ⇒ and the negative ∨ to the coded operations, ∀ and the negative ∃ to greatest
  lower and least upper bounds; the generic point factors through it. Gaps: a concrete ground
  instance from `OrdinaryZFC` (estimate 150 to 300 lines); the exact generic roundtrip needs G
  to be ¬¬-stable, which at `Ω♯⁺` is an instance of `NullResizing`.
- (P2) Realization: 215 lines, 3.9 s. The surjective-homomorphism lemma over `Pullback.Along`
  needs no atom and no Booleanness; `NullResizing` enters only as ¬¬-stability of `Ω♯⁺`
  (regularity of sheaf truth values, ¬¬∨ to ∨̃, ¬¬∃ to ∃̃).
- (P3) Sheaf quotient `_/♯_`: 116 lines, 0.15 s, no atom, with `isSheaf`, eliminators, the
  universal property and effectiveness `([a] ≡ [b]) ≃ ⟨ R a b ⟩♯`. Together with P2 it gives the
  forcing theorem for the quotient model, assuming the congruence (the real extensionality
  work) and negative genericity.
- Bundling the D3 telescopes into records (handbook M-11) took the doctrine and generic point
  from 2.49 s and 5.66 s to 0.34 s and 0.81 s (paired, cold).

Revised estimates: stage 3 becomes −1.5 to −3.0 k lines and −15 to −30 s (basis: the old
value, regular-open, Boolean-formula and ultrafilter modules measure 2,287 lines and 31.2 s).

The links probed above were open at the time of the review: (P1) a value morphism from admissible regular
sieves to the internal coded regular-open algebra (`Forcing.RegularOpen`), which would make
Boolean values, the generic correspondence and the ultrafilter point one theorem; (P2) the
realization of the one-condition doctrine in the quotient model through a surjective
homomorphism lemma on `src`'s `Pullback.Along`; (P3) a sheaf quotient.

## 5. The plain port onto the ¬¬-sheaf foundation

- Carrier: every structure becomes `ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)` with `sheafTruth`, as for
  `V♯` and L; no universe level changes at the L instance.
- `LEM` becomes `nr`: excluded middle for `Ω♯⁺` propositions is equivalent to `NullResizing`.
  Ledger: the abstract core and geology need `nr`; K14, K15 and `LCohenGround` need `nr` and
  `Ω♯r`, which `L⊨ZFC` already consumes. No new atom.
- Real mathematical work: (1) `uniquely` (`Forcing/OrdinaryOperations.agda:40`) becomes
  `extract` and needs a sheaf carrier; state `isSheafS` as a hypothesis of that bridge, not as
  a field of `OrdinaryZFC`. (2) Extension carriers are set quotients, which are not sheaves:
  one generic sheaf quotient `_/♯_` with effectiveness, modelled on `Bool♯`, used in one
  realization lemma per presentation. (3) A few data-by-cases and host-decision sites
  (`InternalBooleanDecision`, K11 `CountablePoset`, `LSkolemHull`, `NatCoding`).
- Mechanical part: a draft codemod rewrites 18,676 lines; 316 modules need nothing else.
  Estimated net +0.7 to +2.7 k lines; seconds within ±10 % only if extract-based definitions
  are sealed at birth (handbook S-1, S-5, C-23) and `with lem` becomes typed continuations (E-2).

## 6. Combined plan and targets

Order: prune tier 1, probe P1 to P3 plus a pilot port of three high fan-in modules, then port
straight into D3 form (the forcing core is rewritten, not ported first).

| Stage | Lines | Research seconds | Basis |
| --- | --- | --- | --- |
| Baseline | 47,271 | 410.8 (module sum 404.0) | measured |
| 1. Prune tier 1 | 42,981 | 373.3 | measured once, with one other Agda process running (derived: about 354) |
| 2. Port (core and acceptance, without the modules D3 replaces) | +0.5 to +2.3 k | ×0.9 to ×1.15 | estimate |
| 3. D3 with deduplication | −1.2 to −3.0 k | −10 to −35 | estimate; part depends on P1 |
| 4. Hot-spot hygiene | about 0 | −20 to −35 | estimate; needs per-definition profiles |
| Net | 40.5 to 44.1 k | 250 to 375 | estimate |

Committed target: at most 44.1 k lines and 375 s; stretch 41 k lines and 300 s. A port
inflation of +15 % would cancel stages 3 and 4, hence the pilot gate. Whole-system estimate
(`src` plus tree): about 614 s before, 450 to 575 s after.

**Result (2026-10-12, measured).** Paired cold checks in one session, no other Agda process,
research modules cold against precompiled `src` interfaces (old `src` for the legacy tree, new
`src` for the staging tree):

| Tree | Modules | Nonblank lines | Cold check | Peak memory |
| --- | ---: | ---: | ---: | ---: |
| Baseline (before the prune) | 445 | 47,271 | 410.8 s | 7.8 GB |
| Legacy after the prune (`current/`) | 379 | 42,981 | 361.9 s | 7.3 GB |
| Staging tree (`next/`) | 338 | 39,804 | 183.0 s | not recorded (2.7 GB at 304 modules) |
| Final tree (`next/`, with the wave-6 acceptance modules) | 341 | 40,239 | 187.3 s | 2.6 GB |
| Route-2 tree (`next/` on the stable-truth `src`, 2026-10-14; median of three) | 343 | 40,646 | 190.2 s | 2.9 GB |

Against the baseline: −7,467 lines (−15.8 %) and −227.8 s (−55.5 %); against the pruned
legacy tree: −3,177 lines (−7.4 %) and −178.9 s (−49.4 %). Both the committed target (44.1 k
lines, 375 s) and the stretch target (41 k lines, 300 s) are met. All modules are `--safe`
with no postulates, holes, termination pragmas, `Dec`, `lem` or host choice.

Gates: each wave is cold-checked with a fixed budget, paired runs, `--profile=modules`, one
research Agda process; any port slice above 1.1 times its baseline module sum stops the wave
for diagnosis.

## 7. Owner decisions (accepted 2026-10-11)

1. Delete tier 1 (66 modules, 4,290 lines, about 56 s) before porting. None is an acceptance
   module; host examples return as D3's `hProp` instance.
2. Tier 2: no wholesale deletion. It contains `Forcing.InternalNameValues` (geology B1, B3), the
   CCC and finite-map modules (products, iterations) and the internal RO(P) tower (intermediate
   models). Instead remap the K5 (and possibly K2, K4) acceptance requirements to D3 corollaries.
3. Adopt D3 as the definition of the forcing relation, conditional on P1 to P3. Wording:
   forcing as the double-negation sheaf semantics of presheaves on P, the book's `Ω♯` being
   P = 1. `src`'s `Ω♯` is not redefined.
4. New generic pieces (`_/♯_`, the surjective-homomorphism lemma) live in the research tree now,
   as candidates for `src/Base` and `src/FOL` at merge time.
5. Ledger: `nr` as an explicit parameter only where consumed; no "classical ground" record field
   until a consumer exists; the D3 layer stays atom-free; `Ω♯r` only in the L instances.

## 8. Road-narrowing guards

Keep D3 generic in its negative logic and `OrdinaryZFC` free of `isSheafS`, so host examples
and Boolean-valued experiments remain expressible. Bundle the probe's parameter telescopes into
records (handbook M-11). Seal only extract-derived operations, never name constructors or
`val_C`. Do not thread `nr` into the D3 layer by porting `Logic` and `Definability` as they
are. Redesign host decisions (`K11/NatCoding`) rather than adding a host principle.

## 9. Next: the categorical architecture (owner, 2026-10-11)

After tracks A (port of the core-independent modules) and B (D3 core) finish, the owner wants
the forcing results organized in categorical layers, with architecture decisions made by Fable
subagents:

0. Logic: hyperdoctrines and triposes (`FOL.Hyperdoctrine`).
1. Ground: the doctrine of definable classes of an arbitrary ordinary ZFC structure (D3's `Adm`).
2. Forcing tripos: admissible regular sieves on the condition order (D3).
3. Names as the initial ZF-algebra of the forcing tripos, with one generic theorem that it
   satisfies ZF, replacing the per-axiom transfer of K6 (about 4,900 lines, 35 s). First step:
   a probe (extensionality and pairing through the generic transfer), measured in lines and
   seconds, before any replacement.
4. Generic extensions as points of the tripos: the generic filter and the ultrafilter quotient as
   two points, the extension as the quotient along a point (`_/♯_`, surjective lemma).
5. Cohen and ¬CH in this language (the ¬¬-sheaf argument), with ccc preservation.
6. L instances and geology, expected to stay set-theoretic.

Literature attributions in this section (Fourman; Joyal and Moerdijk; Awodey, Butz, Simpson and
Streicher; Hyland, Johnstone and Pitts; Mac Lane and Moerdijk chapter VI; Fourman and Scott;
Blass and Scedrov) are from memory and must be checked against the sources before they are cited.
