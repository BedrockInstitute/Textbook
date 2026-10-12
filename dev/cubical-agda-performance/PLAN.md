# Plan: examples for the remaining rules

Working file for the rewrite of [the performance handbook](../cubical-agda-performance.md) around
this example project. Delete it when every rule has been rewritten.

## State

Rewritten with examples: the front matter, Part 0, Part 1 (A-1 to A-12), Part 2 (C-1 to C-30),
Part 3 (S-1 to S-16), Part 4 (E-1 to E-14), Part 5 (I-1 to I-6), Part 6 (R-1 to R-5), Part 7 (M-1
to M-19), Part 8 (P-1 to P-12) and Part 9 (W-1 to W-3), 117 rules; I-7 and X-11 were reduced to
pointers (decision 1 below). S-15 (case 4) and E-4 carry the batch-2 `with` qualifier. Every other
rule (Parts 10 to 13) still cites the unpublished archive (`archive: <path> <entry>`). The count

```sh
grep -cE '\b(L|V|FOL|Base)\.[A-Za-z]|src/|dev/resizing|\b[0-9a-f]{7,40}\b|archive:' \
  dev/cubical-agda-performance.md
```

gives 143 (193 before batch 4, 220 before batch 3, 252 before batch 2, 320 before batch 1),
including one descriptive sentence in "Sources" that goes when the last citation goes. Some
citations wrap onto a second line (`agents-2026-09-05/tasks/...` without `archive:`); remove the
whole parenthesis.

## Owner decisions applied (2026-10-12, batch 1)

1. **Merge.** C-7 holds the rule "do not restate an inferred type in a second spelling" and its
   evidence. I-7 is reduced to "write types where Agda would otherwise create a metavariable", with
   a pointer to C-7. X-11 points to both and to the C-7 example. All three IDs stay.
2. **A-9.** Re-measured and corrected; see the findings below. Q-2 got one corrected sentence (the
   profile kinds are exclusive). The readings in Q-3, M-11 and M-12 are consistent with the
   correction and are left to their batches (notes below).
3. **Runner features.** `--repeat N` (order-reversed rounds, a summary line with median, minimum,
   maximum and spread), `GHCRTS` and `agda_procs` in every `results.tsv` line, and `--gut NAME` (a
   staged copy with the definition's clauses replaced by holes, expecting exit 42 and the
   `Unsolved interaction metas` message). All three are documented in the project README and were
   tested on A-1 (2026-10-12: `--gut agree` exit 42 in 0.26 s for both examples; `--repeat 2`
   spreads 0.8 % and 4.3 %). Holes exist only in the staged copy.

## How to rewrite a rule (from the pilot)

1. Keep the ID, title and substance. Do not merge or split (proposals below).
2. Remove every archive citation and every name of the source development's modules, paths or
   revisions. Keep the figures as anonymous **Evidence** ("a 6,718-line module", "one declaration").
   Replace "the archive" by "the source development" and "chapter" by "module".
3. Write the bad and the good example, run them with `run.sh`, and add an **Example** field: the two
   paths, one sentence on each form, the size, the times (and RSS when memory is the point), the
   date. Say "not reproduced small" when the example shows the pattern but not the cost.
4. When the example contradicts or refines the rule, say so in **Limits** or **Why** and keep the
   source figure as evidence (see A-7, A-9, A-11).
5. Reuse the shared engine before inventing one: `Tree.agda` (two spellings of a 2^n tree, the
   standard conversion cost), `Formula.agda` (built tree under an evaluator), `Kit.agda` (module
   applications), `Hierarchy.agda` (HIT-presented sets, below). Add a new `Examples/Common` module
   only when two or more rules need it, and add its imports to `Examples/Floor.agda`.
6. Write the final figures from one `run.sh --repeat 2` sweep of the whole part (medians), after
   every module of the part compiles.

## Findings that bear on later rules

From the pilot:

- R-1, M-11: a record whose 40 field types named trees of depth up to 40 exhausted the 8 GB heap in
  42 s; the same 40 types as module parameters checked in 1.1 s (2026-10-12). The wall was not
  profiled and not re-run (H-6). It is the R-1 example at a smaller depth.
- A-3, I-1: Agda inverts a constructor-headed function at most 49 times and then leaves the
  constraint blocked (`A3Blocked`). It also compares the arguments of a shared head before
  normalizing, so an implicit is cheap when the argument shows the lemma's head.
- A-11, H-7, H-8: at the example's scale the peak of a process is set by its heaviest declaration;
  three heavy declarations raised it 4 %. A memory-accumulation example needs definitions that leave
  live data behind (for instance solved metas or large instantiated types), not conversions.
- A-7: the wide-telescope cost appears as `Coverage`, `Serialization` and `TypeSig`, not
  `DeadCode`, at 80 x 80.

From batch 1:

- A-9 (settled). Agda 2.8.0's source (`Agda.TypeChecking.Monad.Benchmark.benchmarking`,
  `Agda.Benchmarking.isDefAccount`) makes the profile kinds exclusive: under
  `--profile=definitions` only `Definition` accounts are active, so every internal phase inside a
  definition's check (its signature, clauses, coverage, metas and occurs checks) is billed to the
  definition. Four examples confirm it (`A9Bad`, `A9Good`, `A9Occurs`, `A9Apply`): an occurs check
  of 249 ms is billed to its definition, the same occurs check in a module application's argument
  (257 ms) to `Miscellaneous`. The unattributed share is module telescopes, module-application
  arguments, positivity, termination and the interface phases; a definition that stores a large
  solved term pays 1.3 s of unattributed serialization, instantiation, dead code and positivity for
  it. The source development's split of its residue into `OccursCheck` and `TypeSig` matched totals
  across two profile kinds and is refuted for signatures and for occurs checks inside definitions.
  X-14 can cite this as a refuted inferred diagnosis.
- Q-2 (later batch): its Detect line "positivity or `CheckRHS` costs missing from the definitions
  profile" holds only for checks outside definitions; `CheckRHS` of a definition is billed to it.
- Q-3, M-11, M-12 (later batches): their readings ("most time is in `Miscellaneous`" for a wide
  telescope; "module-header elaboration with no definition attributed") agree with the corrected
  A-9. Only wording needs the A-9 terms; no re-measurement is needed for the attribution.
- The HIT engine reproduces the C-2 ladder at small sizes: a conversion between `iter n sucV x` and
  the explicit chain at a variable `x` costs 0.2 s above the floor at depth 2, 9 s at depth 3, and
  more than 120 s at depth 4. Depth 3 is the working size for any rule about towers.
- Not reproduced small in Part 2: C-8 (a written composite costs nothing when its endpoints are
  spelled as the factors'), C-13 (transports at a variable family are free), C-19, C-20, C-21
  (memberships and constructions at a variable set reduce at once), C-26 (cubical's forward map is
  itself a two-clause recursion; the univalent route does not compute at all, `C26Stuck`), C-27
  (transport along a constant path of a data type reduces at once). Partly: C-4 (the
  module-projection form), C-5 (two inline elaborations cost about 3.6x one named proof above the
  floor, not 681x), C-17 (no variable-arity transform), C-28 (one cell per axis of the 2x2), C-29
  (no second binder).
- Holes and postulates stay out of the example sources; gut tests use `run.sh --gut` (Q-5, Q-6,
  Q-23). Agda writes no interface for a gutted module, so a gutted time omits the interface phases.

From batch 2:

- `with` (E-1, E-2, E-4). In Agda 2.8.0 the generalization step of `with` normalizes the whole
  goal, whether or not the goal mentions the scrutinee and whether or not the scrutinee is a
  variable: `E2Variable` (a `with` on a variable `Bool` at `Fam (full 16)`) took 6.04 s against
  9.91 s for `E2Bad`. Sealing the whole goal stops it (`E2Sealed`, 0.86 s). S-15 case 4 ("the cost
  is a `with` abstraction", a seal does not help) and E-4's "the seal alone inert" hold only for a
  seal that leaves the heavy term visible in the goal; S-15 and E-4 took the one-line pointer to
  `E2Sealed` in batch 3, and X-rules that cite `with` should use the E-2 wording.
- Inversion (I-1, I-6, A-3). Inverting a constructor-headed evaluator or predicate against the
  normal form of a second spelling grows about 4x per tree level in time and memory (`I1Bad`: 1.77,
  5.51, 20.59 s at depths 10, 11, 12; a heap wall at depth 14 after 125 s; a `Fam`-valued predicate
  ran past 180 s at 7.0 GB at depth 14). Neither wall was re-run (H-6). Depth 11 is the working
  size.
  `A3Bad` inverts `mirror` against `full 18` in 3 s: the steep growth needs a type-valued head.
- Truncation (E-12). The library's `PT.rec` does not force the payload type; a definition by
  clauses on `∣ x ∣₁` forces its weak head normal form (`E12Bad` against `E12Rec`). Only a payload
  with an expensive weak head normal form costs: `Even (leaves (full n))` does, `Fam (full n)` does
  not. Use this for E-10, E-11 and the HIT rules of Part 8 (P-11, P-12).
- Library combinators (I-3, P-3). `ΣPathP` with its implicits inferred at `Fam (full 14)` costs
  8.75 s; giving the family alone does not help (9.07 s), the endpoints alone help little (6.97 s),
  both together cost 0.34 s. P-3's example can reuse `I3Bad` as its bad form.
- Opaque predicates (I-6). An implicit passes through an opaque proposition-valued predicate applied
  at the same spelling on both sides (`I6Opaque`), contrary to I-6's Why; a candidate for
  Appendix C.
- `let` patterns on records compile to projections (`E4Let` costs what `E4Good` costs).
- Not reproduced small in Parts 4 and 5: E-5, E-8, E-9, E-13 (a lines lever) and E-14; E-10 (a
  procedure) and E-11 have no pair. Partly: E-1 (its cost is the `with` of E-2; inline branches at a
  goal fixed by the context are free, `E1Inline`), E-3 (time yes, memory flat), E-6 (the per-clause
  cost is a conversion in each clause, not independent of the body), E-12 (the clause, not
  `PT.rec`), I-2 and I-4 (fast failures, not the tens of seconds or the heap wall). Expected
  failures: `E1Inferred`, `E7Bad`, `I1Blocked`, `I2Bad`, `I4Bad`, `I5Bad`, `I6Bad`.
- No new `Examples/Common` module was needed: the truncation rules use local one-line families.
  `Examples/Floor.agda` now also imports `HLevels`, `Structure`, `Data.Bool`, `Data.Sum` and the
  propositional truncation.

From batch 3:

- `Fam` now lives in `Examples/Common/Tree.agda`; its 19 local copies were removed. The affected
  examples (A-6, A-11, S-4, E-2, E-4, E-8, I-3) were re-run once on 2026-10-12 and compile; their
  times are within single-run noise of the recorded figures (largest move `E4Bad`, 7.54 s against
  8.33 s), so the handbook figures were kept. `Examples/Floor.agda` also imports
  `Cubical.Foundations.Univalence` and `Agda.Builtin.List`.
- Comparison by eta. Two terms of a record type with a large normal form that are not syntactically
  equal (an alias and its body, `(fst b , snd b)` and `b`, two spellings of one transport) are
  compared one projection at a time down to every leaf, before the alias is unfolded: about 3.2 s
  above the floor at `Fam (full 18)`, the same 3.5 s and 275 MB in `R2Bad`, `P8Bad`, `P9Bad`,
  `P10Bad` and `P10Alias` (inferred from `P10Alias`, an alias with no transport). The boundary
  check of a path lambda at such a type pays the same walk (`P1Good`, `P3Good`, 0.73 s at depth
  14). A-1, A-2 (the syntactic shortcut applies at the top only), C-4 and the X rules can cite it.
- Implicit inference at a heavy type. `cong`, a dependent `subst`, `subst` with a path lambda,
  `ΣPathP`, `cong₂` and a hypothesis with implicit binders passed as it is all cost seconds at
  `Fam (full 12)` or `(full 14)`; giving the implicits, or eta-expanding the hypothesis (I-5,
  `P11Expanded`), removes the cost. The mechanism was not isolated (eta-expansion of record-typed
  metavariables is a candidate; `I3Ends`, family inferred and endpoints given, still costs 6.97 s,
  so it is not the whole story). M-rules about module arguments with implicit binders can use it.
- Eta-contracted `subst`. `there = subst Fam (full≡full′ size)` at a written function type
  inverts the constructor-headed `Fam` (I-1): 1.33, 4.38, 17.68 s at depths 7, 8, 9; at depth 16
  two modules ran past 180 s at 6.9 GB (not re-run, H-6). The applied form is free (`P5Applied`).
- Records. R-1's cost is the record's positivity check (`Positivity` 1,733 ms of 2,005 ms), as for
  a data type (A-6); `no-eta-equality` does not change it (`R1NoEta`). X-6 can point to `R1NoEta`
  and M-11 to `R1Good` and `R1Param`.
- Hierarchy members. A `with` on a member of a variable set (`Pres y`) did not finish: past 90 s
  at 7.3 GB with the member type in the goal, past 30 s at the goal `Unit` (trials, not re-run).
  Sealing the member type as an opaque name makes it cheap (`P12WithSealed`, 0.60 s). A conversion
  between the member types of two spellings of a three-layer stage costs 13.95 s (`P12Bad`).
- Not reproduced small: P-4, P-6, P-7 (nothing compares the transported value, so no transport is
  computed), P-11 (the factoring alone changes nothing; the cost is the implicit inference).
  Partly: R-3 (time per family yes, memory flat), R-5 (the cost is the evaluator at the built
  clauses, C-15, reached through the fold), P-1 and P-3 (the cost is the inference; the path lambda
  pays the eta walk and is not the cheapest form), P-5 (the cost is the inversion, not the
  transport), P-8, P-9, P-10 (the transport computation cannot be separated from the eta walk; the
  round trip of P-10 costs nothing by itself). No expected failures in Parts 6 and 8.

From batch 4:

- Module applications do not re-check bodies. Four applications of a module whose body held a
  conversion of about 0.6 s added nothing (trial: 0.89 s against 0.92 s without them); M-9's Why
  now says so, and its cost is attributed (inferred) to copied types and application arguments.
  An application at the examples' small types costs about 1.5 ms (`M6Bad` against `M6Once`), and
  `using` on a `where` application saves part of it (`M6Using`). A re-exporting layer costs about
  2 ms per site (`M7Bad`, +19 %).
- Sealed copies across applications (M-10). Two applications of a module with an opaque
  definition at syntactically equal arguments give definitionally equal copies (`M10Same`, free);
  at two spellings `refl` holds after a conversion of the arguments (`M10Spelled`); at two variables
  joined by a path it fails (`M10Bad`). M-10's Why and Limits were refined accordingly.
- Restated heavy types (M-13). Every written `x ≡ y` with `x : Fam (full n)` and
  `y : Fam (full′ n)` re-compares the two spellings, in a telescope or in a signature alike; a frame
  that names the goal once pays it once. A trial whose generic rows each restated the goal cost
  11.77 s against 2.63 s.
- Profiles (M-11, M-12). `M12Bad`'s excess over `M12Good` is per row and per stored type
  (`Typing` 231 ms against 16 ms, `Coverage` 172 ms, `Serialization` 53 ms), not module-header
  time; the M-11 and M-12 Detect lines now use the A-9 terms.
- Termination (W-1, W-2). Agda 2.8.0 accepts an at-pattern alias of `acc` that is passed on
  unchanged (`W1Alias`); it rejects a smaller proof read back through the alias with `access`, and
  reports the alias reconstructed (`access (acc rm) m′ p`). Composite `access` projections are
  rejected (`W2Bad`); the transitive-closure pair of W-2 is accepted at an abstract relation.
- Not reproduced small: M-9 (no heavy content to copy), M-15 (the in-host penalty; A-11's
  finding), M-19 and W-3 (pattern; both forms cost the same). Partly: M-2 (the cost is paid at the
  application, not in the generic body), M-4 (per-call conversions, not a runaway walk), M-5 (the
  concrete-slot normalization, not unification through an alias), M-6 (classes a and b only), M-8
  (points to the A-5 pair), M-11 (points to the A-7 and R-1 pairs). Procedures: M-17 (importer
  counts of the example project), M-18 (the S-8 pair with `--gut same`). Expected failures:
  `M10Bad`, `W1Bad`, `W2Bad`.
- No new `Examples/Common` module was needed; `Examples/Floor.agda` is unchanged. The examples of
  Part 7 import only `Tree` and `Kit`; Part 9 imports `Cubical.Induction.WellFounded` and the
  order on ℕ.

## Design of the shared HIT engine (`Examples/Common/Hierarchy.agda`)

Used by C-2, C-10, C-12, C-14 and C-19 to C-21; designed once for P-12 and any later rule about
presentations, towers, unions or quotients.

- Carrier: the cubical library's cumulative hierarchy `V ℓ-zero` (`𝕍`), a HIT whose constructor
  `sett X ix` is a set given by an index type and a family. Nothing is postulated.
- Presentation: `Pres a = ⟪ a ⟫`, the library's member type. At `sett X ix` it is the set quotient
  `X / Kernel`, where `Kernel x y = ix x ≊ ix y` is bisimilarity, itself a recursion on both sets.
  Every library construction is a `sett`: `⋃ S` has index `Σ[ r ∈ ⟪ S ⟫ ] ⟪ ⟪ S ⟫↪ r ⟫`, the pair
  `⁅ a , b ⁆` has index `Lift Bool`, separation `Σ ⟪ a ⟫ ϕ`, replacement `⟪ a ⟫`. So the member
  type of a constructed set is one quotient per construction layer: the handbook's "presentation".
- Tower: `sucV x = x ∪ ⁅ x ⁆s`, which is `⋃ ⁅ x , ⁅ x ⁆s ⁆`, three constructions per step;
  `iter n f x` (recursive on the count, `f (iter n f x)`); numerals `# n` over `∅`. Two spellings of
  the same tower meet in a conversion at the cost ladder above, even at a variable base.
- Memberships: `_∈_` (definitionally `∥ Σ[ i ∈ X ] ix i ≡ w ∥` at `sett X ix`, the small-index
  form) and `_∈ₛ_` (through the presentation: an element of `⟪ b ⟫` and a bisimilarity proof,
  `∼refl`). Quotient elements are written with `Cubical.HITs.SetQuotients.[_]`.
- Floor: an example that imports it costs about 0.6 s (0.2 s without it); quote times against that.
- P-12 (batch 3) uses it: a conversion between the member types of two spellings of a three-layer
  stage costs 13.95 s; a `with` on a member of a variable set does not finish (see the batch-3
  findings), so any later `with` example on `Pres` must seal the member type.

## Remaining rules

Refs: archive citation lines in the rule (from the count above). Other: further text that names the
source development. Small: whether the cost difference can be reproduced small (yes; pattern = the
example compiles but shows no cost; fail = the bad form is a type error, `-- EXPECT: fail`; proc =
a procedure or measurement rule, demonstrated with the runner or with existing examples, no pair).
Work: S under 30 min, M 30 to 90 min, L over 90 min, including runs and the rule text.

### Part 10. Memory and the GHC runtime

The examples run at the fixed cap `-M8g`, so rules that compare caps (H-3, H-4, H-5) keep their
evidence only. Runtime rules mostly point to the runner, which implements them.

| Rule | Refs | Other | Example idea | Small | Work |
| --- | --- | --- | --- | --- | --- |
| H-1 | 1 | | Runner sets the cap; no pair | proc | S |
| H-2 | 2 | | Runner records `GHCRTS` and `agda_procs` in `results.tsv` (batch 1) | proc | S |
| H-3 | 1 | | Needs RSS near the cap; evidence only | proc | S |
| H-4 | 2 | | Needs several caps; evidence only | proc | S |
| H-5 | 1 | | Needs a larger cap; evidence only | proc | S |
| H-6 | 2 | | Procedure; the R-1 variant was handled this way | proc | S |
| H-7 | 1 | | A-11 engine: frame floor and split | yes | M |
| H-8 | 2 | | One process checking several heavy examples (an `Everything` module) against one each | yes | M |
| H-9 | 2 | | Import ladder of `Floor` variants, RSS per rung | yes | M |
| H-10 | 3 | | Watchdog procedure; no example | proc | S |
| H-11 | 1 | | `A1Bad` (flat RSS, full CPU) against `A6Bad` (RSS grows) | yes | S |
| H-12 | 1 | | Runner classifies exit codes; no pair | proc | S |
| H-13 | 2 | | Procedure; no example | proc | S |
| H-14 | 6 | | Repeat runs of one example; RSS stable to the MB (pilot: identical in two runs) | proc | S |
| H-15 | 1 | | Procedure; no example | proc | S |

### Part 11. Measurement and profiling methodology

Most Q rules are procedures that the runner implements or should implement; their examples are
demonstrations on existing pairs.

| Rule | Refs | Other | Example idea | Small | Work |
| --- | --- | --- | --- | --- | --- |
| Q-1 | 2 | | `--profile definitions` on `A12Bad` | proc | S |
| Q-2 | 1 | | The three profile kinds on `A6Bad` and `A9Bad` | proc | S |
| Q-3 | 3 | | Profile overhead: `A1Bad` with and without `--profile` | proc | S |
| Q-4 | 1 | | `A12Bad` (concentrated) against a new diffuse module | yes | M |
| Q-5 | 2 | | `run.sh --gut NAME` (batch 1); e.g. gut the hot definition of `A12Bad` | proc | M |
| Q-6 | 2 | | `run.sh --gut NAME` on a cure's target before building the cure | proc | S |
| Q-7 | 2 | | Bisection by successive `--gut` runs; a prefix cut is not implemented | proc | M |
| Q-8 | 2 | "chapter" | Runner implements cold timing; no pair | proc | S |
| Q-9 | 1 | | Runner removes the interface; no pair | proc | S |
| Q-10 | 5 | | Runner's floor line; no pair | proc | S |
| Q-11 | 4 | | `run.sh --repeat N` (batch 1) on a pair, with its spreads | proc | M |
| Q-12 | 2 | | First run of a `--repeat` series | proc | S |
| Q-13 | 2 | | Runner waits for a free slot and records `agda_procs`; no pair | proc | S |
| Q-14 | 3 | "worktree" | Same-day control; retired instructions from `/usr/bin/time -l` | proc | S |
| Q-15 | 3 | "catalog" | Import-cone control, `Floor` against a target | proc | S |
| Q-16 | 3 | | Seconds per line of the examples by class | proc | M |
| Q-17 | 3 | | Slice against whole module (S-3 engine) | proc | M |
| Q-18 | 3 | | Lines against seconds on the pairs (e.g. S-11) | proc | S |
| Q-19 | 4 | | A cure that pays at one site and not at another (S-1 against S-16) | yes | S |
| Q-20 | 4 | | Re-measure consumers after an upstream change (S-8 split across modules) | proc | M |
| Q-21 | 1 | | Negative controls: the `EXPECT: fail` examples | proc | S |
| Q-22 | 2 | | Runner uses Agda's own exit code; no pair | proc | S |
| Q-23 | 2 | | `run.sh --gut NAME` on the heavy object of a frame | proc | M |
| Q-24 | 1 | | Timeout invariant across contention; procedure | proc | S |
| Q-25 | 1 | | Bisection of a non-completing run into harness modules | proc | M |
| Q-26 | 2 | | Deliberately wrong cheap value prints the expected type (`EXPECT: fail`) | fail | S |
| Q-27 | 1 | | Procedure | proc | S |
| Q-28 | 1 | | Procedure | proc | S |
| Q-29 | 3 | | Runner's 180 s budget; procedure | proc | S |
| Q-30 | 1 | | Points to `A2Bad` (one flag in a renamed copy's pragma) | yes | S |
| Q-31 | 1 | | Runner's `/usr/bin/time -l`; no pair | proc | S |

### Part 12. Build and tooling

These rules describe the source development's build tooling. Restate them for any Agda project
(`<build dir>`, `<source root>`, "a second checkout" for worktree, "the continuous-integration
check" for CI) and point to the runner where it implements them.

| Rule | Refs | Other | Example idea | Small | Work |
| --- | --- | --- | --- | --- | --- |
| T-1 | 2 | "worktree", `_build` | Runner clones the cubical library copy-on-write | proc | S |
| T-2 | 1 | | Procedure | proc | S |
| T-3 | 2 | "literate" | Procedure | proc | S |
| T-4 | 1 | | Procedure | proc | S |
| T-5 | 2 | "CI" | Procedure | proc | S |
| T-6 | 2 | | Procedure | proc | S |
| T-7 | 3 | | Runner's `timeout`; procedure | proc | S |
| T-8 | 1 | "the archive" | Procedure | proc | S |
| T-9 | 2 | | Project convention: `EXPECT: fail` instead of a non-`.agda` name; record both | proc | S |
| T-10 | 2 | "the archive", "catalog" | Procedure | proc | S |
| T-11 | 1 | | Procedure; the runner's `results.tsv` sits in `_build`, so cited figures are copied into the handbook | proc | S |
| T-12 | 2 | | Project convention (module names, include root) | proc | S |
| T-13 | 1 | | Cost gate over the examples' recorded times (possible runner feature) | proc | M |
| T-14 | 1 | "the archive", "chapter" | Procedure | proc | S |
| T-15 | 1 | | Procedure | proc | S |
| T-16 | 1 | | A reflection macro that generates the A-1 lemma against the hand proof | pattern | L |

### Part 13. Anti-patterns and remedies that did not work

Part intro: "the archive's lost time" to restate. Each X rule points to the bad example of the rule
it cites; no new modules.

| Rule | Refs | Other | Example idea | Small | Work |
| --- | --- | --- | --- | --- | --- |
| X-1 | 2 | | S-1 cure transplanted to the S-16 site | yes | S |
| X-2 | 2 | | `S2Bad` | yes | S |
| X-3 | 1 | | Procedure (H-6) | proc | S |
| X-4 | 1 | | M-7 example | yes | S |
| X-5 | 2 | | Procedure | proc | S |
| X-6 | 2 | | R-1 example with `no-eta-equality` added | yes | M |
| X-7 | 1 | | `A2Bad` | yes | S |
| X-8 | 2 | | C-2 example with half the respelling | yes | S |
| X-9 | 2 | | Procedure | proc | S |
| X-10 | 1 | | Pattern | pattern | M |
| X-11 | 0 | | Done in batch 1 (merge): points to C-7 and I-7 and to `C7Bad` | done | - |
| X-12 | 1 | | Pattern | pattern | S |
| X-13 | 2 | | Procedure | proc | S |
| X-14 | 1 | | The A-9 residue reading, refuted in batch 1 (`A9Occurs`, `A9Apply`) | proc | S |
| X-15 | 1 | | Procedure | proc | S |

### Appendices

- Appendix A (checklist): no citations; add example references only where they help.
- Appendix B (evidence summary): no citations; consider an "Example" column with the pilot ratios.
- Appendix C (contradictions): add the A-9 attribution question and its resolution (batch 1:
  internal phases inside a definition are billed to it); "lesson book" stays as the source
  development's lesson book.

## Rules for which the fixed cap leaves no cost example

H-3, H-4 and H-5 compare heap caps; the examples run at the fixed cap `-M8g`, so these rules keep
their evidence only and say so in their Example field.

## Estimate and next batches

76 rules remain, by the Work column 60 S, 15 M and 1 L: at the pilot's rates (0.3 h, 1 h, 2 h)
about 18 + 15 + 2 = 35 hours of agent time. Batch 4 wrote 38 example modules (including three
expected failures) after trials; its Agda time was about 5 minutes in about 130 runs, with no
capped run. As in batch 3, runs are not the bottleneck; finding a reproducing form is.

Proposed order:

1. **Batch 5 (next): Parts 10 to 13 and the appendices.** Mostly procedures; the runner now
   implements H-2, Q-11, Q-12, Q-13 and the gut tests of Q-5, Q-6 and Q-23, and Q-23 can reuse the
   M-18 gut run of `S8Good`. X-4 points to the M-7 pair, X-6 to `R1NoEta`, X-14 to the A-9 residue
   reading. A-1 or A-2 can take the eta-comparison finding in the same pass, and Appendix C the I-6
   opaque-predicate, the P-1/P-3 path-lambda and the M-10 sealed-copy refinements. When the last
   citation goes, remove the "Sources" sentence about `archive:` citations and this plan.
