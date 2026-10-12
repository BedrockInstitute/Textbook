# Plan: examples for the remaining rules

Working file for the rewrite of [the performance handbook](../cubical-agda-performance.md) around
this example project. Delete it when every rule has been rewritten.

## State

Rewritten with examples: the front matter, Part 0, Part 1 (A-1 to A-12), Part 2 (C-1 to C-30) and
Part 3 (S-1 to S-16), 58 rules; I-7 and X-11 were reduced to pointers (decision 1 below). Every
other rule still cites the unpublished archive (`archive: <path> <entry>`). The count

```sh
grep -cE '\b(L|V|FOL|Base)\.[A-Za-z]|src/|dev/resizing|\b[0-9a-f]{7,40}\b|archive:' \
  dev/cubical-agda-performance.md
```

gives 252 (320 before batch 1), including one descriptive sentence in "Sources" that goes when the
last citation goes. Some citations wrap onto a second line (`agents-2026-09-05/tasks/...` without
`archive:`); remove the whole parenthesis.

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
- For P-12: the natural pair is a `with` (or a statement) over `Pres (sucV (sucV (sucV x)))`
  against the same over a variable stage, or against a sealed `sucV` (S-9). A union of a union of a
  variable, `⋃ (⋃ x)`, gives the nested quotient of C-20 if an extraction example is needed; watch
  the 180 s budget and do not re-run a wall (H-6).

## Remaining rules

Refs: archive citation lines in the rule (from the count above). Other: further text that names the
source development. Small: whether the cost difference can be reproduced small (yes; pattern = the
example compiles but shows no cost; fail = the bad form is a type error, `-- EXPECT: fail`; proc =
a procedure or measurement rule, demonstrated with the runner or with existing examples, no pair).
Work: S under 30 min, M 30 to 90 min, L over 90 min, including runs and the rule text.

### Part 4. Case analysis, `with`, eliminators, helpers and truncation

| Rule | Refs | Other | Example idea | Small | Work |
| --- | --- | --- | --- | --- | --- |
| E-1 | 3 | "chapter" | Eliminator branches inferred against the heavy goal vs named branches with written types | yes | M |
| E-2 | 3 | | `with` over a goal that mentions `Fam (full n)` against a helper taking the decision | yes | M |
| E-3 | 1 | "chapter" | `with` on the S-5 well-founded function's result against the sealed function and an equation | yes | M |
| E-4 | 1 | | `let (a , b) = p` against projections, at a heavy pair type | pattern | S |
| E-5 | 2 | | Pattern clauses on a numeral index whose later argument type computes on it vs `ℕ.elim` | pattern | M |
| E-6 | 1 | "chapter" | Two-indexed clause grid with a heavy codomain against a tag and a cheap view | pattern | M |
| E-7 | 1 | | Two pattern-matching copies compared by `refl` (`EXPECT: fail`) against splitting to constructors | fail | S |
| E-8 | 1 | | `PT.rec` with an inferred payload type against a written one | pattern | S |
| E-9 | 2 | | Double truncation against one level with an untruncated control | pattern | M |
| E-10 | 1 | | Ladder of inductions times truncation eliminations, timed per rung | proc | L |
| E-11 | 1 | | Packed Σ tuple under `PT.rec` binders with a real first factor | pattern | L |
| E-12 | 1 | | `PT.rec` at `∥ Fam (full n) ∥₁` against a sealed antecedent | yes | M |
| E-13 | 1 | | Each consumer eliminating a truncation against one elimination in the supplier | pattern | S |
| E-14 | 2 | | Parts-input against bundled-input signatures with several callers, whole-file times | pattern | M |

### Part 5. Implicit arguments, metavariables and universe levels

| Rule | Refs | Other | Example idea | Small | Work |
| --- | --- | --- | --- | --- | --- |
| I-1 | 2 | | Reuse the A-3 engine with an evaluator head (`⟦ ?φ ⟧ ρ`) | yes | S |
| I-2 | 2 | | Combinator over hProp records with unsolved implicits against one over carrier types | pattern | M |
| I-3 | 1 | | `ΣPathP` without its family arguments at a heavy type against with them | pattern | S |
| I-4 | 4 | | Level-polymorphic module opened unapplied (`EXPECT: fail` on unsolved level metas) against pinned | fail | M |
| I-5 | 1 | | Hypothesis with ignored implicits passed to a module, eta-expanded or not | pattern | S |
| I-6 | 1 | | Auxiliary proof through an opaque predicate with implicits left to inference against spelled | pattern | M |
| I-7 | 0 | | Done in batch 1 (merge): reduced to the meta half, points to C-7; no example of its own | done | - |

### Part 6. Records, data types and Σ

| Rule | Refs | Other | Example idea | Small | Work |
| --- | --- | --- | --- | --- | --- |
| R-1 | 4 | | Record whose field types name `full i` against the same types as telescope hypotheses (pilot finding; choose depths that stay below 180 s) | yes | S |
| R-2 | 1 | | Lemmas at a bundle's projections against at the bundle | pattern | S |
| R-3 | 1 | | Bundles of k fields from two families, peak RSS per family | proc | M |
| R-4 | 3 | "chapter" | Points to the A-6 pair; add a sealed-constructor variant | yes | S |
| R-5 | 2 | | Conjunction folded over a clause list against hand-nested (Formula) | yes | M |

### Part 7. Module structure: parameters, telescopes, applications and files

| Rule | Refs | Other | Example idea | Small | Work |
| --- | --- | --- | --- | --- | --- |
| M-1 | 3 | | Kit proved at abstract carriers and instantiated once against per-site concrete proofs | yes | M |
| M-2 | 2 | | Generic telescope that still names a concrete presentation against a fully abstract source | pattern | M |
| M-3 | 2 | | Proof bodies applying machinery at `full n` against module parameters | yes | M |
| M-4 | 2 | | Walk parameterized by function against by module | pattern | M |
| M-5 | 2 | "src" | Projection defined outside the module binding its parameters | pattern | S |
| M-6 | 4 | | Kit variants: fewer applications, fewer copied definitions, cheaper copied types (extends A-5, A-8) | yes | M |
| M-7 | 3 | | Kit behind a re-exporting module against direct | yes | S |
| M-8 | 3 | | Points to the A-5 pair | yes | S |
| M-9 | 3 | | Special case by instantiating a generic module at a concrete point against applying the theorem | yes | S |
| M-10 | 1 | | Shared form needing a non-definitional conversion against a priced duplicate | pattern | M |
| M-11 | 3 | | Points to the A-7 pair; R-1 caveat | yes | S |
| M-12 | 3 | | Frame with many unused hypotheses against a trimmed one | yes | M |
| M-13 | 3 | "src" | Per-row copies against one generic frame | pattern | M |
| M-14 | 4 | | Unconsumed generality deleted (Kit with 24 against 3 definitions, A-5 engine) | yes | S |
| M-15 | 3 | | Heavy composition in one module against split modules, peak RSS (A-11 engine) | yes | M |
| M-16 | 1 | | One extra module re-pays the import floor (about 0.2 s here) | yes | S |
| M-17 | 2 | "src" in a grep | Procedure; replace `src` by `<source root>` | proc | S |
| M-18 | 2 | | S-8 producer and consumers in separate modules, timed before and after a move | proc | M |
| M-19 | 1 | "LEM" | Decision or excluded middle as a module parameter (S-10 engine), cost about zero | pattern | S |

### Part 8. Cubical specifics: paths, transport, ΣPathP, HITs and quotients

| Rule | Refs | Other | Example idea | Small | Work |
| --- | --- | --- | --- | --- | --- |
| P-1 | 2 | | `cong`/dependent `subst` at `Fam (full n)` against a path lambda and one `subst` | yes | M |
| P-2 | 1 | | Path lambda applying a heavy transparent operator against a sealed one | yes | M |
| P-3 | 1 | | `ΣPathP` or `cong₂ _,_` against `λ i → (p i , q i)` at heavy components | pattern | M |
| P-4 | 2 | | Path between propositions built from concrete data against two directions | pattern | M |
| P-5 | 2 | | `subst Fam` along a path between concrete trees (transport computes componentwise) against the producer's fact | yes | M |
| P-6 | 1 | | Whole statement transported against a projection path | pattern | M |
| P-7 | 1 | | Transport in a family of heavy types against a lower-dimension path | pattern | L |
| P-8 | 1 | | Computed path inside a family against `J` with an abstract endpoint | pattern | M |
| P-9 | 2 | | Transported proof term in a compared statement against a hypothesis variable | yes | M |
| P-10 | 1 | | `subst p` then `subst (sym p)` at `Fam (full n)` against a direct read | yes | S |
| P-11 | 1 | | Injectivity inline on composite truncated witnesses against two small lemmas | pattern | L |
| P-12 | 1 | | `Pres` of `Hierarchy.agda` in a `with` scrutinee and a statement (see the design below) | pattern | M |

### Part 9. Termination and accessibility

| Rule | Refs | Other | Example idea | Small | Work |
| --- | --- | --- | --- | --- | --- |
| W-1 | 1 | | At-pattern alias of `acc` (termination or time) against outer and inner recursions | pattern or fail | M |
| W-2 | 1 | | Multi-step descent on the transitive closure's accessibility | pattern | L |
| W-3 | 1 | "chapter" | Well-order on finite trees by size with nested accessibility, sealed (S-5) | pattern | L |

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

135 rules remain, by the Work column 80 S, 48 M and 7 L: at the pilot's rates (0.3 h, 1 h, 2 h)
about 24 + 48 + 14 = 86 hours of agent time. The Agda runs of batch 1 (62 modules of Part 2, a
`--repeat 2` sweep, and the A-9 profiles) took under half an hour, so runs are not the bottleneck.

Proposed order:

1. **Batch 2: Parts 4 and 5 (E-1 to E-14, I-1 to I-6).** 20 rules, most with small examples on the
   existing engines (E-1, E-2, E-12 on `Fam (full n)`; E-3 on the S-5 engine; I-1 on the A-3
   engine). E-7 is an expected failure. The truncation rules (E-8 to E-13) need a small
   `∥_∥₁`-valued family; add it to `Examples/Common` only if two rules share it.
2. **Batch 3: Parts 6 and 8 (R-1 to R-5, P-1 to P-12).** R-1 has the pilot's example idea; P-12
   uses the HIT engine; P-1 to P-10 need transports at `Fam (full n)`.
3. **Batch 4: Parts 7 and 9 (M-1 to M-19, W-1 to W-3).** Mostly the `Kit` engine; M-11 and M-12
   take the corrected A-9 wording.
4. **Batch 5: Parts 10 to 13 and the appendices.** Mostly procedures; the runner now implements
   H-2, Q-11, Q-12, Q-13 and the gut tests of Q-5, Q-6 and Q-23.
