# Plan: examples for the remaining rules

Working file for the rewrite of [the performance handbook](../cubical-agda-performance.md) around
this example project. Delete it when every rule has been rewritten.

## State

Rewritten with examples: the front matter, Part 0, Part 1 (A-1 to A-12) and Part 3 (S-1 to S-16),
28 rules. Every other rule still cites the unpublished archive (`archive: <path> <entry>`): 319
citation lines, counted with

```sh
grep -cE '\b(L|V|FOL|Base)\.[A-Za-z]|src/|dev/resizing|\b[0-9a-f]{7,40}\b|archive:' \
  dev/cubical-agda-performance.md
```

which gives 320, including one descriptive sentence in "Sources" that goes when the last citation
goes. Some citations wrap onto a second line (`agents-2026-09-05/tasks/...` without `archive:`);
remove the whole parenthesis.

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
   applications). Add a new `Examples/Common` module only when two or more rules need it, and add
   its imports to `Examples/Floor.agda`.

## Findings of the pilot that bear on later rules

- R-1, M-11: a record whose 40 field types named trees of depth up to 40 exhausted the 8 GB heap in
  42 s; the same 40 types as module parameters checked in 1.1 s (2026-10-12). The wall was not
  profiled and not re-run (H-6). It is the R-1 example at a smaller depth.
- A-9 against Q-2: on Agda 2.8.0 a definition's own signature is billed to the definition; a module
  parameter's type is billed to no definition and shows as bare `Typing`. Re-read the rules that
  interpret `Miscellaneous` (Q-2, Q-3, M-11, M-12) against this.
- A-3, I-1: Agda inverts a constructor-headed function at most 49 times and then leaves the
  constraint blocked (`A3Blocked`). It also compares the arguments of a shared head before
  normalizing, so an implicit is cheap when the argument shows the lemma's head.
- A-11, H-7, H-8: at the example's scale the peak of a process is set by its heaviest declaration;
  three heavy declarations raised it 4 %. A memory-accumulation example needs definitions that leave
  live data behind (for instance solved metas or large instantiated types), not conversions.
- A-7: the wide-telescope cost appears as `Coverage`, `Serialization` and `TypeSig`, not
  `DeadCode`, at 80 x 80.
- Holes and postulates are not allowed in examples, so Q-5, Q-6, Q-7 and Q-23 (gut tests, hole
  floors) cannot have a bad/good pair as written. See the runner proposal below.

## Remaining rules

Refs: archive citation lines in the rule (from the count above). Other: further text that names the
source development. Small: whether the cost difference can be reproduced small (yes; pattern = the
example compiles but shows no cost; fail = the bad form is a type error, `-- EXPECT: fail`; proc =
a procedure or measurement rule, demonstrated with the runner or with existing examples, no pair).
Work: S under 30 min, M 30 to 90 min, L over 90 min, including runs and the rule text.

### Part 2. Conversion and normalization

Part intro: "in the archive" to remove.

| Rule | Refs | Other | Example idea | Small | Work |
| --- | --- | --- | --- | --- | --- |
| C-1 | 5 | "chapter" | Consumers that state one object in two spellings against one shared name (`full`/`full′` in different signatures) | yes | S |
| C-2 | 4 | | `P (iter 4 grow t)` against a proof that produces `grow (grow …)`; climb one step per line | yes | M |
| C-3 | 2 | | Formula evaluator at an environment abbreviated by `where` against the literal environment | yes | M |
| C-4 | 2 | | Object reached through a projection of an applied module against the direct application | pattern | M |
| C-5 | 1 | | The same `refl` written inline in a type and a body (A-4 engine) against one named proof | yes | S |
| C-6 | 2 | | Statement written as `Spec` against the evaluator's own unfolding `⟦ φ ⟧ ρ` (Formula) | yes | S |
| C-7 | 3 | | Constructed term ascribed `full′`-spelled type against no ascription | yes | S |
| C-8 | 2 | "CI" | `subst P (p ∙ q)` at a heavy family against two `subst`s | pattern | M |
| C-9 | 3 | | `lemma : (x : Tree) → x ≡ full n → P x` applied to `refl` against a lemma at `full n` | yes | S |
| C-10 | 4 | | Member type of a set quotient or cumulative-hierarchy set at a constructed argument in a statement type | pattern | L |
| C-11 | 1 | | Consumer destructuring an induction-derived witness against taking it as a parameter | pattern | M |
| C-12 | 2 | | Witness stated at `iter n grow` against one-step climbing | yes | M |
| C-13 | 1 | | `Vec`-style index `n + m` against an induction where each step is `suc` | yes | M |
| C-14 | 3 | | Numerals computing into a HIT (cumulative hierarchy) sealed against transparent | pattern | L |
| C-15 | 4 | | Same evaluator reading at a built tree and at a variable tree, concrete and variable carriers | yes | S |
| C-16 | 2 | | A structural renaming lemma over `Form` applied to `conj 14` inside a proof against a module hypothesis | yes | M |
| C-17 | 2 | | Arity-raising transform of a built tree, certified after, against certify-then-place | pattern | L |
| C-18 | 2 | | Concrete heavy value in a `Σ≡Prop` or `funExt` position against a neutral one plus one `subst` | yes | M |
| C-19 | 1 | | Union of comprehensions against one comprehension over a sum index (cumulative hierarchy) | pattern | L |
| C-20 | 2 | | Index extracted from a union's representation against a small-index existential | pattern | L |
| C-21 | 3 | | Separation-style against replacement-style construction (cubical's `SeparationSet`, `ReplacementSet`) | pattern | L |
| C-22 | 3 | | Binder-free coded syntax against a code value in a compared equation | pattern | M |
| C-23 | 1 | "src" | A `Dec` welded into returned data against a direct term | pattern | S |
| C-24 | 3 | | `refl` between two heavy module instantiations against a computation law | yes | M |
| C-25 | 1 | | Eraser recursing on a proof argument; two proofs compared against an irrelevance lemma | pattern | M |
| C-26 | 1 | "chapter" | Library `Fin n → Vec` round trip against a two-clause recursion | yes | M |
| C-27 | 1 | "chapter" | `equivFun e m` in a compared statement against `(emb m , proof m)` | yes | S |
| C-28 | 1 | | 2x2 route x copy experiment on a delivered reading (Formula) | pattern | L |
| C-29 | 1 | | Stage as a slot in an evaluated tree against an ordinary term argument | yes | M |
| C-30 | 2 | | An ill-typed term that Agda normalizes before failing, timed (`EXPECT: fail`) | fail | M |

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
| I-7 | 1 | "the archive" | Annotation in a second spelling against none (shares C-7's example) | yes | S |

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
| P-12 | 1 | | Set-quotient member type in a `with` scrutinee and a statement | pattern | L |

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
| H-2 | 2 | | Runner records `GHCRTS`; consider printing it in `results.tsv` | proc | S |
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
| Q-5 | 2 | | Gut test needs a postulate; see runner proposal | proc | M |
| Q-6 | 2 | | As Q-5 | proc | S |
| Q-7 | 2 | | Bisection by prefix cut in a staged copy (runner proposal) | proc | M |
| Q-8 | 2 | "chapter" | Runner implements cold timing; no pair | proc | S |
| Q-9 | 1 | | Runner removes the interface; no pair | proc | S |
| Q-10 | 5 | | Runner's floor line; no pair | proc | S |
| Q-11 | 4 | | Paired, order-reversed series: needs `--repeat` (runner proposal) | proc | M |
| Q-12 | 2 | | First run of a series (runner proposal) | proc | S |
| Q-13 | 2 | | Runner waits for a free slot; no pair | proc | S |
| Q-14 | 3 | "worktree" | Same-day control; retired instructions from `/usr/bin/time -l` | proc | S |
| Q-15 | 3 | "catalog" | Import-cone control, `Floor` against a target | proc | S |
| Q-16 | 3 | | Seconds per line of the examples by class | proc | M |
| Q-17 | 3 | | Slice against whole module (S-3 engine) | proc | M |
| Q-18 | 3 | | Lines against seconds on the pairs (e.g. S-11) | proc | S |
| Q-19 | 4 | | A cure that pays at one site and not at another (S-1 against S-16) | yes | S |
| Q-20 | 4 | | Re-measure consumers after an upstream change (S-8 split across modules) | proc | M |
| Q-21 | 1 | | Negative controls: the `EXPECT: fail` examples | proc | S |
| Q-22 | 2 | | Runner uses Agda's own exit code; no pair | proc | S |
| Q-23 | 2 | | Frame floor needs a hole; see runner proposal | proc | M |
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
| X-11 | 2 | | C-7 / I-7 example | yes | S |
| X-12 | 1 | | Pattern | pattern | S |
| X-13 | 2 | | Procedure | proc | S |
| X-14 | 1 | | `A9Bad` against the source development's residue reading | proc | S |
| X-15 | 1 | | Procedure | proc | S |

### Appendices

- Appendix A (checklist): no citations; add example references only where they help.
- Appendix B (evidence summary): no citations; consider an "Example" column with the pilot ratios.
- Appendix C (contradictions): add the A-9 attribution question; "lesson book" stays as the source
  development's lesson book.

## Proposals (not applied in the pilot)

- Merge candidates: C-7, I-7 and X-11 state one lesson (do not restate an inferred type in a second
  spelling). Keep C-7 as the rule, reduce I-7 to "write types where Agda would create a meta", and
  let X-11 point to both. A-6 and R-4 are mechanism and remedy and share one example; keep both.
- A-9 may need a split or a correction: "a definition's signature is billed to it" (measured here)
  and "the residue is OccursCheck and TypeSig" (source development) disagree. Re-measure the source
  reading before changing the rule.
- Runner features for the procedural rules: `--repeat N` with order-reversed pairs and a printed
  spread (Q-11, Q-12, H-14); printing `GHCRTS` and the process count into `results.tsv` (H-2, Q-13);
  a staged-copy transform that replaces one named definition's body by a hole and expects exit 42,
  for gut tests and frame floors (Q-5, Q-6, Q-23). The last one needs the owner's decision, because
  the examples exclude holes.
- Rules that cannot have a cost example under the fixed `-M8g` cap (H-3, H-4, H-5) keep evidence
  only; say so in their Example field.

## Estimate

167 rules remain. By the Work column: 90 S (0.3 h), 62 M (1 h), 15 L (2 h), so about
27 + 62 + 30 = 120 hours of agent time, plus about 4 hours of runs. The S-rated procedural rules
(Parts 10 to 13) are mostly text edits and can go in one batch per part; Parts 2, 4, 6 and 8 carry
most of the new examples. Rules rated L that depend on a HIT presentation (C-10, C-14, C-19 to
C-21, P-12) should share one new `Examples/Common` module built on the cubical library's cumulative
hierarchy or set quotients, designed once before those rules.
