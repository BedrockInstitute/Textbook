# Cubical Agda Performance Handbook: Typechecking Time and Memory

This handbook collects measured lessons about typechecking time and memory in Cubical Agda. They
come from a large Cubical Agda development of set theory, of about a hundred modules and up to about
50,000 lines (including retired subtrees), checked with Agda 2.8.0 and the cubical library 0.9 on a
64 GB macOS machine. Most runs used `GHCRTS="-A64m -I0 -M8g"`; later runs used caps of `-M4g` and
`-M2g`. Every rule is stated in general terms, independent of that development's code. Where a
figure was quoted from an earlier project and never re-measured, the rule says so.

The handbook has a companion example project,
[cubical-agda-performance/](cubical-agda-performance/README.md). It depends only on the cubical
library. For each rule that has examples, it holds a bad and a good module: the same task in the
form the rule warns against and in the form it recommends. Its runner checks one module per process
with the heap cap above and reports wall time, peak memory and Agda's own exit code. Where a size
parameter reproduces the cost difference at a small scale, the rule records the measured times, so
that anyone with the same toolchain can re-run them.

The figures show orders of magnitude and are not constants. A cure that was worth 1,000x at one site
was often worth nothing at the next one. The most repeated lesson is this: measure at the site, and
do not transfer a cure by analogy (Q-19). When new measurements confirm, refute or refine a rule,
update its evidence and, where possible, its example.

## Sources

The rules were extracted from the source development's lesson book, design memos, journals and
measurement records, its archived source trees, its batch logs, and the reports and probes of about
1,240 investigation tasks. Duplicate findings were merged, and every distinct finding maps to at
least one rule; nothing was excluded.

A rule rests on two kinds of figures:

- **Example** figures were measured on the example project with its runner, on the machine above,
  on the date given. They can be reproduced.
- **Evidence** figures were measured in the source development. They are stated anonymously, by the
  kind and size of the code involved. The development's records are not published, and its module
  names, paths and revisions are not cited.

## How to read a rule

Each rule has a stable ID and up to seven fields:

- **Rule:** one imperative sentence.
- **Why:** the mechanism inside Agda (measured, or marked as inferred).
- **Detect:** the symptom or profile signature that points to it.
- **Do:** the remedy, with a small snippet where it helps.
- **Limits:** where the rule does not apply, failed, or was refuted.
- **Example:** the bad and good modules in the example project and their measured times, at a
  stated size. Each time is one cold check of the module with its dependencies warm, in one
  process, or the median of such checks where the field says so, and includes about 0.2 to 0.6 s
  of loading the imported interfaces (H-9). "Not reproduced small" means that the example shows the
  pattern but not its cost. A procedure rule's Example field says how the runner implements it or
  demonstrates it on existing examples.
- **Evidence:** representative before and after figures from the source development.

ID prefixes: A (anatomy of cost), C (conversion and normalization), S (sealing), E (elimination,
case analysis, truncation), I (implicits, metas, levels), R (records and data), M (module
structure), P (paths and cubical primitives), W (well-founded recursion and termination), H (heap
and GHC runtime), Q (measurement), T (tooling and build), X (remedies that did not work).

## Vocabulary

- **Transparent:** an ordinary definition that the conversion checker may unfold. **Sealed:** placed
  in an `opaque` block (Agda 2.6.4 and later), so that it unfolds only inside `opaque … unfolding X`
  blocks.
- **Heavy term:** a term whose normal form is large or expensive to reach. Examples: an iterated
  operation on a higher inductive type (HIT), a set built by comprehension over a large index type,
  a value defined by well-founded recursion or least-element search, an evaluator applied to a
  concrete syntax tree, or a proof of membership in such a structure. In the example project, the
  complete binary tree `full n` of depth n is the standard heavy term.
- **Spelling:** one way of writing a term. Two spellings of one object are terms that are
  definitionally equal but not syntactically equal, such as `full n` and `full′ n` in the example
  project. A conversion between two spellings unfolds both.
- **Presentation:** a transparent type former or operation whose normal form is a nested quotient or
  union structure. A typical case is the type of members of a HIT-presented set (`Pres a` below),
  which unfolds to one quotient per construction layer.
- **Tower:** a value built by iterating transparent constructions, for example `suc (suc (suc x))`
  where `suc x = x ∪ {x}` on a HIT of sets.
- **Evaluator:** a transparent recursion over object-language syntax, written `⟦ φ ⟧ ρ` below. A
  **built tree** is a concrete syntax tree assembled from definitions. A **variable tree** is a
  bound variable.
- **Concrete position / variable position:** a closed constructed term, as opposed to a bound
  variable (a module parameter or a Π or λ binder). A variable is stuck, so comparisons involving it
  are syntactic.
- **Birth site:** the definition that first builds a heavy term. A module application that
  instantiates heavy definitions is also a birth site.
- **Read lemma:** a propositional equation or equivalence, proved inside a seal, that exposes what
  consumers need from a sealed definition.
- **Cold:** the module's own interface (`.agdai`) removed and dependencies warm. **Warm:** the
  interface is fresh and Agda only loads it.
- **Wall:** a run that exhausted the GHC heap (exit 251) or ran past its wall-clock cap.
- **Floor:** the cost of the same file with the hard part replaced by a hole, or of an imports-only
  file.
- **Gut test:** replace a definition's body with a hole and re-measure the module (the runner's
  `--gut NAME` does it in a staged copy, so the module keeps `--safe`); outside `--safe`, a
  postulate in a scratch copy does the same.
- **Size parameter:** the definition `size = N` in an example. The runner's `--size M` replaces it
  in a staged copy, so the same example can be timed at several sizes.

---

## Part 0. How to use this handbook: triage order

Work through these steps in order. Most wasted effort in the source development came from curing
the wrong thing.

1. **Is the failure real?** Read Agda's own exit code (Q-22). Exit 251 with `Heap exhausted` is a
   heap wall. Exit 137, 143, or `-9` with no Agda message is a kill from outside (H-12, H-15). Move
   the module's `.agdai` aside and re-run before you believe any wall or price (Q-9). Check for
   unpinned universe levels (I-4). Make sure no other Agda process was running (Q-13).
2. **Did it finish?** A non-completing run has no profile. Set a wall-clock cap (T-7) and bisect
   (Q-7, Q-25). Note whether resident memory climbed or stayed flat: a flat RSS at full CPU is a
   conversion or unification loop, not a memory problem (H-11).
3. **Where does the time go?** Profile per definition (Q-1). Decide whether the module is
   concentrated or diffuse (Q-4). If no definition carries the time, use the internal profile (Q-2).
   It shows positivity (A-6), work that grows with a wide telescope (A-7), interface production and
   deserialization (A-8), and module-header and module-application time (A-9).
4. **Which mechanism?** Classify before curing (Q-5):
   - two spellings of one object meet in a conversion (C-1 to C-5);
   - consumers re-walk a transparent body (S-1, S-6);
   - a body applies imported machinery at concrete data (M-3);
   - a branch type or implicit is left to inference (E-1, I-1);
   - `with` abstracts a heavy goal (E-2);
   - a record field type names a heavy term (R-1);
   - module applications copy heavy telescopes (M-6, M-11);
   - a transport computes on a heavy motive (P-5).
5. **Bound the cure before building it.** Use a gut test (Q-6). Apply ONE change. Measure it against
   a control in the same session (Q-11). Then re-measure every consumer and every downstream figure
   (Q-20).
6. **Recognize a floor.** If no repeat is left, the remaining cost is paid once (S-14). Delete
   content, use a generic frame, or change the mathematics (M-14, M-13). Otherwise accept the price.

For memory problems specifically: heap peaks per process (H-7). File layout can create a wall
(M-15). The whole-tree check accumulates heap (H-8). A larger `-M` rarely rescues a term that really
explodes (H-5).

### Symptom index

| Symptom | Read first |
| --- | --- |
| One small definition carries most of a module | Q-1, C-1, C-2, C-5 |
| An identity or `refl` row takes minutes | C-1, C-2, C-24 |
| Statement about a concrete stage is slow; same at a variable is fast | C-9, C-10, S-1 |
| Cost appears in every consumer of one lemma | S-6, S-8 |
| Seal applied, nothing moved | S-15, Q-5, Q-7 |
| A seal that once paid measures flat after a refactor | S-16, Q-20 |
| `with` or inline branch hangs or exhausts heap | E-1, E-2, E-3, E-4 |
| Truncation eliminator slow | E-8, E-9, E-11 |
| Unsolved metas, or success depends on clause order | I-1, I-2, I-6 |
| Record declaration alone exhausts the heap | R-1 |
| Large `Miscellaneous` share in the profile | A-7, A-9, M-11, M-12 |
| `Positivity` dominates the internal profile | A-6, R-4 |
| `Deserialization` jumped with no size change | A-8 |
| Transport or `cong` at a concrete type hangs | P-1, P-2, P-5, P-6 |
| Heap wall only inside a large file | M-15, H-7 |
| Whole-tree check walls after a small edit | H-8, M-17, T-5 |
| Timing differs between days or sessions | Q-11, Q-13, Q-14 |
| Peak RSS rose or fell with no heavy definition changed | H-14 |
| Warm check is fast, cold check is slow | Q-8, A-10 |
| Deep iterate (`iter n`) costs grow by ~40x per level | C-2, C-12 |

---

## Part 1. How Agda spends time and memory

These entries describe the mechanisms that the later rules work against. Some mechanisms were
measured directly. Others were inferred from measurements and are marked as such. Most examples of
this part use one engine from `Examples/Common/Tree.agda`: a conversion between the two spellings
`full n` and `full′ n` of the complete binary tree visits all 2^n leaves, so each extra level of
depth doubles its time, while the lemma `full≡full′` relates the two spellings at no cost.

### A-1. Conversion unfolds what is transparent and concrete; variables stay stuck

- **Rule:** Assume that every comparison of two types or terms may unfold every transparent
  definition applied to concrete arguments in them.
- **Why:** The conversion checker first tries syntactic equality. When that fails, it reduces both
  sides to weak head normal form and compares further. At a concrete argument the checker can reduce
  a heavy term, so it does. At a variable the term is stuck and the comparison stays syntactic.
  Forming a type or passing a variable of that type is cheap. Checking a concrete term against it is
  what costs.
- **Detect:** The same statement checks in milliseconds at a variable and takes minutes at a
  concrete argument. `Typing.CheckRHS` dominates the internal profile (90.2 % at one site).
- **Do:** Keep heavy terms in variable positions, or seal them (Part 3), or make both sides
  syntactically identical (Part 2).
- **Limits:** Concrete arguments by themselves are cheap. An isolating probe measured a concrete
  reading at 15 ms against 51 s for the same reading through an alias. The cost appears when two
  spellings must be compared. Normalizing a 169,683-node closed term to a natural number took only
  about 0.17 s. Normalizing to a value is cheap. Putting the term in a dependent type that is
  compared is not. The checker also shares work across definitions: a respelling cost 261 ms in an
  isolated probe and 24 ms inside its module.
- **Example:** `Examples/A/A1Bad.agda` proves `full size ≡ full′ size` by `refl`;
  `A1Good.agda` applies `full≡full′`, proved by induction at a variable depth, to `size`. Depth 16:
  0.80 s against 0.23 s; depth 18: 2.50 s against 0.23 s; depth 20: 9.32 s against 0.23 s
  (2026-10-12). The bad time grows by about 4x per two levels; the good time does not move.
- **Evidence:** 4 s at a variable against more than 6 min at a constructed key. 15 ms concrete
  against 51 s through an alias.

### A-2. The syntactic-equality shortcut carries real files

- **Rule:** Rely on syntactic equality to keep conversions cheap, and do not expect the flags
  `--no-syntactic-equality` or `--lossy-unification` to cure conversion cost.
- **Why:** When both sides of a conversion are syntactically equal after at most one unfolding, Agda
  decides them without normalizing. With the shortcut disabled, everything is normalized.
- **Detect:** Not a symptom. This explains why the "one spelling" rules (C-1 to C-5) work.
- **Do:** Test such flags only in the OPTIONS pragma of a renamed copy of the module. On the command
  line, the flag re-elaborates the whole dependency closure. In the module's own pragma it does not,
  because the option is neither infective nor coinfective.
- **Limits:** `--lossy-unification` is sound but incomplete. In the measured case it failed after
  669 s with `n != suc n` in a record built field by field. Any option change invalidates that
  module's interface. The shortcut applies to the two terms as written: two terms of a record type
  that differ syntactically, such as an alias and its body, are compared by eta one projection at a
  time down to every leaf of the type (R-2, P-10), although one unfolding would make them equal.
- **Example:** `Examples/A/A2Bad.agda` and `A2Good.agda` both prove `full size ≡ full size` by
  `refl`; the bad module sets `--no-syntactic-equality` in its own pragma (accepted under `--safe`).
  Depth 18: 2.50 s against 0.23 s (2026-10-12). The two sides are the same term; without the
  shortcut the checker visits every node. The bad module costs what `A1Bad` costs, so the pragma did
  not re-elaborate its dependencies.
- **Evidence:** A 6,718-line module, baseline 140.57 s (spread 1.35 % over 4 runs), was still
  unfinished at 1,840.76 s with the shortcut disabled (more than 13x slower). Disabling the shortcut
  on another file made it 13.1x slower. This refutes the hypothesis (from Agda issue #5801) that
  syntactic equality was going quadratic. On the command line, the flag had reached 77 library
  modules and 6 project modules after 30 minutes.

### A-3. Unification normalizes under non-injective heads and blocks instead of failing

- **Rule:** Treat every implicit argument that must be solved through a defined function, a
  projection, or an evaluator head as a potential normalization of a large term.
- **Why:** A type-level function is not injective. To solve `f ?x = f t` the unifier normalizes `t`
  and tries to invert `f`. When it cannot, it blocks the constraint and keeps normalizing underneath
  it instead of failing fast. Constraint order then decides success.
- **Detect:** Unsolved metas whose fate depends on the order of sibling clauses.
  `UnsolvedConstraints` naming presentation eliminators. A large `OccursCheck` share in the internal
  profile.
- **Do:** See Part 5.
- **Limits:** Implicits solved from a visible equation at variable arguments were harmless. When the
  argument's type shows the lemma's own head, the unifier compares the arguments of that head
  without normalizing, so the implicit is cheap. Passing the index explicitly does not help when the
  argument still has another spelling: the conversion that remains is the same work.
- **Example:** In `Examples/A/A3Bad.agda` the implicit index of `lemma : {t : Tree} → Q (mirror t)
  → R t` is solved from an argument of type `Q (full size)`. The unifier inverts the
  constructor-headed `mirror` against `full size` node by node and normalizes the whole tree. In
  `A3Good.agda` the argument has the type `Q (mirror (mirror (full size)))`, the lemma's own head,
  and the index is passed explicitly. Depth 18: 3.11 s against 0.24 s (2026-10-12). A variant of
  `A3Good` that passes the index explicitly but keeps the argument at `Q (full size)` took 3.07 s.
  `A3Blocked.agda` is an expected failure that shows the blocking: inverting `map suc` against a
  concrete list, Agda 2.8.0 inverts 49 elements and then reports the constraint as unsolved,
  "blocked on" the meta, at sizes 60 and 200 (0.55 s); at size 40 the inversion completes and the
  module checks.
- **Evidence:** 252 s ending in unsolved metas, against a 3.5 s module with explicit indices. 74 min
  against 66-69 s with one formula index made explicit.

### A-4. Types are elaborated wherever they are restated, instantiated or compared

- **Rule:** Count the places where a type is elaborated, not only the places where a proof runs.
- **Why:** A module telescope is prepended to the stored type of every definition in the module.
  Each module application substitutes and re-elaborates telescope types. A record field type is
  elaborated for the record, its constructor, and its projections. Hypothesis types count as much as
  terms.
- **Detect:** Cost in definitions whose bodies are trivial. A file whose bodies are all holes is
  already slow. Three one-line aliases cost 36,647 ms, all of it in elaborating their stated types.
- **Do:** Keep heavy terms out of types (C-10), seal conclusion types (S-4), bundle telescopes
  (M-11), keep heavy terms out of record fields (R-1).
- **Limits:** A type elaborated once at a module parameter is then an atom. That is why telescope
  hypotheses are often cheaper than record fields.
- **Example:** In `Examples/A/A4Bad.agda` three one-line definitions each restate a type whose
  elaboration checks `refl` against `full size ≡ full′ size`; their bodies are `tt`. In
  `A4Good.agda` the type is named once and the definitions mention the name. Depth 18: 7.20 s
  against 2.63 s (2026-10-12): three elaborations against one.
- **Evidence:** Widening one module hypothesis from one to four exposed layers of an iterated
  operation took a file from 44.2 s to 90.1 s. A file with all bodies holed took 118.64 s, against
  1,350.11 s complete.

### A-5. A module application copies its target, and the copy is paid at use

- **Rule:** Price a module application by the definitions it copies and the types of those copies,
  at the place where they are elaborated.
- **Why:** `module E = M args` creates one new definition per definition of `M`, at substituted
  types (Agda issue #1646, still open). Module-level applications are elaborated lazily, when used.
  Applications inside proof bodies (`let` or `where`) are elaborated eagerly. Most of the
  per-application work is billed outside `Typing`.
- **Detect:** `Miscellaneous` or `DeadCode` and `Serialization` grow with the number of
  applications. Memory grows with no new term.
- **Do:** See M-6 to M-10.
- **Limits:** The eager/lazy split is inferred from Agda's semantics; the observations are measured.
  The cost per application depends entirely on what the instantiated types normalize to.
- **Example:** In `Examples/A/A5Bad.agda` 48 definitions each apply the 24-definition module `Kit`
  (`Examples/Common/Kit.agda`) in their own `where` block and use one of its lemmas. In
  `A5Good.agda` they use the qualified projection `Kit.d₃ p q`, which copies nothing. 0.34 s against
  0.27 s, interface 123 KB against 59 KB (2026-10-12). At these small types an application costs
  about 1.4 ms; the large per-application costs in the evidence came from heavy concrete carriers
  and are not reproduced small.
- **Evidence:** An unused module-level application cost 0.089 s (noise, no profile rows). A
  let-bound application inside a proof body cost 1.016 s. 136 applications of a 24-parameter,
  24-definition module cost 2,151 ms (about 16 ms each): DeadCode +986 ms, Serialization +785 ms,
  InterfaceInstantiateFull +166 ms, Typing only +152 ms. One application at a concrete HIT carrier
  took 26.9 min, against 1.77 s for the same 336-line module at an abstract carrier.

### A-6. The positivity checker normalizes constructor argument types

- **Rule:** Expect a data declaration to pay for normalizing every type that its constructors
  mention.
- **Why:** Positivity checking fully normalizes constructor argument types, including module
  parameters' presentations when the declaration sits inside a parameterized module.
- **Detect:** Every definition is cheap in `--profile=definitions`, but the module is slow.
  `--profile=internal` shows `Positivity`.
- **Do:** Declare the type at top level over an abstract type parameter (R-4).
- **Limits:** Invisible to the per-definition profile.
- **Example:** In `Examples/A/A6Bad.agda` a constructor takes an argument of type `Fam (full size)`,
  where `Fam` computes a product with one factor per leaf. `A6Good.agda` declares the data type over
  a type parameter and applies it to `Fam (full size)` outside. Depth 18: 2.10 s and 658 MB against
  0.32 s and 189 MB (2026-10-12). In the bad module `--profile=internal` bills 1,734 ms to
  `Positivity`, and `--profile=definitions` bills all of its time to no definition.
- **Evidence:** 345.5 s in the positivity checker for one declaration; 1.4 s for the whole module
  after moving it (about 250x).

### A-7. Dead-code analysis walks stored types once per definition

- **Rule:** Expect `DeadCode` cost to grow with telescope size times the number of definitions in a
  parameterized module.
- **Why:** `DeadCode.DeadCodeReachable` walks the stored type of every definition, and each stored
  type carries the module telescope. It is not an import tax: importing a 6,554-line module cost
  about 1.0 s of deserialization and no DeadCode. Other per-definition phases (coverage checking,
  serialization, signature elaboration) also see the whole telescope.
- **Detect:** Small modules with 36 to 62 telescope hypotheses spend more time in `DeadCode` than in
  `Typing`. Most of their time is billed to no definition.
- **Do:** Bundle the hypotheses into one record parameter (M-11).
- **Limits:** Where `DeadCode` is a small share (4.4 % of one module) the lever is capped. Bundling
  is safe only when every field type is cheap (R-1): a variant of the example whose 40 field types
  named trees of depth up to 40 exhausted the 8 GB heap in 42 s as a record, while the same types as
  telescope hypotheses checked in 1.1 s (2026-10-12; not kept as an example, H-6).
- **Example:** `Examples/A/A7Bad.agda` has 80 hypotheses in a module telescope and 80 definitions;
  `A7Good.agda` bundles the same hypotheses into one record parameter. 1.56 s and 653 MB against
  0.62 s and 266 MB (2026-10-12). In this example the excess appears in the `Coverage` (479 ms),
  `Serialization` (323 ms against 100 ms) and `Typing.TypeSig` (152 ms against 18 ms) rows of
  `--profile=internal`; `DeadCode` stays below the profile's threshold, so the dead-code share of
  the evidence is not reproduced small.
- **Evidence:** A 36-hypothesis telescope: DeadCode 2,822 ms against all of Typing at 1,091 ms.
  `DeadCode` was 39.7 % (24.5 of 61.6 s) in three small modules, against 4.4 % in a large sibling.

### A-8. Interface production and deserialization are real phases with their own triggers

- **Rule:** Treat interface production as a fixed cost, and read the `Deserialization` row when
  imports get slower.
- **Why:** About 22 % of a heavy module's time was interface production (`InterfaceInstantiateFull`
  11.6 s, `Serialization` 10.4 s, `DeadCode` 5.3 s of 122.5 s). Interfaces were about 830 bytes per
  source line. Deserialization of imported definitions is lazy: signatures that force imported
  bodies bill their reading to `Deserialization` during typechecking (inferred). So deserialization
  time follows structure, not bytes.
- **Detect:** `Deserialization` grows several-fold while the interface closure barely grows. A warm
  check (interface up to date) reads only the baseline.
- **Do:** Bisect the change's structure to find the trigger. Agda offers no per-import
  deserialization account (`--profile=serialize` reports only the module's own serialization).
- **Limits:** In the measured case the cost followed the presence of one extra conjunct in about 46
  telescope types. Its content and transparency did not matter: emptying it cost 47 ms in the wrong
  direction, and sealing it saved 83 ms. The proposed cure (move the fact into one supplier) was
  never built. The figure later fell to about 1.1 s after an unrelated upstream change, so
  re-measure before funding a fix.
- **Example:** `Examples/A/A8Bad.agda` makes 48 module-level applications of `Kit`, which copy their
  definitions into its interface; `A8Good.agda` makes the same 48 uses through qualified
  projections. 0.41 s against 0.29 s, interface 249 KB against 59 KB, and a `Serialization` row of
  44 ms in the bad module only (2026-10-12). The deserialization trigger of the evidence is not
  reproduced small.
- **Evidence:** `Deserialization` 1,156-1,689 ms to 9,664-9,911 ms (7.8x to 8.1x) while the
  transitive interface closure grew 0.85 %. Reverting the change gave 1,131 ms. Reverting the
  component recovered 96 %.

### A-9. Time billed to no definition is module headers, whole-module passes, interfaces and imports

- **Rule:** Read the unattributed share of a definitions profile as the work done outside every
  definition (module telescopes and module-application arguments, the positivity and termination
  passes, interface production, import loading), not as noise, and not as the signatures or metas of
  the definitions.
- **Why:** In Agda 2.8.0 the profile kinds are exclusive: `--profile=internal` takes precedence, and
  under `--profile=definitions` only the per-definition accounts are active (Agda's
  `isDefAccount`). Each definition's check is billed to its name. That includes its own type
  signature, its clauses, its coverage check and every metavariable solved while it is checked,
  occurs checks included (within 0.25 percentage points in three paired runs of the source
  development, and within a few milliseconds in the example). Everything else falls into
  `Miscellaneous`, the empty account, which is undocumented: the types of module parameters (bare
  `Typing`), the arguments of module applications with the metas they solve (`Typing.OccursCheck`
  among them), `Positivity`, `Termination`, `Serialization`, `InterfaceInstantiateFull`, `DeadCode`
  and `Deserialization`.
- **Detect:** `Miscellaneous` at 49 % to 61 % of a definitions profile.
- **Do:** Profile the same module once with `--profile=internal` and match the phases: bare `Typing`
  points to module telescopes or applications, `Positivity` to data declarations (A-6), and the
  interface rows to large stored terms (A-8). Write branch types so fewer metas are created
  (suggested, not measured).
- **Limits:** A large `OccursCheck` row in the internal profile does not show that the occurs checks
  were unattributed: inside a definition they are billed to it. The source development once split a
  17.8 s residue into `OccursCheck` and `TypeSig` by matching the totals of the two profile kinds;
  the example contradicts that reading for signatures and for occurs checks inside definitions, so
  only occurs checks in module headers, module applications or postponed constraints can have been
  in that residue. A definition that stores a large solved term also pays interface phases for it,
  and those are unattributed. Earlier reports blamed module telescopes and applications for the
  residue; module applications put only 152 ms into `Typing` at one measured site.
- **Example:** Four modules at depth 18 (16 for the last two), 2026-10-12:
  - `Examples/A/A9Bad.agda` puts the conversion of A-4 in the type of a module parameter: 2.73 s,
    all of it `Miscellaneous` under `--profile=definitions` and bare `Typing` (2,407 ms) under
    `--profile=internal`.
  - `A9Good.agda` puts it in a definition's own signature: 2.71 s, 2,447 ms billed to the definition
    `inSignature`, and `Typing.TypeSig` 2,444 ms.
  - `A9Occurs.agda` solves a metavariable in a definition's body with `carry (full size) u`, where
    `u` is out of the metavariable's scope; the occurs check normalizes the tree to remove `u`.
    1.88 s and 641 MB: `Typing.OccursCheck` 249 ms, billed to the definition `solved` (467 ms,
    which is its `Typing` 379 ms plus `Coverage` 89 ms). The other 1,341 ms are unattributed:
    `Serialization` 693 ms, `InterfaceInstantiateFull` 178 ms, `DeadCode` 125 ms and `Positivity`
    102 ms for the stored solution, plus loading.
  - `A9Apply.agda` solves the same metavariable in the argument of a module application: 0.62 s,
    `Typing.OccursCheck` 257 ms, all of it `Miscellaneous`.
- **Evidence:** A residue of 17.8 s (spread 2.5 %) whose total matched OccursCheck 11.75 s (66 %),
  TypeSig 5.14 s (29 %) and bare Typing 1.2 s of the internal profile. In another module
  OccursCheck was 11.9 s, repeatable within 1.48 %.

### A-10. Interfaces are validated by content; loading is a floor

- **Rule:** Know what makes Agda re-check a module and what a warm run actually measures.
- **Why:** Agda 2.8.0 skips an up-to-date module (judged by content digest) and only loads its
  interface. Any byte change, including prose in a literate file, invalidates the module and its
  whole reverse-import closure. `touch` does not. Any option change invalidates the module's
  interface. A copied interface with a newer modification time is still validated against the
  current source and rejected if stale. Interfaces live under `_build/<version>/agda/<path>` below
  the project root, not next to the source.
- **Detect:** No `Checking <Module>` line in the output. A run that returns in seconds for a module
  known to take minutes.
- **Do:** To force a re-check, delete the module's own `.agdai` (Q-8).
- **Limits:** You cannot fake a warm pre-edit state by swapping an old interface in. Loading warm
  interfaces costs one step for the large closure, then stays flat.
- **Example:** No separate pair; the runner demonstrates the mechanism on `Examples/A/A1Bad.agda`.
  Cold: 2.50 s. With `run.sh --warm`: 0.22 s and no `Checking` line. After `touch` on the source,
  `--warm` still takes 0.22 s, because the content is unchanged. A `--size` run changes one digit,
  and the next run re-checks the module (2026-10-12).
- **Evidence:** A swapped interface was rejected and the module re-elaborated for 200 s. Loading a
  warm import closure: first module 399 MB / 1.57 s, the second (which opens the big closure) 636 MB
  / 2.98 s, the next nine flat within 3 MB (2.65-3.01 s). An import-only file costs 0.48 to 3.08 s
  depending on imports.

### A-11. Memory is a per-process high-water mark

- **Rule:** Assume that a process never gives back memory between top-level definitions or between
  modules it checks in one run.
- **Why:** Under `-I0` the runtime does not return memory between terms, and the live set grows
  across the definitions of one module and across the modules of one invocation (inferred from
  measurements, not from GHC's source).
- **Detect:** A file whose holed frame already uses 60 % to 75 % of the cap walls as soon as one
  heavy piece is added, whatever the split into definitions. A term that is cheap in a light file is
  expensive in a heavy one.
- **Do:** Split heavy content into separate modules or processes (M-15, H-7).
- **Limits:** Splitting cannot help when one term alone walls, or when the pieces' live data must
  coexist (a composition). How much the live set grows depends on what the earlier definitions
  leave behind: in the example it grew little.
- **Example:** `Examples/A/A11Bad.agda` holds three declarations whose positivity checks each
  normalize a type with 2^18 factors; `A11Good.agda` holds one of them. 5.88 s and 682 MB against
  2.09 s and 658 MB (2026-10-12). The peak of the process is set by its heaviest declaration, and
  any lighter definition checked in the same process reports that peak. Across the three heavy
  declarations the peak grew only 4 %, so the seven-fold growth of the evidence is not reproduced
  small.
- **Evidence:** A certification term cost 98.6 MB in a light file and 701.7 MB in a file that
  already held its obligation (7.1x). Three splits inside one file peaked at 2.68, 2.62 and 2.62 GB.

### A-12. Costs concentrate in a few definitions and follow the form, not the mathematics

- **Rule:** Expect most of a slow module's time to sit in one or a few definitions, and expect the
  cause to be the shape of the code.
- **Why:** The expensive events (a spelling mismatch, a heavy term in conversion position, an
  inferred branch type, a `with` over a heavy goal) are local. "The price is in the FORM, not the
  mathematics."
- **Detect:** One two-line definition carried 99.2 % of an 833-line module.
- **Do:** Profile before reading code (Q-1).
- **Limits:** Some modules are diffuse: the largest definition was 2.6 % and the top ten 12 %. Then
  there is no single lever (Q-4).
- **Example:** `Examples/A/A12Bad.agda` has forty one-line `refl` rows and one two-line definition,
  `hot`, that compares the two spellings at depth 18; `A12Good.agda` writes `hot` in the form of
  `A1Good`. 2.57 s against 0.27 s (2026-10-12). `--profile=definitions` bills 2,295 of 2,511 ms
  (91 %) of the bad module to `hot`.
- **Evidence:** 475,710 of 479,311 ms in one two-line definition. The three worst modules carried
  79 % of a development's main line while the median module cost 0.012 s per obligation. A
  predecessor project's history recorded a dozen walls cured during construction (more than 10 min
  to 0.3 s; 2,237 s to 1.5 s; 693 s and 13 GB to 2 s; past 30 GB to 7 s).

---

## Part 2. Conversion and normalization

The largest single costs in the source development were conversions between two spellings of one
object, and conversions that reached heavy terms at concrete positions. The rules in this part keep
conversions syntactic. Their examples use three engines: the two tree spellings of
`Examples/Common/Tree.agda`, the evaluator and built formula of `Examples/Common/Formula.agda`, and
the HIT-presented sets of `Examples/Common/Hierarchy.agda`. The last one is the cubical library's
cumulative hierarchy, whose member type `Pres a` unfolds into one set quotient per construction
layer; with it, a conversion between two spellings of a three-layer tower already costs seconds. The
examples that import it have a floor of about 0.6 s instead of 0.2 s. The times of this part are
medians of two order-reversed runs (`run.sh --repeat 2 C`), with spreads of at most 6.7 %.

### C-1. Use one spelling for each object in every compared position

- **Rule:** Write each level, index, stage, set, environment or formula with the same syntax
  everywhere it is compared, and never let two definitionally equal spellings meet in a conversion.
- **Why:** When the two sides are not syntactically equal, the conversion checker unfolds both.
  Through a heavy constructor that is very expensive, and there is no shared subterm to
  short-circuit on (A-2). Spellings that differ include: an iterator against the explicit chain
  (C-2); a named definition against its inlined body; two identical definitions in two modules; a
  qualified name from an applied module against the raw body; `step (suc k) a` against `step k (suc
  a)`; a local abbreviation against the literal term; a bounded variant of a formula against the
  delivered one; a constant written as a numeral in one helper family and as a slot elsewhere.
- **Detect:** A trivial-looking definition (even an identity `p = p`) takes minutes while neighbours
  that build the same object cost milliseconds. Lemma endpoints cost 15 to 30 s each although the
  proofs are short. A formula-level identity is free but the same identity under an evaluator costs
  seconds.
- **Do:** Pick one vocabulary and carry it through every type. Give each shared object ONE name,
  hoist it into one module that every consumer imports, and use that name in every type. Re-ascribe
  at the source rather than converting at the use. Prove any spelling identity once, at the syntax
  level, where it is free by `refl` or `cong`.

  ```agda
  -- slow: the evaluator must decide that two spellings agree
  lemma : ⟦ bounded φ ⟧ ρ → ⟦ φ ⟧ ρ
  -- fast: carry the bound as a separate hypothesis, keep one spelling
  lemma : Bound φ → ⟦ φ ⟧ ρ → ⟦ φ ⟧ ρ
  ```
- **Limits:** It fires only when the conversion unfolds through heavy structure. Two spellings of a
  cheap numeral that stays atomic cost nothing. A probe that measures a respelling in isolation can
  overstate the in-file cost by 10x (261 ms isolated against 24 ms in the file). The reverse
  direction of a respelled lemma often stays flat (residual content). Spelling a big evaluator
  output as its definitionally equal truncated Σ in a type regressed (profile 56,117 to 57,631 ms;
  one definition 353 to 946 ms) while helping a small one. A census by one token misses sites: sweep
  by class (Q-28). One spelling removes only the cost of comparing two spellings. When a statement
  evaluates a transparent built formula under an evaluator by itself, the cost stays until the
  formula is sealed (C-15, S-3); a seal that paid only for the mismatch then stops paying (S-16).
- **Example:** In `Examples/C/C1Bad.agda` a lemma takes `⟦ bounded (conj size) ⟧ ρ`, where
  `bounded` is a syntactic copy of the formula, and returns `⟦ conj size ⟧ ρ` by the identity. In
  `C1Good.agda` the identity `bounded φ ≡ φ` is proved once at a variable formula and the lemma
  transports along it. Depth 17: 2.99 s against 0.24 s (2026-10-12).
- **Evidence:** Identical theorem 29,415 ms against 59 ms (499x), reproduced 72.21 s against 1.57 s;
  a block's rate 0.436 against 0.0079 s/line (55x). `refl : step 4 a ≡ step 3 (suc a)` alone took
  417.18 s and walled at 8 GB in a larger file. One name throughout 11.76 s against more than 5 min
  with the body inline in one place. A qualified name from an applied module against its body hung
  for 1,800 s (four timeouts) against a 1.45 s control. A spelling with projections out of an
  instantiated module took more than 443.62 s against 8.56 s for the module's own name. Two readings
  took 98 s of a 130 s module; with one spelling the module took under 2 s. One-spelling hot row 883
  to 87 ms. A comparison of a generic instantiation's copy with the delivered copy by `refl` walled
  at 134 s. Replacing 56 per-module applications of one satisfaction relation by a single shared
  spelling gave a diffuse whole-tree gain of 2.6 % to 5.1 % (M-6), while the five hottest rows, each
  evaluating built formulas inside one statement, moved by under 2 % (5,014 to 4,926 ms; 5,028 to
  4,981 ms; 4,772 to 4,786 ms; 2,078 to 2,068 ms; 2,024 to 2,006 ms).

### C-2. Never compare an explicit successor chain against a numeral iterate

- **Rule:** Do not state an index as `iter n suc x` when the proof produces `suc (suc … x)`, or the
  reverse; respell the statement, not the proof.
- **Why:** One delta step unfolds `iter 4 suc x` to `suc (iter 3 suc x)`. The heads then agree and
  the arguments are compared again, one level down each time. Each level rebuilds the deep
  presentation on both sides (inferred). The cost multiplies by about 40 to 45 per level.
- **Detect:** One tiny definition (a membership at a deep level) carries almost all of a module.
  `--profile=definitions` names it. The wrapper type around the membership is irrelevant.
- **Do:** Write the index in the form the proof produces, or climb one successor per step so every
  conversion has the shape `suc (iter (n-1) x)` against `iter n x`, which is free.

  ```agda
  -- slow: type and proof name the same index two ways
  lemma : P (iter 4 suc d)       -- the proof term produces suc (suc (suc (suc d)))
  -- fast: state it in the produced spelling
  lemma : P (suc (suc (suc (suc d))))
  -- or climb by a step hypothesis, one application per level
  step : (d : S) → d ∈ λ → suc d ∈ λ
  ```
- **Limits:** Depth with ONE spelling is free (11 ms at depth 4 in the same module); the earlier law
  that depth alone is super-linear was corrected. The cost is depth-gated: below about depth 3 the
  mismatch is free, so profile first instead of hunting the pattern. A half respelling moves the
  mismatch one level deeper (depth 2 becomes depth 3, 42x worse) or to a neighbour (237 ms became
  242 ms at the parent). A seal on the level made no difference (419,218 against 418,031 ms).
  Abstracting the stage function as a module parameter gave no protection (within 3 % to 4 % at
  depths 3 and 4). A "shallow index" restatement left at the deep index still cost 454,449 ms. A
  second iterator channel (a library numeral) followed the same ladder two rungs lower. Census by
  grep can flag a file, not a line. In one module a shape costing 261 ms in isolation was not
  charged at all (unresolved).
- **Example:** In `Examples/C/C2Bad.agda` the statement is `P (iter 3 sucV x)` at a variable `x`
  of the HIT-presented sets, and the proof climbs with `step` at the explicit chain, so it produces
  `P (sucV (sucV (sucV x)))`. In `C2Good.agda` the same statement climbs with `step` at
  `iter 2 sucV x`, `iter 1 sucV x` and `iter 0 sucV x`. Depth 3: 9.67 s against 0.60 s
  (2026-10-12). `C2Shallow.agda`, the bad form at depth 2, takes 0.81 s, and the same bad form at
  depth 4 ran past a 120 s cap. Above the floor of about 0.6 s this is the ladder of the evidence:
  about 40x from depth 2 to depth 3, and more than 12x from depth 3 to depth 4. `C2Half.agda`, the
  bad form with only its innermost step respelled, costs what the bad form costs: 9.48 s against
  9.50 s (medians of two runs, 2026-10-12; X-8).
- **Evidence:** Ladder: depth 2 219 ms, depth 3 9,214-9,286 ms, depth 4 402,034-419,218 ms; library
  numeral channel 249 ms at depth 3, 10,903 ms at depth 4. An identity bridge `p = p` between the
  two spellings cost 438,043 ms. The module went from 495.23 s (3 runs, spread 0.38 %) to 6.65 s (6
  runs), -98.66 %, with five lines inserted and three deleted; the term vanished from profiles.
  Another module 480.25 s to 4.10 s (-99.15 %) for three changed lines. The only importer went from
  about 496 s to 8.02 s.

### C-3. Spell environments out at every use; pass them as pieces

- **Rule:** Do not introduce a private abbreviation (`where`, `let`, or a closed-term alias) for an
  environment or carrier that also appears expanded, and pass an environment to helpers as its
  pieces.
- **Why:** A named abbreviation is an alias that must be unfolded at each comparison with the
  expanded form. Deciding `⟦ alias ⟧ ≟ ⟦ expansion ⟧` normalizes the evaluator on both sides.
- **Detect:** Time concentrated where a hypothesis writes a value out while the goal refers to it
  through an alias.
- **Do:** Write the environment literally at each use. Helpers take the environment's pieces as
  arguments and rebuild the concrete environment inside, so lookups reduce.
- **Limits:** The opposite failure exists: a fully opaque environment parameter makes `lookup (shift
  t) env` stuck and the slot machinery untypeable. At fixed concrete arities spelling out cost about
  60 lines in a 1,347-line module. In the first diagnosis the cost was blamed on concrete arguments;
  an isolating probe (15 ms concrete against 51 s through the alias) corrected it.
- **Example:** In `Examples/C/C3Bad.agda` the environment `λ _ → A` has a private alias `ρ`, and
  two readings convert between `⟦ conj size ⟧ ρ` and `⟦ conj size ⟧ (λ _ → A)`. In `C3Good.agda`
  the environment is written out in both places. Depth 17: 5.37 s against 0.23 s (2026-10-12): two
  normalizations of the tree against none.
- **Evidence:** 207 s with the abbreviation against 2.84 s spelled out (73x). 15 s per conversion
  through an abbreviated environment. One lemma did not finish in 400 s with a `where`-abbreviated
  environment; spelled out, the whole file took 20 s. A second name for the same value cost 2.3 s
  per conversion.

### C-4. Bridge two spellings across at most one unfolding with syntactically identical arguments

- **Rule:** When two spellings of a constructed object must be related, make the bridge need exactly
  one unfolding after which the arguments are syntactically equal; otherwise write the obligation in
  the spelling the construction's own definition produces.
- **Why:** The checker unfolds a definition once and then forces its arguments equal. More than one
  unfolding, or non-identical arguments after one, does not finish.
- **Detect:** Two files differing in one line (a module projection against a direct application of
  the same function) differ by two orders of magnitude. Runs are killed at 100 % CPU with RSS far
  below the cap.
- **Do:** Write `G = fst (graph Q a bnd)` (the direct application) rather than `G = M.Carve.G a oa`
  (a projection through an applied module), or give the object one name in one module (C-1). When
  pure chains are needed, write every level as a chain over the same base variable with no
  definition nested under the successor, so the two sides become identical after one top-level
  unfold.
- **Limits:** "Give the construction one name" did not carry across files when an extra unfolding
  was needed. The cross-file pair could not later be found in the tree by one survey; a second site
  reproduced the effect independently. Long runs here are CPU-bound, not memory walls: check RSS.
- **Example:** In `Examples/C/C4Bad.agda` a bridge relates `P (full (suc size))` to
  `P (node (full′ size) (full′ size))`: one unfolding of `full` makes the heads agree, but the
  arguments are still two spellings. In `C4Good.agda` the obligation is
  `P (node (full size) (full size))`, which is what the definition produces. Depth 17: 2.60 s
  against 0.24 s (2026-10-12). The module-projection form of the evidence is not reproduced small.
- **Evidence:** Module projection killed at 155.02 s against 1.74 s; a second site 1.85 s against
  killed at 301 s; with arguments taken from the module itself still unfinished at 337.30 s. None of
  seven kills was a heap wall. Pure chains over one base: 48,210 ms to 192 ms (three runs 191-192
  ms) for 4 added lines.

### C-5. Name a proof argument once and pass the name in both the type and the body

- **Rule:** Never write the same proof (for example `refl`) inline in both a declaration's type and
  its body; name it and use the name in both places.
- **Why:** Each inline occurrence is elaborated separately, and the two elaborations need not be the
  same term. Deciding `f x refl₁ ≡ f x refl₂` then unfolds the transparent recursion `f` over the
  whole built tree. With one named proof both sides are syntactically identical. One named side is
  not enough.
- **Detect:** A one-line certificate application costs minutes.
- **Do:**

  ```agda
  -- slow: two inline elaborations of the same proof
  t : P (f x refl)
  t = g x refl
  -- fast: one named proof, used in both places
  p : count φ ≡ 0
  p = refl
  t : P (f x p)
  t = g x p
  ```
  A linter can flag an inline `refl` argument whose position in the type is spelled differently.
- **Limits:** Measured at one site. Generality to every transparent recursion with a proof argument
  was not tested. See C-25 for the case where the recursion itself consumes the proof.
- **Example:** In `Examples/C/C5Bad.agda` the proof `refl : count (full size) ≡ 0` is written
  inline in the type and in the body of `t₀`; in `C5Good.agda` it is named `p` once. Depth 17:
  1.06 s against 0.46 s (2026-10-12). Above the floor the inline form pays several times what the
  named proof pays (each elaboration of `refl` evaluates `count` over the tree), but the two inline
  elaborations come out equal here, so the 681x comparison of the evidence is not reproduced small.
- **Evidence:** Inline in both 150,133 ms; named in the type but `refl` in the body 151,402 ms;
  named everywhere 220 ms (213/224/224): 681x. Whole file 154.92 s against 2.20 s. The full matrix
  was interrupted at about 520-570 s and became 811 ms. The 150 s had been recorded as an intrinsic
  cost and made a route look infeasible.

### C-6. State facts in the shape the definition already produces

- **Rule:** Write each statement in exactly the form its proof, the construction's definition, or
  the evaluator's unfolding delivers, so that no conversion is needed.
- **Why:** A property written out by hand must be converted into the library's own predicate at a
  computed argument, and that unfolds the definition below it. A statement whose type is restated at
  top level and filled by the same statement forces a conversion.
- **Detect:** One line costs seconds (16 s; 39 s per restated lemma) with a trivial proof.
- **Do:**
  - Use the family's own predicate verbatim (`IsLeastName = IsLeast family`) instead of an
    equivalent pair written out.
  - State properties of a computed least element through the exported predicate at an exported
    family.
  - Write characterizations in the shape the evaluator reduces to, so the correctness lemma is
    `refl` or one line. Define recursive values by the condition that their identity later reads
    back.
  - Use definitional eta for Σ projections (`fst (a , b) = a`) so relabelling costs nothing.
  - Prove readings inside the module telescope that holds the seal, where the same statement is
    free.
- **Limits:** This is the static form of C-1. C-7 is the dual: do not add a hand-written type where
  none is needed.
- **Example:** In `Examples/C/C6Bad.agda` the value `all (conj size)`, which the evaluator delivers
  at `⟦ conj size ⟧ ρ`, is stated as `Spec size ρ`; in `C6Good.agda` it is stated as
  `⟦ conj size ⟧ ρ`. Depth 17: 2.44 s against 0.23 s (2026-10-12).
- **Evidence:** 16 s against about nothing; 39 s against nothing; comparing names at a computed name
  16-17 s at two sites.

### C-7. Do not ascribe a hand-spelled type where Agda can infer it

- **Rule:** Export a constructed term without a type ascription when the written type would be a
  second spelling of the inferred one, and let consumers read the inferred type. Do not restate an
  inferred type in a second spelling anywhere (I-7, X-11).
- **Why:** The ascription forces a comparison between the inferred type and an independently spelled
  type, and that comparison descends into semantic structure. Restating a lemma's own type and
  filling it with itself did not finish in 400 s, while the inferred version took 2.4 s (C-8).
- **Detect:** The same term is green with no ascription and walls with a written codomain.
- **Do:** `conv0 = constructed-term` at top level with no signature. Downstream code consumes that
  name and does not restate the type. When a reading must be spelled, spell it literally the way the
  obligation's own type spells it, so argument checks are string-identical and `subst` results are
  computed, never compared.
- **Limits:** The opposite advice holds when Agda must guess: write types down where an implicit or
  a branch type would otherwise be a metavariable (E-1, I-7). The rule is about avoiding a second
  spelling, not about avoiding types. Agda does not infer types inside `opaque` blocks at all
  (S-12).
- **Example:** In `Examples/C/C7Bad.agda` the term `construct (full size)`, of type
  `P (full size)`, is exported with the ascription `P (full′ size)`; in `C7Good.agda` it is exported
  with no signature. Depth 18: 2.59 s against 0.24 s (2026-10-12).
- **Evidence:** Bisection: no ascription 12.51 s; domain spelled and codomain inferred 140.69 s;
  codomain spelled walled at 4 GB after 1,593.73-1,617 s; both ends spelled walled after 1,525.50 s.
  The un-ascribed export checked in 10.41-11.76 s at 1.87-1.88 GB against a 10.47 s floor.

### C-8. Consume a composite equation one factor at a time

- **Rule:** Never write the composite of two expensive equations as a goal; substitute along each
  factor separately.
- **Why:** Checking against the written composite type forces conversion of the two composed normal
  forms.
- **Detect:** Each factor checks in seconds, the composite does not finish, at concrete, sealed and
  variable arguments alike.
- **Do:** `subst` along the first factor, then along the second.
- **Limits:** A repository that keeps only the factor-by-factor form never re-exercises the wall in
  its regular checks; record the measurement at the site (T-15). With the result type inferred the
  substitution took 2.4 s; with it written it never returned (see C-7).
- **Example:** In `Examples/C/C8Bad.agda` the composite `mm (full size) ∙ full≡full′ size` is named
  with its written type and consumed by one `subst`; in `C8Good.agda` the two factors are consumed
  one at a time. Depth 18: 0.25 s against 0.24 s (2026-10-12). Not reproduced small: here the
  written composite type spells its endpoints as the factors do, so it adds no conversion. The cost
  of the evidence needs a written type in a second spelling (C-7).
- **Evidence:** More than 400 s against 2 x 2.4 s.

### C-9. State lemmas at variables with defining equations, and instantiate by application

- **Rule:** Prove the general statement over a variable argument, take any defining equation as a
  hypothesis, and obtain the concrete instance by applying it to `refl`.
- **Why:** At a concrete argument the checker reduces the expensive term. At a variable it is stuck.
  Without the defining equation the elaborator rediscovers it by normalizing a stuck term at every
  use.
- **Detect:** A statement checks in seconds at a variable and runs for minutes at a constructed
  term, even when the concrete version is a one-line corollary. A frame generic in a constructor
  spends its time on one equation.
- **Do:**

  ```agda
  -- times out
  lemma′ : P (build k)
  -- fast: abstract the term, keep its definition as a hypothesis
  lemma : (x : A) → x ≡ build k → P x
  use   = lemma (build k) refl          -- refl at the one call site
  ```
  Apply the same rule to environments, indices, keys, levels and closed formulas. Make sure the
  result a frame returns mentions no such term at all. Seal the concrete name consumers will write.
- **Limits:** One statement can need both this and a seal. The split is not "proof against type" but
  where the expensive construction lands; a term in a plain equation's type still needs a seal.
  Where the statement names a fixed object, seal instead. A `refl`-closable equation parameter is a
  performance idiom; an equation parameter with independently quantified terms on BOTH sides cannot
  be closed by `refl` and is a real hypothesis (vacuous if both are free parameters). Both typecheck
  fast, so audit that every application supplies a real term. The parameter remedy and a seal are
  not alternatives: one module needed both (parameter alone 376 s; plus five seals 3.79 s). A
  propositional equation between two set constructions is expensive to carry even when it is `refl`,
  while the maps it induces are free (2.4 s).
- **Example:** In `Examples/C/C9Bad.agda` the statement `P (full size) → P (mirror (mirror (full
  size)))` is proved by the identity, so the checker normalizes `mirror (mirror (full size))`. In
  `C9Good.agda` a lemma at a variable `x` takes `x ≡ mirror (mirror (full size))` as a hypothesis
  and is proved from `mirror (mirror t) ≡ t` at a variable tree; the instance applies it to `refl`.
  Depth 18: 3.20 s against 0.24 s (2026-10-12).
- **Evidence:** 2,237 s to 1.5 s (`refl` at twelve sites). A level inlined at six sites 144.55 s
  against 1.76 s as a variable with its equation (82x). A value at a named key past 400 s twice,
  against 4.6 s as a corollary plus a three-line opaque alias. A transfer stated at a concrete
  formula 128 s (129.4/127.6/128.3) against 2.83 s via template and one instantiation. A sentence as
  a parameter 23.5 s against 108 s with an alias everywhere and 586 s fully concrete (129.6 s
  baseline). One documented site saved 85 s. 4 s at a variable against more than 6 min at the key.

### C-10. Keep transparent presentations out of statement types; let concrete stages be atoms

- **Rule:** Do not name a transparent presentation (a member type former, a union tower, a
  transparent set former) applied to a concrete or constructed argument in a statement's type; make
  stage values opaque upstream so that a statement about a concrete stage sees an atom.
- **Why:** Every elaboration that forms, checks or compares such a type rebuilds the presentation's
  normal form, and consumers pay again at each use. A transparent operation unfolds even at a
  variable argument: `F (suc a)` with transparent `suc` reduces because the operation is
  transparent, not the argument. Being ABOUT a concrete position costs nothing when the position is
  an opaque atom.
- **Detect:** A module checks at 0.5 to 1.1 s/line against a tree average of 0.05. The hot rows are
  definitions whose TYPES mention the presentation. A cold-check curve jumps exactly where
  transparent pair projections enter statement positions. No correctness gate notices.
- **Do:** Seal the stage-building functions where they are defined (S-1). Write sections that use a
  concrete stage without naming its presentation; write sections that need the presentation at a
  VARIABLE stage, then instantiate. Or take the object as a parameter so the heavy constructor
  occurs in no type:

  ```agda
  module LeastAt (s : S) (os : IsOrd s) where …   -- statements about s
  module L = LeastAt (suc a) (suc-ord a oa)        -- instantiate once
  ```
- **Limits:** The rule protects the TYPE only. Proof terms that compute at the concrete stage still
  pay. A residue stays at the instantiation boundary: re-export aliases whose types were written out
  at `suc a` still cost 10.57 s. When the theorem is genuinely about the concrete tower, an
  interface reshape is needed (M-3). It is not a universal lever: of three attempts to apply "state
  abstractly" to existing hot theorems, one plateaued at 10x the target, one exhausted the heap
  twice, and one did not move (203.3 s against 203.5 s). Abstract-carrier modules with zero seals
  can still sit above a benchmark, and a module with twelve seals was still the worst in its set.
- **Example:** In `Examples/C/C10Bad.agda` a statement names the member type
  `Pres (sucV (sucV (sucV x)))` of a constructed stage, and the fact it receives names
  `Pres (iter 3 sucV x)`. In `C10Good.agda` the statement is made in a module over a variable stage
  `s` and instantiated once, at the spelling the fact already has. Depth 3: 14.50 s against
  0.60 s (2026-10-12); the member types add a layer to the ladder of C-2 (9.67 s without them).
- **Evidence:** A module proving facts about concrete stages over opaque stage values: 664 lines,
  20.0 s, 0.030 s/line, with zero local seals. A sibling naming the presentation: 3.424 s per
  obligation (46x); one module 856 s over 907 lines (0.94 s/line, 44 % of the tree). `F (suc a)` in
  a type: 100.64 s to 1.35 s at a parameter (11.92 s including the instantiation); a 405-line chain
  133.00 s to 46.15 s. A type naming three successor layers hit 8 GB; the same at a variable stage
  1.00 s at 299 MB. A file split along the rule checked in 1.77 s instead of walling. A cold curve
  47.8, 49.9, then 108.8 s where pair projections entered statements.

### C-11. Take computed witnesses as parameters; never destructure an induction-derived proof in a consumer

- **Rule:** When a statement needs a witness or property that is computed (by induction, recursion
  or a construction at a successor), take it as an explicit parameter held abstract, and connect it
  to the computed value in a separate small bridge lemma.
- **Why:** A computed witness inside a statement is normalized. A consumer that pattern-matches a
  pair produced by `∈`-induction (or any recursion) runs that recursion inside a constructor
  argument at every conversion.
- **Detect:** Heap walls of 8 to 9 GB after minutes in a step whose mathematics checks in 2 s. Each
  ingredient alone is cheap; only the composition walls. Supplying implicits explicitly does not
  help (so it is not a meta problem).
- **Do:** `(w : Witness x) → …` in the statement; `bridge : Witness x ≡ computed` proved once.
- **Limits:** The parameterized statement is formally weaker; the bridge shows it is equivalent in
  substance. An earlier diagnosis blamed a spelling; that cure bought nothing at the real site (0.86
  s in isolation).
- **Example:** In `Examples/C/C11Bad.agda` a consumer states `P (fst (witness size)) → P (full′
  size)`, where `witness` computes a tree with its specification by induction; the identity proof
  runs the induction and compares the result. In `C11Good.agda` the consumer is proved for any
  witness `w` from its specification `snd w`, and applied to `witness size`. Depth 17: 1.56 s
  against 0.25 s (2026-10-12).
- **Evidence:** Computed witness: wall at 11.05 GB after 263.6 s; witness as a parameter 2.10 s;
  bridge 1.98 s; whole probe 28.85 s. Destructuring an induction-derived property: type alone 2.70
  s, the derivation alone 2.77 s, the consumer with the property as hypothesis 2.77 s, the
  composition died at 9.08 GB after 323.98 s (8.93 GB after 377.46 s with the implicit explicit).

### C-12. State deep membership witnesses at a shallow index and climb one step per line

- **Rule:** Do not state a premise or witness at a deep iterate of a heavy operation; state it
  shallow and climb with a one-step closure lemma, taking the depth as a variable where possible.
- **Why:** Converting a membership at an n-deep chain against a differently built chain makes the
  checker descend structurally and normalize the heavy operation at each level. Cost is super-linear
  in depth when spellings differ (C-2).
- **Detect:** One witness never completes and hides a whole file's failure. A definition costs
  seconds per line on a deep chain.
- **Do:** One application of `step : (d : S) → d ∈ λ → suc d ∈ λ` per level, one line each. Do not
  use a lemma about `iter n`.
- **Limits:** Once the climb is in place, deep chains are cheap (100 to 114 ms). The climb did not
  apply where the depth was forced by an enclosing transitivity application; there the explicit
  pure-chain cure (C-4) applied. An isolated conversion cost 14.5 s but about 48 s in the full file
  (context multiplied it about 3x, unexplained). The wall survived every postulate variant except
  postulating the witness itself.
- **Example:** In `Examples/C/C12Bad.agda` the witness at `sucV (sucV (sucV x))` comes from a lemma
  `deep n` about `iter n sucV x`, proved by induction on n. In `C12Good.agda` it climbs with `step`,
  one application per level, in the spelling of the statement. Depth 3: 10.04 s against 0.59 s
  (2026-10-12).
- **Evidence:** Depth 1 0.655-0.7 s, depth 3 18.9 s, depth 6 over 600 s under an 8 GB cap. A
  nine-line climb took a site from killed at 631 s to 59 s; the file then elaborated whole for the
  first time (57.8 s cold, 2.5 s warm). A 17-line definition had cost 3.6 s per line (14.5 s per
  membership type). A counting lemma went 133 s to 46 s by removing a successor at a variable.

### C-13. Keep arithmetic out of indices: induct on the index that makes each step a plain successor

- **Rule:** Choose the induction so that every step's index is a syntactic successor, never an
  arithmetic expression that must be normalized to match.
- **Why:** Induction on a difference produced `suc k + m` against `suc (k + m)`. Reducing that
  equation unfolded a membership type through several set constructors.
- **Detect:** A monotonicity-style proof by induction does not finish.
- **Do:** Induct on the larger index, so each step is a plain `suc`.
- **Limits:** Qualitative; "does not finish" against fine.
- **Example:** In `Examples/C/C13Bad.agda` an induction on `k` reaches the index `m + k`, so each
  step transports along `+-suc` and `+-zero`; in `C13Good.agda` it reaches `k + m`, and each step is
  a plain `suc` with no transport. 0.24 s against 0.24 s (2026-10-12). Not reproduced small: at a
  variable family the transports cost nothing to check; the cost of the evidence came from reducing
  them at a heavy concrete family.
- **Evidence:** One module; "does not finish" against fine, no figures recorded.

### C-14. Treat numerals and literal chains as heavy when they compute into a HIT

- **Rule:** Seal families of numerals (and their projections) that reduce into heavy structure,
  replace repeated literal chains in bodies with a small shared kit, and never decide a membership
  between concrete numerals by computation.
- **Why:** A numeral literal that reduces into a HIT-valued encoding is a tower. Blocks instantiated
  many times re-elaborate literal chains at every instantiation. Refuting a concrete membership
  normalizes it against the level's union presentation (the C-2 class).
- **Detect:** A module application over numerals does not finish. A clause refuting a membership
  between two concrete numerals does not finish while its sibling clause takes 2 s.
- **Do:**
  - Put the numerals and their projections in one `opaque` block before applying a module to them.
  - Replace literal chains in bodies (only bodies) by a private kit (`z2 … z9`, `sh2`) that
    normalizes to the same terms. Apply it mechanically and verify that the normalized type text of
    the whole file is identical before and after (Q-21).
  - Prove a concrete numeral fact once at a variable, or use a delivered accessor.
- **Limits:** A sealed numeral makes `suc (# m) ≡ # (suc m)` non-definitional, so witnesses must be
  read off the statements. Sealing a recursive function whose theory is its own defining equations
  breaks consumers that compute it at literals. The literal-kit gain scales with how often blocks
  are instantiated; the same transform elsewhere earned 0.36 s. Splitting on a numeral is a separate
  trap (E-5).
- **Example:** In `Examples/C/C14Bad.agda` the numerals `# n` of the HIT-presented sets are
  transparent, and a consumer converts `P (# 3)` into `P (sucV (sucV (sucV ∅)))`. In `C14Good.agda`
  the numerals are sealed in one block with their defining equations, and the consumer transports
  along them. 10.33 s against 0.60 s (2026-10-12).
- **Evidence:** One opaque block around four numerals and their projections took a module
  application from more than 600 s to 0.3 s. An unsealed numeral literal made one instantiation run
  more than 10 min against about 0.33 s sealed. Literal kit 55.77 s to 46.05 s (after a dead-code
  deletion took 60.57 s to 55.77 s; medians of 3). Refuting a concrete membership: more than 400 s,
  more than 160 s by another route, against a one-line accessor and a file under 2 s.

### C-15. An evaluator applied to a built syntax tree unfolds at every use, whatever the carrier

- **Rule:** Decide the cost class of content by whether the syntax tree under an evaluator is built
  or a variable, not by whether the carrier is concrete, and keep built trees out of compared types.
- **Why:** An evaluator defined by transparent recursion on syntax unfolds a built tree whenever a
  type states its value and is compared. A sealed carrier never unfolds however concrete it looks; a
  tree passed as a telescope hypothesis is an atom. Transparent named sub-trees do not share the
  walk: conversion walks once per application.
- **Detect:** Moving to a variable carrier or abstract environment does not lower the cost. One-line
  aliases cost tens of seconds of type elaboration. Peak RSS roughly doubles when a concrete tree is
  stated.
- **Do:** Make the tree a parameter (a template), state at variable trees and instantiate only in a
  final step where nothing unfolds, or seal each built tree (S-3). Keep a certificate on the
  original tree and cross by a lemma that recurses on a witness passed as an argument (never
  reduced).
- **Limits:** Sealing does not help when the proof itself needs the unfolding. The variable-slot
  move can itself cost once the body is cheap (327 ms against 220 ms). A frame parameterized by a
  tree's text forces every reading of that text to stay a parameter.
- **Example:** In `Examples/C/C15Bad.agda` three consumers read `⟦ conj size ⟧ ρ` as
  `Spec size ρ` at a variable environment `ρ`; each reading normalizes the tree. In `C15Good.agda`
  the reading is proved once for `conj n` at a variable depth and instantiated. Depth 16: 3.51 s
  against 0.25 s (2026-10-12).
- **Evidence:** Same mathematics at 0.0104 s/line with hypotheses against 0.297 s/line with built
  trees (28x); a variable carrier measured the same 0.297. Three one-line aliases 36,647 ms. A
  concrete-tree statement 11 to 13 s each and RSS 380 to 715 MB, against +0.04 s generic. A goal
  with a hole body took about 26 s to elaborate at a concrete tree against about 1 s at a variable.
  A template route below profiler threshold where the direct route cost 150 s. A consumer restating
  a delivered concrete type exhausted 8 GB after 6:57. Witness tuples restating the satisfaction of
  three transparent built formulas at a 14-slot concrete environment cost 2.0 to 4.9 s per row in
  five rows; unifying the relation's spelling did not move them (C-1), and sealing the three
  formulas brought every row to 57-162 ms (S-3).

### C-16. Do not apply structurally recursive syntax lemmas to a huge concrete tree

- **Rule:** When a lemma recurses over syntax (renaming, relabelling, absoluteness-style transfer),
  do not apply it to a large concrete tree inside a proof; take its conclusion as a module
  hypothesis or keep the tree abstract.
- **Why:** The lemma meets the large concrete tree and normalizes along it. The content it consumes
  may be trivial; the lemma that eats it is the cost. Destructuring a context list concretely inside
  a packaging term forces the same normalization.
- **Detect:** Adding one 4-line call turns seconds into a run of more than 1,000 s and 9 GB.
- **Do:** Name the lemma's conclusions as hypotheses of the module. Keep the context abstract along
  the chain and move destructuring into standalone equations whose statements close before
  normalization starts.
- **Limits:** A fourteen-fold existential unfold written as numeral splits did not wall; the cost is
  conversion, not line count. A library structural induction applied to a concrete formula did not
  unfold (55 lines, 3.10 s).
- **Example:** In `Examples/C/C16Bad.agda` three proofs apply the renaming lemma `ren-sound` to the
  built tree and read its conclusion in their own spelling, `Spec size (λ k → ρ (suc k))`. In
  `C16Good.agda` the proofs take that conclusion as a module hypothesis, and the module is
  instantiated once with the lemma. Depth 16: 3.79 s against 1.44 s (2026-10-12): three
  normalizations of the tree against one.
- **Evidence:** One call stopped at 1,115.97 s and 9.38 GB, against 11.20 s without it. Opening
  three existentials under the evaluator: 1,140.95 s and 9.69 GB against 53.58 s. A concrete
  destructuring exhausted 8 GB at 784 s; abstract, the file was green. A placed-tree mutual walk
  replaced by equality induction cured a 2 GB heap kill.

### C-17. Certify before you place; avoid generic arity-raising transforms of large trees

- **Rule:** Compute a certificate on the unplaced tree and compose, rather than applying a generic
  transform that changes a tree's shape (placing constants into slots, padding indices, raising
  arity) and certifying the result.
- **Why:** Relabelling preserves syntax shape, so a certificate maps constructor by constructor for
  free. Placement changes shape, so the certificate of the placed tree must be computed on a built
  tree. At a variable arity every leaf carries an index term (`n + 0`, padding of a variable) that
  cannot reduce, and each node carries the placed subtree as an implicit argument.
- **Detect:** A tree of a few hundred nodes exhausts 8 GB within a minute, whatever its constant
  count, even with every placement written by hand.
- **Do:** Write constants as variable slots (a constant-free tree) and use an erase or embedding
  route; or route through a constant-free tree.
- **Limits:** Node count alone does not predict the turnover (a 651-node tree walled while a
  979-node flat conjunction was green). Binder depth 4 to 20 cost only 0.12 s.
- **Example:** In `Examples/C/C17Bad.agda` the certificate `check (place (conj size)) ≡ true` is
  checked by `refl` on the placed tree. In `C17Good.agda` it is checked on the unplaced tree and
  composed with `check (place φ) ≡ check φ`, proved at a variable formula. Depth 18: 1.44 s and
  544 MB against 0.99 s and 287 MB (2026-10-12). The shape-changing transform of the
  evidence (variable arity, padded indices) is not reproduced small.
- **Evidence:** 8 GB exhausted in 55-65 s at constant counts 0, 1, 2 and 5; the same tree at a
  concrete arity green at 30.82 s; the route without the transform 2.61-2.84 s; the composed generic
  route 25.6 s. Flat ladder at a variable arity: 244 nodes 4.18 s, 489 nodes 9.95 s, 979 nodes 46.06
  s, 1,959 nodes wall at 58.11 s. Two placed obligations held 31.0 s of a 33.3 s block (0.110
  s/line) against 0.0053-0.0114 s/line stated directly.

### C-18. Keep heavy values out of extensionality and Σ-path positions

- **Rule:** Do not put a concrete heavy value in a `Σ≡Prop`, function extensionality, or other
  position that forces comparison of its normal form; keep such positions neutral and bridge to the
  concrete fact with one `subst` at the end.
- **Why:** Those positions force comparison of the heavy value's normal form.
- **Detect:** Walls whenever a concrete heavy value sits in such a position.
- **Do:** Use stuck terms or variables in those positions. Keep an expensive original behind one
  sealed equation alias rather than rebuilding it.
- **Limits:** A "cheaper" replacement built only from cheap sealed parts was WORSE when proving its
  defining equation needed extensionality at that very term: a tower assembled from sealed parts can
  still explode.
- **Example:** In `Examples/C/C18Bad.agda` `funExt (λ _ → refl)` proves that the constant functions
  at `full size` and `full′ size` agree, which compares the two trees under the binder; in
  `C18Good.agda` the pointwise proof is `full≡full′ size`. Depth 18: 2.59 s against 0.23 s
  (2026-10-12).
- **Evidence:** Prophylactic use: sixteen heavy modules at abstract carriers 40 s total; a
  1,200-line abstract-carrier file 47.8 s; a 1,347-line predicate at a seven-fact telescope 9.5 s
  cold; 246 lines of set identities 1.9 s. The counter-case: 30 s to killed past 600 s.

### C-19. Build operations union-free, as one direct former with a sum-typed index

- **Rule:** Define each set operation as one comprehension over a sum of index types, so that a
  membership question meets one former; never put a union under a membership obligation.
- **Why:** A layered encoding (a binary union defined as the union of a pair, a singleton-union
  shift) must be reduced through each layer, and membership in a union of a tower forces
  normalization of the union's index representation at every concrete former it meets downstream.
- **Detect:** A lemma does not finish and drives the checker past tens of GB.
- **Do:** One former per operation; enumerate finite structure at a `Fin` index; unions may appear
  in composition terms but not under membership obligations. Where an index cannot avoid a union
  tower, seal it at birth (S-1).
- **Limits:** Stating at carrier-valued arguments looked like the cause once (1.1 s) but was refuted
  by a 250 s case; the seal was the cure there. A same-module verbatim transplant and helper
  rewrites did not change the cost.
- **Example:** In `Examples/C/C19Bad.agda` two membership witnesses name elements of the member
  type of the layered `sucV x = ⋃ ⁅ x , ⁅ x ⁆s ⁆`, a quotient over a Σ of two further member types.
  In `C19Good.agda` the successor is one former, `sett (Pres x ⊎ Unit) …`, and each witness is
  `[ inr tt ]`. 0.60 s against 0.61 s (2026-10-12). Not reproduced small: at a variable `x` both
  witnesses reduce through their presentations at once; the cost of the evidence needs the layered
  form at concrete formers downstream.
- **Evidence:** More than 6 min and more than 30 GB, to 7 s as a direct former. Sealed at birth: 446
  s and 250 s cases to 3 s and 1.0 s.

### C-20. State memberships at a small index; never extract indices from the representation of a union of an open term

- **Rule:** State a membership as an existential over the small index type with the inclusion
  applied, and never extract a fiber, index or path from the representation of a union of a
  variable.
- **Why:** The member type of `⋃ (⋃ x)` for a variable `x` is a quotient over a Σ over another
  quotient; it cannot compute indices or paths. Extraction churns the presentation machinery and
  leaves metas that the unifier keeps normalizing under.
- **Detect:** Out-of-memory runaways (one crashed the machine past 5.8 GB), a 210 s hang then OOM on
  retry, or unsolved constraints. Sibling formulations wall the same way.
- **Do:** `∃[ m ] (F (incl m) ≡ w)` at the small index, which is definitionally the comprehension's
  fiber. Index comprehensions by the member type of a variable, or by members with total families
  plus filters. Prove pair facts over concrete pairs, whose representation computes. Keep
  constructions at the stuck-member level.
- **Limits:** A nested small-index type was free inline but hit a 12 GB wall when stored in a record
  field (R-1).
- **Example:** In `Examples/C/C20Bad.agda` memberships in `sett X F` and in its union are stated
  with `_∈ₛ_`, so their witnesses name elements of the quotient presentations. In `C20Good.agda`
  they are stated with `_∈_`, which is definitionally `∥ Σ[ m ∈ X ] F m ≡ w ∥`, and proved by
  `∣ m , refl ∣₁`. 0.61 s against 0.60 s (2026-10-12). Not reproduced small: the example shows the
  two statements, not the runaway of an extraction.
- **Evidence:** OOM, then the module at 54.6 s cold with no walls; a small-indexed comprehension
  gave both membership directions definitionally in 45 lines.

### C-21. Choose the cheaper construction primitive

- **Rule:** Prefer carving a subset of something you already have (separation-style, by a predicate)
  over constructing an image of a family (replacement-style), a direct equation over a fiber, and a
  narrow principle over a general one.
- **Why:** An image is a fresh HIT presentation whose representation must be normalized at use;
  carving reuses a built carrier. The cost can be the construction's own elaboration, not the
  description or the conjuncts.
- **Detect:** Building one object takes minutes while every proof about it is cheap. A run that
  errors just after the construction gives a free bisection.
- **Do:** Build once with the cheap primitive and compose. Try the direct-equality form of a
  conjunct before a fiber form. Build a fiber at a variable instead of at a transparent built order
  type. Read consumers and build only the structure they need (an injection where an order type was
  built).
- **Limits:** Only objects with a one-place description can be carved; a back-and-forth recursion
  may not have one. Sealing the expensive output did not help (S-15). An earlier bisection blamed a
  fiber extraction for 66 s and was refuted by an opacity arm.
- **Example:** In `Examples/C/C21Bad.agda` a subset of `a` is the image `⁅ (λ y → y) ∣ ⁅ a ∶ ϕ ⁆ ⁆`
  (the cubical library's replacement over its separation), and a membership goes through both
  axioms. In `C21Good.agda` it is `⁅ a ∶ ϕ ⁆` and a membership goes through the separation axiom.
  0.60 s against 0.61 s (2026-10-12). Not reproduced small: at a variable `a` neither construction
  is normalized.
- **Evidence:** Image construction 254.22 s (re-runs 260.37 s and 270.53 s; 250.71 s before the
  first conjunct) against 1.73 s carved, about 550:1 net of imports; one separation under 0.1 s; the
  full composition 2.50 s. Fiber form walled at 1,810 s against 15.0 s direct. A built order type
  19.27 s against 1.31 s with the fiber at a variable. 19.35 s to 1.32 s building an injection
  instead of an order.

### C-22. Design internal syntax and codes so that nothing needs unfolding

- **Rule:** Encode object-language syntax binder-free with arity indices, make recursion domains
  finite sets of sub-codes, index deep encodings by an inductive relation, and keep code values out
  of the equations the checker must normalize.
- **Why:** A code that is a small tag-pair tower over sealed numerals, with no evaluator inside, has
  nothing to unfold. A code value that is a deep nested pair only becomes comparable after full
  normalization; as a constructor index of a relation, matching is syntactic.
- **Detect:** Equations between nested pair codes make the checker unfold both sides; an equality
  over code values takes minutes and gigabytes.
- **Do:** Port the coding relation first and keep code values opaque. Reason through the library's
  classification lemmas and transport along them. Build fresh rather than rewriting huge trees. Seal
  any bounding value at its definition. Prefer one-atom encodings to internalized recursions.
- **Limits:** A tuple-algebra probe reached 30.0 s against a 60 s abort, worst definition 14.4 s.
  The relation route was not measured as a controlled pair. A flat sequence encoding would lose
  syntactic splitting.
- **Example:** In `Examples/C/C22Bad.agda` the code of the built formula, a nested tree, is compared
  by `refl` with the expected code `full′ size`. In `C22Good.agda` the coding is an inductive
  relation `Codes`, and `Codes (conj size) (code (conj size))` is an instance of a lemma at a
  variable formula. Depth 18: 3.08 s against 0.25 s (2026-10-12).
- **Evidence:** Binder-free probes needed no seals: 171 lines at 1.39-1.46 s; 665 lines at 3.4-3.6
  s; a reading shape that ran past 400 s elsewhere cost 0.3 s; a twelve-clause predicate 0.039
  s/obligation. One code-value equality took more than 100 s and 10 GB. A 169,683-node formula with
  2,287 unbounded existentials blocked every transfer theorem. A relation-based probe 9.94 s at 377
  MB.

### C-23. Do not weld a decision procedure into returned data

- **Rule:** Keep every computed value a direct term and use classical or well-founded decisions only
  inside proofs of propositions about it.
- **Why:** A value defined as the projection of a `Sum.rec` over a decision (for example a
  trichotomy built by double well-founded induction) is stuck or large, and projecting it forces the
  decision proof to normalize wherever the value appears in later types.
- **Detect:** A merge or selection definition makes a whole file hang or eat memory.
- **Do:** Return `suc a ∪ suc b` directly; prove facts about it by cases.
- **Limits:** One site measured. A well-founded stage function was sealed preventively elsewhere so
  its descent never entered conversion. Opaque can play the role of a stuck guard (S-10).
- **Example:** In `Examples/C/C23Bad.agda` the value `selected` is the first projection of a case
  split over `discreteℕ (leaves (full size)) (leaves (full′ size))`, and a consumer that meets it
  runs the decision first. In `C23Good.agda` `selected = full size`. Depth 18: 1.61 s and
  543 MB against 0.23 s and 166 MB (2026-10-12).
- **Evidence:** The probe did not finish in 1,200 s; the bisected definition reached about 8.7 GB
  RSS at 100 % CPU; after the cure about 1 s.

### C-24. Treat `refl` across instantiations or recursive equations as a potential non-terminating conversion

- **Rule:** Do not ask the checker to prove by `refl` an identity between heavy instantiations, a
  recursion's step equation at concrete arguments, or a type computed by recursion over a large
  term; state and prove a computation law once and use it.
- **Why:** `refl` forces full conversion, which is blind to hypotheses. Observed forms: (a) `refl`
  across a module application unfolds the applied function and everything it pulls in; (b) a
  recursion placed inside a conversion; (c) a type computed by a recursive function over a large
  unfolded term (a count inside a translation), fatal even with the same spelling on both sides
  because one side is produced by evaluation; (d) applying a lemma whose domain was stated inside a
  parameterized module, so the domain is reached through a module path and compared at application
  time.
- **Detect:** A one-line `refl` row runs for minutes with flat RSS, no heap exhaustion, and about 99
  % CPU, or costs most of a file.
- **Do:** Isolate such rows under a short clock and keep them out of sweeps. Check "does not read X"
  claims by grepping binders, not by `refl`. Keep computed counts out of compared types (parameters
  or seals). For (d), restate the domain in a signature at the use site. Agda accepts the TYPE of a
  `refl` between two copies of a recursion on a free index and rejects the term cheaply
  (`UnequalTerms`, 1.19 s), which is enough to show they inhabit the same type.
- **Limits:** Whether such a `refl` converges is site-specific (one converged at 96 s, a sibling did
  not). With different parameters the same `refl` failed fast in 6.5 s.
- **Example:** In `Examples/C/C24Bad.agda` the step equation `f (suc size) ≡ node (f size) (f
  size)` of a function defined by the cubical library's well-founded induction is proved by `refl`,
  which runs the recursion through its accessibility proofs. In `C24Good.agda` it is an instance of
  the computation law `WFI.induction-compute`. Size 11: 9.39 s against 0.39 s (2026-10-12); at size
  12 the bad form took 22.4 s.
- **Evidence:** A `refl` between instantiations ran 20:42 (1,236 s user) at a flat 2.07 GB against
  16.7 s without it. A step-equation `refl` killed after about 5 min at 1.15 GB against 1.22 s. A
  `refl` across a module application 104.84 s against 8.16 s. A one-step unfolding equation killed
  after 30 s warm and 510 s cold while the definition itself checked in 2.26 s. A computed count in
  a compared type: 276.7 s / 2.51 GB wall with the same spelling; the frame without it 31.95 s. A
  domain reached through a module path: wall after 283.6 s; stated in a signature 7.59 s. An earlier
  report blamed `refl` on a count for a 20-minute 9.03 GB run; bisection showed that `refl` took 4
  s.

### C-25. A function that recurses on a proof argument needs an irrelevance lemma

- **Rule:** If a translation or eraser recurses on a proof argument, prove once that its result does
  not depend on that proof, and transport between spellings with that lemma instead of comparing
  proofs.
- **Why:** Two spellings of the same zero-count proof are different terms, so comparing the two
  translations normalizes the count function over the whole tree. Inferred `+` implicits make the
  unifier decompose meta-headed `+` against definition-headed count applications.
- **Detect:** Conversions between a named tree's translation and a split translation of a bigger
  tree grind past the cap.
- **Do:**

  ```agda
  erase-cong : (p q : count φ ≡ 0) → erase φ p ≡ erase φ q   -- O(|φ|) cong steps
  ```
  Name each tree once with a constructor-headed definition and anchor its count by `refl`. Spell the
  count implicits in short chains.
- **Limits:** Four other restructurings (typed or untyped `where` names, corrected chain spellings)
  did not help; only removing the proof comparison did. Agda leaves the proofs of the recursive
  calls as metavariables when they are written `_`: write them out.
- **Example:** In `Examples/C/C25Bad.agda` an eraser recurses on a proof of `count t ≡ 0`, and two
  erasures of `full size` with two proof variables are compared by `refl`. In `C25Good.agda` the
  lemma `erase-cong`, proved by induction at a variable tree, relates them. Depth 16: 2.38 s
  against 0.25 s (2026-10-12).
- **Evidence:** A bare `refl` ground past 120 s; the component hit a 2 GB heap at 342.78 s; a
  21-node chain reached 2.42 GB at 15 min. With the lemma: 147.28 s at 1.89 GB under a 2 GB cap,
  warm re-check 3.25 s.

### C-26. Hand-write small bijections instead of library round-trip isomorphisms

- **Rule:** When a proof needs one direction of a representation change (for example `Fin n → A` to
  a vector), write a two-clause recursion instead of using a library round-trip lemma.
- **Why:** The library round-trip lemma's proof is normalized against concrete data.
- **Detect:** A module stalls for minutes on one conversion step involving a library isomorphism.
- **Do:** A local two-clause recursion, or prove the one-element case by hand.
- **Limits:** Not cured by sealing.
- **Example:** `Examples/C/C26Bad.agda` turns a `FinVec` of eight trees into a vector with the
  forward map of the cubical library's `FinVec≃Vec`, and checks the result by `refl`;
  `C26Good.agda` uses a two-clause recursion. Depth 14: 0.45 s against 0.44 s (2026-10-12). Not
  reproduced small: in cubical 0.9 the forward map is itself a two-clause recursion. The univalent
  route does not compute at all: `C26Stuck.agda`, which transports along the library's
  `FinVec≡Vec`, is an expected failure (`UnequalTerms`, transports of the length and of each
  element left in the term, exit 42, 0.43 s).
- **Evidence:** 481.7 s to 2.1 s for one lemma; more than 8 min against no measurable time, twice.

### C-27. Build pairs whose first projection reduces immediately

- **Rule:** Build an embedding into a Σ type by hand as `(emb m , proof m)` instead of applying an
  equivalence (`equivFun e m`) inside a compared statement.
- **Why:** The first projection of an equivalence applied to a point is not definitionally the
  underlying embedding, so the checker normalizes the equivalence machinery.
- **Detect:** A small-witness index written through an equivalence makes a statement slow.
- **Do:** `toS m = (emb m , proof m)`; keep the equivalence only as an instantiation argument.
- **Limits:** No isolated timing; the module checked in 2.5 s together with another fix.
- **Example:** In `Examples/C/C27Bad.agda` a statement reads `fst (equivFun e (full size))`, where
  `e` composes `pathToEquiv refl` with an isomorphism; in `C27Good.agda` it reads
  `fst (toS (full size))` with `toS t = (t , tt)`. Depth 18: 0.33 s against 0.31 s (2026-10-12).
  Not reproduced small: Agda reduces the transport along a constant path of a data type at once, so
  this equivalence adds no cost.
- **Evidence:** No isolated figure.

### C-28. Reuse delivered readings and bodies instead of retyping them

- **Rule:** Route through the formula-level reading of a delivered result and reuse its body
  generically, rather than projecting a cleaned-up content type or retyping the delivered body by
  hand.
- **Why:** Hand-retyping a delivered body forces a conversion between two elaborations. A projection
  that returns a clean content type must read and unfold the built body; the sibling reading that
  returns the raw evaluator output never reads it.
- **Detect:** A decode at variable slots runs at about 0.33 s/line.
- **Do:** Isolate the two axes with a 2x2 experiment (route x copy) and take the cheap cell. A layer
  generic in the body made each extra clause cost 0.08 s.
- **Limits:** Neither change alone sufficed. Needs a delivered formula-level reading.
- **Example:** In `Examples/C/C28Bad.agda` two consumers retype the delivered value
  `all (conj size) : ⟦ conj size ⟧ ρ` as the content type `Spec size ρ`. In `C28Good.agda` they
  route through the reading `read`, proved once at a variable depth, and reuse the delivered value.
  Depth 16: 2.42 s against 0.24 s (2026-10-12). The example shows one cell of each axis; the 2x2
  experiment of the evidence is not reproduced.
- **Evidence:** Content route plus hand body 50.13 s (0.334 s/line); content route plus reused body
  13.34 s; formula route plus hand body 30.00 s; formula route plus reused body 1.32 s (0.0108
  s/line): 38x in seconds; reproduced 49.79 s against 1.41 s. A re-written body cost 14.8 plus 14.4
  s against 34 ms for the generic layer.

### C-29. Pass a stage as an ordinary term, not as a slot inside an evaluated tree

- **Rule:** Bind a value that the proof varies over as an ordinary term argument, not as a variable
  slot inside a syntax tree that the evaluator then reads.
- **Why:** A value bound inside an evaluated tree is re-normalized at each reading.
- **Detect:** Adding a second binder of this kind multiplies the cost by orders of magnitude.
- **Do:** Take the stage as a term parameter.
- **Limits:** Single measurement.
- **Example:** In `Examples/C/C29Bad.agda` the stage `A` sits in slot 0 of the environment
  `slot A`, and two statements about it read `⟦ conj size ⟧ (slot A)`, so each evaluates the tree.
  In `C29Good.agda` the statements are about `Holds A`, a family that takes `A` as an ordinary
  argument. Depth 16: 2.51 s against 0.25 s (2026-10-12). The multiplication by a second binder is
  not reproduced small.
- **Evidence:** Two binders 163 s, one binder 3 s.

### C-30. A run that never finishes may be a lemma applied where its structure cannot reduce, or a type error

- **Rule:** When a run spins with CPU time equal to elapsed time and static RSS, look for an
  application whose structure cannot reduce or an ill-typed term that Agda is trying to type by
  normalization.
- **Why:** Applying a lemma that runs on a well-order at an argument where the order does not reduce
  produces a reduction or unification loop. Agda may normalize a presentation while trying to type
  an ill-typed composite instead of failing quickly.
- **Detect:** CPU time equal to elapsed time (the process was never descheduled, so not contention)
  and static RSS (not a heap wall). A sibling with the same mistake fails in seconds.
- **Do:** Remove or restate the application. Build incrementally (one error fixed per run) before
  trusting a "wall".
- **Limits:** Acceptance re-runs that time out are the same shape, not new information. A long run
  can hide latent type errors elsewhere in the file.
- **Example:** `Examples/C/C30Bad.agda` is an expected failure: it identifies `P (full size)` with
  `P (almost size)`, a tree that differs only at its last leaf, and Agda fails with `UnequalTerms`
  (exit 42) after 2.58 s, having compared almost both trees first; the time grows with the depth
  like any conversion. `C30Good.agda` restates the claim so that it holds and proves it by
  `full≡full′`: 0.24 s. Depth 18 (2026-10-12).
- **Evidence:** Killed after 1,360.52 s cold (more than 300 s warm) at a static 2.31 GB; without the
  two applications 1.83 s. An inline injectivity on an ill-typed composite ran 11,034 s (3.06 h)
  without finishing; a sibling with the same mistake failed in 4.78 s; the file hid three more
  latent errors.

---

### C-31. Signatures and module arguments keep copy names; bodies inline them

- **Rule:** Treat a reference to a module-application copy as having two representations: the
  copy name, kept in type signatures and in module-application arguments, and the inlined original,
  produced when the same reference is elaborated inside a definition body. Never let the two meet
  in a conversion that has to unfold an evaluator, a quotient carrier or another heavy predicate.
- **Why:** The two representations print identically (display forms restore the copy name) but
  are not syntactically equal. The syntactic shortcut (A-2) fails, both sides are reduced, and the
  mismatch persists into every subterm, so every leaf of the unfolded proposition reduces the heavy
  object again. When the object is built through a deep stack of parameterized modules, its inlined
  original is itself a very large term, so each leaf also walks that term.
- **Detect:** A one-line `subst` or restatement costs seconds while the generic lemma it
  instantiates costs milliseconds; the cost scales with the number of atoms of the unfolded
  proposition (tens of milliseconds per atom). Two terms that print identically compare slowly.
- **Do:**
  - State every heavy proposition through a named type defined in a body
    (`NotContinuum : Type ℓ; NotContinuum = ⟨ … ⟩`) and use the name in the signature, at the
    producer and at the consumer.
  - When a consumer only re-exports a producer's fact, give it the producer's named statement type
    instead of restating it.
  - Call a generic lemma as a fully applied function inside the body when its result must meet a
    body-elaborated type; a module application of the same lemma keeps copy-form arguments.
  - Do not introduce a private real-definition alias for an object that also reaches the consumer
    through a producer: it is a third spelling. Write the same expression the producer uses.
  - Transfer a fact between two structures on the same carrier by a generic invariance lemma stated
    at variable structures (one lemma per predicate, proved once from the formula agreement), not by
    a transport whose motive rebuilds a structure from its membership relation.
  - Prove a reading between two formula forms at the code level (`refl` between compiled codes,
    then one congruence) instead of `refl` between the evaluated propositions.
  - Restrict every module application with `using` to the names its users reference, including
    public applications whose consumers live in other files; whole-module aliases of applied
    modules copy everything again at each level.
  - When one object (for example a generic extension's structure) is reachable through two module
    application chains, choose one chain and take every fact from it. Two chains that end in the
    same definition with the same arguments still leave different copy names at every leaf.
- **Limits:** The comparison of two different constructions of the same quotient carrier stays
  expensive even when every spelling agrees; split the transferred predicate into smaller pieces
  (for example a function law and an injectivity law) rather than transporting the conjunction.
  Moving a restatement from one module to another only moves its cost unless both sides use the
  same named form; one such move exhausted an 8 GB heap.
- **Evidence:** In one branch the full single-process cold check of 417 research modules went from
  over 1,300 s with a heap exhaustion to 348 s at 7.1 GB with no warnings. Restricting 2,100 module
  applications with `using` reduced the checked interfaces from about 170 MB to 97 MB; one 41-line
  module of aliases went from 16 s and 3.7 GB to 1.7 s and 455 MB. Named statement types took a
  presentation module from 142 s to 1.2 s and another from 140 s to 6.5 s. Inheriting the producer's
  named statement removed 43 s and 34 s from two leaf modules. An invariance transfer replaced
  membership-motive transports costing 24 s each with 0.15 s. Two `where` signatures rewritten as
  named types went from 7.5 s to 0.2 s. A reading proved by code-level `refl` went from 2.2 s to
  0.05 s. A three-line lemma that met a membership statement from the ground-embedding chain with
  one from the truth-lemma chain of the same extension ran past 120 s; taking the truth lemma from
  the ground-embedding chain checked the module in 3 s.
  Two applications of one doctrine module whose arguments agreed only after a record projection
  reduced (`ZFStructure.S 𝒩` against a locally named carrier) made Agda compare the two doctrine
  records field by field: past 200 s and 6.4 GB, while the arguments alone compared in 0.45 s.
  Passing syntactically identical arguments (the producer's exact `sheafTruth (ZFStructure.S 𝒩)`)
  checked in 0.76 s.

## Part 3. Sealing with `opaque`

A seal turns a heavy transparent definition into an atom for every consumer outside its `unfolding`
blocks. It is the strongest single lever in the source development, and also the most often
misapplied one. A seal stops consumers from re-walking one body. It does nothing else (S-15). Most
examples of this part reuse the engine of Part 1: a consumer that meets `full size` where
`full′ size` is expected pays a conversion over 2^size leaves, and a seal with the right read lemma
replaces that conversion by a transport along `full≡full′`.

### S-1. Seal a heavy construction where it is born, with its specification inside the seal

- **Rule:** Put each heavy construction (a tower index, a derived set operation, a recursor, a
  numeral family, a membership certificate) in an `opaque` block at its definition site, together
  with the lemmas that characterize it; consumers use the lemmas, never the body.
- **Why:** Conversion unfolds a transparent definition whenever two sides must be compared, and a
  heavy body is re-normalized at every concrete term it meets downstream, in every module. A module
  application that instantiates such definitions is itself a birth site, and so is a consumer's own
  alias of a transparent imported composite.
- **Detect:** A lemma that only mentions the construction runs hundreds of seconds. The cost
  reappears wherever the construction meets a concrete argument. A downstream module spends most of
  its time in one alias.
- **Do:**

  ```agda
  opaque
    big : A → A → A
    big x y = image (Σ (Idx x) (λ i → P i y)) f
    big-spec : ∀ x y z → (z ∈ big x y) ≃ Spec x y z
    big-spec x y z = …        -- the body is visible only in this block
  ```
  Seal a family of operations and their projections in one block before applying a module to them.
  Sealing upstream also cures downstream modules with no edits there. Seal prophylactically when you
  build tower-heavy content.
- **Limits:** See S-14 and S-15. A seal has no measurable value when the body is small (one
  description checked in 2.3 s sealed and unsealed). Seal only the heavy part: a pairing function
  had to stay transparent because downstream equalities depend on it reducing, and only the
  certificate beside it was sealed. Sealing breaks any module that unfolds the old body; give it a
  read lemma (S-7). One module stopped typechecking after a survivor was sealed.
- **Example:** In `Examples/S/S1Bad.agda` the construction `big = full size` is transparent, and
  three consumers pass a value of type `P big` where `P (full′ size)` is expected. In
  `S1Good.agda` `big` is sealed together with `big-spec : big ≡ full′ size`, proved at a variable
  depth, and the consumers transport along it. Depth 18: 7.09 s against 0.25 s (2026-10-12): three
  conversions against none.
- **Evidence:** Four numerals and their projections in one block: module application from more than
  600 s to 0.3 s. A heavy operation sealed at birth: 446 s and 250 s cases to 1.0 s and 3 s (moving
  the equation into the same module or using explicit-index helpers had changed nothing). Rank
  function plus computation lemma: 164 s to 1.4 s. Nine derived operations: more than 400 s to 3.7 s
  (a 911-line file at 8.8 s). Upstream seal 52,879 to 6,705 ms, and a consumer with zero edits
  28,769 to 4,640 ms. A shared fiber plus a function family in one block 57,985 to 20,195 ms. A
  transparent separation-built construction in an imported lemma's type: 334.97 s killed to 1.27 s.
  A frame over a library's transparent pair did not check in 3 min; over a sealed pair 2 s.
  Prophylactic: a 731-line module of tower operations at 2.8 s cold where the same class walled
  past 400 s elsewhere.

### S-2. Seal the certificate and the values that reach a big type family, not only the carrier

- **Rule:** When a concrete element travels as a pair (value, proof of membership in a restricted
  structure), seal the whole pair or the certificate where the element is built; seal every value
  that reaches an argument position of a large computing type family.
- **Why:** The proof component is the heavy term the checker unfolds, for example through a
  definability equation whenever the element appears as a constant. Forming the type is free;
  passing a variable of that type is free; only checking a concrete term at it costs.
- **Detect:** A section that only reads a semantic predicate at a few concrete arguments takes
  minutes, even after the underlying set was sealed.
- **Do:** `opaque` the pair (or the certificate) at its construction site; export only the
  projection equations the family needs.
- **Limits:** Sealing the value alone was measured to do nothing; sealing a reflected rank value
  instead of the travelling certificate did nothing. Necessary but not always sufficient: in one
  case more than 10 min remained until the statement also moved to variables (C-9). Consumers that
  need the certificate to compute need read lemmas.
- **Example:** In `Examples/S/S2Bad.agda` an element is the pair of a small index and the heavy
  component `full size`, and only the index is sealed; three consumers read the component where
  `full′ size` is expected. In `S2Good.agda` the whole pair is sealed with one projection equation.
  Depth 18: 7.12 s against 0.24 s (2026-10-12). The bad module costs what the unsealed `S1Bad`
  costs: sealing the small part bought nothing.
- **Evidence:** 77 s to 1.6 s; pair unsealed 178 s, sealed 2.0 s; four elements more than 400 s to
  3.5 s; a module that did not finish in 10 min checked in 1.4 s, later 259 ms (at least 2,300x); a
  stage function sealed 5 min to 1 s; transparent readings about 7-9 s each at a later site.

### S-3. Seal built syntax trees that an evaluator will interpret

- **Rule:** Seal a concrete syntax tree whose structure consumers do not inspect, and give it two
  reading lemmas (in and out) proved once inside the seal at a variable environment.
- **Why:** Unsealed, each `⟦ φ ⟧ ρ` at a concrete environment normalizes the whole tree, and
  wrappers that meet the tree k times pay k times. Sealed, `⟦ φ ⟧ ρ` is stuck and compares in one
  step.
- **Detect:** Reading one composite tree at a concrete environment costs hundreds of seconds.
- **Do:** `opaque φ₀ : Syntax n; φ₀ = …`, then one `⟷` row in an unfolding block and derive
  `in`/`out` as projections. State `out` in the shape consumers project (for a conjunction, the
  tuple of its conjuncts) and `in` in the shape they assemble (S-6). The same applies to a formula
  builder (a function from parameters to a built tree) whose satisfaction a consumer states at a
  concrete environment: seal the builder and state both lemmas at a variable environment.
- **Limits:** No benefit when the tree holds no large embedded subterm (2.3 s either way). `opaque`
  does not help when the proof itself needs the unfolding (a deep evaluator wall stayed sealed and
  walled past 240-360 s). Prefer a variable tree when the consumer can supply it (C-15). When one
  statement reads several built formulas, the cost splits unevenly between them: seal and measure
  one at a time, then re-check the earlier seals with the last one in place (S-16). A consumer that
  computes over a larger formula containing the sealed one needs an `unfolding` clause (S-7).
- **Example:** `Examples/Common/Formula.agda` defines a small object language, its evaluator
  `⟦_⟧`, the built conjunction `conj n` with 2^n atoms and an independently written `Spec n` with
  the same normal form. In `Examples/S/S3Bad.agda` the tree `φ₀ = conj size` is transparent, and six
  consumers read `⟦ φ₀ ⟧ ρ₀` against `Spec size ρ₀` at a concrete environment (three in each
  direction). In `S3Good.agda` the tree is sealed and `out` and `in′` are proved once at a variable
  environment. Depth 14: 1.88 s against 0.85 s (2026-10-12): six normalizations of the tree against
  two.
- **Evidence:** 376 s unsealed against 3.8 s sealed (99x, no change to the mathematics); more than
  280 s when a tree was hit twelve times by wrappers; readings at constants 160-163 s each against
  2-3.5 s; more than 300 s against 2.7 s. Four formula builders whose satisfaction consumers
  restated at a concrete environment, each sealed at birth with its read lemmas: the worst module
  went from 38.5 s to 10.9 s after the first seal (its hot row 14.6 s to 36 ms) and to 1.22 s after
  three seals in its chain; a second module from 16.0 s to 5.0 s (two rows of 5.3 s each fell below
  the profile threshold); producers stayed flat, and the cold whole-tree check went from 194.6 s to
  147.8 s for 12 added code lines. Three more builders, read together in one witness tuple: paired
  per-module sums fell by 2.78 s, 3.44 s and 14.44 s as each seal landed, five hot rows went from
  2.0-4.9 s to 57-162 ms, and the whole tree from about 143 s to about 123 s (one same-session pair
  143.07 s against 121.94 s; three runs with the seals 121.94-124.96 s) for 42 added code lines.

### S-4. Seal the conclusion type of a generic frame, and each description, where it is built

- **Rule:** Give a generic frame's conclusion type a name and seal it before instantiating the frame
  at concrete data; seal each description read at constants, with each reading in its own
  `unfolding` block.
- **Why:** Instantiation substitutes the concrete elements into the conclusion type, which is then
  normalized.
- **Detect:** A proof is quick when generic and does not finish when instantiated.
- **Do:** `opaque Holds : (a b … : X) → Type; Holds = …`, opened only in two reading lemmas. Even a
  plain defined constant blocks the runaway; `opaque` is the robust form.
- **Limits:** On a later binder-free design the same seal made no difference (3.7 s against 3.5 s):
  it cures a mechanism, it is not a default. The same application at variable slots is free.
- **Example:** In `Examples/S/S4Bad.agda` a frame over a tree `a` concludes
  `Holds = Fam (mirror (mirror a))`, transparently, and a consumer instantiates it at `full size`
  and states the result as `Fam (full size)`. At a variable the two types are not even
  definitionally equal; at the concrete tree they are, and the conversion that shows it normalizes
  both. In `S4Good.agda` `Holds` is sealed and one reading lemma, proved at a variable `a` by a
  transport, gives the consumer its statement. Depth 18: 5.38 s against 0.32 s (2026-10-12).
- **Evidence:** Instantiation more than 200 s unsealed; whole module 7 s sealed. A family build
  past 400 s; with the parameter remedy alone 376 s, plus sealing 3.79 s (99x). Descriptions read at
  constants 163 s and 160 s against 3.5 s for the whole module.

### S-5. Seal anything defined by well-founded recursion or search, and export its computation law

- **Rule:** Make a function defined by an accessibility eliminator, `∈`-induction or a least-element
  search `opaque`, prove its defining equation inside the seal as a propositional path, and seal
  every projection consumers read from it in one block.
- **Why:** Such a function reduces to a large stuck term, and every conversion that meets it re-runs
  that reduction. A selection over the member type of a union re-unfolds that presentation once in
  the search and again in every consumer.
- **Detect:** Comparing names at a computed name costs seconds; matching a bundle against its
  projections "forces the order open"; heap exhaustion in an assembly over a least-element
  construction.
- **Do:**

  ```agda
  opaque
    f : A → B
    f = wf-rec step
    f-eq : ∀ x → f x ≡ step x (λ y _ → f y)   -- the only place that unfolds f
    f-eq x = …
  ```
  Consumers rewrite with `f-eq` through `subst` or `cong`. Run selections over a Σ-type carrier with
  an opaque order, not over a HIT union presentation. Seal the consumers whose types name the value.
  Give every binding in the block a type signature.
- **Limits:** The seal costs one explicit equation per projection consumers need. Sealing four of
  five projections and leaving the fifth transparent still walled. A per-line cost of about 4x (0.64
  against 0.16 s/line) remained at a seal boundary crossed by membership-heavy union steps. Sealing
  a recursive function whose theory is its own defining equations breaks consumers that compute it
  at literals.
- **Example:** In `Examples/S/S5Bad.agda` a function `f : ℕ → Tree` is defined by the cubical
  library's `WFI.induction` over `<-wellfounded`, transparently, and a consumer proves
  `f size ≡ full size` by `refl`, which re-runs the recursion through the accessibility proofs at
  every node. In `S5Good.agda` `f` is sealed together with its computation law (the library's
  `induction-compute`), and an induction at a variable argument proves `f n ≡ full n`. Size 12:
  4.01 s and 240 MB against 0.38 s and 196 MB (2026-10-12).
- **Evidence:** A transparent well-order plus one read lemma: 99.78 s to 9.31 s (one theorem had
  carried 83 s); a 108-line block 100.50 s to 9.16 s for 7 added lines; a least-element construction
  over an opaque order 100.64 s to 1.14 s (88x; 5 runs 1.10-1.17 s); another file 112.98 s to 14.03
  s for four lines. All five projections sealed: wall to 1.64 s. 16-17 s and 87 s per lemma
  unsealed. Modules built this way: 0.99 s cold, 45.6 s cold for a large one, 58 s cold for a
  collapse with consumers about 1 s.

### S-6. State a read lemma at the form its consumers rewrite with

- **Rule:** Before sealing a computation lemma, check its right-hand side against the targets its
  consumers `subst` along, and state it at their form, absorbing the last unfolding layer into the
  sealed lemma.
- **Why:** If the right-hand side stops one layer short, every consumer does the missing conversion.
  The lemma was sealed and in the right place, but its statement was in the wrong form.
- **Detect:** A module spends most of its time in a family of consumers of one read lemma. The hot
  rows carry the names of OTHER definitions or modules (consumer-bound disease, Q-5).
- **Do:**

  ```agda
  opaque
    bodyEq : (α : S) → step α (λ δ _ → γ δ) ≡ closed α
    bodyEq α = refl
    γ-compute : (α : S) → γ α ≡ closed α
    γ-compute α = γ-compute-full α ∙ bodyEq α     -- consumers unchanged
  ```
- **Limits:** Diagnose first. If the hot rows are definitions whose STATEMENTS carry the tower
  (definition-bound), the same move was neutral (813.7 against 810.7 s) or harmful (a sealed helper
  at least 1.9x slower, interrupted after 26 min). A read lemma ending at a tower body is innocent
  when every consumer writes against the body. No correctness gate catches a wrong-form read lemma;
  only a timing gate does (T-13). The residue is the once-payment (S-14). Note that 95 % was the
  share of time IN the family, 79 % the share removed; confusing them once set a wrong threshold.
- **Example:** In `Examples/S/S6Bad.agda` the sealed `γ` has the read lemma
  `γ-compute : γ n ≡ full n`, and three consumers that need `full′ size` transport along it and
  leave the checker to convert `full size` into `full′ size`. In `S6Good.agda` the read lemma ends
  at `full′ n`, absorbing `full≡full′` at a variable; the consumers are unchanged. Depth 18: 7.15 s
  against 0.24 s (2026-10-12).
- **Evidence:** Six lines: 939-966 s to 199 s (966,562 to 199,484 ms in place; 939 to 170 s in
  scratch), 767 s off every cold check, no consumer edited. Consumers 265.4 s to 21 ms, 159.6 s to
  20 ms, 105.8 s to 60 ms, 90.1 s to 10 ms; the two sealed lemmas then carried 94.9 + 54.6 s.

### S-7. Design the read interface of a seal: both directions, one unfolding site, price by insiders

- **Rule:** Export read and write lemmas in both directions, keep all body-inspecting code in one
  marked `unfolding` block, and price a seal by the number of definitions that must look INSIDE it,
  not by the number that name it.
- **Why:** If the specification's right-hand side is itself sealed and only one-way read lemmas are
  exported, consumers cannot prove the reverse direction. A seal and its read lemmas are one unit:
  deleting the readings leaves an unopenable seal.
- **Detect:** Consumers are "walled by the seal", or a plan proposes to unseal for one consumer.
- **Do:** Put each read or write lemma in its own `opaque unfolding X` block and keep the lemma
  itself opaque so only its type escapes. For an opaque index family, publish one unfolding equation
  per constructor as its official interface. Export a "compute law" whose type is usable without
  `unfolding`. Consumers may take the object as two reader functions and keep their own seal. When a
  new consumer must compute through the seal, give it another read lemma rather than unsealing. The
  exception is a consumer that computes by evaluation over a larger term containing the sealed name,
  such as a decision procedure applied as `decide φ tt` or a constant count proved by `refl`. No
  read lemma can feed such a computation, so name the sealed definitions in that consumer's own
  `opaque unfolding` clause, at that site only.
- **Limits:** The read lemma can itself become where the cost lands (S-15, case 3). The direction of
  a read is an interface choice; a consumer needing the reverse must ask for it. A consumer that
  projects a component of the sealed object directly (`h .fst`) stops checking when the seal lands;
  route it through the out lemma.
- **Example:** In `Examples/S/S7Bad.agda` the sealed tree of S-3 exports only `out`, and three
  consumers that must assemble `⟦ φ₀ ⟧ ρ₀` each open the seal in their own `unfolding` block. In
  `S7Good.agda` the seal exports `out` and `in′`, proved in one block at a variable environment, and
  the consumers apply `in′`. Depth 14: 1.37 s against 0.85 s (2026-10-12): three normalizations of
  the tree against two.
- **Evidence:** Five reverse cells walled, all closed by adding write lemmas. Of five modules naming
  a sealed formula, three needed no `unfolding`; the one unfolding block went 8,057 to 7,861 ms (no
  extra cost); the diagnosed site 9,833 to 1,306 ms; its 77-definition family 35.9 to 23.7 s; two
  downstream modules -60 % and -63 %; sixteen modules 267.2 to 228.4 s. A candidate with 30 namers
  and 1 insider cost only 12 ms. A compute law let a consumer use a sealed operation in 1.97 s
  without opening it. Three formula builders sealed with one out and one in lemma each: projecting
  consumers used the out lemma, assembling consumers the in lemma, and seven modules that only
  passed the satisfaction on needed no edit. One module computed a syntactic-class certificate and
  a constant count by `refl` over a large formula containing two of the builders; its first staged
  check failed with the certificate stuck on a sealed builder, and naming both in its existing
  `unfolding` clause fixed it at no measurable cost (+0.06 s, -0.02 s).

### S-8. Invoke an expensive transparent operation once, through a sealed equation upstream

- **Rule:** When several consumers invoke the same expensive transparent import, define one sealed
  equation (whose type mentions only variables) in the earliest module of the dependency chain that
  all consumers import, and let consumers read only that equation.
- **Why:** A consumer's composite of an imported transparent operation unfolds into the import's
  heavy body; a library that ships operations transparent makes every consumer a new birth site.
  Some invocations cost seconds even at variable arguments, so sealing an alias only moves that
  cost; the gain comes from paying it once.
- **Detect:** A two-line lemma costs most of its file. A consumer's profile charges time to
  definitions defined in OTHER modules (imported proof bodies re-normalized).
- **Do:** `opaque right-at-pair : b ≡ pr p q → right b ≡ q` in the shared upstream module.
  Instantiate an expensive specification lemma once, in a small sealed corollary of the shape
  consumers need. Seal terminal theorems at the definition side when consumers only need their
  types. Count the operation's own home-module sites too.
- **Limits:** The once-payment remains (S-14). Sealing at a consumer alias did nothing at one site
  (12 ms to 10 ms) because the alias was not the repeated invocation.
- **Example:** In `Examples/S/S8Bad.agda` four consumers each pay the conversion between the two
  spellings inside their own sealed alias. In `S8Good.agda` one sealed equation pays it once and the
  four consumers transport along it. Depth 18: 9.45 s against 2.53 s (2026-10-12). The good module
  still pays one conversion: that is the once-payment.
- **Evidence:** An imported invocation 25.7 s of a 33.6 s file even at variables (a sibling 64 ms);
  alias sealed 25.5 s before, 25.4 s after. One upstream equation: a module 174.7 s to 89.3 s (-48.9
  %) for +1.4 s upstream; a two-module pair 202.2 s to 118.2 s (sealing only in the later module
  would have left about 144 s). About 26 s per use against 64 ms. Terminal exports sealed: 662 s to
  153 s (imported from a predecessor project, not re-measured).

### S-9. Expose at most one layer of an iterated heavy operation in any conversion, including in types

- **Rule:** Give each layer of a stacked heavy tower its own opaque alias, so that a conversion
  unfolds at most one layer, and treat hypothesis types like terms.
- **Why:** Conversion unfolds every exposed layer and costs multiply per layer. A hypothesis type in
  a module telescope is elaborated by every clause that mentions the module.
- **Detect:** A check time doubles after widening one hypothesis.
- **Do:** `opaque suc⁴ = suc ∘ suc ∘ suc ∘ suc` with two read lemmas in an `opaque unfolding` block,
  opened only in the one block that needs the layers. Unfolding blocks work across an import
  boundary.
- **Limits:** Void where the layers were not the cost (S-15). State the rule after a profile.
- **Example:** In `Examples/S/S9Bad.agda` four transparent layers of `grow t = node t t` surround
  the spelling mismatch of A-1 at depth 14, in a module hypothesis and in the consumer's type;
  unfolding them makes 2^4 = 16 copies of the inner comparison. In `S9Good.agda` `grow` is sealed,
  so the conversion compares the stuck layers argument by argument and meets the inner comparison
  once. 2.54 s against 0.40 s (2026-10-12); above the 0.23 s of loading, the bad module pays about
  15 times what the good one pays.
- **Evidence:** One to four exposed layers in a hypothesis type: 44.2 s to 90.1 s; an 18-line
  per-layer seal restored 43.9 s.

### S-10. Use a seal as the normalization barrier instead of a stuck case split

- **Rule:** When a case split or decision seems necessary "for performance", replace it by sealing
  the definition.
- **Why:** The guard only helped because a decision by an excluded-middle parameter is stuck, which
  stopped one definition from unfolding into another. The case distinction did no work.
- **Detect:** A second branch exists only to block reduction.
- **Do:** Remove the branch and seal the definition.
- **Limits:** Do not take the stuck decision as a reason to keep classical case splits in data
  (C-23).
- **Example:** In `Examples/S/S10Bad.agda` a definition splits on a decision supplied as a module
  parameter, with the same tree in both branches, and its specification needs the same split. In
  `S10Good.agda` a seal is the barrier. 0.33 s against 0.24 s (2026-10-12); the cost of the source
  development is not reproduced small, and the example shows the two forms.
- **Evidence:** One-line opaque definition 3 s, same as the two-branch version. A seal was a faster
  barrier than a stuck guard: 3.1 s to 1.7 s.

### S-11. Keep syntax-directed recursion transparent; seal the heavy values it touches

- **Rule:** Seal the heavy values a recursion over syntax produces or consumes, not the recursion on
  syntax itself.
- **Why:** A transparent syntax walk lets consumers recover dropped certificates from outside.
- **Detect:** A design question, not a symptom.
- **Do:** Leave the walk transparent; seal built trees under an evaluator only when consumers do not
  need their structure (S-3).
- **Limits:** Qualitative.
- **Example:** In `Examples/S/S11Bad.agda` a count of atoms over the formula syntax is sealed, so a
  consumer needs two exported equations and a two-line proof to compute it on a three-atom formula.
  In `S11Good.agda` the count is transparent and the consumer proves the same fact by `refl`. 0.25 s
  against 0.24 s (2026-10-12); the difference is in lines and interface, not in time.
- **Evidence:** Dropped certificates recovered from outside in 78 lines because the walk was
  transparent.

### S-12. Know the layout mechanics of `opaque` blocks

- **Rule:** Put top-level `opaque` at column 0, give every binding in an opaque block (including
  `where` locals, in dependency order) a written type, and re-check a real consumer after every
  seal.
- **Why:** Agda never infers the type of a definition inside `opaque`
  (`MissingTypeSignatureForOpaque`: inference would leak sealed information), so an unascribed
  binding becomes an open meta and the block's metas storm the checker. An indented top-level
  `opaque` block typechecked but did not export its names (observed on Agda 2.8.0; the exact layout
  rule was not investigated). Private definitions neither reduce nor are nameable from importers.
- **Detect:** A file goes from seconds to a meta storm after removing "noise" signatures. Consumers
  fail with `ModuleDoesntExport` or `NotInScope` after a seal that checked.
- **Do:** Signatures everywhere inside the block; column-0 seals; re-export helpers consumers need;
  restore-and-recheck after editing a sealed chain.
- **Limits:** A module application placed inside an `opaque` block yields transparent definitions
  while opaque arguments stay sealed (probe). A sealed region kept its seal when its shape block
  moved into a shared parameterized module (4.73 s to 4.20-4.24 s). A probe with an `opaque` block
  indented inside `module _ where` exported its names, so the layout condition behind the
  non-exporting block is narrower than indentation alone.
- **Example:** `Examples/S/S12Bad.agda` is an expected failure: a `where` local without a type inside
  an `opaque` block. Agda 2.8.0 warns `MissingTypeSignatureForOpaque` and fails with
  `UnsolvedConstraints` and `UnsolvedMetaVariables` (exit 42, 0.24 s). `S12Good.agda` gives the
  local its type: 0.23 s (2026-10-12). At this size the omission fails fast; the meta storm of the
  evidence is not reproduced small.
- **Evidence:** One dropped signature: 2 s to more than 600 s (killed), back to 2 s when restored;
  bisected in four minutes by staged scripted edits. Moving a seal to column 0 exported all three
  names.

### S-13. Opaque definitions are generative, and `unfolding` reaches only its own block

- **Rule:** Seal a definition once, in one module, and import it; put every row that must compute
  through a seal inside the `unfolding` block.
- **Why:** Each `opaque` declaration is a distinct name: two sealed copies with identical bodies
  never convert, and no lemma connects a rebuilt copy to the original. `opaque unfolding X` affects
  only the declarations inside the block; a top-level block that does not contain the consumer rows
  has no effect; a `module` wrapper inside the block is refused (`NotAffectedByOpaque`). A module
  parameter cannot be unfolded. Each seal is bound to its own module application. A seal hides the
  body from consumers, not from the block's own body; a control showed that `opaque` does seal
  against later code in the same module.
- **Detect:** `UnequalTerms` between two probes that each sealed their own copy. A computation stays
  stuck although an unfolding block is present. Agda warns "opaque block has no effect".
- **Do:** Import the sealed name and its read lemmas as "the whole interface". When two independent
  copies must be joined, one `unfolding` clause naming both can do it.
- **Limits:** A spec whose right-hand side is sealed in the same block as the operation is opaque to
  consumers; keep the RHS names outside or inline. Sealing a family breaks definitional equations
  like `F i a b ≡ Fᵢ a b`. Re-deriving lemmas inside a conversion-critical sealed chain changes
  definitional behaviour.
- **Example:** `Examples/S/S13Bad.agda` is an expected failure: two sealed copies with the same body,
  compared by `refl`, fail with `UnequalTerms` (`copy₁ != copy₂ of type Tree`, exit 42).
  `S13Good.agda` reuses one sealed name, and joins the two copies inside one block that unfolds
  both: 0.23 s (2026-10-12).
- **Evidence:** One `unfolding` clause joining two sealed copies: heap-safe at 1.53 s and 420 MB
  (unfolding them separately had been an 8 GB event). Rows moved inside the block: a counter
  normalized to 4,447 in 2.0 s / 523 MB. Re-derived projections inside a sealed chain: more than 15
  min against about 1 s.

### S-14. Sealing buys the repeats, never the once: recognize a payable floor

- **Rule:** Expect a seal to remove only repeated normalization by consumers; when the expensive
  work happens once (in the definition, or relating a tower stage to its body once), price it as a
  floor or change the interface so the object is not built.
- **Why:** The seal's own elaboration still pays the once-payment. A tower's computation rule must
  relate a stage to its body at least once. Decodes at a concrete carrier are the content itself.
- **Detect:** After every cure, one or two named definitions still dominate while consumers of the
  sealed result pay 10-15 ms per site. A seal leaves the module's time unchanged.
- **Do:** Bound the ceiling with a gut test (Q-6). If no repeat is left, stop. The measured removals
  are deletion (M-14), a generic frame instead of concrete content (M-13), or a different
  mathematical shape (build a fiber at a variable rather than at a transparent built order).
- **Limits:** A definition that downstream code destructures cannot be postulated, so its cost stays
  inside the floor. Moving once-paid cost elsewhere regressed (seal +1.61 s, shared frames +17.23 s,
  alias +3.29 s). The repeats a seal buys can disappear for another reason: a seal whose repeats
  came only from a spelling mismatch stopped paying once the mismatch was removed (S-16).
- **Example:** In `Examples/S/S14Bad.agda` a sealed equation is proved by `refl` at depth 18 and is
  used once. In `S14Good.agda` the fact is obtained from the lemma at a variable depth, with no seal.
  2.52 s against 0.23 s (2026-10-12). The sealed bad module costs what the unsealed `A1Bad` costs
  (2.50 s): the seal bought nothing, and changing how the fact is obtained removed the cost.
- **Evidence:** A seal plateau at 199 s (14x a benchmark) after 939 s; the floor 149.5 s, later 78.8
  s (155.8 s before a rebuild). Gutting the once-pair took a module 238.6 s to 42.9 s. Seal neutral
  202.7 against 201.9 s. Sealing a built order type changed nothing (20.23 s, "no effect" warning),
  while building the fiber at a variable gave 19.27 s to 1.31 s. Sealing a heavy tail made an
  out-of-memory file fit 8 GB but take about 28 min cold (was about 10).

### S-15. Know what sealing cannot fix, and diagnose before you seal

- **Rule:** Before adding a seal, confirm with a per-definition profile that consumers pay to walk a
  transparent body; for every other mechanism, use the matching cure.
- **Why:** A seal stops unfolding of ONE name. It does not help when:
  1. the cost is the definition's own elaboration (change the construction, C-21);
  2. the heavy object sits in a TYPE, such as a telescope component or a field (change the
     statement, C-10, R-1, A-8);
  3. the read lemma the seal requires performs the same expensive conversion (remove the conversion,
     C-2);
  4. the cost is a `with` abstraction (E-2, E-4), unless the seal covers the whole goal
     (`E2Sealed`);
  5. a transport computes on a heavy TYPE (P-7);
  6. a dependent path forces the normal form (P-8);
  7. a proof argument is elaborated twice (C-5) or a computed witness is destructured (C-11);
  8. a construction is built inside the lemma, so the seal cuts time but not memory (keep the value
     slot a variable, C-9);
  9. the heavy operator is part of an obligation's type applied to a deep term (M-3);
  10. a module application re-elaborates the sealed object wholesale (M-8);
  11. the sealed name is the invoked lemma rather than the operation whose argument is normalized:
      invoking a sealed lemma still normalizes its argument's presentation.
- **Detect:** A seal is applied and nothing moves, or the sign of the change flips between runs.
- **Do:** Profile first (Q-1). Measure an unsealed control before you keep a seal, and again after
  a structural change in its cone (S-16). When a seal does not move a wall, stop sealing and bisect
  (Q-7). Seals are cheap to add later (one landed in 18 lines, 14 of them comments).
- **Limits:** Seals that are not load-bearing are harmless for time but hide the real cause. Sealing
  shared upstream code can make a ratio metric worse (Q-18).
- **Example:** Case 11. In `Examples/S/S15Bad.agda` a sealed lemma with domain `P (full′ size)` is
  applied to an argument of type `P (full size)`; the seal does not stop the conversion of the
  argument's type. In `S15Good.agda` the lemma is not sealed and the argument is transported along
  `full≡full′`. Depth 18: 2.51 s against 0.24 s (2026-10-12). `S14Bad` shows case 1 in the same
  way.
- **Evidence:** Case 1: 247.60 s sealed against 254.22-270.53 s unsealed (inside a 6.4 % spread); a
  level alias in a one-use `where` 481.28 against 482.20 s. Case 2: 83 ms of an 8,236 ms term. Case
  3: the profiler charged 462,830 ms (99.25 %) to the read lemma the seal required. Case 4: six
  walls at about 312 s with the seal; projections 3 s. Case 6: seals gave 2.4x, `J` cured it. Case
  8: 229.22 s to 63.74 s, but RSS stayed 1.53 GB and the run was still killed at 2 GB; as a variable
  4.86 s at 878 MB. Case 10: a sealed formula still walled at 2.3 GB in 48 s. Case 11: 52.9 s to
  53.2 s; 28.8 s to 28.2 s. Removing every seal from a probe left it green (1.62-1.67 s against 1.73
  s). Twelve seals in one module bought the worst rate in its set. Sealing two inputs of a 199 s
  term: 202.45 s to 178.45 s; a path spelling was the cure (P-3). A seal transplanted to a new site:
  x8 against x11 at the original.

### S-16. Re-evaluate seals after a structural change, and remove one that no longer pays

- **Rule:** After a change that may remove the mechanism a seal works against (one spelling for a
  shared relation, a moved definition, a new seal on a neighbouring formula), measure each affected
  seal again against an unsealed arm, and remove a seal that measures flat.
- **Why:** A seal buys only the repeated normalization that consumers would otherwise perform
  (S-14). If the repeats came from a spelling mismatch (C-1), unifying the spelling removes them,
  and the seal then costs only its read interface, its `unfolding` block and their explanation. A
  seal that prevents the evaluation of a built formula inside one statement (C-15) keeps paying
  whatever the spelling.
- **Detect:** A structural change lands in the import cone of a seal whose justification was
  measured on the old tree.
- **Do:** On a staged copy, make the sealed definition transparent and leave its read lemmas in
  their `opaque` block under an `unfolding` clause that names a dummy opaque constant, so that only
  the seal changes. Measure the producer and every consumer in paired A, B, B, A runs (Q-11) and
  judge each module against max(0.5 s, 5 %) (Q-10). Keep the seal if any consumer pays beyond that
  floor; otherwise remove it and re-measure on the landed source. After adding several seals in
  sequence, re-check each earlier one with the later ones in place.
- **Limits:** A removal can leave a consistent cost below the floor: one consumer moved by +0.10 s
  (+3.7 %) in both run orders. Whether to keep every consistent sign is a judgment; keep the sealed
  version so that the removal stays a one-file revert. Re-checking can also confirm a seal: two
  earlier seals still paid after a later seal on a neighbouring formula.
- **Example:** In `Examples/S/S16Bad.agda` a seal and its read lemma remain although every consumer
  already states its fact at the body's own spelling, `full size`; `S16Good.agda` removes the seal,
  and each conversion unfolds `big` once and then matches syntactically. 0.24 s against 0.25 s
  (2026-10-12): flat, so by this rule the seal goes. Compare `S1Bad`, where the consumers need the
  other spelling and the seal pays.
- **Evidence:** After 56 per-module applications of a satisfaction relation were replaced by one
  shared spelling, one of four formula seals measured 18.22 s sealed against 18.25 s unsealed over
  seven modules (18.22 s against 18.31 s on the landed source) and was removed. On the earlier tree
  the same seal had taken its worst consumer from 38.5 s to 10.9 s. The other three still prevented
  4.8 s, 4.8 s and 10.7 s of evaluation inside single statements and stayed. In the next round,
  removing each of the first two of three new seals on the final tree cost +2.71 s and +3.53 s, so
  both stayed.

---

## Part 4. Case analysis, `with`, eliminators, helpers and truncation

The rules of this part concern the places where Agda abstracts, infers or splits: `with`, inline
branches, pattern-matching clauses and truncation eliminators. Most of their examples reuse the
engines of the earlier parts: the family `Fam` of A-6, which computes a product with one factor per
leaf of a tree, the two tree spellings of `Examples/Common/Tree.agda`, and the well-founded function
of S-5. One mechanism recurs: in Agda 2.8.0 the generalization step of `with` normalizes the goal,
whether or not the goal mentions the scrutinee, so a goal that names `Fam (full n)` costs what its
normal form costs. The times of this part are medians of two order-reversed runs
(`run.sh --repeat 2 E`), with spreads of at most 9.8 %.

### E-1. Give every branch of a case split or eliminator a name and a written type

- **Rule:** Write each branch of a case split, `Sum.rec`, `PT.rec`, `PT.map` or custom eliminator as
  a top-level or `where` function with its conclusion type written out, and pass it to the
  eliminator by name.
- **Why:** An inline branch (extended lambda, pattern lambda, nested eliminator) has its type
  inferred against the whole target. When the target contains a heavy term, inference re-elaborates
  the machinery once per constraint, and two such branches interact. An unsolved branch type is a
  meta over an evaluator. Predicates such as "is an ordinal" or membership are definitions, not
  constructors, so a guessed goal can be unfolded for a long time (`IsOrd _A =?= IsOrd (fst κ)`
  cannot be inverted).
- **Detect:** Each branch alone checks in milliseconds; together they wall. A probe with inline
  branches runs minutes; a nested `Sum.rec` merge runs past 600 s at low memory (a time blow-up, not
  a heap event).
- **Do:**

  ```agda
  -- slow: the branch types are inferred against the whole goal
  f x with tri a b
  ... | lt p = …
  -- fast: named branches with written conclusion types
  f x = Tri-elim (tri a b) caseLt caseEq caseGt
    where caseLt : a < b → x ∈ S a
          caseLt p = …
  ```
  Name eliminator motives as predicates. Read deep nested existentials through a named Σ helper
  rather than a hand-written Σ (writing the Σ out puts the inner description into normal form). A
  local `go` with an explicit result type on an explicit sum is the standard shape.
- **Limits:** Written branch types do not remove CONTENT cost: the heaviest typed branches still
  cost 6-7 s in decode-heavy probes, and a restructured module with every branch typed still
  cold-checked in 14:50 when it carried heavy union conversions (the instantiation floor, S-14).
  Explicit `PT.rec` motives on consumer-side destructures were slightly slower (59.2-59.8 s against
  57.4 s): writing types cures unsolved metas, it is not a general speedup. Writing a type that is a
  second spelling hurts (C-7, I-7). Pinning implicits was not required at one site. A "textbook"
  seal applied first was not the cure (one rewrite and three wall events). In the example, inline
  branches passed to a non-dependent eliminator at a goal that the context fixes cost nothing, so
  the long inference of the evidence is not reproduced small.
- **Example:** Depth 16, 2026-10-12:
  - `Examples/E/E1Bad.agda` splits on a decision `dec (full size)` with `with` and inline branches,
    at the goal `G (dec (full size)) (full size)`: 7.03 s and 1,943 MB.
  - `E1Good.agda` writes each branch as a named function with its conclusion type and passes both to
    `Sum.elim` with its motive written out: 0.41 s and 190 MB.

  The bad form pays the with-abstraction of E-2, which normalizes the goal and the tree inside it.
  `E1Inferred.agda` passes inline branches to `Sum.elim` and leaves the motive to inference; it is
  an expected failure (`UnsolvedMetaVariables`, exit 42, 0.41 s). `E1Inline.agda` passes inline
  branches to the non-dependent `Sum.rec` at a goal fixed by the context: 0.41 s.
- **Evidence:** A trichotomy split concluding in a membership proposition: 693 s and 13 GB to 2 s
  (45x). Two inline lambdas at an eliminator: more than 595 s to 12-27 ms (29 lines, at least
  22,000x). Six 180 s timeouts in one module, one cause; probe pair 1.8 s against more than 180 s;
  the fixed module 9.5 s for 1,347 lines. More than 3 min inferred against 2 s written; about 340 s
  to 2.07 s cold. Nested `Sum.rec` more than 600 s against 0.94 s for a typed `go`. A witness
  composed inline under a pattern lambda: more than 90 s at 7.7 GB, immediate when stated alone. A
  split into an evaluator 300 s against 3.46 s. A predecessor project kept 53 % of its lines in
  `where` blocks with per-branch helpers.

### E-2. Do not `with`-abstract over a heavy goal; pass the decision as an argument

- **Rule:** Avoid `with` when the goal mentions heavy terms; compute the decision as a value of a
  sum type and pass it to a helper that pattern-matches on it.
- **Why:** The generalization step of `with` normalizes the scrutinee AND the goal and argument
  types so it can abstract every occurrence (Agda manual), so its cost scales with the goal. When
  the goal mentions a function defined by cases on the same decision, the abstraction unfolds that
  function. A seal stops conversion walks but not with-abstraction.
- **Detect:** Functions defined with `with dec x | dec y` exhaust 4 or 8 GB within minutes. In Agda
  2.8.0 a `with` on any expression whose type is a presentation-typed member type hung, down to
  `test a x with x`.
- **Do:**

  ```agda
  thm a b = go (decide a b)
    where
    go : (A ⊎ B) → Res
    go (inl p) = …
    go (inr q) = …
  ```
  Or use `Sum.rec`, or take the function as a hypothesis. Never put `with` inside nested `where`
  closures; hoist sub-proofs under a split pattern into named top-level helpers.
- **Limits:** Measured per site; it does not transfer as a general claim about decision procedures.
  A `with` on a VARIABLE is cheap only when the goal is light: in the example the goal is normalized
  whether or not it mentions the scrutinee, so a `with` on a variable at the heavy goal still pays
  most of the cost. A seal that leaves the heavy term visible in the goal does not stop the
  abstraction; sealing the goal as one opaque name does (both in the example).
- **Example:** Depth 16, 2026-10-12:
  - `Examples/E/E2Bad.agda` splits with `with dec (full size)` at the goal `Fam (full size)`, which
    does not mention the decision: 9.91 s and 2,622 MB.
  - `E2Good.agda` passes the decision to a helper `go : Bool → Fam (full size)`: 0.57 s and 213 MB.
  - `E2Variable.agda` splits with `with b` on a variable `b : Bool` at the same goal: 6.04 s
    and 932 MB.
  - `E2Sealed.agda` is the bad form with the goal sealed as an opaque `Goal`: 0.86 s and 352 MB.

  Single runs of the bad pair: depth 14 2.72 s against 0.54 s; depth 18 43.5 s at 7.3 GB, near the
  heap cap.
- **Evidence:** `with` over two excluded-middle decisions: four walls at 8 GB (2:34-2:38) against
  1.55 s as clauses. Three walls (246-259 s) against 2 s with a helper. Three walls at 4 GB (63-67
  s) against 3.5 s at 769 MB. Twelve `with`s over an opaque tower killed at 1.91 GB (2 GB cap)
  against 2.17 s at 366 MB with projection helpers. Two `with`s in nested `where`: exit 251 at 56.29
  s / 2,436 MB against green at 707 MB. A `with` on a member-typed variable hung against 2.3 s for
  the same shape at the plain carrier. One two-way split more than 300 s against 2.4 s.
  A `with` on an excluded-middle decision in a classical lemma cost 22 s; a local function matching
  on the `Dec` value cost under 0.1 s. In a lemma inside a nest of thirteen parameterized modules,
  one such `with` with a nested `where … with` ran past 600 s; the same proof through a top-level
  `Dec` eliminator checked in 2 s, and the whole 330-line module in 7.7 s.

### E-3. Never case on a transparent search result

- **Rule:** Do not use `with` or a case split on the result of a transparent well-founded or
  least-witness search; seal it, or case on a variable with an equation.
- **Why:** The `with` abstracts the scrutinee out of the goal and each branch goal elaborates the
  transparent search again.
- **Detect:** A case split on a search result with a trivial body does not terminate, with RSS
  climbing through several GB, at an abstract carrier too.
- **Do:** Three measured cures: (1) a named helper with a written codomain that cases on its
  variable parameter and carries the equation, `go (search x .fst) refl`; (2) seal the consumer
  alias of the search and read it through a spec lemma, after which even `with` on the sealed key
  checks; (3) eliminate the truncated search into a proposition-valued goal and never case on it.
- **Limits:** Other shapes once recorded as walls (a concrete fiber, a telescope over a concrete
  presentation) did not reproduce once implicits were pinned (0.84-1.85 s). In the example the time
  grows with the search but the memory stays flat, so the climbing RSS of the evidence is not
  reproduced small.
- **Example:** In `Examples/E/E3Bad.agda` a definition splits with `with f size` on the result of
  the transparent well-founded function of S-5, at the goal `P (f size)`; its branches are trivial.
  In `E3Good.agda` a named helper `go : (t : Tree) → f size ≡ t → P (f size)` cases on its variable
  and is applied to `f size` and `refl` (cure 1). Size 12: 10.41 s against 0.42 s (2026-10-12). At
  size 8 the pair took 0.74 s against 0.42 s (single runs).
- **Evidence:** Aborted at 60-150 s with RSS 6.4 to 10.5 GB; cures 0.91 s (307 MB), 0.93 s and 0.96
  s; whole probe 2.11 s at 420 MB. Sealing a search alias took a module from a 5-minute hang to 2.5
  s. A trichotomy over a transparent order ran over 25 min.

### E-4. Take record and Σ components by projection, not by `with` or `let` patterns

- **Rule:** Read components of a returned pair or record with `fst`, `fst (snd p)` or named
  accessors at use sites, and write pair-valued recursion results with explicit projections.
- **Why:** `with f … | (m , pm , _)` generalizes the goal over the scrutinee and rebuilds the clause
  telescope; the rebuilt telescope, not the scrutinee, explodes. A `let (a , b) = g x in …` form
  made definitional-equality checks in retraction proofs not terminate. A seal that leaves the heavy
  term visible in the goal does not help; only sealing the whole goal stops the normalization (E-2,
  `E2Sealed`).
- **Detect:** Repeated 8 GB exhaustions on a destructuring `with`.
- **Do:** Projections and projection-driven helpers, so goal types stay definitional and proofs can
  be direct path lambdas.
- **Limits:** The mechanism is from the manual; cures measured at two sites. Agda translates a `let`
  pattern on a record type into projections, so a plain `let` destructuring costs what projections
  cost (example); the `let` trouble of the evidence appeared in definitional-equality checks and is
  not reproduced small.
- **Example:** In `Examples/E/E4Bad.agda` the pair `g (full size)`, of type
  `Fam (full size) × Fam (full size)`, is destructured with `with g (full size)` and the pattern
  `(a , b)`; `E4Good.agda` reads `fst (g (full size))`. Depth 16: 8.33 s and 2,418 MB against
  0.34 s and 189 MB (2026-10-12).
  `E4Let.agda` destructures with `let (a , b) = g (full size) in a`: 0.34 s.
- **Evidence:** Six 8 GB exhaustions at 305-315 s each (about 31 min of budget) to 3 s; the seal
  alone inert.

### E-5. Split on a numeral index with the library eliminator when the type computes on it

- **Rule:** When a later argument's type computes on a natural-number index (for example through a
  HIT-valued numeral `# k`), split with `ℕ.elim` and an explicit motive, not with pattern-matching
  clauses.
- **Why:** In the `suc m` clause the goal mentions `# (suc m)`, which reduces to `suc (# m)` and
  into nested union structure; clause-wise elaboration and coverage then normalize it (mechanism
  inferred).
- **Detect:** Two clauses that are each green alone exhaust the heap as soon as a two-line
  dispatcher `f zero = …; f (suc m) = …` combines them.
- **Do:**

  ```agda
  f = ℕ.elim {A = λ k → … # k …} zero-clause (λ m _ → suc-clause m)
  ```
  Try this before bisecting the mathematics.
- **Limits:** Measured for one index type and one value type. A fourteen-fold unfold written as
  numeral splits elsewhere did not wall.
- **Example:** `Examples/E/E5Bad.agda` splits `f : (k : ℕ) (x : Pres (# k)) → Q k x` into two
  clauses over the HIT numerals of `Examples/Common/Hierarchy.agda`; `E5Good.agda` defines it by
  `ℕ.elim` with an explicit motive. 0.65 s against 0.64 s (2026-10-12): not reproduced small. With
  hypotheses as clause bodies, the `suc m` clause unfolds `# (suc m)` by one step at a variable; the
  wall of the evidence came with real clause bodies about numerals (inferred).
- **Evidence:** Five one-variable controls: zero clause alone 1.51 s; full imports 1.70 s; both
  clauses without a split 1.73 s; plus a dispatcher: 8 GB exhausted at 373.93 s (382.95 s on another
  machine); clauses inlined into the split 406.01 s; the eliminator 1.64 s (0.69 s on another run,
  factor about 500). Four earlier runs died at 160-400 s; three proof routes all walled because the
  split was the cost; a carried-forward diagnosis wrongly blamed concrete numerals.

### E-6. Keep clause grids small and their codomains cheap

- **Rule:** Compute one side of a two-indexed case analysis from a tag instead of matching both,
  dispatch on a small inductive view into a cheap codomain and map to the heavy goal once, and fold
  an n-way disjunction over ℕ with no truncation nested deeper than one.
- **Why:** A coverage grid whose every clause carries a huge goal type pays a fixed per-clause cost
  regardless of the body.
- **Detect:** Many-way case analyses dominate a module.
- **Do:** Dispatch with explicit arguments (never `with`).
- **Limits:** The grid-dispatcher timing was inherited from an earlier project. The fold over ℕ was
  a lines result (188 against 354 lines), not seconds. A per-clause cost paid regardless of the body
  is not reproduced small: a 36-clause grid whose bodies already have the codomain's spelling cost
  nothing at `Fam (full 16)` (0.34 s, a trial not kept). The example's per-clause cost is a
  conversion in each clause.
- **Example:** In `Examples/E/E6Bad.agda` a grid `Six → Six → P (full size)` has 36 clauses, each
  returning a value stated at `P (full′ size)`, so each clause pays a conversion against the heavy
  codomain. `E6Good.agda` dispatches the 36 cases into a two-constructor view with a cheap codomain
  and maps the view to the heavy goal with a two-clause function. Depth 14: 5.79 s against 0.56 s
  (2026-10-12): 36 conversions against two.
- **Evidence:** 96 to 12, 144 to 12, 150-200 to 21 cases; 132 off-diagonal cases never written. Grid
  dispatcher 486 s to 120 s (imported).

### E-7. Pattern-matching definitions are generative; do not expect two copies to convert

- **Rule:** Do not rely on a function converting with an identical pattern lambda or with a
  library's `where`-bound twin; split the index into constructors so both sides reduce.
- **Why:** Two definitions with the same clauses are different terms and do not reduce at a
  variable. A `where` helper cannot be referenced from outside, and untyped `where` names can
  mis-solve metas against Σ splits.
- **Detect:** `refl` between a function and its identical case lambda fails (fast).
- **Do:** Split to constructors; ask the library to export needed helpers at top level; give `where`
  helpers types; hoist a `where` under a split pattern to a named top-level helper.
- **Limits:** Correctness rather than time: the failures were fast (1.45-1.48 s, 280 MB).
- **Example:** `Examples/E/E7Bad.agda` is an expected failure: `swap`, defined by clauses, and
  `swap′`, the identical pattern lambda, compared by `refl` at a variable, fail with `UnequalTerms`
  (exit 42, 0.26 s). `E7Good.agda` splits the argument into constructors and proves the same
  equation by two `refl` clauses: 0.24 s (2026-10-12).
- **Evidence:** The fast failures in Limits (1.45-1.48 s, 280 MB).

### E-8. Name the payload type of every truncation eliminator

- **Rule:** Write the payload type of `PT.rec` or `PT.map` explicitly, or make the branch a named
  helper with that type.
- **Why:** Left to inference, the payload is a metavariable for a large semantic type that is not
  yet determined, and the unifier keeps normalizing under it.
- **Detect:** Two lines of truncation elimination take minutes; a module that was 3.2 s passes 600
  s.
- **Do:** `PT.rec isPropGoal (λ (x : Payload) → …)`. Write out environments the elaborator cannot
  infer (naming one environment removed six unsolved metas).
- **Limits:** See E-1 on writing types that are second spellings. When the eliminated truncation and
  the goal are known, Agda reads the payload type off the truncation's type and solves nothing
  against a large term (inferred), so the example shows no cost.
- **Example:** `Examples/E/E8Bad.agda` eliminates `∥ Fam (full size) ∥₁` with `PT.rec` and an
  unannotated lambda; `E8Good.agda` passes a named helper with the payload type written. Depth 16:
  0.53 s against 0.54 s (2026-10-12): not reproduced small.
- **Evidence:** More than 140 s (killed) against 2.1 s for the same two lines; more than 2 min
  against 2 s.
  In a deep nest of parameterized modules, six nested `rec₁ squash₁` eliminations over an
  existential with a large matrix took 114 s; the same proof with a named goal and one named helper
  for the innermost case took 0.1 s (module total 120 s to 4.5 s). Inline pattern-lambda branches
  under inferred `squash₁` motives cost 29 s, 26 s and 19 s in three other definitions of the same
  nest; named goals and typed helpers brought each module under 8 s.

### E-9. Structure truncated eliminations: untruncated control first, one level, no double truncation

- **Rule:** Write the untruncated (data) version first and keep it as a control, eliminate at most
  one level of truncation per step, and consume library hProp connectives at their carrier instead
  of wrapping another `PT.rec`.
- **Why:** The eliminators themselves are not expensive; they force normalization of the step terms
  and re-elaborate nested motives and branch types. Library connectives such as `⟨ P ⊔ Q ⟩` are
  already `∥ … ⊎ … ∥₁`, so another `PT.rec` double-truncates. A named hProp whose body is out of
  scope (or opaque) is not definitionally the truncation it denotes.
- **Detect:** A truncated proof walls while the same mathematics under an untruncated hypothesis
  takes seconds.
- **Do:** Keep steps as hypotheses or top-level lemmas at variables. Apply the function, `rec` once
  at the plain-sum level, or project the pair. Name a compound hProp (`RHS : hProp ℓ`) and pass `snd
  RHS` to `PT.rec`. When a truncated existence must be eliminated into a SET, use `rec→Set` with a
  weakly constant (`2-Constant`) map; check `isSet` of the motive before concluding a new principle
  is needed.
- **Limits:** Nesting is not the cost by itself: a sibling file nesting the same two eliminators
  with the step as a hypothesis took 2 s. Look at what the eliminator forces. An eliminator with
  `PT.rec (snd _)` left unsolved metas under `opaque`.
- **Example:** `Examples/E/E9Bad.agda` eliminates a doubly truncated disjunction `∥ ∥ A ⊎ B ∥₁ ∥₁`
  with nested `PT.rec`s; `E9Good.agda` writes the untruncated control `Sum.rec f g` first and
  eliminates one level with it. 0.50 s against 0.52 s (2026-10-12). The pair shows the structure; as
  the Limits say, nesting with hypotheses as steps costs nothing, so the cost is not reproduced
  small.
- **Evidence:** A nested `PT.map` inside `PT.rec` interrupted at 400 s (another shape more than 600
  s) against 2 s untruncated (200x); a four-band assembly 1.711 s. Three ~10 s checks lost to double
  truncation.

### E-10. Predict cost from inductions times truncation eliminations, not from term size

- **Rule:** Estimate a proof's cost by counting inductions and truncation eliminations, and absorb
  truncated memberships into proposition-valued goals where every consumer goal is a proposition.
- **Why:** A large graph carried as data costs almost nothing; uniqueness and elimination proofs
  carry the time. A truncated membership forced into a data-valued goal is expensive or impossible.
- **Detect:** A file's time sits in a few lines of uniqueness or holds proofs, not in the large
  structure.
- **Do:** Use a least-witness pattern to eliminate into propositions; restate bounds in truncated
  form when every consumer goal is a proposition.
- **Limits:** When the consumer's goal is data (a function), truncation does not help and the wall
  returns; measure whether the goal really is data before building an untruncation.
- **Example:** No pair; the rule is a counting heuristic. The examples show its data half: `A1Good`
  applies a lemma to a tree with 2^20 leaves in 0.23 s, and in `E12Bad` one elimination clause
  carries the whole cost of its module.
- **Evidence:** A recursion carrying about 8,830 constructor nodes: 1.34 s against 1.33 s without
  it; the shipped instance's 12.7 s was 25 lines of uniqueness proofs. 60 % of a 21.7 s probe sat in
  two truncation branches.

### E-11. A packed Σ tuple under truncation binders walls when a real first factor meets another real component

- **Rule:** When packing a tuple into a truncated Σ under `PT.rec` binders walls, locate the wall
  with a hole grid and reshape the obligation so the expensive reading is the only packed factor.
- **Why:** Measured at two sites as a law: the wall happens if and only if the Σ's FIRST factor is a
  real term and at least one further component is real. Inferred mechanism: the final conversion of
  the complete tuple against the truncated Σ forces the HIT membership structure once per real
  component.
- **Detect:** Every cell walls except the one where a specific slot is a hole.
- **Do:** Reorder so a cheap component comes first, give the first factor a definitionally cheaper
  alias, or drop it (all three untested). Reshaping the obligation was measured.
- **Limits:** Same-type restructures (innermost `PT.rec` plus `∣_∣₁` instead of `PT.map`, witness by
  projections) also walled. A green can be vacuous when `squash₁` meets a motive that unfolds to a
  truncation: add non-vacuity controls (Q-21). Changing the obligation's type is a design decision,
  not a cure.
- **Example:** No pair; not reproduced small. The law was measured on obligations over HIT
  membership structures, and its mechanism is inferred; building such an obligation on the HIT
  engine (`Examples/Common/Hierarchy.agda`) and its hole grid is left open.
- **Evidence:** Full term: 1,800 s cap at 4.64 GB (under `-M4g`); first factor holed 215 s; only the
  first factor real 112 s (floor 110.5 s); any pair walled. Reshaped obligation 210.63 s at 1.87 GB.

### E-12. Do not make a huge normal form the type of an eliminated truncation

- **Rule:** Change the statement so that a large normal form never becomes the type of a truncation
  that must be eliminated.
- **Why:** The scaffolding of `PT.rec` that types the pattern forces the weak head normal form of
  the eliminated type.
- **Detect:** A body is killed every time; RSS plateaus; hoisting the motive, type synonyms and
  splitting lambdas do not move it.
- **Do:** Restate so the antecedent is a variable or a sealed name.
- **Limits:** The true cost was unknown because a machine watchdog killed every run at about 20 s
  (H-15). In the example the forcing comes from a clause that matches `∣ x ∣₁`, not from applying
  the library's `PT.rec`. Only a payload whose weak head normal form is expensive costs: a payload
  `Fam (full 16)`, whose weak head normal form is one product, cost nothing under either form
  (trials, not kept).
- **Example:** In `Examples/E/E12Bad.agda` a function on `∥ Ante ∥₁` is defined by the two clauses
  of the truncation, where `Ante = Even (leaves (full size))` is the parity of the leaf count, a
  unary number, so its weak head normal form needs the whole count. `E12Good.agda` seals `Ante`.
  Depth 18: 5.19 s and 380 MB against 0.53 s and 209 MB (2026-10-12); at depth 16 the pair took
  1.63 s against 0.50 s (single runs). `E12Rec.agda` eliminates the same transparent `Ante` with
  `PT.rec`: 0.53 s.
- **Evidence:** Floor 3.18 s; each synonym 3.2-4.2 s; signature with the body holed 3.44 s; the body
  with the elimination clause holed still killed at 16.6 s.

### E-13. Eliminate a truncation once, in the supplier, when the conclusion ignores the witness

- **Rule:** When many consumers would each eliminate the same truncation before using a field, give
  the field the truncated hypothesis directly so the truncation is eliminated once.
- **Why:** The conclusion is a proposition that does not mention the witness, so the change is
  correctness-neutral and saves an elimination per consumer.
- **Detect:** A planned cure needs a `PT.rec` at many consumer sites.
- **Do:** Field type `∥ Σ[ n ∈ ℕ ] (x ≡ # n) ∥₁`.
- **Limits:** Only when the conclusion is a proposition independent of the witness. A lines lever,
  not measured in seconds. Note A-8: adding such a conjunct to many telescope TYPES raised
  deserialization time.
- **Example:** In `Examples/E/E13Bad.agda` the supplier's hypothesis takes the untruncated witness,
  and six consumers each eliminate the truncation with `PT.rec`; in `E13Good.agda` the hypothesis
  takes the truncation and each consumer is the hypothesis itself. 0.54 s against 0.53 s
  (2026-10-12): a lines lever (six eliminations against none), not a time lever at this size.
- **Evidence:** Eleven consumer sites became one-token edits, about 22 lines saved.

### E-14. Measure the whole file when choosing between parts-input and bundled-input signatures

- **Rule:** Choose between a signature that takes destructured parts and one that takes a truncated
  bundle by measuring the whole file with all its callers.
- **Why:** With several consumers, each consumer-side destructuring re-elaborates the bounded
  semantics at its own concrete indices; moved truncation recursion is re-elaborated per caller.
- **Detect:** A shape is fastest in isolation but the file gets slower.
- **Do:** Keep the bundled (truncated-input) form when there are several consumers; use parts input
  at single-caller sites.
- **Limits:** Measured at sites with two and four callers.
- **Example:** In `Examples/E/E14Bad.agda` a lemma takes the index and the equation as parts, and
  four callers at concrete trees destructure a truncated bundle before the call; in `E14Good.agda`
  the lemma takes the bundle and eliminates it once. 0.53 s against 0.53 s (2026-10-12): not
  reproduced small. The pair shows the two signatures; the bounded semantics that made each
  destructuring expensive in the evidence is absent.
- **Evidence:** The whole-file effect was negative and the change was reverted.

---

## Part 5. Implicit arguments, metavariables and universe levels

These rules concern what the unifier must solve. Their examples use the engine of A-3 (a
constructor-headed function inverted against a concrete term), the evaluator of
`Examples/Common/Formula.agda` and the family `Fam` of A-6. Several bad forms are expected failures:
the metavariable is never solved, and Agda says so quickly. Where the unifier can make progress, by
inverting a constructor-headed function or by solving the implicit arguments of a library
combinator, it normalizes, and its cost grows much faster than the term. The times of this part are
medians of two order-reversed runs (`run.sh --repeat 2 I`), with spreads of at most 7.7 %.

### I-1. Pass implicit indices explicitly when a lemma meets a large concrete argument

- **Rule:** Give implicit arguments explicitly whenever the unifier would have to solve them against
  a large concrete term or through a defined function, a projection, or an evaluator head.
- **Why:** A left metavariable makes the unifier normalize the huge instance under a type-level
  FUNCTION head, which is not invertible (A-3). A syntax index is a huge argument even when the tree
  is small, once it sits under an evaluator.
- **Detect:** An innocent application exhausts the heap. Unsolved metas whose fate depends on clause
  order. Constraints blocked under `⟦_⟧` or under a membership predicate.
- **Do:** `{φ = ψ₄}`, `{A = α}`, `{n = suc n}`. Write injections directly instead of via
  implicit-argument helpers. Discriminate tags with helpers whose numeral indices are explicit data
  (`#-inj′ {zero} {suc zero}`). Pass explicit trees at every mirror or respect call site (a path at
  the evaluator level determines no tree). Enumerate over real constructors, not derived aliases.
  Give endpoints of transports for truncated Σ types explicitly. Mark each such spelling with a
  one-line `-- perf:` comment (T-15).
- **Limits:** It does not always help: one repair cured a wall and the next step (a `cong₂` and path
  over an eight-fold copy of a table) still ran 20 min 1 s at 9.40 GB with the index and 9.14 GB
  without. A prophylactic application that never meets a wall proves nothing. Some of these are
  correctness failures (unsolved metas) rather than slowness. Explicit indices cost lines (186
  against 90 estimated). Implicits of a lemma reached through an unfolded Σ instead of the named
  structure cannot be inverted. An evaluator whose clauses are headed by type constructors is
  inverted, at a cost that grows about 4x per level of the tree (example); one whose atom clause is
  headed by a variable environment is not inverted, and the constraint blocks at once.
- **Example:** Depth 11, 2026-10-12:
  - In `Examples/I/I1Bad.agda` the lemma `{φ : Form} → ⟦ φ ⟧₀ → B` is applied, with its index left
    implicit, to an argument of type `Spec₀ size`, a second spelling of `⟦ conj size ⟧₀`. The
    evaluator `⟦_⟧₀` (that of `Formula.agda` at a fixed atom family) is constructor-headed, so the
    unifier inverts it against the normal form of `Spec₀ size`: 5.51 s and 1,220 MB.
  - In `I1Good.agda` the argument is stated at `⟦ conj size ⟧₀` and the index is passed explicitly:
    0.26 s and 174 MB.
  - `I1Blocked.agda` is an expected failure with `Formula.agda`'s own evaluator at a variable
    environment: the constraint is blocked on the index (`UnsolvedConstraints`, exit 42, 0.24 s).

  Single runs of the bad form: 1.77 s at depth 10, 20.59 s and 4.5 GB at depth 12; at depth 14 it
  exhausted the 8 GB heap after 125 s (not re-run, H-6).
- **Evidence:** An absurd clause with implicits left: 252 s and unsolved metas, against a 3.5 s
  module. An introduction helper 84.7 s to 1.2 s. One implicit formula index 74 min to 66-69 s. One
  map lemma applied at a huge concrete tree: 8 GB in 171 s, against 4 s with `{φ = t}`. One implicit
  182.14 s and 8.98 GB against 11.20 s and 810 MB (16x time, 11x memory). Inferred implicits under
  `Sum.rec` walled at 2.03 GB against 1.97 s named. More than 60 s and 3.5 min to a 12.8 s file.
  More than 90 s to 1.7 s. A 168 s failing check discovered only at the end, fixed with explicit
  indices and fifteen named tails. 195 lines at 1.7 s cold with explicit trees and per-case named
  functions. An explicit arity dissolved a reverse-direction hang that had run past 180 s in several
  formulations; one implicit form left metas where the explicit form checked in 1.1 s (found by an
  hour-long bisect).

### I-2. State combinators over carrier types so implicits are solved from Π types or paths

- **Rule:** State bidirectional combinators and membership transports over the carrier types (`Type
  ℓ`), not over proposition-valued records, so their implicits are determined by Π types or paths.
- **Why:** An implicit that unification must invert through `⟨_⟩` applied to a defined hProp-valued
  operator is never solved; Agda blocks the constraint and keeps normalizing.
- **Detect:** A file fails after tens of seconds with blocked constraints naming presentation
  machinery, while the machinery checks quickly in isolation.
- **Do:**

  ```agda
  _↔_ : Type ℓ → Type ℓ → Type ℓ
  A ↔ B = (A → B) × (B → A)        -- definitionally the hProp form ⟨ A ⇔ B ⟩
  ```
  State characterizations at a restricted carrier whose index carries the certificate (a projection
  of a variable), never at an eliminator application. Write predicates out in `Σ≡Prop`. A `J` motive
  cannot bind function-level implicits.
- **Limits:** Face abstraction was not the cure (the concrete face was green). In the example the
  failure is fast: the tens of seconds of the evidence came from presentation machinery normalized
  while the constraint was blocked, which is not reproduced small.
- **Example:** `Examples/I/I2Bad.agda` is an expected failure: a transitivity combinator over
  `hProp` records, applied to pairs of maps between carriers. The unifier finds each carrier through
  `⟨_⟩`, but nothing determines the records' proof components (`UnsolvedMetaVariables`, exit 42,
  0.33 s). `I2Good.agda` states the combinator over carrier types: 0.23 s (2026-10-12).
- **Evidence:** Byte-identical bodies: proposition-level implicits 27 s FAIL; carrier-level 18.4 s
  green; concrete face 14 s green. A protocol of checking a mandated first formulation then held a
  1,285-line module through ten incremental checks with no wall.

### I-3. Give library combinators their implicit family arguments

- **Rule:** Pass the implicit family arguments of dependent-pair and path combinators (for example
  `ΣPathP {A} {B}`) explicitly, the way the library's own call sites do.
- **Why:** Left to inference, the family is unified against large presentations.
- **Detect:** A single `ΣPathP` clause runs for minutes under a small cap.
- **Do:** `ΣPathP {A = …} {B = …} (p , q)`, or avoid `ΣPathP` entirely (P-3). Give the endpoints
  `{x = …} {y = …}` as well.
- **Limits:** One site in the source development. The example refines the rule: passing the family
  alone does not help, passing the endpoints alone helps little, and only giving both removes the
  cost.
- **Example:** Depth 14, 2026-10-12:
  - In `Examples/I/I3Bad.agda` a path between two elements of `Fam (full size)` is built as
    `ΣPathP (p , q)` with every implicit argument left to inference: 8.75 s and 1,201 MB.
  - `I3Good.agda` passes the type family (`A`, `B`) and the endpoints (`x`, `y`): 0.34 s and 188 MB.
  - `I3Family.agda` passes only the family: 9.07 s and 1,114 MB.
  - `I3Ends.agda` passes only the endpoints: 6.97 s and 699 MB.

  At depth 16 the bad form took 36.7 s (single run).
- **Evidence:** More than 300 s under a 2 GB cap (killed) against a 6.59 s file.

### I-4. Pin universe levels before opening a level-polymorphic module

- **Rule:** Apply a level-polymorphic module at its level (`module M′ = M {ℓ}`) before `open`, and
  check for unsolved level metas before calling a heap wall real.
- **Why:** `open M using (…)` without a level leaves a level meta; `a ⊔ b = ℓ` does not determine
  `b`; unsolved level metas trigger expensive searches.
- **Detect:** A clean "Heap exhausted" on a two-line lemma; a cut of the file shows
  `UnsolvedMetaVariables` at a type.
- **Do:** `module H = HITModule {ℓ}` then `open H`. Use only level-generic imported names in module
  telescopes (or take subject parameters in an inner `module _`); a generic module whose telescope
  mentions a level-applied import must import it unapplied. Wrap signature-level hProp expressions
  in `⟨_⟩` or use explicit-level wrappers (hProp connectives in a codomain fail with "should be a
  sort"). Use universe-polymorphic `Unit*` and `⊥*` where a motive lives at `ℓ-suc ℓ`; spell levels
  such as `isProp⊥* {ℓ-suc ℓ}` inside `PT.rec`. Define finite index types directly in `Type ℓ`
  instead of `Lift (Fin n)`. Name levels in big-operator applications and interpretations.
- **Limits:** Mostly correctness. The original wall measurement was quoted second-hand in the
  source development's records. The shape alone is not a cost: an unpinned open of a two-level
  module, whose second level appears only inside a maximum, measured the same as the pinned open at
  its heaviest site, so the pin was not applied tree-wide (X-15).
- **Example:** `Examples/I/I4Bad.agda` is an expected failure: a module with two level parameters,
  opened without applying it, is used where only the maximum of its levels is fixed, and Agda
  reports an unsolved metavariable at the use (`UnsolvedMetaVariables`, exit 42, 0.33 s).
  `I4Good.agda` applies the module at its levels before opening it: 0.33 s (2026-10-12). The heap
  wall of the evidence is not reproduced small; the example shows only the unsolved level.
- **Evidence:** A level-meta wall fixed with no other change; after pinning, hypotheses checked in
  2.1 s and the whole file in 1.19 s; a wrapped probe 339 lines at 2.9 s cold; a cured file 1.6 s.
  Unpinned 10.68 s and 10.82 s against pinned 10.52 s, 11.09 s and 10.94 s (alternating arms, first
  run discarded).
  A proposition family that exposes only `ℓ-max ℓ₀ ℓr` in its type left both levels unsolvable: a
  116-line probe ran to a 300 s timeout at 4.4 GB instead of failing; with the levels passed
  explicitly it checked in 0.15 s.

### I-5. Eta-expand a hypothesis whose type ignores its own implicits before passing it to a module

- **Rule:** When a hypothesis's type is constant in its implicit arguments, pass it to a module
  application eta-expanded with the implicits bound.
- **Why:** For a "trivial" class (`Full x = Unit*`), `Full x → Full y` is constant in `x` and `y`;
  Agda inserts metas for the implicits and no constraint solves them.
- **Detect:** `[UnsolvedConstraints] … (blocked on _x_N) when checking the module application`.
- **Do:** `(λ {x} {y} → trans {x} {y})`.
- **Limits:** Correctness, not time. A non-trivial class whose type determines the metas does not
  trigger it. The same metas appear inside the module wherever the hypothesis is used without its
  implicits.
- **Example:** `Examples/I/I5Bad.agda` is an expected failure: a hypothesis
  `t : {x y : Tree} → Full x → Full y` with `Full x = Unit` is passed to a module application as it
  is, and Agda reports unsolved metavariables at the argument (`UnsolvedMetaVariables`, exit 42,
  0.34 s). `I5Good.agda` passes `λ {x} {y} → t {x} {y}`: 0.34 s (2026-10-12).
- **Evidence:** Measured at five sites; about 10 minutes lost on the first.

### I-6. Name auxiliary proofs once, with every implicit spelled, when implicits pass through defined or opaque predicates

- **Rule:** When an implicit must be solved through a defined predicate or an opaque proposition,
  give it explicitly, and name auxiliary proofs (including bare pairs blocked on a meta) as
  definitions with their implicits spelled.
- **Why:** An implicit does not solve through a defined predicate or an opaque hProp. The unifier
  cannot decompose a count against a meta-headed `_+_`.
- **Detect:** Constraints stay blocked; small files fail fast, compositions wall.
- **Do:** `ord-of-mem {A = γ}`; `count-term {K = S}` named once; bind `(δ , isOrd-of δ oδ)` as a
  named definition.
- **Limits:** Giving implicits explicitly does not cure a cost whose cause is normalization (C-11).
  An opaque predicate applied at the implicit's own spelling on both sides is solved in Agda 2.8.0
  (`I6Opaque`; inferred: the unifier compares the arguments of the stuck opaque name), so the opaque
  case of the Why holds at most where the arguments on the two sides differ (not tested). A constructor-headed predicate
  is inverted instead of blocked: with `Fam` in place of the trivial predicate, the same application
  at depth 14 ran past the 180 s cap at 7.0 GB (2026-10-12; not kept as an example, H-6), the cost
  of `I1Bad`.
- **Example:** 2026-10-12:
  - `Examples/I/I6Bad.agda` is an expected failure: the implicit of
    `lemma : {A : Tree} → IsT A → B` must be solved through the defined predicate `IsT t = Unit`,
    which reduces whatever its argument (`UnsolvedMetaVariables`, exit 42, 0.33 s).
  - `I6Good.agda` spells `{A = full size}`: 0.34 s.
  - `I6Opaque.agda` passes the implicit through an opaque proposition-valued predicate
    `⟨ IsT A ⟩`, and Agda solves it: 0.33 s.
- **Evidence:** The natural spelling burned about 90 s and ended blocked; named proofs made the
  module green (90.92 s, 1.14 GB).

### I-7. Write types where Agda would otherwise create a metavariable

- **Rule:** Annotate branch types, payload types, motives and implicit indices that inference would
  leave as metavariables.
- **Why:** Written types cure meta problems (E-1, E-8, I-1). The converse, a written type that
  restates an inferred type in another spelling, forces a conversion; that is C-7, which holds the
  rule and its evidence.
- **Detect:** Unsolved constraints, or a large `OccursCheck` row in the internal profile (billed to
  the definition that solves the metavariable, A-9).
- **Do:** Ask "would Agda have to guess this?" If yes, write it. If no, do not write it again (C-7).
- **Limits:** A judgement rule. The measured cases are in E-1, I-1 and C-7.
- **Evidence:** See E-1 and I-1 for written types that cured metas, and C-7 and C-8 for written
  types that forced a conversion.

---

## Part 6. Records, data types and Σ

The examples of this part use the family `Fam` of `Examples/Common/Tree.agda`: `Fam (full n)` is a
nested product with one factor per leaf, so it is a heavy type wherever it is normalized. Two
mechanisms carry most of the costs: the positivity check of a record or data declaration
normalizes the types it mentions (A-6), and a comparison at a record type with eta is decided one
projection at a time (R-2, P-10).

### R-1. Keep heavy or presentation-indexed types out of record field types

- **Rule:** Do not put a field whose type names a transparent heavy construction (a successor on a
  HIT, a closure operator, an equation against a coded term, a type indexed by a presentation) in a
  record; state such facts as module telescope hypotheses, as a nested Σ, or as a top-level
  definition.
- **Why:** A field type is elaborated for the record declaration, its constructor and its
  projections, and Cubical Agda derives transport and composition structure per record. A module
  parameter's type is elaborated once and then held as an atom. The trigger is the storage position,
  not the expression size. In the example the cost is the record's positivity check, which
  normalizes the field types as it does a data type's constructor arguments (A-6). In the source
  development the mechanism was not isolated (projections, eta and positivity were candidates;
  Agda issue #6509 about records with many fields is a hypothesis that was not tested).
- **Detect:** Declaring the record, with no use at all, exhausts the heap. Adding one field to a
  large record walls a module; removing exactly that field restores it. `--profile=internal` shows
  `Positivity`.
- **Do:** Test each field: add it, check; remove, check. Put only name-level facts in records
  (memberships or equalities of NAMES, numerals at free indices, opaque names), or declare the
  record over a variable and apply it outside. If even a Σ or continuation-passing restatement
  fails, inline the decomposition at each use site and accept the duplication. Record why a Σ is
  used, because readers will "clean it up" into a record.
- **Limits:** `no-eta-equality` does NOT cure it (133 s and a wall; walls with and without; in the
  example as well). Field count is refuted as the predictor. Records are not always bad: a 27-field
  record of cheap hypotheses cost 0.7 % of a 121 s module, and bundling cheap hypotheses wins
  (M-11). Records whose fields mention memberships at VARIABLE carriers measured fine. A nested Σ
  sat one universe higher in one case (`Type (ℓ-suc (ℓ-suc ℓ))`), worth paying. An empty-list base
  case needs a universe-polymorphic `Unit*` (`Unit : Type₀` fails a sort check). Because a
  definition does not let unification recover its arguments, Σ accessors must take them
  explicitly. A twelve-clause tree returning a Σ checked in about 2 s. Three cures failed for one
  nested-index field (matching instead of `open`; a continuation with `with`-bound fibers, more
  than 600 s; deleting the consumer); only inlining worked, after a bisect of about 2 hours.
- **Example:** Depth 18, 2026-10-12:
  - `Examples/R/R1Bad.agda` declares a record with one field `h : Fam (full size)` and never uses
    it: 2.08 s and 498 MB. `--profile=internal` bills 1,733 ms of 2,005 ms to `Positivity`.
  - `R1Good.agda` takes the same type as a module parameter: 0.32 s and 186 MB.
  - `R1NoEta.agda` is the bad record with `no-eta-equality`: 2.05 s and 498 MB.
  - `R1Param.agda` declares the record over a variable tree, `Hyps (t : Tree)` with a field of
    type `Fam t`, and applies it to `full size` outside: 0.33 s.

  A first version with forty fields naming trees of depth up to 40 exhausted the 8 GB heap in 42 s,
  against 1.1 s for the same forty types as module parameters (single runs, not re-run, H-6).
- **Evidence:** A one-field record with a successor-closure field: `Heap exhausted` at 8 GB after
  101.38 s, against 1.04 s for the same imports; eight conjuncts as a Σ 1.14 s. Adding one such
  field to a 29-field record walled at about 247-256 s in every placement; without it 154-155 s; as
  a module parameter 32 s. Record bisection: 2 fields 0.74 s, 4 fields 1.50 s, 6 fields 1.52 s, plus
  the successor pair wall at 105.07 s, the pair alone 105.88 s; in a telescope 1.41 s. Folding a
  telescope into a record: control 32 s, full fold 8 GB after 130 s, zero fields 33 s, one plain
  field 34 s, four name-level fields 34 s, one coded-equation field alone 8 GB after 136-138 s.
  Without the successor token a field cost 2.02 s. A field typed by a quantified predicate over the
  carrier walled at 2 GB in about 22 s against 3.03 s at top level. Under a 2 GB cap a five-field
  index walled in 24-28 s against 1.32 s as a Σ. A carrier-indexed field timed out at 25 s in a
  minimal reproducer. A nested small-index type was free inline and hit 12 GB at 4:37 in a record
  field. Five runs at 178-196 s, 8 GB. An imported playbook case: twelve heavy fields hung the
  declaration; moving them to module parameters took a six-hour file to 20 s.

### R-2. State lemmas about the bundle, not about its projections

- **Rule:** Quantify over a bundle and project inside proofs, instead of stating lemmas at the
  bundle's projections.
- **Why:** A statement at `fst t`, `fst (snd t)`, … equals the statement at `t` only up to eta;
  matching the two forced a heavy definition open. In the example the eta comparison itself is the
  cost: at a component whose type is a large record type, Agda compares the two sides one
  projection at a time, down to every leaf of the type (as for an alias, P-10).
- **Detect:** Each lemma about a triple's components costs about a minute and a half.
- **Do:** `lemma : (t : Bundle) → P t`, with projections in the body.
- **Limits:** The cross-module part of the mechanism was not explained (see M-5).
- **Example:** In `Examples/R/R2Bad.agda` a lemma about the bundle `Σ Tree Fam` is stated at its
  projections, `(a : Tree) (x : Fam a) → Q (a , x)`, and applied to `fst big` and `snd big`, where
  `big = full size , v`; the result `Q (fst big , snd big)` meets the goal `Q big`. In
  `R2Good.agda` the lemma takes the bundle and is applied to `big`. Depth 18: 3.55 s and 275 MB
  against 0.33 s and 186 MB (2026-10-12).
- **Evidence:** 87 s per lemma.

### R-3. Price a collection of hypotheses by the family of each field, not by the field count

- **Rule:** Estimate the time and memory of a collected bundle as fields times the family's
  per-field rate plus one import baseline plus about 20 % for the join, measured on one machine.
- **Why:** The cost per field belongs to the family of field types. A second heavy term in the same
  file costs more than it does alone (A-11).
- **Detect:** Memory or time for a bundle does not follow the field count.
- **Do:** Add a large bundle one family at a time and record peak RSS after each.
- **Limits:** Measured on Σ collections under `-M8g`, not on records. "About 430 fields to the cap"
  was an extrapolation. In the example the time follows the family and the memory stays at the
  import floor for both families: per-field memory needs fields that leave live data behind (A-11),
  so the memory part is not reproduced small.
- **Example:** `Examples/R/R3Heavy.agda` collects 4 hypotheses as a Σ type, each an equation stated
  at `Fam (full size)` between two values of `Fam (full′ size)`, so each field converts the two
  spellings once. `R3Light.agda` collects 16 hypotheses, each stated at the values' own type. Depth
  16: 9.31 s against 0.33 s, both 186 MB (2026-10-12): about 2.2 s per heavy field above the floor,
  and no measurable cost per light field.
- **Evidence:** 7 fields 3.75 s / 749 MB; 12 fields 2.94 s / 680 MB; 28 fields 5.0-5.7 s / 1,070 MB
  (12.46 % of the cap); 37 fields 5.1-5.3 s / 1,068 MB. Per-field cost 9.6, 17.6 and 22.8 MB for
  three families; one 7-field family about 160 MB per field. 28 fields joined were additive within
  +20.8 %. Two more heavy terms added 511 MB.

### R-4. Declare data types at top level over an abstract type parameter; keep heavy relations out of constructors

- **Rule:** Declare an inductive type at top level with an abstract type parameter and apply it to
  the heavy type outside; never mention a transparent heavy definition or relation in a constructor
  argument; encode heavy relations as `⊎` and `Σ` definitions instead of `data`.
- **Why:** Positivity checking normalizes constructor argument types (A-6). A data type declared
  inside a module whose parameter is a heavy presentation pays for that normalization, even at
  variable arguments. A constructor field typed by membership in a double union drags the union
  machinery into every pattern match.
- **Detect:** `Positivity` in the internal profile; a data declaration that runs minutes.
- **Do:**

  ```agda
  data T (P : Type ℓ) : Type ℓ where …     -- then use T (Pres a)
  ```
  Carry a decided case split (`(a ∈ u) ⊎ (a ≡ u)`) in a constructor and rebuild the membership on
  demand. If a constructor must mention a heavy definition, seal it first so the checker sees only a
  name.
- **Limits:** Invisible to the per-definition profile. At the same boundary, an order at a concrete
  pair of names was not derivable at all (probes killed at 90 and 100 s).
- **Example:** Depth 18, 2026-10-12 (see also the A-6 pair):
  - In `Examples/R/R4Bad.agda` a data type is declared inside a module whose parameter is
    `v : Fam (full size)`; its constructor takes `v ≡ v`, which names only the variable, but whose
    type carries `Fam (full size)`: 2.12 s and 649 MB.
  - `R4Good.agda` declares `Loop (A : Type) (v : A)` at top level and applies it to
    `Fam (full size)` outside: 0.32 s and 186 MB.
  - `R4Sealed.agda` is the bad declaration with the heavy type sealed as an opaque `Big`: 0.32 s.
- **Evidence:** Positivity 345.5 s; moving one declaration: whole module 1.4 s (about 250x). A
  constructor mentioning a well-order: more than 180 s killed, 1.3 s as a nested sum. A heap wall at
  about 185 s per check became a 26 s cold, about 1 s warm file.

### R-5. Inline small decompositions; do not fold a clause list whose type consumers must unfold

- **Rule:** Hand-write a right-nested conjunction or decomposition where consumers unfold its type,
  instead of storing it as a fold over a clause list or a stored decomposition.
- **Why:** Every consumer alias must unfold the fold and its list to check its own type, and that
  specialization costs more than the hand-written walk. The clause count is not the driver; the
  shape is.
- **Detect:** A deduplication kit makes consumers slower.
- **Do:** Prefer levers that remove content to levers that move it behind an interface. Keep
  hand-written conjunctions when the result type is transparent, or seal the folded result. Give a
  fold a one-element base case.
- **Limits:** A fold whose result type is not unfolded by consumers (a carrier-generic clause)
  measured a saving. A fold changes positional type shape (a `Unit*` tail) and breaks positional
  consumers even when signatures look identical (Q-21). A heavier surrounding context made the same
  alias content 2.5x dearer (55.0 against 22.0 s, unexplained). In the example the cost is the
  evaluation of the built clauses (C-15), which the fold puts between the consumers and their
  types; a fold over the consumers' own types costs no more than the hand-written conjunction.
- **Example:** Depth 16, 2026-10-12:
  - In `Examples/R/R5Bad.agda` the hypotheses are `All clauses ρ`, a fold over the list
    `conj size ∷ conj size ∷ []` of built clauses under the evaluator, and two consumers read their
    components as `Spec size ρ`: 2.54 s.
  - `R5Good.agda` hand-writes `Spec size ρ × Spec size ρ`: 0.26 s.
  - `R5Types.agda` folds a list of the consumers' own types, `Spec size ρ ∷ Spec size ρ ∷ []`:
    0.34 s, the difference to the good form within its two extra imports.
- **Evidence:** Five clauses hand-written 7,242 ms, six 7,507 ms; a fold plus aliases with six
  clauses 22,011 ms (2.9x; +0.5 s per clause against +14.5 s for the shape). +485 ms at one site;
  +0.85 s across two modules. A fused fold walled at 12 GB while the inline form ran in about 1 s. A
  frame kit was reverted after a conversion regression ran more than 15 min.

---

## Part 7. Module structure: parameters, telescopes, applications and files

A module parameter is a variable: nothing at it can unfold, and a parameterized body is checked once.
A module application copies the definitions of its target at substituted types (A-5), and a module
is a unit of checking with its own fixed cost and its own process peak (A-9, A-11). The examples of
this part use two engines. The spelling mismatch of Part 1 (`full n` against `full′ n`, and the
family `Fam` of `Examples/Common/Tree.agda`) prices conversions that a module structure moves,
repeats or removes. The generic module `Kit` of `Examples/Common/Kit.agda` (24 small lemmas over
two paths) prices module applications themselves. At the examples' small types an application of
`Kit` costs about a millisecond, so the rules whose evidence came from heavy copied types reproduce
only the pattern.

### M-1. Develop at abstract carriers and variable indices in a parameterized module; instantiate once

- **Rule:** Put the carrier, the indices, the operations and even the semantic interface in a module
  telescope (`module _ (A : Carrier) where`), prove everything there with only the properties the
  proofs use, and connect the real objects once at the end.
- **Why:** At a module parameter nothing can unfold. A parameterized module body is checked once;
  applying it only creates definitions that apply the checked ones. Every `subst` runs along locally
  proved equalities at the abstract carrier, so no conversion normalizes a concrete presentation. It
  makes most seals unnecessary.
- **Detect:** The same content costs 10x to 1,000x more when its statements name concrete positions.
- **Do:**

  ```agda
  module T {m} (φ : Syntax m) (p : count φ ≡ 0) (s : Bounded φ) (γ : S ^ m) where
    up : …
    up h = transport … (bounded-up s γ …)
  module X = T φ₀ p₀ s₀ γ₀          -- one instantiation
  ```
  Record the discipline in writing: a habit visible only in measurements nobody takes is lost "in
  the direction of whatever is quicker to write".
- **Limits:** Abstraction is not free when nothing forced normalization: a 22-parameter abstract
  face cost 18.4 s against 14 s concrete (+25 %), and variable slots plus instantiation 327 ms
  against 220 ms once the body was cheap. Rewriting non-hot parts at variables changed nothing
  (203.3 against 203.5 s). An abstract environment does not help when the cost is built tree content
  (C-15). Abstracting only the carrier while the presentation stays in the telescope is worse (M-2).
  Generic pieces still pay their concrete elaboration once at instantiation.
- **Example:** In `Examples/M/M1Bad.agda` four rows about `mirror (mirror …)` of the concrete tree
  `full size` are proved by `refl`, and each normalizes the tree. In `M1Good.agda` the same rows are
  proved once in a module `Rows (t : Tree)`, from a lemma proved by induction, and the module is
  instantiated once at `full size`; the concrete statements read the instance. Depth 16: 4.13 s
  against 0.35 s (medians of two runs, 2026-10-12).
- **Evidence:** A retired subtree of 26,483 lines at 0.013 s/line with zero seals, zero postulates
  and zero termination pragmas, against a surviving trunk at 0.104 s/line (7.8x); its two largest
  files (3,490 lines / 102.1 s; 2,775 lines / 60.3 s) had no seals. Generic skeletons 0.0072 and
  0.0097 s/line. A 170-line agreement 71.74 s to 1.42 s (61x) through a generic leaf layer. A
  generic step at a variable 12.8 s cold where the concrete instance walled past 3 min. A generic
  port 100.64 s to 11.92 s (8.4x). Rows at a concrete graph killed after 301 s and 372 s; generic
  12.18 s.

### M-2. Abstract the source completely: no concrete presentation in a generic telescope

- **Rule:** When you write a generic version of a concrete argument, abstract the SOURCE family and
  its operations as parameters, not just the target carrier, so the generic telescope mentions no
  concrete presentation.
- **Why:** If the telescope still mentions the concrete presentation at symbolic depth (an embedding
  `(m : ℕ) → Pres (# m) → A` with `m` a parameter), elaborating the generic body compares a
  variable-depth quotient tower against concrete layers, and every instantiation compares the
  telescope's spelling of the presentation with the site's.
- **Detect:** A "generic" restatement exhausts the heap before any instantiation, while the concrete
  original checks slowly but completes.
- **Do:**

  ```agda
  module Chase (E : ℕ → Type ℓ) (toFin : (n : ℕ) → E n → Fin n) (toFin-inj : …)
               (fromFin : …) (fromFin-inj : …) where …
  -- instantiate at E := λ n → Pres (# n), one line per site
  ```
  Likewise replace a transparent operation in statements by a module parameter plus its
  characterization. Grep the generic telescope for the presentation (it should match nothing) before
  blaming anything else on a heap wall. Instantiation signatures may still mention the concrete
  term.
- **Limits:** Any concrete term that reappears at the instantiation site keeps its cost (an
  abstract-stack inner module instantiated at each concrete stack regressed +2.82 s). The second hot
  family in the same module needed a different move (M-3).
- **Example:** `Examples/M/M2Bad.agda` declares `Chase (n : ℕ) (e : Fam (full n) → Tree)
  (e-inj : …)`, which abstracts the depth but names the presentation `Fam (full n)`. A site whose
  embedding is stated at `Fam (full′ size)` applies it, and the application compares the two
  spellings for every argument whose type names the presentation. `M2Good.agda` abstracts the
  source type, `Chase (E : Type) (e : E → Tree) (e-inj : …)`, and the site passes its own. Depth 16:
  4.88 s against 0.35 s (medians of two runs, 2026-10-12). Partly reproduced: here the cost is paid
  at the application; a generic body that walls before any instantiation is not reproduced small.
- **Evidence:** Carrier-only abstraction: 8 GB exhausted twice (10:26 wall / 621 s user; 26:10 /
  1,563 s user). Full abstraction 1.28 s; two instantiations below noise; two rows 350.8 s to about
  1.5 s (240x); the module 858,964 to 465,501 ms (-45.8 %) for net minus one line, exported
  signatures byte-identical. Operation as a parameter 29.1 s to 2.3 s (12.8x); a top-level assembly
  module 41.21 s to 11.22 s.

### M-3. Lift concrete applications out of proof bodies into module parameters

- **Rule:** When proof bodies apply imported machinery at concrete heavy arguments, make those
  operations and proofs parameters of one generic module, so the concrete arguments are checked
  once, at the application, in a neutral position.
- **Why:** Concrete applications such as a fiber of a heavy operation at a tower position force the
  presentation's normal form in every body. A module application checks them once. In the example
  the per-body cost is the inference of the machinery's implicit arguments at the heavy type (P-1,
  I-3); in the generic module the same inference happens at an abstract type.
- **Detect:** A gutted one-line body still costs the same (because it still passes the concrete
  arguments). Hot rows whose statements and bodies both mention a concrete tower.
- **Do:** One generic module whose parameters include the operations (the fiber function, the
  membership proofs, the embedding and its injectivity); each body becomes a one-line application.
  Use positional application of explicit module parameters; match each binder's explicitness to the
  definition passed in. Pass a hypothesis with implicit binders eta-expanded (I-5).
- **Limits:** A parameter's binder must match: an implicit `{a}` against an explicit Π gives
  `UnequalTerms`; named application of explicit parameters was rejected once
  (`WrongHidingInApplication`). This cure, transplanted to a module where the cost was a built tree
  in the telescope (C-15), made it worse (204.7 s to 308.8 s, target row 130.3 to 209.5 s);
  parameterizing on the tree itself and leaving it uninstantiated helped there (204,694 to 142,038
  ms). An export-preserving wrapper re-paid the walk (69.1 against 55.2 s). Abstracting over a
  recursion's VALUE as a parameter cost more than 400 s ("abstraction is not the cure for
  non-locality", M-5). This rule is also the measured cure for the "statement-bound" class (Q-5).
- **Example:** In `Examples/M/M3Bad.agda` four bodies apply `cong` at the concrete type
  `Fam (full size)`, such as `cong (λ p → g (h p)) e`, and each infers its implicit arguments there.
  In `M3Good.agda` the same bodies sit in `Rows (A : Type) (g h : A → A) (a b : A) (e : a ≡ b)`,
  applied once by position with the type given. Depth 12: 8.16 s and 1,264 MB against 0.35 s and
  185 MB (medians of two runs, 2026-10-12).
- **Evidence:** An injectivity pair 360-390 s, and 190 s with a gutted body still passing concrete
  arguments; lifted: 374.3 s to 82 ms. The module 450.9 s to 64.3 s (470,612 to 64,401 ms on
  landing), with the generic body at 13 ms and the instantiation 35-48 ms; net plus one line;
  signatures byte-identical. Module total 856 s to 64.4 s across two changes.

### M-4. Parameterize walks by module, not by function

- **Rule:** Write a recursive walk or construction over sets as `module Walk (X : V) (hX : …) where
  …` with abstract parameters, and instantiate at real arguments only at assembly, where memberships
  and equations flow but nothing unfolds.
- **Why:** Function arguments are concrete at each call and normalize inside the walk; concrete
  bodies in the environment unfold during it. An abstract frame over an imported cone also hides
  that cone from conversion. A module application checks its arguments once; a function checks them
  at every call.
- **Detect:** A walk written `walk : (X : V) → …` runs past minutes cold and never finishes.
- **Do:** Inputs, indices and stages as abstract module parameters; formulas and readers that never
  mention the concrete constructions; instantiate heavy modules at abstract or sealed carriers.
- **Limits:** The frame moves conversions into the instantiating blocks; the seconds can relocate
  (M-18). An isolated mini-probe did not reproduce the wall, so bisect this class in situ. Not a
  cure for unsolvable implicit constraints (an abstract face with proposition-level implicits still
  failed at 27 s, I-2).
- **Example:** In `Examples/M/M4Bad.agda` four steps of a walk are functions
  `stepᵢ : (t : Tree) → Fam t → …`, and the site calls each at `full size` with a value of type
  `Fam (full′ size)`, so each call compares the two spellings. In `M4Good.agda` the steps sit in
  `Walk (t : Tree) (x : Fam t)`, instantiated once, and the application pays the comparison once.
  Depth 16: 4.93 s against 1.51 s (medians of two runs, 2026-10-12). Partly reproduced: the example
  shows the repeated per-call conversion, not a walk that never finishes.
- **Evidence:** More than 4 min to whole file about 13 s; more than 4 min to about 30 s. A
  1,400-line module and sixteen description modules instantiated at sealed carriers: 6 s and 14 s. A
  counting module at an abstract carrier 1.01 s where the concrete instantiation ran past 240 s. A
  frame made abstract took a consumer from 21.7 s to 2.72 s (one spot 5,413 ms to 15 ms). A generic
  reading premium of 1.36x amortized toward 1.0x.

### M-5. Define data in the module whose telescope binds its parameters

- **Rule:** Define projections and derived data in the very module whose telescope binds the
  parameters they depend on; only parts whose types do not mention the recursion's value may move to
  a shared module.
- **Why:** Data reached from another module, or via a named alias in a unification position, forces
  the referenced relation to unfold, and the statement then reduces at concrete slots. This is
  locality, not abstraction.
- **Detect:** Stating anything about a projection defined in a different module costs minutes.
- **Do:** Move the definition into the using module.
- **Limits:** Abstraction alone is not the cure: taking the order as a module parameter while the
  data stayed non-local, or making the parameter implicit at top level, both cost more than 400 s.
  Sealing made no difference once the data was local.
- **Example:** In `Examples/M/M5Bad.agda` a module `Order (t : Tree)` defines `base = node t t`, and
  the derived `fringe = mirror O.base` and its fact `mirror fringe ≡ O.base` are defined outside,
  through the named instance `O = Order (full size)`; the fact's `refl` unfolds the alias and
  normalizes the tree. In `M5Good.agda` both sit in `Order`, the fact proved at the variable from an
  induction lemma, and the instance reads it. Depth 18: 6.42 s against 0.33 s (medians of two runs,
  2026-10-12). Partly reproduced: the cost here is the normalization at the concrete slot (A-1); a
  unification through an alias that forces a relation open is not reproduced small.
- **Evidence:** 221-225 s to 2.4 s (local 1.9 s). A reading at fully concrete slots 15 ms against 51
  s through a named closed alias.

### M-6. Count what module applications cost: applications, copied definitions, and copied types

- **Rule:** Reduce module-application cost only by (a) fewer applications, (b) fewer definitions
  copied per application, or (c) cheaper types on the copied definitions, and count applications
  where they are actually elaborated.
- **Why:** A module application copies its target's definitions (A-5). Usually the cost is not the
  copy but the copied telescope's types. Applications inside proof bodies are eager; unused
  top-level ones are lazy.
- **Detect:** A probe spends most of its time on one application; `Miscellaneous` (module-application
  arguments and interface phases, A-9) grows with instantiation sites; one application with many
  arguments adds seconds and hundreds of MB.
- **Do:** Run the frame with a hole to price it first (Q-23). Keep heavy instantiations to one site
  and import the result. Move helpers that do not depend on the frame's parameters to top level (28
  lines copied per instantiation otherwise). Take values the frame does not read as function
  arguments, not telescope parameters. Seal heavy concrete arguments before applying.
- **Limits:** Removing an application cost more at one site (10 ms through the application, 23 ms by
  direct application). Per-layer costs ranged 0.604-2.82 s across sites (4.7x), so quote ranges. A
  mechanism model predicted the sign but missed the magnitude by about 3x.
- **Example:** 48 uses of `Kit` at the same arguments, depth 16 (medians of two runs, 2026-10-12):
  - `Examples/M/M6Bad.agda`: 48 `where` applications, each copying 24 lemmas: 0.42 s.
  - `M6Once.agda`: one module-level application shared by the 48 uses, class (a): 0.35 s.
  - `M6Using.agda`: the 48 `where` applications narrowed with `using` to one lemma, class (b):
    0.38 s.

  At these small types an application costs about 1.5 ms (A-5). Class (c) needs heavy copied types
  and is not reproduced small.
- **Evidence:** 27 s of a 30 s probe in one application; one 16-argument application about 5 s and
  570 MiB. Of a 3.6 s row module, the used surface was about 0.12 s and 3.5 s was a seventeen-fact
  telescope whose four facts evaluated built trees. 18 applications 18.29 s. Two applications of an
  unsealed module exhausted 8 GB in 138.52 s; one took 2.01 s; with the argument sealed both fit in
  1.27 s. An empty-body 69-argument application about 105 s. Class (a) at scale: 56 identical
  per-module applications of one satisfaction module became one application, narrowed with `using`
  to three names, in an existing module that all 56 consumers already imported (M-7, M-17). A
  paired pilot over 16 modules summed 64.71 s to 63.41 s (-2.0 %; each delta below its floor, 15 of
  16 with one sign in both run orders); the cold whole-tree profile went from 149.59 s to 142.02 s
  (-5.1 %) and plain cold runs about 2.6 % faster; the host stayed at 0.81 s against 0.80 s and no
  module rose by more than 0.06 s. The gain was probably small because module-level applications
  are lazy and each consumer used only one to three names (A-5; inferred).

### M-7. Never interpose a module that re-exports its target

- **Rule:** Refuse "shared frame", alias or intermediate modules that re-export another module; only
  narrowing can win, and it must be measured.
- **Why:** With copy semantics, k sites applying an intermediate M that re-exports N cost copies(N)
  + k·copies(M) with copies(M) ≥ copies(N), and the intermediate's own telescope is substituted at
  each instantiation too.
- **Detect:** Every refactor that adds a layer regresses.
- **Do:** Prefer one generic frame (M-13), a record bundle (M-11), or deleting unconsumed content
  (M-14). A narrowing module (exports 3 of 15 definitions to 18 sites) is class (b) and can win. To
  share one application among many consumers, place it in an existing module that every consumer
  already imports, preferably the one where its arguments are defined, narrow it with `using`, and
  export the names with `open … public`. Consumers add the names to an import they already have:
  no new module (M-16), no per-site application and no new import edge.
- **Limits:** Narrowing is not automatic: splitting a module so sites copied 10 instead of 11
  definitions (the dead export moved to an unapplied remainder with the same telescope) regressed
  +3.18 s.
- **Example:** In `Examples/M/M7Bad.agda` an intermediate module `Mid` opens `Kit` publicly and adds
  two definitions, and 48 sites apply `Mid` in their `where` blocks. In `M7Good.agda` the 48 sites
  apply `Kit` directly. 0.51 s against 0.43 s (+19 %; medians of two runs, 2026-10-12). The layer's
  copies are paid at every site; at these small types they cost about 2 ms per site.
- **Evidence:** Shared frames with abstract arguments +17.23 s; a hoisted frame layer +10.88 s
  (about 100.4 s to about 111.0 s, three runs each); an alias of a byte-identical duplicate tree
  +3.29 s; an abstract-stack inner module at concrete stacks +2.82 s. Wins: record bundle -30 s;
  lift kit 4.28x; a dead cluster removed -9.85 s. One application hosted in an existing,
  already-imported module replaced 56 per-module applications with no regression beyond 0.06 s in
  any module (M-6); the other candidate homes either came after five consumers in the import order
  or would have added an import edge to most of them.

### M-8. Use qualified projections and one top-level generic helper instead of per-site module applications

- **Rule:** When you need a few names from a parameterized module, use qualified projections `N.name
  args` rather than `module M = N args`; when a helper is used at several sites, write it once as a
  generic top-level function and apply it; keep a local alias for a module application that appears
  in a type.
- **Why:** `module M = N args` specializes every definition of N at the new telescope, mostly billed
  outside `Typing`. Naming a module application in a type re-does it.
- **Detect:** A frame grows by hundreds of MB for no term; a file split walls only because of
  wholesale applications.
- **Do:** Do not instantiate a module twice and then write `refl` between the two applications
  (C-24); instantiate once at the site.
- **Limits:** The per-application figure (about 16 ms) is an upper bound from a large synthetic
  module with cheap types; do not reuse it as a price.
- **Example:** The pair of A-5: `Examples/A/A5Bad.agda` makes 48 per-site applications of `Kit`
  and `A5Good.agda` uses the qualified projection `Kit.d₃ p q`: 0.34 s against 0.27 s, interface
  123 KB against 59 KB (2026-10-12). The memory growth and the cost of re-applying a module named in
  a type are not reproduced small.
- **Evidence:** A frame alone 3.23 s / 700 MB; adding one wholesale application 5.50 s / 1.29 GB.
  Three files with wholesale applications 29.17 s / 2.07 GB (variants walled at 2.3 GB); with
  projections 7.79 s / 1.18 GB. A lemma's type with the full application instead of a local alias:
  8.2 s to 18.5 s (+10.3 s). A generic top-level helper: 1 copied line instead of 28.

### M-9. Do not instantiate a large generic body at a concrete point to state a special case

- **Rule:** Obtain a special case by applying the general theorem (`theorem a₀ …`), not by
  instantiating the generic module at the concrete point; when instantiation is needed, do it once
  in one module and export the results.
- **Why:** The module application elaborates the copies of the generic body's definitions at the
  concrete arguments, and a deep concrete carrier chain dominates the cost. A definition whose type
  re-elaborates a large constructed tree at every module application multiplies it. Agda 2.8.0 does
  not re-check the copied bodies: in a trial, four applications of a module whose body held a
  conversion of about 0.6 s added nothing measurable (0.89 s against 0.92 s, 2026-10-12). The cost
  is inferred to come from the copied types and the application's arguments at the concrete point.
- **Detect:** The instantiation exhausts the heap while the general theorem checks.
- **Do:** Apply the theorem. Lift a heavy definition type into a named top-level definition and
  refer to it by name. State results generically inside the generic module; instantiate generic
  machinery at concrete HIT-dependent types only in exported statements. Seal the shared fiber or
  reading used by both sides.
- **Limits:** Small instantiations at sealed stages were cheap (14-49 ms). The cost depends on the
  body's content class. A fresh consumer re-pays a cost the delivered module paid once in its own
  build.
- **Example:** `Examples/M/M9Bad.agda` obtains one special case by instantiating `Kit` (24 lemmas)
  at the concrete point in a `where` block; `M9Good.agda` applies the lemma `Kit.d₃` at that point.
  Depth 16: 0.34 s against 0.33 s (medians of two runs, 2026-10-12). Not reproduced small: 24 copies
  of small lemmas cost about a millisecond, and the example has no heavy content to copy.
- **Evidence:** An instantiation at a concrete point exhausted 8 GB (exit 251, 696.58 s user); the
  module containing it measured 569.94 s cold for 2,632 lines, 4-5x over its projection of 100-133
  s. A module application at a deep concrete stage cost about 24 s in every frame that mentioned it.
  A generic construction instantiated at a HIT member type ran past 240 s; stated generically, the
  file took 0.84 s. A naming fix turned a heap wall into a passing check.

### M-10. Sharing across module applications is not free

- **Rule:** Keep a duplicate when the shared form needs a conversion that does not hold
  definitionally, and price the duplicate.
- **Why:** A sealed definition copied by two module applications is stuck in both copies, so the
  copies agree by `refl` only through their arguments: at no cost when the arguments are
  syntactically equal, after a full conversion when they are two spellings, and not at all when they
  are distinct variables joined by a path. A point conversion may not reduce in a different context.
  An abstract code field in a record does not reduce where `refl` clauses need a concrete function.
- **Detect:** Deduplicating sealed constants across modules, or merging two copies of a walk, fails
  or yields nothing.
- **Do:** Derive the concrete function from the record when deduplicating a record carrier. Where
  the shared form needs a propositional equation, carry the path or keep each site's copy.
- **Limits:** Design constraints, not timing walls. Deduplication was blocked when duplicates had
  different hypothesis lists and the shared generic form walled. The source development's reading
  that "each seal is bound to its own module application" holds only for arguments that are not
  syntactically equal (`M10Same`).
- **Example:** A module `Walk (t : Tree)` with a sealed `seal = mirror t`, applied twice as `A` and
  `B`, and a shared form `A.seal ≡ B.seal` by `refl`, 2026-10-12 (medians of two runs):
  - `Examples/M/M10Bad.agda` applies it at two variable trees joined by a path. Expected failure:
    `UnequalTerms`, `s != t of type Tree`, exit 42, 0.32 s.
  - `M10Same.agda` applies it twice at `full size`: 0.33 s.
  - `M10Spelled.agda` applies it at `full size` and `full′ size`: 0.95 s at depth 16, one
    conversion of the two trees.
- **Evidence:** Zero measured yield from a sealed-constant dedupe; two copies of a walk kept; one
  record-carrier dedupe 21 % faster once the code function was derived from the record.

### M-11. Bundle a wide hypothesis telescope into one record parameter, if every field is cheap

- **Rule:** Replace a module telescope of dozens of hypotheses with one record-typed parameter
  (opened in the body so use sites are unchanged), provided no field type names a transparent heavy
  construction (R-1).
- **Why:** The telescope is prepended to every definition's stored type and walked by the
  per-definition passes (A-7); repeated telescopes are re-elaborated at every instantiation site. A
  record parameter is elaborated once.
- **Detect:** In `--profile=internal`, `DeadCode` dominates (at small scale `Coverage`,
  `Serialization` and `Typing.TypeSig` grow instead, A-7); in `--profile=definitions` most time is
  `Miscellaneous`, the unattributed share that holds the telescope types and the interface phases
  (A-9); wrappers instantiating 20-40-parameter modules run at 0.15-0.17 s/line.
- **Do:**

  ```agda
  record Facts : Type where
    field f₁ : … ; f₂ : … ; …
  module Frame (h : Facts) where
    open Facts h
  ```
  Change only the parameter shape; do not add a module-application layer with abstract arguments
  (M-7).
- **Limits:** The saving is at instantiation SITES; a module with none gains nothing. The record has
  its own fixed cost (+720, +790, +1,860 ms for growing field counts: positivity, serialization,
  interface instantiation). Where `DeadCode` is 4.4 % of a module the lever is capped and can cost
  more than it returns. Bundling three small restated telescopes saved 0.06-0.34 s inside a 1.5-1.7
  s spread (null). Probes predicted whole-file deltas within 1-3 points at two sites and
  under-predicted a third by 27 points.
- **Example:** The pair of A-7: `Examples/A/A7Bad.agda` has 80 hypotheses in a module telescope
  and 80 definitions, `A7Good.agda` bundles them into one record parameter: 1.56 s and 653 MB
  against 0.62 s and 266 MB (2026-10-12). The field-cost caveat is the pair of R-1: a record field
  of type `Fam (full size)` costs 2.08 s at depth 18 (`R1Bad`), the same type as a module parameter
  0.32 s (`R1Good`), and a record declared over a variable tree and applied outside 0.33 s
  (`R1Param`).
- **Evidence:** DeadCode 13,018 to 95 ms, file 20,958 to 6,421 ms (-69 %); 2,689 to 26 ms, file
  7,243 to 3,726 ms (-49 %); 2,652 to 25 ms, file 5,291 to 2,521 ms (-52 %) (factors 105-138).
  Landed in three modules 62.48 s to 19.76 s (-68 %). A record bundle 99.07 s to 68.85 s and -32
  lines, `Miscellaneous` 65,896 to 31,770 ms; elsewhere -30 s and -34.1 s of `Miscellaneous`. A
  group of top-level assembly modules 219.14 s to 172.17 s (42.72 s after drift).

### M-12. Give each module only the facts its rows use, and keep elaboration frames narrow

- **Rule:** Trim each frame's imports and telescope to what its rows consume, and split a frame that
  binds many hypotheses at once into smaller lemmas with narrower contexts.
- **Why:** Every partial pays for imported facts and telescope entries its rows never use, and the
  frame telescope is re-elaborated. Memory for a frame grows with what it binds (A-11).
- **Detect:** Obligations time out at the same deadline at every concurrency and cap (Q-24);
  `Miscellaneous`, the share billed to no definition (module telescopes and module-application
  arguments, A-9), is most of a block's definitions profile.
- **Do:** Run the heavy object with a hole to measure the frame's floor (Q-23), then trim.
- **Limits:** The restructured result of the 16-hypothesis case was not recorded; the mechanism
  there is the author's diagnosis, not a profile.
- **Example:** `Examples/M/M12Bad.agda` is a frame with 60 hypotheses whose 32 rows use four of
  them; `M12Good.agda` trims the frame to those four. 0.84 s against 0.38 s (medians of two runs,
  2026-10-12). In the bad module's `--profile=internal` the excess is per row and per stored type:
  `Typing` 231 ms against 16 ms, `Coverage` 172 ms, `Serialization` 53 ms. The timeouts and memory
  walls of the evidence are not reproduced small.
- **Evidence:** 69 to 43 facts: 209.82 s to 122.45 s (-41.6 % for a 37.7 % smaller telescope).
  Trimmed frames closed obligations that had timed out four times at 1,800 s, at 4.12 s and 1.67 s
  floors (7.67 s and 9.66 s whole); one of them had consumed 20,313 s across failed attempts. 63 %
  of one block's cost was module-header elaboration. A 16-hypothesis frame ran out of memory four
  times, while families of nine and seven collected at 3.56 s and 3.49 s (722-749 MB).

### M-13. Write one generic frame, kit or binder block instead of per-row copies, and price it

- **Rule:** State an n-way assembly, a block of binders, or a family of per-row frames once as a
  frame generic in its body (parameterized by a tag), instantiate it at the rows, and price the
  frame's lines, parameters and own check time before adopting it.
- **Why:** Each hand-written helper of an n-row walk spells a concrete partial tree, so the full
  tree is normalized once per helper; packing a block of binders directly puts the whole inlined
  body into normal form. A generic frame normalizes each large tree once per statement.
- **Detect:** Per-row frames each pay the same telescope; a hand-written walk of an n-row
  disjunction runs at about 0.08 s/line.
- **Do:** A lift kit over abstract propositions; the mirror direction is one instantiation of the
  kit, not a second copy; build only the direction consumers use. Host a kit in an existing module
  (M-16). Prefer a one-parameter kit hosted where a copy already lives. Split a high-parameter kit
  and share only its low-parameter part. Inside the frame, name a heavy goal type once and refer to
  it by name.
- **Limits:** Every parameterized kit measured net positive in lines; a kit's parameters are paid at
  every site, and savings were priced at call sites only. The assembly part of a generic kit was
  recorded as costing time. The mirror stayed 3x the other direction because its statements carried
  extra facts. A frame also pays for every heavy type it restates: in the example, rows that each
  wrote the goal type in their signatures cost 11.77 s against 2.63 s for rows typed by the named
  goal (single trial run).
- **Example:** In `Examples/M/M13Bad.agda` eight per-row frames each restate the telescope
  `(x : Fam (full size)) (y : Fam (full′ size)) (h : x ≡ y)` and the row type `x ≡ y`; each written
  `x ≡ y` compares the two spellings, sixteen times in all. `M13Good.agda` holds the telescope once,
  names the goal once, and states the eight rows as lines of a body generic in a row tag. Depth 16:
  18.70 s against 2.63 s (medians of two runs, 2026-10-12).
- **Evidence:** Per-row frames paid a 3.6 s telescope thirteen times (about 47 s); one generic frame
  about 5 s. A lift kit 0.07553 to 0.01765 s/line (4.28x; 884 to 387 lines). A six-fold existential
  packed directly ran past 120 s; as a frame generic in its body each reading was one line, file 7.4
  s. Eleven parameters over two sites: +4 lines and +1.23 cold seconds (refused); one parameter over
  five sites: -104 lines and the tree 0.53 s faster. A shared kit made two top-level assembly
  modules +0.85 s slower.

### M-14. Delete unconsumed content and expensive duplicates; price unreached generality by deleting it

- **Rule:** Audit consumers (transitive closure, by reading) and delete sections no one consumes,
  including generality no consumer reaches; deduplicate byte-mirror proofs where hypotheses allow.
- **Why:** Seconds concentrate in a few definitions; unconsumed generality and duplicates pay full
  check time and return nothing.
- **Detect:** One cluster dominates a module; near-identical proofs appear twice in a profile; a
  module takes a general law as a parameter where consumers use two instances.
- **Do:** Profile, then delete. Measure seconds and lines separately for every change.
- **Limits:** A consumer audit does not make consumed content cheaper (a residue of 4,752 of 6,272
  ms remained). Deleting cheap lines buys almost nothing and worsens per-line ratios (Q-18). A row
  once "blocked on interface stability" had zero consumers.
- **Example:** `Examples/M/M14Bad.agda` holds twenty consumed rows and an unconsumed section of
  three definitions, each a conversion between the two spellings at depth 16; `M14Good.agda`
  deletes the section. 2.37 s against 0.34 s (medians of two runs, 2026-10-12).
- **Evidence:** An 86-line section with no consumer held 92 % of a module: 150.2 s to 11.5-11.9 s. A
  dead cluster 8,977 of 10,797 ms; removing its 87 lines: 10,797 to 1,735 ms. General-law sections:
  1,278 lines / 43.26 s to 744 lines / 7.94 s (5.45x, with a construction change). Two byte-mirror
  pairs were 87.8 % of a module (about 387 s proving one theorem twice). Deleting 613 dead lines
  60.57 s to 55.77 s. In contrast, 240 dead lines -0.50 s (noise), 315 lines -11.8 s of 186.43 s, a
  123-line deletion -0.09 s. Two later rounds of cheap deletions were also inside noise: about 130
  dead lines (147.83 s with the round's seals alone against 146.91 s and 147.10 s with the
  deletions too) and 78 duplicated lines (145.79 s against 144.18 s and 144.56 s).

### M-15. Put heavy new content in a new module; split heavy compositions across files

- **Rule:** Land heavy content as a new leaf module that imports the host, split a heavy family
  across separately checked modules plus a small composer that only applies proved results, and
  import compiled machinery rather than re-copying it.
- **Why:** Content elaborated inside a large module competes with the host's live elaboration state,
  and memory accumulates within one process (A-11). As a separate module the host is only loaded as
  an interface; each file elaborates in its own heap window, and a green half's interface survives a
  kill of the other half.
- **Detect:** Identical content walls inside an existing large module but is green as a separate
  module. A where-block applying many row modules walls at a fixed number of rows.
- **Do:** Copy the block into a fresh module and check it there before concluding the content is too
  expensive. Use the fewest partials that fit, because each re-pays the import floor.
- **Limits:** Splitting cannot help when one term alone walls. A split that forces an import cycle
  cannot exist. Position inside a file mattered less than 1 %. The mechanism of the in-host penalty
  was not isolated (inferred).
- **Example:** The pair of A-11: `Examples/A/A11Bad.agda` holds three memory-heavy declarations and
  `A11Good.agda` one of them, the split form: 5.88 s and 682 MB against 2.09 s and 658 MB per
  module (2026-10-12). Not reproduced small: the three declarations cost about three times one, and
  the peak rose 4 %, because the examples' conversions leave little live data behind (A-11). The
  examples do not import one another, so a host and a leaf module are not modeled.
- **Evidence:** A 362-line block cost 860.84 s inside a 6,718-line module (2.378 s/line) and 458.55
  s (1.267 s/line) in a new module; the full 805-line block walled at `-M8g` in place and was green
  at 465.59 s (n=3, spread 0.9 %) as a new module, the host unchanged at 137.36-137.60 s. `CheckRHS`
  843.9 s to 454.5 s, `InterfaceInstantiateFull` 11,162 to 12 ms, `Serialization` 22,468 to 67 ms on
  identical bodies. Rows in one where-block: 3 green 167.60 s, 6 green 209.82 s, 9 wall 259.74 s, 12
  wall 265.18-274.99 s; four partials as modules in one file plus composer walled at 373.50 s; four
  separate files green at 139-162 s each, composer 28.98 s; production files 53.20 s total against
  about 274 s probe-derived. A one-file probe at 85 % of the cap split into halves at 56 % and 48 %.
  Two partials 449 s against four partials 699 s (105 s floor each). Top-level assembly modules five
  times cheaper than probes that re-copied machinery.

### M-16. Do not add or split modules for small savings

- **Rule:** House small kits in an existing module and do not split hot modules to save seconds; sum
  seconds across the tree including any new module's own check.
- **Why:** Header elaboration and dependency-interface loading are paid per module and per
  invocation.
- **Detect:** An 18-line module costs more than half a second, all in `Miscellaneous`.
- **Do:** Split for memory or for blocks worth hundreds of seconds (M-15), not for sub-second wins.
- **Limits:** This and M-15 are two ends of one trade: fixed per-module cost against per-process
  peak memory.
- **Example:** A three-lemma kit and a host of twenty rows, 2026-10-12 (medians of two runs):
  `Examples/M/M16Host.agda`, the host alone, 0.34 s; `M16Good.agda`, the kit housed in the host,
  0.34 s; `M16Bad.agda`, the kit as a module of its own, 0.33 s, nearly all of it the loading of
  its imports. Housing the kit adds nothing measurable; splitting it off adds a whole module check.
- **Evidence:** An 18-line module 0.57-0.65 s. A kit as a new module +1.50 s while its fold site
  saved -0.27 s (noise): tree +1.23 s and +112 lines; the same kind of kit inside an existing module
  cost 0.00 s and the tree went -0.53 s. 73 modules timed one at a time summed 193.85 s against
  133.70 s for the whole tree cold (1.31-1.45x).

### M-17. Choose low fan-out homes for new code; edits are priced by dependents

- **Rule:** Count a module's dependents before adding code to it, and put new lemmas in a new
  sibling leaf rather than in a widely imported base.
- **Why:** Every module that imports the edited one must be re-checked; in a whole-tree check they
  are re-checked in one process, so heap tracks how many dependents re-elaborate (H-8).
- **Detect:** A 10-line addition with no new imports to a foundational module walls the whole-tree
  check even with warm interfaces.
- **Do:** `grep -rl "import <host>" <source root> | wc -l` counts the direct importers; the reverse
  import closure is the real price (T-3). Measure the new module alone before the whole-tree check.
- **Limits:** One comparison of four hosts. The number of import edges added predicted nothing. In
  one later case an attributed wall came from the tree's build state, not the edit (H-8). A
  high fan-out host is acceptable when the edit touches its consumers anyway: hosting a shared
  instance for 56 consumers re-elaborated only about 35 further dependents once (M-7).
- **Example:** A procedure; no pair. In the example project (2026-10-12),
  `grep -rl "import Examples.Common.Tree" Examples | wc -l` gives 193 importers and the same count
  for `Kit` gives 12, so an edit to `Tree.agda` re-checks about sixteen times as many modules.
- **Evidence:** A host with 71 dependents walled at `-M4g` with warm interfaces (166.5 s, 4.38 GiB,
  confirmed not a stale interface) and needed an 8 GB run (192.31 s); a host with 2 dependents
  landed at 21.9 % of a 2 GB cap.

### M-18. Moving code relocates its cost; time the producer and every consumer

- **Rule:** Before and after moving code (extracting shared material, introducing an abstract
  frame), time the producer and all its consumers.
- **Why:** Conversions are paid where the concrete terms meet. A frame moves conversions into the
  blocks that instantiate it. A body-bound cost moves when the body is gutted; a statement-level
  transport cost vanishes when the statement stops naming the construction.
- **Detect:** One module gets faster and another slower after a refactor.
- **Do:** Sum seconds over the cone of the change (Q-15). Gut the producer (`run.sh --gut`) to see
  how much of the remaining cost it carries.
- **Limits:** A split that forces an import cycle is impossible.
- **Example:** A procedure, shown on the pair of S-8. `Examples/S/S8Bad.agda` pays one conversion
  in each of four consumers (9.45 s); `S8Good.agda` moves it into one producer equation `same`
  (2.53 s). `run.sh --gut same Examples/S/S8Good.agda` puts the good module at 0.34 s (exit 42,
  2026-10-12), so the producer carries what remains. The examples do not import one another, so
  producer and consumers share one module here; in a project, time both modules.
- **Evidence:** Extracting shared material: one module 193.16 s to 185.01 s and another +9.9 s. A
  probe arm 21.7 s became 2.72 s in its new home while the cost moved downstream. Moving a consumer
  off a layer cut it 55.0 s (162.80 s to 107.80 s, -34 %, -83 lines).

### M-19. Classical assumptions and principles as module parameters cost almost nothing

- **Rule:** Take axioms such as excluded middle or a separation principle as module parameters
  rather than postulates; one instance at the right level suffices.
- **Why:** A parameter is an abstract variable and never unfolds. It also keeps `--safe`.
- **Detect:** A worry that parameterizing heavy modules over an axiom would slow them.
- **Do:** `(lem : (P : Type ℓ) → isProp P → Dec P)` in the telescope.
- **Limits:** Deep clusters were not exercised in the measured spike.
- **Example:** `Examples/M/M19Param.agda` takes excluded middle as the parameter
  `lem : (P : Type) → isProp P → Dec P` and uses it once; `M19Plain.agda` is the same content
  without the parameter and its one use. 0.34 s against 0.34 s (medians of two runs, 2026-10-12).
  The bad form, a postulate, is excluded by `--safe` and is not written.
- **Evidence:** A slice 43.3 s to 44.2 s (+1.9 %), worst module +5 %. A separation principle as a
  parameter measured to hide no cost.

---

## Part 8. Cubical specifics: paths, transport, ΣPathP, HITs and quotients

In Cubical Agda, `transp` computes on the structure of its motive, and a path lambda is checked at
its endpoints. Both turn paths into normalization requests.

Most examples of this part move values of `Fam (full n)` along the path `full≡full′ n`
(`Examples/Common/Tree.agda`); P-12 uses `Examples/Common/Hierarchy.agda`. Two mechanisms recur in
them and are often larger than the transport itself. First, implicit arguments inferred at a heavy
type: a combinator whose types, family or endpoints are left to inference at `Fam (full n)` costs
seconds, and giving them costs nothing (P-1, P-3, P-11, I-3). Second, comparison by eta: two terms
of a record type that are not syntactically equal, such as an alias and its body, are compared one
projection at a time down to every leaf of the type (P-10). A transport is computed only when
something compares its result.

### P-1. Write a path lambda directly instead of `cong` or `subst` over a dependent motive at concrete heavy types

- **Rule:** Replace `cong (λ p → …) e` and dependent `subst` at concrete heavy types by an explicit
  path lambda composed into at most one non-dependent `subst`.
- **Why:** Cubical `transp` computes the motive's structure instead of treating a proposition
  component as a black box; `cong f p` with a function whose domain carries a heavy presentation
  type forces that presentation. In the example the cost of `cong` and of a dependent `subst` is the
  inference of their implicit arguments at the heavy type, not the dependent motive: with the
  implicits given, both are free.
- **Detect:** A `subst` along an equation whose motive mentions both syntax and its interpretation
  runs for minutes; the identical code over an abstract `X : Type ℓ` takes under a second.
- **Do:**

  ```agda
  -- slow at concrete heavy types
  q = cong (λ p → g (h p)) e
  -- fast
  q = λ i → g (h (e i))
  -- dependent transport: one congruence path, one value-level subst
  r = subst P (λ i → pr (code (p i)) (denote (p i))) x
  ```
  Use named `let` or `where` equations instead of long `subst` megasteps. Rewrite with `cong₂ f`
  only over a SEALED head. Where a combinator stays, give its implicit arguments (I-3).
- **Limits:** A path lambda is itself a normalization request at its endpoints (P-2): in the example
  it pays a comparison by eta at the endpoints that grows with the tree, and `cong` with every
  implicit given is cheaper. The rule's form for `subst` (a non-dependent motive and a path lambda)
  does not help while the implicits are still inferred. Over abstract types `cong` is fine. Which
  form is cheaper depends on what is transparent; measure.
- **Example:** Depth 14, 2026-10-12, with `g h : Fam (full size) → Fam (full size)` and
  `e : a ≡ b`:
  - `Examples/P/P1Bad.agda`: `cong (λ p → g (h p)) e`, implicits inferred: 8.71 s and 1,246 MB.
  - `P1Good.agda`: `λ i → g (h (e i))`: 0.73 s and 186 MB.
  - `P1Implicit.agda`: the bad `cong` with `A`, `B`, `x` and `y` given: 0.32 s.
  - `P1Subst.agda`: `subst (λ p → P (h p)) e x`, implicits inferred: 8.97 s and 1,310 MB.
  - `P1SubstPath.agda`: `subst P (λ i → h (e i)) x`, implicits inferred: 8.87 s.
  - `P1SubstImplicit.agda`: the dependent motive with `A`, `x` and `y` given: 0.33 s.

  Single runs: at depth 10 the bad form took 0.69 s and the path lambda 0.34 s; at depth 16 the path
  lambda took 1.91 s.
- **Evidence:** A `subst` past 300 s to "instant"; more than 6 min per file to about 1.7 s per file
  (well over a 180 s per-definition tripwire before); a reverse inclusion that hung past 180 s in
  several formulations checked in seconds once the shape was fixed.

### P-2. Treat every path lambda as a normalization request; seal the operator it applies

- **Rule:** When a path lambda applies a heavy operator, `λ i → op (p i) (q i)`, make `op` opaque or
  a variable.
- **Why:** The boundary check forces `op` to weak head normal form at both endpoints. A transparent
  projection in a `cong₂` argument normalizes the whole presentation. In the example the endpoint
  `op (p i0)` differs syntactically from the stated `op (full size)`, so Agda unfolds the
  transparent `op` on both sides before it compares arguments; sealed, `op` is stuck, and the
  arguments agree after one reduction of the path.
- **Detect:** Of several structurally identical clauses, one is fatal.
- **Do:** Seal `op` (S-1); carry the path and use path composition instead of `subst` over
  presentation-indexed types.
- **Limits:** None recorded beyond P-1 in the source development. In the example the cost is the
  operator's weak head normal form, which has to evaluate the leaf count of the tree (as in E-12).
- **Example:** In `Examples/P/P2Bad.agda` the path `λ i → op (p i)` at a variable path
  `p : full size ≡ full size` applies the transparent `op t = Even (leaves t)`. In `P2Good.agda`
  `op` is sealed. Depth 18: 2.15 s and 340 MB against 0.33 s and 188 MB (2026-10-12). A gut test of
  the path (`run.sh --gut path`) leaves the bad module at 0.31 s, so the boundary check carries the
  cost.
- **Evidence:** Of ten identical clauses nine were free and one fatal; it differed only in whether
  `op` was sealed. A clause past 400 s (about 675 MB resident, no error) to 3.7 s after sealing.

### P-3. Build a path between pairs as `λ i → (p i , q i)`, not with `ΣPathP` or `cong₂ _,_`

- **Rule:** Write paths between pairs as an interval lambda over the components, and derive value
  equalities from specification lemmas rather than building pair paths.
- **Why:** `ΣPathP` and `cong₂` force unification of the dependent family and implicit type
  arguments against large presentations (the example measures the inference). A path type between
  dependent pairs `(a , pa) ≡ (b , pb)` forces both sides to be normalized.
- **Detect:** A definitions profile bills almost all of a file to one injectivity term.
- **Do:**

  ```agda
  -- slow: ΣPathP (inj (fst s) , inj (snd s))   or   cong₂ _,_ (inj (fst s)) (inj (snd s))
  fast = λ i → (inj (fst s) i , inj (snd s) i)
  -- or read a value equality from a spec: spec .fst ∙ sym w
  ```
  If `ΣPathP` is kept, give it its implicit family arguments and endpoints (I-3).
- **Limits:** Measured at one site; predicted, not tested, for a second file whose `ΣPathP` form
  cost about 187 s cold. In the example the interval lambda is not the cheapest form: it pays a
  comparison by eta at its endpoints (P-1), and `ΣPathP` with the family and the endpoints given
  costs less (`I3Good`, 0.34 s at the same depth). The lambda's advantage is that it has nothing to
  infer.
- **Example:** Depth 14, 2026-10-12, a path `x ≡ y` in `Fam (full size)` from component paths `p`
  and `q`:
  - `Examples/P/P3Bad.agda`: `ΣPathP (p , q)`, implicits inferred (the bad form of I-3): 8.33 s
    and 1,199 MB.
  - `P3Cong2.agda`: `cong₂ _,_ p q`, implicits inferred: 8.18 s and 1,308 MB.
  - `P3Good.agda`: `λ i → (p i , q i)`: 0.73 s and 186 MB.
- **Evidence:** `ΣPathP` 160,042 ms; `cong₂` 161,723 ms; the interval lambda below the 10 ms
  threshold (about 90x); the probe 202.45 s to 2.23 s (final form 2.03 s). A pair-path hang removed
  by rewriting the step.

### P-4. Carry an equivalence of propositions as two directions, not as a path

- **Rule:** State respect lemmas with two-direction hypotheses (`A → B`, `B → A`) instead of `A ≡ B`
  between propositions built from concrete data, and build paths (for example with `⇔toPath`) only
  at variable leaves.
- **Why:** The path former at concrete leaves normalizes and compares both sides; the two
  implications alone are cheap.
- **Detect:** Building one path between two concrete propositions costs minutes while each direction
  costs a second or two.
- **Do:** Prove set identities membership-wise, as two named directions.
- **Limits:** The hazard is specific to concrete leaves. Named continuations with written payload
  types were necessary but not sufficient. A later plan predicted this shape at another site; it had
  to be re-measured there.
- **Example:** In `Examples/P/P4Bad.agda` the propositions `Fam (full size)` and
  `Fam (full′ size)` are related by `hPropExt` from their two directions, and a consumer transports
  along the path; in `P4Good.agda` the consumer applies the direction it needs. Depth 16: 0.34 s
  against 0.32 s (2026-10-12): not reproduced small, because with every implicit argument given
  neither form compares the two propositions. A first version wrote the directions as
  `subst Fam (full≡full′ size)` without its endpoints; both modules then ran past the 180 s cap at
  6.9 GB, for the reason shown in P-5.
- **Evidence:** 386 s for one atom shape against less than 2 s per direction; the whole batch 386 s+
  to 1.9 s; semi-concrete formulas with variable leaves cost 17 ms as paths.

### P-5. Do not transport heavy predicates along equations at concrete sites; take the fact from its producer

- **Rule:** Avoid `subst P e` when `P` unfolds to a Π type or an evaluator over a concrete heavy
  value; take the fact the producer already hands over at its own site, keep transports
  non-dependent, and abstract the SOURCE of a transport so the statement stops naming the
  transparent construction.
- **Why:** Under `--cubical`, `subst P e` is a `transp` across the family `P`; when `P` unfolds over
  a concrete heavy set, the elaborator transports across the whole set. A `subst` redex in body
  position, or a motive that restates an evaluator type under a binder, multiplies the cost. `cong
  fst` families make the elaborator reduce the family endpoints into the goal.
- **Detect:** A lemma that is green at a variable walls at its only real argument. A single `subst`
  alone in a file exhausts the heap.
- **Do:** Let the equality carry only what has no other source. Pass neutral witnesses obtained by
  pattern splitting instead of `subst` redexes. Write transport families as explicit lambdas with
  annotated helpers. Keep the legs of a pipeline as separate definitions. For index transports,
  parameterize the source (M-2).
- **Limits:** An explicit-equation "subst bridge" was void at a site where the conversion was
  elsewhere. "State the reading directly at target coordinates" was suggested and not tested. A
  body-bound cost MOVES when the body is gutted; a transport cost VANISHES when the statement stops
  naming the construction. A sealed-alias cure from another site transplanted at exactly zero here.
  In the example the cost is not the transport's computation but the elaboration of a `subst`
  written as a function: its endpoints are solved by inverting the constructor-headed family
  through the concrete tree (I-1). A transport whose result is compared at the target is computed,
  but the comparison costs nearly as much without any transport (trials at depth 14: 4.53 s with the
  transport, 4.10 s for the producer's value behind an alias; P-10).
- **Example:** Depth 8, 2026-10-12:
  - `Examples/P/P5Bad.agda` defines `there = subst Fam (full≡full′ size)`, alone in the module,
    eta-contracted and with the endpoints of the equation inferred: 4.38 s and 347 MB.
  - `P5Good.agda` takes the reading the producer hands over at the site, `prod (full′ size)`:
    0.32 s.
  - `P5Applied.agda` writes the same `subst` applied to its argument, so the endpoints are solved
    from the equation: 0.32 s.

  Single runs of the bad form took 1.33 s at depth 7 and 17.68 s at depth 9, about 4x per level.
- **Evidence:** `subst` of a predicate at a concrete carved set: more than 240 s (and a 600 s, 2.6
  GB file wall) against 2.66 s without it and 2.81 s at a variable. A body-position `subst` redex:
  2.1 GiB wall in 80-103 s against 2.02 s neutral. One transport of an evaluator hypothesis along
  two coordinate equalities, alone in a file: 4 GB cap exhausted at 1,454.50 s (5.25 GB peak). A
  `cong fst` family walled 13 times at 199-301 s; an explicit-lambda family was green (105.82 s,
  1.96 GB). Parameterizing a transport's source: 29.1 s to 2.3 s; a limit half 0.270 to 0.014 s/line
  (41.21 s to 11.22 s for 7 lines).

### P-6. Move data along a projection path; never transport a whole statement through a heavy carrier

- **Rule:** When a statement reads an argument only through one projection, rebuild the structure at
  the new value by composing paths at that projection, instead of transporting the statement along a
  path of the whole argument.
- **Why:** Transporting the statement pushes the path (for example a `funExt` path) through the
  carrier's presentation, which can force a definite description or the whole HIT structure.
- **Detect:** `subst (Stmt δ) (funExt …)` is free at one carrier and catastrophic at another.
- **Do:** Compose paths at the `fst` level (a few lines). A full-pair `refl` that walls can be green
  as a projection-wise shape.
- **Limits:** Transporting a conversion's output inside a Σ in a heavy evaluator frame walled in
  every shape tried at a 4 GB cap (two `subst`s, one compound `subst` over `ΣPathP`, the assemblies;
  1,261-1,725 s, peak 5.15-5.55 GB); every cell without the transport was green. No cure was found
  at that cap; the remaining choices were architecture or a larger heap.
- **Example:** `Examples/P/P6Bad.agda` transports a statement that reads only the first projection
  of a pair in `Σ Tree Fam` along `ΣPathP (full≡full′ size , famPath)`, every implicit given;
  `P6Good.agda` moves it along `full≡full′ size` in the family of the projection. Depth 18: 0.33 s
  against 0.33 s (2026-10-12): not reproduced small, because nothing compares the transported
  statement, so neither transport is computed.
- **Evidence:** Killed at 9.0 GB RSS in 1 min 55 s, then 19.3 s at 1.00 GiB with the projection
  rebuild; bisection slices 3.20, 18.53, 18.80, 18.79 s, then 9.0 GB.

### P-7. Lower the dimension when the heavy thing is a transported type

- **Rule:** When a transport of a heavy higher inductive or structured type hangs, build the path at
  a lower level whose motive does not mention the heavy type: drop to the underlying values,
  transport along the light first-projection path, and lift back.
- **Why:** `opaque` on a value cannot stop transport from computing on a type.
- **Detect:** Transport along a path of types hangs; sealing does not help.
- **Do:** Work at the level of carriers, then reassemble.
- **Limits:** Qualitative, imported from an antecedent project's playbook. Requires a lower-level
  representation to exist.
- **Example:** `Examples/P/P7Bad.agda` moves `x : Fam (full size)` by a transport along the path of
  types `cong Fam (full≡full′ size)`; `P7Good.agda` changes only the tree and rebuilds the value at
  the target with the producer `prod`. Depth 18: 0.32 s against 0.32 s (2026-10-12): not reproduced
  small, because a transport is computed only when something compares its result (P-8 to P-10).
- **Evidence:** None recorded beyond the playbook.

### P-8. Keep computed paths out of type families: use `J` with a motive that does not name the path

- **Rule:** When a computed path must appear in a dependent family (for example inside nested
  `ΣPathP` proving a Σ type is a proposition), use path induction with a motive that abstracts the
  endpoint, so the path is only applied, never normalized.
- **Why:** Placing the computed path inside the family makes the elaborator normalize a lemma's
  projection at a path argument, which unfolds membership through the presentation's eliminator and
  a concrete well-founded record.
- **Detect:** A propositionality proof built with nested `ΣPathP` runs for minutes.
- **Do:**

  ```agda
  Mot : (m″ : S) → m ≡ m″ → Type ℓ
  Mot m″ _ = …
  atSame = J Mot base      -- the remaining family sits at a fixed m, stuck on variables
  ```
- **Limits:** The author kept the seals tried before `J` without re-measuring whether they were
  still needed: a seal is a measurement, not a habit. The example's bad figure equals that of a
  comparison by eta alone at the same depth (`P10Alias`), so it does not separate the computation of
  the transports from the comparison.
- **Example:** In `Examples/P/P8Bad.agda` `transport-filler` builds a dependent path over the family
  `λ i → Fam (full≡full′ size i)`, which names the computed path, and its stated endpoint
  `subst Fam (full≡full′ size) x` is compared with the filler's transport. In `P8Good.agda` the same
  dependent path is proved once at a variable endpoint `t` and a variable path `p`, as for `J`, and
  applied to `full≡full′ size`. Depth 18: 3.53 s and 275 MB against 0.34 s and 186 MB (2026-10-12).
  Single runs of the bad form: 0.37 s at depth 12, 1.10 s at depth 16.
- **Evidence:** More than 570.93 s unsealed; one seal more than 239.41 s (2.4x, not a cure); a
  second seal more than 10 min; with `J` 2.53 s, the full file 4.78 s (median 5.30 s). Equality
  induction replacing a mutual structural walk cured a 2 GB heap kill.

### P-9. Never put a transported proof term in a compared statement; take it as a variable hypothesis

- **Rule:** When a statement needs a membership or other proof at a concrete index, take it as a
  hypothesis variable of the same proposition type rather than writing a transported proof term in
  the statement.
- **Why:** Checking the body puts the transported proof in a conversion position and unfolds the
  index's union tower under it. At variable indices the same lemma checks in milliseconds, so the
  trap fires at the consumer, not the definition.
- **Detect:** Appending one section takes a file from seconds to killed; all-explicit arguments
  still wall (so it is not a meta search).
- **Do:** `(xα : ⟨ x ∈ S α ⟩) → …`. The statement gets stronger and the transport moves to call
  sites, where it is never compared. Mark the site with a `-- perf:` comment.
- **Limits:** As in P-8, the example's bad figure equals that of a comparison by eta alone at the
  same depth.
- **Example:** In `Examples/P/P9Bad.agda` the statement `Q (subst Fam (full≡full′ size) x)` is
  proved by a hypothesis of type `Q (transport (λ i → Fam (full≡full′ size i)) x)`, the same
  transport in its other spelling. In `P9Good.agda` the statement takes the transported value as a
  variable `y`, and a call site instantiates `y` with the transport. Depth 18: 3.55 s and 275 MB
  against 0.32 s and 186 MB (2026-10-12).
- **Evidence:** More than 600 s (killed; deletion-bisected to one lemma: 35 s, 10 s, killed at 120
  s) to 10 s for the section and 2.56 s for the file.

### P-10. Avoid transport round trips and transports along equalities between large types

- **Rule:** Do not `subst` out along an equation and back along its `sym`, and do not transport
  along an equality between two large evaluated types; read the field at a definitionally shifted
  index instead.
- **Why:** The round trip typechecks when the target is a proposition but buys nothing and drags a
  hypothesis along; a transport between large types compares them.
- **Detect:** A visible round trip in one line; a single `subst` at `sym (eq …)` walls.
- **Do:** Read at the shifted index with no conversion (the file then depends on that reduction
  staying definitional).
- **Limits:** The second case is a suspect, not a bisected cause. In the example the round trip
  costs nothing by itself: an alias of `x` with no transport costs the same. Two terms of a record
  type that are not syntactically equal, here an alias and its body, are compared by eta one
  projection at a time down to every leaf of the type before the alias is unfolded (inferred from
  `P10Alias`); at a type with a large normal form, any alias in a compared position pays that walk.
- **Example:** Depth 18, 2026-10-12, a consumer whose type names the reading:
  - `Examples/P/P10Bad.agda`: the reading is `x` transported along `full≡full′ size` and back along
    its `sym`: 3.55 s and 275 MB.
  - `P10Good.agda`: the consumer reads `x` itself: 0.33 s and 186 MB.
  - `P10Alias.agda`: the reading is an alias `back = x`, with no transport: 3.57 s and 275 MB.
- **Evidence:** One `subst` at a `sym` plus one application died at 790.94 s at `-M4g`.

### P-11. Do not run injectivity inline on composite truncated witnesses; factor it into small lemmas

- **Rule:** Make a reading lemma return the value equality directly, and push injectivity uses into
  small shared lemmas that are composed, rather than applying an embedding's injectivity inline to a
  composite path built from two fiber witnesses.
- **Why:** Inline, Agda normalizes the embedding's presentation while typing the composite; if the
  composite is ill-typed it may grind instead of failing fast (C-30).
- **Detect:** One conjunct runs for hours without heap exhaustion.
- **Do:** Two small lemmas (`val-cong`, `val-inj`, six extra lines) composed.
- **Limits:** A long run may hide a type error. Build incrementally. In the example the factoring
  alone changes nothing: the cost is the inference of the injectivity hypothesis's implicit
  arguments at the heavy domain, which the small lemmas pay as well when the hypothesis is passed
  as it is; eta-expanding it before passing it (I-5) or giving its implicits inline removes the
  cost. Truncation is not modeled.
- **Example:** Depth 12, 2026-10-12, an embedding `e : Fam (full size) → Tree` with
  `inj : {u v : Fam (full size)} → e u ≡ e v → u ≡ v` and two fiber witnesses `u` and `v`:
  - `Examples/P/P11Bad.agda`: `inj (snd u ∙ sym (snd v))` inline: 2.20 s and 411 MB.
  - `P11Good.agda`: two small lemmas at an abstract domain, applied to `inj`: 2.21 s and 412 MB.
  - `P11Expanded.agda`: the same lemmas applied to `λ {u} {v} → inj {u} {v}`: 0.33 s and 185 MB.

  Not reproduced small. Trials: the inline form with `inj {fst u} {fst v}` 0.32 s; the lemmas with
  their domain given but `inj` passed as it is 2.19 s; at depth 18 both the bad and the good module
  ran past a 60 s cap at 6.7 GB (single runs, not re-run, H-6).
- **Evidence:** A 684-line probe ran 11,034 s (3.06 h) without finishing; bisection put it in one
  conjunct (1,810 s under a 30-minute cap). The 512-line file then took 15.0 s mean (14.7-15.6 s, 3
  cold runs). A sibling whose reader returned `fst x ≡ fst y` directly took 1.72 s.

### P-12. Treat the member type of a HIT- or quotient-presented set as heavy

- **Rule:** Assume the type of members of a HIT-presented set (one kernel quotient per construction
  layer) is a heavy presentation: keep it out of `with` scrutinee types, out of compared statement
  types at constructed arguments, and out of index extraction.
- **Why:** Membership and the member type both unfold the presentation; a quotient over a Σ over
  another quotient cannot compute indices or paths for an open term. The member type is heavy even
  at a variable set: a `with` on a member of a variable set did not finish in the example
  (inferred: the member type is defined by elimination on the set, so its normal form at a variable
  carries the eliminator's whole methods, and `with` normalizes the scrutinee's type and the goal,
  E-2).
- **Detect:** Hangs at `with x` where `x` has a member type; out-of-memory on fiber extraction; cost
  proportional to construction layers.
- **Do:** See E-2, C-10, C-20. Prove pair facts over concrete pairs, whose representation does
  compute. Seal operations on the HIT at birth (S-1), and seal the member type where a `with` must
  see it.
- **Limits:** Generic: the same applies to any type whose normal form is a deep quotient tower.
- **Example:** 2026-10-12, at a variable base `x`:
  - `Examples/P/P12Bad.agda` reads a member of `sucV (sucV (sucV x))` as a member of
    `iter 3 sucV x`, so the statement compares the member types of two spellings of one stage:
    13.95 s and 281 MB (at two layers 0.90 s, single run).
  - `P12Good.agda` states the same with the tower step sealed at birth, `sucVₛ`: 0.59 s.
  - `P12WithSealed.agda` splits with `with m` on a member of a variable set, at a goal that names
    the member type through the opaque `Member`: 0.60 s.

  Trials, not kept (H-6): the same `with m` at the transparent goal `Pres (iter 2 sucV x)`, and at
  `Pres y` for a variable set `y`, ran past a 90 s cap at 7.3 GB; at the goal `Unit`, with only the
  scrutinee of type `Pres y`, it ran past a 30 s cap.
- **Evidence:** `with` on a member-typed variable hung against 2.3 s at the plain carrier. A module
  whose types named the member type of a successor ran at 0.5-1.1 s/line against a 0.05 tree
  average.

---

## Part 9. Termination and accessibility

These rules are about shape more than cost: a recursion written in the right shape is accepted by
the termination checker and stays cheap, and one written in the wrong shape is rejected. The
examples use the accessibility predicate `Acc` and its projection `access` from the cubical
library's `Cubical.Induction.WellFounded`, with the order `_<_` on ℕ or an abstract relation. The
rejected forms are expected failures, and every example checks in well under a second.

### W-1. Do not alias accessibility constructors with at-patterns; split nested accessibility into outer and inner recursions

- **Rule:** Avoid at-pattern aliases of `acc`, and write nested accessibility eliminations as an
  outer and an inner recursion.
- **Why:** An at-pattern alias reconstructs the term and loses the equality the termination checker
  needs. In the example the alias `am@(acc rm)` appears in the rejected call as `acc rm`, and the
  checker does not reduce `access (acc rm) m′ p` to the smaller `rm m′ p`.
- **Detect:** The termination checker rejects an otherwise structural descent.
- **Do:** Outer recursion on one accessibility proof, inner recursion on the other. Read smaller
  proofs from the matched constructor's function (`rm m′ p`), never through a projection.
- **Limits:** A correctness and shape rule; the resulting code was also cheap. Agda 2.8.0 accepts an
  alias that is only passed on unchanged (`W1Alias`); what it rejects is a smaller proof read back
  through the alias.
- **Example:** A lexicographic recursion on two indices, 2026-10-12 (medians of two runs):
  - `Examples/W/W1Bad.agda` takes both accessibility proofs in one function and reads the outer
    one back with `access am m′ p`. Expected failure: `TerminationIssue` with the problematic call
    `f m′ n′ (access (acc rm) m′ p) (<-wellfounded n′)`, exit 42, 0.40 s.
  - `W1Alias.agda` uses the alias only to pass the outer proof on in the inner call: accepted,
    0.41 s.
  - `W1Good.agda` writes an outer recursion on the first proof and an inner recursion on the
    second, with no alias: 0.41 s.
- **Evidence:** The resulting module: 279 lines at 1.1 s.

### W-2. Recurse on accessibility of the transitive closure when the descent is several steps

- **Rule:** When a child sits several relation steps down, build accessibility of the transitive
  closure once, with a mutual pair whose two-argument descent the checker accepts, and recurse on
  that.
- **Why:** Composing accessibility projections is rejected by the termination checker: the
  projection of a smaller proof is a function call, not a smaller term.
- **Detect:** Multi-step descent rejected.
- **Do:** A mutual `accTC` and `goTC`.

  ```agda
  accTC : Acc R x → Acc TC x
  goTC  : ((z : A) → R z x → Acc R z) → TC y x → Acc TC y
  accTC (acc r)     = acc (λ y t → goTC r t)
  goTC r (one p)    = accTC (r _ p)
  goTC r (more p t) = access (goTC r t) _ (one p)
  ```
- **Limits:** None recorded.
- **Example:** A recursion whose calls go to grandchildren, at an abstract relation `R`, 2026-10-12
  (medians of two runs):
  - `Examples/W/W2Bad.agda` recurses on `Acc R` and reaches a grandchild through
    `access (r y q) z p`. Expected failure: `TerminationIssue`, exit 42, 0.13 s.
  - `W2Good.agda` defines the closure `TC` with constructors `one` and `more`, builds
    `Acc TC` from `Acc R` by the mutual pair above, and recurses on it; a grandchild is the single
    closure step `more p (one q)`: 0.16 s.
- **Evidence:** A 1,235-line module at 4.8 s cold.

### W-3. Write well-founded recursion by size, with nested accessibility, inside a module carrying the outer hypothesis

- **Rule:** For well-orders over finite trees, use strong induction on size with nested
  accessibility inductions inside each size class, built as a module that carries the outer
  hypothesis, and drop termination measures Agda does not need; seal the result (S-5).
- **Why:** Every obligation stays local; nothing concrete enters conversion.
- **Detect:** A design choice, measured as the cheapest module in its set.
- **Do:** Parameterize the inner recursion by the outer induction hypothesis.

  ```agda
  module Inner (m : ℕ) (ih : (m′ : ℕ) → m′ < m → (n : ℕ) → Q m′ n) where
    inner : (n : ℕ) → Acc _<_ n → Q m n
    inner n (acc rn) = step m n ih (λ n′ q → inner n′ (rn n′ q))
  ```
- **Limits:** One module. Never compare two copies of a recursion by `refl` (C-24, E-7).
- **Example:** A lexicographic recursion on two indices, 2026-10-12 (medians of two runs):
  `Examples/W/W3Bad.agda` carries a fuel argument that bounds the outer index, with an arithmetic
  obligation at every outer call and a refuted base case; `W3Good.agda` uses the library's strong
  induction for the outer index, the module `Inner` above for the inner one, and seals the result
  with its computation law. 0.41 s against 0.41 s. Not reproduced small: both forms are cheap at
  this size, and the example shows the shape. The cost of an unsealed recursion that consumers
  compute is the pair of S-5.
- **Evidence:** 0.008 s per obligation (0.10x the benchmark); a tree-order module 279 lines at 1.1
  s.

---

## Part 10. Memory and the GHC runtime

The example project runs every check at the fixed cap `-M8g` and reports each process's peak
resident memory, so the rules that compare caps (H-3, H-4, H-5) keep their evidence only. Most
runtime rules are procedures; the runner implements several of them, and their Example fields say
which. The heaviest examples peak at about 2 GB (`A6Bad` at depth 20, H-11), far below the cap.

### H-1. Run every Agda process under a hard GHC heap cap

- **Rule:** Always set `GHCRTS` with `-M<n>g` so a runaway dies with "Heap exhausted" (exit 251)
  instead of OOM-killing the machine.
- **Why:** Without `-M`, a runaway typecheck grows until the OS kills it and others. On macOS
  `ulimit -v` is ignored; the RTS flag is the lever.
- **Detect:** Machine-wide OOM crashes; reboots.
- **Do:** `GHCRTS="-A64m -I0 -M8g" agda …` for single checks. Enforce caps by mechanism (a memory
  gate, a watchdog), not by a launcher flag an agent can omit. Give Agda a writable interface
  directory.
- **Limits:** A cap converts a crash into a wall; it does not make the term fit. Long CPU-bound
  hangs never reach the cap (H-11): also use kill timers.
- **Example:** A procedure; no pair. The runner starts every Agda process with
  `GHCRTS="-A64m -I0 -M8g"`, so a runaway example ends with exit 251 instead of exhausting the
  machine. A trial for R-1 with forty field types naming trees of depth up to 40 exhausted the 8 GB
  heap in 42 s and exited 251 (2026-10-12, A-7); nothing else on the machine was affected.
- **Evidence:** Four concurrent unguarded processes on a 64 GB machine; one climbed past 5.8 GB and
  the machine crashed, killing all four. A comprehension-over-union lemma drove the checker past 30
  GB.

### H-2. Keep `-A64m -I0`, record the exact `GHCRTS`, and verify the effective value

- **Rule:** Run with the full flag set (allocation area and idle GC settings, not only `-M`), record
  the exact `GHCRTS` string with every timing, and verify what the process actually received.
- **Why:** The GC flags, not the cap, decide speed for healthy modules. An inherited `GHCRTS`
  overrides a Makefile `GHCRTS ?=` default.
- **Detect:** A cold run "regresses" after an unrelated change.
- **Do:** `env | grep GHCRTS`; use `env -u GHCRTS` or an explicit `GHCRTS=…` in scripts.
- **Limits:** Compare only like with like (Q-15).
- **Example:** A procedure; no pair. The runner sets `GHCRTS` itself instead of inheriting it, and
  appends the exact value to every line of `results.tsv`, beside `agda_procs` (Q-13), so each
  recorded figure carries its runtime flags.
- **Evidence:** Bare `-M16g` 163.49 s against `-A64m -I0 -M16g` 133.69 s on one tree (22.3 %). An
  inherited `-M8g` would have replaced a Makefile's `-M16g`.

### H-3. Resident memory exceeds the `-M` cap; budget about 1.35x per process

- **Rule:** Size machines, watchdogs and concurrency on peak RSS of about 1.1x to 1.4x the heap cap
  per Agda process, plus the OS.
- **Why:** `-M` bounds the GHC heap only. GC copying overhead and the allocation area come on top.
- **Detect:** Processes capped at `-M4g` peak at 5 GB or more.
- **Do:** Put any external RSS limit above the cap (H-10).
- **Limits:** For healthy modules the cap never binds.
- **Example:** None. The examples run at the fixed cap `-M8g` and peak far below it (at most about 2
  GB), so the cap never binds and the ratio of resident memory to the cap is not reproduced.
- **Evidence:** Under `-M8g`: 8.28-9.69 GB at walls, 10.86-11.05 GB maximum resident at "Heap
  exhausted" in nine runs (10.99 GB peak footprint). Under `-M4g`: 4.80-5.8 GB (walls at 5.19-5.55
  GB). Under `-M2g`: 2.4-2.7 GB at walls, 0.70-0.85 GB for greens.

### H-4. The cap does not change a measurement when residency is small, but a term's need depends on the cap

- **Rule:** Treat runs at different caps as the same instrument only when peak residency is far
  below the cap, and never escalate a cap on an extrapolated overage.
- **Why:** Below roughly 30 % of the maximum heap, GHC never starts compacting collection, so `-M8g`
  and `-M16g` measure the same (inferred from measurements, not from GHC's source). With a larger
  cap the collector collects later, so a term that walled at one cap can wall again at a larger one.
- **Detect:** A term that walled at `-M2g` at 2.62 GB walls again at `-M4g`.
- **Do:** Record the cap with every figure; compare across caps only for small residencies.
- **Limits:** When residency approaches the cap, `-M` changes GC behaviour.
- **Example:** None. The runner's cap is fixed, so all example figures come from one instrument; a
  comparison across caps needs runs that the project does not make.
- **Evidence:** A 17,000-line closure peaked at 1.18-1.26 GiB: `-M8g` and `-M16g` were the same
  instrument. `-M8g` against `-M16g`: 43.26 s against 41.36 s (4.6 %, cap plus drift). A term walled
  at `-M2g` (2.62 GB) and again at `-M4g` after 868.86 s.

### H-5. A larger `-M` rarely rescues a term whose memory explodes

- **Rule:** If a wall persists after one deliberate cap increase, treat the shape as futile on that
  machine and restructure.
- **Why:** The memory use grows without bound; a larger cap only moves the failure point. A unifier
  that blocks is not cured by more heap.
- **Detect:** Walls at every cap tried.
- **Do:** Restructure or shelve (H-6).
- **Limits:** One machine, one module family; no heap profile taken.
- **Example:** None. A wall that persists across caps needs a larger cap than the project uses; the
  walls met while writing the examples were handled by H-6 instead.
- **Evidence:** `-M4g` walled at 217 s, three times; at `-M8g` an external watchdog killed it at
  about 7.1 GB after 59 s and 70 s (under heavy pressure and with 63 % free alike). Its split
  successors also walled; a related task's heavy successor ran 62 minutes without closing.

### H-6. A heap wall is a resource fact: never re-run the same bytes

- **Rule:** On exit 251, stop; then check stale interfaces (Q-9), levels (I-4) and layout (M-15),
  and otherwise bisect, split or restructure and re-test the new shape under the SAME cap.
- **Why:** Elaboration is deterministic; a re-run with the same term, cap and import slice uses the
  same memory.
- **Detect:** Automated escalation re-runs a probe and hits the same wall.
- **Do:** Park the task, keep its bisection artifacts (T-8), and record peak RSS. Raise the cap
  deliberately only as a last resort.
- **Limits:** Localizing a wall does not always yield a cure at that cap (P-6). Heap walls can
  arrive fast (8 GB in 55 s).
- **Example:** A procedure; no pair. The walls met while writing the examples were each recorded
  once and not re-run: the forty-field record of R-1 (exit 251 after 42 s), `I1Bad` at depth 14 (a
  heap wall after 125 s), and two modules of P-5 at depth 16 (past the 180 s cap at 6.9 GB). Each
  rule's example was then written at a smaller size (2026-10-12).
- **Evidence:** One task walled four times in 39 minutes before its attempt limit. Thirteen tasks
  parked on exit 251 in one week. In 1,215 acceptance records, 23 were heap walls (caps 2-8 GB) and
  30 were timeouts or kills. Three tasks used 88 % of all measured Agda seconds (45,855 s); 20 runs
  sat at the 1,800 s cap (79 % of measured seconds).

### H-7. Peak memory is a per-process high-water mark: measure the frame floor and split heavy frames into modules

- **Rule:** Measure a file's frame floor (all bodies holed) and its peak RSS first; if the floor
  sits near the cap, the frame is the defect, so split it into separate modules or processes rather
  than trying more shapes at the same cap; count heavy terms per file, not fields or lines.
- **Why:** The live set is not released between top-level definitions (A-11). An obligation and its
  certification in one file compound.
- **Detect:** Every split into top-level definitions walls at the same peak. A suspected term is a
  hole in every walling shape.
- **Do:** Put an obligation and its certification in separate modules. Use hole-shielding to
  exonerate suspects.
- **Limits:** When the pieces' live data must coexist (a composition), splitting does not help: a
  composition whose pieces each fit alone walled with its body holed (1,581-1,673 s, 4.79 GB at
  `-M4g`).
- **Example:** The pair of A-11: three declarations whose positivity checks each normalize a type
  with 2^18 factors in one module, `Examples/A/A11Bad.agda`, against one of them, `A11Good.agda`:
  5.88 s and 682 MB against 2.09 s and 658 MB (2026-10-12). The peak is set by the heaviest
  declaration. A frame floor is measured with `run.sh --gut NAME` (Q-23). Not reproduced small: no
  example's floor is near the cap, and the peak grew only 4 % across the three declarations.
- **Evidence:** A frame at 1.43-1.79 GB walled at 2.55-2.68 GB in four different splits (198-337 s).
  A frame with a hole body at 1.62 GB (75.5 % of a 2 GB cap) walled in six shapes at 348-530 s with
  the suspect holed in each.

### H-8. A whole-tree check in one process accumulates heap; check the new module alone first

- **Rule:** Check a new or edited module alone first and record its peak RSS and seconds; run the
  whole-tree check separately, with a same-session control at the unedited head, before attributing
  a whole-tree wall to the edit.
- **Why:** One process elaborating many modules accumulates heap, and how much is re-elaborated
  depends on how warm the build is and on how many dependents the edit invalidates (M-17).
- **Detect:** A whole-tree check walls at the heaviest downstream module after a small edit.
- **Do:** Never make a whole-tree check the first action under a tight cap.
- **Limits:** An earlier control figure came from a machine and build state that could not be
  reproduced.
- **Example:** Not reproduced small. The runner checks one example per process, which is this rule's
  first step. The nearest model is the A-11 pair (three heavy declarations in one process against
  one), whose peak rose only 4 %.
- **Evidence:** A 33-line edit "walled" the tree at 217.07 s and 196.66 s against a 111.91 s
  control; re-measured, the pristine head also walled (256.38 s cold, 125.40 s one step warm), and
  only an almost fully warm tree closed (18.67 s): the edit's marginal cost was zero. The unmodified
  tree walled at a 2 GB cap (1.88 GB, 12.93-19.32 s) and passed with more room (2.60-2.62 GB,
  14.52-28.62 s). A cold full build held 7.23 GB resident under `-M8g`. A task whose first action
  was a whole-tree check walled in 18.79 s; the module alone took 4.68 s at 890 MiB.

### H-9. Measure an import ladder before blaming the term; build heavy dependency chains one module per process

- **Rule:** Add imports one at a time and record peak RSS at each rung; elaborate a chain of heavy
  dependencies one module per process before checking a consumer; never import chains of scratch
  modules into a landing.
- **Why:** Loading interfaces brings in their whole transitive closure, and importing an uncompiled
  chain re-elaborates it inside the measuring process.
- **Detect:** A frame with no term of its own exhausts the heap. A small module walls within seconds
  with no output.
- **Do:** Import compiled, stable library modules. Restate a small needed type or fact rather than
  importing a heavy chain that defines it (but see T-14 for when importing is required).
- **Limits:** A floor that includes a cold dependency chain prices the chain too (1.76-2.56 GB and
  17-235 s in several tasks).
- **Example:** An import ladder of three modules with no content, then the runner's floor, which
  imports everything the examples import. Medians of two runs, 2026-10-12:
  - `Examples/H/H9Prelude.agda`, the cubical prelude: 0.06 s and 106 MB.
  - `H9Tree.agda`, plus the natural numbers and `Examples/Common/Tree.agda`: 0.30 s and 185 MB.
  - `H9Hierarchy.agda`, plus `Examples/Common/Hierarchy.agda`: 0.60 s and 233 MB.
  - `Examples/Floor.agda`: 0.62 s and 239 MB.

  Each rung is the floor of an example with that import list, so a good example at 0.30 s or
  0.60 s is at its floor (Q-10). The walls of uncompiled chains are not reproduced: the runner keeps
  every dependency warm.
- **Evidence:** An eleven-module warm closure peaked at 605 MiB of 2 GB (29.5 %) in about 3 s, so
  the walls lived in the modules' own elaboration. Importing a 14 s probe module plus a forced
  whole-tree check walled four landings at 14-19 s under 2 GB. A scratch chain of six modules walled
  on the frame alone (63.18 s, 1.91 GB); restating two types 3.67 s and 740 MB. One link over the
  base 5.82 s at 858 MB; one predecessor 37.28 s and 1.9 GB. A chain elaborated one module per
  process was green at each step (1.41-2.84 s).

### H-10. Keep an RSS watchdog above the heap cap, consistent with it, and keyed to swap and pressure

- **Rule:** If you run an external memory watchdog, set its per-process threshold above the largest
  `-M` cap in use, change cap and watchdog together, add a total-RSS ceiling across all Agda
  processes, and trigger on swap in use and kernel memory-pressure level rather than on a
  free-memory percentage.
- **Why:** RSS exceeds the cap (H-3). A watchdog sized to an older tier kills every process of a
  newer tier. macOS "free" counts purgeable pages and reads healthy while the machine thrashes; on
  macOS swap may not drain for days.
- **Detect:** A tier never completes; kills at RSS below the nominal cap; kills every N seconds
  regardless of the term.
- **Do:** Cap plus about 2 GB per process; one watchdog instance; kill the largest process; refuse
  to start Agda work while the watchdog is down; sample often enough (a watchdog overshoots between
  samples); record a watchdog kill distinctly from a type error (T-8).
- **Limits:** Threshold numbers are machine-specific. A swap-used gate can stop all work when swap
  is stale: gate on pressure level or free pages instead.
- **Example:** A procedure; no example. The runner uses no watchdog: it relies on the heap cap and
  its wall-clock limit.
- **Evidence:** A 6 GB per-process backstop killed `-M8g` runs at about 6.8-7.1 GiB, 59-70 s in (13
  % over the nominal limit between samples); raised to 9 GB for the 8 GB tier; total cap 12 GB; swap
  trigger 8 GB; pressure level 3. Two writers stacked past a per-process limit without either
  crossing it and the machine seized. A swap guard killed the largest Agda every 20 s while swap sat
  stale at 8.7 GB for 17 hours with 82 % of RAM free. More than 30 consecutive dispatches stopped at
  a swap gate.

### H-11. Distinguish time-bound blow-ups from heap-bound ones

- **Rule:** Record RSS over time and CPU time for every long run, and classify a run with flat RSS
  at full CPU as a conversion or unification loop, not a memory problem.
- **Why:** Some blow-ups are heap-bound; others grind with modest or flat memory and never reach the
  cap. A heap that thrashes GC also shows flat RSS.
- **Detect:** CPU time equal to elapsed time and static RSS (`/usr/bin/time -l`).
- **Do:** Bound every run with a clock (T-7) and bisect (Q-7).
- **Limits:** A flat RSS near the cap can be GC thrash, not a loop.
- **Example:** Single runs, 2026-10-12. `Examples/A/A1Bad.agda`, a conversion, at depths 16 and 20:
  0.88 s and 9.51 s, at 186 MB both times, with user time 0.81 s and 9.43 s: time-bound, flat
  memory, full CPU. `Examples/A/A6Bad.agda`, a positivity check that normalizes a type with 2^n
  factors, at the same depths: 0.73 s and 284 MB, then 7.62 s and 2,086 MB: heap-bound. Both are
  CPU-bound (user time close to wall time); only the memory curve tells them apart.
- **Evidence:** 20 min 1 s at a flat 9.1-9.4 GB under `-M8g` with no heap message; more than 600 s
  at about 224 MB; 1,800 s at 1.5 GB; a flat 1.89 GB at 443 s; `refl` unifications that timed out at
  240 s each at 0.68-0.71 GB. GC thrash: 9.03 GB flat for 7 minutes, or pinned at 2.05 GB, with load
  spikes up to 88.

### H-12. Classify every death by exit code and diagnostic before calling it a wall

- **Rule:** Record the exit status, signal, last diagnostic and watchdog log for every run, and call
  only exit 251 with `Heap exhausted` a heap wall of the term.
- **Why:** Different killers look alike in a log tail.
- **Detect:** Use this table (Agda 2.8.0 on macOS):

  | Exit | Meaning |
  | --- | --- |
  | 0 | success (the interface file exists only after success) |
  | 42 | any type, scope, parse or safety error, including unsolved metas |
  | 251 | GHC heap exhausted (`agda: Heap exhausted; Current maximum heap size is … bytes`) |
  | 137, `-9`, or 1 with no Agda message | a kill from outside: the OS, a watchdog or memory pressure |
  | 143 | SIGTERM, usually your own timeout |
  | 142 | SIGALRM from a harness alarm |
  | 124 | `timeout`-style wrapper |
  | 130 | SIGINT |

- **Do:** Match the stderr line anchored at `^agda: Heap exhausted;`, not the bare string. Re-run a
  file alone before believing an ambiguous death (`/usr/bin/time` can report "command terminated
  abnormally" with no Agda message).
- **Limits:** One author attributed fourteen such deaths to "compiler crashes" without proof.
- **Example:** A procedure; no pair. The runner prints Agda's exit code on every line and counts a
  run as passing only at the code it expects: 0, or 42 for an expected failure (`expect=42`), or 42
  together with the message `Unsolved interaction metas` for a gut run. The runs of 2026-10-12 met
  exit 251 (the R-1 trial) and the runner's own `timeout` (H-6); a gut run that exits 42 for another
  reason is reported as a failure.
- **Evidence:** The bare string occurred on 472 log lines, only 37 of them real walls. One reported
  "heap wall" was a watchdog kill at 0.61 GB RSS, exit 1, timed to the second in the watchdog log.

### H-13. Admit concurrent Agda processes by worst-case heap sum

- **Rule:** Run one Agda process per agent, admit processes by tier so the worst-case sum of caps
  (times the RSS factor) stays under a budget, and count live Agda binaries, not wrappers or
  scheduler slots.
- **Why:** Concurrent heaps add; capped processes can still exhaust the machine together.
- **Detect:** A wrapper leaves many processes alive at a large cap each.
- **Do:** Start optional slots only above a free-memory threshold; count child processes
  (`libexec…/agda`), not `ps | grep agda` lines.
- **Limits:** Policies changed mid-campaign (8 GB to 4 GB and 2 GB tiers), so figures are not
  comparable across caps.
- **Example:** A procedure; no pair. The runner counts live processes named `agda` or `outcrop-agda`
  (not wrappers), waits while two or more run, and records the count as `agda_procs`. Of the 2,047
  runs that recorded the count on 2026-10-12, 2,040 started with no other Agda process and 7 beside
  one.
- **Evidence:** Six processes at `-M8g` each: a 48 GB worst case on 64 GB. Tiers: four at `-M8g` or
  two at `-M12g` (sum at most 32 GB); later two at `-M2g` or one at `-M4g` (sum 6 GB) when another
  workload shared the machine; extra slots only above 25 % free. A predecessor project capped one
  check at 20-22 GB on a 36 GB box.

### H-14. Measure memory as whole-file peak RSS on one machine, and know when RSS is reproducible

- **Rule:** Price memory by whole-file peak RSS measured on one machine, plan against the maximum of
  several runs for large files, and never subtract baselines to get per-component memory.
- **Why:** Peak RSS of an import-only header was bimodal (551.8 or 688.1 MB, about twice the 64 MiB
  allocation area apart), depending jointly on the import list and the comment count, so it is a GC
  threshold, not a cost (inferred). Below about 1 GB peak RSS reproduces to kilobytes; above about 1
  GB it does not.
- **Detect:** RSS differs between nearly identical files; part-wise deltas are inside the spread.
- **Do:** Report wall deltas as measurements and RSS deltas as bounds on a shared machine. Label a
  single `/usr/bin/time` figure as a peak, not a median. Use `+RTS -s` style statistics for
  allocation and residency. Compare peak RSS only between runs of the same invocation (the same
  wrapper and the same tree layout), and record the maximum over runs.
- **Limits:** Mechanisms inferred. Readings above 1 GB cluster at a few discrete values: runs of one
  tree often agree to the byte, and a change can move the reading from one value to another. A cure
  for time may raise peak RSS; this is recorded below as an observation, not a rule.
- **Example:** In the A-12 series of four runs per module (2026-10-12), the peak read 182 MB in all
  eight runs while the times spread 3.0 % and 5.8 % (Q-11). `Examples/A/A1Bad.agda` read 163 MB in
  some sessions and 186 MB in others with no change to the module or the toolchain: two discrete
  values, as above 1 GB in the evidence.
- **Evidence:** Healthy probes peaked at 290-420 MB, one heavy file at 601-717 MiB. A normal check
  allocated 3.76 GB with 195 MB maximum residency, 0.59 s GC, 61.8 % productivity. Byte-identical
  normalized code landed in different bands; the floor spread was 635-766 MB (20 %). Above 1 GB,
  eight runs spanned 1.45-1.71 GB (17.7 %) and were bimodal (faster runs used more memory); ten runs
  of another file spanned 1.05-1.74 GB; nine green runs on a shared machine 0.95-1.57 GB while wall
  time stayed within 0.3 s. Below 1 GB, rounds agreed within 16-98 KB; two attempts read the same
  bytes exactly. Discrete values above 1 GB: one tree read 1,632,485,376 B in three whole-tree runs
  across two sessions; other trees read 1,707,163,648 B and 1,663,909,888 B in both of their runs.
  The same tree read 1,619,296,256 B through the build's make target and 1,791,016,960 B as a
  direct invocation on a staged snapshot. Seals that cut a whole-tree check from 143.07 s to 121.94
  s in one same-session pair raised its peak from 1,632,485,376 B to 1,804,451,840 B (1.52 to 1.68
  GiB, +10.5 %), and all three runs with the seals read 1,803,091,968-1,804,451,840 B. In another
  session the unsealed control (a direct staged invocation) read 1,773,010,944 B against
  1,796,112,384 B and 1,803,386,880 B with the seals (+1.3 % to +1.7 %), so the size of the rise is
  unresolved. In an earlier round, seals that took 24 % off the time left GHC's maximum residency
  at 681-701 MB while total allocation fell from 917-926 GB to 658 GB.

### H-15. External memory-pressure kills are not evidence about the term

- **Rule:** Before each decisive run read free memory, swap and load; record external kills
  separately from Agda verdicts; and re-run a known-green "canary" file, counting only runs taken
  after it recovers.
- **Why:** An OS under memory pressure or a project watchdog kills Agda from outside, sometimes
  young and at modest RSS, and no interface survives a kill. Environment state can block all
  checking for hours.
- **Detect:** Every Agda process is SIGKILLed within about 20 s at modest RSS, with no Agda message;
  results do not reproduce from one hour to the next; lifetimes match a watchdog sweep period.
- **Do:** Wait for at least 25 % free memory; run one Agda process at a time; keep warm re-checks
  shorter than one watchdog sweep by importing only warm modules; fix the environment instead of
  re-dispatching into it; reproduce at one process before blaming contention.
- **Limits:** macOS-specific behaviours (swap that does not drain, jetsam). Concurrency also
  inflates times.
- **Example:** A procedure; no example. The runner records `agda_procs` but not free memory, swap or
  memory pressure.
- **Evidence:** About 30 runs in one task and five or six in others killed at 0.4-1.8 GB. A floor at
  713 MB survived the pressure while a file at 863 MB did not; a 3.5 GB control process survived
  minutes after a 2.84 GB Agda kill (the killer targeted Agda). Lifetimes equalled 20.2 s minus the
  launch offset ("window walls"). A canary was green at 110.87 s, killed at 14.93 s during
  degradation, green at 143.07 s after recovery. A claimed "3.1 s green floor" with no kept output
  did not reproduce.

---

## Part 11. Measurement and profiling methodology

Most of these rules are procedures, and the example project's runner implements several of them:
cold checks with warm dependencies (Q-8), a floor line (Q-10), paired, order-reversed series
(`--repeat`, Q-11, Q-12), one Agda process at a time (Q-13), Agda's own exit code (Q-22), gut tests
and frame floors (`--gut`, Q-5, Q-6, Q-23) and a fixed time budget (Q-29). Their Example fields
demonstrate them on existing pairs. A gut run has no interface phases, because Agda writes no
interface for a module with a hole.

### Q-1. Profile per definition before choosing a cure, and confirm with a deletion run

- **Rule:** Run `agda --profile=definitions` (module's own interface aside, dependencies warm, one
  process) and name the charged definition at file and line before proposing any cure; confirm the
  attribution by deleting or isolating that definition.
- **Why:** Cost concentrates in a few definitions, often not where expected (A-12). Whose names the
  hot rows carry tells consumer-side disease (other modules' names) from definition-side disease
  (own names).
- **Detect:** Whole-file rates look fine and hide one term; cures funded on a guess come back void.
- **Do:** Profile, classify (Q-4, Q-5), bound (Q-6), cure, re-measure.
- **Limits:** A profile is not a clock: compare runs made with the same flags. A non-completing run
  gives no profile (Q-25).
- **Example:** `--profile definitions` on `Examples/A/A12Bad.agda` bills 2,324 of 2,631 ms (88 %) to
  the two-line definition `hot`; the deletion run `run.sh --gut hot` puts the module at 0.34 s
  against 2.66 s complete (medians of two runs, 2026-10-12), which confirms the attribution.
- **Evidence:** One two-line definition carried 475,710 of 479,311 ms (99.2 %) of an 833-line,
  482.73 s module, while the structural guess was 12 ms; a seal chosen from a rate had moved 0.92 s
  (-0.19 %, inside the spread). 82,763 of 99,310 ms in one definition, confirmed at 83.7 % by
  deletion (16.33 s against a predicted 16.55 s). A profile refuted a recorded diagnosis (suspected
  cluster under 5 %; 90.6 % in two other definitions). Where the profile pointed at a transparent
  well-order, sealing it took a module 99.78 s to 9.31 s.

### Q-2. Use the right profile instrument and read its output raw

- **Rule:** Use `--profile=modules` for distribution across files, `--profile=definitions` for hot
  rows, and `--profile=internal` when no definition carries the time; read the raw output file,
  never an excerpt.
- **Why:** In Agda 2.8.0, `Miscellaneous` is the empty account (time owned by no definition) and is
  undocumented. Only one profile kind is active in a run (`internal` takes precedence over
  `definitions`, and `definitions` over `modules`), so internal phases such as `OccursCheck` never
  appear in a definitions profile; inside a definition they are billed to it (A-9).
  `--profile=modules` bills per FILE, not per inner module; its rows are additive (within 0.1 % of
  Total). The definitions profile drops rows under about 10-12 ms, so sums of rows are lower bounds.
  Profiles print only when a run completes.
- **Detect:** `Miscellaneous` at 49-61 %; positivity costs, or the `CheckRHS` of module
  telescopes and application arguments, missing from the definitions profile (a definition's own
  `CheckRHS` is billed to it); small files report everything as `Miscellaneous`.
- **Do:** Pair two profile kinds in interleaved cold runs and compute "outside definitions" as a
  difference of fractions within each run. Quote Total, the `Miscellaneous` share and a same-run
  charged control with every "not charged" verdict. Strip thousands separators before numeric
  sorting. Re-derive phase accounting from raw files (a "16 s term" was a phase subtracted twice).
- **Limits:** Matching the totals of two profile kinds attributes phases by inference only: inside
  a definition every phase is billed to the definition (A-9). Attributions are not additive across
  call sites. Small deltas in a single profile run
  (1.4 s in `Miscellaneous`) did not reproduce.
- **Example:** The modules of A-6 and A-9 (2026-10-12). `Examples/A/A6Bad.agda`: the definitions
  profile bills all of its time to no definition, the internal profile 1,734 ms to `Positivity`.
  `A9Bad.agda` and `A9Good.agda` carry the same conversion in a module parameter's type and in a
  definition's signature: `Miscellaneous` and bare `Typing` for the first, the definition
  `inSignature` and `Typing.TypeSig` for the second. `A9Occurs.agda` and `A9Apply.agda` show an
  occurs check billed to its definition and to `Miscellaneous` respectively.
- **Evidence:** One file read 58.3 % unattributed under definitions and 0.04 % under internal.
  Internal profiles of large modules: Typing 61-66 % (CheckRHS about 25 %, CheckLHS 21-24 %,
  OccursCheck 9-10 %), Serialization 15-16 %, InterfaceInstantiateFull 3-9 %, Positivity and
  DeadCode 4-8 %. In one wall CheckRHS was 879 s of 1,003 s (35.1 s in the control). A sort that
  ignored separators reported every module of 1,000 ms or more as under 10 ms (the true worst
  module, 7,142 ms and 36 % of the tree, at a tenth). A "missing" 26 ms row existed in the raw file.

### Q-3. Measure profile overhead and profile-to-wall ratio back to back; do not assume one

- **Rule:** Run an instrumented and a plain build back to back on the same tree once, and use that
  ratio; never multiply a profile total by an unmeasured ratio.
- **Why:** The source development's records contain three incompatible claims: a memo stated that
  the profile clock runs about 1.6x wall; a ledger used a profile-to-wall ratio of 0.6-0.7;
  back-to-back runs found 1.0. The 0.6-0.7 figure came from comparing a profiled run with a wall
  record from a different tree, day and load. A later probe estimated profiling overhead at about
  4.6 %.
- **Detect:** Projections built on a derived total miss the measured wall by tens of percent.
- **Do:** Validate attributions by removing modules and checking the predicted wall.
- **Limits:** `--profile=modules` and `--profile=definitions` totals differ by a few percent.
  Overhead may differ by profile kind (the 4.6 % and 1.0 measurements used different kinds and
  sites); measure for your kind.
- **Example:** `Examples/A/A12Bad.agda` in three series of four runs, 2026-10-12: plain 2.69 s
  (spread 3.0 %), `--profile definitions` 2.66 s (1.1 %), `--profile internal` 2.66 s (0.8 %). No
  overhead is measurable at this size. The definitions profile's Total was 2,631 ms of a 2.68 s
  process: a ratio of 0.98, the remainder being process start and interface loading.
- **Evidence:** Plain 1,080.64 s, `--profile=modules` 1,074.29 s, profile Total 1,072.2 s. Single
  modules: 142.28 against 143.64 s; 21.36 against 21.69 s; 172.5 against 174.6 s; 61.6 against 61.85
  s; 100.18 and 101.79 against 99.95-101.10 s. A projection of 11.3 minutes for a tree that measured
  18.0. Removing attributed modules predicted 722.4 s; measured 677.4 s (-6.2 %).

### Q-4. Classify a slow module as concentrated or diffuse before choosing a target

- **Rule:** Decide whether one definition dominates (look for a spelling or unfolding bug) or
  whether cost is spread (aggregate the profile by top-level module family before choosing a
  target).
- **Why:** Diffuse cost follows content, module instantiation and interface size, and has no single
  lever.
- **Detect:** Concentrated: 92-99 % in one definition or block. Diffuse: the largest definition 2.6
  %, the top ten 12 %.
- **Do:** Aggregate by family; a diffuse module was concentrated by family (30 modules = 26.6 %).
- **Limits:** Cost shapes do not transfer between files (one file 90 % in CheckRHS, another 24.8 %).
- **Example:** Two modules of the same total, 2026-10-12 (medians of two runs):
  - `Examples/A/A12Bad.agda`, concentrated: 2.66 s, of which `hot` carries 2,324 of 2,631 profiled
    ms (88 %).
  - `Examples/Q/Q4Diffuse.agda`, diffuse: 32 rows, each a conversion between the two spellings at
    depth 13: 2.66 s; the largest row is 76 of 2,615 ms (2.9 %), the top ten 28 %. Gutting one row
    leaves 2.65 s (single run).

  The first has one lever, the definition; the second has none, only the shape that all rows share.
- **Evidence:** A triage list carried forward from a summary pointed at definitions worth 0.19 % of
  the run.

### Q-5. Diagnose the mechanism with a gutted-body experiment before transplanting a cure

- **Rule:** Replace the hottest body by the cheapest term that still typechecks (a one-line call, a
  hole in a staged copy with `run.sh --gut NAME`, or a same-typed postulate in a scratch copy) and
  see where the seconds go; gut the ARGUMENTS too.
- **Why:** Three diseases look alike: (1) consumer-bound, where consumers re-normalize what an
  exported lemma stopped short of (cure: S-6); (2) body-bound, where a body elaborates imported
  machinery at a concrete argument, and gutting MOVES the cost to wherever the concrete application
  went (cure: M-3 or C-21); (3) statement-bound, where the cost survives a properly gutted body
  (cure: an interface change, C-10). The source development's exemplar of (3), a one-line body still
  costing about 190 s, was confounded because that body still passed four concrete memberships;
  lifted into parameters it cost 82 ms. After that, the statement-bound class had no confirmed
  member, although statement-level costs from heavy terms in types (C-10, R-1, A-8) are well
  measured.
- **Detect:** The profile names a hot row but not whether its cost is in its type, its body, or its
  consumers.
- **Do:** If the row collapses and the cost appears in the callee, it is body-bound; if it keeps its
  cost with a properly gutted body and arguments, suspect the statement.
- **Limits:** A probe that postulates its way past a wall measures nothing about feasibility. A
  load-bearing definition (destructured downstream) cannot be postulated.
- **Example:** Two gut runs, medians of two runs, 2026-10-12. Gutting `hot` in
  `Examples/A/A12Bad.agda` takes the module from 2.66 s to 0.34 s: the cost was in the body. Gutting
  `inSignature` in `Examples/A/A9Good.agda` leaves it at 2.62 s against 2.62 s: the cost is in the
  definition's type, so this one is statement-bound (A-4). A consumer-bound cost is the S-6 pair.
- **Evidence:** Body-bound: a row 128.5 s to 0 ms, the callee 131.1 s, total unchanged (205.1
  against 201.9 s); postulated hot definitions 19.27 s to 1.35 s. The confound stood as a wrong
  diagnosis for a day. Four of five analogy transplants in one day failed (Q-19).

### Q-6. Bound a cure's value with a gut test before building it

- **Rule:** In a staged or scratch copy, gut a hot definition's body (one family at a time, as a
  ladder) and re-measure; the drop is the ceiling of any cure.
- **Why:** The profile names rows but not whether their cost is repeated or paid once.
- **Detect:** A cure is being funded on a guess.
- **Do:** Gut families one at a time (`run.sh --gut NAME`, a hole that keeps `--safe`, or a
  postulate where `--safe` is not required); compare against a renamed control.
- **Limits:** Holes and postulates belong only in probe copies; a postulate needs `--safe`
  dropped, and a hole makes the run exit 42 with no interface phases. A gut
  test that leaves expensive arguments in place is confounded (Q-5).
- **Example:** The S-8 pair, medians of two runs, 2026-10-12. `Examples/S/S8Bad.agda` pays one
  conversion in each of four consumers: 9.54 s. Gutting one consumer, `run.sh --gut use₁`, gives
  7.28 s, so sealing or rewriting that consumer can buy at most 2.26 s. The cure of S-8, one
  upstream equation, reaches 2.62 s (`S8Good.agda`), and gutting that equation leaves 0.32 s: the
  ceiling of any further cure.
- **Evidence:** One module 53.0 s to 1.2 s when one private proof was gutted, which located the
  lever upstream. Gut ladders 174.62, 137.62, 88.08, 64.82 s and 238.6 to 42.9 s. A gut run of three
  repeats removed a 48 s row exactly.

### Q-7. Bisect walls in situ, by deletion or prefix cut, with fixed abort timers

- **Rule:** Bisect a wall in the real file context by deleting or truncating (prefix cuts at named
  points, or one added declaration per run), with an abort timer fixed per arm in advance; when a
  seal fails to move a wall, stop sealing and bisect.
- **Why:** Walls depend on context (other definitions, unsolved metas, a deeper site), so isolated
  miniatures often do not reproduce them.
- **Detect:** A file hangs or exhausts the heap with no error.
- **Do:** Postulate is faster than holes for bisection. Use hole-shielding (replace a suspect by `?`
  to exonerate it) and a hole grid (hole one component per cell, with diffs proving one change).
  Climb a ladder of parts, each in a fresh process importing the previous rung. Transplant the
  expensive module verbatim into a probe for a fast reproducer. A run that errors just after the
  expensive part is a free bisection. Build harnesses with the real imports, telescopes and
  delivered proofs, and confirm they cover the walling site. Never give a cut a shorter bound than
  its green control. Keep the walling term as a comment so the tracked file stays green and the wall
  reproduces in one step. Use scripted staged edits for fast bisects.
- **Limits:** A stub type with a hole in a formula position walls as badly as the real code, so
  `{!!}` bisection can mislead. Bisection by deletion can misattribute interaction costs (66 s
  blamed on a fiber extraction was refuted by an opacity arm). A never-elaborated tail can carry
  latent type errors. A non-completion has no duration: do not write ratios like "6,400x".
- **Example:** A procedure; no pair. Successive `run.sh --gut NAME` runs are a bisection by deletion
  over definitions (Q-5, Q-6), and `--timeout` fixes each arm's abort in advance (at most 180 s).
  The runner has no prefix cut.
- **Evidence:** Prefix runs 41, 43, 42, 136 s, then kills at 612-615 s located one site. Prefixes
  2.6, 2.8, 3.1, 3.2, 3.2 s, then one clause hangs. Per-arm aborts of 240, 120, 120 s measured 51,
  26, 2 s. A six-way one-file bisect isolated a 438 s identity bridge. An in-situ wall over 240 s
  whose isolated copy checked in 2.9 s; a deep evaluator gate 51 s isolated against more than 240 s
  in place. A harness priced four unbuilt modules within 0.76 s of a later probe. One uncapped
  invocation used 3 h 04 min of a 5 h 50 min job and left 34 minutes for six cuts with shrinking
  bounds.

### Q-8. Time a module cold with its own interface removed and dependencies warm, and verify the check ran

- **Rule:** Before each kept run, delete (or move aside) the module's own `.agdai`, keep
  dependencies warm, require the `Checking <Module>` line in the output, and print cold and warm
  figures side by side.
- **Why:** With a fresh interface Agda loads it and elaborates nothing; a warm
  `--profile=definitions` then shows only `Miscellaneous`. `touch` does not force a re-check (A-10).
  A new module name is never warm.
- **Detect:** A "measurement" of seconds for a module known to take minutes; no `Checking` line.
- **Do:** Discover the versioned interface path rather than guessing it; restore the interface even
  on failure. Exclude warm runs from rates. After a bisection, edits keep the interface stale, so
  every run re-elaborates. Agda writes the interface only on success, so its existence also proves
  exit 0.
- **Limits:** Dependencies must be warm, or the figure includes their cost. A run that errors early
  measures only the prefix before the error (1-7 s for a failing check against 92-140 s green; 11.2
  s against 638 s).
- **Example:** A procedure; the runner implements it. It deletes the target's interface before every
  run unless `--warm` is given, keeps the dependencies warm (the floor line checks them first), and
  keeps the full output with the `Checking` line in its log. On `Examples/A/A1Bad.agda`: cold 2.50
  s; `--warm` 0.22 s with no `Checking` line (A-10).
- **Evidence:** A timing gate compared a warm 2.8 s against a cold 204 s baseline and reported OK. A
  new module cold about 15 min against a 48 s baseline, warm about 1.5 s. 103.89 s cold against
  3.11 s warm ("the warm figure bounds nothing"). No-op checks 1.58-1.69 s against re-elaboration
  57-59 s; an excluded warm figure would have read 0.012 instead of 0.085 s/line. A plain run of a
  7,000-line module returned in 2.35 s with no `Checking` line; a renamed copy took 132.93 s. A
  "mean of kept runs 2.51 s" measured a reload; the elaboration was the discarded 3.42 s run. A new
  module name 5.49 s against 1.0 s.

### Q-9. Move a suspect interface aside before believing a wall or a price; verify dependencies are warm

- **Rule:** Before reporting any heap wall or recording any price, move the module's own `.agdai`
  (and stale upstream interfaces) aside and re-check; before a timed run, confirm every dependency
  interface is newer than its source.
- **Why:** Incremental reuse after an upstream edit can leave a stale interface whose re-elaboration
  costs orders of magnitude more than a cold check. A sibling's edit can invalidate a shared cache,
  so the measured run re-checks a whole chain. Recorded walls also sometimes fail to reproduce under
  pinned implicits and warm caches (false walls), and warm caches with unsolved metas can produce
  false greens.
- **Detect:** A module that checked in seconds now takes minutes and exhausts the heap, and so does
  a consumer.
- **Do:** One throwaway check to warm dependencies, then the timed run; report the clean file-only
  figure; never time while a sibling holds the machine in a heavy phase; measure on a snapshot clone
  when the tree is shared.
- **Limits:** The protocol separates the two cases; it does not cure everything. One concrete
  instantiation wall and one foundational-file wall (4.38 GiB) survived the re-check and were real.
- **Example:** A procedure; no pair. The runner removes the target's own interface on every run and
  copies the sources into a staged project, so an edited example can never meet a stale interface of
  its own; its dependencies are checked by the floor line first.
- **Evidence:** A 2 s module took 191 s and exhausted 8 GB twice; with the stale interface aside,
  2.4 s, and its consumer 2.7-13.9 s; 583 lines about 2 s. A heap death once attributed to two
  agents editing one file was this. A file whose own check was 24.27 s measured 244.44 s user; a
  consumer 197.9 s, of which 188 s was upstream re-elaboration (clean figure 4.2 s). A cold
  whole-tree profile missed 25 modules because a second process wrote interfaces the run reused.

### Q-10. Report an empty-file floor with every figure; deltas below the floor or the spread are unmeasurable

- **Rule:** Time an imports-only file with the same header next to every measurement, subtract it
  from content costs, and call any delta below the floor or the run-to-run spread unmeasurable, not
  small.
- **Why:** Start-up and import loading dominate small files.
- **Detect:** Claimed costs of fractions of a second; small probes (about 1.5 s, about 400 MB) that
  are all import cost.
- **Do:** Noise rule used: a per-file delta under max(0.5 s, 5 %) is flat. Treat marginals under
  about 0.1 s as noise on small files. Sum seconds at tree level, including any new shared module's
  own check (a kit's +1.50 s was once omitted).
- **Limits:** Floors depend on imports (0.07 to 3 s).
- **Example:** The runner prints the floor, `Examples/Floor.agda`, as the first line of every
  session: 0.62 to 1.02 s in the runs for this part on 2026-10-12 (the higher figures after pauses,
  Q-12). The import ladder of H-9 gives the floor of each import list: 0.06, 0.30 and 0.60 s. A good
  example at 0.30-0.35 s sits at its floor, so the differences between such examples are
  unmeasurable, and the rules say "not reproduced small".
- **Evidence:** A candidate at 0.86 s against a control at 0.85 s; an empty file 0.82 s at one site
  and 0.48 s at another; floors 0.78-0.81, 1.02-1.04, 1.46 and 3.08 s. One edit's +0.71 s was below
  both the floor and a 1.33 s spread. A file's wall time 6.2 s cold with only 1.28 s attributed by
  its profile. Under the max(0.5 s, 5 %) rule, a -0.47 s (4.7 %) delta on a 10 s module was recorded
  as flat, and so was a seal removal that cost +0.10 s (+3.7 %) in both run orders (S-16).

### Q-11. Use paired, order-reversed designs; the between-series band is about ten times the within-series spread

- **Rule:** Measure treatment and control inside the same series, three or more cold runs per arm,
  alternating arms and reversing the order in a second cycle, with an untouched control in the same
  session; report median and spread and accept a delta only if it exceeds the spread.
- **Why:** Load, page cache, background processes and first-ever cold runs make identical runs
  differ much more between series than within one. A fixed order lets decaying load favour one arm.
- **Detect:** A cure appears or disappears between sessions; the same module is over a threshold in
  one session and under it hours later.
- **Do:** Record `uptime` before each run. Compare a cure's maximum possible effect to the band
  before funding it. Mark single-series absolute comparisons as within about ±13 %. Discard
  first-ever cold runs that also generated dependency interfaces. A design that worked for
  per-module arms: stage a code-only snapshot of each arm, give each a copy-on-write clone of the
  interface cache (T-1), run the arms in the order A, B, B, A with each module cold and its
  dependencies warm (Q-8), and afterwards check that the landed source stages to the same bytes as
  the measured arm. When every per-module delta is below its floor, count how many keep one sign in
  both orders.
- **Limits:** The 12.8 % band is a lower bound from one module on one machine. Some controls were
  load-sensitive (97-101 s) while treated arms were not; one control was not (482.20 s at load 6
  against 479.31 s in a spike). A heap exhaustion at a fixed cap is an allocation event, not a load
  effect.
- **Example:** `run.sh --repeat 4 A-12` (2026-10-12) runs the pair in the orders bad, good; good,
  bad; bad, good; good, bad: `A12Bad` median 2.69 s (spread 3.0 %), `A12Good` 0.34 s (5.8 %).
  Between series the band is wider: `A12Good` measured 0.28 s at 18:07 and 0.34 s at 19:38 (+21 %)
  the same day, at load averages of 6 to 9 from other work (Q-14). The 245 two-run series recorded
  that day had a median spread of 1.2 %; 90 % were at or below 5 %, and the largest, 18.2 %, was a
  0.05 s against 0.06 s module at the timer's resolution.
- **Evidence:** Within-series 0.5-4 % (sometimes up to 8 %); between-series 12.8 % range (5.2 %
  relative SD over eight series), and a 9.3 % estimate broken by the sixth series. An identical file
  254.22, 260.37, 270.53 s (6.4 %). An 8,236 ms term resolved within one series that the
  between-series band had declared unmeasurable; a factor of 2,459 inside one run is robust to
  drift. Recorded spreads: 0.06 s on 2.8 s, 0.22 s on 7.6 s, 0.71 s on 175 s, 1.65 s on 60 s, 5.86 s
  on a 171-177 s cold tree, 8.2 s on a 140 s module (so a "+8 s" telescope edit was noise). Twelve
  cold runs 57.22-60.41 s (5.4 %). Untouched files moved -4.25 s between before and after series (10
  % of a claimed saving). A 17.8 s term was smaller than its file's band (±16.7 s). With the staged
  A, B, B, A design, a same-tree control over 20 modules summed 96.15 s and 96.26 s, at most 0.14 s
  apart per module; a 16-module pilot resolved a -2.0 % sum in which every delta was below its floor
  but 15 of 16 kept one sign in both orders. The same change measured -5.1 % between two
  whole-tree profiles taken an hour apart and about -2.6 % in plain runs beside a same-session
  control.

### Q-12. Handle the first run of a series deliberately

- **Rule:** When comparing arms, discard one printed warm-up run per series; when computing a gate
  baseline that single-run verdicts will be compared against, keep the first run in the mean.
- **Why:** The first Agda invocation of a series pays a fixed penalty (inferred: page cache and
  dynamic loading of the binary and interfaces) that returns after about 30 s of idleness. Two
  records of the source development therefore give opposite advice ("discard run 1" and "keep the
  first run"); both are right for their purpose. Per-module verdicts and batch baselines are biased
  differently: a batch run pays the penalty once over many modules.
- **Detect:** Run 1 is about 0.9 s slower than the rest regardless of module size.
- **Do:** Report run counts, which runs were kept, and the spread.
- **Limits:** The mechanism was not profiled.
- **Example:** The runner's floor line is the first Agda run of each session and takes the first-run
  penalty: 1.02 s and 0.97 s after pauses of several minutes, against 0.62-0.70 s within a minute of
  a previous run (2026-10-12). In the `--repeat 4` series of Q-11 the first round of `A12Bad` took
  2.74 s against 2.66-2.71 s; the floor line had absorbed most of the penalty.
- **Evidence:** A 75-line module: run 1 1.81 s, runs 2-25 mean 0.787 s; one ratio check said 78 %
  over the bar on run 1 and 23 % under on the rest. Penalties +1.02, +0.84, +0.96 s on modules 20x
  apart (125 % of a 0.8 s module, 6 % of a 15.6 s one); 0.3 % of a 79-module batch. First run after
  a pause 1.6-1.8 s against 0.74-0.85 s.

### Q-13. Take timed runs with exactly one Agda process on the machine

- **Rule:** Run one Agda process at a time for any timed or profiled run, refuse to start beside
  another Agda process, record the live-process count with every figure, and accept seconds only
  from runs at concurrency one.
- **Why:** CPU and memory contention inflate wall time AND user time. Two simultaneous profile runs
  on one module corrupt each other.
- **Detect:** Identical source differs by tens of times between quiet and loaded windows; a smaller
  variant is slower than the full file.
- **Do:** The scheduler, not the measuring process, confirms quiet (a sandboxed process may not see
  other PIDs). If `pgrep` or `ps` are blocked, use `lsof -c agda`, or treat real ≈ user + sys
  (within about 0.02-0.15 s) as the single-process signature. Label runs CLEAN or CONTENDED. Never
  bisect timings while a sibling is in a heavy phase. Schedule dedicated quiet windows.
- **Limits:** One report claimed user time is unaffected by contention; a 40x user-time inflation
  measured elsewhere contradicts it, so treat user time as contaminated too. A strict
  concurrency-one rule starved the project's seconds gates of data. Paired arms run together inflate
  both wall times but did not turn a green into a wall.
- **Example:** A procedure; the runner implements it: one Agda process at a time, a wait while two
  or more Agda processes run, and `agda_procs` on every line of `results.tsv` (H-13).
- **Evidence:** 1.5 s user in a quiet window against 64-69 s user under a concurrent sibling. 150.09
  s contended against 133.69 s quiet; 886.4 s against 810.7 s; 2.50 s against 1.56-1.69 s; two
  siblings (6.9 and 3.9 GB) inflated a figure 6.3 % (138.6 against 130.4 s). Of 265 recorded
  acceptance runs, only 64 (24 %) ran at concurrency one, and none of those had a non-zero line
  count.

### Q-14. Control for machine drift with a same-day control build and retired instructions

- **Rule:** Re-measure a baseline on the same day as the change (building the old revision in a
  second checkout), compare retired instructions as well as wall time, and never rescale old
  figures on paper.
- **Why:** Background load lowers instructions per cycle through memory contention with the clock
  unchanged, so identical work takes longer on another day.
- **Detect:** An identical tree costs 7-11 % more than its recorded figure.
- **Do:** Wrap `agda` directly in `/usr/bin/time -l` for counters (Q-31).
- **Limits:** Counters were not recorded on the earlier day; one machine.
- **Example:** 2026-10-12. `Examples/A/A12Good.agda` measured 0.28 s at 18:07 and 0.34 s at 19:38
  (+21 %) with no change to the module, at load averages of 6 to 9 from other work. Three runs of
  `Examples/A/A1Bad.agda` in one session took 2.60-2.61 s and retired 45.22e9 instructions each,
  within 0.03 %; the runner's log holds Agda's own counters (Q-31).
- **Evidence:** An identical tree 133.45 s on one day and 148.46 s on another (+11.2 %); clock
  4.02-4.05 GHz both days; IPC 3.20-3.25 against an implied 3.57. 179 added lines cost +2.65 s wall
  (inside a 5.55 s spread) but +0.62 % instructions for +1.05 % lines (1.940e12 against 1.928e12).
  An old revision re-measured in its own checkout was +6.9 % slower than two days earlier. A
  recorded +5.5 s between two revisions, from single runs on different days, vanished when both were
  measured on one day (194.76 s against 194.59-194.67 s). A 24.5 % wall-time gain came with a 24 %
  fall in retired instructions (2.811e12 to 2.135e12-2.150e12), so it was not drift.

### Q-15. Compare like with like: one caliber, and the import cone of the target

- **Rule:** Fix one caliber (cold module, warm dependencies, stated `GHCRTS`, stated timer) for
  every compared figure, time the import cone of the statement being measured rather than an
  aggregate root, and keep numerator and denominator on one tree.
- **Why:** Warm compared with cold, net with gross, whole-tree profile with module-cold, or an
  aggregate that builds extra modules all distort the comparison. Per-module invocations re-pay a
  fixed per-invocation cost (chiefly re-reading dependency interfaces).
- **Detect:** A module could triple its cost and still pass a gate; gaps look twice as wide as they
  are.
- **Do:** Subtract a same-session imports-only cone control to get content cost. Marginal cost of a
  probe over its dependency = (both cold) − (dependency alone cold). Price prefixes by differences
  of prefix checks with the dependency cache warm. Measure the project's full check before and after
  a landing: the first build after a landing is the real cost.
- **Limits:** Different calibers answer different questions; keep both, labelled.
- **Example:** The import ladder of H-9 gives each example's cone control. Above its rung,
  `Examples/A/A1Bad.agda` (2.60 s at the 0.30 s rung of `Tree`) has 2.3 s of content and
  `Examples/C/C2Bad.agda` (9.50 s at the 0.60 s rung of `Hierarchy`) 8.9 s; the floor line, which
  imports everything, overstates the control of an example that imports only `Tree` by 0.3 s
  (2026-10-12).
- **Evidence:** A regression read +3.98 % through the aggregate root against +2.74 % through the
  cone (138.75/135.82/133.25 s against 134.66/132.51/133.94 s). Slices summed 197.45 s against
  151.11 s for one cone build over the same lines (1.31x; elsewhere 193.85 against 133.70 s, 1.45x).
  Net 1.11 s against gross 33.3 s; cone controls 1.0-1.9 s per invocation. Prefix runs 1, 1, 2, 3,
  3, 19, 27 s located a 16 s module. Marginal 4.78 − 2.52 = 2.26 s. A full check 12.11 s / 0.95 GB
  before a landing and 22.36 s / 2.02 GB after; first run 28.3 s against 11.1 s steady.

### Q-16. Use seconds per line to classify content, not to price it

- **Rule:** Name the content class of a block from its cold rate before projecting seconds from
  lines, and stop to re-price when a new block's rate leaves its class.
- **Why:** Parameterized content (definitions at bound variables under a telescope) and
  instantiation content (evaluating trees at a concrete carrier, decodes, placements into deep
  stages) check at rates 20x to 60x apart. Line count alone predicts nothing.
- **Detect:** The same author and the same laws produce one block at 0.01 s/line and the next at
  0.22 s/line.
- **Do:** Write the generic frame first and instantiate last. If a new block's cold rate passes
  about 0.05 s/line, it is not parameterized content. Split blocks on the class boundary. Then
  profile to find the term (Q-1).
- **Limits:** Rates are calibrations of one codebase, not constants. A whole module's rate mixes
  classes and an average hides terms. A cure that ADDS lines can still be the seconds lever.
- **Example:** `Examples/A/A1Bad.agda` and `A1Good.agda` have 14 lines each and check in 2.60 s and
  0.31 s: 0.19 and 0.02 s/line for the same lines, one a conversion at a concrete argument, the
  other a lemma at a variable (2026-10-12). The rate names the class, not a price.
- **Evidence:** Rates in this codebase: parameterized content 0.003-0.013 s/line (one module 0.0113
  over 1,343 lines; skeletons 0.0072-0.0097); wrapper instantiation 0.045-0.17; built trees at a
  concrete carrier 0.22-0.297; heavy constructions 2.4-2.6 s/line. 604 lines at 6.30 s cold (slowest
  definition 130 ms) against 948 lines at about 210 s (66 % in ten definitions). 44 lines at 2.26
  s/line carried 99 s of a 133 s file while the other 295 ran at 0.11. A rate of 0.027 s/line hid a
  26.5 s row. A seal that added 15 lines cut a rate from 50.2x to 4.34x the bar.

### Q-17. A slice, an isolated probe or a one-time cost is not a content price

- **Rule:** Time the whole piece at its own carrier; otherwise report a slice as a slice; separate
  fixed (per-file, per-reading) from marginal (per-clause) costs; measure the first ~200 lines of a
  new block for its rate before committing to it.
- **Why:** A slice either omits the expensive families or consists of them; its "rate" may be one
  instantiation row or a one-time engine cost. An isolated probe misses sharing within a file
  (overstating) or context effects (understating).
- **Detect:** Projections miss by large factors in both directions.
- **Do:** Profile the whole module, not only its slices (slices came back flat while the whole
  module was concentrated). Divide a rate from a projected size by the projected size; a threshold
  derived from your own projection inherits its error.
- **Limits:** Probe-derived estimates ran about 3x low in production lines at one point.
- **Example:** `Examples/A/A1Good.agda`, one definition, takes 0.31 s, and `A12Good.agda`, the same
  definition with forty cheap rows, 0.34 s (2026-10-12). A price per definition from the
  one-definition probe would project the forty rows at about 12 s; nearly all of the probe's time is
  its import floor, a fixed cost (H-9).
- **Evidence:** A 126-line slice at 0.085 s/line against 0.297 over 589 lines (3.5x low; a projected
  miss of 6-14 s became 303-311 s); another slice at 0.0603 against 0.0113 (5.3x high). "12 clauses
  x 2 s" was one reading of about 1.94 s plus twelve extractions under 10 ms; the first clause about
  840 ms against 126 ms for the eleventh. One instantiation 1.32 s, six 1.72 s (+0.08 s each). A
  57.8 s probe became a 6.30 s production block; a projection of 100-133 s landed at 569.94 s. An
  isolated respelling 261 ms against 24 ms in the module; a probe delta of 476 s became 488.59 s in
  the module; a transplanted module reproduced 3,857 of 9,267 ms. A gate threshold of 1,100 s sat
  inside its own 1,088-1,121 s error band.

### Q-18. Lines are not seconds, and ratio metrics move for reasons that are not quality

- **Rule:** Gate on seconds per file and per consumer, treat compression and deduplication as line
  levers only, and report several calibers side by side when a ratio must be used.
- **Why:** Seconds concentrate in a few definitions. A per-line ratio rises when cheap lines leave.
  Regex signature counters miscount comments, `let`, constructors and fields asymmetrically. A cure
  in shared upstream code speeds both sides of a ratio against a baseline built from the same code.
- **Detect:** Deleting dead code "worsens" a ratio; a whole-tree cure makes the judged ratio worse;
  a whitespace re-flow is reported as a speedup.
- **Do:** Count obligations at any depth; test the counter with regression cases; freeze the
  baseline at a recorded moment; classify each cure as shared or local using the import cone of the
  baseline root; make sure gates can actually fire (their input tables exist).
- **Limits:** No static count weighs difficulty.
- **Example:** `Examples/A/A12Bad.agda` and `A12Good.agda` differ only in the body of `hot`, one
  line of 135, and check in 2.66 s against 0.34 s; `Examples/Q/Q4Diffuse.agda` has 109 lines and
  checks in 2.66 s (medians of two runs, 2026-10-12). `Examples/S/S11Bad.agda` needs two exported
  equations and a two-line proof that `S11Good.agda` replaces by `refl`, at 0.25 s against 0.24 s:
  lines without seconds.
- **Evidence:** Deleting 315 lines bought 11.80 s of 186.43 s and raised the rate 0.206 to 0.297. A
  15.7 % line cut moved 9.26 s to 8.9 s (noise). A shared upstream cure moved a wing's ratio from
  1.56x to 1.91x. A parser fix moved the benchmark 0.063 to 0.074; missed definitions would move a
  ratio 4.20 to 4.38. Counting only top-level signatures scored a module-parameterized file at zero
  obligations. Gate input tables dropped from a data file left both gates silently dead.

### Q-19. Never transfer a cure, a wall, a rate or a price by analogy

- **Rule:** Re-measure every cure, wall and price at its own site against a control you measured
  yourself; classify each deciding claim as measured or inferred, and build and measure a named cure
  rather than arguing it.
- **Why:** Costs belong to mechanisms at specific sites, and similar-looking sites often have
  different mechanisms. Mechanism reasoning predicts the sign of a change better than its magnitude.
- **Detect:** A proven cure does nothing at a new site; a confident "no-go" verdict.
- **Do:** Change one thing per probe. State a break-even multiplier instead of a point price. Record
  negative results (a seal at 2.3 s either way). Keep the raw output for every claimed figure.
- **Limits:** The reviews that enforced this cost about 26 % extra work.
- **Example:** The seal of S-1 at two sites (2026-10-12). At its own site it pays:
  `Examples/S/S1Bad.agda` 7.09 s against `S1Good.agda` 0.25 s. At the S-16 site, where every
  consumer already uses the body's spelling, it is flat: `S16Bad.agda`, with the seal, 0.24 s
  against `S16Good.agda`, without it, 0.25 s. Same construction, same seal, different mechanism.
- **Evidence:** Four of five analogy transplants failed in one day: an abstract-carrier discipline
  exhausted 8 GB twice at one site and moved nothing at another (203.3 against 203.5 s); a
  read-lemma seal worth 939 to 199 s was neutral elsewhere and 1.9x slower sealed; a seal-at-birth
  gave zero (52.9 to 53.2 s; 28.8 to 28.2 s); a telescope lift worth 374.3 s to 82 ms made another
  module worse (204.7 to 308.8 s). Seven of seven inferred negatives were overturned and two of two
  measured ones upheld; an inferred attribution was wrong by about 500x. A seal x8 at a new site
  against x11 at the original; record-telescope collapse re-measured at three sites (x105, x106,
  x138). A wall recorded earlier did not transfer to a rebuilt construction (1.19 s). The one
  transplant guided by diagnosis turned a 26-minute heap wall into 1.28 s. A diagnosed cure repeated
  on three formulas of the same shape had the predicted sign at each, but the paired gains were 2.78
  s, 3.44 s and 14.44 s, and only the per-seal measurement showed that most of the cost sat in the
  last formula.

### Q-20. Re-measure every downstream figure after any upstream change, and re-check consumers

- **Rule:** After any cure or change in a module's import cone, re-run every gate, comparable and
  projection that rests on it, and typecheck every consumer after any telescope or signature change.
- **Why:** Shared upstream machinery is re-paid in every consumer, so upstream cures move downstream
  figures. "Signature-identical is not type-identical."
- **Detect:** Work stops behind a gate that is already open; a "floor" is claimed from a profile of
  code that no longer exists.
- **Do:** Keep the probe and its import cone beside each standing figure; mark it stale when the
  cone changes.
- **Limits:** A cure can quietly retire a cost, so re-measure before funding a fix.
- **Example:** The S-8 pair as a producer and its consumers: moving the conversion into one upstream
  equation changes all four consumers at once, 9.54 s to 2.62 s (medians of two runs, 2026-10-12),
  and `--gut same` shows how much the producer then carries (Q-23). In a project the consumers sit
  in other modules, and each must be re-checked and re-timed (M-18).
- **Evidence:** An unchanged gate probe fell from 32.07 s to 18.95-19.17 s after a cure in two files
  it did not name; nobody re-ran it. A 2,459 ms definition sealed to under 1 ms removed 38.78 s
  across 21 consumers (unfolding the seal cost nothing in 21 of 21). Two dependent modules 24.18 s
  to 14.09 s. A term priced at 8.2 s re-measured at 1.1 s after an unrelated upstream change. A
  blocked route's probe was green in 2.6 s on re-run. A recorded 1,037 s projection did not
  reproduce (1,088-1,122 s). Three commits green on the edited module left three importers failing
  with exit 42; a full check found it in 4 s. A seal that had taken a module from 38.5 s to 10.9 s
  measured flat after an upstream spelling change and was removed (S-16).

### Q-21. Verify that a performance edit changed no statement, and that a green is not vacuous

- **Rule:** After a performance edit, diff the normalized declaration and type text of the whole
  file, re-check at least one real importer, and run negative controls that must fail.
- **Why:** An identical signature is not an identical shape (a fold changed positional shape). A
  module's own green check says nothing about what it exports (S-12). A green can be vacuous (code
  outside the checked block, a `squash₁` meeting a motive that unfolds to a truncation).
- **Detect:** Consumers break after "exports byte-identical"; a seal reports green while names are
  missing.
- **Do:** Deliberately mis-instantiate a slot or swap two components; the check must fail
  (`UnequalTerms`). Add a warm-resolution smoke check that the tree's interfaces load from the
  scratch directory.
- **Limits:** None recorded.
- **Example:** The project's negative controls are its sixteen expected failures, each with
  `-- EXPECT: fail` on its second line and Agda's message quoted in its header; the runner counts
  one as passing only at exit 42. `Examples/M/M10Bad.agda` is a deliberate mis-instantiation: two
  copies of a sealed definition at two variables joined by a path, rejected with `UnequalTerms`,
  `s != t of type Tree`. A gut run that exits 42 without the hole message also fails.
- **Evidence:** Mechanical type-line protection on a 1,036-line literal transform kept the joined
  type text identical. A negative control was rejected at the expected line; a smoke file took 2.4
  s.

### Q-22. Read Agda's own exit code, never the exit status of a pipe

- **Rule:** Capture Agda's exit status before piping its output, and record wall time and exit code
  for every run.
- **Why:** Unsolved constraints exit 42 while the log tail looks clean; `make … | tail` returns the
  exit status of `tail`.
- **Detect:** A gate stays red for a long time while runs "pass".
- **Do:** `agda … > log 2>&1; rc=$?` and then inspect the log. Exclude ill-typed probe rows from
  measurements.
- **Limits:** See H-12 for the full table of exit codes.
- **Example:** A procedure; the runner implements it. Agda's status passes unchanged through
  `timeout` and `/usr/bin/time`, the runner reads it before any filtering of the log, and it records
  wall time and exit code on every line.
- **Evidence:** A `make check | tail -40` reported exit 0 while make had printed `Error 1`; a gate
  stayed red for 38 hours and 187 commits.

### Q-23. Price a heavy object by its frame floor before proving it

- **Rule:** Run the file with a hole in place of the hard part (exit 42 with
  `UnsolvedInteractionMetas`) to measure the frame's floor, seconds and peak RSS, before writing the
  proof; write results incrementally.
- **Why:** The elaboration frame alone can exceed the budget; heavy proofs failed after long runs
  with nothing kept.
- **Detect:** A planned obligation's frame is near the cap or the clock before any proof.
- **Do:** One designed hole; then trim the frame (M-12) if the floor is high.
- **Limits:** An open hole was once 3x slower than the closed term (9.29 against 2.97 s). Warm-cache
  numbers do not hold on a fresh clone.
- **Example:** `run.sh --gut same Examples/S/S8Good.agda` replaces the proof of the one equation
  `same` by a hole: exit 42 with `Unsolved interaction metas`, 0.32 s and 186 MB against 2.62 s
  complete (medians of two runs, 2026-10-12). The frame, four consumers that use the equation, costs
  its import floor; the proof is the rest.
- **Evidence:** Per-obligation warm witness checks: median 1.3 s, p90 2.8 s, worst 49.4 s (60 runs,
  200.5 s).

### Q-24. A timeout that does not move with contention or cap is a term problem

- **Rule:** Compare timeouts across concurrency levels and heap caps; if they are invariant, bisect
  or trim the frame instead of raising the deadline.
- **Why:** Resource starvation would change with load and cap; a non-elaborating term (a spelling
  mismatch, an oversized frame) does not.
- **Detect:** The same deadline is hit at every concurrency and cap.
- **Do:** Bisect (Q-7), trim the frame (M-12), and look for a spelling mismatch (C-1).
- **Limits:** None recorded.
- **Example:** A procedure; no example. The runner fixes both the cap and the concurrency, so the
  invariance test needs runs outside it.
- **Evidence:** 1,800.01-1,800.21 s in eight of ten attempts at 1-5 concurrent processes and two
  caps; the same obligations later closed in under 10 s with a trimmed frame.

### Q-25. A non-completing run gives no profile; bisect into timed harness pieces

- **Rule:** When a run does not complete, do not wait for a profile; bisect the file into harness
  modules and time each, with per-arm abort timers, writing the negative result before the
  measurement.
- **Why:** Agda prints the profile only after completion.
- **Detect:** A long run ends with no error and no profile.
- **Do:** Follow the bisection rules in Q-7.
- **Limits:** Needs a decomposable file.
- **Example:** A procedure; no pair. The runner's `timeout` ends a non-completing run with no
  profile, as for the bad form of C-2 at depth 4 (past a 120 s cap); the same form at depth 3, a
  smaller harness, completes in 9.50 s and profiles.
- **Evidence:** A 46-minute contended run produced nothing; an unmodified copy ran 23:33 without
  finishing; bisection found a depth-6 witness, and the file then elaborated in 57.8 s cold.

### Q-26. Force a cheap type error to print a slot's exact expected type

- **Rule:** When elaboration grinds before you can see a goal, ascribe the slot a deliberately wrong
  cheap value so the `UnequalTerms` error prints the expected type.
- **Why:** The expensive part runs first and hides the target.
- **Detect:** A goal shape cannot be inspected.
- **Do:** For example ascribe `[]` at a vector type; or replace a suspect piece with a dummy to see
  whether the check reaches the next position.
- **Limits:** None recorded.
- **Example:** `Examples/Q/Q26Probe.agda` puts the tree `full 0` in the last argument of
  `subst P (full≡full′ 2)`. Expected failure, exit 42, 0.30 s (median of two runs, 2026-10-12): Agda
  prints `Tree !=< P (full 2)` and the expected type `P (full 2)`, with the implicit endpoints of
  `subst` already solved.
- **Evidence:** Each slot print took about 15 s (15.16 s).

### Q-27. Price a change's effect on consumers and the cost of its new proof separately

- **Rule:** Ask two questions of every interface change: what it costs its consumers (grep the sites
  that unfold the changed definition) and what the new theorem costs to prove (probe it).
- **Why:** A grep predicts consumer impact but says nothing about the new proof itself.
- **Detect:** A planned change is priced only by its consumers.
- **Do:** Probe the new proof in isolation first.
- **Limits:** None recorded.
- **Example:** A procedure; no example.
- **Evidence:** A grep predicted four changes correctly, but one walled at 482 s inside its own
  proof while every consumer was untouched.

### Q-28. Classify a shape by measurement and sweep by class, not by token

- **Rule:** Write a sweep filter that names the CLASS of shape (every iterate form, every alias of a
  field), patch by shape rather than by name, and treat greppable two-token proxies as flags for
  reading a file, not as proof that a line is costly.
- **Why:** A token filter misses sites of the same class; a weak shape reading produces false
  positives and negatives.
- **Detect:** A sweep finds wrong sites in both directions.
- **Do:** Confirm each flagged site with a profile.
- **Limits:** A whole-tree census found only cheap depth-2 sites (worth 0.4-1.2 % of a gap), so that
  cure was not funded.
- **Example:** A procedure; no example.
- **Evidence:** A token filter missed a real site; one false positive cost a whole dispatch; four
  local aliases of one field cost four rounds of about 2 minutes each until patched by shape.

### Q-29. Measure every new module cold, with budgets fixed in advance

- **Rule:** Report every new module's cold check time and peak RSS, profile it when it passes a
  threshold, and fix abort criteria before an expensive probe.
- **Why:** Cheap delivered code was usually cured during construction, not born cheap; a 0.010
  s/line block can be followed by a 0.22 s/line block in the same file.
- **Detect:** A module looks effortless in its final form.
- **Do:** Budgets used in the source development: a 180 s tripwire per definition; a 60 s defect
  line per new module; stop at about 10 s warm per definition; "stop if the delta exceeds +15 s";
  "stop if over 70-90 s cold"; a module over about 120 s cold treated as a conversion blow-up. After
  three attempts at one clause, move on. A hang cannot live in a checked file: keep walls in
  reproducer files.
- **Limits:** Thresholds are project-specific.
- **Example:** The runner fixes the budget before every run: 180 s per example by default and at
  most (`--timeout` can lower it, never raise it). An example that needs more than 180 s at its
  default size is too big for the project; the larger sizes quoted in Example fields are single runs
  within that cap, or are reported as runs past it.
- **Evidence:** A recorded history of a dozen walls cured during construction (A-12). One probe ran
  two hours, wrote a 17 MB log and left an empty report.

### Q-30. Treat documented Agda cost mechanisms from the literature as hypotheses to test at the site

- **Rule:** Use upstream reports as a reading list of mechanisms to test, not as diagnoses.
- **Why:** Documented mechanisms include syntactic-equality failures on large near-identical terms
  (Agda #5801), eager module-application copying (#1646), records with many fields (#6509), eta
  records that do not block evaluation, reductions producing large record terms, instance search
  with implicits (#1952: 320 ms to 364,176 ms), implicit inference that normalizes large terms
  (#5060), projection-likeness (#6203), non-linear large files, and a reformulation that took a
  development from 10 minutes and 70 GB to about 1 s (#7784).
- **Detect:** A new shape appears.
- **Do:** One-flag tests in a renamed copy's pragma (A-2): `--no-syntactic-equality`,
  `--syntactic-equality=N` (affects interface reloading, rebuild first), `--lossy-unification`
  (measurement only); `no-eta-equality` on a record. Other suggestions: split files, explicit
  arguments, `using` imports, private convenience modules, shared subexpressions named in a `where`.
- **Limits:** In the source development `--no-syntactic-equality` made things much slower,
  `--lossy-unification` broke a module, and `no-eta-equality` did not cure record walls (X-6, X-7).
  A universe-polymorphism penalty factor of 2-3 dates from Agda 2.2.x and is stale.
- **Example:** The A-2 pair is a one-flag test in a renamed copy's pragma: `Examples/A/A2Bad.agda`
  sets `--no-syntactic-equality` in its own OPTIONS pragma, 2.50 s against 0.23 s at depth 18, and
  costs what `A1Bad` costs, so the flag did not re-elaborate its dependencies (2026-10-12). The
  `no-eta-equality` test is `R1NoEta` (X-6).
- **Evidence:** None measured beyond A-2 and R-1.

### Q-31. Use instruments that measure what you think they measure

- **Rule:** Wrap `agda` directly when collecting counters, use a wall clock that is comparable
  across processes, keep raw output for every figure, and pin the measuring script.
- **Why:** `/usr/bin/time -l` instruction and cycle counters cover only the direct child. `ps %CPU`
  is a lifetime average. Agda stdout is block-buffered when redirected, so a killed run loses its
  log tail. A monotonic clock read in two processes has two reference points.
- **Detect:** Implausible figures (instructions far too low; a 0.02 s duration for a 479 s run).
- **Do:** `/usr/bin/time -l agda …`; `time.time()` or monotonic within one process, or Agda's
  profile Total; check the measuring script by hash; never let a sibling rewrite it mid-series.
- **Limits:** None recorded.
- **Example:** The runner's log holds two `/usr/bin/time -l` reports. Wrapped around `timeout`, the
  report of a 2.65 s check of `Examples/T/T16Refl.agda` read 19,083,850 instructions retired: the
  counters of `timeout` alone. Wrapped around Agda in the same run, it read 45,344,635,887. Peak
  memory and user time agreed between the two reports (2026-10-12).
- **Evidence:** About 3.2e12 instructions for 268 s wrapping `agda` directly, against 1.4e9 for 300
  s wrapping a Python harness. A monotonic clock across processes gave 0.02 s for a 479 s run. A
  mid-measurement script rewrite lost four figures; a quoted figure drifted from 9.40 to 9.14 GB
  through summaries.

---

## Part 12. Build and tooling

These rules concern build tooling for any Agda project: a build directory with the interfaces, one
or more checkouts of the source tree, and a continuous-integration check. The example project's
runner implements several of them on a small scale, and their Example fields say where.

### T-1. Give each checkout a private copy-on-write clone of the interface cache; never share or symlink it

- **Rule:** Seed a new checkout by cloning the build directory of an existing one with a
  copy-on-write copy, and keep each concurrent writer's interface directory private.
- **Why:** Interfaces are not under version control, so a new checkout starts cold, including the
  dependency library. Agda writes interfaces with no cross-checkout locking, so a shared or
  symlinked directory lets concurrent tasks write into each other's interfaces. Interfaces were
  path-portable between checkouts.
- **Detect:** A probe that takes about a second in the main checkout takes tens of seconds in a
  new one.
- **Do:** `cp -c -R <build dir> <new checkout>/` on APFS (as cheap as a link, but private).
- **Limits:** APFS only; the fallback (a real copy or a cold build) was not measured. A task
  importing most of the tree was not measured. Preventive: no corruption incident was recorded. A
  checkout pre-seeded with interfaces only validates them (1.58 s).
- **Example:** The runner applies it to the cubical library: it clones the library with its
  interfaces copy-on-write (`cp -cR`) into `_build/perf-examples/cubical-0.9/`, with its own library
  registry in `AGDA_DIR`, and keeps the examples' interfaces in a staged project of its own, so it
  never writes the repository's interfaces or the shared dependency cache.
- **Evidence:** Main checkout 1.43 s; new checkout first run 45.79 s, second 1.53 s; with a cloned
  build directory first run 1.58 s; main checkout unchanged (1.48 s). A new checkout's first check
  of a cone took 2,538.40 s cold at 2.54 GB against 3.70 s warm; another first green 421.37 s
  against 1.57 s.

### T-2. Estimate a task's cold cost from its import slice, not from the whole-tree build

- **Rule:** Price a task's one-off cold cost by the transitive import closure of its entry file.
- **Why:** Agda checks only that closure; a probe's slice is a small fraction of the tree.
- **Detect:** A whole-tree figure makes per-task isolation look prohibitive.
- **Do:** Measure the slice once.
- **Limits:** A single sample; heavy-closure tasks were not measured.
- **Example:** The runner's floor line and the ladder of H-9 price each example's import slice (0.06
  to 0.62 s), which is all of the cold cost of an example's dependencies once they are warm.
- **Evidence:** A probe slice built cold in 45.79 s and left a 12 MB build directory against 345 MB
  for the main tree (a 12-minute whole-tree cold build); about 8 % of a task's duration.

### T-3. Price a recompile by the reverse import closure of the edited module

- **Rule:** Estimate a re-check after an edit as a fixed floor plus a rate times the lines of the
  edited module's reverse import closure, measured once per depth class; avoid edits to base modules
  (including prose in literate files) during measurement campaigns.
- **Why:** Freshness is decided by content (A-10), so any byte change re-checks the module and its
  whole reverse closure.
- **Detect:** A one-character prose edit triggers minutes of re-checking.
- **Do:** Change one comment character in one module per depth class and time the whole-tree check
  after each. Warm a fresh cone bottom-up, one module per process, before measuring anything.
- **Limits:** One-slot prices; concurrency reads higher. Measured under load average 3.9-7.2.
- **Example:** The A-10 demonstration: a `--size` run changes one digit in a staged copy, and the
  next run without it re-checks the module, because freshness is decided by content. An edit to
  `Examples/Common/Tree.agda` would re-check the 193 modules that import it (M-17).
- **Evidence:** 97 modules and 33,078 lines: 305.70 s cold (0.00924 s/line), warm 3.25-3.27 s. One
  prose character: 16.38 s at a leaf (1 dependent), 23.92 s (6), 234.99 s (22), 271.76 s (43),
  300.81 s at the prelude (98.4 % of a cold build). `Checking` lines equalled the reverse closure
  count exactly. Model: 3.25 s + 0.01069 s per line (±20 %). Elsewhere 16-305 s by depth; a
  dependent re-elaborated 11.4 s solely because its dependency's interface changed; post-edit checks
  33.78 s and 53.60 s re-checked six dependents.

### T-4. Keep one trusted serial whole-tree invocation, and audit its import closure

- **Rule:** Treat one serial invocation on the root module as the certificate; use parallel
  per-module builds only to warm interfaces; assert on every check that the root's import closure
  equals the set of source files.
- **Why:** The trusted check typechecks only what the root imports; a module outside the closure is
  never checked while the check is green.
- **Detect:** A module outside the root's closure went unchecked.
- **Do:** Keep a serial fallback target. Treat parallel scheduling edges as hints.
- **Limits:** A wrong scheduling edge wastes work but cannot produce a false green.
- **Example:** A procedure; no example. The project has no root module; every example is checked by
  name.
- **Evidence:** A predecessor project cut its full cold check from 157 minutes to about 8.5 minutes
  at `-j4` with per-module heap caps (it settled on `-M6g`); this project budgeted 15 minutes at
  `-j4`.

### T-5. Gate on the whole import closure, in one process, at the cap of the continuous-integration check

- **Rule:** Run the aggregator or closure check with one process at the same heap cap as the
  continuous-integration check, not only the edited module; a "green" means nothing without its cap.
- **Why:** One process that checks the whole closure holds far more heap than any single module, and
  small upstream additions change what downstream modules elaborate (H-8).
- **Detect:** A module green in isolation fails the whole-library check at an unrelated downstream
  module.
- **Do:** Check the module alone first (H-8), then the closure; count dependents first (M-17).
- **Limits:** A Makefile default (`-M16g`) differed from the per-task cap.
- **Example:** A procedure; no example. The project's only closure check is the floor, which imports
  every shared module.
- **Evidence:** Two new public names (33 lines) tipped a heavy downstream module over a 4 GB cap; a
  module green alone at 0.82 s (or 933 MB in 4.16 s) failed the closure check in 14-217 s.

### T-6. Run full cold checks in the background, batched, and never under live edits

- **Rule:** Launch whole-tree cold checks as tracked background jobs, batch them (every three or
  four changes or about 1,000 added lines) with warm checks between, and never start one while
  anything edits the tree or its data files.
- **Why:** A check reads files mid-write; a gate that reads a data file fails on a change made
  during its run.
- **Detect:** Spurious gate failures while agents write.
- **Do:** Bring data files current before the gate.
- **Limits:** A warm check does not catch every downstream cost change.
- **Example:** A procedure; no example. The runner stages a copy of the sources before it checks
  them, so an edit made during a run does not reach that run.
- **Evidence:** A full cold check took about 12 minutes (11:44 and 3:28.6 at two dates); a ledger
  update during a gate run cost two 30-minute gate runs.

### T-7. Bound every Agda run with a wall clock, and control process lifetimes

- **Rule:** Run every Agda invocation under a wall-clock cap fixed in writing beforehand, in its own
  session or process group; reap orphaned Agda processes; check liveness and process start time
  before killing a recorded process group.
- **Why:** A heap cap does not stop a run that is slow but not memory-bound (H-11). Agda emits no
  timeout code and macOS has no `timeout` binary. A deadline that kills a driver can leave the
  agent's own Agda alive at parent PID 1. PIDs are recycled, so killing a recorded group can kill
  unrelated work. A long run cannot be interrupted by messaging the agent that drives it.
- **Detect:** Runs that last hours; orphaned `agda` at 100 % CPU; a scheduler that sees a free slot
  beside orphans.
- **Do:** A perl `alarm` wrapper (a missing `timeout` exits 127 before Agda starts); kill by the
  real process tree; separately kill any `agda` at parent PID 1 older than the deadline (confirmed
  by a second census); compare the recorded start time with the live process before any kill; count
  live Agda processes on the system, not scheduler slots, when admitting work. Caps used: 30 minutes
  per invocation; 20 or 40 minutes by module class; 120, 300, 900 or 1,800 s by run type.
- **Limits:** Killing a group you did not start can kill live work.
- **Example:** The runner bounds every Agda process with GNU `timeout` (180 s by default and at
  most), which signals the whole process group, and reads Agda's own exit status through it. macOS
  has no `timeout` of its own; the runner uses the one of GNU coreutils.
- **Evidence:** Runs of 3.06 h (11,034 s), 3 h 06 min and 4 h 15 min with heap caps only, the stop
  instruction queued behind them. Two orphans ran 153 and 145 minutes and stalled a scheduler for 2
  h 07 min. A deadline routine fired `killpg` on dead PIDs twice; an earlier incident killed two
  live agents. The largest single Agda block in the source development's records was 1,604,413
  ms; the 3.06-hour case became a priced 15.0 s route with a clock cap and a different shape.

### T-8. Record "killed" separately from "failed", resume deaths, and bound automatic retries

- **Rule:** Record the exit signal or kill reason for every Agda child, add an explicit "killed"
  state beside pass and fail, re-queue a run that died mid-way on the same checkout instead of
  judging it, keep partial artifacts when parking a task, and require a changed fact before any
  automatic retry or re-split.
- **Why:** A watchdog kill can be recorded like an unsolved obligation; a half-written probe from a
  dead worker exits 42 and looks like a stated failure; retry-on-timeout re-runs unchanged input;
  successors inherit the parent's failure shape.
- **Detect:** A re-run of a "failed" command exits 0 by hand; tasks loop on the same timeout until
  an attempt limit; split chains grow without progress.
- **Do:** Cross-check results against the watchdog log. Save bisection files and floor measurements
  at park time and pass them to the successor. Cap split depth; require a different exit status,
  memory figure or obligation before spawning another successor. Route on exit status only for clean
  exits.
- **Limits:** Some fixes were proposed but not shipped in the source development; an in-memory death
  flag is lost on restart.
- **Example:** A procedure; no pair. The runner records the exit code of every run and the reason
  for a failure (the last lines of the log); it never retries a run.
- **Evidence:** A watchdog logged a kill 7 s after a check began while the outer process exited 0.
  One heavy check hit 1,800 s on all five attempts and its seven bisection files never reached the
  shared tree; the successor re-measured the floor from cold. Two dead workers were routed as
  failures before the fix. A heap-walling task produced two split generations, all exit 251; a
  non-memory chain reached 38 generations.

### T-9. Keep check targets honest: non-target names for walling files, and gates that really run

- **Rule:** Give files that are not meant to typecheck (walling bisection arms, floors with holes,
  superseded shapes) a non-`.agda` extension when you write them, and make every typecheck gate
  prove that it ran (a non-empty target list, exact module-name case, untracked files included, a
  positive control).
- **Why:** Harnesses that check every `.agda` file re-wall known walls; a case-folding filesystem
  hides a mismatched module path that would make a target filter match nothing elsewhere; `git diff`
  and `git ls-files` do not list untracked files.
- **Detect:** A correct deliverable is parked because a kept bisection arm walled (exit 251) or a
  floor with holes failed (exit 42); a suite exits 0 without running.
- **Do:** `.agda.txt` for trial and wall files (rename walled files, for example `.agda.walled`).
  Assert the number of checked targets is greater than 0 outside the runner's main function. Include
  `git ls-files --others --exclude-standard`. Test gates with a deliberately violating file.
- **Limits:** A trust issue rather than a speed issue, but it decides which walls you pay for.
- **Example:** A project convention. Examples that Agda rejects keep their `.agda` name and say
  `-- EXPECT: fail` on their second line, and the runner requires exit 42 for them; holes exist only
  in staged copies made by `--gut`; and a target that expands to no example stops the run with
  `no examples match`. The two conventions solve one problem: a check target that is meant to fail
  must not look like a failure, and a check must prove that it ran.
- **Evidence:** One task failed on the first of seven bisection arms; another on a holed floor;
  retries cost four or more attempts each; an acceptance harness timed out at 1,800 s four to five
  times on walling files while the probe passed in 1.5-2.3 s. 21 suites existed, 4 ran, 2 stayed red
  for hours. A new module evaded a timing gate as an untracked file.

### T-10. Move retired modules out of the root's import closure and the library include path

- **Rule:** Move zero-consumer modules outside the source directory and the include path, so no
  gate or build reaches them, and re-measure the wall after the move.
- **Why:** Anything reachable from the root (or wired into an aggregate) is checked every time.
- **Detect:** Zero-consumer modules cost hundreds of seconds per cold check.
- **Do:** Verify with a deliberately violating file that gates no longer see the retired modules.
- **Limits:** Scripts that discover inputs through `git ls-files` need explicit filters.
- **Example:** A procedure; no example.
- **Evidence:** Archiving sixteen zero-consumer modules removed 320.4 s (attributed); 33 more were
  priced at 140.97 s; the measured wall after the first archival plus one seal came in 45 s better
  than predicted (677.4 against 722.4 s).

### T-11. Keep measurement records outside the disposable build directory

- **Rule:** Move any non-reproducible measurement (cold profiles, timing logs) to a tracked
  directory when it is first cited.
- **Why:** The build directory is ignored and cleaned; a cold profile cannot be regenerated exactly
  because the machine drifts.
- **Detect:** Cited profiles live one `make clean` away from deletion.
- **Do:** Classify build outputs (toolchain, exhaust, evidence, runtime).
- **Limits:** None.
- **Example:** The runner writes `results.tsv` and its logs under `_build/perf-examples/`, which is
  disposable. Each figure this handbook cites is therefore copied into its rule with the size and
  the date, and the examples can be re-run to reproduce it.
- **Evidence:** A re-run of an identical tree cost 11.2 % more; deleting a 163 MB interface store
  costs a twelve-minute cold build.

### T-12. Get names, include roots and fixtures right

- **Rule:** Name directories under an include root as valid module names, give probes names distinct
  from the modules they probe, add include roots instead of copying files, and keep non-cubical gate
  fixtures free of Cubical imports.
- **Why:** A `.` splits a module qualifier and `_` splits a mixfix name; two include roots sharing a
  module name are ambiguous; `-i` paths resolve against the current working directory; a module's
  declared name must match its path relative to an include root; copies defeat interface validation
  and go stale; importing a `--cubical` module into a module without the same infective option is
  rejected under `--safe`.
- **Detect:** `ParseError`, missing-module, `AmbiguousTopLevelModuleName`, `FileNotFound`,
  `ModuleNameUnexpected`, or `InfectiveImport` errors.
- **Do:** Capitals, digits and dashes in scratch directory names; builtin `Set` only in fixtures.
- **Limits:** None.
- **Example:** A project convention. Each module's name is its path below the include root `.` of
  `examples.agda-lib` (`Examples.S.S1Bad` in `Examples/S/S1Bad.agda`); the variant suffixes are
  capitalized words, so no name contains a `.` or a `_` of its own; and every module carries
  `--cubical --guardedness`, because the cubical library 0.9 is compiled with `--guardedness`, which
  is infective.
- **Evidence:** A builtin-only fixture checked in 0.35 s; a moved probe imported in place with both
  roots added (1.37 s; 2.35 s cold).

### T-13. Add a cost gate; correctness gates are blind to slow modules

- **Rule:** Compare each changed module's cold time against its own recorded figure, require a
  per-definition profile for any module above a share of the tree, and store seconds beside lines.
- **Why:** A slow module typechecks correctly, so no correctness gate notices it; a wrong-form read
  lemma (S-6) is caught only by timing.
- **Detect:** A module reaches a large share of the tree unnoticed.
- **Do:** A regression threshold of 1.25x; a profile for any module at 2 % or more of the tree; keep
  it out of the commit hook (it costs minutes) but run it on every source change; include untracked
  new modules; keep denominators current.
- **Limits:** It cannot say why a module is slow.
- **Example:** None. The project has no cost gate; `results.tsv` holds a timestamped figure for
  every run, which a gate could compare against the figures in this handbook.
- **Evidence:** One module reached 0.94 s/line and 44 % of the tree with no check failing. A stale
  profile denominator 2.7x too large (1,072 against 395 s) hid modules between 7.9 s and 21.4 s.

### T-14. Iterate in small probe files; import compiled modules, restate only small terms

- **Rule:** Develop and bisect heavy content in scratch probes (renamed module, warm dependency
  interfaces), import compiled library modules rather than chains of scratch modules, and restate a
  short term only when no conversion against its imported spelling is needed.
- **Why:** Each error cycle on a heavy file re-elaborates up to the failure. Importing a scratch
  chain re-elaborates it in the measuring process (H-9). But restating a term creates a second
  spelling (C-1), and restating a library row re-elaborates its expensive type. The two pieces of
  advice in the source development's records ("restate, do not import" and "import, do not restate")
  are both right, for different imports.
- **Detect:** Error cycles of many minutes; first greens that take minutes and later re-checks
  seconds.
- **Do:** Import stable, compiled modules; restate small types from throwaway modules; copy a small
  shape (tens of lines) instead of importing a heavy module.
- **Limits:** Some walls reproduce only in the real file (Q-7).
- **Example:** The examples follow it: each is a small probe that imports compiled library modules
  and `Examples.Common`, never another example, and the two tree spellings are defined once, in
  `Tree.agda`, and restated nowhere.
- **Evidence:** Four cold cycles of about 15 minutes on a 14.5-minute file; a module at about 28
  min cold with five heap deaths in development. A cross-file respelling 155 s against 1.74 s with
  one spelling; a value-equation row restated costs about 101 s. A re-typed term landed within 1 %
  of the floor's peak RSS.

### T-15. Record each performance countermeasure at its site

- **Rule:** Put a short `-- perf: <trigger>` comment on each seal, respelling, explicit implicit,
  Σ-instead-of-record or other reshape.
- **Why:** The reason is invisible in code and needs type information, so lexical linters cannot
  enforce it; countermeasures get "simplified" away and walls return.
- **Detect:** A seal or reshape without a nearby marker.
- **Do:** Build a ledger from the markers to carry wall-risk history.
- **Limits:** None.
- **Example:** A project convention: the header comment of every example names its rule, its form
  and what costs, so the reason for each form is written at its site.
- **Evidence:** 134 of 155 `opaque` blocks lacked a nearby marker; a ledger built from 47 in-source
  markers carried the history; a source project carried 3,963 explicitly spelled implicits and 139
  seals.

### T-16. Reflection and macros are allowed under `--safe` but are not a speed lever by themselves

- **Rule:** Judge generated proof by two measured questions: is it smaller, and does it keep the
  tree inside its time budgets; treat conversion blow-up as the only veto.
- **Why:** A macro produces the same terms; it changes lines, not elaboration.
- **Detect:** A proposal to replace many hand-written sites by a macro "for speed".
- **Do:** Measure seconds separately.
- **Limits:** Reading cost was never measured; nothing showed such a refactor would buy seconds.
- **Example:** Medians of two runs, depth 18, 2026-10-12. `Examples/T/T16Refl.agda` proves
  `full size ≡ full′ size` with a macro that emits `refl`: 2.62 s, as the hand-written `A1Bad` (2.60
  s), and 45.3e9 instructions retired against 45.2e9. `T16Lemma.agda` uses a macro that emits
  `full≡full′ size`: 0.33 s, as `A1Good` (0.31 s). The macro decides which term is written; the term
  decides the cost.
- **Evidence:** A macro and a data layer both typechecked under `--cubical --safe --guardedness`;
  the macro was 54 lines against 78.

---

## Part 13. Anti-patterns and remedies that did not work

Each entry records something that was tried, measured, and failed, with the reason and what worked
instead. They are as important as the cures: most of the source development's lost time went
into repeating them. Each entry's Example field points to the example of the rule it cites.

### X-1. Transplanting a cure because the site looks similar

- **Rule:** Do not apply a cure because a site looks like one where it worked.
- **Why:** The new sites had different mechanisms (Q-5).
- **Detect:** The plan is to try this: abstract-carrier restatement, read-lemma sealing,
  seal-at-birth and a telescope lift, each copied from a site where it had worked.
- **Do:** Profile, classify, gut-test, then cure (Q-1, Q-5, Q-6, Q-19).
- **Limits:** The one transplant guided by diagnosis worked (a 26-minute heap wall to 1.28 s).
- **Example:** The seal of S-1 transplanted to the S-16 site: `Examples/S/S16Bad.agda`, with the
  seal, 0.24 s against `S16Good.agda`, without it, 0.25 s; at its own site the same seal takes 7.09
  s to 0.25 s (Q-19).
- **Evidence:** Four of five transplants in one day failed: 8 GB exhausted twice; 203.3 against
  203.5 s; a seal 1.9x slower; 52.9 to 53.2 s; a telescope lift 204.7 to 308.8 s.

### X-2. Sealing the wrong component

- **Rule:** Do not seal a component until a profile shows consumers walking its body.
- **Why:** A seal stops one name from unfolding; the cost was elsewhere (S-15).
- **Detect:** The plan is to try this: sealing the element instead of its certificate; the invoked
  lemma instead of the operation whose argument is normalized; a reflected rank value; a consumer
  alias that was not the repeated invocation; a numeral predicate used in telescope types; the
  inputs of a term whose cost was a path spelling; a definition whose cost was a `with`.
- **Do:** Use the matching rules instead: S-2, S-8, A-8, P-3, E-4.
- **Limits:** Seals that do nothing are harmless for time but hide the real cause.
- **Example:** `Examples/S/S2Bad.agda` seals only the small index of a pair whose other component is
  heavy: 7.12 s, what the unsealed `S1Bad` costs, against 0.24 s with the whole pair sealed
  (`S2Good.agda`, depth 18, 2026-10-12).
- **Evidence:** No measurable change (12 ms to 10 ms; 83 ms of 8,236 ms; 202.45 to 178.45 s with 173
  s left; six walls with the seal).

### X-3. Re-running a heap wall, or raising the cap to get past it

- **Rule:** Do not re-run a heap wall unchanged, and do not escalate the cap as a cure.
- **Why:** Elaboration is deterministic; exploding memory moves the failure point (H-4, H-5).
- **Detect:** The plan is to try this: automatic re-runs of the same bytes; escalating `-M2g` to
  `-M4g`, `-M4g` to `-M8g`.
- **Do:** Use the matching rules instead: H-6, Q-7, M-15.
- **Limits:** One deliberate cap increase is a legitimate test; repeated escalation is not.
- **Example:** A procedure (H-6): the walls met while writing the examples were recorded once and
  replaced by smaller sizes.
- **Evidence:** The same wall each time (four times in 39 minutes); walls at every cap tried; a term
  that walled at 2.62 GB walled again at `-M4g`.

### X-4. Adding module layers to share work

- **Rule:** Do not add a module layer in order to share work.
- **Why:** Module applications copy; layers add copies and telescope substitutions (M-6, M-7, M-10).
- **Detect:** The plan is to try this: shared frames with abstract arguments, a hoisted frame layer,
  an alias of a byte-identical duplicate, an abstract-stack inner module, narrowing by moving one
  dead export to a remainder module, deduplicating sealed constants across modules.
- **Do:** Fewer applications, fewer copied definitions, cheaper copied types: record bundles (M-11),
  one generic frame (M-13), deletion (M-14).
- **Limits:** A narrowing module can win when measured (M-7).
- **Example:** The pair of M-7: an intermediate module that re-exports `Kit`, applied at 48 sites,
  `Examples/M/M7Bad.agda`, against `M7Good.agda`, which applies `Kit` directly: 0.51 s against 0.43
  s (+19 %, medians of two runs, 2026-10-12).
- **Evidence:** +17.23, +10.88, +3.29, +2.82 and +3.18 s; zero yield for the dedupe.

### X-5. Compression for seconds

- **Rule:** Do not compress code in order to save seconds.
- **Why:** Consumers unfold folded types; kit parameters are paid per site; seconds concentrate in a
  few definitions (R-5, M-13, M-16, Q-18).
- **Detect:** The plan is to try this: folding hand-written conjunctions into a generic fold, shared
  kits with many parameters, kits as new modules, deleting cheap dead lines, deduplicating,
  re-flowing.
- **Do:** Delete unconsumed content (M-14); compress only where measured.
- **Limits:** Deleting unconsumed content does save seconds (M-14).
- **Example:** A procedure; no example. The lines-against-seconds pairs are in Q-18.
- **Evidence:** Folds 2.9x slower for consumers and a 12 GB wall; kits +0.85 s and +1.23 s; 240 dead
  lines -0.50 s (noise); 315 lines -11.8 s of 186.43 s; a 15.7 % line cut within noise.

### X-6. `no-eta-equality` and other record-local fixes for a walling record field

- **Rule:** Do not try to fix a walling record field from inside the record.
- **Why:** The field TYPE is the cost (R-1).
- **Detect:** The plan is to try this: `no-eta-equality`; pattern matching instead of `open`; a
  continuation with `with`-bound fibers; deleting the consumer; replacing two applications by
  qualified names.
- **Do:** Move the field to the telescope, a Σ, or inline it at each use.
- **Limits:** Records of cheap fields are fine and can win (M-11).
- **Example:** `Examples/R/R1NoEta.agda` is the walling record of R-1 with `no-eta-equality`: 2.05 s
  and 498 MB against 2.08 s and 498 MB for `R1Bad.agda`, and 0.32 s for the field as a module
  parameter (`R1Good.agda`, depth 18, 2026-10-12).
- **Evidence:** 133 s and a wall; walls with and without eta; more than 600 s; still walls; 116.63
  against 132.91 s, wall uncured.

### X-7. Global flags as cures

- **Rule:** Do not use global conversion or unification flags as cures.
- **Why:** The syntactic-equality shortcut is what keeps conversions cheap (A-2); lossy unification
  drops solutions.
- **Detect:** The plan is to try this: `--no-syntactic-equality`, `--lossy-unification`.
- **Do:** One spelling (C-1). Test flags in a renamed copy's pragma.
- **Limits:** They remain useful as one-off diagnostics in a renamed copy (Q-30).
- **Example:** `Examples/A/A2Bad.agda`, with `--no-syntactic-equality` in its pragma: 2.50 s against
  0.23 s at depth 18 (A-2).
- **Evidence:** More than 13x slower (unfinished at 1,840.76 s against 140.57 s); a failure after
  669 s with `n != suc n`. On the command line the first flag re-elaborated the whole closure.

### X-8. Partial fixes for a spelling mismatch

- **Rule:** Do not half-fix a spelling mismatch.
- **Why:** Only removing the mismatch removes the conversion (C-2).
- **Detect:** The plan is to try this: a shallow-index restatement left at the deep index; an
  abstract stage function as a module parameter; an opaque wrapper around the level; respelling one
  site only; an equation bridge arm; a seal on the definition.
- **Do:** Respell the statement in the produced form, or climb one step at a time.
- **Limits:** Below about depth 3 the mismatch is free anyway (C-2).
- **Example:** `Examples/C/C2Half.agda` respells only the innermost of the three steps of `C2Bad`:
  9.48 s against 9.50 s for the bad form and 0.61 s for the full respelling `C2Good` (depth 3,
  medians of two runs, 2026-10-12).
- **Evidence:** 454,449 ms; within 3-4 % of the bare ladder; 419,218 against 418,031 ms; the cost
  moved to the parent (237 to 242 ms) or one level deeper (42x worse); +0.75 %; -0.19 %.

### X-9. Abstracting the wrong thing

- **Rule:** Do not abstract anything the profile does not name.
- **Why:** The heavy term was still in the telescope, or the cost was non-locality (M-2, M-5, C-15).
- **Detect:** The plan is to try this: abstracting only the target carrier while the source
  presentation stayed in the telescope; abstracting a recursion's value as a parameter; lifting
  concrete indices into parameters when the tree was built from defined functions; abstracting a
  frame that still parameterized a tree's text.
- **Do:** Abstract the source completely, define data locally, parameterize on the tree itself.
- **Limits:** Abstraction at the right place is the strongest cure (M-1 to M-3).
- **Example:** A procedure; no example. Abstraction at the right place is the M-1 to M-3 pairs.
- **Evidence:** Heap exhaustion at 10:26 and 26:10; more than 400 s; 204.7 to 308.8 s; readings
  forced to stay parameters.

### X-10. A "cheaper" replacement built from sealed parts

- **Rule:** Do not rebuild an expensive construction from sealed parts when its defining equation
  needs extensionality at that term.
- **Why:** A tower assembled from sealed parts can still explode under extensionality.
- **Detect:** The plan is to try this: rebuilding an expensive construction from cheap sealed
  pieces.
- **Do:** Keep the expensive original behind one sealed equation alias.
- **Limits:** Measured at one site.
- **Example:** Not reproduced small; no example. The extensionality cost it cites is the pair of
  C-18.
- **Evidence:** 30 s to killed past 600 s, because its defining equation needed extensionality at
  the very term (C-18).

### X-11. Writing more types where inference already had the answer

- **Rule:** Do not add type annotations that restate what inference already knows.
- **Why:** A second spelling forces a conversion. C-7 is the rule; I-7 says where a written type is
  needed instead.
- **Detect:** The plan is to try this: ascribing a codomain to a constructed term; restating a
  composite equation's type and filling it with itself; spelling a big evaluator output as its
  definitionally equal truncated Σ; explicit `PT.rec` motives on consumer-side destructures.
- **Do:** Write types only where Agda would otherwise create a metavariable (I-7).
- **Limits:** See C-7.
- **Example:** `Examples/C/C7Bad.agda` against `C7Good.agda` (C-7).
- **Evidence:** Walls at 4 GB after 1,525-1,617 s (C-7); more than 400 s (C-8); 56,117 to 57,631 ms
  (C-1); 59.2-59.8 against 57.4 s for explicit motives.

### X-12. Restructuring around a cost without removing it

- **Rule:** Do not restructure around a forced normalization; remove the normalization.
- **Why:** The forced normalization was still present.
- **Detect:** The plan is to try this: hoisting a truncation motive, type synonyms and lambda splits
  (E-12); innermost `PT.rec` plus `∣_∣₁` instead of `PT.map`, and witnesses by projections (E-11);
  typed and untyped `where` names and corrected chain spellings around a proof-argument recursion
  (C-25); an explicit-equation `subst` bridge where the conversion was elsewhere (P-5); every
  assembly of a transport inside a Σ in a heavy frame (P-6); the same implicit-index repair at the
  next step (I-1).
- **Do:** Change the statement or remove the comparison.
- **Limits:** Sometimes no cure exists at the cap (P-6).
- **Example:** The `with` examples of E-2 (depth 16, 2026-10-12). Making the scrutinee a variable
  restructures the split without removing the normalization of the goal:
  `Examples/E/E2Variable.agda` 6.04 s against 9.91 s for `E2Bad.agda`. Sealing the whole goal
  removes it: `E2Sealed.agda` 0.86 s.
- **Evidence:** No movement in each case (kills at about 20 s; walls; grinding past caps; 20 min at
  9.4 GB).

### X-13. Trusting a measurement that measured something else

- **Rule:** Do not trust a figure whose caliber you have not checked.
- **Why:** See Q-8, Q-13, Q-15, Q-17.
- **Detect:** The plan is to try this: warm figures as prices; isolated miniatures as reproductions;
  slice rates as content rates; figures from a contended machine; a whole-tree control from another
  day; a stale profile denominator.
- **Do:** One caliber, paired designs, in-situ bisection.
- **Limits:** None recorded.
- **Example:** A procedure; the warm figure of Q-8 (0.22 s for a module that takes 2.50 s cold) is
  the commonest case.
- **Evidence:** Gates that passed a 70x regression; walls that did not reproduce; projections off
  3-5x; a 40x user-time inflation; a hidden band of 7.9-21.4 s modules.

### X-14. Inferred diagnoses that measurement refuted

- **Rule:** Do not act on an inferred diagnosis.
- **Why:** Mechanism reasoning predicts signs, not magnitudes.
- **Detect:** The plan is to try this: blaming, without measuring: a `refl` on a count (20 minutes,
  9 GB); concrete numerals in a split; a fiber extraction (66 s); a membership head over four
  layers; the depth of a HIT presentation; "the cost is the recursion"; two agents editing one file;
  "the statement is expensive".
- **Do:** Keep the measurement, kill the inference (Q-19).
- **Limits:** Mechanism reasoning is still useful for predicting the sign of a change. An
  inference from matched profile totals is also an inferred diagnosis: the source development
  split a 17.8 s unattributed residue into `OccursCheck` and `TypeSig` that way, and the examples
  of A-9 refute it for signatures and for occurs checks inside definitions.
- **Example:** The A-9 modules (2026-10-12): an occurs check in a definition's body is billed to
  that definition (`Examples/A/A9Occurs.agda`, 249 ms of `Typing.OccursCheck` inside the definition
  `solved`), the same check in a module application's argument to `Miscellaneous` (`A9Apply.agda`,
  257 ms), and a conversion in a signature to its definition (`A9Good.agda`).
- **Evidence:** The `refl` took 4 s; the numerals 1.51 s; an opacity arm refuted the fiber; the
  bisect refuted both structural guesses; the recursion attribution was wrong by about 500x (it was
  a spelling); the heap death was a stale interface; the statement cost was a body argument (82 ms
  after lifting).

### X-15. Telescope and bundle edits without a measured mechanism

- **Rule:** Do not fund a cure whose ceiling is below the noise band.
- **Why:** The lever was below the noise band (Q-11) or the mechanism absent (M-11).
- **Detect:** The plan is to try this: bundling three small restated telescopes; small telescope
  edits on a large module; removing a module application in favour of direct application.
- **Do:** Fund only cures whose ceiling exceeds the band.
- **Limits:** Paired, order-reversed designs can resolve smaller effects (Q-11).
- **Example:** A procedure; the spreads of Q-11 (1.2 % median, 3.0 % and 5.8 % for the A-12 pair)
  are the band against which a cure's ceiling is judged.
- **Evidence:** 0.06-0.34 s inside a 1.5-1.7 s spread; "+8 s" inside an 8.2 s spread; 10 ms through
  the application against 23 ms direct.

---

## Appendix A. Quick checklist

Every rule named below has an Example field; `run.sh <rule ID>` in the example project runs its
modules.

Before writing a heavy module:

- [ ] Carrier, indices and operations are module parameters; the concrete object enters once, by
      application (M-1, M-2).
- [ ] No transparent presentation applied to a constructed argument appears in any statement type,
      hypothesis type, or record field type (C-10, S-9, R-1).
- [ ] Every heavy construction, search, recursion, built tree and certificate is sealed at birth,
      with read lemmas in the form consumers use (S-1 to S-6).
- [ ] Each object has one spelling everywhere it is compared; no iterator against explicit chain; no
      aliases for environments (C-1 to C-4).
- [ ] Proof arguments used in both type and body are named once (C-5).
- [ ] Defining equations are hypotheses closed by `refl` at the call site (C-9).
- [ ] Data types are declared at top level over abstract parameters (R-4).

While writing:

- [ ] Every eliminator branch and every `PT.rec` payload has a written type (E-1, E-8).
- [ ] No `with` over heavy goals or search results; decisions are arguments; pairs are read by
      projection (E-2 to E-4).
- [ ] Numeral splits use the library eliminator when types compute on the numeral (E-5).
- [ ] Implicits that pass through defined functions or large concrete terms are explicit; module
      levels are pinned (I-1, I-4).
- [ ] Paths are written as direct interval lambdas; propositions are related by two directions; no
      transport of heavy predicates at concrete sites (P-1 to P-6).
- [ ] No codomain ascription that restates an inferred type (C-7).
- [ ] Every binding in an `opaque` block has a signature; top-level seals at column 0 (S-12).
- [ ] Heavy new content goes in a new leaf module with few dependents (M-15, M-17).

When something is slow:

- [ ] Exit code read directly; death classified (Q-22, H-12).
- [ ] Interface moved aside; dependencies warm; one Agda process (Q-8, Q-9, Q-13).
- [ ] Per-definition profile; concentrated or diffuse; internal profile if nothing is charged (Q-1,
      Q-2, Q-4).
- [ ] Mechanism classified with a gutted body (arguments gutted too) (Q-5).
- [ ] Gut test bounds the cure; one change; paired order-reversed runs; floor reported (Q-6, Q-10,
      Q-11).
- [ ] Consumers and downstream gates re-measured; `-- perf:` comment left (Q-20, T-15).
- [ ] After a structural change, seals in its cone re-tested against an unsealed arm (S-16).

Process:

- [ ] `GHCRTS="-A64m -I0 -M<n>g"` verified; wall-clock cap set in advance (H-1, H-2, T-7).
- [ ] Machine memory budget at about 1.35x the cap per process; watchdog above the cap (H-3, H-10,
      H-13).
- [ ] Never re-run a heap wall unchanged (H-6).
- [ ] Walling arms saved as non-`.agda` files; gates proven to run (T-9).

---

## Appendix B. Evidence summary

Selected before and after figures. "Factor" is rounded to an order of magnitude where the "after"
figure was a non-completion bound. "Example" gives the times of the rule's bad and good example
modules (2026-10-12) at the size stated in the rule; "not small" means that the example shows the
pattern but not the cost, and "-" that the situation has no example of its own.

| Rule | Situation | Before | After | Factor | Example |
| --- | --- | --- | --- | --- | --- |
| C-2 | Iterator against explicit chain at depth 4 | 495.23 s | 6.65 s | ~75x | 9.67 s / 0.60 s (depth 3) |
| C-2 | Identity bridge between two spellings | 438,043 ms | 11 ms | ~40,000x | - |
| C-1 | Formula identity under an evaluator | 29,415 ms | 59 ms | ~500x | 2.99 s / 0.24 s |
| C-5 | Proof `refl` inline in type and body | 150,133 ms | 220 ms | ~680x | 1.06 s / 0.46 s |
| C-4 | Module projection against direct application | killed 155 s | 1.74 s | ~100x | not small |
| C-3 | Abbreviated environment | 207 s | 2.84 s | ~70x | 5.37 s / 0.23 s |
| C-9 | Expensive term at a concrete argument | 2,237 s | 1.5 s | ~1,500x | 3.20 s / 0.24 s |
| C-9 | Level inlined at six sites | 144.55 s | 1.76 s | ~80x | - |
| C-12 | Witness at depth 6 | killed 631 s | 59 s | >10x | 10.04 s / 0.59 s (depth 3) |
| C-17 | Placement transform of a 651-node tree | 8 GB in 55 s | 25.6 s | wall to green | 1.44 s / 0.99 s |
| C-19 | Union-based operation | >6 min, >30 GB | 7 s | >50x | not small |
| C-21 | Image construction against carving | 254.22 s | 1.73 s | ~150x | not small |
| C-23 | Decision welded into returned data | >1,200 s, 8.7 GB | ~1 s | >1,000x | 1.61 s / 0.23 s |
| C-26 | Library round-trip isomorphism | 481.7 s | 2.1 s | ~230x | not small |
| S-1 | Numeral family and projections sealed | >600 s | 0.3 s | >2,000x | 7.09 s / 0.25 s |
| S-2 | Certificate sealed | >600 s | 0.259 s | >2,300x | 7.12 s / 0.24 s |
| S-3 | Built tree sealed | 376 s | 3.8 s | ~100x | 1.88 s / 0.85 s |
| S-3 | Three formula builders read under satisfaction sealed | 38.55 s | 1.22 s | ~30x | - |
| S-3 | Three builders in one witness tuple sealed (hot row) | 4,867 ms | 68 ms | ~70x | - |
| S-5 | Well-order sealed with one read lemma | 99.78 s | 9.31 s | ~11x | 4.01 s / 0.38 s |
| S-5 | Least-element search over opaque Σ carrier | 100.64 s | 1.14 s | ~90x | - |
| S-6 | Read lemma restated at consumers' form | 939 s | 199 s | ~5x | 7.15 s / 0.24 s |
| S-8 | Expensive import invoked once | 174.7 s | 89.3 s | ~2x | 9.45 s / 2.53 s |
| S-9 | Four exposed layers sealed | 90.1 s | 43.9 s | ~2x | 2.54 s / 0.40 s |
| E-1 | Trichotomy with inferred branch types | 693 s, 13 GB | 2 s | ~350x | 7.03 s / 0.41 s |
| E-1 | Inline eliminator lambdas | >595 s | 27 ms | >22,000x | - |
| E-4 | `with` destructuring of a record | 6 x 8 GB walls | 3 s | wall to green | 8.33 s / 0.34 s |
| E-5 | Numeral split by clauses | 8 GB at 373.93 s | 1.64 s | wall to green | not small |
| E-8 | `PT.rec` payload inferred | >140 s | 2.1 s | >70x | not small |
| E-9 | Nested truncation eliminators | >400 s | 2 s | >200x | not small |
| I-1 | One implicit formula index | 74 min | 66-69 s | ~65x | 5.51 s / 0.26 s |
| I-1 | Implicit index at a huge argument | 8 GB in 171 s | 4 s | wall to green | - |
| R-1 | One heavy record field | 8 GB in 101 s | 1.04-1.14 s | wall to green | 2.08 s / 0.32 s |
| R-1 | Twelve heavy fields to module parameters | 6 h | 20 s | ~1,000x | - |
| R-4 | Data declared inside a parameterized module | 345.5 s | 1.4 s | ~250x | 2.12 s / 0.32 s |
| M-2 | Generic restatement with source abstracted | 8 GB wall | 1.28 s | wall to green | 4.88 s / 0.35 s |
| M-3 | Concrete body applications lifted into parameters | 374.3 s | 82 ms | ~4,500x | 8.16 s / 0.35 s |
| M-4 | Walk as a function against as a module | >4 min | ~13 s | >18x | 4.93 s / 1.51 s |
| M-5 | Data reached from another module | 221-225 s | 2.4 s | ~90x | 6.42 s / 0.33 s |
| M-6 | 56 identical module applications to one (tree profile) | 149.59 s | 142.02 s | 1.05x | 0.42 s / 0.35 s |
| M-11 | Telescope bundled into a record (DeadCode) | 13,018 ms | 95 ms | ~140x | 1.56 s / 0.62 s |
| M-12 | Frame trimmed to used facts | 209.82 s | 122.45 s | 1.7x | 0.84 s / 0.38 s |
| M-14 | Unconsumed section deleted | 150.2 s | 11.5 s | ~13x | 2.37 s / 0.34 s |
| M-15 | Block moved to a new module | wall (860 s for part) | 465.59 s | wall to green | not small |
| P-1 | `cong` over a lambda at concrete types | >6 min per file | ~1.7 s | >200x | 8.71 s / 0.73 s |
| P-3 | `ΣPathP` against an interval lambda | 160,042 ms | <10 ms | >16,000x | 8.33 s / 0.73 s |
| P-4 | Path between propositions against two directions | 386 s | 1.9 s | ~200x | not small |
| P-8 | Computed path in a family against `J` | >570.93 s | 2.53 s | >200x | 3.53 s / 0.34 s |
| P-11 | Inline injectivity against small lemmas | >11,034 s | 15.0 s | >700x | not small |
| H-2 | `-A64m -I0` dropped | 163.49 s | 133.69 s | 1.22x | - |
| Q-15 | Slice sum against one cone build | 197.45 s | 151.11 s | 1.3x | - |
| T-1 | New checkout against cloned cache | 45.79 s | 1.58 s | ~30x | - |
| T-3 | Prose edit at the prelude against at a leaf | 300.81 s | 16.38 s | ~18x | - |

Orders of magnitude for orientation, from this codebase only: parameterized content about 0.01
s/line; instantiation content 0.05-0.3 s/line; heavy constructions above 2 s/line. Within- series
noise 0.5-4 %; between-series about 13 %; day-to-day drift 7-11 %. Peak RSS at walls about 1.1x to
1.4x the `-M` cap.

---

## Appendix C. Contradictions in the sources and how they are resolved here

The first entries are contradictions within the source development's records. The last five are
readings of the source development that the examples refined; each is resolved in the rule named.

- **Profile overhead.** One memo: the profile clock runs about 1.6x wall. A ledger: profile to wall
  0.6-0.7. Back-to-back runs: about 1.0 (1,080.64 s plain, 1,074.29 s profiled). A later probe:
  about 4.6 % overhead. The 0.6-0.7 figure compared runs on different trees, days and loads. Treat
  1.0 to 1.05 as the measured range for `modules` and `definitions` profiles, and measure your own
  (Q-3).
- **Depth.** An earlier law said iteration depth alone is super-linear. Bisection showed depth with
  one spelling is free; the super-linear ladder belongs to mixed spellings (C-2). The shallow-index
  climb (C-12) still cures deep premises because each step is then a one-level, same-spelling
  conversion. One survey quotes the depth-4 rung as "419 ms"; the primary bisect records 419,218 ms,
  so this handbook treats the shorter figure as a transcription error.
- **Statement-bound cost.** One source presents it as a class that survives every body-level cure;
  its exemplar was confounded (the gutted body still passed concrete arguments) and is withdrawn in
  the lesson book. Statement-level costs from heavy terms in types are real (C-10, R-1, A-8); the
  specific "survives every body cure" exemplar is not (Q-5).
- **Records.** "Records are slow" and "bundle into a record" are both measured. Resolution: the
  field TYPE decides (R-1 against M-11).
- **Writing types.** Written branch and payload types cure walls; written codomains and restated
  types cause walls. Resolution: write what Agda would guess, not what it already knows (I-7, C-7).
- **Import or restate.** Importing scratch chains walls; restating creates second spellings.
  Resolution: import compiled, stable modules; restate only small terms that are never compared with
  the imported spelling (T-14).
- **Split or merge modules.** Splitting cures memory walls; each module adds a fixed load cost.
  Resolution: split for memory or large blocks, not for sub-second savings (M-15, M-16).
- **First run of a series.** "Discard run 1" and "keep run 1" are both recommended; they apply to
  arm comparisons and to gate baselines respectively (Q-12).
- **Contention and user time.** One report claims user time is immune to contention; another
  measured a 40x user-time inflation. Treat user time as contaminated (Q-13). Contention did not
  turn a green into a heap wall at a fixed cap, but external kills under memory pressure can look
  like walls (H-15).
- **Peak RSS reproducibility.** "Agrees to the byte" and "spans 17 %" are both measured; the first
  holds below about 1 GB on a quiet machine, the second above it or on a shared machine (H-14).
- **Profiler threshold.** Quoted as about 10 ms and about 12 ms; treat rows under about 12 ms as
  unreported.
- **Telescope-lift regression attribution.** One survey attributes the 204.7 to 308.8 s regression
  to folding a telescope into a record; the primary reports attribute it to lifting concrete indices
  into module parameters when the tree was built from defined functions. This handbook follows the
  primary reports (M-3, X-9).
- **Unattributed profile time.** The source development split an unattributed residue of 17.8 s
  into `OccursCheck` and `TypeSig` by matching the totals of a definitions and an internal profile.
  In Agda 2.8.0 the profile kinds are exclusive, and every phase inside a definition's check, its
  signature and its occurs checks included, is billed to that definition (`A9Good`, `A9Occurs`).
  Resolution: the unattributed share is module telescopes, module-application arguments, the
  positivity and termination passes, interface production and imports (A-9); matched totals are an
  inference, not a measurement (Q-2, X-14).
- **Opaque predicates and implicits.** I-6's mechanism says that an implicit does not solve through
  an opaque proposition. `I6Opaque` shows that it does when the opaque predicate is applied at the
  implicit's own spelling on both sides: the opaque name is stuck, so the unifier compares its
  arguments (inferred). Resolution: the failure needs a defined predicate that reduces whatever its
  argument, or a second spelling of the argument; give the implicit in both cases (I-6).
- **Path lambdas.** P-1 and P-3 present the path lambda as the cure for `cong`, `subst` and
  `ΣPathP` at heavy types. In the examples the cost of those combinators is the inference of their
  implicit arguments: with the implicits given they cost nothing (`P1Implicit`, 0.32 s), while the
  path lambda pays the eta comparison of its boundary (`P1Good`, `P3Good`, 0.73 s at depth 14).
  Resolution: either form removes the inference; the path lambda is a cure, not the cheapest form
  (P-1, P-3, I-3).
- **Sealed copies across module applications.** The source development read that each seal is bound
  to its own module application. Two applications at syntactically equal arguments give copies
  that agree by `refl` at no cost (`M10Same`); at two spellings `refl` holds after a conversion of
  the arguments (`M10Spelled`); only at two variables joined by a path does it fail (`M10Bad`).
  Resolution: a sealed copy agrees with another exactly when their arguments do (M-10).
- **`with` and seals.** S-15 (case 4) and E-4 say that a seal does not help when the cost is a
  `with` abstraction. In Agda 2.8.0 the generalization step of `with` normalizes the whole goal,
  whether or not it mentions the scrutinee and whether or not the scrutinee is a variable
  (`E2Variable`). Resolution: a seal that leaves the heavy term visible in the goal does not help;
  sealing the goal itself does (`E2Sealed`, E-2).
