# Subscript names for table values and the successor arity

Owner request: use subscript naming uniformly, and eliminate name clashes.
Scope: the chapters SatisfactionClauses, SatisfactionClauseSemantics and
PinnedRecursion, and every other chapter that binds the same variables
(SatisfactionDescription for the values, CodeDomainAdequacy for the successor
arity). All code changes are renamings of bound variables, private
definitions or fields of the private record `Args`; no exported name changed.

## Naming scheme

The table formula pairs a key with a value. A compound formula has the key
`c` and its entry `(c , y)`; its immediate subformulas, the payload
components `a` and `b`, have the keys `c₁` and `c₂` and the entries
`(c₁ , y₁)` and `(c₂ , y₂)`.

| Old | New | Meaning |
| --- | --- | --- |
| `yc` | `y` | value at the key `c` of the formula itself (`c` was the key) |
| `ya` | `y₁` | value at the key `c₁` of the first, or only, subformula `a` |
| `yb` | `y₂` | value at the key `c₂` of the second subformula `b` |
| `yai` | `y₁i` | position that holds `y₁` (suffix `i` as in `wi`, `ti`, `N0i`) |
| `ya≡`, `yb≡`, `ya∈`, `yc∈` | `y₁≡`, `y₂≡`, `y₁∈`, `y∈` | derived names follow their base |
| `ar'`, `ar'∈` | `ar₊`, `ar₊∈` | successor of the arity `ar` (subscript plus) |
| `s` (successor arity, SatisfactionClauses prose) | unnamed there | the code of that chapter binds no successor arity |
: Value and arity names

The prose of SatisfactionClauses (lookups `subAt`, `binRel`), of
SatisfactionClauseSemantics (section "Reading the lookups") and of
PinnedRecursion (`binCase`) now states the scheme in all three languages, and
SatisfactionClauseSemantics introduces `ar₊` next to `subSucAt`.
SatisfactionClauses names the successor arity in words only: its code binds
no such variable, and a name such as `ar₊` there would be out of the
chapter's inline-Agda scope.

The plain `y` was kept because `y` already denoted this value in the
SatisfactionClauses prose and in PinnedRecursion (`Case`, `pinned`), and it
pairs with the plain key `c` as `y₁` and `y₂` pair with `c₁` and `c₂`. The
one place where `y` was already bound to another variable is handled below
(item 6).

## Rename counts

Occurrences per chapter, code and prose (all three languages) separately.

| Chapter | Rename | Code | Prose |
| --- | --- | --- | --- |
| SatisfactionClauses | `c` to `op` (connective) | 5 | 3 |
| SatisfactionClauseSemantics | `ya` to `y₁` | 90 | 78 |
| | `yb` to `y₂` | 27 | 15 |
| | `yc` to `y` | 36 | 54 |
| | `yai` to `y₁i` | 38 | 42 |
| | `ya∈`, `yc∈` | 3 | 0 |
| | `ar'`, `ar'∈` to `ar₊`, `ar₊∈` | 45 | 69 |
| | `m`, `m₁`, `m₂` to `mem`, `mem₁`, `mem₂` (membership) | 25 | 9 |
| | `c` to `op` (connective) | 12 | 15 |
| | `op` to `opA` (`AtomBridge`) | 9 | 9 |
| | `e'` to `eN1` (where-block of `build`, behind `tmIs-in`) | 5 | 3 |
| PinnedRecursion | `ya` to `y₁` | 39 | 51 |
| | `yb` to `y₂` | 13 | 18 |
| | `yc` to `y` | 24 | 28 |
| | `yai` to `y₁i` | 26 | 15 |
| | `ya≡`, `yb≡` | 8 | 6 |
| | `ar'` to `ar₊` | 12 | 12 |
| | `ma`, `mb` to `mem₁`, `mem₂` | 12 | 0 |
| | `c`, `c'` to `op`, `op'` (connective) | 13 | 21 |
| | `m` to `n₁` (arity in `slotAb`, `onc`) | 5 | 3 |
| SatisfactionDescription | `ya` to `y₁` | 2 | 0 |
| | `yc` to `y` | 10 | 0 |
| | `yc` to `y'` (`fromCode`, `info`) | 5 | 6 |
| CodeDomainAdequacy | `ar'`, `ar'∈` to `ar₊`, `ar₊∈` | 48 | 21 |
: Renamed occurrences

The SatisfactionClauses prose also lost the nine occurrences of `s` for the
successor arity (three per language). A token comparison of the concatenated
Agda code of each chapter against `HEAD` finds the same number of lines, and
every changed token is one of the renamings above.

## Clashes found and fixed

1. `s`. SatisfactionClauses used `s` for the container in `fstAll` and for
   the successor arity in `subSucAt`. The successor arity is now unnamed in
   that chapter and is `ar₊` where it is bound.
2. `c`. The key and the connective of a bounded quantifier shared `c`:
   `bqBody q c` and `bqRel q c` (SatisfactionClauses), `bq-out` and `bq-in`
   (SatisfactionClauseSemantics), `bqCase` (PinnedRecursion, where the
   connective `c` and the key membership `c∈` were parameters of one
   definition) and `c'` in `BqFill`. The connective is now `op` (`op'` in
   `BqFill`), the name the binary connective already has in `binBody`,
   `bin-out` and `binCase`, with the same type.
3. `op`. In SatisfactionClauseSemantics `op` was the connective over `S` and
   also the atomic constructor over the alphabet in `AtomBridge`. The latter
   is now `opA`, as in `atomCase` and `AtomFill` of PinnedRecursion.
4. `m`. The number of outer positions `{m : ℕ}` and a membership proof shared
   `m`: in `subAt-out` and `subSucAt-out`, and in `total-in`, whose binder
   shadowed the parameter of `Frame`. The proofs are now `mem`, `mem₁` and
   `mem₂`, as in `qu-out`, `bq-out` and `Case`; `ma` and `mb` of
   PinnedRecursion became `mem₁` and `mem₂`. In PinnedRecursion the arity
   `m` of `onc` shadowed the parameter of `SlotHolds`, and the prose of
   `slotAb` used `m` for an arity while the chapter uses `m` for the number
   of positions; both arities are now `n₁`, the name `decode` gives the
   same component.
5. `e'`. SatisfactionClauseSemantics used `e'` for a table entry (`subAt`,
   `qu-out`, `bq-out`) and for an equation in the where-block of `build`, the helper behind
   `tmIs-in`.
   The equation is now `eN1`, after the tag position `N1v` it restores.
6. `y`. In SatisfactionDescription the entry `pr x y` of `T-out` is compared
   with a second decomposition `pr c yc`, so renaming `yc` to `y` there would
   have captured the variable. That value is now `y'`.

## Clashes found and not fixed

These need renaming beyond the value and arity names, so they are left for
an owner decision.

- `q` has four roles. It is the quantifier (`Rel`, `RelRead`, `quCase`,
  `bqCase`), the tower entry (`clause-in`, `arity`, field of `Args`), an
  element of a graph (`Inner`, `viaQ`) and an equation (`decodeAll`,
  `decode`, `onc`). In PinnedRecursion `q'` is the quantifier in `QuFill`
  and `BqFill` but an equation in `BinFill` and `AtomFill`, and `q''` is an
  equation. Code scopes are clean because the quantifier in `Fill` is
  primed, but the prose of both chapters uses `q` for several roles.
  Renaming the tower entry would also rename `q∈`, `qS` and `eq` throughout
  `Frame` and `Args`.
- `s1`, `s2`, `s3` (ASCII digits; containers of the key, the code and the
  table entry, and fields of `Args`) sit next to `s₁` and `s₂` (containers
  of the two sub-entries) in `Fill`. They are distinct names, but visually
  close, and converting the digits to subscripts would collide.
- Generic placeholders: `x ∈ᵗ y` in the setting paragraphs of
  SatisfactionClauseSemantics and PinnedRecursion; `δ` for both the frame
  over `S` and an inner environment in `Bridge`; the positions `x` and `v`
  of `fstAll` against the term values `v` and `x` in SatisfactionClauses.
- CodeDomainAdequacy keeps `ar'` in the lemma `at`, where it is a second
  presentation of an arity, not a successor.

## Timing

Protocol Q-8 and Q-10. Each run moved aside the interfaces of
SatisfactionClauses, SatisfactionClauseSemantics and PinnedRecursion, kept all
other dependencies warm, and checked PinnedRecursion with
`--profile=modules` (one Agda process, `GHCRTS="-A64m -I0 -M8g"`). Arm A is
`HEAD`, arm B the renamed sources. Order A B B A B A A B after one discarded
warm-up run, 21:02 to 21:04 on 2026-10-11, one-minute load 3.0 to 3.8. Every
run printed the `Checking` lines of the three modules and exited 0.

| Module | A (ms) | B (ms) | Median A | Median B | Delta |
| --- | --- | --- | --- | --- | --- |
| SatisfactionClauseSemantics | 4195, 4220, 4201, 4215 | 4208, 4182, 4191, 4196 | 4208 | 4193.5 | -14.5 ms (-0.3 %) |
| PinnedRecursion | 4946, 4983, 4957, 4960 | 4960, 4965, 4962, 4959 | 4958.5 | 4961 | +2.5 ms (+0.05 %) |
| SatisfactionClauses | 210, 208, 206, 208 | 210, 208, 204, 203 | 208 | 206 | -2 ms |
: Profile time per module, cold own interface

Floor: an imports-only module with the header of PinnedRecursion took 31 to
34 ms of profile time. Both deltas are far below max(0.5 s, 5 %) and below
the run-to-run spread, so they are unmeasurable: no regression.

## Verification

All commands ran from the worktree root after the last source edit, with
`GHCRTS="-A64m -I0 -M8g"` and one Agda process at a time.

- `make typecheck LOCAL_PARALLEL=0`: exit 0 (first run after the edits 70 s,
  final run warm).
- `make site-backend LOCAL_PARALLEL=0`: exit 0, 571 s.
- `.venv/bin/python -m outcrop lint --config site/project.json --project-root .`:
  exit 0, 0 errors, 0 warnings book-wide.
- `--inline-agda-scope-inventory json`: all 123 chapters `fresh`; the only
  rows are `placeholder` names, which the policy ignores.
- `scripts/gate/check-literary-exposition.py --json`: 0 errors over 123
  files; `--check` on each of the five changed chapters: exit 0.
- `scripts/gate/lint-prose.py --check` on the five chapters and this report:
  exit 0.
- `make check LOCAL_PARALLEL=0`: exit 0.
- `make milestone-lint`: exit 0 (122 source modules consumed by Origin).

## Second round: the remaining clashes

The owner approved fixing the clashes listed above. The same rules applied:
bound variables and private names only.

### New names

| Old | New | Role | Where |
| --- | --- | --- | --- |
| `q`, `q∈`, `eq` | `τ`, `τ∈`, `eτ` | tower entry, its membership, its pair equation | `clause-in`, `At` parameters, `clause-out` (SatisfactionClauseSemantics); `Case`, `arity`, `Args`, `data'`, `clause` (PinnedRecursion); `arity` (SatisfactionDescription) |
| `s`, `s1`, `s2`, `s3` (and `∈` forms) | `sτ`, `sc`, `sp`, `se` | containers of the tower entry `τ`, key `c`, code `p`, table entry `e` | `clause-in`, fields of `Args`, `frame`, `clause` |
| `q`, `q∈`, `qS`, `viaQ` | `pz`, `pz∈`, `pzS`, `viaPz` | element of the graph `z` of an environment | private helpers of the `tmIs` readers |
| `q` (pair-injectivity result) | `pq` | equation of two pairs | `decodeAll`, `decode`, `go` of `BinFill`, `BqFill` (was `q''`), `AtomFill` (was `q'`) |
| `q` | `eχ` | equation of an entry with the pair of `χ` | `onc` (PinnedRecursion) |
| `q` | `qz` | equation of `z` with the graph of an inner environment, as `qz` elsewhere | `direct-extension` |
| `q` | `d` | constant of a term | `term-out`, `term-in` |
| `q'`, `op'` | `q`, `op` | quantifier and connective, unprimed since `τ` frees `q` | `QuFill`, `BqFill` |
| `δ` (inner environment) | `ρ` | vector of members of `W` | module `Bridge` (SatisfactionClauseSemantics); `cnd-out`, `cnd-in` arguments in PinnedRecursion |
| `x`, `v` (`fstAll`) | `d`, `d₂` | pair being opened and its given second component; prose `u` became `d₁` | SatisfactionClauses |
| `x ∈ᵗ y` | `x ∈ᵗ X` | generic membership, as `X` in the code lambdas | setting paragraphs; the lambda `λ y → x ∈ᵗ y .fst` in `slotAb` became `λ u → ...` |
| `ar'` (in `at`) | `arₛ` | arity supplied by the shape witness | CodeDomainAdequacy |
: Second-round renamings

The quantifier keeps `q` everywhere, as in `quBody q` and `qA`. The prose of
`clause-in` and `Args` now explains the container names in all three
languages, and the introduction of `Bridge` explains `ρ`.

Not renamed: `Frame.At.qS`, the tower entry as an element of `S`, is a
definition of the public module `At`, so it is an exported name and stays.
CodeDomainAdequacy has its own `q`, `qS` and `q∈`, outside the scope of this
change.

A token comparison against commit `c1dfd6a8` finds equal code line counts and
only the renamings above (SatisfactionClauses 5 tokens,
SatisfactionClauseSemantics 201, PinnedRecursion 98, CodeDomainAdequacy 2,
SatisfactionDescription 2).

### Timing

Same protocol as before. Arm A is `c1dfd6a8`, arm B the second-round
sources. Order A B B A B A A B after one discarded warm-up, 21:24 to 21:26,
one-minute load 4.1 to 4.3. Every run exited 0.

| Module | A (ms) | B (ms) | Median A | Median B | Delta |
| --- | --- | --- | --- | --- | --- |
| SatisfactionClauseSemantics | 4281, 4206, 4182, 4221 | 4206, 4213, 4191, 4201 | 4213.5 | 4203.5 | -10 ms (-0.2 %) |
| PinnedRecursion | 5007, 4968, 4971, 4979 | 4980, 5034, 4955, 4976 | 4975 | 4978 | +3 ms (+0.06 %) |
| SatisfactionClauses | 206, 205, 204, 204 | 205, 204, 208, 204 | 204.5 | 204.5 | 0 ms |
: Profile time per module, second round

The floor was 32 ms. Both deltas are below max(0.5 s, 5 %) and the spread:
no regression.

### Verification

With `inline_agda_scope` now in `error` mode:

- `make typecheck LOCAL_PARALLEL=0`: exit 0.
- `make site-backend LOCAL_PARALLEL=0`: exit 0, 424 s.
- `outcrop lint`: exit 0, 0 errors, 0 warnings; the scope inventory shows all
  123 chapters `fresh` and only ignored `placeholder` rows.
- Literary audit: 0 errors book-wide; `--check` and `lint-prose.py --check`
  pass on the five changed chapters and this report.
- `make check LOCAL_PARALLEL=0`: exit 0. `make milestone-lint`: exit 0.
