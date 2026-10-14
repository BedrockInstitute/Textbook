# Research inventory and acceptance audit

The research tree is `active/next/` (343 sources) on the branch's route-2 foundation, with
forcing defined as the D3 doctrine in categorical layers. Truth values are read stably
(`Ω♯ (ℓ-suc ℓ)`, `stableTruth`). Abstract theorems take an ordinary ZF(C) ground and one
description hypothesis on it: the definable description principle `DefinableDescription` on the
extension path, or the full form `describesHost : isSheaf (ℓ-suc ℓ) S` in the few ground-side
modules. The extension's carrier is the set quotient of valid names, and its own
`DefinableDescription` is a theorem (canonical ι-names, `Forcing.IotaName`). The L instances,
among them `K14.LCohenModel` and `K15.SemanticIndependence`, take only
`(ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)`. No `NullResizing` and no excluded middle remain.
All 343 sources check together in one safe process (`active/next/PORTING.md`, decision-88 log),
and the 37 acceptance requirements verify statically; the regression gate is recorded in
`dev/forcing-acceptance/acceptance.json`. The design and decisions are in
`dev/forcing-route2-migration-2026-10.md`, `dev/forcing-route2-extension-2026-10.md` and
`active/next/PORTING.md` (decisions 65 to 89, closing summary at the end). The earlier port of
2026-10-12 onto null resizing and Ω♯-resizing, in which eight requirements were remapped with the
owner's approval, is recorded in `dev/forcing-sheafification-assessment-2026-10.md` and
`dev/forcing-categorical-architecture-2026-10.md`. The legacy tree `active/current/` was retired;
the text below describes it as of 2026-10-07.

## Deferred until the decision to merge into main

The owner decided on 2026-10-14 that the following items wait until a merge into `main` is
decided; none of them blocks the research tree, which is complete and accepted as described
above. Do them before that merge, in roughly this order.

Prerequisites and owner decisions:

- `research/resizing` merges into `main` first: this branch's `src` comes from it. That merge
  waits for the owner's final manual acceptance and the human review of the first ten Base
  chapters.
- Owner's manual acceptance of the route-2 statement changes. Statements changed only by the
  branch-wide substitutions (stable reading, `¬¬` forms, `nr` removed, `ds` at the L instances).
  The one weakened result is `K15.InjectionComparison.Compare.injectable-to`, now in `¬¬` form; its
  only consumer eliminates into the empty type (`active/next/PORTING.md`, lane B log).
- Naming review of the placeholder names: `DefinableDescription`, `Describing`, `describe`,
  `describing`, `describesHost`, `definableL`, `describesQ`, `Described`, and the `¬¬`
  eliminators `rec¬¬`, `map¬¬`, `bind¬¬`, `∣_∣¬¬`, `absurd¬¬`.
- Whether the `¬¬` eliminators move to `src` (design decision 12).
- Optional, not yet requested: a compatibility witness from the old assumption `nr` through the
  new theorems to the old statements.
- Pushing `research/forcing` (local commits since `origin/research/forcing`, through `7fa7e1bc`
  on 2026-10-14). Scan the pending commits for names that must not be published before pushing.

Code:

- Design decision 6: `Forcing.StrongTheory.FromModel` reads replacement from
  `isZFModel.hasReplacement`. First give `OrdinaryTheory.FromOperations` a `replace` parameter
  (it derives both collection and replacement from `collect` now).
- Design decision 7: `ExtensionModel` emits `FOL.ZFModel.isZFModel` for the extension; only if a
  consumer needs it.
- Re-point `Geology.Definability` to `Forcing.GroundHierarchy` and drop the re-exports of
  `VStage`, `vstage-match` and `rank-stage` from `Geology.ClosurePoint`.
- Delete the unconsumed `Forcing.RegularOpenCompletion.dense-reading`.
- Apply the naming review's renames throughout, then rerun the acceptance gate.

Records and tooling:

- Add decisions 88 and 89 to the performance handbook `dev/cubical-agda-performance.md`, after
  merging main's revised handbook: a transparent hypothesis type passed between two spellings of
  a structure unfolds on both sides (give it a rigid head, a one-field record); a facade that
  re-exports a nested module application's definitions by `open … public` makes consumers inline
  the whole application (export real definitions).
- Build roots: `active/next/check.py` and the acceptance README read the ad hoc
  `_build/route2-typecheck/`; `PORTING.md`'s Build section still names the retired
  `_build/next-typecheck/`. Point the checks at the repository's standard build when the tree
  enters `src`, and remove the ad hoc roots.
- The untracked route-2 handoff package `dev/resizing/stable-truth-2026-10-12/` belongs to the
  `research/resizing` session; commit it there or drop it.
- `dev/forcing-acceptance/` is temporary: carry its requirement-to-theorem correspondence into
  the source exposition or `site/` and delete it once the results are in `src` (its README,
  section Lifecycle).

The original K10-K15 research interfaces are complete. On 2026-10-06 the
branch merged main and adapted every research source to its generalized
structures, Vec environments and Sigma notation. All 417 current modules,
including eight new K15 modules, pass the full safe regression in 696.8 wall
seconds with retained interfaces, and the 37 acceptance requirements verify.
K14.LCohenModel constructs an inhabited ordinary ZFC model satisfying not CH
from L. K15.SemanticIndependence pairs it with L as an ordinary ZFC model
satisfying the same CH sentence, using only the original LEM (ℓ-suc ℓ).
Production integration remains separate. See [the K15 record](reports/VALIDATION.md#main-merge-and-k15-semantic-independence-on-2026-10-06).

Earlier descriptions below preserve the history of their own checkpoints;
the present acceptance and its scope are given above and in the linked record.

The preceding continuation has 405 sources after twelve additions for ordinal
coverage and the original boundary examples. All twelve fresh current-path checks return 0 in 175.660
wall seconds. The complete 405-source dependency regression returns 0 in
session 94593, in 843.531 wall seconds, with retained interfaces.
The preceding complete checkpoint has 393 sources. The original L ordinary
ZFC plus not-CH endpoint remains checked; aggregate K10-K14 acceptance is
under audit. See [the boundary record](reports/VALIDATION.md#internal-ordinal-coverage-and-boundary-examples).

The preceding checkpoint has 393 sources. Three additions supply the complete
historical Interp value/code/reading interface and its actual L client. All
three current-path checks return 0 in session 86963, in 10.593 wall seconds;
the ledger has 393 successful rows, 269 scoped rows and no pending source
hashes. The complete 390-source predecessor is preserved. The full 393-source
regression returns 0 in session 58169, 792.363 wall seconds, with retained interfaces. The prerequisite audit identifies
no-new-ordinals coverage as still open; original boundary examples also need
verified current consumers. The exact final L ordinary ZFC plus not-CH model
remains checked with only original LEM. Aggregate K10-K14 acceptance is not
yet asserted. See [the compiler interface record](reports/VALIDATION.md#historical-compiler-value-code-interface).

The latest checkpoint has 390 sources after sixteen additions for historical
atomic and all-formula semantic correspondence. All sixteen current-path checks
initially returned 0 in session 79065, in 49.054 wall seconds. A private-module
layout correction and its consuming adapter then passed in session 90794, in
13.609 wall seconds; the original bytes and interrupted regression are preserved.
The ledger contains 390 exact
successful source/log/stamp rows, 266 scoped rows and no pending source hashes.
Every previous source is unchanged; the complete 374-source checkpoint is
preserved. The full 390-source dependency regression returns 0 in session 71521, in
763.893 wall seconds, with retained interfaces and unchanged pre-run hashes.
The actual L Cohen client supplies the historical formula interface on the old
name predicate using only the original LEM. Comparison with the recursive old
atomic evaluator retains its arbitrary-family image capability; host reference
comparison retains its original supremum/infimum preservation conditions.
Aggregate K10-K14 acceptance is still under audit. See [the semantic compatibility
record](reports/VALIDATION.md#historical-evaluators-and-generic-truth-algebras).

The latest checkpoint has 374 sources after eight additions for historical
name-predicate correspondence and all three CCC variants. Every preceding source
is unchanged; the complete 366-source checkpoint is preserved. All eight fresh
current-path checks return 0 in session 28572, in 19.294 wall seconds. The ledger
has 374 exact successful source/log/stamp rows, 250 scoped rows and no pending
hashes. The full 374-source dependency regression returns 0 in session 44707, in
736.233 wall seconds, with retained interfaces and unchanged pre-run hashes. The actual
L Cohen client supplies the old name recursion's accessibility and all finite-map
CCC inputs using only the original LEM. Historical atomic and all-formula
evaluator correspondence remains open. See [the name and chain-condition
record](reports/VALIDATION.md#historical-names-and-the-three-chain-conditions).

The current continuation has 366 sources after adding 15 modules. It preserves
the complete 351-source checkpoint and every preceding source byte. The new
modules cover canonical pure values, the actual L poset/value application,
Boolean Cohen canonical cardinals and internal real family, the L-derived
countable Boolean model, and faithful historical finite-map and CCC vocabulary.
All 15 fresh current-path checks return 0 in session 28561, in 407.155
wall seconds. The ledger has 366 successful source/log/stamp rows, 242 scoped
rows and no pending source hashes. The full 366-source dependency regression
returns 0 in session 69673, in 745.798 wall seconds, with retained
interfaces and unchanged pre-run hashes. This is not a cold baseline. The original
K10-K14 acceptance scope is unchanged. See [the current presentation and
compatibility record](reports/VALIDATION.md#concrete-presentations-and-historical-finite-map-compatibility).

The 2026-10-06 continuation adds 20 modules for internal name semantic
preservation, all-formula and actual Boolean-value comparison, ordinary
quotient isomorphism, ZFC/schema and canonical invariant transport, and actual
supplied-generic/countable Cohen clients. The current tree has 351 sources.
All 20 new modules pass fresh current-path checks with exit 0 in session 48626,
315.977 wall seconds including compiler-capacity waits. The complete 351-source
dependency regression returns 0 in session 37158, 846.642 wall seconds, with
retained interfaces and unchanged pre-run source hashes. The complete
331-source predecessor remains preserved. The narrowed L-derived countable Boolean client has
also passed in isolation; the pure-value bridge and combined concrete cardinal adapter also pass in
isolation and await promotion. Original K10-K14 acceptance is
not yet complete. See [the semantic correspondence record](reports/VALIDATION.md#name-semantics-and-ordinary-quotient-correspondence).

Resumed on 2026-10-05 after the owner's system restart. The complete 301-source
predecessor passes its dependency regression with exit 0 in session 82066,
804.693 wall seconds, with retained interfaces. Its exact sources, successful
logs/stamps, ledger and report are preserved under
_build/forcing-validation/l-cohen-model-before/current-301-checked.
All 301 sources remain byte-identical after adding two concrete L adapters.

The concrete-model checkpoint has 303 sources. K14.LCohenGround constructs the
actual internal Cohen completion over L and proves its native negative
Continuum sentence has Boolean value top. K14.LCohenModel internally constructs
and extracts its own ordinary ultrafilter, then proves ordinary ZFC and native
not-Continuum for the same algebra, evaluator, ultrafilter and ordinary quotient.
The only assumption is the original LEM (ℓ-suc ℓ), besides the universe parameter.
Neither a ground, generic, ultrafilter, countability nor a host selector is an
additional input. Fresh current checks return 0 in sessions 19589 and 93723,
in 7.218 and 11.328 seconds respectively. The ledger contains 303 successful
source/log/stamp rows and 179 scoped rows, with no pending source hashes.
The complete 303-source dependency regression returns 0 in session 80160,
in 645.714 wall seconds with retained interfaces; all pre-run hashes match.

The successful memory boundary seals the ordinary L ZFC proof package where
it is constructed. It does not change the general forcing construction or
increase the fixed heap limit. Both final properties use the new adapter's
same structure; no definitional identity with the older LCohenQuotient adapter
is asserted. The earlier failed applications and reverted completion-carrier
seal remain preserved as diagnostics.

The preceding complete checkpoint has 316 sources. Thirteen added modules prove native
CH/GCH-omega equivalence, the negative GCH consequence, canonical Cohen
cardinal identification, and compatibility with the original hProp ordinary
ZFC record and CH/GCH-omega sentences. K14.LCohenCompatibility proves the
original negative sentences on the same constructed L Cohen model, with only
the original LEM. Forcing.CohenCompatibility supplies the general ordinary-ground
and supplied-generic client. Fresh current checks return 0 for all 13 modules
in session 17580, 79.617 wall seconds. The ledger has 316 exact successful
source/log/stamp rows, 192 scoped rows and no pending source hashes. All previous
303 sources are unchanged and their complete checkpoint is preserved. The complete
316-source dependency regression returns 0 in session 47757, in 653.272 wall
seconds with retained interfaces. All pre-run source hashes match.

The historical formula ports retain the original predicates and formula bodies.
The proofs restrict an old injection graph to its stated domain and derive
the ordinal comparison using internal Foundation. Native ordinary ZFC supplies
the historical record; no reverse implication without equality and inhabitation
data is asserted. Original K10/K11 poset/Boolean atomic and formula semantics,
quotient correspondence, arbitrary truth-algebra compatibility, and full milestone
acceptance remain open. These are separate from the checked
hProp sentence and profile bridges.
Exact evidence was recorded in the retired per-run ledger
and [the compatibility check record](reports/VALIDATION.md#continuum-and-historical-ordinary-theory-compatibility).
The [restart checkpoint](../../_build/forcing-validation/system-restart-pause-20261005T134619341452Z.json)
retains the preceding pause state. The original route and acceptance scope are
unchanged.

The current tree has 331 sources. Fifteen further modules construct both generic
transports between any internally coded preorder and its regular-open completion,
prove both filter roundtrips, and construct internal relational name maps in both
directions with exact entry formulas. The general interfaces take an ordinary
ZFC ground and explicit LEM; enumeration is confined to the countable-ground
client. The concrete L name maps use the same algebra as LCohenGround. Their
fresh current checks all return 0 in session 51257, 65.995 wall seconds, with
331 exact successful source/log/stamp rows, 207 scoped rows and no pending
source hashes. All preceding 316 sources remain unchanged and their complete
checkpoint is preserved. The complete 331-source dependency regression returns 0 in session 65175,
819.510 wall seconds with retained interfaces; all pre-run source hashes match. Name construction and generic roundtrips
do not by themselves prove atomic or all-formula semantic preservation.
See [the generic and name-map check record](reports/VALIDATION.md#generic-correspondence-and-internal-name-maps).

Audit updated: 2026-10-05. Historical completion reports describe isolated proof
gates, often with explicit capabilities. They do not establish the complete
ordinary-model constructor. None of K0-K11 has been integrated into the current
trilingual production tree by this preservation operation.

At the preceding checkpoint, the research tree contained 283 sources. All 14
then-new cardinal and canonical-check modules passed scoped checks with exit 0
(2026-10-05).
They prove the general forced-cardinality CCC product bound, canonical-check
preservation of injections, cardinal comparisons, ordinals and the internal
natural-number object, and the complete first/second Hartogs forcing laws under
the stated internal CCC. Arbitrary finite named environments and constants are
retained. No generic is supplied to these Boolean preservation theorems.

The complete 269-source predecessor is preserved with exact sources, logs and
stamps; all those sources remain byte-identical. The complete 283-source
dependency regression returns 0 with every pre-run source hash unchanged, in
544.351 wall seconds with retained interfaces. This is not a cold baseline. The fixed 8 GiB heap and machine-wide process limit
are unchanged. The actual L-internal ordinary quotient already exports native
ZFC with only original LEM, and its Cohen completion already has the internal
CCC. New concrete L preservation clients, the non-CH Boolean value, original
correspondence obligations and final K14 acceptance remain open. See
[the cardinal and preservation integration](reports/ATOMIC-COINDUCTION.md#current-cardinal-and-preservation-integration)
and [its fresh checks](reports/VALIDATION.md#current-cardinal-and-preservation-integration).

The owner-requested integration in [roadmap section 2.1](notes/cohen-implementation-roadmap-2026-09.md#21-integrated-yesmetazfc-reference-and-generality-requirements)
keeps the original milestones: K10 is the general supplied-generic non-CH
theorem, K14 constructs the actual L-based ordinary non-CH model, and K15
packages semantic independence and release. Its remaining proof sequence and
geology handoff specify reference reuse and generality during construction.
This planning update is not additional proof completion.

The current native supplied-generic Cohen non-CH assembly now passes.
CohenNotCH aligns the actual family/full-ZFC quotient with the preservation
presentation through representative readings, then proves the actual negative
Continuum sentence from the internal injection and first/second Hartogs laws.
Its second-Hartogs instance takes only an ordinary ground ZFC package, the
existing explicit LEM and a legitimate supplied generic. LCohen constructs its
own generic over the L-derived countable transitive ground, consumes this
theorem and proves the embedded first/second Hartogs objects equal the target's
canonical objects. Thus this K11 client now supplies an actual ordinary ZFC
plus not-CH model from L, without an additional module hypothesis.

FormulaRegularity independently proves all-formula forcing regularity without
a generic or LEM. FormulaBoolean constructs actual finite condition sets,
Boolean values, finite functional value graphs and particular bounded images.
Proper-filter acceptance agrees with forcing truth; all-formula quotient truth
additionally uses a supplied generic. Ordinary-ZFC facades and the actual
LBooleanForcing coded-algebra client pass. RegularOpen now constructs the actual
model-internal carrier, lattice, complement and coded completeness from
extensionality, Separation and Power Set, without LEM or Choice. Its principal
map has a finite total/unique value graph, nonzero and compatibility laws and
an explicit-LEM truncated dense-image theorem. CohenCompletion constructs the
actual internal Cohen algebra and principal-map relation, and supplies the
all-formula Boolean consumer. LCohenCompletion exercises it directly at L
with the original LEM parameter. An internal two-condition indiscrete example
checks identification of distinct conditions. Full poset/name translations and
historical/current CH/GCH alignment remain open. The original K14 L-internal Boolean/ordinary-ultrafilter
constructor and K12/K13 requirements are not discharged by the countable client.
The current continuation adds MinimalSelection, FormulaFullness and
InternalBooleanFilter to the previous 175-module inventory. Actual finite
candidate separation and an internal well-order prove least-selection density
and overlap compatibility. The resulting actual mixed name attains the
existential Boolean value for every finite formula with valid named constants
and environment. The ordinary-ZFC facade supplies Collection and internal
well-orders using the existing explicit LEM, without a host selector or generic.
CohenCompletion consumes the full theorem, and LCohenCompletion now checks
its actual L-internal second-Hartogs instance and constant-free sentence client.
Proof-only forwarding avoids copying the full construction namespace in this
concrete client; no statement or assumption is weakened. Final scoped checks
return 0 within the unchanged 8 GiB heap limit after earlier heap failures.
InternalBooleanFilter separately constructs finite filter/properness formulas,
actual principal filters, their precise nonzero/properness equivalence and
finite-meet closure, and decodes internal proper filters to the existing
ordinary filter interface. It uses no LEM, Choice or generic.
At that 178-module checkpoint, K12b ordinary-ultrafilter existence/extraction
was still open. K13 ordinary-ultrafilter truth, Boolean top values and the
original K10/K11/K14 integration remain open in the current continuation.
Exact source/log evidence and historical snapshots are separately recorded.
The preceding 178-module regression returns 0, with 45 scoped rows
and the prior 175-module snapshot preserved separately. Every launch observes
zero or one other compiler and leaves those jobs intact.

InternalBooleanExtension now constructs the actual filter generated by adjoining
one Boolean element through a finite Separation formula. It proves generator
and seed inclusion, filter laws, minimality, the fixed case and the exact
properness criterion. InternalBooleanDecision codes Boolean complements by
their internal greatest-disjoint-element property, codes ordinary ultrafilters
and the next-step relation, and proves the deterministic step is unique,
preserves proper filters and decides the requested element. Only the decision
step and maximality-to-decision direction need explicit LEM; extension and
the reverse direction need no LEM or Choice. InternalBooleanChains constructs
the actual seeded union of any internal chain of proper filters and proves its
filter laws, properness, inclusions and least-upper-bound property, without LEM
or Choice. All three modules pass scoped safe checks. At that checkpoint they
provide K12b steps, not all-element recursion, ultrafilter existence or L extraction.
The preceding complete 181-module safe regression returns 0, with 48 scoped
source/log/stamp rows and the prior 178-row ledger snapshot retained separately.
Every regression launch observes one other compiler and leaves it intact.

InternalBooleanRecursion now supplies the finite total, functional recursive
operator and its relocation law. InternalBooleanUltrafilter uses actual ground
well-order recursion and finite-formula induction to prove proper nested
deciding stages. The final seeded union of the actual graph range is a proper
ordinary ultrafilter extending any internally proper seed. InternalBooleanSupplier
provides a lightweight general nontrivial-algebra existence and decoding facade.
LCohenUltrafilter supplies actual internal existence at L, extracts a concrete
finite-formula witness through LWitness, and proves its ordinary filter laws,
properness and every-element decisions using only the original LEM parameter.
This closes the native K12b construction and actual L extraction/decoding.
It does not assert generic meetings or arbitrary-join primeness. The preceding
complete 185-module safe regression returns 0, with 52 scoped evidence rows
and the prior 181-row snapshot retained separately. Every launch observes
zero or one other compiler and leaves it intact. K13 all-formula ordinary-
ultrafilter truth, Boolean ZFC/not-CH top values, full original K10/K11 bridges
and K14 remain open. See [the construction and actual L consumer](reports/ATOMIC-COINDUCTION.md#internal-boolean-recursion-ultrafilter-existence-and-actual-l-extraction).

The general K13 continuation checks finite ultrafilter acceptance, fullness-based
quantifier truth, all-formula quotient truth and truncated literal lifting.
Ordinary ground ZFC supplies fullness. Arbitrary named constants, related finite
environments and bounded clauses remain in scope. Explicit Boolean top values
transfer ordinary sentences and Foundation/ZFC; this transfer does not supply
the remaining top values. The original K10/K11 correspondences and K14 remain
open. See [the general truth construction](reports/ATOMIC-COINDUCTION.md#ordinary-ultrafilter-quantifiers-and-full-quotient-truth).

All ten general inference, validity, Foundation, Extensionality, Empty and Pairing
modules now pass scoped safe checks. The forcing proofs use actual internal name
constructors, finite membership induction and ground operations. Shared validity
converts all-positive-condition forcing to the existing Boolean top value. The
pair-member-density interface needs no LEM; the formula disjunction converse
retains explicit LEM. No generic, host selector or external accessibility is added.
The earlier draft checkpoints in the reports are superseded by these checks.

At the user request, the long suspended truth compiler PID 61465 was identified
by its executable, command target and start time, then terminated. Runner 82283
returned 247 after compiler exit -9, and resource guardian 57484 exited 0. This
is a cancelled check, not proof acceptance. No external process was signaled.
The continuation uses fresh bounded checks and does not restart that process.

Archive-guided handling now checks FormulaValueInterpretation, BooleanAxiomValues
and OrdinaryQuotient. The single canonical value head supplies actual general
Foundation, Extensionality, Empty and Pairing top values. Its L consumer
LCohenAxiomValues checks in 6.251 seconds with 1152368 KiB maximum sampled RSS,
after the old mixed-value connection exhausted the fixed 8 GiB heap. The generic
quotient seals its structure and value heads where constructed, locally unfolds
those heads in proofs, and explicitly identifies pure sentence values through
empty-interpretation agreement. Its actual L data consumer checks in 6.267 seconds
with 1003696 KiB maximum sampled RSS. The actual full-truth and pure-value-agreement
adapter now checks in 8.401 seconds with 1274080 KiB maximum sampled RSS. Literal
lifting and all four ordinary axiom clients also pass. Sealing the common canonical value head resolves
the remaining concrete pure-value comparison.
These timings are target checks with dependency interfaces retained. The complete
sorted serial regression now passes all 210 current research sources; it is not
a cold full-Origin benchmark. See [the memory diagnosis](reports/ATOMIC-COINDUCTION.md#archive-guided-memory-handling-and-unified-value-heads).

The earlier complete 148-module regression now passes, including the actual LCohen
client. CohenFamily constructs an internal injection from an arbitrary embedded
index set into the power of the embedded ground omega and proves that this
omega is the target natural set. QuotientPresentation transfers relations and
certificates from representative readings without choosing representatives.
Removing four unused eager forcing forwards from LGeneric resolves the concrete
client's expansion; the general forcing libraries remain available on demand.

Four further scoped modules pass: PossibleValueSyntax, PossibleValueTruth,
CCCFibers and CCCSetCover. Actual finite value/collision formulas, generic entry
truth and internal antichain selection supply an arbitrary-bound fiber theorem.
The actual generic cover theorem bounds an old covering set by the product of
the index bound and antichain bound, and reflects extension injections between
embedded old sets to a ground bound. It uses ordinary internal Choice and the
existing explicit LEM, without host selectors or countability of the ground.
The complete current 152-module regression also passes.
Six further modules now pass scoped checks: GroundOrdinals, GroundFunctions,
InitialOrderBounds, CountableInsert, FirstHartogsProducts and CCCCardinals.
Member coverage and actual target Foundation preserve old ordinals; actual
pair readings preserve old function/injection graphs. Internal predecessor
bounds give a Hartogs bound for a coded well-order. Countable insertion and
canonical pair orders construct the first-Hartogs square and mixed product
bounds. CCCCardinals uses these actual compression suppliers to identify both
the first and second embedded ground Hartogs numbers as the corresponding
target Hartogs numbers, without an extra square-bound hypothesis. Its generic
is a legitimate general theorem input. The complete 158-module regression
passes. At that 158-module checkpoint, concrete Cohen/full-ZFC presentation
integration and the negative CH sentence were still pending. Their current
native consumers are supplied above; Boolean/historical correspondence and
K10-K14 completion remain open.

The latest historical continuation regression passes 88 positive endpoint
modules and four expected-failure controls. The 2026-10-03/04 work additionally
earlier completed a one-hundred-and-forty-two-module regression on the current production interfaces. It constructs an
actual countable transitive ground from L, proves all-formula correspondence
with L, constructs generics on its coded posets and adds a definable greatest
fixed-point construction, finite atomic forcing formulas, their actual condition
sets and functional value graphs, bounded-support locality and recursion equations.
It now proves agreement with an actual well-founded poset evaluator, atomic
regularity, Boolean realization by joins of the actual condition sets, finite
functional graphs of these Boolean values and their definable bounded images.
Finite valid-name predicates now supply common supports in a general ground.
Bounded coinductive certificates prove atomic equivalence and membership
substitution, and their actual Boolean values satisfy the entry-indexed atomic
clauses' greatest-lower-bound and least-upper-bound properties. Actual child
and coefficient sets now supply aggregate weights, with the corresponding
atomic universal properties over these child supports.
Defined-predicate generic picking, decision, negation, dense closure and
conjunction now use actual finite Separation codes. The constructed countable
ground supplies extensionality, Empty, Pairing, Union, full Separation and Power
from its all-formula correspondence with L. Its enumerated generic implements
the same general interface. An actual name quotient descends membership and
proves atomic readings using only proper-filter laws; its generic client over
the constructed ground returns an inhabited ordinary structure. Finite atomic
witness and counterexample formulas now supply the generic entry-value reading
and quotient extensionality without external membership accessibility. These
two results consume actual coded generic meetings and the existing explicit LEM;
they are not inferred for an arbitrary proper filter or ordinary ultrafilter.
Finite formula compilation and the generic truth theorem now cover every
constructor, including both bounded quantifiers. The universal reverse
direction uses actual finite counterexample dense sets. Finite environment
and constant lifting give the theorem for arbitrary formulas over the quotient
carrier, with all representatives retained in truncation. The actual L-derived
generic client consumes this implementation; no host choice is added.
Finite weighted-name comprehension now constructs an actual name on a closed
ground support, with exact member/entry readings and an actual enlarged support.
This supplies full Separation for the generic quotient, including arbitrary
literal-carrier formulas. The actual L-derived client exposes it as
`model-separation`; it is proved from ground operations and generic meetings,
not passed as an extension-axiom field.
Subset-name normalization now places every subset of a named set into the
actual ground powerset of its closed support times the condition carrier.
An actual support for this bounded name pool supplies a valid powerset name,
with exact subset membership in the quotient. This proves full extension
Power; the L-derived client exposes the actual supplier as `model-power`.
No extension Power field, arbitrary host powerset, new selector or external
membership accessibility is assumed.
Canonical pair names now attach each of the two children to every ground
condition, independently of the generic or a selected support. Finite pair
and ordered-pair predicates have exact readings; their actual roots are valid
names. The generic quotient now has actual Empty, Pairing and Union suppliers,
plus the canonical ordered name's Kuratowski-pair value theorem. The L-derived
client exposes `model-empty`, `model-pair` and `model-union` alongside its
full Separation and Power suppliers.
Finite-formula membership induction now supplies entry induction by strengthening
the predicate through two additional membership levels. Its actual internal
entry-minimum theorem and finite possible/minimal-name codes supply ordinary
Foundation in the generic quotient. The constructed ground derives the required
finite induction from its own ordinary ZF theory through internal recursive
graphs and transitive hulls; the client exposes `model-foundation`. This returns
truncated minimal-member witnesses, not external accessibility. The general
ordinary-ZF-to-formula-induction adapter is now proved and consumed.
Finite ground Collection now has an actual formula and sentence reading.
The L supplier bounds all witness stages for source members in one constructible
stage; the constructed ground receives the actual Collection sentence through
elementarity. Ground Collection, Separation and Union now construct a common
support for every internal set of valid names. An actual finite conditional
witness formula on source support times conditions supplies full Collection
in the generic quotient, including every literal-carrier binary formula.
The L-derived client exposes `model-collection` without a new hypothesis.
Collected sets, supports, representatives and final witnesses remain truncated.
The ordinary-ground-ZFC-to-literal-Collection capability adapter is now proved
from the common theory below. The historical/current Collection bridge remains
an explicit integration obligation.
Finite set-coded well-order and transversal Choice sentences now have exact
readings. Existing bounded L stage-order graphs supply the well-order laws and
minima for every nonempty internal subset. The constructed ground now derives
its well-order supplier from its own ordinary ZFC theory through the general
Hartogs/enumeration construction below. Finite minimum-member formulas, actual Separation of
possible candidates and generic dense meetings construct a transversal name.
Its value meets every nonempty pairwise-disjoint family member exactly once,
independently of the target name's presentation. The actual client exposes
`model-choice` without a new module hypothesis. The general ordinary-ground-ZFC
well-order adapter is now proved and consumed. Historical/current Choice
correspondence and Boolean top-value proofs remain explicit work.
Finite check-name formulas now have actual recursive graphs, uniqueness,
member/entry readings and injectivity, proved by finite membership induction.
Ground Collection collects predecessor graphs; Separation and Union combine
them and add the next root. The actual graph range supplies the name support.
This uses neither external ground accessibility nor host witness selection.
An actual finite ordinary Infinity sentence has an L supplier from the existing
numeral chain and omega; elementarity transfers it to the constructed ground.
The generic quotient now has a checked inductive-set witness, exposed by
`model-infinity` without a new public hypothesis. Internal Choice is absent
from this Infinity construction. Historical/current interface correspondences
remain required.
The current common theory now has constant-free sentences for every fixed
ZF axiom, all finite-parameter Separation/Collection/Replacement instances and
transversal Choice. Actual Collection and Separation prove the partial-functional
Replacement image, without selecting outputs globally. The ordinary package
records an inhabited carrier, equality reflection/realization and every axiom.
`K10.LOrdinaryZFC` supplies it from the existing L theorem and actual L Collection;
`K11.LGroundTheory` transfers every sentence to the constructed transitive ground.
The general `Forcing.ExtensionTheory` assembles the actual generic suppliers,
consumed by `K11.LGeneric.model-zf`, `model-zfc` and `model-ordinary-zfc` without
a new client hypothesis. The stronger production-model adapter retains an
explicit Collection supplier; its external regularity is used only in that
adapter, not asserted for the ordinary quotient. General ordinary-ground
operations, finite induction and internal well-orders are now derived below;
the historical/current bridge, concrete Cohen and Boolean top-value/ordinary-
ultrafilter consumers remain open.
The general reverse adapter now derives actual ground set operations from
ordinary ZF sentences. `Forcing.ParameterSyntax` gathers the constants appearing
in any formula into a finite vector, converts them to pure parameters and proves
exact satisfaction agreement, including bounded quantifiers. No equality test,
choice or constant enumeration is needed. `Forcing.OrdinaryOperations` derives
unique Empty/Pairing/Union/Power/Separation realizers, and truncated Collection
for any constant interpretation, from `ModelsZF` and equality reflection.
It also reads ordinary Infinity/Foundation and, for `OrdinaryZFC`, Choice.
`K11.LGroundTheory` now supplies the ordinary theory before its operations;
`K11.LGroundOperations` consumes this general adapter. The actual generic client
passes without a new hypothesis. Finite membership induction and the general
internal-well-order adapter are derived below. Ordinary Foundation is not
external accessibility.
The common ordinary theory now constructs its own unique least inductive set.
`Forcing.OrdinaryNaturals` provides actual empty/successor operations, exact
natural-set syntax, arbitrary-constant formula induction, internal transitivity
and truncated predecessor witnesses. `Forcing.BoundedInduction` uses ordinary
Foundation, Separation and explicit LEM for membership induction inside any
internal transitive set. Actual L, the constructed ground and the ordinary
generic quotient consume these facades; the latter exposes `model-omega` and
bounded natural membership induction without a new hypothesis. No enumeration
or external-numeral characterization of internal omega is asserted. Actual
finite recursive graphs are now constructed on any internal transitive set:
bounded formula induction proves compatibility, and Collection/Separation/Union
combine predecessor graphs. The actual hull operator on internal omega inserts
the source into the double union of predecessor values. Its recursive graph
range supplies a transitive hull containing the source. This proves unbounded
membership induction for every finite formula and prescribed constant
interpretation from ordinary ZF, equality coherence and explicit LEM, without
internal Choice or external accessibility. L, the constructed ground and the
generic quotient consume the general adapter; `model-membership-induction`
adds no client hypothesis. Existing check recursion shares the graph operations.
Operation and unique-omega proof boundaries retain the unchanged heap cap.
Ordinary transversal Choice now supplies an actual internal selection graph for
all nonempty internal subsets of any source set. Tagged rows are separated
inside an actual powerset, their disjointness is proved from ordered-pair
injectivity, and the chosen transversal is normalized to their Union. Exact
finite selector/legal-graph formulas show that each selected value belongs to
its source and is unique, without host choice, LEM or a global witness selector.
Restriction of that selector to an internal family and its Union now supplies
an actual choice-function graph for every nonempty internal family, including
families that are not disjoint, with exact finite legal/selection readings.
The ordinary theory also has exact finite ordinal/membership-order syntax for
arbitrary constants, actual ordinal member/subset/successor/Union closure,
proper-subset membership, trichotomy and internal omega's ordinal proof.
Actual finite binary relations now realize the coded membership well-order of
any internal ordinal and are shared with the existing Boolean-order constructor.
Finite formula induction on an arbitrary internal coded well-order uses
separated counterexamples and its actual internal minimum property, not host
accessibility. L, the ground and the generic quotient consume these facades;
the generic client exposes subset/family choice, omega's ordinal/coded-order
proofs and coded-order formula induction without a new hypothesis. The recursive
syntax and construction are now shared across membership and finite predecessor
relations. Actual coded well-order induction supplies relation recursion. The
actual predecessor-range operator supplies a collapse graph, ordinal values,
an ordinal range and order isomorphism. Exact finite collapse/range/order-type
formulas have actual existence and uniqueness suppliers. L, the ground and the
generic quotient consume these general facades; the generic omega client also
exposes recursion and its order type. These finite order types now feed the
Hartogs construction below. No ordinary ordinal/cardinal alignment with the
historical interfaces is claimed.
Finite function, injection, surjection, cardinal-comparison and initial-ordinal
formulas now have exact internal readings. Actual defined graphs supply
inclusion, restriction, composition and ordinal injection-image orders. Arbitrary-
constant partial-functional Replacement collects the successors of the order
types of all coded well-orders on source subsets. Their Union is the actual
Hartogs ordinal: an internal ordinal belongs to it exactly when that ordinal
can inject internally into the source. Non-injectivity, initial-ordinalhood,
uniqueness and a cardinal above each ordinal are proved from ordinary ZF and
explicit LEM, without internal Choice. Actual ordinary Choice then supplies a
Hartogs-bounded ordinal enumeration. Its finite step uses only predecessor
values; failure to cover would inject Hartogs into the source. Least preimages
form an actual injection into the enumerating ordinal, and a shared coded-order
pullback supplies a well-order on every internal set. Thus general ordinary
ZFC now supplies the required internal well-order capability, without external
accessibility or host selectors. L, the constructed ground and the ordinary
generic quotient consume these facades. `LGroundOperations.hasWellOrder`
replaces its former L-specific transfer proof with the general adapter. The
generic client exposes Hartogs, ordinal enumeration, general well-orders and
first/second Hartogs initial-ordinal bounds without new hypotheses. These bounds
are not yet identified with historical omega-one/two or the shared CH sentence.
Finite ordered-pair, function/injection, cardinal and Hartogs formulas now also
support arbitrary constant domains with exact readings, preserving the literal
APIs. `OrdinaryCardinals` proves injection comparison for an initial ordinal,
Hartogs recognition from small proper segments and non-injectivity, and the
Hartogs successor-cardinal law with uniqueness. Actual well-orders and forward/
inverse order-type injections give the general Hartogs dichotomy: any internal
set injects into the source, or receives an injection from its Hartogs ordinal.
`PowerSyntax` has exact finite powerset readings. `Cantor` realizes the singleton
injection and an actual finite diagonal subset excluding powerset-to-source
injections, without LEM or Choice. `Continuum` now has constant-free versions
of the no-intermediate-cardinality and Hartogs-bound CH sentences, their proved
equivalence over ordinary ZFC, and a many-reals non-CH criterion returning the
actual negative sentence. All three actual clients consume these facades; the
generic client exposes first/second Hartogs successor laws, countability of the
first's proper ordinal segments, its actual real powerset and Cantor exclusion.
This supplies the native cardinal/CH criterion needed by the reference's Cohen
argument. Historical/current FOL and graph-domain normalization, the production
L GCH comparison, actual Cohen real injections and preservation remain open.
The native ordinary-ZF layer now has exact finite-set/partial-function formulas,
actual insertion bounds and finite subset/countability closure. Power of the
coordinate/value product bounds an actual separated finite-function carrier.
The actual reverse-inclusion relation has condition-order laws; the carrier
itself is an excluded sentinel by ordinary Foundation, and the empty function
is greatest. Actual fresh-entry insertion supplies finite coordinate dense
sets. Common stronger conditions force agreeing values, so opposite bits are
incompatible and generic coordinate values are unique. These suppliers are
general in the ground, source and value sets; internal Choice is absent.
`K11.LCohen` now takes only the existing LEM parameter, computes the ground's
second Hartogs ordinal, constructs the actual Cohen poset and enumerated generic,
and consumes the ordinary-ZFC extension supplier. It also proves every ground
coordinate is assigned a unique generic value. Its actual ground Cohen CCC
is now supplied below. Its internal family of distinct reals is checked, while
cardinal preservation and the actual not-CH sentence remain open. This concrete K11 client does not replace the K14 internal-ultrafilter
constructor or identify historical/current finite-map interfaces.
The native ordinary-ZF layer now constructs an actual internal omega injection
skipping a prescribed index. Finite formula induction excludes injections from
omega into its finite ordinals, proving omega's initial-cardinal law without
internal Choice or an exhaustive external numeral characterization. Actual
ordinary Choice supplies bounded relation/formula uniformization through internal
fiber selectors, without LEM or host witness selection. These graphs give
finite avoidance under the existing explicit LEM. Actual separated Cohen
row-splitting sets are dense: two fresh insertions assign opposite bits at a
column outside both rows' finite support. Generic meetings prove every pair
of distinct rows is split by an actual generic condition. L, the constructed
ground and generic clients consume the general facades; LCohen exposes the
actual ground omega cardinal and generic row splitting. Internal real-family
names/injection are now checked; cardinal preservation remains open. Native CCC is supplied
below.
Actual finite deletion now lowers a successor injection bound by moving the
last value to the deleted source's value. Finite formulas express erased sets;
Replacement and an actual function graph preserve the cardinality of a family
whose members all contain the deleted point. Ordinary internal omega induction
then supplies insertion induction for every finite-set formula and arbitrary
constant interpretation. It proves actual finite binary unions. Finite partial
functions now have exact agreement formulas, subset closure, shared-entry
deletion restoration and an actual compatible union graph. The finite-function
order and actual Cohen client construct a nonzero common stronger condition
from agreement. General L/ground/generic facades consume these suppliers without
new hypotheses or internal Choice. The subsequent countable-bound and native
CCC layers below now consume these finite operations. Those later CCC
constructions use ordinary internal Choice and the existing explicit LEM.
The L instance supplies actual closed supports and the encoded Boolean order
using the existing L axioms and LEM. Its Boolean consumer still takes a coded
algebra with proved lattice, complement and coded-completeness laws; the actual
Cohen algebra is not constructed by that consumer. This is component progress, not completion of K10
or the full K11 extension contract. See [the source audit and integrated
roadmap](reports/YESMETAZFC-ROUTE.md) for precise scope and remaining suppliers,
and [the atomic implementation report](reports/ATOMIC-COINDUCTION.md) for this
continuation's exact proofs and assumptions.
The owner requested integrating option A into the original roadmap, retaining
its full acceptance scope while maximizing YesMetaZFC references and general
interfaces for later geology. Section 2.1 of
[the roadmap](notes/cohen-implementation-roadmap-2026-09.md) records the source
map and remaining priorities. K14 is the actual ordinary non-CH model proof;
K15 is the semantic independence and release package. These are planned
completion landmarks, not present proof status.

Actual internal union and definable-cover bounds now construct injections into
the product of separate family/index and member/fiber bounds. Actual separated
fibers, their coded function and range, and internally uniformized reverse
surjection graphs supply all intermediate sets and injections. These consume
ordinary internal Choice with truncated witnesses; Fibers itself only needs ZF.
Arbitrary constant interpretations are supported, and actual L/ground/generic
facades consume the results without new hypotheses. The subsequent canonical
order supplies omega-square compression and full countable union/cover below;
The direct CCC supplier below now consumes these bounds; the final non-CH
endpoints remain open. See [internal union and definable-cover product bounds](reports/ATOMIC-COINDUCTION.md#internal-union-and-definable-cover-product-bounds).

Actual product injections and row projections now use exact finite mapped-pair
formulas and actual pair uniqueness. Finite insertion induction and binary unions
prove finite product closure, including an actual finite injection bound for
internal natural squares. Finite internal ordinals are recognized as omega
members. Existing well-order collapse and actual inverse graphs give an internal
countability bound for a coded well-order with finite actual predecessor sets.
Actual L/ground/generic facades and the LCohen ground finite-square client consume
these results. The subsequent canonical pair-order realization and bounded
predecessors supply the omega-square injection and full countable product/cover below.
See [internal product injections, finite squares and finite initial orders](reports/ATOMIC-COINDUCTION.md#internal-product-injections-finite-squares-and-finite-initial-orders).

Finite arbitrary-constant maximum, projection and canonical pair-order syntax
now has exact readings. Maximum uniqueness permits only uniquely determined
witness extraction. Actual binary relations and three finite-formula bounded
image/slice minima prove a coded well-order on any internal ordinal square.
Every predecessor set lies in a successor-maximum square. For internal omega,
finite products and the existing well-order collapse yield an actual omega-square
injection; ordinary function composition gives full countable product closure.
Internal Choice then supplies full countable union and finite-formula cover
bounds, including arbitrary constants. Actual L/ground/generic facades and
the LCohen ground square/product/union and cover clients consume the results
without new hypotheses. The native bounded-graph-size CCC proof below now
consumes these suppliers; real-family injection, cardinal preservation,
negative CH and K10-K14 completion remain open. See [canonical ordinal-pair orders and full countable bounds](reports/ATOMIC-COINDUCTION.md#canonical-ordinal-pair-orders-and-full-countable-bounds).

General finite-function CCC is now proved for any internal coordinate set and
any internally countable value set. The finite predicate expressing bounded
function antichains supports actual internal omega induction. Shared-entry
deletion reduces the bound; actual countable covers combine the fibers and
then all finite bounds. Compatibility is converted to a common positive
extension in the existing finite-function order. CohenCCC proves the actual
two-bit set countable and specializes this theorem to the existing Cohen
carrier/relation. L/ground/generic facades add no hypotheses, and LCohen
exports the actual ground second-Hartogs Cohen CCC. Ordinary internal Choice
and the existing explicit LEM suffice; no host selector, external numeral
exhaustion, delta-system or infinite-cardinal arithmetic theorem is assumed.
Actual real-family injection, preservation, negative CH, historical/current
and full poset/Boolean correspondence and K10-K14 remain open. See
[finite-function and actual Cohen CCC](reports/ATOMIC-COINDUCTION.md#internal-finite-function-and-actual-cohen-ccc).

The qualification column below was updated on 2026-10-06 to the
[409-source research acceptance](reports/VALIDATION.md#research-acceptance-for-k10-k14).
Paragraphs above it record their own earlier checkpoints.

| Package | Preserved result | Acceptance qualification |
| --- | --- | --- |
| K0 | Representation probes and final decision | Representation gate closed in the historical branch; current `representation` requirement (Forcing.Names) accepted at the 409-source gate |
| K1 | Ordinary profiles, cardinal vocabulary, CH/GCH comparisons and L adapters | Historical isolated gate closed; current ordinary-theory and CH/GCH-omega sentence compatibility accepted through K14.LCohenCompatibility |
| K2 | Posets, regular-open completions and certificates; current actual general internal completion, finite principal graph, dense-image/compatibility laws and internal nonseparative example | Accepted at the 409-source gate: actual completion certificate, general certificate calculus and nonseparative examples |
| K3 | Names, valuation, translations, checked and generic names | Historical gate closed relative to explicit realization capabilities; current check-membership and generic-name requirements accepted |
| K4 | Atomic Boolean values and fixed-formula compiler | Historical gate closed with separate witness/realization contracts; current finite compiler interface accepted |
| K5 | Poset semantics, agreement and truth lemmas | Historical report retains two exceptions and one unmeasured cost; current poset clauses, Boolean values and generic/quotient correspondence accepted |
| K6 | Historical axiom-transfer lemmas and adapters; current full ordinary ZFC sentence package, actual generic suppliers, derived Replacement and inhabited/equality-coherent L-derived client | Accepted at the 409-source gate: extension ZFC, no new ordinals and internally represented generic ground recovery; Choice remains a separate module |
| K7 | Historical preservation components; current actual generic old-set covers and first/second Hartogs identification through general CCC bounds and constructed product compression | Accepted at the 409-source gate: three CCC variants agree and general Boolean first/second Hartogs preservation is consumed at the canonical cardinals |
| K8 | Historical finite-map/ccc proofs; current actual finite-function carrier/order, insertion/deletion bounds, finite formula induction/unions, compatible merge, coordinate/row-splitting density, opposite-bit incompatibility and general finite-function/Cohen CCC | Historical isolated gate closed, 62 modules reported; current finite-map agreement, coordinate density and row-splitting density accepted |
| K9 | Set-coded family of distinct Cohen reals | Historical isolated gate closed, 19 modules reported; current internal Cohen family injection and extension powerset accepted |
| K10 | Existing internal name and Boolean components and conditional theorem; current supplied-generic ordinary Cohen non-CH, all-formula generic truth, poset recursion agreement, actual internal Cohen algebra, finite Boolean values/graphs/images, logical clauses and principal relation, with actual L consumers | Accepted at the 409-source gate |
| K11 | Existing enumerated generic and conditional assembly; current actual L-derived countable transitive ZFC ground, all-formula correspondence, deterministic generic constructor and actual second-Hartogs Cohen ordinary non-CH client with canonical Hartogs identification | Accepted at the 409-source gate |
| K12a | Full finite-formula truncated fullness from ordinary ground ZFC, actual supported pools, internal least selection, coherent mixing and full congruence; actual Cohen/L consuming endpoints checked | Accepted at the 409-source gate |
| K12b | Finite filter/ultrafilter/complement and recursive step codes; actual generated deciding extensions, internal proper-chain unions, all-element recursion and stage induction; internal ordinary-ultrafilter existence and actual L witness extraction/decoding | Accepted at the 409-source gate |
| K13 | Effective proper-filter quotient, Boolean acceptance laws, fullness-based quantifier truth, all-formula ordinary-ultrafilter truth, bounded/literal clauses and ordinary-ground-ZFC supplier checked; actual L data, full truth, literal lifting and pure-value agreement pass the 210-source regression | Accepted at the 409-source gate |
| K14 | Original actual non-CH instance: K14.LCohenModel and K14.LCohenCompatibility | Accepted at the 409-source gate, then with only LEM (ℓ-suc ℓ); on the current tree with only `(ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)` |
| K15 | Semantic CH independence: K15.LContinuum and K15.SemanticIndependence | Accepted at the 417-source gate; production integration gates remain separate |
: Preserved work packages and their qualifications at the 409-source research acceptance

The detailed historical reports and roadmap are readable in `notes/`; original
bytes and intermediate snapshots are recoverable using `archive.py`.

## Exact remaining endpoint obligations

`active/K10/CohenTheorem.agda`, module `WithPreservedCardinals`, takes extension
PowerSet, Separation, Collection and Choice, plus preservation of the checked
ground cardinals. Its returned ZFC and non-CH proofs are genuine conditional
results. These inputs must be constructed from the accepted ground hypotheses
before claiming the general Cohen theorem. A supplied generic is legitimate
for K10's general theorem; constructing one belongs to K11's externally
countable-ground corollary, and is not an extra K10 defect.

The current-native `Forcing.ExtensionSeparation.hasSeparation` and
`Forcing.ExtensionPower.hasPower` now construct those axioms for the actual
generic quotient. `K11.LGeneric.model-separation` and `model-power` use the
actual L-derived generic. Correspondence with the historical/current extension
interfaces must still be proved before removing the historical `CohenTheorem`
inputs. `Forcing.ExtensionOperations` additionally constructs Empty, Pairing
and Union, consumed by `model-empty`, `model-pair` and `model-union`. These
suppliers do not establish complete ZFC, cardinal preservation or Boolean top
values of all ZFC axioms. Ordinary Foundation is supplied separately below.

`Forcing.ExtensionFoundation.hasFoundation` now additionally constructs
ordinary first-order Foundation using an explicit finite-formula ground
membership-induction supplier. `K11.LGroundOperations.membership-induction`
now obtains that supplier from `Forcing.OrdinaryInduction`, derived from the
constructed ground's ordinary ZF sentences through an actual internal omega,
bounded recursive graphs and transitive hulls. Its public interface is unchanged;
its former L-specific external-induction proof is removed.
`K11.LGeneric.model-foundation` consumes it without a new hypothesis. The same
generic quotient derives its own full finite formula induction from its actual
ordinary theory, exposed by `model-membership-induction`. Neither theorem
returns `WellFounded`. Preservation, interface comparisons and
Boolean top-value obligations remain open; Collection and transversal Choice
now have separate actual current-native suppliers.

`Forcing.ExtensionChoice.hasChoice` constructs the ordinary transversal axiom
with an actual finite Choice sentence and reading. `K10.LWellOrder.hasWellOrder`
proves the finite internal well-order statement using the existing bounded
stage-order graph and formula-defined least-element search. The constructed
ground now derives its own well-order statement from ordinary ZFC via actual
Hartogs, ordinal enumeration and least preimages; its former transfer proof is
removed. `K11.LGeneric.model-choice` consumes it without a new hypothesis. Ordinary ZFC now supplies internal subset selection, ordinary ordinal closure
and comparison, actual coded membership well-orders and formula induction on
coded well-orders. Shared finite-relation recursion and the actual predecessor-
range operator now construct internal ordinal collapses and unique finite-coded
order types. Actual Hartogs and the selector's bounded ordinal enumeration now
supply a well-order on every internal set. The general ordinary-ZFC-to-well-
order supplier is proved and consumed by the actual ground and generic clients;
historical/current Choice adapters remain open. Infinity and full ordinary ZFC packaging are supplied separately;
Boolean top values, arbitrary-ultrafilter truth and the non-CH model remain open.

`Forcing.ExtensionInfinity.hasInfinity` separately constructs ordinary Infinity
from an actual ground inductive set and internal check-name recursion.
`K10.LInfinity.hasInfinity` derives that ground sentence from the existing L
numeral/omega theorems; `K11.LGroundOperations.hasInfinity` transfers it by
elementarity and `K11.LGeneric.model-infinity` consumes it. The check recursion
uses the finite membership-induction interface, Collection, bounded products
and Separation, with no external accessibility assumption. The ground and
extension Infinity suppliers retain truncated inductive witnesses; they do
not assert that an arbitrary quotient's naturals are exactly the externally
indexed numerals. The common ordinary-theory sentence is now assembled by
`ExtensionTheory`; historical/current Infinity adapters, preservation,
Boolean top values and the full endpoints remain open.

`active/K10/CohenBooleanCHBot.agda`, module `FromParts`, initially takes
`omega-top`, `power-top`, and `inner-bot`. The current continuation has checked
suppliers for the first two and removes them from `FromParts`; only `inner-bot`
remains an input there. This closes the CH formula's omega and powerset-at-omega
clauses, not the general extension PowerSet axiom. The injection/cardinal
argument producing `inner-bot` still needs closure. Compiling a sentence does
not by itself prove that its value is top. The exact four injection-value
obligations and their current partial suppliers are recorded in
`reports/INNER-BOT-AUDIT.md`; this is a mathematical supply gap, not just
module assembly.

The K11 enumeration remains an appropriate hypothesis of the legacy general
corollary. The new `active/current/K11/LCountableTransitive.agda` constructs a
particular externally countable transitive ground from L and proves its
semantic correspondence with L under `LEM (ℓ-suc ℓ)`. Its ordinary
axiom package is now supplied by `LGroundTheory`; connecting the actual Cohen
poset to the extension remains work. The legacy
`CohenGeneric` and `Corollary` wrappers also omit
`NameKernel.MemberImage` and Accessibility, projecting ordinary operations
directly from Families. The actual generic construction in
`K11.CountableGround` does not need either capability.
The standalone `K11.CountableCohen` interface removes that routing dependency and also
avoids Families and Accessibility. It uses the actual K8 empty condition and
the checked enumeration-to-generic constructor. Both the new interface and
the original `Corollary` consumer pass named Agda checks.
`K11.CountableExtension` now connects the actual enumerated generic directly to
`CohenTheorem.AtGeneric`, with no new genericity assumption. Its forwarded
`WithPreservedCardinals` interface still requires all existing K10 extension
axiom and cardinal-preservation inputs. This closes conditional assembly,
not the full ordinary-model constructor.

The current-source regression exposed a reversed equality transport in
`K10.CohenBooleanInjKPairFwd.kpair-sgl-rev`, producing `4 != 2 of type ℕ`.
The correction transports the two-slot singleton result back to the four-slot
pair context using `sym (sgl-match ...)`. The repaired module passes its named
check and the resumed regression. Original bytes and diagnostic are retained.

## Foundational limitation that must remain visible

`NameKernel.MemberImage` realizes images of **arbitrary host functions** on
members, not only internally definable functions. The actual theorem
`LInstanceImage.memberImage→subclass` proves that an L instance yields arbitrary
ambient subclass closure (with a seed). It is therefore not a proved consequence
of ordinary ground ZFC. K10 still exposes it. Supplying it without proof, or
silently changing the intended ground contract to include it, would not complete
the roadmap. The source-level replacement must realize the particular definable
images needed by the construction, or prove an adequate narrower interface.

## Internal check recursion now constructed

`active/CheckRecursion.agda` constructs good partial recursion tables, proves
compatibility by membership induction, and uses ordinary Collection and
Separation to collect and merge them. The resulting first-order value relation
is total and single-valued. Unique existence yields the actual `chk`, its
`check-graph`, and its recursive membership equation `chk-spec`, with no
MemberImage or supplied recursive graph.

The constructed canonical `table a`, `table-mem`, and `table-only` now discharge
`NameImage.CheckDischarge.Stage`. `active/InternalCheck.agda` additionally
proves actual NameKernel name validity and injectivity. These modules retain
explicit host membership accessibility and ordinary ground axioms. They do
not claim that ordinary Foundation supplies host accessibility.

`K9.BooleanSupport.Checked` now uses this new singleton-weight construction.
Its public check specification is preserved. The broader module still needs
MemberImage for other constructions; the parameter has not been removed
from the complete K10 interface. See `reports/CHECK-RECURSION.md` for the proof
argument and exact scope.

The all-condition poset variant is now constructed in `WeightedCheckRecursion`
and `InternalWeightedCheck`. Its stage forms the product of the definable set
of child values with the full weight set. `K9.NameGround.Check` uses this
supplier, and its generic name now uses the proved graph of
`p ↦ ordered (chk p) p`. Spreading uses a singleton Cartesian product.
These three operations no longer need MemberImage; the broader module still
exposes it for the other arbitrary-image consumers. See
`reports/WEIGHTED-CHECK.md` for the exact assumptions and proof argument.

`InternalCohenReals` now constructs the actual real names by Separation on the
product of the check image of w and the condition carrier. The constructed
check table supplies the formula's recursive values; its totality/uniqueness
proofs discharge the interpretation. `real-graph` defines the entire real-name
family and supplies its ordinary definable image. `K9.RealNames` uses this
implementation, and its layer API uses singleton Cartesian products.
`K9.PairNames` now constructs its pair of spread sets by ordinary Pairing,
removing the image call from that finite operation. The standalone real-name
supplier has no MemberImage parameter.

The actual indexed vertex family is now supplied by `InternalCohenGraph`.
`DefinableGraphOperations.combine` composes unary defining graphs with a binary
one. `InternalNamePairs.pair-graph` defines the ordinary finite name pair;
combining it with the checked check graph and real graph defines the actual
ordered vertex. `InternalIndexedNames.Definable` obtains its image by Collection
and Separation and forms the product with the condition carrier. Name validity,
entry membership and the support bound are proved. `K9.GraphNames`,
`K9.GraphInjection`, and `K10.BooleanGraph` now consume this actual construction.
The arbitrary-host-function `K9.IndexedNames` API remains separate; it is no
longer the supplier of the actual Cohen graph.

`InternalCohenValues.graph-value` gives the exact indexed membership equation
at any positive set of conditions, without MemberImage. `K11.CountableGraph`
instantiates it at the generic actually constructed from the carrier enumeration.
It requires Families, equality-path realization, Accessibility, PowerSet, LEM
and the enumeration, but neither MemberImage nor a supplied generic. This is a
checked generic graph component, not an ordinary ZFC + non-CH model. The existing
`K11.CountableExtension` endpoint still inherits its unresolved K10 inputs.
See `reports/INTERNAL-COHEN-GRAPH.md`.

The current native continuation now supplies finite graphs for its actual
atomic Boolean values and Separation-based images on coded pairs of input
sets. This removes arbitrary-host-image inputs from those particular new
operations. Recursive name translations, weighted recursive families, and
agreement with the preserved atomic evaluator remain obligations; the new
graphs have not silently replaced the legacy consumers.

The Boolean side has a separate issue: `K4.ValueSets.ValueSets.attain` covers
every host function, whereas `ValueGraph` and `graph→valueSet` close one
particular definable family. Each actual consumer must supply that family's
formula, satisfaction proof, and uniqueness proof; a blanket replacement of
`MemberImage` by one fixed graph is not justified. The generic binary host
function in `K10.CohenTableGraph.Graph` has the same issue. Its atomic-equality
consumer needs an adequate formula for the actual equality-value function,
without circularly assuming the compiler that this table is meant to construct.

## Validation policy

Fresh logs and exit statuses are recorded in `reports/VALIDATION.md` when a
command finishes. Historical logs in the object store remain historical evidence.
The current endpoint regression covers its explicit list, not every archived
experimental file. Negative controls must fail for the expected type mismatch.
All new proof modules keep `--safe`; no postulates, unsafe termination flags,
new choice axioms, or unfilled holes are accepted.

The GLM 5.3 Flash read-only drafting attempt returned HTTP 429, code 1309,
expired subscription. No draft was produced and no retry loop was started.
Scoped GPT 5.6 Sol verification independently confirmed the endpoint assumptions
and the unnecessary K11 MemberImage dependency. Coordinator changes require
their own named Agda checks.


The fresh literal-lifting and Foundation/Extensionality/Empty/Pairing ordinary
clients now all pass safe scoped checks in the same actual L quotient, with only
original LEM. Explicit quotient equality readers and a truncated lifted-falsity
conversion preserve their original statements. The current source inventory is
210, with 210 successful rows, 77 scoped rows and no pending source check.
The complete sorted serial regression returns 0 on all 210 sources. The final
evidence/protected-source audit, prose, glossary, REUSE and diff checks all return 0;
the main worktree is clean. Original K10/K11 integration, remaining ZFC/schema
and not-CH top values and original K14 remain open.

## Union continuation after the 210-source checkpoint

NameUnions shares the two-level source formula, bounded union name, entry reading
and validity proof with ExtensionOperations. UnionForcing proves the constructive
member/dense-intermediate-name equivalence and, under explicit LEM, the exact pure
Union forcing sentence. BooleanUnion and the sealed canonical value supplier
prove its top value. The actual L canonical supplier and LCohenUnion now check:
the same ordinary quotient satisfies Union under original LEM. ExtensionFoundation
also reuses FoundationForcing's finite syntax and minimum-density core; both the
general module and concrete LGeneric consumer pass.

Archive-guided memory handling keeps Hartogs opaque at birth with its original
law proved under local unfolding. The isolated original L index reading passes
in 5.244 seconds. FormulaFullnessConstruction separates the unchanged generic
proof from the unchanged ZFC supplier body while preserving the old public
surfaces; both modules check. CohenCompletion uses the supplier's canonical
Fullness spelling and proof, avoiding a second expanded value expression.
Its complete check takes 6.287 seconds; the actual L completion takes 46.031
seconds, L canonical values 8.376 seconds and L ordinary Union 14.659 seconds.
All retain the fixed 8 GiB heap and safe flags.

The current inventory has 216 sources and 215 source-matching successful rows.
The complete sorted regression passed its first 207 targets, then reached the
180-second active deadline at K11/LCohen; eight later targets were not launched.
The last complete regression covers 210 sources. Fresh LCohen acceptance is
pending archive-guided memory diagnosis with its own old interface quarantined.
Partial source checks are not a complete new dependency regression. Original
K10/K11 correspondences, remaining ZFC/schema and not-CH top values and K14 remain
open. See [the proof and measured memory repairs](reports/ATOMIC-COINDUCTION.md#union-forcing-and-shared-generic-suppliers).

The latest bounded diagnosis reaches embedded-first-hartogs in the countable
LCohen client. The unchanged generic theorem and a complete real-family prefix
pass fresh isolated checks. Namespace restriction, proof sealing and explicit
transport arguments do not yet make the full client pass; none is promoted.
An own paused probe is released while two external compilers occupy both slots.
The neutral-transport watcher exits 75 after its 600-second capacity wait,
without launching either probe. The proof route
and all milestone acceptance conditions remain unchanged.

The Separation continuation now has five complete proof-body drafts outside
current sources: bounded names, constructive membership, all-constructor formula
renaming, arbitrary-constant separation and closed finite schemas, and Boolean
top values. The renamed finite-environment interpretation reuses the existing
FOL renaming theorem. These drafts await Agda checks; none changes the current
216-source inventory or any completion flag. External compilers still occupy
all available slots, and no own compiler is left suspended.

The same machine-capacity blocker is confirmed on a third consecutive goal turn.
An attempted bounded HartogsTransport check exits 75 at its launch guard after
counting three external Agda jobs; no compiler is launched. Further acceptance
requires an external capacity change. The full K10-K14 objective and all pending
checks above remain intact.

## Separation continuation after capacity resumed

Capacity briefly returns during the resumed run. All five isolated Separation
modules pass safe checks: bounded name construction, constructive membership,
all-constructor formula renaming, closed finite Separation schemas and Boolean
top values. An explicit signature fixes the sole reported abstract local-lemma
error; the failing source and diagnostic are preserved.

The five generic modules are now promoted to current sources. ExtensionSeparation
reuses their source predicate and bounded name constructor, retaining all seven
public function signatures. NameUnions imports the lower-level source predicate.
The canonical Boolean value supplier and its L instance gain Separation top
values; the new LCohenSeparation client targets the same ordinary L quotient.
The five promoted generic modules and their existing extension consumers pass
fresh checks. The inventory is 222 sources, with 218 exact successful source/log
rows and four pending checks: shared Boolean values, their L specialization,
LCohenSeparation and LCohen. No complete dependency regression or additional
milestone is claimed.

The neutral Hartogs transport helper passes, and its isolated full tail reaches
compiler exit 0 with a complete profile. A deadline/exit race causes the old
runner to report 124; the original evidence is retained, the runner is corrected,
and a warm confirmation returns 0. The cold run takes 180.852 active seconds,
the warm confirmation 5.118 wall seconds; these are different measurements.
The specialized presentation helper also passes. Its tail experiment is resource
cancelled while suspended for two external jobs, after 72.536 active seconds;
no external process is signalled. Neither diagnostic changes current LCohen.

The integrated-check watcher terminates at its 180-second capacity limit with
exit 75, before launching any current-source check. Static evidence, prose,
glossary, licensing and protected-path checks pass. Fresh checks of the 11
pending sources and the complete dependency regression remain required.

The resumed integration sequence passes 11 targets. The shared Boolean values
check then reaches its 300-second wall limit after 42.882 active seconds, mostly
waiting for two external jobs; no type error is reported and neither L client
starts. A separate bounded follow-up waits for capacity to check BooleanUnion
independently before the shared values and L clients. The generic conditional
checks do not complete the original K10-K14 objective.

The follow-up capacity watcher ends with exit 75 and no compiler launched.
The four current pending modules remain unchanged. Static checks pass and no
owned compiler remains; the full K10-K14 objective is still active.

Two Power continuation drafts are prepared outside current sources: the bounded
pool/support/power-root constructor extracted from the existing generic extension,
and normalization by Separation with pool membership, source bounds, membership
reading and equality under explicit condition-local member inclusion. Together
with the atomic extensionality draft, they await compiler feedback; none claims
the Power axiom or a Boolean top value.

The resumed run encounters the same external-capacity blocker on its third goal
turn. Watcher 8501 ends with exit 75 after 241.0 seconds and launches no compiler.
Three external jobs remain observed and no owned compiler remains. Further
integration requires the prepared lemmas and four pending current modules to be
checked; the complete K10-K14 objective is blocked on available compiler capacity.

## Current Separation acceptance and memory continuation

The resumed checks now accept canonical BooleanAxiomValues, its actual L
specialization and LCohenSeparation. The same ordinary L quotient satisfies
every closed finite Separation instance with the original LEM parameter.
There are 223 current sources, 222 exact successful source/log rows and 95
scoped rows; only the modified K11/LCohen awaits acceptance. These exact rows
are not a complete fresh dependency regression; the last complete regression
remains the preserved 210-source checkpoint.

The archive-guided neutral Hartogs transport helper is promoted and passes in
the current namespace. LCohen uses it for the four existing Hartogs transports,
with every public theorem signature preserved. Its full check is still running
under the unchanged 8 GiB heap and machine-wide two-compiler guard; external
capacity can suspend the owned compiler. No external process is signalled.
The pre-change snapshot retains all 222 previous sources and their 221 exact
successful logs.

Atomic extensionality, bounded power-name construction and Separation-based
subset-name normalization pass isolated safe checks. A complete Power forcing
proof draft now awaits checking outside current sources. These lemmas do not
yet supply Power's Boolean top value or its ordinary quotient sentence. The
full K10-K14 objective remains active, including the original bridges, remaining
ZFC/schema and not-CH values, and final L-internal model constructor.

The owner authorizes ending external PID 54051. Identity revalidation finds it
already absent, so no signal is sent; the recorded inventory has one remaining
external compiler. Sequence 84857 has meanwhile ended with runner 124 at the
600.410-second wall limit, after only 116.424 active seconds, compiler -9. Its
source hash is unchanged and its log reports no type error. The subsequent
guarded sequence checks the two Power drafts before retrying full LCohen.

The complete isolated PowerForcing and BooleanPower probes now both return 0
with safe flags and the fixed 8 GiB heap: 42.556 and 38.382 wall seconds,
respectively. PowerForcing proves the closed Power sentence from ordinary ground
operations, a coded condition order and explicit LEM; BooleanPower converts it
to the top-value statement for a general coded complete algebra. Neither uses a
supplied generic, host choice or host-indexed completeness. Their current
namespace integration and the actual L quotient client remain to be checked.

## Complete neutral LCohen acceptance and Power integration

The full K11/LCohen check returns 0 in 217.758 wall/216.720 active seconds.
All 28 public theorem signatures are unchanged. The heap limit remains 8 GiB;
the active-time diagnostic allowance is 360 seconds, so this is not a speed
comparison against the earlier 180-second cutoff. Sampled RSS reaches 8702992
KiB and includes runtime overhead beyond the managed heap. The whole-file
result, original interrupted log and exact source hashes remain separate.
At this checkpoint all 223 current sources have matching successful rows,
although no new complete dependency regression is claimed.

Before Power integration, a snapshot preserves all 223 sources, their 223
matching logs and the ledger. Five generic Power modules are promoted from
accepted probes by namespace-only changes. ExtensionPower now reuses the shared
pool and constructor; its isolated complete reuse client returns 0 in 2.078
seconds. The canonical Boolean supplier and its L specialization gain Power
top values, with a new LCohenPower ordinary quotient client. Their current
namespace and actual-consumer checks are running. Inventory is 229 Agda sources
and 231 intentional current files. The complete 229-source dependency regression
and final L Power acceptance remain pending; K10-K14 completion is not claimed.

The current Power integration sequence completes all 11 checks with exit 0.
Shared BooleanAxiomValues takes 122.353 wall seconds, the actual L supplier
113.251 seconds, and LCohenPower 8.304 seconds. Thus Power now holds in the
same actual L ordinary quotient under only original LEM. Five existing public
ExtensionPower function signatures are byte-identical, and nine moved names
remain reexported. Its operations and Choice consumers also pass. There are
229 exact successful rows and 102 scoped rows, with no pending source hash;
this is still distinct from the running complete 229-source dependency regression.
The latest static prose/glossary, evidence, REUSE (2716/2716), protected-source,
whitespace and authorized-path checks return 0. All 237 changed/untracked paths
remain authorized, main is clean, and no Git-state change is made.

## Complete 229-source regression

Session 73655 returns 0 for every sorted current module, 229/229, in 729.364
wall seconds including process-capacity waits. The rebuilt LCohen check returns
0 in 235.548 seconds against the integrated dependencies. Every source matches
its pre-run hash; all checks use the local compiler, safe flags and unchanged
8 GiB heap. No external process is signalled. This is a complete dependency
regression with retained interfaces, not a cold performance baseline. The
previous complete 210-source evidence remains preserved separately.

The final current inventory has 229 exact successful source/log rows, 102 scoped
rows, no pending current source and 231 intentional files. The complete evidence
audit returns 0, including 120 unchanged production/staged pairs, 265 local
documentation targets and 186 pinned upstream links. Original K10/K11 bridges,
remaining ZFC/schema and not-CH top values and K14 acceptance remain open.

The isolated CheckMembership helper also returns 0 in 2.076 seconds. It provides
check-name membership density, empty-member exclusion and ground-subset transfer
without LEM. Prepared successor-density and arbitrary finite-environment
empty/successor formula probes are outside current sources; they do not change
this regression's source set or establish Infinity.

Both remaining isolated Infinity helpers return 0: constructive successor
membership/density in 2.072 seconds, and arbitrary finite-environment
empty/successor formula forcing in 2.080 seconds. Explicit LEM is confined to
the successor formula's disjunction converse. These three checked helpers stay
outside current sources and do not yet establish an inductive name, Infinity
forcing, its Boolean top value or its L quotient instance. The complete current
regression remains 229/229; the full original K10-K14 goal remains open.


The isolated CCC transfer now passes for a general finite definable relation,
regular-open completion, the actual Cohen algebra and the original L-internal
second-Hartogs instance. These four probes use internal Choice and retain only
original LEM at the L endpoint. They stay separate from the 253-source regression;
non-CH and original correspondence/final-constructor obligations remain open.

## Internal ordinal coverage and boundary examples

Twelve additions bring the current source inventory to 405. The complete
393-source checkpoint, including its successful dependency regression and
static evidence, remains preserved. Every preceding source is unchanged.
All twelve isolated sources pass with the fixed compiler, safe flags and
8 GiB heap. All twelve fresh current-path checks return 0 in session 73762, in 175.660
wall seconds. The ledger has 405 successful source/log/stamp rows, 281 scoped
rows and no pending source hashes. The complete 405-source dependency
regression returns 0 in session 94593, in 843.531 wall seconds, with retained
interfaces and unchanged pre-run source hashes. This checkpoint does not yet
assert aggregate K10-K14 acceptance.

OrdinalRanks constructs an actual internal ordinal rank graph over a
transitive hull. NameValueGraphs constructs the supported evaluation graph
inside the extension. NoNewOrdinals uses those graphs as parameters of a
finite formula and applies internal extension induction: every extension
ordinal equals an embedded ground ordinal. CohenOrdinals and
CohenGroundBoundary prove the result on the existing CohenNotCH extension;
LCohenGroundBoundary supplies the original L Cohen consumer with only the
original successor-universe LEM. GenericName constructs a name whose
valuation has exactly the supplied generic's checked members. Membership
agreement is explicit when quotient presentations differ.

InternalNameValues constructs an actual ground evaluation graph for a coded
condition set. InternalGenericRealization uses it to show that a generic
represented by a ground set makes the original ground embedding surjective.
Its unique fibers yield an inverse, both roundtrips and an isomorphism
preserving membership and every finite formula, without a host selector.
TrivialForcingExamples supplies actual single-point and nonseparative
two-condition instances, including generic transport and the Boolean quotient
semantic API. Distinct two-condition points have the same principal image.
ExistentialExamples compiles and transfers the genuine existential asserting
membership in a singleton and refutes the corresponding empty-set existential.
Both retain finite literal-to-name lifting and actual generic truth.

The isolated trivial/Boolean instance passes in 86.633 wall seconds. Its
principal-image identification dominates the definition profile. The general
ordinal coverage passes in 6.183 seconds, the actual L ground-boundary client
in 27.835 seconds, and the existential cases in 3.105 seconds. These are
retained-interface checks, not cold measurements. Earlier parse/interface,
heap and diagnostic-deadline failures remain preserved and are not accepted.

The archived memory guidance is applied at the actual expensive boundary:
classical ordinal subset comparison is checked over a neutral structure
before instantiation in the quotient. Two concrete comparisons exhausted
the unchanged heap; the neutral helper permits the complete proof above.
No compiler flag, external Foundation assumption or heap increase is used.
Production src, Outcrop and the main worktree remain unchanged.

## Completion certificates and the original generality contract

Four additions bring the current continuation to 409 sources. The complete
405-source checkpoint is preserved, with every preceding source unchanged.
All four isolated sources pass. All four fresh current-path checks return 0
in session 75049, in 41.680 wall seconds. The ledger has 409 successful
source/log/stamp rows, 285 scoped rows and no pending source hashes. The full
409-source dependency regression returns 0 in session 19140, in 876.260 wall
seconds, with retained interfaces and unchanged pre-run source hashes.
Aggregate K10-K14 acceptance remains pending the final static checks and
original-requirement audit.

Compatibility.ForcingNotion and Compatibility.CompletionCertificate retain
the historical structural predicates and certificate calculus. Two exact
code-suffix comparisons preserve the original records and proof bodies after
converting the old sum form of excluded middle to current Dec constructors.
Completion comparison uses actual coded joins of the images of conditions
below an element. Its identity, composition, inverse, order/Boolean-operation
laws and certified dense-map transport remain general. Property certificates
remain separate; bare monotone maps receive no completion lift.

Forcing.CompletionCertificate constructs the actual certificate from current
regular-open data. Its core takes equality reflection/realization,
Extensionality, finite-formula Separation and Power Set. A positive source
witness gives nontriviality; explicit LEM supplies classical compatibility.
The below sets and direct images are actual separated ground sets with finite
formula readings. No Collection, internal Choice or host image operation is
an input of this core. The ordinary-ZFC facade supplies its set operations.
LCohenCertificate consumes the exact L Cohen presentation and proves that
the certified algebra's carrier is the existing LCohenGround B. Its only
assumption is the original successor-universe LEM. It also consumes the
comparison identity and constructs the certified nonzero presentation.

The isolated calculus passes in 7.250 wall seconds, the actual general
certificate in 14.488 seconds, and its L consumer in 18.597 seconds. These
retain interfaces and are not cold measurements. Earlier Dec/import/sort and
point-carrier inference diagnostics remain preserved. No failed source is
accepted, no historical source is edited, and no heap or process limit changes.
Production src, Outcrop and the main worktree remain unchanged.

## Research acceptance for K10-K14

K10, K11, K12a, K12b, K13 and K14 are complete at the original research
interfaces audited here. The 33 source-level requirement entries link actual
exported witnesses and suppliers to the unchanged mathematical requirements.
All 409 named current sources return 0 in the complete serial dependency
regression, session 19140, in 876.260 wall seconds. Source hashes remain
unchanged throughout that run. It retains interfaces and is not a cold baseline.
All six pre-acceptance document, glossary, evidence, REUSE, whitespace and
protected-source gates return 0. A separate final report check follows the
acceptance metadata and documentation update.

| Package | Checked result |
|---|---|
| K10 | General ordinary-ZFC supplied-generic Cohen non-CH, canonical first/second Hartogs preservation, Boolean top values and object-language negative CH/GCH consequences. |
| K11 | Deterministic least-index generic constructor from concrete enumerations and coverage; actual L-derived countable transitive ground, and corresponding poset/Boolean models. |
| K12a | General formula-indexed truncated fullness for internally coded supported names; actual ground ZFC supplies Collection and internal well-ordering. |
| K12b | Internal ordinary-ultrafilter extension of each coded proper seed, nontrivial-algebra existence and finite-formula decoding. |
| K13 | General ordinary-ultrafilter quotient, all-formula truth, finite literal lifting and all ordinary ZFC axioms/schemas. |
| K14 | Actual inhabited ordinary model based on L, with its own ultrafilter, satisfying native and original ZFC plus negative CH sentences. |
: Research milestones and their checked interfaces

K14.LCohenModel exports structure at ZFStructure (ℓ-suc ℓ), an inhabitant,
modelsZFC, ordinaryZFC, models-not-continuum and not-continuum.
LCohenCompatibility proves the same structure satisfies the original
ordinary-ZFC and negative CH/GCH-omega sentences. Each final L module takes
only LEM (ℓ-suc ℓ), besides its universe parameter and Cubical host foundations.
It obtains its actual ground, second-Hartogs Cohen algebra and ordinary
ultrafilter internally. It takes no supplied ground, generic, ultrafilter,
countability proof or host witness selector. Canonical L witness extraction
is checked independently. The general APIs retain their explicit ordinary-ZFC,
operation, coded-completeness and generic/ultrafilter inputs.

The reusable interfaces include actual completion certificates with general
comparison and certified dense-map calculus, bidirectional name and generic
translation, quotient isomorphism and finite-formula agreement, internal
ordinal coverage, ground recovery for an internally represented generic, and
the original boundary examples. Completion's weak-operation core does not
require Choice. Fullness and ultrafilter existence use internal ground Choice
through their separate ordinary-ZFC suppliers. An ordinary ultrafilter is not
assumed to preserve arbitrary joins; fullness proves the existential truth
step. Generic-extension ordinal coverage is separate from this ordinary
ultrafilter construction. The latter proves internal first-order Foundation
and does not assert external well-foundedness.

The precise research acceptance is stored in the temporary
[acceptance manifest](../../dev/forcing-acceptance/acceptance.json). Earlier checkpoint descriptions and their
aggregate booleans remain preserved. They do not certify an unconditional
host-family evaluator, an arbitrary monotone completion lift, all infinite
cardinal arithmetic or a wholesale port of every legacy dependency. The new
33-entry acceptance names its actual scope and sources. K15 remains the next
original milestone: combine the positive L model with this negative model,
using the same ordinary theory and CH sentence. Production trilingual chapters,
Origin integration and publication are not included in this research gate;
these and the later G1-G4 geology work remain separate. The existing L⊨ZFC
and L⊨GCH landmarks, src, Outcrop and the main worktree are unchanged.

The pinned YesMetaZFC source audit guides the finite internal predicates,
coinductive atomic invariants, supported-name/value graphs, cardinal bounds
and ordinal coverage. Its Lean sources were inspected at the recorded revision;
no Lean build is claimed. Archived Agda memory practice is applied through
neutral checked interfaces before concrete consumers, narrow opacity and
process-aware diagnostic limits. GHCRTS stays -A64m -I0 -M8g, with at most
two Agda processes machine-wide. Failed diagnostics and preceding complete
checkpoints remain preserved. No branch or commit changes, push or deployment
occur in this acceptance update.

## Ground-model definability (2026-10-07)

K15 production integration is deferred. The ground-model definability theorem is
proved for supplied-generic extensions along the
[detailed route](notes/ground-definability-roadmap-2026-10.md), in new modules under
`active/current/Geology/`, committed in `3e2baf31`.

`Geology/GroundDefinability.agda` states, inside an arbitrary ordinary ZFC ground
with the explicit `LEM`, a condition order, a supplied generic filter and a base
condition:

```text
groundFormula : PureFormula 2            -- fixed; equal for every structure by refl
ground-definable : Σ[ r ∶ S ] ((x : V.S) →
  (⟨ ∃[ a ∶ S ] embed a ≈ x ⟩ → ⟨ (x ∷ embed r ∷ []) ⊨ⱽ groundFormula ⟩)
  × (⟨ (x ∷ embed r ∷ []) ⊨ⱽ groundFormula ⟩ → ⟨ ∃[ a ∶ S ] embed a ≈ x ⟩))
```

No not-CH premise, Cohen-specific input or added choice is used. The parameter
is the ground pair `(δ, P(δ) ∪ P(δ × δ))` with `δ = κ₀⁺`, `κ₀ = Hartogs(B) ∪ ω`.

- G2 (Hamkins uniqueness, any ordinary ZFC structure): `SimultaneousCover`,
  `SmallSets`, `Uniqueness`, `BoundedSets` (`Base`, `bounded-sets`, generic
  `inclusion` for a ternary code relation).
- G0: `Hessenberg` (`|α × α| ≤ |α|`), `Regularity` (successor cardinals satisfy
  `Regular`), `GroundHierarchy` (`V_α` and rank bounds), `ClosurePoint` (a limit
  coding closure point above any ordinal; every set lies in some `V_ρ`),
  `Codes`, `CodeUniqueness`, `Lexicographic`, `GroundCoding` (codes are sets of
  ordinals decoded by recursion along an ordinal through the canonical pairing).
- G1: `SmallApproximation` (approximation with atomic forcing only),
  `GroundTransfer` (`Δ₀` transfer along `embed`), `GroundReflect`, `Operations`,
  `GroundClosure`, `SmallForcing` (preservation, regularity of `δ`, no new
  ordinals through a structure path), `GroundCandidate` (`Base` for
  `embed(V_θ)`), `GroundCodes` (`Coded` and `Decodes` for `embed(V_θ)`).
- G3/G4: `Candidate`, `CandidateSyntax` (formula and reading by `refl`),
  `Definability` (forward and reverse directions) and `GroundDefinability`.
- `Forcing/WellOrderCollapse.agda` gains `collapse-unique`;
  `Forcing/OrdinalRanks.agda` exports the rank recursion's `unique`.

### Cohen instance and a proper ground (2026-10-07)

Package A of the [follow-up route](../../dev/geology-uniform-grounds-route-2026-10.md).
`Geology/CohenGround.agda` specializes `ground-definable` to the Cohen order
`Add(ω, κ)` over any ordinary ZFC ground with the explicit `LEM` and any generic
filter. Its `generic-not-ground` shows, for an index `i ∈ κ`, that the generic
filter, as an element of the extension, is not in the ground. The density
argument inserts the two bits at a fresh coordinate and uses the existing
`opposite-incompatible`. `Geology/LCohenGround.agda` instantiates both results at
the countable-ground Cohen extension of K11 with `κ = ω₂` and `i = ω₁`, so the
theorem's hypotheses are met by an actual model in which the ground is a proper
definable class.

