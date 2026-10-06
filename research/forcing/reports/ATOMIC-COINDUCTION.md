# Native finite atomic forcing and bounded bisimulation

The current K10-K14 research interfaces are accepted at the 409-source gate.
See [the current scope and verification](VALIDATION.md#research-acceptance-for-k10-k14). Earlier checkpoint
statements below remain historical evidence at their stated revisions.

The continuations on 2026-10-03 and 2026-10-04 implement the atomic definability construction
referenced in the original roadmap. It does not change K10-K14's acceptance
contracts. The later sections record native K12 construction and the new K13
ordinary-ultrafilter truth continuation. Full original K10/K11 bridges, Boolean
top-value proofs and K14 remain open.

## Source and adaptation

The inspected reference is YesMetaZFC revision
`0aa48b1a362964641f15940f56893adc39da7d5c`:

- [Atomic syntax](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Atomic/Syntax.lean)
  supplies the conditional-bisimulation formulation.
- [Atomic closure](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Atomic/Closure.lean)
  supplies bounded triple carriers, restriction and local/global correspondence.
- [Atomic recursion](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Atomic/Recursion.lean)
  supplies equality matching and membership as its dense weighted closure.
- [Condition orders and regularity](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Forcing/Conditions.lean)
  supplies the general condition-order interface and atomic lower/dense proofs.
- [Internal names](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Names/Basic.lean)
  and [name closure](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Names/Closure.lean)
  supply finite name validity and the common-support construction.
- [Atomic equivalence](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Atomic/Equivalence.lean)
  supplies diagonal, swapped and composed bounded bisimulation certificates.
- [Defined generic predicates](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Forcing/Definability.lean)
  supplies finite decision codes and generic witness/negation proof structure.
- [Name quotient](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Quotient.lean)
  supplies equality acceptance and representative-free membership descent.
- [Atomic witnesses](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Atomic/Witness.lean)
  supplies finite entry witnesses and dense counterexamples to equality, used
  by the quotient's entry-value and extensionality proofs.
- [Formula compilation](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Forcing/Formula.lean),
  [logical forcing](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Forcing/Logic.lean)
  and [generic truth](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Forcing/Truth.lean)
  supply the finite translation, counterexample-density universal argument
  and formula induction. Native finite lifting replaces the host choices.
- [Weighted name construction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Names/Construction.lean)
  and [extension Separation](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Separation.lean)
  supply the actual relation-comprehension and strengthened-coefficient
  Separation proof. The native implementation uses the source's closed support.
- [Extension Power](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Power.lean)
  supplies subset-name normalization and the internal powerset pool. Native
  normalization reuses the constructed Separation candidate and its raw bounds.
- [Canonical name pairs](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Names/PairConstruction.lean)
  and [elementary extension operations](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Operations.lean)
  supply all-condition pair/ordered roots and the common strengthening of
  two entry levels for Union. Ordinary Infinity in the reference uses a
  ground inductive set and actual check names; that native supplier is open.
- [Extension Foundation](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Foundation.lean)
  supplies finite entry induction, internal entry minima and the actual
  minimal-name dense set. The native L-derived supplier transfers finite
  membership-induction sentences through the existing all-formula bridge.

The native proofs implement these mathematical constructions in current
Cubical Agda, without copying Lean source or importing its axioms. The upstream
project was source-audited, not built. Bounded Kuratowski-pair formulas and
capture-avoiding term substitution are ported explicitly from Bedrock's
preserved `CodedVocabulary` to the current hProp-only FOL interfaces. Historical
dependency snapshots are unchanged.

The main adaptation uses the proved greatest-fixed-point constructor rather
than inserting a triple and re-proving maximality. The one-step operator tests
every decomposition of a coded triple. Triple injectivity and an actual carrier
then turn its fixed-point equation into the decoded matching equation.
No recursive equation or value-graph adequacy is an input to that construction.

## Constructed declarations and assumptions

All files below live in `../active/current/` and retain `--safe`.

| Module | Actual result | Required inputs |
| --- | --- | --- |
| `Forcing.Coding` | Bounded singleton/pair/entry formulas, readings and boundedness; capture-avoiding substitution and its all-formula semantic proof | Bare `ZFStructure` |
| `Forcing.AtomicSyntax` | Finite triple/relation/below/matching/bisimulation/equality/membership formulas and readings; monotonicity | Bare `ZFStructure`; structural equality stays distinct from host paths |
| `Forcing.AtomicClosure` | Largest bounded bisimulation, its fixed-point equation and greatest property; actual equality/membership condition sets | Actual Separation, Union and Power realizers; condition sets need only Separation |
| `Forcing.PairProperties` | Componentwise pair and triple injectivity; actual pair and triple constructors | Explicit equality/path coherence; constructors additionally need Pairing |
| `Forcing.Products` | Cartesian product using Separation on a proved double-power-set bound; actual triple carrier | Equality coherence, Pairing, Separation, Union and Power |
| `Forcing.AtomicLocality` | Closed-support restriction, global equality/local maximum correspondence, support independence and actual equality matching recursion | Same operations and a particular closed support containing both names |
| `Forcing.Names` | Finite support/name predicates, child-name and coefficient bounds, actual common support for two valid names and empty-name validity | Equality coherence; common supports and empty names additionally need Pairing and Union |
| `Forcing.NameWeights` | Actual child-support and coefficient sets with finite readings; coefficient suprema and their universal properties | Equality coherence, Separation and Union; aggregate weights additionally need coded completeness |
| `Forcing.Relations` | Actual bounded relation for any finite ternary formula and its exact decoded reading | Equality coherence, Pairing, Separation, Union and Power |
| `Forcing.AtomicEquivalence` | Equality reflexivity, symmetry and transitivity; membership substitution on both sides and weighted-entry membership | Actual set operations, coded condition order and valid-name proofs; no external accessibility |
| `Forcing.AtomicValueGraphs` | Finite first-order graphs for condition-set outputs; totality, uniqueness and unique existence | Separation and path extensionality |
| `Forcing.NameRecursion` | Child accessibility through three membership steps; safe unary/pair recursion and computation | Explicit host membership accessibility |
| `Forcing.AtomicRecursion` | Actual two-sided matching evaluator, computation and uniqueness | Bare structure and explicit accessibility |
| `Forcing.AtomicAgreement` | Finite formula agrees with the actual recursive poset evaluator | Equality coherence, actual set operations, truncated closed supports and explicit accessibility |
| `Forcing.ConditionOrder` | General coded preorder with excluded zero, lower/density/negation/idempotence laws | Explicit finite order laws |
| `Forcing.AtomicRegularity` | Equality and membership are lower and dense-closed | Actual order; equality additionally needs its constructed unfolding and entry-weight bounds |
| `Forcing.BooleanAlgebra`, `Forcing.BooleanImplication`, `Forcing.BooleanInfinitary` | Native port of existing K4 coded Boolean theory and residuation, including its negative infinitary control | Coded algebra laws and path extensionality; no host-indexed completeness |
| `Forcing.BooleanOrder` | Actual order code by Separation on a Cartesian product, its exact entry reading and derived condition-order laws | Equality coherence, actual Pairing/Separation/Union/Power; lattice and extensionality for zero law |
| `Forcing.BooleanDensity` | Join of a coded lower set has exactly its dense closure as order reading | Explicit LEM, equality coherence, path extensionality and coded Boolean algebra laws |
| `Forcing.AtomicBoolean` | Actual atomic Boolean values and their condition-force readings, including the general valid-name reading | Actual set operations and coded algebra/order; valid-name proofs supply the equality support and coefficient bounds |
| `Forcing.BooleanAtomicLaws` | Boolean equality/congruence laws and atomic universal properties for both individual entries and actual aggregated child weights | Actual set operations, explicit LEM and coded Boolean algebra/order; valid-name proofs |
| `Forcing.BooleanSupremum`, `Forcing.BooleanValueGraphs` | Finite first-order Boolean-value graphs, totality, uniqueness and unique existence | Separation, path extensionality and coded completeness |
| `Forcing.DefinableValueImages` | Actual images of a particular finite binary value graph on two coded sets | Separation and the particular bounded, uniquely total graph |
| `K10.LAtomicForcing` | Actual L operations, condition sets/value graphs, common closed support and recursive-poset agreement | Only the existing `LEM (ℓ-suc ℓ)` parameter |
| `K10.LBooleanForcing` | Actual L operations/supports/order; Boolean values, graphs, particular images, atomic laws and recursive agreement | Existing LEM budget plus explicit coded-algebra laws; valid-name proofs for the general atomic laws |
| `Forcing.Generic` | Separate proper-filter and generic-meeting interfaces, actual finite positive carrier | Coded carrier/order/zero; positive-carrier construction needs only Separation |
| `Forcing.Definability` | Finite definition certificates, actual predicate sets, generic picking/decision/negation/dense-closure/conjunction proofs; actual atomic definition certificates | Actual Separation, coded order, explicit LEM and a supplied generic |
| `Forcing.GenericQuotient` | Actual valid-name set quotient, membership descent, atomic readings and truncated representatives | Actual ground operations/order and proper-filter laws; no generic meetings, external accessibility or new LEM |
| `Forcing.AtomicWitness` | Finite oriented entry-witness and counterexample formulas with exact readings; lower witnesses, membership witness density and dense counterexamples to forcing equality | Actual operations/order and valid names; only the counterexample-density argument adds explicit LEM |
| `Forcing.GenericExtensionality` | Accepted entry witnesses exactly read quotient membership; actual entry-value theorem and extensionality | Actual generic meetings, explicit LEM and the same ground operations/order; no external accessibility or representative selector |
| `Forcing.FormulaCode` | Actual finite compiler for all formula constructors, term/binder substitutions and finite definition certificates | Bare structure and prescribed interpretation of constants; no truth oracle |
| `Forcing.Logic` | Regular logical forcing and generic truth laws, including universal truth through actual counterexample density | Actual finite definition certificates, Separation, coded order, generic meetings and explicit LEM |
| `Forcing.FiniteSyntax` | Terms and all finite formulas lift along any propositionally surjective constant map | Bare syntax and truncated fibers; no global selector or LEM |
| `Forcing.Truth` | All-formula generic truth for the actual quotient; finite environment/constant lifting and literal-carrier formula readings | Same actual ground operations/order/generic and explicit LEM; no external accessibility or extra host choice |
| `Forcing.NameConstruction` | Actual finite relation comprehension, exact member/entry readings and raw product bounds; actual enlarged support for a name or a bounded family of names | Ground equality coherence, Pairing, Separation, Union and Power; a particular proved closed support and actual raw family bound |
| `Forcing.ExtensionSeparation` | Actual raw Separation name, product/source bounds and membership reading; full Separation for arbitrary named formula domains/environments and literal-carrier formulas | Actual ground operations, coded order, generic meetings and explicit LEM; no extension Separation input |
| `Forcing.ExtensionPower` | Actual subset-name normalization, internal powerset pool and its closed support; exact subset reading and full Power in the generic quotient | Same ground operations/order/generic and explicit LEM; no extension Power input, host powerset, external accessibility or new selector |
| `Forcing.NamePairs` | Finite pair/ordered-name predicates and exact readings; actual canonical all-condition roots, pair-entry reading and valid-name proofs | Ground operations and equality coherence; no generic, selected support or external accessibility |
| `Forcing.ExtensionOperations` | Actual Empty, Pairing and Union suppliers and the canonical ordered-name Kuratowski value in the generic quotient | Existing ground operations/order/generic/LEM; no extension operation field, host image, representative selector or accessibility |
| `Forcing.EntryInduction` | Actual finite member/induction formulas, entry induction through three membership edges and internal entry-minimum existence | Explicit membership induction for finite ground formulas; only the minimum theorem additionally uses the existing LEM |
| `Forcing.ExtensionFoundation` | Finite possible-member/minimal-name codes; actual bounded possible-member sets, minimum density and ordinary Foundation in the generic quotient | Existing operations/order/generic/LEM and finite ground membership induction; no quotient Foundation field or external accessibility |
| `K11.GenericBridge` | Existing enumerated chain supplies the exact general generic interface and defined-predicate truth clients | Enumeration/coverage, actual Separation, coded order and a positive starting condition |
| `Forcing.Collection` | Actual finite Collection sentence and its exact reading for arbitrary constant interpretations | Bare ordinary structure; Collection existence is a separate capability |
| `K10.LCollection` | Actual finite-formula Collection in L by bounding witness stages for every source member | Only existing LEM and the actual stage/answering-step infrastructure; no witness selector |
| `Forcing.NameFamilies` | Actual common closed support for every internal set of valid names | Finite ground Collection, Separation and Union; collected supports remain truncated |
| `Forcing.ExtensionCollection` | Actual finite conditional witness relation on support times conditions, valid-name pool and common support; full generic quotient Collection for every literal-carrier binary formula | Actual ground Collection/operations, coded order, generic meetings and existing LEM; inherited Foundation facade retains its finite induction input |
| `Forcing.WellOrder`, `K10.LWellOrder` | Actual finite internal well-order sentence/readings and its L supplier on every source set | Ordinary internal subset minima; the L adapter uses existing bounded stage-order graphs and formula-defined least-element search |
| `Forcing.MinSelection` | Finite minimum-member code, actual possible-candidate set, strengthening and minimum density | Ground Separation, a set-coded well-order and coded condition order; no host name selector |
| `Forcing.Choice`, `Forcing.ExtensionChoice` | Exact finite transversal Choice sentence; actual generic transversal name, presentation-independent uniqueness and contractible intersection fibers | Actual ground well-order/operations and generic meetings; the facade inherits finite induction/Collection for previous suppliers |
| `Forcing.CheckSyntax`, `Forcing.CheckRecursion`, `Forcing.CheckProperties` | Actual finite partial check graphs, internal existence/uniqueness, range support, exact member/entry readings and injectivity | Ground operations, finite membership induction and Collection; no external accessibility, host selector or internal Choice |
| `Forcing.Infinity`, `K10.LInfinity`, `Forcing.ExtensionInfinity` | Ordinary finite inductive-set sentence, actual L supplier and generic checked inductive set | Existing LEM, internal check recursion, actual ground inductive set and generic entry readings; no internal Choice or external-numeral specification |
| `K11.LGroundOperations` | Actual extensionality, Empty, Pairing, Union, full Separation, Power, Collection, finite-formula membership induction, internal well-order and ordinary Infinity sentences for the constructed ground | Only the existing LEM parameter; extracted through actual all-formula correspondence with L |
| `K11.LGeneric.OnPositiveOrder` | Actual general generic and inhabited extensional ordinary name-quotient structure over the constructed ground, including entry-value/all-formula truth, Empty, Pairing, Union, ordinary Infinity, full Separation, Power, Collection, ordinary Foundation and transversal Choice | Existing LEM, supplied coded order laws and positive starting condition; no supplied generic, ground operations/induction/Collection/well-order/Infinity or extension-axiom fields |
: Constructed declarations and their actual assumptions

`ClosedNames A` means that each child occurring in an entry of a member of A is
again a member of A. It does not assert full name validity. An arbitrary
transitive set is proved closed by following the entry's pair code, its
singleton member and the child through three membership steps.

For the L instance, the existing least-stage construction locates each of the
two sets. `bound2` supplies a common ordinal bound; the corresponding actual
`LsetS` contains both sets and is transitive. Thus neither the support nor its
closure is left as a supplied capability. Each bounded maximum computes the
same global equality predicate on its supported names, so locality also proves
independence from the particular closed support chosen.

The finite coinductive core does not import L, V, classical choice or membership
accessibility. The separate recursive realization takes accessibility explicitly;
`regularityL` supplies it at L. This does not infer host well-foundedness from
ordinary first-order Foundation. Generic filters, cardinal parameters,
Cohen presentations and a Boolean algebra are not inputs to these coding
lemmas. The carrier, order code and distinguished zero remain explicit set
parameters. Further algebraic/order/name hypotheses belong to their semantic
consumers.

## Recursive and Boolean correspondence

`NameRecursion` follows a child through its entry pair and singleton to obtain
accessibility. Its pair recursion descends in the first coordinate while the
step may use hypotheses only when both names have descended. The evaluator's
dependent propositions retain the actual entry proofs needed by that step.
`AtomicRecursion.unique` is a proof by this induction, not a uniqueness input.
`AtomicAgreement` constructs the finite formula's equation using the proved
locality and truncated closed supports, then applies that uniqueness proof.

The conditional order requires reflexivity, transitivity on carrier members,
and the property that a condition below zero equals zero. It does not require
a Boolean algebra. Equality lower closure follows by strengthening each query
in its constructed matching equation. Dense closure uses the actual weight
bound of a source entry to strengthen below both the query and the weight.
Membership is already a dense weighted closure and its regularity needs no
entry-weight hypothesis. Weight bounds remain explicit; `ClosedNames` alone
does not imply them or full name validity.

The Boolean order supplier separates the coded pairs `(p,q)` with both entries
in B and `p` included in `q`. Pair injectivity proves its exact entry reading.
The lattice's least element and extensionality supply its excluded-zero law.
Thus its actual order code is constructed, not left as an order-realization
input in the L consumer.

For a coded lower family X, the join-density proof takes no images of host
functions. If a nonzero query below the join had no compatible member of X,
finite Boolean residuation would put the query's meet with the join below
bottom. This contradicts that query's nonzeroness. Conversely a condition
outside the join has a nonzero difference from it; density supplies a member
below that difference, contradicting disjointness. All existential witnesses
stay propositionally truncated. The only classical input is explicit LEM.

Applying this to the actual equality/membership condition sets constructs
their Boolean values and proves, for each point p of B, that `p` is below the
value exactly when the corresponding finite atomic formula holds. Equality
uses the two input names' closed support and entry-weight bounds. This also
handles bottom; nontriviality is not a hypothesis of the correspondence.

The finite value graph existentially binds the actual condition set E, asserts
its previously proved finite graph, then asserts the finite least-upper-bound
formula for E's Boolean value. Extensionality proves unique existence.
`DefinableValueImages` separates B by a particular such finite graph and two
coded input sets. Its function comes from the graph's unique center; there is
no arbitrary host selector or `MemberImage` interface. The L consumer
instantiates both equality and membership images and proves their values agree
with the constructed Boolean functions.

`K10.LBooleanForcing.WithCodedAlgebra` still takes B and its lattice, complement
and coded-completeness proofs. Besides these algebra inputs it retains only
the existing LEM budget; the actual L operations, encoded order, supports,
graphs and images are supplied. Its pointwise Boolean readings agree with the
actual recursive poset evaluator through `LAtomicForcing`. This is substantive
correspondence for the new realization, not a completed Cohen algebra or
correspondence with the historical Boolean evaluator.

## Valid names, coinductive equivalence and Boolean clauses

`Support B A` asserts that every member of every name in A is an ordered pair
whose child is in A and whose coefficient is in B. `Name B t` existentially
binds such a support containing t. Both predicates have actual finite formulas
with exact readings. Pair injectivity proves the child-name and coefficient
properties. Pairing and Union combine two support sets; truncated elimination
therefore supplies a common support for any two valid names. This closes that
support obligation for general valid-name clients, independently of L stages.
It does not prove that every element of the ground is a valid name.

`Relations.FromFormula` separates an actual triple carrier by a finite
formula. Its exact relation reading supplies bounded certificates for the
diagonal, reversed equality and composition of equality through a valid
middle name. The composition formula quantifies over the whole ground, while
the certificate itself remains bounded at its endpoints. Actual coinduction
then proves equality reflexive, symmetric and transitive and membership
substitution on both sides. Ordinary Foundation and external well-foundedness
are not inputs of these proofs.

`BooleanAtomicLaws` transports these results through the actual condition-force
readings. It also proves the atomic clauses' universal properties: equality is
the greatest element below every entry coefficient's implication to the
corresponding child-membership value on both sides; membership is the least
element above every entry coefficient met with child equality. Boolean density
turns matching witnesses into the forward bounds, and the exact matching
equation proves the converse equality bound. A general density-bound lemma and
the actual coded condition-set supremum prove the membership least bound.
These are proofs of the Boolean clauses, not supplied clause equations.

`NameWeights` constructs the child set by Separation on the actual double
union of the name. A Kuratowski entry's singleton witnesses the child's
membership in that bound. It constructs the coefficients of a particular
child by Separation on B, then takes the admitted coded supremum as its
weight. Exact finite readings and actual supremum upper/least bounds accompany
these sets. No image of an arbitrary host function is required.

Boolean residuation converts the entry-indexed clauses to the corresponding
clauses over the actual child set and aggregate weights. These have the shape
of the preserved `K4.Atomic.AtomicSemantics` universal properties. The remaining
comparison must explicitly reconcile the historical/current FOL and raw-name
interfaces and identify their evaluators; the shape match alone does not prove
that identification. The actual L consumer re-exports the constructed weights
and all atomic laws without adding an assumption beyond its existing LEM and
explicit coded-algebra inputs.

## Defined generic meetings and actual name quotient

`Generic` extends a separate proper-filter interface by meetings with every
actual coded globally dense set. `Defined` carries a particular unary formula
and both directions of its reading. Separation therefore constructs sets only
for specified finite formulas. Exact atomic formulas supply the equality and
membership definition certificates.

The native generic-pick proof derives local meetings from global meetings.
For a predicate dense below p, it separates the union of the predicate with
conditions incompatible with p. Explicit LEM proves this set globally dense.
A generic meeting cannot land in the incompatible part because p is already
in the filter and directedness gives a positive common extension. The decision
proof uses the actual predicate-or-forcing-negation formula. For lower
predicates it proves generic forcing negation exactly means absence of a
generic positive witness. Dense-closure and conjunction truth follow through
the same actual generic interface. Witnesses remain truncated.

`GenericBridge` instantiates the existing least-index countable construction
on an actual positive carrier obtained by Separation. It proves all filter
laws and all global coded dense meetings for that construction, then consumes
the general defined-predicate theorems. It does not take a generic as input.

`LGroundOperations` obtains actual ground operations from the already checked
elementarity/collapse construction. Extensionality follows through its
injective map into L. Each source realizer is expressed by a finite existential
description and transferred from L; target extensionality makes its realizer
type a proposition, permitting valid truncated extraction. Separation uses the
existing constant relabelling and variable-renaming correctness theorems.
No external subclass closure or arbitrary witness selector is introduced.
This supplies the elementary operations listed above, not the complete
ordinary ZFC axiom/schema package.

The name quotient uses the actual atomic predicates as its equality and
membership relations. Proper-filter directedness combines accepted conditions;
atomic lower closure and substitution prove equivalence and membership
congruence. Cubical set-quotient recursion descends membership directly, without
selecting representatives. Quotient effectiveness and computation give exact
equality and membership readings; representatives exist only in truncation.
The core takes only proper-filter laws, not generic meetings. Thus its carrier
and atomic descent are also available to the future ordinary-ultrafilter
consumer, while all-formula ordinary-ultrafilter truth still needs K12 fullness.

`LGeneric.OnPositiveOrder` now supplies ground Separation and the general generic
from actual constructors, instantiates this quotient and returns an actual
inhabitant using the ground empty name. It still takes the particular coded
order and a positive starting condition. It now consumes the all-formula
generic truth theorem and full Separation. The Cohen order, complete extension ZFC and non-CH conclusion
are not supplied by this client. This
is a K11 integration example within the original route, not a replacement of
K14's L-internal Cohen/ordinary-ultrafilter instance.

## Actual generic entry-value and extensionality theorems

`AtomicWitness` defines an oriented witness by an actual child/coefficient
entry, a condition below that coefficient, and the corresponding atomic
equality. Its finite code and satisfaction reading are proved for both
orientations. Valid-name entry bounds and atomic lower closure prove lower
closure of these witnesses. The actual membership clause is dense witness
existence; generic picking therefore turns accepted membership into an
accepted entry witness. The reverse implication is the atomic membership
clause, using lower closure and equality symmetry for the reversed orientation.

The coefficient of such an entry is itself accepted by the filter. Its
positivity follows from the accepted stronger condition, equality/path
coherence and the order's zero-only law; upward closure then applies. Quotient
effectiveness turns accepted atomic equality into a path of name classes.
Consequently membership in the value of t is exactly truncated existence of
a valid child d and accepted coefficient b, with an actual entry in t and
the value of d equal to the given member. Arbitrary members use the existing
truncated representative theorem; no representatives are selected globally.

The counterexample formula selects an entry of one name whose oriented witness
predicate into the other name is forcing-negated. If such counterexamples were
not dense below a condition negating equality, explicit LEM and the proved
equality unfolding would reconstruct both matching clauses there, a
contradiction. Generic decision and picking produce an accepted counterexample
whenever accepted equality is absent. Equal quotient members turn its child
entry into a witness in the other name, contradicting generic negation and
witness lower closure. This proves equality of name classes from equal members;
truncated quotient representatives extend it to every pair of quotient elements.
The native proof uses generic decision directly, avoiding a redundant
excluded-middle split on the whole accepted-equality proposition.

`GenericExtensionality.extensional` is consumed by the actual L-derived generic
client as `LGeneric.OnPositiveOrder.model-extensional`. The client still uses
the existing `LEM (ℓ-suc ℓ)` and supplied coded-order/positive-base data.
These generic theorems require actual coded dense meetings. They do not claim
extensionality or all-formula truth for an arbitrary proper-filter quotient;
K13's ordinary-ultrafilter branch still requires its Boolean/fullness proofs.

## Actual finite formula compiler and generic truth

`FormulaCode.forceCode` maps every current `Formula` constructor to a finite
ground formula with the fixed frame of condition, zero, order, carrier and
the original finite parameter vector. Actual capture-avoiding substitutions
prove atomic, negation and name-quantifier readings. Conjunction and falsity
are direct; disjunction, implication and existential forcing use negation and
conjunction/universal forcing. Both bounded quantifiers use the actual atomic
membership guard. `defined-forces` supplies a finite unary definition for each
particular formula and parameter vector. This is a host syntax recursion,
not an internally quantified global satisfaction function.

`Logic.Evaluation` carries regularity and both directions of generic truth.
Regularity consists of lower closure and closure under density below positive
conditions. For universal forcing, absence of a dense counterexample would
make every named instance dense and hence true at the rejected condition.
This contradicts the forced negation of the universal. Actual generic decision
and picking then meet the finite counterexample set; directedness combines it
with a condition witnessing the desired instance and gives a contradiction.
Thus the reverse universal direction is proved, not supplied as a field or
deduced by commuting a filter with an arbitrary intersection.

`Truth.formula-eval` proves regularity and truth simultaneously by induction
over every constructor. The atomic cases use the actual quotient equality and
membership readings and proved atomic regularity. Quantifier steps consume
the actual finite definitions and the logical theorem above. Classical
double-negation transformations use the same explicit LEM. A prescribed
constant interpretation into valid names is arbitrary; it is not obtained
by choosing representatives of the quotient.

`lift-environment` combines truncated representatives along a finite vector.
`FiniteSyntax` lifts finite terms/formulas along a surjective constant map,
again only in truncation and by structural induction. Its instance at the
quotient value map lifts every `Formula Carrier n`. `literal-truth` combines
that lift with the finite environment lift and the production constant-map
satisfaction theorem. It returns a truncated named formula/environment,
their exact syntax/parameter correspondences, and the truth reading for the
original literal-carrier formula. It does not construct a global section of
the quotient map. In contrast, the inspected upstream `lift_env_l` uses
`Classical.axiomOfChoice` for its environment selections; those choices are
not imported or assumed here.

`K11.LGeneric.OnPositiveOrder.Extension` now instantiates `Truth` with its
actual ground operations and enumerated generic. Its `Formulas` module
exposes the prescribed-constant theorem, and `Extension.literal-truth`
exposes the general carrier-constant version. This proves generic formula
truth for the actual client, not its still-unconstructed Cohen/ZFC suppliers.
An arbitrary ordinary ultrafilter needs K12 fullness and K13 Boolean truth;
the present theorem requires actual generic meetings.

## Actual weighted-name comprehension and full extension Separation

`NameConstruction.comprehend` applies ground Separation to the actual Cartesian
product of a source support A and the condition carrier B. Its particular
finite formula binds a child and a coefficient, asserts their bounds and pair
code, and tests the supplied binary formula. The resulting member reading is
exact. Pair injectivity proves the entry reading, and the actual ordered-pair
constructor supplies its reverse direction. No arbitrary function image is
requested. The support is explicitly enlarged to A united with the singleton
containing the new root. Old entries use the proved support of A; entries in
the new root have children in A. This proves actual name validity without
external accessibility or Foundation. This closed-support construction is a
particular sufficient instance of the reference's more general name-family
comprehension. `NameFamilies` now supplies collected closed supports for
arbitrary internal families of valid roots using actual finite ground
Collection, as described below.

`adjoin-support` now proves a more general particular-family result: if every
member of an actual ground set D is a raw subset of A times B, then A united
with D is a support. All new entries have children in A; old entries retain
their previous support. `name-bounded` applies this to the singleton containing
a raw root. These proofs construct the support from the stated product bound;
they do not collect supports of an arbitrary coded family by a host image.

`ExtensionSeparation` defines an actual finite source formula: a coefficient
occurs in the old name and the new condition is positively below it. A second
finite formula substitutes the new condition, child, actual order/carrier/zero
and original finite name parameters into the proved forcing compiler. Their
conjunction supplies the new weighted name's relation. Thus coefficients both
strengthen old member coefficients and force the Separation body.

An accepted entry of the new name gives an accepted old coefficient by upward
closure, hence an old member. The generic truth theorem gives the body at that
member. Conversely an old member supplies an accepted entry coefficient, and
the body supplies an accepted forcing condition. Generic directedness gives
a common accepted strengthening. Formula regularity lowers the body to it;
the old support bounds its child, and the exact comprehension entry reading
supplies the new entry. The generic entry-value theorem closes both directions
for every quotient member.

`named-separation` returns unique existence for arbitrary prescribed named
constant domains and finite parameter environments. A source name's support
is only propositionally available; generic quotient extensionality makes the
final set realizer unique, permitting valid truncated elimination. The general
`hasSeparation` lifts a literal-carrier formula in truncation, transports its
satisfaction using production constant relabelling, and lifts the source set
by its truncated representative. It returns the full ordinary Separation
operation for every `Formula Carrier 1`, not only a restricted formula fragment.
No global representative section, new host choice, supplied extension axiom or
ordinary-ultrafilter truth law is used.

`K11.LGeneric.OnPositiveOrder` instantiates this implementation with the actual
constructed ground operations and enumerated generic. Its `model-separation`
is the resulting full extension operation, and its existing formula-truth API
is retained. The ordinary extension's remaining axioms, Cohen order/algebra,
preservation suppliers and historical/current interface comparison still need
their own constructions.

## Actual subset-name normalization and full extension Power

`ExtensionSeparation.separationName` now exposes its constructed raw name;
`separation-name-bound`, `separation-name-source` and
`separation-name-reading` expose its product bound, strengthened source-entry
condition and exact quotient membership. The public full Separation operation
is unchanged. `source-value` is available for the next actual consumer.

`ExtensionPower.SubName` is an actual finite predicate saying that each raw
entry in s strengthens some source entry of t. Its exact formula reading and
`source-value` prove that the value of s is a subset of the value of t.
For any named subset s, `normalize` takes the actual Separation name for
the formula saying that a member of t belongs to s. Its value is exactly s,
its raw entries are in A times B, and each entry satisfies `SubName`.
The proof uses the supplied subset relation and quotient extensionality,
without a recursive valuation or representative selection function.

`pool A` is the actual ground Power realizer on the actual Cartesian product
A times B. It is not an ambient powerset of all host predicates or names.
Each member of this pool has the proved raw product bound; `adjoin-support`
therefore makes A united with the pool an actual support for all candidates.
The finite `powerFormula` selects pool members satisfying `SubName` and places
them at a chosen accepted coefficient. Comprehension over the constructed
pool support proves that `powerName` is a valid name.

`power-name-reading` identifies membership in this name's value exactly with
the ordinary subset relation to t's value. Forward membership uses its finite
entry reading and `sub-name-value`. Reverse membership retains a representative
in truncation, normalizes it into the pool and supplies the actual entry at
the accepted coefficient. Support witnesses and the generic's inhabited
accepted-condition witness also remain truncated. Extensionality makes the
final set realizer unique, so `power-at-name` and `hasPower` can eliminate
those truncations into the required contractible type.

`K11.LGeneric.OnPositiveOrder.model-power` consumes `hasPower` with the actual
constructed ground operations and enumerated generic. This full generic
Power proof adds no extension Power/Collection assumption, arbitrary
`MemberImage`, host powerset, representative selector, external membership
accessibility or host AC/DC/BPI/Zorn. It uses the existing explicit LEM and
actual coded generic meetings. The historical/current extension adapter,
Boolean top-value supplier and K13 ordinary-ultrafilter truth remain separate
obligations.

## Canonical name pairs and actual elementary extension operations

`NamePairs.PairName` states the exact raw members of a weighted pair root:
an ordered entry for either child, at any coefficient in B. `pairNameAt`
is an actual finite formula for this predicate, with its proved reading.
`pairRoot` is the ground Cartesian product of the ground unordered pair
of the two children and B. Its exact member and entry readings use actual
ground Pairing and Kuratowski-pair injectivity. `pair-root-name` obtains
the children's common support in truncation, then applies the proved raw
product-bound construction. The root itself has no support parameter and
does not depend on a generic or an accepted-condition selection.

`OrderedName` and `orderedNameAt` form the Kuratowski pattern from three
weighted pair roots. `orderedRoot` constructs these actual sets, proves the
finite predicate, and obtains name validity by composing the pair-root
validity proofs. These are actual general name operations, not finite images
of arbitrary host functions or externally well-founded recursions. No
generic filter, L, countability, choice or Boolean algebra is needed.

`ExtensionOperations.emptyName` applies ground Separation with falsity to B
and uses the proved empty-name validity theorem. The actual generic entry
reading shows that its value has no members. `hasEmpty` supplies unique
existence using quotient extensionality. No ground Empty input is needed
in this construction, since its actual Separation source B is already given.

`pairName` consumes the canonical all-condition root. Its value contains
exactly the two child values. Forward membership uses the raw pair-entry
reading and equality/path coherence of the valid-name subtype. Reverse
membership uses the generic's inhabited accepted-coefficient witness within
truncation. `hasPair` lifts arbitrary quotient inputs by their truncated
representatives and extracts only the unique final realizer. `orderedName`
composes the same operation; `ordered-name-value` proves the actual quotient
Kuratowski-pair predicate, including the singleton, inner pair and outer pair.
This supplies a shared name constructor for the later graph constructions.

`unionFormula` is a finite existential asserting that one condition strengthens
an entry of the source name and an entry of that child name. `unionName` is
actual relation comprehension on the source's closed support times B.
Forward membership uses the finite source predicate to prove that the
intermediate child is a valid name, then applies `source-value` twice.
Reverse membership uses the two actual entry readings, generic directedness
and two applications of the support-entry bound. These supply an actual entry
at the common accepted strengthening. `union-name-reading` is exactly the
ordinary union-membership predicate. `hasUnion` retains support and source
representatives in truncation and extracts the unique final set realizer.

The actual L-derived client exposes `model-empty`, `model-pair` and
`model-union`; its existing Separation, Power and all-formula truth APIs are
retained. These proofs take the existing generic and explicit LEM, without
adding extension-axiom fields, `MemberImage`, host choice, representative
selectors or external membership accessibility. They are generic-quotient
operations; Boolean top values and ordinary-ultrafilter consumers still need
their own proofs.

## Finite ground induction and actual ordinary extension Foundation

`EntryInduction.MembershipInduction` is explicitly restricted to unary finite
ground formulas. `memberFormula` uses actual finite variable renaming and has
the exact reading that all members satisfy its input formula. The finite
`inductionSentence` expresses the implication from an inductive predicate to
its universal truth. This interface does not quantify over arbitrary host
predicates or carry accessibility data.

`entry-induction` strengthens the input predicate to assert its truth at a
set, its members and members of its members. For a weighted entry, the raw
child is reached through the entry code, its singleton and that singleton's
member. Three actual membership hypotheses therefore prove the child case.
Ordinary finite membership induction applied to the strengthened formula
supplies the resulting entry induction. `entry-minimum` applies it to the
finite negated-membership formula for an actual nonempty set D; explicit LEM
then gives truncated existence of an entry-minimal member. No raw-name
well-foundedness or external minimum selector is inferred.

The first `LGroundOperations.membership-induction` implementation transferred
an actual induction sentence from L's external `regularityL` proof. It is now
replaced by the general ordinary-ZF construction below, which uses the ground's
own internal omega, recursive graphs, transitive hulls, Separation and Foundation.
Its finite formula interface and existing LEM budget are unchanged. Neither
the ground interface nor the generic quotient returns external well-foundedness.

`ExtensionFoundation` defines actual finite formulas for a possible member
below a condition and for a minimal name: a valid name whose membership in
the source is forced, with forcing-negated source membership for every child.
Below any strengthening of an accepted source-entry coefficient, ground
Separation constructs the possible-member set inside the source's closed
support. The actual source entry witnesses its nonemptiness. `entry-minimum`
then supplies a minimal possible member, and the support bound makes it a
valid name. A hypothetical child still possible below its witnessing condition
would belong to the same ground set, contradicting the internal minimum.
This proves actual density of the finite minimal-name predicate.

Actual defined-predicate generic picking meets that dense predicate. Its
forced membership gives a member of the source's value. If another source
member belonged to that member, the generic entry reading and directedness
would give a common accepted condition forcing the forbidden child's source
membership. The proved membership lower law gives the contradiction.
`hasFoundation` retains supports, entry witnesses, representatives and the
final minimum in truncation. It returns exactly ordinary first-order
Foundation for every nonempty quotient set, not `WellFounded` data.

`K11.LGeneric.model-foundation` consumes the actual constructed ground
induction supplier and enumerated generic. The general `ExtensionFoundation`
interface still takes finite ground membership induction explicitly; its
derivation from the accepted general ordinary ground ZFC profile remains an
integration obligation. This input must not be silently added to the original
ground contract. The actual L-derived client adds no hypothesis. The common
ordinary-theory package is supplied below; the historical/current adapter,
Boolean top values and K13 ordinary-ultrafilter truth remain separate obligations.

## Actual ground Collection, collected name supports and full extension Collection

`Collection.collectionSentence` expresses the ordinary binary Collection schema
with actual finite binders. Its exact reading works with arbitrary constant
domains and interpretations. The collecting set and individual witness fibers
remain truncated and are not asserted unique.

`K10.LCollection.hasCollection` places the source in its actual constructible
stage; transitivity puts every source member there. `indexEnv` presents each
member as a one-entry environment. The existing `Single.Fstep` and `pickLand`
bound its least answering stage uniformly over all those environments.
`pickWitness` gives a truncated witness in the answering stage, and
`Lset-mono` puts it in the common larger stage. The actual `LsetS` is therefore
a Collection witness. This uses existing LEM and stage operations, not
functional Replacement applied to nonunique witnesses or a new axiom on L.

`K11.LGroundOperations.hasCollection` maps the finite relation's constants
into L, proves the whole Collection sentence with this supplier, and transfers
that sentence through actual all-formula correspondence. Constant relabelling
and finite renaming identify the exact readings on both sides. The constructed
ground receives formula-indexed Collection without selecting its witnesses.

`NameFamilies.family-support` applies finite Collection on an actual internal
set of valid roots. Its finite relation requests a support containing the
input root. The collected set may contain extraneous objects, so Separation
retains only actual valid supports. Their Union contains every original root.
Each entry and its child remain within one of those supports, hence within
the Union. This constructs a common closed support without a host image or
an arbitrary support-selection function.

`ExtensionCollection` adapts the pinned reference's actual
[Collection proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Collection.lean)
and conditional witness relation in
[name construction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Names/Construction.lean).
For an input pair of a source-support name a and condition p, the finite
relation requests a valid name v such that any valid name forcing the body
at p implies that v forces it there. Excluded middle on truncated witness
existence proves this relation total. An existing witness suffices in the
positive case; the constructed empty name handles the case with no witness.
This is total existence, not a selector. Ground Collection on the actual
Cartesian product supplies T; Separation retains valid names F, and
`family-support` constructs their common closed support. Comprehension names
the members of F with an accepted coefficient, retaining all these bounds
and witnesses in truncation.

For each source-value member, the entry reading gives an accepted coefficient.
The extension totality hypothesis gives a truncated body witness, whose
representative and generic truth give a forcing condition. Directedness
strengthens both accepted conditions; formula regularity lowers the body.
Collection at the actual ordered pair of the source child and this
strengthening supplies a collected valid witness. Pair injectivity identifies
the relation's parameters. Its conditional clause yields the body, generic
truth transfers it to the extension, and comprehension supplies membership
in the collecting name's value.

`named-collection` covers arbitrary prescribed constant interpretations.
`hasCollection` lifts every literal-carrier binary formula and source
representative in truncation and transports their exact readings. The actual
L-derived client consumes it as `model-collection` without a new hypothesis.
The facade preserves earlier operations and Foundation; its finite induction
input is inherited by that Foundation component. No extension Collection
field, unique collecting-set claim, global witness/representative selector,
host choice or quotient external accessibility is used. The common theory
assembly is supplied below; ordinary-ground capability derivations and
historical/current Collection adapters remain required.

## Actual set-coded well-orders, minimum selection and generic Choice

The pinned reference's
[minimum selection proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Maximum/Selection.lean)
separates the possible enumeration indices in the ground, takes their least
index, and strengthens to force membership. Its
[Choice proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Choice.lean)
collects these minimum-member conditions into a transversal name and proves
uniqueness independently of the target name's presentation. The native proof
uses the same possible-candidate/minimum/density argument directly over a
ground-coded strict well-order of the closed source support. It needs no
ordinal enumeration graph or selected name function.

`WellOrder.WellOrder A W` expresses irreflexivity, transitivity, comparison
and a minimum for every nonempty internal subset of A. The induced relation
on A is `Entry x y W`; W may encode an order on a larger stage. The property
does not require or return host accessibility or minima of arbitrary host
predicates. `wellOrderSentence` and its readings make the entire existential
statement a finite formula.

`K10.LWellOrder.OnSet` reuses the actual existing `Bound.orderL` graph and
`boundOrder`. `entry-ambient` identifies the native finite pair reader with
the production `appAt-adequate` interpretation. Actual stage bounds place
source members in that stage; `orderL-fill` and `orderL-rep` give both order
directions. The existing order laws prove the three strict-order clauses.
For a nonempty internal D contained in A, `definedCell` supplies the formula
`var zero ∈̇ con D`, its environment and exact reading to `leastOfFormula`.
Its unique least witness proves the internal minimum clause. Only the
existing LEM is used. `LGroundOperations.hasWellOrder` transfers the whole
actual sentence through elementarity, without transferring host accessibility.

`MinSelection.MinMember` requires that the candidate belongs to the support,
that the condition forces its membership, and that no earlier support member
can be forced into the target below that condition. Its actual finite code
has an exact reading. Separation constructs the possible-candidate subset
below each strengthening. The supplied internal minimum picks a member of
that subset; its possibility gives a further condition forcing membership.
An earlier possible candidate would belong to the same subset, contradicting
minimality. This proves density. Order transitivity and atomic regularity
prove the corresponding strengthening law.

`ExtensionChoice` comprehends the actual binary selection predicate on the
closed source support times conditions. A selected entry simultaneously
witnesses a family member and the minimum predicate for that member. Generic
entry readings, support closure, minimum density and directedness prove that
the transversal meets each nonempty family member. To prove uniqueness,
decode another chosen entry. Pairwise disjointness identifies the two target
values. Compare the raw candidates in the support well-order: equal roots
have equal values; in either strict branch, atomic generic truth and a common
strengthening force an earlier candidate into the same target, contradicting
the minimum predicate. This handles distinct names presenting the same value.

`Choice.choiceSentence` has the exact ordinary transversal-axiom reading.
`hasChoice` covers every literal-carrier family, using only truncated
representatives. `unique-intersections` additionally returns `isContr` for
each intersection fiber. It eliminates truncation into `isPropIsContr` and
uses proved uniqueness plus equality reflection, never a host selector.
`K11.LGeneric.model-choice` and `model-choice-unique` consume the actual ground
supplier without a new module hypothesis. The facade retains finite induction
and Collection only for its inherited Foundation and Collection components.

The ordinary-ground-ZFC-to-well-order theorem and historical/current Choice
adapters remain integration obligations. Ordinary Infinity and the common
ZFC package have separate suppliers below. Boolean top values,
arbitrary-ultrafilter truth and the non-CH construction remain open.

## Internal check recursion and ordinary generic Infinity

The pinned reference is the actual
[check syntax](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Check/Syntax.lean),
[partial-graph recursion proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Check/Basic.lean)
and `internal_infinity_l` in the previously mapped extension operations file.
These proofs use finite internal membership induction, rather than external
accessibility. The current native implementation follows this construction.

`CheckSyntax` defines the finite weighted step, partial graph and check relation,
with exact readings. Every child has an output in the graph; every graph entry
satisfies the step. `CheckRecursion.unique` uses the actual finite uniqueness
formula in ground membership induction. Thus graphs agree on common inputs,
and the member recursion can be read independently of the particular graph.
Unions of an internal family of valid graphs remain valid. Adjoining a new root
also remains valid, including the case where its input already has an output.

For existence, finite Collection gathers predecessor graphs and Separation
retains valid ones. Their actual union supplies the child outputs. The next
value is a finite definable subset of the graph range times the singleton label;
the actual Cartesian product is constructed by ground set operations. Adjoining
this value closes the finite induction step. No externally computed recursive
value is inserted into the ground, and no global selector is extracted from
truncated existence. `NameWeights` now constructs the actual range in the
double union of the graph, with a proved coefficient-coordinate bound.
That range is precisely a valid internal support for every checked output.

`CheckProperties` proves the exact labelled entry reading, raw-check injectivity
and ground-membership correspondence, again by finite formula induction and
Kuratowski-pair injectivity. The label is an arbitrary ground object. This
fixed-label construction is not silently identified with the historical
all-condition check interface; that comparison remains required.

`Infinity` defines the ordinary finite inductive-set sentence, with exact Empty,
Successor and Inductive readings. Its general chain adapter converts an actual
numeral-chain/omega specification into this ordinary axiom. `K10.LInfinity`
instantiates the adapter with existing L numeral and omega theorems, using only
the original LEM. Elementarity supplies the same sentence in the constructed
countable ground.

`ExtensionInfinity` chooses an accepted label inside the final truncated
existential. Its exact checked-value member reading transfers a ground empty
element and each ground successor to the checked inductive set's value.
Uniqueness of raw checks aligns presentations without selecting names globally.
This gives ordinary generic Infinity, without internal Choice, external ground
accessibility or a stronger external-numeral specification. `K11.LGeneric`
consumes the actual supplier as `model-infinity` and retains its Choice exports
through the separate Choice module, with no new public hypothesis.

## Shared ordinary ZFC sentences and actual model packages

`Forcing.AxiomSyntax` defines one constant-free language for the ordinary theory.
Every fixed ZF axiom is a sentence; Separation, Collection and Replacement
range over every pure formula and every finite parameter context, closed by
universal quantification. Infinity and transversal Choice re-export this same
syntax rather than maintain separate copies. The proof-design reference is
the pinned [axiom and schema syntax](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Axioms/Common.lean).
Native finite renaming and constant-mapping laws prove the exact readings.
The ordinary Foundation supplier uses only finite membership induction and
explicit LEM; it returns truncated minima, not host accessibility.

`Forcing.OrdinaryTheory` proves the axiom package from the actual operation
suppliers. Its Replacement instance permits a partial functional relation.
Separation first restricts the source to inputs with an output. Collection
bounds one output for each of those inputs. Functionality and equality
reflection put every related output into that same bound. A final Separation
constructs the exact image of the original source. Collecting sets and witnesses
remain truncated; no global output selector or additional Choice is used.
The `OrdinaryZFC` package records a point, equality reflection and realization,
and every ZFC sentence. It contains ordinary Infinity and Foundation, not the
production record's stronger external-numeral or accessibility fields.

| Module | Actual supplier or consuming endpoint | Assumption boundary |
| --- | --- | --- |
| `Forcing.AxiomSyntax`, `Forcing.OrdinaryTheory` | All fixed axioms and every finite-parameter Separation/Collection/Replacement instance; exact schema readings and partial-functional image proof | Actual operations, equality coherence, ordinary Infinity/Foundation and separate Choice |
| `Forcing.Foundation` | Ordinary nonempty-set minimum existence from finite membership induction | Explicit finite induction and LEM, not quotient accessibility |
| `Forcing.StrongTheory` | Existing strong-model operations, ordinary chain Infinity/Foundation and transversal Choice converted to the common theory | Strong model and an explicit actual Collection supplier; this does not derive every capability from arbitrary ordinary ZFC |
| `K10.LOrdinaryZFC` | Existing `L⊨ZFC` and actual `LCollection` supply every common axiom, an inhabited carrier and equality coherence | Only existing `LEM (ℓ-suc ℓ)` |
| `K11.LGroundTheory` | Every common sentence transferred to the actual L-derived transitive ground; its ordinary ZFC package has an actual point and equality coherence | Existing elementarity and L suppliers; empty-domain constant interpretations are identified by function extensionality |
| `Forcing.ExtensionTheory`, `K11.LGeneric` | General actual generic suppliers assemble the complete ordinary theory; actual client exports `model-zf`, `model-zfc` and `model-ordinary-zfc` | Existing ground operations, finite induction/Collection, ordinary Infinity, internal well-orders, coded order, actual generic and LEM; no new L-client hypothesis |
: Shared ordinary theory suppliers, actual consumers and their assumptions

The strong-model conversion uses external regularity only to supply finite
membership induction in that adapter. Its Choice proof converts existing
contractible intersection fibers under the original truncated choice-set
existential. The generic package instead consumes the already proved ordinary
extension Foundation and Infinity. Neither direction infers external quotient
well-foundedness or a global representative/choice function. The actual L
landmark statements, production sources and historical interfaces are preserved.

This closes the current ordinary ZFC sentence assembly for L, the constructed
ground and its generic extension. It does not close the general ordinary-ground
capability derivations, historical/current correspondence, Boolean top values,
concrete Cohen/preservation supplies or ordinary-ultrafilter/fullness branch.

## Ordinary ZF sentences supply general ground operations

The common pure theory and the existing forceable formulas initially use
different constant domains. [ParameterSyntax](../active/current/Forcing/ParameterSyntax.agda)
closes that gap constructively. Structural recursion collects every constant
occurrence into a finite vector and produces a formula over its finite index
set, with a literal decoding path. Repeated constants need no deduplication or
equality test. Finite index embeddings merge vectors across every term/formula
constructor. Moving those finite constants after the original free variables
produces a constant-free formula; quantifier recursion preserves the environment
order, including the bound term of both bounded quantifiers. The exact reading
identifies pure satisfaction on the concatenated environment with satisfaction
of the original formula under any prescribed constant interpretation.
No carrier enumeration, representative choice or classical assumption is used.

[OrdinaryOperations](../active/current/Forcing/OrdinaryOperations.agda) consumes
`ModelsZF` and equality reflection. Extensionality gives uniqueness of realizers;
fixed axiom sentences supply truncated existence for Empty, Pairing, Union and
Power. The proof eliminates truncation only into the proposition that a realizer
type is contractible, using the existing `setOf-unique`. Separation uses the
finite parameter presentation, the universally closed schema and its exact
reading to supply the unique realizer for every original formula. Collection
uses the binary presentation and the corresponding schema reading to bound
witnesses for every input in the source. This works for arbitrary constant types
and interpretations, not just literal carrier constants. Collecting sets and
related output witnesses remain truncated; no collecting-set uniqueness or
global selector is asserted. Ordinary Infinity and Foundation are read from
their fixed sentences. The `FromZFC` facade reads these operations and transversal
Choice directly from the common inhabited equality-coherent model package.

The pinned reference's [Collection semantic interface](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Collection.lean)
uses universal closure to recover each finite-parameter Collection instance.
Its [closed-environment proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Definitional/Project/ClosedEnv.lean)
separates bound-environment dependence from unused free assignments. These are
proof-design references. Bedrock supplies its own finite constant presentation,
exact parameter reading and safe truncated-existence conversions.

The actual consumer is [LGroundTheory](../active/current/K11/LGroundTheory.agda).
Its equality maps and ordinary sentence proofs now precede the operation
adapter; its point is the resulting unique empty-set realizer.
`LGroundOperations` uses these general set operations, Separation, Collection
and ordinary Infinity, preserving the names used by `LGeneric`.
The former L-specific description/realizer and Collection-transfer proofs are
replaced by the common adapter. The actual client passes without a new module
hypothesis. At this set-operation checkpoint its finite membership-induction
and internal-well-order suppliers were still separate L-derived constructions;
the later sections below replace both with general ordinary-theory derivations.
This checkpoint closes the native ordinary-ZF set-operation and literal-
Collection capability derivations. It does not identify historical/current
profiles, infer external well-foundedness from Foundation, or supply the concrete
Cohen/Boolean/ordinary-ultrafilter endpoints.

## Internal omega and bounded formula membership induction

The pinned [ordinary natural-number construction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/Natural.lean)
constructs the least inductive set by separating the elements belonging to every
inductive set, then uses Separation and minimality for natural induction.
The [membership-induction proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/MembershipInduction.lean)
first constructs a transitive hull along the model's own omega and separates
counterexamples inside that hull. These proofs motivate the next native general
capability derivation. Bedrock does not copy the reference's choices of unused
free assignments or assume an external enumeration of internal naturals.

[OrdinaryNaturals](../active/current/Forcing/OrdinaryNaturals.agda) consumes only
the common ordinary ZF theory and equality reflection/realization. Actual Empty,
Pairing and Union construct a canonical empty set and set successor, with exact
membership laws and uniqueness. Separating from an Infinity witness the elements
belonging to every inductive set produces a least inductive set. Extensionality
proves its uniqueness; contractibility extracts the actual omega from truncated
Infinity without selecting an arbitrary witness. `naturalAt` has an exact
semantic reading for every constant interpretation. The actual omega belongs
to the carrier and is included in every internal inductive set.

For any formula and any prescribed constant interpretation, Separation inside
omega constructs the set satisfying that formula. If its predicate holds at
the canonical empty set and is preserved by successor, that set is inductive;
leastness yields the formula at every member of omega. This proves the genuine
internal formula-induction schema. It derives transitivity of omega and each
of its members, and truncated predecessor witnesses for nonempty internal
naturals. Ordinary Foundation rules out self-membership. Externally indexed
numerals have actual membership proofs, but no theorem here claims they exhaust
omega, or supplies an enumeration, external accessibility or host-predicate
induction. The construction and natural induction do not use LEM or Choice.

[Transitivity](../active/current/Forcing/Transitivity.agda) owns the common finite
transitive-set formula and its exact reading.
[BoundedInduction](../active/current/Forcing/BoundedInduction.agda) proves formula
membership induction inside any internal transitive set. It uses ordinary ZF,
equality reflection and explicit LEM: Separation gathers counterexamples,
Foundation supplies a minimal one, and transitivity keeps its predecessors
inside the same bound. This works for arbitrary constant interpretations and
finite formulas, not arbitrary host predicates. It supplies the bounded
induction needed to compare internal recursive graphs over omega.

Actual L, the constructed transitive ground and the ordinary generic quotient
consume the new `FromZFC` facades. `K11.LGeneric` exposes `model-omega`,
`model-omega-natural` and `model-natural-membership-induction` without a new
hypothesis. The latter is bounded to the model's own omega and does not imply
external quotient well-foundedness. The actual transitive-hull and unbounded
finite-formula membership-induction suppliers are now constructed in the next
section, without adding a hull capability to the original ground profile.

The operation adapter now has an explicit `abstract` proof boundary, and the
least-natural-set supplier is also abstract. These boundaries preserve the
statements and proof terms while preventing repeated expansion of truncated
unique-realizer constructions. Initial transparent checks showed severe CPU
and memory growth; after the boundary change, the same proofs and actual
consumers pass the safe checker in seconds at the unchanged heap budget.
Fresh commands and the deliberately interrupted draft checks are recorded in
[VALIDATION](VALIDATION.md).

## Internal recursive graphs, transitive hulls and general membership induction

The pinned [recursive-sequence construction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/Recursion.lean)
collects compatible predecessor graphs and assembles a sequence by Union. Its
`recursiveSequence_exists` separates the actual recursion-existence predicate
and uses internal ordinal induction. The
[transitive-hull proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/MembershipInduction.lean)
uses that sequence on internal omega and applies Foundation to separated
counterexamples. Native bounded formula induction already works on any internal
transitive set, so the corresponding recursion can be supplied before a complete
internal ordinal library. This preserves the ordinary-ground induction target.

[GraphOperations](../active/current/Forcing/GraphOperations.agda) shares the
actual graph range, Union entry readings, insertion and ordered-entry insertion
law. Existing `CheckRecursion` now consumes these same operations, preserving
the public Union-entry helpers and private insertion helpers. The hull and check
constructions share their actual set realizers rather than duplicating them.

[RecursionSyntax](../active/current/Forcing/RecursionSyntax.agda) defines finite
formulas for predecessor-domain coverage, recursive graphs, checked outputs,
uniqueness and existence, with exact semantic readings. A graph contains only
ordered entries whose indices belong to the specified internal bound. Each
entry carries predecessor coverage and the prescribed finite operator formula.
The operator contract states truncated totality, invariance under compatible
predecessor graphs and functionality. It is a hypothesis of the general recursion
theorem, discharged by the actual hull operator below.

[BoundedRecursion](../active/current/Forcing/BoundedRecursion.agda) consumes
ordinary ZF, equality reflection/realization, explicit LEM and an internally
transitive bound. Bounded induction of the finite uniqueness formula compares
any two recursive outputs: the predecessor hypotheses make the two graphs
compatible, relocation moves their values to one graph, and functionality
identifies the outputs. Union preserves recursive graphs because their entries
agree wherever domains overlap. Insertion adjoins the next root and preserves
every earlier step using the same uniqueness proof.

Bounded induction of the finite existence formula then constructs each root.
For its predecessor set, ordinary Collection collects actual partial graphs;
Separation removes irrelevant collected objects, and Union combines the good
graphs. Their actual entries cover all predecessors. Operator totality supplies
a next value in truncation, and insertion supplies its checked root. A final
Collection/Separation/Union over the whole bound returns an internally coded
recursive graph covering it. This does not recurse on a host accessibility proof,
select a graph for each predecessor globally, or assert the full ordinal
transfinite-recursion interface.

[TransitiveHull](../active/current/Forcing/TransitiveHull.agda) supplies the
actual finite operator for a source a. At index i its value contains a and the
members of members of graph values at predecessor indices j in i. Separation
restricts the actual graph range to those indices; two Unions and insertion
construct the value and prove its exact membership reading. Predecessor coverage
and compatibility prove relocation, and extensionality proves functionality.
All three operator fields are proved from actual operations; no hull, recursive
image or witness-selector field is added to the ordinary ground theory.

The bounded recursion theorem is instantiated at the actual internal omega.
The Union of its graph range contains a by the entry at the canonical zero.
If z occurs in the value at index i and y belongs to z, the recursive value at
the actual successor of i contains y. Omega's successor closure supplies that
entry; the successor membership law identifies i as a predecessor. Therefore
the Union of the range is transitive. Every source has a containing transitive
hull, with the hull and recursive graph retained in truncation. Nonstandard
internal naturals cause no extra assumption or missing case.

[OrdinaryInduction](../active/current/Forcing/OrdinaryInduction.agda) takes that
actual hull for the target and applies bounded formula induction inside it.
It proves unbounded membership induction for every finite formula and arbitrary
prescribed constant interpretation. Its assumptions are ordinary ZF, equality
coherence and explicit LEM; internal Choice, carrier enumeration, exhaustive
host numerals, arbitrary host-predicate induction and external well-foundedness
are absent. The construction uses ground axioms to derive ground induction
before the generic extension's Foundation proof, so extension axioms do not
justify their own suppliers.

Actual `LOrdinaryZFC` and `LGroundTheory` expose the general `FromZFC` facade.
`LGroundOperations.membership-induction` now consumes it, removing its former
L-specific `regularityL` proof while preserving the interface used by the
extension axiom constructors. `LGeneric` consumes that ground supplier and
then derives its own `model-membership-induction` from the quotient's actual
ordinary ZFC package. The latter theorem covers finite formulas on all quotient
sets, without returning external quotient accessibility or adding a public
client hypothesis. This closes the current ordinary-ground transitive-hull and
finite membership-induction adapter obligations; internal well-orders and the
historical/current bridges remain separate work.

## Internal subset selection and ordinary ordinal foundations

The pinned [Choice construction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Choice.lean)
selects from disjoint tagged rows before using Hartogs-bounded ordinal recursion.
Its [ordinal foundations](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/Basic.lean)
use actual differences and intersections for proper-subset membership and
trichotomy. Its [internal induction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/Induction.lean)
separates formula counterexamples and takes an internal minimum. The native
proofs below implement those constructions in the common ordinary theory.

[OrdinaryChoice](../active/current/Forcing/OrdinaryChoice.agda) constructs the
actual source powerset P, product P times A, and powerset of that product.
Separation selects all rows of ordered pairs with a nonempty internal subset
as first coordinate and one of its members as second coordinate. Pair injectivity
proves disjointness. Ordinary transversal Choice supplies a chosen set inside
truncation; Separation normalizes it to the Union of the rows, excluding extra
entries. Exact finite selector/legal-graph formulas prove that every nonempty
internal subset has one selected member and that every graph entry belongs to
its prescribed subset. Restriction of this graph to an arbitrary nonempty
internal family and its Union constructs its choice-function graph, with exact
finite family-choice readings. The family need not be disjoint. These suppliers
use ordinary ZFC and coherent equality, without LEM or host witness selection.

[OrdinalSyntax](../active/current/Forcing/OrdinalSyntax.agda) gives exact finite
arbitrary-constant formulas for transitivity, membership linearity, internal
subset minima and ordinalhood. Its minimum property quantifies over actual
internal sets, with witnesses retained in truncation.
[OrdinaryOrdinals](../active/current/Forcing/OrdinaryOrdinals.agda) proves member,
transitive-subset, successor and Union closure, proper-subset membership,
trichotomy and internal omega's ordinal theorem. An actual nonempty difference
has a least member, identified with the smaller ordinal by extensionality.
An actual intersection reduces comparison to proper-subset membership; both
proper cases would put that intersection in itself, contradicting Foundation.
These proofs use ordinary ZF and explicit LEM, without Choice or external
ordinal well-foundedness. The public transitive-set/all-ordinal-members criterion
also supports the collapse below.

[BinaryRelations](../active/current/Forcing/BinaryRelations.agda) realizes any
literal-carrier finite binary formula as an actual relation inside a bounded
product, with exact entry and bound readings. `BooleanOrder` now consumes this
same constructor while retaining its public relation and entry readings.
Ordinary ordinal membership orders are actual instances.
[WellOrderInduction](../active/current/Forcing/WellOrderInduction.agda) proves
finite formula induction with arbitrary prescribed constants on any internal
coded well-order. Separation forms its counterexample set; the actual internal
minimum and explicit LEM prove the progressive argument. It does not produce
host accessibility or arbitrary host-predicate induction.

[RecursionSyntax](../active/current/Forcing/RecursionSyntax.agda) now shares the
finite graph, checked-output, uniqueness and existence syntax across a prescribed
finite predecessor relation. Its membership specialization retains the previous
public interface. [DefinableRecursion](../active/current/Forcing/DefinableRecursion.agda)
shares the compatibility, Union, insertion and Collection construction.
Separation constructs each actual predecessor set inside the bound. Actual
bounded formula induction supplies its transitive-membership specialization in
[BoundedRecursion](../active/current/Forcing/BoundedRecursion.agda), preserving
the existing hull consumer. Actual coded-order formula induction supplies
[WellOrderRecursion](../active/current/Forcing/WellOrderRecursion.agda). Each
result is an internally coded complete graph, not an external recursive function.
The general theorem has an explicit finite total/compatible/functional operator
contract; the next construction discharges every field of its particular operator.

The pinned [internal order-type predicates](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/OrderType.lean)
keep predecessor sets and collapse graphs in the object language.
[RecursionRange](../active/current/Forcing/RecursionRange.agda) constructs the
actual range of predecessor values by Separation from the graph range. Its
finite value formula has exact readings. Predecessor coverage and compatibility
prove relocation; extensionality proves functionality. No unproved range,
operator or selector capability is added to the ground theory.

[WellOrderCollapse](../active/current/Forcing/WellOrderCollapse.agda) instantiates
coded-order recursion with that actual operator. Coded-order finite formula
induction proves that every output is an ordinary internal ordinal. Transitivity
of the original order makes each output transitive; prior ordinal outputs and
ordinary ordinal comparison supply its remaining laws. The graph range is also
transitive and consists of ordinals, so it is an ordinal. The graph is functional
by recursive uniqueness, injective by original-order comparison and Foundation,
and preserves and reflects the original order through exact predecessor-value
membership. It therefore gives an actual internal order isomorphism onto that
ordinal range, without host ordinals, external accessibility or internal Choice.

[OrderTypeSyntax](../active/current/Forcing/OrderTypeSyntax.agda) provides finite
collapse, range and order-type formulas with exact readings, including variable
carrier and relation positions. Actual recursive graphs satisfy the collapse
formula, and every graph satisfying that formula converts back to the checked
recursive graph. The actual ordinal range proves order-type existence.
Cross-graph recursive uniqueness and extensionality prove order-type uniqueness.
All graphs and order-type witnesses remain in truncation. These finite formulas
are used by the actual Hartogs construction in the next section.

Actual `LOrdinaryZFC`, `LGroundTheory` and `LGeneric` expose the choice, ordinal,
coded-order induction, recursion and order-type facades without new module
hypotheses. The generic client additionally exposes `model-family-choice`,
`model-omega-ordinal`, `model-omega-well-order`, `model-omega-order-induction`,
`model-omega-recursion` and `model-omega-order-type`. The recursion function
retains its explicit finite operator argument; the order-type supplier uses the
actual predecessor-range operator. The next section constructs Hartogs, bounded
ordinal enumeration and general well-orders using these checked components.
Historical/current ordinal/cardinal and CH/GCH alignment, concrete Cohen and
Boolean/fullness/ordinary-ultrafilter endpoints remain separate obligations.

## Internal Hartogs numbers, ordinal enumeration and general well-orders

The pinned [Hartogs construction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Aleph/Hartogs.lean)
encodes every well-order on a source subset, collects successors of their order
types and takes their Union. Its exact characterization uses ordinal injection
images for the forward implication and inverse order-type maps for the reverse
implication. The pinned [function constructions](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/FunctionConstruction.lean)
supply finite graph proof patterns. The [Choice enumeration](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Choice.lean)
recurses along Hartogs, choosing a remaining source member or a fixed fallback.
These are source-audited proof decompositions; no upstream Lean build or host
choice supplier is used.

[FunctionSyntax](../active/current/Forcing/FunctionSyntax.agda) gives finite
relation, functional, total-function, injection, surjection and cardinal-comparison
formulas with exact readings. [SetFunctions](../active/current/Forcing/SetFunctions.agda)
uses the existing actual binary-relation constructor to realize defined graphs,
then proves function laws from finite totality and uniqueness. Actual inclusion,
restriction and composition graphs supply internally coded injections. No
arbitrary host function graph or image closure is added.
[OrdinaryOperations](../active/current/Forcing/OrdinaryOperations.agda) now also
derives Replacement images of partial functional finite relations for any
prescribed constant interpretation. Finite constant parameterization supplies
the actual ordinary Replacement instance; its unique final set realizer remains
behind the existing safe abstract boundary. This adapter requires neither LEM
nor internal Choice and never selects all output witnesses.

[OrdinalInjection](../active/current/Forcing/OrdinalInjection.agda) takes an
actual internal injection from an ordinal into a source set. It constructs the
image as an actual graph range, the inverse graph by Separation and the induced
order by a finite formula. Ordinal comparison, the original function/injection
laws and minima of actual internal preimage subsets prove all well-order laws.
The inverse graph satisfies the finite collapse and range formulas, giving that
ordinal as the image order type. [OrderTypeFunctions](../active/current/Forcing/OrderTypeFunctions.agda)
constructs an actual inverse injection from any finite-coded order type into a
source containing the original well-order carrier. Graph witnesses remain
truncated. Neither construction assumes external accessibility.

[HartogsSyntax](../active/current/Forcing/HartogsSyntax.agda) supplies finite
well-order-code, order-type-successor-value and exact Hartogs formulas.
[OrdinaryHartogs](../active/current/Forcing/OrdinaryHartogs.agda) bounds the codes
by the product of the source powerset and the powerset of its square. Actual
Separation gathers legal codes. Pair injectivity, order-type uniqueness and
successor uniqueness make the value relation globally partial functional;
the new Replacement adapter collects its successor values. Their Union is an
internal ordinal. Every ordinal admitting an internal injection into the source
belongs to this Union, by its actual image well-order. Conversely, membership
in the Union decodes a successor order type; inverse injection and restriction
supply an internal injection into the source. The result is therefore the exact
Hartogs number, rather than only some non-injecting upper bound.

Ordinary Foundation rules out an injection from Hartogs into the source.
Composition of internal injections then proves initial-ordinalhood; ordinal
comparison proves uniqueness. [CardinalSyntax](../active/current/Forcing/CardinalSyntax.agda)
records this internal initial-ordinal predicate by excluding injections into
proper ordinal members. Identity inclusion proves that every ordinal belongs
to its own Hartogs number and hence has a larger internal cardinal. These proofs
use ordinary ZF, equality coherence and explicit LEM, without internal Choice.
They do not yet identify the new cardinal predicate or first/second Hartogs
numbers with the historical omega-one/two or shared CH/GCH interfaces.

[EnumerationStep](../active/current/Forcing/EnumerationStep.agda) gives an actual
finite recursion operator from the ordinary subset selector. Its residual set
is separated from the source by excluding values at predecessor indices only.
The chosen value comes from that residual, or equals a fixed source member
when the residual is empty. Exact finite residual/step readings, extensionality,
selector uniqueness and predecessor coverage discharge totality, relocation and
functionality of the operator. Restricting the covered values to predecessors
is essential when comparing partial and extended graphs.
[OrdinalEnumeration](../active/current/Forcing/OrdinalEnumeration.agda) recurses
on the source's actual Hartogs ordinal. Every graph value belongs to the source.
If the graph were not surjective, the residual could not become empty and a
repeated output would contradict residual membership. Ordinal comparison would
then make the graph injective, contradicting Hartogs. The empty-source case
uses the actual zero ordinal and empty graph. Thus every internal set is the
surjective image of an internal ordinal. Source members, selectors and recursive
graphs are eliminated only into the final truncated enumeration statement.

[OrderPullback](../active/current/Forcing/OrderPullback.agda) constructs a finite
coded well-order on any set injecting internally into an internally well-ordered
set. Its minimum proof separates the actual image of an internal subset and
uses the supplied internal minimum property; it has no Choice or LEM input.
[OrdinaryWellOrder](../active/current/Forcing/OrdinaryWellOrder.agda) separates
each enumeration fiber inside its ordinal, uses the ordinal's actual minimum
and builds the finite least-preimage graph. Original function uniqueness makes
this graph injective. Pulling back the ordinal's coded membership order proves
`HasWellOrder` from ordinary ZFC and explicit LEM. This closes the general
ordinary-ground-ZFC well-order capability derivation without a host selector,
a host ordinal, external well-foundedness or a new ground capability hypothesis.

Actual `LOrdinaryZFC`, `LGroundTheory` and `LGeneric` consume the function,
Hartogs, enumeration and well-order facades without new module hypotheses.
`LGroundOperations.hasWellOrder` now uses the ordinary-theory adapter, removing
its former L-specific sentence-transfer proof and unused imports. The existing
extension Choice consumer retains its public interface. The ordinary generic
client exposes `model-well-order`, `model-ordinal-enumeration`, `model-hartogs`,
its exact law and non-injectivity, and first/second Hartogs cardinal/bound proofs.
These are actual reusable suppliers for the original roadmap. Historical/current
ordinal/cardinal/CH alignment, forced-function preservation, concrete Cohen and
the Boolean/fullness/ordinary-ultrafilter endpoints remain required.

## Cardinal successors, internal Cantor and finite continuum criteria

The pinned [Aleph basic semantics](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Aleph/Basic.lean)
uses the least strictly larger initial ordinal for cardinal successor.
[Continuum](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Continuum.lean)
uses an internal powerset injection into the first Hartogs ordinal for CH,
recognizes Hartogs from small proper segments and non-injectivity, and derives
non-CH from a sufficiently large real injection. The original Bedrock CH
vocabulary instead says that no set has an intermediate injectability size.
The historical injection predicate also permits additional graph domain points;
the current typed graph predicate does not. The native equivalence below
compares the two finite CH criteria within the current interface. Full
historical/current graph-domain and FOL normalization remains a separate proof
obligation; the historical source files are preserved.

[Coding](../active/current/Forcing/Coding.agda),
[FunctionSyntax](../active/current/Forcing/FunctionSyntax.agda),
[CardinalSyntax](../active/current/Forcing/CardinalSyntax.agda) and
[HartogsSyntax](../active/current/Forcing/HartogsSyntax.agda) now give their
constant-free finite constructions for any prescribed constant domain and
interpretation. New distinctly named constant readings preserve the existing
literal readings and bounded-code contracts. SuccessorCardinal has a finite
formula for initial-ordinalhood, strict membership and leastness.

[OrdinaryCardinals](../active/current/Forcing/OrdinaryCardinals.agda) proves that
an injection from an initial ordinal into an ordinal implies equality or strict
membership. Conversely, an actual identity inclusion supplies either case.
If every proper member of an ordinal injects into a source while the ordinal
does not, ordinary trichotomy and injection composition prove its exact Hartogs
law. The actual Hartogs of any ordinal is the least cardinal strictly above it:
a purported smaller candidate would inject into the original ordinal, violating
its initial-ordinal law. The minimum law and ordinal transitivity rule out two
distinct successors, proving uniqueness. These proofs require ordinary ZF,
equality coherence and explicit LEM, without internal Choice.

[OrderTypeFunctions](../active/current/Forcing/OrderTypeFunctions.agda) now also
supplies the forward injection from a well-order carrier into its ordinal type.
It realizes the finite original-entry graph within the actual typed product;
coverage, range, recursive functionality and injectivity discharge every law.
Together with the existing inverse injection and the actual ordinary-ZFC
well-order supplier, this proves the general Hartogs dichotomy. For any internal
set X and actual Hartogs H of A, either X injects into A or H injects into X.
Ordinary Choice is used only to supply the internal well-order; all order and
graph witnesses remain truncated in the final disjunction.

[PowerSyntax](../active/current/Forcing/PowerSyntax.agda) has arbitrary-constant
finite powerset formulas and exact readings. [Cantor](../active/current/Forcing/Cantor.agda)
uses unique ordinary powersets and actual singleton graphs. It proves singleton
injection into the powerset and uniqueness of powerset realizers. Inspired by
the pinned [Cantor diagonal construction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Cantor.lean),
it separates the internal subset of source points absent from every subset
mapped to that point by a purported powerset-to-source injection. Applying the
injection to this actual diagonal yields a contradiction. This direct negative
form uses no LEM, Choice, external powerset or global inverse selector, and avoids
requiring an additional Cantor--Bernstein conversion.

[Continuum](../active/current/Forcing/Continuum.agda) supplies finite constant-free
CH sentences for both no intermediate injectability size and the internal
powerset-to-Hartogs bound, plus the negative of the former sentence. All have
exact readings under arbitrary constant interpretations. A Hartogs bound
implies the no-intermediate criterion by the general dichotomy and injection
composition. Conversely, apply that criterion to the first Hartogs ordinal:
Cantor and dichotomy supply its injection into the powerset, and its own
non-injectivity eliminates the small alternative. Actual ordinary omega,
powerset and Hartogs uniqueness justify aligning witnesses. Thus the two
current finite criteria are equivalent under ordinary ZFC and explicit LEM.
No ground GCH or exact continuum equality is assumed.

The same module proves the many-reals non-CH criterion and its constant-free
negative sentence. If an internal family injects into the actual real powerset
but cannot inject into the first Hartogs ordinal, a CH bound would compose to
the excluded injection. Omega, powerset and Hartogs witnesses are retained in
truncation and aligned only through uniqueness. The theorem retains those
legitimate application inputs; actual Cohen injection and preservation suppliers
must discharge them before K10 or K14 can be claimed complete.

Actual LOrdinaryZFC, LGroundTheory and LGeneric expose the cardinal, Cantor and
continuum facades without new module hypotheses. The generic client proves
first/second Hartogs successor laws, injection of every proper ordinal segment
of the first into omega, its actual real powerset and powerset-to-omega exclusion,
and the two-criterion equivalence. These are native suppliers for the original
Cohen path, not a final non-CH instance. The production L GCH bridge, historical/
current normalization, concrete Cohen, full Boolean correspondence/top values,
fullness and ordinary-ultrafilter realization remain open.

## Internal finite functions and actual Cohen generic client

[FiniteSets](../active/current/Forcing/FiniteSets.agda) gives exact finite formulas
for model-internal finiteness: an internal set injects into some n in internal
omega. [OrdinaryFinite](../active/current/Forcing/OrdinaryFinite.agda) constructs
an actual insertion injection into the successor of an existing finite bound.
It maps the inserted point to the new last value and retains the old graph
away from that point. Ordinary Foundation excludes collisions with the new
last value. Empty sets, insertions, subsets and countability have actual
suppliers; witnesses remain truncated. The definition and insertion construction
follow pinned [Finite.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Finite.lean),
including its internal rather than external interpretation of finite bounds.

[PartialFunctions](../active/current/Forcing/PartialFunctions.agda) defines a
typed relation with unique outputs, without requiring a value at every source
point. A finite function has a finite graph, matching pinned
[PartialFunction.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/PartialFunction.lean).
Finite defining formulas have exact readings for arbitrary constant domains.
The actual source/value Cartesian product bounds the graph; Separation inside
its ordinary powerset realizes the whole finite-function carrier. The actual
empty function belongs to it. Inserting a typed value at a fresh coordinate
constructs an actual finite partial function extending the old graph, with
exact set/entry readings. Shared GraphOperations, Products and BinaryRelations
provide the actual sets rather than new host-function image assumptions.

[SubsetOrder](../active/current/Forcing/SubsetOrder.agda) constructs reverse
inclusion on any internal carrier by finite binary-relation Separation. Its
typed entry reading proves reflexivity/transitivity. The carrier itself is the
excluded sentinel; ordinary no-self-membership proves positivity for every
condition and the required zero-only law. This does not introduce a least
condition. [FiniteFunctionOrder](../active/current/Forcing/FiniteFunctionOrder.agda)
instantiates that order on the actual finite-function carrier; its empty graph
is the greatest condition. An actual separated set of functions covering a
fixed coordinate is dense when source membership and an available value are
supplied. Fresh insertion proves the missing-coordinate case. Common stronger
conditions give common values; actual generic meetings and directedness give
existence and uniqueness of generic coordinate values.

[Cohen](../active/current/Forcing/Cohen.agda) computes its own internal omega,
empty/successor bits, two-element value set and cardinal-times-omega coordinates.
It supplies the actual order/base/dense sets, and opposite bits have no common
stronger condition. This follows pinned
[Presentation.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Applications/Cohen/Presentation.lean),
with no generic supplied to the construction. The general facades require
ordinary ZF, equality coherence and the existing explicit LEM, not internal
Choice, countability or external accessibility. LOrdinaryZFC, LGroundTheory and
LGeneric consume them without new hypotheses.

[LCohen](../active/current/K11/LCohen.agda) computes first/second Hartogs numbers
in the actual L-derived countable ground, instantiates this Cohen construction
at the second and feeds its actual order/base into the verified enumerated
generic constructor. The client returns the actual ordinary ZFC extension and
proves generic coordinate existence/uniqueness from the original LEM parameter.
It takes no ground, order, generic, MemberImage or host selector argument.
Its not-CH theorem is not yet supplied: native CCC,
real-family names/internal injection and cardinal
preservation remain on the critical path. Historical least-adjoin finite-map
semantics require a proved comparison with the current internal-injection
definition. The ordinary-ultrafilter K14 constructor remains separate.

## Internal omega cardinality, finite avoidance and Cohen row splitting

[OmegaCardinal](../active/current/Forcing/OmegaCardinal.agda) follows pinned
[Omega.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Omega.lean).
At any internal index i in omega, the actual skip graph fixes indices below i
and maps all other indices to their successors. Ordinal transitivity and
successor injectivity prove this graph injective; its range omits i. Finite
formula induction then excludes every omega-to-finite-ordinal injection. If
an injection into successor n hits n, compose it with the skip graph at that
preimage and retarget the resulting actual graph to n. If it misses n, retarget
the original graph. The induction predicate is finitely coded; no assumption
that internal naturals are externally standard is used. ModelsZF, equality
coherence and explicit LEM suffice, without internal Choice. SetFunctions now
exposes its actual composition graph/reading and range retargeting, while
preserving the existing truncated compose endpoint and helper privacy.

[Uniformization](../active/current/Forcing/Uniformization.agda) adapts the
internal fiber-selection argument of pinned
[DependentChoice.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/DependentChoice.lean).
For a bounded total relation from A to B, actual Separation constructs each
fiber as a subset of B. The ordinary Choice selector on nonempty subsets of B
chooses within the fibers. Exact finite fiber/selected formulas construct a
typed unique-valued graph whose entries belong to the original relation.
The formula specialization uses the shared bounded BinaryRelations constructor.
ModelsZF, equality coherence and actual ordinary Choice suffice, without LEM.
Both selectors and the final function graph remain truncated; no host function
or global witness selector is extracted.

[FiniteAvoidance](../active/current/Forcing/FiniteAvoidance.agda) consumes these
actual suppliers. A finite binary formula relates internal indices to members
of a finite set X, with at most one index per member. If every index is related,
internal formula uniformization gives an injective graph from omega to X.
Composing with X's finite-bound injection contradicts the proved omega bound.
Explicit LEM gives a truncated avoided index. The theorem is general in the
internal natural set, finite set and finite formula; it does not use arbitrary
host-predicate Separation or host choice.

[CohenCoordinates](../active/current/Forcing/CohenCoordinates.agda) follows
pinned [Coordinates.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Applications/Cohen/Coordinates.lean).
Its finite row-support formula associates a graph member with the unique
column used by either of two rows. Ordered-pair injectivity discharges the
avoidance theorem's uniqueness input. The resulting column is fresh in both
rows. For distinct rows, inserting zero in the first and then one in the second
gives an actual stronger finite condition in the separated splitting set.
This proves its GlobalDense law. Every actual generic meets this internal
set, supplying a condition and an internal column with opposite bits.

Actual LOrdinaryZFC, LGroundTheory and LGeneric expose all four facades without
new hypotheses. LGeneric derives model-omega-cardinal from its own ordinary
theory. LCohen exposes ground-omega-cardinal and generic-rows-split for its
actual second-Hartogs Cohen generic, using only the original LEM parameter.
This proves condition-level row separation. It does not yet construct the
internal family of real names or its injection into the extension's powerset
of omega. Native CCC, cardinal preservation and the negative CH sentence remain
open, alongside historical/current and full poset/Boolean bridges and K12-K14.

## Internal finite deletion, insertion induction and compatible unions

[FiniteDeletion](../active/current/Forcing/FiniteDeletion.agda) follows the
delete_bound_l and erase_family_l arguments of pinned
[Finite.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Finite.lean).
Exact finite erase formulas construct the actual set X minus a by Separation,
with subset, uniqueness and reinsertion laws. Given an injection of X into
successor n and a member a, its output k is retained in truncation. The new
graph on the erased set maps any old last value n to k and retains all other
values. Injectivity excludes k=n in the moved case and prevents collisions
with unchanged values. Its actual graph injects the erased set into n. No
ordinal, finite-bound membership or Choice assumption is needed by this local
bound reduction, besides ordinary ZF, equality coherence and explicit LEM.

FamilyImage constructs an actual Replacement image of the finite erase
relation. Its exact membership reading quantifies over original family members.
When every member contains a, reinsertion recovers the original set, making
the actual erase graph an injection of the family into its image. This supplies
the reference's family-cardinality transfer, without a host image or selected
representative. The assumption that every source member contains a remains
explicit; deletion is not asserted injective on arbitrary families.

[FiniteInduction](../active/current/Forcing/FiniteInduction.agda) supplies the
reference's finite_ind_l through the ground's actual omega induction. The
induction formula says that every set injecting into the current bound
satisfies the chosen finite formula. At zero, function coverage proves the
source empty. At successor n, an empty source uses the base, while a nonempty
source loses one element and uses the proved bound reduction, then reinsertion.
The theorem accepts any internal natural set through its proved uniqueness.
Constant relabelling supplies arbitrary prescribed constant interpretations.
Neither externally exhaustive naturals nor arbitrary host-predicate induction
is assumed; member and injection witnesses stay truncated.

[FiniteUnions](../active/current/Forcing/FiniteUnions.agda) has exact arbitrary-
constant finite binary-union formulas and actual shared combine operations.
Insertion induction proves the finite-union law: the base union equals the
other finite set; inserting a member inserts the same member into the previous
union. Actual extensionality and set/entry readings supply the equalities,
rather than a new union-realization field. All three FromTheory facades consume
ModelsZF, equality coherence and existing explicit LEM, without internal Choice.

[PartialFunctions](../active/current/Forcing/PartialFunctions.agda) now gives
exact agreement formulas and readings, typed subset closure and finite subset
closure. Agreement after deleting a common encoded entry restores agreement of
the original functional graphs: its coordinate uses functionality, and other
coordinates use ordered-pair injectivity to remain in the erased graphs.
Merge constructs the actual union of two agreeing finite function graphs, with
exact graph/entry readings, both extension laws, typed functionality, finiteness
and actual carrier membership. These adapt agree_restore_l and fn_union_l from
pinned [PartialFunction.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/PartialFunction.lean).

[FiniteFunctionOrder](../active/current/Forcing/FiniteFunctionOrder.agda) consumes
this actual merge graph to prove common-extension, including positivity against
the existing excluded sentinel and both reverse-inclusion order entries. Cohen
re-exports the supplier; LCohen exposes ground-common-extension for its actual
second-Hartogs poset. Actual LOrdinaryZFC, LGroundTheory and LGeneric expose all
three finite facades without new module hypotheses.

Pinned [PartialFunctionCCC.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/PartialFunctionCCC.lean)
uses internal bounded graph-size induction, shared-entry deletion and countable
covers. [CountableUnion.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/CountableUnion.lean)
constructs internal cover/union injections through bounded fiber selection;
[CountablePair.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/CountablePair.lean)
consumes infinite-cardinal arithmetic. These sources are inspected, but their
native product/cover/cardinal arithmetic suppliers and the final native CCC
theorem remain open. The current merge and deletion endpoints do not prove
CCC, the real-family injection, cardinal preservation or the negative CH sentence.
Historical/current and full poset/Boolean correspondence, plus K12-K14's ordinary-
ultrafilter realization, retain their original acceptance requirements.

## Internal union and definable-cover product bounds

[UnionBounds](../active/current/Forcing/UnionBounds.agda) adapts
union_bound_l from pinned
[CountableUnion.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/CountableUnion.lean).
The family and member bounds are separate arbitrary internal sets: if A injects
into kappa and each member of A injects into mu, its actual union injects into
the actual kappa-times-mu product. Neither bound needs to be an ordinal, initial
cardinal or infinite set. The supplied-union/product variant has exact membership
readings; actual-union-bound supplies both actual sets from ordinary ZF.

The first internal formula uniformization selects member injection graphs from
the actual powerset of U times mu. Typed entries and the exact union reading
prove this bound. The second finite formula codes the pair of a member-set's
family index and a source element's selected member index. A second internal
uniformization supplies the actual total graph into kappa times mu. Ordered-pair
injectivity, the family injection, selector functionality and each selected
member injection prove injectivity of that graph. Both selectors, their graphs
and the final injection remain truncated. No host family/image selector or
arbitrary host relation is admitted. Index syntax also has exact readings for
arbitrary prescribed constant interpretations.

[Fibers](../active/current/Forcing/Fibers.agda) adapts fiber_function_l from
pinned [Fiber.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Fiber.lean).
A finite binary formula, source X and index set J determine actual separated
fibers. Their finite defining formula and exact semantic reading construct a
set-coded function from J to Power X through the shared defined-graph builder.
Its actual range is the fiber family, with an exact membership reading. Ordinary
ZF and equality coherence suffice; neither Choice nor LEM is used by this layer.
Literal constant mapping also proves the arbitrary-constant fiber reading.

[SurjectionBounds](../active/current/Forcing/SurjectionBounds.agda) adapts
surjection_bound_l from pinned
[DependentChoice.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/DependentChoice.lean).
It uniformizes the finite inverse-entry formula of an actual internally coded
surjection. Original functionality proves the selected reverse graph injective.
The source, target and reverse graph are actual internal sets; reverse entries
retain their forward-entry correctness. range-bound retargets the actual function
to its actual range and derives the range-to-source injection. This theorem uses
ordinary internal Choice, not host dependent choice despite the upstream file
name; all injection witnesses remain truncated.

[CoverBounds](../active/current/Forcing/CoverBounds.agda) adapts cover_bound_l
from the same pinned CountableUnion source. Actual separated fibers and their
range supply the family; range-bound and injection composition supply its bound
from the given index-set bound. Coverage proves that X is exactly the union of
this family. UnionBounds then constructs an actual injection of X into kappa
times mu. The API admits arbitrary finite formulas and prescribed constant
interpretations, retaining the index and fiber bounds separately. It does not
ask the client to supply a fiber family, its coding function, a host image or
its index injection. LOrdinaryZFC, LGroundTheory and LGeneric consume all four
FromZFC facades without new module hypotheses.

Union and cover compression endpoints compose these actual injections with an
explicit injection from the product into a chosen target. CountableBounds below
now supplies internal omega compression; general larger-target compression
remains an explicit parameter. The inspected
[InfiniteBound.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/InfiniteBound.lean)
and [Aleph/Multiplication.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Aleph/Multiplication.lean)
show the referenced suppliers: product injection, canonical diagonal order,
finite-square bounds and the internal omega-square bound, followed by general
infinite-cardinal self-multiplication where required. Their native proofs are
not supplied by these four modules themselves; the subsequent native layers
now prove countable union/cover. General infinite-cardinal self-multiplication,
Cohen CCC, real-family injection, cardinal preservation, negative CH and the
original K12-K14 realization remain open.

## Internal product injections, finite squares and finite initial orders

[PairProperties](../active/current/Forcing/PairProperties.agda) now derives
unique singleton, unordered-pair and Kuratowski ordered-pair objects from the
actual pairing operation and an explicit extensionality supplier. Decoded pair
witnesses stay truncated; equality reflection and the already checked pair
injectivity supply the coordinate and object equalities. Existing pairing
statements and operations are preserved. [Products](../active/current/Forcing/Products.agda)
adds exact Cartesian-carrier formulas and readings for arbitrary prescribed
constant interpretations; the actual carrier supplies its own Cartesian law.

[ProductBounds](../active/current/Forcing/ProductBounds.agda) adapts the actual
exists_cartesianProductInjection proof from pinned
[Arithmetic/Equinumerosity.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Arithmetic/Equinumerosity.lean),
also compared against the preserved native
[CountableProducts](../active/K7/CountableProducts.agda).
A finite mapped-pair formula and the existing bounded defined-graph constructor
realize an actual injection between products of arbitrary internal coordinate
sets. Two coordinate injections supply totality, functionality and injectivity;
no extra product graph or host image is assumed. Exact entry readings and
arbitrary-constant formula readings are retained. Actual Row constructs the
product of a singleton tag and a source, together with its exact row reading
and actual injective projection back to the source. Ordinary ZF and equality
coherence suffice; neither internal Choice nor LEM is used here.

[OrdinaryFinite](../active/current/Forcing/OrdinaryFinite.agda) adds finite-bound:
injection composition transports finiteness across an internal cardinal bound.
[FiniteProducts](../active/current/Forcing/FiniteProducts.agda) then proves finite
product closure by the already checked finite-formula insertion induction.
The empty-source product is empty. Inserting a source member joins the previous
product with one actual row; row projection bounds that row by the finite second
coordinate set. Exact product, insertion, row and binary-union readings prove
the required set equality, and finite binary-union closure completes the step.
The supplied Cartesian-carrier variant and actual finite-cartesian endpoint
work for any internal natural set through its existing uniqueness theorem.

Every internal natural n is finite by its actual identity injection into itself.
finite-square-bound therefore returns an internal m in omega and an actual
injection from the n-times-n product into m. This supplies the finite-square
obligation used by the inspected omega case of pinned
[Aleph/Multiplication.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Aleph/Multiplication.lean)
without adding ordinal multiplication as a prerequisite of that local bound.
The original source's finite-square proof uses ordinal multiplication; the native
proof reuses current finite induction and union suppliers, preserving the same
required bound. The preserved [FiniteProduct](../active/K8/FiniteProduct.agda)
was also inspected; its finite-powerset route is not needed by this supplier.

[OmegaCardinal](../active/current/Forcing/OmegaCardinal.agda) now recognizes each
finite internal ordinal as a member of internal omega. Ordinal trichotomy would
otherwise give an omega-to-ordinal inclusion or equality; composition with its
finite bound contradicts the actual no-finite-injection theorem.
[FiniteInitialOrder](../active/current/Forcing/FiniteInitialOrder.agda) derives an
actual internal countability bound for any supplied internally coded well-order
whose actual predecessor sets are finite. Its predecessor sets reuse actual
finite-formula Fibers. Existing well-order collapse supplies the actual graph;
an actual inverse graph injects each collapse value into its finite predecessor
set. The value is ordinal and finite, hence belongs to internal omega. The
shared defined-graph constructor then gives the whole carrier-to-omega injection.
Collapse, inverse and final graph witnesses all remain truncated.

This adapts the predecessor/collapse proof decomposition inspected in pinned
[CanonicalPairing.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/CanonicalPairing.lean),
including predecessorSet_equinumerous and the bounded-predecessor-square
argument. The preserved [OmegaPairing](../active/K8/OmegaPairing.agda) was read
as a native reference; its least-cardinal-bound construction is not copied over
the actual current collapse supplier. FiniteProducts, finite ordinal recognition
and FiniteInitialOrder use ordinary ZF, equality coherence and the existing
explicit LEM, without internal Choice, arbitrary host-predicate induction,
external accessibility or externally exhaustive numerals. Its general supplied
well-order and finite-predecessor hypotheses remain explicit; the subsequent
actual canonical pair order supplies both for the omega-square client.

LOrdinaryZFC, LGroundTheory and LGeneric expose all three new FromZFC facades.
LCohen consumes the actual finite-square supplier on its actual ground omega,
without new module hypotheses. These finite results themselves do not supply
the canonical pair order's coded well-order or predecessor-square containment.
The subsequent layer now supplies both and proves omega-square injection and
full countable product/cover. Native Cohen CCC, real-family injection, cardinal
preservation, negative CH and the original K12-K14 realization remain open.

## Canonical ordinal-pair orders and full countable bounds

[OrdinalPairSyntax](../active/current/Forcing/OrdinalPairSyntax.agda) gives finite
maximum, first/second/maximum projection and canonical pair-order formulas with
exact readings for any constant type and interpretation. The order compares
coordinate maxima, then first coordinates, then second coordinates. Its
Kuratowski coding is the existing actual coding. These formulas and the source
proof decomposition follow pinned
[CanonicalPairing.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/CanonicalPairing.lean).
[OrdinalMaximum](../active/current/Forcing/OrdinalMaximum.agda) proves existence,
uniqueness, carrier membership and both coordinate bounds for ordinal members,
plus the two-level lexicographic laws. Only the unique maximum package eliminates
truncation into data; its uniqueness is proved from the actual ordinal's linear
laws and equality coherence. No LEM or internal Choice is an input to this
maximum supplier.

[CanonicalPairOrder](../active/current/Forcing/CanonicalPairOrder.agda) realizes
an actual relation on the actual square of any internal ordinal. Exact entries
agree with the finite canonical formula. Pair injectivity and maximum uniqueness
reduce encoded comparisons to coordinate comparisons; actual pair uniqueness
identifies the equal-coordinate case. These laws prove irreflexivity,
transitivity and comparability. For every nonempty internal subset of the square,
three bounded finite-formula image/slice constructions choose the least maximum,
then the least first coordinate, then the least second coordinate. The supplied
ordinal's internal minimum theorem applies at every step. All selected minima
and final pair witnesses remain truncated. The chosen pair is minimal by the
same three cases of its actual canonical entry reading. This supplies the actual
coded WellOrder, rather than assuming it or externally ordering the carrier.

The same module proves that every predecessor of a pair lies in the square of
the successor of its maximum coordinate. Each coordinate is at most its own
maximum, and every earlier maximum is at most the root maximum; the actual
ordinal's transitivity and actual successor reading give the bound. The root
maximum belongs to the original ordinal, and its witness stays truncated.
Ordinary ZF and equality reflection/realization suffice for the whole relation,
minimum and predecessor-square construction, with a supplied actual ordinal.
No internal Choice, host image, representative selector, host ordinal or
external accessibility is used.

[OmegaProducts](../active/current/Forcing/OmegaProducts.agda) takes any actual
internal natural set. Natural-set uniqueness transports the checked ordinal
supplier to it. The canonical successor-maximum squares are finite by the
current finite products, so actual predecessor sets are finite by inclusion.
FiniteInitialOrder applies the actual well-order collapse and its inverse graph
to obtain an actual injection from the whole omega square into omega. This
endpoint no longer takes a well-order, finite-predecessor or square-injection
hypothesis. Actual coordinatewise product injections followed by actual function
composition supply full internal countable-product closure. Finite injection
bounds also compose with actual natural-to-omega inclusions to give
finite-to-countable closure. The module uses ordinary ZF, equality coherence and
the existing explicit LEM, with no internal Choice or external standardness.

[CountableBounds](../active/current/Forcing/CountableBounds.agda) separately
consumes ordinary internal Choice and the checked union/cover product suppliers.
Their actual graphs now compose with the proved omega-square injection, giving
full countable unions and finite-formula countable covers without a compression
hypothesis. Cover fibers, their family and index graph are constructed internally;
the final theorem supports arbitrary constant interpretations. All injection
graphs stay truncated. This closes the actual countable product/union/cover
suppliers used by pinned
[PartialFunctionCCC.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/PartialFunctionCCC.lean),
whose native bounded graph-size induction and shared-entry deletion are
constructed in the following CCC section. General infinite-cardinal self-multiplication remains a
separate theorem; it is not inferred from the omega-square result.

LOrdinaryZFC, LGroundTheory and LGeneric expose the actual canonical-order,
omega-product and countable-bound facades without new hypotheses. The actual
generic client exports its omega-square and countable-product endpoints.
LCohen exposes actual ground square/product/union bounds and the complete
Countable facade, including definable covers. These countable-bound suppliers
do not alone prove CCC; the following section constructs that theorem. Distinct
internal real-family injection, cardinal preservation and negative CH remain
open. Historical/current and full poset/Boolean correspondence, fullness,
ordinary-ultrafilter truth and the original K10-K14 closure remain open.

## Internal finite-function and actual Cohen CCC

[ChainCondition](../active/current/Forcing/ChainCondition.agda) defines
compatibility by an actual common positive stronger condition, antichains by
compatible members being equal, and CCC by a typed internal injection of every
internal positive antichain into omega. Its finite formulas have exact readings
for arbitrary prescribed constant interpretations. The zero parameter retains
the existing condition convention; the finite-function carrier itself is the
excluded sentinel. This supplies the current internal antichain-countability
predicate, not an unproved equivalence of all historical CCC predicates.

[PartialFunctionCCC](../active/current/Forcing/PartialFunctionCCC.agda) proves
the theorem for any coordinate set X and any internally countable value set Y.
It follows pinned
[PartialFunctionCCC.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/PartialFunctionCCC.lean),
especially fn_bounded_countable_l and fn_ccc_l. The bounded antichain predicate
has a finite defining formula and exact semantic reading. Actual internal
omega formula induction proves every antichain of partial-function graphs
bounded by a fixed internal natural is countable. Bound zero makes every
graph empty and the family subsingleton; an actual constant injection handles
that case, including an empty family.

For the successor step, choose a nonempty graph p only inside the final
truncated injection proposition. Index covering fibers by the actual p-times-Y
product, which the existing finite-to-countable and countable-product suppliers
make countable. Each fiber fixes an entry at a coordinate of p. Actual shared-
entry deletion and finite Replacement produce an image with one lower bound;
agreement restoration preserves its antichain property. The inductive bound
and the actual family-image injection bound the original fiber. If a member
missed all fibers, it would agree with p, hence equal p by the antichain law,
contradicting p's own entry. Actual finite-formula countable covers therefore
bound the successor family. A second cover indexed by internal omega combines
all graph-size bounds, using internal finiteness rather than an externally
exhaustive numeral enumeration.

Actual compatible unions in the existing FiniteFunctionOrder convert graph
agreement to a common positive stronger condition. Thus the theorem proves
CCC for that actual carrier and reverse-inclusion relation. Ordinary ZF,
equality reflection/realization, ordinary internal Choice and the existing
explicit LEM are its hypotheses. No coordinate ordinal/cardinal assumption,
host selector, arbitrary host image, external accessibility, delta-system,
CH/GCH or infinite-cardinal arithmetic theorem is supplied. Nonunique graphs,
points and indices stay under propositional truncation; FromZFC derives the
Choice input from the ordinary theory.

[CohenCCC](../active/current/Forcing/CohenCCC.agda) constructs the actual
inclusion of Cohen's two bits into internal omega and specializes the general
theorem to the existing coordinate product, carrier and relation. It accepts
any supplied coordinate cardinal parameter; no new CCC or bit-countability
hypothesis enters. LOrdinaryZFC, LGroundTheory and LGeneric expose the general
and Cohen facades without new hypotheses. LCohen exports ground-cohen-ccc
for its actual ground second-Hartogs Cohen poset, using only its existing LEM
parameter. These are actual suppliers and a concrete consuming endpoint.

Distinct internally coded real names/family/injection, cardinal preservation,
the actual negative CH sentence, historical/current finite-map/CCC agreement,
Boolean completion transfer and full poset/Boolean correspondence remain
required. Fullness, ordinary-ultrafilter existence/truth and the original
K10-K14 model contract remain open. CCC is reusable input to those later
arguments; it does not establish their conclusions.

## What remains on the critical path

The new Boolean-value graph is an actual internally definable output. It is
not yet the graph of the preserved Boolean evaluator. The next required proofs
identify its actual aggregated-weight Boolean clauses with the historical
evaluator, supply the actual native Cohen completion and the remaining
name-construction/weighted-family consumers. The generic entry-value,
extensionality, finite compiler and all-formula generic truth theorems are now
supplied above. The direct generic truth proof consumes actual coded dense
sets; agreement with the separate Boolean presentation remains required.
Valid names now have an actual general common-support supplier; constructing
the particular names required by Cohen and the extension axioms remains work.

For the remaining families, use ground Separation/Collection to construct each
particular image needed by K3-K5 and the K7/K9 consumers. This report does not
justify arbitrary `MemberImage`, arbitrary host Boolean-value families or extending
the ground contract with external subclass closure. The native generic full
Separation, Power, Empty, Pairing and Union suppliers are now constructed above.
Ordinary Foundation is also constructed using explicit finite ground induction,
with an actual L-derived supplier. Full ordinary Collection is also constructed
from actual finite ground Collection and collected name-family supports, with
an actual L-derived supplier. Ordinary transversal Choice and its contractible
intersection fibers now have actual L-derived suppliers as well. Ordinary
Infinity and the complete current ordinary-theory package are constructed above.
Historical/current correspondence, CCC preservation, K10's two endpoints,
full K11 integration and K12-K14's
ordinary-ultrafilter branch remain required by the original roadmap.

The general ordinary-ground-ZF adapter to finite membership induction is now
proved through actual internal recursive graphs and transitive hulls. Its
explicit finite-formula scope is preserved by the actual Foundation client;
host `WellFounded` cannot replace an ordinary quotient axiom or be silently
added to the original general ground contract.
The ordinary-ground-ZFC-to-literal-Collection capability adapter is now proved
from the common ordinary theory above. The historical/current Collection bridge
remains open; the finite capability is derived rather than silently added as a
new assumption of the original ground profile.
The ordinary-ground-ZFC-to-well-order supplier is now proved and consumed,
including replacement of the actual ground's former L-specific transfer proof.
Historical/current Choice bridges remain open under the same acceptance
discipline.

The target axiom package remains ordinary first-order ZFC. Current production
`isZFModel.regularity` supplies external membership accessibility, while its
Infinity field identifies exactly the externally indexed numerals. Neither
strong field follows merely from generic formula truth or internal Foundation
and Infinity in an arbitrary quotient. The new ordinary-theory package
preserves this distinction; remaining general adapters and Boolean consumers
must preserve it as well without changing the production L landmarks.

## Verification boundary

The named runner and fresh acceptance evidence are recorded in
[VALIDATION.md](VALIDATION.md) and
the retired per-run ledger. These checks
use the isolated worktree's current production sources and pure interfaces.
They do not recheck the historical 88 endpoints or the full production Origin
closure, and do not establish a final ordinary model of ZFC plus not CH.


## Checked generic Cohen family and CCC covering suppliers

CheckForcing proves ground membership/equality reflection through finite-formula
membership induction. GroundEmbedding constructs the actual canonical check
embedding, with member coverage and pair/entry transfer. GenericFunction builds
the internally supported generic-union name and proves exact entry provenance
and functionhood. GroundNaturals preserves any explicitly supplied internal
omega using target difference/Foundation and source predecessor laws.

CohenFamily now consumes these suppliers, constructs each row by target
Separation, obtains the set-coded family graph and proves its internal injection
into the actual power of the embedded ground omega. Exact member coverage and
the general omega theorem show that this is the target natural set. Distinct
old indices force a zero/one disagreement in a common row; functionhood,
check injectivity and distinct ground bits exclude that disagreement. The index
set is arbitrary, and genericity is an explicit legitimate library hypothesis.
No new host selector, accessibility or ground GCH assumption is added.

QuotientPresentation proves equality of descended membership interpretations
from their readings at value representatives. Its elimination stays inside
propositions and preserves the carrier/equality interpretation. CohenFamily
uses this general interface to transfer member, pair and function certificates
between its graph-construction and full-ZFC presentations. PairProperties
exports pair-to-pair uniqueness, avoiding a canonical pair in the caller's type.
The resource-critical classical split uses a local Dec function rather than
with-abstraction over the complete forcing context. The subsequent complete
148-module regression passes, including the actual LCohen client.

Concrete prefixes isolate the former expansion at Generic, before the family
module. Four unused eager extension-level forcing forwards in LGeneric are
removed; the general libraries and source-ground adapters remain. Cardinal
objects retain exact Hartogs readings, and the supplied generic retains its
actual enumerated-chain filter reading. Blanket ExtensionTheory opacity remains
reverted. Both the actual client and the general family pass at the fixed heap.

PossibleValueSyntax supplies finite value, collision and possible-preimage
formulas with exact readings and strengthening laws. PossibleValueTruth proves
that generic truth of the value formula is exactly an entry in the actual
quotient graph, in both directions. It uses checked-name validity, canonical
old ordered pairs, target pair uniqueness and actual membership truth.

CCCFibers internally uniformizes conditions for possible preimages. Exclusion
of collisions makes compatible chosen conditions determine the same preimage;
the actual range is therefore an antichain, and the chosen function is
injective. Composing its graph with the given chain-condition bound proves the
fiber bound. That bound is arbitrary; an internal natural set is not required.

CCCSetCover derives collision exclusion from an actual target injection,
obtains a collision-free condition by the proved generic decision theorem,
separates the old covering set and applies the actual internal cover theorem.
Directedness and value strengthening prove target coverage. Separate index
and antichain bounds give their Cartesian product bound; extension injections
between old embedded sets give a ground bound, with a separate optional
compression input. Ordinary internal Choice and explicit LEM suffice; the
general ground need not be enumerated, externally well-founded or satisfy GCH.

These four further modules and the complete current 152-module regression pass.
At that 152-module checkpoint, source/target cardinal identification, full preservation,
negative CH and Boolean/historical correspondence remain open. See
[the current validation record](VALIDATION.md).

## Checked old ordinals, functions and Hartogs identification

GroundOrdinals proves old ordinalhood from a member-covering injection and
actual target Foundation. WithFoundation is the minimal capability interface;
WithEmbedding derives it from ordinary target ZF. Minimum is supplied by the
ordinary Foundation axiom, without external accessibility or LEM. GroundFunctions
reads actual graph entries back to old entries using pair uniqueness, then
preserves relations, functions, injections and their cardinal bounds. It adds
neither Choice nor LEM to its explicit embedding certificates.

InitialOrderBounds extends the existing finite-predecessor construction to any
Hartogs number: inverse collapse graphs bound every root value by its predecessor
set, so its value belongs to that Hartogs number; the actual root graph supplies
the injection. CountableInsert reuses actual finite families and countable unions
to preserve countability under insertion and successor. FirstHartogsProducts
uses canonical pair orders, successor-square predecessor coverage and the
internal initial-order bound to construct the first-Hartogs square injection
and its mixed omega product bound. Full infinite-cardinal multiplication is not
claimed by these specialized results.

CCCCardinals assembles actual target ZF from the quotient operations, preserves
old ordinals and graph injections, and uses generic old-injection reflection
to exclude a Hartogs injection. Actual proper-segment bounds and the ordinary
target Hartogs recognition theorem give the full Hartogs specification.
First and second Hartogs preservation consume actual omega-square and
first-Hartogs mixed-product bounds; no compression premise remains in those
two corollaries. Ground ZF, ordinary internal Choice, equality coherence and
the existing LEM suffice, with a legitimate supplied generic. All six modules
pass scoped checks and the complete 158-module regression. Concrete
Cohen/full-ZFC relation integration, negative CH and the Boolean/historical
bridges remain required.

## Native Cohen non-CH and finite all-formula Boolean values

CohenNotCH follows the pinned NotCH assembly. At an arbitrary ground index
set, it consumes the actual Cohen CCC and transfers both Hartogs specifications
from the preservation presentation to the full family/ZFC quotient using
QuotientPresentation. At the ground second Hartogs number, its actual row
injection enters the Continuum many-reals criterion; the second Hartogs law
excludes an injection into the first. The result is the actual constant-free
negative Continuum sentence, together with the actual ordinary ZFC extension.
An ordinary ground ZFC package, explicit LEM and a supplied generic are the
only general instance inputs.

LCohen consumes this theorem in its existing model presentation. Its explicit
canonical readings transfer the source Hartogs objects, and target uniqueness
identifies their images with the actual target first/second Hartogs objects.
The client exposes model-not-continuum with no new module hypothesis: the
ground, enumeration, generic and ordinary extension are constructed from L.
This is an actual ordinary negative model via the K11 countable-ground client;
the original K14 internal Boolean completion/ultrafilter constructor remains
a separate required instance.

FormulaRegularity proves lower closure and dense closure for every compiled
formula independently of a generic. It reuses atomic equivalence/regularity
and the logical negative, conjunction and all-name rules, including both
bounded quantifiers. Valid constants and each finite environment carry actual
name proofs. The minimal operations interface adds neither Choice nor LEM;
the ordinary-ZFC facade supplies its operations.

FormulaBoolean separates the actual condition set for each fixed formula and
finite environment, then takes its coded Boolean supremum. Nonzero conditions
lie below that value exactly when they force the formula. Falsity requires
the nonzero restriction; no false forcing assertion is made at bottom.
Finite condition-set and supremum formulas define the value graph. Extensionality
and actual supremum uniqueness give totality, boundedness and unique existence
for arbitrary finite environments. The existing DefinableValueImages engine
then realizes particular binary-formula images, without arbitrary host-image
closure or an external-family join.

For any proper filter on the coded Boolean order, acceptance of this value is
equivalent to accepting a condition forcing the formula. For a supplied
generic, the existing all-formula quotient truth theorem gives boolean-truth
for every constructor and finite named environment. This is generic truth,
not an arbitrary ordinary-ultrafilter quotient theorem. The actual
LBooleanForcing client consumes the general construction using existing L
operations and explicitly supplied coded-algebra laws. It does not yet supply
the concrete Cohen completion, logical clause/evaluator comparisons, full
poset/name correspondence, Boolean ZFC/not-CH top values, K12 fullness or
internal ordinary-ultrafilter existence/truth.
The three new modules, the two actual updated clients and the complete current
161-module regression pass. Exact current and historical evidence remain
separate in the validation record and ledger.

## Actual model-internal regular-open completion

The native continuation adapts the pinned
[RegularOpen.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Boolean/RegularOpen.lean)
and
[Completion.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Boolean/Completion.lean),
reusing their pseudocomplement, double-pseudocomplement, principal-cone and
compatibility arguments. The historical CodedCompletion supplies the same
internal Power/Separation proof decomposition; its source is preserved.

RegularOpenSyntax defines finite positive, negative, regularity and principal
graph formulas with exact satisfaction readings. It also freezes arbitrary
unary formulas into negative and double-negative formulas using the existing
finite substitution engine. No syntax hole or ambient truth predicate is used.

RegularOpen separates the actual positive-condition set from the source
carrier, takes its actual internal power set, and separates the regular opens.
All elements of the completion are source sets. Regularization, meets,
complements, binary joins and coded-family suprema/infima are actual Separation
objects with exact membership readings. They supply every field of Lattice,
Complement and CodedComplete, including distributivity. The core requires
extensionality, Separation, Power Set and the coded condition order. It uses
neither LEM, internal Choice, Foundation, Pairing nor Union. Completeness is for
actual ground codes X contained in the completion, not arbitrary host families.
The empty positive carrier is allowed; nontriviality is a separate theorem.

RegularOpenCompletion constructs the principal regularization, proves self
membership, monotonicity, nonzero and the exact principal-bound/member reading.
A finite binary value graph has actual totality, uniqueness and completion
bounds. Incompatibility implies zero intersection without LEM. A compatible
pair has nonzero intersection without LEM. Explicit LEM gives the converse,
the truncated dense-image witness and double-negative/density equivalence;
there is no untruncated condition selector. Regular opens also supply the
existing dense-closure regularity certificate by a constructive implication.

CohenCompletion applies this general construction to the actual ordinary-ground
Cohen poset for arbitrary index set. Existing BinaryRelations constructs the
actual internal principal-map relation, with its exact Entry reading and
nonzero values. Existing BooleanOrder constructs the completion order.
FormulaBoolean consumes the actual constructed lattice, complement, coded
completeness and order, with no assumed algebra field. LCohenCompletion
specializes to the second Hartogs number of the existing L structure, taking
only the original LEM parameter and exposing the constructed algebra and
formula-value consumer. This is directly internal to L, separate from LCohen's
countable-ground ordinary negative model.

RegularOpenExamples constructs an actual internal indiscrete relation. Its
actual distinct zero/one conditions have both order directions, and both
principal regularizations equal top. This exercises the same automatic
completion on a nonseparative presentation without asserting raw-condition
injectivity.

All six modules and the complete 167-module regression pass safe Agda checks.
These are actual completion suppliers, not completion of K10-K14. Full
poset/Boolean name translations, formula-clause correspondence, CCC transport,
historical/current CH/GCH alignment and Boolean top values remain required.
K12a fullness, K12b internal ordinary-ultrafilter existence/extraction and K13
ordinary-ultrafilter truth remain open before the original K14 constructor.

## Boolean logical clauses and internal quantifier witness pools

The continuation reuses the pinned
[Boolean semantic clauses](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Semantics.lean)
and the bounded Collection step of
[WitnessPool.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Maximum/WitnessPool.lean).
The native values retain model-internal coded completeness, rather than the
reference's unrestricted host value-family suprema.

BooleanPredicateClauses proves that agreement below every nonzero point
determines a Boolean value. It also identifies the order predicate of a
complement with the finite forcing negative predicate. The existing explicit
LEM is used for testing whether a Boolean point or meet is bottom; no choice
or condition selector is introduced.

FormulaForcingClauses proves the exact finite compiler readings for implication,
disjunction, negation and both quantifiers, including existential duality and
the bounded-quantifier macros. These syntax/readings require neither a generic
nor LEM. FormulaBooleanClauses combines these readings with actual formula
values. Atomic membership/equality agree with the existing AtomicBoolean
values; falsity, truth and each logical connective have their Boolean algebra
equations. Universal and existential values satisfy the greatest-lower-bound
and least-upper-bound properties over all valid names. Named constants and
finite environments remain explicit. No generic or filter is an input.

FormulaBooleanQuantifiers constructs the actual internal value family for a
fixed formula and finite environment. A finite binary formula relates a valid
name to its unique formula value. Existential quantification over that formula
and Separation on the actual algebra carrier yield a source set, with exact
membership, bounds and value readings. The universal and existential values
are proved equal to the coded infimum and supremum of that set. This admits
the definable family without assuming arbitrary host-family completeness.

Ground Collection applied to the actual value family gathers name witnesses.
Separation removes any extraneous invalid names, leaving a pool covering every
attainable value. Existing NameFamilies supplies common closed support. Pool
and support existence remain truncated; the construction does not produce a
global name selector or a name attaining the supremum. It adds neither a
Choice supplier nor external membership accessibility. The existing algebra
and clause LEM parameter remains explicit.

The actual Cohen factory and direct L client consume these clauses and coded
families. Their constant-free formula-pool facade supplies Collection from
the actual ordinary ground theory, without a new public module hypothesis.
This is progress toward K12a, whose formula congruence, mixing and fullness
proofs remain open. Full historical evaluator/name correspondence, CCC
transport, Boolean ZFC/not-CH top values, internal ordinary-ultrafilter
existence and ordinary-ultrafilter quotient truth remain separate obligations.
The four new modules, three updated consuming modules and complete current
171-module safe regression return 0. Exact current source/log/stamp evidence
and prior snapshots remain separate in the validation record and ledger.

The next reference constructions are
[forces_congr_below_l](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Forcing/Congruence.lean)
and
[mixing_l](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Maximum/Mixing.lean).
Their inspected proofs use local equality substitution and an actual finite
name-comprehension predicate on common support. These are reference evidence
for the remaining native congruence and mixing proofs, not completed suppliers.
## Full-formula congruence and internally defined mixing

The 2026-10-04 continuation checks four general native components:
[FormulaCongruence](../active/current/Forcing/FormulaCongruence.agda),
[Mixing](../active/current/Forcing/Mixing.agda),
[FormulaBooleanCongruence](../active/current/Forcing/FormulaBooleanCongruence.agda)
and [BooleanMixing](../active/current/Forcing/BooleanMixing.agda).

FormulaCongruence proves local forcing equality substitution for every finite
formula constructor, including both bounded quantifiers. Its finite named
environments have pointwise forcing-equal entries; the formula predicates
agree at every positive strengthening of the supplied condition. The proof
uses atomic membership substitution and equality equivalence, then the
actual compiled logical codes. It needs the stated ground operations and
internal ConditionOrder, without LEM, Choice, a generic or external
accessibility. The universe of predicate paths is explicitly one level higher;
this changes no axiom or model assumption.

Mixing uses a literal binary finite selection predicate on a common support.
Finite refers to the formula code; the selected family and support may be
infinite internal sets.
NameConstruction.comprehend produces the actual root, whose finite entry
formula reweights each selected source entry at every common strengthening.
The exact entry reading and origin theorem bound all children by the supplied
support. If selected source names are forcing-equal on every overlap, the
constructed root is forcing-equal to each branch at its selected condition.
This is an actual set/name construction, with coherence as a precise theorem
hypothesis, rather than a supplied mixing operation. It adds no LEM or Choice.

FormulaBooleanCongruence translates the local result through actual Boolean
value readings. It proves substitution bounds, equality of values after
meeting with the condition and the unary equality bound needed for maximum
witnesses. BooleanMixing translates overlap coherence to equality-coefficient
bounds and preserves every formula value on each selected branch. These two
Boolean clients retain the existing explicit LEM and coded-algebra hypotheses,
without a filter, generic or name selector. All four modules expose general
ordinary-ZFC facades through the already checked operation adapter.

These results discharge the congruence and mixed-name component constructions,
not K12a fullness. The actual formula witness pool still needs an internally
defined coherent selection with a density proof; the final witness must attain
the existential Boolean supremum. The roadmap maps this remaining work to
YesMetaZFC's internal Selection, Mixing, WitnessPool and Basic constructions.
Concrete Cohen/L consumers, full historical correspondence, Boolean top values,
internal ordinary-ultrafilter construction and the original K14 remain open.
## Internal least selection, formula fullness and actual Cohen consumers

[MinimalSelection](../active/current/Forcing/MinimalSelection.agda) adapts
the pinned internal
[Selection proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Maximum/Selection.lean).
It takes a finite binary predicate, its lower law and an internally coded
well-order on a ground set of candidates. Possible candidates have a positive
strengthening satisfying the predicate. Actual Separation defines their
internal set; the well-order's internal minimum yields dense earliest choices.
Two chosen candidates on overlapping conditions are equal by comparison and
the exclusion of earlier possible candidates. The finite possible/chosen
formulas have exact readings, and chosen predicates remain lower. No LEM,
generic, Choice or external accessibility is needed by this component.

[FormulaFullness](../active/current/Forcing/FormulaFullness.agda) consumes
the actual internal formula-value range, Collection witness pool, common
support, least selection and actual mixing. It freezes the finite forcing
frame into a literal binary selection formula. At every positive condition
under a pool member's value, dense chosen branches and formula congruence
force the formula for the mixed name. Independent forcing regularity then
gives the condition itself. Thus the mixed name's value dominates each pool
member's value. Pool coverage bounds every member of the actual internal
value range, whose coded supremum is the existential value. Existential
introduction gives the reverse bound, proving equality.

The public result is formula-indexed truncated fullness: for valid named
constants and environment, a valid name attains the existential Boolean
value. The ordinary-ZFC facade supplies Collection and internally coded
well-orders through the existing general supplier, with the existing explicit
LEM. Pools, supports, well-orders and the final name stay truncated. This
implements the relevant construction pattern in the pinned internal
[Basic maximum proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Maximum/Basic.lean),
using a coded pool well-order and Boolean range coverage rather than a separate
ordinal enumeration, weighted member-maximum name and canonical normalization.
Those stronger reference results are not silently asserted by this theorem.

CohenCompletion.Maximum.WithConstants consumes the full theorem for arbitrary
valid named constants and environments on its actual internal algebra.
Its sentence-fullness theorem exercises the empty constant domain and
environment. LCohenCompletion consumes both interfaces for the actual
L-internal second-Hartogs Cohen completion, using only its original LEM.
The final client forwards the theorem directly and keeps proofs opaque,
avoiding repeated construction-namespace expansion. This changes neither
the mathematical statement nor the supplied ground operations.

The native K12a construction and its concrete consumers are checked. Full
historical/current name and evaluator correspondence, Boolean ZFC/not-CH top
values, ordinary-ultrafilter existence/truth and the original K14 remain open.

## Internal Boolean filter coding and principal suppliers

[InternalBooleanFilter](../active/current/Forcing/InternalBooleanFilter.agda)
adapts the finite coding and principal construction pattern in the pinned
[internal filter source](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Filter/Internal.lean).
The native carrier consists of Boolean elements ordered by internal subset;
filters are actual ground subsets of that carrier. Finite formulas exactly
read boundedness, top membership, upward closure, internal common refinement
and exclusion of bottom. Separation constructs the actual principal filter
above each element; its properness is exactly that element's nonzero property.
Common refinement and the lattice greatest-lower-bound law give meet closure.

For the actual internal subset-order relation, an internally proper filter
decodes to the existing ordinary Filter predicate and all its laws. This uses
the supplied equality reflection and actual operation/entry readings; it does
not assume generic meetings. The component needs neither LEM nor Choice,
and its ordinary-ZFC facade supplies Separation. It starts K12b coding and
decoding, without proving maximality, ordinary-ultrafilter existence or the
actual L witness extraction. Those remain distinct required constructions.

## Internal deciding extensions and proper-chain unions

[InternalBooleanExtension](../active/current/Forcing/InternalBooleanExtension.agda)
adapts the pinned
[internal Extension proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Filter/Extension.lean).
The reference acts on internal subsets of a set. The native theorem acts on
any actual internal Boolean carrier whose lattice order is internal subset.
A finite formula says that all Boolean lower bounds of a seed element and
the adjoined element lie below the prospective member. The lattice law
identifies this predicate with the required meet bound. Separation of the
Boolean carrier constructs the actual generated filter, without taking the
image of an arbitrary host operation or assuming its graph already exists.

The result contains the seed and generator, is a filter and lies inside every
filter with those inclusions. Adjoining an existing member leaves the seed
unchanged. The new filter is proper exactly when the generator's complement
is absent from the seed. The reverse implication uses a seed element meeting
the generator to bottom, hence lying below its complement; upward closure
then contradicts absence. The forward implication uses the actual finite meet
of generator and complement. These proofs need no LEM or Choice. Under
explicit LEM, a maximal proper filter decides every Boolean element; the
converse maximality proof is constructive and exposed separately.

[InternalBooleanDecision](../active/current/Forcing/InternalBooleanDecision.agda)
gives a finite formula for complements as greatest Boolean elements disjoint
from the input. Actual complement laws prove totality and uniqueness of this
code. Another finite formula reads exactly ordinary ultrafilterhood: internal
filter laws, properness and decisions for every input and its coded complement.
The truncated disjunction gives actual two-way Boolean decisions when consumed;
it does not assert generic meetings or arbitrary-join primeness.

With explicit LEM, the deterministic next step keeps the seed if it contains
the complement, and otherwise constructs its generated extension. A literal
finite ternary formula specifies this branch and the actual generated set's
membership. Every valid Boolean input and arbitrary starting set has a
specified next value; any value satisfying the formula equals that deterministic
value. If the start is a proper filter, the result is a proper extending filter
that decides the requested input. No truncated existence is eliminated into
a host selector. IsUltrafilter is equivalent to Maximal under the stated LEM.

[InternalBooleanChains](../active/current/Forcing/InternalBooleanChains.agda)
adapts the chain-union argument in the pinned
[Boolean Tarski construction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Ultrafilter.lean).
It separates the Boolean carrier by membership in the proper seed or an
actual member of the internal chain. This gives an actual union even for an
empty chain. Pairwise internal inclusion puts two members into a common filter,
so meet closure and the remaining filter laws pass to the union. Bottom
membership contradicts either seed properness or the properness of a chain
member. The union includes the seed and each chain member, and is included in
every common upper bound. All family members and comparison witnesses are
consumed only through proposition-valued truncation eliminations; no LEM,
Choice, external well-foundedness or host family powerset is required.

The reference's host theorem still selects a strict extension with
Classical.choose. The native components do not use that supplier. K12b must
still instantiate a finite total internal recursive operator, prove its proper
nested deciding stages by internal formula induction and collect the final
ultrafilter. Actual L extraction and K13 ordinary-ultrafilter truth remain open.

## Internal Boolean recursion, ultrafilter existence and actual L extraction

The native K12b continuation now closes the preceding recursion and actual L
extraction obligations. Its construction references are the pinned
[internal ordinal recursion](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/Recursion.lean),
[internal filter extension](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Filter/Extension.lean)
and [Boolean chain-union proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Ultrafilter.lean).
It consumes the already checked native WellOrderRecursion, RecursionRange,
InternalBooleanDecision and InternalBooleanChains suppliers. The reference's
host strict-extension Classical.choose is not imported as an assumption.

[InternalBooleanRecursion](../active/current/Forcing/InternalBooleanRecursion.agda)
constructs a literal finite ternary step formula on an arbitrary predecessor
relation and internally coded Boolean algebra. The actual predecessor-value
range and actual seeded union feed the deterministic deciding step. That step
is already total for arbitrary starting sets, so totality on arbitrary graphs
requires no fallback branch or assumed stage properness. The range's relocation
law transports the same intermediate sets to a relocated graph. Range
uniqueness, seeded-union uniqueness and decision uniqueness prove the recursive
operator functional. Its OrdinaryZF/OrdinaryZFC facades retain explicit LEM.

[InternalBooleanUltrafilter](../active/current/Forcing/InternalBooleanUltrafilter.agda)
instantiates actual finite well-order recursion on the Boolean carrier. A
literal finite Stage predicate records filter laws, properness, seed inclusion,
inclusion of each predecessor output and a decision of the current element.
Actual finite-formula well-order induction proves Stage at every graph entry.
Internal comparability and graph functionality put any pair of previous outputs
in inclusion order; the actual range therefore satisfies the chain-union
supplier's hypotheses. The next-step theorem proves the successor invariant.

The full graph range is likewise an actual internal chain of proper filters
extending the seed. Its seeded union is proper, and coverage gives a deciding
stage for every Boolean element. Inclusion into the union preserves that
decision. The resulting general theorem gives truncated existence of a proper
ordinary ultrafilter extending any internally proper seed. Ordinary ground
ZFC supplies the actual coded well-order. All truncated orders, graphs and
comparisons are eliminated only into propositions. No host AC/DC/BPI/Zorn,
external accessibility, generic meetings or global raw-set selector is needed.
The final existence proof is opaque; its finite predicate remains available.

[InternalBooleanSupplier](../active/current/Forcing/InternalBooleanSupplier.agda)
is a lightweight symbolic facade for any nontrivial actual internally coded
Boolean algebra. It seeds the extension theorem with the actual principal-top
filter, whose properness follows from nontriviality. The facade exposes the
finite predicate, truncated existence, ordinary filter/properness/decision
readings and decoding for the actual internal subset-order relation.

[LCohenUltrafilter](../active/current/K10/LCohenUltrafilter.agda)
directly uses the checked L-internal second-Hartogs Cohen completion and the
actual L ordinary-ZFC supplier. Its only parameter is the original LEM.
LWitness.select extracts an actual data witness for the finite ultrafilter
formula using the proved canonical L witness construction. This is justified
finite-formula extraction, not elimination of arbitrary truncated existence
into host data. The returned concrete U has formula validity, actual-order
Filter decoding, properness and a two-way decision for every Boolean element.
Neither a supplied U, generic nor unproved model-existence input remains here.

Three attempts to forward the ultrafilter supplier inside CohenCompletion
exhaust the fixed 8 GiB heap, including forwarding only the symbolic predicate
and proof. The final facade stays separate. CohenCompletion and LCohenCompletion
are restored to their exact preceding 181-check source bytes, while the direct
qualified LCohenUltrafilter client returns 0. No theorem, assumption, safety
option or opacity boundary is weakened. The complete 185-module safe regression
and all final scoped checks return 0.

Native K12b existence and actual L extraction/decoding are now checked. Ordinary
ultrafilterhood does not assert generic meetings or arbitrary-join primeness.
K13 must still use checked K12a fullness to prove all-formula quotient truth.
Boolean ZFC/not-CH top values, full original K10/K11 presentation and historical
bridges, and the original K14 actual model constructor remain open.

## Ordinary-ultrafilter quantifiers and full quotient truth

The construction reuses the pinned
[finite Boolean filter laws](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Boolean/Generic.lean),
[name-quotient descent](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Quotient.lean)
and [external formula induction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/External/Formula.lean).
The inspected external theorem requires formula-specific generic meetings at
quantifiers. Native K13 instead has the original ordinary-ultrafilter contract:
fullness supplies existential witnesses, with no generic-meeting assumption.
The existing safe GenericQuotient.AtFilter already proves effectiveness and
membership descent from proper-filter laws, and is consumed directly.

[UltrafilterAcceptance](../active/current/Forcing/UltrafilterAcceptance.agda)
proves upward acceptance, top acceptance, bottom exclusion and finite meet
closure from the existing proper Filter and actual internal order reading.
Every-element two-way decisions then prove negation, binary join and Boolean
implication acceptance exactly match their proposition operations. Truncated
decisions are eliminated only into propositions. This component needs no
additional LEM, Choice, completeness or generic hypothesis.

[UltrafilterQuantifiers](../active/current/Forcing/UltrafilterQuantifiers.agda)
consumes actual formula values, logical clauses and formula-indexed truncated
fullness. If an existential value is accepted, an attained-value name from
fullness gives an accepted body value. Conversely any accepted body lies below
the existential value. The universal converse decides its value; an accepted
complement gives an accepted existential counterexample value by Boolean
duality. Fullness for the negated formula produces a named counterexample,
contradicting acceptance of every body. No arbitrary-join primeness or infinite
filter-intersection closure is asserted. Quantifier proofs are opaque.

[UltrafilterTruth](../active/current/Forcing/UltrafilterTruth.agda)
consumes the proper-filter quotient and all preceding acceptance laws. Atomic
Boolean acceptance is identified with the quotient's effective equality and
descended membership through the existing value/forcing reading. Structural
formula induction covers every constructor, including bounded quantifiers via
their literal weakened-membership clauses. The theorem allows any constant
domain with valid-name interpretation and arbitrary quotient environments
related to finite name tuples. The main induction and transferred proofs are
opaque; their statements and literal semantic operations remain available.

Finite representative and formula lifting additionally handle formulas with
literal quotient-carrier constants. Their representatives remain truncated,
and the satisfaction/acceptance relation is proved for each finite lifted
formula and environment. There is no global Carrier-to-name selector.

[OrdinaryUltrafilter](../active/current/Forcing/OrdinaryUltrafilter.agda)
supplies actual fullness from ordinary ground ZFC's checked Collection and
internal well-order adapters, retaining explicit LEM. Its quotient has an
actual inhabitant from the actual ground empty name. A Boolean top-value proof
transfers a sentence to ordinary satisfaction. A Foundation top-value proof
transfers ordinary first-order Foundation; a complete indexed ZFC top-value
supplier gives the same ordinary ZFC theory and coherent equality. These top
values are explicit inputs of those transfer theorems, not constructed results
of K13 or claims of external well-foundedness.

All four general modules return 0 in final scoped safe checks. The actual
[LCohenQuotient](../active/current/K10/LCohenQuotient.agda) data constructor uses
the constructed internal L ultrafilter and actual Cohen algebra, with only the
original LEM parameter, and returns 0. Two combined client implementations
return 251 under the fixed 8 GiB heap. The first has a separate completion-value
forward; the second shares the general Boolean-value/environment functions and
consumes opaque proofs. The final clients separate quotient data,
[full truth](../active/current/K10/LCohenQuotientTruth.agda) and
[literal lifting](../active/current/K10/LCohenQuotientLiterals.agda).
Full truth remains live in session 82283, with the same compiler temporarily
SIGSTOP-suspended after two external jobs start. Literal lifting has not yet
run. Concrete full acceptance is not inferred from the general checks and data
constructor. K14 still requires actual Boolean ZFC/not-CH top values and the
original K10/K11 bridges. No external accessibility is asserted for the quotient.

## Generic-free Foundation forcing draft

The next K14 obligation is an actual Foundation Boolean top value. The pinned
[internal Foundation proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Foundation.lean)
and the checked native ExtensionFoundation use finite entry induction to find
a minimum in a support-bounded possible-member set. Inspection separates this
density construction from the later generic-pick argument: the former uses
only membership of the entry's weight in the Boolean carrier. Its accepted-U
input supplies that membership but is not otherwise used by the density proof.

Four new sources are drafts, with static source checks only. No Agda command
has accepted them and no Foundation top value is claimed yet.

[FormulaInference](../active/current/Forcing/FormulaInference.agda) drafts
implication introduction from all stronger conditions and existential forcing
from dense named witnesses. Explicit LEM gives the converse witness-density
rule by deciding the proposition containing a stronger condition and a witness.
The formulas, environments and constant interpretation remain general; no
generic meetings, host selector or arbitrary-join primeness is an input.

[FoundationForcing](../active/current/Forcing/FoundationForcing.agda) extracts
the existing finite minimum-name and possible-member syntax unchanged. Its
minimum-density draft uses Separation on the actual name support and finite
entry induction. A forced member gives a dense set of minimum names. Atomic
membership substitution excludes a common member of the target and its chosen
minimum. Nested implication and existential-density rules then target the
actual constant-free Foundation sentence at every positive condition. Ground
membership induction is a finite-formula capability, not external accessibility.

[BooleanFoundation](../active/current/Forcing/BooleanFoundation.agda) drafts
conversion of this forcing result through the existing actual Boolean value
reading. Positive-condition extensionality targets equality with top. Its
ordinary-ground-ZFC facade supplies the existing finite membership-induction
adapter and explicit LEM. The Boolean algebra, operations and internal relation
remain general, with no ultrafilter or Cohen coordinate in this interface.

[LCohenFoundation](../active/current/K10/LCohenFoundation.agda) drafts the
actual L Cohen Foundation top value and its transfer to the same constructed
ordinary-ultrafilter quotient. Its only module parameter is original LEM.
The target is ordinary first-order Foundation, with no claim of external
well-foundedness, transitivity or final ordinary ZFC/not-CH completion.

All four drafts are outside the live LCohenQuotientTruth import closure. Every
previously checked source remains unchanged. ExtensionFoundation is in that
live closure and therefore stays unchanged. After the generic-free core is
checked, the existing generic consumer must import its shared finite syntax
and minimum-density theorem, removing the temporary duplicate construction.
At that draft checkpoint the inventory has 196 sources, 190 exact successful
rows and six pending checks. The last complete named regression remains 185
modules. Session 82283 and its exact compiler PID 61465 are initially suspended
while other Agda jobs occupy the available slots. The next continuation resumes
this same process after its executable/start identity and resource checks.
No external process or cache is changed.

## Shared Boolean validity and Extensionality drafts

The pinned [Boolean ZFC proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/ZFC.lean)
proves Extensionality by turning both universal membership-implication bounds
into Boolean name equality. Its
[formula projection](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Project.lean)
supplies the recursive formula value. The native adaptation uses the already
checked finite formula compilation, model-internal value graphs and atomic
coinductive equality. It does not import the upstream host-indexed quantifier
operations or its external well-founded name representation.

[BooleanValidity](../active/current/Forcing/BooleanValidity.agda) drafts both
directions of a common all-formula interface: the exact existing Boolean value
is top exactly when every positive condition forces the formula. It retains
arbitrary valid named constants and finite named environments. The forward
direction uses the actual value reading and lattice top law; the converse uses
positive-condition extensionality. Equality with Boolean bottom and structure
equality are converted through the supplied reflection/realization laws. No
generic meeting, filter primeness or axiom top-value premise is needed for
this conversion. BooleanFoundation now consumes its top-if-forced theorem,
removing the duplicate conversion from that untypechecked draft.

FormulaInference adds implication elimination from the actual regularity
certificates for both formulas. Explicit LEM decides whether a stronger
consequent-forcing condition exists. If none exists, lowered antecedent forcing
and consequent negation contradict forced implication. Regular closure then
returns the consequent at the original positive condition. No ordinary
ultrafilter or generic is used in this rule.

[ExtensionalityForcing](../active/current/Forcing/ExtensionalityForcing.agda)
drafts the actual pure Extensionality sentence. At any stronger positive
condition, universally forced membership equivalence gives both implications
for every valid child name. An actual entry forces that child's membership in
its source name. Implication elimination forces membership in the other name,
whose density witnesses give the first oriented equality-matching clause.
The converse implication gives the reverse clause; checked atomic symmetry
corrects its equality orientation. The checked equality unfolding theorem
then targets forced equality, and two universal readings target the sentence.

[BooleanExtensionality](../active/current/Forcing/BooleanExtensionality.agda)
drafts the actual axiom top value through shared validity, over a general
ordinary ZFC ground and compatible coded complete Boolean algebra. Its ground
operations are actual ordinary-ZFC suppliers. No Cohen coordinates or supplied
generic appear in this interface.
[LCohenExtensionality](../active/current/K10/LCohenExtensionality.agda) targets
the exact same L Boolean value and ordinary quotient Extensionality through
the pending LCohenQuotientTruth sentence-transfer client. Its only parameter
is original LEM. Ordinary Extensionality is a structure property; no external
accessibility or transitivity is claimed.

All four new sources and both edited Foundation/inference sources remain
untypechecked. Together with the preceding Foundation drafts they make eight
pending draft sources. They are outside the live 240-source truth-check import
closure, and all 190 checked sources retain their exact bytes. The current
inventory at that checkpoint has 200 sources and ten pending checks, with 57 scoped evidence rows
and the preceding complete 185-module regression preserved. No Foundation,
Extensionality, concrete K13 or K14 completion follows from these drafts.
Watcher session 86218 returns 0 after resuming the same PID 61465 with one other
running compiler. Original check session 82283 remains live; no replacement
check or external-process signal is issued. New external jobs subsequently
appear; guardian session 57484 continuously coordinates only this same own PID
through identity-checked SIGSTOP/SIGCONT transitions. Its initial observation
suspends own PID while three other jobs run. No external job or cache is changed.

## Empty forcing and actual ground supplier drafts

The pinned [Boolean ZFC Empty case](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/ZFC.lean)
uses the empty name as an actual existential witness and rejects its membership.
The native implementation already has an actual ordinary-ZFC empty-set supplier
and a checked name-empty support theorem. These are consumed directly rather
than creating another empty-set/name constructor.

[EmptyForcing](../active/current/Forcing/EmptyForcing.agda) drafts the pure Empty
axiom over a general condition order, with an actual ground empty set and
its existing valid-name certificate. Forced membership would yield a stronger
condition and a genuine entry into that empty set, contradicting its actual
empty reading. Implication introduction rejects membership at every stronger
condition. The universal formula reading then targets the empty-name body;
the same fixed valid name witnesses that body densely, giving existential
forcing through FormulaInference. This forcing proof uses no LEM or generic,
and no branch-dependent witness selection.

[BooleanEmpty](../active/current/Forcing/BooleanEmpty.agda) drafts the exact
Empty Boolean top value through BooleanValidity. Its ordinary-ground-ZFC facade
uses the actual uniquely specified empty set from OrdinaryOperations.hasEmpty,
with its membership reading. Explicit LEM is the existing parameter of the
Boolean-value/positive-extensionality construction; it is not an additional
choice or generic assumption.
[LCohenEmpty](../active/current/K10/LCohenEmpty.agda) targets the exact actual
L Cohen Empty top value and the ordinary quotient Empty sentence through the
pending LCohenQuotientTruth client. Its only parameter is original LEM.

All three sources are untypechecked. Together with the preceding drafts there
are eleven new source drafts outside the live 240-source project import
closure. At that draft checkpoint the inventory is 203 sources, with 190 unchanged successful
rows, 57 scoped rows and thirteen pending checks. The preceding complete
185-module regression is retained. No actual Empty, Foundation, Extensionality,
concrete K13 or K14 acceptance follows from these source drafts.

## Pairing forcing through existing name pairs

The pinned [Boolean pair closure](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Closure.lean)
identifies membership in a pair with the join of its two equality values.
The [Boolean ZFC Pairing case](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/ZFC.lean)
uses that actual pair name as its existential witness. Native NamePairs already
constructs the internal pair root, its exact entry reading and valid-name
support, and these checked suppliers are used directly.

FormulaInference drafts disjunction forcing from dense branch witnesses.
If both branch negations hold at a stronger condition, a dense witness yields
a still stronger forced branch and a contradiction. Conversely explicit LEM
decides whether any still stronger branch exists; absence of both branches
contradicts forced disjunction. Both rules retain arbitrary formulas,
constant interpretation and finite environment. All witnesses remain truncated;
no host selector or generic meeting is assumed.

[PairingForcing](../active/current/Forcing/PairingForcing.agda) drafts a public
constructive pair-member-density equivalence over any condition order. A raw
membership witness contains an actual pair-root entry. The checked entry
reading gives one of the two source names, and equality reflection transports
its forced equality to the matching branch. Conversely a dense equality
branch supplies an actual pair-root entry, with its own condition used as the
entry weight and order reflexivity proving the required weight bound. This
interface needs no LEM or generic and can be consumed by further name clients.

The formula proof converts this density through the exact atomic formula
readings and the new disjunction rules. Two implication introductions give
membership iff the equality disjunction for every valid name. The checked
actual pair-root-name theorem gives the legitimate existential witness.
Two universal readings then target the exact pure Pairing sentence at every
positive condition. LEM is an explicit argument of the full forcing theorem,
separate from the constructive entry/density interface.

[BooleanPairing](../active/current/Forcing/BooleanPairing.agda) drafts the actual
Pairing top value through shared BooleanValidity, with general coded complete
algebra and ordinary-ZFC operation suppliers.
[LCohenPairing](../active/current/K10/LCohenPairing.agda) targets the same actual
L value and ordinary Pairing sentence through the pending concrete truth
client. Its only parameter is original LEM. No new pair constructor, external
accessibility, enumeration, generic or host selector is introduced.

All three new sources and the edited inference source have no Agda result.
There are fourteen independent drafts outside the live 240-source project
import closure. All 190 accepted sources remain unchanged. The current
inventory is 206 sources with sixteen pending checks and 57 scoped rows;
the last complete regression remains 185. Original truth session 82283 and
resource guardian 57484 remain live on fresh polling. No Pairing/top-value,
concrete K13, original K10/K11 bridge or K14 acceptance is claimed.


## Archive-guided memory handling and unified value heads

The user requests cleanup of the stuck compiler followed by the archived memory
playbook. Own PID 61465 is verified by the exact worktree executable, truth-module
command and process start time, then terminated. Compiler exit -9 and runner exit
247 record cancellation, not acceptance. Guardian session 57484 exits 0 after the
original process disappears. No external process is signaled or other worktree
cache changed. The replacement checks have individual working deadlines and
retain `GHCRTS="-A64m -I0 -M8g"`, the local compiler, local registry and safe flags.

The reference is the frozen archived lesson book (`pod-2026-09-04/dev/LESSONS.md` in the owner's local Bedrock archive).
The applicable entries are P-i (neutral parameters, construction-site seals and
explicit indices), Rules 1 and 2 (generic proofs and birth-site opacity), P-p
(stale interfaces), P-v and R-41/R-42 (one spelling and one bounded unfolding),
and P-w (a wrapper helps only through a smaller used surface or cheaper types).
The original conversion playbook (section 5 of `docs/WORKLOG.md` in the owner's private notes)
is also inspected through its measured cases. Historical heap settings and unsafe
diagnostic techniques are not adopted. Complete safe declaration prefixes locate
slow sites; no proof hole or postulate is inserted. These archives provide
measured engineering evidence, not current mathematical acceptance.

All ten general inference, validity and four-axiom forcing/value modules now pass
scoped checks. FoundationForcing first reports an unsolved local type in an
abstract proof. Explicit types on the support set and target proposition proofs
fix that issue; the failed source and log are retained. No theorem assumption or
conclusion is changed.

The actual L axiom-value connection then exposes a separate conversion problem.
The ordinary-ultrafilter value definition alone checks quickly, but comparing
that value with the Foundation top-value proof does not finish within the working
cap. Changing the connection to the bare FormulaBoolean constructor also does
not finish. The successful change performs the four value identifications at
an abstract ordinary-ground model and exports one value head and four opaque top
proofs. The actual L client then applies those same heads with identical inputs.

| Target or variant | Fresh result | Elapsed seconds | Maximum sampled RSS, KiB |
| --- | --- | ---: | ---: |
| Original LCohenAxiomValues | Heap exhausted, exit 251 | Not measured by this bounded runner | Not sampled |
| Ordinary-ultrafilter value prefix | Safe exit 0 | 6.255 | 1008768 |
| Foundation comparison prefix | Working deadline, compiler -9 | 90.824 | 6288816 |
| Bare-constructor L axiom values | Working deadline, compiler -9 | 181.051 | 6598160 |
| Generic BooleanAxiomValues | Safe exit 0 | 60.509 | 700000 |
| Unified LCohenAxiomValues | Safe exit 0 | 6.251 | 1152368 |
| FormulaValueInterpretation with explicit path endpoints | Safe exit 0 | 2.086 | 298656 |
| Sealed OrdinaryQuotient with same-model interface | Safe exit 0 | 3.131 | 529424 |
| Sealed L quotient data | Safe exit 0 | 6.267 | 1003696 |
| Sealed canonical BooleanAxiomValues | Safe exit 0 | 61.831 | 700992 |
| Final generic canonical-value agreement | Safe exit 0 | 3.145 | 529440 |
| Final full LCohenQuotientTruth | Safe exit 0 | 8.401 | 1274080 |
: Bounded source checks with dependency interfaces retained

[FormulaValueInterpretation](../active/current/Forcing/FormulaValueInterpretation.agda)
proves value agreement for equal named constant interpretations, using proposition
uniqueness for the name certificates. Its empty-domain specialization identifies
any two empty interpretations explicitly. There is no global name selection.
[BooleanAxiomValues](../active/current/Forcing/BooleanAxiomValues.agda) uses the
existing value algorithm and supplies four actual top proofs at a common head.
[LCohenAxiomValues](../active/current/K10/LCohenAxiomValues.agda) consumes this exact
supplier with only the original LEM parameter.

[OrdinaryQuotient](../active/current/Forcing/OrdinaryQuotient.agda) narrows the
ordinary-ultrafilter constructor to quotient data, arbitrary-constant full truth,
truncated finite literal lifting and explicit pure-value agreement. It seals the
structure and value/name/environment heads where built; the general proof bodies
locally unfold these heads. The structure is the existing proper-filter quotient.
No generic meeting, external well-foundedness or representative selector is added.
The actual data adapter now checks quickly. The full concrete truth adapter,
literal lifting and four ordinary axiom consumers all pass, retaining their full scope.

There is no target interface for the initial failing truth or axiom-value clients.
Later, only the own quotient interface is moved to an ignored quarantine before
fresh import elaboration; the archive bytes and other worktree caches remain
untouched. This is not evidence that every earlier failure was cache-related.
The first complete truth-interface prefix passes in 6.264 seconds. Adding the
pure-value-agreement statement exceeds the 90-second working cap. This isolates
the remaining concrete conversion to that connection. Sealing the shared
BooleanAxiomValues value at its own birth site, and locally unfolding it in the
generic agreement proof, resolves this failure. The unchanged concrete truth
source then checks in 8.401 seconds with 1274080 KiB maximum sampled RSS. The
previous same-source attempt exhausted 8 GiB. All arbitrary-constant truth,
related finite environments, pure-value agreement and Foundation transfer remain
in the accepted declaration scope. Operational elapsed
times and sampled RSS are recorded in the evidence ledger; these are not a cold
complete-Origin baseline or upstream Lean build results. Original K10/K11 bridges,
remaining ZFC/schema and not-CH top values and K14 remain open.


The final concrete literal-lifting and four ordinary axiom clients now return 0.
The sealed quotient supplies explicit equality reflection and realization;
Extensionality consumes reflection to retain the carrier-path conclusion.
Empty maps the lifted semantic falsity to the stated negation under truncation.
The exact finite-formula top inputs are supplied by the checked canonical value
module and transferred through proved empty-interpretation agreement. These
checks establish four actual ordinary axioms in the same L quotient; they do not
establish the remaining ZFC/schema or not-CH sentences. The source inventory now
has 210 successful rows and 77 scoped rows. The complete sorted serial regression
returns 0 on all 210 sources. The final evidence/protection audit and prose,
glossary, REUSE and diff checks also return 0; details are recorded in
[the validation report](VALIDATION.md#archive-guided-cleanup-bounded-checks-and-concrete-consumers).

## Union forcing and shared generic suppliers

The next original K14 obligation is the actual Union top value. The pinned
[internal Union construction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Operations.lean)
uses one condition below both levels of a name's member entries. The Boolean
[closure theorem](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Closure.lean)
identifies membership in the union with the supremum of the two membership
values' meets; the [ZFC assembly](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/ZFC.lean)
then uses that constructed union as its existential witness.

The native adaptation reuses the actual finite two-source predicate and bounded
name comprehension already used by ExtensionOperations. They now live in
[NameUnions](../active/current/Forcing/NameUnions.agda): `unionRoot` has an exact
entry reading and a valid-name proof from the supplied closed support.
ExtensionOperations re-exports the existing syntax and uses the same root,
entry theorem and validity proof. It retains the original generic membership
reading and ordinary Union operation.

[UnionForcing](../active/current/Forcing/UnionForcing.agda) proves a general
`union-member-density` equivalence. A forced member of the union densely yields
a valid intermediate name whose membership in the source and whose possession
of the original member are both forced. Conversely, the two membership
witnesses can be strengthened successively: equality substitution transfers
the inner membership to the actual outer entry, support closure bounds its
child, and the common stronger condition labels a legitimate union entry.
This equivalence uses no LEM and no generic. Only the conversion from a forced
existential to dense named witnesses uses explicit LEM. Implication and
universal introduction then prove the exact pure `unionSentence` at every
positive condition. The support witness remains under propositional truncation.

[BooleanUnion](../active/current/Forcing/BooleanUnion.agda) consumes shared
BooleanValidity to supply the actual Union top value over any ordinary ZFC
ground and compatible internally coded complete algebra. BooleanAxiomValues
adds this theorem at its existing sealed canonical value head. The actual L
supplier and [LCohenUnion](../active/current/K10/LCohenUnion.agda) use the same
pure-value agreement and ordinary sentence transfer as the four earlier axioms.

The generic Foundation consumer also reuses its now-checked shared core.
ExtensionFoundation re-exports the finite minimum-name/possible-member syntax
from FoundationForcing and calls its `minimum-density` proof. Properness supplies
the required Boolean carrier membership from an accepted coefficient. The
generic picking and quotient argument remain in the generic consumer. Its
public ordinary Foundation statement and finite-induction assumption are
preserved; no external accessibility or selector is added.

The new name construction, generic Union consumer, general Union forcing,
Boolean Union top value, canonical value assembly and changed generic Foundation
consumer have fresh safe exit-0 checks. Actual L Union and the complete
216-source regression remain pending. The remaining ZFC/schema and not-CH top
values, original K10/K11 correspondences and K14 retain their original
acceptance requirements.

The dependency recheck exposes an expensive original L index reading. Complete
safe prefixes show that importing dependencies and defining the index each take
about 5 seconds; adding its path reading reaches a 90-second deadline. A thin
[CohenIndex](../active/current/Forcing/CohenIndex.agda) generic wrapper with a
sealed second Hartogs number and explicit path checks in 97.442 seconds, but
the corresponding concrete prefix still reaches its deadline. Merely wrapping
the completed expression leaves the right endpoint transparent.

Applying the archived birth-site seal to
[OrdinaryHartogs](../active/current/Forcing/OrdinaryHartogs.agda) keeps `hartogs`
opaque and unfolds it locally only for its existing `hartogs-law`. Consumers
use that property; their statements and assumptions are unchanged. This source
checks in 2.088 seconds, CohenIndex in 1.049 seconds, and the isolated complete
L index with its original reading in 5.244 seconds. The original unsealed and
wrapper-only variants are retained with their failed checks. These target
measurements retain dependency interfaces and are not whole-project cold times.

The full client subsequently reaches its deadline while rechecking
FormulaFullness. A complete generic-core prefix checks in 17.801 seconds, so the
ordinary-ZFC supplier is checked separately. A direct fullness theorem forward, following the existing concrete completion
and ordinary ultrafilter clients, also reaches 180 seconds and is restored.
Smaller supplier prefixes pass and locate the remaining costly use at
the concrete completion consumer. The
fresh result and downstream acceptance are recorded in VALIDATION.

The generic proof and the original ZFC supplier are now separated by a compiled
interface in [FormulaFullnessConstruction](../active/current/Forcing/FormulaFullnessConstruction.agda).
The generic WithOperations body and the FromZFC supplier body are both byte-for-byte
unchanged. FormulaFullness retains its original WithOperations and FromZFC public
surfaces. The construction checks in 17.809 seconds and the facade in 15.697
seconds. A same-file opaque-core variant reaches 90 seconds; a separate-core
supplier with the original public forwarding checks in 11.494 seconds. This
measured boundary, rather than a larger heap, is the accepted change.

The complete L check then reports heap exhaustion, exit 251, while rechecking
CohenCompletion. Complete safe prefixes before its maximum supplier and through
its Fullness definition both pass. A direct core call still reaches 90 seconds.
A shared Fullness spelling is being checked at this remaining comparison;
no full L Union or current complete-regression acceptance follows yet.

The canonical Fullness experiment now passes in 6.288 seconds, maximum sampled
RSS 1596752 KiB. CohenCompletion keeps its original Fullness type and uses the
ordinary supplier's definition and theorem together, eliminating a second spelling
of the same value equality. Under its actual name it checks in 6.287 seconds;
LCohenCompletion checks in 46.031 seconds, sampled RSS 7897216 KiB. The L canonical
five-axiom value supplier and ordinary Union client check in 8.376 and 14.659
seconds, respectively. LGeneric also checks in 13.623 seconds. The final countable
Cohen recheck is resource-cancelled while suspended; the complete 216-source
regression then passed 207 targets and reached its 180-second active deadline
at LCohen. Eight later targets were not launched. These terminal results remain
separate from the scoped successes and the earlier completed 210-source run.


## Countable Cohen client memory diagnosis

The 216-source regression stops at its 208th target, K11/LCohen, after 207
successes. The terminal result is runner 124, compiler -9, at 180.328 active
seconds, sampled RSS 7256864 KiB. This is a resource limit, not a type error.
The current ledger retains 215 source/log/stamp successes and one pending client;
the last complete regression remains the preserved 210-source snapshot.

Archive P-p is tested by retaining and removing only this worktree's own LCohen
interface. The unchanged source still reaches a 90-second cap. Complete safe
prefixes then isolate the cost: imports 5.253 seconds, Hartogs definitions and
readers 8.377, order 10.502, and the concrete generic module 37.720. Restricting
that local module alias to the used names reduces its prefix to 18.867 seconds,
but the whole-file variant still reaches 120 seconds. Restricting all local
aliases also reaches 120 seconds. Neither namespace change is promoted.

With narrowed diagnostic aliases, the complete prefix through the real-family
power law passes in 47.157 seconds. A separate compiler trace reaches the body
of embedded-first-hartogs before its bounded interruption. This localizes the
next investigation to that proof. Instrumented traces are diagnostic evidence,
not pure-check timings or website artifacts.

The unchanged generic CohenNotCH proof checks from a fresh module in 24.119
seconds. Its opaque terminal-proof variant checks in 25.158 seconds, but the
concrete client still reaches 120 seconds. An abstract variant reaches its cap
while checking the generic supplier. Explicit carrier arguments on the four
transports also reach 90 seconds. These failed variants remain outside current
research sources; no theorem, namespace or opacity boundary is changed by them.

The separately compiled tail is resource-cancelled after 38.830 active seconds
while suspended for two external jobs. Its verified own PID 5524 is killed to
release resources; no external process is signalled. A complete safe neutral
Hartogs-transport helper and its tail consumer are prepared as unaccepted
probes. The slot watcher starts them only when fewer than two compilers exist.
All checks retain the local compiler, registry, safe flags and 8 GiB heap.


## Prepared Separation schema continuation

The pinned [Boolean separation construction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Closure.lean)
reweights each old root entry by its predicate value; sep_mem uses predicate
stability to identify membership. The prepared native continuation uses bounded
finite-name comprehension, simultaneous strengthening and the existing formula
congruence/regularity results to express the same argument with condition-level
forcing. It imports no arbitrary host supremum or selector.

Five unaccepted probes are recorded with exact hashes in the evidence ledger.
NameSeparations shares a finite source/body predicate and bounded root. Its
known private-module parse error is corrected, with the failed source retained.
SeparationForcing supplies the constructive membership equivalence at positive
conditions. FormulaRenaming covers every formula constructor and arbitrary
finite variable maps, with term readings taken from the existing FOL renaming
module. SeparationSchema uses that agreement under two new binders, the existing
implication and existential rules, and universal closing to target the exact
finite Separation schema. BooleanSeparation adapts that schema to top values
through BooleanValidity. The intended forcing core needs no generic or new LEM;
the Boolean adapter keeps its existing explicit LEM requirement. These are
complete proof-body drafts, not accepted results or new current modules.

Watcher 75090 ends with exit 75 after its 600-second capacity wait. Neither
neutral-transport probe starts. The subsequent process inventory shows three
external Agda processes and no owned compiler. Fresh checks and promotion of
these Separation drafts remain required.

## Checked Separation probes and current integration

The five isolated modules described above now pass with the local compiler,
safe flags and unchanged 8 GiB heap: name construction 1.024 wall seconds,
renaming 9.196, membership 2.049, schema 7.161 and Boolean top values 4.091.
The membership draft initially lacks a type signature for the local density
lemma under abstract; adding that signature discharges the reported metas.
The failing source and log remain separate from the successful revision.

The native [name constructor](../active/current/Forcing/NameSeparations.agda),
[membership proof](../active/current/Forcing/SeparationForcing.agda),
[renaming theorem](../active/current/Forcing/FormulaRenaming.agda),
[finite schema proof](../active/current/Forcing/SeparationSchema.agda) and
[Boolean adapter](../active/current/Forcing/BooleanSeparation.agda) are promoted
with namespace-only edits. The forcing core uses neither a supplied generic nor
LEM; the Boolean adapter retains the existing explicit LEM. It covers every
finite pure Separation instance, with parameters closed universally.

ExtensionSeparation now uses the same root constructor and source predicate.
Its seven public function signatures are byte-for-byte unchanged; actual
consumers still require fresh checks. The sealed canonical value supplier and
its L specialization expose Separation top values. The new
[L quotient client](../active/current/K10/LCohenSeparation.agda) transfers them
through the existing pure value agreement to the same ordinary quotient.
This integrated client is prepared, not yet accepted.

The neutral Hartogs helper and its isolated LCohen tail return compiler 0.
The tail completes its profile at the 180-second guard boundary, exposing an
exit/deadline race in the diagnostic runner. Raw runner 124 evidence is retained;
a corrected-runner warm check returns 0. The cold run has 180.852 active and
215.595 wall seconds, sampled RSS 7872144 KiB. Warm confirmation takes 5.118 wall
seconds and is not a new cold baseline. A specialized Hartogs presentation
helper checks in 1.025 seconds, but its consumer is cancelled only for resource
contention after 72.536 active seconds. Current LCohen and the original milestone
conditions remain unchanged by these diagnostics.

The promoted five-module chain and actual ExtensionSeparation, ExtensionPower,
NameUnions, UnionForcing, ExtensionOperations and ExtensionChoice now each return
0 in the current namespace. The shared BooleanAxiomValues check is wall-cancelled
at 300.361 seconds after 42.882 active seconds, sampled RSS 1231264 KiB; it had
spent most of the interval suspended for external work. There is no type-error
result, and the actual L value and quotient clients are not yet checked.

For the next Power argument, the pinned
[membership extensionality lemma](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Equality.lean)
provides the reusable step from agreement on members to equality of names.
A native condition-level draft isolates that step over the existing atomic
unfolding, membership-entry and symmetry lemmas. Its telescope requires neither
LEM nor a generic filter. The draft remains outside current sources and awaits
checking; it is intended to support normalization by the checked Separation
constructor, rather than assuming an arbitrary host supremum or selector.

The Power continuation now includes two more complete proof-body drafts outside
current sources. NamePowers extracts the existing finite subname predicate,
bounded pool, enlarged support and power-root construction from ExtensionPower.
PowerNormalization uses the accepted Separation member law to prove membership
in the normalized name, proves its pool and source bounds, and invokes the
prepared atomic extensionality lemma to obtain equality under an explicit
condition-local inclusion hypothesis. This is the normalization step in the
pinned Closure power_mem argument. It introduces no host choice or arbitrary
host supremum. These 109- and 87-line drafts pass static boundary checks only;
neither they nor the complete Power sentence have Agda acceptance.

## Accepted L Separation and the next Power proof

[LCohenSeparation](../active/current/K10/LCohenSeparation.agda) now passes against
the actual canonical value supplier and the same ordinary L quotient. For every
finite pure formula, the closed Separation instance has top Boolean value and
holds in that quotient. No generic, ultrafilter or host choice is added as a
module hypothesis. The generic constructor remains parameterized by the ground
structure, ordinary operations, coded condition order and valid constants.

Three isolated safe probes also pass: membership-based atomic extensionality,
the internal bounded power-name pool and Separation-based subset normalization.
They adapt [power_mem](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Closure.lean#L129)
and [le_eq_of_mem](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Equality.lean#L121).
The native pool is internal; its support and normalization are constructed from
the same ordinary ground operations. The complete forcing draft is still
unaccepted and remains outside current sources. Power's Boolean top and ordinary
quotient theorem are not yet claimed.

The neutral Hartogs transport helper now passes in the current namespace. The
complete modified LCohen client is being checked, preserving its public theorem
statements. Inventory is 223 sources with 222 exact accepted rows, not a complete
new regression. All original K10-K14 acceptance boundaries remain unchanged.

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

## Infinity forcing and neutral formula transport

The Infinity construction follows the checked-name membership argument of
[internal_infinity_l](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Operations.lean#L72)
and the existential-witness shape of the
[Boolean Infinity proof](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/ZFC.lean#L80).
The native construction uses a ground inductive set and the existing internal
check recursion, with dense existential witnesses. It does not assume a generic,
host choice, a host omega name or host-indexed Boolean completeness.

CheckMembership proves constructive membership density, empty-name exclusion
and subset transfer. CheckSuccessors proves the constructive successor-density
equivalence. CheckFormulas places the empty and successor formulas in arbitrary
finite environments; explicit LEM enters the successor disjunction converse.
InfinityForcing then proves the entire finite Infinity sentence. BooleanInfinity
transfers it to the existing coded algebra's top value. ExtensionInfinity reuses
that proof while preserving its three public function signatures and inherited
exports, including the checked-membership interface used by GroundEmbedding.

An isolated full draft reached the 180-second active limit. A complete safe
prefix localized 110508 milliseconds to the formula agreement application.
Following the archived P-i and P-v conversion discipline, FormulaTransport
specializes the generic congruence proof at neutral parameters and exposes it
through the consumer's existing Inference spelling. Its opaque proof still
accepts arbitrary constants, finite environments and pointwise forced equality.
The same agreement application then takes 12 milliseconds; the complete prefix
falls from 131.758 to 22.850 wall seconds. Both prefixes are fully checked;
these target timings retain dependency interfaces and are not cold baselines.

The complete isolated InfinityForcing, BooleanInfinity and ExtensionInfinity
reuse probes return 0 in 168.172, 85.150 and 68.520 wall seconds, respectively.
Every check uses the pinned local compiler, safe flags and the unchanged 8 GiB
heap. Earlier parse, argument-alignment and deadline diagnostics remain distinct
from these successes. The authorized external PID 54051 was already absent at
revalidation, so no termination signal was sent.

Before promotion, all 229 accepted source files, logs, stamps and the ledger were
preserved under the ignored infinity-before/current-229-checked snapshot. Six
new generic modules, the reused ExtensionInfinity and a new LCohenInfinity
client are now in current sources. Namespace changes and two unused-import
removals are recorded exactly. Canonical BooleanAxiomValues and its L supplier
gain Infinity top proofs. Current inventory is 236 Agda sources and 238
intentional files. Current-namespace checks, actual L acceptance and the complete
236-source dependency regression remain pending. Choice, Collection/Replacement,
not-CH top values and original K10/K11/K14 acceptance remain open.


All 12 current Infinity integration checks return 0 in session 78843. The general
forcing proof takes 157.987 wall seconds, BooleanInfinity 82.133 seconds and the
shared generic ExtensionInfinity 65.562 seconds. GroundEmbedding and
ExtensionTheory pass against the reused interface. Canonical BooleanAxiomValues
takes 191.960 seconds and its L specialization 91.796 seconds. LCohenInfinity
then proves the actual ordinary quotient Infinity sentence in 8.337 seconds,
with only original LEM and the same model as the other axiom clients. These
are retained-interface target checks under the unchanged 8 GiB heap, not cold
baselines. The L supplier's sampled RSS is 8607616 KiB, including runtime
overhead outside the managed heap. Current inventory has 236 exact successful
rows, 111 scoped rows and no pending source hash. A complete dependency
regression is still required; original K10-K14 completion is not claimed.


The isolated CollectionWitnesses probe returns 0 in 2.085 wall seconds after a
module-alias layout correction. It generalizes the finite witness formula in
the existing ExtensionCollection and pinned
[internal_collection_l](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Collection.lean#L19)
to arbitrary constants and finite parameter environments. Ground Collection
produces a truncated witness pool; Separation retains valid names and the
existing family-support supplier gives a common internal support. The public
pool-witness theorem returns a bounded witness whenever the body is forced.
Explicit LEM decides only the nonempty witness case. No generic, condition-order
axiom, membership induction or host selector is needed by this helper. It remains
outside current sources; Collection/Replacement forcing, top values and ordinary
quotient acceptance are not established by this probe. A separate constructive
name-root/density probe is prepared and remains unchecked.


The separate NameCollections probe now returns 0 in 2.088 wall seconds. It
constructs the constant-label name over an internally bounded family of valid
names and proves its exact entry reading and membership-density equivalence,
without LEM. Together these isolated helpers supply the pool and name-constructor
parts of the Collection argument. The implication/existential forcing proof,
finite-schema closure, canonical top value and actual L consumer remain open.
Both probes stay outside the 236-source regression and its acceptance claims.


## Complete 236-source Infinity regression

The complete sorted dependency regression in session 67129 returns 0 for all
236 current sources in 664.322 wall seconds. K11/LCohen returns 0 in 231.630
seconds against the integrated dependencies. Every source matches its pre-run
hash, and all checks retain the local compiler, safe flags, fixed 8 GiB heap
and machine-wide resource guard. No external process is signalled. This is a
retained-interface regression, not a cold full-Origin performance baseline.

The accepted commands are `python3 _build/forcing-validation/infinity-current-sequence.py`
(12 target checks, exit 0) and `python3 _build/forcing-validation/infinity-full-regression.py`
(236 target checks, exit 0). The ledger contains 236 exact successful
source/log/stamp rows, 111 scoped rows, no pending current source and 238
intentional current files. The complete 229-source snapshot remains separately
available. The two checked Collection helpers remain isolated and do not alter
this source set or establish Collection/Replacement. Original K10/K11 bridges,
Choice, Collection/Replacement, not-CH top values and K14 remain open.


## Collection schema forcing and shared generic supplier

The generic-free Collection construction follows the pinned
[internal_collection_l](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Collection.lean#L19)
argument. Ground Collection over the product of a source support and condition
set supplies a finite-formula witness pool. Separation retains valid names;
the existing family-support construction bounds them. NameCollections builds
the constant-label name and gives its exact entry and membership-density laws.
CollectionForcing strengthens actual membership witnesses, obtains a bounded
formula witness, and transports its input through the existing forced equality
interface. It does not use a supplied generic, host selector or ground Choice.

CollectionSchema discharges the forcing antecedent, bounded existential result,
arbitrary finite parameter environment and universal closure of the exact
collectionCore formula. Constants remain arbitrary valid named parameters.
Explicit LEM is used in witness-existence decisions and the forcing elimination
rules. BooleanCollection derives each Collection sentence's top value for the
existing internally coded complete algebra and ordinary ground-ZFC supplier.
The complete isolated CollectionForcing, CollectionSchema and BooleanCollection
probes return 0 in 3.129, 6.253 and 3.128 wall seconds, respectively.

The existing generic ExtensionCollection now has an isolated reuse implementation
that consumes the whole Collection forcing schema through canonical truth and
an explicit finite-formula interpretation reading. It returns 0 in 26.030 wall
seconds. Both public theorem signatures, named-collection and hasCollection,
and the inherited public interfaces remain unchanged. The previous duplicate
witness collection and name construction are removed from this consumer.

Before promotion, all 236 accepted sources, logs, stamps and the ledger are
preserved under the ignored collection-before/current-236-checked snapshot.
Five new generic modules and the reused ExtensionCollection are promoted by
namespace-only edits. Canonical BooleanAxiomValues and its L supplier gain the
Collection schema top value, with LCohenCollection as the new ordinary quotient
consumer. Current inventory is 242 Agda sources and 244 intentional files.
Current-namespace checks, the actual L client and a complete dependency regression
remain pending. Replacement, Choice, not-CH top values, original correspondences
and K10-K14 completion remain open. The fixed 8 GiB heap, safe flags and machine
process limit are unchanged; no external process is signalled.


All 13 current Collection integration checks return 0 in session 26935. The
generic CollectionSchema takes 6.241 wall seconds, BooleanCollection 4.180
seconds and the reused ExtensionCollection 26.033 seconds. ExtensionInfinity,
ExtensionTheory, ExtensionChoice and GroundEmbedding all pass against the
changed supplier. Canonical BooleanAxiomValues takes 188.448 seconds and its
actual L specialization 89.558 seconds. LCohenCollection then proves every
finite Collection instance in the same ordinary quotient in 8.316 seconds,
with only original LEM. The L supplier's maximum sampled RSS is 8612592 KiB,
including runtime overhead outside the fixed managed heap. These are
retained-interface target checks, not cold baselines. The ledger has 242 exact
successful source/log/stamp rows, 118 scoped rows and no pending source hash.
The complete 242-source dependency regression is running. Replacement, Choice,
not-CH top values and the original K10/K11/K14 integration remain open.


## Complete 242-source Collection regression

The complete sorted dependency regression in session 78686 returns 0 for all
242 current sources in 700.475 wall seconds. K11/LCohen returns 0 in 233.416
seconds against the integrated dependencies. Every source matches its pre-run
hash; all checks use the local compiler, safe flags, fixed 8 GiB heap and
machine-wide process guard. No external process is signalled. This is a
retained-interface regression, not a cold full-Origin performance baseline.

The accepted commands are `python3.11 _build/forcing-validation/collection-current-sequence.py`
(13 target checks, exit 0) and `python3.11 _build/forcing-validation/collection-full-regression.py`
(242 target checks, exit 0). The ledger contains 242 exact successful
source/log/stamp rows, 118 scoped rows, no pending current source and 244
intentional current files. Complete 236-source evidence is preserved separately.
Original K10/K11 correspondences, Choice, Replacement, not-CH top values and K14
remain open.


## Replacement from the shared Collection pool

ReplacementBounds reuses CollectionWitnesses and NameCollections for arbitrary
named constants and finite environments. At any stronger condition, an actual
source entry produces a bounded representative for a forced relation witness.
Forced functionality identifies the original output with that representative.
Atomic membership density then places every image witness in the same bounded
name. No totality assumption is imposed on the relation. ReplacementImages uses
the existing SeparationForcing construction to cut out exactly the image, with
an explicit finite existential-formula reading.

ReplacementSchema decodes the exact functionality antecedent, handles both
directions of image membership, introduces the actual name, and closes every
finite replacementCore instance. BooleanReplacement passes this result through
the existing BooleanValidity interface. This adapts the shared witness pool
from the pinned internal Collection argument and the native OrdinaryTheory
image-by-Separation derivation; it does not assume that the upstream Collection
schema is itself the native Replacement schema. No generic, ground Choice,
membership induction, host selector or new ambient axiom is added. Explicit LEM
remains an argument to the finite witness decisions and forcing eliminations.

The isolated ReplacementBounds, ReplacementImages, ReplacementSchema and
BooleanReplacement checks return 0 in 3.118, 6.260, 9.371 and 4.176 wall seconds,
respectively, with the fixed 8 GiB heap. An initial private-name qualification
error is preserved separately and corrected to use the exported nested
Separation.separationRoot. A later launch observes two compilers and exits 75
without spawning; the guarded retry waits for capacity and succeeds. No external
process is signalled. Four modules are promoted by namespace-only changes;
canonical BooleanAxiomValues and its actual L supplier gain replacement-top,
and LCohenReplacement is the new ordinary quotient client. Current inventory
is 247 sources and 249 intentional files. Complete 242-source evidence is
preserved before promotion. Current namespace checks, the actual L consumer
and the new dependency regression are pending. Choice, not-CH top values and
the original K10/K11/K14 correspondence and integration obligations remain open.


All seven current Replacement integration checks return 0 in session 46379.
ReplacementBounds takes 3.108 wall seconds, ReplacementImages 6.235 seconds,
ReplacementSchema 9.352 seconds and BooleanReplacement 4.170 seconds. Canonical
BooleanAxiomValues takes 190.626 seconds. Its L specialization takes 7.287
seconds, and LCohenReplacement proves every finite Replacement instance in
the same ordinary quotient in 8.351 seconds. Only the original LEM is required.
These are retained-interface target checks, not comparable cold baselines.
Current evidence contains 247 exact source/log/stamp rows, 123 scoped rows and
no pending current source hash. The complete 247-source dependency regression
is running. Choice, not-CH top values and original correspondence/integration
obligations remain open.


## Complete 247-source Replacement regression

The complete sorted dependency regression in session 63196 returns 0 for all
247 current sources in 463.933 wall seconds. All source hashes match the pre-run
set, and no target is pending. This is a retained-interface regression; the
5.193-second LCohen row reuses its unchanged checked dependencies and is not a
fresh elaboration comparison with the 233.416-second Collection regression.
Every launch retains safe flags, the local compiler and registry, the fixed
8 GiB heap and the machine-wide process guard. No external process is signalled.

The accepted commands are `python3.11 _build/forcing-validation/replacement-current-sequence.py`
(seven target checks, exit 0) and `python3.11 _build/forcing-validation/replacement-full-regression.py`
(247 target checks, exit 0). Current evidence contains 247 exact successful
source/log/stamp rows, 123 scoped rows and 249 intentional files. The complete
242-source snapshot is preserved separately. All native ZF axioms and finite
schemas now have individual proofs in the same actual L ordinary quotient,
under only original LEM. A combined theorem package, Choice, not-CH top values
and original correspondence/final-constructor obligations are still required.

## Isolated Choice name and transversal construction

NameChoices extracts the finite selection formula and actual name construction
from the existing generic ExtensionChoice argument, following the pinned
[internal_choice_l](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Choice.lean#L20).
It uses the existing internal support and well-order, proves exact entry and
membership-density readings, and proves minimum uniqueness under forced equality
of the target names. Source validity supplies the coefficient's membership in
the condition set when lowering Source; no extra order assumption is introduced.
The corrected probe returns 0 in 2.083 wall seconds. Its earlier module-alias
layout and missing coefficient-bound failures are preserved separately.

ChoiceForcing uses this name to prove uniqueness for disjoint cells at all
stronger conditions. Nonempty-cell density supplies an actual supported child;
the existing minimum-density theorem then selects an entry, and the atomically
transported minimum gives the complete named transversal. Truncated internal
well-order existence supplies the final choice-name theorem. The full probe
returns 0 in 3.120 wall seconds. The 2.082-second accepted uniqueness-only prefix
is preserved before extending it. Neither helper requires a supplied generic,
Collection, membership induction, LEM or host Choice. Ground HasWellOrder is an
explicit parameter of the final existence theorem. These probes remain isolated
outside the 247-source regression. The Choice formula interpretation, Boolean
top value, generic consumer reuse and actual L adapter are still required.


## Choice forcing and the unified ZFC package

ChoiceSchema converts the shared semantic transversal into the exact finite
nonempty/disjoint/transversal formulas and closes choiceSentence, for arbitrary
named constants. Its corrected isolated check returns 0 in 65.613 wall seconds.
The initial unmatched-parenthesis diagnostic and exact failed source are kept.
An additional neutral universal-introduction helper returns 0 in 65.685 seconds,
so it is not adopted: this measurement does not improve the accepted proof.
BooleanChoice obtains the top value through BooleanValidity in 181.202 wall and
131.198 active seconds, including a resource pause for other compilers. Ground
ZFC supplies internal well-orders through the existing explicit LEM adapter.
No host choice or supplied generic is used by the Choice forcing/top-value proof.

ExtensionChoice now derives its ordinary generic sentence from this same proof
through canonical-truth. The isolated reuse client returns 0 in 104.146 wall
seconds. Both public hasChoice/hasUniqueChoice signatures and the inherited
public exports are byte-identical; Selection, selectionFormula and their reading
are moved unchanged to NameChoices and reexported. This follows the pinned
[internal Choice construction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Choice.lean#L20).
The reference Boolean proof's host selector is not an additional assumption of
this native construction.

The five accepted probes are promoted by namespace-only changes. The current
BooleanAxiomValues draft adds choice-top and a uniform zfc-top dispatcher over
all native ZFC axiom and finite-schema constructors. OrdinaryQuotient consumes
that dispatcher and its existing all-formula ordinary-ultrafilter truth to
assemble modelsZFC and ordinaryZFC. LCohenChoice and LCohenTheory exercise the
same actual L quotient with only original LEM, retaining its internally supplied
ultrafilter. These new assembly proofs are undergoing current-namespace checks;
their signatures do not by themselves establish acceptance. Inventory is 253
sources and 255 intentional current files, with the complete 247-source snapshot
preserved before promotion. The remaining non-CH and original correspondence
obligations, and full K14 acceptance, stay open.


All 12 Choice/ZFC integration targets now return 0. The first sequence completes
eight targets, including the unified BooleanAxiomValues supplier in 309.179 wall
and 297.726 active seconds, then reports a missing qualified OrdinaryTheory
import. The failed source and log are preserved. After adding that import, the
remaining four checks all pass: OrdinaryQuotient 4.163 seconds,
LCohenAxiomValues 79.107 seconds, LCohenChoice 8.329 seconds and LCohenTheory
6.235 seconds. The L supplier reaches 8369952 KiB maximum sampled RSS; the fixed
8 GiB managed-heap limit is unchanged. These are target checks with retained
dependencies, not cold performance baselines.

Thus the same actual L ordinary quotient now has modelsZFC and ordinaryZFC,
with every native axiom and finite schema, under only original LEM. No supplied
generic, externally countable ground, host selector or unconstructed ultrafilter
is an added module input. Current evidence contains 253 exact successful
source/log/stamp rows and 129 scoped rows, with no pending source hash. The
complete 253-source dependency regression is running. This closes the native
ZFC assembly, while non-CH top values, original theory/CH and forcing-presentation
correspondences, and full K14 acceptance remain open.


## Isolated CCC transfer to the actual L completion

ChainConditionTransfer transfers the same internal cardinal bound along a finite
definable relation with positive witnesses and preservation of compatibility.
Internal uniformization selects a ground condition for each target antichain
member. The range is a ground antichain and the selected graph is injective;
composition with the original bound proves the target bound. This general core
uses ordinary ZF plus internal Choice, without LEM or a host selector. It follows
the uniformization/range/injection pattern already adapted in CCCFibers from
[the pinned internal fiber bound](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/CCC/Bounds.lean#L82).
The first probe lacked a local type signature inside abstract; after adding
A : S, the complete probe returns 0 in 2.076 wall seconds. Failed bytes remain
preserved separately.

RegularOpenCCC instantiates this relation by membership of a condition in a
regular-open set. The existing truncated principal density supplies witnesses;
regular-open downward closure turns compatible selected conditions into a common
nonzero principal element. The resulting completion CCC check returns 0 in
2.088 seconds. CohenCompletionCCC applies the existing finite-function CCC and
returns 0 in 5.196 seconds. LCohenCompletionCCC checks the original actual L
second-Hartogs algebra in 19.764 seconds with only original LEM. No generic,
external countability or ordinary-ultrafilter join primeness is assumed. All
four probes remain outside current sources during the 253-source regression;
these results do not yet establish the non-CH Boolean top value.


The next isolated extraction moves the existing finite possible-cover formulas
unchanged into PossibleCoverSyntax, then moves the actual Separation cover and
its internal cardinal bound into CCCPossibleCover. The latter takes only the
coded order, CCC, an internal index bound and a condition excluding collisions;
it does not require a generic. Its exact member reading, subset law and
possible-value inclusion retain the same set definition. CCCSetCover reuses that
construction for the existing generic theorem, preserving all three public
function signatures. The syntax, shared cover and reuse checks return 0 in
2.089, 2.077 and 7.287 wall seconds.

CCCDenseBound then derives a ground injection bound from positive-condition
density of values for each old source element and exclusion of collisions. The
shared cover contains every old source element, so restricting its actual
injection proves the bound. This isolated check returns 0 in 2.074 seconds.
The density and no-collision inputs are explicit intermediate obligations;
connecting them to the exact forced injection formula is still required. These
four additional probes stay outside the 253-source regression and do not claim
an ordinary-ultrafilter genericity law or a completed non-CH theorem.


## Complete 253-source Choice and ZFC regression

Every current target returns 0, 253/253, with unchanged pre-run source hashes.
The retained-interface regression records 723.247 seconds of accumulated run
time; it resumes after capacity-only exit 75 at 152 and 225 completed targets.
Those guards start no additional compiler, and the prior reports are preserved.
Final session 69833 returns 0. K11/LCohen is freshly checked against the Choice
reuse dependencies in 233.343 seconds. The 8 GiB heap and all safe flags remain
unchanged, and no external process is signalled.

The accepted commands are choice-current-sequence.py plus its four-target
import-correction continuation, and choice-full-regression.py plus the guarded
pending-target resumes. Their full paths, commands, source/log hashes and
individual exit codes are in the retired per-run ledger. The current ledger
has 253 exact successful source/log/stamp rows, 129 scoped rows and 255 intentional
files. This accepts the native complete ZFC package at the actual L ordinary
quotient. It does not close non-CH values, original correspondences or K14.


## Current CCC completion and shared-cover integration

A snapshot preserves all 253 accepted sources, logs, stamps, the ledger and the
complete regression report. Eight isolated probes are promoted by namespace-only
changes: seven new modules and CCCSetCover's reuse implementation. The moved
finite formula declaration block is byte-identical, and all three public generic
cover theorem signatures and the ordinary-theory telescope are unchanged.
Current inventory is 260 Agda sources and 262 intentional files. Current checks
include the actual L completion CCC and the existing cardinal, CohenNotCH and
countable LCohen consumers; the complete new regression has not yet been accepted.
Non-CH Boolean values and the original correspondence obligations remain open.


All 11 current CCC integration targets return 0 in session 62836. The actual L
completion CCC holds with only original LEM. CCCSetCover passes with its reused
pool in 7.291 wall seconds; CCCCardinals takes 6.241 seconds and CohenNotCH
24.997 seconds. K11/LCohen is rebuilt against these dependencies in 222.969
seconds, with 8586320 KiB maximum sampled RSS and the fixed 8 GiB managed heap.
No external process is signalled. All 260 current sources have exact successful
source/log/stamp rows, with 136 scoped rows. The complete 260-source dependency
regression is running. These results establish the new CCC and cover interfaces;
the exact forced injection suppliers and non-CH Boolean value remain required.


## Complete 260-source CCC regression

The guarded complete regression returns 0 for all 260 sources in session 87030.
Every pre-run source hash matches; the accepted ledger contains 260 successful
source/log/stamp rows and 136 scoped rows. The run takes 784.434 wall seconds
including resource waits and uses retained interfaces. Three launch-time
capacity retries start no compiler. K11/LCohen returns 0 in 5.210 seconds with
its previously rebuilt interface retained; that is not a fresh elaboration
measurement. All safe flags and the 8 GiB managed heap remain unchanged.
No external process is signalled. The exact command, sources and logs are
recorded in the retired per-run ledger.

The generic CCC transfer, actual L completion CCC and shared possible-value
cover interfaces are accepted at this checkpoint. Connecting an exact forced
injection to the density and noncollision inputs, proving the non-CH Boolean
value, and completing the original correspondence obligations remain required.


## Canonical checks and the forced-injection bound

CheckBounded gives universal instances and existential density over a canonical
check name with arbitrary finite environments and named constants. CheckAbsoluteness
proves the complete production Delta-zero agreement with ground satisfaction.
CheckForcing seals the canonical construction where it is defined; removing that
opaque wrapper recovers the preceding declarations and bodies byte for byte.
The existing CheckMembership consumer remains byte-identical.

BooleanOrderReflection constructs enough internal ordinary ultrafilters to
separate Boolean order. BooleanModelTransfer reuses their existing full ordinary
ZFC quotients and all-formula truth to transfer ordinary semantic consequences.
BooleanFunctionRules supplies pair uniqueness, typed totality, injectivity and
entry-membership. FunctionRenaming separates finite syntax identities from
semantic conversion. BooleanCheckPairs and BooleanEntryValues connect those
formulas to the existing check-name and possible-value interfaces.

BooleanInjectionBound then proves that an actual forced injection from check X
to check Y yields an internal ground bound from X into the product of the bound
on Y and the antichain bound. Its density and no-collision hypotheses are now
proved from the forced injection. The theorem retains arbitrary coded complete
Boolean algebras, finite environments, named constants and cardinal bounds.
It uses ordinary ground ZFC and explicit LEM, with no supplied generic, external
choice or assumed genericity of an ordinary ultrafilter.

The archived LESSONS.md rules P-i A/B/C/E/F guide the conversion boundaries:
seal constructions at birth, keep formula/environment arguments neutral, and
make substitution endpoints explicit. The decisive final adapter keeps both
environments neutral in its signature and performs the renamed forcing proof
inside its body. The isolated complete bound returns 0 in 26.049 wall seconds,
with 1528352 KiB maximum sampled RSS and the fixed 8 GiB heap. Previous bounded
diagnostics and successful source/log hashes remain in the evidence ledger.

Nine new modules and the constructor seal are promoted by namespace changes
only. A snapshot retains the complete preceding 260-source regression. Current
consumer checks return 0 for all 19 targets, including the actual L clients and
the rebuilt countable LCohen consumer. The complete 269-source dependency
regression also returns 0 with all source hashes unchanged, in 616.773 wall
seconds including resource waits and using retained interfaces. The non-CH Boolean value,
original correspondences and final K14 acceptance remain open.


## Isolated cardinal and canonical-check continuation

The existential cardinal-bound consumer and its negative corollary now pass,
retaining the general product of the antichain and codomain index bounds. The
first- and second-Hartogs forced non-injection consequences also pass. These
are isolated successes, not yet a changed current checkpoint or the complete
Hartogs preservation theorem.

The constant-map and environment-renaming interfaces separate finite syntax
identities from forcing conversion. CheckFormulaLifting uses them over any
condition order to lift a ground Delta-zero formula into an arbitrary named
finite environment. Its canonical-check consumers prove the actual injection,
ordinal and natural-number formulas. The natural-number consumer uses an
ordinary ZFC equivalence with a bounded ordinal, inductive and discrete
criterion. The remaining cardinal-comparison assembly and full preservation
consumer are being checked separately. The 269-source current regression and
all original completion flags remain unchanged.


## Current cardinal and preservation integration

BooleanCardinalBound turns a forced existential injection into the general
internal product bound and its negative forcing consequence. BooleanCheckFunctions,
BooleanCheckOrdinals and BooleanCheckNaturals use the shared constant-map and
Delta-zero lifting interfaces. BooleanCheckCardinality then preserves ground
cardinal comparisons. NaturalCriteria supplies an actual bounded characterization
of the internal natural-number object, with both directions proved in ordinary
ZFC under the existing explicit LEM.

BooleanHartogsPreservation combines checked ordinalhood, the bounded-universal
reading over checked predecessor sets, and the CCC product exclusions. It proves
the complete first and second Hartogs laws for the canonical check objects.
No supplied generic, external enumeration or host choice is used. The algebra,
finite named environment, constants and ground natural/Hartogs objects stay
explicit, preserving reuse beyond Cohen.

All fourteen promoted modules pass current checks in session 35763. The previous
269 sources remain byte-identical in the 283-source tree, and their complete
regression is preserved separately. The complete 283-source dependency regression
is running. The next Boolean top-value and actual L/Cohen consumers remain to be
constructed and checked, alongside the original correspondence obligations.


The complete 283-source cardinal/preservation regression returns 0 in session
82002, with every pre-run source hash unchanged, in 544.351 wall seconds using
retained interfaces. All fourteen new current modules and the unchanged prior
269-source dependency closure are accepted together. Isolated top-value and
canonical pure-evaluator consumers also pass; they are not yet promoted. The
actual L/Cohen preservation instance, Cohen-family/non-CH values and original
correspondence obligations remain on the same critical path.


## Cohen Boolean fibers and ordinary-ultrafilter non-CH

The new general chain constructs checked relation names and transfers raw
condition density through the actual regular-open principal map. The Cohen
one-bit graph and its row names reuse the existing coordinate split-density
proof. RelationFibers packages the ordinary internal fiber-function argument;
BooleanFiberRules transfers it to arbitrary named finite environments.
CohenBooleanFibers proves the exact row/graph relation, and
CohenBooleanSeparation proves the internal injection from the checked index
set into the power set of the checked natural-number object. The graph is an
actual internal name, not a host-indexed selector.

BooleanContinuum combines natural-number preservation, first/second Hartogs
preservation and that internal injection into the existing negative Continuum
sentence. CohenBooleanNotCH supplies those premises for the actual Cohen
completion. PureBooleanValidity identifies the value with the same opaque pure
evaluator used by the ZFC axioms, with any correct reading of the Boolean
order. CohenBooleanValues exposes the canonical completion interface.
CohenOrdinaryNotCH then proves the negative sentence in the same ordinary
ultrafilter quotient that carries the complete ordinary ZFC package. Its
ultrafilter is a legitimate input of the general theorem; it need not meet
dense sets or be prime for arbitrary joins. The concrete L supplier has not
yet been accepted as a consumer of this non-CH theorem.

The existing generic supplied-poset theorem and these Boolean results retain
the original presentation and specialization comparison obligations. This
work does not identify a historical CH/GCH predicate with a new predicate by
fiat, and it does not close K10-K14 before those obligations and the actual L
client are checked. The general modules retain arbitrary named constants and
finite environments where their statements require them.

The archive's formula-spelling and neutral-parameter techniques resolve two
measured boundaries: quantified fiber assembly and pure-value interpretation.
Moving the classical equality split out of the forcing telescope resolves the
row-separation heap failure. A separate birth-site seal of the completion
carrier did not improve the concrete dependency: it made LCohenCompletionCCC
exhaust the fixed 8 GiB heap. That experiment is preserved and reverted; all
283 prior current sources are again byte-identical. The complete predecessor
is preserved under _build/forcing-validation/cohen-non-ch-before.


## Actual L Cohen ordinary model

K14.LCohenGround and K14.LCohenModel now provide the concrete native endpoint.
The first module seals the actual ordinary L ZFC proof package at its birth,
constructs omega and its first two Hartogs objects, builds the internally coded
Cohen completion and proves the native non-CH Boolean top value. The second
constructs ordinary-ultrafilter existence internally, extracts its actual
finite-formula L witness, decodes its proper-filter and decision laws, and
uses that same filter in the ordinary quotient. The quotient is inhabited,
has the two equality readers, satisfies every native ZFC axiom/schema, and
satisfies the negative Continuum sentence and its semantic reading.

Only the universe and original LEM parameter remain. The construction makes
no assertion of external well-foundedness or of a generic over the whole L.
The successful opacity boundary concerns the ground proof package, not the
completion carrier; the earlier carrier-seal experiment remains reverted.
The two fresh current checks return 0 within the fixed 8 GiB heap. Exact
commands, hashes and resource samples appear in [the validation record](VALIDATION.md#actual-l-cohen-ordinary-model).

This adapter uses its own same structure for both ZFC and non-CH. It is not
identified definitionally with the older adapter whose ground proof argument
is transparent. Original presentation and generic-specialization bridges,
legacy ordinary theory and CH/GCH compatibility remain separate required proofs.

## Continuum and historical ordinary theory compatibility

Thirteen additional current modules pass scoped safe checks. The three
Compatibility modules are faithful ports of the original hProp cardinal and
CH/GCH-omega syntax and ordinary theory record through the current FOL
interface. They preserve the historical predicates rather than redefining
them as native predicates. The fidelity audit records the exact substitutions
and verifies the archived hProp semantics and structure sources.

The injection comparison constructs an internal restriction of the historical
graph to its declared domain. The ordinal comparison uses finite-formula
membership induction and Foundation, not external well-foundedness. These
results give cardinal and CH/GCH-omega predicate equivalences. Native ordinary
ZFC supplies the original Collection, induction, Bell Infinity and transversal
record; no reverse implication without equality and inhabitation is claimed.

The general and concrete consumers prove the original negative CH/GCH-omega
sentences. The general consumer retains arbitrary ordinary ground ZFC, explicit
LEM and a supplied Cohen generic. The concrete K14 consumer uses the already
constructed L Cohen model and only its original LEM parameter. Native GCH syntax
and its negative consequence, and canonical omega/first-Hartogs/second-Hartogs
identification, are also checked. All 303 predecessor sources remain unchanged.
Original poset/Boolean name and evaluator translations and generic-specialization
correspondences remain separate obligations.

## Generic correspondence and internal name maps

Fifteen additional modules pass fresh current checks with exit 0 in session
51257, 65.995 wall seconds, under GHCRTS="-A64m -I0 -M8g" and the machine-wide
two-compiler guard. The exact ledger contains 331 source/log/stamp rows and
207 scoped rows. The previous complete 316-source checkpoint is preserved
under _build/forcing-validation/generic-names-before/current-316-checked;
all its source bytes remain unchanged. The complete 331-source dependency
regression returns 0 in session 65175, 819.510 wall seconds with retained
interfaces. All pre-run source hashes match. The report SHA-256 is
aa43f2c54d148741c246a3c6f72fe60f2af60bbf4977bd4ab4fbea2e7138e862.

RegularOpenRefinement handles preorders without assuming separativity or
reflection of raw order by the principal map. RegularOpenGenericForward and
RegularOpenGenericBackward use actual finite codes for translated dense
predicates. RegularOpenGenericCorrespondence proves both filter roundtrips.
CohenGenericCorrespondence uses the existing concrete completion carrier and
order. CountableRegularOpen and LCohenGenericCorrespondence supply the generic
from the existing enumeration facility and the actual L-derived countable
ground respectively. They do not claim that the ordinary ultrafilter over the
whole L construction is generic.

NameMapSyntax, NameMapRecursion, NameMapConstruction and NameMapProperties
construct internally recursive graphs using finite entry induction, Collection,
Separation and uniqueness. Relational coefficient maps may have several
outputs. RegularOpenNames maps poset coefficients to principal regular opens
and expands a regular open into all its positive member conditions. Both maps
produce valid names and have exact entry formulas. CohenNameMaps and
LCohenNameMaps use the actual Cohen and L completion carriers; the forward
coefficient graph agrees with the existing principal graph. The L client has
only LEM (ℓ-suc ℓ), besides its universe parameter.

These results supply actual name constructors and generic correspondence.
Atomic equality/membership preservation, all-formula preservation and the
resulting ordinary quotient correspondence remain to be proved. No external
well-foundedness, host choice, generic over the whole L, or additional milestone
hypothesis has been introduced. The original acceptance scope is unchanged.


## Name semantics and ordinary quotient correspondence

The 2026-10-06 continuation preserves the complete 331-source checkpoint under
_build/forcing-validation/semantic-correspondence-before/current-331-checked.
Twenty isolated safe modules are promoted by namespace substitution only.
The research tree now has 351 sources. All 20 new modules pass fresh current-path
checks with exit 0 in session 48626, 315.977 wall seconds including compiler-capacity
waits. The ledger has 351 exact successful source/log/stamp rows, 227 scoped rows
and no pending source hashes. The full 351-source dependency regression returns
0 in session 37158, 846.642 wall seconds, with retained interfaces and unchanged
pre-run source hashes. This is not a cold baseline.

Internal finite entry induction proves that the constructed forward name map
preserves atomic equality and membership. The reverse translation followed by
the forward translation is forced equal to the original Boolean name. Formula
induction then proves preservation for every finite formula, with arbitrary
valid named constants and environments. The actual regular-open Boolean value
agrees with the poset forcing predicate at principal conditions. Filter truth
and supplied-generic truth have separate precise comparison statements.

The induced maps on ordinary name quotients are inverse isomorphisms and
preserve equality, membership and all-formula satisfaction. A general ordinary
ZFC transport theorem includes all finite schemas. Separate semantic invariant
lemmas preserve natural-number and Hartogs objects, power sets, internal
injections and cardinal comparisons. The actual supplied-generic Cohen client
proves ZFC and native not-Continuum for both quotient presentations. The
countable-ground client constructs its own generic from an explicit enumeration;
enumeration is absent from the general interfaces.

The initial broad Cohen value client exhausted the fixed heap or reached the
active deadline. Direct proof forwarding passes in session 36766, 4.124 seconds.
The quotient isomorphism passes in session 9858, 5.158 seconds; its actual Cohen
non-CH client passes in 15881, 35.078 seconds. The countable client passes in
76743, 68.099 seconds. A narrowed L-derived countable-ground client also passes
an isolated check in session 50577, 56.744 seconds; it is not yet promoted.
The general pure-value normalization now passes in session 15008, 3.104 seconds;
the regular-open pure bridge passes in 68862, 5.164 seconds, and its Cohen
consumer in 15336, 5.163 seconds. The combined concrete cardinal client passes
in 92800, 154.811 seconds, after sealing the target ordinary ZFC proof package
and narrowing invariant exports. Earlier failed variants remain preserved.
These additional clients remain isolated and are not part of the 351-source
regression. Every result retains safe checking, the fixed 8 GiB
heap and the machine-wide two-Agda limit; no external process is signalled.

The general name construction follows the pinned YesMetaZFC internal relational
name-map method. Its semantic comparison uses the established finite atomic
matching theorem and regular-open refinement; it assumes neither separativity
nor external accessibility. This extends the existing route and does not close
remaining historical arbitrary-truth-algebra correspondence or full K10-K14
acceptance. Exact source, log, stamp and failed-probe evidence is retained in
the retired per-run ledger.

## Concrete presentation and finite-map correspondence

The continuation adds 15 previously isolated modules to the current research
tree, for 366 sources, with the complete 351-source predecessor preserved and
all preceding source bytes unchanged. All 15 fresh current checks return 0 in
session 28561, in 407.155 wall seconds; the complete 366-source dependency
regression returns 0 in session 69673, in 745.798 wall seconds, with retained
interfaces and unchanged pre-run hashes. This is not a cold baseline. The general pure-value comparison is
kept at the arbitrary internal-preorder layer. The concrete L client consumes
the same LCohenGround algebra and canonical evaluator, retaining only its
original LEM. A proved reading for an opaque formula judgment avoids repeated
expansion of concrete ZFC and non-CH sentences.

The supplied-generic Boolean client now carries canonical omega/Hartogs
identification, the ground embedding, an internal injection into the actual
power set of its canonical omega, and native and historical negative CH/GCH
consequences. The L-derived countable Boolean client uses the existing concrete
generic. General interfaces remain independent of enumeration and of L.

Historical finite and map formula bodies are preserved explicitly. The new
proofs equate closure-family finiteness with internal finite cardinal bounds,
compare functional relations and actual finite-map carriers, and prove reverse
inclusion and compatibility agree. Old CCC2 agrees with the current predicate
on carriers whose members are all positive; the three old CCC definitions
remain distinct, with their complete equivalence still open in this integration.
These results retain the original milestone scope and leave the historical
name/evaluator and arbitrary truth-algebra comparisons explicit. See
[the exact acceptance evidence](VALIDATION.md#concrete-presentations-and-historical-finite-map-compatibility).

## Historical names and all three chain conditions

Eight new modules preserve the complete 366-source checkpoint and bring the
current tree to 374 sources. All eight fresh current-path checks return 0 in
session 28572, 19.294 wall seconds; the complete 374-source dependency regression
returns 0 in session 44707, in 736.233 wall seconds, with retained interfaces
and unchanged pre-run hashes. NameHereditary derives the recursive unfolding from
internal Collection. A faithful NameKernel port and NamePredicateAlignment prove
that the historical and native names coincide under the old recursion's explicit
accessibility input. No MemberImage capability is introduced.

The internally coded greedy recursion now supplies maximal antichain extension.
CCCEquivalence proves the equivalence of all three original chain conditions
from ordinary ZFC and explicit LEM. The predense-subset direction uses an
antichain in the downward closure, followed by an internal choice graph. Its
image is countable and predense in the original set. This avoids the false
historical intermediate statement without changing the three predicates.
FiniteMapChainConditions supplies all three conditions for the actual historical
finite-map presentation. LCohenHistoricalPresentation applies the construction
to LCohenGround's exact data and supplies the name comparison's accessibility
from regularityL. Its only input remains the original LEM.

Historical atomic and all-formula evaluator comparison and conditional arbitrary
truth-algebra correspondence remain open. The already checked ordinary non-CH
model is preserved; this checkpoint does not close aggregate K10-K14 acceptance.
The [validation record](VALIDATION.md#historical-names-and-the-three-chain-conditions)
and the retired per-run ledger retain exact evidence and limitations.

## Historical atomic, formula and truth-algebra correspondence

Sixteen checked additions bring the continuation to 390 sources. The complete
374-source checkpoint is preserved and every preceding source is unchanged.
All sixteen current-path checks return 0 in session 79065, 49.054 wall seconds;
the complete 390-source dependency regression returns 0 in session 71521, in
763.893 wall seconds, with retained interfaces and unchanged pre-run hashes.

The old recursive atomic evaluator and all fourteen compiler-law fields retain
their defining bodies. Current support/weights are compared with the historical
finite formulas, and weighted atomic uniqueness supplies evaluator agreement
on valid names. Full formula uniqueness then identifies every compiler obeying
the original laws with the current internal value construction. The actual L
Cohen client supplies those laws on the old name predicate using only original
LEM. Arbitrary-family images remain conditional inputs only of the old recursive
comparison, not premises of the native construction or the final ordinary model.

The original generic TruthAlgebra, structure, evaluator and Boolean theory are
restored explicitly. The whole host-reference proof retains its original
supremum/infimum reading conditions; a checked adapter composes it with the
current evaluator comparison. The hProp specialization agrees with current
production semantics on every formula and constant interpretation. Eleven
fidelity checks and three archived object hashes document exactly what was
ported. This does not claim that ordinary ZFC supplies arbitrary external
families, nor port the old compiler's whole implementation dependency graph.
Aggregate K10-K14 acceptance remains under audit, with its original scope.
See [the verification record](VALIDATION.md#historical-evaluators-and-generic-truth-algebras).

## Historical compiler value-code interface

Three additions bring the current source inventory to 393. The exact checked
390-source predecessor, its logs/stamps, ledger, five documents and complete
regression/static reports are preserved. All three fresh current-path checks
return 0 in session 86963, in 10.593 wall seconds. The ledger has 393 successful
source/log/stamp rows, 269 scoped rows and no pending source hashes. The full
393-source dependency regression returns 0 in session 58169, in 792.363 wall
seconds with retained interfaces. Every source retains its pre-run hash.

Compatibility.CompilerInterface retains the original Interp record's exact
three fields and the value/algebra/name-code environment layout.
FormulaCompilerAlignment constructs its finite code by inserting the algebra
slot into the existing native value graph. The graph's totality and uniqueness,
ordinary equality realization/reflection and a proved substitution reading
supply the original description equation for every finite formula. The same
value satisfies all fourteen historical compiler laws. LCohenHistoricalCompiler
supplies the record, code, description and laws at the actual L algebra and old
name predicate, using only the original LEM at the successor universe.

The isolated L application returns 0 in 7.219 wall seconds. An exact textual
comparison preserves the original Interp declaration. No arbitrary host-family
image operation or host join-preservation law is inferred. This completes the
value-code interface adapter; the old implementation's whole dependency graph
is not required to construct that interface and is not claimed as ported.

Aggregate K10-K14 acceptance still requires a source-level audit of the original
prerequisites and boundary examples. The old no-new-ordinals report declares
an uninhabited contract, so it is not accepted evidence. The current tree's
ordinal image/preservation lemmas do not yet supply the converse coverage
statement. The pinned reference's Ground.NameRank and Ground.Ordinals give a
route through actual internal rank and support-value graphs, followed by
formula induction inside the extension. The remaining audit retains this
obligation and the original boundary examples.

Every check retains the fixed heap and two-process limit. Production src,
Outcrop and the main worktree remain unchanged.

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
[acceptance manifest](../../../dev/forcing-acceptance/acceptance.json). Earlier checkpoint descriptions and their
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
