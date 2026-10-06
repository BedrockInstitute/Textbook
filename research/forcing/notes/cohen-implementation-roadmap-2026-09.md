# Trophy 3: construct an ordinary model of ZFC + not CH

The current K10-K15 research interfaces are accepted at the 417-source gate.
See [the current scope and verification](../reports/VALIDATION.md#main-merge-and-k15-semantic-independence-on-2026-10-06). Earlier checkpoint
statements below remain historical evidence at their stated revisions.

Integration updated: 2026-10-04. The owner requested retaining the original
route while integrating general interfaces suitable for later geology and
maximizing reference to relevant YesMetaZFC proofs. Section 2.1 assigns these
requirements to the existing packages and records the pinned source map.
K14 remains the actual L-based ordinary ZFC plus not-CH model constructor;
K15 remains the combined semantic independence and release package.
The alternate countable-ground first-instance route is retained as comparison
evidence in [the source audit](../reports/YESMETAZFC-ROUTE.md), not as the selected
replacement. The mathematical acceptance scope and assumption budget below
remain unchanged. Present proof status is recorded in [STATUS](../STATUS.md).

After K11, the remaining construction is K12a (formula fullness and mixing),
K12b (internal ordinary-ultrafilter existence and witness decoding), K13
(ordinary quotient and all-formula truth), then K14 (the actual L-based
ordinary ZFC plus not-CH model). K12a and K12b have independent dependencies.
K10 already owns the general supplied-generic non-CH theorem; K14 owns the
original concrete model endpoint. K15 subsequently aligns the positive L
model and the negative model under one theory and CH sentence and completes
the semantic independence/release package.

The [integrated requirements](#21-integrated-yesmetazfc-reference-and-generality-requirements)
assign upstream reference reuse and general interfaces to each existing
package. The [later geology sequence](#91-geology-and-extension-calculus-after-the-non-ch-package)
records which interfaces must survive the Cohen application and what G1-G4
and F7/F8 still need.

Initial design date: 2026-09-08. This is the implementation roadmap, with
current acceptance evidence maintained separately in STATUS and VALIDATION.
It refines the preserved
[long-term architecture](../reports/main-worktree-import/files/dev/literature/forcing-geology-design-2026-09.md),
which remains authoritative for component boundaries. The global sequence is
T1: L satisfies ZFC (proved), T2: L satisfies GCH (proved), T3: construct an
ordinary model of ZFC plus not CH, T4: ground-model definability. T3 follows
the general forcing results and adds an actual model constructor; it does not
replace those results or weaken either public interface and its bridges.
Production proof and teaching integration remain separate implementation work.

The [Bell 2005 reassessment](../reports/main-worktree-import/files/dev/literature/bell-2005-route-reassessment-2026-09.md) supplies textbook theorem locators and refines the contracts below. The [full text](../../../dev/literature/bell-2005-boolean-valued-models.fulltext.md) is a search artifact; exact mathematical expressions can be checked in the [local PDF](../../../dev/literature/bell-2005-boolean-valued-models.pdf).

## 1. The result and its completion contract

The final T3 constructor targets the existing host foundations plus `LEM (ℓ-suc ℓ)` and returns an inhabited ordinary first-order structure N, with equality and membership interpretation, and proofs of every ZFC axiom/schema and not CH. Neither a ground model, a generic G, nor an ultrafilter U may remain an unconstructed input of this final instance. This exact assumption budget is a target to validate, not a checked theorem: K0 has checked the selected universe, bounded-extraction and quotient interfaces; their full theorem instantiation remains K12-K15 work. No extra host-choice assumption is permitted, including countable/dependent choice, host Zorn, BPI/ultrafilter axioms or equivalent selector records. Internal model AC remains separate. The [no-host-choice audit](no-host-choice-audit-2026-09.md) is binding.

Schematic public outputs, not existing Agda declarations:

```text
CohenModel(lem) = N
CohenModel-ZFC(lem) : N ⊨ ZFC
CohenModel-not-CH(lem) : N ⊨ ¬CH

SemanticCHIndependence(lem) =
  (positive model, proof of ZFC + CH,
   negative model, proof of ZFC + ¬CH)
```

The positive model is the adapted existing L; the negative model is the constructed quotient. Exact carriers and universe annotations must be fixed by checked contracts. No `Con(ZFC)`, externally countable ground, G or U is an additional argument of these final instances.

The selected instance uses existing L, internally constructs the Cohen completion B and its Boolean name model, proves the required sentences have value top, constructs an ordinary ultrafilter U, and forms the two-valued quotient N. It does not assert that N is externally well-founded, a transitive extension of the current L, or satisfies the existing strong `isZFCModel` record unchanged. Ordinary first-order Foundation and external accessibility must remain distinct.

The following universal supplied-generic theorem remains a mandatory prerequisite of T3 acceptance, together with both public interfaces and their bridge. Completing only the quotient instance is insufficient.

Given a transitive ground M satisfying first-order ZFC, let κ = (ω₂)^M and P = Fn(κ × ω, 2, finite)^M, ordered by reverse inclusion. For a supplied M-generic filter G, construct the actual extension and prove:

    M[G] satisfies ZFC + not CH, hence ZFC + not GCH.

All sets, finite-function collections and ground cardinals in the hypothesis are computed in M. The semantic CH predicate and its object-language sentence must agree; likewise for the ω-instance of GCH. The conclusion must identify the extension's ω₁ with the embedded ground ω₁, not merely preserve an ordinal comparison. The function witnessing many reals must be an internal set-coded injection in M[G].

Deliver three connected outputs: the poset theorem, the corresponding Boolean-name/value theorem for the internally computed completion, and the theorem identifying their generic specializations. Include a separate generic-existence corollary for an externally countable transitive set ground, with an explicit enumeration or the exact hypotheses producing one. Do not assert that such a ground exists. The generic-existence constructor is a library facility, not a restriction on the supplied-generic theorem.

For proper-class ground instances, the ambient realization must explicitly support the ground predicate, recursion, names and extension interpretation being used. Do not manufacture an L-generic in the existing ambient universe from L⊨ZFC. An L specialization is conditional on the requisite realization and generic, and cannot be used to discharge the main theorem vacuously.

The milestone requires neither exact continuum ω₂, nice-name counting nor ground GCH. The committed semantic program excludes formal deduction systems, syntactic independence and PRA relative-consistency proofs. These are not mandatory follow-up work for this trophy. Formulas, semantic correctness and internal definability remain required. Preserve the existing L⊨ZFC and L⊨GCH unchanged.

## 2. Implementation sequence and dependency graph

K labels are implementation work packages, not final Agda module names. F labels refer to the master architecture. A package can be split into coherent source briefs; its exit condition remains mandatory.

| Package | Architecture phase | Requires | Concrete output |
|---|---|---|---|
| K0: representation probes | F0 | Existing audits | Safe witnesses for model, names, sizes and the compiler boundary |
| K1: theory and model adapters | F1 | Accepted K0 contracts | Common ZFC/CH/GCH interpretation and transitive-ground interfaces |
| K2: structural forcing and automatic completion | F1/F2 | Relevant K1 set/model primitives | Preorders, lawful Booleans, model-internal completion and B⁺ certificates |
| K3: names and structural evaluation | F2 | K1, relevant K2 | Names, codes, valuation, translations, check and generic names |
| K4: Boolean semantics and internal compiler | F3 | K1-K3 | Sized formula values, equality laws, definability and separate witness capabilities |
| K5: poset clauses and semantic bridge | F4 | K2-K4 | Recursive clauses, formula agreement, generic truth and extension correspondence |
| K6: extension theory | F5 | K3-K5 | ZF, separate AC and ordinal transfer, trivial forcing and both public APIs |
| K7: chain conditions and preservation | Early F5 preservation slice | K1-K5; K6 for extension cardinal interpretation | Distinct CCC predicates and ground-ZFC cardinal preservation |
| K8: Cohen conditions and ccc | C1 | K1 and K2 structural posets | Internal finite maps, coordinate density and finite-function CCC; preserve the historical delta-system proof |
| K9: internal family of reals | C2 | K3-K6, K8 | Set-coded family, Boolean correspondence and distinctness |
| K10: general Cohen forcing theorem | C3 | K6-K9 | Both theorem presentations and their generic specialization |
| K11: generic-existence constructor and general API integration | F5/C3 integration | K2; K10 for final application | Countable-ground corollary and validated general interfaces |
| K12a: formula fullness | F3/F5 model realization | K1-K4, ground ZFC | Formula-indexed truncated witness theorem, internal pools and mixing |
| K12b: ordinary-ultrafilter existence | F5 model realization | K1-K2, ground ZFC and internal Choice | Internally constructed proper ordinary ultrafilter, with justified extraction and host interpretation |
| K13: ordinary quotient and truth | F5 model realization | K4, K12a and an explicit ordinary ultrafilter | General two-valued quotient, well-defined relations and all-formula truth; K12b supplies the ultrafilter for the final instance |
| K14: actual Cohen model | F6/C4 | K10-K11, K12b-K13 and L adapters | Construct N and prove ordinary ZFC + not CH without a supplied ground, G or U |
| K15: semantic CH independence and release | F6/C5 | K14, existing L theorems, K1 | Shared positive/negative model package, assumption audit and integration gates |
: Implementation packages, prerequisites and required outputs

K8 starts as soon as its set mathematics is ready; it need not wait for semantics. The generic-enumeration part of K11 can also start early. K7's possible-value arguments and K6's axiom proofs can progress separately after K5. K10 cannot bypass K6 or K5 because a host Boolean countermodel is already available.

```mermaid
flowchart TD
  K0["K0: probes"] --> K1["K1: theory and models"]
  K1 --> K2["K2: completion adapter"]
  K2 --> K3["K3: names and evaluation"]
  K3 --> K4["K4: Boolean semantics"]
  K4 --> K5["K5: poset and semantic bridge"]
  K5 --> K6["K6: extension ZFC"]
  K5 --> K7["K7: preservation"]
  K6 --> K7
  K2 --> K8["K8: Cohen combinatorics"]
  K6 --> K9["K9: internal reals"]
  K8 --> K9
  K7 --> K10["K10: Cohen theorem"]
  K9 --> K10
  K10 --> K11["K11: general APIs and generic existence"]
  K1 --> K12a["K12a: internal mixing and formula fullness"]
  K4 --> K12a
  K1 --> K12b["K12b: internal ordinary ultrafilter and decoding"]
  K2 --> K12b
  K12a --> K13["K13: quotient and truth"]
  K12b -. "supplies U for quotient instances" .-> K13
  K4 --> K13
  K10 --> K14["K14: actual ordinary Cohen model"]
  K11 --> K14
  K13 --> K14
  K12b --> K14
  K14 --> K15["K15: semantic CH independence"]
  L["Existing L ZFC and GCH + K1 adapters"] --> K14
  L --> K15
```

The general forcing critical path includes K0-K6 followed by preservation and the Cohen family. T3 additionally requires K12-K14; their witness, quotient and assumption obligations are substantive, not a final wrapper. This is a dependency estimate, not a timing prediction. Ground-definability uniqueness and rank-local coding can develop independently after their own foundations exist; they are not prerequisites of Cohen.


## 2.1 Integrated YesMetaZFC reference and generality requirements

The owner's route A preference on 2026-10-03 and roadmap integration request on
2026-10-04 retain the general forcing and ordinary-ultrafilter realization route,
maximize use of relevant YesMetaZFC proofs, and preserve reusable interfaces for
later geology. This refines implementation requirements, not the mathematical target,
assumption budget or K10-K15 acceptance scope. Existing checked components are
retained; missing suppliers are repaired in their general layers.

### Completion landmarks after K10 and K11

| Package | Result at full completion | General interface required at this milestone | Remaining scope |
| --- | --- | --- | --- |
| K10 | General supplied-generic Cohen extension satisfies ordinary ZFC and the actual not-CH sentence, in both presentations with their bridge | Ground, its internal cardinals and the supplied generic are explicit; completion, truth, extension axioms and preservation come from shared general suppliers | Ground and generic remain legitimate inputs of the general theorem |
| K11 | Construct the generic from an enumerated countable ground and complete the general API integration | Enumeration is confined to generic construction; both public presentations consume the same suppliers and agree on equality, membership, formulas and cardinal conclusions | Ground and its ordinary model hypotheses remain inputs of the general corollary |
| K12a | Formula-indexed truncated fullness and internal mixing/witness construction | Arbitrary supported finite formulas, named constants and environments over the stated ground/Boolean operations; internal Collection and Choice supply witnesses | Ordinary quotient and the concrete L instance |
| K12b | Internally justified ordinary-ultrafilter existence and valid extraction/decoding | Any nontrivial internally coded Boolean algebra and proper seed under the stated ground assumptions; concrete L witness extraction belongs to the L adapter | Ordinary quotient and full truth |
| K13 | General ordinary quotient, well-defined equality/membership and all-formula truth using fullness | A Boolean name model, an explicit ordinary ultrafilter and formula fullness; no Cohen coordinates, enumeration, generic meetings or external accessibility | Specialization to the actual L Cohen Boolean model |
| K14 | Construct an inhabited ordinary N from the declared LEM budget, with N satisfying ZFC and not CH, without supplied ground/G/U | The L/Cohen adapter supplies the checked general interfaces, the actual ultrafilter and every ZFC/schema and not-CH Boolean top value | Combined positive/negative package and release |
| K15 | Existing L and actual N under the same first-order ZFC theory and CH sentence; assumption audit and integration/release | Common theory and sentence interpretation, with proved positive/negative adapters and the original assumption budget | Subsequent geology and extension calculus |
: Completion landmarks, required general interfaces and the scope remaining after each landmark

K10 contains the general non-CH theorem. K14 completes the intended actual
L-based non-CH model proof. K15 completes semantic CH independence and the
original aggregate acceptance/release. K12a/K12b are independent subpackages,
not additional sequential milestone numbers; they can start before K10/K11
finish when their own prerequisites are ready.
After K11, the remaining proof construction is therefore K12a/K12b, K13 and
K14. K15 aligns the positive and negative models and completes integration.
The generality requirements below apply while closing K10/K11 and continue
through these packages; they are not postponed until after the Cohen instance.
The general K13 quotient/truth theorem may take an ordinary ultrafilter as an
explicit input. K12b supplies that input for K14, whose final constructor must
construct its own ultrafilter. General K13 proof development need not wait for
the concrete existence supplier.

These columns are joint acceptance requirements. An application-specific proof
does not close a milestone whose general supplier or presentation bridge is
missing. Conversely, closing a general conditional theorem does not construct
the concrete inputs required at K14. The required end-to-end check at K14 uses
the same constructed L algebra, name semantics, ultrafilter and quotient for
both the ZFC/schema transfer and the negative CH sentence.

The original post-K11 construction is retained: formula fullness makes the
existential step of ordinary-ultrafilter truth valid; internal ultrafilter
existence supplies the quotient parameter; quotient truth transfers the Boolean
top-value ZFC and not-CH proofs to an ordinary structure; K14 supplies every
ingredient from L. These are mathematical proof obligations, rather than
packaging steps. The final model is built using L's internal constructions;
an externally well-founded extension containing the whole current L is not
part of this endpoint. The same construction must not be used as a substitute
for the transitive ground/extension hypotheses of the later geology theorems.

The two post-K11 branches meet at K14 through K13: K12a supplies the witnesses
needed for truth, while K12b supplies the ordinary ultrafilter for the concrete
quotient. An ordinary ultrafilter need not accept one member of an arbitrary
join that it accepts. Consequently K13's existential step must use a name
attaining the formula's existential value; generic truth cannot replace that
argument. K14 also needs the actual Boolean top-value proofs, independently
of the existence of a successful countable-ground generic client.

The preservation layer keeps its size parameters separate: an internal
antichain bound and an index-set bound give an old covering set bounded by their
Cartesian product. A compression theorem is an explicit further input when a
client needs a single cardinal bound. This general form, now implemented by
the current CCC suppliers, supports later small-forcing cover estimates without
hardcoding omega, Cohen coordinates or infinite-cardinal multiplication into
the library theorem. Full cardinal preservation and the geology applications
still require their respective additional arguments.

### Changes incorporated into the original plan

| Original requirement | Integrated implementation requirement | Milestone effect |
| --- | --- | --- |
| K12 owns fullness and ordinary-ultrafilter existence | Separate K12a and K12b, with independent hypotheses, suppliers and acceptance evidence | Same K12 number; neither subpackage waits for the other |
| General forcing, both presentations and their bridge | Audit the corresponding YesMetaZFC construction before filling each gap; connect the borrowed finite formulas and internal sets to the existing evaluators | K10/K11 retain their original outputs |
| Reusable ground, name, extension and preservation interfaces | Keep ordinary theory and explicit internal operations general; keep L witnesses, enumerations and Cohen coordinates in their adapters | Generality is required during the remaining work, rather than deferred to a later rewrite |
| Bell and existing native/Flypitch work guide the Boolean route | Use YesMetaZFC as the primary implementation reference wherever its construction matches the contract; retain Bell's ordinary-ultrafilter truth contract and checked native suppliers | Reuse proof decomposition without inheriting extra host choice or dropping proof obligations |
| L internally supplies the actual Cohen Boolean model and ordinary ultrafilter | Preserve that constructor; use the reference's supplied-ground and countable-generic endpoints for K10/K11 integration | Actual L-based ZFC plus not CH remains K14; combined semantic independence remains K15 |
| Geology and extension calculus follow the non-CH package | Retain ground embeddings, internal definability, ordinal/cardinal comparison and original poset-size data for those consumers | G1-G4 and F7/F8 remain later packages, not added K14 prerequisites |
: Original requirements and their integrated implementation obligations

The reference's `not_ch_forcing_l` and `not_ch_extension_l` separate the general
forcing theorem from generic construction, matching the K10/K11 boundary.
Its `not_ch_model_l` supplies a different ground instance. Reusing the first
two constructions does not supply the original L-internal ordinary-ultrafilter
constructor. The integration therefore keeps the milestone sequence and final
model contract, while changing how missing constructions are sourced and how
their reusable interfaces are verified.

### General interfaces required during the remaining work

1. General internal constructions take an ordinary ground structure, its actual
   operations, finite formulas, semantic readings and bounds. L-specific least
   witnesses belong to its adapter. Ordinary Foundation, external accessibility
   and transitive realization remain distinct.
2. Structural and semantic forcing take an internally coded preorder or an
   appropriate lawful Boolean algebra. Cohen coordinates and finite maps belong
   to the application. Supply actual internal order/operation readings.
3. Replace relevant arbitrary `MemberImage` uses with particular definable
   graphs and proved set existence. Every supplier carries the formula and its
   correctness. Ground Separation/Collection constructs the required sets;
   extension ZFC cannot justify its own construction.
4. Retain both public presentations and their generic correspondence. The
   borrowed atomic construction must agree with the existing recursion,
   Boolean values and poset clauses through substantive proofs. Share actual
   suppliers across the presentations.
5. General supplied-generic theorems do not take carrier enumerations. Countable
   generic construction and the L hull are separate clients. No host
   AC/DC/BPI/Zorn or unproved model-existence capability enters the final result.
6. General possible-value and cardinal/cofinality bounds retain explicit ground
   sizes and hypotheses. Cohen supplies CCC; small forcing retains its original
   ground size for approximation/cover, even when semantics use a completion.
7. Generic extensions expose actual ground embeddings, equality/membership
   correspondence and proved ordinal transfer. Ordinary ultrafilter quotients
   have a separate contract. External transitivity and rank agreement needed
   for geology require their own theorems.
8. Use cohesive operation/theorem interfaces with actual suppliers. Check
   repaired endpoints against the original examples and concrete consumers.
   Adapt or migrate historical/current FOL interfaces explicitly; preserve the
   archived dependency sources and the existing production L landmarks.

The general core owns definability, semantics, extension axioms and preservation.
Applications consume these results. Geology's comparison and uniqueness lemmas
take model pairs and their properties independently of the forcing supplying
them. Future iteration or class-forcing systems are not added prerequisites of
K10-K15.

Generality is exercised by concrete consumers: ordinary-ground theorems keep
their supplied ground and generic parameters; the countable client supplies its
own enumeration; the direct L client supplies its internal Cohen completion;
and the completion also handles an actual nonseparative presentation. The
ordinary-ultrafilter client must have a separate truth proof from the generic
client. These uses guide the interfaces while keeping unimplemented iteration
or geology results out of the current acceptance requirements.

### Pinned source map and adaptation obligations

The source-audited reference is YesMetaZFC revision
`0aa48b1a362964641f15940f56893adc39da7d5c`. The map makes it a primary proof-design
reference for all relevant remaining packages, while preserving checked Bedrock
work. Inspection is not an upstream Lean build or a native completion claim.

| Owner | Reference entry points | Native integration and required evidence |
| --- | --- | --- |
| K1-K3 foundations and representation | [Boolean completion](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Boolean/README.md); [internal names](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Names/README.md); [ground embedding](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Ground/README.md) | Reuse internal coding, bounded support and embedding/operation proof patterns. The actual internal regular-open completion and principal graphs are checked, including a nonseparative client; full structural/name translations and their semantic certificates remain required |
| K4 atomic internalization; K5 correspondence | [atomic formulas](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Atomic/Syntax.lean), [bounded closure](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Atomic/Closure.lean), [recursion](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Atomic/Recursion.lean) | Actual conditional-bisimulation formulas, readings, monotonicity and locality; instantiate the checked fixed point, prove agreement with existing semantics, and construct definable value/condition sets |
| K4-K5 compiler and generic truth | [defined predicates](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Forcing/Definability.lean), [formula compiler](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Forcing/Formula.lean), [logical quantifiers](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Forcing/Logic.lean), [internal truth](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Forcing/Truth.lean); [Boolean formula truth](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/External/Formula.lean) | Fixed-formula translation, actual dense-set codes, all-formula truth and poset/Boolean agreement; finite environments and finite constant lifting replace host choices |
| K1/K6 ordinary-ground induction | [internal naturals](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/Natural.lean), [recursive sequences](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/Recursion.lean), [transitive hulls and membership induction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/MembershipInduction.lean) | Native bounded recursion on transitive sets, actual internal-omega hulls and arbitrary-constant finite-formula induction are now checked; L/ground/generic clients consume them without external accessibility or host selectors |
| K1/K6 internal choice and ordinals | [tagged-row selection and ordinal enumeration](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Choice.lean), [ordinal comparison and closure](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/Basic.lean), [finite ordinal induction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/Induction.lean), [internal order types](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/OrderType.lean), [Hartogs](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Aleph/Hartogs.lean), [finite function graphs](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/FunctionConstruction.lean) | Actual selectors, ordinal closure/comparison, coded orders/recursion/order types, finite function/injection graphs, exact Hartogs and initial-ordinal laws, bounded ordinal enumeration and general ordinary-ZFC well-orders are checked and consumed by L/ground/generic clients; historical/current ordinal/cardinal/CH alignment remains required |
| K6 extension axiom suppliers | [operations](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Operations.lean), [Separation](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Separation.lean), [Collection](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Collection.lean), [Power](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Power.lean), [Foundation](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Foundation.lean), [Choice](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Choice.lean) | Actual elementary names, bounded witnesses, normalized subset-name supplies, finite internal induction and internal well-order/surjection argument; discharge the existing conditional fields |
| K6 ordinals and ground comparison | [rank graphs](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Ground/NameRank.lean), [no new ordinals](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Ground/Ordinals.lean) | Internal induction with actual graph parameters, ground embedding and ordinal coverage; preserve the distinction between internal and external Foundation |
| K7 preservation | [CCC bounds](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/CCC/Bounds.lean); [function/name rules](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Functions/README.md) | Forced-function/value formulas, collision/antichain bounds and general cardinal/cofinality suppliers for Cohen and later small-forcing clients |
| K8-K9 Cohen inputs | [internal finiteness](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Finite.lean), [partial functions](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/PartialFunction.lean), [actual presentation](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Applications/Cohen/Presentation.lean), [bounded finite-function antichains](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/PartialFunctionCCC.lean), [poset CCC adapter](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/CCC/Basic.lean), [parameterized addition](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Applications/Cohen/Add.lean) | Reuse existing finite-map, density, CCC, real-name and graph proofs; close internal realization gaps and preserve the common Boolean translation |
| K10 non-CH conclusion | [NotCH](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Applications/Continuum/NotCH.lean), [continuum criteria](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Continuum.lean), [Cantor](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Cantor.lean) | Native Cantor/continuum criteria, actual Cohen real-family injection, first/second Hartogs preservation and the ordinary supplied-generic negative-sentence assembly are checked. Full Boolean top-value and historical/current correspondence remain required; no ground GCH or exact continuum prerequisite |
| K11 generic and integration | [external generic](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/External/Generic.lean), [internal countable generic](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Generic.lean); [countable elementarity](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/SetTheory/Countable.lean) | Least-index steps and canonical L witnesses replace host selectors. The enumerated generic and actual L-derived countable Cohen negative model are checked; retain separate general and L-hull clients, and complete the historical/current general API integration |
| K12a fullness | [Boolean mixing](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Mixing.lean), [Boolean maximum](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Maximum.lean); [internal pools and mixing](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Maximum/README.md), [internal maximum](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Maximum/Basic.lean) | Actual internal value families, supported witness pools, full congruence, coherent mixing, internal least selection and formula-indexed truncated fullness are checked, including actual Cohen/L consumers. Ground ZFC supplies internal Choice and Collection; existing LEM remains explicit. No arbitrary host predicates, external joins or raw-name selectors |
| K12b ordinary ultrafilter | [internal filter formulas](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Filter/Internal.lean), [internal extension laws](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Filter/Extension.lean); [Boolean filter laws](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Filter.lean), [host Tarski construction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Boolean/Ultrafilter.lean) | Finite coding, actual deciding extensions, proper-chain unions and internal coded-well-order recursion are now checked. The general proper-seed extension theorem and actual L finite-formula extraction/decoding supply native K12b. Host Tarski is not an allowed supplier |
| K13 ordinary quotient and truth | [generic quotient descent](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Extension/Quotient.lean), [generic truth induction](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Forcing/Truth.lean), [relative Boolean truth](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/External/Formula.lean) | Proper-filter descent, finite Boolean acceptance, fullness-based quantifier truth and all-formula ordinary-ultrafilter/literal truth are checked, including actual L data, full truth, literal lifting and pure-value agreement. The complete 210-source regression passes. Bell Theorem 4.1 remains the exact quotient contract |
| K14 actual L instance | [NotCH endpoint separation](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Applications/Continuum/NotCH.lean) plus the preceding references | The original L-internal Cohen algebra, actual internal U with justified L extraction, full finite-formula fullness and actual L ordinary quotient truth are checked. Canonical top values now establish every native ZFC axiom and finite schema, including Infinity, Choice, Collection and Replacement, in that same quotient. The actual L modelsZFC and ordinaryZFC assembly passes scoped checks with only original LEM. Non-CH top values and the original correspondence obligations remain open; the complete 253-source dependency regression passes. Upstream's small-graph/countable-ground constructor does not replace this instance |
| K15 shared sentences and release | [two-sided application](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Applications/Continuum/Independence.lean) | Common theory/sentence alignment with the existing L positive side; no added collapse forcing, proof calculus or syntactic-independence requirement |
: Pinned YesMetaZFC references and their native adaptation obligations

Maximum reference reuse includes auditing each theorem's exact assumptions and
admitted families. The inspected Boolean maximum uses
`Classical.axiomOfChoice`; host Tarski uses `Classical.choose` for a
strict-extension function. Internal filter formulas/extension criteria do not
themselves prove internal ultrafilter existence. K12 implements the theorem from
ground ZFC and justifies L witness extraction. The inspected external Boolean
truth theorem requires formula-specific generic meetings. K13's ordinary
ultrafilter theorem still needs fullness and its own existential proof.

### Delivery and reference-reuse discipline

For each remaining package, inspect the mapped upstream definitions, proof and
real consumers before writing a replacement. Reuse existing checked Bedrock
suppliers wherever their exact statements meet the contract. Translate the
missing mathematical construction into safe native Agda, together with its
finite defining formula, semantic reading and actual ground-set bound. Record
the pinned upstream declaration and any changed assumptions in the source audit.

For each missing construction, record one of three outcomes: an existing native
supplier already meets the contract; the upstream proof supplies the matching
construction to adapt; or the upstream statement has a gap relative to the
contract that needs a separate native proof. In the third case, name the exact
gap, such as host witness selection, genericity versus ordinary-ultrafilter
truth, or a different ground instance. This keeps maximum reference reuse
reviewable without replacing required proofs with reference pointers.

Each package's acceptance evidence must identify the general theorem, its
actual suppliers and a concrete consuming endpoint. A conditional wrapper,
a formula compiler, or an isolated L instance does not close all three.
In particular, the common poset/Boolean bridge must carry both the extension
axioms and the cardinal argument into the Boolean endpoint needed by K14.
Truth in one supplied-generic extension alone does not prove all required
Boolean top values.

The original L-derived countable-ground client remains a useful integration
example for K11. The general K10 interface retains an arbitrary supplied
generic, while the K14 constructor retains the original internally constructed
ordinary-ultrafilter realization. Countability and L-specific witness selection
stay in their clients. Later geology consumes the general ground/extension,
definability and preservation interfaces, together with its own transitivity,
rank and small-forcing hypotheses.

### Remaining execution priorities

The current general CohenFamily supplier proves the actual internal row
injection and embedded-omega natural-set law, and its concrete LCohen client
now passes. The possible-value/collision, antichain-fiber and old-set-cover
suppliers also pass. CCCCardinals constructs the needed product compression
and proves preservation of the first and second Hartogs specifications in
its generic quotient presentation. Current supplier checks and the latest
complete named regression, with exact source/log evidence, are recorded in
[VALIDATION](../reports/VALIDATION.md). These component results do not yet
close K10 or the full K11 integration.

The native CohenNotCH assembly now supplies that consuming proof: it aligns
the preservation quotient with the family/full-ZFC presentation and derives
the actual negative Continuum sentence. Its general second-Hartogs instance
requires an ordinary ground ZFC package, explicit LEM and a supplied generic.
The actual LCohen client constructs its own generic and ordinary negative
model from the L-derived countable ground; it also identifies the embedded
first and second Hartogs objects with the target's canonical objects.

FormulaRegularity and FormulaBoolean now supply independent all-formula
regularity, actual finite condition sets and Boolean values, finite unique
value graphs, particular value images and all-formula Boolean generic truth.
RegularOpen and CohenCompletion now construct the actual internal algebra and
finite principal-map graph, with a direct L consumer and an internal
nonseparative example. The immediate application work consumes this completion
in poset/name translations and their full semantic correspondence, the required
Boolean top values and historical/current CH/GCH alignment. K12-K14 construction
remains substantive work. The countable-ground ordinary negative model does
not replace the original K14 L-internal ordinary-ultrafilter realization.

The new Boolean logical clauses now identify each finite compiler operation
with its Boolean algebra operation, without a supplied generic. Quantifier
values have their universal properties, and actual finite value graphs give
an internal value-family set whose coded infimum/supremum equals the respective
quantifier value. Ground Collection supplies a truncated valid-name witness
pool and common support. Full-formula congruence and internally defined mixing
preserve every branch's formula value. MinimalSelection now constructs the
finite candidate sets and proves internally least-selection density and
compatibility. FormulaFullness uses them to prove an actual mixed name attains
the existential Boolean supremum. Its ordinary-ZFC facade supplies Collection
and internal well-orders, retaining existing LEM and no host name selector.
The actual Cohen factory and direct L completion client consume this general
theorem. InternalBooleanFilter supplies K12b finite filter/properness codes,
actual principal filters, Boolean meet closure and ordinary filter decoding.

The K12b continuation now checks actual single-element generated extensions,
their least property and exact properness criterion. Finite complement and
ultrafilter formulas have exact readings. A finite next-step relation uniquely
specifies a deterministic proper deciding extension under explicit LEM,
including totality and uniqueness for arbitrary starting sets. Actual seeded
unions preserve internally coded chains of proper filters without LEM or
Choice. These constructions adapt the internal Extension and Boolean Tarski
chain-union proofs while avoiding its host strict-extension selector.
InternalBooleanRecursion now proves the finite operator total on arbitrary
predecessor graphs, functional and compatible with graph relocation.
InternalBooleanUltrafilter instantiates actual coded well-order recursion and
proves properness, nesting and point decisions by finite-formula induction.
The seeded union of the full actual graph range decides every Boolean element
and extends any internally proper seed. Ground ZFC supplies the internal
well-order; no host choice or external accessibility is added.
InternalBooleanSupplier provides the general lightweight existence/decoding
interface. LCohenUltrafilter uses the actual L-internal Cohen completion and
LWitness's finite-formula selection to return a concrete U with proper ordinary
filter laws and every-element decisions, under only the original LEM.
Thus native K12b existence, justified L extraction and decoding are checked.
K13 truth must still consume K12a fullness; Boolean top values and the full
original K10/K11 bridges remain separate obligations before K14 acceptance.

The general K13 continuation now checks finite ultrafilter acceptance,
fullness-based quantifier readings, all-formula quotient truth and truncated
finite literal lifting. It directly reuses the proper-filter quotient and
effective relations. Arbitrary named constants and related finite environments
remain in scope. Ordinary ground ZFC supplies fullness; explicit top values
transfer sentences and Foundation/ZFC. These inputs are not themselves proof
that every ZFC/schema or not-CH value is top.

The ten general inference, validity and Foundation/Extensionality/Empty/Pairing
forcing/value modules now pass scoped safe checks. They directly consume actual
name constructors, finite ground induction and ground operations. Shared validity
connects all-positive-condition forcing with the existing value algorithm. The
constructive pair-member-density interface remains separate from the explicit-LEM
disjunction converse. The actual L canonical four-axiom value supplier, ordinary
axiom clients and complete concrete truth/literal clients pass fresh checks and
the complete 210-source regression. See [the latest memory and value evidence](../reports/ATOMIC-COINDUCTION.md#archive-guided-memory-handling-and-unified-value-heads).

The user requested termination of the long suspended compiler and application
of the archived memory lessons. The identified own compiler is terminated and
its guardian exits; no external process is signaled. Its cancelled check is not
resumed. Each replacement check retains the local compiler, safe flags, fixed
8 GiB heap and an individual working deadline. Frozen archival evidence is read
without changing it. Only the own quotient interface is quarantined to separate
fresh import elaboration from interface reuse.

The engineering work is integrated into the existing K13/K14 path. Generic value
identification happens at abstract ground parameters. A single canonical value
head supplies the four actual top proofs. Equal constant interpretations are
related by an explicit proposition-unique-certificate argument, with an empty-
domain specialization for sentences. The narrow ordinary quotient seals heavy
structure and value heads at birth, then locally unfolds them in its general
full-truth and literal proofs. Concrete clients consume the same value and
semantic spellings. No new model hypothesis, generic, global representative
selector or external accessibility is introduced. This does not alter package
numbers or the remaining mathematical acceptance requirements.

The generic Foundation consumer now calls the checked shared finite density core.
Union, finite Separation and Power now pass through general forcing, Boolean top
values and the actual ordinary L quotient, sharing their bounded name constructors
with generic extension consumers. Power normalization uses the existing Separation
constructor and membership-based atomic extensionality. The complete current
229-source dependency regression returns 0, with exact matching source/log rows
and an unchanged source set throughout the run. Next are Infinity, Choice, finite
Collection/Replacement schemas and not-CH top values. The original K10/K11
name/evaluator and historical/current correspondences retain their separate
contracts. Native K12a and K12b suppliers stay available; these component proofs
do not close K14 or the longer geology program.

Here finite refers to the defining formula and its environment. The selected
family and common internal support may be infinite; no finite-family
restriction is imposed on the general mixing theorem.

The package numbers retain their original meaning. The following closure order
turns the source map into concrete work without introducing a replacement route.
Work on K12a, K12b and the general K13 theorem may overlap when their stated
prerequisites are available; this does not authorize parallel agent jobs.

| Package | Next required construction and reference reuse | Evidence needed to close the package |
| --- | --- | --- |
| K10, closing K6-K9 prerequisites | Retain the checked native supplied-generic NotCH assembly; consume the actual internal Cohen completion and principal graph in poset/name translations; consume the finite Boolean formula value graphs and prove full semantic and historical/current correspondence | Actual suppliers for the general poset and Boolean non-CH endpoints, their correspondence, preserved ground omega-one and the internal many-reals injection |
| K11 | Reuse the reference's separation of supplied-generic and enumerated-ground endpoints; consume the deterministic native generic constructor | General countable-ground Cohen corollary, concrete consuming instance and historical/current interface agreement; enumeration remains outside the general K10 theorem |
| K12a | Retain the checked native fullness theorem, internal pools, least selection, actual mixing and Cohen/L consumers; use the full theorem in K13 and retain the separate K10/K11 name/evaluator correspondence obligations | Truncated witness realizing each required existential Boolean value, with actual pool/support bounds and no host name selector |
| K12b | Retain the checked finite recursive operator, internal stage induction, proper-seed extension theorem, general supplier and actual L extraction/decoding; supply this U to the K13/K14 clients | Native existence and actual L consumer now checked; preserve finite readings, ordinary filter/decision laws and the original assumption budget when consumed |
| K13 | Retain checked proper-filter descent, finite acceptance laws, fullness-based quantifier truth, all-formula/literal truth, ordinary-ground-ZFC supply and actual L consumers | General and concrete all-formula truth, finite literal lifting, pure-value agreement and explicit top-value transfer pass the complete 210-source regression; original correspondences retain K10/K11 contracts |
| K14 | Instantiate the general completion, names, top-value theorems, K12b supplier and K13 quotient at the existing L | An inhabited ordinary N, its full ZFC theory and the actual not-CH sentence, from the original LEM budget without a supplied ground, G or U |
| K15 | Adapt the reference's two-sided endpoint organization and align Bedrock's existing L GCH result with the shared CH sentence | Positive and negative ordinary models under one theory/sentence, assumption audit and required production integration/release checks |
: Remaining constructions, reference reuse and package closure evidence

Within K12a, the primary construction reference is the internal Maximum family:
[Selection](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Maximum/Selection.lean)
separates possible candidates and takes an internally least one;
[Mixing](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Maximum/Mixing.lean)
constructs a coherent mixed name;
[WitnessPool](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Internal/Maximum/WitnessPool.lean)
bounds formula witnesses; and the already mapped Basic theorem assembles
maximum witnesses. The native finite-formula contract permits a coded
well-order on the actual witness pool instead of an additional ordinal
enumeration, provided least-candidate density, coherence and the attained
Boolean supremum are all proved. The native construction now checks this
adaptation and its actual Cohen/L consumers. It meets the finite-formula
fullness contract, without changing the separate original K10/K11 bridges.
Canonical representatives and the reference's stronger normalization package
can be added later if their consumers require them; a global raw-name selector
is not an input to the current theorem.

K14's Boolean top-value proofs are a distinct deliverable: a theorem about one
generic extension does not suffice. Likewise, the checked countable L-derived
ground is a K11 integration client, not the L-internal ultrafilter supplier for
K14. The current proof inventory below records reusable progress and does not
change these exit conditions.

The native supplied-generic contradiction is now checked using the ground's
second Hartogs ordinal, the actual family and power object, full first/second
Hartogs transfer and the shared Continuum criterion. The remaining Boolean
application consumes the actual internal completion and dense principal map,
then constructs name translations with formula-level correspondence;
then full ZFC and not-CH top values with the shared sentence interfaces.
FormulaBoolean's coded-algebra and generic-truth results supply reusable
components of this bridge. A theorem about one ordinary generic extension
does not supply all these top values. Exact continuum, ground GCH, general
infinite-cardinal multiplication and a new delta-system theorem are not
prerequisites of the checked native contradiction.

### Generality carried forward to geology

The minimum reusable output is determined by the known geology consumers. It
does not require implementing iterations, class forcing or all geology before
the non-CH model. Retain the following data and theorems during K10-K15:

| General interface | Required separation during the Cohen work | Later consumer |
| --- | --- | --- |
| Ordinary theory and model adapters | Ordinary Foundation versus external well-foundedness; L witnesses and countability versus general ground hypotheses | G2 model comparison and G3 rank-local model fragments |
| Finite forcing formulas and actual bounded graphs | Syntax, satisfaction reading and internal set existence travel together; neither L nor Cohen is built into the compiler | G1 decision/reconstruction arguments and G3 definability/coding |
| Poset/Boolean correspondence and ground embedding | Preserve the actual original poset, embedding, equality/membership readings and proved ordinal transfer | G1 forcing estimates and later F7 compositional bridges |
| Chain-condition and possible-value bounds | Keep internal Choice and admitted families explicit; preserve original ground poset size rather than substitute Boolean completion size | G1 small-forcing approximation and cover; CCC alone does not supply these conclusions |
| Quotient realization | Ordinary-ultrafilter truth and generic-extension truth have separate hypotheses; transitivity and rank agreement require their own realization theorems | G2-G4 consume genuine model-pair properties, not ordinary quotient truth alone |
: General interfaces and their concrete geology consumers

After the non-CH package, the original geology sequence remains G1 small-forcing
estimates/approximation/cover, G2 model uniqueness, G3 rank-local syntax and
localization, then G4 ground definability. Their independent foundations may
start earlier. F7 extension calculus and F8 advanced forcing remain later work.

### Current proof inventory informing the priorities

The 2026-10-03 native continuation has supplied the finite atomic formulas,
actual bounded maximum, condition sets and their functional graphs,
closed-support locality, support independence and equality recursion equations.
It now proves agreement with a well-founded poset evaluator and supplies atomic
regularity, coded Boolean order/values, finite Boolean-value graphs and actual
bounded images of those particular value functions. The Boolean realization
uses only joins of ground sets, not arbitrary host-function image closure.
The actual L instance constructs its closed supports from the existing stage
theorems and supplies its encoded Boolean order from the existing set operations.
The consumer of a coded algebra uses only the existing LEM parameter besides
the algebra's explicit laws; it is not yet the actual Cohen algebra supplier.
Finite valid-name predicates now construct common supports for general ground
clients. Actual bounded coinductive certificates prove equality equivalence
and membership substitution. The constructed Boolean values satisfy the
entry-indexed atomic clauses' universal properties, including implication-form
equality bounds. Actual child/coefficient sets and their coded joins now convert
these laws to the aggregate-weight presentation. The first priority below
therefore continues at the concrete algebra/name supplies, the historical/current
name-interface and evaluator identification, full poset/Boolean agreement and the remaining
particular image/value realizations. The general generic interface now has actual
defined-predicate picking, decision and negation proofs, and the enumeration
constructor implements that interface. The constructed countable ground supplies
its elementary set operations through actual elementarity. Its name-quotient
client is inhabited and has atomic readings; the quotient core needs only proper
filter laws. Finite atomic witness/counterexample formulas now supply the generic
entry-value reading and quotient extensionality. These latter proofs use coded
generic meetings and explicit LEM; ordinary-ultrafilter truth remains a separate
fullness obligation. The finite compiler and all-formula generic truth theorem
are now constructed on current interfaces. Universal truth uses actual finite
counterexample codes and generic picking, not a supplied quantifier truth law.
Finite environment and constant lifting cover arbitrary quotient-carrier
formulas without selecting representatives globally. The actual L-derived
generic client consumes these theorems. Ordinary ground/extension axiom
packaging is now supplied below; the actual Cohen specialization remains open. Native finite
weighted-name comprehension and the full generic-quotient Separation axiom
are now constructed and consumed by the L-derived client's `model-separation`.
Subset-name normalization now uses that actual comprehension to bound candidates
in the ground powerset of a source support times conditions. A proved support
for this pool supplies full generic-quotient Power and the client's `model-power`.
The constructions realize particular finite relations and internal powersets,
without arbitrary host images or new representative selectors. The generic
elementary suppliers now construct Empty, Pairing and Union in the quotient,
consumed by `model-empty`, `model-pair` and `model-union`. Canonical pair and
ordered-pair roots weight their children by all conditions and have actual
finite predicates, valid-name proofs and generic value readings. Finite
membership induction now supplies entry induction, an internal entry minimum
and the generic quotient's ordinary Foundation through actual finite dense
sets. The constructed ground now derives finite membership induction from its
own ordinary ZF through internally coded recursive graphs and transitive hulls;
`model-foundation` consumes this general supplier. The ordinary-ground-ZF adapter
to that finite induction interface is checked. Finite ground
Collection now has an actual L supplier obtained by bounding witness stages;
its actual sentence transfers to the constructed ground. Collection, Separation
and Union collect a common support for any internal family of valid names.
The actual finite conditional witness formula on source support times conditions
now supplies full generic quotient Collection, including every literal-carrier
binary formula; `model-collection` consumes the actual suppliers without a new
hypothesis. The 2026-10-04 continuation supplies finite internal well-order and
transversal Choice sentences, actual bounded L stage-order suppliers, their
elementary transfer to the constructed ground, minimum-name selection and a
generic transversal name. Its value meets each family member uniquely,
independently of the target-name presentation; actual contractible intersection
fibers are supplied as well. The L-derived client consumes these results as
`model-choice` and `model-choice-unique` without a new hypothesis. The general
ordinary-ground-ZFC well-order supplier is now derived and consumed below;
historical/current ordinary-theory adapters remain required. Ordinary Infinity now has an actual finite sentence, an L
inductive-set supplier and elementary transfer to the constructed ground.
Finite membership induction constructs actual check graphs by collecting and
uniting predecessor graphs and adjoining each root; their range is a proved
internal name support. Generic entry readings transfer the ground inductive
set to the quotient, consumed as `model-infinity` without a new hypothesis.
The Infinity construction does not use internal Choice or external ground
accessibility. The common ordinary theory now contains all fixed ZF axioms,
all finite-parameter Separation/Collection/Replacement instances and transversal
Choice. Collection and Separation prove partial-functional Replacement images,
without host output selection. `K10.LOrdinaryZFC` supplies every sentence from
the existing L theorem and actual Collection; `K11.LGroundTheory` transfers
them to the constructed ground. `Forcing.ExtensionTheory` consumes the actual
generic suppliers, returning the full ordinary axiom package and an inhabited,
equality-coherent model. `K11.LGeneric.model-zfc` and `model-ordinary-zfc` consume
these outputs without a new hypothesis. The reverse ordinary-ZF adapter now
collects each formula's actual constants into finite parameters and proves exact
syntax and satisfaction readings. It derives unique Empty/Pairing/Union/Power
and full Separation, and truncated Collection for arbitrary constant
interpretations, from the common ordinary theory and equality reflection.
`K11.LGroundOperations` now consumes this general adapter, including ordinary
Infinity, without an additional L-client hypothesis. General internal well-
order existence is now derived below; historical/current integration remains
required. The
ordinary theory now also constructs an actual unique least
inductive set, exact natural-set syntax, arbitrary-constant natural induction,
internal transitivity and truncated predecessor witnesses. Bounded formula
membership induction follows from ordinary Foundation on any internal
transitive set, using explicit LEM. Actual L, the constructed ground and the
generic client consume these general constructions without new hypotheses.
The native general recursive-graph supplier now works on any internal
transitive set for a finite, total, compatible and functional operator. Collection
and Union combine the compatible partial graphs. The actual hull operator uses
predecessor-restricted values on internal omega; its graph range supplies a
transitive hull containing each source. This derives unbounded finite-formula
membership induction for arbitrary prescribed constants from ordinary ZF and
explicit LEM, without external accessibility, exhaustive host numerals or
internal Choice. L, the constructed ground and the ordinary generic quotient
consume the adapter; the ground's previous L-specific proof is removed, and
existing check recursion shares the actual graph operations. Internal well-
order existence is now also derived from ordinary ZFC below. The native
continuation now supplies its internally coded subset selector by tagged rows
and actual transversal Choice, with no LEM or host selector. Restriction to an
internal family and its Union gives the actual choice-function graph for any
nonempty family, without a disjointness assumption. Exact ordinary
ordinal syntax, member/subset/successor/Union closure, trichotomy and omega's
ordinal theorem are checked from ordinary ZF and explicit LEM. A shared finite
binary-relation constructor supplies both the existing Boolean order and the
coded membership well-order of every ordinary ordinal. Finite formula induction
on arbitrary internally coded well-orders uses Separation and internal minima.
Actual L/ground/generic clients consume these facades without new hypotheses.
The common recursion engine now covers both transitive membership bounds and
finite predecessor relations; actual coded-order induction supplies the latter.
The actual predecessor-range operator constructs a collapse whose values and
range are internal ordinals, with order isomorphism. Exact finite collapse,
range and order-type formulas have actual existence and uniqueness suppliers,
consumed by the same clients. Finite internal function/injection graphs and
arbitrary-constant partial-functional Replacement now supply actual Hartogs
ordinals, with exact injection characterization, initial-ordinalhood, uniqueness
and cardinal bounds. The pinned Choice proof supplies a bounded ordinal
enumeration through an actual predecessor-restricted finite recursion operator.
Least preimages and coded-order pullback supply general internal well-orders
from ordinary ZFC. L/ground/generic clients consume these capabilities; the
ground's former L-specific well-order transfer proof is replaced. Historical/
current ordinal/cardinal and CH/GCH alignment remains separate. This is component progress, not K10 completion; see
[the implementation report](../reports/ATOMIC-COINDUCTION.md).

The next native cardinal/continuum layer is now checked. Arbitrary-constant
finite function/cardinal/Hartogs readings preserve literal consumers. Injection
comparison, Hartogs-bound recognition and successor-cardinal minimality/uniqueness
are derived. Actual forward/inverse order-type injections and ordinary Choice
give the general Hartogs dichotomy. Internal singleton graphs and an actual
Cantor diagonal exclude powerset-to-source injections. The finite no-intermediate-
cardinality and Hartogs-bound CH sentences are proved equivalent, and the actual
negative sentence follows from a many-reals injection and its cardinal exclusion.
L/ground/generic clients consume these general theorems, including first/second
Hartogs successor laws and the first's small proper segments. Continue with
historical/current graph-domain and FOL alignment, actual Cohen function/name
suppliers and preservation; native criterion equivalence does not by itself
align the production L GCH predicate or finish K10.

The 2026-10-04 continuation now constructs internal finite-set injection bounds,
the actual finite partial-function carrier inside the product powerset, reverse
inclusion and an empty greatest condition. Actual fresh-entry insertion gives
finite coordinate dense sets; common stronger conditions give value agreement,
opposite-bit incompatibility and unique generic coordinate values. General
ordinary-ZF/LEM facades are consumed by L, the ground and generic clients.
`K11.LCohen` now computes the ground's second Hartogs ordinal, supplies the actual
Cohen order/base and constructs its own generic and ordinary ZFC extension.
Native internal omega cardinality, internal relation/formula uniformization,
finite avoidance and Cohen row-splitting dense sets are now checked, following
pinned [Omega.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Omega.lean),
[DependentChoice.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/DependentChoice.lean)
and [Coordinates.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Applications/Cohen/Coordinates.lean).
Actual L/ground/generic clients consume general facades without new hypotheses;
LCohen exposes actual generic row separation. Uniformization uses ordinary
internal Choice, retaining its selector and graph in truncation; omega's proof
uses finite formula induction rather than exhaustive external naturals.
Actual finite deletion now reduces successor injection bounds and constructs
a cardinality-preserving shared-point family image by finite Replacement.
Arbitrary-constant finite-set insertion induction supplies actual finite binary
unions. Partial-function agreement, shared-entry deletion restoration and
actual compatible unions supply nonzero common stronger Cohen conditions.
The general facades and actual L/ground/generic clients are checked without
new hypotheses or internal Choice, following pinned
[Finite.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Card/Finite.lean)
and [PartialFunction.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/PartialFunction.lean).
The inspected [PartialFunctionCCC.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/PartialFunctionCCC.lean)
uses bounded graph-size induction, shared-entry deletion and countable covers.
Native UnionBounds and CoverBounds now supply actual injections into separate
index/family-times-fiber/member bounds. Actual finite-formula Fibers and internal
SurjectionBounds construct the coded fiber family and its index injection;
actual L/ground/generic clients consume the facades. Arbitrary constant
interpretations and truncated witnesses are retained. Their omega-square
compression and full countable product/cover suppliers are now proved below.
General infinite-cardinal arithmetic remains separate from the direct native
CCC proof now supplied below. Continue with real-family names/internal injection
and cardinal preservation, alongside the remaining historical/current and
poset/Boolean bridges. The actual not-CH sentence and original K12-K14 constructor
are still open; this concrete K11 client does not replace their general contracts.

Native ProductBounds now gives actual Cartesian-product injection graphs and
row projections using finite mapped-pair formulas and actual pair uniqueness.
FiniteProducts uses existing finite insertion induction and binary unions to
supply internal finite-product closure and natural-square finite bounds.
OmegaCardinal recognizes finite internal ordinals; FiniteInitialOrder reuses
actual well-order collapse and inverse graphs to inject a finite-predecessor
coded well-order into internal omega. L/ground/generic clients and LCohen's
actual finite-square endpoint consume these suppliers. The subsequent actual
canonical-pair well-order and predecessor-square bound now supply the remaining
omega-square compression input. This proof decomposition reuses existing native
suppliers while matching the inspected reference's finite-square/collapse
obligations; the original milestones and completion requirements are preserved.

Native OrdinalPairSyntax and OrdinalMaximum supply finite arbitrary-constant
maximum/projection/order readings and uniquely determined maxima. Actual
CanonicalPairOrder realizes the relation on any internal ordinal square, proves
its linear laws and minimum property by three bounded finite-formula image/slice
constructions, and bounds every predecessor set by a successor-maximum square.
OmegaProducts composes actual finite squares and current well-order collapse
to construct the internal omega-square injection and full countable products.
CountableBounds separately consumes internal Choice for full countable unions
and finite-formula covers with arbitrary constants. L/ground/generic facades
and LCohen's actual square/product/union and cover consumers are checked without
new hypotheses. These proofs follow pinned
[CanonicalPairing.lean](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/SetTheory/Ord/CanonicalPairing.lean)
and reuse the native finite/product/collapse suppliers. Native PartialFunctionCCC
now consumes these countable bounds: finite formula induction, shared-entry
deletion and countable covers prove the general finite-function CCC. CohenCCC
specializes it to the existing two-bit carrier and order, and LCohen exports
the actual second-Hartogs ground CCC without a new hypothesis. The proof
uses ordinary internal Choice and the existing explicit LEM, without a
delta-system, external finite standardness or host selector. Actual real-family
injection, preservation, negative CH and the original K10-K14 boundaries
remain open. See [the native CCC proof](../reports/ATOMIC-COINDUCTION.md#internal-finite-function-and-actual-cohen-ccc).

1. Close the general atomic instance and internally definable graph/value
   suppliers in K3-K5; prove their relation to the preserved evaluators and
   current FOL interfaces. The direct generic formula theorem is available;
   full poset/Boolean correspondence remains required. Historical conditional
   gates do not supply these remaining obligations.
2. Consume the proved native full Separation and Power suppliers, discharge the remaining
   K6 extension axioms and K7/K9 forced-function, possible-value, injection and
   preservation inputs, and prove the required interface correspondences;
   validate the actual K10 consumers.
3. Close both general K10 endpoints and their correspondence, then full K11
   integration. Countable-ground instances remain separate acceptance examples.
4. Develop K12a/K12b when ready, then K13, independently of the weaker
   generic-truth contract.
5. Complete original K14 and K15, with the assumption audit and required
   repository integration gates.

These are dependency priorities, not timing estimates or a strictly serial
schedule. A particular instance does not replace a general interface; a
conditional theorem does not discharge its inputs. Current evidence remains in
[STATUS](../STATUS.md) and [VALIDATION](../reports/VALIDATION.md).

Current production `FOL.ZFModel.isZFModel` includes host `WellFounded` data,
and its strong Infinity field characterizes exactly the externally indexed
numerals. It is not the unchanged target profile for an arbitrary ordinary
quotient. The common ordinary theory now states first-order Foundation and
Infinity, and its actual generic adapter supplies every axiom/schema. The
remaining K1/K6 integration must retain stronger realization data only where
actually needed, derive the general ordinary-ground capabilities and compare
the historical/current interfaces and Boolean endpoints. The production L
records and theorem statements are preserved.


## 3. K0: resolve representation risks with real probes

Produce a short representation decision record accompanied by small `--safe` Agda probes in a task-specific temporary directory. Use actual existing interfaces where possible, not renamed empty records.

The [K0 exit checklist](k0-exit-checklist-2026-09.md) fixes six acceptance items and their later implementation owners. K0 requires representative atomic and quantified instances plus real adapter contracts; it does not require the complete K2/K4 theorem libraries. Follow that checklist when deciding the next probe and declaring completion.

| Probe | Required evidence | Failure response |
|---|---|---|
| Ground/profile adapter | A concrete structure with equality coherence and an interpreted axiom; inspect Foundation and Infinity separation | Split strong host model assumptions from first-order axioms |
| Raw-name carrier | A well-founded recursive name operation and its universe/h-level obligations | Choose a justified material or set-level presentation; do not assume universe-indexed W-types are h-sets |
| Atomic semantics | Nontrivial Boolean-valued membership/equality and congruence on a small name example using safe pair-of-names recursion (Bell equations 1.15-1.16) | Revise recursion or quotient design before formula semantics |
| Quantified semantics | A genuine existential with an admitted join family or rank bound, plus a fixed-formula compiler correctness obligation that does not assume internal global truth | Separate the restricted evaluator from unrestricted host completeness |
| Internal completion | A small ground-coded example with completion membership and map correctness | Repair ground-code closure; an external RO(P) alone is insufficient |
| Nonseparative presentation | Two distinct conditions identified by separative semantics, with the dense-map specification | Use semantic equality, not raw-condition injectivity |
: Representation probes and responses to failed obligations

Record universe levels, LEM, resizing, truncation elimination, host choice, internal choice and genericity separately. If a required assumption is not available, report the exact obstruction; do not add it to existing landmarks. Record the safe recursion strategy and the proposed proof order for quantifier bounds. K0 reporting must distinguish checked cases from open obligations. Recording a blocking obligation is a valid probe result, but does not by itself complete K0 or authorize dependent K1 design choices. Failed probes are measured results, not completed interfaces.

### Current K0 evidence and decision gate

K0 is complete at its representation gate: all E1-E6 items pass with the [final representation decision](k0-representation-decision-2026-09.md). The final probes check quotient descent at the actual successor universe and fixed-formula bounded L witness extraction without host choice. Full forcing, internal ultrafilter existence, all-formula quotient truth and T3 remain later implementation obligations.

Earlier checkpoint evidence follows. Instructions to perform a next step in these historical paragraphs apply only where the current status has not already discharged it.

The [actual powerset recursion-table probes](k0-powerset-atomic-tables-2026-09.md) complete the pair-key adapter and actual solved recursion-table instance, with a closure-generated domain for valid names. The next gate is closed-domain independence and fixed atomic equality/membership formula adequacy. This local powerset table does not replace the Cohen algebra or general forcing construction.

The [finite powerset Step probes](k0-powerset-step-formula-2026-09.md) close the raw-coordinate finite Step, uniqueness, admission and full predecessor-locality composition for the powerset instance. Next are the encoded pair-key formula/decoder adapter and direct instantiation of the existing bounded recursion engine. General Boolean/Cohen completion and atomic adequacy remain separate obligations.

The [outer-image and powerset-expression probes](k0-outer-weighted-expression-2026-09.md) construct the complete concrete powerset expression through outer implications, infima and final meet, with branch graph locality and the empty-family infimum theorem. Next are the outer-set description, a single Step formula with exact/unique reading, and the actual predecessor/recursion hookup. Full Boolean validation and general RO completion remain separate.

The [actual powerset weighted-join probes](k0-powerset-weighted-joins-2026-09.md) check actual P(X) meets and internal-family joins, the composed image/supremum formula and actual weighted values in both orientations. This is a concrete interface instance, not the Cohen/RO algebra. Continue with implication/infima and outer images toward full Step, while retaining general RO completion as a separate obligation.

The [uniform internal-image probes](k0-uniform-internal-images-2026-09.md) complete shared image-set realization and both orientations of actual image locality. They also provide an arbitrary-environment image-set description and a proved comparison with the earlier forward image. Next are the actual Boolean instance, image/supremum composition and full atomic Step/adequacy.

The [indexed-image and supremum-syntax probes](k0-indexed-images-suprema-2026-09.md) check the two-orientation variable image template, coverage/value-agreement to graph/image locality, and B-relative supremum syntax. K0 still needs shared realization of those formulas as actual internal image sets, the actual Boolean operation/completeness instance and full atomic Step/adequacy. Syntax correctness does not establish supremum existence.

The [real-name-pair and weighted-image probes](k0-name-pair-weighted-images-2026-09.md) connect the generic kernel to actual L names: closed pair domains, dependency coding and WF are proved, with an initial weighted internal image. K0 now concentrates on the Boolean operation/supremum instance, uniform weighted Step syntax and its laws, atomic domain independence/adequacy and general-ground adapters. NamePairRecursion still takes the actual step laws, not a preconstructed atomic solution.

The [bounded internal recursion probes](k0-bounded-table-recursion-2026-09.md) prove compatibility and Good(T) internally and return an actual total L table, value function and equations. The generic bounded-table kernel now has no assumed Good(T) or compatibility input, and its full constant-step instance checks. The new follow-up supplies the L name-domain adapter and first image; K0 still needs the actual Boolean Step/suprema, general-ground adapters and atomic adequacy. Direct coded compatibility is the single production proof home; semantic comparisons are transported through code/readout adapters.

The [internal candidate-table probes](k0-internal-candidate-tables-2026-09.md) check actual L product bounds, candidate-family/union membership, concrete functionality syntax and unique readout, including their composed instance. Next prove the complete Good reading and coded-step/semantic bridge, then union goodness and extension totality. Weighted Boolean admission and atomic adequacy remain open; K0 is not complete.

The [partial-table and image probes](k0-partial-atomic-tables-2026-09.md) check a reusable partial-table compatibility/union kernel and fixed-formula L table images. The remaining atomic gate is internal Good-table coding, union/extension totality, admitted weighted Boolean images and atomic adequacy. A local step relation with proved determinacy replaces any requirement for a globally total step on arbitrary host functions. K0 remains open.

The [internal-name probes](k0-internal-names-probes-2026-09.md) now construct actual L supports and entry presentations and prove a fixed first-order name formula equivalent to the host hereditary predicate. The reverse implication constructs a closed internal family using a total definable subname step and the existing omega iterator, with no host Choice or added premise. The next representation gate is internal atomic value tables/Boolean value-image closure and the corresponding general-ground adapters; K0 is not complete.

The [material-name and value-set probes](k0-material-names-value-sets-2026-09.md) now derive finite codes from the real ground operations, prove unary subname accessibility, construct a hereditary h-set name carrier with an actual L instance, and obtain attained-value sets from ground Separation conditional on a fixed graph's adequacy. The L instance also checks unique coordinate decoding, its fixed pair formula, the bridge to existing pair codes, and finite constructor closure. The follow-up closes L-side recognition and support; atomic-table internalization and general-ground portability remain open. Preserve the checked opacity boundary around the proved ground record; unsealed finite L instantiation exhausted the fixed compilation heap. Prefer attained-value sets for quantifier evaluation; retain Collection for later witness-set/rank/fullness obligations.

The [bounded extraction probes](k0-bounded-extraction-probes-2026-09.md) now check actual L-bounded candidate extraction at the existing LEM level and unique semantic-value extraction from merely existing adequate bounds. The subsequent L name probes settle internal name closure; fixed atomic internalization remains open and K0 is not complete.

The [ordinary-model probes](k0-ordinary-model-probes-2026-09.md) exercise the new K12/K13 boundary: a real set quotient, atomic/equality descent, truncated-fullness existential transfer, and packaging into the existing ordinary structure interface. Internal ultrafilter existence and all-formula truth remain unproved.

The [K0 evidence ledger](k0-probe-evidence-2026-09.md) records commands, limitations and source snapshots. It already rules out using the tested arbitrary-host-type W-name carrier as an h-set, and checks a code-indexed alternative at the carrier level. It also checks that existential bounds can be independent of their presentation and that a nonseparative completion map need not be injective. These results constrain the design; they do not implement internal name closure or the general completion theorem.

A successful typecheck validates the stated assumptions, not their adequacy for this project. In particular, an initial material-coding probe accidentally assumed closure under images indexed by every small host type. This would conceal precisely the model-relative set-existence obligation being tested. The corrected contract must restrict finite closure explicitly and connect the coded graph to the actual order. Production adapters must derive the required closures from the selected ground profile.

K0 exits through a representation decision, not a count of passing examples: choose the ground decoding contract, the universe and h-level of name codes, the admissible-family interface, and the ground-side proof order for quantified semantics. Keep any undecided item visible and block only the source work depending on it.

## 4. K1-K3: reusable foundations and the automatic adapter

K1, K2 and K3 are all complete on the scope stated in this section, as are K4, K5 and K6 in section 5 below. The [K1 record](k1-ordinary-profile-cardinal-bridges-2026-09.md) holds the checked probes, the two measured negatives in the transfer from the strong model record, the three agreement theorems for CH and its negation and the omega instance of GCH, and the five named comparisons that the L re-expression of GCH still needs. The [K2 record](k2-forcing-notions-and-completion-2026-09.md) holds the forcing notions, the host regular-open completion, the coded completion and the certificate calculus, with the coded order graph of B-plus recorded as the one thing K2 did not deliver. The [K3 record](k3-names-and-structural-evaluation-2026-09.md) holds the names, the translations and the valuation, together with the proof that the member-image tier is not dischargeable at L, an obstruction of constructibility and not of smallness.

K1 defines common first-order ZFC schemas and general-model CH/GCH formulas, with semantic bridges for functions, injections, ω, powersets and cardinals. Reuse existing syntax, manipulation and evaluation laws. The strong current model record is adapted through proved equality and axiom lemmas. It is not the default contract for arbitrary first-order models. Internal cardinal code lemmas must not import L-specific condensation. Add explicit equivalences for Bell's Collection-form Replacement and induction-form Regularity (pp. 17-18); do not confuse the latter with host accessibility.

K2 separates structural preorder/Boolean mathematics from forcing semantics. State the stronger-condition convention, compatibility, dense and predense subsets, filters, and model-relative genericity. Preserve nonseparative presentations; separativity and a largest condition are supported adapters or additional data. Define completeness relative to the model's coded subsets. A ground-complete algebra is not automatically complete for external families.

The completion adapter has the following schematic mathematical contract, not a promised existing Agda signature:

    input:  M, a code for P and its order, proof of the forcing laws
    output: a code for B = RO^M(P), Boolean and internal-completeness laws,
            i : P -> B+, compatibility/refinement laws and density,
            agreement between host presentation and ground codes

Computing a Boolean completion in ZF does not require a global Choice hypothesis. Audit that construction independently from later ZFC theorem packages. Power Set and the other actual set-existence hypotheses still belong in its contract. B⁺ is the reverse structural adapter, with the completion comparison appropriate to B. Include identities, coherent map composition for the supported maps, and explicit noninjectivity of i for nonseparative P. Arbitrary monotone maps do not receive completion lifts automatically. Include comparison of two certified completions via joins of the images of conditions below each Boolean element (Bell Lemma 2.3). A specialized backend can then reuse semantic proofs without a second forcing engine. A complete-subalgebra inclusion only receives the justified atomic/bounded-formula agreement (Theorem 1.20 and Corollary 1.21), not arbitrary-formula elementarity.

K3 adds well-founded names, subname/support bounds, valuation, check names and a name for the generic filter. Translate conditions in P-names through i. For reverse translation use the set of all refining P-conditions as the default construction and prove its closure; do not select one representative per Boolean weight. Prove set-code closure and bounds for the whole translated support. Denotational round trips wait for K4/K5; raw names need not coincide.

Use recursion once where both representations genuinely share it. Boolean equality must survive any quotient of names. A quotient by ordinary extensional membership is not justified merely because the existing cumulative hierarchy uses one.

### Automatic conversion versus automation tooling

The first delivery is an ordinary proved construction callable without tactics. Its outputs are symbolic sets, predicates, maps and certificates; it does not enumerate an arbitrary infinite powerset. Reusing a certificate should not repeatedly rebuild independent completions in each application.

The semantic adapter is layered onto the structural output after K4/K5. It supplies translated names and formulas, generic transport, and satisfaction agreement. An elaborator or tactic may later select this adapter automatically, but must generate terms checked by the same safe kernel. Such tooling is not a prerequisite for the third trophy. Mathematical automatic conversion is required; an elaborate interactive compiler product is not.

Keep semantic certificates and property certificates distinct:

| Requested operation | What authorizes it |
|---|---|
| Produce RO^M(P) and i | Structural completion theorem and internal set existence |
| Translate a name/formula/generic | Its particular translation/correctness theorem |
| Transfer CCC₂ from P to RO^M(P) | Explicit theorem under ground ZFC or another proved sufficient profile |
| Transfer closure or a size estimate | A property-specific theorem, not semantic equivalence |
| Obtain a maximum-principle witness | Proved formula-indexed internal fullness; retain truncation unless a unique/canonical target justifies data extraction |
: Required theorem evidence for structural, semantic and property operations

A ZF completion request with only CCC₂(P) must not manufacture CCC₂(B). Distinguish CCC₁, CCC₂ and CCC₃ in the public predicates. Likewise DC assumptions are attached to the theorem using them, not treated as the entry fee for completion. [Karagila-Schweber, sections 4-7](https://link.springer.com/article/10.1007/s40879-022-00564-2).

## 5. K4-K6: one semantic proof home and an actual extension

K4 first proves Boolean atomic equality, membership and substitution. Resolve set-coded quantifier-value existence and bound independence before defining unbounded formula values. Build the host syntactic compiler producing internal Boolean forcing formulas and prove correctness by formula induction. For each fixed input formula its output is interpreted inside the ground. Do not claim an internal global truth-value function on all formulas of that ground's own universe (Bell p. 24). Agreement with the host evaluator is conditional on both admitting the relevant families. The model's Separation/Collection/Replacement supplies internal value sets or bounds; extension Replacement cannot be used here.

Explicit-family mixing, unique-existence witnesses and general fullness/maximum principle are separately scoped results with exact selection assumptions (Bell Lemma 1.25 and Problems 1.29-1.30). The unique-existence result needs no AC in the set-theoretic argument, but its uniqueness is Boolean equality rather than raw-name equality. The maximum principle uniformly over all complete Boolean algebras is equivalent to AC; do not export it from Boolean completeness alone. They are not prerequisites for defining a supremum whose existence their proof uses. The available ZFC profile can discharge internal selection needs in the Cohen path, without adding host set choice to the generic kernel.

K4 and K5 are both complete on the scope stated in this section. The [K4 record](k4-boolean-semantics-and-compiler-2026-09.md) holds the Boolean atomic values, the fixed-formula compiler and the witness contract. The [K5 record](k5-forcing-relation-and-truth-lemma-2026-09.md) holds the forcing relation with its uniqueness theorem, the coded dense sets, the generic filter, the extension structures, the valuation agreement, the round trip and the truth lemma. Two requirements stated below K5 cannot meet and the record says so rather than softening them: K5 ships an instance of the forcing FRAME and not of a concrete forcing NOTION, since no inhabitant of the coded presentation type exists anywhere in the programme, so three of the five exit examples are not runnable in K5 and are K8's; and "corresponding model-relative generics" cannot mean the coded genericity predicate on both sides, because no coded order graph of the algebra exists, which makes Boolean-side genericity an unbuilt interface rather than an unproved theorem.

K5 transports the canonical compiler and semantics to P and proves the ordinary poset clauses, their characterization, monotonicity and density. The public equivalence is:

    p forces_P φ(τ) iff i(p) <= BooleanValue_B(φ(translate(τ))).

For corresponding model-relative generics, prove valuation agreement and generic truth, without requiring a maximum-principle witness. Prove extension isomorphism fixing the ground, including membership and satisfaction. A full-model arbitrary-ultrafilter quotient theorem may separately use the maximum principle (Bell Theorem 4.1); it must not silently strengthen this generic-truth contract or claim well-foundedness for arbitrary ultrafilters. Generic correspondence must meet all coded dense subsets, not just the maximal antichains available under an unstated Choice principle. Expose direct poset lemmas so application proofs do not unfold RO membership.

K6 is complete on the scope stated in this paragraph, with one item measured as not reachable and re-owned. The [K6 record](k6-axiom-transfer-to-the-extension-2026-09.md) holds the transfer. Five of the eight ordinary-profile fields are unconditional: extensionality, pairing, union, infinity with the identification of the ground naturals, and foundation. Four are conditional on a named and exhaustive list: separation, power set, replacement in Bell's Collection form, and choice. The record assembles at the extension structure, and choice is proved separately from ZF, with the well-ordering appearing in no file that proves a ZF field. Two results below were measured rather than assumed. **The forcing definability this paragraph asks for is a genuine sixth obligation**, reached independently by the separation and power-set tracks, and the record names it and sizes its general form. And **no new ordinals is NOT proved**: a stop report ships with the exact open goal, a proved reduction from it to the theorem, and the prerequisite named, which has no filler anywhere in the programme. That item is re-owned rather than dropped, and it did not block the Collection field in the same package.

K6 transfers the axioms with one substantive proof per genuinely different profile. Give separate obligations for Extensionality/Foundation, elementary set constructions, Separation, Power Set, Replacement and AC. For Power Set normalize candidates to Boolean-valued functions on the given name's domain in M (Bell Lemma 1.38); for Collection/Replacement uniformly bound witness ranks across that domain using ground Collection and forcing definability (Lemma 1.36). Neither proof may collect a proper class of names by host fiat. Prove no new ordinals and the identification of ground naturals. Prove AC separately from ZF and keep the base APIs usable with a weaker ground profile where their theorems permit it. Label every result by its ground assumptions: a proof of extension ZF that uses ground ZFC has not proved ZF-ground transfer.

Exit examples before the headline theorem: trivial forcing fixes the ground; a nonseparative P has the expected semantic translation; check names preserve membership; the generic-name valuation returns the given generic; a nontrivial existential exercises the compiler and generic truth. An arbitrary-ultrafilter quotient is not accepted in place of M[G].

## 6. K7-K8: preservation and concrete Cohen conditions

K7 belongs to general preservation. Define the three countable chain conditions separately and prove their equivalence under internal ZFC. Prove the ZFC completion transfer used by the Cohen Boolean theorem; it is a property certificate attached to the adapter. This theorem must consume M's choice, not an unmentioned choice function on external families.

The substantive preservation argument can use Boolean disjoint values for alternative ordinal outputs, then export the poset result. Bound possible values coordinate by coordinate in the ground, prove the requisite internal cardinal bounds, and exclude collapsing surjections and forbidden short cofinal maps. The first public consumer needs preservation and identification of ω₁ and ω₂. State the reusable theorem parametrically over ground cardinals in its proved range; do not hide a Cohen-specific preservation proof. General cofinality statements must specify the exact range established, rather than promise every future variant.

K8 is complete at its isolated proof-probe gate. The [K8 record](k8-cohen-conditions-and-ccc-2026-09.md) documents the actual internal finite maps, ground-ZFC uncountable delta-system theorem, Cohen `CCC₂ᴵ`, coded D/E density and certified transfer to the canonical completion's actual nonzero carrier. All 62 K8 modules, including the public theorem and aggregate import, pass the serial safe Agda gate. The final endpoints do not assume a delta-system lemma, pairing injection or CCC conclusion. Internal Choice and equality representation assumptions remain explicit; no CH/GCH or cardinal-arithmetic hypothesis enters. Production integration and K9 onward remain separate work.

K8 is a separate combinatorial branch. Build a reusable internal finite-partial-function interface: graph recognition, domain, restriction, compatible union, cardinality of a finite domain, and fresh-coordinate extension. Specialize it to κ × ω -> 2. Prove this collection and its order are sets in M and that the host finite-map operations agree with the codes. Finite-map mathematics belongs in a generic set component; the application owns the specialization.

The historical proof uses an uncountable delta-system lemma, finite-root
thinning and compatible finite-function extensions. Preserve that evidence
and its family/domain distinction. The current integration follows pinned
YesMetaZFC PartialFunctionCCC: induction on an internal finite graph-size
bound, deletion of a shared entry and countable covers. Its general theorem
takes any coordinate set and an internally countable value set. Cohen's two
bits specialize that theorem. Compare the historical/current predicates and
finite-map definitions explicitly; obtain Boolean CCC through the certified
ground-ZFC completion transfer. This decomposition retains K8's CCC output
without adding a new delta-system proof to the current critical path.

Also prove the ground-coded dense sets:

    D_(α,n) = {p : (α,n) is in dom(p)}
    E_(α,β) = {p : some n has p(α,n) and p(β,n) defined and unequal}

D requires assignment of a value, not a predetermined bit below every condition. For E use a fresh n outside both relevant finite domains. No exact continuum calculation enters either proof. Bell Theorem 2.12, pp. 65-66, is the reference for the subsequent lower-bound argument; its extra cardinal-arithmetic assumption belongs to the upper-bound half and must not enter this target.

## 7. K9-K10: names for the family and the final contradiction

K9 is complete at its isolated proof-probe gate. The [K9 record](k9-internal-cohen-family-2026-09.md) documents the ground-coded real family and graph, actual-extension internal injection and object-language bridge, and Boolean top-valued distinctness obtained from the same translated names and K8 E-density. All 19 formal K9 modules and the aggregate import pass the serial safe Agda gate; all 192 inherited Agda files remain unchanged. The inherited K3 accessibility/member-image realization and K6 extension-powerset capability remain explicit. No CH/GCH, cardinal-arithmetic or generic-existence reflection is assumed. Production integration, the remaining realization specializations and K10's cardinal contradiction are not included in this completion claim.

Define a name for each real as the set of naturals whose coordinate receives bit 1. Define a single name for the graph α -> rα, using shared name constructors for pairs and indexed collections. Prove its support is a ground set. After valuation, the graph is a function on the embedded κ with values in the extension's powerset of ω. If bit sequences are used as the initial presentation, prove their correspondence with subsets of ω.

Use D for totality of the generic union and E for distinctness. Prove the combinatorial density statements once in the poset interface. The bridge yields the Boolean assertion that distinct checked coordinates name unequal reals. This is not a second independent Cohen-real construction. The output is an internal injection, not just an Agda function between external carriers.

K10 combines that injection with K7's identification of extension ω₁ and preservation of κ = ground ω₂. Assuming the extension's CH would give an injection κ -> ω₁ through the internal CH bijection, contradicting the internal cardinal comparison. Derive not GCH through the shared ω-instance theorem. Export both the semantic result and its object-language satisfaction statement.

K10 is not complete. The [partial checkpoint and obstruction record](k10-preservation-obstruction-2026-09.md) records seven safe checked modules, including the internal contradiction, actual checked omega and Boolean atomic graph structure. The subsequent [K7 local-interface repair](k7-local-preservation-repair-2026-09.md) adds the common base condition and forced-functionhood constraint, plus checked family, inverse-surjection, countable-cover and checked-injection suppliers. Its 111-module positive regression passes, and deleting functionhood is rejected by the negative control. Actual forcing-to-antichain instantiation, omega-two covering, preservation assembly and Boolean formula-level endpoints remain open. The historical obstruction is conditional, not a concrete countermodel; remaining conclusions are not promoted to assumptions.

The [K10 continuation checkpoint](k10-progress-2026-09.md) adds exact functional-value and surjection seams, actual Cohen checked-equality reflection, an L-specific square/cover supplier, formula-level singleton/pair top-value proofs under evaluator laws, and an actual K9 generic contradiction assembly with successor identification. At that checkpoint the all-condition functional forcing consequence, the general-ground square bound, the two cardinal-preservation inputs and the final Boolean formula endpoints remained open. The concrete L square theorem is not a realization of the name layer's `MemberImage` capability.

The subsequent [arbitrary-condition forced-value checkpoint](k10-forced-values-2026-09.md) proves the functional forcing consequence from actual K5 clauses, connects it to actual K6 forcing, and constructs the local deciding formula and antichain. Countable-member preservation now applies actual antichain, family, inverse and cover producers. General-ground omega-two covering, the complete actual preservation specialization, concrete compiler supplies and Boolean endpoints remain open; K10 is not complete.

The next [countable-product and definable-family checkpoint](k10-cover-2026-09.md) proves ordinary product injections and countability of diagonal initial segments, and replaces the value-family step's arbitrary-host-image capability with a fixed-formula construction inside a power set. The larger-bound preservation route retains its square premise. Initial-segment countability is not the missing general uncountable square theorem, and the name-layer realization and final Boolean endpoints remain separate obligations.

The subsequent [diagonal-order and concrete Cohen checkpoint](k10-order-2026-09.md) proves ground-subset minimality, diagonal formula induction, and uniqueness of ordinal isomorphisms including their graphs. Its actual coded order-type interface allows extraction only after existence has been supplied. The concrete Cohen preservation adapter supplies canonical check transfer, reflection, check-graph definability and Separation construction, while retaining the semantic/compiler supplies, extension capabilities, CCC and larger square bound. Internal order-type existence and the whole-square injection remain open; K10 is not complete.

The [internal-rank checkpoint](k10-rank-2026-09.md) subsequently closes actual diagonal initial-order-type existence by formula induction and Collection, and constructs the whole-square injection for a supplied cardinal above omega whose every member is countable. Successor closure is derived, not assumed by the final specialized consumer. The actual Cohen successor-cardinal preservation route now obtains CCC and this square bound internally. Its ground cardinal bounds, name capabilities, semantic/compiler supplies and remaining extension capabilities stay explicit; full K10 and the Boolean endpoints are not declared complete.

The [canonical-table and atomic-graph checkpoint](k10-atomic-graph-2026-09.md) proves that the canonical equality table on a child-closed domain satisfies `goodΔ`, that every good table on such a domain agrees with the host atomic values, and that two names have a closed pair domain from K3 hereditary families. It inhabits `TableSupply` and `table→graph` for the Cohen algebra, then applies `K5.InstanceValue.Compiler` to export `val` and the fourteen clause laws. Instantiating `CohenPreservation.Engine` with those laws exhausted the 8 GiB heap; a narrow seam is still required. Boolean non-CH top values remain open.

The Boolean theorem uses checked ground cardinal parameters, whose interpretation is proved. Do not replace ground ω₂ by the ambient host ω₂. The final poset theorem should mention M, P and G and the needed model hypotheses, not expose every field of the completion construction to its user. A separate correspondence theorem documents the Boolean path.

## 8. K11-K15 and acceptance of trophy 3

For the data-returning generic constructor, take concrete enumerations of the conditions and the coded dense subsets to be met, with coverage proofs. Under the explicit LEM budget, choose the least suitable natural index and recurse deterministically. Mere external countability or pointwise truncated next-step existence is not a host selection function; any corollary starting from mere countability must retain truncation or separately justify extraction. Host countable/dependent choice is forbidden. Generate the filter with the correct stronger-condition convention and prove genericity. This construction proves existence conditional on the starting model; it does not produce that model from ZFC or provide a generic for the ambient proper-class L. The [constructor checkpoint](k11-generic-2026-09.md) records the checked least-index, filter, countable-ground and Cohen specializations; general API integration remains open.

K12 has two independent subpackages: K12a owns fullness over K4, while K12b owns ordinary-ultrafilter existence over the K1/K2 Boolean and ground-choice interfaces. They must not be bundled into a monolithic record or made mutually dependent. K12 promotes formula-indexed truncated fullness for internally coded M-names to a required theorem for the ordinary-quotient branch. Do not demand fullness for arbitrary host predicates or a global untruncated name selector. Prove it over a stated ground ZFC profile and discharge the internal value-set/rank and selection obligations. Do not strengthen the generic-truth API with fullness. A uniform external selector for raw names is not automatically supplied by internal existential witnesses.

Construct a proper ordinary ultrafilter on the nontrivial internally complete B. For the L instance, use L's internal Choice to prove internal ultrafilter existence and prove that its decoding is an ordinary ultrafilter on the interpreted Boolean algebra. L's internal well-ordering/canonical coding may supply a specific witness; the extraction method must be checked. A truncated existence proof alone is not permission to eliminate into arbitrary host data. The final model constructor must obtain its own U. U need not be L-generic and can belong to L. No claim of external completeness for U is made.

K13 is a general model-theoretic component, not a Cohen-specific quotient. Define name equivalence by membership of the Boolean equality value in U; construct the set quotient, prove effectiveness/equality coherence as required, and descend Boolean membership to a proposition-valued relation on equivalence classes. Prove for every formula and parameter tuple that quotient satisfaction holds exactly when its Boolean value belongs to U. Fullness handles the existential step; do not assume an ordinary ultrafilter preserves arbitrary joins. The quotient may be externally ill-founded. Prove its ordinary first-order Foundation through truth transfer, not by asserting external accessibility. Bell Theorem 4.1 is the reference. No deduction system or logical completeness theorem is required.

K14 specializes these general constructions to L and its Cohen algebra. It consumes Boolean top-value proofs of each ZFC axiom/schema and not CH, then transfers them using K13 to the constructed N. Conditional generic-extension truth by itself cannot establish these top values. Internal Choice must not become an undocumented host `SetChoice`. Return the structure and satisfaction proofs at the declared universe levels; do not report only a Boolean-valued structure, syntactic consistency, or a constructor requiring U as the completed trophy. K10/K11 and the general APIs remain required before acceptance even if the quotient branch can be developed independently.

K15 combines the actual N with the ordinary-model interpretation of existing L. Prove that the existing GCH predicate implies the shared CH sentence in L, and that both models satisfy the same first-order ZFC theory and use the same CH sentence. Export a semantic CH-independence package containing an ordinary ZFC + CH model and an ordinary ZFC + not CH model. This is the combined headline result of T1-T3. State the host foundations and exact assumptions prominently; it is not a PRA relative-consistency theorem or a claim about the current ambient CH. Preserve both existing landmark statements and do not advertise this new aggregate as proved before the adapters and N are checked.

Trophy 3 is accepted only after all of the following are checked:

- K0 representation and assumption decisions are resolved, with source-level witnesses.
- K2 automatic completion is general, model-internal and exercised on a nonseparative example; semantic certificates from K5 are reusable.
- Poset clauses, Boolean semantics, internal compiler correctness and generic-extension correspondence are all present.
- ZFC preservation and the required cardinal preservation are generic library theorems, with internal Choice usage visible.
- Cohen's dense-set and finite-map proofs are not mechanically duplicated in the Boolean layer.
- The real family and cardinal contradiction live inside the extension and match the object-language CH/GCH formulas.
- The supplied-generic result and countable-ground existence corollary have distinct honest hypotheses.
- No test or theorem silently grants a choiceless CCC transfer, an external-family join, an arbitrary witness selector or an L-generic.
- K12/K13 are generic theorems, and K14 returns the actual ordinary model with no supplied G, U or unproved model-existence premise.
- The LEM budget, witness extraction, quotient h-levels and object-language ZFC/CH bridges are verified; any unresolved item blocks acceptance.
- K15 packages both ordinary models and labels the combined semantic independence result accurately.
- The actual named source files typecheck with `--safe`; integration runs the repository's required gates and preserves both existing landmarks.

Use meaningful boundary checks, not tests that merely repeat definitions. Inspect the public types to ensure absence of unwanted host-choice assumptions and to distinguish property certificates from semantic certificates. A full formal countermodel to choiceless CCC transfer is a later application, not a prerequisite; the initial API must already refuse to infer that transfer without a theorem.

Each source brief must name allowed files, prerequisite exports, theorem statements, proof ownership, assumption ledger, acceptance examples and checks. Source/module names are chosen against the live teaching architecture, not fixed here while another conversation is reorganizing it. Before running Agda, count existing processes and use the repository memory guard. K0 can use temporary probes; this document revision itself writes no source code.

## 9. What follows, and evidence

### 9.1 Geology and extension calculus after the non-CH package

The K-numbered actual-model plan ends at K15. The next geology application
keeps the existing G1-G4 labels, while extension calculus and advanced families
keep F7/F8. This integration does not invent K16 or make those later results
prerequisites of the non-CH proof. Independent foundational lemmas may develop
earlier when their own prerequisites permit.

| Package | General result and consumer | Reference integration |
| --- | --- | --- |
| G1 | Small-forcing estimates, approximation and cover for a ground/extension pair, with the original ground poset size and the required cardinal agreement | Reuse general K5-K7 truth, definability, possible-value and ground-embedding suppliers; consult the mapped YesMetaZFC function/rank proofs as helpers, while retaining the exact geology theorem hypotheses |
| G2 | Model uniqueness from approximation/cover and the selected small parameter | Takes model-pair properties independently of their forcing origin; follows the preserved geology proof contract |
| G3 | Rank-local fragment satisfaction, localization and a constant-free defining formula | Generalize set-sized syntax/satisfaction, ranks and model comparison; L-specific reflection does not replace these proofs |
| G4 | Ground-model definability and the total uniformly definable ground family, including validity and parameter-membership guards | Combine G1-G3 under the preserved source statements; no non-CH premise |
| F7 | Products, two-step iteration, projections, complete embeddings, quotients, intermediate models and compositional preservation | Candidate reference families: YesMetaZFC TwoStep and its name/generic factorization modules; review exact theorem assumptions when implementing each family |
| F8 | Named long-support iterations, symmetry, class forcing and deeper geology | Candidate iteration references: YesMetaZFC Iteration with its explicit support regimes; class-forcing and deeper-geology theory boundaries remain independently justified |
: Subsequent geology and extension-calculus packages with their reference scope

The exact geology statements remain in the preserved
[ground-definability proof note](../reports/main-worktree-import/files/dev/literature/ground-definability-proof-2026-09.md)
and its primary references. The
[two-step catalogue](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/TwoStep/README.md)
and
[iteration catalogue](https://github.com/lanxinge/YesMetaZFC/blob/0aa48b1a362964641f15940f56893adc39da7d5c/YesMetaZFC/Model/Forcing/Iteration/README.md)
have been inspected as source maps, not fully audited or built as proof closures.
They do not replace the native checks or primary geology proof obligations.

### 9.2 Original scope and retained evidence

Trophy 4 is ground-model definability, unchanged. Its mathematics can use K10/K11 without depending on the quotient constructor or not-CH instance; public trophy numbering does not create an artificial proof dependency. Ground definability consumes the extension, definability, cardinal and coding infrastructure. It adds small-forcing approximation/cover, model uniqueness, rank-local candidate recognition and the uniform ground formula. It does not depend on the not-CH conclusion. Products, iterations, quotients, intermediate models, symmetry and class forcing retain their phases and capability boundaries in the master plan; success here does not mark those phases complete.

Flypitch's weighted-name semantics, Boolean ZFC arguments and Cohen cardinal comparisons are proof-design references for K3/K4/K6/K7/K9. They are not a substitute for K2's ground-internal adapter, K5's actual generic-extension correspondence or K11. Avoid copying its collapse branch for a positive result already supplied by L. Consult the [pinned source audit](../../../dev/literature/flypitch4-source-audit-2026-09.md), the [Cohen comparison](../reports/main-worktree-import/files/dev/literature/cohen-flypitch4-design-2026-09.md), and the [infrastructure/source ledger](../reports/main-worktree-import/files/dev/literature/cohen-infrastructure-overlap-2026-09.md). The port was source-audited, not rebuilt in this task.

This schedule is a design inference from those audits and the master architecture. No implementation completion, performance estimate or mathematically optimal representation is asserted. K0 has started; the [probe evidence ledger](k0-probe-evidence-2026-09.md) records actual checked cases and the next bounded probes. Its outcome selects representations within the architecture; it does not reopen the requirement for two usable interfaces and certified translations.

## 10. Validation records

### Initial planning revision

The changed scope is this new roadmap, the master architecture, and the two Cohen evidence notes. Scoped `lint-prose.py --check` and `check-glossary.py --check` both exited 0 on those four files. A local check of 24 relative links, fence balance and absence of em dashes exited 0. The dependency review separates early combinatorial work from completed application acceptance, places required preservation before K10, and keeps the structural adapter independent of downstream semantics.

No Agda probe or source implementation was run in this planning revision. The future K0 probes and implementation gates above are requirements, not reported results. The source chapter-framework gate and whole-tree build were not run for these English research notes.

### Bell textbook follow-up

That earlier follow-up refined K0-K6 contracts using the textbook while retaining the then-current K0-K11 conditional-extension roadmap. The actual-model decision below subsequently adds K12-K15. The extraction and combined document checks are recorded in the Bell reassessment. No source implementation was added.

### Semantic scope decision and K0 execution

The owner selected forcing, actual model extensions and geology as the main program. No proof-system/PRA branch is required. K0 probes now run in isolated temporary trees; the evidence ledger separates their measured results from the earlier planning-only validation records above. At that earlier stage the planned headline remained conditional on a transitive ground and a generic. The subsequent owner decision below supersedes that endpoint while retaining the theorem as a mandatory general result.

### Actual-model trophy decision

The owner selected global T1/T2 (existing L ZFC/GCH), T3 (actual ordinary non-CH model), T4 (ground definability), and an aggregate semantic CH-independence result. K12-K15 add the general quotient realization and concrete instance. K0 remains in progress; this revision proves no new mathematical result and modifies no source modules.

### YesMetaZFC integration clarification on 2026-10-04

The planning review compares the original K10-K15 requirements with section 2.1,
records the K12a/K12b split and preserves K14 as the actual model endpoint.
The local reference checkout was verified at the pinned revision; the actual
NotCH endpoints, internal maximum and host Tarski proofs were inspected.
Pinned GitHub pages were unavailable through the browser, so this comparison
uses the local source checkout. No upstream Lean build was run.

Scoped `lint-prose.py --check` and `check-glossary.py --check` on this roadmap,
`git diff --check`, and `git diff --quiet -- src outcrop` each exit 0.
This planning edit changes only the roadmap in the isolated `research/forcing`
worktree. It makes no new proof-completion claim and runs no Agda check.
The main worktree remains clean. Existing proof drafts and research evidence
are preserved; no commit, push or deployment is performed.

The milestone interface clarification makes generality an explicit completion
condition in every K10-K15 row and requires the same concrete L construction
to supply both ZFC/schema and not-CH transfer at K14. Fresh scoped prose and
glossary commands above, diff whitespace and protected-path checks return 0.
A separate scope audit returns 0 for 1,413 unchanged source/evidence files,
seven milestone rows, 54 existing local documentation targets and 67 pinned
upstream source targets. The reference checkout is still exactly the recorded
revision. GitHub fetches fail with a cache miss; the inspected local NotCH and
internal Maximum source files supply the reference comparison. This
clarification edits only this roadmap and runs no Agda check.

### Checked native Cohen family and general CCC covers

The subsequent continuation passes complete regressions of 148 and then 152
current modules. The actual LCohen client now consumes the general internal
real-family injection and embedded-omega theorem. Removing unused eager
forcing forwards resolves its former module-expansion failure while keeping
the general libraries available.

The current preservation slice follows YesMetaZFC CCC/Bounds: finite
value/collision formulas, actual generic entry truth, arbitrary-bound antichain
fibers, a separated old covering set and actual cover product bounds. The new
general theorem separates index and antichain bounds, reflects old-set
injections and keeps product compression explicit. It requires ordinary
internal Choice and the existing explicit LEM, without a countable ground,
host choice, external accessibility or ground GCH. Full cardinal identification
and preservation, the non-CH sentence, Boolean/historical bridges and K12-K14
still remain. Exact commands, source/log hashes and qualifications are in
[VALIDATION](../reports/VALIDATION.md) and the current evidence ledger.

The subsequent six-module slice and the complete current 158-module regression
also pass. It derives old ordinal/function/injection transfer and internal
Hartogs initial-order bounds, then constructs countable insertion/successor
and first-Hartogs square/mixed product bounds. The generic CCC theorem now
identifies the first and second embedded ground Hartogs numbers as the actual
target Hartogs numbers, with both compression suppliers constructed. This
retains general ground/embedding/size interfaces and the explicit ordinary
Foundation boundary. Concrete Cohen/full-ZFC presentation integration, the
negative CH sentence and the Boolean/historical bridges remain required before
K10/K11 acceptance; K12-K14 and the final constructor remain open.

The next three modules and complete current 161-module regression pass.
CohenNotCH aligns the actual family and preservation quotient presentations
and proves the supplied-generic ordinary ZFC plus negative Continuum endpoint.
LCohen constructs its own generic and negative ordinary model from L, with
canonical first/second Hartogs identification. FormulaRegularity and
FormulaBoolean supply independent all-formula regularity, actual finite Boolean
values/value graphs/images and generic quotient truth; the L coded-algebra
client consumes them. These are reusable constructions for the original
route. Concrete internal completion, full poset/name and historical/current
correspondence, Boolean top values and K12-K14 ordinary-ultrafilter realization
remain open. The current execution priorities above reflect these results.

The following six modules and complete 167-module regression now pass.
RegularOpenSyntax and RegularOpen construct the actual internal completion
from finite formulas, Power Set and Separation, with all Boolean laws and
coded completeness and without LEM or Choice in the core. RegularOpenCompletion
supplies principal graphs and nonzero/compatibility laws, with explicit LEM
only for truncated density and the converse compatibility reading.
RegularOpenExamples checks an actual internally coded nonseparative zero/one
presentation. CohenCompletion and the direct LCohenCompletion client construct
the actual Cohen algebra, internal principal relation and all-formula Boolean
consumer at L, rather than assuming a coded algebra. Name translations,
CCC transport, full formula/historical correspondence, Boolean top values and
the original K12-K14 ordinary-ultrafilter construction remain open.


The fresh literal-lifting and Foundation/Extensionality/Empty/Pairing ordinary
clients now all pass safe scoped checks in the same actual L quotient, with only
original LEM. Explicit quotient equality readers and a truncated lifted-falsity
conversion preserve their original statements. The current source inventory is
210, with 210 successful rows, 77 scoped rows and no pending source check.
The complete sorted serial regression returns 0 on all 210 sources. The final
evidence/protected-source audit, prose, glossary, REUSE and diff checks all return 0;
the main worktree is clean. Original K10/K11 integration, remaining ZFC/schema
and not-CH top values and original K14 remain open.

The subsequent Union continuation has 216 sources and scoped acceptance of the
shared union-name construction, generic Union consumer, constructive membership
density, pure Union forcing, Boolean top value and canonical value assembly.
The generic Foundation density duplicate is also removed and its client checks.
Actual L Union now passes after the bounded dependency diagnosis. The full
current regression passed its first 207 targets and reached the active deadline
at K11/LCohen; its fresh acceptance remains pending. This engineering investigation retains the original K10-K14 contracts and the fixed
resource policy. Details are in [the Union continuation](../reports/ATOMIC-COINDUCTION.md#union-forcing-and-shared-generic-suppliers).

The index-reading dependency has a measured birth-site opacity repair in
OrdinaryHartogs: the generic index takes 1.049 seconds and the isolated L index
with its original reading takes 5.244 seconds. The complete L client next
rechecks FormulaFullness, whose unchanged generic core and original ZFC supplier
now compile separately and both pass. Sharing the supplier Fullness spelling
also makes the complete Cohen and L completion clients pass. This does not alter the mathematical route
or turn partial checks into complete K10-K14 acceptance.

The archive-guided neutral Hartogs transport now makes the complete countable
LCohen client pass with its 28 public theorem signatures unchanged and the
original 8 GiB heap. Separation and Power then reach the same actual L-internal
ordinary quotient, under only original LEM. The reused power-name constructor
preserves five generic extension function signatures and nine public reexports.
These are implementation and verification advances within the existing roadmap;
its original milestones and final L-internal constructor are unchanged.


Infinity now has a checked generic-free forcing probe, a coded Boolean top
adapter and a checked reuse probe for the existing generic extension. Their
current-namespace and actual L clients are being validated. The neutral formula
transport interface retains arbitrary named constants and finite environments,
so the memory repair preserves the requested generality for later schemas and
geology. This continues the same milestone contracts; it does not change the
route or establish the remaining Collection/Replacement, Choice or not-CH values.

The current Infinity integration subsequently passes all 12 scoped checks,
including its actual L Boolean and ordinary quotient instances and both legacy
generic consumers. Choice, Collection/Replacement, not-CH values and the
original correspondence/integration obligations remain on the same critical path.


The complete 236-source dependency regression now returns 0, including the
countable LCohen consumer against the integrated Infinity proof. No mathematical
milestone boundary or final-model assumption budget is changed. Two isolated
Collection helpers supply a finite witness pool and a supported name constructor;
the Collection/schema and remaining top-value proofs are still required.


The Collection continuation now has checked isolated proofs of the complete
finite forcing schema, its coded Boolean top value and direct reuse by the
existing generic extension. Arbitrary constants and finite parameter environments
remain available. Current-source integration and the actual L consumer are being
checked. This discharges concrete proof work within the existing critical path;
Replacement, Choice, non-CH top values and the original K10/K11/K14 integration
obligations remain required.


The 13 scoped Collection integration checks now return 0, including both actual
L consumers and the reused generic extension. Every finite Collection instance
holds in the same ordinary quotient under only original LEM. The complete
242-source dependency regression is running; the remaining obligations and
original milestone boundaries are unchanged.


The complete 242-source dependency regression subsequently returns 0, including
the countable LCohen consumer against the reused Collection implementation.
The same actual L quotient now satisfies every finite Collection instance,
under only original LEM. Replacement, Choice, non-CH top values and the original
K10/K11/K14 correspondence and integration obligations remain on the critical path.


The Replacement continuation reuses the existing Collection witness pool,
name constructor and Separation proof. The isolated complete finite schema
and Boolean top-value adapters pass with arbitrary constants and finite
parameters. Current-source and actual L integration are being checked; the
original milestone contracts and assumption budget are unchanged. See
[the shared construction](../reports/ATOMIC-COINDUCTION.md#replacement-from-the-shared-collection-pool).


All seven scoped Replacement integration checks now pass, including both actual
L clients. Every finite Replacement instance holds in the same ordinary
quotient under original LEM. The complete 247-source dependency regression is
running. Choice, non-CH top values and the original correspondence and final
constructor obligations remain required.


The complete 247-source regression returns 0. All native ZF axioms and finite
schemas now have individual proofs in the same actual L ordinary quotient,
under only original LEM. The combined theory package and remaining Choice,
non-CH and original correspondence obligations are still required. Isolated
Choice name and complete semantic transversal proofs also pass, reusing the
existing finite selection and minimum-density constructions. They remain
outside current sources until the formula and consumer integration is checked.


The Choice continuation extracts the existing internally well-ordered selection
construction, proves the exact finite Choice sentence for arbitrary constants,
and passes isolated Boolean and generic-extension reuse checks. The five probes
are promoted without changing the generic extension's public signatures. The
uniform ZFC top-value and actual L ordinary-ZFC assemblies are being checked in
the 253-source continuation; the complete 247-source regression remains separate.
No route or assumption budget is changed. See
[the shared Choice proof and acceptance boundary](../reports/ATOMIC-COINDUCTION.md#choice-forcing-and-the-unified-zfc-package).


The 12 scoped Choice/ZFC targets now all pass. The same actual L quotient exports
modelsZFC and ordinaryZFC with only original LEM, covering all native axioms and
finite schemas. The full 253-source dependency regression is running. The
remaining non-CH and original correspondence obligations retain their original
acceptance scope; the full K10-K14 objective is not yet complete.


The complete 253-source Choice/ZFC regression returns 0, including the rebuilt
countable LCohen consumer; all pre-run source hashes match. The actual L ordinary
quotient now has the combined native ZFC package under only original LEM. The
non-CH and original correspondence/final-constructor obligations remain open.


The next continuation integrates the checked generic CCC transfer, regular-open
completion CCC, actual Cohen/L clients and shared internal possible-cover
construction. All three public generic covering theorem signatures are retained.
The 260-source continuation is undergoing consumer checks; its preceding complete
253-source regression is preserved. This supports the existing non-CH critical
path and does not alter the selected route or original acceptance requirements.


All 11 scoped CCC integration checks now pass, including the actual L completion,
cardinal-preservation and CohenNotCH consumers and the rebuilt countable LCohen
client. The complete 260-source dependency regression is running. The remaining
finite forcing suppliers, non-CH value and original correspondences retain the
same assumption budget and acceptance requirements.


The complete 260-source CCC regression now returns 0, with unchanged pre-run
source hashes. The actual L completion CCC and reused generic covering consumers
are checked within the existing route and assumption budget. Exact forced
injection suppliers, the non-CH Boolean value and the original correspondence
obligations remain open. See [the accepted regression](../reports/VALIDATION.md#complete-260-source-ccc-regression).


The next continuation supplies canonical-check bounded readings and Delta-zero
agreement, ordinary-model consequence transfer, and the exact forced-injection
density/noncollision proofs. The isolated complete CCC injection bound passes;
all 19 current integration targets and the complete 269-source dependency
regression also pass. These interfaces retain
arbitrary coded complete algebras, finite environments and named constants for
later reuse. The next cardinal step is to exclude the corresponding injection
Boolean value using the ground Hartogs bounds. The non-CH value and original
correspondence obligations retain the same milestone contracts and assumption
budget. See [the exact bridge](../reports/ATOMIC-COINDUCTION.md#canonical-checks-and-the-forced-injection-bound).


The cardinal continuation now proves the existential CCC product bound, checked
injection/cardinal comparison, ordinal and natural-number preservation, and the
complete first/second Hartogs forcing laws under internal CCC. All fourteen
new current modules pass scoped checks; the complete 283-source dependency
regression is running against an unchanged 269-source predecessor. This closes
the native generic-free preservation suppliers needed on the same critical path.
Boolean top-value packaging, the actual L/Cohen clients and Cohen family forcing
remain next, together with the original presentation and CH/GCH correspondences.
No milestone or assumption budget is changed. See
[the current preservation integration](../reports/ATOMIC-COINDUCTION.md#current-cardinal-and-preservation-integration).


The complete 283-source cardinal/preservation regression returns 0 in session
82002, with every pre-run source hash unchanged, in 544.351 wall seconds using
retained interfaces. All fourteen new current modules and the unchanged prior
269-source dependency closure are accepted together. Isolated top-value and
canonical pure-evaluator consumers also pass; they are not yet promoted. The
actual L/Cohen preservation instance, Cohen-family/non-CH values and original
correspondence obligations remain on the same critical path.


The subsequent continuum compatibility checkpoint preserves all 303 previous
sources and adds 13 checked modules. It proves the original hProp CH/GCH-omega
sentence readings and supplies the original ordinary ZFC record from native
ordinary ZFC. Both the general supplied-generic Cohen model and the constructed
L ordinary-ultrafilter model consume these bridges. Native not-GCH and canonical
omega/first-Hartogs/second-Hartogs identification are also checked. This closes
the stated hProp predicate/profile supplier work, while leaving the original
poset/Boolean name, evaluator and generic-specialization correspondences on the
same K10-K14 acceptance path. Exact scope and evidence are recorded in
[the compatibility check record](../reports/VALIDATION.md#continuum-and-historical-ordinary-theory-compatibility).

### Current name and generic correspondence checkpoint

The 2026-10-05 continuation supplies both generic transports and roundtrips for
an arbitrary internally coded preorder and its regular-open completion, plus
internally constructed relational name maps with exact entry formulas. The
Cohen and actual L clients use their existing algebra and principal graph.
Enumeration is confined to the countable-ground generic constructor. The
next original K10/K11 obligations are atomic and all-formula preservation by
these maps and the induced generic quotient correspondence. This checkpoint
does not replace the original acceptance conditions. See
[the evidence](../reports/VALIDATION.md#generic-correspondence-and-internal-name-maps).


### Name semantics and quotient correspondence continuation

The 2026-10-06 continuation promotes 20 isolated checked modules into a
351-source research tree. General internal name maps now have atomic and
all-formula preservation proofs, actual regular-open value comparison and
ordinary generic quotient isomorphisms. Ordinary ZFC/schema transport and
canonical object invariants remain independent of Cohen coordinates. The
supplied-generic Cohen client carries native ZFC and not-CH to both
presentations; the enumerated client constructs its own generic. All 20 fresh
current-path checks pass in session 48626, 315.977 wall seconds. The complete
351-source dependency regression returns 0 in session 37158, 846.642 wall
seconds, with unchanged pre-run source hashes. The full 331-source predecessor
remains preserved.

The remaining concrete adapters and historical truth-algebra comparisons stay
within the original acceptance scope. An isolated L-derived countable Boolean
client passes after narrowing module exports. The pure-value bridge and combined
cardinal client now also pass in isolation, while earlier failed resource
diagnostics are retained. This continuation changes
neither the selected route nor the final L constructor's assumption budget.
See [the semantic check record](../reports/VALIDATION.md#name-semantics-and-ordinary-quotient-correspondence).

### Concrete presentations and historical finite-map comparison

The next current checkpoint has 366 sources after 15 additions, with the complete
351-source predecessor preserved unchanged. All 15 fresh current checks return
0 in session 28561, in 407.155 wall seconds. The complete 366-source dependency
regression returns 0 in session 69673, in 745.798 wall seconds, with retained
interfaces and unchanged pre-run hashes. This is not a cold baseline. General canonical
pure-value comparison, the actual L forcing client and supplied-generic Boolean
Cohen canonical objects/internal real family are now connected. A separate
L-derived countable Boolean client consumes the existing constructed generic.

Explicit historical vocabulary ports and proofs now compare internal
finiteness, finite-function predicates, actual carriers, reverse inclusion and
compatibility. Old CCC2 is identified with the current internal chain condition
under the explicit all-positive-carrier hypothesis. This advances the existing
K10/K11 interfaces without replacing the route. The three CCC predicates retain
separate definitions; their full equivalence and the remaining historical
name/evaluator and arbitrary truth-algebra comparisons are still acceptance
work. See [the checked scope and evidence](../reports/VALIDATION.md#concrete-presentations-and-historical-finite-map-compatibility).

## Internal maximal antichains and historical name comparison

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
The [validation record](../reports/VALIDATION.md#historical-names-and-the-three-chain-conditions)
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
See [the verification record](../reports/VALIDATION.md#historical-evaluators-and-generic-truth-algebras).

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
