# Stage 0.5 spike: host `Acc` for ∈ on the sheaf hierarchy

Status: spike finished on 2026-10-06. The machine-checked part is
`AccSpike.agda` (`--safe`, no postulates). The decision belongs to the user.

## Question

Can we prove `WellFounded _∈ₜ_`, that is `∀ x → Acc _∈ₜ_ x`, on the sheaf
hierarchy Vᴮ (the prototype's `V𝔅`) without LEM? Bedrock's
`isZFModel.regularity` currently asks for exactly this host accessibility.

## Machine-checked results (`AccSpike.agda`)

1. **`acc-from-null`.** If `Acc` is a null proposition at every set, every set
   is accessible. The proof is HIT induction into propositions (`elimProp`):
   - in the `sett` case, nullness eliminates the sheaf existential
     `∥ fiber ix y ∥ᶜ`;
   - in the `glue` case, nullness discharges the dense proposition.

   No other ingredient is needed, and nothing else is missing.
2. **`null-from-acc`.** The converse is immediate.
3. **`Stability.wf↔stable`.** Under `ΩResizing`, nullness of `Acc` is the
   same as ¬¬-stability. So **every set is accessible iff
   `¬¬ Acc y → Acc y` for every y.**
4. **`no-descent`.** The null ∈-induction schema alone, without `Acc`,
   refutes every host-level sequence `f : ℕ → Vᴮ` with `f (suc n) ∈ f n`. The
   predicate "x is not in the sequence" is a negation, hence null. So the
   schema keeps the property behind the charter's "no infinite descent,
   standard models only".

## Why the direct proof stops

Every route meets the same obstruction. We are given a dense `P` and
`P → Acc y`, and we must produce `Acc y`. `Acc` is an inductive family, so an
inhabitant must be built by recursion along some measure, and nothing
independent of `P` is available to recurse on.

The attempts that failed:

- **Stronger motives in the HIT induction.** Any motive over members reduces
  back to nullness of `Acc`, because members of `glue P d h` are exactly the
  `y` with `∀ p → y ∈ h p`.
- **The impredicative characterisation** (`Acc` = belonging to every
  ∈-inductive class, with `ΩResizing` for size). It is no more null than
  `Acc`.
- **The canonical presentation.** Members of `v` are exactly `mem v s` for a
  small index `s`. This turns `Acc v` into `∀ s → Acc (mem v s)` but supplies
  no well-founded measure.
- **Proving `¬¬ Acc` by null ∈-induction first, then using stability.** The
  induction step needs `¬¬ (∀ y ∈ x → Acc y)` from `∀ y ∈ x → ¬¬ Acc y`. That is
  double-negation shift over the (small) member type, which HoTT with
  `ΩResizing` does not prove.

## Assessment

- **Partial model check.** In a presheaf model over a forcing poset, with a
  classical metatheory, `Acc` does hold: induct on the ranks of the names that
  witness membership densely. But that argument uses the metatheory's LEM and
  dependent choice; it is a bar-induction-style argument.
- **Conjecture.** `WellFounded _∈ₜ_` on Vᴮ is not provable from HoTT plus
  `ΩResizing`; it is equivalent to ¬¬-stability of `Acc`. A constructive
  countermodel (realizability style) would settle this, but building one is
  research beyond this spike.
- **Recommendation: use the schema form for the milestones.**
  - The milestone records state
    `foundation : (Z : V → TV ℓ) → (∀ x → (∀ y → y ∈ x → Z y) → Z x) → ∀ x → Z x`,
    i.e. `WellFoundedᶜ`, together with `no-descent` as the host-level
    standardness statement.
  - Data-producing ∈-recursion uses HIT recursion (`TRec`) or unique
    existence with `extract`.
  - Host `Acc` stays an open research item (≡ ¬¬-stability of `Acc`).

## Related literature (pointers, not yet studied in depth)

- [CIC + EM ⊢ Con(ZF): the consistency of ZF in type theory with excluded middle and no choice](https://arxiv.org/pdf/2609.23143)
- [Univalent Material Set Theory](https://arxiv.org/pdf/2312.13024)
- [Interpretation of Inaccessible Sets in Martin-Löf type theory](https://arxiv.org/html/2402.15074v3)
- [Gambino, Sheaf interpretations for generalised predicative intuitionistic systems (thesis)](https://www.cs.le.ac.uk/people/ngambino/Publications/thesis.pdf)
- [nLab: double negation modality](https://ncatlab.org/nlab/show/double+negation+modality)

## Follow-up: the fusion `Accᶜ` (sheafified accessibility)

The owner asked for a design that keeps host-level structural induction and
also internalizes Foundation. This is machine-checked in three files:
`AccFusion.agda` (generic, no axioms), `AccFusionV.agda` (instance for the
sheaf hierarchy, no axioms) and `AccFusionRank.agda` (example).

The definition: `Accᶜ _<_ ℓ₀ x` is an indexed HIT. It has the ordinary
accessibility constructor
`acc : (∀ y → y < x → Accᶜ y) → Accᶜ x`, plus the sheaf constructors of ♯ and
V𝔅: `glue`, `glue-β`, `sep` and `trunc`.

**What is proved.**
- **It is a proposition and a sheaf** (`isPropAccᶜ`, `isNullAccᶜ`).
- **Structural recursion** into any family of sheaf sets (`Rec.rec`). The
  equation holds definitionally on `acc` and propositionally in general
  (`RecLaw.rec-eq`).
- **Induction into null propositions** (`induction`). This is Foundation as
  the ∈-induction schema.
- **No host-level infinite descent** (`no-descent`).
- **Host accessibility implies the sheafified one** (`FromAcc.fromAcc`).
- **On the sheaf hierarchy, with no axiom**, every set is `Accᶜ`-accessible
  (`wfᶜ`). From this we get:
  - data-producing ∈-recursion into any sheaf-set family, together with its
    defining equation (`∈-Recursion.∈-rec`, `∈-rec-eq`);
  - the null ∈-induction (`∈-induction`).
- **Example.** `rank x ≡ ⋃_{y∈x} succ (rank y)` is defined by `∈-rec` into the
  hierarchy itself (`AccFusionRank`; the set constructions need `Ωr`).

**What remains open.** `Accᶜ x → Acc x` is equivalent to ¬¬-stability of
`Acc` (see above). Host `Acc` stays a separate research item.

**Proposal for the milestones.**
- `isZFModel.regularity : WellFounded _∈ᵗ_` becomes
  `foundation : WellFoundedᶜ _∈ᵗ_`, i.e. sheafified accessibility.
- It supports structural (pattern-matching) recursion into sheaves, and it
  implies the internal Foundation schema and the exclusion of host descent.
- Host-level ∈-recursion in today's `V.Hierarchy` and `L.Constructible`
  (`∈-induction`, `Lset`) is replaced one-for-one by `∈-rec`/`∈-rec-eq`. The
  only restriction is that targets must be sheaves. That matches the
  𝔅-discipline: data lives in sheaves.
