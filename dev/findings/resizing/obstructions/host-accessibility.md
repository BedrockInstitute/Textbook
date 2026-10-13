# Host accessibility of membership, and the leaks of host-level classical logic

Status: 2026-10-12. Probes: `AccSpike`, `AccFusion`, `AccFusionV`, `AccFusionRank`
in the standalone prototype [prototypes/vb](../prototypes/README.md) (checked
2026-10-12 through `prototypes/vb/Everything.agda`), and
[SheafBool.agda](../probes/SheafBool.agda). First written 2026-10-06 (the
stage 0.5 spike of the resizing investigation).

## Question

Can `WellFounded _∈_`, that is host accessibility `∀ x → Acc _∈_ x`, be proved
on the sheaf hierarchy without excluded middle? The book's earlier
`isZFModel.regularity` asked for exactly this; the book now asks for the
sheafified accessibility `WellFounded♯` instead (`Base.SheafAccessibility`,
`FOL.ZFModel`).

## Results on the prototype hierarchy `V𝔅` [C, AccSpike]

The prototype's `V𝔅` is the book's `V♯` with the earlier two-level assumption
`ΩResizing (ℓ-suc ℓ) ℓ`; its results transfer by the same proofs [E].

1. `acc-from-null`: if `Acc` is a null proposition at every set, every set is
   accessible. HIT induction into propositions: in the `sett` case nullness
   eliminates the sheaf existential of membership, in the `glue` case it
   discharges the irrefutable proposition. Nothing else is needed.
2. `null-from-acc`: the converse is immediate.
3. `Stability.wf↔stable`: under the resizing assumption, nullness of `Acc` is
   its ¬¬-stability. So every set is accessible iff `¬¬ Acc y → Acc y` for
   every `y`.
4. `no-descent`: the null ∈-induction schema alone refutes every host-level
   sequence `f : ℕ → V` with `f (suc n) ∈ f n`, because "x is not in the
   sequence" is a negation, hence null. The book now proves this from
   `WellFounded♯` (`no-descent` in `FOL.ZFModel`).

## Why the direct proof stops [E]

Given an irrefutable `P` and `P → Acc y`, one must produce `Acc y`. `Acc` is an
inductive family, so an inhabitant must be built by recursion along some
measure, and nothing independent of `P` is available to recurse on. The
attempts that failed:

- stronger motives in the HIT induction reduce back to nullness of `Acc`,
  because the members of `glue P d h` are exactly the `y` with `∀ p → y ∈ h p`;
- the impredicative characterization (`Acc` as membership in every
  ∈-inductive class, with resizing for size) is no more null than `Acc`;
- the canonical presentation turns `Acc v` into `∀ s → Acc (mem v s)` but
  supplies no well-founded measure;
- proving `¬¬ Acc` by null ∈-induction first needs `¬¬ (∀ y ∈ x → Acc y)` from
  `∀ y ∈ x → ¬¬ Acc y`, a double-negation shift over the small member type,
  which the type theory with resizing does not prove.

Partial model check [E]: in a presheaf model over a forcing poset with a
classical metatheory, `Acc` does hold, by induction on the ranks of the names
that witness membership densely; that argument uses the metatheory's excluded
middle and dependent choice.

Conjecture [E]: `WellFounded _∈_` on the sheaf hierarchy is not provable from
the type theory with resizing; it is equivalent to the ¬¬-stability of `Acc`. A
constructive countermodel in realizability style would settle it. See
[open-questions.md](../open-questions.md), F15.

## The fusion, now the book's `Acc♯`

The owner asked for a design that keeps host-level structural induction and
internalizes foundation. `AccFusion` defines `Accᶜ _<_ ℓ₀ x` as an indexed HIT
with the ordinary constructor `acc : (∀ y → y < x → Accᶜ y) → Accᶜ x` and the
sheaf constructors `glue`, `glue-β`, `sep`, `trunc` [C, prototype]:

- it is a proposition and a sheaf, hence null;
- structural recursion into any family of sheaf sets, definitional on `acc`
  and propositional in general (`Rec.rec`, `RecLaw.rec-eq`);
- induction into null propositions (foundation as the ∈-induction schema);
- `no-descent`; host accessibility implies the sheafified one (`fromAcc`);
- on the sheaf hierarchy every set is `Accᶜ`-accessible with no axiom (`wfᶜ`,
  `AccFusionV`), which gives data-producing ∈-recursion into sheaf-set families
  with its defining equation (`∈-rec`, `∈-rec-eq`) and null ∈-induction;
- example: the von Neumann rank `rank x ≡ ⋃_{y∈x} succ (rank y)` by `∈-rec`
  into the hierarchy (`AccFusionRank`).

The book adopted this as `Base.SheafAccessibility.Acc♯` with `WellFounded♯`,
`fromAcc` and `no-descent`, and `V.Hierarchy.∈-rec`, `∈-rec-eq`,
`∈-induction` [C, in src]. What remains open is only the step back to the host:
`Accᶜ x → Acc x` is equivalent to the ¬¬-stability of `Acc` (item 3 above).

## Leaks of host-level classical logic [E, from the archived branch]

Read 2026-10-06 from the one-off research archive `internal-logic-milestones`
(paths relative to that branch; not checked in this tree):

- `experiments/Boundary.agda` (`decision-stability-implies-LEM`): requiring a
  non-null target to be stable is where excluded middle leaks; the same shape
  as "host `Acc` iff ¬¬-stability of `Acc`".
- `SheafBoundary.agda`, `TruthChoice.agda`: dense extension for `Bool` gives
  weak excluded middle; data-producing recursion must target sheafified
  carriers. Now checked in this tree as `isSheafBool→WLEM` [C, SheafBool].
- `ExtensionalityBoundary.agda`: host-level discrimination of a glued
  conditional singleton `indicator P = sett P (λ _ → ∅)` from `{∅}` leaks
  excluded middle; a test case for any new host-level structure.
- pointwise `¬¬` is not uniform: there is no double-negation shift.
- `experiments/UniqueExtraction.agda`: for an h-set target with ¬¬-stable
  equality, dense extension is equivalent to unique extraction, and the
  relation must be stable; propositionality of the witness type is not
  enough. This is the shape of the book's `extract` (`Base.DoubleNegationSheaf`).
- `experiments/ModalTrees.agda` (`stable-induction`): internal ∈-induction on
  ¬¬-membership trees by host structural recursion, which does not give host
  accessibility for data-producing recursion; `Accᶜ` closes that gap for
  sheaf-set targets.
- `experiments/SupportedImage.agda`, `experiments/ConditionalImage.agda`:
  replacement images from small dense candidate domains without extracting
  values; a bounded output alone does not give replacement, because image
  followed by union yields separation.
- Carneiro, CIC + EM entails Con(ZF) (arXiv:2609.23143): the branch reports
  the same recursive double-negated matching and an accessibility hypothesis
  in its no-EM development; the branch's reading, not checked.

## Literature pointers [L, not studied in depth]

- Carneiro, CIC + EM ⊢ Con(ZF), arXiv:2609.23143.
- Gylterud and Stenholm, Univalent material set theory, arXiv:2312.13024.
- Takahashi, Interpretation of inaccessible sets in Martin-Löf type theory with one Mahlo universe, arXiv:2402.15074.
- Gambino, Sheaf interpretations for generalised predicative intuitionistic systems, thesis.
- nLab, double negation modality.
