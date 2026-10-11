# Prior art: branch `internal-logic-milestones` (reference only)

The branch is a one-off research archive, read 2026-10-06 with `git show`. It
is used as reference only; no merge or retirement is planned. Paths are
relative to that branch.

## Relevance to the Foundation decision

- **`dev/double-negation/experiments/ModalTrees.agda` (`stable-induction`).**
  It proves internal ∈-induction on ¬¬-membership trees by host structural
  recursion, not by `Acc`. It also states explicitly that this does not give
  host accessibility for data-producing recursion. The adopted `Accᶜ`
  (`AccFusion*.agda`) closes that gap for sheaf-set targets.
- **`experiments/Boundary.agda` (`decision-stability-implies-LEM`).** It has
  the same shape as our result "host Acc ⇔ ¬¬-stability of Acc": requiring a
  non-null target to be stable is where LEM leaks.
- **Carneiro, "CIC + EM entails Con(ZF)" (arXiv 2609.23143).** The branch
  reports that this paper uses the same recursive double-negated matching and
  keeps an accessibility hypothesis in its no-EM development. This is the
  branch's reading, not checked here.

## Reusable lemmas and constraints

- **`experiments/UniqueExtraction.agda`.** For an h-set target with
  ¬¬-stable equality, it shows that dense extension is equivalent to unique
  extraction.
  - The relation R must be *stable*; propositionality of the witness type is
    not enough.
  - This matches our `extract`, which needs a null φ.
- **`experiments/SupportedImage.agda`.** It builds replacement images from
  small dense candidate domains without extracting values.
- **`experiments/ConditionalImage.agda`.** A bounded output alone does not
  give replacement, because image followed by union yields separation.
- **`experiments/DeepNegativeFOL.agda`.** Negative satisfaction over the real
  `FOL.Syntax` (`sat-prop`, `sat-stable`, `sat-renaming`). Useful to
  cross-check hyperdoctrine semantics.

## Pitfalls to avoid

- **No sheaf claims for decidable host types** (`Bool`, `ℕ`, `Dec P`). Dense
  extension for Bool gives WeakLEM (`SheafBoundary.agda`, `TruthChoice.agda`).
  Data-producing recursion must target sheafified carriers (`♯ℕ`, `Vᶜ`, `TV`).
- **Host-level discrimination of a glued conditional singleton from `{∅}`
  leaks LEM** (`ExtensionalityBoundary.agda`, `indicator P = sett P (λ _ → ∅)`).
  Use this as a test case for any new host-level structure.
- **Pointwise ¬¬ is not uniform.** There is no ¬¬-shift.
- **The old `V.Model.replaceImage` reads `fc … .fst .fst`.** A null unique
  existence needs `extract` (dense extension) before that pattern can be
  reused.
- **L route.** Host LEM decides predicates in least-stage descent, ordinal
  comparison and `leastOf`. These must become null or represented predicates
  (our W3/W5/W6 categories A to C).
- **Indexed `Fin` matching** triggers `UnsupportedIndexedMatch`. The library's
  recursively defined `Fin` avoids it.
