# Prototypes

Standalone developments kept for the findings they record beyond the book.
Each has a runner entry in [probes/check.sh](../probes/check.sh); the sources
live under `probes/prototypes/`, so that the runner stages them with the other
probes.

## vb: `V𝔅 ⊨ classical ZF + Collection` from a single Ω-resizing (2026-10-06)

Check: `dev/findings/resizing/probes/check.sh prototypes/vb/Everything.agda`
(19 modules, about 2 s with the sealed helpers; last checked 2026-10-12, exit 0).
Depends only on cubical 0.9, except `Semantics`, which reuses the book's
`FOL.Syntax`. Plain `.agda`, `--safe`, no excluded middle, no choice, no
postulate, no termination pragma.

The prototype preceded the book's `V♯` chapters and uses their earlier names:
`V𝔅` for the hierarchy, null propositions `NProp ℓ (ℓ-suc ℓ)` as truth values,
the two-level `ΩResizing (ℓ-suc ℓ) ℓ` as the single assumption, `∥_∥ᶜ` for the
sheaf existential. Its layers `Null`, `VB`, `VBExt`, `Sharp`, `USheaf`,
`Resizing`, `Logic`, `Universe`, `Presentation`, `Constructions` and
`Semantics` are now taught by `Base.DoubleNegationSheaf`, `Base.InternalClassical`,
`Base.Resizing`, `V.Hierarchy`, `V.Presentation`, `V.Constructions` and
`FOL.Semantics`; they are kept only as dependencies.

Findings beyond the book [C, prototype]:

| Module | Result |
| --- | --- |
| `Recursion` | `R v = ⋃_{y∈v} G (R y)` by direct HIT recursion into the sheaf set `V𝔅` (`TRec`); the von Neumann `rank` and the stages `Vh` as instances |
| `Ordinal` | ranks are ordinals (`rank-ord`); trichotomy of ordinals, proved classically inside the sheaf logic by stability; `LeastOrd.least`: every ¬¬-inhabited null class of ordinals has a least element as data, by extraction |
| `Collection` | the bounding lemma `y ∈ Vh (succ (rank y))`; Collection as data: for each member, the least rank of a witness, then a union of stages (`collection`); Replacement from ¬¬-existence and uniqueness by extraction (`image`) |
| `Model` | `V𝔅⊨ZF : ΩResizing (ℓ-suc ℓ) ℓ → isClassicalZFModel`, a record with internal excluded middle for every formula, foundation as the ∈-induction schema for null predicates, and `hasCollection` next to the ZF fields; the book's `isZFModel` has no collection field |
| `AccSpike`, `AccFusion`, `AccFusionV`, `AccFusionRank` | see [obstructions/host-accessibility.md](../obstructions/host-accessibility.md) |

The prototype's `opaque` seals are essential: before `⟪_⟫`, `mem` and the
collection and replacement constructions were sealed, `Collection` ran for
more than ten minutes and `Model` exhausted an 8 GB heap, because membership in
`sett` reduced and unfolded the extraction terms; sealed, the whole development
checks in about 2 s (handbook rule S-1 in `dev/cubical-agda-performance.md`).

Not kept: the layer-1 hyperdoctrine prototype (`L1/Hyperdoctrine`, `L1/Semantic`,
`L1/NegNeg`, `L1/Abs0`, `L1/SatTransfer`, `L1/Toy`), which the book absorbed as
`FOL.Hyperdoctrine` with `abs₀`, `σ₁-up` and `SatTransfer` as instances of
`preservation` and `Elementary`. Its one recorded observation: Booleanness is a
property, not part of the core; the only use of excluded middle in the
transfer theorem was to make hProp fibres Boolean, which the sheaf fibres are
without it.
