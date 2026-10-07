# Ground-model definability: detailed route

Date: 2026-10-07. This note refines the geology packages G1-G4 of the
[implementation roadmap](cohen-implementation-roadmap-2026-09.md#91-geology-and-extension-calculus-after-the-non-ch-package)
into checkable work. The exact geology statements and citations remain in the
[ground-definability proof note](../reports/main-worktree-import/files/dev/literature/ground-definability-proof-2026-09.md).
Present proof status is recorded in [STATUS](../STATUS.md), not here.
Production integration of K15 is deferred; this route does not depend on it.

## 1. Target theorem

Fix an ordinary ZFC structure `M` (`OrdinaryZFC`), the explicit `LEM`, a
condition order `(B, R, z)` in `M` and a supplied `M`-generic filter `U`. Let
`V` be the generic extension (`ExtensionTheory`) and `embed : S → V.Carrier`
the ground embedding (`GroundEmbedding`). The ground is the host class
`W x = ∃[ a ] embed a ≡ x` of `V`.

```text
groundFormula : PureFormula 2                       -- fixed; no M, P, U or V
ground-definable :
  Σ[ r ∶ S ] ((x : V.Carrier) →
    ⟨ W x ⟩ ↔ ⟨ (x ∷ embed r ∷ []) ⊨ⱽ groundFormula ⟩)
```

The formula does not depend on the ground, the poset, the generic or the
extension. The parameter is a ground set. This is FHR Theorem 5 for the
supplied-generic extensions of this branch, proved through FHR Theorem 6
(Hamkins's approximation-cover argument). No not-CH premise and no Cohen
specific input is used.

## 2. Proof strategy and its departures from the literature

The literature defines `x ∈ W` by: some `θ` and some `M ⊆ V_θ` satisfy the
theory `ZFC_δ`, have the `δ`-approximation and `δ`-cover properties, agree with
the ground on `({}^{<δ}2)` and on `δ⁺`, and contain `x`. Uniqueness (Reitz
Lemma 7.2, Hamkins's proof; FHR Lemma 9) forces every such `M` to be `V_θ^W`.

This route keeps that architecture with three deliberate departures, each
chosen to avoid infrastructure that the uniqueness proof never uses.

1. **No internal satisfaction.** `M ⊨ ZFC_δ` requires coding syntax and a
   satisfaction relation for set models inside `V`. The uniqueness proof only
   uses finitely many consequences of `ZFC_δ` in `M`: images, preimages,
   restrictions, composition and inverses of functions in `M`; order-type
   collapses of well-ordered sets in `M`; sufficiently many injections into
   `δ`; and coding of every element by a set of ordinals together with
   decoding of codes. The candidate predicate states exactly these closure
   properties as first-order conditions on the set `M`. `V_θ^W` satisfies them
   for every limit `θ` beyond the parameters (coding needs `θ` closed under
   `α ↦ |V_α|` in the ground). The resulting formula is a different formula
   from FHR's but it defines the same class, which is all the theorem claims.
2. **Bounded sets of ordinals.** Approximation and cover are stated only for
   sets `A ⊆ α` with `α < θ`, the only sets the uniqueness proof tests. This
   removes `V_θ` from the formula: candidates are sets whose ordinals are
   exactly those below `θ`.
3. **One-sided coding.** The reverse direction compares a candidate `M` with
   `N = embed(V_θ^M)` at the same `θ`. It needs coding only in `M` and
   decoding only in `N`, so `θ` given by the formula need not be a beth fixed
   point. The forward direction chooses a coding `θ` in the ground.

The parameter is `r = (P(δ) ∪ P(δ × δ))^M` (a ground set). Including
`P(δ × δ)` transports the well-orders used in the small-set step without an
ordinal pairing; `δ` is recovered from `r` in the formula. FHR's reduction
to `({}^{<δ}2)^M` is not needed for definability and is left optional.

## 3. Packages

Every package states semantic predicates in the existing style (hProp
predicate, `…At` formula, `…-reading` by `refl` where possible) and proves its
theorems inside an arbitrary ordinary ZFC structure with the explicit `LEM`,
unless it is forcing specific. New modules live under `Geology/`.

### G0. Internal toolkit (no forcing)

| Item | Content | Reuse |
| --- | --- | --- |
| G0.1 relative size | `SmallIn M δ B`: some `f ∈ M` injects `B` into some `γ < δ`; `Small δ B` in `V`; size `≤ δ`; regular cardinals | `FunctionSyntax`, `CardinalSyntax`, `OrdinaryCardinals` |
| G0.2 closure package | `Closed M`: transitivity, images, preimages, restrictions, intersections, composition, inverses, order-type collapses of well-ordered subsets | `SetFunctions`, `WellOrderCollapse`, `OrderTypeSyntax` |
| G0.3 codes | codes of sets by relations on ordinals, Mostowski decoding and its uniqueness in `V`; every set has a code (choice, transitive hull, collapse) | `TransitiveHull`, `WellOrderCollapse`, `OrdinaryWellOrder`, `CanonicalPairOrder` |
| G0.4 ground hierarchy | `V_α` by recursion in the ground, rank bounds, `Closed (V_θ)` for limit `θ`, `P(δ) ∪ P(δ×δ) ⊆ V_θ`, coding in `V_θ` for closure points of `α ↦ |V_α|` | `DefinableRecursion`, `OrdinalRanks` |

### G1. Small forcing estimates (forcing specific)

For `|P|^M < δ` with `δ` regular in `M` (the default is `δ = |P|^+`):

| Item | Content | Reuse |
| --- | --- | --- |
| G1.1 chain condition and cover | `δ`-chain condition; every bounded set of ordinals of `V`-size `< δ` is covered by a ground set of ground size `< δ` | generalize `CCCPossibleCover`, `CCCSetCover` from `ω` to `δ` |
| G1.2 approximation | Reitz Lemma 7.1 for bounded sets of ordinals, through names, deciding conditions and an enumeration of the conditions below `p` | `Truth`, `FormulaInference`, `Definability`, `PossibleValueTruth` |
| G1.3 preservation | `δ` stays regular; `(δ⁺)^V = embed((δ⁺)^M)`; ground injections remain injections | generalize `CCCCardinals` |
| G1.4 transfer | the closure, coding, decoding and height of `embed(V_θ^M)` hold in `V` | `GroundEmbedding`, `GroundOrdinals`, `NoNewOrdinals` |

### G2. Hamkins uniqueness (no forcing)

Inside one ordinary ZFC structure `V`, for a regular cardinal `δ`, a limit
ordinal `θ > δ⁺` and a parameter `r`, let `Base M` collect: `M` transitive,
`M`'s ordinals are those below `θ`, `Closed M`, cover and approximation for
bounded sets of ordinals, agreement with `r` on `P(δ) ∪ P(δ × δ)`, and an
injection in `M` from every `β < δ⁺` into `δ`.

| Item | Statement (Reitz Lemma 7.2 proof step) |
| --- | --- |
| G2.1 smallness | for `A ∈ M` bounded, `SmallIn M δ A ↔ Small δ A` |
| G2.2 simultaneous cover | every small bounded `A` lies in some `C ∈ M ∩ N` of size `≤ δ`; built by recursion of length `δ` choosing least covers alternately, using regularity and approximation |
| G2.3 small sets | `M` and `N` have the same small bounded sets of ordinals |
| G2.4 bounded sets | `M` and `N` have the same bounded sets of ordinals |
| G2.5 inclusion | if `M` codes its elements and `N` decodes codes, `M ⊆ N` |

### G3. The formula

`Candidate M θ δ r` as a `PureFormula` with a semantic reading; `groundFormula`
`= ∃θ ∃M (Candidate M θ (δ of r) r ∧ x ∈ M)` with its reading. `Coded M`
belongs to `Candidate`; `Decodes` is a consequence of `Closed` plus decoding
uniqueness or is stated separately.

### G4. Ground definability

- Forward: for `x = embed a`, choose a ground `θ` that is a limit, exceeds the
  ranks of `a` and of the parameter, and is a closure point of `α ↦ |V_α|`.
  Then `embed(V_θ^M)` is a candidate (G0.4, G1, G1.4).
- Reverse: a candidate `M` and `N = embed(V_θ^M)` satisfy G2.5, so `M ⊆ N`.
- Instances: the supplied-generic theorem, then the countable-ground Cohen
  extension of K11 as an actual example.

The total uniform family of grounds (FHR Theorem 12) and the relativization
clauses are a later package (G5) and need F7.

## 4. Order of work

1. G0.1 and G0.2 definitions; G2.1.
2. G2.3, G2.4 assuming the simultaneous cover; G2.5 with G0.3 decoding
   uniqueness.
3. G2.2 (the `δ`-length recursion).
4. G0.3 coding existence and G0.4 ground hierarchy.
5. G1.1, G1.3, then G1.2, then G1.4.
6. G3 formula readings; G4 assembly and instances.

Each step ends with a checked module and an entry in the acceptance ledger
when it is accepted.

## 5. Risks

- The `δ`-length recursion with least-element choices must be definable for
  `DefinableRecursion`; its step formula has the two candidate sets and the
  well-order as parameters.
- G1.2 needs the forcing theorem for statements about a name of a set of
  ordinals and the ground's set of approximations; the existing generic truth
  interfaces have to be read before choosing the representation.
- Decoding uniqueness compares collapses computed in `V`; transferring a
  ground collapse to `V` needs Δ₀ absoluteness along `embed`.
- Performance: new statements follow C-31 of the handbook (named statement
  types, invariance transfers, restricted module applications) from the start.

## 6. Refinements adopted during the proof

- Regularity of `δ` enters G2 only through the `Regular` record (cofinality,
  small unions, `δ`-length unions). It is discharged in the extension from
  "`δ` is the Hartogs number of an infinite `κ₀`", which the chain-condition
  preservation already supplies; no separate forcing argument is needed.
- Collapse closure in `Closed` is bounded to well-orders of size at most `δ`, the
  only collapses the small-set step uses. `V_θ` satisfies it for every limit `θ`
  above `δ⁺`.
- A code is a triple: a bounded set of ordinals `A`, an ordinal `κ` below `θ`
  and a decoded set. The relation on `κ` is read from `A` through the collapse of
  the canonical order on `κ × κ`, and decoding is recursion along `κ` restricted
  to `γ ∈ β`, so every code decodes uniquely in any ZFC structure. Pairing lives
  only inside the extension's code predicate; candidates need no pairing closure.
- The reverse direction needs no closure point: any limit `θ` from the formula
  works for `N = embed(V_θ)`. Only the forward direction chooses `θ` as a coding
  closure point, the union of an `ω`-iteration of `θ ↦ Hartogs(V_θ)`.
- All extension-side facts are taken from one ground-embedding chain. Facts from
  the no-new-ordinals chain are moved by a path between the two extension
  structures, built from their pointwise equal membership on representatives.
