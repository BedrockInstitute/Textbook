# Geology after ground definability: uniform grounds, the mantle and GA

Date: 2026-10-07. Status: owner-reviewed route; package A is proved
(`Geology.CohenGround`, `Geology.LCohenGround`), B1 is next. Present proof
status lives in [research/forcing/STATUS.md](../research/forcing/STATUS.md),
not here.

## 1. Purpose

Ground-model definability is proved on the `research/forcing` branch
(`Geology.GroundDefinability.ground-definable`, commit `3e2baf31`). This note
records the next geology target and, above all, the route decision that keeps
it free of rud functions, Gödel operations and an internal satisfaction
predicate. The decision came from a review of the textbook route and of the
existing repository content; both are summarized below so that the choice is
not silently reversed later.

The target is the second half of Phase 3 of the narrative plan ("the geology
kit": grounds, Laver-Woodin, the mantle, invariance), which is package G5 in
[the forcing roadmap](literature/cohen-implementation-roadmap-2026-09.md)
section 9.1. "L is a bedrock" (Phase 4) is deliberately not part of this
route; see section 7.

## 2. The obstacle in the textbook route

FHR Theorem 12 builds a total family `{W_r : r ∈ V}`: every `W_r` is a ground,
every ground is some `W_r`, and `x ∈ W_r` is first-order in `x, r`. The
totalization needs a validity predicate "the section `U_r = {x | φ(x, r)}` is
a ground", and in the literature that predicate must itself be a single
first-order formula, so that the mantle `⋂_r W_r` is a first-order definable
class.

The only non-first-order part of "U_r is a ground" is "U_r ⊨ ZFC", which is a
schema. FHR Fact 10 compresses it into one formula: a transitive class
containing all ordinals is an inner model of ZF iff it is closed under the
Gödel operations and almost universal. Proving that equivalence needs the
Gödel normal form theorem for Δ₀ formulas and the reflection principle for a
definable class hierarchy. Neither exists in this repository, in `src/` or in
the forcing research tree. An alternative compression via an internal
satisfaction predicate for set-sized structures is equally absent.

The ground-definability theorem itself never needed any of this. The device
enters only through the requirement that validity be one formula.

## 3. Existing repository content that was considered

- `src/L` builds L through definable power sets (`L.Definability.DefOf`),
  with internal codes and uniform satisfaction under `src/L/Coding/`. It uses
  neither rud functions nor Gödel operations. All of these modules are fixed
  to the host HIT `V` (`V.Hierarchy.𝒮ᵥ`), and `Def` uses the HIT's ability to
  index a set by an arbitrary small host type, which an arbitrary ordinary ZF
  structure lacks. Reusing them here would mean generalizing them to an
  arbitrary `OrdinaryZFC` structure, on a `src` copy that production has
  since refactored. They are the natural starting point for a later
  first-order mantle (section 7), not for this route.
- `Forcing.InternalNameValues` already defines internal name evaluation
  `val_C(τ)` inside an ordinary ZFC structure by definable recursion
  (`valueStep`).
- `Forcing.GenericName` provides the canonical name of the generic and its
  value `generic-set` with `generic-name-reading`.
- `Forcing.OrdinaryModelTransport.FromZFC` transports `OrdinaryZFC` along a
  surjective, membership-preserving map between structures.
- `Forcing.CohenGroundBoundary` shows the cross-chain bridging pattern
  (`QuotientPresentation.Along` agreement) between two presentations of the
  same extension, and `Forcing.CohenNotCH`'s `Family.base-generic` puts the
  Cohen base condition into every generic filter.

## 4. The chosen route: schema-level validity

Validity is stated as a host-level proposition about `V`, not as a formula of
`V`. Membership in a section stays the fixed first-order `groundFormula`.

```text
U r x      := (x ∷ r ∷ []) ⊨ⱽ groundFormula               -- first-order
Sub r      := the substructure of V on Σ[ x ∶ V.S ] ⟨ U r x ⟩
Valid r    := OrdinaryZFC (Sub r)
            × ⟨ U r r ⟩
            × Extension r
Extension r:= ∃ B R z C. U r B, U r R, U r z, (B, R, z) a condition order,
              C ⊆ B a filter meeting every dense D with U r D,
              and every y : V.S is val_C(τ) for some name τ with U r τ
W r x      := Valid r → U r x                              -- totalized
Mantle x   := ∀ r → W r x
GA         := ∀ r → Valid r → ∀ x → U r x
```

`val_C` is the internal evaluation of `Forcing.InternalNameValues`, computed in
`V`. The `U r r` conjunct is the explicit parameter guard of the proof note.
`Valid r` lives at the level of `V`; the parameter ranges over `V.S` rather
than over host structures, so `Mantle` is a class of `V` at the same universe
level. This also removes the universe-size wall recorded in
[the geology dossier](literature/geology.md) section 5, where a mantle defined by
quantifying over all ground classes landed one universe too high.

The external notion that the theorems are measured against is: an ordinary
ZFC structure `𝒲`, a condition order and a generic filter over it, and an
isomorphism between `V` and the extension `𝒲[G]`.

### What is kept

- Exhaustiveness: every external ground of `V` is `U r` for a valid `r`.
- Soundness: every valid `r` yields an external ground whose image is `U r`.
- `x ∈ W_r` is first-order in `x, r` (it is `groundFormula` under the guard).
- The mantle is transitive, contains all ordinals and is contained in every
  ground. `GA` holds iff `V` has no proper external ground, in both
  directions.
- The Cohen extension of a ground satisfies `¬GA`.

### What is given up

Only the theorem that the mantle is a first-order definable class, and with it
`Valid` as a single formula. Results that force statements about the mantle
(computing the mantle of `V[G]` inside `V`, generic-mantle and Usuba-style
arguments) need that formula and are therefore outside this route.

## 5. Work packages

Size figures are non-blank Agda lines, best effort, basis "comparable": the
ground-definability development added 5,651 lines for G0-G4.

| Package | Content | Main reuse | Estimate |
| --- | --- | --- | ---: |
| A | Instance of `ground-definable` for the Cohen extension `Add(ω, κ)` over any ordinary ZFC ground; the ground is a proper class there (the generic set is not in it) | `CohenNotCH` base condition, `GenericName`, the density argument with two incompatible extensions | 0.3-0.5k |
| B1 | `Sub r` as a `ZFStructureₕ`; the internal extension test `Extension r`; genericity over a class | `InternalNameValues`, `Forcing.Generic` | 0.4-0.7k |
| B2 | Exhaustiveness: in `V = 𝒮[G]`, `Valid (embed r₀)` for the ground-definability parameter, and `U (embed r₀)` is the image of `embed` | `OrdinaryModelTransport.FromZFC` along `embed`; `GenericName.generic-set`; ∈-induction comparing `val_C(embed τ)` with the external value | 1.0-1.5k |
| B3 | Soundness: from `Valid r`, the extension of `Sub r` by `C` is isomorphic to `V`, with the ground embedding sent to the inclusion | `ExtensionTheory` over `Sub r`; ∈-induction on pairs of names comparing `value-membership` with `val_C` | 1.0-1.5k |
| B4 | Totalized family `W r`, FHR Theorem 12(1)-(3) in the schema form above | B2, B3 | 0.2-0.3k |
| C | Mantle and GA: transitivity, ordinals, containment in every ground, GA iff no proper ground, Cohen extension satisfies `¬GA` | A, B2-B4 | 0.4-0.7k |

B plus C is about 3-4.5k lines. Order: A, B1, B2, B3, B4, C. B2 alone already
gives "the mantle is contained in every ground" and "GA implies no proper
ground"; B3 is needed for the converse directions.

## 6. Known risks

- Two presentations of the extension. Ground definability lives on the
  `GroundEmbedding` chain, `GenericName` on the `GenericFunction` chain.
  Bridge them once through the propositional structure path and the
  `QuotientPresentation.Along` agreement, as `CohenGroundBoundary` does; never
  compare the chains by conversion (handbook C-31).
- The isomorphism in B3 is a double induction over pairs of names. Keep the
  induction motive a named proposition and avoid `with` on deep modules
  (handbook E-2, E-8).
- `InternalNameValues` evaluates names supported in a given set; check its
  `Support` hypothesis against names drawn from a class before relying on it.

## 7. Deferred, with reasons

- **First-order mantle.** Needs one of: Gödel operations with the normal form
  theorem plus class reflection (FHR Fact 10), or internal satisfaction for
  set-sized structures plus reflection. The second option can start from the
  `src/L/Coding` design after it is generalized to arbitrary ordinary ZFC
  structures, which should wait for the production alignment.
- **"L is a bedrock".** Needs an internal constructible hierarchy in an
  arbitrary ordinary ZF structure and its absoluteness between models with the
  same ordinals. It touches `src/L`, so it should follow the production
  alignment as well.
- **Products, iterations, intermediate models (F7), DDG and Usuba's theorems.**
  Unchanged from the roadmap's later packages. The narrative plan's phrase
  "strongly compact implies the mantle is a ground" does not match the fetched
  literature (hyper-huge in Usuba 2017, extendible in Usuba 2019); correct it
  when that horizon is planned.

## 8. Constraints

`--safe` throughout, explicit `LEM` parameters, no new postulates, holes or
termination bypasses, no added host choice. `GHCRTS="-A64m -I0 -M8g"`, at most
two Agda processes machine-wide, per-process timeouts, and the 2x-main
per-line budget from the handbook. Commits only on request.
