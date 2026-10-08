# What forcing and geology need from FOL.Hyperdoctrine

Read-only study, 2026-10-08. Paths are relative to each worktree. Forcing code is at
`research/forcing/active/current/` (`F/` = `Forcing/`, `G/` = `Geology/`) on
`research/forcing` (HEAD `cbdd0401`). Hyperdoctrine code is under `src/FOL/` on `research/resizing`.

## 0. Corrections to the premise

- Some items in the "no consumer" list are used inside the module. `pair` is used by `atom` and
  `Morphism.act-atom`. `pair-⨾` is used by `atom-sub`, and `wk-lift` by `bound-lift`. All three
  feed `sub-lemma`, which `FOL/Manipulation/Renaming.lagda.md:67` consumes. `ids` and `_⨾_`
  appear in the record fields `[]-id` and `[]-comp`. They cannot be removed without also removing
  the functor laws.
- The forcing branch has no `FOL.Hyperdoctrine`. It defines its own copies of the same ideas:
  - `F/Coding.agda` has `instantiate`, `liftSubstitution`, `Fits` and `instantiate-reading`. These
    are `_⟪_⟫`, `⇑`, `env` and `sub-lemma` again. The grep counts are 133 `instantiate`,
    112 `instantiate-reading`, 212 `unary` and 188 `unary-reading`.
  - `F/Definability.agda`'s `Defined` is `Definable` again. It has 95 uses in 13 modules.
  - `K11/SemanticTransport.agda` re-proves `preservation` along a surjection by direct induction.
  - `G/GroundTransfer.transfer` re-proves Δ₀ preservation along `embed`.

## 1. Semantic notions in the forcing development (old foundation)

| Notion | Where | Hyperdoctrine reading |
|---|---|---|
| Boolean algebra | `F/BooleanAlgebra.agda`: `Lattice`, `Complement`, `CodedComplete` on `Pt B` for a ground set `B`. Suprema exist only over coded subsets `X : S`. | A truth-value object inside the ground. It is not a `TruthValues`, because ∨-elim and ∃-elim fail for a reading `⊤ ≤ a`. |
| Forcing relation and translation | `F/FormulaCode.agda`: `forceCode : Formula K n → Formula S (4+n)` and `Forces φ = Code (forceCode φ)`. ∧ goes to ∧; ∨ to `negCode(negCode ∧ negCode)`; ∃ to `negCode(allCode(negCode …))`; ∀ to `allCode`. | A **forcing hyperdoctrine** H⊩. `Pred n` is the regular (¬¬-closed below p) predicates on conditions × names. ∨ and ∃ are ¬¬-regularized. `Forces φ = H⊩.⟦φ⟧`. |
| Forcing definability | `defined-forces = defined-code (forceCode φ)`; `F/Definability.agda`: `defined-disjunction`, `defined-negative`, `defined-congr`, `defined-equality`, `defined-membership` | `Definable` in the ground's semantic hyperdoctrine with K = S (parameters are constants). The clauses are `Def.or` and `Def.every`∘`Def.imp`∘`Def.reindex`. Recondition and namedPermutation are **reindexing along non-trivial substitutions**, so they need `[]-comp`/`_⨾_`. |
| Boolean values | `F/FormulaBoolean.value φ γ = supᴮ (conditions φ γ)`. The `conditions` set exists only because `Forces φ` is **definable**, through Separation. | A Boolean value exists only for definable predicates (Bell p. 24 and Lemma 1.36). The ground-internal Boolean hyperdoctrine therefore has total ∃ only on a **definable sub-hyperdoctrine**. |
| Generic, truth lemma | `F/Generic.agda`: `Generic`, `Truth U P = ∃p. U p ∧ P p`. `F/Truth.agda:255`: `forcing-truth : Truth U (Forces φ (names γ)) ≡ (η ⊨ᴺ φ)`. | A `Morphism` H⊩ → semantic hyperdoctrine of the name structure of M[G], with `act a γ = Truth U (a γ)`. ∧, ∨ and ⇒ commute by filter laws and genericity. The ∃ obligation is `TarskiVaught`, which `Defined`-based `global-density` (`F/Definability.agda`) discharges. ∀ comes from `∀-from-∃` because both sides are Boolean. So the truth lemma is `Morphism.Elementary.elementary`. |
| Ultrafilter quotient (K13) | `F/UltrafilterTruth.agda`, `F/OrdinaryQuotient.agda`, `F/BooleanModelTransfer.agda` | The same pattern with `act a = (a ∈ U)`. The ∃ obligation is discharged by fullness ("Fullness handles the existential step", roadmap §8). This is a second `Elementary` consumer. |
| Quotient map, surjective transport | `K11/SemanticTransport.agree`, `F/OrdinaryModelTransport.FromZFC` | Pullback along a surjective strong homomorphism. All quantifier obligations hold by surjectivity, without Booleanness. |
| Ground embedding, transfer | `F/GroundEmbedding.agda` (`embed`, `ground-membership`, `injective`), `F/CheckAbsoluteness.agreement`, `G/GroundTransfer.transfer` (Δ₀, both directions), `G/GroundReflect.membership` | A pullback `Morphism` H_ext → H_ground along `embed`. Δ₀ `preservation` uses obligations from `GroundReflect.membership`, which is the analogue of `inM` (the ground is transitive in the extension). This is the shape of `FOL.Absoluteness.restrict`/`abs₀`. |
| Ground definability | `G/GroundDefinability.ground-definable : Σ r. ∀x. Ground x ↔ (x ∷ embed r ∷ []) ⊨ⱽ groundFormula`. `groundFormula-uniform` uses the same pure formula in every structure. | `Definable Ground` in H_ext, given by `Def.reindex (groundFormula , refl) (pair (var zero) (con r))`. A parameter is a constant, so this is reindexing along `pair`. |
| Geology route | `dev/geology-uniform-grounds-route-2026-10.md` §4. `U r x` is first-order. `Valid r` is a host proposition. `W`, `Mantle` and `GA` quantify over r. | `U` is a definable `Pred 2`. `Sub r` restricts to a definable class, as in `FOL.ZFStructure._↾_` with the `restrict` morphism. No definable-validity predicate is needed, because the route deliberately avoids that. |

Beck–Chevalley is used by every reindexing of a quantified forcing clause through `sub-lemma`.
Frobenius, `¬¬-elim` and `∀≡¬∃¬` are used through `∀-from-∃`.

## 2. Sheafified forcing: consequences for the interface only

- **Two possible grounds.**
  - The ground can be the host `V♯` with a host poset P. Then RO(P) is the truth-value object of
    ¬¬-sheaves over P. With Ω-resizing, it is complete for arbitrary families. Here
    `V^{RO(P)}` is a `ZFStructure ℓ (RO P)`, and the existing record already allows any Ω.
  - Geology needs an arbitrary ordinary ground: an inner-model structure inside `V♯`. There the
    algebra stays internal (coded suprema only), and the old design survives unchanged:
    definability is what makes quantifier values and dense sets exist.
- **What a port consumes.**
  - It consumes `Hyperdoctrine` as is, because the record does not depend on truth values.
  - It consumes `sub-lemma` and Beck–Chevalley, which replace `F/Coding.instantiate` and its
    reading lemmas.
  - It consumes `Morphism` with `preservation` (ground transfer) and `preservation-up`.
  - It consumes `isBoolean`, `∀-from-∃`, `TarskiVaught` and `Elementary` (truth lemma and
    ultrafilter quotient).
  - It consumes `Definable` with its combinators (forcing definability, ground definability, and
    discharging `TarskiVaught` through dense sets).
- **What a port adds.**
  - `TruthValues` reads truth values as propositions through `⟨_⟩`. RO(P) and an internal B cannot
    instantiate it. Under the reading `⊤ ≤ a`, ∨-elim, ∃-elim and ⇒-intro all fail. An
    order-based form would let Ω♯ and RO(P) share `Semantic.hyperdoctrine`.
  - H⊩ is a hyperdoctrine whose ∨ and ∃ are ¬¬-regularized relative to P. It is Boolean
    constructively, since ¬¬(a ∨ ¬a) holds. This matters, because `Elementary` needs `isBoolean`
    on both sides.
  - Changing the truth-value object in a morphism needs nothing new. `Morphism` already goes
    between arbitrary hyperdoctrines over the same K.
- **Not needed.** A poset-indexed (Kripke) family of hyperdoctrines, or a Lawvere–Tierney
  topology on presheaves over P. The Boolean-valued route reaches the same results, and the
  existing code uses that route.

## 3. Verdict per unconsumed item

| Item | Verdict | Reason or anticipated consumer |
|---|---|---|
| `Definable` | **keep** | Forcing definability (`defined-forces`), ground definability (`ground-definable`), dense-set existence in `TarskiVaught` for the truth lemma, and Boolean values. It replaces `F/Definability.Defined`. Later, add a bridge to `FOL.Semantics.FormulaPredicate`, the consumed environment-based variant (`L/WellOrder/Base`). |
| `Def.mem-at`, `Def.eq-at`, `Def.bottom` | **reshape** into one `Def.formula φ : Definable ⟦ φ ⟧ = (φ , refl)` | All three are instances of `(φ , refl)`. The forcing atoms (`memCode`/`eqCode`) are definable in the *ground* by other schemas, so they do not use these. |
| `Def.and`, `or`, `imp`, `exists`, `every` | **keep** | They are the clause-wise proof of forcing definability: `forceCode` has ∧, ⇒, ∀, and ∃/∨ through `negCode`. Today `defined-disjunction` and `defined-negative` hand-write them. |
| `Def.reindex` | **keep** (most important) | Parameter instantiation (`unary`/`binary`/`instantiate` in about 350 forcing sites), the recondition and named permutations in `FormulaCode`, and the parameter `pair (var zero) (con r)` in ground definability. |
| `ids`, `_⨾_` | **keep** | The `[]-id`/`[]-comp` laws need them. Nested instantiation needs `[]-comp`, for example `negCode C` inside `unary`. |
| `pair`, `pair-⨾`, `wk-lift` | **keep** | Used internally by `atom`, `atom-sub`, `bound-lift` and `act-atom`. `pair` is also the two-point parameter substitution of ground definability. They could become a less prominent lemma block. |
| `isPropIsBoolean` | **remove** | No forcing or geology site compares or transports `isBoolean` proofs. Booleanness is always passed as data to `Elementary`. It can be re-derived in one line. |
| `transfer` | **remove** | Every forcing and geology transfer is an equality of truth values, which is `preservation`, not a transfer of definability with the same formula. It can be re-derived in one line if a consumer appears. |

## 4. Interface additions, in priority order

1. **Pullback morphism constructor** on `Semantic` (not speculative).
   - Given g : S₁ → S₂ with ∈ and ≈ preserved, build `Morphism H₂ H₁`.
   - Of its fields, only `act-[]` needs a proof (`tm-g`-style). The atoms come from the
     preservation hypotheses, and the connectives are `refl`.
   - It removes the hand-written duplicates `Absoluteness.restrict` and `SkolemHull.pull`.
     Future consumers are `GroundTransfer` (along `embed`), the name-to-quotient map, and
     `OrdinaryModelTransport`.
   - Add a lemma "∥∥♯-surjective g ⇒ every `Obligation` holds" with no Booleanness needed. It
     replaces `K11/SemanticTransport.agree`.
2. **Order-based truth values** (not speculative for any Boolean-valued port).
   - Generalize `TruthValues` to an S-complete Heyting algebra with order `≼`, ⊤ ⊥ ∧ ∨ ⇒, and
     S-indexed ∃/∀ as adjoints. Ω♯ is the instance where `≼` is ⟨a⟩ → ⟨b⟩.
   - `isClassical` becomes `⊤ ≼ a ∨ ¬a`, which matches `isBoolean`.
   - Alternatively, add a second semantic constructor for algebra-valued structures.
3. **Forcing hyperdoctrine H⊩ and the generic morphism** (design is firm, code is speculative).
   - H⊩ follows the `forceCode` clauses, with a constructive `isBoolean`.
   - The generic morphism is `act a γ = ∃p∈G. a(p,γ)`. Its `TarskiVaught` comes from genericity
     plus `Definable`, and `Elementary.elementary` then gives the truth lemma.
   - The same frame, with the ∃ obligation discharged by fullness, gives the ultrafilter
     quotient's truth.
4. **Definable sub-hyperdoctrine** (speculative).
   - Set `Pred n := Σ a. ∥ Definable a ∥₁`. The truncation is needed for `≤-antisym`.
   - It is closed under all operations through the `Def` combinators.
   - It is the domain on which ground-internal Boolean values (`supᴮ` over coded sets) are total.
     That is the only form available over an arbitrary ordinary ground, which geology requires.
5. **Constant change along a morphism** (speculative).
   - Today `Morphism` fixes one K. Comparing extension formulas with ground constants (check
     names, `embed`) against ground formulas needs relabelling along `K → K'`, which is
     `mapFo`/`ConstantMapping` functoriality.
6. **Uniform definability across structures** (speculative, low).
   - `groundFormula-uniform` and the B-route's `U r` use one pure formula in every structure,
     with a parameter slot.
   - A named notion "a `Formula ⊥ (n+1)` whose `⟦_⟧` in each semantic hyperdoctrine is a given
     `Pred (n+1)`" would serve B1–B4 and C.
   - The first-order mantle is deferred by the route note, so nothing more is needed now.

Do not add Kripke or poset-indexed hyperdoctrines, or Lawvere–Tierney topologies over P. No
current or planned consumer needs them.
