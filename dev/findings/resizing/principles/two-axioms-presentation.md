# Presenting the two assumptions as the two axioms of set theory

Date: 2026-10-14. Design note, no code changed. It records the owner's question of 2026-10-14 ("with
some resizing atoms assumed, how can the route be made more elegant and principled, so that it does
not look like a weak metatheory struggling to do a strong object theory"), the levers that were
considered, the owner's rulings, the reader-facing account of the two assumptions that came out of
the discussion, and the concrete prose-level and code-level actions, each with its measured scope.
Nothing here is scheduled; the owner decides per action.

## 1. The levers and the rulings

| Lever | Content | Ruling (2026-10-14) |
| --- | --- | --- |
| 1 | State the two assumptions as object-level axioms of sets, not as metatheoretic resizing | adopt in part; concrete plan in §4 and §5 |
| 2 | Present the ledger as constructive reverse mathematics, aligned with BCST/BIST and algebraic set theory | rejected: the book teaches set theory, it is not a reverse-mathematics text |
| 3 | One reading of the connectives in the model chapters | already studied as E1 (`dev/resizing/stable-truth-2026-10-12/E1-single-reading.md`, 2026-10-13, by the other resizing session): B1 is feasible with no assumption creep, costs API churn (85 chapters, net about +450 lines, +3 to +9 s cold), not harder proofs; the owner chose option C (both forms in code, prose explains the stable reading, tilde = strong form, macron = stable form). Closed |
| 4 | Read the level gap `ℓ` / `ℓ-suc ℓ` as set versus class | adopt in part, after the correction of §3: types read as sizes, propositions read as quantifier complexity |
| 5 | A canonicity theorem `V♯ ≃ ○V` (nullification of the HoTT-book `V`) | probed: false in general, see [nullified-v.md](../obstructions/nullified-v.md) (F18) |
| 6 | One stronger principle (`Ω♯⁺ ℓ` small, that is `nr ∧ Ω♯r`) instead of the pair | rejected |

A side question (could a non-HIT construction, for instance names over a Boolean algebra as in
forcing, avoid the atoms altogether?) is answered in §7: no, for a reason independent of the
construction.

## 2. Why type theory has to say two things that ZF gets for free

Classical first-order logic hands the ZF reader two facts they never think about: a proposition has
one of two truth values, and from `∃! x. φ(x)` one may introduce the term `ι x. φ(x)`. In the book,
`V♯` is not the ambient domain of discourse but an inductively defined object, and inductive
definitions are predicative: a constructor may only refer to things one level below the type being
defined. So the two facts are available by construction only for set-sized conditions, and must be
assumed for class-sized ones. That is exactly where the impredicative content of ZF sits: Power Set
and Replacement. The ledger of `V.Model` (lines 1341 to 1352) already shows the split: six axioms
consume nothing (extensionality, foundation, empty set, pairing, Δ₀ separation, infinity), union and
power set consume `Ω♯Resizing`, full separation consumes `StableResizing` (from `Description`),
replacement consumes `Description`.

## 3. The reader-facing account of the two assumptions

| | Assumption 1, `Ω♯Resizing ℓ` | Assumption 2, `Description ℓ` |
| --- | --- | --- |
| One sentence | The truth values form a set | A set uniquely characterized by any formula exists |
| Intuition | `V♯` behaves like a Boolean-valued model whose algebra of truth values is `B = Ω♯ ℓ`: internally only true and false, externally a whole algebra. The members of `2 = 𝒫(1)` are the mixtures along `B`, one per element of `B` (`Mem-two≃Ω♯`). The assumption says `B` is a set, not a proper class | A statement with unbounded quantifiers asserts that exactly one set satisfies it; that set can be produced. For bounded statements the gluing constructor of `V♯` does this; for unbounded statements the inductive definition cannot (its constructors may not mention statements of the level of `V♯`), so it is an axiom |
| History | Zermelo's power set: `𝒫(a) = B^a`, and function sets are predicative | the step from Zermelo's "definite property" (1908) to Skolem's "any first-order formula" (1922) |
| Formal bridge | `V.Model.presentation`: every set has a set-sized type of members iff `Ω♯r` | `V.Description.Description↔Extraction`: unique ¬¬-existence yields data iff `Description` |
| Ledger | union, power set | replacement; full separation through `{∅ ∣ Q}` (this is `Description→StableResizing`) |
| Not to be said | "sets really are set-sized" | "a class-sized unique existence falls back into a set" |

The correction that produced the second column: "class-sized" qualifies the statement that
characterizes the object, never the object. A proposition is a type and therefore has a level, but
the level of a proposition is not a cardinality (a proposition has at most one proof): it is the
range of its quantifiers. For the ZF reader the level of a proposition translates to quantifier
complexity, bounded against unbounded, Δ₀ against arbitrary. The characterized object is a set in
every case, as in "the Hartogs number of `a`", "the rank of `x`", or "`{∅ ∣ every set can be
well-ordered}`": conditions about the whole universe, answers that are ordinary sets. Assumption 2
does not turn a proper class into a set; it says that gluing may be done along a condition with
unbounded quantifiers. The first application in the book is the least ordinal with an unbounded
stable property (`V.Description`, last section).

Why these two and not excluded middle one level up: `LEM (ℓ-suc ℓ)` gives both at once (two truth
values, and `¬¬∃ = ∃`). The book takes the two consequences that the proofs consume, each matching a
group of ZF axioms.

## 4. Prose-level plan (levers 1 and 4)

### 4a. The level dictionary

One paragraph at the head of `V.Hierarchy`, where `V♯ : Type (ℓ-suc ℓ)` first appears:

| Object | level `ℓ` | level `ℓ-suc ℓ` | what the reader should think of |
| --- | --- | --- | --- |
| types | set-sized types, usable as the index of `sett` | class-sized types; `V♯` itself is a proper class | sets and classes as in NBG |
| propositions | bounded statements: quantifiers range over the members of a set | unbounded statements: quantifiers range over all sets | Δ₀ formulas against arbitrary formulas, never cardinality |
| truth values | the Boolean algebra `B = Ω♯ ℓ`, truth values of bounded statements | truth values of unbounded statements | the `B` of a Boolean-valued model |

Every term used is in the glossary and introduced before `V`: bounded quantifier (`FOL.Syntax`),
Boolean algebra (`FOL.Hyperdoctrine`), class (`Base.Prelude`), presentation (`V.Hierarchy`). New
glossary terms: none. Recaps to rewrite: 4 (`omega-not-not-resizing`, `description-principle`,
`stable-reading`, `sheaf-one-level-up`), which today explain themselves by "level `ℓ-suc ℓ`".

### 4b. Replacement rule for the prose

Scope: the English prose lines of `src/V` and `src/L` that mention `ℓ-suc ℓ`, 69 lines (V 31,
L 38), with the two other languages in step. Not touched: `src/Base` (61 lines, these chapters are
about the mechanism itself, except the definition paragraph of `Ω♯Resizing` in `Base.Resizing`) and
`src/FOL` (13 lines).

| The sentence is about | today | after |
| --- | --- | --- |
| a proposition or truth value | "a proposition at level `ℓ-suc ℓ`" | "an unbounded statement", "the truth value of an unbounded statement" |
| a type | "a type at level `ℓ-suc ℓ`" | "a class-sized type" |
| code in a definition or theorem statement | `Type (ℓ-suc ℓ)`{.Agda} | kept, with the dictionary wording beside it at first occurrence |

### 4c. The mixing paragraph

At the introduction of `glue` in `V.Hierarchy`: gluing is the mixing of names along a condition in a
Boolean-valued model, `sep` says that mixtures equal under every condition are equal; at
`Mem-two≃Ω♯` in `V.Model`: the members of `2` are exactly the mixtures. One paragraph in three
languages plus one sentence.

### 4d. The universe tower as a tower of `V_κ`

Optional remark in `V.Hierarchy` or `Origin`; verify the direction of Rathjen 2017, Theorem 6.5
before writing.

### 4e. Narrative (lever 1c)

One paragraph each at the head of `V.Model` and in `Origin`: the type theory proves the six free
axioms; assumption 1 adds Zermelo's size axioms, assumption 2 adds Skolem's arbitrary formulas. The
ledger table of `V.Model` gets a column "set-theoretic form" with the two entries "the truth values
form a set" and "a set uniquely characterized by any formula exists".

### 4f. Entrance (lever 1a)

Today a reader meets `Ω♯Resizing` in the grid chapter `Base.Resizing` (32 top-level definitions, 29
English prose lines mentioning `ℓ-suc ℓ`). Downstream chapters import 7 of its names
(`Ω♯Resizing` 99 times, `module Encoding` 3, `lowerNull` 2, `isEssSmall` 2, `StableResizing`,
`liftΩ♯`, `isPropIsEssSmall` once each). Proposal: split into `Base.Resizing` (the consumed names and
their lemmas, about 10 definitions) and `Base.ResizingGrid` (propositional, null and Ω resizing,
invariance one level up, the relations with LEM and WLEM, the grid), the latter placed after
`V.Model` in the catalog as an analysis chapter. Code unchanged; catalog, routes and the glossary's
`introduced_in` fields updated; the forcing branch's imports checked. Needs the owner's separate
approval because it moves a chapter.

Scope of 4a to 4f, all prose-only except where noted:

| Place | Change | Code |
| --- | --- | --- |
| `V.Hierarchy` head and at `glue` | dictionary paragraph, mixing paragraph | none |
| `V.Presentation`, `V.Description` heads | one paragraph each rewritten | none |
| `V.Model` head, ledger table, at `Mem-two≃Ω♯` | one paragraph, one column, one sentence | the wrapper of §5.1 if adopted |
| `Base.Resizing`, definition paragraph of `Ω♯Resizing` | one paragraph rewritten | none |
| `Origin` | one paragraph | optional re-export |
| `src/V`, `src/L` prose | 69 lines by the rule of 4b | none |
| glossary | 4 recaps | none |

Gates: prose-only check, terminology lint, i18n structure. Order: glossary recaps first, then 4a,
4c, the wrapper, 4e, then the line-by-line 4b.

Open decisions: "unbounded statement" against "unbounded formula" (the latter collides with the
object-language term `object-formula`; "statement" is preferred); whether the Boolean-valued analogy
appears only in 4a and 4c (preferred) or throughout; whether assumption 1 gets a reader name such as
"the truth values form a set" or keeps "Ω♯-resizing" with a new explanation (preferred: keep the
name, since a rename touches the glossary and the parameter sentence of 96 chapters, and the name was
fixed by the owner on 2026-10-08).

## 5. Code-level plan

Measured facts:

| Fact | Count |
| --- | --- |
| chapters taking `(ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)` | 54; module application sites in 54 files |
| chapters taking `(Ω♯r : Ω♯Resizing ℓ)` only | 42 |
| how `ds` is consumed | `describe` 90, `isSheafL` 59, `stable∃L` 56, `describeLeastOrd` 40, `extractsL` 6; direct uses of `ds` as gluing 16 |
| how `Ω♯r` is consumed | through `Base.Resizing.Encoding` (`Ω = Ω♯r .fst`, `code`, `decode`), 4 consumers; no other consumer of `Ω♯Resizing` in `src/Base` or `src/FOL` |
| chapters re-deriving `sr` from `ds` | 2; chapters taking `Ω♯r .fst` directly: 1 |
| power set | `𝒫V v = sett (⟪ v ⟫ → Ω) (subsetOf v)`, literally `Ω^a` |
| the set of truth values | `two` and `Mem-two≃Ω♯` live in `private module TwoElement` of `V.Model` |
| performance handbook | M-11 recommends bundling hypotheses into one record parameter; R-1 requires cheap field types |

### 5.1. One record parameter with set-theoretic field names

```agda
record ZFAssumptions (ℓ : Level) : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    truthValuesSmall : Ω♯Resizing ℓ   -- the truth values form a set
    description      : Description ℓ  -- a set uniquely characterized by any formula exists
  Ω        = truthValuesSmall .fst
  describe = Description↔Extraction .fst description
  sr       = Description→StableResizing description

module L.CardinalAbove {ℓ : Level} (𝔄 : ZFAssumptions ℓ) where
V⊨ZF  : ZFAssumptions ℓ → isZFModel
L⊨GCH : (𝔄 : ZFAssumptions ℓ) → GCHStatement (L⊨ZF 𝔄)
```

- Gain: the axiom list exists once in code; the three milestone signatures read "given these two
  axioms". The 42 `Ω♯r`-only chapters are unchanged and receive `truthValuesSmall 𝔄`, so the ledger
  granularity survives.
- Scope: 54 module headers, application sites in 54 files, the parameter sentence of 54 chapters in
  three languages; all scriptable.
- Performance: M-11 has no measurable effect at 2 hypotheses and no cost; R-1 asks that the field
  types be cheap, and `Description ℓ` unfolds to `isEquiv` on `V♯`, so cold-time the three heaviest
  modules of the M4 profile (`CodeDomainAdequacy`, `HullCounting`, `SatisfactionClauseSemantics`)
  before and after.
- Cost: the forcing branch's port must follow. The derived members buy little (2 chapters re-derive
  `sr`, 1 takes `Ω♯r .fst`).

### 5.2. Consume `ds` only through one operator

The 16 direct uses of `ds` as gluing along a class-sized proposition are routed through `describe`
(Russell's ι, already present) or one named helper `glue⁺`. The parameter then appears in the L
chapters only as the ι-operator. 16 sites and one helper; no cost; prerequisite of 5.3.

### 5.3. Swap definition and lemma for `Description`

```agda
Description ℓ = Extracts (stableTruth (V♯ {ℓ}))          -- axiom: unique characterizations yield data
sheafOneLevelUp : Description ℓ → isSheaf (ℓ-suc ℓ) V♯   -- lemma: hence gluing along unbounded statements
```

- Gain: the parameter's type is the ι-principle itself; the sheaf form becomes a consequence.
- Scope after 5.2: the bodies of four helpers (`isSheafL`, `stable∃L`, `describeLeastOrd`,
  `extractsL`) and `describe` itself (becomes the identity).
- Cost: the forcing branch's `DefinableDescription` is a variant; check first whether it is built on
  the `isSheaf` form.
- The analogous swap for `Ω♯r` is not advised: the truth-value form is what the grid chapter works
  with, and `V♯` is not yet defined there. Its orthodox face is 5.4.

### 5.4. The set of truth values, and "power set is a power of 2"

Make `two` public in `V.Constructions` as `𝟚 : V♯` (that is `𝒫(1)`), with the theorem `Mem 𝟚 ≃ Ω`,
and explain `𝒫V` as `Ω^a`; optionally add an internal exponent set `v ⇒ 𝟚` with
`𝒫V v ≡ (v ⇒ 𝟚)`.

- Gain: assumption 1 has a visible object in code, and Zermelo's `𝒫(a) = 2^a` is a theorem.
- Scope: moving `two` out of the private module, about 30 lines; the exponent set does not exist
  (no `_⇒_` construction in `V.Constructions` or `src/L`), about 100 to 200 new lines.
- Cost: the second half is a new construction, to be scheduled separately.

### 5.5. Not recommended

| Idea | Reason |
| --- | --- |
| instance arguments for the two principles | instance resolution adds inference cost (handbook A rules); the style guide does not use them |
| renaming `Ω♯Resizing` again | 99 use sites; the name was fixed by the owner on 2026-10-08 |
| new superscript-plus synonyms such as `Ω⁺` | ruled out by the owner |
| a Σ-structure bundling `V♯` with its axioms | every theorem is about this one `V♯`; there is no second instance |
| changing the module parameters of the 96 chapters to the object-level forms (`SmallMembers`, `Extraction`) | E1-scale churn for a renaming; the wrappers of 5.1 and the bridges give the same signature |

Recommended order: 5.2 and 5.1 in one wave (mechanical changes and one performance check); 5.3 after
the forcing-branch check; 5.4 as a separate construction task. Afterwards the code shows one record
`ZFAssumptions` with two fields, one ι-operator, one set `𝟚`, and the power set as its power.

## 6. What canonicity statement may be written

[nullified-v.md](../obstructions/nullified-v.md): `V♯` is not the nullification of the HoTT-book `V`
as a type (injectivity of the comparison would give the double negation shift at level `ℓ`). The
statement that holds, and that the prose may make, is the HIT's own: `V♯` is the hierarchy `V` of
the HoTT book interpreted in the subuniverse of sheaves, with `∥_∥₁` read as `∥_∥♯[ ℓ ]` and
`glue`/`sep` saying that the result lies in the subuniverse. "`V♯` is the sheafification of `V`" must
not be written.

## 7. No construction avoids the assumptions

Asked on the side: could a construction other than the HIT, for instance names over a Boolean
algebra as in forcing, avoid the resizing atoms? No, for a reason independent of the construction:
any model of ZF, indeed of `Z₂`, exceeds the proof-theoretic strength of assumption-free Cubical
Agda (Rathjen 2017, Cor. 6.7; hypothesis (H) of
[resizing-free-zf.md](../obstructions/resizing-free-zf.md)), so an assumption-free construction
stops at the KP/CZF tier `T₀`. A construction only moves the gap:

| Construction | free | gap | what closes it |
| --- | --- | --- | --- |
| the HIT `V♯` | extensionality, pairing, infinity, foundation, Δ₀ separation | gluing along class-sized statements; the universe of truth values is large | `Description`, `Ω♯Resizing` |
| names over a Boolean algebra `B` | the same, plus the truth lemma | `⟦∃x φ⟧ = ⋁_τ ⟦φ(τ)⟧` is a join over the class of all names; a small `B` is complete only for small families, so unbounded formulas have no truth value | `B` complete for class-sized families, which is `Ω♯Resizing` in another guise |
| Aczel's W-type with bisimulation (no quotient) | CZF | power set, full separation | an impredicative universe |
| a deep embedding of an impredicative type theory, then `V` inside it | the syntax | the semantics | the same strength |

The Boolean-valued construction does buy forcing once the two assumptions are in place (the forcing
branch), and it supplies the vocabulary of §3 and §4c for the HIT version: the reader sees the
forcing world-view without a change of construction. The only ways to avoid the word "resizing" are
`LEM (ℓ-suc ℓ)` as on `main`, which is stronger, or a system with an impredicative `Prop` (Coq;
Werner, Barras), which `--safe` Cubical Agda does not have.

## References

- E1: `dev/resizing/stable-truth-2026-10-12/E1-single-reading.md` (untracked, resizing worktree);
  owner decision in `dev/resizing/stage3/TASKS.md` §21.4 to §21.5.
- [nullified-v.md](../obstructions/nullified-v.md), [sealed-universes.md](../obstructions/sealed-universes.md),
  [resizing-free-zf.md](../obstructions/resizing-free-zf.md), [stable-reading.md](stable-reading.md),
  [description-and-replacement.md](description-and-replacement.md).
- `dev/cubical-agda-performance.md`, rules M-11 and R-1.
- Zermelo 1908 (definite properties); Skolem 1922 and Fraenkel 1922 (formulas, Replacement);
  Bell, Set theory: Boolean-valued models and independence proofs (mixtures, the maximum principle);
  Rathjen 2017, Cor. 6.7.
