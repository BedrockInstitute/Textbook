# Batch 1, review point A: code structure, names and chapter outlines

> **Revised 2026-10-06 after owner feedback.**
> - `Base.Null` is merged into `Base.Sheaf`.
> - The term "null proposition" is dropped: a proposition is a sheaf. The
>   remaining terms are dense, sheaf, sheafification and stable.
> - `∥ X ∥♯` is now `♯ ∥ X ∥₁`.
> - `𝔅` and `caseSheaf` moved to `Base.InternalClassical`.
> - Category-theory terms in the FOL chapters are kept, with logic
>   explanations in the prose.
>
> Sections 3 and 4 below are superseded where they mention `Base.Null`,
> `isNull` or `hProp♯` via nullness. See section 7.

Status 2026-10-06. Batch-1 code is in the overlay `dev/resizing/next/`, written
as plain `.agda` without prose. Module paths match `src/`. Nothing in `src/` has
been changed yet. In 1b each module becomes a trilingual `.lagda.md` in `src/`,
written following `dev/resizing/craft-base-classical-choice.md`.

## 1. Verification of 1a

| Check | Command | Result |
| --- | --- | --- |
| New Base modules | `dev/resizing/next/check-new.sh Base/InternalClassical.agda` | exit 0 (Null → Sheaf → InternalClassical) |
| New FOL modules | `check-new.sh FOL/Hyperdoctrine.agda` | exit 0, 1.75 s |
| Whole book through the overlay | `dev/resizing/next/typecheck-next.sh Frontier.agda 420` | exit 0, **223.13 s**, peak RSS **1.57 GB** (1,567,506,432 B) |
| Same route, unchanged book (control) | same | 208.68 s, 1.79 GB |

- **What the whole-book run includes.** The overlay replaces `FOL.ZFStructure`,
  `V.Model` (choice parts removed) and `Origin` (new Theorem 0, no Theorem 2).
  It adds `Base.Null`, `Base.Sheaf`, `Base.InternalClassical`,
  `FOL.Substitution` and `FOL.Hyperdoctrine`.
- **Time.** The +14 s over the control covers the five new modules plus a
  fresh recheck of everything downstream of `FOL.ZFStructure`.
- **Memory.** Peak RSS is lower than the control's, within the ~17 % spread
  the handbook records above 1 GB (H-14).
- **Hygiene.** No postulates, holes or termination pragmas. No LEM or choice in
  any new module. `ΩResizing` appears only as a module parameter
  (`Base.InternalClassical`).

## 2. Chapter map of batch 1

Names follow the decisions of 2026-10-06:

- `♯` marks the sheaf layer;
- `ᶜ` stays the class marker;
- `𝔅` is the universe of sheaves;
- the `ᴴ` superscript marks hyperdoctrine fibre operations;
- the `ˢ` superscript marks truth-value-object fields, alongside `∈ˢ` and `≈ˢ`.

| Order | Module | Proposed title (en / zh / ja) | Status after batch 1 |
| --- | --- | --- | --- |
| 0 | `Origin` | unchanged | rewritten parts, `human_reviewed: false` |
| 1 | `Base.Prelude` | unchanged | unchanged (see §4) |
| 2 | `Base.Impredicativity` | unchanged | unchanged, stays reviewed |
| (none) | `Base.Classical` (old, LEM) | unchanged | kept until the stage-2 cutover |
| 3 | `Base.Null` (new) | Dense and null propositions / 稠密命题与零化命题 / 稠密な命題と零化命題 | new |
| 3′ | `Base.Sheaf` (new) | Sheaves / 层 / 層 | new |
| 3″ | `Base.InternalClassical` (new) | Internal classical logic / 内部经典逻辑 / 内部の古典論理 | new; takes chapter 3's place at cutover |
| 4 | `Base.Choice` | (none) | deleted (§6) |
| 5 | `FOL.Syntax` | unchanged | unchanged, stays reviewed |
| 5′ | `FOL.Substitution` (new) | Substitution / 代换 / 代入 | new |
| 5″ | `FOL.Hyperdoctrine` (new) | First-order hyperdoctrines / 一阶超学说 / 一階ハイパードクトリン (translations pending) | new; translations need glossary research |
| 6 | `FOL.ZFStructure` | unchanged | extended, `human_reviewed: false` |

## 3. Outlines

Common frame for every chapter (craft §8 Frame and Do 1–3):
- an opening distinction followed by a one-sentence plan;
- the inherited questions, as bullets ending in "?";
- `##` sections in the order notion → construction → theorem → Recap;
- every declaration under a localized statement label;
- helpers in a `private module` fold;
- the assumption used in exactly one announced place.

### Base.Null (no axioms)

- **Opening.** Classical rules are sound for hProp-valued semantics only under
  LEM. Some propositions nevertheless behave classically without any axiom:
  those closed under gluing along dense propositions. Plan: define them, show
  they are closed under the logical operations, and construct their existential.
  - Adapted from old Classical L20–29: why the foundation stays constructive.
- **## Dense propositions.** `isDense P = ⟨ ¬ ¬ P ⟩` (Definition). The
  existing hProp negation is reused; no new symbol.
- **## Null propositions.**
  - `isNull`, `isPropIsNull`, `hProp♯`, `isSetHProp♯`, `hProp♯≡`.
  - **Lemma** `stable→null`.
  - **Construction** (closure, one label, bulleted): `nullΠ`, `null⊓`,
    `null⇒`, `null⊥`, `null¬`.
  - **Table** of what is null and why, after the craft's three-row data
    table.
- **## Null propositions form a sheaf of truth values.** **Construction**
  `glue♯`, `glue♯-β`, `sep♯`.
  - Figure candidate: `fig-classical-roundtrips` adapted to "glue then
    restrict".
- **## The sheaf existential.**
  - The data type `∥_∥♯[_]` (constructors `∣_∣♯`, `squash♯`, `dense♯`), with
    `∥_∥♯ₚ`, `isNull∥∥♯`.
  - **Construction** `rec♯`, `bind♯`, `map♯`.
  - **Lemma** `∥∥♯→¬¬`.
  - Figure candidate: `fig-choice-truncation` triangle with a null target, to
    show elimination into null propositions.
- **## The connectives of the sheaf logic.**
  - `Ω♯ ℓ = hProp♯ ℓ (ℓ-suc ℓ)`, together with the level remark.
  - **Construction** `_∧♯_ _∨♯_ _⇒♯_ ⊥♯ ¬♯_ ∃♯ ∀♯`.
- **## Recap.** Points to the next chapter only.

### Base.Sheaf (univalence, no axioms)

- **Opening.** Null propositions are the propositional case of a notion that
  applies to every type. Plan: define sheaves, show that sheaves form a sheaf,
  and sheafify.
- **## Sheaves.**
  - `isSheaf`, `isPropIsSheaf`.
  - **Construction** `glueSheaf`, `glueSheaf-β`, `sepSheaf`.
  - **Lemma** `isSheafΠ`.
  - **Proposition** `null→isSheaf` / `isSheaf→null` (propositions).
- **## The universe of sheaves.**
  - `𝔅 ℓ₀ ℓ`, `glue𝔅`.
  - **Theorem** `isSheaf𝔅`: gluing is a Π over the dense proposition, and the
    β rule and uniqueness come from `ua`.
  - Figure: a factorization triangle (craft Don't 6: a triangle, not a padded
    square).
- **## Sheafification.**
  - The data type `♯[_]` (`η glue glue-β sep trunc`).
  - **Lemma** `isSheaf♯`.
  - **Theorem** `ext♯` (universal property).
- **## Classical case distinction.**
  - `decProp`, `denseDec` (⟨P⟩ ⊎ ¬P is dense, constructively).
  - **Construction** `caseSheaf` with `caseSheaf-yes` / `caseSheaf-no`.
  - Reflection after the proof: why this does not decide P (craft Do 8).
- **## Recap.**

### Base.InternalClassical (parameter: resizing)

- **Opening.** External LEM is not assumed anywhere in the book. Inside the
  sheaf layer, classical logic holds once propositions can be resized. Plan:
  show that null equals stable, internalize excluded middle, and extract unique
  elements.
  - Diaconescu is mentioned in one paragraph as historical motivation for why
    neither LEM nor choice is assumed globally (craft §8, "worth adapting").
- **## Resizing and stability.** `module Classical (r : Resizing ℓ₁ ℓ₀)`.
  - **Lemma** `null→stable`.
  - **Proposition** `stable↔null`.
  - **Lemma** `¬¬→∥∥♯`.
  - The pattern "the assumption has only one remaining role" (craft P5 and
    Classical L351–363): resizing enters only in the dense proposition `R`.
- **## Excluded middle inside.** **Theorem** `excluded-middle`. **Corollary**
  `byCases`.
  - Table: external LEM / internal `∥ P ⊎ ¬P ∥♯` / ¬¬-stability, and what each
    supplies (craft checklist 17).
- **## Definite description in sheaves.** **Theorem** `extract`.
  - Figure candidate: the gluing `y₀ = glueSheaf R dR pick`.
- **## Theorem 0.** `module _ (Ωr : ΩResizing (ℓ-suc ℓ) ℓ)`:
  `internal-excluded-middle`, `internal-double-negation`.
- **## Recap.**

### FOL.Substitution (new)

- **Opening.** Reindexing formulas along term substitutions; what the semantics
  needs from syntax.
- **Contents.** **Construction** `Subst`, `_⟨_⟩ₜ`, `ids`, `_⨾_`, `wkₜ`, `wk`,
  `⇑`, `pair`; **Lemma** `wk-lift`, `pair-⨾`; **Definition** `_⟪_⟫`.
- **Overlap.** `FOL.Manipulation.Renaming` overlaps with this chapter. It is a
  W6.5 restructuring candidate, not part of batch 1.

### FOL.Hyperdoctrine (new)

- **Opening.** One semantic interface for all the truth-value worlds used in
  the book (hProp, null propositions, and later Boolean-valued ones). Plan:
  define the interface, interpret formulas, and transport satisfaction along
  morphisms.
- **## Fibres and reindexing.** The record `Hyperdoctrine`. Its fields are
  grouped into Constructions: order, connectives, reindexing laws, quantifiers
  with Beck–Chevalley, atoms.
- **## Interpretation.** `⟦_⟧ᴴ`, `atom`, `bound`. **Theorem** `sub-lemma`.
- **## Definable predicates.** `Definable`, `Def.*`.
- **## Fibre algebra.** `frobenius`, `distrib`, `¬¬-elim`, `∀≡¬∃¬`.
- **## Morphisms and preservation.**
  - `Morphism`, `Obligation`.
  - **Theorem** `preservation`, together with the one-sided version.
  - `∀-from-∃`.
  - **Theorem** `Elementary.elementary` (Tarski–Vaught).
- **## Example.** `TwoElement.two`.
- **## Recap.** The semantic instances follow in the structure chapter.

### FOL.ZFStructure (extended; existing sections unchanged)

The existing sections stay: carrier, `ZFStructureₕ`, `hPropView`, `_↾_`. New
sections follow:

- **## Truth-value objects.** The record `TruthValues S Ω ℓT`, with fields
  `⟨_⟩ᵗ`, `⊤ˢ ⊥ˢ _∧ˢ_ _∨ˢ_ _⇒ˢ_ ∃ˢ ∀ˢ` and their introduction and elimination
  laws, and `isClassical`. **Example** `hPropTruth`.
- **## Membership for any truth values.** `TruthView` (`_∈ᵗ_`, `Transitive`).
- **## The semantic hyperdoctrine.** `Semantic.hyperdoctrine`,
  `Semantic.boolean`.
- **Placement.** These sections sit before the module-level
  `open ZFStructure using ( S; isSetS )`. That `open` would otherwise make `S`
  ambiguous.

### Origin

- **Preface.** Gains the charter's core paragraph (draft in the plan, §1.4).
- **Milestones.**
  - **Theorem 0**: `internal-excluded-middle` and `internal-double-negation`,
    under `ΩResizing`.
  - **Theorem 1**: `V⊨ZF` (unchanged in batch 1).
  - **Theorems 2 and 3**: `L⊨ZFC` and `L⊨GCH` (renumbered, LEM until cutover).
  - Theorem 2 (`V⊨ZFC`) and `SetChoice→LEM` / `LEM→ΩResizing` are removed.

## 4. Base.Prelude under the agreed principle

| Cubical name | Base modules using it | Decision |
| --- | --- | --- |
| `isPropΠ3`, `isSetΣ` | Null only | local import |
| `isProp→PathP`, `fromPathP`, `substRefl`, `isProp→SquareP`, `isPropΠ2`, `isEquiv`, `isPropIsEquiv`, `invIsEq`, `secIsEq`, `retIsEq`, `invEquiv`, `isoToIsEquiv`, `ua` | Sheaf only | local import |

Impredicativity and the old Classical import no Cubical names locally. The
Choice imports (set quotients) disappear with the chapter. **Result: batch 1
adds nothing to Prelude.** The usage-count pass for names used outside Base
happens in stage 3, as planned.

## 5. Questions for the owner

1. Module names: `Base.Null`, `Base.Sheaf`, `Base.InternalClassical`,
   `FOL.Substitution`, `FOL.Hyperdoctrine`.
2. Titles in the table above, especially the Chinese and Japanese renderings
   of hyperdoctrine, null proposition and sheaf existential. Glossary research
   comes first in 1b.
3. Notation:
   - `isDense`, `hProp♯`, `Ω♯`, `∥_∥♯[_]` and `♯[_]`;
   - the `ᴴ` fibre operators;
   - `TruthValues` with `⟨_⟩ᵗ` and the `ˢ` operators;
   - `act` for a morphism's action.
4. Whether `FOL.ZFStructure` should receive the truth-value and semantic
   sections. The alternative is a separate new chapter, which would leave
   `FOL.ZFStructure` reviewed and untouched. The milestone gate then needs
   that chapter consumed elsewhere; `FOL.Semantics` would import it in stage 2,
   but in batch 1 it would be unconsumed.

## 6. Housekeeping for deleting Base.Choice (applied in 1b)

These references must change together (craft §8, "Housekeeping"):

- **Book sources.** `src/Origin.lagda.md`; `src/V/Model.lagda.md` (the choice
  section and its prose); `src/README.md:34`; the margin note in
  `src/Base/Prelude.lagda.md:150–182` (link to Base.Classical stays until
  cutover).
- **Catalog, routes and glossary.**
  - `site/reading-catalog.json` (chapters and route `common-foundations`);
  - `site/glossary.toml` (`introduced_in = "Base.Choice"`: set-valued choice
    and set quotient; still matched in `L.Choice/*` and
    `L.GCH.CardinalSquareLaw`, so re-home or delete);
  - `site/host-lem-inventory.json` (unaffected, since Base is not scanned).
- **Style and figure specs.** `site/STYLE-i18n.md` (Diaconescu label example,
  strict-chapter list, `fig-lower-set-choice` layout example);
  `site/static/bedrock-diagrams.css` (the `choice-*` rules).
- **Tests.** `scripts/tests/serve-boilerplate-regression.py:48`
  (`zh/Base.Choice.html`); `scripts/tests/test_lint_prose.py:52`.
- **Outcrop submodule.** `outcrop/docs/RENDERER-MARKDOWN.md:287` and
  `outcrop/docs/RENDERER-RECIPES.md` (first-use links to Base.Choice). Changing
  these requires an Outcrop commit before the Bedrock pointer update. I propose
  re-pointing the examples to another chapter in 1b.

## 7. Revision of 2026-10-06 (owner feedback on terminology)

| Chapter | Content after the revision |
| --- | --- |
| `Base.Sheaf` (no axioms) | dense propositions → sheaves (`isSheaf`, `glueSheaf`, `sepSheaf`, `isSheafΠ`) → sheaf propositions (`sheafProp`, `hProp♯`, `stable→sheaf`, `sheaf⊓`, `sheaf⊥`, `sheaf¬`, `glueHProp♯`) → sheafification `♯[_]` (`isSheaf♯`, `ext♯`, `isProp♯`) → sheafified truncation `∥ X ∥♯ = ♯ ∥ X ∥₁` (`∣_∣♯`, `rec♯`, `bind♯`, `map♯`, `∥∥♯→¬¬`) → `Ω♯` and its connectives |
| `Base.InternalClassical` | case distinction (`decProp`, `denseDec`, `caseSheaf`) → the universe of sheaves `𝔅`, `isSheaf𝔅` → `module Classical (r : Resizing ℓ₁ ℓ₀)`: `sheaf→stable`, `stable↔sheaf`, `¬¬→∥∥♯`, `excluded-middle`, `byCases`, `extract` → Theorem 0 |

- **Sizes** (nonblank non-comment code lines): Sheaf ≈ 140, InternalClassical
  ≈ 100. The existing non-Prelude Base chapters have at most 76 (Choice).
  Merging both would exceed that, so they stay two chapters.
- **Prelude.** No additions. The one name both chapters needed,
  `isoToIsEquiv`, is written `isoToEquiv … .snd` with existing Prelude
  vocabulary.
- **Positivity probe** (`dev/resizing/next/PositivityProbe.agda`). A HIT
  constructor may take `♯[ ℓ ] ∥ fiber … ∥₁` (exit 0), so the stage-2 sheaf
  hierarchy can use the sheafified truncation directly.

## 8. Revision of 2026-10-06, second round (owner feedback)

- **`isNull` is kept as a concept** (null proposition, after the cubical
  library and the HoTT literature), without a chapter of its own. In
  `Base.Sheaf` it comes right after dense propositions:
  - `isNull`, `isPropIsNull`, `hProp♯ = Σ Q, isNull ℓ₀ Q`, `stable→null`,
    `nullΠ`, `null⊓`, `null⇒`, `null⊥`, `null¬`, `glueHProp♯`;
  - then general sheaves;
  - then `null→isSheaf` / `isSheaf→null` (a proposition is null exactly when
    it is a sheaf);
  - then sheafification and the sheafified truncation (`isNull∥∥♯`, `rec♯`
    over a null goal).
- **`Base.InternalClassical`** uses `null→stable`, `stable↔null`, `byCases`
  and `extract` with null hypotheses.
- **`isDense` is kept.** Its first use in prose notes that the cubical library
  calls `¬ ¬ A` `NonEmpty`. "Stable" matches the library's `Stable`.
- **Connectives in the ♯ layer** now read `⊓♯ ⊔♯ ⇒♯ ¬♯ ⊥♯ ∃♯ ∀♯`, aligned
  with the Prelude's `⊓ ⊔ ⇒ ¬ ⊥`. Whether the `ᴴ` and `ˢ` layers follow, as
  `⊓ᴴ ⊔ᴴ` and `⊓ˢ ⊔ˢ`, is pending.

## 9. Revision of 2026-10-06, third round: one operator table

The owner unified the logical operators. Only the sheaf layer is
mathematically new: the model's truth values are `Ω♯`, where disjunction and
existence must be sheafified. The two abstract interfaces add no symbol family
of their own.

| Family | Connectives and quantifiers | Carrier |
|---|---|---|
| host `hProp` (Prelude) | `∧ ∨ ⇒ ¬ ⊤ ⊥`, `∀[ x ∶ A ]`, `∃[ x ∶ A ]` | `⟨_⟩` |
| object syntax | `∧̇ ∨̇ ⇒̇ ¬̇ ⊤̇ ⊥̇ ∀̇ ∃̇` (unchanged) | |
| sheaf propositions `Ω♯` | `∧♯ ∨♯ ⇒♯ ¬♯ ⊤♯ ⊥♯`, `∀♯[ x ∶ A ]`, `∃♯[ x ∶ A ]` | `⟨_⟩♯` |
| interfaces (`TruthValues`, `Hyperdoctrine`) | unmarked fields `⊤ ⊥ ∧ ∨ ⇒ ¬ ≤` and `∀[ φ ] ∃[ φ ]`, used qualified (`T.⟨ a ⟩`, `a H.∧ b`, `H.∃[ φ ]`) | `⟨_⟩` (field) |

- **Host rename.** The Prelude renames the library's `_⊓_ _⊔_` to `_∧_ _∨_`
  in its import directive, which also sets the fixities. The whole book follows.
- **One fixity scheme.** In every family `¬` is 13, `∧ ∨` are 12 (right
  associative) and `⇒` is 10 (right associative), the levels of the object
  syntax. The host fixities were the library's (8, 6 and 10), against
  STYLE-agda's rule that corresponding operators share a level. Reindexing
  `_[_]` is 20, like the other substitutions; the fibre order `_≤_` is 4, like
  `_⊨_`.
- **Quantifier fields are `∀[_]` and `∃[_]`.** The bare name `∀` is an Agda
  keyword: the host's `∀[ x ∶ A ]` starts with the token `∀[`, the object
  syntax's `∀̇` carries a combining dot, and the earlier `∀ᴴ` had its mark, so
  none of them was the bare keyword. The owner rejected `⋀ ⋁`. The closed
  form `∀[ φ ]` keeps the glyph and was checked to work unqualified and
  qualified (`H.∀[ H.∃[ a ] ]`). A lambda inside it needs parentheses,
  `T.∃[ (λ x → …) ]`. `FOL.Hyperdoctrine` also hides the host
  `∀[]`/`∃[]` syntax. The laws keep their names: `∃-unit`, `∃-elim`,
  `∀-counit`, `∀-intro`, `BC-∃`, `BC-∀`, `∀≡¬∃¬`, `∀-from-∃`. The atoms
  are `∈` and `≈`.
- **`TruthValues` moves to `FOL.Hyperdoctrine`** (confirmed by the owner). A record field cannot share
  its name with a name already in scope, and `FOL.ZFStructure` opens the host
  connectives. `FOL.Hyperdoctrine` hides them from the Prelude and holds both
  interfaces. `FOL.ZFStructure` keeps `hPropTruth`, `TruthView` and
  `Semantic`. Its hyperdoctrine record now reads as the Tarski clauses, with
  no helper operators (`_≤ᵖ_`, `∃ᵖ`, `∀ᵖ` and `_[_]ᵖ` are gone).
- **Sheaf layer additions.** `⊤♯` (with `null⊤`), the binder forms
  `∀♯[ x ]`, `∀♯[ x ∶ A ]`, `∃♯[ x ]`, `∃♯[ x ∶ A ]` mirroring the Prelude,
  and `⟨_⟩♯` for the carrier of a sheaf proposition. `null⊓` is now `null∧`.
- **Relations** keep their layer marks: `∈ˢ ≈ˢ` for structures, and `≈♯ ⊆♯`
  for the sheaf layer when stage 2 needs them.
- **Prototypes.** The research prototypes under `dev/resizing/*.agda` and
  `dev/resizing/L1/` keep the earlier names. They record what was checked at
  the time and are not ported.

## 10. Revision of 2026-10-06, fourth round: the sheaf existential is a HIT

The owner confirmed defining `∥ X ∥♯[ ℓ₀ ]` as its own HIT, with
constructors `∣_∣♯`, `squash♯` and `dense♯`, instead of `♯ ∥ X ∥₁`. The
evidence is in `sharp-usage-survey.md`:
- no surveyed site needs the existential to be `♯ ∥ X ∥₁`;
- general set-level `♯` would serve at most four eliminations, each with an
  in-model alternative;
- the V♯ ⊨ ZF prototype never used `♯`.

`Base.Sheaf` therefore drops `♯[_]`, `isSheaf♯`, `ext♯` and `isProp♯`
(about 40 lines). It keeps the rest:
- `rec♯` is structural recursion over three constructors;
- `isNull∥∥♯` is `dense♯`;
- `bind♯`, `map♯` and `∥∥♯→¬¬` are unchanged.

In `Base.InternalClassical`, `¬¬→∥∥♯` glues with `dense♯`.
`PositivityProbe` now uses the HIT form. The V♯ prototype already takes the
HIT existential in its `seteq` constructor. General `♯` returns only if a
concrete need appears.

## 11. Consolidated sign-off list (supersedes §2 to §5 and §7 to §10 where they differ)

1. **Chapter map and badges.**
   - Rewritten chapters, set to `human_reviewed: false`:
     - `Origin`: new Theorem 0; Theorem 2 deleted; old Theorems 3 and 4 become
       2 and 3; gains the charter core paragraph.
     - `Base.Prelude`: connectives renamed with new fixities, prose to follow.
     - `FOL.ZFStructure`: gains `hPropTruth`, `TruthView` and `Semantic`.
   - Unchanged and still reviewed: `Base.Impredicativity`, `FOL.Syntax`, and
     the old `Base.Classical` until the cutover.
   - `Base.Choice` is deleted, with the §6 housekeeping. The Outcrop docs are
     committed first.
   - New chapters, `false`: `Base.Sheaf`, `Base.InternalClassical` (takes
     chapter 3's place at the cutover) and `FOL.Hyperdoctrine`.
     `FOL.Substitution` is merged into `FOL.Hyperdoctrine` (owner decision):
     only the hyperdoctrine needs substitution.
2. **Order.** Prelude → Impredicativity → [Classical] → Sheaf →
   InternalClassical → Syntax → Hyperdoctrine → ZFStructure. Origin consumes
   InternalClassical, and ZFStructure consumes Hyperdoctrine. The gate counts
   modules, so every new chapter is covered.
3. **Base.Sheaf, no axioms.** The chapter runs in this order:
   - dense propositions (`isDense`);
   - null propositions: `isNull`, `hProp♯`, `⟨_⟩♯`, `stable→null`, the closure
     lemmas `nullΠ`, `null∧`, `null⇒`, `null⊤`, `null⊥`, `null¬`, then
     `glueHProp♯` and `sepHProp♯`;
   - sheaves: `isSheaf`, `glueSheaf`, `sepSheaf`, `isSheafΠ`;
   - null ⇔ sheaf for propositions;
   - the sheaf existential, a HIT (`∣_∣♯`, `squash♯`, `dense♯`), with
     `rec♯`, `bind♯`, `map♯` and `∥∥♯→¬¬`;
   - `Ω♯` and its connectives.
4. **Base.InternalClassical, parameter `Resizing` / `ΩResizing`.** Case
   distinction into sheaves (`caseSheaf`), the universe of sheaves `𝔅` and
   `isSheaf𝔅` via univalence, then `null→stable`, `stable↔null`, `¬¬→∥∥♯`,
   `excluded-middle`, `byCases` and `extract`, and Theorem 0
   (`internal-excluded-middle`, `internal-double-negation`).
5. **Substitutions** (first section of `FOL.Hyperdoctrine`). `Subst`,
   `_⟨_⟩ₜ`, `ids`, `_⨾_`, `wkₜ`, `wk`, `⇑`, `pair`, `wk-lift`, `pair-⨾` and
   `_⟪_⟫`.
   - The section opens with why: predicates have no environments, so terms
     enter by reindexing.
   - Tarski semantics still needs only renaming.
   - The opening of `FOL.Manipulation.Renaming` ("no substitution") is
     revised in stage 3.
6. **FOL.Hyperdoctrine.** The host connectives and quantifier syntax are
   hidden from the Prelude. The chapter contains:
   - `TruthValues`;
   - `Hyperdoctrine` with interpretation `⟦_⟧`, `sub-lemma`, `Definable`, the
     fibre algebra and `∀≡¬∃¬`;
   - `Morphism`, with exact and one-sided preservation, `∀-from-∃` and
     Tarski–Vaught;
   - the toy instance `TwoElement`.
7. **Notation.**
   - The four operator families of §9, all with `¬` 13, `∧ ∨` 12 and `⇒` 10.
   - Interface fields are unmarked and used qualified. The quantifiers are
     `∀[ φ ]` and `∃[ φ ]`, the atoms `∈` and `≈`, and a morphism acts by
     `act` / `act-*`.
   - `♯` marks the sheaf layer, `ᶜ` classes, and `𝔅` the sheaf universe. No
     `¬¬`-suffix names.
8. **Terminology.**
   - Base uses dense, null, sheaf, stable and sheaf existential.
   - FOL keeps hyperdoctrine, Beck–Chevalley and Frobenius, explained in
     logical terms.
   - The zh/ja renderings come from glossary research at the start of 1b.
9. **Prelude.** Batch 1 adds three cubical names, each used by both
   `Base.Sheaf` and `Base.InternalClassical`: `Π-contractDom`,
   `inhProp→isContr` and `∥_∥ₚ`. The connective rename is already in `src`
   (`65f38cab`).
10. **Library lemmas over hand-built paths** (owner instruction). Batch-1
    proofs use packaged cubical lemmas:
    - `Π-contractDom` replaces the hand-made `collapse` iso;
    - `isProp⊎` replaces `isPropDec′`;
    - `propBiimpl→Equiv` proves `null→isSheaf`;
    - `isEquiv→isEmbedding` and `isEmbedding→Inj` prove `sepSheaf`;
    - `equivΠCod` with an argument swap proves `isSheafΠ`;
    - `funExt⁻` gives `glueSheaf-β`, and `subst` gives `sepHProp♯`;
    - the Prelude's `∀[ x ∶ A ]` and cubical's `∥_∥ₚ` replace manual hProp
      pairs.
11. **Charter.** `docs/{en,zh,ja}/CHARTER.md` is revised in 1b, and its core
    paragraph goes into Origin (draft in the plan, §1.4).
12. **Deferred, not part of this sign-off.**
    - Whether HIT V is kept beside V♯ after the cutover.
    - General `♯`, reintroduced only on concrete need.
    - The prototypes keep their old names.
13. **Next steps.** One consolidated overlay check, then 1b: glossary research,
    trilingual prose following `craft-base-classical-choice.md`, and
    integration into `src`. After that comes 1c, the full gates, then review
    point B.


## Later decision (2026-10-07): tilde above sheaf-layer symbols

The user chose a combining tilde (U+0303) above the sheaf-layer logical symbols in place of the trailing `♯`: `∧̃ ∨̃ ⇒̃ ¬̃ ⊤̃ ⊥̃ ∀̃[ ] ∃̃[ ] ≈̃ ⊆̃`. `≈̃` needs no special treatment. Names keep the trailing `♯` (`V♯`, `Ω♯`, `Acc♯`, `rec♯`, `⟨_⟩♯`). The `♯` spellings of connectives above are historical.
