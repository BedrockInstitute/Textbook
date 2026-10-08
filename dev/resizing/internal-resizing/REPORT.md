# Can resizing be found inside the sheaf logic, as excluded middle was?

This is a research probe from 2026-10-08 on branch `research/resizing`. It was read-only outside this directory.

- **Machine-checked.** Every Agda claim below was typechecked with the pinned compiler (`--cubical --safe --guardedness`, no postulates, no holes; section 7).
- **Cited.** These claims rest on the literature in section 6.
- **Conjecture or argued.** These are the author's own assessment and are not established here.

The prior study `dev/resizing/predicative-probe/REPORT.md` is assumed, and its probes `LocallySmall` and `Extract` are reused.

The text was written by a Fable 5.1 research agent. The coordinator saved it, because the agent could not write files. The coordinator re-ran the probes against `src/` at `190cb55d`: the seven passing probes exit 0, and `Fail-GlueBig` and `Fail-IEM` exit 42 as expected.

## 1. Verdict

**No, and the failure is precise.** Inside the ¬¬-sheaf logic, "internal resizing" is not weaker than external resizing. Take the sheaf-existential statement "every truth value `P : Ω♯ ℓ` is equivalent to some small stable proposition `Q : Ω₀`". It extracts to an honest `Σ`, because `Ω₀` is a sheaf and the witness is unique.

Machine-checked (`InternalResizing.agda`): with no assumption, the following four statements are equivalent.

- `IEM`: internal excluded middle at level ℓ+1, `∥ P ⊎ ¬ P ∥♯[ ℓ ]` for every `P : hProp (ℓ-suc ℓ)` (the book's `internal-excluded-middle`).
- `NS`: every null (ℓ+1)-proposition is ¬¬-stable (the book's `Classical.null→stable`).
- `IR`: internal resizing, `∀ P : Ω♯ ℓ. ∃♯ Q : Ω₀. P ↔ Q`.
- `NR`: null resizing; every null (ℓ+1)-proposition has an ℓ-sized copy.

So internal excluded middle at ℓ+1 does yield internal resizing, exactly as the classical argument "every proposition is ⊤ or ⊥" suggests. But internal excluded middle at ℓ+1 *is* null resizing, so nothing is found for free.

At a single level everything is free (`SameLevel.agda`):

- a null ℓ-proposition is stable;
- every ℓ-proposition is decided in the ℓ-sheaf existential;
- the sheaf existential of an ℓ-type is its double negation.

The book's `Classical` module needs `Resizing` only because its proposition lives one level above the topology. That shift is forced by the HIT `V♯` (section 2).

The positive result is a weakening of the assumption, machine-checked end to end (`SharpModel.agda`): the book's `isZFModel` for the book's structure `𝒮ᵥ` follows from

```
ΩResizing♯ ℓ  :=  Σ[ Ω ∶ Type ℓ ] (Ω♯ ℓ ≃ Ω)
```

which says that the sheaf truth-value object is small.

- `ΩResizing (ℓ-suc ℓ) ℓ` implies it.
- It is equivalent to the conjunction of `NR` and Ω¬¬-resizing at ℓ (`isEssSmall Ω₀`).
- The two components are spent in different places:
  - Ω¬¬-resizing alone gives presentations, pairing, union, successor, ω and the power set;
  - null resizing is consumed only by Separation for formulas with unbounded quantifiers, and by internal excluded middle at ℓ+1.

This is consistent with the prior conditional impossibility: under (H), `isEssSmall Ω₀` is not provable, since it already yields power set, union and Δ₀-separation (section 4).

## 2. Level analysis of internal excluded middle

Definitions, from `Base.DoubleNegationSheaf`:

- `isNull ℓ₀ Q` tests `Q` against dense propositions at level ℓ₀ only.
- `hProp♯ ℓ₀ ℓ` are the ℓ₀-null propositions at level `ℓ-max ℓ₀ ℓ`.
- `Ω₀ = hProp♯ ℓ ℓ` is the same-level version, and `Ω♯ ℓ = hProp♯ ℓ (ℓ-suc ℓ)` sits one level up.
- The constructor `dense♯` of `∥_∥♯[ ℓ₀ ]` glues only along `hProp ℓ₀`.

**Same level (machine-checked, `SameLevel.agda`).**

- For `A : hProp ℓ` null for level ℓ, stability is immediate: test nullness on `A` itself, which is dense by `¬¬A`.
- Likewise `¬¬ ∥X∥ → ∥X∥♯[ℓ]` for `X : Type ℓ`, by gluing along the dense `∥X∥ₚ`. Hence `∥ X ∥♯[ ℓ ] ≃ ¬¬ ∥ X ∥` (`∥∥♯≃¬¬`).
- Excluded middle `∥ Q ⊎ ¬Q ∥♯[ ℓ ]` holds for every `Q : hProp ℓ`, by gluing along the dense `decProp Q`.
- Definite description into a sheaf is `Extract.extract♯`.

Every lemma of `Classical` is therefore axiom-free when ℓ₁ = ℓ₀. The book's `Ωr` enters only through the level shift.

**Why the shift is forced (machine-checked failures).**

- **`Fail-ForallSmall`.** Membership and equality of `V♯` are `Ω₀`-valued (`LocallySmall`). But `∀̃[ x ∶ V♯ ] F x` with `F : V♯ → Ω₀` is rejected, because a Π over `V♯ : Type (ℓ-suc ℓ)` is large. Truth values of unbounded formulas must therefore be at ℓ+1, that is, in `Ω♯ ℓ`.
- **`Fail-GlueBig`.** A hierarchy `V' : Type (ℓ-suc ℓ)` with `glue : (P : hProp (ℓ-suc ℓ)) → …` is rejected, because the constructor does not fit the data type's sort. The topology of `V♯` cannot be raised to the level of its truth values.
- **`Fail-NullStable` and `Fail-IEM`.** The one-level proofs of `null→stable` and of excluded middle, applied at ℓ+1, fail exactly at the level.

So the carrier `V♯ : Type (ℓ-suc ℓ)` fixes the topology at ℓ (predicativity of the HIT), while unbounded quantification fixes the truth values at ℓ+1 (predicativity of Π). The one-level gap between them is where `Ωr` is spent. Raising everything by one level would reproduce the same gap one level up.

## 3. Candidate internal statements and their status

**(R1) Internal null resizing**, `IR = ∀ P : Ω♯ ℓ. ∥ Σ Q : Ω₀. P ↔ Q ∥♯[ ℓ ]`. Machine-checked:

- `IR` is a null proposition (`nullIR`).
- `IEM → IR`, by mapping ⊤₀/⊥₀ over the decision.
- `IR → NR`, by `extract♯` applied to the sheaf `Ω₀` with the null-valued predicate `Same P Q = (P ⇒ Q) ∧ (Q ⇒ P)` and its unique witness.
- `NR → NS` is the book's own proof, which resizes only the null proposition.
- `NS → IEM`, because `∥ P ⊎ ¬P ∥♯[ ℓ ]` is null and ¬¬-true.
- The book's form `IEM♯` for `Ω♯ ℓ` is likewise equivalent (`IEM→IEM♯`, `IEM♯→NS`).

Hence (R1) holds trivially for ℓ-propositions relative to the ℓ-topology, by `excluded-middle₀`. For (ℓ+1)-propositions it holds if and only if `NR`. Under `NR`, `Ω♯ ℓ ≃ Ω₀` (`Ω♯≃Ω₀`), so the sheaf classifier is the stable classifier.

Whether (R1) is provable without assumption is a **conjecture** (it is not). Two things support it: the two failed direct attempts, and the fact that a null (ℓ+1)-proposition is tested only against ℓ-dense propositions, so its level-(ℓ+1) content is invisible to the topology (section 4).

**(R2) "Ω¬¬ is the sheafified Bool."**

- `BoolSheaf.agda` defines the sheafification `Sh♯ X` of a set as a HIT with the `glue/glue-β/sep/trunc` constructors of `V♯`. With no assumption, it proves `Bool♯ ≃ Ω₀`, where `Bool♯ = Sh♯ Bool`.
- This is the type-theoretic form of "in a Boolean topos Ω ≅ 1+1" (**cited**: Rijke–Shulman–Spitters, Example 3.41: the logic of the subtopos `Sh¬¬` is Boolean).
- But `Sh♯ Bool : Type (ℓ-suc ℓ)`: the `glue` constructor quantifies over `hProp ℓ`, so sheafification raises the level even for `Bool`.
- In the vocabulary of RSS (**cited**: Definition 2.21 and Example 2.28), the ¬¬-sheafification is nullification at the family of all dense propositions. That family is indexed by `Σ P : hProp ℓ, ¬¬P : Type (ℓ-suc ℓ)`, not by a type in `Type ℓ`. RSS note that "if propositional resizing holds, then it is the nullification at 2 together with all propositions P such that ¬¬P holds, and hence accessible".
- So "`Bool♯` is small" is a resizing principle, equivalent to `isEssSmall Ω₀` (`essSmallBool♯→Ω₀`, `essSmallΩ₀→Bool♯`).

**(R3) Ω¬¬-resizing at ℓ**, `isEssSmall Ω₀ = Σ X : Type ℓ, X ≃ Ω₀` (**cited**: de Jong–Escardó, Definition 2.4(iii), `Ω¬¬-Resizing_{𝒰,𝒱}`). Machine-checked:

- It is a proposition (by univalence) and a *null* proposition (`nullEssSmallΩ₀`: glue the small copies along a dense `P` as a Π-type), so its `∃♯`-form is itself.
- Weak excluded middle at ℓ implies it (`WLEM→essSmallΩ₀`, `Ω₀ ≃ Lift Bool`; **cited**: de Jong–Escardó, Prop. 2.7(ii)).
- `Bool` itself is an ℓ-sheaf only under weak excluded middle (`isSheafBool→WLEM`).
- It is implied by `Ωr` (prior probe `Corollary`).
- It is equivalent to the book's `V.Presentation.small`: prior probe `PresentationNeedsResizing` for ⇒, and `SharpPresentation.small` for ⇐ (section 5).

Under (H) it is not provable (section 4).

**(R4) Sheaf-level resizing**, `ΩResizing♯ ℓ = Σ Ω : Type ℓ, Ω♯ ℓ ≃ Ω`. Machine-checked (`SharpResizing.agda`):

- `ΩResizing (ℓ-suc ℓ) ℓ → ΩResizing♯` (`Ωr→Ω♯r`, resizing the `isNull` component);
- `ΩResizing♯ → NR` (`CodedTruth` for null propositions);
- `ΩResizing♯ → isEssSmall Ω₀`;
- `NR → isEssSmall Ω₀ → ΩResizing♯`.

So `ΩResizing♯ ⟺ NR × isEssSmall Ω₀`.

On the question whether the sheafification is a sheaf for the dense propositions at the level needed to glue along `P ⊎ ¬P`:

- For `P : hProp (ℓ-suc ℓ)` the dense proposition `P ⊎ ¬P` lives at ℓ+1.
- No object in the development (`Ω₀`, `Ω♯ ℓ`, `V♯`, `Sh♯ X`, `∥_∥♯[ ℓ ]`) is a sheaf for (ℓ+1)-dense propositions; they are sheaves for the ℓ-topology only (`isSheaf ℓ`).
- `Fail-IEM` is this mismatch.

## 4. The decisive step: can internal resizing replace `Ωr`?

Where the book spends `Ωr`, read from `V.Presentation`, `V.Constructions`, `V.Model` and `Base.InternalClassical`:

| Use | What is resized | Needs |
| --- | --- | --- |
| `Classical.null→stable`, `excluded-middle`, `byCases` | null (ℓ+1)-propositions (`¬¬→∥∥♯` resizes `∥X∥ₚ`, but `NS` gives it directly) | `NR` |
| `Classical.extract`, `extract⟪⟫` | nothing (prior probe `Extract`; `SharpPresentation.extract⟪⟫`) | free |
| `Encoding.code` on `Eq a z`, on `⟪v⟫↪ m ∈ x` | null propositions, replaced by `LocallySmall` codes in `Ω₀` | `isEssSmall Ω₀` |
| `Presentation.settSmall`, `rsz (Fib c)` | the fibre of the characteristic map | `isEssSmall Ω₀` only (section 5) |
| `_∈ₛ_` | membership | free (`∈-small`) |
| `⋃`, `sucV`, `ω`, `𝒫V`, Replacement image | presentations and codes | `isEssSmall Ω₀` |
| `separate` for a formula `φ` | the truth value `(x ∷ []) ⊨ φ : Ω♯ ℓ` | `NR` |

The brief listed four possible failure points. The internal route fails as follows.

- **Non-extractability: not the failure point.**
  - `IR → NR` extracts, because the target `Ω₀` is a sheaf and the witness is unique. The same holds for `isEssSmall Ω₀`, which is itself null.
  - Internal statements whose witnesses live in sheaves and are unique are external statements.
- **Target not a sheaf: not the failure point for (R1) and (R3).** It is the failure point for the naive idea of using `Bool` as truth values: `Bool` is a sheaf only under WLEM (`isSheafBool→WLEM`), and its sheafification `Bool♯` is `Ω₀`, which is large.
- **Level mismatch of the topology: yes.**
  - The ℓ-sheaf existential decides ℓ-propositions and nothing above.
  - Deciding an (ℓ+1)-proposition would glue along `P ⊎ ¬P : hProp (ℓ-suc ℓ)` (`Fail-IEM`).
  - `NR` is exactly the statement that this can be reduced to an ℓ-dense test.
- **HIT level: yes, and this is the root.** `V♯` cannot glue along `hProp (ℓ-suc ℓ)` (`Fail-GlueBig`), while its unbounded quantifiers force `Ω♯ ℓ` (`Fail-ForallSmall`).

Moreover, `NR` is not the whole of `Ωr` either.

- Even granting internal excluded middle at ℓ+1, presentations need `isEssSmall Ω₀`. This is a type-level smallness that `NR` (per-proposition smallness one level up) does not visibly provide.
- Whether `NR` implies `isEssSmall Ω₀`, or conversely, is open; the **conjecture** is that both fail.
- `Ωr` itself is stronger than both: it resizes non-stable propositions and makes `hProp ℓ` ℓ-small, which the sheaf logic never uses.
- That `ΩResizing♯ → ΩResizing (ℓ-suc ℓ) ℓ` fails is a **conjecture**, not established here. It should fail in a model where the ¬¬-subtopos has a small classifier but the ambient universe does not.

**Reconciliation with the prior impossibility.** Assume (H) and Con(Z₂), as in the prior report.

- `SharpConstructions` shows that `isEssSmall Ω₀` alone gives `∅`, pairing, union, infinity and the power set with their membership specifications, and Replacement. (`SharpModel` uses `NR` only in `separationZ`.)
- The prior probe `Separation0` gives separation by any `Ω₀`-valued predicate.
- **Argued**, not machine-checked: Δ₀-formulas are `Ω₀`-valued once presentations exist. Bounded quantifiers range over the small `⟪ v ⟫`, and atomic formulas are `Ω₀`-valued by `LocallySmall`.
- Hence `T + isEssSmall Ω₀` proves the theory S₀ of the prior report in the Ω♯-semantics, and by its Lemmas A and B, `isEssSmall Ω₀` is unprovable in `T` under (H).

This is the exact point at which an axiom-free internal route must fail. It is not excluded middle, which is free one level down. It is the smallness of the stable classifier, which the ℓ-topology cannot manufacture.

For `NR` alone the strength argument does not apply (no union, no power set), so its unprovability remains a **conjecture**. De Jong and Escardó mention "a weaker variation of propositional resizing for the ¬¬-stable propositions only" as definable, but do not treat it (**cited**, after Prop. 2.5).

## 5. Weaker positive results and the recommended assumption

**Claim (machine-checked, `SharpPresentation`).** `isEssSmall Ω₀` alone implies `small : (v : V♯) → isEssSmall (Mem v)`.

- The characteristic map `χ w a = code₀ (ix a ~ w .fst)` is coded through the `Ω₀`-valued bisimulation and the small copy `Ω' ≃ Ω₀`.
- Its fibre is null, since `Mem v` and `X → Ω'` are sheaves.
- The fibre is the double negation of the ℓ-type "some index `a` hits `c`", by the same-level fact `∥∥♯≃¬¬`.

Together with `PresentationNeedsResizing`, this gives `small ⟺ isEssSmall Ω₀`: Ω¬¬-resizing at ℓ is exactly "every set has a small type of members". Every construction of `V.Constructions` except `separate` goes through from `isEssSmall Ω₀` alone; the power set uses `∈-small` in place of `Encoding.code`. This answers the prior report's conjecture 2 in the affirmative for everything except full Separation.

**Claim (machine-checked, `SharpModel`).** The probe proves three statements:

- `V⊨ZF-split : isEssSmall Ω₀ → NR → isZFModel`;
- `V⊨ZF♯ : ΩResizing♯ → isZFModel`;
- `V⊨ZF-fromΩr : ΩResizing (ℓ-suc ℓ) ℓ → isZFModel`, through `Ωr→Ω♯r`.

The statement is the book's `FOL.ZFModel.isZFModel` for the book's `𝒮ᵥ`; only the parameter changes.

**What internal resizing buys.** Nothing beyond `NR`. A model statement with `∃♯` of codes would extract to the same `Σ`, so no genuinely weaker "internal model of ZF" arises this way. The real weakening is the replacement of `ΩResizing (ℓ-suc ℓ) ℓ` by `ΩResizing♯ ℓ`.

**Recommendation.**

- If the book wants the weakest natural assumption for `V♯ ⊨ ZF`, take `ΩResizing♯ ℓ = Σ[ Ω ∶ Type ℓ ] (Ω♯ ℓ ≃ Ω)`.
  - It has the same shape as the current `ΩResizing`, stated for the sheaf classifier, and the current assumption implies it.
  - Conceptually, it says that the ¬¬-subtopos is a Boolean topos with a small Ω ≅ 1+1 (`Bool♯ ≃ Ω₀`).
  - Its two faces are explicit: `NR` for the internal logic, and `isEssSmall Ω₀` for presentations. `Classical` can be re-parameterized by `NR`, and every use in `V` resizes a null proposition.
- If instead the book wants to keep a single familiar axiom, `ΩResizing (ℓ-suc ℓ) ℓ` loses nothing provable here and is simpler to explain.
- A migration would have to audit `src/L`.
  - The sampled consumers apply resizing to truth values that look null: `Classical.extract/byCases/null→stable`, `Encoding.code` on `PreTₚ`, `Definability.⊨ᵐ-small`, `Axioms/Power.rsz (isL v)` and `CardinalAbove.small`.
  - This was not verified for every site, and `CardinalAbove.small` is applied to a general `P`.
  - That audit is the one open engineering question for adopting `ΩResizing♯` book-wide.

**Relation to the literature (cited).**

- `isEssSmall Ω₀` is de Jong–Escardó's `Ω¬¬-Resizing_{ℓ,ℓ}`, and their Prop. 2.7(ii) is `WLEM→essSmallΩ₀`.
- Their Section 1 records that propositional resizing fails in Uemura's cubical assemblies (an impredicative universe without resizing). By Swan's unpublished results it also fails in certain presheaf models under Brouwerian principles in the metatheory. So none of `Ωr`, `ΩResizing♯` or `isEssSmall Ω₀` can be expected to be provable.
- `NR` is the per-proposition resizing of stable propositions across one level, the "weaker variation" they mention.
- Escardó's notes and `TypeTopology.UF.Size` give `propositional-resizing`, `Ω-Resizing` and `EM-gives-PR`, matching `LEM₁→NR` and `WLEM→essSmallΩ₀`.
- In RSS:
  - Corollary 3.12 and Definition 3.13 make the ℓ-sheafification a topological, hence lex, modality.
  - Definition 2.21 and Example 2.28 explain why it is not accessible without resizing, which is the level jump of `Sh♯`.
  - Example 3.41 is the Boolean logic the book recovers internally.
- The HoTT book §3.5 states propositional resizing, and §10.5 gives the resizing-free CZF model in the plain hierarchy, the predicative alternative the prior report already recorded.

## 6. References

- de Jong, T., Escardó, M. H. (2023). On small types in univalent foundations. LMCS 19(2). arXiv:2111.00482.
  - Definition 2.4 (Propositional-Resizing, Ω-Resizing, Ω¬¬-Resizing)
  - Proposition 2.5
  - Definition 2.6
  - Proposition 2.7 (EM ⇒ Ω-Resizing, WEM ⇒ Ω¬¬-Resizing)
  - Section 1 (Uemura, Swan)
  - Examples 4.25
- Escardó, M. H. Introduction to Univalent Foundations of Mathematics with Agda. arXiv:1911.00580, section "Propositional resizing, truncation and the powerset" (`propositional-resizing`, `EM-gives-PR`, `PR-gives-impredicativity⁺`).
- Escardó, M. H. et al. TypeTopology, `UF/Size.lagda` (`propositional-resizing`, `Ω-Resizing`, `EM-gives-PR`, `Ω-global-resizing-from-em-pe-fe`, `Ω-resizing-gives-propositional-resizing`).
- Rijke, E., Shulman, M., Spitters, B. (2020). Modalities in homotopy type theory. LMCS 16(1). arXiv:1706.07526.
  - Theorem 2.19 (nullification)
  - Definition 2.21 (accessible)
  - Example 2.28 (¬¬ and resizing)
  - Corollary 3.12
  - Definition 3.13 (topological)
  - Example 3.41 (Sh¬¬ is Boolean)
- Uemura, T. (2019). Cubical assemblies, a univalent and impredicative universe and a failure of propositional resizing. TYPES 2018 post-proceedings. arXiv:1803.06649.
- Swan, A. W. (2019). Choice, collection and covering in cubical sets. HoTTEST seminar talk, unpublished; cited through de Jong–Escardó [Swa19a, Swa19b].
- Univalent Foundations Program (2013). Homotopy Type Theory. §3.5 (propositional resizing), §10.5 (the cumulative hierarchy, CZF).
- Mac Lane, S., Moerdijk, I. (1992). Sheaves in Geometry and Logic. Chapter VI (the double negation topology; `Sh¬¬(E)` is Boolean).
- `dev/resizing/predicative-probe/REPORT.md` and its probes `LocallySmall`, `Extract`, `PresentationNeedsResizing`, `Corollary`, `Separation0`.

## 7. Probes

**Setup.**

- Directory: `dev/resizing/internal-resizing/`.
- Compiler: `_build/outcrop-agda/bin/outcrop-agda` (Agda 2.8.0, cubical 0.9).
- Flags: `--no-libraries --safe --cubical --guardedness --no-import-sorts -WnoUnsupportedIndexedMatch`, with `GHCRTS="-A64m -I0 -M8g"` and `timeout 900`.
- Wrapper: `check.sh`, which adds `-i ../predicative-probe` for `LocallySmall` and `Extract`. Set `PROBE_SRC` to the book's `src/` to check against the working tree.
- Interfaces are written to the ignored `_build/2.8.0/agda/dev/resizing/internal-resizing/`.
- One Agda process ran at a time.
- The final sequential run is in `logs/summary.txt`, with per-file logs in `logs/`.

| File | Content | Expected | Exit |
| --- | --- | --- | --- |
| `SameLevel.agda` | `null→stable₀`, `¬¬→∥∥♯₀`, `∥∥♯≃¬¬`, `excluded-middle₀`, `byCases₀`: `Classical` is free at one level | pass | 0 |
| `InternalResizing.agda` | `IEM`, `IEM♯`, `NS`, `IR`, `NR`; `nullIR`; the cycle `IEM→IR→NR→NS→IEM`, `IEM♯→NS`; `Ω♯≃Ω₀ : NR → Ω♯ ℓ ≃ Ω₀`; `LEM₁→NR` | pass | 0 |
| `BoolSheaf.agda` | HIT `Sh♯`, `rec`, `elimProp`, `isSheafSh♯`; `Bool♯≃Ω₀`; `isEssSmall`, `isPropIsEssSmall`; `nullEssSmallΩ₀`; `WLEM→essSmallΩ₀`; `isSheafBool→WLEM` | pass | 0 |
| `SharpResizing.agda` | `ΩResizing♯`; `Ωr→Ω♯r`; `Ω♯r→NR`; `Ω♯r→essSmallΩ₀`; `NR×essSmall→Ω♯r` | pass | 0 |
| `SharpPresentation.agda` | `V.Presentation` from `isEssSmall Ω₀` only: `small`, `⟪_⟫`, `extract⟪⟫` via `extract♯` | pass | 0 |
| `SharpConstructions.agda` | `V.Constructions` from `isEssSmall Ω₀`; `separate` takes `nr : NR`; `𝒫V` via `∈-small` codes | pass | 0 |
| `SharpModel.agda` | `V⊨ZF-split : isEssSmall Ω₀ → NR → isZFModel`; `V⊨ZF♯ : ΩResizing♯ → isZFModel`; `V⊨ZF-fromΩr` | pass | 0 |
| `Fail-NullStable.agda` | one-level `null→stable` proof at ℓ+1 | fail | 42 |
| `Fail-IEM.agda` | one-level excluded-middle proof at ℓ+1 | fail | 42 |
| `Fail-GlueBig.agda` | `V'` gluing along `hProp (ℓ-suc ℓ)` | fail | 42 |
| `Fail-ForallSmall.agda` | `∀` over `V♯` into `Ω₀` | fail | 42 |

Exact messages of the expected failures:

- `Fail-NullStable`: `[UnequalLevel] (ℓ-suc (ℓ-suc ℓ)) != ℓ-zero when checking that the expression A has type hProp ℓ`.
- `Fail-IEM`: `[UnequalLevel] ℓ-suc (ℓ-suc ℓ) != ℓ-zero when checking that the expression decProp P has type hProp ℓ`.
- `Fail-GlueBig`: `[ConstructorDoesNotFitInData] Constructor glue of inferred sort Type (ℓ-suc (ℓ-suc ℓ)) does not fit into data type of sort Type (ℓ-suc ℓ)`.
- `Fail-ForallSmall`: `[UnequalLevel] ℓ-suc (ℓ-suc ℓ) != ℓ-zero when checking that the expression ∀[∶]-syntax {A = V♯} λ x → F x .fst has type hProp (ℓ-max ℓ ℓ)`.

Commands, from this directory:

```sh
pgrep -x agda; pgrep -fl outcrop-agda          # none running
for f in SameLevel InternalResizing BoolSheaf SharpResizing SharpPresentation \
         SharpConstructions SharpModel Fail-NullStable Fail-IEM Fail-GlueBig Fail-ForallSmall; do
  ./check.sh $f.agda > logs/$f.log 2>&1; echo "$f exit=$?"
done
```
