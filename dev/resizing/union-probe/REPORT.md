# Union for V♯ and Ω¬¬-resizing (open problem 2)

Research probe (Opus 5.5), 2026-10-08. Saved by the coordinator from the agent's hand-back; the coordinator re-ran `UnionJP.agda` (exit 0).

## 1. Verdict

I could not prove that Union implies `isEssSmall Ω₀`. I also could not refute it. What I did settle, with machine-checked proofs and no assumption, is what Union is equivalent to and where the gap to resizing lies.

- **Union is a collection principle, not a size principle.** For `V♯`, the following three statements are equivalent:
  - `Union` (the book's `hasUnion` field for `𝒮ᵥ`);
  - `JP`: every small family `f : X → V♯` with `X : Type ℓ` has a sheaf-mere joint presentation, `∥ ((i : X) → Presentation (f i)) ∥♯[ ℓ ]`;
  - `BP`: every small family of sets is sheaf-merely bounded by a single set.
- **Two sufficient conditions, both checked:**
  - `isEssSmall Ω₀ → JP`, through canonical presentations;
  - `AC♯ → JP`, where `AC♯` is sheaf choice over small index types.
- **AC♯ is strong.** It already implies the double-negation shift over its index type.
- **The exact gap, checked:** `isEssSmall Ω₀` is equivalent to "`{∅,{∅}}` (equivalently every set) has a monic presentation whose index is a small sheaf set". Union only requires plain small index types. `{∅,{∅}}` already has a monic plain presentation, by `⊤* ⊎ ⊤*`, with no assumption. So what resizing adds over Union is exactly that index types can be chosen to be sheaves.
- **Many cases of Union hold in T₀.** Every bounded family, every set of subsets of a fixed set, every transitive set, every subset of a set that has a union, every set of members of `{∅,{∅}}`, and every set indexed by a proposition or by a two-element type has a union with no assumption. In particular, no coding of Ω₀ through members of `{∅,{∅}}` can force resizing from Union.

Conjecture (not proved): Union does not imply `isEssSmall Ω₀`, and Union is also unprovable in T₀. If both hold, `isEssSmall Ω₀ ⟹ Union` is strict, and the tier table needs a separate collection tier, "T₀ + JP", between T₀ and T₁ᵃ. So the hoped-for characterization "Union ⟺ presentations ⟺ Ω¬¬ small" is not what the evidence supports. The correct form is "Union ⟺ joint plain presentations", and "Ω¬¬ small ⟺ monic sheaf presentations".

## 2. The implication Union → isEssSmall Ω₀

**Reduction (checked).** "Has a union" is a proposition whose realizer is unique. A sheaf-mere realizer therefore extracts (`fromMere`, which uses `Extract.extract♯` and `isSheafV♯`). Because `isEssSmall Ω₀` is null (`BoolSheaf.nullEssSmallΩ₀`), any proof of the implication may assume:

- that `a = sett X f`;
- that each set in finitely many named sets is literally presented.

So the implication reduces to `JP → isEssSmall Ω₀`.

**Why plain presentations carry no size information.**

- **Small indices can reach Ω₀.** `two = sett (⊤* ⊎ ⊤*) [∅, one]` has a two-element index type, yet `Mem two ≃ Ω₀` (`PresentationNeedsResizing`). A small index type can ¬¬-surject onto a type equivalent to Ω₀. A presentation only says that every member is ¬¬-hit, and ¬¬-hitting cannot be upgraded to hitting.
- **Joint presentations add no size information.** `JP` gives small types `Y_i`, and all of them may be "Bool-like" in the same way.
- **The coding attempts all succeed in T₀:**
  - `unionWithinTwo`: every set of members of `two` has a union. These members are the sets `sub Q = {∅ | Q}` that code Ω₀.
  - `boundedUnion` and `unionOfSubsets`: any family of subsets of one presented set `b` has a union. A subfamily of `b`'s index, cut down by the small membership codes `∈-small`, presents each member with no choice.
  - So every attempt to code Ω₀ into a family that lies inside a fixed set meets a union that already exists.
- **The direct glue cases also succeed.**
  - `unionProp`: a family indexed by a small proposition `P` decides `P` under the dense `P ∨ ¬P`.
  - The one-level glue `glue P d h` with `h p = sett (Y p) …` has the index `Σ p. Y p`.

**What would force resizing (checked).** `twoPointSheaf→essSmallΩ₀`: if a small sheaf set `Y` has two distinct points `y₀ ≢ y₁`, then Ω₀ is a retract of `Y` and hence essentially small.

- The section is `Q ↦ glueSheaf (Q ∨ ¬Q) (y₁ | y₀)`.
- The retraction is `y ↦ (y ≡ y₁)`, which is null by `sepSheaf`.
- `retractSmall` turns any retract of a small set into an essential smallness witness.
- This is the sheaf analogue of de Jong and Escardó's retract argument (LMCS 2023, Theorem 4.23 and the lemma before it).

`monicTwo→essSmallΩ₀` then shows that a sheaf-mere monic presentation of `two` by a small sheaf set yields `isEssSmall Ω₀`:

- `extract♯` produces the points over `∅` and over `one`;
- monicity makes the fibres propositions.

Conversely, `essSmallΩ₀→monic` gives every set the monic sheaf presentation `⟪ v ⟫`. So:

`isEssSmall Ω₀ ⟺ ∥ MonicSheafPres two ∥♯ ⟺ ∀ v. MonicSheafPres v`.

A proof of `JP → isEssSmall Ω₀` would therefore have to build a small sheaf set with two separated points out of choices of plain index types. JP gives no control over which index types are chosen, and the sheafification `Y♯` of a small type is big in general (`Bool♯ ≃ Ω₀`). I found no way to do this, and none of the specific families I tried gets close. This is a heuristic argument, not a proof of non-implication.

**Expected failure (checked).** `Fail-PiCommute` tries `JP X f = λ i → presented (f i)`. Agda rejects it with exactly the expected mismatch, `(i : X) → ∥ Presentation (f i) ∥♯[ ℓ ] !=< ∥ ((i : X) → Presentation (f i)) ∥♯[ ℓ ]`.

## 3. JP and its relations

**Definitions** (in `UnionJP.agda`):

- `Presentation v = Σ X ix. sett X ix ≡ v` (from `MerePresentation`);
- `JP = (X : Type ℓ) (f : X → V♯) → ∥ ((i : X) → Presentation (f i)) ∥♯[ ℓ ]`;
- `BP = (X : Type ℓ) (f : X → V♯) → ∥ Σ b. ∀ i z. z ∈ f i → z ∈ b ∥♯[ ℓ ]`;
- `AC♯ X = (A : X → Type (ℓ-suc ℓ)) → (∀ x → ∥ A x ∥♯[ ℓ ]) → ∥ ∀ x → A x ∥♯[ ℓ ]`;
- `DNS X = (B : X → hProp ℓ) → (∀ x → isDense (B x)) → isDense (∀[ x ] B x)`.

**Machine-checked relations, no assumption:**

| Result | Proof |
| --- | --- |
| `JP→Union` | union of a jointly presented family is `sett (Σ i. Y i) …` (`Joint`), then the reduction of §2 |
| `Union→BP` | the union bounds the family |
| `BP→JP` | a presented bound plus `∈-small` codes (`Bounded`); no choice |
| `Union→JP` | composite of the two above |
| `essSmallΩ₀→JP`, `essSmallΩ₀→Union` | canonical presentation `⟪ v ⟫` (`SharpPresentation`) |
| `AC♯→JP` | instance of `AC♯` at the family `Presentation ∘ f` |
| `AC♯-prop`, `AC♯-⊤`, `AC♯-⊥`, `AC♯-⊎`, `AC♯-Σ` | sheaf choice is free over small propositions and closed under the finite constructions |
| `JP-prop`, `unionByAC♯`, `unionProp`, `unionBool` | the corresponding unions in T₀ |
| `AC♯→DNS` | sheaf choice over `X` implies the double-negation shift over `X` |

Two points about these relations:

- **Union for a set equals Union for its family.** `famClass≡` shows `UnionClass (sett X f) ≡ FamClass X f`. So "every set has a union" and "every small family has a union" are the same statement.
- **JP sits strictly lower than generic sheaf choice, conjecturally.** JP is sheaf choice only for the specific families `Presentation ∘ f`. `AC♯` over `ℕ` contains `DNS` over `ℕ`. DNS over `ℕ` is not intuitionistically provable and fails in Kleene realizability; this is a classical fact cited from memory, not re-verified here. In realizability models over a classical metatheory, Ω¬¬ is plausibly small (in Eff it is `∇2`). So JP probably holds there while AC♯ fails. This is a conjecture, because I have not checked a univalent realizability model that interprets `V♯`.

**Relation to the literature.**

- **Swan's fullness and collection (cited from the HoTTEST 2019 slides).** Swan's slides say:
  - "Fullness follows from AC(E)";
  - "Fullness follows from propositional resizing";
  - collection principles are "used to show that the failure of the axiom of choice does not cause size issues".

  `JP` has exactly this shape for `V♯`: it follows from choice (`AC♯→JP`) and from resizing (`essSmallΩ₀→JP`). I therefore classify Union for `V♯` as a fullness/collection-type principle. Swan proves that type-theoretic Collection and Fullness, and variants such as `Coll_EK` and `Full(ℕ,2)_EK`, fail in cubical sets under Brouwer's principle, and are not provable in HoTT.
- **Gylterud (arXiv:1612.05468), §6 and §7, as summarized in `literature/REPORT.md` §29.**
  - In `V⁰`, and in the HoTT book's `V`, Union needs no choice. The union is the image of `Σ a. f a`, an image is a set quotient, and so every set has a canonical monic small presentation.
  - In `V♯` the canonical object is the ¬¬-closure of the image, which is a sheafification, and it is big unless Ω₀ is small. This is exactly the monic-sheaf-presentation characterization above.
  - Gylterud's "Collection Principle for a universe" (Def 7:3) is the extra principle that he needs for Strong Collection. `BP` is the one-level analogue for `V♯`.
- **Gambino (APAL 2006).**
  - The names model has Union because a name is its own presentation: a set-indexed function. `V♯` is the quotient that forgets the name, and `JP` is precisely the ability to recover names sheaf-locally, jointly for small families.
  - Set-presentability of the ¬¬-topology (Def 2.20, Thm 4.3), read for a one-point base as I understand it from the survey, asks for a small family of dense propositions that is weakly initial among dense propositions. That is a WISC-shaped statement. I see no implication between it and either `JP` or `isEssSmall Ω₀`. This is relevant to open problem 5, which treats it as possibly the same datum as Ω¬¬-resizing. Conjecture: it is a different, WISC-like principle.
- **REA.** REA plays no role here. Its job in CZF (making inductively defined classes sets) is done in type theory by the HIT itself.

## 4. Independence considerations (all conjectural)

The relations in §3 can be summarized as:

`isEssSmall Ω₀ ⟹ Union ⟺ JP ⟺ BP ⟸ AC♯(small) ⟹ DNS(small)`.

The only possible separations are:

- **(a)** Union without `isEssSmall Ω₀`;
- **(b)** neither, that is, Union unprovable in T₀.

The converse, "Ω₀ small but no Union", is impossible by `essSmallΩ₀→Union`.

**Models that cannot separate.**

- Any model built in a classical metatheory with Grothendieck universes validates propositional resizing, hence `isEssSmall Ω₀`, hence Union. This covers presheaf and sheaf models, type-theoretic model toposes (de Jong and Escardó cite Shulman, Prop. 11.3) and plausibly cubical assemblies with a predicative universe of assemblies.
- So Ω¬¬ being big requires a predicative or constructive metatheory.

**Candidate for (b), Union unprovable in T₀.**

- Swan's cubical-set models over a metatheory with Brouwer's principle. There, Collection and Fullness fail, and by de Jong and Escardó's account propositional resizing fails as well.
- A continuity argument in Swan's style against `JP` over `ℕ` (presentations of a family `ℕ → V♯` chosen continuously) is plausible. If it works, Union fails there, and by `essSmallΩ₀→Union` so does `isEssSmall Ω₀`. That would make "Union fails in T₀" a theorem of the tier table, but it would not separate Union from resizing.
- Swan also notes that unprovability in HoTT needs no Brouwer assumption, for proof-theoretic reasons.

**Candidate for (a), Union without `isEssSmall Ω₀`.**

- A choice-validating predicative interpretation: Aczel's interpretation or setoids over MLTT. Swan's slides say "Countable choice, WISC, fullness and collection hold in the Aczel interpretation" and "in setoids", without background assumptions.
- In a setoid-style model, `V♯` is a setoid of concrete trees with glue nodes, and a presentation can be read off each tree by recursion: `pres(glue P d h) = Σ p. pres(h p)`. Because propositional truncation is proof-irrelevant there, `JP` should hold.
- Ω¬¬ for the universe, however, is a big setoid, and a predicative metatheory should not prove it small.
- The obstacle is that such models do not interpret full univalence and the general HITs that Cubical Agda uses. A separating model would need a univalent model over MLTT with type-theoretic choice. I know of no construction that validates both the needed choice and the HITs, so (a) remains a conjecture.

**Assessment.** The machine-checked characterization shows the two principles live on different axes:

- Union: choice or collection of plain index types;
- `isEssSmall Ω₀`: existence of sheaf index types.

I conjecture they are independent over T₀ in the sense that (a) is consistent. I give this lower confidence than the conjecture that Union is unprovable in T₀, because a model for (a) must combine choice with univalent HITs.

## 5. References

- A. W. Swan, "Choice, collection and covering in cubical sets", HoTTEST talk, 6 Nov 2019. [Slides](https://www.math.uwo.ca/faculty/kapulkin/seminars/hottestfiles/Swan-2019-11-06-HoTTEST.pdf); text extracted and read. Quoted points: failures of AC(ℕ,2), Collection, Fullness and `Coll_EK` in cubical sets under Brouwer's principle; "Fullness follows from AC(E)" and "from propositional resizing"; Aczel and setoid interpretations validate them.
- T. de Jong and M. H. Escardó, "On small types in univalent foundations", LMCS 19(2), 2023, [arXiv:2111.00482](https://arxiv.org/pdf/2111.00482); text extracted and read. Used: Ω¬¬-Resizing (Def 2.4(iii)), WEM implies it, Thm 4.23 with the Ω¬¬-retract lemma, and the remarks on Uemura's and Swan's models.
- T. Uemura, "Cubical assemblies, a univalent and impredicative universe and a failure of propositional resizing", TYPES 2018, LIPIcs 130. Cited through de Jong and Escardó only.
- H. R. Gylterud, "From multisets to sets in homotopy type theory", JSL 83 (2018), arXiv:1612.05468, §6 and §7. Through `dev/resizing/literature/REPORT.md`, not re-read.
- N. Gambino, "Heyting-valued interpretations for constructive set theory", APAL 137 (2006), Def 2.20, Prop 3.8, Thm 4.3. Through the survey.
- The double-negation shift: its non-derivability in HA and its failure in Kleene realizability are standard facts (Troelstra and van Dalen, *Constructivism in Mathematics*). Cited from memory, not re-verified.
- Prior probes: `predicative-probe/{LocallySmall, Extract, PresentationNeedsResizing}`, `internal-resizing/{SameLevel, BoolSheaf, SharpPresentation}`, `tiered-design/MerePresentation`.

## 6. Probes

Files (new, all under `/Users/alsg/Agentic/Bedrock/.worktrees/resizing/dev/resizing/union-probe/`):

- `UnionJP.agda`, 403 lines, `--cubical --safe --guardedness`, no postulates or holes;
- `Fail-PiCommute.agda`;
- `check.sh`;
- `logs/UnionJP.log`, `logs/Fail-PiCommute.log`, `logs/summary.txt`.

How the run was set up:

- **Sources.** `src` is a `git archive HEAD src` copy at commit `3e38e49a` (HEAD at run time, newer than the brief's `700b537e`), in `/private/tmp/claude-501/-Users-alsg-Agentic-Bedrock/e3e211ce-58c2-4580-aaf1-c074ce521f82/scratchpad/union/src`.
- **Prior probes.** The `.agda` files of `predicative-probe`, `internal-resizing` and `tiered-design` were copied to `…/scratchpad/union/prior/`, so no interface was written into `src/` or the old probe directories. The live `src/` (the other agent's modification of `Base/DoubleNegationSheaf.lagda.md`) was never read by the compiler.
- **Compiler.** `_build/outcrop-agda/bin/outcrop-agda`, `GHCRTS="-A64m -I0 -M8g"`, `timeout 900`, one process at a time. `check.sh` waits while two agda/outcrop-agda processes run.
- **Interfaces.** Cleared before the final run, then deleted from `union-probe/` afterwards. No git state was changed.

| Probe | Command (from `union-probe/`) | Exit | Time | Content |
| --- | --- | --- | --- | --- |
| `UnionJP` | `./check.sh UnionJP.agda` | 0 | 4 s (clean interfaces) | Union ⟺ JP ⟺ BP; `fromMere`, `famClass≡`; T₀ unions: `boundedUnion`, `unionOfSubsets`, `transitiveUnion`, `subsetUnion`, `unionTwo`, `unionWithinTwo`, `unionProp`, `unionBool`; `essSmallΩ₀→JP` / `→Union`; `AC♯→JP`; AC♯ closure lemmas; `AC♯→DNS`; `retractSmall`, `twoPointSheaf→essSmallΩ₀`, `monicTwo→essSmallΩ₀`, `essSmallΩ₀→monic` |
| `Fail-PiCommute` | `./check.sh Fail-PiCommute.agda` | 42 (expected) | 1 s | `[UnequalTerms] (i : X) → ∥ Presentation (f i) ∥♯[ ℓ ] !=< ∥ ((i : X) → Presentation (f i)) ∥♯[ ℓ ]` at line 15 |

**Status of claims.**

- Machine-checked: everything listed in the `UnionJP` row.
- Cited: the Swan, de Jong–Escardó, Gylterud and Gambino statements, and the DNS facts.
- Conjectured: that Union is unprovable in T₀, that Union does not imply `isEssSmall Ω₀`, that JP is strictly weaker than AC♯, and that set-presentability is a WISC-type principle distinct from Ω¬¬-resizing.

I did not write a `REPORT.md`; this message is the report. If you want the result in `open-problems.md`, I suggest:

- restating open problem 2 as "is JP (equivalently Union) provable in T₀, and does it imply `isEssSmall Ω₀`?";
- recording the characterization `isEssSmall Ω₀ ⟺ monic sheaf presentation of {∅,{∅}}`.
