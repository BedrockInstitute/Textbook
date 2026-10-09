# Open problems and possible contributions (2026-10-08)

This note records where the literature is silent on the questions that the
resizing research raised, so that a later result can be placed precisely.
Sources:

- the literature survey `dev/resizing/literature/REPORT.md`;
- the probe studies `dev/resizing/predicative-probe/`,
  `dev/resizing/internal-resizing/` and `dev/resizing/tiered-design/`.

The labels are:

- **known**: in print, with a reference;
- **ours**: machine-checked in a probe of this repository;
- **open**: neither.

## 1. A ¬¬-sheaf model of set theory whose carrier is a sheafified HIT

**Statement.** The cumulative hierarchy `V♯` (`src/V/Hierarchy.lagda.md`) is the HIT of the HoTT book's `V` extended with `glue`/`sep` constructors for double-negation sheaves. Its equality is the identity type, and it satisfies classical ZF under `ΩResizing♯`.

**Literature (known).** Every published double-negation or Heyting-valued model of constructive set theory uses a carrier of *names*, where equality is a truth-valued relation:

- Gambino, APAL 137 (2006), with sets as hereditarily set-indexed functions;
- Aczel and Gambino, JSL 71 (2006), with setoid interpretations in logic-enriched type theory;
- van den Berg and Moerdijk, arXiv:0912.1242, with initial algebras in sheaves.

None takes a quotient or a HIT whose identity type is the model's equality.

**Ours.** `V♯` and its sheaf constructors are in the book. Probes show:

- `V♯` is locally small (`predicative-probe/LocallySmall`);
- presentations are equivalent to Ω¬¬-resizing (`predicative-probe/PresentationNeedsResizing`, `internal-resizing/SharpPresentation`);
- mere presentations are free (`tiered-design/MerePresentation`);
- `V♯ ⊨ T₀` holds with no assumption (`tiered-design/V0Model`).

**What would be new.** A write-up of `V♯` as a type-theoretic ¬¬-sheaf model, together with its tiered axiom table:

| Tier | Assumption | Axioms |
| --- | --- | --- |
| T₀ | none | without Union |
| T₁ᵃ | Ω¬¬-resizing | adds Union and Power |
| T₁ᵇ | NR | adds full Separation |
| T₂ | `ΩResizing♯` | ZF |

## 2. Is Union for `V♯` provable in T₀, and does it imply Ω¬¬-resizing?

**Status: not pursued.** The owner decided on 2026-10-08 that this precise analysis does not serve the textbook presentation. The probes stay as research evidence; nothing from them enters the book.

**Machine-checked** (`dev/resizing/union-probe/`, no assumption):

- For `V♯`, Union is equivalent to `JP`, where every small family `f : X → V♯` has a sheaf-mere *joint* presentation, and to `BP`, where every small family is sheaf-merely bounded by one set.
- `isEssSmall Ω₀ → JP`, through canonical presentations.
- Sheaf choice over small index types gives `AC♯ → JP`; `AC♯` already implies the double-negation shift.
- `isEssSmall Ω₀` is equivalent to "`{∅,{∅}}` (equivalently every set) has a *monic* presentation by a small *sheaf* set". A small sheaf set with two distinct points makes Ω₀ a retract of a small type.
- Many unions exist in T₀: bounded families, sets of subsets of a fixed set, transitive sets, sets indexed by a proposition or by two points.

So Union is a collection or choice principle on plain index types. Ω¬¬-resizing is the existence of sheaf index types.

**Open.**

- Does `JP` imply `isEssSmall Ω₀`? The conjecture is no. A separating model would need univalent HITs together with type-theoretic choice, perhaps a setoid- or Aczel-style interpretation.
- Is `JP` provable in T₀? The conjecture is no, with Swan's cubical-set models under Brouwer's principle as candidates.

**Literature.** This matches Swan (HoTTEST 2019): "fullness follows from AC(E)" and "from propositional resizing". Gylterud's `V⁰` gets Union from set quotients, which give canonical monic small presentations. `V♯` would need their ¬¬-closure, which is a sheafification and is big unless Ω₀ is small.

**What would be new.** Either a proof that Union is unprovable in T₀, or a model of T₀ + Union in which Ω¬¬ is not small.

## 3. Strong Collection in type-theoretic set models

**Statement.** Whether the HoTT book's `V` satisfies Strong Collection or Subset Collection is an explicit open problem:

- the HoTT book, the remark after Corollary 10.5.9: "it seems unlikely";
- de Jong, Kraus, Nordvall Forsberg and Xu, LICS 2023, conclusion.

Gambino's names model has Strong Collection only because its metatheory CZF⁻ has it. In a type-theoretic metatheory with truncated existentials, the same proof needs a double-negation shift (`∃₀ = ¬¬Σ` commuting with `Π`), which Cubical Agda does not prove.

**Ours.** The tiered design conjectures that Δ₀-Collection holds in T₀ by the mere-presentation argument, and that Strong Collection does not. Neither is probed.

**What would be new.**

- A machine-checked Δ₀-Collection for `V♯` or for the name hierarchy `V₀`.
- A separation result showing that Strong Collection fails in some model of the type theory.

## 4. A type-theoretic model of a classical KP-like theory without resizing

**Statement.** Classical KPω is known to reduce to predicative type theory only through an *interpretation*:

- Avigad, JSL 65 (2000), Theorem 5.15: KPω is interpretable in IKPω^int;
- IKPω^int is contained in CZF;
- CZF is interpretable in Martin-Löf type theory.

No type-theoretic *model* of a classical KP-like theory is known.

**Ours.** `tiered-design/TreeL` builds the following with no assumption:

- the name hierarchy `V₀`, a W-type;
- `Ω₀`-valued satisfaction;
- the definable power set `𝒟₀`;
- stages `L₀` along well-founded notations;
- the class `isL₀`;
- Δ₀ absoluteness.

The claim that `𝒮ᵥ ↾ isL₀ ⊨ T₀ + Union + Δ₀-Replacement`, with bounded excluded middle, is argued but not machine-checked.

**What would be new.** A machine-checked predicative constructible universe satisfying a KP-like theory with bounded excluded middle. It would come with the lifting theorem `isL₀ ≡ isL` under Ω¬¬-resizing, connecting it to the book's `L ⊨ ZFC`.

## 5. The precise place of the book's assumption in the literature

**Statement.** Four notions appear to describe the same datum. Nobody has proved them equivalent:

- set-presentability of the double-negation formal topology (Gambino 2006, Definition 2.20 and Theorem 4.3);
- (DNSP), "the double-negation local operator is set-presentable" (Aczel and Gambino 2006, Theorem 5.17);
- accessibility of ¬¬-nullification (Rijke, Shulman and Spitters, LMCS 2020, Definition 2.21 and Example 2.28);
- Ω¬¬-resizing `isEssSmall Ω₀` (de Jong and Escardó, LMCS 2023, Definition 2.4(iii)), and with null resizing, the book's `ΩResizing♯`.

**Ours.**

- `ΩResizing♯ ⟺ NR × isEssSmall Ω₀` (`internal-resizing/SharpResizing`).
- `isEssSmall Ω₀ ⟺` every set has a small type of members (`internal-resizing/SharpPresentation`, `predicative-probe/PresentationNeedsResizing`).
- "the sheafified Bool is small" `⟺ isEssSmall Ω₀` (`internal-resizing/BoolSheaf`).

**What would be new.** Statements and proofs of these equivalences in one type theory. They would place `ΩResizing♯` exactly as "the ¬¬-topology is set-presentable, plus resizing of null propositions".

## 6. The proof-theoretic strength of Cubical Agda as used

**Statement.** The conditional impossibility of resizing-free ZF (`predicative-probe/REPORT.md`) rests on hypothesis (H): Z₂ proves the consistency of the metatheory. Published ordinal analyses cover fragments only:

- Martin-Löf type theory with universes and W-types (Setzer 1998);
- the Mahlo universe (Rathjen, Griffor and Palmgren 1998; Setzer 2000).

For univalence with HITs, the nLab records that the cubical model can be carried out in CZF + REA with a sequence of universes. No analysis covers the features the book uses: `--guardedness`, induction-recursion and general HITs.

**What would be new.** This is outside the project's scope. It is recorded because it is the single hypothesis behind the claim that no resizing-free route to ZF exists.

## References

- The full reference list with URLs and DOIs is in `dev/resizing/literature/REPORT.md` §4.
- The probe commands and exit codes are in each probe directory's `REPORT.md` and `logs/`.

## 7. Open relations in the map of resizing principles

The formalized map lives in `Base.Resizing` and `Base.InternalClassical`. Every implication and equivalence in it is proved. These relations remain:
- open ones, marked "?" on the community page;
- ones believed unprovable from known models, marked "✗".

The assessments are the project's own judgement (2026-10-09), not literature results. The confidence is in the stated assessment.

**Literature.** de Jong and Escardó, *On Small Types in Univalent Foundations*, LMCS 19:2 (2023), https://arxiv.org/abs/2111.00482:
- Prop. 2.5: Ω-resizing implies propositional resizing, and propositional resizing in both directions gives only that Ω_𝒰 is 𝒱⁺-small.
- Prop. 2.7: excluded middle gives Ω-resizing, and weak excluded middle gives Ω¬¬-resizing.

No independence result was found.

### Open

| Id | Question | Assessment | Confidence | Reason | What would settle it |
| --- | --- | --- | --- | --- | --- |
| Q1 | `PropResizing ⟹ ΩResizing` | not provable | 75% | Pointwise resizing does not produce a small type representing the whole universe of propositions; that is impredicativity proper. The literature reaches smallness only one universe up. | A model of propositional resizing whose Ω is not small, for instance one with an impredicative Prop, after checking its universe levels. |
| Q2 | `StableResizing ⟹ Ω♯Resizing`, `NullResizing ⟹ Ω♯Resizing` | not provable | 70% | Same shape as Q1: `Ω♯Resizing` is the smallness of `Bool♯`, which pointwise resizing does not touch. | A model of null or stable resizing in which Ω¬¬ is not small. |
| Q3 | `WLEM ⟹ NullResizing`, equivalently `WLEM ⟹ Ω♯⁺Resizing` | not provable | 65% | WLEM decides only propositions that are already stable; `NullResizing` asks that null propositions one level up be stable. No small premise connecting them was found. | A model of WLEM with a null, unstable proposition one level up. Topos models resize, so the model must be predicative. |
| Q4 | `Ω⁺♯Resizing ⟹ Ω♯⁺Resizing`, equivalently `Ω⁺♯Resizing ⟹ LEM♯⁺` | not provable | 65% | WLEM implies `Ω⁺♯Resizing`, so Q4 implies Q3; the confidence cannot exceed Q3's. | The same countermodel as Q3. |
| Q5 | `WLEM ⟹ PropResizing / ΩResizing / Ω⁺Resizing` | not provable | 70% | WLEM says nothing about unstable propositions. Topos models resize, so no counterexample lives there. | A predicative model of WLEM in which propositional resizing fails. |

Q3 to Q5 have lower confidence for a shared reason: proving unprovability needs a predicative model of WLEM in which resizing fails, and none is known to us. A direct derivation, especially for Q3, is not ruled out.

Q3 and Q4 together are the most valuable question. If Q4 held, the book's assumption would be exactly de Jong and Escardó's Ω¬¬-resizing one level down. The expected outcome is that the two differ strictly.

### Believed unprovable from known models

| Id | Claim | Assessment | Confidence | Reason | Reservation |
| --- | --- | --- | --- | --- | --- |
| Q6 | `Ω⁺Resizing ⇏ WLEM`, so the book's assumption implies neither WLEM nor LEM | holds | 85% | In the sheaf topos on the real line the subobject classifier is small and De Morgan's law fails. | Transfer to Cubical Agda needs a cubical sheaf model with the book's HITs and guardedness; not checked item by item. |
| Q7 | `NullResizing`, `Ω♯Resizing` and the like imply neither LEM nor WLEM | holds | 85% | Follows from Q6: these principles are weaker than `Ω⁺Resizing`. | As for Q6. |

**Owner decision (2026-10-09).** Record only; not pursued now. None of these enters the book's text, which states only formalized results.
