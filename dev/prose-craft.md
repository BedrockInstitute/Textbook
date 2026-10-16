# The owner's prose-craft guide

This is the owner's prose-craft guide for the book, a living handbook like the
performance handbook (see `dev/README.md`). Read it before writing or revising
the book's exposition, include it in every prose-drafting brief, and extend it
whenever the owner's own revisions or rulings teach a new lesson. Where it
differs from an agent's habits, it takes precedence. The written rules in
`site/STYLE-i18n.md`, `site/STYLE-agda.md`, `site/GLOSSARY.md` and `AGENTS.md`
remain binding; a lesson that only restates one of them is cited here as
"already a rule" in one line.

## Corpus, provenance and citations

**Corpus.** The lessons are mined from the commit and blame records of every
chapter marked `human_reviewed: true` on `main`:

| Chapter | `main` path (lines) | Draft baseline | Review commit | Last `main` touch |
| --- | --- | --- | --- | --- |
| `Origin` | `src/Origin.lagda.md` (120) | `e76c8a22` | `22e5e983` (Sept 24) | `25dbf2c1` |
| `Base.Prelude` | `src/Base/Prelude.lagda.md` (2602) | `083bd3c4` | `22e5e983` | `fd5e6dee` |
| `Base.Impredicativity` | `src/Base/Impredicativity.lagda.md` (531) | `ebd81ab1` | `22e5e983` | `cc0d4a76` |
| `Base.Classical` | `src/Base/Classical.lagda.md` (491) | `ebd81ab1` | `22e5e983` | `cc0d4a76` |
| `Base.Choice` | `src/Base/Choice.lagda.md` (887) | `ebd81ab1` | `22e5e983` | `7b3c2a1e` |
| `FOL.Syntax` | `src/FOL/Syntax.lagda.md` (328) | `09f9a6ab` | `48997b85` (Sept 28) | `6b3b9445` |
| `FOL.ZFStructure` | `src/FOL/ZFStructure.lagda.md` (338) | `ebd81ab1` | `6b3b9445` (Sept 30) | `124fc8d4` |

: The seven reviewed chapters on `main` and the commits that bound their evidence

- `Origin` was created in `22e5e983` from `src/Milestones.lagda.md` (itself
  created in `0764f6a7` from `src/Landmarks.lagda.md`); `git log --follow` does
  not cross these steps. Its baseline `e76c8a22` is a Milestones commit.
- `ZFStructure`'s post-review commits `36548bc4` and `124fc8d4` are not covered
  by the review flag and are not used as evidence.
- On `research/resizing`, `Base.Classical` and `Base.Choice` were deleted at the
  W7 cutover and `Base.Impredicativity` was dissolved into `Base.Resizing`
  (`e1618ff9`). Their `main` texts remain the evidence.
- **Branch re-reviews.** The owner re-reviewed `Origin` on `research/resizing`
  (`8a8a3b68`, Oct 14) after the Oct 11 "Origin:" series; this history is mined
  and marked **[branch]**. The owner also re-reviewed `Base.Prelude` there after
  wave L1 (`aac41b8d`, `fe56bb56`, Oct 15); that revision is not yet mined.

**Provenance.** Every commit carries the same git identity, so authorship is
inferred from commit metadata, not proved:

- **Owner-dictated, agent-typed (July 16–20):** the `[L1.x]` commits, with
  `Co-Authored-By: Claude Fable 5`; many bodies quote an "Owner review/ruling/
  request/question". Almost none of their wording survives; their rulings
  survive as written rules.
- **Agent drafts (Sept 7–18):** for example `4944e740`, `19213e42`, `6bad8f36`,
  `0764f6a7`, `09f9a6ab`, `ebd81ab1`, `083bd3c4`; baselines are in the table.
- **Author polishing passes (Sept 20–30):** short, usually bodyless
  "Refine/Polish/Clarify/Tighten" commits (for example `46fa5b5c`, `054ca97b`,
  `f15b9c5b`, `3fa1a454`, `55e0d9a9`, `ccc39554`, `48997b85`, `7b3c2a1e`,
  `6b3b9445`) and chapter-local post-review passes (for example `a22ca5cd`,
  `0dec5cdf`, `01b20abd`, `25dbf2c1`). Whether each is the owner's own pass or
  an owner-directed agent pass cannot be established. Mechanical sweeps
  (`dfb45625`, `36548bc4`, `fd5e6dee`) are not evidence of preference.
- **[branch] Owner series (Oct 8–14):** `723a77e6` ("Owner decisions,
  2026-10-08"); the Oct 11 "Origin:" commits (`51a77362` to `933bcad8`),
  owner-directed by inference from the review note in
  `dev/resizing/stage3/TASKS.md`; and the owner review `8a8a3b68`.

**Evidence labels.** Strength lines separate **owner** evidence (a commit body or
contemporaneous note says the owner ruled, requested or reviewed it),
**author** evidence (an author pass changed or added it; owner by inference) and
**accepted** text (agent-drafted text that survived a review unchanged).
Accepted text shows tolerance, not preference.

**Citations.** `sha:Lnn` is line *nn* of `git show sha:<path>`, with the
chapter's path at that commit. "Classical L53" without a commit is line 53 of
the chapter on `main`. **[branch]** citations name a `research/resizing` commit
(for example `8a8a3b68:L30` for `src/Origin.lagda.md`).

---

## Do / Don't (distilled)

**Do**

1. Open the chapter with its question or distinction, then one plan sentence of
   verbs. Open every multi-part section with one sentence naming its parts by
   role (P30, P31).
2. Before a definition or lemma whose purpose is not obvious, ask the reader's
   concrete question and define the notion as its answer ("must `y` also be
   selected? A **transitive class** is one for which the answer is yes") (P17).
3. Describe the thing first and name it at the end ("… is called a **term**")
   (P18).
4. In a theorem or definitional chapter, label every declaration with its Agda
   name; let the label sentence read the signature ("For …, define …", `给定…`,
   `…に対し`); put the reason before the label (P5, P28).
5. Keep a declaration's fences together, with at most a typing sentence between
   constructor groups; discuss the design afterwards (P27).
6. Narrate a proof as a goal-directed walk: "Let … be given, and fix …", "Split
   on …", "so the goal becomes …", "Thus …" (§4).
7. Justify a design choice by what fails with the obvious alternative, in one
   or two sentences (P19).
8. Build a family of notions from named earlier ones and ask every member the
   same question (P29).
9. Account for every assumption: stage the constructive helpers in a private
   submodule and name the single use ("Excluded middle has only one remaining
   role"); state a shared assumption once, a differing one per statement (P20).
10. Say which equality or membership a sentence means, in concrete words, and
    collect the variants in one table once all exist (P25).
11. Draw a figure for each argument that moves data between types; put the
    paragraph naming its symbols and hypotheses first (P10, §3).
12. Use a short captioned table for parallel data (P10).
13. Give imported vocabulary, whose definition is invisible, its rules or
    defining equations as display math (P33).
14. Change the code when it serves the exposition: inline one-consumer helpers,
    prefer curated vocabulary, write explicit terms instead of explaining `_`,
    name a recurring subterm (P6).
15. Name things by what they are: `SetChoice→LEM`, `ParamFree`, hats for
    lifted variables (P7).
16. Say what a fact, theorem or recap item states, never only that it is a fact
    or a notion; introduce a library theorem once by content (P16).
17. When prose has to apologize for a definition, change the definition; when
    prose claims a relation, prove and export it (P11).
18. State the standard meaning first and the book's gloss second; say which
    direction of a general definition carries content (P32).
19. Fit the recap to the chapter's kind, with at most one next-chapter pointer;
    after a proof, reflect on the tempting shortcut where one exists (P34).

**Don't**

1. Write defensive, meta or rhetorical sentences ("Two warnings keep the
   picture honest", "a deliberate choice"); replace a disclaimer by its
   positive consequence or delete it (P1).
2. Narrate the text's progress, history or sources (P22).
3. Carry a mathematical idea by metaphor or calque (`有牙齿`, "wallet",
   "ladder", "trophy") (P2).
4. Point from the body to later chapters (P3, O1).
5. Narrate imports, or re-teach an Agda mechanism an earlier chapter taught
   (P4, P12, P24).
6. Use a defined term loosely or before its definition, or its zh/ja rendering
   in an everyday sense (P15).
7. Link more than the words denote, or paraphrase what a hover supplies (P23).
8. Define, split or attach results to the assumptions in a preface (P21).
9. Write vague paraphrases ("lower its universe level") or alternative notation
   where the plain form works (P7, P8).
10. Fill the opening or reading guide with interface mechanics (P31).
11. Break the written mechanics (already rules): complete `{.Agda}` spans; no
    stacked empty labels, "Optional" disclosures or hand-written `∎`;
    triangles, not padded squares; no caption periods; inline LaTeX only in
    `in the figure`/`图中的`/`図中の` paragraphs; no em dashes; `である体`.

---

## 1. Chapter architecture

### Frame

Already a rule (STYLE-agda §8.1): OPTIONS and `module`, the title-only group,
one project-import fence, Cubical imports in the body beside their use (Choice
L240–244, L469). Two variants occur: the Prelude has no project-import fence
(no prerequisite), and `Origin`'s re-exports are body code.

### Opening

The opening states the question, says what the chapter does, and links to what
the reader already has. Four shapes are reviewed:

- **The inherited question.** Classical L31–46 turns the previous chapter's two
  open problems into bullets ending with "?". ZFStructure L20: "The preceding
  chapter told us which claims about sets can be written, but not what would
  make one true. … A **structure** supplies those choices."
- **Concept, tension, example.** Impredicativity defines predicativity and its
  tension with set theory, ending with the chapter's job (L20); argues the
  method ("A predicative foundation can accommodate impredicative assumptions…
  The converse does not hold", L22); then gives a minimal instance of the
  problem (L36–38). The Prelude link comes only in the fourth paragraph (L50).
- **Contrast with the usual question.** Syntax `48997b85:L20`: "Usually we write
  a claim about sets and ask whether it holds. Here we first ask a different
  question…?", then "We start with…, then…, and finally…" (L30).
- **Role and plan.** Origin L16: "Origin joins the beginning of the book to its
  end: first a reason for the journey, then the results to which its proofs
  lead". Prelude L16–18: the frame (object theory, metatheory, host) and what
  the chapter offers.

The plan is one sentence of concrete verbs: `6b3b9445` replaced ZFStructure's
"specifies only the data needed to begin. It then considers what happens
when…" with "This chapter specifies the data of a structure, then constructs
its restriction…". Choice L21 states the distinction (`∥ B x ∥₁` versus
`∥ ((x : X) → B x) ∥₁`) and a three-verb plan in one paragraph.

### Section sequence

- **Theorem chapters** (Classical, Choice, Impredicativity): the notion, the main
  construction in a private fold, the headline theorem after its machinery,
  `## Recap`.
- **Definitional chapters** (Syntax, ZFStructure): one `##` section per notion,
  "need → name → Definition → remarks", with a lemma only where something is
  proved.
- **Vocabulary chapter** (Prelude): `##` sections of `###`/`####` units, each
  `##` opened by a plan sentence (P30), no statement labels.
- **Registry** (Origin): preface, numbered theorems with re-exports (already
  rules), no recap (O3). Its preface follows P20, P21 and P23.

### Motivation, statements, proofs, recap

- **Motivation precedes the label.** Classical L197–223 has three paragraphs
  before the fold; ZFStructure puts each of its four questions immediately
  before the definition or lemma it motivates (P17).
- **The statement comes before its code.** A label is followed by a
  signature-only fence (Classical L107–109; Syntax `data Term … where` alone,
  `48997b85:L73–75`), then `**Proof**` and the clauses. Tiny lemmas put the
  proof idea in the statement sentence (Choice L294 `~-refl`).
- **The main theorem comes last**, with a one-to-three-sentence proof and a local
  `where open M …` (Classical L367–391; Choice L731–747; Impredicativity L499–516).
- **The recap** depends on the chapter's kind (P34).

### References

- **Backward references are concrete:** "the two smallness questions left open
  in the preceding chapter" (Classical L32); "`t ∈̇ u` from the previous chapter"
  (ZFStructure L72); a link to a figure anchor,
  `[factorization through truncation shown in the Prelude](Base.Prelude.html#fig-truncation-rec)`
  (Choice L689).
- **Forward references inside the chapter** are fine ("The two panels below…",
  Classical L114; "the negation defined below", Syntax L113), as is an explicit
  `term-ref` to a later introduction (already a rule).
- **Forward references past the chapter**: see P3 and O1. Do not copy "The
  downward instance used later" (Classical L359).

## 2. Reusable markup and styles

| Construct | Minimal template (copied) | Use when |
| --- | --- | --- |
| Language group | `<!--en-->` … `<!--zh-->` … `<!--ja-->` … `<!--/-->` (Classical L20–29) | Every heading and paragraph; never around Agda |
| Statement label | `**Definition** (`LEM`{.Agda}) We write `LEM ℓ`{.Agda} for…` (L53); `Fact`, `Lemma`, `Construction`, `Corollary`; zh `定义/事实/引理/构造/推论`; ja `定義/事実/補題/構成/系` | Each declaration with exposition; encloses at least one fence |
| Label reading a signature | "For a universe level `ℓ`, a type `K : Type ℓ`, and a natural number `n : ℕ`, define the inductive type `Term K n : Type ℓ`." (Syntax L66) | Declarations with parameters (P28) |
| Named theorem | `**Theorem (Diaconescu)** (`SetChoice→LEM`{.Agda})`; zh and ja `**定理 (Diaconescu)**` (Choice L731) | A theorem with a common name |
| Numbered registry theorem | `**Theorem 1** The constructible universe … is a model of ZFC` (`8a8a3b68:L70`) | `Origin` only |
| Proof label | `**Proof** Split on `d`{.Agda}. If…` (Classical L304) | Must contain code after the label |
| Grouped construction | `**Construction** (`b₀`{.Agda} `b₁`{.Agda})` + one bullet per name (Choice L521–524) | Parallel definitions in one fence |
| Proof with bullets and fences | "It remains to construct the two maps." + one bullet and one fence per map (Impredicativity L463–492) | Parallel remaining parts of a Proof |
| Term introduction | `[set quotient]{.term-intro #set-quotient}` (Choice L233); `## [Propositional resizing]{.term-intro …}` (Impredicativity L58) | First formal use; never in a chapter `#` title (O5) |
| Bold run-in head | `**`isProp→isSet`{.Agda}: every proposition is an h-set.**` (Prelude L1127) | A vocabulary chapter's facts, instead of labels |
| Margin note | `<span class="prose-annotation-target">…</span><aside class="prose-annotation-note">This is the set-valued form…</aside>` (Choice L42) | A brief qualification or scope reason |
| Single-line code | a centered single-line display (the `div` class of RENDERER-RECIPES) holding one inline `code` element, for example `Type ℓ : Type (ℓ-suc ℓ)` (Prelude L74) | An Agda form outside the code stream |
| Display math | `$$\frac{a:A}{\mathsf{yes}\,a:\operatorname{Dec}(A)}\qquad…$$` (Prelude L2158) | Inside figures; rules and equations of imported vocabulary (P33) |
| Italic gloss or reading | "`inh` abbreviates *inhabited*" (Choice L98); *for every*, *if … then …* (Syntax) | A one-word gloss; the reading of a logical form |
| Bulleted questions | `- Propositional resizing: given…?` (Classical L34–35) | Inherited open questions |
| Prose table | rows + `: Each Boolean comparison outcome yields…` (Choice L647–651) | Parallel data; short cells, caption, no final period |
| Submodule fold | `<details open class="submodule-fold">` + one-line `private module X … where` (Classical L230–236) | Every helper module, two levels at most (already a rule) |
| Local open | `where open BooleanCodes` (Classical L391), `where open CodedTruth Ω e` (Impredicativity L516) | Helpers used only at the theorem |
| Figure | `<figure class="book-diagram …" id="fig-…" aria-describedby="fig-…-caption">…<figcaption id="fig-…-caption">…</figcaption></figure>` | See §3 |
| In-figure language groups | `<!--en--><h4>Separate existence at each point</h4><!--zh--><h4>逐点分别存在</h4>…` (Choice L772–778) | Text inside a figure |

The corpus uses no callouts and no preview directives in authored prose. "No
prose display math" holds only where definitions are visible; the Prelude uses
17 English display blocks for imported vocabulary (P33). ZFStructure uses
`**bold**` for a structural notion with no glossary entry.

## 3. Figures and diagrams

The visual grammar (role classes, blue paths with white endpoints, arrowheads
only for functions, triangles not squares, unframed `figure`, no fence after a
figure, caption without final period) is already a rule (STYLE-i18n). The
reviewed figures add:

- **They carry an argument**: a transport of data between types, usually with
  mirrored panels (`fig-lower-lem`, `fig-choice-gluing`); two titled panels with
  one-sentence notes for pointwise versus whole-universe data
  (`fig-resizing-comparison`); one figure and one paragraph per path operation
  (Prelude `fig-path-operations` to `fig-path-funext`).
- **The explanation paragraph comes first** and fixes the abbreviations: "In the
  figure, write $e$ for `quotientPath≃P`…" (Choice L385); "Fix `lem : LEM ℓ₁`,
  abbreviate the code type … by $B$" (Classical L396). zh and ja open with `图中的`
  and `図中の`.
- **Hypotheses are scoped before the figure**: "The illustrated `q` and `r`
  presuppose that `P` has a proof; the equivalence with `⟨ P ⟩` holds without
  this assumption" (Impredicativity L336; also Choice L385).
- **A new visual grammar gets a legend sentence**: "Each box represents a type,
  named at the top; the points inside represent its elements. Arrows between
  boxes are functions between those types" (Prelude L829).
- **An interactive figure gets one operating sentence** in the explanation
  paragraph ("Click it to unfold the path family into the second type space",
  Impredicativity L336); the caption states the takeaway.
- **Captions** state the takeaway in one or two clauses, often with a semicolon
  hinge ("`Lift` changes the universe…; `isProp→isSet` changes neither…",
  Prelude L1200), and never introduce the next topic. A draft's summary sentence
  can become a caption (`083bd3c4:L198` → `fig-pi-sigma`).
- **Sample values** may be named in the caption alone when they are not
  abbreviations of chapter notions (Syntax `fig-quantifier-context`,
  `48997b85:L183`, L219; one instance).
- **A figure replaces prose**: `7b5b8de6` cut three paragraphs on the fibre's
  inverse map to "The animation assumes that every fibre is contractible…".

## 4. Proof in natural language

Every fence has 1–5 nonempty lines (Classical
`[2,3,2,1,1,1,3,1,1,2,1,2,2,2,3,4,1,5,2]`; Choice median 3; Impredicativity at
most 3). Each fence gets one paragraph, or one statement plus one Proof. Proof
prose names the **goal after each case split** and each intermediate object
before using it.

**Excerpt A: lowerLEM (Classical L112–129).**

> **Proof** Let `lem : LEM (ℓ-suc ℓ)` be given, and fix `P : hProp ℓ`. *[context]*
> The hypothesis cannot decide `P` directly because it expects a proposition at
> level `ℓ-suc ℓ`. *[obstacle]* We therefore form the higher-level proposition
> whose underlying type is `Lift ⟨ P ⟩`; its propositionhood certificate is
> `isOfHLevelLift 1 ⟨ P ⟩isProp`. *[intermediate object]* … The two panels below
> show how to turn that decision into `Dec ⟨ P ⟩`. *[detail to the figure]* … The
> function `mapDec` assembles these conversions. *[the combinator the code applies]*

The draft used where-helpers `lifted` and `fromLifted` over three paragraphs
(`ebd81ab1:L115–143`); the author replaced them with `mapDec` and a figure.

**Excerpt B: staging Diaconescu (Choice L202–747).** Each stage has a sentence
of purpose: the question and its reversal (L202, "we construct a quotient from
the proposition without deciding it, and choice will supply the booleans whose
comparison gives the decision"); the scope (L217, the submodule fixes `P`); the
tools stated by content (L233); constructions with intent (`_~_`: "Thus `P`
controls whether the two different booleans are related"); verification lemmas
split by case group (L326, L340); the key equivalence and its figure; the family
to choose from, with role accounting ("This is the only application of choice
within the argument for `P`", L488); a scoped temporary supposition (L502, "no
global choice function has been assumed"); the decision as a table (L647–653);
leaving the truncation via the linked Prelude triangle (L689); the theorem in
two sentences (L731–733); the reflection (L751).

**Excerpt C: case narration (Classical L332, retrB).**

> Split on `b̂` and then on `d`, giving four cases. If `b̂ = lift true`, decoding
> returns `⊤`. A proof selects `lift true` again, so the equality is `refl`; a
> refutation is impossible because applying it to `tt*` produces an element of
> `⊥₀`. If `b̂ = lift false`… Thus encoding after decoding recovers the original
> code in every possible case.

An announcement with a count, per case "computation → reason the goal closes",
and a closing "Thus" that restates the lemma in words.

**Excerpt D: a construction posed as a question (Impredicativity L322, L450).**
"The code `c P` is a point of `Ω`. To obtain a proposition, ask whether it
equals the code of truth: `c ⊤ ≡ c P`. This path type lies at level `ℓ₂`. It is a
proposition because `e` transfers the h-set structure…" The Proof of
`codedTruthIso` names its strategy first ("both propositions, so their
propositionhood proves the two round-trip laws once the maps have been given"),
then "It remains to construct the two maps", one bullet and fence per map.

**Excerpt E: question, lemma, proof, converse (ZFStructure `6b3b9445:L287–322`).**
"Does equality of the dependent pairs themselves depend on the certificates in
their second components? Here we mean Agda's path equality, not the freely
chosen structure relation `≈ˢ`." The Proof gives the argument before the library
name ("Transport one certificate along the given path… The library lemma
`Σ≡Prop` carries out this construction"), and the converse takes one sentence.

## 5. Code–prose interleaving

- **One passage, one fence.** Each paragraph promises what the next fence
  delivers. Splits fall at meaning boundaries: signature | clauses, case group |
  case group, carrier fields | relations (ZFStructure L63–69/L79–83). The drafts
  split at mechanical ones (`ebd81ab1` put `~-sym`'s signature in the `~-refl`
  fence).
- **A declaration's fences stay together** (P27); short theorems keep signature
  and definition in one fence (Classical L473–476, `0dec5cdf`).
- **Helper modules are introduced by their role**: "We collect these four
  auxiliary results in the private module `BooleanCodes`; none uses excluded
  middle" (Classical L223). The mechanism is taught once, at its first use
  (Impredicativity L289), and later chapters give only the role (P24).
- **Bridge paragraphs after a fold** turn lemmas into the theorem's requirements
  ("Excluded middle has only one remaining role…", Classical L359).
- **Explicit terms and abbreviations** (P6): `tt*` instead of `_` plus a
  sentence about inference; "Name the forward map of `e` by `c`"
  (Impredicativity L309).
- **Proof-local imports** go in `where` (Choice L468–470) or at the top of a fold
  with a term-intro paragraph (L233–244).
- **Tables and figures as code commentary**: "The Agda block brings the figure
  and table together… The complete expression has the type shown as the goal at
  the bottom of the figure" (Choice L161).

## 6. Voice and tone

**English.** Short declarative sentences, first-person plural, present tense
(P35). Reviewed medians are 12–15 words with a 90th percentile of 19–27 (code
span = one word): Classical/Choice 15/27, Prelude 15/26, Impredicativity 12/22,
Syntax and ZFStructure 15/23. Recurring forms: "We write `X` for…, and define it
as…"; "We read `hasSize ℓ₂ P` as saying that…"; "For …, define …"; "Let … be
given, and fix …"; "Split on …"; "so the goal becomes …"; "It remains to…";
"Conversely,…"; "… is called a **term**"; "No propositional truncation is
needed: …"; "Since `P` was arbitrary, the result is…"; "Thus…". Terminology:
proposition universe, underlying type, propositionhood certificate,
decision/refutation, round-trip laws, mere existence, carrier, fibre (British
spelling).

**Chinese.** Plain academic `书面语`, verb-led, without clefts or colloquialisms
(P36). Recurring forms: `我们把「…」记作 X，并将其定义为以下依值函数`; `给定…，定义…`;
`先…，再…，最后…`; `对 d 分情形。若…，所以目标化为…`; `如果答案总是肯定的，就称…为…`;
`因此`; `接下来要…`; `反过来`; `由于 P 任意，得到的正是…`. Punctuation: full-width `，；：`,
`「」` for quotations, quoted readings (`「对每个对象」`) and stock phrases of a
written proof (`「以下固定 Ω 和 e」`); half-width parentheses with outer spaces
(`**定理 (Diaconescu)**`, homotopy (`同伦`)). Chapter-title brackets are open (O2).
Glossary renderings include `命题降级`, `仅仅存在`, `集合商`, `往返律`, `依值函数`, `依值对`,
`类型等价`, `底层类型`, `证书`, `纤维`, `宿主`, and the pairs `变元`/`常元` and `成员关系`/`元素`/`属于`
(already rules).

**Japanese.** `である体` throughout (already a rule; `054ca97b` converted 104–122
Prelude lines, 89 Impredicativity endings and every Classical/Choice line).
Volitional forms only for the reader's own reflective walk (`振り返ろう`,
`たどってみよう`, Choice L755); navigation is plain (P37). Recurring forms:
`ここでは「…」を X と表し、次の依存関数として定義する`; `…に対し、…を定める`;
`…を**項**と呼ぶ`; `…が与えられたとし、…を固定する`; `…について場合分けする`;
`…ため、ゴールは…となる`; `したがって`; `すなわち`; `…にほかならない`; `「…のはなぜか」`;
`「…だろうか」`. Chapter titles go in `「」`. Renderings include `命題リサイズ`, `単なる存在`,
`往復則`, `依存関数`, `依存対`, `型同値`, `基礎型`, `証明書`, `台`. Translation is not word for word
(`抬升`/`持ち上げ`, `反驳`/`反証`, `编码`/`符号化`).

**Avoided in all three languages:** metaphor, rhetorical emphasis, "Note
that…", em dashes, input-method talk (already a rule, STYLE-agda §5),
announcements of conventions, library-centric phrasing ("the library's
isomorphism theorem" → "the isomorphism theorem", `939a69b2`), claims of novelty
or difficulty ("From a constructive viewpoint this conclusion is far from
evident", `ebd81ab1` Choice L139), and "host"/"layer" as explanatory jargon (P25).

## 7. The author's revision preferences

Counts compare each chapter's draft baseline with its reviewed text, unless a
pattern is attributed to a July owner ruling or the branch owner series.
"Codified" names the written rule. P1–P14 keep their ids.

### P1. Delete defensive, meta and rhetorical sentences. Strong: about 47 found in the baselines, 0 survive.

- Strength: Classical/Choice 15, Prelude 6 (3 owner), Origin/Impredicativity 9,
  Syntax/ZFStructure 17 plus hedges; author unless marked.
- Classical `ebd81ab1:L149` "Two warnings keep the picture honest" → L215 "The
  labels are codes, not themselves propositions in `hProp ℓ₁`." Choice
  `ebd81ab1:L417` "The order of ideas matters…" → L80 "The truncation moves
  outside the dependent function type; it does not disappear."
- ZFStructure took two passes to turn a scope disclaimer into content:
  `ebd81ab1:L255` "The lemma states this one direction only…" → `7b3c2a1e:L288`
  "Only the less immediate direction is named here." → `6b3b9445:L318` "The
  converse needs no special lemma: applying `fst` to a path `a ≡ b` gives
  `fst a ≡ fst b`."
- Owner (July): zh `这两者确实互逆` → `两者互逆` (`27eb5f88`: drop the defensive
  `确实`). Hedges: "a small **object language**" / `小型的` → "an **object
  language**" / `一门` (`48997b85`); zh `当然` and ja `実際の` dropped (`6b3b9445`).
- **Technique: replace a disclaimer by its positive consequence.** Origin
  `22e5e983:L30` "This is a choice of mathematical foundation, not a claim that
  the metatheory is weaker than the theories it studies" → [branch] `5c32918b`
  "…so that the universe of sets becomes a mathematical object of the host, to be
  built, compared and studied like any other"; zh `这是一种数学基础的选择，并不声称…`
  → `于是集合的宇宙本身成为宿主中的一个数学对象…`. Or cut the clause: "…not to settle
  them by philosophical declaration" (`25dbf2c1`).
- **Scope conditions:**
  - A plan sentence about the chapter itself is wanted (Origin L16, kept through
    both reviews).
  - An adverb stating what a witness verifies may stay ("witnessing that this
    candidate really maps to `b`", Prelude L1246); one rebutting an implied
    doubt goes (`27eb5f88`).
  - A reading instruction beside a folded or omitted proof may stay ("The proof
    is omitted here", Prelude L870; author).
  - A boundary statement attached to each new object is tolerated (ZFStructure
    states "no axioms / no laws" five times; `6b3b9445` added one); a repeated
    general disclaimer is not.
  - Reader-addressed questions at the opening of a new subject are allowed
    (Syntax `48997b85:L38`); the self-justification beside them is open (O7).
- **Codified:** "Prose teaches, it never defends" (STYLE-agda §8.3, owner); "the
  convention is followed, not announced" (`19ac9f2d`, owner).

### P2. Replace metaphor, calque and literary wording with standard terms. Strong: about 50 tokens.

- Strength: Classical/Choice 12+ (3 owner rulings, rest author);
  Impredicativity/Landmarks 31 tokens (search
  `ladder|floor|stand-in|trophy|funds|pays|梯子|替身|奖杯|资助|…`), removed by the
  **agent** drafts `19213e42` and `09f9a6ab` and accepted at review; Prelude 4
  (owner-dictated July text dropped in September); FOL 3 (author, zh).
- Owner: `92702567` `有牙齿` → `有实实在在的后果` ("calqued… reads as
  translationese"); `d2b2efc9` "wallet" → "packed into one interface";
  `35ce4b62` `认领` → `选取` (shares a word family with `选择公理`).
- Gone from reviewed text: `戏法`, `泄密者`, `词典` (`b3adacde`); "The host's
  universes form a ladder… a stand-in below?" (`9be0fcc2:L4-5`); "one floor too
  low" (`53428d4a:L96`); `glue`/`unglue` → `quotientPath≃P` (`3fa1a454`).
- zh-only fix: `7b3c2a1e:L225` `再把` `M` `放在旁边，还不够` → `6b3b9445:L235`
  `仅仅给出谓词 M，却仍以整个 S 为载体，并不能限制取值范围`; English kept "merely
  remember `M` alongside it".
- **Scope conditions:** a description of a figure's shapes ("tuft", Prelude
  L1392) and a mathematical analogy ("much as 0 can denote zero in different
  number systems", L2321, author) are not banned. The July rulings that fixed
  calques *inside* metaphors (`9be0fcc2` `音区` → `口吻`) are superseded by the
  September removal of the metaphors. Origin's preface framing is open (O6).
- **Principle:** standard mathematical vocabulary in each language; figures, not
  imagery, carry intuition. No written rule yet.

### P3. Remove cross-chapter forward references. Moderate: 13 removed; 16 survivors in reviewed text.

- Removed, each naming a destination or using its terminology (author):
  Classical/Choice 4 (`ebd81ab1` Classical L321 "The cumulative-hierarchy
  chapters use the downward instance…"; Choice L8 "The model chapter draws on
  this twice…"); Syntax/ZFStructure 9 ("Later chapters classify formulas by a
  datatype…", `09f9a6ab:L150`; "Formulas will eventually be read in the host's
  proposition type `hProp`", L128; "Those belong to the later model chapters",
  `ebd81ab1:L74`). Agent drafts also removed Origin's "(chapter `V.Model`)"
  apparatus.
- **Counter-evidence (O1):** Syntax keeps 8 nameless English pointers (L30
  "comes later", L38, L128, L175 "in the next chapters", L231, L256, L283 ×2),
  all written by author passes, since no agent sentence survives in Syntax. The
  Prelude keeps 8 lines (L150, L207, L260, L1494, L2072, L2078, L2160, L2272):
  by `git log -S`, 3 were added by author passes ("Four closure principles recur
  later in the book", "used throughout the syntax chapters", `46fa5b5c`;
  "introduced in a later chapter", `054ca97b`) and the rest are accepted agent
  text; L150 names a chapter. All predate the Sept 30 rule.
- **Firm part:** no body sentence names a later chapter *and* leans on its
  terminology. Origin's declaration links are forward by design (STYLE-agda
  §2); a recap may point to the next chapter.
- **Codified:** STYLE-i18n (`6b3b9445`): body forward references fulfilled in
  the chapter; cross-chapter previews only in the recap, to the next chapter.
  STYLE-agda §8.3 (July owner): "No forward jargon".

### P4. Stop narrating imports; centralize vocabulary; import where used. Strong: about 20.

- Classical/Choice 7: `ebd81ab1` Choice L39 "…it uses three concrete pieces";
  `ba882397` Classical L156 "We import precisely these three names here".
- Prelude (`22e5e983`): the agent section "## Traceable vocabulary" ("In later
  chapters, you will see statements containing `import`…", `083bd3c4:L12–L18`)
  and the OPTIONS prose-disclosure were deleted; `46fa5b5c`, `054ca97b`,
  `3fa1a454` and `7b3c2a1e` centralized `⊎`, `∥_∥₁`, `Dec`, `mapDec`, `Bool`,
  `isOfHLevelLift`, `isSetClass` and the equivalence vocabulary, each with its
  own passage (owner ruling `f16ee8d8`).
- Impredicativity 4: `3fa1a454` moved its `## Type equivalence` section to the
  Prelude and left one sentence ("We express this connection using the type
  equivalence `A ≃ B` introduced in the foundational vocabulary", L50).
- ZFStructure 2: paragraphs that existed to introduce the `isSetΣSndProp` and
  `Σ≡Prop` imports were deleted, and the fact stated where used (`7b3c2a1e`).
- **Codified:** Prelude admission (STYLE-agda §2, owner); TEACHING "do not
  narrate imports or file order"; one import per hub passage (STYLE-agda §8.2).

### P5. Scaffold with statement labels; group parallel names. Strong: 5 → 45 labels across five chapters.

- Classical 0 → 9 labels and 8 Proofs; Choice 0 → 18; Impredicativity 5 → 8;
  Syntax 0 → 4; ZFStructure 0 → 6 and 1 Proof (author). `22e5e983` merged the
  separate `b₀`/`b₁` labels into one grouped Construction; `6b3b9445` turned the
  pre-label narrative of `↾-reflects` into a `**Proof**`.
- **Scope condition:** the vocabulary chapter has no labels; `###`/`####`
  headings and bold run-in heads structure it (Prelude L984–986, L1127).
  Origin's numbered labels are already a rule.
- **Principle:** a reader skimming labels sees the logical skeleton.
- **Codified:** STYLE-i18n statement labels; "Do not stack empty parallel
  statement labels" (`dfb45625`).

### P6. Change code for exposition. Strong: about 25.

- Classical/Choice 8 (author): `lifted` + `fromLifted` became one `mapDec`
  clause; `decideIsProp` became the inline `isPropDec ⟨ P ⟩isProp`; `glue`/
  `unglue` became `quotientPath≃P`; `isSetΣSndProp` became `isSetClass`;
  `SetChoice` gained `isSet (B x)` (P11).
- July owner: `c12f97b2` ("the prose promised `Lift Bool ≃ hProp ℓ` while the
  code delivered the weaker Σ…"); `Sentence` dropped for zero consumers
  (`7a0d1d17`); `absurd` dropped (`1c8ecacf`); `pathStructure` dissolved into its
  one consumer (`95838d61`).
- ZFStructure `6b3b9445` (author) generalized the structure to a truth-value
  type `Ω` to match the prose "Restriction does not require transitivity or
  proposition-valued relations" (L243).
- **Sub-rule: explicit terms instead of explained inference; a name for a
  recurring subterm.** Moderate: 3 (author). `ebd81ab1:L271` "the expected type
  lets Agda infer its unique inhabitant at `_`" → "we write its unique inhabitant
  `tt*` explicitly" (Impredicativity L450, `46fa5b5c`); zh `期望类型使` Agda `能在` `_`
  `处推断出其唯一元素` → `我们显式写出其唯一元素` `tt*`. `f15b9c5b`: `c = equivFun e` in
  its own fence, "Name the forward map of `e` by `c`" (L309), so the proof reads
  `c ⊤ ≡ c P`. Unlike inlining, the abbreviation has several consumers.
- **Codified:** "A name with zero or one consumer is inlined" (STYLE-agda §3).

### P7. Rename for meaning and notation. Moderate: about 15.

- Author: `lem→ΩResizing` → `LEM→ΩResizing`; `choice→lem` → `SetChoice→LEM`;
  `𝒰 𝒱` → `ℓ₁ ℓ₂`; `x`, `b` → `x̂`, `b̂`; `hPropStructure` → `hPropView`; headings
  "The record" → "Carrier and relations".
- July owner: `Closed` → `ParamFree` ("the standard set-theoretic name",
  `e298b979`); `FOL.Structure` → `FOL.ZFStructure` ("saying what the chapter
  defines", `c81da394`); `TruthAlgebra` spelled out ("Alg reads as algorithm",
  `29043270`); "parameter-free syntax" → "parameter-free formulas" ("a needless
  collective abstraction", `19794124`).
- Notation: `Σ[ x ∈ A ]` → `Σ[ x ∶ A ]` across four chapters (`0dec5cdf`,
  `f1777c12`); `Path Glued [ true ] [ false ]` → `[ true ] ≡ [ false ]`.
- **Codified:** the `Σ[∶]` rule (STYLE-agda); glossary `set-valued-choice`.

### P8. Terminology replacement via the glossary. Strong: every occurrence.

- `inverse laws` → `round-trip laws`: Classical/Choice 8 → 0 (`3fa1a454`); <!-- glossary-ignore -->
  Impredicativity en 3 → 0, zh mixed `逆律`/`往返律` → `往返律`, ja `逆法則` → `往復則`
  (`7b5b8de6`). The glossary lists `avoid = ["en:inverse law", …]`. <!-- glossary-ignore -->
- zh `变量` → `变元` in object-language prose: Syntax 26 → 0 (`48997b85`); zh `隶属` →
  `成员关系`, `成员` → `元素`: ZFStructure 20 → 0 (`6b3b9445`); both codified in
  STYLE-i18n in the same commit. 13 term-intros added to Syntax (`48997b85`).
- Precise implication: "lower its universe level" → "show that choice at one
  universe level higher implies choice at the current level" (`a22ca5cd`);
  "Under the excluded-middle assumption, the host-level `V` is a model of ZF" →
  "Assuming `ΩResizing`, the … cumulative hierarchy V is a model of ZF"
  (`b97c9140`, `55e0d9a9`).
- [branch] Owner decisions `723a77e6`: zh `换级` → `降级`, `层级` → `等级`.
- One survivor: "each fibre is a proposition" (ZFStructure `6b3b9445:L303`).
- **Principle:** one rendering per concept, fixed centrally (already a rule).

### P9. Reorder for the reader's logic. Strong: about 15.

- Classical/Choice 5 (author): encode before decode (`23c0a41f`); theorem after
  machinery (`55e0d9a9`); the tempting shortcut moved from mid-proof to a closing
  reflection with a contrast figure (`939a69b2`); the reason for constructivity
  first in the opening (`46fa5b5c`).
- Impredicativity: the theorem moved after the `CodedTruth` fold (`55e0d9a9`).
- Prelude (author): `id` moved from a closing section to right after universes
  as "a simple example of a definition that works uniformly at every universe
  level" (`46fa5b5c`); `Lift` moved under universe levels (`22e5e983`); logical
  operations reordered by derivation (`46fa5b5c`); fibre before equivalence.
- FOL (author): notation warnings and conventions moved from the opening to the
  point of use (`ebd81ab1:L8` "Three membership notations must be kept apart
  throughout" became a table after all four exist; `48997b85:L91`).
- **Placement:** put a definition where its point is visible, even before a
  prerequisite, and bridge the prerequisite with an explicit `term-ref` without
  its jargon ("`Lift ℓ A` is a [record type]{.term-ref #record-type} that wraps
  an element…", Prelude L138). The `term-ref` half is already a rule.

### P10. Replace prose lists, ASCII diagrams and "optional" disclosures with figures and tables. Strong: about 24 figures and 4 tables added, 4 disclosures removed.

- Classical/Choice: +7 figures, +3 tables; a two-bullet case list became
  `fig-lower-lem`; a KaTeX square with an `id` arrow became the triangle
  `fig-choice-truncation`; `optional-reading` became labelled lemmas (`55e0d9a9`).
- Prelude: +14 figures (`f15b9c5b`, `3fa1a454`); a six-item path list became one
  figure and paragraph per operation; two disclosures deleted (`22e5e983`).
- Impredicativity: +3 figures. The "Optional" disclosure was the author's own
  experiment: `054ca97b` added it, `f15b9c5b` restyled it, `55e0d9a9` replaced it
  with the `CodedTruth` fold. The removal was a reversal, not drift.
- FOL: a quantifier-position table became `fig-quantifier-context`; a prose list
  of membership notations became a captioned table (`6b3b9445:L199–205`); a table
  with forward rows became an in-chapter 2×2 table (`ccc39554`).
- **Scope condition:** the "figure" wording is enforced only where a paragraph
  needs inline LaTeX; the Prelude keeps "The diagram shows how…" in four English
  paragraphs without LaTeX (L621, L673, L755, L829).
- **Codified:** triangles (`55e0d9a9`); no `prose.disclosure` (RENDERER-MARKDOWN);
  caption periods (`cc0d4a76`).

### P11. When prose and code disagree, fix the side that is wrong. Moderate: about 10.

- Author: the `3fa1a454` margin note *defended* a missing hypothesis ("No
  `isSet (B x)` hypothesis is imposed…"); `55e0d9a9` added `isSet (B x)` to
  `SetChoice`, and the note now gives a mathematical reason.
- July owner: `63f4b9fa`; `c12f97b2`; `8d7cfa5d` ("goes further" painted
  `Closed` as a subset of sentences while the definition kept free variables; the
  prose became the reviewed "two orthogonal axes" table); `53428d4a` ("converting
  back and forth" painted lifting as reversible).
- `b97c9140` restated Milestones Theorem 1 when `V⊨ZF`'s signature changed.
- **[branch] Reverse direction:** `e65e3ba8` wrote "the constructible universe L,
  an inner model of V♯"; the owner asked for the claim to be proved
  (`dev/resizing/stage3/reports/inner-model.md:L3`); `933bcad8` re-exports
  `isInnerModelL`. Origin exports a proof of every property its statements name.

### P12. Tighten repeated or over-explained mechanics. Moderate: about 14.

- Author: `01b20abd` cut Choice's four-sentence explanation of parameterized
  submodules, already taught in Impredicativity; the Prelude reading guide
  218 → 131 words (`a22ca5cd`); `id`'s level mechanics replaced by "The level and
  the type are implicit arguments" (`46fa5b5c`); numeric precedence levels →
  relative order (`ccc39554`); "the record itself lies in `Type (ℓ-suc ℓ)`"
  removed (`6b3b9445`); the `to` bullet 4 → 2 sentences (`f15b9c5b`).
- **Scope conditions:** P12 applies to repeats; the first occurrence of a
  mechanism may grow (`a22ca5cd` expanded Impredicativity's submodule
  introduction into two paragraphs, P24). Per-object boundary statements are
  tolerated (P1).
- **Codified:** STYLE-i18n "without repeating language-setup lessons";
  "introductions and local explanations should complement each other".

### P13. Inline code and math hygiene. Strong for author passes.

- Bare backtick spans (outside fences, not followed by `{`): Classical 60 → 0,
  Choice 170 → 0, Prelude 427 → 0, Impredicativity 158 → 0, Origin 12 → 0,
  Syntax 341 → 24 (the `Fin` positions `` `0` ``, `` `1` ``, `` `2` ``).
- **Scope conditions:** ZFStructure was marked reviewed with 143 bare spans (9
  lines in `site/inline-agda-legacy.json`), so zero is the rule for the strict
  chapters (STYLE-i18n's list) and for new or edited lines, not a precondition
  of review. Later sweeps reintroduced 15 bare spans in the reviewed Prelude
  (`36548bc4`, `7b3c2a1e`); re-run the search after any bulk edit.
- **Codified:** `{.Agda}` on every Agda span (`3fa1a454`); inline-math policy
  (`778ef5a6`). The Prelude's only prose inline LaTeX is owner-approved
  (`site/inline-latex-approvals.json`, 2026-09-25).

### P14. Trilingual alignment of substance. Strong: every polishing commit edits all three routes.

- zh and ja openings realigned to the new English (`a22ca5cd`); bullets, tables,
  captions and in-figure text exist in all three; Japanese gained content, not
  summaries.
- **Scope condition:** alignment is of substance, not of wording. The author
  also edited one language alone: 11 zh-only paragraph rewrites in `6b3b9445`,
  8 zh/ja-only in `48997b85`, Origin's zh first sentence (`25dbf2c1`), ja
  `見ていこう` → `見ていく` (`a22ca5cd`). A language-specific fix need not touch the
  other languages (P36, P37).
- **Codified:** "Each language must retain the mathematical substance of the
  whole passage" (STYLE-i18n).

### P15. A defined term keeps its defined sense, and its rendering is reserved for it. Strong.

- **Rule.** Once the book defines a term (certificate, fibre, equivalence, h-set,
  sentence), never use it loosely or before its definition; use the plain word
  (proof, evidence, copy). In zh and ja, do not use a term's rendering in its
  everyday sense in the same chapter (ja `文`, zh `句`).
- **Strength:** Prelude 7 English edits in three author commits, each mirrored in
  zh and ja (diffs `083bd3c4 → 46fa5b5c → f15b9c5b`, search
  `certificate|fiber|fibre|base|equivalent`); Syntax ja ordinary `文` 4 → 0, zh
  `一句…话` 3 → 0 (`48997b85`, author). One survivor: "`hProp` is a set" (Prelude
  L1980).
- "A **certificate** is a function" (`083bd3c4:L654`) → "Its **evidence** is a
  function" (`46fa5b5c:L890`); zh `它的证书是一个函数` → `它的证据是一个函数`.
- "Each **fiber** `P x` is a proposition" → "Each `P x`"; ja `各ファイバー` → `各`
  (`f15b9c5b`). Before equivalence is defined: "an **equivalent** record copy" →
  "a record copy **carrying the same data**".
- ja `3d91b000:L26` `集合についての文を書き…その文は…` → `48997b85:L26`
  `集合について何かを述べれば…主張をどう書き…`; zh `我们写下一句关于集合的话` →
  `写下关于集合的陈述后`.

### P16. Replace a category label with its content. Moderate: 5 (2 owner).

- **Rule.** Never announce that something is a fact, a notion or important ("two
  library facts", "three related notions will recur", "worth knowing",
  "respectively…"). Say what it states or what it changes for the reader,
  including in recap bullets. A library theorem is stated once by content, then
  called by its mathematical name ("the isomorphism theorem", Choice L233).
- **Strength:** July owner bodies and agent sentences that name a count or
  category without content.
- Owner `1bd46980`: "`isSetHProp` and `isPropΠ` are two library facts about
  propositions the coming chapters consume" (`00fa134a:L117`) → the content of
  each. Owner `6bec7988`: "both are worth knowing as a reader" → the consequence
  of each.
- "Three related notions will recur throughout the book" (`083bd3c4:L481`) → a
  `## Type equivalence` section opening "Paths compare elements of a common
  type. To compare types themselves…" (`3fa1a454`).
- Recap: "`ℕ`, `Fin` and `Vec` are respectively an inductive type and two
  families…" → "`ℕ` supplies natural numbers and addition, `Fin n` supplies
  indices below `n`…" (Prelude L2557); zh `分别是归纳类型和…` → `提供小于 n 的索引…`.

### P17. Ask the reader's question, then define the notion as its answer. Strong.

- **Rule.** Before a definition or lemma whose purpose is not obvious, put the
  concrete question it answers, and state the notion as "the one for which the
  answer is yes" or the lemma as the answer.
- **Strength:** English `?` 0 → 3 (Syntax) and 1 → 4 (ZFStructure); all four
  ZFStructure questions sit immediately before what they motivate (L40, L161,
  L271, L287) (author). Earlier: Choice L202, L751; Impredicativity L322.
- `ebd81ab1:L174` "A class `M` is **transitive** when every member of an element
  of `M` is itself in `M`." → `6b3b9445:L161` "If `x` is selected and `y`
  belongs to `x` according to the structure, must `y` also be selected? A
  **transitive class** is one for which the answer is yes."
- zh L165: `那么 y 是否也被选中？如果答案总是肯定的，就称 M 为**传递类**。`
- ja L169: `y` `も選ばれるだろうか。常にそうなるクラスを**推移的クラス**という。`

### P18. Describe, then name. Strong.

- **Rule.** Introduce a term at the end of the sentence or paragraph that has
  described the thing ("… is called a **term**"). Do not open with "A term is
  either a **constant** or…".
- **Strength:** description-first bold or term-intro introductions in English
  (labels excluded): Syntax 1 of 5 → 13 of 15; ZFStructure 0 of 2 → 2 of 3
  (author).
- `09f9a6ab:L48` "A term is either a **constant**, a name drawn from `K`, or a
  **variable**…" → `48997b85:L48` "Before saying that one object belongs to
  another, we need a way to refer to each object. … A written form that refers to
  one object in either way is called a **term**."
- zh `48997b85:L105`: `最简单的公式由两个词项写成，形如「前者属于后者」或「两者相等」。这类公式叫作**原子公式**。`
- ja `48997b85:L237`: `名前を保存せず、位置で参照を記録する方法が` **de Bruijn `添字**である。`

### P19. Justify a design choice by the failure of the obvious alternative. Strong.

- **Rule.** When a definition departs from the obvious option (a primitive versus
  a derived symbol, a new carrier versus a predicate, a field versus built-in
  equality), say in one or two sentences what goes wrong with the obvious option.
  Never frame it as "a deliberate choice" or "the central decision".
- **Strength:** 5 justifications in reviewed text (Syntax L175, L231, L243;
  ZFStructure L40, L231); 4 "deliberate/decision" framings deleted (author). July
  precedent `69d46a03`: "now argues instead of asserting".
- `6b3b9445:L231`: "It is not enough to keep the old type `S` and merely remember
  `M` alongside it: a variable of type `S` could still denote an unselected
  element."
- `09f9a6ab:L128` "…is a deliberate choice with a semantic reason…" →
  `48997b85:L175` "Such rewritings can depend on additional logical rules that we
  have not assumed. Keeping the forms distinct lets us explain the meaning of
  each directly…"
- zh `6b3b9445:L46`: `为什么相等关系也要单独给出，而不直接采用` Agda `的路径相等 x ≡ y ？因为…`

### P20. State each assumption at the scope it has. Strong [branch]: owner-directed twice against three agent re-additions.

- **Rule.** When every result in a list rests on the same assumptions, say so once
  in the framing prose and leave the statements bare. When they differ, each
  statement names its own by Agda name ("Assuming `LEM`"). Never write "under the
  same assumption" or announce that "each result names the assumption it uses".
  Inside a proof, name the single use ("This is the only application of choice",
  Choice L488). A claim about the whole development is stated at that scope, not
  through a narrower example.
- **Strength:** [branch] `51a77362` removed 3 per-theorem clauses × 3 languages
  and the announcement; the owner review `8a8a3b68` removed 3 × 3 again after
  agent waves (`341eb88f`, `d6b6ff2b`, `dd879cce`, `170b61b0`) had re-added them.
  On `main`, `55e0d9a9` removed "the same" in all three languages. This is the
  clearest gap between agent habit and owner preference in the corpus. The scope
  half is weak (1, `49f86f13`).
- en [branch] `bdd707a7:L70` "**Theorem 1** Under the description principle and
  Ω♯-resizing, the constructible universe L…" → `8a8a3b68:L70` "**Theorem 1**
  The constructible universe L, an inner model of V♯, is a model of ZFC"; the
  preface says once "every milestone theorem below assumes them" (L30).
- `main`: "**Theorem 4.** Under the same excluded-middle assumption, …"
  (`b97c9140:L58`) → "**Theorem 4** Assuming `LEM`, …" (Origin L111); ja
  `同じ排中律の仮定のもとで` → `LEM` `を仮定すると`.
- Scope: `d901c01a` "…many axioms of ZF need no assumption at all" → `49f86f13`
  "each result depends only on the principles it actually uses, and many need
  none at all"; zh `每个结果只依赖它真正用到的原理，许多结果根本不需要它们`.

### P21. Keep a preface at the level of classes. Strong [branch]: owner-directed 3 times against 3 agent re-additions.

- **Rule.** A preface characterizes the assumptions by kind and by comparison
  with a familiar reference. It does not define them, split them into named
  halves or attach them to particular results; a sentence about one result
  belongs to that result's statement.
- **Strength:** owner-directed `723a77e6` ("drops the sentence on choice, which
  belongs to the results"), `51a77362`, `8a8a3b68`; agent re-additions
  `341eb88f`, `d6b6ff2b`, `2d2ee764`. The coordinator's task list had proposed the
  opposite ("Name both halves… with term-refs").
- en (`bdd707a7`): "Beyond Cubical Agda, the metatheory uses two principles, one
  of existence and one of size. The [description principle] says that…" →
  `8a8a3b68:L30` "Beyond Cubical Agda, we assume only certain resizing
  principles, weaker than the usual resizing axiom, and every milestone theorem
  below assumes them."
- en `e3d06bac` "Choice is found in the same way: it holds in the constructible
  universe…" was deleted in `723a77e6`; Theorem 1 carries the content.

### P22. Do not narrate the text's progress, history or sources. Moderate: 9.

- **Rule.** Delete transitions that only say what the text is about to do, and
  leave out how a signature used to look, what was archived and which document a
  passage was adapted from. Keep a transition only when it states the next step's
  mathematical content (P30) or marks the one shift from interface guidance to
  mathematics. "Formulaic transition paragraphs" between figures are already a
  rule (STYLE-i18n).
- **Strength:** Prelude 6 deleted, 1 shortened (author: `083bd3c4:L8`, L14, L20,
  L87, L702 "The next section considers…"); Impredicativity signposts cut in
  `3fa1a454`; Origin/Landmarks 2 (`4944e740` agent; `25dbf2c1` author).
- Deleted: "To read these developments, we first need to become acquainted with
  the basic vocabulary of the host." (`083bd3c4:L8`); "We must now say how to
  express that connection." (Impredicativity `ebd81ab1:L32`).
- Kept and shortened: "We now explore the mathematical notions collected in this
  module one at a time" → "With these pointers in hand, we turn to the
  mathematical notions collected in this module." (`a22ca5cd:L62`); zh
  `有了这些线索，下面就从本模块汇集的数学概念读起。`
- Deleted: "This signature carried a second parameter for most of the book's
  life…" (`008a8026:L63-66`); "This preface draws on the project's README" and
  zh `本节节选改写自项目的` README (`25dbf2c1`).

### P23. Link only what the words denote; do not restate what a hover supplies. Moderate: 15 links in 3 commits.

- **Rule.** An Agda link labels exactly the declaration the word means. The
  informal universe of sets is `𝑉`, not a link to `𝒮ᵥ`. Theory names in headline
  statements (ZF, ZFC, GCH) are not linked to the predicates that formalize
  them. A term-ref's hover recap is not paraphrased inline.
- **Strength:** `778ef5a6` (author) 2 links × 3 languages; [branch] `e65e3ba8`
  3 × 3; [branch] `723a77e6` (owner) "drops the inline explanation that the hover
  provides".
- `22e5e983:L32` "the structure of [V](V.Hierarchy.html#𝒮ᵥ){.Agda}" → "the
  structure of 𝑉" (Origin L32).
- [branch] "is a model of [ZFC](FOL.ZFModel.html#isZFCModel)" → "is a model of
  ZFC" (`e65e3ba8`).
- zh [branch] `7efc27af` `唯一的原理是`[`层化命题宇宙换级`]{…}`：`[`零化命题`]`…，其真值构成一个小类型` →
  `723a77e6` `元理论的唯一假设是`[`层化命题宇宙降级`]{…}.

### P24. Teach a mechanism once, at its first use, through the practice it formalizes. Strong for the pair.

- **Rule.** At the first parameterized submodule (or other new mechanism), say
  what an ordinary proof would do, then how Agda expresses it; later chapters
  state only the module's role. First use without repetition is already a rule
  (STYLE-i18n); the analogy and the placement are new.
- **Strength:** `a22ca5cd` (author, post-review) added the passage to
  Impredicativity in three languages; `0dec5cdf` added a copy to Choice and
  `01b20abd` removed it hours later.
- Impredicativity L289: "In an ordinary mathematical proof, we might fix `Ω` and
  `e` for the argument and carry out several constructions under these shared
  assumptions. Agda expresses the same arrangement with the parameterized
  submodule `CodedTruth`…"
- zh L293: `通常的数学证明会先说「以下固定 Ω 和 e 」，再在这两个共同前提下完成一系列构造。`
- ja L297: `通常の数学の証明なら、「以下、 Ω と e を固定する」と述べ…`

### P25. Say which equality or membership a sentence means, concretely. Strong.

- **Rule.** Where two equalities or memberships coexist (object language,
  structure, Agda), say which one the sentence means in concrete words, without
  "layer", "host" or "level" jargon. Collect the variants in a comparison table
  once all exist.
- **Strength:** 5 disambiguations in reviewed text (Syntax L128; ZFStructure L40,
  L197, L199–205, L287); "host"/"layer" in English 13 → 0 across both chapters
  (author). Precedent: `ed54d874` (owner) "layer marks speak for themselves".
- `ebd81ab1:L28` "Membership appears on three distinct levels… At the host
  level…" → `6b3b9445:L197` "…so `x ∈ᶜ M` asks whether an element satisfies that
  predicate; it does not compare two carrier elements", plus the table.
- `09f9a6ab:L97` "The dot is a layer mark…" → `48997b85:L128` "The small dot …
  distinguishes a *written claim* in this language from an Agda proposition
  about objects."
- zh `6b3b9445:L289`: `这里讨论的是` Agda `的路径相等，而不是结构中另行指定的关系` `≈ˢ` `。`

### P26. Mark what is not yet defined, without naming where it will be. Moderate.

- **Rule.** In a chapter that fixes form before meaning, say at each new object
  what it does not yet do, without naming the later chapter or using its
  terminology. Prefer this to a pointer while O1 is open.
- **Strength:** "not yet" statements (search
  `not yet|without yet|for now|comes later|no truth value yet`): Syntax 1 → 6,
  ZFStructure 0 → 4 (author).
- `48997b85:L175` "For now, the formation rules specify only which formulas can
  be written, not whether any formula holds".
- `6b3b9445:L38` "`t ≐ u` and `t ∈̇ u` are formulas, not yet propositions that
  can be proved"; table cell L201 "a formula, with no truth value yet".
- A guard by example: ℕ with its usual order "supplies the required data, but
  certainly does not prove the ZF axioms" (ZFStructure L99).

### P27. Keep a declaration's code together; discuss it afterwards. Moderate: 2.

- **Rule.** After the label, give the declaration's fences with only a one-sentence
  typing paragraph before each constructor group, and put design discussion and
  examples after the complete declaration. Trailing remarks are already a rule
  (STYLE-agda §8.2); keeping the fences adjacent is new.
- **Strength:** 2 in `48997b85` (author). In `3d91b000` the quantifier discussion
  and a table sat between `Formula`'s two constructor fences (L133–175); in
  `48997b85` the fences (L155–159, L169–172) are separated only by the typing
  sentence L162 ("The constructors `_∈̇_` and `_≐_` each take two terms of
  `Term K n` and yield a formula"), and the discussion follows (L175–240). `Term`'s
  explanation likewise moved after its constructors (`48997b85:L91`).

### P28. Let the label sentence read the signature. Moderate.

- **Rule.** en "For …, define …" / "For …, let … be …"; zh `给定…，…`; ja
  `…に対し、…を定める`. The reason belongs before the label.
- **Strength:** 7 of 10 English labels in Syntax and ZFStructure; in `6b3b9445`
  three zh openers changed `对任意`/`对` → `给定` (author). Earlier: "We read `hasSize ℓ₂
  P` as saying that…, and define it as the dependent pair below" (Impredicativity
  L62).
- `48997b85:L66` "For a universe level `ℓ`, a type `K : Type ℓ`, and a natural
  number `n : ℕ`, define the inductive type `Term K n : Type ℓ`."; zh L68
  `给定宇宙层级 ℓ 、类型 K : Type ℓ 和自然数 n : ℕ，定义归纳类型…`; ja L70
  `…自然数 n : ℕ に対し、帰納型` `Term K n : Type ℓ` `を定める。`

### P29. Build a family from named earlier notions, and ask each member the same question. Strong.

- **Rule.** Present a family of operations in derivation order, open each by naming
  the earlier construction it specializes ("the Π type introduced above"), and
  answer one recurring question for every member ("is truncation needed, and
  why?"). Explain a closure property by composing certificates the reader has.
- **Strength:** "introduced above / just introduced / earlier certificates" 0 at
  `083bd3c4` → 8 at `main` (Prelude L1920–2040, L2212; `46fa5b5c`, `3fa1a454`,
  author); truncation verdicts in all 7 logical-operation paragraphs. On the
  branch this material moved to `Base.DoubleNegationSheaf` (`aac41b8d`).
- `083bd3c4:L654` "`P ⇒ Q` is implication. A certificate is a function taking
  every proof of `P` to a proof of `Q`; because `Q` is a proposition, this
  function type is a proposition as well." → L1940 "Its evidence is a function…,
  so implication is the non-dependent special case of the universal
  quantification just introduced. No propositional truncation is needed:
  because `Q` is a proposition, any two such functions agree at every input, and
  function extensionality makes the functions equal."
- zh L2002: `存在量化从前文介绍的` Σ `类型出发…` `因此，存在量化需要截断，因为未经截断的证据含有 A 中的任意元素…`

### P30. Open a multi-part section with one sentence that names its parts by role. Moderate: 4.

- **Rule.** A section with several subsections opens with one sentence that lists
  them in order, each by what it does.
- **Strength:** 4 (author, `3fa1a454` ×3, `46fa5b5c`); the baseline had none.
- "The next four constructions organize the data used throughout the book. They
  let us describe outputs that vary with their inputs, package related data
  together, distinguish alternatives, and give names to the components of a
  larger package." (Prelude L193).
- "We first characterize propositionhood, then form the universe of
  propositions, control existential information by truncation, assemble
  propositions with logical operations, and finally use proposition-valued
  predicates to describe classes." (L1472); zh L1476
  `我们先刻画命题性，再构成命题宇宙，用截断控制存在性信息，用逻辑运算组合命题，最后以命题值谓词描述类。`

### P31. Keep the opening and the reading guide to what a reader acts on. Moderate.

- **Rule.** The opening states the frame and what the chapter offers in a few
  short paragraphs; a reading guide gives one sentence per interface feature.
  Gestures, buttons, compiler options and QED rules belong to the interface.
  Language setup in boilerplate hover is already a rule (STYLE-i18n); the length
  discipline is not.
- **Strength:** Prelude opening 631 → 261 English words; reading guide 218 → 131
  words; four agent "how to read" paragraphs deleted (author `22e5e983`,
  `a22ca5cd`).
- `083bd3c4:L6` "We write and check these constructions and proofs with the Agda
  proof assistant. Agda provides the formal language…, cubical type theory
  supplies…, and the Cubical library collects…" → L16 "Agda checks the
  constructions and proofs, while the Cubical library supplies their basic
  vocabulary."
- `22e5e983:L26` "On a phone, tap to open this information and hold a
  highlighted node while sliding sideways…" → `a22ca5cd:L26` "Hover over a marked
  name or expression to see its type; names in the popup can be explored in the
  same way."

### P32. Say exactly what is true: the standard meaning first, the book's gloss second. Moderate: 3 (2 owner).

- **Rule.** When the book adds its own reading to standard notation, state the
  standard meaning first and mark the addition as the book's. When a claim holds
  at one level and fails at another (elements versus types), place each half at
  its level. When a general definition holds trivially in one direction, say so,
  and name the direction that carries content and the one the book uses.
- **Strength:** `53428d4a` (owner review); `13ceda74` (author, three languages);
  [branch] `723a77e6` (owner decisions, 1).
- `0dec5cdf:L986` "**The prefix marks a notion of the host**: an h-set is…" →
  L986 "**Conventionally, the h stands for homotopy. In this book, it can also
  serve as a reminder of the host**: an h-set is a type satisfying `isSet` in the
  host, not a set of the set theory introduced later."; zh `通常，`h `取自` homotopy
  (`同伦`)`。在本书中，也可以把它联想为` host (`宿主`).
- Owner `53428d4a`: "with `lift` and `lower` converting back and forth" → the
  reviewed split "mutually inverse between `A` and `Lift ℓ A`" (L140) and "A type
  can always be copied upward…, but there is in general no way to move one down"
  (L150).
- [branch] `723a77e6`: "When `ℓ₂` is at least `ℓ₁` it holds trivially, by
  lifting the proposition, so its content lies in the downward direction; this
  book uses it only from `ℓ-suc ℓ` down to `ℓ`." zh adds why the term is `降级`:
  `…故称「降级」`.

### P33. For re-exported vocabulary, give rules and equations as display math. Strong.

- **Rule.** When a name is imported rather than defined, show its formation and
  introduction rules and, for functions, its defining equations in standalone
  display math; show the Agda form as single-line code. Display math is already
  allowed (STYLE-i18n); this is the scope of "no prose display math".
- **Strength:** English display blocks outside figures 3 → 17 in the Prelude
  (search `$$` in en groups outside figures), 14 added by author passes
  (`46fa5b5c`, `054ca97b`, `3fa1a454`).
- `⊎-rec` as a type and a two-case equation (L403–409).
- `Dec`: `$$\frac{a:A}{\mathsf{yes}\,a:\operatorname{Dec}(A)}\qquad\frac{n:A\to\bot_{0}}{\mathsf{no}\,n:\operatorname{Dec}(A)}$$`
  (L2158).
- `rec₁` and `map₁` keep their Agda form as single-line code (L1738, L1788).

### P34. Fit the recap to the chapter's kind. Moderate.

- **Rule.** A theorem chapter's recap lists results by Agda name in order and ends
  with "Thus…", answering the opening question. A definitional chapter's recap
  restates the concepts in words, says what is not yet assigned and what the next
  chapter must supply. A vocabulary chapter's recap says what each notion
  supplies. Each has at most one pointer to the next chapter. That pointer names
  the next chapter in the global catalog order, the chapter of the page's "next
  chapter" link, also where a route ends (owner decision, 2026-10-16). The recap
  itself is never skipped (already a rule, STYLE-agda §8.3; Origin is open, O3).
- **Strength:** both FOL baselines listed Agda names (`09f9a6ab:L213`;
  `ebd81ab1:L272`); both reviewed recaps name none (author). Classical/Choice
  keep the names.
- Syntax L287: "The types record which constants and variable positions are
  available, while the quantifier constructors record how scope changes. They do
  not yet assign meanings to terms or formulas. To do that, we first need a
  structure in which their symbols can be interpreted."
- Classical L480–482: "Thus one source-level assumption of excluded middle
  resolves both size questions posed at the beginning of the chapter".

### P35. Shorten English sentences and argue in the first person plural. Strong.

- **Rule.** Aim at a median of about 15 words and a 90th percentile at or below
  25 (code span = one word). Use "we" for the argument's steps.
- **Strength:** a direction of revision, not only a property of the result (author):
  Syntax 20/33 → 15/23, ZFStructure 20/38 → 15/23; "we" 0 → 20 and 3 → 9. zh
  medians 36 → 28 and 35 → 27 characters; ja 33 → 29 and 35 → 31.5. [branch]
  Origin's "the metatheory uses" became "we assume" (`8a8a3b68`).
- **Scope condition (weak, 1):** one argument stays in one paragraph, even when
  long. [branch] The owner series merged Origin's method and logic paragraphs
  (`d901c01a`) instead of splitting them as the task list proposed;
  `8a8a3b68:L30` is one eight-sentence paragraph with a 40-word sentence.

### P36. Chinese: write native, verb-led prose. Strong (zh-only evidence).

- **Rule.** Sequence steps with `先…再…` (`最后…`); give a term its own sentence
  (`…称为…`); open labels with `给定`; use `证明` for proof terms (see O4 for the term
  "certificate"); avoid clefts, colloquialisms, `当然` and reader-directed purpose
  clauses; use the right classifiers; unpack English attributive premodifiers and
  stacked attributives into verbs.
- **Strength:** 19 zh-only (or zh/ja-only) paragraph rewrites in `48997b85` and
  `6b3b9445`, plus `25dbf2c1` and `48997b85` in Origin and the Prelude (author);
  July owner calque rulings (`92702567`, `9be0fcc2`, `fe2d8b55`).
- `7b3c2a1e:L44` `就选定一个对象类型` `S` `，并在上面给出两种关系。所得结构记作` `𝒮`… →
  `6b3b9445:L44` `先选定一个类型` `S` `，用它的元素表示所讨论的对象，再在 S 上给出相等与成员关系。类型 S 称为结构的**载体**。`
- `提供这些选择的，就是一个**结构`** → `这些数据合在一起，就构成一个**结构`**;
  `证据` → `证明` for proof terms (ZFStructure 5 → 0); `两个关系` → `两种关系`;
  `一种小型的对象语言` → `一门对象语言`.
- Calques: Bedrock `在` Cubical Agda `中发展经过机器检验的集合论` → `…形式化构建集合论，并以机器检验其证明`
  (`25dbf2c1`, zh only); owner `fe2d8b55` `它们只能来自打开某个真值代数` →
  `这些符号只有在打开某个真值代数` (`下一章`) `时才进入作用域`.
- Purpose clause: `…联想为` host (`宿主`)`，以提醒读者：…` → `…联想为` host (`宿主`)`：…`
  (`48997b85`).
- An English rhetorical question in the opening may become a declarative
  (`本章暂且不问真假，先看陈述怎样写成、又怎样组合`, `48997b85:L23`); questions before
  definitions stay questions (P17).

### P37. Japanese: plain navigation, full readings, `と呼ぶ`. Moderate.

- **Rule.** Use plain, non-volitional narration for navigation, keeping volitional
  forms for the reader's own reflective walk. Read quantifiers in full. Name a
  term with `と呼ぶ`. Ask with `「…のはなぜか」` or `「…だろうか」`.
- **Strength:** `a22ca5cd` `見ていこう` → `見ていく` and `精確な表現` → `正確な形`; Syntax ja
  `という` 6 → 2, `と呼ぶ` 1 → 2 (`48997b85`) (author).
- `「すべての」「ある」` (`3d91b000:L34`) → `「どの対象についても」「ある対象について」`
  (`48997b85:L34`).
- `「…を**項**という」` → `「…を**項**と呼ぶ」` (`48997b85:L60`).

### What the author adds

The author's passes add, rather than merely accept: motivating questions before
theorem sections and individual definitions (P17); explicit role accounting for
hypotheses (P20); plan sentences (P30); justifications by failure and "not yet"
boundaries (P19, P26); glosses for opaque names and marks (`inh`, the subscript
`ₕ`, the superscript `ˢ`, the h of h-set); anchored links to earlier figures and
margin notes with scope reasons; figures for every lift/lower, path or fibre
argument and tables for parallel data; display-math rules for imported
vocabulary (P33); and a post-proof reflection (`939a69b2`).

## 8. Checklist: writing or revising a chapter

Ordered as a revision pass.

**Before writing**

1. Read the complete chapter, the actual definitions of its dependencies, its
   glossary entries, this guide and `site/STYLE-i18n.md` (already a rule).
   Decide the chapter's kind (theorem, definitional, vocabulary, registry); it
   fixes labels, recap and display math (P5, P33, P34).

**Frame, opening and order**

2. Open with the chapter's question in one of the reviewed shapes and one plan
   sentence of verbs; keep interface mechanics out. In a preface,
   characterize assumptions by kind and state a shared assumption once (§1,
   P20, P21, P31).
3. Order by the reader's logic: definitions where their point is visible, the
   theorem after its machinery, conventions at their point of use. Open each
   multi-part section with a plan sentence by role (P9, P30).

**Statements, proofs and code**

4. Before each definition or lemma whose purpose is not obvious, write its
   question; describe, then name (P17, P18).
5. Label each declaration with its Agda name, reading the signature; group
   parallel names under one Construction; put signature-only fences after
   statements and keep a declaration's fences together (P5, P27, P28).
6. Justify each design choice by what fails with the obvious alternative (P19).
7. In proofs, name the goal after each split and each object before use; close
   with "Thus…" (§4).
8. Stage helpers in a private fold; name the single use of each assumption;
   teach a new mechanism once, by the practice it formalizes (P20, P24).
9. Inline one-consumer helpers, prefer Prelude vocabulary, write explicit
   terms, name recurring subterms; check that each prose promise equals the
   code's type and each asserted relation is proved and exported (P6, P11).

**Terms, references and links**

10. Use each defined term in its defined sense, after its definition or a
    `term-ref`; in zh/ja, keep its rendering for the term. Introduce glossary
    terms with `term-intro` after researching zh and ja renderings, never in a
    chapter `#` title (P8, P15, O5).
11. Say which equality or membership each sentence means; add the comparison
    table once all variants exist (P25).
12. Remove body references to later chapters; prefer "not yet" statements about
    the present object (P3, P26, O1).
13. Link only the declaration the word means; do not paraphrase hovers (P23).

**Figures and tables**

14. Draw a figure for each data-moving argument; put the explanation paragraph
    first, with symbols, hypotheses and, if interactive, one operating
    sentence; write a takeaway caption. Use captioned tables for parallel data
    and display math for imported vocabulary (P10, P33, §3).

**Sentence pass**

15. Search for defensive, meta and rhetorical sentences, disclaimers, "Note
    that", "deliberate", "worth", "facts", "notions", "respectively" and bare
    counts ("Three…"); replace each with content or delete it. Delete narration
    of the text's progress, history or sources, and metaphors or calques (P1,
    P2, P16, P22).
16. English: sentence length and the first person plural (P35). Chinese:
    `先…再…`, `给定`, plain verb-led sentences, classifiers (P36). Japanese: plain
    navigation, full readings, `と呼ぶ` (P37). A language-specific fix need not
    touch the others (P14).

**Ending and verification**

17. Write the recap for the chapter's kind, in the order of the sections, with
    at most one next-chapter pointer; reflect on a tempting shortcut where one
    exists (P34).
18. Check all three routes for matched substance, headings, bullets, tables and
    captions (P14).
19. Run `check-literary-exposition.py --check` and the diagram, glossary and
    prose lint, and read the chapter with the code hidden. After any bulk or
    notation sweep, re-run the bare-span search and recheck recap order and
    list punctuation (P13).

**Retiring or replacing a chapter.** Routes, tests, glossary introductions, term
anchors and the strict-chapter list are already a rule (AGENTS.md). The
Classical/Choice retirement also had to update STYLE examples that cited the
chapter, instance figure CSS (`site/static/bedrock-diagrams.css`), first-use
links in the Outcrop docs, links from other chapters (for example Prelude L150),
glossary `introduced_in` fields and every importer.

## 9. Open questions for the owner

The reviewed text and the written rules disagree on the points below. The guide
does not resolve them. Where a newer written rule is unambiguous, it is the
working assumption until the owner decides; reviewed text is not changed to
match it without that decision.

**O1. Cross-chapter pointers in the body.**
- For removal: STYLE-i18n (`6b3b9445`, Sept 30, the ZFStructure review commit)
  fulfils body forward references in the chapter and allows only a recap
  pointer to the next chapter. All 13 removals in P3 named a destination or used
  its terminology.
- Against: STYLE-agda §8.3 (July owner ruling) allows "A forward pointer may name
  a destination…, never lean on its terminology". Reviewed Syntax and Prelude
  keep 16 pointers, 11 written by author passes (details in P3). `6b3b9445`
  touched Syntax and left them.
- Working assumption: STYLE-i18n governs new and edited text; use "not yet"
  statements (P26). To decide: whether a nameless, jargon-free "later" marking
  deferred meaning or purpose is allowed, and whether the existing pointers are
  pending cleanup.
- Partly decided (owner, 2026-10-16): a route's first chapter may frame the route
  with one nameless, jargon-free sentence, as ConstantMapping's "Such operations
  on formulas are the subject from here on." The existing pointers in Syntax and
  Prelude remain open.

**O2. zh brackets for chapter titles.**
- `《》`: `《基础词汇》` in Choice and Syntax. `「」` or none: `「经典逻辑的边界」`
  (Impredicativity L526), `基础词汇中介绍的` (L50). All four are agent text accepted at
  review; ja uses `「」` consistently.
- STYLE-i18n prescribes `「」` for quotation and says nothing about titles.
- No working assumption: no written rule decides. The guide no longer states
  `《》` as a rule.

**O3. `Origin` without a recap.**
- STYLE-agda §8.3: "the recap … is never skipped"; STYLE-i18n's registry
  exception lists what still applies to Origin and does not exempt the recap.
- Origin has no recap in either review, including the owner's re-review
  (`8a8a3b68`, Oct 14).
- Working assumption: every other chapter keeps a recap; Origin stays as
  reviewed until the owner decides whether the registry exception covers it.

**O4. zh rendering of "certificate".**
- Glossary: `certificate` → zh `证书`, ja `証明書`, auto-matched (owner ruling
  2026-09-12, in its notes).
- Reviewed ZFStructure (`6b3b9445:L287`, L303; author, zh-only rewrite) renders
  English "certificate(s)" as `证明`, within the `证据` → `证明` change for proof terms
  (P36).
- Working assumption: the glossary governs where the English uses the term
  "certificate"; `证明` for proof terms the English does not call certificates.

**O5. Term markers in chapter titles.**
- STYLE-i18n (`48997b85`, Sept 28 08:51): "Explicit `term-intro` or `term-ref`
  markers in a chapter heading remain available…".
- `site/GLOSSARY.md` (`2eb0bf82`, Sept 28 10:44): "Do not put either term marker
  in a chapter-level `#` title"; the same commit moved Syntax's title marker into
  L20. Both texts are current.
- Working assumption: the newer GLOSSARY.md rule governs; the STYLE-i18n
  sentence needs reconciling.

**O6. Framing and bookkeeping idiom in `Origin`'s preface.**
- P2 (guide-only; no written rule mentions metaphor) bans imagery that carries
  a mathematical idea.
- Origin keeps "a view of the destination before the journey begins" and "a
  reason for the journey" (L16, L28; zh `出发前先看见终点`; written in the review
  commit `22e5e983`) and [branch] "these principles are spent sparingly and
  accounted for" (zh `被节省地使用并逐项记账`; ja `収支が記録される`; owner series
  `49f86f13`, kept in the owner review `8a8a3b68`).
- No working assumption from a written rule. Until decided, leave Origin's
  wording as reviewed and do not extend the framing to chapter bodies.

**O7. Self-justification in Syntax's reader-questions paragraph.**
- STYLE-agda §8.3 (July owner ruling): "self-justifications… stay out of the
  text".
- Syntax `48997b85:L38`, written in the review commit: "We use an established
  approach, choosing the balance we find best suited to the set theory developed
  in this book", and "The reasons … will become clearer…". Related (inferred):
  ZFStructure `6b3b9445:L173` explains why a definition sits in `hPropView`,
  while the July ruling `2aa2d4e3` removed a placement defence.
- Working assumption: the written rule governs new text; reader-addressed
  questions themselves are allowed (P1 scope).

---

## Appendix: per-chapter notes

Chapter-only detail that supports the lessons. Lines are on `main` unless a
commit is given.

### Origin (`main` 120 lines; [branch] `8a8a3b68`)

- **Opening** (L14–23): one sentence of role and plan per language. No import
  fence.
- **`## Preface`** (L26–32): what Bedrock is and what the milestones are for; the
  method (host language wherever possible, a deep embedding only "when formulas
  themselves are the objects of study", the HIT cumulative hierarchy); and the
  boundary, stated plainly: "They motivate the project, but are not results
  claimed by this book. The purpose is to provide verified groundwork for those
  questions" (L32).
- **`## Milestones`** (L34–120): numbered theorems, each one sentence and a
  1–2-line `open import … public using` fence; on `main` each names its
  assumption; Theorem 0 is an implication chain (L58).
- **[branch]** `8a8a3b68:L30` is one argument: method; "Classical logic is not
  assumed here; it is found in double-negation sheaves"; "The set theory it
  carries is classical, while every proof about it stays constructive"; one
  sentence of assumptions (P21) and one of accounting (P20). Statements are
  bare, and the relation each names is re-exported (`isInnerModelL`, L78).
- **Survival:** 0 agent-draft prose lines on `main`; 12 of 30 prose lines on the
  branch are from `8a8a3b68`. No recap (O3).

### Base.Prelude (`main` 2602 lines)

- **Opening** L16 (object theory, metatheory and host as term-intros) and L18
  (what the chapter does; "There is no need to memorize every symbol… you can
  return here"); `## Reading guide` (L20–28), one paragraph per feature; L62 the
  single transition into mathematics.
- **Sections:** Universe levels (with `id` and `### Moving between levels`);
  Basic types; Equality and paths (owner-approved inline LaTeX for `=` versus
  `≡`; six figures); Homotopy levels; Type equivalence; Propositions (seven
  `####` logical operations in derivation order); More inductive types; Recap.
  Basic types, Propositions and More inductive types open with plan sentences.
- **Figures:** 14, all from author passes: two-panel comparisons, one panel per
  path operation, a three-panel h-level ladder, an axis comparison, the
  `fig-truncation-rec` triangle, an animated clickable fibre figure, a lookup
  table figure.
- **Survival:** polishing and post-review passes wrote about 70% of English and
  98% of Japanese prose words.
- **Passages worth adapting:** L1920–2049 (P29); L1224–1255 (motivation by
  contrast, then "To read this certificate, we first need the following
  definition"); L986 (P32); L140–150 (`Lift`: invertible on elements, one-way on
  types); L829 (legend); L2194 (`mapDec` names the insufficient half and supplies
  it); L193, L1472, L2142 (P30).
- **Known slips, not lessons:** the recap's final ";" and `Lift` bullet order; a
  sentence repeated in prose (L985) and a figure note (L1068); "`hProp` is a
  set" (L1980); bare spans from later sweeps; zh `数据`/`资料` drift (22/7, not
  glossary-controlled).

### Base.Impredicativity (`main` 531 lines)

- **Opening** (L18–33): concept and tension ending with the job (L20); the method
  argument (L22); the problem (L35–47) with a concrete impredicative `R`, ending
  with what an assumption *can* do.
- **Plan** (L49–55): "There are two distinct size requirements: finding a
  representative for each proposition, and finding one type that represents an
  entire proposition universe"; the two `##` sections follow in that order, each
  heading carrying its term-intro.
- **`## Ω-resizing`**: Definition, `fig-resizing-comparison`, goal and
  mechanism-analogy paragraphs (L287–289), the `CodedTruth` fold (`c`,
  `codedTruth`, figure paragraph with interaction and hypothesis scope, animated
  `fig-coded-truth`, `codedTruthIso` with Proof and two bulleted fences), then
  the Theorem (L499–516).
- **Recap** (L520–531): content in order, "No inhabitant has been constructed
  here", the next-chapter pointer.
- **Survival:** 16 of 25 English paragraphs new or rewritten; the opening's first
  paragraphs and the recap are accepted agent text.

### Base.Classical (`main` 491 lines) and Base.Choice (`main` 887 lines)

- **Classical:** `## Excluded middle` (`LEM`, `isPropLEM`, `lowerLEM` with
  `fig-lower-lem`); `## Ω-resizing from excluded middle` (staging paragraph,
  fold `BooleanCodes` with four Lemma+Proof pairs, bridges, Theorem,
  `fig-classical-roundtrips`, Corollary); `## Recap`. Worth adapting: L20–29
  (why the foundation stays constructive); L215–228 and L351–363 (constructive
  helpers plus one assembly).
- **Choice:** `## The principle` (three-row data table L35–40, Definition,
  `lowerSetChoice` with `fig-lower-set-choice`); `## Diaconescu's theorem`
  (Excerpt B, four figures ending with the post-proof contrast
  `fig-choice-decision`, which has in-figure trilingual groups and `h4` panel
  titles); `## Recap`.

### FOL.Syntax (`48997b85`, 328 lines)

- **Opening:** L20 the contrast with the usual question; L30 a three-step plan
  plus "What these forms mean … comes later"; L38 the reader-questions
  paragraph (O7).
- **Sections:** `## Terms` (need → names → Definition → constructors → remarks);
  `## Formulas` (precedence before the declaration, relative order only; the
  dot; two adjacent constructor fences; design remarks; `fig-quantifier-context`;
  bound/free/de Bruijn; bounded quantifiers; `¬̇_`, `⊤̇`); `## Sentences and
  parameter-free formulas` (two independent restrictions, a 2×2 table);
  `## Recap`.
- **Survival:** no agent-draft sentence survives.
- **Layout note:** the last language group (L268–328) spans a whole `##` section,
  its table and the recap, valid because no fence intervenes.
- **Known slip:** "parameter-free syntax" (L283) keeps the collective noun ruled
  out in `19794124`.

### FOL.ZFStructure (`6b3b9445`, 337 lines)

- **Opening:** L20 backward link, need and term; L22 a two-verb plan and "No
  set-theoretic axiom is assumed here."
- **Sections:** `## Carrier and relations` ("Why supply an equality
  relation…?", `ZFStructure`, `ZFStructureₕ`, a name gloss with the ℕ/< example);
  `## Proposition-valued structures` (fold `hPropView` with `### Transitive
  classes`, then the four-notation table); `## Substructures` (why a new carrier,
  `_↾_` in two fences, Excerpt E); `## Recap`.
- **Code splits** at field-group boundaries (L63–69/L79–83, L262–268/L278–284).
- **Survival:** no agent-draft sentence survives; `7b3c2a1e` and `6b3b9445`
  carry the revision.
- **Not evidence:** `36548bc4` (L127) and `124fc8d4` (L245) came after the
  review flag.
