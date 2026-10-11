# Craft lessons from Base.Classical and Base.Choice

This is the owner's prose-craft guide, a living handbook like the performance
handbook (see `dev/README.md`). Read it before writing or revising the book's
exposition, and extend it whenever the owner's own revisions teach a new
lesson. It was first written for the `research/resizing` replacement chapters,
from the two human-reviewed chapters below. It describes
`src/Base/Classical.lagda.md` (491 lines, last touched in `cc0d4a76`) and
`src/Base/Choice.lagda.md` (887 lines, last touched in `7b3c2a1e`). Both are marked
`human_reviewed: true`. Line numbers without a commit refer to these HEAD files.
`sha:Lnn` means line *nn* of `git show sha:src/Base/<File>.lagda.md`.
For comparison, the note also uses `Base.Impredicativity`, `FOL.Syntax` and
`FOL.ZFStructure`.

**Provenance.** Every commit carries the same git identity, so the authorship
below is inferred, not proved:

- **Owner-dictated, agent-typed (July 16–19).** These are the `[L1.x]` commits.
  Each carries `Co-Authored-By: Claude Fable 5`, and many bodies quote an
  "Owner review", "Owner ruling", "Owner request" or "Owner suggestion".
- **Agent drafts (Sept 7–16).** Examples are `6bad8f36` ("Write trilingual
  textbook exposition for 37 chapters"), `09f9a6ab` and `ebd81ab1`. I use
  **`ebd81ab1` (Sept 16) as the agent-draft baseline**.
- **Author polishing passes (Sept 20–29).** These are short "Refine/Polish/
  Clarify/Tighten" commits: `01d401f0`, `46fa5b5c`, `054ca97b`, `ba882397`,
  `23c0a41f`, `3fa1a454`, `55e0d9a9`, `22e5e983`, `0dec5cdf`, `01b20abd`,
  `cc0d4a76`, `939a69b2` and `7b3c2a1e`. Commit `22e5e983` (Sept 24) set
  `human_reviewed: true` for both chapters.

---

## Do / Don't (distilled)

**Do**

1. Open the chapter with the mathematical distinction or question. Follow it with
   one sentence of plan ("We formulate…, show…, and prove…").
2. Give every declaration a localized statement label that names the Agda
   identifier, and put the proof idea in a `**Proof**` paragraph or in the
   statement sentence itself.
3. Narrate a proof as a goal-directed walk: "Let … be given, and fix …",
   "Split on …", "so the goal becomes …", "Thus … in both cases."
4. Stage a construction inside a private submodule. Use the submodule to keep the
   constructive helpers apart from the single point where the assumption is used,
   and say so explicitly ("Excluded middle has only one remaining role").
5. Replace step lists with figures when the steps move data between types.
   Put a paragraph containing `in the figure`, `图中的` or `図中の` before the
   figure to name every symbol it shows.
6. Use a short table when the reader must compare parallel data (rows of
   arguments, cases of an outcome). Give each table a caption line.
7. Write every inline Agda fragment as one complete `` `…`{.Agda} `` span, bound
   variables included.
8. After the formal proof, add a reflection on the tempting shortcut if one exists
   (Choice L751).
9. Prefer curated vocabulary (`mapDec`, `isPropDec`, `isSetClass`) over bespoke
   helpers, and inline any name with only one consumer.
10. Name things by what they are: `LEM→ΩResizing`, `SetChoice→LEM`,
    `quotientPath≃P`, `ℓ₁ ℓ₂`, and hats (`x̂`, `b̂`) for lifted or code-level
    variables.
11. Introduce a library theorem once, saying what it states. After that, refer
    to it by its mathematical name ("the isomorphism theorem").
12. If the prose has to apologize for a definition, change the definition
    (`SetChoice` became set-valued in `55e0d9a9`).

**Don't**

1. Write defensive, meta or rhetorical sentences such as "Two warnings keep the
   picture honest", "Note the strength…", "The order of ideas matters",
   "Nothing here claims…".
2. Use metaphors or calques, for example `有牙齿`, the "wallet", `戏法` or `泄密者`,
   the "dictionary", or the `glue`/`unglue` names.
3. Point forward to later chapters in the body or the opening. The only
   permitted cross-chapter preview is a recap pointer to the next chapter.
4. Narrate import blocks ("The proof uses three concrete pieces…"). Also do not
   re-explain Agda mechanics that an earlier chapter already taught (`01b20abd`).
5. Stack empty parallel labels, hide lemmas in "Optional:" disclosures, or write
   `∎` by hand.
6. Draw a square diagram that repeats the codomain and adds an `id` arrow. Draw
   the triangle instead.
7. End a figure or table caption with a period. Do not use "diagram" where the
   lint-recognized "figure" applies.
8. Use inline LaTeX outside a figure-explanation paragraph. Do not use em dashes,
   or です・ます in Japanese.
9. Use alternative notation when the plain form works (`Path Glued [ true ]
   [ false ]` became `[ true ] ≡ [ false ]`; `Σ[ b ∈ Bool ]` became
   `Σ[ b ∶ Bool ]`).
10. Write vague level paraphrases ("lower its universe level"). State the actual
    implication instead.

---

## 1. Chapter architecture

### Opening

Both chapters use the standard unparameterized frame. The fences are:

1. OPTIONS and `module` (L1–4).
2. The title-only language group (L6–12).
3. One fence with every project import. Classical L14–18: `Base.Prelude` plus
   `Base.Impredicativity using ( Resizing; ΩResizing; ΩResizing→Resizing )`.
   Choice L14–17: `Base.Prelude` plus `Base.Classical using ( LEM )`.

No Cubical import appears in the header. Cubical imports sit beside their use
(Choice L240–244, L469, L680).

The opening exposition does three jobs, briefly:

- **Classical L20–29** gives the reason for the book's constructive foundation:
  "Keeping the ambient foundation constructive makes the boundary of classical
  reasoning visible… If classical logic were built into the ambient theory from
  the outset, the statements themselves would no longer reveal that distinction."
- **Classical L31–46** names the inherited question. The previous chapter's two
  open problems become a two-item bullet list, each item ending with a question
  mark ("Propositional resizing: given `P : hProp ℓ₁`, can we find…?").
- **Choice L21** is one paragraph. It states the distinction (`∥ B x ∥₁` versus
  `∥ ((x : X) → B x) ∥₁`), then a three-verb plan: "We formulate this principle…,
  show that choice at one universe level higher implies choice at the current
  level, and prove that choice implies excluded middle."

`Impredicativity` (opening paragraphs) and `ZFStructure` ("The preceding chapter
told us which claims about sets can be written, but not what would make one
true") follow the same pattern: a link to the previous chapter, the question,
then the plan.

### Section sequence

- **Classical:**
  1. `## Excluded middle`: Definition `LEM`, Fact `isPropLEM`, Lemma `lowerLEM`
     with a figure.
  2. `## Ω-resizing from excluded middle`: motivation, a code-type explanation,
     a staging paragraph, a fold `BooleanCodes` holding four Lemma+Proof pairs,
     two bridging paragraphs, the Theorem, a round-trip figure and the Corollary.
  3. `## Recap`.
- **Choice:**
  1. `## The principle`: a table of three kinds of data, Definition, a
     consequence paragraph, and Lemma `lowerSetChoice` with figure and table.
  2. `## Diaconescu's theorem`: a motivating question, an outer fold
     `Diaconescu` (Constructions and Lemmas, a figure, an inner fold `_` over
     `g`, a figure, Construction `decide` with a table), a factorization
     figure, **Theorem (Diaconescu)**, and a post-proof contrast figure.
  3. `## Recap`.

### Motivation, definitions, statements, proofs, recap

- **Motivation precedes the label.** Classical L197–223 has three paragraphs
  before the fold: what the classifier must be, why the code type is
  `Lift {ℓ-zero} {ℓ₂} Bool`, and "The construction has two stages…". Choice
  L202 opens the theorem section with a question.
- **The statement comes before its code.** `**Lemma** (`name`{.Agda})` is
  followed by a fence that holds only the signature (Classical L107–109,
  L246–248, L374–376; Choice L93–95). Then `**Proof**` and the clauses follow.
  Tiny lemmas put the proof idea in the statement sentence and use no Proof
  label (Choice L294 `~-refl`: "The diagonal entries have the inhabitant
  `tt*`, which proves reflexivity").
- **The main theorem comes last.** In both chapters the headline theorem is
  stated after its private machinery. It needs only a one-to-three-sentence
  proof (Classical L367–391; Choice L731–747: "Apply `rec₁ …` to
  `merePicker sc`. Since `P` was arbitrary, the result is `LEM ℓ`.").
- **The recap** (Classical L480–482, Choice L876–878) is one paragraph.
  It lists the established results by Agda name, in order, and ends with a
  "Thus…" sentence that answers the opening question ("Thus one source-level
  assumption of excluded middle resolves both size questions posed at the
  beginning of the chapter"). Neither recap previews a later chapter.
  `Impredicativity` ("The classical chapter derives both principles…") and
  `ZFStructure` ("The next chapter uses…") use the permitted one-sentence
  pointer to the next chapter.

### Backward and forward references

- **Backward references** are concrete:
  - "the two smallness questions left open in the preceding chapter" (Classical
    L32);
  - "the previously introduced type `Bool`" (L199);
  - "The preceding chapter encoded a proposition by a boolean after obtaining a
    decision. Here the order is reversed" (Choice L202);
  - a link to a specific figure anchor:
    `[factorization through truncation shown in the Prelude](Base.Prelude.html#fig-truncation-rec)`
    (Choice L689).
- **Forward references** stay inside the chapter: "The two panels below…"
  (Classical L114), "We will later eliminate the truncation…" (Choice L502).
  One vague survivor is "The downward instance used later" (Classical L359);
  avoid copying it.

## 2. Reusable markup and styles

| Construct | Minimal template (copied) | Use when |
| --- | --- | --- |
| Language group | `<!--en-->` … `<!--zh-->` … `<!--ja-->` … `<!--/-->` (Classical L20–29) | Every heading and paragraph. Never put Agda inside a group. |
| Statement label | `**Definition** (`LEM`{.Agda}) We write `LEM ℓ`{.Agda} for…` (L53); also `**Fact**`, `**Lemma**`, `**Construction**`, `**Corollary**`; zh `定义/事实/引理/构造/推论`; ja `定義/事実/補題/構成/系` | Each declaration with exposition. The label encloses at least one fence. |
| Named theorem | `**Theorem (Diaconescu)** (`SetChoice→LEM`{.Agda})`; zh and ja `**定理 (Diaconescu)**` (Choice L731/735/739) | A theorem with a common name |
| Proof label | `**Proof** Split on `d`{.Agda}. If…` (Classical L304) | The argument must contain code after the label |
| Grouped construction | `**Construction** (`b₀`{.Agda} `b₁`{.Agda})` + one bullet per name, same order (Choice L521–524, L547–550) | Parallel definitions in one fence, never stacked empty labels |
| Term introduction | `[set quotient]{.term-intro #set-quotient}` (Choice L233); `[mere existence]{.term-ref #mere-existence}` (L80) | First formal use of a glossary reader term, and later explicit references |
| Margin note | `<span class="prose-annotation-target">family … whose values `B x`{.Agda} are h-sets</span><aside class="prose-annotation-note">This is the set-valued form…</aside>` (Choice L42) | A brief qualification attached to a definition |
| Inline Agda | `` `Dec ⟨ P ⟩`{.Agda} ``, `` `d = yes p`{.Agda} ``, `` `λ ()`{.Agda} `` | Every Agda fragment, including variables and whole goals |
| Italic gloss | `The name `inh`{.Agda} abbreviates *inhabited*` (Choice L98) | A one-word gloss. Rare. |
| Bulleted questions | `- Propositional resizing: given…?` (Classical L34–35) | Inherited open questions in the opening |
| Prose table | `\| Boolean comparison \| Decision of `P`{.Agda} \|` + rows + `: Each Boolean comparison outcome yields…` (Choice L647–651) | Comparison of parallel data. Short cells, caption line, no final period. |
| Submodule fold | `<details open class="submodule-fold">` / `<summary class="submodule-fold-heading">` + one-line `private module X … where` fence / `<div class="submodule-fold-content">` (Classical L230–236, L347–348) | Every private helper module, at most two levels deep (Choice L224 outer, L512 inner) |
| Local open | `where open BooleanCodes` (Classical L391), `where open Diaconescu P` (Choice L747) | Use the helpers only at the theorem |
| Display math | `$$\operatorname{yes}\,\hat x$$` | Used **only inside figures** in these chapters. No prose display math. |
| Figure | `<figure class="book-diagram …" id="fig-…" aria-describedby="fig-…-caption"><div class="diagram-framed">…</div><figcaption id="fig-…-caption"><!--en-->…<!--/--></figcaption></figure>` | See §3 |
| In-figure language groups | `<!--en--><h4>Separate existence at each point</h4><!--zh--><h4>逐点分别存在</h4>…` (Choice L772–778) | Text that lives inside a figure |

These chapters use no callouts, single-line code displays (one was removed after
`a22ca5cd`), preview directives, `###` headings or prose display math.
`ZFStructure` adds `###` subsections and `**bold**` for a structural notion that
has no glossary entry.

## 3. Figures and diagrams

All figures are hand-written HTML with inline SVG (`viewBox`). They use the
shared role classes (`diagram-space-shape`, `diagram-point`, `diagram-path`,
`diagram-map-line`/`diagram-map-tip`), and KaTeX labels in absolutely
positioned `span.path-label` elements (`left`/`top` percentages are the only
inline styles). No TikZ is used.

| Figure (lines) | Depicts | Build | Caption (en) |
| --- | --- | --- | --- |
| `fig-lower-lem` (Classical L132–192) | Two panels for the `yes`/`no` branches of `lowerLEM`: `Lift⟨P⟩` box above `⟨P⟩`. `lower` points down in the left panel; `lift p` points up in the right. | `figure.compare` + `figure.compact-map` (`type-comparison-panels`, `section.type-comparison-panel`, `diagram-compact-stage`). Display math above and below each stage gives the input and output decision. | "A positive decision sends its proof downward by `lower`. A negative decision refutes a hypothetical `p : ⟨ P ⟩` by sending it upward with `lift` and applying `np`" |
| `fig-classical-roundtrips` (L403–455) | Two identical triangles, `P ↦ E(P) ↦ D(E(P))` and `b ↦ D(b) ↦ E(D(b))`. Each closes with a blue path labelled `secB`/`retrB`. | `figure.roundtrips` (`classical-roundtrips`). Mirrored geometry; no frame. | "Encoding and decoding are inverse up to paths. Excluded middle supplies the decisions in $E$; with explicit decisions, encoding, decoding and both round-trip laws are constructive" |
| `fig-lower-set-choice` (Choice L105–147) | Up, then across, then down: premise → lifted premise → (by `sc`) lifted conclusion → goal. A legend defines `B̂`. | Instance layout `choice-lift-*` in `site/static/bedrock-diagrams.css`. Wide and narrow arrow variants. | "How higher-level choice yields choice at the original level: lift the input, apply the choice principle, then return the result to the original level" |
| `fig-choice-gluing` (L392–441) | The header `([true] ≡ [false]) ≃ ⟨P⟩`. Left: `p : ⟨P⟩`, with the path `e⁻¹(p)` drawn in `Glued`. Right: `n : ¬⟨P⟩`, with two unconnected points. | `figure.compare` + `figure.paths` | "On the left, the inverse of $e$ supplies a path. On the right, $e$ would turn any connecting path into a proof contradicted by `n`" |
| `fig-choice-agreement` (L576–642) | Left: the composite path `[true]–[b₀]–[b₁]–[false]` built from `sym(s₀)`, `cong [-] q` and `s₁`. Right: `e⁻¹(p)` in `Glued`, mapped down by `x ↦ g(x).fst` to `b₀`, `b₁` in `Bool`. | `figure.compare` + `figure.paths` + `figure.path-map` | "On the left, $e$ sends the composite path to a proof of `P`. On the right, the selected boolean varies along $e^{-1}(p)$, giving agreement" |
| `fig-choice-truncation` (L696–728) | A triangle `G → ‖G‖₁ → Dec⟨P⟩` with the diagonal `decide` | `figure.factorization-math`, reused from Prelude `fig-truncation-rec` and linked from the prose | "Choice supplies an element of $\|G\|_1$; the right-hand function returns a decision of `P`" |
| `fig-choice-decision` (L758–872) | A post-proof contrast. Premise: "If P holds, the quotient has a path". The left column shows separate pointwise picks, judged "not a function on the quotient". A `SetChoice` bridge leads to the right column: one function `f`, with `cong f p`, giving `b₀ ≡ b₁ ⟺ P`. | Instance layout `choice-contrast-*`, with in-figure trilingual groups and `h4` panel titles | "One function sends the path between quotient points to a path between its Boolean outputs; the resulting decision is a proposition, so it can leave the outer truncation" |

**Captions** are one or two clauses that state the takeaway. They use the
semicolon as a hinge and have no final period (lint since `cc0d4a76`). A caption
never introduces the next topic.

**Explanation paragraphs.** The paragraph before a figure is where its
abbreviations are fixed, and it contains the lint-recognized phrase:

- Classical L396: "The two round-trip laws close the two triangles in the figure
  below. Fix `lem : LEM ℓ₁`, abbreviate the code type … by $B$, and write
  $E(P) := …$ and $D := \operatorname{decodeB}$."
- Choice L385: "In the figure, write $e$ for `quotientPath≃P`…".
- Choice L549: "Write $s_0$ and $s_1$ in the figure for `g [ true ] .snd`…".
- Choice L689: "In the figure, $G$ abbreviates the type `(x : Glued) → Pick x`."

The zh and ja paragraphs open with 图中的 and 図中の (L398/400, L387/389).
Inline LaTeX appears only in these paragraphs and inside figures.

**What makes the figures effective**

- Each shows a transport of data between types, with mirrored panel geometry.
- Arrowheads mark functions only. Paths are blue with white endpoints.
- Hypotheses are stated before the figure ("…without presuming that either has
  already been obtained", Choice L385).
- Figures follow the code they illustrate and precede prose, because a fence may
  not follow a figure (`fig-choice-agreement` sits between the inner fold and
  the `decide` paragraph).

## 4. Proof in natural language

Granularity: every fence has 1–5 nonempty lines (Classical
`[2,3,2,1,1,1,3,1,1,2,1,2,2,2,3,4,1,5,2]`; Choice median 3, max 5). Each fence
gets one paragraph, or one statement plus one Proof. Proof prose names the
**goal after each case split** and names each intermediate object before using
it.

**Excerpt A: lowerLEM (Classical L112–129).**

> **Proof** Let `lem : LEM (ℓ-suc ℓ)` be given, and fix `P : hProp ℓ`. *[sets
> the context]* The hypothesis cannot decide `P` directly because it expects a
> proposition at level `ℓ-suc ℓ`. *[names the obstacle]* We therefore form the
> higher-level proposition whose underlying type is `Lift ⟨ P ⟩`; its
> propositionhood certificate is `isOfHLevelLift 1 ⟨ P ⟩isProp`. *[names the
> intermediate object, both components]* … The two panels below show how to turn
> that decision into `Dec ⟨ P ⟩`. *[hands the per-branch detail to the figure]*
> … The function `mapDec` assembles these conversions. *[names the combinator
> that the 3-line code applies]*

Before polishing this used where-helpers `lifted` and `fromLifted`, with three
paragraphs (`ebd81ab1:L115–143`). The author replaced them with `mapDec` and a
figure.

**Excerpt B: staging Diaconescu (Choice L202–747).** The argument is split into
stages, each with its own sentence of purpose:

1. **Question and reversal** (L202): "we construct a quotient from the
   proposition without deciding it, and choice will supply the booleans whose
   comparison gives the decision."
2. **Scope** (L217): the private submodule fixes an arbitrary `P`.
3. **Tools, stated by content** (L233). This paragraph says what
   `isEquivRel→effectiveIso` asserts; later text says "the isomorphism theorem".
4. **Constructions with intent**: `_~_` ("Thus `P` controls whether the two
   different booleans are related"), then `Glued` ("We want to characterize
   paths…").
5. **Verification lemmas**, one fence each. `~-trans` is split by case group
   (L326, L340).
6. **The key equivalence** `quotientPath≃P`, then its figure.
7. **The family to choose from**: `Pick`, its set-ness and pointwise
   inhabitation. "This is the only application of choice within the argument
   for `P`" (L488).
8. **A scoped temporary supposition** (L502): "temporarily suppose an actual
   `g`… no global choice function has been assumed."
9. **The decision as a table** (L647–653).
10. **Leaving the truncation** (L689) via the linked Prelude factorization.
11. **The theorem** in two sentences (L731–733).
12. **Reflection** on the tempting shortcut (L751).

**Excerpt C: case narration (Classical L332, retrB).**

> Split on `b̂` and then on `d`, giving four cases. If `b̂ = lift true`, decoding
> returns `⊤`. A proof selects `lift true` again, so the equality is `refl`; a
> refutation is impossible because applying it to `tt*` produces an element of
> `⊥₀`. If `b̂ = lift false`… Thus encoding after decoding recovers the original
> code in every possible case.

Pattern: an announcement with a count, then per-case "computation → reason the
goal closes", then a closing "Thus" sentence that restates the lemma in words.
`secB`, `encodeB` and `decodeB` use the same shape. Their Proofs are parallel
sentence by sentence ("Inspect the supplied decision/code… Both branches
discard… Because…, encoding/decoding uses no excluded middle").

## 5. Code–prose interleaving

- **One passage, one fence.** Each paragraph promises exactly what the next
  fence delivers: the signature after a statement, the clauses after a Proof.
  Splits fall at meaning boundaries: signature | clauses, case group | case
  group. In the draft they fell at mechanical ones; `ebd81ab1` put `~-sym`'s
  signature at the end of the `~-refl` fence and split `fromDec` across fences.
- **Short theorems** keep the signature and definition together (Corollary,
  Classical L473–476, merged in `0dec5cdf`).
- **Helper modules are introduced by their role**, not their syntax:
  - Classical L223: "We collect these four auxiliary results in the private
    module `BooleanCodes`; none uses excluded middle."
  - Choice L217: one sentence. Agda-mechanics details already taught in
    Impredicativity were cut in `01b20abd`.
  - New syntax is explained once, where it first appears: L502 "`_` means the
    module itself needs no name".
- **Bridge paragraphs after a fold** turn the lemmas into the theorem's
  requirements. Classical L351: "The two round-trip laws show that…"; L359:
  "Excluded middle has only one remaining role…".
- **Proof-local imports** go in `where` (Choice L468–470, L679–681) or at the
  top of a fold with a term-intro paragraph (L233–244).
- **Tables and figures as code commentary.** Choice L161: "The Agda block brings
  the figure and table together… The complete expression has the type shown as
  the goal at the bottom of the figure."

## 6. Voice and tone

**English.**

- Sentences have a median of about 15 words and a 90th percentile of about 27,
  counting each inline code span as one word.
- The voice is declarative, first-person plural and in the present tense.
- Recurring forms:
  - "We write `X` for…, and define it as the dependent function below."
  - "We read `hasSize ℓ₂ P` as saying that…"
  - "Let … be given, and fix …."
  - "Split on …"
  - "so the goal becomes …"
  - "It remains to…"
  - "Conversely,…"
  - "Since `P` was arbitrary, the result is…"
  - "Thus…" to close.
- Terminology: proposition universe, underlying type, propositionhood
  certificate, decision/refutation, code/label, round-trip laws, source/target
  level, mere existence, quotient point, representative, distinguished points,
  fibre (British spelling).

**Chinese.**

- Register: plain academic 书面语.
- Recurring forms:
  - 我们把「等级 `ℓ` 的排中律」记作 `LEM ℓ`，并将其定义为以下依值函数
  - 给定…，并固定…
  - 对 `d` 分情形。若…，所以目标化为…
  - 因此在两种情形下…
  - 接下来要…
  - 反过来，
  - 由于 `P` 任意，得到的正是…
- Punctuation: full-width `，；：`, `「」` quotes, and half-width parentheses with
  outer spaces (`**定理 (Diaconescu)**`). Chapter titles go in `《》`
  (`《基础词汇》`).
- Glossary renderings: `命题降级`, `命题宇宙降级`, `仅仅存在`, `集合商`, `往返律`,
  `依值函数`, `类型等价`, `底层类型`, `证书`.

**Japanese.**

- Register: `である体` throughout (unified in `054ca97b`, which converted every
  `です・ます` sentence). Volitional forms appear for the reader's own walk:
  `「振り返ろう」`, `「たどってみよう」` (L755).
- Recurring forms:
  - ここでは「レベル `ℓ` での排中律」を `LEM ℓ` と表し、次の依存関数として定義する
  - …が与えられたとし、…を固定する
  - …について場合分けする
  - …ため、ゴールは…となる
  - したがって
  - すなわち
  - …にほかならない
  - …すればよい
- Chapter titles go in `「」` (`「基礎語彙」`). Glossary renderings: `命題リサイズ`,
  `命題宇宙リサイズ`, `単なる存在`, `往復則`, `依存関数`, `型同値`, `基礎型`.
- Translation is not word for word: `抬升/持ち上げ`, `反驳/反証`, `编码/符号化`.

**Avoided in all three languages:** metaphor, rhetorical emphasis, "Note
that…", em dashes, input-method talk, announcements of conventions,
library-centric phrasing ("the library's isomorphism theorem" became "the
isomorphism theorem" in `939a69b2`), and claims of novelty or difficulty ("From
a constructive viewpoint this conclusion is far from evident", `ebd81ab1`
Choice L139).

## 7. The author's revision preferences

The counts below compare the agent draft (`ebd81ab1`) with HEAD, unless a
pattern is attributed to a July owner ruling. "Codified" names the commit that
added the corresponding rule to `site/STYLE-*.md`, the glossary or the Outcrop
docs.

### P1. Delete defensive, meta and rhetorical sentences. Strong: 15 found, 0 survive.

- Classical (`ebd81ab1`):
  - L73 "The level index is not decoration: it says…" (deleted in
    `054ca97b`).
  - L149 "Two warnings keep the picture honest." It survived until
    `054ca97b` and `ba882397`; HEAD L215 now states the content plainly:
    "The labels are codes, not themselves propositions in `hProp ℓ₁`."
  - Also L85, L98, L181, L239 and L284 ("This is a size statement about
    levels, not a claim that…").
- Choice (`ebd81ab1`): L85, L139, L188, L196, L309, L325, L409 and L417 ("The
  order of ideas matters: the case split…"). All were deleted or recast as
  plain content (HEAD L80: "The truncation moves outside the dependent function
  type; it does not disappear.").
- **Principle:** state the content; never comment on the text, defend it or
  dramatize it.
- **Codified:** "Prose teaches, it never defends" (`6d27218e`, July owner
  ruling); "the convention is followed, not announced" (`19ac9f2d`).

### P2. Replace metaphor, calque and literary wording with standard terms. Strong: 12 or more tokens.

- `92702567` (owner): `有牙齿` → `有实实在在的后果` ("calqued… reads as
  translationese").
- `d2b2efc9` (owner): `"wallet/钱包"` → `"packed into one interface/打包"`.
- `35ce4b62` (owner): `认领` → `选取` ("standard mathematical word… shares its
  word family with `选择公理`").
- The July zh draft of Choice (`b3adacde`) contained `戏法`, `经典兔子从哪顶帽子里蹦出`,
  `泄密者`, `粘合关系点头`, `兑付`, `盲目地选取` and `词典` (×3). The English
  `ebd81ab1:L285` "Together they form a dictionary". All are absent at HEAD.
  The `glue`/`unglue` names became `quotientPath≃P` with $e$, $e^{-1}$
  (`3fa1a454`).
- **Principle:** standard mathematical vocabulary in each language; figures,
  not imagery, carry intuition.

### P3. Remove cross-chapter forward references. 4 removed, 1 vague survivor.

- `ebd81ab1` Classical L321 (recap): "The cumulative-hierarchy chapters use the
  downward instance…; power set uses its classifier…".
- `ebd81ab1` Choice L8: "The model chapter draws on this twice…".
- `ebd81ab1` Choice L436 (recap): "The model chapter uses one
  `SetChoice (ℓ-suc ℓ)` instance in two ways…".
- These were removed by `46fa5b5c`–`22e5e983`. HEAD recaps end on the chapter's
  own question.
- **Codified:** "Forward references in the body must be fulfilled within the
  same chapter. Cross-chapter previews belong only in the closing recap and may
  point only to the immediately following chapter" (STYLE-i18n, `6b3b9445`,
  Sept 30), with the older STYLE-agda §8 "No forward jargon".

### P4. Stop narrating imports; centralize vocabulary; import where used. Strong: 7.

- `ebd81ab1` Classical L43 "What it means to decide a proposition must be fixed
  before anything is proved…" and L58 "Smallness compares propositions through
  sameness…".
- `ebd81ab1` Choice L39 "…it uses three concrete pieces", L55 and L71.
- `3fa1a454` Choice L37 "The final step compares… with decidable equality
  `_≟_`".
- `ba882397` Classical L156 "We import precisely these three names here".
- At HEAD, `Bool`, `Dec`, `mapDec` and `isOfHLevelLift` come from the Prelude
  ("the previously introduced type `Bool`", L199), and `_≟_` moved into
  `decide`'s `where`.
- **Codified:** Prelude curation list (STYLE-agda, `3fa1a454`); header import
  layout (`22e5e983`); TEACHING "do not narrate imports or file order".

### P5. Scaffold with statement labels; group parallel names. Strong: Classical 0 → 9 labels and 8 Proofs; Choice 0 → 18 labels.

- `ebd81ab1` had no labels; it opened paragraphs with "Applications need
  excluded middle at more than one level…".
- `054ca97b` introduced `**Definition** (`LEM`{.Agda})`, `**Fact**` and
  `**Proof**`. `ba882397` added Theorem and Corollary. `23c0a41f` turned the
  classifier into four Lemma/Proof pairs. `55e0d9a9` labelled every Diaconescu
  helper.
- `22e5e983` merged the separate `**Construction** (`b₀`{.Agda})` and
  `(`b₁`{.Agda})` labels, and the two agreement Lemmas, into grouped
  Constructions with bullets.
- **Principle:** a reader skimming labels should see the logical skeleton.
- **Codified:** STYLE-i18n statement labels (`054ca97b`, `ba882397`); "Do not
  stack empty parallel statement labels" (`dfb45625`); `∎` first added then
  replaced by compiler QED (`dfb45625`).

### P6. Change code for exposition: inline one-consumer helpers, use curated combinators, strengthen statements. Strong: 8.

- `lowerLEM`: `lifted` + `fromLifted` (`ebd81ab1:L115–143`, 3 fences) became a
  3-line `mapDec` clause.
- `decide`: `fromDec` became `mapDec` (`054ca97b`).
- `decideIsProp` (named lemma, `3fa1a454:L602`) became the inline
  `isPropDec ⟨ P ⟩isProp` (`0dec5cdf`).
- `glue`/`unglue` became the single equivalence `quotientPath≃P` (`3fa1a454`).
- `isSetΣSndProp` became `isSetClass` (`7b3c2a1e`).
- `LEM` was redefined via `Dec` instead of `⊎ … → ⊥` (`054ca97b`).
- `isPropLEM` was added as a Fact (`054ca97b`).
- `SetChoice` gained `isSet (B x)` (`55e0d9a9`); see P11.
- July precedent `c12f97b2` (owner): "the prose promised `Lift Bool ≃ hProp ℓ`
  while the code delivered the weaker Σ… The direct statement is strictly more
  informative and matches the prose."
- `608518ee` adopted the owner's own four-entry relation table: "Net: shorter,
  and every remaining line is content."
- **Codified:** "A name with zero or one consumer is inlined" (STYLE-agda §3).

### P7. Rename for meaning and notation. Moderate: 7.

- `lem→ΩResizing` and `lem→resizing` → `LEM→ΩResizing`, `LEM→Resizing`
  (`55e0d9a9`).
- `choice→lem` → `SetChoice→LEM` (`55e0d9a9`).
- `𝒰 𝒱` → `ℓ₁ ℓ₂` (`46fa5b5c`).
- `x`, `b` → `x̂`, `b̂` for lifted or code-level variables (`0dec5cdf`).
- `Σ[ b ∈ Bool ]` → `Σ[ b ∶ Bool ]` (`0dec5cdf`).
- "Set-level choice" → "choice for set-valued families" (`55e0d9a9`).
- **Principle:** names say what a thing is, and match the statement's own types.
- **Codified:** the `Σ[∶]` rule in STYLE-agda (`0dec5cdf`); glossary
  `set-valued-choice` (`55e0d9a9`).

### P8. Terminology replacement via the glossary. Strong: every occurrence.

- "inverse laws" → "round-trip laws" (`3fa1a454`): the English draft <!-- glossary-ignore -->
  `ebd81ab1` had 8 occurrences, HEAD has 0. Glossary `round-trip-law` lists
  `avoid = ["en:inverse law", …]` (`7b5b8de6`).
- "the library's isomorphism theorem" → "the isomorphism theorem"
  (`939a69b2`).
- "lower its universe level" → "show that choice at one universe level higher
  implies choice at the current level" (`a22ca5cd`, in all three languages).
- The zh draft's 抬高 → 抬升 (`530c0118`).
- The Japanese register was converted wholesale (`054ca97b`).
- **Principle:** one rendering per concept, fixed centrally, and precise
  implications instead of informal paraphrase.

### P9. Reorder for the reader's logic. Moderate: 5.

- **Encode before decode** (`23c0a41f`): construction order follows the data
  flow from a decision.
- **Theorem after machinery.** `3fa1a454:L189` stated `**Theorem**
  (`choice→lem`)` first and made the whole module its Proof. `55e0d9a9` moved
  the theorem after the private module.
- **Tempting shortcut moved from mid-proof to reflection.** "Why not simply
  choose `true` at `[ true ]`…" (`3fa1a454:L444`, before `g` was introduced)
  became the closing reflection plus a contrast figure (`939a69b2`, HEAD
  L751–872).
- **Opening rewritten** (`46fa5b5c`): the reason for constructivity comes first,
  then the two inherited questions as bullets.
- **Library theorem's content moved to its import paragraph** (`939a69b2`, L233).
- **Principle:** a question appears when the reader can appreciate its answer;
  the headline statement comes once its ingredients are named.

### P10. Replace prose lists, ASCII diagrams and "optional" disclosures with figures and tables. Strong: +7 figures, +3 tables, 1 disclosure removed.

- Before `3fa1a454`, `lowerLEM` used a two-bullet case list ("A proof
  `x : Lift ⟨ P ⟩` yields…", `23c0a41f:L116`). It became `fig-lower-lem`.
- A KaTeX `array` square diagram with an `id` arrow (`3fa1a454:L620`) became
  the triangle `fig-choice-truncation`. Codified as "draw a triangle; do not
  repeat the codomain" (`55e0d9a9`).
- `<details class="optional-reading">` "Optional: the quotient relation
  satisfies the required laws" (`3fa1a454:L236`) became labelled lemmas inside
  the fold (`55e0d9a9`). Codified: "The removed `prose.disclosure` convention is
  not part of this dialect" (RENDERER-MARKDOWN).
- "in the diagram(s)" → "in the figure": Choice changed in `778ef5a6` together
  with the rule, and Classical in `0dec5cdf`.
- Caption periods were dropped (`cc0d4a76`, codified the same day).
- **Principle:** visual and tabular forms carry structure; nothing is optional
  reading; figure vocabulary is lint-checked.

### P11. When prose has to apologize, change the mathematics. Moderate: 3 (plus 2 in July).

- The `3fa1a454` margin note *defended* a missing hypothesis: "No
  `isSet (B x)` hypothesis is imposed. We follow the displayed definition…".
- `55e0d9a9` added `isSet (B x)` to `SetChoice`. The note now gives a
  mathematical reason: "This is the set-valued form of choice in the HoTT Book.
  Allowing arbitrary values is a stronger principle… Neither use in this book
  needs that extra strength."
- `55e0d9a9` removed `Path Glued …` ("another notation for…", `3fa1a454`),
  which had needed an explanatory sentence.
- July: `63f4b9fa` ("the encoding direction cannot be written outright"
  contradicted the code) and `c12f97b2`.
- **Principle:** prose and code must agree literally; fix the side that is
  wrong.

### P12. Tighten repeated or over-explained mechanics. Moderate: 4.

- `01b20abd`: a 4-sentence explanation of parameterized submodules ("As in an
  ordinary proof… `{ℓ}` is its implicit universe-level parameter… `private`
  only keeps…", `0dec5cdf:L217`) became 2 sentences. Impredicativity's
  `CodedTruth` paragraph had already taught it.
- `23c0a41f` merged the overlapping paragraphs about the code type and the
  `⊤`/`⊥` representatives into one (L215).
- `a22ca5cd` removed "Every additional principle remains an explicit
  hypothesis", which repeated Classical.
- `0dec5cdf` deleted the `decideIsProp` paragraph that explained `isPropDec`
  case by case.
- **Codified:** STYLE-i18n "Explain Agda syntax where the learner needs it,
  without repeating language-setup lessons"; "introductions and local
  explanations should complement each other rather than repeat".

### P13. Inline code and math hygiene. Strong.

- Bare backtick spans went from 60 to 0 (Classical) and from 170 to 0 (Choice).
- Inline `$…$` survives only in figure-explanation paragraphs.
- **Codified:** "Every inline code span that uses Agda notation carries
  `{.Agda}`" (`3fa1a454`); inline-math policy and figure wording (`778ef5a6`).
  Classical and Choice are named among the "first four chapters [that] stay
  strict".

### P14. Trilingual alignment. Strong: every polishing commit edits all three routes.

- Opening summaries were realigned in zh and ja to the new English
  (`a22ca5cd`).
- Bullet lists, tables, captions and in-figure text are present in all three
  languages.
- Japanese gained missing content rather than summaries.
- **Codified:** "Each language must retain the mathematical substance of the
  whole passage" (STYLE-i18n).

### What the author adds

Across these chapters and the comparison chapters (Impredicativity,
ZFStructure, FOL.Syntax `48997b85`), the author adds:

- **Motivating questions**: Choice L202 and L751. ZFStructure has four ("Why
  supply an equality relation…?", "How should the two relations act…?").
  Syntax's `48997b85` added a paragraph of reader questions.
- **Explicit role accounting** for hypotheses: "This is the only application of
  choice"; "Excluded middle has only one remaining role".
- **Glosses for opaque names**: `inh` abbreviates *inhabited*.
- **Anchored links** to earlier figures.
- **Margin notes** that give scope reasons.
- **Figures** for every lift/lower or path argument.
- **A post-proof reflection** (`939a69b2`).

## 8. Checklist for the replacement chapters

**Frame**

1. Use the exact OPTIONS/module fence, a title-only trilingual group, and one
   project-import fence. Keep Cubical imports out of the header.
2. Write an opening paragraph that states the distinction. For the new chapter:
   external LEM is not available, but null (¬¬-sheaf) propositions behave
   classically internally. Follow it with a one-sentence plan of three verbs.
3. List the inherited question(s) from the preceding chapter as bullets ending
   in "?".
4. Use `##` sections in this order: notion, then main construction, then
   theorem, then `## Recap`. The recap names results in order, answers the
   opening question with "Thus…", and points at most to the next chapter.

**Statements and proofs**

5. Every declaration gets a localized label with its Agda name. Group parallel
   definitions as `**Construction** (`a`{.Agda} `b`{.Agda})` with bullets.
6. Put signature-only fences after statements. Clauses follow a `**Proof**`
   that names the goal after each split and ends with "Thus…".
7. Put helpers in a `private module` fold (at most two levels). Say what the
   module fixes and that the helpers use no extra assumption. Use the assumption
   (`ΩResizing`, or the sheaf/null modality) only at assembly, and write a
   sentence that says so.
8. State the headline theorem after its machinery, with a 1–3 sentence proof
   and `where open M …`.
9. Keep fences to 1–5 nonempty lines. Split at signature or case-group
   boundaries, never mid-clause.
10. Inline one-consumer helpers. Prefer Prelude vocabulary. Check that the prose
    promise equals the code's type.

**Prose**

11. No "Note that", no defensive or meta sentences, no metaphor, no
    forward-chapter talk, no import narration, and no re-teaching of submodule
    syntax.
12. Introduce terms via `term-intro` with glossary entries for irrefutable
    (¬¬-dense) proposition, null proposition, sheaf, sheafification,
    double-negation modality and internal excluded middle. Research the zh and
    ja renderings before drafting.
13. Write all inline Agda as complete `{.Agda}` spans. Use inline LaTeX only in
    `in the figure`, `图中的` or `図中の` paragraphs. No em dashes. Japanese uses
    `である体`; Chinese uses full-width punctuation and `「」`.
14. Write English first, then Chinese and Japanese with full substance. Use
    matched headings, bullets, tables and captions.

**Figures and tables**

15. Draw one figure per data-moving argument: shared role classes, mirrored
    panels, arrowheads only for functions, blue paths with white endpoints.
16. Put a paragraph before each figure that fixes its abbreviations. Write a
    caption that states the takeaway, with no final period. Follow the figure
    with prose, never a fence.
17. Use a table with a `:` caption for comparisons. Candidate: external LEM,
    internal `γ ⊨ φ ∨̇ ¬̇ φ`, and ¬¬-stability, with what each supplies.
18. Draw factorization triangles, never padded squares.

**Ending and verification**

19. Optionally reflect on the tempting shortcut after the proof (Choice L751
    model). Candidate: why internal excluded middle does not yield external
    `Dec`.
20. Run `check-literary-exposition.py --check`, the diagram, glossary and prose
    lint. Read the chapter with the code hidden.

### Passages and figures worth adapting

- **Classical L20–29** (why the foundation stays constructive). Reuse almost
  verbatim; it fits a chapter where classical logic is recovered internally even
  better. Merge it with Impredicativity's "A predicative foundation can
  accommodate impredicative assumptions… The converse does not hold" paragraph.
  Drop the clause "a theorem that does need it receives it as an explicit
  parameter" if no external LEM remains.
- **Classical L215–228 and L351–363** (constructive helpers plus one assembly,
  "Excluded middle has only one remaining role"). This is the template for
  "`ΩResizing` enters only here".
- **`fig-lower-lem`**. Reusable for any lift-and-lower argument (null-ness or
  ¬¬-stability transported along `Lift`).
- **`fig-classical-roundtrips`**. Reusable for the codes ↔ null-proposition
  (`decode`/`rsz`) or null-prop ↔ sheaf round trips.
- **`fig-choice-truncation`**. The same triangle with `¬¬A` in place of `‖A‖₁`
  and a null target illustrates elimination into null propositions.
- **Choice table L35–40** (three forms of data). The pattern suits "decidable /
  internally decided / ¬¬-stable".
- **Diaconescu.** As historical motivation, use one paragraph in the new
  opening or recap: "choice for set-valued families already implies excluded
  middle (Diaconescu)". This explains why neither principle is assumed
  globally. `fig-choice-gluing` (a type whose path space is `⟨P⟩`) is a
  possible illustration of a proposition encoded as a path space. Use the
  contrast figure's question-then-answer shape, not its content.

### Housekeeping when deleting or replacing

These references must change together:

- `site/STYLE-agda.md:82` ("`LEM`… defined once in `Base.Classical`").
- `site/STYLE-i18n.md`:
  - L124–125 (the Diaconescu label example);
  - L349–350 (the "first four chapters stay strict" list);
  - L416–421 (`fig-lower-set-choice` instance layout).
- `site/static/bedrock-diagrams.css`: the `choice-lift-*` and
  `choice-contrast-*` rules.
- `outcrop/docs/RENDERER-MARKDOWN.md:287`.
- `outcrop/docs/RENDERER-RECIPES.md` L5, L60, L77, L148, L151 (first-use links).
- `site/glossary.toml` `introduced_in = "Base.Choice"` (L1520, L1599) and the
  Diaconescu notes.
- `site/reading-catalog.json` L19–20, L336–372.
- `src/Origin.lagda.md:66–67`.
- `src/V/Model.lagda.md:32–33` and its narrative at L1036–1298.
- `src/Base/Prelude.lagda.md:150–182` (the margin note links
  `Base.Classical.html`).
- The `LEM` importers in `src/L/*`, `src/V/CantorBernstein` and
  `src/FOL/Semantics`.
