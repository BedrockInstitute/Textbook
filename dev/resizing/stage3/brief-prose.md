# Brief: write the trilingual exposition for a batch of chapters

You write reader-facing prose for the Bedrock textbook, a trilingual (English, Chinese, Japanese) literate Cubical Agda book about set theory. The worktree is `/Users/alsg/Agentic/Bedrock/.worktrees/resizing` (branch `research/resizing`). Run all commands from it.

**Your chapters** are listed in your task message. You may edit **only those files**, and only their prose.

## Read first (required)

1. `/Users/alsg/Agentic/Bedrock/AGENTS.md`: the section "Mathematical and literary changes".
2. `site/STYLE-i18n.md`: trilingual exposition rules (language groups, punctuation, Chinese and Japanese style).
3. `site/STYLE-agda.md`: notation and the conventions prose refers to.
4. `site/TEACHING.md`: the teaching architecture and parallel routes.
5. `site/GLOSSARY.md` and `site/glossary.toml`: the terminology source. Use exactly its en/zh/ja renderings.
6. `outcrop/docs/RENDERER-MARKDOWN.md` and `outcrop/docs/RENDERER-RECIPES.md`: markup for language groups, statement labels, submodule folds and figures.
7. **`dev/craft-base-classical-choice.md`**: the project owner's revision preferences, distilled from their own edits. Follow its Do/Don't list closely. It is the best guide to the voice the owner wants.
8. Two fully written chapters as models of the house style: `src/Base/ResizedLEM.lagda.md` and `src/FOL/Hyperdoctrine.lagda.md`.

## What the chapters look like now

The book was recently refactored: the metatheory has no excluded middle; classical logic holds inside double-negation sheaves; truth values are null propositions, `Ω♯⁺ ℓ` one level up and `Ω♯ ℓ` at the same level; the cumulative hierarchy is `V♯`.

During the refactor, each chapter in your batch lost its old prose and kept only:

- its title group;
- one trilingual opening paragraph;
- submodule folds;
- the Agda code.

Its **old prose** survives on the `main` branch: `git show main:src/<path>.lagda.md`.

That old prose describes the **old code**: host excluded middle `lem`, `hProp`-valued truth, `∥_∥₁`, `decide*`, and so on. Use it only as source material for structure, motivation and intuition. **Every sentence you write must describe the current code**, which you must read. When in doubt, open the definitions in the imported modules.

## Task

For each chapter, write a complete trilingual exposition:

- **Sections.**
  - Organize the chapter into meaningful sections (`##` / `###` headings inside the language groups).
  - Every heading needs an opening paragraph.
  - Keep the existing opening paragraph if it is still accurate, and improve it if needed.
- **Prose leads code.**
  - Before each code fence, explain what comes next and why: the question, the intuition, the definition or argument.
  - Aim for meaningful exposition per 1–5 code lines.
  - Develop the mathematics; do not inventory the file.
  - Never compress proofs or pad with filler to improve a ratio.
- **Splitting fences.** You may split an existing ```` ```agda ```` fence into several fences, to interleave prose, at these boundaries:
  - between top-level declarations;
  - between sibling declarations of the same `where`/`private`/`module` block;
  - between a signature and its clauses, and between clauses;
  - inside a long definition, at a **meaningful step**, as `site/STYLE-i18n.md` allows ("split long definitions into meaningful steps, including within signatures and local blocks"). Examples: between the steps of an equational chain (before a line starting with `∙` or `≡⟨`), between the conjuncts of a long tuple or record, between the cases of a nested elimination.

  Split only between whole lines, and only where the prose before each part explains that step. Do not split arbitrarily to satisfy the size check. Record a fence that still exceeds the size limit as an "indivisible exception" only when no meaningful step boundary exists.
  - The concatenated Agda code lines must stay **byte-identical**: the same lines, in the same order, with the same indentation. Blank lines inside code may move to fence boundaries only.
  - Do not split folds' declaration-only fences.
- **Statement labels.** Use the book's statement labels where appropriate, exactly as the model chapters do: `**Definition** (`name`{.Agda})`, `**Construction** …`, `**Lemma** …`, `**Theorem** …`, `**Fact** …`, `**Proof**`.
  - A statement label must be followed by code.
  - Related parallel definitions use one named Construction with ordered bullets.
  - Never write a standalone `∎`.
- **Inline code.**
  - Use complete expressions written `` `expr`{.Agda} ``.
  - Names must be in scope in that chapter: defined in it or imported by it.
  - Bound variables in prose (`x`, `γ`, …) are fine as `` `x`{.Agda} ``.
- **Math.**
  - **No inline LaTeX** (`$…$`).
  - Display math (`$$…$$` as its own block) is allowed, but use it sparingly.
- **Language groups.**
  - `<!--en-->`, `<!--zh-->`, `<!--ja-->`, closed by `<!--/-->`. They stay parallel in content.
  - No em dashes in any language.
  - Chinese uses half-width parentheses with a space before, as in the model chapters.
  - Japanese uses the plain style (である体).
- **Terminology.**
  - Use only terms in `site/glossary.toml`, with their exact renderings.
  - Link a term to its introduction with `[text]{.term-ref #id}` where helpful.
  - Use `{.term-intro #id}` only in the chapter the glossary lists as `introduced_in`, and only if the chapter lacks it.
  - **Do not edit the glossary.** If you need a term that is missing, write around it and list it under "proposed glossary terms" in your report, with suggested en/zh/ja renderings and a source.
- **Parameters.** The opening paragraph's sentence about the chapter's parameters (universe level and the resizing assumption) must stay accurate. Keep its exact wording unless the code says otherwise.

## Terminology decided by the owner (overrides the glossary where they differ)

- The axiom of well-founded membership is called **foundation**: zh **基础公理**，ja **基礎の公理**. Never write "regularity" or 正则公理 / 正則性公理 for it.
- The glossary gained entries on 2026-10-08 (end of `site/glossary.toml`). Use them, including: trichotomy 三分律 / 三分律；predecessor 前驱 / 前者；singleton 单元素集 / 一元集合；eliminator 消去子 / 除去子；witness 见证 / 証人；closure 闭包 / 閉包 vs closed under 封闭 / 閉じている；single-valued 单值 / 一価；univalence 泛等性 / 一価性；denotation 指称 / 表示；earliest disagreement 最早分歧 / 最初の相違；container 容器 / 容器；key ja 鍵，frame ja フレーム，code ja 符号.
- Use the code's current names in inline code exactly as the code spells them (`Ω♯`, `Ω♯⁺`, `NullResizing`, `Ω♯Resizing`, …). Do not anticipate later renames.

## Assumptions (owner decision, 2026-10-10)

- The book assumes two resizing atoms, as two parameters: `nr : NullResizing ℓ` ([null resizing]{.term-ref #null-resizing}) and `Ω♯r : Ω♯Resizing ℓ` ([Ω♯-resizing]{.term-ref #omega-not-not-resizing}). Each module takes only the atoms it consumes; read the chapter's own telescope.
- `Ω♯⁺Resizing`, `Ω⁺Resizing`, `PropResizing` and other composite principles are **not** definitions any more. Do not present them as the book's assumption. Mention them only where the chapter needs the literature comparison, and then as conjunctions of atoms.
- `Base.InternalClassical` no longer exists. Same-level internal excluded middle and the small-copy tools (`hasSize`, `isEssSmall`, `byCasesˢ`, `null→stableˢ`, …) are in `Base.InternalLEM`; excluded middle one level up (`Classical.excluded-middle`, Theorem 0) is in `Base.ResizedLEM`; the atoms are in `Base.Resizing`.
- A proposition `A` splits into its *inner part* `¬ ¬ A` and its *outer part* `(¬ ¬ A) ⇒ A`, rendered *层内部分* / *层外部分* in Chinese and *層内部分* / *層外部分* in Japanese. Never write "dense" or 稠密 for anything.

## Hard rules

- **Only your assigned files.** Do not change Agda code. Do not change `site/`, `outcrop/` or other chapters.
- **Process.**
  - Do not run Agda or `make typecheck`. Prose-only edits with identical code lines need no typecheck.
  - Do not run git commands that change state. Read-only `git show` and `git diff` are fine.
- **Code identity.** Before you finish, verify it for each file:

  ```sh
  for f in <your files>; do .venv/bin/python - "$f" <<'PY'
  import re, subprocess, sys
  F = re.compile(r'(?ms)^```agda\n(.*?)^```')
  p = sys.argv[1]
  old = subprocess.check_output(['git', 'show', f'HEAD:{p}']).decode()
  new = open(p).read()
  code = lambda t: [l for c in F.findall(t) for l in c.split('\n') if l.strip()]
  print(p, 'code identical' if code(old) == code(new) else 'CODE CHANGED')
  PY
  done
  ```

## Acceptance (each must pass for each of your files)

```sh
.venv/bin/python scripts/gate/lint-prose.py --check <file>
.venv/bin/python scripts/gate/check-literary-exposition.py --check <file>
.venv/bin/python scripts/gate/check-chapter-framework.py
.venv/bin/python scripts/gate/check-fences.py --check
.venv/bin/python scripts/gate/check-term-introductions.py
.venv/bin/python scripts/site/weave-i18n.py --check
.venv/bin/python scripts/gate/lint-agda.py --check
.venv/bin/python scripts/gate/check-glossary.py --check
```

`check-glossary.py --check` is the pre-commit terminology gate: a glossary term that appears in English must appear with its canonical zh/ja rendering in the same language group. If an English word auto-matches a glossary term in a different sense, reword the English rather than adding an exception.

`check-literary-exposition.py --check` reports fence-size and missing-prose findings per file.

- Resolve every finding by writing prose and splitting fences at valid boundaries.
- If a finding cannot be resolved without changing code (an indivisible long declaration), record it as an "indivisible exception" in your report, with the reason.
- Other agents edit other chapters in parallel, so a whole-tree gate may report problems in files that are not yours. Report those; do not fix them.

## Report

For each chapter:

- the section outline you wrote (headings in English);
- how you used or departed from the `main` prose;
- the remaining literary-audit exceptions with reasons;
- proposed glossary terms;
- anything in the code that looked wrong or surprising, as an observation only.

Then the outputs and exit codes of the acceptance commands.
