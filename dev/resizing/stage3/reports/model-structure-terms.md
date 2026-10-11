# Reader terms *model* and *structure* (2026-10-11)

Owner decision of 2026-10-11: register *structure* and *model* as reader
terms. This report records the measurements behind the matching choices, the
glossary entries and the chapter edits. Prose only: the concatenated Agda code
of every chapter is unchanged.

## 1. Method

- **Snapshot.** Counts were taken in the `research/resizing` worktree at HEAD
  54a8558a, before any edit. Another agent was editing the `outcrop/`
  submodule and `site/project.json` at the same time; those files were not
  touched here.
- **Counter.** A scratchpad script weaves each `src/**/*.lagda.md` into one
  language with the Outcrop weaver, protects code, chapter titles, glosses and
  term markers exactly as the term gate does, and counts the remaining matches.
  English matching is case-insensitive at word boundaries. A second script
  measures how many occurrences an `auto_exclude_*` or `auto_phrases_*` list
  covers, with the matcher's own containment rule.
- **Sense check.** Every English occurrence and every Chinese and Japanese
  occurrence outside obvious set-theoretic contexts was read in context.

## 2. Model

| Language | Bare occurrences | Other sense | Share |
| --- | --- | --- | --- |
| en | 255 | `model theory` 1, `model-theoretic` 2, compactness sentence 1 | 1.6% |
| zh | 256 | `模型论` 3, compactness sentence 1 | 1.6% |
| ja | 256 | `モデル理論` 1, `モデル論` 2, compactness sentence 1 | 1.6% |

: Collisions of the word model in chapter prose at HEAD

Every other occurrence means a model of ZF (or of ZFC), including the
compounds weak model, basic model, constructible model, ZF model and ZFC
model. The compactness sentence in FOL.ZFModel ("every finite fragment of the
extended theory has a model") speaks of a model of an arbitrary first-order
theory; it now says that each fragment holds in some structure, in all three
languages.

Decision: `matching = "auto"` in all three languages, `forms_en = ["models"]`,
with exclusions `model theory`, `model-theoretic` (en), `模型论` (zh),
`モデル理論`, `モデル論` (ja). `inner-model` keeps its own entry and wins by
longest match. The advisory entries ground model and standard model are
unchanged.

## 3. Structure

| Language | Bare occurrences | Other senses | Share | Distinct contexts |
| --- | --- | --- | --- | --- |
| en | 373 | 58 | 16% | 41 |
| zh | 474 | about 100 | 21% | about 50 |
| ja | 467 | about 98 | 21% | about 40 |

: Ordinary-language uses of the word structure in chapter prose at HEAD

The other senses form a long tail rather than a few compounds:

- en: quantifier structure (8), equality structure (4), logical structure (2),
  variable structure (2), the structure of a formula, set structure, sheaf
  structure(s), levels of structure, by structure, tree structure, gluing
  structure, the structure of sets, the structure of 𝑉 in Origin, and about
  thirty single phrases.
- zh: the compounds `结构归纳` (12), `结构递归` (7), `结构性` (10) and
  `结构化` (1), and phrases such as `量词结构`, `量化结构`, `相等结构`,
  `逻辑结构`, `公式的结构`, `按结构`.
- ja: `構造的` (32), `構造帰納` (6), and phrases such as `量化子の構造`,
  `論理構造`, `等しさの構造`, `構造に沿って`.

An automatic entry would have needed about 41, 50 and 40 exclusion phrases,
most of them single occurrences, and new ordinary uses would link silently.
Decision, following the precedent of `sheaf` in Chinese and `domain` in
English: `matching = "explicit"` in all three languages, with audited
`auto_phrases_*` that always denote a structure in the book's sense:

| Language | Automatic phrases |
| --- | --- |
| en | restricted, constructible, induced, ambient and ZF structure(s) |
| zh | `限制结构`, `受限结构`, `受限的结构`, `可构造结构`, `诱导结构`, `诱导的结构`, `外围结构`, `ZF 结构` |
| ja | `制限された構造`, `制限した構造`, `制限構造`, `構成可能構造`, `構成可能な構造`, `誘導された構造`, `誘導する構造`, `周囲の構造`, `ZF 構造` |

: Audited automatic phrases of the structure entry

Inner and outer structure were left out: the Chinese counterparts contain the
automatic glosses `内层` and `外层`, and Japanese `内部の構造` is also ordinary
language. Set-theoretic structure was left out because L.Mostowski uses it as
a mass noun.

## 4. Recaps

| Term | en | zh | ja |
| --- | --- | --- | --- |
| structure | A carrier, required to be an h-set, with two relations on it, equality and membership, which assign to each pair of elements a value in a chosen type of truth values. Neither relation has to obey any law. | see `site/glossary.toml` | see `site/glossary.toml` |
| model | A structure whose truth values are null propositions, together with witnesses for every axiom of ZF. | see `site/glossary.toml` | see `site/glossary.toml` |

: English recaps; the Chinese and Japanese recaps are parallel

The model recap links the word structure with an explicit reference.

## 5. Introductions and references

- **structure** is introduced in FOL.ZFStructure in the Definition paragraph
  of `ZFStructure`, in all three languages. The bold word in the chapter
  opening is an explicit forward reference, and so is the restriction in the
  Chinese and Japanese opening, which would otherwise be an automatic phrase
  before the introduction.
- **model** is introduced in FOL.ZFModel in the paragraph that opens the
  record `isZFModel`. The earlier uses in the same chapter (opening, overview
  and the numeral paragraph: en 4, zh 5, ja 5) are explicit forward
  references.
- Earlier chapters that use model in the sense of a model of set theory carry
  explicit references: Base.Prelude (12 lines), Base.InternalLEM (3),
  FOL.Coding (3), FOL.Manipulation.ConstantBounding (3), FOL.ZFStructure (3).
- Earlier chapters that use structure in the book's sense carry explicit
  forward references: Base.Prelude (one per language), FOL.Syntax (three per
  language), FOL.Hyperdoctrine (three in en and ja, four in zh).
  Ordinary uses stay plain; under explicit matching they are not term uses.
- Origin is a preview chapter and was not edited.

## 6. Links gained

| Term | en auto | en explicit | zh auto | zh explicit | ja auto | ja explicit |
| --- | --- | --- | --- | --- | --- | --- |
| model | 227 | 16 + intro | 227 | 17 + intro | 227 | 17 + intro |
| structure | 73 | 8 + intro | 84 | 10 + intro | 82 | 9 + intro |

: Rendered links after the change, counted with the shared term matcher

Model links appear in 42 chapters in each language, structure links in 34
(en), 35 (zh) and 36 (ja) chapters.

## 7. Verification

- Code identity: the Agda code of each changed chapter, compared with
  `git show HEAD:<path>`, has 0 changed lines.
- `make -s glossary-gate`, `term-gate`, `lint-prose-gate`, `i18n-gate`,
  `site-lint-gate` and `chapters-gate` exit 0.
- `scripts/gate/check-literary-exposition.py --check` reports 0 errors in each
  changed chapter.
- `make check LOCAL_PARALLEL=0` exits 0 (36 s; the staged Agda code was
  unchanged, so the typecheck step reused its interfaces).
