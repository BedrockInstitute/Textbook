# Japanese former / latter anaphora (2026-10-11)

Prose-only cleanup that follows the `site/STYLE-i18n.md` rule of 2026-10-11 and
decision D3 of `terminology-applied.md`. In this book `前者` is the term for
predecessor and `後者` the term for successor, so their use as "the former" and
"the latter" is ambiguous. Every anaphoric use in the Japanese prose of the
writable chapters now names its referent. Term uses (predecessor, successor,
`後者段階`, `後者について閉じ`, the successor case `後者の場合`, `後者では` for "at
a successor", term-ref and term-intro markers) are unchanged, and so is the
fixed parameter sentence `後者は、本書が…`.

## Method

- **Scan.** A scratch script (session scratchpad, not in Git) listed every
  `前者` / `後者` in `<!--ja-->` groups outside fences and inline code: 817
  matches before the edit. Matches whose only occurrence is the parameter
  sentence, or a term-ref, `後者段階`, `前者たち`, `各前者` or `すべての前者`,
  were set aside. The remaining 294 Japanese paragraphs were paired with their
  English paragraph and read one by one. Hits preceded by `の` were checked
  separately for forms such as `そのうちの後者`; none was anaphoric.
- **Rewrite.** Each anaphor names its referent: the noun repeated, the Agda name,
  or `一つ目` / `二つ目` where English says "the first" / "the second". The
  English and Chinese paragraphs are unchanged.
- **Edits.** Source edits used the Edit tool, one sentence at a time.

## Changes

96 anaphoric occurrences of `前者` or `後者` in 43 chapters (66 changed lines).

| Chapter | Occurrences |
| --- | --- |
| Base.DoubleNegationSheaf | 1 |
| Base.Prelude | 7 |
| Base.Resizing | 1 |
| FOL.Absoluteness | 2 |
| FOL.Hyperdoctrine | 1 |
| FOL.LevyHierarchy | 1 |
| FOL.Manipulation.ConstantOccurrences | 1 |
| FOL.Manipulation.Relabelling | 1 |
| FOL.Manipulation.Relativization | 1 |
| L.Axioms.Full | 2 |
| L.Cardinal | 2 |
| L.Choice.CanonicalNames | 2 |
| L.Choice.LimitStageOrder | 2 |
| L.Choice.NameComparisonAdequacy | 3 |
| L.Choice.StageOrders | 2 |
| L.Choice.Transversal | 1 |
| L.Coding.Closure | 2 |
| L.Coding.CodeDomainAdequacy | 3 |
| L.Coding.CodeSet | 2 |
| L.Coding.CodeShape | 1 |
| L.Coding.DefinablePowerSet | 1 |
| L.Coding.Environment | 5 |
| L.Coding.EnvironmentSet | 2 |
| L.Coding.EnvironmentTower | 1 |
| L.Coding.Expressions | 2 |
| L.Coding.HierarchySequence | 1 |
| L.Coding.PairFormulas | 2 |
| L.Coding.SatisfactionBridge | 2 |
| L.Coding.SatisfactionGraph | 1 |
| L.Constructible | 2 |
| L.GCH.Assembly | 1 |
| L.GCH.BoundedSubset | 1 |
| L.GCH.ConstructibleHull | 6 |
| L.GCH.HierarchyDescription | 2 |
| L.GCH.HullCounting | 4 |
| L.GCH.LeastWitnessMap | 2 |
| L.GCH.SkolemHull | 8 |
| L.GCH.StageInjection | 3 |
| L.GCH.SuccessorIntoPowerSet | 2 |
| V.CantorBernstein | 2 |
| V.Coding | 3 |
| V.Constructions | 2 |
| V.Presentation | 3 |

: Anaphoric occurrences rewritten per chapter

Examples:

- **L.Coding.Environment** (`sucAt`, a successor context). `前者のすべての成員が後者に属し、後者のすべての成員が前者に属するか前者に等しい` became `` `i`{.Agda} の集合のすべての成員が `j`{.Agda} の集合に属し、`j`{.Agda} の集合のすべての成員が `i`{.Agda} の集合に属するか `i`{.Agda} の集合に等しい ``.
- **V.Constructions** (`sucV`). `前者は元からの成員を添字づけ、後者は x に送られる` became `` 提示 `⟪ x ⟫`{.Agda} は元からの成員を添字づけ、新しい一点は `x`{.Agda} に送られる ``.
- **V.Coding** (pair injectivity). `前者の場合は… 後者の場合は…` became `` `⁅ c ⁆s`{.Agda} に等しい場合は… `⁅ c , d ⁆`{.Agda} に等しい場合は… ``.
- **Base.Prelude** (class and type). `前者を**クラス**、後者を**型**と呼び分ける` became `集合論の意味のものを**クラス**、型理論の意味のものを**型**と呼び分ける`.
- **L.GCH.SkolemHull** (quantifier transfer). `前者は証人の原理が与え、後者は二重否定除去によって前者に帰着する` became `` `∃̇ φ`{.Agda} の証人は証人の原理が与え、`∀̇ φ`{.Agda} の場合は二重否定除去によって `∃̇ φ`{.Agda} の場合に帰着する ``.
- **L.Coding.DefinablePowerSet, L.Coding.HierarchySequence, L.Coding.SatisfactionGraph** (shared sentence). `…と書き、後者は L.Constructible から取り込む共有の充足関係である` became `…と書く。この充足関係は L.Constructible から取り込む共有のものである`.

Side fixes in the same sentences:

- **L.GCH.Assembly.** The truncated sentence ending `表し。` now ends `表す。`.
- **L.GCH.LeastWitnessMap.** The anaphor (English "We open the latter through
  the module `Ren`") now names `⊨-skip`, the name the module actually opens
  (`module Ren = Sat 𝒮ʟ id using ( ⊨-skip )`). The English sentence can be read
  as "the original formula" and could be made explicit too.
- **Two term links.** The new names in Base.Resizing (`零化命題リサイズ`) and
  FOL.Hyperdoctrine (`層`) carry explicit `term-ref` markers, because the term
  gate rejected the bare forms (use before the introduction, and use outside the
  prerequisites).

## Excluded files: findings, not edited

These files were excluded because another agent is editing them. The list is
the four named files plus `grep -rlE "\b(Answers|Below′?)\b" src`, fixed at the
start: Origin, Base.ResizedLEM, L.Axioms.Separation, L.CardinalAbove,
L.Choice.FiniteStageOrders, L.Choice.NameComparison,
L.Coding.CodeConstructibility, L.Coding.PinnedRecursion,
L.ExistentialReflection, L.FormulaReflection, L.GCH.AdequateStages,
L.GCH.CardinalSquareLaw, L.GCH.DefinablePowerSetDescription,
L.GCH.FiniteSequenceCoding, L.GCH.OrderType, L.GCH.SatisfactionDescription.
Origin, L.Axioms.Separation, L.FormulaReflection, L.GCH.CardinalSquareLaw and
L.Choice.FiniteStageOrders have no anaphoric use. Line numbers are those of the
scan and can move with the concurrent edits.

| Location | Current | Proposed |
| --- | --- | --- |
| `src/Base/ResizedLEM.lagda.md:791` | `後者は一つ上のレベルにかかわるからである。` | `零化命題リサイズは一つ上のレベルにかかわるからである。` |
| `src/L/CardinalAbove.lagda.md:69` | `後者をモジュール SL として開くことで` | `` 構造 `𝒮ʟ`{.Agda} をモジュール `SL`{.Agda} として開くことで `` |
| `src/L/Choice/NameComparison.lagda.md:93` | `後者は、添字の等式に沿って…` | `` `constSubstCommSlice`{.Agda} は、添字の等式に沿って… `` |
| `src/L/Choice/NameComparison.lagda.md:257` | `後者は q の第二成分に step を接続したものである。` | `` この等式は `q`{.Agda} の第二成分に `step`{.Agda} を接続したものである `` |
| `src/L/Choice/NameComparison.lagda.md:483` | `後者はまだ層化存在量化である。` | `内側の存在量化子の充足はまだ層化存在量化である。` |
| `src/L/Choice/NameComparison.lagda.md:3206` | `#mono が前者の数項を後者に入れ` | `` `#mono`{.Agda} が `t₁`{.Agda} のアリティの数項を `t₂`{.Agda} のアリティの数項に入れ `` |
| `src/L/Coding/CodeConstructibility.lagda.md:667` | `前者では one が適用できる。後者では ra が…` | `` 一元集合に属する場合は `one`{.Agda} が適用できる。`tree f a`{.Agda} に属する場合は `ra`{.Agda} が… `` |
| `src/L/Coding/PinnedRecursion.lagda.md:253` | `#-inj′ が前者をタグの等式に変え` | `` `#-inj′`{.Agda} が数項の等式をタグの等式に変え `` |
| `src/L/Coding/PinnedRecursion.lagda.md:1445` | `補題は前者を後者へ移す。` | `` 補題は `SatW ψ`{.Agda} の外延を `yc`{.Agda} の外延へ移す `` |
| `src/L/ExistentialReflection.lagda.md:458` | `後者の順序数の推移性が主張を与える。` (English "the latter ordinal") | `` 順序数 `G (suc (suc (d + n)))`{.Agda} の推移性が主張を与える `` |
| `src/L/GCH/DefinablePowerSetDescription.lagda.md:405` | `後者が必要なのは、…` | `` `YS`{.Agda} が必要なのは、… `` |
| `src/L/GCH/DefinablePowerSetDescription.lagda.md:449` | `one-out が後者を一項目の環境が Y に属することに変える` | `` `one-out`{.Agda} が有界存在量化子を一項目の環境が `Y`{.Agda} に属することに変える `` |
| `src/L/GCH/DefinablePowerSetDescription.lagda.md:950` | `前者の帰属は、証人 q と hq により成り立つ。` | `` `ι q`{.Agda} の `defSet ψ`{.Agda} への帰属は、証人 `q`{.Agda} と `hq`{.Agda} により成り立つ `` |
| `src/L/GCH/FiniteSequenceCoding.lagda.md:775` | `後者の条件が、漸化式をグラフの事実として書いたものである。` | `二つ目の条件が、漸化式をグラフの事実として書いたものである。` |
| `src/L/GCH/OrderType.lagda.md:740` | `前者は complete-out で、後者は value-out で翻訳される。` | `` 完全性は `complete-out`{.Agda} で、値の条件は `value-out`{.Agda} で翻訳される `` |
| `src/L/GCH/OrderType.lagda.md:805` | `後者は、いま位置 2 にある入力と…` | `` 二つ目の連言肢 `appAt zero (suc (suc zero)) (suc zero)`{.Agda} は、いま位置 2 にある入力と… `` |
| `src/L/GCH/SatisfactionDescription.lagda.md:72` | `…と書き、後者は L.Constructible から取り込む共有の充足関係である。` | `…と書く。この充足関係は L.Constructible から取り込む共有のものである。` (as in the three edited chapters) |

: Proposed rewrites in the excluded files

The ExistentialReflection sentence at line 458 also starts with `後者のステップでは`.
That is a term use ("In the successor step"), so it stays.

L.GCH.AdequateStages line 443 reads `五つ目は要素の後者の上界であり、後者は順序数だが段階の添字ではない`.
English: "which are ordinals". The second `後者` means the successors, so it is a
term use. It reads like an anaphor, and `それらの後者は` would remove the doubt.

## Term uses that still read like anaphora

These are term uses, so they were not changed. A reader can still take them as
"the latter", and the owner may want them reworded:

- **L.Coding.Closure, line 334.** `残る二つの関係はアリティを上げる。後者はモデル上の存在量化子で与えられる。`
  English: "The successor is supplied by…". Possible wording: `アリティの後者は…`.
- **L.Choice.EarliestDisagreement, lines 167, 360, 513, 712; L.Coding.Model,
  line 114.** Sentences start with `後者では` for "At a successor". In line 167
  the sentence before it ends with a two-way split (`ゼロでは空集合である。`).
  Possible wording: `後者の段階では` or `suc n では`.
- **L.Choice.StageOrderAdequacy, lines 1048 and 1061.** `後者が α の要素なら` /
  `後者が α に等しいなら` mean "the successor".

## Verification

- **Code identity.** The concatenated ` ```agda ` fence contents of the 43 edited
  chapters equal `git show HEAD:<path>`. The non-Japanese text (en, zh, markers)
  is also unchanged: 0 differences. During the session, three excluded files
  (L.Coding.Quantification, L.GCH.SatisfactionDescription,
  L.GCH.DefinablePowerSetDescription) showed concurrent changes by another agent.
  They are not part of this work.
- **Gates.** Run one at a time, after the two term-ref fixes. Each exit code was 0:
  `make -s lint-prose-gate`, `i18n-gate`, `term-gate`, `glossary-gate`,
  `chapters-gate` and `site-lint-gate`. The site-lint gate reported 0 errors and
  265 warnings, none on an edited line. The warnings say that 81 of 123 chapters
  were not checked for inline Agda scope, because their compiler evidence is
  stale.
- **Literary exposition.** `check-literary-exposition.py --check` reports 0
  errors for each of the 43 chapters.
- No Agda process was started, and Git state was not changed.
