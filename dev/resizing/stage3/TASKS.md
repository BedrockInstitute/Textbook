# Remaining tasks of the categorical refactor (as of 2026-10-08)

This is the working task list for `research/resizing`, kept so that work can
resume in a new session. The current user request always takes precedence.
The approved plan is in the owner's plan file. The decisions behind it are in
`dev/findings/resizing/` (research results and open questions), `dev/resizing/concept-interfaces-2026-10-08.md`
and the AGENTS.md rule "Account for every use of an assumption".

## Standing constraints

- **Git.**
  - Make local commits only on `research/resizing`. Never push or deploy.
  - Subagents never change Git state.
  - Commit Outcrop before recording its pointer here.
- **Agda.**
  - Run at most 2 Agda processes on the machine (`pgrep -x agda`).
  - Use `GHCRTS="-A64m -I0 -M8g"`. Do not raise the jobs or heap settings.
  - Read Agda's own exit code.
  - Consult `dev/cubical-agda-performance.md` and cite its rule IDs.
- **Review.** `human_reviewed` changes only on the owner's explicit approval.
- **Gates.** Never weaken gates or bypass hooks.
- **Delegation.** Mechanical work goes to Sonnet subagents with full briefs. The coordinator verifies the results.
- **Communication.** Talk with the owner in Chinese. Show the owner a mapping before any book-wide rename.
- **Deletion guard.** In `rm`, guard both path components: `"${IF:?}/${b:?}"`.

## 0. Minimal-assumption audit (owner rule, 2026-10-08; precedes further work)

AGENTS.md now requires every module, lemma and theorem to take exactly the part of the assumption it consumes: nothing, `Ω₀r`, `nr`, or `Ωr` only when it consumes both halves.

**Current state.**
- 81 modules take the full `Ωr`.
- Each reaches a direct null-resizing user through its imports.
- The hubs are:
  - `L.Axioms.Full` (`hasSeparationL`, `hasReplacementL`), imported by about 15 Coding, Choice and GCH modules, by `L.Hierarchy` and by `L.Recursion`;
  - `L.WellOrder.Base` (`leastExists` with internal excluded middle);
  - the two reflection chapters.

**Plan.**
1. For each import of `hasSeparationL`, check whether the formula is `Δ₀`. If it is, use `separateΔ₀`, which needs `Ω₀r` only.
2. For each use of `leastExists` or `byCases`, check whether the property has a small copy. If it does, use `byCasesˢ` and `leastOrd` with `sP`.
3. Re-run the closure analysis (the script is in the session notes; it recomputes which `Ωr` modules reach a null-resizing user). Shrink each module whose closure no longer needs NR to `Ω₀r`.
4. For each remaining use of NR, record why it quantifies over the whole universe.

Do this before Origin's theorem prose is finalized, since it can change the ledger rows for choice and GCH.

## 1. Origin refinement (current focus, started 2026-10-08)

The owner is to choose the direction. Points raised by the coordinator:

1. **Rename.** Change English "Ω♯-resizing" to "sheafified Ω-resizing" (4 places in Origin). This comes with item 4.
2. **The two halves.** Name both halves of the assumption with term-refs: `null-resizing` and `omega-not-not-resizing`. Origin currently says "the two halves" without naming them.
3. **Paragraph split.** Split the dense third preface paragraph in two:
   - classical logic is found: null propositions, sheaves, V♯, and choice in L;
   - the single assumption, why it is stated weakly, its two halves, and the ledger.
4. **Ledger in the milestones.** Mention in Theorem 1's sentence that `V⊨ZF₀` needs no assumption. The theorem statements and code do not change.
5. **Milestone lead sentence.** Theorem 0 uses only the null-resizing half. Reword "proved from Ω♯-resizing alone" to say "within", or annotate Theorem 0.

These fixes outside Origin are also pending; apply them once the owner confirms:

- `src/V/Model.lagda.md` zh opening has a typo：「添加并与幂集」should read「添加并集与幂集」.
- The worktree `AGENTS.md` project paragraph is stale. It still says that L⊨ZFC needs `LEM (ℓ-suc ℓ)` and that Origin re-exports Theorems 0–4.

## 2. Prose batches B22–B38 (done 2026-10-10)

The owner resumed the batches on 2026-10-10, after the atomic restructure (§17) landed. Batch briefs must use the two atoms `nr`/`Ω♯r`, the chapter names `Base.InternalLEM`/`Base.ResizedLEM` and the part names of §17; `Ω♯⁺Resizing` and `Base.InternalClassical` no longer exist.

**Files.**
- `batch-files.txt` lists the batches.
- `batch-status.txt` records their status: B01–B21 are done; B22–B38 are pending.

**Brief.** `brief-prose.md` is the standing brief. It already contains:
- the relaxed fence-split rule (meaningful steps, as `site/STYLE-i18n.md` allows);
- the owner-decided terminology.

**Launch.** Run about 6 batches at a time as background agents with `model: sonnet`. Each launch prompt includes:
- the brief path and the batch's file list;
- "keep existing substantial prose";
- no state-changing Git commands, with `git checkout` named explicitly;
- no Agda;
- scratch files go to the session scratchpad;
- a grep for corrupted inline spans after any scripted generation;
- one term across languages.

**Per batch.**
1. Read the report.
2. Spot-check the prose.
3. Write `reports/Bnn.md`, a summary covering exceptions, terms and code observations.
4. Run `dev/resizing/stage3/batch-commit.sh Bnn "description"`. It checks code identity and lint-prose, then commits.

**After all batches.** Repeat the cross-batch term-drift scan with `langscan.py` and `apply.py`, as done on 2026-10-08.

## 3. Prose cleanup after the batches

1. **Recompute the literary audit.** Run `scripts/gate/check-literary-exposition.py --json`.
   - Many recorded "indivisible" fence-size exceptions came from batches written before the split rule was relaxed. Split them at meaningful steps: path-chain `∙` steps, record fields, clause groups, tuple conjuncts.
   - Known cases:
     - L.Hierarchy `tableBuild`;
     - SatisfactionClauseSemantics (13);
     - SatisfactionGraph (NN, numTags, nums-out, ν′);
     - UniformSatisfaction;
     - DefinablePowerSet;
     - CanonicalNames (`accAtParam`, `nameOrder`);
     - StageOrders (`toSWO`, `pullOrder`);
     - CodeShape (6) and FormulaRecovery (5);
     - B09 SlotClosure, SatisfactionBridge;
     - B11 EnvironmentTower (13);
     - B06 Environment (12).
2. **Check inline Agda scope.** Run the Outcrop `inline-agda-scope` lint with fresh compiler evidence (after `make site`), then decide whether to make it an error.
3. **Prelude optimization round.** The plan's Prelude round is done (2026-10-07). Re-run `dev/resizing/prelude_usage.py` only if usage changed.

## 4. Book-wide rename (owner-approved; run after all prose batches)

Status (2026-10-09): superseded by `RENAME.md` and executed from it in the working tree, pending the coordinator's commit. The `Ω♯[ ℓ₀ ] ℓ` family name and its `Ω♯[]` lemma root were reverted to `hProp♯ ℓ₀ ℓ`, `hProp♯≡`, `isSetHProp♯`, `isSheafHProp♯`, `glueHProp♯`, `glueHProp♯-β` and `sepHProp♯` by the final form of section 13.

Do the steps in this order, so that the two renames of `Ω♯` do not collide:

1. Rename the old `Ω♯` to `Ω♯⁺`.
2. Rename `Ω₀` to `Ω♯`.

Apply the rename to code, to inline code in prose, to the glossary, and to the `dev/` docs that are still current.

**Types.**

| Old | New |
| --- | --- |
| `hProp♯ ℓ₀ ℓ` | `Ω♯[ ℓ₀ ] ℓ` |
| old `Ω♯ ℓ` (= `hProp♯ ℓ (ℓ-suc ℓ)`) | `Ω♯⁺ ℓ` |
| `Ω₀ ℓ` (= `hProp♯ ℓ ℓ`) | `Ω♯ ℓ` |

**Lemmas of the general family** (root `Ω♯[]`):

| Old | New |
| --- | --- |
| `isSetHProp♯` | `isSetΩ♯[]` |
| `isSheafHProp♯` | `isSheafΩ♯[]` |
| `glueHProp♯` | `glueΩ♯[]` |
| `glueHProp♯-β` | `glueΩ♯[]-β` |
| `sepHProp♯` | `sepΩ♯[]` |

The owner did not object to the `Ω♯[]` root (2026-10-08).

**Equality lemmas** (owner, 2026-10-08: name a lemma by the type it is about):

| Old | New |
| --- | --- |
| `Ω₀≡` | `Ω♯≡` (same level) |
| `hProp♯≡` at ℓ+1 | `Ω♯⁺≡` |
| `hProp♯≡` at a generic level | `Ω♯[]≡` |

Sort the `hProp♯≡` sites in two passes:
1. Rename every site to `Ω♯⁺≡`.
2. Let the typechecker flag the same-level sites, then change those to `Ω♯≡`.

**Other renames.**

| Old | New |
| --- | --- |
| `↑₀` | `↑⁺` |
| `Ω♯≃Ω₀` | `Ω♯⁺≃Ω♯` |
| `sΩ₀` | `sΩ♯` |
| `toΩ₀` | `toΩ♯` |
| `fromΩ₀` | `fromΩ♯` |
| `Bool♯≃Ω₀` | `Bool♯≃Ω♯` |
| `Mem-two≃Ω₀` | `Mem-two≃Ω♯` |

**Assumption names.**

| Old | New |
| --- | --- |
| parameter `Ω₀r` | `Ω¬¬r` |
| `Ω♯r→Ω₀r` | `Ω♯r→Ω¬¬r` |
| `NR×Ω₀r→Ω♯r` | `NR×Ω¬¬r→Ω♯r` |
| `Ω♯r↔NR×Ω₀r` | `Ω♯r↔NR×Ω¬¬r` |
| `nullΩ₀r` | `nullΩ¬¬r` |
| `WEM→Ω₀r` | `WEM→Ω¬¬r` |

`ΩResizing♯`, `Ωr`, `Ω♯r`, `Ωr→Ω♯r`, `Ω♯r→NR` and `NR` keep their names. `ΩResizing♯ ℓ` becomes `Σ[ Ω ∶ Type ℓ ] (Ω♯⁺ ℓ ≃ Ω)`.

**Glossary.** In the `sheaf-omega-resizing` entry, en becomes "sheafified Ω-resizing" (about 128 prose uses). zh and ja stay unchanged.

**Collision check.** On 2026-10-08, none of the new names occurred in `src`. Repeat the check before executing.

**Verification.** Run a full `make typecheck AGDA_JOBS=1`, all gates, `milestone-lint` and the tests. Then profile with `--profile=modules` to confirm that no module slowed down.

## 5. Terminology follow-ups

The glossary entries were settled on 2026-10-08; the evidence is in `reports/term-evidence-2026-10-08.md`. Remaining items:

- **ja 前者.** It now renders predecessor and also means "the former". Re-read Base.SheafAccessibility and L.Mostowski sentences for ambiguity.
- **ja closure vs closedness.** Some ja titles use 閉包 for closedness: L.Coding.Closure (body 閉包データ) and SubformulaClosure (部分式についての閉包). Consider 閉性 or 閉じている. Update `site/reading-catalog.json` together with the files.
- **V.Model ledger tables.** They use bare 基础 / 基礎. Decide whether to write the full names.
- **Undecided local names.**
  - entry: zh 表项 in PinnedRecursion vs 条目 elsewhere;
  - bundle: ja 束，which also means lattice, in L.Hierarchy;
  - "numeral" in FOL.Coding (zh 数字，ja 数)：a different object;
  - presentation: ja 表示 in FOL.Semantics;
  - witness: ja 証拠 vs 証人 in FOL.LevyHierarchy and FOL.Absoluteness.
- **Reader-term upgrades.** Decide which advisory entries become reader terms, with `id`, recaps, `introduced_in` and a `term-intro`. Candidates: accessibility, bisimulation, gluing, eliminator, singleton, ordered pair, realizer, trichotomy, predecessor, witness, closure, univalence; also `id` for presentation, numeral and arity.
- **More candidate terms from the batch reports.**
  - hereditarily finite set：遗传有限集 / 遺伝的有限集合；
  - name：名字 / 名前；
  - level of a limit member：层次 / 水準，which clashes with universe level;
  - tally 清单，mask 掩码 / マスク，binder 约束子 / 束縛子，order data, step order.

## 6. Code observations from the batch reports

These are for the concept-interface round, not urgent. None is a correctness problem; all are unused or duplicated items.

- `NumeralBound.BoundOver` has an unused `ordλ`.
- `Quantification` has an unused alias `E`.
- `CodeShape.Peel` defines `UnSame`, which nothing uses.
- `payN` has an unreachable fallback.
- PinnedRecursion: the helper `at` takes an unused `refl` argument, and `Connectives` is opened but unused.
- SatisfactionClauseSemantics has an unused alias `E`.
- `tableBuild` takes an equation that its only caller fills with `refl`.
- `IsLevelₚ` is unused, and so is the module `WP` in `accByLevel`.
- `StepAt` is defined both in `OrderTable.Described` and in `NameComparison`.
- `codeOrder-fill` and `codeOrder-rep` each recompute `qz`.
- `isProp∈` duplicates `isProp∈ᵗ`.
- `record ZFLift` takes `zf₀` and never uses it.
- `Answers`, `Below` and `Below′` each have different meanings in different chapters.
- The catalog title of PinnedRecursion differs from its H1.

## 7. The assumption ledger for L (done 2026-10-08)

- **Result.** The construction of L and its basic axioms consume only Ω¬¬-resizing. The basic axioms are extensionality, foundation, empty set, pairing, union, Δ₀-separation and infinity; `L⊨Basic` proves them. Null resizing is spent only on separation and replacement (through reflection), power set, choice and GCH.
- **Code.**
  - `FOL.ZFModel`: `isBasicModel`, `BasicLift` and `assembleBasic`.
  - `L.Model`: `L⊨Basic (Ω₀r)`, `liftL`, `L⊨ZF` and `L⊨ZFC (Ωr)`.
  - Eleven tier modules take `Ω₀r` only.
  - Three NR uses were replaced through small copies: `⊨ᵐ-small`, `ord-tri` and `leastOrd`, which now takes `sP`. `Base.InternalClassical` gained `byCasesˢ` and `null→stableˢ`.
- **Follow-up.** Literary-audit fence sizes in the changed chapters:
  - L.Definability, the 53-line opaque block: split it per helper;
  - L.Model;
  - L.Stage `smallSmaller`;
  - L.Ordinal.Linear;
  - FOL.ZFModel, the new records and `assembleBasic`;
  - Base.InternalClassical.
- **Origin.** Theorems 2 and 3 can now present this ledger.

## 7a. Earlier note on the L ledger

- L modules take `Ωr : ΩResizing♯ ℓ` uniformly.
- A ledger for `L ⊨ ZFC` and `L ⊨ GCH` would need these, following V.Model:
  - a weak record;
  - a lift record;
  - an `assemble` step.
- It would also require auditing which L modules really consume `Ωr`. For example, the Recursion and NumeralBound modules only inherit `Ωr` through imports.

## 8. Website part of the stage-3 full gates

Do these after the prose and the renames:

1. `make check` and `make milestone-lint`.
2. `make site`, then `.venv/bin/python -m outcrop check-links <output>`.
3. Validate the search targets.
4. Run the browser fixtures from `scripts/tests/serve-boilerplate-regression.py` sequentially against the fresh runtime.
5. Do real browser checks of Origin and the batch-1 chapters: desktop and narrow widths, both themes, language switch, term hovers, definition modal.
6. State the coverage limits honestly: narrow Chrome is not iPhone Safari.

## 9. Wrap-up

- Update the README numbers: code lines, cold build time, peak RSS and dependency statistics. Also update the Groundwork summary and the charter's final text in all three languages.
- Update the memory notes, and write the final report to the owner in Chinese. It should include:
  - the incidents (the B09 agent ran `git checkout` on its own file);
  - the indivisible exceptions;
  - the term decisions.
- Stage 4, merging into `main`, needs separate authorization. Rehearse it in a temporary checkout first.

## 10. Deletions after the merge into `main` (stage 4)

These items are working material for this refactor. Delete them once their lasting content has been promoted to `AGENTS.md`, `site/` or the book.

- **`dev/resizing/`, the whole directory.** It holds `stage3/` (this task list, the prose brief, the batch tooling and the reports), the baseline measurements, surveys and the route-2 handoff. The prototypes, probes, research reports and open problems moved to `dev/findings/resizing/` on 2026-10-12, and the literature survey to `dev/literature/resizing-free-set-theory-2026-10-08.md`.
  - Remove the `dev/resizing/` mention from the `research/resizing` entry in `AGENTS.md`. The ledger rule and the proved ledgers stay in `AGENTS.md`.
  - Owner decisions deferred to the merge into `main` (2026-10-12):
    - `surjective-obligation-deferred.md`, a trilingual draft of a `FOL.Hyperdoctrine` lemma that is not in the book: insert it into the chapter or drop it.
    - Dangling references after the deletion: about 25 "archive:" citations of `stage3/reports/{perf-baseline,shared-satisfaction,formula-seals,redundancy}.md` in `dev/cubical-agda-performance.md`, the `aec30f8a` record in `baseline/README.md`, and 10 historical notes in `site/glossary.toml` citing `stage3/RENAME.md` and two stage-3 reports. Decide whether the handbook keeps the evidence inline and how the notes cite it.
- **Session scratchpad.** It is not in Git and needs no action.

These items are not temporary and stay:

- `dev/README.md`, the workspace guide, which is referenced by `README.md` and `docs/*/README.md`;
- `dev/cubical-agda-performance.md` and `dev/craft-base-classical-choice.md`, the two living handbooks (owner decision, 2026-10-08), which stay in the root of `dev/`.

For each file in `dev/literature/`, the owner decides; see the coordinator's list from 2026-10-08.

## 11. Origin refinement round 1 (owner, 2026-10-08)

**Done.**
- Universe level is 宇宙等级 and resizing is 降级 (zh, whole worktree).
- The Lévy hierarchy is Lévy 层谱，with 级别 for its level index; h-level is 同伦等级；累积层级 and 可构造层级 are unchanged.
- Origin's preface was revised.
- Nested term hovers and recap code rendering landed in Outcrop (87ee7bc).

**Running.**
- dense becomes irrefutable (不可反驳 / 反論不能) in prose, glossary and code, together with a sentence that explains the name "null".
- Outcrop: a show-original flag and a lightweight gloss (hover scheme B).

**Next：层/層 disambiguation, after the rename lands.**
- Scheme A covers zh and ja:
  - reader entries for the stage family (诞生层，极限层，有限层，后继层，充分层，超充分层，层索引，stage), the hierarchies (累积层级，可构造层级，Lévy 层谱)，presheaf, sheafified and sheafified accessibility;
  - explicit `[层]{.term-ref #stage}` / `#sheaf` markers on bare zh 层 (about 780);
  - ja bare 層 auto-matched to sheaf with `auto_exclude_ja`, and the 階層 family as entries.
- Rewrite instead of gloss:
  - zh 一层/两层/三层 (nesting) becomes 单重/双重/三重；
  - ja 二層/三層/何層/一層 becomes 二重/三重/何重/一段；
  - ja 最下層の宇宙 becomes 最低レベルの宇宙；
  - ja 層面 and 構文層 become 側面 and 構文の側；
  - ja 各層 means 段階 where it is a stage.
- Scheme B (the Outcrop flag and gloss) covers the remaining ordinary words：底层，外层，层面 and others.
- Add `{.Agda}` markup to the 36 glossary recaps that contain Agda notation, and fix the auto-link collisions in recaps that the hover agent found (高次帰納型，連言の項，宿主/ホスト).

**Outcrop plugin decisions (owner, 2026-10-08).** The design is the session scratchpad `o1/plugin-design.md`; copy it into Outcrop docs when work starts.
1. Plugins: deep notation, dotted operators, Cubical/HoTT lint and figures. ∎ stays in the base. So do theorem and proof labels and numbering, CJK typography and the inline-math review.
2. Config: `"plugins": {id: {"version": 1, ...}}`, a hard cutover with no aliases.
3. The typed constructor families (ℕ/Nat/Fin/Vec/List) stay in the base.
4. The Cubical dialect becomes a `cubical-conventions` plugin. The Cubical defaults are dropped from `AgdaPolicy.options`, so each project declares its options.
5. Plugins are in-tree (`outcrop.plugins.*`). No third-party registration API yet.
6. Deep notation is split into four plugins: universe-levels, numerals, projections and vectors, with `requires`/`after` edges.
7. Syntax help uses neutral Outcrop wording, with a Bedrock instance overlay that keeps "this book".
8. The figures, scene CSS and animations, become one plugin.
9. The font family names are kept.
10. Lantern has zero plugins and keeps ∎; Prism enables all plugins; a same-process leak test covers both.
11. Start after the two running tasks finish, with steps 1–2 (the skeleton).

## 12. Owner decisions, 2026-10-09

- Keep all of `dev/literature/`; none of it is temporary.
- The en avoid item "dense proposition" is added when `dev/resizing/` is deleted after the merge.
- The V.Constructions en title becomes "…in the cumulative hierarchy", and the zh charter follows the 层 conventions; the rename pass handles both.
- Open problem 7 (does pointwise resizing give universe smallness?) is recorded in `dev/findings/resizing/open-questions.md` and not pursued now.

## 13. Final naming, assumption gate and the resizing map (owner, 2026-10-09; done in the working tree)

- **Objects.** `hProp♯ ℓ₀ ℓ` is the general family again; `Ω♯ ℓ = hProp♯ ℓ ℓ`, `Ω♯⁺ ℓ = hProp♯ ℓ (ℓ-suc ℓ)`. The stable propositions one level up are called Ω⁺♯ in prose and written `Ω♯ (ℓ-suc ℓ)` in code.
- **Principles.** New `StableResizing` (`sr`) and `Ω⁺♯Resizing` (`Ω⁺♯r`) in `Base.Resizing`, with glossary entries `stable-resizing` and `omega-plus-sharp-resizing`.
- **Excluded middle.** `LEM`, `WLEM` (was `WEM`), `LEM♯` (same level, free: `excluded-middle₀ : LEM♯ ℓ`), `LEM♯⁺` (was `IEM`) and `LEMΩ♯⁺` (was `IEM♯`, the type of Theorem 0); derived names follow.
- **Gate.** `scripts/gate/check-assumptions.py` (`make assumption-gate`) replaces `check-host-lem.py`; its policy is `site/assumption-policy.json`, with the allowlist `Base.Resizing`, `Base.InternalClassical`. Tests: `scripts/tests/test_assumption_gate.py`.
- **Formalized map.** `Base.Resizing`: `codedTruth♯`, `lowerNull`, `Ω⁺♯→Ω♯⁺`, `isEmbeddingΩ⁺♯→Ω♯⁺`, `Ω⁺♯≃Ω♯`, the stable decomposition, `NullResizing→StableResizing`, `Ω♯⁺Resizing→Ω⁺♯Resizing`, `bit`, `bit♯`, `LEM↔isEquivBit`, `WLEM↔isEquivBit♯`, `LEM→Ω⁺Resizing`, `LEM→WLEM`, `WLEM→Ω⁺♯Resizing`, `WLEM→StableResizing`. `Base.InternalClassical`: `NullResizing↔NS`, `LEMΩ♯⁺↔NullResizing`, `isEquivΩ⁺♯→Ω♯⁺↔NullResizing`, `Ω♯⁺Resizing↔isEquivΩ⁺♯→Ω♯⁺×Ω⁺♯Resizing`. The non-implications of the map (its Q1 to Q7) stay unformalized remarks.

## 14. The null-resizing equivalence zoo, simplified (owner, 2026-10-09; done in the working tree)

- **Renames.** `NS` → `NullStable⁺`, `IR` → `NullResizing♯` (owner's name), `IRₚ` → `NullResizing♯ₚ`, `nullIR` → `nullNullResizing♯`; derived names follow (`LEM♯⁺→NullResizing♯`, `NullResizing♯→NullResizing`, `NullResizing→NullStable⁺`, `NullStable⁺→LEM♯⁺`, `NullStable⁺→NullResizing`, `NullResizing↔NullStable⁺`, `NullStable⁺→isEquivΩ⁺♯→Ω♯⁺`, `isEquivΩ⁺♯→Ω♯⁺→NullStable⁺`). This supersedes the `NS` and `LEMΩ♯⁺` names in §13.
- **Same-level twin.** New `NullStable ℓ`; `null→stable₀ : ∀ {ℓ} → NullStable ℓ`. `NullStable⁺ ℓ` moved to the first section of `Base.InternalClassical`, so that `Classical.null→stable : NullStable⁺ ℓ` (its three L consumers apply it fully and are unchanged).
- **Removed.** The type `LEMΩ♯⁺` and `LEM♯⁺→LEMΩ♯⁺`, `LEMΩ♯⁺→NS`, `LEMΩ♯⁺↔NullResizing`; `LEMΩ♯⁺` left the principle list of `site/assumption-policy.json`. Replaced by the converse of Theorem 0, `internal-excluded-middle⁻¹ : ((Q : Ω♯⁺ ℓ) → ⟨ Q ∨̃ ¬̃ Q ⟩♯) → NullResizing ℓ`, through `NullStable⁺`.
- **Presentation.** Three faces (size, stability, excluded middle), each with a free same-level twin; main cycle `LEM♯⁺ → NullResizing♯ → NullResizing → NullStable⁺ → LEM♯⁺`; two readings (Theorem 0 with its converse on truth values, the commutation `isEquiv (Ω⁺♯→Ω♯⁺)` on objects); the bridge `NullResizing♯→NullResizing`.
- **Use.** `L.GCH.SkolemHull.classical` is now Theorem 0 (`internal-excluded-middle` at the module's null resizing), with no inline re-proof.
- **Left.** `site/STYLE-agda.md`, `AGENTS.md`, the docstring of `scripts/gate/check-assumptions.py` and a synthetic case in `scripts/tests/test_assumption_gate.py` still list `LEMΩ♯⁺` among the principles; they were outside this task's writable paths.

## 15. `Sh♯` specialized to `Bool♯` (owner, 2026-10-09; done in the working tree)

- **Type.** The general HIT `Sh♯ ℓ X` (constructors `η`, `glue`, `glue-β`, `sep`, `trunc`) was used only at `X = Bool`. It is replaced by the top-level `data Bool♯ (ℓ : Level) : Type (ℓ-suc ℓ)` with point constructors `true♯ false♯` and the same `glue`, `glue-β`, `sep`, `trunc`.
- **Eliminators.** `Bool♯-rec` and `Bool♯-rec-glue` (module parameters `setY sY (t f : Y)`), `Bool♯-elimProp pZ t f g`. The `η` clause became two point clauses; `ℓx` and `X` are gone.
- **Theorem.** `Bool♯≃Ω♯ : ∀ {ℓ} → Bool♯ ℓ ≃ Ω♯ ℓ`. The local `bit` was dropped (`toΩ♯` passes `(⊤ , null⊤ ℓ)` and `(⊥ , null⊥ ℓ)` to `Bool♯-rec`), and `ηCase` split into `trueCase` and `falseCase`. The proof structure is otherwise unchanged.
- **Prose.** The section "What Ω♯-resizing says" introduces the sheafified Booleans directly; the topos remark and the recap use `Bool♯ ℓ`. The `sheafified` glossary note now cites `Bool♯`.
- **Cost.** `Base.Resizing` cold with warm dependencies, `--profile=modules`, three runs each in the same staged tree: old 391/382/383 ms, new 389/376/376 ms (no change beyond noise).

## 16. Composite arrows removed from the resizing map (owner, 2026-10-09; done in the working tree)

- **Principle.** A relation that follows by chaining existing arrows gets no lemma of its own. Pairing lemmas `A↔B` stay.
- **Removed.** `WLEM→Ω♯Resizing` (unused), `WLEM→StableResizing` (= `Ω⁺♯Resizing→StableResizing ∘ WLEM→Ω⁺♯Resizing`), `Classical.stable↔null` (unused), `NullResizing→NullStable⁺` (= `Classical.null→stable`), `NullStable⁺→NullResizing` (the cycle composite, now written inline in `NullResizing↔NullStable⁺`, `internal-excluded-middle⁻¹` and `isEquivΩ⁺♯→Ω♯⁺↔NullResizing`).
- **Added.** `lowerLEM : ∀ {ℓ} → LEM (ℓ-suc ℓ) → LEM ℓ` and `lowerWLEM : ∀ {ℓ} → WLEM (ℓ-suc ℓ) → WLEM ℓ` in `Base.Resizing`, by deciding the `Lift` of the proposition.
- **Moved.** `LEM♯⁺` (now a top-level definition) and `NullStable⁺→LEM♯⁺` moved to the first section of `Base.InternalClassical`, next to `NullStable⁺`. `NullResizing♯` became a top-level definition (same type). `Classical.excluded-middle = NullStable⁺→LEM♯⁺ null→stable`, with its type unchanged; the backward half of `LEM♯⁺↔NullResizing` is `Classical.excluded-middle`.
- **Composites kept.** `Ω♯⁺Resizing→Ω⁺♯Resizing` is a pure chain (`StableResizing×Ω♯Resizing→Ω⁺♯Resizing` applied to `NullResizing→StableResizing ∘ Ω♯⁺Resizing→NullResizing` and `Ω♯⁺Resizing→Ω♯Resizing`); `NullResizing→StableResizing` is `nr` precomposed with `lowerNull`. Both are left for an owner decision. `Classical.¬¬→∥∥♯` no longer has a consumer.
- **Cost.** Cold with warm dependencies, `--profile=modules`, three runs: `Base.Resizing` 385/380/380 ms, `Base.InternalClassical` 118/110/110 ms.

## 17. Atomic restructure (owner, 2026-10-10; committed)

- **Concepts.** Only atoms are Agda definitions, all in `Base.Resizing`: `NullResizing`, `StableResizing` (NR → SR), `Ω♯Resizing`, `CoveredResizing` and `Ω♭Resizing`. Composites (`PropResizing`, `ΩResizing`, `Ω⁺Resizing`, `Ω♯⁺Resizing`, `Ω⁺♯Resizing`, `NullLEM`, `LEM⁺♯`) are not defined; their equivalence with conjunctions of atoms is prose only. The word "dense" is not used.
- **Assumption.** Two parameters `(nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ)`; each module takes only the atoms it consumes. Theorems 1–3 take both; Theorem 0 is `Classical.excluded-middle` from `Base.ResizedLEM`.
- **Chapters.** `Base.DoubleNegationSheaf` (connective generalization only); `Base.InternalLEM` (new; free reasoning: `LEM♯`, `Bool♯`, `hasSize`/`isEssSmall` and the small-copy tools); `Base.Resizing` (atoms; the decomposition `split`/`irrefutableOuter`/`Ω♭`/`hProp≃ΣΩ♭` sits in the section on the two atoms outside the sheaf); `Base.ResizedLEM` (renamed from `Base.InternalClassical`; the meaning). All six opening chapters are strict.
- **Part names.** A proposition splits into its *inner part* `¬¬A` and its *outer part* `¬¬A → A`. They are italic, not glossary terms, and are rendered 层内部分 / 层外部分 in Chinese and 層内部分 / 層外部分 in Japanese. "Irrefutable" stays only as the property word.
- **Gate.** `site/assumption-policy.json` lists the two chapters under `chapter_names`, so importing them is not a mention of a principle.
- **Measurement.** `make typecheck-cold`: 197.05 s, peak 1.60 GB, one Agda process, against 197.29 s / 1.68 GB at 6064fbac. Non-blank staged code lines 27,574 against 27,589; 123 modules against 122.
- **Open.** 34 sites `open Connectives {ℓ}` leave the second level to unification (I-4); a candidate for small-module slowdowns seen in the P2 profile, not yet measured.

## 18. Prose batches B22–B38 finished (2026-10-10)

- All 17 batches are committed (75926b85 … 851c9c6c); summaries are in `reports/B22.md` … `reports/B38.md`. Every batch kept its code lines identical to the previous commit.
- `check-glossary.py --check` was added to the batch acceptance list after B26/B27 showed that the pre-commit gate scans the whole tree.
- Cross-batch term-drift scan (langscan). Unified renderings:
  - ja 最小証人 → 最小の証人
  - zh 一步闭包 → 闭包步骤
  - ja 閉包の操作 → 閉包の一ステップ
  - zh 抽屉原理 → 鸽笼原理

  Kept: ja 逆像 (inverse image of a set) and 原像 (a preimage element) are distinct senses. The ¬¬-dense remark in `Base.DoubleNegationSheaf` is the owner-approved literature note from ad741417.
- **For the owner (terminology).**
  - Both *stage* and *sheaf* have the zh rendering 层 in the glossary. Chapters disambiguate with explicit `term-ref #stage`. A distinct zh rendering for stage would remove the collision.
  - Unregistered renderings now used consistently across chapters are candidates for glossary entries. Each line gives en, zh and ja:
    - small copy / 小副本 / 小さな複製
    - least witness / 最小见证 / 最小の証人
    - payload / 载荷 / ペイロード
    - tag / 标签 / タグ
    - environment tower / 环境塔 / 環境の塔
    - approximation / 逼近 / 近似
    - closure step / 闭包步骤 / 閉包の一ステップ
    - start set / 起始集合 / 始集合
    - default element / 默认元素 / 既定の要素
    - pigeonhole principle / 鸽笼原理 / 鳩の巣原理
    - diagonal set / 对角线集合 / 対角線集合
    - transversal / 横截集 / 横断集合
    - generator / 生成元 / 生成元
    - Hartogs ordinal / Hartogs 序数 / Hartogs 順序数
  - The chapters write "domain of a function" as 定义域 / 定義域. The glossary term *domain* (of a structure) is 论域 / 論域.
- **Code observations from the batches (candidates, unchecked):** `HullExt.refute` is redundant (extensionality gives the path directly); `decode-num` duplicates `ω-num` in `ConstructibleHull`; unused imports or aliases (`SemV` in ConstructibleHull, `module SV` in CardinalAbove, several in `Condense′` and `HullStage`); unused hypotheses (`κ∉ω` in `succ-into-power`, `oβ` in `finite-excl-ω`, two hypotheses of `CardAboveLᵀ`, `Z⊆` in `OneStep`); the Gödel order lacks irreflexivity, so it is not an `SWO♯`; several "Δ₀ description" titles have no Δ₀ certificate in the current code.
- **Superscript (owner, 2026-10-10).** `Ωⁱʳʳ` became `Ω♭` (`Ω♭Resizing`, glossary id `omega-flat-resizing`): the abbreviation of irrefutable read as a notion inside the sheaf, while `Ω♭ ℓ` is where the outer parts live, the fibre over truth of the inner part. The chapter notes that this ♭ is not the flat modality of cohesive type theory.
- **Ω♭ named as the outer parts (owner, 2026-10-10).** "Irrefutable" stays the property word book-wide (a book-wide rename to "covering" was considered and rejected). `Ω♭ ℓ` is described as the type of outer parts, as `Ω♯ ℓ` is the type of inner parts; the pointwise outer atom keeps the name covered resizing, so the size dimension never says "covered".

## 19. Site build and browser acceptance (2026-10-10, at 95b1356a)

- `make site` exit 0; a fresh render (`make site-render SITE_OUT=_build/site-accept3`) has 265 modules × 3 languages, and `outcrop check-links` finds 0 broken links in 803 pages. The default `_build/site` still holds stale pages of deleted chapters (Base.Classical, Base.InternalClassical, V.Smallness), because rendering does not remove old outputs.
- Fixtures (Playwright 1.60, Chromium 148 and desktop WebKit 26.4): all 13 pass in Chromium; WebKit passes 12, and mobile-reader stops at text-size-adjust, which desktop WebKit does not implement. Real iPhone Safari is not covered.
- Affected chapters (Origin, the six Base chapters, L.Model, L.GCH.Theorem, L.GCH.SkolemHull) in both engines, three languages, 1280 and 390 px, light and dark: no page errors, no HTTP errors, no horizontal overflow, no figure overflow. ♭, ♯ and ⁺ render in code and figures.
- **Resolved on 2026-10-11** (Outcrop 7f72947): the detached-scope error in `deep-notation` and the small bare ♭ and ♯ in prose. See §20.

## 20. Optimization, cleanup, terminology and Origin review (2026-10-11)

**Performance.**
- Commits 05f9ab8d to ca17df65, then 3f4819e6 and 19e66544. Reports in `reports/`: perf-baseline, redundancy, ledger-names, shared-satisfaction, formula-seals, cleanup.
- Seven formula builders are sealed: DefAt, CodesAt, satGraphOn, towerAt, closedAt and tableAt. StepAt's seal was removed (handbook S-16).
- L has one satisfaction instance, `AbsL`, in L.Constructible.
- Measurements:
  - cold typecheck about 123 to 132 s, depending on the day, against 194.6 s before;
  - peak RSS 1.55 to 1.68 GiB;
  - 26,922 code lines.
- README records the latest figures only, by owner rule.
- Handbook: rule S-16 and new evidence (5be2ec1a).

**Cleanup.**
- Duplicates unified: Holds, skip (was ρ) and ev-wk.
- ZFLift and BasicLift lost their unused parameter.
- Named axiom types are used in V.Model and most of L.Axioms. L separation and replacement keep their hand-written types, because the named spelling made CodeSet four times slower.
- Unused hypotheses removed from SuccIntoPower, finite-excl-ω, CardAboveLᵀ, OneStep, step-count, SuccCardExists and no-fin.
- §6 is done or answered in `reports/cleanup.md`.

**Terminology.**
- The owner answered every question in `reports/terminology-decisions.md`. It was applied in 2c20a21c and 9ae74ef5. Key rulings:
  - the zh rendering of stage is unchanged;
  - the term is the adjective irrefutable, with the proposition as a form;
  - rank covers every well-founded measure, including FiniteStageOrders' table rank.
- Outcrop's glossary matching is one model, `core/term_matching.py` (Outcrop 1a448b3), with `auto_phrases_<lang>`.
- Fixed phrases are registered and several entries became automatic (2f29e49e, `reports/auto-phrases.md`).
- §3 item 1 is done: all 119 fence-size findings were split and the audit reports 0 errors (f1316b4b, `reports/fence-splits.md`).

**Origin and site texts, owner review in progress.**
- The preface now:
  - finds classical logic in double-negation sheaves;
  - mentions resizing once and says that every milestone assumes it;
  - accounts for the principles across the whole inquiry.
- The milestones are Theorems 0 to 2: V⊨ZF, L⊨ZFC and L⊨GCH. L is introduced as an inner model of V♯, and there are no links on ZF, ZFC or GCH.
- Former Theorem 0 (internal excluded middle one level up) is no longer a milestone. Citing chapters name `excluded-middle` instead.
- The site description, the Ask AI project text, the README and the charter no longer count the resizing atoms.

**Open.**
- Stage 4, the merge into main, waits for the owner's final manual acceptance and for human review of the first ten Base chapters.

**Closed later on 2026-10-11.** Remaining ja former/latter anaphora rewritten (b1d6ea6d, beb104ec); Δ₀ certificates for SatisfactionDescription and DefinablePowerSetDescription (4533cd6b); exported Answers/Below given one meaning each (4533cd6b); PinnedRecursion title aligned; all 1,289 inline Agda scope findings fixed and the rule set to error mode (e31c7801, 312513b5, 7d44a208, c1dfd6a8); subscript names and clash removal in the satisfaction clause chapters (ebfe3db2, 6c77feed). Remaining name: the public `At.qS` (tower entry) in L.Coding.SatisfactionClauseSemantics, used by CodeDomainAdequacy and ConstructibleHull, keeps its q.

## 21. Route-2 migration of the whole library (owner, 2026-10-12; authorized)

Owner decisions (2026-10-12), recorded in `dev/resizing/stable-truth-2026-10-12/HANDOFF.md` and
the design page https://claude.ai/artifact/DP2aZiiZXzCALviQbUPVbP:

- Truth values of the models: the stable reading `Ω♯ (ℓ-suc ℓ)` (∨, ∃ as ¬¬ forms).
- The book assumes `(Description)(Ω♯Resizing)`; `Description = isSheaf (ℓ-suc ℓ) V♯`
  (no abbreviation, see 21.1), defined in `V.Description`; `StableResizing` is derived
  (`description→sr`) and passed only to modules that use it alone; `NullResizing` leaves the
  milestones.
- `FOL.ZFModel.Replacement`: internal hypothesis, data conclusion; ledger row "Description".
- Base has three chapters: `Base.DoubleNegationSheaf` (minus `Ω♯⁺`, `Ω♯⁺≡`, `↑⁺`),
  `Base.InternalClassical` (renamed from `Base.InternalLEM`; en "Internal classical logic"),
  `Base.Resizing` (en "Resizing principles"); the zh and ja titles are applied to the catalog in wave M5.
  `Base.ResizedLEM` is dissolved.
- Everything not involving resizing goes to `Base.InternalClassical`: `LEM`, `WLEM`, `bit`,
  `bit♯` and their characterizations, `LEM→WLEM`, `lowerLEM`, `lowerWLEM`, `hasSize` and the
  small-copy lemmas, `Stable≡`, `Extraction`, `isSheaf⁺ ⟺ Extraction`. `Bool♯` moves to
  dev/findings.
- `Base.Resizing`: `isEssSmall`; the truth-value chain; `PropResizing` (defined, with
  `PropResizing↔isEquivLift`), `NullResizing`, `StableResizing`; `ΩResizing` (defined),
  `Ω♯Resizing`, `Encoding`; the grid implications; the sheaf lift: `SheafLift` (defined),
  `NullResizing↔SheafLift`, `StableResizing ⟺ isSheaf⁺ (Ω♯ ℓ)`; the book's assumption.
  `CoveredResizing`, `Ω♭`, `Ω♭Resizing`, `split`, `hProp≃ΣΩ♭`, the `↑⁺` factorization,
  `LEM♯⁺`, `WLEM♯⁺`, `module Classical` move to dev/findings.
- Assumption gate: allowed modules become `Base.InternalClassical` and `Base.Resizing`.

Waves (each: one Opus implementer, coordinator verification, one local commit; budgets and
stop rules from `dev/cubical-agda-performance.md`, at most one Agda process per agent and two
machine-wide):

| Wave | Content | Gate |
| --- | --- | --- |
| M0 | Base, additive: new content in InternalLEM and Resizing (stable connectives, `classical`, `Stable≡`, `Extraction`, `isSheaf⁺`, `PropResizing`, `ΩResizing`, `lift`, `SheafLift`, the new equivalences) with trilingual prose | `make check` |
| M1 | FOL generic over truth values: `stableTruth`, `FOL.ZFModel` over `TruthValues`, replacement with an internal hypothesis, `FOL.Absoluteness`, `Pullback`; present consumers keep `sheafTruth` | `make check`, cold time within +5 % |
| M1.5 | Remove the M0 aliases (21.1, step 1) before any later wave spreads them | `make check` |
| M2 | `V.Description`; `V.Model` in the stable reading; `V⊨ZF (ds)(Ω♯r)` with its ledger | `make check` |
| M3 | L core in the stable reading (reflection, axioms, `L.Model`, choice), `nr` replaced by `ds`/`sr` | `make check` |
| M4 | L cardinal and GCH layer in the stable reading; `L⊨GCH (ds)(Ω♯r)`; Origin statements | `make check`, `make milestone-lint` |
| M5 | Cleanup: remove `Ω♯⁺`, `↑⁺`, unused sheaf-reading pieces; dissolve `Base.ResizedLEM`; rename `Base.InternalLEM` to `Base.InternalClassical`; final Base layout; move removed material to dev/findings; assumption policy and its tests, AGENTS.md, site docs, glossary (delete and update entries), catalog, README, browser tests | `make check`, `make milestone-lint` |
| M6 | Prose: the three Base chapters and every chapter whose statements changed, with the summary figures of the design page | literary audit, inline-LaTeX gate |
| M7 | Full acceptance: re-measure cold build time (`make typecheck-cold`, one process), non-blank Agda line count and peak RSS (maximum over runs, H-14), and update the README figures in place; site build, links, browser regressions | recorded in this section |
| M8 | Hand-off: one final local commit (no push); then notify the session on `research/forcing` to back-merge `research/resizing` and start its own migration onto the new foundation | message sent and acknowledged |

### 21.1 Naming and the connectives (owner, 2026-10-12)

- No names with a superscript plus in the book (code, prose, glossary, catalog): no `V⁺`, `∃⁺`,
  `isSheaf⁺` and the like. Conversation and dev/findings may use them. `ˢ` is taken by the sheaf
  reading and is not a replacement.
- No alias families for existing vocabulary. M0's `_∧⁺_ _⇒⁺_ ¬⁺_ ∀⁺` are aliases of
  `_∧̃_ _⇒̃_ ¬̃_ ∀̃`, and `isSheaf⁺` of `isSheaf (ℓ-suc ℓ)`.
- One connective family on the stable propositions `Ω♯ k` of a single level, defined by one
  principle: each connective is the reflection of its type former (`×`, `→`, `Π`, `¬`, `⊎`, `Σ`)
  into `Ω♯ k`. At a single level the reflection is `¬¬`, packaged as one operator
  (working name `¬¬♯ : Type k → Ω♯ k`). Stable propositions are closed under `×`, `→`, `Π`, so
  `∧̃ ⇒̃ ∀̃ ¬̃` stay the type formers themselves (definitional); `∨̃ ∃̃` become
  `¬¬♯ (A ⊎ B)` and `¬¬♯ (Σ x. φ)` (the negative translation). Short lemmas make the
  uniformity visible: `¬¬♯` is the identity on stable types, and each of `∧̃ ⇒̃ ∀̃ ¬̃` equals the
  reflection of its type former (a path in `Ω♯ k`).
- `∥_∥♯[_]` stays as a type former with its eliminators (`rec♯`, `bind♯`, `extract`) and for
  the membership characterizations of `V♯` (`pair→`, `⋃→`, `ω→`, ...); a lemma pair states that
  at a single level it agrees with `¬¬`. It no longer defines connectives.
- Steps. (1) Wave M1.5, after M1: delete `_∧⁺_ _⇒⁺_ ¬⁺_ ∀⁺` (use the tilde names) and
  `isSheaf⁺` (write `isSheaf (ℓ-suc ℓ)`); the stable `∨`/`∃` live only as fields of
  `stableTruth` until step 2; lemma names lose the plus. (2) Wave M5, after L has moved: verify
  that FOL, V and L use no two-level connectives, restrict `Connectives` to one level, redefine
  `∨̃ ∃̃` through `¬¬♯`, delete `sheafTruth` and the two-level variant (to dev/findings).
- `Separated` (two points of a sheaf one level up, separated by a small predicate, give
  `StableResizing`) becomes a visible named lemma in `Base.Resizing` (M5); `V.Description`
  derives `Description → StableResizing` as its instance at `∅`, `{∅}`, `∅ ∈ _` (M2).

### 21.2 Two readings stay; the remaining plus names (owner, 2026-10-13)

- Option A adopted. M3 proved that under the description principle a sheaf existential over `L`
  with a stable body is stable (`stable∃L`), so the sheaf and stable readings agree on every
  formula over `L` (`agree`; `agreeΔ₀` with `Ω♯Resizing` alone). L's internal chapters keep the
  sheaf reading (strong existence); the model theorems use the stable reading.
- This replaces step (2) of 21.1: `Connectives` keeps its two levels and serves the sheaf reading;
  `∨̃ ∃̃` keep their definitions through `∥_∥♯[_]`; `sheafTruth` stays. The stable reading has no
  named connective family: `stableTruth` writes its disjunction and existence with `¬¬♯`. The
  single principle is presented as: a connective is the reflection of its type former; the
  reflector depends on the test level (the higher inductive `∥_∥♯[ ℓ ]` one level down, `¬¬` at
  the same level).
- The qualified modules `V.Description.Stable` and `L.Constructible.Stable` are the final names of
  the stable-reading structures.
- Wave M5b removes the remaining plus names from the book: `Ω♯⁺ ℓ` is written out as
  `hProp♯ ℓ (ℓ-suc ℓ)` (no abbreviation, as for `isSheaf (ℓ-suc ℓ)`), `Ω♯⁺≡` and `inD⁺` get plain
  names, and the reader term "Ω⁺-resizing" is deleted: the composite it named is
  `PropResizing` together with `ΩResizing` (the top row of the grid, middle and right; de Jong and
  Escardó's Ω-resizing), stated in prose without a symbol. The grid's top-right cell is
  `ΩResizing` (`hProp ℓ` essentially small), which alone does not give the description principle.


### 21.3 Acceptance (M7, 2026-10-13, at 2d2ee764 plus the fixture edits below)

Logs, scripts and screenshots are under `_build/m7/`.

**Measurements** (no other Agda process on the machine; one process from this wave).
- `make typecheck-cold`, three sequential runs, each under `/usr/bin/time -l`, all exit 0.
  Agda time from `_build/benchmarks/typecheck-cold.time`, RSS from the outer `time -l`:

  | Run | Agda real | Outer real | Max RSS |
  | --- | --- | --- | --- |
  | 1 | 132.83 s | 133.04 s | 1,753,399,296 B (1.63 GiB) |
  | 2 | 131.56 s | 131.74 s | 1,801,273,344 B (1.68 GiB) |
  | 3 | 134.50 s | 134.69 s | 1,801,273,344 B (1.68 GiB) |

  README figure: median 132.83 s, maximum RSS 1.68 GiB (H-14). Spread 2.2 %.
- `.venv/bin/python scripts/gate/count-agda.py`: 123 modules, 27,479 nonblank code lines
  (27,825 code, 147,000 physical).
- Dependency graph: `scripts/README.md` documents no command for the graph figures. They were
  computed with `outcrop.core.source_syntax.imports` and
  `outcrop.site.dependency_graph.reduced_edges` over `src/` (script `_build/m7/graph_metrics.py`),
  which reproduces the recorded 2026-10-11 figures exactly at 1c8c443c (123, 1,694, 231, 33).
  Now: 123 chapters, 1,780 unique direct imports, 237 transitively reduced edges, longest chain
  33 modules. The site build's depmap reports the same 1,780 edges.
- `README.md`, `docs/zh/README.md` and `docs/ja/README.md`: the two metric paragraphs updated in
  place, dated 2026-10-13. `make docs-prose-gate` exit 0.

**Site build.** `make site SITE_OUT=_build/site-m7 AGDA_JOBS=1` exit 0, 1,091 s, peak RSS
2.35 GiB (the cache found changed Agda inputs and rebuilt the compiler evidence and semantic
products). 265 modules (123 internal) × 3 languages; runtime `0116a1f9f69bf7e3`.
`outcrop check-links _build/site-m7` exit 0: 1,243,134 relative links across 803 pages,
0 broken. `outcrop check-search _build/site-m7` exit 0: 55,410 entries, 93,054 destinations,
0 broken.

**Browser fixtures.** Server `scripts/tests/serve-boilerplate-regression.py --site
_build/site-m7 --port 18791`; Playwright 1.56.1 headless Chromium 141.0.7390.37, 1280 × 900,
run sequentially (`_build/m7/fixtures.cjs`). First run: 10 of 13 passed. Three fixtures asserted
content that the route-2 waves removed; each target was replaced by a current equivalent, no
assertion removed or loosened:
- `browser-boilerplate.html`, "modal mirrors full article tables": the modal shows
  `Base.DoubleNegationSheaf` (since e1618ff9) but the count was compared with the fixture's main
  page, now `Base.Resizing`, which has no table since M6a. The comparison now uses the displayed
  article (`sheafDoc`), still requiring equality and at least one table.
- `browser-code-padding.html`: the nested anchor line `back : (u : Σ[ R ∶ Ω♯ ℓ ] Fibre R) →`
  left the book in M5a (now `dev/findings/resizing/probes/OuterPart.agda`); replaced by the
  nested line `glueHProp♯ : (P : hProp ℓ₀) → isIrrefutable P →` in
  `Base.DoubleNegationSheaf`, which overflows in a fold at both 390 and 900 px.
- `browser-mobile-reader.html`: the applied projection `nr A nA .fst` is gone from
  `Base.Resizing` prose; replaced by `pr A .fst` there. The fullscreen and modal-restoration
  section needs a chapter whose last AST code lies near the bottom; `Base.Resizing` now ends with
  figures and prose (last leaf at 72 % of the page, the check needs 80 %), and its QED theorem
  `WLEM♯⁺→StableResizing` left the book in M5a. The section now loads
  `Base.InternalClassical` (last leaf at 88 %) with the QED theorem `LEM→WLEM`.

Final run, all 13 pass:

| Route | Result |
| --- | --- |
| /regression | PASS 134/134 |
| /padding-regression | PASS 240/240, nested coverage |
| /directory-regression | PASS 127/127 |
| /appearance-regression | PASS 136/136 |
| /universe-regression | PASS 72/72 |
| /fonts-regression | PASS 15/15 |
| /mobile-reader | PASS 73 |
| /header-shell-regression | PASS |
| /punctuation-regression | PASS |
| /notes-regression | PASS |
| /mathematical-notation-regression | PASS 77/77 |
| /projection-regression (Outcrop) | PASS 606 |
| /ask-ai-regression (Outcrop) | PASS 7/7 |

The padding fixture's result POST exceeds the server's 64 KiB limit and gets HTTP 400 (console
error only; the fixture result is unaffected).

**Interactive acceptance** (`_build/m7/accept.cjs`, results in `_build/m7/accept.json`,
screenshots in `_build/m7/shots/`, `_build/m7/shots-narrow/`, `_build/m7/sheets/`). Headless
Chromium with real input events; the narrow runs use touch emulation. This is not real iPhone
Safari evidence.
- Pages: `Base.DoubleNegationSheaf`, `Base.InternalClassical`, `Base.Resizing`, `V.Description`,
  `V.Model`, `L.Model`, `Origin` (`index`); en, zh, ja; 1280 × 900 desktop and 390 × 844 touch;
  light and dark preference: 84 loads, all HTTP 200, dark applied exactly in the dark runs, no
  page-level horizontal overflow, no broken images.
- Code hover: three identifiers per load (mouse hover on desktop, tap on touch), 252 of 252
  showed a type (name popup or type inspector); no first tap opened a modal.
- Definition modal (desktop click on a code identifier): 42 loads, 41 ready on the first run with
  the right localized title and URL unchanged; the 42nd (`V.Model`, zh, dark) hit a transient
  local-server connection reset and passed on rerun.
- Search, from `Base.Resizing`, desktop and touch, en/zh/ja, queries `Description`, `¬¬♯`,
  `Separated`, `描述原理`: 24 of 24 returned results (first hits `V.Description` `Description`,
  `Base.InternalClassical` `¬¬♯`, `Base.Resizing` `Separated`, zh `V.Description` chapter); the
  first result navigated each time and the target anchor existed in all 18 results with a hash.
- Figures: 8 figures (2 + 1 + 5) in the three Base chapters, screenshots for every language,
  width and theme, reviewed visually; a geometry check compared every positioned label with the
  SVG box containing it at 1600, 1280, 1024, 900, 768, 600, 480 and 390 px. Captions lie inside
  their figures; no figure is clipped or leaves the page.

**Defects found (not fixed).**
- `Base.Resizing`, figure `fig-copies-and-sheaf-lifts`, en only, desktop widths 900 to 1600 px,
  both themes: the second line of the `Separated` box (`isSheaf (ℓ+1) X, S a₀, ¬ S a₁ ⇒
  StableResizing ℓ`) fills its 304 px box with 0.2 px margins (1.4 px at 900 px), so the text
  touches both borders and the incoming arrowhead. zh and ja have wider columns and pass.
  Screenshot `_build/m7/shots/Base.Resizing-en-desktop-light-fig2.png`, zoom
  `_build/m7/sheets/zoom-fig2-en-desktop.png`.
- `Base.Resizing`, figure `fig-base-summary`, 390 px, all languages: in the stacked layout the
  arrows into and out of the dashed frames (`Description ℓ`, `Ω♯Resizing ℓ`) cross the dashed
  border and touch the inner box (cosmetic). Zoom `_build/m7/sheets/zoom-fig4-en.png`.
- `site/project.json` (Ask AI guide and project texts, lines 71, 79, 95, 111) still says the
  milestones need null resizing `NullResizing ℓ` and Ω♯-resizing; the code assumes
  `(ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ)`.
- Observation: some definitions have no `data-name` on their defining anchors (for example
  `isSheaf↔Extraction`, `LEM↔isEquivBit`, `classical`, `Extraction` in
  `Base.InternalClassical`), while others do. Hover and the modal work for them; only fixtures
  that look definitions up by `data-name` are affected. Not investigated further.

**Not covered.** Real iPhone Safari and desktop WebKit (only Chromium ran); the dependency graph
page, routes and Ask AI beyond their fixtures; keyboard-only navigation beyond the fixtures.
Harness note: in headless Chromium, a Playwright element screenshot taller than the viewport
overrides the device metrics and flips the `(hover: none), (pointer: coarse)` query to false,
after which a tap behaves as a desktop click. Touch checks therefore ran before any figure
screenshot, and narrow figure screenshots use a 390 × 1400 viewport.

Coordinator follow-up (2026-10-13): defects 1 and 2 fixed in the figure generator (the `Separated`
box widened from 330 to 400 units; the narrow chains of `fig-base-summary` spaced 26 instead of 18
units so that arrows stop outside the dashed frames), re-placed into `Base.Resizing` and inspected
in a semantics-free preview at 1280 and 390 px (en, light); defect 3 fixed in `site/project.json`
(the Ask AI guide and project texts in en, zh, ja now name the description principle and
Ω♯-resizing). Observation 4 (definitions without `data-name`) is left for an Outcrop review.

### 21.4 Correction of the naming rule; single-reading assessment (owner, 2026-10-13)

- The owner's rule was misread in 21.1/21.2. It means: do not add new names with a superscript plus
  without need; it does not mean removing the plus names the book already had. Wave M5b removed
  pre-existing names under the misreading; they are restored: `Ω♯⁺ ℓ = hProp♯ ℓ (ℓ-suc ℓ)` (591
  occurrences before M5b), `Ω♯⁺≡` (234), `inD⁺` (13), and the reader term "Ω⁺-resizing"
  (`proposition-universe-resizing`), together with prose that M5b reworded only because of the
  rule. The other removals stand: M0's connective aliases (an alias family, removed in M1.5 for
  that reason) and the material that left the book with `Base.ResizedLEM` (planned in 21).
- The owner leans towards migrating L's internal chapters to the single stable reading (option B,
  reversing 21.2 option A) and asks for an assessment first.

- `isSheaf⁺` is not restored (owner, 2026-10-13): a concept gets its own name only when it is used
  often and its arguments cannot simply be written or inferred. `isSheaf (ℓ-suc ℓ) X` occurs in 10
  code lines (Base.Resizing 6, Base.InternalClassical 3, V.Description 1).

### 21.5 Option C, C' and the strong/weak marks (owner, 2026-10-13)

- Option C adopted (two forms in code, one logic in the exposition: the stable reading is the logic
  of set theory, the sheaf reading is the strong form a construction provides). Option D (all
  strong) is recorded in dev/findings (`principles/strong-reading-under-description.md`, probe
  `StrongReadingV.agda`, commit 46e08dc5).
- C': the theory of ordinals and rank moves to V regardless of C/D (it is about V♯, not L):
  transitive sets and `IsOrd` from `L.Constructible`, `L.Ordinal`, `L.Ordinal.Linear`, `L.Rank`
  become V chapters before `V.Description`; the least ordinal as data (`describeLeastOrd`, the
  generic part of `L.Stage`) moves to `V.Description`.
- Marks (scheme 1): a tilde marks the strong form (sheafification), a bar marks the weak form
  (¬¬-closure), on exactly the notions that differ: `∨̃`/`∨̄`, `∃̃`/`∃̄`, satisfaction `⊨̃`/`⊨̄`,
  semantic brackets `⟦_⟧̃`/`⟦_⟧̄`, structures `𝒮̃ᵥ`/`𝒮̄ᵥ` and `𝒮̃ʟ`/`𝒮̄ʟ` (strong side renamed too,
  for symmetry). `∧̃ ⇒̃ ¬̃ ∀̃` are shared (the same function in both forms). Truth-value types stay
  `Ω♯⁺ ℓ` and `Ω♯ (ℓ-suc ℓ)`. The `Stable.` prefixes and chapter-local aliases (`SV.stable∈`,
  `⊨ᵐ`) go. Outcrop must render every mark exactly above its base (owner: `⊨̃` and `⟧̃` do not
  without special handling): extend the operator font and the grapheme wrapper.
- Order: W1 Outcrop rendering (with the choice between U+0304 and U+0305 for the bar) in parallel
  with W2 (C'); then W3 the renames; W4 the option-C prose (Base chapters 1 and 2 from the reviewed
  draft, then the other chapters' wording); then M7 re-measurement and acceptance; then M8.

### 21.6 Acceptance after option C (M7 second pass, 2026-10-13, at bdd707a7 plus the fixture edits below)

Logs, scripts, screenshots and contact sheets are under `_build/m7final/`.

**Measurements** (no other Agda process on the machine before or during each run; one process
from this wave).
- `make typecheck-cold`, three sequential runs, each under `timeout 600 /usr/bin/time -l`
  (`_build/m7final/cold3.sh`), all exit 0. Agda time from `_build/benchmarks/typecheck-cold.time`,
  RSS from the outer `time -l`:

  | Run | Agda real | Outer real | Max RSS |
  | --- | --- | --- | --- |
  | 1 | 128.25 s | 128.47 s | 1,812,250,624 B (1.69 GiB) |
  | 2 | 123.34 s | 123.53 s | 1,849,524,224 B (1.72 GiB) |
  | 3 | 123.86 s | 124.04 s | 1,849,540,608 B (1.72 GiB) |

  README figure: median 123.86 s, maximum RSS 1.72 GiB (H-14). Spread 4.0 %.
- `.venv/bin/python scripts/gate/count-agda.py`: 123 modules, 27,412 nonblank code lines
  (27,758 code, 146,765 physical).
- Dependency graph (`_build/m7/graph_metrics.py .`, the 21.3 method): 123 chapters, 1,782 unique
  direct imports, 230 transitively reduced edges, longest chain 35 modules. The site build's
  depmap reports the same 1,782 edges.
- `README.md`, `docs/zh/README.md`, `docs/ja/README.md`: the two metric paragraphs updated in
  place, dated 2026-10-13. `make docs-prose-gate` exit 0.

**Site build.** `make site SITE_OUT=_build/site-final2 AGDA_JOBS=1` under `timeout 3000
/usr/bin/time -l`: exit 0, 1,009.80 s, peak RSS 2,515,697,664 B (2.34 GiB). The cache could not
relocate the compiler evidence ("position 6778 is outside Agda code"), so it rebuilt the evidence
and the semantic products. 265 modules (123 internal) × 3 languages, 369 Markdown twins; runtime
`a207ca1b2decad72`. `outcrop check-links _build/site-final2` exit 0: 1,239,384 relative links
across 803 pages, 0 broken. `outcrop check-search _build/site-final2` exit 0: 55,356 entries,
92,916 destinations, 0 broken.

**Browser fixtures.** Server `scripts/tests/serve-boilerplate-regression.py --site
_build/site-final2 --port 18797`; Playwright 1.56.1, 1280 × 900, run sequentially
(`_build/m7final/fixtures.cjs`, results `_build/m7final/fixtures/`). Changes:
- `serve-boilerplate-regression.py`: Outcrop's `tests/browser-marked-operators.html` registered
  as `/marked-operators-regression` (W1 had left it unregistered).
- `browser-mobile-reader.html`: the Origin milestone link used for the first L tap is now
  `data-name="𝒮̄ʟ"`; W4 moved Origin's theorem links from `𝒮̃ʟ` to `𝒮̄ʟ` and no `𝒮̃ʟ` link remains
  in `#milestones`. Same assertion, same chapter link target (`L.Constructible#25847`).
- `/directory-regression` now has 126 checks (127 in 21.3): a committed fixture edit (R1) lists two
  Origin term links instead of three. Not changed here.

| Route | Chromium 141.0.7390.37 | WebKit 26.0 |
| --- | --- | --- |
| /regression | PASS 134/134 | PASS 134/134 |
| /padding-regression | PASS 243/243, nested coverage | PASS 243/243, nested coverage |
| /directory-regression | PASS 126/126 | PASS 126/126 |
| /appearance-regression | PASS 136/136 | PASS 136/136 |
| /universe-regression | PASS 72/72 | PASS 72/72 |
| /fonts-regression | PASS 15/15 | PASS 15/15 |
| /mobile-reader | PASS 73 (first run FAIL, fixed by the 𝒮̄ʟ edit) | FAIL at "ordinary disables automatic text inflation" |
| /header-shell-regression | PASS | PASS |
| /punctuation-regression | PASS | PASS |
| /notes-regression | PASS | PASS |
| /mathematical-notation-regression | PASS 77/77 | PASS 77/77 |
| /projection-regression (Outcrop) | PASS 606 | PASS 606 |
| /ask-ai-regression (Outcrop) | PASS 7/7 | PASS 7/7 |
| /marked-operators-regression (Outcrop) | PASS 19/19 | PASS 19/19 |

The WebKit mobile-reader failure is an engine limit, not a regression: desktop WebKit 26.0 does
not support `text-size-adjust` (`CSS.supports` false for both spellings, computed value empty;
probe `_build/m7final/wk-tsa.cjs`). Every earlier check of that fixture passed in WebKit,
including the touch, rotation, modal and fullscreen sections. The assertion was not changed.

**Interactive acceptance** (`_build/m7final/accept.cjs`, results `accept.json`, screenshots
`shots/`). Headless Chromium 141 with real input events; the narrow runs use touch emulation.
- Pages: `Base.DoubleNegationSheaf`, `Base.InternalClassical`, `Base.Resizing`, `V.Ordinal`,
  `V.Rank`, `V.Description`, `V.Model`, `L.Constructible`, `L.Model`, `Origin` (`index`); en, zh,
  ja; 1280 × 900 desktop and 390 × 844 touch; light and dark: 120 loads, all HTTP 200, dark
  applied in all 60 dark loads, no page-level horizontal overflow, no broken image, no page error.
- Code hover: 504 hovers or taps (the named definitions below plus three spread identifiers per
  load); 498 showed a type. The 6 misses are one defect (below). No first tap opened a modal.
  Named: `_∨̃_`, `∃̃[]-syntax` (DoubleNegationSheaf), `_∨̄_`, `∃̄[]-syntax` (InternalClassical),
  `𝒮̃ᵥ` (V.Ordinal, V.Rank, V.Model), `𝒮̄ᵥ` (V.Description), `𝒮̃ʟ`, `𝒮̄ʟ` (L.Constructible,
  L.Model): 144 of 144 showed their types. `_⊨̄_`, `_⊨̃_` occur in code only as infix `⊨̄`, `⊨̃`
  and were hovered in the marks pass (types `(Formula K₁ n → Ω♯ (ℓ-suc ℓ))`, `Formula K₁ n →
  Ω♯⁺ ℓ`).
- Definition modal (desktop click on a cross-page identifier): 60 of 60 ready with the localized
  title, page URL unchanged.
- Search, from `Base.Resizing`, desktop and touch, en/zh/ja, queries `∨̄`, `Description`, `¬¬♯`,
  `Separated`, `描述原理`, `V.Ordinal`: 36 of 36 returned results (first hits
  `Base.InternalClassical` `_∨̄_`, `V.Description` `Description`, `Base.InternalClassical` `¬¬♯`,
  `Base.Resizing` `Separated`, zh `V.Description` chapter, the `V.Ordinal` chapter in the current
  language); the first result navigated every time and all 24 targets with a hash exist.
- Mark wrapping: no `∨ ∃ ⊨ ⟧ 𝒮` cluster with a tilde or macron was left outside a
  `.marked-operator` span on any of the 120 loads.
- Figures: 96 figure screenshots; the overlap heuristic gives the same candidates as in 21.3
  (KaTeX-internal nesting) except one more in `fig-internal-classical-summary` en, whose classical
  box gained a second line in W4; reviewed visually, no overlap or clipping.

**Marks** (`_build/m7final/marks.cjs`, `figmarks.cjs`, `sheets.py`; data `marks-chromium.json`,
`marks-webkit.json`, `figmarks.json`, summary `centring-summary.txt`). At 4× device pixels,
every marked span on the nine pages that have marks (`Base.Resizing` has none) in seven
configurations (en/zh/ja desktop light, en desktop dark, en narrow light, zh and ja narrow dark),
on code blocks, inline code, prose links, figures, hover popups (identifiers whose types carry
marks), the definition modal (36 modals, all containing marks) and the search results for `∨̄`. A
close-up with context is taken first; then all other text, backgrounds and borders are made
transparent and the W1 split (mark band above a blank row, base band below; for `𝒮` the
upper-half ink centroid) gives the offset.
- Chromium: 2,480 samples (code 959, prose 483, inline 147, modal 692, figure 56, popup 59,
  search 17). Every span uses the marked-operator face. Max |dx| 0.0098 em for `∨̃ ∨̄ ∃̃ ∃̄ ⊨̃ ⊨̄
  ⟧̃ ⟧̄` and the shared marks, 0.0131 em for `𝒮̃ᵥ`, 0.0113 for `𝒮̄ᵥ`, 0.0073 for `𝒮̃ʟ` and `𝒮̄ʟ`;
  minimum gap 0.047 em; every mark centre lies within its base. 67 samples were not measurable
  (search rows and popup lines outside the visible scroll area: offscreen or no ink); harness.
- WebKit 26.0 (en desktop light, ja narrow dark): 681 samples, max |dx| ≤ 0.016 em, except one
  popup `𝒮̃ᵥ` (-0.139 em) where the line above intruded into the clip and 5 popup samples whose
  clip met an AST outline; the close-ups of all six show the mark correctly placed.
- Contact sheets: `_build/m7final/sheets/or.png`, `exists.png`, `sat.png`, `brackets.png`,
  `S_V.png`, `S_L.png` (Outcrop face), `figures-katex.png` (KaTeX accents in figures and
  figure-explanation math).

**Defects found (not fixed).**
- KaTeX accents in figures (book content). `Base.InternalClassical`, figure
  `fig-internal-classical-summary`, box `classical`, all languages, widths and themes: in
  `A \bar\vee B` the bar sits on the tips of ∨ (gap 0.025 to 0.07 em, merged in some narrow and
  dark renderings), so the symbol reads as ∇ or ▽ rather than ∨̄. In the same figure and in
  `Base.DoubleNegationSheaf` `fig-dns-summary`, the tilde of `\tilde\Rightarrow` (and at 390 px
  of `\tilde\wedge`, `\tilde\vee`) touches the base. Close-ups `_build/m7final/figmarks/`, sheet
  `sheets/figures-katex.png`, page shot `shots/Base.InternalClassical-en-desktop-light-fig0.png`.
  The Outcrop marked-operator face does not apply inside KaTeX.
- Links inside submodule fold headings (`summary.submodule-fold-heading`), for example
  `Base.DoubleNegationSheaf` `module _ {ℓ} {Y : Type ℓ} (s : isSheaf ℓ₀ Y) …`, all languages and
  themes: a touch tap navigates to the target page at once (no persistent hover), and a desktop
  click navigates instead of opening the definition modal. Steps: 390 px touch, tap `Type` in
  that header, the page goes to `Base.Prelude#6230`. Reproduced for `Level`, `Type`, `isSheaf`,
  `hProp`, `⟨` at fold depths 1 and 2; also present in the 21.3 build (`_build/site-m7`), so not
  caused by the waves. Probes `_build/m7final/probe-type*.cjs`, screenshot
  `probe-type-fresh.png`. Framework (Outcrop) behavior; it accounts for the 6 hover misses.
- `scripts/README.md` lists only 8 of the 15 fixture routes (no `/header-shell-regression`,
  `/punctuation-regression`, `/notes-regression`, `/mathematical-notation-regression`,
  `/projection-regression`, `/marked-operators-regression`); outside this wave's writable paths.

**Not covered.** Real iPhone Safari (Chromium and desktop WebKit only; touch is emulated);
interactive acceptance and the full marks pass ran in Chromium, WebKit only for the fixtures and
two marks configurations. Popups carrying `∨̃ ∨̄ ∃̃ ⟧̃ ⟧̄ 𝒮̃ʟ 𝒮̄ʟ` were not found by the sampled
identifiers (popups carrying `∃̄ ⊨̃ ⊨̄ 𝒮̃ᵥ 𝒮̄ᵥ` were measured); search results carried `∨̄ ∃̄ ¬̃`
only. The dependency graph page, routes and Ask AI only through their fixtures; keyboard-only
navigation only through the fixtures.

### 21.7 Close of the route-2 migration (2026-10-13)

- W5 (bba146ff): marked operators in the Base figures drawn by the marked-operator face; verified on
  a full production build (`make site SITE_OUT=_build/site-w5final`, exit 0; check-links 1,239,390
  links, 0 broken; `Base.InternalClassical` figure in zh 1280 light and en 390 dark, 88 marked spans).
- Figures of record are those of 21.6 (bdd707a7; W5 changed no Agda code): 27,412 nonblank code
  lines, 123.86 s cold typecheck (median of three), 1.72 GiB peak RSS.
- Open, outside the migration: the Outcrop fold-heading link defect (21.6, defect 2); whether
  "strong form" becomes a glossary term (owner).
- M8: final local commit; the `research/forcing` session is asked to back-merge `research/resizing`
  and start its own migration onto this foundation. Nothing is pushed; the merge into `main` stays
  gated on the owner's acceptance and the human review of the first ten Base chapters.
- Owner, 2026-10-13: "strong form" stays ordinary wording, not a glossary term. The merge into
  `main` is not done now. The Outcrop fold-heading link defect is being fixed (wave O1).
