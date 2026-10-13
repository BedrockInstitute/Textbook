# Topic: resizing principles and the double-negation sheaf model

Status: 2026-10-13. Research findings of the `research/resizing` investigation
(2026-10-06 to 2026-10-12), on the book's metatheory: the resizing atoms
(`NullResizing`, `StableResizing`, `Ω♯Resizing`, the ♭ cells), the
double-negation sheaf hierarchy `V♯` and its two readings of truth (the sheaf
reading and the stable reading), the description principle and Replacement,
presentations and Union, host accessibility, and what is impossible without
resizing. The generic conventions (status marks, probe rules, maintenance) are
in [../README.md](../README.md).

## Index

| Note | Subject |
| --- | --- |
| [guide-classical-set-theory-in-sheaves.md](guide-classical-set-theory-in-sheaves.md) | A project-independent design guide: classical set theory over a constructive metatheory with exactly `Description` and `Ω¬¬`-resizing, the grid, the sheaf lift, the ledger, pitfalls and open questions; Chinese edition [guide-classical-set-theory-in-sheaves.zh.md](guide-classical-set-theory-in-sheaves.zh.md) (owner request, an exception to the English-only rule for dev documents) |
| [principles/resizing-map.md](principles/resizing-map.md) | The 2x2 map of resizing (invariance and smallness, inner and outer parts), the ♭ invariance cell as propositional resizing and the invariance row as a chain, its joins, null resizing as a factorization condition, internal resizing, and the independence assessments |
| [principles/stable-reading.md](principles/stable-reading.md) | Truth values stable at their own level: free classical logic, the ledger of ZF on `V♯`, extraction, uniform extraction, the ¬¬-completion of a setoid, agreement of the two readings under `nr`, Scott's trick, classes, forcing in the stable reading, the mantle |
| [principles/sheaf-lift.md](principles/sheaf-lift.md) | The sheaf lift `isSheaf (ℓ-suc ℓ) X` on several carriers: `Ω♯ ℓ` gives exactly `StableResizing`, `V♯` gives `Description`, all stable-identity ℓ-sheaf sets give `NullResizing`; `hProp ℓ` and `Ω♭ ℓ` give only classical logic |
| [principles/description-and-replacement.md](principles/description-and-replacement.md) | The description principle, ImageShift and the Replacement schema in the stable reading, `Description` as the data form of `ImageShift`, bounded extraction, the positions of `nr`, `Description`, `DNS♯`, `sr` and `Ω♯r`, and the ImageShift-only route (question G) |
| [principles/presentations-and-union.md](principles/presentations-and-union.md) | Presentations and Ω♯-resizing, Union as a joint-presentation principle, the exact gap between them, sheaf choice, the tier table and its placement in the literature |
| [principles/predicative-constructible.md](principles/predicative-constructible.md) | A predicative constructible hierarchy on the name hierarchy `V₀` (`TreeL`), the argued KP-like fragment, the lifting theorem, the names route |
| [principles/strong-reading-under-description.md](principles/strong-reading-under-description.md) | Option D: under `Description` and `Ω♯Resizing` a sheaf existential over the whole of `V♯` with a stable body is stable (the least rank as data, bounded over a cumulative stage), so every formula over `V♯` is stable in the sheaf reading, the two readings agree, and `V♯ ⊨ ZF` holds in the strong reading with replacement free and separation from `Description`; the size and the structural cost of restating the model theorems in the strong reading |
| [models/kripke-constant-small-universe.md](models/kripke-constant-small-universe.md) | Models K, K′ and F (Kripke frames with a constant small universe) and the obstruction they reveal |
| [models/sheaf-toposes.md](models/sheaf-toposes.md) | Sheaf toposes named as models and countermodels (the real line, `Spec ℤ`, extremally disconnected spaces), all [E] |
| [obstructions/resizing-free-zf.md](obstructions/resizing-free-zf.md) | The conditional impossibility of ZF without resizing, the closed loopholes, the level gap and the expected-failure probes, what is provable without resizing |
| [obstructions/host-accessibility.md](obstructions/host-accessibility.md) | Host accessibility of membership is the ¬¬-stability of `Acc`; the fusion that became `Acc♯`; leaks of host-level classical logic |
| [prototypes/README.md](prototypes/README.md) | The standalone `V𝔅` prototype: ZF + Collection from one Ω-resizing, least ordinals as data, the accessibility spike |
| [open-questions.md](open-questions.md) | F1 to F16 (F4 settled), each with its assessment, what is known and its obstruction |

## Material retired from the book

Wave M5a of the route-2 migration (2026-10-13; `dev/resizing/stage3/TASKS.md`
section 21) dissolved the chapter on excluded middle one level up, renamed the
chapter on internal excluded middle to `Base.InternalClassical` and reduced
`Base.Resizing` to the grid of resizing principles. The code that left the book
last typechecked in `src` at `170b61b0`; it is kept verbatim (only the imports
changed) as checked probes, each with a header naming its source. The trilingual
prose and figures are in the chapters at that commit.

| Probe | Retired material |
| --- | --- |
| [ExcludedMiddleOneLevelUp.agda](probes/ExcludedMiddleOneLevelUp.agda) | `LEM♯⁺`, `WLEM♯⁺`, `module Classical` (`excluded-middle`, `byCases`), `LEM♯⁺↔NullResizing`, `StableResizing↔WLEM♯⁺`, `LEM↔LEM×LEM♯⁺`, `WLEM↔WLEM×WLEM♯⁺` |
| [LiftFactorization.agda](probes/LiftFactorization.agda) | `↑⁺`, `NullResizing↔isEquiv↑⁺`, `Ω⁺♯→Ω♯⁺`, `isEmbeddingΩ⁺♯→Ω♯⁺`, `isEquivΩ⁺♯→Ω♯⁺↔NullResizing` |
| [OuterPart.agda](probes/OuterPart.agda) | `split`, `irrefutableOuter`, `Ω♭`, `hProp≃ΣΩ♭`, `CoveredResizing`, `coveredNull→hasSize`, `Ω♭Resizing`, `LEM→CoveredResizing`, `LEM→Ω♭Resizing` |
| [SheafifiedBooleans.agda](probes/SheafifiedBooleans.agda) | `Bool♯`, `Bool♯-rec`, `Bool♯-elimProp`, `Bool♯≃Ω♯` |

## Probes

The probes live in [probes/](probes/) and import the book's chapters
(`Base.*`, `FOL.*`, `V.Hierarchy` and so on), except the standalone prototype
under `probes/prototypes/vb/`, which depends on cubical 0.9 and `FOL.Syntax`
only. A change in `src/` can break them; recheck them after such a change and
record the result in the note that cites them. From the repository root, after
`make typecheck`:

```sh
dev/findings/resizing/probes/check.sh AtomMap.agda Description.agda
dev/findings/resizing/probes/check.sh $(cd dev/findings/resizing/probes && ls *.agda) prototypes/vb/Everything.agda
```

The runner stages a copy of the source and the probes under the ignored
`_build/findings-check/resizing`, runs one Agda process with `--safe`, the pinned
compiler and `GHCRTS="-A64m -I0 -M8g"`, limits each probe to 300 s, keeps each
run's output under `_build/findings-check/resizing/log/`, and reports Agda's own
exit code. It refuses to start while two Agda processes run on the machine.

Three kinds of probe:

- ordinary probes, which must exit 0;
- expected failures, whose second line is `-- EXPECT: fail`: the compiler must
  reject them with exit 42, and the expected message is quoted in the header
  (`Fail-*.agda`, `Regress.agda`, `PowerUniverseError.agda`,
  `SetOmegaPath.agda`); the runner marks them as passed only on exit 42;
- probes under `probes/forcing/`, which need the forcing doctrine modules of
  branch `research/forcing` (src at `ff21a89c`) and are not staged or checked
  in this tree; their headers say so.

Last full check: 2026-10-13, `research/resizing` at `170b61b0` with the wave
M5a working tree (the staged `_build/typecheck/src` has the same Agda code as
`src/`), 38 top-level probes (30 exit 0, 8 expected failures exit 42) and the
19-module prototype exit 0, with interfaces kept from earlier runs; no probe
took more than 4 s. `UnionJP.agda` was repaired in that wave: it applied
`FOL.ZFModel` without its new truth-value family (wave M1) and had failed since.

Later single checks: 2026-10-13, `research/resizing` at b2d14747 (the staged
`_build/typecheck/src` has the same Agda code as `src/`), `StrongReadingV.agda`
exit 0 in 8 s with interfaces reused; the other probes were not rerun at that
revision.
