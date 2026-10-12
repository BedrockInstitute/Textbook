# Topic: resizing principles and the double-negation sheaf model

Status: 2026-10-12. Research findings of the `research/resizing` investigation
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
| [models/kripke-constant-small-universe.md](models/kripke-constant-small-universe.md) | Models K, K′ and F (Kripke frames with a constant small universe) and the obstruction they reveal |
| [models/sheaf-toposes.md](models/sheaf-toposes.md) | Sheaf toposes named as models and countermodels (the real line, `Spec ℤ`, extremally disconnected spaces), all [E] |
| [obstructions/resizing-free-zf.md](obstructions/resizing-free-zf.md) | The conditional impossibility of ZF without resizing, the closed loopholes, the level gap and the expected-failure probes, what is provable without resizing |
| [obstructions/host-accessibility.md](obstructions/host-accessibility.md) | Host accessibility of membership is the ¬¬-stability of `Acc`; the fusion that became `Acc♯`; leaks of host-level classical logic |
| [prototypes/README.md](prototypes/README.md) | The standalone `V𝔅` prototype: ZF + Collection from one Ω-resizing, least ordinals as data, the accessibility spike |
| [open-questions.md](open-questions.md) | F1 to F16 (F4 settled), each with its assessment, what is known and its obstruction |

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

Last full check: 2026-10-12, `research/resizing` at `1940b2ad` (the staged
`_build/typecheck/src` has the same Agda code as `src/`), 32 top-level probes
(24 exit 0, 8 expected failures exit 42) and the 19-module prototype exit 0, in
31 s of wall clock with interfaces kept from earlier runs; no probe took more
than 4 s.
