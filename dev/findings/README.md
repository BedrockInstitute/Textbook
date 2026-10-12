# Research findings

This directory keeps the project's own research results that the book does not
teach: implications and equivalences between principles, models that separate
them, obstructions, and the open questions they leave. They are kept for as long
as the project is developed, independently of any branch or active investigation.

They differ from the neighbouring material:

- `src/` is the book. A finding moves there only when the book decides to
  explain it, and then it is rewritten as a chapter.
- [literature/](../literature/) digests external sources. Findings here are the
  project's own work; they cite literature but are not literature.
- An active investigation (for example [resizing/](../resizing/)) holds plans,
  briefs, task lists and reports of one line of work and is deleted when that
  work ends. Results of lasting value are moved here before the deletion.

## Layout

| Directory | Contents |
| --- | --- |
| [principles/](principles/) | Notes on how principles relate: statements, proved arrows, separations, the probes that check them |
| [models/](models/) | Models and countermodels, with the verification of each principle in the model and any ingredient that is argued rather than quoted |
| [probes/](probes/) | Agda probe modules (`--safe`) that check the claims marked [C], and the runner `check.sh` |
| [open-questions.md](open-questions.md) | Questions that remain open, each with the current assessment and its obstruction |

Index:

| Note | Subject |
| --- | --- |
| [principles/resizing-map.md](principles/resizing-map.md) | The 2x2 map of resizing (invariance and smallness, inner and outer parts), its joins, and null resizing as a factorization condition |
| [principles/stable-reading.md](principles/stable-reading.md) | Truth values stable at their own level: free classical logic, the ledger of ZF on `V♯`, extraction, uniform extraction, and the ¬¬-completion of a setoid |
| [principles/description-and-replacement.md](principles/description-and-replacement.md) | The description principle, ImageShift and the Replacement schema in the stable reading, and the positions of `nr`, `Description`, `DNS♯`, `sr` and `Ω♯r` |
| [models/kripke-constant-small-universe.md](models/kripke-constant-small-universe.md) | Models K and K′ (Kripke frames with a constant small universe) and the obstruction they reveal |

## Status marks

Every claim carries one mark:

- **[C]** checked in Agda, with the probe and the lemma named;
- **[E]** an estimate, an argument on paper, or a reading of code without a check;
- **[L]** quoted from the literature, with an exact reference.

A model is a paper construction and is therefore [E] as a whole, even when single
steps inside it are [C] or [L]. Its note lists the ingredients that are argued
rather than quoted, so that a reviewer can check exactly those.

## Probes

The probes import the book's chapters (`Base.*`, `FOL.*`, `V.Hierarchy` and so on).
A change in `src/` can break them; recheck them after such a change and record
the result in the note that cites them. From the repository root, after
`make typecheck`:

```sh
dev/findings/probes/check.sh AtomMap.agda Description.agda
dev/findings/probes/check.sh $(cd dev/findings/probes && ls *.agda)
```

The runner stages a copy of the source and the probes under the ignored
`_build/findings-check`, runs one Agda process with `--safe`, the pinned compiler
and `GHCRTS="-A64m -I0 -M8g"`, limits each probe to 600 s, and reports Agda's
own exit code. It refuses to start while two Agda processes run on the machine.

Last full check: 2026-10-12, all 13 probes exit 0, `research/resizing` at
`ea08da3d`.

## Maintenance

- Add a finding to the note of its subject, or start a new note in the matching
  directory and add it to the index above.
- Keep each note current: correct a claim when it is refuted, raise [E] to [C]
  when a probe checks it, and move a question out of `open-questions.md` when it
  is settled. Git history keeps the earlier states.
- Probes stay minimal: one probe per question, named after the question, with a
  header comment listing what it establishes.
