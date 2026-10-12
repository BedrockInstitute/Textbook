# Research findings

This directory keeps the project's own research results that the book does not
teach: implications and equivalences between principles, models that separate
them, obstructions, negative results, open questions, and the Agda probes or
prototypes that check them. They are kept for as long as the project is
developed, independently of any branch or active investigation.

They differ from the neighbouring material:

- `src/` is the book. A finding moves there only when the book decides to
  explain it, and then it is rewritten as a chapter. When a chapter absorbs a
  finding, the note records the chapter and keeps only what goes beyond it.
- [literature/](../literature/) digests external sources. Findings here are the
  project's own work; they cite literature but are not literature.
- An active investigation (for example [resizing/](../resizing/)) holds plans,
  briefs, task lists, measurements and reports of one line of work and is
  deleted when that work ends. Results of lasting value are moved here before
  the deletion.

## Layout

Findings are organized by topic. Each topic is a sibling directory with its own
`README.md` (scope, index of notes, probe runner usage, last full check) and
the same internal conventions:

| Inside a topic | Contents |
| --- | --- |
| `principles/` | Notes on how principles relate: statements, proved arrows, separations, the probes that check them |
| `models/` | Models and countermodels, with the verification of each principle in the model and any ingredient that is argued rather than quoted |
| `obstructions/` | Negative results and impossibility arguments, with the exact place where a derivation stops |
| `prototypes/` | Standalone developments kept for the findings they record beyond the book (sources under `probes/prototypes/`) |
| `probes/` | Agda probe modules (`--safe`) that check the claims marked [C], and the runner `check.sh` |
| `open-questions.md` | Questions that remain open, each with the current assessment and its obstruction |

A topic adds a category only when it is genuinely new. To add a topic, create
a sibling directory with these conventions and add one row below.

## Topics

| Directory | Subject | Status |
| --- | --- | --- |
| [resizing/](resizing/README.md) | Resizing principles, the double-negation sheaf hierarchy `V♯` and its two readings of truth, the description principle and Replacement, presentations and Union, host accessibility, what is impossible without resizing | 2026-10-12 |

## Status marks

Every claim carries one mark:

- **[C]** checked in Agda, with the probe and the lemma named;
- **[E]** an estimate, an argument on paper, or a reading of code without a check;
- **[L]** quoted from the literature, with an exact reference.

A model is a paper construction and is therefore [E] as a whole, even when single
steps inside it are [C] or [L]. Its note lists the ingredients that are argued
rather than quoted, so that a reviewer can check exactly those. A claim checked
on another branch, or against an older revision, says so and counts as [E] in
this tree until its probe checks here.

## Probes

Each topic has its own runner, `<topic>/probes/check.sh`, run from the
repository root after `make typecheck`. The runners stage a copy of the source
and the probes under the ignored `_build/findings-check/<topic>`, run one Agda
process with `--safe`, the pinned compiler and `GHCRTS="-A64m -I0 -M8g"`, bound
each probe by a wall clock, and report Agda's own exit code. They refuse to
start while two Agda processes run on the machine. A probe that is expected to
be rejected by the compiler (a negative result about the type theory itself)
carries the marker `-- EXPECT: fail` on its second line and quotes the expected
message in its header; it passes only when the compiler rejects it. A probe
that can only check on another branch names the branch, the commit and the
missing modules in its header and is kept apart from the staged probes.

## Maintenance

- Add a finding to the note of its subject, or start a new note in the matching
  directory of its topic and add it to that topic's index.
- Keep each note current: correct a claim when it is refuted, raise [E] to [C]
  when a probe checks it, and move a question out of `open-questions.md` when it
  is settled. Git history keeps the earlier states.
- Probes stay minimal: one probe per question, named after the question, with a
  header comment listing what it establishes.
- Code that leaves the book is kept here: as a checked probe when it compiles
  standalone within budget, otherwise verbatim in a note that names the commit
  where it last typechecked. Its header or note names the source chapter and
  that commit, and the topic README indexes it. Recheck a topic's probes after a
  change to the chapters they import and record the result in its README.
- English only, no em dashes, as in every developer document.
