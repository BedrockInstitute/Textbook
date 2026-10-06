# Cubical Agda performance handbook

Status: working reference, 2026-10-06.

[HANDBOOK.md](HANDBOOK.md) collects measured lessons about typechecking time
and memory in Cubical Agda as general rules, independent of any particular
development. It has 194 rules in fourteen parts: cost anatomy, conversion,
sealing, case analysis, implicits and levels, records and data, module
structure, Cubical primitives, termination, the GHC runtime, measurement,
tooling, and remedies that failed. Appendices give a checklist, an evidence
summary and the contradictions between sources with their conditions.

## Sources and coverage

The rules were extracted from the owner's local Bedrock archive, which holds
the retired development's lesson book, memos, journals and measurement
records, three archived source trees, the batch logs, and about 1,240 task
directories of reports and probes. Nine read-only passes covered:

| Archive part | Entries extracted |
|---|---:|
| `pod-2026-09-04/dev/LESSONS.md` | 73 |
| other `pod-2026-09-04/`, `dev/`, `scripts/` and top-level notes | 64 |
| `src/`, `src-2026-09-05/`, `src-2026-09-06/` | 39 |
| `agents-2026-09-05/tasks/POD-BATCH/` | 17 |
| `agents-2026-09-05/tasks/archive/` | 93 |
| the remaining `agents-2026-09-05/tasks/` directories | 123 |

All 409 extracted entries map to at least one handbook rule, and every rule
is supported by at least one entry; none was excluded. Each rule cites its
archive locations in relative form (`archive: <path> <entry>`). Long probe
sources were searched by keyword rather than read in full, and raw timing
files were read through the reports that cite them. The per-pass extraction
notes and the entry-to-rule map are local working files and are not part of
the repository.

## Use and lifecycle

Measure before applying a rule: the archive's most repeated finding is that
a cure which helped at one site often did nothing at another (rule Q-19).
When a rule is confirmed, refuted or refined by new measurements, update the
rule with the new evidence. Promote any rule that becomes a project
convention into `site/STYLE-agda.md`.
