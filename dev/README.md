# Development workspace

This directory is the project's long-lived development workspace. Its contents
are working material rather than specifications, but the project is developed
over a long period, so the workspace is long-lived too. Much of it is
maintained and updated continuously rather than used once and discarded.

Long-lived book/site configuration and authoring contracts live under
[site/](../site/README.md): the reading catalog, glossary, styles, teaching
architecture, toolchain policy and lint inventories. Shared implementation and
renderer contracts belong to Outcrop. Reusable commands and tests belong in
[scripts/](../scripts/README.md) or Outcrop, not in permanent copies of one-off
scripts here. This directory is not a build input or a record that a past test
still certifies the current revision.

## Living handbooks

Two handbooks are maintained here for as long as the project is developed. They
are not one-off task records. Read them before the work they cover, cite their
rules, and update them when new evidence or new owner decisions arrive.

- [cubical-agda-performance.md](cubical-agda-performance.md) is the Cubical Agda
  performance handbook. It covers typechecking time and memory, with measured
  rules identified by stable IDs (for example S-1 or A-5). It is independent of
  the book's code: each rule points to a bad and a good module in its own
  example project, [cubical-agda-performance/](cubical-agda-performance/README.md),
  which depends only on the cubical library and has its own runner.
  - **Read it** before any Agda performance work, large refactor or new heavy
    module. Cite rule IDs in performance decisions and in delegation briefs.
  - **Update it** when a measurement confirms, refutes or refines a rule, and
    record the new evidence with the rule. New evidence comes with an example in
    the project, never with a reference to the book's modules.
- [craft-base-classical-choice.md](craft-base-classical-choice.md) is the
  owner's prose-craft guide. Its Do and Don't lessons are distilled from the
  owner's own revisions of human-reviewed chapters.
  - **Read it** before writing or revising the book's exposition, and include
    it in every prose-drafting brief. Where it differs from an agent's habits,
    it takes precedence; the rules in `site/STYLE-i18n.md` remain binding.
  - **Update it** when the owner's revisions or explicit rulings teach a new
    lesson.

## Active research plans

[geology-uniform-grounds-route-2026-10.md](geology-uniform-grounds-route-2026-10.md)
records the route after ground definability: uniform grounds, the mantle and the
Ground Axiom with schema-level validity, avoiding Gödel operations and rud
functions, and what is deferred.

[forcing-sheafification-assessment-2026-10.md](forcing-sheafification-assessment-2026-10.md)
assesses porting the forcing research onto the ¬¬-sheaf foundation and presenting forcing as
the double-negation sheaf semantics of presheaves on the condition order, with measured
baselines, targets and the owner decisions it needs.

## Research evidence

`literature/` contains source digests, bibliography and investigations cited by
the book's editorial work. Start with [BIBLIOGRAPHY.md](literature/BIBLIOGRAPHY.md)
and [primary-sources.md](literature/primary-sources.md). These are research notes,
not additional authoring rules or proof certificates. Check their citations and
current consumers before promoting or removing material. Notes cited by the
glossary or an active investigation must not be removed until their necessary
evidence is preserved in the consuming document or an authoritative source
reference.

## Research findings

[findings/](findings/README.md) keeps the project's own research results that
the book does not teach: how principles relate, models that separate them,
obstructions and open questions, with the Agda probes that check them. These are
neither external literature (`literature/`) nor the working material of one line
of work, and they outlive every active investigation. No other directory keeps
such results. Code that leaves the book is kept there as well, as checked probes
or verbatim notes that name the commit where it last typechecked.

Findings are organized by topic: one directory per topic, each with its own
README, notes by category and probe runner. At present the only topic is
[findings/resizing/](findings/resizing/README.md). Read the top-level README
before adding a finding or a topic; mark every claim as checked in Agda,
estimated, or quoted from the literature, and recheck the probes after a change
to the chapters they import.

## Active investigations

A subdirectory holds the working material of one line of work while it is
active: plans, task lists, measurements, surveys and delegation briefs. At
present this is [resizing/](resizing/README.md), for the `research/resizing`
refactor. Research results found along the way go to `findings/` as soon as
they are established, not into the investigation's directory. When the line of
work ends, promote its lasting decisions to `AGENTS.md`, `site/` or the book,
and then delete the subdirectory.

## Lifecycle

- Give new working material a clear purpose and current status.
- Keep the living handbooks current instead of starting parallel notes on the
  same subject.
- When a task ends, promote its lasting decisions into the relevant site
  specification, handbook or source exposition, then delete the one-off plan,
  migration or report.
- Regenerate inventories, such as the inline-LaTeX review inventory, on demand
  instead of keeping stale copies here. The inline-LaTeX command is in
  `site/README.md`.
- Keep generated experiments, logs, downloads and screenshots under ignored
  `_build/` or a task-specific temporary directory, not in Git.
- Git history retains deleted task records; do not create a second archive of
  finished tasks inside this directory.
