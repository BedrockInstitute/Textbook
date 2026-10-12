# Forcing continuation

This directory is the forcing research workspace on branch `research/forcing`. Read
`STATUS.md`, `reports/VALIDATION.md`, and `notes/cohen-implementation-roadmap-2026-09.md`
before making completion claims. K10-K15 are accepted; since 2026-10-12 the
research tree is `active/next/` on the LEM-free foundation (two resizing atoms,
forcing as the D3 doctrine), accepted at the 341-source gate recorded in
`dev/forcing-acceptance/acceptance.json`; production integration and geology
remain open. The legacy LEM tree `active/current/` was retired; Git history
retains it, and historical reports may still link to it.
Run `python3 dev/forcing-acceptance/acceptance.py verify` from the repository
root before a completion claim; that temporary record is removed after merge.

* Edit research proofs in `active/`. Do not change `objects/`, `manifest.json`,
  `containers.json`, or `provenance.json`; they preserve original external bytes.
* Run `python3 archive.py prepare` to restore historical source dependencies.
  Never repair a proof by modifying `active/reference-production/` unnoticed.
* Preserve current main's `src/` and its L ZFC/GCH exports in `Origin`.
* Every accepted Agda file keeps `--safe`. No holes, postulates, unsafe
  termination pragmas, or added host choice principles.
* Use the repository's `_build/outcrop-agda/bin/outcrop-agda` and local
  `_build/agda-home` registry, with `GHCRTS='-A64m -I0 -M8g'`. The runner
  `active/verify-k10-k11.sh` configures these paths and counts machine-wide
  `agda` and `outcrop-agda` processes. At most two may run concurrently.
* Put fresh logs under ignored `_build/forcing-validation/`; retain concise
  results and source hashes in reports. Do not remove historical evidence.
* Follow current root collaboration guidance; old drafting-service failures
  do not impose a prerequisite on current research.
* Distinguish conditional theorem endpoints, supplied capabilities, actual
  suppliers, historical checks, and fresh checks. A typechecked conditional
  theorem does not discharge its inputs.
* `NameKernel.MemberImage` is not an established consequence of ordinary ZFC.
  Read its definition and `LInstanceImage.memberImage→subclass` before trying to
  instantiate the general Cohen theorem at a countable ground or at L.
