# Temporary forcing research acceptance

Status: active on branch `research/forcing`; temporary.

## Purpose

The forcing research tree (`tree` in `acceptance.json`, now
`research/forcing/active/next` on the route-2 foundation: stable truth values,
with only the description principle and Ω♯-resizing at the L instances) is not
part of `src/`, so `make check`, `make milestone-lint` and CI do not typecheck it.
Until it is merged, this directory records what its acceptance means and how
to reproduce it:

- `acceptance.json` maps each original roadmap requirement to the module, the
  declared witnesses and the exact scope that satisfy it. It also lists the
  milestone status, the final instance's assumptions, what is not claimed and
  the most recent full regression (`gate`).
- `acceptance.py verify` checks the exact safe header and forbidden constructs
  in every research source, the presence of every listed module, witness and
  input, and whether the recorded gate matches the current source set.
  Forbidden constructs include `Base.Classical`, `LEM` and `lem`, and the
  route-2 retirements `NullResizing`, `Base.ResizedLEM`, `Base.InternalLEM`,
  `SheafQuotient`, `/♯` and `sheafTruth`.
- `acceptance.py regress` typechecks every research source through the
  tree's `check.py`, then records the gate. `next/check.py` reads the
  `src` interfaces from `_build/route2-typecheck/src` (see `next/PORTING.md`,
  Route-2 lane R0 log).

The typecheck is the proof evidence. The witness check only confirms that the
named declarations exist. Logs stay under ignored `_build/forcing-validation/`.

```sh
python3 dev/forcing-acceptance/acceptance.py verify
python3 dev/forcing-acceptance/acceptance.py regress
```

## Lifecycle

Delete this directory when the forcing results are merged into `src/` and
covered by the repository's own gates. Before deleting it, carry any lasting
requirement-to-theorem correspondence into the source exposition or `site/`
specifications. Git history retains this record.

The earlier 22 MB per-run ledger, `yesmetazfc-current-checks.json`, was an
append-only log of every intermediate checkpoint with machine-local paths and
links to uncommitted logs. It was retired on 2026-10-06; its only acceptance
content is carried here. A local copy remains in ignored
`_build/forcing-validation/retired-ledger/` and is not part of the repository.
