# Examples for the Cubical Agda performance handbook

This directory is a small Agda project that accompanies
[the performance handbook](../cubical-agda-performance.md). For each rule that has examples it
holds a bad module and a good module: the same task written in the form the rule warns against and
in the form it recommends. Both compile, unless the bad form is a type error (see "Expected
failures"). Where a size parameter makes the cost difference visible at a small scale, the rule in
the handbook records the times measured with the runner below.

The project depends only on the cubical library 0.9. It does not import any module of the
repository it lives in, and the runner never writes the repository's interfaces.

## Layout

```text
cubical-agda-performance/
  examples.agda-lib        library file: include ".", depend on cubical
  run.sh                   runner (one Agda process, heap cap, timeout, exit code)
  Examples/Floor.agda      imports every module the examples import, nothing else
  Examples/Common/         shared vocabulary of the examples
    Tree.agda              two spellings of the complete binary tree (full, full′) and
                           the computing family Fam
    Formula.agda           a small object language, an evaluator and a built tree
    Kit.agda               a generic module of 24 small lemmas, for module applications
    Hierarchy.agda         HIT-presented sets: the cubical library's cumulative hierarchy
  Examples/<P>/<P><n>Bad.agda, <P><n>Good.agda
                           the pair for rule <P>-<n>, for example Examples/S/S1Bad.agda
```

One module per form, two modules per rule. The runner times one module per process, cold, with its
dependencies warm, which is the measurement the handbook uses (Q-8, A-11): a bad form that is slow
or memory-heavy cannot then hide or inflate the good form's figure, and Agda's sharing of work
between definitions of one file (A-1) cannot blur the comparison. A rule that needs a third module
adds it with another capitalized suffix, for example `A3Blocked.agda`. Examples import only the
cubical library and `Examples.Common`, never another example, so any example can be run alone.

The engine of most examples is a spelling mismatch on a closed term (handbook C-1). `full n` and
`full′ n` in `Tree.agda` are two definitions of the complete binary tree of depth n. A conversion
between them visits all 2^n leaves, because Agda shares no work between the two identical subtrees,
so each extra level of depth doubles its time. The lemma `full≡full′`, proved by induction at a
variable depth, relates them at no cost. A bad example lets a conversion between the two spellings
happen silently; the good example avoids it the way its rule says.

## Running

From the repository root, after `make bootstrap`:

```sh
dev/cubical-agda-performance/run.sh S-1                 # both examples of rule S-1
dev/cubical-agda-performance/run.sh S                   # every example of Part 3
dev/cubical-agda-performance/run.sh --size 20 A-1       # at depth 20 instead of the default
dev/cubical-agda-performance/run.sh --profile internal A-6
dev/cubical-agda-performance/run.sh --warm A-1          # keep the interface (A-10)
dev/cubical-agda-performance/run.sh --repeat 4 A-1      # paired, order-reversed series (Q-11)
dev/cubical-agda-performance/run.sh --gut agree A-1     # gut test: `agree` replaced by a hole
```

A target is an example path relative to this directory, a rule ID or a part letter. Each run first
checks `Examples/Floor.agda` cold, so the first line of the output is the session's floor (Q-10).
Then it prints one line per example:

```text
Examples/A/A1Bad.agda   size=default   exit=0   seconds=2.50   rss_mb=163
```

`seconds` is the wall time of the whole Agda process, including about 0.2 s of loading the cubical
interfaces (about 0.6 s for an example that imports `Hierarchy.agda`); `rss_mb` is its peak resident
memory. The same lines are appended to `_build/perf-examples/results.tsv` with a timestamp, the
`GHCRTS` value of the run and `agda_procs`, the number of Agda processes that were running on the
machine when it started (H-2, Q-13). Each example's full output (including a profile) is kept in
`_build/perf-examples/log/`; the log of a repeated example is that of its last run.

The runner follows the repository's resource rules:

- the pinned compiler `_build/outcrop-agda/bin/outcrop-agda`, with `GHCRTS="-A64m -I0 -M8g"`;
- one Agda process at a time, and it waits while two or more Agda processes run on the machine;
- `timeout` on every run (180 s by default and at most), and Agda's own exit code, never a pipe's;
- nothing written outside `_build/perf-examples/`: the examples are copied to
  `_build/perf-examples/project/`, whose interfaces live in its own `_build/`, and the cubical
  library is a copy-on-write clone in `_build/perf-examples/cubical-0.9/` with its own `AGDA_DIR`.

An example that needs more than 180 s at its default size is too big for this project.

### Repeated series

`--repeat N` runs the targets N times. Odd rounds run them in the order given, even rounds in the
reverse order, so that each pair of targets is measured in both orders (Q-11) and a first-run effect
falls on both members of a pair (Q-12). Each line carries `round=k`. After the last round the
runner prints, and appends to `results.tsv`, one summary line per target:

```text
summary  Examples/A/A1Bad.agda  runs=2  median=2.61  min=2.60  max=2.62  spread=0.8%
```

The spread is `(max - min) / median`. A difference between two targets that is smaller than their
spreads is not measured (Q-10).

### Gut tests and frame floors

`--gut NAME` replaces, in the staged copy of each target, the right-hand side of every clause of the
definition `NAME` by a hole `?`, and drops the clause's continuation lines (the rest of its body and
its `where` block). The run then measures the module without that body: a gut test (Q-5, Q-6) or the
floor of a frame (Q-23). A module with a hole cannot pass, so the runner expects exit 42 and also
requires Agda's message `Unsolved interaction metas`; any other error fails the run. Agda writes no
interface for such a module, so the time omits the interface phases (A-8). Clauses written with
`with` are not supported. Holes exist only in this staged copy; the example sources stay hole-free.

### Size parameter

An example whose cost grows with a size defines `size : ℕ` with a line `size = N` at column 0.
`--size M` replaces that line in the staged copy only; the sources are never edited. Because Agda
validates interfaces by content (A-10), the next run without `--size` re-checks the example at its
default size.

### Expected failures

When the bad form of a rule is a type error (an opaque binding without a type, S-12; two sealed
copies compared, S-13; a mismatch found only after a long conversion, C-30), its example is written
to fail. A third module of a rule can also show a form that Agda rejects (`C26Stuck.agda`). Such a
module has `-- EXPECT: fail` as its second line and quotes Agda's message in its header. The runner
counts it as passing when Agda exits with 42, and prints `expect=42` beside the result.

## Conventions

- Every module starts with `{-# OPTIONS --safe --cubical --guardedness #-}`. The cubical library
  0.9 is compiled with `--guardedness`, which is infective, so every importer needs it too. No
  example uses postulates, holes, `TERMINATING` or other unsafe pragmas; a hole exists only in a
  staged copy made by `--gut`.
- The header comment of each example says which rule it illustrates, what form it takes and what
  costs. The handbook rule holds the measured figures; the example states no numbers except in an
  expected failure's quoted message.
- A new example is checked with the runner before the handbook cites it, and the handbook records
  the size, the times and the date of the run.
- Files are licensed with the rest of `dev/` by the repository's `REUSE.toml`.
