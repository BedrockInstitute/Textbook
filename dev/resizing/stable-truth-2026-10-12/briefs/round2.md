# Two probes: forcing over an arbitrary ground in the stable-truth reading

`W = <forcing worktree>`.
`S2 = <scratchpad>/vsharp2` (your only writable place).
Your previous assessment and probes are in `.../scratchpad/vsharp/` (read `brief.md`,
`probe/StableTruth.agda`, `probe/Agree.agda`, `check.sh`; reuse its copied `src/` by
pointing the include path at it, read-only, or copy into S2).

## Context

The "new reading" puts truth values in `Ω⁺ = Ω♯ (ℓ-suc ℓ)` (propositions stable at their own
level ℓ+1; ∨ = ¬¬⊎, ∃ = ¬¬Σ). In the forcing tree `W/research/forcing/active/next/`, `nr` is
used (a) for classical reasoning on `Ω♯⁺ ℓ` (`Forcing/ClassicalSheaf.agda`: 64 `byCases♯ nr`,
18 `stable♯ nr`; `Truth.agda:70,77,249-256`; `Doctrine/Realize.agda:62-110`), which the new
reading makes free, and (b) indirectly: every operation of a structure is obtained from its ZF
axioms by `Extraction.uniquely` (`Forcing/Extraction.agda`, `Forcing/OrdinaryOperations.agda:44-99`,
515 uses of `℩` in 88 files), which is atom-free now because existence is `∥_∥♯[ ℓ ]` and the
carrier is a level-ℓ sheaf, but which in the new reading needs the extraction principle E
(`¬¬∃!` gives a witness) for each carrier: the ground S and the generic extension (the sheaf
quotient of names, `Forcing/SheafQuotient.agda`, `Forcing/Doctrine/Quotient.agda`,
`Forcing/GenericQuotient.agda`).

The question: can forcing over an ARBITRARY ground be done with no resizing atom at all in the
new reading, given only a hypothesis `E_S` (extraction for the ground's carrier) in place of
`nr`?

## Probe A: does extraction transfer from the ground to the generic extension?

State E for an arbitrary carrier with `Ω⁺`-valued predicates (as `Extraction` in
`StableTruth.agda`, generalized to a set `S` with an `Ω⁺`-valued equality). Define the generic
extension's carrier in the new reading (names of the ground modulo forced equality at a generic
filter, or the existing `_/♯_` construction adapted; choose what the new reading requires and
say why). Prove or refute `E_S → E_ext` without any resizing atom, or isolate exactly what extra
hypothesis is needed (e.g. a property of the filter, of the name space, or of the quotient).

## Probe B: does the truth lemma need no atom in the new reading?

State the forcing relation as in the D3 doctrine (`Forcing/Doctrine/{Frame,Regular,Generic}`,
`Forcing/Logic.agda`, negative ∨ and ∃) for a ground with `Ω⁺`-valued membership/equality, a
generic filter `U` (meets ground-definable dense sets), and the extension of Probe A. Prove the
truth lemma `U ⊩ φ ⟺ extension ⊨ φ` in the new reading for the connectives and quantifiers
(atomic cases may be taken as hypotheses if they only restate the existing atomic forcing),
using no resizing atom and no E. If a step needs an atom or E, isolate it.

## Rules

Exactly those of `.../scratchpad/vsharp/brief.md` "Rules for probes": write only in S2; never
write into W or its `_build`; `--safe` always; one Agda process at a time, fewer than two
machine-wide; `timeout 600` per run; no postulates/holes/pragmas in anything reported as
established (an open goal must be reported as open); no Git commands that change state.
Keep each probe to a few hundred lines.

## Also (short, separate section of the report)

Independently of the existing code: if one started from scratch a project studying classical
theories (ZFC, forcing, inner models) in a constructive metatheory (HoTT/Cubical, no LEM, no
choice), where should the truth-value layer be placed, and why? Consider at least the
negative-translation reading (stable propositions at the carrier's level), the sheaf reading at
a lower level (the current design), relational versus meta-function presentations of operations,
and which resizing principles each makes tight. At most 400 words; mark literature recalled from
memory as such.

## Return (inline, at most 1,200 words)

Verdict per probe (proved / refuted / open, with the exact obstacle), files in S2 with lines and
seconds, what this means for forcing and geology over an arbitrary ground, then the from-scratch
section. Distinguish checked facts from estimates.
