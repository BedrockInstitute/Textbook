# Open questions

Status: 2026-10-12. Each entry gives the question, the current assessment with
its confidence, what is known around it, and the obstruction. Move an entry to
the note of its subject when it is settled.

| Id | Question | Assessment | Known | Obstruction |
| --- | --- | --- | --- | --- |
| F1 | `sr ∧ Ω♯r → ImageShift`? Equivalently: does the Replacement schema hold on `V♯` in the stable reading under the two size principles? | not derivable, 70 % | the bounded case holds from `sr` [C]; `Description`, `DNS♯` and `nr` each suffice [C] | every derivation stops at a missing common bound; the natural models cannot refute it, because in them `sr` forces `Description` |
| F2 | `sr ∧ Ω♯r → Description`? | not derivable, 75 % | `Description → sr` [C]; model K has `Description` and not `nr` | the same obstruction as F1; a countermodel must be predicative at the small level |
| F3 | `ImageShift ∧ sr ∧ Ω♯r → Description`? | not derivable, 80 % | `Description → ImageShift` [C] | no argument found, and no model separates them |
| F4 | `CoveredResizing → IrrefutableResizing`? | not derivable, 60 % | the converse holds [C, AtomMap M1] | the gap is `¬¬P → ∥ P ∥♯[ ℓ ]` for a proposition one level up, the stability of a null proposition, the same gap as between `nr` and `sr` |
| F5 | Are the four cells of the resizing map independent? | see the table in [resizing-map.md](principles/resizing-map.md) | `LEM (ℓ-suc ℓ)` gives all four | no predicative model at hand |
| F6 | Does `ImageShift → RepShift` hold? | not derivable, estimate | `RepShift → ImageShift` [C]; `ImageShift ⇏ DNS♯` in model K [E] | `ImageShift` collects the values into a set without choosing a function of representatives |

Candidate countermodel for F1 and F2: cubical assemblies with predicative
universes. Using it requires settling Remark 20 of Uemura's *Cubical assemblies*
(arXiv:1803.06649) negatively, with a witness that is null at the small level and
along which the constant `V` fails to glue. See
[kripke-constant-small-universe.md](models/kripke-constant-small-universe.md).
