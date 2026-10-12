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
| F7 | Does propositional resizing (`sr ∧ IrrefutableResizing`) give Ω-resizing (`Ω♯r ∧ Ω♭r`)? de Jong and Escardó's open direction | not derivable, 75 % | their Prop. 2.5: propositional resizing in both directions gives only that `Ω` is small one universe up [L] | pointwise resizing produces no small type representing the whole universe of propositions, which is impredicativity proper; a model of propositional resizing whose `Ω` is not small (an impredicative Prop, after checking its levels) would settle it |
| F8 | `sr → Ω♯r`? `nr → Ω♯r`? (part of F5) | not derivable, 70 % | `WLEM → Ω♯r` [C, in src]; `Ω♯r ⟺` a monic presentation of `{∅,{∅}}` by a small sheaf set [C, UnionJP] | `Ω♯r` is the smallness of `Bool♯`, which pointwise resizing does not touch; needs a model of null or stable resizing in which `Ω♯ ℓ` is not small |
| F9 | Is Ω♯⁺-resizing (`nr ∧ Ω♯r`) strictly weaker than the two-level `ΩResizing (ℓ-suc ℓ) ℓ` of the earlier book? | strictly weaker, estimate | `ΩResizing (ℓ-suc ℓ) ℓ → nr ∧ Ω♯r` [C on 2026-10-08 against `src` at `190cb55d`, probe `SharpResizing.Ωr→Ω♯r` of the internal-resizing study; not ported, since the two-level principle left the book] | should fail in a model where the ¬¬-subtopos has a small classifier but the ambient universe does not; no such model checked |
| F10 | Does Union for `V♯` (equivalently `JP`, joint presentations) imply `Ω♯r`? Is Union provable with no assumption? | both no, estimates (the first with lower confidence) | Union ⟺ JP ⟺ BP, `Ω♯r → JP`, `AC♯ → JP`, the exact gap `Ω♯r ⟺` monic sheaf presentations [C, UnionJP]; see [presentations-and-union.md](principles/presentations-and-union.md) | a proof would build a small sheaf set with two separated points from choices of plain index types; a separating model needs type-theoretic choice with univalent HITs; unprovability needs Swan's cubical sets under Brouwer's principle, not carried out |
| F11 | Strong Collection and `Δ₀`-Collection for `V♯` in the sheaf reading (and for the HoTT book's `V`) | `Δ₀`-Collection expected by the mere-presentation argument, Strong Collection not | the HoTT book (below Cor. 10.5.9) and de Jong, Kraus, Nordvall Forsberg and Xu (LICS 2023) leave it open for `V` [L]; Gambino's names model has it only from the metatheory's Collection [L] | with truncated existentials the names proof needs a double-negation shift over the index type; neither direction probed |
| F12 | A machine-checked predicative constructible universe: `𝒮ᵥ ↾ isL₀ ⊨ T₀ + Union + Δ₀-Replacement`, with the lifting theorem `isL₀ ≡ isL` under `Ω♯r` | argued, not checked | `TreeL` builds `V₀`, `_⊨₀_`, `𝒟₀`, `L₀`, `isL₀` and `Δ₀` absoluteness [C]; see [predicative-constructible.md](principles/predicative-constructible.md) | the stage bookkeeping of `L.Axioms.Basic` along notations is unwritten; no type-theoretic model of a classical KP-like theory is in print (Avigad gives an interpretation) [L] |
| F13 | Are set-presentability of the ¬¬ formal topology (Gambino 2006, Def. 2.20), (DNSP) (Aczel and Gambino 2006, Thm. 5.17), accessibility of ¬¬-nullification (Rijke, Shulman and Spitters, Def. 2.21, Ex. 2.28) and `Ω♯r` (with `nr`, Ω♯⁺-resizing) the same datum? | not written down anywhere; conjecture that set-presentability is a different, WISC-like principle | `Ω♯⁺r ⟺ nr ∧ Ω♯r` [C, SharpPlusResizing]; `Ω♯r ⟺` every set has a small type of members [C, in src] | the four notions live in different frameworks; stating and proving the equivalences in one type theory would place the book's assumption exactly |
| F14 | The proof-theoretic strength of Cubical Agda as used (`--guardedness`, induction-recursion, general HITs): hypothesis (H), "Z₂ proves Con(T)" | believed, unproved for the exact feature set | ordinal analyses cover Martin-Löf type theory with universes and W-types, the Mahlo universe and induction-recursion [L]; the cubical model can be carried out in CZF + REA with universes (nLab) | outside the project's scope; it is the single hypothesis behind the conditional impossibility of resizing-free ZF, see [resizing-free-zf.md](obstructions/resizing-free-zf.md) |
| F15 | Is host accessibility `WellFounded _∈_` provable on the sheaf hierarchy from the resizing atoms? | not provable, estimate | it is equivalent to the ¬¬-stability of `Acc` [C, prototype `AccSpike` under the two-level assumption]; the book uses the sheafified `Acc♯` instead | every direct route needs a double-negation shift over the small member type; a realizability-style countermodel would settle it, see [host-accessibility.md](obstructions/host-accessibility.md) |

Settled since the list of 2026-10-09: "does `WLEM` give `nr`, Ω♯⁺-resizing or
propositional resizing" (the old Q3 to Q5) are answered negatively by model K,
recorded [E] in
[kripke-constant-small-universe.md](models/kripke-constant-small-universe.md);
"the atoms imply neither `WLEM` nor `LEM`" (the old Q6 and Q7) is recorded in
[sheaf-toposes.md](models/sheaf-toposes.md).

Candidate countermodel for F1 and F2: cubical assemblies with predicative
universes. Using it requires settling Remark 20 of Uemura's *Cubical assemblies*
(arXiv:1803.06649) negatively, with a witness that is null at the small level and
along which the constant `V` fails to glue. See
[kripke-constant-small-universe.md](models/kripke-constant-small-universe.md).
