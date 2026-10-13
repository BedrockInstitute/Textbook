# The stable reading

Status: 2026-10-12. Probes: [StableLogic.agda](../probes/StableLogic.agda),
[StableTruth.agda](../probes/StableTruth.agda),
[ExtractionTransfer.agda](../probes/ExtractionTransfer.agda),
[UniformCollapse.agda](../probes/UniformCollapse.agda),
[Completion.agda](../probes/Completion.agda),
[SheafifiedV.agda](../probes/SheafifiedV.agda),
[LSheafified.agda](../probes/LSheafified.agda).

## Two readings of a model one level up

A model with carrier `S : Type (ℓ-suc ℓ)` can take its truth values in

- the **sheaf reading** (the book at present): `Ω♯⁺ ℓ`, propositions of level
  `ℓ-suc ℓ` that are null for the level-`ℓ` ¬¬-topology, with `∃ = ∥ Σ ∥♯[ ℓ ]`;
- the **stable reading**: `Ω⁺ = Ω♯ (ℓ-suc ℓ)`, propositions stable at their own
  level, with `∨ = ¬¬⊎` and `∃ = ¬¬Σ`.

## Classical logic is free in the stable reading

`stableTruth` is a `TruthValues` instance for any carrier, and `classical` proves
excluded middle for every truth value, with no assumption [C, StableLogic]. The
interfaces `FOL.Hyperdoctrine`, `FOL.ZFStructure` and `FOL.Semantics` accept the
instance unchanged [C, StableTruth, SheafifiedV]. In the sheaf reading the same
excluded middle one level up is exactly `nr` (`NullResizing ⟺ LEM♯⁺`, [ExcludedMiddleOneLevelUp.agda](../probes/ExcludedMiddleOneLevelUp.agda)).

## ZF on `V♯` in the stable reading

The atoms `∈⁺`, `≈⁺` of `V♯` are already stable at `ℓ-suc ℓ`, from the small
copies of membership and identity, so no constructor is added [C, StableTruth (1)].

| Axiom | Consumes | Evidence |
| --- | --- | --- |
| extensionality | nothing | `ext⁺` [C] |
| empty set, pairing | nothing | `empty⁺`, `pairing⁺` [C] |
| union, power set | `Ω♯r` | `union⁺`, `power⁺` [C] |
| separation for every formula | `sr` | `separation⁺` [C]; tight: separation by every stable predicate implies `sr` (`predSeparation→sr`) [C] |
| replacement, data form (`isContr` hypothesis) | nothing | `dataReplacement⁺` [C, ImageShiftForms] |
| replacement schema (internal hypothesis) | `ImageShift` | see [description-and-replacement.md](description-and-replacement.md) |

## Extraction

`Extraction X`: for a stable predicate `φ` on `X` with at most one solution and
`¬¬∃ y. φ y`, a solution exists as data.

- For a carrier with stable identity, `Extraction X` is the ¬¬-sheaf condition at
  the carrier's own level `ℓ-suc ℓ` (`sheaf→extraction`, `extraction→sheaf`)
  [C, ExtractionTransfer A0].
- It passes to every subtype cut out by a stable predicate (`restrict`)
  [C, ExtractionTransfer A1].
- On `V♯`: `nr → Extraction V♯ → sr` (`nr→extraction`, `extraction→sr`)
  [C, StableTruth (7)]. `Extraction V♯` is the description principle, see
  [description-and-replacement.md](description-and-replacement.md).
- Uniform forms collapse: "every proposition of level `ℓ-suc ℓ` null for `ℓ` is
  stable" (`NullDenseTrue`), "every `ℓ`-sheaf set of level `ℓ-suc ℓ` with stable
  identity is an `(ℓ-suc ℓ)`-sheaf" (`UniformLift`) and "extraction for every such
  carrier" (`UniformE`) are each equivalent to `nr` [C, UniformCollapse]. A
  principle of this kind is therefore only weaker than `nr` when it names one
  carrier.

## The ¬¬-completion of a setoid

For a setoid `(Y, E)` of level `ℓ-suc ℓ` with `E` valued in `Ω⁺`, `Build Y E` is
the type of `Ω⁺`-valued predicates on `Y` that are ¬¬-equal to some `E x`, at
level `ℓ-suc (ℓ-suc ℓ)` [C, Completion]:

- it is an `(ℓ-suc ℓ)`-sheaf (`sheafX`) and has extraction by comprehension
  (`extraction`), with no assumption;
- `η : Y → Build Y E` is effective and ¬¬-surjective (`effective`, `cover`);
- quantifiers over it reduce to quantifiers over `Y`, so it carries truth values
  at level `ℓ-suc ℓ` (`truthX`).

This is the associated sheaf of a separated object [L: Mac Lane and Moerdijk V.3;
Johnstone, Elephant A4.4; Swan, Oracle modalities, arXiv:2406.05818, Def. 3.2,
Thm. 3.4]. The universe bump is inherent without resizing [L: Rijke, Shulman and
Spitters, Ex. 2.28].

For `V⁺ = Build V♯ (≡)` [C, SheafifiedV]:

- `V♯ ≼ V⁺` is elementary in the stable reading (`agree`);
- the power set is realized in `V⁺` from `Ω♯r` (`powerᵥ`);
- under the description principle, `η` is an equivalence (`η-equiv`, F5).

The constructible universe on `V⁺` [C, LSheafified]: the stable class of
constructible elements with extraction (A3), least ordinals of ¬¬-inhabited stable
classes as data with no assumption (A4), least elements of sheafified well-orders
(A5), and the small copy of the constructible class from `sr` and `Ω♯r` (A6).

What `V⁺` does not give without a further principle is Replacement: see
[description-and-replacement.md](description-and-replacement.md).

Performance note: transparent stable atoms copied through a module application
exhausted 8 GB in 157 s; sealing them `opaque` at birth brought the check to 1 s
(`dev/cubical-agda-performance.md`, S-1).

## The two readings agree under null resizing

Probe: [Agree.agda](../probes/Agree.agda) [C]. Under `nr`, the stable reading
and the sheaf reading assign logically equivalent truth values to every
formula in every environment (`agree`). The two term evaluations agree
definitionally; the atoms and the bounded quantifiers agree with no
assumption; the one step that costs the atom is at `∨` and at the unbounded
`∃`, where a double negation at level `ℓ+1` must enter the sheaf existential
at level `ℓ` (`¬¬→♯`, through `null→stableˢ` on the small copy that `nr`
provides). Without `nr` the readings differ exactly there.

## Scott's trick in the stable reading

Probe: [Scott.agda](../probes/Scott.agda) [C]. A class of names (a stable
equivalence class `R` of sets satisfying a stable predicate `Name`) is
represented by the set of its members of least rank. Inputs: the description
principle as `Extraction V♯`, `sr` (separation by a stable predicate through
small copies), a rank function with `rank-ord`, the ¬¬-trichotomy of ordinals,
and a bounding set for each rank ("`V_{ρ+1}` exists"). No well-order of the
names is used.

- S1: `scott : N → V♯`, with `related` (`R x y → scott x ≡ scott y`) and
  `effective` (the converse). The minimal names of a class exist in the ¬¬
  sense by ∈-induction on ranks (`noMin`, `minimal`); all minimal names have
  the same rank by trichotomy (`sameRank`); the Scott set is a separation of
  the stage of that rank (`build`); the description principle extracts it.
- S2: the carrier `Q' = { s | ¬¬∃ x. scott x ≡ s }` is a stable subclass of
  `V♯`, so it has extraction from the one principle (`ExtractionTransfer` A1),
  with `cls : N → Q'` ¬¬-surjective and `R`-injective. This is exactly the
  interface the forcing truth lemma consumed, so no `NameStable` hypothesis is
  needed.
- S3: the membership of the extension pulled back along `cls`, with
  `cls x ∈Q' cls y ≡ M x y`, and the structure `𝒬'` in the stable reading.

## Classes

Probe: [ClassLogic.agda](../probes/ClassLogic.agda) [C], for class forcing,
second-order frameworks and the geology targets.

- K1: classes `V⁺ → Ω⁺` of the completion are the classes `V♯ → Ω⁺` of the
  hierarchy; restriction along `η` is an equivalence (`Cls≃`).
- K2: under `sr` alone, `Ω⁺ ≃ Ω♯ ℓ`, so the type of classes is equivalent to
  the level-`ℓ+1` type `V♯ → Ω♯ ℓ`; class quantifiers `∀ᶜ`, `∃ᶜ` land in
  `Ω⁺`, impredicative comprehension in the style of Kelley-Morse is a
  definition (`kmClass`), and a class unique up to ¬¬ is extracted by
  comprehension (`extractClass`). No principle one level up is used.
- K3: for host-level descriptions one level up the exact cost is
  `StableResizing (ℓ-suc ℓ)`: `Ω⁺` is a ¬¬-sheaf at level `ℓ+2` if and only if
  `sr⁺` holds (`sr⁺→sheaf`, `sheaf→sr⁺`), which is the analogue of the
  resizing the present design needs at that level.

## Forcing in the stable reading

Probe: [forcing/StableForcingTruth.agda](../probes/forcing/StableForcingTruth.agda),
checked 2026-10-12 on a copy of `research/forcing` at `ff21a89c` with the
forcing doctrine modules `Forcing.Doctrine.{Frame,Regular,Generic}`; not
checkable in this tree, so [C on that branch, E here].

- B1: truth at a filter is the negative form, `Truth⁺ U f ≡ Gt f`, as
  `∃ = ¬¬Σ`.
- B2 to B4: the truth lemma of the D3 doctrine holds for every formula with no
  resizing atom and no extraction principle: the forcing predicate at a
  generic filter is the one-point doctrine, the stable semantics of the name
  structure realizes it, and satisfaction over names equals satisfaction in
  the extension along `cls`, by ¬¬-surjectivity of classes. The D3 doctrine is
  reused byte-identically.
- Extension extraction: names inherit extraction from the ground (a stable
  subtype) [C there]; the quotient needs `NameStable` in general, holds with a
  well-order of names [C there], or via Scott's trick with ranks and stage
  sets (above), or for free with the extension carrier `Build N R`
  (`Completion`).
- Forcing over an abstract ground needs no resizing atom: the hypothesis
  `isSheaf (ℓ-suc ℓ) S` (extraction for the ground) replaces `isSheaf ℓ S` and
  `nr`; it is free for `V♯` under the description principle and for stable
  subclasses such as `L` [E].

## The mantle [E]

With uniform ground definability (one fixed `groundFormula` with a set
parameter, all bounded, as in the forcing branch's `Geology.GroundDefinability`)
the mantle is a first-order stable subclass with free extraction [C by reading
of that branch, not checked here]. Only a second-order definition, an
intersection over arbitrary classes, would need more. Still to formalize: the
converse "r codes a ground", downward directedness (Usuba), mantle ⊨ ZFC
(Fuchs, Hamkins and Reitz), the generic mantle; none appears to need more than
`sr`, `Ω♯r` and the stable reading. Every geology argument that forms images
(rank suprema, Scott's trick, covering functions) inherits the Replacement gap
of [description-and-replacement.md](description-and-replacement.md).
