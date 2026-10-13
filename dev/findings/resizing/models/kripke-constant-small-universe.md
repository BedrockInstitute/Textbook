# Models K, K′ and F: Kripke frames with a constant small universe

Status: 2026-10-12, [E] as a whole: a paper construction, not checked by a
reviewer. The lemmas from `src/` and the probes that it uses are [C]; the
ingredients that are argued rather than quoted are listed under "To review".

## Purpose

Separate principles that every topos model identifies. In a topos all
propositions resize, so `nr` holds and every principle below `nr` holds with it.
A separating model must keep the small level classical and make the large level
non-classical, so that `nr` fails while `sr` and `Ω♯r` hold.

## Model K

Classical metatheory: ZFC with enough inaccessibles.

- **Frame.** `C = (ℕ, ≥)` as a Kripke frame: a presheaf restricts from stage `n`
  to every `m ≥ n`. Each slice `C/n = {m ≥ n}` has a terminal object and is
  directed.
- **Semantics.** Cubical presheaves over `C`, equivalently the ∞-presheaf topos
  `Psh_∞(C)`, which has strict univalent universes [L: Shulman, All
  (∞,1)-toposes have strict univalent universes, arXiv:1904.07004].
- **Small universe.** `Type ℓ₀` is the constant one, `U₀ = Δ(U₀^□)`, pulled back
  along `C → 1`.
- **Large universes.** `Type ℓ` for `ℓ ≥ 1` are the Hofmann-Streicher universes of
  fibrewise κ_ℓ-small presheaves.

Truth values:

- **Small.** A small proposition is constant, and over a classical metatheory it
  is empty or inhabited, so `hProp ℓ₀ ≃ 2` and `LEM ℓ₀` holds.
- **Large.** A large proposition at stage `n` is a sieve on `n`: an up-set
  `{m ≥ k}` with `k ≥ n`, or `∅`. Slices are directed, so every nonempty sieve
  is dense, `¬S = ∅` and `¬¬S` is total. The stable large propositions are
  exactly `⊤` and `⊥`.

| Principle | Holds | Reason |
| --- | --- | --- |
| `LEM ℓ₀` | yes | constant propositions are decidable |
| `WLEM (ℓ₀+1)` | yes | `¬S ∨ ¬¬S` for a sieve `S`: `S = ∅` or `S` is dense, decided at each stage |
| `sr` | yes | `WLEM (ℓ₀+1) → StableResizing ℓ₀` (`WLEM→StableResizing` in `Base.Resizing`; earlier through `WLEM♯⁺`, `WLEM↔WLEM×WLEM♯⁺` and `WLEM♯⁺→StableResizing` in [ExcludedMiddleOneLevelUp.agda](../probes/ExcludedMiddleOneLevelUp.agda)) [C for the lemmas] |
| `Ω♯r` | yes | `WLEM→Ω♯Resizing` [C for the lemma] |
| `nr` | no | under `LEM ℓ₀` every large proposition is null at `ℓ₀` (`SmallLEM.allNull`), so `nr` is propositional resizing (`SmallLEM.nr→propResizing`) [C, ImageShiftForms]; the sieve `{m ≥ n+1}` at stage `n` is neither `⊤` nor `⊥` and has no small copy |
| `IrrefutableResizing` | no | the dense sieve `{m ≥ n+1}` at stage `n` is irrefutable and not constant; also `IrrefutableResizing → nr` (`irrefutableResizing→nr`) [C, DataImageShift F3a] |
| `CoveredResizing` | yes | `LEM→CoveredResizing` in [OuterPart.agda](../probes/OuterPart.agda) [C for the lemma] |
| `DNS♯` | no | under `LEM ℓ₀` it is the unrestricted shift (`SmallLEM.dns♯→dns`) [C]; take `X = ℕ`, `P_k = {m ≥ k}`: each `¬¬P_k` holds and `∀k. P_k = ∅` |
| `Description` | yes | `V♯` is the constant `ΔV`; a compatible family on a dense, hence nonempty and connected, sieve is constant and glues; separatedness is `stableV♯` [C] |
| `ImageShift`, `RepShift`, Replacement schema | yes | from `Description` [C, see [description-and-replacement.md](../principles/description-and-replacement.md)] |

Separations witnessed by K:

- `Description ⇏ nr`, so the description principle is a strict weakening of null
  resizing;
- `Description ⇏ IrrefutableResizing`, so `Description` is strictly weaker than
  the ♭ invariance cell of the [resizing map](../principles/resizing-map.md),
  which is propositional resizing;
- `CoveredResizing ⇏ IrrefutableResizing`, equivalently
  `CoveredResizing ⇏ PropResizing`, and `CoveredResizing ⇏ nr`;
- `Description ⇏ DNS♯` and `ImageShift ⇏ DNS♯`;
- `sr ∧ Ω♯r ⇏ nr`;
- `WLEM` at every level with `¬nr`. `WLEM` holds above `ℓ₀` because the large
  universes are fibrewise and their propositions are sieves. This answers
  negatively the questions "does `WLEM` give `NullResizing`, `Ω♯⁺`-resizing or
  propositional resizing" (Q3 to Q5 of the 2026-10 resizing investigation).

Fragment interpreted: two universes with Π, Σ, paths, ℕ, `⊥`, propositional
truncation, `hProp` and the HIT `V♯`. `V⁺` is a Σ-type over `V♯ → Ω⁺`. This
covers every statement in the principles notes.

## Model K′

The same construction over `C = (ℕ, ≤)`, whose slices are `{0, …, n}`.

- Sieves on `n` are `{0, …, k}`, and all nonempty ones are dense.
- A small family of nonempty sieves has a nonempty intersection, so `DNS♯` holds.
- `nr` fails: `{0, …, n-1}` is neither `⊤` nor `⊥` at stage `n`.
- `sr`, `Ω♯r` and `Description` hold as in K.

Witness: `DNS♯ ∧ sr ∧ Ω♯r ∧ Description ⇏ nr`.

## Model F

The same construction over the fork `F = {0 < 1, 0 < 2}`: a root with two
incomparable successors, and a presheaf restricts from `0` to `1` and to `2`.
This is the family `C = D × E` below with `D` trivial and `E = F`; every slice
of the frame has a terminal object, so `Δ` is the inverse image of a locally
connected morphism and the constant universe `U₀` is a universe with
`V♯ = ΔV`, subject to the same review items as K.

Truth values at stage `0`: the sieves `∅`, `{1}`, `{2}`, `{1,2}` and the total
one. Negation: `¬{1} = {2}`, `¬{1,2} = ∅`. Dense (irrefutable): `{1,2}` and the
total sieve. Stable: `∅`, `{1}`, `{2}` and the total sieve. Stages `1` and `2`
are terminal: every proposition there is `⊤` or `⊥`, the fragment is classical,
and `nr`, hence `Description`, holds there.

| Principle | At stage `0` | Reason |
| --- | --- | --- |
| `LEM ℓ₀`, `Ω♯r` | hold | small propositions are constant, `Ω♯ ℓ₀ ≃ 2` |
| `sr` | fails | `{1}` is stable and not constant, so it has no small copy |
| `nr`, `IrrefutableResizing`, `PropResizing` | fail | each implies `sr` (`NullResizing→StableResizing` in src; `irrefutableResizing→propResizing` [C, DataImageShift F3a]) |
| `Description` | fails | the compatible family `(x at 1, y at 2)` with `x ≠ y` on the dense sieve `{1,2}` has no gluing in the constant `ΔV` |
| `ImageShift` | holds | its conclusion `¬¬ Coll` holds at `0` iff `Coll` holds on a dense sieve, that is at `1` and at `2`, where `Description`, hence `DataImageShift`, holds [C for `description→dataImageShift`] |
| `RepShift`, `DNS♯` | hold | the same argument: `¬¬ ∀` holds at `0` iff `∀` holds at `1` and `2`, where the logic is classical |

Separations witnessed by F:

- `ImageShift ∧ Ω♯r ⇏ Description`;
- `ImageShift ⇏ sr` and `RepShift ⇏ sr`;
- `DNS♯ ⇏ Description` and `DNS♯ ⇏ sr`;
- `Ω♯r ⇏ sr` (read off the table: `Ω♯r` holds and `sr` fails).

`Description` fails for the single family `{1,2} → ΔV`, while every
member-indexed family is collected after one more step of the frame. F does not
decide the open question whether `ImageShift ∧ sr ∧ Ω♯r` gives `Description`,
because `sr` fails in it; the next section says why every model of this kind
must fail `sr` or validate `Description`.

## The obstruction this family reveals

Generalize to `C = D × E`, with the small universe pulled back from a fibrewise
universe on `Psh(D)` along the projection, `E` any poset, and the large
universes fibrewise on `D × E` [E]:

- **`sr` forces directed slices.** If some slice `E/e` has two elements with no
  common lower bound, `¬¬(↓e₁)` is a stable large proposition with no small copy,
  so `sr` fails. If every slice is directed, every regular sieve has product form,
  and `sr` holds.
- **`Description` holds on `D`.** `nr` holds in `Psh(D)`, hence `Description` does.
- **`Description` lifts to `D × E`.** With directed slices, a compatible family on
  a dense sieve of `D × E` factors through a dense sieve of `D` and glues.

So in this family `sr` implies `Description`, and hence `ImageShift`.

Model F shows the mechanism from the other side. `{1,2} = {1} ⊎ {2}` as
presheaves, so any small universe closed under `⊎` that contains the stable
propositions `{1}` and `{2}` (which `sr` demands) contains the irrefutable
`{1,2}`, along which `V♯` then glues at level `ℓ`, and `Description` becomes the
level-`ℓ` sheaf property. The same holds for every finite frame, and for every
frame in which an irrefutable sieve is a finite union of stable ones. Model K
escapes only because its dense sieves `{m ≥ k}` are not finite unions of stable
sieves; that is why its slices are directed and `Description` holds there.

The same holds for sheaf models `Sh(X)` with a constant small universe:

- **Local connectedness is needed.** The small universe is closed under Π only
  if `X` is locally connected.
- **`sr` then forces `Description`.** Every open is irreducible, hence connected,
  and the constancy argument applies. An example is `Sh(Spec ℤ)`, which refutes
  `DNS♯` through the closed points and validates `Description`.
- **The disconnected candidate fails earlier.** Extremally disconnected spaces
  would refute `Description`, but they are not locally connected, so their
  constant universe is not closed under Π.

Consequence: a countermodel to `sr ∧ Ω♯r → ImageShift`, or to
`ImageShift ∧ sr ∧ Ω♯r → Description`, must refute `Description` while keeping
`sr`. It therefore cannot be a presheaf or sheaf model whose small universe is
pulled back from a resizing level. It must be predicative at the small level.
Since `Description` is equivalent to `DataImageShift` (see
[description-and-replacement.md](../principles/description-and-replacement.md)),
the precise target for the second question is a family `u` on a set `a₀` at
which `Coll a₀ u` is irrefutable but not inhabited, a ¬¬-collection of
¬¬-singletons with no actual collecting set, while every stable proposition one
level up is small.

## Candidates beyond this family

- **Assemblies.** Assemblies and PERs over a classical metatheory with
  predicative Grothendieck universes validate `nr`: a proposition is fibrewise a
  set of realizers [E].
- **Cubical assemblies with predicative universes.** These are the most promising
  candidate.
  - Uemura shows that resizing into the impredicative universe `PER` fails
    (Theorem 23, §5.3). He leaves open whether the predicative universes satisfy
    propositional resizing (Remark 20) [L: Uemura, Cubical assemblies, a
    univalent and impredicative universe and a failure of propositional
    resizing, arXiv:1803.06649].
  - `Ω♯r` holds there [L: Swan, Double negation stable h-propositions in cubical
    sets, arXiv:2209.15035, Ex. 4.5, Thm. 4.3], and so does `sr` [E].
  - Using this candidate requires settling Uemura's open question first.
- **Kripke models of set theory with growing universes.** These refute Ω-resizing
  but not two-level propositional resizing [L: Lubarsky, Independence results
  around constructive ZF, APAL 132 (2005)].
- **Proof-theoretic route.** `sr ∧ Ω♯r ∧ ImageShift` proves `V♯ ⊨ ZF` at every
  level. A metatheory modelling `sr ∧ Ω♯r` that is weaker than the theories so
  interpreted would refute the derivation by Gödel's second incompleteness
  theorem. K lives in ZFC with ω inaccessibles, which is too strong for this.

## To review

These steps are argued rather than quoted or checked. They apply to K, K′ and F
alike, since all three are built the same way over frames whose slices have
terminal objects:

1. **`Δ` along `C` preserves what the small universe needs.** Every slice has a
   terminal object, so `Δ` is the inverse image of a locally connected geometric
   morphism [L: Johnstone, Elephant C3.3]. The argued part is that it also
   preserves dependent products along constant families, the interval,
   cofibrations, Glue and fibrancy, so that `U₀` is a universe, and the initial
   algebra of `Y ↦ Σ_{X:U₀} Y^X`, so that `V♯` is `Δ` of the HIT computed in
   cubical sets.
2. **`LEM ℓ₀` for constant propositions.** It is quoted for the simplicial model
   [L: Kapulkin and Lumsdaine, The law of excluded middle in the simplicial model
   of type theory, 2020]. The claim that the cubical model behaves the same needs
   a reference or a proof. Alternatively, run the whole argument in the
   ∞-categorical semantics, where only the simplicial statement is used.
3. **Sieves are the large propositions.** That the large propositions at a stage
   are exactly the sieves is standard for presheaf toposes. It should be confirmed
   for the fibrewise Hofmann-Streicher universes used here.
