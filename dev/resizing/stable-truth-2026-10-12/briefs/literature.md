# Literature survey: more elegant forms of the "route 2" construction

You are a research agent. Read-only on the repository; write nothing anywhere except, if useful,
notes in `<scratchpad>/litsurvey/`. No Agda runs (other agents use the machine's two Agda
slots). No Git commands that change state. Use web search and fetch extensively; prefer primary
sources (arXiv, journal pages, authors' pages, nLab, HoTT book, agda-unimath, TypeTopology);
cite every claim with a URL and say whether you read the source or only its abstract/snippet.

## Context (Cubical Agda project, constructive metatheory: no LEM, no choice)

- Universe of sets `V♯₀ : Type (ℓ+1)`: a HIT cumulative hierarchy, locally small (membership and
  equality are level-ℓ propositions), a ¬¬-sheaf only for the level-ℓ ¬¬-topology (it glues
  along irrefutable level-ℓ propositions). Code: `<forcing worktree>/src/V/Hierarchy.lagda.md`, sheaf notions in `src/Base/DoubleNegationSheaf.lagda.md`, resizing
  principles in `src/Base/Resizing.lagda.md` and `src/Base/ResizedLEM.lagda.md` (NullResizing ⟺
  LEM♯⁺ one level up; StableResizing ⟺ WLEM♯⁺; Ω♯Resizing).
- Classical theories (ZFC, forcing, L, GCH, set-theoretic geology) are interpreted with truth
  values in the ¬¬-stable propositions at the carrier's level ℓ+1 (negative translation:
  ∃ = ¬¬Σ, ∨ = ¬¬⊎).
- Problem: definite descriptions ("a set unique up to ¬¬ exists") need the carrier to be a
  ¬¬-sheaf at its OWN level; a HIT gluing constructor along level-(ℓ+1) propositions forces the
  carrier up a universe (regress). Uniform principles ("every ℓ-sheaf is an (ℓ+1)-sheaf") are
  equivalent to NullResizing (checked).
- Adopted solution ("route 2", checked in Agda probes in
  `<scratchpad>/vsharp3/probe/Completion.agda` and `SheafifiedV.agda`; read them):
  for a setoid (Y, E) at level ℓ+1 with Ω♯(ℓ+1)-valued E, take X = Σ (c : Y → Ω♯(ℓ+1)).
  ¬¬∃ x. ∀ y. c y ⇔ E x y ("¬¬-singleton classes"), X : Type (ℓ+2). Then X is a ¬¬-sheaf at
  level ℓ+1 with definite descriptions by comprehension (no assumption), quantifiers over X reduce
  to quantifiers over Y (¬¬-surjective cover η), so truth values stay at ℓ+1; V♯ := X for
  Y = V♯₀ is elementarily equivalent to V♯₀ in the stable reading; assumptions only
  StableResizing (separation) and Ω♯Resizing (union, power). The same construction serves L,
  quotients of forcing names, and ground chains.

## Questions

1. Where does this construction appear in the literature, and under what names? (E.g. the
   ¬¬-sheafification of a ¬¬-separated object as ¬¬-closed singletons / subobjects of Ω^X,
   Johnstone's Elephant, Mac Lane–Moerdijk; the Lawvere–Tierney associated-sheaf functor via
   the "closure in Ω^Y"; Dedekind vs Cauchy reals as the analogy; Russell's description operator
   and unique choice in toposes; partial elements and lifting.)
2. Type-theoretic treatments: sheafification and lex/topological modalities in HoTT
   (Rijke–Shulman–Spitters "Modalities in HoTT", Quirin–Tabareau, Christensen–Opie–Rijke–Scoccola
   "Localization in HoTT"), universe levels of sheafification, accessibility (localization at a
   SMALL family exists without raising the universe; is the ¬¬-topology at level ℓ+1 accessible
   by a small family?), de Jong–Escardó on size and predicativity ("Size matters", Ω¬¬-resizing,
   their treatment of ¬¬-stable propositions and sheaves), agda-unimath / TypeTopology code.
3. Set-theoretic models in type theory with classical truth values: the HoTT-book cumulative
   hierarchy and its local smallness, Aczel's sets-as-trees, Gylterud's multisets and
   "From multisets to sets", Ledent, Kraus et al. on ordinals, Swan; negative translations of
   ZF/IZF (Friedman 1973, Powell, Grayson), Boolean- and sheaf-valued models (Fourman, Scott,
   Hayashi, Bell), algebraic set theory (Joyal–Moerdijk, Awodey et al.), forcing in type theory
   (Coquand–Mannaa, Jaber–Tabareau–Sozeau, Bezem et al.), "classical sets" or "¬¬-sets" in
   constructive frameworks.
4. Is there a MORE ELEGANT way to obtain the same effect, for example: (a) a single
   reflective-subuniverse/modality statement ("V is the ¬¬-sheafification of V₀ at level ℓ+1")
   with a universal property instead of the explicit Σ-type; (b) a construction that avoids the
   universe bump (e.g. accessible localization, small generating families of dense propositions,
   impredicative encodings that are valid under StableResizing alone); (c) defining the cumulative
   hierarchy directly as an initial algebra in the category of ¬¬-sheaves (algebraic set theory
   style) so that sheafness and descriptions are by construction; (d) a quotient-inductive or
   HIIT presentation that is already a sheaf at its own level; (e) anything else you find.
   For each: what it buys, what it costs (universe level, assumptions, Agda feasibility, impact on
   the quantifier reduction and the elementary-equivalence argument).
5. Pitfalls known in the literature for this kind of completion (e.g. failure of ∈-induction or
   Foundation, extensionality issues, size of the completion, interaction with choice/GCH proofs).

## Return (inline, at most 1,500 words)

An annotated bibliography (each item: citation, URL, what it shows, read or abstract-only), then
answers to 1 to 5 with a clear recommendation: keep the explicit construction, or switch to a
more elegant formulation (state it precisely), and why. Mark anything recalled from memory without
a source as such.
