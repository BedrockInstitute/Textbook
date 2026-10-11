# Survey: does the port need general sheafification `♯`? (2026-10-06)

This note is read-only evidence for choosing the definition of the sheaf
existential `∥ X ∥♯`. It compares a dedicated HIT with `♯ ∥ X ∥₁`. No Agda
was run for it.

## Sources

- `site/host-lem-inventory.json`, all 67 direct `lem` uses. A Sonnet
  subagent classified each use by the type its case split produces, reading
  the signatures; the coordinator spot-checked six of them.
- The prototype `dev/resizing/{Presentation,Constructions,Recursion,Ordinal,Collection,Semantics,Model}.agda`
  (V♯ ⊨ ZF) and `AccFusion*.agda`.
- Counts of propositional-truncation tokens inside Agda fences of `src/`.

## Findings

1. **Proposition level** (either definition serves):
   - In `src` code there are 663 `rec₁`, 281 `map₁`, 326 `∣_∣₁`, 466 `∥_∥₁`,
     271 `squash₁`, 77 `∃[ ]` and 39 `∨`, about 2,100 tokens in about 85 modules.
   - No elimination of a truncation into a non-proposition exists. The
     subagent searched for `rec→Set`, `elim→Set`, `SetTruncation` and similar
     patterns and found none.
   - Data is extracted from existentials only into propositions with a
     uniqueness proof (about 20 sites, such as `LeastOrd`, `isContr` and
     `Σ` types).
2. **Classical case splits** (67 rows):
   - Into a proposition: 28 rows. Of these, 16 are plainly ¬¬-stable. The other
     12 involve `∥…∥₁`, `Acc` or equality in an index type, and the port makes
     each of them null.
   - Into data of a model set: 17 rows. This includes the 3 rows whose target
     is an index type `⟪ a ⟫ = Σ x, x ∈ a`. That type is a sheaf, because V♯
     is a sheaf and membership is null.
   - Resizing only: 3 rows. Decision builders and generic helpers: 6 rows.
   - Into a host type that is not a sheaf: 13 rows, 11 distinct eliminations.
     - Seven can be re-expressed without `♯`:
       - a Bool relation becomes a truth-value relation;
       - `maskOf` runs under a dense goal;
       - in `scan`, `Fin n` is only an induction device;
       - `top?` becomes a nested `caseSheaf`;
       - the trichotomies in `Linear`, `precedes-tri` and `side` become an
         `Ω♯` trichotomy.
     - Three use ℕ or `Fin` indices: `levelData`, `toFin` and `named`. Each
       has an in-model alternative: the members `⟪ ω ⟫` or `⟪ # n ⟫` of a V♯
       set, which form a sheaf.
     - One is partial: `leastName`, where the arity and the parameter vector
       are host syntax.
   - About five consumer families re-eliminate the classical `Tri` tag. They
     have the same remedy as the trichotomies above.
3. **Prototype.** V♯ ⊨ ZF and `Acc♯` were proved using only the HIT existential
   `∥_∥ᶜ` (85 uses). General `♯` was never used. `AccFusion` borrows only the
   `isSheafSet` record, and `VB.agda` already takes the HIT existential in a
   `seteq` constructor.

## Conclusion

No surveyed site needs `∥ X ∥♯` to be literally `♯ ∥ X ∥₁`. General
set-level `♯` would serve at most four eliminations, and each has an in-model
alternative. The plan's "target `Fin → ⟪#n⟫`" is one of these: it moves to
the member type of a V♯ set and needs no `♯`.
