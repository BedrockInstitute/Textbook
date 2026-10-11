# Book-wide rename specification (owner-approved 2026-10-08)

This supersedes the rename table in `TASKS.md` §4.

## Principles

1. **Objects.**
   - Null truth values are `Ω♯`. The bracket gives the topology level, and `⁺` means one level up.
   - Plain propositions are `hProp ℓ` (Ω) and `hProp (ℓ-suc ℓ)` (Ω⁺). There is no code name for Ω/Ω⁺; they appear only in principle names.
2. **Resizing principles** are named `<object>Resizing` (or `PropResizing`/`NullResizing` for the pointwise ones) and take the base level `ℓ` only.
3. **Instance parameters** drop `Resizing` and add `r`: `pr`, `Ωr`, `Ω⁺r`, `nr`, `Ω♯r`, `Ω♯⁺r`.
4. **Implications and equivalences between principles** are named by their type names (`A→B`, `A↔B×C`).
5. **Lemmas about an object** are named after the object.
6. **Terms.**
   - zh/ja use symbols for universe smallness (`Ω♯⁺ 降级` / `Ω♯⁺ リサイズ`).
   - The words 命题降级 / 零化命题降级 (命題リサイズ / 零化命題リサイズ) stay for the pointwise principles.

## Objects

| Old | New | Meaning |
| --- | --- | --- |
| `hProp♯ ℓ₀ ℓ` | `Ω♯[ ℓ₀ ] ℓ` | null propositions for topology level ℓ₀, at level ℓ-max ℓ₀ ℓ |
| `Ω₀ ℓ` (= `hProp♯ ℓ ℓ`) | `Ω♯ ℓ` | same-level null = stable propositions |
| `Ω♯ ℓ` (= `hProp♯ ℓ (ℓ-suc ℓ)`) | `Ω♯⁺ ℓ` | one level up |
| `↑₀ : Ω₀ ℓ → Ω♯ ℓ` | `↑⁺ : Ω♯ ℓ → Ω♯⁺ ℓ` | |
| `hProp♯≡` | `Ω♯[]≡` (general) | Use sites at Ω♯⁺ become `Ω♯⁺≡` (new specialization) and same-level sites `Ω♯≡`. Use the generic one only where levels are generic. Sort the sites with the typechecker. |
| `Ω₀≡` | `Ω♯≡` | |
| `isSetHProp♯`, `isSheafHProp♯`, `glueHProp♯`, `glueHProp♯-β`, `sepHProp♯` | `isSetΩ♯[]`, `isSheafΩ♯[]`, `glueΩ♯[]`, `glueΩ♯[]-β`, `sepΩ♯[]` | |
| `Ω♯≃Ω₀` | `Ω♯⁺≃Ω♯` | |
| `Bool♯≃Ω₀`, `Mem-two≃Ω₀`, `sΩ₀`, `toΩ₀`, `fromΩ₀` | `Bool♯≃Ω♯`, `Mem-two≃Ω♯`, `sΩ♯`, `toΩ♯`, `fromΩ♯` | |

## Principles

| Old | New type | Parameter | en term | zh term | ja term |
| --- | --- | --- | --- | --- | --- |
| `Resizing (ℓ-suc ℓ) ℓ` | `PropResizing ℓ` | `pr` | propositional resizing | 命题降级 | 命題リサイズ |
| `ΩResizing ℓ ℓ` | `ΩResizing ℓ` | `Ωr` | Ω-resizing | Ω 降级 | Ω リサイズ |
| `ΩResizing (ℓ-suc ℓ) ℓ` | `Ω⁺Resizing ℓ` | `Ω⁺r` | Ω⁺-resizing | Ω⁺ 降级 | Ω⁺ リサイズ |
| `NR ℓ` | `NullResizing ℓ` | `nr` | null resizing | 零化命题降级 | 零化命題リサイズ |
| `isEssSmall (Ω₀ ℓ)` | `Ω♯Resizing ℓ` | `Ω♯r` (was `Ω₀r`) | Ω♯-resizing | Ω♯ 降级 | Ω♯ リサイズ |
| `ΩResizing♯ ℓ` | `Ω♯⁺Resizing ℓ` | `Ω♯⁺r` (was `Ωr`) | Ω♯⁺-resizing | Ω♯⁺ 降级 | Ω♯⁺ リサイズ |

- **Shapes.**
  - `PropResizing ℓ = (P : hProp (ℓ-suc ℓ)) → hasSize ℓ P`.
  - `ΩResizing ℓ = Σ[ Ω ∶ Type ℓ ] (hProp ℓ ≃ Ω)`.
  - `Ω⁺Resizing ℓ = Σ[ Ω ∶ Type ℓ ] (hProp (ℓ-suc ℓ) ≃ Ω)`.
  - `NullResizing` keeps NR's shape.
  - `Ω♯Resizing ℓ = isEssSmall (Ω♯ ℓ)`.
  - `Ω♯⁺Resizing ℓ = Σ[ Ω ∶ Type ℓ ] (Ω♯⁺ ℓ ≃ Ω)`.
- **Ω¬¬.** The Ω♯-resizing glossary notes say that it is de Jong–Escardó's Ω¬¬-resizing (same-level null = stable).
- **Old term ids.** Keep the old ids where they exist and change only the renderings; add new ids for new entries. `proposition-universe-resizing` currently means Ω⁺-resizing: retarget its renderings to Ω⁺-resizing, and add a new `omega-resizing` entry for same-level Ω-resizing.

## Lemmas

| Old | New |
| --- | --- |
| `Resizing`/`ΩResizing` (two-level general definitions) | removed; replaced by the specializations above |
| `ΩResizing→Resizing` | `Ω⁺Resizing→PropResizing` |
| (new) | `Ω⁺Resizing→ΩResizing`, `PropResizing×ΩResizing→Ω⁺Resizing`, `Ω⁺Resizing↔PropResizing×ΩResizing` |
| `Ωr→Ω♯r` | `Ω⁺Resizing→Ω♯⁺Resizing` |
| `Ω♯r→NR` | `Ω♯⁺Resizing→NullResizing` |
| `Ω♯r→Ω₀r` | `Ω♯⁺Resizing→Ω♯Resizing` |
| `NR×Ω₀r→Ω♯r` | `NullResizing×Ω♯Resizing→Ω♯⁺Resizing` |
| `Ω♯r↔NR×Ω₀r` | `Ω♯⁺Resizing↔NullResizing×Ω♯Resizing` |
| `nullΩ₀r` | `nullΩ♯Resizing` |
| `WEM→Ω₀r` | `WEM→Ω♯Resizing` |
| `IR→NR`, `NR→NS`, `IEM↔NR` | `IR→NullResizing`, `NullResizing→NS`, `IEM↔NullResizing` |
| `Classical (nr : NR ℓ)` | `Classical (nr : NullResizing ℓ)` |
| `Encoding (Ω₀r …)` | `Encoding (Ω♯r : Ω♯Resizing ℓ)` |

## The level family (approved 2026-10-08)

| Old | New |
| --- | --- |
| `IsLevel`, `IsLevelₚ`, `isPropIsLevel`, `level-unique`, `levelExists`, `byLevel`, `accByLevel` | `IsFirstStage`, `IsFirstStageₚ`, `isPropIsFirstStage`, `firstStage-unique`, `firstStageExists`, `byFirstStage`, `accByFirstStage` |
| `LevelAt`, `LevelAt-in`, `LevelAt-out` | `FirstStageAt`, `FirstStageAt-in`, `FirstStageAt-out` |
| `levelStage` | `firstStageBound`, or `firstStageStage` after reading its meaning |
| `levelFo`, `Δ₀-levelFo`, `level-sound`, `level-complete`, `levelIn` | `stageFo`, `Δ₀-stageFo`, `stage-sound`, `stage-complete`, `stageIn` |

In the en prose of the GCH chapters (HierarchyDescription, CondensationTransfer, SkolemHull), "level" in the sense of a stage becomes "stage".

## Execution notes

- Apply all token renames **simultaneously**, by whole Agda token: a single pass with an exact-token map. Sequential renaming would collide: old `Ω♯` becomes `Ω♯⁺` while old `Ω₀` becomes `Ω♯`; old `Ωr` becomes `Ω♯⁺r` while new `Ωr` is a different principle.
- **Collision check before applying:** no new name may already exist.
- Apply the renames to code and to inline `{.Agda}` spans, and to prose words that name the principles: "Ω♯-resizing" →「Ω♯⁺-resizing」，层化命题宇宙降级 → Ω♯⁺ 降级，稳定命题宇宙降级 → Ω♯ 降级，命题宇宙降级 → Ω⁺ 降级 where it meant Ω⁺, and so on, in all three languages.
- **Reading check.** After the rename, re-read the sentences that explain the objects. Old prose that says "Ω♯ ℓ is one level up" must now say Ω♯⁺.
