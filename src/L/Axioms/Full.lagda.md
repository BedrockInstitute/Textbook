```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Separation and replacement, in full
<!--zh-->
# 完整的分离与替换
<!--ja-->
# 完全な分出公理と置換公理
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter proves separation and replacement in the constructible universe for arbitrary first-order formulas (`hasSeparationL`{.Agda}, `hasReplacementL`{.Agda}). Separation relativizes the formula to a stage obtained by reflection, which makes its quantifiers bounded and reduces it to the bounded case; replacement places the image of a functional relation in a stage and then separates it. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙中，对任意一阶公式证明分离与替换 (`hasSeparationL`{.Agda}、`hasReplacementL`{.Agda})。分离把公式相对化到由反射得到的某一层，使其量词有界，从而归结为有界的情形；替换则先把函数式关系的像放入某一层，再对它作分离。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能宇宙において、任意の一階論理式に対する分出と置換を証明する (`hasSeparationL`{.Agda}、`hasReplacementL`{.Agda})。分出は論理式を、反映によって得られる段階へ相対化して量化子を有界にし、有界な場合に帰着させる。置換は関数的な関係の像をある段階に入れ、そのうえで分出する。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Axioms.Full {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; hProp♯≡; ∣_∣♯; rec♯; map♯; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( con; Formula; ∃̇∈ )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
open import FOL.Manipulation.Relativization using ( relativize; Δ₀-relativize )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; Lset; Lset-trans; Lset-mono )
open import L.Stage {ℓ} Ωr using ( stage; stage-ord; stage-mem )
open import L.Axioms.Separation {ℓ} Ωr using ( module FunctionalImage; separateΔ₀ )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS )
open import L.FormulaReflection {ℓ} Ωr using ( mkReflect )
```

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
module Ren = Sat 𝒮ʟ id
```

```agda
private
  transIn : (β : V♯) {x y : V♯} → x ∈ᵗ y → y ∈ᵗ Lset β → x ∈ᵗ Lset β
  transIn β = Lset-trans β

  swap : Fin 2 → Fin 2
  swap zero    = suc zero
  swap (suc _) = zero

  swapFo : Formula S 2 → Formula S 2
  swapFo = renameFo swap

  swapAgrees : (x z : S) → Ren.Agrees swap (x ∷ z ∷ []) (z ∷ x ∷ [])
  swapAgrees x z zero       = refl
  swapAgrees x z (suc zero) = refl

  ⊨-swap : (φ : Formula S 2) (x z : S)
         → ((x ∷ z ∷ []) ⊨ swapFo φ) ≡ ((z ∷ x ∷ []) ⊨ φ)
  ⊨-swap φ x z = Ren.⊨-rename swap φ (x ∷ z ∷ []) (z ∷ x ∷ []) (swapAgrees x z)
```

```agda
hasSeparationL : (a : S) (φ : Formula S 1)
               → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
hasSeparationL a φ =
  subst (λ Q → isContr (SetOf Q)) (sym Q≡)
    (separateΔ₀ a (relativize c φ) (Δ₀-relativize c φ))
  where
  sa : V♯
  sa = stage (a .fst) (a .snd)
  R : Σ[ β ∶ V♯ ] Σ[ oβ ∶ _ ] ((sa ∈ᵗ β) × _)
  R = mkReflect φ sa (stage-ord (a .fst) (a .snd))
  β : V♯
  β = R .fst
  c : S
  c = LsetS β (R .snd .fst)
  fa∈β : a .fst ∈ᵗ Lset β
  fa∈β = Lset-mono {α = β} {β = sa} (R .snd .snd .fst) (stage-mem (a .fst) (a .snd))
  bridge : (x : S) → ⟨ x ∈ˢ a ⟩♯ → ((x ∷ []) ⊨ φ) ≡ ((x ∷ []) ⊨ relativize c φ)
  bridge x x∈a = R .snd .snd .snd (x ∷ []) (transIn β x∈a fa∈β , tt*)
  Q≡ : (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))
     ≡ (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ relativize c φ))
  Q≡ = funExt (λ x → hProp♯≡
    (λ h → h .fst , subst ⟨_⟩♯ (bridge x (h .fst)) (h .snd))
    (λ h → h .fst , subst ⟨_⟩♯ (sym (bridge x (h .fst))) (h .snd)))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Images (a : S) (φ : Formula S 2)
              (fc : (x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open FunctionalImage a (λ x y → (y ∷ x ∷ []) ⊨ φ) fc public
```

</div>
</details>

```agda
opaque
  hasReplacementL : (a : S) (φ : Formula S 2)
                  → ((x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯))
                  → isContr (SetOf (λ y → ∃̃[ x ∶ S ] (x ∈ˢ a) ∧̃ ((y ∷ x ∷ []) ⊨ φ)))
  hasReplacementL a φ fc =
    subst (λ Q → isContr (SetOf Q)) (sym Q≡)
      (hasSeparationL (LsetS βimg βimg-ord) imageFo)
    where
    open Images a φ fc
    Image : S → Ω♯ ℓ
    Image y = ∃̃[ x ∶ S ] (x ∈ˢ a) ∧̃ ((y ∷ x ∷ []) ⊨ φ)
    imageFo : Formula S 1
    imageFo = ∃̇∈ (con a) (swapFo φ)
    BoundedImage : S → Ω♯ ℓ
    BoundedImage y = (y ∈ˢ LsetS βimg βimg-ord) ∧̃ ((y ∷ []) ⊨ imageFo)
    Q≡ : Image ≡ BoundedImage
    Q≡ = funExt (λ y → hProp♯≡ (into y) (out y))
      where
      into : (y : S) → ⟨ Image y ⟩♯ → ⟨ BoundedImage y ⟩♯
      into y = rec♯ (BoundedImage y .fst) (BoundedImage y .snd) λ t →
          range∈βimg (t .fst) (t .snd .fst) y (t .snd .snd)
        , ∣ t .fst , (t .snd .fst , subst ⟨_⟩♯ (sym (⊨-swap φ (t .fst) y)) (t .snd .snd)) ∣♯
      out : (y : S) → ⟨ BoundedImage y ⟩♯ → ⟨ Image y ⟩♯
      out y h = map♯ (λ t → t .fst , (t .snd .fst , subst ⟨_⟩♯ (⊨-swap φ (t .fst) y) (t .snd .snd)))
                     (h .snd)
```
