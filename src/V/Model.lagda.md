```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The cumulative hierarchy models ZF
<!--zh-->
# 累积层级是 ZF 的模型
<!--ja-->
# 累積階層は ZF のモデル
<!--/-->

```agda
open import Base.Prelude
```

<!--en-->
This chapter proves that the structure `𝒮ᵥ`{.Agda} on the cumulative hierarchy is a model of Zermelo-Fraenkel set theory under Ω-resizing, `V⊨ZF`{.Agda}. Extensionality and foundation come from the hierarchy itself, and each existence axiom is realized by a construction of the preceding chapters. The chapter is parameterized by a universe level `ℓ`{.Agda}.
<!--zh-->
本章证明累积层级上的结构 `𝒮ᵥ`{.Agda} 在命题宇宙换级下是 ZF 的模型 (`V⊨ZF`{.Agda})。外延公理与基础公理来自层级本身，各条存在性公理由前几章的构造实现。本章以宇宙层级 `ℓ`{.Agda} 为参数。
<!--ja-->
本章は累積階層上の構造 `𝒮ᵥ`{.Agda} が命題宇宙リサイズのもとで ZF のモデルであること (`V⊨ZF`{.Agda}) を示す。外延性公理と基礎の公理は階層そのものから得られ、各存在公理は前の諸章の構成によって実現される。本章は宇宙レベル `ℓ`{.Agda} を引数にとる。
<!--/-->

```agda
module V.Model {ℓ : Level} where
```

```agda
open import Base.Impredicativity using ( ΩResizing )
open import Base.DoubleNegationSheaf using ( isNull; Ω♯; ⟨_⟩♯; hProp♯≡; map♯; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Semantics
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; sett; 𝒮ᵥ; extensionalV; foundationV )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
module Model = FOL.ZFModel 𝒮ᵥ
open Model using ( SetOf; setOf-unique; isZFModel; _⊆ˢ_ )
open FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
open At S id using ( _⊨_ )
```

```agda
realize : (Q : S → Ω♯ ℓ) (b : S)
        → ((x : S) → x ∈ᵗ b → ⟨ Q x ⟩♯) → ((x : S) → ⟨ Q x ⟩♯ → x ∈ᵗ b)
        → isContr (SetOf Q)
realize Q b to from = setOf-unique extensionalV Q (b , λ x → hProp♯≡ (to x) (from x))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module VModel (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
  open import V.Constructions {ℓ} Ωr
    using ( ∅; ∅-empty; ⁅_,_⁆; pair→; pair←; ⋃_; ⋃→; ⋃←
          ; separate; separate→; separate←; 𝒫V; power→; power←
          ; #_; ∈sucV→; ∈sucV←; ω; ω→; ω← )
```

```agda
  emptyZ : isContr (SetOf (λ _ → ⊥̃))
  emptyZ = realize _ ∅ (λ x m → ⊥₀-rec (∅-empty x m)) λ x ()

  pairZ : (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) ∨̃ (x ≈ˢ b)))
  pairZ a b = realize _ ⁅ a , b ⁆ (λ x → pair→) (λ x → pair←)

  unionZ : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)))
  unionZ a = realize _ (⋃ a) (λ x → ⋃→) (λ x → ⋃←)

  powerZ : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))
  powerZ a = realize _ (𝒫V a) (λ x → power→) (λ x → power←)
```

```agda
  separationZ : (a : S) (φ : Formula S 1)
              → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
  separationZ a φ = realize _ (separate a P nP)
    (λ x → separate→ a P nP) (λ x h → separate← a P nP (h .fst) (h .snd))
    where
    P : S → hProp (ℓ-suc ℓ)
    P x = ((x ∷ []) ⊨ φ) .fst
    nP : (x : S) → isNull ℓ (P x)
    nP x = ((x ∷ []) ⊨ φ) .snd
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (a : S) (φ : Formula S 2)
           (fc : (x : S) → x ∈ᵗ a → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯)) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      F : ⟪ a ⟫ → S
      F m = fc (⟪ a ⟫↪ m) (member a m) .fst .fst

      image : S
      image = sett ⟪ a ⟫ F

      Witness : S → Type (ℓ-suc ℓ)
      Witness y = Σ[ x ∶ S ] (x ∈ᵗ a) × ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯

      out : (y : S) → Σ[ m ∶ ⟪ a ⟫ ] F m ≡ y → Witness y
      out y u = ⟪ a ⟫↪ (u .fst) , member a (u .fst)
              , subst (λ v → ⟨ (v ∷ ⟪ a ⟫↪ (u .fst) ∷ []) ⊨ φ ⟩♯) (u .snd)
                      (fc (⟪ a ⟫↪ (u .fst)) (member a (u .fst)) .fst .snd)

      inn : (y : S) → Witness y → Σ[ m ∶ ⟪ a ⟫ ] F m ≡ y
      inn y w = m , cong (λ p → p .fst) (fc (⟪ a ⟫↪ m) (member a m) .snd (y , hφ))
        where
        m : ⟪ a ⟫
        m = ∈-asFiber (w .snd .fst) .fst
        hφ : ⟨ (y ∷ ⟪ a ⟫↪ m ∷ []) ⊨ φ ⟩♯
        hφ = subst (λ v → ⟨ (y ∷ v ∷ []) ⊨ φ ⟩♯) (sym (∈-asFiber (w .snd .fst) .snd))
                   (w .snd .snd)

    replacementZ : isContr (SetOf (λ y → ∃̃[ x ∶ S ] (x ∈ˢ a) ∧̃ ((y ∷ x ∷ []) ⊨ φ)))
    replacementZ = realize _ image (λ y → map♯ (out y)) (λ y → map♯ (inn y))
```

</div>
</details>

```agda
  infinityZ : isContr (SetOf (λ x → ∃̃[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] x ≈ˢ # (lower n)))
  infinityZ = realize _ ω
    (λ x m → map♯ (λ u → lift (u .fst) , u .snd) (ω→ m))
    (λ x t → ω← (map♯ (λ u → lower (u .fst) , u .snd) t))
```

```agda
  V⊨ZF : isZFModel
  V⊨ZF = record
    { extensional    = extensionalV
    ; foundation     = foundationV
    ; hasEmpty       = emptyZ
    ; hasPair        = pairZ
    ; hasUnion       = unionZ
    ; hasSeparation  = separationZ
    ; hasReplacement = replacementZ
    ; hasPower       = powerZ
    ; numeral        = #_
    ; numeral-zero   = ∅-empty
    ; numeral-suc    = λ n z → ∈sucV→ , ∈sucV←
    ; hasInfinity    = infinityZ }
```

</div>
</details>

```agda
V⊨ZF : ΩResizing (ℓ-suc ℓ) ℓ → isZFModel
V⊨ZF Ωr = VModel.V⊨ZF Ωr
```
