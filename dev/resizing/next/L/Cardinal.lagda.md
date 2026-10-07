```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Cardinals and coded injections inside L
<!--zh-->
# L 内部的基数与编码单射
<!--ja-->
# L の内部における基数と符号化された単射
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Cardinal {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_] )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( sucV; self∈sucV )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset→isL )
open import L.Ordinal {ℓ} Ωr using ( suc-ord )
open import L.Ordinal.Stages {ℓ} Ωr using ( ord∈Lset-suc )
open import L.Ordinal.SquareLaw {ℓ} Ωr using ( ordSWO )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯ )
open import L.Coding.Model {ℓ} Ωr using ( svAt; domAt )
open import L.Coding.Injection {ℓ} Ωr using ( injAt )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( _⊆ˢ_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
_↪_ : Type ℓ → Type ℓ → Type ℓ
X ↪ Y = Σ[ f ∶ (X → Y) ] ((x y : X) → f x ≡ f y → x ≡ y)

module LeastCardInjL (α : S) (oα : IsOrd (α .fst)) where
  hSucα : ⟨ isL (sucV (α .fst)) ⟩
  hSucα = Lset→isL (sucV (sucV (α .fst))) (suc-ord (suc-ord oα)) (sucV (α .fst))
            (ord∈Lset-suc (sucV (α .fst)) (suc-ord oα))

  up : ⟪ sucV (α .fst) ⟫ → S
  up m = ⟪ sucV (α .fst) ⟫↪ m , isL-trans (member (sucV (α .fst)) m) hSucα

  opaque
    w : SWO♯ (⟪ sucV (α .fst) ⟫)
    w = ordSWO (sucV (α .fst)) (suc-ord oα)

  opaque
    unfolding w
    w-lt : (m n : ⟪ sucV (α .fst) ⟫)
         → let module W = SWO♯ w in (m W.<∙ n) ≡ (⟪ sucV (α .fst) ⟫↪ m ∈ᵗ ⟪ sucV (α .fst) ⟫↪ n)
    w-lt m n = refl

  self : ⟪ sucV (α .fst) ⟫
  self = ∈-asFiber (self∈sucV (α .fst)) .fst

  self-eq : ⟪ sucV (α .fst) ⟫↪ self ≡ α .fst
  self-eq = ∈-asFiber (self∈sucV (α .fst)) .snd
```

## Internal injections and successor cardinals

```agda
InjCode : S → S → S → Type (ℓ-suc ℓ)
InjCode F a b =
    ⟨ (F ∷ a ∷ []) ⊨ svAt zero ⟩♯
  × ⟨ (F ∷ a ∷ []) ⊨ domAt zero (suc zero) ⟩♯
  × ⟨ (F ∷ a ∷ []) ⊨ injAt zero ⟩♯
  × ((x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst → y .fst ∈ᵗ b .fst)

InjL : S → S → Type (ℓ-suc ℓ)
InjL a b = ∥ Σ[ F ∶ S ] InjCode F a b ∥♯[ ℓ ]

IsCardinalL : S → Type (ℓ-suc ℓ)
IsCardinalL κ = (δ : S) → δ .fst ∈ᵗ κ .fst → (InjL κ δ → ⊥₀)

SuccCardL : S → S → Type (ℓ-suc ℓ)
SuccCardL δ κ =
    IsOrd (δ .fst)
  × IsCardinalL δ
  × (κ .fst ∈ᵗ δ .fst)
  × ((c : S) → IsOrd (c .fst) → IsCardinalL c → κ .fst ∈ᵗ c .fst → ⟨ δ ⊆ˢ c ⟩♯)
```
