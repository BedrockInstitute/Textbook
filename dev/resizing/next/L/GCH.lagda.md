```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The generalized continuum hypothesis inside L
<!--zh-->
# L 内部的广义连续统假设
<!--ja-->
# L の内部における一般連続体仮説
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.GCH {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_] )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Constructions {ℓ} Ωr using ( ω )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; IsOrd )
open import L.Cardinal {ℓ} Ωr using ( IsCardinalL; InjL; SuccCardL )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open ZFStructure 𝒮ʟ using ( S )

module ModelL = FOL.ZFModel 𝒮ʟ
```

```agda
GCHStatement : ModelL.isZFModel → Type (ℓ-suc ℓ)
GCHStatement zf =
  (κ : S)
  → IsOrd (κ .fst)
  → IsCardinalL κ
  → (κ .fst ∈ᵗ ω → ⊥₀)
  → ∥ Σ[ δ ∶ S ] (SuccCardL δ κ × InjL (𝒫 κ) δ × InjL δ (𝒫 κ)) ∥♯[ ℓ ]
  where open ModelL.isZFModel zf using ( 𝒫 )
```
