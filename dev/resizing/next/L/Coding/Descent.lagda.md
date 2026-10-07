```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Rank descent through coded pairs
<!--zh-->
# 沿编码对作秩下降
<!--ja-->
# 符号化された対に沿う階数降下
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Coding.Descent {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∣_∣♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Constructions {ℓ} Ωr using ( ⁅_,_⁆; pair←; ⁅_⁆s )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Rank {ℓ} Ωr using ( rank; rank-mono; rank-ord )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

## The steps

```agda
pair∈ : (u v w : S) → (w ≡ u) ⊎ (w ≡ v) → w ∈ᵗ ⁅ u , v ⁆
pair∈ u v w h = pair← ∣ h ∣♯

trans≺ : (x y z : S) → x ∈ᵗ y → rank y ∈ᵗ rank z → rank x ∈ᵗ rank z
trans≺ x y z x∈y ry∈rz = rank-ord z .fst (rank-mono x y x∈y) ry∈rz
```

## Into a tagged payload

```agda
pair-component≺ : (a b x : S) → (x ≡ a) ⊎ (x ≡ b) → rank x ∈ᵗ rank (pr a b)
pair-component≺ a b x h = trans≺ x ⁅ a , b ⁆ (pr a b) (pair∈ a b x h)
  (rank-mono ⁅ a , b ⁆ (pr a b) (pair∈ ⁅ a ⁆s ⁅ a , b ⁆ ⁅ a , b ⁆ (inr refl)))

payload≺ : (c z : S) → rank z ∈ᵗ rank (pr c z)
payload≺ c z = pair-component≺ c z z (inr refl)

leftPart : (c a b : S) → rank a ∈ᵗ rank (pr c (pr a b))
leftPart c a b = rank-ord (pr c (pr a b)) .fst
  (pair-component≺ a b a (inl refl)) (payload≺ c (pr a b))

rightPart : (c a b : S) → rank b ∈ᵗ rank (pr c (pr a b))
rightPart c a b = rank-ord (pr c (pr a b)) .fst (payload≺ a b) (payload≺ c (pr a b))
```
