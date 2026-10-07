```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Numerals in a successor-closed ordinal stage
<!--zh-->
# 对后继封闭的序数层中的数码
<!--ja-->
# 後者演算について閉じた順序数段階の数項
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Coding.NumeralBound {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Constructions {ℓ} Ωr using ( ∅; #_; sucV )
open import L.Constructible {ℓ} Ωr using ( IsOrd; Lset; Lset-mono )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
open import L.Ordinal {ℓ} Ωr using ( numeral-ord )
open import L.Ordinal.Stages {ℓ} Ωr using ( ord∈Lset-suc )
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

## A bound for monotone stage families

```agda
module BoundOver
  (T : S → S)
  (T-mono : {α β : S} → β ∈ᵗ α → {x : S} → x ∈ᵗ T β → x ∈ᵗ T α)
  (T-ord : (δ : S) → IsOrd δ → δ ∈ᵗ T (sucV δ))
  (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (∅∈λ : ∅ ∈ᵗ lam) where
  #∈λ : (k : ℕ) → (# k) ∈ᵗ lam
  #∈λ 0    = ∅∈λ
  #∈λ (suc k) = succλ (# k) (#∈λ k)
  #∈Tλ : (k : ℕ) → (# k) ∈ᵗ T lam
  #∈Tλ k = T-mono {α = lam} {β = sucV (# k)} (#∈λ (suc k))
    {x = # k} (T-ord (# k) (numeral-ord k))
```

## Numerals in the constructible hierarchy

```agda
module Bound (lam : S) (ordλ : IsOrd lam)
             (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
             (∅∈λ : ∅ ∈ᵗ lam) where
  open BoundOver Lset Lset-mono ord∈Lset-suc lam ordλ succλ ∅∈λ public
  num∈λ : (k : ℕ) → (numeralL k) .fst ∈ᵗ Lset lam
  num∈λ k = subst (_∈ᵗ Lset lam) (sym (numeralL-fst k)) (#∈Tλ k)
```
