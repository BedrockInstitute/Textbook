{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K15.OmegaCardinal {ℓ : Level} where

open import FOL.ZFStructure using ( module hPropView )
open import V.Hierarchy {ℓ} using ( 𝒮ᵥ )
open import V.Presentation {ℓ} using ( member; fiber; ↪-inj )
open import V.Coding {ℓ} using ( #-inj′ )
open import L.Ordinal {ℓ} using ( #∈ω; ∈#-elim )

import L.Cardinal
import L.CardinalAbove
import K15.OmegaPowerComparison

import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Data.Fin.Base as FB
open import Cubical.Data.Fin.Properties using ( pigeonhole-special )
open import Cubical.Data.Sigma using ( Σ≡Prop )
open import Cubical.Data.Nat.Order using ( _<_; isProp≤ )
open import Cubical.Foundations.HLevels using ( isProp× )
open import Cubical.HITs.CumulativeHierarchy.Base using ( setIsSet )
open import Cubical.HITs.CumulativeHierarchy.Properties using ( ⟪_⟫; ⟪_⟫↪ )
open import Cubical.HITs.CumulativeHierarchy.Constructions
  using ( module InfinitySet )
open InfinitySet {ℓ} using ( ω; #_ )

open hPropView 𝒮ᵥ

_↪_ : Type ℓ → Type ℓ → Type ℓ
X ↪ Y = Σ[ f ∶ (X → Y) ] ((x y : X) → f x ≡ f y → x ≡ y)

ωIx : ℕ → ⟪ ω ⟫
ωIx n = fiber ω (#∈ω n) .fst

ωIx-eq : (n : ℕ) → ⟪ ω ⟫↪ (ωIx n) ≡ # n
ωIx-eq n = fiber ω (#∈ω n) .snd

ωIx-inj : (m n : ℕ) → ωIx m ≡ ωIx n → m ≡ n
ωIx-inj m n e = #-inj′ (sym (ωIx-eq m) ∙ cong ⟪ ω ⟫↪ e ∙ ωIx-eq n)

isProp-below : (n : ℕ) (x : S)
             → isProp (Σ[ k ∶ ℕ ] ((k < n) × (x ≡ # k)))
isProp-below n x u v = Σ≡Prop
  (λ k → isProp× isProp≤ (setIsSet x (# k)))
  (#-inj′ (sym (u .snd .snd) ∙ v .snd .snd))

∈#-index : (n : ℕ) (x : S) → ⟨ x ∈ˢ (# n) ⟩
         → Σ[ k ∶ ℕ ] ((k < n) × (x ≡ # k))
∈#-index n x h = PT.rec (isProp-below n x) (λ z → z) (∈#-elim n x h)

numIx : (n : ℕ) → ⟪ # n ⟫ → ℕ
numIx n m = ∈#-index n (⟪ # n ⟫↪ m) (member (# n) m) .fst

numIx-< : (n : ℕ) (m : ⟪ # n ⟫) → numIx n m < n
numIx-< n m = ∈#-index n (⟪ # n ⟫↪ m) (member (# n) m) .snd .fst

numIx-eq : (n : ℕ) (m : ⟪ # n ⟫) → ⟪ # n ⟫↪ m ≡ # (numIx n m)
numIx-eq n m = ∈#-index n (⟪ # n ⟫↪ m) (member (# n) m) .snd .snd

numIx-inj : (n : ℕ) (m m′ : ⟪ # n ⟫) → numIx n m ≡ numIx n m′ → m ≡ m′
numIx-inj n m m′ e =
  ↪-inj {a = # n} (numIx-eq n m ∙ cong (λ k → # k) e ∙ sym (numIx-eq n m′))

private
  boundedMap : (n : ℕ) (g : ℕ → ℕ) → ((k : ℕ) → g k < n)
             → FB.Fin (suc n) → FB.Fin n
  boundedMap n g bnd i = g (FB.toℕ i) , bnd (FB.toℕ i)

boundedNoInj : (n : ℕ) (g : ℕ → ℕ)
             → ((k : ℕ) → g k < n)
             → ((a b : ℕ) → g a ≡ g b → a ≡ b)
             → Empty.⊥
boundedNoInj n g bnd inj = clash .snd .snd .fst
  (FB.toℕ-injective
    (inj (FB.toℕ (clash .fst)) (FB.toℕ (clash .snd .fst))
         (cong fst (clash .snd .snd .snd))))
  where
  clash = pigeonhole-special (boundedMap n g bnd)

ω↪numeral-absurd : (n : ℕ) → (⟪ ω ⟫ ↪ ⟪ # n ⟫) → Empty.⊥
ω↪numeral-absurd n (f , finj) = boundedNoInj n g bnd ginj
  where
  g : ℕ → ℕ
  g k = numIx n (f (ωIx k))

  bnd : (k : ℕ) → g k < n
  bnd k = numIx-< n (f (ωIx k))

  ginj : (a b : ℕ) → g a ≡ g b → a ≡ b
  ginj a b e = ωIx-inj a b
    (finj (ωIx a) (ωIx b) (numIx-inj n (f (ωIx a)) (f (ωIx b)) e))

ω-noInj : (δ : S) → ⟨ δ ∈ˢ ω ⟩ → (⟪ ω ⟫ ↪ ⟪ δ ⟫) → Empty.⊥
ω-noInj δ δ∈ω h = PT.rec Empty.isProp⊥
  (λ { (k , e) → ω↪numeral-absurd (lower k)
                   (subst (λ t → ⟪ ω ⟫ ↪ ⟪ t ⟫) (sym e) h) })
  δ∈ω

module Internal (lem : LEM (ℓ-suc ℓ)) where

  open L.CardinalAbove {ℓ} lem using ( IsCardinal; ambient→internal )
  open L.Cardinal {ℓ} lem using ( IsCardinalL )
  open K15.OmegaPowerComparison {ℓ} lem using ( ωʟ )

  ω-IsCardinal : IsCardinal ω
  ω-IsCardinal = ω-noInj

  ωʟ-IsCardinalL : IsCardinalL ωʟ
  ωʟ-IsCardinalL = ambient→internal ωʟ ω-IsCardinal
