{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )

module K15.OmegaCardinal {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( stableTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj )
open import V.Constructions {ℓ} Ω♯r using ( ω; #_; ω→ )
open import V.Coding {ℓ} Ω♯r using ( #-inj′ )
open import V.Ordinal {ℓ} Ω♯r using ( #∈ω; ∈#-elim )
open import L.Cardinal {ℓ} Ω♯r using ( _↪_; IsCardinalL )
open import L.Axioms.Infinity {ℓ} Ω♯r using ( ωʟ )

import L.CardinalAbove

import Cubical.Data.Fin.Base as FB
open import Cubical.Data.Fin.Properties using ( pigeonhole-special )
open import Cubical.Data.Nat.Order using ( _<_; <-split; ¬-<-zero )
open import Forcing.Stable using ( ¬¬♯; rec¬¬; ∣_∣¬¬; map¬¬; absurd¬¬ )

open TruthView 𝒮̃ᵥ (stableTruth V♯) using ( _∈ᵗ_ )

ωIx : ℕ → ⟪ ω ⟫
ωIx n = ∈-asFiber (#∈ω n) .fst

ωIx-eq : (n : ℕ) → ⟪ ω ⟫↪ (ωIx n) ≡ # n
ωIx-eq n = ∈-asFiber (#∈ω n) .snd

ωIx-inj : (m n : ℕ) → ωIx m ≡ ωIx n → m ≡ n
ωIx-inj m n e = #-inj′ (sym (ωIx-eq m) ∙ cong ⟪ ω ⟫↪ e ∙ ωIx-eq n)

boundedNoInj : (n : ℕ) (g : FB.Fin (suc n) → FB.Fin n)
             → ((a b : FB.Fin (suc n)) → g a ≡ g b → a ≡ b) → ⊥₀
boundedNoInj n g inj = clash .snd .snd .fst (inj _ _ (clash .snd .snd .snd))
  where
  clash = pigeonhole-special g

ω↪numeral-absurd : (n : ℕ) → (⟪ ω ⟫ ↪ ⟪ # n ⟫) → ⊥₀
ω↪numeral-absurd n (f , finj) = absurd¬¬ clash (choices (suc n))
  where
  Idx : ℕ → Type (ℓ-suc ℓ)
  Idx k = Σ[ i ∶ ℕ ] ((i < n) × (⟪ # n ⟫↪ (f (ωIx k)) ≡ # i))

  Choice : ℕ → Type (ℓ-suc ℓ)
  Choice j = (k : ℕ) → k < j → Idx k

  choices : (j : ℕ) → ⟨ ¬¬♯ (Choice j) ⟩♯
  choices zero = ∣ (λ k k<0 → ⊥₀-rec (¬-<-zero k<0)) ∣¬¬
  choices (suc j) = rec¬¬ (¬¬♯ (Choice (suc j)))
    (λ c → map¬¬ (λ here k k<sj → ⊎-rec (c k) (λ e → subst Idx (sym e) here) (<-split k<sj))
      (∈#-elim n (⟪ # n ⟫↪ (f (ωIx j))) (member (# n) (f (ωIx j)))))
    (choices j)

  clash : Choice (suc n) → ⊥₀
  clash c = boundedNoInj n g ginj
    where
    g : FB.Fin (suc n) → FB.Fin n
    g i = c (fst i) (snd i) .fst , c (fst i) (snd i) .snd .fst

    ginj : (a b : FB.Fin (suc n)) → g a ≡ g b → a ≡ b
    ginj a b e = FB.toℕ-injective (ωIx-inj (fst a) (fst b) (finj _ _ (↪-inj
      (c (fst a) (snd a) .snd .snd ∙ cong #_ (cong fst e) ∙ sym (c (fst b) (snd b) .snd .snd)))))

ω-noInj : (δ : V♯) → δ ∈ᵗ ω → (⟪ ω ⟫ ↪ ⟪ δ ⟫) → ⊥₀
ω-noInj δ δ∈ω h = absurd¬¬ (λ { (k , e) → ω↪numeral-absurd k (subst (λ t → ⟪ ω ⟫ ↪ ⟪ t ⟫) e h) })
  (ω→ δ∈ω)

module Internal (ds : Description ℓ) where

  open L.CardinalAbove {ℓ} ds Ω♯r using ( IsCardinal; ambient→internal )

  ω-IsCardinal : IsCardinal ω
  ω-IsCardinal = ω-noInj

  ωʟ-IsCardinalL : IsCardinalL ωʟ
  ωʟ-IsCardinalL = ambient→internal ωʟ ω-IsCardinal
