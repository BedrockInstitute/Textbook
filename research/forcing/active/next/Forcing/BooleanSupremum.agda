{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.BooleanSupremum {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.BooleanOrder 𝒮 using ( subsetAt )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; CodedComplete; _≤ᴮ_ )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

UpperBound : S → S → Ω♯ (ℓ-suc ℓ)
UpperBound X v = ∀̃[ u ∶ S ] (u ∈ˢ X) ⇒̃ (u ⊆ˢ v)

upperBoundAt : ∀ {n} → Fin n → Fin n → Formula S n
upperBoundAt X v = ∀̇ ((var zero ∈̇ var (suc X)) ⇒̇ subsetAt zero (suc v))

upperBound-reading : ∀ {n} (X v : Fin n) (γ : Vec S n)
  → (γ ⊨ upperBoundAt X v) ≡ UpperBound (lookup X γ) (lookup v γ)
upperBound-reading X v γ = Ω♯≡ (λ h → h) (λ h → h)

Supremum : S → S → S → Ω♯ (ℓ-suc ℓ)
Supremum B X v = (v ∈ˢ B) ∧̃ (UpperBound X v
  ∧̃ (∀̃[ w ∶ S ] (w ∈ˢ B) ⇒̃ (UpperBound X w ⇒̃ (v ⊆ˢ w))))

supremumAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
supremumAt B X v = (var v ∈̇ var B) ∧̇ (upperBoundAt X v
  ∧̇ (∀̇ ((var zero ∈̇ var (suc B)) ⇒̇ (upperBoundAt (suc X) zero ⇒̇ subsetAt (suc v) zero))))

supremum-reading : ∀ {n} (B X v : Fin n) (γ : Vec S n)
  → (γ ⊨ supremumAt B X v) ≡ Supremum (lookup B γ) (lookup X γ) (lookup v γ)
supremum-reading B X v γ = Ω♯≡ (λ h → h) (λ h → h)

module AtComplete
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (B : S) (L : Lattice B) (complete : CodedComplete B L) where

  open CodedComplete complete

  supremum-total : (X : S) (bounded : ⟨ X ⊆ˢ B ⟩♯)
    → ⟨ Supremum B X (fst (supᴮ X bounded)) ⟩♯
  supremum-total X bounded = snd (supᴮ X bounded) ,
    (λ u hu → sup-ub X bounded (u , bounded u hu) hu) ,
    λ w hw upper → sup-lub X bounded (w , hw) (λ u hu → upper (fst u) hu)

  supremum-only : (X : S) (bounded : ⟨ X ⊆ˢ B ⟩♯) (v : S)
    → ⟨ Supremum B X v ⟩♯ → v ≡ fst (supᴮ X bounded)
  supremum-only X bounded v (hv , upper , least) = extensional (λ x → Ω♯≡
    (least (fst value) (snd value) (fst (snd (supremum-total X bounded))) x)
    (sup-lub X bounded (v , hv) (λ u hu → upper (fst u) hu) x))
    where
    value = supᴮ X bounded

  supremum-unique : (X : S) (bounded : ⟨ X ⊆ˢ B ⟩♯)
    → isContr (Σ[ v ∶ S ] ⟨ Supremum B X v ⟩♯)
  supremum-unique X bounded = (fst (supᴮ X bounded) , supremum-total X bounded) ,
    λ { (v , h) → Σ≡Prop (λ v → snd (fst (Supremum B X v)))
      (sym (supremum-only X bounded v h)) }
