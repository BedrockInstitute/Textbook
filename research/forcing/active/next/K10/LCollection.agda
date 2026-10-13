{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K10.LCollection {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; stableTruth; module TruthView )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ; Lset; Lset-mono; Lset-trans; IsOrd; _⊨̄_ )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS )
open import L.ExistentialReflection {ℓ} ds Ω♯r using ( pickStage; pickWitness; indexEnv; module Single )
open import Forcing.Collection 𝒮̄ʟ using ( HasCollection )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮̄ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮̃ᵥ (stableTruth V♯) using ( _∈ᵗ_ )

hasCollection : HasCollection
hasCollection A φ total = ∣ LsetS τ oτ , witnesses ∣¬¬
  where
  σ : V♯
  σ = stage (fst A) (snd A)

  oσ : IsOrd σ
  oσ = stage-ord (fst A) (snd A)

  τ : V♯
  τ = Single.Fstep φ σ oσ

  oτ : IsOrd τ
  oτ = Single.Fstep-ord φ σ oσ

  land : (x : S) → ⟨ x ∈ˢ A ⟩♯ → pickStage φ (x ∷ []) ∈ᵗ τ
  land x hx = subst (λ γ → pickStage φ γ ∈ᵗ τ) (snd indices)
    (Single.pickLand φ σ oσ (fst indices))
    where
    below : fst x ∈ᵗ Lset σ
    below = Lset-trans σ hx (stage-mem (fst A) (snd A))

    indices = indexEnv σ oσ (x ∷ []) (below , tt*)

  witnesses : (x : S) → ⟨ x ∈ˢ A ⟩♯
    → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ LsetS τ oτ) ∧̃ ((y ∷ x ∷ []) ⊨̄ φ) ⟩♯
  witnesses x hx = map¬¬
    (λ { (y , hy , body) → y , Lset-mono (land x hx) hy , body })
    (pickWitness φ (x ∷ []) (total x hx))
