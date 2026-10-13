{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K10.LCollection {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( ∃̇_ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_ )
open import V.Description using ( ∈→; ∈← )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ; Lset; Lset-mono; Lset-trans; _⊨̄_ )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS )
open import L.ExistentialReflection {ℓ} ds Ω♯r using ( pickStage; pickWitness; indexEnv; module Single )
open import L.Model {ℓ} using ( agree )
open import Forcing.Collection 𝒮̄ʟ using ( HasCollection )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; ∣_∣¬¬; map¬¬; strong→weak )

open ZFStructure 𝒮̄ʟ using ( S; _∈ˢ_ )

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

  land : (x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ pickStage φ (x ∷ []) ∈ τ ⟩♯
  land x hx = subst (λ γ → ⟨ pickStage φ γ ∈ τ ⟩♯) (snd indices)
    (Single.pickLand φ σ oσ (fst indices))
    where
    below : ⟨ fst x ∈ Lset σ ⟩♯
    below = Lset-trans σ (∈→ hx) (stage-mem (fst A) (snd A))

    indices = indexEnv σ oσ (x ∷ []) (below , tt*)

  witnesses : (x : S) → ⟨ x ∈ˢ A ⟩♯
    → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ LsetS τ oτ) ∧̃ ((y ∷ x ∷ []) ⊨̄ φ) ⟩♯
  witnesses x hx = map¬¬
    (λ { (y , hy , body) → y , ∈← (Lset-mono (land x hx) hy) , agree ds Ω♯r φ (y ∷ x ∷ []) .fst body })
    (strong→weak (pickWitness φ (x ∷ []) (agree ds Ω♯r (∃̇ φ) (x ∷ []) .snd (total x hx))))
