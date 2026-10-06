{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCollection {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropStructure )
open import L.Constructible {ℓ}
  using ( 𝒮ʟ; Lset; Lset-mono; Lset-layer; layer-trans; IsOrd )
open import FOL.Semantics 𝒮ʟ using ( module At )
open import L.Stage {ℓ} lem using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} using ( LsetS )
open import L.ExistentialReflection {ℓ} lem
  using ( Wit; pickStage; pickWitness; indexEnv; module Single )
open import Forcing.Collection 𝒮ʟ using ( HasCollection )
open import Cubical.HITs.CumulativeHierarchy.Base using ( V; _∈_ )

open hPropStructure 𝒮ʟ
open At S id using ( _⊨_ )

hasCollection : HasCollection
hasCollection A φ total = ∣ LsetS τ oτ , witnesses ∣₁
  where
  σ : V ℓ
  σ = stage (fst A) (snd A)

  oσ : IsOrd σ
  oσ = stage-ord (fst A) (snd A)

  τ : V ℓ
  τ = Single.Fstep φ σ oσ

  oτ : IsOrd τ
  oτ = Single.Fstep-ord φ σ oσ

  land : (x : S) → ⟨ x ∈ˢ A ⟩ → ⟨ pickStage φ (x ∷ []) ∈ τ ⟩
  land x hx = subst (λ γ → ⟨ pickStage φ γ ∈ τ ⟩) (snd indices)
    (Single.pickLand φ σ oσ (fst indices))
    where
    below : ⟨ fst x ∈ Lset σ ⟩
    below = layer-trans (Lset-layer σ) hx (stage-mem (fst A) (snd A))

    indices = indexEnv σ oσ (x ∷ []) (below , tt*)

  witnesses : (x : S) → ⟨ x ∈ˢ A ⟩
    → ⟨ ∃[ y ∶ S ] (y ∈ˢ LsetS τ oτ) ⊓
      ((y ∷ x ∷ []) ⊨ φ) ⟩
  witnesses x hx = map₁
    (λ { (y , hy , body) → y , Lset-mono (land x hx) hy , body })
    (pickWitness φ (x ∷ []) (total x hx))
