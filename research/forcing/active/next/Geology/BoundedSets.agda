{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.BoundedSets {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.CardinalSyntax 𝒮 using ( SuccessorCardinal )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Geology.PairProperties 𝒮 using ( Bounded; Cover; Approximation )
open import Geology.Relations 𝒮 using ( SubsetAgreement; SuccessorWitnesses; Closed )
open import Geology.SimultaneousCover 𝒮 using ( Regular )
import Geology.SimultaneousCover
import Geology.SmallSets
import Geology.Uniqueness
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

record Base (M δ θ r D : S) : Type (ℓ-suc ℓ) where
  field
    height : ⟨ θ ⊆ˢ M ⟩♯
    closed : Closed M δ
    cover : ⟨ Cover M δ θ ⟩♯
    approximation : ⟨ Approximation M δ θ ⟩♯
    subsets : ⟨ SubsetAgreement M δ r ⟩♯
    witnesses : ⟨ SuccessorWitnesses M δ D ⟩♯

Coded : (S → S → S → Ω♯ (ℓ-suc ℓ)) → S → S → Ω♯ (ℓ-suc ℓ)
Coded Codes M θ = ∀̃[ x ∶ S ] (x ∈ˢ M) ⇒̃ (∃̄[ A ∶ S ] ∃̄[ κ ∶ S ] (A ∈ˢ M) ∧̃ ((κ ∈ˢ θ) ∧̃ (Bounded θ A ∧̃ Codes A κ x)))

Decodes : (S → S → S → Ω♯ (ℓ-suc ℓ)) → S → S → Ω♯ (ℓ-suc ℓ)
Decodes Codes N θ = ∀̃[ A ∶ S ] ∀̃[ κ ∶ S ] ∀̃[ x ∶ S ] (A ∈ˢ N) ⇒̃ ((κ ∈ˢ θ) ⇒̃ (Codes A κ x ⇒̃ (x ∈ˢ N)))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Covers = Geology.SimultaneousCover.FromZFC 𝒮 model describes using ( simultaneous-cover )
  private module Smalls = Geology.SmallSets.FromZFC 𝒮 model describes using ( small-sets )
  private module Bounds = Geology.Uniqueness.FromZFC 𝒮 model describes using ( bounded-agreement )

  bounded-sets : (M N δ θ r D : S) → ⟨ Ordinal θ ⟩♯ → ⟨ D ⊆ˢ θ ⟩♯ → ⟨ SuccessorCardinal D δ ⟩♯
    → Regular δ → Base M δ θ r D → Base N δ θ r D
    → (A : S) → ⟨ Bounded θ A ⟩♯ → ⟨ A ∈ˢ M ⟩♯ → ⟨ A ∈ˢ N ⟩♯
  bounded-sets M N δ θ r D ordinal Dθ successor regular baseM baseN =
    Bounds.bounded-agreement M N δ θ N.approximation
      (Closed.intersections M.closed) (Closed.intersections N.closed) N.height forward backward
    where
    module M = Base baseM
    module N = Base baseN
    forward = Smalls.small-sets M N δ θ r D ordinal Dθ M.height N.height successor
      M.closed N.closed M.subsets N.subsets M.witnesses
      (Covers.simultaneous-cover M N δ θ regular M.height N.height M.cover N.cover
        M.approximation N.approximation (Closed.intersections M.closed) (Closed.intersections N.closed))
    backward = Smalls.small-sets N M δ θ r D ordinal Dθ N.height M.height successor
      N.closed M.closed N.subsets M.subsets N.witnesses
      (Covers.simultaneous-cover N M δ θ regular N.height M.height N.cover M.cover
        N.approximation M.approximation (Closed.intersections N.closed) (Closed.intersections M.closed))

  inclusion : (Codes : S → S → S → Ω♯ (ℓ-suc ℓ)) (M N δ θ r D : S) → ⟨ Ordinal θ ⟩♯ → ⟨ D ⊆ˢ θ ⟩♯
    → ⟨ SuccessorCardinal D δ ⟩♯ → Regular δ → Base M δ θ r D → Base N δ θ r D
    → ⟨ Coded Codes M θ ⟩♯ → ⟨ Decodes Codes N θ ⟩♯ → ⟨ M ⊆ˢ N ⟩♯
  inclusion Codes M N δ θ r D ordinal Dθ successor regular baseM baseN coded decodes x hx =
    rec¬¬ (x ∈ˢ N)
      (λ { (A , rest) → rec¬¬ (x ∈ˢ N)
        (λ { (κ , hA , hκ , bounded , code) → decodes A κ x
          (bounded-sets M N δ θ r D ordinal Dθ successor regular baseM baseN A bounded hA) hκ code })
        rest })
      (coded x hx)
