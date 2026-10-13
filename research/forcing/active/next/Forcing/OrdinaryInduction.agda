{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinaryInduction {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
import Forcing.AxiomSyntax
import Forcing.TransitiveHull
import Forcing.BoundedInduction
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( rec¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Hulls = Forcing.TransitiveHull.FromTheory 𝒮 reflect realize models describes using ( hasHulls )
  private module Bounded = Forcing.BoundedInduction.FromTheory 𝒮 reflect models describes using ( inductionWithConstants )
  open Hulls public using ( hasHulls )

  inductionWithConstants : ∀ {κ} {K : Type κ} (ι : K → S) (φ : Formula K 1)
    → ((t : S) → ((a : S) → ⟨ a ∈ˢ t ⟩♯ → ⟨ At._⊨_ K ι (a ∷ []) φ ⟩♯)
      → ⟨ At._⊨_ K ι (t ∷ []) φ ⟩♯)
    → (t : S) → ⟨ At._⊨_ K ι (t ∷ []) φ ⟩♯
  inductionWithConstants {K = K} ι φ step t = rec¬¬ (At._⊨_ K ι (t ∷ []) φ)
    (λ { (H , ht , trans) → Bounded.inductionWithConstants ι H trans φ
      (λ a ha → step a) t ht }) (hasHulls t)

  membership-induction : MembershipInduction
  membership-induction = inductionWithConstants id

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
