{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaSemanticUniqueness {ℓ} (𝒮 : ZFStructureₕ ℓ)
  (extensional : {a b : ZFStructure.S 𝒮}
    → ((x : ZFStructure.S 𝒮) → ZFStructure._∈ˢ_ 𝒮 x a ≡ ZFStructure._∈ˢ_ 𝒮 x b) → a ≡ b) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; _≤ᴮ_ )
import Forcing.BooleanImplication
import Compatibility.FormulaLaws

open hPropView 𝒮

module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (IsName : S → hProp ℓ) where

  open Compatibility.FormulaLaws.AtAlgebra 𝒮 extensional B L Cm IsName
  open Forcing.BooleanImplication 𝒮 extensional B L Cm using ( _⊓ᴮ_; _⊔ᴮ_; _⇒ᴮ_; ≤ᴮ-antisym )

  private
    sup-unique : {I : Type ℓ} (f g : I → Pt B) (u v : Pt B)
      → ((i : I) → ⟨ f i ≤ᴮ u ⟩)
      → ((c : Pt B) → ((i : I) → ⟨ f i ≤ᴮ c ⟩) → ⟨ u ≤ᴮ c ⟩)
      → ((i : I) → ⟨ g i ≤ᴮ v ⟩)
      → ((c : Pt B) → ((i : I) → ⟨ g i ≤ᴮ c ⟩) → ⟨ v ≤ᴮ c ⟩)
      → ((i : I) → f i ≡ g i) → u ≡ v
    sup-unique f g u v fu fl gv gl agree = ≤ᴮ-antisym
      (fl v (λ i → subst (λ z → ⟨ z ≤ᴮ v ⟩) (sym (agree i)) (gv i)))
      (gl u (λ i → subst (λ z → ⟨ z ≤ᴮ u ⟩) (agree i) (fu i)))

    inf-unique : {I : Type ℓ} (f g : I → Pt B) (u v : Pt B)
      → ((i : I) → ⟨ u ≤ᴮ f i ⟩)
      → ((c : Pt B) → ((i : I) → ⟨ c ≤ᴮ f i ⟩) → ⟨ c ≤ᴮ u ⟩)
      → ((i : I) → ⟨ v ≤ᴮ g i ⟩)
      → ((c : Pt B) → ((i : I) → ⟨ c ≤ᴮ g i ⟩) → ⟨ c ≤ᴮ v ⟩)
      → ((i : I) → f i ≡ g i) → u ≡ v
    inf-unique f g u v fu fl gv gl agree = ≤ᴮ-antisym
      (gl u (λ i → subst (λ z → ⟨ u ≤ᴮ z ⟩) (agree i) (fu i)))
      (fl v (λ i → subst (λ z → ⟨ v ≤ᴮ z ⟩) (sym (agree i)) (gv i)))

  module Compared (eqOld memOld eqNew memNew : S → S → Pt B)
    (old new : ∀ {k} → Src k → Env k → Pt B)
    (oldLaws : AtValues.InterpLaws eqOld memOld old)
    (newLaws : AtValues.InterpLaws eqNew memNew new)
    (equalities : (σ τ : Name) → eqOld (fst σ) (fst τ) ≡ eqNew (fst σ) (fst τ))
    (memberships : (σ τ : Name) → memOld (fst σ) (fst τ) ≡ memNew (fst σ) (fst τ)) where

    private module Old = AtValues.InterpLaws oldLaws using ( law-⇒; law-∀-glb; law-∀-lb; law-∀∈-glb; law-∀∈-lb; law-∃-lub; law-∃-ub; law-∃∈-lub; law-∃∈-ub; law-∈; law-∧; law-∨; law-≐; law-⊥ )
    private module New = AtValues.InterpLaws newLaws using ( law-⇒; law-∀-glb; law-∀-lb; law-∀∈-glb; law-∀∈-lb; law-∃-lub; law-∃-ub; law-∃∈-lub; law-∃∈-ub; law-∈; law-∧; law-∨; law-≐; law-⊥ )

    agreement : ∀ {k} (φ : Src k) (ν : Env k) → old φ ν ≡ new φ ν
    agreement (con () ∈̇ u) ν
    agreement (var i ∈̇ con ()) ν
    agreement (var i ∈̇ var j) ν = Old.law-∈ i j ν ∙ memberships (lookup i ν) (lookup j ν) ∙ sym (New.law-∈ i j ν)
    agreement (con () ≐ u) ν
    agreement (var i ≐ con ()) ν
    agreement (var i ≐ var j) ν = Old.law-≐ i j ν ∙ equalities (lookup i ν) (lookup j ν) ∙ sym (New.law-≐ i j ν)
    agreement (φ ∧̇ ψ) ν = Old.law-∧ φ ψ ν ∙ cong₂ _⊓ᴮ_ (agreement φ ν) (agreement ψ ν) ∙ sym (New.law-∧ φ ψ ν)
    agreement (φ ∨̇ ψ) ν = Old.law-∨ φ ψ ν ∙ cong₂ _⊔ᴮ_ (agreement φ ν) (agreement ψ ν) ∙ sym (New.law-∨ φ ψ ν)
    agreement (φ ⇒̇ ψ) ν = Old.law-⇒ φ ψ ν ∙ cong₂ _⇒ᴮ_ (agreement φ ν) (agreement ψ ν) ∙ sym (New.law-⇒ φ ψ ν)
    agreement ⊥̇ ν = Old.law-⊥ ν ∙ sym (New.law-⊥ ν)
    agreement (∃̇ φ) ν = sup-unique (λ σ → old φ (σ ∷ ν)) (λ σ → new φ (σ ∷ ν)) (old (∃̇ φ) ν) (new (∃̇ φ) ν)
      (Old.law-∃-ub φ ν) (Old.law-∃-lub φ ν) (New.law-∃-ub φ ν) (New.law-∃-lub φ ν) (λ σ → agreement φ (σ ∷ ν))
    agreement (∀̇ φ) ν = inf-unique (λ σ → old φ (σ ∷ ν)) (λ σ → new φ (σ ∷ ν)) (old (∀̇ φ) ν) (new (∀̇ φ) ν)
      (Old.law-∀-lb φ ν) (Old.law-∀-glb φ ν) (New.law-∀-lb φ ν) (New.law-∀-glb φ ν) (λ σ → agreement φ (σ ∷ ν))
    agreement (∀̇∈ (con ()) φ) ν
    agreement (∀̇∈ (var i) φ) ν = inf-unique
      (λ σ → memOld (fst σ) (fst (lookup i ν)) ⇒ᴮ old φ (σ ∷ ν))
      (λ σ → memNew (fst σ) (fst (lookup i ν)) ⇒ᴮ new φ (σ ∷ ν))
      (old (∀̇∈ (var i) φ) ν) (new (∀̇∈ (var i) φ) ν)
      (Old.law-∀∈-lb i φ ν) (Old.law-∀∈-glb i φ ν) (New.law-∀∈-lb i φ ν) (New.law-∀∈-glb i φ ν)
      (λ σ → cong₂ _⇒ᴮ_ (memberships σ (lookup i ν)) (agreement φ (σ ∷ ν)))
    agreement (∃̇∈ (con ()) φ) ν
    agreement (∃̇∈ (var i) φ) ν = sup-unique
      (λ σ → memOld (fst σ) (fst (lookup i ν)) ⊓ᴮ old φ (σ ∷ ν))
      (λ σ → memNew (fst σ) (fst (lookup i ν)) ⊓ᴮ new φ (σ ∷ ν))
      (old (∃̇∈ (var i) φ) ν) (new (∃̇∈ (var i) φ) ν)
      (Old.law-∃∈-ub i φ ν) (Old.law-∃∈-lub i φ ν) (New.law-∃∈-ub i φ ν) (New.law-∃∈-lub i φ ν)
      (λ σ → cong₂ _⊓ᴮ_ (memberships σ (lookup i ν)) (agreement φ (σ ∷ ν)))
