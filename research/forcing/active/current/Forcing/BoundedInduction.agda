{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.BoundedInduction {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; _⇒̇_; ⊥̇ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Transitivity 𝒮 using ( Transitive )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations

open hPropView 𝒮 hiding ( Transitive )
module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (models : ModelsZF) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( hasFoundation; separateWithConstants; hasReplacement )

  inductionWithConstants : ∀ {κ} {K : Type κ} (ι : K → S)
    (D : S) → ⟨ Transitive D ⟩ → (φ : Formula K 1)
    → ((t : S) → ⟨ t ∈ˢ D ⟩
      → ((a : S) → ⟨ a ∈ˢ t ⟩ → ⟨ At._⊨_ K ι (a ∷ []) φ ⟩)
      → ⟨ At._⊨_ K ι (t ∷ []) φ ⟩)
    → (t : S) → ⟨ t ∈ˢ D ⟩ → ⟨ At._⊨_ K ι (t ∷ []) φ ⟩
  inductionWithConstants {K = K} ι D trans φ step t ht with lem (At._⊨_ K ι (t ∷ []) φ)
  ... | yes value = value
  ... | no absent = rec₁ ⟨ Sat._⊨_ (t ∷ []) φ ⟩isProp contradiction
    (Sets.hasFoundation counter ∣ t , into-counter t ht (λ body → lift (absent body)) ∣₁)
    where
    module Sat = At K ι using ( _⊨_ )
    supplier = Sets.separateWithConstants ι D (φ ⇒̇ ⊥̇)
    counter = ℩ supplier

    into-counter : (x : S) → ⟨ x ∈ˢ D ⟩ → (⟨ Sat._⊨_ (x ∷ []) φ ⟩ → ⟨ ⊥ {ℓ} ⟩)
      → ⟨ x ∈ˢ counter ⟩
    into-counter x hx negative = subst ⟨_⟩ (sym (℩-spec supplier x)) (hx , negative)

    contradiction : Σ[ y ∶ S ] ⟨ (y ∈ˢ counter)
        ⊓ (∀[ z ∶ S ] (z ∈ˢ counter) ⇒ ((z ∈ˢ y) ⇒ ⊥ {ℓ})) ⟩
      → ⟨ Sat._⊨_ (t ∷ []) φ ⟩
    contradiction (y , hy , minimum) = ⊥*-rec (snd cell (step y (fst cell) predecessors))
      where
      cell = subst ⟨_⟩ (℩-spec supplier y) hy

      predecessors : (z : S) → ⟨ z ∈ˢ y ⟩ → ⟨ Sat._⊨_ (z ∷ []) φ ⟩
      predecessors z hz with lem (Sat._⊨_ (z ∷ []) φ)
      ... | yes value = value
      ... | no negative = ⊥*-rec (minimum z
        (into-counter z (trans y (fst cell) z hz) (λ body → lift (negative body))) hz)

  formula-induction : (D : S) → ⟨ Transitive D ⟩ → (φ : Formula S 1)
    → ((t : S) → ⟨ t ∈ˢ D ⟩
      → ((a : S) → ⟨ a ∈ˢ t ⟩ → ⟨ At._⊨_ S id (a ∷ []) φ ⟩)
      → ⟨ At._⊨_ S id (t ∷ []) φ ⟩)
    → (t : S) → ⟨ t ∈ˢ D ⟩ → ⟨ At._⊨_ S id (t ∷ []) φ ⟩
  formula-induction = inductionWithConstants id

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; axioms )
  open FromTheory equality-reflects
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) lem public
