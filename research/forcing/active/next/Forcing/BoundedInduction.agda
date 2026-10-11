{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.BoundedInduction {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; ∣_∣♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; _⇒̇_; ⊥̇ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Transitivity 𝒮 using ( Transitive )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations

open import Forcing.ClassicalSheaf using ( byCases♯ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (models : ModelsZF) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models sheafS using ( hasFoundation; separateWithConstants; hasReplacement )

  inductionWithConstants : ∀ {κ} {K : Type κ} (ι : K → S)
    (D : S) → ⟨ Transitive D ⟩♯ → (φ : Formula K 1)
    → ((t : S) → ⟨ t ∈ˢ D ⟩♯
      → ((a : S) → ⟨ a ∈ˢ t ⟩♯ → ⟨ At._⊨_ K ι (a ∷ []) φ ⟩♯)
      → ⟨ At._⊨_ K ι (t ∷ []) φ ⟩♯)
    → (t : S) → ⟨ t ∈ˢ D ⟩♯ → ⟨ At._⊨_ K ι (t ∷ []) φ ⟩♯
  inductionWithConstants {K = K} ι D trans φ step t ht = byCases♯ nr (At._⊨_ K ι (t ∷ []) φ) (At._⊨_ K ι (t ∷ []) φ) (λ value → value)
    λ absent → recΩ (Sat._⊨_ (t ∷ []) φ) contradiction
    (Sets.hasFoundation counter ∣ t , into-counter t ht absent ∣♯)
    where
    module Sat = At K ι using ( _⊨_ )
    supplier = Sets.separateWithConstants ι D (φ ⇒̇ ⊥̇)
    counter = ℩ supplier

    into-counter : (x : S) → ⟨ x ∈ˢ D ⟩♯ → (⟨ Sat._⊨_ (x ∷ []) φ ⟩♯ → ⟨ ⊥̃ ⟩♯)
      → ⟨ x ∈ˢ counter ⟩♯
    into-counter x hx negative = subst ⟨_⟩♯ (sym (℩-spec supplier x)) (hx , negative)

    contradiction : Σ[ y ∶ S ] ⟨ (y ∈ˢ counter)
        ∧̃ (∀̃[ z ∶ S ] (z ∈ˢ counter) ⇒̃ ((z ∈ˢ y) ⇒̃ ⊥̃)) ⟩♯
      → ⟨ Sat._⊨_ (t ∷ []) φ ⟩♯
    contradiction (y , hy , minimum) = ⊥*-rec (snd cell (step y (fst cell) predecessors))
      where
      cell = subst ⟨_⟩♯ (℩-spec supplier y) hy

      predecessors : (z : S) → ⟨ z ∈ˢ y ⟩♯ → ⟨ Sat._⊨_ (z ∷ []) φ ⟩♯
      predecessors z hz = byCases♯ nr (Sat._⊨_ (z ∷ []) φ) (Sat._⊨_ (z ∷ []) φ) (λ value → value)
        λ negative → ⊥*-rec (minimum z
        (into-counter z (trans y (fst cell) z hz) negative) hz)

  formula-induction : (D : S) → ⟨ Transitive D ⟩♯ → (φ : Formula S 1)
    → ((t : S) → ⟨ t ∈ˢ D ⟩♯
      → ((a : S) → ⟨ a ∈ˢ t ⟩♯ → ⟨ At._⊨_ S id (a ∷ []) φ ⟩♯)
      → ⟨ At._⊨_ S id (t ∷ []) φ ⟩♯)
    → (t : S) → ⟨ t ∈ˢ D ⟩♯ → ⟨ At._⊨_ S id (t ∷ []) φ ⟩♯
  formula-induction = inductionWithConstants id

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  open OrdinaryZFC model using ( equality-reflects; axioms )
  open FromTheory equality-reflects
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) sheafS nr public
