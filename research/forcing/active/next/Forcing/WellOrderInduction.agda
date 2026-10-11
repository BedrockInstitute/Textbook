{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.WellOrderInduction {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; ∣_∣♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; _⇒̇_; ⊥̇ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations

open import Forcing.ClassicalSheaf using ( byCases♯ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (models : ModelsZF) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models sheafS using ( separateWithConstants )

  inductionWithConstants : ∀ {κ} {K : Type κ} (ι : K → S)
    (A W : S) → ⟨ WellOrder A W ⟩♯ → (φ : Formula K 1)
    → ((t : S) → ⟨ t ∈ˢ A ⟩♯
      → ((a : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ Entry a t W ⟩♯ → ⟨ At._⊨_ K ι (a ∷ []) φ ⟩♯)
      → ⟨ At._⊨_ K ι (t ∷ []) φ ⟩♯)
    → (t : S) → ⟨ t ∈ˢ A ⟩♯ → ⟨ At._⊨_ K ι (t ∷ []) φ ⟩♯
  inductionWithConstants {K = K} ι A W order φ step t ht = byCases♯ nr (At._⊨_ K ι (t ∷ []) φ) (At._⊨_ K ι (t ∷ []) φ) (λ value → value)
    λ absent → recΩ (Sat._⊨_ (t ∷ []) φ) contradiction
    (snd (snd (snd order)) counter (subset , ∣ t , into-counter t ht absent ∣♯))
    where
    module Sat = At K ι using ( _⊨_ )
    supplier = Sets.separateWithConstants ι A (φ ⇒̇ ⊥̇)
    counter = ℩ supplier

    subset : ⟨ counter ⊆ˢ A ⟩♯
    subset x hx = fst (subst ⟨_⟩♯ (℩-spec supplier x) hx)

    into-counter : (x : S) → ⟨ x ∈ˢ A ⟩♯ → (⟨ Sat._⊨_ (x ∷ []) φ ⟩♯ → ⟨ ⊥̃ ⟩♯)
      → ⟨ x ∈ˢ counter ⟩♯
    into-counter x hx negative = subst ⟨_⟩♯ (sym (℩-spec supplier x)) (hx , negative)

    contradiction : Σ[ y ∶ S ] ⟨ (y ∈ˢ counter)
        ∧̃ (∀̃[ z ∶ S ] (z ∈ˢ counter) ⇒̃ (Entry z y W ⇒̃ ⊥̃)) ⟩♯
      → ⟨ Sat._⊨_ (t ∷ []) φ ⟩♯
    contradiction (y , hy , minimum) = ⊥*-rec (snd cell (step y (fst cell) predecessors))
      where
      cell = subst ⟨_⟩♯ (℩-spec supplier y) hy

      predecessors : (z : S) → ⟨ z ∈ˢ A ⟩♯ → ⟨ Entry z y W ⟩♯ → ⟨ Sat._⊨_ (z ∷ []) φ ⟩♯
      predecessors z hz before = byCases♯ nr (Sat._⊨_ (z ∷ []) φ) (Sat._⊨_ (z ∷ []) φ) (λ value → value)
        λ negative → ⊥*-rec (minimum z
        (into-counter z hz negative) before)

  formula-induction : (A W : S) → ⟨ WellOrder A W ⟩♯ → (φ : Formula S 1)
    → ((t : S) → ⟨ t ∈ˢ A ⟩♯
      → ((a : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ Entry a t W ⟩♯ → ⟨ At._⊨_ S id (a ∷ []) φ ⟩♯)
      → ⟨ At._⊨_ S id (t ∷ []) φ ⟩♯)
    → (t : S) → ⟨ t ∈ˢ A ⟩♯ → ⟨ At._⊨_ S id (t ∷ []) φ ⟩♯
  formula-induction = inductionWithConstants id

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  open OrdinaryZFC model using ( equality-reflects; axioms )
  open FromTheory equality-reflects
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) sheafS nr public
