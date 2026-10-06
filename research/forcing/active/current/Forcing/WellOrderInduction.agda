{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.WellOrderInduction {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; _⇒̇_; ⊥̇ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations

open hPropView 𝒮

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (models : ModelsZF) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( separateWithConstants )

  inductionWithConstants : ∀ {κ} {K : Type κ} (ι : K → S)
    (A W : S) → ⟨ WellOrder A W ⟩ → (φ : Formula K 1)
    → ((t : S) → ⟨ t ∈ˢ A ⟩
      → ((a : S) → ⟨ a ∈ˢ A ⟩ → ⟨ Entry a t W ⟩ → ⟨ At._⊨_ K ι (a ∷ []) φ ⟩)
      → ⟨ At._⊨_ K ι (t ∷ []) φ ⟩)
    → (t : S) → ⟨ t ∈ˢ A ⟩ → ⟨ At._⊨_ K ι (t ∷ []) φ ⟩
  inductionWithConstants {K = K} ι A W order φ step t ht with lem (At._⊨_ K ι (t ∷ []) φ)
  ... | yes value = value
  ... | no absent = rec₁ ⟨ Sat._⊨_ (t ∷ []) φ ⟩isProp contradiction
    (snd (snd (snd order)) counter (subset , ∣ t , into-counter t ht (λ body → lift (absent body)) ∣₁))
    where
    module Sat = At K ι using ( _⊨_ )
    supplier = Sets.separateWithConstants ι A (φ ⇒̇ ⊥̇)
    counter = ℩ supplier

    subset : ⟨ counter ⊆ˢ A ⟩
    subset x hx = fst (subst ⟨_⟩ (℩-spec supplier x) hx)

    into-counter : (x : S) → ⟨ x ∈ˢ A ⟩ → (⟨ Sat._⊨_ (x ∷ []) φ ⟩ → ⟨ ⊥ {ℓ} ⟩)
      → ⟨ x ∈ˢ counter ⟩
    into-counter x hx negative = subst ⟨_⟩ (sym (℩-spec supplier x)) (hx , negative)

    contradiction : Σ[ y ∶ S ] ⟨ (y ∈ˢ counter)
        ⊓ (∀[ z ∶ S ] (z ∈ˢ counter) ⇒ (Entry z y W ⇒ ⊥ {ℓ})) ⟩
      → ⟨ Sat._⊨_ (t ∷ []) φ ⟩
    contradiction (y , hy , minimum) = ⊥*-rec (snd cell (step y (fst cell) predecessors))
      where
      cell = subst ⟨_⟩ (℩-spec supplier y) hy

      predecessors : (z : S) → ⟨ z ∈ˢ A ⟩ → ⟨ Entry z y W ⟩ → ⟨ Sat._⊨_ (z ∷ []) φ ⟩
      predecessors z hz before with lem (Sat._⊨_ (z ∷ []) φ)
      ... | yes value = value
      ... | no negative = ⊥*-rec (minimum z
        (into-counter z hz (λ body → lift (negative body))) before)

  formula-induction : (A W : S) → ⟨ WellOrder A W ⟩ → (φ : Formula S 1)
    → ((t : S) → ⟨ t ∈ˢ A ⟩
      → ((a : S) → ⟨ a ∈ˢ A ⟩ → ⟨ Entry a t W ⟩ → ⟨ At._⊨_ S id (a ∷ []) φ ⟩)
      → ⟨ At._⊨_ S id (t ∷ []) φ ⟩)
    → (t : S) → ⟨ t ∈ˢ A ⟩ → ⟨ At._⊨_ S id (t ∷ []) φ ⟩
  formula-induction = inductionWithConstants id

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; axioms )
  open FromTheory equality-reflects
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) lem public
