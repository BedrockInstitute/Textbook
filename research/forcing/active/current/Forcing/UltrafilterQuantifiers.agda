{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.UltrafilterQuantifiers {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; ¬̇_; ∀̇_; ∃̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Filter )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; isSetPt; Lattice; Complement; CodedComplete; _≤ᴮ_ )
import Forcing.FormulaBooleanClauses
import Forcing.UltrafilterAcceptance
import Forcing.BooleanImplication

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Clauses = Forcing.FormulaBooleanClauses.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )

  module AtAlgebra (lem : LEM ℓ) (B : S) (L : Lattice B)
    (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private module Constructed = Clauses.AtAlgebra lem B L Cm Kc R reading using ( module WithConstants )
    open Forcing.BooleanImplication 𝒮 extensional B L Cm

    module AtUltrafilter (U : S → hProp ℓ) (filter : Filter B R (fst ⊥ᴮ) U)
      (decides : (b : Pt B) → ⟨ U (fst b) ⊔ U (fst (¬ᴮ b)) ⟩) where

      module Acceptance = Forcing.UltrafilterAcceptance.AtAlgebra.AtUltrafilter 𝒮 reflect realize extensional B L Cm R reading U filter decides using ( Accepted; conjunction-reading; disjunction-reading; false-reading; implication-reading; negative-reading; top-accepted; upward )
      open Acceptance using ( Accepted )

      ValidName : Type ℓ
      ValidName = Σ[ t ∶ S ] ⟨ Name B t ⟩

      module WithConstants {κ} (K : Type κ) (ι : K → S)
        (constants : (c : K) → ⟨ Name B (ι c) ⟩) where

        module Logical = Constructed.WithConstants K ι constants using ( bounded-existential-value; bounded-universal-value; conjunction-value; disjunction-value; existential-duality; existential-upper; false-value; implication-value; negative-value; universal-greatest; universal-lower; module Values )
        module Values = Logical.Values using ( value; value-reading; module AtFilter; module Compiled; module Formulas )
        open Values using ( value )
        open Values.Formulas using ( Named )

        Fullness : ∀ {n} → Formula K (suc n) → Vec S n → hProp ℓ
        Fullness φ γ = ∃[ t ∶ S ] Name B t ⊓
          ((value φ (t ∷ γ) ≡ value (∃̇ φ) γ) , isSetPt B (value φ (t ∷ γ)) (value (∃̇ φ) γ))

        private
          push-named : ∀ {n} (γ : Vec S n) → Named γ → (t : S) → ⟨ Name B t ⟩ → Named (t ∷ γ)
          push-named γ named t ht zero = ht
          push-named γ named t ht (suc i) = named i

          double-negative-value : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Named γ
            → value (¬̇ (¬̇ φ)) γ ≡ value φ γ
          double-negative-value φ γ named = Logical.negative-value (¬̇ φ) γ named
            ∙ cong ¬ᴮ_ (Logical.negative-value φ γ named) ∙ ¬ᴮ-invol (value φ γ)

          universal-double-negative : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
            → value (∀̇ (¬̇ (¬̇ φ))) γ ≡ value (∀̇ φ) γ
          universal-double-negative φ γ named = ≤ᴮ-antisym
            {u = value (∀̇ (¬̇ (¬̇ φ))) γ} {v = value (∀̇ φ) γ}
            (Logical.universal-greatest φ γ named (value (∀̇ (¬̇ (¬̇ φ))) γ)
              (λ t ht → subst (λ v → ⟨ value (∀̇ (¬̇ (¬̇ φ))) γ ≤ᴮ v ⟩)
                (double-negative-value φ (t ∷ γ) (push-named γ named t ht))
                (Logical.universal-lower (¬̇ (¬̇ φ)) γ named t ht)))
            (Logical.universal-greatest (¬̇ (¬̇ φ)) γ named (value (∀̇ φ) γ)
              (λ t ht → subst (λ v → ⟨ value (∀̇ φ) γ ≤ᴮ v ⟩)
                (sym (double-negative-value φ (t ∷ γ) (push-named γ named t ht)))
                (Logical.universal-lower φ γ named t ht)))

          counterexample-value : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
            → value (∃̇ (¬̇ φ)) γ ≡ (¬ᴮ value (∀̇ φ) γ)
          counterexample-value φ γ named = Logical.existential-duality (¬̇ φ) γ named
            ∙ cong ¬ᴮ_ (universal-double-negative φ γ named)

        module WithFullness
          (fullness : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ → ⟨ Fullness φ γ ⟩) where

          abstract
            existential-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
              → Accepted (value (∃̇ φ) γ) ≡ (∃[ d ∶ ValidName ] Accepted (value φ (fst d ∷ γ)))
            existential-reading φ γ named = ⇔toPath
              (λ accepted → rec₁ ⟨ ∃[ d ∶ ValidName ] Accepted (value φ (fst d ∷ γ)) ⟩isProp
                (λ { (t , valid , attained) → ∣ (t , valid) ,
                  subst (λ b → ⟨ Accepted b ⟩) (sym attained) accepted ∣₁ }) (fullness φ γ named))
              (rec₁ ⟨ Accepted (value (∃̇ φ) γ) ⟩isProp
                (λ { (d , accepted) → Acceptance.upward (value φ (fst d ∷ γ))
                  (value (∃̇ φ) γ) accepted (Logical.existential-upper φ γ named (fst d) (snd d)) }))

            universal-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
              → Accepted (value (∀̇ φ) γ) ≡ (∀[ d ∶ ValidName ] Accepted (value φ (fst d ∷ γ)))
            universal-reading φ γ named = ⇔toPath
              (λ accepted d → Acceptance.upward (value (∀̇ φ) γ) (value φ (fst d ∷ γ))
                accepted (Logical.universal-lower φ γ named (fst d) (snd d))) backward
              where
              backward : ⟨ ∀[ d ∶ ValidName ] Accepted (value φ (fst d ∷ γ)) ⟩
                → ⟨ Accepted (value (∀̇ φ) γ) ⟩
              backward all = rec₁ ⟨ Accepted (value (∀̇ φ) γ) ⟩isProp
                (λ { (inl accepted) → accepted
                   ; (inr negative) → rec₁ ⟨ Accepted (value (∀̇ φ) γ) ⟩isProp
                     (λ { (d , counterexample) → ⊥*-rec
                       (subst ⟨_⟩ (Acceptance.negative-reading (value φ (fst d ∷ γ)))
                         (subst (λ b → ⟨ Accepted b ⟩)
                           (Logical.negative-value φ (fst d ∷ γ) (push-named γ named (fst d) (snd d)))
                           counterexample) (all d)) })
                     (subst ⟨_⟩ (existential-reading (¬̇ φ) γ named)
                       (subst (λ b → ⟨ Accepted b ⟩) (sym (counterexample-value φ γ named)) negative)) })
                (decides (value (∀̇ φ) γ))
