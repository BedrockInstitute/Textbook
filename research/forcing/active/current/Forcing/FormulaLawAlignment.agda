{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaLawAlignment {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import FOL.Syntax using ( var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using () renaming ( Name to NativeName )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete; _≤ᴮ_ )
import Forcing.OrdinaryOperations
import Forcing.FormulaBooleanClauses
import Forcing.BooleanImplication
import Compatibility.FormulaLaws

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional )
  private module FormulaValues = Forcing.FormulaBooleanClauses.FromZFC 𝒮 model using ( module AtAlgebra )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (complete : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private module Clauses = FormulaValues.AtAlgebra lem B L Cm complete R reading using ( module Atomic; module WithConstants )
    module Atomic = Clauses.Atomic using ( equality; membership )
    private module Native = Clauses.WithConstants (⊥* {ℓ}) ⊥*-rec (λ c → ⊥*-rec c) using ( bounded-existential-value; bounded-universal-value; conjunction-value; disjunction-value; equality-value; existential-least; existential-upper; false-value; implication-value; membership-value; universal-greatest; universal-lower; module Values )
    open Forcing.BooleanImplication 𝒮 Sets.extensional B L Cm using ( _⊓ᴮ_; _⇒ᴮ_ )

    module AtNames (IsName : S → hProp ℓ) (names-agree : (n : S) → IsName n ≡ NativeName B n) where

      module Interface = Compatibility.FormulaLaws.AtAlgebra 𝒮 Sets.extensional B L Cm IsName using ( Env; Name; Src; module AtValues )
      open Interface using ( Name; Src; Env )

      codes : ∀ {n} → Env n → Vec S n
      codes [] = []
      codes (σ ∷ ν) = fst σ ∷ codes ν

      codes-lookup : ∀ {n} (i : Fin n) (ν : Env n) → lookup i (codes ν) ≡ fst (lookup i ν)
      codes-lookup zero (σ ∷ ν) = refl
      codes-lookup (suc i) (σ ∷ ν) = codes-lookup i ν

      codes-named : ∀ {n} (ν : Env n) (i : Fin n) → ⟨ NativeName B (lookup i (codes ν)) ⟩
      codes-named ν i = subst (λ x → ⟨ NativeName B x ⟩) (sym (codes-lookup i ν))
        (subst ⟨_⟩ (names-agree (fst (lookup i ν))) (snd (lookup i ν)))

      name-valid : (σ : Name) → ⟨ NativeName B (fst σ) ⟩
      name-valid σ = subst ⟨_⟩ (names-agree (fst σ)) (snd σ)

      as-name : (x : S) → ⟨ NativeName B x ⟩ → Name
      as-name x hx = x , subst ⟨_⟩ (sym (names-agree x)) hx

      value : ∀ {n} → Src n → Env n → Pt B
      value φ ν = Native.Values.value φ (codes ν)

      private
        universal-row : ∀ {n} (i : Fin n) (φ : Src (suc n)) (ν : Env n) (σ : Name)
          → Native.Values.value ((var zero ∈̇ var (suc i)) ⇒̇ φ) (fst σ ∷ codes ν)
          ≡ (Atomic.membership (fst σ) (fst (lookup i ν)) ⇒ᴮ value φ (σ ∷ ν))
        universal-row i φ ν σ = Native.implication-value (var zero ∈̇ var (suc i)) φ (codes (σ ∷ ν)) (codes-named (σ ∷ ν))
          ∙ cong (_⇒ᴮ value φ (σ ∷ ν))
            (Native.membership-value (var zero) (var (suc i)) (codes (σ ∷ ν)) (codes-named (σ ∷ ν))
              ∙ cong (Atomic.membership (fst σ)) (codes-lookup i ν))

        existential-row : ∀ {n} (i : Fin n) (φ : Src (suc n)) (ν : Env n) (σ : Name)
          → Native.Values.value ((var zero ∈̇ var (suc i)) ∧̇ φ) (fst σ ∷ codes ν)
          ≡ (Atomic.membership (fst σ) (fst (lookup i ν)) ⊓ᴮ value φ (σ ∷ ν))
        existential-row i φ ν σ = Native.conjunction-value (var zero ∈̇ var (suc i)) φ (codes (σ ∷ ν)) (codes-named (σ ∷ ν))
          ∙ cong (_⊓ᴮ value φ (σ ∷ ν))
            (Native.membership-value (var zero) (var (suc i)) (codes (σ ∷ ν)) (codes-named (σ ∷ ν))
              ∙ cong (Atomic.membership (fst σ)) (codes-lookup i ν))

      laws : Interface.AtValues.InterpLaws Atomic.equality Atomic.membership value
      laws = record
        { law-∈ = λ i j ν → Native.membership-value (var i) (var j) (codes ν) (codes-named ν)
            ∙ cong₂ Atomic.membership (codes-lookup i ν) (codes-lookup j ν)
        ; law-≐ = λ i j ν → Native.equality-value (var i) (var j) (codes ν) (codes-named ν)
            ∙ cong₂ Atomic.equality (codes-lookup i ν) (codes-lookup j ν)
        ; law-∧ = λ φ ψ ν → Native.conjunction-value φ ψ (codes ν) (codes-named ν)
        ; law-∨ = λ φ ψ ν → Native.disjunction-value φ ψ (codes ν) (codes-named ν)
        ; law-⇒ = λ φ ψ ν → Native.implication-value φ ψ (codes ν) (codes-named ν)
        ; law-⊥ = λ ν → Native.false-value (codes ν) (codes-named ν)
        ; law-∃-ub = λ φ ν σ → Native.existential-upper φ (codes ν) (codes-named ν) (fst σ) (name-valid σ)
        ; law-∃-lub = λ φ ν c bound → Native.existential-least φ (codes ν) (codes-named ν) c (λ x hx → bound (as-name x hx))
        ; law-∀-lb = λ φ ν σ → Native.universal-lower φ (codes ν) (codes-named ν) (fst σ) (name-valid σ)
        ; law-∀-glb = λ φ ν c bound → Native.universal-greatest φ (codes ν) (codes-named ν) c (λ x hx → bound (as-name x hx))
        ; law-∃∈-ub = λ i φ ν σ → subst (λ v → ⟨ v ≤ᴮ value (∃̇∈ (var i) φ) ν ⟩) (existential-row i φ ν σ)
            (subst (λ w → ⟨ Native.Values.value ((var zero ∈̇ var (suc i)) ∧̇ φ) (fst σ ∷ codes ν) ≤ᴮ w ⟩)
              (sym (Native.bounded-existential-value (var i) φ (codes ν)))
              (Native.existential-upper ((var zero ∈̇ var (suc i)) ∧̇ φ) (codes ν) (codes-named ν) (fst σ) (name-valid σ)))
        ; law-∃∈-lub = λ i φ ν c bound → subst (λ w → ⟨ w ≤ᴮ c ⟩)
            (sym (Native.bounded-existential-value (var i) φ (codes ν)))
            (Native.existential-least ((var zero ∈̇ var (suc i)) ∧̇ φ) (codes ν) (codes-named ν) c
              (λ x hx → subst (λ v → ⟨ v ≤ᴮ c ⟩) (sym (existential-row i φ ν (as-name x hx))) (bound (as-name x hx))))
        ; law-∀∈-lb = λ i φ ν σ → subst (λ v → ⟨ value (∀̇∈ (var i) φ) ν ≤ᴮ v ⟩) (universal-row i φ ν σ)
            (subst (λ w → ⟨ w ≤ᴮ Native.Values.value ((var zero ∈̇ var (suc i)) ⇒̇ φ) (fst σ ∷ codes ν) ⟩)
              (sym (Native.bounded-universal-value (var i) φ (codes ν)))
              (Native.universal-lower ((var zero ∈̇ var (suc i)) ⇒̇ φ) (codes ν) (codes-named ν) (fst σ) (name-valid σ)))
        ; law-∀∈-glb = λ i φ ν c bound → subst (λ w → ⟨ c ≤ᴮ w ⟩)
            (sym (Native.bounded-universal-value (var i) φ (codes ν)))
            (Native.universal-greatest ((var zero ∈̇ var (suc i)) ⇒̇ φ) (codes ν) (codes-named ν) c
              (λ x hx → subst (λ v → ⟨ c ≤ᴮ v ⟩) (sym (universal-row i φ ν (as-name x hx))) (bound (as-name x hx))))
        }
