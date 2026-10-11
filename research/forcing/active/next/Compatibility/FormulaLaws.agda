{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Compatibility.FormulaLaws {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ))
  (extensional : {a b : ZFStructure.S 𝒮}
    → ((x : ZFStructure.S 𝒮) → ZFStructure._∈ˢ_ 𝒮 x a ≡ ZFStructure._∈ˢ_ 𝒮 x b) → a ≡ b) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; _≤ᴮ_ )
import Forcing.BooleanImplication

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (IsName : S → Ω♯⁺ ℓ) where

  open Forcing.BooleanImplication 𝒮 extensional B L Cm using ( _⊓ᴮ_; _⊔ᴮ_; _⇒̃ᴮ_; ⊥ᴮ )

  Name : Type (ℓ-suc ℓ)
  Name = Σ[ n ∶ S ] ⟨ IsName n ⟩♯

  Src : ℕ → Type ℓ
  Src k = Formula (⊥* {ℓ}) k

  Env : ℕ → Type (ℓ-suc ℓ)
  Env k = Vec Name k

  module AtValues (eqᴬ memᴬ : S → S → Pt B) (value : ∀ {k} → Src k → Env k → Pt B) where

    record InterpLaws : Type (ℓ-suc ℓ) where
      field
        law-∈ : ∀ {k} (i j : Fin k) (ν : Env k)
              → value (var i ∈̇ var j) ν
              ≡ memᴬ (fst (lookup i ν)) (fst (lookup j ν))
        law-≐ : ∀ {k} (i j : Fin k) (ν : Env k)
              → value (var i ≐ var j) ν
              ≡ eqᴬ (fst (lookup i ν)) (fst (lookup j ν))
        law-∧ : ∀ {k} (φ ψ : Src k) (ν : Env k)
              → value (φ ∧̇ ψ) ν ≡ (value φ ν ⊓ᴮ value ψ ν)
        law-∨ : ∀ {k} (φ ψ : Src k) (ν : Env k)
              → value (φ ∨̇ ψ) ν ≡ (value φ ν ⊔ᴮ value ψ ν)
        law-⇒ : ∀ {k} (φ ψ : Src k) (ν : Env k)
              → value (φ ⇒̇ ψ) ν ≡ (value φ ν ⇒̃ᴮ value ψ ν)
        law-⊥ : ∀ {k} (ν : Env k) → value {k} ⊥̇ ν ≡ ⊥ᴮ
        law-∃-ub   : ∀ {k} (φ : Src (suc k)) (ν : Env k) (σ : Name)
                   → ⟨ value φ (σ ∷ ν) ≤ᴮ value (∃̇ φ) ν ⟩♯
        law-∃-lub  : ∀ {k} (φ : Src (suc k)) (ν : Env k) (c : Pt B)
                   → ((σ : Name) → ⟨ value φ (σ ∷ ν) ≤ᴮ c ⟩♯)
                   → ⟨ value (∃̇ φ) ν ≤ᴮ c ⟩♯
        law-∀-lb   : ∀ {k} (φ : Src (suc k)) (ν : Env k) (σ : Name)
                   → ⟨ value (∀̇ φ) ν ≤ᴮ value φ (σ ∷ ν) ⟩♯
        law-∀-glb  : ∀ {k} (φ : Src (suc k)) (ν : Env k) (c : Pt B)
                   → ((σ : Name) → ⟨ c ≤ᴮ value φ (σ ∷ ν) ⟩♯)
                   → ⟨ c ≤ᴮ value (∀̇ φ) ν ⟩♯
        law-∃∈-ub  : ∀ {k} (i : Fin k) (φ : Src (suc k)) (ν : Env k) (σ : Name)
                   → ⟨ (memᴬ (fst σ) (fst (lookup i ν)) ⊓ᴮ value φ (σ ∷ ν))
                       ≤ᴮ value (∃̇∈ (var i) φ) ν ⟩♯
        law-∃∈-lub : ∀ {k} (i : Fin k) (φ : Src (suc k)) (ν : Env k) (c : Pt B)
                   → ((σ : Name)
                      → ⟨ (memᴬ (fst σ) (fst (lookup i ν)) ⊓ᴮ value φ (σ ∷ ν))
                          ≤ᴮ c ⟩♯)
                   → ⟨ value (∃̇∈ (var i) φ) ν ≤ᴮ c ⟩♯
        law-∀∈-lb  : ∀ {k} (i : Fin k) (φ : Src (suc k)) (ν : Env k) (σ : Name)
                   → ⟨ value (∀̇∈ (var i) φ) ν
                       ≤ᴮ (memᴬ (fst σ) (fst (lookup i ν)) ⇒̃ᴮ value φ (σ ∷ ν)) ⟩♯
        law-∀∈-glb : ∀ {k} (i : Fin k) (φ : Src (suc k)) (ν : Env k) (c : Pt B)
                   → ((σ : Name) → ⟨ c ≤ᴮ (memᴬ (fst σ) (fst (lookup i ν))
                                            ⇒̃ᴮ value φ (σ ∷ ν)) ⟩♯)
                   → ⟨ c ≤ᴮ value (∀̇∈ (var i) φ) ν ⟩♯
