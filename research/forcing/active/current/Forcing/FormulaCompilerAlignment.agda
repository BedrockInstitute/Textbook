{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaCompilerAlignment {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; var )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; instantiate; instantiate-reading; Fits )
open import Forcing.Names 𝒮 using () renaming ( Name to NativeName )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
import Forcing.FormulaBoolean
import Forcing.FormulaLawAlignment
import Compatibility.CompilerInterface

open hPropView 𝒮
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (complete : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private module Values = Forcing.FormulaBoolean.FromZFC.AtAlgebra.WithConstants 𝒮 model lem B L Cm complete R reading (⊥* {ℓ}) ⊥*-rec (λ c → ⊥*-rec c) using ( value-only; value-total; valueFormula )
    private module Clauses = Forcing.FormulaLawAlignment.FromZFC.AtAlgebra 𝒮 model lem B L Cm complete R reading using ( module AtNames; module Atomic )
    module Atomic = Clauses.Atomic using ( equality; membership )

    module AtNames (IsName : S → hProp ℓ) (names-agree : (n : S) → IsName n ≡ NativeName B n) where

      module Interface = Compatibility.CompilerInterface.AtNames 𝒮 B IsName using ( Env; Interp; Src; codes )
      module Laws = Clauses.AtNames IsName names-agree using ( codes; laws; value; module Interface )
      open Interface using ( Src; Env; codes; Interp )

      private
        parameters : ∀ {n} → Fin (suc n) → Term S (suc (suc n))
        parameters zero = var zero
        parameters (suc i) = var (suc (suc i))

        fits : ∀ {n} (ν : Env n) (b : S)
          → Fits parameters (b ∷ B ∷ codes ν) (b ∷ codes ν)
        fits ν b zero = refl
        fits ν b (suc i) = refl

        codes-agree : ∀ {n} (ν : Env n) → codes ν ≡ Laws.codes ν
        codes-agree [] = refl
        codes-agree (σ ∷ ν) = cong (fst σ ∷_) (codes-agree ν)

        graph : ∀ {n} → Src n → Formula S (suc (suc n))
        graph φ = instantiate parameters (Values.valueFormula φ)

        graph-reading : ∀ {n} (φ : Src n) (ν : Env n) (b : S)
          → ((b ∷ B ∷ codes ν) ⊨ graph φ) ≡ (b ≈ˢ fst (Laws.value φ ν))
        graph-reading φ ν b = instantiate-reading parameters (Values.valueFormula φ)
          (b ∷ B ∷ codes ν) (b ∷ codes ν) (fits ν b)
          ∙ cong (λ γ → (b ∷ γ) ⊨ Values.valueFormula φ) (codes-agree ν)
          ∙ ⇔toPath
            (λ found → OrdinaryZFC.equality-realizes model b (fst (Laws.value φ ν))
              (Values.value-only φ (Laws.codes ν) b found))
            (λ equal → subst (λ v → ⟨ (v ∷ Laws.codes ν) ⊨ Values.valueFormula φ ⟩)
              (sym (OrdinaryZFC.equality-reflects model b (fst (Laws.value φ ν)) equal))
              (Values.value-total φ (Laws.codes ν)))

      interp : ∀ {n} (φ : Src n) → Interp φ
      interp φ = record { val = Laws.value φ; code = graph φ; reading = graph-reading φ }

      value : ∀ {k} → Src k → Env k → Pt B
      value φ = Interp.val (interp φ)

      codeOf : ∀ {k} → Src k → Formula S (suc (suc k))
      codeOf φ = Interp.code (interp φ)

      describes : ∀ {k} (φ : Src k) (ν : Env k) (b : S)
                → ((b ∷ B ∷ codes ν) ⊨ codeOf φ) ≡ (b ≈ˢ fst (value φ ν))
      describes φ = Interp.reading (interp φ)

      laws : Laws.Interface.AtValues.InterpLaws Atomic.equality Atomic.membership value
      laws = Laws.laws
