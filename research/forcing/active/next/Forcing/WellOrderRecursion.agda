{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.WellOrderRecursion {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; binary; binary-reading )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.RecursionSyntax 𝒮 using ( module WithRelation )
import Forcing.AxiomSyntax
import Forcing.DefinableRecursion
import Forcing.WellOrderInduction

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

private
  predecessorSchema : Formula S 4
  predecessorSchema = (var zero ∈̇ var (suc (suc zero)))
    ∧̇ entryAt zero (suc zero) (suc (suc (suc zero)))

predecessorFormula : S → S → Formula S 2
predecessorFormula D W = binary predecessorSchema (D ∷ W ∷ [])

predecessor-reading : (D W y x : S)
  → WithRelation.Before (predecessorFormula D W) y x ≡ ((y ∈ˢ D) ∧̃ Entry y x W)
predecessor-reading D W y x = binary-reading predecessorSchema (D ∷ W ∷ []) y x

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module OrderInduction = Forcing.WellOrderInduction.FromTheory 𝒮 reflect models sheafS nr using ( formula-induction )

  module On (D W : S) (order : ⟨ WellOrder D W ⟩♯)
    (φ : Formula S 3)
    (operator : WithRelation.Operator (predecessorFormula D W) D φ) where

    private
      ρ = predecessorFormula D W

      bounded : (x : S) → ⟨ x ∈ˢ D ⟩♯ → (y : S) → ⟨ WithRelation.Before ρ y x ⟩♯ → ⟨ y ∈ˢ D ⟩♯
      bounded x hx y hy = fst (subst ⟨_⟩♯ (predecessor-reading D W y x) hy)

      induction : Forcing.DefinableRecursion.Induction 𝒮 D ρ
      induction ψ step = OrderInduction.formula-induction D W order ψ
        (λ x hx ih → step x hx (λ y hy → ih y
          (fst (subst ⟨_⟩♯ (predecessor-reading D W y x) hy))
          (snd (subst ⟨_⟩♯ (predecessor-reading D W y x) hy))))

    open Forcing.DefinableRecursion.FromTheory 𝒮 reflect realize models sheafS D ρ
      bounded induction φ operator public

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) sheafS nr public
