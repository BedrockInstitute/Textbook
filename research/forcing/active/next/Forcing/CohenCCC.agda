{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenCCC {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; recΩ; module Connectives )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
import Forcing.AxiomSyntax
import Forcing.OrdinaryNaturals
import Forcing.SetFunctions
import Forcing.Cohen
import Forcing.PartialFunctionCCC

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (sheafS : isSheaf ℓ S) (choice : HasChoice) (nr : NullResizing ℓ) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models sheafS using ( omega-natural; omega-successor; omega-zero; zero-set; ω; natural-unique )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models sheafS using ( inclusion )
  private module Cohen = Forcing.Cohen.FromTheory 𝒮 reflect realize models sheafS nr using ( bits; bits-reading; one-bit; zero-bit; module OnCardinal; zero-member )
  private module Partial = Forcing.PartialFunctionCCC.FromTheory 𝒮 reflect realize models sheafS choice nr using ( module OnSets )

  bits-countable : ⟨ CardinalLE Cohen.bits Naturals.ω ⟩♯
  bits-countable = Functions.inclusion Cohen.bits Naturals.ω (λ x hx → recΩ (x ∈ˢ Naturals.ω)
    (λ { (inl same) → subst (λ y → ⟨ y ∈ˢ Naturals.ω ⟩♯) (sym (reflect x Cohen.zero-bit same)) Naturals.omega-zero
       ; (inr same) → subst (λ y → ⟨ y ∈ˢ Naturals.ω ⟩♯) (sym (reflect x Cohen.one-bit same))
         (Naturals.omega-successor Naturals.zero-set Naturals.omega-zero) })
    (subst ⟨_⟩♯ (Cohen.bits-reading x) hx))

  module OnCardinal (κ : S) where

    private module Conditions = Cohen.OnCardinal κ using ( carrier; coordinates; relation )
    private module Maps = Partial.OnSets Naturals.ω Conditions.coordinates Cohen.bits Naturals.omega-natural bits-countable using ( countable-chain-condition )

    countable-chain-condition : ⟨ CountableChainCondition Naturals.ω Conditions.carrier Conditions.relation Conditions.carrier ⟩♯
    countable-chain-condition = Maps.countable-chain-condition

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) sheafS (axioms Forcing.AxiomSyntax.choice) nr public
