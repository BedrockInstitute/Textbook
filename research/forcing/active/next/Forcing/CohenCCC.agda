{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenCCC {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
import Forcing.AxiomSyntax
import Forcing.OrdinaryNaturals
import Forcing.SetFunctions
import Forcing.Cohen
import Forcing.PartialFunctionCCC
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( rec¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( omega-natural; omega-successor; omega-zero; zero-set; ω; natural-unique )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( inclusion )
  private module Cohen = Forcing.Cohen.FromTheory 𝒮 reflect realize models describes using ( bits; bits-reading; one-bit; zero-bit; module OnCardinal; zero-member )
  private module Partial = Forcing.PartialFunctionCCC.FromTheory 𝒮 reflect realize models describes choice using ( module OnSets )

  bits-countable : ⟨ CardinalLE Cohen.bits Naturals.ω ⟩♯
  bits-countable = Functions.inclusion Cohen.bits Naturals.ω (λ x hx → rec¬¬ (x ∈ˢ Naturals.ω)
    (λ { (inl same) → subst (λ y → ⟨ y ∈ˢ Naturals.ω ⟩♯) (sym (reflect x Cohen.zero-bit same)) Naturals.omega-zero
       ; (inr same) → subst (λ y → ⟨ y ∈ˢ Naturals.ω ⟩♯) (sym (reflect x Cohen.one-bit same))
         (Naturals.omega-successor Naturals.zero-set Naturals.omega-zero) })
    (subst ⟨_⟩♯ (Cohen.bits-reading x) hx))

  module OnCardinal (κ : S) where

    private module Conditions = Cohen.OnCardinal κ using ( carrier; coordinates; relation )
    private module Maps = Partial.OnSets Naturals.ω Conditions.coordinates Cohen.bits Naturals.omega-natural bits-countable using ( countable-chain-condition )

    countable-chain-condition : ⟨ CountableChainCondition Naturals.ω Conditions.carrier Conditions.relation Conditions.carrier ⟩♯
    countable-chain-condition = Maps.countable-chain-condition

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
