{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.HartogsProductObstructions {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
import Forcing.SetFunctions
import Forcing.OrdinaryHartogs
import Forcing.ProductBounds
import Forcing.CountableBounds
import Forcing.FirstHartogsProducts
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; rec¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( compose )
  private module Numbers = Forcing.OrdinaryHartogs.FromZFC 𝒮 model describes using ( not-injection )
  private module Products = Forcing.ProductBounds.FromZFC 𝒮 model describes using ( cartesian )
  private module Countable = Forcing.CountableBounds.FromZFC 𝒮 model describes using ( module OnNaturals )
  private module First = Forcing.FirstHartogsProducts.FromZFC 𝒮 model describes using ( module OnNaturals )
  open Products public using ( cartesian )

  compose-bound : (A D E : S) → ⟨ CardinalLE A D ⟩♯ → ⟨ CardinalLE D E ⟩♯ → ⟨ CardinalLE A E ⟩♯
  compose-bound A D E left right = rec¬¬ (CardinalLE A E)
    (λ { (F , first) → rec¬¬ (CardinalLE A E)
      (λ { (G , second) → Functions.compose A D E F G first second }) right }) left

  compressed-exclusion : (H A D : S) → ⟨ Hartogs H A ⟩♯ → ⟨ CardinalLE D A ⟩♯
    → ⟨ CardinalLE H D ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
  compressed-exclusion H A D hartogs compression bound = Numbers.not-injection H A hartogs
    (compose-bound H D A bound compression)

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    private module CountableProducts = Countable.OnNaturals ω natural using ( omega-square-bound )

    first-hartogs-exclusion : (H : S) → ⟨ Hartogs H ω ⟩♯
      → ⟨ CardinalLE H (cartesian ω ω) ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
    first-hartogs-exclusion H hartogs = compressed-exclusion H ω (cartesian ω ω)
      hartogs CountableProducts.omega-square-bound

    second-hartogs-exclusion : (H J : S) → ⟨ Hartogs H ω ⟩♯ → ⟨ Hartogs J H ⟩♯
      → ⟨ CardinalLE J (cartesian H ω) ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
    second-hartogs-exclusion H J first second = compressed-exclusion J H (cartesian H ω)
      second (First.OnNaturals.OnHartogs.mixed-bound ω natural H first)
