{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.ChainConditionAlignment {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ChainCondition 𝒮 using ( Compatible; Antichain; PositiveSubset; CountableChainCondition )
import Forcing.CardinalPredicateAlignment
import Compatibility.ChainConditions

open hPropView 𝒮
private module Old = Compatibility.ChainConditions 𝒮 using ( CCC₁ᴵ; CCC₂ᴵ; antichainΔ; compatibleΔ )

module AtPositiveCarrier (B R z : S) (positive : (p : S) → ⟨ p ∈ˢ B ⟩ → ⟨ Positive B z p ⟩) where

  abstract
    compatible-agreement : (p q : S) → Old.compatibleΔ B R p q ≡ Compatible B R z p q
    compatible-agreement p q = ⇔toPath
      (map₁ (λ { (r , hr , first , second) → r ,
        (hr , snd (positive r hr) , first) , (hr , snd (positive r hr) , second) }))
      (map₁ (λ { (r , first , second) → r , fst first , snd (snd first) , snd (snd second) }))

    positive-subset-agreement : (A : S) → (A ⊆ˢ B) ≡ PositiveSubset B z A
    positive-subset-agreement A = ⇔toPath
      (λ subset p hp → positive p (subset p hp)) (λ subset p hp → fst (subset p hp))

    antichain-agreement : (A : S) → ⟨ A ⊆ˢ B ⟩ → Old.antichainΔ B R A ≡ Antichain B R z A
    antichain-agreement A subset = ⇔toPath
      (λ old p hp q hq compatible → old p (subset p hp) hp q (subset q hq) hq
        (subst ⟨_⟩ (sym (compatible-agreement p q)) compatible))
      (λ chain p bp hp q bq hq compatible → chain p hp q hq
        (subst ⟨_⟩ (compatible-agreement p q) compatible))

  module FromZFC (model : OrdinaryZFC) where

    private module Cardinals = Forcing.CardinalPredicateAlignment.FromZFC 𝒮 model using ( cardinal-agreement )

    abstract
      ccc₂-agreement : (ω : S) → Old.CCC₂ᴵ B R ω ≡ CountableChainCondition ω B R z
      ccc₂-agreement ω = ⇔toPath
        (λ old A (subset , chain) → subst ⟨_⟩ (Cardinals.cardinal-agreement A ω)
          (old A ((λ p hp → fst (subset p hp)) ,
            subst ⟨_⟩ (sym (antichain-agreement A (λ p hp → fst (subset p hp)))) chain)))
        (λ ccc A (subset , chain) → subst ⟨_⟩ (sym (Cardinals.cardinal-agreement A ω))
          (ccc A ((λ p hp → positive p (subset p hp)) , subst ⟨_⟩ (antichain-agreement A subset) chain)))

      ccc₁-consequence : (ω : S) → ⟨ CountableChainCondition ω B R z ⟩ → ⟨ Old.CCC₁ᴵ B R ω ⟩
      ccc₁-consequence ω ccc A (subset , maximal) =
        subst ⟨_⟩ (sym (ccc₂-agreement ω)) ccc A (subset , fst maximal)
