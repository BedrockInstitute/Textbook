{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FiniteMapPresentation {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; con; var; _∧̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.Coding 𝒮 using ( Entry; KPair; unary; unary-reading )
open import Forcing.ChainCondition 𝒮 using ( Compatible )
import Forcing.OrdinaryOperations
import Forcing.PairProperties
import Forcing.FiniteFunctionOrder
import Compatibility.CodedRelations
import Compatibility.FiniteSyntax
import Compatibility.MapSyntax
import Forcing.PartialMapAlignment
import Compatibility.ChainConditions
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
private module Closure = Compatibility.FiniteSyntax 𝒮 using ( finiteAt; finiteIn; subsetAtˢ )
private module Maps = Compatibility.MapSyntax 𝒮 using ( functional; functionalAt )
private module Chains = Compatibility.ChainConditions 𝒮 using ( compatibleΔ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasPower; hasSeparation )
  private module Agreement = Forcing.PartialMapAlignment.FromZFC 𝒮 model describes using ( cartesian; cartesian-reading; module OnNaturals )
  private module Pairs = Forcing.PairProperties.WithEquality 𝒮 equality-reflects equality-realizes using ( kPair-injective; module WithPairing )
  private module Pairing = Pairs.WithPairing Sets.hasPair using ( ordered; ordered-pair )

  finiteFormula : S → Formula S 1
  finiteFormula X = unary (Closure.finiteAt (suc zero) zero) (X ∷ [])

  finiteSubsets : S → S
  finiteSubsets X = ℩ (Sets.hasSeparation (℩ (Sets.hasPower X)) (finiteFormula X))

  finite-subsets-reading : (X A : S) → (A ∈ˢ finiteSubsets X) ≡ Closure.finiteIn X A
  finite-subsets-reading X A = ℩-spec (Sets.hasSeparation (℩ (Sets.hasPower X)) (finiteFormula X)) A
    ∙ cong₂ _∧̃_ (℩-spec (Sets.hasPower X) A)
      (unary-reading (Closure.finiteAt (suc zero) zero) (X ∷ []) A)
    ∙ Ω♯≡ snd (λ h → fst h , h)

  module OnSets (ω X Y : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    module Native = Forcing.FiniteFunctionOrder.FromZFC.OnSets 𝒮 model describes ω X Y natural using ( carrier; relation; entry-reading; positive )

    product : S
    product = Agreement.cartesian X Y

    functionalFormula : Formula S 1
    functionalFormula = unary (Maps.functionalAt (suc (suc zero)) (suc zero) zero) (Y ∷ X ∷ [])

    carrier : S
    carrier = ℩ (Sets.hasSeparation (finiteSubsets product) functionalFormula)

    carrier-reading : (F : S) → (F ∈ˢ carrier) ≡ (Closure.finiteIn product F ∧̃ Maps.functional X Y F)
    carrier-reading F = ℩-spec (Sets.hasSeparation (finiteSubsets product) functionalFormula) F
      ∙ cong₂ _∧̃_ (finite-subsets-reading product F)
        (unary-reading (Maps.functionalAt (suc (suc zero)) (suc zero) zero) (Y ∷ X ∷ []) F)

    carrier-agreement : carrier ≡ Native.carrier
    carrier-agreement = Agreement.OnNaturals.carrier-agreement ω natural X Y carrier carrier-reading

    private
      orderSchema : Formula S 1
      orderSchema = ∃̇∈ (con carrier) (∃̇∈ (con carrier)
        (Compatibility.CodedRelations.prAtˢ 𝒮 (suc (suc zero)) (suc zero) zero
          ∧̇ Closure.subsetAtˢ zero (suc zero)))

      orderFormula : Formula S 1
      orderFormula = unary orderSchema []

      Ordered : S → Ω♯ (ℓ-suc ℓ)
      Ordered z = ∃̄[ p ∶ S ] (p ∈ˢ carrier) ∧̃ (∃̄[ q ∶ S ]
        (q ∈ˢ carrier) ∧̃ (KPair z p q ∧̃ (q ⊆ˢ p)))

    order : S
    order = ℩ (Sets.hasSeparation (Agreement.cartesian carrier carrier) orderFormula)

    order-reading : (z : S) → (z ∈ˢ order) ≡ Ordered z
    order-reading z = ℩-spec (Sets.hasSeparation (Agreement.cartesian carrier carrier) orderFormula) z
      ∙ cong ((z ∈ˢ Agreement.cartesian carrier carrier) ∧̃_) (unary-reading orderSchema [] z)
      ∙ Ω♯≡ snd (λ h → subst ⟨_⟩♯ (sym (Agreement.cartesian-reading carrier carrier z))
        (map¬¬ (λ { (p , hp , values) → p , hp , map¬¬ (λ { (q , hq , pair , subset) → q , hq , pair }) values }) h) , h)

    abstract
      order-entry-reading : (p q : S) → Entry p q order ≡ ((p ∈ˢ carrier) ∧̃ ((q ∈ˢ carrier) ∧̃ (q ⊆ˢ p)))
      order-entry-reading p q = Ω♯≡
        (rec¬¬ ((p ∈ˢ carrier) ∧̃ ((q ∈ˢ carrier) ∧̃ (q ⊆ˢ p)))
          (λ { (z , hz , pair) → rec¬¬ ((p ∈ˢ carrier) ∧̃ ((q ∈ˢ carrier) ∧̃ (q ⊆ˢ p)))
            (λ { (u , hu , values) → rec¬¬ ((p ∈ˢ carrier) ∧̃ ((q ∈ˢ carrier) ∧̃ (q ⊆ˢ p)))
              (λ { (v , hv , original , subset) →
                let equal = Pairs.kPair-injective z p q u v pair original
                in subst2 (λ a b → ⟨ (a ∈ˢ carrier) ∧̃ ((b ∈ˢ carrier) ∧̃ (b ⊆ˢ a)) ⟩♯)
                  (sym (fst equal)) (sym (snd equal)) (hu , hv , subset) }) values })
            (subst ⟨_⟩♯ (order-reading z) hz) }))
        (λ { (hp , hq , subset) → ∣ Pairing.ordered p q ,
          subst ⟨_⟩♯ (sym (order-reading (Pairing.ordered p q)))
            ∣ p , hp , ∣ q , hq , Pairing.ordered-pair p q , subset ∣¬¬ ∣¬¬ , Pairing.ordered-pair p q ∣¬¬ })

      entry-agreement : (p q : S) → Entry p q order ≡ Entry p q Native.relation
      entry-agreement p q = order-entry-reading p q
        ∙ cong₂ _∧̃_ (cong (p ∈ˢ_) carrier-agreement)
          (cong (_∧̃ (q ⊆ˢ p)) (cong (q ∈ˢ_) carrier-agreement))
        ∙ sym (Native.entry-reading p q)

      compatible-agreement : (p q : S)
        → Chains.compatibleΔ carrier order p q ≡ Compatible Native.carrier Native.relation Native.carrier p q
      compatible-agreement p q = Ω♯≡
        (map¬¬ (λ { (r , hr , first , second) →
          let member = subst (λ C → ⟨ r ∈ˢ C ⟩♯) carrier-agreement hr
          in r , (member , snd (Native.positive r member) , subst ⟨_⟩♯ (entry-agreement r p) first) ,
            (member , snd (Native.positive r member) , subst ⟨_⟩♯ (entry-agreement r q) second) }))
        (map¬¬ (λ { (r , first , second) → r ,
          subst (λ C → ⟨ r ∈ˢ C ⟩♯) (sym carrier-agreement) (fst first) ,
          subst ⟨_⟩♯ (sym (entry-agreement r p)) (snd (snd first)) ,
          subst ⟨_⟩♯ (sym (entry-agreement r q)) (snd (snd second)) }))
