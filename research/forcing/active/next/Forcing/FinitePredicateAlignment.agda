{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FinitePredicateAlignment {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _⇒̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( unary; unary-reading )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.FiniteSets 𝒮 using ( Finite; finiteAt )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryFinite
import Forcing.FiniteInduction
import Compatibility.FiniteSyntax
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
private module Old = Compatibility.FiniteSyntax 𝒮 using ( adjoinPred; closedPred; finiteIn; subsetAtˢ )

private
  closureSchema : Formula S 3
  closureSchema = Old.subsetAtˢ zero (suc zero) ⇒̇ (var zero ∈̇ var (suc (suc zero)))

  closureFormula : S → S → Formula S 1
  closureFormula X F = unary closureSchema (X ∷ F ∷ [])

  closure-reading : (X F A : S) → ((A ∷ []) ⊨ closureFormula X F) ≡ ((A ⊆ˢ X) ⇒̃ (A ∈ˢ F))
  closure-reading X F A = unary-reading closureSchema (X ∷ F ∷ []) A

  finiteFormula : S → Formula S 1
  finiteFormula ω = unary (finiteAt (suc zero) zero) (ω ∷ [])

  finite-reading : (ω A : S) → ((A ∷ []) ⊨ finiteFormula ω) ≡ Finite ω A
  finite-reading ω A = unary-reading (finiteAt (suc zero) zero) (ω ∷ []) A

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPower; hasSeparation )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( zero-empty; zero-set )
  private module FiniteSets = Forcing.OrdinaryFinite.FromZFC 𝒮 model describes using ( insert; insert-reading; module OnNaturals )
  private module Induction = Forcing.FiniteInduction.FromZFC 𝒮 model describes using ( module OnNaturals )

  abstract
    insert-adjoin : (A x : S) → ⟨ Old.adjoinPred (FiniteSets.insert A x) A x ⟩♯
    insert-adjoin A x =
      subst ⟨_⟩♯ (sym (FiniteSets.insert-reading A x x)) ∣ inr (equality-realizes x x refl) ∣¬¬ ,
      (λ z hz → subst ⟨_⟩♯ (sym (FiniteSets.insert-reading A x z)) ∣ inl hz ∣¬¬) ,
      λ z hz → subst ⟨_⟩♯ (FiniteSets.insert-reading A x z) hz

    adjoin-unique : (B A x : S) → ⟨ Old.adjoinPred B A x ⟩♯ → B ≡ FiniteSets.insert A x
    adjoin-unique B A x law = Sets.extensional (λ z → Ω♯≡
      (λ hz → subst ⟨_⟩♯ (sym (FiniteSets.insert-reading A x z)) (snd (snd law) z hz))
      (λ hz → rec¬¬ (z ∈ˢ B)
        (λ { (inl ha) → fst (snd law) z ha
           ; (inr same) → subst (λ t → ⟨ t ∈ˢ B ⟩♯) (sym (equality-reflects z x same)) (fst law) })
        (subst ⟨_⟩♯ (FiniteSets.insert-reading A x z) hz)))

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    private module Finite = FiniteSets.OnNaturals ω natural using ( finite-empty; finite-insert )
    private module Induct = Induction.OnNaturals ω natural using ( formula-induction )

    abstract
      native-to-closure : (X A : S) → ⟨ A ⊆ˢ X ⟩♯ → ⟨ Finite ω A ⟩♯ → ⟨ Old.finiteIn X A ⟩♯
      native-to-closure X A subset finite = subset , λ F closed →
        subst ⟨_⟩♯ (closure-reading X F A) (Induct.formula-induction (closureFormula X F)
          (subst ⟨_⟩♯ (sym (closure-reading X F Naturals.zero-set))
            (λ _ → fst closed Naturals.zero-set Naturals.zero-empty))
          (λ a x finite previous → subst ⟨_⟩♯ (sym (closure-reading X F (FiniteSets.insert a x)))
            (λ included → snd closed a
              (subst ⟨_⟩♯ (closure-reading X F a) previous
                (λ z hz → included z (fst (snd (insert-adjoin a x)) z hz)))
              x (included x (fst (insert-adjoin a x))) (FiniteSets.insert a x) (insert-adjoin a x)))
          A finite) subset

    finiteSubsets : S → S
    finiteSubsets X = ℩ (Sets.hasSeparation (℩ (Sets.hasPower X)) (finiteFormula ω))

    finite-subsets-reading : (X A : S) → (A ∈ˢ finiteSubsets X) ≡ ((A ⊆ˢ X) ∧̃ Finite ω A)
    finite-subsets-reading X A = ℩-spec (Sets.hasSeparation (℩ (Sets.hasPower X)) (finiteFormula ω)) A
      ∙ cong₂ _∧̃_ (℩-spec (Sets.hasPower X) A) (finite-reading ω A)

    abstract
      finite-subsets-closed : (X : S) → ⟨ Old.closedPred (finiteSubsets X) X ⟩♯
      finite-subsets-closed X =
        (λ E empty → subst ⟨_⟩♯ (sym (finite-subsets-reading X E))
          ((λ z hz → ⊥*-rec (empty z hz)) , Finite.finite-empty E empty)) ,
        λ A member x hx B adjoin →
          let read = subst ⟨_⟩♯ (finite-subsets-reading X A) member
          in subst ⟨_⟩♯ (sym (finite-subsets-reading X B))
            ((λ z hz → rec¬¬ (z ∈ˢ X)
              (λ { (inl ha) → fst read z ha
                 ; (inr equal) → subst (λ t → ⟨ t ∈ˢ X ⟩♯) (sym (equality-reflects z x equal)) hx })
              (snd (snd adjoin) z hz)) ,
            subst (λ T → ⟨ Finite ω T ⟩♯) (sym (adjoin-unique B A x adjoin))
              (Finite.finite-insert A x (snd read)))

      closure-to-native : (X A : S) → ⟨ Old.finiteIn X A ⟩♯ → ⟨ (A ⊆ˢ X) ∧̃ Finite ω A ⟩♯
      closure-to-native X A finite = subst ⟨_⟩♯ (finite-subsets-reading X A)
        (snd finite (finiteSubsets X) (finite-subsets-closed X))

      finite-agreement : (X A : S) → Old.finiteIn X A ≡ ((A ⊆ˢ X) ∧̃ Finite ω A)
      finite-agreement X A = Ω♯≡ (closure-to-native X A)
        (λ { (subset , finite) → native-to-closure X A subset finite })
