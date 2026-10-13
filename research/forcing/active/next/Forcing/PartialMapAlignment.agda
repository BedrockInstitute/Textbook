{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.PartialMapAlignment {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.FunctionSyntax 𝒮 using ( Relation; Functional )
open import Forcing.PartialFunctions 𝒮 using ( PartialFunction; FiniteFunction; Agree )
open import Forcing.FiniteSets 𝒮 using ( Finite )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
import Forcing.OrdinaryOperations
import Forcing.Products
import Forcing.SetFunctions
import Forcing.PartialFunctions
import Compatibility.CodedRelations
import Compatibility.FiniteSyntax
import Compatibility.MapSyntax
import Forcing.FinitePredicateAlignment
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
private module Coded = Compatibility.CodedRelations 𝒮 using ( isKPairΔ; refinesΔ )
private module Old = Compatibility.MapSyntax 𝒮 using ( agrees; domainPred; functional )
private module Closure = Compatibility.FiniteSyntax 𝒮 using ( finiteIn )

entry-agreement : (F x y : S) → Coded.refinesΔ F x y ≡ Entry x y F
entry-agreement F x y = refl

pair-agreement : (p x y : S) → Coded.isKPairΔ p x y ≡ KPair p x y
pair-agreement p x y = refl

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Products = Forcing.Products.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( cartesian; cartesian-reading )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( entry-bounds )
  private module Partial = Forcing.PartialFunctions.FromZFC 𝒮 model describes using ( module OnSets )
  private module Finite = Forcing.FinitePredicateAlignment.FromZFC 𝒮 model describes using ( module OnNaturals )

  open Products public using ( cartesian; cartesian-reading )

  abstract
    relation-agreement : (X Y F : S) → (F ⊆ˢ cartesian X Y) ≡ Relation X Y F
    relation-agreement X Y F = Ω♯≡
      (λ subset p hp → rec¬¬ (∃̄[ x ∶ S ] ∃̄[ y ∶ S ] (x ∈ˢ X) ∧̃ ((y ∈ˢ Y) ∧̃ KPair p x y))
        (λ { (x , hx , values) → ∣ x , map¬¬ (λ { (y , hy , pair) → y , hx , hy , pair }) values ∣¬¬ })
        (subst ⟨_⟩♯ (cartesian-reading X Y p) (subset p hp)))
      (λ relation p hp → subst ⟨_⟩♯ (sym (cartesian-reading X Y p))
        (rec¬¬ (Forcing.Products.Product 𝒮 X Y p)
          (λ { (x , values) → rec¬¬ (Forcing.Products.Product 𝒮 X Y p)
            (λ { (y , hx , hy , pair) → ∣ x , hx , ∣ y , hy , pair ∣¬¬ ∣¬¬ }) values }) (relation p hp)))

    functional-agreement : (X Y F : S) → ⟨ Relation X Y F ⟩♯ → Old.functional X Y F ≡ Functional F
    functional-agreement X Y F relation = Ω♯≡
      (λ old x y z (first , second) → old x
        (fst (Functions.entry-bounds X Y F x y relation first)) y
        (snd (Functions.entry-bounds X Y F x y relation first)) z
        (snd (Functions.entry-bounds X Y F x z relation second)) (first , second))
      (λ function x hx y hy z hz entries → function x y z entries)

    agreement-agreement : (X Y F G : S) → ⟨ Relation X Y F ⟩♯ → ⟨ Relation X Y G ⟩♯
      → Old.agrees X Y F G ≡ Agree F G
    agreement-agreement X Y F G relationF relationG = Ω♯≡
      (λ old x y z first second → old x
        (fst (Functions.entry-bounds X Y F x y relationF first)) y
        (snd (Functions.entry-bounds X Y F x y relationF first)) z
        (snd (Functions.entry-bounds X Y G x z relationG second)) (first , second))
      (λ agreeing x hx y hy z hz entries → agreeing x y z (fst entries) (snd entries))

    domain-agreement : (X Y F x : S) → ⟨ Relation X Y F ⟩♯
      → Old.domainPred Y F x ≡ (∃̄[ y ∶ S ] Entry x y F)
    domain-agreement X Y F x relation = Ω♯≡
      (map¬¬ (λ { (y , hy , entry) → y , entry }))
      (map¬¬ (λ { (y , entry) → y , snd (Functions.entry-bounds X Y F x y relation entry) , entry }))

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    abstract
      finite-map-agreement : (X Y F : S)
        → (Closure.finiteIn (cartesian X Y) F ∧̃ Old.functional X Y F) ≡ FiniteFunction ω X Y F
      finite-map-agreement X Y F = Ω♯≡
        (λ { (closed , function) →
          let read = Finite.OnNaturals.closure-to-native ω natural (cartesian X Y) F closed
              relation = subst ⟨_⟩♯ (relation-agreement X Y F) (fst read)
          in (relation , subst ⟨_⟩♯ (functional-agreement X Y F relation) function) , snd read })
        (λ { ((relation , function) , finite) →
          Finite.OnNaturals.native-to-closure ω natural (cartesian X Y) F
            (subst ⟨_⟩♯ (sym (relation-agreement X Y F)) relation) finite ,
          subst ⟨_⟩♯ (sym (functional-agreement X Y F relation)) function })

      carrier-agreement : (X Y H : S)
        → ((F : S) → (F ∈ˢ H) ≡ (Closure.finiteIn (cartesian X Y) F ∧̃ Old.functional X Y F))
        → H ≡ Partial.OnSets.carrier ω X Y natural
      carrier-agreement X Y H reading = Sets.extensional (λ F → reading F
        ∙ finite-map-agreement X Y F ∙ sym (Partial.OnSets.carrier-reading ω X Y natural F))
