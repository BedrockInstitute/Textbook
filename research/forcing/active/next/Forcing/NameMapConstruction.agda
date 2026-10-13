{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NameMapConstruction {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; unary; unary-reading; binary )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.Names 𝒮 using ( Name; SupportEntry )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.NameMapSyntax 𝒮
import Forcing.NameMapRecursion
import Forcing.Products
import Forcing.NameWeights
import Forcing.GraphOperations
import Forcing.EntryInduction
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.AxiomSyntax
open import Forcing.Extraction 𝒮 using ( DefinableDescription; describe )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (induction : MembershipInduction)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (collect : HasCollection) (describes : DefinableDescription) where

  private module Recursion = Forcing.NameMapRecursion.WithInduction 𝒮 reflect realize extensional induction using ( member-in; member-out; member-reading; unique; module WithOperations )
  private module Graphs = Recursion.WithOperations pairing separate unite using ( adjoin; union-good )
  private module Induction = Forcing.EntryInduction.WithInduction 𝒮 induction using ( entry-induction )
  private module Sets = Forcing.NameWeights.WithOperations 𝒮 reflect realize separate unite using ( children; children-reading; entry-range; range; range-reading; union )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 reflect realize pairing separate unite using ( union-entry-in )
  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize pairing separate unite power using ( cartesian; cartesian-reading )
  open Recursion public using ( unique; member-out; member-in; member-reading )
  open Operations using ( union-entry-in )

  private
    graphFormula : S → Formula S 1
    graphFormula K = unary (graphAt (suc zero) zero) (K ∷ [])

    graphFormula-reading : (K F : S) → ((F ∷ []) ⊨ graphFormula K) ≡ Graph K F
    graphFormula-reading K F = Ω♯≡ (λ h → h) (λ h → h)

    graphsSchema : Formula S 3
    graphsSchema = graphAt (suc (suc zero)) zero
      ∧̇ ∃̇ (entryAt (suc (suc zero)) zero (suc zero))

    graphsFormula : S → Formula S 2
    graphsFormula K = binary graphsSchema (K ∷ [])

    graphs-reading : (K F x : S)
      → ((F ∷ x ∷ []) ⊨ graphsFormula K) ≡ (Graph K F ∧̃ (∃̄[ t ∶ S ] Entry x t F))
    graphs-reading K F x = Ω♯≡ (λ h → h) (λ h → h)

    weightedFormula : S → S → S → Formula S 1
    weightedFormula K F x = unary
      (weightedAt (suc (suc (suc zero))) (suc (suc zero)) (suc zero) zero) (x ∷ F ∷ K ∷ [])

    weightedFormula-reading : (K F x p : S)
      → ((p ∷ []) ⊨ weightedFormula K F x) ≡ Weighted K F x p
    weightedFormula-reading K F x p = unary-reading
      (weightedAt (suc (suc (suc zero))) (suc (suc zero)) (suc zero) zero) (x ∷ F ∷ K ∷ []) p

  stepName : S → S → S → S
  stepName K F x = ℩ (separate (Products.cartesian (Sets.range F) (Sets.range K)) (weightedFormula K F x))

  abstract
    step-name-reading : (K F x p : S) → (p ∈ˢ stepName K F x) ≡ Weighted K F x p
    step-name-reading K F x p = ℩-spec supplier p
      ∙ cong ((p ∈ˢ pool) ∧̃_) (weightedFormula-reading K F x p)
      ∙ Ω♯≡ snd (λ h → bounded h , h)
      where
      pool : S
      pool = Products.cartesian (Sets.range F) (Sets.range K)

      supplier : isContr (SetOf (λ p → (p ∈ˢ pool) ∧̃ ((p ∷ []) ⊨ weightedFormula K F x)))
      supplier = separate pool (weightedFormula K F x)

      bounded : ⟨ Weighted K F x p ⟩♯ → ⟨ p ∈ˢ pool ⟩♯
      bounded = rec¬¬ (p ∈ˢ pool) (λ { (a , labels) → rec¬¬ (p ∈ˢ pool)
        (λ { (b , hab , outputs) → rec¬¬ (p ∈ˢ pool)
          (λ { (s , has , coefficients) → subst ⟨_⟩♯
            (sym (Products.cartesian-reading (Sets.range F) (Sets.range K) p))
            ∣ s , Sets.entry-range F a s has , map¬¬
              (λ { (c , hbc , pair) → c , Sets.entry-range K b c hbc , pair }) coefficients ∣¬¬ }) outputs }) labels })

  private
    existsSchema : Formula S 2
    existsSchema = ∃̇ (mappedAt (suc (suc zero)) (suc zero) zero)

    existsFormula : S → Formula S 1
    existsFormula K = unary existsSchema (K ∷ [])

    exists-reading : (K x : S) → ((x ∷ []) ⊨ existsFormula K) ≡ (∃̄[ t ∶ S ] Mapped K x t)
    exists-reading K x = unary-reading existsSchema (K ∷ []) x

  abstract
    exists : (K x : S) → ⟨ ∃̄[ t ∶ S ] Mapped K x t ⟩♯
    exists K x = subst ⟨_⟩♯ (exists-reading K x)
      (Induction.entry-induction (existsFormula K)
        (λ y ih → subst ⟨_⟩♯ (sym (exists-reading K y))
          (step y (λ a b hab → subst ⟨_⟩♯ (exists-reading K a) (ih a b hab)))) x)
      where
      step : (x : S) → ((a b : S) → ⟨ Entry a b x ⟩♯ → ⟨ ∃̄[ t ∶ S ] Mapped K a t ⟩♯)
        → ⟨ ∃̄[ t ∶ S ] Mapped K x t ⟩♯
      step x ih = rec¬¬ (∃̄[ t ∶ S ] Mapped K x t) assembled
        (collect (Sets.children x) (graphsFormula K) total)
        where
        total : (a : S) → ⟨ a ∈ˢ Sets.children x ⟩♯ → ⟨ ∃̄[ F ∶ S ] ((F ∷ a ∷ []) ⊨ graphsFormula K) ⟩♯
        total a ha = rec¬¬ (∃̄[ F ∶ S ] ((F ∷ a ∷ []) ⊨ graphsFormula K))
          (λ { (b , hab) → rec¬¬ (∃̄[ F ∶ S ] ((F ∷ a ∷ []) ⊨ graphsFormula K))
            (λ { (t , mapped) → map¬¬ (λ { (F , good , entry) → F ,
              subst ⟨_⟩♯ (sym (graphs-reading K F a)) (good , ∣ t , entry ∣¬¬) }) mapped }) (ih a b hab) })
          (subst ⟨_⟩♯ (Sets.children-reading x a) ha)

        assembled : Σ[ D ∶ S ] ((a : S) → ⟨ a ∈ˢ Sets.children x ⟩♯
          → ⟨ ∃̄[ F ∶ S ] (F ∈ˢ D) ∧̃ ((F ∷ a ∷ []) ⊨ graphsFormula K) ⟩♯)
          → ⟨ ∃̄[ t ∶ S ] Mapped K x t ⟩♯
        assembled (D , collected) = ∣ t , Graphs.adjoin K F x t good (domain , description) ∣¬¬
          where
          C F t : S
          C = ℩ (separate D (graphFormula K))
          F = Sets.union C
          t = stepName K F x

          goodC : (G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ Graph K G ⟩♯
          goodC G hG = subst ⟨_⟩♯ (graphFormula-reading K G)
            (snd (subst ⟨_⟩♯ (℩-spec (separate D (graphFormula K)) G) hG))

          good : ⟨ Graph K F ⟩♯
          good = Graphs.union-good K C goodC

          domain : (a b : S) → ⟨ Entry a b x ⟩♯ → ⟨ ∃̄[ s ∶ S ] Entry a s F ⟩♯
          domain a b hab = rec¬¬ (∃̄[ s ∶ S ] Entry a s F)
            (λ { (G , hG , body) → let decoded = subst ⟨_⟩♯ (graphs-reading K G a) body
              in map¬¬ (λ { (s , entry) → s , union-entry-in C a s
                ∣ G , subst ⟨_⟩♯ (sym (℩-spec (separate D (graphFormula K)) G))
                  (hG , subst ⟨_⟩♯ (sym (graphFormula-reading K G)) (fst decoded)) , entry ∣¬¬ }) (snd decoded) })
            (collected a (subst ⟨_⟩♯ (sym (Sets.children-reading x a)) ∣ b , hab ∣¬¬))

          description : (p : S) → ⟨ ((p ∈ˢ t) ⇒̃ Weighted K F x p) ∧̃ (Weighted K F x p ⇒̃ (p ∈ˢ t)) ⟩♯
          description p = subst ⟨_⟩♯ (step-name-reading K F x p) , subst ⟨_⟩♯ (sym (step-name-reading K F x p))

    name : (K B x t : S) → ((b c : S) → ⟨ Entry b c K ⟩♯ → ⟨ c ∈ˢ B ⟩♯)
      → ⟨ Mapped K x t ⟩♯ → ⟨ Name B t ⟩♯
    name K B x t bound = rec¬¬ (Name B t) (λ { (F , good , root) →
      ∣ Sets.range F , Sets.entry-range F x t root ,
        (λ s hs p hp → rec¬¬ (SupportEntry B (Sets.range F) p)
          (λ { (y , entry) → rec¬¬ (SupportEntry B (Sets.range F) p)
            (λ { (a , labels) → rec¬¬ (SupportEntry B (Sets.range F) p)
              (λ { (b , hab , outputs) → rec¬¬ (SupportEntry B (Sets.range F) p)
                (λ { (c , hac , coefficients) → ∣ c , map¬¬
                  (λ { (d , hbd , pair) → d , pair , Sets.entry-range F a c hac , bound b d hbd }) coefficients ∣¬¬ }) outputs }) labels })
            (fst (snd (snd good y s entry) p) hp) }) (subst ⟨_⟩♯ (Sets.range-reading F s) hs)) ∣¬¬ })

  opaque
    result : (K x : S) → Σ[ t ∶ S ] ⟨ Mapped K x t ⟩♯
    result K x = describe describes (unary (mappedAt (suc (suc zero)) (suc zero) zero) (x ∷ K ∷ []))
      (unique K x) (exists K x)

  transform : S → S → S
  transform K x = fst (result K x)

  transform-reading : (K x : S) → ⟨ Mapped K x (transform K x) ⟩♯
  transform-reading K x = snd (result K x)

  transform-name : (K B x : S) → ((b c : S) → ⟨ Entry b c K ⟩♯ → ⟨ c ∈ˢ B ⟩♯)
    → ⟨ Name B (transform K x) ⟩♯
  transform-name K B x bound = name K B x (transform K x) bound (transform-reading K x)

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromTheory 𝒮 reflect realize models describes using ( membership-induction )
  open WithOperations reflect realize Sets.extensional Induction.membership-induction
    Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Sets.hasCollection describes public

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
