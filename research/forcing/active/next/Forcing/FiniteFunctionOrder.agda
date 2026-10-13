{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FiniteFunctionOrder {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.PartialFunctions 𝒮 using ( FiniteFunction; Agree )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Positive; GlobalDense; Generic )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.PartialFunctions
import Forcing.SubsetOrder
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Covered : S → S → Ω♯ (ℓ-suc ℓ)
Covered x F = ∃̄[ y ∶ S ] Entry x y F

private
  coveredSchema : Formula S 2
  coveredSchema = ∃̇ (entryAt (suc (suc zero)) zero (suc zero))

coveredFormula : S → Formula S 1
coveredFormula x = unary coveredSchema (x ∷ [])

covered-reading : (x F : S) → ((F ∷ []) ⊨ coveredFormula x) ≡ Covered x F
covered-reading x F = unary-reading coveredSchema (x ∷ []) F

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( hasSeparation )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( zero-empty; zero-set; natural-unique )
  private module Functions = Forcing.PartialFunctions.FromTheory 𝒮 reflect realize models describes using ( module OnSets )
  private module Orders = Forcing.SubsetOrder.FromTheory 𝒮 reflect realize models describes using ( module OnSet )

  module OnSets (ω X Y : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    module Maps = Functions.OnSets ω X Y natural using ( carrier; carrier-reading; empty-function; module Insert; module Merge )
    private module Order = Orders.OnSet Maps.carrier using ( entry-reading; order; positive; relation )

    carrier : S
    carrier = Maps.carrier

    relation : S
    relation = Order.relation

    carrier-reading : (p : S) → (p ∈ˢ carrier) ≡ FiniteFunction ω X Y p
    carrier-reading = Maps.carrier-reading

    entry-reading : (p q : S) → Entry p q relation ≡
      ((p ∈ˢ carrier) ∧̃ ((q ∈ˢ carrier) ∧̃ (q ⊆ˢ p)))
    entry-reading = Order.entry-reading

    order : ConditionOrder carrier relation carrier
    order = Order.order

    positive : (p : S) → ⟨ p ∈ˢ carrier ⟩♯ → ⟨ Positive carrier carrier p ⟩♯
    positive = Order.positive

    base : S
    base = Naturals.zero-set

    base-member : ⟨ base ∈ˢ carrier ⟩♯
    base-member = subst ⟨_⟩♯ (sym (carrier-reading base)) (Maps.empty-function base Naturals.zero-empty)

    base-positive : ⟨ Positive carrier carrier base ⟩♯
    base-positive = positive base base-member

    greatest : (p : S) → ⟨ p ∈ˢ carrier ⟩♯ → ⟨ Entry p base relation ⟩♯
    greatest p hp = subst ⟨_⟩♯ (sym (entry-reading p base)) (hp , base-member ,
      λ x hx → ⊥*-rec (Naturals.zero-empty x hx))

    entry-monotone : (q p x y : S) → ⟨ Entry q p relation ⟩♯ → ⟨ Entry x y p ⟩♯ → ⟨ Entry x y q ⟩♯
    entry-monotone q p x y below = map¬¬ (λ { (a , ha , pair) → a ,
      snd (snd (subst ⟨_⟩♯ (entry-reading q p) below)) a ha , pair })

    common-value : (r p q x y t : S) → ⟨ r ∈ˢ carrier ⟩♯
      → ⟨ Entry r p relation ⟩♯ → ⟨ Entry r q relation ⟩♯
      → ⟨ Entry x y p ⟩♯ → ⟨ Entry x t q ⟩♯ → ⟨ y ≈ˢ t ⟩♯
    common-value r p q x y t hr first second hy ht = snd (fst (subst ⟨_⟩♯ (carrier-reading r) hr))
      x y t (entry-monotone r p x y first hy , entry-monotone r q x t second ht)

    common-extension : (p q : S) → ⟨ p ∈ˢ carrier ⟩♯ → ⟨ q ∈ˢ carrier ⟩♯ → ⟨ Agree p q ⟩♯
      → ⟨ ∃̄[ r ∶ S ] Below carrier relation carrier r p ∧̃ Below carrier relation carrier r q ⟩♯
    common-extension p q hp hq agreeing = ∣ Joined.graph ,
      (Joined.member , snd (positive Joined.graph Joined.member) ,
        subst ⟨_⟩♯ (sym (entry-reading Joined.graph p)) (Joined.member , hp , Joined.extends-left)) ,
      (Joined.member , snd (positive Joined.graph Joined.member) ,
        subst ⟨_⟩♯ (sym (entry-reading Joined.graph q)) (Joined.member , hq , Joined.extends-right)) ∣¬¬
      where
      module Joined = Maps.Merge p q (subst ⟨_⟩♯ (carrier-reading p) hp) (subst ⟨_⟩♯ (carrier-reading q) hq) agreeing using ( extends-left; extends-right; graph; member )

    coordinate-set : S → S
    coordinate-set x = ℩ (Sets.hasSeparation carrier (coveredFormula x))

    coordinate-set-reading : (x p : S) → (p ∈ˢ coordinate-set x) ≡ ((p ∈ˢ carrier) ∧̃ Covered x p)
    coordinate-set-reading x p = ℩-spec (Sets.hasSeparation carrier (coveredFormula x)) p
      ∙ cong ((p ∈ˢ carrier) ∧̃_) (covered-reading x p)

    coordinate-dense : (x y : S) → ⟨ x ∈ˢ X ⟩♯ → ⟨ y ∈ˢ Y ⟩♯
      → ⟨ GlobalDense carrier relation carrier (coordinate-set x) ⟩♯
    coordinate-dense x y hx hy p hp = byCases (Covered x p) target
      (λ covered → ∣ p , (fst hp , snd hp , ConditionOrder.reflexive order p (fst hp)) ,
        subst ⟨_⟩♯ (sym (coordinate-set-reading x p)) (fst hp , covered) ∣¬¬)
      λ missing → extend (λ t entry → missing ∣ t , entry ∣¬¬)
      where
      target = ∃̄[ q ∶ S ] Below carrier relation carrier q p ∧̃ (q ∈ˢ coordinate-set x)

      extend : ((t : S) → ⟨ Entry x t p ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) → ⟨ target ⟩♯
      extend fresh = ∣ Inserted.graph ,
        (Inserted.member , snd (positive Inserted.graph Inserted.member) ,
          subst ⟨_⟩♯ (sym (entry-reading Inserted.graph p)) (Inserted.member , fst hp , Inserted.extends)) ,
        subst ⟨_⟩♯ (sym (coordinate-set-reading x Inserted.graph))
          (Inserted.member , ∣ y , Inserted.inserted ∣¬¬) ∣¬¬
        where
        module Inserted = Maps.Insert p x y (subst ⟨_⟩♯ (carrier-reading p) (fst hp)) hx hy fresh using ( extends; graph; inserted; member )

    module AtGeneric (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic carrier relation carrier U) where

      coordinate-value : (x y : S) → ⟨ x ∈ˢ X ⟩♯ → ⟨ y ∈ˢ Y ⟩♯
        → ⟨ ∃̄[ p ∶ S ] U p ∧̃ Covered x p ⟩♯
      coordinate-value x y hx hy = map¬¬ (λ { (p , hp , hd) → p , hp ,
        snd (subst ⟨_⟩♯ (coordinate-set-reading x p) hd) })
        (Generic.meets generic (coordinate-set x) (coordinate-dense x y hx hy))

      unique-value : (p q x y t : S) → ⟨ U p ⟩♯ → ⟨ U q ⟩♯
        → ⟨ Entry x y p ⟩♯ → ⟨ Entry x t q ⟩♯ → ⟨ y ≈ˢ t ⟩♯
      unique-value p q x y t hp hq first second = rec¬¬ (y ≈ˢ t)
        (λ { (r , hr , rp , rq) → common-value r p q x y t (fst (Generic.proper generic r hr))
          (snd (snd rp)) (snd (snd rq)) first second })
        (Generic.directed generic p q hp hq)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
