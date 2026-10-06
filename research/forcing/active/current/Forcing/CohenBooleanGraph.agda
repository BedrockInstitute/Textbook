{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenBooleanGraph {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; binary; binary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( MemForce )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.CohenBooleanRows 𝒮 using ( rowFormula; Row; row-reading )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.PairProperties
import Forcing.ConditionOrder
import Forcing.Cohen
import Forcing.CohenBooleanRows

open hPropView 𝒮
open At S id using ( _⊨_ )

graphFormula : S → Formula S 2
graphFormula o = binary (entryAt (suc zero) (suc (suc zero)) zero) (o ∷ [])

graph-reading : (o p a : S) → ((p ∷ a ∷ []) ⊨ graphFormula o) ≡ Entry a o p
graph-reading o p a = binary-reading (entryAt (suc zero) (suc (suc zero)) zero) (o ∷ []) p a

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model using ( ω )
  private module Application = Forcing.Cohen.FromZFC 𝒮 model lem using ( one-bit )
  private module Families = Forcing.CohenBooleanRows.FromZFC 𝒮 model lem using ( module Checks; module OnCardinal )
  private module Pairing = Forcing.PairProperties.WithEquality.WithPairing 𝒮 equality-reflects equality-realizes Sets.hasPair using ( ordered-pair; module WithExtensionality )
  private module Unique = Pairing.WithExtensionality Sets.extensional using ( kpair-unique )
  module Checks = Families.Checks using ( check; check-name )

  module OnCardinal (κ : S) where

    module Family = Families.OnCardinal κ using ( distinct-rows; row-bounded; row-name; row-valid; module Cohen; module Density; module Rows; module Weighted )
    module Cohen = Family.Cohen using ( base; base-positive; carrier; coordinate; coordinate-member; coordinates; order; relation )
    module Weighted = Family.Weighted using ( b; below-top; coefficient-reading; coefficientFormula; hb; module OnRelation; module Completion )
    open Family.Density using ( B; R; z; order; principal )
    open Weighted using ( b; hb )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense )
    module Graph = Weighted.OnRelation Cohen.coordinates (graphFormula Application.one-bit)
    open Graph public renaming ( name to graph-name; name-valid to graph-valid ) using ()

    private
      coordinate-body : (i n a p : S) → ⟨ KPair a i n ⟩
        → ((p ∷ a ∷ []) ⊨ graphFormula Application.one-bit)
          ≡ ((p ∷ n ∷ []) ⊨ rowFormula i Application.one-bit)
      coordinate-body i n a p pair = graph-reading Application.one-bit p a ∙ ⇔toPath
        {P = Entry a Application.one-bit p} {Q = Row i Application.one-bit p n}
        (λ entry → ∣ a , pair , entry ∣₁)
        (rec₁ ⟨ Entry a Application.one-bit p ⟩isProp
          (λ { (c , other , entry) → subst (λ x → ⟨ Entry x Application.one-bit p ⟩)
            (Unique.kpair-unique c a i n other pair) entry }))
        ∙ sym (row-reading i Application.one-bit p n)

      weighted-body : (i n a v : S) → ⟨ KPair a i n ⟩
        → ((v ∷ a ∷ []) ⊨ Weighted.coefficientFormula (graphFormula Application.one-bit))
          ≡ ((v ∷ n ∷ []) ⊨ Weighted.coefficientFormula (rowFormula i Application.one-bit))
      weighted-body i n a v pair = Weighted.coefficient-reading (graphFormula Application.one-bit) v a
        ∙ cong (λ Q → ∃[ p ∶ S ] Positive Cohen.carrier Cohen.carrier p ⊓
            ((v ≈ˢ principal p) ⊓ Q p))
          (funExt (λ p → coordinate-body i n a p pair))
        ∙ sym (Weighted.coefficient-reading (rowFormula i Application.one-bit) v n)

      coordinate-member : (i n a : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ n ∈ˢ Naturals.ω ⟩
        → ⟨ KPair a i n ⟩ → ⟨ a ∈ˢ Cohen.coordinates ⟩
      coordinate-member i n a hi hn pair = subst (λ x → ⟨ x ∈ˢ Cohen.coordinates ⟩)
        (Unique.kpair-unique (Cohen.coordinate i n) a i n (Pairing.ordered-pair i n) pair)
        (Cohen.coordinate-member i n hi hn)

      coefficient-agreement : (i n a u : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ n ∈ˢ Naturals.ω ⟩
        → ⟨ KPair a i n ⟩
        → Graph.Relation.Coefficient a u ≡ Family.Rows.Relation.Coefficient i n u
      coefficient-agreement i n a u hi hn pair = cong₂ _⊓_
        (⇔toPath {P = a ∈ˢ Cohen.coordinates} {Q = n ∈ˢ Naturals.ω}
          (λ _ → hn) (λ _ → coordinate-member i n a hi hn pair))
        (cong (λ Q → ∃[ c ∶ S ] (c ∈ˢ B) ⊓ (Q c ⊓ Entry u c R))
          (funExt (λ c → weighted-body i n a c pair)))

    abstract
      row-membership : (i n a p : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ n ∈ˢ Naturals.ω ⟩
        → ⟨ KPair a i n ⟩ → ⟨ Positive B z p ⟩
        → MemForce B R z p (Checks.check b a) graph-name
          ≡ MemForce B R z p (Checks.check b n) (Family.row-name i)
      row-membership i n a p hi hn pair positive =
        Graph.Relation.checked-membership-reading a p (Weighted.below-top p positive)
        ∙ cong (λ Q → Conditions.Dense Q p) (funExt (λ u → coefficient-agreement i n a u hi hn pair))
        ∙ sym (Family.Rows.Relation.checked-membership-reading i n p (Weighted.below-top p positive))
