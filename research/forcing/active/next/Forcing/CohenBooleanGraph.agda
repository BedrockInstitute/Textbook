{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenBooleanGraph {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; binary; binary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( MemForce )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.CohenBooleanRows 𝒮 using ( rowFormula; Row; row-reading )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.PairProperties
import Forcing.Cohen
import Forcing.CohenBooleanRows
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

graphFormula : S → Formula S 2
graphFormula o = binary (entryAt (suc zero) (suc (suc zero)) zero) (o ∷ [])

graph-reading : (o p a : S) → ((p ∷ a ∷ []) ⊨ graphFormula o) ≡ Entry a o p
graph-reading o p a = binary-reading (entryAt (suc zero) (suc (suc zero)) zero) (o ∷ []) p a

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPair )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( ω )
  private module Application = Forcing.Cohen.FromZFC 𝒮 model describes using ( one-bit )
  private module Families = Forcing.CohenBooleanRows.FromZFC 𝒮 model describes using ( module Checks; module OnCardinal )
  private module Pairing = Forcing.PairProperties.WithEquality.WithPairing 𝒮 equality-reflects equality-realizes Sets.hasPair using ( ordered-pair; module WithExtensionality )
  private module Unique = Pairing.WithExtensionality Sets.extensional using ( kpair-unique )
  open Families public using ( module Checks )

  module OnCardinal (κ : S) where

    module Family = Families.OnCardinal κ using ( B; R; z; order; reading; b; hb; distinct-rows; row-bounded; row-name; row-valid; module Cohen; module Density; module Rows; module Weighted )
    open Family public using ( module Cohen; module Weighted )
    open Family using ( B; R; z; order; b; hb )
    open Family.Density using ( principal )
    module Graph = Weighted.OnRelation Cohen.coordinates (graphFormula Application.one-bit) using ( name; name-valid; module Relation )
    open Graph public renaming ( name to graph-name; name-valid to graph-valid ) using ()

    private
      coordinate-body : (i n a p : S) → ⟨ KPair a i n ⟩♯
        → ((p ∷ a ∷ []) ⊨ graphFormula Application.one-bit)
          ≡ ((p ∷ n ∷ []) ⊨ rowFormula i Application.one-bit)
      coordinate-body i n a p pair = graph-reading Application.one-bit p a ∙ Ω♯≡
        {A = Entry a Application.one-bit p} {B = Row i Application.one-bit p n}
        (λ entry → ∣ a , pair , entry ∣¬¬)
        (rec¬¬ (Entry a Application.one-bit p)
          (λ { (c , other , entry) → subst (λ x → ⟨ Entry x Application.one-bit p ⟩♯)
            (Unique.kpair-unique c a i n other pair) entry }))
        ∙ sym (row-reading i Application.one-bit p n)

      weighted-body : (i n a v : S) → ⟨ KPair a i n ⟩♯
        → ((v ∷ a ∷ []) ⊨ Weighted.coefficientFormula (graphFormula Application.one-bit))
          ≡ ((v ∷ n ∷ []) ⊨ Weighted.coefficientFormula (rowFormula i Application.one-bit))
      weighted-body i n a v pair = Weighted.coefficient-reading (graphFormula Application.one-bit) v a
        ∙ cong (λ Q → ∃̄[ p ∶ S ] Positive Cohen.carrier Cohen.carrier p ∧̃
            ((v ≈ˢ principal p) ∧̃ Q p))
          (funExt (λ p → coordinate-body i n a p pair))
        ∙ sym (Weighted.coefficient-reading (rowFormula i Application.one-bit) v n)

      coordinate-member : (i n a : S) → ⟨ i ∈ˢ κ ⟩♯ → ⟨ n ∈ˢ Naturals.ω ⟩♯
        → ⟨ KPair a i n ⟩♯ → ⟨ a ∈ˢ Cohen.coordinates ⟩♯
      coordinate-member i n a hi hn pair = subst (λ x → ⟨ x ∈ˢ Cohen.coordinates ⟩♯)
        (Unique.kpair-unique (Cohen.coordinate i n) a i n (Pairing.ordered-pair i n) pair)
        (Cohen.coordinate-member i n hi hn)

      coefficient-map : (i n a u : S) → ⟨ i ∈ˢ κ ⟩♯ → ⟨ n ∈ˢ Naturals.ω ⟩♯ → ⟨ KPair a i n ⟩♯
        → ⟨ Graph.Relation.Coefficient a u ⟩♯ → ⟨ Family.Rows.Relation.Coefficient i n u ⟩♯
      coefficient-map i n a u hi hn pair (_ , values) = hn , map¬¬ (λ { (c , hc , body , entry) →
        c , hc , subst ⟨_⟩♯ (weighted-body i n a c pair) body , entry }) values

      coefficient-back : (i n a u : S) → ⟨ i ∈ˢ κ ⟩♯ → ⟨ n ∈ˢ Naturals.ω ⟩♯ → ⟨ KPair a i n ⟩♯
        → ⟨ Family.Rows.Relation.Coefficient i n u ⟩♯ → ⟨ Graph.Relation.Coefficient a u ⟩♯
      coefficient-back i n a u hi hn pair (_ , values) = coordinate-member i n a hi hn pair , map¬¬ (λ { (c , hc , body , entry) →
        c , hc , subst ⟨_⟩♯ (sym (weighted-body i n a c pair)) body , entry }) values

    abstract
      row-membership : (i n a p : S) → ⟨ i ∈ˢ κ ⟩♯ → ⟨ n ∈ˢ Naturals.ω ⟩♯
        → ⟨ KPair a i n ⟩♯ → ⟨ Positive B z p ⟩♯
        → MemForce B R z p (Checks.check b a) graph-name
          ≡ MemForce B R z p (Checks.check b n) (Family.row-name i)
      row-membership i n a p hi hn pair positive = Ω♯≡
        (λ m → subst ⟨_⟩♯ (sym (Family.Rows.Relation.checked-membership-reading i n p (Weighted.below-top p positive)))
          λ q hq → map¬¬ (λ { (r , hr , c) → r , hr , coefficient-map i n a r hi hn pair c })
            (subst ⟨_⟩♯ (Graph.Relation.checked-membership-reading a p (Weighted.below-top p positive)) m q hq))
        (λ m → subst ⟨_⟩♯ (sym (Graph.Relation.checked-membership-reading a p (Weighted.below-top p positive)))
          λ q hq → map¬¬ (λ { (r , hr , c) → r , hr , coefficient-back i n a r hi hn pair c })
            (subst ⟨_⟩♯ (Family.Rows.Relation.checked-membership-reading i n p (Weighted.below-top p positive)) m q hq))
