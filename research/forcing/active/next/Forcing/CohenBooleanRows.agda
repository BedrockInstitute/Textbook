{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenBooleanRows {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; kPairAt; entryAt; binary; binary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.PairProperties
import Forcing.AtomicEquivalence
import Forcing.ConditionOrder
import Forcing.Cohen
import Forcing.CohenCoordinates
import Forcing.RegularOpenRelation
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  rowSchema : Formula S 4
  rowSchema = ∃̇ (kPairAt zero (suc (suc (suc zero))) (suc (suc zero)) ∧̇
    entryAt zero (suc (suc (suc (suc zero)))) (suc zero))

rowFormula : S → S → Formula S 2
rowFormula i o = binary rowSchema (i ∷ o ∷ [])

Row : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Row i o p n = ∃̄[ a ∶ S ] KPair a i n ∧̃ Entry a o p

row-reading : (i o p n : S) → ((p ∷ n ∷ []) ⊨ rowFormula i o) ≡ Row i o p n
row-reading i o p n = binary-reading rowSchema (i ∷ o ∷ []) p n

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( ω )
  private module Application = Forcing.Cohen.FromZFC 𝒮 model describes using ( one-bit; zero-bit; module OnCardinal )
  private module Coordinates = Forcing.CohenCoordinates.FromZFC 𝒮 model describes using ( module OnCardinal )
  private module Constructors = Forcing.RegularOpenRelation.FromZFC 𝒮 model describes using ( module AtOrder; module Checks )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtOrder )
  private module Unique = Forcing.PairProperties.WithEquality.WithPairing.WithExtensionality 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.extensional using ( kpair-unique )
  open Constructors public using ( module Checks )

  module OnCardinal (κ : S) where

    module Cohen = Application.OnCardinal κ using ( base; base-positive; carrier; coordinate; coordinate-member; coordinates; opposite-incompatible; order; relation )
    private module RawRows = Coordinates.OnCardinal κ using ( split-dense; split-set; split-set-reading )
    module Weighted = Constructors.AtOrder Cohen.carrier Cohen.relation Cohen.carrier Cohen.order using ( b; below-top; coefficient-reading; coefficientFormula; hb; module Density; module OnRelation; module Completion )
    open Weighted public using ( module Density )
    open Density using ( principal; principal-member )

    B : S
    B = Density.B

    R : S
    R = Density.R

    z : S
    z = Density.z

    order : ConditionOrder B R z
    order = Density.order

    reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))
    reading = Density.reading

    b : S
    b = Weighted.b

    hb : ⟨ b ∈ˢ B ⟩♯
    hb = Weighted.hb

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )
    private module Atomic = Equivalence.AtOrder B R z order using ( equality-lower; membership-right; symmetric )
    module Rows (i : S) = Weighted.OnRelation Naturals.ω (rowFormula i Application.one-bit) using ( name; name-valid; principal-membership; incompatible-nonmember; module Relation )

    row-name : S → S
    row-name i = Rows.name i

    row-valid : (i : S) → ⟨ Name B (row-name i) ⟩♯
    row-valid i = Rows.name-valid i

    abstract
      one-member : (i n a p : S) → ⟨ n ∈ˢ Naturals.ω ⟩♯ → ⟨ KPair a i n ⟩♯
        → ⟨ Positive Cohen.carrier Cohen.carrier p ⟩♯ → ⟨ Entry a Application.one-bit p ⟩♯
        → ⟨ MemForce B R z (principal p) (Checks.check b n) (row-name i) ⟩♯
      one-member i n a p hn pair hp entry = Rows.principal-membership i n p hn hp
        (subst ⟨_⟩♯ (sym (row-reading i Application.one-bit p n)) ∣ a , pair , entry ∣¬¬)

      zero-nonmember : (i n a p : S) → ⟨ KPair a i n ⟩♯
        → ⟨ Positive Cohen.carrier Cohen.carrier p ⟩♯ → ⟨ Entry a Application.zero-bit p ⟩♯
        → (u : S) → ⟨ Below B R z u (principal p) ⟩♯
        → ⟨ MemForce B R z u (Checks.check b n) (row-name i) ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      zero-nonmember i n a p pair hp zeroEntry = Rows.incompatible-nonmember i n p hp
        (λ q hq body compatible → rec¬¬ ⊥̃
          (λ { (c , other , oneEntry) → rec¬¬ ⊥̃
            (λ { (r , hrp , hrq) → Cohen.opposite-incompatible r p q a (fst hrp)
              (snd (snd hrp)) (snd (snd hrq)) zeroEntry
              (subst (λ x → ⟨ Entry x Application.one-bit q ⟩♯)
                (Unique.kpair-unique c a i n other pair) oneEntry) }) compatible })
          (subst ⟨_⟩♯ (row-reading i Application.one-bit q n) body))

    private
      split-refutes-equality : (i j p : S) → ⟨ Positive Cohen.carrier Cohen.carrier p ⟩♯
        → ⟨ Forcing.CohenCoordinates.Split 𝒮 Naturals.ω i j Application.zero-bit Application.one-bit p ⟩♯
        → ⟨ EqForce B R z (principal p) (row-name i) (row-name j) ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      split-refutes-equality i j p hp split equal = rec¬¬ ⊥̃
        (λ { (n , rest) → rec¬¬ ⊥̃
          (λ { (a , more) → rec¬¬ ⊥̃
            (λ { (c , hn , pairI , pairJ , zeroEntry , oneEntry) →
              zero-nonmember i n a p pairI hp zeroEntry (principal p)
                (Conditions.below-refl (principal p) (fst positive) (snd positive))
                (Atomic.membership-right (principal p) (Checks.check b n) (row-name j) (row-name i)
                  (Checks.check-name B b n hb) (row-valid j) (row-valid i)
                  (Atomic.symmetric (principal p) (row-name i) (row-name j) (row-valid i) (row-valid j) equal)
                  (one-member j n c p hn pairJ hp oneEntry)) }) more }) rest }) split
        where
        positive : ⟨ Positive B z (principal p) ⟩♯
        positive = Density.principal-positive p hp

    abstract
      distinct-rows : (i j : S) → ⟨ i ∈ˢ κ ⟩♯ → ⟨ j ∈ˢ κ ⟩♯
        → ⟨ (i ≈ˢ j) ⇒̃ ⊥̃ ⟩♯ → (u : S) → ⟨ Positive B z u ⟩♯
        → ⟨ EqForce B R z u (row-name i) (row-name j) ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      distinct-rows i j hi hj different u positive equal = rec¬¬ ⊥̃
        (λ { (v , hv , witness) → rec¬¬ ⊥̃
          (λ { (p , hp , same , splitMember) → split-refutes-equality i j p hp
            (snd (subst ⟨_⟩♯ (RawRows.split-set-reading i j p) splitMember))
            (Atomic.equality-lower (row-name i) (row-name j) (row-valid i) (row-valid j) u (principal p)
              (fst positive) (subst (λ v → ⟨ Below B R z v u ⟩♯)
                (equality-reflects v (principal p) same) hv) equal) }) witness })
        (Density.transfer-density (λ p → p ∈ˢ RawRows.split-set i j)
          (RawRows.split-dense i j hi hj different) u u
          (Conditions.below-refl u (fst positive) (snd positive)))

      row-bounded : (i t u : S) → ⟨ Name B t ⟩♯ → ⟨ Positive B z u ⟩♯
        → ⟨ MemForce B R z u t (row-name i) ⟩♯
        → ⟨ MemForce B R z u t (Checks.check b Naturals.ω) ⟩♯
      row-bounded i t u named positive = Rows.Relation.bounded-member i t u named (fst positive)
        (snd (snd (Weighted.below-top u positive)))
