{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CheckRelationForcing {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.AtomicEquivalence
import Forcing.CheckMembership
import Forcing.CheckForcing
import Forcing.ConditionOrder
import Forcing.CheckRelationName
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( membership-induction )
  private module Constructors = Forcing.CheckRelationName.FromZFC 𝒮 model describes using ( module Checks; module OnRelation )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtOrder )
  private module Members = Forcing.CheckMembership.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection describes using ( module AtOrder )
  private module Reflection = Forcing.CheckForcing.FromZFC 𝒮 model describes using ( module AtOrder )
  module Checks = Constructors.Checks using ( check; check-name; checked )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Atomic = Equivalence.AtOrder B R z order using ( membership-entry; membership-left; reflexive; symmetric; module Regularity )
    private module Checked = Members.AtOrder B R z order using ( density-member )
    private module Reflect = Reflection.AtOrder B R z order using ( equality-reflects )
    module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-refl; below-trans )

    module OnRelation (b A : S) (hb : ⟨ b ∈ˢ B ⟩♯) (φ : Formula S 2) where

      module Data = Constructors.OnRelation B b A hb φ using ( child-reading; entry-in; entry-reading; name; name-valid )
      open Data using ( name; name-valid )

      Witness : S → S → Ω♯ (ℓ-suc ℓ)
      Witness t p = ∃̄[ a ∶ S ] (a ∈ˢ A) ∧̃ (∃̄[ c ∶ S ] (c ∈ˢ B) ∧̃
        (((c ∷ a ∷ []) ⊨ φ) ∧̃ (Entry p c R ∧̃ EqForce B R z p t (Checks.check b a))))

      Coefficient : S → S → Ω♯ (ℓ-suc ℓ)
      Coefficient a p = (a ∈ˢ A) ∧̃ (∃̄[ c ∶ S ] (c ∈ˢ B) ∧̃
        (((c ∷ a ∷ []) ⊨ φ) ∧̃ Entry p c R))

      member-density : (t p : S) → ⟨ MemForce B R z p t name ⟩♯
        → ⟨ Conditions.Dense (Witness t) p ⟩♯
      member-density t p member q hq = rec¬¬ target
        (λ { (r , children) → rec¬¬ target
          (λ { (s , weights) → rec¬¬ target
            (λ { (c , hr , entry , hrc , equal) → map¬¬
              (λ { (a , ha , same , body) → r , hr , ∣ a , ha , ∣ c ,
                fst (subst ⟨_⟩♯ (Data.entry-reading s c) entry) , body , hrc ,
                subst (λ v → ⟨ EqForce B R z r t v ⟩♯)
                  (equality-reflects s (Checks.check b a) same) equal ∣¬¬ ∣¬¬ })
              (Data.child-reading s c entry) }) weights }) children }) (snd member q hq)
        where
        target = ∃̄[ r ∶ S ] Below B R z r q ∧̃ Witness t r

      witness-member : (t p : S) → ⟨ Name B t ⟩♯ → ⟨ p ∈ˢ B ⟩♯
        → ⟨ Witness t p ⟩♯ → ⟨ MemForce B R z p t name ⟩♯
      witness-member t p named hp = rec¬¬ (MemForce B R z p t name)
        (λ { (a , ha , rest) → rec¬¬ (MemForce B R z p t name)
          (λ { (c , hc , body , hpc , equal) → Atomic.membership-left p (Checks.check b a) t name
            (Checks.check-name B b a hb) named name-valid
            (Atomic.symmetric p t (Checks.check b a) named (Checks.check-name B b a hb) equal)
            (Atomic.membership-entry p (Checks.check b a) name c hp (Checks.check-name B b a hb) hc
              (Data.entry-in a c ha hc body) hpc) }) rest })

      density-member : (t p : S) → ⟨ Name B t ⟩♯ → ⟨ p ∈ˢ B ⟩♯
        → ⟨ Conditions.Dense (Witness t) p ⟩♯ → ⟨ MemForce B R z p t name ⟩♯
      density-member t p named hp dense = Atomic.Regularity.membership-dense t name p hp
        (λ q hq → map¬¬ (λ { (r , hr , witness) → r , hr , witness-member t r named (fst hr) witness })
          (dense q hq))

      abstract
        membership-reading : (t p : S) → ⟨ Name B t ⟩♯ → ⟨ p ∈ˢ B ⟩♯
          → MemForce B R z p t name ≡ Conditions.Dense (Witness t) p
        membership-reading t p named hp = Ω♯≡ (member-density t p) (density-member t p named hp)

        bounded-member : (t p : S) → ⟨ Name B t ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
          → ⟨ MemForce B R z p t name ⟩♯ → ⟨ MemForce B R z p t (Checks.check b A) ⟩♯
        bounded-member t p named hp hpb member = Checked.density-member b A t p hb hp hpb named
          (λ q hq → map¬¬ (λ { (r , hr , found) → r , hr , map¬¬
            (λ { (a , ha , rest) → a , ha , rec¬¬ (EqForce B R z r t (Checks.check b a))
              (λ { (c , hc , body , hrc , equal) → equal }) rest }) found })
            (member-density t p member q hq))

        coefficient-member : (a p : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ Coefficient a p ⟩♯
          → ⟨ MemForce B R z p (Checks.check b a) name ⟩♯
        coefficient-member a p hp (ha , coefficients) = witness-member (Checks.check b a) p
          (Checks.check-name B b a hb) hp ∣ a , ha , map¬¬
            (λ { (c , hc , body , hpc) → c , hc , body , hpc ,
              Atomic.reflexive p (Checks.check b a) hp (Checks.check-name B b a hb) }) coefficients ∣¬¬

      private
        checked-coefficient : (a r : S) → ⟨ Below B R z r b ⟩♯
          → ⟨ Witness (Checks.check b a) r ⟩♯ → ⟨ Coefficient a r ⟩♯
        checked-coefficient a r hr = rec¬¬ (Coefficient a r)
          (λ { (v , hv , rest) → rec¬¬ (Coefficient a r)
            (λ { (c , hc , body , hrc , equal) → subst (λ x → ⟨ Coefficient x r ⟩♯)
              (sym (Reflect.equality-reflects b hb a v (Checks.check b a) (Checks.check b v) r
                (Checks.checked b a) (Checks.checked b v) hr equal))
              (hv , ∣ c , hc , body , hrc ∣¬¬) }) rest })

      abstract
        checked-membership-reading : (a p : S) → ⟨ Below B R z p b ⟩♯
          → MemForce B R z p (Checks.check b a) name ≡ Conditions.Dense (Coefficient a) p
        checked-membership-reading a p hp = Ω♯≡
          (λ member q hq → map¬¬ (λ { (r , hr , witness) → r , hr ,
            checked-coefficient a r (Conditions.below-trans b p r hb
              (Conditions.below-trans p q r (fst hp) hr hq) hp) witness })
            (member-density (Checks.check b a) p member q hq))
          (λ dense → Atomic.Regularity.membership-dense (Checks.check b a) name p (fst hp)
            (λ q hq → map¬¬ (λ { (r , hr , coefficient) → r , hr ,
              coefficient-member a r (fst hr) coefficient }) (dense q hq)))
