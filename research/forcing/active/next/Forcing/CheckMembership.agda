{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CheckMembership {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
import Forcing.CheckForcing
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Infinity 𝒮 using ( Empty )
import Forcing.CheckRecursion
import Forcing.CheckProperties
import Forcing.AtomicEquivalence
import Forcing.ConditionOrder
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) (collect : HasCollection) (describes : DefinableDescription) where

  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 reflect realize extensional induction using ( unique )
  private module Properties = Forcing.CheckProperties.WithOperations 𝒮 reflect realize extensional induction pairing using ( entry-in; entry-out )
  private module Equality = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module Checks = Forcing.CheckForcing.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect describes using ( check; checked; check-name )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Atomic = Equality.AtOrder B R z order using ( membership-entry; membership-left; symmetric; module Regularity )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-refl; below-trans )

    Witness : (b t a p : S) → Ω♯ (ℓ-suc ℓ)
    Witness b t a p = ∃̄[ x ∶ S ] (x ∈ˢ t) ∧̃ EqForce B R z p a (Checks.check b x)

    member-density : (b t a p : S)
      → ⟨ MemForce B R z p a (Checks.check b t) ⟩♯ → ⟨ Conditions.Dense (Witness b t a) p ⟩♯
    member-density b t a p member q hq = rec¬¬ target
      (λ { (r , children) → rec¬¬ target
        (λ { (u , weights) → map¬¬
          (λ { (c , hr , entry , hrc , equal) → r , hr , map¬¬
            (λ { (x , hx , checked) → x , hx , subst (λ v → ⟨ EqForce B R z r a v ⟩♯)
              (Recursion.unique b x u (Checks.check b x) checked (Checks.checked b x)) equal })
            (snd (Properties.entry-out b t (Checks.check b t) u c (Checks.checked b t) entry)) }) weights }) children })
      (snd member q hq)
      where
      target : Ω♯ (ℓ-suc ℓ)
      target = ∃̄[ r ∶ S ] Below B R z r q ∧̃ Witness b t a r

    witness-member : (b t a p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
      → ⟨ Name B a ⟩♯ → ⟨ Witness b t a p ⟩♯ → ⟨ MemForce B R z p a (Checks.check b t) ⟩♯
    witness-member b t a p hb hp hpb ha = rec¬¬ (MemForce B R z p a (Checks.check b t))
      (λ { (x , hx , equal) → Atomic.membership-left p (Checks.check b x) a (Checks.check b t)
        (Checks.check-name B b x hb) ha (Checks.check-name B b t hb)
        (Atomic.symmetric p a (Checks.check b x) ha (Checks.check-name B b x hb) equal)
        (Atomic.membership-entry p (Checks.check b x) (Checks.check b t) b hp
          (Checks.check-name B b x hb) hb
          (Properties.entry-in b t (Checks.check b t) (Checks.check b x) b (Checks.checked b t)
            (realize b b refl , ∣ x , hx , Checks.checked b x ∣¬¬)) hpb) })

    density-member : (b t a p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
      → ⟨ Name B a ⟩♯ → ⟨ Conditions.Dense (Witness b t a) p ⟩♯
      → ⟨ MemForce B R z p a (Checks.check b t) ⟩♯
    density-member b t a p hb hp hpb ha dense = Atomic.Regularity.membership-dense a (Checks.check b t) p hp
      (λ q hq → map¬¬ (λ { (r , hr , found) → r , hr , witness-member b t a r hb (fst hr)
        (ConditionOrder.transitive order r p b (fst hr) hp hb
          (snd (snd (Conditions.below-trans p q r hp hr hq))) hpb) ha found }) (dense q hq))

    abstract
      membership-density : (b t a p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
        → ⟨ Name B a ⟩♯ → MemForce B R z p a (Checks.check b t) ≡ Conditions.Dense (Witness b t a) p
      membership-density b t a p hb hp hpb ha = Ω♯≡
        (member-density b t a p) (density-member b t a p hb hp hpb ha)

      empty-member-absurd : (b e a p : S) → ⟨ Empty e ⟩♯ → ⟨ Positive B z p ⟩♯
        → ⟨ MemForce B R z p a (Checks.check b e) ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      empty-member-absurd b e a p empty positive member = rec¬¬ ⊥̃
        (λ { (r , hr , found) → rec¬¬ ⊥̃ (λ { (x , hx , equal) → empty x hx }) found })
        (member-density b e a p member p (Conditions.below-refl p (fst positive) (snd positive)))

      subset-member : (b x y a p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
        → ⟨ Name B a ⟩♯ → ⟨ x ⊆ˢ y ⟩♯
        → ⟨ MemForce B R z p a (Checks.check b x) ⟩♯ → ⟨ MemForce B R z p a (Checks.check b y) ⟩♯
      subset-member b x y a p hb hp hpb ha subset member = density-member b y a p hb hp hpb ha
        (λ q hq → map¬¬ (λ { (r , hr , found) → r , hr , map¬¬
          (λ { (v , hv , equal) → v , subset v hv , equal }) found }) (member-density b x a p member q hq))
