{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CheckSuccessors {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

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
import Forcing.CheckMembership
open import Forcing.Infinity 𝒮 using ( Successor )
import Forcing.AtomicEquivalence
import Forcing.ConditionOrder
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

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

  private module Members = Forcing.CheckMembership.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect describes using ( module AtOrder; module Checks )
  private module Equality = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  module Checks = Members.Checks

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Core = Members.AtOrder B R z order using ( member-density; subset-member; witness-member )
    private module Atomic = Equality.AtOrder B R z order using ( module Regularity )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-trans )

    Choice : (b x a p : S) → Ω♯ (ℓ-suc ℓ)
    Choice b x a p = MemForce B R z p a (Checks.check b x) ∨̄ EqForce B R z p a (Checks.check b x)

    private
      descend : (b p q r : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
        → ⟨ Below B R z q p ⟩♯ → ⟨ Below B R z r q ⟩♯ → ⟨ Entry r b R ⟩♯
      descend b p q r hb hp hpb hq hr = ConditionOrder.transitive order r p b (fst hr) hp hb
        (snd (snd (Conditions.below-trans p q r hp hr hq))) hpb

    member-density : (b x s a p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
      → ⟨ Name B a ⟩♯ → ⟨ Successor x s ⟩♯ → ⟨ MemForce B R z p a (Checks.check b s) ⟩♯
      → ⟨ Conditions.Dense (Choice b x a) p ⟩♯
    member-density b x s a p hb hp hpb ha successor member q hq = map¬¬
      (λ { (r , hr , found) → r , hr , rec¬¬ (Choice b x a r)
        (λ { (y , hy , equal) → rec¬¬ (Choice b x a r)
          (λ { (inl old) → ∣ inl (Core.witness-member b x a r hb (fst hr)
                  (descend b p q r hb hp hpb hq hr) ha ∣ y , old , equal ∣¬¬) ∣¬¬
             ; (inr same) → ∣ inr (subst (λ v → ⟨ EqForce B R z r a (Checks.check b v) ⟩♯)
                  (reflect y x same) equal) ∣¬¬ }) (fst (successor y) hy) }) found })
      (Core.member-density b s a p member q hq)

    choice-member : (b x s a p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
      → ⟨ Name B a ⟩♯ → ⟨ Successor x s ⟩♯ → ⟨ Choice b x a p ⟩♯
      → ⟨ MemForce B R z p a (Checks.check b s) ⟩♯
    choice-member b x s a p hb hp hpb ha successor = rec¬¬ (MemForce B R z p a (Checks.check b s))
      (λ { (inl member) → Core.subset-member b x s a p hb hp hpb ha
              (λ y hy → snd (successor y) ∣ inl hy ∣¬¬) member
         ; (inr equal) → Core.witness-member b s a p hb hp hpb ha
              ∣ x , snd (successor x) ∣ inr (realize x x refl) ∣¬¬ , equal ∣¬¬ })

    density-member : (b x s a p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
      → ⟨ Name B a ⟩♯ → ⟨ Successor x s ⟩♯ → ⟨ Conditions.Dense (Choice b x a) p ⟩♯
      → ⟨ MemForce B R z p a (Checks.check b s) ⟩♯
    density-member b x s a p hb hp hpb ha successor dense = Atomic.Regularity.membership-dense a (Checks.check b s) p hp
      (λ q hq → map¬¬ (λ { (r , hr , choice) → r , hr , choice-member b x s a r hb (fst hr)
        (descend b p q r hb hp hpb hq hr) ha successor choice }) (dense q hq))

    abstract
      successor-membership : (b x s a p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
        → ⟨ Name B a ⟩♯ → ⟨ Successor x s ⟩♯
        → MemForce B R z p a (Checks.check b s) ≡ Conditions.Dense (Choice b x a) p
      successor-membership b x s a p hb hp hpb ha successor = Ω♯≡
        (member-density b x s a p hb hp hpb ha successor)
        (density-member b x s a p hb hp hpb ha successor)
