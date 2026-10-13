{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.AtomicExtensionality {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.AtomicLocality 𝒮 using ( EqMatch )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
import Forcing.Names
import Forcing.AtomicEquivalence
import Forcing.ConditionOrder
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )
    private module Atomic = Equivalence.AtOrder B R z order using ( membership-entry; symmetric; unfold )

    opaque
      equality-from-members : (p s t : S) → ⟨ p ∈ˢ B ⟩♯
        → ⟨ Name B s ⟩♯ → ⟨ Name B t ⟩♯
        → ((a : S) → ⟨ Name B a ⟩♯ → (q : S) → ⟨ Below B R z q p ⟩♯
          → MemForce B R z q a s ≡ MemForce B R z q a t)
        → ⟨ EqForce B R z p s t ⟩♯
      equality-from-members p s t hp hs ht agree = subst ⟨_⟩♯ (sym (Atomic.unfold p s t hs ht))
        (hp , left , right)
        where
        left : ⟨ EqMatch false B R z p s t ⟩♯
        left a b entry q hq hqb = snd target q (Conditions.below-refl q (fst hq) (fst (snd hq)))
          where
          info : ⟨ Name B a ∧̃ (b ∈ˢ B) ⟩♯
          info = Names.name-entry B s a b hs entry
          source : ⟨ MemForce B R z q a s ⟩♯
          source = Atomic.membership-entry q a s b (fst hq) (fst info) (snd info) entry hqb
          target : ⟨ MemForce B R z q a t ⟩♯
          target = subst ⟨_⟩♯ (agree a (fst info) q hq) source

        right : ⟨ EqMatch true B R z p t s ⟩♯
        right a b entry q hq hqb = map¬¬ (λ { (r , children) → r , map¬¬
          (λ { (d , weights) → d , map¬¬ (λ { (c , hrq , child , hrc , equal) →
            c , hrq , child , hrc , Atomic.symmetric r a d (fst info)
              (fst (Names.name-entry B s d c hs child)) equal }) weights }) children })
          (snd target q (Conditions.below-refl q (fst hq) (fst (snd hq))))
          where
          info : ⟨ Name B a ∧̃ (b ∈ˢ B) ⟩♯
          info = Names.name-entry B t a b ht entry
          source : ⟨ MemForce B R z q a t ⟩♯
          source = Atomic.membership-entry q a t b (fst hq) (fst info) (snd info) entry hqb
          target : ⟨ MemForce B R z q a s ⟩♯
          target = subst ⟨_⟩♯ (sym (agree a (fst info) q hq)) source
