{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NameCollections {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _≐_; _∧̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
import Forcing.NameConstruction
import Forcing.AtomicEquivalence
import Forcing.ConditionOrder
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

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

  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 reflect realize pairing separate unite power using ( comprehend; entry-reading; name-comprehension )
  private module Equality = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Atomic = Equality.AtOrder B R z order using ( membership-entry; membership-left; symmetric; module Regularity )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-trans )

    module AtPool (F D : S) (bounded : ⟨ F ⊆ˢ D ⟩♯) (supported : ⟨ Support B D ⟩♯)
      (names : (v : S) → ⟨ v ∈ˢ F ⟩♯ → ⟨ Name B v ⟩♯) where

      private
        body : S → Formula S 2
        body b = (var (suc zero) ∈̇ con F) ∧̇ (var zero ≐ con b)

      collectionRoot : S → S
      collectionRoot b = Construction.comprehend D B (body b)

      collection-root-name : (b : S) → ⟨ Name B (collectionRoot b) ⟩♯
      collection-root-name b = Construction.name-comprehension D B (body b) supported

      collection-root-entry : (b v c : S)
        → Entry v c (collectionRoot b) ≡ ((v ∈ˢ F) ∧̃ ((c ∈ˢ B) ∧̃ (c ≈ˢ b)))
      collection-root-entry b v c = Construction.entry-reading D B (body b) v c
        ∙ Ω♯≡ (λ { (hvD , hc , hvF , equal) → hvF , hc , equal })
          (λ { (hvF , hc , equal) → bounded v hvF , hc , hvF , equal })

      Witness : (a p : S) → Ω♯ (ℓ-suc ℓ)
      Witness a p = ∃̄[ v ∶ S ] (v ∈ˢ F) ∧̃ EqForce B R z p a v

      member-density : (b a p : S) → ⟨ MemForce B R z p a (collectionRoot b) ⟩♯
        → ⟨ Conditions.Dense (Witness a) p ⟩♯
      member-density b a p member q hq = rec¬¬ target
        (λ { (r , children) → rec¬¬ target
          (λ { (v , weights) → map¬¬ (λ { (c , hr , entry , hrc , equal) → r , hr ,
            ∣ v , fst (subst ⟨_⟩♯ (collection-root-entry b v c) entry) , equal ∣¬¬ }) weights }) children })
        (snd member q hq)
        where
        target : Ω♯ (ℓ-suc ℓ)
        target = ∃̄[ r ∶ S ] Below B R z r q ∧̃ Witness a r

      witness-member : (b a p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
        → ⟨ Name B a ⟩♯ → ⟨ Witness a p ⟩♯ → ⟨ MemForce B R z p a (collectionRoot b) ⟩♯
      witness-member b a p hb hp hpb ha = rec¬¬ (MemForce B R z p a (collectionRoot b))
        (λ { (v , hv , equal) → Atomic.membership-left p v a (collectionRoot b)
          (names v hv) ha (collection-root-name b)
          (Atomic.symmetric p a v ha (names v hv) equal)
          (Atomic.membership-entry p v (collectionRoot b) b hp (names v hv) hb
            (subst ⟨_⟩♯ (sym (collection-root-entry b v b)) (hv , hb , realize b b refl)) hpb) })

      density-member : (b a p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
        → ⟨ Name B a ⟩♯ → ⟨ Conditions.Dense (Witness a) p ⟩♯
        → ⟨ MemForce B R z p a (collectionRoot b) ⟩♯
      density-member b a p hb hp hpb ha dense = Atomic.Regularity.membership-dense a (collectionRoot b) p hp
        (λ q hq → map¬¬ (λ { (r , hr , found) → r , hr , witness-member b a r hb (fst hr)
          (ConditionOrder.transitive order r p b (fst hr) hp hb
            (snd (snd (Conditions.below-trans p q r hp hr hq))) hpb) ha found }) (dense q hq))

      abstract
        membership-density : (b a p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
          → ⟨ Name B a ⟩♯
          → MemForce B R z p a (collectionRoot b) ≡ Conditions.Dense (Witness a) p
        membership-density b a p hb hp hpb ha = Ω♯≡
          (member-density b a p) (density-member b a p hb hp hpb ha)
