{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.ExtensionalityForcing {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce )
open import Forcing.AtomicLocality 𝒮 using ( EqMatch )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.AxiomSyntax using ( iff; extensionalitySentence )
import Forcing.Names
import Forcing.ConditionOrder
import Forcing.AtomicEquivalence
import Forcing.FormulaInference
import Forcing.FormulaRegularity
import Forcing.Logic
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Regularities = Forcing.FormulaRegularity.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (lem : LEM ℓ) (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )
    private module Atomic = Equivalence.AtOrder B R z order using ( membership-entry; symmetric; unfold )
    private module Rules = Regularities.AtOrder.WithConstants B R z order ⊥₀ ⊥₀-rec ⊥₀-elim using ( Named; regular )
    private module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Regular )
    module Inference = Forcing.FormulaInference.AtOrder.WithConstants 𝒮 B R z order ⊥₀ ⊥₀-rec using ( existential-density; implication-elim; implication-intro; module Clauses; module Compiled )
    module Compiled = Inference.Compiled
    open Compiled using ( Forces )

    private
      leftMember rightMember : Formula ⊥₀ 3
      leftMember = var zero ∈̇ var (suc (suc zero))
      rightMember = var zero ∈̇ var (suc zero)

      sameBody : Formula ⊥₀ 3
      sameBody = iff leftMember rightMember

      sameMembers equalBody : Formula ⊥₀ 2
      sameMembers = ∀̇ sameBody
      equalBody = var (suc zero) ≐ var zero

      named-two : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → Rules.Named (t ∷ s ∷ [])
      named-two s t hs ht zero = ht
      named-two s t hs ht (suc zero) = hs

      named-three : (a s t : S) → ⟨ Name B a ⟩ → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
        → Rules.Named (a ∷ t ∷ s ∷ [])
      named-three a s t ha hs ht zero = ha
      named-three a s t ha hs ht (suc zero) = ht
      named-three a s t ha hs ht (suc (suc zero)) = hs

      equality-from-members : (p s t : S) → ⟨ Positive B z p ⟩
        → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
        → ⟨ Forces sameMembers (t ∷ s ∷ []) p ⟩ → ⟨ EqForce B R z p s t ⟩
      equality-from-members p s t positive hs ht common = subst ⟨_⟩ (sym (Atomic.unfold p s t hs ht))
        (fst positive , left , right)
        where
        common-at : (a q : S) → ⟨ Name B a ⟩ → ⟨ Below B R z q p ⟩
          → ⟨ Forces sameBody (a ∷ t ∷ s ∷ []) q ⟩
        common-at a q ha hq = subst ⟨_⟩ (Inference.Clauses.universal-reading sameBody (t ∷ s ∷ []) q)
          (Logic.Regular.lower (Rules.regular sameMembers (t ∷ s ∷ []) (named-two s t hs ht))
            p q (fst positive) hq common) a ha

        common-both : (a q : S) → ⟨ Name B a ⟩ → ⟨ Below B R z q p ⟩
          → ⟨ Forces (leftMember ⇒̇ rightMember) (a ∷ t ∷ s ∷ []) q
            ⊓ Forces (rightMember ⇒̇ leftMember) (a ∷ t ∷ s ∷ []) q ⟩
        common-both a q ha hq = subst ⟨_⟩
          (Inference.Clauses.conjunction-reading (leftMember ⇒̇ rightMember) (rightMember ⇒̇ leftMember)
            (a ∷ t ∷ s ∷ []) q) (common-at a q ha hq)

        left : ⟨ EqMatch false B R z p s t ⟩
        left a b entry q hq hqb = snd targetMember q (Conditions.below-refl q (fst hq) (fst (snd hq)))
          where
          info = Names.name-entry B s a b hs entry
          named = named-three a s t (fst info) hs ht
          sourceMember = Atomic.membership-entry q a s b (fst hq) (fst info) (snd info) entry hqb
          sourceForced = subst ⟨_⟩
            (sym (Compiled.mem-reading (var zero) (var (suc (suc zero))) (a ∷ t ∷ s ∷ []) q)) sourceMember
          targetForced = Inference.implication-elim lem leftMember rightMember (a ∷ t ∷ s ∷ [])
            (Rules.regular leftMember (a ∷ t ∷ s ∷ []) named)
            (Rules.regular rightMember (a ∷ t ∷ s ∷ []) named)
            q (fst hq , fst (snd hq)) (fst (common-both a q (fst info) hq)) sourceForced
          targetMember = subst ⟨_⟩
            (Compiled.mem-reading (var zero) (var (suc zero)) (a ∷ t ∷ s ∷ []) q) targetForced

        right : ⟨ EqMatch true B R z p t s ⟩
        right a b entry q hq hqb = map₁ (λ { (r , children) → r , map₁
          (λ { (d , weights) → d , map₁ (λ { (c , hrq , child , hrc , equal) →
            c , hrq , child , hrc , Atomic.symmetric r a d (fst info)
              (fst (Names.name-entry B s d c hs child)) equal }) weights }) children })
          (snd targetMember q (Conditions.below-refl q (fst hq) (fst (snd hq))))
          where
          info = Names.name-entry B t a b ht entry
          named = named-three a s t (fst info) hs ht
          sourceMember = Atomic.membership-entry q a t b (fst hq) (fst info) (snd info) entry hqb
          sourceForced = subst ⟨_⟩
            (sym (Compiled.mem-reading (var zero) (var (suc zero)) (a ∷ t ∷ s ∷ []) q)) sourceMember
          targetForced = Inference.implication-elim lem rightMember leftMember (a ∷ t ∷ s ∷ [])
            (Rules.regular rightMember (a ∷ t ∷ s ∷ []) named)
            (Rules.regular leftMember (a ∷ t ∷ s ∷ []) named)
            q (fst hq , fst (snd hq)) (snd (common-both a q (fst info) hq)) sourceForced
          targetMember = subst ⟨_⟩
            (Compiled.mem-reading (var zero) (var (suc (suc zero))) (a ∷ t ∷ s ∷ []) q) targetForced

    abstract
      extensionality-forcing : (p : S) → ⟨ Positive B z p ⟩ → ⟨ Forces extensionalitySentence [] p ⟩
      extensionality-forcing p positive = subst ⟨_⟩
        (sym (Inference.Clauses.universal-reading (∀̇ (sameMembers ⇒̇ equalBody)) [] p))
        (λ s hs → subst ⟨_⟩
          (sym (Inference.Clauses.universal-reading (sameMembers ⇒̇ equalBody) (s ∷ []) p))
          (λ t ht → Inference.implication-intro sameMembers equalBody (t ∷ s ∷ []) p
            (λ q hq common → subst ⟨_⟩
              (sym (Compiled.eq-reading (var (suc zero)) (var zero) (t ∷ s ∷ []) q))
              (equality-from-members q s t (fst hq , fst (snd hq)) hs ht common))))
