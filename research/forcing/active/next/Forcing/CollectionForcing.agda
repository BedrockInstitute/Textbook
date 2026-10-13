{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CollectionForcing {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Collection 𝒮 using ( HasCollection )
import Forcing.CollectionWitnesses
import Forcing.NameCollections
import Forcing.Names
import Forcing.FormulaTransport
import Forcing.AtomicEquivalence
import Forcing.ConditionOrder
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (collect : HasCollection) where

  private module Witnesses = Forcing.CollectionWitnesses.WithOperations 𝒮 reflect realize pairing separate unite power collect using ( module AtParameters )
  private module Collections = Forcing.NameCollections.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Congruences = Forcing.FormulaTransport.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Equality = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( support-entry )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-refl; below-trans )
    private module Atomic = Equality.AtOrder B R z order using ( equality-lower; membership-entry; reflexive )
    private module Roots = Collections.AtOrder B R z order using ( module AtPool )

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩♯) where

      private module Congruence = Congruences.AtOrder.WithConstants B R z order K ι constants using ( Equated; Named; along; module Inference )
      private module Candidates = Witnesses.AtParameters.WithConstants B R z K ι using ( module AtFormula )
      module Inference = Congruence.Inference using ( Witnesses; existential-density; existential-from-density; implication-elim; implication-intro; module Compiled )
      module Compiled = Inference.Compiled
      open Congruence public using ( Named )
      open Compiled using ( Forces )

      module AtFormula {n} (φ : Formula K (2 + n)) (η : Vec S n) (named : Named η) where

        private module Pools = Candidates.AtFormula φ η using ( Pool; pool-witness; supported-pool )

        Total : (t p : S) → Ω♯ (ℓ-suc ℓ)
        Total t p = ∀̃[ q ∶ S ] Below B R z q p ⇒̃
          (∀̃[ x ∶ S ] Name B x ⇒̃ (MemForce B R z q x t ⇒̃
            Conditions.Dense (Inference.Witnesses φ (x ∷ η)) q))

        Results : (C x p : S) → Ω♯ (ℓ-suc ℓ)
        Results C x p = ∃̄[ v ∶ S ] Name B v ∧̃ (MemForce B R z p v C ∧̃ Forces φ (v ∷ x ∷ η) p)

        Collects : (C t p : S) → Ω♯ (ℓ-suc ℓ)
        Collects C t p = ∀̃[ q ∶ S ] Below B R z q p ⇒̃
          (∀̃[ x ∶ S ] Name B x ⇒̃ (MemForce B R z q x t ⇒̃ Conditions.Dense (Results C x) q))

        private
          named-two : (v x : S) → ⟨ Name B v ⟩♯ → ⟨ Name B x ⟩♯ → Named (v ∷ x ∷ η)
          named-two v x hv hx zero = hv
          named-two v x hv hx (suc zero) = hx
          named-two v x hv hx (suc (suc i)) = named i

          body-along : (v x a p : S) → ⟨ Name B v ⟩♯ → ⟨ Name B x ⟩♯ → ⟨ Name B a ⟩♯
            → ⟨ Positive B z p ⟩♯ → ⟨ EqForce B R z p x a ⟩♯
            → Forces φ (v ∷ x ∷ η) p ≡ Forces φ (v ∷ a ∷ η) p
          body-along v x a p hv hx ha positive equal = Congruence.along φ (v ∷ x ∷ η) (v ∷ a ∷ η)
            (named-two v x hv hx) (named-two v a hv ha) p positive same
            where
            same : Congruence.Equated p (v ∷ x ∷ η) (v ∷ a ∷ η)
            same zero = Atomic.reflexive p v (fst positive) hv
            same (suc zero) = equal
            same (suc (suc i)) = Atomic.reflexive p (lookup i η) (fst positive) (named i)

        module OnSupport (t A : S) (htA : ⟨ t ∈ˢ A ⟩♯) (supported : ⟨ Support B A ⟩♯)
          (F : S) (pool : ⟨ Pools.Pool A F ⟩♯)
          (D : S) (bounded : ⟨ F ⊆ˢ D ⟩♯) (closed : ⟨ Support B D ⟩♯) where

          module Root = Roots.AtPool F D bounded closed (fst pool) using ( collectionRoot; witness-member; collection-root-name )
          collection-forcing : (b : S) → ⟨ Positive B z b ⟩♯ → ⟨ Total t b ⟩♯
            → ⟨ Collects (Root.collectionRoot b) t b ⟩♯
          collection-forcing b positive total q hq x hx member r hr = rec¬¬ target
            (λ { (s , children) → rec¬¬ target
              (λ { (a , weights) → rec¬¬ target
                (λ { (c , hs , entry , hsc , equal) → from-entry s a c hs entry hsc equal }) weights }) children })
            (snd member r hr)
            where
            C : S
            C = Root.collectionRoot b
            target : Ω♯ (ℓ-suc ℓ)
            target = ∃̄[ u ∶ S ] Below B R z u r ∧̃ Results C x u

            from-entry : (s a c : S) → ⟨ Below B R z s r ⟩♯ → ⟨ Entry a c t ⟩♯
              → ⟨ Entry s c R ⟩♯ → ⟨ EqForce B R z s x a ⟩♯ → ⟨ target ⟩♯
            from-entry s a c hs entry hsc equal = rec¬¬ target
              (λ { (u , hu , witnesses) → rec¬¬ target
                (λ { (w , hw , body) → map¬¬
                  (λ { (v , hvF , hv , selected) → u , Conditions.below-trans r s u (fst hr) hu hs ,
                    ∣ v , hv , root-member v hvF hv u hu ,
                      subst ⟨_⟩♯ (sym (body-along v x a u hv hx ha (fst hu , fst (snd hu))
                        (Atomic.equality-lower x a hx ha s u (fst hs) hu equal))) selected ∣¬¬ })
                  (Pools.pool-witness A F pool a u w (fst info) (fst hu) hw body) }) witnesses })
              (total s hsb a ha (Atomic.membership-entry s a t c (fst hs) ha (snd info) entry hsc)
                s (Conditions.below-refl s (fst hs) (fst (snd hs))))
              where
              info : ⟨ (a ∈ˢ A) ∧̃ (c ∈ˢ B) ⟩♯
              info = Names.support-entry B A t a c supported htA entry
              ha : ⟨ Name B a ⟩♯
              ha = ∣ A , fst info , supported ∣¬¬
              hsb : ⟨ Below B R z s b ⟩♯
              hsb = Conditions.below-trans b q s (fst positive)
                (Conditions.below-trans q r s (fst hq) hs hr) hq

              root-member : (v : S) → ⟨ v ∈ˢ F ⟩♯ → ⟨ Name B v ⟩♯ → (u : S)
                → ⟨ Below B R z u s ⟩♯ → ⟨ MemForce B R z u v C ⟩♯
              root-member v hvF hv u hu = Root.witness-member b v u (fst positive) (fst hu)
                (snd (snd (Conditions.below-trans b s u (fst positive) hu hsb))) hv
                ∣ v , hvF , Atomic.reflexive u v (fst hu) hv ∣¬¬

        abstract
          collection-name : (t b : S) → ⟨ Name B t ⟩♯ → ⟨ Positive B z b ⟩♯
            → ⟨ Total t b ⟩♯ → ⟨ ∃̄[ C ∶ S ] Name B C ∧̃ Collects C t b ⟩♯
          collection-name t b ht positive total = rec¬¬ (∃̄[ C ∶ S ] Name B C ∧̃ Collects C t b)
            (λ { (A , htA , supported) → rec¬¬ (∃̄[ C ∶ S ] Name B C ∧̃ Collects C t b)
              (λ { (F , pool , supports) → map¬¬
                (λ { (D , bounded , closed) → assemble A htA supported F pool D bounded closed }) supports })
              (Pools.supported-pool A) }) ht
            where
            assemble : (A : S) (htA : ⟨ t ∈ˢ A ⟩♯) (supported : ⟨ Support B A ⟩♯)
              (F : S) (pool : ⟨ Pools.Pool A F ⟩♯)
              (D : S) (bounded : ⟨ F ⊆ˢ D ⟩♯) (closed : ⟨ Support B D ⟩♯)
              → Σ[ C ∶ S ] ⟨ Name B C ∧̃ Collects C t b ⟩♯
            assemble A htA supported F pool D bounded closed = Actual.Root.collectionRoot b ,
              Actual.Root.collection-root-name b , Actual.collection-forcing b positive total
              where
              module Actual = OnSupport t A htA supported F pool D bounded closed using ( collection-forcing; module Root )
