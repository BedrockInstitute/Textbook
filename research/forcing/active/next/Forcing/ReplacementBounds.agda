{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.ReplacementBounds {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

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
import Forcing.FormulaRegularity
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
  private module Regularity = Forcing.FormulaRegularity.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( support-entry )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-trans )
    private module Atomic = Equality.AtOrder B R z order using ( reflexive; module Regularity )
    private module Roots = Collections.AtOrder B R z order using ( module AtPool )

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩♯) where

      private module Congruence = Congruences.AtOrder.WithConstants B R z order K ι constants using ( Equated; Named; along; module Inference )
      private module Formulas = Regularity.AtOrder.WithConstants B R z order K ι constants using ( regular )
      private module Logic = Regularity.AtOrder.Logic B R z order using ( module Regular )
      private module Candidates = Witnesses.AtParameters.WithConstants B R z K ι using ( module AtFormula )
      module Inference = Congruence.Inference using ( existential-density; existential-from-density; implication-elim; implication-intro; module Compiled )
      module Compiled = Inference.Compiled
      open Congruence public using ( Named )
      open Compiled using ( Forces )

      module AtFormula {n} (φ : Formula K (2 + n)) (η : Vec S n) (named : Named η) where

        private module Pools = Candidates.AtFormula φ η using ( Pool; pool-witness; supported-pool )

        Functional : S → Ω♯ (ℓ-suc ℓ)
        Functional b = ∀̃[ p ∶ S ] Below B R z p b ⇒̃
          (∀̃[ x ∶ S ] Name B x ⇒̃ (∀̃[ y ∶ S ] Name B y ⇒̃ (∀̃[ v ∶ S ] Name B v ⇒̃
            (Forces φ (y ∷ x ∷ η) p ⇒̃ (Forces φ (v ∷ x ∷ η) p ⇒̃ EqForce B R z p y v)))))

        ImageWitness : (t y p : S) → Ω♯ (ℓ-suc ℓ)
        ImageWitness t y p = ∃̄[ x ∶ S ] Name B x ∧̃ (MemForce B R z p x t ∧̃ Forces φ (y ∷ x ∷ η) p)

        Image : (t y p : S) → Ω♯ (ℓ-suc ℓ)
        Image t y p = Conditions.Dense (ImageWitness t y) p

        BoundedImage : (t C b : S) → Ω♯ (ℓ-suc ℓ)
        BoundedImage t C b = ∀̃[ p ∶ S ] Below B R z p b ⇒̃
          (∀̃[ y ∶ S ] Name B y ⇒̃ (Image t y p ⇒̃ MemForce B R z p y C))

        private
          named-two : (y x : S) → ⟨ Name B y ⟩♯ → ⟨ Name B x ⟩♯ → Named (y ∷ x ∷ η)
          named-two y x hy hx zero = hy
          named-two y x hy hx (suc zero) = hx
          named-two y x hy hx (suc (suc i)) = named i

          body-along : (y x a p : S) → ⟨ Name B y ⟩♯ → ⟨ Name B x ⟩♯ → ⟨ Name B a ⟩♯
            → ⟨ Positive B z p ⟩♯ → ⟨ EqForce B R z p x a ⟩♯
            → Forces φ (y ∷ x ∷ η) p ≡ Forces φ (y ∷ a ∷ η) p
          body-along y x a p hy hx ha positive equal = Congruence.along φ (y ∷ x ∷ η) (y ∷ a ∷ η)
            (named-two y x hy hx) (named-two y a hy ha) p positive same
            where
            same : Congruence.Equated p (y ∷ x ∷ η) (y ∷ a ∷ η)
            same zero = Atomic.reflexive p y (fst positive) hy
            same (suc zero) = equal
            same (suc (suc i)) = Atomic.reflexive p (lookup i η) (fst positive) (named i)

        module OnSupport (t A : S) (htA : ⟨ t ∈ˢ A ⟩♯) (supported : ⟨ Support B A ⟩♯)
          (F : S) (pool : ⟨ Pools.Pool A F ⟩♯)
          (D : S) (bounded : ⟨ F ⊆ˢ D ⟩♯) (closed : ⟨ Support B D ⟩♯) where

          module Root = Roots.AtPool F D bounded closed (fst pool) using ( collectionRoot; witness-member; collection-root-name )
          single-image-member : (b : S) → ⟨ Positive B z b ⟩♯ → ⟨ Functional b ⟩♯
            → (p x y : S) → ⟨ Below B R z p b ⟩♯ → ⟨ Name B x ⟩♯ → ⟨ Name B y ⟩♯
            → ⟨ MemForce B R z p x t ⟩♯ → ⟨ Forces φ (y ∷ x ∷ η) p ⟩♯
            → ⟨ MemForce B R z p y (Root.collectionRoot b) ⟩♯
          single-image-member b positive functional p x y hp hx hy member body =
            Atomic.Regularity.membership-dense y (Root.collectionRoot b) p (fst hp)
              (λ q hq → rec¬¬ (target q)
                (λ { (r , children) → rec¬¬ (target q)
                  (λ { (a , weights) → rec¬¬ (target q)
                    (λ { (c , hr , entry , hrc , equal) → follow q hq r a c hr entry equal }) weights }) children })
                (snd member q hq))
            where
            target : S → Ω♯ (ℓ-suc ℓ)
            target q = ∃̄[ r ∶ S ] Below B R z r q ∧̃ MemForce B R z r y (Root.collectionRoot b)

            follow : (q : S) → ⟨ Below B R z q p ⟩♯ → (r a c : S)
              → ⟨ Below B R z r q ⟩♯ → ⟨ Entry a c t ⟩♯ → ⟨ EqForce B R z r x a ⟩♯
              → ⟨ target q ⟩♯
            follow q hq r a c hr entry equal = map¬¬
              (λ { (v , hvF , hv , selected) → r , hr , Root.witness-member b y r
                (fst positive) (fst hr) (snd (snd hrb)) hy
                ∣ v , hvF , functional r hrb a ha y hy v hv body-a selected ∣¬¬ })
              (Pools.pool-witness A F pool a r y (fst info) (fst hr) hy body-a)
              where
              info : ⟨ (a ∈ˢ A) ∧̃ (c ∈ˢ B) ⟩♯
              info = Names.support-entry B A t a c supported htA entry
              ha : ⟨ Name B a ⟩♯
              ha = ∣ A , fst info , supported ∣¬¬
              hrp : ⟨ Below B R z r p ⟩♯
              hrp = Conditions.below-trans p q r (fst hp) hr hq
              hrb : ⟨ Below B R z r b ⟩♯
              hrb = Conditions.below-trans b p r (fst positive) hrp hp
              body-a : ⟨ Forces φ (y ∷ a ∷ η) r ⟩♯
              body-a = subst ⟨_⟩♯ (body-along y x a r hy hx ha (fst hr , fst (snd hr)) equal)
                (Logic.Regular.lower (Formulas.regular φ (y ∷ x ∷ η) (named-two y x hy hx)) p r (fst hp) hrp body)

          bounded-image : (b : S) → ⟨ Positive B z b ⟩♯ → ⟨ Functional b ⟩♯
            → ⟨ BoundedImage t (Root.collectionRoot b) b ⟩♯
          bounded-image b positive functional p hp y hy image =
            Atomic.Regularity.membership-dense y (Root.collectionRoot b) p (fst hp)
              (λ q hq → rec¬¬ (target q)
                (λ { (r , hr , found) → map¬¬
                  (λ { (x , hx , member , body) → r , hr , single-image-member b positive functional r x y
                    (Conditions.below-trans b p r (fst positive)
                      (Conditions.below-trans p q r (fst hp) hr hq) hp) hx hy member body }) found })
                (image q hq))
            where
            target : S → Ω♯ (ℓ-suc ℓ)
            target q = ∃̄[ r ∶ S ] Below B R z r q ∧̃ MemForce B R z r y (Root.collectionRoot b)

        abstract
          image-bound : (t b : S) → ⟨ Name B t ⟩♯ → ⟨ Positive B z b ⟩♯
            → ⟨ Functional b ⟩♯ → ⟨ ∃̄[ C ∶ S ] Name B C ∧̃ BoundedImage t C b ⟩♯
          image-bound t b ht positive functional = rec¬¬ (∃̄[ C ∶ S ] Name B C ∧̃ BoundedImage t C b)
            (λ { (A , htA , supported) → rec¬¬ (∃̄[ C ∶ S ] Name B C ∧̃ BoundedImage t C b)
              (λ { (F , pool , supports) → map¬¬
                (λ { (D , bounded , closed) → assemble A htA supported F pool D bounded closed }) supports })
              (Pools.supported-pool A) }) ht
            where
            assemble : (A : S) (htA : ⟨ t ∈ˢ A ⟩♯) (supported : ⟨ Support B A ⟩♯)
              (F : S) (pool : ⟨ Pools.Pool A F ⟩♯)
              (D : S) (bounded : ⟨ F ⊆ˢ D ⟩♯) (closed : ⟨ Support B D ⟩♯)
              → Σ[ C ∶ S ] ⟨ Name B C ∧̃ BoundedImage t C b ⟩♯
            assemble A htA supported F pool D bounded closed = Actual.Root.collectionRoot b ,
              Actual.Root.collection-root-name b , Actual.bounded-image b positive functional
              where
              module Actual = OnSupport t A htA supported F pool D bounded closed using ( bounded-image; module Root )
