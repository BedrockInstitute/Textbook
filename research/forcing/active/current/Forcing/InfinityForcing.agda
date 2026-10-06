{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.InfinityForcing {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Base.Classical using ( LEM )
open import Forcing.AxiomSyntax using ( emptyAt; successorAt; inductiveAt; infinitySentence )
import Forcing.CheckMembership
import Forcing.CheckFormulas
import Forcing.FormulaTransport
import Forcing.AtomicEquivalence
import Forcing.ConditionOrder
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Infinity 𝒮 using ( Successor; Inductive; HasInfinity )
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) (collect : HasCollection) (infinity : HasInfinity) where

  private module Members = Forcing.CheckMembership.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect using ( module AtOrder; module Checks )
  private module Formulas = Forcing.CheckFormulas.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect using ( module AtOrder )
  private module Congruences = Forcing.FormulaTransport.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Equality = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  module Checks = Members.Checks using ( check; check-name; checked )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Core = Members.AtOrder B R z order using ( member-density; witness-member )
    private module Forms = Formulas.AtOrder B R z order using ( empty-forcing; module AtNames )
    private module Congruence = Congruences.AtOrder.WithConstants B R z order ⊥₀ ⊥₀-rec ⊥₀-elim using ( Equated; Named; along; module Inference )
    private module Atomic = Equality.AtOrder B R z order using ( reflexive )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl; below-trans )
    module Inference = Congruence.Inference using ( Witnesses; existential-density; existential-from-density; implication-intro; module Clauses; module Compiled )
    module Compiled = Inference.Compiled
    open Compiled using ( Forces )

    private
      memberBody : Formula ⊥₀ 2
      memberBody = var zero ∈̇ var (suc zero)

      emptyBody : Formula ⊥₀ 2
      emptyBody = memberBody ∧̇ emptyAt zero

      successorBody : Formula ⊥₀ 3
      successorBody = (var zero ∈̇ var (suc (suc zero))) ∧̇ successorAt (suc zero) zero

      closedBody : Formula ⊥₀ 2
      closedBody = ∃̇ successorBody

      named-three : (u v w : S) → ⟨ Name B u ⟩ → ⟨ Name B v ⟩ → ⟨ Name B w ⟩
        → Congruence.Named (u ∷ v ∷ w ∷ [])
      named-three u v w hu hv hw zero = hu
      named-three u v w hu hv hw (suc zero) = hv
      named-three u v w hu hv hw (suc (suc zero)) = hw

      check-member : (b x I p : S) → ⟨ b ∈ˢ B ⟩ → ⟨ p ∈ˢ B ⟩ → ⟨ Entry p b R ⟩
        → ⟨ x ∈ˢ I ⟩ → ⟨ MemForce B R z p (Checks.check b x) (Checks.check b I) ⟩
      check-member b x I p hb hp hpb hx = Core.witness-member b I (Checks.check b x) p hb hp hpb
        (Checks.check-name B b x hb)
        ∣ x , hx , Atomic.reflexive p (Checks.check b x) hp (Checks.check-name B b x hb) ∣₁

      closed-witness : (lem : LEM ℓ) (b I a p x : S) → ⟨ b ∈ˢ B ⟩ → ⟨ Positive B z p ⟩
        → ⟨ Entry p b R ⟩ → ⟨ Name B a ⟩ → ⟨ Inductive I ⟩ → ⟨ x ∈ˢ I ⟩
        → ⟨ EqForce B R z p a (Checks.check b x) ⟩
        → ⟨ Inference.Witnesses successorBody (a ∷ Checks.check b I ∷ []) p ⟩
      closed-witness lem b I a p x hb positive hpb ha inductiveI hx equal = map₁
        (λ { (s , hs , successor) → Checks.check b s , Checks.check-name B b s hb , produce s hs successor })
        (snd inductiveI x hx)
        where
        W X : S
        W = Checks.check b I
        X = Checks.check b x
        hW : ⟨ Name B W ⟩
        hW = Checks.check-name B b I hb
        hX : ⟨ Name B X ⟩
        hX = Checks.check-name B b x hb

        produce : (s : S) → ⟨ s ∈ˢ I ⟩ → ⟨ Successor x s ⟩
          → ⟨ Forces successorBody (Checks.check b s ∷ a ∷ W ∷ []) p ⟩
        produce s hs successor = subst ⟨_⟩ (sym agreement)
          (subst ⟨_⟩ (sym (Inference.Clauses.conjunction-reading (var zero ∈̇ var (suc (suc zero)))
            (successorAt (suc zero) zero) right p))
          (subst ⟨_⟩ (sym (Compiled.mem-reading (var zero) (var (suc (suc zero))) right p))
            (check-member b s I p hb (fst positive) hpb hs) ,
          Forms.AtNames.successor-forcing right (suc zero) zero b x s refl refl
            lem p hb (fst positive) hpb successor))
          where
          V : S
          V = Checks.check b s
          hV : ⟨ Name B V ⟩
          hV = Checks.check-name B b s hb
          left right : Vec S 3
          left = V ∷ a ∷ W ∷ []
          right = V ∷ X ∷ W ∷ []
          same : Congruence.Equated p left right
          same zero = Atomic.reflexive p V (fst positive) hV
          same (suc zero) = equal
          same (suc (suc zero)) = Atomic.reflexive p W (fst positive) hW
          agreement : Forces successorBody left p ≡ Forces successorBody right p
          agreement = Congruence.along successorBody left right
            (named-three V a W hV ha hW) (named-three V X W hV hX hW) p positive same

      closed-forcing : (lem : LEM ℓ) (b I a p : S) → ⟨ b ∈ˢ B ⟩ → ⟨ p ∈ˢ B ⟩
        → ⟨ Entry p b R ⟩ → ⟨ Name B a ⟩ → ⟨ Inductive I ⟩
        → ⟨ MemForce B R z p a (Checks.check b I) ⟩
        → ⟨ Forces closedBody (a ∷ Checks.check b I ∷ []) p ⟩
      closed-forcing lem b I a p hb hp hpb ha inductiveI member =
        Inference.existential-from-density successorBody (a ∷ Checks.check b I ∷ []) p
          (λ q hq → map₁ (λ { (r , hr , found) → r , hr , rec₁
            ⟨ Inference.Witnesses successorBody (a ∷ Checks.check b I ∷ []) r ⟩isProp
            (λ { (x , hx , equal) → closed-witness lem b I a r x hb (fst hr , fst (snd hr))
              (ConditionOrder.transitive order r p b (fst hr) hp hb
                (snd (snd (Conditions.below-trans p q r hp hr hq))) hpb)
              ha inductiveI hx equal }) found }) (Core.member-density b I a p member q hq))

      empty-forcing : (b I p : S) → ⟨ b ∈ˢ B ⟩ → ⟨ p ∈ˢ B ⟩ → ⟨ Entry p b R ⟩
        → ⟨ Inductive I ⟩ → ⟨ Forces (∃̇ emptyBody) (Checks.check b I ∷ []) p ⟩
      empty-forcing b I p hb hp hpb inductiveI = rec₁
        ⟨ Forces (∃̇ emptyBody) (Checks.check b I ∷ []) p ⟩isProp
        (λ { (e , he , empty) → Inference.existential-from-density emptyBody (Checks.check b I ∷ []) p
          (λ q hq → ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) ,
            ∣ Checks.check b e , Checks.check-name B b e hb ,
              subst ⟨_⟩ (sym (Inference.Clauses.conjunction-reading memberBody (emptyAt zero)
                (Checks.check b e ∷ Checks.check b I ∷ []) q))
              (subst ⟨_⟩ (sym (Compiled.mem-reading (var zero) (var (suc zero))
                (Checks.check b e ∷ Checks.check b I ∷ []) q))
                (check-member b e I q hb (fst hq)
                  (ConditionOrder.transitive order q p b (fst hq) hp hb (snd (snd hq)) hpb) he) ,
              Forms.empty-forcing (Checks.check b e ∷ Checks.check b I ∷ []) zero b e q refl empty) ∣₁ ∣₁) })
        (fst inductiveI)

    abstract
      inductive-forcing : (lem : LEM ℓ) (b I p : S) → ⟨ b ∈ˢ B ⟩ → ⟨ p ∈ˢ B ⟩
        → ⟨ Entry p b R ⟩ → ⟨ Inductive I ⟩
        → ⟨ Forces (inductiveAt zero) (Checks.check b I ∷ []) p ⟩
      inductive-forcing lem b I p hb hp hpb inductiveI = subst ⟨_⟩
        (sym (Inference.Clauses.conjunction-reading (∃̇ emptyBody) (∀̇∈ (var zero) closedBody)
          (Checks.check b I ∷ []) p))
        (empty-forcing b I p hb hp hpb inductiveI ,
        subst ⟨_⟩ (sym (Inference.Clauses.bounded-universal-reading (var zero) closedBody
          (Checks.check b I ∷ []) p
          ∙ Inference.Clauses.universal-reading (memberBody ⇒̇ closedBody) (Checks.check b I ∷ []) p))
          (λ a ha → Inference.implication-intro memberBody closedBody (a ∷ Checks.check b I ∷ []) p
            (λ q hq member → closed-forcing lem b I a q hb (fst hq)
              (ConditionOrder.transitive order q p b (fst hq) hp hb (snd (snd hq)) hpb) ha inductiveI
              (subst ⟨_⟩ (Compiled.mem-reading (var zero) (var (suc zero)) (a ∷ Checks.check b I ∷ []) q) member))))

      infinity-forcing : (lem : LEM ℓ) (p : S) → ⟨ Forces infinitySentence [] p ⟩
      infinity-forcing lem p = Inference.existential-from-density (inductiveAt zero) [] p
        (λ q hq → ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) , map₁
          (λ { (I , inductiveI) → Checks.check q I , Checks.check-name B q I (fst hq) ,
            inductive-forcing lem q I q (fst hq) (fst hq) (ConditionOrder.reflexive order q (fst hq)) inductiveI })
          infinity ∣₁)
