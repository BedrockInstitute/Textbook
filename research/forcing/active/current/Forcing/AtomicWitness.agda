{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.AtomicWitness {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; _∧̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce; belowAt; eqForceAt )
open import Forcing.AtomicLocality 𝒮 using ( OrientedEq; EqWitness; EqMatch )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Definability 𝒮 using ( Defined; from-reading; defined-disjunction )
import Forcing.AtomicEquivalence
import Forcing.Names
import Forcing.ConditionOrder

open hPropView 𝒮
open At S id using ( _⊨_ )

Witness : Bool → S → S → S → S → S → S → hProp ℓ
Witness k B R z p s t = ∃[ a ∶ S ] ∃[ b ∶ S ]
  Entry a b t ⊓ (Entry p b R ⊓ OrientedEq k B R z p s a)

Bad : Bool → S → S → S → S → S → S → hProp ℓ
Bad k B R z p s t = ∃[ a ∶ S ] ∃[ b ∶ S ]
  Entry a b s ⊓ (Entry p b R ⊓
    (∀[ q ∶ S ] Below B R z q p ⇒ (Witness k B R z q a t ⇒ ⊥ {ℓ})))

private
  shift₂ : ∀ {n} → Fin n → Fin (suc (suc n))
  shift₂ i = suc (suc i)

  shift₃ : ∀ {n} → Fin n → Fin (suc (suc (suc n)))
  shift₃ i = suc (shift₂ i)

orientedEqAt : ∀ {n} → Bool → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
orientedEqAt false B R z p s a = eqForceAt B R z p s a
orientedEqAt true B R z p s a = eqForceAt B R z p a s

witnessAt : ∀ {n} → Bool → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
witnessAt k B R z p s t = ∃̇ (∃̇
  (entryAt (suc zero) zero (shift₂ t) ∧̇
    (entryAt (shift₂ p) zero (shift₂ R) ∧̇
      orientedEqAt k (shift₂ B) (shift₂ R) (shift₂ z) (shift₂ p) (shift₂ s) (suc zero))))

witness-reading : ∀ {n} (k : Bool) (B R z p s t : Fin n) (γ : Vec S n)
  → (γ ⊨ witnessAt k B R z p s t)
    ≡ Witness k (lookup B γ) (lookup R γ) (lookup z γ) (lookup p γ) (lookup s γ) (lookup t γ)
witness-reading false B R z p s t γ = refl
witness-reading true B R z p s t γ = refl

badAt : ∀ {n} → Bool → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
badAt k B R z p s t = ∃̇ (∃̇
  (entryAt (suc zero) zero (shift₂ s) ∧̇
    (entryAt (shift₂ p) zero (shift₂ R) ∧̇ ∀̇
      (belowAt (shift₃ B) (shift₃ R) (shift₃ z) zero (shift₃ p) ⇒̇
        (witnessAt k (shift₃ B) (shift₃ R) (shift₃ z) zero (suc (suc zero)) (shift₃ t) ⇒̇ ⊥̇)))))

bad-reading : ∀ {n} (k : Bool) (B R z p s t : Fin n) (γ : Vec S n)
  → (γ ⊨ badAt k B R z p s t)
    ≡ Bad k (lookup B γ) (lookup R γ) (lookup z γ) (lookup p γ) (lookup s γ) (lookup t γ)
bad-reading false B R z p s t γ = refl
bad-reading true B R z p s t γ = refl

private
  i₀ i₁ i₂ i₃ i₄ i₅ : Fin 6
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))
  i₅ = suc (suc (suc (suc (suc zero))))

defined-witness : (k : Bool) (B R z s t : S) → Defined (λ p → Witness k B R z p s t)
defined-witness k B R z s t = from-reading (λ p → Witness k B R z p s t)
  (unary schema (s ∷ t ∷ z ∷ R ∷ B ∷ []))
  (λ p → unary-reading schema (s ∷ t ∷ z ∷ R ∷ B ∷ []) p
    ∙ witness-reading k i₅ i₄ i₃ i₀ i₁ i₂ (p ∷ s ∷ t ∷ z ∷ R ∷ B ∷ []))
  where
  schema = witnessAt k i₅ i₄ i₃ i₀ i₁ i₂

defined-bad : (k : Bool) (B R z s t : S) → Defined (λ p → Bad k B R z p s t)
defined-bad k B R z s t = from-reading (λ p → Bad k B R z p s t)
  (unary schema (s ∷ t ∷ z ∷ R ∷ B ∷ []))
  (λ p → unary-reading schema (s ∷ t ∷ z ∷ R ∷ B ∷ []) p
    ∙ bad-reading k i₅ i₄ i₃ i₀ i₁ i₂ (p ∷ s ∷ t ∷ z ∷ R ∷ B ∷ []))
  where
  schema = badAt k i₅ i₄ i₃ i₀ i₁ i₂

defined-counterexample : (B R z s t : S)
  → Defined (λ p → Bad false B R z p s t ⊔ Bad true B R z p t s)
defined-counterexample B R z s t = defined-disjunction
  (λ p → Bad false B R z p s t) (λ p → Bad true B R z p t s)
  (defined-bad false B R z s t) (defined-bad true B R z t s)

expanded-witness : (k : Bool) (B R z q p s t : S)
  → ⟨ Below B R z q p ⟩ → ⟨ Witness k B R z q s t ⟩ → ⟨ EqWitness k B R z p s t ⟩
expanded-witness k B R z q p s t hq = map₁
  (λ { (a , hb) → q , ∣ a , map₁ (λ { (b , hab , hqb , he) → b , hq , hab , hqb , he }) hb ∣₁ })

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Equality = Equivalence.AtOrder B R z order using ( unfold; symmetric; equality-lower; membership-entry )
    module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; Neg; Lower; below-refl )
    open Conditions using ( Dense; Neg; Lower; below-refl )
    open ConditionOrder order using ( transitive )

    oriented-to-equality : (k : Bool) (p s a : S) → ⟨ Name B s ⟩ → ⟨ Name B a ⟩
      → ⟨ OrientedEq k B R z p s a ⟩ → ⟨ EqForce B R z p s a ⟩
    oriented-to-equality false p s a hs ha he = he
    oriented-to-equality true p s a hs ha he = Equality.symmetric p a s ha hs he

    equality-to-oriented : (k : Bool) (p s a : S) → ⟨ Name B s ⟩ → ⟨ Name B a ⟩
      → ⟨ EqForce B R z p s a ⟩ → ⟨ OrientedEq k B R z p s a ⟩
    equality-to-oriented false p s a hs ha he = he
    equality-to-oriented true p s a hs ha he = Equality.symmetric p s a hs ha he

    private
      oriented-lower : (k : Bool) (s a : S) → ⟨ Name B s ⟩ → ⟨ Name B a ⟩
        → ⟨ Lower (λ p → OrientedEq k B R z p s a) ⟩
      oriented-lower false s a hs ha = Equality.equality-lower s a hs ha
      oriented-lower true s a hs ha = Equality.equality-lower a s ha hs

    witness-lower : (k : Bool) (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → ⟨ Lower (λ p → Witness k B R z p s t) ⟩
    witness-lower k s t hs ht p q hp hq = map₁ (λ { (a , hb) → a , map₁
      (λ { (b , hab , hpb , he) → b , hab ,
        transitive q p b (fst hq) hp (snd (Names.name-entry B t a b ht hab)) (snd (snd hq)) hpb ,
        oriented-lower k s a hs (fst (Names.name-entry B t a b ht hab)) p q hp hq he }) hb })

    membership-density : (k : Bool) (s t p : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → ⟨ MemForce B R z p s t ⟩ → ⟨ Dense (λ q → Witness k B R z q s t) p ⟩
    membership-density k s t p hs ht h q hq = rec₁ Target-isProp
      (λ { (r , ha) → rec₁ Target-isProp (λ { (a , hb) → map₁
        (λ { (b , hr , hab , hrb , he) → r , hr , ∣ a , ∣ b , hab , hrb ,
          equality-to-oriented k r s a hs (fst (Names.name-entry B t a b ht hab)) he ∣₁ ∣₁ }) hb }) ha })
      (snd h q hq)
      where
      Target = ∃[ r ∶ S ] Below B R z r q ⊓ Witness k B R z r s t
      Target-isProp = ⟨ Target ⟩isProp

    witness-membership : (k : Bool) (s t p : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → ⟨ p ∈ˢ B ⟩ → ⟨ Witness k B R z p s t ⟩ → ⟨ MemForce B R z p s t ⟩
    witness-membership k s t p hs ht hp h = hp , λ q hq → map₁
      (λ { (a , hb) → q , ∣ a , map₁ (λ { (b , hab , hqb , he) → b ,
        below-refl q (fst hq) (fst (snd hq)) , hab , hqb ,
        oriented-to-equality k q s a hs (fst (Names.name-entry B t a b ht hab)) he }) hb ∣₁ })
      (witness-lower k s t hs ht p q hp hq h)

    negative-bad-dense : (lem : LEM ℓ) (s t p : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → ⟨ Neg (λ q → EqForce B R z q s t) p ⟩
      → ⟨ Dense (λ q → Bad false B R z q s t ⊔ Bad true B R z q t s) p ⟩
    negative-bad-dense lem s t p hs ht negative q hq with lem
      (∃[ r ∶ S ] Below B R z r q ⊓ (Bad false B R z r s t ⊔ Bad true B R z r t s))
    ... | yes found = found
    ... | no absent = ⊥*-rec (negative q hq
      (subst ⟨_⟩ (sym (Equality.unfold q s t hs ht))
        (fst hq , matching false s t (λ r h → ∣ inl h ∣₁) ,
          matching true t s (λ r h → ∣ inr h ∣₁))))
      where
      matching : (k : Bool) (u v : S)
        → ((r : S) → ⟨ Bad k B R z r u v ⟩ → ⟨ Bad false B R z r s t ⊔ Bad true B R z r t s ⟩)
        → ⟨ EqMatch k B R z q u v ⟩
      matching k u v include a b hab r hr hrb with lem (EqWitness k B R z r a v)
      ... | yes witness = witness
      ... | no missing = ⊥₀-rec (absent ∣ r , hr , include r ∣ a , ∣ b , hab , hrb ,
        (λ w hw hW → ⊥₀-rec (missing (expanded-witness k B R z w r a v hw hW))) ∣₁ ∣₁ ∣₁)
