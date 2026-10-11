{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )
open import Base.Resizing using ( NullResizing )

module Forcing.AtomicWitness {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( Ω♯⁺≡; ⟨_⟩♯; ∣_∣♯; map♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; _∧̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce; belowAt; eqForceAt )
open import Forcing.AtomicLocality 𝒮 using ( OrientedEq; EqWitness; EqMatch )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.ClassicalSheaf using ( byCases♯ )
import Forcing.AtomicEquivalence
import Forcing.Names
import Forcing.ConditionOrder

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

Witness : Bool → S → S → S → S → S → S → Ω♯⁺ ℓ
Witness k B R z p s t = ∃̃[ a ∶ S ] ∃̃[ b ∶ S ]
  Entry a b t ∧̃ (Entry p b R ∧̃ OrientedEq k B R z p s a)

Bad : Bool → S → S → S → S → S → S → Ω♯⁺ ℓ
Bad k B R z p s t = ∃̃[ a ∶ S ] ∃̃[ b ∶ S ]
  Entry a b s ∧̃ (Entry p b R ∧̃
    (∀̃[ q ∶ S ] Below B R z q p ⇒̃ (Witness k B R z q a t ⇒̃ ⊥̃)))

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
witness-reading false B R z p s t γ = Ω♯⁺≡ (λ h → h) (λ h → h)
witness-reading true B R z p s t γ = Ω♯⁺≡ (λ h → h) (λ h → h)

badAt : ∀ {n} → Bool → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
badAt k B R z p s t = ∃̇ (∃̇
  (entryAt (suc zero) zero (shift₂ s) ∧̇
    (entryAt (shift₂ p) zero (shift₂ R) ∧̇ ∀̇
      (belowAt (shift₃ B) (shift₃ R) (shift₃ z) zero (shift₃ p) ⇒̇
        (witnessAt k (shift₃ B) (shift₃ R) (shift₃ z) zero (suc (suc zero)) (shift₃ t) ⇒̇ ⊥̇)))))

bad-reading : ∀ {n} (k : Bool) (B R z p s t : Fin n) (γ : Vec S n)
  → (γ ⊨ badAt k B R z p s t)
    ≡ Bad k (lookup B γ) (lookup R γ) (lookup z γ) (lookup p γ) (lookup s γ) (lookup t γ)
bad-reading false B R z p s t γ = Ω♯⁺≡ (λ h → h) (λ h → h)
bad-reading true B R z p s t γ = Ω♯⁺≡ (λ h → h) (λ h → h)

expanded-witness : (k : Bool) (B R z q p s t : S)
  → ⟨ Below B R z q p ⟩♯ → ⟨ Witness k B R z q s t ⟩♯ → ⟨ EqWitness k B R z p s t ⟩♯
expanded-witness k B R z q p s t hq = map♯
  (λ { (a , hb) → q , ∣ a , map♯ (λ { (b , hab , hqb , he) → b , hq , hab , hqb , he }) hb ∣♯ })

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̃ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Equality = Equivalence.AtOrder B R z order using ( unfold; symmetric; equality-lower; membership-entry )
    module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; Neg; Lower; below-refl )
    open Conditions using ( Dense; Neg; Lower; below-refl )
    open ConditionOrder order using ( transitive )

    oriented-to-equality : (k : Bool) (p s a : S) → ⟨ Name B s ⟩♯ → ⟨ Name B a ⟩♯
      → ⟨ OrientedEq k B R z p s a ⟩♯ → ⟨ EqForce B R z p s a ⟩♯
    oriented-to-equality false p s a hs ha he = he
    oriented-to-equality true p s a hs ha he = Equality.symmetric p a s ha hs he

    equality-to-oriented : (k : Bool) (p s a : S) → ⟨ Name B s ⟩♯ → ⟨ Name B a ⟩♯
      → ⟨ EqForce B R z p s a ⟩♯ → ⟨ OrientedEq k B R z p s a ⟩♯
    equality-to-oriented false p s a hs ha he = he
    equality-to-oriented true p s a hs ha he = Equality.symmetric p s a hs ha he

    private
      oriented-lower : (k : Bool) (s a : S) → ⟨ Name B s ⟩♯ → ⟨ Name B a ⟩♯
        → ⟨ Lower (λ p → OrientedEq k B R z p s a) ⟩♯
      oriented-lower false s a hs ha = Equality.equality-lower s a hs ha
      oriented-lower true s a hs ha = Equality.equality-lower a s ha hs

    witness-lower : (k : Bool) (s t : S) → ⟨ Name B s ⟩♯ → ⟨ Name B t ⟩♯
      → ⟨ Lower (λ p → Witness k B R z p s t) ⟩♯
    witness-lower k s t hs ht p q hp hq = map♯ (λ { (a , hb) → a , map♯
      (λ { (b , hab , hpb , he) → b , hab ,
        transitive q p b (fst hq) hp (snd (Names.name-entry B t a b ht hab)) (snd (snd hq)) hpb ,
        oriented-lower k s a hs (fst (Names.name-entry B t a b ht hab)) p q hp hq he }) hb })

    membership-density : (k : Bool) (s t p : S) → ⟨ Name B s ⟩♯ → ⟨ Name B t ⟩♯
      → ⟨ MemForce B R z p s t ⟩♯ → ⟨ Dense (λ q → Witness k B R z q s t) p ⟩♯
    membership-density k s t p hs ht h q hq = recΩ Target
      (λ { (r , ha) → recΩ Target (λ { (a , hb) → map♯
        (λ { (b , hr , hab , hrb , he) → r , hr , ∣ a , ∣ b , hab , hrb ,
          equality-to-oriented k r s a hs (fst (Names.name-entry B t a b ht hab)) he ∣♯ ∣♯ }) hb }) ha })
      (snd h q hq)
      where
      Target = ∃̃[ r ∶ S ] Below B R z r q ∧̃ Witness k B R z r s t

    witness-membership : (k : Bool) (s t p : S) → ⟨ Name B s ⟩♯ → ⟨ Name B t ⟩♯
      → ⟨ p ∈ˢ B ⟩♯ → ⟨ Witness k B R z p s t ⟩♯ → ⟨ MemForce B R z p s t ⟩♯
    witness-membership k s t p hs ht hp h = hp , λ q hq → map♯
      (λ { (a , hb) → q , ∣ a , map♯ (λ { (b , hab , hqb , he) → b ,
        below-refl q (fst hq) (fst (snd hq)) , hab , hqb ,
        oriented-to-equality k q s a hs (fst (Names.name-entry B t a b ht hab)) he }) hb ∣♯ })
      (witness-lower k s t hs ht p q hp hq h)

    negative-bad-dense : (nr : NullResizing ℓ) (s t p : S) → ⟨ Name B s ⟩♯ → ⟨ Name B t ⟩♯
      → ⟨ Neg (λ q → EqForce B R z q s t) p ⟩♯
      → ⟨ Dense (λ q → Bad false B R z q s t ∨̃ Bad true B R z q t s) p ⟩♯
    negative-bad-dense nr s t p hs ht negative q hq = byCases♯ nr Target Target (λ found → found)
      λ absent → ⊥*-rec (negative q hq
        (subst ⟨_⟩♯ (sym (Equality.unfold q s t hs ht))
          (fst hq , matching absent false s t (λ r h → ∣ inl h ∣♯) ,
            matching absent true t s (λ r h → ∣ inr h ∣♯))))
      where
      Target = ∃̃[ r ∶ S ] Below B R z r q ∧̃ (Bad false B R z r s t ∨̃ Bad true B R z r t s)
      matching : ⟨ ¬̃ Target ⟩♯ → (k : Bool) (u v : S)
        → ((r : S) → ⟨ Bad k B R z r u v ⟩♯ → ⟨ Bad false B R z r s t ∨̃ Bad true B R z r t s ⟩♯)
        → ⟨ EqMatch k B R z q u v ⟩♯
      matching absent k u v include a b hab r hr hrb = byCases♯ nr (EqWitness k B R z r a v)
        (EqWitness k B R z r a v) (λ witness → witness)
        λ missing → ⊥*-rec (absent ∣ r , hr , include r ∣ a , ∣ b , hab , hrb ,
          (λ w hw hW → missing (expanded-witness k B R z w r a v hw hW)) ∣♯ ∣♯ ∣♯)
