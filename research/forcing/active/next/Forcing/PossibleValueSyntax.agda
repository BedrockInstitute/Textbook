{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.PossibleValueSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; ¬̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( KPair; kPairAt )
open import Forcing.CheckSyntax 𝒮 using ( Check; checkAt )
open import Forcing.AtomicSyntax 𝒮 using ( Below; MemForce; belowAt; memForceAt )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
import Forcing.ConditionOrder
import Forcing.AtomicRegularity
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Value : S → S → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Value B R z b f p x y = ∃̄[ a ∶ S ] ∃̄[ s ∶ S ]
  KPair a x y ∧̃ (Check b a s ∧̃ MemForce B R z p s f)

Collision : S → S → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Collision B R z b f X Y p = ∃̄[ x ∶ S ] ∃̄[ y ∶ S ] ∃̄[ v ∶ S ]
  (x ∈ˢ X) ∧̃ ((y ∈ˢ Y) ∧̃ ((v ∈ˢ Y) ∧̃
    (((y ≈ˢ v) ⇒̃ ⊥̃) ∧̃ (Value B R z b f p y x ∧̃ Value B R z b f p v x))))

Possible : S → S → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Possible B R z b f p y x = ∃̄[ q ∶ S ] Below B R z q p ∧̃ Value B R z b f q y x

private
  shift₂ : ∀ {n} → Fin n → Fin (suc (suc n))
  shift₂ i = suc (suc i)

  shift₃ : ∀ {n} → Fin n → Fin (suc (suc (suc n)))
  shift₃ i = suc (shift₂ i)

valueAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
valueAt B R z b f p x y = ∃̇ (∃̇
  (kPairAt (suc zero) (shift₂ x) (shift₂ y) ∧̇
    (checkAt (shift₂ b) (suc zero) zero ∧̇
      memForceAt (shift₂ B) (shift₂ R) (shift₂ z) (shift₂ p) zero (shift₂ f))))

collisionAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
collisionAt B R z b f X Y p = ∃̇ (∃̇ (∃̇
  ((var (suc (suc zero)) ∈̇ var (shift₃ X)) ∧̇
    ((var (suc zero) ∈̇ var (shift₃ Y)) ∧̇
      ((var zero ∈̇ var (shift₃ Y)) ∧̇
        ((¬̇ (var (suc zero) ≐ var zero)) ∧̇
          (valueAt (shift₃ B) (shift₃ R) (shift₃ z) (shift₃ b) (shift₃ f) (shift₃ p)
            (suc zero) (suc (suc zero)) ∧̇
           valueAt (shift₃ B) (shift₃ R) (shift₃ z) (shift₃ b) (shift₃ f) (shift₃ p)
            zero (suc (suc zero)))))))))

possibleAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
possibleAt B R z b f p y x = ∃̇
  (belowAt (suc B) (suc R) (suc z) zero (suc p) ∧̇
    valueAt (suc B) (suc R) (suc z) (suc b) (suc f) zero (suc y) (suc x))

value-reading : ∀ {n} (B R z b f p x y : Fin n) (γ : Vec S n)
  → (γ ⊨ valueAt B R z b f p x y) ≡ Value (lookup B γ) (lookup R γ) (lookup z γ)
    (lookup b γ) (lookup f γ) (lookup p γ) (lookup x γ) (lookup y γ)
value-reading B R z b f p x y γ = Ω♯≡ (λ h → h) (λ h → h)

collision-reading : ∀ {n} (B R z b f X Y p : Fin n) (γ : Vec S n)
  → (γ ⊨ collisionAt B R z b f X Y p) ≡ Collision (lookup B γ) (lookup R γ) (lookup z γ)
    (lookup b γ) (lookup f γ) (lookup X γ) (lookup Y γ) (lookup p γ)
collision-reading B R z b f X Y p γ = Ω♯≡ (λ h → h) (λ h → h)

possible-reading : ∀ {n} (B R z b f p y x : Fin n) (γ : Vec S n)
  → (γ ⊨ possibleAt B R z b f p y x) ≡ Possible (lookup B γ) (lookup R γ) (lookup z γ)
    (lookup b γ) (lookup f γ) (lookup p γ) (lookup y γ) (lookup x γ)
possible-reading B R z b f p y x γ = Ω♯≡ (λ h → h) (λ h → h)

module AtOrder (B R z : S) (order : ConditionOrder B R z) where

  private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Lower )
  private module Atomic = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-lower )

  value-lower : (b f x y : S) → ⟨ Conditions.Lower (λ p → Value B R z b f p x y) ⟩♯
  value-lower b f x y p q hp hq = map¬¬ (λ { (a , rest) → a , map¬¬
    (λ { (s , pair , checked , member) → s , pair , checked ,
      Atomic.membership-lower s f p q hp hq member }) rest })

  collision-lower : (b f X Y : S) → ⟨ Conditions.Lower (Collision B R z b f X Y) ⟩♯
  collision-lower b f X Y p q hp hq = map¬¬ (λ { (x , rest) → x , map¬¬
    (λ { (y , rest) → y , map¬¬ (λ { (v , hx , hy , hv , distinct , left , right) →
      v , hx , hy , hv , distinct , value-lower b f y x p q hp hq left ,
      value-lower b f v x p q hp hq right }) rest }) rest })
