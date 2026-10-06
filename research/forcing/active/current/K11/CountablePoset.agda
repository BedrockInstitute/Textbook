{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module K11.CountablePoset {ℓ} (𝒮 : ZFStructureₕ ℓ) (lem : LEM ℓ)
  (enumeration : ℕ → ZFStructure.S 𝒮)
  (covers : (x : ZFStructure.S 𝒮) → ∥ Σ[ n ∶ ℕ ] (enumeration n ≡ x) ∥₁)
  (carrier : ZFStructure.S 𝒮) where

open import FOL.ZFStructure using ( module hPropView )
open import L.WellOrder.Base {ℓ} using ( natOrder; module HostLeast )
open import Cubical.Data.Nat using ( +-comm )

open hPropView 𝒮 using ( S; _∈ˢ_ )
private module Search = HostLeast natOrder using ( leastOf )

Condition : Type ℓ
Condition = Σ[ p ∶ S ] ⟨ p ∈ˢ carrier ⟩

module WithOrder (_≤_ : Condition → Condition → hProp ℓ)
  (reflexive : (p : Condition) → ⟨ p ≤ p ⟩)
  (transitive : (p q r : Condition) → ⟨ p ≤ q ⟩ → ⟨ q ≤ r ⟩ → ⟨ p ≤ r ⟩)
  (base : Condition) where

  condition : ℕ → Condition
  condition n with lem (enumeration n ∈ˢ carrier)
  ... | yes h = enumeration n , h
  ... | no _ = base

  condition-at : (n : ℕ) (h : ⟨ enumeration n ∈ˢ carrier ⟩)
    → condition n ≡ (enumeration n , h)
  condition-at n h with lem (enumeration n ∈ˢ carrier)
  ... | yes _ = Σ≡Prop (λ x → ⟨ x ∈ˢ carrier ⟩isProp) refl
  ... | no nh = ⊥₀-rec (nh h)

  condition-covers : (p : Condition)
    → ∥ Σ[ n ∶ ℕ ] (condition n ≡ p) ∥₁
  condition-covers (p , hp) = map₁ (λ { (n , hn) → n
    , condition-at n (subst (λ x → ⟨ x ∈ˢ carrier ⟩) (sym hn) hp)
      ∙ Σ≡Prop (λ x → ⟨ x ∈ˢ carrier ⟩isProp) hn }) (covers p)

  Dense : S → hProp ℓ
  Dense d = ∀[ p ∶ Condition ] ∃[ q ∶ Condition ]
    (q ≤ p) ⊓ (fst q ∈ˢ d)

  carrier-dense : ⟨ Dense carrier ⟩
  carrier-dense p = ∣ p , reflexive p , snd p ∣₁

  dense : ℕ → S
  dense n with lem (Dense (enumeration n))
  ... | yes _ = enumeration n
  ... | no _ = carrier

  dense-at : (n : ℕ) → ⟨ Dense (enumeration n) ⟩ → dense n ≡ enumeration n
  dense-at n h with lem (Dense (enumeration n))
  ... | yes _ = refl
  ... | no nh = ⊥₀-rec (nh h)

  dense-valid : (n : ℕ) → ⟨ Dense (dense n) ⟩
  dense-valid n with lem (Dense (enumeration n))
  ... | yes h = h
  ... | no _ = carrier-dense

  candidate : ℕ → Condition → ℕ → hProp ℓ
  candidate n p j = (condition j ≤ p) ⊓ (fst (condition j) ∈ˢ dense n)

  candidates : (n : ℕ) (p : Condition)
    → ∥ Σ[ j ∶ ℕ ] ⟨ candidate n p j ⟩ ∥₁
  candidates n p = rec₁ squash₁ (λ { (q , hq) → map₁
    (λ { (j , hj) → j , subst
      (λ r → ⟨ (r ≤ p) ⊓ (fst r ∈ˢ dense n) ⟩) (sym hj) hq })
      (condition-covers q) }) (dense-valid n p)

  step-index : (n : ℕ) (p : Condition)
    → Σ[ j ∶ ℕ ] ⟨ candidate n p j ⟩
  step-index n p = fst result , fst (snd result)
    where
    result = Search.leastOf lem (candidate n p) (candidates n p)

  step : ℕ → Condition → Condition
  step n p = condition (fst (step-index n p))

  step-spec : (n : ℕ) (p : Condition)
    → ⟨ (step n p ≤ p) ⊓ (fst (step n p) ∈ˢ dense n) ⟩
  step-spec n p = snd (step-index n p)

  chain : ℕ → Condition
  chain zero = base
  chain (suc n) = step n (chain n)

  chain-below : (k n : ℕ) → ⟨ chain (k + n) ≤ chain n ⟩
  chain-below zero n = reflexive (chain n)
  chain-below (suc k) n = transitive _ _ _
    (fst (step-spec (k + n) (chain (k + n)))) (chain-below k n)

  generic : Condition → hProp ℓ
  generic p = (∥ Σ[ n ∶ ℕ ] ⟨ chain n ≤ p ⟩ ∥₁) , squash₁

  inhabited : ∥ Σ[ p ∶ Condition ] ⟨ generic p ⟩ ∥₁
  inhabited = ∣ base , ∣ zero , reflexive base ∣₁ ∣₁

  upward : (p q : Condition) → ⟨ generic p ⟩ → ⟨ p ≤ q ⟩ → ⟨ generic q ⟩
  upward p q hp hpq = map₁
    (λ { (n , hn) → n , transitive _ _ _ hn hpq }) hp

  directed : (p q : Condition) → ⟨ generic p ⟩ → ⟨ generic q ⟩
    → ∥ Σ[ r ∶ Condition ] (⟨ generic r ⟩ × ⟨ r ≤ p ⟩ × ⟨ r ≤ q ⟩) ∥₁
  directed p q hp hq = rec₁ squash₁ (λ { (m , hm) → map₁
    (λ { (n , hn) → chain (m + n)
      , ∣ m + n , reflexive _ ∣₁
      , transitive _ _ _ (subst (λ j → ⟨ chain j ≤ chain m ⟩)
          (+-comm n m) (chain-below n m)) hm
      , transitive _ _ _ (chain-below m n) hn }) hq }) hp

  meets : (d : S) → ⟨ Dense d ⟩
    → ∥ Σ[ p ∶ Condition ] (⟨ generic p ⟩ × ⟨ fst p ∈ˢ d ⟩) ∥₁
  meets d hd = rec₁ squash₁ (λ { (n , hn) →
    ∣ chain (suc n) , ∣ suc n , reflexive _ ∣₁
      , subst (λ x → ⟨ fst (chain (suc n)) ∈ˢ x ⟩)
          (dense-at n (subst (λ x → ⟨ Dense x ⟩) (sym hn) hd) ∙ hn)
          (snd (step-spec n (chain n))) ∣₁ }) (covers d)
