{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺; ⟨_⟩♯; isSheaf; ∥_∥♯[_] )
open import FOL.ZFStructure using ( ZFStructure )

module K11.CountablePoset {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) (sheafS : isSheaf ℓ (ZFStructure.S 𝒮))
  (nr : NullResizing ℓ)
  (enumeration : ℕ → ZFStructure.S 𝒮)
  (covers : (x : ZFStructure.S 𝒮) → ∥ Σ[ n ∶ ℕ ] (enumeration n ≡ x) ∥♯[ ℓ ])
  (carrier : ZFStructure.S 𝒮) where

open import Base.DoubleNegationSheaf
  using ( isNull; ∥_∥♯ₚ[_]; ∣_∣♯; null∥∥♯; rec♯; map♯; recΩ; sepSheaf; isSheafΣnull; caseSheaf; caseSheaf-yes; caseSheaf-no
        ; extract; module Connectives )
open import Base.ResizedLEM using ( module Classical )
open import L.WellOrder.Base {ℓ} using ( natOrder; IsLeast; leastExists )
open import Cubical.Foundations.Equiv using ( invEq; equivFun )
open import Cubical.Data.Nat using ( +-comm )
open import Cubical.Foundations.HLevels using ( isSetΣSndProp )
import Cubical.Data.Nat.Order as NatOrder

open ZFStructure 𝒮 using ( S; _∈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open Classical nr using ( byCases )

Condition : Type (ℓ-suc ℓ)
Condition = Σ[ p ∶ S ] ⟨ p ∈ˢ carrier ⟩♯

private
  sheafC : isSheaf ℓ Condition
  sheafC = isSheafΣnull sheafS (λ p → fst (p ∈ˢ carrier)) (λ p → snd (p ∈ˢ carrier))

  module Case {ℓy} {Y : Type ℓy} (sY : isSheaf ℓ Y) (Q : Ω♯⁺ ℓ) (f : ⟨ Q ⟩♯ → Y) (g : (⟨ Q ⟩♯ → ⊥₀) → Y) where
    private
      R = nr (Q .fst) (Q .snd)

    value : Y
    value = caseSheaf (R .fst) sY (λ r → f (invEq (R .snd) r)) (λ n → g λ q → n (equivFun (R .snd) q))

    yes : (q : ⟨ Q ⟩♯) → value ≡ f q
    yes q = caseSheaf-yes (R .fst) sY _ _ (equivFun (R .snd) q) ∙ cong f (Q .fst .snd _ _)

    no : (n : ⟨ Q ⟩♯ → ⊥₀) → value ≡ g n
    no n = caseSheaf-no (R .fst) sY _ _ (λ r → n (invEq (R .snd) r)) ∙ cong g (isPropΠ (λ _ → isProp⊥) _ _)

module WithOrder (_≤_ : Condition → Condition → Ω♯⁺ ℓ)
  (reflexive : (p : Condition) → ⟨ p ≤ p ⟩♯)
  (transitive : (p q r : Condition) → ⟨ p ≤ q ⟩♯ → ⟨ q ≤ r ⟩♯ → ⟨ p ≤ r ⟩♯)
  (base : Condition) where

  private module Member (n : ℕ) = Case sheafC (enumeration n ∈ˢ carrier) (λ h → enumeration n , h) (λ _ → base) using ( value; yes )

  condition : ℕ → Condition
  condition n = Member.value n

  condition-at : (n : ℕ) (h : ⟨ enumeration n ∈ˢ carrier ⟩♯)
    → condition n ≡ (enumeration n , h)
  condition-at n h = Member.yes n h

  condition-covers : (p : Condition) → ∥ Σ[ n ∶ ℕ ] (condition n ≡ p) ∥♯[ ℓ ]
  condition-covers (p , hp) = map♯ (λ { (n , hn) → n
    , condition-at n (subst (λ x → ⟨ x ∈ˢ carrier ⟩♯) (sym hn) hp)
      ∙ Σ≡Prop (λ x → snd (fst (x ∈ˢ carrier))) hn }) (covers p)

  Dense : S → Ω♯⁺ ℓ
  Dense d = ∀̃[ p ∶ Condition ] ∃̃[ q ∶ Condition ] (q ≤ p) ∧̃ (fst q ∈ˢ d)

  carrier-dense : ⟨ Dense carrier ⟩♯
  carrier-dense p = ∣ p , reflexive p , snd p ∣♯

  private module Densify (n : ℕ) = Case sheafS (Dense (enumeration n)) (λ _ → enumeration n) (λ _ → carrier) using ( value; yes; no )

  dense : ℕ → S
  dense n = Densify.value n

  dense-at : (n : ℕ) → ⟨ Dense (enumeration n) ⟩♯ → dense n ≡ enumeration n
  dense-at n h = Densify.yes n h

  dense-valid : (n : ℕ) → ⟨ Dense (dense n) ⟩♯
  dense-valid n = byCases (Dense (enumeration n) .fst) (Dense (dense n) .fst) (Dense (dense n) .snd)
    (λ h → subst (λ x → ⟨ Dense x ⟩♯) (sym (dense-at n h)) h)
    (λ nh → subst (λ x → ⟨ Dense x ⟩♯) (sym (Densify.no n λ h → nh h)) carrier-dense)

  candidate : ℕ → Condition → ℕ → Ω♯⁺ ℓ
  candidate n p j = (condition j ≤ p) ∧̃ (fst (condition j) ∈ˢ dense n)

  candidates : (n : ℕ) (p : Condition) → ∥ Σ[ j ∶ ℕ ] ⟨ candidate n p j ⟩♯ ∥♯[ ℓ ]
  candidates n p = recΩ target (λ { (q , hq) → map♯
    (λ { (j , hj) → j , subst (λ r → ⟨ (r ≤ p) ∧̃ (fst r ∈ˢ dense n) ⟩♯) (sym hj) hq })
      (condition-covers q) }) (dense-valid n p)
    where
    target : Ω♯⁺ ℓ
    target = ∥ Σ[ j ∶ ℕ ] ⟨ candidate n p j ⟩♯ ∥♯ₚ[ ℓ ] , null∥∥♯ _

  private
    least-unique : (P : ℕ → Ω♯⁺ ℓ) (j j' : ℕ) → IsLeast natOrder P j → IsLeast natOrder P j' → j ≡ j'
    least-unique P j j' lj lj' with j NatOrder.≟ j'
    ... | NatOrder.lt h = ⊥₀-rec (snd lj' j (fst lj) (lift h))
    ... | NatOrder.eq e = e
    ... | NatOrder.gt h = ⊥₀-rec (snd lj j' (fst lj') (lift h))

    Steps : ℕ → Condition → Condition → hProp (ℓ-suc ℓ)
    Steps n p c = ∥ Σ[ j ∶ ℕ ] (IsLeast natOrder (candidate n p) j × (condition j ≡ c)) ∥♯ₚ[ ℓ ]

    pathC : Condition → Condition → hProp (ℓ-suc ℓ)
    pathC c c' = (c ≡ c') , isSetΣSndProp (ZFStructure.isSetS 𝒮) (λ x → snd (fst (x ∈ˢ carrier))) c c'

    unique : (n : ℕ) (p c c' : Condition) → ⟨ Steps n p c ⟩ → ⟨ Steps n p c' ⟩ → c ≡ c'
    unique n p c c' s s' = rec♯ (pathC c c') nullC (λ u → rec♯ (pathC c c') nullC (both u) s') s
      where
      nullC : isNull ℓ (pathC c c')
      nullC P d = sepSheaf sheafC P d c c'
      Data : Condition → Type (ℓ-suc ℓ)
      Data e = Σ[ j ∶ ℕ ] (IsLeast natOrder (candidate n p) j × (condition j ≡ e))
      both : Data c → Data c' → c ≡ c'
      both (j , lj , e) (j' , lj' , e') = sym e ∙ cong condition (least-unique (candidate n p) j j' lj lj') ∙ e'

    exists : (n : ℕ) (p : Condition) → ∥ Σ[ c ∶ Condition ] ⟨ Steps n p c ⟩ ∥♯[ ℓ ]
    exists n p = map♯ (λ { (j , lj) → condition j , ∣ j , lj , refl ∣♯ })
      (leastExists natOrder (λ Q → byCases Q (∥ ⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩ ∥♯ₚ[ ℓ ]) (null∥∥♯ _) (λ q → ∣ inl q ∣♯) (λ nq → ∣ inr nq ∣♯))
        (candidate n p) (candidates n p))

  opaque
    stepData : (n : ℕ) (p : Condition) → Σ[ c ∶ Condition ] ⟨ Steps n p c ⟩
    stepData n p = extract sheafC (Steps n p) (λ _ → null∥∥♯ _) (unique n p) (exists n p)

  step : ℕ → Condition → Condition
  step n p = fst (stepData n p)

  step-spec : (n : ℕ) (p : Condition) → ⟨ (step n p ≤ p) ∧̃ (fst (step n p) ∈ˢ dense n) ⟩♯
  step-spec n p = rec♯ (fst spec) (snd spec)
    (λ u → subst (λ c → ⟨ (c ≤ p) ∧̃ (fst c ∈ˢ dense n) ⟩♯) (u .snd .snd) (u .snd .fst .fst)) (snd (stepData n p))
    where
    spec : Ω♯⁺ ℓ
    spec = (step n p ≤ p) ∧̃ (fst (step n p) ∈ˢ dense n)

  chain : ℕ → Condition
  chain zero = base
  chain (suc n) = step n (chain n)

  chain-below : (k n : ℕ) → ⟨ chain (k + n) ≤ chain n ⟩♯
  chain-below zero n = reflexive (chain n)
  chain-below (suc k) n = transitive _ _ _
    (fst (step-spec (k + n) (chain (k + n)))) (chain-below k n)

  generic : Condition → Ω♯⁺ ℓ
  generic p = ∥ Σ[ n ∶ ℕ ] ⟨ chain n ≤ p ⟩♯ ∥♯ₚ[ ℓ ] , null∥∥♯ _

  inhabited : ∥ Σ[ p ∶ Condition ] ⟨ generic p ⟩♯ ∥♯[ ℓ ]
  inhabited = ∣ base , ∣ zero , reflexive base ∣♯ ∣♯

  upward : (p q : Condition) → ⟨ generic p ⟩♯ → ⟨ p ≤ q ⟩♯ → ⟨ generic q ⟩♯
  upward p q hp hpq = map♯ (λ { (n , hn) → n , transitive _ _ _ hn hpq }) hp

  directed : (p q : Condition) → ⟨ generic p ⟩♯ → ⟨ generic q ⟩♯
    → ∥ Σ[ r ∶ Condition ] (⟨ generic r ⟩♯ × ⟨ r ≤ p ⟩♯ × ⟨ r ≤ q ⟩♯) ∥♯[ ℓ ]
  directed p q hp hq = recΩ target (λ { (m , hm) → map♯
    (λ { (n , hn) → chain (m + n)
      , ∣ m + n , reflexive _ ∣♯
      , transitive _ _ _ (subst (λ j → ⟨ chain j ≤ chain m ⟩♯)
          (+-comm n m) (chain-below n m)) hm
      , transitive _ _ _ (chain-below m n) hn }) hq }) hp
    where
    target : Ω♯⁺ ℓ
    target = ∥ Σ[ r ∶ Condition ] (⟨ generic r ⟩♯ × ⟨ r ≤ p ⟩♯ × ⟨ r ≤ q ⟩♯) ∥♯ₚ[ ℓ ] , null∥∥♯ _

  meets : (d : S) → ⟨ Dense d ⟩♯
    → ∥ Σ[ p ∶ Condition ] (⟨ generic p ⟩♯ × ⟨ fst p ∈ˢ d ⟩♯) ∥♯[ ℓ ]
  meets d hd = map♯ (λ { (n , hn) →
    chain (suc n) , ∣ suc n , reflexive _ ∣♯
      , subst (λ x → ⟨ fst (chain (suc n)) ∈ˢ x ⟩♯)
          (dense-at n (subst (λ x → ⟨ Dense x ⟩♯) (sym hn) hd) ∙ hn)
          (snd (step-spec n (chain n))) }) (covers d)
