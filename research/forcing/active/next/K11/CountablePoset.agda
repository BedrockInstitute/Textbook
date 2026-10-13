{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯; isSheaf )
open import FOL.ZFStructure using ( ZFStructure )
open import Forcing.Stable using ( _∧̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )

module K11.CountablePoset {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) (describesHost : isSheaf (ℓ-suc ℓ) (ZFStructure.S 𝒮))
  (enumeration : ℕ → ZFStructure.S 𝒮)
  (covers : (x : ZFStructure.S 𝒮) → ⟨ ¬¬♯ (Σ[ n ∶ ℕ ] (enumeration n ≡ x)) ⟩♯)
  (carrier : ZFStructure.S 𝒮) where

open import Base.DoubleNegationSheaf using ( sepSheaf; isSheafΣnull; caseSheaf; caseSheaf-yes; caseSheaf-no )
open import Base.InternalClassical using ( Stable≡; sheaf→extraction )
open import Cubical.Data.Nat using ( +-comm )
open import Cubical.Data.Nat.Order using ( _<_; <-wellfounded )
open import Cubical.Foundations.HLevels using ( isSetΣSndProp )
open import Cubical.Induction.WellFounded using ( module WFI )
import Cubical.Data.Nat.Order as NatOrder

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

Condition : Type (ℓ-suc ℓ)
Condition = Σ[ p ∶ S ] ⟨ p ∈ˢ carrier ⟩♯

private
  sheafC : isSheaf (ℓ-suc ℓ) Condition
  sheafC = isSheafΣnull describesHost (λ p → fst (p ∈ˢ carrier)) (λ p → snd (p ∈ˢ carrier))

  stableC : Stable≡ Condition
  stableC c c' nn = sepSheaf sheafC ((c ≡ c') , isSetΣSndProp (ZFStructure.isSetS 𝒮) (λ x → snd (fst (x ∈ˢ carrier))) c c') nn c c' (λ e → e)

  Least : (ℕ → Ω♯ (ℓ-suc ℓ)) → ℕ → Type (ℓ-suc ℓ)
  Least P j = ⟨ P j ⟩♯ × ((k : ℕ) → ⟨ P k ⟩♯ → k < j → ⊥₀)

  least : (P : ℕ → Ω♯ (ℓ-suc ℓ)) → ⟨ ¬¬♯ (Σ[ j ∶ ℕ ] ⟨ P j ⟩♯) ⟩♯ → ⟨ ¬¬♯ (Σ[ j ∶ ℕ ] Least P j) ⟩♯
  least P = rec¬¬ goal λ { (j , pj) → WFI.induction <-wellfounded step j pj }
    where
    goal : Ω♯ (ℓ-suc ℓ)
    goal = ¬¬♯ (Σ[ j ∶ ℕ ] Least P j)
    step : (j : ℕ) → ((k : ℕ) → k < j → ⟨ P k ⟩♯ → ⟨ goal ⟩♯) → ⟨ P j ⟩♯ → ⟨ goal ⟩♯
    step j ih pj = byCases (¬¬♯ (Σ[ k ∶ ℕ ] ((k < j) × ⟨ P k ⟩♯))) goal
      (rec¬¬ goal λ { (k , k<j , pk) → ih k k<j pk })
      (λ nq → ∣ j , pj , (λ k pk k<j → ⊥*-rec (nq ∣ k , k<j , pk ∣¬¬)) ∣¬¬)

module WithOrder (_≤_ : Condition → Condition → Ω♯ (ℓ-suc ℓ))
  (reflexive : (p : Condition) → ⟨ p ≤ p ⟩♯)
  (transitive : (p q r : Condition) → ⟨ p ≤ q ⟩♯ → ⟨ q ≤ r ⟩♯ → ⟨ p ≤ r ⟩♯)
  (base : Condition) where

  condition : ℕ → Condition
  condition n = caseSheaf (fst (enumeration n ∈ˢ carrier)) sheafC (λ h → enumeration n , h) (λ _ → base)

  condition-at : (n : ℕ) (h : ⟨ enumeration n ∈ˢ carrier ⟩♯)
    → condition n ≡ (enumeration n , h)
  condition-at n h = caseSheaf-yes (fst (enumeration n ∈ˢ carrier)) sheafC _ _ h

  condition-covers : (p : Condition) → ⟨ ¬¬♯ (Σ[ n ∶ ℕ ] (condition n ≡ p)) ⟩♯
  condition-covers (p , hp) = map¬¬ (λ { (n , hn) → n
    , condition-at n (subst (λ x → ⟨ x ∈ˢ carrier ⟩♯) (sym hn) hp)
      ∙ Σ≡Prop (λ x → snd (fst (x ∈ˢ carrier))) hn }) (covers p)

  Dense : S → Ω♯ (ℓ-suc ℓ)
  Dense d = ∀̃[ p ∶ Condition ] ∃̄[ q ∶ Condition ] (q ≤ p) ∧̃ (fst q ∈ˢ d)

  carrier-dense : ⟨ Dense carrier ⟩♯
  carrier-dense p = ∣ p , reflexive p , snd p ∣¬¬

  dense : ℕ → S
  dense n = caseSheaf (fst (Dense (enumeration n))) describesHost (λ _ → enumeration n) (λ _ → carrier)

  dense-at : (n : ℕ) → ⟨ Dense (enumeration n) ⟩♯ → dense n ≡ enumeration n
  dense-at n h = caseSheaf-yes (fst (Dense (enumeration n))) describesHost _ _ h

  dense-valid : (n : ℕ) → ⟨ Dense (dense n) ⟩♯
  dense-valid n = byCases (Dense (enumeration n)) (Dense (dense n))
    (λ h → subst (λ x → ⟨ Dense x ⟩♯) (sym (dense-at n h)) h)
    (λ nh → subst (λ x → ⟨ Dense x ⟩♯) (sym (caseSheaf-no (fst (Dense (enumeration n))) describesHost _ _ λ h → ⊥*-rec (nh h))) carrier-dense)

  candidate : ℕ → Condition → ℕ → Ω♯ (ℓ-suc ℓ)
  candidate n p j = (condition j ≤ p) ∧̃ (fst (condition j) ∈ˢ dense n)

  candidates : (n : ℕ) (p : Condition) → ⟨ ¬¬♯ (Σ[ j ∶ ℕ ] ⟨ candidate n p j ⟩♯) ⟩♯
  candidates n p = rec¬¬ target (λ { (q , hq) → map¬¬
    (λ { (j , hj) → j , subst (λ r → ⟨ (r ≤ p) ∧̃ (fst r ∈ˢ dense n) ⟩♯) (sym hj) hq })
      (condition-covers q) }) (dense-valid n p)
    where
    target : Ω♯ (ℓ-suc ℓ)
    target = ¬¬♯ (Σ[ j ∶ ℕ ] ⟨ candidate n p j ⟩♯)

  private
    least-unique : (P : ℕ → Ω♯ (ℓ-suc ℓ)) (j j' : ℕ) → Least P j → Least P j' → j ≡ j'
    least-unique P j j' lj lj' with j NatOrder.≟ j'
    ... | NatOrder.lt h = ⊥₀-rec (snd lj' j (fst lj) h)
    ... | NatOrder.eq e = e
    ... | NatOrder.gt h = ⊥₀-rec (snd lj j' (fst lj') h)

    Steps : ℕ → Condition → Condition → Ω♯ (ℓ-suc ℓ)
    Steps n p c = ¬¬♯ (Σ[ j ∶ ℕ ] (Least (candidate n p) j × (condition j ≡ c)))

    unique : (n : ℕ) (p c c' : Condition) → ⟨ Steps n p c ⟩♯ → ⟨ Steps n p c' ⟩♯ → c ≡ c'
    unique n p c c' s s' = stableC c c' λ ne → s (rec₁ isProp⊥ λ u → s' (rec₁ isProp⊥ λ u' → ne (both u u')))
      where
      Data : Condition → Type (ℓ-suc ℓ)
      Data e = Σ[ j ∶ ℕ ] (Least (candidate n p) j × (condition j ≡ e))
      both : Data c → Data c' → c ≡ c'
      both (j , lj , e) (j' , lj' , e') = sym e ∙ cong condition (least-unique (candidate n p) j j' lj lj') ∙ e'

    exists : (n : ℕ) (p : Condition) → ⟨ ∃̄[ c ∶ Condition ] Steps n p c ⟩♯
    exists n p = map¬¬ (λ { (j , lj) → condition j , ∣ j , lj , refl ∣¬¬ }) (least (candidate n p) (candidates n p))

  opaque
    stepData : (n : ℕ) (p : Condition) → Σ[ c ∶ Condition ] ⟨ Steps n p c ⟩♯
    stepData n p = sheaf→extraction Condition sheafC (Steps n p) (unique n p) (exists n p)

  step : ℕ → Condition → Condition
  step n p = fst (stepData n p)

  step-spec : (n : ℕ) (p : Condition) → ⟨ (step n p ≤ p) ∧̃ (fst (step n p) ∈ˢ dense n) ⟩♯
  step-spec n p = rec¬¬ spec
    (λ u → subst (λ c → ⟨ (c ≤ p) ∧̃ (fst c ∈ˢ dense n) ⟩♯) (u .snd .snd) (u .snd .fst .fst)) (snd (stepData n p))
    where
    spec : Ω♯ (ℓ-suc ℓ)
    spec = (step n p ≤ p) ∧̃ (fst (step n p) ∈ˢ dense n)

  chain : ℕ → Condition
  chain zero = base
  chain (suc n) = step n (chain n)

  chain-below : (k n : ℕ) → ⟨ chain (k + n) ≤ chain n ⟩♯
  chain-below zero n = reflexive (chain n)
  chain-below (suc k) n = transitive _ _ _
    (fst (step-spec (k + n) (chain (k + n)))) (chain-below k n)

  generic : Condition → Ω♯ (ℓ-suc ℓ)
  generic p = ¬¬♯ (Σ[ n ∶ ℕ ] ⟨ chain n ≤ p ⟩♯)

  inhabited : ⟨ ¬¬♯ (Σ[ p ∶ Condition ] ⟨ generic p ⟩♯) ⟩♯
  inhabited = ∣ base , ∣ zero , reflexive base ∣¬¬ ∣¬¬

  upward : (p q : Condition) → ⟨ generic p ⟩♯ → ⟨ p ≤ q ⟩♯ → ⟨ generic q ⟩♯
  upward p q hp hpq = map¬¬ (λ { (n , hn) → n , transitive _ _ _ hn hpq }) hp

  directed : (p q : Condition) → ⟨ generic p ⟩♯ → ⟨ generic q ⟩♯
    → ⟨ ¬¬♯ (Σ[ r ∶ Condition ] (⟨ generic r ⟩♯ × ⟨ r ≤ p ⟩♯ × ⟨ r ≤ q ⟩♯)) ⟩♯
  directed p q hp hq = rec¬¬ target (λ { (m , hm) → map¬¬
    (λ { (n , hn) → chain (m + n)
      , ∣ m + n , reflexive _ ∣¬¬
      , transitive _ _ _ (subst (λ j → ⟨ chain j ≤ chain m ⟩♯)
          (+-comm n m) (chain-below n m)) hm
      , transitive _ _ _ (chain-below m n) hn }) hq }) hp
    where
    target : Ω♯ (ℓ-suc ℓ)
    target = ¬¬♯ (Σ[ r ∶ Condition ] (⟨ generic r ⟩♯ × ⟨ r ≤ p ⟩♯ × ⟨ r ≤ q ⟩♯))

  meets : (d : S) → ⟨ Dense d ⟩♯
    → ⟨ ¬¬♯ (Σ[ p ∶ Condition ] (⟨ generic p ⟩♯ × ⟨ fst p ∈ˢ d ⟩♯)) ⟩♯
  meets d hd = map¬¬ (λ { (n , hn) →
    chain (suc n) , ∣ suc n , reflexive _ ∣¬¬
      , subst (λ x → ⟨ fst (chain (suc n)) ∈ˢ x ⟩♯)
          (dense-at n (subst (λ x → ⟨ Dense x ⟩♯) (sym hn) hd) ∙ hn)
          (snd (step-spec n (chain n))) }) (covers d)
