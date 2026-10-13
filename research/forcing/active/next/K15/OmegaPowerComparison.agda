{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )

module K15.OmegaPowerComparison {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure )
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯; Ω♯≡; ∣_∣♯ )
import FOL.ZFModel
open import V.Description using ( ∈→; ∈←; ≈→; ≈← )
open import V.Constructions {ℓ} Ω♯r using ( ω )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ; L≡ )
open import L.Axioms.Infinity {ℓ} Ω♯r using ( ω-specL; ωʟ )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( numeralL )
open import L.Model {ℓ} using ( L⊨Basic )
open import Compatibility.CardinalSyntax 𝒮̄ʟ using ( ⋀; ⋁; isSuccOf; isInductive; isOmega; isPowerSet )
open import FOL.ZFStructure using ( stableTruth )
open import Forcing.Stable using ( ¬¬♯; ⊥̃; _∧̃_; _⇒̃_; rec¬¬; ∣_∣¬¬; strong→weak )

open ZFStructure 𝒮̄ʟ using ( S; _∈ˢ_; _≈ˢ_ )
open FOL.ZFModel 𝒮̄ʟ stableTruth using ( ℩; ℩-spec; PowerSet; module isBasicModel )
open isBasicModel (L⊨Basic Ω♯r) using ( extensional; numeral-zero; numeral-suc )

ωʟ-fst : fst ωʟ ≡ ω
ωʟ-fst = refl

private
  ω-in : (n : ℕ) → ⟨ numeralL n ∈ˢ ωʟ ⟩♯
  ω-in n = ∈← (subst ⟨_⟩♯ (sym (ω-specL (numeralL n))) ∣ lift n , refl ∣♯)

  ω-out : (x : S) → ⟨ x ∈ˢ ωʟ ⟩♯ → ⟨ ¬¬♯ (Σ[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] (fst x ≡ fst (numeralL (lower n)))) ⟩♯
  ω-out x x∈ω = strong→weak (subst ⟨_⟩♯ (ω-specL x) (∈→ x∈ω))

  numeral-succ : (n : ℕ) → ⟨ isSuccOf (numeralL (suc n)) (numeralL n) ⟩♯
  numeral-succ n =
      numeral-suc n (numeralL n) .snd ∣ inr (≈← refl) ∣¬¬
    , ( (λ z z∈n → numeral-suc n z .snd ∣ inl z∈n ∣¬¬)
      , (λ z → numeral-suc n z .fst) )

  omega-inductive : ⟨ isInductive ωʟ ⟩♯
  omega-inductive = zero-member , successor-closed
    where
    zero-member : ⟨ ⋁ S (λ e → (e ∈ˢ ωʟ) ∧̃ (⋀ S (λ w → (w ∈ˢ e) ⇒̃ ⊥̃))) ⟩♯
    zero-member = ∣ numeralL zero
      , ω-in zero
      , (λ w w∈zero → ⊥₀-rec (numeral-zero w w∈zero)) ∣¬¬

    successor-closed : ⟨ ⋀ S (λ x → (x ∈ˢ ωʟ) ⇒̃ (⋁ S (λ y → (y ∈ˢ ωʟ) ∧̃ (isSuccOf y x)))) ⟩♯
    successor-closed x x∈ω = rec¬¬ (target x) step (ω-out x x∈ω)
      where
      target : S → Ω♯ (ℓ-suc ℓ)
      target t = ⋁ S (λ y → (y ∈ˢ ωʟ) ∧̃ (isSuccOf y t))

      step : Σ[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] (fst x ≡ fst (numeralL (lower n))) → ⟨ target x ⟩♯
      step (n , x≡n) = subst (λ t → ⟨ target t ⟩♯) (sym (L≡ {x} {numeralL (lower n)} x≡n))
        ∣ numeralL (suc (lower n))
        , ω-in (suc (lower n))
        , numeral-succ (lower n) ∣¬¬

  empty-in-inductive : (i : S) → ⟨ isInductive i ⟩♯ → ⟨ numeralL zero ∈ˢ i ⟩♯
  empty-in-inductive i ind = rec¬¬ (numeralL zero ∈ˢ i) take-empty (ind .fst)
    where
    take-empty : Σ[ e ∶ S ] (⟨ e ∈ˢ i ⟩♯ × ((w : S) → ⟨ w ∈ˢ e ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯))
               → ⟨ numeralL zero ∈ˢ i ⟩♯
    take-empty (e , e∈i , empty-e) = subst (λ t → ⟨ t ∈ˢ i ⟩♯) e≡zero e∈i
      where
      e≡zero : e ≡ numeralL zero
      e≡zero = extensional (λ z → Ω♯≡
        (λ z∈e → ⊥*-rec (empty-e z z∈e))
        (λ z∈zero → ⊥₀-rec (numeral-zero z z∈zero)))

  successor-in-inductive : (i : S) → ⟨ isInductive i ⟩♯ → (n : ℕ)
    → ⟨ numeralL n ∈ˢ i ⟩♯ → ⟨ numeralL (suc n) ∈ˢ i ⟩♯
  successor-in-inductive i ind n n∈i =
    rec¬¬ (numeralL (suc n) ∈ˢ i) take-successor (ind .snd (numeralL n) n∈i)
    where
    take-successor : Σ[ y ∶ S ] (⟨ y ∈ˢ i ⟩♯ × ⟨ isSuccOf y (numeralL n) ⟩♯)
                   → ⟨ numeralL (suc n) ∈ˢ i ⟩♯
    take-successor (y , y∈i , succ-y) = subst (λ t → ⟨ t ∈ˢ i ⟩♯) y≡succ y∈i
      where
      cases : (z : S) → ⟨ z ∈ˢ numeralL n ⟩♯ ⊎ ⟨ z ≈ˢ numeralL n ⟩♯ → ⟨ z ∈ˢ y ⟩♯
      cases z (inl z∈n) = succ-y .snd .fst z z∈n
      cases z (inr z≡n) = subst (λ t → ⟨ t ∈ˢ y ⟩♯) (sym (L≡ {z} {numeralL n} (≈→ z≡n))) (succ-y .fst)

      y≡succ : y ≡ numeralL (suc n)
      y≡succ = extensional (λ z → Ω♯≡
        (λ z∈y → numeral-suc n z .snd (succ-y .snd .snd z z∈y))
        (λ z∈succ → rec¬¬ (z ∈ˢ y) (cases z) (numeral-suc n z .fst z∈succ)))

  numeral-in-inductive : (i : S) → ⟨ isInductive i ⟩♯ → (n : ℕ) → ⟨ numeralL n ∈ˢ i ⟩♯
  numeral-in-inductive i ind zero = empty-in-inductive i ind
  numeral-in-inductive i ind (suc n) =
    successor-in-inductive i ind n (numeral-in-inductive i ind n)

  omega-minimal : ⟨ ⋀ S (λ i → (isInductive i) ⇒̃ (⋀ S (λ v → (v ∈ˢ ωʟ) ⇒̃ (v ∈ˢ i)))) ⟩♯
  omega-minimal i ind v v∈ω = rec¬¬ (v ∈ˢ i) take-numeral (ω-out v v∈ω)
    where
    take-numeral : Σ[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] (fst v ≡ fst (numeralL (lower n))) → ⟨ v ∈ˢ i ⟩♯
    take-numeral (n , v≡n) = subst (λ t → ⟨ t ∈ˢ i ⟩♯) (sym (L≡ {v} {numeralL (lower n)} v≡n))
      (numeral-in-inductive i ind (lower n))

ωʟ-isOmega : ⟨ isOmega ωʟ ⟩♯
ωʟ-isOmega = omega-inductive , omega-minimal

isOmega-pins : (w : S) → ⟨ isOmega w ⟩♯ → fst w ≡ ω
isOmega-pins w w-isOmega = cong fst (extensional {a = w} {b = ωʟ} (λ x → Ω♯≡
  (λ x∈w → w-isOmega .snd ωʟ omega-inductive x x∈w)
  (λ x∈ω → omega-minimal w (w-isOmega .fst) x x∈ω)))

module Power (hasPower : PowerSet) where

  𝒫 : S → S
  𝒫 a = ℩ (hasPower a)

  power-isPowerSet : (a : S) → ⟨ isPowerSet (𝒫 a) a ⟩♯
  power-isPowerSet a x =
      (λ x∈power → subst ⟨_⟩♯ (℩-spec (hasPower a) x) x∈power)
    , (λ x⊆a → subst ⟨_⟩♯ (sym (℩-spec (hasPower a) x)) x⊆a)

  isPowerSet-pins : (p a : S) → ⟨ isPowerSet p a ⟩♯ → ⟨ p ≈ˢ 𝒫 a ⟩♯
  isPowerSet-pins p a p-isPower = ≈← (cong fst (extensional {a = p} {b = 𝒫 a} (λ x → Ω♯≡
    (λ x∈p → subst ⟨_⟩♯ (sym (℩-spec (hasPower a) x)) (p-isPower x .fst x∈p))
    (λ x∈power → p-isPower x .snd (subst ⟨_⟩♯ (℩-spec (hasPower a) x) x∈power)))))
