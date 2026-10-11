{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )

module Compatibility.ForcingNotion {ℓ : Level} where

open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; map♯; recΩ; module Connectives )
open import Forcing.ClassicalSheaf using ( byCases♯ )
open Connectives {ℓ} {ℓ-suc ℓ}

Ω : Type (ℓ-suc (ℓ-suc ℓ))
Ω = Ω♯⁺ ℓ

⋀ : (A : Type (ℓ-suc ℓ)) → (A → Ω) → Ω
⋀ A P = ∀̃[ x ∶ A ] P x

⋁ : (A : Type (ℓ-suc ℓ)) → (A → Ω) → Ω
⋁ A P = ∃̃[ x ∶ A ] P x

record ForcingNotion : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    Cond     : Type (ℓ-suc ℓ)
    isSetC   : isSet Cond
    _≼_      : Cond → Cond → Ω
    ≼-refl   : (p : Cond) → ⟨ p ≼ p ⟩♯
    ≼-trans  : {p q r : Cond} → ⟨ p ≼ q ⟩♯ → ⟨ q ≼ r ⟩♯ → ⟨ p ≼ r ⟩♯
    nonempty : ∥ Cond ∥♯[ ℓ ]

  infix 20 _≼_


module Structure (𝔓 : ForcingNotion) where

  open ForcingNotion 𝔓 public

  Sub : Type (ℓ-suc (ℓ-suc ℓ))
  Sub = Cond → Ω

  infix 20 _∈ᴾ_
  _∈ᴾ_ : Cond → Sub → Ω
  p ∈ᴾ D = D p

  compatible : Cond → Cond → Ω
  compatible p q = ⋁ Cond (λ r → (r ≼ p) ∧̃ (r ≼ q))

  compatibleData : Cond → Cond → Type (ℓ-suc ℓ)
  compatibleData p q = Σ[ r ∶ Cond ] (⟨ r ≼ p ⟩♯ × ⟨ r ≼ q ⟩♯)

  witness : {p q : Cond} → compatibleData p q → ⟨ compatible p q ⟩♯
  witness d = ∣ d ∣♯

  incompatible : Cond → Cond → Ω
  incompatible p q = compatible p q ⇒̃ ⊥̃

  infix 20 _⊆ᴾ_
  _⊆ᴾ_ : Sub → Sub → Ω
  D ⊆ᴾ E = ⋀ Cond (λ p → (p ∈ᴾ D) ⇒̃ (p ∈ᴾ E))

  infix 25 ↓_
  ↓_ : Sub → Sub
  ↓ D = λ q → ⋁ Cond (λ p → (p ∈ᴾ D) ∧̃ (q ≼ p))

  infix 25 ↓ᶜ_
  ↓ᶜ_ : Cond → Sub
  ↓ᶜ p = λ q → q ≼ p

  dense : Sub → Ω
  dense D = ⋀ Cond (λ q → ⋁ Cond (λ p → (p ∈ᴾ D) ∧̃ (p ≼ q)))

  denseBelow : Cond → Sub → Ω
  denseBelow r D = ⋀ Cond (λ q → (q ≼ r) ⇒̃ ⋁ Cond (λ p → (p ∈ᴾ D) ∧̃ (p ≼ q)))

  predense : Sub → Ω
  predense D = ⋀ Cond (λ q → ⋁ Cond (λ p → (p ∈ᴾ D) ∧̃ compatible p q))

  antichain : Sub → Ω
  antichain A = ⋀ Cond (λ p → ⋀ Cond (λ q →
    ((p ∈ᴾ A) ∧̃ ((q ∈ᴾ A) ∧̃ compatible p q)) ⇒̃ (∥ p ≡ q ∥♯ₚ[ ℓ ] , null∥∥♯ _)))

  positive : Sub → Ω
  positive U = ⋁ Cond (λ q → q ∈ᴾ U)

  record isFilter (G : Sub) : Type (ℓ-suc ℓ) where
    field
      inhabited : ⟨ positive G ⟩♯
      upward    : (p q : Cond) → ⟨ p ∈ᴾ G ⟩♯ → ⟨ p ≼ q ⟩♯ → ⟨ q ∈ᴾ G ⟩♯
      directed  : (p q : Cond) → ⟨ p ∈ᴾ G ⟩♯ → ⟨ q ∈ᴾ G ⟩♯
                → ⟨ ⋁ Cond (λ r → (r ∈ᴾ G) ∧̃ ((r ≼ p) ∧̃ (r ≼ q))) ⟩♯

  compatible-refl : (p : Cond) → ⟨ compatible p p ⟩♯
  compatible-refl p = ∣ p , ≼-refl p , ≼-refl p ∣♯

  compatible-sym : (p q : Cond) → ⟨ compatible p q ⟩♯ → ⟨ compatible q p ⟩♯
  compatible-sym p q = map♯ λ { (r , r≼p , r≼q) → r , r≼q , r≼p }

  ≼-compatible : (p q : Cond) → ⟨ p ≼ q ⟩♯ → ⟨ compatible p q ⟩♯
  ≼-compatible p q p≼q = ∣ p , ≼-refl p , p≼q ∣♯

  compatible-mono : {p p' q q' : Cond} → ⟨ p ≼ p' ⟩♯ → ⟨ q ≼ q' ⟩♯
                  → ⟨ compatible p q ⟩♯ → ⟨ compatible p' q' ⟩♯
  compatible-mono p≼p' q≼q' = map♯ λ { (r , r≼p , r≼q) → r , ≼-trans r≼p p≼p' , ≼-trans r≼q q≼q' }

  dense-predense : (D : Sub) → ⟨ dense D ⟩♯ → ⟨ predense D ⟩♯
  dense-predense D dns q = map♯ (λ { (p , hp , p≼q) → p , hp , ≼-compatible p q p≼q }) (dns q)

  predense-closure : (D : Sub) → ⟨ predense D ⟩♯ → ⟨ dense (↓ D) ⟩♯
  predense-closure D pd q = recΩ target step (pd q)
    where
    target = ⋁ Cond (λ s → (s ∈ᴾ (↓ D)) ∧̃ (s ≼ q))
    step : Σ[ p ∶ Cond ] (⟨ p ∈ᴾ D ⟩♯ × ⟨ compatible p q ⟩♯) → ⟨ target ⟩♯
    step (p , hp , cpq) = map♯ (λ { (r , r≼p , r≼q) → r , ∣ p , hp , r≼p ∣♯ , r≼q }) cpq

  closure-predense : (D : Sub) → ⟨ dense (↓ D) ⟩♯ → ⟨ predense D ⟩♯
  closure-predense D dns q = recΩ target step (dns q)
    where
    target = ⋁ Cond (λ p → (p ∈ᴾ D) ∧̃ compatible p q)
    step : Σ[ s ∶ Cond ] (⟨ s ∈ᴾ (↓ D) ⟩♯ × ⟨ s ≼ q ⟩♯) → ⟨ target ⟩♯
    step (s , hs , s≼q) = map♯ (λ { (p , hp , s≼p) → p , hp , ∣ s , s≼p , s≼q ∣♯ }) hs

  dense-mono : (D E : Sub) → ⟨ D ⊆ᴾ E ⟩♯ → ⟨ dense D ⟩♯ → ⟨ dense E ⟩♯
  dense-mono D E sub dns q = map♯ (λ { (p , hp , p≼q) → p , sub p hp , p≼q }) (dns q)

  denseBelow-dense : (r : Cond) (D : Sub) → ⟨ dense D ⟩♯ → ⟨ denseBelow r D ⟩♯
  denseBelow-dense r D dns q _ = dns q

  filter-compatible : (G : Sub) → isFilter G → (p q : Cond)
                    → ⟨ p ∈ᴾ G ⟩♯ → ⟨ q ∈ᴾ G ⟩♯ → ⟨ compatible p q ⟩♯
  filter-compatible G fil p q hp hq =
    map♯ (λ { (r , _ , r≼p , r≼q) → r , r≼p , r≼q }) (isFilter.directed fil p q hp hq)

  Top : Type (ℓ-suc ℓ)
  Top = Σ[ u ∶ Cond ] ((p : Cond) → ⟨ p ≼ u ⟩♯)

  antisymmetric : Type (ℓ-suc ℓ)
  antisymmetric = (p q : Cond) → ⟨ p ≼ q ⟩♯ → ⟨ q ≼ p ⟩♯ → p ≡ q

  separative : Type (ℓ-suc ℓ)
  separative = (p q : Cond) → (⟨ q ≼ p ⟩♯ → ⟨ ⊥̃ ⟩♯)
             → ⟨ ⋁ Cond (λ r → (r ≼ q) ∧̃ incompatible r p) ⟩♯

  atomless : Type (ℓ-suc ℓ)
  atomless = (p : Cond) → ⟨ ⋁ Cond (λ q → ⋁ Cond (λ r →
               (q ≼ p) ∧̃ ((r ≼ p) ∧̃ incompatible q r))) ⟩♯

  separativelyEqual : Cond → Cond → Ω
  separativelyEqual p q = ⋀ Cond (λ r →
    (compatible r p ⇒̃ compatible r q) ∧̃ (compatible r q ⇒̃ compatible r p))

  hostGeneric : Sub → Type (ℓ-suc (ℓ-suc ℓ))
  hostGeneric G = (D : Sub) → ⟨ dense D ⟩♯
                → ⟨ ⋁ Cond (λ p → (p ∈ᴾ G) ∧̃ (p ∈ᴾ D)) ⟩♯

  no-host-generic : NullResizing ℓ → atomless → (G : Sub) → isFilter G
                  → hostGeneric G → ⟨ ⊥̃ ⟩♯
  no-host-generic nr atl G fil gen =
    recΩ ⊥̃ (λ { (p , hg , hn) → hn hg }) (gen out dense-out)
    where
    out : Sub
    out p = (p ∈ᴾ G) ⇒̃ ⊥̃

    dense-out : ⟨ dense out ⟩♯
    dense-out q = recΩ target (λ { (a , hb) → recΩ target (step a) hb }) (atl q)
      where
      target = ⋁ Cond (λ p → (p ∈ᴾ out) ∧̃ (p ≼ q))
      step : (a : Cond) → Σ[ b ∶ Cond ] (⟨ a ≼ q ⟩♯ × (⟨ b ≼ q ⟩♯ × ⟨ incompatible a b ⟩♯))
           → ⟨ target ⟩♯
      step a (b , a≼q , b≼q , inc) = byCases♯ nr (a ∈ᴾ G) target
        (λ ain → ∣ b , (λ h → inc (filter-compatible G fil a b ain h)) , b≼q ∣♯)
        (λ aout → ∣ a , aout , a≼q ∣♯)
