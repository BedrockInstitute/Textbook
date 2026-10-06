{-# OPTIONS --cubical --safe --guardedness #-}


open import Base.Prelude hiding ( _⊓_; _⊔_; _⇒_; ¬_; ⊤; ⊥ )
open import Compatibility.TruthAlgebra using ( TruthAlgebra; hPropAlgebra )

module Compatibility.ForcingNotion {ℓ : Level} where

open import Base.Classical using ( LEM )
open import Cubical.Data.Sum using ( _⊎_; inl; inr )
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open PT using ( ∥_∥₁; ∣_∣₁ )

open TruthAlgebra (hPropAlgebra ℓ)



record ForcingNotion : Type (ℓ-suc ℓ) where
  field
    Cond     : Type ℓ
    isSetC   : isSet Cond
    _≼_      : Cond → Cond → Ω
    ≼-refl   : (p : Cond) → ⟨ p ≼ p ⟩
    ≼-trans  : {p q r : Cond} → ⟨ p ≼ q ⟩ → ⟨ q ≼ r ⟩ → ⟨ p ≼ r ⟩
    nonempty : ∥ Cond ∥₁

  infix 20 _≼_


module Structure (𝔓 : ForcingNotion) where

  open ForcingNotion 𝔓 public


  Sub : Type (ℓ-suc ℓ)
  Sub = Cond → Ω

  infix 20 _∈ᴾ_
  _∈ᴾ_ : Cond → Sub → Ω
  p ∈ᴾ D = D p



  compatible : Cond → Cond → Ω
  compatible p q = ⋁ Cond (λ r → (r ≼ p) ⊓ (r ≼ q))


  compatibleData : Cond → Cond → Type ℓ
  compatibleData p q = Σ[ r ∶ Cond ] (⟨ r ≼ p ⟩ × ⟨ r ≼ q ⟩)


  witness : {p q : Cond} → compatibleData p q → ⟨ compatible p q ⟩
  witness d = ∣ d ∣₁

  incompatible : Cond → Cond → Ω
  incompatible p q = compatible p q ⇒ ⊥


  infix 20 _⊆ᴾ_
  _⊆ᴾ_ : Sub → Sub → Ω
  D ⊆ᴾ E = ⋀ Cond (λ p → (p ∈ᴾ D) ⇒ (p ∈ᴾ E))

  infix 25 ↓_
  ↓_ : Sub → Sub
  ↓ D = λ q → ⋁ Cond (λ p → (p ∈ᴾ D) ⊓ (q ≼ p))


  infix 25 ↓ᶜ_
  ↓ᶜ_ : Cond → Sub
  ↓ᶜ p = λ q → q ≼ p

  dense : Sub → Ω
  dense D = ⋀ Cond (λ q → ⋁ Cond (λ p → (p ∈ᴾ D) ⊓ (p ≼ q)))

  denseBelow : Cond → Sub → Ω
  denseBelow r D = ⋀ Cond (λ q → (q ≼ r) ⇒ ⋁ Cond (λ p → (p ∈ᴾ D) ⊓ (p ≼ q)))

  predense : Sub → Ω
  predense D = ⋀ Cond (λ q → ⋁ Cond (λ p → (p ∈ᴾ D) ⊓ compatible p q))


  antichain : Sub → Ω
  antichain A = ⋀ Cond (λ p → ⋀ Cond (λ q →
    ((p ∈ᴾ A) ⊓ ((q ∈ᴾ A) ⊓ compatible p q)) ⇒ ((p ≡ q) , isSetC p q)))


  positive : Sub → Ω
  positive U = ⋁ Cond (λ q → q ∈ᴾ U)



  record isFilter (G : Sub) : Type ℓ where
    field
      inhabited : ⟨ positive G ⟩
      upward    : (p q : Cond) → ⟨ p ∈ᴾ G ⟩ → ⟨ p ≼ q ⟩ → ⟨ q ∈ᴾ G ⟩
      directed  : (p q : Cond) → ⟨ p ∈ᴾ G ⟩ → ⟨ q ∈ᴾ G ⟩
                → ⟨ ⋁ Cond (λ r → (r ∈ᴾ G) ⊓ ((r ≼ p) ⊓ (r ≼ q))) ⟩


  compatible-refl : (p : Cond) → ⟨ compatible p p ⟩
  compatible-refl p = ∣ p , ≼-refl p , ≼-refl p ∣₁

  compatible-sym : (p q : Cond) → ⟨ compatible p q ⟩ → ⟨ compatible q p ⟩
  compatible-sym p q = PT.map swap
    where
    swap : compatibleData p q → compatibleData q p
    swap (r , r≼p , r≼q) = r , r≼q , r≼p

  ≼-compatible : (p q : Cond) → ⟨ p ≼ q ⟩ → ⟨ compatible p q ⟩
  ≼-compatible p q p≼q = ∣ p , ≼-refl p , p≼q ∣₁


  compatible-mono : {p p' q q' : Cond} → ⟨ p ≼ p' ⟩ → ⟨ q ≼ q' ⟩
                  → ⟨ compatible p q ⟩ → ⟨ compatible p' q' ⟩
  compatible-mono {p} {p'} {q} {q'} p≼p' q≼q' = PT.map step
    where
    step : compatibleData p q → compatibleData p' q'
    step (r , r≼p , r≼q) = r , ≼-trans r≼p p≼p' , ≼-trans r≼q q≼q'

  dense-predense : (D : Sub) → ⟨ dense D ⟩ → ⟨ predense D ⟩
  dense-predense D dns q = PT.map step (dns q)
    where
    step : Σ[ p ∶ Cond ] (⟨ p ∈ᴾ D ⟩ × ⟨ p ≼ q ⟩)
         → Σ[ p ∶ Cond ] (⟨ p ∈ᴾ D ⟩ × ⟨ compatible p q ⟩)
    step (p , hp , p≼q) = p , hp , ≼-compatible p q p≼q


  predense-closure : (D : Sub) → ⟨ predense D ⟩ → ⟨ dense (↓ D) ⟩
  predense-closure D pd q = PT.rec PT.isPropPropTrunc step (pd q)
    where
    step : Σ[ p ∶ Cond ] (⟨ p ∈ᴾ D ⟩ × ⟨ compatible p q ⟩)
         → ⟨ ⋁ Cond (λ s → (s ∈ᴾ (↓ D)) ⊓ (s ≼ q)) ⟩
    step (p , hp , cpq) = PT.map inner cpq
      where
      inner : compatibleData p q
            → Σ[ s ∶ Cond ] (⟨ s ∈ᴾ (↓ D) ⟩ × ⟨ s ≼ q ⟩)
      inner (r , r≼p , r≼q) = r , ∣ p , hp , r≼p ∣₁ , r≼q

  closure-predense : (D : Sub) → ⟨ dense (↓ D) ⟩ → ⟨ predense D ⟩
  closure-predense D dns q = PT.rec PT.isPropPropTrunc step (dns q)
    where
    step : Σ[ s ∶ Cond ] (⟨ s ∈ᴾ (↓ D) ⟩ × ⟨ s ≼ q ⟩)
         → ⟨ ⋁ Cond (λ p → (p ∈ᴾ D) ⊓ compatible p q) ⟩
    step (s , hs , s≼q) = PT.map inner hs
      where
      inner : Σ[ p ∶ Cond ] (⟨ p ∈ᴾ D ⟩ × ⟨ s ≼ p ⟩)
            → Σ[ p ∶ Cond ] (⟨ p ∈ᴾ D ⟩ × ⟨ compatible p q ⟩)
      inner (p , hp , s≼p) = p , hp , ∣ s , s≼p , s≼q ∣₁

  dense-mono : (D E : Sub) → ⟨ D ⊆ᴾ E ⟩ → ⟨ dense D ⟩ → ⟨ dense E ⟩
  dense-mono D E sub dns q = PT.map step (dns q)
    where
    step : Σ[ p ∶ Cond ] (⟨ p ∈ᴾ D ⟩ × ⟨ p ≼ q ⟩)
         → Σ[ p ∶ Cond ] (⟨ p ∈ᴾ E ⟩ × ⟨ p ≼ q ⟩)
    step (p , hp , p≼q) = p , sub p hp , p≼q

  denseBelow-dense : (r : Cond) (D : Sub) → ⟨ dense D ⟩ → ⟨ denseBelow r D ⟩
  denseBelow-dense r D dns q _ = dns q


  filter-compatible : (G : Sub) → isFilter G → (p q : Cond)
                    → ⟨ p ∈ᴾ G ⟩ → ⟨ q ∈ᴾ G ⟩ → ⟨ compatible p q ⟩
  filter-compatible G fil p q hp hq =
    PT.map step (isFilter.directed fil p q hp hq)
    where
    step : Σ[ r ∶ Cond ] (⟨ r ∈ᴾ G ⟩ × (⟨ r ≼ p ⟩ × ⟨ r ≼ q ⟩))
         → compatibleData p q
    step (r , _ , r≼p , r≼q) = r , r≼p , r≼q


  Top : Type ℓ
  Top = Σ[ u ∶ Cond ] ((p : Cond) → ⟨ p ≼ u ⟩)

  antisymmetric : Type ℓ
  antisymmetric = (p q : Cond) → ⟨ p ≼ q ⟩ → ⟨ q ≼ p ⟩ → p ≡ q


  separative : Type ℓ
  separative = (p q : Cond) → (⟨ q ≼ p ⟩ → ⟨ ⊥ ⟩)
             → ⟨ ⋁ Cond (λ r → (r ≼ q) ⊓ incompatible r p) ⟩

  atomless : Type ℓ
  atomless = (p : Cond) → ⟨ ⋁ Cond (λ q → ⋁ Cond (λ r →
               (q ≼ p) ⊓ ((r ≼ p) ⊓ incompatible q r))) ⟩


  separativelyEqual : Cond → Cond → Ω
  separativelyEqual p q = ⋀ Cond (λ r →
    (compatible r p ⇒ compatible r q) ⊓ (compatible r q ⇒ compatible r p))



  hostGeneric : Sub → Type (ℓ-suc ℓ)
  hostGeneric G = (D : Sub) → ⟨ dense D ⟩
                → ⟨ ⋁ Cond (λ p → (p ∈ᴾ G) ⊓ (p ∈ᴾ D)) ⟩


  no-host-generic : LEM ℓ → atomless → (G : Sub) → isFilter G
                  → hostGeneric G → ⟨ ⊥ ⟩
  no-host-generic lem atl G fil gen = PT.rec (⊥ .snd) collide (gen out dense-out)
    where
    out : Sub
    out p = (p ∈ᴾ G) ⇒ ⊥

    pick : (q a b : Cond) → ⟨ a ≼ q ⟩ → ⟨ b ≼ q ⟩ → ⟨ incompatible a b ⟩
         → Dec ⟨ a ∈ᴾ G ⟩
         → ⟨ ⋁ Cond (λ p → (p ∈ᴾ out) ⊓ (p ≼ q)) ⟩
    pick q a b a≼q b≼q inc (no aout) =
      ∣ a , (λ h → Empty.rec (aout h)) , a≼q ∣₁
    pick q a b a≼q b≼q inc (yes ain) =
      ∣ b , (λ h → inc (filter-compatible G fil a b ain h)) , b≼q ∣₁

    dense-out : ⟨ dense out ⟩
    dense-out q = PT.rec PT.isPropPropTrunc step₁ (atl q)
      where
      step₂ : (a : Cond)
            → Σ[ b ∶ Cond ] (⟨ a ≼ q ⟩ × (⟨ b ≼ q ⟩ × ⟨ incompatible a b ⟩))
            → ⟨ ⋁ Cond (λ p → (p ∈ᴾ out) ⊓ (p ≼ q)) ⟩
      step₂ a (b , a≼q , b≼q , inc) = pick q a b a≼q b≼q inc (lem (a ∈ᴾ G))

      step₁ : Σ[ a ∶ Cond ]
                ⟨ ⋁ Cond (λ b → (a ≼ q) ⊓ ((b ≼ q) ⊓ incompatible a b)) ⟩
            → ⟨ ⋁ Cond (λ p → (p ∈ᴾ out) ⊓ (p ≼ q)) ⟩
      step₁ (a , hb) = PT.rec PT.isPropPropTrunc (step₂ a) hb

    collide : Σ[ p ∶ Cond ] (⟨ p ∈ᴾ G ⟩ × ⟨ p ∈ᴾ out ⟩) → ⟨ ⊥ ⟩
    collide (p , hg , hn) = hn hg
