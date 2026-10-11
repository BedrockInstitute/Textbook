{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.ConditionOrder {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯; map♯; recΩ; module Connectives )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

record ConditionOrder (B R z : S) : Type (ℓ-suc ℓ) where
  field
    reflexive : (p : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p p R ⟩♯
    transitive : (p q r : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ q ∈ˢ B ⟩♯ → ⟨ r ∈ˢ B ⟩♯
      → ⟨ Entry p q R ⟩♯ → ⟨ Entry q r R ⟩♯ → ⟨ Entry p r R ⟩♯
    zero-only : (p : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p z R ⟩♯ → ⟨ p ≈ˢ z ⟩♯

module AtOrder (B R z : S) (order : ConditionOrder B R z) where

  open ConditionOrder order

  Dense : (S → Ω♯⁺ ℓ) → S → Ω♯⁺ ℓ
  Dense P p = ∀̃[ q ∶ S ] Below B R z q p
    ⇒̃ (∃̃[ r ∶ S ] Below B R z r q ∧̃ P r)

  Neg : (S → Ω♯⁺ ℓ) → S → Ω♯⁺ ℓ
  Neg P p = ∀̃[ q ∶ S ] Below B R z q p ⇒̃ (P q ⇒̃ ⊥̃)

  Lower : (S → Ω♯⁺ ℓ) → Ω♯⁺ ℓ
  Lower P = ∀̃[ p ∶ S ] ∀̃[ q ∶ S ] (p ∈ˢ B) ⇒̃ (Below B R z q p ⇒̃ (P p ⇒̃ P q))

  below-refl : (p : S) → ⟨ p ∈ˢ B ⟩♯ → (⟨ p ≈ˢ z ⟩♯ → ⟨ ⊥̃ ⟩♯)
    → ⟨ Below B R z p p ⟩♯
  below-refl p hp hn = hp , hn , reflexive p hp

  below-trans : (p q r : S) → ⟨ p ∈ˢ B ⟩♯
    → ⟨ Below B R z r q ⟩♯ → ⟨ Below B R z q p ⟩♯ → ⟨ Below B R z r p ⟩♯
  below-trans p q r hp (hr , hn , hrq) (hq , hqn , hqp) =
    hr , hn , transitive r q p hr hq hp hrq hqp

  dense-lower : (P : S → Ω♯⁺ ℓ) → ⟨ Lower (Dense P) ⟩♯
  dense-lower P p q hp hq h r hr = h r (below-trans p q r hp hr hq)

  neg-lower : (P : S → Ω♯⁺ ℓ) → ⟨ Lower (Neg P) ⟩♯
  neg-lower P p q hp hq h r hr = h r (below-trans p q r hp hr hq)

  dense-intro : (P : S → Ω♯⁺ ℓ) → ⟨ Lower P ⟩♯
    → (p : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ P p ⟩♯ → ⟨ Dense P p ⟩♯
  dense-intro P lower p hp h q hq = ∣ q ,
    below-refl q (fst hq) (fst (snd hq)) , lower p q hp hq h ∣♯

  dense-idem : (P : S → Ω♯⁺ ℓ) (p : S)
    → ⟨ Dense (Dense P) p ⟩♯ → ⟨ Dense P p ⟩♯
  dense-idem P p h q hq = recΩ
    (∃̃[ s ∶ S ] Below B R z s q ∧̃ P s)
    (λ { (r , hr , hd) → map♯ (λ { (s , hs , hP) →
      s , below-trans q r s (fst hq) hs hr , hP })
      (hd r (below-refl r (fst hr) (fst (snd hr)))) }) (h q hq)
