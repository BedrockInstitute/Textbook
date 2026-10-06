{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.ConditionOrder {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )

open hPropView 𝒮

record ConditionOrder (B R z : S) : Type ℓ where
  field
    reflexive : (p : S) → ⟨ p ∈ˢ B ⟩ → ⟨ Entry p p R ⟩
    transitive : (p q r : S) → ⟨ p ∈ˢ B ⟩ → ⟨ q ∈ˢ B ⟩ → ⟨ r ∈ˢ B ⟩
      → ⟨ Entry p q R ⟩ → ⟨ Entry q r R ⟩ → ⟨ Entry p r R ⟩
    zero-only : (p : S) → ⟨ p ∈ˢ B ⟩ → ⟨ Entry p z R ⟩ → ⟨ p ≈ˢ z ⟩

module AtOrder (B R z : S) (order : ConditionOrder B R z) where

  open ConditionOrder order

  Dense : (S → hProp ℓ) → S → hProp ℓ
  Dense P p = ∀[ q ∶ S ] Below B R z q p
    ⇒ (∃[ r ∶ S ] Below B R z r q ⊓ P r)

  Neg : (S → hProp ℓ) → S → hProp ℓ
  Neg P p = ∀[ q ∶ S ] Below B R z q p ⇒ (P q ⇒ ⊥ {ℓ})

  Lower : (S → hProp ℓ) → hProp ℓ
  Lower P = ∀[ p ∶ S ] ∀[ q ∶ S ] (p ∈ˢ B) ⇒ (Below B R z q p ⇒ (P p ⇒ P q))

  below-refl : (p : S) → ⟨ p ∈ˢ B ⟩ → (⟨ p ≈ˢ z ⟩ → ⟨ ⊥ {ℓ} ⟩)
    → ⟨ Below B R z p p ⟩
  below-refl p hp hn = hp , hn , reflexive p hp

  below-trans : (p q r : S) → ⟨ p ∈ˢ B ⟩
    → ⟨ Below B R z r q ⟩ → ⟨ Below B R z q p ⟩ → ⟨ Below B R z r p ⟩
  below-trans p q r hp (hr , hn , hrq) (hq , hqn , hqp) =
    hr , hn , transitive r q p hr hq hp hrq hqp

  dense-lower : (P : S → hProp ℓ) → ⟨ Lower (Dense P) ⟩
  dense-lower P p q hp hq h r hr = h r (below-trans p q r hp hr hq)

  neg-lower : (P : S → hProp ℓ) → ⟨ Lower (Neg P) ⟩
  neg-lower P p q hp hq h r hr = h r (below-trans p q r hp hr hq)

  dense-intro : (P : S → hProp ℓ) → ⟨ Lower P ⟩
    → (p : S) → ⟨ p ∈ˢ B ⟩ → ⟨ P p ⟩ → ⟨ Dense P p ⟩
  dense-intro P lower p hp h q hq = ∣ q ,
    below-refl q (fst hq) (fst (snd hq)) , lower p q hp hq h ∣₁

  dense-idem : (P : S → hProp ℓ) (p : S)
    → ⟨ Dense (Dense P) p ⟩ → ⟨ Dense P p ⟩
  dense-idem P p h q hq = rec₁
    ⟨ ∃[ s ∶ S ] Below B R z s q ⊓ P s ⟩isProp
    (λ { (r , hr , hd) → map₁ (λ { (s , hs , hP) →
      s , below-trans q r s (fst hq) hs hr , hP })
      (hd r (below-refl r (fst hr) (fst (snd hr)))) }) (h q hq)
