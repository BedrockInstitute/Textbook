{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )
import FOL.ZFModel
import Forcing.BooleanAlgebra
import Forcing.Coding
open import Forcing.Stable using ( ⊥̃; _∧̃_; stable )

module Forcing.BooleanPredicateClauses {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ)))
  (reflect : (x y : ZFStructure.S 𝒮) → ⟨ ZFStructure._≈ˢ_ 𝒮 x y ⟩♯ → x ≡ y)
  (realize : (x y : ZFStructure.S 𝒮) → x ≡ y → ⟨ ZFStructure._≈ˢ_ 𝒮 x y ⟩♯)
  (extensional : {a b : ZFStructure.S 𝒮} → ((x : ZFStructure.S 𝒮)
    → ZFStructure._∈ˢ_ 𝒮 x a ≡ ZFStructure._∈ˢ_ 𝒮 x b) → a ≡ b)
  (B : ZFStructure.S 𝒮)
  (L : Forcing.BooleanAlgebra.Lattice 𝒮 B)
  (Cm : Forcing.BooleanAlgebra.Complement 𝒮 B L)
  (Kc : Forcing.BooleanAlgebra.CodedComplete 𝒮 B L)
  (R : ZFStructure.S 𝒮)
  (reading : (p q : ZFStructure.S 𝒮) → Forcing.Coding.Entry 𝒮 p q R
    ≡ _∧̃_ (ZFStructure._∈ˢ_ 𝒮 p B)
      (_∧̃_ (ZFStructure._∈ˢ_ 𝒮 q B) (FOL.ZFModel._⊆ˢ_ 𝒮 stableTruth p q))) where

open import Forcing.Extraction 𝒮 using ( stable≡ )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Pt≡; isSetPt; _≤ᴮ_; ≤ᴮ-refl; ⊆ˢ-trans )
open import Forcing.BooleanImplication 𝒮 extensional B L Cm
import Forcing.BooleanDensity

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module Density = Forcing.BooleanDensity 𝒮 reflect realize extensional B L Cm Kc using ( Nonzero; module AtRelation )
module Relation = Density.AtRelation R reading using ( below-nonzero; below-order; positive-below; module Conditions; module Order )
open Density using ( Nonzero )
open Relation.Conditions using ( Neg )

positive-bound : (u v : Pt B)
  → ((p : Pt B) → ⟨ Nonzero p ⟩♯ → ⟨ p ≤ᴮ u ⟩♯ → ⟨ p ≤ᴮ v ⟩♯)
  → ⟨ u ≤ᴮ v ⟩♯
positive-bound u v bound = stable (u ≤ᴮ v) λ nz → nz (bound u
  (λ zero-u → ⊥₀-rec (nz (subst (λ w → ⟨ w ≤ᴮ v ⟩♯) (sym zero-u) (⊥-least v)))) (≤ᴮ-refl u))

positive-extensional : (u v : Pt B)
  → ((p : Pt B) → ⟨ Nonzero p ⟩♯ → (p ≤ᴮ u) ≡ (p ≤ᴮ v)) → u ≡ v
positive-extensional u v agree = ≤ᴮ-antisym
  (positive-bound u v (λ p hp → subst ⟨_⟩♯ (agree p hp)))
  (positive-bound v u (λ p hp → subst ⟨_⟩♯ (sym (agree p hp))))

meet-order : (p u v : Pt B) → (p ≤ᴮ (u ⊓ᴮ v)) ≡ ((p ≤ᴮ u) ∧̃ (p ≤ᴮ v))
meet-order p u v = Ω♯≡
  (λ h → ⊆ˢ-trans h (∧̃-lb₁ u v) , ⊆ˢ-trans h (∧̃-lb₂ u v))
  (λ h → ∧̃-glb u v p (fst h) (snd h))

false-order : (p : Pt B) → ⟨ Nonzero p ⟩♯ → (p ≤ᴮ ⊥ᴮ) ≡ ⊥̃
false-order p hp = Ω♯≡ (λ h → hp (≤⊥→≡⊥ p h)) ⊥*-rec

negative-order : (P : S → Ω♯ (ℓ-suc ℓ)) (u : Pt B)
  → ((p : Pt B) → ⟨ Nonzero p ⟩♯ → (p ≤ᴮ u) ≡ P (fst p))
  → (p : Pt B) → ⟨ Nonzero p ⟩♯ → (p ≤ᴮ (¬ᴮ u)) ≡ Neg P (fst p)
negative-order P u agree p hp = Ω♯≡ forward backward
  where
  forward : ⟨ p ≤ᴮ (¬ᴮ u) ⟩♯ → ⟨ Neg P (fst p) ⟩♯
  forward h q hq member = Relation.below-nonzero (q , fst hq) p hq
    (≤-both-⊥ (q , fst hq) u
      (subst ⟨_⟩♯ (sym (agree (q , fst hq) (Relation.below-nonzero (q , fst hq) p hq))) member)
      (⊆ˢ-trans (Relation.below-order (q , fst hq) p hq) h))

  backward : ⟨ Neg P (fst p) ⟩♯ → ⟨ p ≤ᴮ (¬ᴮ u) ⟩♯
  backward absent = ∧̃⊥→≤¬ p u (Pt≡ (stable≡ reflect realize (fst w) (fst ⊥ᴮ) λ ne → ⊥*-rec (absent (fst w)
    (Relation.positive-below w p (λ same → ⊥₀-rec (ne (cong fst same))) (∧̃-lb₁ p u))
    (subst ⟨_⟩♯ (agree w (λ same → ⊥₀-rec (ne (cong fst same)))) (∧̃-lb₂ p u)))))
    where
    w = p ⊓ᴮ u
