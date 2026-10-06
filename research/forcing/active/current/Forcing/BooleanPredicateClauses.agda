{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )
import FOL.ZFModel
import Forcing.BooleanAlgebra
import Forcing.Coding

module Forcing.BooleanPredicateClauses {ℓ} (𝒮 : ZFStructureₕ ℓ) (lem : LEM ℓ)
  (reflect : (x y : ZFStructure.S 𝒮) → ⟨ ZFStructure._≈ˢ_ 𝒮 x y ⟩ → x ≡ y)
  (realize : (x y : ZFStructure.S 𝒮) → x ≡ y → ⟨ ZFStructure._≈ˢ_ 𝒮 x y ⟩)
  (extensional : {a b : ZFStructure.S 𝒮} → ((x : ZFStructure.S 𝒮)
    → ZFStructure._∈ˢ_ 𝒮 x a ≡ ZFStructure._∈ˢ_ 𝒮 x b) → a ≡ b)
  (B : ZFStructure.S 𝒮)
  (L : Forcing.BooleanAlgebra.Lattice 𝒮 B)
  (Cm : Forcing.BooleanAlgebra.Complement 𝒮 B L)
  (Kc : Forcing.BooleanAlgebra.CodedComplete 𝒮 B L)
  (R : ZFStructure.S 𝒮)
  (reading : (p q : ZFStructure.S 𝒮) → Forcing.Coding.Entry 𝒮 p q R
    ≡ (ZFStructure._∈ˢ_ 𝒮 p B ⊓ (ZFStructure._∈ˢ_ 𝒮 q B ⊓
      FOL.ZFModel._⊆ˢ_ 𝒮 p q))) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; isSetPt; _≤ᴮ_; ≤ᴮ-refl; ⊆ˢ-trans )
open import Forcing.BooleanImplication 𝒮 extensional B L Cm
import Forcing.BooleanDensity

open hPropView 𝒮

module Density = Forcing.BooleanDensity 𝒮 lem reflect realize extensional B L Cm Kc using ( Nonzero; module AtRelation )
module Relation = Density.AtRelation R reading using ( below-nonzero; below-order; positive-below; module Conditions; module Order )
open Density using ( Nonzero )
open Relation.Conditions using ( Neg )

positive-bound : (u v : Pt B)
  → ((p : Pt B) → ⟨ Nonzero p ⟩ → ⟨ p ≤ᴮ u ⟩ → ⟨ p ≤ᴮ v ⟩)
  → ⟨ u ≤ᴮ v ⟩
positive-bound u v bound with lem ((u ≡ ⊥ᴮ) , isSetPt B u ⊥ᴮ)
... | yes zero-u = subst (λ w → ⟨ w ≤ᴮ v ⟩) (sym zero-u) (⊥-least v)
... | no nonzero-u = bound u (λ same → ⊥₀-rec (nonzero-u same)) (≤ᴮ-refl u)

positive-extensional : (u v : Pt B)
  → ((p : Pt B) → ⟨ Nonzero p ⟩ → (p ≤ᴮ u) ≡ (p ≤ᴮ v)) → u ≡ v
positive-extensional u v agree = ≤ᴮ-antisym
  (positive-bound u v (λ p hp → subst ⟨_⟩ (agree p hp)))
  (positive-bound v u (λ p hp → subst ⟨_⟩ (sym (agree p hp))))

meet-order : (p u v : Pt B) → (p ≤ᴮ (u ⊓ᴮ v)) ≡ ((p ≤ᴮ u) ⊓ (p ≤ᴮ v))
meet-order p u v = ⇔toPath
  (λ h → ⊆ˢ-trans h (⊓-lb₁ u v) , ⊆ˢ-trans h (⊓-lb₂ u v))
  (λ h → ⊓-glb u v p (fst h) (snd h))

false-order : (p : Pt B) → ⟨ Nonzero p ⟩ → (p ≤ᴮ ⊥ᴮ) ≡ ⊥ {ℓ}
false-order p hp = ⇔toPath (λ h → hp (≤⊥→≡⊥ p h)) ⊥*-rec

negative-order : (P : S → hProp ℓ) (u : Pt B)
  → ((p : Pt B) → ⟨ Nonzero p ⟩ → (p ≤ᴮ u) ≡ P (fst p))
  → (p : Pt B) → ⟨ Nonzero p ⟩ → (p ≤ᴮ (¬ᴮ u)) ≡ Neg P (fst p)
negative-order P u agree p hp = ⇔toPath forward backward
  where
  forward : ⟨ p ≤ᴮ (¬ᴮ u) ⟩ → ⟨ Neg P (fst p) ⟩
  forward h q hq member = Relation.below-nonzero (q , fst hq) p hq
    (≤-both-⊥ (q , fst hq) u
      (subst ⟨_⟩ (sym (agree (q , fst hq) (Relation.below-nonzero (q , fst hq) p hq))) member)
      (⊆ˢ-trans (Relation.below-order (q , fst hq) p hq) h))

  backward : ⟨ Neg P (fst p) ⟩ → ⟨ p ≤ᴮ (¬ᴮ u) ⟩
  backward absent = ⊓⊥→≤¬ p u (decide (lem ((w ≡ ⊥ᴮ) , isSetPt B w ⊥ᴮ)))
    where
    w = p ⊓ᴮ u
    decide : Dec (w ≡ ⊥ᴮ) → w ≡ ⊥ᴮ
    decide (yes zero-w) = zero-w
    decide (no nonzero-w) = ⊥*-rec (absent (fst w)
      (Relation.positive-below w p (λ same → ⊥₀-rec (nonzero-w same)) (⊓-lb₁ p u))
      (subst ⟨_⟩ (agree w (λ same → ⊥₀-rec (nonzero-w same))) (⊓-lb₂ p u)))
