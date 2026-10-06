{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )
import Forcing.BooleanAlgebra

module Forcing.BooleanDensity
  {ℓ} (𝒮 : ZFStructureₕ ℓ) (lem : LEM ℓ)
  (reflect : (x y : ZFStructure.S 𝒮) → ⟨ ZFStructure._≈ˢ_ 𝒮 x y ⟩ → x ≡ y)
  (realize : (x y : ZFStructure.S 𝒮) → x ≡ y → ⟨ ZFStructure._≈ˢ_ 𝒮 x y ⟩)
  (extensional : {a b : ZFStructure.S 𝒮}
    → ((x : ZFStructure.S 𝒮) → ZFStructure._∈ˢ_ 𝒮 x a ≡ ZFStructure._∈ˢ_ 𝒮 x b)
    → a ≡ b)
  (B : ZFStructure.S 𝒮)
  (L : Forcing.BooleanAlgebra.Lattice 𝒮 B)
  (Cm : Forcing.BooleanAlgebra.Complement 𝒮 B L)
  (Kc : Forcing.BooleanAlgebra.CodedComplete 𝒮 B L) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Pt≡; isSetPt; _≤ᴮ_; ≤ᴮ-refl; ⊆ˢ-trans )
open import Forcing.BooleanInfinitary 𝒮 extensional B L Cm Kc
import Forcing.BooleanOrder
import Forcing.ConditionOrder

open hPropView 𝒮

Nonzero : Pt B → hProp ℓ
Nonzero p = ((p ≡ ⊥ᴮ) , isSetPt B p ⊥ᴮ) ⇒ ⊥ {ℓ}

module AtRelation (R : S)
  (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

  module Order = Forcing.BooleanOrder.FromReading 𝒮 B R L extensional realize reading using ( order )
  open Order using ( order )
  module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R (fst ⊥ᴮ) order using ( Dense; Lower; Neg; below-refl; below-trans; dense-intro )
  open Conditions using ( Dense; Lower )

  below-order : (p q : Pt B) → ⟨ Below B R (fst ⊥ᴮ) (fst p) (fst q) ⟩ → ⟨ p ≤ᴮ q ⟩
  below-order p q h = snd (snd (subst ⟨_⟩ (reading (fst p) (fst q)) (snd (snd h))))

  positive-below : (p q : Pt B) → ⟨ Nonzero p ⟩ → ⟨ p ≤ᴮ q ⟩
    → ⟨ Below B R (fst ⊥ᴮ) (fst p) (fst q) ⟩
  positive-below p q hn h = snd p , (λ hz → hn (Pt≡ (reflect (fst p) (fst ⊥ᴮ) hz))) ,
    subst ⟨_⟩ (sym (reading (fst p) (fst q))) (snd p , snd q , h)

  below-nonzero : (p q : Pt B) → ⟨ Below B R (fst ⊥ᴮ) (fst p) (fst q) ⟩ → ⟨ Nonzero p ⟩
  below-nonzero p q h e = fst (snd h) (realize (fst p) (fst ⊥ᴮ) (cong fst e))

  dense-bound : (P : S → hProp ℓ) (p u : Pt B)
    → ((r : Pt B) → ⟨ P (fst r) ⟩ → ⟨ r ≤ᴮ u ⟩)
    → ⟨ Dense P (fst p) ⟩ → ⟨ p ≤ᴮ u ⟩
  dense-bound P p u upper dense = decide (lem (p ≤ᴮ u))
    where
    difference = p ⊓ᴮ (¬ᴮ u)

    refute : (⟨ p ≤ᴮ u ⟩ → ⊥₀) → ⟨ p ≤ᴮ u ⟩
    refute hn = rec₁ ⟨ p ≤ᴮ u ⟩isProp
      (λ { (r , hr , hP) → ⊥*-rec (below-nonzero (r , fst hr) difference hr
        (≤-both-⊥ (r , fst hr) u (upper (r , fst hr) hP)
          (⊆ˢ-trans (below-order (r , fst hr) difference hr) (⊓-lb₂ p (¬ᴮ u))))) })
      (dense (fst difference) (positive-below difference p
        (λ e → ⊥₀-rec (hn (⊥-as-≤ p u e))) (⊓-lb₁ p (¬ᴮ u))))

    decide : Dec ⟨ p ≤ᴮ u ⟩ → ⟨ p ≤ᴮ u ⟩
    decide (yes h) = h
    decide (no hn) = refute hn

  module OnSet (X : S) (bounded : ⟨ X ⊆ˢ B ⟩) (P : S → hProp ℓ)
    (members : (p : Pt B) → (fst p ∈ˢ X) ≡ P (fst p)) where

    sup-dense : ⟨ Lower P ⟩ → (p : Pt B)
      → ⟨ p ≤ᴮ supᴮ X bounded ⟩ → ⟨ Dense P (fst p) ⟩
    sup-dense lower p hp q hq = decide (lem Target)
      where
      qᴮ : Pt B
      qᴮ = q , fst hq

      Target : hProp ℓ
      Target = ∃[ r ∶ S ] Below B R (fst ⊥ᴮ) r q ⊓ P r

      impossible : (⟨ Target ⟩ → ⊥₀) → ⟨ Target ⟩
      impossible noTarget = ⊥*-rec (below-nonzero qᴮ p hq zero-q)
        where
        disjoint : (u : Pt B) → ⟨ fst u ∈ˢ X ⟩ → ⟨ (qᴮ ⊓ᴮ u) ≤ᴮ ⊥ᴮ ⟩
        disjoint u hu = decide-meet (lem ((qᴮ ⊓ᴮ u ≡ ⊥ᴮ) , isSetPt B (qᴮ ⊓ᴮ u) ⊥ᴮ))
          where
          decide-meet : Dec (qᴮ ⊓ᴮ u ≡ ⊥ᴮ) → ⟨ (qᴮ ⊓ᴮ u) ≤ᴮ ⊥ᴮ ⟩
          decide-meet (yes e) = subst (λ v → ⟨ (qᴮ ⊓ᴮ u) ≤ᴮ v ⟩) e (≤ᴮ-refl (qᴮ ⊓ᴮ u))
          decide-meet (no hn) = ⊥₀-rec (noTarget ∣ fst (qᴮ ⊓ᴮ u) ,
            positive-below (qᴮ ⊓ᴮ u) qᴮ (λ e → ⊥₀-rec (hn e)) (⊓-lb₁ qᴮ u) ,
            lower (fst u) (fst (qᴮ ⊓ᴮ u)) (snd u)
              (positive-below (qᴮ ⊓ᴮ u) u (λ e → ⊥₀-rec (hn e)) (⊓-lb₂ qᴮ u))
              (subst ⟨_⟩ (members u) hu) ∣₁)

        zero-q : qᴮ ≡ ⊥ᴮ
        zero-q = ≤⊥→≡⊥ qᴮ (subst (λ v → ⟨ v ≤ᴮ ⊥ᴮ ⟩)
          (≤→⊓ qᴮ (supᴮ X bounded) (⊆ˢ-trans (below-order qᴮ p hq) hp))
          (sup-residual X bounded qᴮ ⊥ᴮ disjoint))

      decide : Dec ⟨ Target ⟩ → ⟨ Target ⟩
      decide (yes h) = h
      decide (no hn) = impossible hn

    dense-sup : (p : Pt B) → ⟨ Dense P (fst p) ⟩ → ⟨ p ≤ᴮ supᴮ X bounded ⟩
    dense-sup p = dense-bound P p (supᴮ X bounded)
      (λ r hP → sup-ub X bounded r (subst ⟨_⟩ (sym (members r)) hP))

    density-reading : ⟨ Lower P ⟩ → (p : Pt B)
      → (p ≤ᴮ supᴮ X bounded) ≡ Dense P (fst p)
    density-reading lower p = ⇔toPath (sup-dense lower p) (dense-sup p)

    regular-reading : ⟨ Lower P ⟩
      → ((p : Pt B) → ⟨ Dense P (fst p) ⟩ → ⟨ P (fst p) ⟩)
      → (p : Pt B) → (p ≤ᴮ supᴮ X bounded) ≡ P (fst p)
    regular-reading lower regular p = density-reading lower p ∙ ⇔toPath
      (regular p) (Conditions.dense-intro P lower (fst p) (snd p))
