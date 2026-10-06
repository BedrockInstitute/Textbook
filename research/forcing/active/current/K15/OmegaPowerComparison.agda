{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K15.OmegaPowerComparison {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropView; ↾-reflects )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( 𝒮ᵥ )
open import L.Constructible {ℓ} using ( 𝒮ʟ; isL )
import L.Axioms.Infinity
open import L.Axioms.Numerals {ℓ}
  using ( numeralL; numeralL-zero; numeralL-suc )
import L.Model
open import Compatibility.CardinalSyntax 𝒮ʟ using ( ⋀; ⋁; isSuccOf; isInductive; isOmega; isPowerSet )

import Cubical.Data.Empty as Empty
import Cubical.Data.Sum as Sum
import Cubical.HITs.PropositionalTruncation as PT
open PT using ( ∣_∣₁ )
open import Cubical.Functions.Logic using ( ⇔toPath )
open import Cubical.HITs.CumulativeHierarchy.Constructions
  using ( module InfinitySet )
open InfinitySet using ( ω )

open hPropView 𝒮ʟ

module ModelL = FOL.ZFModel 𝒮ʟ using ( isZFCModel; ℩-spec; module isZFCModel; module isZFModel; isZFModel )
open ModelL using ( ℩-spec )

private
  zfc : ModelL.isZFCModel
  zfc = L.Model.L⊨ZFC lem

  zf : ModelL.isZFModel
  zf = ModelL.isZFCModel.zf zfc

open ModelL.isZFModel zf using ( extensional; hasPower; 𝒫 )

module Inf = L.Axioms.Infinity lem using ( ω-specL; ωʟ )

ωʟ : S
ωʟ = Inf.ωʟ

ωʟ-fst : fst ωʟ ≡ ω
ωʟ-fst = refl

private
  numeral-succ : (n : ℕ) → ⟨ isSuccOf (numeralL (suc n)) (numeralL n) ⟩
  numeral-succ n =
      numeralL-suc n (numeralL n) .snd ∣ Sum.inr refl ∣₁
    , ( (λ z z∈n → numeralL-suc n z .snd ∣ Sum.inl z∈n ∣₁)
      , (λ z → numeralL-suc n z .fst) )

  omega-inductive : ⟨ isInductive ωʟ ⟩
  omega-inductive = zero-member , successor-closed
    where
    zero-member :
      ⟨ ⋁ S (λ e → (e ∈ˢ ωʟ) ⊓ (⋀ S (λ w → (w ∈ˢ e) ⇒ ⊥))) ⟩
    zero-member = ∣ numeralL zero
      , subst ⟨_⟩ (sym (Inf.ω-specL (numeralL zero))) ∣ lift zero , refl ∣₁
      , (λ w w∈zero → lift (numeralL-zero w w∈zero)) ∣₁

    successor-closed :
      ⟨ ⋀ S (λ x → (x ∈ˢ ωʟ)
        ⇒ (⋁ S (λ y → (y ∈ˢ ωʟ) ⊓ (isSuccOf y x)))) ⟩
    successor-closed x x∈ω =
      PT.rec (snd (⋁ S (λ y → (y ∈ˢ ωʟ) ⊓ (isSuccOf y x)))) step
        (subst ⟨_⟩ (Inf.ω-specL x) x∈ω)
      where
      step : Σ[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ]
               ⟨ x ≈ˢ numeralL (lower n) ⟩
           → ⟨ ⋁ S (λ y → (y ∈ˢ ωʟ) ⊓ (isSuccOf y x)) ⟩
      step (n , x≡n) =
        subst (λ t → ⟨ ⋁ S (λ y → (y ∈ˢ ωʟ) ⊓ (isSuccOf y t)) ⟩)
          (sym (↾-reflects {𝒮 = 𝒮ᵥ} {M = isL}
            {a = x} {b = numeralL (lower n)} x≡n))
          ∣ numeralL (suc (lower n))
          , subst ⟨_⟩ (sym (Inf.ω-specL (numeralL (suc (lower n)))))
              ∣ lift (suc (lower n)) , refl ∣₁
          , numeral-succ (lower n) ∣₁

  empty-in-inductive :
    (i : S) → ⟨ isInductive i ⟩ → ⟨ numeralL zero ∈ˢ i ⟩
  empty-in-inductive i ind = PT.rec (snd (numeralL zero ∈ˢ i)) take-empty (ind .fst)
    where
    take-empty :
      Σ[ e ∶ S ] (⟨ e ∈ˢ i ⟩ × ((w : S) → ⟨ w ∈ˢ e ⟩ → ⟨ ⊥ ⟩))
      → ⟨ numeralL zero ∈ˢ i ⟩
    take-empty (e , e∈i , empty-e) =
      subst (λ t → ⟨ t ∈ˢ i ⟩) e≡zero e∈i
      where
      e≡zero : e ≡ numeralL zero
      e≡zero = extensional (λ z → ⇔toPath
        (λ z∈e → Empty.rec (lower (empty-e z z∈e)))
        (λ z∈zero → Empty.rec (numeralL-zero z z∈zero)))

  successor-in-inductive :
    (i : S) → ⟨ isInductive i ⟩ → (n : ℕ)
    → ⟨ numeralL n ∈ˢ i ⟩ → ⟨ numeralL (suc n) ∈ˢ i ⟩
  successor-in-inductive i ind n n∈i =
    PT.rec (snd (numeralL (suc n) ∈ˢ i)) take-successor
      (ind .snd (numeralL n) n∈i)
    where
    take-successor :
      Σ[ y ∶ S ] (⟨ y ∈ˢ i ⟩ × ⟨ isSuccOf y (numeralL n) ⟩)
      → ⟨ numeralL (suc n) ∈ˢ i ⟩
    take-successor (y , y∈i , succ-y) =
      subst (λ t → ⟨ t ∈ˢ i ⟩) y≡succ y∈i
      where
      y≡succ : y ≡ numeralL (suc n)
      y≡succ = extensional (λ z → ⇔toPath (y-to-succ z) (succ-to-y z))
        where
        y-to-succ : (z : S) → ⟨ z ∈ˢ y ⟩ → ⟨ z ∈ˢ numeralL (suc n) ⟩
        y-to-succ z z∈y = numeralL-suc n z .snd (succ-y .snd .snd z z∈y)

        succ-to-y : (z : S) → ⟨ z ∈ˢ numeralL (suc n) ⟩ → ⟨ z ∈ˢ y ⟩
        succ-to-y z z∈succ =
          PT.rec (snd (z ∈ˢ y)) (cases z) (numeralL-suc n z .fst z∈succ)
          where
          cases : (z : S)
            → Sum._⊎_ ⟨ z ∈ˢ numeralL n ⟩ ⟨ z ≈ˢ numeralL n ⟩
            → ⟨ z ∈ˢ y ⟩
          cases z (Sum.inl z∈n) = succ-y .snd .fst z z∈n
          cases z (Sum.inr z≡n) =
            subst (λ t → ⟨ t ∈ˢ y ⟩)
              (sym (↾-reflects {𝒮 = 𝒮ᵥ} {M = isL}
                {a = z} {b = numeralL n} z≡n)) (succ-y .fst)

  numeral-in-inductive :
    (i : S) → ⟨ isInductive i ⟩ → (n : ℕ) → ⟨ numeralL n ∈ˢ i ⟩
  numeral-in-inductive i ind zero = empty-in-inductive i ind
  numeral-in-inductive i ind (suc n) =
    successor-in-inductive i ind n (numeral-in-inductive i ind n)

  omega-minimal :
    ⟨ ⋀ S (λ i → (isInductive i)
      ⇒ (⋀ S (λ v → (v ∈ˢ ωʟ) ⇒ (v ∈ˢ i)))) ⟩
  omega-minimal i ind v v∈ω =
    PT.rec (snd (v ∈ˢ i)) take-numeral
      (subst ⟨_⟩ (Inf.ω-specL v) v∈ω)
    where
    take-numeral :
      Σ[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ]
        ⟨ v ≈ˢ numeralL (lower n) ⟩
      → ⟨ v ∈ˢ i ⟩
    take-numeral (n , v≡n) =
      subst (λ t → ⟨ t ∈ˢ i ⟩)
        (sym (↾-reflects {𝒮 = 𝒮ᵥ} {M = isL}
          {a = v} {b = numeralL (lower n)} v≡n))
        (numeral-in-inductive i ind (lower n))

ωʟ-isOmega : ⟨ isOmega ωʟ ⟩
ωʟ-isOmega = omega-inductive , omega-minimal

isOmega-pins : (w : S) → ⟨ isOmega w ⟩ → fst w ≡ ω
isOmega-pins w w-isOmega = cong (λ (t : S) → fst t)
  (extensional {a = w} {b = ωʟ} (λ x → ⇔toPath
  (λ x∈w → w-isOmega .snd ωʟ omega-inductive x x∈w)
  (λ x∈ω → omega-minimal w (w-isOmega .fst) x x∈ω)))

power-isPowerSet : (a : S) → ⟨ isPowerSet (𝒫 a) a ⟩
power-isPowerSet a x =
    (λ x∈power → subst ⟨_⟩ (℩-spec (hasPower a) x) x∈power)
  , (λ x⊆a → subst ⟨_⟩ (sym (℩-spec (hasPower a) x)) x⊆a)

isPowerSet-pins : (p a : S) → ⟨ isPowerSet p a ⟩ → ⟨ p ≈ˢ 𝒫 a ⟩
isPowerSet-pins p a p-isPower = cong (λ (t : S) → fst t)
  (extensional {a = p} {b = 𝒫 a} (λ x → ⇔toPath
  (λ x∈p → subst ⟨_⟩ (sym (℩-spec (hasPower a) x))
    (p-isPower x .fst x∈p))
  (λ x∈power → p-isPower x .snd
    (subst ⟨_⟩ (℩-spec (hasPower a) x) x∈power))))
