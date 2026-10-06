{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K15.OrdinalComparison {ℓ : Level} where

open import FOL.ZFStructure using ( module hPropView )
open import V.Hierarchy {ℓ} using ( 𝒮ᵥ; regularityV )
open import L.Constructible {ℓ}
  using ( 𝒮ʟ; IsOrd; isPropIsOrd; isTransV; isL; isL-trans )
open import L.Ordinal {ℓ} using ( mem-ord )

open import Compatibility.CardinalSyntax 𝒮ʟ using ( Ω; isOrdinal; isTransitiveSet )

import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open PT using ( ∣_∣₁ )
open import Cubical.Data.Sum using ( _⊎_; inl; inr )
open import Cubical.Functions.Logic using ( ⇔toPath )
import Cubical.Induction.WellFounded as WF


module Amb = hPropView 𝒮ᵥ using ( _∈ˢ_; S )

open hPropView 𝒮ʟ using ( S; _∈ˢ_; _≈ˢ_ )

Sᵥ : Type (ℓ-suc ℓ)
Sᵥ = Amb.S

_∈ᵥ_ : Sᵥ → Sᵥ → Ω
x ∈ᵥ y = x Amb.∈ˢ y

infix 20 _∈ᵥ_

module Lin (lem : LEM (ℓ-suc ℓ)) where
  open import L.Ordinal.Linear {ℓ} lem public using ( Tri; ord-tri )

no2 : (x y : Sᵥ) → ⟨ x ∈ᵥ y ⟩ → ⟨ y ∈ᵥ x ⟩ → Empty.⊥
no2 = WF.WFI.induction regularityV {P = Cyc2} step
  where
  Cyc2 : Sᵥ → Type (ℓ-suc ℓ)
  Cyc2 x = (y : Sᵥ) → ⟨ x ∈ᵥ y ⟩ → ⟨ y ∈ᵥ x ⟩ → Empty.⊥

  step : (x : Sᵥ) → (∀ w → ⟨ w ∈ᵥ x ⟩ → Cyc2 w) → Cyc2 x
  step x ih y x∈y y∈x = ih y y∈x x y∈x x∈y

no3 : (x y z : Sᵥ) → ⟨ x ∈ᵥ y ⟩ → ⟨ y ∈ᵥ z ⟩ → ⟨ z ∈ᵥ x ⟩ → Empty.⊥
no3 = WF.WFI.induction regularityV {P = Cyc3} step
  where
  Cyc3 : Sᵥ → Type (ℓ-suc ℓ)
  Cyc3 x = (y z : Sᵥ) → ⟨ x ∈ᵥ y ⟩ → ⟨ y ∈ᵥ z ⟩ → ⟨ z ∈ᵥ x ⟩ → Empty.⊥

  step : (x : Sᵥ) → (∀ w → ⟨ w ∈ᵥ x ⟩ → Cyc3 w) → Cyc3 x
  step x ih y z x∈y y∈z z∈x = ih z z∈x x y z∈x x∈y y∈z

memᴸ : (a : S) (x : Sᵥ) → ⟨ x ∈ᵥ fst a ⟩ → S
memᴸ a x x∈a = x , isL-trans x∈a (snd a)

ord-to : (α : S) → ⟨ isOrdinal α ⟩ → IsOrd (fst α)
ord-to α (tr , lin) = trans-α , mem-trans
  where
  trans-α : isTransV (fst α)
  trans-α {x} {y} y∈x x∈α = tr xᴸ x∈α yᴸ y∈x
    where
    xᴸ : S
    xᴸ = memᴸ α x x∈α

    yᴸ : S
    yᴸ = memᴸ xᴸ y y∈x

  mem-trans : (x : Sᵥ) → ⟨ x ∈ᵥ fst α ⟩ → isTransV x
  mem-trans x x∈α {y} {z} z∈y y∈x = PT.rec (snd (z ∈ᵥ x)) outer compared
    where
    y∈α : ⟨ y ∈ᵥ fst α ⟩
    y∈α = trans-α y∈x x∈α

    z∈α : ⟨ z ∈ᵥ fst α ⟩
    z∈α = trans-α z∈y y∈α

    xᴸ : S
    xᴸ = memᴸ α x x∈α

    zᴸ : S
    zᴸ = memᴸ α z z∈α

    compared : ⟨ (zᴸ ∈ˢ xᴸ) ⊔ ((zᴸ ≈ˢ xᴸ) ⊔ (xᴸ ∈ˢ zᴸ)) ⟩
    compared = lin zᴸ z∈α xᴸ x∈α

    inner : (z ≡ x) ⊎ ⟨ x ∈ᵥ z ⟩ → ⟨ z ∈ᵥ x ⟩
    inner (inl z≡x) =
      Empty.rec (no2 x y (subst (λ w → ⟨ w ∈ᵥ y ⟩) z≡x z∈y) y∈x)
    inner (inr x∈z) = Empty.rec (no3 x z y x∈z z∈y y∈x)

    outer : ⟨ z ∈ᵥ x ⟩ ⊎ ⟨ (zᴸ ≈ˢ xᴸ) ⊔ (xᴸ ∈ˢ zᴸ) ⟩ → ⟨ z ∈ᵥ x ⟩
    outer (inl z∈x) = z∈x
    outer (inr rest) = PT.rec (snd (z ∈ᵥ x)) inner rest

ord-from : (lem : LEM (ℓ-suc ℓ)) (α : S) → IsOrd (fst α) → ⟨ isOrdinal α ⟩
ord-from lem α ordα = trans-int , lin-int
  where
  trans-int : ⟨ isTransitiveSet α ⟩
  trans-int x x∈α y y∈x = fst ordα y∈x x∈α

  lin-int : (x : S) → ⟨ x ∈ˢ α ⟩ → (y : S) → ⟨ y ∈ˢ α ⟩
          → ⟨ (x ∈ˢ y) ⊔ ((x ≈ˢ y) ⊔ (y ∈ˢ x)) ⟩
  lin-int x x∈α y y∈α = inject (Lin.ord-tri lem (fst x) ordx (fst y) ordy)
    where
    ordx : IsOrd (fst x)
    ordx = mem-ord {A = fst α} ordα (fst x) x∈α

    ordy : IsOrd (fst y)
    ordy = mem-ord {A = fst α} ordα (fst y) y∈α

    inject : Lin.Tri lem (fst x) (fst y)
           → ⟨ (x ∈ˢ y) ⊔ ((x ≈ˢ y) ⊔ (y ∈ˢ x)) ⟩
    inject (inl x∈y)       = ∣ inl x∈y ∣₁
    inject (inr (inl x≡y)) = ∣ inr ∣ inl x≡y ∣₁ ∣₁
    inject (inr (inr y∈x)) = ∣ inr ∣ inr y∈x ∣₁ ∣₁

ord-agrees : (lem : LEM (ℓ-suc ℓ)) (α : S)
           → isOrdinal α ≡ (IsOrd (fst α) , isPropIsOrd (fst α))
ord-agrees lem α = ⇔toPath (ord-to α) (ord-from lem α)
