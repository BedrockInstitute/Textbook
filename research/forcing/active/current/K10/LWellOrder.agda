{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LWellOrder {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_ )
open import FOL.Semantics using ( presented )
import FOL.Semantics
open import L.Constructible {ℓ} using ( 𝒮ʟ; Lset; Lset-mono; Lset→isL )
open import L.Choice.FirstIntersectionStage {ℓ} lem using ( stage-below; stageBound )
open import L.Choice.StageOrders {ℓ} lem using ( Mem; relOf )
open import L.Choice.InternalWellOrder {ℓ} lem using ( module Bound )
open import L.Coding.Model {ℓ} using ( appAt-adequate )
open import L.WellOrder.Base {ℓ-suc ℓ} using ( Tri; lt; eq; gt; module SWO; leastOfFormula )
open import Forcing.Coding 𝒮ʟ using ( Entry; entry-reading )
open import Forcing.WellOrder 𝒮ʟ using ( WellOrder; HasWellOrder )
open import Cubical.HITs.CumulativeHierarchy.Base using ( _∈_ )
open import V.Coding {ℓ} using ( pr )

open hPropView 𝒮ʟ
open import FOL.ZFModel 𝒮ʟ using ( _⊆ˢ_ )
open FOL.Semantics.At 𝒮ʟ S id using ( _⊨_ )

entry-ambient : (x y W : S) → Entry x y W ≡ (pr (fst x) (fst y) ∈ fst W)
entry-ambient x y W = sym (entry-reading zero (suc zero) (suc (suc zero)) (x ∷ y ∷ W ∷ []))
  ∙ appAt-adequate (suc (suc zero)) zero (suc zero) (x ∷ y ∷ W ∷ [])

module OnSet (A : S) where

  private module B = Bound (fst A) (snd A) using ( boundOrd; boundOrd-ord; boundOrder; orderL; orderL-fill; orderL-rep )
  private module Order = SWO B.boundOrder using ( irr∙; trans∙; tri∙ )

  W : S
  W = B.orderL

  bounded : (x : S) → ⟨ x ∈ˢ A ⟩ → ⟨ fst x ∈ Lset B.boundOrd ⟩
  bounded x hx = Lset-mono (stageBound (fst A) (snd A) .snd .snd .snd)
    (stage-below (fst A) (snd A) (fst x) hx)

  elt : Mem (Lset B.boundOrd) → S
  elt m = fst m , Lset→isL B.boundOrd B.boundOrd-ord (fst m) (snd m)

  fill : (x y : S) (hx : ⟨ x ∈ˢ A ⟩) (hy : ⟨ y ∈ˢ A ⟩)
    → relOf B.boundOrder (fst x , bounded x hx) (fst y , bounded y hy)
    → ⟨ Entry x y W ⟩
  fill x y hx hy less = subst ⟨_⟩ (sym (entry-ambient x y W))
    (B.orderL-fill (fst x , bounded x hx) (fst y , bounded y hy) less)

  rep : (x y : S) (hx : ⟨ x ∈ˢ A ⟩) (hy : ⟨ y ∈ˢ A ⟩)
    → ⟨ Entry x y W ⟩
    → relOf B.boundOrder (fst x , bounded x hx) (fst y , bounded y hy)
  rep x y hx hy entry = B.orderL-rep (fst x , bounded x hx) (fst y , bounded y hy)
    (subst ⟨_⟩ (entry-ambient x y W) entry)

  private
    Cell : S → Mem (Lset B.boundOrd) → hProp (ℓ-suc ℓ)
    Cell D m = fst m ∈ fst D

    definedCell : (D : S)
      → FOL.Semantics.FormulaPredicate 𝒮ʟ (Mem (Lset B.boundOrd)) S id (Cell D)
    definedCell D = presented 1 (var zero ∈̇ con D) (λ m → elt m ∷ []) (λ m → refl)

    minimum : (D : S) → ⟨ D ⊆ˢ A ⟩ → ⟨ ∃[ x ∶ S ] x ∈ˢ D ⟩
      → ⟨ ∃[ x ∶ S ] (x ∈ˢ D) ⊓ (∀[ y ∶ S ] (y ∈ˢ D) ⇒ (Entry y x W ⇒ ⊥ {ℓ-suc ℓ})) ⟩
    minimum D contained inhabited = ∣ elt m , fst least , no-predecessor ∣₁
      where
      candidates : ∥ Σ[ n ∶ Mem (Lset B.boundOrd) ] ⟨ Cell D n ⟩ ∥₁
      candidates = map₁ (λ { (x , hx) → (fst x , bounded x (contained x hx)) , hx }) inhabited
      least-data = leastOfFormula B.boundOrder (definedCell D) lem candidates
      m = fst least-data
      least = snd least-data
      no-predecessor : (y : S) → ⟨ y ∈ˢ D ⟩ → ⟨ Entry y (elt m) W ⟩ → ⟨ ⊥ {ℓ-suc ℓ} ⟩
      no-predecessor y hy entry = lift (snd least (fst y , bounded y (contained y hy)) hy
        (B.orderL-rep (fst y , bounded y (contained y hy)) m
          (subst ⟨_⟩ (entry-ambient y (elt m) W) entry)))

  well-ordered : ⟨ WellOrder A W ⟩
  well-ordered =
    (λ x hx entry → lift (Order.irr∙ (fst x , bounded x hx) (rep x x hx hx entry))) ,
    (λ x hx y hy v hv first second → fill x v hx hv
      (Order.trans∙ (fst x , bounded x hx) (fst y , bounded y hy) (fst v , bounded v hv)
        (rep x y hx hy first) (rep y v hy hv second))) ,
    compare , (λ D h → minimum D (fst h) (snd h))
    where
    compare : (x : S) → ⟨ x ∈ˢ A ⟩ → (y : S) → ⟨ y ∈ˢ A ⟩
      → ⟨ (x ≈ˢ y) ⊔ (Entry x y W ⊔ Entry y x W) ⟩
    compare x hx y hy = cases (Order.tri∙ (fst x , bounded x hx) (fst y , bounded y hy))
      where
      cases : Tri (relOf B.boundOrder (fst x , bounded x hx) (fst y , bounded y hy))
        ((fst x , bounded x hx) ≡ (fst y , bounded y hy))
        (relOf B.boundOrder (fst y , bounded y hy) (fst x , bounded x hx))
        → ⟨ (x ≈ˢ y) ⊔ (Entry x y W ⊔ Entry y x W) ⟩
      cases (lt less) = ∣ inr ∣ inl (fill x y hx hy less) ∣₁ ∣₁
      cases (eq equal) = ∣ inl (cong fst equal) ∣₁
      cases (gt greater) = ∣ inr ∣ inr (fill y x hy hx greater) ∣₁ ∣₁

hasWellOrder : HasWellOrder
hasWellOrder A = ∣ OnSet.W A , OnSet.well-ordered A ∣₁
