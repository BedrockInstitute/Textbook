{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude

module K15.PairComparison {ℓ : Level} where

open import FOL.ZFStructure using ( module hPropView )
open import L.Constructible {ℓ} using ( 𝒮ʟ; isL-trans )
open import V.Hierarchy {ℓ} using ( extensionalV )
open import V.Coding {ℓ} using ( pr )
open import V.Model {ℓ} using ( pair-spec; pair-singleton )
open import L.Axioms.Numerals {ℓ} using ( pairʟ; pairʟ-fst )

open import Cubical.HITs.CumulativeHierarchy.Base using ( V; _∈_; setIsSet )
open import Cubical.HITs.CumulativeHierarchy.Constructions using ( ⁅_⁆s; ⁅_,_⁆ )
open import Cubical.Functions.Logic using ( ⇔toPath )
open import Cubical.Data.Sum using ( _⊎_; inl; inr )
import Cubical.HITs.PropositionalTruncation as PT
open PT using ( ∣_∣₁; ∥_∥₁ )

open hPropView 𝒮ʟ using ( S )

open import Compatibility.CardinalSyntax 𝒮ʟ using ( isSingleton; isPair; isKPair )

pair-out : (a b w : V ℓ) → ⟨ w ∈ ⁅ a , b ⁆ ⟩ → ∥ (w ≡ a) ⊎ (w ≡ b) ∥₁
pair-out a b w h = subst ⟨_⟩ (pair-spec a b w) h

pair-inl : (a b w : V ℓ) → w ≡ a → ⟨ w ∈ ⁅ a , b ⁆ ⟩
pair-inl a b w e = subst ⟨_⟩ (sym (pair-spec a b w)) ∣ inl e ∣₁

pair-inr : (a b w : V ℓ) → w ≡ b → ⟨ w ∈ ⁅ a , b ⁆ ⟩
pair-inr a b w e = subst ⟨_⟩ (sym (pair-spec a b w)) ∣ inr e ∣₁

sgl-out : (a w : V ℓ) → ⟨ w ∈ ⁅ a ⁆s ⟩ → w ≡ a
sgl-out a w h = PT.rec (setIsSet w a) (λ { (inl e) → e ; (inr e) → e })
  (pair-out a a w (subst (λ v → ⟨ w ∈ v ⟩) (sym (pair-singleton a)) h))

sgl-in : (a w : V ℓ) → w ≡ a → ⟨ w ∈ ⁅ a ⁆s ⟩
sgl-in a w e = subst (λ v → ⟨ w ∈ v ⟩) (pair-singleton a) (pair-inl a a w e)

member : (p : S) (w : V ℓ) → ⟨ w ∈ fst p ⟩ → S
member p w h = w , isL-trans h (snd p)

pairS : S → S → S
pairS x y = pairʟ x y

pairS-fst : (x y : S) → fst (pairS x y) ≡ ⁅ fst x , fst y ⁆
pairS-fst x y = pairʟ-fst x y

sglS : S → S
sglS x = pairʟ x x

sglS-fst : (x : S) → fst (sglS x) ≡ ⁅ fst x ⁆s
sglS-fst x = pairʟ-fst x x ∙ pair-singleton (fst x)

singleton-shape : (t x : S) → ⟨ isSingleton t x ⟩ → fst t ≡ ⁅ fst x ⁆s
singleton-shape t x (x∈t , uniq) = extensionalV step
  where
  step : (w : V ℓ) → (w ∈ fst t) ≡ (w ∈ ⁅ fst x ⁆s)
  step w = ⇔toPath
    (λ h → sgl-in (fst x) w (uniq (member t w h) h))
    (λ h → subst (λ v → ⟨ v ∈ fst t ⟩) (sym (sgl-out (fst x) w h)) x∈t)

shape-singleton : (t x : S) → fst t ≡ ⁅ fst x ⁆s → ⟨ isSingleton t x ⟩
shape-singleton t x e =
    subst (λ v → ⟨ fst x ∈ v ⟩) (sym e) (sgl-in (fst x) (fst x) refl)
  , (λ u u∈ → sgl-out (fst x) (fst u) (subst (λ v → ⟨ fst u ∈ v ⟩) e u∈))

pair-shape : (t x y : S) → ⟨ isPair t x y ⟩ → fst t ≡ ⁅ fst x , fst y ⁆
pair-shape t x y (x∈t , y∈t , alt) = extensionalV step
  where
  step : (w : V ℓ) → (w ∈ fst t) ≡ (w ∈ ⁅ fst x , fst y ⁆)
  step w = ⇔toPath
    (λ h → PT.rec (snd (w ∈ ⁅ fst x , fst y ⁆))
      (λ { (inl e) → pair-inl (fst x) (fst y) w e
         ; (inr e) → pair-inr (fst x) (fst y) w e })
      (alt (member t w h) h))
    (λ h → PT.rec (snd (w ∈ fst t))
      (λ { (inl e) → subst (λ v → ⟨ v ∈ fst t ⟩) (sym e) x∈t
         ; (inr e) → subst (λ v → ⟨ v ∈ fst t ⟩) (sym e) y∈t })
      (pair-out (fst x) (fst y) w h))

shape-pair : (t x y : S) → fst t ≡ ⁅ fst x , fst y ⁆ → ⟨ isPair t x y ⟩
shape-pair t x y e =
    subst (λ v → ⟨ fst x ∈ v ⟩) (sym e) (pair-inl (fst x) (fst y) (fst x) refl)
  , subst (λ v → ⟨ fst y ∈ v ⟩) (sym e) (pair-inr (fst x) (fst y) (fst y) refl)
  , (λ u u∈ → pair-out (fst x) (fst y) (fst u) (subst (λ v → ⟨ fst u ∈ v ⟩) e u∈))

sgl∈p : (p x y : S) → ⟨ isKPair p x y ⟩ → ⟨ ⁅ fst x ⁆s ∈ fst p ⟩
sgl∈p p x y h = subst (λ v → ⟨ v ∈ fst p ⟩) (sglS-fst x)
  (h (sglS x) .snd ∣ inl (shape-singleton (sglS x) x (sglS-fst x)) ∣₁)

pair∈p : (p x y : S) → ⟨ isKPair p x y ⟩ → ⟨ ⁅ fst x , fst y ⁆ ∈ fst p ⟩
pair∈p p x y h = subst (λ v → ⟨ v ∈ fst p ⟩) (pairS-fst x y)
  (h (pairS x y) .snd ∣ inr (shape-pair (pairS x y) x y (pairS-fst x y)) ∣₁)

pair-to-pr : (p x y : S) → ⟨ isKPair p x y ⟩ → fst p ≡ pr (fst x) (fst y)
pair-to-pr p x y h = extensionalV step
  where
  step : (w : V ℓ) → (w ∈ fst p) ≡ (w ∈ pr (fst x) (fst y))
  step w = ⇔toPath
    (λ w∈ → PT.rec (snd (w ∈ pr (fst x) (fst y)))
      (λ { (inl s) → pair-inl ⁅ fst x ⁆s ⁅ fst x , fst y ⁆ w
                       (singleton-shape (member p w w∈) x s)
         ; (inr q) → pair-inr ⁅ fst x ⁆s ⁅ fst x , fst y ⁆ w
                       (pair-shape (member p w w∈) x y q) })
      (h (member p w w∈) .fst w∈))
    (λ w∈ → PT.rec (snd (w ∈ fst p))
      (λ { (inl e) → subst (λ v → ⟨ v ∈ fst p ⟩) (sym e) (sgl∈p p x y h)
         ; (inr e) → subst (λ v → ⟨ v ∈ fst p ⟩) (sym e) (pair∈p p x y h) })
      (pair-out ⁅ fst x ⁆s ⁅ fst x , fst y ⁆ w w∈))

pr-to-pair : (p x y : S) → fst p ≡ pr (fst x) (fst y) → ⟨ isKPair p x y ⟩
pr-to-pair p x y e t = fwd , bwd
  where
  fwd : ⟨ fst t ∈ fst p ⟩ → ∥ ⟨ isSingleton t x ⟩ ⊎ ⟨ isPair t x y ⟩ ∥₁
  fwd t∈ = PT.map
    (λ { (inl q) → inl (shape-singleton t x q)
       ; (inr q) → inr (shape-pair t x y q) })
    (pair-out ⁅ fst x ⁆s ⁅ fst x , fst y ⁆ (fst t)
      (subst (λ v → ⟨ fst t ∈ v ⟩) e t∈))

  bwd : ∥ ⟨ isSingleton t x ⟩ ⊎ ⟨ isPair t x y ⟩ ∥₁ → ⟨ fst t ∈ fst p ⟩
  bwd = PT.rec (snd (fst t ∈ fst p))
    (λ { (inl s) → subst (λ v → ⟨ fst t ∈ v ⟩) (sym e)
                     (pair-inl ⁅ fst x ⁆s ⁅ fst x , fst y ⁆ (fst t)
                       (singleton-shape t x s))
       ; (inr q) → subst (λ v → ⟨ fst t ∈ v ⟩) (sym e)
                     (pair-inr ⁅ fst x ⁆s ⁅ fst x , fst y ⁆ (fst t)
                       (pair-shape t x y q)) })
