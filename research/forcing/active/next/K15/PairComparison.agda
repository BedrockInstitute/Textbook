{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )

module K15.PairComparison {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯; rec♯; map♯; module Connectives )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; extensionality )
open import V.Constructions {ℓ} Ω♯r using ( ⁅_⁆s; singl→; singl←; ⁅_,_⁆; pair→; pair←; pair-singleton )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL-trans )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( pairʟ; pairʟ-fst )

open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ} {ℓ-suc ℓ} using ( _∨̃_ )

open import Compatibility.CardinalSyntax 𝒮ʟ using ( isSingleton; isPair; isKPair )

member : (p : S) (w : V♯) → w ∈ᵗ fst p → S
member p w h = w , isL-trans h (snd p)

pairS : S → S → S
pairS x y = pairʟ x y

pairS-fst : (x y : S) → fst (pairS x y) ≡ ⁅ fst x , fst y ⁆
pairS-fst x y = pairʟ-fst x y

sglS : S → S
sglS x = pairʟ x x

sglS-fst : (x : S) → fst (sglS x) ≡ ⁅ fst x ⁆s
sglS-fst x = pairʟ-fst x x ∙ pair-singleton (fst x)

singleton-shape : (t x : S) → ⟨ isSingleton t x ⟩♯ → fst t ≡ ⁅ fst x ⁆s
singleton-shape t x (x∈t , uniq) = extensionality (fst t) ⁅ fst x ⁆s
  (λ w h → singl← (uniq (member t w h) h))
  (λ w h → subst (_∈ᵗ fst t) (sym (singl→ h)) x∈t)

shape-singleton : (t x : S) → fst t ≡ ⁅ fst x ⁆s → ⟨ isSingleton t x ⟩♯
shape-singleton t x e =
    subst (fst x ∈ᵗ_) (sym e) (singl← refl)
  , (λ u u∈ → singl→ (subst (fst u ∈ᵗ_) e u∈))

pair-shape : (t x y : S) → ⟨ isPair t x y ⟩♯ → fst t ≡ ⁅ fst x , fst y ⁆
pair-shape t x y (x∈t , y∈t , alt) = extensionality (fst t) ⁅ fst x , fst y ⁆
  (λ w h → pair← (alt (member t w h) h))
  (λ w h → rec♯ ((w ∈ fst t) .fst) ((w ∈ fst t) .snd)
    (⊎-rec (λ e → subst (_∈ᵗ fst t) (sym e) x∈t) (λ e → subst (_∈ᵗ fst t) (sym e) y∈t)) (pair→ h))

shape-pair : (t x y : S) → fst t ≡ ⁅ fst x , fst y ⁆ → ⟨ isPair t x y ⟩♯
shape-pair t x y e =
    subst (fst x ∈ᵗ_) (sym e) (pair← ∣ inl refl ∣♯)
  , subst (fst y ∈ᵗ_) (sym e) (pair← ∣ inr refl ∣♯)
  , (λ u u∈ → pair→ (subst (fst u ∈ᵗ_) e u∈))

sgl∈p : (p x y : S) → ⟨ isKPair p x y ⟩♯ → ⁅ fst x ⁆s ∈ᵗ fst p
sgl∈p p x y h = subst (_∈ᵗ fst p) (sglS-fst x)
  (h (sglS x) .snd ∣ inl (shape-singleton (sglS x) x (sglS-fst x)) ∣♯)

pair∈p : (p x y : S) → ⟨ isKPair p x y ⟩♯ → ⁅ fst x , fst y ⁆ ∈ᵗ fst p
pair∈p p x y h = subst (_∈ᵗ fst p) (pairS-fst x y)
  (h (pairS x y) .snd ∣ inr (shape-pair (pairS x y) x y (pairS-fst x y)) ∣♯)

pair-to-pr : (p x y : S) → ⟨ isKPair p x y ⟩♯ → fst p ≡ pr (fst x) (fst y)
pair-to-pr p x y h = extensionality (fst p) (pr (fst x) (fst y)) to from
  where
  to : (w : V♯) → w ∈ᵗ fst p → w ∈ᵗ pr (fst x) (fst y)
  to w w∈ = rec♯ ((w ∈ pr (fst x) (fst y)) .fst) ((w ∈ pr (fst x) (fst y)) .snd)
    (⊎-rec (λ s → pair← ∣ inl (singleton-shape (member p w w∈) x s) ∣♯)
           (λ q → pair← ∣ inr (pair-shape (member p w w∈) x y q) ∣♯))
    (h (member p w w∈) .fst w∈)

  from : (w : V♯) → w ∈ᵗ pr (fst x) (fst y) → w ∈ᵗ fst p
  from w w∈ = rec♯ ((w ∈ fst p) .fst) ((w ∈ fst p) .snd)
    (⊎-rec (λ e → subst (_∈ᵗ fst p) (sym e) (sgl∈p p x y h))
           (λ e → subst (_∈ᵗ fst p) (sym e) (pair∈p p x y h)))
    (pair→ w∈)

pr-to-pair : (p x y : S) → fst p ≡ pr (fst x) (fst y) → ⟨ isKPair p x y ⟩♯
pr-to-pair p x y e t = fwd , bwd
  where
  fwd : fst t ∈ᵗ fst p → ⟨ isSingleton t x ∨̃ isPair t x y ⟩♯
  fwd t∈ = map♯ (⊎-rec (λ q → inl (shape-singleton t x q)) (λ q → inr (shape-pair t x y q)))
    (pair→ (subst (fst t ∈ᵗ_) e t∈))

  bwd : ⟨ isSingleton t x ∨̃ isPair t x y ⟩♯ → fst t ∈ᵗ fst p
  bwd = rec♯ ((fst t ∈ fst p) .fst) ((fst t ∈ fst p) .snd)
    (⊎-rec (λ s → subst (fst t ∈ᵗ_) (sym e) (pair← ∣ inl (singleton-shape t x s) ∣♯))
           (λ q → subst (fst t ∈ᵗ_) (sym e) (pair← ∣ inr (pair-shape t x y q) ∣♯)))
