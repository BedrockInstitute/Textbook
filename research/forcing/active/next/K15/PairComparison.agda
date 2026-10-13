{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )

module K15.PairComparison {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; extensionality )
open import V.Description using ( ∈→; ∈←; ≈→; ≈←; stable∈ )
open import V.Constructions {ℓ} Ω♯r using ( ⁅_⁆s; singl→; singl←; ⁅_,_⁆; pair→; pair←; pair-singleton )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ; isL-trans )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( pairʟ; pairʟ-fst )
open import Forcing.Stable using ( ¬¬♯; _∨̄_; rec¬¬; ∣_∣¬¬; map¬¬; absurd¬¬; strong→weak )

open ZFStructure 𝒮̄ʟ using ( S; _∈ˢ_ )

open import Compatibility.CardinalSyntax 𝒮̄ʟ using ( isSingleton; isPair; isKPair )

private
  rec∈ : ∀ {ℓx} {X : Type ℓx} (w a : V♯) → (X → ⟨ w ∈ a ⟩♯) → ⟨ ¬¬♯ X ⟩♯ → ⟨ w ∈ a ⟩♯
  rec∈ w a f nn = stable∈ w a λ k → absurd¬¬ (λ x → k (f x)) nn

member : (p : S) (w : V♯) → ⟨ w ∈ fst p ⟩♯ → S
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
  (λ w h → singl← (≈→ (uniq (member t w h) (∈← h))))
  (λ w h → subst (λ v → ⟨ v ∈ fst t ⟩♯) (sym (singl→ h)) (∈→ x∈t))

shape-singleton : (t x : S) → fst t ≡ ⁅ fst x ⁆s → ⟨ isSingleton t x ⟩♯
shape-singleton t x e =
    ∈← (subst (λ v → ⟨ fst x ∈ v ⟩♯) (sym e) (singl← refl))
  , (λ u u∈ → ≈← (singl→ (subst (λ v → ⟨ fst u ∈ v ⟩♯) e (∈→ u∈))))

pair-shape : (t x y : S) → ⟨ isPair t x y ⟩♯ → fst t ≡ ⁅ fst x , fst y ⁆
pair-shape t x y (x∈t , y∈t , alt) = extensionality (fst t) ⁅ fst x , fst y ⁆
  (λ w h → rec∈ w ⁅ fst x , fst y ⁆ (λ c → pair← ∣ ⊎-rec (λ e → inl (≈→ e)) (λ e → inr (≈→ e)) c ∣♯)
    (alt (member t w h) (∈← h)))
  (λ w h → rec∈ w (fst t)
    (⊎-rec (λ e → subst (λ v → ⟨ v ∈ fst t ⟩♯) (sym e) (∈→ x∈t))
           (λ e → subst (λ v → ⟨ v ∈ fst t ⟩♯) (sym e) (∈→ y∈t)))
    (strong→weak (pair→ h)))

shape-pair : (t x y : S) → fst t ≡ ⁅ fst x , fst y ⁆ → ⟨ isPair t x y ⟩♯
shape-pair t x y e =
    ∈← (subst (λ v → ⟨ fst x ∈ v ⟩♯) (sym e) (pair← ∣ inl refl ∣♯))
  , ∈← (subst (λ v → ⟨ fst y ∈ v ⟩♯) (sym e) (pair← ∣ inr refl ∣♯))
  , (λ u u∈ → map¬¬ (⊎-rec (λ q → inl (≈← q)) (λ q → inr (≈← q)))
      (strong→weak (pair→ (subst (λ v → ⟨ fst u ∈ v ⟩♯) e (∈→ u∈)))))

sgl∈p : (p x y : S) → ⟨ isKPair p x y ⟩♯ → ⟨ ⁅ fst x ⁆s ∈ fst p ⟩♯
sgl∈p p x y h = subst (λ v → ⟨ v ∈ fst p ⟩♯) (sglS-fst x)
  (∈→ (h (sglS x) .snd ∣ inl (shape-singleton (sglS x) x (sglS-fst x)) ∣¬¬))

pair∈p : (p x y : S) → ⟨ isKPair p x y ⟩♯ → ⟨ ⁅ fst x , fst y ⁆ ∈ fst p ⟩♯
pair∈p p x y h = subst (λ v → ⟨ v ∈ fst p ⟩♯) (pairS-fst x y)
  (∈→ (h (pairS x y) .snd ∣ inr (shape-pair (pairS x y) x y (pairS-fst x y)) ∣¬¬))

pair-to-pr : (p x y : S) → ⟨ isKPair p x y ⟩♯ → fst p ≡ pr (fst x) (fst y)
pair-to-pr p x y h = extensionality (fst p) (pr (fst x) (fst y)) to from
  where
  to : (w : V♯) → ⟨ w ∈ fst p ⟩♯ → ⟨ w ∈ pr (fst x) (fst y) ⟩♯
  to w w∈ = rec∈ w (pr (fst x) (fst y))
    (⊎-rec (λ s → pair← ∣ inl (singleton-shape (member p w w∈) x s) ∣♯)
           (λ q → pair← ∣ inr (pair-shape (member p w w∈) x y q) ∣♯))
    (h (member p w w∈) .fst (∈← w∈))

  from : (w : V♯) → ⟨ w ∈ pr (fst x) (fst y) ⟩♯ → ⟨ w ∈ fst p ⟩♯
  from w w∈ = rec∈ w (fst p)
    (⊎-rec (λ e → subst (λ v → ⟨ v ∈ fst p ⟩♯) (sym e) (sgl∈p p x y h))
           (λ e → subst (λ v → ⟨ v ∈ fst p ⟩♯) (sym e) (pair∈p p x y h)))
    (strong→weak (pair→ w∈))

pr-to-pair : (p x y : S) → fst p ≡ pr (fst x) (fst y) → ⟨ isKPair p x y ⟩♯
pr-to-pair p x y e t = fwd , bwd
  where
  fwd : ⟨ t ∈ˢ p ⟩♯ → ⟨ isSingleton t x ∨̄ isPair t x y ⟩♯
  fwd t∈ = map¬¬ (⊎-rec (λ q → inl (shape-singleton t x q)) (λ q → inr (shape-pair t x y q)))
    (strong→weak (pair→ (subst (λ v → ⟨ fst t ∈ v ⟩♯) e (∈→ t∈))))

  bwd : ⟨ isSingleton t x ∨̄ isPair t x y ⟩♯ → ⟨ t ∈ˢ p ⟩♯
  bwd = rec¬¬ (t ∈ˢ p)
    (⊎-rec (λ s → ∈← (subst (λ v → ⟨ fst t ∈ v ⟩♯) (sym e) (pair← ∣ inl (singleton-shape t x s) ∣♯)))
           (λ q → ∈← (subst (λ v → ⟨ fst t ∈ v ⟩♯) (sym e) (pair← ∣ inr (pair-shape t x y q) ∣♯))))
