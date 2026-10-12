{-# OPTIONS --cubical --safe #-}
-- The set constructions of ZF in V𝔅, each with its membership specification.
-- All are defined from canonical presentations; the only axiom is ΩResizing.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Logic using (isProp⟨⟩)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Data.Nat using (ℕ; zero; suc)

open import Null
open import VB
open import VBExt
open import Resizing
open import Logic
open import Presentation


module Constructions {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
open Codes Ωr
open Canonical Ωr public

private
  V = V𝔅 ℓ

----------------------------------------------------------------------
-- Pairing.

pair : V → V → V
pair a b = sett (Unit* {ℓ} ⊎ Unit* {ℓ}) (⊎.rec (λ _ → a) (λ _ → b))

pair→ : {a b z : V} → z ∈ₜ pair a b → ∥ (z ≡ a) ⊎ (z ≡ b) ∥ᶜ[ ℓ ]
pair→ m = bindᶜ m λ { (inl _ , p) → ∣ inl (sym p) ∣ᶜ ; (inr _ , p) → ∣ inr (sym p) ∣ᶜ }

pair← : {a b z : V} → ∥ (z ≡ a) ⊎ (z ≡ b) ∥ᶜ[ ℓ ] → z ∈ₜ pair a b
pair← t = bindᶜ t λ { (inl p) → ∣ inl tt* , sym p ∣ᶜ ; (inr p) → ∣ inr tt* , sym p ∣ᶜ }

----------------------------------------------------------------------
-- Unions of small families, and of sets.

⋃ᶠ : (X : Type ℓ) → (X → V) → V
⋃ᶠ X f = sett (Σ[ x ∈ X ] ⟪ f x ⟫) (λ (x , t) → mem (f x) t)

⋃ᶠ→ : (X : Type ℓ) (f : X → V) {z : V} → z ∈ₜ ⋃ᶠ X f → ∥ Σ[ x ∈ X ] z ∈ₜ f x ∥ᶜ[ ℓ ]
⋃ᶠ→ X f m = bindᶜ m λ ((x , t) , p) → ∣ x , subst (_∈ₜ f x) p (mem∈ (f x) t) ∣ᶜ

⋃ᶠ← : (X : Type ℓ) (f : X → V) {z : V} → ∥ Σ[ x ∈ X ] z ∈ₜ f x ∥ᶜ[ ℓ ] → z ∈ₜ ⋃ᶠ X f
⋃ᶠ← X f t = bindᶜ t λ (x , m) → ∣ (x , index (f x) m) , mem-index (f x) m ∣ᶜ

-- Two families with the same members (up to the sheaf existential) have equal unions.
⋃ᶠ-ext : (X Y : Type ℓ) (f : X → V) (g : Y → V)
       → (∀ x → ∥ Σ[ y ∈ Y ] g y ≡ f x ∥ᶜ[ ℓ ])
       → (∀ y → ∥ Σ[ x ∈ X ] f x ≡ g y ∥ᶜ[ ℓ ])
       → ⋃ᶠ X f ≡ ⋃ᶠ Y g
⋃ᶠ-ext X Y f g fg gf = extensionality _ _
  (λ z m → ⋃ᶠ← Y g (bindᶜ (⋃ᶠ→ X f m) λ (x , zx) →
                 bindᶜ (fg x) λ (y , q) → ∣ y , subst (z ∈ₜ_) (sym q) zx ∣ᶜ))
  (λ z m → ⋃ᶠ← X f (bindᶜ (⋃ᶠ→ Y g m) λ (y , zy) →
                 bindᶜ (gf y) λ (x , q) → ∣ x , subst (z ∈ₜ_) (sym q) zy ∣ᶜ))

⋃ : V → V
⋃ v = ⋃ᶠ ⟪ v ⟫ (mem v)

⋃→ : {v z : V} → z ∈ₜ ⋃ v → ∥ Σ[ y ∈ V ] (y ∈ₜ v) × (z ∈ₜ y) ∥ᶜ[ ℓ ]
⋃→ {v} m = bindᶜ (⋃ᶠ→ ⟪ v ⟫ (mem v) m) λ (s , zs) → ∣ mem v s , mem∈ v s , zs ∣ᶜ

⋃← : {v z : V} → ∥ Σ[ y ∈ V ] (y ∈ₜ v) × (z ∈ₜ y) ∥ᶜ[ ℓ ] → z ∈ₜ ⋃ v
⋃← {v} {z} t = ⋃ᶠ← ⟪ v ⟫ (mem v) (bindᶜ t λ (y , yv , zy) →
  ∣ index v yv , subst (z ∈ₜ_) (sym (mem-index v yv)) zy ∣ᶜ)

----------------------------------------------------------------------
-- Separation, for every null predicate (in particular every formula).

module _ (v : V) (φ : V → hProp (ℓ-suc ℓ)) (nφ : ∀ z → isNull ℓ (φ z)) where
  private
    small-φ : ⟪ v ⟫ → hProp ℓ
    small-φ s = fst (rsz (φ (mem v s)))

    eφ : (s : ⟪ v ⟫) → ⟨ φ (mem v s) ⟩ ≃ ⟨ small-φ s ⟩
    eφ s = snd (rsz (φ (mem v s)))

  separate : V
  separate = sett (Σ[ s ∈ ⟪ v ⟫ ] ⟨ small-φ s ⟩) (λ (s , _) → mem v s)

  separate→ : {z : V} → z ∈ₜ separate → (z ∈ₜ v) × ⟨ φ z ⟩
  separate→ {z} = sett-out (_ , isProp× (isPropMemb z v) (isProp⟨⟩ (φ z)))
    (null× (fst (z ∈ v)) (φ z) (snd (z ∈ v)) (nφ z))
    λ (s , r) p → subst (_∈ₜ v) p (mem∈ v s) , subst (λ u → ⟨ φ u ⟩) p (invEq (eφ s) r)

  separate← : {z : V} → (z ∈ₜ v) → ⟨ φ z ⟩ → z ∈ₜ separate
  separate← m φz = ∣ (index v m ,
    equivFun (eφ (index v m)) (subst (λ u → ⟨ φ u ⟩) (sym (mem-index v m)) φz)) ,
    mem-index v m ∣ᶜ

----------------------------------------------------------------------
-- Power set: the index type is ⟪ v ⟫ → Ω, small because Ω is.

subsetOf : (v : V) → (⟪ v ⟫ → Ω) → V
subsetOf v c = sett (Σ[ s ∈ ⟪ v ⟫ ] ⟨ decode (c s) ⟩) (λ (s , _) → mem v s)

𝒫 : V → V
𝒫 v = sett (⟪ v ⟫ → Ω) (subsetOf v)

null⊆ : (x y : V) → isNull ℓ (fst (x ⊆ᶜ y))
null⊆ x y = snd (x ⊆ᶜ y)

𝒫→ : {v x : V} → x ∈ₜ 𝒫 v → x ⊆ v
𝒫→ {v} {x} = sett-out (fst (x ⊆ᶜ v)) (null⊆ x v) λ c p z zx →
  sett-out (fst (z ∈ v)) (snd (z ∈ v)) (λ (s , _) q → subst (_∈ₜ v) q (mem∈ v s))
    (subst (z ∈ₜ_) (sym p) zx)

𝒫← : {v x : V} → x ⊆ v → x ∈ₜ 𝒫 v
𝒫← {v} {x} sub = ∣ c₀ , extensionality (subsetOf v c₀) x to from ∣ᶜ
  where
  c₀ : ⟪ v ⟫ → Ω
  c₀ s = code (fst (mem v s ∈ x))
  to : ∀ z → z ∈ₜ subsetOf v c₀ → z ∈ₜ x
  to z = sett-out (fst (z ∈ x)) (snd (z ∈ x))
    λ (s , dc) q → subst (_∈ₜ x) q (decode-code→ (fst (mem v s ∈ x)) dc)
  from : ∀ z → z ∈ₜ x → z ∈ₜ subsetOf v c₀
  from z zx = ∣ (index v (sub z zx) ,
    decode-code← (fst (mem v (index v (sub z zx)) ∈ x))
      (subst (_∈ₜ x) (sym (mem-index v (sub z zx))) zx)) ,
    mem-index v (sub z zx) ∣ᶜ

----------------------------------------------------------------------
-- Successor, numerals and ω.

succ : V → V
succ x = sett (⟪ x ⟫ ⊎ Unit* {ℓ}) (⊎.rec (mem x) (λ _ → x))

succ→ : {x z : V} → z ∈ₜ succ x → ∥ (z ∈ₜ x) ⊎ (z ≡ x) ∥ᶜ[ ℓ ]
succ→ {x} m = bindᶜ m λ { (inl s , p) → ∣ inl (subst (_∈ₜ x) p (mem∈ x s)) ∣ᶜ
                        ; (inr _ , p) → ∣ inr (sym p) ∣ᶜ }

succ← : {x z : V} → ∥ (z ∈ₜ x) ⊎ (z ≡ x) ∥ᶜ[ ℓ ] → z ∈ₜ succ x
succ← {x} t = bindᶜ t λ { (inl m) → ∣ inl (index x m) , mem-index x m ∣ᶜ
                        ; (inr p) → ∣ inr tt* , sym p ∣ᶜ }

self∈succ : (x : V) → x ∈ₜ succ x
self∈succ x = ∣ inr tt* , refl ∣ᶜ

numeral : ℕ → V
numeral zero = ∅
numeral (suc n) = succ (numeral n)

ω : V
ω = sett (Lift ℕ) (λ n → numeral (lower n))

ω→ : {z : V} → z ∈ₜ ω → ∥ Σ[ n ∈ Lift ℕ ] z ≡ numeral (lower n) ∥ᶜ[ ℓ ]
ω→ m = bindᶜ m λ (n , p) → ∣ n , sym p ∣ᶜ

ω← : {z : V} → ∥ Σ[ n ∈ Lift ℕ ] z ≡ numeral (lower n) ∥ᶜ[ ℓ ] → z ∈ₜ ω
ω← t = bindᶜ t λ (n , p) → ∣ n , sym p ∣ᶜ
