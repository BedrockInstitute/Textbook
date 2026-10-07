```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Von Neumann rank
<!--zh-->
# Von Neumann 秩
<!--ja-->
# von Neumann ランク
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Rank {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( isNull; ∣_∣♯; rec♯; hProp♯≡ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sep; trunc; 𝒮ᵥ; isSheafV♯; extensionalV; ∈-rec; ∈-rec-eq; ∈-induction )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( ⋃ᶠ; ⋃ᶠ→; ⋃ᶠ←; sucV; ∈sucV→; self∈sucV )
open import L.Constructible {ℓ} Ωr using ( IsOrd; IsOrdₚ; nullIsOrd )
open import L.Ordinal {ℓ} Ωr using ( suc-ord; setUnion-ord; mem-ord )
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

## The recursion

```agda
rankStep : (x : S) → (∀ y → y ∈ᵗ x → S) → S
rankStep x rec = ⋃ᶠ ⟪ x ⟫ (λ m → sucV (rec (⟪ x ⟫↪ m) (member x m)))

opaque
  rank : S → S
  rank = ∈-rec (λ _ → trunc) (λ _ → isSheafV♯) rankStep

  rank-compute : (x : S) → rank x ≡ rankStep x (λ y _ → rank y)
  rank-compute = ∈-rec-eq (λ _ → trunc) (λ _ → isSheafV♯) rankStep
```

## Rank strictly increases along membership

```agda
rank-mono : (x y : S) → x ∈ᵗ y → rank x ∈ᵗ rank y
rank-mono x y x∈y = subst (rank x ∈ᵗ_) (sym (rank-compute y))
  (⋃ᶠ← ∣ m , subst (λ w → rank x ∈ᵗ sucV (rank w)) (sym p) (self∈sucV (rank x)) ∣♯)
  where
  m : ⟪ y ⟫
  m = ∈-asFiber x∈y .fst
  p : ⟪ y ⟫↪ m ≡ x
  p = ∈-asFiber x∈y .snd
```

## Rank is an ordinal

```agda
rank-ord : (A : S) → IsOrd (rank A)
rank-ord = ∈-induction (λ A → IsOrdₚ (rank A)) (λ A → nullIsOrd (rank A)) step
  where
  step : (A : S) → (∀ y → y ∈ᵗ A → IsOrd (rank y)) → IsOrd (rank A)
  step A IH = subst IsOrd (sym (rank-compute A))
    (setUnion-ord ⟪ A ⟫ (λ m → sucV (rank (⟪ A ⟫↪ m)))
      (λ m → suc-ord (IH (⟪ A ⟫↪ m) (member A m))))
```

## Bounding a rank

```agda
rank-upper : (A β : S) → IsOrd β
           → ((y : S) → y ∈ᵗ A → rank y ∈ᵗ β)
           → (x : S) → x ∈ᵗ rank A → x ∈ᵗ β
rank-upper A β oβ bound x hx = rec♯ ((x ∈ˢ β) .fst) ((x ∈ˢ β) .snd) inSuc
  (⋃ᶠ→ (subst (x ∈ᵗ_) (rank-compute A) hx))
  where
  below : (m : ⟪ A ⟫) → rank (⟪ A ⟫↪ m) ∈ᵗ β
  below m = bound (⟪ A ⟫↪ m) (member A m)
  inSuc : Σ[ m ∶ ⟪ A ⟫ ] (x ∈ᵗ sucV (rank (⟪ A ⟫↪ m))) → x ∈ᵗ β
  inSuc (m , hm) = rec♯ ((x ∈ˢ β) .fst) ((x ∈ˢ β) .snd)
    (⊎-rec (λ h → oβ .fst h (below m)) (λ q → subst (_∈ᵗ β) (sym q) (below m)))
    (∈sucV→ hm)
```

## Ordinals are their own rank

```agda
rank-fix : (A : S) → IsOrd A → rank A ≡ A
rank-fix = ∈-induction Z nullZ step
  where
  Z : S → hProp (ℓ-suc ℓ)
  Z A = (IsOrd A → rank A ≡ A) , isPropΠ λ _ → trunc _ _
  nullZ : (A : S) → isNull ℓ (Z A)
  nullZ A P d f o = sep P d (rank A) A λ p → f p o
  step : (A : S) → (∀ y → y ∈ᵗ A → IsOrd y → rank y ≡ y)
       → IsOrd A → rank A ≡ A
  step A IH ordA = extensionalV (λ x → hProp♯≡ (toA x) (fromA x))
    where
    toA : (x : S) → x ∈ᵗ rank A → x ∈ᵗ A
    toA = rank-upper A A ordA
      (λ y hy → subst (_∈ᵗ A) (sym (IH y hy (mem-ord {A = A} ordA y hy))) hy)

    fromA : (x : S) → x ∈ᵗ A → x ∈ᵗ rank A
    fromA x x∈A = subst (_∈ᵗ rank A)
      (IH x x∈A (mem-ord {A = A} ordA x x∈A)) (rank-mono x A x∈A)
```
