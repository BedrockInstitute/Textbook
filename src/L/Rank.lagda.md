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
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter defines the von Neumann rank `rank`{.Agda} of a set by recursion on membership, as the union of the successors of the ranks of its members. It proves that rank increases strictly along membership (`rank-mono`{.Agda}), that every rank is an ordinal (`rank-ord`{.Agda}), that a rank is included in any ordinal containing the ranks of all the members (`rank-upper`{.Agda}), and that an ordinal is its own rank (`rank-fix`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章沿成员关系递归地定义集合的冯·诺伊曼秩 `rank`{.Agda}，它是其各成员的秩的后继的并。本章证明秩沿成员关系严格递增 (`rank-mono`{.Agda})，每个秩都是序数 (`rank-ord`{.Agda})，秩包含于任何含有全体成员之秩的序数 (`rank-upper`{.Agda})，以及序数的秩就是它自身 (`rank-fix`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、集合のフォン・ノイマン・ランク `rank`{.Agda} を、各成員のランクの後者の和集合として、帰属関係に沿った再帰で定義する。ランクが帰属関係に沿って真に増大すること (`rank-mono`{.Agda})、すべてのランクが順序数であること (`rank-ord`{.Agda})、ランクが全成員のランクを含む任意の順序数に含まれること (`rank-upper`{.Agda})、順序数のランクがそれ自身であること (`rank-fix`{.Agda}) を示す。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Rank {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( isNull; ∣_∣♯; rec♯; hProp♯≡ )
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sep; trunc; 𝒮ᵥ; isSheafV♯; extensionalV; ∈-rec; ∈-rec-eq; ∈-induction )
open import V.Presentation {ℓ} (Ω♯r→Ω₀r Ωr) using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr) using ( ⋃ᶠ; ⋃ᶠ→; ⋃ᶠ←; sucV; ∈sucV→; self∈sucV )
open import L.Constructible {ℓ} Ωr using ( IsOrd; IsOrdₚ; nullIsOrd )
open import L.Ordinal {ℓ} Ωr using ( suc-ord; setUnion-ord; mem-ord )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
rankStep : (x : S) → (∀ y → y ∈ᵗ x → S) → S
rankStep x rec = ⋃ᶠ ⟪ x ⟫ (λ m → sucV (rec (⟪ x ⟫↪ m) (member x m)))

opaque
  rank : S → S
  rank = ∈-rec (λ _ → trunc) (λ _ → isSheafV♯) rankStep

  rank-compute : (x : S) → rank x ≡ rankStep x (λ y _ → rank y)
  rank-compute = ∈-rec-eq (λ _ → trunc) (λ _ → isSheafV♯) rankStep
```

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

```agda
rank-ord : (A : S) → IsOrd (rank A)
rank-ord = ∈-induction (λ A → IsOrdₚ (rank A)) (λ A → nullIsOrd (rank A)) step
  where
  step : (A : S) → (∀ y → y ∈ᵗ A → IsOrd (rank y)) → IsOrd (rank A)
  step A IH = subst IsOrd (sym (rank-compute A))
    (setUnion-ord ⟪ A ⟫ (λ m → sucV (rank (⟪ A ⟫↪ m)))
      (λ m → suc-ord (IH (⟪ A ⟫↪ m) (member A m))))
```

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
