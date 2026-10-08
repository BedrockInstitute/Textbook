```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Ordinal closure and finite ordinals
<!--zh-->
# 序数的封闭性与有限序数
<!--ja-->
# 順序数の閉性と有限順序数
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter shows that the empty set, successors and unions of small families of ordinals are ordinals (`∅-ord`{.Agda}, `suc-ord`{.Agda}, `setUnion-ord`{.Agda}), and that every small family of ordinals lies below a single ordinal, `boundingOrd`{.Agda}. It also shows that the numerals and `ω`{.Agda} are ordinals. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明空集、序数的后继以及小序数族的并都是序数 (`∅-ord`{.Agda}、`suc-ord`{.Agda}、`setUnion-ord`{.Agda})，并证明每个小的序数族都落在同一个序数之下，即 `boundingOrd`{.Agda}。本章还证明数码与 `ω`{.Agda} 都是序数。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、空集合、順序数の後者、および小さい順序数の族の和集合が順序数であること (`∅-ord`{.Agda}、`suc-ord`{.Agda}、`setUnion-ord`{.Agda}) と、小さい順序数の族がすべて一つの順序数の下にあること `boundingOrd`{.Agda} を示す。数項と `ω`{.Agda} が順序数であることも示す。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Ordinal {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯ )
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; ∈-irrefl )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr)
  using ( ∅; ∅-empty; ⋃ᶠ; ⋃ᶠ→; ⋃ᶠ←; sucV; ∈sucV→; ∈sucV-inl; self∈sucV
        ; #_; ω; ω→; #-in-ω )
open import V.Coding {ℓ} (Ω♯r→Ω₀r Ωr) using ( #mono )
open import L.Constructible {ℓ} Ωr
  using ( isTransV; nullIsTransV; ∅-trans; setUnion-trans
        ; IsOrd; isPropIsOrd; nullIsOrd; isTransVₚ )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Data.Nat.Order using ( _<_; ≤-suc; _≟_; lt; eq; gt; Trichotomy )
```

```agda
∅-ord : IsOrd ∅
∅-ord = ∅-trans , (λ x x∈∅ → ⊥₀-rec (∅-empty x x∈∅))

suc-ord : ∀ {A} → IsOrd A → IsOrd (sucV A)
suc-ord {A} (Atr , Amem) = trans-sucV , mem-sucV
  where
  trans-sucV : isTransV (sucV A)
  trans-sucV {x} {y} y∈x x∈suc = rec♯ ((y ∈ˢ sucV A) .fst) ((y ∈ˢ sucV A) .snd)
    (⊎-rec (λ x∈A → ∈sucV-inl (Atr y∈x x∈A))
           (λ x≡A → ∈sucV-inl (subst (y ∈ᵗ_) x≡A y∈x)))
    (∈sucV→ x∈suc)
  mem-sucV : (x : S) → x ∈ᵗ sucV A → isTransV x
  mem-sucV x x∈suc = rec♯ (isTransVₚ x) (nullIsTransV x)
    (⊎-rec (λ x∈A → Amem x x∈A)
           (λ x≡A → subst isTransV (sym x≡A) Atr))
    (∈sucV→ x∈suc)
```

```agda
setUnion-ord : (X : Type ℓ) (f : X → S) → ((x : X) → IsOrd (f x))
             → IsOrd (⋃ᶠ X f)
setUnion-ord X f hf = setUnion-trans X f (λ x → hf x .fst) , memTr
  where
  memTr : (z : S) → z ∈ᵗ ⋃ᶠ X f → isTransV z
  memTr z z∈⋃ = rec♯ (isTransVₚ z) (nullIsTransV z)
    (λ t → hf (t .fst) .snd z (t .snd)) (⋃ᶠ→ z∈⋃)

boundingOrd : (X : Type ℓ) (f : X → S) → ((x : X) → IsOrd (f x))
            → Σ[ β ∶ S ] (IsOrd β × ((x : X) → f x ∈ᵗ β))
boundingOrd X f hf = β , (ordβ , memβ)
  where
  g : X → S
  g x = sucV (f x)
  β : S
  β = ⋃ᶠ X g
  ordβ : IsOrd β
  ordβ = setUnion-ord X g (λ x → suc-ord (hf x))
  memβ : (x : X) → f x ∈ᵗ β
  memβ x = ⋃ᶠ← ∣ x , self∈sucV (f x) ∣♯

bound2 : (σ₁ σ₂ : S) → IsOrd σ₁ → IsOrd σ₂
       → Σ[ β ∶ S ] (IsOrd β × (σ₁ ∈ᵗ β) × (σ₂ ∈ᵗ β))
bound2 σ₁ σ₂ o₁ o₂ =
  r .fst , (r .snd .fst , r .snd .snd (lift true) , r .snd .snd (lift false))
  where
  f : Lift {ℓ-zero} {ℓ} Bool → S
  f (lift true)  = σ₁
  f (lift false) = σ₂
  fo : (b : Lift {ℓ-zero} {ℓ} Bool) → IsOrd (f b)
  fo (lift true)  = o₁
  fo (lift false) = o₂
  r : Σ[ β ∶ S ] (IsOrd β × ((b : Lift Bool) → f b ∈ᵗ β))
  r = boundingOrd (Lift {ℓ-zero} {ℓ} Bool) f fo
```

```agda
mem-ord : ∀ {A} → IsOrd A → (x : S) → x ∈ᵗ A → IsOrd x
mem-ord {A} (Atr , Amem) x x∈A =
  Amem x x∈A , (λ y y∈x → Amem y (Atr y∈x x∈A))

numeral-ord : (n : ℕ) → IsOrd (# n)
numeral-ord 0       = ∅-ord
numeral-ord (suc n) = suc-ord (numeral-ord n)

#∈ω : (k : ℕ) → (# k) ∈ᵗ ω
#∈ω = #-in-ω

numeral-mem : (k : ℕ) (y : S) → y ∈ᵗ (# k) → y ∈ᵗ ω
numeral-mem 0       y y∈ = ⊥₀-rec (∅-empty y y∈)
numeral-mem (suc k) y y∈ = rec♯ ((y ∈ˢ ω) .fst) ((y ∈ˢ ω) .snd)
  (⊎-rec (λ y∈#k → numeral-mem k y y∈#k)
         (λ y≡#k → subst (_∈ᵗ ω) (sym y≡#k) (#∈ω k)))
  (∈sucV→ y∈)

ω-mem-ord : (y : S) → y ∈ᵗ ω → IsOrd y
ω-mem-ord y y∈ω = rec♯ (IsOrd y , isPropIsOrd y) (nullIsOrd y)
  (λ t → subst IsOrd (sym (t .snd)) (numeral-ord (t .fst)))
  (ω→ y∈ω)

ω-ord : IsOrd ω
ω-ord = trans-ω , (λ x x∈ω → ω-mem-ord x x∈ω .fst)
  where
  trans-ω : isTransV ω
  trans-ω {x} {y} y∈x x∈ω = rec♯ ((y ∈ˢ ω) .fst) ((y ∈ˢ ω) .snd)
    (λ t → numeral-mem (t .fst) y (subst (y ∈ᵗ_) (t .snd) y∈x))
    (ω→ x∈ω)
```

```agda
∈#-elim : (n : ℕ) (z : S) → z ∈ᵗ (# n)
        → ∥ Σ[ m ∶ ℕ ] ((m < n) × (z ≡ # m)) ∥♯[ ℓ ]
∈#-elim 0       z h = ⊥₀-rec (∅-empty z h)
∈#-elim (suc n) z h = rec♯ ∥ Σ[ m ∶ ℕ ] ((m < suc n) × (z ≡ # m)) ∥♯ₚ[ ℓ ] (null∥∥♯ _)
  (⊎-rec (λ z∈#n → map♯ (λ t → t .fst , ≤-suc (t .snd .fst) , t .snd .snd) (∈#-elim n z z∈#n))
         (λ e → ∣ n , (0 , refl) , e ∣♯))
  (∈sucV→ h)

#∈#-elim : (a b : ℕ) → (# a) ∈ᵗ (# b) → a < b
#∈#-elim a b h = decide (a ≟ b)
  where
  decide : Trichotomy a b → a < b
  decide (lt a<b) = a<b
  decide (eq a≡b) = ⊥₀-rec (∈-irrefl (# a) (subst (λ k → # a ∈ᵗ # k) (sym a≡b) h))
  decide (gt b<a) = ⊥₀-rec (∈-irrefl (# a) (numeral-ord a .fst h (#mono b a b<a)))
```
