```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The constructible universe
<!--zh-->
# 可构造宇宙
<!--ja-->
# 構成可能宇宙
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter builds the constructible hierarchy: the stages `Lset`{.Agda} are indexed by sets and defined by recursion on membership, each stage collecting the definable subsets of the earlier ones. It proves that the stages are transitive and increase along membership, and defines the class `isL`{.Agda} of sets lying in some stage with an ordinal index, the constructible universe, together with its structure `𝒮ʟ`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章构造可构造层级：各层 `Lset`{.Agda} 以集合为索引，沿成员关系递归地定义，每一层收集前面各层的可定义子集。本章证明各层是传递的并且沿成员关系递增，并定义类 `isL`{.Agda}，即落在某个以序数为索引的层中的集合所构成的可构造宇宙，及其结构 `𝒮ʟ`{.Agda}。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能階層を構成する。各段階 `Lset`{.Agda} は集合を添字とし、帰属関係に沿った再帰で定義され、先行する段階の定義可能部分集合を集める。段階が推移的であり、帰属関係に沿って増大することを示し、順序数を添字とするある段階に属する集合のクラス `isL`{.Agda}、すなわち構成可能宇宙と、その構造 `𝒮ʟ`{.Agda} を定義する。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Constructible {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; nullΠ; null∧; Ω♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯; null∥∥♯
        ; isSheaf; glueSheaf; glueSheaf-β; sepSheaf )
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView; _↾_ )
open import FOL.Syntax using ( Formula )
open import V.Hierarchy {ℓ}
  using ( V♯; trunc; 𝒮ᵥ; isSheafV♯; ∈-rec; ∈-rec-eq; ∈-induction )
open import V.Presentation {ℓ} (Ω♯r→Ω₀r Ωr) using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; isProp∈ᵗ )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr) using ( ∅; ∅-empty; ⋃ᶠ; ⋃ᶠ→; ⋃ᶠ← )
open import L.Definability {ℓ} Ωr using ( module DefOf )
```

```agda
open import Cubical.Foundations.Isomorphism using ( isoToIsEquiv )
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_; Transitive )
```

```agda
𝒟 : S → S
𝒟 A = DefOf.Def A

isTransV : S → Type (ℓ-suc ℓ)
isTransV A = Transitive (λ x → (x ∈ˢ A) .fst)

isPropIsTransV : (A : S) → isProp (isTransV A)
isPropIsTransV A p q i {x} {y} y∈x x∈A = isProp∈ᵗ y A (p y∈x x∈A) (q y∈x x∈A) i

isTransVₚ : S → hProp (ℓ-suc ℓ)
isTransVₚ A = isTransV A , isPropIsTransV A

nullIsTransV : (A : S) → isNull ℓ (isTransVₚ A)
nullIsTransV A P d f {x} {y} y∈x x∈A = (y ∈ˢ A) .snd P d λ p → f p y∈x x∈A

∅-trans : isTransV ∅
∅-trans {x} y∈x x∈∅ = ⊥₀-rec (∅-empty x x∈∅)

𝒟-trans : ∀ {A} → isTransV A → isTransV (𝒟 A)
𝒟-trans {A} Atr {x} {y} y∈x x∈𝒟A =
  DefOf.Refine.A⊆Def A Atr y (DefOf.Def∋⊆A A x x∈𝒟A y y∈x)

setUnion-trans : (X : Type ℓ) (f : X → S) → ((x : X) → isTransV (f x))
               → isTransV (⋃ᶠ X f)
setUnion-trans X f hf {u} {v} v∈u u∈⋃ =
  rec♯ ((v ∈ˢ ⋃ᶠ X f) .fst) ((v ∈ˢ ⋃ᶠ X f) .snd)
    (λ t → ⋃ᶠ← ∣ t .fst , hf (t .fst) v∈u (t .snd) ∣♯)
    (⋃ᶠ→ u∈⋃)
```

```agda
IsOrd : S → Type (ℓ-suc ℓ)
IsOrd A = isTransV A × ((x : S) → x ∈ᵗ A → isTransV x)

isPropIsOrd : (A : S) → isProp (IsOrd A)
isPropIsOrd A = isProp× (isPropIsTransV A)
                  (isPropΠ λ x → isPropΠ λ _ → isPropIsTransV x)

IsOrdₚ : S → hProp (ℓ-suc ℓ)
IsOrdₚ A = IsOrd A , isPropIsOrd A

nullIsOrd : (A : S) → isNull ℓ (IsOrdₚ A)
nullIsOrd A = null∧ ℓ (isTransVₚ A) (∀[ x ∶ S ] ((x ∈ˢ A) .fst ⇒ isTransVₚ x))
  (nullIsTransV A)
  (nullΠ ℓ (λ x → (x ∈ˢ A) .fst ⇒ isTransVₚ x) λ x P d f r → nullIsTransV x P d λ p → f p r)
```

```agda
opaque
  𝒟ₒ : S → S
  𝒟ₒ A = 𝒟 A

LsetStep : (α : S) → (∀ β → β ∈ᵗ α → S) → S
LsetStep α rec = ⋃ᶠ ⟪ α ⟫ (λ m → 𝒟ₒ (rec (⟪ α ⟫↪ m) (member α m)))

opaque
  Lset : S → S
  Lset = ∈-rec (λ _ → trunc) (λ _ → isSheafV♯) LsetStep

opaque
  unfolding Lset
  Lset-compute : (α : S) → Lset α ≡ LsetStep α (λ β _ → Lset β)
  Lset-compute = ∈-rec-eq (λ _ → trunc) (λ _ → isSheafV♯) LsetStep
```

```agda
opaque
  unfolding 𝒟ₒ
  𝒟ₒ-trans : ∀ {A} → isTransV A → isTransV (𝒟ₒ A)
  𝒟ₒ-trans = 𝒟-trans

Lset-trans : (α : S) → isTransV (Lset α)
Lset-trans = ∈-induction (λ α → isTransVₚ (Lset α)) (λ α → nullIsTransV (Lset α)) step
  where
  step : (α : S) → (∀ β → β ∈ᵗ α → isTransV (Lset β)) → isTransV (Lset α)
  step α IH = subst isTransV (sym (Lset-compute α))
    (setUnion-trans ⟪ α ⟫ (λ m → 𝒟ₒ (Lset (⟪ α ⟫↪ m)))
      (λ m → 𝒟ₒ-trans (IH (⟪ α ⟫↪ m) (member α m))))
```

```agda
opaque
  unfolding 𝒟ₒ
  𝒟ₒ-intro : (A x : S)
           → ∥ Σ[ φ ∶ Formula ⟪ A ⟫ 1 ] (DefOf.defSet A φ ≡ x) ∥♯[ ℓ ]
           → x ∈ᵗ 𝒟ₒ A
  𝒟ₒ-intro A x p = p

  𝒟ₒ-inv : (A x : S) → x ∈ᵗ 𝒟ₒ A
         → ∥ Σ[ φ ∶ Formula ⟪ A ⟫ 1 ] (DefOf.defSet A φ ≡ x) ∥♯[ ℓ ]
  𝒟ₒ-inv A x p = p

  Lset⊆𝒟ₒ : (β x : S) → x ∈ᵗ Lset β → x ∈ᵗ 𝒟ₒ (Lset β)
  Lset⊆𝒟ₒ β x = DefOf.Refine.A⊆Def (Lset β) (Lset-trans β) x

  𝒟ₒ∋⊆ : (A x : S) → x ∈ᵗ 𝒟ₒ A → (y : S) → y ∈ᵗ x → y ∈ᵗ A
  𝒟ₒ∋⊆ A = DefOf.Def∋⊆A A
```

```agda
Lset-in : (α δ x : S) → δ ∈ᵗ α → x ∈ᵗ 𝒟ₒ (Lset δ) → x ∈ᵗ Lset α
Lset-in α δ x δ∈α x∈𝒟ₒδ =
  subst (x ∈ᵗ_) (sym (Lset-compute α))
    (⋃ᶠ← ∣ m , subst (λ w → x ∈ᵗ 𝒟ₒ (Lset w)) (sym p) x∈𝒟ₒδ ∣♯)
  where
  m : ⟪ α ⟫
  m = ∈-asFiber δ∈α .fst
  p : ⟪ α ⟫↪ m ≡ δ
  p = ∈-asFiber δ∈α .snd

Lset-out : (α x : S) → x ∈ᵗ Lset α
         → ∥ Σ[ δ ∶ S ] ((δ ∈ᵗ α) × (x ∈ᵗ 𝒟ₒ (Lset δ))) ∥♯[ ℓ ]
Lset-out α x x∈Lα = map♯
  (λ t → ⟪ α ⟫↪ (t .fst) , (member α (t .fst) , t .snd))
  (⋃ᶠ→ (subst (x ∈ᵗ_) (Lset-compute α) x∈Lα))

Lset-mono : {α β : S} → β ∈ᵗ α → {x : S} → x ∈ᵗ Lset β → x ∈ᵗ Lset α
Lset-mono {α} {β} β∈α {x} x∈Lβ = Lset-in α β x β∈α (Lset⊆𝒟ₒ β x x∈Lβ)
```

```agda
isL : S → hProp (ℓ-suc ℓ)
isL x = ∥ Σ[ α ∶ S ] (IsOrd α × (x ∈ᵗ Lset α)) ∥♯ₚ[ ℓ ]

nullIsL : (x : S) → isNull ℓ (isL x)
nullIsL x = null∥∥♯ _

isL-trans : Transitive isL
isL-trans {x} {y} y∈x = rec♯ (isL y) (nullIsL y)
  (λ t → ∣ t .fst , (t .snd .fst , Lset-trans (t .fst) y∈x (t .snd .snd)) ∣♯)

Lset→isL : (α : S) → IsOrd α → (x : S) → x ∈ᵗ Lset α → ⟨ isL x ⟩
Lset→isL α oα x x∈Lα = ∣ α , (oα , x∈Lα) ∣♯

𝒮ʟ : ZFStructure (ℓ-suc ℓ) (Ω♯ ℓ)
𝒮ʟ = 𝒮ᵥ ↾ isL

isSheafL : isSheaf ℓ (Σ[ x ∶ S ] ⟨ isL x ⟩)
isSheafL P d = isoToIsEquiv (iso (λ y _ → y) g sec ret)
  where
  g : (⟨ P ⟩ → Σ[ x ∶ S ] ⟨ isL x ⟩) → Σ[ x ∶ S ] ⟨ isL x ⟩
  g k = glueSheaf isSheafV♯ P d (λ p → k p .fst)
      , nullIsL _ P d λ p →
          subst (λ w → ⟨ isL w ⟩) (sym (glueSheaf-β isSheafV♯ P d (λ p → k p .fst) p)) (k p .snd)
  sec : (k : ⟨ P ⟩ → Σ[ x ∶ S ] ⟨ isL x ⟩) → (λ _ → g k) ≡ k
  sec k = funExt λ p → Σ≡Prop (λ v → isL v .snd) (glueSheaf-β isSheafV♯ P d (λ p → k p .fst) p)
  ret : (w : Σ[ x ∶ S ] ⟨ isL x ⟩) → g (λ _ → w) ≡ w
  ret w = Σ≡Prop (λ v → isL v .snd)
    (sepSheaf isSheafV♯ P d _ _ λ p → glueSheaf-β isSheafV♯ P d (λ _ → w .fst) p)

L≡ : {x y : Σ[ x ∶ S ] ⟨ isL x ⟩} → x .fst ≡ y .fst → x ≡ y
L≡ = Σ≡Prop (λ v → (isL v) .snd)

nullPathL : (x y : ZFStructure.S 𝒮ʟ) → isNull ℓ ((x ≡ y) , ZFStructure.isSetS 𝒮ʟ x y)
nullPathL x y P d f = sepSheaf isSheafL P d x y f
```
