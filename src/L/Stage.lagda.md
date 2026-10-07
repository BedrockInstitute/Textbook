```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The index of the least constructible stage
<!--zh-->
# 最小可构造层的索引
<!--ja-->
# 最小の構成可能段階の添字
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

<!--en-->
This chapter assigns to each constructible set the index of the least stage that contains it. It first shows that a property of ordinals valued in null propositions, once some ordinal satisfies it, has a least such ordinal, `LeastOrd`{.Agda}, unique by `least-unique`{.Agda} and extracted from a sheaf existential; specializing to membership in a stage gives the function `stage`{.Agda}, with `stage-ord`{.Agda}, `stage-mem`{.Agda} and `stage-earliest`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章为每个可构造集合指定包含它的最小层的索引。首先证明：对取值于零化命题的序数性质，只要某个序数满足它，就存在满足它的最小序数 `LeastOrd`{.Agda}，其唯一性由 `least-unique`{.Agda} 给出，并从层化存在量化中提取；再特化为属于某一层这一性质，便得到函数 `stage`{.Agda}，以及 `stage-ord`{.Agda}、`stage-mem`{.Agda} 与 `stage-earliest`{.Agda}。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は各構成可能集合に、それを含む最小の段階の添字を割り当てる。まず、零化命題に値をとる順序数の性質は、ある順序数がそれを満たせば、それを満たす最小の順序数 `LeastOrd`{.Agda} をもち、その一意性は `least-unique`{.Agda} で与えられ、層化存在量化から取り出されることを示す。次に段階への所属という性質に特殊化して関数 `stage`{.Agda} と、`stage-ord`{.Agda}、`stage-mem`{.Agda}、`stage-earliest`{.Agda} を得る。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Stage {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null∧; Ω♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯ )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; sep; trunc; 𝒮ᵥ; isSheafV♯; ∈-induction )
open import L.Constructible {ℓ} Ωr using ( IsOrd; IsOrdₚ; isPropIsOrd; nullIsOrd; Lset; isL )
open import L.Ordinal.Linear {ℓ} Ωr using ( Tri; ord-tri )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Classical (ΩResizing→Resizing Ωr) using ( byCases; extract )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (P : S → Ω♯ ℓ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  isLeastOrd : S → Type (ℓ-suc ℓ)
  isLeastOrd α = (γ : S) → IsOrd γ → ⟨ P γ ⟩♯ → γ ∈ᵗ α → ⊥₀

  private
    isPropIsLeastOrd : (α : S) → isProp (isLeastOrd α)
    isPropIsLeastOrd α = isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isProp⊥

    Least : S → hProp (ℓ-suc ℓ)
    Least α = (IsOrd α × ⟨ P α ⟩♯ × isLeastOrd α)
            , isProp× (isPropIsOrd α) (isProp× (P α .fst .snd) (isPropIsLeastOrd α))

    nullLeast : (α : S) → isNull ℓ (Least α)
    nullLeast α = null∧ ℓ (IsOrdₚ α) (P α .fst ∧ (isLeastOrd α , isPropIsLeastOrd α)) (nullIsOrd α)
      (null∧ ℓ (P α .fst) (isLeastOrd α , isPropIsLeastOrd α) (P α .snd)
        λ Q d f γ o p m → d λ q → f q γ o p m)

  LeastOrd : Type (ℓ-suc ℓ)
  LeastOrd = Σ[ α ∶ S ] ⟨ Least α ⟩

  least-unique : (α α' : S) → ⟨ Least α ⟩ → ⟨ Least α' ⟩ → α ≡ α'
  least-unique α α' (ordα , pα , leastα) (ordα' , pα' , leastα') =
    rec♯ ((α ≡ α') , trunc α α') (λ Q d f → sep Q d α α' f) decide (ord-tri α ordα α' ordα')
    where
    decide : Tri α α' → α ≡ α'
    decide (inl α∈α')       = ⊥₀-rec (leastα' α ordα pα α∈α')
    decide (inr (inl e))    = e
    decide (inr (inr α'∈α)) = ⊥₀-rec (leastα α' ordα' pα' α'∈α)

  isPropLeastOrd : isProp LeastOrd
  isPropLeastOrd u v = Σ≡Prop (λ β → Least β .snd) (least-unique (u .fst) (v .fst) (u .snd) (v .snd))
```

```agda
  leastOrdBelow : (α : S) → IsOrd α → ⟨ P α ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ]
  leastOrdBelow = ∈-induction Z nullZ step
    where
    Z : S → hProp (ℓ-suc ℓ)
    Z α = (IsOrd α → ⟨ P α ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ])
        , isPropΠ λ _ → isPropΠ λ _ → ∥ LeastOrd ∥♯ₚ[ ℓ ] .snd
    nullZ : (α : S) → isNull ℓ (Z α)
    nullZ α Q d f o p = isNull∥∥♯ _ Q d λ q → f q o p

    step : (α : S) → (∀ β → β ∈ᵗ α → IsOrd β → ⟨ P β ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ])
         → IsOrd α → ⟨ P α ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ]
    step α IH ordα pα = byCases Smaller ∥ LeastOrd ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
      (rec♯ ∥ LeastOrd ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
        λ t → IH (t .fst) (t .snd .fst) (t .snd .snd .fst) (t .snd .snd .snd))
      (λ ¬S → ∣ α , (ordα , pα , λ γ ordγ pγ γ∈α → ¬S ∣ γ , (γ∈α , (ordγ , pγ)) ∣♯) ∣♯)
      where
      Smaller : hProp (ℓ-suc ℓ)
      Smaller = ∥ Σ[ β ∶ S ] ((β ∈ᵗ α) × (IsOrd β × ⟨ P β ⟩♯)) ∥♯ₚ[ ℓ ]

  opaque
    leastOrd : ∥ Σ[ α ∶ S ] (IsOrd α × ⟨ P α ⟩♯) ∥♯[ ℓ ] → LeastOrd
    leastOrd t = extract isSheafV♯ Least nullLeast least-unique
      (rec♯ ∥ LeastOrd ∥♯ₚ[ ℓ ] (isNull∥∥♯ _) (λ u → leastOrdBelow (u .fst) (u .snd .fst) (u .snd .snd)) t)
```

</div>
</details>

```agda
theEarliest : (x : S) → ⟨ isL x ⟩ → LeastOrd (λ σ → x ∈ˢ Lset σ)
theEarliest x = leastOrd (λ σ → x ∈ˢ Lset σ)

opaque
  stage : (x : S) → ⟨ isL x ⟩ → S
  stage x p = theEarliest x p .fst

opaque
  unfolding stage
  stage-ord : (x : S) (p : ⟨ isL x ⟩) → IsOrd (stage x p)
  stage-ord x p = theEarliest x p .snd .fst

  stage-mem : (x : S) (p : ⟨ isL x ⟩) → x ∈ᵗ Lset (stage x p)
  stage-mem x p = theEarliest x p .snd .snd .fst

  stage-earliest : (x : S) (p : ⟨ isL x ⟩)
                 → isLeastOrd (λ σ → x ∈ˢ Lset σ) (stage x p)
  stage-earliest x p = theEarliest x p .snd .snd .snd
```
