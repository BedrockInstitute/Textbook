```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Coded injections
<!--zh-->
# 编码单射
<!--ja-->
# 符号化された単射
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

<!--en-->
This chapter writes `injAt`{.Agda}, a formula saying that a graph is injective, and reads such a graph back as a function. From a single-valued graph with exact domain, `Extract`{.Agda} takes the unique value by definite description and obtains a function into the model, and `Small`{.Agda} transfers an injective graph to an injection between the small member types of its domain and range (`small-inj`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章写出 `injAt`{.Agda}，这条公式说一张图是单射，并把这样的图读回为函数。对单值且定义域恰当的图，`Extract`{.Agda} 通过限定摹状词取出唯一的值，得到进入模型的函数，而 `Small`{.Agda} 把单射图转移为其定义域与值域的小成员类型之间的单射 (`small-inj`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、グラフが単射であることを述べる論理式 `injAt`{.Agda} を書き下し、そのようなグラフを関数として読み戻す。一価で定義域が正確なグラフから、`Extract`{.Agda} は確定記述によって唯一の値を取り出してモデルへの関数を得、`Small`{.Agda} は単射なグラフを、その定義域と値域の小さな要素の型の間の単射へ移す (`small-inj`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.Injection {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_] )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _≐_; _⇒̇_; ∀̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; isSheafL )
open import L.Coding.Model {ℓ} Ωr
  using ( appAt; appAt-adequate; svAt; svAt-out; domAt; domAt-in )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Classical (ΩResizing→Resizing Ωr) using ( extract )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
injAt : ∀ {n} → Fin n → Formula S n
injAt f = ∀̇ (∀̇ (∀̇ (
      appAt (suc (suc (suc f))) (suc zero) (suc (suc zero))
  ⇒̇ (appAt (suc (suc (suc f))) zero (suc (suc zero))
  ⇒̇ (var (suc zero) ≐ var zero)))))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (f : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Holds₀ : S → S → Type (ℓ-suc ℓ)
    Holds₀ x y = pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst

    at₁ : (y x x' : S)
        → ((x' ∷ x ∷ y ∷ γ) ⊨ appAt (suc (suc (suc f))) (suc zero) (suc (suc zero)))
        ≡ (pr (x .fst) (y .fst) ∈ (lookup f γ) .fst)
    at₁ y x x' = appAt-adequate (suc (suc (suc f))) (suc zero) (suc (suc zero)) (x' ∷ x ∷ y ∷ γ)

    at₂ : (y x x' : S)
        → ((x' ∷ x ∷ y ∷ γ) ⊨ appAt (suc (suc (suc f))) zero (suc (suc zero)))
        ≡ (pr (x' .fst) (y .fst) ∈ (lookup f γ) .fst)
    at₂ y x x' = appAt-adequate (suc (suc (suc f))) zero (suc (suc zero)) (x' ∷ x ∷ y ∷ γ)

  injAt-out : ⟨ γ ⊨ injAt f ⟩♯
            → (y x x' : S) → Holds₀ x y → Holds₀ x' y → x .fst ≡ x' .fst
  injAt-out h y x x' p q = h y x x'
    (subst ⟨_⟩♯ (sym (at₁ y x x')) p) (subst ⟨_⟩♯ (sym (at₂ y x x')) q)

  injAt-in : ((y x x' : S) → Holds₀ x y → Holds₀ x' y → x .fst ≡ x' .fst)
           → ⟨ γ ⊨ injAt f ⟩♯
  injAt-in h y x x' p q = h y x x'
    (subst ⟨_⟩♯ (at₁ y x x') p) (subst ⟨_⟩♯ (at₂ y x x') q)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Extract (F D : S)
               (sv : ⟨ (F ∷ D ∷ []) ⊨ svAt zero ⟩♯)
               (dm : ⟨ (F ∷ D ∷ []) ⊨ domAt zero (suc zero) ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  γ : Vec S 2
  γ = F ∷ D ∷ []

  Holds : S → S → Type (ℓ-suc ℓ)
  Holds x y = pr (x .fst) (y .fst) ∈ᵗ F .fst

  Fib : S → Type (ℓ-suc ℓ)
  Fib x = Σ[ y ∶ S ] Holds x y

  private
    unique : (x y y' : S) → Holds x y → Holds x y' → y ≡ y'
    unique x y y' p q = Σ≡Prop (λ z → (isL z) .snd) (svAt-out zero γ sv x y y' p q)

  isPropFib : (x : S) → isProp (Fib x)
  isPropFib x (y , p) (y' , q) =
    Σ≡Prop (λ w → (pr (x .fst) (w .fst) ∈ F .fst) .fst .snd) (unique x y y' p q)

  toVal : (x : S) → ∥ Fib x ∥♯[ ℓ ] → Fib x
  toVal x = extract isSheafL (λ y → (pr (x .fst) (y .fst) ∈ F .fst) .fst)
    (λ y → (pr (x .fst) (y .fst) ∈ F .fst) .snd) (unique x)

  Dom : Type (ℓ-suc ℓ)
  Dom = Σ[ x ∶ S ] (x .fst ∈ᵗ D .fst)

  fib : (u : Dom) → Fib (u .fst)
  fib u = toVal (u .fst) (domAt-in zero (suc zero) γ dm (u .fst) (u .snd))

  toFun : Dom → S
  toFun u = (fib u) .fst

  toFun-graph : (u : Dom) → Holds (u .fst) (toFun u)
  toFun-graph u = (fib u) .snd
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (ij : ⟨ γ ⊨ injAt zero ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
    toFun-inj : (u v : Dom) → (toFun u) .fst ≡ (toFun v) .fst
              → (u .fst) .fst ≡ (v .fst) .fst
    toFun-inj u v e = injAt-out zero γ ij (toFun v) (u .fst) (v .fst)
      (subst (λ w → pr ((u .fst) .fst) w ∈ᵗ F .fst) e (toFun-graph u))
      (toFun-graph v)
```

</div>
</details>

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Small (F D C : S)
             (sv : ⟨ (F ∷ D ∷ []) ⊨ svAt zero ⟩♯)
             (dm : ⟨ (F ∷ D ∷ []) ⊨ domAt zero (suc zero) ⟩♯)
             (ij : ⟨ (F ∷ D ∷ []) ⊨ injAt zero ⟩♯)
             (ran : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst → y .fst ∈ᵗ C .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module E = Extract F D sv dm

  toS : ⟪ D .fst ⟫ → S
  toS m = ⟪ D .fst ⟫↪ m
        , isL-trans {x = D .fst} {y = ⟪ D .fst ⟫↪ m} (member (D .fst) m) (D .snd)

  at : ⟪ D .fst ⟫ → E.Dom
  at m = toS m , member (D .fst) m

  fib : (m : ⟪ D .fst ⟫) → Σ[ k ∶ ⟪ C .fst ⟫ ] (⟪ C .fst ⟫↪ k ≡ (E.toFun (at m)) .fst)
  fib m = ∈-asFiber (ran (toS m) (E.toFun (at m)) (E.toFun-graph (at m)))

  small : ⟪ D .fst ⟫ → ⟪ C .fst ⟫
  small m = (fib m) .fst

  small-inj : (m n : ⟪ D .fst ⟫) → small m ≡ small n → m ≡ n
  small-inj m n e = ↪-inj {v = D .fst} {m = m} {n = n}
    (E.toFun-inj ij (at m) (at n)
      (sym ((fib m) .snd) ∙ cong ⟪ C .fst ⟫↪ e ∙ (fib n) .snd))
```

</div>
</details>

