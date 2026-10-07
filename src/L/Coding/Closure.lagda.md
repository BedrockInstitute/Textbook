```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Subcode-closed domains
<!--zh-->
# 对子码封闭的定义域
<!--ja-->
# 部分符号に閉じた定義域
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter defines `closedAt`{.Agda}, a bounded formula stating that a set of keys contains, for each of its keys, the keys of the immediate subformulas that the constructor demands. It proves in both directions that satisfying `closedAt`{.Agda} is equivalent to the corresponding closure data about the set, which is the property that pins down the values of a satisfaction table where the clauses alone do not. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章定义 `closedAt`{.Agda}，这是一条有界公式，说一个键集中每个键所属构造子所要求的直接子公式的键也在其中。本章对两个方向证明：满足 `closedAt`{.Agda} 等价于集合上相应的封闭性数据；在仅靠各条子句无法确定满足关系表的取值时，正是这一性质把取值确定下来。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は有界な論理式 `closedAt`{.Agda} を定義する。これは、鍵の集合に含まれる各鍵について、その構成子が要求する直接の部分式の鍵もその集合に含まれることを述べる。`closedAt`{.Agda} を満たすことが、集合についての対応する閉包データと同値であることを両方向に証明する。節だけでは充足関係表の値が定まらないとき、値を定めるのはこの性質である。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.Closure {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯; ∣_∣♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; _∧̇_; _⇒̇_; ∀̇_; ∀̇∈; ∃̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Constructions {ℓ} Ωr using ( #_; sucV )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Axioms.Numerals {ℓ} Ωr using ( sucʟ; sucʟ-fst )
open import L.Coding.Model {ℓ} Ωr using ( appAt; appAt-adequate )
open import L.Coding.Expressions {ℓ} Ωr
  using ( arityTagAtL; arityTagAtL-adequate; arityTagPairAtL; arityTagPairAtL-adequate
        ; sucAtL; sucAtL-adequate )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open ZFStructure 𝒮ʟ using ( S )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    sh4 : Fin n → Fin (4 + n)
    sh4 i = suc (suc (suc (suc i)))
    c4 n4 a4 b4 : Fin (4 + n)
    c4 = suc (suc (suc zero))
    n4 = suc (suc zero)
    a4 = suc zero
    b4 = zero
    sh3 : Fin n → Fin (3 + n)
    sh3 i = suc (suc (suc i))
    c3 n3 a3 : Fin (3 + n)
    c3 = suc (suc zero)
    n3 = suc zero
    a3 = zero
  binShapeAt : Fin n → ℕ → Formula S (4 + n) → Formula S n
  binShapeAt C k rel =
    ∀̇∈ (var C) (∀̇ (∀̇ (∀̇ ( arityTagPairAtL c4 n4 k a4 b4 ⇒̇ rel))))
  unShapeAt : Fin n → ℕ → Formula S (3 + n) → Formula S n
  unShapeAt C k rel =
    ∀̇∈ (var C) (∀̇ (∀̇ ( arityTagAtL c3 n3 k a3 ⇒̇ rel)))
  binShape-out : (C : Fin n) (k : ℕ) (rel : Formula S (4 + n)) (γ : Vec S n)
    → ⟨ γ ⊨ binShapeAt C k rel ⟩♯
    → (c ar a b : S)
    → c .fst ∈ᵗ (lookup C γ) .fst
    → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
    → ⟨ (b ∷ a ∷ ar ∷ c ∷ γ) ⊨ rel ⟩♯
  binShape-out C k rel γ h c ar a b c∈ shape =
    h c c∈ ar a b
      (subst ⟨_⟩♯ (sym (arityTagPairAtL-adequate c4 n4 k a4 b4 (b ∷ a ∷ ar ∷ c ∷ γ)))
        shape)
  unShape-out : (C : Fin n) (k : ℕ) (rel : Formula S (3 + n)) (γ : Vec S n)
    → ⟨ γ ⊨ unShapeAt C k rel ⟩♯
    → (c ar a : S)
    → c .fst ∈ᵗ (lookup C γ) .fst
    → c .fst ≡ pr (ar .fst) (pr (# k) (a .fst))
    → ⟨ (a ∷ ar ∷ c ∷ γ) ⊨ rel ⟩♯
  unShape-out C k rel γ h c ar a c∈ shape =
    h c c∈ ar a
      (subst ⟨_⟩♯ (sym (arityTagAtL-adequate c3 n3 k a3 (a ∷ ar ∷ c ∷ γ))) shape)
  bothSameAt : Fin n → Formula S (4 + n)
  bothSameAt C = appAt (sh4 C) n4 a4 ∧̇ appAt (sh4 C) n4 b4

  oneSameAt : Fin n → Formula S (3 + n)
  oneSameAt C = appAt (sh3 C) n3 a3

  oneSuccAt : Fin n → Formula S (3 + n)
  oneSuccAt C = ∃̇ (sucAtL (suc n3) zero ∧̇ appAt (suc (sh3 C)) zero (suc a3))

  succSndAt : Fin n → Formula S (4 + n)
  succSndAt C = ∃̇ (sucAtL (suc n4) zero ∧̇ appAt (suc (sh4 C)) zero (suc b4))
  binSameClosed-out : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ⟨ γ ⊨ binShapeAt C k (bothSameAt C) ⟩♯
    → (c ar a b : S)
    → c .fst ∈ᵗ (lookup C γ) .fst
    → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
    → pr (ar .fst) (a .fst) ∈ᵗ (lookup C γ) .fst
    × pr (ar .fst) (b .fst) ∈ᵗ (lookup C γ) .fst
  binSameClosed-out C k γ h c ar a b c∈ shape =
      subst ⟨_⟩♯ (appAt-adequate (sh4 C) n4 a4 δ) (r .fst)
    , subst ⟨_⟩♯ (appAt-adequate (sh4 C) n4 b4 δ) (r .snd)
    where
    δ : Vec S (4 + n)
    δ = b ∷ a ∷ ar ∷ c ∷ γ
    r = binShape-out C k (bothSameAt C) γ h c ar a b c∈ shape

  unSameClosed-out : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ⟨ γ ⊨ unShapeAt C k (oneSameAt C) ⟩♯
    → (c ar a : S)
    → c .fst ∈ᵗ (lookup C γ) .fst
    → c .fst ≡ pr (ar .fst) (pr (# k) (a .fst))
    → pr (ar .fst) (a .fst) ∈ᵗ (lookup C γ) .fst
  unSameClosed-out C k γ h c ar a c∈ shape =
    subst ⟨_⟩♯ (appAt-adequate (sh3 C) n3 a3 (a ∷ ar ∷ c ∷ γ))
      (unShape-out C k (oneSameAt C) γ h c ar a c∈ shape)

  unSuccClosed-out : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ⟨ γ ⊨ unShapeAt C k (oneSuccAt C) ⟩♯
    → (c ar a : S)
    → c .fst ∈ᵗ (lookup C γ) .fst
    → c .fst ≡ pr (ar .fst) (pr (# k) (a .fst))
    → pr (sucV (ar .fst)) (a .fst) ∈ᵗ (lookup C γ) .fst
  unSuccClosed-out C k γ h c ar a c∈ shape =
    recΩ target
      (λ t →
        subst (λ w → pr w (a .fst) ∈ᵗ (lookup C γ) .fst)
          (subst ⟨_⟩♯ (sucAtL-adequate (suc n3) zero (t .fst ∷ δ)) (t .snd .fst))
          (subst ⟨_⟩♯ (appAt-adequate (suc (sh3 C)) zero (suc a3) (t .fst ∷ δ)) (t .snd .snd)))
      (unShape-out C k (oneSuccAt C) γ h c ar a c∈ shape)
    where
    δ : Vec S (3 + n)
    δ = a ∷ ar ∷ c ∷ γ
    target : Ω♯ ℓ
    target = pr (sucV (ar .fst)) (a .fst) ∈ (lookup C γ) .fst
  binSuccClosed-out : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ⟨ γ ⊨ binShapeAt C k (succSndAt C) ⟩♯
    → (c ar a b : S)
    → c .fst ∈ᵗ (lookup C γ) .fst
    → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
    → pr (sucV (ar .fst)) (b .fst) ∈ᵗ (lookup C γ) .fst
  binSuccClosed-out C k γ h c ar a b c∈ shape =
    recΩ target
      (λ t →
        subst (λ w → pr w (b .fst) ∈ᵗ (lookup C γ) .fst)
          (subst ⟨_⟩♯ (sucAtL-adequate (suc n4) zero (t .fst ∷ δ)) (t .snd .fst))
          (subst ⟨_⟩♯ (appAt-adequate (suc (sh4 C)) zero (suc b4) (t .fst ∷ δ)) (t .snd .snd)))
      (binShape-out C k (succSndAt C) γ h c ar a b c∈ shape)
    where
    δ : Vec S (4 + n)
    δ = b ∷ a ∷ ar ∷ c ∷ γ
    target : Ω♯ ℓ
    target = pr (sucV (ar .fst)) (b .fst) ∈ (lookup C γ) .fst
  andClosedAt orClosedAt impClosedAt : Fin n → Formula S n
  existClosedAt forallClosedAt allInClosedAt exInClosedAt : Fin n → Formula S n

  andClosedAt    C = binShapeAt C 2 (bothSameAt C)
  orClosedAt     C = binShapeAt C 3 (bothSameAt C)
  impClosedAt    C = binShapeAt C 4 (bothSameAt C)
  existClosedAt  C = unShapeAt  C 6 (oneSuccAt C)
  forallClosedAt C = unShapeAt  C 7 (oneSuccAt C)
  allInClosedAt  C = binShapeAt C 8 (succSndAt C)
  exInClosedAt   C = binShapeAt C 9 (succSndAt C)

  closedAt : Fin n → Formula S n
  closedAt C =
    andClosedAt C ∧̇ (orClosedAt C ∧̇ (impClosedAt C ∧̇ (existClosedAt C
      ∧̇ (forallClosedAt C ∧̇ (allInClosedAt C ∧̇ exInClosedAt C)))))
  binShape-in : (C : Fin n) (k : ℕ) (rel : Formula S (4 + n)) (γ : Vec S n)
    → ((c ar a b : S)
       → c .fst ∈ᵗ (lookup C γ) .fst
       → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
       → ⟨ (b ∷ a ∷ ar ∷ c ∷ γ) ⊨ rel ⟩♯)
    → ⟨ γ ⊨ binShapeAt C k rel ⟩♯
  binShape-in C k rel γ g c c∈ ar a b sh =
    g c ar a b c∈
      (subst ⟨_⟩♯ (arityTagPairAtL-adequate c4 n4 k a4 b4 (b ∷ a ∷ ar ∷ c ∷ γ)) sh)

  unShape-in : (C : Fin n) (k : ℕ) (rel : Formula S (3 + n)) (γ : Vec S n)
    → ((c ar a : S)
       → c .fst ∈ᵗ (lookup C γ) .fst
       → c .fst ≡ pr (ar .fst) (pr (# k) (a .fst))
       → ⟨ (a ∷ ar ∷ c ∷ γ) ⊨ rel ⟩♯)
    → ⟨ γ ⊨ unShapeAt C k rel ⟩♯
  unShape-in C k rel γ g c c∈ ar a sh =
    g c ar a c∈
      (subst ⟨_⟩♯ (arityTagAtL-adequate c3 n3 k a3 (a ∷ ar ∷ c ∷ γ)) sh)

  binSameClosed-in : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ((c ar a b : S)
       → c .fst ∈ᵗ (lookup C γ) .fst
       → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
       → pr (ar .fst) (a .fst) ∈ᵗ (lookup C γ) .fst
       × pr (ar .fst) (b .fst) ∈ᵗ (lookup C γ) .fst)
    → ⟨ γ ⊨ binShapeAt C k (bothSameAt C) ⟩♯
  binSameClosed-in C k γ g = binShape-in C k (bothSameAt C) γ
    (λ c ar a b c∈ sh →
        subst ⟨_⟩♯ (sym (appAt-adequate (sh4 C) n4 a4 (b ∷ a ∷ ar ∷ c ∷ γ)))
          (g c ar a b c∈ sh .fst)
      , subst ⟨_⟩♯ (sym (appAt-adequate (sh4 C) n4 b4 (b ∷ a ∷ ar ∷ c ∷ γ)))
          (g c ar a b c∈ sh .snd))

  unSameClosed-in : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ((c ar a : S)
       → c .fst ∈ᵗ (lookup C γ) .fst
       → c .fst ≡ pr (ar .fst) (pr (# k) (a .fst))
       → pr (ar .fst) (a .fst) ∈ᵗ (lookup C γ) .fst)
    → ⟨ γ ⊨ unShapeAt C k (oneSameAt C) ⟩♯
  unSameClosed-in C k γ g = unShape-in C k (oneSameAt C) γ
    (λ c ar a c∈ sh →
      subst ⟨_⟩♯ (sym (appAt-adequate (sh3 C) n3 a3 (a ∷ ar ∷ c ∷ γ)))
        (g c ar a c∈ sh))

  unSuccClosed-in : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ((c ar a : S)
       → c .fst ∈ᵗ (lookup C γ) .fst
       → c .fst ≡ pr (ar .fst) (pr (# k) (a .fst))
       → pr (sucV (ar .fst)) (a .fst) ∈ᵗ (lookup C γ) .fst)
    → ⟨ γ ⊨ unShapeAt C k (oneSuccAt C) ⟩♯
  unSuccClosed-in C k γ g = unShape-in C k (oneSuccAt C) γ
    (λ c ar a c∈ sh → ∣ sucʟ ar
      , ( subst ⟨_⟩♯ (sym (sucAtL-adequate (suc n3) zero
            (sucʟ ar ∷ a ∷ ar ∷ c ∷ γ))) (sucʟ-fst ar)
        , subst ⟨_⟩♯ (sym (appAt-adequate (suc (sh3 C)) zero (suc a3)
            (sucʟ ar ∷ a ∷ ar ∷ c ∷ γ)))
            (subst (λ w → pr w (a .fst) ∈ᵗ (lookup C γ) .fst)
              (sym (sucʟ-fst ar)) (g c ar a c∈ sh)) ) ∣♯)
  binSuccClosed-in : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ((c ar a b : S)
       → c .fst ∈ᵗ (lookup C γ) .fst
       → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
       → pr (sucV (ar .fst)) (b .fst) ∈ᵗ (lookup C γ) .fst)
    → ⟨ γ ⊨ binShapeAt C k (succSndAt C) ⟩♯
  binSuccClosed-in C k γ g = binShape-in C k (succSndAt C) γ
    (λ c ar a b c∈ sh → ∣ sucʟ ar
      , ( subst ⟨_⟩♯ (sym (sucAtL-adequate (suc n4) zero
            (sucʟ ar ∷ b ∷ a ∷ ar ∷ c ∷ γ))) (sucʟ-fst ar)
        , subst ⟨_⟩♯ (sym (appAt-adequate (suc (sh4 C)) zero (suc b4)
            (sucʟ ar ∷ b ∷ a ∷ ar ∷ c ∷ γ)))
            (subst (λ w → pr w (b .fst) ∈ᵗ (lookup C γ) .fst)
              (sym (sucʟ-fst ar)) (g c ar a b c∈ sh)) ) ∣♯)
```

</div>
</details>

