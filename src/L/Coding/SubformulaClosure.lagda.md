```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Closure under subformulas
<!--zh-->
# 对子公式封闭
<!--ja-->
# 部分式についての閉包
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter proves that the subformula closure of a formula satisfies `closedAt`{.Agda}. It first proves the seven closure conditions for any set with the property `Peel`{.Agda}, that every member is the key of a formula whose own closure lies in the set, and then obtains the result for the closure itself as `closureClosed`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明一条公式的子公式闭包满足 `closedAt`{.Agda}。先对任意具有 `Peel`{.Agda} 性质的集合证明七条封闭条件，该性质说每个成员都是某条公式的键，而这条公式自己的闭包落在该集合之内；再把结果落到闭包本身，得到 `closureClosed`{.Agda}。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、論理式の部分式の閉包が `closedAt`{.Agda} を満たすことを証明する。まず、`Peel`{.Agda} という性質、すなわちすべての要素がある論理式の鍵であり、その論理式自身の閉包が集合に含まれるという性質を持つ任意の集合について、七つの閉包条件を証明する。そのうえで閉包そのものについての結果を `closureClosed`{.Agda} として得る。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.SubformulaClosure {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯; ∥_∥♯[_]; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Constructions {ℓ} Ωr using ( #_; sucV )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Coding.Closure {ℓ} Ωr using ( closedAt; binShapeAt; unShapeAt; bothSameAt; oneSameAt; oneSuccAt; succSndAt; binSameClosed-in; unSameClosed-in; unSuccClosed-in; binSuccClosed-in )
open import L.Coding.CodeConstructibility {ℓ} Ωr
  using ( closure; closureL; closure-inv; byTag; Concl; key )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}

open ZFStructure 𝒮ʟ using ( S )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {K : Type ℓ} (f : K → V♯) (h : (k : K) → ⟨ isL (f k) ⟩) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cl : ∀ {n} → Formula K n → V♯
    Cl = closure f h

  clo : ∀ {n} → Formula K n → S
  clo φ = closure f h φ , closureL f h φ
```

```agda
  Peel : V♯ → Type (ℓ-suc ℓ)
  Peel C = (x : V♯) → x ∈ᵗ C
         → ∥ (Σ[ m ∶ ℕ ] Σ[ ψ ∶ Formula K m ]
               ((x ≡ key f h ψ) × ((z : V♯) → z ∈ᵗ Cl ψ → z ∈ᵗ C))) ∥♯[ ℓ ]
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (D : S) (peel : Peel (D .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      C : V♯
      C = D .fst

      viaKey : (k : ℕ) (c : S) (ar p : V♯)
             → c .fst ∈ᵗ C → c .fst ≡ pr ar (pr (# k) p)
             → (Q : Ω♯ ℓ)
             → (Concl f h C k ar p → ⟨ Q ⟩♯) → ⟨ Q ⟩♯
      viaKey k c ar p c∈ sh Q g = recΩ Q
        (λ t → g (byTag f h C (t .snd .fst) k ar p (t .snd .snd .snd) (sym (t .snd .snd .fst) ∙ sh)))
        (peel (c .fst) c∈)

      same : ∀ {m} (γ : Vec S m) (k : ℕ)
           → ((ar a b : V♯) → Concl f h C k ar (pr a b)
              → pr ar a ∈ᵗ C × pr ar b ∈ᵗ C)
           → ⟨ (D ∷ γ) ⊨ binShapeAt zero k (bothSameAt zero) ⟩♯
      same γ k use = binSameClosed-in zero k (D ∷ γ)
        (λ c ar a b c∈ sh →
          viaKey k c (ar .fst) (pr (a .fst) (b .fst)) c∈ sh
            ((pr (ar .fst) (a .fst) ∈ C) ∧̃ (pr (ar .fst) (b .fst) ∈ C))
            (use (ar .fst) (a .fst) (b .fst)))

      one : ∀ {m} (γ : Vec S m) (k : ℕ)
          → ((ar a : V♯) → Concl f h C k ar a → pr ar a ∈ᵗ C)
          → ⟨ (D ∷ γ) ⊨ unShapeAt zero k (oneSameAt zero) ⟩♯
      one γ k use = unSameClosed-in zero k (D ∷ γ)
        (λ c ar a c∈ sh →
          viaKey k c (ar .fst) (a .fst) c∈ sh
            (pr (ar .fst) (a .fst) ∈ C) (use (ar .fst) (a .fst)))

      up : ∀ {m} (γ : Vec S m) (k : ℕ)
         → ((ar a : V♯) → Concl f h C k ar a → pr (sucV ar) a ∈ᵗ C)
         → ⟨ (D ∷ γ) ⊨ unShapeAt zero k (oneSuccAt zero) ⟩♯
      up γ k use = unSuccClosed-in zero k (D ∷ γ)
        (λ c ar a c∈ sh →
          viaKey k c (ar .fst) (a .fst) c∈ sh
            (pr (sucV (ar .fst)) (a .fst) ∈ C) (use (ar .fst) (a .fst)))

      sndUp : ∀ {m} (γ : Vec S m) (k : ℕ)
            → ((ar a b : V♯) → Concl f h C k ar (pr a b)
               → pr (sucV ar) b ∈ᵗ C)
            → ⟨ (D ∷ γ) ⊨ binShapeAt zero k (succSndAt zero) ⟩♯
      sndUp γ k use = binSuccClosed-in zero k (D ∷ γ)
        (λ c ar a b c∈ sh →
          viaKey k c (ar .fst) (pr (a .fst) (b .fst)) c∈ sh
            (pr (sucV (ar .fst)) (b .fst) ∈ C)
            (use (ar .fst) (a .fst) (b .fst)))
```

```agda
    closedOf : ∀ {m} (γ : Vec S m) → ⟨ (D ∷ γ) ⊨ closedAt zero ⟩♯
    closedOf γ =
        same γ 2 (λ _ a b r → r a b refl)
      , ( same γ 3 (λ _ a b r → r a b refl)
      , ( same γ 4 (λ _ a b r → r a b refl)
      , ( up γ 6 (λ _ _ r → r)
      , ( up γ 7 (λ _ _ r → r)
      , ( sndUp γ 8 (λ _ a b r → r a b refl)
      , sndUp γ 9 (λ _ a b r → r a b refl) )))))
```

</div>
</details>

```agda
  closureClosed : ∀ {n m} (φ : Formula K n) (γ : Vec S m)
                → ⟨ (clo φ ∷ γ) ⊨ closedAt zero ⟩♯
  closureClosed φ γ = closedOf (clo φ) (closure-inv f h φ) γ
```

</div>
</details>

