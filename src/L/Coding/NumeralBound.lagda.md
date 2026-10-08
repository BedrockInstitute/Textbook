```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Numerals in a successor-closed ordinal stage
<!--zh-->
# 对后继封闭的序数层中的数码
<!--ja-->
# 後者演算について閉じた順序数段階の数項
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter proves that, for an ordinal that contains the empty set and is closed under successors, every finite von Neumann numeral lies in the stage of the constructible hierarchy indexed by that ordinal. The argument is first carried out for any monotone family of stages (`BoundOver`{.Agda}) and then specialized to the constructible hierarchy, where `numeralL`{.Agda} gives the numerals of the model. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明：对于包含空集且对后继封闭的序数，每个有穷冯·诺伊曼数码都属于可构造层级中以该序数为索引的层。论证先对任意单调的层族进行 (`BoundOver`{.Agda})，再特化到可构造层级，其中 `numeralL`{.Agda} 给出模型中的数码。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、空集合を含み後者演算について閉じた順序数に対して、すべての有限なフォン・ノイマン数項が、その順序数で添字づけられた構成可能階層の段階に属することを証明する。議論はまず任意の単調な段階の族について行い (`BoundOver`{.Agda})、その後に構成可能階層へ特殊化する。そこでは `numeralL`{.Agda} がモデルの数項を与える。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.NumeralBound {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr) using ( ∅; #_; sucV )
open import L.Constructible {ℓ} Ωr using ( IsOrd; Lset; Lset-mono )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
open import L.Ordinal {ℓ} Ωr using ( numeral-ord )
open import L.Ordinal.Stages {ℓ} Ωr using ( ord∈Lset-suc )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module BoundOver
  (T : S → S)
  (T-mono : {α β : S} → β ∈ᵗ α → {x : S} → x ∈ᵗ T β → x ∈ᵗ T α)
  (T-ord : (δ : S) → IsOrd δ → δ ∈ᵗ T (sucV δ))
  (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (∅∈λ : ∅ ∈ᵗ lam) where
```
</summary>
<div class="submodule-fold-content">

```agda
  #∈λ : (k : ℕ) → (# k) ∈ᵗ lam
  #∈λ 0    = ∅∈λ
  #∈λ (suc k) = succλ (# k) (#∈λ k)
  #∈Tλ : (k : ℕ) → (# k) ∈ᵗ T lam
  #∈Tλ k = T-mono {α = lam} {β = sucV (# k)} (#∈λ (suc k))
    {x = # k} (T-ord (# k) (numeral-ord k))
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Bound (lam : S) (ordλ : IsOrd lam)
             (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
             (∅∈λ : ∅ ∈ᵗ lam) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open BoundOver Lset Lset-mono ord∈Lset-suc lam ordλ succλ ∅∈λ public
  num∈λ : (k : ℕ) → (numeralL k) .fst ∈ᵗ Lset lam
  num∈λ k = subst (_∈ᵗ Lset lam) (sym (numeralL-fst k)) (#∈Tλ k)
```

</div>
</details>

