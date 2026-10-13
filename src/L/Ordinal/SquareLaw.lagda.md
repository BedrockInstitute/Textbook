```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Ordinal indices, the Gödel pair order, and finite indices
<!--zh-->
# 序数指标、Gödel 对序与有穷指标
<!--ja-->
# 順序数の添字、Gödel 対順序、有限添字
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter supplies the orders and conversions used by the later counting arguments. It makes the index type of an ordinal a well-order by membership (`ordSWO`{.Agda}), orders pairs of indices by the Gödel order, which compares the maximum coordinate first and then lexicographically, and proves it well-founded (`wf≺`{.Agda}). It also relates the finite ordinals to initial segments of the natural numbers (`fromFin`{.Agda}) and proves that pairs inject into a block of size `n · n`{.Agda} (`factor-inj`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
本章提供后面计数论证所用的序与转换。它使序数的索引类型按成员关系成为良序 (`ordSWO`{.Agda})，按 Gödel 序对索引的有序对排序，即先比较较大的坐标，再按字典序比较，并证明该序良基 (`wf≺`{.Agda})。本章还把有限序数与自然数的初始段联系起来 (`fromFin`{.Agda})，并证明有序对可单射到大小为 `n · n`{.Agda} 的块中 (`factor-inj`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
本章は、後の数え上げの議論で用いる順序と変換を与える。順序数の添字の型を帰属関係による整列順序にし (`ordSWO`{.Agda})、添字の対を、最大の座標を先に比べ、次に辞書式で比べる Gödel の順序で並べて、それが整礎であることを示す (`wf≺`{.Agda})。また有限順序数を自然数の始切片と結びつけ (`fromFin`{.Agda})、対が大きさ `n · n`{.Agda} のブロックへ単射に入ることを示す (`factor-inj`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module L.Ordinal.SquareLaw {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isSheaf; sepSheaf; null⊥; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; irrefutableDec; caseSheaf
        ; caseSheaf-yes; caseSheaf-no )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ; foundationV; ∈-irrefl )
open import V.Presentation {ℓ} Ω♯r
  using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj; _∈ₛ_; ∈∈ₛ; isSheaf⟪⟫; isSet⟪⟫ )
open import V.Constructions {ℓ} Ω♯r using ( #_; ω; ω→ )
open import V.Coding {ℓ} Ω♯r using ( #-inj′; #mono )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; mem-ord; ∈#-elim )
open import V.Ordinal.Linear {ℓ} Ω♯r using ( ord-tri )
open import L.WellOrder.Base {ℓ} using ( SWO♯; Tri; lt; eq; gt; module SWO♯ )
```

<!--en-->
## The setting

The chapter works in the structure `𝒮̃ᵥ`{.Agda} of the cumulative hierarchy `V♯`{.Agda}. Opening it brings in the carrier `S`{.Agda}, whose elements are the sets, and the membership `_∈ˢ_`{.Agda}, whose truth values are null propositions. The type `x ∈ᵗ y`{.Agda} of proofs of membership is the underlying type of such a truth value.
<!--zh-->
## 设定

本章在[累积层级]{.term-ref #cumulative-hierarchy} `V♯`{.Agda} 的结构 `𝒮̃ᵥ`{.Agda} 中工作。打开它，载体 `S`{.Agda} 与成员关系 `_∈ˢ_`{.Agda} 便进入作用域：载体的元素就是集合，成员关系的真值是零化命题。成员关系证明的类型 `x ∈ᵗ y`{.Agda} 是这样一个真值的底层类型。
<!--ja-->
## 設定

本章は[累積階層]{.term-ref #cumulative-hierarchy} `V♯`{.Agda} の構造 `𝒮̃ᵥ`{.Agda} の中で働く。これを開くと、台 `S`{.Agda} と帰属 `_∈ˢ_`{.Agda} が使えるようになる。台の要素は集合であり、帰属の真理値は零化命題である。帰属の証明の型 `x ∈ᵗ y`{.Agda} は、そのような真理値の基礎型である。
<!--/-->

```agda
open ZFStructure 𝒮̃ᵥ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The finite counting at the end of the chapter needs only elementary combinatorics from the Cubical library. Multiplication `_·_`{.Agda} gives the size of a product of finite types, and the equivalence `factorEquiv`{.Agda} identifies `Fin n × Fin n`{.Agda} with `Fin (n · n)`{.Agda}. The pigeonhole principle `pigeonhole`{.Agda} says that no function from `Fin (suc n)`{.Agda} to `Fin n`{.Agda} is injective. The order on the natural numbers comes with the fact `isProp≤`{.Agda} that [_≤_](Cubical.Data.Nat.Order.html#_≤_){.Agda} is a proposition, so that the inequalities which bound an index never matter, and `retEq`{.Agda} is the round-trip law of an equivalence.
<!--zh-->
本章末尾的有穷计数只需要 Cubical 库中的初等组合学。乘法 `_·_`{.Agda} 给出有穷类型之积的大小，等价 `factorEquiv`{.Agda} 把 `Fin n × Fin n`{.Agda} 与 `Fin (n · n)`{.Agda} 等同起来。鸽笼原理 `pigeonhole`{.Agda} 说，从 `Fin (suc n)`{.Agda} 到 `Fin n`{.Agda} 的函数都不是单射。自然数的序附带事实 `isProp≤`{.Agda}，即 [_≤_](Cubical.Data.Nat.Order.html#_≤_){.Agda} 是命题，所以界定指标的不等式的证明无关紧要；`retEq`{.Agda} 是等价的[往返律]{.term-ref #round-trip-law}。
<!--ja-->
章末の有限の数え上げに必要なのは、Cubical ライブラリの初等的な組合せ論だけである。乗法 `_·_`{.Agda} は有限型の積の大きさを与え、同値 `factorEquiv`{.Agda} は `Fin n × Fin n`{.Agda} を `Fin (n · n)`{.Agda} と同一視する。鳩の巣原理 `pigeonhole`{.Agda} は、`Fin (suc n)`{.Agda} から `Fin n`{.Agda} への関数が単射でないことを述べる。自然数の順序には、[_≤_](Cubical.Data.Nat.Order.html#_≤_){.Agda} が命題であるという事実 `isProp≤`{.Agda} が伴い、添字を抑える不等式の証明は問題にならない。`retEq`{.Agda} は同値の[往復則]{.term-ref #round-trip-law}である。
<!--/-->

```agda
open import Cubical.Data.Nat using ( _·_ )
import Cubical.Data.Fin.Base as FB
open import Cubical.Data.Fin.Properties using ( factorEquiv; pigeonhole )
open import Cubical.Data.Nat.Order using ( _<_; isProp≤; ≤-refl; ≤-suc; <-split; ¬-<-zero )
open import Cubical.Foundations.Equiv using ( retEq )
```

<!--en-->
## Connectedness

A strict well-order compares any two elements by trichotomy, but only as a sheaf existential: the outcome is merely one of three. On a set that is also a sheaf, this is enough to conclude an equality from two refuted strict comparisons. The lexicographic order below needs this in one place, where it passes from the statement that neither of two first coordinates is smaller to their equality.
<!--zh-->
## 连通性

严格良序通过三分律比较任意两个元素，但只是作为层化存在量化：结果仅仅是三种之一。在同时是[层]{.term-ref #sheaf}的集合上，这足以从两个被反驳的严格比较推出相等。下面的字典序在一处需要这一点：它从「两个第一坐标都不比对方小」过渡到它们相等。
<!--ja-->
## 連結性

狭義整列順序は三分律で任意の二要素を比較するが、それは層化存在量化としてにすぎない。結果は三つのうちのどれかであると言えるだけである。層でもある集合の上では、これで二つの反駁された狭義比較から等式を結論できる。下の辞書式順序は一か所でこれを必要とし、二つの第一座標のどちらも他方より小さくないという主張から、それらの等しさへ移る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓc : Level} {A : Type ℓc} (w : SWO♯ A) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`connex`{.Agda}) Let `w`{.Agda} be a strict well-order on a type `A`{.Agda} that is a set and a sheaf. If neither of two elements `a`{.Agda} and `b`{.Agda} is below the other, then `a ≡ b`{.Agda}. We open the fields of `w`{.Agda} to name its relation and trichotomy.
<!--zh-->
**引理** (`connex`{.Agda}) 设 `w`{.Agda} 是类型 `A`{.Agda} 上的严格良序，而 `A`{.Agda} 是集合，也是[层]{.term-ref #sheaf}。若两个元素 `a`{.Agda} 与 `b`{.Agda} 都不在对方之下，则 `a ≡ b`{.Agda}。我们打开 `w`{.Agda} 的字段，以便称呼它的关系与三分律。
<!--ja-->
**補題** (`connex`{.Agda}) `w`{.Agda} を、集合であり層でもある型 `A`{.Agda} 上の狭義整列順序とする。二つの要素 `a`{.Agda} と `b`{.Agda} のどちらも他方より下にないなら、`a ≡ b`{.Agda} である。`w`{.Agda} のフィールドを開き、その関係と三分律を名指しできるようにする。
<!--/-->

```agda
  open SWO♯ w

  connex : isSet A → isSheaf ℓ A → (a b : A) → (a <∙ b → ⊥₀) → (b <∙ a → ⊥₀) → a ≡ b
```

<!--en-->
**Proof** The goal `a ≡ b`{.Agda} is a proposition because `A`{.Agda} is a set, and it is null because `A`{.Agda} is a sheaf, by `sepSheaf`{.Agda}. So `rec♯`{.Agda} eliminates the trichotomy `tri∙ a b`{.Agda}, a sheaf existential, into a case analysis `decide`{.Agda}.
<!--zh-->
**证明** 目标 `a ≡ b`{.Agda} 是命题，因为 `A`{.Agda} 是集合；它是零化命题，因为 `A`{.Agda} 是[层]{.term-ref #sheaf}，这是 `sepSheaf`{.Agda}。所以 `rec♯`{.Agda} 把三分律 `tri∙ a b`{.Agda} (一个层化存在量化) 消去到分情形 `decide`{.Agda} 中。
<!--ja-->
**証明** 目標 `a ≡ b`{.Agda} は、`A`{.Agda} が集合なので命題であり、`A`{.Agda} が層なので、`sepSheaf`{.Agda} により零化命題である。したがって `rec♯`{.Agda} が三分律 `tri∙ a b`{.Agda} (層化存在量化) を場合分け `decide`{.Agda} へ除去する。
<!--/-->

```agda
  connex setA sA a b ¬ab ¬ba =
    rec♯ ((a ≡ b) , setA a b) (λ P d f → sepSheaf sA P d a b f) decide (tri∙ a b)
    where
```

<!--en-->
In the case `lt`{.Agda} the refutation `¬ab`{.Agda} applies to the proof, and in the case `gt`{.Agda} the refutation `¬ba`{.Agda} does. In the case `eq`{.Agda} the path is the wanted equality.
<!--zh-->
在 `lt`{.Agda} 情形，反驳 `¬ab`{.Agda} 作用于该证明；在 `gt`{.Agda} 情形，反驳 `¬ba`{.Agda} 作用于它。在 `eq`{.Agda} 情形，路径就是所要的相等。
<!--ja-->
`lt`{.Agda} の場合には反駁 `¬ab`{.Agda} がその証明に適用され、`gt`{.Agda} の場合には反駁 `¬ba`{.Agda} が適用される。`eq`{.Agda} の場合には、そのパスが求める等式である。
<!--/-->

```agda
    decide : Tri (a <∙ b) (a ≡ b) (b <∙ a) → a ≡ b
    decide (lt h) = ⊥₀-rec (¬ab h)
    decide (eq p) = p
    decide (gt h) = ⊥₀-rec (¬ba h)
```

</div>
</details>

<!--en-->
## Lexicographic products

The Gödel order on pairs compares coordinates in several steps, and its well-foundedness comes from that of lexicographic products. Given a strict well-order on `X`{.Agda} and a well-founded relation on `Y`{.Agda}, the product `X × Y`{.Agda} is ordered by comparing first coordinates in `X`{.Agda} and, only when neither of the two strict comparisons holds, comparing second coordinates in `Y`{.Agda}. Nothing is asked of `Y`{.Agda} beyond well-foundedness, neither trichotomy nor transitivity. We prove that the product order is well founded, with accessibility in the sheafified sense.
<!--zh-->
## 字典序的乘积

对有序对的 Gödel 序分几步比较坐标，它的良基性来自字典序乘积的良基性。给定 `X`{.Agda} 上的严格良序和 `Y`{.Agda} 上的良基关系，乘积 `X × Y`{.Agda} 这样排序：先在 `X`{.Agda} 中比较第一坐标，只有当两个方向的严格比较都不成立时，才在 `Y`{.Agda} 中比较第二坐标。对 `Y`{.Agda} 除良基性外不作要求，既不要求三分律，也不要求传递性。我们证明乘积序是良基的，其可及性取层化的意义。
<!--ja-->
## 辞書式の積

対に対する Gödel 順序は座標を何段階かで比較し、その整礎性は辞書式の積の整礎性から来る。`X`{.Agda} 上の狭義整列順序と `Y`{.Agda} 上の整礎な関係が与えられたとき、積 `X × Y`{.Agda} は、まず `X`{.Agda} で第一座標を比較し、二つの狭義比較がどちらも成り立たないときにだけ `Y`{.Agda} で第二座標を比較して順序づけられる。`Y`{.Agda} には整礎性のほか何も要求せず、三分律も推移性も要らない。積の順序が整礎であることを、層化された意味での到達可能性で証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Lexicographic {ℓx ℓy : Level} {X : Type ℓx} {Y : Type ℓy} (u : SWO♯ X)
         (setX : isSet X) (sX : isSheaf ℓ X)
         (_<ᵥ_ : Y → Y → Type (ℓ-suc ℓ)) (wfv : Sheafified.WellFounded♯ _<ᵥ_ ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module fixes a strict well-order `u`{.Agda} on a set `X`{.Agda} that is a sheaf, and a relation `_<ᵥ_`{.Agda} on `Y`{.Agda} with its well-foundedness `wfv`{.Agda}. Both relations take values at the level `ℓ-suc ℓ`{.Agda}. We name the fields of `u`{.Agda}.
<!--zh-->
模块固定集合 `X`{.Agda} (同时是[层]{.term-ref #sheaf}) 上的严格良序 `u`{.Agda}，以及 `Y`{.Agda} 上的关系 `_<ᵥ_`{.Agda} 及其良基性 `wfv`{.Agda}。两个关系都取值于等级 `ℓ-suc ℓ`{.Agda}。我们给 `u`{.Agda} 的字段命名。
<!--ja-->
このモジュールは、層でもある集合 `X`{.Agda} 上の狭義整列順序 `u`{.Agda} と、`Y`{.Agda} 上の関係 `_<ᵥ_`{.Agda} とその整礎性 `wfv`{.Agda} を固定する。どちらの関係もレベル `ℓ-suc ℓ`{.Agda} に値をとる。`u`{.Agda} のフィールドに名前をつける。
<!--/-->

```agda
  private module U = SWO♯ u
```

<!--en-->
**Definition** (`_≺×_`{.Agda}) A pair is smaller when its first coordinate is smaller, or when neither first coordinate is smaller than the other and its second coordinate is smaller. The middle clause is how equality of first coordinates enters. By `connex`{.Agda}, two refuted comparisons give a path.
<!--zh-->
**定义** (`_≺×_`{.Agda}) 一个有序对更小，当且仅当它的第一坐标更小，或者两个第一坐标都不比对方小而它的第二坐标更小。中间的子句就是第一坐标相等的表达方式：由 `connex`{.Agda}，两个被反驳的比较给出一条路径。
<!--ja-->
**定義** (`_≺×_`{.Agda}) 対が小さいのは、第一座標が小さいとき、または二つの第一座標のどちらも他方より小さくなく、第二座標が小さいときである。中央の節が第一座標が等しいことの表し方である。`connex`{.Agda} により、二つの反駁された比較からパスが得られる。
<!--/-->

```agda
  _≺×_ : X × Y → X × Y → Type (ℓ-suc ℓ)
  (a , x) ≺× (b , y) =
    (a U.<∙ b) ⊎ (((a U.<∙ b) → ⊥₀) × ((b U.<∙ a) → ⊥₀) × (x <ᵥ y))
```

<!--en-->
The module `W`{.Agda} collects the sheafified accessibility of this order, with the constructor `W.acc`{.Agda} and the fact `W.nullAcc♯`{.Agda} that accessibility is a null proposition.
<!--zh-->
模块 `W`{.Agda} 汇集这一序的层化可及性，包括构造子 `W.acc`{.Agda} 以及「可及性是零化命题」这一事实 `W.nullAcc♯`{.Agda}。
<!--ja-->
モジュール `W`{.Agda} は、この順序の層化された到達可能性を集めたもので、構成子 `W.acc`{.Agda} と、到達可能性が零化命題であるという事実 `W.nullAcc♯`{.Agda} を含む。
<!--/-->

```agda
  private module W = Sheafified _≺×_ ℓ
```

<!--en-->
For a first coordinate `a`{.Agda}, the proposition `Z a`{.Agda} says that all pairs with first coordinate `a`{.Agda} are accessible.
<!--zh-->
对第一坐标 `a`{.Agda}，命题 `Z a`{.Agda} 说，第一坐标为 `a`{.Agda} 的所有有序对都是可及的。
<!--ja-->
第一座標 `a`{.Agda} に対して、命題 `Z a`{.Agda} は、第一座標が `a`{.Agda} のすべての対が到達可能であることを述べる。
<!--/-->

```agda
  private
    Z : X → hProp _
    Z a = ((x : Y) → W.Acc♯ (a , x)) , isPropΠ λ _ → W.isPropAcc♯
```

<!--en-->
**Lemma** (`stepA`{.Agda}) If `Z b`{.Agda} holds for every `b`{.Agda} below `a`{.Agda}, then `Z a`{.Agda} holds. We induct along `_<ᵥ_`{.Agda} on the second coordinate. The accessibility of `(a , x)`{.Agda} is a null proposition (`W.nullAcc♯`{.Agda}), so induction into it is available, and `stepX`{.Agda} is the induction step.
<!--zh-->
**引理** (`stepA`{.Agda}) 若对每个低于 `a`{.Agda} 的 `b`{.Agda} 都有 `Z b`{.Agda}，则 `Z a`{.Agda} 成立。我们沿 `_<ᵥ_`{.Agda} 对第二坐标归纳。`(a , x)`{.Agda} 的可及性是零化命题 (`W.nullAcc♯`{.Agda})，所以可以向它归纳，`stepX`{.Agda} 是归纳步。
<!--ja-->
**補題** (`stepA`{.Agda}) `a`{.Agda} より下のすべての `b`{.Agda} について `Z b`{.Agda} が成り立つなら、`Z a`{.Agda} が成り立つ。第二座標について `_<ᵥ_`{.Agda} に沿って帰納する。`(a , x)`{.Agda} の到達可能性は零化命題 (`W.nullAcc♯`{.Agda}) なので、それへの帰納が使え、`stepX`{.Agda} が帰納段階である。
<!--/-->

```agda
    stepA : (a : X) → ((b : X) → b U.<∙ a → ⟨ Z b ⟩) → ⟨ Z a ⟩
    stepA a ihA = Sheafified.induction _<ᵥ_ ℓ wfv
      (λ x → W.Acc♯ (a , x) , W.isPropAcc♯) (λ x → W.nullAcc♯ (a , x)) stepX
      where
```

<!--en-->
**Proof** The function `below`{.Agda} shows that every pair `(b , y)`{.Agda} below `(a , x)`{.Agda} is accessible. If `b`{.Agda} is below `a`{.Agda}, the outer hypothesis `ihA`{.Agda} gives it at once.
<!--zh-->
**证明** 函数 `below`{.Agda} 证明每个低于 `(a , x)`{.Agda} 的有序对 `(b , y)`{.Agda} 都是可及的。若 `b`{.Agda} 低于 `a`{.Agda}，外层假设 `ihA`{.Agda} 立即给出结论。
<!--ja-->
**証明** 関数 `below`{.Agda} は、`(a , x)`{.Agda} より下のすべての対 `(b , y)`{.Agda} が到達可能であることを示す。`b`{.Agda} が `a`{.Agda} より下なら、外側の仮定 `ihA`{.Agda} がすぐにそれを与える。
<!--/-->

```agda
      below : (x : Y) → ((y : Y) → y <ᵥ x → W.Acc♯ (a , y))
            → (q : X × Y) → q ≺× (a , x) → W.Acc♯ q
      below x ihX (b , y) (inl h) = ihA b h y
```

<!--en-->
Otherwise neither of `b`{.Agda} and `a`{.Agda} is below the other, so they are equal by `connex`{.Agda}, and `y`{.Agda} is below `x`{.Agda}. The inner hypothesis `ihX`{.Agda} gives the accessibility of `(a , y)`{.Agda}, which we transport along the path to `(b , y)`{.Agda}.
<!--zh-->
否则 `b`{.Agda} 与 `a`{.Agda} 都不在对方之下，所以由 `connex`{.Agda} 它们相等，并且 `y`{.Agda} 低于 `x`{.Agda}。内层假设 `ihX`{.Agda} 给出 `(a , y)`{.Agda} 的可及性，我们把它沿路径传输到 `(b , y)`{.Agda}。
<!--ja-->
そうでなければ、`b`{.Agda} と `a`{.Agda} のどちらも他方より下にないので、`connex`{.Agda} により等しく、`y`{.Agda} は `x`{.Agda} より下にある。内側の仮定 `ihX`{.Agda} が `(a , y)`{.Agda} の到達可能性を与え、それをパスに沿って `(b , y)`{.Agda} へ輸送する。
<!--/-->

```agda
      below x ihX (b , y) (inr (¬ba , ¬ab , h)) =
        subst (λ z → W.Acc♯ (z , y)) (sym (connex u setX sX b a ¬ba ¬ab)) (ihX y h)
```

<!--en-->
The step `stepX`{.Agda} assembles the accessibility of `(a , x)`{.Agda} from that of all pairs below it, by `W.acc`{.Agda}.
<!--zh-->
步骤 `stepX`{.Agda} 用 `W.acc`{.Agda}，由低于 `(a , x)`{.Agda} 的所有有序对的可及性，装配出 `(a , x)`{.Agda} 的可及性。
<!--ja-->
段階 `stepX`{.Agda} は、`W.acc`{.Agda} により、`(a , x)`{.Agda} より下のすべての対の到達可能性から `(a , x)`{.Agda} の到達可能性を組み立てる。
<!--/-->

```agda
      stepX : (x : Y) → ((y : Y) → y <ᵥ x → W.Acc♯ (a , y)) → W.Acc♯ (a , x)
      stepX x ihX = W.acc (below x ihX)
```

<!--en-->
**Theorem** (`prodWF`{.Agda}) The product order is well founded. We induct on the first coordinate `a`{.Agda} along `U._<∙_`{.Agda}, by its well-foundedness `U.wf∙`{.Agda}, into the family `Z`{.Agda}. Every `Z a`{.Agda} is null, since accessibility is, and `stepA`{.Agda} is the induction step.
<!--zh-->
**定理** (`prodWF`{.Agda}) 乘积序是良基的。我们利用 `U.wf∙`{.Agda} 的良基性，沿 `U._<∙_`{.Agda} 对第一坐标 `a`{.Agda} 向族 `Z`{.Agda} 归纳。每个 `Z a`{.Agda} 都是零化命题，因为可及性是；`stepA`{.Agda} 是归纳步。
<!--ja-->
**定理** (`prodWF`{.Agda}) 積の順序は整礎である。第一座標 `a`{.Agda} について、`U.wf∙`{.Agda} の整礎性により `U._<∙_`{.Agda} に沿って、族 `Z`{.Agda} へ帰納する。到達可能性が零化命題なので、どの `Z a`{.Agda} も零化命題であり、`stepA`{.Agda} が帰納段階である。
<!--/-->

```agda
  prodWF : W.WellFounded♯
  prodWF (a , x) = Sheafified.induction U._<∙_ ℓ U.wf∙ Z
    (λ a P d f x → W.nullAcc♯ (a , x) P d λ p → f p x) stepA a x
```

</div>
</details>

<!--en-->
## The order of an ordinal's indices

An ordinal `α`{.Agda} is a set, so its members are named by the indices of its canonical presentation `⟪ α ⟫`{.Agda}, and the function `⟪ α ⟫↪`{.Agda} sends an index to the element it names. Comparing two indices by membership of the named elements gives a strict well-order on this type: trichotomy is that of ordinals, irreflexivity and well-foundedness are those of membership in `V♯`{.Agda}, and transitivity is the transitivity of an ordinal. The module `OnOrdinal`{.Agda} fixes an ordinal with its certificate and builds, in turn, this order on indices, the larger of two indices, the Gödel order on pairs, and the well-foundedness of that order by an embedding into lexicographic products.
<!--zh-->
## 序数的指标上的序

序数 `α`{.Agda} 是集合，所以它的元素由它的典范呈现 `⟪ α ⟫`{.Agda} 的指标来命名，函数 `⟪ α ⟫↪`{.Agda} 把指标送到它所命名的元素。按所命名元素的成员关系比较两个指标，就在这个类型上得到严格良序：三分律是序数的三分律，非自反性与良基性是 `V♯`{.Agda} 中成员关系的，传递性则是序数的传递性。模块 `OnOrdinal`{.Agda} 固定一个序数及其证书，依次构造：指标上的这个序、两个指标中较大者、有序对上的 Gödel 序，以及通过嵌入字典序乘积得到的该序的良基性。
<!--ja-->
## 順序数の添字の上の順序

順序数 `α`{.Agda} は集合なので、その成員はその正準な提示 `⟪ α ⟫`{.Agda} の添字で名指しされ、関数 `⟪ α ⟫↪`{.Agda} が添字をそれが名指す要素へ送る。名指された要素の帰属で二つの添字を比べると、この型の上の狭義整列順序が得られる。三分律は順序数の三分律であり、非反射性と整礎性は `V♯`{.Agda} の帰属のものであり、推移性は順序数の推移性である。モジュール `OnOrdinal`{.Agda} は順序数とその証明書を固定し、順に、添字の上のこの順序、二つの添字のうち大きいほう、対の上の Gödel 順序、そして辞書式の積への埋め込みによるその順序の整礎性を構成する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module OnOrdinal (α : S) (oα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`_≺₁_`{.Agda}) An index `m`{.Agda} is below an index `n`{.Agda} when the element named by `m`{.Agda} belongs to the element named by `n`{.Agda}.
<!--zh-->
**定义** (`_≺₁_`{.Agda}) 指标 `m`{.Agda} 低于指标 `n`{.Agda}，当且仅当 `m`{.Agda} 所命名的元素属于 `n`{.Agda} 所命名的元素。
<!--ja-->
**定義** (`_≺₁_`{.Agda}) 添字 `m`{.Agda} が添字 `n`{.Agda} より下にあるとは、`m`{.Agda} が名指す要素が `n`{.Agda} が名指す要素に属することである。
<!--/-->

```agda
  _≺₁_ : ⟪ α ⟫ → ⟪ α ⟫ → Type (ℓ-suc ℓ)
  m ≺₁ n = ⟪ α ⟫↪ m ∈ᵗ ⟪ α ⟫↪ n
```

<!--en-->
**Lemma** (`ord-inord`{.Agda}) Every named element is an ordinal, since the members of an ordinal are ordinals (`mem-ord`{.Agda}).
<!--zh-->
**引理** (`ord-inord`{.Agda}) 每个被命名的元素都是序数，因为序数的元素是序数 (`mem-ord`{.Agda})。
<!--ja-->
**補題** (`ord-inord`{.Agda}) 名指されたどの要素も順序数である。順序数の成員が順序数だからである (`mem-ord`{.Agda})。
<!--/-->

```agda
  ord-inord : (m : ⟪ α ⟫) → IsOrd (⟪ α ⟫↪ m)
  ord-inord m = mem-ord {A = α} oα (⟪ α ⟫↪ m) (member α m)
```

<!--en-->
**Lemma** (`tri₁`{.Agda}) Any two indices are comparable, as a sheaf existential. The trichotomy `ord-tri`{.Agda} of the two named ordinals is itself a sheaf existential, so `map♯`{.Agda} applies the translation `go`{.Agda} under it.
<!--zh-->
**引理** (`tri₁`{.Agda}) 任意两个指标都可比较，结论是层化存在量化。两个被命名的序数的三分律 `ord-tri`{.Agda} 本身就是层化存在量化，所以 `map♯`{.Agda} 在其下应用翻译 `go`{.Agda}。
<!--ja-->
**補題** (`tri₁`{.Agda}) 任意の二つの添字は比較可能であり、結論は層化存在量化である。名指された二つの順序数の三分律 `ord-tri`{.Agda} は、それ自体が層化存在量化なので、`map♯`{.Agda} がその下で翻訳 `go`{.Agda} を適用する。
<!--/-->

```agda
  tri₁ : (m n : ⟪ α ⟫) → ∥ Tri (m ≺₁ n) (m ≡ n) (n ≺₁ m) ∥♯[ ℓ ]
  tri₁ m n = map♯ go (ord-tri (⟪ α ⟫↪ m) (ord-inord m) (⟪ α ⟫↪ n) (ord-inord n))
    where
```

<!--en-->
The function `go`{.Agda} translates the three outcomes. A membership is a comparison of the indices. An equation of the named elements gives an equation of the indices, because the naming function is injective (`↪-inj`{.Agda}).
<!--zh-->
函数 `go`{.Agda} 翻译三种结果。成员关系就是指标的比较。所命名元素的相等给出指标的相等，因为命名函数是单射 (`↪-inj`{.Agda})。
<!--ja-->
関数 `go`{.Agda} は三つの結果を翻訳する。帰属は添字の比較である。名指された要素の等式は、名指しの関数が単射なので (`↪-inj`{.Agda})、添字の等式を与える。
<!--/-->

```agda
    go : (m ≺₁ n) ⊎ ((⟪ α ⟫↪ m ≡ ⟪ α ⟫↪ n) ⊎ (n ≺₁ m)) → Tri (m ≺₁ n) (m ≡ n) (n ≺₁ m)
    go (inl h)       = lt h
    go (inr (inl p)) = eq (↪-inj {v = α} p)
    go (inr (inr h)) = gt h
```

<!--en-->
**Lemma** (`irr₁`{.Agda}) No index is below itself, by the irreflexivity `∈-irrefl`{.Agda} of membership.
<!--zh-->
**引理** (`irr₁`{.Agda}) 没有指标低于它自己，这是成员关系的非自反性 `∈-irrefl`{.Agda}。
<!--ja-->
**補題** (`irr₁`{.Agda}) どの添字も自分自身より下にない。これは帰属の非反射性 `∈-irrefl`{.Agda} による。
<!--/-->

```agda
  irr₁ : (m : ⟪ α ⟫) → (m ≺₁ m → ⊥₀)
  irr₁ m h = ∈-irrefl (⟪ α ⟫↪ m) h
```

<!--en-->
**Lemma** (`trans₁`{.Agda}) If `m`{.Agda} is below `n`{.Agda} and `n`{.Agda} is below `k`{.Agda}, then `m`{.Agda} is below `k`{.Agda}. The element named by `k`{.Agda} is an ordinal, so it is a transitive set, and its transitivity, the first component of `ord-inord k`{.Agda}, moves the element named by `m`{.Agda} into it.
<!--zh-->
**引理** (`trans₁`{.Agda}) 若 `m`{.Agda} 低于 `n`{.Agda} 且 `n`{.Agda} 低于 `k`{.Agda}，则 `m`{.Agda} 低于 `k`{.Agda}。`k`{.Agda} 所命名的元素是序数，因而是传递集，它的传递性，即 `ord-inord k`{.Agda} 的第一个分量，把 `m`{.Agda} 所命名的元素移入其中。
<!--ja-->
**補題** (`trans₁`{.Agda}) `m`{.Agda} が `n`{.Agda} より下にあり `n`{.Agda} が `k`{.Agda} より下にあるなら、`m`{.Agda} は `k`{.Agda} より下にある。`k`{.Agda} が名指す要素は順序数なので推移的集合であり、その推移性、すなわち `ord-inord k`{.Agda} の第一成分が、`m`{.Agda} が名指す要素をその中へ移す。
<!--/-->

```agda
  trans₁ : (m n k : ⟪ α ⟫) → m ≺₁ n → n ≺₁ k → m ≺₁ k
  trans₁ m n k h h' = ord-inord k .fst h h'
```

<!--en-->
The module `W₁`{.Agda} collects the sheafified accessibility of the order `_≺₁_`{.Agda}.
<!--zh-->
模块 `W₁`{.Agda} 汇集序 `_≺₁_`{.Agda} 的层化可及性。
<!--ja-->
モジュール `W₁`{.Agda} は、順序 `_≺₁_`{.Agda} の層化された到達可能性を集める。
<!--/-->

```agda
  private module W₁ = Sheafified _≺₁_ ℓ
```

<!--en-->
**Lemma** (`wf₁`{.Agda}) The order on indices is well founded. The foundation of the hierarchy, `foundationV`{.Agda}, is a sheafified accessibility for membership of `V♯`{.Agda}, and we pull it back along the naming function. We induct along membership on the element `v`{.Agda} that an index names.
<!--zh-->
**引理** (`wf₁`{.Agda}) 指标上的序是良基的。层级的基础公理 `foundationV`{.Agda} 是 `V♯`{.Agda} 的成员关系的层化可及性，我们沿命名函数把它拉回来。我们沿成员关系对指标所命名的元素 `v`{.Agda} 归纳。
<!--ja-->
**補題** (`wf₁`{.Agda}) 添字の上の順序は整礎である。階層の基礎の公理 `foundationV`{.Agda} は `V♯`{.Agda} の帰属に対する層化された到達可能性であり、それを名指しの関数に沿って引き戻す。添字が名指す要素 `v`{.Agda} について、帰属に沿って帰納する。
<!--/-->

```agda
  wf₁ : W₁.WellFounded♯
  wf₁ m = Sheafified.induction _∈ᵗ_ ℓ foundationV Z nZ step (⟪ α ⟫↪ m) m refl
    where
```

<!--en-->
The statement to prove for `v`{.Agda} is `Z v`{.Agda}: every index naming `v`{.Agda} is accessible. It is a null proposition (`nZ`{.Agda}), since accessibility is.
<!--zh-->
对 `v`{.Agda} 要证明的陈述是 `Z v`{.Agda}：命名 `v`{.Agda} 的每个指标都是可及的。它是零化命题 (`nZ`{.Agda})，因为可及性是。
<!--ja-->
`v`{.Agda} について証明する主張は `Z v`{.Agda}、すなわち `v`{.Agda} を名指すどの添字も到達可能であることである。到達可能性が零化命題なので、これは零化命題 (`nZ`{.Agda}) である。
<!--/-->

```agda
    Z : V♯ → hProp _
    Z v = ((n : ⟪ α ⟫) → ⟪ α ⟫↪ n ≡ v → W₁.Acc♯ n) , isPropΠ λ _ → isPropΠ λ _ → W₁.isPropAcc♯
    nZ : (v : V♯) → _
    nZ v P d f n e = W₁.nullAcc♯ n P d λ p → f p n e
```

<!--en-->
In the induction step, let `n`{.Agda} name `v`{.Agda}, by an equation `e`{.Agda}. An index `k`{.Agda} below `n`{.Agda} names an element that belongs to `v`{.Agda}, after transport along `e`{.Agda}. The induction hypothesis at that element gives the accessibility of `k`{.Agda}, and `W₁.acc`{.Agda} concludes.
<!--zh-->
在归纳步中，设 `n`{.Agda} 通过等式 `e`{.Agda} 命名 `v`{.Agda}。低于 `n`{.Agda} 的指标 `k`{.Agda} 所命名的元素，沿 `e`{.Agda} 传输后属于 `v`{.Agda}。归纳假设在该元素处给出 `k`{.Agda} 的可及性，再由 `W₁.acc`{.Agda} 得出结论。
<!--ja-->
帰納段階では、`n`{.Agda} が等式 `e`{.Agda} によって `v`{.Agda} を名指すとする。`n`{.Agda} より下の添字 `k`{.Agda} が名指す要素は、`e`{.Agda} に沿って輸送すると `v`{.Agda} に属する。その要素での帰納法の仮定が `k`{.Agda} の到達可能性を与え、`W₁.acc`{.Agda} が結論を出す。
<!--/-->

```agda
    step : (v : V♯) → ((w : V♯) → w ∈ᵗ v → ⟨ Z w ⟩) → ⟨ Z v ⟩
    step v ih n e = W₁.acc λ k k≺n → ih (⟪ α ⟫↪ k) (subst (⟪ α ⟫↪ k ∈ᵗ_) e k≺n) k refl
```

<!--en-->
**Theorem** (`ordSWO`{.Agda}) The membership order on the indices of an ordinal is a strict well-order in the sense of `SWO♯`{.Agda}. Its relation is `_≺₁_`{.Agda}, and its first law is the trichotomy `tri₁`{.Agda}.
<!--zh-->
**定理** (`ordSWO`{.Agda}) 序数的指标上的成员关系序是 `SWO♯`{.Agda} 意义下的严格良序。它的关系是 `_≺₁_`{.Agda}，第一条定律是三分律 `tri₁`{.Agda}。
<!--ja-->
**定理** (`ordSWO`{.Agda}) 順序数の添字の上の帰属による順序は、`SWO♯`{.Agda} の意味での狭義整列順序である。その関係は `_≺₁_`{.Agda} であり、最初の法則は三分律 `tri₁`{.Agda} である。
<!--/-->

```agda
  ordSWO : SWO♯ ⟪ α ⟫
  ordSWO = record
    { _<∙_   = _≺₁_
    ; tri∙   = tri₁
```

<!--en-->
The remaining laws are irreflexivity, transitivity and well-foundedness, which are the three lemmas above.
<!--zh-->
其余的定律是非自反性、传递性与良基性，也就是上面的三条引理。
<!--ja-->
残りの法則は非反射性、推移性、整礎性であり、上の三つの補題である。
<!--/-->

```agda
    ; irr∙   = irr₁
    ; trans∙ = trans₁
    ; wf∙    = wf₁ }
```

<!--en-->
The next construction picks the larger of two indices. Choosing requires deciding whether `m`{.Agda} is below `n`{.Agda}, and the membership of the named elements has a small copy `_∈ₛ_`{.Agda}, a proposition of level `ℓ`{.Agda}. Its decision is irrefutable, so a value can be defined on the two cases by `caseSheaf`{.Agda}, provided that the target is a sheaf. The presentation `⟪ α ⟫`{.Agda} is one (`isSheaf⟪⟫`{.Agda}). We write `m ≤₁ n`{.Agda} for the statement that `n`{.Agda} is not below `m`{.Agda}.
<!--zh-->
下一个构造取两个指标中较大者。选取需要判定 `m`{.Agda} 是否低于 `n`{.Agda}，而所命名元素的成员关系有小副本 `_∈ₛ_`{.Agda}，是等级 `ℓ`{.Agda} 的命题。它的判定是不可反驳的，所以只要目标是[层]{.term-ref #sheaf}，就可以用 `caseSheaf`{.Agda} 在两种情形上定义一个值。呈现 `⟪ α ⟫`{.Agda} 就是这样的[层]{.term-ref #sheaf} (`isSheaf⟪⟫`{.Agda})。我们用 `m ≤₁ n`{.Agda} 表示「`n`{.Agda} 不低于 `m`{.Agda}」。
<!--ja-->
次の構成は二つの添字のうち大きいほうを選ぶ。選ぶには `m`{.Agda} が `n`{.Agda} より下にあるかを判定する必要があり、名指された要素の帰属には小さな複製 `_∈ₛ_`{.Agda}、すなわちレベル `ℓ`{.Agda} の命題がある。その判定は反論不能なので、目標が層であれば、`caseSheaf`{.Agda} により二つの場合に値を定義できる。提示 `⟪ α ⟫`{.Agda} はそのような層である (`isSheaf⟪⟫`{.Agda})。`m ≤₁ n`{.Agda} で「`n`{.Agda} が `m`{.Agda} より下にない」という主張を表す。
<!--/-->

```agda
  _≤₁_ : ⟪ α ⟫ → ⟪ α ⟫ → Type (ℓ-suc ℓ)
  m ≤₁ n = n ≺₁ m → ⊥₀
```

<!--en-->
`-- perf:` `maxOrd`{.Agda} is sealed with `max-lt`{.Agda} and `max-nlt`{.Agda}: its `caseSheaf`{.Agda} body unfolds into the equivalence behind `isSheaf⟪⟫`{.Agda}, and a consumer comparing a maximum with `maxOrd`{.Agda} ran past 40 s per definition; sealed, it checks in under 0.2 s.
<!--zh-->
`-- perf:` `maxOrd`{.Agda} 连同 `max-lt`{.Agda} 与 `max-nlt`{.Agda} 一起封装：它的 `caseSheaf`{.Agda} 体会展开成 `isSheaf⟪⟫`{.Agda} 背后的等价，而使用者把某个最大值与 `maxOrd`{.Agda} 比较时，每个定义都超过 40 秒；封装之后不到 0.2 秒即可检查完。
<!--ja-->
`-- perf:` `maxOrd`{.Agda} は `max-lt`{.Agda} と `max-nlt`{.Agda} とともに封じてある。その `caseSheaf`{.Agda} の本体は `isSheaf⟪⟫`{.Agda} の背後の同値へ展開され、利用者が最大値を `maxOrd`{.Agda} と比較すると、定義ごとに 40 秒を超えた。封じると 0.2 秒未満で検査できる。
<!--/-->

<!--en-->
**Definition** (`maxOrd`{.Agda}) The larger of `m`{.Agda} and `n`{.Agda} is `n`{.Agda} if the small membership holds and `m`{.Agda} if it fails. The definition is `opaque`{.Agda}.
<!--zh-->
**定义** (`maxOrd`{.Agda}) `m`{.Agda} 与 `n`{.Agda} 中较大者，在小成员关系成立时是 `n`{.Agda}，不成立时是 `m`{.Agda}。定义是 `opaque`{.Agda} 的。
<!--ja-->
**定義** (`maxOrd`{.Agda}) `m`{.Agda} と `n`{.Agda} のうち大きいほうは、小さな帰属が成り立つなら `n`{.Agda}、成り立たないなら `m`{.Agda} である。定義は `opaque`{.Agda} である。
<!--/-->

```agda
  opaque
    maxOrd : ⟪ α ⟫ → ⟪ α ⟫ → ⟪ α ⟫
    maxOrd m n = caseSheaf (⟪ α ⟫↪ m ∈ₛ ⟪ α ⟫↪ n) (isSheaf⟪⟫ α) (λ _ → n) (λ _ → m)
```

<!--en-->
**Lemma** (`max-lt`{.Agda}) If `m`{.Agda} is below `n`{.Agda}, the maximum is `n`{.Agda}. This is the gluing law `caseSheaf-yes`{.Agda} at the small membership, which `∈∈ₛ`{.Agda} supplies.
<!--zh-->
**引理** (`max-lt`{.Agda}) 若 `m`{.Agda} 低于 `n`{.Agda}，则最大者是 `n`{.Agda}。这是粘合律 `caseSheaf-yes`{.Agda} 在小成员关系处的实例，小成员关系由 `∈∈ₛ`{.Agda} 提供。
<!--ja-->
**補題** (`max-lt`{.Agda}) `m`{.Agda} が `n`{.Agda} より下にあれば、最大は `n`{.Agda} である。これは貼り合わせ則 `caseSheaf-yes`{.Agda} の、小さな帰属における場合で、小さな帰属は `∈∈ₛ`{.Agda} が与える。
<!--/-->

```agda
    max-lt : (m n : ⟪ α ⟫) → m ≺₁ n → maxOrd m n ≡ n
    max-lt m n h = caseSheaf-yes (⟪ α ⟫↪ m ∈ₛ ⟪ α ⟫↪ n) (isSheaf⟪⟫ α) (λ _ → n) (λ _ → m)
      (∈∈ₛ {a = ⟪ α ⟫↪ m} {b = ⟪ α ⟫↪ n} .fst h)
```

<!--en-->
**Lemma** (`max-nlt`{.Agda}) If `m`{.Agda} is not below `n`{.Agda}, the maximum is `m`{.Agda}, by the gluing law `caseSheaf-no`{.Agda}.
<!--zh-->
**引理** (`max-nlt`{.Agda}) 若 `m`{.Agda} 不低于 `n`{.Agda}，则最大者是 `m`{.Agda}，由粘合律 `caseSheaf-no`{.Agda} 得出。
<!--ja-->
**補題** (`max-nlt`{.Agda}) `m`{.Agda} が `n`{.Agda} より下にないなら、最大は `m`{.Agda} である。貼り合わせ則 `caseSheaf-no`{.Agda} による。
<!--/-->

```agda
    max-nlt : (m n : ⟪ α ⟫) → (m ≺₁ n → ⊥₀) → maxOrd m n ≡ m
    max-nlt m n h = caseSheaf-no (⟪ α ⟫↪ m ∈ₛ ⟪ α ⟫↪ n) (isSheaf⟪⟫ α) (λ _ → n) (λ _ → m)
      (λ s → h (∈∈ₛ {a = ⟪ α ⟫↪ m} {b = ⟪ α ⟫↪ n} .snd s))
```

<!--en-->
**Lemma** (`max-spec`{.Agda}) The maximum is an upper bound: `m ≤₁ maxOrd m n`{.Agda} and `n ≤₁ maxOrd m n`{.Agda}. The proof uses the decision of the small membership, and we first name the pieces.
<!--zh-->
**引理** (`max-spec`{.Agda}) 最大者是上界：`m ≤₁ maxOrd m n`{.Agda} 且 `n ≤₁ maxOrd m n`{.Agda}。证明用到小成员关系的判定，我们先给各部分命名。
<!--ja-->
**補題** (`max-spec`{.Agda}) 最大は上界である。すなわち `m ≤₁ maxOrd m n`{.Agda} かつ `n ≤₁ maxOrd m n`{.Agda} である。証明は小さな帰属の判定を使うので、まず部品に名前をつける。
<!--/-->

```agda
  max-spec : (m n : ⟪ α ⟫) → (m ≤₁ maxOrd m n) × (n ≤₁ maxOrd m n)
  max-spec m n = left , right
    where
```

<!--en-->
Write `Q`{.Agda} for the small membership of `m`{.Agda} in `n`{.Agda}, and `toLt`{.Agda} for its conversion into `m ≺₁ n`{.Agda}.
<!--zh-->
记 `Q`{.Agda} 为 `m`{.Agda} 属于 `n`{.Agda} 的小成员关系，`toLt`{.Agda} 为它到 `m ≺₁ n`{.Agda} 的转换。
<!--ja-->
`Q`{.Agda} で `m`{.Agda} の `n`{.Agda} への小さな帰属を、`toLt`{.Agda} でその `m ≺₁ n`{.Agda} への変換を表す。
<!--/-->

```agda
    Q : hProp ℓ
    Q = ⟪ α ⟫↪ m ∈ₛ ⟪ α ⟫↪ n
    toLt : ⟨ Q ⟩ → m ≺₁ n
    toLt = ∈∈ₛ {a = ⟪ α ⟫↪ m} {b = ⟪ α ⟫↪ n} .snd
```

<!--en-->
**Proof** Both statements are refutations. A refutation of the decision of `Q`{.Agda} is a contradiction by `irrefutableDec`{.Agda}, so it suffices to derive a contradiction in each of the two cases for `Q`{.Agda}. For the first statement, suppose the maximum is below `m`{.Agda}. If `Q`{.Agda} holds, the maximum is `n`{.Agda}, so `n`{.Agda} is below `m`{.Agda}; with `m`{.Agda} below `n`{.Agda} this puts `m`{.Agda} below itself by `trans₁`{.Agda}. If `Q`{.Agda} fails, the maximum is `m`{.Agda}, and `m`{.Agda} is below itself directly. Both contradict `irr₁`{.Agda}.
<!--zh-->
**证明** 两个陈述都是反驳。对 `Q`{.Agda} 的判定的反驳是矛盾，这是 `irrefutableDec`{.Agda}，所以只需在 `Q`{.Agda} 的两种情形下各推出矛盾。对第一个陈述，设最大者低于 `m`{.Agda}。若 `Q`{.Agda} 成立，最大者是 `n`{.Agda}，所以 `n`{.Agda} 低于 `m`{.Agda}；再加上 `m`{.Agda} 低于 `n`{.Agda}，由 `trans₁`{.Agda} 得 `m`{.Agda} 低于它自己。若 `Q`{.Agda} 不成立，最大者是 `m`{.Agda}，`m`{.Agda} 直接低于它自己。两者都与 `irr₁`{.Agda} 矛盾。
<!--ja-->
**証明** どちらの主張も反駁である。`Q`{.Agda} の判定の反駁は矛盾であり (`irrefutableDec`{.Agda})、したがって `Q`{.Agda} の二つの場合のそれぞれで矛盾を導けばよい。最初の主張について、最大が `m`{.Agda} より下にあるとする。`Q`{.Agda} が成り立てば最大は `n`{.Agda} なので `n`{.Agda} は `m`{.Agda} より下にあり、`m`{.Agda} が `n`{.Agda} より下にあることと合わせて、`trans₁`{.Agda} により `m`{.Agda} が自分自身より下になる。`Q`{.Agda} が成り立たなければ最大は `m`{.Agda} であり、`m`{.Agda} は直接に自分自身より下になる。どちらも `irr₁`{.Agda} に反する。
<!--/-->

```agda
    left : maxOrd m n ≺₁ m → ⊥₀
    left h = irrefutableDec Q (⊎-rec
      (λ q → irr₁ m (trans₁ m n m (toLt q) (subst (_≺₁ m) (max-lt m n (toLt q)) h)))
      (λ nq → irr₁ m (subst (_≺₁ m) (max-nlt m n (λ l → nq (∈∈ₛ {a = ⟪ α ⟫↪ m} {b = ⟪ α ⟫↪ n} .fst l))) h)))
```

<!--en-->
For the second statement, suppose the maximum is below `n`{.Agda}. If `Q`{.Agda} holds, the maximum is `n`{.Agda}, and `n`{.Agda} is below itself. If `Q`{.Agda} fails, the maximum is `m`{.Agda}, so `m`{.Agda} is below `n`{.Agda}, which makes `Q`{.Agda} hold and contradicts its failure.
<!--zh-->
对第二个陈述，设最大者低于 `n`{.Agda}。若 `Q`{.Agda} 成立，最大者是 `n`{.Agda}，`n`{.Agda} 低于它自己。若 `Q`{.Agda} 不成立，最大者是 `m`{.Agda}，所以 `m`{.Agda} 低于 `n`{.Agda}，这使 `Q`{.Agda} 成立，与它不成立矛盾。
<!--ja-->
二つ目の主張について、最大が `n`{.Agda} より下にあるとする。`Q`{.Agda} が成り立てば最大は `n`{.Agda} であり、`n`{.Agda} は自分自身より下になる。`Q`{.Agda} が成り立たなければ最大は `m`{.Agda} なので `m`{.Agda} は `n`{.Agda} より下にあり、これは `Q`{.Agda} を成り立たせて、その不成立に反する。
<!--/-->

```agda
    right : maxOrd m n ≺₁ n → ⊥₀
    right h = irrefutableDec Q (⊎-rec
      (λ q → irr₁ n (subst (_≺₁ n) (max-lt m n (toLt q)) h))
      (λ nq → nq (∈∈ₛ {a = ⟪ α ⟫↪ m} {b = ⟪ α ⟫↪ n} .fst
         (subst (_≺₁ n) (max-nlt m n (λ l → nq (∈∈ₛ {a = ⟪ α ⟫↪ m} {b = ⟪ α ⟫↪ n} .fst l))) h))))
```

<!--en-->
**Definition** (`Pair`{.Agda}) A pair of indices is an element of a type at level `ℓ`{.Agda}.
<!--zh-->
**定义** (`Pair`{.Agda}) 指标的有序对是等级 `ℓ`{.Agda} 的类型的元素。
<!--ja-->
**定義** (`Pair`{.Agda}) 添字の対は、レベル `ℓ`{.Agda} の型の要素である。
<!--/-->

```agda
  Pair : Type ℓ
  Pair = ⟪ α ⟫ × ⟪ α ⟫
```

<!--en-->
**Definition** (`_≺_`{.Agda}) The Gödel order compares the larger coordinate first, then the first coordinate, then the second: `(a , b)`{.Agda} is below `(c , d)`{.Agda} when the maximum of `a`{.Agda} and `b`{.Agda} is below that of `c`{.Agda} and `d`{.Agda}, or when the maxima are equal and either `a`{.Agda} is below `c`{.Agda}, or `a`{.Agda} equals `c`{.Agda} and `b`{.Agda} is below `d`{.Agda}.
<!--zh-->
**定义** (`_≺_`{.Agda}) Gödel 序先比较较大的坐标，再比较第一坐标，最后比较第二坐标：`(a , b)`{.Agda} 低于 `(c , d)`{.Agda}，当且仅当 `a`{.Agda} 与 `b`{.Agda} 的最大者低于 `c`{.Agda} 与 `d`{.Agda} 的最大者，或者两个最大者相等，并且或 `a`{.Agda} 低于 `c`{.Agda}，或 `a`{.Agda} 等于 `c`{.Agda} 而 `b`{.Agda} 低于 `d`{.Agda}。
<!--ja-->
**定義** (`_≺_`{.Agda}) Gödel 順序は、大きいほうの座標を先に、次に第一座標を、最後に第二座標を比べる。`(a , b)`{.Agda} が `(c , d)`{.Agda} より下にあるのは、`a`{.Agda} と `b`{.Agda} の最大が `c`{.Agda} と `d`{.Agda} の最大より下にあるとき、または二つの最大が等しく、`a`{.Agda} が `c`{.Agda} より下にあるか、`a`{.Agda} が `c`{.Agda} に等しく `b`{.Agda} が `d`{.Agda} より下にあるときである。
<!--/-->

```agda
  _≺_ : Pair → Pair → Type (ℓ-suc ℓ)
  (a , b) ≺ (c , d) =
    (maxOrd a b ≺₁ maxOrd c d)
      ⊎ ((maxOrd a b ≡ maxOrd c d) × ((a ≺₁ c) ⊎ ((a ≡ c) × (b ≺₁ d))))
```

<!--en-->
**Lemma** (`tri≺`{.Agda}) Any two pairs are comparable in the Gödel order, as a sheaf existential. The comparison runs through three nested trichotomies of indices, first of the maxima, then of the first coordinates, then of the second coordinates. The goal `∥ T ∥♯[ ℓ ]`{.Agda} is a sheaf existential, so `bind♯`{.Agda} opens each trichotomy and continues in the next case function.
<!--zh-->
**引理** (`tri≺`{.Agda}) 任意两个有序对在 Gödel 序下都可比较，结论是层化存在量化。比较经过三层嵌套的指标三分律：先是最大者，再是第一坐标，最后是第二坐标。目标 `∥ T ∥♯[ ℓ ]`{.Agda} 是层化存在量化，所以 `bind♯`{.Agda} 打开每一个三分律，并在下一个情形函数中继续。
<!--ja-->
**補題** (`tri≺`{.Agda}) 任意の二つの対は Gödel 順序で比較可能であり、結論は層化存在量化である。比較は添字の三分律を三重に入れ子にして進む。最初は最大、次に第一座標、最後に第二座標である。目標 `∥ T ∥♯[ ℓ ]`{.Agda} は層化存在量化なので、`bind♯`{.Agda} が各三分律を開いて次の場合の関数へ続ける。
<!--/-->

```agda
  tri≺ : (p q : Pair) → ∥ Tri (p ≺ q) (p ≡ q) (q ≺ p) ∥♯[ ℓ ]
  tri≺ (a , b) (c , d) = bind♯ (tri₁ (maxOrd a b) (maxOrd c d)) M-case
    where
```

<!--en-->
We abbreviate the three-way comparison of the two pairs by `T`{.Agda}.
<!--zh-->
我们把两个有序对的三向比较缩写为 `T`{.Agda}。
<!--ja-->
二つの対の三方向の比較を `T`{.Agda} と略記する。
<!--/-->

```agda
    T : Type (ℓ-suc ℓ)
    T = Tri ((a , b) ≺ (c , d)) ((a , b) ≡ (c , d)) ((c , d) ≺ (a , b))
```

<!--en-->
The innermost case function `Y-case`{.Agda} has the maxima and first coordinates equal and compares the second coordinates. If the second coordinate is smaller, the pair is below, and symmetrically if it is larger. If the second coordinates are equal, so are the pairs.
<!--zh-->
最内层的情形函数 `Y-case`{.Agda} 中最大者与第一坐标都相等，比较第二坐标。若第二坐标更小，则该有序对更低，更大则对称。若第二坐标相等，则两个有序对相等。
<!--ja-->
最も内側の場合の関数 `Y-case`{.Agda} では、最大と第一座標が等しく、第二座標を比べる。第二座標が小さければ対は下にあり、大きければ対称である。第二座標が等しければ、対も等しい。
<!--/-->

```agda
    Y-case : (e : maxOrd a b ≡ maxOrd c d) (f : a ≡ c)
           → Tri (b ≺₁ d) (b ≡ d) (d ≺₁ b) → T
    Y-case e f (lt h) = lt (inr (e , inr (f , h)))
    Y-case e f (gt h) = gt (inr (sym e , inr (sym f , h)))
    Y-case e f (eq g) = eq (λ i → f i , g i)
```

<!--en-->
The function `X-case`{.Agda} has equal maxima and compares the first coordinates. A strict comparison decides the pairs. If the first coordinates are equal, we continue with the second coordinates.
<!--zh-->
函数 `X-case`{.Agda} 中最大者相等，比较第一坐标。严格的比较就决定了两个有序对；若第一坐标相等，则继续比较第二坐标。
<!--ja-->
関数 `X-case`{.Agda} では最大が等しく、第一座標を比べる。狭義の比較が対を決める。第一座標が等しければ、第二座標へ進む。
<!--/-->

```agda
    X-case : (e : maxOrd a b ≡ maxOrd c d) → Tri (a ≺₁ c) (a ≡ c) (c ≺₁ a) → ∥ T ∥♯[ ℓ ]
    X-case e (lt h) = ∣ lt (inr (e , inl h)) ∣♯
    X-case e (gt h) = ∣ gt (inr (sym e , inl h)) ∣♯
    X-case e (eq f) = map♯ (Y-case e f) (tri₁ b d)
```

<!--en-->
The function `M-case`{.Agda} compares the maxima. A strict comparison decides the pairs, and equal maxima lead to `X-case`{.Agda}.
<!--zh-->
函数 `M-case`{.Agda} 比较最大者。严格的比较决定两个有序对，最大者相等则转到 `X-case`{.Agda}。
<!--ja-->
関数 `M-case`{.Agda} は最大を比べる。狭義の比較が対を決め、最大が等しければ `X-case`{.Agda} へ進む。
<!--/-->

```agda
    M-case : Tri (maxOrd a b ≺₁ maxOrd c d) (maxOrd a b ≡ maxOrd c d) (maxOrd c d ≺₁ maxOrd a b)
           → ∥ T ∥♯[ ℓ ]
    M-case (lt h) = ∣ lt (inl h) ∣♯
    M-case (gt h) = ∣ gt (inl h) ∣♯
    M-case (eq e) = bind♯ (tri₁ a c) (X-case e)
```

<!--en-->
**Lemma** (`trans≺`{.Agda}) The Gödel order is transitive. We prove the transitivity of the three stages from the inside out: second coordinates, then first coordinates, then maxima.
<!--zh-->
**引理** (`trans≺`{.Agda}) Gödel 序是传递的。我们由内向外证明三个阶段的传递性：先是第二坐标，再是第一坐标，最后是最大者。
<!--ja-->
**補題** (`trans≺`{.Agda}) Gödel 順序は推移的である。三つの段階の推移性を内側から外側へ、第二座標、第一座標、最大の順に証明する。
<!--/-->

```agda
  trans≺ : (p q r : Pair) → p ≺ q → q ≺ r → p ≺ r
  trans≺ (a , b) (c , d) (e , f) = goM
    where
```

<!--en-->
For three pairs, let `M₁`{.Agda}, `M₂`{.Agda} and `M₃`{.Agda} be their maxima.
<!--zh-->
对三个有序对，设 `M₁`{.Agda}、`M₂`{.Agda}、`M₃`{.Agda} 是它们的最大者。
<!--ja-->
三つの対について、それらの最大を `M₁`{.Agda}、`M₂`{.Agda}、`M₃`{.Agda} とする。
<!--/-->

```agda
    M₁ M₂ M₃ : ⟪ α ⟫
    M₁ = maxOrd a b
    M₂ = maxOrd c d
    M₃ = maxOrd e f
```

<!--en-->
For the second coordinates, transitivity is that of `_≺₁_`{.Agda}.
<!--zh-->
对第二坐标，传递性就是 `_≺₁_`{.Agda} 的传递性。
<!--ja-->
第二座標については、推移性は `_≺₁_`{.Agda} の推移性である。
<!--/-->

```agda
    goY : (b ≺₁ d) → (d ≺₁ f) → (b ≺₁ f)
    goY = trans₁ b d f
```

<!--en-->
For the first coordinates, `goX`{.Agda} takes the two comparisons, each of which is a strict comparison of first coordinates or an equality of first coordinates with a comparison of the second.
<!--zh-->
对第一坐标，`goX`{.Agda} 接收两个比较，每个比较或者是第一坐标的严格比较，或者是第一坐标相等并带着第二坐标的比较。
<!--ja-->
第一座標については、`goX`{.Agda} は二つの比較を受け取る。各比較は、第一座標の狭義比較か、第一座標の等式に第二座標の比較が伴うものである。
<!--/-->

```agda
    goX : ((a ≺₁ c) ⊎ ((a ≡ c) × (b ≺₁ d)))
        → ((c ≺₁ e) ⊎ ((c ≡ e) × (d ≺₁ f)))
        → ((a ≺₁ e) ⊎ ((a ≡ e) × (b ≺₁ f)))
```

<!--en-->
If both comparisons are strict, `trans₁`{.Agda} composes them. If one is strict and the other an equality, we transport the strict one along the equation. If both are equalities, the first coordinates are equal and the second coordinates compose by `goY`{.Agda}.
<!--zh-->
若两个比较都是严格的，由 `trans₁`{.Agda} 复合它们。若一个严格而另一个是相等，就沿等式传输那个严格的比较。若两个都是相等，则第一坐标相等，第二坐标由 `goY`{.Agda} 复合。
<!--ja-->
二つの比較がどちらも狭義なら、`trans₁`{.Agda} がそれらを合成する。一方が狭義で他方が等式なら、狭義のほうを等式に沿って輸送する。どちらも等式なら、第一座標は等しく、第二座標は `goY`{.Agda} で合成される。
<!--/-->

```agda
    goX (inl h) (inl h') = inl (trans₁ a c e h h')
    goX (inl h) (inr (e₂ , _)) = inl (subst (λ w → a ≺₁ w) e₂ h)
    goX (inr (e₁ , _)) (inl h') = inl (subst (λ w → w ≺₁ e) (sym e₁) h')
    goX (inr (e₁ , s₁)) (inr (e₂ , s₂)) = inr (e₁ ∙ e₂ , goY s₁ s₂)
```

<!--en-->
The maxima are treated in the same way, with `goX`{.Agda} in place of `goY`{.Agda}. The function `goM`{.Agda} takes the two comparisons of the pairs.
<!--zh-->
最大者以同样的方式处理，只是用 `goX`{.Agda} 取代 `goY`{.Agda}。函数 `goM`{.Agda} 接收两个有序对的比较。
<!--ja-->
最大も同じように扱い、`goY`{.Agda} の代わりに `goX`{.Agda} を使う。関数 `goM`{.Agda} は対の二つの比較を受け取る。
<!--/-->

```agda
    goM : ((M₁ ≺₁ M₂) ⊎ ((M₁ ≡ M₂) × ((a ≺₁ c) ⊎ ((a ≡ c) × (b ≺₁ d)))))
        → ((M₂ ≺₁ M₃) ⊎ ((M₂ ≡ M₃) × ((c ≺₁ e) ⊎ ((c ≡ e) × (d ≺₁ f)))))
        → ((M₁ ≺₁ M₃) ⊎ ((M₁ ≡ M₃) × ((a ≺₁ e) ⊎ ((a ≡ e) × (b ≺₁ f)))))
```

<!--en-->
Two strict comparisons of the maxima compose by `trans₁`{.Agda}. A strict comparison and an equality of maxima combine by transport. Two equalities of maxima leave the comparison of the first and second coordinates, which `goX`{.Agda} composes.
<!--zh-->
最大者的两个严格比较由 `trans₁`{.Agda} 复合。一个严格比较与一个最大者相等的情形，通过传输结合。两个最大者相等的情形，剩下第一、第二坐标的比较，由 `goX`{.Agda} 复合。
<!--ja-->
最大の二つの狭義比較は `trans₁`{.Agda} で合成される。狭義比較と最大の等式は、輸送で組み合わされる。最大の等式が二つなら、第一座標と第二座標の比較が残り、それを `goX`{.Agda} が合成する。
<!--/-->

```agda
    goM (inl h) (inl h') = inl (trans₁ M₁ M₂ M₃ h h')
    goM (inl h) (inr (e₂ , _)) = inl (subst (λ w → M₁ ≺₁ w) e₂ h)
    goM (inr (e₁ , _)) (inl h') = inl (subst (λ w → w ≺₁ M₃) (sym e₁) h')
    goM (inr (e₁ , s₁)) (inr (e₂ , s₂)) = inr (e₁ ∙ e₂ , goX s₁ s₂)
```

<!--en-->
The well-foundedness of the Gödel order is obtained by an embedding into lexicographic products. The function `f`{.Agda} sends a pair `(a , b)`{.Agda} to the triple of its maximum and its two coordinates.
<!--zh-->
Gödel 序的良基性通过嵌入字典序乘积得到。函数 `f`{.Agda} 把有序对 `(a , b)`{.Agda} 送到由它的最大者及两个坐标组成的三元组。
<!--ja-->
Gödel 順序の整礎性は、辞書式の積への埋め込みによって得られる。関数 `f`{.Agda} は対 `(a , b)`{.Agda} を、その最大と二つの座標の三つ組へ送る。
<!--/-->

```agda
  f : Pair → ⟪ α ⟫ × (⟪ α ⟫ × ⟪ α ⟫)
  f (a , b) = maxOrd a b , (a , b)
```

<!--en-->
The lexicographic product of the order on indices with itself orders pairs of indices, and it is well founded by `prodWF`{.Agda}.
<!--zh-->
指标上的序与它自身的字典序乘积给出指标有序对上的序，由 `prodWF`{.Agda} 它是良基的。
<!--ja-->
添字の上の順序とそれ自身の辞書式の積は添字の対を順序づけ、`prodWF`{.Agda} によりそれは整礎である。
<!--/-->

```agda
  private module Lex² = Lexicographic ordSWO (isSet⟪⟫ α) (isSheaf⟪⟫ α) _≺₁_ wf₁

  _≺²_ : (⟪ α ⟫ × ⟪ α ⟫) → (⟪ α ⟫ × ⟪ α ⟫) → Type (ℓ-suc ℓ)
  _≺²_ = Lex²._≺×_

  wf² : Sheafified.WellFounded♯ _≺²_ ℓ
  wf² = Lex².prodWF
```

<!--en-->
Taking the product of the order on indices with this order once more orders triples, and again `prodWF`{.Agda} gives well-foundedness.
<!--zh-->
再让指标上的序与这个序取一次乘积，就给出三元组上的序，`prodWF`{.Agda} 同样给出良基性。
<!--ja-->
添字の上の順序とこの順序の積をもう一度とると三つ組が順序づけられ、再び `prodWF`{.Agda} が整礎性を与える。
<!--/-->

```agda
  private module Lex³ = Lexicographic ordSWO (isSet⟪⟫ α) (isSheaf⟪⟫ α) _≺²_ wf²

  _≺³_ : (⟪ α ⟫ × (⟪ α ⟫ × ⟪ α ⟫)) → (⟪ α ⟫ × (⟪ α ⟫ × ⟪ α ⟫)) → Type (ℓ-suc ℓ)
  _≺³_ = Lex³._≺×_

  wf³ : Sheafified.WellFounded♯ _≺³_ ℓ
  wf³ = Lex³.prodWF
```

<!--en-->
**Lemma** (`¬<₁`{.Agda}) Equal indices are not related by `_≺₁_`{.Agda}, by `irr₁`{.Agda}. The embedding below uses this to turn equality of coordinates into the refutations that the product order asks for.
<!--zh-->
**引理** (`¬<₁`{.Agda}) 相等的指标不满足 `_≺₁_`{.Agda}，这是 `irr₁`{.Agda}。下面的嵌入用它把坐标的相等变成乘积序所要求的反驳。
<!--ja-->
**補題** (`¬<₁`{.Agda}) 等しい添字は `_≺₁_`{.Agda} で関係しない。これは `irr₁`{.Agda} による。下の埋め込みは、これを使って座標の等式を、積の順序が要求する反駁に変える。
<!--/-->

```agda
  ¬<₁ : (m : ⟪ α ⟫) {n : ⟪ α ⟫} → m ≡ n → (m ≺₁ n → ⊥₀)
  ¬<₁ m {n} q h = irr₁ m (subst (λ w → m ≺₁ w) (sym q) h)
```

<!--en-->
**Lemma** (`subrel`{.Agda}) The embedding `f`{.Agda} sends the Gödel order into the order `_≺³_`{.Agda}. If the maxima are strictly ordered, so are the triples. If the maxima are equal, the first coordinates of the triples are not strictly ordered, by `¬<₁`{.Agda}, and the comparison continues in the pairs.
<!--zh-->
**引理** (`subrel`{.Agda}) 嵌入 `f`{.Agda} 把 Gödel 序送入序 `_≺³_`{.Agda}。若最大者严格有序，三元组也严格有序。若最大者相等，由 `¬<₁`{.Agda}，三元组的第一坐标并非严格有序，比较继续在有序对中进行。
<!--ja-->
**補題** (`subrel`{.Agda}) 埋め込み `f`{.Agda} は Gödel 順序を順序 `_≺³_`{.Agda} へ送る。最大が狭義に順序づけられていれば、三つ組もそうである。最大が等しければ、`¬<₁`{.Agda} により三つ組の第一座標は狭義に順序づけられず、比較は対の中で続く。
<!--/-->

```agda
  subrel : {p q : Pair} → p ≺ q → f p ≺³ f q
  subrel {a , b} {c , d} (inl h) = inl h
  subrel {a , b} {c , d} (inr (e , inl h)) =
    inr (¬<₁ (maxOrd a b) e , ¬<₁ (maxOrd c d) (sym e) , inl h)
```

<!--en-->
If the maxima and the first coordinates are equal, the refutations are needed at both levels, and the second coordinates are compared.
<!--zh-->
若最大者与第一坐标都相等，两个层次上都需要反驳，并比较第二坐标。
<!--ja-->
最大と第一座標が等しければ、両方の段階で反駁が必要であり、第二座標を比べる。
<!--/-->

```agda
  subrel {a , b} {c , d} (inr (e , inr (f , h))) =
    inr (¬<₁ (maxOrd a b) e , ¬<₁ (maxOrd c d) (sym e)
       , inr (¬<₁ a f , ¬<₁ c (sym f) , h))
```

<!--en-->
The module `W≺`{.Agda} collects the sheafified accessibility of the Gödel order.
<!--zh-->
模块 `W≺`{.Agda} 汇集 Gödel 序的层化可及性。
<!--ja-->
モジュール `W≺`{.Agda} は、Gödel 順序の層化された到達可能性を集める。
<!--/-->

```agda
  private module W≺ = Sheafified _≺_ ℓ
```

<!--en-->
**Theorem** (`wf≺`{.Agda}) The Gödel order is well founded. We pull back the accessibility of `_≺³_`{.Agda} along the embedding: induct on the triple `t`{.Agda} along `wf³`{.Agda}, proving that every pair with image `t`{.Agda} is accessible.
<!--zh-->
**定理** (`wf≺`{.Agda}) Gödel 序是良基的。我们沿嵌入把 `_≺³_`{.Agda} 的可及性拉回来：沿 `wf³`{.Agda} 对三元组 `t`{.Agda} 归纳，证明像为 `t`{.Agda} 的每个有序对都是可及的。
<!--ja-->
**定理** (`wf≺`{.Agda}) Gödel 順序は整礎である。埋め込みに沿って `_≺³_`{.Agda} の到達可能性を引き戻す。三つ組 `t`{.Agda} について `wf³`{.Agda} に沿って帰納し、像が `t`{.Agda} であるどの対も到達可能であることを証明する。
<!--/-->

```agda
  wf≺ : W≺.WellFounded♯
  wf≺ p = Sheafified.induction _≺³_ ℓ wf³ Z nZ step (f p) p refl
    where
```

<!--en-->
The statement `Z t`{.Agda} is a null proposition, as before (`nZ`{.Agda}).
<!--zh-->
陈述 `Z t`{.Agda} 同前是零化命题 (`nZ`{.Agda})。
<!--ja-->
主張 `Z t`{.Agda} は先と同様に零化命題 (`nZ`{.Agda}) である。
<!--/-->

```agda
    Z : ⟪ α ⟫ × (⟪ α ⟫ × ⟪ α ⟫) → hProp _
    Z t = ((q : Pair) → f q ≡ t → W≺.Acc♯ q) , isPropΠ λ _ → isPropΠ λ _ → W≺.isPropAcc♯
    nZ : (t : ⟪ α ⟫ × (⟪ α ⟫ × ⟪ α ⟫)) → _
    nZ t P d g q e = W≺.nullAcc♯ q P d λ p → g p q e
```

<!--en-->
In the induction step, let `q`{.Agda} have image `t`{.Agda}. A pair `q'`{.Agda} below `q`{.Agda} has an image below that of `q`{.Agda} by `subrel`{.Agda}, so the induction hypothesis gives its accessibility, and `W≺.acc`{.Agda} concludes.
<!--zh-->
在归纳步中，设 `q`{.Agda} 的像为 `t`{.Agda}。低于 `q`{.Agda} 的有序对 `q'`{.Agda}，由 `subrel`{.Agda} 其像低于 `q`{.Agda} 的像，所以归纳假设给出它的可及性，再由 `W≺.acc`{.Agda} 得出结论。
<!--ja-->
帰納段階では、`q`{.Agda} の像が `t`{.Agda} であるとする。`q`{.Agda} より下の対 `q'`{.Agda} の像は、`subrel`{.Agda} により `q`{.Agda} の像より下にあるので、帰納法の仮定がその到達可能性を与え、`W≺.acc`{.Agda} が結論を出す。
<!--/-->

```agda
    step : (t : ⟪ α ⟫ × (⟪ α ⟫ × ⟪ α ⟫)) → ((s : _) → s ≺³ t → ⟨ Z s ⟩) → ⟨ Z t ⟩
    step t ih q e = W≺.acc λ q' r → ih (f q') (subst (f q' ≺³_) e (subrel {q'} {q} r)) q' refl
```

</div>
</details>

<!--en-->
The definitions of the submodule are exported, so that later chapters use the order `ordSWO`{.Agda} of an ordinal and the Gödel order with its well-foundedness `wf≺`{.Agda} directly.
<!--zh-->
子模块的定义被导出，后面的章节可以直接使用序数的序 `ordSWO`{.Agda} 以及 Gödel 序及其良基性 `wf≺`{.Agda}。
<!--ja-->
部分モジュールの定義は再エクスポートされ、後の章は順序数の順序 `ordSWO`{.Agda} と Gödel 順序およびその整礎性 `wf≺`{.Agda} を直接使える。
<!--/-->

```agda
open OnOrdinal public
```

<!--en-->
## Finite indices

The counting arguments that come later compare a set with the squares of finite [numerals]{.term-ref #numeral}. For this the members of the [numeral]{.term-ref #numeral} `# n`{.Agda} must be identified with the finite type `Fin n`{.Agda}. The module `FiniteBase`{.Agda} does that, packages a pair of elements of `Fin n`{.Agda} into a single element of `Fin (n · n)`{.Agda}, and proves a pigeonhole principle for types that contain images of finite types of every size.
<!--zh-->
## 有穷指标

后面的计数论证把一个集合与有穷[数码]{.term-ref #numeral}的平方作比较。为此必须把[数码]{.term-ref #numeral} `# n`{.Agda} 的元素与有穷类型 `Fin n`{.Agda} 等同起来。模块 `FiniteBase`{.Agda} 做这件事，把 `Fin n`{.Agda} 的一对元素打包成 `Fin (n · n)`{.Agda} 的单个元素，并对包含任意大小有穷类型的像的类型证明一个鸽笼原理。
<!--ja-->
## 有限の添字

後の数え上げの議論は、集合を有限の[数項]{.term-ref #numeral}の平方と比べる。そのためには、[数項]{.term-ref #numeral} `# n`{.Agda} の成員を有限型 `Fin n`{.Agda} と同一視しなければならない。モジュール `FiniteBase`{.Agda} はそれを行い、`Fin n`{.Agda} の要素の対を `Fin (n · n)`{.Agda} の一つの要素にまとめ、あらゆる大きさの有限型の像を含む型に対する鳩の巣原理を証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module FiniteBase where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`ω-mem→numeral`{.Agda}) A member of `ω`{.Agda} is merely a [numeral]{.term-ref #numeral}. This is the elimination `ω→`{.Agda} of `ω`{.Agda}.
<!--zh-->
**引理** (`ω-mem→numeral`{.Agda}) `ω`{.Agda} 的元素仅仅是一个[数码]{.term-ref #numeral}。这是 `ω`{.Agda} 的消去 `ω→`{.Agda}。
<!--ja-->
**補題** (`ω-mem→numeral`{.Agda}) `ω`{.Agda} の成員は単に[数項]{.term-ref #numeral}である。これは `ω`{.Agda} の除去 `ω→`{.Agda} である。
<!--/-->

```agda
  ω-mem→numeral : (β : S) → β ∈ᵗ ω → ∥ Σ[ n ∶ ℕ ] (β ≡ # n) ∥♯[ ℓ ]
  ω-mem→numeral β = ω→
```

<!--en-->
**Construction** (`fromFin`{.Agda}) The [numeral]{.term-ref #numeral} `# n`{.Agda} has the members `# k`{.Agda} for `k < n`{.Agda}, by `#mono`{.Agda}. The membership of `# k`{.Agda} in `# n`{.Agda} gives an index of the presentation `⟪ # n ⟫`{.Agda} without any truncation (`∈-asFiber`{.Agda}). So an element of `Fin n`{.Agda} determines an index.
<!--zh-->
**构造** (`fromFin`{.Agda}) [数码]{.term-ref #numeral} `# n`{.Agda} 有成员 `# k`{.Agda} (`k < n`{.Agda})，这是 `#mono`{.Agda}。`# k`{.Agda} 属于 `# n`{.Agda} 的成员关系给出呈现 `⟪ # n ⟫`{.Agda} 的一个指标，而不需要任何截断 (`∈-asFiber`{.Agda})。于是 `Fin n`{.Agda} 的每个元素都决定一个指标。
<!--ja-->
**構成** (`fromFin`{.Agda}) [数項]{.term-ref #numeral} `# n`{.Agda} は `k < n`{.Agda} となる `# k`{.Agda} を成員にもつ (`#mono`{.Agda})。`# k`{.Agda} が `# n`{.Agda} に属することから、切り詰めなしに提示 `⟪ # n ⟫`{.Agda} の添字が得られる (`∈-asFiber`{.Agda})。こうして `Fin n`{.Agda} の各要素が添字を一つ決める。
<!--/-->

```agda
  fromFin : (n : ℕ) → FB.Fin n → ⟪ # n ⟫
  fromFin n (k , k<n) = ∈-asFiber (#mono k n k<n) .fst
```

<!--en-->
**Lemma** (`fromFin-spec`{.Agda}) The index `fromFin n i`{.Agda} names the [numeral]{.term-ref #numeral} `# k`{.Agda}, where `k`{.Agda} is the number of `i`{.Agda}. This is the second component of `∈-asFiber`{.Agda}.
<!--zh-->
**引理** (`fromFin-spec`{.Agda}) 指标 `fromFin n i`{.Agda} 命名[数码]{.term-ref #numeral} `# k`{.Agda}，其中 `k`{.Agda} 是 `i`{.Agda} 的数。这是 `∈-asFiber`{.Agda} 的第二个分量。
<!--ja-->
**補題** (`fromFin-spec`{.Agda}) 添字 `fromFin n i`{.Agda} は[数項]{.term-ref #numeral} `# k`{.Agda} を名指す。ここで `k`{.Agda} は `i`{.Agda} の数である。これは `∈-asFiber`{.Agda} の第二成分である。
<!--/-->

```agda
  fromFin-spec : (n : ℕ) (i : FB.Fin n) → ⟪ # n ⟫↪ (fromFin n i) ≡ # (i .fst)
  fromFin-spec n (k , k<n) = ∈-asFiber (#mono k n k<n) .snd
```

<!--en-->
**Lemma** (`fromFin-inj`{.Agda}) The map is injective. Equal indices name equal [numerals]{.term-ref #numeral}, so by the injectivity of [numerals]{.term-ref #numeral} `#-inj′`{.Agda} the numbers are equal. Two elements of `Fin n`{.Agda} with equal numbers are equal, since [_≤_](Cubical.Data.Nat.Order.html#_≤_){.Agda} is a proposition (`Σ≡Prop`{.Agda} and `isProp≤`{.Agda}).
<!--zh-->
**引理** (`fromFin-inj`{.Agda}) 这个映射是单射。相等的指标命名相等的[数码]{.term-ref #numeral}，所以由[数码]{.term-ref #numeral}的单射性 `#-inj′`{.Agda}，两个数相等。`Fin n`{.Agda} 的两个元素，数相等则相等，因为 [_≤_](Cubical.Data.Nat.Order.html#_≤_){.Agda} 是命题 (`Σ≡Prop`{.Agda} 与 `isProp≤`{.Agda})。
<!--ja-->
**補題** (`fromFin-inj`{.Agda}) この写像は単射である。等しい添字は等しい[数項]{.term-ref #numeral}を名指すので、[数項]{.term-ref #numeral}の単射性 `#-inj′`{.Agda} により数が等しい。[_≤_](Cubical.Data.Nat.Order.html#_≤_){.Agda} は命題なので、数が等しい `Fin n`{.Agda} の二つの要素は等しい (`Σ≡Prop`{.Agda} と `isProp≤`{.Agda})。
<!--/-->

```agda
  fromFin-inj : (n : ℕ) (i₁ i₂ : FB.Fin n) → fromFin n i₁ ≡ fromFin n i₂ → i₁ ≡ i₂
  fromFin-inj n i₁ i₂ e = Σ≡Prop (λ _ → isProp≤)
    (#-inj′ (sym (fromFin-spec n i₁) ∙ cong (⟪ # n ⟫↪) e ∙ fromFin-spec n i₂))
```

<!--en-->
**Lemma** (`fromFin-onto`{.Agda}) Every index is merely in the image. The element named by an index belongs to `# n`{.Agda}, and `∈#-elim`{.Agda} says that it is merely `# k`{.Agda} for some `k < n`{.Agda}. The goal is a sheaf existential, so `map♯`{.Agda} applies the function `hit`{.Agda} below.
<!--zh-->
**引理** (`fromFin-onto`{.Agda}) 每个指标都仅仅在像中。指标所命名的元素属于 `# n`{.Agda}，由 `∈#-elim`{.Agda}，它仅仅是某个 `k < n`{.Agda} 的 `# k`{.Agda}。目标是层化存在量化，所以 `map♯`{.Agda} 应用下面的函数 `hit`{.Agda}。
<!--ja-->
**補題** (`fromFin-onto`{.Agda}) どの添字も単に像に入る。添字が名指す要素は `# n`{.Agda} に属し、`∈#-elim`{.Agda} により、それはある `k < n`{.Agda} について単に `# k`{.Agda} である。目標は層化存在量化なので、`map♯`{.Agda} が下の関数 `hit`{.Agda} を適用する。
<!--/-->

```agda
  fromFin-onto : (n : ℕ) (m : ⟪ # n ⟫) → ∥ Σ[ i ∶ FB.Fin n ] (fromFin n i ≡ m) ∥♯[ ℓ ]
  fromFin-onto n m = map♯ hit (∈#-elim n (⟪ # n ⟫↪ m) (member (# n) m))
    where
```

<!--en-->
Given such a `k`{.Agda}, the index named by `fromFin n`{.Agda} at `k`{.Agda} and the original index name the same [numeral]{.term-ref #numeral}, so they are equal by the injectivity `↪-inj`{.Agda} of the naming function.
<!--zh-->
给定这样的 `k`{.Agda}，`fromFin n`{.Agda} 在 `k`{.Agda} 处的指标与原来的指标命名同一个[数码]{.term-ref #numeral}，所以由命名函数的单射性 `↪-inj`{.Agda} 它们相等。
<!--ja-->
そのような `k`{.Agda} が与えられたとき、`fromFin n`{.Agda} の `k`{.Agda} における添字と元の添字は同じ[数項]{.term-ref #numeral}を名指すので、名指しの関数の単射性 `↪-inj`{.Agda} により等しい。
<!--/-->

```agda
    hit : Σ[ k ∶ ℕ ] ((k < n) × (⟪ # n ⟫↪ m ≡ # k)) → Σ[ i ∶ FB.Fin n ] (fromFin n i ≡ m)
    hit t = (t .fst , t .snd .fst)
          , ↪-inj {v = # n} (fromFin-spec n (t .fst , t .snd .fst) ∙ sym (t .snd .snd))
```

<!--en-->
**Construction** (`factor`{.Agda}) A pair of elements of `Fin n`{.Agda} is one element of `Fin (n · n)`{.Agda}, by the equivalence `factorEquiv`{.Agda} of the library.
<!--zh-->
**构造** (`factor`{.Agda}) `Fin n`{.Agda} 的一对元素就是 `Fin (n · n)`{.Agda} 的一个元素，这是库中的等价 `factorEquiv`{.Agda}。
<!--ja-->
**構成** (`factor`{.Agda}) `Fin n`{.Agda} の要素の対は `Fin (n · n)`{.Agda} の一つの要素であり、ライブラリの同値 `factorEquiv`{.Agda} による。
<!--/-->

```agda
  factor : (n : ℕ) → FB.Fin n × FB.Fin n → FB.Fin (n · n)
  factor n = equivFun (factorEquiv {n = n} {m = n})
```

<!--en-->
**Lemma** (`factor-inj`{.Agda}) The map `factor`{.Agda} is injective. If `factor n x`{.Agda} equals `factor n y`{.Agda}, the round-trip law `retEq`{.Agda} of the equivalence returns `x`{.Agda} and `y`{.Agda} from their images, and the path composes through the equation of the images.
<!--zh-->
**引理** (`factor-inj`{.Agda}) 映射 `factor`{.Agda} 是单射。若 `factor n x`{.Agda} 等于 `factor n y`{.Agda}，则等价的[往返律]{.term-ref #round-trip-law} `retEq`{.Agda} 从它们的像得回 `x`{.Agda} 与 `y`{.Agda}，路径经由像的等式复合。
<!--ja-->
**補題** (`factor-inj`{.Agda}) 写像 `factor`{.Agda} は単射である。`factor n x`{.Agda} が `factor n y`{.Agda} に等しければ、同値の[往復則]{.term-ref #round-trip-law} `retEq`{.Agda} が像から `x`{.Agda} と `y`{.Agda} を取り戻し、パスは像の等式を経由して合成される。
<!--/-->

```agda
  factor-inj : (n : ℕ) (x y : FB.Fin n × FB.Fin n) → factor n x ≡ factor n y → x ≡ y
  factor-inj n x y e =
    sym (retEq (factorEquiv {n = n} {m = n}) x)
      ∙ cong (invEq (factorEquiv {n = n} {m = n})) e
      ∙ retEq (factorEquiv {n = n} {m = n}) y
```

<!--en-->
**Lemma** (`no-inj-Fin`{.Agda}) No function from `Fin (suc n)`{.Agda} to `Fin n`{.Agda} is injective. This is the pigeonhole principle. The proof applies an injective `f`{.Agda} to the two arguments that the library theorem `pigeonhole`{.Agda} provides.
<!--zh-->
**引理** (`no-inj-Fin`{.Agda}) 从 `Fin (suc n)`{.Agda} 到 `Fin n`{.Agda} 的函数都不是单射。这就是鸽笼原理。证明把单射 `f`{.Agda} 应用于库中的定理 `pigeonhole`{.Agda} 所提供的两个自变元。
<!--ja-->
**補題** (`no-inj-Fin`{.Agda}) `Fin (suc n)`{.Agda} から `Fin n`{.Agda} への関数は単射でない。これが鳩の巣原理である。証明は、単射な `f`{.Agda} を、ライブラリの定理 `pigeonhole`{.Agda} が与える二つの引数に適用する。
<!--/-->

```agda
  no-inj-Fin : (n : ℕ) → (f : FB.Fin (suc n) → FB.Fin n)
             → ((x y : FB.Fin (suc n)) → f x ≡ f y → x ≡ y) → ⊥₀
  no-inj-Fin n f finj = i#j (finj i j feq)
    where
```

<!--en-->
Applied to `f`{.Agda}, the theorem `pigeonhole`{.Agda} returns two arguments `i`{.Agda} and `j`{.Agda}, and a proof `prf`{.Agda} that they are different and have the same value.
<!--zh-->
把定理 `pigeonhole`{.Agda} 应用于 `f`{.Agda}，得到两个自变元 `i`{.Agda} 与 `j`{.Agda}，以及证明 `prf`{.Agda}：它们不同，而值相同。
<!--ja-->
定理 `pigeonhole`{.Agda} を `f`{.Agda} に適用すると、二つの引数 `i`{.Agda} と `j`{.Agda}、そしてそれらが異なり同じ値をとるという証明 `prf`{.Agda} が得られる。
<!--/-->

```agda
    i = (pigeonhole (≤-refl {m = suc n}) f) .fst
    j = ((pigeonhole (≤-refl {m = suc n}) f) .snd) .fst
    prf = ((pigeonhole (≤-refl {m = suc n}) f) .snd) .snd
    i#j = prf .fst
```

<!--en-->
The equality of the two values is the second component of `prf`{.Agda}. If `f`{.Agda} were injective, it would make `i`{.Agda} and `j`{.Agda} equal, contradicting their difference.
<!--zh-->
两个值相等是 `prf`{.Agda} 的第二个分量。若 `f`{.Agda} 是单射，它就会使 `i`{.Agda} 与 `j`{.Agda} 相等，与它们不同矛盾。
<!--ja-->
二つの値が等しいことは `prf`{.Agda} の第二成分である。`f`{.Agda} が単射なら、それは `i`{.Agda} と `j`{.Agda} を等しくし、それらが異なることに反する。
<!--/-->

```agda
    feq : f i ≡ f j
    feq = prf .snd
```

<!--en-->
**Lemma** (`finChoice`{.Agda}) If every `k < N`{.Agda} has a merely inhabited type `B k p`{.Agda}, then merely there is a function that chooses an element of `B k p`{.Agda} for all `k < N`{.Agda} at once. No choice principle is assumed. The sheaf existential can be opened, one bound at a time, because the claim is again a sheaf existential. The proof is by induction on `N`{.Agda}. For `N`{.Agda} equal to zero there is nothing to choose, since no `k`{.Agda} is below zero.
<!--zh-->
**引理** (`finChoice`{.Agda}) 若每个 `k < N`{.Agda} 的类型 `B k p`{.Agda} 都仅仅有居民，则仅仅存在一个函数，对所有 `k < N`{.Agda} 同时选取 `B k p`{.Agda} 的一个元素。这里没有假设任何选择原理。层化存在量化可以一个界一个界地打开，因为结论仍是层化存在量化。证明对 `N`{.Agda} 归纳。`N`{.Agda} 为零时无需选取，因为没有 `k`{.Agda} 小于零。
<!--ja-->
**補題** (`finChoice`{.Agda}) すべての `k < N`{.Agda} について型 `B k p`{.Agda} が単に居住されているなら、すべての `k < N`{.Agda} について同時に `B k p`{.Agda} の要素を選ぶ関数が単に存在する。選択原理は仮定しない。主張もまた層化存在量化なので、層化存在量化は一つずつ開ける。証明は `N`{.Agda} に関する帰納法による。`N`{.Agda} が零のときは、零より小さい `k`{.Agda} がないので、選ぶものがない。
<!--/-->

```agda
  finChoice : ∀ {ℓb} (N : ℕ) (B : (k : ℕ) → k < N → Type ℓb)
            → ((k : ℕ) (p : k < N) → ∥ B k p ∥♯[ ℓ ])
            → ∥ ((k : ℕ) (p : k < N) → B k p) ∥♯[ ℓ ]
  finChoice zero    B h = ∣ (λ k p → ⊥₀-rec (¬-<-zero p)) ∣♯
```

<!--en-->
For `suc N`{.Agda}, the induction hypothesis chooses for all `k < N`{.Agda}, and the hypothesis at `N`{.Agda} supplies an element for the top. Their combination `combine`{.Agda} is a choice for all `k < suc N`{.Agda}, under the sheaf existentials that `bind♯`{.Agda} and `map♯`{.Agda} pass over.
<!--zh-->
对 `suc N`{.Agda}，归纳假设对所有 `k < N`{.Agda} 选取，`N`{.Agda} 处的假设为最顶端提供一个元素。它们的组合 `combine`{.Agda} 就是对所有 `k < suc N`{.Agda} 的选取，位于 `bind♯`{.Agda} 与 `map♯`{.Agda} 所穿过的层化存在量化之下。
<!--ja-->
`suc N`{.Agda} については、帰納法の仮定がすべての `k < N`{.Agda} について選び、`N`{.Agda} での仮定が最上段の要素を与える。それらの組み合わせ `combine`{.Agda} が、`bind♯`{.Agda} と `map♯`{.Agda} が通す層化存在量化の下で、すべての `k < suc N`{.Agda} についての選択になる。
<!--/-->

```agda
  finChoice (suc N) B h =
    bind♯ (finChoice N (λ k p → B k (≤-suc p)) (λ k p → h k (≤-suc p))) λ g →
      map♯ (combine g) (h N ≤-refl)
    where
```

<!--en-->
The function `combine`{.Agda} takes a choice below `N`{.Agda} and an element for the top. Its type quantifies over all `k < suc N`{.Agda}.
<!--zh-->
函数 `combine`{.Agda} 接收一个 `N`{.Agda} 以下的选取和最顶端的一个元素。它的类型对所有 `k < suc N`{.Agda} 量化。
<!--ja-->
関数 `combine`{.Agda} は、`N`{.Agda} 未満の選択と最上段の要素を受け取る。その型はすべての `k < suc N`{.Agda} にわたる。
<!--/-->

```agda
    combine : ((k : ℕ) (p : k < N) → B k (≤-suc p)) → B N ≤-refl
            → (k : ℕ) (p : k < suc N) → B k p
```

<!--en-->
The definition splits `k < suc N`{.Agda} by `<-split`{.Agda}, into `k < N`{.Agda} and `k`{.Agda} equal to `N`{.Agda}. In the first case we use the choice below `N`{.Agda}, with the proof of the bound adjusted, which does not matter since [_≤_](Cubical.Data.Nat.Order.html#_≤_){.Agda} is a proposition. In the second case we transport the element for the top along the equation.
<!--zh-->
定义由 `<-split`{.Agda} 把 `k < suc N`{.Agda} 分成 `k < N`{.Agda} 与 `k`{.Agda} 等于 `N`{.Agda}。第一种情形用 `N`{.Agda} 以下的选取，界的证明作相应调整，这无关紧要，因为 [_≤_](Cubical.Data.Nat.Order.html#_≤_){.Agda} 是命题。第二种情形把最顶端的元素沿等式传输。
<!--ja-->
定義は `<-split`{.Agda} により `k < suc N`{.Agda} を `k < N`{.Agda} と `k`{.Agda} が `N`{.Agda} に等しい場合に分ける。第一の場合は `N`{.Agda} 未満の選択を、上限の証明を調整して使う。[_≤_](Cubical.Data.Nat.Order.html#_≤_){.Agda} は命題なのでこれは問題にならない。第二の場合は最上段の要素を等式に沿って輸送する。
<!--/-->

```agda
    combine g top k p = ⊎-rec
      (λ q → subst (B k) (isProp≤ _ _) (g k q))
      (λ e → subst (λ (kp : Σ[ k ∶ ℕ ] (k < suc N)) → B (kp .fst) (kp .snd))
                   (Σ≡Prop (λ _ → isProp≤) (sym e)) top)
      (<-split p)
```

<!--en-->
The pigeonhole argument is abstract. It needs only a family of types `E n`{.Agda} with a numbering `fromFinE`{.Agda} by `Fin n`{.Agda} that is injective and merely surjective. The concrete case is the presentation `⟪ # n ⟫`{.Agda} with the numbering `fromFin`{.Agda}, and the abstraction lets later chapters use other families with the same properties.
<!--zh-->
鸽笼论证是抽象的。它只需要一族类型 `E n`{.Agda}，以及由 `Fin n`{.Agda} 到它的编号 `fromFinE`{.Agda}，这个编号是单射且仅仅是满射。具体的情形是呈现 `⟪ # n ⟫`{.Agda} 连同编号 `fromFin`{.Agda}；抽象使后面的章节可以用具有同样性质的其他族。
<!--ja-->
鳩の巣の議論は抽象的である。必要なのは、型の族 `E n`{.Agda} と、`Fin n`{.Agda} による番号づけ `fromFinE`{.Agda} で、それが単射であり単に全射であることだけである。具体的な場合は提示 `⟪ # n ⟫`{.Agda} と番号づけ `fromFin`{.Agda} であり、抽象化により、後の章は同じ性質をもつ他の族も使える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module AbstractChase (E : ℕ → Type ℓ)
                       (fromFinE : (n : ℕ) → FB.Fin n → E n)
                       (fromFinE-inj : (n : ℕ) (i₁ i₂ : FB.Fin n) → fromFinE n i₁ ≡ fromFinE n i₂ → i₁ ≡ i₂)
                       (fromFinE-onto : (n : ℕ) (m : E n) → ∥ Σ[ i ∶ FB.Fin n ] (fromFinE n i ≡ m) ∥♯[ ℓ ])
                       where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The submodule `NoInj`{.Agda} takes a type `A`{.Agda} with an injection `into m`{.Agda} of `E m`{.Agda} into `A`{.Agda} for every size `m`{.Agda}.
<!--zh-->
子模块 `NoInj`{.Agda} 取一个类型 `A`{.Agda}，对每个大小 `m`{.Agda}，有 `E m`{.Agda} 到 `A`{.Agda} 的单射 `into m`{.Agda}。
<!--ja-->
部分モジュール `NoInj`{.Agda} は、型 `A`{.Agda} と、各大きさ `m`{.Agda} についての `E m`{.Agda} から `A`{.Agda} への単射 `into m`{.Agda} をとる。
<!--/-->

```agda
    module NoInj (A : Type ℓ) (into : (m : ℕ) → E m → A)
                 (into-inj : (m : ℕ) (i₁ i₂ : E m) → into m i₁ ≡ into m i₂ → i₁ ≡ i₂) where
```

<!--en-->
**Theorem** (`no-inj`{.Agda}) No function from `A`{.Agda} to `E n × E n`{.Agda} is injective. The goal is the empty type, which is null, so `rec♯`{.Agda} opens the sheaf existential that the finite choice below provides.
<!--zh-->
**定理** (`no-inj`{.Agda}) 从 `A`{.Agda} 到 `E n × E n`{.Agda} 的函数都不是单射。目标是空类型，它是零化命题，所以 `rec♯`{.Agda} 可以打开下面的有限选取所给出的层化存在量化。
<!--ja-->
**定理** (`no-inj`{.Agda}) `A`{.Agda} から `E n × E n`{.Agda} への関数は単射でない。目標は空型で零化命題なので、`rec♯`{.Agda} は、下の有限の選択が与える層化存在量化を開ける。
<!--/-->

```agda
      no-inj : (n : ℕ) → (f : A → E n × E n) → ((x y : A) → f x ≡ f y → x ≡ y) → ⊥₀
      no-inj n f finj = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ k → lift (no-inj-Fin (n · n) (g k) (g-inj k)))
        (finChoice N B onto) .lower
        where
```

<!--en-->
**Proof** Suppose `f`{.Agda} is injective. The block of size `N = n · n + 1`{.Agda} is one larger than the square, and its elements `i`{.Agda} give the elements `into N (fromFinE N i)`{.Agda} of `A`{.Agda}. Composing with `f`{.Agda} gives a function `h`{.Agda} from `Fin N`{.Agda} to `E n × E n`{.Agda}.
<!--zh-->
**证明** 设 `f`{.Agda} 是单射。大小为 `N = n · n + 1`{.Agda} 的块比平方大一，它的元素 `i`{.Agda} 给出 `A`{.Agda} 的元素 `into N (fromFinE N i)`{.Agda}。与 `f`{.Agda} 复合，得到从 `Fin N`{.Agda} 到 `E n × E n`{.Agda} 的函数 `h`{.Agda}。
<!--ja-->
**証明** `f`{.Agda} が単射であるとする。大きさ `N = n · n + 1`{.Agda} のブロックは平方より一つ大きく、その要素 `i`{.Agda} は `A`{.Agda} の要素 `into N (fromFinE N i)`{.Agda} を与える。`f`{.Agda} と合成して、`Fin N`{.Agda} から `E n × E n`{.Agda} への関数 `h`{.Agda} を得る。
<!--/-->

```agda
        N : ℕ
        N = suc (n · n)
        h : FB.Fin N → E n × E n
        h i = f (into N (fromFinE N i))
```

<!--en-->
For each `k < N`{.Agda}, the type `B k p`{.Agda} consists of a pair of indices in `Fin n`{.Agda} that number the two components of the value `h (k , p)`{.Agda}.
<!--zh-->
对每个 `k < N`{.Agda}，类型 `B k p`{.Agda} 由 `Fin n`{.Agda} 中的一对指标组成，它们给 `h (k , p)`{.Agda} 的两个分量编号。
<!--ja-->
各 `k < N`{.Agda} について、型 `B k p`{.Agda} は、値 `h (k , p)`{.Agda} の二つの成分に番号をつける `Fin n`{.Agda} の添字の対からなる。
<!--/-->

```agda
        B : (k : ℕ) → k < N → Type ℓ
        B k p = Σ[ j ∶ FB.Fin n × FB.Fin n ] ((fromFinE n (j .fst) , fromFinE n (j .snd)) ≡ h (k , p))
```

<!--en-->
Each `B k p`{.Agda} is merely inhabited. Each of the two components of the value is merely numbered, by the surjectivity `fromFinE-onto`{.Agda}, and `bind♯`{.Agda} and `map♯`{.Agda} combine the two numberings into a pair.
<!--zh-->
每个 `B k p`{.Agda} 都仅仅有居民。值的两个分量各自仅仅被编号，这是满射性 `fromFinE-onto`{.Agda}，而 `bind♯`{.Agda} 与 `map♯`{.Agda} 把两个编号合成一对。
<!--ja-->
どの `B k p`{.Agda} も単に居住されている。値の二つの成分はそれぞれ単に番号づけられ (全射性 `fromFinE-onto`{.Agda})、`bind♯`{.Agda} と `map♯`{.Agda} が二つの番号づけを一つの対にまとめる。
<!--/-->

```agda
        onto : (k : ℕ) (p : k < N) → ∥ B k p ∥♯[ ℓ ]
        onto k p = bind♯ (fromFinE-onto n (h (k , p) .fst)) λ a →
          map♯ (λ b → (a .fst , b .fst) , (λ i → a .snd i , b .snd i)) (fromFinE-onto n (h (k , p) .snd))
```

<!--en-->
By `finChoice`{.Agda}, merely there is a function `c`{.Agda} that chooses such a pair of numberings for all `k < N`{.Agda}. Given `c`{.Agda}, the function `g c`{.Agda} sends an element `i`{.Agda} of `Fin N`{.Agda} to the packed form, by `factor`{.Agda}, of the numbering chosen for `i`{.Agda}. It goes from `Fin N`{.Agda} to `Fin (n · n)`{.Agda}.
<!--zh-->
由 `finChoice`{.Agda}，仅仅存在一个函数 `c`{.Agda}，对所有 `k < N`{.Agda} 选取这样一对编号。给定 `c`{.Agda}，函数 `g c`{.Agda} 把 `Fin N`{.Agda} 的元素 `i`{.Agda} 送到为 `i`{.Agda} 所选的编号经 `factor`{.Agda} 打包后的形式。它是从 `Fin N`{.Agda} 到 `Fin (n · n)`{.Agda} 的函数。
<!--ja-->
`finChoice`{.Agda} により、すべての `k < N`{.Agda} についてそのような番号づけの対を選ぶ関数 `c`{.Agda} が単に存在する。`c`{.Agda} が与えられたとき、関数 `g c`{.Agda} は `Fin N`{.Agda} の要素 `i`{.Agda} を、`i`{.Agda} について選ばれた番号づけを `factor`{.Agda} で詰めた形へ送る。それは `Fin N`{.Agda} から `Fin (n · n)`{.Agda} への関数である。
<!--/-->

```agda
        g : ((k : ℕ) (p : k < N) → B k p) → FB.Fin N → FB.Fin (n · n)
        g c i = factor n (c (i .fst) (i .snd) .fst)
```

<!--en-->
The function `g c`{.Agda} is injective. If `g c x`{.Agda} equals `g c y`{.Agda}, then `factor-inj`{.Agda} gives equal chosen pairs of numberings `jeq`{.Agda}. The two values `h x`{.Agda} and `h y`{.Agda} are numbered by these pairs, so they are equal.
<!--zh-->
函数 `g c`{.Agda} 是单射。若 `g c x`{.Agda} 等于 `g c y`{.Agda}，则 `factor-inj`{.Agda} 给出所选编号对相等 `jeq`{.Agda}。值 `h x`{.Agda} 与 `h y`{.Agda} 由这些编号对给出，所以它们相等。
<!--ja-->
関数 `g c`{.Agda} は単射である。`g c x`{.Agda} が `g c y`{.Agda} に等しければ、`factor-inj`{.Agda} が選ばれた番号づけの対の等しさ `jeq`{.Agda} を与える。二つの値 `h x`{.Agda} と `h y`{.Agda} はこれらの対で番号づけられているので、等しい。
<!--/-->

```agda
        g-inj : (c : (k : ℕ) (p : k < N) → B k p) (x y : FB.Fin N) → g c x ≡ g c y → x ≡ y
        g-inj c x y e = fromFinE-inj N x y (into-inj N _ _ (finj _ _ hxy))
          where
```

<!--en-->
The chosen pairs of numberings are equal.
<!--zh-->
所选的编号对相等。
<!--ja-->
選ばれた番号づけの対は等しい。
<!--/-->

```agda
          jeq : c (x .fst) (x .snd) .fst ≡ c (y .fst) (y .snd) .fst
          jeq = factor-inj n _ _ e
```

<!--en-->
The values are equal, because each equals the value numbered by the chosen pair. Since `f`{.Agda} is injective, `h x`{.Agda} equal to `h y`{.Agda} gives equal elements of `A`{.Agda}, and the injections `into N`{.Agda} and `fromFinE N`{.Agda} then give `x ≡ y`{.Agda}. Thus `g c`{.Agda} is an injection from `Fin N`{.Agda} to `Fin (n · n)`{.Agda}, which contradicts `no-inj-Fin`{.Agda}, as `N`{.Agda} is `suc (n · n)`{.Agda}. The contradiction is derived under the sheaf existential for `c`{.Agda}, and the empty type is the null goal.
<!--zh-->
这两个值相等，因为各自都等于由所选编号对给出的值。由于 `f`{.Agda} 是单射，`h x`{.Agda} 等于 `h y`{.Agda} 给出 `A`{.Agda} 的相等元素，单射 `into N`{.Agda} 与 `fromFinE N`{.Agda} 于是给出 `x ≡ y`{.Agda}。因此 `g c`{.Agda} 是从 `Fin N`{.Agda} 到 `Fin (n · n)`{.Agda} 的单射，而 `N`{.Agda} 是 `suc (n · n)`{.Agda}，这与 `no-inj-Fin`{.Agda} 矛盾。矛盾是在 `c`{.Agda} 的层化存在量化之下推出的，空类型是零化的目标。
<!--ja-->
二つの値は等しい。それぞれが、選ばれた対で番号づけられた値に等しいからである。`f`{.Agda} は単射なので、`h x`{.Agda} が `h y`{.Agda} に等しければ `A`{.Agda} の要素が等しく、単射 `into N`{.Agda} と `fromFinE N`{.Agda} から `x ≡ y`{.Agda} が従う。したがって `g c`{.Agda} は `Fin N`{.Agda} から `Fin (n · n)`{.Agda} への単射であり、`N`{.Agda} が `suc (n · n)`{.Agda} なので `no-inj-Fin`{.Agda} に反する。矛盾は `c`{.Agda} の層化存在量化の下で導かれ、空型は零化命題の目標である。
<!--/-->

```agda
          hxy : h x ≡ h y
          hxy = sym (c (x .fst) (x .snd) .snd)
              ∙ cong (λ j → (fromFinE n (j .fst) , fromFinE n (j .snd))) jeq
              ∙ c (y .fst) (y .snd) .snd
```

</div>
</details>

</div>
</details>

<!--en-->
## Recap

The indices of an ordinal form a strict well-order under membership (`ordSWO`{.Agda}), proved well founded from the foundation of the hierarchy (`wf₁`{.Agda}). Pairs of indices carry the Gödel order, which compares the larger coordinate first (`maxOrd`{.Agda}, `max-spec`{.Agda}), is transitive (`trans≺`{.Agda}) and is well founded (`wf≺`{.Agda}). The proof of well-foundedness embeds the pairs into triples ordered lexicographically, and well-foundedness of a lexicographic product (`prodWF`{.Agda}) needs the connectedness lemma `connex`{.Agda} for the equality of first coordinates. Finite ordinals correspond to initial segments of the natural numbers (`fromFin`{.Agda}, `fromFin-inj`{.Agda}, `fromFin-onto`{.Agda}), a pair of finite indices packs into a block of size `n · n`{.Agda} (`factor-inj`{.Agda}), and a type that contains injective images of finite types of every size cannot inject into the square of a fixed finite type (`no-inj`{.Agda}). Thus the chapter supplies the orders and conversions that the later counting arguments use.
<!--zh-->
## 小结

序数的指标在成员关系下构成严格良序 (`ordSWO`{.Agda})，其良基性由层级的基础公理证明 (`wf₁`{.Agda})。指标的有序对带有 Gödel 序：它先比较较大的坐标 (`maxOrd`{.Agda}，`max-spec`{.Agda})，是传递的 (`trans≺`{.Agda})，并且是良基的 (`wf≺`{.Agda})。良基性的证明把有序对嵌入按字典序排列的三元组，而字典序乘积的良基性 (`prodWF`{.Agda}) 为第一坐标的相等需要连通性引理 `connex`{.Agda}。有穷序数对应自然数的初始段 (`fromFin`{.Agda}，`fromFin-inj`{.Agda}，`fromFin-onto`{.Agda})，一对有穷指标可以打包进大小为 `n · n`{.Agda} 的块 (`factor-inj`{.Agda})，而包含任意大小有穷类型的单射像的类型，不能单射到某个固定有穷类型的平方中 (`no-inj`{.Agda})。于是本章提供了后面的计数论证所用的序与转换。
<!--ja-->
## まとめ

順序数の添字は帰属の下で狭義整列順序をなし (`ordSWO`{.Agda})、その整礎性は階層の基礎の公理から証明される (`wf₁`{.Agda})。添字の対は Gödel 順序をもつ。この順序は大きいほうの座標を先に比べ (`maxOrd`{.Agda}、`max-spec`{.Agda})、推移的であり (`trans≺`{.Agda})、整礎である (`wf≺`{.Agda})。整礎性の証明は対を辞書式に順序づけた三つ組へ埋め込み、辞書式の積の整礎性 (`prodWF`{.Agda}) は、第一座標が等しいことのために連結性の補題 `connex`{.Agda} を必要とする。有限順序数は自然数の始切片に対応し (`fromFin`{.Agda}、`fromFin-inj`{.Agda}、`fromFin-onto`{.Agda})、有限の添字の対は大きさ `n · n`{.Agda} のブロックに詰められ (`factor-inj`{.Agda})、あらゆる大きさの有限型の単射像を含む型は、固定された有限型の平方へ単射できない (`no-inj`{.Agda})。こうして本章は、後の数え上げの議論が使う順序と変換を供給した。
<!--/-->
