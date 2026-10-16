```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Ordinals
<!--zh-->
# 序数
<!--ja-->
# 順序数
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
Classically, an ordinal is a transitive set that membership well-orders. Membership in the cumulative hierarchy is already extensional and well-founded, so how much of this definition must still be imposed on a set? This chapter answers: transitivity alone, of the set and of each of its members. We first define transitive sets and ordinals and show that both are null propositions. We then close the ordinals under the empty set, successors and unions of small families, and bound every small family of ordinals by a single ordinal. Finally we show that the [numerals]{.term-ref #numeral} and `ω`{.Agda} are ordinals, and that membership between [numerals]{.term-ref #numeral} reflects the order of their indices. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
在经典集合论中，序数是被成员关系良序化的传递集。累积层级的成员关系本来就是外延的、良基的，那么对一个集合还需要要求多少？本章的回答是：只要求传递性，集合本身传递，它的每个元素也传递。我们先定义传递集与序数，并证明二者都是零化命题；再证明序数对空集、后继以及小族之并封闭，并为每个小的序数族给出同一个序数作为上界；最后证明[数码]{.term-ref #numeral}与 `ω`{.Agda} 都是序数，且[数码]{.term-ref #numeral}之间的成员关系反映其序号的次序。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
古典的には、順序数とは帰属関係によって整列される推移的集合である。累積階層の帰属関係はもともと外延的かつ整礎的であるから、集合にはこの定義のうちどれだけを課せばよいのだろうか。本章の答えは推移性だけである。集合自身が推移的であり、その各要素も推移的であればよい。まず推移的集合と順序数を定義し、どちらも零化命題であることを示す。次に、順序数が空集合、後者、小さな族の和集合について閉じていることを示し、小さな順序数の族をすべて一つの順序数で上から押さえる。最後に、[数項]{.term-ref #numeral}と `ω`{.Agda} が順序数であり、[数項]{.term-ref #numeral}の間の帰属関係が添字の順序を反映することを示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module V.Ordinal {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ; ∈-irrefl; isProp∈ᵗ )
open import V.Constructions {ℓ} Ω♯r
  using ( ∅; ∅-empty; ⋃ᶠ; ⋃ᶠ→; ⋃ᶠ←; sucV; ∈sucV→; ∈sucV-inl; self∈sucV
        ; #_; ω; ω→; #-in-ω )
open import V.Coding {ℓ} Ω♯r using ( #mono )
```

<!--en-->
## Transitive sets

This section defines transitivity for sets of the hierarchy, shows that it is a null proposition, and proves it for the empty set and for unions of small families of transitive sets.

Opening the structure `𝒮̃ᵥ`{.Agda} brings into scope its carrier `S`{.Agda}, which is `V♯`{.Agda} itself, and its membership relation `_∈ˢ_`{.Agda}, whose values are null propositions. From `TruthView`{.Agda} we take `_∈ᵗ_`{.Agda}, the underlying type of a membership, and the class predicate `Transitive`{.Agda}: a class is transitive when it contains every member of each of its elements.
<!--zh-->
## 传递集

本节先为累积层级中的集合定义传递性，再证明它是零化命题，最后对空集以及传递集的小族之并证明它成立。

打开结构 `𝒮̃ᵥ`{.Agda}，它的载体 `S`{.Agda} 与成员关系 `_∈ˢ_`{.Agda} 进入作用域；载体就是 `V♯`{.Agda} 本身，成员关系的取值是零化命题。从 `TruthView`{.Agda} 取来 `_∈ᵗ_`{.Agda}，即成员关系的底层类型，以及类谓词 `Transitive`{.Agda}：若一个类包含它的每个元素的所有元素，就称这个类是传递的。
<!--ja-->
## 推移的集合

この節では、累積階層の集合について推移性を定義し、それが零化命題であることを示し、空集合と、推移的集合の小さな族の和集合について推移性を証明する。

構造 `𝒮̃ᵥ`{.Agda} を開くと、その台 `S`{.Agda} と帰属関係 `_∈ˢ_`{.Agda} がスコープに入る。台は `V♯`{.Agda} そのものであり、帰属関係の値は零化命題である。`TruthView`{.Agda} からは、帰属の基礎型 `_∈ᵗ_`{.Agda} と、クラスの述語 `Transitive`{.Agda} を取る。クラスが推移的であるとは、その各元のすべての要素を含むことである。
<!--/-->

```agda
open ZFStructure 𝒮̃ᵥ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_; Transitive )
```

<!--en-->
If `y`{.Agda} belongs to `x`{.Agda} and `x`{.Agda} belongs to `A`{.Agda}, must `y`{.Agda} belong to `A`{.Agda}? A set for which the answer is always yes is called a **transitive set**.

**Definition** (`isTransV`{.Agda}) For a set `A`{.Agda}, `isTransV A`{.Agda} says that `A`{.Agda} is transitive. It applies `Transitive`{.Agda} to the class `λ x → (x ∈ˢ A) .fst`{.Agda}, which sends each set `x`{.Agda} to the proposition that `x`{.Agda} belongs to `A`{.Agda}. It lies at level `ℓ-suc ℓ`{.Agda}, because it quantifies over all sets.
<!--zh-->
若 `y`{.Agda} 属于 `x`{.Agda}，`x`{.Agda} 属于 `A`{.Agda}，那么 `y`{.Agda} 是否也属于 `A`{.Agda}？如果答案总是肯定的，就称 `A`{.Agda} 为**传递集**。

**定义** (`isTransV`{.Agda}) 给定集合 `A`{.Agda}，`isTransV A`{.Agda} 表示 `A`{.Agda} 是传递的。它把 `Transitive`{.Agda} 用于类 `λ x → (x ∈ˢ A) .fst`{.Agda}，这个类把每个集合 `x`{.Agda} 送到命题「`x`{.Agda} 属于 `A`{.Agda}」。它对所有集合量化，所以位于等级 `ℓ-suc ℓ`{.Agda}。
<!--ja-->
`y`{.Agda} が `x`{.Agda} に属し、`x`{.Agda} が `A`{.Agda} に属するとき、`y`{.Agda} は `A`{.Agda} に属さなければならないだろうか。答えが常に肯定的であるような集合を**推移的集合**と呼ぶ。

**定義** (`isTransV`{.Agda}) 集合 `A`{.Agda} に対し、`isTransV A`{.Agda} は `A`{.Agda} が推移的であることを述べる。これは `Transitive`{.Agda} をクラス `λ x → (x ∈ˢ A) .fst`{.Agda} に適用したものであり、このクラスは各集合 `x`{.Agda} を命題「`x`{.Agda} が `A`{.Agda} に属する」に送る。すべての集合について量化するので、レベル `ℓ-suc ℓ`{.Agda} にある。
<!--/-->

```agda
isTransV : S → Type (ℓ-suc ℓ)
isTransV A = Transitive (λ x → (x ∈ˢ A) .fst)
```

<!--en-->
**Lemma** (`isPropIsTransV`{.Agda}) For every set `A`{.Agda}, `isTransV A`{.Agda} is a proposition. Given two proofs `p`{.Agda} and `q`{.Agda} and memberships `y∈x`{.Agda} and `x∈A`{.Agda}, both proofs return elements of `y ∈ᵗ A`{.Agda}, which is a proposition by `isProp∈ᵗ`{.Agda}. The path between `p`{.Agda} and `q`{.Agda} is assembled from these pointwise paths.
<!--zh-->
**引理** (`isPropIsTransV`{.Agda}) 给定集合 `A`{.Agda}，`isTransV A`{.Agda} 是命题。给定两个证明 `p`{.Agda}、`q`{.Agda} 以及成员关系证明 `y∈x`{.Agda}、`x∈A`{.Agda}，两个证明都返回 `y ∈ᵗ A`{.Agda} 的元素，而由 `isProp∈ᵗ`{.Agda}，`y ∈ᵗ A`{.Agda} 是命题。`p`{.Agda} 与 `q`{.Agda} 之间的路径由这些逐点的路径拼成。
<!--ja-->
**補題** (`isPropIsTransV`{.Agda}) 集合 `A`{.Agda} に対し、`isTransV A`{.Agda} は命題である。二つの証明 `p`{.Agda}、`q`{.Agda} と帰属 `y∈x`{.Agda}、`x∈A`{.Agda} が与えられると、どちらの証明も `y ∈ᵗ A`{.Agda} の元を返し、`y ∈ᵗ A`{.Agda} は `isProp∈ᵗ`{.Agda} により命題である。`p`{.Agda} と `q`{.Agda} の間のパスは、これらの点ごとのパスから組み立てられる。
<!--/-->

```agda
isPropIsTransV : (A : S) → isProp (isTransV A)
isPropIsTransV A p q i {x} {y} y∈x x∈A = isProp∈ᵗ y A (p y∈x x∈A) (q y∈x x∈A) i
```

<!--en-->
Nullness is a property of an element of `hProp`{.Agda}, so transitivity must first be paired with this proof.

**Construction** (`isTransVₚ`{.Agda}) For a set `A`{.Agda}, `isTransVₚ A`{.Agda} packages `isTransV A`{.Agda} with `isPropIsTransV A`{.Agda} as a proposition at level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
零化性是 `hProp`{.Agda} 中元素的性质，所以要先把传递性与上面的证明配成一对。

**构造** (`isTransVₚ`{.Agda}) 给定集合 `A`{.Agda}，`isTransVₚ A`{.Agda} 把 `isTransV A`{.Agda} 与 `isPropIsTransV A`{.Agda} 打包成等级 `ℓ-suc ℓ`{.Agda} 上的命题。
<!--ja-->
零化性は `hProp`{.Agda} の元についての性質なので、推移性をまずこの証明と組にしなければならない。

**構成** (`isTransVₚ`{.Agda}) 集合 `A`{.Agda} に対し、`isTransVₚ A`{.Agda} は `isTransV A`{.Agda} と `isPropIsTransV A`{.Agda} をレベル `ℓ-suc ℓ`{.Agda} の命題としてまとめる。
<!--/-->

```agda
isTransVₚ : S → hProp (ℓ-suc ℓ)
isTransVₚ A = isTransV A , isPropIsTransV A
```

<!--en-->
**Lemma** (`nullIsTransV`{.Agda}) For every set `A`{.Agda}, transitivity of `A`{.Agda} is null for level `ℓ`{.Agda}. Let an irrefutable `P : hProp ℓ`{.Agda}, its irrefutability `d`{.Agda} and a proof `f p`{.Agda} of transitivity under each `p : ⟨ P ⟩`{.Agda} be given, and fix memberships `y∈x`{.Agda} and `x∈A`{.Agda}. The goal `y ∈ᵗ A`{.Agda} is a membership, and memberships are null: the second component of `y ∈ˢ A`{.Agda}, applied to `P`{.Agda} and `d`{.Agda}, turns the proofs `f p y∈x x∈A`{.Agda} into a proof of the goal.
<!--zh-->
**引理** (`nullIsTransV`{.Agda}) 给定集合 `A`{.Agda}，`A`{.Agda} 的传递性相对于等级 `ℓ`{.Agda} 是零化的。设给定不可反驳的 `P : hProp ℓ`{.Agda}、它的不可反驳性 `d`{.Agda}，以及在每个 `p : ⟨ P ⟩`{.Agda} 之下的传递性证明 `f p`{.Agda}，再固定成员关系证明 `y∈x`{.Agda} 与 `x∈A`{.Agda}。目标 `y ∈ᵗ A`{.Agda} 是成员关系，而成员关系是零化的：`y ∈ˢ A`{.Agda} 的第二分量作用于 `P`{.Agda} 与 `d`{.Agda}，把各个证明 `f p y∈x x∈A`{.Agda} 变成目标的证明。
<!--ja-->
**補題** (`nullIsTransV`{.Agda}) 集合 `A`{.Agda} に対し、`A`{.Agda} の推移性はレベル `ℓ`{.Agda} について零化的である。反論不能な `P : hProp ℓ`{.Agda}、その反論不能性 `d`{.Agda}、各 `p : ⟨ P ⟩`{.Agda} のもとでの推移性の証明 `f p`{.Agda} が与えられたとし、帰属 `y∈x`{.Agda} と `x∈A`{.Agda} を固定する。ゴール `y ∈ᵗ A`{.Agda} は帰属であり、帰属は零化的である。`y ∈ˢ A`{.Agda} の第二成分を `P`{.Agda} と `d`{.Agda} に適用すると、証明 `f p y∈x x∈A`{.Agda} からゴールの証明が得られる。
<!--/-->

```agda
nullIsTransV : (A : S) → isNull ℓ (isTransVₚ A)
nullIsTransV A P d f {x} {y} y∈x x∈A = (y ∈ˢ A) .snd P d λ p → f p y∈x x∈A
```

<!--en-->
**Lemma** (`∅-trans`{.Agda}) The empty set is transitive. A membership `x ∈ᵗ ∅`{.Agda} is refuted by `∅-empty`{.Agda}, and `⊥₀-rec`{.Agda} turns the refutation into the goal.
<!--zh-->
**引理** (`∅-trans`{.Agda}) 空集是传递的。成员关系 `x ∈ᵗ ∅`{.Agda} 被 `∅-empty`{.Agda} 反驳，`⊥₀-rec`{.Agda} 再由这个反驳得到目标。
<!--ja-->
**補題** (`∅-trans`{.Agda}) 空集合は推移的である。帰属 `x ∈ᵗ ∅`{.Agda} は `∅-empty`{.Agda} によって反駁され、`⊥₀-rec`{.Agda} がその反駁からゴールを導く。
<!--/-->

```agda
∅-trans : isTransV ∅
∅-trans {x} y∈x x∈∅ = ⊥₀-rec (∅-empty x x∈∅)
```

<!--en-->
We call a family `f : X → S`{.Agda} small when its index type `X`{.Agda} lies at level `ℓ`{.Agda}; its union `⋃ᶠ X f`{.Agda} is then a set of the hierarchy.

**Lemma** (`setUnion-trans`{.Agda}) For a small family `f`{.Agda} of transitive sets, indexed by `X`{.Agda}, the union `⋃ᶠ X f`{.Agda} is transitive.
<!--zh-->
若族 `f : X → S`{.Agda} 的索引类型 `X`{.Agda} 位于等级 `ℓ`{.Agda}，就称它为小族；这时它的并 `⋃ᶠ X f`{.Agda} 是累积层级中的集合。

**引理** (`setUnion-trans`{.Agda}) 给定以 `X`{.Agda} 为索引的传递集小族 `f`{.Agda}，并 `⋃ᶠ X f`{.Agda} 是传递的。
<!--ja-->
族 `f : X → S`{.Agda} は、添字型 `X`{.Agda} がレベル `ℓ`{.Agda} にあるとき小さいという。このとき和集合 `⋃ᶠ X f`{.Agda} は累積階層の集合である。

**補題** (`setUnion-trans`{.Agda}) `X`{.Agda} で添字づけられた推移的集合の小さな族 `f`{.Agda} に対し、和集合 `⋃ᶠ X f`{.Agda} は推移的である。
<!--/-->

```agda
setUnion-trans : (X : Type ℓ) (f : X → S) → ((x : X) → isTransV (f x))
               → isTransV (⋃ᶠ X f)
```

<!--en-->
**Proof** Let `v∈u`{.Agda} and `u∈⋃`{.Agda} be given, so that `v`{.Agda} belongs to `u`{.Agda} and `u`{.Agda} to the union; the goal is that `v`{.Agda} belongs to the union. By `⋃ᶠ→`{.Agda}, `u`{.Agda} belongs to some `f x`{.Agda}, in the sense of the sheaf existential. The goal is a membership, hence null, so `rec♯`{.Agda} lets us use a pair `t`{.Agda} of an index `x`{.Agda} and a membership `u ∈ᵗ f x`{.Agda}. Transitivity of `f x`{.Agda} puts `v`{.Agda} in `f x`{.Agda}, and `⋃ᶠ←`{.Agda} puts it in the union.
<!--zh-->
**证明** 设给定 `v∈u`{.Agda} 与 `u∈⋃`{.Agda}，即 `v`{.Agda} 属于 `u`{.Agda}，`u`{.Agda} 属于并集；目标是 `v`{.Agda} 属于并集。由 `⋃ᶠ→`{.Agda}，在层化存在量化的意义下，`u`{.Agda} 属于某个 `f x`{.Agda}。目标是成员关系，因而是零化命题，所以 `rec♯`{.Agda} 允许我们使用由索引 `x`{.Agda} 与成员关系证明 `u ∈ᵗ f x`{.Agda} 组成的对 `t`{.Agda}。`f x`{.Agda} 的传递性把 `v`{.Agda} 放进 `f x`{.Agda}，`⋃ᶠ←`{.Agda} 再把它放进并集。
<!--ja-->
**証明** `v∈u`{.Agda} と `u∈⋃`{.Agda} が与えられたとする。すなわち `v`{.Agda} は `u`{.Agda} に、`u`{.Agda} は和集合に属する。ゴールは `v`{.Agda} が和集合に属することである。`⋃ᶠ→`{.Agda} により、層化存在量化の意味で、`u`{.Agda} はある `f x`{.Agda} に属する。ゴールは帰属なので零化命題であり、`rec♯`{.Agda} により、添字 `x`{.Agda} と帰属 `u ∈ᵗ f x`{.Agda} の対 `t`{.Agda} を使える。`f x`{.Agda} の推移性が `v`{.Agda} を `f x`{.Agda} に入れ、`⋃ᶠ←`{.Agda} がそれを和集合に入れる。
<!--/-->

```agda
setUnion-trans X f hf {u} {v} v∈u u∈⋃ =
  rec♯ ((v ∈ˢ ⋃ᶠ X f) .fst) ((v ∈ˢ ⋃ᶠ X f) .snd)
    (λ t → ⋃ᶠ← ∣ t .fst , hf (t .fst) v∈u (t .snd) ∣♯)
    (⋃ᶠ→ u∈⋃)
```

<!--en-->
## Ordinals

With the axiom of foundation, the classical definition is equivalent to a condition that uses membership only through transitivity: the set is transitive, and so is each of its members. In the hierarchy, membership is extensional by [extensionality](V.Hierarchy.html#extensionality){.Agda} and well-founded by [foundationV](V.Hierarchy.html#foundationV){.Agda}, so we take this shorter condition as the definition. It does not ask that membership compare any two ordinals.

A transitive set whose members are all transitive is called an **ordinal**.

**Definition** (`IsOrd`{.Agda}) For a set `A`{.Agda}, `IsOrd A`{.Agda} pairs the transitivity of `A`{.Agda} with a function that gives, for every set `x`{.Agda} with `x ∈ᵗ A`{.Agda}, the transitivity of `x`{.Agda}.
<!--zh-->
## 序数

在基础公理之下，序数的经典定义等价于一个只通过传递性使用成员关系的条件：集合本身传递，它的每个元素也传递。在累积层级中，成员关系由 [extensionality](V.Hierarchy.html#extensionality){.Agda} 是外延的，由 [foundationV](V.Hierarchy.html#foundationV){.Agda} 是良基的，所以我们取这个较短的条件作为定义。它并不要求成员关系能比较任意两个序数。

若一个传递集的元素都是传递集，就称它为**序数**。

**定义** (`IsOrd`{.Agda}) 给定集合 `A`{.Agda}，`IsOrd A`{.Agda} 把 `A`{.Agda} 的传递性与一个函数配成一对；这个函数对每个满足 `x ∈ᵗ A`{.Agda} 的集合 `x`{.Agda} 给出 `x`{.Agda} 的传递性。
<!--ja-->
## 順序数

基礎の公理のもとでは、順序数の古典的な定義は、帰属関係を推移性を通してだけ使う条件と同値になる。すなわち、集合自身が推移的であり、その各要素も推移的であるという条件である。累積階層では、帰属関係は [extensionality](V.Hierarchy.html#extensionality){.Agda} により外延的であり、[foundationV](V.Hierarchy.html#foundationV){.Agda} により整礎的であるから、この短い条件を定義として採る。この条件は、帰属関係が任意の二つの順序数を比較することまでは求めない。

要素がすべて推移的であるような推移的集合を**順序数**と呼ぶ。

**定義** (`IsOrd`{.Agda}) 集合 `A`{.Agda} に対し、`IsOrd A`{.Agda} は、`A`{.Agda} の推移性と、`x ∈ᵗ A`{.Agda} を満たす各集合 `x`{.Agda} に `x`{.Agda} の推移性を与える関数との対である。
<!--/-->

```agda
IsOrd : S → Type (ℓ-suc ℓ)
IsOrd A = isTransV A × ((x : S) → x ∈ᵗ A → isTransV x)
```

<!--en-->
**Lemma** (`isPropIsOrd`{.Agda}) For every set `A`{.Agda}, being an ordinal is a proposition. The first component is a proposition by `isPropIsTransV`{.Agda}. The second is a dependent function into propositions, hence a proposition by `isPropΠ`{.Agda}, and `isProp×`{.Agda} combines the two.
<!--zh-->
**引理** (`isPropIsOrd`{.Agda}) 给定集合 `A`{.Agda}，「`A`{.Agda} 是序数」是命题。第一分量由 `isPropIsTransV`{.Agda} 是命题。第二分量是取值于命题的依值函数，由 `isPropΠ`{.Agda} 是命题；`isProp×`{.Agda} 把两者合在一起。
<!--ja-->
**補題** (`isPropIsOrd`{.Agda}) 集合 `A`{.Agda} に対し、`A`{.Agda} が順序数であることは命題である。第一成分は `isPropIsTransV`{.Agda} により命題である。第二成分は命題に値をとる依存関数なので `isPropΠ`{.Agda} により命題であり、`isProp×`{.Agda} が二つを合わせる。
<!--/-->

```agda
isPropIsOrd : (A : S) → isProp (IsOrd A)
isPropIsOrd A = isProp× (isPropIsTransV A)
                  (isPropΠ λ x → isPropΠ λ _ → isPropIsTransV x)
```

<!--en-->
**Construction** (`IsOrdₚ`{.Agda}) As for transitivity, `IsOrdₚ A`{.Agda} packages `IsOrd A`{.Agda} with `isPropIsOrd A`{.Agda} as a proposition at level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
**构造** (`IsOrdₚ`{.Agda}) 与传递性一样，`IsOrdₚ A`{.Agda} 把 `IsOrd A`{.Agda} 与 `isPropIsOrd A`{.Agda} 打包成等级 `ℓ-suc ℓ`{.Agda} 上的命题。
<!--ja-->
**構成** (`IsOrdₚ`{.Agda}) 推移性と同じく、`IsOrdₚ A`{.Agda} は `IsOrd A`{.Agda} と `isPropIsOrd A`{.Agda} をレベル `ℓ-suc ℓ`{.Agda} の命題としてまとめる。
<!--/-->

```agda
IsOrdₚ : S → hProp (ℓ-suc ℓ)
IsOrdₚ A = IsOrd A , isPropIsOrd A
```

<!--en-->
**Lemma** (`nullIsOrd`{.Agda}) For every set `A`{.Agda}, being an ordinal is null for level `ℓ`{.Agda}. Instead of checking the condition directly, we assemble the ordinal predicate from null propositions with the connectives of `Connectives`{.Agda}, which produce null propositions. Transitivity is null by `nullIsTransV`{.Agda}. The conjunction `_∧_`{.Agda} joins the transitivity of `A`{.Agda} to a universal quantification `∀[∶]-syntax`{.Agda} over sets `x`{.Agda} of the implication `_⇒_`{.Agda} from `x ∈ˢ A`{.Agda} to the transitivity of `x`{.Agda}. The first component of the result is `IsOrdₚ A`{.Agda} itself, so its second component is the nullness we want.
<!--zh-->
**引理** (`nullIsOrd`{.Agda}) 给定集合 `A`{.Agda}，「`A`{.Agda} 是序数」相对于等级 `ℓ`{.Agda} 是零化的。我们不直接验证这个条件，而是用 `Connectives`{.Agda} 的联结词由零化命题组装出序数谓词；这些联结词产生的都是零化命题。传递性由 `nullIsTransV`{.Agda} 是零化的。合取 `_∧_`{.Agda} 把 `A`{.Agda} 的传递性与一个全称量化 `∀[∶]-syntax`{.Agda} 连接起来，后一部分对集合 `x`{.Agda} 量化从 `x ∈ˢ A`{.Agda} 到 `x`{.Agda} 的传递性的蕴涵 `_⇒_`{.Agda}。所得结果的第一分量正是 `IsOrdₚ A`{.Agda}，所以它的第二分量就是所要的零化性。
<!--ja-->
**補題** (`nullIsOrd`{.Agda}) 集合 `A`{.Agda} に対し、`A`{.Agda} が順序数であることはレベル `ℓ`{.Agda} について零化的である。条件を直接確かめる代わりに、零化命題を生み出す `Connectives`{.Agda} の結合子を用いて、零化命題から順序数の述語を組み立てる。推移性は `nullIsTransV`{.Agda} により零化的である。連言 `_∧_`{.Agda} は、`A`{.Agda} の推移性と全称量化 `∀[∶]-syntax`{.Agda} とを結ぶ。この全称量化は、集合 `x`{.Agda} について、`x ∈ˢ A`{.Agda} から `x`{.Agda} の推移性への含意 `_⇒_`{.Agda} を量化する。結果の第一成分は `IsOrdₚ A`{.Agda} そのものなので、その第二成分が求める零化性である。
<!--/-->

```agda
nullIsOrd : (A : S) → isNull ℓ (IsOrdₚ A)
nullIsOrd A = ((isTransVₚ A , nullIsTransV A)
  ∧ (∀[ x ∶ S ] ((x ∈ˢ A) ⇒ (isTransVₚ x , nullIsTransV x)))) .snd
  where open Connectives {ℓ} {ℓ-suc ℓ} using ( _∧_; _⇒_; ∀[∶]-syntax )
```

<!--en-->
## Zero and successors

Which constructions of the hierarchy produce ordinals? This section treats the empty set and the successor `sucV`{.Agda}, which adds a set to its own members; the next section treats unions.

The last section of the chapter compares [numerals]{.term-ref #numeral} through the order of their indices. For it we import the strict order `_<_`{.Agda} of the natural numbers, the step `≤-suc`{.Agda}, which turns `m < n`{.Agda} into `m < suc n`{.Agda}, and the trichotomy `_≟_`{.Agda}, whose result type `Trichotomy`{.Agda} has the three constructors `lt`{.Agda}, `eq`{.Agda} and `gt`{.Agda}.
<!--zh-->
## 零与后继

累积层级的哪些构造产生序数？本节处理空集与后继 `sucV`{.Agda}，后者把一个集合加入它自己的元素之中；下一节处理并。

本章最后一节借助序号的次序来比较[数码]{.term-ref #numeral}。为此我们导入自然数的严格序 `_<_`{.Agda}、把 `m < n`{.Agda} 变为 `m < suc n`{.Agda} 的一步 `≤-suc`{.Agda}，以及三分律 `_≟_`{.Agda}；它的结果类型 `Trichotomy`{.Agda} 有三个构造子 `lt`{.Agda}、`eq`{.Agda} 与 `gt`{.Agda}。
<!--ja-->
## 零と後者

累積階層のどの構成が順序数を生むだろうか。この節では空集合と、集合を自身の要素に加える後者 `sucV`{.Agda} を扱い、和集合は次の節で扱う。

本章の最後の節では、[数項]{.term-ref #numeral}を添字の順序によって比べる。そのために、自然数の狭義の順序 `_<_`{.Agda}、`m < n`{.Agda} を `m < suc n`{.Agda} に変える一歩 `≤-suc`{.Agda}、そして三分律 `_≟_`{.Agda} を導入する。三分律の結果の型 `Trichotomy`{.Agda} は三つの構成子 `lt`{.Agda}、`eq`{.Agda}、`gt`{.Agda} をもつ。
<!--/-->

```agda
open import Cubical.Data.Nat.Order using ( _<_; ≤-suc; _≟_; lt; eq; gt; Trichotomy )
```

<!--en-->
**Lemma** (`∅-ord`{.Agda}) The empty set is an ordinal. It is transitive by `∅-trans`{.Agda}, and its members need no proof of transitivity, because `∅-empty`{.Agda} refutes every membership `x ∈ᵗ ∅`{.Agda}.
<!--zh-->
**引理** (`∅-ord`{.Agda}) 空集是序数。它由 `∅-trans`{.Agda} 是传递的；它的元素无需传递性证明，因为 `∅-empty`{.Agda} 反驳每个成员关系 `x ∈ᵗ ∅`{.Agda}。
<!--ja-->
**補題** (`∅-ord`{.Agda}) 空集合は順序数である。`∅-trans`{.Agda} により推移的であり、`∅-empty`{.Agda} がどの帰属 `x ∈ᵗ ∅`{.Agda} も反駁するので、要素の推移性を証明する必要はない。
<!--/-->

```agda
∅-ord : IsOrd ∅
∅-ord = ∅-trans , (λ x x∈∅ → ⊥₀-rec (∅-empty x x∈∅))
```

<!--en-->
**Lemma** (`suc-ord`{.Agda}) For every ordinal `A`{.Agda}, the successor `sucV A`{.Agda} is an ordinal.
<!--zh-->
**引理** (`suc-ord`{.Agda}) 给定序数 `A`{.Agda}，后继 `sucV A`{.Agda} 是序数。
<!--ja-->
**補題** (`suc-ord`{.Agda}) 順序数 `A`{.Agda} に対し、その後者 `sucV A`{.Agda} は順序数である。
<!--/-->

```agda
suc-ord : ∀ {A} → IsOrd A → IsOrd (sucV A)
```

<!--en-->
**Proof** The ordinal `A`{.Agda} is given by its transitivity `Atr`{.Agda} and the transitivity `Amem`{.Agda} of its members. We prove the two components for `sucV A`{.Agda}: its transitivity `trans-sucV`{.Agda} and the transitivity `mem-sucV`{.Agda} of its members.
<!--zh-->
**证明** 序数 `A`{.Agda} 由它的传递性 `Atr`{.Agda} 与其元素的传递性 `Amem`{.Agda} 给出。我们对 `sucV A`{.Agda} 证明两个分量：它的传递性 `trans-sucV`{.Agda}，以及其元素的传递性 `mem-sucV`{.Agda}。
<!--ja-->
**証明** 順序数 `A`{.Agda} は、その推移性 `Atr`{.Agda} と要素の推移性 `Amem`{.Agda} で与えられる。`sucV A`{.Agda} について二つの成分、すなわち推移性 `trans-sucV`{.Agda} と要素の推移性 `mem-sucV`{.Agda} を示す。
<!--/-->

```agda
suc-ord {A} (Atr , Amem) = trans-sucV , mem-sucV
  where
  trans-sucV : isTransV (sucV A)
```

<!--en-->
Let `y∈x`{.Agda} and `x∈suc`{.Agda} be given; the goal is `y ∈ᵗ sucV A`{.Agda}. By `∈sucV→`{.Agda}, `x`{.Agda} belongs to `A`{.Agda} or equals `A`{.Agda}, in the sense of the sheaf existential. The goal is a membership, hence null, so `rec♯`{.Agda} lets us split the two cases with `⊎-rec`{.Agda}. If `x`{.Agda} belongs to `A`{.Agda}, then `Atr`{.Agda} puts `y`{.Agda} in `A`{.Agda}. If `x ≡ A`{.Agda}, then transporting `y∈x`{.Agda} along this path gives `y ∈ᵗ A`{.Agda}. In both cases `∈sucV-inl`{.Agda} moves `y`{.Agda} into the successor.
<!--zh-->
设给定 `y∈x`{.Agda} 与 `x∈suc`{.Agda}；目标是 `y ∈ᵗ sucV A`{.Agda}。由 `∈sucV→`{.Agda}，在层化存在量化的意义下，`x`{.Agda} 属于 `A`{.Agda} 或等于 `A`{.Agda}。目标是成员关系，因而是零化命题，所以 `rec♯`{.Agda} 允许我们用 `⊎-rec`{.Agda} 分两种情形。若 `x`{.Agda} 属于 `A`{.Agda}，则 `Atr`{.Agda} 把 `y`{.Agda} 放进 `A`{.Agda}。若 `x ≡ A`{.Agda}，则沿这条路径传输 `y∈x`{.Agda}，得到 `y ∈ᵗ A`{.Agda}。两种情形下，`∈sucV-inl`{.Agda} 都把 `y`{.Agda} 移入后继。
<!--ja-->
`y∈x`{.Agda} と `x∈suc`{.Agda} が与えられたとする。ゴールは `y ∈ᵗ sucV A`{.Agda} である。`∈sucV→`{.Agda} により、層化存在量化の意味で、`x`{.Agda} は `A`{.Agda} に属するか `A`{.Agda} に等しい。ゴールは帰属なので零化命題であり、`rec♯`{.Agda} により `⊎-rec`{.Agda} で二つの場合に分けられる。`x`{.Agda} が `A`{.Agda} に属するなら、`Atr`{.Agda} が `y`{.Agda} を `A`{.Agda} に入れる。`x ≡ A`{.Agda} なら、このパスに沿って `y∈x`{.Agda} を輸送すると `y ∈ᵗ A`{.Agda} が得られる。どちらの場合も `∈sucV-inl`{.Agda} が `y`{.Agda} を後者へ移す。
<!--/-->

```agda
  trans-sucV {x} {y} y∈x x∈suc = rec♯ ((y ∈ˢ sucV A) .fst) ((y ∈ˢ sucV A) .snd)
    (⊎-rec (λ x∈A → ∈sucV-inl (Atr y∈x x∈A))
           (λ x≡A → ∈sucV-inl (subst (y ∈ᵗ_) x≡A y∈x)))
    (∈sucV→ x∈suc)
```

<!--en-->
It remains to show that every member `x`{.Agda} of `sucV A`{.Agda} is transitive. The goal `isTransV x`{.Agda} is null by `nullIsTransV`{.Agda}, so `rec♯`{.Agda} again splits the result of `∈sucV→`{.Agda}. If `x`{.Agda} belongs to `A`{.Agda}, then `Amem`{.Agda} makes it transitive. If `x ≡ A`{.Agda}, then the transitivity `Atr`{.Agda} of `A`{.Agda} is transported back along this path.
<!--zh-->
接下来要证明 `sucV A`{.Agda} 的每个元素 `x`{.Agda} 都传递。目标 `isTransV x`{.Agda} 由 `nullIsTransV`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 再次拆分 `∈sucV→`{.Agda} 的结果。若 `x`{.Agda} 属于 `A`{.Agda}，则 `Amem`{.Agda} 说明它传递。若 `x ≡ A`{.Agda}，则把 `A`{.Agda} 的传递性 `Atr`{.Agda} 沿这条路径反向传输。
<!--ja-->
あとは `sucV A`{.Agda} の各要素 `x`{.Agda} が推移的であることを示せばよい。ゴール `isTransV x`{.Agda} は `nullIsTransV`{.Agda} により零化命題なので、`rec♯`{.Agda} で再び `∈sucV→`{.Agda} の結果を場合分けする。`x`{.Agda} が `A`{.Agda} に属するなら、`Amem`{.Agda} により推移的である。`x ≡ A`{.Agda} なら、`A`{.Agda} の推移性 `Atr`{.Agda} をこのパスに沿って逆向きに輸送する。
<!--/-->

```agda
  mem-sucV : (x : S) → x ∈ᵗ sucV A → isTransV x
  mem-sucV x x∈suc = rec♯ (isTransVₚ x) (nullIsTransV x)
    (⊎-rec (λ x∈A → Amem x x∈A)
           (λ x≡A → subst isTransV (sym x≡A) Atr))
    (∈sucV→ x∈suc)
```

<!--en-->
## Unions and bounds

Unions of small families give the remaining constructions. The union of a small family of ordinals is an ordinal, and replacing each member of the family by its successor gives an ordinal to which every member belongs.

**Lemma** (`setUnion-ord`{.Agda}) For a small family `f`{.Agda} of ordinals, indexed by `X`{.Agda}, the union `⋃ᶠ X f`{.Agda} is an ordinal.
<!--zh-->
## 并与上界

其余的构造来自小族之并。序数小族的并是序数；把族中每个序数换成它的后继，所得之并是一个序数，族中每个序数都属于它。

**引理** (`setUnion-ord`{.Agda}) 给定以 `X`{.Agda} 为索引的序数小族 `f`{.Agda}，并 `⋃ᶠ X f`{.Agda} 是序数。
<!--ja-->
## 和集合と上界

残りの構成は小さな族の和集合から得られる。順序数の小さな族の和集合は順序数であり、族の各順序数をその後者に置き換えると、族のどの順序数もそこに属するような順序数が得られる。

**補題** (`setUnion-ord`{.Agda}) `X`{.Agda} で添字づけられた順序数の小さな族 `f`{.Agda} に対し、和集合 `⋃ᶠ X f`{.Agda} は順序数である。
<!--/-->

```agda
setUnion-ord : (X : Type ℓ) (f : X → S) → ((x : X) → IsOrd (f x))
             → IsOrd (⋃ᶠ X f)
```

<!--en-->
**Proof** The transitivity of the union is `setUnion-trans`{.Agda}, applied to the first components of the ordinals `f x`{.Agda}. The transitivity of its members is `memTr`{.Agda}.
<!--zh-->
**证明** 并的传递性就是把 `setUnion-trans`{.Agda} 用于各序数 `f x`{.Agda} 的第一分量。其元素的传递性由 `memTr`{.Agda} 给出。
<!--ja-->
**証明** 和集合の推移性は、各順序数 `f x`{.Agda} の第一成分に `setUnion-trans`{.Agda} を適用したものである。要素の推移性は `memTr`{.Agda} が与える。
<!--/-->

```agda
setUnion-ord X f hf = setUnion-trans X f (λ x → hf x .fst) , memTr
  where
```

<!--en-->
Let `z∈⋃`{.Agda} say that `z`{.Agda} belongs to the union. The goal `isTransV z`{.Agda} is null by `nullIsTransV`{.Agda}, so after `⋃ᶠ→`{.Agda}, `rec♯`{.Agda} lets us use a pair `t`{.Agda} of an index `x`{.Agda} and a membership `z ∈ᵗ f x`{.Agda}. The second component of the ordinal `f x`{.Agda} then makes `z`{.Agda} transitive.
<!--zh-->
设 `z∈⋃`{.Agda} 表示 `z`{.Agda} 属于并集。目标 `isTransV z`{.Agda} 由 `nullIsTransV`{.Agda} 是零化命题，所以在 `⋃ᶠ→`{.Agda} 之后，`rec♯`{.Agda} 允许我们使用由索引 `x`{.Agda} 与成员关系证明 `z ∈ᵗ f x`{.Agda} 组成的对 `t`{.Agda}。序数 `f x`{.Agda} 的第二分量随即说明 `z`{.Agda} 传递。
<!--ja-->
`z∈⋃`{.Agda} が、`z`{.Agda} が和集合に属することを表すとする。ゴール `isTransV z`{.Agda} は `nullIsTransV`{.Agda} により零化命題なので、`⋃ᶠ→`{.Agda} のあと `rec♯`{.Agda} により、添字 `x`{.Agda} と帰属 `z ∈ᵗ f x`{.Agda} の対 `t`{.Agda} を使える。順序数 `f x`{.Agda} の第二成分により、`z`{.Agda} は推移的である。
<!--/-->

```agda
  memTr : (z : S) → z ∈ᵗ ⋃ᶠ X f → isTransV z
  memTr z z∈⋃ = rec♯ (isTransVₚ z) (nullIsTransV z)
    (λ t → hf (t .fst) .snd z (t .snd)) (⋃ᶠ→ z∈⋃)
```

<!--en-->
Is there one ordinal to which every ordinal of a small family belongs, and can it be given as data rather than as a sheaf existential?

**Theorem** (`boundingOrd`{.Agda}) For a small family `f`{.Agda} of ordinals, indexed by `X`{.Agda}, there is an ordinal `β`{.Agda} with `f x ∈ᵗ β`{.Agda} for every `x : X`{.Agda}. The result is a dependent pair, so the bound `β`{.Agda} is constructed.
<!--zh-->
是否存在一个序数，使小族中的每个序数都属于它？这个序数能否作为数据给出，而不是作为层化存在量化？

**定理** (`boundingOrd`{.Agda}) 给定以 `X`{.Agda} 为索引的序数小族 `f`{.Agda}，存在序数 `β`{.Agda}，使对每个 `x : X`{.Agda} 都有 `f x ∈ᵗ β`{.Agda}。结果是依值对，所以上界 `β`{.Agda} 是构造出来的。
<!--ja-->
小さな族のどの順序数も属するような一つの順序数はあるだろうか。しかもその順序数を、層化存在量化ではなくデータとして与えられるだろうか。

**定理** (`boundingOrd`{.Agda}) `X`{.Agda} で添字づけられた順序数の小さな族 `f`{.Agda} に対し、各 `x : X`{.Agda} について `f x ∈ᵗ β`{.Agda} となる順序数 `β`{.Agda} が存在する。結果は依存対なので、上界 `β`{.Agda} は構成される。
<!--/-->

```agda
boundingOrd : (X : Type ℓ) (f : X → S) → ((x : X) → IsOrd (f x))
            → Σ[ β ∶ S ] (IsOrd β × ((x : X) → f x ∈ᵗ β))
```

<!--en-->
**Proof** The bound is the union of the successors of the members of the family. It is the first component `β`{.Agda}, and `ordβ`{.Agda} and `memβ`{.Agda} prove its two properties.
<!--zh-->
**证明** 上界取族中各集合的后继之并。它是第一分量 `β`{.Agda}，`ordβ`{.Agda} 与 `memβ`{.Agda} 证明它的两条性质。
<!--ja-->
**証明** 上界は、族の各集合の後者の和集合である。それが第一成分 `β`{.Agda} であり、`ordβ`{.Agda} と `memβ`{.Agda} がその二つの性質を示す。
<!--/-->

```agda
boundingOrd X f hf = β , (ordβ , memβ)
  where
```

<!--en-->
The family `g`{.Agda} replaces each ordinal `f x`{.Agda} by its successor.
<!--zh-->
族 `g`{.Agda} 把每个序数 `f x`{.Agda} 换成它的后继。
<!--ja-->
族 `g`{.Agda} は、各順序数 `f x`{.Agda} をその後者 `sucV (f x)`{.Agda} に置き換える。
<!--/-->

```agda
  g : X → S
  g x = sucV (f x)
```

<!--en-->
The bound `β`{.Agda} is the union of `g`{.Agda}.
<!--zh-->
上界 `β`{.Agda} 是 `g`{.Agda} 的并。
<!--ja-->
上界 `β`{.Agda} は `g`{.Agda} の和集合である。
<!--/-->

```agda
  β : S
  β = ⋃ᶠ X g
```

<!--en-->
It is an ordinal by `setUnion-ord`{.Agda}, because each `g x`{.Agda} is an ordinal by `suc-ord`{.Agda}.
<!--zh-->
由 `setUnion-ord`{.Agda}，它是序数，因为每个 `g x`{.Agda} 由 `suc-ord`{.Agda} 是序数。
<!--ja-->
各 `g x`{.Agda} が `suc-ord`{.Agda} により順序数なので、`β`{.Agda} は `setUnion-ord`{.Agda} により順序数である。
<!--/-->

```agda
  ordβ : IsOrd β
  ordβ = setUnion-ord X g (λ x → suc-ord (hf x))
```

<!--en-->
Each `f x`{.Agda} belongs to `g x`{.Agda} by `self∈sucV`{.Agda}, and hence to the union by `⋃ᶠ←`{.Agda}, with the index `x`{.Agda} itself.
<!--zh-->
每个 `f x`{.Agda} 由 `self∈sucV`{.Agda} 属于 `g x`{.Agda}，因而以 `x`{.Agda} 本身为索引，由 `⋃ᶠ←`{.Agda} 属于并集。
<!--ja-->
各 `f x`{.Agda} は `self∈sucV`{.Agda} により `g x`{.Agda} に属し、したがって添字 `x`{.Agda} 自身を使って `⋃ᶠ←`{.Agda} により和集合に属する。
<!--/-->

```agda
  memβ : (x : X) → f x ∈ᵗ β
  memβ x = ⋃ᶠ← ∣ x , self∈sucV (f x) ∣♯
```

<!--en-->
**Lemma** (`bound2`{.Agda}) Two ordinals `σ₁`{.Agda} and `σ₂`{.Agda} have a common bound: an ordinal `β`{.Agda} with `σ₁ ∈ᵗ β`{.Agda} and `σ₂ ∈ᵗ β`{.Agda}.
<!--zh-->
**引理** (`bound2`{.Agda}) 两个序数 `σ₁`{.Agda} 与 `σ₂`{.Agda} 有共同的上界：存在序数 `β`{.Agda}，使 `σ₁ ∈ᵗ β`{.Agda} 且 `σ₂ ∈ᵗ β`{.Agda}。
<!--ja-->
**補題** (`bound2`{.Agda}) 二つの順序数 `σ₁`{.Agda} と `σ₂`{.Agda} は共通の上界をもつ。すなわち `σ₁ ∈ᵗ β`{.Agda} かつ `σ₂ ∈ᵗ β`{.Agda} となる順序数 `β`{.Agda} がある。
<!--/-->

```agda
bound2 : (σ₁ σ₂ : S) → IsOrd σ₁ → IsOrd σ₂
       → Σ[ β ∶ S ] (IsOrd β × (σ₁ ∈ᵗ β) × (σ₂ ∈ᵗ β))
```

<!--en-->
**Proof** We apply `boundingOrd`{.Agda} to a family with two members. Its index type is `Bool`{.Agda} lifted to level `ℓ`{.Agda}, so the family is small. The result `r`{.Agda} gives the bound and its ordinality, and its memberships at `lift true`{.Agda} and `lift false`{.Agda} are the two memberships required.
<!--zh-->
**证明** 把 `boundingOrd`{.Agda} 用于只含两个集合的族。它的索引类型是提升到等级 `ℓ`{.Agda} 的 `Bool`{.Agda}，所以这个族是小族。结果 `r`{.Agda} 给出上界及其为序数的证明，它在 `lift true`{.Agda} 与 `lift false`{.Agda} 处的成员关系就是所需的两个成员关系。
<!--ja-->
**証明** 二つの集合からなる族に `boundingOrd`{.Agda} を適用する。その添字型はレベル `ℓ`{.Agda} に持ち上げた `Bool`{.Agda} なので、族は小さい。結果 `r`{.Agda} が上界とそれが順序数であることを与え、`lift true`{.Agda} と `lift false`{.Agda} での帰属が求める二つの帰属である。
<!--/-->

```agda
bound2 σ₁ σ₂ o₁ o₂ =
  r .fst , (r .snd .fst , r .snd .snd (lift true) , r .snd .snd (lift false))
  where
```

<!--en-->
The family `f`{.Agda} takes the value `σ₁`{.Agda} at `lift true`{.Agda} and `σ₂`{.Agda} at `lift false`{.Agda}.
<!--zh-->
族 `f`{.Agda} 在 `lift true`{.Agda} 处取值 `σ₁`{.Agda}，在 `lift false`{.Agda} 处取值 `σ₂`{.Agda}。
<!--ja-->
族 `f`{.Agda} は `lift true`{.Agda} で `σ₁`{.Agda} を、`lift false`{.Agda} で `σ₂`{.Agda} をとる。
<!--/-->

```agda
  f : Lift {ℓ-zero} {ℓ} Bool → S
  f (lift true)  = σ₁
  f (lift false) = σ₂
```

<!--en-->
Its values are ordinals by the hypotheses `o₁`{.Agda} and `o₂`{.Agda}.
<!--zh-->
由假设 `o₁`{.Agda} 与 `o₂`{.Agda}，它的取值都是序数。
<!--ja-->
その値は、仮定 `o₁`{.Agda} と `o₂`{.Agda} により順序数である。
<!--/-->

```agda
  fo : (b : Lift {ℓ-zero} {ℓ} Bool) → IsOrd (f b)
  fo (lift true)  = o₁
  fo (lift false) = o₂
```

<!--en-->
The result `r`{.Agda} is `boundingOrd`{.Agda} applied to `f`{.Agda} and `fo`{.Agda}.
<!--zh-->
结果 `r`{.Agda} 是把 `boundingOrd`{.Agda} 用于 `f`{.Agda} 与 `fo`{.Agda} 所得。
<!--ja-->
結果 `r`{.Agda} は、`boundingOrd`{.Agda} を `f`{.Agda} と `fo`{.Agda} に適用したものである。
<!--/-->

```agda
  r : Σ[ β ∶ S ] (IsOrd β × ((b : Lift Bool) → f b ∈ᵗ β))
  r = boundingOrd (Lift {ℓ-zero} {ℓ} Bool) f fo
```

<!--en-->
## Members of ordinals

The constructions so far build larger ordinals from smaller ones. In the other direction, is a member of an ordinal again an ordinal? Both conditions of `IsOrd`{.Agda} pass to members.

**Lemma** (`mem-ord`{.Agda}) For an ordinal `A`{.Agda} and a member `x`{.Agda} of `A`{.Agda}, `x`{.Agda} is an ordinal. Its transitivity is `Amem x x∈A`{.Agda}. A member `y`{.Agda} of `x`{.Agda} belongs to `A`{.Agda} by the transitivity `Atr`{.Agda} of `A`{.Agda}, so `Amem`{.Agda} makes `y`{.Agda} transitive as well.
<!--zh-->
## 序数的元素

上面的构造都由较小的序数得到较大的序数。反过来，序数的元素是否仍是序数？`IsOrd`{.Agda} 的两个条件都传给元素。

**引理** (`mem-ord`{.Agda}) 给定序数 `A`{.Agda} 及其元素 `x`{.Agda}，`x`{.Agda} 是序数。它的传递性是 `Amem x x∈A`{.Agda}。`x`{.Agda} 的元素 `y`{.Agda} 由 `A`{.Agda} 的传递性 `Atr`{.Agda} 属于 `A`{.Agda}，所以 `Amem`{.Agda} 也说明 `y`{.Agda} 传递。
<!--ja-->
## 順序数の要素

ここまでの構成は、小さな順序数から大きな順序数を作る。逆向きに、順序数の要素はまた順序数だろうか。`IsOrd`{.Agda} の二つの条件はどちらも要素に受け継がれる。

**補題** (`mem-ord`{.Agda}) 順序数 `A`{.Agda} とその要素 `x`{.Agda} に対し、`x`{.Agda} は順序数である。その推移性は `Amem x x∈A`{.Agda} である。`x`{.Agda} の要素 `y`{.Agda} は `A`{.Agda} の推移性 `Atr`{.Agda} により `A`{.Agda} に属するので、`Amem`{.Agda} により `y`{.Agda} も推移的である。
<!--/-->

```agda
mem-ord : ∀ {A} → IsOrd A → (x : S) → x ∈ᵗ A → IsOrd x
mem-ord {A} (Atr , Amem) x x∈A =
  Amem x x∈A , (λ y y∈x → Amem y (Atr y∈x x∈A))
```

<!--en-->
## Finite ordinals and ω

Each [numeral]{.term-ref #numeral} is built from the empty set by successors, so the closure results above make it an ordinal. The set `ω`{.Agda} is indexed by the natural numbers, and by `ω→`{.Agda} its members are [numerals]{.term-ref #numeral} in the sense of the sheaf existential. Its transitivity therefore reduces to a question about [numerals]{.term-ref #numeral}: does every member of a [numeral]{.term-ref #numeral} lie in `ω`{.Agda}?

**Lemma** (`numeral-ord`{.Agda}) For every natural number `n`{.Agda}, the [numeral]{.term-ref #numeral} `# n`{.Agda} is an ordinal. The proof is by induction on `n`{.Agda}: `# 0`{.Agda} is `∅`{.Agda}, an ordinal by `∅-ord`{.Agda}, and `# (suc n)`{.Agda} is the successor of `# n`{.Agda}, an ordinal by `suc-ord`{.Agda}.
<!--zh-->
## 有限序数与 ω

每个[数码]{.term-ref #numeral}都由空集经后继得到，所以上面的封闭性结果说明它是序数。集合 `ω`{.Agda} 以自然数为索引，由 `ω→`{.Agda}，在层化存在量化的意义下，它的元素都是[数码]{.term-ref #numeral}。因此它的传递性归结为关于[数码]{.term-ref #numeral}的问题：[数码]{.term-ref #numeral}的每个元素是否都属于 `ω`{.Agda}？

**引理** (`numeral-ord`{.Agda}) 给定自然数 `n`{.Agda}，[数码]{.term-ref #numeral} `# n`{.Agda} 是序数。证明对 `n`{.Agda} 归纳：`# 0`{.Agda} 是 `∅`{.Agda}，由 `∅-ord`{.Agda} 是序数；`# (suc n)`{.Agda} 是 `# n`{.Agda} 的后继，由 `suc-ord`{.Agda} 是序数。
<!--ja-->
## 有限順序数と ω

各[数項]{.term-ref #numeral}は空集合から後者を繰り返して作られるので、上の閉性の結果により順序数である。集合 `ω`{.Agda} は自然数で添字づけられ、`ω→`{.Agda} により、層化存在量化の意味でその要素は[数項]{.term-ref #numeral}である。したがって `ω`{.Agda} の推移性は[数項]{.term-ref #numeral}についての問いに帰着する。[数項]{.term-ref #numeral}のどの要素も `ω`{.Agda} に属するだろうか。

**補題** (`numeral-ord`{.Agda}) 自然数 `n`{.Agda} に対し、[数項]{.term-ref #numeral} `# n`{.Agda} は順序数である。証明は `n`{.Agda} についての帰納法による。`# 0`{.Agda} は `∅`{.Agda} であり `∅-ord`{.Agda} により順序数である。`# (suc n)`{.Agda} は `# n`{.Agda} の後者であり `suc-ord`{.Agda} により順序数である。
<!--/-->

```agda
numeral-ord : (n : ℕ) → IsOrd (# n)
numeral-ord 0       = ∅-ord
numeral-ord (suc n) = suc-ord (numeral-ord n)
```

<!--en-->
**Lemma** (`#∈ω`{.Agda}) For every natural number `k`{.Agda}, the [numeral]{.term-ref #numeral} `# k`{.Agda} belongs to `ω`{.Agda}. The proof is `#-in-ω`{.Agda}.
<!--zh-->
**引理** (`#∈ω`{.Agda}) 给定自然数 `k`{.Agda}，[数码]{.term-ref #numeral} `# k`{.Agda} 属于 `ω`{.Agda}。证明就是 `#-in-ω`{.Agda}。
<!--ja-->
**補題** (`#∈ω`{.Agda}) 自然数 `k`{.Agda} に対し、[数項]{.term-ref #numeral} `# k`{.Agda} は `ω`{.Agda} に属する。証明は `#-in-ω`{.Agda} である。
<!--/-->

```agda
#∈ω : (k : ℕ) → (# k) ∈ᵗ ω
#∈ω = #-in-ω
```

<!--en-->
**Lemma** (`numeral-mem`{.Agda}) For every natural number `k`{.Agda}, every member `y`{.Agda} of `# k`{.Agda} belongs to `ω`{.Agda}.
<!--zh-->
**引理** (`numeral-mem`{.Agda}) 给定自然数 `k`{.Agda}，`# k`{.Agda} 的每个元素 `y`{.Agda} 都属于 `ω`{.Agda}。
<!--ja-->
**補題** (`numeral-mem`{.Agda}) 自然数 `k`{.Agda} に対し、`# k`{.Agda} のどの要素 `y`{.Agda} も `ω`{.Agda} に属する。
<!--/-->

```agda
numeral-mem : (k : ℕ) (y : S) → y ∈ᵗ (# k) → y ∈ᵗ ω
```

<!--en-->
**Proof** By induction on `k`{.Agda}. Nothing belongs to `# 0`{.Agda}, which is `∅`{.Agda}, so `∅-empty`{.Agda} refutes the hypothesis.
<!--zh-->
**证明** 对 `k`{.Agda} 归纳。`# 0`{.Agda} 就是 `∅`{.Agda}，没有任何集合属于它，所以 `∅-empty`{.Agda} 反驳假设。
<!--ja-->
**証明** `k`{.Agda} についての帰納法による。`# 0`{.Agda} は `∅`{.Agda} であり何も属さないので、`∅-empty`{.Agda} が仮定を反駁する。
<!--/-->

```agda
numeral-mem 0       y y∈ = ⊥₀-rec (∅-empty y y∈)
```

<!--en-->
A member `y`{.Agda} of `# (suc k)`{.Agda} belongs to `# k`{.Agda} or equals `# k`{.Agda}, by `∈sucV→`{.Agda} in the sense of the sheaf existential. The goal `y ∈ᵗ ω`{.Agda} is null, so `rec♯`{.Agda} lets us split the two cases with `⊎-rec`{.Agda}. In the first case the induction hypothesis applies. In the second, `#∈ω k`{.Agda}, transported along the path, gives the goal.
<!--zh-->
由 `∈sucV→`{.Agda}，在层化存在量化的意义下，`# (suc k)`{.Agda} 的元素 `y`{.Agda} 属于 `# k`{.Agda} 或等于 `# k`{.Agda}。目标 `y ∈ᵗ ω`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 允许我们用 `⊎-rec`{.Agda} 分两种情形。第一种情形用归纳假设。第二种情形，把 `#∈ω k`{.Agda} 沿路径传输，就得到目标。
<!--ja-->
`∈sucV→`{.Agda} により、層化存在量化の意味で、`# (suc k)`{.Agda} の要素 `y`{.Agda} は `# k`{.Agda} に属するか `# k`{.Agda} に等しい。ゴール `y ∈ᵗ ω`{.Agda} は零化命題なので、`rec♯`{.Agda} により `⊎-rec`{.Agda} で二つの場合に分けられる。第一の場合は帰納法の仮定を使う。第二の場合は、`#∈ω k`{.Agda} をパスに沿って輸送するとゴールが得られる。
<!--/-->

```agda
numeral-mem (suc k) y y∈ = rec♯ ((y ∈ˢ ω) .fst) ((y ∈ˢ ω) .snd)
  (⊎-rec (λ y∈#k → numeral-mem k y y∈#k)
         (λ y≡#k → subst (_∈ᵗ ω) (sym y≡#k) (#∈ω k)))
  (∈sucV→ y∈)
```

<!--en-->
**Lemma** (`ω-mem-ord`{.Agda}) Every member `y`{.Agda} of `ω`{.Agda} is an ordinal. By `ω→`{.Agda}, `y`{.Agda} is a [numeral]{.term-ref #numeral} in the sense of the sheaf existential. The goal `IsOrd y`{.Agda} is null by `nullIsOrd`{.Agda}, so `rec♯`{.Agda} lets us use a pair `t`{.Agda} of a natural number `n`{.Agda} and a path `y ≡ # n`{.Agda}. Then `numeral-ord n`{.Agda}, transported back along that path, proves the goal.
<!--zh-->
**引理** (`ω-mem-ord`{.Agda}) `ω`{.Agda} 的每个元素 `y`{.Agda} 都是序数。由 `ω→`{.Agda}，在层化存在量化的意义下，`y`{.Agda} 是[数码]{.term-ref #numeral}。目标 `IsOrd y`{.Agda} 由 `nullIsOrd`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 允许我们使用由自然数 `n`{.Agda} 与路径 `y ≡ # n`{.Agda} 组成的对 `t`{.Agda}。把 `numeral-ord n`{.Agda} 沿这条路径反向传输，就证明了目标。
<!--ja-->
**補題** (`ω-mem-ord`{.Agda}) `ω`{.Agda} のどの要素 `y`{.Agda} も順序数である。`ω→`{.Agda} により、層化存在量化の意味で、`y`{.Agda} は[数項]{.term-ref #numeral}である。ゴール `IsOrd y`{.Agda} は `nullIsOrd`{.Agda} により零化命題なので、`rec♯`{.Agda} により、自然数 `n`{.Agda} とパス `y ≡ # n`{.Agda} の対 `t`{.Agda} を使える。`numeral-ord n`{.Agda} をこのパスに沿って逆向きに輸送すると、ゴールが示される。
<!--/-->

```agda
ω-mem-ord : (y : S) → y ∈ᵗ ω → IsOrd y
ω-mem-ord y y∈ω = rec♯ (IsOrd y , isPropIsOrd y) (nullIsOrd y)
  (λ t → subst IsOrd (sym (t .snd)) (numeral-ord (t .fst)))
  (ω→ y∈ω)
```

<!--en-->
**Theorem** (`ω-ord`{.Agda}) The set `ω`{.Agda} is an ordinal.
<!--zh-->
**定理** (`ω-ord`{.Agda}) 集合 `ω`{.Agda} 是序数。
<!--ja-->
**定理** (`ω-ord`{.Agda}) 集合 `ω`{.Agda} は順序数である。
<!--/-->

```agda
ω-ord : IsOrd ω
```

<!--en-->
**Proof** The members of `ω`{.Agda} are transitive, because they are ordinals by `ω-mem-ord`{.Agda}. It remains to prove the transitivity `trans-ω`{.Agda} of `ω`{.Agda}.
<!--zh-->
**证明** `ω`{.Agda} 的元素都传递，因为由 `ω-mem-ord`{.Agda} 它们是序数。接下来要证明 `ω`{.Agda} 的传递性 `trans-ω`{.Agda}。
<!--ja-->
**証明** `ω`{.Agda} の要素は `ω-mem-ord`{.Agda} により順序数なので推移的である。あとは `ω`{.Agda} の推移性 `trans-ω`{.Agda} を示せばよい。
<!--/-->

```agda
ω-ord = trans-ω , (λ x x∈ω → ω-mem-ord x x∈ω .fst)
  where
  trans-ω : isTransV ω
```

<!--en-->
Let `y∈x`{.Agda} and `x∈ω`{.Agda} be given. By `ω→`{.Agda}, `x`{.Agda} is a [numeral]{.term-ref #numeral} in the sense of the sheaf existential, and the goal `y ∈ᵗ ω`{.Agda} is null, so `rec♯`{.Agda} gives a natural number `k`{.Agda} with `x ≡ # k`{.Agda}. Transport along this path turns `y∈x`{.Agda} into a membership of `y`{.Agda} in `# k`{.Agda}, and `numeral-mem`{.Agda} puts `y`{.Agda} in `ω`{.Agda}.
<!--zh-->
设给定 `y∈x`{.Agda} 与 `x∈ω`{.Agda}。由 `ω→`{.Agda}，在层化存在量化的意义下，`x`{.Agda} 是[数码]{.term-ref #numeral}；目标 `y ∈ᵗ ω`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 给出满足 `x ≡ # k`{.Agda} 的自然数 `k`{.Agda}。沿这条路径传输，把 `y∈x`{.Agda} 变成 `y`{.Agda} 属于 `# k`{.Agda} 的证明，`numeral-mem`{.Agda} 再把 `y`{.Agda} 放进 `ω`{.Agda}。
<!--ja-->
`y∈x`{.Agda} と `x∈ω`{.Agda} が与えられたとする。`ω→`{.Agda} により、層化存在量化の意味で `x`{.Agda} は[数項]{.term-ref #numeral}であり、ゴール `y ∈ᵗ ω`{.Agda} は零化命題なので、`rec♯`{.Agda} により `x ≡ # k`{.Agda} となる自然数 `k`{.Agda} が得られる。このパスに沿った輸送により `y∈x`{.Agda} は `y`{.Agda} の `# k`{.Agda} への帰属になり、`numeral-mem`{.Agda} が `y`{.Agda} を `ω`{.Agda} に入れる。
<!--/-->

```agda
  trans-ω {x} {y} y∈x x∈ω = rec♯ ((y ∈ˢ ω) .fst) ((y ∈ˢ ω) .snd)
    (λ t → numeral-mem (t .fst) y (subst (y ∈ᵗ_) (t .snd) y∈x))
    (ω→ x∈ω)
```

<!--en-->
## Membership between [numerals]{.term-ref #numeral}

By `#mono`{.Agda}, a smaller [numeral]{.term-ref #numeral} belongs to a larger one. Does the converse hold: if `# a`{.Agda} belongs to `# b`{.Agda}, must `a`{.Agda} be less than `b`{.Agda}? We first describe the members of a [numeral]{.term-ref #numeral}, then answer the question.

**Lemma** (`∈#-elim`{.Agda}) For a natural number `n`{.Agda}, a member `z`{.Agda} of `# n`{.Agda} is, in the sense of the sheaf existential, a [numeral]{.term-ref #numeral} `# m`{.Agda} with `m < n`{.Agda}.
<!--zh-->
## [数码]{.term-ref #numeral}之间的成员关系

由 `#mono`{.Agda}，较小的[数码]{.term-ref #numeral}属于较大的[数码]{.term-ref #numeral}。反过来是否成立：若 `# a`{.Agda} 属于 `# b`{.Agda}，`a`{.Agda} 是否一定小于 `b`{.Agda}？我们先刻画[数码]{.term-ref #numeral}的元素，再回答这个问题。

**引理** (`∈#-elim`{.Agda}) 给定自然数 `n`{.Agda}，在层化存在量化的意义下，`# n`{.Agda} 的元素 `z`{.Agda} 是满足 `m < n`{.Agda} 的[数码]{.term-ref #numeral} `# m`{.Agda}。
<!--ja-->
## [数項]{.term-ref #numeral}の間の帰属関係

`#mono`{.Agda} により、小さい[数項]{.term-ref #numeral}は大きい[数項]{.term-ref #numeral}に属する。逆は成り立つだろうか。すなわち、`# a`{.Agda} が `# b`{.Agda} に属するなら、`a`{.Agda} は `b`{.Agda} より小さいだろうか。まず[数項]{.term-ref #numeral}の要素を記述し、それからこの問いに答える。

**補題** (`∈#-elim`{.Agda}) 自然数 `n`{.Agda} に対し、層化存在量化の意味で、`# n`{.Agda} の要素 `z`{.Agda} は `m < n`{.Agda} を満たす[数項]{.term-ref #numeral} `# m`{.Agda} である。
<!--/-->

```agda
∈#-elim : (n : ℕ) (z : S) → z ∈ᵗ (# n)
        → ∥ Σ[ m ∶ ℕ ] ((m < n) × (z ≡ # m)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** By induction on `n`{.Agda}. Nothing belongs to `# 0`{.Agda}.
<!--zh-->
**证明** 对 `n`{.Agda} 归纳。没有任何集合属于 `# 0`{.Agda}。
<!--ja-->
**証明** `n`{.Agda} についての帰納法による。`# 0`{.Agda} には何も属さない。
<!--/-->

```agda
∈#-elim 0       z h = ⊥₀-rec (∅-empty z h)
```

<!--en-->
A member `z`{.Agda} of `# (suc n)`{.Agda} belongs to `# n`{.Agda} or equals `# n`{.Agda}, by `∈sucV→`{.Agda}. The goal is a sheaf existential, null by `null∥∥♯`{.Agda}, so `rec♯`{.Agda} lets us split the two cases. In the first, the induction hypothesis gives `m`{.Agda} with `m < n`{.Agda} and `z ≡ # m`{.Agda}, and `map♯`{.Agda} applies `≤-suc`{.Agda} to obtain `m < suc n`{.Agda}. In the second, `m`{.Agda} is `n`{.Agda} itself, and `n < suc n`{.Agda} holds by the pair `0 , refl`{.Agda}.
<!--zh-->
由 `∈sucV→`{.Agda}，`# (suc n)`{.Agda} 的元素 `z`{.Agda} 属于 `# n`{.Agda} 或等于 `# n`{.Agda}。目标是层化存在量化，由 `null∥∥♯`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 允许我们分两种情形。第一种情形，归纳假设给出满足 `m < n`{.Agda} 与 `z ≡ # m`{.Agda} 的 `m`{.Agda}，`map♯`{.Agda} 再用 `≤-suc`{.Agda} 得到 `m < suc n`{.Agda}。第二种情形，`m`{.Agda} 就是 `n`{.Agda} 本身，`n < suc n`{.Agda} 由对 `0 , refl`{.Agda} 成立。
<!--ja-->
`∈sucV→`{.Agda} により、`# (suc n)`{.Agda} の要素 `z`{.Agda} は `# n`{.Agda} に属するか `# n`{.Agda} に等しい。ゴールは層化存在量化で、`null∥∥♯`{.Agda} により零化命題なので、`rec♯`{.Agda} により二つの場合に分けられる。第一の場合、帰納法の仮定が `m < n`{.Agda} と `z ≡ # m`{.Agda} を満たす `m`{.Agda} を与え、`map♯`{.Agda} が `≤-suc`{.Agda} を適用して `m < suc n`{.Agda} を得る。第二の場合、`m`{.Agda} は `n`{.Agda} そのものであり、`n < suc n`{.Agda} は対 `0 , refl`{.Agda} で成り立つ。
<!--/-->

```agda
∈#-elim (suc n) z h = rec♯ ∥ Σ[ m ∶ ℕ ] ((m < suc n) × (z ≡ # m)) ∥♯ₚ[ ℓ ] (null∥∥♯ _)
  (⊎-rec (λ z∈#n → map♯ (λ t → t .fst , ≤-suc (t .snd .fst) , t .snd .snd) (∈#-elim n z z∈#n))
         (λ e → ∣ n , (0 , refl) , e ∣♯))
  (∈sucV→ h)
```

<!--en-->
**Lemma** (`#∈#-elim`{.Agda}) For natural numbers `a`{.Agda} and `b`{.Agda}, if `# a`{.Agda} belongs to `# b`{.Agda}, then `a < b`{.Agda}. The conclusion is the order itself, not a sheaf existential, because trichotomy decides the order of natural numbers.
<!--zh-->
**引理** (`#∈#-elim`{.Agda}) 给定自然数 `a`{.Agda} 与 `b`{.Agda}，若 `# a`{.Agda} 属于 `# b`{.Agda}，则 `a < b`{.Agda}。结论是序关系本身，而不是层化存在量化，因为三分律能判定自然数的次序。
<!--ja-->
**補題** (`#∈#-elim`{.Agda}) 自然数 `a`{.Agda} と `b`{.Agda} に対し、`# a`{.Agda} が `# b`{.Agda} に属するなら `a < b`{.Agda} である。自然数の順序は三分律によって判定されるので、結論は層化存在量化ではなく順序そのものである。
<!--/-->

```agda
#∈#-elim : (a b : ℕ) → (# a) ∈ᵗ (# b) → a < b
```

<!--en-->
**Proof** We compare `a`{.Agda} and `b`{.Agda} by trichotomy and treat its three outcomes in `decide`{.Agda}.
<!--zh-->
**证明** 用三分律比较 `a`{.Agda} 与 `b`{.Agda}，并在 `decide`{.Agda} 中处理它的三种结果。
<!--ja-->
**証明** `a`{.Agda} と `b`{.Agda} を三分律で比べ、その三つの結果を `decide`{.Agda} で扱う。
<!--/-->

```agda
#∈#-elim a b h = decide (a ≟ b)
  where
  decide : Trichotomy a b → a < b
```

<!--en-->
If `a < b`{.Agda}, it is the goal. If `a ≡ b`{.Agda}, the hypothesis `h`{.Agda}, transported along the path, puts `# a`{.Agda} in itself, which `∈-irrefl`{.Agda} refutes. If `b < a`{.Agda}, then `# b`{.Agda} belongs to `# a`{.Agda} by `#mono`{.Agda}, and the transitivity of the ordinal `# a`{.Agda} turns `# a ∈ᵗ # b`{.Agda} and `# b ∈ᵗ # a`{.Agda} into `# a ∈ᵗ # a`{.Agda}, which `∈-irrefl`{.Agda} again refutes. Thus every outcome yields `a < b`{.Agda}.
<!--zh-->
若 `a < b`{.Agda}，它就是目标。若 `a ≡ b`{.Agda}，把假设 `h`{.Agda} 沿路径传输，就把 `# a`{.Agda} 放进它自身，这被 `∈-irrefl`{.Agda} 反驳。若 `b < a`{.Agda}，则由 `#mono`{.Agda} 有 `# b`{.Agda} 属于 `# a`{.Agda}，序数 `# a`{.Agda} 的传递性由 `# a ∈ᵗ # b`{.Agda} 与 `# b ∈ᵗ # a`{.Agda} 得到 `# a ∈ᵗ # a`{.Agda}，这又被 `∈-irrefl`{.Agda} 反驳。因此每种结果都给出 `a < b`{.Agda}。
<!--ja-->
`a < b`{.Agda} ならそれがゴールである。`a ≡ b`{.Agda} なら、仮定 `h`{.Agda} をパスに沿って輸送すると `# a`{.Agda} が自身に属することになり、`∈-irrefl`{.Agda} がこれを反駁する。`b < a`{.Agda} なら、`#mono`{.Agda} により `# b`{.Agda} は `# a`{.Agda} に属し、順序数 `# a`{.Agda} の推移性が `# a ∈ᵗ # b`{.Agda} と `# b ∈ᵗ # a`{.Agda} から `# a ∈ᵗ # a`{.Agda} を導くので、これも `∈-irrefl`{.Agda} が反駁する。したがって、どの結果からも `a < b`{.Agda} が得られる。
<!--/-->

```agda
  decide (lt a<b) = a<b
  decide (eq a≡b) = ⊥₀-rec (∈-irrefl (# a) (subst (λ k → # a ∈ᵗ # k) (sym a≡b) h))
  decide (gt b<a) = ⊥₀-rec (∈-irrefl (# a) (numeral-ord a .fst h (#mono b a b<a)))
```

<!--en-->
## Recap

A set is transitive when it contains the members of its members (`isTransV`{.Agda}), and an ordinal is a transitive set whose members are transitive (`IsOrd`{.Agda}); both are null propositions (`nullIsTransV`{.Agda}, `nullIsOrd`{.Agda}). The empty set, successors and unions of small families of ordinals are ordinals (`∅-ord`{.Agda}, `suc-ord`{.Agda}, `setUnion-ord`{.Agda}), and every small family of ordinals has an ordinal bound given as data (`boundingOrd`{.Agda}, `bound2`{.Agda}). Members of ordinals are ordinals (`mem-ord`{.Agda}). The [numerals]{.term-ref #numeral} and `ω`{.Agda} are ordinals (`numeral-ord`{.Agda}, `ω-ord`{.Agda}), and membership between [numerals]{.term-ref #numeral} reflects the order of their indices (`∈#-elim`{.Agda}, `#∈#-elim`{.Agda}). Thus, because membership in the hierarchy is already extensional and well-founded, transitivity of a set and of its members suffices for the ordinals to have their usual closure properties. The next chapter measures every set by an ordinal, defined by recursion on membership.
<!--zh-->
## 小结

若集合包含其元素的元素，它就是传递的 (`isTransV`{.Agda})；序数是元素都传递的传递集 (`IsOrd`{.Agda})；二者都是零化命题 (`nullIsTransV`{.Agda}、`nullIsOrd`{.Agda})。空集、后继以及序数小族之并都是序数 (`∅-ord`{.Agda}、`suc-ord`{.Agda}、`setUnion-ord`{.Agda})，每个序数小族都有作为数据给出的序数上界 (`boundingOrd`{.Agda}、`bound2`{.Agda})。序数的元素是序数 (`mem-ord`{.Agda})。[数码]{.term-ref #numeral}与 `ω`{.Agda} 都是序数 (`numeral-ord`{.Agda}、`ω-ord`{.Agda})，[数码]{.term-ref #numeral}之间的成员关系反映其序号的次序 (`∈#-elim`{.Agda}、`#∈#-elim`{.Agda})。因此，由于累积层级的成员关系本来就是外延的、良基的，只要集合本身及其元素都传递，序数就具有通常的封闭性质。下一章用由成员关系递归定义的序数来度量每个集合。
<!--ja-->
## まとめ

集合が推移的である (`isTransV`{.Agda}) とは、要素の要素を含むことであり、順序数 (`IsOrd`{.Agda}) とは要素がすべて推移的であるような推移的集合である。どちらも零化命題である (`nullIsTransV`{.Agda}、`nullIsOrd`{.Agda})。空集合、後者、順序数の小さな族の和集合は順序数であり (`∅-ord`{.Agda}、`suc-ord`{.Agda}、`setUnion-ord`{.Agda})、順序数の小さな族はすべて、データとして与えられる順序数の上界をもつ (`boundingOrd`{.Agda}、`bound2`{.Agda})。順序数の要素は順序数である (`mem-ord`{.Agda})。[数項]{.term-ref #numeral}と `ω`{.Agda} は順序数であり (`numeral-ord`{.Agda}、`ω-ord`{.Agda})、[数項]{.term-ref #numeral}の間の帰属関係は添字の順序を反映する (`∈#-elim`{.Agda}、`#∈#-elim`{.Agda})。したがって、累積階層の帰属関係がもともと外延的かつ整礎的であるため、集合自身とその要素が推移的であるだけで、順序数は通常の閉性をもつ。次章では、帰属関係に沿った再帰で定義される順序数によって、すべての集合を測る。
<!--/-->
