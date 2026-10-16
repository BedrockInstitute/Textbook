```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Von Neumann rank
<!--zh-->
# Von Neumann 秩
<!--ja-->
# von Neumann 階数
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
Membership in the hierarchy is well-founded: every set is formed from its elements, and they from theirs. Can this order of formation be measured by ordinals? For each set we look for an ordinal that has the ordinals of all its elements as members. It should also be included in every other ordinal with this property. Recursion along membership provides it: the ordinal of a set is the union of the successors of the ordinals of its elements. This ordinal is called the [rank]{.term-intro #rank} of the set.

We define the rank `rank`{.Agda} by recursion on membership and show that it increases along membership and takes ordinal values. We then bound it by every ordinal above the ranks of the elements, and finally show that an ordinal is its own rank.

The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
累积层级中的成员关系是良基的：每个集合都由它的元素形成，这些元素又由它们自己的元素形成。能否用序数来度量这种形成的先后？我们希望为每个集合找到一个序数，它以该集合全体元素的序数为元素，并且包含于具有这一性质的其他任何序数。沿成员关系的递归给出这样的序数：集合的序数是其各元素的序数的后继之并。这个序数称为该集合的[秩]{.term-intro #rank}。

我们先沿成员关系递归地定义秩 `rank`{.Agda}，再证明秩沿成员关系递增、取值为序数，并且凡是以某集合各元素之秩为元素的序数都包含该集合的秩；最后证明序数的秩就是它自身。

本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
累積階層の帰属関係は整礎である。どの集合もその要素から作られ、その要素はさらにそれぞれの要素から作られる。この作られる順序を順序数で測れるだろうか。各集合に対し、その全要素の順序数を要素としてもち、しかもこの性質をもつ他のどの順序数にも含まれる順序数を求める。帰属関係に沿った再帰がそれを与える。集合の順序数は、その各要素の順序数の後者の和集合である。この順序数を集合の[階数]{.term-intro #rank}と呼ぶ。

まず階数 `rank`{.Agda} を帰属関係に沿った再帰で定義する。次に、階数が帰属関係に沿って増大すること、その値が順序数であること、集合の各要素の階数を要素とする順序数はどれもその集合の階数を含むことを示す。最後に、順序数の階数がそれ自身であることを示す。

本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module V.Rank {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( isNull; ∣_∣♯; rec♯; Ω♯⁺≡ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sep; trunc; 𝒮̃ᵥ; isSheafV♯; extensionalV; ∈-rec; ∈-rec-eq; ∈-induction )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( ⋃ᶠ; ⋃ᶠ→; ⋃ᶠ←; sucV; ∈sucV→; self∈sucV )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; IsOrdₚ; nullIsOrd; suc-ord; setUnion-ord; mem-ord )
```

<!--en-->
## Rank by recursion on membership

As in the chapter on ordinals, we open the structure `𝒮̃ᵥ`{.Agda} of the hierarchy, whose carrier `S`{.Agda} is `V♯`{.Agda} itself, and write `x ∈ᵗ y`{.Agda} for membership. It is the underlying type of the membership truth value, a null proposition at level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
## 沿成员关系递归定义秩

与序数一章一样，我们打开累积层级的结构 `𝒮̃ᵥ`{.Agda}，其载体 `S`{.Agda} 就是 `V♯`{.Agda} 本身，并用 `x ∈ᵗ y`{.Agda} 表示成员关系。它是成员关系真值的底层类型，而这个真值是等级 `ℓ-suc ℓ`{.Agda} 上的零化命题。
<!--ja-->
## 帰属関係に沿った再帰による階数

順序数の章と同様に、累積階層の構造 `𝒮̃ᵥ`{.Agda} を開く。その台 `S`{.Agda} は `V♯`{.Agda} 自身である。帰属は `x ∈ᵗ y`{.Agda} と書く。これは帰属の真理値の基礎型であり、その真理値はレベル `ℓ-suc ℓ`{.Agda} の零化命題である。
<!--/-->

```agda
open ZFStructure 𝒮̃ᵥ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
One step of the recursion takes a set `x`{.Agda} and the values already assigned to its elements, and forms the union of their successors. The union `⋃ᶠ`{.Agda} is indexed by a type at level `ℓ`{.Agda}, while the elements of `x`{.Agda}, collected as `Σ[ y ∶ S ] (y ∈ᵗ x)`{.Agda}, form a type at level `ℓ-suc ℓ`{.Agda}. The canonical presentation `⟪ x ⟫`{.Agda} indexes the same elements at level `ℓ`{.Agda}: each index `m`{.Agda} names the element `⟪ x ⟫↪ m`{.Agda}, and `member x m`{.Agda} proves that it belongs to `x`{.Agda}. This presentation is where Ω♯-resizing enters.

**Definition** (`rankStep`{.Agda}) For a set `x`{.Agda} and a function `rec`{.Agda} that assigns a set to each element of `x`{.Agda}, define `rankStep x rec`{.Agda} as the union over `⟪ x ⟫`{.Agda} of the successors of the values of `rec`{.Agda}.
<!--zh-->
递归的一步取一个集合 `x`{.Agda} 以及已经指派给其各元素的值，再取这些值的后继之并。并 `⋃ᶠ`{.Agda} 以等级 `ℓ`{.Agda} 上的类型为索引，而 `x`{.Agda} 的元素汇集成的类型 `Σ[ y ∶ S ] (y ∈ᵗ x)`{.Agda} 位于等级 `ℓ-suc ℓ`{.Agda}。典范呈现 `⟪ x ⟫`{.Agda} 在等级 `ℓ`{.Agda} 上为同样的元素给出索引：每个索引 `m`{.Agda} 命名元素 `⟪ x ⟫↪ m`{.Agda}，而 `member x m`{.Agda} 证明它属于 `x`{.Agda}。Ω♯ 降级正是在这个呈现处发挥作用。

**定义** (`rankStep`{.Agda}) 给定集合 `x`{.Agda} 和为 `x`{.Agda} 的每个元素指派一个集合的函数 `rec`{.Agda}，定义 `rankStep x rec`{.Agda} 为 `rec`{.Agda} 各值的后继在 `⟪ x ⟫`{.Agda} 上的并。
<!--ja-->
再帰の一ステップは、集合 `x`{.Agda} と、その各要素にすでに割り当てられた値を受け取り、それらの値の後者の和集合を作る。和集合 `⋃ᶠ`{.Agda} はレベル `ℓ`{.Agda} の型で添字づけられるが、`x`{.Agda} の要素を集めた型 `Σ[ y ∶ S ] (y ∈ᵗ x)`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} にある。正準な提示 `⟪ x ⟫`{.Agda} は同じ要素をレベル `ℓ`{.Agda} で添字づける。各添字 `m`{.Agda} は要素 `⟪ x ⟫↪ m`{.Agda} を名指し、`member x m`{.Agda} はそれが `x`{.Agda} に属することを示す。Ω♯ リサイズが働くのはこの提示においてである。

**定義** (`rankStep`{.Agda}) 集合 `x`{.Agda} と、`x`{.Agda} の各要素に集合を割り当てる関数 `rec`{.Agda} に対し、`rankStep x rec`{.Agda} を、`rec`{.Agda} の値の後者の `⟪ x ⟫`{.Agda} 上の和集合と定める。
<!--/-->

```agda
rankStep : (x : S) → (∀ y → y ∈ᵗ x → S) → S
rankStep x rec = ⋃ᶠ ⟪ x ⟫ (λ m → sucV (rec (⟪ x ⟫↪ m) (member x m)))
```

<!--en-->
Membership is well-founded only in the sheaf sense, so recursion along it, `∈-rec`{.Agda}, takes its values in a family of h-sets that are sheaves. The hierarchy is an h-set by `trunc`{.Agda} and a sheaf by `isSheafV♯`{.Agda}.

**Definition** (`rank`{.Agda}) Define `rank`{.Agda} by applying `∈-rec`{.Agda} to the step `rankStep`{.Agda}. The definition is sealed with `opaque`{.Agda}; we use only its defining equation, `rank-compute`{.Agda} below.
<!--zh-->
成员关系只在[层]{.term-ref #sheaf}的意义下是良基的，所以沿它的递归 `∈-rec`{.Agda} 要求取值于一族既是 h-集合又是[层]{.term-ref #sheaf}的类型。累积层级由 `trunc`{.Agda} 是 h-集合，由 `isSheafV♯`{.Agda} 是[层]{.term-ref #sheaf}。

**定义** (`rank`{.Agda}) 把 `∈-rec`{.Agda} 用于递归步 `rankStep`{.Agda}，定义 `rank`{.Agda}。这个定义用 `opaque`{.Agda} 封住；我们只使用它的定义方程，即下面的 `rank-compute`{.Agda}。
<!--ja-->
帰属関係が整礎なのは層の意味においてだけなので、それに沿った再帰 `∈-rec`{.Agda} は、h-集合であり層でもある型の族に値をとる。累積階層は `trunc`{.Agda} により h-集合であり、`isSheafV♯`{.Agda} により層である。

**定義** (`rank`{.Agda}) `∈-rec`{.Agda} をステップ `rankStep`{.Agda} に適用して `rank`{.Agda} を定める。この定義は `opaque`{.Agda} で封じられ、使うのはその定義方程式、すなわち下の `rank-compute`{.Agda} だけである。
<!--/-->

```agda
opaque
  rank : S → S
  rank = ∈-rec (λ _ → trunc) (λ _ → isSheafV♯) rankStep
```

<!--en-->
**Lemma** (`rank-compute`{.Agda}) For every set `x`{.Agda}, `rank x`{.Agda} equals `rankStep`{.Agda} applied to `x`{.Agda} and the ranks of its elements. This is the recursion equation `∈-rec-eq`{.Agda} for this step, proved inside the seal.
<!--zh-->
**引理** (`rank-compute`{.Agda}) 对每个集合 `x`{.Agda}，`rank x`{.Agda} 等于 `rankStep`{.Agda} 作用于 `x`{.Agda} 及其各元素之秩的结果。这是递归方程 `∈-rec-eq`{.Agda} 在这一步上的实例，在封装内部证明。
<!--ja-->
**補題** (`rank-compute`{.Agda}) どの集合 `x`{.Agda} についても、`rank x`{.Agda} は、`x`{.Agda} とその各要素の階数に `rankStep`{.Agda} を適用したものに等しい。これはこのステップに対する再帰の方程式 `∈-rec-eq`{.Agda} であり、封印の内側で証明する。
<!--/-->

```agda
  rank-compute : (x : S) → rank x ≡ rankStep x (λ y _ → rank y)
  rank-compute = ∈-rec-eq (λ _ → trunc) (λ _ → isSheafV♯) rankStep
```

<!--en-->
## Rank increases along membership

Is the rank of an element a member of the rank of every set that contains it? The rank of `y`{.Agda} is a union of successors `sucV (rank w)`{.Agda}, one for each element `w`{.Agda} of `y`{.Agda}. If `x`{.Agda} belongs to `y`{.Agda}, the successor at `w = x`{.Agda} contains `rank x`{.Agda}, so the answer is yes.

**Lemma** (`rank-mono`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, if `x ∈ᵗ y`{.Agda}, then `rank x ∈ᵗ rank y`{.Agda}.
<!--zh-->
## 秩沿成员关系递增

元素的秩是否属于包含该元素的每个集合的秩？`y`{.Agda} 的秩是一族后继 `sucV (rank w)`{.Agda} 的并，`y`{.Agda} 的每个元素 `w`{.Agda} 对应一个后继。若 `x`{.Agda} 属于 `y`{.Agda}，则 `w = x`{.Agda} 处的后继含有 `rank x`{.Agda}，所以答案是肯定的。

**引理** (`rank-mono`{.Agda}) 给定集合 `x`{.Agda} 与 `y`{.Agda}，若 `x ∈ᵗ y`{.Agda}，则 `rank x ∈ᵗ rank y`{.Agda}。
<!--ja-->
## 階数は帰属関係に沿って増大する

要素の階数は、その要素を含むどの集合の階数にも属するだろうか。`y`{.Agda} の階数は後者 `sucV (rank w)`{.Agda} の和集合であり、`y`{.Agda} の各要素 `w`{.Agda} に後者が一つずつ対応する。`x`{.Agda} が `y`{.Agda} に属するなら、`w = x`{.Agda} での後者が `rank x`{.Agda} を含むので、答えは肯定的である。

**補題** (`rank-mono`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} に対し、`x ∈ᵗ y`{.Agda} ならば `rank x ∈ᵗ rank y`{.Agda} である。
<!--/-->

```agda
rank-mono : (x y : S) → x ∈ᵗ y → rank x ∈ᵗ rank y
```

<!--en-->
**Proof** Let `x∈y : x ∈ᵗ y`{.Agda} be given. By `∈-asFiber`{.Agda} it yields an index `m`{.Agda} of `⟪ y ⟫`{.Agda} and a path `p`{.Agda} from the element `⟪ y ⟫↪ m`{.Agda} to `x`{.Agda}. Rewriting `rank y`{.Agda} by `rank-compute`{.Agda}, the goal becomes membership of `rank x`{.Agda} in a union over `⟪ y ⟫`{.Agda}. By `⋃ᶠ←`{.Agda} it suffices to give an index whose successor contains `rank x`{.Agda}, packaged by `∣_∣♯`{.Agda} as a sheaf existential. We take `m`{.Agda}: `rank x`{.Agda} belongs to its own successor by `self∈sucV`{.Agda}, and transport along `p`{.Agda} turns `sucV (rank x)`{.Agda} into the successor at `m`{.Agda}.
<!--zh-->
**证明** 给定 `x∈y : x ∈ᵗ y`{.Agda}。由 `∈-asFiber`{.Agda}，它给出 `⟪ y ⟫`{.Agda} 的一个索引 `m`{.Agda}，以及从元素 `⟪ y ⟫↪ m`{.Agda} 到 `x`{.Agda} 的路径 `p`{.Agda}。用 `rank-compute`{.Agda} 改写 `rank y`{.Agda}，目标化为 `rank x`{.Agda} 属于 `⟪ y ⟫`{.Agda} 上的一个并。由 `⋃ᶠ←`{.Agda}，只需给出一个索引，使其后继含有 `rank x`{.Agda}，再由 `∣_∣♯`{.Agda} 包装为层化存在量化。我们取 `m`{.Agda}：由 `self∈sucV`{.Agda}，`rank x`{.Agda} 属于它自己的后继，而沿 `p`{.Agda} 传输把 `sucV (rank x)`{.Agda} 变为 `m`{.Agda} 处的后继。
<!--ja-->
**証明** `x∈y : x ∈ᵗ y`{.Agda} が与えられたとする。`∈-asFiber`{.Agda} により、これから `⟪ y ⟫`{.Agda} の添字 `m`{.Agda} と、要素 `⟪ y ⟫↪ m`{.Agda} から `x`{.Agda} へのパス `p`{.Agda} が得られる。`rank y`{.Agda} を `rank-compute`{.Agda} で書き換えると、ゴールは `rank x`{.Agda} が `⟪ y ⟫`{.Agda} 上の和集合に属することになる。`⋃ᶠ←`{.Agda} により、そこでの後者が `rank x`{.Agda} を含むような添字を、`∣_∣♯`{.Agda} で層化存在量化として包んで与えれば足りる。`m`{.Agda} をとる。`self∈sucV`{.Agda} により `rank x`{.Agda} は自分自身の後者に属し、`p`{.Agda} に沿った輸送が `sucV (rank x)`{.Agda} を `m`{.Agda} での後者に変える。
<!--/-->

```agda
rank-mono x y x∈y = subst (rank x ∈ᵗ_) (sym (rank-compute y))
  (⋃ᶠ← ∣ m , subst (λ w → rank x ∈ᵗ sucV (rank w)) (sym p) (self∈sucV (rank x)) ∣♯)
  where
```

<!--en-->
The index `m`{.Agda} and the path `p`{.Agda} are the two components of `∈-asFiber x∈y`{.Agda}.
<!--zh-->
索引 `m`{.Agda} 与路径 `p`{.Agda} 是 `∈-asFiber x∈y`{.Agda} 的两个分量。
<!--ja-->
添字 `m`{.Agda} とパス `p`{.Agda} は `∈-asFiber x∈y`{.Agda} の二つの成分である。
<!--/-->

```agda
  m : ⟪ y ⟫
  m = ∈-asFiber x∈y .fst
  p : ⟪ y ⟫↪ m ≡ x
  p = ∈-asFiber x∈y .snd
```

<!--en-->
## Ranks are ordinals

Are the values of `rank`{.Agda} ordinals? Each rank is a union of successors of ranks, and successors and unions of small families of ordinals are ordinals (`suc-ord`{.Agda}, `setUnion-ord`{.Agda}). An induction along membership therefore shows that every rank is an ordinal.

**Lemma** (`rank-ord`{.Agda}) For every set `A`{.Agda}, `rank A`{.Agda} is an ordinal.
<!--zh-->
## 秩是序数

`rank`{.Agda} 的值都是序数吗？每个秩都是一些秩的后继之并，而序数的后继以及小族序数的并仍是序数 (`suc-ord`{.Agda}、`setUnion-ord`{.Agda})。因此沿成员关系归纳即可证明每个秩都是序数。

**引理** (`rank-ord`{.Agda}) 对每个集合 `A`{.Agda}，`rank A`{.Agda} 是序数。
<!--ja-->
## 階数は順序数である

`rank`{.Agda} の値は順序数だろうか。各階数はいくつかの階数の後者の和集合であり、順序数の後者と、順序数の小さな族の和集合はまた順序数である (`suc-ord`{.Agda}、`setUnion-ord`{.Agda})。したがって帰属関係に沿った帰納により、すべての階数は順序数である。

**補題** (`rank-ord`{.Agda}) どの集合 `A`{.Agda} についても、`rank A`{.Agda} は順序数である。
<!--/-->

```agda
rank-ord : (A : S) → IsOrd (rank A)
```

<!--en-->
**Proof** We induct along membership with `∈-induction`{.Agda}, whose predicate must take null values. Here the predicate is `IsOrdₚ (rank A)`{.Agda}, null by `nullIsOrd`{.Agda}. It remains to give the inductive step `step`{.Agda}.
<!--zh-->
**证明** 用 `∈-induction`{.Agda} 沿成员关系归纳，它要求谓词取值于零化命题。这里的谓词是 `IsOrdₚ (rank A)`{.Agda}，由 `nullIsOrd`{.Agda} 知其为零化命题。接下来只需给出归纳步 `step`{.Agda}。
<!--ja-->
**証明** `∈-induction`{.Agda} で帰属関係に沿って帰納する。その述語は零化命題に値をとらなければならない。ここでの述語は `IsOrdₚ (rank A)`{.Agda} であり、`nullIsOrd`{.Agda} により零化命題である。残るのは帰納ステップ `step`{.Agda} である。
<!--/-->

```agda
rank-ord = ∈-induction (λ A → IsOrdₚ (rank A)) (λ A → nullIsOrd (rank A)) step
  where
```

<!--en-->
Let `A`{.Agda} be given, with the induction hypothesis `IH`{.Agda} that the rank of each element of `A`{.Agda} is an ordinal. Rewriting by `rank-compute`{.Agda}, the goal becomes that the union over `⟪ A ⟫`{.Agda} of the successors `sucV (rank (⟪ A ⟫↪ m))`{.Agda} is an ordinal. By `setUnion-ord`{.Agda} it suffices that each successor is one. The element `⟪ A ⟫↪ m`{.Agda} belongs to `A`{.Agda} by `member A m`{.Agda}, so `IH`{.Agda} makes its rank an ordinal, and `suc-ord`{.Agda} makes the successor one.
<!--zh-->
给定 `A`{.Agda} 及归纳假设 `IH`{.Agda}：`A`{.Agda} 每个元素的秩都是序数。用 `rank-compute`{.Agda} 改写之后，目标化为后继 `sucV (rank (⟪ A ⟫↪ m))`{.Agda} 在 `⟪ A ⟫`{.Agda} 上的并是序数。由 `setUnion-ord`{.Agda}，只需每个后继都是序数。由 `member A m`{.Agda}，元素 `⟪ A ⟫↪ m`{.Agda} 属于 `A`{.Agda}，所以 `IH`{.Agda} 说明它的秩是序数，再由 `suc-ord`{.Agda}，它的后继也是序数。
<!--ja-->
`A`{.Agda} と、`A`{.Agda} の各要素の階数が順序数であるという帰納仮定 `IH`{.Agda} が与えられたとする。`rank-compute`{.Agda} で書き換えると、ゴールは後者 `sucV (rank (⟪ A ⟫↪ m))`{.Agda} の `⟪ A ⟫`{.Agda} 上の和集合が順序数であることになる。`setUnion-ord`{.Agda} により、各後者が順序数であれば足りる。要素 `⟪ A ⟫↪ m`{.Agda} は `member A m`{.Agda} により `A`{.Agda} に属するので、`IH`{.Agda} によりその階数は順序数であり、`suc-ord`{.Agda} によりその後者も順序数である。
<!--/-->

```agda
  step : (A : S) → (∀ y → y ∈ᵗ A → IsOrd (rank y)) → IsOrd (rank A)
  step A IH = subst IsOrd (sym (rank-compute A))
    (setUnion-ord ⟪ A ⟫ (λ m → sucV (rank (⟪ A ⟫↪ m)))
      (λ m → suc-ord (IH (⟪ A ⟫↪ m) (member A m))))
```

<!--en-->
## Ordinals bound ranks

How large can the rank of a set `A`{.Agda} be? Let `β`{.Agda} be an ordinal that has the rank of every element of `A`{.Agda} as a member. Each successor in the union `rank A`{.Agda} is then included in `β`{.Agda}, because `β`{.Agda} is transitive, and so `rank A`{.Agda} is included in `β`{.Agda}.

**Lemma** (`rank-upper`{.Agda}) Let `β`{.Agda} be an ordinal such that `rank y ∈ᵗ β`{.Agda} for every `y`{.Agda} with `y ∈ᵗ A`{.Agda}. Then every `x`{.Agda} with `x ∈ᵗ rank A`{.Agda} satisfies `x ∈ᵗ β`{.Agda}.
<!--zh-->
## 序数是秩的上界

集合 `A`{.Agda} 的秩能有多大？设序数 `β`{.Agda} 以 `A`{.Agda} 每个元素的秩为元素。由于 `β`{.Agda} 是传递的，并 `rank A`{.Agda} 中的每个后继都包含于 `β`{.Agda}，从而 `rank A`{.Agda} 包含于 `β`{.Agda}。

**引理** (`rank-upper`{.Agda}) 设 `β`{.Agda} 是序数，且对每个满足 `y ∈ᵗ A`{.Agda} 的 `y`{.Agda} 都有 `rank y ∈ᵗ β`{.Agda}。则每个满足 `x ∈ᵗ rank A`{.Agda} 的 `x`{.Agda} 都满足 `x ∈ᵗ β`{.Agda}。
<!--ja-->
## 順序数は階数の上界を与える

集合 `A`{.Agda} の階数はどこまで大きくなりうるか。`β`{.Agda} を、`A`{.Agda} の各要素の階数を要素としてもつ順序数とする。`β`{.Agda} は推移的なので、和集合 `rank A`{.Agda} の各後者は `β`{.Agda} に含まれ、したがって `rank A`{.Agda} は `β`{.Agda} に含まれる。

**補題** (`rank-upper`{.Agda}) `β`{.Agda} を順序数とし、`y ∈ᵗ A`{.Agda} を満たす任意の `y`{.Agda} について `rank y ∈ᵗ β`{.Agda} であるとする。このとき `x ∈ᵗ rank A`{.Agda} を満たす任意の `x`{.Agda} は `x ∈ᵗ β`{.Agda} を満たす。
<!--/-->

```agda
rank-upper : (A β : S) → IsOrd β
           → ((y : S) → y ∈ᵗ A → rank y ∈ᵗ β)
           → (x : S) → x ∈ᵗ rank A → x ∈ᵗ β
```

<!--en-->
**Proof** Let `x`{.Agda} with `hx : x ∈ᵗ rank A`{.Agda} be given. Rewriting by `rank-compute`{.Agda} and applying `⋃ᶠ→`{.Agda} gives a sheaf existential of an index `m`{.Agda} of `⟪ A ⟫`{.Agda} with `x`{.Agda} in the successor of the rank of the element `⟪ A ⟫↪ m`{.Agda}. The goal `x ∈ᵗ β`{.Agda} is the underlying type of the null proposition `x ∈ˢ β`{.Agda}, so `rec♯`{.Agda} eliminates the sheaf existential into it. It remains to treat one given index, which the function `inSuc`{.Agda} does.
<!--zh-->
**证明** 给定 `x`{.Agda} 及 `hx : x ∈ᵗ rank A`{.Agda}。用 `rank-compute`{.Agda} 改写并应用 `⋃ᶠ→`{.Agda}，得到 `⟪ A ⟫`{.Agda} 的某个索引 `m`{.Agda} 的层化存在量化，对该索引，`x`{.Agda} 属于元素 `⟪ A ⟫↪ m`{.Agda} 之秩的后继。目标 `x ∈ᵗ β`{.Agda} 是零化命题 `x ∈ˢ β`{.Agda} 的底层类型，所以 `rec♯`{.Agda} 把层化存在量化消去到其中。接下来只需处理一个给定的索引，这就是函数 `inSuc`{.Agda}。
<!--ja-->
**証明** `x`{.Agda} と `hx : x ∈ᵗ rank A`{.Agda} が与えられたとする。`rank-compute`{.Agda} で書き換えて `⋃ᶠ→`{.Agda} を適用すると、`x`{.Agda} が要素 `⟪ A ⟫↪ m`{.Agda} の階数の後者に属するような、`⟪ A ⟫`{.Agda} の添字 `m`{.Agda} の層化存在量化が得られる。ゴール `x ∈ᵗ β`{.Agda} は零化命題 `x ∈ˢ β`{.Agda} の基礎型なので、`rec♯`{.Agda} が層化存在量化をそこへ除去する。残るのは与えられた一つの添字の扱いであり、それが関数 `inSuc`{.Agda} である。
<!--/-->

```agda
rank-upper A β oβ bound x hx = rec♯ ((x ∈ˢ β) .fst) ((x ∈ˢ β) .snd) inSuc
  (⋃ᶠ→ (subst (x ∈ᵗ_) (rank-compute A) hx))
  where
```

<!--en-->
For each index `m`{.Agda}, the element `⟪ A ⟫↪ m`{.Agda} belongs to `A`{.Agda} by `member A m`{.Agda}, so the hypothesis `bound`{.Agda} gives `below m`{.Agda}: the rank of that element belongs to `β`{.Agda}.
<!--zh-->
对每个索引 `m`{.Agda}，由 `member A m`{.Agda}，元素 `⟪ A ⟫↪ m`{.Agda} 属于 `A`{.Agda}，所以假设 `bound`{.Agda} 给出 `below m`{.Agda}：该元素的秩属于 `β`{.Agda}。
<!--ja-->
各添字 `m`{.Agda} について、要素 `⟪ A ⟫↪ m`{.Agda} は `member A m`{.Agda} により `A`{.Agda} に属するので、仮定 `bound`{.Agda} が `below m`{.Agda} を与える。すなわち、その要素の階数は `β`{.Agda} に属する。
<!--/-->

```agda
  below : (m : ⟪ A ⟫) → rank (⟪ A ⟫↪ m) ∈ᵗ β
  below m = bound (⟪ A ⟫↪ m) (member A m)
```

<!--en-->
Let an index `m`{.Agda} and a membership `hm`{.Agda} of `x`{.Agda} in the successor `sucV (rank (⟪ A ⟫↪ m))`{.Agda} be given. By `∈sucV→`{.Agda}, this membership gives a sheaf existential of two cases, and the goal is still null, so `rec♯`{.Agda} applies again. If `x`{.Agda} belongs to the rank of `⟪ A ⟫↪ m`{.Agda}, the transitivity `oβ .fst`{.Agda} of `β`{.Agda}, applied to this membership and to `below m`{.Agda}, gives `x ∈ᵗ β`{.Agda}. If `x`{.Agda} equals that rank, transporting `below m`{.Agda} along the equation gives `x ∈ᵗ β`{.Agda}. Thus `x ∈ᵗ β`{.Agda} in both cases.
<!--zh-->
给定索引 `m`{.Agda}，以及 `x`{.Agda} 属于后继 `sucV (rank (⟪ A ⟫↪ m))`{.Agda} 的证明 `hm`{.Agda}。由 `∈sucV→`{.Agda}，这个成员关系给出两种情形的层化存在量化；目标仍是零化命题，所以再次应用 `rec♯`{.Agda}。若 `x`{.Agda} 属于 `⟪ A ⟫↪ m`{.Agda} 的秩，则把 `β`{.Agda} 的传递性 `oβ .fst`{.Agda} 用于这个成员关系与 `below m`{.Agda}，得到 `x ∈ᵗ β`{.Agda}。若 `x`{.Agda} 等于那个秩，则沿这个等式传输 `below m`{.Agda}，得到 `x ∈ᵗ β`{.Agda}。因此两种情形下都有 `x ∈ᵗ β`{.Agda}。
<!--ja-->
添字 `m`{.Agda} と、`x`{.Agda} が後者 `sucV (rank (⟪ A ⟫↪ m))`{.Agda} に属することの証明 `hm`{.Agda} が与えられたとする。`∈sucV→`{.Agda} により、この帰属から二つの場合の層化存在量化が得られる。ゴールは依然として零化命題なので、`rec♯`{.Agda} をもう一度適用する。`x`{.Agda} が `⟪ A ⟫↪ m`{.Agda} の階数に属するなら、`β`{.Agda} の推移性 `oβ .fst`{.Agda} をこの帰属と `below m`{.Agda} に適用して `x ∈ᵗ β`{.Agda} を得る。`x`{.Agda} がその階数に等しいなら、等式に沿って `below m`{.Agda} を輸送して `x ∈ᵗ β`{.Agda} を得る。したがってどちらの場合も `x ∈ᵗ β`{.Agda} である。
<!--/-->

```agda
  inSuc : Σ[ m ∶ ⟪ A ⟫ ] (x ∈ᵗ sucV (rank (⟪ A ⟫↪ m))) → x ∈ᵗ β
  inSuc (m , hm) = rec♯ ((x ∈ˢ β) .fst) ((x ∈ˢ β) .snd)
    (⊎-rec (λ h → oβ .fst h (below m)) (λ q → subst (_∈ᵗ β) (sym q) (below m)))
    (∈sucV→ hm)
```

<!--en-->
## An ordinal is its own rank

What is the rank of an ordinal? An ordinal `A`{.Agda} has ordinals as elements, and by induction their ranks are themselves. Then `rank A`{.Agda} has every element of `A`{.Agda} as a member, by `rank-mono`{.Agda}, and is included in `A`{.Agda}, by `rank-upper`{.Agda} with `β = A`{.Agda}. Two sets of the hierarchy with the same members are equal, so `rank A`{.Agda} is `A`{.Agda}.

**Theorem** (`rank-fix`{.Agda}) For every set `A`{.Agda} that is an ordinal, `rank A ≡ A`{.Agda}.
<!--zh-->
## 序数的秩是它自身

序数的秩是什么？序数 `A`{.Agda} 的元素都是序数，由归纳，它们的秩就是它们自身。于是由 `rank-mono`{.Agda}，`rank A`{.Agda} 以 `A`{.Agda} 的每个元素为元素；取 `β = A`{.Agda} 应用 `rank-upper`{.Agda}，`rank A`{.Agda} 又包含于 `A`{.Agda}。累积层级中元素相同的两个集合相等，所以 `rank A`{.Agda} 就是 `A`{.Agda}。

**定理** (`rank-fix`{.Agda}) 对每个是序数的集合 `A`{.Agda}，`rank A ≡ A`{.Agda}。
<!--ja-->
## 順序数の階数はそれ自身である

順序数の階数は何だろうか。順序数 `A`{.Agda} の要素は順序数であり、帰納によりその階数はそれ自身である。すると `rank-mono`{.Agda} により `rank A`{.Agda} は `A`{.Agda} の各要素を要素としてもち、`β = A`{.Agda} として `rank-upper`{.Agda} を適用すれば `rank A`{.Agda} は `A`{.Agda} に含まれる。累積階層の二つの集合は要素が同じなら等しいので、`rank A`{.Agda} は `A`{.Agda} である。

**定理** (`rank-fix`{.Agda}) 順序数であるどの集合 `A`{.Agda} についても `rank A ≡ A`{.Agda} である。
<!--/-->

```agda
rank-fix : (A : S) → IsOrd A → rank A ≡ A
```

<!--en-->
**Proof** We induct along membership once more, with the predicate `Z`{.Agda}: if `A`{.Agda} is an ordinal, then `rank A ≡ A`{.Agda}. It is a proposition because the hierarchy is an h-set.
<!--zh-->
**证明** 再一次沿成员关系归纳，所用谓词 `Z`{.Agda} 说：若 `A`{.Agda} 是序数，则 `rank A ≡ A`{.Agda}。由于累积层级是 h-集合，它是命题。
<!--ja-->
**証明** もう一度、帰属関係に沿って帰納する。述語 `Z`{.Agda} は、`A`{.Agda} が順序数ならば `rank A ≡ A`{.Agda} であると述べる。累積階層は h-集合なので、これは命題である。
<!--/-->

```agda
rank-fix = ∈-induction Z nullZ step
  where
  Z : S → hProp (ℓ-suc ℓ)
  Z A = (IsOrd A → rank A ≡ A) , isPropΠ λ _ → trunc _ _
```

<!--en-->
The predicate is null. Let an irrefutable proposition `P`{.Agda} be given, with a proof of `Z A`{.Agda} under every proof `p`{.Agda} of `P`{.Agda}, and let `o`{.Agda} prove that `A`{.Agda} is an ordinal. Then `rank A ≡ A`{.Agda} holds under every proof of `P`{.Agda}. The constructor `sep`{.Agda} of the hierarchy says that sets equal under every proof of an irrefutable proposition are equal, so the equation holds outright.
<!--zh-->
这个谓词是零化的。给定不可反驳命题 `P`{.Agda}，在 `P`{.Agda} 的每个证明 `p`{.Agda} 之下都有 `Z A`{.Agda} 的证明，并设 `o`{.Agda} 证明 `A`{.Agda} 是序数。于是在 `P`{.Agda} 的每个证明之下 `rank A ≡ A`{.Agda} 都成立。累积层级的构造子 `sep`{.Agda} 说，在不可反驳命题的每个证明之下相等的集合是相等的，所以这个等式直接成立。
<!--ja-->
この述語は零化的である。反論不能な命題 `P`{.Agda} と、`P`{.Agda} の各証明 `p`{.Agda} のもとでの `Z A`{.Agda} の証明が与えられ、`o`{.Agda} が `A`{.Agda} は順序数であることを示すとする。すると `P`{.Agda} の各証明のもとで `rank A ≡ A`{.Agda} が成り立つ。累積階層の構成子 `sep`{.Agda} は、反論不能な命題の各証明のもとで等しい集合は等しいことを述べるので、この等式はそのまま成り立つ。
<!--/-->

```agda
  nullZ : (A : S) → isNull ℓ (Z A)
  nullZ A P d f o = sep P d (rank A) A λ p → f p o
```

<!--en-->
In the inductive step we may assume, for every element `y`{.Agda} of `A`{.Agda}, that `rank y ≡ y`{.Agda} if `y`{.Agda} is an ordinal.
<!--zh-->
在归纳步中，对 `A`{.Agda} 的每个元素 `y`{.Agda}，可以假设：若 `y`{.Agda} 是序数，则 `rank y ≡ y`{.Agda}。
<!--ja-->
帰納ステップでは、`A`{.Agda} の各要素 `y`{.Agda} について、`y`{.Agda} が順序数ならば `rank y ≡ y`{.Agda} であると仮定してよい。
<!--/-->

```agda
  step : (A : S) → (∀ y → y ∈ᵗ A → IsOrd y → rank y ≡ y)
       → IsOrd A → rank A ≡ A
```

<!--en-->
Let `A`{.Agda} be an ordinal. By `extensionalV`{.Agda} it suffices to show, for each `x`{.Agda}, that the truth values `x ∈ˢ rank A`{.Agda} and `x ∈ˢ A`{.Agda} are equal. Two null propositions are equal as soon as each implies the other, by `Ω♯⁺≡`{.Agda}. The two implications are `toA`{.Agda} and `fromA`{.Agda}.
<!--zh-->
设 `A`{.Agda} 是序数。由 `extensionalV`{.Agda}，只需对每个 `x`{.Agda} 证明真值 `x ∈ˢ rank A`{.Agda} 与 `x ∈ˢ A`{.Agda} 相等；而由 `Ω♯⁺≡`{.Agda}，两个零化命题只要互相蕴涵就相等。两个蕴涵分别是 `toA`{.Agda} 与 `fromA`{.Agda}。
<!--ja-->
`A`{.Agda} を順序数とする。`extensionalV`{.Agda} により、各 `x`{.Agda} について真理値 `x ∈ˢ rank A`{.Agda} と `x ∈ˢ A`{.Agda} が等しいことを示せば足り、`Ω♯⁺≡`{.Agda} により、二つの零化命題は互いに他を含意すれば等しい。二つの含意が `toA`{.Agda} と `fromA`{.Agda} である。
<!--/-->

```agda
  step A IH ordA = extensionalV (λ x → Ω♯⁺≡ (toA x) (fromA x))
    where
```

<!--en-->
For `toA`{.Agda}, apply `rank-upper`{.Agda} with `β = A`{.Agda}. Its hypothesis asks that `rank y ∈ᵗ A`{.Agda} for every element `y`{.Agda} of `A`{.Agda}. Such a `y`{.Agda} is an ordinal by `mem-ord`{.Agda}, so the induction hypothesis rewrites `rank y`{.Agda} to `y`{.Agda}, and `y ∈ᵗ A`{.Agda} is given.
<!--zh-->
对 `toA`{.Agda}，取 `β = A`{.Agda} 应用 `rank-upper`{.Agda}。它的前提要求对 `A`{.Agda} 的每个元素 `y`{.Agda} 都有 `rank y ∈ᵗ A`{.Agda}。由 `mem-ord`{.Agda}，这样的 `y`{.Agda} 是序数，所以归纳假设把 `rank y`{.Agda} 改写为 `y`{.Agda}，而 `y ∈ᵗ A`{.Agda} 是已知的。
<!--ja-->
`toA`{.Agda} では、`β = A`{.Agda} として `rank-upper`{.Agda} を適用する。その仮定は、`A`{.Agda} の各要素 `y`{.Agda} について `rank y ∈ᵗ A`{.Agda} を求める。そのような `y`{.Agda} は `mem-ord`{.Agda} により順序数なので、帰納仮定が `rank y`{.Agda} を `y`{.Agda} に書き換え、`y ∈ᵗ A`{.Agda} は与えられている。
<!--/-->

```agda
    toA : (x : S) → x ∈ᵗ rank A → x ∈ᵗ A
    toA = rank-upper A A ordA
      (λ y hy → subst (_∈ᵗ A) (sym (IH y hy (mem-ord {A = A} ordA y hy))) hy)
```

<!--en-->
For `fromA`{.Agda}, let `x ∈ᵗ A`{.Agda}. Then `rank-mono`{.Agda} gives `rank x ∈ᵗ rank A`{.Agda}, and the induction hypothesis, at the ordinal `x`{.Agda}, rewrites `rank x`{.Agda} to `x`{.Agda}. Thus the two truth values agree, and `rank A ≡ A`{.Agda}.
<!--zh-->
对 `fromA`{.Agda}，设 `x ∈ᵗ A`{.Agda}。`rank-mono`{.Agda} 给出 `rank x ∈ᵗ rank A`{.Agda}，而归纳假设在序数 `x`{.Agda} 处把 `rank x`{.Agda} 改写为 `x`{.Agda}。因此两个真值一致，`rank A ≡ A`{.Agda}。
<!--ja-->
`fromA`{.Agda} では `x ∈ᵗ A`{.Agda} とする。`rank-mono`{.Agda} が `rank x ∈ᵗ rank A`{.Agda} を与え、順序数 `x`{.Agda} での帰納仮定が `rank x`{.Agda} を `x`{.Agda} に書き換える。したがって二つの真理値は一致し、`rank A ≡ A`{.Agda} である。
<!--/-->

```agda
    fromA : (x : S) → x ∈ᵗ A → x ∈ᵗ rank A
    fromA x x∈A = subst (_∈ᵗ rank A)
      (IH x x∈A (mem-ord {A = A} ordA x x∈A)) (rank-mono x A x∈A)
```

<!--en-->
## Recap

The rank of a set is the union of the successors of the ranks of its elements (`rankStep`{.Agda}, `rank`{.Agda}, `rank-compute`{.Agda}). It increases along membership (`rank-mono`{.Agda}) and takes ordinal values (`rank-ord`{.Agda}), and every ordinal that has the ranks of the elements of a set as members includes the rank of the set (`rank-upper`{.Agda}). It does not move an ordinal (`rank-fix`{.Agda}). Thus every set receives the ordinal asked for at the beginning. Its rank has the ranks of its elements as members and is included in every other ordinal that has them as members. The next chapter compares ordinals with one another and shows that membership orders them linearly.
<!--zh-->
## 小结

集合的秩是其各元素之秩的后继之并 (`rankStep`{.Agda}、`rank`{.Agda}、`rank-compute`{.Agda})。秩沿成员关系递增 (`rank-mono`{.Agda})，取值为序数 (`rank-ord`{.Agda})，并且凡是以某集合各元素之秩为元素的序数，都包含该集合的秩 (`rank-upper`{.Agda})。秩不改变序数 (`rank-fix`{.Agda})。因此每个集合都得到了开头所求的序数：它的秩以其各元素之秩为元素，并且包含于以这些秩为元素的其他任何序数。下一章比较序数彼此之间的关系，证明成员关系把序数排成线性序。
<!--ja-->
## まとめ

集合の階数は、その各要素の階数の後者の和集合である (`rankStep`{.Agda}、`rank`{.Agda}、`rank-compute`{.Agda})。階数は帰属関係に沿って増大し (`rank-mono`{.Agda})、順序数の値をとる (`rank-ord`{.Agda})。集合の各要素の階数を要素とする順序数は、どれもその集合の階数を含む (`rank-upper`{.Agda})。階数は順序数を動かさない (`rank-fix`{.Agda})。したがって、どの集合も冒頭で求めた順序数を得る。その階数は各要素の階数を要素としてもち、それらを要素とする他のどの順序数にも含まれる。次の章では順序数どうしを比べ、帰属関係が順序数を線形に順序付けることを示す。
<!--/-->
