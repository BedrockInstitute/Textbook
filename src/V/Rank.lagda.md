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
This chapter defines the von Neumann [rank]{.term-intro #rank} `rank`{.Agda} of a set by recursion on membership, as the union of the successors of the ranks of its elements. It proves that rank increases strictly along membership (`rank-mono`{.Agda}), that every rank is an ordinal (`rank-ord`{.Agda}), that a rank is included in any ordinal containing the ranks of all the elements (`rank-upper`{.Agda}), and that an ordinal is its own rank (`rank-fix`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
本章沿成员关系递归地定义集合的冯·诺伊曼[秩]{.term-intro #rank} `rank`{.Agda}，它是其各元素的秩的后继的并。本章证明秩沿成员关系严格递增 (`rank-mono`{.Agda})，每个秩都是序数 (`rank-ord`{.Agda})，秩包含于任何含有全体元素之秩的序数 (`rank-upper`{.Agda})，以及序数的秩就是它自身 (`rank-fix`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
本章は、集合のフォン・ノイマンの[階数]{.term-intro #rank} `rank`{.Agda} を、各要素の階数の後者の和集合として、帰属関係に沿った再帰で定義する。階数が帰属関係に沿って真に増大すること (`rank-mono`{.Agda})、すべての階数が順序数であること (`rank-ord`{.Agda})、階数が全要素の階数を含む任意の順序数に含まれること (`rank-upper`{.Agda})、順序数の階数がそれ自身であること (`rank-fix`{.Agda}) を示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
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

The rank of a set measures how deeply its membership tree reaches. The cumulative hierarchy `V♯`{.Agda} carries the structure `𝒮̃ᵥ`{.Agda}; opening it makes its carrier `S`{.Agda}, which is `V♯`{.Agda} itself, available. We write `x ∈ᵗ y`{.Agda} for the underlying type of the membership truth value, a null proposition at level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
## 沿成员关系递归定义秩

集合的秩衡量它的成员关系树有多深。累积层级 `V♯`{.Agda} 带有结构 `𝒮̃ᵥ`{.Agda}；打开它，其载体 `S`{.Agda} (即 `V♯`{.Agda} 本身) 便可使用。我们用 `x ∈ᵗ y`{.Agda} 表示成员关系真值的底层类型，它是等级 `ℓ-suc ℓ`{.Agda} 上的零化命题。
<!--ja-->
## 帰属関係に沿った再帰による階数

集合の階数は、その帰属関係の木がどれだけ深くまで届くかを測る。累積階層 `V♯`{.Agda} は構造 `𝒮̃ᵥ`{.Agda} をもち、これを開くとその台 `S`{.Agda} (すなわち `V♯`{.Agda} 自身) が使えるようになる。`x ∈ᵗ y`{.Agda} は帰属関係の真理値の基礎型を表し、レベル `ℓ-suc ℓ`{.Agda} の零化命題である。
<!--/-->

```agda
open ZFStructure 𝒮̃ᵥ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
**Definition** (`rankStep`{.Agda}) A set `x`{.Agda} is presented by a type `⟪ x ⟫`{.Agda} of its elements at level `ℓ`{.Agda}, with an embedding `⟪ x ⟫↪`{.Agda} into the hierarchy. This presentation is where Ω♯-resizing enters. Given a function `rec`{.Agda} that assigns a value to every element of `x`{.Agda}, the step replaces each element by the successor of its value and takes the union `⋃ᶠ`{.Agda} of the resulting family over `⟪ x ⟫`{.Agda}.
<!--zh-->
**定义** (`rankStep`{.Agda}) 集合 `x`{.Agda} 由等级 `ℓ`{.Agda} 上的元素类型 `⟪ x ⟫`{.Agda} 呈现，并带有到累积层级的嵌入 `⟪ x ⟫↪`{.Agda}。Ω♯ 降级正是在这个呈现处发挥作用。给定函数 `rec`{.Agda}，它为 `x`{.Agda} 的每个元素指定一个值，递归步把每个元素换成其值的后继，并对所得的族在 `⟪ x ⟫`{.Agda} 上取并 `⋃ᶠ`{.Agda}。
<!--ja-->
**定義** (`rankStep`{.Agda}) 集合 `x`{.Agda} はレベル `ℓ`{.Agda} の要素の型 `⟪ x ⟫`{.Agda} で提示され、累積階層への埋め込み `⟪ x ⟫↪`{.Agda} をもつ。Ω♯ リサイズが働くのはこの提示においてである。`x`{.Agda} の各要素に値を割り当てる関数 `rec`{.Agda} が与えられたとき、このステップは各要素をその値の後者に置き換え、得られた族の `⟪ x ⟫`{.Agda} 上の和集合 `⋃ᶠ`{.Agda} をとる。
<!--/-->

```agda
rankStep : (x : S) → (∀ y → y ∈ᵗ x → S) → S
rankStep x rec = ⋃ᶠ ⟪ x ⟫ (λ m → sucV (rec (⟪ x ⟫↪ m) (member x m)))
```

<!--en-->
**Definition** (`rank`{.Agda}) Membership is well-founded only in the sheaf sense, so recursion along it produces values in a type that is an h-set and a sheaf. The hierarchy is both, by `trunc`{.Agda} and `isSheafV♯`{.Agda}, and `∈-rec`{.Agda} turns `rankStep`{.Agda} into the function `rank`{.Agda}. We keep it opaque and work with its defining equation alone.
<!--zh-->
**定义** (`rank`{.Agda}) 成员关系只在[层]{.term-ref #sheaf}的意义下良基，所以沿它递归得到的值必须落在既是 h-集合又是[层]{.term-ref #sheaf}的类型中。累积层级由 `trunc`{.Agda} 与 `isSheafV♯`{.Agda} 恰好满足这两点，于是 `∈-rec`{.Agda} 把 `rankStep`{.Agda} 变成函数 `rank`{.Agda}。我们让它保持不透明，只使用它的定义方程。
<!--ja-->
**定義** (`rank`{.Agda}) 帰属関係が整礎なのは層の意味においてだけなので、それに沿った再帰の値は h-集合かつ層である型に入らなければならない。累積階層は `trunc`{.Agda} と `isSheafV♯`{.Agda} によってこの二つを満たし、`∈-rec`{.Agda} が `rankStep`{.Agda} を関数 `rank`{.Agda} に変える。これは不透明のままにし、定義の方程式だけを使う。
<!--/-->

```agda
opaque
  rank : S → S
  rank = ∈-rec (λ _ → trunc) (λ _ → isSheafV♯) rankStep
```

<!--en-->
**Lemma** (`rank-compute`{.Agda}) The rank of `x`{.Agda} is `rankStep`{.Agda} applied to the ranks of its elements. This is the equation of the recursor, `∈-rec-eq`{.Agda}, for this step.
<!--zh-->
**引理** (`rank-compute`{.Agda}) `x`{.Agda} 的秩等于 `rankStep`{.Agda} 作用于其各元素之秩的结果。这是递归子针对这一步的方程 `∈-rec-eq`{.Agda}。
<!--ja-->
**補題** (`rank-compute`{.Agda}) `x`{.Agda} の階数は、その各要素の階数に `rankStep`{.Agda} を適用したものに等しい。これはこのステップに対する再帰子の方程式 `∈-rec-eq`{.Agda} である。
<!--/-->

```agda
  rank-compute : (x : S) → rank x ≡ rankStep x (λ y _ → rank y)
  rank-compute = ∈-rec-eq (λ _ → trunc) (λ _ → isSheafV♯) rankStep
```

<!--en-->
## Rank increases along membership

An element has smaller rank than the set containing it. The rank of `y`{.Agda} is a union of successors `sucV (rank w)`{.Agda}, one for each element `w`{.Agda} of `y`{.Agda}, and the membership `x ∈ᵗ y`{.Agda} lets us take `w = x`{.Agda}.

**Lemma** (`rank-mono`{.Agda}) If `x ∈ᵗ y`{.Agda}, then `rank x ∈ᵗ rank y`{.Agda}.
<!--zh-->
## 秩沿成员关系递增

元素的秩小于包含它的集合的秩。`y`{.Agda} 的秩是一族后继 `sucV (rank w)`{.Agda} 的并，`y`{.Agda} 的每个元素 `w`{.Agda} 对应一个后继，而成员关系 `x ∈ᵗ y`{.Agda} 让我们可以取 `w = x`{.Agda}。

**引理** (`rank-mono`{.Agda}) 若 `x ∈ᵗ y`{.Agda}，则 `rank x ∈ᵗ rank y`{.Agda}。
<!--ja-->
## 階数は帰属関係に沿って増大する

要素の階数は、それを含む集合の階数より小さい。`y`{.Agda} の階数は後者 `sucV (rank w)`{.Agda} の族の和集合であり、`y`{.Agda} の各要素 `w`{.Agda} に一つずつ対応する。帰属 `x ∈ᵗ y`{.Agda} により `w = x`{.Agda} と取れる。

**補題** (`rank-mono`{.Agda}) `x ∈ᵗ y`{.Agda} ならば `rank x ∈ᵗ rank y`{.Agda} である。
<!--/-->

```agda
rank-mono : (x y : S) → x ∈ᵗ y → rank x ∈ᵗ rank y
```

<!--en-->
**Proof** Rewrite `rank y`{.Agda} by `rank-compute`{.Agda}, so that the goal is membership in a union. The element `rank x`{.Agda} belongs to its own successor by `self∈sucV`{.Agda}, and this successor is the summand indexed by `m`{.Agda}, once we transport along the path `p`{.Agda} that identifies the `m`{.Agda}-th element of `y`{.Agda} with `x`{.Agda}. The union introduction `⋃ᶠ←`{.Agda} then gives the membership, with the index packaged as a sheaf existential by `∣_∣♯`{.Agda}.
<!--zh-->
**证明** 用 `rank-compute`{.Agda} 改写 `rank y`{.Agda}，目标就成了属于一个并。元素 `rank x`{.Agda} 由 `self∈sucV`{.Agda} 属于它自己的后继；沿路径 `p`{.Agda} 传输 (它把 `y`{.Agda} 的第 `m`{.Agda} 个元素等同于 `x`{.Agda}) 之后，这个后继就是下标为 `m`{.Agda} 的那一项。并的引入 `⋃ᶠ←`{.Agda} 随即给出所要的成员关系，下标由 `∣_∣♯`{.Agda} 包装为层化存在量化。
<!--ja-->
**証明** `rank y`{.Agda} を `rank-compute`{.Agda} で書き換えると、ゴールは和集合への所属になる。要素 `rank x`{.Agda} は `self∈sucV`{.Agda} により自分自身の後者に属し、パス `p`{.Agda} (`y`{.Agda} の `m`{.Agda} 番目の要素を `x`{.Agda} と同一視する) に沿って輸送すれば、この後者が添字 `m`{.Agda} の項になる。和集合の導入 `⋃ᶠ←`{.Agda} が所属を与え、添字は `∣_∣♯`{.Agda} によって層化存在量化として包まれる。
<!--/-->

```agda
rank-mono x y x∈y = subst (rank x ∈ᵗ_) (sym (rank-compute y))
  (⋃ᶠ← ∣ m , subst (λ w → rank x ∈ᵗ sucV (rank w)) (sym p) (self∈sucV (rank x)) ∣♯)
  where
```

<!--en-->
The index `m`{.Agda} and the path `p`{.Agda} are the fibre of the embedding `⟪ y ⟫↪`{.Agda} over `x`{.Agda}. The function `∈-asFiber`{.Agda} converts the membership proof `x∈y`{.Agda} into this pair.
<!--zh-->
下标 `m`{.Agda} 与路径 `p`{.Agda} 就是嵌入 `⟪ y ⟫↪`{.Agda} 在 `x`{.Agda} 上的纤维。函数 `∈-asFiber`{.Agda} 把成员关系的证明 `x∈y`{.Agda} 转换成这一对。
<!--ja-->
添字 `m`{.Agda} とパス `p`{.Agda} は、埋め込み `⟪ y ⟫↪`{.Agda} の `x`{.Agda} 上のファイバーである。関数 `∈-asFiber`{.Agda} が帰属の証明 `x∈y`{.Agda} をこの対に変換する。
<!--/-->

```agda
  m : ⟪ y ⟫
  m = ∈-asFiber x∈y .fst
  p : ⟪ y ⟫↪ m ≡ x
  p = ∈-asFiber x∈y .snd
```

<!--en-->
## Ranks are ordinals

Rank takes values among the ordinals. The proof is an induction along membership: the rank of `A`{.Agda} is a union of successors of ranks of elements, and ordinals are closed under successors and small unions.

**Lemma** (`rank-ord`{.Agda}) The rank of every set is an ordinal.
<!--zh-->
## 秩是序数

秩的取值总是序数。证明沿成员关系归纳：`A`{.Agda} 的秩是其各元素之秩的后继所组成的并，而序数对后继和小的并封闭。

**引理** (`rank-ord`{.Agda}) 每个集合的秩都是序数。
<!--ja-->
## 階数は順序数である

階数の値は常に順序数である。証明は帰属関係に沿った帰納による。`A`{.Agda} の階数は各要素の階数の後者の和集合であり、順序数は後者と小さな和集合について閉じている。

**補題** (`rank-ord`{.Agda}) すべての集合の階数は順序数である。
<!--/-->

```agda
rank-ord : (A : S) → IsOrd (rank A)
```

<!--en-->
**Proof** Induction along membership into null propositions needs a predicate with null values. Here it is `IsOrdₚ (rank A)`{.Agda}, null by `nullIsOrd`{.Agda}. What remains is the inductive step `step`{.Agda}.
<!--zh-->
**证明** 沿成员关系向零化命题归纳，需要取值为零化命题的谓词。这里取 `IsOrdₚ (rank A)`{.Agda}，它由 `nullIsOrd`{.Agda} 知是零化命题。剩下的是归纳步 `step`{.Agda}。
<!--ja-->
**証明** 零化命題への帰納には、値が零化命題である述語が要る。ここでは `IsOrdₚ (rank A)`{.Agda} をとり、`nullIsOrd`{.Agda} によって零化命題である。残るのは帰納ステップ `step`{.Agda} である。
<!--/-->

```agda
rank-ord = ∈-induction (λ A → IsOrdₚ (rank A)) (λ A → nullIsOrd (rank A)) step
  where
```

<!--en-->
Suppose that the rank of every element of `A`{.Agda} is an ordinal. Rewriting by `rank-compute`{.Agda}, the goal is that a union of successors is an ordinal. Each summand `sucV (rank (⟪ A ⟫↪ m))`{.Agda} is an ordinal by `suc-ord`{.Agda}, using the hypothesis `IH`{.Agda} at the element `⟪ A ⟫↪ m`{.Agda}, and `setUnion-ord`{.Agda} says that a small union of ordinals is an ordinal.
<!--zh-->
设 `A`{.Agda} 的每个元素的秩都是序数。用 `rank-compute`{.Agda} 改写之后，目标是一族后继之并为序数。每一项 `sucV (rank (⟪ A ⟫↪ m))`{.Agda} 由 `suc-ord`{.Agda} 是序数，所需的前提是归纳假设 `IH`{.Agda} 在元素 `⟪ A ⟫↪ m`{.Agda} 处的实例；`setUnion-ord`{.Agda} 则说小的序数族之并仍是序数。
<!--ja-->
`A`{.Agda} の各要素の階数が順序数であると仮定する。`rank-compute`{.Agda} で書き換えると、ゴールは後者の族の和集合が順序数であることになる。各項 `sucV (rank (⟪ A ⟫↪ m))`{.Agda} は、要素 `⟪ A ⟫↪ m`{.Agda} での帰納仮定 `IH`{.Agda} を使って `suc-ord`{.Agda} により順序数であり、`setUnion-ord`{.Agda} が小さな順序数の族の和集合は順序数であることを述べる。
<!--/-->

```agda
  step : (A : S) → (∀ y → y ∈ᵗ A → IsOrd (rank y)) → IsOrd (rank A)
  step A IH = subst IsOrd (sym (rank-compute A))
    (setUnion-ord ⟪ A ⟫ (λ m → sucV (rank (⟪ A ⟫↪ m)))
      (λ m → suc-ord (IH (⟪ A ⟫↪ m) (member A m))))
```

<!--en-->
## Ordinals bound ranks

An ordinal that exceeds the ranks of all elements of a set also exceeds every element of the rank of the set.

**Lemma** (`rank-upper`{.Agda}) Let `β`{.Agda} be an ordinal such that `rank y ∈ᵗ β`{.Agda} for every `y`{.Agda} with `y ∈ᵗ A`{.Agda}. Then every `x`{.Agda} with `x ∈ᵗ rank A`{.Agda} satisfies `x ∈ᵗ β`{.Agda}.
<!--zh-->
## 序数是秩的上界

若一个序数超过集合各元素的秩，它也超过该集合之秩的每个元素。

**引理** (`rank-upper`{.Agda}) 设 `β`{.Agda} 是序数，且对每个满足 `y ∈ᵗ A`{.Agda} 的 `y`{.Agda} 都有 `rank y ∈ᵗ β`{.Agda}。则每个满足 `x ∈ᵗ rank A`{.Agda} 的 `x`{.Agda} 都满足 `x ∈ᵗ β`{.Agda}。
<!--ja-->
## 順序数は階数の上界を与える

集合の各要素の階数を超える順序数は、その集合の階数の各要素も超える。

**補題** (`rank-upper`{.Agda}) `β`{.Agda} を順序数とし、`y ∈ᵗ A`{.Agda} を満たす任意の `y`{.Agda} について `rank y ∈ᵗ β`{.Agda} であるとする。このとき `x ∈ᵗ rank A`{.Agda} を満たす任意の `x`{.Agda} は `x ∈ᵗ β`{.Agda} を満たす。
<!--/-->

```agda
rank-upper : (A β : S) → IsOrd β
           → ((y : S) → y ∈ᵗ A → rank y ∈ᵗ β)
           → (x : S) → x ∈ᵗ rank A → x ∈ᵗ β
```

<!--en-->
**Proof** Let `x ∈ᵗ rank A`{.Agda}. Rewriting by `rank-compute`{.Agda} and applying `⋃ᶠ→`{.Agda} yields a sheaf existential of an index `m`{.Agda} for which `x`{.Agda} lies in the successor of the rank of the `m`{.Agda}-th element. The goal `x ∈ᵗ β`{.Agda} is a null proposition, so `rec♯`{.Agda} eliminates the sheaf existential into it and lets us use `m`{.Agda} as if it were given. This is the function `inSuc`{.Agda}.
<!--zh-->
**证明** 设 `x ∈ᵗ rank A`{.Agda}。用 `rank-compute`{.Agda} 改写并应用 `⋃ᶠ→`{.Agda}，得到一个下标 `m`{.Agda} 的层化存在量化，对该下标 `x`{.Agda} 落在第 `m`{.Agda} 个元素之秩的后继中。目标 `x ∈ᵗ β`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 能把层化存在量化消去到它之中，使我们可以把 `m`{.Agda} 当作已给定的下标来用。这就是函数 `inSuc`{.Agda}。
<!--ja-->
**証明** `x ∈ᵗ rank A`{.Agda} とする。`rank-compute`{.Agda} で書き換えて `⋃ᶠ→`{.Agda} を適用すると、`x`{.Agda} が `m`{.Agda} 番目の要素の階数の後者に属するような添字 `m`{.Agda} の層化存在量化が得られる。ゴール `x ∈ᵗ β`{.Agda} は零化命題なので、`rec♯`{.Agda} が層化存在量化をそこへ除去し、`m`{.Agda} を与えられたものとして使える。これが関数 `inSuc`{.Agda} である。
<!--/-->

```agda
rank-upper A β oβ bound x hx = rec♯ ((x ∈ˢ β) .fst) ((x ∈ˢ β) .snd) inSuc
  (⋃ᶠ→ (subst (x ∈ᵗ_) (rank-compute A) hx))
  where
```

<!--en-->
The hypothesis `bound`{.Agda} applies to the `m`{.Agda}-th element of `A`{.Agda}, which is an element by `member`{.Agda}. This gives `below m`{.Agda}: the rank of that element belongs to `β`{.Agda}.
<!--zh-->
假设 `bound`{.Agda} 可作用于 `A`{.Agda} 的第 `m`{.Agda} 个元素，它由 `member`{.Agda} 确是 `A`{.Agda} 的元素。由此得到 `below m`{.Agda}：该元素的秩属于 `β`{.Agda}。
<!--ja-->
仮定 `bound`{.Agda} は `A`{.Agda} の `m`{.Agda} 番目の要素に適用できる。それが `A`{.Agda} の要素であることは `member`{.Agda} による。これにより、その要素の階数が `β`{.Agda} に属するという `below m`{.Agda} が得られる。
<!--/-->

```agda
  below : (m : ⟪ A ⟫) → rank (⟪ A ⟫↪ m) ∈ᵗ β
  below m = bound (⟪ A ⟫↪ m) (member A m)
```

<!--en-->
Membership in the successor `sucV (rank (⟪ A ⟫↪ m))`{.Agda} is again a sheaf existential of two cases, by `∈sucV→`{.Agda}. If `x`{.Agda} belongs to that rank, the transitivity of the ordinal `β`{.Agda}, applied to `below m`{.Agda}, gives `x ∈ᵗ β`{.Agda}. If `x`{.Agda} equals that rank, transporting `below m`{.Agda} along the equation gives `x ∈ᵗ β`{.Agda}. Thus `x ∈ᵗ β`{.Agda} in both cases.
<!--zh-->
属于后继 `sucV (rank (⟪ A ⟫↪ m))`{.Agda} 同样是两种情形的层化存在量化，由 `∈sucV→`{.Agda} 给出。若 `x`{.Agda} 属于那个秩，序数 `β`{.Agda} 的传递性作用于 `below m`{.Agda}，得到 `x ∈ᵗ β`{.Agda}。若 `x`{.Agda} 等于那个秩，沿这个等式传输 `below m`{.Agda}，同样得到 `x ∈ᵗ β`{.Agda}。因此在两种情形下都有 `x ∈ᵗ β`{.Agda}。
<!--ja-->
後者 `sucV (rank (⟪ A ⟫↪ m))`{.Agda} への所属も、`∈sucV→`{.Agda} により二つの場合の層化存在量化である。`x`{.Agda} がその階数に属するなら、順序数 `β`{.Agda} の推移性を `below m`{.Agda} に適用して `x ∈ᵗ β`{.Agda} を得る。`x`{.Agda} がその階数に等しいなら、等式に沿って `below m`{.Agda} を輸送して `x ∈ᵗ β`{.Agda} を得る。したがってどちらの場合も `x ∈ᵗ β`{.Agda} である。
<!--/-->

```agda
  inSuc : Σ[ m ∶ ⟪ A ⟫ ] (x ∈ᵗ sucV (rank (⟪ A ⟫↪ m))) → x ∈ᵗ β
  inSuc (m , hm) = rec♯ ((x ∈ˢ β) .fst) ((x ∈ˢ β) .snd)
    (⊎-rec (λ h → oβ .fst h (below m)) (λ q → subst (_∈ᵗ β) (sym q) (below m)))
    (∈sucV→ hm)
```

<!--en-->
## An ordinal is its own rank

Rank does not move an ordinal. The elements of an ordinal `A`{.Agda} are ordinals whose ranks are themselves, by induction, and the union of their successors is `A`{.Agda} again. Two sets of the hierarchy are equal once they have the same elements, so the proof compares the elements of `rank A`{.Agda} and of `A`{.Agda}.

**Theorem** (`rank-fix`{.Agda}) For every ordinal `A`{.Agda}, `rank A ≡ A`{.Agda}.
<!--zh-->
## 序数的秩是它自身

秩不改变序数。序数 `A`{.Agda} 的元素都是序数，由归纳它们的秩就是它们自身，而这些后继之并又是 `A`{.Agda}。累积层级中的两个集合只要元素相同就相等，所以证明比较 `rank A`{.Agda} 与 `A`{.Agda} 的元素。

**定理** (`rank-fix`{.Agda}) 对每个序数 `A`{.Agda}，`rank A ≡ A`{.Agda}。
<!--ja-->
## 順序数の階数はそれ自身である

階数は順序数を動かさない。順序数 `A`{.Agda} の要素は順序数であり、帰納によりその階数はそれ自身で、それらの後者の和集合は再び `A`{.Agda} になる。累積階層の二つの集合は要素が同じなら等しいので、証明は `rank A`{.Agda} と `A`{.Agda} の要素を比較する。

**定理** (`rank-fix`{.Agda}) すべての順序数 `A`{.Agda} について `rank A ≡ A`{.Agda} である。
<!--/-->

```agda
rank-fix : (A : S) → IsOrd A → rank A ≡ A
```

<!--en-->
**Proof** We induct along membership once more. The predicate `Z`{.Agda} states that if `A`{.Agda} is an ordinal then `rank A ≡ A`{.Agda}. It is a proposition because the hierarchy is an h-set.
<!--zh-->
**证明** 再一次沿成员关系归纳。谓词 `Z`{.Agda} 说：若 `A`{.Agda} 是序数，则 `rank A ≡ A`{.Agda}。它是命题，因为累积层级是 h-集合。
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
The predicate is null. Let `P`{.Agda} be irrefutable and suppose `Z A`{.Agda} holds on every point of `P`{.Agda}. For an ordinal `A`{.Agda}, the equation `rank A ≡ A`{.Agda} then holds on every point of `P`{.Agda}, and it holds outright because the hierarchy is separated for irrefutable propositions, by `sep`{.Agda}.
<!--zh-->
这个谓词是零化的。设 `P`{.Agda} 不可反驳，并设 `Z A`{.Agda} 在 `P`{.Agda} 的每一点成立。对序数 `A`{.Agda}，等式 `rank A ≡ A`{.Agda} 便在 `P`{.Agda} 的每一点成立；而累积层级对不可反驳命题是分离的，即 `sep`{.Agda}，所以这个等式直接成立。
<!--ja-->
この述語は零化的である。`P`{.Agda} を反論不能とし、`Z A`{.Agda} が `P`{.Agda} の各点で成り立つとする。順序数 `A`{.Agda} について等式 `rank A ≡ A`{.Agda} は `P`{.Agda} の各点で成り立ち、累積階層は反論不能な命題に関して分離的、すなわち `sep`{.Agda} なので、この等式はそのまま成り立つ。
<!--/-->

```agda
  nullZ : (A : S) → isNull ℓ (Z A)
  nullZ A P d f o = sep P d (rank A) A λ p → f p o
```

<!--en-->
In the inductive step, we may assume `rank y ≡ y`{.Agda} for every element `y`{.Agda} of `A`{.Agda} that is an ordinal.
<!--zh-->
在归纳步中，对 `A`{.Agda} 的每个是序数的元素 `y`{.Agda}，可以假设 `rank y ≡ y`{.Agda}。
<!--ja-->
帰納ステップでは、`A`{.Agda} の順序数である各要素 `y`{.Agda} について `rank y ≡ y`{.Agda} と仮定してよい。
<!--/-->

```agda
  step : (A : S) → (∀ y → y ∈ᵗ A → IsOrd y → rank y ≡ y)
       → IsOrd A → rank A ≡ A
```

<!--en-->
Let `A`{.Agda} be an ordinal. By `extensionalV`{.Agda} it suffices to show, for each `x`{.Agda}, that the truth values of `x ∈ˢ rank A`{.Agda} and `x ∈ˢ A`{.Agda} are equal. For null truth values, logical equivalence is enough, by `Ω♯⁺≡`{.Agda}. The two implications are `toA`{.Agda} and `fromA`{.Agda}.
<!--zh-->
设 `A`{.Agda} 是序数。由 `extensionalV`{.Agda}，只需对每个 `x`{.Agda} 证明 `x ∈ˢ rank A`{.Agda} 与 `x ∈ˢ A`{.Agda} 的真值相等。对零化命题的真值，逻辑等价就够了，这是 `Ω♯⁺≡`{.Agda}。两个方向分别是 `toA`{.Agda} 与 `fromA`{.Agda}。
<!--ja-->
`A`{.Agda} を順序数とする。`extensionalV`{.Agda} により、各 `x`{.Agda} について `x ∈ˢ rank A`{.Agda} と `x ∈ˢ A`{.Agda} の真理値が等しいことを示せば十分である。零化命題の真理値については、`Ω♯⁺≡`{.Agda} により論理的同値で足りる。二つの含意が `toA`{.Agda} と `fromA`{.Agda} である。
<!--/-->

```agda
  step A IH ordA = extensionalV (λ x → Ω♯⁺≡ (toA x) (fromA x))
    where
```

<!--en-->
For `toA`{.Agda}, apply `rank-upper`{.Agda} with `β = A`{.Agda}. Its hypothesis asks that `rank y ∈ᵗ A`{.Agda} for every element `y`{.Agda} of `A`{.Agda}. Such a `y`{.Agda} is an ordinal by `mem-ord`{.Agda}, so the induction hypothesis rewrites `rank y`{.Agda} to `y`{.Agda}, and `y ∈ᵗ A`{.Agda} is given.
<!--zh-->
对 `toA`{.Agda}，取 `β = A`{.Agda} 应用 `rank-upper`{.Agda}。它的前提要求对 `A`{.Agda} 的每个元素 `y`{.Agda} 都有 `rank y ∈ᵗ A`{.Agda}。这样的 `y`{.Agda} 由 `mem-ord`{.Agda} 是序数，所以归纳假设把 `rank y`{.Agda} 改写为 `y`{.Agda}，而 `y ∈ᵗ A`{.Agda} 是已知的。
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

Rank sends a set to the union of the successors of the ranks of its elements (`rank-compute`{.Agda}). It increases along membership (`rank-mono`{.Agda}), takes ordinal values (`rank-ord`{.Agda}), is bounded by any ordinal above the ranks of the elements (`rank-upper`{.Agda}), and fixes every ordinal (`rank-fix`{.Agda}). Thus the rank of an ordinal is the ordinal itself, and the rank of any set is the smallest ordinal, with respect to inclusion, that contains the ranks of its elements.
<!--zh-->
## 小结

秩把集合送到其各元素之秩的后继之并 (`rank-compute`{.Agda})。它沿成员关系递增 (`rank-mono`{.Agda})，取值为序数 (`rank-ord`{.Agda})，以任何高于各元素之秩的序数为上界 (`rank-upper`{.Agda})，并且固定每个序数 (`rank-fix`{.Agda})。因此序数的秩就是序数自身，而任意集合的秩是以包含关系衡量、含有其各元素之秩的最小序数。
<!--ja-->
## まとめ

階数は集合を、その各要素の階数の後者の和集合に送る (`rank-compute`{.Agda})。階数は帰属関係に沿って増大し (`rank-mono`{.Agda})、順序数の値をとり (`rank-ord`{.Agda})、各要素の階数より上にある任意の順序数で抑えられ (`rank-upper`{.Agda})、すべての順序数を固定する (`rank-fix`{.Agda})。したがって順序数の階数はその順序数自身であり、任意の集合の階数は、その各要素の階数を含む順序数のうち、包含関係について最小のものである。
<!--/-->
