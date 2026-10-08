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
open import Base.DoubleNegationSheaf using ( Ω₀ )
open import Base.InternalClassical using ( isEssSmall )
```

<!--en-->
This chapter assigns to each constructible set the index of the least stage that contains it. It first shows that a property of ordinals valued in null propositions with small copies, once some ordinal satisfies it, has a least such ordinal, `LeastOrd`{.Agda}, unique by `least-unique`{.Agda} and extracted from a sheaf existential; specializing to membership in a stage gives the function `stage`{.Agda}, with `stage-ord`{.Agda}, `stage-mem`{.Agda} and `stage-earliest`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω₀r`{.Agda}, an instance of Ω¬¬-resizing, one half of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章为每个可构造集合指定包含它的最小[层]{.term-ref #stage}的索引。首先证明：对取值于零化命题且有小副本的序数性质，只要某个序数满足它，就存在满足它的最小序数 `LeastOrd`{.Agda}，其唯一性由 `least-unique`{.Agda} 给出，并从层化存在量化中提取；再特化为属于某一[层]{.term-ref #stage}这一性质，便得到函数 `stage`{.Agda}，以及 `stage-ord`{.Agda}、`stage-mem`{.Agda} 与 `stage-earliest`{.Agda}。本章以宇宙等级 `ℓ`{.Agda} 和稳定命题宇宙降级 `Ω₀r`{.Agda} 为参数；后者是层化命题宇宙降级的一半，而层化命题宇宙降级是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は各構成可能集合に、それを含む最小の[段階の添字]{.term-intro #stage-index}を割り当てる。まず、零化命題に値をとり小さな複製をもつ順序数の性質は、ある順序数がそれを満たせば、それを満たす最小の順序数 `LeastOrd`{.Agda} をもち、その一意性は `least-unique`{.Agda} で与えられ、層化存在量化から取り出されることを示す。次に段階への所属という性質に特殊化して関数 `stage`{.Agda} と、`stage-ord`{.Agda}、`stage-mem`{.Agda}、`stage-earliest`{.Agda} を得る。本章は宇宙レベル `ℓ`{.Agda} と安定命題宇宙リサイズ `Ω₀r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である層化命題宇宙リサイズの半分である。
<!--/-->

```agda
module L.Stage {ℓ : Level} (Ω₀r : isEssSmall (Ω₀ ℓ)) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null∧; Ω♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯; null¬ )
open import Base.Impredicativity using ( hasSize )
open import Base.InternalClassical using ( byCasesˢ; ¬¬→∥∥♯₀; extract )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; sep; trunc; 𝒮ᵥ; isSheafV♯; ∈-induction; ∈-small )
open import V.Presentation {ℓ} Ω₀r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import L.Constructible {ℓ} Ω₀r using ( IsOrd; IsOrdₚ; isPropIsOrd; nullIsOrd; Lset; isL )
open import L.Ordinal {ℓ} Ω₀r using ( mem-ord )
open import L.Ordinal.Linear {ℓ} Ω₀r using ( Tri; ord-tri )
```

<!--en-->
## Least ordinals

A constructible set appears in the stages from some index on. To name its stage we need a least ordinal, but the existence of the stages is known only as a sheaf existential, which cannot be opened to produce data. Two facts remove this obstacle. A property of ordinals with null values and small copies that some ordinal satisfies is satisfied by a least ordinal, and a least ordinal is unique, so it can be recovered as data by definite description.
<!--zh-->
## 最小序数

可构造集合从某个索引起出现在各[层]{.term-ref #stage}中。要命名它的[层]{.term-ref #stage}，需要一个最小序数，而各[层]{.term-ref #stage}的存在只是一个层化存在量化，不能被打开以产生数据。两个事实消除了这一障碍。取值于零化命题、有小副本、且被某个序数满足的序数性质，必有一个满足它的最小序数；而最小序数是唯一的，所以可以通过限定摹状词把它作为数据取回。
<!--ja-->
## 最小の順序数

構成可能集合は、ある添字から先の段階に現れる。その段階に名前を付けるには最小の順序数が要るが、段階の存在は層化存在量化としてしか分かっておらず、そこからデータを取り出すことはできない。この障害は二つの事実で取り除かれる。零化命題に値をとり小さな複製をもつ順序数の性質は、ある順序数がそれを満たすなら、それを満たす最小の順序数をもつ。そして最小の順序数は一意なので、確定記述によってデータとして取り戻せる。
<!--/-->

<!--en-->
As in the previous chapters, we work in the hierarchy with its structure `𝒮ᵥ`{.Agda}, write `x ∈ᵗ y`{.Agda} for the membership type, and decide propositions with small copies by `byCasesˢ`{.Agda}. A small copy of the property is therefore a hypothesis of the existence theorems below; membership in a stage has one with no assumption (`∈-small`{.Agda}), and a chapter that needs a least ordinal for an unbounded property supplies the copy from null resizing.
<!--zh-->
与前面各章一样，我们在累积层级及其结构 `𝒮ᵥ`{.Agda} 中工作，用 `x ∈ᵗ y`{.Agda} 表示成员关系的类型，并用 `byCasesˢ`{.Agda} 判定有小副本的命题。因此性质的小副本是下面存在性定理的前提；属于某一[层]{.term-ref #stage}这一性质无需任何假设就有小副本 (`∈-small`{.Agda})，而需要无界性质之最小序数的章节则由零化命题降级提供副本。
<!--ja-->
これまでの章と同様に、累積階層とその構造 `𝒮ᵥ`{.Agda} の中で議論し、帰属の型を `x ∈ᵗ y`{.Agda} と書き、小さな複製をもつ命題を `byCasesˢ`{.Agda} で判定する。したがって性質の小さな複製は、以下の存在定理の仮定である。段階への所属は仮定なしに複製をもち (`∈-small`{.Agda})、有界でない性質の最小の順序数を必要とする章は、零化命題リサイズから複製を与える。
<!--/-->

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv )
```

<!--en-->
The module below fixes a property `P`{.Agda} of sets whose values are null propositions. An ordinal `α`{.Agda} is least for `P`{.Agda} when no ordinal element `γ`{.Agda} of `α`{.Agda} satisfies `P`{.Agda}.
<!--zh-->
下面的模块固定一个性质 `P`{.Agda}，它在集合上取值于零化命题。若 `α`{.Agda} 的任何序数元素 `γ`{.Agda} 都不满足 `P`{.Agda}，就称序数 `α`{.Agda} 对 `P`{.Agda} 是最小的。
<!--ja-->
次のモジュールは、集合上で零化命題に値をとる性質 `P`{.Agda} を固定する。`α`{.Agda} の順序数である要素 `γ`{.Agda} がどれも `P`{.Agda} を満たさないとき、順序数 `α`{.Agda} は `P`{.Agda} について最小であるという。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (P : S → Ω♯ ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`isLeastOrd`{.Agda}) For a set `α`{.Agda}, the type `isLeastOrd α`{.Agda} says that every ordinal `γ`{.Agda} satisfying `P`{.Agda} fails to belong to `α`{.Agda}.
<!--zh-->
**定义** (`isLeastOrd`{.Agda}) 对集合 `α`{.Agda}，类型 `isLeastOrd α`{.Agda} 说：每个满足 `P`{.Agda} 的序数 `γ`{.Agda} 都不属于 `α`{.Agda}。
<!--ja-->
**定義** (`isLeastOrd`{.Agda}) 集合 `α`{.Agda} について、型 `isLeastOrd α`{.Agda} は、`P`{.Agda} を満たすすべての順序数 `γ`{.Agda} が `α`{.Agda} に属さないことを述べる。
<!--/-->

```agda
  isLeastOrd : S → Type (ℓ-suc ℓ)
  isLeastOrd α = (γ : S) → IsOrd γ → ⟨ P γ ⟩♯ → γ ∈ᵗ α → ⊥₀
```

<!--en-->
**Lemma** (`isPropIsLeastOrd`{.Agda}) Being least is a proposition, since it is a function into the empty type.
<!--zh-->
**引理** (`isPropIsLeastOrd`{.Agda}) 最小性是命题，因为它是通向空类型的函数。
<!--ja-->
**補題** (`isPropIsLeastOrd`{.Agda}) 最小であることは命題である。それは空型への関数だからである。
<!--/-->

```agda
  private
    isPropIsLeastOrd : (α : S) → isProp (isLeastOrd α)
    isPropIsLeastOrd α = isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isProp⊥
```

<!--en-->
**Definition** (`Least`{.Agda}) A set `α`{.Agda} is a least witness when it is an ordinal, satisfies `P`{.Agda}, and is least. This is a proposition, being a product of propositions.
<!--zh-->
**定义** (`Least`{.Agda}) 集合 `α`{.Agda} 是最小见证，当且仅当它是序数、满足 `P`{.Agda}，并且是最小的。它是命题，因为它是若干命题的积。
<!--ja-->
**定義** (`Least`{.Agda}) 集合 `α`{.Agda} は、順序数であり、`P`{.Agda} を満たし、かつ最小であるとき、最小の証人であるという。これは命題の積なので命題である。
<!--/-->

```agda
    Least : S → hProp (ℓ-suc ℓ)
    Least α = (IsOrd α × ⟨ P α ⟩♯ × isLeastOrd α)
            , isProp× (isPropIsOrd α) (isProp× (P α .fst .snd) (isPropIsLeastOrd α))
```

<!--en-->
**Lemma** (`nullLeast`{.Agda}) The proposition `Least α`{.Agda} is null. The first two components are null by `nullIsOrd`{.Agda} and by the nullness of the values of `P`{.Agda}. The third is a negation, and a negation is null: given a family `f`{.Agda} over an irrefutable proposition `Q`{.Agda}, the function `λ q → f q γ o p m`{.Agda} refutes `Q`{.Agda}, which irrefutability excludes.
<!--zh-->
**引理** (`nullLeast`{.Agda}) 命题 `Least α`{.Agda} 是零化命题。前两个分量分别由 `nullIsOrd`{.Agda} 以及 `P`{.Agda} 取值的零化性知是零化命题。第三个分量是否定，而否定是零化命题：给定不可反驳命题 `Q`{.Agda} 上的族 `f`{.Agda}，函数 `λ q → f q γ o p m`{.Agda} 反驳 `Q`{.Agda}，而不可反驳性排除了这一点。
<!--ja-->
**補題** (`nullLeast`{.Agda}) 命題 `Least α`{.Agda} は零化命題である。最初の二つの成分は、`nullIsOrd`{.Agda} と `P`{.Agda} の値の零化性により零化命題である。第三の成分は否定であり、否定は零化命題である。反論不能な命題 `Q`{.Agda} 上の族 `f`{.Agda} に対し、関数 `λ q → f q γ o p m`{.Agda} は `Q`{.Agda} を反駁するが、反論不能性がそれを排除する。
<!--/-->

```agda
    nullLeast : (α : S) → isNull ℓ (Least α)
    nullLeast α = null∧ ℓ (IsOrdₚ α) (P α .fst ∧ (isLeastOrd α , isPropIsLeastOrd α)) (nullIsOrd α)
      (null∧ ℓ (P α .fst) (isLeastOrd α , isPropIsLeastOrd α) (P α .snd)
        λ Q d f γ o p m → d λ q → f q γ o p m)
```

<!--en-->
**Definition** (`LeastOrd`{.Agda}) The type of least ordinals for `P`{.Agda} consists of the sets `α`{.Agda} together with a proof of `Least α`{.Agda}.
<!--zh-->
**定义** (`LeastOrd`{.Agda}) `P`{.Agda} 的最小序数的类型，由集合 `α`{.Agda} 连同 `Least α`{.Agda} 的证明组成。
<!--ja-->
**定義** (`LeastOrd`{.Agda}) `P`{.Agda} の最小の順序数の型は、集合 `α`{.Agda} と `Least α`{.Agda} の証明の組からなる。
<!--/-->

```agda
  LeastOrd : Type (ℓ-suc ℓ)
  LeastOrd = Σ[ α ∶ S ] ⟨ Least α ⟩
```

<!--en-->
**Lemma** (`least-unique`{.Agda}) Two least witnesses are equal.
<!--zh-->
**引理** (`least-unique`{.Agda}) 两个最小见证相等。
<!--ja-->
**補題** (`least-unique`{.Agda}) 二つの最小の証人は等しい。
<!--/-->

```agda
  least-unique : (α α' : S) → ⟨ Least α ⟩ → ⟨ Least α' ⟩ → α ≡ α'
```

<!--en-->
**Proof** The sheaf existential from `ord-tri`{.Agda} compares the two ordinals. The goal `α ≡ α'`{.Agda} is null, because the hierarchy is separated for irrefutable propositions, by `sep`{.Agda}, so `rec♯`{.Agda} lets us consider the three alternatives one at a time, in the function `decide`{.Agda}.
<!--zh-->
**证明** `ord-tri`{.Agda} 给出的层化存在量化比较这两个序数。目标 `α ≡ α'`{.Agda} 是零化命题，因为累积层级对不可反驳命题是分离的，即 `sep`{.Agda}，所以 `rec♯`{.Agda} 允许我们逐个考虑这三种情形，即函数 `decide`{.Agda}。
<!--ja-->
**証明** `ord-tri`{.Agda} が与える層化存在量化が二つの順序数を比較する。ゴール `α ≡ α'`{.Agda} は、累積階層が反論不能な命題に関して分離的、すなわち `sep`{.Agda} なので零化命題であり、`rec♯`{.Agda} により三つの場合を一つずつ考えられる。これが関数 `decide`{.Agda} である。
<!--/-->

```agda
  least-unique α α' (ordα , pα , leastα) (ordα' , pα' , leastα') =
    rec♯ ((α ≡ α') , trunc α α') (λ Q d f → sep Q d α α' f) decide (ord-tri α ordα α' ordα')
    where
```

<!--en-->
If `α ∈ᵗ α'`{.Agda}, then `α`{.Agda} is an ordinal satisfying `P`{.Agda} below `α'`{.Agda}, which contradicts the leastness of `α'`{.Agda}. The case `α'∈α`{.Agda} is symmetric, and the middle case is the equation we want.
<!--zh-->
若 `α ∈ᵗ α'`{.Agda}，则 `α`{.Agda} 是 `α'`{.Agda} 之下满足 `P`{.Agda} 的序数，与 `α'`{.Agda} 的最小性矛盾。情形 `α'∈α`{.Agda} 对称，而中间的情形正是所要的等式。
<!--ja-->
`α ∈ᵗ α'`{.Agda} なら、`α`{.Agda} は `α'`{.Agda} の下にあって `P`{.Agda} を満たす順序数であり、`α'`{.Agda} の最小性に反する。`α'∈α`{.Agda} の場合は対称的で、中間の場合が求める等式である。
<!--/-->

```agda
    decide : Tri α α' → α ≡ α'
    decide (inl α∈α')       = ⊥₀-rec (leastα' α ordα pα α∈α')
    decide (inr (inl e))    = e
    decide (inr (inr α'∈α)) = ⊥₀-rec (leastα α' ordα' pα' α'∈α)
```

<!--en-->
**Lemma** (`leastOrdBelow`{.Agda}) If `P`{.Agda} has small copies `sP`{.Agda} and an ordinal `α`{.Agda} satisfies `P`{.Agda}, then a least ordinal for `P`{.Agda} exists as a sheaf existential.
<!--zh-->
**引理** (`leastOrdBelow`{.Agda}) 若 `P`{.Agda} 有小副本 `sP`{.Agda}，且序数 `α`{.Agda} 满足 `P`{.Agda}，则 `P`{.Agda} 的最小序数以层化存在量化的形式存在。
<!--ja-->
**補題** (`leastOrdBelow`{.Agda}) `P`{.Agda} が小さな複製 `sP`{.Agda} をもち、順序数 `α`{.Agda} が `P`{.Agda} を満たすなら、`P`{.Agda} について最小の順序数が層化存在量化として存在する。
<!--/-->

```agda
  leastOrdBelow : ((β : S) → hasSize ℓ (P β .fst))
                → (α : S) → IsOrd α → ⟨ P α ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ]
```

<!--en-->
**Proof** We induct along membership on `α`{.Agda}, into the null proposition `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda}.
<!--zh-->
**证明** 对 `α`{.Agda} 沿成员关系归纳，目标是零化命题 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda}。
<!--ja-->
**証明** `α`{.Agda} について帰属関係に沿って、零化命題 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} への帰納を行う。
<!--/-->

```agda
  leastOrdBelow sP = ∈-induction Z nullZ step
    where
```

<!--en-->
The predicate `Z`{.Agda} asks that an ordinal `α`{.Agda} satisfying `P`{.Agda} yield a least ordinal. It is a proposition because its target is.
<!--zh-->
谓词 `Z`{.Agda} 要求：满足 `P`{.Agda} 的序数 `α`{.Agda} 给出一个最小序数。它是命题，因为它的目标是命题。
<!--ja-->
述語 `Z`{.Agda} は、`P`{.Agda} を満たす順序数 `α`{.Agda} が最小の順序数を与えることを求める。目標が命題なので、これは命題である。
<!--/-->

```agda
    Z : S → hProp (ℓ-suc ℓ)
    Z α = (IsOrd α → ⟨ P α ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ])
        , isPropΠ λ _ → isPropΠ λ _ → ∥ LeastOrd ∥♯ₚ[ ℓ ] .snd
```

<!--en-->
It is null for the same reason: the target `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} is null.
<!--zh-->
它因同样的原因是零化的：目标 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} 是零化命题。
<!--ja-->
同じ理由でこれは零化的である。目標 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} が零化命題だからである。
<!--/-->

```agda
    nullZ : (α : S) → isNull ℓ (Z α)
    nullZ α Q d f o p = null∥∥♯ _ Q d λ q → f q o p
```

<!--en-->
In the inductive step, the hypothesis `IH`{.Agda} gives a least ordinal below `α`{.Agda} from any ordinal element of `α`{.Agda} that satisfies `P`{.Agda}.
<!--zh-->
在归纳步中，对 `α`{.Agda} 的任何满足 `P`{.Agda} 的序数元素，假设 `IH`{.Agda} 都给出一个最小序数。
<!--ja-->
帰納ステップでは、`α`{.Agda} の要素で `P`{.Agda} を満たす順序数があれば、仮定 `IH`{.Agda} が最小の順序数を与える。
<!--/-->

```agda
    step : (α : S) → (∀ β → β ∈ᵗ α → IsOrd β → ⟨ P β ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ])
         → IsOrd α → ⟨ P α ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ]
```

<!--en-->
The proposition `Smaller`{.Agda} says that some element of `α`{.Agda} satisfies `P`{.Agda}; that element is an ordinal by `mem-ord`{.Agda}. We split on it with `byCasesˢ`{.Agda}, through its small copy `smallSmaller`{.Agda}. If it holds, `rec♯`{.Agda} eliminates the sheaf existential into the null goal, and `IH`{.Agda} applied to the witness gives a least ordinal. If it fails, then `α`{.Agda} itself is least: an ordinal `γ`{.Agda} below `α`{.Agda} satisfying `P`{.Agda} would make `Smaller`{.Agda} hold, contradicting `¬S`{.Agda}.
<!--zh-->
命题 `Smaller`{.Agda} 说 `α`{.Agda} 有某个元素满足 `P`{.Agda}；由 `mem-ord`{.Agda}，这个元素是序数。我们经由它的小副本 `smallSmaller`{.Agda}，用 `byCasesˢ`{.Agda} 对它分情形。若它成立，`rec♯`{.Agda} 把层化存在量化消去到零化的目标中，`IH`{.Agda} 作用于见证便给出一个最小序数。若它不成立，则 `α`{.Agda} 本身是最小的：`α`{.Agda} 之下满足 `P`{.Agda} 的序数 `γ`{.Agda} 会使 `Smaller`{.Agda} 成立，与 `¬S`{.Agda} 矛盾。
<!--ja-->
命題 `Smaller`{.Agda} は、`α`{.Agda} のある要素が `P`{.Agda} を満たすことを述べる。その要素は `mem-ord`{.Agda} により順序数である。これをその小さな複製 `smallSmaller`{.Agda} を通して `byCasesˢ`{.Agda} で場合分けする。成り立つなら、`rec♯`{.Agda} が層化存在量化を零化命題であるゴールへ除去し、証人に `IH`{.Agda} を適用して最小の順序数を得る。成り立たないなら、`α`{.Agda} 自身が最小である。`α`{.Agda} の下にあって `P`{.Agda} を満たす順序数 `γ`{.Agda} があれば `Smaller`{.Agda} が成り立ち、`¬S`{.Agda} に反するからである。
<!--/-->

```agda
    step α IH ordα pα = byCasesˢ Smaller smallSmaller ∥ LeastOrd ∥♯ₚ[ ℓ ] (null∥∥♯ _)
      (rec♯ ∥ LeastOrd ∥♯ₚ[ ℓ ] (null∥∥♯ _)
        λ t → IH (t .fst) (t .snd .fst) (mem-ord {A = α} ordα (t .fst) (t .snd .fst)) (t .snd .snd))
      (λ ¬S → ∣ α , (ordα , pα , λ γ ordγ pγ γ∈α → ¬S ∣ γ , (γ∈α , pγ) ∣♯) ∣♯)
      where
```

<!--en-->
The proposition `Smaller`{.Agda} is the sheaf existential of an element of `α`{.Agda} satisfying `P`{.Agda}. It lives at level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
命题 `Smaller`{.Agda} 是「`α`{.Agda} 有满足 `P`{.Agda} 的元素」的层化存在量化。它位于等级 `ℓ-suc ℓ`{.Agda}。
<!--ja-->
命題 `Smaller`{.Agda} は、「`α`{.Agda} に `P`{.Agda} を満たす要素がある」ことの層化存在量化である。これはレベル `ℓ-suc ℓ`{.Agda} にある。
<!--/-->

```agda
      Smaller : hProp (ℓ-suc ℓ)
      Smaller = ∥ Σ[ β ∶ S ] ((β ∈ᵗ α) × ⟨ P β ⟩♯) ∥♯ₚ[ ℓ ]
```

<!--en-->
`Smaller`{.Agda} has a small copy: the double negation of the mere existence of a name in `⟪ α ⟫`{.Agda} whose member satisfies the small copy of `P`{.Agda}. At level `ℓ`{.Agda} that double negation is the sheaf existential (`¬¬→∥∥♯₀`{.Agda}), and `∈-asFiber`{.Agda} gives every element of `α`{.Agda} a name.
<!--zh-->
`Smaller`{.Agda} 有小副本：它是「`⟪ α ⟫`{.Agda} 中存在一个名字，其成员满足 `P`{.Agda} 的小副本」这一仅仅存在的双重否定。在等级 `ℓ`{.Agda} 上，这个双重否定就是层化存在量化 (`¬¬→∥∥♯₀`{.Agda})，而 `∈-asFiber`{.Agda} 为 `α`{.Agda} 的每个元素给出名字。
<!--ja-->
`Smaller`{.Agda} は小さな複製をもつ。それは、`⟪ α ⟫`{.Agda} の中に、成員が `P`{.Agda} の小さな複製を満たす名前が単に存在することの二重否定である。レベル `ℓ`{.Agda} ではその二重否定が層化存在量化であり (`¬¬→∥∥♯₀`{.Agda})、`∈-asFiber`{.Agda} は `α`{.Agda} のすべての要素に名前を与える。
<!--/-->

```agda
      W : hProp ℓ
      W = ∃[ m ∶ ⟪ α ⟫ ] sP (⟪ α ⟫↪ m) .fst
```

```agda
      smallSmaller : hasSize ℓ Smaller
      smallSmaller = ¬ ¬ W , propBiimpl→Equiv ⟨ Smaller ⟩isProp ⟨ ¬ ¬ W ⟩isProp
        (rec♯ (¬ ¬ W) (null¬ ℓ (¬ W)) λ u k →
           k ∣ ∈-asFiber (u .snd .fst) .fst
             , equivFun (sP (⟪ α ⟫↪ (∈-asFiber (u .snd .fst) .fst)) .snd)
                 (subst (λ β → ⟨ P β ⟩♯) (sym (∈-asFiber (u .snd .fst) .snd)) (u .snd .snd)) ∣₁)
        (λ nn → map♯ (λ w → ⟪ α ⟫↪ (w .fst) , member α (w .fst) , invEq (sP (⟪ α ⟫↪ (w .fst)) .snd) (w .snd))
                     (¬¬→∥∥♯₀ nn))
```

<!--en-->
**Theorem** (`leastOrd`{.Agda}) If `P`{.Agda} has small copies and some ordinal satisfies `P`{.Agda}, in the sense of the sheaf existential, then there is a least ordinal for `P`{.Agda}, as data. The existence part is `leastOrdBelow`{.Agda}, eliminated into the null proposition `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda}. Since `Least`{.Agda} is null and `least-unique`{.Agda} holds, `extract`{.Agda} turns that sheaf existential into an element of `LeastOrd`{.Agda}, because the hierarchy is a sheaf.
<!--zh-->
**定理** (`leastOrd`{.Agda}) 若 `P`{.Agda} 有小副本，且在层化存在量化的意义下某个序数满足 `P`{.Agda}，则存在 `P`{.Agda} 的最小序数，并且是作为数据给出的。存在性部分是 `leastOrdBelow`{.Agda}，被消去到零化命题 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} 中。由于 `Least`{.Agda} 是零化的且 `least-unique`{.Agda} 成立，又因累积层级是[层]{.term-ref #sheaf}，`extract`{.Agda} 把这个层化存在量化变成 `LeastOrd`{.Agda} 的一个元素。
<!--ja-->
**定理** (`leastOrd`{.Agda}) `P`{.Agda} が小さな複製をもち、層化存在量化の意味である順序数が `P`{.Agda} を満たすなら、`P`{.Agda} について最小の順序数がデータとして存在する。存在の部分は `leastOrdBelow`{.Agda} であり、零化命題 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} へ除去される。`Least`{.Agda} は零化的で `least-unique`{.Agda} が成り立ち、累積階層は層なので、`extract`{.Agda} がこの層化存在量化を `LeastOrd`{.Agda} の元に変える。
<!--/-->

```agda
  opaque
    leastOrd : ((β : S) → hasSize ℓ (P β .fst)) → ∥ Σ[ α ∶ S ] (IsOrd α × ⟨ P α ⟩♯) ∥♯[ ℓ ] → LeastOrd
    leastOrd sP t = extract isSheafV♯ Least nullLeast least-unique
      (rec♯ ∥ LeastOrd ∥♯ₚ[ ℓ ] (null∥∥♯ _) (λ u → leastOrdBelow sP (u .fst) (u .snd .fst) (u .snd .snd)) t)
```

</div>
</details>

<!--en-->
## The stage of a constructible set

A set `x`{.Agda} is constructible when it lies in some stage with an ordinal index, as a sheaf existential. We apply the previous section to the property `x ∈ˢ Lset σ`{.Agda} of `σ`{.Agda}, whose values are null propositions.
<!--zh-->
## 可构造集合的[层]{.term-ref #stage}

集合 `x`{.Agda} 是可构造的，当且仅当它以层化存在量化的方式落在某个以序数为索引的[层]{.term-ref #stage}中。我们把上一节用于 `σ`{.Agda} 的性质 `x ∈ˢ Lset σ`{.Agda}，它取值于零化命题。
<!--ja-->
## 構成可能集合の段階

集合 `x`{.Agda} が構成可能であるとは、層化存在量化の意味で、順序数を添字とするある段階に属することである。前節を、零化命題に値をとる `σ`{.Agda} の性質 `x ∈ˢ Lset σ`{.Agda} に適用する。
<!--/-->

<!--en-->
**Definition** (`theEarliest`{.Agda}) The proof `p`{.Agda} that `x`{.Agda} is constructible is exactly the sheaf existential that `leastOrd`{.Agda} asks for, so it yields a least ordinal `σ`{.Agda} with `x ∈ˢ Lset σ`{.Agda}.
<!--zh-->
**定义** (`theEarliest`{.Agda}) `x`{.Agda} 可构造的证明 `p`{.Agda} 恰好就是 `leastOrd`{.Agda} 所需的层化存在量化，因此给出使 `x ∈ˢ Lset σ`{.Agda} 的最小序数 `σ`{.Agda}。
<!--ja-->
**定義** (`theEarliest`{.Agda}) `x`{.Agda} が構成可能であることの証明 `p`{.Agda} は、`leastOrd`{.Agda} が求める層化存在量化そのものなので、`x ∈ˢ Lset σ`{.Agda} を満たす最小の順序数 `σ`{.Agda} を与える。
<!--/-->

```agda
theEarliest : (x : S) → ⟨ isL x ⟩ → LeastOrd (λ σ → x ∈ˢ Lset σ)
theEarliest x = leastOrd (λ σ → x ∈ˢ Lset σ) (λ σ → ∈-small x (Lset σ))
```

<!--en-->
**Definition** (`stage`{.Agda}) The [stage index]{.term-intro #stage-index} of `x`{.Agda} is the first component of `theEarliest`{.Agda}. We make it opaque, so that only the three properties below are visible.
<!--zh-->
**定义** (`stage`{.Agda}) `x`{.Agda} 的[层索引]{.term-intro #stage-index}是 `theEarliest`{.Agda} 的第一分量。我们让它保持不透明，使得只有下面三条性质可见。
<!--ja-->
**定義** (`stage`{.Agda}) `x`{.Agda} の段階の添字は `theEarliest`{.Agda} の第一成分である。これを不透明にし、以下の三つの性質だけが見えるようにする。
<!--/-->

```agda
opaque
  stage : (x : S) → ⟨ isL x ⟩ → S
  stage x p = theEarliest x p .fst
```

<!--en-->
**Lemma** (`stage-ord`{.Agda}) The stage index of `x`{.Agda} is an ordinal. This is the first component of the proof that `theEarliest`{.Agda} is a least witness.
<!--zh-->
**引理** (`stage-ord`{.Agda}) `x`{.Agda} 的层索引是序数。这是 `theEarliest`{.Agda} 为最小见证这一证明的第一个分量。
<!--ja-->
**補題** (`stage-ord`{.Agda}) `x`{.Agda} の段階の添字は順序数である。これは `theEarliest`{.Agda} が最小の証人であることの証明の第一成分である。
<!--/-->

```agda
opaque
  unfolding stage
  stage-ord : (x : S) (p : ⟨ isL x ⟩) → IsOrd (stage x p)
  stage-ord x p = theEarliest x p .snd .fst
```

<!--en-->
**Lemma** (`stage-mem`{.Agda}) The set `x`{.Agda} belongs to the stage at its stage index. This is the second component.
<!--zh-->
**引理** (`stage-mem`{.Agda}) 集合 `x`{.Agda} 属于其层索引处的[层]{.term-ref #stage}。这是第二个分量。
<!--ja-->
**補題** (`stage-mem`{.Agda}) 集合 `x`{.Agda} は、その段階の添字における段階に属する。これは第二成分である。
<!--/-->

```agda
  stage-mem : (x : S) (p : ⟨ isL x ⟩) → x ∈ᵗ Lset (stage x p)
  stage-mem x p = theEarliest x p .snd .snd .fst
```

<!--en-->
**Lemma** (`stage-earliest`{.Agda}) No ordinal below the stage index of `x`{.Agda} has `x`{.Agda} in its stage. This is the third component, the leastness.
<!--zh-->
**引理** (`stage-earliest`{.Agda}) `x`{.Agda} 的层索引之下没有任何序数的[层]{.term-ref #stage}含有 `x`{.Agda}。这是第三个分量，即最小性。
<!--ja-->
**補題** (`stage-earliest`{.Agda}) `x`{.Agda} の段階の添字より下のどの順序数の段階にも、`x`{.Agda} は属さない。これは第三成分、すなわち最小性である。
<!--/-->

```agda
  stage-earliest : (x : S) (p : ⟨ isL x ⟩)
                 → isLeastOrd (λ σ → x ∈ˢ Lset σ) (stage x p)
  stage-earliest x p = theEarliest x p .snd .snd .snd
```

<!--en-->
## Recap

A property of ordinals with null values and small copies, satisfied by some ordinal, has a least ordinal (`leastOrd`{.Agda}). It is unique (`least-unique`{.Agda}), which lets definite description recover it as data from a sheaf existential. Applied to the stages, this gives each constructible set `x`{.Agda} its stage index `stage x p`{.Agda}, an ordinal (`stage-ord`{.Agda}) whose stage contains `x`{.Agda} (`stage-mem`{.Agda}) and which is the earliest such (`stage-earliest`{.Agda}).
<!--zh-->
## 小结

取值于零化命题、有小副本、且被某个序数满足的序数性质，有一个最小序数 (`leastOrd`{.Agda})。它是唯一的 (`least-unique`{.Agda})，于是限定摹状词能把它作为数据从层化存在量化中取回。应用于各[层]{.term-ref #stage}，这给每个可构造集合 `x`{.Agda} 一个层索引 `stage x p`{.Agda}：它是序数 (`stage-ord`{.Agda})，其[层]{.term-ref #stage}含有 `x`{.Agda} (`stage-mem`{.Agda})，并且是这样的序数中最早的 (`stage-earliest`{.Agda})。
<!--ja-->
## まとめ

零化命題に値をとり小さな複製をもつ順序数の性質は、ある順序数がそれを満たすなら、最小の順序数をもつ (`leastOrd`{.Agda})。それは一意であり (`least-unique`{.Agda})、そのため確定記述が層化存在量化からそれをデータとして取り戻す。これを段階に適用すると、各構成可能集合 `x`{.Agda} に段階の添字 `stage x p`{.Agda} が定まる。それは順序数であり (`stage-ord`{.Agda})、その段階が `x`{.Agda} を含み (`stage-mem`{.Agda})、そのような順序数のうち最も早いものである (`stage-earliest`{.Agda})。
<!--/-->
