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
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter assigns to each constructible set the index of the least stage that contains it. It first shows that a property of ordinals valued in null propositions with small copies, once some ordinal satisfies it, has a least such ordinal, `LeastOrd`{.Agda}, unique by `least-unique`{.Agda} and extracted from a sheaf existential; specializing to membership in a stage gives the function `stage`{.Agda}, with `stage-ord`{.Agda}, `stage-mem`{.Agda} and `stage-earliest`{.Agda}. Under the description principle the same least ordinal exists for a stable property known to be satisfied only up to double negation (`describeLeastOrd`{.Agda}); the last section uses it to show that constructibility, and every sheaf existential over the constructible universe with a stable body, is stable. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is an explicit argument of the lemmas of the last section.
<!--zh-->
本章为每个可构造集合指定包含它的最小[层]{.term-ref #stage}的索引。首先证明：对取值于零化命题且有小副本的序数性质，只要某个序数满足它，就存在满足它的最小序数 `LeastOrd`{.Agda}，其唯一性由 `least-unique`{.Agda} 给出，并从层化存在量化中提取；再特化为属于某一[层]{.term-ref #stage}这一性质，便得到函数 `stage`{.Agda}，以及 `stage-ord`{.Agda}、`stage-mem`{.Agda} 与 `stage-earliest`{.Agda}。在描述原理之下，对只在双重否定意义下已知被满足的稳定性质，同样的最小序数也存在 (`describeLeastOrd`{.Agda})；最后一节用它证明：可构造性，以及可构造宇宙上每个主体稳定的层化存在量化，都是稳定的。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理是最后一节各引理的显式参数。
<!--ja-->
本章は各構成可能集合に、それを含む最小の[段階の添字]{.term-intro #stage-index}を割り当てる。まず、零化命題に値をとり小さな複製をもつ順序数の性質は、ある順序数がそれを満たせば、それを満たす最小の順序数 `LeastOrd`{.Agda} をもち、その一意性は `least-unique`{.Agda} で与えられ、層化存在量化から取り出されることを示す。次に段階への所属という性質に特殊化して関数 `stage`{.Agda} と、`stage-ord`{.Agda}、`stage-mem`{.Agda}、`stage-earliest`{.Agda} を得る。記述原理のもとでは、二重否定の意味でしか満たされることが分かっていない安定な性質についても、同じ最小の順序数が存在する (`describeLeastOrd`{.Agda})。最後の節はこれを使って、構成可能性と、本体が安定な構成可能宇宙上の層化存在量化がすべて安定であることを示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理は最後の節の補題の明示的な引数である。
<!--/-->

```agda
module L.Stage {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null∧; null¬; stable→null; Ω♯; hProp♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯
        ; absurd♯; extract; module Connectives )
open import Base.InternalClassical using ( hasSize; byCasesˢ; ¬¬♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; sep; trunc; 𝒮ᵥ; isSheafV♯; ∈-induction; ∈-small )
open import V.Description using ( Description; describe; Description→StableResizing )
import V.Description
open import V.Presentation {ℓ} Ω♯r using ( ∃∈-small; ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import L.Constructible {ℓ} Ω♯r using ( IsOrd; IsOrdₚ; isPropIsOrd; nullIsOrd; Lset; isL; Lset→isL )
open import L.Ordinal {ℓ} Ω♯r using ( mem-ord )
open import L.Ordinal.Linear {ℓ} Ω♯r using ( Tri; ord-tri )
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
As in the previous chapters, we work in the hierarchy with its structure `𝒮ᵥ`{.Agda}, write `x ∈ᵗ y`{.Agda} for the membership type, and decide propositions with small copies by `byCasesˢ`{.Agda}. A small copy of the property is therefore a hypothesis of the existence theorems below; membership in a stage has one with no assumption (`∈-small`{.Agda}). For an unbounded property the copies are not available; there the description principle supplies the least ordinal directly, provided the property is stable (`describeLeastOrd`{.Agda}).
<!--zh-->
与前面各章一样，我们在累积层级及其结构 `𝒮ᵥ`{.Agda} 中工作，用 `x ∈ᵗ y`{.Agda} 表示成员关系的类型，并用 `byCasesˢ`{.Agda} 判定有小副本的命题。因此性质的小副本是下面存在性定理的前提；属于某一[层]{.term-ref #stage}这一性质无需任何假设就有小副本 (`∈-small`{.Agda})。对无界的性质没有这样的副本；只要性质是稳定的，描述原理就直接提供最小序数 (`describeLeastOrd`{.Agda})。
<!--ja-->
これまでの章と同様に、累積階層とその構造 `𝒮ᵥ`{.Agda} の中で議論し、帰属の型を `x ∈ᵗ y`{.Agda} と書き、小さな複製をもつ命題を `byCasesˢ`{.Agda} で判定する。したがって性質の小さな複製は、以下の存在定理の仮定である。段階への所属は仮定なしに複製をもつ (`∈-small`{.Agda})。有界でない性質にはそのような複製がない。そこでは、性質が安定でありさえすれば、記述原理が最小の順序数を直接与える (`describeLeastOrd`{.Agda})。
<!--/-->

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The stable reading of the hierarchy is referred to through a private abbreviation; its lemma `SV.stable∈`{.Agda} says that membership is stable.
<!--zh-->
累积层级的稳定读法经一个私有缩写来引用；其中的引理 `SV.stable∈`{.Agda} 说成员关系是稳定的。
<!--ja-->
累積階層の安定な読み方は、非公開の略記を通して参照する。その補題 `SV.stable∈`{.Agda} は、帰属が安定であることを述べる。
<!--/-->

```agda
private module SV = V.Description.Stable {ℓ}
```

<!--en-->
**Lemma** (`stableIsOrd`{.Agda}) Being an ordinal is stable. Both components conclude a membership, and membership is stable by `SV.stable∈`{.Agda}; a double negation of the ordinal property gives a double negation of each such membership.
<!--zh-->
**引理** (`stableIsOrd`{.Agda}) 是序数这一性质是稳定的。两个分量的结论都是成员关系，而成员关系由 `SV.stable∈`{.Agda} 是稳定的；序数性质的双重否定给出每个这样的成员关系的双重否定。
<!--ja-->
**補題** (`stableIsOrd`{.Agda}) 順序数であることは安定である。二つの成分の結論はどちらも帰属であり、帰属は `SV.stable∈`{.Agda} により安定である。順序数であることの二重否定から、そのような帰属のそれぞれの二重否定が得られる。
<!--/-->

```agda
stableIsOrd : (α : S) → ((IsOrd α → ⊥₀) → ⊥₀) → IsOrd α
stableIsOrd α nn = (λ {x} {y} y∈x x∈α → SV.stable∈ y α λ k → nn λ o → k (o .fst y∈x x∈α))
                 , λ x x∈α {u} {v} v∈u u∈x → SV.stable∈ v x λ k → nn λ o → k (o .snd x x∈α v∈u u∈x)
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
module _ (P : S → hProp♯ ℓ (ℓ-suc ℓ)) where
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
`Smaller`{.Agda} has a small copy, by `∃∈-small`{.Agda}: it is a sheaf existential bounded by the members of `α`{.Agda}, and the bounded property `P`{.Agda} has small copies `sP`{.Agda}.
<!--zh-->
由 `∃∈-small`{.Agda}，`Smaller`{.Agda} 有小副本：它是以 `α`{.Agda} 的成员为界的层化存在量化，而受界的性质 `P`{.Agda} 有小副本 `sP`{.Agda}。
<!--ja-->
`∃∈-small`{.Agda} により、`Smaller`{.Agda} は小さな複製をもつ。これは `α`{.Agda} の要素で有界な層化存在量化であり、有界にされる性質 `P`{.Agda} は小さな複製 `sP`{.Agda} をもつからである。
<!--/-->

```agda
      smallSmaller : hasSize ℓ Smaller
      smallSmaller = ∃∈-small α (λ β → P β .fst) sP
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

<!--en-->
**Theorem** (`describeLeastOrd`{.Agda}) Under the description principle, if the values of `P`{.Agda} are stable and it is not refutable that some ordinal satisfies `P`{.Agda}, then there is a least ordinal for `P`{.Agda}, as data. No small copies are needed, and the hypothesis is a double negation rather than a sheaf existential. An unbounded property has no small copies, so the search of `leastOrdBelow`{.Agda} cannot run; the description principle replaces the search by a definite description one level up.
<!--zh-->
**定理** (`describeLeastOrd`{.Agda}) 在描述原理之下，若 `P`{.Agda} 的值都是稳定的，并且「某个序数满足 `P`{.Agda}」不可反驳，则存在 `P`{.Agda} 的最小序数，并且是作为数据给出的。这里不需要小副本，前提是双重否定而不是层化存在量化。无界的性质没有小副本，所以 `leastOrdBelow`{.Agda} 的搜索无法进行；描述原理以高一级的限定摹状词代替了搜索。
<!--ja-->
**定理** (`describeLeastOrd`{.Agda}) 記述原理のもとで、`P`{.Agda} の値が安定であり、ある順序数が `P`{.Agda} を満たすことが反論不能なら、`P`{.Agda} について最小の順序数がデータとして存在する。小さな複製は要らず、仮定は層化存在量化ではなく二重否定である。有界でない性質は小さな複製をもたないので、`leastOrdBelow`{.Agda} の探索は進められない。記述原理は探索を一つ上のレベルの確定記述で置き換える。
<!--/-->

```agda
  opaque
    describeLeastOrd : Description ℓ → ((β : S) → ((⟨ P β ⟩♯ → ⊥₀) → ⊥₀) → ⟨ P β ⟩♯)
                     → ((Σ[ α ∶ S ] (IsOrd α × ⟨ P α ⟩♯) → ⊥₀) → ⊥₀) → LeastOrd
    describeLeastOrd ds stab nn = describe ds LeastΩ least-unique exists
      where
```

<!--en-->
**Proof** The proposition `Least α`{.Agda} is stable, componentwise: ordinals by `stableIsOrd`{.Agda}, the values of `P`{.Agda} by hypothesis, and leastness because it is a negation. A stable proposition is null at its own level, so `LeastΩ`{.Agda} is a predicate with values in `Ω♯ (ℓ-suc ℓ)`{.Agda}, the form that the definite descriptions `describe`{.Agda} of the description chapter accept.
<!--zh-->
**证明** 命题 `Least α`{.Agda} 逐分量是稳定的：序数性由 `stableIsOrd`{.Agda}，`P`{.Agda} 的值由前提，最小性因为它是否定。稳定命题在自身等级上是零化的，所以 `LeastΩ`{.Agda} 是取值于 `Ω♯ (ℓ-suc ℓ)`{.Agda} 的谓词，这正是描述原理一章的限定摹状词 `describe`{.Agda} 所接受的形式。
<!--ja-->
**証明** 命題 `Least α`{.Agda} は成分ごとに安定である。順序数であることは `stableIsOrd`{.Agda} により、`P`{.Agda} の値は仮定により、最小性は否定であることにより安定である。安定な命題は自分のレベルで零化的なので、`LeastΩ`{.Agda} は `Ω♯ (ℓ-suc ℓ)`{.Agda} に値をとる述語であり、記述原理の章の確定記述 `describe`{.Agda} が受け付ける形をしている。
<!--/-->

```agda
      LeastΩ : S → Ω♯ (ℓ-suc ℓ)
      LeastΩ α = Least α , stable→null (ℓ-suc ℓ) (Least α) λ nl →
          stableIsOrd α (λ k → nl λ l → k (l .fst))
        , stab α (λ k → nl λ l → k (l .snd .fst))
        , λ γ o p m → nl λ l → l .snd .snd γ o p m
```

<!--en-->
Two least witnesses are equal by `least-unique`{.Agda}. It remains to show that a least witness exists up to double negation. If there were none, induction along membership would show that no ordinal satisfies `P`{.Agda}: an ordinal satisfying `P`{.Agda} all of whose ordinal elements fail `P`{.Agda} is a least witness. The induction targets a negation, which is null.
<!--zh-->
两个最小见证由 `least-unique`{.Agda} 相等。剩下要证明，在双重否定的意义下最小见证存在。若不存在，沿成员关系的归纳便说明没有序数满足 `P`{.Agda}：一个满足 `P`{.Agda}、而其序数元素都不满足 `P`{.Agda} 的序数就是最小见证。归纳的目标是否定，因而是零化命题。
<!--ja-->
二つの最小の証人は `least-unique`{.Agda} により等しい。残るのは、二重否定の意味で最小の証人が存在することである。存在しないとすると、帰属関係に沿った帰納により、`P`{.Agda} を満たす順序数はないことになる。`P`{.Agda} を満たし、その順序数である要素がどれも `P`{.Agda} を満たさない順序数は最小の証人だからである。帰納の目標は否定なので零化命題である。
<!--/-->

```agda
      none : (LeastOrd → ⊥₀) → (α : S) → IsOrd α → ⟨ P α ⟩♯ → ⊥₀
      none k α o p = ∈-induction (λ α → ¬ OP α) (λ α → null¬ ℓ (OP α))
        (λ α ih (o , p) → k (α , o , p , λ γ oγ pγ m → ih γ m (oγ , pγ))) α (o , p)
        where
```

<!--en-->
The induction targets the negation of `OP α`{.Agda}, the conjunction of the two conditions packaged as a proposition.
<!--zh-->
归纳的目标是 `OP α`{.Agda} 的否定，`OP α`{.Agda} 是把两个条件打包而成的命题。
<!--ja-->
帰納の目標は `OP α`{.Agda} の否定であり、`OP α`{.Agda} は二つの条件を命題としてまとめたものである。
<!--/-->

```agda
        OP : S → hProp (ℓ-suc ℓ)
        OP α = (IsOrd α × ⟨ P α ⟩♯) , isProp× (isPropIsOrd α) (P α .fst .snd)
      exists : ⟨ ¬¬♯ (Σ[ α ∶ S ] ⟨ LeastΩ α ⟩♯) ⟩♯
      exists k = nn λ (α , o , p) → none (λ l → k ∣ l ∣₁) α o p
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
## Stable existence in the constructible universe

The description principle has two consequences for the constructible universe, both proved by the least ordinal of a stable property. Constructibility is stable, and so is every sheaf existential over the constructible sets whose body is stable. The second turns an unbounded existential over the universe into a bounded one: the least stage at which a witness may appear exists as data, and a stage is a presented set, over which stable resizing gives the search small copies. The lemmas of this section take the description principle `ds`{.Agda} as an argument.
<!--zh-->
## 可构造宇宙中的稳定存在

描述原理对可构造宇宙有两个推论，都借稳定性质的最小序数来证明。可构造性是稳定的；可构造集合上每个主体稳定的层化存在量化也是稳定的。第二个推论把宇宙上的无界存在变成有界存在：可能出现见证的最小[层]{.term-ref #stage}作为数据存在，而[层]{.term-ref #stage}是有呈现的集合，稳定命题降级在它上面为搜索提供小副本。本节的引理以描述原理 `ds`{.Agda} 为参数。
<!--ja-->
## 構成可能宇宙での安定な存在

記述原理は構成可能宇宙について二つの帰結をもち、どちらも安定な性質の最小の順序数で証明される。構成可能性は安定であり、本体が安定な構成可能集合上の層化存在量化もすべて安定である。二つ目は、宇宙上の有界でない存在を有界な存在に変える。証人が現れうる最小の段階はデータとして存在し、段階は提示をもつ集合なので、安定命題リサイズがその上での探索に小さな複製を与える。この節の補題は記述原理 `ds`{.Agda} を引数にとる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (ds : Description ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`stableIsL`{.Agda}) Constructibility is stable. Membership in a stage is a stable property of the index, so a double negation of constructibility gives the least index as data, and with it a witness.
<!--zh-->
**引理** (`stableIsL`{.Agda}) 可构造性是稳定的。属于某一[层]{.term-ref #stage}是索引的稳定性质，所以可构造性的双重否定给出作为数据的最小索引，从而给出见证。
<!--ja-->
**補題** (`stableIsL`{.Agda}) 構成可能性は安定である。段階への所属は添字の安定な性質なので、構成可能性の二重否定から最小の添字がデータとして得られ、それとともに証人が得られる。
<!--/-->

```agda
  stableIsL : (x : S) → ((⟨ isL x ⟩ → ⊥₀) → ⊥₀) → ⟨ isL x ⟩
  stableIsL x nn = ∣ e .fst , e .snd .fst , e .snd .snd .fst ∣♯
    where
    e : LeastOrd (λ σ → x ∈ˢ Lset σ)
    e = describeLeastOrd (λ σ → x ∈ˢ Lset σ) ds (λ σ → SV.stable∈ x (Lset σ)) λ k → nn (absurd♯ k)
```

<!--en-->
The search runs over the members of a stage. The function `elt`{.Agda} turns a member of the presentation of `Lset σ`{.Agda} into a constructible set, and the sheaf existential `∃̃[∶]-syntax`{.Agda} is opened for the statement below.
<!--zh-->
搜索在一个[层]{.term-ref #stage}的成员中进行。函数 `elt`{.Agda} 把 `Lset σ`{.Agda} 的呈现中的成员变成可构造集合；为了下面的陈述，打开层化存在量化 `∃̃[∶]-syntax`{.Agda}。
<!--ja-->
探索は一つの段階の要素の上で行う。関数 `elt`{.Agda} は、`Lset σ`{.Agda} の提示の要素を構成可能な集合に変える。下の主張のために、層化存在量化 `∃̃[∶]-syntax`{.Agda} を開く。
<!--/-->

```agda
  private
    elt : (σ : S) → IsOrd σ → ⟪ Lset σ ⟫ → Σ[ x ∶ S ] ⟨ isL x ⟩
    elt σ oσ m = ⟪ Lset σ ⟫↪ m , Lset→isL σ oσ (⟪ Lset σ ⟫↪ m) (member (Lset σ) m)
  open Connectives {ℓ} using ( ∃̃[∶]-syntax )
```

<!--en-->
**Theorem** (`stable∃L`{.Agda}) A sheaf existential over the constructible sets whose body is stable is itself stable.
<!--zh-->
**定理** (`stable∃L`{.Agda}) 可构造集合上主体稳定的层化存在量化本身是稳定的。
<!--ja-->
**定理** (`stable∃L`{.Agda}) 本体が安定な構成可能集合上の層化存在量化は、それ自身安定である。
<!--/-->

```agda
  stable∃L : (A : Σ[ x ∶ S ] ⟨ isL x ⟩ → hProp♯ ℓ (ℓ-suc ℓ))
           → ((y : Σ[ x ∶ S ] ⟨ isL x ⟩) → ((⟨ A y ⟩♯ → ⊥₀) → ⊥₀) → ⟨ A y ⟩♯)
           → ((⟨ ∃̃[ y ∶ Σ[ x ∶ S ] ⟨ isL x ⟩ ] A y ⟩♯ → ⊥₀) → ⊥₀) → ⟨ ∃̃[ y ∶ Σ[ x ∶ S ] ⟨ isL x ⟩ ] A y ⟩♯
  stable∃L A stab nn = null∥∥♯ _ R irr found
    where
```

<!--en-->
**Proof** The property `Here σ`{.Agda} is the double negation of `Some σ`{.Agda}: it says, up to double negation, that some member of `Lset σ`{.Agda} satisfies the body. It is stable, being a double negation, and some ordinal satisfies it up to double negation, because every constructible set lies in a stage. So `describeLeastOrd`{.Agda} gives an ordinal `α`{.Agda} with `Here α`{.Agda}, as data.
<!--zh-->
**证明** 性质 `Here σ`{.Agda} 是 `Some σ`{.Agda} 的双重否定，它在双重否定的意义下说：`Lset σ`{.Agda} 的某个成员满足主体。它作为双重否定是稳定的；并且在双重否定的意义下有序数满足它，因为每个可构造集合都落在某一[层]{.term-ref #stage}中。于是 `describeLeastOrd`{.Agda} 给出满足 `Here α`{.Agda} 的序数 `α`{.Agda}，并且是数据。
<!--ja-->
**証明** 性質 `Here σ`{.Agda} は `Some σ`{.Agda} の二重否定であり、二重否定の意味で、`Lset σ`{.Agda} のある要素が本体を満たすことを述べる。これは二重否定なので安定であり、二重否定の意味である順序数がそれを満たす。構成可能な集合はどれもある段階に属するからである。そこで `describeLeastOrd`{.Agda} が、`Here α`{.Agda} を満たす順序数 `α`{.Agda} をデータとして与える。
<!--/-->

```agda
    Some : S → hProp (ℓ-suc ℓ)
    Some σ = ∥ Σ[ y ∶ Σ[ x ∶ S ] ⟨ isL x ⟩ ] ((y .fst ∈ᵗ Lset σ) × ⟨ A y ⟩♯) ∥ₚ
    Here : S → hProp♯ ℓ (ℓ-suc ℓ)
    Here σ = ¬ ¬ Some σ , null¬ ℓ (¬ Some σ)
```

<!--en-->
Some ordinal satisfies `Here`{.Agda} up to double negation. A witness `y`{.Agda} of the body is constructible, so it lies in the stage of some ordinal `σ`{.Agda}, and that stage contains a witness.
<!--zh-->
在双重否定的意义下有序数满足 `Here`{.Agda}。主体的见证 `y`{.Agda} 是可构造的，所以落在某个序数 `σ`{.Agda} 的[层]{.term-ref #stage}中，而这一[层]{.term-ref #stage}含有一个见证。
<!--ja-->
二重否定の意味で、ある順序数が `Here`{.Agda} を満たす。本体の証人 `y`{.Agda} は構成可能なので、ある順序数 `σ`{.Agda} の段階に属し、その段階は証人を含む。
<!--/-->

```agda
    someStage : (Σ[ σ ∶ S ] (IsOrd σ × ⟨ Here σ ⟩♯) → ⊥₀) → ⊥₀
    someStage k = nn λ t → absurd♯ (λ (y , a) → absurd♯ (λ (σ , o , m) → k (σ , o , λ j → j ∣ y , m , a ∣₁)) (y .snd)) t
```

<!--en-->
The property `Here`{.Agda} is stable, since a fourfold negation implies a double one, so `describeLeastOrd`{.Agda} gives its least ordinal as data.
<!--zh-->
性质 `Here`{.Agda} 是稳定的，因为四重否定蕴涵双重否定，所以 `describeLeastOrd`{.Agda} 把它的最小序数作为数据给出。
<!--ja-->
性質 `Here`{.Agda} は安定である。四重の否定は二重の否定を導くからである。そこで `describeLeastOrd`{.Agda} がその最小の順序数をデータとして与える。
<!--/-->

```agda
    least : LeastOrd Here
    least = describeLeastOrd Here ds (λ σ nnn k → nnn λ h → h k) someStage
```

<!--en-->
We name this ordinal `α`{.Agda} and its proof of ordinality `oα`{.Agda}; the search below runs through the stage `Lset α`{.Agda}.
<!--zh-->
我们把这个序数记作 `α`{.Agda}，把它是序数的证明记作 `oα`{.Agda}；下面的搜索在[层]{.term-ref #stage} `Lset α`{.Agda} 中进行。
<!--ja-->
この順序数を `α`{.Agda}、それが順序数であることの証明を `oα`{.Agda} と名付ける。以下の探索は段階 `Lset α`{.Agda} の中で行う。
<!--/-->

```agda
    α : S
    α = least .fst
    oα : IsOrd α
    oα = least .snd .fst
```

<!--en-->
Stable resizing, which the description principle implies, gives each body over a member of `Lset α`{.Agda} a small copy. The proposition `R`{.Agda}, that some member satisfies the copy, lies at level `ℓ`{.Agda}; it is irrefutable because `Here α`{.Agda} holds, and it implies the sheaf existential. A sheaf existential is null at level `ℓ`{.Agda}, so it follows from the irrefutable `R`{.Agda}.
<!--zh-->
描述原理蕴涵稳定命题降级，它给 `Lset α`{.Agda} 的成员处的每个主体一个小副本。命题 `R`{.Agda} 说某个成员满足副本，它位于等级 `ℓ`{.Agda}；由于 `Here α`{.Agda} 成立，它不可反驳，并且它蕴涵层化存在量化。层化存在量化在等级 `ℓ`{.Agda} 上是零化的，所以它由不可反驳的 `R`{.Agda} 得出。
<!--ja-->
記述原理が導く安定命題リサイズは、`Lset α`{.Agda} の要素での各本体に小さな複製を与える。ある要素が複製を満たすという命題 `R`{.Agda} はレベル `ℓ`{.Agda} にある。`Here α`{.Agda} が成り立つのでそれは反論不能であり、層化存在量化を導く。層化存在量化はレベル `ℓ`{.Agda} で零化的なので、反論不能な `R`{.Agda} から従う。
<!--/-->

```agda
    copy : (m : ⟪ Lset α ⟫) → hasSize ℓ (A (elt α oα m) .fst)
    copy m = Description→StableResizing ds (A (elt α oα m) .fst)
      (stable→null (ℓ-suc ℓ) (A (elt α oα m) .fst) (stab (elt α oα m)))
    R : hProp ℓ
    R = ∥ Σ[ m ∶ ⟪ Lset α ⟫ ] ⟨ copy m .fst ⟩ ∥ₚ
```

<!--en-->
The proposition `R`{.Agda} is irrefutable. Up to double negation, `Here α`{.Agda} gives a member `y`{.Agda} of `Lset α`{.Agda} with the body; the presentation names it by an index (`∈-asFiber`{.Agda}), and the body at that index holds through its copy.
<!--zh-->
命题 `R`{.Agda} 不可反驳。在双重否定的意义下，`Here α`{.Agda} 给出 `Lset α`{.Agda} 中满足主体的成员 `y`{.Agda}；呈现用一个下标指称它 (`∈-asFiber`{.Agda})，该下标处的主体经由副本成立。
<!--ja-->
命題 `R`{.Agda} は反論不能である。二重否定の意味で、`Here α`{.Agda} は本体を満たす `Lset α`{.Agda} の要素 `y`{.Agda} を与える。提示はそれを添字で名指し (`∈-asFiber`{.Agda})、その添字での本体は複製を通して成り立つ。
<!--/-->

```agda
    irr : ⟨ ¬ ¬ R ⟩
    irr k = least .snd .snd .fst (rec₁ isProp⊥ λ (y , y∈ , a) → k ∣ ∈-asFiber y∈ .fst
      , equivFun (copy (∈-asFiber y∈ .fst) .snd)
          (subst (λ z → ⟨ A z ⟩♯) (sym (Σ≡Prop (λ v → isL v .snd) (∈-asFiber y∈ .snd))) a) ∣₁)
```

<!--en-->
Conversely `R`{.Agda} implies the sheaf existential: an index and its copy give a constructible witness, read back through the equivalence of the copy.
<!--zh-->
反过来，`R`{.Agda} 蕴涵层化存在量化：一个下标及其副本给出可构造的见证，经副本的等价读回。
<!--ja-->
逆に `R`{.Agda} は層化存在量化を導く。添字とその複製が構成可能な証人を与え、複製の同値を通して読み戻される。
<!--/-->

```agda
    found : ⟨ R ⟩ → ⟨ ∃̃[ y ∶ Σ[ x ∶ S ] ⟨ isL x ⟩ ] A y ⟩♯
    found = rec₁ (∥_∥♯ₚ[_] _ ℓ .snd) λ (m , q) → ∣ elt α oα m , invEq (copy m .snd) q ∣♯
```

</div>
</details>

<!--en-->
## Recap

A property of ordinals with null values and small copies, satisfied by some ordinal, has a least ordinal (`leastOrd`{.Agda}). It is unique (`least-unique`{.Agda}), which lets definite description recover it as data from a sheaf existential. Applied to the stages, this gives each constructible set `x`{.Agda} its stage index `stage x p`{.Agda}, an ordinal (`stage-ord`{.Agda}) whose stage contains `x`{.Agda} (`stage-mem`{.Agda}) and which is the earliest such (`stage-earliest`{.Agda}). Under the description principle a stable property needs neither small copies nor a sheaf existential: a double negation suffices for its least ordinal (`describeLeastOrd`{.Agda}). Hence constructibility is stable (`stableIsL`{.Agda}), and so is every sheaf existential over the constructible sets with a stable body (`stable∃L`{.Agda}), because a witness can be searched for in the least stage that may contain one.
<!--zh-->
## 小结

取值于零化命题、有小副本、且被某个序数满足的序数性质，有一个最小序数 (`leastOrd`{.Agda})。它是唯一的 (`least-unique`{.Agda})，于是限定摹状词能把它作为数据从层化存在量化中取回。应用于各[层]{.term-ref #stage}，这给每个可构造集合 `x`{.Agda} 一个层索引 `stage x p`{.Agda}：它是序数 (`stage-ord`{.Agda})，其[层]{.term-ref #stage}含有 `x`{.Agda} (`stage-mem`{.Agda})，并且是这样的序数中最早的 (`stage-earliest`{.Agda})。在描述原理之下，稳定性质既不需要小副本，也不需要层化存在量化：双重否定就足以得到它的最小序数 (`describeLeastOrd`{.Agda})。因此可构造性是稳定的 (`stableIsL`{.Agda})，可构造集合上每个主体稳定的层化存在量化也是稳定的 (`stable∃L`{.Agda})，因为见证可以在可能含有它的最小[层]{.term-ref #stage}中搜索。
<!--ja-->
## まとめ

零化命題に値をとり小さな複製をもつ順序数の性質は、ある順序数がそれを満たすなら、最小の順序数をもつ (`leastOrd`{.Agda})。それは一意であり (`least-unique`{.Agda})、そのため確定記述が層化存在量化からそれをデータとして取り戻す。これを段階に適用すると、各構成可能集合 `x`{.Agda} に段階の添字 `stage x p`{.Agda} が定まる。それは順序数であり (`stage-ord`{.Agda})、その段階が `x`{.Agda} を含み (`stage-mem`{.Agda})、そのような順序数のうち最も早いものである (`stage-earliest`{.Agda})。記述原理のもとでは、安定な性質には小さな複製も層化存在量化も要らない。最小の順序数には二重否定で足りる (`describeLeastOrd`{.Agda})。したがって構成可能性は安定であり (`stableIsL`{.Agda})、本体が安定な構成可能集合上の層化存在量化もすべて安定である (`stable∃L`{.Agda})。証人は、それを含みうる最小の段階で探せるからである。
<!--/-->
