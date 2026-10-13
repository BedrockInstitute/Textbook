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
This chapter assigns to each constructible set the index of the least stage that contains it. The least ordinals of the chapter on the description principle, applied to membership in a stage, give the function `stage`{.Agda}, with `stage-ord`{.Agda}, `stage-mem`{.Agda} and `stage-earliest`{.Agda}. Under the description principle a least ordinal also exists for a stable property known to be satisfied only up to double negation (`describeLeastOrd`{.Agda}); the last section uses it to show that constructibility, and every sheaf existential over the constructible universe with a stable body, is stable. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is an explicit argument of the lemmas of the last section.
<!--zh-->
本章为每个可构造集合指定包含它的最小[层]{.term-ref #stage}的索引。把描述原理一章的最小序数用于属于某一[层]{.term-ref #stage}这一性质，便得到函数 `stage`{.Agda}，以及 `stage-ord`{.Agda}、`stage-mem`{.Agda} 与 `stage-earliest`{.Agda}。在描述原理之下，对只在双重否定意义下已知被满足的稳定性质，最小序数同样存在 (`describeLeastOrd`{.Agda})；最后一节用它证明：可构造性，以及可构造宇宙上每个主体稳定的层化存在量化，都是稳定的。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理是最后一节各引理的显式参数。
<!--ja-->
本章は各構成可能集合に、それを含む最小の[段階の添字]{.term-intro #stage-index}を割り当てる。記述原理の章の最小の順序数を段階への所属という性質に適用して、関数 `stage`{.Agda} と、`stage-ord`{.Agda}、`stage-mem`{.Agda}、`stage-earliest`{.Agda} を得る。記述原理のもとでは、二重否定の意味でしか満たされることが分かっていない安定な性質についても、最小の順序数が存在する (`describeLeastOrd`{.Agda})。最後の節はこれを使って、構成可能性と、本体が安定な構成可能宇宙上の層化存在量化がすべて安定であることを示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理は最後の節の補題の明示的な引数である。
<!--/-->

```agda
module L.Stage {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( null¬; Ω♯⁺; ⟨_⟩♯; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; absurd♯; map♯; module Connectives )
open import Base.InternalClassical using ( hasSize; null→stableˢ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; ∈-small )
open import V.Description using ( Description; stable-small )
import V.Description
open import V.Presentation {ℓ} Ω♯r using ( ∃∈-small )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd )
open import L.Constructible {ℓ} Ω♯r using ( Lset; isL )
```

<!--en-->
## The stage of a constructible set

A set `x`{.Agda} is constructible when it lies in some stage with an ordinal index, as a sheaf existential. We apply the least ordinals of the chapter on the description principle (`leastOrd`{.Agda}) to the property `x ∈ˢ Lset σ`{.Agda} of `σ`{.Agda}, whose values are null propositions with small copies.
<!--zh-->
## 可构造集合的[层]{.term-ref #stage}

集合 `x`{.Agda} 是可构造的，当且仅当它以层化存在量化的方式落在某个以序数为索引的[层]{.term-ref #stage}中。我们把描述原理一章的最小序数 (`leastOrd`{.Agda}) 用于 `σ`{.Agda} 的性质 `x ∈ˢ Lset σ`{.Agda}，它取值于有小副本的零化命题。
<!--ja-->
## 構成可能集合の段階

集合 `x`{.Agda} が構成可能であるとは、層化存在量化の意味で、順序数を添字とするある段階に属することである。記述原理の章の最小の順序数 (`leastOrd`{.Agda}) を、小さな複製をもつ零化命題に値をとる `σ`{.Agda} の性質 `x ∈ˢ Lset σ`{.Agda} に適用する。
<!--/-->

<!--en-->
We work in the hierarchy with its structure `𝒮ᵥ`{.Agda} and write `x ∈ᵗ y`{.Agda} for the membership type. Membership in a stage has a small copy with no assumption (`∈-small`{.Agda}). The least ordinals come from the module `V.Description.LeastOrdinal`{.Agda} of the chapter on the description principle, applied at `Ω♯r`{.Agda}. The stable reading of the hierarchy is referred to through a private abbreviation; its lemma `SV.stable∈`{.Agda} says that membership is stable.
<!--zh-->
我们在累积层级及其结构 `𝒮ᵥ`{.Agda} 中工作，用 `x ∈ᵗ y`{.Agda} 表示成员关系的类型。属于某一[层]{.term-ref #stage}这一性质无需任何假设就有小副本 (`∈-small`{.Agda})。最小序数来自描述原理一章的模块 `V.Description.LeastOrdinal`{.Agda}，在 `Ω♯r`{.Agda} 处应用。累积层级的稳定读法经一个私有缩写来引用；其中的引理 `SV.stable∈`{.Agda} 说成员关系是稳定的。
<!--ja-->
累積階層とその構造 `𝒮ᵥ`{.Agda} の中で議論し、帰属の型を `x ∈ᵗ y`{.Agda} と書く。段階への所属は仮定なしに小さな複製をもつ (`∈-small`{.Agda})。最小の順序数は、記述原理の章のモジュール `V.Description.LeastOrdinal`{.Agda} を `Ω♯r`{.Agda} で適用して得る。累積階層の安定な読み方は、非公開の略記を通して参照する。その補題 `SV.stable∈`{.Agda} は、帰属が安定であることを述べる。
<!--/-->

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open V.Description.LeastOrdinal {ℓ} Ω♯r using ( isLeastOrd; LeastOrd; leastOrd; describeLeastOrd )
private module SV = V.Description.Stable {ℓ}
```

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
The sheaf existential `∃̃[∶]-syntax`{.Agda} is opened for the statement below.
<!--zh-->
为了下面的陈述，打开层化存在量化 `∃̃[∶]-syntax`{.Agda}。
<!--ja-->
下の主張のために、層化存在量化 `∃̃[∶]-syntax`{.Agda} を開く。
<!--/-->

```agda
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
  stable∃L : (A : Σ[ x ∶ S ] ⟨ isL x ⟩ → Ω♯⁺ ℓ)
           → ((y : Σ[ x ∶ S ] ⟨ isL x ⟩) → ((⟨ A y ⟩♯ → ⊥₀) → ⊥₀) → ⟨ A y ⟩♯)
           → ((⟨ ∃̃[ y ∶ Σ[ x ∶ S ] ⟨ isL x ⟩ ] A y ⟩♯ → ⊥₀) → ⊥₀) → ⟨ ∃̃[ y ∶ Σ[ x ∶ S ] ⟨ isL x ⟩ ] A y ⟩♯
```

<!--en-->
**Proof** The search runs through the least stage that may contain a witness. A stable proposition `X`{.Agda} about that stage, defined below, follows from the hypothesis, and it gives the sheaf existential over the constructible sets.
<!--zh-->
**证明** 搜索在可能含有见证的最小[层]{.term-ref #stage}中进行。下面定义的关于这一[层]{.term-ref #stage}的稳定命题 `X`{.Agda} 由前提得出，并且它给出可构造集合上的层化存在量化。
<!--ja-->
**証明** 探索は、証人を含みうる最小の段階を通る。下で定義するその段階についての安定な命題 `X`{.Agda} が仮定から従い、それが構成可能集合上の層化存在量化を与える。
<!--/-->

```agda
  stable∃L A stab nn = map♯ (λ (z , _ , p , a) → (z , p) , a) (null→stableˢ X (∃∈-small (Lset α) B small) (null∥∥♯ _)
    λ k → least .snd .snd .fst (rec₁ isProp⊥ λ (y , m , a) → k ∣ y .fst , m , y .snd , a ∣♯))
    where
```

<!--en-->
The property `Here σ`{.Agda} is the double negation of `Some σ`{.Agda}: it says, up to double negation, that some member of `Lset σ`{.Agda} satisfies the body. It is stable, being a double negation, and some ordinal satisfies it up to double negation, because every constructible set lies in a stage. So `describeLeastOrd`{.Agda} gives an ordinal `α`{.Agda} with `Here α`{.Agda}, as data.
<!--zh-->
性质 `Here σ`{.Agda} 是 `Some σ`{.Agda} 的双重否定，它在双重否定的意义下说：`Lset σ`{.Agda} 的某个成员满足主体。它作为双重否定是稳定的；并且在双重否定的意义下有序数满足它，因为每个可构造集合都落在某一[层]{.term-ref #stage}中。于是 `describeLeastOrd`{.Agda} 给出满足 `Here α`{.Agda} 的序数 `α`{.Agda}，并且是数据。
<!--ja-->
性質 `Here σ`{.Agda} は `Some σ`{.Agda} の二重否定であり、二重否定の意味で、`Lset σ`{.Agda} のある要素が本体を満たすことを述べる。これは二重否定なので安定であり、二重否定の意味である順序数がそれを満たす。構成可能な集合はどれもある段階に属するからである。そこで `describeLeastOrd`{.Agda} が、`Here α`{.Agda} を満たす順序数 `α`{.Agda} をデータとして与える。
<!--/-->

```agda
    Some : S → hProp (ℓ-suc ℓ)
    Some σ = ∥ Σ[ y ∶ Σ[ x ∶ S ] ⟨ isL x ⟩ ] ((y .fst ∈ᵗ Lset σ) × ⟨ A y ⟩♯) ∥ₚ
    Here : S → Ω♯⁺ ℓ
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
We name this ordinal `α`{.Agda}; the search below runs through the stage `Lset α`{.Agda}. Over the sets of the hierarchy the body becomes the property `B`{.Agda}: constructibility together with the body at the resulting constructible set.
<!--zh-->
我们把这个序数记作 `α`{.Agda}；下面的搜索在[层]{.term-ref #stage} `Lset α`{.Agda} 中进行。在累积层级的集合上，主体变成性质 `B`{.Agda}：可构造性，连同主体在所得可构造集合处成立。
<!--ja-->
この順序数を `α`{.Agda} と名付ける。以下の探索は段階 `Lset α`{.Agda} の中で行う。累積階層の集合の上では、本体は性質 `B`{.Agda} になる。構成可能性と、それで得られる構成可能集合での本体である。
<!--/-->

```agda
    α : S
    α = least .fst
    B : V♯ → hProp (ℓ-suc ℓ)
    B v = (Σ[ p ∶ ⟨ isL v ⟩ ] ⟨ A (v , p) ⟩♯) , isPropΣ (isL v .snd) λ p → A (v , p) .fst .snd
```

<!--en-->
The property `B`{.Agda} is stable: constructibility by `stableIsL`{.Agda}, and the body by hypothesis, after the proof of constructibility is identified with the one inside the double negation. So stable resizing, which the description principle implies, gives it small copies (`stable-small`{.Agda}).
<!--zh-->
性质 `B`{.Agda} 是稳定的：可构造性由 `stableIsL`{.Agda}，主体由前提，只需把可构造性的证明与双重否定之内的证明等同起来。所以描述原理所蕴涵的稳定命题降级给出它的小副本 (`stable-small`{.Agda})。
<!--ja-->
性質 `B`{.Agda} は安定である。構成可能性は `stableIsL`{.Agda} により、本体は仮定による。そのとき構成可能性の証明を二重否定の内側のものと同一視する。そこで記述原理が導く安定命題リサイズが、小さな複製を与える (`stable-small`{.Agda})。
<!--/-->

```agda
    small : (v : V♯) → hasSize ℓ (B v)
    small v = stable-small ds (B v) λ nb → let p = stableIsL v λ k → nb λ b → k (b .fst) in
      p , stab (v , p) λ k → nb λ b → k (subst (λ q → ⟨ A (v , q) ⟩♯) (isL v .snd (b .fst) p) (b .snd))
```

<!--en-->
The proposition `X`{.Agda}, that some member of `Lset α`{.Agda} satisfies `B`{.Agda}, is a sheaf existential bounded by a set, so it is null and has a small copy (`∃∈-small`{.Agda}); a null proposition with a small copy is stable (`null→stableˢ`{.Agda}). Its double negation is `Here α`{.Agda}, read on the underlying sets, and `X`{.Agda} gives the sheaf existential over the constructible sets.
<!--zh-->
命题 `X`{.Agda} 说 `Lset α`{.Agda} 的某个成员满足 `B`{.Agda}；它是以集合为界的层化存在量化，所以是零化的并且有小副本 (`∃∈-small`{.Agda})；有小副本的零化命题是稳定的 (`null→stableˢ`{.Agda})。它的双重否定就是在底层集合上读出的 `Here α`{.Agda}，而 `X`{.Agda} 给出可构造集合上的层化存在量化。
<!--ja-->
`Lset α`{.Agda} のある要素が `B`{.Agda} を満たすという命題 `X`{.Agda} は、集合で上界づけられた層化存在量化なので、零化的であり小さな複製をもつ (`∃∈-small`{.Agda})。小さな複製をもつ零化命題は安定である (`null→stableˢ`{.Agda})。その二重否定は基礎の集合で読んだ `Here α`{.Agda} であり、`X`{.Agda} は構成可能集合上の層化存在量化を与える。
<!--/-->

```agda
    X : hProp (ℓ-suc ℓ)
    X = ∥ Σ[ z ∶ V♯ ] ((z ∈ᵗ Lset α) × ⟨ B z ⟩) ∥♯ₚ[ ℓ ]
```

</div>
</details>

<!--en-->
## Recap

A constructible set `x`{.Agda} lies in a stage with an ordinal index, and the least such index exists as data by the least ordinals of the chapter on the description principle (`leastOrd`{.Agda}). This is the stage index `stage x p`{.Agda}, an ordinal (`stage-ord`{.Agda}) whose stage contains `x`{.Agda} (`stage-mem`{.Agda}) and which is the earliest such (`stage-earliest`{.Agda}). Under the description principle a stable property needs neither small copies nor a sheaf existential: a double negation suffices for its least ordinal (`describeLeastOrd`{.Agda}). Hence constructibility is stable (`stableIsL`{.Agda}), and so is every sheaf existential over the constructible sets with a stable body (`stable∃L`{.Agda}), because a witness can be searched for in the least stage that may contain one.
<!--zh-->
## 小结

可构造集合 `x`{.Agda} 落在某个以序数为索引的[层]{.term-ref #stage}中，而由描述原理一章的最小序数 (`leastOrd`{.Agda})，最小的这样的索引作为数据存在。这就是层索引 `stage x p`{.Agda}：它是序数 (`stage-ord`{.Agda})，其[层]{.term-ref #stage}含有 `x`{.Agda} (`stage-mem`{.Agda})，并且是这样的序数中最早的 (`stage-earliest`{.Agda})。在描述原理之下，稳定性质既不需要小副本，也不需要层化存在量化：双重否定就足以得到它的最小序数 (`describeLeastOrd`{.Agda})。因此可构造性是稳定的 (`stableIsL`{.Agda})，可构造集合上每个主体稳定的层化存在量化也是稳定的 (`stable∃L`{.Agda})，因为见证可以在可能含有它的最小[层]{.term-ref #stage}中搜索。
<!--ja-->
## まとめ

構成可能集合 `x`{.Agda} は順序数を添字とするある段階に属し、そのような最小の添字は、記述原理の章の最小の順序数 (`leastOrd`{.Agda}) によりデータとして存在する。これが段階の添字 `stage x p`{.Agda} である。それは順序数であり (`stage-ord`{.Agda})、その段階が `x`{.Agda} を含み (`stage-mem`{.Agda})、そのような順序数のうち最も早いものである (`stage-earliest`{.Agda})。記述原理のもとでは、安定な性質には小さな複製も層化存在量化も要らない。最小の順序数には二重否定で足りる (`describeLeastOrd`{.Agda})。したがって構成可能性は安定であり (`stableIsL`{.Agda})、本体が安定な構成可能集合上の層化存在量化もすべて安定である (`stable∃L`{.Agda})。証人は、それを含みうる最小の段階で探せるからである。
<!--/-->
