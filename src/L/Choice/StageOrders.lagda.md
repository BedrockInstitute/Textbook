```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Well-orders on all stages
<!--zh-->
# 各层上的良序
<!--ja-->
# 各段階上の整列順序
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
For every ordinal, this chapter constructs a strict well-order on the members of the corresponding constructible stage (`orderAt`{.Agda}): sets born at different stages are ordered by their [birth stages]{.term-intro #birth-stage}, and sets born together by their least names over the common earlier stage. Membership induction assembles the orders of all stages at once. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.

A constructible set is a definable subset of some earlier stage, and the stage over which it is first definable is its birth stage. Two sets with different birth stages are easy to compare: the earlier birth comes first. Two sets born over the same stage `δ`{.Agda} are subsets of `Lset δ`{.Agda} defined by formulas, and the preceding chapter compares them by their least names, once `Lset δ`{.Agda} carries a well-order. So the order on a stage uses the orders on the stages below it, and it is defined by recursion along membership. Recursion along membership produces values only in sheaves that are h-sets, which forces a particular form for an order. The chapter answers three questions:

- How is the birth stage of a constructible set defined, and where does it lie?
- How does a well-order of one stage induce an order on the sets born over it?
- How do the orders of all smaller stages assemble into the order of a stage?
<!--zh-->
对每个序数，本章在相应可构造[层]{.term-ref #stage}的元素上构造严格良序 (`orderAt`{.Agda})：[诞生层]{.term-intro #birth-stage}不同的集合按诞生层排序，同时诞生的集合则按共同前[层]{.term-ref #stage}之上的最小名字排序。成员关系归纳同时给出各[层]{.term-ref #stage}的序。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。

可构造集合是某个更早的[层]{.term-ref #stage}的可定义子集，它首次可定义所在的[层]{.term-ref #stage}就是它的诞生层。诞生层不同的两个集合很容易比较：诞生较早的在前。在同一[层]{.term-ref #stage} `δ`{.Agda} 之上诞生的两个集合，都是 `Lset δ`{.Agda} 的由公式定义的子集；一旦 `Lset δ`{.Agda} 带有良序，上一章就按它们的最小名字来比较。所以一个[层]{.term-ref #stage}上的序要用到它之下各[层]{.term-ref #stage}上的序，它由沿成员关系的递归定义。沿成员关系的递归只在作为 h-集合的[层]{.term-ref #sheaf}中取值，这就决定了序必须采取的形式。本章回答三个问题：

- 可构造集合的诞生层如何定义，它位于何处？
- 一个[层]{.term-ref #stage}上的良序如何诱导在它之上诞生的集合的序？
- 所有更小[层]{.term-ref #stage}上的序如何装配成一个[层]{.term-ref #stage}的序？
<!--ja-->
本章は、各順序数について、対応する構成可能段階の要素上の狭義整列順序を構成する (`orderAt`{.Agda})。[誕生段階]{.term-intro #birth-stage}が異なる集合はそれによって、同時に誕生した集合は共通の前の段階の上での最小の名前によって順序づけられる。所属関係に関する帰納法によって、すべての段階の順序が一度に得られる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。

構成可能集合は、ある早い段階の定義可能部分集合であり、それが最初に定義可能になる段階が誕生段階である。誕生段階が異なる二つの集合は比較しやすい。誕生が早いほうが前に来る。同じ段階 `δ`{.Agda} の上で誕生した二つの集合は、論理式で定義された `Lset δ`{.Agda} の部分集合であり、`Lset δ`{.Agda} が整列順序をもつなら、前の章がそれらを最小の名前によって比較する。したがって一つの段階の上の順序は、その下の段階の上の順序を用い、帰属に沿った再帰で定義される。帰属に沿った再帰は、h-集合である層にしか値をとれないので、順序のとるべき形が定まる。本章は三つの問いに答える。

- 構成可能集合の誕生段階はどう定義され、どこにあるか。
- 一つの段階の整列順序は、その上で誕生した集合の上の順序をどう導くか。
- より小さなすべての段階の上の順序は、どのように組み合わさって一つの段階の順序になるか。
<!--/-->

```agda
module L.Choice.StageOrders {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯⁺; ⟨_⟩♯; isSetHProp♯; isSheaf; isSheafΠ; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯
        ; ∣_∣♯; rec♯; recΩ; absurd♯; map♯; bind♯; isSheafHProp♯; isSheafΣnull; module Connectives )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ; ∈-irrefl; ∈-induction; ∈-rec; ∈-rec-eq )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ↪-inj )
open import V.Constructions {ℓ} Ω♯r using ( sucV; self∈sucV )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; mem-ord )
open import V.Ordinal.Linear {ℓ} Ω♯r using ( ord-tri ) renaming ( Tri to Tri₃ )
open import L.Constructible {ℓ} Ω♯r using ( isL; Lset; Lset→isL )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem; stage-earliest )
open import L.Axioms.Basic {ℓ} Ω♯r using ( Lset-suc )
open import L.Choice.FirstIntersectionStage {ℓ} Ω♯r using ( IsPredOf; predOf; carveAt )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯r using ( Tri-map )
open import L.Choice.CanonicalNames {ℓ} Ω♯r using ( module Naming )
open import L.WellOrder.Base {ℓ} using ( Tri; lt; eq; gt; SWO♯; module SWO♯; IsLeast )
```

<!--en-->
## The birth stage of a constructible set

A constructible set `x`{.Agda} belongs to some stage `Lset σ`{.Agda}, and `stage x p`{.Agda} is the earliest such `σ`{.Agda}, where `p : ⟨ isL x ⟩`{.Agda} is the proof that `x`{.Agda} is constructible. A stage is the union of the definable power sets of the earlier stages, so `x`{.Agda} is already definable over a stage below `stage x p`{.Agda}, and minimality forces `stage x p`{.Agda} to be a successor `sucV δ`{.Agda}. The ordinal `δ`{.Agda} is the birth stage of `x`{.Agda}: the stage over which `x`{.Agda} first appears as a definable subset.

We read membership in the structure `𝒮̃ᵥ`{.Agda} of the hierarchy `V♯`{.Agda}, as in the preceding chapter: `x ∈ˢ y`{.Agda} is a [null proposition]{.term-ref #null-proposition} and `x ∈ᵗ y`{.Agda} is its underlying type.
<!--zh-->
## 可构造集合的诞生层

可构造集合 `x`{.Agda} 属于某个[层]{.term-ref #stage} `Lset σ`{.Agda}，`stage x p`{.Agda} 是这样的 `σ`{.Agda} 中最早的一个，其中 `p : ⟨ isL x ⟩`{.Agda} 是 `x`{.Agda} 可构造的证明。一个[层]{.term-ref #stage}是更早各[层]{.term-ref #stage}的可定义幂集之并，所以 `x`{.Agda} 在 `stage x p`{.Agda} 之下的某个[层]{.term-ref #stage}上已经可定义，而极小性迫使 `stage x p`{.Agda} 是后继 `sucV δ`{.Agda}。序数 `δ`{.Agda} 就是 `x`{.Agda} 的诞生层：`x`{.Agda} 首次作为可定义子集出现时所在的[层]{.term-ref #stage}。

如同上一章，我们在累积层级 `V♯`{.Agda} 的结构 `𝒮̃ᵥ`{.Agda} 中读成员关系：`x ∈ˢ y`{.Agda} 是[零化命题]{.term-ref #null-proposition}，`x ∈ᵗ y`{.Agda} 是它的底层类型。
<!--ja-->
## 構成可能集合の誕生段階

構成可能集合 `x`{.Agda} はある段階 `Lset σ`{.Agda} に属し、`stage x p`{.Agda} はそのような `σ`{.Agda} のうち最も早いものである。ここで `p : ⟨ isL x ⟩`{.Agda} は `x`{.Agda} が構成可能であることの証明である。段階は、より早い段階の定義可能冪集合の和集合なので、`x`{.Agda} は `stage x p`{.Agda} より下のある段階の上ですでに定義可能であり、極小性により `stage x p`{.Agda} は後者 `sucV δ`{.Agda} でなければならない。順序数 `δ`{.Agda} が `x`{.Agda} の誕生段階であり、`x`{.Agda} が定義可能部分集合として最初に現れる段階である。

前の章と同じく、帰属は累積階層 `V♯`{.Agda} の構造 `𝒮̃ᵥ`{.Agda} で読む。`x ∈ˢ y`{.Agda} は[零化命題]{.term-ref #null-proposition}であり、`x ∈ᵗ y`{.Agda} はその基礎型である。
<!--/-->

```agda
open ZFStructure 𝒮̃ᵥ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Order data will be shown to form an h-set, and this uses that h-sets are closed under dependent functions (`isSetΠ`{.Agda}, `isSetΠ2`{.Agda}).
<!--zh-->
下面要证明次序数据构成 h-集合，这用到 h-集合对依值函数封闭 (`isSetΠ`{.Agda}、`isSetΠ2`{.Agda})。
<!--ja-->
順序のデータが h-集合をなすことを後で示すが、これは h-集合が依存関数について閉じていること (`isSetΠ`{.Agda}、`isSetΠ2`{.Agda}) を用いる。
<!--/-->

```agda
open import Cubical.Foundations.HLevels using ( isSetΠ; isSetΠ2 )
```

<!--en-->
**Construction** (`theCarve`{.Agda}) The earliest stage `stage x p`{.Agda} is an ordinal that carries the property of containing `x`{.Agda}, and no smaller ordinal does (`stage-ord`{.Agda}, `stage-earliest`{.Agda}). The general result `predOf`{.Agda} then gives its predecessor, provided that merely some `δ`{.Agda} below the stage has the property at `sucV δ`{.Agda}. That is `carveAt`{.Agda}: a member of `Lset σ`{.Agda} lies in the definable power set of an earlier stage, so the property holds at its successor, which is the identity `λ δ hz → hz`{.Agda}. The result is an ordinal `δ`{.Agda} with `IsPredOf (stage x p) δ`{.Agda}, that is, with `sucV δ ≡ stage x p`{.Agda}.
<!--zh-->
**构造** (`theCarve`{.Agda}) 最早的[层]{.term-ref #stage} `stage x p`{.Agda} 是序数，具有「包含 `x`{.Agda}」这一性质，而更小的序数都不具有 (`stage-ord`{.Agda}、`stage-earliest`{.Agda})。一般结果 `predOf`{.Agda} 因此给出它的前驱，只要仅仅存在这[层]{.term-ref #stage}之下的某个 `δ`{.Agda} 使性质在 `sucV δ`{.Agda} 处成立。这正是 `carveAt`{.Agda}：`Lset σ`{.Agda} 的元素属于某个更早的[层]{.term-ref #stage}的可定义幂集，所以性质在它的后继处成立，这就是恒等函数 `λ δ hz → hz`{.Agda}。结果是一个序数 `δ`{.Agda} 连同 `IsPredOf (stage x p) δ`{.Agda}，即 `sucV δ ≡ stage x p`{.Agda}。
<!--ja-->
**構成** (`theCarve`{.Agda}) 最も早い段階 `stage x p`{.Agda} は、`x`{.Agda} を含むという性質をもつ順序数であり、それより小さい順序数はこの性質をもたない (`stage-ord`{.Agda}、`stage-earliest`{.Agda})。したがって一般的な結果 `predOf`{.Agda} がその直前の順序数を与える。ただし、この段階より下のある `δ`{.Agda} について、性質が `sucV δ`{.Agda} で成り立つことが単に存在する必要がある。これが `carveAt`{.Agda} である。`Lset σ`{.Agda} の要素は早い段階の定義可能冪集合に属するので、性質はその後者で成り立ち、これは恒等関数 `λ δ hz → hz`{.Agda} である。結果は順序数 `δ`{.Agda} と `IsPredOf (stage x p) δ`{.Agda}、すなわち `sucV δ ≡ stage x p`{.Agda} である。
<!--/-->

```agda
theCarve : (x : S) (p : ⟨ isL x ⟩) → Σ[ δ ∶ S ] IsPredOf (stage x p) δ
theCarve x p = predOf (λ σ → x ∈ˢ Lset σ) (stage x p) (stage-ord x p) (stage-earliest x p)
  (carveAt (λ σ → x ∈ˢ Lset σ) (stage x p) x (stage-mem x p) (λ δ hz → hz))
```

<!--en-->
**Definition** (`birth`{.Agda}) The birth stage of `x`{.Agda} is the first component of `theCarve x p`{.Agda}. The definition is sealed with `opaque`{.Agda}, so that later arguments use the properties proved below and not the construction.
<!--zh-->
**定义** (`birth`{.Agda}) `x`{.Agda} 的诞生层是 `theCarve x p`{.Agda} 的第一分量。定义用 `opaque`{.Agda} 封装，使得后面的论证使用下面证明的性质，而不使用构造本身。
<!--ja-->
**定義** (`birth`{.Agda}) `x`{.Agda} の誕生段階は `theCarve x p`{.Agda} の第一成分である。定義は `opaque`{.Agda} で封じてあり、後の議論は構成そのものではなく、以下で証明する性質を用いる。
<!--/-->

```agda
opaque
  birth : (x : S) → ⟨ isL x ⟩ → S
  birth x p = theCarve x p .fst
```

<!--en-->
**Lemma** (`birth-ord`{.Agda}) The birth stage is an ordinal, by the first component of the second projection of `theCarve x p`{.Agda}. Hence it can be compared with other ordinals and used as an index for membership induction.
<!--zh-->
**引理** (`birth-ord`{.Agda}) 诞生层是序数，这是 `theCarve x p`{.Agda} 的第二投影的第一分量。因此它可以和其他序数比较，也可以用作成员关系归纳的索引。
<!--ja-->
**補題** (`birth-ord`{.Agda}) 誕生段階は順序数である。これは `theCarve x p`{.Agda} の第二射影の第一成分である。したがって他の順序数と比較でき、帰属に関する帰納法の添字として使える。
<!--/-->

```agda
opaque
  unfolding birth
  birth-ord : (x : S) (p : ⟨ isL x ⟩) → IsOrd (birth x p)
  birth-ord x p = theCarve x p .snd .fst
```

<!--en-->
**Lemma** (`birth-suc`{.Agda}) The second component gives the defining equation `sucV (birth x p) ≡ stage x p`{.Agda}. It connects two viewpoints: `stage`{.Agda} says where `x`{.Agda} first belongs, and `birth`{.Agda} says over which stage `x`{.Agda} was formed.
<!--zh-->
**引理** (`birth-suc`{.Agda}) 第二分量给出定义等式 `sucV (birth x p) ≡ stage x p`{.Agda}。它联系起两种观点：`stage`{.Agda} 说明 `x`{.Agda} 首次属于哪一[层]{.term-ref #stage}，`birth`{.Agda} 说明 `x`{.Agda} 是在哪一[层]{.term-ref #stage}之上形成的。
<!--ja-->
**補題** (`birth-suc`{.Agda}) 第二成分が定義の等式 `sucV (birth x p) ≡ stage x p`{.Agda} を与える。これは二つの見方を結ぶ。`stage`{.Agda} は `x`{.Agda} が最初にどこに属するかを、`birth`{.Agda} は `x`{.Agda} がどの段階の上で作られたかを述べる。
<!--/-->

```agda
  birth-suc : (x : S) (p : ⟨ isL x ⟩) → sucV (birth x p) ≡ stage x p
  birth-suc x p = theCarve x p .snd .snd
```

<!--en-->
**Lemma** (`birth-mem`{.Agda}) The set `x`{.Agda} belongs to the successor of its birth stage, because it belongs to its earliest stage and that stage is `sucV (birth x p)`{.Agda}. This is the membership that lets us treat `x`{.Agda} as a definable subset of `Lset (birth x p)`{.Agda} and name it there.
<!--zh-->
**引理** (`birth-mem`{.Agda}) 集合 `x`{.Agda} 属于它的诞生层的后继，因为它属于自己最早的[层]{.term-ref #stage}，而这一[层]{.term-ref #stage}就是 `sucV (birth x p)`{.Agda}。这个成员关系使我们能把 `x`{.Agda} 看作 `Lset (birth x p)`{.Agda} 的可定义子集，并在那里给它命名。
<!--ja-->
**補題** (`birth-mem`{.Agda}) 集合 `x`{.Agda} は誕生段階の後者に属する。`x`{.Agda} は最も早い段階に属し、その段階が `sucV (birth x p)`{.Agda} だからである。この帰属により、`x`{.Agda} を `Lset (birth x p)`{.Agda} の定義可能部分集合として扱い、そこで名前を付けることができる。
<!--/-->

```agda
birth-mem : (x : S) (p : ⟨ isL x ⟩) → x ∈ᵗ Lset (sucV (birth x p))
birth-mem x p = subst (λ w → x ∈ᵗ Lset w) (sym (birth-suc x p)) (stage-mem x p)
```

<!--en-->
**Lemma** (`birth-stage`{.Agda}) The birth stage belongs to the earliest stage containing `x`{.Agda}: it lies in its own successor (`self∈sucV`{.Agda}), and the successor is `stage x p`{.Agda} by `birth-suc`{.Agda}.
<!--zh-->
**引理** (`birth-stage`{.Agda}) 诞生层属于包含 `x`{.Agda} 的最早的[层]{.term-ref #stage}：它属于自己的后继 (`self∈sucV`{.Agda})，而由 `birth-suc`{.Agda} 这个后继就是 `stage x p`{.Agda}。
<!--ja-->
**補題** (`birth-stage`{.Agda}) 誕生段階は、`x`{.Agda} を含む最も早い段階に属する。それは自分自身の後者に属し (`self∈sucV`{.Agda})、`birth-suc`{.Agda} によりその後者は `stage x p`{.Agda} だからである。
<!--/-->

```agda
birth-stage : (x : S) (p : ⟨ isL x ⟩) → birth x p ∈ᵗ stage x p
birth-stage x p = subst (birth x p ∈ᵗ_) (birth-suc x p) (self∈sucV (birth x p))
```

<!--en-->
**Lemma** (`birth-proof`{.Agda}) The birth stage does not depend on the proof of constructibility. Constructibility is a proposition, so any two proofs `p`{.Agda} and `q`{.Agda} are equal, and applying `birth x`{.Agda} to that equality gives `birth x p ≡ birth x q`{.Agda}.
<!--zh-->
**引理** (`birth-proof`{.Agda}) 诞生层不依赖可构造性的证明。可构造性是命题，所以任意两个证明 `p`{.Agda} 与 `q`{.Agda} 相等，把 `birth x`{.Agda} 作用于这个相等，得到 `birth x p ≡ birth x q`{.Agda}。
<!--ja-->
**補題** (`birth-proof`{.Agda}) 誕生段階は構成可能性の証明に依存しない。構成可能性は命題なので、任意の二つの証明 `p`{.Agda} と `q`{.Agda} は等しく、この等式に `birth x`{.Agda} を適用すると `birth x p ≡ birth x q`{.Agda} が得られる。
<!--/-->

```agda
birth-proof : (x : S) (p q : ⟨ isL x ⟩) → birth x p ≡ birth x q
birth-proof x p q = cong (birth x) ((isL x) .snd p q)
```

<!--en-->
**Lemma** (`birth-in`{.Agda}) If `x`{.Agda} lies in `Lset γ`{.Agda} for an ordinal `γ`{.Agda}, the birth stage of `x`{.Agda} belongs to `γ`{.Agda}. This is what places every member of a stage among the smaller ordinals, for which the induction hypothesis will already supply an order. The comparison of the ordinals `γ`{.Agda} and `stage x p`{.Agda} (`ord-tri`{.Agda}) is a sheaf existential, and the goal is a null proposition, so `rec♯`{.Agda} eliminates it into the helper `decideIn`{.Agda}.
<!--zh-->
**引理** (`birth-in`{.Agda}) 若 `x`{.Agda} 属于某个序数 `γ`{.Agda} 的 `Lset γ`{.Agda}，则 `x`{.Agda} 的诞生层属于 `γ`{.Agda}。正是这一点把一个[层]{.term-ref #stage}的每个元素的诞生层放在更小的序数之中，归纳假设已经为这些序数提供了序。序数 `γ`{.Agda} 与 `stage x p`{.Agda} 的比较 (`ord-tri`{.Agda}) 是层化存在量化，而目标是零化命题，所以 `rec♯`{.Agda} 把它消去到辅助函数 `decideIn`{.Agda} 中。
<!--ja-->
**補題** (`birth-in`{.Agda}) `x`{.Agda} が順序数 `γ`{.Agda} について `Lset γ`{.Agda} に属するなら、`x`{.Agda} の誕生段階は `γ`{.Agda} に属する。これによって、段階のすべての要素の誕生段階が、帰納法の仮定がすでに順序を与えているより小さな順序数の中に置かれる。順序数 `γ`{.Agda} と `stage x p`{.Agda} の比較 (`ord-tri`{.Agda}) は層化存在量化であり、目標は零化命題なので、`rec♯`{.Agda} がそれを補助関数 `decideIn`{.Agda} へ除去する。
<!--/-->

```agda
birth-in : (γ : S) → IsOrd γ → (x : S) (p : ⟨ isL x ⟩) → x ∈ᵗ Lset γ → birth x p ∈ᵗ γ
birth-in γ ordγ x p h = rec♯ ((birth x p ∈ γ) .fst) ((birth x p ∈ γ) .snd) decideIn
  (ord-tri γ ordγ (stage x p) (stage-ord x p))
  where
```

<!--en-->
**Proof** There are three cases. The case `γ ∈ stage x p`{.Agda} is impossible: it would be an earlier stage containing `x`{.Agda}, against `stage-earliest`{.Agda}. If `γ`{.Agda} equals the earliest stage, `birth-stage`{.Agda} gives the membership after transport. If the earliest stage belongs to `γ`{.Agda}, the transitivity of the ordinal `γ`{.Agda} combines `birth x p ∈ stage x p`{.Agda} with `stage x p ∈ γ`{.Agda}.
<!--zh-->
**证明** 有三种情形。`γ ∈ stage x p`{.Agda} 的情形不可能：那会是包含 `x`{.Agda} 的更早的[层]{.term-ref #stage}，与 `stage-earliest`{.Agda} 矛盾。若 `γ`{.Agda} 等于最早的[层]{.term-ref #stage}，则 `birth-stage`{.Agda} 经传输给出成员关系。若最早的[层]{.term-ref #stage}属于 `γ`{.Agda}，则序数 `γ`{.Agda} 的传递性把 `birth x p ∈ stage x p`{.Agda} 与 `stage x p ∈ γ`{.Agda} 合起来。
<!--ja-->
**証明** 三つの場合がある。`γ ∈ stage x p`{.Agda} の場合は起こらない。それは `x`{.Agda} を含むより早い段階であり、`stage-earliest`{.Agda} に反する。`γ`{.Agda} が最も早い段階に等しければ、`birth-stage`{.Agda} が輸送の後に帰属を与える。最も早い段階が `γ`{.Agda} に属するなら、順序数 `γ`{.Agda} の推移性が `birth x p ∈ stage x p`{.Agda} と `stage x p ∈ γ`{.Agda} を結びつける。
<!--/-->

```agda
  decideIn : Tri₃ γ (stage x p) → birth x p ∈ᵗ γ
  decideIn (inl γ∈)       = ⊥₀-rec (stage-earliest x p γ ordγ h γ∈)
  decideIn (inr (inl e))  = subst (birth x p ∈ᵗ_) (sym e) (birth-stage x p)
  decideIn (inr (inr s∈)) = ordγ .fst (birth-stage x p) s∈
```

<!--en-->
## Orders as sheaf-valued data

The order of a stage will be defined by recursion along membership, and the recursor of `V♯`{.Agda} (`∈-rec`{.Agda}) produces values only in a type that is an h-set and a [sheaf]{.term-ref #sheaf}. A strict well-order in the sense of `SWO♯`{.Agda} has a relation with values in arbitrary types of `Type (ℓ-suc ℓ)`{.Agda}, which is neither. We therefore take the relation to be valued in the null propositions `Ω♯⁺ ℓ`{.Agda} and collect the four laws into one proposition `IsSWO`{.Agda}. That proposition is null, so the pairs of a relation and a proof of `IsSWO`{.Agda}, the order data, form an h-set and a sheaf, and `toSWO`{.Agda} turns order data back into a record `SWO♯`{.Agda}.

The module below fixes a type `A`{.Agda} and a relation `R`{.Agda} valued in `Ω♯⁺ ℓ`{.Agda}; inside it, `a < b`{.Agda} abbreviates the type underlying `R a b`{.Agda}.
<!--zh-->
## 取值于[层]{.term-ref #sheaf}的次序数据

[层]{.term-ref #stage}的序将由沿成员关系的递归定义，而 `V♯`{.Agda} 的递归子 (`∈-rec`{.Agda}) 只在既是 h-集合又是[层]{.term-ref #sheaf}的类型中取值。`SWO♯`{.Agda} 意义下的严格良序，其关系取值于 `Type (ℓ-suc ℓ)`{.Agda} 中的任意类型，这两条都不满足。因此我们让关系取值于零化命题 `Ω♯⁺ ℓ`{.Agda}，并把四条定律收集成一个命题 `IsSWO`{.Agda}。这个命题是零化的，所以关系与 `IsSWO`{.Agda} 的证明所成的对，即次序数据，构成 h-集合与[层]{.term-ref #sheaf}，而 `toSWO`{.Agda} 把次序数据变回记录 `SWO♯`{.Agda}。

下面的模块固定一个类型 `A`{.Agda} 和一个取值于 `Ω♯⁺ ℓ`{.Agda} 的关系 `R`{.Agda}；在其中，`a < b`{.Agda} 是 `R a b`{.Agda} 的底层类型的缩写。
<!--ja-->
## 層に値をとる順序のデータ

段階の順序は帰属に沿った再帰で定義され、`V♯`{.Agda} の再帰子 (`∈-rec`{.Agda}) は、h-集合であり[層]{.term-ref #sheaf}でもある型にしか値をとらない。`SWO♯`{.Agda} の意味での狭義整列順序は、`Type (ℓ-suc ℓ)`{.Agda} の任意の型に値をとる関係をもち、そのどちらでもない。そこで関係を零化命題 `Ω♯⁺ ℓ`{.Agda} に値をとるものとし、四つの法則を一つの命題 `IsSWO`{.Agda} にまとめる。この命題は零化的なので、関係と `IsSWO`{.Agda} の証明の対、すなわち順序のデータは h-集合かつ層をなし、`toSWO`{.Agda} は順序のデータをレコード `SWO♯`{.Agda} に戻す。

以下のモジュールは型 `A`{.Agda} と、`Ω♯⁺ ℓ`{.Agda} に値をとる関係 `R`{.Agda} を固定する。その中で `a < b`{.Agda} は `R a b`{.Agda} の基礎型の略記である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {A : Type (ℓ-suc ℓ)} (R : A → A → Ω♯⁺ ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The type underlying the truth value of `R a b`{.Agda}.
<!--zh-->
`R a b`{.Agda} 的真值的底层类型。
<!--ja-->
`R a b`{.Agda} の真理値の基礎型である。
<!--/-->

```agda
  private
    _<_ : A → A → Type (ℓ-suc ℓ)
    a < b = ⟨ R a b ⟩♯
```

<!--en-->
**Definition** (`IsSWO`{.Agda}) The four laws of a strict well-order, as in `SWO♯`{.Agda}: the trichotomy of any two elements as a sheaf existential, irreflexivity, transitivity, and well-foundedness in the sheafified sense `Sheafified.WellFounded♯`{.Agda}.
<!--zh-->
**定义** (`IsSWO`{.Agda}) 严格良序的四条定律，与 `SWO♯`{.Agda} 中相同：任意两个元素的三分律 (作为层化存在量化)、非自反性、传递性，以及层化意义下的良基性 `Sheafified.WellFounded♯`{.Agda}。
<!--ja-->
**定義** (`IsSWO`{.Agda}) 狭義整列順序の四つの法則であり、`SWO♯`{.Agda} と同じものである。任意の二要素の三分律 (層化存在量化として)、非反射性、推移性、層化された意味での整礎性 `Sheafified.WellFounded♯`{.Agda}。
<!--/-->

```agda
  IsSWO : Type (ℓ-suc ℓ)
  IsSWO = ((a b : A) → ∥ Tri (a < b) (a ≡ b) (b < a) ∥♯[ ℓ ])
        × ((a : A) → a < a → ⊥₀)
        × ((a b c : A) → a < b → b < c → a < c)
        × Sheafified.WellFounded♯ _<_ ℓ
```

<!--en-->
**Lemma** (`isPropIsSWO`{.Agda}) The laws form a proposition.
<!--zh-->
**引理** (`isPropIsSWO`{.Agda}) 这些定律构成命题。
<!--ja-->
**補題** (`isPropIsSWO`{.Agda}) これらの法則は命題をなす。
<!--/-->

```agda
  isPropIsSWO : isProp IsSWO
```

<!--en-->
**Proof** Each conjunct is a proposition. A function into a proposition is a proposition (`isPropΠ`{.Agda}). The sheaf existential is a proposition by its truncation constructor, abbreviated `squash♯′`{.Agda}. The empty type is a proposition. Transitivity ends in `R a c`{.Agda}, which is a proposition because it is a null proposition. Accessibility is a proposition (`Sheafified.isPropAcc♯`{.Agda}).
<!--zh-->
**证明** 每个合取项都是命题。以命题为值的函数是命题 (`isPropΠ`{.Agda})。层化存在量化由其截断构造子是命题，缩写为 `squash♯′`{.Agda}。空类型是命题。传递性以 `R a c`{.Agda} 结尾，它是零化命题，因而是命题。可及性是命题 (`Sheafified.isPropAcc♯`{.Agda})。
<!--ja-->
**証明** 各連言肢は命題である。命題に値をとる関数は命題である (`isPropΠ`{.Agda})。層化存在量化は切り詰めの構成子により命題であり、これを `squash♯′`{.Agda} と略記する。空型は命題である。推移性は `R a c`{.Agda} で終わり、これは零化命題なので命題である。到達可能性は命題である (`Sheafified.isPropAcc♯`{.Agda})。
<!--/-->

```agda
  isPropIsSWO = isProp× (isPropΠ λ _ → isPropΠ λ _ → squash♯′)
    (isProp× (isPropΠ λ _ → isPropΠ λ _ → isProp⊥)
      (isProp× (isPropΠ λ a → isPropΠ λ _ → isPropΠ λ c → isPropΠ λ _ → isPropΠ λ _ → R a c .fst .snd)
        (isPropΠ λ _ → Sheafified.isPropAcc♯ _<_ ℓ)))
    where
```

<!--en-->
The abbreviation `squash♯′`{.Agda}, for any type `X`{.Agda}.
<!--zh-->
缩写 `squash♯′`{.Agda}，对任意类型 `X`{.Agda}。
<!--ja-->
略記 `squash♯′`{.Agda} であり、任意の型 `X`{.Agda} について定める。
<!--/-->

```agda
    squash♯′ : ∀ {ℓx} {X : Type ℓx} → isProp ∥ X ∥♯[ ℓ ]
    squash♯′ = ∥ _ ∥♯ₚ[ ℓ ] .snd
```

<!--en-->
**Lemma** (`nullIsSWO`{.Agda}) The laws form a null proposition.
<!--zh-->
**引理** (`nullIsSWO`{.Agda}) 这些定律构成零化命题。
<!--ja-->
**補題** (`nullIsSWO`{.Agda}) これらの法則は零化命題をなす。
<!--/-->

```agda
  nullIsSWO : isNull ℓ (IsSWO , isPropIsSWO)
```

<!--en-->
**Proof** Let `P`{.Agda} be irrefutable and let `f p`{.Agda} prove the laws for each `p`{.Agda} in `P`{.Agda}. Each law is proved by the nullness of its conclusion. Trichotomy is a sheaf existential, which is null (`null∥∥♯`{.Agda}). Irreflexivity concludes `⊥₀`{.Agda}: if every `p`{.Agda} in `P`{.Agda} led to a contradiction, `P`{.Agda} would be refuted, which its irrefutability `d`{.Agda} excludes. Transitivity concludes `R a c`{.Agda}, which is null as a truth value. Well-foundedness concludes accessibility, which is null by `Sheafified.nullAcc♯`{.Agda}.
<!--zh-->
**证明** 设 `P`{.Agda} 不可反驳，且对 `P`{.Agda} 中的每个 `p`{.Agda}，`f p`{.Agda} 证明这些定律。每条定律都由其结论的零化性证明。三分律是层化存在量化，它是零化的 (`null∥∥♯`{.Agda})。非自反性的结论是 `⊥₀`{.Agda}：若 `P`{.Agda} 中的每个 `p`{.Agda} 都导出矛盾，则 `P`{.Agda} 被反驳，而它的不可反驳性 `d`{.Agda} 排除了这一点。传递性的结论是 `R a c`{.Agda}，作为真值它是零化的。良基性的结论是可及性，由 `Sheafified.nullAcc♯`{.Agda} 它是零化的。
<!--ja-->
**証明** `P`{.Agda} を反論不能とし、`P`{.Agda} の各 `p`{.Agda} について `f p`{.Agda} が法則を証明するとする。各法則は、その結論の零化性によって証明される。三分律は層化存在量化であり、零化的である (`null∥∥♯`{.Agda})。非反射性の結論は `⊥₀`{.Agda} である。`P`{.Agda} の各 `p`{.Agda} が矛盾を導くなら `P`{.Agda} は反駁されるが、その反論不能性 `d`{.Agda} がこれを排除する。推移性の結論は `R a c`{.Agda} であり、真理値として零化的である。整礎性の結論は到達可能性であり、`Sheafified.nullAcc♯`{.Agda} により零化的である。
<!--/-->

```agda
  nullIsSWO P d f =
      (λ a b → null∥∥♯ _ P d λ p → f p .fst a b)
    , (λ a h → d λ p → f p .snd .fst a h)
    , (λ a b c h k → R a c .snd P d λ p → f p .snd .snd .fst a b c h k)
    , (λ a → Sheafified.nullAcc♯ _<_ ℓ a P d λ p → f p .snd .snd .snd a)
```

<!--en-->
**Construction** (`toSWO`{.Agda}) Order data satisfying `IsSWO`{.Agda} is a record `SWO♯`{.Agda}: the relation is `_<_`{.Agda} and the four fields are the four components of the proof.
<!--zh-->
**构造** (`toSWO`{.Agda}) 满足 `IsSWO`{.Agda} 的次序数据就是一个记录 `SWO♯`{.Agda}：关系是 `_<_`{.Agda}，四个字段是证明的四个分量。
<!--ja-->
**構成** (`toSWO`{.Agda}) `IsSWO`{.Agda} を満たす順序のデータはレコード `SWO♯`{.Agda} である。関係は `_<_`{.Agda} であり、四つのフィールドは証明の四つの成分である。
<!--/-->

```agda
  toSWO : IsSWO → SWO♯ A
```

<!--en-->
The record has the relation `_<_`{.Agda} and one field for each component of the proof `o`{.Agda}. The first component of `o`{.Agda} is trichotomy.
<!--zh-->
这个记录以关系 `_<_`{.Agda} 为关系字段，证明 `o`{.Agda} 的每个分量对应一个字段。`o`{.Agda} 的第一个分量是三分律。
<!--ja-->
このレコードは関係 `_<_`{.Agda} と、証明 `o`{.Agda} の各成分に対応するフィールドをもつ。`o`{.Agda} の第一成分は三分律である。
<!--/-->

```agda
  toSWO o = record
    { _<∙_   = _<_
    ; tri∙   = o .fst
```

<!--en-->
The remaining components, in order, are irreflexivity, transitivity and well-foundedness.
<!--zh-->
其余分量依次是非自反性、传递性与良基性。
<!--ja-->
残りの成分は、順に非反射性、推移性、整礎性である。
<!--/-->

```agda
    ; irr∙   = o .snd .fst
    ; trans∙ = o .snd .snd .fst
    ; wf∙    = o .snd .snd .snd }
```

</div>
</details>

<!--en-->
**Definition** (`OrderData`{.Agda}) Order data on a type `A`{.Agda} is a relation valued in `Ω♯⁺ ℓ`{.Agda} together with a proof of `IsSWO`{.Agda}.
<!--zh-->
**定义** (`OrderData`{.Agda}) 类型 `A`{.Agda} 上的次序数据，是一个取值于 `Ω♯⁺ ℓ`{.Agda} 的关系，连同 `IsSWO`{.Agda} 的证明。
<!--ja-->
**定義** (`OrderData`{.Agda}) 型 `A`{.Agda} 上の順序のデータは、`Ω♯⁺ ℓ`{.Agda} に値をとる関係と、`IsSWO`{.Agda} の証明の組である。
<!--/-->

```agda
OrderData : Type (ℓ-suc ℓ) → Type (ℓ-suc (ℓ-suc ℓ))
OrderData A = Σ[ R ∶ (A → A → Ω♯⁺ ℓ) ] IsSWO R
```

<!--en-->
**Construction** (`order`{.Agda}) Order data yields the strict well-order of the record `SWO♯`{.Agda}, by `toSWO`{.Agda} applied to its two components.
<!--zh-->
**构造** (`order`{.Agda}) 次序数据给出记录 `SWO♯`{.Agda} 的严格良序，办法是把 `toSWO`{.Agda} 作用于它的两个分量。
<!--ja-->
**構成** (`order`{.Agda}) 順序のデータは、その二つの成分に `toSWO`{.Agda} を適用して、レコード `SWO♯`{.Agda} の狭義整列順序を与える。
<!--/-->

```agda
order : {A : Type (ℓ-suc ℓ)} → OrderData A → SWO♯ A
order o = toSWO (o .fst) (o .snd)
```

<!--en-->
**Lemma** (`isSetOrderData`{.Agda}) Order data is an h-set. The relations are functions into the set `Ω♯⁺ ℓ`{.Agda} (`isSetHProp♯`{.Agda}, `isSetΠ2`{.Agda}), and `IsSWO`{.Agda} is a proposition, hence a set.
<!--zh-->
**引理** (`isSetOrderData`{.Agda}) 次序数据是 h-集合。关系是到集合 `Ω♯⁺ ℓ`{.Agda} 的函数 (`isSetHProp♯`{.Agda}、`isSetΠ2`{.Agda})，而 `IsSWO`{.Agda} 是命题，因而是集合。
<!--ja-->
**補題** (`isSetOrderData`{.Agda}) 順序のデータは h-集合である。関係は集合 `Ω♯⁺ ℓ`{.Agda} への関数であり (`isSetHProp♯`{.Agda}、`isSetΠ2`{.Agda})、`IsSWO`{.Agda} は命題なので集合である。
<!--/-->

```agda
isSetOrderData : {A : Type (ℓ-suc ℓ)} → isSet (OrderData A)
isSetOrderData = isSetΣ (isSetΠ2 λ _ _ → isSetHProp♯ ℓ (ℓ-suc ℓ)) (λ R → isProp→isSet (isPropIsSWO R))
```

<!--en-->
**Lemma** (`isSheafOrderData`{.Agda}) Order data is a sheaf. The relations form a sheaf, as functions into the sheaf of null propositions (`isSheafΠ`{.Agda}, `isSheafHProp♯`{.Agda}), and a null family of propositions over a sheaf has a sheaf of pairs (`isSheafΣnull`{.Agda}); the family `IsSWO`{.Agda} is null by `nullIsSWO`{.Agda}.
<!--zh-->
**引理** (`isSheafOrderData`{.Agda}) 次序数据是[层]{.term-ref #sheaf}。关系构成[层]{.term-ref #sheaf}，因为它们是到零化命题[层]{.term-ref #sheaf}的函数 (`isSheafΠ`{.Agda}、`isSheafHProp♯`{.Agda})；而[层]{.term-ref #sheaf}上的零化命题族所成的对类型是[层]{.term-ref #sheaf} (`isSheafΣnull`{.Agda})，族 `IsSWO`{.Agda} 由 `nullIsSWO`{.Agda} 是零化的。
<!--ja-->
**補題** (`isSheafOrderData`{.Agda}) 順序のデータは層である。関係は零化命題の層への関数として層をなし (`isSheafΠ`{.Agda}、`isSheafHProp♯`{.Agda})、層の上の零化的な命題の族の対の型は層である (`isSheafΣnull`{.Agda})。族 `IsSWO`{.Agda} は `nullIsSWO`{.Agda} により零化的である。
<!--/-->

```agda
isSheafOrderData : {A : Type (ℓ-suc ℓ)} → isSheaf ℓ (OrderData A)
isSheafOrderData = isSheafΣnull (isSheafΠ λ _ → isSheafΠ λ _ → isSheafHProp♯ {ℓ} {ℓ-suc ℓ})
  (λ R → IsSWO R , isPropIsSWO R) nullIsSWO
```

<!--en-->
## Moving an order along an injection

Orders have to be carried between three carriers: the canonical presentation `⟪ A ⟫`{.Agda} of a set, which the names use for their parameters; the type of members of `A`{.Agda} with their membership certificates, on which the stage orders live; and the new members of a successor stage. In each case the carrier is mapped injectively into a type with a known order, and the order is pulled back along the map.
<!--zh-->
## 沿单射搬运序

序要在三个载体之间搬运：集合的典范呈现 `⟪ A ⟫`{.Agda}，名字用它来放参数；`A`{.Agda} 的带有成员关系证明的元素所成的类型，各[层]{.term-ref #stage}的序定义在它上面；以及后继层的新元素。在每种情形里，载体被单射地映入一个已有序的类型，序再沿这个映射拉回。
<!--ja-->
## 単射に沿った順序の移送

順序は三つの台の間で移送しなければならない。名前がパラメータに用いる集合の正準な提示 `⟪ A ⟫`{.Agda}、段階の順序が定義される、帰属の証明つきの `A`{.Agda} の要素の型、後者段階の新しい要素である。いずれの場合も、台は順序の知られた型へ単射で写され、順序はその写像に沿って引き戻される。
<!--/-->

<!--en-->
**Definition** (`Mem`{.Agda}) A member of `A`{.Agda} is a set together with a proof that it belongs to `A`{.Agda}. The certificate is a proposition, since membership is a null proposition, so two members with the same underlying set are equal. We use this repeatedly, through `Σ≡Prop`{.Agda}.
<!--zh-->
**定义** (`Mem`{.Agda}) `A`{.Agda} 的元素是一个集合，连同它属于 `A`{.Agda} 的证明。证明是命题，因为成员关系是零化命题，所以[底层]{.gloss}集合相同的两个元素相等。我们反复借助 `Σ≡Prop`{.Agda} 使用这一点。
<!--ja-->
**定義** (`Mem`{.Agda}) `A`{.Agda} の要素とは、集合と、それが `A`{.Agda} に属することの証明の組である。帰属は零化命題なので証明は命題であり、基礎となる集合が同じ二つの要素は等しい。これを `Σ≡Prop`{.Agda} を通して繰り返し用いる。
<!--/-->

```agda
Mem : S → Type (ℓ-suc ℓ)
Mem A = Σ[ x ∶ S ] (x ∈ᵗ A)
```

<!--en-->
For a strict well-order `w`{.Agda} on a type `A`{.Agda}, we need its relation as a plain function.
<!--zh-->
对类型 `A`{.Agda} 上的严格良序 `w`{.Agda}，我们需要把它的关系当作一个普通函数。
<!--ja-->
型 `A`{.Agda} 上の狭義整列順序 `w`{.Agda} について、その関係を普通の関数として使いたい。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓc : Level} {A : Type ℓc} (w : SWO♯ A) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`relOf`{.Agda}) The relation of `w`{.Agda} as a function, so that statements about an order can name it without opening the record.
<!--zh-->
**构造** (`relOf`{.Agda}) 把 `w`{.Agda} 的关系当作函数，这样关于序的陈述可以直接提到它，而不必打开记录。
<!--ja-->
**構成** (`relOf`{.Agda}) `w`{.Agda} の関係を関数として取り出す。順序についての主張が、レコードを開かずにそれを名指しできる。
<!--/-->

```agda
  open SWO♯ w using () renaming ( _<∙_ to _<ʷ_ )
  relOf : A → A → Type (ℓ-suc ℓ)
  relOf a b = a <ʷ b
```

</div>
</details>

<!--en-->
Now let `f : B → C`{.Agda} be injective and `w`{.Agda} a strict well-order of `C`{.Agda}. Comparing `u`{.Agda} and `v`{.Agda} in `B`{.Agda} by comparing `f u`{.Agda} and `f v`{.Agda} should again give a strict well-order. Injectivity is needed only to reflect the equality case from `C`{.Agda} back to `B`{.Agda}; no surjectivity is claimed.
<!--zh-->
现在设 `f : B → C`{.Agda} 是单射，`w`{.Agda} 是 `C`{.Agda} 的严格良序。通过比较 `f u`{.Agda} 与 `f v`{.Agda} 来比较 `B`{.Agda} 中的 `u`{.Agda} 与 `v`{.Agda}，应当仍给出严格良序。单射性只用于把相等的情形从 `C`{.Agda} 反映回 `B`{.Agda}；不需要满射。
<!--ja-->
次に `f : B → C`{.Agda} を単射、`w`{.Agda} を `C`{.Agda} の狭義整列順序とする。`B`{.Agda} の `u`{.Agda} と `v`{.Agda} を `f u`{.Agda} と `f v`{.Agda} の比較で比べれば、ふたたび狭義整列順序が得られるはずである。単射性が必要なのは、等しい場合を `C`{.Agda} から `B`{.Agda} へ反映させるためだけであり、全射性は要らない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓb ℓc : Level} (B : Type ℓb) (C : Type ℓc) (w : SWO♯ C)
         (f : B → C) (finj : (u v : B) → f u ≡ f v → u ≡ v) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The laws of `w`{.Agda} are renamed, and the pulled-back relation declares `u`{.Agda} smaller than `v`{.Agda} exactly when `f u`{.Agda} is smaller than `f v`{.Agda}.
<!--zh-->
对 `w`{.Agda} 的定律改名，拉回的关系声明 `u`{.Agda} 小于 `v`{.Agda}，当且仅当 `f u`{.Agda} 小于 `f v`{.Agda}。
<!--ja-->
`w`{.Agda} の法則の名前を付け替える。引き戻した関係は、`f u`{.Agda} が `f v`{.Agda} より小さいときちょうど、`u`{.Agda} が `v`{.Agda} より小さいと宣言する。
<!--/-->

```agda
  open SWO♯ w using () renaming
    ( _<∙_ to _<ᶜ_ ; tri∙ to triᶜ ; irr∙ to irrᶜ ; trans∙ to transᶜ ; wf∙ to wfᶜ )
```

<!--en-->
The pulled-back relation `_<ᵇ_`{.Agda}, and the sheafified accessibility `WB`{.Agda} for it.
<!--zh-->
拉回的关系 `_<ᵇ_`{.Agda}，以及它的层化可及性 `WB`{.Agda}。
<!--ja-->
引き戻した関係 `_<ᵇ_`{.Agda} と、それについての層化された到達可能性 `WB`{.Agda}。
<!--/-->

```agda
  private
    _<ᵇ_ : B → B → Type (ℓ-suc ℓ)
    u <ᵇ v = f u <ᶜ f v

    module WB = Sheafified _<ᵇ_ ℓ
```

<!--en-->
**Lemma** (`pullAcc`{.Agda}) Every element `u`{.Agda} of `B`{.Agda} is accessible. Well-foundedness pulls back because accessibility is carried by the image: a predecessor `v`{.Agda} of `u`{.Agda} has `f v`{.Agda} below `f u`{.Agda}, so the accessibility of `f u`{.Agda} in `C`{.Agda} supplies that of `f v`{.Agda}, and recursion makes `v`{.Agda} accessible. The proof is a sheafified induction on the accessibility of `f u`{.Agda}.
<!--zh-->
**引理** (`pullAcc`{.Agda}) `B`{.Agda} 的每个元素 `u`{.Agda} 都可及。良基性可以拉回，因为可及性由像承载：`u`{.Agda} 的前驱 `v`{.Agda} 满足 `f v`{.Agda} 在 `f u`{.Agda} 之下，所以 `f u`{.Agda} 在 `C`{.Agda} 中的可及性给出 `f v`{.Agda} 的可及性，递归使 `v`{.Agda} 可及。证明是对 `f u`{.Agda} 的可及性做的层化归纳。
<!--ja-->
**補題** (`pullAcc`{.Agda}) `B`{.Agda} のすべての要素 `u`{.Agda} は到達可能である。整礎性は引き戻せる。到達可能性は像が担うからである。`u`{.Agda} の前者 `v`{.Agda} については `f v`{.Agda} が `f u`{.Agda} の下にあり、`C`{.Agda} での `f u`{.Agda} の到達可能性が `f v`{.Agda} のそれを与え、再帰が `v`{.Agda} を到達可能にする。証明は `f u`{.Agda} の到達可能性についての層化された帰納法である。
<!--/-->

```agda
    pullAcc : (u : B) → WB.Acc♯ u
    pullAcc u = Sheafified.induction _<ᶜ_ ℓ wfᶜ Z nZ step (f u) u refl
      where
```

<!--en-->
The motive `Z c`{.Agda} says that every `v`{.Agda} with `f v ≡ c`{.Agda} is accessible. It is stated for a point `c`{.Agda} of `C`{.Agda} and an equation, because the induction runs over `C`{.Agda}.
<!--zh-->
动机 `Z c`{.Agda} 说：满足 `f v ≡ c`{.Agda} 的每个 `v`{.Agda} 都可及。它针对 `C`{.Agda} 的点 `c`{.Agda} 和一个等式来陈述，因为归纳是在 `C`{.Agda} 上进行的。
<!--ja-->
動機 `Z c`{.Agda} は、`f v ≡ c`{.Agda} を満たすすべての `v`{.Agda} が到達可能であることを述べる。帰納法は `C`{.Agda} の上で進むので、`C`{.Agda} の点 `c`{.Agda} と等式について述べてある。
<!--/-->

```agda
      Z : C → hProp _
      Z c = ((v : B) → f v ≡ c → WB.Acc♯ v) , isPropΠ λ _ → isPropΠ λ _ → WB.isPropAcc♯
```

<!--en-->
The motive is null, because `WB.nullAcc♯`{.Agda} glues accessibility pointwise.
<!--zh-->
动机是零化的，因为 `WB.nullAcc♯`{.Agda} 逐点粘合可及性。
<!--ja-->
動機は零化的である。`WB.nullAcc♯`{.Agda} が到達可能性を各点で貼り合わせるからである。
<!--/-->

```agda
      nZ : (c : C) → isNull ℓ (Z c)
      nZ c P d g v e = WB.nullAcc♯ v P d λ p → g p v e
```

<!--en-->
At the induction step, `WB.acc`{.Agda} asks for the accessibility of every predecessor `v'`{.Agda} of `v`{.Agda}. The comparison `v' <ᵇ v`{.Agda} is `f v' <ᶜ f v`{.Agda}; transported along `f v ≡ c`{.Agda} it becomes a comparison with `c`{.Agda}, and the induction hypothesis at `f v'`{.Agda} applies to `v'`{.Agda}.
<!--zh-->
在归纳步骤中，`WB.acc`{.Agda} 要求 `v`{.Agda} 的每个前驱 `v'`{.Agda} 可及。比较 `v' <ᵇ v`{.Agda} 就是 `f v' <ᶜ f v`{.Agda}；沿 `f v ≡ c`{.Agda} 传输后它成为与 `c`{.Agda} 的比较，于是 `f v'`{.Agda} 处的归纳假设可用于 `v'`{.Agda}。
<!--ja-->
帰納段階では、`WB.acc`{.Agda} は `v`{.Agda} のすべての前者 `v'`{.Agda} の到達可能性を求める。比較 `v' <ᵇ v`{.Agda} は `f v' <ᶜ f v`{.Agda} であり、`f v ≡ c`{.Agda} に沿って輸送すると `c`{.Agda} との比較になるので、`f v'`{.Agda} での帰納法の仮定が `v'`{.Agda} に使える。
<!--/-->

```agda
      step : (c : C) → ((c' : C) → c' <ᶜ c → ⟨ Z c' ⟩) → ⟨ Z c ⟩
      step c ih v e = WB.acc λ v' h → ih (f v') (subst (f v' <ᶜ_) e h) v' refl
```

<!--en-->
**Construction** (`pullOrder`{.Agda}) The strict well-order on `B`{.Agda} obtained by viewing its elements through the injection `f`{.Agda}.
<!--zh-->
**构造** (`pullOrder`{.Agda}) 通过单射 `f`{.Agda} 来看 `B`{.Agda} 的元素，得到 `B`{.Agda} 上的严格良序。
<!--ja-->
**構成** (`pullOrder`{.Agda}) 単射 `f`{.Agda} を通して要素を見ることで得られる、`B`{.Agda} 上の狭義整列順序である。
<!--/-->

```agda
  pullOrder : SWO♯ B
```

<!--en-->
The comparison is `_<ᵇ_`{.Agda}. Trichotomy in `C`{.Agda} gives three outcomes for `f u`{.Agda} and `f v`{.Agda}; the strict outcomes are comparisons in `B`{.Agda}, and an equality of images is an equality in `B`{.Agda} by injectivity, which `Tri-map`{.Agda} applies to the middle outcome.
<!--zh-->
比较就是 `_<ᵇ_`{.Agda}。`C`{.Agda} 中的三分律给出 `f u`{.Agda} 与 `f v`{.Agda} 的三种结果；严格的结果就是 `B`{.Agda} 中的比较，像的相等由单射性成为 `B`{.Agda} 中的相等，`Tri-map`{.Agda} 把这一点作用于中间的结果。
<!--ja-->
比較は `_<ᵇ_`{.Agda} である。`C`{.Agda} の三分律が `f u`{.Agda} と `f v`{.Agda} について三つの結果を与える。狭義の結果は `B`{.Agda} での比較であり、像の等しさは単射性により `B`{.Agda} での等しさになる。これを `Tri-map`{.Agda} が中央の結果に適用する。
<!--/-->

```agda
  pullOrder = record
    { _<∙_   = _<ᵇ_
    ; tri∙   = λ u v → map♯ (Tri-map (λ h → h) (finj u v) (λ h → h)) (triᶜ (f u) (f v))
```

<!--en-->
Irreflexivity and transitivity are those of `C`{.Agda} at the images, and well-foundedness is `pullAcc`{.Agda}.
<!--zh-->
非自反性与传递性就是 `C`{.Agda} 在像处的非自反性与传递性，良基性则是 `pullAcc`{.Agda}。
<!--ja-->
非反射性と推移性は `C`{.Agda} の像での非反射性と推移性であり、整礎性は `pullAcc`{.Agda} である。
<!--/-->

```agda
    ; irr∙   = λ u h → irrᶜ (f u) h
    ; trans∙ = λ u v z → transᶜ (f u) (f v) (f z)
    ; wf∙    = pullAcc }
```

</div>
</details>

<!--en-->
**Construction** (`carry`{.Agda}) Every index of the presentation `⟪ A ⟫`{.Agda} denotes a member of `A`{.Agda}, so pairing its image with the certificate `member A m`{.Agda} gives a map `toMem`{.Agda} from the presentation into `Mem A`{.Agda}. The function `carry`{.Agda} pulls an order on the certified members back along it, to the small presentation on which the names compare parameters.
<!--zh-->
**构造** (`carry`{.Agda}) 呈现 `⟪ A ⟫`{.Agda} 的每个索引都指称 `A`{.Agda} 的一个元素，所以把它的像与证明 `member A m`{.Agda} 配成对，就得到从呈现到 `Mem A`{.Agda} 的映射 `toMem`{.Agda}。函数 `carry`{.Agda} 沿它把带证明元素上的序拉回到小呈现上，名字就在这个小呈现上比较参数。
<!--ja-->
**構成** (`carry`{.Agda}) 提示 `⟪ A ⟫`{.Agda} のどの添字も `A`{.Agda} の要素を指すので、その像を証明 `member A m`{.Agda} と対にすると、提示から `Mem A`{.Agda} への写像 `toMem`{.Agda} が得られる。関数 `carry`{.Agda} は、証明つきの要素の上の順序をこの写像に沿って、名前がパラメータを比較する小さな提示へ引き戻す。
<!--/-->

```agda
carry : (A : S) → SWO♯ (Mem A) → SWO♯ ⟪ A ⟫
carry A w = pullOrder ⟪ A ⟫ (Mem A) w toMem inj
  where
```

<!--en-->
The map from presentation indices to certified members.
<!--zh-->
从呈现的索引到带证明元素的映射。
<!--ja-->
提示の添字から証明つきの要素への写像である。
<!--/-->

```agda
  toMem : ⟪ A ⟫ → Mem A
  toMem m = ⟪ A ⟫↪ m , member A m
```

<!--en-->
The map is injective. Equal certified members have equal underlying sets, and the embedding `⟪ A ⟫↪`{.Agda} is injective (`↪-inj`{.Agda}), so the indices are equal.
<!--zh-->
这个映射是单射。相等的带证明元素有相等的[底层]{.gloss}集合，而嵌入 `⟪ A ⟫↪`{.Agda} 是单射 (`↪-inj`{.Agda})，所以索引相等。
<!--ja-->
この写像は単射である。等しい証明つきの要素は基礎となる集合が等しく、埋め込み `⟪ A ⟫↪`{.Agda} は単射 (`↪-inj`{.Agda}) なので、添字も等しい。
<!--/-->

```agda
  inj : (u v : ⟪ A ⟫) → toMem u ≡ toMem v → u ≡ v
  inj u v q = ↪-inj {v = A} (cong (λ p → p .fst) q)
```

<!--en-->
**Definition** (`New`{.Agda}) For a stage index `δ`{.Agda}, `New δ`{.Agda} is the type of members of `Lset (sucV δ)`{.Agda}, each with its certificate. The name is a convenience: members of `Lset (sucV δ)`{.Agda} need not be born exactly at `δ`{.Agda}, since older members persist into later stages.
<!--zh-->
**定义** (`New`{.Agda}) 对层索引 `δ`{.Agda}，`New δ`{.Agda} 是 `Lset (sucV δ)`{.Agda} 的元素所成的类型，每个元素带着它的证明。这个名字只是方便：`Lset (sucV δ)`{.Agda} 的元素未必恰好诞生于 `δ`{.Agda}，较老的元素会延续到后面的[层]{.term-ref #stage}。
<!--ja-->
**定義** (`New`{.Agda}) 段階の添字 `δ`{.Agda} について、`New δ`{.Agda} は `Lset (sucV δ)`{.Agda} の要素の型であり、各要素は証明をともなう。この名前は便宜的なものである。`Lset (sucV δ)`{.Agda} の要素が `δ`{.Agda} でちょうど誕生したとは限らず、古い要素は後の段階にも残るからである。
<!--/-->

```agda
New : S → Type (ℓ-suc ℓ)
New δ = Mem (Lset (sucV δ))
```

<!--en-->
## The order on the new members of a stage

Fix an ordinal `δ`{.Agda} and a strict well-order `w`{.Agda} of the presentation `⟪ Lset δ ⟫`{.Agda}. The members of `Lset (sucV δ)`{.Agda} are the subsets of `Lset δ`{.Agda} definable with parameters, and the preceding chapter gives them names, relative to `w`{.Agda}, together with a strict well-order of the names. A subset may have many names, but among the names that denote it there is a least one. We compare two members by comparing their least names. Since the order must take values in null propositions, the relation says that merely there are least names of the two members, and the first is below the second. The result is the order data `stepAt`{.Agda}.
<!--zh-->
## 一个[层]{.term-ref #stage}上新元素的序

固定序数 `δ`{.Agda} 和呈现 `⟪ Lset δ ⟫`{.Agda} 上的严格良序 `w`{.Agda}。`Lset (sucV δ)`{.Agda} 的元素是 `Lset δ`{.Agda} 的带参数可定义子集，上一章相对于 `w`{.Agda} 给它们命名，并给出名字上的严格良序。一个子集可以有许多名字，但指称它的名字之中有一个最小的。我们通过比较最小名字来比较两个元素。由于序必须取值于零化命题，这个关系说的是：仅仅存在这两个元素的最小名字，且前者在后者之下。结果是次序数据 `stepAt`{.Agda}。
<!--ja-->
## 段階の新しい要素の上の順序

順序数 `δ`{.Agda} と、提示 `⟪ Lset δ ⟫`{.Agda} 上の狭義整列順序 `w`{.Agda} を固定する。`Lset (sucV δ)`{.Agda} の要素は、パラメータ付きで定義可能な `Lset δ`{.Agda} の部分集合であり、前の章が `w`{.Agda} に相対的にそれらに名前を与え、名前の上の狭義整列順序も与える。部分集合には多くの名前があってもよいが、それを指す名前の中には最小のものがある。二つの要素は、最小の名前を比較することで比較する。順序は零化命題に値をとらなければならないので、この関係は、二つの要素の最小の名前が単に存在し、一つ目の要素の名前が二つ目の要素の名前の下にあることを述べる。結果は順序のデータ `stepAt`{.Agda} である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (δ : S) (w : SWO♯ ⟪ Lset δ ⟫) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The names over `Lset δ`{.Agda} and their order come from `Naming`{.Agda}, applied to the stage and to `w`{.Agda}.
<!--zh-->
`Lset δ`{.Agda} 之上的名字及其序来自 `Naming`{.Agda}，作用于这个[层]{.term-ref #stage}和 `w`{.Agda}。
<!--ja-->
`Lset δ`{.Agda} の上の名前とその順序は、この段階と `w`{.Agda} に `Naming`{.Agda} を適用して得られる。
<!--/-->

```agda
  private module NM = Naming (Lset δ) w
```

<!--en-->
**Construction** (`denotesAt`{.Agda}) A name denotes a set `x`{.Agda} when its denotation equals `x`{.Agda}; as a family of null propositions this is the predicate whose least element the search of the preceding chapter finds.
<!--zh-->
**构造** (`denotesAt`{.Agda}) 名字指称集合 `x`{.Agda}，当且仅当它的指称等于 `x`{.Agda}；作为零化命题的族，这就是上一章的搜索要求最小元的那个谓词。
<!--ja-->
**構成** (`denotesAt`{.Agda}) 名前が集合 `x`{.Agda} を指すとは、その指すものが `x`{.Agda} に等しいことである。零化命題の族として、これは前の章の探索が最小要素を求める述語である。
<!--/-->

```agda
  denotesAt : S → NM.Name → Ω♯⁺ ℓ
  denotesAt x = NM.Denotes x
```

<!--en-->
**Definition** (`IsLeastName`{.Agda}) `IsLeastName t x`{.Agda} says two things: `t`{.Agda} denotes `x`{.Agda}, and no name that denotes `x`{.Agda} is strictly below `t`{.Agda}. Only names denoting `x`{.Agda} matter; names of other sets play no role.
<!--zh-->
**定义** (`IsLeastName`{.Agda}) `IsLeastName t x`{.Agda} 说了两件事：`t`{.Agda} 指称 `x`{.Agda}，并且指称 `x`{.Agda} 的名字中没有一个严格地在 `t`{.Agda} 之下。只有指称 `x`{.Agda} 的名字起作用，指称其他集合的名字不起作用。
<!--ja-->
**定義** (`IsLeastName`{.Agda}) `IsLeastName t x`{.Agda} は二つのことを述べる。`t`{.Agda} が `x`{.Agda} を指すこと、そして `x`{.Agda} を指す名前のうち `t`{.Agda} より真に小さいものがないことである。意味をもつのは `x`{.Agda} を指す名前だけで、他の集合の名前は関係しない。
<!--/-->

```agda
  IsLeastName : NM.Name → S → Type (ℓ-suc ℓ)
  IsLeastName t x = IsLeast NM.nameOrder (denotesAt x) t
```

<!--en-->
**Construction** (`leastNameOf`{.Agda}) Every member `a`{.Agda} of `New δ`{.Agda} merely has a least name. By `Lset-suc`{.Agda}, membership in `Lset (sucV δ)`{.Agda} is membership in the definable power set of `Lset δ`{.Agda}; `NM.names-complete`{.Agda} then gives merely a name that denotes the set, and `NM.leastName`{.Agda} gives merely a least one. No name has been chosen.
<!--zh-->
**构造** (`leastNameOf`{.Agda}) `New δ`{.Agda} 的每个元素 `a`{.Agda} 仅仅有一个最小名字。由 `Lset-suc`{.Agda}，属于 `Lset (sucV δ)`{.Agda} 就是属于 `Lset δ`{.Agda} 的可定义幂集；`NM.names-complete`{.Agda} 于是给出仅仅存在一个指称该集合的名字，`NM.leastName`{.Agda} 给出仅仅存在一个最小名字。没有选取任何名字。
<!--ja-->
**構成** (`leastNameOf`{.Agda}) `New δ`{.Agda} のどの要素 `a`{.Agda} も、単に最小の名前をもつ。`Lset-suc`{.Agda} により、`Lset (sucV δ)`{.Agda} への帰属は `Lset δ`{.Agda} の定義可能冪集合への帰属であり、`NM.names-complete`{.Agda} がその集合を指す名前が単に存在することを、`NM.leastName`{.Agda} が最小の名前が単に存在することを与える。名前は何も選ばれていない。
<!--/-->

```agda
  leastNameOf : (a : New δ) → ∥ Σ[ t ∶ NM.Name ] IsLeastName t (a .fst) ∥♯[ ℓ ]
  leastNameOf a = NM.leastName (a .fst)
    (NM.names-complete (a .fst) (subst (a .fst ∈ᵗ_) (Lset-suc δ) (a .snd)))
```

<!--en-->
**Lemma** (`uniq`{.Agda}) The least name of a set is unique, in a form that can be used under any null goal `G`{.Agda} in `Ω♯⁺ ℓ`{.Agda}: if `t`{.Agda} and `t'`{.Agda} are least names of `x`{.Agda}, it suffices to prove `G`{.Agda} assuming `t ≡ t'`{.Agda}. The trichotomy of names is a sheaf existential, and `G`{.Agda} is null, so `recΩ`{.Agda} eliminates it into the helper `decide`{.Agda}.
<!--zh-->
**引理** (`uniq`{.Agda}) 集合的最小名字是唯一的，其形式可用于 `Ω♯⁺ ℓ`{.Agda} 中的任何零化目标 `G`{.Agda}：若 `t`{.Agda} 与 `t'`{.Agda} 是 `x`{.Agda} 的最小名字，则只需在假设 `t ≡ t'`{.Agda} 之下证明 `G`{.Agda}。名字的三分律是层化存在量化，而 `G`{.Agda} 是零化的，所以 `recΩ`{.Agda} 把它消去到辅助函数 `decide`{.Agda} 中。
<!--ja-->
**補題** (`uniq`{.Agda}) 集合の最小の名前は一意であり、その形は `Ω♯⁺ ℓ`{.Agda} の任意の零化的な目標 `G`{.Agda} の下で使える。`t`{.Agda} と `t'`{.Agda} が `x`{.Agda} の最小の名前なら、`t ≡ t'`{.Agda} を仮定して `G`{.Agda} を証明すれば足りる。名前の三分律は層化存在量化であり、`G`{.Agda} は零化的なので、`recΩ`{.Agda} がそれを補助関数 `decide`{.Agda} へ除去する。
<!--/-->

```agda
  private
    uniq : (G : Ω♯⁺ ℓ) (x : S) (t t' : NM.Name)
         → IsLeastName t x → IsLeastName t' x → (t ≡ t' → ⟨ G ⟩♯) → ⟨ G ⟩♯
    uniq G x t t' h h' k = recΩ G decide (NM.≺ₙ-tri t t')
      where
```

<!--en-->
**Proof** If `t`{.Agda} is below `t'`{.Agda}, then `t'`{.Agda} is not least, because `t`{.Agda} also denotes `x`{.Agda}; symmetrically if `t'`{.Agda} is below `t`{.Agda}. In both cases the contradiction concludes the goal. If `t ≡ t'`{.Agda}, the assumed implication applies. Thus the least name is unique, while the set may still have many other names.
<!--zh-->
**证明** 若 `t`{.Agda} 在 `t'`{.Agda} 之下，则 `t'`{.Agda} 不是最小的，因为 `t`{.Agda} 也指称 `x`{.Agda}；`t'`{.Agda} 在 `t`{.Agda} 之下时对称。两种情形里，矛盾都得出目标。若 `t ≡ t'`{.Agda}，就用假设的蕴涵。于是最小名字是唯一的，尽管这个集合仍可有许多别的名字。
<!--ja-->
**証明** `t`{.Agda} が `t'`{.Agda} の下にあるなら、`t`{.Agda} も `x`{.Agda} を指すので `t'`{.Agda} は最小ではない。`t'`{.Agda} が `t`{.Agda} の下にあるときも対称である。どちらの場合も矛盾から目標が従う。`t ≡ t'`{.Agda} なら仮定した含意が使える。こうして最小の名前は一意であるが、その集合は他に多くの名前をもちうる。
<!--/-->

```agda
      decide : Tri (t NM.≺ₙ t') (t ≡ t') (t' NM.≺ₙ t) → ⟨ G ⟩♯
      decide (lt l) = ⊥₀-rec (h' .snd t (h .fst) l)
      decide (eq e) = k e
      decide (gt g) = ⊥₀-rec (h .snd t' (h' .fst) g)
```

<!--en-->
**Definition** (`ByName`{.Agda}) For two members `a`{.Agda} and `b`{.Agda}, a witness that `a`{.Agda} is below `b`{.Agda} by their names consists of a least name `t₁`{.Agda} of `a`{.Agda}, a least name `t₂`{.Agda} of `b`{.Agda}, and a proof that `t₁`{.Agda} is below `t₂`{.Agda} in the order of names.
<!--zh-->
**定义** (`ByName`{.Agda}) 对两个元素 `a`{.Agda} 与 `b`{.Agda}，「按名字 `a`{.Agda} 在 `b`{.Agda} 之下」的见证由三部分构成：`a`{.Agda} 的一个最小名字 `t₁`{.Agda}，`b`{.Agda} 的一个最小名字 `t₂`{.Agda}，以及 `t₁`{.Agda} 在名字的序中位于 `t₂`{.Agda} 之下的证明。
<!--ja-->
**定義** (`ByName`{.Agda}) 二つの要素 `a`{.Agda} と `b`{.Agda} について、名前による `a`{.Agda} が `b`{.Agda} の下にあることの証人は、`a`{.Agda} の最小の名前 `t₁`{.Agda}、`b`{.Agda} の最小の名前 `t₂`{.Agda}、名前の順序で `t₁`{.Agda} が `t₂`{.Agda} の下にあることの証明からなる。
<!--/-->

```agda
    ByName : New δ → New δ → Type (ℓ-suc ℓ)
    ByName a b = Σ[ t₁ ∶ NM.Name ] Σ[ t₂ ∶ NM.Name ]
                   (IsLeastName t₁ (a .fst) × IsLeastName t₂ (b .fst) × (t₁ NM.≺ₙ t₂))
```

<!--en-->
**Construction** (`R`{.Agda}) The relation is the sheaf existential of `ByName a b`{.Agda}, a null proposition by `null∥∥♯`{.Agda}. The relation holds only merely, because the least names themselves were only merely found.
<!--zh-->
**构造** (`R`{.Agda}) 关系是 `ByName a b`{.Agda} 的层化存在量化，由 `null∥∥♯`{.Agda} 它是零化命题。这个关系只是仅仅成立，因为最小名字本身也只是仅仅找到的。
<!--ja-->
**構成** (`R`{.Agda}) 関係は `ByName a b`{.Agda} の層化存在量化であり、`null∥∥♯`{.Agda} により零化命題である。最小の名前自体が単に見つかるだけなので、この関係も単に成り立つだけである。
<!--/-->

```agda
    R : New δ → New δ → Ω♯⁺ ℓ
    R a b = ∥ ByName a b ∥♯ₚ[ ℓ ] , null∥∥♯ _
```

<!--en-->
**Lemma** (`sameNew`{.Agda}) If two members have the same least name, they are equal. The underlying sets are the denotation of that name, so they agree, and the certificates are propositions. Thus assigning to a member its least name is injective, although a set can have many names.
<!--zh-->
**引理** (`sameNew`{.Agda}) 若两个元素有相同的最小名字，则二者相等。它们的[底层]{.gloss}集合都是该名字的指称，因而一致，而证明是命题。于是给元素指派它的最小名字是单射，尽管一个集合可以有许多名字。
<!--ja-->
**補題** (`sameNew`{.Agda}) 二つの要素が同じ最小の名前をもつなら、両者は等しい。基礎となる集合はどちらもその名前の指すものなので一致し、証明は命題である。したがって要素に最小の名前を割り当てる対応は単射であるが、一つの集合は多くの名前をもちうる。
<!--/-->

```agda
    sameNew : (a b : New δ) (t₁ t₂ : NM.Name) → IsLeastName t₁ (a .fst) → IsLeastName t₂ (b .fst)
            → t₁ ≡ t₂ → a ≡ b
    sameNew a b t₁ t₂ h₁ h₂ e = Σ≡Prop (λ x → (x ∈ Lset (sucV δ)) .fst .snd)
      (sym (h₁ .fst) ∙ cong NM.denote e ∙ h₂ .fst)
```

<!--en-->
**Lemma** (`tri`{.Agda}) The relation is trichotomous. For members `a`{.Agda} and `b`{.Agda}, we obtain their least names `s`{.Agda} and `u`{.Agda}, merely, with two applications of `bind♯`{.Agda}, and then the trichotomy of the names of `s`{.Agda} and `u`{.Agda}, which is again a sheaf existential. The helper `pick`{.Agda} converts its verdict into a verdict on the members.
<!--zh-->
**引理** (`tri`{.Agda}) 这个关系满足三分律。对元素 `a`{.Agda} 与 `b`{.Agda}，先用两次 `bind♯`{.Agda} 仅仅得到它们的最小名字 `s`{.Agda} 与 `u`{.Agda}，再取 `s`{.Agda} 与 `u`{.Agda} 的名字的三分律，它仍是层化存在量化。辅助函数 `pick`{.Agda} 把它的判决变成元素上的判决。
<!--ja-->
**補題** (`tri`{.Agda}) この関係は三分律をもつ。要素 `a`{.Agda} と `b`{.Agda} について、`bind♯`{.Agda} を二度用いて、それらの最小の名前 `s`{.Agda} と `u`{.Agda} を単に得て、次に `s`{.Agda} と `u`{.Agda} の名前の三分律を用いる。これもまた層化存在量化である。補助関数 `pick`{.Agda} がその判定を要素についての判定に変える。
<!--/-->

```agda
    tri : (a b : New δ) → ∥ Tri ⟨ R a b ⟩♯ (a ≡ b) ⟨ R b a ⟩♯ ∥♯[ ℓ ]
    tri a b = bind♯ (leastNameOf a) λ s → bind♯ (leastNameOf b) λ u →
      map♯ (pick s u) (NM.≺ₙ-tri (s .fst) (u .fst))
      where
```

<!--en-->
The helper receives the least names and a verdict on them, and returns a verdict on the members.
<!--zh-->
辅助函数接收两个最小名字和关于它们的判决，返回关于元素的判决。
<!--ja-->
補助関数は、二つの最小の名前とそれらについての判定を受け取り、要素についての判定を返す。
<!--/-->

```agda
      pick : (s : Σ[ t ∶ NM.Name ] IsLeastName t (a .fst)) (u : Σ[ t ∶ NM.Name ] IsLeastName t (b .fst))
           → Tri (s .fst NM.≺ₙ u .fst) (s .fst ≡ u .fst) (u .fst NM.≺ₙ s .fst)
           → Tri ⟨ R a b ⟩♯ (a ≡ b) ⟨ R b a ⟩♯
```

<!--en-->
If the first name is below the second, the pair of least names is a witness for `R a b`{.Agda}. If they are equal, `sameNew`{.Agda} gives `a ≡ b`{.Agda}. If the second is below the first, the witness is for `R b a`{.Agda}.
<!--zh-->
若第一个名字在第二个之下，这对最小名字就是 `R a b`{.Agda} 的见证。若二者相等，`sameNew`{.Agda} 给出 `a ≡ b`{.Agda}。若第二个在第一个之下，见证属于 `R b a`{.Agda}。
<!--ja-->
第一の名前が第二の名前の下にあれば、この最小の名前の対が `R a b`{.Agda} の証人になる。両者が等しければ、`sameNew`{.Agda} が `a ≡ b`{.Agda} を与える。第二の名前が第一の名前の下にあれば、証人は `R b a`{.Agda} のものである。
<!--/-->

```agda
      pick s u (lt l) = lt ∣ s .fst , u .fst , s .snd , u .snd , l ∣♯
      pick s u (eq e) = eq (sameNew a b (s .fst) (u .fst) (s .snd) (u .snd) e)
      pick s u (gt g) = gt ∣ u .fst , s .fst , u .snd , s .snd , g ∣♯
```

<!--en-->
**Lemma** (`irr`{.Agda}) No member is below itself.
<!--zh-->
**引理** (`irr`{.Agda}) 没有元素在自身之下。
<!--ja-->
**補題** (`irr`{.Agda}) どの要素も自分自身の下にはない。
<!--/-->

```agda
    irr : (a : New δ) → ⟨ R a a ⟩♯ → ⊥₀
```

<!--en-->
**Proof** The hypothesis `R a a`{.Agda} is a sheaf existential, and `absurd♯`{.Agda} refutes it once every witness is refuted: two least names of `a`{.Agda} with the first below the second. By `uniq`{.Agda}, used at the null falsity `⊥̃`{.Agda} of `Connectives`{.Agda}, they are equal, and then the first would be below itself, against the irreflexivity of the order of names.
<!--zh-->
**证明** 假设 `R a a`{.Agda} 是层化存在量化，只要反驳每个见证，`absurd♯`{.Agda} 就反驳了它；见证是 `a`{.Agda} 的两个最小名字，且第一个在第二个之下。把 `uniq`{.Agda} 用于 `Connectives`{.Agda} 的零化的假 `⊥̃`{.Agda}，可知二者相等，这时第一个就在自身之下，与名字的序的非自反性矛盾。
<!--ja-->
**証明** 仮定 `R a a`{.Agda} は層化存在量化であり、すべての証人を反駁すれば `absurd♯`{.Agda} がそれを反駁する。証人は `a`{.Agda} の二つの最小の名前で、第一が第二の下にあるものである。`Connectives`{.Agda} の零化的な偽 `⊥̃`{.Agda} で `uniq`{.Agda} を使うとそれらは等しく、すると第一の名前が自分自身の下にあることになり、名前の順序の非反射性に反する。
<!--/-->

```agda
    irr a h = absurd♯
      (λ t → uniq ⊥̃ (a .fst) (t .fst) (t .snd .fst) (t .snd .snd .fst) (t .snd .snd .snd .fst)
               (λ e → lift (NM.≺ₙ-irr (t .fst) (subst (t .fst NM.≺ₙ_) (sym e) (t .snd .snd .snd .snd)))) .lower)
      h
      where open Connectives {ℓ} {ℓ-suc ℓ} using ( ⊥̃ )
```

<!--en-->
**Lemma** (`trans`{.Agda}) The relation is transitive. Given `R a b`{.Agda} and `R b c`{.Agda}, `rec♯`{.Agda} unpacks both witnesses, and the helper `join`{.Agda} combines them.
<!--zh-->
**引理** (`trans`{.Agda}) 这个关系是传递的。给定 `R a b`{.Agda} 与 `R b c`{.Agda}，`rec♯`{.Agda} 打开两个见证，辅助函数 `join`{.Agda} 把它们合起来。
<!--ja-->
**補題** (`trans`{.Agda}) この関係は推移的である。`R a b`{.Agda} と `R b c`{.Agda} が与えられたとき、`rec♯`{.Agda} が二つの証人を開き、補助関数 `join`{.Agda} がそれらを結びつける。
<!--/-->

```agda
    trans : (a b c : New δ) → ⟨ R a b ⟩♯ → ⟨ R b c ⟩♯ → ⟨ R a c ⟩♯
    trans a b c h k = rec♯ (R a c .fst) (R a c .snd) (λ s → rec♯ (R a c .fst) (R a c .snd) (join s) k) h
      where
```

<!--en-->
The two witnesses carry two least names `t₂`{.Agda} and `t₂'`{.Agda} of the middle member `b`{.Agda}. By `uniq`{.Agda} they are equal, so `l'`{.Agda} can be transported to start at `t₂`{.Agda}, and the transitivity `NM.≺ₙ-trans`{.Agda} of names composes `t₁ ≺ₙ t₂`{.Agda} with `t₂ ≺ₙ t₃`{.Agda}.
<!--zh-->
两个见证带有中间元素 `b`{.Agda} 的两个最小名字 `t₂`{.Agda} 与 `t₂'`{.Agda}。由 `uniq`{.Agda} 二者相等，所以 `l'`{.Agda} 可以被传输为从 `t₂`{.Agda} 出发，名字的传递性 `NM.≺ₙ-trans`{.Agda} 再把 `t₁ ≺ₙ t₂`{.Agda} 与 `t₂ ≺ₙ t₃`{.Agda} 复合。
<!--ja-->
二つの証人は、中間の要素 `b`{.Agda} の二つの最小の名前 `t₂`{.Agda} と `t₂'`{.Agda} を運ぶ。`uniq`{.Agda} によりそれらは等しいので、`l'`{.Agda} を `t₂`{.Agda} から始まるように輸送でき、名前の推移性 `NM.≺ₙ-trans`{.Agda} が `t₁ ≺ₙ t₂`{.Agda} と `t₂ ≺ₙ t₃`{.Agda} を合成する。
<!--/-->

```agda
      join : ByName a b → ByName b c → ⟨ R a c ⟩♯
      join (t₁ , t₂ , h₁ , h₂ , l) (t₂' , t₃ , h₂' , h₃ , l') =
        uniq (R a c) (b .fst) t₂ t₂' h₂ h₂'
          λ e → ∣ t₁ , t₃ , h₁ , h₃ , NM.≺ₙ-trans t₁ t₂ t₃ l (subst (NM._≺ₙ t₃) (sym e) l') ∣♯
```

<!--en-->
The sheafified accessibility predicate of `R`{.Agda}, for the proof of well-foundedness.
<!--zh-->
`R`{.Agda} 的层化可及性谓词，用于良基性的证明。
<!--ja-->
整礎性の証明のための、`R`{.Agda} の層化された到達可能性述語である。
<!--/-->

```agda
    module WR = Sheafified (λ a b → ⟨ R a b ⟩♯) ℓ
```

<!--en-->
**Lemma** (`wf`{.Agda}) The relation is well-founded. Every member merely has a least name `s`{.Agda}, and accessibility is a null proposition, so `rec♯`{.Agda} yields `s`{.Agda}. We then induct on the accessibility of `s`{.Agda} in the order of names, using the well-foundedness `NM.≺ₙ-wf`{.Agda} of names.
<!--zh-->
**引理** (`wf`{.Agda}) 这个关系是良基的。每个元素仅仅有一个最小名字 `s`{.Agda}，而可及性是零化命题，所以 `rec♯`{.Agda} 给出 `s`{.Agda}。然后对 `s`{.Agda} 在名字的序中的可及性做归纳，用的是名字的良基性 `NM.≺ₙ-wf`{.Agda}。
<!--ja-->
**補題** (`wf`{.Agda}) この関係は整礎である。どの要素も単に最小の名前 `s`{.Agda} をもち、到達可能性は零化命題なので、`rec♯`{.Agda} が `s`{.Agda} を与える。次に、名前の整礎性 `NM.≺ₙ-wf`{.Agda} を用いて、名前の順序での `s`{.Agda} の到達可能性についての帰納法を行う。
<!--/-->

```agda
    wf : WR.WellFounded♯
    wf a = rec♯ (WR.Acc♯ a , WR.isPropAcc♯) (WR.nullAcc♯ a)
      (λ s → Sheafified.induction NM._≺ₙ_ ℓ NM.≺ₙ-wf Z nZ step (s .fst) a (s .snd)) (leastNameOf a)
      where
```

<!--en-->
The motive `Z t`{.Agda} says that every member whose least name is `t`{.Agda} is accessible.
<!--zh-->
动机 `Z t`{.Agda} 说：最小名字为 `t`{.Agda} 的每个元素都可及。
<!--ja-->
動機 `Z t`{.Agda} は、最小の名前が `t`{.Agda} であるすべての要素が到達可能であることを述べる。
<!--/-->

```agda
      Z : NM.Name → hProp (ℓ-suc ℓ)
      Z t = ((c : New δ) → IsLeastName t (c .fst) → WR.Acc♯ c)
          , isPropΠ λ _ → isPropΠ λ _ → WR.isPropAcc♯
```

<!--en-->
The motive is null, by `WR.nullAcc♯`{.Agda} applied pointwise.
<!--zh-->
动机是零化的，逐点应用 `WR.nullAcc♯`{.Agda} 即得。
<!--ja-->
動機は零化的であり、`WR.nullAcc♯`{.Agda} を各点に適用して得られる。
<!--/-->

```agda
      nZ : (t : NM.Name) → isNull ℓ (Z t)
      nZ t P d f c h = WR.nullAcc♯ c P d λ p → f p c h
```

<!--en-->
At the induction step, let `c`{.Agda} have least name `t`{.Agda}. Accessibility of `c`{.Agda} asks for the accessibility of every `b`{.Agda} with `R b c`{.Agda}. This relation holds merely by a witness `u`{.Agda}, and the goal is null, so `rec♯`{.Agda} unpacks `u`{.Agda}. The second least name in `u`{.Agda} and `t`{.Agda} are both least names of `c`{.Agda}, so `uniq`{.Agda} identifies them. Then the first least name of `u`{.Agda}, a least name of `b`{.Agda}, is below `t`{.Agda}, and the induction hypothesis makes `b`{.Agda} accessible.
<!--zh-->
在归纳步骤中，设 `c`{.Agda} 的最小名字为 `t`{.Agda}。`c`{.Agda} 的可及性要求每个满足 `R b c`{.Agda} 的 `b`{.Agda} 都可及。这个关系仅仅由一个见证 `u`{.Agda} 成立，而目标是零化的，所以 `rec♯`{.Agda} 打开 `u`{.Agda}。`u`{.Agda} 中的第二个最小名字与 `t`{.Agda} 都是 `c`{.Agda} 的最小名字，所以 `uniq`{.Agda} 把它们等同起来。于是 `u`{.Agda} 中的第一个最小名字，作为 `b`{.Agda} 的最小名字，在 `t`{.Agda} 之下，归纳假设使 `b`{.Agda} 可及。
<!--ja-->
帰納段階では、`c`{.Agda} の最小の名前を `t`{.Agda} とする。`c`{.Agda} の到達可能性は、`R b c`{.Agda} を満たすすべての `b`{.Agda} の到達可能性を求める。この関係は証人 `u`{.Agda} によって単に成り立ち、目標は零化的なので、`rec♯`{.Agda} が `u`{.Agda} を開く。`u`{.Agda} の中の第二の最小の名前と `t`{.Agda} はどちらも `c`{.Agda} の最小の名前なので、`uniq`{.Agda} がそれらを同一視する。すると `u`{.Agda} の中の第一の最小の名前は `b`{.Agda} の最小の名前であって `t`{.Agda} の下にあり、帰納法の仮定が `b`{.Agda} を到達可能にする。
<!--/-->

```agda
      step : (t : NM.Name) → ((t' : NM.Name) → t' NM.≺ₙ t → ⟨ Z t' ⟩) → ⟨ Z t ⟩
      step t ih c hc = WR.acc λ b r → rec♯ (WR.Acc♯ b , WR.isPropAcc♯) (WR.nullAcc♯ b)
        (λ u → uniq ((WR.Acc♯ b , WR.isPropAcc♯) , WR.nullAcc♯ b) (c .fst) (u .snd .fst) t (u .snd .snd .snd .fst) hc
                 λ e → ih (u .fst) (subst (u .fst NM.≺ₙ_) e (u .snd .snd .snd .snd)) b (u .snd .snd .fst))
        r
```

<!--en-->
**Definition** (`stepAt`{.Agda}) The order data of the new members of `Lset (sucV δ)`{.Agda}: the relation `R`{.Agda} with the four laws `tri`{.Agda}, `irr`{.Agda}, `trans`{.Agda} and `wf`{.Agda}. It has the same least-name form at every `δ`{.Agda}. The definition is sealed with `opaque`{.Agda}, so later arguments see it through the two lemmas below and not through the search that produced the names.
<!--zh-->
**定义** (`stepAt`{.Agda}) `Lset (sucV δ)`{.Agda} 的新元素的次序数据：关系 `R`{.Agda} 加上四条定律 `tri`{.Agda}、`irr`{.Agda}、`trans`{.Agda} 与 `wf`{.Agda}。它在每个 `δ`{.Agda} 处都是同一种按最小名字比较的形式。定义用 `opaque`{.Agda} 封装，使得后面的论证通过下面两个引理来使用它，而不通过产生名字的那个搜索。
<!--ja-->
**定義** (`stepAt`{.Agda}) `Lset (sucV δ)`{.Agda} の新しい要素の順序のデータであり、関係 `R`{.Agda} と四つの法則 `tri`{.Agda}、`irr`{.Agda}、`trans`{.Agda}、`wf`{.Agda} からなる。これはどの `δ`{.Agda} でも同じ、最小の名前による比較の形をしている。定義は `opaque`{.Agda} で封じてあり、後の議論は、名前を生み出した探索ではなく、以下の二つの補題を通してこれを使う。
<!--/-->

```agda
  opaque
    stepAt : OrderData (New δ)
    stepAt = R , (tri , irr , trans , wf)
```

<!--en-->
**Lemma** (`stepAt-fill`{.Agda}) If `t₁`{.Agda} and `t₂`{.Agda} are least names of `a`{.Agda} and `b`{.Agda} and `t₁`{.Agda} is below `t₂`{.Agda}, then `a`{.Agda} is below `b`{.Agda} in `stepAt`{.Agda}. The witness is the quadruple of the two names and the two proofs of leastness, packed by `∣_∣♯`{.Agda}.
<!--zh-->
**引理** (`stepAt-fill`{.Agda}) 若 `t₁`{.Agda} 与 `t₂`{.Agda} 分别是 `a`{.Agda} 与 `b`{.Agda} 的最小名字，且 `t₁`{.Agda} 在 `t₂`{.Agda} 之下，则在 `stepAt`{.Agda} 中 `a`{.Agda} 在 `b`{.Agda} 之下。见证是两个名字与两个最小性证明所成的组，由 `∣_∣♯`{.Agda} 封装。
<!--ja-->
**補題** (`stepAt-fill`{.Agda}) `t₁`{.Agda} と `t₂`{.Agda} がそれぞれ `a`{.Agda} と `b`{.Agda} の最小の名前で、`t₁`{.Agda} が `t₂`{.Agda} の下にあるなら、`stepAt`{.Agda} で `a`{.Agda} は `b`{.Agda} の下にある。証人は、二つの名前と二つの最小性の証明の組であり、`∣_∣♯`{.Agda} で包む。
<!--/-->

```agda
  opaque
    unfolding stepAt
    stepAt-fill : (a b : New δ) (t₁ t₂ : NM.Name)
                → IsLeastName t₁ (a .fst) → IsLeastName t₂ (b .fst)
                → t₁ NM.≺ₙ t₂ → ⟨ stepAt .fst a b ⟩♯
```

<!--en-->
The witness is a sheaf existential of the quadruple.
<!--zh-->
见证是这个组的层化存在量化。
<!--ja-->
証人はこの組の層化存在量化である。
<!--/-->

```agda
    stepAt-fill a b t₁ t₂ h₁ h₂ l = ∣ t₁ , t₂ , h₁ , h₂ , l ∣♯
```

<!--en-->
**Lemma** (`stepAt-read`{.Agda}) Conversely, if `a`{.Agda} is below `b`{.Agda} in `stepAt`{.Agda} and `t₁`{.Agda} and `t₂`{.Agda} are any least names of `a`{.Agda} and `b`{.Agda}, then merely `t₁`{.Agda} is below `t₂`{.Agda}. The conclusion is again a sheaf existential, so the hypothesis can be opened.
<!--zh-->
**引理** (`stepAt-read`{.Agda}) 反过来，若在 `stepAt`{.Agda} 中 `a`{.Agda} 在 `b`{.Agda} 之下，且 `t₁`{.Agda} 与 `t₂`{.Agda} 是 `a`{.Agda} 与 `b`{.Agda} 的任意最小名字，则仅仅有 `t₁`{.Agda} 在 `t₂`{.Agda} 之下。结论仍是层化存在量化，所以假设可以被打开。
<!--ja-->
**補題** (`stepAt-read`{.Agda}) 逆に、`stepAt`{.Agda} で `a`{.Agda} が `b`{.Agda} の下にあり、`t₁`{.Agda} と `t₂`{.Agda} が `a`{.Agda} と `b`{.Agda} の任意の最小の名前なら、単に `t₁`{.Agda} は `t₂`{.Agda} の下にある。結論はやはり層化存在量化なので、仮定を開くことができる。
<!--/-->

```agda
    stepAt-read : (a b : New δ) (t₁ t₂ : NM.Name)
                → IsLeastName t₁ (a .fst) → IsLeastName t₂ (b .fst)
                → ⟨ stepAt .fst a b ⟩♯ → ∥ t₁ NM.≺ₙ t₂ ∥♯[ ℓ ]
```

<!--en-->
**Proof** The hypothesis gives a witness with least names `u`{.Agda} of `a`{.Agda} and `b`{.Agda}. Two applications of `uniq`{.Agda} identify them with the given `t₁`{.Agda} and `t₂`{.Agda}, and the order of the witness transports to them. Hence later arguments need the specification of the selected names, not the search that selected them.
<!--zh-->
**证明** 假设给出一个见证，其中有 `a`{.Agda} 与 `b`{.Agda} 的最小名字 `u`{.Agda}。两次应用 `uniq`{.Agda} 把它们等同于给定的 `t₁`{.Agda} 与 `t₂`{.Agda}，见证中的序随之传输过去。因此后面的论证需要的是所选名字的规格，而不是选出它们的那个搜索。
<!--ja-->
**証明** 仮定は、`a`{.Agda} と `b`{.Agda} の最小の名前 `u`{.Agda} をもつ証人を与える。`uniq`{.Agda} を二度適用してそれらを与えられた `t₁`{.Agda} と `t₂`{.Agda} と同一視すると、証人の中の順序がそれらへ輸送される。したがって後の議論が必要とするのは、選ばれた名前の仕様であり、それを選んだ探索ではない。
<!--/-->

```agda
    stepAt-read a b t₁ t₂ h₁ h₂ = rec♯ ∥ t₁ NM.≺ₙ t₂ ∥♯ₚ[ ℓ ] (null∥∥♯ _) λ u →
      uniq (∥ t₁ NM.≺ₙ t₂ ∥♯ₚ[ ℓ ] , null∥∥♯ _) (a .fst) (u .fst) t₁ (u .snd .snd .fst) h₁ λ e₁ →
      uniq (∥ t₁ NM.≺ₙ t₂ ∥♯ₚ[ ℓ ] , null∥∥♯ _) (b .fst) (u .snd .fst) t₂ (u .snd .snd .snd .fst) h₂ λ e₂ →
      ∣ subst2 NM._≺ₙ_ e₁ e₂ (u .snd .snd .snd .snd) ∣♯
```

</div>
</details>

<!--en-->
## Comparing certified members

In the recursion below, the same set will appear with membership certificates obtained in different ways, for instance one from the birth of a member and one transported along an equality of births. The order data `stepAt`{.Agda} compares pairs of a set and a certificate. To compare sets without fixing certificates in advance, `Under`{.Agda} records the comparison together with the certificates.
<!--zh-->
## 比较带证明的元素

在下面的递归中，同一个集合会带着用不同方式得到的成员关系证明出现，例如一个来自某个元素的诞生，另一个是沿诞生层的相等传输而来。次序数据 `stepAt`{.Agda} 比较的是「集合与证明」的对。为了比较集合而不预先固定证明，`Under`{.Agda} 把比较连同证明一起记录下来。
<!--ja-->
## 証明つきの要素の比較

以下の再帰では、同じ集合が、異なる仕方で得られた帰属の証明とともに現れる。たとえば、ある要素の誕生から得られた証明と、誕生段階の等式に沿って輸送された証明である。順序のデータ `stepAt`{.Agda} は、集合と証明の対を比較する。証明をあらかじめ固定せずに集合を比較するために、`Under`{.Agda} は比較を証明とともに記録する。
<!--/-->

<!--en-->
**Definition** (`Under`{.Agda}) `Under δ v x y`{.Agda} consists of two certificates placing `x`{.Agda} and `y`{.Agda} in `Lset (sucV δ)`{.Agda}, together with the comparison of the resulting members by the order data `v`{.Agda}. It is an ordinary Σ-type and not a truncation; only the certificates themselves are unique.
<!--zh-->
**定义** (`Under`{.Agda}) `Under δ v x y`{.Agda} 由两个证明和比较组成，证明把 `x`{.Agda} 与 `y`{.Agda} 放进 `Lset (sucV δ)`{.Agda}，比较则是次序数据 `v`{.Agda} 对所得两个元素的比较。它是普通的 Σ 类型，不是截断；唯一的只是证明本身。
<!--ja-->
**定義** (`Under`{.Agda}) `Under δ v x y`{.Agda} は、`x`{.Agda} と `y`{.Agda} を `Lset (sucV δ)`{.Agda} に置く二つの証明と、得られた二つの要素の順序のデータ `v`{.Agda} による比較からなる。これは通常の Σ 型であり、切り詰めではない。一意なのは証明そのものだけである。
<!--/-->

```agda
Under : (δ : S) → OrderData (New δ) → S → S → Type (ℓ-suc ℓ)
Under δ v x y = Σ[ hx ∶ x ∈ᵗ Lset (sucV δ) ] Σ[ hy ∶ y ∈ᵗ Lset (sucV δ) ] ⟨ v .fst (x , hx) (y , hy) ⟩♯
```

<!--en-->
**Lemma** (`under-at`{.Agda}) An `Under`{.Agda} comparison can be read at any chosen certificates `hx`{.Agda} and `hy`{.Agda}. The certificates stored in it need not be the given ones, but membership is a proposition, so they are equal, and `subst2`{.Agda} moves the comparison from the stored certificates to the given ones.
<!--zh-->
**引理** (`under-at`{.Agda}) `Under`{.Agda} 的比较可以在任意选定的证明 `hx`{.Agda} 与 `hy`{.Agda} 处读出。它内部存储的证明未必就是给定的这两个，但成员关系是命题，所以它们相等，`subst2`{.Agda} 把比较从存储的证明搬到给定的证明上。
<!--ja-->
**補題** (`under-at`{.Agda}) `Under`{.Agda} の比較は、任意に選んだ証明 `hx`{.Agda} と `hy`{.Agda} で読み出せる。そこに格納された証明は与えられたものと同じとは限らないが、帰属は命題なのでそれらは等しく、`subst2`{.Agda} が比較を格納された証明から与えられた証明へ移す。
<!--/-->

```agda
under-at : (δ : S) (v : OrderData (New δ)) (x y : S)
           (hx : x ∈ᵗ Lset (sucV δ)) (hy : y ∈ᵗ Lset (sucV δ))
         → Under δ v x y → ⟨ v .fst (x , hx) (y , hy) ⟩♯
```

<!--en-->
**Proof** The two equalities of certificates come from the propositionhood of membership, `(x ∈ Lset (sucV δ)) .fst .snd`{.Agda}, and `subst2`{.Agda} applies them to the stored comparison.
<!--zh-->
**证明** 两个证明的相等来自成员关系是命题，即 `(x ∈ Lset (sucV δ)) .fst .snd`{.Agda}，`subst2`{.Agda} 把它们作用于存储的比较。
<!--ja-->
**証明** 二つの証明の等式は帰属が命題であること、すなわち `(x ∈ Lset (sucV δ)) .fst .snd`{.Agda} から得られ、`subst2`{.Agda} がそれらを格納された比較に適用する。
<!--/-->

```agda
under-at δ v x y hx hy u =
  subst2 (λ p q → ⟨ v .fst (x , p) (y , q) ⟩♯)
    ((x ∈ Lset (sucV δ)) .fst .snd (u .fst) hx) ((y ∈ Lset (sucV δ)) .fst .snd (u .snd .fst) hy)
    (u .snd .snd)
```

<!--en-->
## The order at an ordinal

Fix an ordinal `γ`{.Agda}, and suppose that every ordinal `δ`{.Agda} in `γ`{.Agda} already carries order data on the certified members of `Lset δ`{.Agda}; call this hypothesis `IH`{.Agda}. The module `Family`{.Agda} turns these smaller orders into order data on the certified members of `Lset γ`{.Agda}. A member `a`{.Agda} is smaller than `b`{.Agda} when the birth stage of `a`{.Agda} belongs to the birth stage of `b`{.Agda}, or when the birth stages are equal and `a`{.Agda} is below `b`{.Agda} in the local order of the new members over that common stage. The local order is `stepAt`{.Agda}, applied to the order that `IH`{.Agda} provides at the birth stage.
<!--zh-->
## 一个序数处的序

固定序数 `γ`{.Agda}，并假设 `γ`{.Agda} 中的每个序数 `δ`{.Agda} 已经在 `Lset δ`{.Agda} 的带证明元素上带有次序数据；把这个假设记作 `IH`{.Agda}。模块 `Family`{.Agda} 把这些更小的序变成 `Lset γ`{.Agda} 的带证明元素上的次序数据。元素 `a`{.Agda} 小于 `b`{.Agda}，当且仅当 `a`{.Agda} 的诞生层属于 `b`{.Agda} 的诞生层，或者两个诞生层相等，且 `a`{.Agda} 在这个共同的[层]{.term-ref #stage}之上新元素的局部序中位于 `b`{.Agda} 之下。局部序是 `stepAt`{.Agda}，作用于 `IH`{.Agda} 在诞生层处提供的序。
<!--ja-->
## 順序数での順序

順序数 `γ`{.Agda} を固定し、`γ`{.Agda} に属するすべての順序数 `δ`{.Agda} が、すでに `Lset δ`{.Agda} の証明つきの要素の上の順序のデータをもつと仮定する。この仮定を `IH`{.Agda} と呼ぶ。モジュール `Family`{.Agda} は、これらのより小さな順序を `Lset γ`{.Agda} の証明つきの要素の上の順序のデータに変える。要素 `a`{.Agda} が `b`{.Agda} より小さいとは、`a`{.Agda} の誕生段階が `b`{.Agda} の誕生段階に属するか、二つの誕生段階が等しく、`a`{.Agda} がその共通の段階の上の新しい要素の局所的な順序で `b`{.Agda} の下にあることである。局所的な順序は `stepAt`{.Agda} であり、誕生段階で `IH`{.Agda} が与える順序に適用する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Family (γ : S)
              (IH : (δ : S) → δ ∈ᵗ γ → IsOrd δ → OrderData (Mem (Lset δ)))
              (ordγ : IsOrd γ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
### Birth and the local order

Each member of `Lset γ`{.Agda} has a birth stage, and the birth stage is packaged so that the hypothesis `IH`{.Agda} can be applied to it. At a birth stage, `IH`{.Agda} supplies the order from which the local order of the new members is built.
<!--zh-->
### 诞生层与局部序

`Lset γ`{.Agda} 的每个元素都有诞生层，诞生层被包装起来，使假设 `IH`{.Agda} 可以作用于它。在一个诞生层处，`IH`{.Agda} 提供用来构造新元素局部序的那个序。
<!--ja-->
### 誕生段階と局所的な順序

`Lset γ`{.Agda} の各要素は誕生段階をもち、誕生段階は、仮定 `IH`{.Agda} を適用できるように包まれる。誕生段階で `IH`{.Agda} が与える順序から、新しい要素の局所的な順序が作られる。
<!--/-->

<!--en-->
**Definition** (`Member`{.Agda}) The carrier is the certified members of `Lset γ`{.Agda}.
<!--zh-->
**定义** (`Member`{.Agda}) 载体是 `Lset γ`{.Agda} 的带证明元素。
<!--ja-->
**定義** (`Member`{.Agda}) 台は `Lset γ`{.Agda} の証明つきの要素である。
<!--/-->

```agda
  private
    Member : Type (ℓ-suc ℓ)
    Member = Mem (Lset γ)
```

<!--en-->
**Construction** (`memberL`{.Agda}) Because `γ`{.Agda} is an ordinal, a member of `Lset γ`{.Agda} is constructible (`Lset→isL`{.Agda}), so its birth stage is defined.
<!--zh-->
**构造** (`memberL`{.Agda}) 因为 `γ`{.Agda} 是序数，`Lset γ`{.Agda} 的元素是可构造的 (`Lset→isL`{.Agda})，所以它的诞生层有定义。
<!--ja-->
**構成** (`memberL`{.Agda}) `γ`{.Agda} は順序数なので、`Lset γ`{.Agda} の要素は構成可能であり (`Lset→isL`{.Agda})、その誕生段階が定義される。
<!--/-->

```agda
    memberL : (a : Member) → ⟨ isL (a .fst) ⟩
    memberL a = Lset→isL γ ordγ (a .fst) (a .snd)
```

<!--en-->
**Construction** (`newIn`{.Agda}) A member lies in the successor of its own birth stage, by `birth-mem`{.Agda}.
<!--zh-->
**构造** (`newIn`{.Agda}) 元素属于它自己的诞生层的后继，这由 `birth-mem`{.Agda} 得出。
<!--ja-->
**構成** (`newIn`{.Agda}) 要素は自分自身の誕生段階の後者に属する。これは `birth-mem`{.Agda} による。
<!--/-->

```agda
    newIn : (a : Member) → a .fst ∈ᵗ Lset (sucV (birth (a .fst) (memberL a)))
    newIn a = birth-mem (a .fst) (memberL a)
```

<!--en-->
**Construction** (`bornAt`{.Agda}) The birth stage of a member is packaged as a member of the index ordinal `γ`{.Agda}: the birth stage together with the proof `birth-in`{.Agda} that it lies in `γ`{.Agda}. Packaged this way, it is a legal argument for the hypothesis `IH`{.Agda}.
<!--zh-->
**构造** (`bornAt`{.Agda}) 元素的诞生层被包装成索引序数 `γ`{.Agda} 的元素：诞生层连同它属于 `γ`{.Agda} 的证明 `birth-in`{.Agda}。这样包装之后，它就是假设 `IH`{.Agda} 的合法参数。
<!--ja-->
**構成** (`bornAt`{.Agda}) 要素の誕生段階は、添字の順序数 `γ`{.Agda} の要素として包まれる。すなわち、誕生段階と、それが `γ`{.Agda} に属することの証明 `birth-in`{.Agda} の組である。こう包むと、仮定 `IH`{.Agda} の正当な引数になる。
<!--/-->

```agda
  bornAt : Member → Mem γ
  bornAt a = birth (a .fst) (memberL a) , birth-in γ ordγ (a .fst) (memberL a) (a .snd)
```

<!--en-->
**Construction** (`stepIn`{.Agda}) For a packaged birth stage `d`{.Agda}, the hypothesis `IH`{.Agda} supplies order data on the certified members of `Lset (d .fst)`{.Agda}. The function `order`{.Agda} turns it into a strict well-order, `carry`{.Agda} moves that to the small presentation on which names are written, and `stepAt`{.Agda} orders by least names the new members of `Lset (sucV (d .fst))`{.Agda}. This is the local order for the sets born over `d .fst`{.Agda}.
<!--zh-->
**构造** (`stepIn`{.Agda}) 对包装后的诞生层 `d`{.Agda}，假设 `IH`{.Agda} 在 `Lset (d .fst)`{.Agda} 的带证明元素上给出次序数据。函数 `order`{.Agda} 把它变成严格良序，`carry`{.Agda} 把它搬到写名字所用的小呈现上，`stepAt`{.Agda} 再按最小名字给 `Lset (sucV (d .fst))`{.Agda} 的新元素排序。这就是在 `d .fst`{.Agda} 之上诞生的集合的局部序。
<!--ja-->
**構成** (`stepIn`{.Agda}) 包まれた誕生段階 `d`{.Agda} について、仮定 `IH`{.Agda} は `Lset (d .fst)`{.Agda} の証明つきの要素の上の順序のデータを与える。関数 `order`{.Agda} がそれを狭義整列順序にし、`carry`{.Agda} が名前を書く小さな提示へ移し、`stepAt`{.Agda} が `Lset (sucV (d .fst))`{.Agda} の新しい要素を最小の名前で順序づける。これが `d .fst`{.Agda} の上で誕生した集合の局所的な順序である。
<!--/-->

```agda
  stepIn : (d : Mem γ) → OrderData (New (d .fst))
  stepIn d = stepAt (d .fst) (carry (Lset (d .fst))
    (order (IH (d .fst) (d .snd) (mem-ord {A = γ} ordγ (d .fst) (d .snd)))))
```

<!--en-->
**Construction** (`UnderAt`{.Agda}) For a packaged birth stage `d`{.Agda}, `UnderAt d a b`{.Agda} applies the certificate-independent comparison `Under`{.Agda} to the local order at `d`{.Agda}. In the equal-birth case below, `d`{.Agda} will be the common birth stage of `a`{.Agda} and `b`{.Agda}.
<!--zh-->
**构造** (`UnderAt`{.Agda}) 对包装后的诞生层 `d`{.Agda}，`UnderAt d a b`{.Agda} 把不依赖证明的比较 `Under`{.Agda} 作用于 `d`{.Agda} 处的局部序。在下面的诞生层相等的情形里，`d`{.Agda} 将是 `a`{.Agda} 与 `b`{.Agda} 的共同诞生层。
<!--ja-->
**構成** (`UnderAt`{.Agda}) 包まれた誕生段階 `d`{.Agda} について、`UnderAt d a b`{.Agda} は、証明に依存しない比較 `Under`{.Agda} を `d`{.Agda} での局所的な順序に適用する。以下の誕生段階が等しい場合では、`d`{.Agda} は `a`{.Agda} と `b`{.Agda} の共通の誕生段階になる。
<!--/-->

```agda
  UnderAt : (d : Mem γ) → Member → Member → Type (ℓ-suc ℓ)
  UnderAt d a b = Under (d .fst) (stepIn d) (a .fst) (b .fst)
```

<!--en-->
**Definition** (`Before`{.Agda}) The comparison is lexicographic. Either the birth stage of `a`{.Agda} belongs to the birth stage of `b`{.Agda}, or the birth stages are equal and `a`{.Agda} is below `b`{.Agda} in the local order at the birth stage of `a`{.Agda}. The equality is oriented from `b`{.Agda} to `a`{.Agda} so that `b`{.Agda} can be placed in the same local order.
<!--zh-->
**定义** (`Before`{.Agda}) 比较是字典序的。或者 `a`{.Agda} 的诞生层属于 `b`{.Agda} 的诞生层，或者两个诞生层相等，且 `a`{.Agda} 在 `a`{.Agda} 的诞生层处的局部序中位于 `b`{.Agda} 之下。相等的朝向是从 `b`{.Agda} 到 `a`{.Agda}，这样 `b`{.Agda} 就可以被放进同一个局部序。
<!--ja-->
**定義** (`Before`{.Agda}) 比較は辞書式である。`a`{.Agda} の誕生段階が `b`{.Agda} の誕生段階に属するか、誕生段階が等しく、`a`{.Agda} が `a`{.Agda} の誕生段階での局所的な順序で `b`{.Agda} の下にあるかである。等式の向きは `b`{.Agda} から `a`{.Agda} へとり、`b`{.Agda} を同じ局所的な順序に置けるようにする。
<!--/-->

```agda
  Before : Member → Member → Type (ℓ-suc ℓ)
  Before a b = (bornAt a .fst ∈ᵗ bornAt b .fst) ⊎ ((bornAt b .fst ≡ bornAt a .fst) × UnderAt (bornAt a) a b)
```

<!--en-->
**Construction** (`famRel`{.Agda}) The relation of the order data is the sheaf existential of `Before a b`{.Agda}, a null proposition.
<!--zh-->
**构造** (`famRel`{.Agda}) 次序数据的关系是 `Before a b`{.Agda} 的层化存在量化，是零化命题。
<!--ja-->
**構成** (`famRel`{.Agda}) 順序のデータの関係は `Before a b`{.Agda} の層化存在量化であり、零化命題である。
<!--/-->

```agda
  famRel : Member → Member → Ω♯⁺ ℓ
  famRel a b = ∥ Before a b ∥♯ₚ[ ℓ ] , null∥∥♯ _
```

<!--en-->
### Irreflexivity and transitivity

The laws are proved for the relation `_≺_`{.Agda}, the type underlying `famRel`{.Agda}. Each proof opens a sheaf existential into a goal that is null, so that the case analysis on `Before`{.Agda} is available.
<!--zh-->
### 非自反性与传递性

这些定律对关系 `_≺_`{.Agda} 证明，它是 `famRel`{.Agda} 的底层类型。每个证明都把层化存在量化打开到零化目标中，这样才能对 `Before`{.Agda} 分情形。
<!--ja-->
### 非反射性と推移性

法則は関係 `_≺_`{.Agda}、すなわち `famRel`{.Agda} の基礎型について証明する。各証明は、層化存在量化を零化的な目標へ開くので、`Before`{.Agda} についての場合分けが使える。
<!--/-->

<!--en-->
We write `a ≺ b`{.Agda} for the type underlying `famRel a b`{.Agda}. It is private, like the helpers below, which serve only the proofs of the laws.
<!--zh-->
我们用 `a ≺ b`{.Agda} 表示 `famRel a b`{.Agda} 的底层类型。它和下面的辅助定义一样是私有的，辅助定义只服务于这些定律的证明。
<!--ja-->
`famRel a b`{.Agda} の基礎型を `a ≺ b`{.Agda} と書く。これは以下の補助定義と同じく非公開であり、補助定義は法則の証明にだけ使われる。
<!--/-->

```agda
  private
    _≺_ : Member → Member → Type (ℓ-suc ℓ)
    a ≺ b = ⟨ famRel a b ⟩♯
```

<!--en-->
**Lemma** (`packBirth`{.Agda}) Two members of the index ordinal `γ`{.Agda} with the same underlying ordinal are equal, because membership in `γ`{.Agda} is a proposition.
<!--zh-->
**引理** (`packBirth`{.Agda}) 索引序数 `γ`{.Agda} 的两个元素，若[底层]{.gloss}序数相同，则相等，因为属于 `γ`{.Agda} 是命题。
<!--ja-->
**補題** (`packBirth`{.Agda}) 添字の順序数 `γ`{.Agda} の二つの要素は、基礎となる順序数が同じなら等しい。`γ`{.Agda} への帰属が命題だからである。
<!--/-->

```agda
    packBirth : (d z : Mem γ) → d .fst ≡ z .fst → d ≡ z
    packBirth d z = Σ≡Prop (λ v → (v ∈ γ) .fst .snd)
```

<!--en-->
**Construction** (`stepTrans`{.Agda}) The transitivity field of the local order at `d`{.Agda}, selected from the order data.
<!--zh-->
**构造** (`stepTrans`{.Agda}) 局部序在 `d`{.Agda} 处的传递性字段，从次序数据中取出。
<!--ja-->
**構成** (`stepTrans`{.Agda}) `d`{.Agda} での局所的な順序の推移性のフィールドであり、順序のデータから取り出す。
<!--/-->

```agda
    stepTrans : (d : Mem γ) → _
    stepTrans d = stepIn d .snd .snd .snd .fst
```

<!--en-->
**Lemma** (`≺-irr`{.Agda}) No member is below itself. The hypothesis is a sheaf existential, which `absurd♯`{.Agda} refutes once every witness is refuted, and the helper `go`{.Agda} refutes the two summands of `Before a a`{.Agda}.
<!--zh-->
**引理** (`≺-irr`{.Agda}) 没有元素在自身之下。假设是层化存在量化，只要反驳每个见证，`absurd♯`{.Agda} 就反驳了它，辅助函数 `go`{.Agda} 反驳 `Before a a`{.Agda} 的两个加项。
<!--ja-->
**補題** (`≺-irr`{.Agda}) どの要素も自分自身の下にはない。仮定は層化存在量化であり、すべての証人を反駁すれば `absurd♯`{.Agda} がそれを反駁する。補助関数 `go`{.Agda} が `Before a a`{.Agda} の二つの直和成分を反駁する。
<!--/-->

```agda
    ≺-irr : (a : Member) → a ≺ a → ⊥₀
    ≺-irr a h = absurd♯ go h
      where
```

<!--en-->
An early-birth witness would make the birth stage of `a`{.Agda} a member of itself, which `∈-irrefl`{.Agda} refutes. An equal-birth witness is a local comparison of `a`{.Agda} with itself. Its stored certificates may differ from `newIn a`{.Agda}, so `under-at`{.Agda} reads it at `newIn a`{.Agda}, and the irreflexivity of the local order refutes it.
<!--zh-->
诞生较早的见证会使 `a`{.Agda} 的诞生层属于它自己，这被 `∈-irrefl`{.Agda} 反驳。诞生层相等的见证是 `a`{.Agda} 与自身的局部比较。它存储的证明可能不同于 `newIn a`{.Agda}，所以 `under-at`{.Agda} 在 `newIn a`{.Agda} 处读出它，再由局部序的非自反性反驳。
<!--ja-->
誕生が早いという証人は `a`{.Agda} の誕生段階を自分自身の要素にしてしまい、`∈-irrefl`{.Agda} がこれを反駁する。誕生段階が等しいという証人は `a`{.Agda} 自身との局所的な比較である。そこに格納された証明は `newIn a`{.Agda} と異なるかもしれないので、`under-at`{.Agda} が `newIn a`{.Agda} で読み出し、局所的な順序の非反射性がこれを反駁する。
<!--/-->

```agda
      go : Before a a → ⊥₀
      go (inl h) = ∈-irrefl (bornAt a .fst) h
      go (inr (_ , u)) = stepIn (bornAt a) .snd .snd .fst (a .fst , newIn a)
        (under-at (bornAt a .fst) (stepIn (bornAt a)) (a .fst) (a .fst) (newIn a) (newIn a) u)
```

<!--en-->
**Lemma** (`≺-trans`{.Agda}) The relation is transitive. Both hypotheses are opened by `rec♯`{.Agda}, and the helper `go`{.Agda} composes two `Before`{.Agda} witnesses; the result is packed again by `∣_∣♯`{.Agda}.
<!--zh-->
**引理** (`≺-trans`{.Agda}) 这个关系是传递的。两个假设都由 `rec♯`{.Agda} 打开，辅助函数 `go`{.Agda} 复合两个 `Before`{.Agda} 见证；结果再由 `∣_∣♯`{.Agda} 封装。
<!--ja-->
**補題** (`≺-trans`{.Agda}) この関係は推移的である。二つの仮定は `rec♯`{.Agda} で開かれ、補助関数 `go`{.Agda} が二つの `Before`{.Agda} の証人を合成し、結果はふたたび `∣_∣♯`{.Agda} で包まれる。
<!--/-->

```agda
    ≺-trans : (a b c : Member) → a ≺ b → b ≺ c → a ≺ c
    ≺-trans a b c h k = rec♯ (famRel a c .fst) (famRel a c .snd)
      (λ s → rec♯ (famRel a c .fst) (famRel a c .snd) (λ t → ∣ go s t ∣♯) k) h
      where
```

<!--en-->
There are four cases. If both witnesses are early-birth, the transitivity of the ordinal that is the birth stage of `c`{.Agda} composes the two memberships. If the first is early-birth and the second has equal births, the equality transports the membership past the common birth stage; the case of the first with equal births and the second early-birth is symmetric.
<!--zh-->
有四种情形。若两个见证都是诞生较早，则由作为 `c`{.Agda} 的诞生层的那个序数的传递性复合两个成员关系。若第一个是诞生较早而第二个诞生层相等，则相等把成员关系传输过共同的诞生层；第一个诞生层相等而第二个诞生较早的情形是对称的。
<!--ja-->
四つの場合がある。二つの証人がともに誕生が早いものなら、`c`{.Agda} の誕生段階である順序数の推移性が二つの帰属を合成する。第一が誕生が早いもので第二が誕生段階の等しいものなら、等式が帰属を共通の誕生段階の向こうへ輸送する。第一が誕生段階の等しいもので第二が誕生が早いものである場合は対称である。
<!--/-->

```agda
      go : Before a b → Before b c → Before a c
      go (inl h) (inl k) = inl (birth-ord (c .fst) (memberL c) .fst h k)
      go (inl h) (inr (e , _)) = inl (subst (bornAt a .fst ∈ᵗ_) (sym e) h)
      go (inr (e , _)) (inl k) = inl (subst (_∈ᵗ bornAt c .fst) e k)
```

<!--en-->
When both witnesses have equal births, the two equalities identify one birth stage, and the transitivity reduces to composing two comparisons in a single local order. The helper definitions follow in the `where` block.
<!--zh-->
当两个见证的诞生层都相等时，两个相等把诞生层等同为同一个，传递性就化为在同一个局部序里复合两个比较。辅助定义在 `where` 块中给出。
<!--ja-->
二つの証人がともに誕生段階が等しいものなら、二つの等式が一つの誕生段階を同一視し、推移性は一つの局所的な順序の中で二つの比較を合成することに帰着する。補助的な定義は `where` ブロックに続く。
<!--/-->

```agda
      go (inr (e , u)) (inr (eb , v)) = inr (eb ∙ e , joined)
        where
```

<!--en-->
Take `d = bornAt a`{.Agda} as the common packaged birth stage. The first comparison already lives in the local order at `d`{.Agda}. The second lives in the local order at `bornAt b`{.Agda}, and `packBirth`{.Agda} identifies `bornAt b`{.Agda} with `d`{.Agda} through the equality of births, which moves it to the local order at `d`{.Agda}. This alignment is necessary because the local order depends on its packaged index.
<!--zh-->
取 `d = bornAt a`{.Agda} 作为共同的包装后诞生层。第一个比较本来就在 `d`{.Agda} 处的局部序中。第二个在 `bornAt b`{.Agda} 处的局部序中，`packBirth`{.Agda} 通过诞生层的相等把 `bornAt b`{.Agda} 与 `d`{.Agda} 等同，从而把它搬到 `d`{.Agda} 处的局部序。这一对齐是必要的，因为局部序依赖于它的包装后的索引。
<!--ja-->
共通の包まれた誕生段階として `d = bornAt a`{.Agda} をとる。第一の比較はすでに `d`{.Agda} での局所的な順序の中にある。第二の比較は `bornAt b`{.Agda} での局所的な順序の中にあり、`packBirth`{.Agda} が誕生段階の等式を通して `bornAt b`{.Agda} を `d`{.Agda} と同一視し、それを `d`{.Agda} での局所的な順序へ移す。局所的な順序は包まれた添字に依存するので、この整合は必要である。
<!--/-->

```agda
        d : Mem γ
        d = bornAt a
        moved : UnderAt d b c
        moved = subst (λ z → UnderAt z b c) (packBirth (bornAt b) d e) v
```

<!--en-->
Both premises can now be read inside one strict well-order. The certificates carried by the two witnesses are aligned at the middle set `b`{.Agda} by `under-at`{.Agda}, and `stepTrans`{.Agda} composes the comparison from `a`{.Agda} to `b`{.Agda} with the one from `b`{.Agda} to `c`{.Agda}. Together with the endpoint certificates already in hand, this is an `UnderAt d a c`{.Agda} witness. Thus the equal-birth branch is transitive for the same reason as the order of names beneath it: all three sets are compared in one fixed local order.
<!--zh-->
现在两个前提可以在同一个严格良序里读出。两个见证携带的证明由 `under-at`{.Agda} 在中间的集合 `b`{.Agda} 处对齐，`stepTrans`{.Agda} 把从 `a`{.Agda} 到 `b`{.Agda} 的比较与从 `b`{.Agda} 到 `c`{.Agda} 的比较复合。再配上已有的端点证明，这就是一个 `UnderAt d a c`{.Agda} 的见证。于是诞生层相等的分支之所以传递，原因与它之下的名字序相同：三个集合都在同一个固定的局部序里比较。
<!--ja-->
二つの前提は、一つの狭義整列順序の中で読める。二つの証人が運ぶ証明は、中間の集合 `b`{.Agda} で `under-at`{.Agda} により整合させられ、`stepTrans`{.Agda} が `a`{.Agda} から `b`{.Agda} への比較と `b`{.Agda} から `c`{.Agda} への比較を合成する。すでに得ている端点の証明を添えると、これは `UnderAt d a c`{.Agda} の証人である。こうして、誕生段階が等しい分岐が推移的なのは、その下の名前の順序と同じ理由による。三つの集合がすべて一つの固定された局所的な順序で比較されるからである。
<!--/-->

```agda
        joined : UnderAt d a c
        joined = u .fst , (moved .snd .fst
          , stepTrans d (a .fst , u .fst) (b .fst , moved .fst) (c .fst , moved .snd .fst)
              (under-at (d .fst) (stepIn d) (a .fst) (b .fst) (u .fst) (moved .fst) u)
              (under-at (d .fst) (stepIn d) (b .fst) (c .fst) (moved .fst) (moved .snd .fst) moved))
```

<!--en-->
### Trichotomy

For two members, first compare their birth stages. Their ordinality makes the trichotomy of ordinals (`ord-tri`{.Agda}) applicable, and it gives a sheaf existential with three alternatives: the first birth is earlier, the births are equal, or the second birth is earlier. Only the middle alternative needs a comparison in a local order.
<!--zh-->
### 三分律

对两个元素，先比较它们的诞生层。它们是序数，所以序数的三分律 (`ord-tri`{.Agda}) 适用，给出一个有三种可能的层化存在量化：第一个诞生较早、诞生层相等、或第二个诞生较早。只有中间一种情形需要在局部序中比较。
<!--ja-->
### 三分律

二つの要素について、まず誕生段階を比較する。それらは順序数なので、順序数の三分律 (`ord-tri`{.Agda}) が使え、三つの可能性をもつ層化存在量化が得られる。第一の誕生が早い、誕生段階が等しい、第二の誕生が早い、のいずれかである。局所的な順序での比較が必要なのは、中間の場合だけである。
<!--/-->

<!--en-->
**Lemma** (`≺-tri`{.Agda}) Any two members are comparable: sheaf-existentially, one is below the other or they are equal. The comparison of births is eliminated by `bind♯`{.Agda}, and the helper `byBirth`{.Agda} turns its verdict into a verdict on the members.
<!--zh-->
**引理** (`≺-tri`{.Agda}) 任意两个元素可以比较：层化存在地，一个在另一个之下，或二者相等。诞生层的比较由 `bind♯`{.Agda} 消去，辅助函数 `byBirth`{.Agda} 把它的判决变成元素上的判决。
<!--ja-->
**補題** (`≺-tri`{.Agda}) 任意の二つの要素は比較できる。層化存在的に、一方が他方の下にあるか、両者が等しい。誕生段階の比較は `bind♯`{.Agda} で除去され、補助関数 `byBirth`{.Agda} がその判定を要素についての判定に変える。
<!--/-->

```agda
    ≺-tri : (a b : Member) → ∥ Tri (a ≺ b) (a ≡ b) (b ≺ a) ∥♯[ ℓ ]
    ≺-tri a b = bind♯ (ord-tri (bornAt a .fst) (birth-ord (a .fst) (memberL a))
                               (bornAt b .fst) (birth-ord (b .fst) (memberL b))) byBirth
      where
```

<!--en-->
The abbreviation `T`{.Agda} for the type of the verdict on members.
<!--zh-->
缩写 `T`{.Agda}，表示元素上的判决的类型。
<!--ja-->
略記 `T`{.Agda} であり、要素についての判定の型を表す。
<!--/-->

```agda
      T : Type (ℓ-suc ℓ)
      T = Tri (a ≺ b) (a ≡ b) (b ≺ a)
```

<!--en-->
When the births differ, the comparison of births already decides, by the left summand of `Before`{.Agda}; no name of either set is consulted, and the least-name order is kept for sets with a common birth stage. When the births are equal by `e`{.Agda}, the local order decides, and `map♯`{.Agda} converts its verdict by the helper `bySteps`{.Agda}.
<!--zh-->
诞生层不同时，诞生层的比较就已经由 `Before`{.Agda} 的左加项决定；没有查看任何一个集合的名字，最小名字的序只留给诞生层相同的集合。诞生层由 `e`{.Agda} 相等时，由局部序决定，`map♯`{.Agda} 通过辅助函数 `bySteps`{.Agda} 转换它的判决。
<!--ja-->
誕生段階が異なるときは、誕生段階の比較が `Before`{.Agda} の左の直和成分によってすでに決める。どちらの集合の名前も調べず、最小の名前による順序は誕生段階が共通の集合のためにとっておく。誕生段階が `e`{.Agda} により等しいときは局所的な順序が決め、`map♯`{.Agda} が補助関数 `bySteps`{.Agda} でその判定を変換する。
<!--/-->

```agda
      byBirth : Tri₃ (bornAt a .fst) (bornAt b .fst) → ∥ T ∥♯[ ℓ ]
      byBirth (inl h)       = ∣ lt ∣ inl h ∣♯ ∣♯
      byBirth (inr (inr h)) = ∣ gt ∣ inl h ∣♯ ∣♯
      byBirth (inr (inl e)) = map♯ bySteps (stepIn (bornAt a) .snd .fst (a .fst , ha) (b .fst , hb))
        where
```

<!--en-->
To compare the two members in one carrier, the certificates must be aligned. The first set belongs to the successor of its own birth stage by `newIn`{.Agda}.
<!--zh-->
为了在同一个载体中比较这两个元素，必须对齐它们的证明。第一个集合由 `newIn`{.Agda} 属于它自己的诞生层的后继。
<!--ja-->
二つの要素を一つの台で比較するには、証明を整合させなければならない。第一の集合は `newIn`{.Agda} により、自分自身の誕生段階の後者に属する。
<!--/-->

```agda
        ha : a .fst ∈ᵗ Lset (sucV (bornAt a .fst))
        ha = newIn a
```

<!--en-->
The second set belongs to the successor of its own birth stage, and the equality `e`{.Agda} of births transports this to the successor of the birth stage of the first.
<!--zh-->
第二个集合属于它自己的诞生层的后继，诞生层的相等 `e`{.Agda} 把这一点传输到第一个集合的诞生层的后继。
<!--ja-->
第二の集合は自分自身の誕生段階の後者に属し、誕生段階の等式 `e`{.Agda} がこれを第一の集合の誕生段階の後者へ輸送する。
<!--/-->

```agda
        hb : b .fst ∈ᵗ Lset (sucV (bornAt a .fst))
        hb = subst (λ v → b .fst ∈ᵗ Lset (sucV v)) (sym e) (newIn b)
```

<!--en-->
The verdict of the local trichotomy compares the certified members `(a .fst , ha)`{.Agda} and `(b .fst , hb)`{.Agda}, and the helper converts it. The signature records the three outcomes.
<!--zh-->
局部三分律的判决比较带证明的元素 `(a .fst , ha)`{.Agda} 与 `(b .fst , hb)`{.Agda}，辅助函数转换它。签名记录了三种结果。
<!--ja-->
局所的な三分律の判定は、証明つきの要素 `(a .fst , ha)`{.Agda} と `(b .fst , hb)`{.Agda} を比較し、補助関数がそれを変換する。型は三つの結果を記録している。
<!--/-->

```agda
        bySteps : Tri ⟨ stepIn (bornAt a) .fst (a .fst , ha) (b .fst , hb) ⟩♯
                      ((a .fst , ha) ≡ (b .fst , hb))
                      ⟨ stepIn (bornAt a) .fst (b .fst , hb) (a .fst , ha) ⟩♯
                → T
```

<!--en-->
If the first is below the second locally, the left alternative holds with the second summand of `Before`{.Agda}, using `sym e`{.Agda} for the orientation. If the certified members are equal, their underlying sets are equal, and since membership in `Lset γ`{.Agda} is a proposition the members `a`{.Agda} and `b`{.Agda} are equal. If the second is below the first, the right alternative holds, with the packaged birth index realigned by `packBirth`{.Agda}.
<!--zh-->
若局部地第一个在第二个之下，则左边的可能性成立，用 `Before`{.Agda} 的第二个加项，朝向由 `sym e`{.Agda} 给出。若带证明的元素相等，则它们的[底层]{.gloss}集合相等，又因为属于 `Lset γ`{.Agda} 是命题，元素 `a`{.Agda} 与 `b`{.Agda} 相等。若第二个在第一个之下，则右边的可能性成立，包装后的诞生层索引由 `packBirth`{.Agda} 重新对齐。
<!--ja-->
局所的に第一が第二の下にあれば、`Before`{.Agda} の第二の直和成分を用いて左の可能性が成り立ち、向きは `sym e`{.Agda} で与えられる。証明つきの要素が等しければ基礎となる集合が等しく、`Lset γ`{.Agda} への帰属は命題なので、要素 `a`{.Agda} と `b`{.Agda} は等しい。第二が第一の下にあれば右の可能性が成り立ち、包まれた誕生段階の添字は `packBirth`{.Agda} で整合させ直す。
<!--/-->

```agda
        bySteps (lt h) = lt ∣ inr (sym e , (ha , hb , h)) ∣♯
        bySteps (eq q) = eq (Σ≡Prop (λ v → (v ∈ Lset γ) .fst .snd) (cong (λ p → p .fst) q))
        bySteps (gt h) = gt ∣ inr (e , subst (λ z → UnderAt z b a) (packBirth (bornAt a) (bornAt b) e) (hb , ha , h)) ∣♯
```

<!--en-->
### Well-foundedness

Well-foundedness needs two coordinated descents. A predecessor of a member is either born earlier, and then the outer induction on the birth stage covers it, or born together with it and below it in the local order, and then the accessibility of the local order covers it. Neither descent alone is enough. The outer descent is a membership induction on the birth stage `δ`{.Agda}. At each `δ`{.Agda} the inner descent is a sheafified induction on the local order. Both inductions eliminate into null motives, and each motive comes with its null proof.
<!--zh-->
### 良基性

良基性需要两个相互配合的下降。一个元素的前驱，或者诞生较早，这时关于诞生层的外层归纳覆盖它；或者与它同时诞生且在局部序中位于其下，这时局部序的可及性覆盖它。单独哪一个下降都不够。外层下降是对诞生层 `δ`{.Agda} 的成员关系归纳。在每个 `δ`{.Agda} 处，内层下降是对局部序的层化归纳。两个归纳都消去到零化动机中，每个动机都附带它是零化的证明。
<!--ja-->
### 整礎性

整礎性には、協調する二つの下降が必要である。要素の前者は、誕生が早く、その場合は誕生段階についての外側の帰納法が覆うか、同時に誕生して局所的な順序でその下にあり、その場合は局所的な順序の到達可能性が覆うかのどちらかである。どちらの下降も単独では足りない。外側の下降は誕生段階 `δ`{.Agda} についての帰属に関する帰納法である。各 `δ`{.Agda} で内側の下降は局所的な順序についての層化された帰納法である。二つの帰納法はどちらも零化的な動機へ除去し、各動機は零化的であることの証明をともなう。
<!--/-->

<!--en-->
The sheafified accessibility predicate of `_≺_`{.Agda}.
<!--zh-->
`_≺_`{.Agda} 的层化可及性谓词。
<!--ja-->
`_≺_`{.Agda} の層化された到達可能性述語である。
<!--/-->

```agda
    module WF = Sheafified _≺_ ℓ
```

<!--en-->
**Lemma** (`accByBirth`{.Agda}) Every member whose packaged birth stage is `(δ , i)`{.Agda} is accessible. The proof is a membership induction on `δ`{.Agda}, with `∈-induction`{.Agda}.
<!--zh-->
**引理** (`accByBirth`{.Agda}) 包装后的诞生层为 `(δ , i)`{.Agda} 的每个元素都可及。证明是用 `∈-induction`{.Agda} 对 `δ`{.Agda} 做的成员关系归纳。
<!--ja-->
**補題** (`accByBirth`{.Agda}) 包まれた誕生段階が `(δ , i)`{.Agda} であるすべての要素は到達可能である。証明は `∈-induction`{.Agda} による `δ`{.Agda} についての帰属に関する帰納法である。
<!--/-->

```agda
    accByBirth : (δ : S) (i : δ ∈ᵗ γ) (b : Member) → bornAt b ≡ (δ , i) → WF.Acc♯ b
    accByBirth = ∈-induction Motive nMotive outer
      where
```

<!--en-->
The motive says that all members with this packaged birth stage are accessible. At the induction step for `δ`{.Agda}, the hypothesis covers exactly the members born at ordinals that belong to `δ`{.Agda}.
<!--zh-->
动机说，具有这个包装后诞生层的所有元素都可及。在对 `δ`{.Agda} 的归纳步骤中，假设恰好覆盖在属于 `δ`{.Agda} 的序数处诞生的那些元素。
<!--ja-->
動機は、この包まれた誕生段階をもつすべての要素が到達可能であることを述べる。`δ`{.Agda} についての帰納段階では、仮定は、`δ`{.Agda} に属する順序数で誕生した要素をちょうど覆う。
<!--/-->

```agda
      Motive : S → hProp (ℓ-suc ℓ)
      Motive δ = ((i : δ ∈ᵗ γ) (b : Member) → bornAt b ≡ (δ , i) → WF.Acc♯ b)
               , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → WF.isPropAcc♯
```

<!--en-->
The motive is null, by `WF.nullAcc♯`{.Agda} applied pointwise.
<!--zh-->
动机是零化的，逐点应用 `WF.nullAcc♯`{.Agda} 即得。
<!--ja-->
動機は零化的であり、`WF.nullAcc♯`{.Agda} を各点に適用して得られる。
<!--/-->

```agda
      nMotive : (δ : S) → isNull ℓ (Motive δ)
      nMotive δ P d f i b q = WF.nullAcc♯ b P d λ p → f p i b q
```

<!--en-->
At a fixed birth stage `δ`{.Agda}, the local order is well-founded, so the inner descent starts from the certified member of `b`{.Agda} in `New δ`{.Agda}. The equality `q`{.Agda} of the packaged birth stage of `b`{.Agda} with `(δ , i)`{.Agda} lets `birth-mem`{.Agda} be transported to a certificate `hb`{.Agda} that `b`{.Agda} lies in `Lset (sucV δ)`{.Agda}. The helper `inside`{.Agda} then runs the inner induction.
<!--zh-->
在固定的诞生层 `δ`{.Agda} 处，局部序是良基的，所以内层下降从 `b`{.Agda} 在 `New δ`{.Agda} 中的带证明元素出发。`b`{.Agda} 的包装后诞生层与 `(δ , i)`{.Agda} 的相等 `q`{.Agda}，使 `birth-mem`{.Agda} 能被传输为 `b`{.Agda} 属于 `Lset (sucV δ)`{.Agda} 的证明 `hb`{.Agda}。辅助函数 `inside`{.Agda} 随后进行内层归纳。
<!--ja-->
固定した誕生段階 `δ`{.Agda} では局所的な順序は整礎なので、内側の下降は `b`{.Agda} の `New δ`{.Agda} における証明つきの要素から始まる。`b`{.Agda} の包まれた誕生段階と `(δ , i)`{.Agda} の等式 `q`{.Agda} により、`birth-mem`{.Agda} は `b`{.Agda} が `Lset (sucV δ)`{.Agda} に属する証明 `hb`{.Agda} へ輸送できる。補助関数 `inside`{.Agda} がその後に内側の帰納法を行う。
<!--/-->

```agda
      outer : (δ : S) → ((z : S) → z ∈ᵗ δ → ⟨ Motive z ⟩) → ⟨ Motive δ ⟩
      outer δ ih i b q = inside (b .fst , hb) b q refl
        where
```

<!--en-->
The fixed packaged birth stage `d`{.Agda} and the certificate `hb`{.Agda}.
<!--zh-->
固定的包装后诞生层 `d`{.Agda} 与证明 `hb`{.Agda}。
<!--ja-->
固定した包まれた誕生段階 `d`{.Agda} と証明 `hb`{.Agda} である。
<!--/-->

```agda
        d : Mem γ
        d = δ , i
        hb : b .fst ∈ᵗ Lset (sucV δ)
        hb = subst (λ z → b .fst ∈ᵗ Lset (sucV (z .fst))) q (newIn b)
```

<!--en-->
The inner motive `Z u`{.Agda} says that every member `c`{.Agda} born at `d`{.Agda} whose underlying set is the set of `u`{.Agda} is accessible for the main relation.
<!--zh-->
内层动机 `Z u`{.Agda} 说：在 `d`{.Agda} 处诞生、[底层]{.gloss}集合就是 `u`{.Agda} 的集合的每个元素 `c`{.Agda}，对主关系都可及。
<!--ja-->
内側の動機 `Z u`{.Agda} は、`d`{.Agda} で誕生し、基礎となる集合が `u`{.Agda} の集合であるすべての要素 `c`{.Agda} が、主関係について到達可能であることを述べる。
<!--/-->

```agda
        Z : New δ → hProp (ℓ-suc ℓ)
        Z u = ((c : Member) → bornAt c ≡ d → c .fst ≡ u .fst → WF.Acc♯ c)
            , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → WF.isPropAcc♯
```

<!--en-->
The inner motive is null, by `WF.nullAcc♯`{.Agda}.
<!--zh-->
内层动机是零化的，由 `WF.nullAcc♯`{.Agda} 得出。
<!--ja-->
内側の動機は零化的であり、`WF.nullAcc♯`{.Agda} から従う。
<!--/-->

```agda
        nZ : (u : New δ) → isNull ℓ (Z u)
        nZ u P dn f c qc e = WF.nullAcc♯ c P dn λ p → f p c qc e
```

<!--en-->
At the inner induction step we are given a new member `u`{.Agda} with the hypothesis `ihu`{.Agda} for the members below it in the local order, and a member `c`{.Agda} of `Lset γ`{.Agda} born at `d`{.Agda} whose underlying set is that of `u`{.Agda}. To prove `c`{.Agda} accessible for the main relation, consider any predecessor `c'`{.Agda}. The helper `go`{.Agda} uses the definition of `Before`{.Agda} to see which of the two descent resources applies.
<!--zh-->
在内层归纳步骤中，给定一个新元素 `u`{.Agda} 及关于它在局部序中的前驱的假设 `ihu`{.Agda}，以及 `Lset γ`{.Agda} 中在 `d`{.Agda} 处诞生、[底层]{.gloss}集合就是 `u`{.Agda} 的集合的元素 `c`{.Agda}。要证明 `c`{.Agda} 对主关系可及，考虑它的任意前驱 `c'`{.Agda}。辅助函数 `go`{.Agda} 利用 `Before`{.Agda} 的定义判断两种下降资源中哪一种适用。
<!--ja-->
内側の帰納段階では、新しい要素 `u`{.Agda} と、局所的な順序でその下にある要素についての仮定 `ihu`{.Agda}、および `Lset γ`{.Agda} の要素で `d`{.Agda} で誕生し基礎となる集合が `u`{.Agda} のものである `c`{.Agda} が与えられる。`c`{.Agda} が主関係について到達可能であることを示すために、任意の前者 `c'`{.Agda} を考える。補助関数 `go`{.Agda} は `Before`{.Agda} の定義を用いて、二つの下降の資源のどちらが使えるかを調べる。
<!--/-->

```agda
        step : (u : New δ) → ((v : New δ) → ⟨ stepIn d .fst v u ⟩♯ → ⟨ Z v ⟩) → ⟨ Z u ⟩
        step u ihu c qc eu = WF.acc λ c' r → rec♯ (WF.Acc♯ c' , WF.isPropAcc♯) (WF.nullAcc♯ c') (go c') r
          where
```

<!--en-->
If `c'`{.Agda} was compared with `c`{.Agda} by an earlier birth, its birth stage lies strictly below that of `c`{.Agda}, so the outer induction hypothesis `ih`{.Agda}, at the birth stage of `c'`{.Agda}, makes `c'`{.Agda} accessible.
<!--zh-->
若 `c'`{.Agda} 与 `c`{.Agda} 是按较早的诞生比较的，则它的诞生层严格低于 `c`{.Agda} 的诞生层，于是外层归纳假设 `ih`{.Agda} 在 `c'`{.Agda} 的诞生层处使 `c'`{.Agda} 可及。
<!--ja-->
`c'`{.Agda} が `c`{.Agda} と、より早い誕生によって比較されたなら、その誕生段階は `c`{.Agda} の誕生段階より真に下にあるので、`c'`{.Agda} の誕生段階での外側の帰納法の仮定 `ih`{.Agda} が `c'`{.Agda} を到達可能にする。
<!--/-->

```agda
          go : (c' : Member) → Before c' c → WF.Acc♯ c'
          go c' (inl h) = ih (bornAt c' .fst) (subst (λ v → bornAt c' .fst ∈ᵗ v) (cong (λ p → p .fst) qc) h)
                            (bornAt c' .snd) c' refl
```

<!--en-->
If the births agree, `c'`{.Agda} is a predecessor in the fixed local order, and the accessibility of `u`{.Agda} supplies the subtree below it. The recursion `ihu`{.Agda} lifts that subtree back to accessibility of `c'`{.Agda} for the main relation. These are the two clauses of the lexicographic relation.
<!--zh-->
若诞生层一致，则 `c'`{.Agda} 是固定的局部序中的前驱，`u`{.Agda} 的可及性提供它之下的子树。递归 `ihu`{.Agda} 把这棵子树提升回 `c'`{.Agda} 对主关系的可及性。这正是字典序关系的两个子句。
<!--ja-->
誕生段階が一致するなら、`c'`{.Agda} は固定した局所的な順序での前者であり、`u`{.Agda} の到達可能性がその下の部分木を与える。再帰 `ihu`{.Agda} がこの部分木を、`c'`{.Agda} の主関係についての到達可能性へ持ち上げる。これが辞書式関係の二つの節である。
<!--/-->

```agda
          go c' (inr (eb , v)) = ihu (c' .fst , hc) below c' qc' refl
            where
```

<!--en-->
The equality of birth stages is first lifted to an equality of packaged members of `γ`{.Agda}, by `packBirth`{.Agda}.
<!--zh-->
诞生层的相等先由 `packBirth`{.Agda} 提升为 `γ`{.Agda} 的包装后元素之间的相等。
<!--ja-->
誕生段階の等式は、まず `packBirth`{.Agda} によって `γ`{.Agda} の包まれた要素の間の等式に持ち上げられる。
<!--/-->

```agda
            qc' : bornAt c' ≡ d
            qc' = packBirth (bornAt c') d (sym eb ∙ cong (λ p → p .fst) qc)
```

<!--en-->
This allows the `UnderAt`{.Agda} comparison to be transported to the fixed index `d`{.Agda}.
<!--zh-->
这样 `UnderAt`{.Agda} 的比较就可以被传输到固定的索引 `d`{.Agda}。
<!--ja-->
これにより `UnderAt`{.Agda} の比較を、固定した添字 `d`{.Agda} へ輸送できる。
<!--/-->

```agda
            moved : UnderAt d c' c
            moved = subst (λ z → UnderAt z c' c) qc' v
```

<!--en-->
The first component of the transported witness certifies that `c'`{.Agda} lies in the successor stage on which the local order is defined.
<!--zh-->
被传输的见证的第一分量证明 `c'`{.Agda} 属于定义局部序的后继层。
<!--ja-->
輸送された証人の第一成分は、`c'`{.Agda} が局所的な順序の定義される後者段階に属することを証明する。
<!--/-->

```agda
            hc : c' .fst ∈ᵗ Lset (sucV δ)
            hc = moved .fst
```

<!--en-->
Reading the transported witness at the aligned certificates gives a comparison from `c'`{.Agda} to `c`{.Agda}. The assumed equality of the underlying sets of `c`{.Agda} and `u`{.Agda} changes the right endpoint to `u`{.Agda}, so the result is a local predecessor of `u`{.Agda}, as the induction hypothesis requires.
<!--zh-->
在对齐的证明处读出被传输的见证，得到从 `c'`{.Agda} 到 `c`{.Agda} 的比较。已假设的 `c`{.Agda} 与 `u`{.Agda} [底层]{.gloss}集合的相等把右端点换成 `u`{.Agda}，于是结果是 `u`{.Agda} 的一个局部前驱，正如归纳假设所要求。
<!--ja-->
輸送された証人を整合させた証明で読み出すと、`c'`{.Agda} から `c`{.Agda} への比較が得られる。仮定した `c`{.Agda} と `u`{.Agda} の基礎となる集合の等式が右端を `u`{.Agda} に変えるので、結果は帰納法の仮定が求めるとおり `u`{.Agda} の局所的な前者である。
<!--/-->

```agda
            below : ⟨ stepIn d .fst (c' .fst , hc) u ⟩♯
            below = subst (λ z → ⟨ stepIn d .fst (c' .fst , hc) z ⟩♯)
              (Σ≡Prop (λ x → (x ∈ Lset (sucV δ)) .fst .snd) eu)
              (under-at δ (stepIn d) (c' .fst) (c .fst) hc (moved .snd .fst) moved)
```

<!--en-->
The inner induction itself is the sheafified induction on the local order at `d`{.Agda}, using its well-foundedness, with the motive `Z`{.Agda} and its nullness `nZ`{.Agda}.
<!--zh-->
内层归纳本身是对 `d`{.Agda} 处局部序的层化归纳，用它的良基性，动机为 `Z`{.Agda}，零化性为 `nZ`{.Agda}。
<!--ja-->
内側の帰納法そのものは `d`{.Agda} での局所的な順序についての層化された帰納法であり、その整礎性を用い、動機は `Z`{.Agda}、その零化性は `nZ`{.Agda} である。
<!--/-->

```agda
        inside : (u : New δ) → ⟨ Z u ⟩
        inside = Sheafified.induction (λ u v → ⟨ stepIn d .fst u v ⟩♯) ℓ (stepIn d .snd .snd .snd .snd) Z nZ step
```

<!--en-->
**Theorem** (`≺-wf`{.Agda}) The relation is well-founded. Every member is accessible by `accByBirth`{.Agda} at its own packaged birth stage.
<!--zh-->
**定理** (`≺-wf`{.Agda}) 这个关系是良基的。每个元素在它自己的包装后诞生层处，由 `accByBirth`{.Agda} 可及。
<!--ja-->
**定理** (`≺-wf`{.Agda}) この関係は整礎である。どの要素も、自分自身の包まれた誕生段階で `accByBirth`{.Agda} により到達可能である。
<!--/-->

```agda
    ≺-wf : WF.WellFounded♯
    ≺-wf a = accByBirth (bornAt a .fst) (bornAt a .snd) a refl
```

<!--en-->
**Construction** (`famOrder`{.Agda}) The relation `famRel`{.Agda} and the four laws proved above are order data on the certified members of `Lset γ`{.Agda}. Birth stages give the primary comparison, and the least-name order of the new members resolves equal births.
<!--zh-->
**构造** (`famOrder`{.Agda}) 关系 `famRel`{.Agda} 与上面证明的四条定律，构成 `Lset γ`{.Agda} 的带证明元素上的次序数据。诞生层给出主要的比较，新元素的最小名字序解决诞生层相等的情形。
<!--ja-->
**構成** (`famOrder`{.Agda}) 関係 `famRel`{.Agda} と、上で証明した四つの法則は、`Lset γ`{.Agda} の証明つきの要素の上の順序のデータをなす。誕生段階が主な比較を与え、新しい要素の最小の名前による順序が、誕生段階の等しい場合を解決する。
<!--/-->

```agda
  famOrder : OrderData (Mem (Lset γ))
  famOrder = famRel , (≺-tri , ≺-irr , ≺-trans , ≺-wf)
```

</div>
</details>

<!--en-->
## Recursion along membership

The module `Family`{.Agda} is a single recursion step: from the orders at all smaller ordinals, it produces the order at `γ`{.Agda}. Membership induction applies this step at every ordinal at once. The step has no separate zero, successor or limit clause; it is the same least-name construction everywhere.
<!--zh-->
## 沿成员关系的递归

模块 `Family`{.Agda} 是单独的一步递归：由所有更小序数处的序，产生 `γ`{.Agda} 处的序。成员关系归纳把这一步同时施加在每个序数上。这一步没有单独的零、后继或极限子句，处处都是同一种按最小名字的构造。
<!--ja-->
## 帰属に沿った再帰

モジュール `Family`{.Agda} は一回の再帰の段階である。より小さなすべての順序数での順序から、`γ`{.Agda} での順序を作る。帰属に関する帰納法は、この段階をすべての順序数に一度に適用する。この段階には零、後者、極限の別々の節はなく、どこでも同じ最小の名前による構成である。
<!--/-->

<!--en-->
**Definition** (`famStep`{.Agda}) At `γ`{.Agda}, `famStep`{.Agda} takes the orders already constructed at every ordinal `δ`{.Agda} in `γ`{.Agda} and returns the order data of `Family.famOrder`{.Agda}. The definition is sealed with `opaque`{.Agda}.
<!--zh-->
**定义** (`famStep`{.Agda}) 在 `γ`{.Agda} 处，`famStep`{.Agda} 接收 `γ`{.Agda} 中每个序数 `δ`{.Agda} 处已构造的序，返回 `Family.famOrder`{.Agda} 的次序数据。定义用 `opaque`{.Agda} 封装。
<!--ja-->
**定義** (`famStep`{.Agda}) `γ`{.Agda} で、`famStep`{.Agda} は `γ`{.Agda} に属するすべての順序数 `δ`{.Agda} ですでに構成された順序を受け取り、`Family.famOrder`{.Agda} の順序のデータを返す。定義は `opaque`{.Agda} で封じてある。
<!--/-->

```agda
opaque
  famStep : (γ : S) → ((δ : S) → δ ∈ᵗ γ → IsOrd δ → OrderData (Mem (Lset δ)))
          → IsOrd γ → OrderData (Mem (Lset γ))
  famStep = Family.famOrder
```

<!--en-->
**Lemma** (`famStep-rel`{.Agda}) The relation of `famStep`{.Agda} is `Family.famRel`{.Agda}, by `refl`{.Agda}. The sealed definition exposes this equation as a lemma, so that consumers can read the relation without unfolding the family order.
<!--zh-->
**引理** (`famStep-rel`{.Agda}) `famStep`{.Agda} 的关系是 `Family.famRel`{.Agda}，由 `refl`{.Agda} 得出。封装的定义把这个等式作为引理公开，使使用者不必展开族的序就能读出关系。
<!--ja-->
**補題** (`famStep-rel`{.Agda}) `famStep`{.Agda} の関係は `Family.famRel`{.Agda} であり、`refl`{.Agda} による。封じた定義はこの等式を補題として公開するので、使う側は族の順序を展開せずに関係を読み取れる。
<!--/-->

```agda
  famStep-rel : (γ : S) (rec : (δ : S) → δ ∈ᵗ γ → IsOrd δ → OrderData (Mem (Lset δ))) (oγ : IsOrd γ)
              → famStep γ rec oγ .fst ≡ Family.famRel γ rec oγ
  famStep-rel γ rec oγ = refl
```

<!--en-->
The recursion produces, at each ordinal `γ`{.Agda}, a function from the proof that `γ`{.Agda} is an ordinal to order data on the certified members of `Lset γ`{.Agda}; the family of these types is `Y`{.Agda}. Order data is an h-set and a sheaf, hence so is `Y γ`{.Agda}, which `∈-rec`{.Agda} requires, by `isSetΠ`{.Agda} and `isSheafΠ`{.Agda}.

`-- perf:` `famStep`{.Agda} is sealed with its read lemma `famStep-rel`{.Agda}, and `Y`{.Agda} is passed explicitly: otherwise comparing the two sides of `orderData-step`{.Agda} unfolds the whole family order (3.7 s).
<!--zh-->
递归在每个序数 `γ`{.Agda} 处产生一个函数：从「`γ`{.Agda} 是序数」的证明到 `Lset γ`{.Agda} 的带证明元素上的次序数据；这些类型构成的族是 `Y`{.Agda}。次序数据是 h-集合，也是[层]{.term-ref #sheaf}，所以 `Y γ`{.Agda} 也是，这是 `∈-rec`{.Agda} 所要求的，由 `isSetΠ`{.Agda} 与 `isSheafΠ`{.Agda} 得出。

`-- perf:` `famStep`{.Agda} 连同它的读取引理 `famStep-rel`{.Agda} 一起封装，`Y`{.Agda} 显式传入：否则比较 `orderData-step`{.Agda} 的两边会展开整个族的序 (3.7 秒)。
<!--ja-->
再帰は各順序数 `γ`{.Agda} で、`γ`{.Agda} が順序数であることの証明から `Lset γ`{.Agda} の証明つきの要素の上の順序のデータへの関数を作る。これらの型の族が `Y`{.Agda} である。順序のデータは h-集合であり層でもあるので、`Y γ`{.Agda} もそうであり、これは `∈-rec`{.Agda} が要求することで、`isSetΠ`{.Agda} と `isSheafΠ`{.Agda} による。

`-- perf:` `famStep`{.Agda} は読み出し補題 `famStep-rel`{.Agda} とともに封じてあり、`Y`{.Agda} は明示的に渡す。そうしないと `orderData-step`{.Agda} の両辺の比較が族の順序全体を展開してしまう (3.7 秒)。
<!--/-->

```agda
private
  Y : S → Type (ℓ-suc (ℓ-suc ℓ))
  Y γ = IsOrd γ → OrderData (Mem (Lset γ))
```

<!--en-->
Order data is an h-set, so the type of functions into it is.
<!--zh-->
次序数据是 h-集合，所以指向它的函数类型也是。
<!--ja-->
順序のデータは h-集合なので、それへの関数の型も h-集合である。
<!--/-->

```agda
  setY : (γ : S) → isSet (Y γ)
  setY γ = isSetΠ λ _ → isSetOrderData
```

<!--en-->
Order data is a sheaf, so the type of functions into it is.
<!--zh-->
次序数据是[层]{.term-ref #sheaf}，所以指向它的函数类型也是。
<!--ja-->
順序のデータは層なので、それへの関数の型も層である。
<!--/-->

```agda
  sheafY : (γ : S) → isSheaf ℓ (Y γ)
  sheafY γ = isSheafΠ λ _ → isSheafOrderData
```

<!--en-->
**Construction** (`orderData`{.Agda}) The order data at every ordinal, by membership recursion with the step `famStep`{.Agda}.
<!--zh-->
**构造** (`orderData`{.Agda}) 每个序数处的次序数据，由以 `famStep`{.Agda} 为步的成员关系递归给出。
<!--ja-->
**構成** (`orderData`{.Agda}) すべての順序数での順序のデータであり、段 `famStep`{.Agda} による帰属に沿った再帰で与えられる。
<!--/-->

```agda
opaque
  orderData : (γ : S) → IsOrd γ → OrderData (Mem (Lset γ))
  orderData = ∈-rec {Y = Y} setY sheafY famStep
```

<!--en-->
**Lemma** (`orderData-step`{.Agda}) The recursion equation: the order data at `γ`{.Agda} is `famStep`{.Agda} applied to the order data at the members of `γ`{.Agda}. It lets later arguments use the birth-first description of the order without unfolding the whole recursion.
<!--zh-->
**引理** (`orderData-step`{.Agda}) 递归方程：`γ`{.Agda} 处的次序数据是 `famStep`{.Agda} 作用于 `γ`{.Agda} 的元素处的次序数据。它使后面的论证可以使用「诞生层优先」的描述，而不必展开整个递归。
<!--ja-->
**補題** (`orderData-step`{.Agda}) 再帰の等式。`γ`{.Agda} での順序のデータは、`γ`{.Agda} の要素での順序のデータに `famStep`{.Agda} を適用したものである。これにより後の議論は、再帰全体を展開せずに、誕生段階を先にする順序の記述を使える。
<!--/-->

```agda
opaque
  unfolding orderData
  orderData-step : (γ : S) → orderData γ ≡ famStep γ (λ δ _ → orderData δ)
  orderData-step = ∈-rec-eq {Y = Y} setY sheafY famStep
```

<!--en-->
**Theorem** (`orderAt`{.Agda}) For every ordinal `γ`{.Agda}, the certified members of `Lset γ`{.Agda} carry a strict well-order. It is the strict well-order of the order data `orderData γ oγ`{.Agda}. It compares birth stages first and, only for equal births, the least names over the common earlier stage. It is a relation on the members of the single stage `Lset γ`{.Agda} in the metatheory, neither a formula of the object language nor one relation on all of `L`{.Agda}.
<!--zh-->
**定理** (`orderAt`{.Agda}) 对每个序数 `γ`{.Agda}，`Lset γ`{.Agda} 的带证明元素带有严格良序。它是次序数据 `orderData γ oγ`{.Agda} 的严格良序。它先比较诞生层，只在诞生层相等时才比较共同前[层]{.term-ref #stage}之上的最小名字。它是元理论中单个[层]{.term-ref #stage} `Lset γ`{.Agda} 的元素上的关系，既不是对象语言的公式，也不是 `L`{.Agda} 整体上的一个关系。
<!--ja-->
**定理** (`orderAt`{.Agda}) すべての順序数 `γ`{.Agda} について、`Lset γ`{.Agda} の証明つきの要素は狭義整列順序をもつ。それは順序のデータ `orderData γ oγ`{.Agda} の狭義整列順序である。まず誕生段階を比較し、誕生段階が等しいときにだけ、共通の前の段階の上での最小の名前を比較する。これはメタ理論における一つの段階 `Lset γ`{.Agda} の要素の上の関係であり、対象言語の論理式でも、`L`{.Agda} 全体の上の一つの関係でもない。
<!--/-->

```agda
orderAt : (γ : S) → IsOrd γ → SWO♯ (Mem (Lset γ))
orderAt γ oγ = order (orderData γ oγ)
```

<!--en-->
## Recap

For every ordinal `γ`{.Agda}, `orderAt γ`{.Agda} is a strict well-order of the certified members of `Lset γ`{.Agda}. The birth stage of a constructible set is the predecessor of the earliest stage containing it (`birth`{.Agda}), and it lies below every ordinal stage containing the set (`birth-in`{.Agda}). Order data, a relation valued in null propositions together with the null proposition `IsSWO`{.Agda}, is an h-set and a sheaf, so membership recursion can define it. An injection pulls an order back (`pullOrder`{.Agda}), and `stepAt`{.Agda} orders the new members of a stage by their least names. The family order of `Family`{.Agda} compares birth stages first and equal births by `stepAt`{.Agda}, and its well-foundedness combines the descent of birth stages with the descent of the local order. Thus the first question is answered by `birth`{.Agda}, the second by `pullOrder`{.Agda} and `stepAt`{.Agda}, and the third by `famStep`{.Agda} and the recursion `orderData`{.Agda}.
<!--zh-->
## 小结

对每个序数 `γ`{.Agda}，`orderAt γ`{.Agda} 是 `Lset γ`{.Agda} 的带证明元素上的严格良序。可构造集合的诞生层是包含它的最早的[层]{.term-ref #stage}的前驱 (`birth`{.Agda})，并且低于每个包含该集合的序数[层]{.term-ref #stage} (`birth-in`{.Agda})。次序数据，即取值于零化命题的关系连同零化命题 `IsSWO`{.Agda}，是 h-集合，也是[层]{.term-ref #sheaf}，所以可以由成员关系递归定义。单射把序拉回 (`pullOrder`{.Agda})，`stepAt`{.Agda} 按最小名字给一个[层]{.term-ref #stage}的新元素排序。`Family`{.Agda} 的族序先比较诞生层，诞生层相等时按 `stepAt`{.Agda} 比较，它的良基性把诞生层的下降与局部序的下降结合起来。于是第一个问题由 `birth`{.Agda} 回答，第二个由 `pullOrder`{.Agda} 与 `stepAt`{.Agda} 回答，第三个由 `famStep`{.Agda} 与递归 `orderData`{.Agda} 回答。
<!--ja-->
## まとめ

すべての順序数 `γ`{.Agda} について、`orderAt γ`{.Agda} は `Lset γ`{.Agda} の証明つきの要素の上の狭義整列順序である。構成可能集合の誕生段階は、それを含む最も早い段階の直前であり (`birth`{.Agda})、その集合を含むどの順序数の段階よりも下にある (`birth-in`{.Agda})。順序のデータ、すなわち零化命題に値をとる関係と零化命題 `IsSWO`{.Agda} の対は h-集合かつ層であり、したがって帰属に沿った再帰で定義できる。単射は順序を引き戻し (`pullOrder`{.Agda})、`stepAt`{.Agda} は段階の新しい要素を最小の名前で順序づける。`Family`{.Agda} の族の順序は、まず誕生段階を比較し、誕生段階が等しければ `stepAt`{.Agda} で比較する。その整礎性は、誕生段階の下降と局所的な順序の下降を組み合わせる。こうして第一の問いには `birth`{.Agda} が、第二の問いには `pullOrder`{.Agda} と `stepAt`{.Agda} が、第三の問いには `famStep`{.Agda} と再帰 `orderData`{.Agda} が答える。
<!--/-->
