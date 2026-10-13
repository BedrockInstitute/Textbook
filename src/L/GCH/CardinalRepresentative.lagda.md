```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Choosing a cardinal representative for an ordinal
<!--zh-->
# 为序数选取基数代表
<!--ja-->
# 順序数の基数代表を選ぶ
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
For each ordinal of the constructible universe, this chapter shows that a cardinal representative exists, as a sheaf existential: an internal cardinal contained in the ordinal, with internal coded injections in both directions between the two (`cardOf`{.Agda}). It is found as the least ordinal into which the given ordinal injects. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.

An ordinal need not be a cardinal, because it may inject into a smaller ordinal. The ordinals into which it injects form a nonempty collection, since it injects into itself, and the least member `μ`{.Agda} of this collection is a cardinal: if `μ`{.Agda} injected into one of its members `δ`{.Agda}, composition would make `δ`{.Agda} a smaller member of the collection. The question is how to find this least member. We search over the small type of indices of the successor of the ordinal, ordered by membership, and ask of each index whether the ordinal injects into the ordinal that it names. We then show that the least such index names a cardinal, contained in the ordinal and injectable in both directions, and assemble the representative.

The search must decide, at each index, whether some smaller index is good. That is a statement about coded injections, which quantify over all constructible sets, so it lives one level above `ℓ`{.Agda}, and no tool of a single level decides it outright. Under the description principle the statement is stable (`stableInjL`{.Agda}), so stable resizing, which the description principle implies, gives it a small copy, and the free excluded middle for propositions with small copies decides it. This is the one place where the description principle `ds`{.Agda} is consumed directly. The imported results on composition of injections come from a chapter that is itself parameterized by both principles.
<!--zh-->
本章对可构造宇宙的每个序数，在层化存在量化的意义下证明存在基数代表：它是包含于该序数的内部基数，并与该序数之间有两个方向的内部编码单射 (`cardOf`{.Agda})。这个代表取为该序数能够单射到的最小序数。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。

序数不一定是基数，因为它可能单射到更小的序数中。它所能单射到的序数构成一个非空的集合，因为它能单射到自身；这个集合的最小成员 `μ`{.Agda} 是基数：若 `μ`{.Agda} 单射到它的某个成员 `δ`{.Agda} 中，复合会使 `δ`{.Agda} 成为该集合中更小的成员。问题是如何找到这个最小成员。我们在该序数的后继的指标所成的小类型上搜索，指标按成员关系定序，并对每个指标询问：该序数是否单射到这个指标所命名的序数中。然后证明最小的这样的指标命名一个基数，它包含于该序数，并且两个方向都有单射，最后装配出代表。

搜索必须在每个指标处判定是否存在更小的好指标。这是关于编码单射的陈述，而编码单射对全体可构造集合量化，所以它位于 `ℓ`{.Agda} 之上一个等级，单一等级上的工具不能直接判定它。在描述原理之下这个陈述是稳定的 (`stableInjL`{.Agda})，所以描述原理所蕴涵的稳定命题降级为它提供小副本，再由对有小副本的命题免费的排中律判定它。这是直接用到描述原理 `ds`{.Agda} 的唯一之处。所导入的关于单射复合的结果，来自一个本身以这两条原理为参数的章节。
<!--ja-->
本章は、構成可能宇宙の各順序数について、層化存在量化の意味で基数代表が存在することを示す。それはその順序数に含まれる内部基数であり、順序数との間に両方向の内部の符号化された単射がある (`cardOf`{.Agda})。この代表は、その順序数が単射する最小の順序数として得られる。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。

順序数は基数であるとは限らない。より小さい順序数への単射をもつことがあるからである。順序数が単射する順序数は空でない集まりをなす。自分自身への単射があるからである。この集まりの最小の要素 `μ`{.Agda} は基数である。`μ`{.Agda} がその要素 `δ`{.Agda} の一つへ単射するなら、合成によって `δ`{.Agda} が集まりのより小さい要素になってしまうからである。問題は、この最小の要素をどう見つけるかである。順序数の後者の添字がなす小さな型の上で、帰属による順序に従って探索し、各添字について、その順序数がその添字の名指す順序数へ単射するかどうかを問う。次に、そのような最小の添字が、順序数に含まれ、両方向に単射をもつ基数を名指すことを示し、代表を組み立てる。

探索は各添字で、より小さな良い添字があるかどうかを判定しなければならない。これは符号化された単射についての主張であり、符号化された単射はすべての構成可能集合について量化するので `ℓ`{.Agda} より一つ上のレベルにあり、一つのレベルの道具だけではそのまま判定できない。記述原理のもとではこの主張は安定なので (`stableInjL`{.Agda})、記述原理が導く安定命題リサイズがその小さな複製を与え、小さな複製をもつ命題についての無償の排中律がそれを判定する。これが記述原理 `ds`{.Agda} が直接消費される唯一の場所である。取り込まれる単射の合成についての結果は、それ自身がこの二つの原理を引数にとる章から来る。
<!--/-->

```agda
module L.GCH.CardinalRepresentative {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( hProp♯; ⟨_⟩♯; null∥∥♯; ∥_∥♯[_]; ∣_∣♯; bind♯; squash♯; stable→null )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( sucV )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; IsOrd )
open import L.Ordinal {ℓ} Ω♯r using ( mem-ord; suc-ord )
open import L.Ordinal.Linear {ℓ} Ω♯r using ( Tri; ord-tri )
open import L.Cardinal {ℓ} Ω♯r using ( InjL; IsCardinalL; module LeastCardInjL )
open import L.WellOrder.Base {ℓ} using ( IsLeast; module SWO♯ )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯r using ( leastExistsˢ )
open import V.Description using ( Description→StableResizing )
open import Base.InternalClassical using ( hasSize )
open import L.InjectionComposition {ℓ} ds Ω♯r using ( inclusion-coded; injl-trans; stableInjL )
```

<!--en-->
## Constructible ordinals

An element of `S`{.Agda} is a set of the hierarchy together with a proof that it is constructible, and `α .fst`{.Agda} is the underlying set of `α`{.Agda}. An ordinal of `L` is an element of `S`{.Agda} whose underlying set satisfies `IsOrd`{.Agda}. Membership between underlying sets in the hierarchy has the underlying type `_∈ᵗ_`{.Agda}, while a quantifier over `S`{.Agda} ranges only over constructible sets.
<!--zh-->
## 可构造序数

`S`{.Agda} 的元素是层级的一个集合，连同它可构造的证明，`α .fst`{.Agda} 是 `α`{.Agda} 的底层集合。`L` 的序数是 `S`{.Agda} 中底层集合满足 `IsOrd`{.Agda} 的元素。层级中底层集合之间的成员关系有底层类型 `_∈ᵗ_`{.Agda}，而对 `S`{.Agda} 的量词只取遍可构造集合。
<!--ja-->
## 構成可能な順序数

`S`{.Agda} の要素は、階層の集合と、それが構成可能であることの証明の組であり、`α .fst`{.Agda} は `α`{.Agda} の基礎となる集合である。`L` の順序数は、基礎となる集合が `IsOrd`{.Agda} を満たす `S`{.Agda} の要素である。階層での基礎となる集合の間の帰属関係は基礎型 `_∈ᵗ_`{.Agda} をもち、`S`{.Agda} に対する量化子は構成可能集合だけを走る。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
## Searching for the least ordinal

Fix an ordinal `α`{.Agda}. The module `Search`{.Agda} takes `α`{.Agda} and the proof `oα`{.Agda} that its underlying set is an ordinal. Its search space is the small type of indices of the successor of `α`{.Agda}, which names every member of `α`{.Agda} together with `α`{.Agda} itself. An index is good when `α`{.Agda} injects into the ordinal it names. The search finds a least good index with respect to the order by membership.
<!--zh-->
## 搜索最小序数

固定一个序数 `α`{.Agda}。模块 `Search`{.Agda} 取 `α`{.Agda} 和证明其底层集合是序数的 `oα`{.Agda}。它的搜索空间是 `α`{.Agda} 的后继的指标所成的小类型，这些指标命名 `α`{.Agda} 的每个成员以及 `α`{.Agda} 自身。当 `α`{.Agda} 单射到某个指标所命名的序数中时，这个指标是好的。搜索相对于成员关系所定的序，找出一个最小的好指标。
<!--ja-->
## 最小の順序数を探す

順序数 `α`{.Agda} を固定する。モジュール `Search`{.Agda} は `α`{.Agda} と、その基礎となる集合が順序数であることの証明 `oα`{.Agda} をとる。探索空間は `α`{.Agda} の後者の添字がなす小さな型であり、`α`{.Agda} のすべての要素と `α`{.Agda} 自身を名指す。`α`{.Agda} がある添字の名指す順序数へ単射するとき、その添字は良いという。探索は、帰属による順序に関して最小の良い添字を見つける。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Search (α : S) (oα : IsOrd (α .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The search space and its order come from the chapter on cardinals. The module `LeastCardInjL`{.Agda} provides the proof `hSucα`{.Agda} that the successor of `α`{.Agda} is constructible, the index `self`{.Agda} that names `α`{.Agda} with the equation `self-eq`{.Agda}, the strict well-order `w`{.Agda} on indices and its description `w-lt`{.Agda} by membership.
<!--zh-->
搜索空间及其上的序来自关于基数的那一章。模块 `LeastCardInjL`{.Agda} 提供 `α`{.Agda} 的后继可构造的证明 `hSucα`{.Agda}，命名 `α`{.Agda} 的指标 `self`{.Agda} 及等式 `self-eq`{.Agda}，指标上的严格良序 `w`{.Agda}，以及它由成员关系给出的描述 `w-lt`{.Agda}。
<!--ja-->
探索空間とその順序は、基数についての章から来る。モジュール `LeastCardInjL`{.Agda} は、`α`{.Agda} の後者が構成可能であることの証明 `hSucα`{.Agda}、`α`{.Agda} を名指す添字 `self`{.Agda} と等式 `self-eq`{.Agda}、添字の上の狭義整列順序 `w`{.Agda}、およびその帰属による記述 `w-lt`{.Agda} を与える。
<!--/-->

```agda
  module LC = LeastCardInjL α oα using ( hSucα; self; self-eq; w; w-lt )
```

<!--en-->
**Construction** (`T`{.Agda} `oT`{.Agda})

- `T`{.Agda} is the set-theoretic successor of the underlying set of `α`{.Agda}. Its members are the members of `α`{.Agda} and `α`{.Agda} itself.
- `oT`{.Agda} says that `T`{.Agda} is an ordinal, by `suc-ord`{.Agda}.
<!--zh-->
**构造** (`T`{.Agda} `oT`{.Agda})

- `T`{.Agda} 是 `α`{.Agda} 的底层集合的集合论后继，它的成员是 `α`{.Agda} 的成员以及 `α`{.Agda} 自身。
- `oT`{.Agda} 说 `T`{.Agda} 是序数，由 `suc-ord`{.Agda} 给出。
<!--ja-->
**構成** (`T`{.Agda} `oT`{.Agda})

- `T`{.Agda} は `α`{.Agda} の基礎となる集合の集合論的な後者であり、その要素は `α`{.Agda} の要素と `α`{.Agda} 自身である。
- `oT`{.Agda} は `T`{.Agda} が順序数であることを述べる。これは `suc-ord`{.Agda} による。
<!--/-->

```agda
  T : V♯
  T = sucV (α .fst)

  oT : IsOrd T
  oT = suc-ord oα
```

<!--en-->
**Lemma** (`hT`{.Agda}) The set `T`{.Agda} is constructible. This is `hSucα`{.Agda}, kept `opaque`{.Agda} so that later proofs use only its statement.
<!--zh-->
**引理** (`hT`{.Agda}) 集合 `T`{.Agda} 是可构造的。这就是 `hSucα`{.Agda}，它被 `opaque`{.Agda} 封住，使之后的证明只使用它的陈述。
<!--ja-->
**補題** (`hT`{.Agda}) 集合 `T`{.Agda} は構成可能である。これは `hSucα`{.Agda} であり、`opaque`{.Agda} で封じられ、以後の証明はその主張だけを使う。
<!--/-->

```agda
  opaque
    hT : ⟨ isL T ⟩
    hT = LC.hSucα
```

<!--en-->
**Construction** (`upL`{.Agda}) An index `b`{.Agda} names a member of `T`{.Agda}. Since `T`{.Agda} is constructible and `L` is transitive (`isL-trans`{.Agda}), that member is constructible, and `upL b`{.Agda} is the corresponding element of `S`{.Agda}.
<!--zh-->
**构造** (`upL`{.Agda}) 指标 `b`{.Agda} 命名 `T`{.Agda} 的一个成员。因为 `T`{.Agda} 可构造，且 `L` 是传递的 (`isL-trans`{.Agda})，这个成员也是可构造的，`upL b`{.Agda} 就是 `S`{.Agda} 中相应的元素。
<!--ja-->
**構成** (`upL`{.Agda}) 添字 `b`{.Agda} は `T`{.Agda} の要素を名指す。`T`{.Agda} は構成可能で、`L` は推移的である (`isL-trans`{.Agda})。したがってその要素も構成可能であり、`upL b`{.Agda} は `S`{.Agda} の対応する要素である。
<!--/-->

```agda
  upL : ⟪ T ⟫ → S
  upL b = ⟪ T ⟫↪ b , isL-trans (member T b) hT
```

<!--en-->
**Definition** (`Good`{.Agda}) The index `b`{.Agda} is good when `InjL α (upL b)`{.Agda} holds: some coded injection leads from `α`{.Agda} into the ordinal that `b`{.Agda} names. The statement is a sheaf existential, so it is a proposition and a null proposition. Packaged with these two facts, `squash♯`{.Agda} and `null∥∥♯`{.Agda}, it is a truth value of `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}, which is what the least-element search takes as a predicate.
<!--zh-->
**定义** (`Good`{.Agda}) 当 `InjL α (upL b)`{.Agda} 成立时，指标 `b`{.Agda} 是好的：存在一个编码单射，从 `α`{.Agda} 通向 `b`{.Agda} 所命名的序数。这个陈述是层化存在量化，所以它是命题，也是零化命题。连同这两个事实 `squash♯`{.Agda} 与 `null∥∥♯`{.Agda} 一起打包，它就是 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的一个真值，这正是极小元搜索作为谓词所取的东西。
<!--ja-->
**定義** (`Good`{.Agda}) 添字 `b`{.Agda} が良いとは、`InjL α (upL b)`{.Agda} が成り立つこと、すなわち `α`{.Agda} から `b`{.Agda} の名指す順序数への符号化された単射がある、ということである。この主張は層化存在量化なので、命題であり零化命題でもある。この二つの事実 `squash♯`{.Agda} と `null∥∥♯`{.Agda} とあわせてまとめると、それは `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の真理値になり、これが最小要素の探索が述語としてとるものである。
<!--/-->

```agda
  Good : ⟪ T ⟫ → hProp♯ ℓ (ℓ-suc ℓ)
  Good b = (InjL α (upL b) , squash♯) , null∥∥♯ _
```

<!--en-->
**Lemma** (`selfGood`{.Agda}) The index `self`{.Agda} is good: `α`{.Agda} injects into itself. The inclusion of `α`{.Agda} in itself is coded by `inclusion-coded`{.Agda}, and we transport along the equation `selfS`{.Agda} between the element named by `self`{.Agda} and `α`{.Agda}. The equation holds because their underlying sets agree by `self-eq`{.Agda} and constructibility is a proposition.
<!--zh-->
**引理** (`selfGood`{.Agda}) 指标 `self`{.Agda} 是好的：`α`{.Agda} 单射到自身。`α`{.Agda} 到自身的包含由 `inclusion-coded`{.Agda} 编码，再沿 `self`{.Agda} 所命名的元素与 `α`{.Agda} 之间的等式 `selfS`{.Agda} 传输。该等式成立，是因为它们的底层集合由 `self-eq`{.Agda} 一致，而可构造性是命题。
<!--ja-->
**補題** (`selfGood`{.Agda}) 添字 `self`{.Agda} は良い。`α`{.Agda} は自分自身へ単射する。`α`{.Agda} の自分自身への包含を `inclusion-coded`{.Agda} で符号化し、`self`{.Agda} が名指す要素と `α`{.Agda} の間の等式 `selfS`{.Agda} に沿って輸送する。この等式が成り立つのは、基礎となる集合が `self-eq`{.Agda} により一致し、構成可能性が命題だからである。
<!--/-->

```agda
  selfGood : ⟨ Good LC.self ⟩♯
  selfGood = subst (InjL α) (sym selfS) (inclusion-coded α α (λ z z∈α → z∈α))
    where
    selfS : upL LC.self ≡ α
    selfS = Σ≡Prop (λ x → (isL x) .snd) LC.self-eq
```

<!--en-->
**Lemma** (`nonempty`{.Agda}) Some index is good, in the sheaf existential. The witness is `self`{.Agda}, with the proof `selfGood`{.Agda}.
<!--zh-->
**引理** (`nonempty`{.Agda}) 在层化存在量化的意义下，某个指标是好的。见证是 `self`{.Agda}，证明是 `selfGood`{.Agda}。
<!--ja-->
**補題** (`nonempty`{.Agda}) 層化存在量化の意味で、ある添字は良い。証人は `self`{.Agda}、証明は `selfGood`{.Agda} である。
<!--/-->

```agda
  nonempty : ∥ Σ[ b ∶ ⟪ T ⟫ ] ⟨ Good b ⟩♯ ∥♯[ ℓ ]
  nonempty = ∣ LC.self , selfGood ∣♯
```

<!--en-->
**Lemma** (`goodCopy`{.Agda}) Under the description principle, goodness has small copies. An internal injection is stable (`stableInjL`{.Agda}), and stable resizing, which the description principle implies (`Description→StableResizing`{.Agda}), gives a stable proposition at level `ℓ-suc ℓ`{.Agda} a copy at level `ℓ`{.Agda}.
<!--zh-->
**引理** (`goodCopy`{.Agda}) 在描述原理之下，好性有小副本。内部单射是稳定的 (`stableInjL`{.Agda})，而描述原理所蕴涵的稳定命题降级 (`Description→StableResizing`{.Agda}) 为等级 `ℓ-suc ℓ`{.Agda} 上的稳定命题提供等级 `ℓ`{.Agda} 上的副本。
<!--ja-->
**補題** (`goodCopy`{.Agda}) 記述原理のもとで、良さは小さな複製をもつ。内部の単射は安定であり (`stableInjL`{.Agda})、記述原理が導く安定命題リサイズ (`Description→StableResizing`{.Agda}) は、レベル `ℓ-suc ℓ`{.Agda} の安定な命題にレベル `ℓ`{.Agda} の複製を与える。
<!--/-->

```agda
  goodCopy : (b : ⟪ T ⟫) → hasSize ℓ (Good b .fst)
  goodCopy b = Description→StableResizing ds (Good b .fst)
    (stable→null (ℓ-suc ℓ) (Good b .fst) (stableInjL α (upL b)))
```

<!--en-->
**Lemma** (`least`{.Agda}) A good index that is least for the order `w`{.Agda} exists, in the sheaf existential. Least means that it is good and no good index is below it. The theorem `leastExistsˢ`{.Agda} gives this from three inputs: a small presentation of the search space, small copies of the predicate, and the nonempty collection of good indices. The search space `⟪ T ⟫`{.Agda} is itself small, presented by `idEquiv`{.Agda}.
<!--zh-->
**引理** (`least`{.Agda}) 在层化存在量化的意义下，存在一个对序 `w`{.Agda} 最小的好指标。最小的意思是它是好的，并且没有好指标在它之下。定理 `leastExistsˢ`{.Agda} 由三项输入给出这一结论：搜索空间的小呈现、谓词的小副本，以及好指标的非空集合。搜索空间 `⟪ T ⟫`{.Agda} 本身就是小的，由 `idEquiv`{.Agda} 呈现。
<!--ja-->
**補題** (`least`{.Agda}) 層化存在量化の意味で、順序 `w`{.Agda} に関して最小の良い添字が存在する。最小とは、良く、かつそれより下に良い添字がないことである。定理 `leastExistsˢ`{.Agda} は三つの入力からこれを与える。探索空間の小さな提示、述語の小さな複製、良い添字の空でない集まりである。探索空間 `⟪ T ⟫`{.Agda} はそれ自身小さく、`idEquiv`{.Agda} で提示される。
<!--/-->

```agda
  open import Cubical.Foundations.Equiv using ( idEquiv )

  least : ∥ Σ[ b ∶ ⟪ T ⟫ ] IsLeast LC.w Good b ∥♯[ ℓ ]
  least = leastExistsˢ LC.w (idEquiv ⟪ T ⟫)
```

<!--en-->
The remaining inputs are the small copies `goodCopy`{.Agda} and the proof `nonempty`{.Agda}. With the copies, the question asked at each index, whether a smaller index is good, has a small copy, and the search decides it by the free excluded middle for such propositions.
<!--zh-->
其余的输入是小副本 `goodCopy`{.Agda} 与证明 `nonempty`{.Agda}。有了这些副本，搜索在每个指标处所问的「是否有更小的好指标」就有小副本，于是搜索用对这类命题免费的排中律判定它。
<!--ja-->
残りの入力は小さな複製 `goodCopy`{.Agda} と証明 `nonempty`{.Agda} である。複製があれば、各添字で問われる「より小さい良い添字があるか」という問いは小さな複製をもち、探索はそのような命題についての無償の排中律でそれを判定する。
<!--/-->

```agda
    Good goodCopy nonempty
```

<!--en-->
Now fix an index `m`{.Agda} and a proof `lm`{.Agda} that it is least among the good indices. The submodule `At`{.Agda} derives the properties of the ordinal `μ`{.Agda} that `m`{.Agda} names. It shows that `μ`{.Agda} is an ordinal, that `α`{.Agda} injects into `μ`{.Agda}, that `μ`{.Agda} is a cardinal, and that `μ`{.Agda} is contained in `α`{.Agda} with an injection back.
<!--zh-->
现在固定一个指标 `m`{.Agda} 和它在好指标中最小的证明 `lm`{.Agda}。子模块 `At`{.Agda} 推出 `m`{.Agda} 所命名的序数 `μ`{.Agda} 的各条性质：`μ`{.Agda} 是序数，`α`{.Agda} 单射到 `μ`{.Agda} 中，`μ`{.Agda} 是基数，并且 `μ`{.Agda} 包含于 `α`{.Agda}，还有一个单射回去。
<!--ja-->
ここで、添字 `m`{.Agda} と、それが良い添字の中で最小であることの証明 `lm`{.Agda} を固定する。部分モジュール `At`{.Agda} は、`m`{.Agda} が名指す順序数 `μ`{.Agda} の性質を導く。`μ`{.Agda} が順序数であること、`α`{.Agda} が `μ`{.Agda} へ単射すること、`μ`{.Agda} が基数であること、そして `μ`{.Agda} が `α`{.Agda} に含まれ、逆向きの単射もあることを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module At (m : ⟪ T ⟫) (lm : IsLeast LC.w Good m) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`μ`{.Agda}) The ordinal named by `m`{.Agda}, as an element of `S`{.Agda}, is `upL m`{.Agda}.
<!--zh-->
**构造** (`μ`{.Agda}) `m`{.Agda} 所命名的序数，作为 `S`{.Agda} 的元素，是 `upL m`{.Agda}。
<!--ja-->
**構成** (`μ`{.Agda}) `m`{.Agda} が名指す順序数は、`S`{.Agda} の要素として `upL m`{.Agda} である。
<!--/-->

```agda
    μ : S
    μ = upL m
```

<!--en-->
**Lemma** (`μ∈T`{.Agda}) The set `μ`{.Agda} is a member of `T`{.Agda}, by the membership record `member`{.Agda} of the presentation of `T`{.Agda}.
<!--zh-->
**引理** (`μ∈T`{.Agda}) 集合 `μ`{.Agda} 是 `T`{.Agda} 的成员，这由 `T`{.Agda} 的呈现的成员关系记录 `member`{.Agda} 给出。
<!--ja-->
**補題** (`μ∈T`{.Agda}) 集合 `μ`{.Agda} は `T`{.Agda} の要素である。これは `T`{.Agda} の提示の帰属の記録 `member`{.Agda} による。
<!--/-->

```agda
    μ∈T : μ .fst ∈ᵗ T
    μ∈T = member T m
```

<!--en-->
**Lemma** (`oμ`{.Agda}) The set `μ`{.Agda} is an ordinal, since a member of the ordinal `T`{.Agda} is one, by `mem-ord`{.Agda}.
<!--zh-->
**引理** (`oμ`{.Agda}) 集合 `μ`{.Agda} 是序数，因为序数 `T`{.Agda} 的成员是序数，这由 `mem-ord`{.Agda} 给出。
<!--ja-->
**補題** (`oμ`{.Agda}) 集合 `μ`{.Agda} は順序数である。順序数 `T`{.Agda} の要素は順序数であり、これは `mem-ord`{.Agda} による。
<!--/-->

```agda
    oμ : IsOrd (μ .fst)
    oμ = mem-ord {A = T} oT (μ .fst) μ∈T
```

<!--en-->
**Lemma** (`α↪μ`{.Agda}) The ordinal `α`{.Agda} injects into `μ`{.Agda}, because `m`{.Agda} is good. This is the first component of `lm`{.Agda}.
<!--zh-->
**引理** (`α↪μ`{.Agda}) 序数 `α`{.Agda} 单射到 `μ`{.Agda} 中，因为 `m`{.Agda} 是好的。这是 `lm`{.Agda} 的第一分量。
<!--ja-->
**補題** (`α↪μ`{.Agda}) 順序数 `α`{.Agda} は `μ`{.Agda} へ単射する。`m`{.Agda} が良いからである。これは `lm`{.Agda} の第一成分である。
<!--/-->

```agda
    α↪μ : InjL α μ
    α↪μ = lm .fst
```

<!--en-->
**Lemma** (`cardμ`{.Agda}) The ordinal `μ`{.Agda} is a cardinal. Let `δ`{.Agda} be a member of `μ`{.Agda} and suppose `μ`{.Agda} injects into `δ`{.Agda}. We shall show that the index of `δ`{.Agda} is good and below `m`{.Agda}, which the leastness of `m`{.Agda}, the second component of `lm`{.Agda}, forbids. First, `δ`{.Agda} is a member of `T`{.Agda}, because `T`{.Agda} is an ordinal and so transitive.
<!--zh-->
**引理** (`cardμ`{.Agda}) 序数 `μ`{.Agda} 是基数。设 `δ`{.Agda} 是 `μ`{.Agda} 的成员，并设 `μ`{.Agda} 单射到 `δ`{.Agda} 中。我们要证明 `δ`{.Agda} 的指标是好的，并且在 `m`{.Agda} 之下，而这是 `m`{.Agda} 的最小性，即 `lm`{.Agda} 的第二分量，所禁止的。首先，`δ`{.Agda} 是 `T`{.Agda} 的成员，因为 `T`{.Agda} 是序数，从而是传递的。
<!--ja-->
**補題** (`cardμ`{.Agda}) 順序数 `μ`{.Agda} は基数である。`δ`{.Agda} を `μ`{.Agda} の要素とし、`μ`{.Agda} が `δ`{.Agda} へ単射すると仮定する。`δ`{.Agda} の添字が良く、かつ `m`{.Agda} より下にあることを示す。これは `m`{.Agda} の最小性、すなわち `lm`{.Agda} の第二成分が禁じることである。まず、`T`{.Agda} は順序数で推移的なので、`δ`{.Agda} は `T`{.Agda} の要素である。
<!--/-->

```agda
    cardμ : IsCardinalL μ
    cardμ δ δ∈μ μ↪δ = lm .snd b bGood b<m
      where
      δ∈T : δ .fst ∈ᵗ T
      δ∈T = oT .fst δ∈μ μ∈T
```

<!--en-->
Since `δ`{.Agda} is a member of `T`{.Agda}, it has an index `b`{.Agda}, found in the fibre of the presentation by `∈-asFiber`{.Agda}, with the equation `bδ`{.Agda} between the member that `b`{.Agda} names and `δ`{.Agda}.
<!--zh-->
因为 `δ`{.Agda} 是 `T`{.Agda} 的成员，它有一个指标 `b`{.Agda}，由 `∈-asFiber`{.Agda} 在呈现的纤维中找到，并带有等式 `bδ`{.Agda}，说明 `b`{.Agda} 所命名的成员就是 `δ`{.Agda}。
<!--ja-->
`δ`{.Agda} は `T`{.Agda} の要素なので、提示のファイバーに `∈-asFiber`{.Agda} で見つかる添字 `b`{.Agda} をもち、`b`{.Agda} が名指す要素が `δ`{.Agda} であることを述べる等式 `bδ`{.Agda} が付く。
<!--/-->

```agda
      b : ⟪ T ⟫
      b = ∈-asFiber δ∈T .fst
      bδ : ⟪ T ⟫↪ b ≡ δ .fst
      bδ = ∈-asFiber δ∈T .snd
```

<!--en-->
The index `b`{.Agda} is good. The element `upL b`{.Agda} equals `δ`{.Agda}, because their underlying sets agree and constructibility is a proposition. The composite of `α↪μ`{.Agda} and `μ↪δ`{.Agda} is a coded injection of `α`{.Agda} into `δ`{.Agda}, by `injl-trans`{.Agda}, and we transport it along that equation.
<!--zh-->
指标 `b`{.Agda} 是好的。元素 `upL b`{.Agda} 等于 `δ`{.Agda}，因为它们的底层集合一致，而可构造性是命题。`α↪μ`{.Agda} 与 `μ↪δ`{.Agda} 的复合，由 `injl-trans`{.Agda}，是 `α`{.Agda} 到 `δ`{.Agda} 的编码单射，我们再沿这个等式传输它。
<!--ja-->
添字 `b`{.Agda} は良い。`upL b`{.Agda} は `δ`{.Agda} に等しい。基礎となる集合が一致し、構成可能性が命題だからである。`α↪μ`{.Agda} と `μ↪δ`{.Agda} の合成は、`injl-trans`{.Agda} により `α`{.Agda} から `δ`{.Agda} への符号化された単射であり、それをこの等式に沿って輸送する。
<!--/-->

```agda
      bS : upL b ≡ δ
      bS = Σ≡Prop (λ x → (isL x) .snd) bδ
      bGood : ⟨ Good b ⟩♯
      bGood = subst (InjL α) (sym bS) (injl-trans α μ δ α↪μ μ↪δ)
```

<!--en-->
The index `b`{.Agda} is below `m`{.Agda}. By `w-lt`{.Agda}, being below `m`{.Agda} in the order `w`{.Agda} is the same type as membership of the named sets, and `δ`{.Agda} is a member of `μ`{.Agda}. Hence `lm`{.Agda} refutes the situation, and `μ`{.Agda} admits no injection into any of its members.
<!--zh-->
指标 `b`{.Agda} 在 `m`{.Agda} 之下。由 `w-lt`{.Agda}，在序 `w`{.Agda} 中位于 `m`{.Agda} 之下与所命名集合的成员关系是同一个类型，而 `δ`{.Agda} 是 `μ`{.Agda} 的成员。于是 `lm`{.Agda} 否定了这种情形，`μ`{.Agda} 不单射到它的任何成员中。
<!--ja-->
添字 `b`{.Agda} は `m`{.Agda} より下にある。`w-lt`{.Agda} により、順序 `w`{.Agda} で `m`{.Agda} より下にあることは、名指された集合の帰属と同じ型であり、`δ`{.Agda} は `μ`{.Agda} の要素である。したがって `lm`{.Agda} がこの状況を反駁し、`μ`{.Agda} はその要素のどれにも単射しない。
<!--/-->

```agda
      b<m : let module W = SWO♯ LC.w in b W.<∙ m
      b<m = transport (λ i → sym (LC.w-lt b m) i)
              (subst (λ z → z ∈ᵗ μ .fst) (sym bδ) δ∈μ)
```

<!--en-->
**Lemma** (`μ⊆α`{.Agda}) Every member of `μ`{.Agda} is a member of `α`{.Agda}, once we know how `μ`{.Agda} compares with `α`{.Agda}. The type `Tri`{.Agda} lists the three possibilities: `μ`{.Agda} belongs to `α`{.Agda}, the two are equal, or `α`{.Agda} belongs to `μ`{.Agda}. If `μ`{.Agda} belongs to `α`{.Agda}, a member `z`{.Agda} of `μ`{.Agda} is a member of `α`{.Agda} because the ordinal `α`{.Agda} is transitive.
<!--zh-->
**引理** (`μ⊆α`{.Agda}) 只要知道 `μ`{.Agda} 与 `α`{.Agda} 如何比较，`μ`{.Agda} 的每个成员就是 `α`{.Agda} 的成员。类型 `Tri`{.Agda} 列出三种可能：`μ`{.Agda} 属于 `α`{.Agda}，二者相等，或 `α`{.Agda} 属于 `μ`{.Agda}。若 `μ`{.Agda} 属于 `α`{.Agda}，则 `μ`{.Agda} 的成员 `z`{.Agda} 是 `α`{.Agda} 的成员，因为序数 `α`{.Agda} 是传递的。
<!--ja-->
**補題** (`μ⊆α`{.Agda}) `μ`{.Agda} が `α`{.Agda} とどう比較されるかが分かれば、`μ`{.Agda} のすべての要素は `α`{.Agda} の要素である。型 `Tri`{.Agda} は三つの可能性を並べる。`μ`{.Agda} が `α`{.Agda} に属するか、二つが等しいか、`α`{.Agda} が `μ`{.Agda} に属するかである。`μ`{.Agda} が `α`{.Agda} に属するなら、順序数 `α`{.Agda} が推移的なので、`μ`{.Agda} の要素 `z`{.Agda} は `α`{.Agda} の要素である。
<!--/-->

```agda
    μ⊆α : Tri (μ .fst) (α .fst) → (z : V♯) → z ∈ᵗ μ .fst → z ∈ᵗ α .fst
    μ⊆α (inl μ∈α)       z z∈μ = oα .fst z∈μ μ∈α
```

<!--en-->
If `μ`{.Agda} and `α`{.Agda} are equal, the membership of `z`{.Agda} transports along the equality.
<!--zh-->
若 `μ`{.Agda} 与 `α`{.Agda} 相等，则 `z`{.Agda} 的成员关系沿这个相等传输。
<!--ja-->
`μ`{.Agda} と `α`{.Agda} が等しいなら、`z`{.Agda} の帰属はその等式に沿って輸送される。
<!--/-->

```agda
    μ⊆α (inr (inl e))   z z∈μ = subst (λ v → z ∈ᵗ v) e z∈μ
```

<!--en-->
The third possibility, `α`{.Agda} belonging to `μ`{.Agda}, cannot occur. The index `self`{.Agda} of `α`{.Agda} is good by `selfGood`{.Agda}, and it is below `m`{.Agda}, because `w-lt`{.Agda} turns the membership of `α`{.Agda} in `μ`{.Agda} into the comparison of indices. This contradicts the leastness of `m`{.Agda}, and `⊥₀-rec`{.Agda} concludes anything.
<!--zh-->
第三种可能，即 `α`{.Agda} 属于 `μ`{.Agda}，不会发生。`α`{.Agda} 的指标 `self`{.Agda} 由 `selfGood`{.Agda} 是好的，而且它在 `m`{.Agda} 之下，因为 `w-lt`{.Agda} 把 `α`{.Agda} 属于 `μ`{.Agda} 变成指标的比较。这与 `m`{.Agda} 的最小性矛盾，`⊥₀-rec`{.Agda} 由此得出任何结论。
<!--ja-->
三番目の可能性、つまり `α`{.Agda} が `μ`{.Agda} に属する場合は起こらない。`α`{.Agda} の添字 `self`{.Agda} は `selfGood`{.Agda} により良く、`w-lt`{.Agda} が `α`{.Agda} の `μ`{.Agda} への帰属を添字の比較に変えるので、`m`{.Agda} より下にある。これは `m`{.Agda} の最小性に矛盾し、`⊥₀-rec`{.Agda} は任意の結論を導く。
<!--/-->

```agda
    μ⊆α (inr (inr α∈μ)) z z∈μ =
      ⊥₀-rec (lm .snd LC.self selfGood
        (transport (λ i → sym (LC.w-lt LC.self m) i)
          (subst (λ v → v ∈ᵗ μ .fst) (sym LC.self-eq) α∈μ)))
```

<!--en-->
**Lemma** (`μ↪α`{.Agda}) The ordinal `μ`{.Agda} injects back into `α`{.Agda}, once the comparison is known. The inclusion `μ⊆α t`{.Agda} is coded by `inclusion-coded`{.Agda}.
<!--zh-->
**引理** (`μ↪α`{.Agda}) 只要知道了比较结果，序数 `μ`{.Agda} 就单射回 `α`{.Agda}。包含 `μ⊆α t`{.Agda} 由 `inclusion-coded`{.Agda} 编码。
<!--ja-->
**補題** (`μ↪α`{.Agda}) 比較の結果が分かれば、順序数 `μ`{.Agda} は `α`{.Agda} へ単射して戻る。包含 `μ⊆α t`{.Agda} は `inclusion-coded`{.Agda} で符号化される。
<!--/-->

```agda
    μ↪α : Tri (μ .fst) (α .fst) → InjL μ α
    μ↪α t = inclusion-coded μ α (μ⊆α t)
```

</div>
</details>

</div>
</details>

<!--en-->
## Assembling the representative

Fix an ordinal `α`{.Agda}. The representative `μ`{.Agda} is a constructible set whose underlying set is an ordinal and which is a cardinal. It is contained in `α`{.Agda}, in the sense that every member of `μ`{.Agda} is a member of `α`{.Agda}. And coded injections lead from `α`{.Agda} into `μ`{.Agda} and back. The statement is a sheaf existential, since the representative is found only as a least element of a sheaf existential.

**Theorem** (`cardOf`{.Agda}) For every ordinal `α`{.Agda} there is a cardinal representative `μ`{.Agda}, in the sheaf existential, with the five properties below. The first three conjuncts say that the underlying set of `μ`{.Agda} is an ordinal, that `μ`{.Agda} is a cardinal, and that the members of `μ`{.Agda} are members of `α`{.Agda}.
<!--zh-->
## 装配代表

固定序数 `α`{.Agda}。代表 `μ`{.Agda} 是一个可构造集合，其底层集合是序数，并且它是基数。它包含于 `α`{.Agda}，意思是 `μ`{.Agda} 的每个成员都是 `α`{.Agda} 的成员。并且有编码单射从 `α`{.Agda} 通向 `μ`{.Agda}，也从 `μ`{.Agda} 通回。这个陈述是层化存在量化，因为代表只是作为一个层化存在量化的最小元素被找到的。

**定理** (`cardOf`{.Agda}) 对每个序数 `α`{.Agda}，在层化存在量化的意义下存在基数代表 `μ`{.Agda}，具有下面五条性质。前三个合取支说：`μ`{.Agda} 的底层集合是序数，`μ`{.Agda} 是基数，`μ`{.Agda} 的成员都是 `α`{.Agda} 的成员。
<!--ja-->
## 代表を組み立てる

順序数 `α`{.Agda} を固定する。代表 `μ`{.Agda} は、基礎となる集合が順序数であり、基数である構成可能集合である。それは `α`{.Agda} に含まれる。すなわち `μ`{.Agda} のすべての要素は `α`{.Agda} の要素である。そして符号化された単射が `α`{.Agda} から `μ`{.Agda} へ、また `μ`{.Agda} から戻る向きにある。代表は層化存在量化の最小要素として見つかるだけなので、この主張は層化存在量化である。

**定理** (`cardOf`{.Agda}) すべての順序数 `α`{.Agda} について、層化存在量化の意味で、以下の五つの性質をもつ基数代表 `μ`{.Agda} が存在する。最初の三つの連言肢は、`μ`{.Agda} の基礎となる集合が順序数であること、`μ`{.Agda} が基数であること、`μ`{.Agda} の要素が `α`{.Agda} の要素であることを述べる。
<!--/-->

```agda
cardOf :
    (α : S) → IsOrd (α .fst)
  → ∥ Σ[ μ ∶ S ]
```

<!--en-->
The last two conjuncts are the coded injections in both directions: `InjL α μ`{.Agda} from the ordinal to its representative, and `InjL μ α`{.Agda} back.
<!--zh-->
最后两个合取支是两个方向的编码单射：从序数到它的代表的 `InjL α μ`{.Agda}，以及返回的 `InjL μ α`{.Agda}。
<!--ja-->
最後の二つの連言肢は両方向の符号化された単射である。順序数からその代表への `InjL α μ`{.Agda} と、戻る向きの `InjL μ α`{.Agda} である。
<!--/-->

```agda
       ( IsOrd (μ .fst) × IsCardinalL μ
       × ((z : V♯) → z ∈ᵗ μ .fst → z ∈ᵗ α .fst)
       × InjL α μ × InjL μ α ) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The least good index exists only as a sheaf existential. The goal is again a sheaf existential, so `bind♯`{.Agda} opens `least`{.Agda} and gives a least index `ml`{.Agda} with its proof. We open the submodule `At`{.Agda} at it, which supplies `μ`{.Agda} and its properties.
<!--zh-->
**证明** 最小的好指标只是作为层化存在量化存在的。目标同样是层化存在量化，所以 `bind♯`{.Agda} 打开 `least`{.Agda}，给出最小指标 `ml`{.Agda} 及其证明。我们在它处打开子模块 `At`{.Agda}，它提供 `μ`{.Agda} 和它的各条性质。
<!--ja-->
**証明** 最小の良い添字は、層化存在量化としてだけ存在する。ゴールもまた層化存在量化なので、`bind♯`{.Agda} が `least`{.Agda} を開き、最小の添字 `ml`{.Agda} とその証明を与える。そこで部分モジュール `At`{.Agda} を開くと、`μ`{.Agda} とその性質が得られる。
<!--/-->

```agda
cardOf α oα =
  bind♯ least λ ml →
  let open At (ml .fst) (ml .snd) in
```

<!--en-->
The comparison of `μ`{.Agda} with `α`{.Agda} is also only a sheaf existential, by `ord-tri`{.Agda}, so `bind♯`{.Agda} opens it again and gives a case `t`{.Agda} of `Tri`{.Agda}. With it, `μ⊆α t`{.Agda} and `μ↪α t`{.Agda} are defined, and the five properties are assembled. Thus the representative of every ordinal exists, with no choice of least index made outside the sheaf existential.
<!--zh-->
`μ`{.Agda} 与 `α`{.Agda} 的比较同样只是层化存在量化，由 `ord-tri`{.Agda}，所以 `bind♯`{.Agda} 再次打开它，给出 `Tri`{.Agda} 的一个情形 `t`{.Agda}。有了它，就定义了 `μ⊆α t`{.Agda} 与 `μ↪α t`{.Agda}，五条性质随之装配完成。于是每个序数的代表都存在，而没有在层化存在量化之外选取最小指标。
<!--ja-->
`μ`{.Agda} と `α`{.Agda} の比較もまた、`ord-tri`{.Agda} により層化存在量化にすぎないので、`bind♯`{.Agda} がそれをもう一度開き、`Tri`{.Agda} の一つの場合 `t`{.Agda} を与える。それによって `μ⊆α t`{.Agda} と `μ↪α t`{.Agda} が定義され、五つの性質が組み立てられる。こうして、層化存在量化の外で最小の添字を選ぶことなく、各順序数の代表が存在する。
<!--/-->

```agda
  bind♯ (ord-tri (μ .fst) oμ (α .fst) oα) λ t →
  ∣ μ , oμ , cardμ , μ⊆α t , α↪μ , μ↪α t ∣♯
  where open Search α oα
```

<!--en-->
## Recap

The chapter showed that every ordinal of `L` has a cardinal representative. The module `Search`{.Agda} took the small type of indices of the successor of the ordinal, defined when an index is good by `Good`{.Agda}, and proved in `nonempty`{.Agda} that some index is good. The theorem `least`{.Agda} found a least good index, deciding its questions through the small copies `goodCopy`{.Agda}, which stable resizing supplies under the description principle; this is the one direct use of `ds`{.Agda}. The submodule `At`{.Agda} showed that the ordinal named by the least index is an ordinal (`oμ`{.Agda}), that the original ordinal injects into it (`α↪μ`{.Agda}), that it is a cardinal (`cardμ`{.Agda}), and that it is contained in the original ordinal with an injection back (`μ⊆α`{.Agda}, `μ↪α`{.Agda}). Finally `cardOf`{.Agda} assembled these facts under the sheaf existential. Thus an ordinal always has a cardinal representative, found as the least ordinal into which it injects.
<!--zh-->
## 小结

本章证明了 `L` 的每个序数都有基数代表。模块 `Search`{.Agda} 取序数的后继的指标所成的小类型，用 `Good`{.Agda} 定义何时指标是好的，并在 `nonempty`{.Agda} 中证明某个指标是好的。定理 `least`{.Agda} 找到最小的好指标，它经由小副本 `goodCopy`{.Agda} 判定它的问题，这些副本由描述原理之下的稳定命题降级提供；这是对 `ds`{.Agda} 的唯一一次直接使用。子模块 `At`{.Agda} 证明了最小指标所命名的序数是序数 (`oμ`{.Agda})，原序数单射到它之中 (`α↪μ`{.Agda})，它是基数 (`cardμ`{.Agda})，并且它包含于原序数，还有单射回去 (`μ⊆α`{.Agda}、`μ↪α`{.Agda})。最后 `cardOf`{.Agda} 在层化存在量化之下装配这些事实。因此每个序数总有基数代表，它取为该序数能够单射到的最小序数。
<!--ja-->
## まとめ

本章は、`L` のすべての順序数に基数代表があることを示した。モジュール `Search`{.Agda} は順序数の後者の添字がなす小さな型をとり、添字がいつ良いかを `Good`{.Agda} で定め、`nonempty`{.Agda} でいずれかの添字が良いことを示した。定理 `least`{.Agda} は最小の良い添字を見つけ、その問いを小さな複製 `goodCopy`{.Agda} を通して判定した。複製は記述原理のもとで安定命題リサイズが与える。これが `ds`{.Agda} の唯一の直接の使用である。部分モジュール `At`{.Agda} は、最小の添字が名指す順序数が順序数であること (`oμ`{.Agda})、もとの順序数がそれへ単射すること (`α↪μ`{.Agda})、それが基数であること (`cardμ`{.Agda})、もとの順序数に含まれ、逆向きの単射もあること (`μ⊆α`{.Agda}、`μ↪α`{.Agda}) を示した。最後に `cardOf`{.Agda} がこれらの事実を層化存在量化の下で組み立てた。こうして順序数には常に基数代表があり、それはその順序数が単射する最小の順序数として得られる。
<!--/-->
