```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Assembling the generalized continuum hypothesis
<!--zh-->
# 组装广义连续统假设
<!--ja-->
# 一般連続体仮説の組み立て
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter reduces the generalized continuum hypothesis for the constructible universe to four internal estimates: the counting of infinite stages (`StageCountedCoded`{.Agda}), the placement of bounded subsets in controlled stages (`InternalBoundedSubset`{.Agda}), the injection of a successor cardinal into the power set (`SuccIntoPower`{.Agda}) and the existence of successor cardinals (`SuccCardExists`{.Agda}). It proves the last of them and derives `GCHStatement`{.Agda} from the four (`gch-from-internal-bill`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.

The existence of a successor cardinal is a minimization. Above the given cardinal `κ`{.Agda} there is a cardinal `θ`{.Agda}, and among the members of the successor of `θ`{.Agda} a least cardinal above `κ`{.Agda} can be searched for. At each step the search asks whether a smaller candidate exists, and that question is a proposition one level above the search space. The question has no small copy of its own, but the candidates are stable, so stable resizing, which the description principle implies, gives them small copies, and with these copies the free excluded middle for propositions with small copies decides the question; this is the one place where the chapter's own code uses `ds`{.Agda}. The other uses are indirect: `ds`{.Agda} is passed to the chapters on larger cardinals and on the composition of coded injections, whose results are imported.
<!--zh-->
本章把可构造宇宙的广义连续统假设归结为四条内部估计：无穷[层]{.term-ref #stage}的计数 (`StageCountedCoded`{.Agda})、有界子集落在受控[层]{.term-ref #stage} (`InternalBoundedSubset`{.Agda})、后继基数单射到幂集 (`SuccIntoPower`{.Agda})、后继基数的存在 (`SuccCardExists`{.Agda})。本章证明其中最后一条，并由这四条推出 `GCHStatement`{.Agda}(`gch-from-internal-bill`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。

后继基数的存在是一个求最小的问题。给定基数 `κ`{.Agda} 之上有基数 `θ`{.Agda}，在 `θ`{.Agda} 的后继的元素之中，可以搜索 `κ`{.Agda} 之上的最小基数。搜索的每一步都问是否存在更小的候选，这个问题是比搜索空间高一级的命题。这个问题自身没有小副本，但候选性是稳定的，所以描述原理所蕴涵的稳定命题降级为它提供小副本，有了这些副本，对有小副本的命题免费的排中律就能判定这个问题；这是本章自己的代码使用 `ds`{.Agda} 的唯一一处。其余的使用是间接的：`ds`{.Agda} 被传给关于更大基数的章节和关于编码单射复合的章节，本章导入它们的结果。
<!--ja-->
本章は、構成可能宇宙に対する一般連続体仮説を四つの内部評価に帰着させる。無限段階の計数 (`StageCountedCoded`{.Agda})、有界部分集合が制御された段階に現れること (`InternalBoundedSubset`{.Agda})、後続基数の冪集合への単射 (`SuccIntoPower`{.Agda})、後続基数の存在 (`SuccCardExists`{.Agda}) である。最後の一つを本章で証明し、四つから `GCHStatement`{.Agda} を導く (`gch-from-internal-bill`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。

後続基数の存在は最小化の問題である。与えられた基数 `κ`{.Agda} の上に基数 `θ`{.Agda} があり、`θ`{.Agda} の後者の要素の中から、`κ`{.Agda} より上の最小の基数を探すことができる。探索の各段階では、より小さい候補が存在するかを問うが、この問いは探索空間より一つ上のレベルの命題である。この問いはそれ自身では小さな複製をもたないが、候補であることは安定なので、記述原理が導く安定命題リサイズが小さな複製を与え、その複製があれば、小さな複製をもつ命題についての無償の排中律が問いを判定する。本章自身のコードが `ds`{.Agda} を使うのはここだけである。他の使用は間接的であり、`ds`{.Agda} はより大きい基数の章と符号化された単射の合成の章へ渡され、本章はそれらの結果を取り込む。
<!--/-->

```agda
module L.GCH.Assembly {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( hProp♯; ⟨_⟩♯; isNull; null∧; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; recΩ; stable→null )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; stableTruth; module TruthView )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( sucV; ω )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮ʟ; IsOrd; Lset; Lset-mono; isL; isL-trans; module Stable )
open import L.Ordinal {ℓ} Ω♯r using ( mem-ord; suc-ord; ω-ord )
open import L.Ordinal.Linear {ℓ} Ω♯r using ( Tri; ord-tri )
open import L.WellOrder.Base {ℓ} using ( SWO♯; IsLeast; module SWO♯ )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯r using ( leastExistsˢ )
open import V.Description using ( Description→StableResizing )
import V.Description
open import Base.InternalClassical using ( hasSize )
open import L.Axioms.Basic {ℓ} Ω♯r using ( isL-Lset )
open import L.Cardinal {ℓ} Ω♯r
  using ( InjL; SuccCardL; IsCardinalL; module LeastCardInjL )
open import L.CardinalAbove {ℓ} ds Ω♯r using ( CardAboveL )
open import L.GCH {ℓ} Ω♯r using ( GCHStatement )
open import L.InjectionComposition {ℓ} ds Ω♯r using ( inclusion-coded; injl-trans )
```

<!--en-->
## Four internal estimates

The statement of GCH compares the power set of a cardinal with its successor cardinal, so it is about two structures at once. The ambient hierarchy carries membership `_∈ᵗ_`{.Agda}, and the structure `𝒮ʟ`{.Agda} of constructible sets carries the model-theoretic vocabulary. We open the latter as `SL`{.Agda}, so that `SL.S`{.Agda} names the constructible sets. The module `ModelL`{.Agda} contains the record `ModelL.isZFModel`{.Agda} of models in the stable reading, the reading in which the model theorems of the constructible universe are stated; a model `zf`{.Agda} of it supplies the power set `𝒫`{.Agda} that GCH talks about, the internal power set of the constructible universe, not the ambient one. The internal notions themselves are read in the sheaf reading, as in the chapters on cardinals, and `Sh`{.Agda} supplies the inclusion of that reading. The module `SV`{.Agda} passes between the membership type and the stable membership of the models.
<!--zh-->
## 四条内部估计

GCH 的陈述把一个基数的幂集与它的后继基数相比较，所以同时涉及两个结构。环境层级带有成员关系 `_∈ᵗ_`{.Agda}，可构造集合的结构 `𝒮ʟ`{.Agda} 带有模型论的词汇。我们把后者打开为 `SL`{.Agda}，于是 `SL.S`{.Agda} 表示可构造集合。模块 `ModelL`{.Agda} 含有稳定读法中的模型记录 `ModelL.isZFModel`{.Agda}，可构造宇宙的模型定理正是在这种读法中陈述的；它的一个模型 `zf`{.Agda} 提供 GCH 所谈论的幂集 `𝒫`{.Agda}，即可构造宇宙的内部幂集，而不是环境中的幂集。内部概念本身按层读法来读，与基数各章一样，`Sh`{.Agda} 提供这种读法中的包含关系。模块 `SV`{.Agda} 在成员关系类型与模型的稳定成员关系之间往返。
<!--ja-->
## 四つの内部評価

GCH の主張は基数の冪集合とその後続基数を比べるので、二つの構造が同時に関わる。周囲の階層は帰属関係 `_∈ᵗ_`{.Agda} をもち、構成可能集合の構造 `𝒮ʟ`{.Agda} はモデル論の語彙をもつ。構造 `𝒮ʟ`{.Agda} を `SL`{.Agda} として開くと、`SL.S`{.Agda} が構成可能集合を表す。モジュール `ModelL`{.Agda} には、安定な読み方、すなわち構成可能宇宙のモデルの定理が述べられる読み方でのモデルのレコード `ModelL.isZFModel`{.Agda} があり、そのモデル `zf`{.Agda} は GCH が語る冪集合 `𝒫`{.Agda}、すなわち周囲のものではなく構成可能宇宙の内部の冪集合を与える。内部の概念そのものは、基数の章と同じく層の読み方で読み、`Sh`{.Agda} がその読み方での包含を与える。モジュール `SV`{.Agda} は帰属の型とモデルの安定な帰属の間を行き来する。
<!--/-->

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )


module SL = ZFStructure 𝒮ʟ

module ModelL = FOL.ZFModel Stable.𝒮ʟ stableTruth
private module Sh = FOL.ZFModel 𝒮ʟ sheafTruth using ( _⊆ˢ_ )
private module SV = V.Description.Stable {ℓ}
```

<!--en-->
**Definition** (`StageCountedCoded`{.Agda}) The first estimate says that an infinite stage can be counted by its index. Let `δ`{.Agda} be a constructible ordinal that is not in `ω`{.Agda}, and let `Lδ`{.Agda} be a constructible set whose underlying set is the stage `Lset δ`{.Agda}. Then the stage injects into `δ`{.Agda} by a coded injection, `InjL Lδ δ`{.Agda}. Such an injection exists only in the sheaf-existential sense, so no particular one is given.
<!--zh-->
**定义** (`StageCountedCoded`{.Agda}) 第一条估计说，无穷[层]{.term-ref #stage}可以由它的索引来计数。设 `δ`{.Agda} 是不属于 `ω`{.Agda} 的可构造序数，设 `Lδ`{.Agda} 是底层集合为层 `Lset δ`{.Agda} 的可构造集合。则该层通过一个编码单射单射到 `δ`{.Agda} 中，即 `InjL Lδ δ`{.Agda}。这样的单射只在层化存在量化的意义下存在，所以并未给出任何特定的单射。
<!--ja-->
**定義** (`StageCountedCoded`{.Agda}) 第一の評価は、無限な[段階]{.term-ref #stage}がその添字によって数えられることを述べる。`δ`{.Agda} を `ω`{.Agda} に属さない構成可能な順序数とし、`Lδ`{.Agda} を基礎となる集合が段階 `Lset δ`{.Agda} である構成可能集合とする。このとき段階は符号化された単射 `InjL Lδ δ`{.Agda} によって `δ`{.Agda} へ単射に入る。そのような単射は層化存在量化の意味でしか存在せず、特定の単射は与えられない。
<!--/-->

```agda
StageCountedCoded : Type (ℓ-suc ℓ)
StageCountedCoded =
    (δ Lδ : SL.S) → IsOrd (δ .fst) → (δ .fst ∈ᵗ ω → ⊥₀)
  → Lδ .fst ≡ Lset (δ .fst) → InjL Lδ δ
```

<!--en-->
**Definition** (`InternalBoundedSubset`{.Agda}) The second estimate is the bounded subset theorem. Let `κ`{.Agda} be an infinite ordinal internal cardinal, and let `y`{.Agda} be a constructible set all of whose ambient members belong to `κ`{.Agda}. The hypothesis on members quantifies over ambient sets `z : V♯`{.Agda}, which covers members that carry no constructibility proof of their own.
<!--zh-->
**定义** (`InternalBoundedSubset`{.Agda}) 第二条估计是有界子集定理。设 `κ`{.Agda} 是无穷的序数内部基数，设 `y`{.Agda} 是一个可构造集合，它的所有环境元素都属于 `κ`{.Agda}。关于元素的假设对环境集合 `z : V♯`{.Agda} 量化，因此也涵盖自身不带可构造性证明的元素。
<!--ja-->
**定義** (`InternalBoundedSubset`{.Agda}) 第二の評価は有界部分集合定理である。`κ`{.Agda} を無限な順序数の内部の基数とし、`y`{.Agda} を、そのすべての周囲の要素が `κ`{.Agda} に属する構成可能集合とする。要素についての仮定は周囲の集合 `z : V♯`{.Agda} にわたって量化されるので、自身では構成可能性の証明をもたない要素も含む。
<!--/-->

```agda
InternalBoundedSubset : Type (ℓ-suc ℓ)
InternalBoundedSubset =
    (κ : SL.S) → IsOrd (κ .fst) → IsCardinalL κ → (κ .fst ∈ᵗ ω → ⊥₀)
  → (y : SL.S) → ((z : V♯) → z ∈ᵗ y .fst → z ∈ᵗ κ .fst)
```

<!--en-->
The conclusion is a sheaf existential of an ordinal `β`{.Agda} such that `y`{.Agda} lies in the stage `Lset β`{.Agda} and `β`{.Agda} injects into `κ`{.Agda} by a coded injection. It records the ordinality of `β`{.Agda}, the landing of `y`{.Agda} in the stage and the injection, and chooses no particular `β`{.Agda}.
<!--zh-->
结论是序数 `β`{.Agda} 的层化存在量化：`y`{.Agda} 落在层 `Lset β`{.Agda} 中，并且 `β`{.Agda} 通过编码单射单射到 `κ`{.Agda} 中。它记录 `β`{.Agda} 的序数性、`y`{.Agda} 在该层中的落点以及这个单射，并不选取特定的 `β`{.Agda}。
<!--ja-->
結論は、順序数 `β`{.Agda} についての層化存在量化であり、`y`{.Agda} は段階 `Lset β`{.Agda} に入り、`β`{.Agda} は符号化された単射によって `κ`{.Agda} へ単射に入る。これは `β`{.Agda} の順序数性、`y`{.Agda} の段階への着地、単射を記録し、特定の `β`{.Agda} は選ばない。
<!--/-->

```agda
  → ∥ Σ[ β ∶ SL.S ]

       (IsOrd (β .fst) × y .fst ∈ᵗ Lset (β .fst) × InjL β κ) ∥♯[ ℓ ]
```

<!--en-->
**Definition** (`SuccIntoPower`{.Agda}) The third estimate is a conditional reverse comparison, relative to a model `zf`{.Agda}. If the power set `𝒫 κ`{.Agda} injects into a successor cardinal `δ`{.Agda} of `κ`{.Agda}, then `δ`{.Agda} injects back into `𝒫 κ`{.Agda}. The hypothesis is the forward comparison, so the estimate cannot be used before that comparison has been obtained.
<!--zh-->
**定义** (`SuccIntoPower`{.Agda}) 第三条估计是相对于模型 `zf`{.Agda} 的条件性反向比较。若幂集 `𝒫 κ`{.Agda} 单射到 `κ`{.Agda} 的后继基数 `δ`{.Agda} 中，则 `δ`{.Agda} 又单射回 `𝒫 κ`{.Agda}。假设就是正向比较，所以在得到那个比较之前，不能使用这条估计。
<!--ja-->
**定義** (`SuccIntoPower`{.Agda}) 第三の評価は、モデル `zf`{.Agda} に相対的な条件つきの逆向きの比較である。冪集合 `𝒫 κ`{.Agda} が `κ`{.Agda} の後続基数 `δ`{.Agda} へ単射に入るなら、`δ`{.Agda} は `𝒫 κ`{.Agda} へ単射に戻る。仮定は順方向の比較なので、その比較が得られる前にこの評価を使うことはできない。
<!--/-->

```agda
SuccIntoPower : ModelL.isZFModel → Type (ℓ-suc ℓ)
SuccIntoPower zf =
    (κ δ : SL.S) → SuccCardL δ κ
  → InjL (𝒫 κ) δ → InjL δ (𝒫 κ)
  where open ModelL.isZFModel zf using ( 𝒫 )
```

<!--en-->
**Definition** (`SuccCardExists`{.Agda}) The fourth estimate says that every constructible ordinal has a successor cardinal, the least internal cardinal above it, in the sense of the sheaf existential. The application needs it only for infinite internal cardinals, but the proof uses neither fact, so the estimate does not assume them. A caller cannot select a global representative from the conclusion. This is the estimate the chapter proves.
<!--zh-->
**定义** (`SuccCardExists`{.Agda}) 第四条估计说，每个可构造序数都有后继基数，即它之上的最小内部基数，这是在层化存在量化的意义下。应用中只需要对无穷的内部基数使用它，但证明用不到这两个事实，所以这条估计不假设它们。调用者不能从结论中选出一个全局的代表。本章证明的就是这条估计。
<!--ja-->
**定義** (`SuccCardExists`{.Agda}) 第四の評価は、すべての構成可能な順序数が後続基数、すなわちその上の最小の内部の基数をもつことを、層化存在量化の意味で述べる。応用で必要なのは無限な内部の基数の場合だけであるが、証明はこの二つの事実をどちらも使わないので、評価はそれらを仮定しない。呼び出す側は結論から大域的な代表を選ぶことはできない。本章が証明するのはこの評価である。
<!--/-->

```agda
SuccCardExists : Type (ℓ-suc ℓ)
SuccCardExists =
    (κ : SL.S) → IsOrd (κ .fst)
  → ∥ Σ[ δ ∶ SL.S ] SuccCardL δ κ ∥♯[ ℓ ]
```

<!--en-->
## Larger internal cardinals exist

Let `κ`{.Agda} be a constructible ordinal, and let `θ`{.Agda} be an ordinal internal cardinal with `κ ∈ᵗ θ`{.Agda}, which `CardAboveL`{.Agda} provides. The module `Reduce`{.Agda} below turns this into a least cardinal above `κ`{.Agda}. The search space is the small presentation of the ordinal `sucV (θ .fst)`{.Agda}. Its indices stand for the ordinals up to `θ`{.Agda}, and `θ`{.Agda} itself is among them, so the family of candidates is nonempty. The strict well-order of this presentation by membership lets the search find the least candidate.

The least-element search asks, at each element, whether a smaller candidate exists. That question lives one level above the presentation. The candidate property is stable, so under the description principle it has small copies, and with them the question has a small copy that the free excluded middle for such propositions decides.
<!--zh-->
## 更大的内部基数存在

设 `κ`{.Agda} 是可构造序数，设 `θ`{.Agda} 是满足 `κ ∈ᵗ θ`{.Agda} 的序数内部基数，它由 `CardAboveL`{.Agda} 提供。下面的模块 `Reduce`{.Agda} 把它化为 `κ`{.Agda} 之上的最小基数。搜索空间是序数 `sucV (θ .fst)`{.Agda} 的小呈现。它的索引代表不超过 `θ`{.Agda} 的序数，`θ`{.Agda} 本身也在其中，所以候选族非空。这个呈现按成员关系构成的严格良序，让搜索得以找到最小的候选。

最小元的搜索在每个元素处问是否存在更小的候选。这个问题位于呈现之上一级。候选性质是稳定的，所以在描述原理之下它有小副本；有了这些副本，这个问题就有小副本，由对这类命题免费的排中律判定。
<!--ja-->
## より大きい内部の基数が存在する

`κ`{.Agda} を構成可能な順序数とし、`θ`{.Agda} を `κ ∈ᵗ θ`{.Agda} を満たす順序数の内部の基数とする。これは `CardAboveL`{.Agda} が与える。以下のモジュール `Reduce`{.Agda} は、これを `κ`{.Agda} より上の最小の基数に変える。探索空間は順序数 `sucV (θ .fst)`{.Agda} の小さな提示である。その添字は `θ`{.Agda} までの順序数を表し、`θ`{.Agda} 自身もその中にあるので、候補の族は空でない。この提示の帰属による狭義の整列順序が、最小の候補の探索を可能にする。

最小要素の探索は、各要素で、より小さい候補が存在するかを問う。この問いは提示より一つ上のレベルにある。候補の性質は安定なので、記述原理のもとで小さな複製をもち、それがあれば問いは小さな複製をもち、そのような命題についての無償の排中律がそれを判定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Reduce (κ : SL.S) (oκ : IsOrd (κ .fst))
              (θ : SL.S) (oθ : IsOrd (θ .fst))
              (cθ : IsCardinalL θ) (κ∈θ : κ .fst ∈ᵗ θ .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module `LeastCardInjL`{.Agda} of the chapter on cardinals, applied to `θ`{.Agda}, supplies the order used below and three further things: a map `up`{.Agda} from the indices of the presentation to constructible sets, an index `self`{.Agda} that presents `θ`{.Agda}, and the equation `self-eq`{.Agda} identifying the set presented by `self`{.Agda} with `θ`{.Agda}.
<!--zh-->
关于基数的章节中的模块 `LeastCardInjL`{.Agda}，应用于 `θ`{.Agda}，供给下面使用的序，以及另外三样东西：从呈现的索引到可构造集合的映射 `up`{.Agda}，呈现 `θ`{.Agda} 的索引 `self`{.Agda}，以及把 `self`{.Agda} 所呈现的集合等同于 `θ`{.Agda} 的等式 `self-eq`{.Agda}。
<!--ja-->
基数の章のモジュール `LeastCardInjL`{.Agda} は、`θ`{.Agda} に適用すると、以下で使う順序と、さらに三つのものを与える。提示の添字から構成可能集合への写像 `up`{.Agda}、`θ`{.Agda} を提示する添字 `self`{.Agda}、`self`{.Agda} が提示する集合を `θ`{.Agda} と同一視する等式 `self-eq`{.Agda} である。
<!--/-->

```agda
  module LC = LeastCardInjL θ oθ
  open LeastCardInjL θ oθ using ( up; self; self-eq )
```

<!--en-->
**Construction** (`A`{.Agda}) The search space is the small presentation of the ordinal successor of `θ`{.Agda}. It is a presentation of an ordinal, not a stage `Lset (θ .fst)`{.Agda}.
<!--zh-->
**构造** (`A`{.Agda}) 搜索空间是 `θ`{.Agda} 的序数后继的小呈现。它是一个序数的呈现，而不是层 `Lset (θ .fst)`{.Agda}。
<!--ja-->
**構成** (`A`{.Agda}) 探索空間は `θ`{.Agda} の順序数としての後者の小さな提示である。これは順序数の提示であって、段階 `Lset (θ .fst)`{.Agda} ではない。
<!--/-->

```agda
  A : Type ℓ
  A = ⟪ sucV (θ .fst) ⟫
```

<!--en-->
**Construction** (`w`{.Agda}) Membership on the ordinal `sucV (θ .fst)`{.Agda} induces a strict well-order `w`{.Agda} on `A`{.Agda}, which makes it possible to search the family of candidates for a least member.
<!--zh-->
**构造** (`w`{.Agda}) 序数 `sucV (θ .fst)`{.Agda} 上的成员关系诱导出 `A`{.Agda} 上的严格良序 `w`{.Agda}，这使得在候选族中搜索最小成员成为可能。
<!--ja-->
**構成** (`w`{.Agda}) 順序数 `sucV (θ .fst)`{.Agda} の上の帰属関係は `A`{.Agda} の上の狭義の整列順序 `w`{.Agda} を誘導し、これによって候補の族から最小の要素を探すことが可能になる。
<!--/-->

```agda
  w : SWO♯ A
  w = LC.w
```

<!--en-->
**Lemma** (`w-lt`{.Agda}) For indices `m`{.Agda} and `n`{.Agda}, the relation `m W.<∙ n`{.Agda} of the order holds exactly when the set presented by `m`{.Agda} belongs to the set presented by `n`{.Agda}. Being earlier in the search order thus means being a smaller ordinal.
<!--zh-->
**引理** (`w-lt`{.Agda}) 对索引 `m`{.Agda} 与 `n`{.Agda}，序关系 `m W.<∙ n`{.Agda} 成立，恰当 `m`{.Agda} 所呈现的集合属于 `n`{.Agda} 所呈现的集合。所以在搜索序中靠前，就是序数更小。
<!--ja-->
**補題** (`w-lt`{.Agda}) 添字 `m`{.Agda} と `n`{.Agda} について、順序の関係 `m W.<∙ n`{.Agda} が成り立つのは、`m`{.Agda} が提示する集合が `n`{.Agda} が提示する集合に属するときに限る。したがって探索の順序で前にあることは、より小さい順序数であることを意味する。
<!--/-->

```agda
  w-lt : (m n : A) → let module W = SWO♯ w in (m W.<∙ n)
       ≡ (⟪ sucV (θ .fst) ⟫↪ m ∈ᵗ ⟪ sucV (θ .fst) ⟫↪ n)
  w-lt = LC.w-lt
```

<!--en-->
**Lemma** (`isPropIsCardinalL`{.Agda}) Internal cardinality is a proposition. It says that, for every member `δ`{.Agda} of `x`{.Agda}, a coded injection of `x`{.Agda} into `δ`{.Agda} leads to the empty type, and dependent functions into propositions are propositions.
<!--zh-->
**引理** (`isPropIsCardinalL`{.Agda}) 内部基数性是命题。它说，对 `x`{.Agda} 的每个元素 `δ`{.Agda}，从 `x`{.Agda} 到 `δ`{.Agda} 的编码单射会导致空类型，而取值于命题的依值函数是命题。
<!--ja-->
**補題** (`isPropIsCardinalL`{.Agda}) 内部の基数性は命題である。それは、`x`{.Agda} の各要素 `δ`{.Agda} について、`x`{.Agda} から `δ`{.Agda} への符号化された単射が空型を導くことを述べ、命題に値をとる依存関数は命題だからである。
<!--/-->

```agda
  isPropIsCardinalL : (x : SL.S) → isProp (IsCardinalL x)
  isPropIsCardinalL x =
    isPropΠ (λ _ → isPropΠ (λ _ → isPropΠ (λ _ → isProp⊥)))
```

<!--en-->
**Lemma** (`nullIsCardinalL`{.Agda}) Internal cardinality is also null. Let `P`{.Agda} be irrefutable, and suppose `f`{.Agda} proves `IsCardinalL x`{.Agda} under each proof of `P`{.Agda}. Given a member `δ`{.Agda} and a coded injection, the family gives a refutation under each proof of `P`{.Agda}, and the irrefutability `d`{.Agda} of `P`{.Agda} turns it into a refutation outright.
<!--zh-->
**引理** (`nullIsCardinalL`{.Agda}) 内部基数性也是零化的。设 `P`{.Agda} 不可反驳，并设 `f`{.Agda} 在 `P`{.Agda} 的每个证明之下证明 `IsCardinalL x`{.Agda}。给定元素 `δ`{.Agda} 与一个编码单射，这个族在 `P`{.Agda} 的每个证明之下给出反驳，而 `P`{.Agda} 的不可反驳性 `d`{.Agda} 把它变成直接的反驳。
<!--ja-->
**補題** (`nullIsCardinalL`{.Agda}) 内部の基数性は零化命題でもある。`P`{.Agda} を反論不能とし、`f`{.Agda} が `P`{.Agda} の各証明のもとで `IsCardinalL x`{.Agda} を証明するとする。要素 `δ`{.Agda} と符号化された単射が与えられると、族は `P`{.Agda} の各証明のもとで反証を与え、`P`{.Agda} の反論不能性 `d`{.Agda} がそれをそのままの反証にする。
<!--/-->

```agda
  nullIsCardinalL : (x : SL.S) → isNull ℓ (IsCardinalL x , isPropIsCardinalL x)
  nullIsCardinalL x P d f δ δ∈x inj = d (λ p → f p δ δ∈x inj)
```

<!--en-->
**Definition** (`Good`{.Agda}) An index `b`{.Agda} is a candidate when the set `up b`{.Agda} that it presents is an internal cardinal and `κ`{.Agda} belongs to it. Ordinality need not be recorded: every presented set belongs to the ordinal `sucV (θ .fst)`{.Agda}, so it is an ordinal. The candidate predicate is a truth value in `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}: a proposition, as a conjunction of two propositions, packaged with a proof that it is null, from `nullIsCardinalL`{.Agda} and the nullness of membership.
<!--zh-->
**定义** (`Good`{.Agda}) 索引 `b`{.Agda} 是候选，当它所呈现的集合 `up b`{.Agda} 是内部基数且 `κ`{.Agda} 属于它。不必记录序数性：每个被呈现的集合都属于序数 `sucV (θ .fst)`{.Agda}，所以是序数。候选谓词是 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 中的真值：它是命题，作为两个命题的合取，并带有它是零化命题的证明，该证明来自 `nullIsCardinalL`{.Agda} 与成员关系的零化性。
<!--ja-->
**定義** (`Good`{.Agda}) 添字 `b`{.Agda} が候補であるとは、それが提示する集合 `up b`{.Agda} が内部の基数であり、`κ`{.Agda} がそれに属することである。順序数性を記録する必要はない。提示された集合はどれも順序数 `sucV (θ .fst)`{.Agda} に属するので、順序数だからである。候補の述語は `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の真理値である。二つの命題の連言として命題であり、`nullIsCardinalL`{.Agda} と帰属の零化性から得られる、零化命題であることの証明を伴う。
<!--/-->

```agda
  Good : A → hProp♯ ℓ (ℓ-suc ℓ)
  Good b = ( (IsCardinalL (up b) × κ .fst ∈ᵗ (up b) .fst)
           , isProp× (isPropIsCardinalL (up b)) ((κ .fst ∈ (up b) .fst) .fst .snd) )
         , null∧ ℓ (IsCardinalL (up b) , isPropIsCardinalL (up b)) ((κ .fst ∈ (up b) .fst) .fst)
             (nullIsCardinalL (up b)) ((κ .fst ∈ (up b) .fst) .snd)
```

<!--en-->
The index `self`{.Agda} presents a constructible set whose underlying set is `θ`{.Agda}. Since constructibility is a proposition, equality of underlying sets lifts to equality of the pairs, which is `upSelf`{.Agda}.
<!--zh-->
索引 `self`{.Agda} 呈现的可构造集合，其底层集合是 `θ`{.Agda}。因为可构造性是命题，底层集合的相等提升为序对的相等，这就是 `upSelf`{.Agda}。
<!--ja-->
添字 `self`{.Agda} が提示する構成可能集合の基礎となる集合は `θ`{.Agda} である。構成可能性は命題なので、基礎となる集合の等式は対の等式に持ち上がり、これが `upSelf`{.Agda} である。
<!--/-->

```agda
  upSelf : up self ≡ θ
  upSelf = Σ≡Prop (λ x → (isL x) .snd) self-eq
```

<!--en-->
**Lemma** (`nonempty`{.Agda}) The family of candidates is nonempty, in the sense of the sheaf existential: the index `self`{.Agda} is a candidate, with the cardinality `cθ`{.Agda} and the membership `κ∈θ`{.Agda} transported along `upSelf`{.Agda}.
<!--zh-->
**引理** (`nonempty`{.Agda}) 候选族在层化存在量化的意义下非空：索引 `self`{.Agda} 是候选，其基数性 `cθ`{.Agda} 与成员关系 `κ∈θ`{.Agda} 沿 `upSelf`{.Agda} 传输得到。
<!--ja-->
**補題** (`nonempty`{.Agda}) 候補の族は、層化存在量化の意味で空でない。添字 `self`{.Agda} は候補であり、基数性 `cθ`{.Agda} と帰属 `κ∈θ`{.Agda} を `upSelf`{.Agda} に沿って輸送して得られる。
<!--/-->

```agda
  nonempty : ∥ Σ[ b ∶ A ] ⟨ Good b ⟩♯ ∥♯[ ℓ ]
  nonempty = ∣ self
            , subst (λ z → IsCardinalL z × κ .fst ∈ᵗ z .fst)
                (sym upSelf) (cθ , κ∈θ) ∣♯
```

<!--en-->
**Lemma** (`goodCopy`{.Agda}) Under the description principle, every candidate predicate `Good b`{.Agda} has a small copy. It is stable without any assumption: internal cardinality is a negation, and membership is stable by `SV.stable∈`{.Agda}. Stable resizing, which the description principle implies (`Description→StableResizing`{.Agda}), gives the copy. This is the only direct use of the description principle in the chapter.
<!--zh-->
**引理** (`goodCopy`{.Agda}) 在描述原理之下，每个候选谓词 `Good b`{.Agda} 都有小副本。它无需任何假设就是稳定的：内部基数性是否定，成员关系由 `SV.stable∈`{.Agda} 是稳定的。描述原理所蕴涵的稳定命题降级 (`Description→StableResizing`{.Agda}) 提供副本。这是本章对描述原理的唯一直接使用。
<!--ja-->
**補題** (`goodCopy`{.Agda}) 記述原理のもとで、各候補の述語 `Good b`{.Agda} は小さな複製をもつ。これは仮定なしに安定である。内部の基数性は否定であり、帰属は `SV.stable∈`{.Agda} により安定である。記述原理が導く安定命題リサイズ (`Description→StableResizing`{.Agda}) が複製を与える。本章が記述原理を直接使うのはここだけである。
<!--/-->

```agda
  goodCopy : (b : A) → hasSize ℓ (Good b .fst)
  goodCopy b = Description→StableResizing ds (Good b .fst) (stable→null (ℓ-suc ℓ) (Good b .fst) stab)
```

<!--en-->
The stability `stab`{.Agda} works component by component: a refutation of internal cardinality is refuted under the double negation, and the membership of `κ`{.Agda} is recovered by `SV.stable∈`{.Agda}.
<!--zh-->
稳定性 `stab`{.Agda} 逐分量成立：对内部基数性的反驳在双重否定之下被反驳，`κ`{.Agda} 的成员关系由 `SV.stable∈`{.Agda} 还原。
<!--ja-->
安定性 `stab`{.Agda} は成分ごとに成り立つ。内部の基数性の反駁は二重否定のもとで反駁され、`κ`{.Agda} の帰属は `SV.stable∈`{.Agda} により回復される。
<!--/-->

```agda
    where
    stab : ((⟨ Good b ⟩♯ → ⊥₀) → ⊥₀) → ⟨ Good b ⟩♯
    stab nn = (λ δ δ∈ inj → nn λ g → g .fst δ δ∈ inj)
            , SV.stable∈ (κ .fst) ((up b) .fst) (λ k → nn λ g → k (g .snd))
```

<!--en-->
**Construction** (`least`{.Agda}) The search `leastExistsˢ w`{.Agda} returns, in the sheaf existential, a least candidate. The search space `A`{.Agda} is itself small, presented by `idEquiv`{.Agda}, and the candidate predicate has the small copies `goodCopy`{.Agda}. With them each question of the search, whether a smaller candidate exists, has a small copy, and the free excluded middle for such propositions decides it.
<!--zh-->
**构造** (`least`{.Agda}) 搜索 `leastExistsˢ w`{.Agda} 在层化存在量化之中返回一个最小候选。搜索空间 `A`{.Agda} 本身是小的，由 `idEquiv`{.Agda} 呈现，候选谓词有小副本 `goodCopy`{.Agda}。有了它们，搜索的每个问题，即是否存在更小的候选，都有小副本，由对这类命题免费的排中律判定。
<!--ja-->
**構成** (`least`{.Agda}) 探索 `leastExistsˢ w`{.Agda} は、層化存在量化の中で最小の候補を返す。探索空間 `A`{.Agda} はそれ自身小さく、`idEquiv`{.Agda} で提示され、候補の述語は小さな複製 `goodCopy`{.Agda} をもつ。それらがあれば、より小さい候補が存在するかという探索の各問いは小さな複製をもち、そのような命題についての無償の排中律がそれを判定する。
<!--/-->

```agda
  open import Cubical.Foundations.Equiv using ( idEquiv )

  least : ∥ Σ[ b ∶ A ] IsLeast w Good b ∥♯[ ℓ ]
  least = leastExistsˢ w (idEquiv A) Good goodCopy nonempty
```

<!--en-->
Fix an index `m`{.Agda} and a proof `lm`{.Agda} that `m`{.Agda} is a least candidate. The module below reads off from it the properties of the successor cardinal, which is the set `δ`{.Agda} presented by `m`{.Agda}.
<!--zh-->
固定索引 `m`{.Agda} 与证明 `lm`{.Agda}，后者说明 `m`{.Agda} 是最小候选。下面的模块从中读出后继基数的各项性质，这个后继基数就是 `m`{.Agda} 所呈现的集合 `δ`{.Agda}。
<!--ja-->
添字 `m`{.Agda} と、`m`{.Agda} が最小の候補であることの証明 `lm`{.Agda} を固定する。次のモジュールは、そこから後続基数の性質を読み取る。後続基数とは `m`{.Agda} が提示する集合 `δ`{.Agda} である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module At (m : A) (lm : IsLeast w Good m) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`δ`{.Agda}) The constructible set presented by the least candidate.
<!--zh-->
**构造** (`δ`{.Agda}) 最小候选所呈现的可构造集合。
<!--ja-->
**構成** (`δ`{.Agda}) 最小の候補が提示する構成可能集合。
<!--/-->

```agda
    δ : SL.S
    δ = up m
```

<!--en-->
**Lemma** (`δ∈sθ`{.Agda}) The set `δ`{.Agda} belongs to the ordinal `sucV (θ .fst)`{.Agda}, by the membership record `member`{.Agda} of the presentation. This places `δ`{.Agda} at or below `θ`{.Agda}; it does not assert `δ ∈ θ`{.Agda}.
<!--zh-->
**引理** (`δ∈sθ`{.Agda}) 集合 `δ`{.Agda} 由呈现的成员关系记录 `member`{.Agda} 属于序数 `sucV (θ .fst)`{.Agda}。这把 `δ`{.Agda} 放在 `θ`{.Agda} 处或其下，并不断言 `δ ∈ θ`{.Agda}。
<!--ja-->
**補題** (`δ∈sθ`{.Agda}) 集合 `δ`{.Agda} は、提示の帰属の記録 `member`{.Agda} により、順序数 `sucV (θ .fst)`{.Agda} に属する。これは `δ`{.Agda} を `θ`{.Agda} と同じかそれより下に置くが、`δ ∈ θ`{.Agda} を主張するものではない。
<!--/-->

```agda
    δ∈sθ : δ .fst ∈ᵗ sucV (θ .fst)
    δ∈sθ = member (sucV (θ .fst)) m
```

<!--en-->
**Lemma** (`oδ`{.Agda}) The set `δ`{.Agda} is an ordinal, because it is a member of the ordinal successor `sucV (θ .fst)`{.Agda} of an ordinal (`mem-ord`{.Agda}, `suc-ord`{.Agda}).
<!--zh-->
**引理** (`oδ`{.Agda}) 集合 `δ`{.Agda} 是序数，因为它是序数的序数后继 `sucV (θ .fst)`{.Agda} 的元素 (`mem-ord`{.Agda}、`suc-ord`{.Agda})。
<!--ja-->
**補題** (`oδ`{.Agda}) 集合 `δ`{.Agda} は順序数である。順序数の順序数としての後者 `sucV (θ .fst)`{.Agda} の要素だからである (`mem-ord`{.Agda}、`suc-ord`{.Agda})。
<!--/-->

```agda
    oδ : IsOrd (δ .fst)
    oδ = mem-ord {A = sucV (θ .fst)} (suc-ord oθ) (δ .fst) δ∈sθ
```

<!--en-->
**Construction** (`cδ`{.Agda} `κ∈δ`{.Agda})

- `cδ`{.Agda} says that `δ`{.Agda} is an internal cardinal, the first component of the candidate record.
- `κ∈δ`{.Agda} says that `κ`{.Agda} belongs to `δ`{.Agda}, the second component.
<!--zh-->
**构造** (`cδ`{.Agda} `κ∈δ`{.Agda})

- `cδ`{.Agda} 说明 `δ`{.Agda} 是内部基数，取自候选记录的第一分量。
- `κ∈δ`{.Agda} 说明 `κ`{.Agda} 属于 `δ`{.Agda}，取自第二分量。
<!--ja-->
**構成** (`cδ`{.Agda} `κ∈δ`{.Agda})

- `cδ`{.Agda} は `δ`{.Agda} が内部の基数であることを述べる。候補の記録の第一成分である。
- `κ∈δ`{.Agda} は `κ`{.Agda} が `δ`{.Agda} に属することを述べる。第二成分である。
<!--/-->

```agda
    cδ : IsCardinalL δ
    cδ = lm .fst .fst

    κ∈δ : κ .fst ∈ᵗ δ .fst
    κ∈δ = lm .fst .snd
```

<!--en-->
**Lemma** (`δ-min`{.Agda}) Leastness of the index says that no earlier index is a candidate: if `b`{.Agda} is a candidate, then `b W.<∙ m`{.Agda} is refuted.
<!--zh-->
**引理** (`δ-min`{.Agda}) 索引的最小性说，没有更靠前的索引是候选：若 `b`{.Agda} 是候选，则 `b W.<∙ m`{.Agda} 被反驳。
<!--ja-->
**補題** (`δ-min`{.Agda}) 添字の最小性は、より前の添字が候補になることはないと述べる。`b`{.Agda} が候補なら、`b W.<∙ m`{.Agda} は反証される。
<!--/-->

```agda
    δ-min : (b : A) → ⟨ Good b ⟩♯ → let module W = SWO♯ w in (b W.<∙ m → ⊥₀)
    δ-min = lm .snd
```

<!--en-->
**Lemma** (`leastness`{.Agda}) Local leastness gives the global clause of `SuccCardL δ κ`{.Agda}: for every ordinal internal cardinal `c`{.Agda} with `κ ∈ c`{.Agda}, the set `δ`{.Agda} is included in `c`{.Agda}. The inclusion is a truth value in `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}, so `recΩ`{.Agda} eliminates the trichotomy of the ordinals `δ`{.Agda} and `c`{.Agda}, a sheaf existential, into it. The three cases are treated by the function `go`{.Agda}.
<!--zh-->
**引理** (`leastness`{.Agda}) 局部最小性给出 `SuccCardL δ κ`{.Agda} 的整体条款：对每个满足 `κ ∈ c`{.Agda} 的序数内部基数 `c`{.Agda}，集合 `δ`{.Agda} 包含于 `c`{.Agda}。这个包含是 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 中的真值，所以 `recΩ`{.Agda} 可以把序数 `δ`{.Agda} 与 `c`{.Agda} 的三分律，即一个层化存在量化，消去到其中。三种情形由函数 `go`{.Agda} 处理。
<!--ja-->
**補題** (`leastness`{.Agda}) 局所的な最小性は `SuccCardL δ κ`{.Agda} の大域的な条項を与える。`κ ∈ c`{.Agda} を満たすすべての順序数の内部の基数 `c`{.Agda} について、集合 `δ`{.Agda} は `c`{.Agda} に含まれる。この包含は `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の真理値なので、`recΩ`{.Agda} が、順序数 `δ`{.Agda} と `c`{.Agda} の三分律、すなわち層化存在量化を、その中へ除去する。三つの場合は関数 `go`{.Agda} が扱う。
<!--/-->

```agda
    leastness : (c : SL.S) → IsOrd (c .fst) → IsCardinalL c
              → κ .fst ∈ᵗ c .fst
              → (x : SL.S) → x .fst ∈ᵗ δ .fst → x .fst ∈ᵗ c .fst
    leastness c oc cc κ∈c = recΩ (δ Sh.⊆ˢ c) go (ord-tri (δ .fst) oδ (c .fst) oc)
      where
```

<!--en-->
The function `go`{.Agda} receives the outcome of the trichotomy and a member `x`{.Agda} of `δ`{.Agda}, and returns a member of `c`{.Agda}.
<!--zh-->
函数 `go`{.Agda} 接收三分律的结果与 `δ`{.Agda} 的一个元素 `x`{.Agda}，返回 `c`{.Agda} 的一个元素。
<!--ja-->
関数 `go`{.Agda} は三分律の結果と `δ`{.Agda} の要素 `x`{.Agda} を受け取り、`c`{.Agda} の要素を返す。
<!--/-->

```agda
      go : Tri (δ .fst) (c .fst)
         → ⟨ δ Sh.⊆ˢ c ⟩♯
```

<!--en-->
If `δ ∈ c`{.Agda}, the transitivity of the ordinal `c`{.Agda} gives `x ∈ c`{.Agda} from `x ∈ δ`{.Agda}.
<!--zh-->
若 `δ ∈ c`{.Agda}，序数 `c`{.Agda} 的传递性由 `x ∈ δ`{.Agda} 给出 `x ∈ c`{.Agda}。
<!--ja-->
`δ ∈ c`{.Agda} なら、順序数 `c`{.Agda} の推移性により `x ∈ δ`{.Agda} から `x ∈ c`{.Agda} が得られる。
<!--/-->

```agda
      go (inl δ∈c)       x x∈δ = oc .fst x∈δ δ∈c
```

<!--en-->
If `δ ≡ c`{.Agda}, transport along the equation carries `x ∈ δ`{.Agda} to `x ∈ c`{.Agda}.
<!--zh-->
若 `δ ≡ c`{.Agda}，沿该等式传输把 `x ∈ δ`{.Agda} 变成 `x ∈ c`{.Agda}。
<!--ja-->
`δ ≡ c`{.Agda} なら、等式に沿った輸送が `x ∈ δ`{.Agda} を `x ∈ c`{.Agda} に移す。
<!--/-->

```agda
      go (inr (inl e))   x x∈δ = subst (λ v → x .fst ∈ᵗ v) e x∈δ
```

<!--en-->
If `c ∈ δ`{.Agda}, we derive a contradiction from the minimality of `δ`{.Agda}. Since `c`{.Agda} lies below `δ`{.Agda} in the ordinal `sucV (θ .fst)`{.Agda}, the competitor `c`{.Agda} itself lies in the search space, and the contradiction is `δ-min`{.Agda} applied to an index `b`{.Agda} presenting `c`{.Agda}. Only this branch needs to pull the competitor back into the search space.
<!--zh-->
若 `c ∈ δ`{.Agda}，则由 `δ`{.Agda} 的最小性导出矛盾。因为 `c`{.Agda} 在序数 `sucV (θ .fst)`{.Agda} 中位于 `δ`{.Agda} 之下，竞争者 `c`{.Agda} 本身就在搜索空间之中，矛盾来自把 `δ-min`{.Agda} 用于呈现 `c`{.Agda} 的索引 `b`{.Agda}。只有这个分支需要把竞争者拉回搜索空间。
<!--ja-->
`c ∈ δ`{.Agda} なら、`δ`{.Agda} の最小性から矛盾を導く。`c`{.Agda} は順序数 `sucV (θ .fst)`{.Agda} の中で `δ`{.Agda} より下にあるので、競合する `c`{.Agda} 自身が探索空間にあり、矛盾は `c`{.Agda} を提示する添字 `b`{.Agda} に `δ-min`{.Agda} を適用して得られる。競合者を探索空間へ引き戻す必要があるのは、この分岐だけである。
<!--/-->

```agda
      go (inr (inr c∈δ)) x x∈δ = ⊥₀-rec (δ-min b bGood b<δ)

        where
```

<!--en-->
Transitivity of the ordinal `sucV (θ .fst)`{.Agda} puts `c`{.Agda} in it, since `c ∈ δ`{.Agda} and `δ`{.Agda} belongs to it.
<!--zh-->
序数 `sucV (θ .fst)`{.Agda} 的传递性把 `c`{.Agda} 放进它之中，因为 `c ∈ δ`{.Agda} 而 `δ`{.Agda} 属于它。
<!--ja-->
順序数 `sucV (θ .fst)`{.Agda} の推移性が `c`{.Agda} をその中に入れる。`c ∈ δ`{.Agda} であり、`δ`{.Agda} がそれに属するからである。
<!--/-->

```agda
        c∈sθ : c .fst ∈ᵗ sucV (θ .fst)
        c∈sθ = suc-ord oθ .fst c∈δ δ∈sθ
```

<!--en-->
The membership of `c`{.Agda} in the presentation gives an index `b`{.Agda} of the presentation that presents `c`{.Agda}, by `∈-asFiber`{.Agda}.
<!--zh-->
`c`{.Agda} 属于该呈现，由 `∈-asFiber`{.Agda} 得到呈现中呈现 `c`{.Agda} 的一个索引 `b`{.Agda}。
<!--ja-->
`c`{.Agda} がこの提示に属することから、`∈-asFiber`{.Agda} により、`c`{.Agda} を提示する提示の添字 `b`{.Agda} が得られる。
<!--/-->

```agda
        b : A
        b = ∈-asFiber c∈sθ .fst
```

<!--en-->
The equation `be`{.Agda} says that `b`{.Agda} presents `c`{.Agda}.
<!--zh-->
等式 `be`{.Agda} 说明 `b`{.Agda} 呈现 `c`{.Agda}。
<!--ja-->
等式 `be`{.Agda} は、`b`{.Agda} が `c`{.Agda} を提示することを述べる。
<!--/-->

```agda
        be : ⟪ sucV (θ .fst) ⟫↪ b ≡ c .fst
        be = ∈-asFiber c∈sθ .snd
```

<!--en-->
The set presented by `b`{.Agda} is `c`{.Agda} itself, because constructibility is a proposition (`Σ≡Prop`{.Agda}).
<!--zh-->
`b`{.Agda} 所呈现的集合就是 `c`{.Agda} 本身，因为可构造性是命题 (`Σ≡Prop`{.Agda})。
<!--ja-->
`b`{.Agda} が提示する集合は `c`{.Agda} 自身である。構成可能性が命題だからである (`Σ≡Prop`{.Agda})。
<!--/-->

```agda
        upb : up b ≡ c
        upb = Σ≡Prop (λ v → (isL v) .snd) be
```

<!--en-->
The candidate predicate at `b`{.Agda} is obtained by transporting the cardinality and the membership of `c`{.Agda} along this identification.
<!--zh-->
`b`{.Agda} 处的候选谓词，由沿这一等同传输 `c`{.Agda} 的基数性与成员关系得到。
<!--ja-->
`b`{.Agda} での候補の述語は、`c`{.Agda} の基数性と帰属をこの同一視に沿って輸送して得られる。
<!--/-->

```agda
        bGood : ⟨ Good b ⟩♯

        bGood = subst (λ z → IsCardinalL z × κ .fst ∈ᵗ z .fst)
                  (sym upb) (cc , κ∈c)
```

<!--en-->
Finally, the membership of `c`{.Agda} in `δ`{.Agda} is converted into the strict order of the search space by `w-lt`{.Agda}, so `b W.<∙ m`{.Agda}, against the leastness of `m`{.Agda}.
<!--zh-->
最后，`c`{.Agda} 属于 `δ`{.Agda} 的关系由 `w-lt`{.Agda} 转换为搜索空间的严格序，得到 `b W.<∙ m`{.Agda}，与 `m`{.Agda} 的最小性矛盾。
<!--ja-->
最後に、`c`{.Agda} が `δ`{.Agda} に属することを `w-lt`{.Agda} によって探索空間の狭義の順序に変換すると `b W.<∙ m`{.Agda} が得られ、これは `m`{.Agda} の最小性に反する。
<!--/-->

```agda
        b<δ : let module W = SWO♯ w in b W.<∙ m
        b<δ = transport (λ i → sym (w-lt b m) i)
                (subst (λ v → v ∈ᵗ δ .fst) (sym be) c∈δ)
```

</div>
</details>

</div>
</details>

<!--en-->
**Theorem** (`succCardExists`{.Agda}) Every constructible ordinal `κ`{.Agda} has a successor cardinal, in the sense of the sheaf existential. The chapter on larger cardinals gives `CardAboveL`{.Agda}, a sheaf existential of a cardinal `θ`{.Agda} above `κ`{.Agda}. It supplies no leastness and chooses no `θ`{.Agda}, so we work in each local branch with `bind♯`{.Agda}, and the result remains under the sheaf existential.
<!--zh-->
**定理** (`succCardExists`{.Agda}) 每个可构造序数 `κ`{.Agda} 在层化存在量化的意义下都有后继基数。关于更大基数的章节给出 `CardAboveL`{.Agda}，即 `κ`{.Agda} 之上某个基数 `θ`{.Agda} 的层化存在量化。它不提供最小性，也不选取 `θ`{.Agda}，所以我们用 `bind♯`{.Agda} 在每个局部分支中工作，结果仍然在层化存在量化之下。
<!--ja-->
**定理** (`succCardExists`{.Agda}) 構成可能な順序数 `κ`{.Agda} はすべて、層化存在量化の意味で後続基数をもつ。より大きい基数の章は `CardAboveL`{.Agda}、すなわち `κ`{.Agda} の上にある基数 `θ`{.Agda} の層化存在量化を与える。これは最小性を与えず `θ`{.Agda} も選ばないので、`bind♯`{.Agda} によって各局所的な分岐で議論し、結果は層化存在量化の下にとどまる。
<!--/-->

```agda
succCardExists : SuccCardExists
succCardExists κ oκ = bind♯ (CardAboveL κ oκ) build
  where
```

<!--en-->
**Proof** The function `build`{.Agda} handles a local branch with data `θ`{.Agda}, `oθ`{.Agda}, `cθ`{.Agda} and `κ∈θ`{.Agda}. The module `R`{.Agda} instantiates `Reduce`{.Agda} at these data, and `map♯`{.Agda} applies the function `pick`{.Agda} to the least candidate `R.least`{.Agda}, which is a sheaf existential.
<!--zh-->
**证明** 函数 `build`{.Agda} 处理带有数据 `θ`{.Agda}、`oθ`{.Agda}、`cθ`{.Agda} 和 `κ∈θ`{.Agda} 的局部分支。模块 `R`{.Agda} 在这些数据上实例化 `Reduce`{.Agda}，`map♯`{.Agda} 把函数 `pick`{.Agda} 应用于最小候选 `R.least`{.Agda}，后者是层化存在量化。
<!--ja-->
**証明** 関数 `build`{.Agda} は、データ `θ`{.Agda}、`oθ`{.Agda}、`cθ`{.Agda}、`κ∈θ`{.Agda} をもつ局所的な分岐を扱う。モジュール `R`{.Agda} はこれらのデータで `Reduce`{.Agda} を具体化し、`map♯`{.Agda} が最小の候補 `R.least`{.Agda}、すなわち層化存在量化に関数 `pick`{.Agda} を適用する。
<!--/-->

```agda
  build : Σ[ θ ∶ SL.S ]
            (IsOrd (θ .fst) × IsCardinalL θ × κ .fst ∈ᵗ θ .fst)

        → ∥ Σ[ δ ∶ SL.S ] SuccCardL δ κ ∥♯[ ℓ ]
  build (θ , oθ , cθ , κ∈θ) = map♯ pick R.least
```

<!--en-->
The module `R`{.Agda} instantiates `Reduce`{.Agda} at the data of the branch, so `R.least`{.Agda} is the sheaf existential of a least candidate.
<!--zh-->
模块 `R`{.Agda} 在该分支的数据上实例化 `Reduce`{.Agda}，所以 `R.least`{.Agda} 是最小候选的层化存在量化。
<!--ja-->
モジュール `R`{.Agda} は、その分岐のデータで `Reduce`{.Agda} を具体化するので、`R.least`{.Agda} は最小の候補の層化存在量化である。
<!--/-->

```agda
    where
    module R = Reduce κ oκ θ oθ cθ κ∈θ
```

<!--en-->
The function `pick`{.Agda} packages a least candidate `b`{.Agda} as a successor cardinal, using the module `A`{.Agda} that reads off the properties at `b`{.Agda}: the set `δ`{.Agda} is an ordinal (`A.oδ`{.Agda}) and an internal cardinal (`A.cδ`{.Agda}), `κ`{.Agda} lies below it (`A.κ∈δ`{.Agda}), and it is included in every larger ordinal cardinal (`A.leastness`{.Agda}). These are the four clauses of `SuccCardL`{.Agda}.
<!--zh-->
函数 `pick`{.Agda} 把最小候选 `b`{.Agda} 打包成后继基数，用的是在 `b`{.Agda} 处读出各项性质的模块 `A`{.Agda}：集合 `δ`{.Agda} 是序数 (`A.oδ`{.Agda}) 和内部基数 (`A.cδ`{.Agda})，`κ`{.Agda} 在它之下 (`A.κ∈δ`{.Agda})，并且它包含于每个更大的序数基数 (`A.leastness`{.Agda})。这就是 `SuccCardL`{.Agda} 的四个条款。
<!--ja-->
関数 `pick`{.Agda} は最小の候補 `b`{.Agda} を後続基数としてまとめる。`b`{.Agda} での性質を読み取るモジュール `A`{.Agda} を使い、集合 `δ`{.Agda} は順序数 (`A.oδ`{.Agda}) であり内部の基数 (`A.cδ`{.Agda}) であり、`κ`{.Agda} がその下にあり (`A.κ∈δ`{.Agda})、それより大きいすべての順序数の基数に含まれる (`A.leastness`{.Agda})。これが `SuccCardL`{.Agda} の四つの条項である。
<!--/-->

```agda
    pick : Σ[ b ∶ R.A ] IsLeast R.w R.Good b → Σ[ δ ∶ SL.S ] SuccCardL δ κ
    pick (b , lb) = A.δ , A.oδ , A.cδ , A.κ∈δ , A.leastness
      where module A = R.At b lb
```

<!--en-->
## Every subset lands before the successor

The stage-counting and bounded-subset estimates are used to place the power set below the successor cardinal. The first fact concerns the stages. A stage whose index is an ordinal is itself constructible, by `isL-Lset`{.Agda}.

**Lemma** (`stage-is-L`{.Agda}) For a constructible ordinal `δ`{.Agda}, the stage `Lset (δ .fst)`{.Agda} is constructible.
<!--zh-->
## 每个子集都落在后继之前

层计数估计与有界子集估计用来把幂集放在后继基数之下。第一个事实关于各个[层]{.term-ref #stage}。索引是序数的层本身是可构造的，这由 `isL-Lset`{.Agda} 给出。

**引理** (`stage-is-L`{.Agda}) 对可构造的序数 `δ`{.Agda}，层 `Lset (δ .fst)`{.Agda} 是可构造的。
<!--ja-->
## すべての部分集合は後続基数より前に着地する

段階の計数の評価と有界部分集合の評価は、冪集合を後続基数の下に置くために使われる。最初の事実は[段階]{.term-ref #stage}に関するものである。添字が順序数である段階はそれ自身構成可能であり、これは `isL-Lset`{.Agda} による。

**補題** (`stage-is-L`{.Agda}) 構成可能な順序数 `δ`{.Agda} について、段階 `Lset (δ .fst)`{.Agda} は構成可能である。
<!--/-->

```agda
stage-is-L : (δ : SL.S) → IsOrd (δ .fst) → ⟨ isL (Lset (δ .fst)) ⟩
stage-is-L δ ordδ = isL-Lset (δ .fst) ordδ
```

<!--en-->
The second fact concerns members of the power set. Let `y`{.Agda} belong to the power set of the ordinal `κ`{.Agda} in the model `zf`{.Agda}. The ambient members `z`{.Agda} of `y`{.Agda} range over the whole hierarchy, but power-set membership gives a subset statement over constructible sets. The change of domain has two steps, so the predicate below records the strongest conclusion about `z`{.Agda}.

**Definition** (`zStrongest`{.Agda}) For a member `z`{.Agda} of such a set `y`{.Agda}, the set `z`{.Agda} is constructible, belongs to `κ`{.Agda}, and is an ordinal. The statement depends on the model, because the power set `𝒫`{.Agda} is that of `zf`{.Agda}.
<!--zh-->
第二个事实关于幂集的元素。设 `y`{.Agda} 属于模型 `zf`{.Agda} 中序数 `κ`{.Agda} 的幂集。`y`{.Agda} 的环境元素 `z`{.Agda} 遍及整个层级，而幂集的成员关系给出的是关于可构造集合的子集陈述。这一论域的改变分两步，所以下面的谓词记录关于 `z`{.Agda} 的最强结论。

**定义** (`zStrongest`{.Agda}) 对这样的集合 `y`{.Agda} 的元素 `z`{.Agda}，集合 `z`{.Agda} 是可构造的，属于 `κ`{.Agda}，并且是序数。这条陈述依赖于模型，因为幂集 `𝒫`{.Agda} 是 `zf`{.Agda} 的幂集。
<!--ja-->
第二の事実は冪集合の要素に関するものである。`y`{.Agda} をモデル `zf`{.Agda} における順序数 `κ`{.Agda} の冪集合に属するとする。`y`{.Agda} の周囲の要素 `z`{.Agda} は階層全体を動くが、冪集合への所属が与えるのは構成可能集合についての部分集合の主張である。この論域の変更は二段階なので、以下の述語は `z`{.Agda} についての最も強い結論を記録する。

**定義** (`zStrongest`{.Agda}) このような集合 `y`{.Agda} の要素 `z`{.Agda} について、`z`{.Agda} は構成可能であり、`κ`{.Agda} に属し、順序数である。この主張はモデルに依存する。冪集合 `𝒫`{.Agda} が `zf`{.Agda} のものだからである。
<!--/-->

```agda
zStrongest : ModelL.isZFModel → Type (ℓ-suc ℓ)
zStrongest zf =
    (κ y : SL.S) → IsOrd (κ .fst) → y .fst ∈ᵗ (𝒫 κ) .fst
```

<!--en-->
The remaining arguments are an ambient member `z`{.Agda} of `y`{.Agda}, and the conclusion is the triple described above. The `where`{.Agda} clause opens the power set operation of the model.
<!--zh-->
其余的参数是 `y`{.Agda} 的环境元素 `z`{.Agda}，结论是上面描述的三元组。`where`{.Agda} 子句打开该模型的幂集运算。
<!--ja-->
残りの引数は `y`{.Agda} の周囲の要素 `z`{.Agda} であり、結論は上で述べた三つ組である。`where`{.Agda} 節はモデルの冪集合の演算を開く。
<!--/-->

```agda
  → (z : V♯) → z ∈ᵗ y .fst
  → (⟨ isL z ⟩ × z ∈ᵗ κ .fst × IsOrd z)

  where open ModelL.isZFModel zf using ( 𝒫 )
```

<!--en-->
**Lemma** (`z-strongest`{.Agda}) Every model has the property `zStrongest`{.Agda}. The proof has three steps.
<!--zh-->
**引理** (`z-strongest`{.Agda}) 每个模型都具有性质 `zStrongest`{.Agda}。证明分三步。
<!--ja-->
**補題** (`z-strongest`{.Agda}) どのモデルも性質 `zStrongest`{.Agda} をもつ。証明は三段階である。
<!--/-->

```agda
z-strongest : (zf : ModelL.isZFModel) → zStrongest zf
z-strongest zf κ y ordκ y∈𝒫κ z z∈y = isLz , z∈κ , mem-ord {A = κ .fst} ordκ z z∈κ
  where
  open ModelL.isZFModel zf using ( 𝒫; hasPower )
```

<!--en-->
First, `z`{.Agda} is constructible: it belongs to the constructible set `y`{.Agda}, and the constructible universe is transitive.
<!--zh-->
第一步，`z`{.Agda} 是可构造的：它属于可构造集合 `y`{.Agda}，而可构造宇宙是传递的。
<!--ja-->
第一に、`z`{.Agda} は構成可能である。それは構成可能集合 `y`{.Agda} に属し、構成可能宇宙は推移的だからである。
<!--/-->

```agda
  isLz : ⟨ isL z ⟩
  isLz = isL-trans z∈y (y .snd)
```

<!--en-->
Second, the specification of the power set identifies the truth value of `y ∈ 𝒫 κ`{.Agda} with the internal subset statement `y ModelL.⊆ˢ κ`{.Agda}, by `ModelL.℩-spec`{.Agda}, and transport turns the hypothesis `y∈𝒫κ`{.Agda}, read as a stable membership by `SV.∈←`{.Agda}, into that statement. It quantifies over elements of `SL.S`{.Agda}, so the constructibility of `z`{.Agda} established first is essential.
<!--zh-->
第二步，幂集的规格由 `ModelL.℩-spec`{.Agda} 把 `y ∈ 𝒫 κ`{.Agda} 的真值等同于内部的子集陈述 `y ModelL.⊆ˢ κ`{.Agda}，传输把经 `SV.∈←`{.Agda} 读作稳定成员关系的假设 `y∈𝒫κ`{.Agda} 变成该陈述。它对 `SL.S`{.Agda} 的元素量化，所以先前证明的 `z`{.Agda} 的可构造性是必需的。
<!--ja-->
第二に、冪集合の仕様が `ModelL.℩-spec`{.Agda} により `y ∈ 𝒫 κ`{.Agda} の真理値を内部の部分集合の主張 `y ModelL.⊆ˢ κ`{.Agda} と同一視し、輸送によって、`SV.∈←`{.Agda} で安定な帰属として読んだ仮定 `y∈𝒫κ`{.Agda} がその主張になる。それは `SL.S`{.Agda} の要素にわたって量化されるので、先に示した `z`{.Agda} の構成可能性が不可欠である。
<!--/-->

```agda
  y⊆κ : ⟨ y ModelL.⊆ˢ κ ⟩♯
  y⊆κ = subst ⟨_⟩♯ (ModelL.℩-spec (hasPower κ) y) (SV.∈← y∈𝒫κ)
```

<!--en-->
Third, applying the subset statement to the pair of `z`{.Agda} and its constructibility, with the memberships converted by `SV.∈←`{.Agda} and `SV.∈→`{.Agda}, gives `z ∈ κ`{.Agda}, and the ordinality of `z`{.Agda} follows from that of `κ`{.Agda} by `mem-ord`{.Agda}, in the result of the lemma.
<!--zh-->
第三步，把子集陈述应用于 `z`{.Agda} 与其可构造性的序对，并用 `SV.∈←`{.Agda} 与 `SV.∈→`{.Agda} 转换成员关系，得到 `z ∈ κ`{.Agda}，而 `z`{.Agda} 的序数性由 `κ`{.Agda} 的序数性经 `mem-ord`{.Agda} 得出，这体现在引理的结论中。
<!--ja-->
第三に、部分集合の主張を `z`{.Agda} とその構成可能性の対に適用し、帰属を `SV.∈←`{.Agda} と `SV.∈→`{.Agda} で変換すると `z ∈ κ`{.Agda} が得られ、`z`{.Agda} の順序数性は `κ`{.Agda} の順序数性から `mem-ord`{.Agda} によって従う。これは補題の結論に現れている。
<!--/-->

```agda
  z∈κ : z ∈ᵗ κ .fst
  z∈κ = SV.∈→ (y⊆κ (z , isLz) (SV.∈← z∈y))
```

<!--en-->
The landing lemma is stated for a model, the bounded-subset estimate and a successor cardinal `δ`{.Agda} of `κ`{.Agda}. It says that every member of the power set of `κ`{.Agda} lies in the stage `Lset δ`{.Agda}.

**Lemma** (`stage-landing`{.Agda}) Let `zf`{.Agda} be a model, assume `InternalBoundedSubset`{.Agda}, let `κ`{.Agda} be an infinite ordinal internal cardinal, and let `δ`{.Agda} be a successor cardinal of `κ`{.Agda}. Then every `y`{.Agda} in the power set of `κ`{.Agda} lies in `Lset (δ .fst)`{.Agda}.
<!--zh-->
着陆引理对模型、有界子集估计以及 `κ`{.Agda} 的后继基数 `δ`{.Agda} 陈述。它说 `κ`{.Agda} 的幂集的每个元素都落在层 `Lset δ`{.Agda} 中。

**引理** (`stage-landing`{.Agda}) 设 `zf`{.Agda} 为模型，假设 `InternalBoundedSubset`{.Agda}，设 `κ`{.Agda} 是无穷的序数内部基数，设 `δ`{.Agda} 是 `κ`{.Agda} 的后继基数。则 `κ`{.Agda} 的幂集中的每个 `y`{.Agda} 都落在 `Lset (δ .fst)`{.Agda} 中。
<!--ja-->
着地補題は、モデル、有界部分集合の評価、`κ`{.Agda} の後続基数 `δ`{.Agda} について述べられる。これは、`κ`{.Agda} の冪集合のすべての要素が段階 `Lset δ`{.Agda} に入ることを述べる。

**補題** (`stage-landing`{.Agda}) `zf`{.Agda} をモデルとし、`InternalBoundedSubset`{.Agda} を仮定し、`κ`{.Agda} を無限な順序数の内部の基数、`δ`{.Agda} を `κ`{.Agda} の後続基数とする。このとき `κ`{.Agda} の冪集合の各 `y`{.Agda} は `Lset (δ .fst)`{.Agda} に入る。
<!--/-->

```agda
stage-landing :
    (zf : ModelL.isZFModel) → InternalBoundedSubset
  → (κ : SL.S) → IsOrd (κ .fst) → IsCardinalL κ → (κ .fst ∈ᵗ ω → ⊥₀)
  → (δ : SL.S) → SuccCardL δ κ
  → (y : SL.S) → y .fst ∈ᵗ (ModelL.isZFModel.𝒫 zf κ) .fst
```

<!--en-->
The conclusion places `y`{.Agda} in the stage `Lset (δ .fst)`{.Agda}. The clause applies the bounded-subset estimate at `y`{.Agda}, with `recΩ`{.Agda} to eliminate its sheaf existential.
<!--zh-->
结论把 `y`{.Agda} 放进层 `Lset (δ .fst)`{.Agda}。子句在 `y`{.Agda} 处应用有界子集估计，并用 `recΩ`{.Agda} 消去其中的层化存在量化。
<!--ja-->
結論は `y`{.Agda} を段階 `Lset (δ .fst)`{.Agda} に置く。この節は `y`{.Agda} で有界部分集合の評価を適用し、`recΩ`{.Agda} でその層化存在量化を除去する。
<!--/-->

```agda
  → y .fst ∈ᵗ Lset (δ .fst)
stage-landing zf ibs κ ordκ cardκ κ∉ω δ (ordδ , cardδ , κ∈δ , _) y y∈𝒫κ =
  recΩ (y .fst ∈ Lset (δ .fst)) place (ibs κ ordκ cardκ κ∉ω y y⊆κ)
  where
```

<!--en-->
**Proof** For a fixed `y`{.Agda}, the bounded-subset estimate supplies an ordinal `β`{.Agda} only under the sheaf existential. The goal `y ∈ Lset δ`{.Agda} is a null proposition, so `recΩ`{.Agda} lets us work with a local `β`{.Agda} without choosing `β`{.Agda} for every `y`{.Agda}. The pointwise hypothesis of the estimate is the bridge `z-strongest`{.Agda}, in its component `z ∈ κ`{.Agda}.
<!--zh-->
**证明** 对固定的 `y`{.Agda}，有界子集估计只在层化存在量化之下提供序数 `β`{.Agda}。目标 `y ∈ Lset δ`{.Agda} 是零化命题，所以 `recΩ`{.Agda} 允许我们使用局部的 `β`{.Agda}，而不必为每个 `y`{.Agda} 选取 `β`{.Agda}。估计的逐点假设就是桥 `z-strongest`{.Agda} 的分量 `z ∈ κ`{.Agda}。
<!--ja-->
**証明** 固定した `y`{.Agda} について、有界部分集合の評価は層化存在量化の下でしか順序数 `β`{.Agda} を与えない。目標 `y ∈ Lset δ`{.Agda} は零化命題なので、`recΩ`{.Agda} により、すべての `y`{.Agda} に `β`{.Agda} を選ぶことなく、局所的な `β`{.Agda} を使って議論できる。評価の各点についての仮定は、橋 `z-strongest`{.Agda} の成分 `z ∈ κ`{.Agda} である。
<!--/-->

```agda
  y⊆κ : (z : V♯) → z ∈ᵗ y .fst → z ∈ᵗ κ .fst

  y⊆κ z z∈y = z-strongest zf κ y ordκ y∈𝒫κ z z∈y .snd .fst
```

<!--en-->
No injection of `δ`{.Agda} into `κ`{.Agda} can exist, because `δ`{.Agda} is an internal cardinal and `κ`{.Agda} is a member of `δ`{.Agda}. This refutation eliminates the impossible branches of the comparison below.
<!--zh-->
不可能有 `δ`{.Agda} 到 `κ`{.Agda} 的单射，因为 `δ`{.Agda} 是内部基数而 `κ`{.Agda} 是 `δ`{.Agda} 的元素。这个反驳用来排除下面比较中不可能的分支。
<!--ja-->
`δ`{.Agda} から `κ`{.Agda} への単射は存在しえない。`δ`{.Agda} が内部の基数であり、`κ`{.Agda} が `δ`{.Agda} の要素だからである。この反証は、以下の比較における不可能な分岐を除くのに使う。
<!--/-->

```agda
  no-δ↪κ : InjL δ κ → ⊥₀
  no-δ↪κ = cardδ κ κ∈δ
```

<!--en-->
Once a local witness is exposed, with the ordinality of `β`{.Agda}, the landing `y ∈ Lset β`{.Agda} and a coded injection `InjL β κ`{.Agda}, the function `place`{.Agda} compares `β`{.Agda} with `δ`{.Agda} by trichotomy and shows that `y`{.Agda} already lies in `Lset δ`{.Agda}.
<!--zh-->
一旦局部见证露出，即 `β`{.Agda} 的序数性、落点 `y ∈ Lset β`{.Agda} 与编码单射 `InjL β κ`{.Agda}，函数 `place`{.Agda} 就用三分律比较 `β`{.Agda} 与 `δ`{.Agda}，并证明 `y`{.Agda} 已经落在 `Lset δ`{.Agda} 中。
<!--ja-->
局所的な証人、すなわち `β`{.Agda} の順序数性、着地 `y ∈ Lset β`{.Agda}、符号化された単射 `InjL β κ`{.Agda} が現れたら、関数 `place`{.Agda} が `β`{.Agda} と `δ`{.Agda} を三分律で比べ、`y`{.Agda} がすでに `Lset δ`{.Agda} に入ることを示す。
<!--/-->

```agda
  place : Σ[ β ∶ SL.S ]
            (IsOrd (β .fst) × y .fst ∈ᵗ Lset (β .fst) × InjL β κ)
        → y .fst ∈ᵗ Lset (δ .fst)
```

<!--en-->
The function `place`{.Agda} receives the local witness. Its goal is again a null proposition, so `recΩ`{.Agda} eliminates the trichotomy of `β`{.Agda} and `δ`{.Agda}, a sheaf existential, with the function `go`{.Agda} below.
<!--zh-->
函数 `place`{.Agda} 接收局部见证。它的目标同样是零化命题，所以 `recΩ`{.Agda} 用下面的函数 `go`{.Agda} 消去 `β`{.Agda} 与 `δ`{.Agda} 的三分律，即一个层化存在量化。
<!--ja-->
関数 `place`{.Agda} は局所的な証人を受け取る。目標はやはり零化命題なので、`recΩ`{.Agda} が、`β`{.Agda} と `δ`{.Agda} の三分律、すなわち層化存在量化を、次の関数 `go`{.Agda} で除去する。
<!--/-->

```agda
  place (β , ordβ , y∈Lβ , β↪κ) =
    recΩ (y .fst ∈ Lset (δ .fst)) go (ord-tri (β .fst) ordβ (δ .fst) ordδ)
    where
```

<!--en-->
If `β ∈ δ`{.Agda}, monotonicity of the stage tower (`Lset-mono`{.Agda}) carries `y ∈ Lset β`{.Agda} to `y ∈ Lset δ`{.Agda}.
<!--zh-->
若 `β ∈ δ`{.Agda}，层塔的单调性 (`Lset-mono`{.Agda}) 把 `y ∈ Lset β`{.Agda} 带到 `y ∈ Lset δ`{.Agda}。
<!--ja-->
`β ∈ δ`{.Agda} なら、段階の塔の単調性 (`Lset-mono`{.Agda}) が `y ∈ Lset β`{.Agda} を `y ∈ Lset δ`{.Agda} に移す。
<!--/-->

```agda
    go : Tri (β .fst) (δ .fst) → y .fst ∈ᵗ Lset (δ .fst)
    go (inl β∈δ)       = Lset-mono β∈δ y∈Lβ
```

<!--en-->
If `β ≡ δ`{.Agda}, equality of the underlying sets lifts to equality of the constructible sets because constructibility is a proposition. The coded injection of `β`{.Agda} into `κ`{.Agda} then becomes one of `δ`{.Agda} into `κ`{.Agda}, which was excluded.
<!--zh-->
若 `β ≡ δ`{.Agda}，因为可构造性是命题，底层集合的相等提升为可构造集合的相等。于是 `β`{.Agda} 到 `κ`{.Agda} 的编码单射变成 `δ`{.Agda} 到 `κ`{.Agda} 的，这已被排除。
<!--ja-->
`β ≡ δ`{.Agda} なら、構成可能性が命題なので、基礎となる集合の等式は構成可能集合の等式に持ち上がる。すると `β`{.Agda} から `κ`{.Agda} への符号化された単射は `δ`{.Agda} から `κ`{.Agda} へのものとなるが、これはすでに排除されている。
<!--/-->

```agda
    go (inr (inl e))   = ⊥₀-rec (no-δ↪κ (subst (λ b → InjL b κ) β≡δ β↪κ))
      where
      β≡δ : β ≡ δ

      β≡δ = Σ≡Prop (λ x → (isL x) .snd) e
```

<!--en-->
If `δ ∈ β`{.Agda}, the inclusion of `δ`{.Agda} into `β`{.Agda} is coded by `inclusion-coded`{.Agda}, and composing it with the injection of `β`{.Agda} into `κ`{.Agda} by `injl-trans`{.Agda} gives the excluded injection of `δ`{.Agda} into `κ`{.Agda}.
<!--zh-->
若 `δ ∈ β`{.Agda}，`δ`{.Agda} 到 `β`{.Agda} 的包含由 `inclusion-coded`{.Agda} 编码，再用 `injl-trans`{.Agda} 与 `β`{.Agda} 到 `κ`{.Agda} 的单射复合，就得到被排除的 `δ`{.Agda} 到 `κ`{.Agda} 的单射。
<!--ja-->
`δ ∈ β`{.Agda} なら、`δ`{.Agda} の `β`{.Agda} への包含を `inclusion-coded`{.Agda} で符号化し、`injl-trans`{.Agda} で `β`{.Agda} から `κ`{.Agda} への単射と合成すると、排除された `δ`{.Agda} から `κ`{.Agda} への単射が得られる。
<!--/-->

```agda
    go (inr (inr δ∈β)) = ⊥₀-rec (no-δ↪κ
      (injl-trans δ β κ (inclusion-coded δ β δ⊆β) β↪κ))
```

<!--en-->
The inclusion `δ⊆β`{.Agda} is the transitivity of the ordinal `β`{.Agda}, applied to a member `z`{.Agda} of `δ`{.Agda} and the membership `δ ∈ β`{.Agda}.
<!--zh-->
包含 `δ⊆β`{.Agda} 就是序数 `β`{.Agda} 的传递性，应用于 `δ`{.Agda} 的元素 `z`{.Agda} 与成员关系 `δ ∈ β`{.Agda}。
<!--ja-->
包含 `δ⊆β`{.Agda} は、順序数 `β`{.Agda} の推移性を、`δ`{.Agda} の要素 `z`{.Agda} と帰属 `δ ∈ β`{.Agda} に適用したものである。
<!--/-->

```agda
      where
      δ⊆β : (z : V♯) → z ∈ᵗ δ .fst → z ∈ᵗ β .fst

      δ⊆β z z∈δ = ordβ .fst z∈δ δ∈β
```

<!--en-->
## Coding the power set below the successor

The power-set comparison composes two coded injections through the stage `Lδ`{.Agda} at `δ`{.Agda}, namely `InjL (𝒫 κ) Lδ`{.Agda} and `InjL Lδ δ`{.Agda}. The first holds because every member of the power set lies in `Lset δ`{.Agda}, and the second counts the stage by `δ`{.Agda}. No stage index is chosen uniformly for the members of `𝒫 κ`{.Agda}.

**Lemma** (`power-into-succ`{.Agda}) Let `zf`{.Agda} be a model satisfying the stage-counting and bounded-subset estimates, and let `δ`{.Agda} be a successor cardinal of `κ`{.Agda}. Then the power set `𝒫 κ`{.Agda} injects into `δ`{.Agda} by a coded injection.
<!--zh-->
## 在后继之下对幂集编码

幂集的比较经过 `δ`{.Agda} 处的层 `Lδ`{.Agda} 复合两个编码单射，即 `InjL (𝒫 κ) Lδ`{.Agda} 与 `InjL Lδ δ`{.Agda}。第一个成立，因为幂集的每个元素都落在 `Lset δ`{.Agda} 中；第二个由 `δ`{.Agda} 为该层计数。并不为 `𝒫 κ`{.Agda} 的元素统一选取层的索引。

**引理** (`power-into-succ`{.Agda}) 设 `zf`{.Agda} 是满足层计数估计与有界子集估计的模型，设 `δ`{.Agda} 是 `κ`{.Agda} 的后继基数。则幂集 `𝒫 κ`{.Agda} 通过一个编码单射单射到 `δ`{.Agda} 中。
<!--ja-->
## 後続基数の下での冪集合の符号化

冪集合の比較は、`δ`{.Agda} での段階 `Lδ`{.Agda} を経由して二つの符号化された単射 `InjL (𝒫 κ) Lδ`{.Agda} と `InjL Lδ δ`{.Agda} を合成する。最初の単射は、冪集合のすべての要素が `Lset δ`{.Agda} に入ることから成り立ち、二番目の単射は `δ`{.Agda} によってその段階を数える。`𝒫 κ`{.Agda} の要素に対して段階の添字を一様に選ぶことはしない。

**補題** (`power-into-succ`{.Agda}) `zf`{.Agda} を段階の計数の評価と有界部分集合の評価を満たすモデルとし、`δ`{.Agda} を `κ`{.Agda} の後続基数とする。このとき冪集合 `𝒫 κ`{.Agda} は符号化された単射によって `δ`{.Agda} へ単射に入る。
<!--/-->

```agda
power-into-succ :
    (zf : ModelL.isZFModel) → StageCountedCoded → InternalBoundedSubset
  → (κ : SL.S) → IsOrd (κ .fst) → IsCardinalL κ → (κ .fst ∈ᵗ ω → ⊥₀)
  → (δ : SL.S) → SuccCardL δ κ
  → InjL (ModelL.isZFModel.𝒫 zf κ) δ
```

<!--en-->
**Proof** The inclusion of `𝒫 κ`{.Agda} in the stage is first coded as an injection by `inclusion-coded`{.Agda}. The stage-counting estimate supplies the coded injection of the stage into `δ`{.Agda}, and `injl-trans`{.Agda} composes the two. Both comparisons are coded injections, so their graphs remain under the sheaf existential.
<!--zh-->
**证明** 幂集 `𝒫 κ`{.Agda} 到该层的包含，首先由 `inclusion-coded`{.Agda} 编码为单射。层计数估计提供该层到 `δ`{.Agda} 的编码单射，`injl-trans`{.Agda} 把两者复合。两个比较都是编码单射，所以它们的图仍然处于层化存在量化之下。
<!--ja-->
**証明** 冪集合 `𝒫 κ`{.Agda} の段階への包含は、まず `inclusion-coded`{.Agda} によって単射として符号化される。段階の計数の評価が段階から `δ`{.Agda} への符号化された単射を与え、`injl-trans`{.Agda} が二つを合成する。二つの比較はどちらも符号化された単射なので、それらのグラフは層化存在量化の下にとどまる。
<!--/-->

```agda
power-into-succ zf scc ibs κ ordκ cardκ κ∉ω δ sc@(ordδ , _ , κ∈δ , _) =
  injl-trans (𝒫 κ) Lδ δ (inclusion-coded (𝒫 κ) Lδ into)
    (scc δ Lδ ordδ δ∉ω refl)
  where
  open ModelL.isZFModel zf using ( 𝒫 )
```

<!--en-->
**Construction** (`Lδ`{.Agda}) The stage at `δ`{.Agda} is presented as an element of the constructible universe, by pairing the stage with its constructibility proof from `stage-is-L`{.Agda}.
<!--zh-->
**构造** (`Lδ`{.Agda}) `δ`{.Agda} 处的层被呈现为可构造宇宙的元素，办法是把该层与来自 `stage-is-L`{.Agda} 的可构造性证明配成对。
<!--ja-->
**構成** (`Lδ`{.Agda}) `δ`{.Agda} での段階は、段階を `stage-is-L`{.Agda} からの構成可能性の証明と対にして、構成可能宇宙の要素として表される。
<!--/-->

```agda
  Lδ : SL.S
  Lδ = Lset (δ .fst) , stage-is-L δ ordδ
```

<!--en-->
**Lemma** (`δ∉ω`{.Agda}) The successor cardinal `δ`{.Agda} is not in `ω`{.Agda}. If it were, the membership `κ ∈ δ`{.Agda} and the transitivity of `ω`{.Agda} would give `κ ∈ ω`{.Agda}, against the hypothesis.
<!--zh-->
**引理** (`δ∉ω`{.Agda}) 后继基数 `δ`{.Agda} 不属于 `ω`{.Agda}。否则，由 `κ ∈ δ`{.Agda} 与 `ω`{.Agda} 的传递性会得到 `κ ∈ ω`{.Agda}，与假设矛盾。
<!--ja-->
**補題** (`δ∉ω`{.Agda}) 後続基数 `δ`{.Agda} は `ω`{.Agda} に属さない。もし属すなら、`κ ∈ δ`{.Agda} と `ω`{.Agda} の推移性から `κ ∈ ω`{.Agda} が得られ、仮定に反する。
<!--/-->

```agda
  δ∉ω : δ .fst ∈ᵗ ω → ⊥₀
  δ∉ω δ∈ω = κ∉ω (ω-ord .fst κ∈δ δ∈ω)
```

<!--en-->
**Lemma** (`into`{.Agda}) Every member of the power set lies in the stage at `δ`{.Agda}, by the landing lemma. Its constructibility is supplied by the transitivity of the constructible universe, from the membership in the power set.
<!--zh-->
**引理** (`into`{.Agda}) 幂集的每个元素都落在 `δ`{.Agda} 处的层中，这由着陆引理给出。它的可构造性来自可构造宇宙的传递性，依据的是它属于幂集这一事实。
<!--ja-->
**補題** (`into`{.Agda}) 冪集合のすべての要素は、着地補題により `δ`{.Agda} での段階に入る。その構成可能性は、冪集合への所属から、構成可能宇宙の推移性によって与えられる。
<!--/-->

```agda
  into : (z : V♯) → z ∈ᵗ (𝒫 κ) .fst → z ∈ᵗ Lδ .fst
  into z z∈ =
    stage-landing zf ibs κ ordκ cardκ κ∉ω δ sc (z , isL-trans z∈ ((𝒫 κ) .snd)) z∈
```

<!--en-->
## The generalized continuum hypothesis

The final theorem keeps the two directions of GCH logically separate. Stage counting and the bounded-subset estimate give `InjL (𝒫 κ) δ`{.Agda}. Only after that injection is available does the conditional estimate `SuccIntoPower`{.Agda} apply, and it gives `InjL δ (𝒫 κ)`{.Agda}.

**Theorem** (`gch-from-internal-bill`{.Agda}) The three estimates `StageCountedCoded`{.Agda}, `InternalBoundedSubset`{.Agda} and `SuccIntoPower`{.Agda}, together with the proved `SuccCardExists`{.Agda}, imply `GCHStatement`{.Agda} for every model `zf`{.Agda}.
<!--zh-->
## 广义连续统假设

最后的定理让 GCH 的两个方向在逻辑上保持分开。层计数与有界子集估计给出 `InjL (𝒫 κ) δ`{.Agda}。只有在得到这个单射之后，条件性估计 `SuccIntoPower`{.Agda} 才适用，并给出 `InjL δ (𝒫 κ)`{.Agda}。

**定理** (`gch-from-internal-bill`{.Agda}) 三条估计 `StageCountedCoded`{.Agda}、`InternalBoundedSubset`{.Agda} 与 `SuccIntoPower`{.Agda}，连同已证明的 `SuccCardExists`{.Agda}，对每个模型 `zf`{.Agda} 蕴涵 `GCHStatement`{.Agda}。
<!--ja-->
## 一般連続体仮説

最後の定理は、GCH の二つの向きを論理的に分けたままにする。段階の計数と有界部分集合の評価が `InjL (𝒫 κ) δ`{.Agda} を与える。その単射が得られて初めて条件つきの評価 `SuccIntoPower`{.Agda} が適用でき、`InjL δ (𝒫 κ)`{.Agda} を与える。

**定理** (`gch-from-internal-bill`{.Agda}) 三つの評価 `StageCountedCoded`{.Agda}、`InternalBoundedSubset`{.Agda}、`SuccIntoPower`{.Agda} と、証明済みの `SuccCardExists`{.Agda} から、各モデル `zf`{.Agda} について `GCHStatement`{.Agda} が従う。
<!--/-->

```agda
gch-from-internal-bill :
    (zf : ModelL.isZFModel)
  → StageCountedCoded → InternalBoundedSubset → SuccIntoPower zf
  → GCHStatement zf
```

<!--en-->
**Proof** The theorem `succCardExists`{.Agda} gives only a sheaf existential of a successor cardinal `δ`{.Agda}, so `map♯`{.Agda} works inside each local branch. The function `step`{.Agda} keeps the successor-cardinal data `sc`{.Agda}, constructs the coded injection `InjL (𝒫 κ) δ`{.Agda}, and passes it to the conditional estimate to obtain the coded injection `InjL δ (𝒫 κ)`{.Agda}.
<!--zh-->
**证明** 定理 `succCardExists`{.Agda} 只给出后继基数 `δ`{.Agda} 的层化存在量化，所以 `map♯`{.Agda} 在每个局部分支内部工作。函数 `step`{.Agda} 保留后继基数的数据 `sc`{.Agda}，构造编码单射 `InjL (𝒫 κ) δ`{.Agda}，并把它交给条件性估计，得到编码单射 `InjL δ (𝒫 κ)`{.Agda}。
<!--ja-->
**証明** 定理 `succCardExists`{.Agda} が与えるのは後続基数 `δ`{.Agda} の層化存在量化だけなので、`map♯`{.Agda} は各局所的な分岐の内側で働く。関数 `step`{.Agda} は後続基数のデータ `sc`{.Agda} を保ち、符号化された単射 `InjL (𝒫 κ) δ`{.Agda} を構成し、それを条件つきの評価に渡して、符号化された単射 `InjL δ (𝒫 κ)`{.Agda} を得る。
<!--/-->

```agda
gch-from-internal-bill zf scc ibs sip κ ordκ cardκ κ∉ω =

  map♯ step (succCardExists κ ordκ)
  where
  open ModelL.isZFModel zf using ( 𝒫 )
```

<!--en-->
The result type of `step`{.Agda} collects the successor cardinal, its defining data and the two coded injections.
<!--zh-->
`step`{.Agda} 的结果类型汇集后继基数、它的定义数据与两个编码单射。
<!--ja-->
`step`{.Agda} の結果の型は、後続基数、その定義のデータ、二つの符号化された単射を集める。
<!--/-->

```agda
  step : Σ[ δ ∶ SL.S ] SuccCardL δ κ
       → Σ[ δ ∶ SL.S ] (SuccCardL δ κ × InjL (𝒫 κ) δ × InjL δ (𝒫 κ))
```

<!--en-->
For the pair `(δ , sc)`{.Agda}, the first injection is `pis`{.Agda}, and the conditional estimate `sip`{.Agda} turns it into the reverse injection.
<!--zh-->
对二元组 `(δ , sc)`{.Agda}，第一个单射是 `pis`{.Agda}，条件性估计 `sip`{.Agda} 把它变成反向的单射。
<!--ja-->
対 `(δ , sc)`{.Agda} について、最初の単射は `pis`{.Agda} であり、条件つきの評価 `sip`{.Agda} がそれを逆向きの単射に変える。
<!--/-->

```agda
  step (δ , sc) = δ , sc , pis , sip κ δ sc pis
    where
```

<!--en-->
The injection `pis`{.Agda} is the lemma `power-into-succ`{.Agda}.
<!--zh-->
单射 `pis`{.Agda} 就是引理 `power-into-succ`{.Agda}。
<!--ja-->
単射 `pis`{.Agda} は補題 `power-into-succ`{.Agda} である。
<!--/-->

```agda
    pis : InjL (𝒫 κ) δ
    pis = power-into-succ zf scc ibs κ ordκ cardκ κ∉ω δ sc
```

<!--en-->
## Recap

The chapter proved `SuccCardExists`{.Agda}: above a constructible ordinal `κ`{.Agda} there is a cardinal `θ`{.Agda}, and the least cardinal above `κ`{.Agda} is found among the members of the successor of `θ`{.Agda} by a search in a small well-ordered presentation. The search decides its questions through small copies of the candidate property, which stable resizing supplies under the description principle (`goodCopy`{.Agda}); this is where the description principle enters this chapter directly. The remaining ingredients are the landing of the power set in the stage `Lset δ`{.Agda} and its coded injection into `δ`{.Agda}, and `gch-from-internal-bill`{.Agda} combines them with the conditional reverse comparison to obtain `GCHStatement`{.Agda}. Thus the generalized continuum hypothesis for the constructible universe is reduced to the three internal estimates `StageCountedCoded`{.Agda}, `InternalBoundedSubset`{.Agda} and `SuccIntoPower`{.Agda}.
<!--zh-->
## 回顾

本章证明了 `SuccCardExists`{.Agda}：在可构造序数 `κ`{.Agda} 之上有基数 `θ`{.Agda}，`κ`{.Agda} 之上的最小基数，是在 `θ`{.Agda} 的后继的元素之中，通过对一个小的良序呈现的搜索找到的。搜索经由候选性质的小副本判定它的问题，这些副本由描述原理之下的稳定命题降级提供 (`goodCopy`{.Agda})；本章正是在这里直接用到描述原理。其余的材料是幂集落在层 `Lset δ`{.Agda} 中，以及它到 `δ`{.Agda} 的编码单射，`gch-from-internal-bill`{.Agda} 把它们与条件性的反向比较结合起来，得到 `GCHStatement`{.Agda}。因此可构造宇宙的广义连续统假设归结为三条内部估计：`StageCountedCoded`{.Agda}、`InternalBoundedSubset`{.Agda} 与 `SuccIntoPower`{.Agda}。
<!--ja-->
## まとめ

本章は `SuccCardExists`{.Agda} を証明した。構成可能な順序数 `κ`{.Agda} の上には基数 `θ`{.Agda} があり、`κ`{.Agda} より上の最小の基数は、`θ`{.Agda} の後者の要素の中から、小さな整列された提示での探索によって見つかる。探索は、記述原理のもとで安定命題リサイズが与える候補の性質の小さな複製 (`goodCopy`{.Agda}) を通して問いを判定し、本章が記述原理を直接使うのはここである。残る材料は、冪集合が段階 `Lset δ`{.Agda} に着地することと、その `δ`{.Agda} への符号化された単射であり、`gch-from-internal-bill`{.Agda} がそれらを条件つきの逆向きの比較と組み合わせて `GCHStatement`{.Agda} を得る。したがって、構成可能宇宙の一般連続体仮説は三つの内部評価 `StageCountedCoded`{.Agda}、`InternalBoundedSubset`{.Agda}、`SuccIntoPower`{.Agda} に帰着する。
<!--/-->
