```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Choice by a transversal
<!--zh-->
# 以横截集实现选择
<!--ja-->
# 横断集合による選択
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter proves the axiom of choice for the constructible universe in the transversal form that its model requires: for a set whose members are nonempty and pairwise disjoint, there is a set meeting each member in exactly one element (`transversal`{.Agda}). The set is obtained by separating, inside a bounding stage, the least element of each member under the canonical well-ordering. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章以横截集的形式证明可构造宇宙的选择公理，这正是其模型所要求的形式：对于元素均非空且两两不交的集合，存在一个与每个元素恰交于一点的集合 (`transversal`{.Agda})。该集合由分离得到：在上界[层]{.term-ref #stage}内，取每个元素按典范良序的最小元素。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、構成可能宇宙の選択公理を、そのモデルが要求する横断集合の形で証明する。各要素が空でなく互いに素である集合に対し、各要素とちょうど一点で交わる集合が存在する (`transversal`{.Agda})。この集合は、上界となる段階の中で、各要素の正準整列順序に関する最小要素を分出して得られる。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Choice.Transversal {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯⁺; ⟨_⟩♯; null⊥; isSheaf; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; absurd♯; isSheafΣnull )
open import FOL.Hyperdoctrine using ( TruthValues )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; stableTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; ¬̇_; ∃̇_ )
import FOL.ZFModel
import V.Description
open import V.Hierarchy {ℓ} using ( V♯; _∈_; sep; trunc; 𝒮ᵥ; isSheafV♯; ∈-small )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫≃ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; Lset; Lset→isL; _⊨_; module Stable )
open import L.Stage {ℓ} Ω♯r using ( stable∃L )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS )
open import L.Axioms.Full {ℓ} ds Ω♯r using ( hasSeparationL )
open import L.Choice.FirstIntersectionStage {ℓ} Ω♯r using ( bound-below₂ )
open import L.Choice.StageOrders {ℓ} Ω♯r using ( Mem; relOf )
open import L.Choice.InternalWellOrder {ℓ} ds Ω♯r using ( module Bound )
open import L.Coding.Model {ℓ} Ω♯r using ( appC; appC-adequate )
open import L.WellOrder.Base {ℓ} using ( SWO♯; IsLeast; isPropLeastOf; extractLeast )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯r using ( leastExistsˢ )
```

<!--en-->
## The setting

We work in the structure `𝒮ʟ`{.Agda} of the constructible universe. Opening it brings into scope the carrier `S`{.Agda} of constructible sets and their membership `_∈ˢ_`{.Agda}, whose truth values are null propositions. Membership between plain sets of `V♯`{.Agda} is the type `_∈ᵗ_`{.Agda}.
<!--zh-->
## 设定

我们在可构造宇宙的结构 `𝒮ʟ`{.Agda} 中工作。打开它，可构造集合的载体 `S`{.Agda} 及其成员关系 `_∈ˢ_`{.Agda} 便进入作用域，后者的真值是零化命题。`V♯`{.Agda} 的普通集合之间的成员关系是类型 `_∈ᵗ_`{.Agda}。
<!--ja-->
## 設定

構成可能宇宙の構造 `𝒮ʟ`{.Agda} の中で考える。これを開くと、構成可能集合の台 `S`{.Agda} とその帰属 `_∈ˢ_`{.Agda} が使えるようになる。この帰属の真理値は零化命題である。`V♯`{.Agda} の普通の集合の間の帰属は型 `_∈ᵗ_`{.Agda} である。
<!--/-->

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The theorem of this chapter is read in the model, and the model reads the constructible universe in the stable reading. The module `ModelL`{.Agda} collects the vocabulary of that reading over `Stable.𝒮ʟ`{.Agda}, among it the record `isZFModel`{.Agda} of the axioms of ZF; `LS`{.Agda} is the stable structure itself and `TV`{.Agda} its truth values. The construction below works in the sheaf reading of the constructible universe and takes from the model only its intersection. Satisfaction of a formula in an environment of constructible sets is again written `γ ⊨ φ`{.Agda}. It is the shared relation of the constructible universe, imported from `L.Constructible`{.Agda}. The lemma `SV.stable∈`{.Agda} of the stable reading of the hierarchy says that membership is stable.
<!--zh-->
本章的定理在模型中解读，而模型在稳定读法中解释可构造宇宙。模块 `ModelL`{.Agda} 汇集 `Stable.𝒮ʟ`{.Agda} 之上这种读法的词汇，其中有 ZF 公理的 record `isZFModel`{.Agda}；`LS`{.Agda} 是稳定结构本身，`TV`{.Agda} 是它的真值。下面的构造在可构造宇宙的层读法中进行，只从模型中取用交。公式在可构造集合的环境中的满足关系仍写作 `γ ⊨ φ`{.Agda}，它是各章共用的可构造宇宙的满足关系，从 `L.Constructible`{.Agda} 导入。累积层级稳定读法中的引理 `SV.stable∈`{.Agda} 说成员关系是稳定的。
<!--ja-->
本章の定理はモデルの中で読まれ、モデルは構成可能宇宙を安定な読み方で読む。モジュール `ModelL`{.Agda} は `Stable.𝒮ʟ`{.Agda} の上のこの読み方の語彙を集めたもので、ZF の公理の record `isZFModel`{.Agda} を含む。`LS`{.Agda} は安定な構造そのもの、`TV`{.Agda} はその真理値である。以下の構成は構成可能宇宙の層の読み方の中で行い、モデルからは共通部分だけを使う。論理式の構成可能集合の環境における充足関係はやはり `γ ⊨ φ`{.Agda} と書く。これは各章が共有する構成可能宇宙の充足関係であり、`L.Constructible`{.Agda} から取り込む。累積階層の安定な読み方の補題 `SV.stable∈`{.Agda} は、帰属が安定であることを述べる。
<!--/-->

```agda
module ModelL = FOL.ZFModel Stable.𝒮ʟ stableTruth
open ModelL using ( isZFModel )
private module LS = ZFStructure Stable.𝒮ʟ
private module TV = TruthValues (stableTruth S)
private module SV = V.Description.Stable {ℓ}
```

<!--en-->
## The least element of a member

A transversal of a family takes one element from each member. In the constructible universe no choice is needed to do this, because every set lies in a stage with a canonical well-ordering, and a nonempty subset of a well-ordered set has a least element. We take from each member of the family its least element for this ordering, and collect all of them by separation.

The formula `Pick c r`{.Agda} describes the elements to be collected, for a set `c`{.Agda} and a set `r`{.Agda} that represents the ordering. It has one free variable `z`{.Agda}. An existential quantifier binds a member `x`{.Agda} of `c`{.Agda}, which enters as a constant, and requires `z`{.Agda} to belong to `x`{.Agda}.
<!--zh-->
## 元素的最小元

一族集合的横截集从每个元素中各取一个元素。在可构造宇宙中，做到这一点不需要选择，因为每个集合都位于带典范良序的[层]{.term-ref #stage}中，而良序集的非空子集有最小元。我们从这一族的每个元素中取出它在此序下的最小元，再用分离把它们全部收集起来。

公式 `Pick c r`{.Agda} 描述要收集的元素，其中 `c`{.Agda} 是一个集合，`r`{.Agda} 是表示该序的集合。它有一个自由变元 `z`{.Agda}。一个存在量词约束 `c`{.Agda} 的元素 `x`{.Agda}，`c`{.Agda} 作为常元进入公式，并要求 `z`{.Agda} 属于 `x`{.Agda}。
<!--ja-->
## 成員の最小元

集合の族の横断集合は、各成員から一つずつ要素を取る。構成可能宇宙ではこれに選択は要らない。どの集合も正準整列順序をもつ段階に入っており、整列順序集合の空でない部分集合には最小元があるからである。族の各成員から、この順序での最小元を取り、それらすべてを分出で集める。

論理式 `Pick c r`{.Agda} は集めるべき要素を記述する。ここで `c`{.Agda} は集合、`r`{.Agda} はその順序を表す集合である。この論理式は自由変数 `z`{.Agda} を一つもつ。存在量化子が `c`{.Agda} の成員 `x`{.Agda} を束縛し、`c`{.Agda} は定数として入る。そして `z`{.Agda} が `x`{.Agda} に属することを要求する。
<!--/-->

```agda
opaque
  Pick : S → S → Formula S 1
  Pick c r =
    ∃̇ ( (var zero ∈̇ con c)
```

<!--en-->
The last conjunct says that nothing in `x`{.Agda} precedes `z`{.Agda}. A second quantifier binds an element `w`{.Agda} of `x`{.Agda}, and `appC r`{.Agda} says that the ordered pair of `w`{.Agda} and `z`{.Agda} belongs to `r`{.Agda}. The conjunct negates the existence of such a `w`{.Agda}. Thus `Pick c r`{.Agda} holds of `z`{.Agda} exactly when `z`{.Agda} is a least element of some member of `c`{.Agda}. The definition is `opaque`{.Agda}, and only the two lemmas below look inside it.
<!--zh-->
最后一个合取项说 `x`{.Agda} 中没有元素先于 `z`{.Agda}。第二个量词约束 `x`{.Agda} 的元素 `w`{.Agda}，`appC r`{.Agda} 说 `w`{.Agda} 与 `z`{.Agda} 的有序对属于 `r`{.Agda}。这个合取项否定这样的 `w`{.Agda} 存在。于是 `Pick c r`{.Agda} 对 `z`{.Agda} 成立，当且仅当 `z`{.Agda} 是 `c`{.Agda} 的某个元素的最小元。定义是 `opaque`{.Agda} 的，只有下面的两条引理看得到它的内部。
<!--ja-->
最後の連言項は、`x`{.Agda} の中に `z`{.Agda} に先行するものがないことを述べる。二つ目の量化子が `x`{.Agda} の要素 `w`{.Agda} を束縛し、`appC r`{.Agda} は `w`{.Agda} と `z`{.Agda} の順序対が `r`{.Agda} に属することを述べる。この連言項はそのような `w`{.Agda} の存在を否定する。したがって `Pick c r`{.Agda} が `z`{.Agda} について成り立つのは、`z`{.Agda} が `c`{.Agda} のある成員の最小元であるときに限る。定義は `opaque`{.Agda} であり、中を見られるのは下の二つの補題だけである。
<!--/-->

```agda
      ∧̇ ( (var (suc zero) ∈̇ var zero)
        ∧̇ (¬̇ ∃̇ ( (var zero ∈̇ var (suc zero)) ∧̇ appC r zero (suc (suc zero)) )) ) )
```

<!--en-->
## The transversal of a family

Fix a model `zf`{.Agda} of ZF in the constructible universe and a set `a`{.Agda} whose members are nonempty and pairwise disjoint. Both hypotheses use the sheaf existential; the theorem at the end of the chapter obtains them from the double negations of the axiom: `inh`{.Agda} says that every member of `a`{.Agda} merely has an element, and `disj`{.Agda} says that two members of `a`{.Agda} that merely share an element are equal. The construction has three parts. A single stage bounds all the elements of members of `a`{.Agda}. In it, the canonical well-ordering gives the least element of each member. Separation then collects these least elements into one set, which meets every member exactly once.
<!--zh-->
## 一族集合的横截集

固定可构造宇宙中的一个 ZF 模型 `zf`{.Agda} 和一个集合 `a`{.Agda}，其元素非空且两两不交。这两个假设都用层化存在量化陈述，本章末尾的定理从公理中的双重否定得到它们：`inh`{.Agda} 说 `a`{.Agda} 的每个元素仅仅有一个元素，`disj`{.Agda} 说 `a`{.Agda} 中仅仅共享一个元素的两个元素相等。构造分三部分。一个[层]{.term-ref #stage}界住 `a`{.Agda} 的元素的所有元素；在其中，典范良序给出每个元素的最小元；然后分离把这些最小元收集成一个集合，它与每个元素恰交于一点。
<!--ja-->
## 族の横断集合

構成可能宇宙の ZF のモデル `zf`{.Agda} と、成員が空でなく互いに素な集合 `a`{.Agda} を固定する。どちらの仮定も層化存在量化で述べられ、章の最後の定理が公理の二重否定からそれらを得る。`inh`{.Agda} は `a`{.Agda} の各成員が単に要素をもつことを、`disj`{.Agda} は `a`{.Agda} の二つの成員が単に共通の要素をもつなら等しいことを述べる。構成は三つの部分からなる。一つの段階が、`a`{.Agda} の成員の要素すべてを上から抑える。その中で正準整列順序が各成員の最小元を与える。そして分出がこれらの最小元を一つの集合に集め、それはどの成員ともちょうど一点で交わる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Trans (zf : isZFModel) (a : S)
             (inh : (x : S) → ⟨ x ∈ˢ a ⟩♯ → ∥ Σ[ y ∶ S ] ⟨ y ∈ˢ x ⟩♯ ∥♯[ ℓ ])
             (disj : (x y : S) → ⟨ x ∈ˢ a ⟩♯ → ⟨ y ∈ˢ a ⟩♯
                   → ∥ Σ[ z ∶ S ] (⟨ z ∈ˢ x ⟩♯ × ⟨ z ∈ˢ y ⟩♯) ∥♯[ ℓ ] → x ≡ y) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
From the model `zf`{.Agda} we use the intersection `_∩_`{.Agda} with its specification. The module `B`{.Agda} is the bounding stage of the set `a`{.Agda} from the preceding chapter.
<!--zh-->
我们使用模型 `zf`{.Agda} 的交 `_∩_`{.Agda} 及其规格。模块 `B`{.Agda} 是上一章中集合 `a`{.Agda} 的上界[层]{.term-ref #stage}。
<!--ja-->
モデル `zf`{.Agda} の共通部分 `_∩_`{.Agda} を、その仕様とともに使う。モジュール `B`{.Agda} は、前の章の集合 `a`{.Agda} の上界となる段階である。
<!--/-->

```agda
  open ModelL.isZFModel zf using ( _∩_; ∩-spec )
  private module B = Bound (a .fst) (a .snd)
```

<!--en-->
**Construction** (`β`{.Agda} `oβ`{.Agda})

- `β`{.Agda} The bounding ordinal of `a`{.Agda}. The stage `Lset β`{.Agda} contains the members of `a`{.Agda} and their members.
- `oβ`{.Agda} It is an ordinal.
<!--zh-->
**构造** (`β`{.Agda} `oβ`{.Agda})

- `β`{.Agda} `a`{.Agda} 的上界序数。[层]{.term-ref #stage} `Lset β`{.Agda} 含有 `a`{.Agda} 的元素及其元素。
- `oβ`{.Agda} 它是序数。
<!--ja-->
**構成** (`β`{.Agda} `oβ`{.Agda})

- `β`{.Agda} `a`{.Agda} の上界順序数。段階 `Lset β`{.Agda} は `a`{.Agda} の成員とその要素を含む。
- `oβ`{.Agda} それは順序数である。
<!--/-->

```agda
  β : V♯
  β = B.boundOrd

  oβ : IsOrd β
  oβ = B.boundOrd-ord
```

<!--en-->
**Construction** (`W`{.Agda} `rel`{.Agda})

- `W`{.Agda} The canonical well-ordering of the members of the stage `Lset β`{.Agda}.
- `rel`{.Agda} The set of the constructible universe that represents it by ordered pairs. It is the second argument of `Pick`{.Agda}.
<!--zh-->
**构造** (`W`{.Agda} `rel`{.Agda})

- `W`{.Agda} [层]{.term-ref #stage} `Lset β`{.Agda} 的成员上的典范良序。
- `rel`{.Agda} 用有序对表示它的、可构造宇宙中的集合。它是 `Pick`{.Agda} 的第二个参数。
<!--ja-->
**構成** (`W`{.Agda} `rel`{.Agda})

- `W`{.Agda} 段階 `Lset β`{.Agda} の成員の上の正準整列順序。
- `rel`{.Agda} それを順序対で表す構成可能宇宙の集合。`Pick`{.Agda} の第二引数である。
<!--/-->

```agda
  W : SWO♯ (Mem (Lset β))
  W = B.boundOrder

  rel : S
  rel = B.orderL
```

<!--en-->
**Construction** (`elt`{.Agda}) A member `m`{.Agda} of `Lset β`{.Agda} is a set of `V♯`{.Agda} with a proof of membership. The stage of an ordinal consists of constructible sets, by `Lset→isL`{.Agda}, so `elt m`{.Agda} is an element of `S`{.Agda}.
<!--zh-->
**构造** (`elt`{.Agda}) `Lset β`{.Agda} 的成员 `m`{.Agda} 是 `V♯`{.Agda} 的一个集合连同成员关系的证明。序数的[层]{.term-ref #stage}由可构造集合组成，这是 `Lset→isL`{.Agda}，所以 `elt m`{.Agda} 是 `S`{.Agda} 的元素。
<!--ja-->
**構成** (`elt`{.Agda}) `Lset β`{.Agda} の成員 `m`{.Agda} は、`V♯`{.Agda} の集合に帰属の証明を添えたものである。順序数の段階は構成可能集合からなる (`Lset→isL`{.Agda})。したがって `elt m`{.Agda} は `S`{.Agda} の要素である。
<!--/-->

```agda
  elt : Mem (Lset β) → S
  elt m = m .fst , Lset→isL β oβ (m .fst) (m .snd)
```

<!--en-->
**Definition** (`Cell`{.Agda}) For `x`{.Agda} in `S`{.Agda} and a member `m`{.Agda} of the stage, `Cell x m`{.Agda} is the truth value that `m`{.Agda} belongs to `x`{.Agda}. It is a null proposition, as the search for least elements requires of the property it searches.
<!--zh-->
**定义** (`Cell`{.Agda}) 对 `S`{.Agda} 的 `x`{.Agda} 与[层]{.term-ref #stage}的成员 `m`{.Agda}，`Cell x m`{.Agda} 是「`m`{.Agda} 属于 `x`{.Agda}」的真值。它是零化命题，这正是最小元搜索对所搜索的性质提出的要求。
<!--ja-->
**定義** (`Cell`{.Agda}) `S`{.Agda} の `x`{.Agda} と段階の成員 `m`{.Agda} に対し、`Cell x m`{.Agda} は「`m`{.Agda} が `x`{.Agda} に属する」という真理値である。それは零化命題であり、最小元の探索が、探索する性質に要求するとおりである。
<!--/-->

```agda
  Cell : S → Mem (Lset β) → Ω♯⁺ ℓ
  Cell x m = m .fst ∈ x .fst
```

<!--en-->
**Construction** (`setMem`{.Agda} `sheafMem`{.Agda})

- `setMem`{.Agda} The type of members of `Lset β`{.Agda} is a set. It is a Σ type over `V♯`{.Agda}, which is a set (`trunc`{.Agda}), with propositional fibres.
- `sheafMem`{.Agda} It is also a sheaf, because `V♯`{.Agda} is a sheaf (`isSheafV♯`{.Agda}) and the fibres are null propositions.

These two facts let us extract an actual least element from a sheaf existential of one.
<!--zh-->
**构造** (`setMem`{.Agda} `sheafMem`{.Agda})

- `setMem`{.Agda} `Lset β`{.Agda} 的成员类型是集合。它是 `V♯`{.Agda} 上纤维为命题的 Σ 类型，而 `V♯`{.Agda} 是集合 (`trunc`{.Agda})。
- `sheafMem`{.Agda} 它也是[层]{.term-ref #sheaf}，因为 `V♯`{.Agda} 是[层]{.term-ref #sheaf} (`isSheafV♯`{.Agda})，而纤维是零化命题。

有了这两个事实，就能从一个最小元的层化存在量化中取出实际的最小元。
<!--ja-->
**構成** (`setMem`{.Agda} `sheafMem`{.Agda})

- `setMem`{.Agda} `Lset β`{.Agda} の成員の型は集合である。それは `V♯`{.Agda} の上の、ファイバーが命題である Σ 型で、`V♯`{.Agda} は集合 (`trunc`{.Agda}) である。
- `sheafMem`{.Agda} それは層でもある。`V♯`{.Agda} が層 (`isSheafV♯`{.Agda}) であり、ファイバーが零化命題だからである。

この二つの事実により、最小元の層化存在量化から実際の最小元を取り出せる。
<!--/-->

```agda
  private
    setMem : isSet (Mem (Lset β))
    setMem = isSetΣ trunc (λ x → isProp→isSet ((x ∈ Lset β) .fst .snd))

    sheafMem : isSheaf ℓ (Mem (Lset β))
    sheafMem = isSheafΣnull isSheafV♯ (λ x → (x ∈ Lset β) .fst) (λ x → (x ∈ Lset β) .snd)
```

<!--en-->
**Definition** (`Least′`{.Agda}) The relation `Least′ x z`{.Agda} says that the element `z`{.Agda} of `S`{.Agda} is a least element of `x`{.Agda}: it lies in the stage, as a member `z .fst`{.Agda}, and is least in `W`{.Agda} among the members of the stage that belong to `x`{.Agda}.
<!--zh-->
**定义** (`Least′`{.Agda}) 关系 `Least′ x z`{.Agda} 说 `S`{.Agda} 的元素 `z`{.Agda} 是 `x`{.Agda} 的最小元：它作为成员 `z .fst`{.Agda} 位于该[层]{.term-ref #stage}中，并且在 `W`{.Agda} 中，是该[层]{.term-ref #stage}里属于 `x`{.Agda} 的成员中最小的。
<!--ja-->
**定義** (`Least′`{.Agda}) 関係 `Least′ x z`{.Agda} は、`S`{.Agda} の要素 `z`{.Agda} が `x`{.Agda} の最小元であることを述べる。それは成員 `z .fst`{.Agda} として段階の中にあり、`x`{.Agda} に属する段階の成員のうち `W`{.Agda} で最小である。
<!--/-->

```agda
  Least′ : S → S → Type (ℓ-suc ℓ)
  Least′ x z = Σ[ h ∶ z .fst ∈ᵗ Lset β ] IsLeast W (Cell x) (z .fst , h)
```

<!--en-->
**Lemma** (`members`{.Agda}) Every member `x`{.Agda} of `a`{.Agda} merely has a member in the stage. By `inh`{.Agda} there merely is an element `y`{.Agda} of `x`{.Agda}, and since `y`{.Agda} belongs to a member of `a`{.Agda}, it lies in the bounding stage by `bound-below₂`{.Agda}. The lemma is private to the module.
<!--zh-->
**引理** (`members`{.Agda}) `a`{.Agda} 的每个元素 `x`{.Agda} 在该[层]{.term-ref #stage}中仅仅有一个成员。由 `inh`{.Agda}，`x`{.Agda} 仅仅有一个元素 `y`{.Agda}，而 `y`{.Agda} 属于 `a`{.Agda} 的一个元素，所以由 `bound-below₂`{.Agda}，它位于上界[层]{.term-ref #stage}中。这条引理是模块私有的。
<!--ja-->
**補題** (`members`{.Agda}) `a`{.Agda} の各成員 `x`{.Agda} は、段階の中に単に成員をもつ。`inh`{.Agda} により `x`{.Agda} は単に要素 `y`{.Agda} をもち、`y`{.Agda} は `a`{.Agda} の成員に属するので、`bound-below₂`{.Agda} により上界の段階に入る。この補題はモジュールの内部に限る。
<!--/-->

```agda
  private
    members : (x : S) → ⟨ x ∈ˢ a ⟩♯ → ∥ Σ[ m ∶ Mem (Lset β) ] ⟨ Cell x m ⟩♯ ∥♯[ ℓ ]
    members x x∈a = map♯ atMember (inh x x∈a)
      where
```

<!--en-->
The function `atMember`{.Agda} turns a witness `y`{.Agda} of `inh`{.Agda} into a member of the stage that belongs to `x`{.Agda}, and `map♯`{.Agda} applies it under the sheaf existential.
<!--zh-->
函数 `atMember`{.Agda} 把 `inh`{.Agda} 的见证 `y`{.Agda} 变成属于 `x`{.Agda} 的、该[层]{.term-ref #stage}的成员，`map♯`{.Agda} 在层化存在量化之下应用它。
<!--ja-->
関数 `atMember`{.Agda} は `inh`{.Agda} の証人 `y`{.Agda} を、`x`{.Agda} に属する段階の成員に変え、`map♯`{.Agda} が層化存在量化の下でそれを適用する。
<!--/-->

```agda
      atMember : Σ[ y ∶ S ] ⟨ y ∈ˢ x ⟩♯ → Σ[ m ∶ Mem (Lset β) ] ⟨ Cell x m ⟩♯
      atMember (y , y∈x) = (y .fst , bound-below₂ (a .fst) (a .snd) (x .fst) (y .fst) y∈x x∈a) , y∈x
```

<!--en-->
**Construction** (`Predecessor`{.Agda} `Out`{.Agda})

- `Predecessor`{.Agda} The type `Predecessor x z w`{.Agda} says that `w`{.Agda} belongs to `x`{.Agda} and precedes `z`{.Agda}: the environment `w ∷ x ∷ z ∷ []`{.Agda} satisfies the formula `appC rel`{.Agda}, that the pair of `w`{.Agda} and `z`{.Agda} belongs to `rel`{.Agda}. This is the situation that the last conjunct of `Pick`{.Agda} excludes.
- `Out`{.Agda} The type `Out z`{.Agda} says that `z`{.Agda} is merely a least element of some member of `a`{.Agda}. It is the content that a satisfied `Pick a rel`{.Agda} yields, once the formula is read.
<!--zh-->
**构造** (`Predecessor`{.Agda} `Out`{.Agda})

- `Predecessor`{.Agda} 类型 `Predecessor x z w`{.Agda} 说 `w`{.Agda} 属于 `x`{.Agda} 且先于 `z`{.Agda}：环境 `w ∷ x ∷ z ∷ []`{.Agda} 满足公式 `appC rel`{.Agda}，即 `w`{.Agda} 与 `z`{.Agda} 的有序对属于 `rel`{.Agda}。这正是 `Pick`{.Agda} 的最后一个合取项所排除的情形。
- `Out`{.Agda} 类型 `Out z`{.Agda} 说 `z`{.Agda} 仅仅是 `a`{.Agda} 的某个元素的最小元。它是读出被满足的 `Pick a rel`{.Agda} 所得的内容。
<!--ja-->
**構成** (`Predecessor`{.Agda} `Out`{.Agda})

- `Predecessor`{.Agda} 型 `Predecessor x z w`{.Agda} は、`w`{.Agda} が `x`{.Agda} に属し `z`{.Agda} に先行することを述べる。環境 `w ∷ x ∷ z ∷ []`{.Agda} が論理式 `appC rel`{.Agda}、つまり `w`{.Agda} と `z`{.Agda} の順序対が `rel`{.Agda} に属することを満たす。`Pick`{.Agda} の最後の連言項が排除するのは、この場合である。
- `Out`{.Agda} 型 `Out z`{.Agda} は、`z`{.Agda} が単に `a`{.Agda} のある成員の最小元であることを述べる。満たされた `Pick a rel`{.Agda} を読み出して得られる内容である。
<!--/-->

```agda
    Predecessor : S → S → S → Type (ℓ-suc ℓ)
    Predecessor x z w = ⟨ w ∈ˢ x ⟩♯ × ⟨ (w ∷ x ∷ z ∷ []) ⊨ appC rel zero (suc (suc zero)) ⟩♯

    Out : S → Type (ℓ-suc ℓ)
    Out z = ∥ Σ[ x ∶ S ] (⟨ x ∈ˢ a ⟩♯ × Least′ x z) ∥♯[ ℓ ]
```

<!--en-->
**Lemma** (`least`{.Agda}) Every member `x`{.Agda} of `a`{.Agda} has an actual least member in the stage, with its leastness. The stage has a small presentation `⟪ Lset β ⟫≃`{.Agda}, and membership has small copies `∈-small`{.Agda}, so `leastExistsˢ`{.Agda} turns the merely present member given by `members`{.Agda} into a merely present least member, with no assumption beyond them. Then `extractLeast`{.Agda}, which needs the set and the sheaf of members, turns it into an actual one.
<!--zh-->
**引理** (`least`{.Agda}) `a`{.Agda} 的每个元素 `x`{.Agda} 在该[层]{.term-ref #stage}中都有一个实际的最小成员，并带着它的最小性。该[层]{.term-ref #stage}有小呈现 `⟪ Lset β ⟫≃`{.Agda}，而成员关系有小副本 `∈-small`{.Agda}，所以 `leastExistsˢ`{.Agda} 把 `members`{.Agda} 给出的「仅仅存在」的成员变成「仅仅存在」的最小成员，除它们之外不需要任何假设。再由需要成员类型是集合且是[层]{.term-ref #sheaf}的 `extractLeast`{.Agda}，把它变成实际的最小成员。
<!--ja-->
**補題** (`least`{.Agda}) `a`{.Agda} の各成員 `x`{.Agda} は、段階の中に実際の最小の成員を、その最小性とともにもつ。段階には小さな提示 `⟪ Lset β ⟫≃`{.Agda} があり、帰属には小さな複製 `∈-small`{.Agda} があるので、`leastExistsˢ`{.Agda} は `members`{.Agda} が与える単に存在する成員を単に存在する最小の成員に変える。それらのほかに仮定は要らない。次に、成員の型が集合かつ層であることを要する `extractLeast`{.Agda} が、それを実際の最小の成員に変える。
<!--/-->

```agda
  opaque
    least : (x : S) → ⟨ x ∈ˢ a ⟩♯ → Σ[ m ∶ Mem (Lset β) ] IsLeast W (Cell x) m
    least x x∈a = extractLeast W setMem sheafMem (Cell x)
      (leastExistsˢ W ⟪ Lset β ⟫≃ (Cell x) (λ m → ∈-small (m .fst) (x .fst)) (members x x∈a))
```

<!--en-->
**Lemma** (`pick-in`{.Agda}) If `z`{.Agda} is a least element of a member `x`{.Agda} of `a`{.Agda}, then `Pick a rel`{.Agda} is satisfied at `z`{.Agda}.
<!--zh-->
**引理** (`pick-in`{.Agda}) 若 `z`{.Agda} 是 `a`{.Agda} 的元素 `x`{.Agda} 的最小元，则 `Pick a rel`{.Agda} 在 `z`{.Agda} 处被满足。
<!--ja-->
**補題** (`pick-in`{.Agda}) `z`{.Agda} が `a`{.Agda} の成員 `x`{.Agda} の最小元なら、`Pick a rel`{.Agda} は `z`{.Agda} で満たされる。
<!--/-->

```agda
  opaque
    unfolding Pick

    pick-in : (x : S) → ⟨ x ∈ˢ a ⟩♯ → (z : S) → Least′ x z → ⟨ (z ∷ []) ⊨ Pick a rel ⟩♯
```

<!--en-->
**Proof** The existential witness is `x`{.Agda}, and the first two conjuncts are `x∈a`{.Agda} and `z∈x`{.Agda}. What remains is the refutation `neg`{.Agda}, that no predecessor of `z`{.Agda} in `x`{.Agda} merely exists.
<!--zh-->
**证明** 存在见证是 `x`{.Agda}，前两个合取项是 `x∈a`{.Agda} 与 `z∈x`{.Agda}。剩下的是反驳 `neg`{.Agda}：`x`{.Agda} 中不存在 `z`{.Agda} 的前驱，即使是仅仅存在也不行。
<!--ja-->
**証明** 存在の証人は `x`{.Agda} であり、最初の二つの連言項は `x∈a`{.Agda} と `z∈x`{.Agda} である。残るのは反駁 `neg`{.Agda}、すなわち `x`{.Agda} の中に `z`{.Agda} の前者が単にであっても存在しないことである。
<!--/-->

```agda
    pick-in x x∈a z (hz , (z∈x , mini)) = ∣ x , (x∈a , (z∈x , neg)) ∣♯
      where
```

<!--en-->
Suppose a predecessor `w`{.Agda} of `z`{.Agda} in `x`{.Agda} is given. The minimality `mini`{.Agda} of `z`{.Agda} refutes it, once `w`{.Agda} is seen as a member of the stage that is below `z`{.Agda} in `W`{.Agda}.
<!--zh-->
设给定 `x`{.Agda} 中 `z`{.Agda} 的一个前驱 `w`{.Agda}。只要把 `w`{.Agda} 看作该[层]{.term-ref #stage}中在 `W`{.Agda} 里低于 `z`{.Agda} 的成员，`z`{.Agda} 的极小性 `mini`{.Agda} 就反驳了它。
<!--ja-->
`x`{.Agda} の中の `z`{.Agda} の前者 `w`{.Agda} が与えられたとする。`w`{.Agda} を `W`{.Agda} で `z`{.Agda} より下にある段階の成員とみなせば、`z`{.Agda} の極小性 `mini`{.Agda} がそれを反駁する。
<!--/-->

```agda
      noPredecessor : Σ[ w ∶ S ] Predecessor x z w → ⊥₀
      noPredecessor (w , (w∈x , hap)) = mini (w .fst , hw) w∈x lt
        where
```

<!--en-->
For this, `w`{.Agda} lies in the stage because it belongs to a member of `a`{.Agda}, again by `bound-below₂`{.Agda}. The satisfaction of `appC`{.Agda} becomes the membership of the pair of `w`{.Agda} and `z`{.Agda} in `rel`{.Agda}, by `appC-adequate`{.Agda}.
<!--zh-->
为此，`w`{.Agda} 位于该[层]{.term-ref #stage}中，因为它属于 `a`{.Agda} 的一个元素，这仍是 `bound-below₂`{.Agda}。`appC`{.Agda} 的满足关系由 `appC-adequate`{.Agda} 变成 `w`{.Agda} 与 `z`{.Agda} 的有序对属于 `rel`{.Agda}。
<!--ja-->
そのために、`w`{.Agda} は `a`{.Agda} の成員に属するので、やはり `bound-below₂`{.Agda} により段階に入る。`appC`{.Agda} の充足は、`appC-adequate`{.Agda} により、`w`{.Agda} と `z`{.Agda} の順序対が `rel`{.Agda} に属することになる。
<!--/-->

```agda
        hw : w .fst ∈ᵗ Lset β
        hw = bound-below₂ (a .fst) (a .snd) (x .fst) (w .fst) w∈x x∈a
        hpr : pr (w .fst) (z .fst) ∈ᵗ rel .fst
        hpr = subst ⟨_⟩♯ (appC-adequate rel zero (suc (suc zero)) (w ∷ x ∷ z ∷ [])) hap
```

<!--en-->
The representing set reflects the order: `B.orderL-rep`{.Agda} turns the membership of the pair in `rel`{.Agda} into the relation `lt`{.Agda} of `w`{.Agda} below `z`{.Agda} in `W`{.Agda}.
<!--zh-->
表示集合反映这个序：`B.orderL-rep`{.Agda} 把有序对属于 `rel`{.Agda} 变成 `w`{.Agda} 在 `W`{.Agda} 中低于 `z`{.Agda} 的关系 `lt`{.Agda}。
<!--ja-->
表現する集合は順序を反映する。`B.orderL-rep`{.Agda} は、順序対が `rel`{.Agda} に属することを、`W`{.Agda} で `w`{.Agda} が `z`{.Agda} より下にあるという関係 `lt`{.Agda} に変える。
<!--/-->

```agda
        lt : relOf W (w .fst , hw) (z .fst , hz)
        lt = B.orderL-rep (w .fst , hw) (z .fst , hz) hpr
```

<!--en-->
A predecessor that merely exists is refuted too. The goal is the empty type, which is null (`null⊥`{.Agda}), so `rec♯`{.Agda} eliminates the sheaf existential into `noPredecessor`{.Agda}, and the result is lifted to the level of the truth values of `S`{.Agda}.
<!--zh-->
仅仅存在的前驱同样被反驳。目标是空类型，它是零化命题 (`null⊥`{.Agda})，所以 `rec♯`{.Agda} 把层化存在量化消去到 `noPredecessor`{.Agda} 中，结果再抬升到 `S`{.Agda} 的真值所在的等级。
<!--ja-->
単に存在する前者もやはり反駁される。目標は空型で零化命題 (`null⊥`{.Agda}) なので、`rec♯`{.Agda} が層化存在量化を `noPredecessor`{.Agda} へ除去し、結果は `S`{.Agda} の真理値のレベルへ持ち上げられる。
<!--/-->

```agda
      neg : ∥ Σ[ w ∶ S ] Predecessor x z w ∥♯[ ℓ ] → Lift {j = ℓ-suc ℓ} ⊥₀
      neg q = lift (rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ t → lift (noPredecessor t)) q .lower)
```

<!--en-->
**Lemma** (`pick-out`{.Agda}) Conversely, if `Pick a rel`{.Agda} is satisfied at `z`{.Agda}, then `Out z`{.Agda} holds: merely, `z`{.Agda} is a least element of some member of `a`{.Agda}. The goal `Out z`{.Agda} is a sheaf existential, so `map♯`{.Agda} lets us use the witnesses of the formula.
<!--zh-->
**引理** (`pick-out`{.Agda}) 反过来，若 `Pick a rel`{.Agda} 在 `z`{.Agda} 处被满足，则 `Out z`{.Agda} 成立：`z`{.Agda} 仅仅是 `a`{.Agda} 的某个元素的最小元。目标 `Out z`{.Agda} 是层化存在量化，所以 `map♯`{.Agda} 让我们可以使用公式的见证。
<!--ja-->
**補題** (`pick-out`{.Agda}) 逆に、`Pick a rel`{.Agda} が `z`{.Agda} で満たされるなら `Out z`{.Agda} が成り立つ。すなわち `z`{.Agda} は `a`{.Agda} のある成員の最小元である。ただし単に存在するという意味でである。目標 `Out z`{.Agda} は層化存在量化なので、`map♯`{.Agda} により論理式の証人を使える。
<!--/-->

```agda
    pick-out : (z : S) → ⟨ (z ∷ []) ⊨ Pick a rel ⟩♯ → Out z
    pick-out z = map♯ atTwo
      where
```

<!--en-->
The formula supplies a member `x`{.Agda} of `a`{.Agda}, a proof `z∈x`{.Agda} that `z`{.Agda} belongs to it, and the refutation `neg`{.Agda} of a predecessor. We must show that `z`{.Agda} is a least element of `x`{.Agda}.
<!--zh-->
公式给出 `a`{.Agda} 的一个元素 `x`{.Agda}、`z`{.Agda} 属于它的证明 `z∈x`{.Agda}，以及前驱不存在的反驳 `neg`{.Agda}。我们要证明 `z`{.Agda} 是 `x`{.Agda} 的最小元。
<!--ja-->
論理式は、`a`{.Agda} の成員 `x`{.Agda}、`z`{.Agda} がそれに属するという証明 `z∈x`{.Agda}、前者の反駁 `neg`{.Agda} を供給する。`z`{.Agda} が `x`{.Agda} の最小元であることを示さなければならない。
<!--/-->

```agda
      atTwo : Σ[ x ∶ S ] (⟨ x ∈ˢ a ⟩♯ × (⟨ z ∈ˢ x ⟩♯ × (∥ Σ[ w ∶ S ] Predecessor x z w ∥♯[ ℓ ] → Lift {j = ℓ-suc ℓ} ⊥₀)))
            → Σ[ x ∶ S ] (⟨ x ∈ˢ a ⟩♯ × Least′ x z)
      atTwo (x , (x∈a , (z∈x , neg))) = x , (x∈a , (hz , (z∈x , mini)))
```

<!--en-->
First, `z`{.Agda} lies in the stage, since it belongs to a member of `a`{.Agda}.
<!--zh-->
首先，`z`{.Agda} 位于该[层]{.term-ref #stage}中，因为它属于 `a`{.Agda} 的一个元素。
<!--ja-->
まず、`z`{.Agda} は `a`{.Agda} の成員に属するので、段階に入る。
<!--/-->

```agda
        where
        hz : z .fst ∈ᵗ Lset β
        hz = bound-below₂ (a .fst) (a .snd) (x .fst) (z .fst) z∈x x∈a
```

<!--en-->
Minimality: let a member `b`{.Agda} of the stage belong to `x`{.Agda} and lie below `z`{.Agda}. Then `b`{.Agda} is a predecessor of `z`{.Agda} in `x`{.Agda}, so `neg`{.Agda} refutes it, once `b`{.Agda} is made an element of `S`{.Agda} by `elt`{.Agda}.
<!--zh-->
极小性：设该[层]{.term-ref #stage}的成员 `b`{.Agda} 属于 `x`{.Agda} 且低于 `z`{.Agda}。那么 `b`{.Agda} 是 `x`{.Agda} 中 `z`{.Agda} 的前驱，所以只要用 `elt`{.Agda} 把 `b`{.Agda} 变成 `S`{.Agda} 的元素，`neg`{.Agda} 就反驳了它。
<!--ja-->
極小性。段階の成員 `b`{.Agda} が `x`{.Agda} に属し `z`{.Agda} より下にあるとする。すると `b`{.Agda} は `x`{.Agda} における `z`{.Agda} の前者なので、`b`{.Agda} を `elt`{.Agda} で `S`{.Agda} の要素にすれば `neg`{.Agda} がそれを反駁する。
<!--/-->

```agda
        mini : (b : Mem (Lset β)) → ⟨ Cell x b ⟩♯ → relOf W b (z .fst , hz) → ⊥₀
        mini b b∈x lt = lower (neg ∣ elt b , (b∈x , hap) ∣♯)
          where
```

<!--en-->
It remains to show that `b`{.Agda} satisfies `appC`{.Agda}. The representing set contains the pair of `b`{.Agda} and `z`{.Agda}, by `B.orderL-fill`{.Agda}, and `appC-adequate`{.Agda}, read backwards, gives the satisfaction.
<!--zh-->
还需证明 `b`{.Agda} 满足 `appC`{.Agda}。表示集合含有 `b`{.Agda} 与 `z`{.Agda} 的有序对，这是 `B.orderL-fill`{.Agda}；把 `appC-adequate`{.Agda} 倒过来读，就得到满足关系。
<!--ja-->
残るのは `b`{.Agda} が `appC`{.Agda} を満たすことを示すことである。表現する集合は `b`{.Agda} と `z`{.Agda} の順序対を含み (`B.orderL-fill`{.Agda})、`appC-adequate`{.Agda} を逆向きに読めば充足が得られる。
<!--/-->

```agda
          hpr : pr (b .fst) (z .fst) ∈ᵗ rel .fst
          hpr = B.orderL-fill b (z .fst , hz) lt
          hap : ⟨ (elt b ∷ x ∷ z ∷ []) ⊨ appC rel zero (suc (suc zero)) ⟩♯
          hap = subst ⟨_⟩♯ (sym (appC-adequate rel zero (suc (suc zero)) (elt b ∷ x ∷ z ∷ []))) hpr
```

<!--en-->
**Construction** (`transversalSet`{.Agda}) The transversal is cut out of the stage by separation for every formula, `hasSeparationL`{.Agda}, in the sheaf reading. The stage is an element of `S`{.Agda} by `LsetS`{.Agda}, and the formula is `Pick a rel`{.Agda}. By the specification of separation, the set `transversalSet`{.Agda} consists of the elements of the stage that satisfy `Pick a rel`{.Agda}, that is, of the least elements of the members of `a`{.Agda}.
<!--zh-->
**构造** (`transversalSet`{.Agda}) 横截集由层读法中对任意公式的分离 `hasSeparationL`{.Agda} 从该[层]{.term-ref #stage}中截出。该[层]{.term-ref #stage}由 `LsetS`{.Agda} 成为 `S`{.Agda} 的元素，公式是 `Pick a rel`{.Agda}。按分离的规格，集合 `transversalSet`{.Agda} 由该[层]{.term-ref #stage}中满足 `Pick a rel`{.Agda} 的元素组成，也就是 `a`{.Agda} 的各元素的最小元。
<!--ja-->
**構成** (`transversalSet`{.Agda}) 横断集合は、層の読み方での任意の論理式による分出 `hasSeparationL`{.Agda} によって段階から切り出される。段階は `LsetS`{.Agda} により `S`{.Agda} の要素となり、論理式は `Pick a rel`{.Agda} である。分出の仕様により、集合 `transversalSet`{.Agda} は、段階の要素のうち `Pick a rel`{.Agda} を満たすもの、すなわち `a`{.Agda} の各成員の最小元からなる。
<!--/-->

```agda
  transversalSet : S
  transversalSet = hasSeparationL (LsetS β oβ) (Pick a rel) .fst .fst
```

<!--en-->
**Construction** (`inC`{.Agda} `outC`{.Agda})

- `inC`{.Agda} An element of the stage that satisfies `Pick a rel`{.Agda} belongs to `transversalSet`{.Agda}.
- `outC`{.Agda} An element of `transversalSet`{.Agda} satisfies `Pick a rel`{.Agda}.

Both follow from the specification of separation: an element belongs to `transversalSet`{.Agda} exactly when it lies in the stage and satisfies `Pick a rel`{.Agda}.
<!--zh-->
**构造** (`inC`{.Agda} `outC`{.Agda})

- `inC`{.Agda} 该[层]{.term-ref #stage}中满足 `Pick a rel`{.Agda} 的元素属于 `transversalSet`{.Agda}。
- `outC`{.Agda} `transversalSet`{.Agda} 的元素满足 `Pick a rel`{.Agda}。

两者都来自分离的规格：元素属于 `transversalSet`{.Agda}，当且仅当它位于该[层]{.term-ref #stage}中并满足 `Pick a rel`{.Agda}。
<!--ja-->
**構成** (`inC`{.Agda} `outC`{.Agda})

- `inC`{.Agda} `Pick a rel`{.Agda} を満たす段階の要素は `transversalSet`{.Agda} に属する。
- `outC`{.Agda} `transversalSet`{.Agda} の要素は `Pick a rel`{.Agda} を満たす。

どちらも分出の仕様から従う。要素が `transversalSet`{.Agda} に属するのは、それが段階に入り `Pick a rel`{.Agda} を満たすときに限る。
<!--/-->

```agda
  private
    inC : (z : S) → z .fst ∈ᵗ Lset β → ⟨ (z ∷ []) ⊨ Pick a rel ⟩♯ → ⟨ z ∈ˢ transversalSet ⟩♯
    inC z hL hp = subst ⟨_⟩♯ (sym (hasSeparationL (LsetS β oβ) (Pick a rel) .fst .snd z)) (hL , hp)

    outC : (z : S) → ⟨ z ∈ˢ transversalSet ⟩♯ → ⟨ (z ∷ []) ⊨ Pick a rel ⟩♯
    outC z h = (subst ⟨_⟩♯ (hasSeparationL (LsetS β oβ) (Pick a rel) .fst .snd z) h) .snd
```

<!--en-->
It remains to show that `transversalSet`{.Agda} meets each member of `a`{.Agda} exactly once. Fix a member `x`{.Agda}. Its intersection with the transversal should contain exactly its least element, and disjointness is what excludes the least elements of the other members.
<!--zh-->
还需证明 `transversalSet`{.Agda} 与 `a`{.Agda} 的每个元素恰交于一点。固定一个元素 `x`{.Agda}。它与横截集的交应当恰含它自己的最小元，而不交性排除了其他元素的最小元。
<!--ja-->
残るのは、`transversalSet`{.Agda} が `a`{.Agda} の各成員とちょうど一点で交わることを示すことである。成員 `x`{.Agda} を固定する。それと横断集合の共通部分は、その最小元だけを含むはずであり、互いに素であることが他の成員の最小元を排除する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Cut (x : S) (x∈a : ⟨ x ∈ˢ a ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The least member of `x`{.Agda} in the stage is `m`{.Agda}, with its leastness `lm`{.Agda}, both given by `least`{.Agda}.
<!--zh-->
`x`{.Agda} 在该[层]{.term-ref #stage}中的最小成员是 `m`{.Agda}，其最小性为 `lm`{.Agda}，二者都由 `least`{.Agda} 给出。
<!--ja-->
`x`{.Agda} の段階での最小の成員は `m`{.Agda} であり、その最小性は `lm`{.Agda} である。どちらも `least`{.Agda} が与える。
<!--/-->

```agda
    private
      m : Mem (Lset β)
      m = least x x∈a .fst

      lm : IsLeast W (Cell x) m
      lm = least x x∈a .snd
```

<!--en-->
The candidate for the unique element is `m`{.Agda}, regarded as an element `z₀`{.Agda} of `S`{.Agda}.
<!--zh-->
唯一元素的候选是 `m`{.Agda}，把它看作 `S`{.Agda} 的元素 `z₀`{.Agda}。
<!--ja-->
唯一の要素の候補は `m`{.Agda} であり、それを `S`{.Agda} の要素 `z₀`{.Agda} とみなす。
<!--/-->

```agda
      z₀ : S
      z₀ = elt m
```

<!--en-->
By the specification of the intersection, an element belongs to `transversalSet ∩ x`{.Agda} exactly when it belongs to both sets. The specification is stated in the stable reading of the model; `SV.∈←`{.Agda} and `SV.∈→`{.Agda} pass between its sealed membership and the membership type.
<!--zh-->
按交的规格，元素属于 `transversalSet ∩ x`{.Agda}，当且仅当它同时属于两个集合。这个规格在模型的稳定读法中陈述；`SV.∈←`{.Agda} 与 `SV.∈→`{.Agda} 在其封住的成员关系与成员关系类型之间往返。
<!--ja-->
共通部分の仕様により、要素が `transversalSet ∩ x`{.Agda} に属するのは、両方の集合に属するときに限る。この仕様はモデルの安定な読み方で述べられており、`SV.∈←`{.Agda} と `SV.∈→`{.Agda} がその封じられた帰属と帰属の型の間を行き来する。
<!--/-->

```agda
      inMeet : (z : S) → ⟨ z ∈ˢ transversalSet ⟩♯ → ⟨ z ∈ˢ x ⟩♯ → ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯
      inMeet z hc hx = SV.∈→ (subst ⟨_⟩♯ (sym (∩-spec transversalSet x z)) (SV.∈← hc , SV.∈← hx))

      outMeet : (z : S) → ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯ → ⟨ z ∈ˢ transversalSet ⟩♯ × ⟨ z ∈ˢ x ⟩♯
      outMeet z h = SV.∈→ (both .fst) , SV.∈→ (both .snd)
        where both = subst ⟨_⟩♯ (∩-spec transversalSet x z) (SV.∈← h)
```

<!--en-->
**Construction** (`centre`{.Agda}) The element `z₀`{.Agda} belongs to the intersection. It is in `transversalSet`{.Agda} because it is a least element of `x`{.Agda} (`pick-in`{.Agda} and `inC`{.Agda}), and in `x`{.Agda} because that is the first part of `lm`{.Agda}.
<!--zh-->
**构造** (`centre`{.Agda}) 元素 `z₀`{.Agda} 属于这个交。它在 `transversalSet`{.Agda} 中，因为它是 `x`{.Agda} 的最小元 (`pick-in`{.Agda} 与 `inC`{.Agda})；它在 `x`{.Agda} 中，因为这是 `lm`{.Agda} 的第一部分。
<!--ja-->
**構成** (`centre`{.Agda}) 要素 `z₀`{.Agda} はこの共通部分に属する。それが `transversalSet`{.Agda} に入るのは、`x`{.Agda} の最小元だからであり (`pick-in`{.Agda} と `inC`{.Agda})、`x`{.Agda} に入るのは、これが `lm`{.Agda} の第一の部分だからである。
<!--/-->

```agda
      centre : Σ[ z ∶ S ] ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯
      centre = z₀ , inMeet z₀ (inC z₀ (m .snd) (pick-in x x∈a z₀ (m .snd , lm))) (lm .fst)
```

<!--en-->
**Lemma** (`same`{.Agda}) Every element `z`{.Agda} of the intersection is `m`{.Agda}. The goal is a path in `V♯`{.Agda}, which is a null proposition by the separation constructor `sep`{.Agda}. So we may eliminate the sheaf existential `pick-out`{.Agda} gives, applied to the part of `z`{.Agda} in `transversalSet`{.Agda}, with `rec♯`{.Agda}.
<!--zh-->
**引理** (`same`{.Agda}) 交中的每个元素 `z`{.Agda} 都是 `m`{.Agda}。目标是 `V♯`{.Agda} 中的一条路径，由分离构造子 `sep`{.Agda} 它是零化命题。所以可以用 `rec♯`{.Agda} 消去 `pick-out`{.Agda} 作用于 `z`{.Agda} 属于 `transversalSet`{.Agda} 的那一部分所给出的层化存在量化。
<!--ja-->
**補題** (`same`{.Agda}) 共通部分のどの要素 `z`{.Agda} も `m`{.Agda} である。目標は `V♯`{.Agda} のパスであり、分出の構成子 `sep`{.Agda} によって零化命題である。したがって `rec♯`{.Agda} で、`z`{.Agda} が `transversalSet`{.Agda} に属するという部分に `pick-out`{.Agda} を適用して得られる層化存在量化を除去できる。
<!--/-->

```agda
      same : (z : S) → ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯ → z .fst ≡ m .fst
      same z h = rec♯ ((z .fst ≡ m .fst) , trunc (z .fst) (m .fst)) (λ P d f → sep P d (z .fst) (m .fst) f)
        atOut (pick-out z (outC z ((outMeet z h) .fst)))
```

<!--en-->
The element `z`{.Agda} also belongs to `x`{.Agda}, by the second part of the membership in the intersection.
<!--zh-->
元素 `z`{.Agda} 也属于 `x`{.Agda}，这来自属于交的第二部分。
<!--ja-->
要素 `z`{.Agda} は、共通部分への帰属の第二の部分により、`x`{.Agda} にも属する。
<!--/-->

```agda
        where
        z∈x : ⟨ z ∈ˢ x ⟩♯
        z∈x = (outMeet z h) .snd
```

<!--en-->
The elimination provides a member `x'`{.Agda} of `a`{.Agda} of which `z`{.Agda} is a least element. We show that `z`{.Agda} is `m`{.Agda}. The least element of `x`{.Agda} is unique (`isPropLeastOf`{.Agda}), so it suffices to show that `z`{.Agda} is also a least element of `x`{.Agda}.
<!--zh-->
消去给出 `a`{.Agda} 的一个元素 `x'`{.Agda}，`z`{.Agda} 是它的最小元。我们证明 `z`{.Agda} 就是 `m`{.Agda}。`x`{.Agda} 的最小元是唯一的 (`isPropLeastOf`{.Agda})，所以只需证明 `z`{.Agda} 也是 `x`{.Agda} 的最小元。
<!--ja-->
除去により、`z`{.Agda} をその最小元とする `a`{.Agda} の成員 `x'`{.Agda} が得られる。`z`{.Agda} が `m`{.Agda} であることを示す。`x`{.Agda} の最小元は一意なので (`isPropLeastOf`{.Agda})、`z`{.Agda} が `x`{.Agda} の最小元でもあることを示せばよい。
<!--/-->

```agda
        atOut : Σ[ x' ∶ S ] (⟨ x' ∈ˢ a ⟩♯ × Least′ x' z) → z .fst ≡ m .fst
        atOut (x' , (x'∈a , (hz , lz))) =
          cong (λ p → (p .fst) .fst) (isPropLeastOf W setMem sheafMem (Cell x) ((z .fst , hz) , lz') (m , lm))
```

<!--en-->
The two members `x`{.Agda} and `x'`{.Agda} of `a`{.Agda} share the element `z`{.Agda}, so the disjointness `disj`{.Agda} gives `x ≡ x'`{.Agda}. Transporting the leastness of `z`{.Agda} along this path makes `z`{.Agda} a least element of `x`{.Agda}.
<!--zh-->
`a`{.Agda} 的两个元素 `x`{.Agda} 与 `x'`{.Agda} 共有元素 `z`{.Agda}，所以由不交性 `disj`{.Agda} 得 `x ≡ x'`{.Agda}。把 `z`{.Agda} 的最小性沿这条路径传输，`z`{.Agda} 便成为 `x`{.Agda} 的最小元。
<!--ja-->
`a`{.Agda} の二つの成員 `x`{.Agda} と `x'`{.Agda} は要素 `z`{.Agda} を共有するので、互いに素であること `disj`{.Agda} から `x ≡ x'`{.Agda} が従う。`z`{.Agda} の最小性をこのパスに沿って輸送すれば、`z`{.Agda} は `x`{.Agda} の最小元になる。
<!--/-->

```agda
          where
          x≡x' : x ≡ x'
          x≡x' = disj x x' x∈a x'∈a ∣ z , (z∈x , lz .fst) ∣♯
          lz' : IsLeast W (Cell x) (z .fst , hz)
          lz' = subst (λ y → IsLeast W (Cell y) (z .fst , hz)) (sym x≡x') lz
```

<!--en-->
**Lemma** (`meetsOnce`{.Agda}) The intersection of `transversalSet`{.Agda} and `x`{.Agda} has exactly one element: the type of its elements is contractible. The centre is `centre`{.Agda}.
<!--zh-->
**引理** (`meetsOnce`{.Agda}) `transversalSet`{.Agda} 与 `x`{.Agda} 的交恰有一个元素：其元素的类型是可缩的。中心是 `centre`{.Agda}。
<!--ja-->
**補題** (`meetsOnce`{.Agda}) `transversalSet`{.Agda} と `x`{.Agda} の共通部分はちょうど一つの要素をもつ。その要素の型は可縮である。中心は `centre`{.Agda} である。
<!--/-->

```agda
    meetsOnce : isContr (Σ[ z ∶ S ] ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯)
    meetsOnce = centre , atPoint
      where
```

<!--en-->
**Proof** Let `z`{.Agda} be another element of the intersection. By `same`{.Agda} its underlying set is that of `centre`{.Agda}. An element of `S`{.Agda} is determined by its underlying set, since being constructible is a proposition, and a pair of an element with a membership proof is determined by the element, since membership is a proposition. Both are `Σ≡Prop`{.Agda}.
<!--zh-->
**证明** 设 `z`{.Agda} 是交的另一个元素。由 `same`{.Agda}，它的底层集合与 `centre`{.Agda} 的相同。`S`{.Agda} 的元素由其底层集合决定，因为「可构造」是命题；元素与成员关系证明的对由元素决定，因为成员关系是命题。两者都是 `Σ≡Prop`{.Agda}。
<!--ja-->
**証明** `z`{.Agda} を共通部分の別の要素とする。`same`{.Agda} により、その基礎となる集合は `centre`{.Agda} のものと等しい。構成可能であることは命題なので、`S`{.Agda} の要素はその基礎となる集合で決まる。帰属は命題なので、要素と帰属の証明の対はその要素で決まる。どちらも `Σ≡Prop`{.Agda} である。
<!--/-->

```agda
      atPoint : (p : Σ[ z ∶ S ] ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯) → centre ≡ p
      atPoint (z , h) = sym (Σ≡Prop (λ w → (w ∈ˢ (transversalSet ∩ x)) .fst .snd)
                                     (Σ≡Prop (λ v → (isL v) .snd) (same z h)))
```

</div>
</details>

<!--en-->
**Theorem** (`transversal`{.Agda}) The set `transversalSet`{.Agda} meets every member `x`{.Agda} of `a`{.Agda} in exactly one element.
<!--zh-->
**定理** (`transversal`{.Agda}) 集合 `transversalSet`{.Agda} 与 `a`{.Agda} 的每个元素 `x`{.Agda} 恰交于一个元素。
<!--ja-->
**定理** (`transversal`{.Agda}) 集合 `transversalSet`{.Agda} は `a`{.Agda} のどの成員 `x`{.Agda} ともちょうど一つの要素で交わる。
<!--/-->

```agda
  transversal : (x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ z ∶ S ] ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯)
  transversal = Cut.meetsOnce
```

</div>
</details>

<!--en-->
## Choice

The module `Trans`{.Agda} constructed the transversal for one family, given the hypotheses `inh`{.Agda} and `disj`{.Agda}. The axiom of choice quantifies over all families, so we state it as a type, for a model `zf`{.Agda}, in the stable reading of the model: membership is `LS._∈ˢ_`{.Agda}, and the existential `TV.∃[_]`{.Agda} is a double negation. The set `a`{.Agda} is given first, and the intersection `_∩_`{.Agda} of the model is used to state the conclusion.
<!--zh-->
## 选择公理

模块 `Trans`{.Agda} 在假设 `inh`{.Agda} 与 `disj`{.Agda} 之下，为一族集合构造了横截集。选择公理对所有的族量化，所以我们把它陈述为一个类型，针对模型 `zf`{.Agda}，并在模型的稳定读法中陈述：成员关系是 `LS._∈ˢ_`{.Agda}，存在量词 `TV.∃[_]`{.Agda} 是双重否定。先给出集合 `a`{.Agda}，并用模型的交 `_∩_`{.Agda} 陈述结论。
<!--ja-->
## 選択公理

モジュール `Trans`{.Agda} は、仮定 `inh`{.Agda} と `disj`{.Agda} のもとで一つの族の横断集合を構成した。選択公理はすべての族にわたるので、モデル `zf`{.Agda} について、モデルの安定な読み方でそれを型として述べる。帰属は `LS._∈ˢ_`{.Agda} であり、存在量化子 `TV.∃[_]`{.Agda} は二重否定である。まず集合 `a`{.Agda} が与えられ、結論を述べるのにモデルの共通部分 `_∩_`{.Agda} を使う。
<!--/-->

```agda
ChoiceStatement : isZFModel → Type (ℓ-suc ℓ)
ChoiceStatement zf =
  (a : S)
```

<!--en-->
The first hypothesis is the nonemptiness of the members, and the second is the disjointness. Both are stated with the existential of the stable reading; the proof below turns them into the hypotheses `inh`{.Agda} and `disj`{.Agda} of the module `Trans`{.Agda}.
<!--zh-->
第一个假设是各元素非空，第二个是两两不交。两者都用稳定读法的存在量词陈述；下面的证明把它们变成模块 `Trans`{.Agda} 的假设 `inh`{.Agda} 与 `disj`{.Agda}。
<!--ja-->
最初の仮定は成員が空でないこと、二つ目は互いに素であることである。どちらも安定な読み方の存在量化子で述べられ、下の証明がそれらをモジュール `Trans`{.Agda} の仮定 `inh`{.Agda} と `disj`{.Agda} に変える。
<!--/-->

```agda
  → ((x : S) → ⟨ x LS.∈ˢ a ⟩♯ → ⟨ TV.∃[ (λ y → y LS.∈ˢ x) ] ⟩♯)
  → ((x y : S) → ⟨ x LS.∈ˢ a ⟩♯ → ⟨ y LS.∈ˢ a ⟩♯ → ⟨ TV.∃[ (λ z → (z LS.∈ˢ x) TV.∧ (z LS.∈ˢ y)) ] ⟩♯ → x ≡ y)
```

<!--en-->
The conclusion is that, in the stable reading, a set `c`{.Agda} exists that meets every member of `a`{.Agda} in exactly one element, in the sense of the unique existence `ModelL.∃!ˢ`{.Agda} of the truth values: an element of the intersection exists, and any two are equal. The existence of `c`{.Agda} is a double negation, so the statement does not fix a choice set.
<!--zh-->
结论是：在稳定读法中存在一个集合 `c`{.Agda}，它与 `a`{.Agda} 的每个元素恰交于一个元素，这里的「恰一」是真值中的唯一存在 `ModelL.∃!ˢ`{.Agda}：交集中存在元素，且任意两个元素相等。`c`{.Agda} 的存在是双重否定，所以这个陈述并不固定某个选择集。
<!--ja-->
結論は、安定な読み方で、`a`{.Agda} のどの成員ともちょうど一つの要素で交わる集合 `c`{.Agda} が存在する、ということである。ここで「ちょうど一つ」は真理値での一意存在 `ModelL.∃!ˢ`{.Agda} の意味であり、共通部分に要素が存在し、どの二つの要素も等しい。`c`{.Agda} の存在は二重否定なので、この主張は特定の選択集合を固定しない。
<!--/-->

```agda
  → ⟨ TV.∃[ (λ c → TV.∀[ (λ x → (x LS.∈ˢ a) TV.⇒ ModelL.∃!ˢ (λ z → z LS.∈ˢ (c ∩ x))) ]) ] ⟩♯
  where open ModelL.isZFModel zf using ( _∩_ )
```

<!--en-->
**Theorem** (`hasChoiceL`{.Agda}) Every ZF model of the constructible universe satisfies choice. Given `a`{.Agda} and the two hypotheses, the module `Trans`{.Agda} needs them as sheaf existentials. Nonemptiness becomes one by `stable∃L`{.Agda}, since membership is stable and the description principle makes the sheaf existential over the constructible sets stable. Disjointness needs nothing, because a sheaf existential implies its double negation. The set `transversalSet`{.Agda} is then a choice set. For a member `x`{.Agda}, `transversal`{.Agda} makes the type of elements of the intersection contractible: its centre is an element, and any two elements are equal to the centre, so their first components are equal.
<!--zh-->
**定理** (`hasChoiceL`{.Agda}) 可构造宇宙的每个 ZF 模型都满足选择公理。给定 `a`{.Agda} 与两个假设，模块 `Trans`{.Agda} 需要它们取层化存在量化的形式。非空性由 `stable∃L`{.Agda} 变成这种形式，因为成员关系是稳定的，而描述原理使可构造集合上的层化存在量化稳定。不交性无需任何东西，因为层化存在量化蕴涵它的双重否定。于是集合 `transversalSet`{.Agda} 就是选择集。对成员 `x`{.Agda}，`transversal`{.Agda} 使交集元素的类型可缩：中心是一个元素，任意两个元素都等于中心，所以它们的第一分量相等。
<!--ja-->
**定理** (`hasChoiceL`{.Agda}) 構成可能宇宙のどの ZF モデルも選択公理を満たす。`a`{.Agda} と二つの仮定が与えられたとき、モジュール `Trans`{.Agda} はそれらを層化存在量化として必要とする。空でないことは `stable∃L`{.Agda} によってその形になる。帰属は安定であり、記述原理が構成可能集合上の層化存在量化を安定にするからである。互いに素であることには何も要らない。層化存在量化はその二重否定を導くからである。こうして集合 `transversalSet`{.Agda} が選択集合になる。成員 `x`{.Agda} について、`transversal`{.Agda} は共通部分の要素の型を可縮にする。その中心が要素であり、どの二つの要素も中心に等しいので、それらの第一成分は等しい。
<!--/-->

```agda
hasChoiceL : (zf : isZFModel) → ChoiceStatement zf
hasChoiceL zf a inh disj k = k ∣ T.transversalSet , once ∣₁
  where
```

<!--en-->
Nonemptiness in the form that `Trans`{.Agda} needs: membership is stable, so `stable∃L`{.Agda} turns the double negation of the hypothesis into a sheaf existential.
<!--zh-->
`Trans`{.Agda} 所需形式的非空性：成员关系是稳定的，所以 `stable∃L`{.Agda} 把前提中的双重否定变成层化存在量化。
<!--ja-->
`Trans`{.Agda} が必要とする形の、空でないこと。帰属は安定なので、`stable∃L`{.Agda} が仮定の二重否定を層化存在量化に変える。
<!--/-->

```agda
  inh₀ : (x : S) → ⟨ x ∈ˢ a ⟩♯ → ∥ Σ[ y ∶ S ] ⟨ y ∈ˢ x ⟩♯ ∥♯[ ℓ ]
  inh₀ x m = stable∃L ds (λ y → y ∈ˢ x) (λ y → SV.stable∈ (y .fst) (x .fst))
    λ j → inh x (SV.∈← m) (rec₁ isProp⊥ λ (y , h) → j ∣ y , SV.∈→ h ∣♯)
```

<!--en-->
Disjointness in that form: a sheaf existential of a common element implies its double negation, which is what the hypothesis needs.
<!--zh-->
该形式的不交性：公共元素的层化存在量化蕴涵它的双重否定，而这正是前提所需要的。
<!--ja-->
その形の、互いに素であること。共通の要素の層化存在量化はその二重否定を導き、それが仮定の必要とするものである。
<!--/-->

```agda
  disj₀ : (x y : S) → ⟨ x ∈ˢ a ⟩♯ → ⟨ y ∈ˢ a ⟩♯ → ∥ Σ[ z ∶ S ] (⟨ z ∈ˢ x ⟩♯ × ⟨ z ∈ˢ y ⟩♯) ∥♯[ ℓ ] → x ≡ y
  disj₀ x y m m' t = disj x y (SV.∈← m) (SV.∈← m') λ j → absurd♯ (λ (z , p , q) → j ∣ z , SV.∈← p , SV.∈← q ∣₁) t
```

<!--en-->
The module `Trans`{.Agda} at these hypotheses constructs the transversal; the intersection is that of the model.
<!--zh-->
在这些前提下，模块 `Trans`{.Agda} 构造横截集；交是模型的交。
<!--ja-->
これらの仮定のもとで、モジュール `Trans`{.Agda} が横断集合を構成する。共通部分はモデルのものである。
<!--/-->

```agda
  module T = Trans zf a inh₀ disj₀
  open ModelL.isZFModel zf using ( _∩_ )
```

<!--en-->
Each member meets the transversal exactly once, in the stable reading: the centre of `transversal`{.Agda} gives the existence, and two elements of the intersection are both equal to the centre.
<!--zh-->
在稳定读法中，每个元素与横截集恰交于一点：`transversal`{.Agda} 的中心给出存在性，交中的两个元素都等于中心。
<!--ja-->
安定な読み方で、各成員は横断集合とちょうど一点で交わる。`transversal`{.Agda} の中心が存在を与え、共通部分の二つの要素はどちらも中心に等しい。
<!--/-->

```agda
  once : (x : S) → ⟨ x LS.∈ˢ a ⟩♯ → ⟨ ModelL.∃!ˢ (λ z → z LS.∈ˢ (T.transversalSet ∩ x)) ⟩♯
  once x m = (λ j → j ∣ c .fst .fst , SV.∈← (c .fst .snd) ∣₁)
           , λ z w h → SV.≈← (cong (λ p → p .fst .fst) (sym (c .snd (z , SV.∈→ (h .fst))) ∙ c .snd (w , SV.∈→ (h .snd))))
    where c = T.transversal x (SV.∈→ m)
```

<!--en-->
## Recap

A transversal of a family of nonempty, pairwise disjoint sets takes one element from each member. In the constructible universe the canonical well-ordering of a bounding stage makes this explicit: the formula `Pick`{.Agda} describes the least element of a member of the family, `pick-in`{.Agda} and `pick-out`{.Agda} show that it describes exactly these elements, and separation collects them into `transversalSet`{.Agda}. The least element of a member exists by `least`{.Agda} and is unique, so by the disjointness of the family the intersection with a member contains exactly this element (`meetsOnce`{.Agda}, `transversal`{.Agda}). Thus every ZF model of the constructible universe satisfies choice in the form of a transversal (`hasChoiceL`{.Agda}). The next chapter assembles it with the axioms of ZF.
<!--zh-->
## 小结

由非空且两两不交的集合组成的族的横截集，从每个元素中各取一个元素。在可构造宇宙中，上界[层]{.term-ref #stage}的典范良序使这一点变得显式：公式 `Pick`{.Agda} 描述族的元素的最小元，`pick-in`{.Agda} 与 `pick-out`{.Agda} 说明它恰好描述这些元素，分离把它们收集成 `transversalSet`{.Agda}。元素的最小元由 `least`{.Agda} 存在且唯一，所以由这一族的两两不交，它与某个元素的交恰含这个元素 (`meetsOnce`{.Agda}，`transversal`{.Agda})。于是可构造宇宙的每个 ZF 模型都以横截集的形式满足选择公理 (`hasChoiceL`{.Agda})。下一章把它与 ZF 的各条公理装配起来。
<!--ja-->
## まとめ

空でなく互いに素な集合からなる族の横断集合は、各成員から一つずつ要素を取る。構成可能宇宙では、上界の段階の正準整列順序がこれを明示的にする。論理式 `Pick`{.Agda} は族の成員の最小元を記述し、`pick-in`{.Agda} と `pick-out`{.Agda} はそれがちょうどこれらの要素を記述することを示し、分出がそれらを `transversalSet`{.Agda} に集める。成員の最小元は `least`{.Agda} により存在して一意であり、族が互いに素であることから、成員との共通部分はちょうどこの要素を含む (`meetsOnce`{.Agda}、`transversal`{.Agda})。こうして構成可能宇宙のどの ZF モデルも、横断集合の形で選択公理を満たす (`hasChoiceL`{.Agda})。次の章はこれを ZF の公理と組み合わせる。
<!--/-->
