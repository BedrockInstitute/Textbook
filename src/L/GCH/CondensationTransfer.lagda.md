```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Transferring structure through condensation
<!--zh-->
# 通过凝聚搬运结构
<!--ja-->
# 凝縮を通して構造を移す
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter proves condensation (`condenses`{.Agda}): inside a superadequate stage, the Mostowski collapse of an elementary Skolem hull is itself a constructible stage. The proof transfers the bounded description of the stage relation, and the other structure it needs, across the collapse. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章证明凝聚 (`condenses`{.Agda})：在超充分层内，初等 Skolem 壳的 Mostowski 塌缩本身就是一个可构造[层]{.term-ref #stage}。证明把[层]{.term-ref #stage}关系的有界描述以及所需的其他结构沿塌缩搬运过去。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は凝縮を証明する (`condenses`{.Agda})。強化された十分な段階の内部で、初等的な Skolem 包の Mostowski 崩壊は、それ自身が構成可能段階である。証明では、段階関係の有界な記述と必要な他の構造を崩壊を通して移す。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.GCH.CondensationTransfer {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; ∃̇_ )
open import FOL.Manipulation.ConstantMapping using ( mapFo; embed )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ; Path♯; nullPath )
open import V.Constructions {ℓ} Ω♯r using ( ∅; sucV )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; mem-ord; suc-ord )
open import L.Constructible {ℓ} Ω♯r using
  ( isL; Lset; Lset-out; Lset-mono; Lset→isL; 𝒟ₒ )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( ord∈Lset-suc; ord∈Lset→∈ )
open import L.Axioms.Basic {ℓ} Ω♯r using ( Lset-suc )
open import L.GCH.SkolemHull {ℓ} Ω♯r using
  ( module HullStage; Δ₀-isOrdAt; module Amb
  ; module Frame; _⊨ₚ_; embed-map; isOrd-at-p )
open import L.GCH.HierarchyDescription {ℓ} ds Ω♯r using ( stageFo; Δ₀-stageFo; stage-sound; stage-complete )
open import L.GCH.AdequateStages {ℓ} ds Ω♯r using ( Superadequate; Adequate; Lset∈suc )
```

<!--en-->
## From the collapse to the stages

Condensation says that collapsing an elementary substructure of a stage produces a stage. The chapter on Skolem hulls builds, for a set `X`{.Agda} inside a stage `Lset lam`{.Agda}, an elementary Skolem hull `M`{.Agda}, collapses it by the Mostowski collapse `π`{.Agda} onto a transitive set [πX](V.Collapse.html#Collapse.πX){.Agda}, and proves that [πX](V.Collapse.html#Collapse.πX){.Agda} is a stage `Lset β`{.Agda} as soon as two hypotheses hold. The first, `stageIn`{.Agda}, says that the stage of every ordinal in [πX](V.Collapse.html#Collapse.πX){.Agda} is itself in [πX](V.Collapse.html#Collapse.πX){.Agda}. The second, `cover`{.Agda}, says that the collapse sends each element of the hull into a stage whose index is an ordinal of [πX](V.Collapse.html#Collapse.πX){.Agda}. This chapter proves both. Elementarity alone is not enough. It transports formulas between the hull and the stage, but `Lset`{.Agda} is an operation and not a formula, so elementarity cannot say that the collapse commutes with it. The bounded description `stageFo`{.Agda} of the preceding chapter closes the gap: bounded formulas are absolute for the transitive sets involved and are carried by the collapse isomorphism, while soundness reads the stage back out of the formula.

In this chapter `S`{.Agda} is the carrier of the structure of the cumulative hierarchy, so its elements are sets of `V♯`{.Agda} without a certificate of constructibility. Constructibility enters as a separate hypothesis wherever the soundness theorem asks for it. The connective `_∧̃_`{.Agda} is the conjunction of null propositions.
<!--zh-->
## 从塌缩到各层

凝聚说，塌缩某个[层]{.term-ref #stage}的初等子结构，得到的仍是一个[层]{.term-ref #stage}。Skolem 壳那一章对 `Lset lam`{.Agda} 中的集合 `X`{.Agda} 构造了初等的 Skolem 壳 `M`{.Agda}，用 Mostowski 塌缩 `π`{.Agda} 把它塌缩到传递集 [πX](V.Collapse.html#Collapse.πX){.Agda} 上，并证明只要两个假设成立，[πX](V.Collapse.html#Collapse.πX){.Agda} 就是某个[层]{.term-ref #stage} `Lset β`{.Agda}。第一个假设 `stageIn`{.Agda} 说，[πX](V.Collapse.html#Collapse.πX){.Agda} 中每个序数的[层]{.term-ref #stage}本身也在 [πX](V.Collapse.html#Collapse.πX){.Agda} 中。第二个假设 `cover`{.Agda} 说，塌缩把壳的每个元素送进某个[层]{.term-ref #stage}，其索引是 [πX](V.Collapse.html#Collapse.πX){.Agda} 的序数。本章证明这两个假设。只有初等性是不够的。它在壳与[层]{.term-ref #stage}之间搬运的是公式，而 `Lset`{.Agda} 是运算，不是公式，所以初等性无法说塌缩与它可交换。上一章的有界描述 `stageFo`{.Agda} 填补了这一缺口：有界公式对相关的传递集是绝对的，并且被塌缩同构所搬运，而可靠性则从公式中把[层]{.term-ref #stage}读回来。

本章中的 `S`{.Agda} 是累积层级的结构的载体，所以它的元素是 `V♯`{.Agda} 中不带可构造性证书的集合。每当可靠性定理要求可构造性时，它都作为单独的假设出现。联结词 `_∧̃_`{.Agda} 是零化命题的合取。
<!--ja-->
## 崩壊から段階へ

凝縮とは、段階の初等部分構造を崩壊させると段階が得られる、という主張である。Skolem 包の章は、段階 `Lset lam`{.Agda} の中の集合 `X`{.Agda} に対して初等的な Skolem 包 `M`{.Agda} を作り、Mostowski 崩壊 `π`{.Agda} によって推移的集合 [πX](V.Collapse.html#Collapse.πX){.Agda} へ崩壊させ、二つの仮定が成り立てば [πX](V.Collapse.html#Collapse.πX){.Agda} が段階 `Lset β`{.Agda} であることを証明した。第一の仮定 `stageIn`{.Agda} は、[πX](V.Collapse.html#Collapse.πX){.Agda} の各順序数の段階がそれ自身 [πX](V.Collapse.html#Collapse.πX){.Agda} に属することを述べる。第二の仮定 `cover`{.Agda} は、崩壊が包の各要素を、添字が [πX](V.Collapse.html#Collapse.πX){.Agda} の順序数であるような段階へ送ることを述べる。本章はこの二つを証明する。初等性だけでは足りない。初等性が包と段階の間で移すのは論理式であり、`Lset`{.Agda} は論理式ではなく演算なので、崩壊がそれと可換であることは初等性からは言えない。前の章の有界な記述 `stageFo`{.Agda} がこの隙間を埋める。有界論理式は関係する推移的集合に対して絶対的であり、崩壊の同型で運ばれ、健全性が論理式から段階を読み戻す。

本章での `S`{.Agda} は累積階層の構造の台であり、その要素は構成可能性の証明書を伴わない `V♯`{.Agda} の集合である。構成可能性は、健全性の定理がそれを求めるところで、別の仮定として現れる。結合子 `_∧̃_`{.Agda} は零化命題の連言である。
<!--/-->

```agda
open ZFStructure 𝒮̃ᵥ using ( S )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ} using ( _∧̃_ )
```

<!--en-->
## Reading an ordinal off the description

The first conjunct of the stage description, `isOrd-at-p`{.Agda}, says in bounded form that its middle variable `p`{.Agda} is an ordinal, that is, a transitive set whose members are transitive. Its satisfaction therefore yields the ordinal property directly.

**Lemma** (`isOrd-at-p-out`{.Agda}) If `a`{.Agda}, `p`{.Agda} and `z`{.Agda} satisfy `isOrd-at-p`{.Agda}, then `p`{.Agda} is an ordinal.
<!--zh-->
## 从描述中读出序数

[层]{.term-ref #stage}描述的第一个合取项 `isOrd-at-p`{.Agda} 以有界形式说，它的中间变元 `p`{.Agda} 是序数，即成员都传递的传递集。因此它的满足关系直接给出序数性质。

**引理** (`isOrd-at-p-out`{.Agda}) 若 `a`{.Agda}、`p`{.Agda}、`z`{.Agda} 满足 `isOrd-at-p`{.Agda}，则 `p`{.Agda} 是序数。
<!--ja-->
## 記述から順序数を読み取る

段階の記述の第一の連言項 `isOrd-at-p`{.Agda} は、有界な形で、その中央の変数 `p`{.Agda} が順序数であること、すなわち要素がすべて推移的であるような推移的集合であることを述べる。したがって、その充足関係から順序数の性質が直接得られる。

**補題** (`isOrd-at-p-out`{.Agda}) `a`{.Agda}、`p`{.Agda}、`z`{.Agda} が `isOrd-at-p`{.Agda} を満たすなら、`p`{.Agda} は順序数である。
<!--/-->

```agda
isOrd-at-p-out : (a p z : S) → ⟨ (a ∷ p ∷ z ∷ []) ⊨ₚ isOrd-at-p ⟩♯ → IsOrd p
```

<!--en-->
**Proof** After unfolding the bounded quantifiers, the two conjuncts are the two components of `IsOrd`{.Agda}. The first says that `p`{.Agda} is transitive, and the second says that each member of `p`{.Agda} is transitive.
<!--zh-->
**证明** 展开有界量词之后，两个合取项恰是 `IsOrd`{.Agda} 的两个分量。第一个说 `p`{.Agda} 是传递的，第二个说 `p`{.Agda} 的每个成员是传递的。
<!--ja-->
**証明** 有界量化子を展開すると、二つの連言項はちょうど `IsOrd`{.Agda} の二つの成分になる。第一は `p`{.Agda} が推移的であること、第二は `p`{.Agda} の各要素が推移的であることを述べる。
<!--/-->

```agda
isOrd-at-p-out a p z h =
    ( λ {x₁} {y} y∈x₁ x₁∈p → h .fst x₁ x₁∈p y y∈x₁ )
  , ( λ b b∈p {x₁} {y} y∈x₁ x₁∈b → h .snd b b∈p x₁ x₁∈b y y∈x₁ )
```

<!--en-->
## The hypotheses of condensation

The module `Condense`{.Agda} fixes the data of the hull and proves the two hypotheses `stageIn`{.Agda} and `cover`{.Agda}. Its parameters are an ordinal `lam`{.Agda} closed under successor that has `∅`{.Agda} as a member; a set `X`{.Agda} contained in the stage `Lset lam`{.Agda}, whose hull is taken; the elementarity `elem`{.Agda} of the hull in that stage; a proof `sup`{.Agda} that `lam`{.Agda} is a superadequate stage; and `pixL`{.Agda}, which says that every element of the collapse is constructible. The last hypothesis is what lets us apply the soundness theorem to collapsed sets, since that theorem speaks of constructible sets only. Superadequacy is what provides, for each ordinal in `lam`{.Agda}, an adequate stage `γ`{.Agda} in `lam`{.Agda} above it. The stage `Lset γ`{.Agda} then contains the witnesses of the stage description, and it can serve as the bounding set `z`{.Agda}.
<!--zh-->
## 凝聚的假设

模块 `Condense`{.Agda} 固定壳的数据，并证明两个假设 `stageIn`{.Agda} 与 `cover`{.Agda}。它的参数是：对后继封闭且以 `∅`{.Agda} 为成员的序数 `lam`{.Agda}；包含于[层]{.term-ref #stage} `Lset lam`{.Agda} 的集合 `X`{.Agda}，我们取它的壳；壳在该[层]{.term-ref #stage}中的初等性 `elem`{.Agda}；`lam`{.Agda} 是超充分层的证明 `sup`{.Agda}；以及 `pixL`{.Agda}，它说塌缩的每个元素都是可构造的。最后这个假设使我们能把可靠性定理用于塌缩后的集合，因为该定理只谈可构造集合。超充分性提供的是：对 `lam`{.Agda} 中每个序数，在 `lam`{.Agda} 中有一个高于它的充分层 `γ`{.Agda}。[层]{.term-ref #stage} `Lset γ`{.Agda} 于是含有[层]{.term-ref #stage}描述的见证，可以充当界集 `z`{.Agda}。
<!--ja-->
## 凝縮の仮定

モジュール `Condense`{.Agda} は包のデータを固定し、二つの仮定 `stageIn`{.Agda} と `cover`{.Agda} を証明する。その引数は次のとおりである。後者について閉じ、`∅`{.Agda} を要素にもつ順序数 `lam`{.Agda}。段階 `Lset lam`{.Agda} に含まれ、その包をとる集合 `X`{.Agda}。包がその段階の中で初等的であること `elem`{.Agda}。`lam`{.Agda} が強化された十分な段階であることの証明 `sup`{.Agda}。そして、崩壊のすべての要素が構成可能であることを述べる `pixL`{.Agda}。最後の仮定のおかげで、健全性の定理を崩壊した集合に適用できる。その定理は構成可能集合しか扱わないからである。強化された十分性が与えるのは、`lam`{.Agda} のどの順序数にも、その上にある `lam`{.Agda} の中の十分な段階 `γ`{.Agda} があることである。段階 `Lset γ`{.Agda} は段階の記述の証人を含み、界集合 `z`{.Agda} の役を果たせる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Condense (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam)
  (elem : Frame.A.Elementary lam ordλ succλ X X⊆L ∅∈λ)
  (sup : Superadequate lam)
  (pixL : (x : S) → x ∈ᵗ HullStage.C.πX lam ordλ succλ X X⊆L ∅∈λ
        → ⟨ isL x ⟩)
  where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
## The hull and its collapse

The module begins by opening the machinery of the hull chapter. The frame `F`{.Agda} packages the hull of `X`{.Agda}, its collapse and the elementarity data. The module `A`{.Agda} presents the hull as a structure, with the type `SM`{.Agda} of its elements and the inclusion `inL`{.Agda} of these elements into the stage, and `Mse`{.Agda} is satisfaction in the hull. The module `HS`{.Agda} is the hull stage, with the collapse and the final theorem of the hull chapter. Finally `Cy`{.Agda} carries bounded formulas across, given `elem`{.Agda}: `atL`{.Agda} and `atM`{.Agda} identify satisfaction of a bounded formula in the stage and in the hull with its truth in the hierarchy, `member-push`{.Agda} sends a membership between hull elements to a membership between their collapses, and `push`{.Agda} and `pull`{.Agda} carry the truth of a bounded formula across the collapse in the two directions.
<!--zh-->
## 壳及其塌缩

模块一开始就打开壳那一章的工具。框架 `F`{.Agda} 封装 `X`{.Agda} 的壳、它的塌缩与初等性数据。模块 `A`{.Agda} 把壳呈现为结构，带有其元素的类型 `SM`{.Agda} 和这些元素到[层]{.term-ref #stage}中的包含 `inL`{.Agda}，而 `Mse`{.Agda} 是壳中的满足关系。模块 `HS`{.Agda} 是壳所在的层，带有塌缩和壳那一章的最终定理。最后，`Cy`{.Agda} 在给定 `elem`{.Agda} 的条件下搬运有界公式：`atL`{.Agda} 与 `atM`{.Agda} 把有界公式在[层]{.term-ref #stage}中与在壳中的满足关系，等同于它在层级中的真值，`member-push`{.Agda} 把壳的元素之间的成员关系送到它们的塌缩之间的成员关系，`push`{.Agda} 与 `pull`{.Agda} 则在两个方向上把有界公式的真值搬过塌缩。
<!--ja-->
## 包とその崩壊

モジュールは、包の章の道具を開くことから始まる。フレーム `F`{.Agda} は `X`{.Agda} の包、その崩壊、初等性のデータをまとめる。モジュール `A`{.Agda} は包を構造として提示し、その要素の型 `SM`{.Agda} と、これらの要素の段階への包含 `inL`{.Agda} をもち、`Mse`{.Agda} は包の中の充足関係である。モジュール `HS`{.Agda} は包の属する段階であり、崩壊と包の章の最終定理をもつ。最後に `Cy`{.Agda} は、`elem`{.Agda} のもとで有界論理式を運ぶ。`atL`{.Agda} と `atM`{.Agda} は、有界論理式の段階での充足関係と包での充足関係を、階層での真理に等置する。`member-push`{.Agda} は包の要素の間の帰属を、それらの崩壊の間の帰属へ送り、`push`{.Agda} と `pull`{.Agda} は有界論理式の真理を崩壊の両方向に運ぶ。
<!--/-->

```agda
  module F = Frame lam ordλ succλ X X⊆L ∅∈λ using (module A; module Carry; module HS)
  module A = F.A using (SM; module SemM; inL)
  module Mse = A.SemM.At A.SM id using (_⊨_)
  module HS = F.HS using (module ASt; module C; module Condense; module H; M)
  module Cy = F.Carry elem using (atL; atM; member-push; push; pull)
```

<!--en-->
Every element of the hull lies in the stage (`Hull⊆L`{.Agda}). This inclusion comes from the construction of the hull in the hull chapter.
<!--zh-->
壳的每个元素都在[层]{.term-ref #stage}中 (`Hull⊆L`{.Agda})。这个包含关系来自壳那一章对壳的构造。
<!--ja-->
包のすべての要素は段階に属する (`Hull⊆L`{.Agda})。この包含は、包の章での包の構成から来る。
<!--/-->

```agda
  open HS.H using ( Hull⊆L )
```

<!--en-->
We write `M`{.Agda} for the set presenting the hull and `π`{.Agda} for the Mostowski collapse. The map `π`{.Agda} is defined on all sets by recursion on membership, and only its values at elements of `M`{.Agda} matter below.
<!--zh-->
我们用 `M`{.Agda} 表示呈现壳的集合，用 `π`{.Agda} 表示 Mostowski 塌缩。映射 `π`{.Agda} 对所有集合沿成员关系递归地定义，下文只用到它在 `M`{.Agda} 的元素处的取值。
<!--ja-->
包を提示する集合を `M`{.Agda} と書き、Mostowski 崩壊を `π`{.Agda} と書く。写像 `π`{.Agda} は帰属に沿った再帰ですべての集合の上に定義され、以下で重要なのは `M`{.Agda} の要素での値だけである。
<!--/-->

```agda
  M : S
  M = HS.M

  π : S → S
  π = HS.C.π
```

<!--en-->
Every set in the stage `Lset lam`{.Agda} is constructible (`Lset→isL`{.Agda}). This is the form in which the soundness theorem will ask for constructibility.
<!--zh-->
[层]{.term-ref #stage} `Lset lam`{.Agda} 中的每个集合都是可构造的 (`Lset→isL`{.Agda})。可靠性定理将以这种形式要求可构造性。
<!--ja-->
段階 `Lset lam`{.Agda} のすべての集合は構成可能である (`Lset→isL`{.Agda})。健全性の定理が構成可能性を求めるのは、この形である。
<!--/-->

```agda
  isLλ : (x : S) → x ∈ᵗ Lset lam → ⟨ isL x ⟩
  isLλ = Lset→isL lam ordλ
```

<!--en-->
Two facts place stages and ordinals below `lam`{.Agda} inside the stage `Lset lam`{.Agda}. If `d`{.Agda} is a member of `lam`{.Agda}, then `Lset d`{.Agda} belongs to `Lset (sucV d)`{.Agda} by `Lset∈suc`{.Agda}, and since `lam`{.Agda} is closed under successor, `Lset-mono`{.Agda} moves it into `Lset lam`{.Agda}. The same argument places an ordinal `d`{.Agda} of `lam`{.Agda} itself in `Lset lam`{.Agda}, because an ordinal belongs to the next stage (`ord∈Lset-suc`{.Agda}).
<!--zh-->
两个事实把 `lam`{.Agda} 之下的[层]{.term-ref #stage}与序数放进[层]{.term-ref #stage} `Lset lam`{.Agda} 之中。若 `d`{.Agda} 是 `lam`{.Agda} 的成员，则由 `Lset∈suc`{.Agda}，`Lset d`{.Agda} 属于 `Lset (sucV d)`{.Agda}，而 `lam`{.Agda} 对后继封闭，所以 `Lset-mono`{.Agda} 把它移进 `Lset lam`{.Agda}。同样的论证把 `lam`{.Agda} 的序数 `d`{.Agda} 本身放进 `Lset lam`{.Agda}，因为序数属于下一[层]{.term-ref #stage} (`ord∈Lset-suc`{.Agda})。
<!--ja-->
二つの事実が、`lam`{.Agda} の下の段階と順序数を段階 `Lset lam`{.Agda} の中に置く。`d`{.Agda} が `lam`{.Agda} の要素なら、`Lset∈suc`{.Agda} により `Lset d`{.Agda} は `Lset (sucV d)`{.Agda} に属し、`lam`{.Agda} は後者について閉じているので、`Lset-mono`{.Agda} がそれを `Lset lam`{.Agda} へ移す。同じ論証が、`lam`{.Agda} の順序数 `d`{.Agda} 自身を `Lset lam`{.Agda} に置く。順序数は次の段階に属するからである (`ord∈Lset-suc`{.Agda})。
<!--/-->

```agda
  Lset∈Lλ : (d : S) → d ∈ᵗ lam → Lset d ∈ᵗ Lset lam
  Lset∈Lλ d d∈λ = Lset-mono {α = lam} {β = sucV d} (succλ d d∈λ) (Lset∈suc d)

  ord∈Lλ : (d : S) → IsOrd d → d ∈ᵗ lam → d ∈ᵗ Lset lam
  ord∈Lλ d od d∈λ =
    Lset-mono {α = lam} {β = sucV d} (succλ d d∈λ) (ord∈Lset-suc d od)
```

<!--en-->
**Lemma** (`ord-push`{.Agda}) The collapse sends ordinals of the hull to ordinals. Being an ordinal is a bounded property, given by the one-variable formula behind `Δ₀-isOrdAt`{.Agda}. The ordinal `d`{.Agda} satisfies it (`Amb.isOrdAt-in`{.Agda}), `push`{.Agda} carries the satisfaction to `π d`{.Agda}, and `Amb.isOrdAt-out`{.Agda} reads the ordinal property back.
<!--zh-->
**引理** (`ord-push`{.Agda}) 塌缩把壳的序数送到序数。成为序数是有界性质，由 `Δ₀-isOrdAt`{.Agda} 背后的单变元公式给出。序数 `d`{.Agda} 满足它 (`Amb.isOrdAt-in`{.Agda})，`push`{.Agda} 把满足关系搬到 `π d`{.Agda}，`Amb.isOrdAt-out`{.Agda} 再把序数性质读回来。
<!--ja-->
**補題** (`ord-push`{.Agda}) 崩壊は包の順序数を順序数へ送る。順序数であることは有界な性質であり、`Δ₀-isOrdAt`{.Agda} の背後にある一変数の論理式で与えられる。順序数 `d`{.Agda} はそれを満たし (`Amb.isOrdAt-in`{.Agda})、`push`{.Agda} が充足関係を `π d`{.Agda} へ運び、`Amb.isOrdAt-out`{.Agda} が順序数の性質を読み戻す。
<!--/-->

```agda
  ord-push : (d : S) (d∈M : d ∈ᵗ M) → IsOrd d → IsOrd (π d)
  ord-push d d∈M od =
    Amb.isOrdAt-out (π d)
      (Cy.push Δ₀-isOrdAt ((d , d∈M) ∷ []) (Amb.isOrdAt-in d od))
```

<!--en-->
**Lemma** (`ord-pull`{.Agda}) Conversely, if `π d`{.Agda} is an ordinal, so is `d`{.Agda}. The argument is the same with `pull`{.Agda} in place of `push`{.Agda}.
<!--zh-->
**引理** (`ord-pull`{.Agda}) 反过来，若 `π d`{.Agda} 是序数，则 `d`{.Agda} 也是序数。论证相同，只是用 `pull`{.Agda} 代替 `push`{.Agda}。
<!--ja-->
**補題** (`ord-pull`{.Agda}) 逆に、`π d`{.Agda} が順序数なら `d`{.Agda} も順序数である。論証は同じで、`push`{.Agda} の代わりに `pull`{.Agda} を用いる。
<!--/-->

```agda
  ord-pull : (d : S) (d∈M : d ∈ᵗ M) → IsOrd (π d) → IsOrd d
  ord-pull d d∈M oπd =
    Amb.isOrdAt-out d
      (Cy.pull Δ₀-isOrdAt ((d , d∈M) ∷ []) (Amb.isOrdAt-in (π d) oπd))
```

<!--en-->
## Finding the stage in the hull

Elementarity gives the hull a stage for each of its ordinals, once the phrase "the stage of `d`{.Agda}" can be said by a formula. The description of the stage does this. The sentence `findA dM`{.Agda}, with a hull element `dM`{.Agda} as its constant, says that there are `a`{.Agda}, `p`{.Agda} and a bounding set `z`{.Agda} satisfying the description, with `p`{.Agda} equal to `dM`{.Agda}. The description `stageFo`{.Agda} has no constants of its own, so it is embedded (`embed`{.Agda}) into the formulas over the hull.
<!--zh-->
## 在壳中找到层

只要「`d`{.Agda} 的[层]{.term-ref #stage}」能用公式说出来，初等性就为壳的每个序数提供一个[层]{.term-ref #stage}。[层]{.term-ref #stage}的描述正是这样做的。句子 `findA dM`{.Agda} 以壳的元素 `dM`{.Agda} 为常元，说存在 `a`{.Agda}、`p`{.Agda} 和界集 `z`{.Agda} 满足该描述，且 `p`{.Agda} 等于 `dM`{.Agda}。描述 `stageFo`{.Agda} 本身没有常元，所以它被嵌入 (`embed`{.Agda}) 为壳上的公式。
<!--ja-->
## 包の中で段階を見つける

「`d`{.Agda} の段階」を論理式で言い表せさえすれば、初等性は包のどの順序数にも段階を与える。段階の記述はまさにそれを行う。文 `findA dM`{.Agda} は、包の要素 `dM`{.Agda} を定数とし、記述を満たす `a`{.Agda}、`p`{.Agda}、界集合 `z`{.Agda} が存在して、`p`{.Agda} が `dM`{.Agda} に等しいことを述べる。記述 `stageFo`{.Agda} 自身は定数をもたないので、包の上の論理式へ埋め込まれる (`embed`{.Agda})。
<!--/-->

```agda
  findA : A.SM → Formula A.SM 0
  findA dM = ∃̇ (∃̇ (∃̇ (embed stageFo ∧̇ (var (suc zero) ≐ con dM))))
```

<!--en-->
**Lemma** (`stageA`{.Agda}) The sentence `findA dM`{.Agda} holds in the stage `Lset lam`{.Agda}, with its constants mapped in by `inL`{.Agda}, whenever `dM`{.Agda} is an ordinal `d`{.Agda} that belongs to an adequate `γ`{.Agda}. The remaining hypotheses put the witnesses in the stage: `d`{.Agda}, `Lset d`{.Agda} and `Lset γ`{.Agda} belong to `Lset lam`{.Agda}.
<!--zh-->
**引理** (`stageA`{.Agda}) 每当 `dM`{.Agda} 是属于某个充分层 `γ`{.Agda} 的序数 `d`{.Agda}，句子 `findA dM`{.Agda} 就在[层]{.term-ref #stage} `Lset lam`{.Agda} 中成立，其常元由 `inL`{.Agda} 映入。其余假设把见证放进[层]{.term-ref #stage}中：`d`{.Agda}、`Lset d`{.Agda} 与 `Lset γ`{.Agda} 都属于 `Lset lam`{.Agda}。
<!--ja-->
**補題** (`stageA`{.Agda}) `dM`{.Agda} が、十分な段階 `γ`{.Agda} に属する順序数 `d`{.Agda} であるときはいつでも、文 `findA dM`{.Agda} は段階 `Lset lam`{.Agda} で成り立つ。その定数は `inL`{.Agda} で写される。残りの仮定は証人を段階の中に置く。`d`{.Agda}、`Lset d`{.Agda}、`Lset γ`{.Agda} が `Lset lam`{.Agda} に属する。
<!--/-->

```agda
  stageA : (d γ : S) (od : IsOrd d) (adγ : Adequate γ) (d∈γ : d ∈ᵗ γ)
         → (dM : A.SM) → dM .fst ≡ d
         → d ∈ᵗ Lset lam → Lset d ∈ᵗ Lset lam → Lset γ ∈ᵗ Lset lam
         → ⟨ [] HS.ASt.AbsL.⊨ᵐ mapFo A.inL (findA dM) ⟩♯
```

<!--en-->
**Proof** The three witnesses, outermost first, are the bounding set `Lset γ`{.Agda}, the ordinal `d`{.Agda} and the stage `Lset d`{.Agda}. Each quantifier is a sheaf existential, introduced by `∣_∣♯`{.Agda}. The last component pairs the satisfaction `sat`{.Agda} of the embedded description with the equation of `d`{.Agda} and `dM`{.Agda}.
<!--zh-->
**证明** 三个见证由外向内依次是界集 `Lset γ`{.Agda}、序数 `d`{.Agda} 和[层]{.term-ref #stage} `Lset d`{.Agda}。每个量词都是层化存在量化，由 `∣_∣♯`{.Agda} 引入。最后一个分量把嵌入后的描述的满足关系 `sat`{.Agda} 同 `d`{.Agda} 与 `dM`{.Agda} 的等式配成对。
<!--ja-->
**証明** 三つの証人は、外側から順に、界集合 `Lset γ`{.Agda}、順序数 `d`{.Agda}、段階 `Lset d`{.Agda} である。各量化子は層化存在量化であり、`∣_∣♯`{.Agda} で導入される。最後の成分は、埋め込まれた記述の充足関係 `sat`{.Agda} と、`d`{.Agda} と `dM`{.Agda} の等式を対にする。
<!--/-->

```agda
  stageA d γ od adγ d∈γ dM ed d∈ Ld∈ Lγ∈ =
    ∣ (Lset γ , Lγ∈) , ∣ (d , d∈) , ∣ (Lset d , Ld∈) , (sat , sym ed) ∣♯ ∣♯ ∣♯
```

<!--en-->
The environment `δ`{.Agda} lists the three witnesses as elements of the stage, innermost first.
<!--zh-->
环境 `δ`{.Agda} 把三个见证作为[层]{.term-ref #stage}的元素列出，最内层的在最前。
<!--ja-->
環境 `δ`{.Agda} は三つの証人を段階の要素として、内側のものを先頭にして並べる。
<!--/-->

```agda
    where
    δ : Vec HS.ASt.SL 3
    δ = (Lset d , Ld∈) ∷ (d , d∈) ∷ (Lset γ , Lγ∈) ∷ []
```

<!--en-->
In the hierarchy, the description holds of these values by the completeness theorem `stage-complete`{.Agda}. It applies because `γ`{.Agda} is adequate and `d`{.Agda} is an ordinal in `γ`{.Agda}.
<!--zh-->
在层级中，描述对这些值成立，这是完备性定理 `stage-complete`{.Agda}。它适用，因为 `γ`{.Agda} 是充分层，且 `d`{.Agda} 是 `γ`{.Agda} 中的序数。
<!--ja-->
階層では、記述はこれらの値に対して成り立つ。これは完全性の定理 `stage-complete`{.Agda} による。`γ`{.Agda} が十分な段階であり、`d`{.Agda} が `γ`{.Agda} の順序数だから、定理が適用できる。
<!--/-->

```agda
    amb : ⟨ (Lset d ∷ d ∷ Lset γ ∷ []) ⊨ₚ stageFo ⟩♯
    amb = stage-complete γ adγ d od d∈γ
```

<!--en-->
To obtain satisfaction in the stage we use that bounded formulas are absolute. The equation `Cy.atL`{.Agda} identifies the satisfaction of the embedded formula at `δ`{.Agda} with the truth of the description at the underlying sets, which is `amb`{.Agda}. Mapping constants into the stage leaves an embedded formula unchanged (`embed-map`{.Agda}), so this is satisfaction of the mapped formula.
<!--zh-->
为了在[层]{.term-ref #stage}中得到满足关系，我们使用有界公式的绝对性。等式 `Cy.atL`{.Agda} 把嵌入公式在 `δ`{.Agda} 处的满足关系等同于描述在底层集合处的真值，即 `amb`{.Agda}。把常元映入[层]{.term-ref #stage}不改变嵌入公式 (`embed-map`{.Agda})，所以这就是映射后公式的满足关系。
<!--ja-->
段階での充足関係を得るために、有界論理式が絶対的であることを用いる。等式 `Cy.atL`{.Agda} は、埋め込まれた論理式の `δ`{.Agda} での充足関係を、基礎となる集合での記述の真理、すなわち `amb`{.Agda} に等置する。定数を段階へ写しても埋め込まれた論理式は変わらない (`embed-map`{.Agda}) ので、これは写された論理式の充足関係である。
<!--/-->

```agda
    sat : ⟨ δ HS.ASt.AbsL.⊨ᵐ mapFo A.inL (embed stageFo) ⟩♯
    sat = subst (λ ψ → ⟨ δ HS.ASt.AbsL.⊨ᵐ ψ ⟩♯) (sym (embed-map A.inL stageFo))
            (subst ⟨_⟩♯ (sym (Cy.atL Δ₀-stageFo δ)) amb)
```

<!--en-->
The second sentence asks for membership instead of identity. The sentence `findP yM`{.Agda} says that there are `a`{.Agda}, `p`{.Agda} and a bounding set `z`{.Agda} satisfying the description, such that the hull element `yM`{.Agda} belongs to the stage `a`{.Agda}. It will locate a stage in which a given element of the hull appears.
<!--zh-->
第二个句子要求的是成员关系，而不是等同。句子 `findP yM`{.Agda} 说存在 `a`{.Agda}、`p`{.Agda} 和界集 `z`{.Agda} 满足描述，使壳的元素 `yM`{.Agda} 属于[层]{.term-ref #stage} `a`{.Agda}。它将用来定位壳的某个给定元素出现于其中的[层]{.term-ref #stage}。
<!--ja-->
第二の文が求めるのは、同一性ではなく帰属である。文 `findP yM`{.Agda} は、記述を満たす `a`{.Agda}、`p`{.Agda}、界集合 `z`{.Agda} が存在して、包の要素 `yM`{.Agda} が段階 `a`{.Agda} に属することを述べる。この文は、包の与えられた要素が現れる段階を見つけるために使う。
<!--/-->

```agda
  findP : A.SM → Formula A.SM 0
  findP yM = ∃̇ (∃̇ (∃̇ (embed stageFo ∧̇ (con yM ∈̇ var zero))))
```

<!--en-->
**Lemma** (`stageP`{.Agda}) The sentence `findP yM`{.Agda} holds in the stage `Lset lam`{.Agda} whenever `yM`{.Agda} is an element `y`{.Agda} of `Lset p`{.Agda}, for an ordinal `p`{.Agda} that belongs to an adequate `γ`{.Agda}. As for `stageA`{.Agda}, the remaining hypotheses put the witnesses `p`{.Agda}, `Lset p`{.Agda} and `Lset γ`{.Agda} in `Lset lam`{.Agda}.
<!--zh-->
**引理** (`stageP`{.Agda}) 每当 `yM`{.Agda} 是 `Lset p`{.Agda} 的元素 `y`{.Agda}，其中序数 `p`{.Agda} 属于某个充分层 `γ`{.Agda}，句子 `findP yM`{.Agda} 就在[层]{.term-ref #stage} `Lset lam`{.Agda} 中成立。与 `stageA`{.Agda} 相同，其余假设把见证 `p`{.Agda}、`Lset p`{.Agda} 与 `Lset γ`{.Agda} 放进 `Lset lam`{.Agda}。
<!--ja-->
**補題** (`stageP`{.Agda}) `yM`{.Agda} が `Lset p`{.Agda} の要素 `y`{.Agda} であり、順序数 `p`{.Agda} が十分な段階 `γ`{.Agda} に属するときはいつでも、文 `findP yM`{.Agda} は段階 `Lset lam`{.Agda} で成り立つ。`stageA`{.Agda} と同様に、残りの仮定は証人 `p`{.Agda}、`Lset p`{.Agda}、`Lset γ`{.Agda} を `Lset lam`{.Agda} に置く。
<!--/-->

```agda
  stageP : (y p γ : S) (op : IsOrd p) (adγ : Adequate γ) (p∈γ : p ∈ᵗ γ)
         → (yM : A.SM) → yM .fst ≡ y → y ∈ᵗ Lset p
         → p ∈ᵗ Lset lam → Lset p ∈ᵗ Lset lam → Lset γ ∈ᵗ Lset lam
         → ⟨ [] HS.ASt.AbsL.⊨ᵐ mapFo A.inL (findP yM) ⟩♯
```

<!--en-->
**Proof** The witnesses are again the bounding set `Lset γ`{.Agda}, the ordinal `p`{.Agda} and the stage `Lset p`{.Agda}. The last component now pairs the satisfaction `sat`{.Agda} of the embedded description with the membership `mem`{.Agda} of the element in the stage.
<!--zh-->
**证明** 见证仍是界集 `Lset γ`{.Agda}、序数 `p`{.Agda} 和[层]{.term-ref #stage} `Lset p`{.Agda}。最后一个分量现在把嵌入后的描述的满足关系 `sat`{.Agda} 同该元素属于该[层]{.term-ref #stage}的成员关系 `mem`{.Agda} 配成对。
<!--ja-->
**証明** 証人は今度も界集合 `Lset γ`{.Agda}、順序数 `p`{.Agda}、段階 `Lset p`{.Agda} である。最後の成分は、埋め込まれた記述の充足関係 `sat`{.Agda} と、要素がその段階に属すること `mem`{.Agda} を対にする。
<!--/-->

```agda
  stageP y p γ op adγ p∈γ yM ey y∈Lp p∈ Lp∈ Lγ∈ =
    ∣ (Lset γ , Lγ∈) , ∣ (p , p∈) , ∣ (Lset p , Lp∈) , (sat , mem) ∣♯ ∣♯ ∣♯
```

<!--en-->
The environment `δ`{.Agda} lists the witnesses, as before.
<!--zh-->
环境 `δ`{.Agda} 同前面一样列出见证。
<!--ja-->
環境 `δ`{.Agda} は、前と同様に証人を並べる。
<!--/-->

```agda
    where
    δ : Vec HS.ASt.SL 3
    δ = (Lset p , Lp∈) ∷ (p , p∈) ∷ (Lset γ , Lγ∈) ∷ []
```

<!--en-->
The description holds in the hierarchy by `stage-complete`{.Agda}, now at the ordinal `p`{.Agda}.
<!--zh-->
描述在层级中成立，由 `stage-complete`{.Agda} 给出，这次在序数 `p`{.Agda} 处。
<!--ja-->
記述は階層で成り立つ。これは `stage-complete`{.Agda} による。今度は順序数 `p`{.Agda} での適用である。
<!--/-->

```agda
    amb : ⟨ (Lset p ∷ p ∷ Lset γ ∷ []) ⊨ₚ stageFo ⟩♯
    amb = stage-complete γ adγ p op p∈γ
```

<!--en-->
Absoluteness transfers the description to the stage exactly as in `stageA`{.Agda}.
<!--zh-->
绝对性把描述搬到[层]{.term-ref #stage}中，方式与 `stageA`{.Agda} 完全相同。
<!--ja-->
絶対性は、`stageA`{.Agda} とまったく同じ方法で、記述を段階へ移す。
<!--/-->

```agda
    sat : ⟨ δ HS.ASt.AbsL.⊨ᵐ mapFo A.inL (embed stageFo) ⟩♯
    sat = subst (λ ψ → ⟨ δ HS.ASt.AbsL.⊨ᵐ ψ ⟩♯) (sym (embed-map A.inL stageFo))
            (subst ⟨_⟩♯ (sym (Cy.atL Δ₀-stageFo δ)) amb)
```

<!--en-->
The underlying set of `yM`{.Agda} is `y`{.Agda}, by the hypothesis `ey`{.Agda}, and `y`{.Agda} belongs to `Lset p`{.Agda}.
<!--zh-->
由假设 `ey`{.Agda}，`yM`{.Agda} 的底层集合是 `y`{.Agda}，而 `y`{.Agda} 属于 `Lset p`{.Agda}。
<!--ja-->
仮定 `ey`{.Agda} により、`yM`{.Agda} の基礎となる集合は `y`{.Agda} であり、`y`{.Agda} は `Lset p`{.Agda} に属する。
<!--/-->

```agda
    mem : (A.inL yM) .fst ∈ᵗ Lset p
    mem = subst (λ w → w ∈ᵗ Lset p) (sym ey) y∈Lp
```

<!--en-->
To push the description through the collapse, all three of its arguments must lie in the hull. The type `Witness d`{.Agda} collects what the hull has to provide for an ordinal `d`{.Agda}: merely a set `z`{.Agda} of the hull such that the stage `Lset d`{.Agda} is in the hull as well and the description holds of `Lset d`{.Agda}, `d`{.Agda} and `z`{.Agda}. The existence is a sheaf existential, since the hull supplies `z`{.Agda} by elementarity and does not choose it.
<!--zh-->
为了把描述推过塌缩，它的三个参数都必须在壳中。类型 `Witness d`{.Agda} 汇集壳必须为序数 `d`{.Agda} 提供的东西：仅仅存在壳的一个集合 `z`{.Agda}，使[层]{.term-ref #stage} `Lset d`{.Agda} 也在壳中，且描述对 `Lset d`{.Agda}、`d`{.Agda} 与 `z`{.Agda} 成立。这里的存在是层化存在量化，因为壳通过初等性提供 `z`{.Agda}，并不选取它。
<!--ja-->
記述を崩壊の向こうへ押し出すには、その三つの引数がすべて包に属していなければならない。型 `Witness d`{.Agda} は、包が順序数 `d`{.Agda} のために与えなければならないものを集める。包の集合 `z`{.Agda} で、段階 `Lset d`{.Agda} も包に属し、記述が `Lset d`{.Agda}、`d`{.Agda}、`z`{.Agda} について成り立つようなものが、単に存在する。この存在は層化存在量化である。包は初等性によって `z`{.Agda} を与えるのであって、それを選ぶのではないからである。
<!--/-->

```agda
  Witness : S → Type (ℓ-suc ℓ)
  Witness d = ∥ Σ[ z ∶ S ] ( z ∈ᵗ M × Lset d ∈ᵗ M
                           × ⟨ (Lset d ∷ d ∷ z ∷ []) ⊨ₚ stageFo ⟩♯ ) ∥♯[ ℓ ]
```

<!--en-->
**Lemma** (`witness`{.Agda}) Every ordinal `d`{.Agda} of the hull has a `Witness d`{.Agda}. The idea is to find the stage of `d`{.Agda} inside `Lset lam`{.Agda}, which is `stageA`{.Agda}, and then to use elementarity to bring the witnesses into the hull.
<!--zh-->
**引理** (`witness`{.Agda}) 壳的每个序数 `d`{.Agda} 都有 `Witness d`{.Agda}。想法是先在 `Lset lam`{.Agda} 中找到 `d`{.Agda} 的[层]{.term-ref #stage}，这就是 `stageA`{.Agda}，再用初等性把见证带进壳里。
<!--ja-->
**補題** (`witness`{.Agda}) 包のどの順序数 `d`{.Agda} にも `Witness d`{.Agda} がある。着想は、まず `Lset lam`{.Agda} の中で `d`{.Agda} の段階を見つけること、これが `stageA`{.Agda} であり、次に初等性で証人を包に持ち込むことである。
<!--/-->

```agda
  witness : (d : S) → IsOrd d → d ∈ᵗ M → Witness d
```

<!--en-->
**Proof** Superadequacy of `lam`{.Agda} (`sup`{.Agda}) applied to `d`{.Agda} gives merely an adequate `γ`{.Agda} in `lam`{.Agda} with `d`{.Agda} in `γ`{.Agda}. The goal is a sheaf existential, so `bind♯`{.Agda} lets us continue with such a `γ`{.Agda}. The local definitions prepare the hypotheses of `stageA`{.Agda}.
<!--zh-->
**证明** 对 `d`{.Agda} 应用 `lam`{.Agda} 的超充分性 (`sup`{.Agda})，得到仅仅存在 `lam`{.Agda} 中的充分层 `γ`{.Agda}，使 `d`{.Agda} 属于 `γ`{.Agda}。目标是层化存在量化，所以 `bind♯`{.Agda} 让我们可以用这样一个 `γ`{.Agda} 继续。局部定义为 `stageA`{.Agda} 的假设做准备。
<!--ja-->
**証明** `d`{.Agda} に `lam`{.Agda} の強化された十分性 (`sup`{.Agda}) を適用すると、`lam`{.Agda} の中の十分な段階 `γ`{.Agda} で `d`{.Agda} が `γ`{.Agda} に属するものが単に存在することが分かる。ゴールは層化存在量化なので、`bind♯`{.Agda} によってそのような `γ`{.Agda} を使って続けられる。局所的な定義が `stageA`{.Agda} の仮定を準備する。
<!--/-->

```agda
  witness d od d∈M = bind♯ (sup d d∈λ) step1
    where
```

<!--en-->
The ordinal `d`{.Agda} belongs to the hull, hence to the stage `Lset lam`{.Agda}.
<!--zh-->
序数 `d`{.Agda} 属于壳，因而属于[层]{.term-ref #stage} `Lset lam`{.Agda}。
<!--ja-->
順序数 `d`{.Agda} は包に属するので、段階 `Lset lam`{.Agda} に属する。
<!--/-->

```agda
    d∈Lλ : d ∈ᵗ Lset lam
    d∈Lλ = Hull⊆L d d∈M
```

<!--en-->
An ordinal in `Lset lam`{.Agda} belongs to `lam`{.Agda} itself (`ord∈Lset→∈`{.Agda}), which is where superadequacy applies.
<!--zh-->
`Lset lam`{.Agda} 中的序数属于 `lam`{.Agda} 本身 (`ord∈Lset→∈`{.Agda})，超充分性正是在那里适用。
<!--ja-->
`Lset lam`{.Agda} の順序数は `lam`{.Agda} 自身に属する (`ord∈Lset→∈`{.Agda})。強化された十分性が適用できるのは、そこである。
<!--/-->

```agda
    d∈λ : d ∈ᵗ lam
    d∈λ = ord∈Lset→∈ lam ordλ d od d∈Lλ
```

<!--en-->
The stage `Lset d`{.Agda} belongs to `Lset lam`{.Agda}, by `Lset∈Lλ`{.Agda}.
<!--zh-->
[层]{.term-ref #stage} `Lset d`{.Agda} 属于 `Lset lam`{.Agda}，由 `Lset∈Lλ`{.Agda} 给出。
<!--ja-->
段階 `Lset d`{.Agda} は `Lset lam`{.Agda} に属する。これは `Lset∈Lλ`{.Agda} による。
<!--/-->

```agda
    Ld∈Lλ : Lset d ∈ᵗ Lset lam
    Ld∈Lλ = Lset∈Lλ d d∈λ
```

<!--en-->
The main step receives the adequate `γ`{.Agda} that superadequacy provides, together with its memberships.
<!--zh-->
主要步骤接收超充分性提供的充分层 `γ`{.Agda}，连同它的各个成员关系。
<!--ja-->
主要なステップは、強化された十分性が与える十分な段階 `γ`{.Agda} とそれに関する帰属を受け取る。
<!--/-->

```agda
    step1 : Σ[ γ ∶ S ] (γ ∈ᵗ lam × d ∈ᵗ γ × Adequate γ) → Witness d
```

<!--en-->
It binds `hullSat`{.Agda}, the satisfaction of `findA dM`{.Agda} in the hull, and then takes apart the witnesses it contains with `takeZ`{.Agda}.
<!--zh-->
它绑定 `hullSat`{.Agda}，即 `findA dM`{.Agda} 在壳中的满足关系，再用 `takeZ`{.Agda} 拆开其中含有的见证。
<!--ja-->
包の中での `findA dM`{.Agda} の充足関係 `hullSat`{.Agda} を束縛し、そこに含まれる証人を `takeZ`{.Agda} で分解する。
<!--/-->

```agda
    step1 (γ , γ∈λ , d∈γ , adγ) =
      bind♯ hullSat takeZ
      where
```

<!--en-->
Likewise the stage `Lset γ`{.Agda} belongs to `Lset lam`{.Agda}.
<!--zh-->
同样，[层]{.term-ref #stage} `Lset γ`{.Agda} 属于 `Lset lam`{.Agda}。
<!--ja-->
同様に、段階 `Lset γ`{.Agda} は `Lset lam`{.Agda} に属する。
<!--/-->

```agda
      Lγ∈Lλ : Lset γ ∈ᵗ Lset lam
      Lγ∈Lλ = Lset∈Lλ γ γ∈λ
```

<!--en-->
The hull element `dM`{.Agda} is `d`{.Agda} together with its membership in the hull.
<!--zh-->
壳的元素 `dM`{.Agda} 是 `d`{.Agda} 连同它属于壳的证明。
<!--ja-->
包の要素 `dM`{.Agda} は、`d`{.Agda} とそれが包に属することの証明の組である。
<!--/-->

```agda
      dM : A.SM
      dM = d , d∈M
```

<!--en-->
Elementarity (`elem`{.Agda}, at the empty environment) turns the satisfaction of `findA dM`{.Agda} in the stage, which `stageA`{.Agda} proved, into satisfaction in the hull. This is where the hull is made to contain the witnesses.
<!--zh-->
初等性 (`elem`{.Agda}，在空环境处) 把 `stageA`{.Agda} 所证明的 `findA dM`{.Agda} 在[层]{.term-ref #stage}中的满足关系，变成它在壳中的满足关系。壳正是在这里被迫含有这些见证。
<!--ja-->
初等性 (`elem`{.Agda}、空の環境での) は、`stageA`{.Agda} が証明した `findA dM`{.Agda} の段階での充足関係を、包での充足関係に変える。包が証人を含むことになるのは、ここである。
<!--/-->

```agda
      hullSat : ⟨ [] Mse.⊨ findA dM ⟩♯
      hullSat = subst ⟨_⟩♯ (sym (elem 0 (findA dM) []))
        (stageA d γ od adγ d∈γ dM refl d∈Lλ Ld∈Lλ Lγ∈Lλ)
```

<!--en-->
Three steps unpack that satisfaction, one for each existential quantifier of `findA dM`{.Agda}, from the innermost outwards. The step `finishA`{.Agda} handles the innermost. Its hypothesis is a hull element `a`{.Agda} that satisfies the embedded description at `a`{.Agda}, `d'`{.Agda} and `z`{.Agda}, with `d'`{.Agda} equal to `d`{.Agda}.
<!--zh-->
三个步骤拆开这个满足关系，分别对应 `findA dM`{.Agda} 的每个存在量词，由内向外。步骤 `finishA`{.Agda} 处理最内层的量词。它的假设是壳的一个元素 `a`{.Agda}，它在 `a`{.Agda}、`d'`{.Agda} 与 `z`{.Agda} 处满足嵌入后的描述，且 `d'`{.Agda} 等于 `d`{.Agda}。
<!--ja-->
三つのステップがこの充足関係を分解する。`findA dM`{.Agda} の各存在量化子に一つずつ対応し、内側から外側へ進む。ステップ `finishA`{.Agda} は最も内側を扱う。その仮定は、`a`{.Agda}、`d'`{.Agda}、`z`{.Agda} で埋め込まれた記述を満たす包の要素 `a`{.Agda} であり、`d'`{.Agda} は `d`{.Agda} に等しい。
<!--/-->

```agda
      finishA : (z d' : A.SM)
              → Σ[ a ∶ A.SM ]
                  ( ⟨ (a ∷ d' ∷ z ∷ []) Mse.⊨ embed stageFo ⟩♯
                  × (d' .fst ≡ d) )
```

<!--en-->
Its conclusion is the unwrapped `Witness d`{.Agda}. The bounding set is `z`{.Agda} itself, which is in the hull. The stage `Lset d`{.Agda} is shown below to be in the hull (`Ld∈M`{.Agda}), and the description `amb'`{.Agda} holds of it.
<!--zh-->
它的结论是拆开后的 `Witness d`{.Agda}。界集就是 `z`{.Agda} 本身，它在壳中。下面将证明[层]{.term-ref #stage} `Lset d`{.Agda} 在壳中 (`Ld∈M`{.Agda})，且描述 `amb'`{.Agda} 对它成立。
<!--ja-->
その結論は、開いた形の `Witness d`{.Agda} である。界集合は `z`{.Agda} 自身であり、これは包に属する。段階 `Lset d`{.Agda} が包に属すること (`Ld∈M`{.Agda}) は以下で示され、記述 `amb'`{.Agda} がそれについて成り立つ。
<!--/-->

```agda
              → Σ[ w ∶ S ] ( w ∈ᵗ M × Lset d ∈ᵗ M
                           × ⟨ (Lset d ∷ d ∷ w ∷ []) ⊨ₚ stageFo ⟩♯ )
      finishA z d' (a , sat , ed) = z .fst , z .snd , Ld∈M , amb'
```

<!--en-->
The satisfaction in the hull is a truth of the description in the hierarchy: `Cy.atM`{.Agda} identifies the satisfaction of a bounded formula in the hull with its truth at the underlying sets.
<!--zh-->
壳中的满足关系就是描述在层级中的真值：`Cy.atM`{.Agda} 把有界公式在壳中的满足关系等同于它在底层集合处的真值。
<!--ja-->
包での充足関係は、記述の階層での真理である。`Cy.atM`{.Agda} は、有界論理式の包での充足関係を、基礎となる集合での真理に等置する。
<!--/-->

```agda
        where
        amb : ⟨ (a .fst ∷ d' .fst ∷ z .fst ∷ []) ⊨ₚ stageFo ⟩♯
        amb = subst ⟨_⟩♯ (Cy.atM Δ₀-stageFo (a ∷ d' ∷ z ∷ [])) sat
```

<!--en-->
Soundness identifies `a`{.Agda}. The theorem `stage-sound`{.Agda} applies to the three sets, which are constructible by `isLλ`{.Agda} and `Hull⊆L`{.Agda}, and shows that `a`{.Agda} is the stage `Lset d'`{.Agda}.
<!--zh-->
可靠性确定了 `a`{.Agda}。定理 `stage-sound`{.Agda} 作用于这三个集合，它们由 `isLλ`{.Agda} 与 `Hull⊆L`{.Agda} 是可构造的，并证明 `a`{.Agda} 就是[层]{.term-ref #stage} `Lset d'`{.Agda}。
<!--ja-->
健全性が `a`{.Agda} を同定する。定理 `stage-sound`{.Agda} は三つの集合に適用される。それらは `isLλ`{.Agda} と `Hull⊆L`{.Agda} により構成可能であり、定理は `a`{.Agda} が段階 `Lset d'`{.Agda} であることを示す。
<!--/-->

```agda
        ea : a .fst ≡ Lset d
        ea = stage-sound (a .fst) (d' .fst) (z .fst)
               (isLλ (a .fst) (Hull⊆L (a .fst) (a .snd)))
               (isLλ (d' .fst) (Hull⊆L (d' .fst) (d' .snd)))
               (isLλ (z .fst) (Hull⊆L (z .fst) (z .snd))) amb
```

<!--en-->
The equation `ed`{.Agda} between `d'`{.Agda} and `d`{.Agda} then replaces `d'`{.Agda} by `d`{.Agda}.
<!--zh-->
`d'`{.Agda} 与 `d`{.Agda} 的等式 `ed`{.Agda} 再把 `d'`{.Agda} 换成 `d`{.Agda}。
<!--ja-->
続いて、`d'`{.Agda} と `d`{.Agda} の等式 `ed`{.Agda} が `d'`{.Agda} を `d`{.Agda} に置き換える。
<!--/-->

```agda
             ∙ cong Lset ed
```

<!--en-->
Consequently the stage `Lset d`{.Agda} is in the hull, since `a`{.Agda} is, and we transport along `ea`{.Agda}.
<!--zh-->
于是[层]{.term-ref #stage} `Lset d`{.Agda} 在壳中，因为 `a`{.Agda} 在壳中，我们沿 `ea`{.Agda} 传输。
<!--ja-->
したがって、`a`{.Agda} が包に属するので、段階 `Lset d`{.Agda} も包に属する。`ea`{.Agda} に沿って輸送すればよい。
<!--/-->

```agda
        Ld∈M : Lset d ∈ᵗ M
        Ld∈M = subst (λ w → w ∈ᵗ M) ea (a .snd)
```

<!--en-->
The description holds of `Lset d`{.Agda}, `d`{.Agda} and `z`{.Agda}, by substituting `ea`{.Agda} and `ed`{.Agda} into `amb`{.Agda}.
<!--zh-->
把 `ea`{.Agda} 与 `ed`{.Agda} 代入 `amb`{.Agda}，描述对 `Lset d`{.Agda}、`d`{.Agda} 与 `z`{.Agda} 成立。
<!--ja-->
`amb`{.Agda} に `ea`{.Agda} と `ed`{.Agda} を代入すると、記述は `Lset d`{.Agda}、`d`{.Agda}、`z`{.Agda} について成り立つ。
<!--/-->

```agda
        amb' : ⟨ (Lset d ∷ d ∷ z .fst ∷ []) ⊨ₚ stageFo ⟩♯
        amb' = subst (λ v → ⟨ (v ∷ d ∷ z .fst ∷ []) ⊨ₚ stageFo ⟩♯) ea
          (subst (λ p → ⟨ (a .fst ∷ p ∷ z .fst ∷ []) ⊨ₚ stageFo ⟩♯) ed amb)
```

<!--en-->
The middle step opens the existential quantifier for `d'`{.Agda}. The remaining existential, for the stage `a`{.Agda}, is a sheaf existential, and `map♯`{.Agda} hands it to `finishA`{.Agda}.
<!--zh-->
中间一步打开 `d'`{.Agda} 的存在量词。其余的存在量词，即对[层]{.term-ref #stage} `a`{.Agda} 的量词，是层化存在量化，`map♯`{.Agda} 把它交给 `finishA`{.Agda}。
<!--ja-->
中間のステップは `d'`{.Agda} についての存在量化子を開く。残る存在量化子、すなわち段階 `a`{.Agda} についてのものは層化存在量化であり、`map♯`{.Agda} がそれを `finishA`{.Agda} に渡す。
<!--/-->

```agda
      takeD : (z : A.SM)
            → Σ[ d' ∶ A.SM ]
                ⟨ (d' ∷ z ∷ []) Mse.⊨ ∃̇ (embed stageFo ∧̇ (var (suc zero) ≐ con dM)) ⟩♯
            → Witness d
      takeD z (d' , hd) = map♯ (finishA z d') hd
```

<!--en-->
The outermost step opens the quantifier for the bounding set `z`{.Agda} with `bind♯`{.Agda} and continues with `takeD`{.Agda}.
<!--zh-->
最外层的一步用 `bind♯`{.Agda} 打开界集 `z`{.Agda} 的量词，并继续用 `takeD`{.Agda}。
<!--ja-->
最も外側のステップは、`bind♯`{.Agda} で界集合 `z`{.Agda} についての量化子を開き、`takeD`{.Agda} で続ける。
<!--/-->

```agda
      takeZ : Σ[ z ∶ A.SM ]
                ⟨ (z ∷ []) Mse.⊨ ∃̇ (∃̇ (embed stageFo ∧̇ (var (suc zero) ≐ con dM))) ⟩♯
            → Witness d
      takeZ (z , hz) = bind♯ hz (takeD z)
```

<!--en-->
## The collapse commutes with the stages

We now come to the point that elementarity alone cannot reach. **Lemma** (`commute`{.Agda}) For an ordinal `d`{.Agda} of the hull, the stage `Lset d`{.Agda} is in the hull, and the collapse of this stage is the stage of the collapse: `π (Lset d) ≡ Lset (π d)`{.Agda}.
<!--zh-->
## 塌缩与各层可交换

现在来到仅凭初等性无法到达的地方。**引理** (`commute`{.Agda}) 对壳的序数 `d`{.Agda}，[层]{.term-ref #stage} `Lset d`{.Agda} 在壳中，并且这个[层]{.term-ref #stage}的塌缩就是塌缩的[层]{.term-ref #stage}：`π (Lset d) ≡ Lset (π d)`{.Agda}。
<!--ja-->
## 崩壊は段階と可換である

ここで、初等性だけでは届かないところに来る。**補題** (`commute`{.Agda}) 包の順序数 `d`{.Agda} について、段階 `Lset d`{.Agda} は包に属し、この段階の崩壊は崩壊の段階である。すなわち `π (Lset d) ≡ Lset (π d)`{.Agda} が成り立つ。
<!--/-->

```agda
  commute : (d : S) → IsOrd d → (d∈M : d ∈ᵗ M)
          → Lset d ∈ᵗ M × (π (Lset d) ≡ Lset (π d))
```

<!--en-->
**Proof** By `witness`{.Agda}, there merely is a set `z`{.Agda} of the hull such that the description holds of `Lset d`{.Agda}, `d`{.Agda} and `z`{.Agda}, with `Lset d`{.Agda} in the hull. The goal is a conjunction of a membership and an equation between sets of `V♯`{.Agda}. The membership is a null proposition, and the path between sets is null (`nullPath`{.Agda}), so the conjunction is null (`_∧̃_`{.Agda}) and `rec♯`{.Agda} eliminates the sheaf existential into it.
<!--zh-->
**证明** 由 `witness`{.Agda}，仅仅存在壳的一个集合 `z`{.Agda}，使描述对 `Lset d`{.Agda}、`d`{.Agda} 与 `z`{.Agda} 成立，且 `Lset d`{.Agda} 在壳中。目标是一个成员关系与一个 `V♯`{.Agda} 中集合之间的等式的合取。成员关系是零化命题，集合之间的路径是零化的 (`nullPath`{.Agda})，所以合取是零化的 (`_∧̃_`{.Agda})，`rec♯`{.Agda} 把层化存在量化消去到其中。
<!--ja-->
**証明** `witness`{.Agda} により、包の集合 `z`{.Agda} で、記述が `Lset d`{.Agda}、`d`{.Agda}、`z`{.Agda} について成り立ち、`Lset d`{.Agda} が包に属するものが単に存在する。ゴールは、帰属と `V♯`{.Agda} の集合の間の等式の連言である。帰属は零化命題であり、集合の間のパスは零化的 (`nullPath`{.Agda}) なので、連言は零化命題 (`_∧̃_`{.Agda}) であり、`rec♯`{.Agda} が層化存在量化をその中へ除去する。
<!--/-->

```agda
  commute d od d∈M =
    rec♯ (((Lset d ∈ M) ∧̃ (Path♯ (π (Lset d)) (Lset (π d)) , nullPath (π (Lset d)) (Lset (π d)))) .fst)
         (((Lset d ∈ M) ∧̃ (Path♯ (π (Lset d)) (Lset (π d)) , nullPath (π (Lset d)) (Lset (π d)))) .snd)
           go (witness d od d∈M)
```

<!--en-->
For a witness `z`{.Agda} in the hull, the first component of the result is the membership `Ld∈M`{.Agda} that the witness already contains. The second is the equation `eq`{.Agda}, obtained in two steps from the description.
<!--zh-->
对壳中的见证 `z`{.Agda}，结果的第一个分量是见证已经含有的成员关系 `Ld∈M`{.Agda}。第二个分量是等式 `eq`{.Agda}，由描述分两步得到。
<!--ja-->
包の中の証人 `z`{.Agda} に対し、結果の第一成分は、証人がすでに含んでいる帰属 `Ld∈M`{.Agda} である。第二成分は等式 `eq`{.Agda} であり、記述から二段階で得られる。
<!--/-->

```agda
    where
    go : Σ[ z ∶ S ] ( z ∈ᵗ M × Lset d ∈ᵗ M
                    × ⟨ (Lset d ∷ d ∷ z ∷ []) ⊨ₚ stageFo ⟩♯ )
       → Lset d ∈ᵗ M × (π (Lset d) ≡ Lset (π d))
    go (z , z∈M , Ld∈M , amb) = Ld∈M , eq
```

<!--en-->
The description is bounded, so the collapse carries it: `push`{.Agda} sends its truth at `Lset d`{.Agda}, `d`{.Agda} and `z`{.Agda} to its truth at their collapses.
<!--zh-->
描述是有界的，所以塌缩搬运它：`push`{.Agda} 把它在 `Lset d`{.Agda}、`d`{.Agda}、`z`{.Agda} 处的真值送到它在这三者的塌缩处的真值。
<!--ja-->
記述は有界なので、崩壊がそれを運ぶ。`push`{.Agda} は、`Lset d`{.Agda}、`d`{.Agda}、`z`{.Agda} での真理を、それらの崩壊での真理へ送る。
<!--/-->

```agda
      where
      pushed : ⟨ (π (Lset d) ∷ π d ∷ π z ∷ []) ⊨ₚ stageFo ⟩♯
      pushed = Cy.push Δ₀-stageFo ((Lset d , Ld∈M) ∷ (d , d∈M) ∷ (z , z∈M) ∷ []) amb
```

<!--en-->
Soundness now applies to the collapsed triple. It says that the first collapsed set is the stage of the second, so the equation `eq`{.Agda} is obtained by `stage-sound`{.Agda}, with `π z`{.Agda} as the bounding set.
<!--zh-->
可靠性现在作用于塌缩后的三元组。它说第一个塌缩后的集合是第二个的[层]{.term-ref #stage}，所以等式 `eq`{.Agda} 由 `stage-sound`{.Agda} 得到，以 `π z`{.Agda} 为界集。
<!--ja-->
健全性が崩壊した三つ組に適用される。それは、一つ目の崩壊した集合が二つ目の段階であることを述べるので、等式 `eq`{.Agda} は `π z`{.Agda} を界集合として `stage-sound`{.Agda} から得られる。
<!--/-->

```agda
      eq : π (Lset d) ≡ Lset (π d)
      eq = stage-sound (π (Lset d)) (π d) (π z)
```

<!--en-->
The theorem asks that the three collapsed sets be constructible. Each is the collapse of an element of the hull (`HS.C.πX-intro`{.Agda}), and `pixL`{.Agda} says that all such sets are constructible. The last argument is the pushed description.
<!--zh-->
该定理要求这三个塌缩后的集合都是可构造的。每一个都是壳的某个元素的塌缩 (`HS.C.πX-intro`{.Agda})，而 `pixL`{.Agda} 说所有这样的集合都是可构造的。最后一个参数是推过去的描述。
<!--ja-->
この定理は、崩壊した三つの集合が構成可能であることを求める。それぞれは包の要素の崩壊であり (`HS.C.πX-intro`{.Agda})、`pixL`{.Agda} はそのような集合がすべて構成可能であることを述べる。最後の引数は、押し出された記述である。
<!--/-->

```agda
             (pixL (π (Lset d)) (HS.C.πX-intro (Lset d) Ld∈M))
             (pixL (π d) (HS.C.πX-intro d d∈M))
             (pixL (π z) (HS.C.πX-intro z z∈M))
             pushed
```

<!--en-->
**Lemma** (`stageIn`{.Agda}) This is the first hypothesis of condensation: if an ordinal `δ`{.Agda} is in the collapse of the hull, then so is its stage `Lset δ`{.Agda}.
<!--zh-->
**引理** (`stageIn`{.Agda}) 这是凝聚的第一个假设：若序数 `δ`{.Agda} 在壳的塌缩中，则它的[层]{.term-ref #stage} `Lset δ`{.Agda} 也在其中。
<!--ja-->
**補題** (`stageIn`{.Agda}) これは凝縮の第一の仮定である。順序数 `δ`{.Agda} が包の崩壊に属するなら、その段階 `Lset δ`{.Agda} も属する。
<!--/-->

```agda
  stageIn : (δ : S) → IsOrd δ → δ ∈ᵗ HS.C.πX → Lset δ ∈ᵗ HS.C.πX
```

<!--en-->
**Proof** That `δ`{.Agda} belongs to the collapse of the hull says that it is the image `π d`{.Agda} of a member `d`{.Agda} of the hull, merely (`HS.C.πX-member`{.Agda}). The goal is a membership proposition, so `recΩ`{.Agda} unpacks this into `go`{.Agda}.
<!--zh-->
**证明** `δ`{.Agda} 属于壳的塌缩，意味着它仅仅是壳的某个成员 `d`{.Agda} 的像 `π d`{.Agda} (`HS.C.πX-member`{.Agda})。目标是成员关系命题，所以 `recΩ`{.Agda} 把这一点拆开交给 `go`{.Agda}。
<!--ja-->
**証明** `δ`{.Agda} が包の崩壊に属することは、それが包の要素 `d`{.Agda} の像 `π d`{.Agda} であることを、単に意味する (`HS.C.πX-member`{.Agda})。ゴールは帰属の命題なので、`recΩ`{.Agda} がこれを分解して `go`{.Agda} に渡す。
<!--/-->

```agda
  stageIn δ oδ δ∈πX =
    recΩ (Lset δ ∈ HS.C.πX) go (HS.C.πX-member δ δ∈πX)
    where
    go : Σ[ d ∶ S ] (d ∈ᵗ M × (π d ≡ δ)) → Lset δ ∈ᵗ HS.C.πX
```

<!--en-->
Given `d`{.Agda}, its membership in the hull and the equation `e`{.Agda} between `π d`{.Agda} and `δ`{.Agda}, the lemma `commute`{.Agda} says that the collapse of `Lset d`{.Agda} is `Lset (π d)`{.Agda}, and hence `Lset δ`{.Agda} along `e`{.Agda}. The set `Lset d`{.Agda} is in the hull, so its collapse is in the collapse of the hull (`HS.C.πX-intro`{.Agda}). Transporting along the resulting equation gives the goal.
<!--zh-->
给定 `d`{.Agda}、它属于壳的证明，以及 `π d`{.Agda} 与 `δ`{.Agda} 之间的等式 `e`{.Agda}，引理 `commute`{.Agda} 说 `Lset d`{.Agda} 的塌缩是 `Lset (π d)`{.Agda}，沿 `e`{.Agda} 也就是 `Lset δ`{.Agda}。集合 `Lset d`{.Agda} 在壳中，所以它的塌缩在壳的塌缩中 (`HS.C.πX-intro`{.Agda})。沿所得的等式传输即得目标。
<!--ja-->
`d`{.Agda}、それが包に属すること、`π d`{.Agda} と `δ`{.Agda} の間の等式 `e`{.Agda} が与えられると、補題 `commute`{.Agda} により `Lset d`{.Agda} の崩壊は `Lset (π d)`{.Agda} であり、`e`{.Agda} に沿って `Lset δ`{.Agda} でもある。集合 `Lset d`{.Agda} は包に属するので、その崩壊は包の崩壊に属する (`HS.C.πX-intro`{.Agda})。得られた等式に沿って輸送すればゴールが得られる。
<!--/-->

```agda
    go (d , d∈M , e) =
      subst (λ w → w ∈ᵗ HS.C.πX) (cm .snd ∙ cong Lset e)
            (HS.C.πX-intro (Lset d) (cm .fst))
```

<!--en-->
To apply `commute`{.Agda} we need `d`{.Agda} to be an ordinal. It is, because `π d`{.Agda} equals the ordinal `δ`{.Agda}, and `ord-pull`{.Agda} reflects ordinals along the collapse.
<!--zh-->
要应用 `commute`{.Agda}，需要 `d`{.Agda} 是序数。它确是序数，因为 `π d`{.Agda} 等于序数 `δ`{.Agda}，而 `ord-pull`{.Agda} 沿塌缩反映序数。
<!--ja-->
`commute`{.Agda} を適用するには、`d`{.Agda} が順序数である必要がある。実際そうである。`π d`{.Agda} が順序数 `δ`{.Agda} に等しく、`ord-pull`{.Agda} が崩壊に沿って順序数を反映するからである。
<!--/-->

```agda
      where
      od : IsOrd d
      od = ord-pull d d∈M (subst IsOrd (sym e) oδ)
```

<!--en-->
This is the output of `commute`{.Agda} at `d`{.Agda}.
<!--zh-->
这是 `commute`{.Agda} 在 `d`{.Agda} 处的输出。
<!--ja-->
これは `d`{.Agda} における `commute`{.Agda} の出力である。
<!--/-->

```agda
      cm : Lset d ∈ᵗ M × (π (Lset d) ≡ Lset (π d))
      cm = commute d od d∈M
```

<!--en-->
## Covering the hull by stages

The second hypothesis asks that the collapse place each element of the hull in a stage whose index is an ordinal of the collapse. **Lemma** (`cover`{.Agda}) For every element `y`{.Agda} of the hull, there merely is an ordinal `γ`{.Agda} in the collapse of the hull with `π y`{.Agda} in `Lset γ`{.Agda}. The conclusion is a sheaf existential, because the argument only finds some such `γ`{.Agda} and chooses none.
<!--zh-->
## 用各层覆盖壳

第二个假设要求塌缩把壳的每个元素放进某个[层]{.term-ref #stage}，其索引是塌缩中的序数。**引理** (`cover`{.Agda}) 对壳的每个元素 `y`{.Agda}，仅仅存在壳的塌缩中的序数 `γ`{.Agda}，使 `π y`{.Agda} 属于 `Lset γ`{.Agda}。结论是层化存在量化，因为论证只是找到某个这样的 `γ`{.Agda}，并不选取其中任何一个。
<!--ja-->
## 段階による包の被覆

第二の仮定は、崩壊が包の各要素を、添字が崩壊の順序数であるような段階の中に置くことを求める。**補題** (`cover`{.Agda}) 包の各要素 `y`{.Agda} に対し、包の崩壊に属する順序数 `γ`{.Agda} で `π y`{.Agda} が `Lset γ`{.Agda} に属するものが単に存在する。結論は層化存在量化である。論証はそのような `γ`{.Agda} を見つけるだけで、どれも選ばないからである。
<!--/-->

```agda
  cover : (y : S) → y ∈ᵗ M
        → ∥ Σ[ γ ∶ S ] (IsOrd γ × γ ∈ᵗ HS.C.πX × π y ∈ᵗ Lset γ) ∥♯[ ℓ ]
```

<!--en-->
**Proof** An element of the hull lies in `Lset lam`{.Agda}, so by `Lset-out`{.Agda} it lies in `𝒟ₒ (Lset c)`{.Agda} for some `c`{.Agda} in `lam`{.Agda}. We continue with such a `c`{.Agda}.
<!--zh-->
**证明** 壳的元素属于 `Lset lam`{.Agda}，所以由 `Lset-out`{.Agda}，它属于某个 `lam`{.Agda} 中的 `c`{.Agda} 的 `𝒟ₒ (Lset c)`{.Agda}。我们用这样一个 `c`{.Agda} 继续。
<!--ja-->
**証明** 包の要素は `Lset lam`{.Agda} に属するので、`Lset-out`{.Agda} により、`lam`{.Agda} のある `c`{.Agda} について `𝒟ₒ (Lset c)`{.Agda} に属する。そのような `c`{.Agda} を使って続ける。
<!--/-->

```agda
  cover y y∈M = bind♯ (Lset-out lam y (Hull⊆L y y∈M)) go
    where
```

<!--en-->
We name the goal `Goal`{.Agda}, which is the conclusion of the lemma.
<!--zh-->
我们把目标命名为 `Goal`{.Agda}，它就是引理的结论。
<!--ja-->
ゴールに `Goal`{.Agda} と名前を付ける。これは補題の結論である。
<!--/-->

```agda
    Goal : Type (ℓ-suc ℓ)
    Goal = ∥ Σ[ γ ∶ S ] (IsOrd γ × γ ∈ᵗ HS.C.πX × π y ∈ᵗ Lset γ) ∥♯[ ℓ ]
```

<!--en-->
The element `y`{.Agda} lies in the next stage after `Lset c`{.Agda}, the stage at the successor `p`{.Agda} of `c`{.Agda}. Superadequacy of `lam`{.Agda}, applied to `p`{.Agda}, gives an adequate `γ`{.Agda} above `p`{.Agda}, and we continue with `go₂`{.Agda}.
<!--zh-->
元素 `y`{.Agda} 属于 `Lset c`{.Agda} 之后的下一[层]{.term-ref #stage}，即 `c`{.Agda} 的后继 `p`{.Agda} 处的[层]{.term-ref #stage}。对 `p`{.Agda} 应用 `lam`{.Agda} 的超充分性，得到高于 `p`{.Agda} 的充分层 `γ`{.Agda}，我们用 `go₂`{.Agda} 继续。
<!--ja-->
要素 `y`{.Agda} は `Lset c`{.Agda} の次の段階、すなわち `c`{.Agda} の後者 `p`{.Agda} における段階に属する。`p`{.Agda} に `lam`{.Agda} の強化された十分性を適用すると、`p`{.Agda} より上の十分な段階 `γ`{.Agda} が得られ、`go₂`{.Agda} で続ける。
<!--/-->

```agda
    go : Σ[ c ∶ S ] (c ∈ᵗ lam × y ∈ᵗ 𝒟ₒ (Lset c)) → Goal
    go (c , c∈λ , y∈D) = bind♯ (sup p p∈λ) go₂
      where
```

<!--en-->
We write `p`{.Agda} for the successor `sucV c`{.Agda}.
<!--zh-->
我们把后继 `sucV c`{.Agda} 记作 `p`{.Agda}。
<!--ja-->
後者 `sucV c`{.Agda} を `p`{.Agda} と書く。
<!--/-->

```agda
      p : S
      p = sucV c
```

<!--en-->
The ordinal `p`{.Agda} belongs to `lam`{.Agda}, because `lam`{.Agda} is closed under successor. It is an ordinal as the successor of `c`{.Agda}, a member of the ordinal `lam`{.Agda}.
<!--zh-->
序数 `p`{.Agda} 属于 `lam`{.Agda}，因为 `lam`{.Agda} 对后继封闭。它是序数，因为它是 `c`{.Agda} 的后继，而 `c`{.Agda} 是序数 `lam`{.Agda} 的成员。
<!--ja-->
順序数 `p`{.Agda} は `lam`{.Agda} に属する。`lam`{.Agda} が後者について閉じているからである。`p`{.Agda} が順序数であるのは、順序数 `lam`{.Agda} の要素 `c`{.Agda} の後者だからである。
<!--/-->

```agda
      p∈λ : p ∈ᵗ lam
      p∈λ = succλ c c∈λ

      op : IsOrd p
      op = suc-ord (mem-ord {A = lam} ordλ c c∈λ)
```

<!--en-->
The element `y`{.Agda} lies in `Lset p`{.Agda}, because the next stage is the definable power set (`Lset-suc`{.Agda}) and `y`{.Agda} lies in `𝒟ₒ (Lset c)`{.Agda}.
<!--zh-->
元素 `y`{.Agda} 属于 `Lset p`{.Agda}，因为下一[层]{.term-ref #stage}是可定义幂集 (`Lset-suc`{.Agda})，而 `y`{.Agda} 属于 `𝒟ₒ (Lset c)`{.Agda}。
<!--ja-->
要素 `y`{.Agda} は `Lset p`{.Agda} に属する。次の段階は定義可能冪集合であり (`Lset-suc`{.Agda})、`y`{.Agda} は `𝒟ₒ (Lset c)`{.Agda} に属するからである。
<!--/-->

```agda
      y∈Lp : y ∈ᵗ Lset p
      y∈Lp = subst (λ w → y ∈ᵗ w) (sym (Lset-suc c)) y∈D
```

<!--en-->
Given the adequate `γ`{.Agda} above `p`{.Agda}, we use elementarity again. The sentence `findP yM`{.Agda} is true in the stage and therefore in the hull, and this provides a bounding set, an ordinal and a stage of the hull.
<!--zh-->
给定高于 `p`{.Agda} 的充分层 `γ`{.Agda}，我们再次使用初等性。句子 `findP yM`{.Agda} 在[层]{.term-ref #stage}中为真，因而在壳中为真，这提供了壳的一个界集、一个序数和一个[层]{.term-ref #stage}。
<!--ja-->
`p`{.Agda} より上の十分な段階 `γ`{.Agda} が与えられたので、再び初等性を用いる。文 `findP yM`{.Agda} は段階で真であり、したがって包でも真であり、これが包の界集合、順序数、段階を与える。
<!--/-->

```agda
      go₂ : Σ[ γ ∶ S ] (γ ∈ᵗ lam × p ∈ᵗ γ × Adequate γ) → Goal
      go₂ (γ , γ∈λ , p∈γ , adγ) = bind♯ hullSat takeZ
        where
```

<!--en-->
The hull element `yM`{.Agda} is `y`{.Agda} together with its membership in the hull.
<!--zh-->
壳的元素 `yM`{.Agda} 是 `y`{.Agda} 连同它属于壳的证明。
<!--ja-->
包の要素 `yM`{.Agda} は、`y`{.Agda} とそれが包に属することの証明の組である。
<!--/-->

```agda
        yM : A.SM
        yM = y , y∈M
```

<!--en-->
The sentence is satisfied in the stage by `stageP`{.Agda}, with the memberships supplied by `ord∈Lλ`{.Agda} and `Lset∈Lλ`{.Agda}, and in the hull by elementarity.
<!--zh-->
句子在[层]{.term-ref #stage}中被满足，由 `stageP`{.Agda} 给出，所需的成员关系由 `ord∈Lλ`{.Agda} 与 `Lset∈Lλ`{.Agda} 提供；再由初等性，它在壳中也被满足。
<!--ja-->
文は段階で `stageP`{.Agda} により充足され、必要な帰属は `ord∈Lλ`{.Agda} と `Lset∈Lλ`{.Agda} が供給する。初等性により、包でも充足される。
<!--/-->

```agda
        hullSat : ⟨ [] Mse.⊨ findP yM ⟩♯
        hullSat = subst ⟨_⟩♯ (sym (elem 0 (findP yM) []))
          (stageP y p γ op adγ p∈γ yM refl y∈Lp
            (ord∈Lλ p op p∈λ) (Lset∈Lλ p p∈λ) (Lset∈Lλ γ γ∈λ))
```

<!--en-->
The innermost step has the shape of `finishA`{.Agda}. Its hypothesis is a stage `u`{.Agda} of the hull, with ordinal slot `a`{.Agda} and bounding set `z`{.Agda}, that satisfies the embedded description and contains `y`{.Agda}.
<!--zh-->
最内层的一步与 `finishA`{.Agda} 的形状相同。它的假设是壳的一个[层]{.term-ref #stage} `u`{.Agda}，其序数位置为 `a`{.Agda}，界集为 `z`{.Agda}，它满足嵌入后的描述并且含有 `y`{.Agda}。
<!--ja-->
最も内側のステップは `finishA`{.Agda} と同じ形をしている。その仮定は、序数の位置が `a`{.Agda}、界集合が `z`{.Agda} である包の段階 `u`{.Agda} で、埋め込まれた記述を満たし、`y`{.Agda} を含むものである。
<!--/-->

```agda
        finishP : (z a : A.SM)
                → Σ[ u ∶ A.SM ]
                    ( ⟨ (u ∷ a ∷ z ∷ []) Mse.⊨ embed stageFo ⟩♯
                    × y ∈ᵗ u .fst )
```

<!--en-->
Its conclusion is the ordinal we are after. Write `p′`{.Agda} for the ordinal given by `a`{.Agda}. The collapse `π p′`{.Agda} is an ordinal (`ord-push`{.Agda}) in the collapse of the hull (`HS.C.πX-intro`{.Agda}), and `π y`{.Agda} lies in the stage `Lset (π p′)`{.Agda}, as `πy∈`{.Agda} will show.
<!--zh-->
它的结论就是我们要找的序数。把 `a`{.Agda} 给出的序数记作 `p′`{.Agda}。塌缩 `π p′`{.Agda} 是序数 (`ord-push`{.Agda})，且在壳的塌缩中 (`HS.C.πX-intro`{.Agda})，而 `π y`{.Agda} 属于[层]{.term-ref #stage} `Lset (π p′)`{.Agda}，这由 `πy∈`{.Agda} 给出。
<!--ja-->
その結論が、求める順序数である。`a`{.Agda} が与える順序数を `p′`{.Agda} と書く。崩壊 `π p′`{.Agda} は順序数であり (`ord-push`{.Agda})、包の崩壊に属し (`HS.C.πX-intro`{.Agda})、`π y`{.Agda} は段階 `Lset (π p′)`{.Agda} に属する。これは `πy∈`{.Agda} が示す。
<!--/-->

```agda
                → Σ[ β ∶ S ] (IsOrd β × β ∈ᵗ HS.C.πX
                              × π y ∈ᵗ Lset β)
        finishP z a (u , sat , y∈u) =
          π p′ , ord-push p′ (a .snd) op′ , HS.C.πX-intro p′ (a .snd) , πy∈
```

<!--en-->
As before, `Cy.atM`{.Agda} turns the satisfaction in the hull into the truth of the description in the hierarchy.
<!--zh-->
同前，`Cy.atM`{.Agda} 把壳中的满足关系变成描述在层级中的真值。
<!--ja-->
前と同様に、`Cy.atM`{.Agda} は包での充足関係を、記述の階層での真理に変える。
<!--/-->

```agda
          where
          amb : ⟨ (u .fst ∷ a .fst ∷ z .fst ∷ []) ⊨ₚ stageFo ⟩♯
          amb = subst ⟨_⟩♯ (Cy.atM Δ₀-stageFo (u ∷ a ∷ z ∷ [])) sat
```

<!--en-->
The ordinal slot of the description is `p′`{.Agda}. It is an ordinal because the first conjunct `isOrd-at-p`{.Agda} of the description says so (`isOrd-at-p-out`{.Agda}).
<!--zh-->
描述的序数位置是 `p′`{.Agda}。它是序数，因为描述的第一个合取项 `isOrd-at-p`{.Agda} 这样说 (`isOrd-at-p-out`{.Agda})。
<!--ja-->
記述の順序数の位置は `p′`{.Agda} である。それが順序数であるのは、記述の第一の連言項 `isOrd-at-p`{.Agda} がそう述べるからである (`isOrd-at-p-out`{.Agda})。
<!--/-->

```agda
          p′ : S
          p′ = a .fst

          op′ : IsOrd p′
          op′ = isOrd-at-p-out (u .fst) p′ (z .fst) (amb .fst)
```

<!--en-->
Soundness identifies `u`{.Agda}, as it did in `witness`{.Agda}: it is the stage `Lset p′`{.Agda}.
<!--zh-->
可靠性确定了 `u`{.Agda}，同在 `witness`{.Agda} 中一样：它是[层]{.term-ref #stage} `Lset p′`{.Agda}。
<!--ja-->
`witness`{.Agda} のときと同様に、健全性が `u`{.Agda} を同定する。それは段階 `Lset p′`{.Agda} である。
<!--/-->

```agda
          u≡ : u .fst ≡ Lset p′
          u≡ = stage-sound (u .fst) p′ (z .fst)
                 (isLλ (u .fst) (Hull⊆L (u .fst) (u .snd)))
                 (isLλ p′ (Hull⊆L p′ (a .snd)))
                 (isLλ (z .fst) (Hull⊆L (z .fst) (z .snd))) amb
```

<!--en-->
Hence `y`{.Agda} lies in `Lset p′`{.Agda}.
<!--zh-->
于是 `y`{.Agda} 属于 `Lset p′`{.Agda}。
<!--ja-->
したがって `y`{.Agda} は `Lset p′`{.Agda} に属する。
<!--/-->

```agda
          y∈Lp′ : y ∈ᵗ Lset p′
          y∈Lp′ = subst (λ v → y ∈ᵗ v) u≡ y∈u
```

<!--en-->
Now `commute`{.Agda} applies to `p′`{.Agda}: the stage `Lset p′`{.Agda} is in the hull and collapses to `Lset (π p′)`{.Agda}. Since `y`{.Agda} belongs to `Lset p′`{.Agda} and both lie in the hull, the collapse preserves the membership (`member-push`{.Agda}), so `π y`{.Agda} belongs to `π (Lset p′)`{.Agda}, which is `Lset (π p′)`{.Agda}.
<!--zh-->
现在 `commute`{.Agda} 适用于 `p′`{.Agda}：[层]{.term-ref #stage} `Lset p′`{.Agda} 在壳中，并塌缩为 `Lset (π p′)`{.Agda}。因为 `y`{.Agda} 属于 `Lset p′`{.Agda} 且两者都在壳中，塌缩保持这一成员关系 (`member-push`{.Agda})，所以 `π y`{.Agda} 属于 `π (Lset p′)`{.Agda}，即 `Lset (π p′)`{.Agda}。
<!--ja-->
ここで `commute`{.Agda} が `p′`{.Agda} に適用できる。段階 `Lset p′`{.Agda} は包に属し、`Lset (π p′)`{.Agda} へ崩壊する。`y`{.Agda} が `Lset p′`{.Agda} に属し、両者が包にあるので、崩壊は帰属を保ち (`member-push`{.Agda})、`π y`{.Agda} は `π (Lset p′)`{.Agda} に属する。これは `Lset (π p′)`{.Agda} である。
<!--/-->

```agda
          cm : Lset p′ ∈ᵗ M × (π (Lset p′) ≡ Lset (π p′))
          cm = commute p′ op′ (a .snd)

          πy∈ : π y ∈ᵗ Lset (π p′)
          πy∈ = subst (λ w → π y ∈ᵗ w) (cm .snd)
                  (Cy.member-push (Lset p′) y (cm .fst) y∈M y∈Lp′)
```

<!--en-->
Unpacking mirrors `witness`{.Agda}. The step `takeA`{.Agda} opens the existential quantifier for the ordinal slot `a`{.Agda}, and `map♯`{.Agda} hands the innermost one, for the stage `u`{.Agda}, to `finishP`{.Agda}.
<!--zh-->
拆解的方式与 `witness`{.Agda} 相同。步骤 `takeA`{.Agda} 打开序数位置 `a`{.Agda} 的存在量词，`map♯`{.Agda} 把最内层的、对[层]{.term-ref #stage} `u`{.Agda} 的量词交给 `finishP`{.Agda}。
<!--ja-->
分解の仕方は `witness`{.Agda} と同じである。ステップ `takeA`{.Agda} は順序数の位置 `a`{.Agda} についての存在量化子を開き、`map♯`{.Agda} が最も内側の、段階 `u`{.Agda} についてのものを `finishP`{.Agda} に渡す。
<!--/-->

```agda
        takeA : (z : A.SM)
              → Σ[ a ∶ A.SM ]
                  ⟨ (a ∷ z ∷ []) Mse.⊨ ∃̇ (embed stageFo ∧̇ (con yM ∈̇ var zero)) ⟩♯
              → Goal
        takeA z (a , ha) = map♯ (finishP z a) ha
```

<!--en-->
The outermost step opens the quantifier for the bounding set `z`{.Agda} with `bind♯`{.Agda} and continues with `takeA`{.Agda}.
<!--zh-->
最外层的一步用 `bind♯`{.Agda} 打开界集 `z`{.Agda} 的量词，并继续用 `takeA`{.Agda}。
<!--ja-->
最も外側のステップは、`bind♯`{.Agda} で界集合 `z`{.Agda} についての量化子を開き、`takeA`{.Agda} で続ける。
<!--/-->

```agda
        takeZ : Σ[ z ∶ A.SM ]
                  ⟨ (z ∷ []) Mse.⊨ ∃̇ (∃̇ (embed stageFo ∧̇ (con yM ∈̇ var zero))) ⟩♯
              → Goal
        takeZ (z , hz) = bind♯ hz (takeA z)
```

<!--en-->
With both hypotheses proved, the final module of the hull chapter applies. The module `HS.Condense`{.Agda} takes `stageIn`{.Agda} and `cover`{.Agda} and proves the condensation statement.
<!--zh-->
两个假设都已证明，壳那一章的最后一个模块便适用。模块 `HS.Condense`{.Agda} 接收 `stageIn`{.Agda} 与 `cover`{.Agda}，并证明凝聚的陈述。
<!--ja-->
二つの仮定が証明されたので、包の章の最後のモジュールが適用できる。モジュール `HS.Condense`{.Agda} は `stageIn`{.Agda} と `cover`{.Agda} を受け取り、凝縮の主張を証明する。
<!--/-->

```agda
  module Cn = HS.Condense stageIn cover using (condenses)
```

<!--en-->
**Theorem** (`condenses`{.Agda}) The collapse of the hull is a stage: there is an ordinal `β`{.Agda} such that `HS.C.πX`{.Agda} equals `Lset β`{.Agda}.
<!--zh-->
**定理** (`condenses`{.Agda}) 壳的塌缩是一个[层]{.term-ref #stage}：存在序数 `β`{.Agda}，使 `HS.C.πX`{.Agda} 等于 `Lset β`{.Agda}。
<!--ja-->
**定理** (`condenses`{.Agda}) 包の崩壊は段階である。順序数 `β`{.Agda} で、`HS.C.πX`{.Agda} が `Lset β`{.Agda} に等しいものが存在する。
<!--/-->

```agda
  condenses : Σ[ β ∶ S ] (IsOrd β × (HS.C.πX ≡ Lset β))
  condenses = Cn.condenses
```

</div>
</details>

<!--en-->
## Recap

Condensation (`condenses`{.Agda}) says that the Mostowski collapse of an elementary Skolem hull inside a superadequate stage is a stage. The chapter reduces it to two statements about the collapse. The statement `stageIn`{.Agda} follows from `commute`{.Agda}, which says that the collapse of the stage of an ordinal of the hull is the stage of its collapse. The statement `cover`{.Agda} follows from the same lemma and from the sentence `findP`{.Agda}, which locates, for each element of the hull, a stage of the hull that contains it. Elementarity alone could not give `commute`{.Agda}, because `Lset`{.Agda} is an operation. The bounded description of the stage relation does give it: the description is carried through the stage, the hull and the collapse as a bounded formula, superadequacy supplies the bounding sets, and soundness reads the stage back out of the collapsed description.
<!--zh-->
## 小结

凝聚 (`condenses`{.Agda}) 说，超充分层内的初等 Skolem 壳的 Mostowski 塌缩是一个[层]{.term-ref #stage}。本章把它归结为关于塌缩的两个陈述。陈述 `stageIn`{.Agda} 由 `commute`{.Agda} 推出，后者说壳的序数的[层]{.term-ref #stage}的塌缩，就是它的塌缩的[层]{.term-ref #stage}。陈述 `cover`{.Agda} 由同一个引理，以及句子 `findP`{.Agda} 推出，后者为壳的每个元素找到壳中含有它的一个[层]{.term-ref #stage}。仅凭初等性得不到 `commute`{.Agda}，因为 `Lset`{.Agda} 是运算。[层]{.term-ref #stage}关系的有界描述则给出它：描述作为有界公式穿过[层]{.term-ref #stage}、壳与塌缩，超充分性提供界集，可靠性再从塌缩后的描述中把[层]{.term-ref #stage}读回来。
<!--ja-->
## まとめ

凝縮 (`condenses`{.Agda}) は、強化された十分な段階の内部にある初等的な Skolem 包の Mostowski 崩壊が段階であることを述べる。本章はそれを崩壊についての二つの主張に帰着させた。主張 `stageIn`{.Agda} は `commute`{.Agda} から従う。`commute`{.Agda} は、包の順序数の段階の崩壊が、その崩壊の段階であることを述べる。主張 `cover`{.Agda} は、同じ補題と、包の各要素について、それを含む包の段階を見つける文 `findP`{.Agda} から従う。初等性だけでは `commute`{.Agda} は得られない。`Lset`{.Agda} が演算だからである。段階関係の有界な記述はそれを与える。記述は有界論理式として段階、包、崩壊を通り抜け、強化された十分性が界集合を供給し、健全性が崩壊した記述から段階を読み戻す。
<!--/-->
