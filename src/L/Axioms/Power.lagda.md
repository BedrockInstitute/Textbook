```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The power set in L
<!--zh-->
# L 中的幂集
<!--ja-->
# L における冪集合
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter proves the power set axiom in the constructible universe (`hasPowerL`{.Agda}). The constructible subsets of a set lie among the members of its power set in the hierarchy, which are indexed by a small type. To bound their stages below a single ordinal, constructibility must be selected by a small condition. It is a statement about the whole constructible universe, but under the description principle it is stable, and stable resizing, which the description principle implies, gives it a small copy. Separating the subsets out of the stage at that ordinal then gives the power set. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章在可构造宇宙中证明幂集公理 (`hasPowerL`{.Agda})。一个集合的可构造子集都是它在累积层级中的幂集的成员，而这些成员由一个小类型索引。要把它们所在的[层]{.term-ref #stage}界定在同一个序数之下，可构造性必须由一个小条件选出。它是关于整个可构造宇宙的陈述，但在描述原理之下它是稳定的，而描述原理所蕴涵的稳定命题降级为它提供小副本。再从该序数所对应的[层]{.term-ref #stage}中分离出这些子集，便得到幂集。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は構成可能宇宙において冪集合の公理を証明する (`hasPowerL`{.Agda})。集合の構成可能な部分集合は、累積階層における冪集合の成員の中にあり、その成員は小さな型で添字づけられる。それらの段階を一つの順序数の下に抑えるには、構成可能性を小さな条件で選び出さなければならない。構成可能性は構成可能宇宙全体についての主張であるが、記述原理のもとでは安定であり、記述原理が導く安定命題リサイズがその小さな複製を与える。そのうえで、その順序数に対応する段階からこれらの部分集合を分出すると冪集合が得られる。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Axioms.Power {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; hProp♯≡; stable→null; module Connectives )
open import V.Description using ( Description→StableResizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; ∀̇∈ )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( 𝒫V; power← )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono; _⊨_ )
open import L.Ordinal {ℓ} Ω♯r using ( boundingOrd )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem; stableIsL )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS )
open import L.Axioms.Full {ℓ} ds Ω♯r using ( hasSeparationL )
```

<!--en-->
## The setting

A power set axiom asks for a set whose members are exactly the subsets of a given set `a`{.Agda}. We read it in the constructible structure `𝒮ʟ`{.Agda}. Opening it brings in the carrier `S`{.Agda}, whose elements are sets of `V♯`{.Agda} paired with a proof that they are constructible, and the membership relation `_∈ˢ_`{.Agda}, valued in the null propositions. The type of proofs of membership in `V♯`{.Agda} is written `_∈ᵗ_`{.Agda}, and the connectives of the null propositions interpret the logical symbols.
<!--zh-->
## 设置

幂集公理要求：对给定的集合 `a`{.Agda}，存在一个集合，其元素恰是 `a`{.Agda} 的全部子集。我们在可构造结构 `𝒮ʟ`{.Agda} 中读取它。打开该结构，就引入载体 `S`{.Agda}，其元素是 `V♯`{.Agda} 的集合配上它可构造的证明，以及取值于零化命题的成员关系 `_∈ˢ_`{.Agda}。`V♯`{.Agda} 中成员关系证明的类型记作 `_∈ᵗ_`{.Agda}，零化命题的联结词解释各逻辑符号。
<!--ja-->
## 設定

冪集合の公理は、与えられた集合 `a`{.Agda} に対して、その部分集合全体をちょうど要素とする集合の存在を求める。これを構成可能構造 `𝒮ʟ`{.Agda} の中で読む。この構造を開くと、台 `S`{.Agda} が入る。その要素は `V♯`{.Agda} の集合と、それが構成可能であることの証明の対である。また、零化命題に値をとる帰属関係 `_∈ˢ_`{.Agda} も入る。`V♯`{.Agda} における帰属の証明の型は `_∈ᵗ_`{.Agda} と書き、零化命題の結合子が論理記号を解釈する。
<!--/-->

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
The vocabulary of a set-theoretic structure is collected in `ModelL`{.Agda}. From it we use `SetOf Q`{.Agda}, the type of sets whose members are exactly the elements satisfying `Q`{.Agda}, and the inclusion `a ⊆ˢ b`{.Agda}. The axiom for `a`{.Agda} states that `SetOf (λ x → x ⊆ˢ a)`{.Agda} is contractible, so there is exactly one set of subsets of `a`{.Agda}. Over all `a`{.Agda}, this is the named axiom `PowerSet`{.Agda}.
<!--zh-->
集合论结构的词汇集中在 `ModelL`{.Agda} 中。我们取用其中的 `SetOf Q`{.Agda}，即元素恰是满足 `Q`{.Agda} 者的集合所成的类型，以及包含关系 `a ⊆ˢ b`{.Agda}。`a`{.Agda} 的幂集公理断言 `SetOf (λ x → x ⊆ˢ a)`{.Agda} 可缩，即恰有一个由 `a`{.Agda} 的子集组成的集合。对所有 `a`{.Agda} 而言，这就是具名公理 `PowerSet`{.Agda}。
<!--ja-->
集合論的構造の語彙は `ModelL`{.Agda} にまとめられている。ここからは、`Q`{.Agda} を満たす要素だけを要素とする集合の型 `SetOf Q`{.Agda} と、包含関係 `a ⊆ˢ b`{.Agda} を使う。`a`{.Agda} の冪集合の公理は、`SetOf (λ x → x ⊆ˢ a)`{.Agda} が可縮であること、すなわち `a`{.Agda} の部分集合からなる集合がちょうど一つ存在することを述べる。すべての `a`{.Agda} についてまとめたものが名前つきの公理 `PowerSet`{.Agda} である。
<!--/-->

```agda
module ModelL = FOL.ZFModel 𝒮ʟ sheafTruth
open ModelL using ( SetOf; _⊆ˢ_; PowerSet )
```

<!--en-->
Formulas are interpreted in `𝒮ʟ`{.Agda} by the satisfaction relation that `L.Constructible`{.Agda} obtains from the absoluteness machinery at the transitive class `isL`{.Agda} and shares with every later chapter. This relation, which we write `γ ⊨ φ`{.Agda}, evaluates a formula `φ`{.Agda} at an environment `γ`{.Agda} of constructible sets.
<!--zh-->
公式在 `𝒮ʟ`{.Agda} 中由满足关系解释，这个关系由 `L.Constructible`{.Agda} 在传递类 `isL`{.Agda} 上从绝对性设施得到，并为后续各章共用。这个满足关系写作 `γ ⊨ φ`{.Agda}，在可构造集合的环境 `γ`{.Agda} 处对公式 `φ`{.Agda} 求值。
<!--ja-->
論理式は、`L.Constructible`{.Agda} が推移的クラス `isL`{.Agda} で絶対性の仕組みから作り、後の章と共有する充足関係によって `𝒮ʟ`{.Agda} の中で解釈される。その充足関係を `γ ⊨ φ`{.Agda} と書き、構成可能集合の環境 `γ`{.Agda} で論理式 `φ`{.Agda} を評価する。
<!--/-->

<!--en-->
## Subsets as a formula

A set `x`{.Agda} is a subset of `a`{.Agda} when every member of `x`{.Agda} belongs to `a`{.Agda}. This is a bounded condition on `x`{.Agda}: a universal quantifier over the members of `x`{.Agda}, applied to a membership atom. In the object language it is the formula `subFo a`{.Agda} with one free variable. The bounding term of `∀̇∈`{.Agda} is evaluated in the environment `x ∷ []`{.Agda} and is therefore `var zero`{.Agda}, whereas inside the body `var zero`{.Agda} is the quantified variable and `con a`{.Agda} names the constant `a`{.Agda}. Satisfying `subFo a`{.Agda} at `x`{.Agda} unfolds to `x ⊆ˢ a`{.Agda}, so this formula expresses the subset relation inside the constructible universe.
<!--zh-->
## 作为公式的子集关系

集合 `x`{.Agda} 是 `a`{.Agda} 的子集，当且仅当 `x`{.Agda} 的每个元素都属于 `a`{.Agda}。这是对 `x`{.Agda} 的有界条件：对 `x`{.Agda} 的元素作全称量化，再作用于一个成员关系原子。在对象语言中它是带一个自由变元的公式 `subFo a`{.Agda}。`∀̇∈`{.Agda} 的界限词项在环境 `x ∷ []`{.Agda} 中求值，所以是 `var zero`{.Agda}；而在主体内部，`var zero`{.Agda} 是被量化的变元，`con a`{.Agda} 是指称 `a`{.Agda} 的常元名。`x`{.Agda} 满足 `subFo a`{.Agda} 经展开就是 `x ⊆ˢ a`{.Agda}，所以这条公式在可构造宇宙内部表达子集关系。
<!--ja-->
## 論理式としての部分集合関係

集合 `x`{.Agda} が `a`{.Agda} の部分集合であるとは、`x`{.Agda} のすべての要素が `a`{.Agda} に属することである。これは `x`{.Agda} についての有界な条件であり、`x`{.Agda} の要素にわたる全称量化を所属の原子に施したものである。対象言語では、自由変数を一つもつ論理式 `subFo a`{.Agda} がこれにあたる。`∀̇∈`{.Agda} の界の項は環境 `x ∷ []`{.Agda} で評価されるので `var zero`{.Agda} であり、本体の内部では `var zero`{.Agda} は量化された変数、`con a`{.Agda} は `a`{.Agda} を指す定数名である。`x`{.Agda} が `subFo a`{.Agda} を満たすことは、展開すると `x ⊆ˢ a`{.Agda} になるので、この論理式は構成可能宇宙の内部で部分集合関係を表す。
<!--/-->

```agda
subFo : S → Formula S 1
subFo a = ∀̇∈ (var zero) (var zero ∈̇ con a)
```

<!--en-->
## Bounding the constructible subsets

To obtain the power set by separation we need one stage of the constructible hierarchy that contains every constructible subset of `a`{.Agda}. The subsets of `a`{.Agda} in the ambient hierarchy `V♯`{.Agda} are the members of a set `𝒫V A`{.Agda}, whose members are indexed by a small type. A constructible subset is such a member and lies in a least stage, and a small family of ordinals has a bounding ordinal. The family of constructible members of `𝒫V A`{.Agda} is not indexed by a small type as it stands, because constructibility `isL v`{.Agda} is a proposition of level `ℓ-suc ℓ`{.Agda}. Under the description principle it is stable, however (`stableIsL`{.Agda}), and stable resizing, which the description principle implies, gives it a small copy. The module `Bound`{.Agda} carries out this argument for a fixed `a`{.Agda}. Inside it, `A`{.Agda} is the underlying set of `a`{.Agda} and `P`{.Agda} is its power set `𝒫V A`{.Agda} in `V♯`{.Agda}.
<!--zh-->
## 界定可构造子集

要通过分离得到幂集，需要可构造层级中的一个[层]{.term-ref #stage}，使它包含 `a`{.Agda} 的每个可构造子集。`a`{.Agda} 在外围[层级]{.term-ref #hierarchy} `V♯`{.Agda} 中的子集是集合 `𝒫V A`{.Agda} 的元素，这些元素由一个小类型编号。可构造子集就是这样的元素，并落在一个最小的[层]{.term-ref #stage}中，而小的序数族有上界序数。然而，`𝒫V A`{.Agda} 的可构造元素所成的族本身并不由小类型编号，因为可构造性 `isL v`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上的命题。然而在描述原理之下它是稳定的 (`stableIsL`{.Agda})，而描述原理所蕴涵的稳定命题降级给它一个小副本。模块 `Bound`{.Agda} 对固定的 `a`{.Agda} 完成这一论证。在其中，`A`{.Agda} 是 `a`{.Agda} 的[底层]{.gloss}集合，`P`{.Agda} 是它在 `V♯`{.Agda} 中的幂集 `𝒫V A`{.Agda}。
<!--ja-->
## 構成可能部分集合の上界

冪集合を分出によって得るには、`a`{.Agda} のすべての構成可能部分集合を含む構成可能階層の段階が一つ必要である。周囲の階層 `V♯`{.Agda} における `a`{.Agda} の部分集合は集合 `𝒫V A`{.Agda} の要素であり、これらの要素は小さな型で番号付けられる。構成可能部分集合はそのような要素であり、最小の段階に属する。また、小さい順序数の族には上界順序数がある。ところが、`𝒫V A`{.Agda} の構成可能な要素の族は、そのままでは小さな型で番号付けられない。構成可能性 `isL v`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} の命題だからである。しかし記述原理のもとではこれは安定であり (`stableIsL`{.Agda})、記述原理が導く安定命題リサイズがそれに小さな複製を与える。モジュール `Bound`{.Agda} は固定した `a`{.Agda} についてこの議論を実行する。その中で `A`{.Agda} は `a`{.Agda} の基礎集合、`P`{.Agda} は `V♯`{.Agda} におけるその冪集合 `𝒫V A`{.Agda} である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Bound (a : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    A P : V♯
    A = a .fst
    P = 𝒫V A
```

<!--en-->
For every set `v`{.Agda}, constructibility `isL v`{.Agda} is stable by `stableIsL`{.Agda}, hence null at its own level. Stable resizing, obtained from `ds`{.Agda} by `Description→StableResizing`{.Agda}, therefore gives a proposition of the small universe `hProp ℓ`{.Agda} together with an equivalence between its underlying type and `⟨ isL v ⟩`{.Agda}. The function `rsz`{.Agda} returns this pair.
<!--zh-->
对每个集合 `v`{.Agda}，可构造性 `isL v`{.Agda} 由 `stableIsL`{.Agda} 是稳定的，因而在自身等级上是零化的。因此由 `Description→StableResizing`{.Agda} 从 `ds`{.Agda} 得到的稳定命题降级给出小宇宙 `hProp ℓ`{.Agda} 中的一个命题，以及它的底层类型与 `⟨ isL v ⟩`{.Agda} 之间的类型等价。函数 `rsz`{.Agda} 返回这一对。
<!--ja-->
任意の集合 `v`{.Agda} について、構成可能性 `isL v`{.Agda} は `stableIsL`{.Agda} により安定であり、したがって自分のレベルで零化的である。そこで `Description→StableResizing`{.Agda} により `ds`{.Agda} から得る安定命題リサイズが、小さな宇宙 `hProp ℓ`{.Agda} の命題と、その基礎型と `⟨ isL v ⟩`{.Agda} の間の型同値を与える。関数 `rsz`{.Agda} はこの対を返す。
<!--/-->

```agda
    rsz : (v : V♯) → Σ[ Q ∶ hProp ℓ ] (⟨ isL v ⟩ ≃ ⟨ Q ⟩)
    rsz v = Description→StableResizing ds (isL v) (stable→null (ℓ-suc ℓ) (isL v) (stableIsL ds v))
```

<!--en-->
The index type consists of the members `m`{.Agda} of the presentation of `P`{.Agda} whose small constructibility proposition holds. It has level `ℓ`{.Agda}, and it indexes exactly the constructible subsets of `A`{.Agda}.
<!--zh-->
下标类型由 `P`{.Agda} 的呈现中使小的可构造性命题成立的元素 `m`{.Agda} 组成。它的等级是 `ℓ`{.Agda}，并且恰好为 `A`{.Agda} 的可构造子集编号。
<!--ja-->
添字の型は、`P`{.Agda} の提示の要素 `m`{.Agda} のうち、小さな構成可能性の命題が成り立つものからなる。そのレベルは `ℓ`{.Agda} であり、`A`{.Agda} の構成可能部分集合をちょうど番号付ける。
<!--/-->

```agda
  Ix : Type ℓ
  Ix = Σ[ m ∶ ⟪ P ⟫ ] ⟨ rsz (⟪ P ⟫↪ m) .fst ⟩
```

<!--en-->
Given `i : Ix`{.Agda}, the equivalence in `rsz`{.Agda} read backwards turns the small proof into a proof that the subset `⟪ P ⟫↪ (i .fst)`{.Agda} is constructible.
<!--zh-->
给定 `i : Ix`{.Agda}，把 `rsz`{.Agda} 中的类型等价反向读取，就把小的证明变成子集 `⟪ P ⟫↪ (i .fst)`{.Agda} 可构造的证明。
<!--ja-->
`i : Ix`{.Agda} が与えられたとき、`rsz`{.Agda} の型同値を逆向きに読めば、小さな証明は部分集合 `⟪ P ⟫↪ (i .fst)`{.Agda} が構成可能であることの証明になる。
<!--/-->

```agda
  private
    unres : (i : Ix) → ⟨ isL (⟪ P ⟫↪ (i .fst)) ⟩
    unres i = invEq (rsz (⟪ P ⟫↪ (i .fst)) .snd) (i .snd)
```

<!--en-->
A constructible set has a least stage that contains it, and `stage`{.Agda} returns its index. The function `stg`{.Agda} assigns this stage index to each indexed subset.
<!--zh-->
可构造集合有包含它的最小[层]{.term-ref #stage}，`stage`{.Agda} 返回它的索引。函数 `stg`{.Agda} 为每个被编号的子集指派这个层索引。
<!--ja-->
構成可能集合には、それを含む最小の段階があり、`stage`{.Agda} はその添字を返す。関数 `stg`{.Agda} は、番号付けられた各部分集合にこの段階の添字を割り当てる。
<!--/-->

```agda
    stg : Ix → V♯
    stg i = stage (⟪ P ⟫↪ (i .fst)) (unres i)
```

<!--en-->
The type `Ix`{.Agda} is small and every stage index is an ordinal by `stage-ord`{.Agda}, so `boundingOrd`{.Agda} supplies an ordinal above all of them, together with the proof that `stg i ∈ᵗ β`{.Agda} for every `i`{.Agda}.
<!--zh-->
类型 `Ix`{.Agda} 是小的，且由 `stage-ord`{.Agda} 知每个层索引都是序数，因此 `boundingOrd`{.Agda} 给出一个高于它们全体的序数，并附带对每个 `i`{.Agda} 成立的 `stg i ∈ᵗ β`{.Agda} 的证明。
<!--ja-->
型 `Ix`{.Agda} は小さく、`stage-ord`{.Agda} によりすべての段階の添字は順序数なので、`boundingOrd`{.Agda} はそれらすべての上にある順序数を、すべての `i`{.Agda} について `stg i ∈ᵗ β`{.Agda} が成り立つという証明とともに与える。
<!--/-->

```agda
    b : Σ[ β ∶ V♯ ] (IsOrd β × ((i : Ix) → stg i ∈ᵗ β))
    b = boundingOrd Ix stg (λ i → stage-ord (⟪ P ⟫↪ (i .fst)) (unres i))
```

<!--en-->
The first component of `b`{.Agda} is the bounding ordinal `β`{.Agda}, and the second component certifies that `β`{.Agda} is an ordinal.
<!--zh-->
`b`{.Agda} 的第一分量是上界序数 `β`{.Agda}，第二分量证明 `β`{.Agda} 是序数。
<!--ja-->
`b`{.Agda} の第一成分が上界順序数 `β`{.Agda} であり、第二成分は `β`{.Agda} が順序数であることを保証する。
<!--/-->

```agda
  β : V♯
  β = b .fst

  oβ : IsOrd β
  oβ = b .snd .fst
```

<!--en-->
**Lemma** (`below`{.Agda}) Every constructible subset of `a`{.Agda} is a member of the stage `Lset β`{.Agda}.
<!--zh-->
**引理** (`below`{.Agda}) `a`{.Agda} 的每个可构造子集都是[层]{.term-ref #stage} `Lset β`{.Agda} 的元素。
<!--ja-->
**補題** (`below`{.Agda}) `a`{.Agda} のすべての構成可能部分集合は、段階 `Lset β`{.Agda} の要素である。
<!--/-->

```agda
  below : (x : S) → ⟨ x ⊆ˢ a ⟩♯ → x .fst ∈ᵗ Lset β
```

<!--en-->
**Proof** Let `x : S`{.Agda} and `x⊆a : ⟨ x ⊆ˢ a ⟩♯`{.Agda} be given. We find an index `i : Ix`{.Agda} whose subset is `x .fst`{.Agda}. Then `stage-mem`{.Agda} places `x .fst`{.Agda} in the stage `Lset (stg i)`{.Agda}, the membership `stg i ∈ᵗ β`{.Agda} carries it into `Lset β`{.Agda} by `Lset-mono`{.Agda}, and a transport along the identification of `⟪ P ⟫↪ m`{.Agda} with `x .fst`{.Agda} finishes the proof. The local definitions below construct the index.
<!--zh-->
**证明** 给定 `x : S`{.Agda} 与 `x⊆a : ⟨ x ⊆ˢ a ⟩♯`{.Agda}。我们找到一个下标 `i : Ix`{.Agda}，使它对应的子集就是 `x .fst`{.Agda}。于是 `stage-mem`{.Agda} 把 `x .fst`{.Agda} 放入[层]{.term-ref #stage} `Lset (stg i)`{.Agda}，`stg i ∈ᵗ β`{.Agda} 经 `Lset-mono`{.Agda} 把它带入 `Lset β`{.Agda}，最后沿 `⟪ P ⟫↪ m`{.Agda} 与 `x .fst`{.Agda} 的等同作一次传输，证明即告完成。下面的局部定义构造这个下标。
<!--ja-->
**証明** `x : S`{.Agda} と `x⊆a : ⟨ x ⊆ˢ a ⟩♯`{.Agda} が与えられたとする。対応する部分集合が `x .fst`{.Agda} になる添字 `i : Ix`{.Agda} を見つける。すると `stage-mem`{.Agda} が `x .fst`{.Agda} を段階 `Lset (stg i)`{.Agda} に入れ、`stg i ∈ᵗ β`{.Agda} が `Lset-mono`{.Agda} によってそれを `Lset β`{.Agda} に移し、最後に `⟪ P ⟫↪ m`{.Agda} と `x .fst`{.Agda} の同一視に沿って輸送すれば証明が終わる。以下の局所定義がこの添字を構成する。
<!--/-->

```agda
  below x x⊆a = subst (_∈ᵗ Lset β) pa
      (Lset-mono {α = β} {β = stg i} (b .snd .snd i) (stage-mem _ (unres i)))
    where
```

<!--en-->
Every member `v`{.Agda} of `x .fst`{.Agda} belongs to `A`{.Agda}. The set `v`{.Agda} is constructible by the transitivity `isL-trans`{.Agda} of the constructible class, so `v`{.Agda} with this proof is an element of `S`{.Agda}. Applying `x⊆a`{.Agda} to this element and to the membership of `v`{.Agda} in `x .fst`{.Agda} gives the membership of `v`{.Agda} in `A`{.Agda}.
<!--zh-->
`x .fst`{.Agda} 的每个元素 `v`{.Agda} 都属于 `A`{.Agda}。由可构造类的传递性 `isL-trans`{.Agda}，集合 `v`{.Agda} 是可构造的，所以 `v`{.Agda} 连同这个证明是 `S`{.Agda} 的元素。把 `x⊆a`{.Agda} 作用于这个元素以及 `v`{.Agda} 属于 `x .fst`{.Agda} 的证明，便得到 `v`{.Agda} 属于 `A`{.Agda}。
<!--ja-->
`x .fst`{.Agda} のすべての要素 `v`{.Agda} は `A`{.Agda} に属する。構成可能なクラスの推移性 `isL-trans`{.Agda} により集合 `v`{.Agda} は構成可能なので、`v`{.Agda} とこの証明の対は `S`{.Agda} の要素である。この要素と `v`{.Agda} が `x .fst`{.Agda} に属することに `x⊆a`{.Agda} を適用すると、`v`{.Agda} が `A`{.Agda} に属することが得られる。
<!--/-->

```agda
    vsub : (v : V♯) → v ∈ᵗ x .fst → v ∈ᵗ A
    vsub v v∈ = x⊆a (v , isL-trans {x = x .fst} {y = v} v∈ (x .snd)) v∈
```

<!--en-->
By `vsub`{.Agda}, `x .fst`{.Agda} is a subset of `A`{.Agda} in `V♯`{.Agda}, so `power←`{.Agda} places it among the members of `P`{.Agda}. The function `∈-asFiber`{.Agda} turns that membership into an index `m`{.Agda} of the presentation of `P`{.Agda}, together with the path `pa`{.Agda} identifying the member with index `m`{.Agda} and `x .fst`{.Agda}.
<!--zh-->
由 `vsub`{.Agda}，`x .fst`{.Agda} 是 `V♯`{.Agda} 中 `A`{.Agda} 的子集，因此 `power←`{.Agda} 把它放在 `P`{.Agda} 的元素之中。函数 `∈-asFiber`{.Agda} 把这个成员关系变成 `P`{.Agda} 的呈现的一个下标 `m`{.Agda}，并附带路径 `pa`{.Agda}，它把下标为 `m`{.Agda} 的元素与 `x .fst`{.Agda} 等同起来。
<!--ja-->
`vsub`{.Agda} により `x .fst`{.Agda} は `V♯`{.Agda} における `A`{.Agda} の部分集合なので、`power←`{.Agda} はそれを `P`{.Agda} の要素の中に置く。関数 `∈-asFiber`{.Agda} はこの帰属を `P`{.Agda} の提示の添字 `m`{.Agda} に変え、添字 `m`{.Agda} の要素と `x .fst`{.Agda} を同一視するパス `pa`{.Agda} を伴う。
<!--/-->

```agda
    m : ⟪ P ⟫
    m = ∈-asFiber (power← {v = A} {x = x .fst} vsub) .fst
    pa : ⟪ P ⟫↪ m ≡ x .fst
    pa = ∈-asFiber (power← {v = A} {x = x .fst} vsub) .snd
```

<!--en-->
The index `i : Ix`{.Agda} pairs `m`{.Agda} with the small proof. The constructibility of `x .fst`{.Agda} is transported along `pa`{.Agda} to `⟪ P ⟫↪ m`{.Agda}, and the equivalence in `rsz`{.Agda} sends it to the small proposition.
<!--zh-->
下标 `i : Ix`{.Agda} 把 `m`{.Agda} 与小的证明配成一对。`x .fst`{.Agda} 的可构造性沿 `pa`{.Agda} 传输到 `⟪ P ⟫↪ m`{.Agda}，再由 `rsz`{.Agda} 中的类型等价送到小的命题。
<!--ja-->
添字 `i : Ix`{.Agda} は `m`{.Agda} と小さな証明の対である。`x .fst`{.Agda} の構成可能性は `pa`{.Agda} に沿って `⟪ P ⟫↪ m`{.Agda} へ輸送され、`rsz`{.Agda} の型同値によって小さな命題に送られる。
<!--/-->

```agda
    i : Ix
    i = m , equivFun (rsz (⟪ P ⟫↪ m) .snd) (subst (λ w → ⟨ isL w ⟩) (sym pa) (x .snd))
```

</div>
</details>

<!--en-->
## The power set

The stage `Lset β`{.Agda} is the constructible set `LsetS β oβ`{.Agda}, because `β`{.Agda} is an ordinal. Separating from it the elements that satisfy `subFo a`{.Agda} yields the power set.

**Theorem** (`hasPowerL`{.Agda}) For every constructible set `a`{.Agda} there is exactly one constructible set whose members are the constructible subsets of `a`{.Agda}.
<!--zh-->
## 幂集

`β`{.Agda} 是序数，所以[层]{.term-ref #stage} `Lset β`{.Agda} 是可构造集合 `LsetS β oβ`{.Agda}。从它中分离出满足 `subFo a`{.Agda} 的元素，便得到幂集。

**定理** (`hasPowerL`{.Agda}) 对每个可构造集合 `a`{.Agda}，恰有一个可构造集合，其元素是 `a`{.Agda} 的全部可构造子集。
<!--ja-->
## 冪集合

`β`{.Agda} は順序数なので、段階 `Lset β`{.Agda} は構成可能集合 `LsetS β oβ`{.Agda} である。ここから `subFo a`{.Agda} を満たす要素を分出すると、冪集合が得られる。

**定理** (`hasPowerL`{.Agda}) 任意の構成可能集合 `a`{.Agda} に対して、`a`{.Agda} のすべての構成可能部分集合をちょうど要素とする構成可能集合がただ一つ存在する。
<!--/-->

```agda
hasPowerL : PowerSet
```

<!--en-->
**Proof** Full separation `hasSeparationL`{.Agda}, applied to the set `LsetS β oβ`{.Agda} and the formula `subFo a`{.Agda}, gives a unique set of the `x`{.Agda} that belong to `Lset β`{.Agda} and satisfy `subFo a`{.Agda}. It remains to identify this class with `λ x → x ⊆ˢ a`{.Agda}, and we transport along that identification.
<!--zh-->
**证明** 完整分离 `hasSeparationL`{.Agda} 作用于集合 `LsetS β oβ`{.Agda} 与公式 `subFo a`{.Agda}，给出由属于 `Lset β`{.Agda} 且满足 `subFo a`{.Agda} 的 `x`{.Agda} 组成的唯一集合。剩下要把这个类与 `λ x → x ⊆ˢ a`{.Agda} 等同起来，我们沿这一等同作传输。
<!--ja-->
**証明** 完全な分出 `hasSeparationL`{.Agda} を集合 `LsetS β oβ`{.Agda} と論理式 `subFo a`{.Agda} に適用すると、`Lset β`{.Agda} に属して `subFo a`{.Agda} を満たす `x`{.Agda} からなる集合が一意に得られる。あとはこのクラスを `λ x → x ⊆ˢ a`{.Agda} と同一視すればよく、その同一視に沿って輸送する。
<!--/-->

```agda
hasPowerL a =
  subst (λ Q → isContr (SetOf Q)) Q≡
    (hasSeparationL (LsetS (Bound.β a) (Bound.oβ a)) (subFo a))
  where
```

<!--en-->
Both classes are functions into the null propositions, so function extensionality reduces the equality to a pointwise equality of truth values, and `hProp♯≡`{.Agda} reduces that to two implications. If `x`{.Agda} belongs to `Lset β`{.Agda} and satisfies `subFo a`{.Agda}, then the satisfaction is `x ⊆ˢ a`{.Agda} itself, which is the second component. Conversely, `Bound.below a x x⊆a`{.Agda} places `x`{.Agda} in `Lset β`{.Agda}, and `x⊆a`{.Agda} is the satisfaction.
<!--zh-->
两个类都是到零化命题的函数，所以函数外延性把这个等式化为真值的逐点等式，而 `hProp♯≡`{.Agda} 又把它化为两个蕴涵。若 `x`{.Agda} 属于 `Lset β`{.Agda} 且满足 `subFo a`{.Agda}，则这个满足关系就是 `x ⊆ˢ a`{.Agda} 本身，即第二分量。反过来，`Bound.below a x x⊆a`{.Agda} 把 `x`{.Agda} 放入 `Lset β`{.Agda}，而 `x⊆a`{.Agda} 就是满足关系。
<!--ja-->
二つのクラスはどちらも零化命題への関数なので、関数外延性により等式は真理値の各点ごとの等式に帰着し、`hProp♯≡`{.Agda} がそれを二つの含意に帰着させる。`x`{.Agda} が `Lset β`{.Agda} に属して `subFo a`{.Agda} を満たすなら、その充足は `x ⊆ˢ a`{.Agda} そのものであり、それが第二成分である。逆に `Bound.below a x x⊆a`{.Agda} が `x`{.Agda} を `Lset β`{.Agda} に入れ、`x⊆a`{.Agda} が充足である。
<!--/-->

```agda
  Q≡ : (λ x → (x ∈ˢ LsetS (Bound.β a) (Bound.oβ a)) ∧̃ ((x ∷ []) ⊨ subFo a))
     ≡ (λ x → x ⊆ˢ a)
  Q≡ = funExt (λ x → hProp♯≡ (λ h → h .snd) (λ x⊆a → Bound.below a x x⊆a , x⊆a))
```

<!--en-->
## Recap

The power set axiom in the constructible universe is `hasPowerL`{.Agda}. The constructible subsets of `a`{.Agda} are exactly the constructible members of `𝒫V A`{.Agda}. Under the description principle constructibility is stable, and stable resizing makes these members a small family, so `boundingOrd`{.Agda} bounds their stages below one ordinal `β`{.Agda}, and `Bound.below`{.Agda} shows that all of them lie in `Lset β`{.Agda}. Full separation of `subFo a`{.Agda} from `Lset β`{.Agda} then gives the power set.
<!--zh-->
## 小结

可构造宇宙中的幂集公理就是 `hasPowerL`{.Agda}。`a`{.Agda} 的可构造子集恰是 `𝒫V A`{.Agda} 的可构造元素。在描述原理之下可构造性是稳定的，稳定命题降级使这些元素成为一个小的族，于是 `boundingOrd`{.Agda} 把它们的[层]{.term-ref #stage}界定在同一个序数 `β`{.Agda} 之下，`Bound.below`{.Agda} 说明它们都落在 `Lset β`{.Agda} 中。再从 `Lset β`{.Agda} 中对 `subFo a`{.Agda} 作完整分离，便得到幂集。
<!--ja-->
## まとめ

構成可能宇宙における冪集合の公理が `hasPowerL`{.Agda} である。`a`{.Agda} の構成可能部分集合は、`𝒫V A`{.Agda} の構成可能な要素にほかならない。記述原理のもとで構成可能性は安定であり、安定命題リサイズによりこれらの要素は小さな族になり、`boundingOrd`{.Agda} がそれらの段階を一つの順序数 `β`{.Agda} の下に抑え、`Bound.below`{.Agda} がそれらがすべて `Lset β`{.Agda} に属することを示す。そして `Lset β`{.Agda} から `subFo a`{.Agda} を完全に分出すれば、冪集合が得られる。
<!--/-->
