```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The basic axioms
<!--zh-->
# 基本公理
<!--ja-->
# 基本公理
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter proves the first axioms of set theory in the constructible universe, with its structure `𝒮ʟ`{.Agda}: extensionality (`extensionalL`{.Agda}), foundation (`foundationL`{.Agda}), and the existence of the empty set, pairs and unions (`hasEmptyL`{.Agda}, `hasPairL`{.Agda}, `hasUnionL`{.Agda}). The tools are that a definable subset of a stage is constructible (`𝒟ₒ→isL`{.Agda}), that the next stage consists of the definable subsets of the present one (`Lset-suc`{.Agda}), and that two ordinals have a common strict upper bound. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章在可构造宇宙及其结构 `𝒮ʟ`{.Agda} 中证明集合论的最初几条公理：外延性 (`extensionalL`{.Agda})、基础公理 (`foundationL`{.Agda})，以及空集、配对与并集的存在 (`hasEmptyL`{.Agda}、`hasPairL`{.Agda}、`hasUnionL`{.Agda})。所用的工具是：某一[层]{.term-ref #stage}的可定义子集是可构造的 (`𝒟ₒ→isL`{.Agda})，下一[层]{.term-ref #stage}恰由本[层]{.term-ref #stage}的可定义子集组成 (`Lset-suc`{.Agda})，以及两个序数有共同的严格上界。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は構成可能宇宙とその構造 `𝒮ʟ`{.Agda} において、集合論の最初のいくつかの公理を証明する。外延性 (`extensionalL`{.Agda})、基礎の公理 (`foundationL`{.Agda})、および空集合、対、和集合の存在 (`hasEmptyL`{.Agda}、`hasPairL`{.Agda}、`hasUnionL`{.Agda}) である。用いる道具は、段階の定義可能部分集合が構成可能であること (`𝒟ₒ→isL`{.Agda})、次の段階が現在の段階の定義可能部分集合からなること (`Lset-suc`{.Agda})、そして二つの順序数が共通の真の上界をもつことである。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Axioms.Basic {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; hProp♯; ⟨_⟩♯; hProp♯≡; sepHProp♯; glueSheaf; glueSheaf-β
        ; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯; null∥∥♯; module Connectives )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.Syntax using ( Formula; var; con; _≐_; _∈̇_; _∨̇_; ⊤̇; ⊥̇; ∃̇∈ )
open import FOL.ZFStructure
  using ( ZFStructure; sheafTruth; module TruthView; ↾-reflects )
import FOL.ZFModel
open import V.Hierarchy {ℓ}
  using ( V♯; sett; _∈_; 𝒮ᵥ; isSheafV♯; extensionality; extensionalV; ∈-induction )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r
  using ( ∅; ∅-empty; ⁅_,_⁆; pair→; pair←; ⁅_⁆s; ⋃_; ⋃→; ⋃←; sucV; ∈sucV→; self∈sucV; sett-out; pair-singleton )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Definability {ℓ} Ω♯r using ( module DefOf )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮ʟ; isL; nullIsL; isL-trans; IsOrd; Lset; Lset-trans
        ; 𝒟ₒ; 𝒟ₒ-intro; Lset-in; Lset-out; Lset⊆𝒟ₒ
        ; Lset-mono; Lset→isL )
open import L.Ordinal {ℓ} Ω♯r using ( ∅-ord; suc-ord; bound2 )
```

<!--en-->
## Constructible sets and definable subsets

A set is constructible when it lies in some stage whose index is an ordinal, and each stage collects the definable subsets of the earlier ones. Two structures are in play. The first is the cumulative hierarchy with its structure `𝒮ᵥ`{.Agda}, whose membership type we write `x ∈ᵗ y`{.Agda}. The second is the constructible universe with its structure `𝒮ʟ`{.Agda}, whose elements are the sets of the hierarchy together with a proof of constructibility.
<!--zh-->
## 可构造集合与可定义子集

集合是可构造的，当且仅当它落在某个以序数为索引的[层]{.term-ref #stage}中；每一[层]{.term-ref #stage}收集前面各[层]{.term-ref #stage}的可定义子集。这里有两个结构。第一个是累积层级及其结构 `𝒮ᵥ`{.Agda}，其成员关系类型记作 `x ∈ᵗ y`{.Agda}。第二个是可构造宇宙及其结构 `𝒮ʟ`{.Agda}，它的元素是累积层级中的集合连同可构造性的证明。
<!--ja-->
## 構成可能集合と定義可能部分集合

集合が構成可能であるとは、順序数を添字とするある段階に属することであり、各段階は先行する段階の定義可能部分集合を集める。ここでは二つの構造が働く。一つは累積階層とその構造 `𝒮ᵥ`{.Agda} で、その帰属の型を `x ∈ᵗ y`{.Agda} と書く。もう一つは構成可能宇宙とその構造 `𝒮ʟ`{.Agda} で、その要素は累積階層の集合と構成可能性の証明の組である。
<!--/-->

<!--en-->
From here on `S`{.Agda} is the carrier of `𝒮ʟ`{.Agda}, so an element `a : S`{.Agda} is a set `a .fst`{.Agda} of the hierarchy with a proof `a .snd`{.Agda} that it is constructible. The relation `_∈ˢ_`{.Agda} and its type `LT._∈ᵗ_`{.Agda} are the membership of `𝒮ʟ`{.Agda}, while `_∈ᵗ_`{.Agda} remains the membership of the hierarchy, whose sets we write with the type `V♯`{.Agda}.
<!--zh-->
此后 `S`{.Agda} 是 `𝒮ʟ`{.Agda} 的载体，所以元素 `a : S`{.Agda} 是累积层级中的集合 `a .fst`{.Agda}，连同它可构造的证明 `a .snd`{.Agda}。关系 `_∈ˢ_`{.Agda} 及其类型 `LT._∈ᵗ_`{.Agda} 是 `𝒮ʟ`{.Agda} 的成员关系，而 `_∈ᵗ_`{.Agda} 仍是累积层级的成员关系，其中的集合用类型 `V♯`{.Agda} 书写。
<!--ja-->
以降、`S`{.Agda} は `𝒮ʟ`{.Agda} の台であり、要素 `a : S`{.Agda} は累積階層の集合 `a .fst`{.Agda} とその構成可能性の証明 `a .snd`{.Agda} の組である。関係 `_∈ˢ_`{.Agda} とその型 `LT._∈ᵗ_`{.Agda} は `𝒮ʟ`{.Agda} の帰属であり、`_∈ᵗ_`{.Agda} は引き続き累積階層の帰属である。階層の集合は型 `V♯`{.Agda} で表す。
<!--/-->

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open ZFStructure 𝒮ʟ
private module LT = TruthView 𝒮ʟ (sheafTruth _)
```

<!--en-->
The axioms are stated with the connectives and quantifiers on null propositions, from the module `Connectives`{.Agda}. The module `ModelL`{.Agda} instantiates the vocabulary of models of set theory at `𝒮ʟ`{.Agda}. Its type `SetOf Q`{.Agda} consists of the sets `b`{.Agda} whose elements are exactly the `x`{.Agda} satisfying `Q x`{.Agda}, and `setOf-unique`{.Agda} says that, given extensionality, such a set is unique once it exists. The same module names each axiom; the theorems of this chapter are stated as the named axioms `Extensionality`{.Agda}, `Foundation`{.Agda}, `EmptySet`{.Agda}, `Pairing`{.Agda} and `Union`{.Agda}.
<!--zh-->
公理用零化命题上的联结词与量词来陈述，它们来自模块 `Connectives`{.Agda}。模块 `ModelL`{.Agda} 在 `𝒮ʟ`{.Agda} 处实例化集合论模型的词汇。它的类型 `SetOf Q`{.Agda} 由这样的集合 `b`{.Agda} 组成：其元素恰是满足 `Q x`{.Agda} 的那些 `x`{.Agda}；而 `setOf-unique`{.Agda} 说，给定外延性，这样的集合一旦存在就是唯一的。同一个模块给每条公理起了名字；本章的定理就陈述为具名公理 `Extensionality`{.Agda}、`Foundation`{.Agda}、`EmptySet`{.Agda}、`Pairing`{.Agda} 与 `Union`{.Agda}。
<!--ja-->
公理は、モジュール `Connectives`{.Agda} にある零化命題上の結合子と量化子で述べられる。モジュール `ModelL`{.Agda} は、集合論のモデルの語彙を `𝒮ʟ`{.Agda} で具体化したものである。その型 `SetOf Q`{.Agda} は、要素がちょうど `Q x`{.Agda} を満たす `x`{.Agda} であるような集合 `b`{.Agda} からなり、`setOf-unique`{.Agda} は、外延性のもとでそのような集合は存在すれば一意であることを述べる。同じモジュールは各公理に名前を与えており、本章の定理は名前つきの公理 `Extensionality`{.Agda}、`Foundation`{.Agda}、`EmptySet`{.Agda}、`Pairing`{.Agda}、`Union`{.Agda} として述べられる。
<!--/-->

```agda
open Connectives {ℓ}

module ModelL = FOL.ZFModel 𝒮ʟ sheafTruth
open ModelL using ( SetOf; setOf-unique; Extensionality; Foundation; EmptySet; Pairing; Union )
```

<!--en-->
**Lemma** (`𝒟ₒ→isL`{.Agda}) A definable subset of a stage with an ordinal index is constructible. If `x`{.Agda} belongs to `𝒟ₒ (Lset σ)`{.Agda}, then `Lset-in`{.Agda} puts `x`{.Agda} in the next stage `Lset (sucV σ)`{.Agda}, through the index `σ ∈ᵗ sucV σ`{.Agda}, and `sucV σ`{.Agda} is an ordinal by `suc-ord`{.Agda}.
<!--zh-->
**引理** (`𝒟ₒ→isL`{.Agda}) 以序数为索引的[层]{.term-ref #stage}的可定义子集是可构造的。若 `x`{.Agda} 属于 `𝒟ₒ (Lset σ)`{.Agda}，则 `Lset-in`{.Agda} 经下标 `σ ∈ᵗ sucV σ`{.Agda} 把 `x`{.Agda} 放进下一[层]{.term-ref #stage} `Lset (sucV σ)`{.Agda}，而由 `suc-ord`{.Agda}，`sucV σ`{.Agda} 是序数。
<!--ja-->
**補題** (`𝒟ₒ→isL`{.Agda}) 順序数を添字とする段階の定義可能部分集合は構成可能である。`x`{.Agda} が `𝒟ₒ (Lset σ)`{.Agda} に属するなら、`Lset-in`{.Agda} が添字 `σ ∈ᵗ sucV σ`{.Agda} を通して `x`{.Agda} を次の段階 `Lset (sucV σ)`{.Agda} に入れ、`suc-ord`{.Agda} により `sucV σ`{.Agda} は順序数である。
<!--/-->

```agda
𝒟ₒ→isL : (σ : V♯) → IsOrd σ → (x : V♯) → x ∈ᵗ 𝒟ₒ (Lset σ) → ⟨ isL x ⟩
𝒟ₒ→isL σ oσ x x∈𝒟ₒσ = Lset→isL (sucV σ) (suc-ord oσ) x
  (Lset-in (sucV σ) σ x (self∈sucV σ) x∈𝒟ₒσ)
```

<!--en-->
**Lemma** (`defSet→isL`{.Agda}) In practice, membership in `𝒟ₒ (Lset σ)`{.Agda} is given by a formula. If a formula with one free variable and constants from the stage defines `x`{.Agda}, in the sense that `DefOf.defSet (Lset σ) φ ≡ x`{.Agda} holds as a sheaf existential, then `x`{.Agda} is constructible. This is `𝒟ₒ→isL`{.Agda} after `𝒟ₒ-intro`{.Agda}.
<!--zh-->
**引理** (`defSet→isL`{.Agda}) 实际上，属于 `𝒟ₒ (Lset σ)`{.Agda} 是由公式给出的。若有一个带一个自由变元、以该[层]{.term-ref #stage}的元素为常元的公式定义了 `x`{.Agda}，即 `DefOf.defSet (Lset σ) φ ≡ x`{.Agda} 以层化存在量化的方式成立，则 `x`{.Agda} 是可构造的。这是 `𝒟ₒ-intro`{.Agda} 之后的 `𝒟ₒ→isL`{.Agda}。
<!--ja-->
**補題** (`defSet→isL`{.Agda}) 実際には、`𝒟ₒ (Lset σ)`{.Agda} への所属は論理式によって与えられる。自由変数を一つもち、段階の要素を定数とする論理式が `x`{.Agda} を定義する、すなわち `DefOf.defSet (Lset σ) φ ≡ x`{.Agda} が層化存在量化の意味で成り立つなら、`x`{.Agda} は構成可能である。これは `𝒟ₒ-intro`{.Agda} を経た `𝒟ₒ→isL`{.Agda} である。
<!--/-->

```agda
defSet→isL : (σ : V♯) → IsOrd σ → (x : V♯)
           → ∥ Σ[ φ ∶ Formula ⟪ Lset σ ⟫ 1 ] (DefOf.defSet (Lset σ) φ ≡ x) ∥♯[ ℓ ]
           → ⟨ isL x ⟩
defSet→isL σ oσ x p = 𝒟ₒ→isL σ oσ x (𝒟ₒ-intro (Lset σ) x p)
```

<!--en-->
**Lemma** (`isL-Lset`{.Agda}) A stage with an ordinal index is itself constructible. It is a definable subset of itself, defined by the true formula `⊤̇`{.Agda}, by `DefOf.defSet⊤≡A`{.Agda}.
<!--zh-->
**引理** (`isL-Lset`{.Agda}) 以序数为索引的[层]{.term-ref #stage}本身是可构造的。它是自己的可定义子集，由恒真公式 `⊤̇`{.Agda} 定义，这是 `DefOf.defSet⊤≡A`{.Agda}。
<!--ja-->
**補題** (`isL-Lset`{.Agda}) 順序数を添字とする段階はそれ自身が構成可能である。それは自分自身の定義可能部分集合であり、恒真の論理式 `⊤̇`{.Agda} で定義される (`DefOf.defSet⊤≡A`{.Agda})。
<!--/-->

```agda
opaque
  isL-Lset : (β : V♯) → IsOrd β → ⟨ isL (Lset β) ⟩
  isL-Lset β oβ = 𝒟ₒ→isL β oβ (Lset β)
    (𝒟ₒ-intro (Lset β) (Lset β) ∣ ⊤̇ , DefOf.defSet⊤≡A (Lset β) ∣♯)
```

<!--en-->
**Definition** (`LsetS`{.Agda}) The stage with its proof of constructibility is an element of `S`{.Agda}.
<!--zh-->
**定义** (`LsetS`{.Agda}) [层]{.term-ref #stage}连同它可构造的证明是 `S`{.Agda} 的一个元素。
<!--ja-->
**定義** (`LsetS`{.Agda}) 段階とその構成可能性の証明の組は `S`{.Agda} の要素である。
<!--/-->

```agda
LsetS : (β : V♯) → IsOrd β → S
LsetS β oβ = Lset β , isL-Lset β oβ
```

<!--en-->
The next stage is exactly the definable subsets of the present one. The stage `Lset (sucV σ)`{.Agda} is the union of the sets `𝒟ₒ (Lset δ)`{.Agda} over the indices `δ`{.Agda} in `sucV σ`{.Agda}, and the earlier ones are already included in `Lset σ`{.Agda}, hence in `𝒟ₒ (Lset σ)`{.Agda}.

**Lemma** (`Lset-suc`{.Agda}) For every `σ`{.Agda}, `Lset (sucV σ) ≡ 𝒟ₒ (Lset σ)`{.Agda}.
<!--zh-->
下一[层]{.term-ref #stage}恰由本[层]{.term-ref #stage}的可定义子集组成。[层]{.term-ref #stage} `Lset (sucV σ)`{.Agda} 是集合 `𝒟ₒ (Lset δ)`{.Agda} 在 `sucV σ`{.Agda} 的下标 `δ`{.Agda} 上之并，而较早的那些已经包含于 `Lset σ`{.Agda}，因而包含于 `𝒟ₒ (Lset σ)`{.Agda}。

**引理** (`Lset-suc`{.Agda}) 对每个 `σ`{.Agda}，`Lset (sucV σ) ≡ 𝒟ₒ (Lset σ)`{.Agda}。
<!--ja-->
次の段階は、ちょうど現在の段階の定義可能部分集合からなる。段階 `Lset (sucV σ)`{.Agda} は、`sucV σ`{.Agda} の添字 `δ`{.Agda} にわたる集合 `𝒟ₒ (Lset δ)`{.Agda} の和集合であり、より早いものはすでに `Lset σ`{.Agda} に含まれ、したがって `𝒟ₒ (Lset σ)`{.Agda} に含まれる。

**補題** (`Lset-suc`{.Agda}) すべての `σ`{.Agda} について `Lset (sucV σ) ≡ 𝒟ₒ (Lset σ)`{.Agda} である。
<!--/-->

```agda
Lset-suc : (σ : V♯) → Lset (sucV σ) ≡ 𝒟ₒ (Lset σ)
```

<!--en-->
**Proof** By `extensionality`{.Agda}, it suffices to prove the two inclusions `sub₁`{.Agda} and `sub₂`{.Agda}.
<!--zh-->
**证明** 由 `extensionality`{.Agda}，只需证明两个包含关系 `sub₁`{.Agda} 与 `sub₂`{.Agda}。
<!--ja-->
**証明** `extensionality`{.Agda} により、二つの包含 `sub₁`{.Agda} と `sub₂`{.Agda} を示せば十分である。
<!--/-->

```agda
Lset-suc σ = extensionality (Lset (sucV σ)) (𝒟ₒ (Lset σ)) sub₁ sub₂
  where
```

<!--en-->
An element of the stage `Lset (sucV σ)`{.Agda} lies in `𝒟ₒ (Lset δ)`{.Agda} for some `δ`{.Agda} below `sucV σ`{.Agda}. The function `fromEarlier`{.Agda} shows that such an element lies in `𝒟ₒ (Lset σ)`{.Agda}.
<!--zh-->
[层]{.term-ref #stage} `Lset (sucV σ)`{.Agda} 的元素落在某个位于 `sucV σ`{.Agda} 之下的 `δ`{.Agda} 的 `𝒟ₒ (Lset δ)`{.Agda} 中。函数 `fromEarlier`{.Agda} 表明这样的元素属于 `𝒟ₒ (Lset σ)`{.Agda}。
<!--ja-->
段階 `Lset (sucV σ)`{.Agda} の要素は、`sucV σ`{.Agda} より下のある `δ`{.Agda} について `𝒟ₒ (Lset δ)`{.Agda} に属する。関数 `fromEarlier`{.Agda} は、そのような要素が `𝒟ₒ (Lset σ)`{.Agda} に属することを示す。
<!--/-->

```agda
  fromEarlier : (x : V♯)
              → Σ[ δ ∶ V♯ ] ((δ ∈ᵗ sucV σ) × (x ∈ᵗ 𝒟ₒ (Lset δ)))
              → x ∈ᵗ 𝒟ₒ (Lset σ)
```

<!--en-->
Membership of `δ`{.Agda} in `sucV σ`{.Agda} is a sheaf existential of two cases, by `∈sucV→`{.Agda}, and the goal is null, so `rec♯`{.Agda} treats each. If `δ ∈ᵗ σ`{.Agda}, then `x`{.Agda} lies in `Lset σ`{.Agda} by `Lset-in`{.Agda}, hence in its definable subsets by `Lset⊆𝒟ₒ`{.Agda}. If `δ ≡ σ`{.Agda}, we rewrite along the equation.
<!--zh-->
`δ`{.Agda} 属于 `sucV σ`{.Agda} 是两种情形的层化存在量化，由 `∈sucV→`{.Agda} 给出；目标是零化命题，所以 `rec♯`{.Agda} 逐个处理。若 `δ ∈ᵗ σ`{.Agda}，则由 `Lset-in`{.Agda}，`x`{.Agda} 在 `Lset σ`{.Agda} 中，从而由 `Lset⊆𝒟ₒ`{.Agda} 在它的可定义子集中。若 `δ ≡ σ`{.Agda}，则沿等式改写。
<!--ja-->
`δ`{.Agda} の `sucV σ`{.Agda} への所属は、`∈sucV→`{.Agda} により二つの場合の層化存在量化であり、ゴールは零化命題なので、`rec♯`{.Agda} がそれぞれを扱う。`δ ∈ᵗ σ`{.Agda} なら、`Lset-in`{.Agda} により `x`{.Agda} は `Lset σ`{.Agda} に属し、`Lset⊆𝒟ₒ`{.Agda} によりその定義可能部分集合に属する。`δ ≡ σ`{.Agda} なら、等式に沿って書き換える。
<!--/-->

```agda
  fromEarlier x t =
    rec♯ ((x ∈ 𝒟ₒ (Lset σ)) .fst) ((x ∈ 𝒟ₒ (Lset σ)) .snd)
      (⊎-rec (λ δ∈σ → Lset⊆𝒟ₒ σ x (Lset-in σ (t .fst) x δ∈σ (t .snd .snd)))
             (λ δ≡σ → subst (λ w → x ∈ᵗ 𝒟ₒ (Lset w)) δ≡σ (t .snd .snd)))
      (∈sucV→ (t .snd .fst))
```

<!--en-->
For `sub₁`{.Agda}, `Lset-out`{.Agda} presents an element of `Lset (sucV σ)`{.Agda} as a sheaf existential of such a `δ`{.Agda}, and `rec♯`{.Agda} lets us use `fromEarlier`{.Agda}.
<!--zh-->
对 `sub₁`{.Agda}，`Lset-out`{.Agda} 把 `Lset (sucV σ)`{.Agda} 的元素呈现为这样的 `δ`{.Agda} 的层化存在量化，`rec♯`{.Agda} 让我们可以使用 `fromEarlier`{.Agda}。
<!--ja-->
`sub₁`{.Agda} では、`Lset-out`{.Agda} が `Lset (sucV σ)`{.Agda} の要素をそのような `δ`{.Agda} の層化存在量化として提示し、`rec♯`{.Agda} により `fromEarlier`{.Agda} を使える。
<!--/-->

```agda
  sub₁ : (x : V♯) → x ∈ᵗ Lset (sucV σ) → x ∈ᵗ 𝒟ₒ (Lset σ)
  sub₁ x x∈ = rec♯ ((x ∈ 𝒟ₒ (Lset σ)) .fst) ((x ∈ 𝒟ₒ (Lset σ)) .snd)
    (fromEarlier x) (Lset-out (sucV σ) x x∈)
```

<!--en-->
For `sub₂`{.Agda}, an element of `𝒟ₒ (Lset σ)`{.Agda} lies in `Lset (sucV σ)`{.Agda} by `Lset-in`{.Agda} with the index `σ ∈ᵗ sucV σ`{.Agda}.
<!--zh-->
对 `sub₂`{.Agda}，`𝒟ₒ (Lset σ)`{.Agda} 的元素由以 `σ ∈ᵗ sucV σ`{.Agda} 为下标的 `Lset-in`{.Agda} 属于 `Lset (sucV σ)`{.Agda}。
<!--ja-->
`sub₂`{.Agda} では、`𝒟ₒ (Lset σ)`{.Agda} の要素は、添字 `σ ∈ᵗ sucV σ`{.Agda} による `Lset-in`{.Agda} で `Lset (sucV σ)`{.Agda} に属する。
<!--/-->

```agda
  sub₂ : (x : V♯) → x ∈ᵗ 𝒟ₒ (Lset σ) → x ∈ᵗ Lset (sucV σ)
  sub₂ x x∈ = Lset-in (sucV σ) σ x (self∈sucV σ) x∈
```

<!--en-->
**Lemma** (`isL-𝒟ₒ`{.Agda}) The set of definable subsets of a stage with an ordinal index is constructible, because it equals the next stage, which is constructible by `isL-Lset`{.Agda}.
<!--zh-->
**引理** (`isL-𝒟ₒ`{.Agda}) 以序数为索引的[层]{.term-ref #stage}的可定义子集所成的集合是可构造的，因为它等于下一[层]{.term-ref #stage}，而下一[层]{.term-ref #stage}由 `isL-Lset`{.Agda} 是可构造的。
<!--ja-->
**補題** (`isL-𝒟ₒ`{.Agda}) 順序数を添字とする段階の定義可能部分集合の集合は構成可能である。それは次の段階に等しく、次の段階は `isL-Lset`{.Agda} により構成可能だからである。
<!--/-->

```agda
opaque
  isL-𝒟ₒ : (σ : V♯) → IsOrd σ → ⟨ isL (𝒟ₒ (Lset σ)) ⟩
  isL-𝒟ₒ σ oσ = subst (λ w → ⟨ isL w ⟩) (Lset-suc σ)
    (isL-Lset (sucV σ) (suc-ord oσ))
```

<!--en-->
**Definition** (`𝒟ₒS`{.Agda}) This set, with its proof of constructibility, is an element of `S`{.Agda}.
<!--zh-->
**定义** (`𝒟ₒS`{.Agda}) 这个集合连同它可构造的证明是 `S`{.Agda} 的一个元素。
<!--ja-->
**定義** (`𝒟ₒS`{.Agda}) この集合とその構成可能性の証明の組は `S`{.Agda} の要素である。
<!--/-->

```agda
𝒟ₒS : (σ : V♯) → IsOrd σ → S
𝒟ₒS σ oσ = 𝒟ₒ (Lset σ) , isL-𝒟ₒ σ oσ
```

<!--en-->
## Finite sets of a stage

Finitely many elements of a stage form a set that is again definable over the stage, by a disjunction of equations with constants. We prove this for every finite number of elements, because the formula that defines a pair below is the two-element case of the same disjunction.
<!--zh-->
## [层]{.term-ref #stage}的有限集

一个[层]{.term-ref #stage}的有限多个元素组成的集合，仍可在该[层]{.term-ref #stage}上定义，所用的是带常元的等式的析取。我们对任意有限个元素证明这一点，因为下面定义配对的公式正是同一个析取的二元情形。
<!--ja-->
## 段階の有限集合

段階の有限個の要素がなす集合は、定数を含む等式の論理和によって、その段階の上で再び定義可能である。これを任意の有限個の要素について示す。後で対を定義する論理式が、同じ論理和の二要素の場合だからである。
<!--/-->

<!--en-->
**Definition** (`finSet`{.Agda}) For a family `h : Fin n → V♯`{.Agda}, the set `finSet n h`{.Agda} is indexed by the finite type `Fin n`{.Agda}, lifted to level `ℓ`{.Agda}, and sends an index `i`{.Agda} to `h i`{.Agda}.
<!--zh-->
**定义** (`finSet`{.Agda}) 对族 `h : Fin n → V♯`{.Agda}，集合 `finSet n h`{.Agda} 以提升到等级 `ℓ`{.Agda} 的有限类型 `Fin n`{.Agda} 为索引，把下标 `i`{.Agda} 送到 `h i`{.Agda}。
<!--ja-->
**定義** (`finSet`{.Agda}) 族 `h : Fin n → V♯`{.Agda} に対し、集合 `finSet n h`{.Agda} はレベル `ℓ`{.Agda} へ持ち上げた有限型 `Fin n`{.Agda} で添字づけられ、添字 `i`{.Agda} を `h i`{.Agda} に送る。
<!--/-->

```agda
finSet : (n : ℕ) → (Fin n → V♯) → V♯
finSet n h = sett (Lift {ℓ-zero} {ℓ} (Fin n)) (λ i → h (lower i))
```

<!--en-->
**Lemma** (`finSet-in`{.Agda}) An element that is, in the sense of the sheaf existential, equal to some `h i`{.Agda} belongs to `finSet n h`{.Agda}. Membership in a set given by an indexing is the sheaf existential of an index, so `map♯`{.Agda} only has to lift the index.
<!--zh-->
**引理** (`finSet-in`{.Agda}) 若一个元素在层化存在量化的意义下等于某个 `h i`{.Agda}，则它属于 `finSet n h`{.Agda}。属于一个由索引给出的集合，就是下标的层化存在量化，所以 `map♯`{.Agda} 只需提升下标。
<!--ja-->
**補題** (`finSet-in`{.Agda}) 層化存在量化の意味である `h i`{.Agda} に等しい要素は、`finSet n h`{.Agda} に属する。添字づけで与えられる集合への所属は添字の層化存在量化なので、`map♯`{.Agda} は添字を持ち上げるだけでよい。
<!--/-->

```agda
finSet-in : (n : ℕ) (h : Fin n → V♯) (y : V♯)
          → ∥ Σ[ i ∶ Fin n ] (h i ≡ y) ∥♯[ ℓ ] → y ∈ᵗ finSet n h
finSet-in n h y = map♯ (λ t → lift (t .fst) , t .snd)
```

<!--en-->
**Lemma** (`finSet-out`{.Agda}) Conversely, an element of `finSet n h`{.Agda} is, as a sheaf existential, equal to some `h i`{.Agda}. Here `map♯`{.Agda} lowers the index.
<!--zh-->
**引理** (`finSet-out`{.Agda}) 反过来，`finSet n h`{.Agda} 的元素以层化存在量化的方式等于某个 `h i`{.Agda}。这里 `map♯`{.Agda} 降低下标。
<!--ja-->
**補題** (`finSet-out`{.Agda}) 逆に、`finSet n h`{.Agda} の要素は、層化存在量化の意味である `h i`{.Agda} に等しい。ここでは `map♯`{.Agda} が添字を下げる。
<!--/-->

```agda
finSet-out : (n : ℕ) (h : Fin n → V♯) (y : V♯)
           → y ∈ᵗ finSet n h → ∥ Σ[ i ∶ Fin n ] (h i ≡ y) ∥♯[ ℓ ]
finSet-out n h y = map♯ (λ t → lower (t .fst) , t .snd)
```

<!--en-->
The module below fixes an ordinal `σ`{.Agda}. Over the stage `Lset σ`{.Agda} we show that `finSet n h`{.Agda} is constructible whenever every `h i`{.Agda} lies in the stage.
<!--zh-->
下面的模块固定一个序数 `σ`{.Agda}。我们在[层]{.term-ref #stage} `Lset σ`{.Agda} 上证明：只要每个 `h i`{.Agda} 都在该[层]{.term-ref #stage}中，`finSet n h`{.Agda} 就是可构造的。
<!--ja-->
次のモジュールは順序数 `σ`{.Agda} を固定する。段階 `Lset σ`{.Agda} の上で、すべての `h i`{.Agda} がその段階に属するなら `finSet n h`{.Agda} が構成可能であることを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module FinOf (σ : V♯) (oσ : IsOrd σ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`finDisj`{.Agda}) The module `DefC`{.Agda} provides the definability of the stage. For a family `g`{.Agda} of elements of the stage, the formula `finDisj n g`{.Agda} has one free variable and says that it equals one of the constants `g 0`{.Agda}, `g 1`{.Agda}, and so on. The empty disjunction is `⊥̇`{.Agda}.
<!--zh-->
**定义** (`finDisj`{.Agda}) 模块 `DefC`{.Agda} 提供该[层]{.term-ref #stage}的可定义性。对该[层]{.term-ref #stage}元素的族 `g`{.Agda}，公式 `finDisj n g`{.Agda} 有一个自由变元，说它等于常元 `g 0`{.Agda}、`g 1`{.Agda} 等之一。空析取是 `⊥̇`{.Agda}。
<!--ja-->
**定義** (`finDisj`{.Agda}) モジュール `DefC`{.Agda} は段階の定義可能性を与える。段階の要素の族 `g`{.Agda} に対し、論理式 `finDisj n g`{.Agda} は自由変数を一つもち、それが定数 `g 0`{.Agda}、`g 1`{.Agda} などのどれかに等しいことを述べる。空の論理和は `⊥̇`{.Agda} である。
<!--/-->

```agda
  module DefC = DefOf (Lset σ)

  finDisj : (n : ℕ) → (Fin n → ⟪ Lset σ ⟫) → Formula ⟪ Lset σ ⟫ 1
  finDisj 0    g = ⊥̇
  finDisj (suc n) g =
    (var zero ≐ con (g zero)) ∨̇ finDisj n (λ i → g (suc i))
```

<!--en-->
**Construction** (`Hitsₚ`{.Agda} `Hits`{.Agda})

- `Hitsₚ`{.Agda} The proposition `Hitsₚ n g y`{.Agda} is the sheaf existential of an index `i`{.Agda} such that the `i`{.Agda}-th constant of `g`{.Agda} equals `y`{.Agda}.
- `Hits`{.Agda} The type `Hits n g y`{.Agda} is its underlying type.
<!--zh-->
**构造** (`Hitsₚ`{.Agda} `Hits`{.Agda})

- `Hitsₚ`{.Agda} 命题 `Hitsₚ n g y`{.Agda} 是下标 `i`{.Agda} 的层化存在量化，其中 `g`{.Agda} 的第 `i`{.Agda} 个常元等于 `y`{.Agda}。
- `Hits`{.Agda} 类型 `Hits n g y`{.Agda} 是它的底层类型。
<!--ja-->
**構成** (`Hitsₚ`{.Agda} `Hits`{.Agda})

- `Hitsₚ`{.Agda} 命題 `Hitsₚ n g y`{.Agda} は、`g`{.Agda} の `i`{.Agda} 番目の定数が `y`{.Agda} に等しいような添字 `i`{.Agda} の層化存在量化である。
- `Hits`{.Agda} 型 `Hits n g y`{.Agda} はその基礎型である。
<!--/-->

```agda
  private
    Hitsₚ : (n : ℕ) (g : Fin n → ⟪ Lset σ ⟫) (y : V♯) → hProp (ℓ-suc ℓ)
    Hitsₚ n g y = ∥ Σ[ i ∶ Fin n ] (⟪ Lset σ ⟫↪ (g i) ≡ y) ∥♯ₚ[ ℓ ]

    Hits : (n : ℕ) (g : Fin n → ⟪ Lset σ ⟫) (y : V♯) → Type (ℓ-suc ℓ)
    Hits n g y = ⟨ Hitsₚ n g y ⟩
```

<!--en-->
**Lemma** (`sat→hits`{.Agda}) If an element of the stage satisfies `finDisj n g`{.Agda}, then it is hit by `g`{.Agda}.
<!--zh-->
**引理** (`sat→hits`{.Agda}) 若该[层]{.term-ref #stage}的某个元素满足 `finDisj n g`{.Agda}，则它被 `g`{.Agda} 命中。
<!--ja-->
**補題** (`sat→hits`{.Agda}) 段階の要素が `finDisj n g`{.Agda} を満たすなら、それは `g`{.Agda} に当たる。
<!--/-->

```agda
    sat→hits : (n : ℕ) (g : Fin n → ⟪ Lset σ ⟫) (m : ⟪ Lset σ ⟫)
             → ⟨ (DefC.ι m ∷ []) DefC.⊨ᵐ finDisj n g ⟩♯
             → Hits n g (⟪ Lset σ ⟫↪ m)
```

<!--en-->
**Proof** We recurse on `n`{.Agda}. For `n = 0`{.Agda} the formula is `⊥̇`{.Agda}, whose satisfaction is absurd. For `suc n`{.Agda}, satisfaction of the disjunction is a sheaf existential of two cases, and the goal is null, so `rec♯`{.Agda} treats each. The first disjunct is an equation with the first constant, so the index is `zero`{.Agda}. The second is satisfaction of the disjunction for the tail of `g`{.Agda}, to which the recursion applies, and the resulting index is shifted by `suc`{.Agda}.
<!--zh-->
**证明** 对 `n`{.Agda} 递归。当 `n = 0`{.Agda} 时公式是 `⊥̇`{.Agda}，它的满足是荒谬的。对 `suc n`{.Agda}，析取的满足是两种情形的层化存在量化，目标是零化命题，所以 `rec♯`{.Agda} 逐个处理。第一个析取项是与第一个常元的等式，所以下标是 `zero`{.Agda}。第二个是 `g`{.Agda} 的尾部的析取的满足，对它应用递归，所得下标再用 `suc`{.Agda} 平移。
<!--ja-->
**証明** `n`{.Agda} について再帰する。`n = 0`{.Agda} のとき論理式は `⊥̇`{.Agda} であり、その充足は矛盾である。`suc n`{.Agda} のとき、論理和の充足は二つの場合の層化存在量化であり、ゴールは零化命題なので、`rec♯`{.Agda} がそれぞれを扱う。第一の選言肢は最初の定数との等式なので、添字は `zero`{.Agda} である。第二の選言肢は `g`{.Agda} の残りに対する論理和の充足で、それに再帰を適用し、得られた添字を `suc`{.Agda} でずらす。
<!--/-->

```agda
    sat→hits 0    g m bot = ⊥*-rec bot
    sat→hits (suc n) g m = rec♯ (Hitsₚ (suc n) g (⟪ Lset σ ⟫↪ m)) (null∥∥♯ _)
      (⊎-rec (λ e → ∣ zero , sym e ∣♯)
             (λ sat → map♯ (λ t → suc (t .fst) , t .snd)
                         (sat→hits n (λ i → g (suc i)) m sat)))
```

<!--en-->
**Lemma** (`hits→sat`{.Agda}) Conversely, if an element of the stage is hit by `g`{.Agda}, then it satisfies `finDisj n g`{.Agda}.
<!--zh-->
**引理** (`hits→sat`{.Agda}) 反过来，若该[层]{.term-ref #stage}的某个元素被 `g`{.Agda} 命中，则它满足 `finDisj n g`{.Agda}。
<!--ja-->
**補題** (`hits→sat`{.Agda}) 逆に、段階の要素が `g`{.Agda} に当たるなら、それは `finDisj n g`{.Agda} を満たす。
<!--/-->

```agda
    hits→sat : (n : ℕ) (g : Fin n → ⟪ Lset σ ⟫) (m : ⟪ Lset σ ⟫)
             → Hits n g (⟪ Lset σ ⟫↪ m)
             → ⟨ (DefC.ι m ∷ []) DefC.⊨ᵐ finDisj n g ⟩♯
```

<!--en-->
**Proof** We recurse on `n`{.Agda} again. For `n = 0`{.Agda} there is no index, and the sheaf existential is eliminated into the null satisfaction proposition by an absurd pattern.
<!--zh-->
**证明** 再对 `n`{.Agda} 递归。当 `n = 0`{.Agda} 时没有下标，层化存在量化被荒谬模式消去到零化的满足命题中。
<!--ja-->
**証明** もう一度 `n`{.Agda} について再帰する。`n = 0`{.Agda} のときは添字がなく、層化存在量化は矛盾のパターンによって零化命題である充足の命題へ除去される。
<!--/-->

```agda
    hits→sat 0 g m =
      rec♯ (((DefC.ι m ∷ []) DefC.⊨ᵐ finDisj zero g) .fst)
           (((DefC.ι m ∷ []) DefC.⊨ᵐ finDisj zero g) .snd) (λ { (() , _) })
```

<!--en-->
For `suc n`{.Agda}, the hit is a sheaf existential of an index, and `rec♯`{.Agda} eliminates it into the null satisfaction proposition.
<!--zh-->
对 `suc n`{.Agda}，命中是下标的层化存在量化，`rec♯`{.Agda} 把它消去到零化的满足命题中。
<!--ja-->
`suc n`{.Agda} のとき、当たることは添字の層化存在量化であり、`rec♯`{.Agda} がそれを零化命題である充足の命題へ除去する。
<!--/-->

```agda
    hits→sat (suc n) g m =
      rec♯ (((DefC.ι m ∷ []) DefC.⊨ᵐ finDisj (suc n) g) .fst)
           (((DefC.ι m ∷ []) DefC.⊨ᵐ finDisj (suc n) g) .snd)
```

<!--en-->
If the index is `zero`{.Agda}, the first disjunct holds, by the equation. If the index is `suc i`{.Agda}, the element is hit by the tail of `g`{.Agda}, and the recursion gives the second disjunct.
<!--zh-->
若下标是 `zero`{.Agda}，由那条等式，第一个析取项成立。若下标是 `suc i`{.Agda}，则元素被 `g`{.Agda} 的尾部命中，递归给出第二个析取项。
<!--ja-->
添字が `zero`{.Agda} なら、等式により第一の選言肢が成り立つ。添字が `suc i`{.Agda} なら、要素は `g`{.Agda} の残りに当たり、再帰が第二の選言肢を与える。
<!--/-->

```agda
        (λ { (zero  , q) → ∣ inl (sym q) ∣♯
           ; (suc i , q) →
             ∣ inr (hits→sat n (λ j → g (suc j)) m ∣ i , q ∣♯) ∣♯ })
```

<!--en-->
**Lemma** (`defSet≡`{.Agda}) The subset of the stage defined by `finDisj n g`{.Agda} is the finite set of the elements named by `g`{.Agda}.
<!--zh-->
**引理** (`defSet≡`{.Agda}) 该[层]{.term-ref #stage}中由 `finDisj n g`{.Agda} 定义的子集，就是 `g`{.Agda} 所指名的元素组成的有限集。
<!--ja-->
**補題** (`defSet≡`{.Agda}) 段階の中で `finDisj n g`{.Agda} により定義される部分集合は、`g`{.Agda} が名指す要素のなす有限集合である。
<!--/-->

```agda
  defSet≡ : (n : ℕ) (g : Fin n → ⟪ Lset σ ⟫)
          → DefC.defSet (finDisj n g) ≡ finSet n (λ i → ⟪ Lset σ ⟫↪ (g i))
```

<!--en-->
**Proof** By `extensionality`{.Agda}, it suffices to prove the two inclusions `sub₁`{.Agda} and `sub₂`{.Agda}. We write `F`{.Agda} for the finite set and `D`{.Agda} for the defined subset.
<!--zh-->
**证明** 由 `extensionality`{.Agda}，只需证明两个包含关系 `sub₁`{.Agda} 与 `sub₂`{.Agda}。我们把有限集记作 `F`{.Agda}，把被定义的子集记作 `D`{.Agda}。
<!--ja-->
**証明** `extensionality`{.Agda} により、二つの包含 `sub₁`{.Agda} と `sub₂`{.Agda} を示せば十分である。有限集合を `F`{.Agda}、定義された部分集合を `D`{.Agda} と書く。
<!--/-->

```agda
  defSet≡ n g = extensionality _ _ sub₁ sub₂
    where
```

<!--en-->
The set `F`{.Agda} is the finite set named by `g`{.Agda}, and `D`{.Agda} is the subset of the stage defined by `finDisj n g`{.Agda}.
<!--zh-->
集合 `F`{.Agda} 是 `g`{.Agda} 所指名的有限集，集合 `D`{.Agda} 是该[层]{.term-ref #stage}中由 `finDisj n g`{.Agda} 定义的子集。
<!--ja-->
集合 `F`{.Agda} は `g`{.Agda} が名指す有限集合であり、集合 `D`{.Agda} は段階の中で `finDisj n g`{.Agda} により定義される部分集合である。
<!--/-->

```agda
    F : V♯
    F = finSet n (λ i → ⟪ Lset σ ⟫↪ (g i))
    D : V♯
    D = DefC.defSet (finDisj n g)
```

<!--en-->
An element of `D`{.Agda} is an element of the stage that satisfies the formula, by `sett-out`{.Agda}, and `DefC.sat→`{.Agda} turns the small satisfaction into satisfaction in the structure. Then `sat→hits`{.Agda} shows that it is hit by `g`{.Agda}, and `finSet-in`{.Agda} puts it in `F`{.Agda}.
<!--zh-->
`D`{.Agda} 的元素由 `sett-out`{.Agda} 是该[层]{.term-ref #stage}中满足公式的元素，`DefC.sat→`{.Agda} 把小的满足关系变成结构内的满足关系。然后 `sat→hits`{.Agda} 表明它被 `g`{.Agda} 命中，`finSet-in`{.Agda} 把它放进 `F`{.Agda}。
<!--ja-->
`D`{.Agda} の要素は、`sett-out`{.Agda} により、論理式を満たす段階の要素であり、`DefC.sat→`{.Agda} が小さな充足を構造内の充足に変える。すると `sat→hits`{.Agda} がそれが `g`{.Agda} に当たることを示し、`finSet-in`{.Agda} がそれを `F`{.Agda} に入れる。
<!--/-->

```agda
    sub₁ : (y : V♯) → y ∈ᵗ D → y ∈ᵗ F
    sub₁ y = sett-out ((y ∈ F) .fst) ((y ∈ F) .snd) λ t q →
      subst (_∈ᵗ F) q
        (finSet-in n (λ i → ⟪ Lset σ ⟫↪ (g i)) (⟪ Lset σ ⟫↪ (t .fst))
          (sat→hits n g (t .fst) (DefC.sat→ (finDisj n g) (t .fst) (t .snd))))
```

<!--en-->
Each element named by `g`{.Agda} belongs to `D`{.Agda}. It is hit by `g`{.Agda} at its own index, so it satisfies the formula by `hits→sat`{.Agda}, and `DefC.sat←`{.Agda} converts this into the small satisfaction that membership in `D`{.Agda} asks for.
<!--zh-->
`g`{.Agda} 所指名的每个元素都属于 `D`{.Agda}。它被 `g`{.Agda} 在自己的下标处命中，所以由 `hits→sat`{.Agda} 它满足公式，而 `DefC.sat←`{.Agda} 把这个满足关系变成属于 `D`{.Agda} 所需的小满足关系。
<!--ja-->
`g`{.Agda} が名指す各要素は `D`{.Agda} に属する。それは自分自身の添字で `g`{.Agda} に当たるので、`hits→sat`{.Agda} により論理式を満たし、`DefC.sat←`{.Agda} がそれを `D`{.Agda} への所属が求める小さな充足に変える。
<!--/-->

```agda
    memD : (i : Fin n) → ⟪ Lset σ ⟫↪ (g i) ∈ᵗ D
    memD i = ∣ (g i , s) , refl ∣♯
      where
      s : ⟨ DefC.smallSat (finDisj n g) (g i) ⟩
      s = DefC.sat← (finDisj n g) (g i) (hits→sat n g (g i) ∣ i , refl ∣♯)
```

<!--en-->
An element of `F`{.Agda} is, by `finSet-out`{.Agda}, equal to some element named by `g`{.Agda}, as a sheaf existential. The goal is null, so `rec♯`{.Agda} lets us pick that element, and the previous fact gives its membership in `D`{.Agda}.
<!--zh-->
由 `finSet-out`{.Agda}，`F`{.Agda} 的元素以层化存在量化的方式等于 `g`{.Agda} 所指名的某个元素。目标是零化命题，所以 `rec♯`{.Agda} 让我们取出该元素，而上一个事实给出它属于 `D`{.Agda}。
<!--ja-->
`finSet-out`{.Agda} により、`F`{.Agda} の要素は層化存在量化の意味で `g`{.Agda} が名指すある要素に等しい。ゴールは零化命題なので、`rec♯`{.Agda} によりその要素を取り出せ、直前の事実がそれの `D`{.Agda} への所属を与える。
<!--/-->

```agda
    sub₂ : (y : V♯) → y ∈ᵗ F → y ∈ᵗ D
    sub₂ y y∈F = rec♯ ((y ∈ D) .fst) ((y ∈ D) .snd)
      (λ t → subst (_∈ᵗ D) (t .snd) (memD (t .fst)))
      (finSet-out n (λ i → ⟪ Lset σ ⟫↪ (g i)) y y∈F)
```

<!--en-->
**Lemma** (`finSet∈𝒟ₒ`{.Agda}) The finite set of elements named by `g`{.Agda} belongs to the definable subsets of the stage, through the formula `finDisj n g`{.Agda}.
<!--zh-->
**引理** (`finSet∈𝒟ₒ`{.Agda}) `g`{.Agda} 所指名的元素组成的有限集，经由公式 `finDisj n g`{.Agda} 属于该[层]{.term-ref #stage}的可定义子集。
<!--ja-->
**補題** (`finSet∈𝒟ₒ`{.Agda}) `g`{.Agda} が名指す要素のなす有限集合は、論理式 `finDisj n g`{.Agda} を通して、段階の定義可能部分集合に属する。
<!--/-->

```agda
  finSet∈𝒟ₒ : (n : ℕ) (g : Fin n → ⟪ Lset σ ⟫)
            → finSet n (λ i → ⟪ Lset σ ⟫↪ (g i)) ∈ᵗ 𝒟ₒ (Lset σ)
  finSet∈𝒟ₒ n g = 𝒟ₒ-intro (Lset σ) _ ∣ finDisj n g , defSet≡ n g ∣♯
```

<!--en-->
**Theorem** (`finSetL`{.Agda}) If every `h i`{.Agda} lies in `Lset σ`{.Agda}, then `finSet n h`{.Agda} is constructible.
<!--zh-->
**定理** (`finSetL`{.Agda}) 若每个 `h i`{.Agda} 都在 `Lset σ`{.Agda} 中，则 `finSet n h`{.Agda} 是可构造的。
<!--ja-->
**定理** (`finSetL`{.Agda}) すべての `h i`{.Agda} が `Lset σ`{.Agda} に属するなら、`finSet n h`{.Agda} は構成可能である。
<!--/-->

```agda
  finSetL : (n : ℕ) (h : Fin n → V♯) → ((i : Fin n) → h i ∈ᵗ Lset σ)
          → ⟨ isL (finSet n h) ⟩
```

<!--en-->
**Proof** By `defSet→isL`{.Agda}, it suffices to define `finSet n h`{.Agda} by a formula. The formula is `finDisj n g`{.Agda} for suitable constants `g`{.Agda}, and `defSet≡`{.Agda} identifies its defined subset with the finite set of the elements named by `g`{.Agda}, which equals `finSet n h`{.Agda} because `g i`{.Agda} names `h i`{.Agda}.
<!--zh-->
**证明** 由 `defSet→isL`{.Agda}，只需用公式定义 `finSet n h`{.Agda}。公式是以适当的常元 `g`{.Agda} 写成的 `finDisj n g`{.Agda}，`defSet≡`{.Agda} 把它定义的子集等同于 `g`{.Agda} 所指名的元素组成的有限集，而这个有限集等于 `finSet n h`{.Agda}，因为 `g i`{.Agda} 指名 `h i`{.Agda}。
<!--ja-->
**証明** `defSet→isL`{.Agda} により、`finSet n h`{.Agda} を論理式で定義すれば十分である。論理式は適切な定数 `g`{.Agda} による `finDisj n g`{.Agda} であり、`defSet≡`{.Agda} がそれが定義する部分集合を `g`{.Agda} が名指す要素の有限集合と同一視する。`g i`{.Agda} が `h i`{.Agda} を名指すので、この有限集合は `finSet n h`{.Agda} に等しい。
<!--/-->

```agda
  finSetL n h hσ = defSet→isL σ oσ (finSet n h)
    ∣ finDisj n g , (defSet≡ n g ∙ cong (finSet n) (funExt qg)) ∣♯
    where
```

<!--en-->
The constants are chosen from the presentation of the stage: each `h i`{.Agda} lies in `Lset σ`{.Agda}, so `∈-asFiber`{.Agda} gives an index `g i`{.Agda} and a path `qg i`{.Agda} from the named element to `h i`{.Agda}.
<!--zh-->
常元取自该[层]{.term-ref #stage}的呈现：每个 `h i`{.Agda} 都在 `Lset σ`{.Agda} 中，所以 `∈-asFiber`{.Agda} 给出下标 `g i`{.Agda} 以及从被指名元素到 `h i`{.Agda} 的路径 `qg i`{.Agda}。
<!--ja-->
定数は段階の提示から選ぶ。各 `h i`{.Agda} は `Lset σ`{.Agda} に属するので、`∈-asFiber`{.Agda} が添字 `g i`{.Agda} と、名指された要素から `h i`{.Agda} へのパス `qg i`{.Agda} を与える。
<!--/-->

```agda
    g : Fin n → ⟪ Lset σ ⟫
    g i = ∈-asFiber (hσ i) .fst
    qg : (i : Fin n) → ⟪ Lset σ ⟫↪ (g i) ≡ h i
    qg i = ∈-asFiber (hσ i) .snd
```

</div>
</details>

<!--en-->
## A common stage for two constructible sets

The arguments for pairs and unions start by placing the given sets in one stage. Each constructible set lies in some stage, but only in the sense of a sheaf existential, so the common stage is obtained in the same sense.

**Lemma** (`isL-directed`{.Agda}) For constructible sets `x`{.Agda} and `y`{.Agda}, there is, as a sheaf existential, an ordinal `σ`{.Agda} such that both lie in `Lset σ`{.Agda}.
<!--zh-->
## 两个可构造集合的公共[层]{.term-ref #stage}

配对与并集的论证都从把给定的集合放进同一[层]{.term-ref #stage}开始。每个可构造集合都落在某一[层]{.term-ref #stage}中，但这只在层化存在量化的意义下成立，所以公共[层]{.term-ref #stage}也在同样的意义下得到。

**引理** (`isL-directed`{.Agda}) 对可构造集合 `x`{.Agda} 与 `y`{.Agda}，以层化存在量化的方式存在序数 `σ`{.Agda}，使二者都在 `Lset σ`{.Agda} 中。
<!--ja-->
## 二つの構成可能集合の共通の段階

対と和集合の議論は、与えられた集合を一つの段階に置くことから始まる。各構成可能集合はある段階に属するが、それは層化存在量化の意味でしかないので、共通の段階も同じ意味で得られる。

**補題** (`isL-directed`{.Agda}) 構成可能集合 `x`{.Agda} と `y`{.Agda} について、層化存在量化の意味で、両方が `Lset σ`{.Agda} に属する順序数 `σ`{.Agda} が存在する。
<!--/-->

```agda
isL-directed : (x y : V♯) → ⟨ isL x ⟩ → ⟨ isL y ⟩
             → ∥ Σ[ σ ∶ V♯ ] (IsOrd σ × ((x ∈ᵗ Lset σ) × (y ∈ᵗ Lset σ))) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The goal is a sheaf existential, hence null. So `rec♯`{.Agda} eliminates the two constructibility proofs one after the other, and we may use a stage for `x`{.Agda} and a stage for `y`{.Agda}, in the function `go`{.Agda}.
<!--zh-->
**证明** 目标是层化存在量化，因而是零化命题。所以 `rec♯`{.Agda} 依次消去两个可构造性的证明，我们便可以使用 `x`{.Agda} 的一个[层]{.term-ref #stage}和 `y`{.Agda} 的一个[层]{.term-ref #stage}，这就是函数 `go`{.Agda}。
<!--ja-->
**証明** ゴールは層化存在量化なので零化命題である。したがって `rec♯`{.Agda} が二つの構成可能性の証明を順に除去し、`x`{.Agda} の段階と `y`{.Agda} の段階を使える。これが関数 `go`{.Agda} である。
<!--/-->

```agda
isL-directed x y px py =
  rec♯ ∥ Bound ∥♯ₚ[ ℓ ] (null∥∥♯ _)
    (λ p → rec♯ ∥ Bound ∥♯ₚ[ ℓ ] (null∥∥♯ _) (go p) py) px
  where
```

<!--en-->
The type `Bound`{.Agda} collects the common stages. The function `go`{.Agda} receives a stage with an ordinal index containing `x`{.Agda}, and another containing `y`{.Agda}.
<!--zh-->
类型 `Bound`{.Agda} 收集公共的[层]{.term-ref #stage}。函数 `go`{.Agda} 接收含有 `x`{.Agda} 的一个以序数为索引的[层]{.term-ref #stage}，以及含有 `y`{.Agda} 的另一个。
<!--ja-->
型 `Bound`{.Agda} は共通の段階を集める。関数 `go`{.Agda} は、`x`{.Agda} を含む順序数添字の段階と、`y`{.Agda} を含むもう一つの段階を受け取る。
<!--/-->

```agda
  Bound : Type (ℓ-suc ℓ)
  Bound = Σ[ σ ∶ V♯ ] (IsOrd σ × ((x ∈ᵗ Lset σ) × (y ∈ᵗ Lset σ)))
  go : Σ[ α ∶ V♯ ] (IsOrd α × (x ∈ᵗ Lset α))
     → Σ[ β ∶ V♯ ] (IsOrd β × (y ∈ᵗ Lset β)) → ∥ Bound ∥♯[ ℓ ]
```

<!--en-->
The lemma `bound2`{.Agda} gives an ordinal `bnd`{.Agda} above both indices. Since the stages increase along membership, `Lset-mono`{.Agda} moves `x`{.Agda} and `y`{.Agda} into the stage at `bnd`{.Agda}.
<!--zh-->
引理 `bound2`{.Agda} 给出高于两个索引的序数 `bnd`{.Agda}。由于各[层]{.term-ref #stage}沿成员关系递增，`Lset-mono`{.Agda} 把 `x`{.Agda} 与 `y`{.Agda} 移进 `bnd`{.Agda} 处的[层]{.term-ref #stage}。
<!--ja-->
補題 `bound2`{.Agda} が二つの添字より上にある順序数 `bnd`{.Agda} を与える。段階は帰属関係に沿って増大するので、`Lset-mono`{.Agda} が `x`{.Agda} と `y`{.Agda} を `bnd`{.Agda} における段階へ移す。
<!--/-->

```agda
  go (α , (oα , x∈Lα)) (β , (oβ , y∈Lβ)) =
    ∣ bnd .fst , (bnd .snd .fst , ( Lset-mono (bnd .snd .snd .fst) x∈Lα
                                  , Lset-mono (bnd .snd .snd .snd) y∈Lβ )) ∣♯
    where bnd = bound2 α β oα oβ
```

<!--en-->
## Extensionality and foundation

Two axioms pass from the hierarchy to the constructible universe. Constructible sets with the same constructible elements are equal, and membership among constructible sets is well-founded.

**Theorem** (`extensionalL`{.Agda}) Two elements of `S`{.Agda} that have the same elements of `S`{.Agda} are equal.
<!--zh-->
## 外延性与基础公理

有两条公理从累积层级传到可构造宇宙。具有相同可构造元素的可构造集合相等，并且可构造集合之间的成员关系是良基的。

**定理** (`extensionalL`{.Agda}) `S`{.Agda} 中具有相同 `S`{.Agda} 元素的两个元素相等。
<!--ja-->
## 外延性と基礎の公理

二つの公理が累積階層から構成可能宇宙へ受け継がれる。同じ構成可能な要素をもつ構成可能集合は等しく、構成可能集合の間の帰属関係は整礎である。

**定理** (`extensionalL`{.Agda}) `S`{.Agda} の二つの要素が `S`{.Agda} の同じ要素をもつなら、それらは等しい。
<!--/-->

```agda
extensionalL : Extensionality
```

<!--en-->
**Proof** Equality in the restricted structure follows from equality of the underlying sets, by `↾-reflects`{.Agda}. For the underlying sets, `extensionalV`{.Agda} asks that the membership truth values agree for every set `v`{.Agda} of the hierarchy, not only for constructible ones. This is `vwise`{.Agda}.
<!--zh-->
**证明** 限制结构中的相等由[底层]{.gloss}集合的相等得出，这是 `↾-reflects`{.Agda}。对[底层]{.gloss}集合，`extensionalV`{.Agda} 要求对累积层级的每个集合 `v`{.Agda}，而不只是可构造的集合，成员关系的真值都一致。这就是 `vwise`{.Agda}。
<!--ja-->
**証明** 制限された構造での等しさは、基礎にある集合の等しさから従う (`↾-reflects`{.Agda})。基礎にある集合について、`extensionalV`{.Agda} は、構成可能なものだけでなく、累積階層のすべての集合 `v`{.Agda} について帰属の真理値が一致することを求める。これが `vwise`{.Agda} である。
<!--/-->

```agda
extensionalL {a} {b} h =
  ↾-reflects {𝒮 = 𝒮ᵥ} {M = isL} (extensionalV {a = a .fst} {b = b .fst} vwise)
  where
```

<!--en-->
For null truth values, logical equivalence is enough, by `hProp♯≡`{.Agda}, so `vwise`{.Agda} is given by the two implications `fwd`{.Agda} and `bwd`{.Agda}.
<!--zh-->
对零化命题的真值，逻辑等价就够了，这是 `hProp♯≡`{.Agda}，所以 `vwise`{.Agda} 由两个蕴涵 `fwd`{.Agda} 与 `bwd`{.Agda} 给出。
<!--ja-->
零化命題の真理値については、`hProp♯≡`{.Agda} により論理的同値で足りるので、`vwise`{.Agda} は二つの含意 `fwd`{.Agda} と `bwd`{.Agda} で与えられる。
<!--/-->

```agda
  vwise : (v : V♯) → (v ∈ a .fst) ≡ (v ∈ b .fst)
  vwise v = hProp♯≡ fwd bwd
    where
```

<!--en-->
If `v`{.Agda} belongs to `a`{.Agda}, then `v`{.Agda} is itself constructible, because the constructible universe is transitive, by `isL-trans`{.Agda}. So the hypothesis applies to `v`{.Agda}, and its equality of truth values transports the membership. The other direction is symmetric.
<!--zh-->
若 `v`{.Agda} 属于 `a`{.Agda}，则 `v`{.Agda} 本身是可构造的，因为可构造宇宙是传递的，这是 `isL-trans`{.Agda}。于是假设可作用于 `v`{.Agda}，它给出的真值相等传输了成员关系。另一个方向是对称的。
<!--ja-->
`v`{.Agda} が `a`{.Agda} に属するなら、構成可能宇宙は推移的なので、`v`{.Agda} 自身も構成可能である (`isL-trans`{.Agda})。したがって仮定を `v`{.Agda} に適用でき、それが与える真理値の等式が帰属を輸送する。もう一方の向きは対称的である。
<!--/-->

```agda
    fwd : ⟨ v ∈ a .fst ⟩♯ → ⟨ v ∈ b .fst ⟩♯
    fwd v∈a = subst ⟨_⟩♯ (h (v , isL-trans v∈a (a .snd))) v∈a
    bwd : ⟨ v ∈ b .fst ⟩♯ → ⟨ v ∈ a .fst ⟩♯
    bwd v∈b = subst ⟨_⟩♯ (sym (h (v , isL-trans v∈b (b .snd)))) v∈b
```

<!--en-->
Foundation for the constructible universe is stated with the sheafified well-foundedness of the accessibility chapter. The module `WL`{.Agda} applies it to the membership of `𝒮ʟ`{.Agda}. An element is accessible when all elements below it are, with evidence that can be glued along irrefutable propositions.
<!--zh-->
可构造宇宙的基础公理，用层化可及性一章的层化良基性来陈述。模块 `WL`{.Agda} 把它用于 `𝒮ʟ`{.Agda} 的成员关系。一个元素是可及的，当且仅当它之下的所有元素都可及，且这种证据可以沿不可反驳命题粘合。
<!--ja-->
構成可能宇宙の基礎の公理は、到達可能性の章の層化された整礎性で述べられる。モジュール `WL`{.Agda} はそれを `𝒮ʟ`{.Agda} の帰属関係に適用する。元が到達可能であるとは、それより下のすべての元が到達可能なことであり、その証拠は反論不能な命題に沿って貼り合わせられる。
<!--/-->

```agda
private module WL = Sheafified LT._∈ᵗ_ ℓ
```

<!--en-->
**Theorem** (`foundationL`{.Agda}) Every element of `𝒮ʟ`{.Agda} is accessible for its membership.
<!--zh-->
**定理** (`foundationL`{.Agda}) `𝒮ʟ`{.Agda} 的每个元素对其成员关系都是可及的。
<!--ja-->
**定理** (`foundationL`{.Agda}) `𝒮ʟ`{.Agda} のすべての要素は、その帰属関係について到達可能である。
<!--/-->

```agda
foundationL : Foundation
```

<!--en-->
**Proof** A constructible set is a set `v`{.Agda} of the hierarchy with a proof `p`{.Agda}, so we induct along membership of the hierarchy on `v`{.Agda}, proving accessibility for every proof of constructibility.
<!--zh-->
**证明** 可构造集合是累积层级的集合 `v`{.Agda} 连同证明 `p`{.Agda}，所以我们对 `v`{.Agda} 沿累积层级的成员关系归纳，对每个可构造性的证明证明其可及性。
<!--ja-->
**証明** 構成可能集合は累積階層の集合 `v`{.Agda} とその証明 `p`{.Agda} の組なので、`v`{.Agda} について累積階層の帰属関係に沿って帰納し、構成可能性のすべての証明に対して到達可能性を示す。
<!--/-->

```agda
foundationL (v , p) = ∈-induction Z nullZ step v p
  where
```

<!--en-->
The predicate `Z`{.Agda} says that accessibility holds for every proof `q`{.Agda} that `u`{.Agda} is constructible. It is a proposition because accessibility is, by `WL.isPropAcc♯`{.Agda}, and it is null because accessibility is null, by `WL.nullAcc♯`{.Agda}.
<!--zh-->
谓词 `Z`{.Agda} 说：对 `u`{.Agda} 可构造的每个证明 `q`{.Agda}，可及性都成立。它是命题，因为可及性是命题，即 `WL.isPropAcc♯`{.Agda}；它是零化的，因为可及性是零化的，即 `WL.nullAcc♯`{.Agda}。
<!--ja-->
述語 `Z`{.Agda} は、`u`{.Agda} が構成可能であることのどの証明 `q`{.Agda} についても到達可能性が成り立つことを述べる。到達可能性は命題なので (`WL.isPropAcc♯`{.Agda})、これは命題であり、到達可能性は零化的なので (`WL.nullAcc♯`{.Agda})、これは零化的である。
<!--/-->

```agda
  Z : V♯ → hProp (ℓ-suc ℓ)
  Z u = ((q : ⟨ isL u ⟩) → WL.Acc♯ (u , q)) , isPropΠ λ _ → WL.isPropAcc♯
  nullZ : (u : V♯) → isNull ℓ (Z u)
  nullZ u P d f q = WL.nullAcc♯ (u , q) P d λ p → f p q
```

<!--en-->
In the inductive step, an element below `u`{.Agda} in the constructible universe is a set `y`{.Agda} of the hierarchy below `u`{.Agda}, with its own proof of constructibility. The induction hypothesis at `y`{.Agda} gives its accessibility, and `WL.acc`{.Agda} assembles the accessibility of `u`{.Agda}.
<!--zh-->
在归纳步中，可构造宇宙里位于 `u`{.Agda} 之下的元素是累积层级中位于 `u`{.Agda} 之下的集合 `y`{.Agda}，连同它自己的可构造性证明。`y`{.Agda} 处的归纳假设给出它的可及性，`WL.acc`{.Agda} 再组装出 `u`{.Agda} 的可及性。
<!--ja-->
帰納ステップでは、構成可能宇宙で `u`{.Agda} より下にある要素は、`u`{.Agda} より下にある累積階層の集合 `y`{.Agda} と、その構成可能性の証明の組である。`y`{.Agda} での帰納仮定がその到達可能性を与え、`WL.acc`{.Agda} が `u`{.Agda} の到達可能性を組み立てる。
<!--/-->

```agda
  step : (u : V♯) → ((y : V♯) → y ∈ᵗ u → ⟨ Z y ⟩) → ⟨ Z u ⟩
  step u IH q = WL.acc (λ yr y∈ → IH (yr .fst) y∈ (yr .snd))
```

<!--en-->
## From an existing set to a unique one

The existence axioms are stated as unique existence, `isContr (SetOf Q)`{.Agda}. For the constructible universe, a set realizing a class is found only as a sheaf existential: the stage that contains the given sets is known only as a sheaf existential. The lemmas below turn such an existence into unique existence. Extensionality gives uniqueness, and the type `SetOf Q`{.Agda} is null, so a sheaf existential of a realizer yields a realizer.

**Lemma** (`uniqueL`{.Agda}) If a class `Q`{.Agda} has a realizer, then the realizer is unique. This is `setOf-unique`{.Agda} applied to `extensionalL`{.Agda}.
<!--zh-->
## 从存在的集合到唯一的集合

存在性公理以唯一存在的形式陈述，即 `isContr (SetOf Q)`{.Agda}。在可构造宇宙中，实现某个类的集合只能以层化存在量化的形式找到：含有给定集合的[层]{.term-ref #stage}只以层化存在量化的形式已知。下面的引理把这样的存在变成唯一存在。外延性给出唯一性，而类型 `SetOf Q`{.Agda} 是零化的，所以实现者的层化存在量化就给出一个实现者。

**引理** (`uniqueL`{.Agda}) 若类 `Q`{.Agda} 有一个实现者，则该实现者唯一。这是 `setOf-unique`{.Agda} 作用于 `extensionalL`{.Agda}。
<!--ja-->
## 存在する集合から一意な集合へ

存在公理は一意存在、すなわち `isContr (SetOf Q)`{.Agda} の形で述べられる。構成可能宇宙では、クラスを実現する集合は層化存在量化としてしか見つからない。与えられた集合を含む段階が層化存在量化としてしか分かっていないからである。以下の補題は、このような存在を一意存在に変える。外延性が一意性を与え、型 `SetOf Q`{.Agda} は零化的なので、実現者の層化存在量化から実現者が得られる。

**補題** (`uniqueL`{.Agda}) クラス `Q`{.Agda} に実現者があるなら、それは一意である。これは `setOf-unique`{.Agda} を `extensionalL`{.Agda} に適用したものである。
<!--/-->

```agda
uniqueL : (Q : S → hProp♯ ℓ (ℓ-suc ℓ)) → SetOf Q → isContr (SetOf Q)
uniqueL = setOf-unique extensionalL
```

<!--en-->
**Lemma** (`isPropSetOf`{.Agda}) The type `SetOf Q`{.Agda} is a proposition. Given two realizers, `uniqueL`{.Agda} at the first shows that the second equals it.
<!--zh-->
**引理** (`isPropSetOf`{.Agda}) 类型 `SetOf Q`{.Agda} 是命题。给定两个实现者，`uniqueL`{.Agda} 在第一个处表明第二个等于它。
<!--ja-->
**補題** (`isPropSetOf`{.Agda}) 型 `SetOf Q`{.Agda} は命題である。二つの実現者が与えられたとき、第一のものでの `uniqueL`{.Agda} が第二のものがそれに等しいことを示す。
<!--/-->

```agda
private
  isPropSetOf : (Q : S → hProp♯ ℓ (ℓ-suc ℓ)) → isProp (SetOf Q)
  isPropSetOf Q u v = uniqueL Q u .snd v
```

<!--en-->
**Lemma** (`nullSetOf`{.Agda}) The proposition `SetOf Q`{.Agda} is null.
<!--zh-->
**引理** (`nullSetOf`{.Agda}) 命题 `SetOf Q`{.Agda} 是零化命题。
<!--ja-->
**補題** (`nullSetOf`{.Agda}) 命題 `SetOf Q`{.Agda} は零化命題である。
<!--/-->

```agda
  nullSetOf : (Q : S → hProp♯ ℓ (ℓ-suc ℓ)) → isNull ℓ (SetOf Q , isPropSetOf Q)
```

<!--en-->
**Proof** Let `f`{.Agda} be a family of realizers over an irrefutable proposition `P`{.Agda}. We glue the underlying sets of the realizers in the hierarchy, and then check that the glued set is constructible and realizes `Q`{.Agda}.
<!--zh-->
**证明** 设 `f`{.Agda} 是不可反驳命题 `P`{.Agda} 上的实现者族。我们在累积层级中粘合这些实现者的[底层]{.gloss}集合，然后验证粘合所得的集合是可构造的，并且实现 `Q`{.Agda}。
<!--ja-->
**証明** `f`{.Agda} を反論不能な命題 `P`{.Agda} 上の実現者の族とする。累積階層の中で実現者の基礎にある集合を貼り合わせ、貼り合わせた集合が構成可能で `Q`{.Agda} を実現することを確かめる。
<!--/-->

```agda
  nullSetOf Q P d f = (v , q) , spec
    where
```

<!--en-->
The function `g`{.Agda} picks the underlying set of the realizer at each point of `P`{.Agda}. The hierarchy is a sheaf, so `glueSheaf`{.Agda} glues `g`{.Agda} into a set `v`{.Agda}.
<!--zh-->
函数 `g`{.Agda} 在 `P`{.Agda} 的每一点取出该点处实现者的[底层]{.gloss}集合。累积层级是[层]{.term-ref #sheaf}，所以 `glueSheaf`{.Agda} 把 `g`{.Agda} 粘合为集合 `v`{.Agda}。
<!--ja-->
関数 `g`{.Agda} は `P`{.Agda} の各点で実現者の基礎にある集合を取り出す。累積階層は層なので、`glueSheaf`{.Agda} が `g`{.Agda} を集合 `v`{.Agda} に貼り合わせる。
<!--/-->

```agda
    g : ⟨ P ⟩ → V♯
    g p = f p .fst .fst
    v : V♯
    v = glueSheaf isSheafV♯ P d g
```

<!--en-->
At each point `p`{.Agda}, the glued set equals `g p`{.Agda}, by `glueSheaf-β`{.Agda}. Constructibility is a null proposition, by `nullIsL`{.Agda}, and holds at each point of `P`{.Agda} because `g p`{.Agda} is constructible, so `v`{.Agda} is constructible.
<!--zh-->
在每一点 `p`{.Agda} 处，粘合所得的集合等于 `g p`{.Agda}，这是 `glueSheaf-β`{.Agda}。可构造性是零化命题，即 `nullIsL`{.Agda}，并且在 `P`{.Agda} 的每一点成立，因为 `g p`{.Agda} 是可构造的，所以 `v`{.Agda} 是可构造的。
<!--ja-->
各点 `p`{.Agda} で、貼り合わせた集合は `g p`{.Agda} に等しい (`glueSheaf-β`{.Agda})。構成可能性は零化命題であり (`nullIsL`{.Agda})、`P`{.Agda} の各点で `g p`{.Agda} が構成可能なので成り立ち、したがって `v`{.Agda} は構成可能である。
<!--/-->

```agda
    vp : (p : ⟨ P ⟩) → v ≡ g p
    vp = glueSheaf-β isSheafV♯ P d g
    q : ⟨ isL v ⟩
    q = nullIsL v P d λ p → subst (λ w → ⟨ isL w ⟩) (sym (vp p)) (f p .fst .snd)
```

<!--en-->
To see that `v`{.Agda} realizes `Q`{.Agda}, we compare the truth values of `x ∈ v`{.Agda} and `Q x`{.Agda}. Both are null, so by `sepHProp♯`{.Agda} it suffices to compare them at each point of `P`{.Agda}, where `v`{.Agda} is `g p`{.Agda} and the realizer at `p`{.Agda} provides the equation.
<!--zh-->
要看出 `v`{.Agda} 实现 `Q`{.Agda}，我们比较 `x ∈ v`{.Agda} 与 `Q x`{.Agda} 的真值。二者都是零化的，所以由 `sepHProp♯`{.Agda}，只需在 `P`{.Agda} 的每一点比较它们，在那里 `v`{.Agda} 就是 `g p`{.Agda}，而 `p`{.Agda} 处的实现者提供了这个等式。
<!--ja-->
`v`{.Agda} が `Q`{.Agda} を実現することを見るには、`x ∈ v`{.Agda} と `Q x`{.Agda} の真理値を比べる。どちらも零化的なので、`sepHProp♯`{.Agda} により `P`{.Agda} の各点で比べれば十分であり、そこでは `v`{.Agda} は `g p`{.Agda} で、`p`{.Agda} での実現者が等式を与える。
<!--/-->

```agda
    spec : (x : S) → (x .fst ∈ v) ≡ Q x
    spec x = sepHProp♯ P d (x .fst ∈ v) (Q x) λ p →
      cong (λ w → x .fst ∈ w) (vp p) ∙ f p .snd x
```

<!--en-->
**Lemma** (`mere→uniqueL`{.Agda}) If a realizer of `Q`{.Agda} exists as a sheaf existential, then `SetOf Q`{.Agda} is contractible. The sheaf existential is eliminated into the null proposition `SetOf Q`{.Agda}, and `uniqueL`{.Agda} applies to the realizer obtained.
<!--zh-->
**引理** (`mere→uniqueL`{.Agda}) 若 `Q`{.Agda} 的实现者以层化存在量化的形式存在，则 `SetOf Q`{.Agda} 可缩。层化存在量化被消去到零化命题 `SetOf Q`{.Agda} 中，而 `uniqueL`{.Agda} 作用于所得的实现者。
<!--ja-->
**補題** (`mere→uniqueL`{.Agda}) `Q`{.Agda} の実現者が層化存在量化として存在するなら、`SetOf Q`{.Agda} は可縮である。層化存在量化は零化命題 `SetOf Q`{.Agda} へ除去され、得られた実現者に `uniqueL`{.Agda} が適用される。
<!--/-->

```agda
mere→uniqueL : (Q : S → hProp♯ ℓ (ℓ-suc ℓ)) → ∥ SetOf Q ∥♯[ ℓ ] → isContr (SetOf Q)
mere→uniqueL Q t = uniqueL Q (rec♯ (SetOf Q , isPropSetOf Q) (nullSetOf Q) (λ s → s) t)
```

<!--en-->
**Lemma** (`realizeL`{.Agda}) A set `b`{.Agda} whose elements are exactly the `x`{.Agda} satisfying `Q x`{.Agda}, given by the two implications, makes `SetOf Q`{.Agda} contractible. The two implications give the equality of truth values by `hProp♯≡`{.Agda}.
<!--zh-->
**引理** (`realizeL`{.Agda}) 若集合 `b`{.Agda} 的元素恰是满足 `Q x`{.Agda} 的那些 `x`{.Agda}，并由两个蕴涵给出，则 `SetOf Q`{.Agda} 可缩。两个蕴涵由 `hProp♯≡`{.Agda} 给出真值的相等。
<!--ja-->
**補題** (`realizeL`{.Agda}) 要素がちょうど `Q x`{.Agda} を満たす `x`{.Agda} であるような集合 `b`{.Agda} が二つの含意で与えられるなら、`SetOf Q`{.Agda} は可縮である。二つの含意は `hProp♯≡`{.Agda} により真理値の等式を与える。
<!--/-->

```agda
realizeL : (Q : S → hProp♯ ℓ (ℓ-suc ℓ)) (b : S)
         → ((x : S) → x LT.∈ᵗ b → ⟨ Q x ⟩♯) → ((x : S) → ⟨ Q x ⟩♯ → x LT.∈ᵗ b)
         → isContr (SetOf Q)
realizeL Q b to from = uniqueL Q (b , λ x → hProp♯≡ (to x) (from x))
```

<!--en-->
## The empty set

The empty set is definable over every stage by the false formula, and is therefore constructible.

**Lemma** (`∅∈𝒟ₒ`{.Agda}) For every `σ`{.Agda}, the empty set belongs to the definable subsets of `Lset σ`{.Agda}.
<!--zh-->
## 空集

空集在每一[层]{.term-ref #stage}上都可以用恒假公式定义，因此是可构造的。

**引理** (`∅∈𝒟ₒ`{.Agda}) 对每个 `σ`{.Agda}，空集属于 `Lset σ`{.Agda} 的可定义子集。
<!--ja-->
## 空集合

空集合はどの段階の上でも恒偽の論理式で定義できるので、構成可能である。

**補題** (`∅∈𝒟ₒ`{.Agda}) すべての `σ`{.Agda} について、空集合は `Lset σ`{.Agda} の定義可能部分集合に属する。
<!--/-->

```agda
∅∈𝒟ₒ : (σ : V♯) → ∅ ∈ᵗ 𝒟ₒ (Lset σ)
```

<!--en-->
**Proof** We use `𝒟ₒ-intro`{.Agda} with the formula `⊥̇`{.Agda}, so it remains to show that the subset defined by `⊥̇`{.Agda} is the empty set.
<!--zh-->
**证明** 取公式 `⊥̇`{.Agda} 使用 `𝒟ₒ-intro`{.Agda}，所以剩下要证的是由 `⊥̇`{.Agda} 定义的子集就是空集。
<!--ja-->
**証明** 論理式 `⊥̇`{.Agda} とともに `𝒟ₒ-intro`{.Agda} を使うので、`⊥̇`{.Agda} が定義する部分集合が空集合であることを示せば残りは足りる。
<!--/-->

```agda
∅∈𝒟ₒ σ = 𝒟ₒ-intro (Lset σ) ∅ ∣ ⊥̇ , defSet⊥≡∅ ∣♯
  where
```

<!--en-->
The module `DefC`{.Agda} provides the definability of the stage. The equation `defSet⊥≡∅`{.Agda} compares the two sets.
<!--zh-->
模块 `DefC`{.Agda} 提供该[层]{.term-ref #stage}的可定义性。等式 `defSet⊥≡∅`{.Agda} 比较这两个集合。
<!--ja-->
モジュール `DefC`{.Agda} は段階の定義可能性を与える。等式 `defSet⊥≡∅`{.Agda} は二つの集合を比べる。
<!--/-->

```agda
  module DefC = DefOf (Lset σ)
  defSet⊥≡∅ : DefC.defSet ⊥̇ ≡ ∅
```

<!--en-->
By `extensionality`{.Agda}, it suffices to prove the two inclusions `sub₁`{.Agda} and `sub₂`{.Agda}.
<!--zh-->
由 `extensionality`{.Agda}，只需证明两个包含关系 `sub₁`{.Agda} 与 `sub₂`{.Agda}。
<!--ja-->
`extensionality`{.Agda} により、二つの包含 `sub₁`{.Agda} と `sub₂`{.Agda} を示せば十分である。
<!--/-->

```agda
  defSet⊥≡∅ = extensionality (DefC.defSet ⊥̇) ∅ sub₁ sub₂
    where
```

<!--en-->
Both inclusions are vacuous. An element of the defined subset would satisfy `⊥̇`{.Agda}, which `DefC.sat→`{.Agda} turns into a proof of the empty type, so `⊥*-rec`{.Agda} concludes. Conversely, the empty set has no elements, by `∅-empty`{.Agda}.
<!--zh-->
两个包含关系都是空洞成立的。被定义的子集的元素会满足 `⊥̇`{.Agda}，而 `DefC.sat→`{.Agda} 把这变成空类型的证明，于是 `⊥*-rec`{.Agda} 得出结论。反过来，由 `∅-empty`{.Agda}，空集没有元素。
<!--ja-->
二つの包含はどちらも空虚に成り立つ。定義された部分集合の要素は `⊥̇`{.Agda} を満たすことになるが、`DefC.sat→`{.Agda} がこれを空型の証明に変えるので、`⊥*-rec`{.Agda} で結論が出る。逆に、`∅-empty`{.Agda} により空集合には要素がない。
<!--/-->

```agda
    sub₁ : (y : V♯) → y ∈ᵗ DefC.defSet ⊥̇ → y ∈ᵗ ∅
    sub₁ y = sett-out ((y ∈ ∅) .fst) ((y ∈ ∅) .snd) λ t q →
      ⊥*-rec (DefC.sat→ ⊥̇ (t .fst) (t .snd))
    sub₂ : (y : V♯) → y ∈ᵗ ∅ → y ∈ᵗ DefC.defSet ⊥̇
    sub₂ y y∈ = ⊥₀-rec (∅-empty y y∈)
```

<!--en-->
**Lemma** (`∅∈L`{.Agda}) The empty set is constructible, by `𝒟ₒ→isL`{.Agda} with the ordinal `∅-ord`{.Agda} as index.
<!--zh-->
**引理** (`∅∈L`{.Agda}) 空集是可构造的，这是以序数 `∅-ord`{.Agda} 为索引的 `𝒟ₒ→isL`{.Agda}。
<!--ja-->
**補題** (`∅∈L`{.Agda}) 空集合は構成可能である。これは順序数 `∅-ord`{.Agda} を添字とする `𝒟ₒ→isL`{.Agda} による。
<!--/-->

```agda
∅∈L : ⟨ isL ∅ ⟩
∅∈L = 𝒟ₒ→isL ∅ ∅-ord ∅ (∅∈𝒟ₒ ∅)
```

<!--en-->
**Definition** (`∅ʟ`{.Agda}) The empty set with its proof of constructibility is an element of `S`{.Agda}.
<!--zh-->
**定义** (`∅ʟ`{.Agda}) 空集连同它可构造的证明是 `S`{.Agda} 的一个元素。
<!--ja-->
**定義** (`∅ʟ`{.Agda}) 空集合とその構成可能性の証明の組は `S`{.Agda} の要素である。
<!--/-->

```agda
∅ʟ : S
∅ʟ = ∅ , ∅∈L
```

<!--en-->
**Theorem** (`hasEmptyL`{.Agda}) There is exactly one set with no elements. We apply `realizeL`{.Agda} to the false class and to `∅ʟ`{.Agda}: a member of `∅ʟ`{.Agda} is absurd by `∅-empty`{.Agda}, and a proof of falsity yields any membership.
<!--zh-->
**定理** (`hasEmptyL`{.Agda}) 恰有一个没有元素的集合。我们把 `realizeL`{.Agda} 用于恒假的类和 `∅ʟ`{.Agda}：由 `∅-empty`{.Agda}，`∅ʟ`{.Agda} 的成员是荒谬的，而假命题的证明可以推出任何成员关系。
<!--ja-->
**定理** (`hasEmptyL`{.Agda}) 要素をもたない集合がちょうど一つ存在する。`realizeL`{.Agda} を恒偽のクラスと `∅ʟ`{.Agda} に適用する。`∅ʟ`{.Agda} の要素は `∅-empty`{.Agda} により矛盾であり、偽の証明からはどんな帰属も得られる。
<!--/-->

```agda
hasEmptyL : EmptySet
hasEmptyL = realizeL _ ∅ʟ (λ x m → ⊥₀-rec (∅-empty (x .fst) m)) λ x ()
```

<!--en-->
## Pairs

The pair of two elements of a stage is definable over the stage by the formula that says the variable equals one or the other, so it belongs to the next stage. The same holds for singletons and ordered pairs, with the stage counted up accordingly.

**Lemma** (`pair∈𝒟ₒ`{.Agda}) If `x`{.Agda} and `y`{.Agda} lie in `Lset σ`{.Agda}, then the pair `⁅ x , y ⁆`{.Agda} belongs to the definable subsets of `Lset σ`{.Agda}.
<!--zh-->
## 配对

一个[层]{.term-ref #stage}的两个元素的配对，可以在该[层]{.term-ref #stage}上用「变元等于其一或等于其二」的公式定义，所以它属于下一[层]{.term-ref #stage}。单元素集与有序对同样如此，只是[层]{.term-ref #stage}要相应地向上数。

**引理** (`pair∈𝒟ₒ`{.Agda}) 若 `x`{.Agda} 与 `y`{.Agda} 在 `Lset σ`{.Agda} 中，则配对 `⁅ x , y ⁆`{.Agda} 属于 `Lset σ`{.Agda} 的可定义子集。
<!--ja-->
## 対

段階の二つの要素の対は、変数が一方に等しいか他方に等しいという論理式でその段階の上で定義可能なので、次の段階に属する。一元集合と順序対も同様で、段階を相応に数え上げればよい。

**補題** (`pair∈𝒟ₒ`{.Agda}) `x`{.Agda} と `y`{.Agda} が `Lset σ`{.Agda} に属するなら、対 `⁅ x , y ⁆`{.Agda} は `Lset σ`{.Agda} の定義可能部分集合に属する。
<!--/-->

```agda
pair∈𝒟ₒ : (σ x y : V♯) → x ∈ᵗ Lset σ → y ∈ᵗ Lset σ
        → ⁅ x , y ⁆ ∈ᵗ 𝒟ₒ (Lset σ)
```

<!--en-->
**Proof** We use `𝒟ₒ-intro`{.Agda} with a formula `φ`{.Agda}, and prove by `defSet≡`{.Agda} that the subset it defines is the pair.
<!--zh-->
**证明** 取一个公式 `φ`{.Agda} 使用 `𝒟ₒ-intro`{.Agda}，并由 `defSet≡`{.Agda} 证明它定义的子集就是这个配对。
<!--ja-->
**証明** 論理式 `φ`{.Agda} とともに `𝒟ₒ-intro`{.Agda} を使い、それが定義する部分集合が対であることを `defSet≡`{.Agda} で示す。
<!--/-->

```agda
pair∈𝒟ₒ σ x y x∈ y∈ = 𝒟ₒ-intro (Lset σ) ⁅ x , y ⁆ ∣ φ , defSet≡ ∣♯
  where
```

<!--en-->
The formula needs constants for `x`{.Agda}, which lies in the stage. The presentation of the stage gives an index `mₓ`{.Agda} and a path `qₓ`{.Agda} from the indexed element to `x`{.Agda}, by `∈-asFiber`{.Agda}, and `DefC`{.Agda} provides the definability of the stage.
<!--zh-->
公式需要为位于该[层]{.term-ref #stage}中的 `x`{.Agda} 提供常元。该[层]{.term-ref #stage}的呈现经 `∈-asFiber`{.Agda} 给出下标 `mₓ`{.Agda} 以及从被索引元素到 `x`{.Agda} 的路径 `qₓ`{.Agda}，而 `DefC`{.Agda} 提供该[层]{.term-ref #stage}的可定义性。
<!--ja-->
論理式には、段階に属する `x`{.Agda} の定数が要る。段階の提示は `∈-asFiber`{.Agda} により、添字 `mₓ`{.Agda} と、添字づけられた要素から `x`{.Agda} へのパス `qₓ`{.Agda} を与え、`DefC`{.Agda} が段階の定義可能性を与える。
<!--/-->

```agda
  module DefC = DefOf (Lset σ)
  mₓ : ⟪ Lset σ ⟫
  mₓ = ∈-asFiber x∈ .fst
  qₓ : ⟪ Lset σ ⟫↪ mₓ ≡ x
  qₓ = ∈-asFiber x∈ .snd
```

<!--en-->
The same applies to `y`{.Agda}, with index `mᵧ`{.Agda} and path `qᵧ`{.Agda}.
<!--zh-->
`y`{.Agda} 同理，下标为 `mᵧ`{.Agda}，路径为 `qᵧ`{.Agda}。
<!--ja-->
`y`{.Agda} についても同様で、添字は `mᵧ`{.Agda}、パスは `qᵧ`{.Agda} である。
<!--/-->

```agda
  mᵧ : ⟪ Lset σ ⟫
  mᵧ = ∈-asFiber y∈ .fst
  qᵧ : ⟪ Lset σ ⟫↪ mᵧ ≡ y
  qᵧ = ∈-asFiber y∈ .snd
```

<!--en-->
The formula `φ`{.Agda} has one free variable and says that it equals the constant `mₓ`{.Agda} or the constant `mᵧ`{.Agda}.
<!--zh-->
公式 `φ`{.Agda} 有一个自由变元，说它等于常元 `mₓ`{.Agda} 或常元 `mᵧ`{.Agda}。
<!--ja-->
論理式 `φ`{.Agda} は自由変数を一つもち、それが定数 `mₓ`{.Agda} または定数 `mᵧ`{.Agda} に等しいことを述べる。
<!--/-->

```agda
  φ : Formula ⟪ Lset σ ⟫ 1
  φ = (var zero ≐ con mₓ) ∨̇ (var zero ≐ con mᵧ)
```

<!--en-->
We write `P`{.Agda} for the pair of the two indexed elements and `D`{.Agda} for the subset defined by `φ`{.Agda}.
<!--zh-->
我们把两个被索引元素的配对记作 `P`{.Agda}，把由 `φ`{.Agda} 定义的子集记作 `D`{.Agda}。
<!--ja-->
添字づけられた二つの要素の対を `P`{.Agda}、`φ`{.Agda} が定義する部分集合を `D`{.Agda} と書く。
<!--/-->

```agda
  P : V♯
  P = ⁅ ⟪ Lset σ ⟫↪ mₓ , ⟪ Lset σ ⟫↪ mᵧ ⁆
  D : V♯
  D = DefC.defSet φ
```

<!--en-->
By `extensionality`{.Agda}, the subsets `D`{.Agda} and `P`{.Agda} are equal once their elements agree. Rewriting by `qₓ`{.Agda} and `qᵧ`{.Agda}, with `cong₂`{.Agda}, turns `P`{.Agda} into `⁅ x , y ⁆`{.Agda}.
<!--zh-->
由 `extensionality`{.Agda}，只要子集 `D`{.Agda} 与 `P`{.Agda} 的元素一致，二者就相等。用 `cong₂`{.Agda} 按 `qₓ`{.Agda} 与 `qᵧ`{.Agda} 改写，`P`{.Agda} 就变成 `⁅ x , y ⁆`{.Agda}。
<!--ja-->
`extensionality`{.Agda} により、部分集合 `D`{.Agda} と `P`{.Agda} は要素が一致すれば等しい。`cong₂`{.Agda} で `qₓ`{.Agda} と `qᵧ`{.Agda} により書き換えると、`P`{.Agda} は `⁅ x , y ⁆`{.Agda} になる。
<!--/-->

```agda
  defSet≡ : DefC.defSet φ ≡ ⁅ x , y ⁆
  defSet≡ = extensionality D P sub₁ sub₂ ∙ cong₂ ⁅_,_⁆ qₓ qᵧ
    where
```

<!--en-->
An element of `D`{.Agda} is an element of the stage that satisfies `φ`{.Agda}. By `DefC.sat→`{.Agda}, the satisfaction holds in the structure, and the characterization `pair←`{.Agda} of membership in a pair puts the element in `P`{.Agda}.
<!--zh-->
`D`{.Agda} 的元素是该[层]{.term-ref #stage}中满足 `φ`{.Agda} 的元素。由 `DefC.sat→`{.Agda}，满足关系在结构内成立，而配对的成员关系刻画 `pair←`{.Agda} 把该元素放进 `P`{.Agda}。
<!--ja-->
`D`{.Agda} の要素は `φ`{.Agda} を満たす段階の要素である。`DefC.sat→`{.Agda} により充足は構造内で成り立ち、対への所属の特徴づけ `pair←`{.Agda} がその要素を `P`{.Agda} に入れる。
<!--/-->

```agda
    sub₁ : (w : V♯) → w ∈ᵗ D → w ∈ᵗ P
    sub₁ w = sett-out ((w ∈ P) .fst) ((w ∈ P) .snd) λ t q →
      subst (_∈ᵗ P) q (pair← (DefC.sat→ φ (t .fst) (t .snd)))
```

<!--en-->
Conversely, an element equal to one of the two indexed elements, and satisfying `φ`{.Agda} through the corresponding disjunct, belongs to `D`{.Agda}. The function `memOf`{.Agda} packages this, converting the satisfaction by `DefC.sat←`{.Agda}.
<!--zh-->
反过来，等于两个被索引元素之一、并通过相应析取项满足 `φ`{.Agda} 的元素属于 `D`{.Agda}。函数 `memOf`{.Agda} 把这一点打包，并用 `DefC.sat←`{.Agda} 转换满足关系。
<!--ja-->
逆に、添字づけられた二つの要素のどちらかに等しく、対応する選言肢を通して `φ`{.Agda} を満たす要素は `D`{.Agda} に属する。関数 `memOf`{.Agda} がこれをまとめ、`DefC.sat←`{.Agda} で充足を変換する。
<!--/-->

```agda
    memOf : (w : V♯) (mᵢ : ⟪ Lset σ ⟫) → ⟨ (DefC.ι mᵢ ∷ []) DefC.⊨ᵐ φ ⟩♯
          → w ≡ ⟪ Lset σ ⟫↪ mᵢ → w ∈ᵗ D
    memOf w mᵢ sat p = subst (_∈ᵗ D) (sym p) ∣ (mᵢ , DefC.sat← φ mᵢ sat) , refl ∣♯
```

<!--en-->
An element of `P`{.Agda} is, by `pair→`{.Agda}, a sheaf existential of two cases, and the goal is null, so `rec♯`{.Agda} treats each case with `memOf`{.Agda}, using the corresponding disjunct. Thus `D`{.Agda} and `P`{.Agda} have the same elements.
<!--zh-->
由 `pair→`{.Agda}，`P`{.Agda} 的元素是两种情形的层化存在量化，目标是零化命题，所以 `rec♯`{.Agda} 用 `memOf`{.Agda} 逐个处理，取相应的析取项。因此 `D`{.Agda} 与 `P`{.Agda} 有相同的元素。
<!--ja-->
`pair→`{.Agda} により、`P`{.Agda} の要素は二つの場合の層化存在量化であり、ゴールは零化命題なので、`rec♯`{.Agda} が対応する選言肢を取って `memOf`{.Agda} で各場合を扱う。したがって `D`{.Agda} と `P`{.Agda} は同じ要素をもつ。
<!--/-->

```agda
    sub₂ : (w : V♯) → w ∈ᵗ P → w ∈ᵗ D
    sub₂ w w∈ = rec♯ ((w ∈ D) .fst) ((w ∈ D) .snd)
      (⊎-rec (λ p → memOf w mₓ ∣ inl refl ∣♯ p)
             (λ p → memOf w mᵧ ∣ inr refl ∣♯ p))
      (pair→ w∈)
```

<!--en-->
**Lemma** (`pair∈Lset-suc`{.Agda}) The pair of two elements of `Lset σ`{.Agda} lies in the next stage, `Lset (sucV σ)`{.Agda}: we rewrite the definable subsets as the next stage by `Lset-suc`{.Agda}.
<!--zh-->
**引理** (`pair∈Lset-suc`{.Agda}) `Lset σ`{.Agda} 的两个元素的配对落在下一[层]{.term-ref #stage} `Lset (sucV σ)`{.Agda}：我们用 `Lset-suc`{.Agda} 把可定义子集改写成下一[层]{.term-ref #stage}。
<!--ja-->
**補題** (`pair∈Lset-suc`{.Agda}) `Lset σ`{.Agda} の二つの要素の対は、次の段階 `Lset (sucV σ)`{.Agda} に属する。`Lset-suc`{.Agda} により、定義可能部分集合を次の段階に書き換える。
<!--/-->

```agda
pair∈Lset-suc : (σ x y : V♯) → x ∈ᵗ Lset σ → y ∈ᵗ Lset σ
              → ⁅ x , y ⁆ ∈ᵗ Lset (sucV σ)
pair∈Lset-suc σ x y x∈ y∈ =
  subst (λ w → ⁅ x , y ⁆ ∈ᵗ w) (sym (Lset-suc σ)) (pair∈𝒟ₒ σ x y x∈ y∈)
```

<!--en-->
**Lemma** (`sgl∈Lset-suc`{.Agda}) The singleton of an element of `Lset σ`{.Agda} also lies in `Lset (sucV σ)`{.Agda}, because the singleton `⁅ x ⁆s`{.Agda} equals the pair `⁅ x , x ⁆`{.Agda}, by `pair-singleton`{.Agda}.
<!--zh-->
**引理** (`sgl∈Lset-suc`{.Agda}) `Lset σ`{.Agda} 的元素的单元素集也落在 `Lset (sucV σ)`{.Agda} 中，因为由 `pair-singleton`{.Agda}，单元素集 `⁅ x ⁆s`{.Agda} 等于配对 `⁅ x , x ⁆`{.Agda}。
<!--ja-->
**補題** (`sgl∈Lset-suc`{.Agda}) `Lset σ`{.Agda} の要素の一元集合も `Lset (sucV σ)`{.Agda} に属する。`pair-singleton`{.Agda} により、一元集合 `⁅ x ⁆s`{.Agda} が対 `⁅ x , x ⁆`{.Agda} に等しいからである。
<!--/-->

```agda
sgl∈Lset-suc : (σ x : V♯) → x ∈ᵗ Lset σ → ⁅ x ⁆s ∈ᵗ Lset (sucV σ)
sgl∈Lset-suc σ x x∈ = subst (λ w → w ∈ᵗ Lset (sucV σ)) (pair-singleton x)
  (pair∈Lset-suc σ x x x∈ x∈)
```

<!--en-->
**Lemma** (`pr∈Lset-suc`{.Agda}) The ordered pair `pr x y`{.Agda} of two elements of `Lset σ`{.Agda} lies two stages up, in `Lset (sucV (sucV σ))`{.Agda}. It is the pair of the singleton `⁅ x ⁆s`{.Agda} and the pair `⁅ x , y ⁆`{.Agda}, both of which lie in `Lset (sucV σ)`{.Agda}.
<!--zh-->
**引理** (`pr∈Lset-suc`{.Agda}) `Lset σ`{.Agda} 的两个元素的有序对 `pr x y`{.Agda} 落在高两[层]{.term-ref #stage}的 `Lset (sucV (sucV σ))`{.Agda} 中。它是单元素集 `⁅ x ⁆s`{.Agda} 与配对 `⁅ x , y ⁆`{.Agda} 的配对，二者都在 `Lset (sucV σ)`{.Agda} 中。
<!--ja-->
**補題** (`pr∈Lset-suc`{.Agda}) `Lset σ`{.Agda} の二つの要素の順序対 `pr x y`{.Agda} は、二段上の `Lset (sucV (sucV σ))`{.Agda} に属する。それは一元集合 `⁅ x ⁆s`{.Agda} と対 `⁅ x , y ⁆`{.Agda} の対であり、どちらも `Lset (sucV σ)`{.Agda} に属する。
<!--/-->

```agda
pr∈Lset-suc : (σ x y : V♯) → x ∈ᵗ Lset σ → y ∈ᵗ Lset σ
            → pr x y ∈ᵗ Lset (sucV (sucV σ))
pr∈Lset-suc σ x y x∈ y∈ = pair∈Lset-suc (sucV σ) ⁅ x ⁆s ⁅ x , y ⁆
  (sgl∈Lset-suc σ x x∈) (pair∈Lset-suc σ x y x∈ y∈)
```

<!--en-->
For two constructible sets `a`{.Agda} and `b`{.Agda}, the pair is realized once a stage contains both. The module below fixes `a`{.Agda} and `b`{.Agda}, and the class `Q`{.Agda} of the sets equal to `a`{.Agda} or to `b`{.Agda}.
<!--zh-->
对两个可构造集合 `a`{.Agda} 与 `b`{.Agda}，只要有一个[层]{.term-ref #stage}同时含有二者，配对就被实现。下面的模块固定 `a`{.Agda} 与 `b`{.Agda}，以及等于 `a`{.Agda} 或等于 `b`{.Agda} 的集合所组成的类 `Q`{.Agda}。
<!--ja-->
二つの構成可能集合 `a`{.Agda} と `b`{.Agda} について、両方を含む段階があれば対が実現される。次のモジュールは `a`{.Agda} と `b`{.Agda}、および `a`{.Agda} または `b`{.Agda} に等しい集合のクラス `Q`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PairOf (a b : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Q`{.Agda}) A set belongs to the class when it equals `a`{.Agda} or equals `b`{.Agda}. The equality is that of `𝒮ʟ`{.Agda}, and the disjunction is the null disjunction.
<!--zh-->
**定义** (`Q`{.Agda}) 集合属于这个类，当且仅当它等于 `a`{.Agda} 或等于 `b`{.Agda}。这里的相等是 `𝒮ʟ`{.Agda} 的相等，析取是零化命题的析取。
<!--ja-->
**定義** (`Q`{.Agda}) 集合がこのクラスに属するとは、`a`{.Agda} に等しいか `b`{.Agda} に等しいことである。等しさは `𝒮ʟ`{.Agda} のものであり、論理和は零化命題の論理和である。
<!--/-->

```agda
  Q : S → hProp♯ ℓ (ℓ-suc ℓ)
  Q x = (x ≈ˢ a) ∨̃ (x ≈ˢ b)
```

<!--en-->
**Lemma** (`mkPair`{.Agda}) If a stage with an ordinal index contains `a`{.Agda} and `b`{.Agda}, then `Q`{.Agda} has a realizer.
<!--zh-->
**引理** (`mkPair`{.Agda}) 若某个以序数为索引的[层]{.term-ref #stage}同时含有 `a`{.Agda} 与 `b`{.Agda}，则 `Q`{.Agda} 有实现者。
<!--ja-->
**補題** (`mkPair`{.Agda}) 順序数を添字とするある段階が `a`{.Agda} と `b`{.Agda} を含むなら、`Q`{.Agda} には実現者がある。
<!--/-->

```agda
  mkPair : (σ : V♯) → IsOrd σ → a .fst ∈ᵗ Lset σ → b .fst ∈ᵗ Lset σ
         → SetOf Q
```

<!--en-->
**Proof** The realizer is the pair `pairElt`{.Agda} of the underlying sets. Its specification at each `z`{.Agda} is the equivalence of membership in a pair with the disjunction, given by `pair→`{.Agda} and `pair←`{.Agda}, which `hProp♯≡`{.Agda} turns into an equality of truth values.
<!--zh-->
**证明** 实现者是[底层]{.gloss}集合的配对 `pairElt`{.Agda}。它在每个 `z`{.Agda} 处的规格，是「属于配对」与析取的等价，由 `pair→`{.Agda} 与 `pair←`{.Agda} 给出，`hProp♯≡`{.Agda} 把它变成真值的相等。
<!--ja-->
**証明** 実現者は基礎にある集合の対 `pairElt`{.Agda} である。各 `z`{.Agda} での仕様は、対への所属と論理和の同値であり、`pair→`{.Agda} と `pair←`{.Agda} で与えられ、`hProp♯≡`{.Agda} がそれを真理値の等式に変える。
<!--/-->

```agda
  mkPair σ oσ fa∈ fb∈ = pairElt , (λ z → hProp♯≡ pair→ pair←)
    where
```

<!--en-->
The pair is an element of `S`{.Agda} because it is constructible. By `pair∈𝒟ₒ`{.Agda} it belongs to the definable subsets of the stage, and `𝒟ₒ→isL`{.Agda} concludes.
<!--zh-->
这个配对是 `S`{.Agda} 的元素，因为它是可构造的。由 `pair∈𝒟ₒ`{.Agda} 它属于该[层]{.term-ref #stage}的可定义子集，`𝒟ₒ→isL`{.Agda} 得出结论。
<!--ja-->
この対が `S`{.Agda} の要素であるのは、構成可能だからである。`pair∈𝒟ₒ`{.Agda} によりそれは段階の定義可能部分集合に属し、`𝒟ₒ→isL`{.Agda} で結論が出る。
<!--/-->

```agda
    pairElt : S
    pairElt = ⁅ a .fst , b .fst ⁆
            , 𝒟ₒ→isL σ oσ ⁅ a .fst , b .fst ⁆ (pair∈𝒟ₒ σ (a .fst) (b .fst) fa∈ fb∈)
```

<!--en-->
**Lemma** (`build`{.Agda}) A realizer of `Q`{.Agda} exists, as a sheaf existential. By `isL-directed`{.Agda}, a stage containing `a`{.Agda} and `b`{.Agda} exists in the same sense. The goal is null, so `rec♯`{.Agda} lets us use such a stage, and `mkPair`{.Agda} gives a realizer.
<!--zh-->
**引理** (`build`{.Agda}) `Q`{.Agda} 的实现者以层化存在量化的形式存在。由 `isL-directed`{.Agda}，同时含有 `a`{.Agda} 与 `b`{.Agda} 的[层]{.term-ref #stage}也在同样的意义下存在。目标是零化命题，所以 `rec♯`{.Agda} 让我们可以使用这样的[层]{.term-ref #stage}，而 `mkPair`{.Agda} 给出实现者。
<!--ja-->
**補題** (`build`{.Agda}) `Q`{.Agda} の実現者は層化存在量化として存在する。`isL-directed`{.Agda} により、`a`{.Agda} と `b`{.Agda} を含む段階が同じ意味で存在する。ゴールは零化命題なので、`rec♯`{.Agda} によりそのような段階を使え、`mkPair`{.Agda} が実現者を与える。
<!--/-->

```agda
  build : ∥ SetOf Q ∥♯[ ℓ ]
  build = rec♯ ∥ SetOf Q ∥♯ₚ[ ℓ ] (null∥∥♯ _)
    (λ t → ∣ mkPair (t .fst) (t .snd .fst) (t .snd .snd .fst) (t .snd .snd .snd) ∣♯)
    (isL-directed (a .fst) (b .fst) (a .snd) (b .snd))
```

</div>
</details>

<!--en-->
**Theorem** (`hasPairL`{.Agda}) For constructible sets `a`{.Agda} and `b`{.Agda}, there is exactly one set whose elements are those equal to `a`{.Agda} or to `b`{.Agda}. This is the axiom of pairing. It follows from `mere→uniqueL`{.Agda} applied to `build`{.Agda}.
<!--zh-->
**定理** (`hasPairL`{.Agda}) 对可构造集合 `a`{.Agda} 与 `b`{.Agda}，恰有一个集合，其元素是等于 `a`{.Agda} 或等于 `b`{.Agda} 的那些。这就是配对公理。它由 `mere→uniqueL`{.Agda} 作用于 `build`{.Agda} 得出。
<!--ja-->
**定理** (`hasPairL`{.Agda}) 構成可能集合 `a`{.Agda} と `b`{.Agda} について、要素が `a`{.Agda} または `b`{.Agda} に等しいものであるような集合がちょうど一つ存在する。これが対の公理である。`build`{.Agda} に `mere→uniqueL`{.Agda} を適用して得られる。
<!--/-->

```agda
hasPairL : Pairing
hasPairL a b = mere→uniqueL (PairOf.Q a b) (PairOf.build a b)
```

<!--en-->
## Unions

The union of a constructible set `a`{.Agda} contained in a stage `Lset σ`{.Agda} is the set of the elements of its elements. The stage is transitive, so this set is a subset of the stage, and it is defined over the stage by a bounded formula with the constant for `a`{.Agda}: the variable belongs to some element of `a`{.Agda}.
<!--zh-->
## 并集

设可构造集合 `a`{.Agda} 含于某[层]{.term-ref #stage} `Lset σ`{.Agda}，则 `a`{.Agda} 的并集是它的元素的元素组成的集合。该[层]{.term-ref #stage}是传递的，所以这个集合是该[层]{.term-ref #stage}的子集，并且它在该[层]{.term-ref #stage}上可由一个有界公式定义，公式里带有 `a`{.Agda} 的常元：变元属于 `a`{.Agda} 的某个元素。
<!--ja-->
## 和集合

構成可能集合 `a`{.Agda} が段階 `Lset σ`{.Agda} に属するとき、`a`{.Agda} の和集合は、その要素の要素からなる集合である。段階は推移的なので、この集合は段階の部分集合であり、`a`{.Agda} の定数を含む有界な論理式、すなわち変数が `a`{.Agda} のある要素に属するという論理式で、段階の上で定義される。
<!--/-->

<!--en-->
The module below fixes a constructible set `a`{.Agda}. The class `Q`{.Agda} consists of the sets that belong, as a sheaf existential, to some element of `a`{.Agda}.
<!--zh-->
下面的模块固定一个可构造集合 `a`{.Agda}。类 `Q`{.Agda} 由这样的集合组成：以层化存在量化的方式，属于 `a`{.Agda} 的某个元素。
<!--ja-->
次のモジュールは構成可能集合 `a`{.Agda} を固定する。クラス `Q`{.Agda} は、層化存在量化の意味で `a`{.Agda} のある要素に属する集合からなる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module UnionOf (a : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Q`{.Agda}) A set `x`{.Agda} belongs to the class when some element `y`{.Agda} of `a`{.Agda} has `x`{.Agda} as an element. The quantifier and the conjunction are those of null propositions.
<!--zh-->
**定义** (`Q`{.Agda}) 集合 `x`{.Agda} 属于这个类，当且仅当 `a`{.Agda} 的某个元素 `y`{.Agda} 以 `x`{.Agda} 为元素。这里的量词与合取是零化命题上的。
<!--ja-->
**定義** (`Q`{.Agda}) 集合 `x`{.Agda} がこのクラスに属するとは、`a`{.Agda} のある要素 `y`{.Agda} が `x`{.Agda} を要素にもつことである。量化子と連言は零化命題のものである。
<!--/-->

```agda
  Q : S → hProp♯ ℓ (ℓ-suc ℓ)
  Q x = ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)
```

<!--en-->
**Lemma** (`mkUnion`{.Agda}) If a stage with an ordinal index contains `a`{.Agda}, then `Q`{.Agda} has a realizer.
<!--zh-->
**引理** (`mkUnion`{.Agda}) 若某个以序数为索引的[层]{.term-ref #stage}含有 `a`{.Agda}，则 `Q`{.Agda} 有实现者。
<!--ja-->
**補題** (`mkUnion`{.Agda}) 順序数を添字とするある段階が `a`{.Agda} を含むなら、`Q`{.Agda} には実現者がある。
<!--/-->

```agda
  mkUnion : (σ : V♯) → IsOrd σ → a .fst ∈ᵗ Lset σ → SetOf Q
```

<!--en-->
**Proof** The realizer is the union `⋃ (a .fst)`{.Agda} of the hierarchy, made constructible by `𝒟ₒ→isL`{.Agda} once it is defined over the stage.
<!--zh-->
**证明** 实现者是累积层级中的并集 `⋃ (a .fst)`{.Agda}；一旦在该[层]{.term-ref #stage}上被定义，`𝒟ₒ→isL`{.Agda} 就使它可构造。
<!--ja-->
**証明** 実現者は累積階層の和集合 `⋃ (a .fst)`{.Agda} であり、段階の上で定義されれば `𝒟ₒ→isL`{.Agda} によって構成可能になる。
<!--/-->

```agda
  mkUnion σ oσ fa∈ = unionElt , spec
    where
```

<!--en-->
The stage contains `a`{.Agda}, so its presentation gives an index `mₐ`{.Agda} and a path `qₐ`{.Agda} to `a .fst`{.Agda}, by `∈-asFiber`{.Agda}. The module `DefA`{.Agda} provides the definability of the stage.
<!--zh-->
该[层]{.term-ref #stage}含有 `a`{.Agda}，所以它的呈现经 `∈-asFiber`{.Agda} 给出下标 `mₐ`{.Agda} 与通向 `a .fst`{.Agda} 的路径 `qₐ`{.Agda}。模块 `DefA`{.Agda} 提供该[层]{.term-ref #stage}的可定义性。
<!--ja-->
段階は `a`{.Agda} を含むので、その提示が `∈-asFiber`{.Agda} により、添字 `mₐ`{.Agda} と `a .fst`{.Agda} へのパス `qₐ`{.Agda} を与える。モジュール `DefA`{.Agda} は段階の定義可能性を与える。
<!--/-->

```agda
    module DefA = DefOf (Lset σ)
    mₐ : ⟪ Lset σ ⟫
    mₐ = ∈-asFiber fa∈ .fst
    qₐ : ⟪ Lset σ ⟫↪ mₐ ≡ a .fst
    qₐ = ∈-asFiber fa∈ .snd
```

<!--en-->
The formula `φ`{.Agda} has one free variable. It says that some element of the constant `mₐ`{.Agda} has the free variable as an element.
<!--zh-->
公式 `φ`{.Agda} 有一个自由变元。它说：常元 `mₐ`{.Agda} 的某个元素以该自由变元为元素。
<!--ja-->
論理式 `φ`{.Agda} は自由変数を一つもつ。定数 `mₐ`{.Agda} のある要素が、その自由変数を要素にもつことを述べる。
<!--/-->

```agda
    φ : Formula ⟪ Lset σ ⟫ 1
    φ = ∃̇∈ (con mₐ) (var (suc zero) ∈̇ var zero)
```

<!--en-->
We write `D`{.Agda} for the subset of the stage defined by `φ`{.Agda}.
<!--zh-->
我们把该[层]{.term-ref #stage}中由 `φ`{.Agda} 定义的子集记作 `D`{.Agda}。
<!--ja-->
段階の中で `φ`{.Agda} により定義される部分集合を `D`{.Agda} と書く。
<!--/-->

```agda
    D : V♯
    D = DefA.defSet φ
```

<!--en-->
**Lemma** (`defSet≡`{.Agda}) The defined subset `D`{.Agda} is the union `⋃ (a .fst)`{.Agda}. By `extensionality`{.Agda}, it suffices to prove the two inclusions `sub₁`{.Agda} and `sub₂`{.Agda}.
<!--zh-->
**引理** (`defSet≡`{.Agda}) 被定义的子集 `D`{.Agda} 就是并集 `⋃ (a .fst)`{.Agda}。由 `extensionality`{.Agda}，只需证明两个包含关系 `sub₁`{.Agda} 与 `sub₂`{.Agda}。
<!--ja-->
**補題** (`defSet≡`{.Agda}) 定義された部分集合 `D`{.Agda} は和集合 `⋃ (a .fst)`{.Agda} である。`extensionality`{.Agda} により、二つの包含 `sub₁`{.Agda} と `sub₂`{.Agda} を示せば十分である。
<!--/-->

```agda
    defSet≡ : D ≡ ⋃ (a .fst)
    defSet≡ = extensionality D (⋃ (a .fst)) sub₁ sub₂
      where
```

<!--en-->
For the inclusion of `D`{.Agda} in the union, we use that an element of `D`{.Agda} is an element of the stage satisfying `φ`{.Agda}.
<!--zh-->
对 `D`{.Agda} 包含于并集这一方向，我们利用：`D`{.Agda} 的元素是该[层]{.term-ref #stage}中满足 `φ`{.Agda} 的元素。
<!--ja-->
`D`{.Agda} が和集合に含まれることを示すには、`D`{.Agda} の要素が `φ`{.Agda} を満たす段階の要素であることを使う。
<!--/-->

```agda
      sub₁ : (y : V♯) → y ∈ᵗ D → y ∈ᵗ ⋃ (a .fst)
```

<!--en-->
The reader `sett-out`{.Agda} presents a member of the defined set as the image of an element `t`{.Agda} of the stage, with the equation `q`{.Agda}, so it suffices to place the image of `t`{.Agda} in the union. The goal is null, so `rec♯`{.Agda} may open the sheaf existential that the satisfaction provides.
<!--zh-->
读取 `sett-out`{.Agda} 把所定义集合的成员呈现为[层]{.term-ref #stage}的元素 `t`{.Agda} 的像，并给出等式 `q`{.Agda}，所以只需把 `t`{.Agda} 的像放进并集。目标是零化命题，所以 `rec♯`{.Agda} 可以打开满足关系所提供的层化存在量化。
<!--ja-->
読み取り `sett-out`{.Agda} は、定義された集合の成員を、段階の要素 `t`{.Agda} の像として等式 `q`{.Agda} とともに提示するので、`t`{.Agda} の像を和集合に入れれば足りる。ゴールは零化命題なので、`rec♯`{.Agda} が充足の与える層化存在量化を開ける。
<!--/-->

```agda
      sub₁ y = sett-out ((y ∈ ⋃ (a .fst)) .fst) ((y ∈ ⋃ (a .fst)) .snd) λ t q →
        subst (_∈ᵗ ⋃ (a .fst)) q
          (rec♯ ((⟪ Lset σ ⟫↪ (t .fst) ∈ ⋃ (a .fst)) .fst)
                ((⟪ Lset σ ⟫↪ (t .fst) ∈ ⋃ (a .fst)) .snd)
```

<!--en-->
By `DefA.sat→`{.Agda}, the satisfaction holds in the structure, so it is a sheaf existential of an element `u`{.Agda} of the stage with `u ∈ᵗ a .fst`{.Agda}, after transport along `qₐ`{.Agda}, and `t`{.Agda} an element of `u`{.Agda}. Then `⋃←`{.Agda} concludes that the element belongs to the union.
<!--zh-->
由 `DefA.sat→`{.Agda}，满足关系在结构内成立，也就是：存在 (层化存在量化) 该[层]{.term-ref #stage}的元素 `u`{.Agda}，沿 `qₐ`{.Agda} 传输后有 `u ∈ᵗ a .fst`{.Agda}，并且 `t`{.Agda} 是 `u`{.Agda} 的元素。然后 `⋃←`{.Agda} 得出该元素属于并集。
<!--ja-->
`DefA.sat→`{.Agda} により充足は構造内で成り立ち、それは段階の要素 `u`{.Agda} の層化存在量化であって、`qₐ`{.Agda} に沿った輸送の後 `u ∈ᵗ a .fst`{.Agda} であり、`t`{.Agda} は `u`{.Agda} の要素である。そして `⋃←`{.Agda} がその要素が和集合に属することを結論する。
<!--/-->

```agda
            (λ u → ⋃← ∣ u .fst .fst
                      , ( subst (λ w → u .fst .fst ∈ᵗ w) qₐ (u .snd .fst)
                        , u .snd .snd ) ∣♯)
            (DefA.sat→ φ (t .fst) (t .snd)))
```

<!--en-->
For the other inclusion, let `v`{.Agda} be an element of `a`{.Agda} and `y`{.Agda} an element of `v`{.Agda}. We show that `y`{.Agda} belongs to `D`{.Agda}.
<!--zh-->
对另一个包含关系，设 `v`{.Agda} 是 `a`{.Agda} 的元素，`y`{.Agda} 是 `v`{.Agda} 的元素。我们证明 `y`{.Agda} 属于 `D`{.Agda}。
<!--ja-->
もう一方の包含では、`v`{.Agda} を `a`{.Agda} の要素、`y`{.Agda} を `v`{.Agda} の要素とする。`y`{.Agda} が `D`{.Agda} に属することを示す。
<!--/-->

```agda
      member : (y v : V♯) → v ∈ᵗ a .fst → y ∈ᵗ v → y ∈ᵗ D
      member y v v∈fa y∈v = subst (_∈ᵗ D) q' ∣ (m' , s) , refl ∣♯
        where
```

<!--en-->
The stage is transitive, by `Lset-trans`{.Agda}. Since `a`{.Agda} lies in the stage, so does its element `v`{.Agda} (`v∈A`{.Agda}), and then so does the element `y`{.Agda} of `v`{.Agda} (`y∈A`{.Agda}).
<!--zh-->
该[层]{.term-ref #stage}是传递的，这是 `Lset-trans`{.Agda}。因为 `a`{.Agda} 在该[层]{.term-ref #stage}中，所以它的元素 `v`{.Agda} 也在其中 (`v∈A`{.Agda})，进而 `v`{.Agda} 的元素 `y`{.Agda} 也在其中 (`y∈A`{.Agda})。
<!--ja-->
段階は `Lset-trans`{.Agda} により推移的である。`a`{.Agda} が段階に属するので、その要素 `v`{.Agda} も属し (`v∈A`{.Agda})、さらに `v`{.Agda} の要素 `y`{.Agda} も属する (`y∈A`{.Agda})。
<!--/-->

```agda
        v∈A : v ∈ᵗ Lset σ
        v∈A = Lset-trans σ v∈fa fa∈
        y∈A : y ∈ᵗ Lset σ
        y∈A = Lset-trans σ y∈v v∈A
```

<!--en-->
Since `y`{.Agda} lies in the stage, its presentation gives an index `m'`{.Agda} and a path `q'`{.Agda} to `y`{.Agda}.
<!--zh-->
由于 `y`{.Agda} 在该[层]{.term-ref #stage}中，它的呈现给出下标 `m'`{.Agda} 与通向 `y`{.Agda} 的路径 `q'`{.Agda}。
<!--ja-->
`y`{.Agda} は段階に属するので、その提示が添字 `m'`{.Agda} と `y`{.Agda} へのパス `q'`{.Agda} を与える。
<!--/-->

```agda
        m' : ⟪ Lset σ ⟫
        m' = ∈-asFiber y∈A .fst
        q' : ⟪ Lset σ ⟫↪ m' ≡ y
        q' = ∈-asFiber y∈A .snd
```

<!--en-->
The element indexed by `m'`{.Agda} satisfies `φ`{.Agda}, witnessed by `v`{.Agda}: `v`{.Agda} belongs to `a`{.Agda}, after transport along `qₐ`{.Agda}, and the indexed element belongs to `v`{.Agda}, after transport along `q'`{.Agda}.
<!--zh-->
下标为 `m'`{.Agda} 的元素满足 `φ`{.Agda}，见证是 `v`{.Agda}：沿 `qₐ`{.Agda} 传输后 `v`{.Agda} 属于 `a`{.Agda}，沿 `q'`{.Agda} 传输后被索引元素属于 `v`{.Agda}。
<!--ja-->
`m'`{.Agda} で添字づけられた要素は、`v`{.Agda} を証人として `φ`{.Agda} を満たす。`qₐ`{.Agda} に沿った輸送の後 `v`{.Agda} は `a`{.Agda} に属し、`q'`{.Agda} に沿った輸送の後、添字づけられた要素は `v`{.Agda} に属する。
<!--/-->

```agda
        sat : ⟨ (DefA.ι m' ∷ []) DefA.⊨ᵐ φ ⟩♯
        sat = ∣ (v , v∈A)
              , ( subst (λ w → v ∈ᵗ w) (sym qₐ) v∈fa
                , subst (λ w → w ∈ᵗ v) (sym q') y∈v ) ∣♯
```

<!--en-->
By `DefA.sat←`{.Agda}, this satisfaction becomes the small satisfaction that membership in `D`{.Agda} asks for.
<!--zh-->
由 `DefA.sat←`{.Agda}，这个满足关系变成属于 `D`{.Agda} 所需的小满足关系。
<!--ja-->
`DefA.sat←`{.Agda} により、この充足は `D`{.Agda} への所属が求める小さな充足に変わる。
<!--/-->

```agda
        s : ⟨ DefA.smallSat φ m' ⟩
        s = DefA.sat← φ m' sat
```

<!--en-->
An element of the union is, by `⋃→`{.Agda}, a sheaf existential of an element `v`{.Agda} of `a`{.Agda} with the element in `v`{.Agda}. The goal is null, so `rec♯`{.Agda} lets us use `v`{.Agda}, and the previous fact gives membership in `D`{.Agda}.
<!--zh-->
由 `⋃→`{.Agda}，并集的元素是 `a`{.Agda} 的元素 `v`{.Agda} 的层化存在量化，且该元素属于 `v`{.Agda}。目标是零化命题，所以 `rec♯`{.Agda} 让我们可以使用 `v`{.Agda}，上一个事实给出它属于 `D`{.Agda}。
<!--ja-->
`⋃→`{.Agda} により、和集合の要素は、`a`{.Agda} の要素 `v`{.Agda} で当の要素を `v`{.Agda} の要素にもつものの層化存在量化である。ゴールは零化命題なので、`rec♯`{.Agda} により `v`{.Agda} を使え、直前の事実が `D`{.Agda} への所属を与える。
<!--/-->

```agda
      sub₂ : (y : V♯) → y ∈ᵗ ⋃ (a .fst) → y ∈ᵗ D
      sub₂ y y∈ = rec♯ ((y ∈ D) .fst) ((y ∈ D) .snd)
        (λ u → member y (u .fst) (u .snd .fst) (u .snd .snd)) (⋃→ y∈)
```

<!--en-->
With the equation `defSet≡`{.Agda}, the union belongs to the definable subsets of the stage, through the formula `φ`{.Agda}.
<!--zh-->
有了等式 `defSet≡`{.Agda}，并集经由公式 `φ`{.Agda} 属于该[层]{.term-ref #stage}的可定义子集。
<!--ja-->
等式 `defSet≡`{.Agda} により、和集合は論理式 `φ`{.Agda} を通して段階の定義可能部分集合に属する。
<!--/-->

```agda
    union∈𝒟ₒ : ⋃ (a .fst) ∈ᵗ 𝒟ₒ (Lset σ)
    union∈𝒟ₒ = 𝒟ₒ-intro (Lset σ) (⋃ (a .fst)) ∣ φ , defSet≡ ∣♯
```

<!--en-->
So the union is constructible by `𝒟ₒ→isL`{.Agda}, and is an element of `S`{.Agda}.
<!--zh-->
于是由 `𝒟ₒ→isL`{.Agda} 并集是可构造的，是 `S`{.Agda} 的元素。
<!--ja-->
したがって和集合は `𝒟ₒ→isL`{.Agda} により構成可能であり、`S`{.Agda} の要素である。
<!--/-->

```agda
    unionElt : S
    unionElt = ⋃ (a .fst) , 𝒟ₒ→isL σ oσ (⋃ (a .fst)) union∈𝒟ₒ
```

<!--en-->
It remains to check that this element realizes `Q`{.Agda}: for each `z`{.Agda}, the truth values of `z ∈ˢ unionElt`{.Agda} and `Q z`{.Agda} are equal. By `hProp♯≡`{.Agda}, it suffices to prove the two implications.
<!--zh-->
剩下要检验这个元素实现 `Q`{.Agda}：对每个 `z`{.Agda}，`z ∈ˢ unionElt`{.Agda} 与 `Q z`{.Agda} 的真值相等。由 `hProp♯≡`{.Agda}，只需证明两个蕴涵。
<!--ja-->
残るのは、この要素が `Q`{.Agda} を実現することの確認、すなわち各 `z`{.Agda} について `z ∈ˢ unionElt`{.Agda} と `Q z`{.Agda} の真理値が等しいことである。`hProp♯≡`{.Agda} により、二つの含意を示せば十分である。
<!--/-->

```agda
    spec : (z : S) → (z ∈ˢ unionElt) ≡ Q z
    spec z = hProp♯≡ fwd bwd
      where
```

<!--en-->
From membership in the union, `⋃→`{.Agda} gives a sheaf existential of an element `u`{.Agda} of `a`{.Agda} containing `z`{.Agda}, and `map♯`{.Agda} carries it to the existential that `Q`{.Agda} asks for. The element `u`{.Agda} is constructible, by `isL-trans`{.Agda}, since it belongs to the constructible set `a`{.Agda}, so it is an element of `S`{.Agda}.
<!--zh-->
由属于并集，`⋃→`{.Agda} 给出 `a`{.Agda} 的含有 `z`{.Agda} 的元素 `u`{.Agda} 的层化存在量化，`map♯`{.Agda} 把它带到 `Q`{.Agda} 所要求的存在量化。元素 `u`{.Agda} 属于可构造集合 `a`{.Agda}，所以由 `isL-trans`{.Agda} 它是可构造的，因而是 `S`{.Agda} 的元素。
<!--ja-->
和集合への所属から、`⋃→`{.Agda} は `z`{.Agda} を含む `a`{.Agda} の要素 `u`{.Agda} の層化存在量化を与え、`map♯`{.Agda} がそれを `Q`{.Agda} が求める存在量化に運ぶ。要素 `u`{.Agda} は構成可能集合 `a`{.Agda} に属するので `isL-trans`{.Agda} により構成可能であり、したがって `S`{.Agda} の要素である。
<!--/-->

```agda
      fwd : ⟨ z ∈ˢ unionElt ⟩♯ → ⟨ Q z ⟩♯
      fwd t = map♯ (λ u → (u .fst , isL-trans {x = a .fst} {y = u .fst} (u .snd .fst) (a .snd))
                         , (u .snd .fst , u .snd .snd)) (⋃→ t)
```

<!--en-->
Conversely, `Q z`{.Agda} gives a sheaf existential of an element of `a`{.Agda} containing `z`{.Agda}, and `⋃←`{.Agda} puts `z`{.Agda} in the union.
<!--zh-->
反过来，`Q z`{.Agda} 给出 `a`{.Agda} 的含有 `z`{.Agda} 的元素的层化存在量化，`⋃←`{.Agda} 把 `z`{.Agda} 放进并集。
<!--ja-->
逆に、`Q z`{.Agda} は `z`{.Agda} を含む `a`{.Agda} の要素の層化存在量化を与え、`⋃←`{.Agda} が `z`{.Agda} を和集合に入れる。
<!--/-->

```agda
      bwd : ⟨ Q z ⟩♯ → ⟨ z ∈ˢ unionElt ⟩♯
      bwd t = ⋃← (map♯ (λ u → u .fst .fst , u .snd) t)
```

<!--en-->
**Lemma** (`build`{.Agda}) A realizer of `Q`{.Agda} exists, as a sheaf existential. The constructibility of `a`{.Agda} is a sheaf existential of a stage containing it, the goal is null, and `mkUnion`{.Agda} gives a realizer from such a stage.
<!--zh-->
**引理** (`build`{.Agda}) `Q`{.Agda} 的实现者以层化存在量化的形式存在。`a`{.Agda} 的可构造性是含有它的[层]{.term-ref #stage}的层化存在量化，目标是零化命题，而 `mkUnion`{.Agda} 由这样的[层]{.term-ref #stage}给出实现者。
<!--ja-->
**補題** (`build`{.Agda}) `Q`{.Agda} の実現者は層化存在量化として存在する。`a`{.Agda} の構成可能性は、それを含む段階の層化存在量化であり、ゴールは零化命題で、`mkUnion`{.Agda} がそのような段階から実現者を与える。
<!--/-->

```agda
  build : ∥ SetOf Q ∥♯[ ℓ ]
  build = rec♯ ∥ SetOf Q ∥♯ₚ[ ℓ ] (null∥∥♯ _)
    (λ t → ∣ mkUnion (t .fst) (t .snd .fst) (t .snd .snd) ∣♯) (a .snd)
```

</div>
</details>

<!--en-->
**Theorem** (`hasUnionL`{.Agda}) For a constructible set `a`{.Agda}, there is exactly one set whose elements are those that belong to some element of `a`{.Agda}. This is the axiom of union. It follows from `mere→uniqueL`{.Agda} applied to `build`{.Agda}.
<!--zh-->
**定理** (`hasUnionL`{.Agda}) 对可构造集合 `a`{.Agda}，恰有一个集合，其元素是属于 `a`{.Agda} 的某个元素的那些。这就是并公理。它由 `mere→uniqueL`{.Agda} 作用于 `build`{.Agda} 得出。
<!--ja-->
**定理** (`hasUnionL`{.Agda}) 構成可能集合 `a`{.Agda} について、要素が `a`{.Agda} のある要素に属するものであるような集合がちょうど一つ存在する。これが和集合の公理である。`build`{.Agda} に `mere→uniqueL`{.Agda} を適用して得られる。
<!--/-->

```agda
hasUnionL : Union
hasUnionL a = mere→uniqueL (UnionOf.Q a) (UnionOf.build a)
```

<!--en-->
## Recap

The constructible universe satisfies extensionality (`extensionalL`{.Agda}) and foundation (`foundationL`{.Agda}), both inherited from the hierarchy through the transitivity of the constructible sets. Its existence axioms (`hasEmptyL`{.Agda}, `hasPairL`{.Agda}, `hasUnionL`{.Agda}) have a common shape. The set sought is definable over a stage (`pair∈𝒟ₒ`{.Agda}, `∅∈𝒟ₒ`{.Agda}, `defSet≡`{.Agda}), the stage is found as a sheaf existential (`isL-directed`{.Agda}), and `mere→uniqueL`{.Agda} turns the sheaf existential of a realizer into unique existence. Thus the constructible universe proves these axioms in the logic of null propositions, with no excluded middle in the metatheory.
<!--zh-->
## 小结

可构造宇宙满足外延性 (`extensionalL`{.Agda}) 与基础公理 (`foundationL`{.Agda})，二者都通过可构造集合的传递性继承自累积层级。它的存在性公理 (`hasEmptyL`{.Agda}、`hasPairL`{.Agda}、`hasUnionL`{.Agda}) 有共同的形状：所求的集合在某一[层]{.term-ref #stage}上可定义 (`pair∈𝒟ₒ`{.Agda}、`∅∈𝒟ₒ`{.Agda}、`defSet≡`{.Agda})，这个[层]{.term-ref #stage}以层化存在量化的形式找到 (`isL-directed`{.Agda})，而 `mere→uniqueL`{.Agda} 把实现者的层化存在量化变成唯一存在。因此可构造宇宙在零化命题的逻辑中证明这些公理，元理论中没有排中律。
<!--ja-->
## まとめ

構成可能宇宙は外延性 (`extensionalL`{.Agda}) と基礎の公理 (`foundationL`{.Agda}) を満たし、どちらも構成可能集合の推移性を通して累積階層から受け継がれる。存在公理 (`hasEmptyL`{.Agda}、`hasPairL`{.Agda}、`hasUnionL`{.Agda}) は共通の形をもつ。求める集合はある段階の上で定義可能であり (`pair∈𝒟ₒ`{.Agda}、`∅∈𝒟ₒ`{.Agda}、`defSet≡`{.Agda})、その段階は層化存在量化として見つかり (`isL-directed`{.Agda})、`mere→uniqueL`{.Agda} が実現者の層化存在量化を一意存在に変える。したがって構成可能宇宙は、メタ理論に排中律をもたずに、零化命題の論理の中でこれらの公理を証明する。
<!--/-->
