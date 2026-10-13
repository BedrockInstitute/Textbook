```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The numeral chain
<!--zh-->
# 数码链
<!--ja-->
# 数項列
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter builds the chain of natural numbers `numeralL`{.Agda} inside the constructible universe from the model's own empty set, pairs and unions. It proves that the underlying set of each constructible numeral is the numeral of the hierarchy (`numeralL-fst`{.Agda}), and that the members of the successor numeral are exactly the members of the previous one together with that numeral itself (`numeralL-suc`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章在可构造宇宙内部，用该模型自身的空集、配对与并集构造自然数链 `numeralL`{.Agda}。本章证明每个可构造数码的[底层]{.gloss}集合就是累积层级中对应的数码 (`numeralL-fst`{.Agda})，并证明后继数码的成员恰是前一个数码的成员再加上该数码本身 (`numeralL-suc`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は構成可能宇宙の内部で、このモデル自身の空集合、対、和集合から自然数の鎖 `numeralL`{.Agda} を構成する。各構成可能な数項の基礎となる集合が累積階層の対応する数項であること (`numeralL-fst`{.Agda}) と、後者の数項の成員がちょうど前の数項の成員とその数項自身であること (`numeralL-suc`{.Agda}) を示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Axioms.Numerals {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯; rec♯; map♯; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; sep; 𝒮̃ᵥ; extensionality; Path♯ )
open import V.Constructions {ℓ} Ω♯r
  using ( ∅-empty; ⁅_,_⁆; pair→; pair←; ⋃_; ⋃→; ⋃←; sucV; ∈sucV→; ∈sucV←; ∈sucV-inl; self∈sucV; #_ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ )
open import L.Axioms.Basic {ℓ} Ω♯r
  using ( hasPairL; hasUnionL; module PairOf; module UnionOf; isL-directed; ∅ʟ )
```

<!--en-->
## Underlying sets of constructible sets

An element of the carrier of `𝒮̃ʟ`{.Agda} is a set of the hierarchy together with a certificate that it is constructible, so every constructible set has an underlying set in `V♯`{.Agda}, read off by `.fst`{.Agda}. The model of `L` provides its own empty set, pairs and unions only through specifications. For pairs, `hasPairL`{.Agda} says that the constructible sets with exactly the two required members form a contractible type, and the description operator `℩`{.Agda} selects its centre. Nothing in this selection says which set of the hierarchy underlies the centre. We open the vocabulary needed to state the answer: the structure of `L`, the membership of the hierarchy, the connectives of null propositions, the types `SetOf`{.Agda} and `℩`{.Agda} of the model, and the named equations `NumeralZero`{.Agda} and `NumeralSuc`{.Agda} of a numeral chain, which the two lemmas on `numeralL`{.Agda} below prove.
<!--zh-->
## 可构造集合的[底层]{.gloss}集合

`𝒮̃ʟ`{.Agda} 的载体元素是[层级]{.term-ref #hierarchy}中的一个集合，连同它可构造的证书，所以每个可构造集合在 `V♯`{.Agda} 中都有[底层]{.gloss}集合，由 `.fst`{.Agda} 读出。`L` 的模型只通过规格提供它自己的空集、配对与并集。以配对为例，`hasPairL`{.Agda} 说：恰以两个给定集合为成员的可构造集合构成一个可缩类型，而描述算子 `℩`{.Agda} 选出它的中心。这一选择并没有说明中心对应[层级]{.term-ref #hierarchy}中的哪个集合。我们打开陈述答案所需的词汇：`L` 的结构、[层级]{.term-ref #hierarchy}的成员关系、零化命题的联结词，模型的类型 `SetOf`{.Agda} 与 `℩`{.Agda}，以及数码链的具名方程 `NumeralZero`{.Agda} 与 `NumeralSuc`{.Agda}，下面关于 `numeralL`{.Agda} 的两条引理证明它们。
<!--ja-->
## 構成可能集合の基礎となる集合

`𝒮̃ʟ`{.Agda} の台の要素は、階層の集合とそれが構成可能である証明書の対であり、したがってすべての構成可能集合は `V♯`{.Agda} に基礎となる集合をもつ。それは `.fst`{.Agda} で読み取られる。`L` のモデルは、自身の空集合、対、和集合を仕様を通してのみ与える。対については、`hasPairL`{.Agda} が、与えられた二つの集合をちょうど成員とする構成可能集合が可縮な型をなすことを述べ、記述演算子 `℩`{.Agda} がその中心を選ぶ。この選択は、中心の基礎となる集合が階層のどの集合であるかを何も語らない。答えを述べるのに必要な語彙、すなわち `L` の構造、階層の所属関係、零化命題の結合子、モデルの型 `SetOf`{.Agda} と `℩`{.Agda}、数項の列についての名前つきの等式 `NumeralZero`{.Agda} と `NumeralSuc`{.Agda} を開く。後の `numeralL`{.Agda} についての二つの補題がこれらを証明する。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ ) renaming ( _∈ˢ_ to _∈_ )
open Connectives {ℓ}

module ModelL = FOL.ZFModel 𝒮̃ʟ sheafTruth
open ModelL using ( SetOf; ℩; NumeralZero; NumeralSuc )
```

<!--en-->
## The successor in the hierarchy

The von Neumann successor of a set `x`{.Agda} is `x ∪ {x}`. The hierarchy has it as `sucV x`{.Agda}. The model of `L` has only pairs and unions, so it forms the successor as the union of the pair of `x`{.Agda} and the pair `⁅ x , x ⁆`{.Agda}, which is the singleton of `x`{.Agda}. Before the model enters, we check in the hierarchy that this union is the successor.

**Lemma** (`unionPair≡suc`{.Agda}) For every `x : V♯`{.Agda}, the union of `⁅ x , ⁅ x , x ⁆ ⁆`{.Agda} equals `sucV x`{.Agda}. By extensionality, it suffices to prove the two inclusions `to`{.Agda} and `from`{.Agda}.
<!--zh-->
## [层级]{.term-ref #hierarchy}中的后继

集合 `x`{.Agda} 的冯·诺伊曼后继是 `x ∪ {x}`。[层级]{.term-ref #hierarchy}中它是 `sucV x`{.Agda}。`L` 的模型只有配对与并集，所以它把后继形成为 `x`{.Agda} 与 `⁅ x , x ⁆`{.Agda} 这两个配对的并，而后者就是 `x`{.Agda} 的单元素集。在模型出场之前，我们先在[层级]{.term-ref #hierarchy}中验证这个并集就是后继。

**引理** (`unionPair≡suc`{.Agda}) 对每个 `x : V♯`{.Agda}，`⁅ x , ⁅ x , x ⁆ ⁆`{.Agda} 的并等于 `sucV x`{.Agda}。由外延性，只需证明两个包含关系 `to`{.Agda} 与 `from`{.Agda}。
<!--ja-->
## 階層における後者

集合 `x`{.Agda} のフォン・ノイマンの後者は `x ∪ {x}` である。階層ではそれは `sucV x`{.Agda} である。`L` のモデルには対と和集合しかないので、後者は `x`{.Agda} と `⁅ x , x ⁆`{.Agda} の二つの対の和集合として作られ、`⁅ x , x ⁆`{.Agda} は `x`{.Agda} の一元集合である。モデルを登場させる前に、この和集合が後者であることを階層の中で確かめる。

**補題** (`unionPair≡suc`{.Agda}) 任意の `x : V♯`{.Agda} に対して、`⁅ x , ⁅ x , x ⁆ ⁆`{.Agda} の和集合は `sucV x`{.Agda} に等しい。外延性により、二つの包含 `to`{.Agda} と `from`{.Agda} を示せばよい。
<!--/-->

```agda
private
  unionPair≡suc : (x : V♯) → ⋃ ⁅ x , ⁅ x , x ⁆ ⁆ ≡ sucV x
  unionPair≡suc x = extensionality _ _ to from
    where
```

<!--en-->
**Proof** For `to`{.Agda}, let `z`{.Agda} be a member of the union, given by `h`{.Agda}. Unfolding the union with `⋃→`{.Agda} produces a witness `y`{.Agda} that belongs to `⁅ x , ⁅ x , x ⁆ ⁆`{.Agda} and contains `z`{.Agda}. The goal, membership in `sucV x`{.Agda}, is a null proposition, so `rec♯`{.Agda} lets us work with the witness itself. The analysis of the witness is the local function `step`{.Agda}.
<!--zh-->
**证明** 对 `to`{.Agda}，设 `z`{.Agda} 是并集的成员，由 `h`{.Agda} 给出。用 `⋃→`{.Agda} 展开并集，得到见证 `y`{.Agda}，它属于 `⁅ x , ⁅ x , x ⁆ ⁆`{.Agda} 且包含 `z`{.Agda}。目标，即属于 `sucV x`{.Agda}，是零化命题，所以 `rec♯`{.Agda} 允许我们直接使用见证本身。对见证的分析由局部函数 `step`{.Agda} 完成。
<!--ja-->
**証明** `to`{.Agda} については、`z`{.Agda} を和集合の成員とし、それが `h`{.Agda} で与えられるとする。`⋃→`{.Agda} で和集合を展開すると、`⁅ x , ⁅ x , x ⁆ ⁆`{.Agda} に属し `z`{.Agda} を含む証人 `y`{.Agda} が得られる。目標、すなわち `sucV x`{.Agda} への所属は零化命題なので、`rec♯`{.Agda} により証人そのものを使える。証人の分析は局所関数 `step`{.Agda} が行う。
<!--/-->

```agda
    to : (z : V♯) → z ∈ᵗ ⋃ ⁅ x , ⁅ x , x ⁆ ⁆ → z ∈ᵗ sucV x
    to z h = rec♯ ((z ∈ sucV x) .fst) ((z ∈ sucV x) .snd) step (⋃→ h)
      where
```

<!--en-->
The function `step`{.Agda} takes a witness `y`{.Agda} with its membership proofs and returns membership of `z`{.Agda} in the successor.
<!--zh-->
函数 `step`{.Agda} 接受见证 `y`{.Agda} 及其成员关系的证明，返回 `z`{.Agda} 属于后继。
<!--ja-->
関数 `step`{.Agda} は証人 `y`{.Agda} とその所属の証明を受け取り、`z`{.Agda} が後者に属することを返す。
<!--/-->

```agda
      step : Σ[ y ∶ V♯ ] ((y ∈ᵗ ⁅ x , ⁅ x , x ⁆ ⁆) × (z ∈ᵗ y)) → z ∈ᵗ sucV x
```

<!--en-->
By `pair→`{.Agda}, the witness `y`{.Agda} is either `x`{.Agda} or the pair `⁅ x , x ⁆`{.Agda}. If `y`{.Agda} equals `x`{.Agda}, then `z`{.Agda} belongs to `x`{.Agda}, and `∈sucV-inl`{.Agda} places it in the successor.
<!--zh-->
由 `pair→`{.Agda}，见证 `y`{.Agda} 要么是 `x`{.Agda}，要么是配对 `⁅ x , x ⁆`{.Agda}。若 `y`{.Agda} 等于 `x`{.Agda}，则 `z`{.Agda} 属于 `x`{.Agda}，由 `∈sucV-inl`{.Agda} 它属于后继。
<!--ja-->
`pair→`{.Agda} により、証人 `y`{.Agda} は `x`{.Agda} か対 `⁅ x , x ⁆`{.Agda} のいずれかである。`y`{.Agda} が `x`{.Agda} に等しければ、`z`{.Agda} は `x`{.Agda} に属し、`∈sucV-inl`{.Agda} により後者に属する。
<!--/-->

```agda
      step (y , y∈ , z∈y) = rec♯ ((z ∈ sucV x) .fst) ((z ∈ sucV x) .snd)
        (⊎-rec (λ y≡x → ∈sucV-inl (subst (z ∈ᵗ_) y≡x z∈y))
```

<!--en-->
If `y`{.Agda} is `⁅ x , x ⁆`{.Agda}, then `pair→`{.Agda} applies again: either component of the pair is `x`{.Agda}, so `z`{.Agda} equals `x`{.Agda} in both cases, and `self∈sucV`{.Agda} says that `x`{.Agda} belongs to its own successor.
<!--zh-->
若 `y`{.Agda} 是 `⁅ x , x ⁆`{.Agda}，则再次使用 `pair→`{.Agda}：配对的两个分量都是 `x`{.Agda}，所以两种情形下 `z`{.Agda} 都等于 `x`{.Agda}，而 `self∈sucV`{.Agda} 说明 `x`{.Agda} 属于它自己的后继。
<!--ja-->
`y`{.Agda} が `⁅ x , x ⁆`{.Agda} であれば、`pair→`{.Agda} をもう一度使う。対の二つの成分はどちらも `x`{.Agda} なので、どちらの場合も `z`{.Agda} は `x`{.Agda} に等しく、`self∈sucV`{.Agda} が `x`{.Agda} は自分自身の後者に属することを述べる。
<!--/-->

```agda
               (λ y≡xx → rec♯ ((z ∈ sucV x) .fst) ((z ∈ sucV x) .snd)
                  (⊎-rec (λ z≡x → subst (_∈ᵗ sucV x) (sym z≡x) (self∈sucV x))
                         (λ z≡x → subst (_∈ᵗ sucV x) (sym z≡x) (self∈sucV x)))
                  (pair→ (subst (z ∈ᵗ_) y≡xx z∈y))))
```

<!--en-->
The outer case split is `pair→`{.Agda} applied to the membership of `y`{.Agda}.
<!--zh-->
外层的分情形就是对 `y`{.Agda} 的成员关系应用 `pair→`{.Agda}。
<!--ja-->
外側の場合分けは、`y`{.Agda} の所属に `pair→`{.Agda} を適用したものである。
<!--/-->

```agda
        (pair→ y∈)
```

<!--en-->
For `from`{.Agda}, let `z`{.Agda} be a member of `sucV x`{.Agda}. By `∈sucV→`{.Agda}, either `z`{.Agda} belongs to `x`{.Agda} or it equals `x`{.Agda}. In the first case, take the witness `x`{.Agda}, which is a member of the outer pair by its first component. In the second case, take the witness `⁅ x , x ⁆`{.Agda}, which is a member of the outer pair by its second component and contains `z`{.Agda} by its first. Either way `⋃←`{.Agda} gives membership in the union.
<!--zh-->
对 `from`{.Agda}，设 `z`{.Agda} 属于 `sucV x`{.Agda}。由 `∈sucV→`{.Agda}，`z`{.Agda} 要么属于 `x`{.Agda}，要么等于 `x`{.Agda}。第一种情形取见证 `x`{.Agda}，它由第一个分量属于外层配对。第二种情形取见证 `⁅ x , x ⁆`{.Agda}，它由第二个分量属于外层配对，并由第一个分量包含 `z`{.Agda}。两种情形下 `⋃←`{.Agda} 都给出属于并集。
<!--ja-->
`from`{.Agda} については、`z`{.Agda} を `sucV x`{.Agda} の成員とする。`∈sucV→`{.Agda} により、`z`{.Agda} は `x`{.Agda} に属するか `x`{.Agda} に等しい。第一の場合は証人 `x`{.Agda} をとる。これは第一成分により外側の対に属する。第二の場合は証人 `⁅ x , x ⁆`{.Agda} をとる。これは第二成分により外側の対に属し、第一成分により `z`{.Agda} を含む。どちらの場合も `⋃←`{.Agda} が和集合への所属を与える。
<!--/-->

```agda
    from : (z : V♯) → z ∈ᵗ sucV x → z ∈ᵗ ⋃ ⁅ x , ⁅ x , x ⁆ ⁆
    from z h = rec♯ ((z ∈ ⋃ ⁅ x , ⁅ x , x ⁆ ⁆) .fst) ((z ∈ ⋃ ⁅ x , ⁅ x , x ⁆ ⁆) .snd)
      (⊎-rec (λ z∈x → ⋃← ∣ x , (pair← ∣ inl refl ∣♯ , z∈x) ∣♯)
             (λ z≡x → ⋃← ∣ ⁅ x , x ⁆ , (pair← ∣ inr refl ∣♯ , pair← ∣ inl z≡x ∣♯) ∣♯))
      (∈sucV→ h)
```

<!--en-->
## The model's pairs, unions and successor

The operations of `L` are the centres chosen by `℩`{.Agda}. For constructible sets `a`{.Agda} and `b`{.Agda}, `pairʟ a b`{.Agda} is the centre of `hasPairL a b`{.Agda}, and `unionʟ a`{.Agda} is the centre of `hasUnionL a`{.Agda}. All of them are declared `opaque`: later reasoning reads them through their specifications and through the equations of the next section, never through the selection. The block that begins here also holds the numeral chain, so the declarations that follow stay inside it.

**Construction** (`pairʟ`{.Agda}) The pair of `a`{.Agda} and `b`{.Agda} in `L`.
<!--zh-->
## 模型的配对、并集与后继

`L` 的运算是由 `℩`{.Agda} 选出的中心。对可构造集合 `a`{.Agda} 与 `b`{.Agda}，`pairʟ a b`{.Agda} 是 `hasPairL a b`{.Agda} 的中心，`unionʟ a`{.Agda} 是 `hasUnionL a`{.Agda} 的中心。它们全部声明为 `opaque`：之后的推理只通过规格和下一节的等式读取它们，而不通过这一选择。从这里开始的块也包含数码链，所以随后的声明都留在其中。

**构造** (`pairʟ`{.Agda}) `L` 中 `a`{.Agda} 与 `b`{.Agda} 的配对。
<!--ja-->
## モデルの対、和集合、後者

`L` の演算は、`℩`{.Agda} が選ぶ中心である。構成可能集合 `a`{.Agda} と `b`{.Agda} に対し、`pairʟ a b`{.Agda} は `hasPairL a b`{.Agda} の中心であり、`unionʟ a`{.Agda} は `hasUnionL a`{.Agda} の中心である。これらはすべて `opaque` として宣言される。以降の推論は、これらを仕様と次の節の等式を通して読み、選択そのものを通しては読まない。ここから始まるブロックには数項列も含まれるので、続く宣言はその中にとどまる。

**構成** (`pairʟ`{.Agda}) `L` における `a`{.Agda} と `b`{.Agda} の対。
<!--/-->

```agda
opaque
  pairʟ : S → S → S
  pairʟ a b = ℩ (hasPairL a b)
```

<!--en-->
**Construction** (`unionʟ`{.Agda}) The union of `a`{.Agda} in `L`.
<!--zh-->
**构造** (`unionʟ`{.Agda}) `L` 中 `a`{.Agda} 的并集。
<!--ja-->
**構成** (`unionʟ`{.Agda}) `L` における `a`{.Agda} の和集合。
<!--/-->

```agda
  unionʟ : S → S
  unionʟ a = ℩ (hasUnionL a)
```

<!--en-->
**Construction** (`sucʟ`{.Agda}) The successor of `a`{.Agda} in `L` is the union of the pair of `a`{.Agda} and the pair `pairʟ a a`{.Agda}. In the hierarchy this is the set `unionPair≡suc`{.Agda} computes.
<!--zh-->
**构造** (`sucʟ`{.Agda}) `L` 中 `a`{.Agda} 的后继，是 `a`{.Agda} 与配对 `pairʟ a a`{.Agda} 的配对的并集。在[层级]{.term-ref #hierarchy}中这就是 `unionPair≡suc`{.Agda} 所计算的集合。
<!--ja-->
**構成** (`sucʟ`{.Agda}) `L` における `a`{.Agda} の後者は、`a`{.Agda} と対 `pairʟ a a`{.Agda} の対の和集合である。階層ではこれは `unionPair≡suc`{.Agda} が計算する集合である。
<!--/-->

```agda
  sucʟ : S → S
  sucʟ a = unionʟ (pairʟ a (pairʟ a a))
```

<!--en-->
## Projection equations

We compare each operation with its counterpart in the hierarchy through the underlying set. The centre of a contractible type is related to any realizer by a path, so it suffices to build a realizer whose underlying set is known and to apply the contraction. The realizer for a pair, `PairOf.mkPair`{.Agda}, needs a stage that contains both underlying sets. Such a stage is available only under a sheaf existential, and `isL-directed`{.Agda} supplies it in that form. The goal of the comparison is an equation in `V♯`{.Agda}, which is a null proposition by `sep`{.Agda}, so `rec♯`{.Agda} can open the stage.

**Lemma** (`pairʟ-fst`{.Agda}) The underlying set of `pairʟ a b`{.Agda} is the pair of the underlying sets of `a`{.Agda} and `b`{.Agda}.
<!--zh-->
## 投影等式

我们通过[底层]{.gloss}集合，把每个运算与[层级]{.term-ref #hierarchy}中对应的运算相比较。可缩类型的中心与任何实现者之间都有路径，所以只需构造一个[底层]{.gloss}集合已知的实现者，再应用收缩。配对的实现者 `PairOf.mkPair`{.Agda} 需要一个同时包含两个[底层]{.gloss}集合的[层]{.term-ref #stage}。这样的[层]{.term-ref #stage}只以层化存在量化的形式存在，`isL-directed`{.Agda} 就是这样给出它的。比较的目标是 `V♯`{.Agda} 中的等式，它由 `sep`{.Agda} 成为零化命题，所以 `rec♯`{.Agda} 可以打开这个[层]{.term-ref #stage}。

**引理** (`pairʟ-fst`{.Agda}) `pairʟ a b`{.Agda} 的[底层]{.gloss}集合是 `a`{.Agda} 与 `b`{.Agda} 的[底层]{.gloss}集合的配对。
<!--ja-->
## 射影の等式

各演算を、基礎となる集合を通して階層の対応する演算と比較する。可縮な型の中心は、任意の実現者とパスで結ばれる。したがって、基礎となる集合が分かっている実現者を作り、収縮を適用すればよい。対の実現者 `PairOf.mkPair`{.Agda} には、二つの基礎となる集合をともに含む段階が必要である。そのような段階は層化存在量化の形でしか得られず、`isL-directed`{.Agda} はその形で与える。比較の目標は `V♯`{.Agda} の等式であり、それは `sep`{.Agda} により零化命題になるので、`rec♯`{.Agda} でこの段階を開ける。

**補題** (`pairʟ-fst`{.Agda}) `pairʟ a b`{.Agda} の基礎となる集合は、`a`{.Agda} と `b`{.Agda} の基礎となる集合の対である。
<!--/-->

```agda
  pairʟ-fst : (a b : S) → (pairʟ a b) .fst ≡ ⁅ a .fst , b .fst ⁆
```

<!--en-->
**Proof** Apply `rec♯`{.Agda} with the nullness of the path type, `λ P d f → sep P d _ _ f`{.Agda}, to the stage data from `isL-directed`{.Agda}.
<!--zh-->
**证明** 对来自 `isL-directed`{.Agda} 的[层]{.term-ref #stage}数据应用 `rec♯`{.Agda}，其零化性取路径类型的零化性 `λ P d f → sep P d _ _ f`{.Agda}。
<!--ja-->
**証明** `isL-directed`{.Agda} が与える段階のデータに、パス型の零化性 `λ P d f → sep P d _ _ f`{.Agda} とともに `rec♯`{.Agda} を適用する。
<!--/-->

```agda
  pairʟ-fst a b = rec♯ (Path♯ ((pairʟ a b) .fst) ⁅ a .fst , b .fst ⁆)
    (λ P d f → sep P d _ _ f)
```

<!--en-->
Given a stage `t`{.Agda}, `PairOf.mkPair`{.Agda} builds from its components a realizer of the specification. The contraction `hasPairL a b .snd`{.Agda} sends this realizer to a path from the centre to it. Applying the function that takes the underlying set of the first component of an element of `SetOf`{.Agda} turns that path into the required equation, because the underlying set of the explicit realizer is exactly the pair in the hierarchy.
<!--zh-->
给定[层]{.term-ref #stage} `t`{.Agda}，`PairOf.mkPair`{.Agda} 由它的各分量构造规格的一个实现者。收缩 `hasPairL a b .snd`{.Agda} 把这个实现者送到一条从中心到它的路径。再应用「取 `SetOf`{.Agda} 的元素的第一分量的[底层]{.gloss}集合」这一函数，路径就变成所需的等式，因为这个显式实现者的[底层]{.gloss}集合恰是[层级]{.term-ref #hierarchy}中的那个配对。
<!--ja-->
段階 `t`{.Agda} が与えられると、`PairOf.mkPair`{.Agda} がその成分から仕様の実現者を作る。収縮 `hasPairL a b .snd`{.Agda} はこの実現者を、中心からそれへのパスに送る。`SetOf`{.Agda} の要素の第一成分の基礎となる集合を取る関数をこのパスに適用すると、求める等式が得られる。明示的な実現者の基礎となる集合は、階層の対そのものだからである。
<!--/-->

```agda
    (λ t → cong (λ (e : SetOf (PairOf.Q a b)) → (e .fst) .fst)
             (hasPairL a b .snd (PairOf.mkPair a b (t .fst) (t .snd .fst)
                                   (t .snd .snd .fst) (t .snd .snd .snd))))
```

<!--en-->
The stage data come from `isL-directed`{.Agda}, applied to `a`{.Agda} and `b`{.Agda} with their constructibility.
<!--zh-->
[层]{.term-ref #stage}数据来自对 `a`{.Agda}、`b`{.Agda} 及其可构造性应用 `isL-directed`{.Agda}。
<!--ja-->
段階のデータは、`a`{.Agda} と `b`{.Agda} とその構成可能性に `isL-directed`{.Agda} を適用して得られる。
<!--/-->

```agda
    (isL-directed (a .fst) (b .fst) (a .snd) (b .snd))
```

<!--en-->
**Lemma** (`unionʟ-fst`{.Agda}) The underlying set of `unionʟ a`{.Agda} is the union of the underlying set of `a`{.Agda}.
<!--zh-->
**引理** (`unionʟ-fst`{.Agda}) `unionʟ a`{.Agda} 的[底层]{.gloss}集合是 `a`{.Agda} 的[底层]{.gloss}集合的并集。
<!--ja-->
**補題** (`unionʟ-fst`{.Agda}) `unionʟ a`{.Agda} の基礎となる集合は、`a`{.Agda} の基礎となる集合の和集合である。
<!--/-->

```agda
  unionʟ-fst : (a : S) → (unionʟ a) .fst ≡ ⋃ (a .fst)
```

<!--en-->
**Proof** The argument has the same shape as for pairs, with one input fewer. The realizer `UnionOf.mkUnion`{.Agda} needs only a stage containing the underlying set of `a`{.Agda}, and the certificate `a .snd`{.Agda} is already such stage data, so it is eliminated directly.
<!--zh-->
**证明** 论证与配对的情形形状相同，只是少一个输入。实现者 `UnionOf.mkUnion`{.Agda} 只需要一个包含 `a`{.Agda} 的[底层]{.gloss}集合的[层]{.term-ref #stage}，而证书 `a .snd`{.Agda} 本身就是这样的[层]{.term-ref #stage}数据，所以直接消去它。
<!--ja-->
**証明** 論法は対の場合と同じ形で、入力が一つ少ない。実現者 `UnionOf.mkUnion`{.Agda} に必要なのは `a`{.Agda} の基礎となる集合を含む段階だけであり、証明書 `a .snd`{.Agda} がすでにそのような段階のデータなので、それを直接消去する。
<!--/-->

```agda
  unionʟ-fst a = rec♯ (Path♯ ((unionʟ a) .fst) (⋃ (a .fst)))
    (λ P d f → sep P d _ _ f)
    (λ t → cong (λ (e : SetOf (UnionOf.Q a)) → (e .fst) .fst)
             (hasUnionL a .snd (UnionOf.mkUnion a (t .fst) (t .snd .fst) (t .snd .snd))))
    (a .snd)
```

<!--en-->
**Lemma** (`sucʟ-fst`{.Agda}) The underlying set of `sucʟ a`{.Agda} is `sucV (a .fst)`{.Agda}.
<!--zh-->
**引理** (`sucʟ-fst`{.Agda}) `sucʟ a`{.Agda} 的[底层]{.gloss}集合是 `sucV (a .fst)`{.Agda}。
<!--ja-->
**補題** (`sucʟ-fst`{.Agda}) `sucʟ a`{.Agda} の基礎となる集合は `sucV (a .fst)`{.Agda} である。
<!--/-->

```agda
  sucʟ-fst : (a : S) → (sucʟ a) .fst ≡ sucV (a .fst)
```

<!--en-->
**Proof** The equations above are composed from the outside in. First, `unionʟ-fst`{.Agda} replaces the outer union by the union in the hierarchy. Next, `pairʟ-fst`{.Agda} at the outer pair, transported by `⋃_`{.Agda}, rewrites the underlying set of that pair. Then `pairʟ-fst`{.Agda} at the inner pair rewrites the second component. What remains is the union of the pair of `a .fst`{.Agda} and its singleton, which `unionPair≡suc`{.Agda} identifies with the successor.
<!--zh-->
**证明** 上面的等式由外向内复合。首先，`unionʟ-fst`{.Agda} 把外层的并集换成[层级]{.term-ref #hierarchy}中的并集。其次，在外层配对处使用 `pairʟ-fst`{.Agda}，并用 `⋃_`{.Agda} 搬运，改写该配对的[底层]{.gloss}集合。再次，在内层配对处使用 `pairʟ-fst`{.Agda}，改写第二个分量。剩下的是 `a .fst`{.Agda} 与其单元素集的配对的并集，由 `unionPair≡suc`{.Agda} 把它等同于后继。
<!--ja-->
**証明** 上の等式を外側から内側へ合成する。まず `unionʟ-fst`{.Agda} が外側の和集合を階層の和集合に置き換える。次に、外側の対での `pairʟ-fst`{.Agda} を `⋃_`{.Agda} で運び、その対の基礎となる集合を書き換える。続いて、内側の対での `pairʟ-fst`{.Agda} が第二成分を書き換える。残るのは `a .fst`{.Agda} とその一元集合の対の和集合であり、`unionPair≡suc`{.Agda} がそれを後者と同一視する。
<!--/-->

```agda
  sucʟ-fst a =
      unionʟ-fst (pairʟ a (pairʟ a a))
    ∙ cong ⋃_ (pairʟ-fst a (pairʟ a a))
    ∙ cong (λ w → ⋃ ⁅ a .fst , w ⁆) (pairʟ-fst a a)
    ∙ unionPair≡suc (a .fst)
```

<!--en-->
## The numeral chain

The numerals of `L` are defined by recursion, starting at the empty set `∅ʟ`{.Agda} of the model and applying `sucʟ`{.Agda}. Each stage is an element of `S`{.Agda}, so it comes with its constructibility certificate.

**Construction** (`numeralL`{.Agda}) The chain `numeralL`{.Agda} sends zero to `∅ʟ`{.Agda} and `suc n`{.Agda} to the successor of `numeralL n`{.Agda}.
<!--zh-->
## 数码链

`L` 的数码由递归定义：从模型的空集 `∅ʟ`{.Agda} 出发，反复应用 `sucʟ`{.Agda}。每一步都是 `S`{.Agda} 的元素，所以都带有可构造性的证书。

**构造** (`numeralL`{.Agda}) 链 `numeralL`{.Agda} 把零送到 `∅ʟ`{.Agda}，把 `suc n`{.Agda} 送到 `numeralL n`{.Agda} 的后继。
<!--ja-->
## 数項列

`L` の数項は再帰で定義される。モデルの空集合 `∅ʟ`{.Agda} から出発し、`sucʟ`{.Agda} を繰り返し適用する。各段階は `S`{.Agda} の要素なので、構成可能性の証明書を伴う。

**構成** (`numeralL`{.Agda}) 鎖 `numeralL`{.Agda} は零を `∅ʟ`{.Agda} に、`suc n`{.Agda} を `numeralL n`{.Agda} の後者に送る。
<!--/-->

```agda
  numeralL : ℕ → S
  numeralL 0       = ∅ʟ
  numeralL (suc n) = sucʟ (numeralL n)
```

<!--en-->
**Lemma** (`numeralL-fst`{.Agda}) The underlying set of `numeralL n`{.Agda} is the numeral `# n`{.Agda} of the hierarchy. This is the statement that the chain of `L` projects onto the chain of the hierarchy, which is exactly what `ω`{.Agda} collects.
<!--zh-->
**引理** (`numeralL-fst`{.Agda}) `numeralL n`{.Agda} 的[底层]{.gloss}集合是[层级]{.term-ref #hierarchy}中的数码 `# n`{.Agda}。这说明 `L` 的链投影到[层级]{.term-ref #hierarchy}的链上，而[层级]{.term-ref #hierarchy}的链正是 `ω`{.Agda} 所收集的。
<!--ja-->
**補題** (`numeralL-fst`{.Agda}) `numeralL n`{.Agda} の基礎となる集合は、階層の数項 `# n`{.Agda} である。これは `L` の鎖が階層の鎖に射影されることを述べており、階層の鎖はまさに `ω`{.Agda} が集めるものである。
<!--/-->

```agda
  numeralL-fst : (n : ℕ) → (numeralL n) .fst ≡ # n
```

<!--en-->
**Proof** By induction on `n`{.Agda}. At zero, both sides are the empty set of the hierarchy, so the path is `refl`{.Agda}. At `suc n`{.Agda}, `sucʟ-fst`{.Agda} replaces the underlying set of the successor by `sucV`{.Agda} of the underlying set of `numeralL n`{.Agda}, and `cong sucV`{.Agda} applies the induction hypothesis under `sucV`{.Agda}.
<!--zh-->
**证明** 对 `n`{.Agda} 归纳。在零处，两边都是[层级]{.term-ref #hierarchy}的空集，所以路径是 `refl`{.Agda}。在 `suc n`{.Agda} 处，`sucʟ-fst`{.Agda} 把后继的[底层]{.gloss}集合换成 `numeralL n`{.Agda} 的[底层]{.gloss}集合的 `sucV`{.Agda}，`cong sucV`{.Agda} 再在 `sucV`{.Agda} 之下应用归纳假设。
<!--ja-->
**証明** `n`{.Agda} についての帰納法による。零では、両辺とも階層の空集合なので、パスは `refl`{.Agda} である。`suc n`{.Agda} では、`sucʟ-fst`{.Agda} が後者の基礎となる集合を `numeralL n`{.Agda} の基礎となる集合の `sucV`{.Agda} に置き換え、`cong sucV`{.Agda} が帰納法の仮定を `sucV`{.Agda} の下に適用する。
<!--/-->

```agda
  numeralL-fst 0       = refl
  numeralL-fst (suc n) = sucʟ-fst (numeralL n) ∙ cong sucV (numeralL-fst n)
```

<!--en-->
## Membership in a numeral

The projection equation gives the members of each numeral in terms of the hierarchy. The zeroth numeral has none. The members of the successor are those of the previous numeral and that numeral itself, combined by the disjunction `∨̃`{.Agda} of null propositions, with equality `≈ˢ`{.Agda} of the structure `𝒮̃ʟ`{.Agda} for the second alternative. These two statements are what the axiom of infinity needs.

**Lemma** (`numeralL-zero`{.Agda}) No constructible set belongs to `numeralL zero`{.Agda}. A membership would give, through `numeralL-fst`{.Agda}, a member of the empty set of the hierarchy, which `∅-empty`{.Agda} refutes.
<!--zh-->
## 数码中的成员关系

投影等式把每个数码的成员用[层级]{.term-ref #hierarchy}来刻画。零号数码没有成员。后继的成员，是前一个数码的成员加上该数码本身，二者由零化命题的析取 `∨̃`{.Agda} 合并，第二个选项用结构 `𝒮̃ʟ`{.Agda} 的等词 `≈ˢ`{.Agda}。无穷公理需要的就是这两个陈述。

**引理** (`numeralL-zero`{.Agda}) 没有可构造集合属于 `numeralL zero`{.Agda}。一个成员关系会经 `numeralL-fst`{.Agda} 给出[层级]{.term-ref #hierarchy}空集的一个成员，而 `∅-empty`{.Agda} 反驳了它。
<!--ja-->
## 数項の成員

射影の等式により、各数項の成員が階層によって記述される。零番目の数項には成員がない。後者の成員は、前の数項の成員とその数項自身であり、両者は零化命題の論理和 `∨̃`{.Agda} で結ばれ、第二の選択肢には構造 `𝒮̃ʟ`{.Agda} の等号 `≈ˢ`{.Agda} を用いる。無限公理が必要とするのは、この二つの主張である。

**補題** (`numeralL-zero`{.Agda}) どの構成可能集合も `numeralL zero`{.Agda} に属さない。所属があれば `numeralL-fst`{.Agda} を通して階層の空集合の成員が得られるが、`∅-empty`{.Agda} がそれを反駁する。
<!--/-->

```agda
numeralL-zero : NumeralZero numeralL
numeralL-zero z h = ∅-empty (z .fst) (subst (z .fst ∈ᵗ_) (numeralL-fst zero) h)
```

<!--en-->
**Lemma** (`numeralL-suc`{.Agda}) For every `n`{.Agda} and `z`{.Agda}, membership of `z`{.Agda} in `numeralL (suc n)`{.Agda} is logically equivalent to the disjunction of membership in `numeralL n`{.Agda} and equality with `numeralL n`{.Agda}. The statement is a pair of implications, forward and backward.
<!--zh-->
**引理** (`numeralL-suc`{.Agda}) 对每个 `n`{.Agda} 与 `z`{.Agda}，`z`{.Agda} 属于 `numeralL (suc n)`{.Agda}，逻辑等价于 `z`{.Agda} 属于 `numeralL n`{.Agda} 或等于 `numeralL n`{.Agda}。陈述是一对蕴含，一正一反。
<!--ja-->
**補題** (`numeralL-suc`{.Agda}) 任意の `n`{.Agda} と `z`{.Agda} について、`z`{.Agda} が `numeralL (suc n)`{.Agda} に属することは、`z`{.Agda} が `numeralL n`{.Agda} に属するか `numeralL n`{.Agda} に等しいことと論理的に同値である。主張は順方向と逆方向の二つの含意の対である。
<!--/-->

```agda
numeralL-suc : NumeralSuc numeralL
```

<!--en-->
**Proof** Both directions pass through the hierarchy. We abbreviate by `e`{.Agda} the equation `numeralL-fst n`{.Agda}.
<!--zh-->
**证明** 两个方向都经过[层级]{.term-ref #hierarchy}。我们用 `e`{.Agda} 简记等式 `numeralL-fst n`{.Agda}。
<!--ja-->
**証明** 両方向とも階層を通る。等式 `numeralL-fst n`{.Agda} を `e`{.Agda} と略記する。
<!--/-->

```agda
numeralL-suc n z = fwd , bwd
  where
  e : (numeralL n) .fst ≡ # n
  e = numeralL-fst n
```

<!--en-->
For the forward direction, transport the membership along `numeralL-fst (suc n)`{.Agda} into the successor of `# n`{.Agda}, and split it with `∈sucV→`{.Agda}. The two alternatives are membership in `# n`{.Agda} and equality with `# n`{.Agda}. Rewriting along `e`{.Agda}, in the reverse direction, returns them to `numeralL n`{.Agda}, and `map♯`{.Agda} carries the disjunction through the sheaf existential.
<!--zh-->
正向：把成员关系沿 `numeralL-fst (suc n)`{.Agda} 搬运到 `# n`{.Agda} 的后继中，再用 `∈sucV→`{.Agda} 拆开。两个选项是属于 `# n`{.Agda} 与等于 `# n`{.Agda}。沿 `e`{.Agda} 反向改写，把它们带回 `numeralL n`{.Agda}，而 `map♯`{.Agda} 让这个析取穿过层化存在量化。
<!--ja-->
順方向では、所属を `numeralL-fst (suc n)`{.Agda} に沿って `# n`{.Agda} の後者へ運び、`∈sucV→`{.Agda} で分ける。二つの選択肢は `# n`{.Agda} への所属と `# n`{.Agda} との等号である。`e`{.Agda} に沿って逆向きに書き換えるとそれらは `numeralL n`{.Agda} に戻り、`map♯`{.Agda} が論理和を層化存在量化の内側へ通す。
<!--/-->

```agda
  fwd : ⟨ z ∈ˢ numeralL (suc n) ⟩♯ → ⟨ (z ∈ˢ numeralL n) ∨̃ (z ≈ˢ numeralL n) ⟩♯
  fwd h = map♯ (⊎-rec (λ m → inl (subst (z .fst ∈ᵗ_) (sym e) m)) (λ p → inr (p ∙ sym e)))
    (∈sucV→ (subst (z .fst ∈ᵗ_) (numeralL-fst (suc n)) h))
```

<!--en-->
The backward direction is the same argument in the opposite order. Rewrite the two alternatives along `e`{.Agda} into the hierarchy, combine them with `∈sucV←`{.Agda} into membership in the successor of `# n`{.Agda}, and transport back along the reverse of `numeralL-fst (suc n)`{.Agda}.
<!--zh-->
反向是同一论证按相反的顺序进行。沿 `e`{.Agda} 把两个选项改写到[层级]{.term-ref #hierarchy}中，用 `∈sucV←`{.Agda} 合成为属于 `# n`{.Agda} 的后继，再沿 `numeralL-fst (suc n)`{.Agda} 的逆搬运回来。
<!--ja-->
逆方向は同じ論法を逆の順序で行う。二つの選択肢を `e`{.Agda} に沿って階層へ書き換え、`∈sucV←`{.Agda} で `# n`{.Agda} の後者への所属にまとめ、`numeralL-fst (suc n)`{.Agda} の逆に沿って戻す。
<!--/-->

```agda
  bwd : ⟨ (z ∈ˢ numeralL n) ∨̃ (z ≈ˢ numeralL n) ⟩♯ → ⟨ z ∈ˢ numeralL (suc n) ⟩♯
  bwd h = subst (z .fst ∈ᵗ_) (sym (numeralL-fst (suc n)))
    (∈sucV← (map♯ (⊎-rec (λ m → inl (subst (z .fst ∈ᵗ_) e m)) (λ p → inr (p ∙ e))) h))
```
