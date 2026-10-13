```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# An ordinal L-cardinal above every L-cardinal
<!--zh-->
# 任意 L 基数之上的序数 L 基数
<!--ja-->
# 任意の L 基数より大きい順序数 L 基数
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter proves that above every ordinal of the constructible universe there is a cardinal that is also an ordinal (`CardAboveL`{.Agda}), stated with the sheaf existential. In the application the given ordinal is an infinite cardinal, but the proof does not use this. The larger cardinal is built from the Hartogs ordinal of the given one, an ordinal that does not inject into it, by separating the smaller cardinals, and ambient cardinals are transferred to internal ones (`ambient→internal`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.

No choice principle is available, so a set need not be well-ordered, and a larger cardinal cannot be found by well-ordering a power set. Hartogs' construction works for every set. It collects the transitive well-founded relations on the presentation of the set, collapses each of them to an ordinal, and bounds all the collapses by one ordinal. If that ordinal injected into the set, the injection would pull its membership relation back to one of the collected relations, and the bound would contain itself.
<!--zh-->
本章证明：在可构造宇宙中，任何序数之上都有一个同样是序数的基数 (`CardAboveL`{.Agda})，该结论以层化存在量化陈述。在应用中，给定的序数是无穷基数，但证明不用到这一点。较大的基数由给定序数的 Hartogs 序数构造，即不能单射到给定序数中的序数，并通过分离较小的基数得到；累积层级中的基数则被转移为内部的基数 (`ambient→internal`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。

没有选择原理可用，集合不一定能被良序化，所以不能靠给幂集配上良序来找到更大的基数。Hartogs 的构造对每个集合都有效。它收集集合的呈现上的传递良基关系，把每个关系塌缩成序数，再取一个序数作为所有塌缩的上界。若这个序数能单射到该集合中，这个单射就会把它的成员关系拉回成被收集的某个关系，于是这个界会属于它自己。
<!--ja-->
本章は、構成可能宇宙において、任意の順序数の上に、同じく順序数である基数が存在すること (`CardAboveL`{.Agda}) を、層化存在量化で述べて証明する。応用では与えられた順序数は無限基数であるが、証明はこのことを使わない。より大きい基数は、与えられた順序数の Hartogs 順序数、すなわちそれへ単射に入らない順序数から、より小さい基数を分出して作られ、累積階層の基数は内部の基数へ移される (`ambient→internal`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。

選択原理は使えないので、集合が整列可能とは限らず、冪集合を整列して大きい基数を見つけることはできない。Hartogs の構成はすべての集合に対して働く。集合の提示の上の推移的で整礎な関係を集め、それぞれを順序数に崩壊させ、すべての崩壊の上界として一つの順序数をとる。その順序数が集合へ単射に入るなら、その単射は帰属関係を、集められた関係の一つへ引き戻し、上界は自分自身に属することになる。
<!--/-->

```agda
module L.CardinalAbove {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isSheaf; sepSheaf; isSheafΣnull; isSheaf→null; Ω♯; ⟨_⟩♯
        ; null⊥; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯
        ; isIrrefutable; glueSheaf; glueSheaf-β )
open import Base.Resizing using ( module Encoding )
open import Base.InternalClassical using ( hasSize; ∥∥♯-small )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; _∈_; sep; sett; trunc; 𝒮̃ᵥ; ∈-irrefl; foundationV; extensionality; ∈-smallNull )
open import V.Presentation {ℓ} Ω♯r
  using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj; _∈ₛ_; ∈∈ₛ; isSet⟪⟫; isSheaf⟪⟫ )
open import V.Constructions {ℓ} Ω♯r using ( sucV; self∈sucV; separateˢ; separateˢ→; separateˢ← )
open import V.Ordinal {ℓ} Ω♯r
  using ( IsOrd; isTransV; isTransVₚ; nullIsTransV; mem-ord; suc-ord; boundingOrd )
open import V.Ordinal.Linear {ℓ} Ω♯r using ( Tri; ord-tri )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( ordL )
open import L.Cardinal {ℓ} Ω♯r using ( IsCardinalL; _↪_ )
open import L.CantorBernstein {ℓ} Ω♯r using ( readL )
open import L.Mostowski {ℓ} Ω♯r using ( module Mostowski )
open import V.Description using ( stable-small )
```

<!--en-->
## Ambient cardinals

The chapter works in two settings at once. The ambient hierarchy `V♯`{.Agda} carries the structure `𝒮̃ᵥ`{.Agda}, and the constructible universe carries `𝒮̃ʟ`{.Agda}. We open the latter as the module `SL`{.Agda}, so that `SL.S`{.Agda} names the constructible sets, the sets together with a proof that they are constructible. Membership between ambient sets is written `_∈ᵗ_`{.Agda}; it is the underlying type of the null proposition `_∈_`{.Agda}. That being an ordinal is stable (`stableIsOrd`{.Agda}) comes from the module `V.Description.LeastOrdinal`{.Agda} of the chapter on the description principle, applied at `Ω♯r`{.Agda}.
<!--zh-->
## 环境中的基数

本章同时在两个背景下工作。环境层级 `V♯`{.Agda} 带有结构 `𝒮̃ᵥ`{.Agda}，可构造宇宙带有结构 `𝒮̃ʟ`{.Agda}。我们把后者打开为模块 `SL`{.Agda}，于是 `SL.S`{.Agda} 表示可构造集合，即带有可构造性证明的集合。环境集合之间的成员关系写作 `_∈ᵗ_`{.Agda}，它是零化命题 `_∈_`{.Agda} 的底层类型。序数性是稳定的 (`stableIsOrd`{.Agda})，这来自描述原理一章的模块 `V.Description.LeastOrdinal`{.Agda}，在 `Ω♯r`{.Agda} 处应用。
<!--ja-->
## 周囲の階層の基数

本章は二つの場を同時に扱う。周囲の階層 `V♯`{.Agda} は構造 `𝒮̃ᵥ`{.Agda} を、構成可能宇宙は構造 `𝒮̃ʟ`{.Agda} をもつ。構造 `𝒮̃ʟ`{.Agda} をモジュール `SL`{.Agda} として開くことで、`SL.S`{.Agda} は構成可能集合、すなわち構成可能であることの証明を伴う集合を表す。周囲の集合の間の帰属関係は `_∈ᵗ_`{.Agda} と書き、零化命題 `_∈_`{.Agda} の基礎型である。順序数であることが安定であること (`stableIsOrd`{.Agda}) は、記述原理の章のモジュール `V.Description.LeastOrdinal`{.Agda} を `Ω♯r`{.Agda} で適用して得る。
<!--/-->

```agda
module SL = ZFStructure 𝒮̃ʟ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open V.Description.LeastOrdinal {ℓ} Ω♯r using ( stableIsOrd )
```

<!--en-->
Two facts from the Cubical library are used below. An injective function out of a set into a set is an embedding (`injEmbedding`{.Agda}), and an embedding has propositional fibres (`isEmbedding→hasPropFibers`{.Agda}); in the Hartogs argument this makes the fibres of a pulled-back injection propositions. Implicit dependent functions into propositions are again propositions (`isPropImplicitΠ`{.Agda}), which the transitivity law needs in order to be a proposition.
<!--zh-->
下面用到 Cubical 库的两个事实。从集合到集合的单射函数是嵌入 (`injEmbedding`{.Agda})，而嵌入的纤维是命题 (`isEmbedding→hasPropFibers`{.Agda})；在 Hartogs 论证中，拉回所得单射的纤维因此是命题。取值于命题的隐式依值函数仍是命题 (`isPropImplicitΠ`{.Agda})，传递性定律需要它来说明自己是命题。
<!--ja-->
以下では Cubical ライブラリの二つの事実を使う。集合から集合への単射的な関数は埋め込みであり (`injEmbedding`{.Agda})、埋め込みのファイバーは命題である (`isEmbedding→hasPropFibers`{.Agda})。Hartogs の議論では、これにより引き戻される単射のファイバーが命題になる。命題に値をとる暗黙の依存関数もまた命題であり (`isPropImplicitΠ`{.Agda})、推移性の法則が命題であるためにこれが必要である。
<!--/-->

```agda
open import Cubical.Foundations.HLevels using ( isPropImplicitΠ )
open import Cubical.Functions.Embedding using ( isEmbedding; injEmbedding; isEmbedding→hasPropFibers )
```

<!--en-->
**Definition** (`IsCardinal`{.Agda}) An ambient set `κ`{.Agda} is a cardinal when it admits no injection into the presentation of any of its members: for every `δ`{.Agda} with `δ ∈ᵗ κ`{.Agda}, a map `⟪ κ ⟫ ↪ ⟪ δ ⟫`{.Agda} yields a contradiction. The presentation `⟪ κ ⟫`{.Agda} is the small type of members of `κ`{.Agda}, which Ω♯-resizing provides, and `_↪_`{.Agda} is a function together with its ordinary injectivity proof, not a Cubical embedding record. Ordinality is not part of the definition; it is proved separately for the cardinal built below.
<!--zh-->
**定义** (`IsCardinal`{.Agda}) 环境集合 `κ`{.Agda} 是基数，当它不能单射到它的任何元素的呈现之中：对每个满足 `δ ∈ᵗ κ`{.Agda} 的 `δ`{.Agda}，一个映射 `⟪ κ ⟫ ↪ ⟪ δ ⟫`{.Agda} 都会导出矛盾。呈现 `⟪ κ ⟫`{.Agda} 是 `κ`{.Agda} 的元素所成的小类型，由 Ω♯ 降级提供；`_↪_`{.Agda} 是一个函数连同其通常的单射性证明，并不是 Cubical 的嵌入记录。序数性不属于这个定义，对下面构造的基数另行证明。
<!--ja-->
**定義** (`IsCardinal`{.Agda}) 周囲の集合 `κ`{.Agda} が基数であるとは、その任意の要素の提示への単射をもたないことである。`δ ∈ᵗ κ`{.Agda} を満たす各 `δ`{.Agda} について、写像 `⟪ κ ⟫ ↪ ⟪ δ ⟫`{.Agda} は矛盾を導く。提示 `⟪ κ ⟫`{.Agda} は `κ`{.Agda} の要素の小さな型であり、Ω♯ リサイズが与える。`_↪_`{.Agda} は関数と通常の単射性の証明の対であって、Cubical の埋め込みレコードではない。順序数性は定義に含めず、以下で構成する基数について別に証明する。
<!--/-->

```agda
IsCardinal : V♯ → Type (ℓ-suc ℓ)
IsCardinal κ = (δ : V♯) → δ ∈ᵗ κ → (⟪ κ ⟫ ↪ ⟪ δ ⟫ → ⊥₀)
```

<!--en-->
**Lemma** (`comp-inj`{.Agda}) Injections compose. The composite of `f`{.Agda} and `g`{.Agda} is the composite function, and its injectivity follows by applying the injectivity of `g`{.Agda} and then that of `f`{.Agda}.
<!--zh-->
**引理** (`comp-inj`{.Agda}) 单射可以复合。`f`{.Agda} 与 `g`{.Agda} 的复合就是复合函数，它的单射性先用 `g`{.Agda} 的单射性，再用 `f`{.Agda} 的单射性得到。
<!--ja-->
**補題** (`comp-inj`{.Agda}) 単射は合成できる。`f`{.Agda} と `g`{.Agda} の合成は合成関数であり、その単射性は `g`{.Agda} の単射性、続いて `f`{.Agda} の単射性を適用して得られる。
<!--/-->

```agda
comp-inj : {A B C : Type ℓ} → A ↪ B → B ↪ C → A ↪ C
comp-inj (f , injf) (g , injg) = (λ x → g (f x)) , λ x y e → injf x y (injg (f x) (f y) e)
```

<!--en-->
**Lemma** (`ord-emb`{.Agda}) If `a ∈ᵗ b`{.Agda} and `b`{.Agda} is an ordinal, the presentation of `a`{.Agda} injects into that of `b`{.Agda}. By transitivity of `b`{.Agda}, every member of `a`{.Agda} is also a member of `b`{.Agda}, so an index of `a`{.Agda} can be sent to the index of `b`{.Agda} that presents the same set.
<!--zh-->
**引理** (`ord-emb`{.Agda}) 若 `a ∈ᵗ b`{.Agda} 且 `b`{.Agda} 是序数，则 `a`{.Agda} 的呈现单射到 `b`{.Agda} 的呈现中。由 `b`{.Agda} 的传递性，`a`{.Agda} 的每个元素也是 `b`{.Agda} 的元素，所以 `a`{.Agda} 的一个索引可以送到 `b`{.Agda} 中呈现同一个集合的索引。
<!--ja-->
**補題** (`ord-emb`{.Agda}) `a ∈ᵗ b`{.Agda} であり `b`{.Agda} が順序数なら、`a`{.Agda} の提示は `b`{.Agda} の提示へ単射に入る。`b`{.Agda} の推移性により `a`{.Agda} の各要素は `b`{.Agda} の要素でもあるので、`a`{.Agda} の添字を、同じ集合を提示する `b`{.Agda} の添字へ送れる。
<!--/-->

```agda
ord-emb : (a b : V♯) → IsOrd b → a ∈ᵗ b → ⟪ a ⟫ ↪ ⟪ b ⟫
ord-emb a b ob a∈b = f , inj
  where
```

<!--en-->
**Proof** For an index `m`{.Agda} of `a`{.Agda}, the set `⟪ a ⟫↪ m`{.Agda} belongs to `a`{.Agda} by `member`{.Agda}. Transitivity of `b`{.Agda}, the first component of `ob`{.Agda}, then puts it in `b`{.Agda}, and `∈-asFiber`{.Agda} returns an index of `b`{.Agda} together with the equation saying that this index presents the same set. We take its first component as `f m`{.Agda}.
<!--zh-->
**证明** 对 `a`{.Agda} 的索引 `m`{.Agda}，集合 `⟪ a ⟫↪ m`{.Agda} 由 `member`{.Agda} 属于 `a`{.Agda}。`b`{.Agda} 的传递性，即 `ob`{.Agda} 的第一分量，再把它放进 `b`{.Agda}，而 `∈-asFiber`{.Agda} 返回 `b`{.Agda} 的一个索引，连同说明这个索引呈现同一个集合的等式。我们取它的第一分量作为 `f m`{.Agda}。
<!--ja-->
**証明** `a`{.Agda} の添字 `m`{.Agda} に対して、集合 `⟪ a ⟫↪ m`{.Agda} は `member`{.Agda} により `a`{.Agda} に属する。`b`{.Agda} の推移性、すなわち `ob`{.Agda} の第一成分がそれを `b`{.Agda} に入れ、`∈-asFiber`{.Agda} は `b`{.Agda} の添字と、その添字が同じ集合を提示するという等式の対を返す。その第一成分を `f m`{.Agda} とする。
<!--/-->

```agda
  f : ⟪ a ⟫ → ⟪ b ⟫
  f m = ∈-asFiber (ob .fst (member a m) a∈b) .fst
```

<!--en-->
For injectivity, let `f m ≡ f n`{.Agda}. The fibre equations give `⟪ a ⟫↪ m ≡ ⟪ b ⟫↪ (f m)`{.Agda} and `⟪ b ⟫↪ (f n) ≡ ⟪ a ⟫↪ n`{.Agda}, and applying `⟪ b ⟫↪`{.Agda} to the hypothesis connects the middle terms. The chain is a path `⟪ a ⟫↪ m ≡ ⟪ a ⟫↪ n`{.Agda}, and `↪-inj`{.Agda} turns it into `m ≡ n`{.Agda}.
<!--zh-->
关于单射性，设 `f m ≡ f n`{.Agda}。纤维上的等式给出 `⟪ a ⟫↪ m ≡ ⟪ b ⟫↪ (f m)`{.Agda} 与 `⟪ b ⟫↪ (f n) ≡ ⟪ a ⟫↪ n`{.Agda}，对假设施用 `⟪ b ⟫↪`{.Agda} 则连接中间两项。这条链是路径 `⟪ a ⟫↪ m ≡ ⟪ a ⟫↪ n`{.Agda}，`↪-inj`{.Agda} 把它变成 `m ≡ n`{.Agda}。
<!--ja-->
単射性のため、`f m ≡ f n`{.Agda} とする。ファイバー上の等式は `⟪ a ⟫↪ m ≡ ⟪ b ⟫↪ (f m)`{.Agda} と `⟪ b ⟫↪ (f n) ≡ ⟪ a ⟫↪ n`{.Agda} を与え、仮定に `⟪ b ⟫↪`{.Agda} を施すと中間の二項がつながる。この連鎖は道 `⟪ a ⟫↪ m ≡ ⟪ a ⟫↪ n`{.Agda} であり、`↪-inj`{.Agda} がそれを `m ≡ n`{.Agda} にする。
<!--/-->

```agda
  inj : (m n : ⟪ a ⟫) → f m ≡ f n → m ≡ n
  inj m n e = ↪-inj {v = a}
    (sym (∈-asFiber (ob .fst (member a m) a∈b) .snd)
      ∙ cong (⟪ b ⟫↪) e
      ∙ ∈-asFiber (ob .fst (member a n) a∈b) .snd)
```

<!--en-->
## The statement and the transfer to the constructible universe

The goal fixes what a larger cardinal means inside the constructible universe. For a constructible ordinal `κ`{.Agda}, we ask for a constructible ordinal `θ`{.Agda} that is an internal cardinal with `κ`{.Agda} below it. Below means membership, as for von Neumann ordinals. In the application `κ`{.Agda} is an internal cardinal that does not belong to `ω`{.Agda}, but the construction uses neither fact, so the statement does not assume them.

**Definition** (`CardAboveLᵀ`{.Agda}) The conclusion is a sheaf existential. It says that such a `θ`{.Agda} exists, and no particular one can be extracted from it.
<!--zh-->
## 陈述与向可构造宇宙的转移

目标确定了在可构造宇宙内部，更大的基数意味着什么。对一个可构造的序数 `κ`{.Agda}，我们要求一个可构造的序数 `θ`{.Agda}，它是内部基数，并且 `κ`{.Agda} 在它之下。这里的「在……之下」指成员关系，如同冯·诺伊曼序数那样。在应用中，`κ`{.Agda} 是不属于 `ω`{.Agda} 的内部基数，但构造用不到这两个事实，所以陈述不假设它们。

**定义** (`CardAboveLᵀ`{.Agda}) 结论是层化存在量化。它说这样的 `θ`{.Agda} 存在，并不能从中抽取任何特定的 `θ`{.Agda}。
<!--ja-->
## 主張と構成可能宇宙への移送

目標は、構成可能宇宙の内部で「より大きい基数」が何を意味するかを定める。構成可能な順序数 `κ`{.Agda} に対して、内部の基数である構成可能な順序数 `θ`{.Agda} で、`κ`{.Agda} がその下にあるものを求める。ここで「下にある」とは、フォン・ノイマン順序数のように帰属関係を指す。応用では `κ`{.Agda} は `ω`{.Agda} に属さない内部の基数であるが、構成はこの二つの事実をどちらも使わないので、主張はそれらを仮定しない。

**定義** (`CardAboveLᵀ`{.Agda}) 結論は層化存在量化である。そのような `θ`{.Agda} が存在することを述べるだけで、特定の `θ`{.Agda} をそこから取り出すことはできない。
<!--/-->

```agda
CardAboveLᵀ : Type (ℓ-suc ℓ)
CardAboveLᵀ =
    (κ : SL.S) → IsOrd (κ .fst)
  → ∥ Σ[ θ ∶ SL.S ] (IsOrd (θ .fst) × IsCardinalL θ × (κ .fst ∈ᵗ θ .fst)) ∥♯[ ℓ ]
```

<!--en-->
The construction produces ambient cardinals, so it needs a passage to internal ones. A coded injection exists only in the sheaf-existential sense, whereas an ambient cardinal is refuted by an actual injection of presentations. Only one direction of the comparison is needed.

**Lemma** (`ambient→internal`{.Agda}) An ambient cardinal that is constructible is an internal cardinal. Let `δ`{.Agda} be a member of `κ`{.Agda} and let `h`{.Agda} merely be a coded injection of `κ`{.Agda} into `δ`{.Agda}; the goal is the empty type. The empty proposition is null (`null⊥`{.Agda}), so the sheaf existential can be eliminated into it by `rec♯`{.Agda}, and we may use an actual coded injection `w`{.Agda}. The reading lemma `readL`{.Agda} turns `w`{.Agda} into an injection of presentations, which the ambient cardinality `c`{.Agda} refutes. The functions `lift`{.Agda} and `.lower`{.Agda} only pass between `⊥₀`{.Agda} and the underlying type of the empty proposition.
<!--zh-->
这个构造产生的是环境中的基数，所以需要一条通往内部基数的途径。编码单射只在层化存在量化的意义下存在，而环境基数被呈现之间的实际单射所反驳。只需要比较的一个方向。

**引理** (`ambient→internal`{.Agda}) 可构造的环境基数是内部基数。设 `δ`{.Agda} 是 `κ`{.Agda} 的元素，并设 `h`{.Agda} 表示仅仅存在从 `κ`{.Agda} 到 `δ`{.Agda} 的编码单射；目标是空类型。空命题是零化的 (`null⊥`{.Agda})，所以层化存在量化可以由 `rec♯`{.Agda} 消去到它之中，于是可以使用一个实际的编码单射 `w`{.Agda}。读引理 `readL`{.Agda} 把 `w`{.Agda} 变成呈现之间的单射，它被环境基数性 `c`{.Agda} 所反驳。函数 `lift`{.Agda} 与 `.lower`{.Agda} 只是在 `⊥₀`{.Agda} 与空命题的底层类型之间转换。
<!--ja-->
この構成が作るのは周囲の基数なので、内部の基数への移行が要る。符号化された単射は層化存在量化の意味でしか存在しないが、周囲の基数は提示の間の実際の単射によって反証される。必要なのは比較の一方向だけである。

**補題** (`ambient→internal`{.Agda}) 構成可能な周囲の基数は内部の基数である。`δ`{.Agda} を `κ`{.Agda} の要素とし、`κ`{.Agda} から `δ`{.Agda} への符号化された単射が単に存在するとして `h`{.Agda} をとる。目標は空型である。空命題は零化命題なので (`null⊥`{.Agda})、層化存在量化は `rec♯`{.Agda} でその中へ除去でき、実際の符号化された単射 `w`{.Agda} を使ってよい。読み補題 `readL`{.Agda} は `w`{.Agda} を提示の間の単射に変え、それを周囲の基数性 `c`{.Agda} が反証する。関数 `lift`{.Agda} と `.lower`{.Agda} は、`⊥₀`{.Agda} と空命題の基礎型の間を行き来するだけである。
<!--/-->

```agda
ambient→internal : (κ : SL.S) → IsCardinal (κ .fst) → IsCardinalL κ
ambient→internal κ c δ δ∈κ h =
  rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ w → lift (c (δ .fst) δ∈κ (readL κ δ w))) h .lower
```

<!--en-->
## Separating the smaller cardinals

Fix an ambient set `a`{.Agda} and an ordinal bound `β`{.Agda}. The idea of Hartogs is to collect those members of `β`{.Agda} whose presentations inject into the presentation of `a`{.Agda}. This is a separation in the ambient hierarchy, not an application of the separation axiom of the constructible universe. The collected set `θ`{.Agda} turns out to be an ordinal. It is a cardinal as soon as it belongs to `β`{.Agda}, and it belongs to `β`{.Agda} when `β`{.Agda} contains an ordinal that does not inject into `a`{.Agda}. In the later application `a`{.Agda} is itself an ordinal, but only the ordinality of the bound is used inside this module.
<!--zh-->
## 分离较小的基数

固定环境集合 `a`{.Agda} 与序数界 `β`{.Agda}。Hartogs 的想法是，从 `β`{.Agda} 中收集那些呈现可以单射到 `a`{.Agda} 的呈现中的元素。这是环境层级中的分离，并不是对可构造宇宙的分离公理的应用。收集得到的集合 `θ`{.Agda} 是序数。只要它属于 `β`{.Agda}，它就是基数；当 `β`{.Agda} 含有一个不能单射到 `a`{.Agda} 中的序数时，它就属于 `β`{.Agda}。在后面的应用中 `a`{.Agda} 本身也是序数，但这个模块内部只用到界的序数性。
<!--ja-->
## より小さい基数を分出する

周囲の集合 `a`{.Agda} と順序数の上界 `β`{.Agda} を固定する。Hartogs の着想は、`β`{.Agda} の要素のうち、提示が `a`{.Agda} の提示へ単射に入るものを集めることである。これは周囲の階層での分出であり、構成可能宇宙の分出公理の適用ではない。集められた集合 `θ`{.Agda} は順序数になる。`β`{.Agda} に属すれば基数であり、`β`{.Agda} が `a`{.Agda} へ単射に入らない順序数を含むときに `β`{.Agda} に属する。後の適用では `a`{.Agda} も順序数であるが、このモジュールの内部で使うのは上界の順序数性だけである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Sep (a : V♯) (β : V♯) (oβ : IsOrd β) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`ϕ`{.Agda}) The separating condition on a set `x`{.Agda} says that the presentation of `x`{.Agda} injects into that of `a`{.Agda}. It is stated with the sheaf existential, so that it is a null proposition, which the separation of the hierarchy requires; a bare truncation would not be null. Its level is `ℓ-suc ℓ`{.Agda}.
<!--zh-->
**构造** (`ϕ`{.Agda}) 集合 `x`{.Agda} 上的分离条件说，`x`{.Agda} 的呈现单射到 `a`{.Agda} 的呈现中。它用层化存在量化陈述，从而是零化命题，这是层级的分离所要求的；单纯的截断不是零化的。它的等级是 `ℓ-suc ℓ`{.Agda}。
<!--ja-->
**構成** (`ϕ`{.Agda}) 集合 `x`{.Agda} に対する分出の条件は、`x`{.Agda} の提示が `a`{.Agda} の提示へ単射に入ることである。これは層化存在量化で述べられるので零化命題であり、階層の分出が要求するのはこの性質である。単なる切り詰めは零化命題ではない。そのレベルは `ℓ-suc ℓ`{.Agda} である。
<!--/-->

```agda
  ϕ : V♯ → hProp (ℓ-suc ℓ)
  ϕ x = ∥ ⟪ x ⟫ ↪ ⟪ a ⟫ ∥♯ₚ[ ℓ ]
```

<!--en-->
Separating by a condition at level `ℓ-suc ℓ`{.Agda} requires a small copy of it, an equivalent proposition at level `ℓ`{.Agda}. Here the copy is free of resizing. The type `⟪ x ⟫ ↪ ⟪ a ⟫`{.Agda} already lies at level `ℓ`{.Agda}, and for such a type `∥∥♯-small`{.Agda} gives the sheaf existential the copy that is the double negation of its ordinary truncation. The two identity functions say that the type is its own small version.
<!--zh-->
对等级 `ℓ-suc ℓ`{.Agda} 上的条件作分离，需要它的小副本，即等级 `ℓ`{.Agda} 上与之等价的命题。这里的副本不需要降级。类型 `⟪ x ⟫ ↪ ⟪ a ⟫`{.Agda} 本来就在等级 `ℓ`{.Agda} 上，对这样的类型，`∥∥♯-small`{.Agda} 给层化存在量化提供的副本，就是其普通截断的双重否定。两个恒等函数说明该类型就是它自己的小版本。
<!--ja-->
レベル `ℓ-suc ℓ`{.Agda} の条件による分出には、その小さな複製、すなわちレベル `ℓ`{.Agda} の同値な命題が要る。ここでの複製はリサイズを必要としない。型 `⟪ x ⟫ ↪ ⟪ a ⟫`{.Agda} はすでにレベル `ℓ`{.Agda} にあり、そのような型については `∥∥♯-small`{.Agda} が、層化存在量化に、通常の切り詰めの二重否定である複製を与える。二つの恒等関数は、この型が自分自身の小さな版であることを述べる。
<!--/-->

```agda
  ϕ-small : (x : V♯) → hasSize ℓ (ϕ x)
  ϕ-small x = ∥∥♯-small (⟪ x ⟫ ↪ ⟪ a ⟫) (λ e → e) (λ e → e)
```

<!--en-->
**Construction** (`θ`{.Agda}) The separated set collects the members of the bound `β`{.Agda} that satisfy `ϕ`{.Agda}. The function `separateˢ`{.Agda} takes the bound, the condition, the proof that every value of the condition is null (`null∥∥♯`{.Agda}) and the small copies `ϕ-small`{.Agda}.
<!--zh-->
**构造** (`θ`{.Agda}) 分离所得的集合收集界 `β`{.Agda} 中满足 `ϕ`{.Agda} 的元素。函数 `separateˢ`{.Agda} 取界、条件、条件的每个取值都是零化的证明 (`null∥∥♯`{.Agda}) 以及小副本 `ϕ-small`{.Agda}。
<!--ja-->
**構成** (`θ`{.Agda}) 分出された集合は、上界 `β`{.Agda} の要素のうち `ϕ`{.Agda} を満たすものを集める。関数 `separateˢ`{.Agda} は、上界、条件、条件の各値が零化命題であることの証明 (`null∥∥♯`{.Agda})、小さな複製 `ϕ-small`{.Agda} を受け取る。
<!--/-->

```agda
  θ : V♯
  θ = separateˢ β ϕ (λ _ → null∥∥♯ _) ϕ-small
```

<!--en-->
The introduction and elimination rules of this separation give three facts about `θ`{.Agda}.

**Lemma** (`θ-in`{.Agda}) A member of `β`{.Agda} whose presentation merely injects into that of `a`{.Agda} belongs to `θ`{.Agda}. Membership in `θ`{.Agda} is introduced from membership in `β`{.Agda} and a sheaf-existential injection into `a`{.Agda}.
<!--zh-->
这一分离的引入规则与消去规则对 `θ`{.Agda} 给出三个事实。

**引理** (`θ-in`{.Agda}) 呈现仅仅单射到 `a`{.Agda} 的呈现中的 `β`{.Agda} 的元素属于 `θ`{.Agda}。属于 `θ`{.Agda} 可由属于 `β`{.Agda} 与到 `a`{.Agda} 的层化存在量化意义下的单射引入。
<!--ja-->
この分出の導入規則と除去規則は `θ`{.Agda} について三つの事実を与える。

**補題** (`θ-in`{.Agda}) 提示が `a`{.Agda} の提示へ単に単射に入る `β`{.Agda} の要素は `θ`{.Agda} に属する。`θ`{.Agda} への所属は、`β`{.Agda} への所属と、`a`{.Agda} への層化存在量化の意味での単射から導入される。
<!--/-->

```agda
  θ-in : (x : V♯) → x ∈ᵗ β → ∥ ⟪ x ⟫ ↪ ⟪ a ⟫ ∥♯[ ℓ ] → x ∈ᵗ θ
  θ-in x x∈β h = separateˢ← β ϕ (λ _ → null∥∥♯ _) ϕ-small x∈β h
```

<!--en-->
**Lemma** (`θ⊆β`{.Agda}) Conversely, a member of `θ`{.Agda} belongs to `β`{.Agda}, by the first component of the elimination rule of separation.
<!--zh-->
**引理** (`θ⊆β`{.Agda}) 反过来，`θ`{.Agda} 的元素属于 `β`{.Agda}，这是分离的消去规则的第一分量。
<!--ja-->
**補題** (`θ⊆β`{.Agda}) 逆に、`θ`{.Agda} の要素は `β`{.Agda} に属する。これは分出の除去規則の第一成分である。
<!--/-->

```agda
  θ⊆β : (x : V♯) → x ∈ᵗ θ → x ∈ᵗ β
  θ⊆β x x∈θ = separateˢ→ β ϕ (λ _ → null∥∥♯ _) ϕ-small x∈θ .fst
```

<!--en-->
**Lemma** (`θ-inj`{.Agda}) The second component of the elimination rule recovers the separating condition of a member of `θ`{.Agda}. It is a sheaf existential of an injection, so no concrete injection is chosen from it.
<!--zh-->
**引理** (`θ-inj`{.Agda}) 消去规则的第二分量还原出 `θ`{.Agda} 的元素的分离条件。它是单射的层化存在量化，所以不能从中选出具体的单射。
<!--ja-->
**補題** (`θ-inj`{.Agda}) 除去規則の第二成分は、`θ`{.Agda} の要素の分出の条件を回復する。それは単射の層化存在量化であり、そこから具体的な単射を選び出すことはできない。
<!--/-->

```agda
  θ-inj : (x : V♯) → x ∈ᵗ θ → ∥ ⟪ x ⟫ ↪ ⟪ a ⟫ ∥♯[ ℓ ]
  θ-inj x x∈θ = separateˢ→ β ϕ (λ _ → null∥∥♯ _) ϕ-small x∈θ .snd
```

<!--en-->
**Lemma** (`θ-ord`{.Agda}) The separated set `θ`{.Agda} is an ordinal. Every member of `θ`{.Agda} is a member of the ordinal `β`{.Agda}, so it is transitive, and this is the second component of `IsOrd θ`{.Agda}. It remains to show that `θ`{.Agda} is transitive.
<!--zh-->
**引理** (`θ-ord`{.Agda}) 分离所得的集合 `θ`{.Agda} 是序数。`θ`{.Agda} 的每个元素都是序数 `β`{.Agda} 的元素，所以是传递的，这是 `IsOrd θ`{.Agda} 的第二分量。剩下要证明 `θ`{.Agda} 本身是传递的。
<!--ja-->
**補題** (`θ-ord`{.Agda}) 分出された集合 `θ`{.Agda} は順序数である。`θ`{.Agda} の各要素は順序数 `β`{.Agda} の要素なので推移的であり、これが `IsOrd θ`{.Agda} の第二成分である。残るのは `θ`{.Agda} 自身が推移的であることである。
<!--/-->

```agda
  θ-ord : IsOrd θ
  θ-ord = trans , (λ x x∈θ → oβ .snd x (θ⊆β x x∈θ))
    where
```

<!--en-->
**Proof** Take `y ∈ x ∈ θ`{.Agda}. Since `x`{.Agda} belongs to the ordinal `β`{.Agda}, transitivity of `β`{.Agda} puts `y`{.Agda} in `β`{.Agda}. The set `x`{.Agda} is itself an ordinal (`mem-ord`{.Agda}), so `y ∈ x`{.Agda} gives an injection from `y`{.Agda} into `x`{.Agda} by `ord-emb`{.Agda}. Inside the sheaf existential, composing it with the injection of `x`{.Agda} into `a`{.Agda} gives an injection of `y`{.Agda} into `a`{.Agda}, and `θ-in`{.Agda} returns `y ∈ θ`{.Agda}.
<!--zh-->
**证明** 取 `y ∈ x ∈ θ`{.Agda}。因为 `x`{.Agda} 属于序数 `β`{.Agda}，`β`{.Agda} 的传递性把 `y`{.Agda} 放进 `β`{.Agda}。集合 `x`{.Agda} 本身是序数 (`mem-ord`{.Agda})，所以由 `y ∈ x`{.Agda} 以及 `ord-emb`{.Agda} 得到从 `y`{.Agda} 到 `x`{.Agda} 的单射。在层化存在量化之内，把它与 `x`{.Agda} 到 `a`{.Agda} 的单射复合，得到 `y`{.Agda} 到 `a`{.Agda} 的单射，于是 `θ-in`{.Agda} 返回 `y ∈ θ`{.Agda}。
<!--ja-->
**証明** `y ∈ x ∈ θ`{.Agda} をとる。`x`{.Agda} は順序数 `β`{.Agda} に属するので、`β`{.Agda} の推移性により `y`{.Agda} は `β`{.Agda} に入る。集合 `x`{.Agda} 自身も順序数であり (`mem-ord`{.Agda})、`y ∈ x`{.Agda} から `ord-emb`{.Agda} により `y`{.Agda} から `x`{.Agda} への単射が得られる。層化存在量化の内側で、これを `x`{.Agda} から `a`{.Agda} への単射と合成すれば `y`{.Agda} から `a`{.Agda} への単射が得られ、`θ-in`{.Agda} が `y ∈ θ`{.Agda} を返す。
<!--/-->

```agda
    trans : isTransV θ
    trans {x} {y} y∈x x∈θ =
      θ-in y (oβ .fst y∈x (θ⊆β x x∈θ))
        (map♯ (comp-inj (ord-emb y x (mem-ord {A = β} oβ x (θ⊆β x x∈θ)) y∈x)) (θ-inj x x∈θ))
```

<!--en-->
**Lemma** (`a∈θ`{.Agda}) If `a`{.Agda} belongs to the bound, it belongs to `θ`{.Agda}: the identity map is an injection of `a`{.Agda} into itself, wrapped by `∣_∣♯`{.Agda}.
<!--zh-->
**引理** (`a∈θ`{.Agda}) 若 `a`{.Agda} 属于界，则它属于 `θ`{.Agda}：恒等映射是 `a`{.Agda} 到自身的单射，由 `∣_∣♯`{.Agda} 包装。
<!--ja-->
**補題** (`a∈θ`{.Agda}) `a`{.Agda} が上界に属すなら `θ`{.Agda} に属する。恒等写像が `a`{.Agda} から自身への単射であり、`∣_∣♯`{.Agda} で包まれる。
<!--/-->

```agda
  a∈θ : a ∈ᵗ β → a ∈ᵗ θ
  a∈θ a∈β = θ-in a a∈β ∣ (λ m → m) , (λ m n e → e) ∣♯
```

<!--en-->
**Lemma** (`θ-card`{.Agda}) If `θ`{.Agda} belongs to `β`{.Agda}, it is a cardinal. Let `δ ∈ θ`{.Agda} and suppose `f`{.Agda} injects `θ`{.Agda} into `δ`{.Agda}. By `θ-inj`{.Agda}, `δ`{.Agda} merely injects into `a`{.Agda}, so composing with `f`{.Agda} inside the sheaf existential gives a mere injection of `θ`{.Agda} into `a`{.Agda}. Since `θ ∈ β`{.Agda}, `θ-in`{.Agda} then puts `θ`{.Agda} into `θ`{.Agda}, which `∈-irrefl`{.Agda} excludes.
<!--zh-->
**引理** (`θ-card`{.Agda}) 若 `θ`{.Agda} 属于 `β`{.Agda}，则它是基数。设 `δ ∈ θ`{.Agda}，并设 `f`{.Agda} 把 `θ`{.Agda} 单射到 `δ`{.Agda}。由 `θ-inj`{.Agda}，`δ`{.Agda} 仅仅单射到 `a`{.Agda}，所以在层化存在量化之内与 `f`{.Agda} 复合，得到 `θ`{.Agda} 到 `a`{.Agda} 的仅仅存在的单射。由于 `θ ∈ β`{.Agda}，`θ-in`{.Agda} 于是把 `θ`{.Agda} 放进 `θ`{.Agda}，这被 `∈-irrefl`{.Agda} 排除。
<!--ja-->
**補題** (`θ-card`{.Agda}) `θ`{.Agda} が `β`{.Agda} に属すなら、`θ`{.Agda} は基数である。`δ ∈ θ`{.Agda} とし、`f`{.Agda} が `θ`{.Agda} から `δ`{.Agda} への単射だとする。`θ-inj`{.Agda} により `δ`{.Agda} は `a`{.Agda} へ単に単射に入るので、層化存在量化の内側で `f`{.Agda} と合成すれば、`θ`{.Agda} から `a`{.Agda} への単に存在する単射が得られる。`θ ∈ β`{.Agda} なので、`θ-in`{.Agda} は `θ`{.Agda} を `θ`{.Agda} に入れるが、これは `∈-irrefl`{.Agda} が排除する。
<!--/-->

```agda
  θ-card : θ ∈ᵗ β → IsCardinal θ
  θ-card θ∈β δ δ∈θ f = ∈-irrefl θ (θ-in θ θ∈β (map♯ (comp-inj f) (θ-inj δ δ∈θ)))
```

<!--en-->
**Lemma** (`θ∈β`{.Agda}) If an ordinal `γ`{.Agda} in the bound has no injection into `a`{.Agda}, then `θ`{.Agda} belongs to the bound. The ordinals `θ`{.Agda} and `β`{.Agda} are compared by trichotomy (`ord-tri`{.Agda}). Its outcome is a sheaf existential, and the goal `θ ∈ β`{.Agda} is a null proposition, so `rec♯`{.Agda} lets us treat the three cases `Tri θ β`{.Agda} one at a time.
<!--zh-->
**引理** (`θ∈β`{.Agda}) 若界中的某个序数 `γ`{.Agda} 不能单射到 `a`{.Agda}，则 `θ`{.Agda} 属于界。序数 `θ`{.Agda} 与 `β`{.Agda} 由三分律 (`ord-tri`{.Agda}) 比较。其结果是层化存在量化，而目标 `θ ∈ β`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 允许我们逐个处理 `Tri θ β`{.Agda} 的三种情形。
<!--ja-->
**補題** (`θ∈β`{.Agda}) 上界の中の順序数 `γ`{.Agda} が `a`{.Agda} へ単射に入らないなら、`θ`{.Agda} は上界に属する。順序数 `θ`{.Agda} と `β`{.Agda} を三分律 (`ord-tri`{.Agda}) で比べる。その結果は層化存在量化であり、目標 `θ ∈ β`{.Agda} は零化命題なので、`rec♯`{.Agda} によって `Tri θ β`{.Agda} の三つの場合を一つずつ扱える。
<!--/-->

```agda
  θ∈β : (γ : V♯) → γ ∈ᵗ β → (⟪ γ ⟫ ↪ ⟪ a ⟫ → ⊥₀) → θ ∈ᵗ β
  θ∈β γ γ∈β noinj = rec♯ ((θ ∈ β) .fst) ((θ ∈ β) .snd) go (ord-tri θ θ-ord β oβ)
    where
```

<!--en-->
If `θ ∈ β`{.Agda}, there is nothing to prove.
<!--zh-->
若 `θ ∈ β`{.Agda}，则无需证明。
<!--ja-->
`θ ∈ β`{.Agda} なら、示すことはない。
<!--/-->

```agda
    go : Tri θ β → θ ∈ᵗ β
    go (inl θ∈β')      = θ∈β'
```

<!--en-->
If `θ ≡ β`{.Agda}, transport gives `γ ∈ θ`{.Agda} from `γ ∈ β`{.Agda}. Then `θ-inj`{.Agda} says that `γ`{.Agda} merely injects into `a`{.Agda}. We eliminate this into the empty proposition, which is null, and obtain the contradiction from the hypothesis `noinj`{.Agda}.
<!--zh-->
若 `θ ≡ β`{.Agda}，传输把 `γ ∈ β`{.Agda} 变成 `γ ∈ θ`{.Agda}。于是 `θ-inj`{.Agda} 说明 `γ`{.Agda} 仅仅单射到 `a`{.Agda}。我们把它消去到零化的空命题之中，由假设 `noinj`{.Agda} 得到矛盾。
<!--ja-->
`θ ≡ β`{.Agda} なら、輸送により `γ ∈ β`{.Agda} から `γ ∈ θ`{.Agda} が得られる。すると `θ-inj`{.Agda} は、`γ`{.Agda} が `a`{.Agda} へ単に単射に入ることを述べる。これを零化命題である空命題へ除去し、仮定 `noinj`{.Agda} から矛盾を得る。
<!--/-->

```agda
    go (inr (inl e))   = ⊥₀-rec (rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ i → lift (noinj i))
                           (θ-inj γ (subst (γ ∈ᵗ_) (sym e) γ∈β)) .lower)
```

<!--en-->
If `β ∈ θ`{.Agda}, then the inclusion `θ⊆β`{.Agda} gives `β ∈ β`{.Agda}, which `∈-irrefl`{.Agda} excludes. Thus only the first case survives.
<!--zh-->
若 `β ∈ θ`{.Agda}，则由包含关系 `θ⊆β`{.Agda} 得到 `β ∈ β`{.Agda}，这被 `∈-irrefl`{.Agda} 排除。因此只有第一种情形成立。
<!--ja-->
`β ∈ θ`{.Agda} なら、包含 `θ⊆β`{.Agda} から `β ∈ β`{.Agda} が得られるが、これは `∈-irrefl`{.Agda} が排除する。したがって第一の場合だけが残る。
<!--/-->

```agda
    go (inr (inr β∈θ)) = ⊥₀-rec (∈-irrefl β (θ⊆β β β∈θ))
```

</div>
</details>

<!--en-->
## From a non-injectable ordinal to a larger cardinal

The separation needs one ordinal that does not inject into `a`{.Agda}. The next definition states this input for all ordinals at once, in its weakest form. Nothing about constructibility or leastness is asked, only that such an ordinal exists in the sheaf-existential sense.

**Definition** (`NoInjOrd`{.Agda}) For every ordinal `x`{.Agda} there is, in the sense of the sheaf existential, an ordinal `γ`{.Agda} that does not inject into `x`{.Agda}.
<!--zh-->
## 从不可单射的序数到更大的基数

分离需要一个不能单射到 `a`{.Agda} 中的序数。下面的定义把这一输入对所有序数一次性陈述，且取最弱的形式。它不要求关于可构造性或最小性的任何信息，只要求这样的序数在层化存在量化的意义下存在。

**定义** (`NoInjOrd`{.Agda}) 对每个序数 `x`{.Agda}，在层化存在量化的意义下存在一个不能单射到 `x`{.Agda} 中的序数 `γ`{.Agda}。
<!--ja-->
## 単射に入らない順序数から、より大きい基数へ

分出には、`a`{.Agda} へ単射に入らない順序数が一つ要る。次の定義は、この入力をすべての順序数について一度に、最も弱い形で述べる。構成可能性や最小性については何も要求せず、そのような順序数が層化存在量化の意味で存在することだけを求める。

**定義** (`NoInjOrd`{.Agda}) すべての順序数 `x`{.Agda} に対して、層化存在量化の意味で、`x`{.Agda} へ単射に入らない順序数 `γ`{.Agda} が存在する。
<!--/-->

```agda
NoInjOrd : Type (ℓ-suc ℓ)
NoInjOrd = (x : V♯) → IsOrd x → ∥ Σ[ γ ∶ V♯ ] (IsOrd γ × (⟪ γ ⟫ ↪ ⟪ x ⟫ → ⊥₀)) ∥♯[ ℓ ]
```

<!--en-->
A non-injectable ordinal lies above `a`{.Agda}.

**Lemma** (`above`{.Agda}) If `a`{.Agda} and `γ`{.Agda} are ordinals and `γ`{.Agda} does not inject into `a`{.Agda}, then `a ∈ γ`{.Agda}. We compare `γ`{.Agda} and `a`{.Agda} by trichotomy, whose outcome is a sheaf existential; the goal `a ∈ γ`{.Agda} is a null proposition, so `rec♯`{.Agda} applies. Two of the three cases give an injection of `γ`{.Agda} into `a`{.Agda}, and only the third survives.
<!--zh-->
不可单射的序数位于 `a`{.Agda} 之上。

**引理** (`above`{.Agda}) 若 `a`{.Agda} 与 `γ`{.Agda} 是序数，且 `γ`{.Agda} 不能单射到 `a`{.Agda} 中，则 `a ∈ γ`{.Agda}。我们用三分律比较 `γ`{.Agda} 与 `a`{.Agda}，其结果是层化存在量化；目标 `a ∈ γ`{.Agda} 是零化命题，所以可以应用 `rec♯`{.Agda}。三种情形中有两种给出 `γ`{.Agda} 到 `a`{.Agda} 的单射，只有第三种成立。
<!--ja-->
単射に入らない順序数は `a`{.Agda} より上にある。

**補題** (`above`{.Agda}) `a`{.Agda} と `γ`{.Agda} が順序数で、`γ`{.Agda} が `a`{.Agda} へ単射に入らないなら、`a ∈ γ`{.Agda} である。`γ`{.Agda} と `a`{.Agda} を三分律で比べると、その結果は層化存在量化であり、目標 `a ∈ γ`{.Agda} は零化命題なので `rec♯`{.Agda} が使える。三つの場合のうち二つは `γ`{.Agda} から `a`{.Agda} への単射を与え、第三の場合だけが残る。
<!--/-->

```agda
above : (a γ : V♯) → IsOrd a → IsOrd γ → (⟪ γ ⟫ ↪ ⟪ a ⟫ → ⊥₀) → a ∈ᵗ γ
above a γ oa oγ noinj = rec♯ ((a ∈ γ) .fst) ((a ∈ γ) .snd) go (ord-tri γ oγ a oa)
  where
```

<!--en-->
The identity injection of `γ`{.Agda} into itself is named first, since the equality case transports it along `γ ≡ a`{.Agda}.
<!--zh-->
先给出 `γ`{.Agda} 到自身的恒等单射，因为相等的情形要把它沿 `γ ≡ a`{.Agda} 传输。
<!--ja-->
先に `γ`{.Agda} から自身への恒等単射に名前を付ける。等しい場合に、これを `γ ≡ a`{.Agda} に沿って輸送するからである。
<!--/-->

```agda
  idInj : ⟪ γ ⟫ ↪ ⟪ γ ⟫
  idInj = (λ m → m) , (λ m n e → e)
```

<!--en-->
If `γ ∈ a`{.Agda}, then `ord-emb`{.Agda} injects `γ`{.Agda} into `a`{.Agda}, against the hypothesis.
<!--zh-->
若 `γ ∈ a`{.Agda}，则 `ord-emb`{.Agda} 把 `γ`{.Agda} 单射到 `a`{.Agda} 中，与假设矛盾。
<!--ja-->
`γ ∈ a`{.Agda} なら、`ord-emb`{.Agda} が `γ`{.Agda} を `a`{.Agda} へ単射に入れ、仮定に反する。
<!--/-->

```agda
  go : Tri γ a → a ∈ᵗ γ
  go (inl γ∈a)       = ⊥₀-rec (noinj (ord-emb γ a oa γ∈a))
```

<!--en-->
If `γ ≡ a`{.Agda}, the identity injection of `γ`{.Agda}, transported along the equation, is an injection of `γ`{.Agda} into `a`{.Agda}, again against the hypothesis.
<!--zh-->
若 `γ ≡ a`{.Agda}，`γ`{.Agda} 的恒等单射沿该等式传输后，就是 `γ`{.Agda} 到 `a`{.Agda} 的单射，同样与假设矛盾。
<!--ja-->
`γ ≡ a`{.Agda} なら、`γ`{.Agda} の恒等単射を等式に沿って輸送したものが `γ`{.Agda} から `a`{.Agda} への単射となり、やはり仮定に反する。
<!--/-->

```agda
  go (inr (inl e))   = ⊥₀-rec (noinj (subst (λ v → ⟪ γ ⟫ ↪ ⟪ v ⟫) e idInj))
```

<!--en-->
The remaining case is the conclusion `a ∈ γ`{.Agda}.
<!--zh-->
剩下的情形就是结论 `a ∈ γ`{.Agda}。
<!--ja-->
残る場合が結論 `a ∈ γ`{.Agda} である。
<!--/-->

```agda
  go (inr (inr a∈γ)) = a∈γ
```

<!--en-->
**Lemma** (`cardAboveAt`{.Agda}) Given an ordinal `a`{.Agda} and an ordinal `γ`{.Agda} with no injection into `a`{.Agda}, there is an ordinal cardinal `θ`{.Agda} with `a ∈ θ`{.Agda}. The lemma applies the separation `Sep`{.Agda} with the bound `sucV γ`{.Agda}, the successor of `γ`{.Agda}, which is an ordinal by `suc-ord`{.Agda}. The conclusion lists the ordinality `S.θ-ord`{.Agda}, the cardinality `S.θ-card θ∈sγ`{.Agda} and the membership `S.a∈θ a∈sγ`{.Agda}, whose two hypotheses are proved in the `where`{.Agda} block.
<!--zh-->
**引理** (`cardAboveAt`{.Agda}) 给定序数 `a`{.Agda} 与不能单射到 `a`{.Agda} 中的序数 `γ`{.Agda}，存在序数基数 `θ`{.Agda} 使 `a ∈ θ`{.Agda}。该引理以 `γ`{.Agda} 的后继 `sucV γ`{.Agda} 为界应用分离 `Sep`{.Agda}，由 `suc-ord`{.Agda}，这个界是序数。结论依次给出序数性 `S.θ-ord`{.Agda}、基数性 `S.θ-card θ∈sγ`{.Agda} 和成员关系 `S.a∈θ a∈sγ`{.Agda}，后两者的假设在 `where`{.Agda} 块中证明。
<!--ja-->
**補題** (`cardAboveAt`{.Agda}) 順序数 `a`{.Agda} と、`a`{.Agda} へ単射に入らない順序数 `γ`{.Agda} が与えられたとき、`a ∈ θ`{.Agda} を満たす順序数の基数 `θ`{.Agda} が存在する。この補題は、`γ`{.Agda} の後者 `sucV γ`{.Agda} を上界として分出 `Sep`{.Agda} を適用する。`suc-ord`{.Agda} により、この上界は順序数である。結論は順序数性 `S.θ-ord`{.Agda}、基数性 `S.θ-card θ∈sγ`{.Agda}、帰属 `S.a∈θ a∈sγ`{.Agda} を並べ、後の二つの仮定は `where`{.Agda} ブロックで証明する。
<!--/-->

```agda
cardAboveAt : (a : V♯) → IsOrd a
  → Σ[ γ ∶ V♯ ] (IsOrd γ × (⟪ γ ⟫ ↪ ⟪ a ⟫ → ⊥₀))
  → Σ[ θ ∶ V♯ ] (IsOrd θ × IsCardinal θ × (a ∈ᵗ θ))
cardAboveAt a oa (γ , oγ , noinj) = S.θ , S.θ-ord , S.θ-card θ∈sγ , S.a∈θ a∈sγ
  where
```

<!--en-->
The module `S`{.Agda} is the separation at the bound `sucV γ`{.Agda}. The witness `γ`{.Agda} lies in its own successor, by `self∈sucV`{.Agda}.
<!--zh-->
模块 `S`{.Agda} 是在界 `sucV γ`{.Agda} 处的分离。见证 `γ`{.Agda} 由 `self∈sucV`{.Agda} 属于它自己的后继。
<!--ja-->
モジュール `S`{.Agda} は上界 `sucV γ`{.Agda} での分出である。証人 `γ`{.Agda} は `self∈sucV`{.Agda} によりそれ自身の後者に属する。
<!--/-->

```agda
  module S = Sep a (sucV γ) (suc-ord oγ)
  γ∈sγ : γ ∈ᵗ sucV γ
  γ∈sγ = self∈sucV γ
```

<!--en-->
By `above`{.Agda}, `a ∈ γ`{.Agda}, and transitivity of the successor ordinal then gives `a ∈ sucV γ`{.Agda}. Hence `S.a∈θ`{.Agda} applies and puts `a`{.Agda} into `θ`{.Agda}.
<!--zh-->
由 `above`{.Agda} 得 `a ∈ γ`{.Agda}，后继序数的传递性于是给出 `a ∈ sucV γ`{.Agda}。因此 `S.a∈θ`{.Agda} 适用，把 `a`{.Agda} 放进 `θ`{.Agda}。
<!--ja-->
`above`{.Agda} により `a ∈ γ`{.Agda} であり、後者の順序数の推移性から `a ∈ sucV γ`{.Agda} が得られる。したがって `S.a∈θ`{.Agda} が適用でき、`a`{.Agda} が `θ`{.Agda} に入る。
<!--/-->

```agda
  a∈sγ : a ∈ᵗ sucV γ
  a∈sγ = suc-ord oγ .fst (above a γ oa oγ noinj) γ∈sγ
```

<!--en-->
The witness `γ`{.Agda} and its failure to inject into `a`{.Agda} place `θ`{.Agda} below the bound by `S.θ∈β`{.Agda}, and this enables the cardinality proof `S.θ-card`{.Agda}.
<!--zh-->
见证 `γ`{.Agda} 及其不能单射到 `a`{.Agda} 中，由 `S.θ∈β`{.Agda} 把 `θ`{.Agda} 放在界之下，这使基数性证明 `S.θ-card`{.Agda} 得以应用。
<!--ja-->
証人 `γ`{.Agda} と、それが `a`{.Agda} へ単射に入らないことから、`S.θ∈β`{.Agda} により `θ`{.Agda} は上界の下に置かれ、基数性の証明 `S.θ-card`{.Agda} が使えるようになる。
<!--/-->

```agda
  θ∈sγ : S.θ ∈ᵗ sucV γ
  θ∈sγ = S.θ∈β γ γ∈sγ noinj
```

<!--en-->
**Lemma** (`ambientCardAbove`{.Agda}) Under the Hartogs input, every ordinal `a`{.Agda} has an ambient ordinal cardinal above it, in the sense of the sheaf existential. The input supplies `γ`{.Agda} in a sheaf existential, and `map♯`{.Agda} applies `cardAboveAt`{.Agda} inside it.
<!--zh-->
**引理** (`ambientCardAbove`{.Agda}) 在 Hartogs 输入之下，每个序数 `a`{.Agda} 在层化存在量化的意义下都有环境中的序数基数位于其上。输入在层化存在量化中提供 `γ`{.Agda}，`map♯`{.Agda} 在其内部应用 `cardAboveAt`{.Agda}。
<!--ja-->
**補題** (`ambientCardAbove`{.Agda}) Hartogs の入力のもとで、すべての順序数 `a`{.Agda} の上には、層化存在量化の意味で、周囲の順序数の基数がある。入力が層化存在量化の中で `γ`{.Agda} を与え、`map♯`{.Agda} がその内側で `cardAboveAt`{.Agda} を適用する。
<!--/-->

```agda
ambientCardAbove : NoInjOrd → (a : V♯) → IsOrd a
  → ∥ Σ[ θ ∶ V♯ ] (IsOrd θ × IsCardinal θ × (a ∈ᵗ θ)) ∥♯[ ℓ ]
ambientCardAbove ni a oa = map♯ (cardAboveAt a oa) (ni a oa)
```

<!--en-->
**Theorem** (`noInjOrd→CardAboveLᵀ`{.Agda}) The Hartogs input implies the target statement. Given a constructible ordinal `κ`{.Agda}, we take the ambient cardinal above `κ .fst`{.Agda} from `ambientCardAbove`{.Agda} and transfer it, inside the sheaf existential, by the function `build`{.Agda}.
<!--zh-->
**定理** (`noInjOrd→CardAboveLᵀ`{.Agda}) Hartogs 输入蕴涵目标陈述。给定可构造的序数 `κ`{.Agda}，我们从 `ambientCardAbove`{.Agda} 取得 `κ .fst`{.Agda} 之上的环境基数，并在层化存在量化之内用函数 `build`{.Agda} 转移它。
<!--ja-->
**定理** (`noInjOrd→CardAboveLᵀ`{.Agda}) Hartogs の入力は目標の主張を含意する。構成可能な順序数 `κ`{.Agda} が与えられたとき、`ambientCardAbove`{.Agda} から `κ .fst`{.Agda} の上にある周囲の基数をとり、層化存在量化の内側で関数 `build`{.Agda} によって移送する。
<!--/-->

```agda
noInjOrd→CardAboveLᵀ : NoInjOrd → CardAboveLᵀ
noInjOrd→CardAboveLᵀ ni κ oκ = map♯ build (ambientCardAbove ni (κ .fst) oκ)
  where
```

<!--en-->
**Proof** The function `build`{.Agda} sends an ambient triple `(θ , oθ , cθ , κ∈θ)`{.Agda} to a constructible one. Every ordinal is constructible, and `ordL`{.Agda} packages `θ`{.Agda} with this proof as an element of `SL.S`{.Agda}. The ordinality and the membership of `κ`{.Agda} pass unchanged, and `ambient→internal`{.Agda} supplies the internal cardinality.
<!--zh-->
**证明** 函数 `build`{.Agda} 把环境中的三元组 `(θ , oθ , cθ , κ∈θ)`{.Agda} 送到可构造的三元组。每个序数都是可构造的，`ordL`{.Agda} 把 `θ`{.Agda} 与这一证明打包成 `SL.S`{.Agda} 的元素。序数性与 `κ`{.Agda} 的属于关系保持不变，内部基数性由 `ambient→internal`{.Agda} 提供。
<!--ja-->
**証明** 関数 `build`{.Agda} は周囲の組 `(θ , oθ , cθ , κ∈θ)`{.Agda} を構成可能な組へ送る。すべての順序数は構成可能であり、`ordL`{.Agda} が `θ`{.Agda} をこの証明とともに `SL.S`{.Agda} の要素としてまとめる。順序数性と `κ`{.Agda} の所属はそのまま保たれ、内部の基数性は `ambient→internal`{.Agda} が与える。
<!--/-->

```agda
  build : Σ[ θ ∶ V♯ ] (IsOrd θ × IsCardinal θ × (κ .fst ∈ᵗ θ))
        → Σ[ θ ∶ SL.S ] (IsOrd (θ .fst) × IsCardinalL θ × (κ .fst ∈ᵗ θ .fst))
  build (θ , oθ , cθ , κ∈θ) = ordL θ oθ , oθ , ambient→internal (ordL θ oθ) cθ , κ∈θ
```

<!--en-->
## The Hartogs ordinal

It remains to supply the Hartogs input: for any ambient set `a`{.Agda}, an ordinal `μ`{.Agda} with no injection of its presentation into that of `a`{.Agda}. Two principles meet here, and each has a precise task.

Ω♯-resizing gives a small type `Ω`{.Agda} of codes for the truth values in `Ω♯ ℓ`{.Agda}, through the module `Encoding`{.Agda}. A relation on a presentation is a function into `Ω`{.Agda}, so the relations form a type at level `ℓ`{.Agda}. The relations that matter are the transitive and well-founded ones. That property, `Good R`{.Agda} below, is a proposition at level `ℓ-suc ℓ`{.Agda}: accessibility evidence glues along irrefutable propositions of level `ℓ`{.Agda}, so it lives one level up. The collapses of these relations are to be bounded by `boundingOrd`{.Agda}, which bounds a family of ordinals indexed by a type of level `ℓ`{.Agda}, so the relations must be collected in a small type.

The description principle does this in two steps. Well-foundedness is not known to be stable, so `Good R`{.Agda} itself has no small copy. Its double negation is stable, and [stable resizing]{.term-ref #stable-resizing}, which the description principle implies, gives that a small copy; a relation together with such a copy is collected. Such a relation is good only up to double negation, which is too weak to collapse it. But `Good R`{.Agda} is then irrefutable, and the description principle says that the hierarchy is a sheaf for the irrefutable propositions of level `ℓ-suc ℓ`{.Agda}. So the collapse images under all proofs of `Good R`{.Agda} glue to one set, and that set is what the bound collects. These are the two uses of `ds`{.Agda} in this chapter.

**Construction** (`small`{.Agda}) A stable proposition `P`{.Agda} at level `ℓ-suc ℓ`{.Agda}, with stability `sP`{.Agda}, has a small copy `small P sP`{.Agda}, the first component of the copy that stable resizing gives to a stable proposition (`stable-small`{.Agda}). The four definitions of the block that begins here are opaque, so that later goals mention `small`{.Agda} and not the instance `ds`{.Agda}.
<!--zh-->
## Hartogs 序数

剩下要提供 Hartogs 输入：对任意环境集合 `a`{.Agda}，一个序数 `μ`{.Agda}，使它的呈现不能单射到 `a`{.Agda} 的呈现中。两条原理在这里相遇，各自承担确定的任务。

Ω♯ 降级通过模块 `Encoding`{.Agda}，给出 `Ω♯ ℓ`{.Agda} 中真值的编码所成的小类型 `Ω`{.Agda}。呈现上的关系是取值于 `Ω`{.Agda} 的函数，所以关系构成等级 `ℓ`{.Agda} 上的类型。我们关心的关系是传递且良基的那些。这一性质，即下面的 `Good R`{.Agda}，是等级 `ℓ-suc ℓ`{.Agda} 上的命题：可及性的证据沿等级 `ℓ`{.Agda} 上的不可反驳命题粘合，因此位于高一级。这些关系的塌缩要由 `boundingOrd`{.Agda} 来取上界，它为由等级 `ℓ`{.Agda} 的类型索引的序数族取上界，所以这些关系必须收集在一个小类型中。

描述原理分两步做到这一点。良基性并不已知是稳定的，所以 `Good R`{.Agda} 本身没有小副本。它的双重否定是稳定的，描述原理所蕴涵的[稳定命题降级]{.term-ref #stable-resizing}为它提供小副本；我们收集的是关系连同这样一个副本。这样的关系只在双重否定的意义下是好的，这不足以塌缩它。但此时 `Good R`{.Agda} 不可反驳，而描述原理说累积层级相对于等级 `ℓ-suc ℓ`{.Agda} 上的不可反驳命题是[层]{.term-ref #sheaf}。于是在 `Good R`{.Agda} 的所有证明之下的塌缩像粘合成一个集合，上界收集的正是这个集合。这就是本章对 `ds`{.Agda} 的两处使用。

**构造** (`small`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上带有稳定性 `sP`{.Agda} 的稳定命题 `P`{.Agda} 有小副本 `small P sP`{.Agda}，即稳定命题降级为稳定命题所给副本的第一分量 (`stable-small`{.Agda})。从这里开始的块中的四个定义是不透明的，使后面的目标提到的是 `small`{.Agda}，而不是实例 `ds`{.Agda}。
<!--ja-->
## Hartogs 順序数

残るのは Hartogs の入力を与えることである。任意の周囲の集合 `a`{.Agda} に対して、提示が `a`{.Agda} の提示へ単射に入らないような順序数 `μ`{.Agda} を作る。ここで二つの原理が出会い、それぞれが定まった役割をもつ。

Ω♯ リサイズは、モジュール `Encoding`{.Agda} を通して、`Ω♯ ℓ`{.Agda} の真理値の符号からなる小さな型 `Ω`{.Agda} を与える。提示の上の関係は `Ω`{.Agda} に値をとる関数なので、関係はレベル `ℓ`{.Agda} の型をなす。重要なのは推移的で整礎な関係である。この性質、すなわち以下の `Good R`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の命題である。到達可能性の証拠はレベル `ℓ`{.Agda} の反論不能な命題に沿って貼り合わされるので、一つ上のレベルに住む。これらの関係の崩壊には `boundingOrd`{.Agda} で上界をとるが、これはレベル `ℓ`{.Agda} の型で添字づけられた順序数の族に上界を与える。したがって関係は小さな型に集めなければならない。

記述原理はこれを二段階で行う。整礎性は安定であるとは分かっていないので、`Good R`{.Agda} 自身は小さな複製をもたない。その二重否定は安定であり、記述原理が導く[安定命題リサイズ]{.term-ref #stable-resizing}がそれに小さな複製を与える。集めるのは、関係とそのような複製の対である。このような関係は二重否定の意味で良いだけであり、それでは崩壊させるには弱すぎる。しかしこのとき `Good R`{.Agda} は反論不能であり、記述原理は、累積階層がレベル `ℓ-suc ℓ`{.Agda} の反論不能な命題に関して層であることを述べる。そこで `Good R`{.Agda} のすべての証明のもとでの崩壊の像は一つの集合に貼り合わされ、上界が集めるのはその集合である。これが本章での `ds`{.Agda} の二つの使い方である。

**構成** (`small`{.Agda}) 安定性 `sP`{.Agda} をもつレベル `ℓ-suc ℓ`{.Agda} の安定な命題 `P`{.Agda} は、小さな複製 `small P sP`{.Agda}、すなわち安定命題リサイズが安定な命題に与える複製の第一成分をもつ (`stable-small`{.Agda})。ここから始まるブロックの四つの定義は不透明であり、後のゴールに現れるのは実例 `ds`{.Agda} ではなく `small`{.Agda} になる。
<!--/-->

```agda
opaque
  small : (P : hProp (ℓ-suc ℓ)) → (⟨ ¬ ¬ P ⟩ → ⟨ P ⟩) → hProp ℓ
  small P sP = stable-small ds P sP .fst
```

<!--en-->
**Lemma** (`smallEquiv`{.Agda}) The second component of the copy is an equivalence between `P`{.Agda} and its small copy.
<!--zh-->
**引理** (`smallEquiv`{.Agda}) 副本的第二分量是 `P`{.Agda} 与它的小副本之间的等价。
<!--ja-->
**補題** (`smallEquiv`{.Agda}) 複製の第二成分は、`P`{.Agda} とその小さな複製の間の同値である。
<!--/-->

```agda
  smallEquiv : (X : hProp (ℓ-suc ℓ)) (sX : ⟨ ¬ ¬ X ⟩ → ⟨ X ⟩) → ⟨ X ⟩ ≃ ⟨ small X sX ⟩
  smallEquiv X sX = stable-small ds X sX .snd
```

<!--en-->
**Construction** (`toSmall`{.Agda} `fromSmall`{.Agda})

- `toSmall`{.Agda} is the forward map of the equivalence, from `P`{.Agda} to its small copy.
- `fromSmall`{.Agda} is its inverse.
<!--zh-->
**构造** (`toSmall`{.Agda} `fromSmall`{.Agda})

- `toSmall`{.Agda} 是该等价的正向映射，从 `P`{.Agda} 到它的小副本。
- `fromSmall`{.Agda} 是它的逆。
<!--ja-->
**構成** (`toSmall`{.Agda} `fromSmall`{.Agda})

- `toSmall`{.Agda} はこの同値の順方向の写像で、`P`{.Agda} からその小さな複製へ向かう。
- `fromSmall`{.Agda} はその逆である。
<!--/-->

```agda
  toSmall : (X : hProp (ℓ-suc ℓ)) (sX : ⟨ ¬ ¬ X ⟩ → ⟨ X ⟩) → ⟨ X ⟩ → ⟨ small X sX ⟩
  toSmall X sX = equivFun (smallEquiv X sX)

  fromSmall : (X : hProp (ℓ-suc ℓ)) (sX : ⟨ ¬ ¬ X ⟩ → ⟨ X ⟩) → ⟨ small X sX ⟩ → ⟨ X ⟩
  fromSmall X sX = invEq (smallEquiv X sX)
```

<!--en-->
The encoding of truth values is opened for the rest of the chapter. It provides the small type `Ω`{.Agda}, the equivalence `decode`{.Agda} to `Ω♯ ℓ`{.Agda}, its inverse `code`{.Agda}, and the law `decode-code`{.Agda}.
<!--zh-->
从这里起，真值的编码在本章其余部分保持打开。它提供小类型 `Ω`{.Agda}、到 `Ω♯ ℓ`{.Agda} 的等价 `decode`{.Agda}、其逆 `code`{.Agda} 以及规律 `decode-code`{.Agda}。
<!--ja-->
真理値の符号化を、本章の残りのために開く。これは小さな型 `Ω`{.Agda}、`Ω♯ ℓ`{.Agda} への同値 `decode`{.Agda}、その逆 `code`{.Agda}、法則 `decode-code`{.Agda} を与える。
<!--/-->

```agda
open Encoding Ω♯r
```

<!--en-->
The module below fixes the set `a`{.Agda}. Its first stage collects the transitive well-founded relations on `⟪ a ⟫`{.Agda}. The second stage collapses each of them to an ordinal, and the third bounds the collapses by `μ`{.Agda}. The last stage shows that an injection of `μ`{.Agda} into `a`{.Agda} is impossible.
<!--zh-->
下面的模块固定集合 `a`{.Agda}。第一阶段收集 `⟪ a ⟫`{.Agda} 上的传递良基关系。第二阶段把其中每个关系塌缩成序数，第三阶段取 `μ`{.Agda} 作为这些塌缩的上界。最后一个阶段证明 `μ`{.Agda} 不可能单射到 `a`{.Agda} 中。
<!--ja-->
次のモジュールは集合 `a`{.Agda} を固定する。第一段階では `⟪ a ⟫`{.Agda} の上の推移的で整礎な関係を集める。第二段階ではそれぞれを順序数に崩壊させ、第三段階で崩壊の上界 `μ`{.Agda} をとる。最後の段階で、`μ`{.Agda} が `a`{.Agda} へ単射に入ることはありえないと示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Hartogs (a : V♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`Rel`{.Agda}) A relation on the presentation of `a`{.Agda} is a function that assigns a small truth value code to each pair of indices.
<!--zh-->
**构造** (`Rel`{.Agda}) `a`{.Agda} 的呈现上的关系，是给每一对索引指定一个小真值编码的函数。
<!--ja-->
**構成** (`Rel`{.Agda}) `a`{.Agda} の提示の上の関係とは、各添字の対に小さな真理値の符号を割り当てる関数である。
<!--/-->

```agda
  Rel : Type ℓ
  Rel = ⟪ a ⟫ → ⟪ a ⟫ → Ω
```

<!--en-->
**Construction** (`Holds`{.Agda}) A relation `R`{.Agda} holds at `x`{.Agda} and `y`{.Agda} when the truth value decoded from `R x y`{.Agda} holds. The result is a type at level `ℓ`{.Agda}, and it is a proposition because decoded truth values are null propositions.
<!--zh-->
**构造** (`Holds`{.Agda}) 关系 `R`{.Agda} 在 `x`{.Agda} 与 `y`{.Agda} 处成立，当从 `R x y`{.Agda} 解码出的真值成立。其结果是等级 `ℓ`{.Agda} 上的类型，并且是命题，因为解码出的真值是零化命题。
<!--ja-->
**構成** (`Holds`{.Agda}) 関係 `R`{.Agda} が `x`{.Agda} と `y`{.Agda} で成り立つとは、`R x y`{.Agda} から復号された真理値が成り立つことである。結果はレベル `ℓ`{.Agda} の型であり、復号された真理値は零化命題なので命題である。
<!--/-->

```agda
  Holds : Rel → ⟪ a ⟫ → ⟪ a ⟫ → Type ℓ
  Holds R x y = ⟨ decode (R x y) ⟩♯
```

<!--en-->
**Definition** (`Good`{.Agda}) The relations to collect are the transitive and well-founded ones. Transitivity is the usual law for `Holds R`{.Agda}, and well-foundedness is the sheafified one, `Sheafified.WellFounded♯`{.Agda}, of the relation `Holds R`{.Agda} and the level `ℓ`{.Agda}. The pair is private.
<!--zh-->
**定义** (`Good`{.Agda}) 要收集的关系是传递且良基的那些。传递性是 `Holds R`{.Agda} 的通常定律，良基性是关于关系 `Holds R`{.Agda} 与等级 `ℓ`{.Agda} 的层化良基性 `Sheafified.WellFounded♯`{.Agda}。这个二元组是私有的。
<!--ja-->
**定義** (`Good`{.Agda}) 集める関係は推移的で整礎なものである。推移性は `Holds R`{.Agda} についての通常の法則であり、整礎性は関係 `Holds R`{.Agda} とレベル `ℓ`{.Agda} についての層化された整礎性 `Sheafified.WellFounded♯`{.Agda} である。この対は非公開である。
<!--/-->

```agda
  private
    Good : Rel → hProp (ℓ-suc ℓ)
    Good R = (({x y z : ⟪ a ⟫} → Holds R x y → Holds R y z → Holds R x z)
             × Sheafified.WellFounded♯ (Holds R) ℓ)
```

<!--en-->
That the pair is a proposition has two sources. Transitivity is an implicit dependent function into propositions, because every decoded truth value is a proposition, and accessibility is a proposition by `Sheafified.isPropAcc♯`{.Agda}.
<!--zh-->
这个二元组是命题，有两个来源。传递性是取值于命题的隐式依值函数，因为每个解码出的真值都是命题；可及性是命题，由 `Sheafified.isPropAcc♯`{.Agda} 保证。
<!--ja-->
この対が命題であることには二つの源がある。推移性は命題に値をとる暗黙の依存関数であり、復号された真理値がすべて命題だからである。到達可能性は `Sheafified.isPropAcc♯`{.Agda} により命題である。
<!--/-->

```agda
           , isProp× (isPropImplicitΠ λ x → isPropImplicitΠ λ y → isPropImplicitΠ λ z →
                        isPropΠ λ (_ : Holds R x y) → isPropΠ λ (_ : Holds R y z) → decode (R x z) .fst .snd)
                     (isPropΠ λ x → Sheafified.isPropAcc♯ (Holds R) ℓ {x})
```

<!--en-->
**Definition** (`WFR`{.Agda}) A well-founded relation is a relation together with an element of the small copy of `¬ ¬ Good R`{.Agda}. A double negation is stable, since a fourfold negation implies a double one, so the copy exists. Because it lives at level `ℓ`{.Agda}, the type `WFR`{.Agda} lives at level `ℓ`{.Agda} too, and this is the smallness that the bounding step needs.
<!--zh-->
**定义** (`WFR`{.Agda}) 良基关系是一个关系，连同 `¬ ¬ Good R`{.Agda} 的小副本中的一个元素。双重否定是稳定的，因为四重否定蕴涵双重否定，所以这个副本存在。因为它位于等级 `ℓ`{.Agda}，类型 `WFR`{.Agda} 也位于等级 `ℓ`{.Agda}，这正是取上界的步骤所需要的小性。
<!--ja-->
**定義** (`WFR`{.Agda}) 整礎な関係とは、関係と、`¬ ¬ Good R`{.Agda} の小さな複製の要素との対である。二重否定は安定である。四重の否定は二重の否定を導くからである。したがってこの複製は存在する。それがレベル `ℓ`{.Agda} にあるので、型 `WFR`{.Agda} もレベル `ℓ`{.Agda} にあり、これが上界をとる段階の必要とする小ささである。
<!--/-->

```agda
  WFR : Type ℓ
  WFR = Σ[ R ∶ Rel ] ⟨ small (¬ ¬ Good R) (λ f k → f λ g → g k) ⟩
```

<!--en-->
The second stage fixes a relation `R`{.Agda} together with a proof `good`{.Agda} that it is transitive and well-founded, and collapses it.
<!--zh-->
第二阶段固定一个关系 `R`{.Agda} 连同它传递且良基的证明 `good`{.Agda}，并塌缩它。
<!--ja-->
第二段階では、関係 `R`{.Agda} と、それが推移的で整礎であることの証明 `good`{.Agda} を固定して崩壊させる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Col (R : Rel) (good : ⟨ Good R ⟩) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`_≺_`{.Agda}) The relation `x ≺ y`{.Agda} abbreviates `Holds R x y`{.Agda}.
<!--zh-->
**构造** (`_≺_`{.Agda}) 关系 `x ≺ y`{.Agda} 是 `Holds R x y`{.Agda} 的简写。
<!--ja-->
**構成** (`_≺_`{.Agda}) 関係 `x ≺ y`{.Agda} は `Holds R x y`{.Agda} の略記である。
<!--/-->

```agda
    _≺_ : ⟪ a ⟫ → ⟪ a ⟫ → Type ℓ
    x ≺ y = Holds R x y
```

<!--en-->
**Lemma** (`≺-trans`{.Agda}) The relation is transitive: this is the first component of `good`{.Agda}.
<!--zh-->
**引理** (`≺-trans`{.Agda}) 这个关系是传递的：这是 `good`{.Agda} 的第一分量。
<!--ja-->
**補題** (`≺-trans`{.Agda}) この関係は推移的である。これは `good`{.Agda} の第一成分である。
<!--/-->

```agda
    ≺-trans : {x y z : ⟪ a ⟫} → x ≺ y → y ≺ z → x ≺ z
    ≺-trans = good .fst
```

<!--en-->
**Lemma** (`≺-wf`{.Agda}) The relation is well-founded in the sheafified sense: this is the second component of `good`{.Agda}.
<!--zh-->
**引理** (`≺-wf`{.Agda}) 这个关系在层化的意义下是良基的：这是 `good`{.Agda} 的第二分量。
<!--ja-->
**補題** (`≺-wf`{.Agda}) この関係は層化の意味で整礎である。これは `good`{.Agda} の第二成分である。
<!--/-->

```agda
    ≺-wf : Sheafified.WellFounded♯ _≺_ ℓ
    ≺-wf = good .snd
```

<!--en-->
The Mostowski collapse needs exactly these two properties. The function `col`{.Agda} sends a point `p`{.Agda} to the set of collapse values of its predecessors, and `col-eq`{.Agda} records this equation. Membership between collapse values is the relation: `col-in`{.Agda} gives `col r ∈ col p`{.Agda} from `r ≺ p`{.Agda}, and `col-out`{.Agda} recovers, in the sheaf existential, a predecessor of every member of `col p`{.Agda}. Every collapse value is an ordinal (`col-ord`{.Agda}).
<!--zh-->
Mostowski 塌缩恰好需要这两条性质。函数 `col`{.Agda} 把点 `p`{.Agda} 送到其前驱的塌缩值所成的集合，`col-eq`{.Agda} 记录这一等式。塌缩值之间的成员关系就是这个关系：`col-in`{.Agda} 由 `r ≺ p`{.Agda} 给出 `col r ∈ col p`{.Agda}，`col-out`{.Agda} 则在层化存在量化中还原出 `col p`{.Agda} 的每个元素的一个前驱。每个塌缩值都是序数 (`col-ord`{.Agda})。
<!--ja-->
Mostowski 崩壊が必要とするのは、まさにこの二つの性質である。関数 `col`{.Agda} は点 `p`{.Agda} を、その前者の崩壊値の集合へ送り、`col-eq`{.Agda} はこの等式を記録する。崩壊値の間の帰属関係はこの関係にほかならない。`col-in`{.Agda} は `r ≺ p`{.Agda} から `col r ∈ col p`{.Agda} を与え、`col-out`{.Agda} は層化存在量化の中で `col p`{.Agda} の各要素の前者を回復する。すべての崩壊値は順序数である (`col-ord`{.Agda})。
<!--/-->

```agda
    open Mostowski ⟪ a ⟫ _≺_ ≺-wf ≺-trans public using ( col; col-eq; col-in; col-out; col-ord )
```

<!--en-->
**Construction** (`ot`{.Agda}) The image of the collapse is the set of all collapse values, indexed by the presentation of `a`{.Agda}. The name suggests an order type, but the relation need not be linear, and no uniqueness or isomorphism theorem is claimed. What matters is that the image is an ordinal.
<!--zh-->
**构造** (`ot`{.Agda}) 塌缩的像是全部塌缩值所成的集合，以 `a`{.Agda} 的呈现为索引。这个名字让人联想到序型，但该关系不必是线性的，这里也不主张任何唯一性或同构定理。重要的是这个像是序数。
<!--ja-->
**構成** (`ot`{.Agda}) 崩壊の像は、`a`{.Agda} の提示で添字づけられた、すべての崩壊値の集合である。この名前は順序型を連想させるが、関係は線形とは限らず、一意性や同型の定理も主張しない。重要なのは、この像が順序数であることである。
<!--/-->

```agda
    ot : V♯
    ot = sett ⟪ a ⟫ col
```

<!--en-->
**Lemma** (`ot-in`{.Agda}) Each collapse value belongs to the image. The witness is the index `p`{.Agda} together with `refl`{.Agda}, wrapped by `∣_∣♯`{.Agda}, because membership in an image only remembers that some index exists.
<!--zh-->
**引理** (`ot-in`{.Agda}) 每个塌缩值都属于这个像。见证是索引 `p`{.Agda} 连同 `refl`{.Agda}，由 `∣_∣♯`{.Agda} 包装，因为属于一个像，只记得存在某个索引。
<!--ja-->
**補題** (`ot-in`{.Agda}) 各崩壊値は像に属する。証人は添字 `p`{.Agda} と `refl`{.Agda} の対であり、`∣_∣♯`{.Agda} で包まれる。像への所属は、ある添字が存在することしか覚えていないからである。
<!--/-->

```agda
    ot-in : (p : ⟪ a ⟫) → col p ∈ᵗ ot
    ot-in p = ∣ p , refl ∣♯
```

<!--en-->
**Lemma** (`ot-ord`{.Agda}) The image is an ordinal. Its two components are shown separately and named `mem`{.Agda}, for the transitivity of the members, and `tr`{.Agda}, for the transitivity of the image.
<!--zh-->
**引理** (`ot-ord`{.Agda}) 这个像是序数。它的两个分量分别证明并命名：`mem`{.Agda} 表示元素的传递性，`tr`{.Agda} 表示像本身的传递性。
<!--ja-->
**補題** (`ot-ord`{.Agda}) 像は順序数である。二つの成分を別々に示し、要素の推移性を `mem`{.Agda}、像自身の推移性を `tr`{.Agda} と名付ける。
<!--/-->

```agda
    ot-ord : IsOrd ot
    ot-ord = tr , mem
      where
```

<!--en-->
Every member of the image is transitive. A member `x`{.Agda} of the image is merely a collapse value, and transitivity is a null proposition, so `rec♯`{.Agda} lets us suppose that `x`{.Agda} is `col p`{.Agda} for an index `p`{.Agda}. That value is an ordinal by `col-ord`{.Agda}, and transport along the equation gives transitivity of `x`{.Agda}.
<!--zh-->
像的每个元素都是传递的。像的元素 `x`{.Agda} 仅仅是某个塌缩值，而传递性是零化命题，所以 `rec♯`{.Agda} 允许我们假设 `x`{.Agda} 对某个索引 `p`{.Agda} 就是 `col p`{.Agda}。该值由 `col-ord`{.Agda} 是序数，沿等式传输即得 `x`{.Agda} 的传递性。
<!--ja-->
像の各要素は推移的である。像の要素 `x`{.Agda} は単にある崩壊値であり、推移性は零化命題なので、`rec♯`{.Agda} により、ある添字 `p`{.Agda} について `x`{.Agda} が `col p`{.Agda} であると仮定してよい。その値は `col-ord`{.Agda} により順序数であり、等式に沿って輸送すれば `x`{.Agda} の推移性が得られる。
<!--/-->

```agda
      mem : (x : V♯) → x ∈ᵗ ot → isTransV x
      mem x x∈ = rec♯ (isTransVₚ x) (nullIsTransV x)
        (λ z → subst isTransV (z .snd) (col-ord (z .fst) .fst)) x∈
```

<!--en-->
The image itself is transitive. Let `y ∈ x`{.Agda} with `x`{.Agda} in the image. The goal `y ∈ ot`{.Agda} is a null proposition, so `rec♯`{.Agda} lets us suppose that `x`{.Agda} is `col p`{.Agda}; this supposition is the function `outer`{.Agda}, defined next.
<!--zh-->
像本身是传递的。设 `y ∈ x`{.Agda}，其中 `x`{.Agda} 属于像。目标 `y ∈ ot`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 允许我们假设 `x`{.Agda} 是 `col p`{.Agda}；这个假设就是函数 `outer`{.Agda}，下面给出。
<!--ja-->
像自身も推移的である。`x`{.Agda} が像に属し、`y ∈ x`{.Agda} とする。目標 `y ∈ ot`{.Agda} は零化命題なので、`rec♯`{.Agda} により `x`{.Agda} が `col p`{.Agda} であると仮定してよい。この仮定が関数 `outer`{.Agda} であり、次に定義する。
<!--/-->

```agda
      tr : isTransV ot
      tr {x} {y} y∈x x∈ot = rec♯ ((y ∈ ot) .fst) ((y ∈ ot) .snd) outer x∈ot
        where
```

<!--en-->
Given `p`{.Agda} and the equation `col p ≡ x`{.Agda}, the elimination rule `col-out`{.Agda} presents `y`{.Agda}, in a second sheaf existential, as `col r`{.Agda} for a predecessor `r`{.Agda} of `p`{.Agda}. The goal is again null, so we may suppose such an `r`{.Agda}. Since `col r`{.Agda} belongs to the image by `ot-in`{.Agda}, so does `y`{.Agda}, after transport along the equation.
<!--zh-->
给定 `p`{.Agda} 与等式 `col p ≡ x`{.Agda}，消去规则 `col-out`{.Agda} 在第二个层化存在量化中，把 `y`{.Agda} 呈现为 `p`{.Agda} 的某个前驱 `r`{.Agda} 的 `col r`{.Agda}。目标同样是零化命题，所以可以假设有这样的 `r`{.Agda}。由于 `col r`{.Agda} 由 `ot-in`{.Agda} 属于像，沿等式传输后 `y`{.Agda} 也属于像。
<!--ja-->
`p`{.Agda} と等式 `col p ≡ x`{.Agda} が与えられたとき、除去規則 `col-out`{.Agda} は、第二の層化存在量化の中で、`y`{.Agda} を `p`{.Agda} のある前者 `r`{.Agda} についての `col r`{.Agda} として提示する。目標はやはり零化命題なので、そのような `r`{.Agda} を仮定してよい。`col r`{.Agda} は `ot-in`{.Agda} により像に属するので、等式に沿った輸送の後、`y`{.Agda} も像に属する。
<!--/-->

```agda
        outer : Σ[ p ∶ ⟪ a ⟫ ] (col p ≡ x) → y ∈ᵗ ot
        outer (p , e) = rec♯ ((y ∈ ot) .fst) ((y ∈ ot) .snd)
          (λ z → subst (_∈ᵗ ot) ((z .snd) .snd) (ot-in (z .fst)))
          (col-out p y (subst (y ∈ᵗ_) (sym e) y∈x))
```

</div>
</details>

<!--en-->
An element `w`{.Agda} of `WFR`{.Agda} carries only the small copy of `¬ ¬ Good R`{.Agda}, so the collapse cannot be applied to it directly. Read back by `fromSmall`{.Agda}, the copy says that `Good R`{.Agda} is irrefutable, which is the hypothesis `irr`{.Agda} below. Under every proof of `Good R`{.Agda} the collapse has an image, and the hierarchy is a sheaf for the irrefutable propositions of its own level `ℓ-suc ℓ`{.Agda}, which is what the description principle `ds`{.Agda} says. So these images glue to one set.
<!--zh-->
`WFR`{.Agda} 的元素 `w`{.Agda} 只带有 `¬ ¬ Good R`{.Agda} 的小副本，所以塌缩不能直接作用于它。经 `fromSmall`{.Agda} 读回之后，副本说 `Good R`{.Agda} 不可反驳，这就是下面的前提 `irr`{.Agda}。在 `Good R`{.Agda} 的每个证明之下塌缩都有一个像，而累积层级相对于其自身等级 `ℓ-suc ℓ`{.Agda} 上的不可反驳命题是[层]{.term-ref #sheaf}，这正是描述原理 `ds`{.Agda} 所说的。于是这些像粘合成一个集合。
<!--ja-->
`WFR`{.Agda} の要素 `w`{.Agda} がもつのは `¬ ¬ Good R`{.Agda} の小さな複製だけなので、崩壊を直接適用することはできない。`fromSmall`{.Agda} で読み戻すと、複製は `Good R`{.Agda} が反論不能であることを述べる。これが以下の仮定 `irr`{.Agda} である。`Good R`{.Agda} の各証明のもとで崩壊は像をもち、累積階層は自分のレベル `ℓ-suc ℓ`{.Agda} の反論不能な命題に関して層である。これが記述原理 `ds`{.Agda} の述べることである。そこでこれらの像は一つの集合に貼り合わされる。
<!--/-->

```agda
  private
    irr : (w : WFR) → isIrrefutable (Good (w .fst))
    irr w = fromSmall (¬ ¬ Good (w .fst)) (λ f k → f λ g → g k) (w .snd)
```

<!--en-->
**Construction** (`image`{.Agda}) The image of a well-founded relation is the gluing, by `glueSheaf`{.Agda} at `ds`{.Agda}, of the collapse images `Col.ot (w .fst)`{.Agda} along the irrefutable proposition `Good (w .fst)`{.Agda}.
<!--zh-->
**构造** (`image`{.Agda}) 良基关系的像，是用 `ds`{.Agda} 处的 `glueSheaf`{.Agda} 把塌缩像 `Col.ot (w .fst)`{.Agda} 沿不可反驳命题 `Good (w .fst)`{.Agda} 粘合的结果。
<!--ja-->
**構成** (`image`{.Agda}) 整礎な関係の像は、崩壊の像 `Col.ot (w .fst)`{.Agda} を、反論不能な命題 `Good (w .fst)`{.Agda} に沿って、`ds`{.Agda} での `glueSheaf`{.Agda} により貼り合わせたものである。
<!--/-->

```agda
  image : WFR → V♯
  image w = glueSheaf ds (Good (w .fst)) (irr w) (Col.ot (w .fst))
```

<!--en-->
**Lemma** (`image-β`{.Agda}) Under a proof `g`{.Agda} of `Good (w .fst)`{.Agda}, the image is the collapse image `Col.ot (w .fst) g`{.Agda}. This is the computation law `glueSheaf-β`{.Agda} of the gluing.
<!--zh-->
**引理** (`image-β`{.Agda}) 在 `Good (w .fst)`{.Agda} 的证明 `g`{.Agda} 之下，像就是塌缩像 `Col.ot (w .fst) g`{.Agda}。这是粘合的计算律 `glueSheaf-β`{.Agda}。
<!--ja-->
**補題** (`image-β`{.Agda}) `Good (w .fst)`{.Agda} の証明 `g`{.Agda} のもとで、像は崩壊の像 `Col.ot (w .fst) g`{.Agda} である。これは貼り合わせの計算法則 `glueSheaf-β`{.Agda} である。
<!--/-->

```agda
  image-β : (w : WFR) (g : ⟨ Good (w .fst) ⟩) → image w ≡ Col.ot (w .fst) g
  image-β w = glueSheaf-β ds (Good (w .fst)) (irr w) (Col.ot (w .fst))
```

<!--en-->
**Lemma** (`image-ord`{.Agda}) The image is an ordinal. Being an ordinal is stable (`stableIsOrd`{.Agda}), so it suffices to refute its failure. Under a proof `g`{.Agda} of the irrefutable `Good (w .fst)`{.Agda}, the image is the collapse image, which is an ordinal by `Col.ot-ord`{.Agda}.
<!--zh-->
**引理** (`image-ord`{.Agda}) 像是序数。是序数这一性质是稳定的 (`stableIsOrd`{.Agda})，所以只需反驳它不成立。在不可反驳的 `Good (w .fst)`{.Agda} 的证明 `g`{.Agda} 之下，像就是塌缩像，而塌缩像由 `Col.ot-ord`{.Agda} 是序数。
<!--ja-->
**補題** (`image-ord`{.Agda}) 像は順序数である。順序数であることは安定なので (`stableIsOrd`{.Agda})、それが成り立たないことを反駁すれば足りる。反論不能な `Good (w .fst)`{.Agda} の証明 `g`{.Agda} のもとで、像は崩壊の像であり、`Col.ot-ord`{.Agda} により順序数である。
<!--/-->

```agda
  image-ord : (w : WFR) → IsOrd (image w)
  image-ord w = stableIsOrd (image w) λ k →
    irr w λ g → k (subst IsOrd (sym (image-β w g)) (Col.ot-ord (w .fst) g))
```

<!--en-->
The third stage bounds the images. The type `WFR`{.Agda} is small, so the family `image`{.Agda}, indexed by `WFR`{.Agda}, is a small family of ordinals. This is where the smallness of `WFR`{.Agda}, and with it stable resizing, enters the construction.

**Construction** (`bound`{.Agda}) The bounding principle `boundingOrd`{.Agda} returns a bounding ordinal `β`{.Agda} with `image w ∈ β`{.Agda} for every `w`{.Agda}, together with the proof that `β`{.Agda} is an ordinal. The bound is private, and the names below project its components.
<!--zh-->
第三阶段为这些像取上界。类型 `WFR`{.Agda} 是小的，所以由 `WFR`{.Agda} 索引的族 `image`{.Agda} 是序数的小族。`WFR`{.Agda} 的小性，连同稳定命题降级，正是在这里进入构造的。

**构造** (`bound`{.Agda}) 上界原理 `boundingOrd`{.Agda} 返回一个上界序数 `β`{.Agda}，使对每个 `w`{.Agda} 都有 `image w ∈ β`{.Agda}，并附带 `β`{.Agda} 是序数的证明。这个界是私有的，下面的名字是它的各个分量的投影。
<!--ja-->
第三段階では像の上界をとる。型 `WFR`{.Agda} は小さいので、`WFR`{.Agda} で添字づけられた族 `image`{.Agda} は、順序数の小さな族である。`WFR`{.Agda} の小ささ、したがって安定命題リサイズは、ここで構成に入る。

**構成** (`bound`{.Agda}) 上界の原理 `boundingOrd`{.Agda} は、すべての `w`{.Agda} について `image w ∈ β`{.Agda} となる上界順序数 `β`{.Agda} を、`β`{.Agda} が順序数であることの証明とともに返す。この上界は非公開であり、以下の名前はその成分の射影である。
<!--/-->

```agda
  private
    bound : Σ[ β ∶ V♯ ] (IsOrd β × ((w : WFR) → image w ∈ᵗ β))
    bound = boundingOrd WFR image image-ord
```

<!--en-->
**Construction** (`μ`{.Agda}) The Hartogs candidate is the first component of the bound.
<!--zh-->
**构造** (`μ`{.Agda}) Hartogs 候选是这个界的第一分量。
<!--ja-->
**構成** (`μ`{.Agda}) Hartogs の候補は、この上界の第一成分である。
<!--/-->

```agda
  μ : V♯
  μ = bound .fst
```

<!--en-->
**Lemma** (`μ-ord`{.Agda}) The candidate is an ordinal.
<!--zh-->
**引理** (`μ-ord`{.Agda}) 这个候选是序数。
<!--ja-->
**補題** (`μ-ord`{.Agda}) この候補は順序数である。
<!--/-->

```agda
  μ-ord : IsOrd μ
  μ-ord = bound .snd .fst
```

<!--en-->
**Lemma** (`ot∈μ`{.Agda}) The image of every well-founded relation belongs to `μ`{.Agda}. This is half of the final contradiction, supplied in advance.
<!--zh-->
**引理** (`ot∈μ`{.Agda}) 每个良基关系的像都属于 `μ`{.Agda}。这是最终矛盾的一半，预先备好。
<!--ja-->
**補題** (`ot∈μ`{.Agda}) すべての整礎な関係の像は `μ`{.Agda} に属する。これは最終的な矛盾の半分であり、あらかじめ用意される。
<!--/-->

```agda
  ot∈μ : (w : WFR) → image w ∈ᵗ μ
  ot∈μ = bound .snd .snd
```

<!--en-->
The last stage shows that `μ`{.Agda} does not inject into `a`{.Agda}. Suppose `f`{.Agda} is such an injection. The injection pulls the membership relation of `μ`{.Agda} back to a relation on `⟪ a ⟫`{.Agda}, which turns out to be well-founded and transitive and thus is an element of `WFR`{.Agda}. Its collapse reproduces the members of `μ`{.Agda}, so `μ`{.Agda} is included in the collapse image, and the image, which belongs to `μ`{.Agda} by `ot∈μ`{.Agda}, belongs to itself. The module fixes the injection `f`{.Agda}.
<!--zh-->
最后一个阶段证明 `μ`{.Agda} 不能单射到 `a`{.Agda} 中。设 `f`{.Agda} 是这样的单射。这个单射把 `μ`{.Agda} 的成员关系拉回成 `⟪ a ⟫`{.Agda} 上的关系，而该关系是良基且传递的，因此是 `WFR`{.Agda} 的元素。它的塌缩重现 `μ`{.Agda} 的元素，所以 `μ`{.Agda} 包含于塌缩像，而塌缩像由 `ot∈μ`{.Agda} 属于 `μ`{.Agda}，于是塌缩像属于它自己。该模块固定单射 `f`{.Agda}。
<!--ja-->
最後の段階では、`μ`{.Agda} が `a`{.Agda} へ単射に入らないことを示す。そのような単射を `f`{.Agda} とする。この単射は `μ`{.Agda} の帰属関係を `⟪ a ⟫`{.Agda} の上の関係へ引き戻し、その関係は整礎かつ推移的であることが分かるので、`WFR`{.Agda} の要素である。その崩壊は `μ`{.Agda} の要素を再現するので、`μ`{.Agda} は崩壊の像に含まれ、`ot∈μ`{.Agda} により `μ`{.Agda} に属する像は自分自身に属することになる。このモジュールは単射 `f`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module NoInj (f : ⟪ μ ⟫ ↪ ⟪ a ⟫) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`F`{.Agda} `F-emb`{.Agda})

- `F`{.Agda} is the underlying function of the injection.
- `F-emb`{.Agda} says that `F`{.Agda} is an embedding, because `⟪ a ⟫`{.Agda} is a set and `F`{.Agda} is injective into it.
<!--zh-->
**构造** (`F`{.Agda} `F-emb`{.Agda})

- `F`{.Agda} 是该单射的底层函数。
- `F-emb`{.Agda} 说明 `F`{.Agda} 是嵌入，因为 `⟪ a ⟫`{.Agda} 是集合，而 `F`{.Agda} 单射到其中。
<!--ja-->
**構成** (`F`{.Agda} `F-emb`{.Agda})

- `F`{.Agda} は単射の基礎となる関数である。
- `F-emb`{.Agda} は `F`{.Agda} が埋め込みであることを述べる。`⟪ a ⟫`{.Agda} が集合であり、`F`{.Agda} がその中へ単射だからである。
<!--/-->

```agda
    F : ⟪ μ ⟫ → ⟪ a ⟫
    F = f .fst

    F-emb : isEmbedding F
    F-emb = injEmbedding (isSet⟪⟫ a) (λ {x} {y} e → f .snd x y e)
```

<!--en-->
**Construction** (`Fib`{.Agda}) The fibre of `F`{.Agda} over a point `x`{.Agda} of `⟪ a ⟫`{.Agda} consists of an index of `μ`{.Agda} that `F`{.Agda} maps to `x`{.Agda}. An element of `Fib x`{.Agda} presents `x`{.Agda} as lying in the image of `F`{.Agda}.
<!--zh-->
**构造** (`Fib`{.Agda}) `F`{.Agda} 在 `⟪ a ⟫`{.Agda} 的点 `x`{.Agda} 上的纤维，由被 `F`{.Agda} 映到 `x`{.Agda} 的 `μ`{.Agda} 的索引构成。`Fib x`{.Agda} 的一个元素把 `x`{.Agda} 呈现为落在 `F`{.Agda} 的像之中。
<!--ja-->
**構成** (`Fib`{.Agda}) `⟪ a ⟫`{.Agda} の点 `x`{.Agda} の上での `F`{.Agda} のファイバーは、`F`{.Agda} が `x`{.Agda} へ写す `μ`{.Agda} の添字からなる。`Fib x`{.Agda} の要素は、`x`{.Agda} が `F`{.Agda} の像にあることを提示する。
<!--/-->

```agda
    Fib : ⟪ a ⟫ → Type ℓ
    Fib x = Σ[ m ∶ ⟪ μ ⟫ ] (F m ≡ x)
```

<!--en-->
**Lemma** (`isPropFib`{.Agda}) Every fibre is a proposition, since an embedding has propositional fibres. Hence two presentations of a point of the image by possibly different indices are equal. This aligns the representatives of the point and chooses nothing outside the image.
<!--zh-->
**引理** (`isPropFib`{.Agda}) 每个纤维都是命题，因为嵌入的纤维是命题。所以用可能不同的索引对像中同一个点所作的两个呈现是相等的。这使该点的代表对齐，而不在像之外选取任何东西。
<!--ja-->
**補題** (`isPropFib`{.Agda}) 埋め込みのファイバーは命題なので、どのファイバーも命題である。したがって、像の一点を、異なるかもしれない添字で二通りに提示しても、二つは等しい。これは点の代表をそろえるが、像の外では何も選ばない。
<!--/-->

```agda
    isPropFib : (x : ⟪ a ⟫) → isProp (Fib x)
    isPropFib = isEmbedding→hasPropFibers F-emb
```

<!--en-->
**Construction** (`PreT`{.Agda}) The pulled-back relation relates `x`{.Agda} to `y`{.Agda} when both lie in the image of `F`{.Agda}, through fibre elements `p`{.Agda} and `q`{.Agda}, and the members of `μ`{.Agda} presented by `p`{.Agda} and `q`{.Agda} satisfy the small membership relation `_∈ₛ_`{.Agda}. A point outside the image therefore has no predecessors and is nobody's predecessor.
<!--zh-->
**构造** (`PreT`{.Agda}) 拉回的关系把 `x`{.Agda} 与 `y`{.Agda} 联系起来，当两者都落在 `F`{.Agda} 的像中，经由纤维元素 `p`{.Agda} 与 `q`{.Agda}，且 `p`{.Agda} 与 `q`{.Agda} 所呈现的 `μ`{.Agda} 的元素满足小成员关系 `_∈ₛ_`{.Agda}。所以像之外的点没有前驱，也不是任何点的前驱。
<!--ja-->
**構成** (`PreT`{.Agda}) 引き戻された関係は、`x`{.Agda} と `y`{.Agda} がどちらも `F`{.Agda} の像にあり、ファイバーの要素 `p`{.Agda} と `q`{.Agda} を通して、それらの提示する `μ`{.Agda} の要素が小さな帰属関係 `_∈ₛ_`{.Agda} を満たすときに、`x`{.Agda} を `y`{.Agda} に関係づける。像の外の点は前者をもたず、誰の前者にもならない。
<!--/-->

```agda
    PreT : ⟪ a ⟫ → ⟪ a ⟫ → Type ℓ
    PreT x y = Σ[ p ∶ Fib x ] Σ[ q ∶ Fib y ] ⟨ ⟪ μ ⟫↪ (p .fst) ∈ₛ ⟪ μ ⟫↪ (q .fst) ⟩
```

<!--en-->
**Lemma** (`isPropPreT`{.Agda}) The relation is a proposition: its two fibre components are propositions by `isPropFib`{.Agda}, and the small membership is a proposition by its own certificate.
<!--zh-->
**引理** (`isPropPreT`{.Agda}) 这个关系是命题：它的两个纤维分量由 `isPropFib`{.Agda} 是命题，小成员关系由其自带的证书是命题。
<!--ja-->
**補題** (`isPropPreT`{.Agda}) この関係は命題である。二つのファイバー成分は `isPropFib`{.Agda} により命題であり、小さな帰属関係はそれ自身の証明書により命題である。
<!--/-->

```agda
    isPropPreT : (x y : ⟪ a ⟫) → isProp (PreT x y)
    isPropPreT x y = isPropΣ (isPropFib x) λ p → isPropΣ (isPropFib y) λ q →
                       (⟪ μ ⟫↪ (p .fst) ∈ₛ ⟪ μ ⟫↪ (q .fst)) .snd
```

<!--en-->
To package the relation as a small truth value it must be a null proposition, and we reach this through sheaves.

**Lemma** (`isSheafFib`{.Agda}) The fibre of `F`{.Agda} is a sheaf. It is the restriction of the sheaf `⟪ μ ⟫`{.Agda} to the indices whose image is `x`{.Agda}, and that condition is null because `⟪ a ⟫`{.Agda} is a sheaf: an equation that holds under every proof of an irrefutable proposition holds outright (`sepSheaf`{.Agda}).
<!--zh-->
要把这个关系打包成小真值，它必须是零化命题，而我们通过层来达到这一点。

**引理** (`isSheafFib`{.Agda}) `F`{.Agda} 的纤维是层。它是层 `⟪ μ ⟫`{.Agda} 限制到像为 `x`{.Agda} 的那些索引上；这个条件是零化的，因为 `⟪ a ⟫`{.Agda} 是层：在不可反驳命题的每个证明之下成立的等式就直接成立 (`sepSheaf`{.Agda})。
<!--ja-->
この関係を小さな真理値として包むには、それが零化命題でなければならず、そのために層を経由する。

**補題** (`isSheafFib`{.Agda}) `F`{.Agda} のファイバーは層である。それは層 `⟪ μ ⟫`{.Agda} を、像が `x`{.Agda} となる添字に制限したものであり、この条件が零化的なのは `⟪ a ⟫`{.Agda} が層だからである。反論不能な命題の各証明のもとで成り立つ等式は、そのまま成り立つ (`sepSheaf`{.Agda})。
<!--/-->

```agda
    isSheafFib : (x : ⟪ a ⟫) → isSheaf ℓ (Fib x)
    isSheafFib x = isSheafΣnull (isSheaf⟪⟫ μ) (λ m → (F m ≡ x) , isSet⟪⟫ a _ _)
      λ m P d → sepSheaf (isSheaf⟪⟫ a) P d (F m) x
```

<!--en-->
**Construction** (`PreT₀`{.Agda}) The pulled-back relation as a truth value in `Ω♯ ℓ`{.Agda}: the proposition `PreT x y`{.Agda} together with a proof that it is null. The first component is `PreT x y`{.Agda} with `isPropPreT`{.Agda}.
<!--zh-->
**构造** (`PreT₀`{.Agda}) 把拉回的关系作为 `Ω♯ ℓ`{.Agda} 中的真值：命题 `PreT x y`{.Agda} 连同它是零化的证明。第一分量是 `PreT x y`{.Agda} 及 `isPropPreT`{.Agda}。
<!--ja-->
**構成** (`PreT₀`{.Agda}) 引き戻された関係を `Ω♯ ℓ`{.Agda} の真理値として表す。命題 `PreT x y`{.Agda} と、それが零化命題であることの証明の対である。第一成分は `PreT x y`{.Agda} と `isPropPreT`{.Agda} である。
<!--/-->

```agda
    PreT₀ : ⟪ a ⟫ → ⟪ a ⟫ → Ω♯ ℓ
    PreT₀ x y = (PreT x y , isPropPreT x y)
```

<!--en-->
The nullness follows from sheaves. A sum over a sheaf of null propositions is a sheaf (`isSheafΣnull`{.Agda}), and a sheaf that is a proposition is null (`isSheaf→null`{.Agda}). Applied twice, once to the fibre over `y`{.Agda} for fixed `p`{.Agda} (the type `Above p`{.Agda}) and once to the fibre over `x`{.Agda}, this reduces nullness to that of the small membership, which is `∈-smallNull`{.Agda}.
<!--zh-->
零化性由层得到。一个层上以零化命题为取值的求和是层 (`isSheafΣnull`{.Agda})，是命题的层是零化的 (`isSheaf→null`{.Agda})。应用两次，一次对固定 `p`{.Agda} 时 `y`{.Agda} 上的纤维 (类型 `Above p`{.Agda})，一次对 `x`{.Agda} 上的纤维，就把零化性归结为小成员关系的零化性，即 `∈-smallNull`{.Agda}。
<!--ja-->
零化性は層から従う。層の上で零化命題に値をとる和は層であり (`isSheafΣnull`{.Agda})、命題である層は零化命題である (`isSheaf→null`{.Agda})。これを二度適用する。一度は `p`{.Agda} を固定したときの `y`{.Agda} の上のファイバー (型 `Above p`{.Agda}) に、もう一度は `x`{.Agda} の上のファイバーに適用すると、零化性は小さな帰属関係の零化性、すなわち `∈-smallNull`{.Agda} に帰着する。
<!--/-->

```agda
              , isSheaf→null (PreT x y , isPropPreT x y)
                  (isSheafΣnull (isSheafFib x) Above λ p →
                    isSheaf→null (Above p) (isSheafΣnull (isSheafFib y) (In p)
                      λ q → ∈-smallNull (⟪ μ ⟫↪ (p .fst)) (⟪ μ ⟫↪ (q .fst))))
```

<!--en-->
The auxiliary families are `In p q`{.Agda}, the small membership of the two presented members, and `Above p`{.Agda}, the sum over the fibre of `y`{.Agda} of `In p q`{.Agda}.
<!--zh-->
辅助的族是 `In p q`{.Agda}，即两个被呈现的元素的小成员关系，以及 `Above p`{.Agda}，即 `In p q`{.Agda} 在 `y`{.Agda} 的纤维上的求和。
<!--ja-->
補助的な族は、提示された二つの要素の小さな帰属関係 `In p q`{.Agda} と、`In p q`{.Agda} を `y`{.Agda} のファイバー上で足し合わせた `Above p`{.Agda} である。
<!--/-->

```agda
      where
      In : Fib x → Fib y → hProp ℓ
      In p q = ⟪ μ ⟫↪ (p .fst) ∈ₛ ⟪ μ ⟫↪ (q .fst)
      Above : Fib x → hProp ℓ
      Above p = (Σ[ q ∶ Fib y ] ⟨ In p q ⟩) , isPropΣ (isPropFib y) λ q → In p q .snd
```

<!--en-->
**Construction** (`R`{.Agda}) The relation `R`{.Agda} is the code of the truth value `PreT₀ x y`{.Agda}, so it belongs to `Rel`{.Agda}. The definition is opaque, and the two maps below are the only way across.
<!--zh-->
**构造** (`R`{.Agda}) 关系 `R`{.Agda} 是真值 `PreT₀ x y`{.Agda} 的编码，所以它属于 `Rel`{.Agda}。这个定义是不透明的，下面的两个映射是仅有的通道。
<!--ja-->
**構成** (`R`{.Agda}) 関係 `R`{.Agda} は真理値 `PreT₀ x y`{.Agda} の符号であり、したがって `Rel`{.Agda} に属する。定義は不透明であり、以下の二つの写像が唯一の通路である。
<!--/-->

```agda
    opaque
      R : Rel
      R x y = code (PreT₀ x y)
```

<!--en-->
**Lemma** (`R→Pre`{.Agda}) If `Holds R x y`{.Agda}, then `PreT x y`{.Agda}. Decoding a code returns the truth value (`decode-code`{.Agda}), so transport along this equation passes from `Holds R x y`{.Agda} to `PreT x y`{.Agda}.
<!--zh-->
**引理** (`R→Pre`{.Agda}) 若 `Holds R x y`{.Agda}，则 `PreT x y`{.Agda}。解码一个编码得回真值 (`decode-code`{.Agda})，所以沿这个等式传输，就从 `Holds R x y`{.Agda} 到达 `PreT x y`{.Agda}。
<!--ja-->
**補題** (`R→Pre`{.Agda}) `Holds R x y`{.Agda} なら `PreT x y`{.Agda} である。符号を復号すると真理値に戻る (`decode-code`{.Agda}) ので、この等式に沿って輸送すれば `Holds R x y`{.Agda} から `PreT x y`{.Agda} に移れる。
<!--/-->

```agda
      R→Pre : (x y : ⟪ a ⟫) → Holds R x y → PreT x y
      R→Pre x y e = subst ⟨_⟩♯ (decode-code (PreT₀ x y)) e
```

<!--en-->
**Lemma** (`Pre→R`{.Agda}) Conversely, `PreT x y`{.Agda} gives `Holds R x y`{.Agda}, by transport along the inverse equation.
<!--zh-->
**引理** (`Pre→R`{.Agda}) 反过来，`PreT x y`{.Agda} 给出 `Holds R x y`{.Agda}，做法是沿逆等式传输。
<!--ja-->
**補題** (`Pre→R`{.Agda}) 逆に、`PreT x y`{.Agda} は `Holds R x y`{.Agda} を与える。逆向きの等式に沿った輸送による。
<!--/-->

```agda
      Pre→R : (x y : ⟪ a ⟫) → PreT x y → Holds R x y
      Pre→R x y h = subst ⟨_⟩♯ (sym (decode-code (PreT₀ x y))) h
```

<!--en-->
**Lemma** (`R-trans`{.Agda}) The relation `R`{.Agda} is transitive. Let `Holds R x y`{.Agda} and `Holds R y z`{.Agda}. By `R→Pre`{.Agda} they unfold to data, and we must build the data for `x`{.Agda} and `z`{.Agda}.
<!--zh-->
**引理** (`R-trans`{.Agda}) 关系 `R`{.Agda} 是传递的。设 `Holds R x y`{.Agda} 与 `Holds R y z`{.Agda}。由 `R→Pre`{.Agda} 它们展开为数据，我们要为 `x`{.Agda} 与 `z`{.Agda} 构造相应的数据。
<!--ja-->
**補題** (`R-trans`{.Agda}) 関係 `R`{.Agda} は推移的である。`Holds R x y`{.Agda} と `Holds R y z`{.Agda} とする。`R→Pre`{.Agda} によりこれらはデータに展開され、`x`{.Agda} と `z`{.Agda} のデータを組み立てる必要がある。
<!--/-->

```agda
    R-trans : {x y z : ⟪ a ⟫} → Holds R x y → Holds R y z → Holds R x z
    R-trans {x} {y} {z} e1 e2 = Pre→R x z (p , r , goal)
      where
```

<!--en-->
The unfolded data are `d1`{.Agda} for the pair `x`{.Agda}, `y`{.Agda} and `d2`{.Agda} for the pair `y`{.Agda}, `z`{.Agda}.
<!--zh-->
展开所得的数据是：关于 `x`{.Agda}、`y`{.Agda} 的 `d1`{.Agda}，以及关于 `y`{.Agda}、`z`{.Agda} 的 `d2`{.Agda}。
<!--ja-->
展開されたデータは、対 `x`{.Agda} と `y`{.Agda} についての `d1`{.Agda} と、対 `y`{.Agda} と `z`{.Agda} についての `d2`{.Agda} である。
<!--/-->

```agda
      d1 : PreT x y
      d1 = R→Pre x y e1
      d2 : PreT y z
      d2 = R→Pre y z e2
```

<!--en-->
The point `x`{.Agda} is presented by the fibre element `p`{.Agda}, the first component of `d1`{.Agda}.
<!--zh-->
点 `x`{.Agda} 由纤维元素 `p`{.Agda} 呈现，它是 `d1`{.Agda} 的第一分量。
<!--ja-->
点 `x`{.Agda} は、`d1`{.Agda} の第一成分であるファイバーの要素 `p`{.Agda} で提示される。
<!--/-->

```agda
      p : Fib x
      p = d1 .fst
```

<!--en-->
The middle point `y`{.Agda} is presented twice, by `q`{.Agda} from `d1`{.Agda} and by `q'`{.Agda} from `d2`{.Agda}.
<!--zh-->
中间的点 `y`{.Agda} 被呈现两次，一次是来自 `d1`{.Agda} 的 `q`{.Agda}，一次是来自 `d2`{.Agda} 的 `q'`{.Agda}。
<!--ja-->
中間の点 `y`{.Agda} は二度提示される。`d1`{.Agda} から来る `q`{.Agda} と、`d2`{.Agda} から来る `q'`{.Agda} である。
<!--/-->

```agda
      q q' : Fib y
      q = (d1 .snd) .fst
      q' = d2 .fst
```

<!--en-->
The point `z`{.Agda} is presented by the fibre element `r`{.Agda}, from `d2`{.Agda}.
<!--zh-->
点 `z`{.Agda} 由来自 `d2`{.Agda} 的纤维元素 `r`{.Agda} 呈现。
<!--ja-->
点 `z`{.Agda} は、`d2`{.Agda} から来るファイバーの要素 `r`{.Agda} で提示される。
<!--/-->

```agda
      r : Fib z
      r = (d2 .snd) .fst
```

<!--en-->
The two fibre elements over `y`{.Agda} are equal by `isPropFib`{.Agda}. The membership of `p`{.Agda} in `q`{.Agda} is therefore transported to a membership of `p`{.Agda} in `q'`{.Agda}, called `h1'`{.Agda}.
<!--zh-->
`y`{.Agda} 上的两个纤维元素由 `isPropFib`{.Agda} 相等。所以 `p`{.Agda} 属于 `q`{.Agda} 的关系被传输成 `p`{.Agda} 属于 `q'`{.Agda}，记作 `h1'`{.Agda}。
<!--ja-->
`y`{.Agda} の上の二つのファイバーの要素は `isPropFib`{.Agda} により等しい。したがって `p`{.Agda} が `q`{.Agda} に属することは、`p`{.Agda} が `q'`{.Agda} に属することへ輸送され、これを `h1'`{.Agda} とする。
<!--/-->

```agda
      h1' : ⟨ ⟪ μ ⟫↪ (p .fst) ∈ₛ ⟪ μ ⟫↪ (q' .fst) ⟩
      h1' = subst (λ t → ⟨ ⟪ μ ⟫↪ (p .fst) ∈ₛ ⟪ μ ⟫↪ (t .fst) ⟩) (isPropFib y q q') ((d1 .snd) .snd)
```

<!--en-->
The set presented by `r`{.Agda} is a member of the ordinal `μ`{.Agda}, so it is a transitive set, called `rTr`{.Agda}.
<!--zh-->
`r`{.Agda} 所呈现的集合是序数 `μ`{.Agda} 的元素，所以是传递集，记作 `rTr`{.Agda}。
<!--ja-->
`r`{.Agda} が提示する集合は順序数 `μ`{.Agda} の要素なので、推移的集合であり、これを `rTr`{.Agda} とする。
<!--/-->

```agda
      rTr : isTransV (⟪ μ ⟫↪ (r .fst))
      rTr = μ-ord .snd (⟪ μ ⟫↪ (r .fst)) (member μ (r .fst))
```

<!--en-->
The small memberships are converted to ambient ones by `∈∈ₛ`{.Agda}. The set presented by `p`{.Agda} belongs to that of `q'`{.Agda}, which belongs to that of `r`{.Agda}, and `rTr`{.Agda} concludes that the set of `p`{.Agda} belongs to the set of `r`{.Agda}. Converting back gives the goal, and `Pre→R`{.Agda} finishes the proof.
<!--zh-->
小成员关系由 `∈∈ₛ`{.Agda} 转换为环境中的成员关系。`p`{.Agda} 所呈现的集合属于 `q'`{.Agda} 的，后者属于 `r`{.Agda} 的，`rTr`{.Agda} 得出 `p`{.Agda} 的集合属于 `r`{.Agda} 的集合。再转换回来即得目标，`Pre→R`{.Agda} 完成证明。
<!--ja-->
小さな帰属関係は `∈∈ₛ`{.Agda} によって周囲の帰属関係に変換される。`p`{.Agda} の提示する集合は `q'`{.Agda} の提示する集合に属し、それは `r`{.Agda} の提示する集合に属し、`rTr`{.Agda} により `p`{.Agda} の集合は `r`{.Agda} の集合に属する。再び変換するとゴールが得られ、`Pre→R`{.Agda} が証明を完成させる。
<!--/-->

```agda
      goal : ⟨ ⟪ μ ⟫↪ (p .fst) ∈ₛ ⟪ μ ⟫↪ (r .fst) ⟩
      goal = ∈∈ₛ {a = ⟪ μ ⟫↪ (p .fst)} {b = ⟪ μ ⟫↪ (r .fst)} .fst
        (rTr (∈∈ₛ {a = ⟪ μ ⟫↪ (p .fst)} {b = ⟪ μ ⟫↪ (q' .fst)} .snd h1')
             (∈∈ₛ {a = ⟪ μ ⟫↪ (q' .fst)} {b = ⟪ μ ⟫↪ (r .fst)} .snd ((d2 .snd) .snd)))
```

<!--en-->
Well-foundedness of `R`{.Agda} is proved with the sheafified accessibility of the relation `Holds R`{.Agda}. The private module `WR`{.Agda} provides `WR.Acc♯`{.Agda}, its constructor `WR.acc`{.Agda} and its nullness `WR.nullAcc♯`{.Agda}.
<!--zh-->
`R`{.Agda} 的良基性借助关系 `Holds R`{.Agda} 的层化可及性证明。私有模块 `WR`{.Agda} 提供 `WR.Acc♯`{.Agda}、构造子 `WR.acc`{.Agda} 以及零化性 `WR.nullAcc♯`{.Agda}。
<!--ja-->
`R`{.Agda} の整礎性は、関係 `Holds R`{.Agda} の層化された到達可能性を使って証明される。非公開モジュール `WR`{.Agda} が `WR.Acc♯`{.Agda}、その構成子 `WR.acc`{.Agda}、零化性 `WR.nullAcc♯`{.Agda} を与える。
<!--/-->

```agda
    private module WR = Sheafified (Holds R) ℓ
```

<!--en-->
**Lemma** (`below`{.Agda}) If `r`{.Agda} is related to `F m`{.Agda} and `p`{.Agda} is a fibre element over `r`{.Agda}, then the set presented by `p`{.Agda} belongs to the set presented by `m`{.Agda}.
<!--zh-->
**引理** (`below`{.Agda}) 若 `r`{.Agda} 与 `F m`{.Agda} 有关系，且 `p`{.Agda} 是 `r`{.Agda} 上的纤维元素，则 `p`{.Agda} 所呈现的集合属于 `m`{.Agda} 所呈现的集合。
<!--ja-->
**補題** (`below`{.Agda}) `r`{.Agda} が `F m`{.Agda} と関係し、`p`{.Agda} が `r`{.Agda} の上のファイバーの要素なら、`p`{.Agda} の提示する集合は `m`{.Agda} の提示する集合に属する。
<!--/-->

```agda
    private

      below : (r : ⟪ a ⟫) (m : ⟪ μ ⟫) → Holds R r (F m) → (p : Fib r)
            → ⟪ μ ⟫↪ (p .fst) ∈ᵗ ⟪ μ ⟫↪ m
```

<!--en-->
**Proof** By `R→Pre`{.Agda}, the relation unfolds to fibre elements over `r`{.Agda} and over `F m`{.Agda} and a small membership between their sets. The fibre elements are equal to `p`{.Agda} and to `(m , refl)`{.Agda} by `isPropFib`{.Agda}, so the membership transports to `p`{.Agda} and `m`{.Agda}, and `∈∈ₛ`{.Agda} converts it into ambient membership.
<!--zh-->
**证明** 由 `R→Pre`{.Agda}，该关系展开为 `r`{.Agda} 与 `F m`{.Agda} 上的纤维元素，以及它们的集合之间的小成员关系。由 `isPropFib`{.Agda}，这两个纤维元素分别等于 `p`{.Agda} 与 `(m , refl)`{.Agda}，所以成员关系传输到 `p`{.Agda} 与 `m`{.Agda}，再由 `∈∈ₛ`{.Agda} 转换为环境中的成员关系。
<!--ja-->
**証明** `R→Pre`{.Agda} により、この関係は `r`{.Agda} と `F m`{.Agda} の上のファイバーの要素と、それらの集合の間の小さな帰属関係に展開される。ファイバーの要素は `isPropFib`{.Agda} によりそれぞれ `p`{.Agda} と `(m , refl)`{.Agda} に等しいので、帰属は `p`{.Agda} と `m`{.Agda} に輸送され、`∈∈ₛ`{.Agda} が周囲の帰属関係へ変換する。
<!--/-->

```agda
      below r m rr p = ∈∈ₛ {a = ⟪ μ ⟫↪ (p .fst)} {b = ⟪ μ ⟫↪ m} .snd
        (subst2 (λ s t → ⟨ ⟪ μ ⟫↪ (s .fst) ∈ₛ ⟪ μ ⟫↪ (t .fst) ⟩)
          (isPropFib r ((R→Pre r (F m) rr) .fst) p)
          (isPropFib (F m) ((R→Pre r (F m) rr) .snd .fst) (m , refl))
          ((R→Pre r (F m) rr) .snd .snd))
```

<!--en-->
**Lemma** (`wfAux`{.Agda}) For every index `m`{.Agda} of `μ`{.Agda}, the point `F m`{.Agda} is accessible. The proof is by well-founded induction on membership in the hierarchy, `Sheafified.induction`{.Agda} with `foundationV`{.Agda}, at the set `⟪ μ ⟫↪ m`{.Agda}.
<!--zh-->
**引理** (`wfAux`{.Agda}) 对 `μ`{.Agda} 的每个索引 `m`{.Agda}，点 `F m`{.Agda} 是可及的。证明对层级中的成员关系作良基归纳，即在集合 `⟪ μ ⟫↪ m`{.Agda} 处使用以 `foundationV`{.Agda} 为据的 `Sheafified.induction`{.Agda}。
<!--ja-->
**補題** (`wfAux`{.Agda}) `μ`{.Agda} の各添字 `m`{.Agda} について、点 `F m`{.Agda} は到達可能である。証明は階層の帰属関係についての整礎帰納法、すなわち集合 `⟪ μ ⟫↪ m`{.Agda} での、`foundationV`{.Agda} に基づく `Sheafified.induction`{.Agda} による。
<!--/-->

```agda
      wfAux : (m : ⟪ μ ⟫) → WR.Acc♯ (F m)
      wfAux m = Sheafified.induction _∈ᵗ_ ℓ foundationV Z nZ step (⟪ μ ⟫↪ m) m refl
        where
```

<!--en-->
**Proof** The induction predicate `Z`{.Agda} at a set `v`{.Agda} says that every index with set `v`{.Agda} has an accessible image. It is a proposition, because accessibility is.
<!--zh-->
**证明** 归纳谓词 `Z`{.Agda} 在集合 `v`{.Agda} 处说：每个以 `v`{.Agda} 为集合的索引，其像都是可及的。它是命题，因为可及性是命题。
<!--ja-->
**証明** 帰納法の述語 `Z`{.Agda} は、集合 `v`{.Agda} において、集合が `v`{.Agda} であるどの添字についてもその像が到達可能であると述べる。到達可能性が命題なので、これは命題である。
<!--/-->

```agda
        Z : V♯ → hProp (ℓ-suc ℓ)
        Z v = ((m : ⟪ μ ⟫) → ⟪ μ ⟫↪ m ≡ v → WR.Acc♯ (F m))
            , isPropΠ λ _ → isPropΠ λ _ → WR.isPropAcc♯
```

<!--en-->
The predicate is null by `Sheafified.nullAcc♯`{.Agda}, as the induction principle for null propositions requires.
<!--zh-->
这个谓词由 `Sheafified.nullAcc♯`{.Agda} 是零化的，这正是针对零化命题的归纳原理所要求的。
<!--ja-->
この述語は `Sheafified.nullAcc♯`{.Agda} により零化的であり、零化命題に対する帰納法の原理が要求するのはこれである。
<!--/-->

```agda
        nZ : (v : V♯) → _
        nZ v P d g m e = WR.nullAcc♯ (F m) P d λ p → g p m e
```

<!--en-->
The induction step builds accessibility of `F m`{.Agda} by `WR.acc`{.Agda}. For each `r`{.Agda} related to `F m`{.Agda}, it applies the induction hypothesis to the set of the fibre element `p r rr`{.Agda}, which lies below `v`{.Agda} by `below`{.Agda}, and transports along the fibre equation of `p r rr`{.Agda}.
<!--zh-->
归纳步骤用 `WR.acc`{.Agda} 构造 `F m`{.Agda} 的可及性。对每个与 `F m`{.Agda} 有关系的 `r`{.Agda}，它对纤维元素 `p r rr`{.Agda} 的集合应用归纳假设，该集合由 `below`{.Agda} 位于 `v`{.Agda} 之下，再沿 `p r rr`{.Agda} 的纤维等式传输。
<!--ja-->
帰納法のステップは `WR.acc`{.Agda} で `F m`{.Agda} の到達可能性を組み立てる。`F m`{.Agda} と関係する各 `r`{.Agda} について、ファイバーの要素 `p r rr`{.Agda} の集合に帰納法の仮定を適用する。この集合は `below`{.Agda} により `v`{.Agda} の下にあり、`p r rr`{.Agda} のファイバーの等式に沿って輸送する。
<!--/-->

```agda
        step : (v : V♯) → ((u : V♯) → u ∈ᵗ v → ⟨ Z u ⟩) → ⟨ Z v ⟩
        step v ih m e = WR.acc λ r rr →
          subst WR.Acc♯ (p r rr .snd)
            (ih (⟪ μ ⟫↪ (p r rr .fst)) (subst (λ t → ⟪ μ ⟫↪ (p r rr .fst) ∈ᵗ t) e (below r m rr (p r rr))) (p r rr .fst) refl)
```

<!--en-->
The fibre element `p r rr`{.Agda} over `r`{.Agda} comes from `R→Pre`{.Agda}.
<!--zh-->
`r`{.Agda} 上的纤维元素 `p r rr`{.Agda} 来自 `R→Pre`{.Agda}。
<!--ja-->
`r`{.Agda} の上のファイバーの要素 `p r rr`{.Agda} は `R→Pre`{.Agda} から来る。
<!--/-->

```agda
          where
          p : (r : ⟪ a ⟫) → Holds R r (F m) → Fib r
          p r rr = (R→Pre r (F m) rr) .fst
```

<!--en-->
**Lemma** (`R-wf`{.Agda}) The relation `R`{.Agda} is well-founded. Every point `x`{.Agda} of `⟪ a ⟫`{.Agda} is accessible: a point related to `x`{.Agda} lies in the image of `F`{.Agda} by `R→Pre`{.Agda}, and `wfAux`{.Agda} gives the accessibility of its preimage. For a point outside the image there is nothing to check, because it has no predecessors.
<!--zh-->
**引理** (`R-wf`{.Agda}) 关系 `R`{.Agda} 是良基的。`⟪ a ⟫`{.Agda} 的每个点 `x`{.Agda} 都是可及的：与 `x`{.Agda} 有关系的点由 `R→Pre`{.Agda} 落在 `F`{.Agda} 的像中，而 `wfAux`{.Agda} 给出它的原像的可及性。像之外的点无需检验，因为它没有前驱。
<!--ja-->
**補題** (`R-wf`{.Agda}) 関係 `R`{.Agda} は整礎である。`⟪ a ⟫`{.Agda} のすべての点 `x`{.Agda} は到達可能である。`x`{.Agda} と関係する点は `R→Pre`{.Agda} により `F`{.Agda} の像にあり、`wfAux`{.Agda} がその原像の到達可能性を与える。像の外の点は前者をもたないので、確かめることがない。
<!--/-->

```agda
    R-wf : WR.WellFounded♯
    R-wf x = WR.acc λ r rr → subst WR.Acc♯ ((R→Pre r x rr) .fst .snd) (wfAux ((R→Pre r x rr) .fst .fst))
```

<!--en-->
**Construction** (`good`{.Agda} `w`{.Agda})

- `good`{.Agda} is the pair `(R-trans , R-wf)`{.Agda}: the pulled-back relation is transitive and well-founded.
- `w`{.Agda} puts the relation into `WFR`{.Agda}: it is `R`{.Agda} together with the image under `toSmall`{.Agda}, the resizing equivalence read toward the small copy, of the double negation of `good`{.Agda}.
<!--zh-->
**构造** (`good`{.Agda} `w`{.Agda})

- `good`{.Agda} 是二元组 `(R-trans , R-wf)`{.Agda}：拉回的关系是传递且良基的。
- `w`{.Agda} 把这个关系放进 `WFR`{.Agda}：它是 `R`{.Agda} 连同 `good`{.Agda} 的双重否定在 `toSmall`{.Agda} 下的像，`toSmall`{.Agda} 即朝向小副本读取的降级等价。
<!--ja-->
**構成** (`good`{.Agda} `w`{.Agda})

- `good`{.Agda} は対 `(R-trans , R-wf)`{.Agda} である。引き戻された関係は推移的で整礎である。
- `w`{.Agda} はこの関係を `WFR`{.Agda} に入れる。それは `R`{.Agda} と、`good`{.Agda} の二重否定の `toSmall`{.Agda} による像との対であり、`toSmall`{.Agda} はリサイズの同値を小さな複製へ向けて読んだものである。
<!--/-->

```agda
    good : ⟨ Good R ⟩
    good = R-trans , R-wf

    w : WFR
    w = R , toSmall (¬ ¬ Good R) (λ f k → f λ g → g k) (λ k → k good)
```

<!--en-->
The collapse of `R`{.Agda} at the proof `good`{.Agda} is opened again with its collapse, membership and image laws. It recovers the members of `μ`{.Agda}: it sends the image `F m`{.Agda} of an index `m`{.Agda} back to the set `⟪ μ ⟫↪ m`{.Agda}.
<!--zh-->
`R`{.Agda} 在证明 `good`{.Agda} 处的塌缩连同其塌缩函数、成员关系定律与像再次打开。它还原 `μ`{.Agda} 的元素：把索引 `m`{.Agda} 的像 `F m`{.Agda} 送回集合 `⟪ μ ⟫↪ m`{.Agda}。
<!--ja-->
証明 `good`{.Agda} での `R`{.Agda} の崩壊を、崩壊の関数、帰属の法則、像とともに再び開く。これは `μ`{.Agda} の要素を回復する。添字 `m`{.Agda} の像 `F m`{.Agda} を、集合 `⟪ μ ⟫↪ m`{.Agda} へ送り返す。
<!--/-->

```agda
    open Col R good using ( col; col-in; col-out; ot; ot-in )
```

<!--en-->
**Lemma** (`key'`{.Agda}) For every index `m`{.Agda} of `μ`{.Agda}, `col (F m)`{.Agda} is equal to `⟪ μ ⟫↪ m`{.Agda}. The proof is again by induction on membership at the set `⟪ μ ⟫↪ m`{.Agda}.
<!--zh-->
**引理** (`key'`{.Agda}) 对 `μ`{.Agda} 的每个索引 `m`{.Agda}，`col (F m)`{.Agda} 等于 `⟪ μ ⟫↪ m`{.Agda}。证明仍是在集合 `⟪ μ ⟫↪ m`{.Agda} 处对成员关系作归纳。
<!--ja-->
**補題** (`key'`{.Agda}) `μ`{.Agda} の各添字 `m`{.Agda} について、`col (F m)`{.Agda} は `⟪ μ ⟫↪ m`{.Agda} に等しい。証明はここでも、集合 `⟪ μ ⟫↪ m`{.Agda} での帰属関係についての帰納法による。
<!--/-->

```agda
    key' : (m : ⟪ μ ⟫) → col (F m) ≡ ⟪ μ ⟫↪ m
    key' m = Sheafified.induction _∈ᵗ_ ℓ foundationV Z nZ step (⟪ μ ⟫↪ m) m refl
      where
```

<!--en-->
**Proof** The predicate at a set `v`{.Agda} is an equation in `V♯`{.Agda} for every index with set `v`{.Agda}, a proposition because `V♯`{.Agda} is a set.
<!--zh-->
**证明** 集合 `v`{.Agda} 处的谓词，是对每个以 `v`{.Agda} 为集合的索引的 `V♯`{.Agda} 中的等式；它是命题，因为 `V♯`{.Agda} 是集合。
<!--ja-->
**証明** 集合 `v`{.Agda} における述語は、集合が `v`{.Agda} であるどの添字についても `V♯`{.Agda} の等式であるというものである。`V♯`{.Agda} が集合なので、これは命題である。
<!--/-->

```agda
      Z : V♯ → hProp (ℓ-suc ℓ)
      Z v = ((m : ⟪ μ ⟫) → ⟪ μ ⟫↪ m ≡ v → col (F m) ≡ ⟪ μ ⟫↪ m)
          , isPropΠ λ _ → isPropΠ λ _ → trunc _ _
```

<!--en-->
The predicate is null by `sep`{.Agda}: elements of `V♯`{.Agda} that agree under every proof of an irrefutable proposition are equal.
<!--zh-->
这个谓词由 `sep`{.Agda} 是零化的：在不可反驳命题的每个证明之下相等的 `V♯`{.Agda} 的元素是相等的。
<!--ja-->
この述語は `sep`{.Agda} により零化的である。反論不能な命題の各証明のもとで一致する `V♯`{.Agda} の要素は等しい。
<!--/-->

```agda
      nZ : (v : V♯) → _
      nZ v P d g m e = sep P d _ _ λ p → g p m e
```

<!--en-->
The step is by extensionality of the hierarchy (`extensionality`{.Agda}), which asks for two inclusions between `col (F m)`{.Agda} and `⟪ μ ⟫↪ m`{.Agda}. The induction hypothesis `ih`{.Agda} identifies the collapses at the members of `⟪ μ ⟫↪ m`{.Agda}.
<!--zh-->
归纳步骤使用层级的外延性 (`extensionality`{.Agda})，它要求 `col (F m)`{.Agda} 与 `⟪ μ ⟫↪ m`{.Agda} 之间的两个包含关系。归纳假设 `ih`{.Agda} 给出 `⟪ μ ⟫↪ m`{.Agda} 的各个元素处的塌缩的等同。
<!--ja-->
ステップは階層の外延性 (`extensionality`{.Agda}) による。これは `col (F m)`{.Agda} と `⟪ μ ⟫↪ m`{.Agda} の間の二つの包含を要求する。帰納法の仮定 `ih`{.Agda} は、`⟪ μ ⟫↪ m`{.Agda} の各要素での崩壊を同一視する。
<!--/-->

```agda
      step : (v : V♯) → ((u : V♯) → u ∈ᵗ v → ⟨ Z u ⟩) → ⟨ Z v ⟩
      step v ih m e = extensionality (col (F m)) (⟪ μ ⟫↪ m) fwd bwd
        where
```

<!--en-->
For the first inclusion, a member `b`{.Agda} of `col (F m)`{.Agda} is, by `col-out`{.Agda}, the collapse of a point `r`{.Agda} related to `F m`{.Agda}. The goal is null, so we may suppose such an `r`{.Agda}.
<!--zh-->
对第一个包含，`col (F m)`{.Agda} 的元素 `b`{.Agda} 由 `col-out`{.Agda} 是某个与 `F m`{.Agda} 有关系的点 `r`{.Agda} 的塌缩。目标是零化命题，所以可以假设有这样的 `r`{.Agda}。
<!--ja-->
第一の包含では、`col (F m)`{.Agda} の要素 `b`{.Agda} は、`col-out`{.Agda} により、`F m`{.Agda} と関係する点 `r`{.Agda} の崩壊である。目標は零化命題なので、そのような `r`{.Agda} を仮定してよい。
<!--/-->

```agda
        fwd : (b : V♯) → b ∈ᵗ col (F m) → b ∈ᵗ ⟪ μ ⟫↪ m
        fwd b b∈ = rec♯ ((b ∈ ⟪ μ ⟫↪ m) .fst) ((b ∈ ⟪ μ ⟫↪ m) .snd) go (col-out (F m) b b∈)
          where
```

<!--en-->
The function `go`{.Agda} receives `r`{.Agda}, the relation `rr`{.Agda} and the equation `col r ≡ b`{.Agda}, and transports a membership along the composite equation `cpr ∙ cr`{.Agda}.
<!--zh-->
函数 `go`{.Agda} 接收 `r`{.Agda}、关系 `rr`{.Agda} 与等式 `col r ≡ b`{.Agda}，并沿复合等式 `cpr ∙ cr`{.Agda} 传输一个成员关系。
<!--ja-->
関数 `go`{.Agda} は `r`{.Agda}、関係 `rr`{.Agda}、等式 `col r ≡ b`{.Agda} を受け取り、合成した等式 `cpr ∙ cr`{.Agda} に沿って帰属を輸送する。
<!--/-->

```agda
          go : Σ[ r ∶ ⟪ a ⟫ ] ((Holds R r (F m)) × (col r ≡ b)) → b ∈ᵗ ⟪ μ ⟫↪ m
          go (r , rr , cr) = subst (_∈ᵗ ⟪ μ ⟫↪ m) (cpr ∙ cr) hh
            where
```

<!--en-->
The point `r`{.Agda} comes with a fibre element `p`{.Agda}, and the membership `hh`{.Agda}, from `below`{.Agda}, places the set of `p`{.Agda} in the set of `m`{.Agda}.
<!--zh-->
点 `r`{.Agda} 带有纤维元素 `p`{.Agda}，由 `below`{.Agda} 得到的成员关系 `hh`{.Agda} 把 `p`{.Agda} 的集合放进 `m`{.Agda} 的集合。
<!--ja-->
点 `r`{.Agda} にはファイバーの要素 `p`{.Agda} が付き、`below`{.Agda} から得られる帰属 `hh`{.Agda} は、`p`{.Agda} の集合を `m`{.Agda} の集合に入れる。
<!--/-->

```agda
            p : Fib r
            p = (R→Pre r (F m) rr) .fst
            hh : ⟪ μ ⟫↪ (p .fst) ∈ᵗ ⟪ μ ⟫↪ m
            hh = below r m rr p
```

<!--en-->
The induction hypothesis at the set of `p`{.Agda} gives `ih'`{.Agda}, the equation `col (F (p .fst)) ≡ ⟪ μ ⟫↪ (p .fst)`{.Agda}. Composing it with the fibre equation of `p`{.Agda} gives `cpr`{.Agda}, an equation between `⟪ μ ⟫↪ (p .fst)`{.Agda} and `col r`{.Agda}. Transport along `cpr`{.Agda} and `col r ≡ b`{.Agda} then turns `hh`{.Agda} into a membership of `b`{.Agda} in `⟪ μ ⟫↪ m`{.Agda}.
<!--zh-->
在 `p`{.Agda} 的集合处的归纳假设给出 `ih'`{.Agda}，即等式 `col (F (p .fst)) ≡ ⟪ μ ⟫↪ (p .fst)`{.Agda}。把它与 `p`{.Agda} 的纤维等式复合，得到 `cpr`{.Agda}，即 `⟪ μ ⟫↪ (p .fst)`{.Agda} 与 `col r`{.Agda} 之间的等式。沿 `cpr`{.Agda} 与 `col r ≡ b`{.Agda} 传输，`hh`{.Agda} 就变成 `b`{.Agda} 属于 `⟪ μ ⟫↪ m`{.Agda} 的关系。
<!--ja-->
`p`{.Agda} の集合での帰納法の仮定が `ih'`{.Agda}、すなわち等式 `col (F (p .fst)) ≡ ⟪ μ ⟫↪ (p .fst)`{.Agda} を与える。これを `p`{.Agda} のファイバーの等式と合成すると、`⟪ μ ⟫↪ (p .fst)`{.Agda} と `col r`{.Agda} の間の等式 `cpr`{.Agda} が得られる。`cpr`{.Agda} と `col r ≡ b`{.Agda} に沿って輸送すると、`hh`{.Agda} は `b`{.Agda} が `⟪ μ ⟫↪ m`{.Agda} に属するという主張になる。
<!--/-->

```agda
            ih' : col (F (p .fst)) ≡ ⟪ μ ⟫↪ (p .fst)
            ih' = ih (⟪ μ ⟫↪ (p .fst)) (subst (λ t → ⟪ μ ⟫↪ (p .fst) ∈ᵗ t) e hh) (p .fst) refl
            cpr : ⟪ μ ⟫↪ (p .fst) ≡ col r
            cpr = sym ih' ∙ cong col (p .snd)
```

<!--en-->
For the second inclusion, let `b`{.Agda} be a member of `⟪ μ ⟫↪ m`{.Agda}. We show that `b`{.Agda} belongs to `col (F m)`{.Agda}.
<!--zh-->
对第二个包含，设 `b`{.Agda} 是 `⟪ μ ⟫↪ m`{.Agda} 的元素。我们证明 `b`{.Agda} 属于 `col (F m)`{.Agda}。
<!--ja-->
第二の包含では、`b`{.Agda} を `⟪ μ ⟫↪ m`{.Agda} の要素とする。`b`{.Agda} が `col (F m)`{.Agda} に属することを示す。
<!--/-->

```agda
        bwd : (b : V♯) → b ∈ᵗ ⟪ μ ⟫↪ m → b ∈ᵗ col (F m)
        bwd b b∈ = subst (_∈ᵗ col (F m)) (ihk ∙ ek) inCol
          where
```

<!--en-->
Since `μ`{.Agda} is transitive, `b`{.Agda} belongs to `μ`{.Agda}, so it is presented by an index `k`{.Agda}.
<!--zh-->
因为 `μ`{.Agda} 是传递的，`b`{.Agda} 属于 `μ`{.Agda}，所以它被某个索引 `k`{.Agda} 呈现。
<!--ja-->
`μ`{.Agda} は推移的なので `b`{.Agda} は `μ`{.Agda} に属し、したがってある添字 `k`{.Agda} で提示される。
<!--/-->

```agda
          b∈μ : b ∈ᵗ μ
          b∈μ = μ-ord .fst b∈ (member μ m)
          k : ⟪ μ ⟫
          k = ∈-asFiber b∈μ .fst
```

<!--en-->
The presentation gives the equation `ek`{.Agda}, and transport along it gives `k∈m`{.Agda}, the membership of the set of `k`{.Agda} in the set of `m`{.Agda}.
<!--zh-->
这个呈现给出等式 `ek`{.Agda}，沿它传输得到 `k∈m`{.Agda}，即 `k`{.Agda} 的集合属于 `m`{.Agda} 的集合。
<!--ja-->
この提示は等式 `ek`{.Agda} を与え、それに沿って輸送すると `k∈m`{.Agda}、すなわち `k`{.Agda} の集合が `m`{.Agda} の集合に属することが得られる。
<!--/-->

```agda
          ek : ⟪ μ ⟫↪ k ≡ b
          ek = ∈-asFiber b∈μ .snd
          k∈m : ⟪ μ ⟫↪ k ∈ᵗ ⟪ μ ⟫↪ m
          k∈m = subst (_∈ᵗ ⟪ μ ⟫↪ m) (sym ek) b∈
```

<!--en-->
Then `F k`{.Agda} is related to `F m`{.Agda} by `pre`{.Agda}, whose fibre components are `k`{.Agda} and `m`{.Agda} themselves, so `col-in`{.Agda} puts `col (F k)`{.Agda} in `col (F m)`{.Agda}.
<!--zh-->
于是 `pre`{.Agda} 说明 `F k`{.Agda} 与 `F m`{.Agda} 有关系，其纤维分量就是 `k`{.Agda} 与 `m`{.Agda} 本身，所以 `col-in`{.Agda} 把 `col (F k)`{.Agda} 放进 `col (F m)`{.Agda}。
<!--ja-->
すると `pre`{.Agda} により `F k`{.Agda} は `F m`{.Agda} と関係し、そのファイバーの成分は `k`{.Agda} と `m`{.Agda} 自身なので、`col-in`{.Agda} が `col (F k)`{.Agda} を `col (F m)`{.Agda} に入れる。
<!--/-->

```agda
          pre : PreT (F k) (F m)
          pre = (k , refl) , ((m , refl) , ∈∈ₛ {a = ⟪ μ ⟫↪ k} {b = ⟪ μ ⟫↪ m} .fst k∈m)
          inCol : col (F k) ∈ᵗ col (F m)
          inCol = col-in (F m) (F k) (Pre→R (F k) (F m) pre)
```

<!--en-->
The induction hypothesis at `k`{.Agda} identifies `col (F k)`{.Agda} with `⟪ μ ⟫↪ k`{.Agda}, which equals `b`{.Agda}, and one more transport gives `b ∈ col (F m)`{.Agda}.
<!--zh-->
在 `k`{.Agda} 处的归纳假设把 `col (F k)`{.Agda} 等同于 `⟪ μ ⟫↪ k`{.Agda}，而后者等于 `b`{.Agda}，再传输一次即得 `b ∈ col (F m)`{.Agda}。
<!--ja-->
`k`{.Agda} での帰納法の仮定は `col (F k)`{.Agda} を `⟪ μ ⟫↪ k`{.Agda} と同一視し、それは `b`{.Agda} に等しい。もう一度輸送すると `b ∈ col (F m)`{.Agda} が得られる。
<!--/-->

```agda
          ihk : col (F k) ≡ ⟪ μ ⟫↪ k
          ihk = ih (⟪ μ ⟫↪ k) (subst (λ t → ⟪ μ ⟫↪ k ∈ᵗ t) e k∈m) k refl
```

<!--en-->
**Lemma** (`μ⊆ot`{.Agda}) Every member of `μ`{.Agda} belongs to the collapse image. Such a member is presented by an index `k`{.Agda}, it equals `col (F k)`{.Agda} by `key'`{.Agda}, and `ot-in`{.Agda} places `col (F k)`{.Agda} in the image.
<!--zh-->
**引理** (`μ⊆ot`{.Agda}) `μ`{.Agda} 的每个元素都属于塌缩像。这样的元素被某个索引 `k`{.Agda} 呈现，由 `key'`{.Agda} 它等于 `col (F k)`{.Agda}，而 `ot-in`{.Agda} 把 `col (F k)`{.Agda} 放进像中。
<!--ja-->
**補題** (`μ⊆ot`{.Agda}) `μ`{.Agda} の各要素は崩壊の像に属する。そのような要素は添字 `k`{.Agda} で提示され、`key'`{.Agda} により `col (F k)`{.Agda} に等しく、`ot-in`{.Agda} が `col (F k)`{.Agda} を像に入れる。
<!--/-->

```agda
    μ⊆ot : (b : V♯) → b ∈ᵗ μ → b ∈ᵗ ot
    μ⊆ot b b∈μ = subst (_∈ᵗ ot) (key' (∈-asFiber b∈μ .fst) ∙ ∈-asFiber b∈μ .snd)
      (ot-in (F (∈-asFiber b∈μ .fst)))
```

<!--en-->
**Lemma** (`absurd`{.Agda}) An injection of `μ`{.Agda} into `a`{.Agda} yields a contradiction. The image of `w`{.Agda} belongs to `μ`{.Agda} by `ot∈μ`{.Agda}, and it is the collapse image `ot`{.Agda} by `image-β`{.Agda} at `good`{.Agda}. So `μ⊆ot`{.Agda} puts `ot`{.Agda} into `ot`{.Agda}, against `∈-irrefl`{.Agda}.
<!--zh-->
**引理** (`absurd`{.Agda}) `μ`{.Agda} 到 `a`{.Agda} 的单射导致矛盾。`w`{.Agda} 的像由 `ot∈μ`{.Agda} 属于 `μ`{.Agda}，而由 `image-β`{.Agda} 在 `good`{.Agda} 处，它就是塌缩像 `ot`{.Agda}。所以 `μ⊆ot`{.Agda} 把 `ot`{.Agda} 放进 `ot`{.Agda}，这与 `∈-irrefl`{.Agda} 矛盾。
<!--ja-->
**補題** (`absurd`{.Agda}) `μ`{.Agda} から `a`{.Agda} への単射は矛盾を導く。`w`{.Agda} の像は `ot∈μ`{.Agda} により `μ`{.Agda} に属し、`good`{.Agda} での `image-β`{.Agda} によりそれは崩壊の像 `ot`{.Agda} である。そこで `μ⊆ot`{.Agda} が `ot`{.Agda} を `ot`{.Agda} に入れ、`∈-irrefl`{.Agda} に反する。
<!--/-->

```agda
    absurd : ⊥₀
    absurd = ∈-irrefl ot (μ⊆ot ot (subst (_∈ᵗ μ) (image-β w good) (ot∈μ w)))
```

</div>
</details>

<!--en-->
**Lemma** (`noInj`{.Agda}) The Hartogs ordinal does not inject into `a`{.Agda}: the module of the last stage, applied to a given injection, yields the contradiction `absurd`{.Agda}.
<!--zh-->
**引理** (`noInj`{.Agda}) Hartogs 序数不能单射到 `a`{.Agda} 中：把最后阶段的模块应用于给定的单射，就得到矛盾 `absurd`{.Agda}。
<!--ja-->
**補題** (`noInj`{.Agda}) Hartogs 順序数は `a`{.Agda} へ単射に入らない。最後の段階のモジュールを与えられた単射に適用すると、矛盾 `absurd`{.Agda} が得られる。
<!--/-->

```agda
  noInj : (⟪ μ ⟫ ↪ ⟪ a ⟫) → ⊥₀
  noInj f = NoInj.absurd f
```

</div>
</details>

<!--en-->
## The Hartogs input and the main theorem

For every ordinal `x`{.Agda}, the set `Hartogs.μ x`{.Agda} is an ordinal that does not inject into `x`{.Agda}. Packaging this as a sheaf existential is exactly the Hartogs input, and the transfer proved above gives the target statement.

**Lemma** (`noInjOrd`{.Agda}) The Hartogs input holds. The witness is the Hartogs ordinal `Hartogs.μ x`{.Agda}, with its ordinality `Hartogs.μ-ord x`{.Agda} and the non-injectivity `Hartogs.noInj x`{.Agda}, wrapped by `∣_∣♯`{.Agda}.
<!--zh-->
## Hartogs 输入与主定理

对每个序数 `x`{.Agda}，集合 `Hartogs.μ x`{.Agda} 是一个不能单射到 `x`{.Agda} 中的序数。把它打包成层化存在量化，恰好就是 Hartogs 输入，再由前面证明的转移得到目标陈述。

**引理** (`noInjOrd`{.Agda}) Hartogs 输入成立。见证是 Hartogs 序数 `Hartogs.μ x`{.Agda}，连同它的序数性 `Hartogs.μ-ord x`{.Agda} 与不可单射性 `Hartogs.noInj x`{.Agda}，由 `∣_∣♯`{.Agda} 包装。
<!--ja-->
## Hartogs の入力と主定理

すべての順序数 `x`{.Agda} に対して、集合 `Hartogs.μ x`{.Agda} は `x`{.Agda} へ単射に入らない順序数である。これを層化存在量化として包めば、それがまさに Hartogs の入力であり、先に証明した移送によって目標の主張が得られる。

**補題** (`noInjOrd`{.Agda}) Hartogs の入力が成り立つ。証人は Hartogs 順序数 `Hartogs.μ x`{.Agda} であり、その順序数性 `Hartogs.μ-ord x`{.Agda} と単射に入らないこと `Hartogs.noInj x`{.Agda} を伴って、`∣_∣♯`{.Agda} で包まれる。
<!--/-->

```agda
noInjOrd : NoInjOrd
noInjOrd x ox = ∣ Hartogs.μ x , Hartogs.μ-ord x , Hartogs.noInj x ∣♯
```

<!--en-->
**Theorem** (`CardAboveL`{.Agda}) Above every constructible ordinal there is, in the sense of the sheaf existential, an internal cardinal that is also an ordinal. It is the target statement, obtained from the Hartogs input by `noInjOrd→CardAboveLᵀ`{.Agda}.
<!--zh-->
**定理** (`CardAboveL`{.Agda}) 在每个可构造序数之上，在层化存在量化的意义下，都有一个同样是序数的内部基数。它就是目标陈述，由 `noInjOrd→CardAboveLᵀ`{.Agda} 从 Hartogs 输入得到。
<!--ja-->
**定理** (`CardAboveL`{.Agda}) すべての構成可能な順序数の上には、層化存在量化の意味で、同じく順序数である内部の基数がある。これは目標の主張であり、`noInjOrd→CardAboveLᵀ`{.Agda} によって Hartogs の入力から得られる。
<!--/-->

```agda
CardAboveL : CardAboveLᵀ
CardAboveL = noInjOrd→CardAboveLᵀ noInjOrd
```

<!--en-->
## Recap

The chapter proved `CardAboveL`{.Agda}: above every constructible ordinal there is, in the sheaf-existential sense, an internal cardinal that is also an ordinal. The given ordinal need not be a cardinal or infinite; the proof uses only its ordinality. The ambient cardinal comes from separation in the successor of a non-injectable ordinal (`cardAboveAt`{.Agda}), and `ambient→internal`{.Agda} moves it into the model. The non-injectable ordinal is the Hartogs ordinal `Hartogs.μ`{.Agda}: the bound of the collapses of all well-founded relations, which cannot inject because an injection would make its bound a member of itself. Thus the construction needs neither well-ordering of the set nor choice. It uses Ω♯-resizing for the presentations of sets and the small codes of relations, and it uses the description principle twice: stable resizing in `small`{.Agda}, to make the type of well-founded relations small, and the sheaf property of the hierarchy one level up in `image`{.Agda}, to collapse a relation that is well-founded only up to double negation. The next chapter assembles the generalized continuum hypothesis for the constructible universe from four internal estimates and uses this chapter's `CardAboveL`{.Agda} for the existence of successor cardinals.
<!--zh-->
## 回顾

本章证明了 `CardAboveL`{.Agda}：在每个可构造序数之上，在层化存在量化的意义下，都有一个同样是序数的内部基数。给定的序数不必是基数，也不必无穷；证明只用到它的序数性。环境基数来自在不可单射序数的后继中作分离 (`cardAboveAt`{.Agda})，`ambient→internal`{.Agda} 再把它移入模型。不可单射的序数是 Hartogs 序数 `Hartogs.μ`{.Agda}：所有良基关系的塌缩的界，它不能单射，因为单射会使它的界属于它自己。因此这一构造既不需要给集合配上良序，也不需要选择。它用 Ω♯ 降级来得到集合的呈现和关系的小编码，并两次使用描述原理：在 `small`{.Agda} 中使用稳定命题降级，使良基关系的类型变小；在 `image`{.Agda} 中使用累积层级作为高一级[层]{.term-ref #sheaf}的性质，塌缩只在双重否定意义下良基的关系。下一章由四条内部估计装配可构造宇宙的广义连续统假设，其中后继基数的存在用到本章的 `CardAboveL`{.Agda}。
<!--ja-->
## まとめ

本章は `CardAboveL`{.Agda} を証明した。すなわち、すべての構成可能な順序数の上には、層化存在量化の意味で、同じく順序数である内部の基数がある。与えられた順序数は基数である必要も無限である必要もなく、証明が使うのはその順序数性だけである。周囲の基数は、単射に入らない順序数の後者での分出から得られ (`cardAboveAt`{.Agda})、`ambient→internal`{.Agda} がそれをモデルへ移す。単射に入らない順序数が Hartogs 順序数 `Hartogs.μ`{.Agda} であり、これはすべての整礎な関係の崩壊の上界である。単射があればその上界が自分自身に属してしまうので、単射には入れない。したがってこの構成は、集合の整列も選択も必要としない。Ω♯ リサイズは集合の提示と関係の小さな符号に使われ、記述原理は二度使われる。`small`{.Agda} では安定命題リサイズとして、整礎な関係の型を小さくするために使われ、`image`{.Agda} では累積階層が一つ上のレベルで層であるという性質として、二重否定の意味でしか整礎でない関係を崩壊させるために使われる。次章は、構成可能宇宙の一般連続体仮説を四つの内部評価から組み立て、後続基数の存在に本章の `CardAboveL`{.Agda} を使う。
<!--/-->
