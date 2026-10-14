```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Set constructions in the cumulative hierarchy
<!--zh-->
# 累积层级中的集合构造
<!--ja-->
# 累積階層における集合の構成
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter builds the standard sets of the hierarchy `V♯`{.Agda}: the empty set `∅`{.Agda}, pairs `⁅_,_⁆`{.Agda}, unions `⋃_`{.Agda}, successors `sucV`{.Agda}, the set `ω`{.Agda} of natural numbers, separation `separateˢ`{.Agda} by conditions valued in null propositions that have small copies, and the power set `𝒫V`{.Agda}. For each it proves the characterization of membership, stated with the sheaf existential wherever a disjunction or an existence occurs. Every construction needs at most Ω♯-resizing, through the presentations of sets and the small codes of truth values; separation by a condition at level `ℓ-suc ℓ`{.Agda} takes the small copies of the condition as an argument: many conditions have them for free, and for a stable condition stable resizing supplies them. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
本章构造[层级]{.term-ref #hierarchy} `V♯`{.Agda} 中的标准集合：空集 `∅`{.Agda}、配对 `⁅_,_⁆`{.Agda}、并集 `⋃_`{.Agda}、后继 `sucV`{.Agda}、自然数集 `ω`{.Agda}、对取值于零化命题且有小副本的条件作分离的 `separateˢ`{.Agda}，以及幂集 `𝒫V`{.Agda}。对每一个构造，本章证明其成员关系的刻画；凡出现析取或存在之处，都以层化存在量化陈述。每个构造至多需要 Ω♯ 降级，它经由集合的呈现与真值的小编码起作用；对等级 `ℓ-suc ℓ`{.Agda} 上条件的分离把条件的小副本作为参数：许多条件免费就有小副本，而对稳定的条件，稳定命题降级提供它们。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
本章は階層 `V♯`{.Agda} の標準的な集合を構成する。空集合 `∅`{.Agda}、対 `⁅_,_⁆`{.Agda}、和集合 `⋃_`{.Agda}、後者 `sucV`{.Agda}、自然数の集合 `ω`{.Agda}、小さな複製をもつ零化命題に値をとる条件による分出 `separateˢ`{.Agda}、冪集合 `𝒫V`{.Agda} である。それぞれについて帰属関係の特徴づけを示し、論理和や存在が現れる箇所は層化存在量化で述べる。どの構成も、集合の提示と真理値の小さな符号を通して、せいぜい Ω♯ リサイズを必要とするだけである。レベル `ℓ-suc ℓ`{.Agda} の条件による分出は条件の小さな複製を引数として受け取る。多くの条件は無償で複製をもち、安定な条件については安定命題リサイズが複製を与える。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module V.Constructions {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯⁺; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; recΩ; ⟨_⟩♯; absurd♯; module Connectives )
open import Base.Resizing using ( module Encoding )
open import Base.InternalClassical using ( hasSize )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; _∈_; 𝒮̃ᵥ; extensionality; Path♯; nullPath; ∈-small; ∈-smallNull; isProp∈ᵗ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
```

<!--en-->
## Sets given by families

The constructor `sett`{.Agda} builds a set from an index type `X`{.Agda} of level `ℓ`{.Agda} and a map `ix`{.Agda} from `X`{.Agda} into the hierarchy, and every set is merely of this form. The constructions of this chapter differ only in the index type they choose, so each of them needs two moves: entering the membership of a family through an index, and leaving it again. The relations of `𝒮̃ᵥ`{.Agda} take values in the null propositions [Ω♯⁺](Base.DoubleNegationSheaf.html#Ω♯⁺){.Agda} at level `ℓ`{.Agda}. The module `TruthView`{.Agda} supplies the underlying type of such a truth value, and we write `z ∈ᵗ x`{.Agda} for the type of proofs that `z`{.Agda} belongs to `x`{.Agda}.
<!--zh-->
## 由族给出的集合

构造子 `sett`{.Agda} 由等级 `ℓ`{.Agda} 的索引类型 `X`{.Agda} 和从 `X`{.Agda} 到累积层级的映射 `ix`{.Agda} 构造一个集合，而每个集合都仅仅具有这种形式。本章的各个构造只在所选的索引类型上有所不同，所以每个构造都只需要两步：经由一个索引进入族的成员关系，以及再从中走出。`𝒮̃ᵥ`{.Agda} 的关系取值于等级 `ℓ`{.Agda} 上的零化命题 [Ω♯⁺](Base.DoubleNegationSheaf.html#Ω♯⁺){.Agda}。模块 `TruthView`{.Agda} 给出这种真值的底层类型，我们把「`z`{.Agda} 属于 `x`{.Agda}」的证明所在的类型记作 `z ∈ᵗ x`{.Agda}。
<!--ja-->
## 族で与えられる集合

構成子 `sett`{.Agda} は、レベル `ℓ`{.Agda} の添字型 `X`{.Agda} と、`X`{.Agda} から階層への写像 `ix`{.Agda} から集合を作り、どの集合も単にこの形をしている。本章の各構成は選ぶ添字型が異なるだけなので、どの構成にも二つの操作が要る。一つは添字を通して族への帰属関係に入ること、もう一つはそこから出ることである。`𝒮̃ᵥ`{.Agda} の関係はレベル `ℓ`{.Agda} の零化命題 [Ω♯⁺](Base.DoubleNegationSheaf.html#Ω♯⁺){.Agda} に値をとる。モジュール `TruthView`{.Agda} がそのような真理値の基礎型を与え、`z`{.Agda} が `x`{.Agda} に属するという証明の型を `z ∈ᵗ x`{.Agda} と書く。
<!--/-->

```agda
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
A point of the fibre of `ix`{.Agda} over `z`{.Agda} is an index together with a path from its image to `z`{.Agda}. Membership in `sett X ix`{.Agda} is the sheaf existential over this fibre, so we import `fiber`{.Agda} from the Cubical library.
<!--zh-->
`ix`{.Agda} 在 `z`{.Agda} 上的纤维中的一点，是一个索引连同从它的像到 `z`{.Agda} 的一条路径。`sett X ix`{.Agda} 的成员关系就是这个纤维上的层化存在量化，所以我们从 Cubical 库引入 `fiber`{.Agda}。
<!--ja-->
`ix`{.Agda} の `z`{.Agda} 上のファイバーの点とは、添字と、その像から `z`{.Agda} へのパスとの組である。`sett X ix`{.Agda} への帰属関係はこのファイバー上の層化存在量化なので、Cubical ライブラリから `fiber`{.Agda} を取り込む。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( fiber )
```

<!--en-->
**Lemma** (`sett-in`{.Agda}) If an index `x`{.Agda} is sent to `z`{.Agda} by the path `p`{.Agda}, then `z`{.Agda} belongs to `sett X ix`{.Agda}. The pair `x , p`{.Agda} is a point of the fibre, and `∣_∣♯`{.Agda} makes it a witness of the sheaf existential.
<!--zh-->
**引理** (`sett-in`{.Agda}) 若索引 `x`{.Agda} 经路径 `p`{.Agda} 被送到 `z`{.Agda}，则 `z`{.Agda} 属于 `sett X ix`{.Agda}。序对 `x , p`{.Agda} 是纤维中的一点，`∣_∣♯`{.Agda} 把它变成层化存在量化的见证。
<!--ja-->
**補題** (`sett-in`{.Agda}) 添字 `x`{.Agda} がパス `p`{.Agda} によって `z`{.Agda} に送られるなら、`z`{.Agda} は `sett X ix`{.Agda} に属する。対 `x , p`{.Agda} はファイバーの点であり、`∣_∣♯`{.Agda} がそれを層化存在量化の証人にする。
<!--/-->

```agda
sett-in : {X : Type ℓ} {ix : X → V♯} {z : V♯} (x : X) → ix x ≡ z → z ∈ᵗ sett X ix
sett-in x p = ∣ x , p ∣♯
```

<!--en-->
**Lemma** (`sett-out`{.Agda}) To conclude a null proposition `Q`{.Agda} from a membership in `sett X ix`{.Agda}, it suffices to conclude it from every index that `ix`{.Agda} sends to the member. This is `rec♯`{.Agda} applied to the function that reads an index and its path off a point of the fibre. The target has to be null because a sheaf existential can be eliminated only into null propositions.
<!--zh-->
**引理** (`sett-out`{.Agda}) 要从 `sett X ix`{.Agda} 中的成员关系推出零化命题 `Q`{.Agda}，只需对 `ix`{.Agda} 送到该成员的每个索引推出它。这是 `rec♯`{.Agda} 作用于一个函数，该函数从纤维的一点读出索引与路径。目标必须是零化命题，因为层化存在量化只能消去到零化命题中。
<!--ja-->
**補題** (`sett-out`{.Agda}) `sett X ix`{.Agda} への帰属関係から零化命題 `Q`{.Agda} を結論するには、`ix`{.Agda} がその成員へ送るすべての添字から `Q`{.Agda} を結論できれば十分である。これはファイバーの点から添字とパスを読み取る関数に `rec♯`{.Agda} を適用したものである。層化存在量化は零化命題へしか除去できないので、目標は零化命題でなければならない。
<!--/-->

```agda
sett-out : ∀ {ℓq} {X : Type ℓ} {ix : X → V♯} {z : V♯} (Q : hProp ℓq) → isNull ℓ Q
         → ((x : X) → ix x ≡ z → ⟨ Q ⟩) → z ∈ᵗ sett X ix → ⟨ Q ⟩
sett-out Q n f = rec♯ Q n λ u → f (u .fst) (u .snd)
```

<!--en-->
## The empty set, [singletons]{.term-intro #singleton} and pairs

The first sets have the smallest index types. For each of them we characterize membership, and by `extensionality`{.Agda} this characterization determines the set.

**Construction** (`∅`{.Agda}) The empty set is indexed by the lift `⊥* {ℓ}`{.Agda} of the empty type to level `ℓ`{.Agda}, with the empty function as indexing map.
<!--zh-->
## 空集、[单元素集]{.term-intro #singleton}与配对

最先的几个集合所用的索引类型最小。对其中每一个，我们刻画它的成员关系，并由 `extensionality`{.Agda} 知这一刻画确定该集合。

**构造** (`∅`{.Agda}) 空集以空类型提升到等级 `ℓ`{.Agda} 所得的 `⊥* {ℓ}`{.Agda} 为索引，索引映射是空函数。
<!--ja-->
## 空集合、[一元集合]{.term-intro #singleton}、対

最初の集合は最も小さな添字型をもつ。それぞれについて帰属関係を特徴づけ、`extensionality`{.Agda} によりこの特徴づけが集合を決定する。

**構成** (`∅`{.Agda}) 空集合は、空型をレベル `ℓ`{.Agda} へ持ち上げた `⊥* {ℓ}`{.Agda} で添字づけられ、添字写像は空関数である。
<!--/-->

```agda
∅ : V♯
∅ = sett (⊥* {ℓ}) (λ ())
```

<!--en-->
**Lemma** (`∅-empty`{.Agda}) Nothing belongs to `∅`{.Agda}. A membership in `∅`{.Agda} is a sheaf existential of an index in the empty type `⊥* {ℓ}`{.Agda}, and `absurd♯`{.Agda} refutes it once every index is refuted, which `⊥*-rec`{.Agda} does.
<!--zh-->
**引理** (`∅-empty`{.Agda}) 没有任何东西属于 `∅`{.Agda}。属于 `∅`{.Agda} 的成员关系是空类型 `⊥* {ℓ}`{.Agda} 中索引的层化存在量化；只要反驳每个索引，`absurd♯`{.Agda} 就反驳了它，而 `⊥*-rec`{.Agda} 正是这样反驳索引的。
<!--ja-->
**補題** (`∅-empty`{.Agda}) `∅`{.Agda} には何も属さない。`∅`{.Agda} への帰属は空型 `⊥* {ℓ}`{.Agda} の添字の層化存在量化であり、すべての添字を反駁すれば `absurd♯`{.Agda} がそれを反駁する。添字の反駁は `⊥*-rec`{.Agda} が行う。
<!--/-->

```agda
∅-empty : (z : V♯) → z ∈ᵗ ∅ → ⊥₀
∅-empty z = absurd♯ λ u → ⊥*-rec (u .fst)
```

<!--en-->
**Construction** (`⁅_⁆s`{.Agda}) The singleton `⁅ a ⁆s`{.Agda} has the one-point index type `⊤* {ℓ}`{.Agda}, and its only index is sent to `a`{.Agda}.
<!--zh-->
**构造** (`⁅_⁆s`{.Agda}) 单元素集 `⁅ a ⁆s`{.Agda} 的索引类型是单点类型 `⊤* {ℓ}`{.Agda}，它唯一的索引被送到 `a`{.Agda}。
<!--ja-->
**構成** (`⁅_⁆s`{.Agda}) 一元集合 `⁅ a ⁆s`{.Agda} の添字型は一点型 `⊤* {ℓ}`{.Agda} であり、その唯一の添字は `a`{.Agda} に送られる。
<!--/-->

```agda
⁅_⁆s : V♯ → V♯
⁅ a ⁆s = sett (⊤* {ℓ}) (λ _ → a)
```

<!--en-->
**Lemma** (`singl→`{.Agda}) A member of the singleton equals `a`{.Agda}. The target is the path type `Path♯ z a`{.Agda}, which is null by `nullPath`{.Agda}, because the hierarchy glues paths along irrefutable propositions. The only index is sent to `a`{.Agda}, and reversing the given path yields `z ≡ a`{.Agda}.
<!--zh-->
**引理** (`singl→`{.Agda}) 单元素集的成员等于 `a`{.Agda}。目标是路径类型 `Path♯ z a`{.Agda}，它由 `nullPath`{.Agda} 是零化命题，因为累积层级沿不可反驳命题粘合路径。唯一的索引被送到 `a`{.Agda}，把给定的路径反转便得到 `z ≡ a`{.Agda}。
<!--ja-->
**補題** (`singl→`{.Agda}) 一元集合の成員は `a`{.Agda} に等しい。目標はパス型 `Path♯ z a`{.Agda} であり、階層は反論不能な命題に沿ってパスを貼り合わせるので、`nullPath`{.Agda} によりこれは零化命題である。唯一の添字は `a`{.Agda} に送られ、与えられたパスを反転すれば `z ≡ a`{.Agda} が得られる。
<!--/-->

```agda
singl→ : {a z : V♯} → z ∈ᵗ ⁅ a ⁆s → z ≡ a
singl→ {a} {z} = sett-out (Path♯ z a) (nullPath z a) λ _ p → sym p
```

<!--en-->
**Lemma** (`singl←`{.Agda}) Conversely, a path from `z`{.Agda} to `a`{.Agda} gives membership. The index `tt*`{.Agda} is sent to `a`{.Agda}, so `sett-in`{.Agda} applies to the reversed path.
<!--zh-->
**引理** (`singl←`{.Agda}) 反过来，从 `z`{.Agda} 到 `a`{.Agda} 的路径给出成员关系。索引 `tt*`{.Agda} 被送到 `a`{.Agda}，所以 `sett-in`{.Agda} 可作用于反转后的路径。
<!--ja-->
**補題** (`singl←`{.Agda}) 逆に、`z`{.Agda} から `a`{.Agda} へのパスは帰属関係を与える。添字 `tt*`{.Agda} は `a`{.Agda} に送られるので、反転したパスに `sett-in`{.Agda} を適用する。
<!--/-->

```agda
singl← : {a z : V♯} → z ≡ a → z ∈ᵗ ⁅ a ⁆s
singl← p = sett-in tt* (sym p)
```

<!--en-->
**Construction** (`⁅_,_⁆`{.Agda}) The pair `⁅ a , b ⁆`{.Agda} is indexed by two points, the type `⊤* {ℓ} ⊎ ⊤* {ℓ}`{.Agda}, which `⊎-rec`{.Agda} sends to `a`{.Agda} and to `b`{.Agda}. Its members are not decided: a member equals `a`{.Agda} or equals `b`{.Agda} only in the sense of the sheaf existential `∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ]`{.Agda}, which is the disjunction of the sheaf logic.
<!--zh-->
**构造** (`⁅_,_⁆`{.Agda}) 配对 `⁅ a , b ⁆`{.Agda} 以两个点为索引，即类型 `⊤* {ℓ} ⊎ ⊤* {ℓ}`{.Agda}，`⊎-rec`{.Agda} 把它们分别送到 `a`{.Agda} 与 `b`{.Agda}。它的成员并未被判定：成员等于 `a`{.Agda} 或等于 `b`{.Agda}，仅在层化存在量化 `∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ]`{.Agda} 的意义下成立，这就是[层]{.term-ref #sheaf}上逻辑的析取。
<!--ja-->
**構成** (`⁅_,_⁆`{.Agda}) 対 `⁅ a , b ⁆`{.Agda} は二点、すなわち型 `⊤* {ℓ} ⊎ ⊤* {ℓ}`{.Agda} で添字づけられ、`⊎-rec`{.Agda} がそれらを `a`{.Agda} と `b`{.Agda} に送る。その成員はどちらであるか判定されていない。成員が `a`{.Agda} に等しいか `b`{.Agda} に等しいかは、層化存在量化 `∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ]`{.Agda} の意味でのみ成り立ち、これが層の論理の選言である。
<!--/-->

```agda
⁅_,_⁆ : V♯ → V♯ → V♯
⁅ a , b ⁆ = sett (⊤* {ℓ} ⊎ ⊤* {ℓ}) (⊎-rec (λ _ → a) (λ _ → b))
```

<!--en-->
**Lemma** (`pair→`{.Agda}) A member of `⁅ a , b ⁆`{.Agda} satisfies the disjunction. The function `which`{.Agda} converts a point of the fibre into one of the two alternatives, and `map♯`{.Agda} applies it under the sheaf existential.
<!--zh-->
**引理** (`pair→`{.Agda}) `⁅ a , b ⁆`{.Agda} 的成员满足这个析取。函数 `which`{.Agda} 把纤维中的一点转换为两个选项之一，`map♯`{.Agda} 在层化存在量化之下作用它。
<!--ja-->
**補題** (`pair→`{.Agda}) `⁅ a , b ⁆`{.Agda} の成員はこの選言を満たす。関数 `which`{.Agda} はファイバーの点を二つの選択肢の一方に変換し、`map♯`{.Agda} がそれを層化存在量化の下で適用する。
<!--/-->

```agda
pair→ : {a b z : V♯} → z ∈ᵗ ⁅ a , b ⁆ → ∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ]
pair→ {a} {b} {z} = map♯ which
  where
  which : fiber (⊎-rec (λ _ → a) (λ _ → b)) z → (z ≡ a) ⊎ (z ≡ b)
```

<!--en-->
The index `inl _`{.Agda} gives the left alternative and the index `inr _`{.Agda} the right one. In both cases the path of the fibre is reversed.
<!--zh-->
索引 `inl _`{.Agda} 给出左选项，索引 `inr _`{.Agda} 给出右选项。两种情形下都要把纤维的路径反转。
<!--ja-->
添字 `inl _`{.Agda} は左の選択肢を、添字 `inr _`{.Agda} は右の選択肢を与える。どちらの場合もファイバーのパスを反転する。
<!--/-->

```agda
  which (inl _ , p) = inl (sym p)
  which (inr _ , p) = inr (sym p)
```

<!--en-->
**Lemma** (`pair←`{.Agda}) Conversely, the disjunction gives a member. The function `back`{.Agda} converts each alternative into a point of the fibre, and `map♯`{.Agda} applies it under the sheaf existential.
<!--zh-->
**引理** (`pair←`{.Agda}) 反过来，这个析取给出成员关系。函数 `back`{.Agda} 把每个选项转换为纤维中的一点，`map♯`{.Agda} 在层化存在量化之下作用它。
<!--ja-->
**補題** (`pair←`{.Agda}) 逆に、この選言は帰属関係を与える。関数 `back`{.Agda} は各選択肢をファイバーの点に変換し、`map♯`{.Agda} がそれを層化存在量化の下で適用する。
<!--/-->

```agda
pair← : {a b z : V♯} → ∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ] → z ∈ᵗ ⁅ a , b ⁆
pair← {a} {b} {z} = map♯ back
  where
  back : (z ≡ a) ⊎ (z ≡ b) → fiber (⊎-rec (λ _ → a) (λ _ → b)) z
```

<!--en-->
The left alternative uses the index `inl tt*`{.Agda} and the right alternative the index `inr tt*`{.Agda}, each with the reversed path.
<!--zh-->
左选项用索引 `inl tt*`{.Agda}，右选项用索引 `inr tt*`{.Agda}，路径都要反转。
<!--ja-->
左の選択肢は添字 `inl tt*`{.Agda} を、右の選択肢は添字 `inr tt*`{.Agda} を使い、どちらも反転したパスをとる。
<!--/-->

```agda
  back (inl p) = inl tt* , sym p
  back (inr p) = inr tt* , sym p
```

<!--en-->
**Lemma** (`pair-singleton`{.Agda}) The pair `⁅ a , a ⁆`{.Agda} equals the singleton `⁅ a ⁆s`{.Agda}. By `extensionality`{.Agda} it suffices to compare members. A member `z`{.Agda} of the pair satisfies `(z ≡ a) ⊎ (z ≡ a)`{.Agda} by `pair→`{.Agda}. The goal `z ∈ ⁅ a ⁆s`{.Agda} is a null proposition, so `recΩ`{.Agda} eliminates the sheaf existential, and both alternatives are handled by `singl←`{.Agda}.
<!--zh-->
**引理** (`pair-singleton`{.Agda}) 配对 `⁅ a , a ⁆`{.Agda} 等于单元素集 `⁅ a ⁆s`{.Agda}。由 `extensionality`{.Agda}，只需比较成员。由 `pair→`{.Agda}，配对的成员 `z`{.Agda} 满足 `(z ≡ a) ⊎ (z ≡ a)`{.Agda}。目标 `z ∈ ⁅ a ⁆s`{.Agda} 是零化命题，所以 `recΩ`{.Agda} 可以消去层化存在量化，两个选项都由 `singl←`{.Agda} 处理。
<!--ja-->
**補題** (`pair-singleton`{.Agda}) 対 `⁅ a , a ⁆`{.Agda} は一元集合 `⁅ a ⁆s`{.Agda} に等しい。`extensionality`{.Agda} により成員を比べれば十分である。`pair→`{.Agda} により、対の成員 `z`{.Agda} は `(z ≡ a) ⊎ (z ≡ a)`{.Agda} を満たす。目標 `z ∈ ⁅ a ⁆s`{.Agda} は零化命題なので、`recΩ`{.Agda} が層化存在量化を除去でき、どちらの選択肢も `singl←`{.Agda} で処理される。
<!--/-->

```agda
pair-singleton : (a : V♯) → ⁅ a , a ⁆ ≡ ⁅ a ⁆s
pair-singleton a = extensionality ⁅ a , a ⁆ ⁅ a ⁆s sub₁ sub₂
  where
  sub₁ : (z : V♯) → z ∈ᵗ ⁅ a , a ⁆ → z ∈ᵗ ⁅ a ⁆s
  sub₁ z h = recΩ (z ∈ ⁅ a ⁆s) (⊎-rec singl← singl←) (pair→ h)
```

<!--en-->
For the other inclusion, a member of the singleton equals `a`{.Agda} by `singl→`{.Agda}, and `pair←`{.Agda} applied to the left alternative gives membership in the pair.
<!--zh-->
对于另一个包含，由 `singl→`{.Agda}，单元素集的成员等于 `a`{.Agda}，再把 `pair←`{.Agda} 作用于左选项，便得到属于配对的成员关系。
<!--ja-->
もう一方の包含については、`singl→`{.Agda} により一元集合の成員は `a`{.Agda} に等しく、左の選択肢に `pair←`{.Agda} を適用すれば対への帰属関係が得られる。
<!--/-->

```agda
  sub₂ : (z : V♯) → z ∈ᵗ ⁅ a ⁆s → z ∈ᵗ ⁅ a , a ⁆
  sub₂ z h = pair← ∣ inl (singl→ h) ∣♯
```

<!--en-->
## Unions

The union of a family `f`{.Agda} gathers the members of its values. A member of `f x`{.Agda} is read through its canonical presentation: `⟪ f x ⟫`{.Agda} is the small type of members of `f x`{.Agda}, and `⟪ f x ⟫↪`{.Agda} embeds it into the hierarchy. The index type of the union is therefore the type of pairs of an index `x`{.Agda} and a member of `f x`{.Agda}. This is the first place where `Ω♯r`{.Agda} is used, since the presentations come from it.

**Construction** (`⋃ᶠ`{.Agda}) The union of the family `f`{.Agda} indexed by `X`{.Agda} has the index type `Σ[ x ∶ X ] ⟪ f x ⟫`{.Agda}, and sends the pair `x , m`{.Agda} to the member of `f x`{.Agda} that `m`{.Agda} presents.
<!--zh-->
## 并集

族 `f`{.Agda} 的并集收集它各个取值的成员。`f x`{.Agda} 的成员经由它的典范呈现来读取：`⟪ f x ⟫`{.Agda} 是 `f x`{.Agda} 的成员所构成的小类型，`⟪ f x ⟫↪`{.Agda} 把它嵌入累积层级。所以并集的索引类型就是由索引 `x`{.Agda} 与 `f x`{.Agda} 的一个成员构成的序对的类型。这是 `Ω♯r`{.Agda} 第一次被用到，因为呈现来自它。

**构造** (`⋃ᶠ`{.Agda}) 以 `X`{.Agda} 为索引的族 `f`{.Agda} 的并集，其索引类型是 `Σ[ x ∶ X ] ⟪ f x ⟫`{.Agda}，并把序对 `x , m`{.Agda} 送到 `m`{.Agda} 所呈现的 `f x`{.Agda} 的成员。
<!--ja-->
## 和集合

族 `f`{.Agda} の和集合は、その各値の成員を集める。`f x`{.Agda} の成員は標準的な提示を通して読む。`⟪ f x ⟫`{.Agda} は `f x`{.Agda} の成員からなる小さな型であり、`⟪ f x ⟫↪`{.Agda} がそれを階層へ埋め込む。したがって和集合の添字型は、添字 `x`{.Agda} と `f x`{.Agda} の成員との対の型である。提示は `Ω♯r`{.Agda} から来るので、ここが `Ω♯r`{.Agda} が最初に使われる場所である。

**構成** (`⋃ᶠ`{.Agda}) `X`{.Agda} で添字づけられた族 `f`{.Agda} の和集合は、添字型 `Σ[ x ∶ X ] ⟪ f x ⟫`{.Agda} をもち、対 `x , m`{.Agda} を `m`{.Agda} が提示する `f x`{.Agda} の成員へ送る。
<!--/-->

```agda
⋃ᶠ : (X : Type ℓ) → (X → V♯) → V♯
⋃ᶠ X f = sett (Σ[ x ∶ X ] ⟪ f x ⟫) (λ t → ⟪ f (t .fst) ⟫↪ (t .snd))
```

<!--en-->
**Lemma** (`⋃ᶠ→`{.Agda}) A member of the union lies in some `f x`{.Agda}, in the sense of the sheaf existential. Under `map♯`{.Agda}, a point of the fibre is an index `x`{.Agda} and a member `m`{.Agda} of `f x`{.Agda} whose image is `z`{.Agda}. The proof that `z`{.Agda} belongs to `f x`{.Agda} is `member`{.Agda}, transported along that path.
<!--zh-->
**引理** (`⋃ᶠ→`{.Agda}) 并集的成员属于某个 `f x`{.Agda}，这是在层化存在量化的意义下说的。在 `map♯`{.Agda} 之下，纤维中的一点是索引 `x`{.Agda} 与 `f x`{.Agda} 的成员 `m`{.Agda}，且 `m`{.Agda} 的像是 `z`{.Agda}。`z`{.Agda} 属于 `f x`{.Agda} 的证明就是 `member`{.Agda}，再沿这条路径传输。
<!--ja-->
**補題** (`⋃ᶠ→`{.Agda}) 和集合の成員は、層化存在量化の意味である `f x`{.Agda} に属する。`map♯`{.Agda} の下で、ファイバーの点は添字 `x`{.Agda} と `f x`{.Agda} の成員 `m`{.Agda} であり、`m`{.Agda} の像が `z`{.Agda} である。`z`{.Agda} が `f x`{.Agda} に属する証明は `member`{.Agda} をそのパスに沿って輸送したものである。
<!--/-->

```agda
⋃ᶠ→ : {X : Type ℓ} {f : X → V♯} {z : V♯} → z ∈ᵗ ⋃ᶠ X f → ∥ Σ[ x ∶ X ] z ∈ᵗ f x ∥♯[ ℓ ]
⋃ᶠ→ {f = f} = map♯ λ u →
  u .fst .fst , subst (_∈ᵗ f (u .fst .fst)) (u .snd) (member (f (u .fst .fst)) (u .fst .snd))
```

<!--en-->
**Lemma** (`⋃ᶠ←`{.Agda}) Conversely, suppose that `z`{.Agda} belongs to `f x`{.Agda} for some `x`{.Agda}. The function `∈-asFiber`{.Agda} converts this membership into a member `m`{.Agda} of the presentation of `f x`{.Agda} and a path from its image to `z`{.Agda}. The pair `x , m`{.Agda} is then the required index.
<!--zh-->
**引理** (`⋃ᶠ←`{.Agda}) 反过来，设 `z`{.Agda} 属于某个 `f x`{.Agda}。函数 `∈-asFiber`{.Agda} 把这个成员关系转换成 `f x`{.Agda} 的呈现中的一个成员 `m`{.Agda}，以及从它的像到 `z`{.Agda} 的一条路径。于是序对 `x , m`{.Agda} 就是所需的索引。
<!--ja-->
**補題** (`⋃ᶠ←`{.Agda}) 逆に、`z`{.Agda} がある `f x`{.Agda} に属するとする。関数 `∈-asFiber`{.Agda} はこの帰属関係を、`f x`{.Agda} の提示の成員 `m`{.Agda} と、その像から `z`{.Agda} へのパスに変換する。すると対 `x , m`{.Agda} が求める添字である。
<!--/-->

```agda
⋃ᶠ← : {X : Type ℓ} {f : X → V♯} {z : V♯} → ∥ Σ[ x ∶ X ] z ∈ᵗ f x ∥♯[ ℓ ] → z ∈ᵗ ⋃ᶠ X f
⋃ᶠ← = map♯ λ u → (u .fst , ∈-asFiber (u .snd) .fst) , ∈-asFiber (u .snd) .snd
```

<!--en-->
**Construction** (`⋃_`{.Agda}) The union of a set `v`{.Agda} is the union of the family of its members, indexed by the presentation `⟪ v ⟫`{.Agda} and embedded by `⟪ v ⟫↪`{.Agda}.
<!--zh-->
**构造** (`⋃_`{.Agda}) 集合 `v`{.Agda} 的并集，是由它的成员构成的族的并集，该族以呈现 `⟪ v ⟫`{.Agda} 为索引，并由 `⟪ v ⟫↪`{.Agda} 嵌入。
<!--ja-->
**構成** (`⋃_`{.Agda}) 集合 `v`{.Agda} の和集合は、その成員からなる族の和集合であり、この族は提示 `⟪ v ⟫`{.Agda} で添字づけられ、`⟪ v ⟫↪`{.Agda} で埋め込まれる。
<!--/-->

```agda
infix 30 ⋃_
⋃_ : V♯ → V♯
⋃ v = ⋃ᶠ ⟪ v ⟫ ⟪ v ⟫↪
```

<!--en-->
**Lemma** (`⋃→`{.Agda}) A member of `⋃ v`{.Agda} lies in some member of `v`{.Agda}. By `⋃ᶠ→`{.Agda} we obtain an index `m`{.Agda} of the presentation, and the set `⟪ v ⟫↪ m`{.Agda} belongs to `v`{.Agda} by `member`{.Agda}.
<!--zh-->
**引理** (`⋃→`{.Agda}) `⋃ v`{.Agda} 的成员属于 `v`{.Agda} 的某个成员。由 `⋃ᶠ→`{.Agda} 得到呈现的一个索引 `m`{.Agda}，而集合 `⟪ v ⟫↪ m`{.Agda} 由 `member`{.Agda} 属于 `v`{.Agda}。
<!--ja-->
**補題** (`⋃→`{.Agda}) `⋃ v`{.Agda} の成員は `v`{.Agda} のある成員に属する。`⋃ᶠ→`{.Agda} により提示の添字 `m`{.Agda} が得られ、集合 `⟪ v ⟫↪ m`{.Agda} は `member`{.Agda} により `v`{.Agda} に属する。
<!--/-->

```agda
⋃→ : {v z : V♯} → z ∈ᵗ ⋃ v → ∥ Σ[ y ∶ V♯ ] (y ∈ᵗ v) × (z ∈ᵗ y) ∥♯[ ℓ ]
⋃→ {v} r = map♯ (λ u → ⟪ v ⟫↪ (u .fst) , member v (u .fst) , u .snd) (⋃ᶠ→ r)
```

<!--en-->
**Lemma** (`⋃←`{.Agda}) Conversely, suppose that `z`{.Agda} belongs to a member `y`{.Agda} of `v`{.Agda}. The function `pick`{.Agda} must turn this pair of memberships into an index of the union, that is, a member of the presentation of `v`{.Agda} whose image carries `z`{.Agda}.
<!--zh-->
**引理** (`⋃←`{.Agda}) 反过来，设 `z`{.Agda} 属于 `v`{.Agda} 的某个成员 `y`{.Agda}。函数 `pick`{.Agda} 必须把这对成员关系变成并集的一个索引，也就是 `v`{.Agda} 的呈现中的一个成员，其像含有 `z`{.Agda}。
<!--ja-->
**補題** (`⋃←`{.Agda}) 逆に、`z`{.Agda} が `v`{.Agda} のある成員 `y`{.Agda} に属するとする。関数 `pick`{.Agda} は、この二つの帰属関係の対を和集合の添字、すなわち像が `z`{.Agda} を含む `v`{.Agda} の提示の成員に変えなければならない。
<!--/-->

```agda
⋃← : {v z : V♯} → ∥ Σ[ y ∶ V♯ ] (y ∈ᵗ v) × (z ∈ᵗ y) ∥♯[ ℓ ] → z ∈ᵗ ⋃ v
⋃← {v} {z} t = ⋃ᶠ← (map♯ pick t)
  where
  pick : Σ[ y ∶ V♯ ] (y ∈ᵗ v) × (z ∈ᵗ y) → Σ[ m ∶ ⟪ v ⟫ ] z ∈ᵗ ⟪ v ⟫↪ m
```

<!--en-->
The index is the one that `∈-asFiber`{.Agda} extracts from the membership of `y`{.Agda} in `v`{.Agda}. Its image is `y`{.Agda}, so the membership of `z`{.Agda} in `y`{.Agda} is transported along the reversed path.
<!--zh-->
索引取自 `∈-asFiber`{.Agda} 从 `y`{.Agda} 属于 `v`{.Agda} 的成员关系中提取出的那个。它的像是 `y`{.Agda}，所以 `z`{.Agda} 属于 `y`{.Agda} 的成员关系沿反转的路径传输。
<!--ja-->
添字は、`y`{.Agda} が `v`{.Agda} に属する帰属関係から `∈-asFiber`{.Agda} が取り出すものである。その像は `y`{.Agda} なので、`z`{.Agda} が `y`{.Agda} に属する帰属関係を反転したパスに沿って輸送する。
<!--/-->

```agda
  pick u = ∈-asFiber (u .snd .fst) .fst
         , subst (z ∈ᵗ_) (sym (∈-asFiber (u .snd .fst) .snd)) (u .snd .snd)
```

<!--en-->
## Successors and the natural numbers

The successor of `x`{.Agda} adds `x`{.Agda} itself to its members. Its index type is the sum of the presentation `⟪ x ⟫`{.Agda}, which indexes the old members, and one new point that is sent to `x`{.Agda}.

**Construction** (`sucV`{.Agda}) The successor `sucV x`{.Agda} is indexed by `⟪ x ⟫ ⊎ ⊤* {ℓ}`{.Agda}; the left summand is embedded by `⟪ x ⟫↪`{.Agda} and the right point is sent to `x`{.Agda}.
<!--zh-->
## 后继与自然数

`x`{.Agda} 的后继把 `x`{.Agda} 自身添到它的成员之中。它的索引类型是呈现 `⟪ x ⟫`{.Agda} 与一个新点的和：前者索引原有的成员，后者被送到 `x`{.Agda}。

**构造** (`sucV`{.Agda}) 后继 `sucV x`{.Agda} 以 `⟪ x ⟫ ⊎ ⊤* {ℓ}`{.Agda} 为索引：左加项由 `⟪ x ⟫↪`{.Agda} 嵌入，右边的点被送到 `x`{.Agda}。
<!--ja-->
## 後者と自然数

`x`{.Agda} の後者は、`x`{.Agda} 自身をその成員に加える。添字型は提示 `⟪ x ⟫`{.Agda} と新しい一点との直和であり、提示 `⟪ x ⟫`{.Agda} は元からの成員を添字づけ、新しい一点は `x`{.Agda} に送られる。

**構成** (`sucV`{.Agda}) 後者 `sucV x`{.Agda} は `⟪ x ⟫ ⊎ ⊤* {ℓ}`{.Agda} で添字づけられる。左の成分は `⟪ x ⟫↪`{.Agda} で埋め込まれ、右の点は `x`{.Agda} に送られる。
<!--/-->

```agda
sucV : V♯ → V♯
sucV x = sett (⟪ x ⟫ ⊎ ⊤* {ℓ}) (⊎-rec ⟪ x ⟫↪ (λ _ → x))
```

<!--en-->
**Lemma** (`∈sucV→`{.Agda}) A member of the successor belongs to `x`{.Agda} or equals `x`{.Agda}, in the sense of the sheaf existential. The function `which`{.Agda} sorts a point of the fibre by its index.
<!--zh-->
**引理** (`∈sucV→`{.Agda}) 后继的成员属于 `x`{.Agda} 或等于 `x`{.Agda}，这是在层化存在量化的意义下说的。函数 `which`{.Agda} 按索引对纤维中的点分类。
<!--ja-->
**補題** (`∈sucV→`{.Agda}) 後者の成員は、層化存在量化の意味で、`x`{.Agda} に属するか `x`{.Agda} に等しい。関数 `which`{.Agda} はファイバーの点を添字によって振り分ける。
<!--/-->

```agda
∈sucV→ : {x z : V♯} → z ∈ᵗ sucV x → ∥ (z ∈ᵗ x) ⊎ (z ≡ x) ∥♯[ ℓ ]
∈sucV→ {x} {z} = map♯ which
  where
  which : fiber (⊎-rec ⟪ x ⟫↪ (λ _ → x)) z → (z ∈ᵗ x) ⊎ (z ≡ x)
```

<!--en-->
An old index `inl m`{.Agda} gives a member of `x`{.Agda}: `member x m`{.Agda} is transported along the path of the fibre. The new index `inr _`{.Agda} gives an equality with `x`{.Agda}, by reversing that path.
<!--zh-->
原有的索引 `inl m`{.Agda} 给出 `x`{.Agda} 的一个成员：把 `member x m`{.Agda} 沿纤维的路径传输。新的索引 `inr _`{.Agda} 通过反转那条路径给出与 `x`{.Agda} 的等式。
<!--ja-->
元からの添字 `inl m`{.Agda} は `x`{.Agda} の成員を与える。`member x m`{.Agda} をファイバーのパスに沿って輸送すればよい。新しい添字 `inr _`{.Agda} は、そのパスを反転して `x`{.Agda} との等式を与える。
<!--/-->

```agda
  which (inl m , p) = inl (subst (_∈ᵗ x) p (member x m))
  which (inr _ , p) = inr (sym p)
```

<!--en-->
**Lemma** (`∈sucV←`{.Agda}) Conversely, each alternative gives a member of the successor. The function `back`{.Agda} chooses the index.
<!--zh-->
**引理** (`∈sucV←`{.Agda}) 反过来，每个选项都给出后继的一个成员。函数 `back`{.Agda} 选取索引。
<!--ja-->
**補題** (`∈sucV←`{.Agda}) 逆に、どちらの選択肢も後者の成員を与える。関数 `back`{.Agda} が添字を選ぶ。
<!--/-->

```agda
∈sucV← : {x z : V♯} → ∥ (z ∈ᵗ x) ⊎ (z ≡ x) ∥♯[ ℓ ] → z ∈ᵗ sucV x
∈sucV← {x} {z} = map♯ back
  where
  back : (z ∈ᵗ x) ⊎ (z ≡ x) → fiber (⊎-rec ⟪ x ⟫↪ (λ _ → x)) z
```

<!--en-->
A membership `r`{.Agda} in `x`{.Agda} is converted into an old index by `∈-asFiber`{.Agda}. An equality with `x`{.Agda} uses the new index `inr tt*`{.Agda}.
<!--zh-->
`x`{.Agda} 中的成员关系 `r`{.Agda} 由 `∈-asFiber`{.Agda} 转换成一个原有的索引。与 `x`{.Agda} 的等式则使用新的索引 `inr tt*`{.Agda}。
<!--ja-->
`x`{.Agda} への帰属関係 `r`{.Agda} は `∈-asFiber`{.Agda} によって元からの添字に変換される。`x`{.Agda} との等式は新しい添字 `inr tt*`{.Agda} を使う。
<!--/-->

```agda
  back (inl r) = inl (∈-asFiber r .fst) , ∈-asFiber r .snd
  back (inr p) = inr tt* , sym p
```

<!--en-->
**Lemma** (`∈sucV-inl`{.Agda}) The left alternative alone suffices: every member of `x`{.Agda} belongs to `sucV x`{.Agda}.
<!--zh-->
**引理** (`∈sucV-inl`{.Agda}) 只用左选项就够了：`x`{.Agda} 的每个成员都属于 `sucV x`{.Agda}。
<!--ja-->
**補題** (`∈sucV-inl`{.Agda}) 左の選択肢だけで十分である。`x`{.Agda} の各成員は `sucV x`{.Agda} に属する。
<!--/-->

```agda
∈sucV-inl : {x z : V♯} → z ∈ᵗ x → z ∈ᵗ sucV x
∈sucV-inl r = ∈sucV← ∣ inl r ∣♯
```

<!--en-->
**Lemma** (`self∈sucV`{.Agda}) The set `x`{.Agda} belongs to its own successor, by `sett-in`{.Agda} at the new index with the trivial path.
<!--zh-->
**引理** (`self∈sucV`{.Agda}) 集合 `x`{.Agda} 属于它自己的后继：在新的索引处取平凡路径，用 `sett-in`{.Agda} 即得。
<!--ja-->
**補題** (`self∈sucV`{.Agda}) 集合 `x`{.Agda} は自身の後者に属する。新しい添字で自明なパスをとり、`sett-in`{.Agda} を適用すればよい。
<!--/-->

```agda
self∈sucV : (x : V♯) → x ∈ᵗ sucV x
self∈sucV x = sett-in (inr tt*) refl
```

<!--en-->
**Construction** (`#_`{.Agda}) The [numerals]{.term-ref #numeral} are defined by recursion on the natural numbers: `# 0`{.Agda} is `∅`{.Agda}, and `# (suc n)`{.Agda} is the successor of `# n`{.Agda}.
<!--zh-->
**构造** (`#_`{.Agda}) [数码]{.term-ref #numeral}按自然数递归定义：`# 0`{.Agda} 是 `∅`{.Agda}，`# (suc n)`{.Agda} 是 `# n`{.Agda} 的后继。
<!--ja-->
**構成** (`#_`{.Agda}) [数項]{.term-ref #numeral}は自然数についての再帰で定義される。`# 0`{.Agda} は `∅`{.Agda} であり、`# (suc n)`{.Agda} は `# n`{.Agda} の後者である。
<!--/-->

```agda
infix 30 #_
#_ : ℕ → V♯
# zero = ∅
# suc n = sucV (# n)
```

<!--en-->
**Construction** (`ω`{.Agda}) The set of natural numbers is indexed by the lift of `ℕ`{.Agda} to level `ℓ`{.Agda}, and sends `n`{.Agda} to the [numeral]{.term-ref #numeral} `# n`{.Agda}; `lower`{.Agda} returns from the lift.
<!--zh-->
**构造** (`ω`{.Agda}) 自然数集以 `ℕ`{.Agda} 提升到等级 `ℓ`{.Agda} 所得的类型为索引，并把 `n`{.Agda} 送到[数码]{.term-ref #numeral} `# n`{.Agda}；`lower`{.Agda} 从提升中取回。
<!--ja-->
**構成** (`ω`{.Agda}) 自然数の集合は `ℕ`{.Agda} をレベル `ℓ`{.Agda} へ持ち上げた型で添字づけられ、`n`{.Agda} を[数項]{.term-ref #numeral} `# n`{.Agda} へ送る。`lower`{.Agda} は持ち上げから戻す。
<!--/-->

```agda
ω : V♯
ω = sett (Lift {ℓ-zero} {ℓ} ℕ) (λ n → # lower n)
```

<!--en-->
**Lemma** (`ω→`{.Agda}) A member of `ω`{.Agda} is a [numeral]{.term-ref #numeral}, in the sense of the sheaf existential. The index loses its lift by `lower`{.Agda}, and the path is reversed.
<!--zh-->
**引理** (`ω→`{.Agda}) `ω`{.Agda} 的成员是某个[数码]{.term-ref #numeral}，这是在层化存在量化的意义下说的。索引由 `lower`{.Agda} 去掉提升，路径则反转。
<!--ja-->
**補題** (`ω→`{.Agda}) `ω`{.Agda} の成員は、層化存在量化の意味で、ある[数項]{.term-ref #numeral}である。添字は `lower`{.Agda} で持ち上げを外し、パスは反転する。
<!--/-->

```agda
ω→ : {z : V♯} → z ∈ᵗ ω → ∥ Σ[ n ∶ ℕ ] z ≡ # n ∥♯[ ℓ ]
ω→ = map♯ λ u → lower (u .fst) , sym (u .snd)
```

<!--en-->
**Lemma** (`ω←`{.Agda}) Conversely, a set that is merely a [numeral]{.term-ref #numeral} belongs to `ω`{.Agda}: the index is lifted by `lift`{.Agda}, and the path is reversed.
<!--zh-->
**引理** (`ω←`{.Agda}) 反过来，仅仅是某个[数码]{.term-ref #numeral}的集合属于 `ω`{.Agda}：索引由 `lift`{.Agda} 提升，路径反转。
<!--ja-->
**補題** (`ω←`{.Agda}) 逆に、単にある[数項]{.term-ref #numeral}であるような集合は `ω`{.Agda} に属する。添字は `lift`{.Agda} で持ち上げ、パスは反転する。
<!--/-->

```agda
ω← : {z : V♯} → ∥ Σ[ n ∶ ℕ ] z ≡ # n ∥♯[ ℓ ] → z ∈ᵗ ω
ω← = map♯ λ u → lift (u .fst) , sym (u .snd)
```

<!--en-->
**Lemma** (`#-in-ω`{.Agda}) Each [numeral]{.term-ref #numeral} belongs to `ω`{.Agda}, by `sett-in`{.Agda} at the index `lift n`{.Agda} with the trivial path.
<!--zh-->
**引理** (`#-in-ω`{.Agda}) 每个[数码]{.term-ref #numeral}都属于 `ω`{.Agda}：在索引 `lift n`{.Agda} 处取平凡路径，用 `sett-in`{.Agda} 即得。
<!--ja-->
**補題** (`#-in-ω`{.Agda}) 各[数項]{.term-ref #numeral}は `ω`{.Agda} に属する。添字 `lift n`{.Agda} で自明なパスをとり、`sett-in`{.Agda} を適用すればよい。
<!--/-->

```agda
#-in-ω : (n : ℕ) → # n ∈ᵗ ω
#-in-ω n = sett-in (lift n) refl
```

<!--en-->
## Separation

A condition on the members of a set can select a subset only if the selected indices form a small type. The condition `φ`{.Agda} below is a family of null propositions at level `ℓ-suc ℓ`{.Agda}, as is every statement that quantifies over the hierarchy, so it cannot index a family of level `ℓ`{.Agda} directly. The condition must come with small copies, equivalent propositions at level `ℓ`{.Agda}. No principle of the book supplies them for every such condition. Null resizing would, but the book does not assume it. Many conditions have them for free, and for a stable condition stable resizing, which follows from the [description principle]{.term-ref #description-principle}, supplies them; so the construction takes them as an argument. The module fixes the set `v`{.Agda}, the condition `φ`{.Agda}, its nullness `nφ`{.Agda} and its small copies `sφ`{.Agda}.
<!--zh-->
## 分离

对集合成员的条件，只有当被选中的索引构成小类型时，才能选出一个子集。下面的条件 `φ`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上的零化命题族，凡是对累积层级量化的陈述都是如此，所以它不能直接充当等级 `ℓ`{.Agda} 的族的索引。条件必须带有小副本，即等级 `ℓ`{.Agda} 上与之等价的命题。本书的原理中没有哪一条为每个这样的条件提供小副本。零化命题降级可以做到，但本书不假设它。许多条件免费就有小副本，而对稳定的条件，由[描述原理]{.term-ref #description-principle}推出的稳定命题降级提供小副本；所以这个构造把小副本作为参数。该模块固定集合 `v`{.Agda}、条件 `φ`{.Agda}、它的零化性 `nφ`{.Agda} 以及它的小副本 `sφ`{.Agda}。
<!--ja-->
## 分出

集合の成員に対する条件が部分集合を選べるのは、選ばれた添字が小さな型をなすときに限る。以下の条件 `φ`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} の零化命題の族であり、階層全体にわたって量化する主張はみなそうなので、レベル `ℓ`{.Agda} の族の添字には直接使えない。条件は小さな複製、すなわちレベル `ℓ`{.Agda} の同値な命題を伴わなければならない。そのようなすべての条件に複製を与える原理は本書にはない。零化命題リサイズならば与えるが、本書はそれを仮定しない。多くの条件は無償で複製をもち、安定な条件については、[記述原理]{.term-ref #description-principle}から従う安定命題リサイズが複製を与える。そこでこの構成は複製を引数として受け取る。このモジュールは、集合 `v`{.Agda}、条件 `φ`{.Agda}、その零化性 `nφ`{.Agda}、その小さな複製 `sφ`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (v : V♯) (φ : V♯ → hProp (ℓ-suc ℓ)) (nφ : (z : V♯) → isNull ℓ (φ z))
         (sφ : (z : V♯) → hasSize ℓ (φ z)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The helper `small-φ`{.Agda} gives, for a member `m`{.Agda} of the presentation of `v`{.Agda}, the small copy `sφ`{.Agda} of the condition at the corresponding set `⟪ v ⟫↪ m`{.Agda}.
<!--zh-->
辅助函数 `small-φ`{.Agda} 对 `v`{.Agda} 的呈现中的成员 `m`{.Agda}，给出条件在对应集合 `⟪ v ⟫↪ m`{.Agda} 处的小副本 `sφ`{.Agda}。
<!--ja-->
補助関数 `small-φ`{.Agda} は、`v`{.Agda} の提示の成員 `m`{.Agda} に対して、対応する集合 `⟪ v ⟫↪ m`{.Agda} での条件の小さな複製 `sφ`{.Agda} を与える。
<!--/-->

```agda
  private
    small-φ : ⟪ v ⟫ → hProp ℓ
    small-φ m = sφ (⟪ v ⟫↪ m) .fst
```

<!--en-->
**Construction** (`separateˢ`{.Agda}) The separated set is indexed by those members `m`{.Agda} of the presentation of `v`{.Agda} at which the small copy of `φ`{.Agda} holds, and embeds them by `⟪ v ⟫↪`{.Agda}.
<!--zh-->
**构造** (`separateˢ`{.Agda}) 分离出的集合以 `v`{.Agda} 的呈现中那些使 `φ`{.Agda} 的小副本成立的成员 `m`{.Agda} 为索引，并由 `⟪ v ⟫↪`{.Agda} 嵌入它们。
<!--ja-->
**構成** (`separateˢ`{.Agda}) 分出された集合は、`v`{.Agda} の提示の成員のうち `φ`{.Agda} の小さな複製が成り立つ `m`{.Agda} で添字づけられ、それらを `⟪ v ⟫↪`{.Agda} で埋め込む。
<!--/-->

```agda
  separateˢ : V♯
  separateˢ = sett (Σ[ m ∶ ⟪ v ⟫ ] ⟨ small-φ m ⟩) (λ t → ⟪ v ⟫↪ (t .fst))
```

<!--en-->
**Lemma** (`separateˢ→`{.Agda}) A member `z`{.Agda} of the separated set belongs to `v`{.Agda} and satisfies `φ`{.Agda}.
<!--zh-->
**引理** (`separateˢ→`{.Agda}) 分离出的集合的成员 `z`{.Agda} 属于 `v`{.Agda} 并满足 `φ`{.Agda}。
<!--ja-->
**補題** (`separateˢ→`{.Agda}) 分出された集合の成員 `z`{.Agda} は `v`{.Agda} に属し、`φ`{.Agda} を満たす。
<!--/-->

```agda
  separateˢ→ : {z : V♯} → z ∈ᵗ separateˢ → (z ∈ᵗ v) × ⟨ φ z ⟩
```

<!--en-->
**Proof** The target is a null proposition `Goal`{.Agda}, defined below, so `sett-out`{.Agda} applies. Given an index `t`{.Agda} and a path `p`{.Agda} from its image to `z`{.Agda}, membership in `v`{.Agda} is `member`{.Agda} transported along `p`{.Agda}. The condition is the small copy at `t`{.Agda}, carried back by the inverse of the equivalence of `sφ`{.Agda} and then transported along `p`{.Agda}.
<!--zh-->
**证明** 目标是下面定义的零化命题 `Goal`{.Agda}，所以可用 `sett-out`{.Agda}。给定索引 `t`{.Agda} 以及从它的像到 `z`{.Agda} 的路径 `p`{.Agda}，属于 `v`{.Agda} 的证明是沿 `p`{.Agda} 传输的 `member`{.Agda}。条件则是 `t`{.Agda} 处的小副本，先经 `sφ`{.Agda} 给出的等价的逆映射带回，再沿 `p`{.Agda} 传输。
<!--ja-->
**証明** 目標は下で定義する零化命題 `Goal`{.Agda} なので、`sett-out`{.Agda} が使える。添字 `t`{.Agda} と、その像から `z`{.Agda} へのパス `p`{.Agda} が与えられたとき、`v`{.Agda} への帰属は `member`{.Agda} を `p`{.Agda} に沿って輸送したものである。条件は `t`{.Agda} での小さな複製を、`sφ`{.Agda} が与える同値の逆写像で戻し、`p`{.Agda} に沿って輸送したものである。
<!--/-->

```agda
  separateˢ→ {z} = sett-out (Goal .fst) (Goal .snd) λ t p →
      subst (_∈ᵗ v) p (member v (t .fst))
    , subst (λ w → ⟨ φ w ⟩) p (invEq (sφ (⟪ v ⟫↪ (t .fst)) .snd) (t .snd))
    where
```

<!--en-->
The target `Goal`{.Agda} is the conjunction `(z ∈ v) ∧̃ (φ z , nφ z)`{.Agda} of the two null propositions, taken from `Connectives`{.Agda}; its first component is the conjunction of membership and the condition, and its second component is the nullness that `sett-out`{.Agda} needs.
<!--zh-->
目标 `Goal`{.Agda} 是取自 `Connectives`{.Agda} 的两个零化命题的合取 `(z ∈ v) ∧̃ (φ z , nφ z)`{.Agda}；它的第一分量是成员关系与条件的合取，第二分量是 `sett-out`{.Agda} 所需的零化性。
<!--ja-->
目標 `Goal`{.Agda} は、`Connectives`{.Agda} の二つの零化命題の連言 `(z ∈ v) ∧̃ (φ z , nφ z)`{.Agda} である。その第一成分は帰属と条件の連言であり、第二成分は `sett-out`{.Agda} が必要とする零化性である。
<!--/-->

```agda
    open Connectives {ℓ} {ℓ-suc ℓ} using ( _∧̃_ )
    Goal : Ω♯⁺ ℓ
    Goal = (z ∈ v) ∧̃ (φ z , nφ z)
```

<!--en-->
**Lemma** (`separateˢ←`{.Agda}) Conversely, a member of `v`{.Agda} that satisfies `φ`{.Agda} belongs to the separated set. We first fix its index in the presentation of `v`{.Agda}.
<!--zh-->
**引理** (`separateˢ←`{.Agda}) 反过来，`v`{.Agda} 的满足 `φ`{.Agda} 的成员属于分离出的集合。我们先在 `v`{.Agda} 的呈现中取定它的索引。
<!--ja-->
**補題** (`separateˢ←`{.Agda}) 逆に、`v`{.Agda} の成員で `φ`{.Agda} を満たすものは、分出された集合に属する。まず `v`{.Agda} の提示におけるその添字を定める。
<!--/-->

```agda
  separateˢ← : {z : V♯} → z ∈ᵗ v → ⟨ φ z ⟩ → z ∈ᵗ separateˢ
  separateˢ← {z} r q = ∣ (m , s) , p ∣♯
    where
    m : ⟪ v ⟫
    m = ∈-asFiber r .fst
```

<!--en-->
The index `m`{.Agda} has a path `p`{.Agda} from its image to `z`{.Agda}, and transporting the proof of `φ z`{.Agda} backwards along `p`{.Agda} gives the condition `q'`{.Agda} at the image of `m`{.Agda}.
<!--zh-->
索引 `m`{.Agda} 有一条从它的像到 `z`{.Agda} 的路径 `p`{.Agda}，把 `φ z`{.Agda} 的证明沿 `p`{.Agda} 反向传输，就得到条件在 `m`{.Agda} 的像处成立的证明 `q'`{.Agda}。
<!--ja-->
添字 `m`{.Agda} には、その像から `z`{.Agda} へのパス `p`{.Agda} があり、`φ z`{.Agda} の証明を `p`{.Agda} に沿って逆向きに輸送すると、`m`{.Agda} の像での条件 `q'`{.Agda} が得られる。
<!--/-->

```agda
    p : ⟪ v ⟫↪ m ≡ z
    p = ∈-asFiber r .snd
    q' : ⟨ φ (⟪ v ⟫↪ m) ⟩
    q' = subst (λ w → ⟨ φ w ⟩) (sym p) q
```

<!--en-->
Applying the forward map of the equivalence of `sφ`{.Agda} to `q'`{.Agda} gives the small copy `s`{.Agda}, so the pair `m , s`{.Agda} is an index of `z`{.Agda} in the separated set.
<!--zh-->
把 `sφ`{.Agda} 给出的等价的正向映射作用于 `q'`{.Agda}，就得到小副本 `s`{.Agda}，于是序对 `m , s`{.Agda} 就是 `z`{.Agda} 在分离出的集合中的索引。
<!--ja-->
`sφ`{.Agda} が与える同値の順方向の写像を `q'`{.Agda} に適用すると小さな複製 `s`{.Agda} が得られ、対 `m , s`{.Agda} が分出された集合における `z`{.Agda} の添字になる。
<!--/-->

```agda
    s : ⟨ small-φ m ⟩
    s = equivFun (sφ (⟪ v ⟫↪ m) .snd) q'
```

</div>
</details>

<!--en-->
## The power set

A subset of `v`{.Agda} is determined by which members of `v`{.Agda} it contains, and these members are indexed by the small type `⟪ v ⟫`{.Agda}. A subset is therefore coded by a function from `⟪ v ⟫`{.Agda} to a small type of truth values, and the power set is indexed by all such codes. Ω♯-resizing supplies the small type through the module `Encoding`{.Agda}: a type `Ω`{.Agda} of level `ℓ`{.Agda} equivalent to the small truth values `Ω♯ ℓ`{.Agda}, with the maps `code`{.Agda} and `decode`{.Agda}. By `∈-small`{.Agda}, the statement that one set belongs to another has a small copy, and its nullness is `∈-smallNull`{.Agda}, so `∈₀ z x`{.Agda} is a small truth value.
<!--zh-->
## 幂集

`v`{.Agda} 的一个子集由它含有 `v`{.Agda} 的哪些成员所确定，而这些成员由小类型 `⟪ v ⟫`{.Agda} 索引。因此子集由一个从 `⟪ v ⟫`{.Agda} 到某个小真值类型的函数编码，幂集则以所有这样的编码为索引。Ω♯ 降级通过模块 `Encoding`{.Agda} 提供这个小类型：等级 `ℓ`{.Agda} 的类型 `Ω`{.Agda}，它等价于小真值 `Ω♯ ℓ`{.Agda}，并带有映射 `code`{.Agda} 与 `decode`{.Agda}。由 `∈-small`{.Agda}，一个集合属于另一个集合的陈述有小副本，其零化性是 `∈-smallNull`{.Agda}，所以 `∈₀ z x`{.Agda} 是一个小真值。
<!--ja-->
## 冪集合

`v`{.Agda} の部分集合は、`v`{.Agda} のどの成員を含むかで決まり、それらの成員は小さな型 `⟪ v ⟫`{.Agda} で添字づけられる。したがって部分集合は `⟪ v ⟫`{.Agda} から小さな真理値の型への関数で符号化され、冪集合はそのようなすべての符号で添字づけられる。Ω♯ リサイズは、モジュール `Encoding`{.Agda} を通してこの小さな型を与える。小さな真理値 `Ω♯ ℓ`{.Agda} と同値なレベル `ℓ`{.Agda} の型 `Ω`{.Agda} と、写像 `code`{.Agda}、`decode`{.Agda} である。`∈-small`{.Agda} により、ある集合が別の集合に属するという主張は小さな複製をもち、その零化性が `∈-smallNull`{.Agda} なので、`∈₀ z x`{.Agda} は小さな真理値である。
<!--/-->

```agda
open Encoding Ω♯r

∈₀ : V♯ → V♯ → Ω♯ ℓ
∈₀ z x = ∈-small z x .fst , ∈-smallNull z x
```

<!--en-->
**Construction** (`subsetOf`{.Agda}) The code `c`{.Agda} of a subset assigns a small truth value to each member `m`{.Agda} of the presentation of `v`{.Agda}. The subset consists of those `m`{.Agda} at which `decode (c m)`{.Agda} holds, embedded by `⟪ v ⟫↪`{.Agda}.
<!--zh-->
**构造** (`subsetOf`{.Agda}) 子集的编码 `c`{.Agda} 给 `v`{.Agda} 的呈现中的每个成员 `m`{.Agda} 指派一个小真值。这个子集由使 `decode (c m)`{.Agda} 成立的那些 `m`{.Agda} 构成，并由 `⟪ v ⟫↪`{.Agda} 嵌入。
<!--ja-->
**構成** (`subsetOf`{.Agda}) 部分集合の符号 `c`{.Agda} は、`v`{.Agda} の提示の各成員 `m`{.Agda} に小さな真理値を割り当てる。部分集合は `decode (c m)`{.Agda} が成り立つ `m`{.Agda} からなり、`⟪ v ⟫↪`{.Agda} で埋め込まれる。
<!--/-->

```agda
subsetOf : (v : V♯) → (⟪ v ⟫ → Ω) → V♯
subsetOf v c = sett (Σ[ m ∶ ⟪ v ⟫ ] ⟨ decode (c m) ⟩♯) (λ t → ⟪ v ⟫↪ (t .fst))
```

<!--en-->
**Construction** (`𝒫V`{.Agda}) The power set is indexed by all codes of subsets and sends the code `c`{.Agda} to `subsetOf v c`{.Agda}. Its index type `⟪ v ⟫ → Ω`{.Agda} lives at level `ℓ`{.Agda}, so the power set is again a set of the hierarchy.
<!--zh-->
**构造** (`𝒫V`{.Agda}) 幂集以所有子集的编码为索引，并把编码 `c`{.Agda} 送到 `subsetOf v c`{.Agda}。它的索引类型 `⟪ v ⟫ → Ω`{.Agda} 位于等级 `ℓ`{.Agda}，所以幂集仍是累积层级的集合。
<!--ja-->
**構成** (`𝒫V`{.Agda}) 冪集合はすべての部分集合の符号で添字づけられ、符号 `c`{.Agda} を `subsetOf v c`{.Agda} に送る。添字型 `⟪ v ⟫ → Ω`{.Agda} はレベル `ℓ`{.Agda} にあるので、冪集合も階層の集合である。
<!--/-->

```agda
𝒫V : V♯ → V♯
𝒫V v = sett (⟪ v ⟫ → Ω) (subsetOf v)
```

<!--en-->
**Definition** (`_⊆ᵗ_`{.Agda}) The inclusion `x ⊆ᵗ y`{.Agda} says that every member of `x`{.Agda} belongs to `y`{.Agda}. It lives at level `ℓ-suc ℓ`{.Agda}, because it quantifies over the hierarchy.
<!--zh-->
**定义** (`_⊆ᵗ_`{.Agda}) 包含 `x ⊆ᵗ y`{.Agda} 说的是 `x`{.Agda} 的每个成员都属于 `y`{.Agda}。它位于等级 `ℓ-suc ℓ`{.Agda}，因为它对累积层级量化。
<!--ja-->
**定義** (`_⊆ᵗ_`{.Agda}) 包含 `x ⊆ᵗ y`{.Agda} は、`x`{.Agda} のすべての成員が `y`{.Agda} に属することを述べる。階層全体にわたって量化するので、レベル `ℓ-suc ℓ`{.Agda} にある。
<!--/-->

```agda
_⊆ᵗ_ : V♯ → V♯ → Type (ℓ-suc ℓ)
x ⊆ᵗ y = (z : V♯) → z ∈ᵗ x → z ∈ᵗ y
```

<!--en-->
**Lemma** (`power→`{.Agda}) Every member of the power set of `v`{.Agda} is a subset of `v`{.Agda}.
<!--zh-->
**引理** (`power→`{.Agda}) `v`{.Agda} 的幂集的每个成员都是 `v`{.Agda} 的子集。
<!--ja-->
**補題** (`power→`{.Agda}) `v`{.Agda} の冪集合の各成員は `v`{.Agda} の部分集合である。
<!--/-->

```agda
power→ : {v x : V♯} → x ∈ᵗ 𝒫V v → x ⊆ᵗ v
```

<!--en-->
**Proof** Eliminate the membership with `sett-out`{.Agda}. Given a code `c`{.Agda}, a path `p`{.Agda} from `subsetOf v c`{.Agda} to `x`{.Agda}, a set `z`{.Agda} and a proof `r`{.Agda} that `z`{.Agda} belongs to `x`{.Agda}, transport `r`{.Agda} along `p`{.Agda} to a membership in `subsetOf v c`{.Agda}. A second `sett-out`{.Agda} reads an index of that membership. Its image is a member of `v`{.Agda} by `member`{.Agda}, and it is transported to `z`{.Agda}. The statement `Sub`{.Agda} that `x`{.Agda} is included in `v`{.Agda} is a null proposition, as the two local definitions below show.
<!--zh-->
**证明** 用 `sett-out`{.Agda} 消去成员关系。给定编码 `c`{.Agda}、从 `subsetOf v c`{.Agda} 到 `x`{.Agda} 的路径 `p`{.Agda}、集合 `z`{.Agda}，以及 `z`{.Agda} 属于 `x`{.Agda} 的证明 `r`{.Agda}，沿 `p`{.Agda} 把 `r`{.Agda} 传输成属于 `subsetOf v c`{.Agda} 的成员关系。第二次 `sett-out`{.Agda} 读出该成员关系的一个索引，它的像由 `member`{.Agda} 属于 `v`{.Agda}，再传输到 `z`{.Agda}。「`x`{.Agda} 包含于 `v`{.Agda}」这一陈述 `Sub`{.Agda} 是零化命题，下面两个局部定义说明了这一点。
<!--ja-->
**証明** 帰属関係を `sett-out`{.Agda} で除去する。符号 `c`{.Agda}、`subsetOf v c`{.Agda} から `x`{.Agda} へのパス `p`{.Agda}、集合 `z`{.Agda}、`z`{.Agda} が `x`{.Agda} に属する証明 `r`{.Agda} が与えられたとき、`r`{.Agda} を `p`{.Agda} に沿って `subsetOf v c`{.Agda} への帰属関係へ輸送する。二度目の `sett-out`{.Agda} がその帰属関係の添字を読み取り、その像は `member`{.Agda} により `v`{.Agda} に属し、`z`{.Agda} へ輸送される。`x`{.Agda} が `v`{.Agda} に含まれるという主張 `Sub`{.Agda} が零化命題であることは、以下の二つの局所定義が示す。
<!--/-->

```agda
power→ {v} {x} = sett-out Sub nullSub λ c p z r →
  sett-out ((z ∈ v) .fst) ((z ∈ v) .snd) (λ t q → subst (_∈ᵗ v) q (member v (t .fst)))
    (subst (z ∈ᵗ_) (sym p) r)
  where
```

<!--en-->
The statement `Sub`{.Agda} is a proposition because each membership in `v`{.Agda} is one, by `isProp∈ᵗ`{.Agda}.
<!--zh-->
陈述 `Sub`{.Agda} 是命题，因为属于 `v`{.Agda} 的每个成员关系都是命题 (`isProp∈ᵗ`{.Agda})。
<!--ja-->
主張 `Sub`{.Agda} は命題である。`v`{.Agda} への各帰属関係が命題だからである (`isProp∈ᵗ`{.Agda})。
<!--/-->

```agda
  Sub : hProp (ℓ-suc ℓ)
  Sub = (x ⊆ᵗ v) , isPropΠ2 λ z _ → isProp∈ᵗ z v
```

<!--en-->
It is null: for an irrefutable proposition `P`{.Agda} and inclusions `f p`{.Agda} indexed by `P`{.Agda}, the membership of a fixed `z`{.Agda} in `v`{.Agda} is itself null, and applies to the family `f p z r`{.Agda}.
<!--zh-->
它是零化的：对不可反驳命题 `P`{.Agda} 以及由 `P`{.Agda} 索引的包含 `f p`{.Agda}，固定的 `z`{.Agda} 属于 `v`{.Agda} 的成员关系本身是零化命题，可作用于族 `f p z r`{.Agda}。
<!--ja-->
それは零化的である。反論不能な命題 `P`{.Agda} と `P`{.Agda} で添字づけられた包含 `f p`{.Agda} について、固定した `z`{.Agda} の `v`{.Agda} への帰属関係はそれ自体が零化命題であり、族 `f p z r`{.Agda} に適用できる。
<!--/-->

```agda
  nullSub : isNull ℓ Sub
  nullSub P d f z r = (z ∈ v) .snd P d λ p → f p z r
```

<!--en-->
**Lemma** (`power←`{.Agda}) Conversely, every subset of `v`{.Agda} belongs to the power set of `v`{.Agda}. Let `sub`{.Agda} witness that `x`{.Agda} is included in `v`{.Agda}. We must find a code whose subset is `x`{.Agda}.
<!--zh-->
**引理** (`power←`{.Agda}) 反过来，`v`{.Agda} 的每个子集都属于 `v`{.Agda} 的幂集。设 `sub`{.Agda} 见证 `x`{.Agda} 包含于 `v`{.Agda}。我们要找一个编码，使它的子集是 `x`{.Agda}。
<!--ja-->
**補題** (`power←`{.Agda}) 逆に、`v`{.Agda} の部分集合は `v`{.Agda} の冪集合に属する。`sub`{.Agda} を `x`{.Agda} が `v`{.Agda} に含まれることの証拠とする。部分集合が `x`{.Agda} になるような符号を見つけなければならない。
<!--/-->

```agda
power← : {v x : V♯} → x ⊆ᵗ v → x ∈ᵗ 𝒫V v
```

<!--en-->
**Proof** Take the code `c₀`{.Agda} that assigns to a member `m`{.Agda} of the presentation the small truth value of the statement that `⟪ v ⟫↪ m`{.Agda} belongs to `x`{.Agda}. The equation `subsetOf v c₀ ≡ x`{.Agda} follows from `extensionality`{.Agda} and the two inclusions below.
<!--zh-->
**证明** 取编码 `c₀`{.Agda}，它给呈现的成员 `m`{.Agda} 指派陈述「`⟪ v ⟫↪ m`{.Agda} 属于 `x`{.Agda}」的小真值。等式 `subsetOf v c₀ ≡ x`{.Agda} 由 `extensionality`{.Agda} 和下面两个包含得到。
<!--ja-->
**証明** 符号 `c₀`{.Agda} として、提示の成員 `m`{.Agda} に、`⟪ v ⟫↪ m`{.Agda} が `x`{.Agda} に属するという主張の小さな真理値を割り当てるものをとる。等式 `subsetOf v c₀ ≡ x`{.Agda} は `extensionality`{.Agda} と以下の二つの包含から従う。
<!--/-->

```agda
power← {v} {x} sub = ∣ c₀ , extensionality (subsetOf v c₀) x to from ∣♯
  where
  c₀ : ⟪ v ⟫ → Ω
  c₀ m = code (∈₀ (⟪ v ⟫↪ m) x)
```

<!--en-->
Every member of `subsetOf v c₀`{.Agda} belongs to `x`{.Agda}. An index `t`{.Agda} whose image is `z`{.Agda} satisfies `decode (c₀ (t .fst))`{.Agda}. By `decode-code`{.Agda} this is the small truth value of the membership, and the equivalence of `∈-small`{.Agda} turns it into a proof that the image of `t`{.Agda} belongs to `x`{.Agda}, which is transported to `z`{.Agda}.
<!--zh-->
`subsetOf v c₀`{.Agda} 的每个成员都属于 `x`{.Agda}。像为 `z`{.Agda} 的索引 `t`{.Agda} 满足 `decode (c₀ (t .fst))`{.Agda}。由 `decode-code`{.Agda}，这就是该成员关系的小真值，`∈-small`{.Agda} 的等价把它变成「`t`{.Agda} 的像属于 `x`{.Agda}」的证明，再传输到 `z`{.Agda}。
<!--ja-->
`subsetOf v c₀`{.Agda} の各成員は `x`{.Agda} に属する。像が `z`{.Agda} である添字 `t`{.Agda} は `decode (c₀ (t .fst))`{.Agda} を満たす。`decode-code`{.Agda} によりこれはその帰属関係の小さな真理値であり、`∈-small`{.Agda} の同値がそれを「`t`{.Agda} の像が `x`{.Agda} に属する」という証明に変え、それを `z`{.Agda} へ輸送する。
<!--/-->

```agda
  to : (z : V♯) → z ∈ᵗ subsetOf v c₀ → z ∈ᵗ x
  to z = sett-out ((z ∈ x) .fst) ((z ∈ x) .snd) λ t q →
    subst (_∈ᵗ x) q (invEq (∈-small (⟪ v ⟫↪ (t .fst)) x .snd)
      (subst ⟨_⟩♯ (decode-code (∈₀ (⟪ v ⟫↪ (t .fst)) x)) (t .snd)))
```

<!--en-->
For the converse, consider first a member `z`{.Agda} of `x`{.Agda} together with an index `t`{.Agda} of `z`{.Agda} in the presentation of `v`{.Agda}. The same two equivalences, used in the forward direction, show that `t`{.Agda} satisfies the code, and `∣_∣♯`{.Agda} gives the index in the subset.
<!--zh-->
反方向先考虑 `x`{.Agda} 的成员 `z`{.Agda} 连同它在 `v`{.Agda} 的呈现中的索引 `t`{.Agda}。把同样两个等价按正向使用，可知 `t`{.Agda} 满足该编码，`∣_∣♯`{.Agda} 便给出子集中的索引。
<!--ja-->
逆向きでは、まず `x`{.Agda} の成員 `z`{.Agda} と、`v`{.Agda} の提示におけるその添字 `t`{.Agda} を考える。同じ二つの同値を順方向に使うと `t`{.Agda} が符号を満たすことがわかり、`∣_∣♯`{.Agda} が部分集合における添字を与える。
<!--/-->

```agda
  hit : (z : V♯) → z ∈ᵗ x → Σ[ m ∶ ⟪ v ⟫ ] (⟪ v ⟫↪ m ≡ z) → z ∈ᵗ subsetOf v c₀
  hit z r t = ∣ (t .fst , subst ⟨_⟩♯ (sym (decode-code (∈₀ (⟪ v ⟫↪ (t .fst)) x)))
                             (equivFun (∈-small (⟪ v ⟫↪ (t .fst)) x .snd)
                               (subst (_∈ᵗ x) (sym (t .snd)) r))) , t .snd ∣♯
```

<!--en-->
Since `z`{.Agda} belongs to `v`{.Agda} by `sub`{.Agda}, the function `∈-asFiber`{.Agda} supplies such an index, and `hit`{.Agda} finishes the proof.
<!--zh-->
由于 `sub`{.Agda} 保证 `z`{.Agda} 属于 `v`{.Agda}，函数 `∈-asFiber`{.Agda} 提供这样的索引，`hit`{.Agda} 即完成证明。
<!--ja-->
`sub`{.Agda} により `z`{.Agda} は `v`{.Agda} に属するので、関数 `∈-asFiber`{.Agda} がそのような添字を与え、`hit`{.Agda} が証明を完成させる。
<!--/-->

```agda
  from : (z : V♯) → z ∈ᵗ x → z ∈ᵗ subsetOf v c₀
  from z r = hit z r (∈-asFiber (sub z r))
```

<!--en-->
## Recap

The standard sets of the hierarchy are families `sett X ix`{.Agda} with a chosen index type, and their membership is characterized through `sett-in`{.Agda} and `sett-out`{.Agda}: the empty set (`∅-empty`{.Agda}), singletons and pairs (`singl→`{.Agda}, `pair→`{.Agda}, `pair←`{.Agda}), unions (`⋃→`{.Agda}, `⋃←`{.Agda}), successors (`∈sucV→`{.Agda}, `∈sucV←`{.Agda}), the [numerals]{.term-ref #numeral} and `ω`{.Agda} (`ω→`{.Agda}, `ω←`{.Agda}), separation (`separateˢ→`{.Agda}, `separateˢ←`{.Agda}) and power sets (`power→`{.Agda}, `power←`{.Agda}). Wherever a disjunction or an existence occurs, it is a sheaf existential, which is eliminated only into null propositions. Resizing enters in two places: through the presentations of sets for unions, successors, separation and power sets, and through the small codes of truth values for power sets. Separation by a condition at level `ℓ-suc ℓ`{.Agda} asks for small copies of the condition, which its caller supplies. Thus the sets that the axioms of ZF ask for exist in `V♯`{.Agda}, each with exactly its expected members.
<!--zh-->
## 小结

累积层级的标准集合都是选定了索引类型的族 `sett X ix`{.Agda}，它们的成员关系经由 `sett-in`{.Agda} 与 `sett-out`{.Agda} 得到刻画：空集 (`∅-empty`{.Agda})、单元素集与配对 (`singl→`{.Agda}、`pair→`{.Agda}、`pair←`{.Agda})、并集 (`⋃→`{.Agda}、`⋃←`{.Agda})、后继 (`∈sucV→`{.Agda}、`∈sucV←`{.Agda})、[数码]{.term-ref #numeral}与 `ω`{.Agda} (`ω→`{.Agda}、`ω←`{.Agda})、分离 (`separateˢ→`{.Agda}、`separateˢ←`{.Agda}) 以及幂集 (`power→`{.Agda}、`power←`{.Agda})。凡出现析取或存在之处，它都是层化存在量化，只能消去到零化命题中。降级在两处进入：并集、后继、分离与幂集通过集合的呈现，幂集通过真值的小编码。对等级 `ℓ-suc ℓ`{.Agda} 上条件的分离要求条件的小副本，由调用者提供。因此 ZF 的公理所要求的集合都存在于 `V♯`{.Agda} 中，每个都恰好具有预期的成员。
<!--ja-->
## まとめ

階層の標準的な集合は、添字型を選んだ族 `sett X ix`{.Agda} であり、その帰属関係は `sett-in`{.Agda} と `sett-out`{.Agda} を通して特徴づけられる。空集合 (`∅-empty`{.Agda})、一元集合と対 (`singl→`{.Agda}、`pair→`{.Agda}、`pair←`{.Agda})、和集合 (`⋃→`{.Agda}、`⋃←`{.Agda})、後者 (`∈sucV→`{.Agda}、`∈sucV←`{.Agda})、[数項]{.term-ref #numeral}と `ω`{.Agda} (`ω→`{.Agda}、`ω←`{.Agda})、分出 (`separateˢ→`{.Agda}、`separateˢ←`{.Agda})、冪集合 (`power→`{.Agda}、`power←`{.Agda}) がそれである。選言や存在が現れる箇所はすべて層化存在量化であり、それは零化命題へしか除去できない。リサイズは二か所で入る。和集合、後者、分出、冪集合では集合の提示を通して、冪集合では真理値の小さな符号を通してである。レベル `ℓ-suc ℓ`{.Agda} の条件による分出は条件の小さな複製を求め、それは呼び出す側が与える。したがって ZF の公理が求める集合は `V♯`{.Agda} に存在し、いずれもちょうど期待される成員をもつ。
<!--/-->
