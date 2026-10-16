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
In the [hierarchy]{.term-ref #hierarchy} `V♯`{.Agda}, the constructor `sett`{.Agda} forms the set of the values of a family `ix`{.Agda} indexed by a type `X`{.Agda} at level `ℓ`{.Agda}, and every set has a canonical presentation, a type at level `ℓ`{.Agda} that indexes its members. Set theory asks for particular sets: the empty set, the pair of two sets, the union of a set, the successor of a set, an infinite set, the subset of a set cut out by a condition, and the power set of a set. Which family gives each of them, and does the resulting set have exactly the expected members?

For each set we choose an index type and an indexing map, then prove the characterization of membership in both directions. Where the characterization contains a disjunction or an existence, it holds in the strong form, as a sheaf existential.

Unions, successors, separation and power sets index the members of a given set by its canonical presentation, which rests on Ω♯-resizing; the [numerals]{.term-ref #numeral} and `ω`{.Agda} inherit the assumption through successors. Power sets also use the small codes of truth values that Ω♯-resizing supplies. The remaining sets need no assumption. Separation by a condition at level `ℓ-suc ℓ`{.Agda} also needs small copies of the condition, and the construction takes them as an argument. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
在[层级]{.term-ref #hierarchy} `V♯`{.Agda} 中，构造子 `sett`{.Agda} 把以等级 `ℓ`{.Agda} 的类型 `X`{.Agda} 为索引的族 `ix`{.Agda} 的各个值收集成一个集合，而每个集合都有典范呈现，即为其元素编号的一个等级 `ℓ`{.Agda} 上的类型。集合论要求一些特定的集合：空集、两个集合的配对、一个集合的并集、一个集合的后继、一个无穷集合、由条件从一个集合中分离出的子集，以及一个集合的幂集。它们各由哪个族给出？所得的集合是否恰好具有预期的元素？

对每个集合，我们先选定索引类型与索引映射，再从两个方向证明其成员关系的刻画。刻画中出现析取或存在时，它取强形式，即层化存在量化。

并集、后继、分离以及幂集都用给定集合的典范呈现为它的元素编号，而典范呈现依赖 Ω♯ 降级；[数码]{.term-ref #numeral}与 `ω`{.Agda} 经由后继继承这一假设。幂集还要用到 Ω♯ 降级提供的真值的小编码。其余集合不需要任何假设。按等级 `ℓ-suc ℓ`{.Agda} 上的条件作分离，还需要条件的小副本，这一构造把它们作为参数。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
階層 `V♯`{.Agda} では、構成子 `sett`{.Agda} が、レベル `ℓ`{.Agda} の型 `X`{.Agda} で添字づけられた族 `ix`{.Agda} の値を集めて一つの集合を作る。さらに、どの集合も正準な提示、すなわちその要素を添字づけるレベル `ℓ`{.Agda} の型をもつ。集合論は特定の集合を求める。空集合、二つの集合の対、集合の和集合、集合の後者、無限集合、条件によって集合から分出される部分集合、集合の冪集合である。それぞれはどの族で与えられ、得られた集合はちょうど期待される要素をもつだろうか。

各集合について、添字型と添字写像を選び、帰属関係の特徴づけを両方向に示す。特徴づけに選言や存在が現れるときは、強い形、すなわち層化存在量化で成り立つ。

和集合、後者、分出、冪集合は、与えられた集合の要素をその正準な提示で添字づける。正準な提示は Ω♯ リサイズに基づき、[数項]{.term-ref #numeral}と `ω`{.Agda} は後者の構成を通してこの仮定を受け継ぐ。冪集合はさらに、Ω♯ リサイズが与える真理値の小さな符号も用いる。残りの集合は仮定を必要としない。レベル `ℓ-suc ℓ`{.Agda} の条件による分出には条件の小さな複製も必要であり、この構成はそれを引数として受け取る。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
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

Every construction below is a set `sett X ix`{.Agda} for a suitable index type `X`{.Agda} and indexing map `ix`{.Agda}. Its membership is therefore characterized through two lemmas about `sett`{.Agda}: an index that `ix`{.Agda} sends to `z`{.Agda} proves that `z`{.Agda} belongs to the set, and a membership can be used as such an index when the goal is a null proposition. Membership in the structure `𝒮̃ᵥ`{.Agda} takes values in the truth values `Ω♯⁺ ℓ`{.Agda}, the null propositions one level up. As in the preceding chapters, `TruthView`{.Agda} supplies the type `z ∈ᵗ x`{.Agda} of proofs that `z`{.Agda} belongs to `x`{.Agda}.
<!--zh-->
## 由族给出的集合

下面的每个构造都是由合适的索引类型 `X`{.Agda} 与索引映射 `ix`{.Agda} 给出的集合 `sett X ix`{.Agda}。因此它们的成员关系都借助关于 `sett`{.Agda} 的两个引理来刻画：被 `ix`{.Agda} 送到 `z`{.Agda} 的索引证明 `z`{.Agda} 属于该集合；而当目标是零化命题时，成员关系可以当作这样的索引来使用。结构 `𝒮̃ᵥ`{.Agda} 的成员关系取值于真值 `Ω♯⁺ ℓ`{.Agda}，即高一级的零化命题。与前几章一样，`TruthView`{.Agda} 给出「`z`{.Agda} 属于 `x`{.Agda}」的证明所在的类型 `z ∈ᵗ x`{.Agda}。
<!--ja-->
## 族で与えられる集合

以下の構成はどれも、適当な添字型 `X`{.Agda} と添字写像 `ix`{.Agda} による集合 `sett X ix`{.Agda} である。したがってその帰属関係は、`sett`{.Agda} についての二つの補題を通して特徴づけられる。`ix`{.Agda} が `z`{.Agda} に送る添字は `z`{.Agda} がその集合に属することを示し、ゴールが零化命題であれば、帰属をそのような添字として使える。構造 `𝒮̃ᵥ`{.Agda} の帰属関係は真理値 `Ω♯⁺ ℓ`{.Agda}、すなわち一つ上の零化命題に値をとる。これまでの章と同じく、`TruthView`{.Agda} が、`z`{.Agda} が `x`{.Agda} に属するという証明の型 `z ∈ᵗ x`{.Agda} を与える。
<!--/-->

```agda
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
By the definition of membership, `z ∈ᵗ sett X ix`{.Agda} is the sheaf existential `∥ fiber ix z ∥♯[ ℓ ]`{.Agda} over the fibre of `ix`{.Agda} over `z`{.Agda}. A point of this fibre is an index together with a path from its image to `z`{.Agda}.
<!--zh-->
按成员关系的定义，`z ∈ᵗ sett X ix`{.Agda} 是 `ix`{.Agda} 在 `z`{.Agda} 上的纤维上的层化存在量化 `∥ fiber ix z ∥♯[ ℓ ]`{.Agda}。这个纤维中的一点是一个索引，连同从它的像到 `z`{.Agda} 的一条路径。
<!--ja-->
帰属関係の定義により、`z ∈ᵗ sett X ix`{.Agda} は、`z`{.Agda} 上の `ix`{.Agda} のファイバーの層化存在量化 `∥ fiber ix z ∥♯[ ℓ ]`{.Agda} である。このファイバーの点は、添字と、その像から `z`{.Agda} へのパスとの組である。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( fiber )
```

<!--en-->
**Lemma** (`sett-in`{.Agda}) For an index `x`{.Agda} and a path `p : ix x ≡ z`{.Agda}, the set `z`{.Agda} belongs to `sett X ix`{.Agda}: the pair `x , p`{.Agda} is a point of the fibre, and `∣_∣♯`{.Agda} makes it a witness of the sheaf existential.
<!--zh-->
**引理** (`sett-in`{.Agda}) 给定索引 `x`{.Agda} 与路径 `p : ix x ≡ z`{.Agda}，集合 `z`{.Agda} 属于 `sett X ix`{.Agda}：序对 `x , p`{.Agda} 是纤维中的一点，`∣_∣♯`{.Agda} 把它变成层化存在量化的见证。
<!--ja-->
**補題** (`sett-in`{.Agda}) 添字 `x`{.Agda} とパス `p : ix x ≡ z`{.Agda} に対し、集合 `z`{.Agda} は `sett X ix`{.Agda} に属する。対 `x , p`{.Agda} はファイバーの点であり、`∣_∣♯`{.Agda} がそれを層化存在量化の証人にする。
<!--/-->

```agda
sett-in : {X : Type ℓ} {ix : X → V♯} {z : V♯} (x : X) → ix x ≡ z → z ∈ᵗ sett X ix
sett-in x p = ∣ x , p ∣♯
```

<!--en-->
**Lemma** (`sett-out`{.Agda}) Let `Q`{.Agda} be a null proposition. To derive `Q`{.Agda} from `z ∈ᵗ sett X ix`{.Agda}, it suffices to derive it from every index `x`{.Agda} with a path `ix x ≡ z`{.Agda}. The eliminator `rec♯`{.Agda} applies to the function that reads the index and the path off a point of the fibre. The target must be null, because `rec♯`{.Agda} eliminates the sheaf existential only into null propositions, as in the [factorization through the sheaf existential](Base.DoubleNegationSheaf.html#fig-sheaf-rec).
<!--zh-->
**引理** (`sett-out`{.Agda}) 设 `Q`{.Agda} 是零化命题。要从 `z ∈ᵗ sett X ix`{.Agda} 推出 `Q`{.Agda}，只需对每个带有路径 `ix x ≡ z`{.Agda} 的索引 `x`{.Agda} 推出它。消去子 `rec♯`{.Agda} 作用于一个函数，该函数从纤维的一点读出索引与路径。目标必须是零化命题，因为 `rec♯`{.Agda} 只把层化存在量化消去到零化命题中，正如[经由层化存在量化的分解](Base.DoubleNegationSheaf.html#fig-sheaf-rec)所示。
<!--ja-->
**補題** (`sett-out`{.Agda}) `Q`{.Agda} を零化命題とする。`z ∈ᵗ sett X ix`{.Agda} から `Q`{.Agda} を導くには、パス `ix x ≡ z`{.Agda} をもつすべての添字 `x`{.Agda} から `Q`{.Agda} を導けば十分である。除去子 `rec♯`{.Agda} を、ファイバーの点から添字とパスを読み取る関数に適用する。[層化存在量化を通る分解](Base.DoubleNegationSheaf.html#fig-sheaf-rec)のとおり、`rec♯`{.Agda} は層化存在量化を零化命題へしか除去しないので、目標は零化命題でなければならない。
<!--/-->

```agda
sett-out : ∀ {ℓq} {X : Type ℓ} {ix : X → V♯} {z : V♯} (Q : hProp ℓq) → isNull ℓ Q
         → ((x : X) → ix x ≡ z → ⟨ Q ⟩) → z ∈ᵗ sett X ix → ⟨ Q ⟩
sett-out Q n f = rec♯ Q n λ u → f (u .fst) (u .snd)
```

<!--en-->
## The empty set, [singletons]{.term-intro #singleton} and pairs

The first sets have the smallest index types, with no point, one point and two points. For each we characterize membership; by `extensionality`{.Agda} the characterization determines the set.

**Construction** (`∅`{.Agda}) Define the empty set `∅`{.Agda} as the set indexed by `⊥* {ℓ}`{.Agda}, the empty type lifted to level `ℓ`{.Agda}, with the empty function as indexing map.
<!--zh-->
## 空集、[单元素集]{.term-intro #singleton}与配对

最先的几个集合用最小的索引类型，它们分别没有点、有一个点和有两个点。对每个集合，我们刻画它的成员关系；由 `extensionality`{.Agda}，这一刻画确定该集合。

**构造** (`∅`{.Agda}) 把空集 `∅`{.Agda} 定义为以 `⊥* {ℓ}`{.Agda} 为索引的集合，这是空类型提升到等级 `ℓ`{.Agda} 所得的类型；索引映射是空函数。
<!--ja-->
## 空集合、[一元集合]{.term-intro #singleton}、対

最初の集合は最も小さな添字型をもつ。点を一つももたない型、一点の型、二点の型である。それぞれについて帰属関係を特徴づける。`extensionality`{.Agda} により、この特徴づけが集合を決定する。

**構成** (`∅`{.Agda}) 空集合 `∅`{.Agda} を、空型をレベル `ℓ`{.Agda} へ持ち上げた `⊥* {ℓ}`{.Agda} で添字づけられた集合として定める。添字写像は空関数である。
<!--/-->

```agda
∅ : V♯
∅ = sett (⊥* {ℓ}) (λ ())
```

<!--en-->
**Lemma** (`∅-empty`{.Agda}) Nothing belongs to `∅`{.Agda}. A proof of `z ∈ᵗ ∅`{.Agda} is a sheaf existential of a point of a fibre whose index lies in `⊥* {ℓ}`{.Agda}. The function `⊥*-rec`{.Agda} refutes every such point, and `absurd♯`{.Agda} turns these refutations into a refutation of the sheaf existential.
<!--zh-->
**引理** (`∅-empty`{.Agda}) 没有任何集合属于 `∅`{.Agda}。`z ∈ᵗ ∅`{.Agda} 的证明是纤维中一点的层化存在量化，而该点的索引位于 `⊥* {ℓ}`{.Agda}。函数 `⊥*-rec`{.Agda} 反驳每个这样的点，`absurd♯`{.Agda} 再把这些反驳变成对层化存在量化的反驳。
<!--ja-->
**補題** (`∅-empty`{.Agda}) `∅`{.Agda} にはどの集合も属さない。`z ∈ᵗ ∅`{.Agda} の証明は、添字が `⊥* {ℓ}`{.Agda} にあるファイバーの点の層化存在量化である。関数 `⊥*-rec`{.Agda} がそのような点をすべて反駁し、`absurd♯`{.Agda} がそれらの反駁を層化存在量化の反駁に変える。
<!--/-->

```agda
∅-empty : (z : V♯) → z ∈ᵗ ∅ → ⊥₀
∅-empty z = absurd♯ λ u → ⊥*-rec (u .fst)
```

<!--en-->
**Construction** (`⁅_⁆s`{.Agda}) For a set `a`{.Agda}, define the singleton `⁅ a ⁆s`{.Agda} as the set indexed by the one-point type `⊤* {ℓ}`{.Agda}, whose only index is sent to `a`{.Agda}.
<!--zh-->
**构造** (`⁅_⁆s`{.Agda}) 给定集合 `a`{.Agda}，把单元素集 `⁅ a ⁆s`{.Agda} 定义为以单点类型 `⊤* {ℓ}`{.Agda} 为索引的集合，其唯一的索引被送到 `a`{.Agda}。
<!--ja-->
**構成** (`⁅_⁆s`{.Agda}) 集合 `a`{.Agda} に対し、一元集合 `⁅ a ⁆s`{.Agda} を、一点型 `⊤* {ℓ}`{.Agda} で添字づけられ、唯一の添字が `a`{.Agda} に送られる集合として定める。
<!--/-->

```agda
⁅_⁆s : V♯ → V♯
⁅ a ⁆s = sett (⊤* {ℓ}) (λ _ → a)
```

<!--en-->
**Lemma** (`singl→`{.Agda}) Every member `z`{.Agda} of `⁅ a ⁆s`{.Agda} equals `a`{.Agda}. The goal `z ≡ a`{.Agda} is the proposition `Path♯ z a`{.Agda}, which is null by `nullPath`{.Agda}, so `sett-out`{.Agda} applies. The only index is sent to `a`{.Agda}, so the path of the fibre has the form `p : a ≡ z`{.Agda}, and `sym p`{.Agda} is the goal.
<!--zh-->
**引理** (`singl→`{.Agda}) `⁅ a ⁆s`{.Agda} 的每个元素 `z`{.Agda} 都等于 `a`{.Agda}。目标 `z ≡ a`{.Agda} 是命题 `Path♯ z a`{.Agda}，由 `nullPath`{.Agda} 它是零化命题，所以 `sett-out`{.Agda} 适用。唯一的索引被送到 `a`{.Agda}，所以纤维中的路径形如 `p : a ≡ z`{.Agda}，而 `sym p`{.Agda} 正是目标。
<!--ja-->
**補題** (`singl→`{.Agda}) `⁅ a ⁆s`{.Agda} のどの要素 `z`{.Agda} も `a`{.Agda} に等しい。ゴール `z ≡ a`{.Agda} は命題 `Path♯ z a`{.Agda} であり、`nullPath`{.Agda} により零化命題なので、`sett-out`{.Agda} が使える。唯一の添字は `a`{.Agda} に送られるので、ファイバーのパスは `p : a ≡ z`{.Agda} の形であり、`sym p`{.Agda} がゴールである。
<!--/-->

```agda
singl→ : {a z : V♯} → z ∈ᵗ ⁅ a ⁆s → z ≡ a
singl→ {a} {z} = sett-out (Path♯ z a) (nullPath z a) λ _ p → sym p
```

<!--en-->
**Lemma** (`singl←`{.Agda}) Conversely, a path `z ≡ a`{.Agda} gives `z ∈ᵗ ⁅ a ⁆s`{.Agda}: the index `tt*`{.Agda} is sent to `a`{.Agda}, so `sett-in`{.Agda} applies to the reversed path.
<!--zh-->
**引理** (`singl←`{.Agda}) 反过来，路径 `z ≡ a`{.Agda} 给出 `z ∈ᵗ ⁅ a ⁆s`{.Agda}：索引 `tt*`{.Agda} 被送到 `a`{.Agda}，所以 `sett-in`{.Agda} 可作用于反转后的路径。
<!--ja-->
**補題** (`singl←`{.Agda}) 逆に、パス `z ≡ a`{.Agda} は `z ∈ᵗ ⁅ a ⁆s`{.Agda} を与える。添字 `tt*`{.Agda} は `a`{.Agda} に送られるので、反転したパスに `sett-in`{.Agda} を適用すればよい。
<!--/-->

```agda
singl← : {a z : V♯} → z ≡ a → z ∈ᵗ ⁅ a ⁆s
singl← p = sett-in tt* (sym p)
```

<!--en-->
**Construction** (`⁅_,_⁆`{.Agda}) For sets `a`{.Agda} and `b`{.Agda}, define the pair `⁅ a , b ⁆`{.Agda} as the set indexed by the two-point type `⊤* {ℓ} ⊎ ⊤* {ℓ}`{.Agda}; the eliminator `⊎-rec`{.Agda} sends the left point to `a`{.Agda} and the right point to `b`{.Agda}.
<!--zh-->
**构造** (`⁅_,_⁆`{.Agda}) 给定集合 `a`{.Agda} 与 `b`{.Agda}，把配对 `⁅ a , b ⁆`{.Agda} 定义为以两点类型 `⊤* {ℓ} ⊎ ⊤* {ℓ}`{.Agda} 为索引的集合；消去子 `⊎-rec`{.Agda} 把左边的点送到 `a`{.Agda}，把右边的点送到 `b`{.Agda}。
<!--ja-->
**構成** (`⁅_,_⁆`{.Agda}) 集合 `a`{.Agda} と `b`{.Agda} に対し、対 `⁅ a , b ⁆`{.Agda} を、二点型 `⊤* {ℓ} ⊎ ⊤* {ℓ}`{.Agda} で添字づけられた集合として定める。除去子 `⊎-rec`{.Agda} が左の点を `a`{.Agda} に、右の点を `b`{.Agda} に送る。
<!--/-->

```agda
⁅_,_⁆ : V♯ → V♯ → V♯
⁅ a , b ⁆ = sett (⊤* {ℓ} ⊎ ⊤* {ℓ}) (⊎-rec (λ _ → a) (λ _ → b))
```

<!--en-->
Which of `a`{.Agda} and `b`{.Agda} does a member `z`{.Agda} of the pair equal? Membership supplies an index only under the sheaf existential, so the answer is a disjunction in the strong form: the sheaf existential `∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ]`{.Agda} of the sum of the two equalities. It does not decide which of the two holds.

**Lemma** (`pair→`{.Agda}) Every member `z`{.Agda} of `⁅ a , b ⁆`{.Agda} satisfies this disjunction.
<!--zh-->
配对的元素 `z`{.Agda} 等于 `a`{.Agda} 与 `b`{.Agda} 中的哪一个？成员关系只在层化存在量化之下提供索引，所以答案是强形式的析取，即两个等式之和的层化存在量化 `∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ]`{.Agda}。它并不判定两者中哪一个成立。

**引理** (`pair→`{.Agda}) `⁅ a , b ⁆`{.Agda} 的每个元素 `z`{.Agda} 都满足这个析取。
<!--ja-->
対の要素 `z`{.Agda} は `a`{.Agda} と `b`{.Agda} のどちらに等しいだろうか。帰属は層化存在量化のもとでしか添字を与えないので、答えは強い形の選言、すなわち二つの等式の直和の層化存在量化 `∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ]`{.Agda} である。どちらが成り立つかは、これによって判定されない。

**補題** (`pair→`{.Agda}) `⁅ a , b ⁆`{.Agda} のどの要素 `z`{.Agda} もこの選言を満たす。
<!--/-->

```agda
pair→ : {a b z : V♯} → z ∈ᵗ ⁅ a , b ⁆ → ∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ]
```

<!--en-->
**Proof** Apply `map♯`{.Agda} to a function `which`{.Agda} that turns a point of the fibre into one of the two alternatives.
<!--zh-->
**证明** 把 `map♯`{.Agda} 作用于函数 `which`{.Agda}，它把纤维中的一点变成两个选项之一。
<!--ja-->
**証明** ファイバーの点を二つの選択肢の一方に変える関数 `which`{.Agda} に `map♯`{.Agda} を適用する。
<!--/-->

```agda
pair→ {a} {b} {z} = map♯ which
  where
  which : fiber (⊎-rec (λ _ → a) (λ _ → b)) z → (z ≡ a) ⊎ (z ≡ b)
```

<!--en-->
Split on the index. The left index `inl _`{.Agda} is sent to `a`{.Agda}, so the reversed path of the fibre is the left alternative `z ≡ a`{.Agda}; the right index `inr _`{.Agda} gives the right alternative in the same way.
<!--zh-->
对索引分情形。左边的索引 `inl _`{.Agda} 被送到 `a`{.Agda}，所以把纤维的路径反转就得到左选项 `z ≡ a`{.Agda}；右边的索引 `inr _`{.Agda} 同样给出右选项。
<!--ja-->
添字について場合分けする。左の添字 `inl _`{.Agda} は `a`{.Agda} に送られるので、ファイバーのパスを反転すれば左の選択肢 `z ≡ a`{.Agda} になる。右の添字 `inr _`{.Agda} も同様に右の選択肢を与える。
<!--/-->

```agda
  which (inl _ , p) = inl (sym p)
  which (inr _ , p) = inr (sym p)
```

<!--en-->
**Lemma** (`pair←`{.Agda}) Conversely, the disjunction gives membership in `⁅ a , b ⁆`{.Agda}.
<!--zh-->
**引理** (`pair←`{.Agda}) 反过来，这个析取给出属于 `⁅ a , b ⁆`{.Agda} 的成员关系。
<!--ja-->
**補題** (`pair←`{.Agda}) 逆に、この選言は `⁅ a , b ⁆`{.Agda} への帰属を与える。
<!--/-->

```agda
pair← : {a b z : V♯} → ∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ] → z ∈ᵗ ⁅ a , b ⁆
```

<!--en-->
**Proof** Apply `map♯`{.Agda} to a function `back`{.Agda} that turns each alternative into a point of the fibre.
<!--zh-->
**证明** 把 `map♯`{.Agda} 作用于函数 `back`{.Agda}，它把每个选项变成纤维中的一点。
<!--ja-->
**証明** 各選択肢をファイバーの点に変える関数 `back`{.Agda} に `map♯`{.Agda} を適用する。
<!--/-->

```agda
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
**Lemma** (`pair-singleton`{.Agda}) For every set `a`{.Agda}, the pair `⁅ a , a ⁆`{.Agda} equals the singleton `⁅ a ⁆s`{.Agda}.
<!--zh-->
**引理** (`pair-singleton`{.Agda}) 对每个集合 `a`{.Agda}，配对 `⁅ a , a ⁆`{.Agda} 等于单元素集 `⁅ a ⁆s`{.Agda}。
<!--ja-->
**補題** (`pair-singleton`{.Agda}) どの集合 `a`{.Agda} についても、対 `⁅ a , a ⁆`{.Agda} は一元集合 `⁅ a ⁆s`{.Agda} に等しい。
<!--/-->

```agda
pair-singleton : (a : V♯) → ⁅ a , a ⁆ ≡ ⁅ a ⁆s
```

<!--en-->
**Proof** By `extensionality`{.Agda} it suffices to give the two inclusions `sub₁`{.Agda} and `sub₂`{.Agda}. For `sub₁`{.Agda}, let `h`{.Agda} prove that `z`{.Agda} belongs to the pair. By `pair→`{.Agda}, `h`{.Agda} gives the sheaf existential of `(z ≡ a) ⊎ (z ≡ a)`{.Agda}. The goal is the underlying type of the truth value `z ∈ ⁅ a ⁆s`{.Agda} of `Ω♯⁺ ℓ`{.Agda}, so `recΩ`{.Agda} eliminates the sheaf existential, and `singl←`{.Agda} handles both alternatives.
<!--zh-->
**证明** 由 `extensionality`{.Agda}，只需给出两个包含 `sub₁`{.Agda} 与 `sub₂`{.Agda}。对 `sub₁`{.Agda}，设 `h`{.Agda} 证明 `z`{.Agda} 属于配对。由 `pair→`{.Agda}，`h`{.Agda} 给出 `(z ≡ a) ⊎ (z ≡ a)`{.Agda} 的层化存在量化。目标是 `Ω♯⁺ ℓ`{.Agda} 中的真值 `z ∈ ⁅ a ⁆s`{.Agda} 的底层类型，所以 `recΩ`{.Agda} 可以消去层化存在量化，而两个选项都由 `singl←`{.Agda} 处理。
<!--ja-->
**証明** `extensionality`{.Agda} により、二つの包含 `sub₁`{.Agda} と `sub₂`{.Agda} を与えれば十分である。`sub₁`{.Agda} では、`h`{.Agda} を `z`{.Agda} が対に属する証明とする。`pair→`{.Agda} により、`h`{.Agda} は `(z ≡ a) ⊎ (z ≡ a)`{.Agda} の層化存在量化を与える。ゴールは `Ω♯⁺ ℓ`{.Agda} の真理値 `z ∈ ⁅ a ⁆s`{.Agda} の基礎型なので、`recΩ`{.Agda} が層化存在量化を除去でき、どちらの選択肢も `singl←`{.Agda} が処理する。
<!--/-->

```agda
pair-singleton a = extensionality ⁅ a , a ⁆ ⁅ a ⁆s sub₁ sub₂
  where
  sub₁ : (z : V♯) → z ∈ᵗ ⁅ a , a ⁆ → z ∈ᵗ ⁅ a ⁆s
  sub₁ z h = recΩ (z ∈ ⁅ a ⁆s) (⊎-rec singl← singl←) (pair→ h)
```

<!--en-->
For `sub₂`{.Agda}, a member of the singleton equals `a`{.Agda} by `singl→`{.Agda}, and `pair←`{.Agda} applied to the left alternative puts it in the pair.
<!--zh-->
对 `sub₂`{.Agda}，由 `singl→`{.Agda}，单元素集的元素等于 `a`{.Agda}，再把 `pair←`{.Agda} 作用于左选项，它便属于配对。
<!--ja-->
`sub₂`{.Agda} では、`singl→`{.Agda} により一元集合の要素は `a`{.Agda} に等しく、左の選択肢に `pair←`{.Agda} を適用すればそれは対に属する。
<!--/-->

```agda
  sub₂ : (z : V♯) → z ∈ᵗ ⁅ a ⁆s → z ∈ᵗ ⁅ a , a ⁆
  sub₂ z h = pair← ∣ inl (singl→ h) ∣♯
```

<!--en-->
## Unions

The union of a family `f`{.Agda} collects the members of its values. To index them we need an index type for the members of each `f x`{.Agda}, and the canonical presentation supplies one: `⟪ f x ⟫`{.Agda} is a type at level `ℓ`{.Agda}, and `⟪ f x ⟫↪`{.Agda} sends each of its indices to a member of `f x`{.Agda}. This is the first use of `Ω♯r`{.Agda} in the chapter, since the presentations rest on it.

**Construction** (`⋃ᶠ`{.Agda}) For a type `X`{.Agda} at level `ℓ`{.Agda} and a family `f : X → V♯`{.Agda}, define the union `⋃ᶠ X f`{.Agda} as the set indexed by the type `Σ[ x ∶ X ] ⟪ f x ⟫`{.Agda} of pairs of an index `x`{.Agda} and an index `m`{.Agda} of `⟪ f x ⟫`{.Agda}; the pair `x , m`{.Agda} is sent to the member `⟪ f x ⟫↪ m`{.Agda}.
<!--zh-->
## 并集

族 `f`{.Agda} 的并集收集它各个值的元素。要为这些元素编号，需要为每个 `f x`{.Agda} 的元素准备一个索引类型，典范呈现正好提供它：`⟪ f x ⟫`{.Agda} 是等级 `ℓ`{.Agda} 上的类型，`⟪ f x ⟫↪`{.Agda} 把它的每个索引送到 `f x`{.Agda} 的一个元素。由于呈现依赖 `Ω♯r`{.Agda}，这是本章第一次用到它。

**构造** (`⋃ᶠ`{.Agda}) 给定等级 `ℓ`{.Agda} 的类型 `X`{.Agda} 与族 `f : X → V♯`{.Agda}，把并集 `⋃ᶠ X f`{.Agda} 定义为以类型 `Σ[ x ∶ X ] ⟪ f x ⟫`{.Agda} 为索引的集合，这个类型由索引 `x`{.Agda} 与 `⟪ f x ⟫`{.Agda} 的索引 `m`{.Agda} 构成的序对组成；序对 `x , m`{.Agda} 被送到元素 `⟪ f x ⟫↪ m`{.Agda}。
<!--ja-->
## 和集合

族 `f`{.Agda} の和集合は、その各値の要素を集める。それらを添字づけるには各 `f x`{.Agda} の要素の添字型が必要であり、正準な提示がそれを与える。`⟪ f x ⟫`{.Agda} はレベル `ℓ`{.Agda} の型であり、`⟪ f x ⟫↪`{.Agda} はその各添字を `f x`{.Agda} の要素に送る。提示は `Ω♯r`{.Agda} に基づくので、本章で `Ω♯r`{.Agda} を使うのはここが最初である。

**構成** (`⋃ᶠ`{.Agda}) レベル `ℓ`{.Agda} の型 `X`{.Agda} と族 `f : X → V♯`{.Agda} に対し、和集合 `⋃ᶠ X f`{.Agda} を、添字 `x`{.Agda} と `⟪ f x ⟫`{.Agda} の添字 `m`{.Agda} との対の型 `Σ[ x ∶ X ] ⟪ f x ⟫`{.Agda} で添字づけられた集合として定める。対 `x , m`{.Agda} は要素 `⟪ f x ⟫↪ m`{.Agda} に送られる。
<!--/-->

```agda
⋃ᶠ : (X : Type ℓ) → (X → V♯) → V♯
⋃ᶠ X f = sett (Σ[ x ∶ X ] ⟪ f x ⟫) (λ t → ⟪ f (t .fst) ⟫↪ (t .snd))
```

<!--en-->
**Lemma** (`⋃ᶠ→`{.Agda}) Every member `z`{.Agda} of `⋃ᶠ X f`{.Agda} belongs to some `f x`{.Agda}, in the sense of the sheaf existential. Under `map♯`{.Agda}, a point of the fibre consists of an index `x`{.Agda}, an index `m`{.Agda} of `⟪ f x ⟫`{.Agda} and a path from `⟪ f x ⟫↪ m`{.Agda} to `z`{.Agda}. By `member`{.Agda}, `⟪ f x ⟫↪ m`{.Agda} belongs to `f x`{.Agda}, and transporting this proof along the path gives `z ∈ᵗ f x`{.Agda}.
<!--zh-->
**引理** (`⋃ᶠ→`{.Agda}) `⋃ᶠ X f`{.Agda} 的每个元素 `z`{.Agda} 在层化存在量化的意义下属于某个 `f x`{.Agda}。在 `map♯`{.Agda} 之下，纤维中的一点由索引 `x`{.Agda}、`⟪ f x ⟫`{.Agda} 的索引 `m`{.Agda} 以及从 `⟪ f x ⟫↪ m`{.Agda} 到 `z`{.Agda} 的路径组成。由 `member`{.Agda}，`⟪ f x ⟫↪ m`{.Agda} 属于 `f x`{.Agda}，把这个证明沿路径传输就得到 `z ∈ᵗ f x`{.Agda}。
<!--ja-->
**補題** (`⋃ᶠ→`{.Agda}) `⋃ᶠ X f`{.Agda} のどの要素 `z`{.Agda} も、層化存在量化の意味で、ある `f x`{.Agda} に属する。`map♯`{.Agda} のもとで、ファイバーの点は、添字 `x`{.Agda}、`⟪ f x ⟫`{.Agda} の添字 `m`{.Agda}、`⟪ f x ⟫↪ m`{.Agda} から `z`{.Agda} へのパスからなる。`member`{.Agda} により `⟪ f x ⟫↪ m`{.Agda} は `f x`{.Agda} に属し、この証明をパスに沿って輸送すれば `z ∈ᵗ f x`{.Agda} が得られる。
<!--/-->

```agda
⋃ᶠ→ : {X : Type ℓ} {f : X → V♯} {z : V♯} → z ∈ᵗ ⋃ᶠ X f → ∥ Σ[ x ∶ X ] z ∈ᵗ f x ∥♯[ ℓ ]
⋃ᶠ→ {f = f} = map♯ λ u →
  u .fst .fst , subst (_∈ᵗ f (u .fst .fst)) (u .snd) (member (f (u .fst .fst)) (u .fst .snd))
```

<!--en-->
**Lemma** (`⋃ᶠ←`{.Agda}) Conversely, if `z`{.Agda} belongs to some `f x`{.Agda}, then `z`{.Agda} belongs to the union. Under `map♯`{.Agda}, let `x`{.Agda} and `r : z ∈ᵗ f x`{.Agda} be given. The lemma `∈-asFiber`{.Agda} turns `r`{.Agda} into an index `m`{.Agda} of `⟪ f x ⟫`{.Agda} with a path from `⟪ f x ⟫↪ m`{.Agda} to `z`{.Agda}, so `x , m`{.Agda} with this path is a point of the fibre.
<!--zh-->
**引理** (`⋃ᶠ←`{.Agda}) 反过来，若 `z`{.Agda} 属于某个 `f x`{.Agda}，则 `z`{.Agda} 属于并集。在 `map♯`{.Agda} 之下，设给定 `x`{.Agda} 与 `r : z ∈ᵗ f x`{.Agda}。引理 `∈-asFiber`{.Agda} 把 `r`{.Agda} 变成 `⟪ f x ⟫`{.Agda} 的索引 `m`{.Agda}，以及从 `⟪ f x ⟫↪ m`{.Agda} 到 `z`{.Agda} 的路径，于是 `x , m`{.Agda} 连同这条路径是纤维中的一点。
<!--ja-->
**補題** (`⋃ᶠ←`{.Agda}) 逆に、`z`{.Agda} がある `f x`{.Agda} に属するなら、`z`{.Agda} は和集合に属する。`map♯`{.Agda} のもとで、`x`{.Agda} と `r : z ∈ᵗ f x`{.Agda} が与えられたとする。補題 `∈-asFiber`{.Agda} は `r`{.Agda} を、`⟪ f x ⟫`{.Agda} の添字 `m`{.Agda} と、`⟪ f x ⟫↪ m`{.Agda} から `z`{.Agda} へのパスに変える。したがって `x , m`{.Agda} とこのパスがファイバーの点になる。
<!--/-->

```agda
⋃ᶠ← : {X : Type ℓ} {f : X → V♯} {z : V♯} → ∥ Σ[ x ∶ X ] z ∈ᵗ f x ∥♯[ ℓ ] → z ∈ᵗ ⋃ᶠ X f
⋃ᶠ← = map♯ λ u → (u .fst , ∈-asFiber (u .snd) .fst) , ∈-asFiber (u .snd) .snd
```

<!--en-->
**Construction** (`⋃_`{.Agda}) For a set `v`{.Agda}, define `⋃ v`{.Agda} as the union of the family of its members: the family `⟪ v ⟫↪`{.Agda}, indexed by `⟪ v ⟫`{.Agda}.
<!--zh-->
**构造** (`⋃_`{.Agda}) 给定集合 `v`{.Agda}，把 `⋃ v`{.Agda} 定义为它的元素所成之族的并集：这个族是以 `⟪ v ⟫`{.Agda} 为索引的 `⟪ v ⟫↪`{.Agda}。
<!--ja-->
**構成** (`⋃_`{.Agda}) 集合 `v`{.Agda} に対し、`⋃ v`{.Agda} をその要素の族の和集合として定める。この族は `⟪ v ⟫`{.Agda} で添字づけられた `⟪ v ⟫↪`{.Agda} である。
<!--/-->

```agda
infix 30 ⋃_
⋃_ : V♯ → V♯
⋃ v = ⋃ᶠ ⟪ v ⟫ ⟪ v ⟫↪
```

<!--en-->
**Lemma** (`⋃→`{.Agda}) Every member `z`{.Agda} of `⋃ v`{.Agda} belongs to some member `y`{.Agda} of `v`{.Agda}, in the sense of the sheaf existential. By `⋃ᶠ→`{.Agda}, `z`{.Agda} belongs to `⟪ v ⟫↪ m`{.Agda} for some index `m`{.Agda}; this set is the required `y`{.Agda}, and it belongs to `v`{.Agda} by `member`{.Agda}.
<!--zh-->
**引理** (`⋃→`{.Agda}) `⋃ v`{.Agda} 的每个元素 `z`{.Agda} 在层化存在量化的意义下属于 `v`{.Agda} 的某个元素 `y`{.Agda}。由 `⋃ᶠ→`{.Agda}，有索引 `m`{.Agda} 使 `z`{.Agda} 属于 `⟪ v ⟫↪ m`{.Agda}；这个集合就是所需的 `y`{.Agda}，由 `member`{.Agda} 它属于 `v`{.Agda}。
<!--ja-->
**補題** (`⋃→`{.Agda}) `⋃ v`{.Agda} のどの要素 `z`{.Agda} も、層化存在量化の意味で、`v`{.Agda} のある要素 `y`{.Agda} に属する。`⋃ᶠ→`{.Agda} により、ある添字 `m`{.Agda} について `z`{.Agda} は `⟪ v ⟫↪ m`{.Agda} に属する。この集合が求める `y`{.Agda} であり、`member`{.Agda} により `v`{.Agda} に属する。
<!--/-->

```agda
⋃→ : {v z : V♯} → z ∈ᵗ ⋃ v → ∥ Σ[ y ∶ V♯ ] (y ∈ᵗ v) × (z ∈ᵗ y) ∥♯[ ℓ ]
⋃→ {v} r = map♯ (λ u → ⟪ v ⟫↪ (u .fst) , member v (u .fst) , u .snd) (⋃ᶠ→ r)
```

<!--en-->
**Lemma** (`⋃←`{.Agda}) Conversely, if `z`{.Agda} belongs to some member `y`{.Agda} of `v`{.Agda}, then `z`{.Agda} belongs to `⋃ v`{.Agda}.
<!--zh-->
**引理** (`⋃←`{.Agda}) 反过来，若 `z`{.Agda} 属于 `v`{.Agda} 的某个元素 `y`{.Agda}，则 `z`{.Agda} 属于 `⋃ v`{.Agda}。
<!--ja-->
**補題** (`⋃←`{.Agda}) 逆に、`z`{.Agda} が `v`{.Agda} のある要素 `y`{.Agda} に属するなら、`z`{.Agda} は `⋃ v`{.Agda} に属する。
<!--/-->

```agda
⋃← : {v z : V♯} → ∥ Σ[ y ∶ V♯ ] (y ∈ᵗ v) × (z ∈ᵗ y) ∥♯[ ℓ ] → z ∈ᵗ ⋃ v
```

<!--en-->
**Proof** By `⋃ᶠ←`{.Agda} it suffices to find, under the sheaf existential, an index `m`{.Agda} of `⟪ v ⟫`{.Agda} with `z ∈ᵗ ⟪ v ⟫↪ m`{.Agda}. The function `pick`{.Agda} finds it from `y`{.Agda} and the two memberships, and `map♯`{.Agda} applies it under the sheaf existential.
<!--zh-->
**证明** 由 `⋃ᶠ←`{.Agda}，只需在层化存在量化之下找到 `⟪ v ⟫`{.Agda} 的索引 `m`{.Agda}，使 `z ∈ᵗ ⟪ v ⟫↪ m`{.Agda}。函数 `pick`{.Agda} 从 `y`{.Agda} 与两个成员关系证明中找出它，`map♯`{.Agda} 在层化存在量化之下作用它。
<!--ja-->
**証明** `⋃ᶠ←`{.Agda} により、層化存在量化のもとで `z ∈ᵗ ⟪ v ⟫↪ m`{.Agda} となる `⟪ v ⟫`{.Agda} の添字 `m`{.Agda} を見つければ十分である。関数 `pick`{.Agda} が `y`{.Agda} と二つの帰属の証明からそれを見つけ、`map♯`{.Agda} がそれを層化存在量化のもとで適用する。
<!--/-->

```agda
⋃← {v} {z} t = ⋃ᶠ← (map♯ pick t)
  where
  pick : Σ[ y ∶ V♯ ] (y ∈ᵗ v) × (z ∈ᵗ y) → Σ[ m ∶ ⟪ v ⟫ ] z ∈ᵗ ⟪ v ⟫↪ m
```

<!--en-->
Applied to the proof of `y ∈ᵗ v`{.Agda}, `∈-asFiber`{.Agda} gives the index `m`{.Agda} and a path from `⟪ v ⟫↪ m`{.Agda} to `y`{.Agda}. Transporting the proof of `z ∈ᵗ y`{.Agda} along the reversed path gives `z ∈ᵗ ⟪ v ⟫↪ m`{.Agda}.
<!--zh-->
把 `∈-asFiber`{.Agda} 作用于 `y ∈ᵗ v`{.Agda} 的证明，得到索引 `m`{.Agda} 以及从 `⟪ v ⟫↪ m`{.Agda} 到 `y`{.Agda} 的路径。把 `z ∈ᵗ y`{.Agda} 的证明沿反转的路径传输，就得到 `z ∈ᵗ ⟪ v ⟫↪ m`{.Agda}。
<!--ja-->
`y ∈ᵗ v`{.Agda} の証明に `∈-asFiber`{.Agda} を適用すると、添字 `m`{.Agda} と、`⟪ v ⟫↪ m`{.Agda} から `y`{.Agda} へのパスが得られる。`z ∈ᵗ y`{.Agda} の証明を反転したパスに沿って輸送すれば、`z ∈ᵗ ⟪ v ⟫↪ m`{.Agda} が得られる。
<!--/-->

```agda
  pick u = ∈-asFiber (u .snd .fst) .fst
         , subst (z ∈ᵗ_) (sym (∈-asFiber (u .snd .fst) .snd)) (u .snd .snd)
```

<!--en-->
## Successors and the natural numbers

The successor of `x`{.Agda} adds `x`{.Agda} itself to the members of `x`{.Agda}. Its index type is the sum of the presentation `⟪ x ⟫`{.Agda}, which indexes the old members, and one new point for `x`{.Agda}.

**Construction** (`sucV`{.Agda}) For a set `x`{.Agda}, define the successor `sucV x`{.Agda} as the set indexed by `⟪ x ⟫ ⊎ ⊤* {ℓ}`{.Agda}; the left summand is sent into the hierarchy by `⟪ x ⟫↪`{.Agda}, and the new point is sent to `x`{.Agda}.
<!--zh-->
## 后继与自然数

`x`{.Agda} 的后继把 `x`{.Agda} 自身添加到 `x`{.Agda} 的元素之中。它的索引类型是呈现 `⟪ x ⟫`{.Agda} 与一个新点之和：呈现为原有的元素编号，新点对应 `x`{.Agda}。

**构造** (`sucV`{.Agda}) 给定集合 `x`{.Agda}，把后继 `sucV x`{.Agda} 定义为以 `⟪ x ⟫ ⊎ ⊤* {ℓ}`{.Agda} 为索引的集合：左加项由 `⟪ x ⟫↪`{.Agda} 送入累积层级，新点被送到 `x`{.Agda}。
<!--ja-->
## 後者と自然数

`x`{.Agda} の後者は、`x`{.Agda} 自身を `x`{.Agda} の要素に加える。その添字型は、提示 `⟪ x ⟫`{.Agda} と新しい一点との直和である。提示 `⟪ x ⟫`{.Agda} は元からの要素を添字づけ、新しい点は `x`{.Agda} に対応する。

**構成** (`sucV`{.Agda}) 集合 `x`{.Agda} に対し、後者 `sucV x`{.Agda} を `⟪ x ⟫ ⊎ ⊤* {ℓ}`{.Agda} で添字づけられた集合として定める。左の成分は `⟪ x ⟫↪`{.Agda} で階層へ送られ、新しい点は `x`{.Agda} に送られる。
<!--/-->

```agda
sucV : V♯ → V♯
sucV x = sett (⟪ x ⟫ ⊎ ⊤* {ℓ}) (⊎-rec ⟪ x ⟫↪ (λ _ → x))
```

<!--en-->
**Lemma** (`∈sucV→`{.Agda}) Every member `z`{.Agda} of `sucV x`{.Agda} belongs to `x`{.Agda} or equals `x`{.Agda}, in the strong form: the sheaf existential of the sum `(z ∈ᵗ x) ⊎ (z ≡ x)`{.Agda} holds.
<!--zh-->
**引理** (`∈sucV→`{.Agda}) `sucV x`{.Agda} 的每个元素 `z`{.Agda} 属于 `x`{.Agda} 或等于 `x`{.Agda}，这取强形式，即和 `(z ∈ᵗ x) ⊎ (z ≡ x)`{.Agda} 的层化存在量化成立。
<!--ja-->
**補題** (`∈sucV→`{.Agda}) `sucV x`{.Agda} のどの要素 `z`{.Agda} も、強い形で、`x`{.Agda} に属するか `x`{.Agda} に等しい。すなわち直和 `(z ∈ᵗ x) ⊎ (z ≡ x)`{.Agda} の層化存在量化が成り立つ。
<!--/-->

```agda
∈sucV→ : {x z : V♯} → z ∈ᵗ sucV x → ∥ (z ∈ᵗ x) ⊎ (z ≡ x) ∥♯[ ℓ ]
```

<!--en-->
**Proof** Apply `map♯`{.Agda} to a function `which`{.Agda} that sorts a point of the fibre by its index.
<!--zh-->
**证明** 把 `map♯`{.Agda} 作用于函数 `which`{.Agda}，它按索引对纤维中的点分类。
<!--ja-->
**証明** ファイバーの点を添字によって振り分ける関数 `which`{.Agda} に `map♯`{.Agda} を適用する。
<!--/-->

```agda
∈sucV→ {x} {z} = map♯ which
  where
  which : fiber (⊎-rec ⟪ x ⟫↪ (λ _ → x)) z → (z ∈ᵗ x) ⊎ (z ≡ x)
```

<!--en-->
An old index `inl m`{.Agda} gives the left alternative: `member x m`{.Agda} proves that `⟪ x ⟫↪ m`{.Agda} belongs to `x`{.Agda}, and it is transported along the path of the fibre to `z`{.Agda}. The new index `inr _`{.Agda} is sent to `x`{.Agda}, so the reversed path is the right alternative.
<!--zh-->
原有的索引 `inl m`{.Agda} 给出左选项：`member x m`{.Agda} 证明 `⟪ x ⟫↪ m`{.Agda} 属于 `x`{.Agda}，再沿纤维的路径传输到 `z`{.Agda}。新索引 `inr _`{.Agda} 被送到 `x`{.Agda}，所以反转后的路径就是右选项。
<!--ja-->
元からの添字 `inl m`{.Agda} は左の選択肢を与える。`member x m`{.Agda} は `⟪ x ⟫↪ m`{.Agda} が `x`{.Agda} に属することを示し、それをファイバーのパスに沿って `z`{.Agda} へ輸送する。新しい添字 `inr _`{.Agda} は `x`{.Agda} に送られるので、反転したパスが右の選択肢である。
<!--/-->

```agda
  which (inl m , p) = inl (subst (_∈ᵗ x) p (member x m))
  which (inr _ , p) = inr (sym p)
```

<!--en-->
**Lemma** (`∈sucV←`{.Agda}) Conversely, each alternative gives membership in `sucV x`{.Agda}.
<!--zh-->
**引理** (`∈sucV←`{.Agda}) 反过来，每个选项都给出属于 `sucV x`{.Agda} 的成员关系。
<!--ja-->
**補題** (`∈sucV←`{.Agda}) 逆に、どちらの選択肢も `sucV x`{.Agda} への帰属を与える。
<!--/-->

```agda
∈sucV← : {x z : V♯} → ∥ (z ∈ᵗ x) ⊎ (z ≡ x) ∥♯[ ℓ ] → z ∈ᵗ sucV x
```

<!--en-->
**Proof** Apply `map♯`{.Agda} to a function `back`{.Agda} that chooses an index for each alternative.
<!--zh-->
**证明** 把 `map♯`{.Agda} 作用于函数 `back`{.Agda}，它为每个选项选取索引。
<!--ja-->
**証明** 各選択肢に添字を選ぶ関数 `back`{.Agda} に `map♯`{.Agda} を適用する。
<!--/-->

```agda
∈sucV← {x} {z} = map♯ back
  where
  back : (z ∈ᵗ x) ⊎ (z ≡ x) → fiber (⊎-rec ⟪ x ⟫↪ (λ _ → x)) z
```

<!--en-->
A proof `r : z ∈ᵗ x`{.Agda} gives an old index with its path, by `∈-asFiber`{.Agda}. An equality `z ≡ x`{.Agda} uses the new index `inr tt*`{.Agda} with the reversed path.
<!--zh-->
证明 `r : z ∈ᵗ x`{.Agda} 由 `∈-asFiber`{.Agda} 给出一个原有的索引及其路径。等式 `z ≡ x`{.Agda} 则使用新索引 `inr tt*`{.Agda} 与反转后的路径。
<!--ja-->
証明 `r : z ∈ᵗ x`{.Agda} からは、`∈-asFiber`{.Agda} によって元からの添字とそのパスが得られる。等式 `z ≡ x`{.Agda} には新しい添字 `inr tt*`{.Agda} と反転したパスを使う。
<!--/-->

```agda
  back (inl r) = inl (∈-asFiber r .fst) , ∈-asFiber r .snd
  back (inr p) = inr tt* , sym p
```

<!--en-->
**Lemma** (`∈sucV-inl`{.Agda}) Every member of `x`{.Agda} belongs to `sucV x`{.Agda}: this is `∈sucV←`{.Agda} at the left alternative.
<!--zh-->
**引理** (`∈sucV-inl`{.Agda}) `x`{.Agda} 的每个元素都属于 `sucV x`{.Agda}：这是 `∈sucV←`{.Agda} 在左选项上的情形。
<!--ja-->
**補題** (`∈sucV-inl`{.Agda}) `x`{.Agda} のどの要素も `sucV x`{.Agda} に属する。これは左の選択肢での `∈sucV←`{.Agda} である。
<!--/-->

```agda
∈sucV-inl : {x z : V♯} → z ∈ᵗ x → z ∈ᵗ sucV x
∈sucV-inl r = ∈sucV← ∣ inl r ∣♯
```

<!--en-->
**Lemma** (`self∈sucV`{.Agda}) Every set `x`{.Agda} belongs to `sucV x`{.Agda}: `sett-in`{.Agda} applies at the new index with the path `refl`{.Agda}.
<!--zh-->
**引理** (`self∈sucV`{.Agda}) 每个集合 `x`{.Agda} 都属于 `sucV x`{.Agda}：在新索引处取路径 `refl`{.Agda}，用 `sett-in`{.Agda} 即得。
<!--ja-->
**補題** (`self∈sucV`{.Agda}) どの集合 `x`{.Agda} も `sucV x`{.Agda} に属する。新しい添字でパス `refl`{.Agda} をとり、`sett-in`{.Agda} を適用すればよい。
<!--/-->

```agda
self∈sucV : (x : V♯) → x ∈ᵗ sucV x
self∈sucV x = sett-in (inr tt*) refl
```

<!--en-->
**Construction** (`#_`{.Agda}) For a natural number `n`{.Agda}, define the [numeral]{.term-ref #numeral} `# n`{.Agda} by recursion on `n`{.Agda}: `# 0`{.Agda} is `∅`{.Agda}, and `# (suc n)`{.Agda} is `sucV (# n)`{.Agda}.
<!--zh-->
**构造** (`#_`{.Agda}) 给定自然数 `n`{.Agda}，按 `n`{.Agda} 的递归定义[数码]{.term-ref #numeral} `# n`{.Agda}：`# 0`{.Agda} 是 `∅`{.Agda}，`# (suc n)`{.Agda} 是 `sucV (# n)`{.Agda}。
<!--ja-->
**構成** (`#_`{.Agda}) 自然数 `n`{.Agda} に対し、[数項]{.term-ref #numeral} `# n`{.Agda} を `n`{.Agda} についての再帰で定める。`# 0`{.Agda} は `∅`{.Agda} であり、`# (suc n)`{.Agda} は `sucV (# n)`{.Agda} である。
<!--/-->

```agda
infix 30 #_
#_ : ℕ → V♯
# zero = ∅
# suc n = sucV (# n)
```

<!--en-->
**Construction** (`ω`{.Agda}) Define `ω`{.Agda} as the set indexed by `ℕ`{.Agda} lifted to level `ℓ`{.Agda}, as `sett`{.Agda} requires; each index is sent to the [numeral]{.term-ref #numeral} of the natural number it stores, which `lower`{.Agda} retrieves.
<!--zh-->
**构造** (`ω`{.Agda}) 按 `sett`{.Agda} 的要求，把 `ω`{.Agda} 定义为以提升到等级 `ℓ`{.Agda} 的 `ℕ`{.Agda} 为索引的集合；每个索引被送到它所保存的自然数的[数码]{.term-ref #numeral}，该自然数由 `lower`{.Agda} 取出。
<!--ja-->
**構成** (`ω`{.Agda}) `sett`{.Agda} の要求に従い、`ω`{.Agda} をレベル `ℓ`{.Agda} へ持ち上げた `ℕ`{.Agda} で添字づけられた集合として定める。各添字は、それが保存する自然数の[数項]{.term-ref #numeral}に送られ、その自然数は `lower`{.Agda} が取り出す。
<!--/-->

```agda
ω : V♯
ω = sett (Lift {ℓ-zero} {ℓ} ℕ) (λ n → # lower n)
```

<!--en-->
**Lemma** (`ω→`{.Agda}) Every member `z`{.Agda} of `ω`{.Agda} is a [numeral]{.term-ref #numeral}, in the sense of the sheaf existential. Under `map♯`{.Agda}, a point of the fibre gives the natural number that `lower`{.Agda} retrieves from its index, and the reversed path.
<!--zh-->
**引理** (`ω→`{.Agda}) `ω`{.Agda} 的每个元素 `z`{.Agda} 在层化存在量化的意义下是某个[数码]{.term-ref #numeral}。在 `map♯`{.Agda} 之下，纤维中的一点给出 `lower`{.Agda} 从其索引中取出的自然数，以及反转后的路径。
<!--ja-->
**補題** (`ω→`{.Agda}) `ω`{.Agda} のどの要素 `z`{.Agda} も、層化存在量化の意味で、ある[数項]{.term-ref #numeral}である。`map♯`{.Agda} のもとで、ファイバーの点は、`lower`{.Agda} がその添字から取り出す自然数と、反転したパスを与える。
<!--/-->

```agda
ω→ : {z : V♯} → z ∈ᵗ ω → ∥ Σ[ n ∶ ℕ ] z ≡ # n ∥♯[ ℓ ]
ω→ = map♯ λ u → lower (u .fst) , sym (u .snd)
```

<!--en-->
**Lemma** (`ω←`{.Agda}) Conversely, if `z ≡ # n`{.Agda} for some `n`{.Agda}, in the sense of the sheaf existential, then `z`{.Agda} belongs to `ω`{.Agda}: the index is `lift n`{.Agda}, and the path is reversed.
<!--zh-->
**引理** (`ω←`{.Agda}) 反过来，若在层化存在量化的意义下对某个 `n`{.Agda} 有 `z ≡ # n`{.Agda}，则 `z`{.Agda} 属于 `ω`{.Agda}：索引是 `lift n`{.Agda}，路径则反转。
<!--ja-->
**補題** (`ω←`{.Agda}) 逆に、層化存在量化の意味である `n`{.Agda} について `z ≡ # n`{.Agda} なら、`z`{.Agda} は `ω`{.Agda} に属する。添字は `lift n`{.Agda} であり、パスは反転する。
<!--/-->

```agda
ω← : {z : V♯} → ∥ Σ[ n ∶ ℕ ] z ≡ # n ∥♯[ ℓ ] → z ∈ᵗ ω
ω← = map♯ λ u → lift (u .fst) , sym (u .snd)
```

<!--en-->
**Lemma** (`#-in-ω`{.Agda}) Every [numeral]{.term-ref #numeral} `# n`{.Agda} belongs to `ω`{.Agda}: `sett-in`{.Agda} applies at the index `lift n`{.Agda} with the path `refl`{.Agda}.
<!--zh-->
**引理** (`#-in-ω`{.Agda}) 每个[数码]{.term-ref #numeral} `# n`{.Agda} 都属于 `ω`{.Agda}：在索引 `lift n`{.Agda} 处取路径 `refl`{.Agda}，用 `sett-in`{.Agda} 即得。
<!--ja-->
**補題** (`#-in-ω`{.Agda}) どの[数項]{.term-ref #numeral} `# n`{.Agda} も `ω`{.Agda} に属する。添字 `lift n`{.Agda} でパス `refl`{.Agda} をとり、`sett-in`{.Agda} を適用すればよい。
<!--/-->

```agda
#-in-ω : (n : ℕ) → # n ∈ᵗ ω
#-in-ω n = sett-in (lift n) refl
```

<!--en-->
## Separation

Separation selects the members of a set `v`{.Agda} that satisfy a condition `φ`{.Agda}. The selected indices of the presentation `⟪ v ⟫`{.Agda} must form a type at level `ℓ`{.Agda}, as `sett`{.Agda} requires. A condition that quantifies over the hierarchy is a family of propositions at level `ℓ-suc ℓ`{.Agda}, so the indices at which it holds form a type one level too high. The construction therefore takes, besides `φ`{.Agda} and its nullness, small copies of its values at level `ℓ`{.Agda}, and selects the indices at which the small copy holds.

Null resizing would give small copies to all such conditions, since it resizes every proposition at level `ℓ-suc ℓ`{.Agda} that is null for level `ℓ`{.Agda}, but the book does not assume it. Some conditions have small copies with no further assumption: membership by `∈-small`{.Agda}, equality by [locallySmall](V.Hierarchy.html#locallySmall){.Agda}, and, by the preceding chapter, a sheaf existential over the members of a set whose condition has small copies. Stable resizing gives small copies to every condition whose values are stable propositions. The module below fixes the set `v`{.Agda}, the condition `φ`{.Agda}, its nullness `nφ`{.Agda} and its small copies `sφ`{.Agda}.
<!--zh-->
## 分离

分离从集合 `v`{.Agda} 中选出满足条件 `φ`{.Agda} 的元素。按 `sett`{.Agda} 的要求，呈现 `⟪ v ⟫`{.Agda} 中被选中的索引必须构成等级 `ℓ`{.Agda} 上的类型。对累积层级量化的条件是等级 `ℓ-suc ℓ`{.Agda} 上的命题族，所以使它成立的索引构成的类型高了一级。因此这一构造除 `φ`{.Agda} 及其零化性之外，还接受它的值在等级 `ℓ`{.Agda} 上的小副本，并选出使小副本成立的索引。

零化命题降级为等级 `ℓ-suc ℓ`{.Agda} 上每个对等级 `ℓ`{.Agda} 零化的命题提供小副本，因而能为所有这样的条件提供小副本，但本书不假设它。有些条件无需更多假设就有小副本：成员关系的小副本由 `∈-small`{.Agda} 给出，相等的小副本由 [locallySmall](V.Hierarchy.html#locallySmall){.Agda} 给出；由上一章，若条件有小副本，以集合的元素为范围的层化存在量化也有小副本。稳定命题降级为取值于稳定命题的每个条件提供小副本。下面的模块固定集合 `v`{.Agda}、条件 `φ`{.Agda}、它的零化性 `nφ`{.Agda} 以及它的小副本 `sφ`{.Agda}。
<!--ja-->
## 分出

分出は、集合 `v`{.Agda} の要素のうち条件 `φ`{.Agda} を満たすものを選ぶ。`sett`{.Agda} の要求により、提示 `⟪ v ⟫`{.Agda} の選ばれた添字はレベル `ℓ`{.Agda} の型をなさなければならない。階層全体にわたって量化する条件はレベル `ℓ-suc ℓ`{.Agda} の命題の族なので、それが成り立つ添字の型は一つ高いレベルにある。そこでこの構成は、`φ`{.Agda} とその零化性に加えて、レベル `ℓ`{.Agda} での値の小さな複製を受け取り、小さな複製が成り立つ添字を選ぶ。

零化命題リサイズは、レベル `ℓ`{.Agda} について零化的なレベル `ℓ-suc ℓ`{.Agda} の命題すべてに小さな複製を与えるので、このような条件すべてに複製を与えるが、本書はそれを仮定しない。追加の仮定なしに小さな複製をもつ条件もある。帰属は `∈-small`{.Agda} により、等号は [locallySmall](V.Hierarchy.html#locallySmall){.Agda} により小さな複製をもつ。前章により、集合の要素にわたる層化存在量化も、その条件が小さな複製をもてば小さな複製をもつ。安定命題リサイズは、安定な命題に値をとるすべての条件に小さな複製を与える。以下のモジュールは、集合 `v`{.Agda}、条件 `φ`{.Agda}、その零化性 `nφ`{.Agda}、その小さな複製 `sφ`{.Agda} を固定する。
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
For an index `m`{.Agda} of `⟪ v ⟫`{.Agda}, the helper `small-φ m`{.Agda} is the small copy that `sφ`{.Agda} gives at the set `⟪ v ⟫↪ m`{.Agda}, a proposition at level `ℓ`{.Agda}.
<!--zh-->
对 `⟪ v ⟫`{.Agda} 的索引 `m`{.Agda}，辅助定义 `small-φ m`{.Agda} 是 `sφ`{.Agda} 在集合 `⟪ v ⟫↪ m`{.Agda} 处给出的小副本，它是等级 `ℓ`{.Agda} 上的命题。
<!--ja-->
`⟪ v ⟫`{.Agda} の添字 `m`{.Agda} に対し、補助定義 `small-φ m`{.Agda} は、`sφ`{.Agda} が集合 `⟪ v ⟫↪ m`{.Agda} で与える小さな複製であり、レベル `ℓ`{.Agda} の命題である。
<!--/-->

```agda
  private
    small-φ : ⟪ v ⟫ → hProp ℓ
    small-φ m = sφ (⟪ v ⟫↪ m) .fst
```

<!--en-->
**Construction** (`separateˢ`{.Agda}) Define the separated set `separateˢ`{.Agda} as the set indexed by the pairs of an index `m`{.Agda} of `⟪ v ⟫`{.Agda} and a proof of `small-φ m`{.Agda}; each pair is sent to `⟪ v ⟫↪ m`{.Agda}.
<!--zh-->
**构造** (`separateˢ`{.Agda}) 把分离出的集合 `separateˢ`{.Agda} 定义为以 `⟪ v ⟫`{.Agda} 的索引 `m`{.Agda} 与 `small-φ m`{.Agda} 的证明构成的序对为索引的集合；每个序对被送到 `⟪ v ⟫↪ m`{.Agda}。
<!--ja-->
**構成** (`separateˢ`{.Agda}) 分出された集合 `separateˢ`{.Agda} を、`⟪ v ⟫`{.Agda} の添字 `m`{.Agda} と `small-φ m`{.Agda} の証明との対で添字づけられた集合として定める。各対は `⟪ v ⟫↪ m`{.Agda} に送られる。
<!--/-->

```agda
  separateˢ : V♯
  separateˢ = sett (Σ[ m ∶ ⟪ v ⟫ ] ⟨ small-φ m ⟩) (λ t → ⟪ v ⟫↪ (t .fst))
```

<!--en-->
**Lemma** (`separateˢ→`{.Agda}) Every member `z`{.Agda} of the separated set belongs to `v`{.Agda} and satisfies `φ`{.Agda}.
<!--zh-->
**引理** (`separateˢ→`{.Agda}) 分离出的集合的每个元素 `z`{.Agda} 都属于 `v`{.Agda} 并满足 `φ`{.Agda}。
<!--ja-->
**補題** (`separateˢ→`{.Agda}) 分出された集合のどの要素 `z`{.Agda} も `v`{.Agda} に属し、`φ`{.Agda} を満たす。
<!--/-->

```agda
  separateˢ→ : {z : V♯} → z ∈ᵗ separateˢ → (z ∈ᵗ v) × ⟨ φ z ⟩
```

<!--en-->
**Proof** The goal is the conjunction of two null propositions, packaged below as the truth value `Goal`{.Agda}, so `sett-out`{.Agda} applies. Let an index `t`{.Agda} and a path `p`{.Agda} from its image to `z`{.Agda} be given. The first component is `member v (t .fst)`{.Agda}, transported along `p`{.Agda}. For the second, `t .snd`{.Agda} proves the small copy at `⟪ v ⟫↪ (t .fst)`{.Agda}; the inverse of the equivalence in `sφ`{.Agda} carries it back to `φ`{.Agda} at that set, and transport along `p`{.Agda} gives `φ z`{.Agda}.
<!--zh-->
**证明** 目标是两个零化命题的合取，下面把它打包成真值 `Goal`{.Agda}，所以 `sett-out`{.Agda} 适用。设给定索引 `t`{.Agda} 以及从它的像到 `z`{.Agda} 的路径 `p`{.Agda}。第一分量是沿 `p`{.Agda} 传输的 `member v (t .fst)`{.Agda}。对第二分量，`t .snd`{.Agda} 证明了 `⟪ v ⟫↪ (t .fst)`{.Agda} 处的小副本；`sφ`{.Agda} 中等价的逆映射把它带回该集合处的 `φ`{.Agda}，再沿 `p`{.Agda} 传输便得到 `φ z`{.Agda}。
<!--ja-->
**証明** ゴールは二つの零化命題の連言であり、以下でそれを真理値 `Goal`{.Agda} にまとめるので、`sett-out`{.Agda} が使える。添字 `t`{.Agda} と、その像から `z`{.Agda} へのパス `p`{.Agda} が与えられたとする。第一成分は `member v (t .fst)`{.Agda} を `p`{.Agda} に沿って輸送したものである。第二成分では、`t .snd`{.Agda} が `⟪ v ⟫↪ (t .fst)`{.Agda} での小さな複製を示す。`sφ`{.Agda} の同値の逆写像がそれをその集合での `φ`{.Agda} に戻し、`p`{.Agda} に沿って輸送すれば `φ z`{.Agda} が得られる。
<!--/-->

```agda
  separateˢ→ {z} = sett-out (Goal .fst) (Goal .snd) λ t p →
      subst (_∈ᵗ v) p (member v (t .fst))
    , subst (λ w → ⟨ φ w ⟩) p (invEq (sφ (⟪ v ⟫↪ (t .fst)) .snd) (t .snd))
    where
```

<!--en-->
The truth value `Goal`{.Agda} is the conjunction `(z ∈ v) ∧ (φ z , nφ z)`{.Agda} of `Connectives`{.Agda}, opened at the levels of `Ω♯⁺ ℓ`{.Agda}. Its underlying type is the pair type of a membership and a proof of `φ z`{.Agda}, and its nullness is what `sett-out`{.Agda} needs.
<!--zh-->
真值 `Goal`{.Agda} 是 `Connectives`{.Agda} 在 `Ω♯⁺ ℓ`{.Agda} 的等级上打开后的合取 `(z ∈ v) ∧ (φ z , nφ z)`{.Agda}。它的底层类型是成员关系证明与 `φ z`{.Agda} 的证明构成的序对类型，它的零化性正是 `sett-out`{.Agda} 所需要的。
<!--ja-->
真理値 `Goal`{.Agda} は、`Ω♯⁺ ℓ`{.Agda} のレベルで開いた `Connectives`{.Agda} の連言 `(z ∈ v) ∧ (φ z , nφ z)`{.Agda} である。その基礎型は帰属の証明と `φ z`{.Agda} の証明の対の型であり、その零化性が `sett-out`{.Agda} の必要とするものである。
<!--/-->

```agda
    open Connectives {ℓ} {ℓ-suc ℓ} using ( _∧_ )
    Goal : Ω♯⁺ ℓ
    Goal = (z ∈ v) ∧ (φ z , nφ z)
```

<!--en-->
**Lemma** (`separateˢ←`{.Agda}) Conversely, every member `z`{.Agda} of `v`{.Agda} that satisfies `φ`{.Agda} belongs to the separated set.
<!--zh-->
**引理** (`separateˢ←`{.Agda}) 反过来，`v`{.Agda} 中满足 `φ`{.Agda} 的每个元素 `z`{.Agda} 都属于分离出的集合。
<!--ja-->
**補題** (`separateˢ←`{.Agda}) 逆に、`v`{.Agda} の要素 `z`{.Agda} で `φ`{.Agda} を満たすものは、分出された集合に属する。
<!--/-->

```agda
  separateˢ← : {z : V♯} → z ∈ᵗ v → ⟨ φ z ⟩ → z ∈ᵗ separateˢ
```

<!--en-->
**Proof** Let `r : z ∈ᵗ v`{.Agda} and a proof `q`{.Agda} of `φ z`{.Agda} be given. We give a point of the fibre directly: an index `(m , s)`{.Agda} of the separated set with a path `p`{.Agda} from its image to `z`{.Agda}. The index `m`{.Agda} of `⟪ v ⟫`{.Agda} is the one that `∈-asFiber`{.Agda} extracts from `r`{.Agda}.
<!--zh-->
**证明** 设给定 `r : z ∈ᵗ v`{.Agda} 与 `φ z`{.Agda} 的证明 `q`{.Agda}。我们直接给出纤维中的一点：分离出的集合的一个索引 `(m , s)`{.Agda}，连同从它的像到 `z`{.Agda} 的路径 `p`{.Agda}。`⟪ v ⟫`{.Agda} 的索引 `m`{.Agda} 取 `∈-asFiber`{.Agda} 从 `r`{.Agda} 中提取出的那个。
<!--ja-->
**証明** `r : z ∈ᵗ v`{.Agda} と `φ z`{.Agda} の証明 `q`{.Agda} が与えられたとする。ファイバーの点を直接与える。分出された集合の添字 `(m , s)`{.Agda} と、その像から `z`{.Agda} へのパス `p`{.Agda} である。`⟪ v ⟫`{.Agda} の添字 `m`{.Agda} は、`∈-asFiber`{.Agda} が `r`{.Agda} から取り出すものである。
<!--/-->

```agda
  separateˢ← {z} r q = ∣ (m , s) , p ∣♯
    where
    m : ⟪ v ⟫
    m = ∈-asFiber r .fst
```

<!--en-->
The same extraction gives the path `p`{.Agda} from `⟪ v ⟫↪ m`{.Agda} to `z`{.Agda}. Transporting `q`{.Agda} backwards along `p`{.Agda} gives the condition `q'`{.Agda} at `⟪ v ⟫↪ m`{.Agda}.
<!--zh-->
同一次提取给出从 `⟪ v ⟫↪ m`{.Agda} 到 `z`{.Agda} 的路径 `p`{.Agda}。把 `q`{.Agda} 沿 `p`{.Agda} 反向传输，就得到条件在 `⟪ v ⟫↪ m`{.Agda} 处的证明 `q'`{.Agda}。
<!--ja-->
同じ取り出しが、`⟪ v ⟫↪ m`{.Agda} から `z`{.Agda} へのパス `p`{.Agda} を与える。`q`{.Agda} を `p`{.Agda} に沿って逆向きに輸送すると、`⟪ v ⟫↪ m`{.Agda} での条件の証明 `q'`{.Agda} が得られる。
<!--/-->

```agda
    p : ⟪ v ⟫↪ m ≡ z
    p = ∈-asFiber r .snd
    q' : ⟨ φ (⟪ v ⟫↪ m) ⟩
    q' = subst (λ w → ⟨ φ w ⟩) (sym p) q
```

<!--en-->
Finally, the forward map of the equivalence in `sφ`{.Agda} turns `q'`{.Agda} into a proof `s`{.Agda} of the small copy, so `(m , s)`{.Agda} is an index of the separated set, and `p`{.Agda} leads from its image to `z`{.Agda}.
<!--zh-->
最后，`sφ`{.Agda} 中等价的正向映射把 `q'`{.Agda} 变成小副本的证明 `s`{.Agda}，于是 `(m , s)`{.Agda} 是分离出的集合的索引，而 `p`{.Agda} 从它的像通向 `z`{.Agda}。
<!--ja-->
最後に、`sφ`{.Agda} の同値の順方向の写像が `q'`{.Agda} を小さな複製の証明 `s`{.Agda} に変える。したがって `(m , s)`{.Agda} は分出された集合の添字であり、`p`{.Agda} はその像から `z`{.Agda} へのパスである。
<!--/-->

```agda
    s : ⟨ small-φ m ⟩
    s = equivFun (sφ (⟪ v ⟫↪ m) .snd) q'
```

</div>
</details>

<!--en-->
## The power set

A subset of `v`{.Agda} is determined by which members of `v`{.Agda} it contains, and these members are indexed by `⟪ v ⟫`{.Agda}. A subset is therefore coded by a function from `⟪ v ⟫`{.Agda} to truth values, and the power set is indexed by all such codes. For this index type to lie at level `ℓ`{.Agda}, the truth values must form a type at level `ℓ`{.Agda}. The small truth values `Ω♯ ℓ`{.Agda} form a type one level up, and Ω♯-resizing supplies an equivalent type at level `ℓ`{.Agda}: opening `Encoding`{.Agda} at `Ω♯r`{.Agda} gives the type `Ω`{.Agda} with the maps `code`{.Agda} and `decode`{.Agda}.

**Definition** (`∈₀`{.Agda}) For sets `z`{.Agda} and `x`{.Agda}, `∈₀ z x`{.Agda} is the membership of `z`{.Agda} in `x`{.Agda} as a small truth value: its proposition is the small copy given by `∈-small z x`{.Agda}, and its nullness is `∈-smallNull z x`{.Agda}.
<!--zh-->
## 幂集

`v`{.Agda} 的子集由它含有 `v`{.Agda} 的哪些元素确定，而这些元素由 `⟪ v ⟫`{.Agda} 编号。因此子集可以用从 `⟪ v ⟫`{.Agda} 到真值的函数编码，幂集则以所有这样的编码为索引。为使这个索引类型位于等级 `ℓ`{.Agda}，真值必须构成等级 `ℓ`{.Agda} 上的类型。小真值 `Ω♯ ℓ`{.Agda} 构成的类型高了一级，而 Ω♯ 降级提供与之等价的等级 `ℓ`{.Agda} 上的类型：在 `Ω♯r`{.Agda} 处打开 `Encoding`{.Agda}，就得到类型 `Ω`{.Agda} 以及映射 `code`{.Agda} 与 `decode`{.Agda}。

**定义** (`∈₀`{.Agda}) 给定集合 `z`{.Agda} 与 `x`{.Agda}，`∈₀ z x`{.Agda} 是作为小真值的「`z`{.Agda} 属于 `x`{.Agda}」：它的命题是 `∈-small z x`{.Agda} 给出的小副本，它的零化性是 `∈-smallNull z x`{.Agda}。
<!--ja-->
## 冪集合

`v`{.Agda} の部分集合は、`v`{.Agda} のどの要素を含むかで決まり、それらの要素は `⟪ v ⟫`{.Agda} で添字づけられる。したがって部分集合は `⟪ v ⟫`{.Agda} から真理値への関数で符号化され、冪集合はそのようなすべての符号で添字づけられる。この添字型がレベル `ℓ`{.Agda} にあるためには、真理値がレベル `ℓ`{.Agda} の型をなさなければならない。小さな真理値 `Ω♯ ℓ`{.Agda} の型は一つ上のレベルにあり、Ω♯ リサイズがそれと同値なレベル `ℓ`{.Agda} の型を与える。`Ω♯r`{.Agda} で `Encoding`{.Agda} を開けば、型 `Ω`{.Agda} と写像 `code`{.Agda}、`decode`{.Agda} が得られる。

**定義** (`∈₀`{.Agda}) 集合 `z`{.Agda} と `x`{.Agda} に対し、`∈₀ z x`{.Agda} は、`z`{.Agda} が `x`{.Agda} に属することを小さな真理値として表したものである。その命題は `∈-small z x`{.Agda} が与える小さな複製であり、その零化性は `∈-smallNull z x`{.Agda} である。
<!--/-->

```agda
open Encoding Ω♯r

∈₀ : V♯ → V♯ → Ω♯ ℓ
∈₀ z x = ∈-small z x .fst , ∈-smallNull z x
```

<!--en-->
**Construction** (`subsetOf`{.Agda}) For a set `v`{.Agda} and a code `c : ⟪ v ⟫ → Ω`{.Agda}, define `subsetOf v c`{.Agda} as the set indexed by the pairs of an index `m`{.Agda} of `⟪ v ⟫`{.Agda} and a proof that `decode (c m)`{.Agda} holds; each pair is sent to `⟪ v ⟫↪ m`{.Agda}.
<!--zh-->
**构造** (`subsetOf`{.Agda}) 给定集合 `v`{.Agda} 与编码 `c : ⟪ v ⟫ → Ω`{.Agda}，把 `subsetOf v c`{.Agda} 定义为以 `⟪ v ⟫`{.Agda} 的索引 `m`{.Agda} 与 `decode (c m)`{.Agda} 成立的证明构成的序对为索引的集合；每个序对被送到 `⟪ v ⟫↪ m`{.Agda}。
<!--ja-->
**構成** (`subsetOf`{.Agda}) 集合 `v`{.Agda} と符号 `c : ⟪ v ⟫ → Ω`{.Agda} に対し、`subsetOf v c`{.Agda} を、`⟪ v ⟫`{.Agda} の添字 `m`{.Agda} と `decode (c m)`{.Agda} が成り立つ証明との対で添字づけられた集合として定める。各対は `⟪ v ⟫↪ m`{.Agda} に送られる。
<!--/-->

```agda
subsetOf : (v : V♯) → (⟪ v ⟫ → Ω) → V♯
subsetOf v c = sett (Σ[ m ∶ ⟪ v ⟫ ] ⟨ decode (c m) ⟩♯) (λ t → ⟪ v ⟫↪ (t .fst))
```

<!--en-->
**Construction** (`𝒫V`{.Agda}) For a set `v`{.Agda}, define the power set `𝒫V v`{.Agda} as the set indexed by all codes `⟪ v ⟫ → Ω`{.Agda}, a type at level `ℓ`{.Agda}; the code `c`{.Agda} is sent to `subsetOf v c`{.Agda}.
<!--zh-->
**构造** (`𝒫V`{.Agda}) 给定集合 `v`{.Agda}，把幂集 `𝒫V v`{.Agda} 定义为以全部编码 `⟪ v ⟫ → Ω`{.Agda} 为索引的集合，这个类型位于等级 `ℓ`{.Agda}；编码 `c`{.Agda} 被送到 `subsetOf v c`{.Agda}。
<!--ja-->
**構成** (`𝒫V`{.Agda}) 集合 `v`{.Agda} に対し、冪集合 `𝒫V v`{.Agda} を、すべての符号 `⟪ v ⟫ → Ω`{.Agda} で添字づけられた集合として定める。この型はレベル `ℓ`{.Agda} にある。符号 `c`{.Agda} は `subsetOf v c`{.Agda} に送られる。
<!--/-->

```agda
𝒫V : V♯ → V♯
𝒫V v = sett (⟪ v ⟫ → Ω) (subsetOf v)
```

<!--en-->
The members of the power set should be exactly the subsets of `v`{.Agda}. To state this we need inclusion.

**Definition** (`_⊆ᵗ_`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, `x ⊆ᵗ y`{.Agda} is the type of functions that send every set `z`{.Agda} and proof of `z ∈ᵗ x`{.Agda} to a proof of `z ∈ᵗ y`{.Agda}. It lies at level `ℓ-suc ℓ`{.Agda}, because it quantifies over the hierarchy.
<!--zh-->
幂集的元素应当恰好是 `v`{.Agda} 的子集。为陈述这一点，需要包含关系。

**定义** (`_⊆ᵗ_`{.Agda}) 给定集合 `x`{.Agda} 与 `y`{.Agda}，`x ⊆ᵗ y`{.Agda} 是这样的函数的类型：它把每个集合 `z`{.Agda} 与 `z ∈ᵗ x`{.Agda} 的证明送到 `z ∈ᵗ y`{.Agda} 的证明。它对累积层级量化，所以位于等级 `ℓ-suc ℓ`{.Agda}。
<!--ja-->
冪集合の要素はちょうど `v`{.Agda} の部分集合であるべきである。これを述べるには包含が要る。

**定義** (`_⊆ᵗ_`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} に対し、`x ⊆ᵗ y`{.Agda} は、各集合 `z`{.Agda} と `z ∈ᵗ x`{.Agda} の証明を `z ∈ᵗ y`{.Agda} の証明に送る関数の型である。階層全体にわたって量化するので、レベル `ℓ-suc ℓ`{.Agda} にある。
<!--/-->

```agda
_⊆ᵗ_ : V♯ → V♯ → Type (ℓ-suc ℓ)
x ⊆ᵗ y = (z : V♯) → z ∈ᵗ x → z ∈ᵗ y
```

<!--en-->
**Lemma** (`power→`{.Agda}) Every member `x`{.Agda} of `𝒫V v`{.Agda} is a subset of `v`{.Agda}.
<!--zh-->
**引理** (`power→`{.Agda}) `𝒫V v`{.Agda} 的每个元素 `x`{.Agda} 都是 `v`{.Agda} 的子集。
<!--ja-->
**補題** (`power→`{.Agda}) `𝒫V v`{.Agda} のどの要素 `x`{.Agda} も `v`{.Agda} の部分集合である。
<!--/-->

```agda
power→ : {v x : V♯} → x ∈ᵗ 𝒫V v → x ⊆ᵗ v
```

<!--en-->
**Proof** The goal `x ⊆ᵗ v`{.Agda} is the proposition `Sub`{.Agda}, null by `nullSub`{.Agda}; both are defined below. So `sett-out`{.Agda} gives a code `c`{.Agda} and a path `p`{.Agda} from `subsetOf v c`{.Agda} to `x`{.Agda}. Let `z`{.Agda} and `r : z ∈ᵗ x`{.Agda} be given; the goal becomes `z ∈ᵗ v`{.Agda}. Transported backwards along `p`{.Agda}, `r`{.Agda} becomes a membership in `subsetOf v c`{.Agda}. The goal is again null, so a second `sett-out`{.Agda} gives an index `t`{.Agda} and a path `q`{.Agda} from its image to `z`{.Agda}. The image belongs to `v`{.Agda} by `member`{.Agda}, and transport along `q`{.Agda} gives `z ∈ᵗ v`{.Agda}.
<!--zh-->
**证明** 目标 `x ⊆ᵗ v`{.Agda} 是命题 `Sub`{.Agda}，由 `nullSub`{.Agda} 它是零化的，两者都在下面定义。于是 `sett-out`{.Agda} 给出编码 `c`{.Agda} 以及从 `subsetOf v c`{.Agda} 到 `x`{.Agda} 的路径 `p`{.Agda}。设给定 `z`{.Agda} 与 `r : z ∈ᵗ x`{.Agda}，目标化为 `z ∈ᵗ v`{.Agda}。把 `r`{.Agda} 沿 `p`{.Agda} 反向传输，它就成为属于 `subsetOf v c`{.Agda} 的成员关系证明。目标仍是零化的，所以第二次使用 `sett-out`{.Agda} 得到索引 `t`{.Agda} 以及从它的像到 `z`{.Agda} 的路径 `q`{.Agda}。由 `member`{.Agda}，这个像属于 `v`{.Agda}，再沿 `q`{.Agda} 传输便得到 `z ∈ᵗ v`{.Agda}。
<!--ja-->
**証明** ゴール `x ⊆ᵗ v`{.Agda} は命題 `Sub`{.Agda} であり、`nullSub`{.Agda} により零化的である。どちらも以下で定義する。したがって `sett-out`{.Agda} により、符号 `c`{.Agda} と、`subsetOf v c`{.Agda} から `x`{.Agda} へのパス `p`{.Agda} が得られる。`z`{.Agda} と `r : z ∈ᵗ x`{.Agda} が与えられたとすると、ゴールは `z ∈ᵗ v`{.Agda} となる。`r`{.Agda} を `p`{.Agda} に沿って逆向きに輸送すると、`subsetOf v c`{.Agda} への帰属の証明になる。ゴールは再び零化的なので、二度目の `sett-out`{.Agda} により添字 `t`{.Agda} と、その像から `z`{.Agda} へのパス `q`{.Agda} が得られる。その像は `member`{.Agda} により `v`{.Agda} に属し、`q`{.Agda} に沿って輸送すれば `z ∈ᵗ v`{.Agda} が得られる。
<!--/-->

```agda
power→ {v} {x} = sett-out Sub nullSub λ c p z r →
  sett-out ((z ∈ v) .fst) ((z ∈ v) .snd) (λ t q → subst (_∈ᵗ v) q (member v (t .fst)))
    (subst (z ∈ᵗ_) (sym p) r)
  where
```

<!--en-->
The inclusion is a proposition, because each `z ∈ᵗ v`{.Agda} is one by `isProp∈ᵗ`{.Agda}.
<!--zh-->
包含是命题，因为由 `isProp∈ᵗ`{.Agda}，每个 `z ∈ᵗ v`{.Agda} 都是命题。
<!--ja-->
包含は命題である。`isProp∈ᵗ`{.Agda} により、各 `z ∈ᵗ v`{.Agda} が命題だからである。
<!--/-->

```agda
  Sub : hProp (ℓ-suc ℓ)
  Sub = (x ⊆ᵗ v) , isPropΠ2 λ z _ → isProp∈ᵗ z v
```

<!--en-->
It is null. Let an irrefutable `P`{.Agda} and inclusions `f p`{.Agda} for the proofs `p`{.Agda} of `P`{.Agda} be given, and fix `z`{.Agda} with `r : z ∈ᵗ x`{.Agda}. Each `f p z r`{.Agda} proves `z ∈ᵗ v`{.Agda}, and membership in `v`{.Agda} is null, so `z ∈ᵗ v`{.Agda} holds outright.
<!--zh-->
它是零化的。设给定不可反驳的 `P`{.Agda}，以及对 `P`{.Agda} 的每个证明 `p`{.Agda} 给出的包含 `f p`{.Agda}，并固定 `z`{.Agda} 与 `r : z ∈ᵗ x`{.Agda}。每个 `f p z r`{.Agda} 都证明 `z ∈ᵗ v`{.Agda}，而属于 `v`{.Agda} 的成员关系是零化的，所以 `z ∈ᵗ v`{.Agda} 直接成立。
<!--ja-->
これは零化的である。反論不能な `P`{.Agda} と、`P`{.Agda} の各証明 `p`{.Agda} に対する包含 `f p`{.Agda} が与えられたとし、`z`{.Agda} と `r : z ∈ᵗ x`{.Agda} を固定する。各 `f p z r`{.Agda} は `z ∈ᵗ v`{.Agda} を示し、`v`{.Agda} への帰属は零化的なので、`z ∈ᵗ v`{.Agda} がそのまま成り立つ。
<!--/-->

```agda
  nullSub : isNull ℓ Sub
  nullSub P d f z r = (z ∈ v) .snd P d λ p → f p z r
```

<!--en-->
**Lemma** (`power←`{.Agda}) Conversely, every subset `x`{.Agda} of `v`{.Agda} belongs to `𝒫V v`{.Agda}.
<!--zh-->
**引理** (`power←`{.Agda}) 反过来，`v`{.Agda} 的每个子集 `x`{.Agda} 都属于 `𝒫V v`{.Agda}。
<!--ja-->
**補題** (`power←`{.Agda}) 逆に、`v`{.Agda} のどの部分集合 `x`{.Agda} も `𝒫V v`{.Agda} に属する。
<!--/-->

```agda
power← : {v x : V♯} → x ⊆ᵗ v → x ∈ᵗ 𝒫V v
```

<!--en-->
**Proof** Let `sub : x ⊆ᵗ v`{.Agda} be given. We need a code whose subset is `x`{.Agda}. Take the code `c₀`{.Agda} that assigns to each index `m`{.Agda} the code of `∈₀ (⟪ v ⟫↪ m) x`{.Agda}, the small truth value of the membership of `⟪ v ⟫↪ m`{.Agda} in `x`{.Agda}. Then `subsetOf v c₀ ≡ x`{.Agda} follows by `extensionality`{.Agda} from the two inclusions `to`{.Agda} and `from`{.Agda} below, and `∣_∣♯`{.Agda} makes `c₀`{.Agda} with this path a witness.
<!--zh-->
**证明** 设给定 `sub : x ⊆ᵗ v`{.Agda}。我们要找一个编码，使它的子集是 `x`{.Agda}。取编码 `c₀`{.Agda}，它给每个索引 `m`{.Agda} 指派 `∈₀ (⟪ v ⟫↪ m) x`{.Agda} 的编码，即「`⟪ v ⟫↪ m`{.Agda} 属于 `x`{.Agda}」这个小真值的编码。于是由 `extensionality`{.Agda} 与下面的两个包含 `to`{.Agda}、`from`{.Agda} 得到 `subsetOf v c₀ ≡ x`{.Agda}，`∣_∣♯`{.Agda} 再把 `c₀`{.Agda} 连同这条路径变成见证。
<!--ja-->
**証明** `sub : x ⊆ᵗ v`{.Agda} が与えられたとする。部分集合が `x`{.Agda} になる符号を見つければよい。各添字 `m`{.Agda} に `∈₀ (⟪ v ⟫↪ m) x`{.Agda}、すなわち `⟪ v ⟫↪ m`{.Agda} が `x`{.Agda} に属するという小さな真理値の符号を割り当てる符号 `c₀`{.Agda} をとる。このとき `extensionality`{.Agda} と以下の二つの包含 `to`{.Agda}、`from`{.Agda} から `subsetOf v c₀ ≡ x`{.Agda} が従い、`∣_∣♯`{.Agda} が `c₀`{.Agda} とこのパスを証人にする。
<!--/-->

```agda
power← {v} {x} sub = ∣ c₀ , extensionality (subsetOf v c₀) x to from ∣♯
  where
  c₀ : ⟪ v ⟫ → Ω
  c₀ m = code (∈₀ (⟪ v ⟫↪ m) x)
```

<!--en-->
For `to`{.Agda}, let `z`{.Agda} be given. The goal `z ∈ᵗ x`{.Agda} is null, so `sett-out`{.Agda} gives an index `t`{.Agda} and a path `q`{.Agda} from its image to `z`{.Agda}. The index carries a proof of `decode (c₀ (t .fst))`{.Agda}, which by `decode-code`{.Agda} is a proof of the small truth value `∈₀ (⟪ v ⟫↪ (t .fst)) x`{.Agda}. The inverse of the equivalence in `∈-small`{.Agda} turns it into a proof that `⟪ v ⟫↪ (t .fst)`{.Agda} belongs to `x`{.Agda}, and transport along `q`{.Agda} gives `z ∈ᵗ x`{.Agda}.
<!--zh-->
对 `to`{.Agda}，设给定 `z`{.Agda}。目标 `z ∈ᵗ x`{.Agda} 是零化的，所以 `sett-out`{.Agda} 给出索引 `t`{.Agda} 以及从它的像到 `z`{.Agda} 的路径 `q`{.Agda}。这个索引带有 `decode (c₀ (t .fst))`{.Agda} 的证明，由 `decode-code`{.Agda}，它就是小真值 `∈₀ (⟪ v ⟫↪ (t .fst)) x`{.Agda} 的证明。`∈-small`{.Agda} 中等价的逆映射把它变成「`⟪ v ⟫↪ (t .fst)`{.Agda} 属于 `x`{.Agda}」的证明，再沿 `q`{.Agda} 传输便得到 `z ∈ᵗ x`{.Agda}。
<!--ja-->
`to`{.Agda} では、`z`{.Agda} が与えられたとする。ゴール `z ∈ᵗ x`{.Agda} は零化的なので、`sett-out`{.Agda} により添字 `t`{.Agda} と、その像から `z`{.Agda} へのパス `q`{.Agda} が得られる。この添字は `decode (c₀ (t .fst))`{.Agda} の証明を伴い、`decode-code`{.Agda} によりそれは小さな真理値 `∈₀ (⟪ v ⟫↪ (t .fst)) x`{.Agda} の証明である。`∈-small`{.Agda} の同値の逆写像がそれを `⟪ v ⟫↪ (t .fst)`{.Agda} が `x`{.Agda} に属する証明に変え、`q`{.Agda} に沿って輸送すれば `z ∈ᵗ x`{.Agda} が得られる。
<!--/-->

```agda
  to : (z : V♯) → z ∈ᵗ subsetOf v c₀ → z ∈ᵗ x
  to z = sett-out ((z ∈ x) .fst) ((z ∈ x) .snd) λ t q →
    subst (_∈ᵗ x) q (invEq (∈-small (⟪ v ⟫↪ (t .fst)) x .snd)
      (subst ⟨_⟩♯ (decode-code (∈₀ (⟪ v ⟫↪ (t .fst)) x)) (t .snd)))
```

<!--en-->
For `from`{.Agda}, consider first a member `z`{.Agda} of `x`{.Agda} together with a pair `t`{.Agda} of an index of `⟪ v ⟫`{.Agda} and a path from its image to `z`{.Agda}. The same two equivalences, used forwards, show that the index satisfies the code `c₀`{.Agda}, and `∣_∣♯`{.Agda} makes the index with its path a witness of membership in `subsetOf v c₀`{.Agda}. The function `hit`{.Agda} carries out this step.
<!--zh-->
对 `from`{.Agda}，先考虑 `x`{.Agda} 的元素 `z`{.Agda}，连同由 `⟪ v ⟫`{.Agda} 的索引以及从其像到 `z`{.Agda} 的路径构成的序对 `t`{.Agda}。把同样两个等价按正向使用，可知这个索引满足编码 `c₀`{.Agda}，`∣_∣♯`{.Agda} 再把索引连同路径变成属于 `subsetOf v c₀`{.Agda} 的见证。函数 `hit`{.Agda} 完成这一步。
<!--ja-->
`from`{.Agda} では、まず `x`{.Agda} の要素 `z`{.Agda} と、`⟪ v ⟫`{.Agda} の添字およびその像から `z`{.Agda} へのパスの対 `t`{.Agda} を考える。同じ二つの同値を順方向に使うと、その添字が符号 `c₀`{.Agda} を満たすことがわかり、`∣_∣♯`{.Agda} が添字とパスを `subsetOf v c₀`{.Agda} への帰属の証人にする。関数 `hit`{.Agda} がこの段階を行う。
<!--/-->

```agda
  hit : (z : V♯) → z ∈ᵗ x → Σ[ m ∶ ⟪ v ⟫ ] (⟪ v ⟫↪ m ≡ z) → z ∈ᵗ subsetOf v c₀
  hit z r t = ∣ (t .fst , subst ⟨_⟩♯ (sym (decode-code (∈₀ (⟪ v ⟫↪ (t .fst)) x)))
                             (equivFun (∈-small (⟪ v ⟫↪ (t .fst)) x .snd)
                               (subst (_∈ᵗ x) (sym (t .snd)) r))) , t .snd ∣♯
```

<!--en-->
By `sub`{.Agda}, `z`{.Agda} belongs to `v`{.Agda}, so `∈-asFiber`{.Agda} supplies such a pair, and `hit`{.Agda} completes `from`{.Agda}. Thus `c₀`{.Agda} codes exactly the subset `x`{.Agda}.
<!--zh-->
由 `sub`{.Agda}，`z`{.Agda} 属于 `v`{.Agda}，所以 `∈-asFiber`{.Agda} 提供这样的序对，`hit`{.Agda} 便完成 `from`{.Agda}。因此 `c₀`{.Agda} 恰好编码子集 `x`{.Agda}。
<!--ja-->
`sub`{.Agda} により `z`{.Agda} は `v`{.Agda} に属するので、`∈-asFiber`{.Agda} がそのような対を与え、`hit`{.Agda} が `from`{.Agda} を完成させる。したがって `c₀`{.Agda} はちょうど部分集合 `x`{.Agda} を符号化する。
<!--/-->

```agda
  from : (z : V♯) → z ∈ᵗ x → z ∈ᵗ subsetOf v c₀
  from z r = hit z r (∈-asFiber (sub z r))
```

<!--en-->
## Recap

Each set of this chapter is a family `sett X ix`{.Agda} with a chosen index type, and its membership is characterized through `sett-in`{.Agda} and `sett-out`{.Agda}.

| Set | Index type | Membership |
| --- | --- | --- |
| `∅`{.Agda} | `⊥* {ℓ}`{.Agda} | `∅-empty`{.Agda} |
| `⁅ a ⁆s`{.Agda} | `⊤* {ℓ}`{.Agda} | `singl→`{.Agda}, `singl←`{.Agda} |
| `⁅ a , b ⁆`{.Agda} | `⊤* {ℓ} ⊎ ⊤* {ℓ}`{.Agda} | `pair→`{.Agda}, `pair←`{.Agda} |
| `⋃ᶠ X f`{.Agda} | `Σ[ x ∶ X ] ⟪ f x ⟫`{.Agda} | `⋃ᶠ→`{.Agda}, `⋃ᶠ←`{.Agda} |
| `⋃ v`{.Agda} | `Σ[ m ∶ ⟪ v ⟫ ] ⟪ ⟪ v ⟫↪ m ⟫`{.Agda} | `⋃→`{.Agda}, `⋃←`{.Agda} |
| `sucV x`{.Agda} | `⟪ x ⟫ ⊎ ⊤* {ℓ}`{.Agda} | `∈sucV→`{.Agda}, `∈sucV←`{.Agda} |
| `ω`{.Agda} | `Lift {ℓ-zero} {ℓ} ℕ`{.Agda} | `ω→`{.Agda}, `ω←`{.Agda} |
| `separateˢ v φ nφ sφ`{.Agda} | `Σ[ m ∶ ⟪ v ⟫ ] ⟨ sφ (⟪ v ⟫↪ m) .fst ⟩`{.Agda} | `separateˢ→`{.Agda}, `separateˢ←`{.Agda} |
| `𝒫V v`{.Agda} | `⟪ v ⟫ → Ω`{.Agda} | `power→`{.Agda}, `power←`{.Agda} |
: The sets of the chapter, their index types and the lemmas that characterize their membership

Wherever a characterization contains a disjunction or an existence, it holds in the strong form, as a sheaf existential, and it is used only for goals that are null propositions. Ω♯-resizing enters through the canonical presentations in unions, successors, separation and power sets, through successors in the [numerals]{.term-ref #numeral} and `ω`{.Agda}, and through the small codes `Ω`{.Agda} in power sets. Separation by a condition at level `ℓ-suc ℓ`{.Agda} also takes small copies of the condition as an argument. Thus `V♯`{.Agda} contains the empty set, pairs, unions, successors, the infinite set `ω`{.Agda}, the subsets that a condition with small copies separates, and power sets, each with exactly the expected members. The next chapter builds the [ordered pair]{.term-ref #ordered-pair} from singletons and pairs, and shows that it and the [numerals]{.term-ref #numeral} are injective.
<!--zh-->
## 小结

本章的每个集合都是选定了索引类型的族 `sett X ix`{.Agda}，其成员关系经由 `sett-in`{.Agda} 与 `sett-out`{.Agda} 得到刻画。

| 集合 | 索引类型 | 成员关系 |
| --- | --- | --- |
| `∅`{.Agda} | `⊥* {ℓ}`{.Agda} | `∅-empty`{.Agda} |
| `⁅ a ⁆s`{.Agda} | `⊤* {ℓ}`{.Agda} | `singl→`{.Agda}、`singl←`{.Agda} |
| `⁅ a , b ⁆`{.Agda} | `⊤* {ℓ} ⊎ ⊤* {ℓ}`{.Agda} | `pair→`{.Agda}、`pair←`{.Agda} |
| `⋃ᶠ X f`{.Agda} | `Σ[ x ∶ X ] ⟪ f x ⟫`{.Agda} | `⋃ᶠ→`{.Agda}、`⋃ᶠ←`{.Agda} |
| `⋃ v`{.Agda} | `Σ[ m ∶ ⟪ v ⟫ ] ⟪ ⟪ v ⟫↪ m ⟫`{.Agda} | `⋃→`{.Agda}、`⋃←`{.Agda} |
| `sucV x`{.Agda} | `⟪ x ⟫ ⊎ ⊤* {ℓ}`{.Agda} | `∈sucV→`{.Agda}、`∈sucV←`{.Agda} |
| `ω`{.Agda} | `Lift {ℓ-zero} {ℓ} ℕ`{.Agda} | `ω→`{.Agda}、`ω←`{.Agda} |
| `separateˢ v φ nφ sφ`{.Agda} | `Σ[ m ∶ ⟪ v ⟫ ] ⟨ sφ (⟪ v ⟫↪ m) .fst ⟩`{.Agda} | `separateˢ→`{.Agda}、`separateˢ←`{.Agda} |
| `𝒫V v`{.Agda} | `⟪ v ⟫ → Ω`{.Agda} | `power→`{.Agda}、`power←`{.Agda} |
: 本章的集合、它们的索引类型以及刻画其成员关系的引理

刻画中出现析取或存在之处，都取强形式，即层化存在量化，并且只用于零化命题的目标。Ω♯ 降级经由典范呈现进入并集、后继、分离与幂集，经由后继进入[数码]{.term-ref #numeral}与 `ω`{.Agda}，并经由小编码 `Ω`{.Agda} 进入幂集。按等级 `ℓ-suc ℓ`{.Agda} 上的条件作分离，还把条件的小副本作为参数。因此 `V♯`{.Agda} 含有空集、配对、并集、后继、无穷集合 `ω`{.Agda}、由有小副本的条件分离出的子集以及幂集，每个都恰好具有预期的元素。下一章用单元素集与配对构造[有序对]{.term-ref #ordered-pair}，并证明它与[数码]{.term-ref #numeral}都是单射的。
<!--ja-->
## まとめ

本章の各集合は添字型を選んだ族 `sett X ix`{.Agda} であり、その帰属関係は `sett-in`{.Agda} と `sett-out`{.Agda} を通して特徴づけられる。

| 集合 | 添字型 | 帰属関係 |
| --- | --- | --- |
| `∅`{.Agda} | `⊥* {ℓ}`{.Agda} | `∅-empty`{.Agda} |
| `⁅ a ⁆s`{.Agda} | `⊤* {ℓ}`{.Agda} | `singl→`{.Agda}、`singl←`{.Agda} |
| `⁅ a , b ⁆`{.Agda} | `⊤* {ℓ} ⊎ ⊤* {ℓ}`{.Agda} | `pair→`{.Agda}、`pair←`{.Agda} |
| `⋃ᶠ X f`{.Agda} | `Σ[ x ∶ X ] ⟪ f x ⟫`{.Agda} | `⋃ᶠ→`{.Agda}、`⋃ᶠ←`{.Agda} |
| `⋃ v`{.Agda} | `Σ[ m ∶ ⟪ v ⟫ ] ⟪ ⟪ v ⟫↪ m ⟫`{.Agda} | `⋃→`{.Agda}、`⋃←`{.Agda} |
| `sucV x`{.Agda} | `⟪ x ⟫ ⊎ ⊤* {ℓ}`{.Agda} | `∈sucV→`{.Agda}、`∈sucV←`{.Agda} |
| `ω`{.Agda} | `Lift {ℓ-zero} {ℓ} ℕ`{.Agda} | `ω→`{.Agda}、`ω←`{.Agda} |
| `separateˢ v φ nφ sφ`{.Agda} | `Σ[ m ∶ ⟪ v ⟫ ] ⟨ sφ (⟪ v ⟫↪ m) .fst ⟩`{.Agda} | `separateˢ→`{.Agda}、`separateˢ←`{.Agda} |
| `𝒫V v`{.Agda} | `⟪ v ⟫ → Ω`{.Agda} | `power→`{.Agda}、`power←`{.Agda} |
: 本章の集合、その添字型、帰属関係を特徴づける補題

特徴づけに選言や存在が現れるところでは、それは強い形、すなわち層化存在量化で成り立ち、零化命題のゴールにだけ使われる。Ω♯ リサイズは、正準な提示を通して和集合、後者、分出、冪集合に入り、後者の構成を通して[数項]{.term-ref #numeral}と `ω`{.Agda} に入り、小さな符号 `Ω`{.Agda} を通して冪集合に入る。レベル `ℓ-suc ℓ`{.Agda} の条件による分出は、条件の小さな複製も引数として受け取る。したがって `V♯`{.Agda} は、空集合、対、和集合、後者、無限集合 `ω`{.Agda}、小さな複製をもつ条件で分出される部分集合、冪集合を含み、いずれもちょうど期待される要素をもつ。次章は一元集合と対から[順序対]{.term-ref #ordered-pair}を作り、それと[数項]{.term-ref #numeral}が単射であることを示す。
<!--/-->
