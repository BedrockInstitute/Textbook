```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Ordinals below a successor cardinal inject into its base
<!--zh-->
# 后继基数以下的序数单射到其基数
<!--ja-->
# 後続基数より小さい順序数をその基数へ単射する
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter proves that every ordinal below the successor cardinal of a cardinal admits an internal coded injection into that cardinal (`below-succ-injects`{.Agda}). The proof combines well-founded induction with the trichotomy of ordinals, and its one case distinction, on whether an ordinal injects into one of its members, is where null resizing is used. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章证明：低于某个基数的后继基数的每个序数，都有到该基数的内部编码单射 (`below-succ-injects`{.Agda})。证明结合良基归纳与序数三分法，其中唯一的分情形，即某个序数是否单射到自己的某个成员中，正是使用零化命题降级之处。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、ある基数の後続基数より小さい各順序数から、その基数への内部の符号化された単射があることを証明する (`below-succ-injects`{.Agda})。証明は整礎帰納法と順序数の三分法を組み合わせ、その唯一の場合分け、すなわちある順序数が自分の要素のどれかへ単射するかどうかが、零化命題リサイズを使うところである。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.GCH.BelowSuccessorCardinal {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import V.Description using ( NullResizing→Description )
open import Base.DoubleNegationSheaf
  using ( isNull; null∥∥♯; ∥_∥♯ₚ[_]; squash♯; ∣_∣♯; rec♯ )
open import Base.ResizedLEM using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; ∈-induction; ∈-irrefl )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; IsOrd; isL )
open import L.Ordinal {ℓ} Ω♯r using ( mem-ord )
open import L.Ordinal.Linear {ℓ} Ω♯r using ( Tri; ord-tri )
open import L.Cardinal {ℓ} Ω♯r using ( InjL; SuccCardL; IsCardinalL )
open import L.InjectionComposition {ℓ} (NullResizing→Description nr) Ω♯r using ( inclusion-coded; injl-trans )
```

<!--en-->
## The statement

In `L`, the successor cardinal of a set `κ`{.Agda} is the least cardinal above it (`SuccCardL δ κ`{.Agda}). Such a `δ`{.Agda} is an ordinal that injects into none of its members, has `κ`{.Agda} as a member, and is included in every constructible cardinal that has `κ`{.Agda} as a member. The expected consequence is that every ordinal `α`{.Agda} below `δ`{.Agda} is no larger than `κ`{.Agda}. Inside `L` this means that a coded injection from `α`{.Agda} to `κ`{.Agda} exists (`InjL α κ`{.Agda}). The idea is to compare `α`{.Agda} with `κ`{.Agda} by trichotomy. If `α`{.Agda} is a member of `κ`{.Agda} or equal to it, inclusion already gives an injection. If `κ`{.Agda} is a member of `α`{.Agda}, then `α`{.Agda} cannot be a cardinal: otherwise `δ`{.Agda} would be included in it, and `α`{.Agda} would be a member of itself. So `α`{.Agda} injects into one of its members `γ`{.Agda}, and the induction hypothesis for `γ`{.Agda} finishes the argument.

Elements of the constructible universe are sets of the cumulative hierarchy `V♯`{.Agda} together with a proof of constructibility, and `S`{.Agda} is their type. Membership in the cumulative hierarchy is `x ∈ᵗ y`{.Agda}. The third line opens `byCases`{.Agda}, the case analysis that follows from internal excluded middle in the chapter on excluded middle one level up, at the null resizing instance `nr`{.Agda}. Where this tool is used, and why the proof needs it, is explained at the end of the argument.
<!--zh-->
## 陈述

在 `L` 中，集合 `κ`{.Agda} 的后继基数是它上方最小的基数 (`SuccCardL δ κ`{.Agda})。这样的 `δ`{.Agda} 是一个序数，它不单射到自己的任何成员中，以 `κ`{.Agda} 为成员，并且包含于每个以 `κ`{.Agda} 为成员的可构造基数。预期的后果是：`δ`{.Agda} 之下的每个序数 `α`{.Agda} 都不大于 `κ`{.Agda}。在 `L` 内部，这是说存在从 `α`{.Agda} 到 `κ`{.Agda} 的编码单射 (`InjL α κ`{.Agda})。证明的想法是用三分律比较 `α`{.Agda} 与 `κ`{.Agda}。若 `α`{.Agda} 属于 `κ`{.Agda} 或与 `κ`{.Agda} 相等，则包含关系已经给出单射。若 `κ`{.Agda} 属于 `α`{.Agda}，则 `α`{.Agda} 不能是基数：否则 `δ`{.Agda} 包含于 `α`{.Agda}，`α`{.Agda} 就会属于它自己。于是 `α`{.Agda} 单射到它的某个成员 `γ`{.Agda} 中，对 `γ`{.Agda} 的归纳假设完成论证。

可构造宇宙的元素是[累积层级]{.term-ref #cumulative-hierarchy} `V♯`{.Agda} 中的集合连同其可构造性的证明，`S`{.Agda} 是它们的类型。累积层级中的成员关系记作 `x ∈ᵗ y`{.Agda}。第三行打开 `byCases`{.Agda}，即关于高一级排中律的那一章中由内部排中律得到的分情形工具，并把它取在零化命题降级的实例 `nr`{.Agda} 上。这个工具用在哪里，以及证明为什么需要它，将在论证的末尾说明。
<!--ja-->
## 主張

`L` の中で、集合 `κ`{.Agda} の後続基数とは、その上にある最小の基数である (`SuccCardL δ κ`{.Agda})。そのような `δ`{.Agda} は、自分のどの要素への単射ももたない順序数であり、`κ`{.Agda} を要素にもち、`κ`{.Agda} を要素にもつすべての構成可能な基数に含まれる。期待される帰結は、`δ`{.Agda} より小さいどの順序数 `α`{.Agda} も `κ`{.Agda} より大きくないことである。`L` の内部では、これは `α`{.Agda} から `κ`{.Agda} への符号化された単射が存在するという主張になる (`InjL α κ`{.Agda})。証明の着想は、`α`{.Agda} と `κ`{.Agda} を三分律で比べることである。`α`{.Agda} が `κ`{.Agda} に属するか `κ`{.Agda} に等しいなら、包含がすでに単射を与える。`κ`{.Agda} が `α`{.Agda} に属するなら、`α`{.Agda} は基数ではありえない。基数だとすると `δ`{.Agda} が `α`{.Agda} に含まれ、`α`{.Agda} が自分自身に属してしまうからである。したがって `α`{.Agda} はその要素のある `γ`{.Agda} へ単射し、`γ`{.Agda} についての帰納法の仮定が議論を完成させる。

構成可能宇宙の要素は、[累積階層]{.term-ref #cumulative-hierarchy} `V♯`{.Agda} の集合に構成可能性の証明を添えたものであり、`S`{.Agda} はその型である。累積階層での帰属関係は `x ∈ᵗ y`{.Agda} と書く。三行目は、一つ上のレベルの排中律の章にある、内部排中律から得られる場合分けの道具 `byCases`{.Agda} を、零化命題リサイズの実例 `nr`{.Agda} で開く。この道具がどこで使われ、なぜ証明がそれを必要とするかは、議論の最後で説明する。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Classical nr using ( byCases )
```

<!--en-->
**Theorem** (`below-succ-injects`{.Agda}) Let `δ`{.Agda} be a successor cardinal of `κ`{.Agda}, and let `α`{.Agda} be a constructible set whose underlying set is an ordinal belonging to `δ`{.Agda}. Then there is a coded injection from `α`{.Agda} to `κ`{.Agda}.
<!--zh-->
**定理** (`below-succ-injects`{.Agda}) 设 `δ`{.Agda} 是 `κ`{.Agda} 的后继基数，`α`{.Agda} 是底层集合为序数且属于 `δ`{.Agda} 的可构造集合。则存在从 `α`{.Agda} 到 `κ`{.Agda} 的编码单射。
<!--ja-->
**定理** (`below-succ-injects`{.Agda}) `δ`{.Agda} を `κ`{.Agda} の後続基数とし、`α`{.Agda} を、基礎となる集合が `δ`{.Agda} に属する順序数であるような構成可能集合とする。このとき `α`{.Agda} から `κ`{.Agda} への符号化された単射が存在する。
<!--/-->

```agda
below-succ-injects :
    (κ δ : S) → SuccCardL δ κ
  → (α : S) → IsOrd (α .fst) → α .fst ∈ᵗ δ .fst
  → InjL α κ
```

<!--en-->
## Induction on membership

The proof is a well-founded induction along membership on the underlying set of `α`{.Agda}. The hypothesis on the successor cardinal is unpacked in the pattern: `ordδ`{.Agda} says that `δ`{.Agda} is an ordinal, `κ∈δ`{.Agda} that `κ`{.Agda} belongs to it, and `least`{.Agda} is the minimality clause. The second component, that `δ`{.Agda} is a cardinal, is not needed.

**Proof** The induction runs on sets of `V♯`{.Agda}, because membership induction is available there. We therefore start from the underlying set `α .fst`{.Agda}, and pass its certificate of constructibility `α .snd`{.Agda} on to the predicate.
<!--zh-->
## 沿成员关系归纳

证明是对 `α`{.Agda} 的底层集合沿成员关系作良基归纳。关于后继基数的假设在模式中拆开：`ordδ`{.Agda} 说 `δ`{.Agda} 是序数，`κ∈δ`{.Agda} 说 `κ`{.Agda} 属于 `δ`{.Agda}，`least`{.Agda} 是极小性条款。第二个分量，即 `δ`{.Agda} 是基数，这里用不到。

**证明** 归纳在 `V♯`{.Agda} 的集合上进行，因为成员关系归纳在那里可用。所以我们从底层集合 `α .fst`{.Agda} 出发，并把它的可构造性证书 `α .snd`{.Agda} 交给谓词。
<!--ja-->
## 帰属に沿った帰納法

証明は、`α`{.Agda} の基礎となる集合についての、帰属に沿った整礎帰納法である。後続基数についての仮定はパターンの中で分解される。`ordδ`{.Agda} は `δ`{.Agda} が順序数であること、`κ∈δ`{.Agda} は `κ`{.Agda} が `δ`{.Agda} に属すること、`least`{.Agda} は極小性の条項である。第二成分、すなわち `δ`{.Agda} が基数であることは使わない。

**証明** 帰納法は `V♯`{.Agda} の集合の上で行う。帰属に関する帰納法がそこで使えるからである。そこで基礎となる集合 `α .fst`{.Agda} から始め、その構成可能性の証明書 `α .snd`{.Agda} を述語に渡す。
<!--/-->

```agda
below-succ-injects κ δ (ordδ , _ , κ∈δ , least) α =
  ∈-induction Z nullZ step (α .fst) (α .snd)
  where
```

<!--en-->
The induction predicate `P a`{.Agda} collects what the argument needs about a set `a`{.Agda}: a certificate `la`{.Agda} of constructibility, the fact that `a`{.Agda} is an ordinal, and its membership in `δ`{.Agda}. Under these assumptions it asserts a coded injection from `(a , la)`{.Agda} to `κ`{.Agda}. Taking the certificate as an argument keeps the induction on the type `V♯`{.Agda}, while the statement about injections is made for elements of `S`{.Agda}.
<!--zh-->
归纳谓词 `P a`{.Agda} 汇集论证对集合 `a`{.Agda} 所需要的一切：可构造性证书 `la`{.Agda}、`a`{.Agda} 是序数这一事实，以及它属于 `δ`{.Agda}。在这些假设下，它断言存在从 `(a , la)`{.Agda} 到 `κ`{.Agda} 的编码单射。把证书取作参数，使归纳保持在类型 `V♯`{.Agda} 上，而关于单射的陈述则针对 `S`{.Agda} 的元素。
<!--ja-->
帰納法の述語 `P a`{.Agda} は、集合 `a`{.Agda} について議論が必要とするものを集める。構成可能性の証明書 `la`{.Agda}、`a`{.Agda} が順序数であること、そして `δ`{.Agda} に属することである。これらの仮定のもとで、`(a , la)`{.Agda} から `κ`{.Agda} への符号化された単射を主張する。証明書を引数にとることで、帰納法は型 `V♯`{.Agda} の上に保たれ、単射についての主張は `S`{.Agda} の要素について行われる。
<!--/-->

```agda
  P : V♯ → Type (ℓ-suc ℓ)
  P a = (la : ⟨ isL a ⟩) → IsOrd a → a ∈ᵗ δ .fst → InjL (a , la) κ
```

<!--en-->
The principle `∈-induction`{.Agda} asks for a family of propositions, so we pair `P a`{.Agda} with a proof that it is a proposition. Its final value `InjL (a , la) κ`{.Agda} is a sheaf existential, hence a proposition by `squash♯`{.Agda}, and `isPropΠ`{.Agda} carries this through the three arguments.
<!--zh-->
原理 `∈-induction`{.Agda} 要求一族命题，所以我们给 `P a`{.Agda} 配上它是命题的证明。它的最终取值 `InjL (a , la) κ`{.Agda} 是层化存在量化，因而由 `squash♯`{.Agda} 是命题，`isPropΠ`{.Agda} 再把这一点穿过三个参数。
<!--ja-->
原理 `∈-induction`{.Agda} は命題の族を要求するので、`P a`{.Agda} にそれが命題であることの証明を添える。最終的な値 `InjL (a , la) κ`{.Agda} は層化存在量化であり、したがって `squash♯`{.Agda} により命題である。`isPropΠ`{.Agda} がこれを三つの引数を通して運ぶ。
<!--/-->

```agda
  Z : V♯ → hProp (ℓ-suc ℓ)
  Z a = P a , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → squash♯
```

<!--en-->
Induction on membership is available only for families of null propositions. The proposition `Z a`{.Agda} is null, because its values are sheaf existentials, which are null (`null∥∥♯`{.Agda}). Given a test `Q`{.Agda}, a proof `d`{.Agda} of its irrefutability and a function `f`{.Agda} from `Q`{.Agda} to `Z a`{.Agda}, we supply the three arguments `la`{.Agda}, `orda`{.Agda} and `a∈δ`{.Agda} to every value of `f`{.Agda} and apply the nullness of the sheaf existential.
<!--zh-->
成员关系归纳只对零化命题的族可用。命题 `Z a`{.Agda} 是零化的，因为它的取值是层化存在量化，而层化存在量化是零化命题 (`null∥∥♯`{.Agda})。给定检验 `Q`{.Agda}、它不可反驳的证明 `d`{.Agda} 和从 `Q`{.Agda} 到 `Z a`{.Agda} 的函数 `f`{.Agda}，我们把三个参数 `la`{.Agda}、`orda`{.Agda} 与 `a∈δ`{.Agda} 交给 `f`{.Agda} 的每个取值，再用层化存在量化的零化性。
<!--ja-->
帰属に関する帰納法が使えるのは、零化命題の族に対してだけである。命題 `Z a`{.Agda} は零化命題である。その値が層化存在量化であり、層化存在量化は零化命題だからである (`null∥∥♯`{.Agda})。検査 `Q`{.Agda}、その反論不能性の証明 `d`{.Agda}、`Q`{.Agda} から `Z a`{.Agda} への関数 `f`{.Agda} が与えられたとき、三つの引数 `la`{.Agda}、`orda`{.Agda}、`a∈δ`{.Agda} を `f`{.Agda} の各値に渡し、層化存在量化の零化性を適用する。
<!--/-->

```agda
  nullZ : (a : V♯) → isNull ℓ (Z a)
  nullZ a Q d f la orda a∈δ = null∥∥♯ _ Q d λ p → f p la orda a∈δ
```

<!--en-->
The set `κ`{.Agda} is itself an ordinal, as a member of the ordinal `δ`{.Agda}, since members of ordinals are ordinals (`mem-ord`{.Agda}). We need this to compare `κ`{.Agda} with other ordinals.
<!--zh-->
集合 `κ`{.Agda} 本身是序数，因为它是序数 `δ`{.Agda} 的成员，而序数的成员是序数 (`mem-ord`{.Agda})。我们需要这一点，才能把 `κ`{.Agda} 同其他序数比较。
<!--ja-->
集合 `κ`{.Agda} 自身も順序数である。順序数 `δ`{.Agda} の要素であり、順序数の要素は順序数だからである (`mem-ord`{.Agda})。`κ`{.Agda} を他の順序数と比べるために、これが必要である。
<!--/-->

```agda
  ordκ : IsOrd (κ .fst)
  ordκ = mem-ord {A = δ .fst} ordδ (κ .fst) κ∈δ
```

<!--en-->
The induction step receives a set `a`{.Agda}, the induction hypothesis `ih`{.Agda} for its members, and the three assumptions about `a`{.Agda}. It compares `a`{.Agda} with `κ`{.Agda} by the trichotomy of ordinals (`ord-tri`{.Agda}), whose result is a sheaf existential. The goal `Goal`{.Agda}, defined below, is again a sheaf existential and hence null, so `rec♯`{.Agda} eliminates the trichotomy into it. The continuation `go`{.Agda} treats the three cases.
<!--zh-->
归纳步骤接收集合 `a`{.Agda}、对其成员的归纳假设 `ih`{.Agda}，以及关于 `a`{.Agda} 的三个假设。它用序数的三分律 (`ord-tri`{.Agda}) 比较 `a`{.Agda} 与 `κ`{.Agda}，三分律的结果是层化存在量化。下面定义的目标 `Goal`{.Agda} 同样是层化存在量化，因而是零化的，所以 `rec♯`{.Agda} 把三分律消去到其中。后续 `go`{.Agda} 处理三种情形。
<!--ja-->
帰納法のステップは、集合 `a`{.Agda}、その要素についての帰納法の仮定 `ih`{.Agda}、`a`{.Agda} についての三つの仮定を受け取る。順序数の三分律 (`ord-tri`{.Agda}) で `a`{.Agda} と `κ`{.Agda} を比べるが、その結果は層化存在量化である。以下で定義するゴール `Goal`{.Agda} もまた層化存在量化であり、したがって零化命題なので、`rec♯`{.Agda} が三分律をその中へ除去する。続きの `go`{.Agda} が三つの場合を扱う。
<!--/-->

```agda
  step : (a : V♯) → (∀ a' → a' ∈ᵗ a → ⟨ Z a' ⟩) → ⟨ Z a ⟩
  step a ih la orda a∈δ = rec♯ Goal (null∥∥♯ _) go (ord-tri a orda (κ .fst) ordκ)
    where
```

<!--en-->
## The three cases

Only the case in which `κ`{.Agda} belongs to `a`{.Agda} needs the induction hypothesis, and we prepare it with local definitions. First, the set `a`{.Agda} and its certificate `la`{.Agda} form an element `α'`{.Agda} of `S`{.Agda}. This is the object about which the notions of cardinal and injection speak.
<!--zh-->
## 三种情形

只有 `κ`{.Agda} 属于 `a`{.Agda} 的情形需要归纳假设，我们用局部定义为它做准备。首先，集合 `a`{.Agda} 与它的证书 `la`{.Agda} 构成 `S`{.Agda} 的元素 `α'`{.Agda}。基数与单射这些概念所谈论的，正是这个对象。
<!--ja-->
## 三つの場合

帰納法の仮定が必要なのは、`κ`{.Agda} が `a`{.Agda} に属する場合だけである。それを局所的な定義で準備する。まず、集合 `a`{.Agda} とその証明書 `la`{.Agda} は `S`{.Agda} の要素 `α'`{.Agda} をなす。基数や単射という概念が語るのは、この対象である。
<!--/-->

```agda
    α' : S
    α' = a , la
```

<!--en-->
Suppose `κ`{.Agda} is a member of `a`{.Agda}. Then `α'`{.Agda} is not a cardinal. If it were, the minimality clause `least`{.Agda} of the successor cardinal, applied to `α'`{.Agda}, would give that `δ`{.Agda} is included in `α'`{.Agda}. Applied to the member `a`{.Agda} of `δ`{.Agda}, this would put `a`{.Agda} inside itself, which `∈-irrefl`{.Agda} refutes.
<!--zh-->
设 `κ`{.Agda} 是 `a`{.Agda} 的成员。那么 `α'`{.Agda} 不是基数。若它是基数，则后继基数的极小性条款 `least`{.Agda} 作用于 `α'`{.Agda}，会给出 `δ`{.Agda} 包含于 `α'`{.Agda}。再作用于 `δ`{.Agda} 的成员 `a`{.Agda}，就把 `a`{.Agda} 放进了它自己之中，而 `∈-irrefl`{.Agda} 否定了这一点。
<!--ja-->
`κ`{.Agda} が `a`{.Agda} の要素であるとする。このとき `α'`{.Agda} は基数ではない。もし基数なら、後続基数の極小性の条項 `least`{.Agda} を `α'`{.Agda} に適用して、`δ`{.Agda} が `α'`{.Agda} に含まれることが得られる。これを `δ`{.Agda} の要素 `a`{.Agda} に適用すると、`a`{.Agda} が自分自身の中に入ってしまうが、`∈-irrefl`{.Agda} がこれを否定する。
<!--/-->

```agda
    not-card : κ .fst ∈ᵗ a → IsCardinalL α' → ⊥₀
    not-card κ∈a c = ∈-irrefl a (least α' orda c κ∈a α' a∈δ)
```

<!--en-->
Not being a cardinal is only the negation of an injection, so we state its positive form. The proposition `Ex`{.Agda} says that there merely exists a member `γ`{.Agda} of `a`{.Agda} into which `α'`{.Agda} injects. It quantifies over the whole carrier `S`{.Agda}, a type of level `ℓ-suc ℓ`{.Agda}, so it is a proposition one level up and not a proposition of level `ℓ`{.Agda}.
<!--zh-->
不是基数只是某个单射的否定，所以我们陈述它的正面形式。命题 `Ex`{.Agda} 说，仅仅存在 `a`{.Agda} 的某个成员 `γ`{.Agda}，使 `α'`{.Agda} 单射到 `γ`{.Agda} 中。它对整个载体 `S`{.Agda} 量化，而 `S`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 的类型，所以它是高一级的命题，而不是等级 `ℓ`{.Agda} 的命题。
<!--ja-->
基数でないことは単射の否定にすぎないので、その肯定形を述べる。命題 `Ex`{.Agda} は、`a`{.Agda} のある要素 `γ`{.Agda} で `α'`{.Agda} が `γ`{.Agda} へ単射するものが単に存在する、と述べる。これは台全体 `S`{.Agda} について量化し、`S`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} の型なので、レベル `ℓ`{.Agda} の命題ではなく、一つ上のレベルの命題である。
<!--/-->

```agda
    Ex : hProp (ℓ-suc ℓ)
    Ex = ∥ Σ[ γ ∶ S ] ((γ .fst ∈ᵗ a) × InjL α' γ) ∥♯ₚ[ ℓ ]
```

<!--en-->
A witness of `Ex`{.Agda} gives the injection into `κ`{.Agda} by composition. Take `γ`{.Agda} in `a`{.Agda} and a coded injection `α↪γ`{.Agda} from `α'`{.Agda} to `γ`{.Agda}. Coded injections compose (`injl-trans`{.Agda}), so it remains to give an injection from `γ`{.Agda} to `κ`{.Agda}, and this is what the induction hypothesis provides.
<!--zh-->
`Ex`{.Agda} 的见证通过复合给出到 `κ`{.Agda} 的单射。取 `a`{.Agda} 中的 `γ`{.Agda} 和从 `α'`{.Agda} 到 `γ`{.Agda} 的编码单射 `α↪γ`{.Agda}。编码单射可以复合 (`injl-trans`{.Agda})，所以只需再给出从 `γ`{.Agda} 到 `κ`{.Agda} 的单射，这正是归纳假设所提供的。
<!--ja-->
`Ex`{.Agda} の証人は、合成によって `κ`{.Agda} への単射を与える。`a`{.Agda} の中の `γ`{.Agda} と、`α'`{.Agda} から `γ`{.Agda} への符号化された単射 `α↪γ`{.Agda} をとる。符号化された単射は合成できる (`injl-trans`{.Agda}) ので、あとは `γ`{.Agda} から `κ`{.Agda} への単射を与えればよい。これが帰納法の仮定の与えるものである。
<!--/-->

```agda
    from-γ : Σ[ γ ∶ S ] ((γ .fst ∈ᵗ a) × InjL α' γ) → InjL α' κ
    from-γ (γ , γ∈a , α↪γ) =
      injl-trans α' γ κ α↪γ
```

<!--en-->
The induction hypothesis `ih`{.Agda} is applied at the underlying set of `γ`{.Agda}, a member of `a`{.Agda}, and asks for the three assumptions of the predicate. The certificate is the second component of `γ`{.Agda}. The set `γ`{.Agda} is an ordinal, because members of the ordinal `a`{.Agda} are ordinals. It belongs to `δ`{.Agda}, because it belongs to `a`{.Agda}, which belongs to `δ`{.Agda}, and the ordinal `δ`{.Agda} is transitive.
<!--zh-->
归纳假设 `ih`{.Agda} 作用在 `γ`{.Agda} 的底层集合上，它是 `a`{.Agda} 的成员，并要求谓词的三个假设。证书是 `γ`{.Agda} 的第二分量。`γ`{.Agda} 是序数，因为序数 `a`{.Agda} 的成员是序数。它属于 `δ`{.Agda}，因为它属于 `a`{.Agda}，而 `a`{.Agda} 属于 `δ`{.Agda}，序数 `δ`{.Agda} 又是传递的。
<!--ja-->
帰納法の仮定 `ih`{.Agda} は、`a`{.Agda} の要素である `γ`{.Agda} の基礎となる集合に適用され、述語の三つの仮定を要求する。証明書は `γ`{.Agda} の第二成分である。`γ`{.Agda} が順序数であるのは、順序数 `a`{.Agda} の要素が順序数だからである。`γ`{.Agda} が `δ`{.Agda} に属するのは、`γ`{.Agda} が `a`{.Agda} に属し、`a`{.Agda} が `δ`{.Agda} に属し、順序数 `δ`{.Agda} が推移的だからである。
<!--/-->

```agda
        (ih (γ .fst) γ∈a (γ .snd)
            (mem-ord {A = a} orda (γ .fst) γ∈a)
            (ordδ .fst γ∈a a∈δ))
```

<!--en-->
## The use of null resizing

In the case `κ .fst ∈ᵗ a`{.Agda}, the argument needs a case distinction exactly once: either there merely is a member `γ`{.Agda} of `a`{.Agda} into which `α'`{.Agda} injects, or there is none. The proposition `Ex`{.Agda} lives one level above the null propositions of level `ℓ`{.Agda}, so the tools of a single level cannot decide it. Deciding a proposition one level up is the theorem `Classical.excluded-middle`{.Agda} of the chapter on excluded middle one level up, and that theorem rests on null resizing. This is the chapter's direct use of `nr`{.Agda}, through `byCases`{.Agda}. First we name the goal: `Goal`{.Agda} is the proposition `InjL α' κ`{.Agda}, which is a proposition because a sheaf existential is one (`squash♯`{.Agda}).
<!--zh-->
## 零化命题降级的用处

在 `κ .fst ∈ᵗ a`{.Agda} 的情形，论证恰好需要一次分情形：要么仅仅存在 `a`{.Agda} 的某个成员 `γ`{.Agda}，使 `α'`{.Agda} 单射到 `γ`{.Agda} 中，要么不存在。命题 `Ex`{.Agda} 位于等级 `ℓ`{.Agda} 的零化命题之上一级，所以单一等级的工具无法判定它。对高一级的命题作判定，正是高一级排中律那一章中的定理 `Classical.excluded-middle`{.Agda}，而该定理依赖零化命题降级。这就是本章对 `nr`{.Agda} 的直接使用，经由 `byCases`{.Agda}。先给目标命名：`Goal`{.Agda} 是命题 `InjL α' κ`{.Agda}，它是命题，因为层化存在量化是命题 (`squash♯`{.Agda})。
<!--ja-->
## 零化命題リサイズの使いどころ

`κ .fst ∈ᵗ a`{.Agda} の場合、議論は場合分けをちょうど一度だけ必要とする。`a`{.Agda} の要素 `γ`{.Agda} で `α'`{.Agda} が `γ`{.Agda} へ単射するものが単に存在するか、存在しないかである。命題 `Ex`{.Agda} はレベル `ℓ`{.Agda} の零化命題より一つ上にあるので、単一のレベルの道具ではこれを判定できない。一つ上のレベルの命題を判定することは、一つ上のレベルの排中律の章の定理 `Classical.excluded-middle`{.Agda} であり、その定理は零化命題リサイズに依る。これが本章での `nr`{.Agda} の直接の使用であり、`byCases`{.Agda} を通して行われる。まずゴールに名前を付ける。`Goal`{.Agda} は命題 `InjL α' κ`{.Agda} であり、層化存在量化は命題なので (`squash♯`{.Agda})、これは命題である。
<!--/-->

```agda
    Goal : hProp (ℓ-suc ℓ)
    Goal = InjL α' κ , squash♯
```

<!--en-->
The function `some-γ`{.Agda} proves `InjL α' κ`{.Agda} in the case `κ .fst ∈ᵗ a`{.Agda} by cases on `Ex`{.Agda}. The tool `byCases`{.Agda} takes any proposition at level `ℓ-suc ℓ`{.Agda}, here `Ex`{.Agda}, and any null goal, here `Goal`{.Agda}, null by `null∥∥♯`{.Agda}. In the positive branch, `rec♯`{.Agda} eliminates the sheaf existential `Ex`{.Agda} into `Goal`{.Agda} with `from-γ`{.Agda}. In the negative branch, a refutation `¬e`{.Agda} of `Ex`{.Agda} says that no member of `a`{.Agda} receives an injection from `α'`{.Agda}, which is exactly the statement that `α'`{.Agda} is a cardinal. With `not-card`{.Agda} this is absurd, and `⊥₀-rec`{.Agda} gives the goal. The case distinction stays under the sheaf existential, so no particular `γ`{.Agda} is ever chosen.
<!--zh-->
函数 `some-γ`{.Agda} 在 `κ .fst ∈ᵗ a`{.Agda} 的情形对 `Ex`{.Agda} 分情形来证明 `InjL α' κ`{.Agda}。工具 `byCases`{.Agda} 接受等级 `ℓ-suc ℓ`{.Agda} 的任意命题，这里是 `Ex`{.Agda}，以及任意零化的目标，这里是 `Goal`{.Agda}，它由 `null∥∥♯`{.Agda} 是零化的。在肯定分支中，`rec♯`{.Agda} 借助 `from-γ`{.Agda} 把层化存在量化 `Ex`{.Agda} 消去到 `Goal`{.Agda} 中。在否定分支中，`Ex`{.Agda} 的反驳 `¬e`{.Agda} 说，`a`{.Agda} 的任何成员都不接受来自 `α'`{.Agda} 的单射，这恰好是说 `α'`{.Agda} 是基数。与 `not-card`{.Agda} 合起来这是荒谬的，`⊥₀-rec`{.Agda} 给出目标。分情形始终留在层化存在量化之下，所以从未选取某个具体的 `γ`{.Agda}。
<!--ja-->
関数 `some-γ`{.Agda} は、`κ .fst ∈ᵗ a`{.Agda} の場合に `Ex`{.Agda} についての場合分けで `InjL α' κ`{.Agda} を証明する。道具 `byCases`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の任意の命題、ここでは `Ex`{.Agda} と、任意の零化命題のゴール、ここでは `null∥∥♯`{.Agda} により零化命題である `Goal`{.Agda} をとる。肯定の分岐では、`rec♯`{.Agda} が `from-γ`{.Agda} によって層化存在量化 `Ex`{.Agda} を `Goal`{.Agda} へ除去する。否定の分岐では、`Ex`{.Agda} の反駁 `¬e`{.Agda} は、`a`{.Agda} のどの要素にも `α'`{.Agda} からの単射がないことを述べ、これはまさに `α'`{.Agda} が基数であるという主張である。`not-card`{.Agda} とあわせるとこれは矛盾であり、`⊥₀-rec`{.Agda} がゴールを与える。場合分けは層化存在量化の下にとどまるので、特定の `γ`{.Agda} が選ばれることはない。
<!--/-->

```agda
    some-γ : κ .fst ∈ᵗ a → InjL α' κ
    some-γ κ∈a = byCases Ex Goal (null∥∥♯ _)
      (rec♯ Goal (null∥∥♯ _) from-γ)
      (λ ¬e → ⊥₀-rec (not-card κ∈a (λ γ γ∈a inj → ¬e ∣ γ , γ∈a , inj ∣♯)))
```

<!--en-->
The three cases of the trichotomy now finish the proof. If `a`{.Agda} belongs to `κ`{.Agda}, then every member `z`{.Agda} of `a`{.Agda} belongs to `κ`{.Agda}, by the transitivity of the ordinal `κ`{.Agda}. The inclusion of `a`{.Agda} in `κ`{.Agda} is coded as an injection by `inclusion-coded`{.Agda}.
<!--zh-->
三分律的三种情形现在完成证明。若 `a`{.Agda} 属于 `κ`{.Agda}，则 `a`{.Agda} 的每个成员 `z`{.Agda} 都属于 `κ`{.Agda}，这是序数 `κ`{.Agda} 的传递性。`a`{.Agda} 包含于 `κ`{.Agda} 的事实由 `inclusion-coded`{.Agda} 编码成单射。
<!--ja-->
三分律の三つの場合で証明が完成する。`a`{.Agda} が `κ`{.Agda} に属するなら、順序数 `κ`{.Agda} の推移性により、`a`{.Agda} のすべての要素 `z`{.Agda} は `κ`{.Agda} に属する。`a`{.Agda} が `κ`{.Agda} に含まれることは、`inclusion-coded`{.Agda} によって単射として符号化される。
<!--/-->

```agda
    go : Tri a (κ .fst) → InjL α' κ
    go (inl a∈κ)       =
      inclusion-coded α' κ (λ z z∈a → ordκ .fst z∈a a∈κ)
```

<!--en-->
If `a`{.Agda} equals `κ`{.Agda}, transporting along the equation `e`{.Agda} gives the same inclusion, and `inclusion-coded`{.Agda} applies again.
<!--zh-->
若 `a`{.Agda} 等于 `κ`{.Agda}，沿等式 `e`{.Agda} 传输给出同样的包含关系，`inclusion-coded`{.Agda} 再次适用。
<!--ja-->
`a`{.Agda} が `κ`{.Agda} に等しいなら、等式 `e`{.Agda} に沿って輸送すると同じ包含が得られ、再び `inclusion-coded`{.Agda} が適用できる。
<!--/-->

```agda
    go (inr (inl e))   =
      inclusion-coded α' κ (λ z z∈a → subst (λ w → z ∈ᵗ w) e z∈a)
```

<!--en-->
If `κ`{.Agda} belongs to `a`{.Agda}, we are in the case that `some-γ`{.Agda} handles.
<!--zh-->
若 `κ`{.Agda} 属于 `a`{.Agda}，我们就处在 `some-γ`{.Agda} 处理的情形。
<!--ja-->
`κ`{.Agda} が `a`{.Agda} に属するなら、`some-γ`{.Agda} が扱う場合になる。
<!--/-->

```agda
    go (inr (inr κ∈a)) = some-γ κ∈a
```

<!--en-->
## Recap

Every ordinal below the successor cardinal of `κ`{.Agda} injects into `κ`{.Agda} (`below-succ-injects`{.Agda}). The proof is a membership induction in which the trichotomy of ordinals splits the step. When `α`{.Agda} belongs to `κ`{.Agda} or equals it, an inclusion is coded as an injection. When `κ`{.Agda} belongs to `α`{.Agda}, the minimality of the successor cardinal shows that `α'`{.Agda} is not a cardinal, a case distinction on `Ex`{.Agda} gives a smaller target, and composition of coded injections finishes. Null resizing is used twice. Directly, it supplies the case distinction on `Ex`{.Agda} through `byCases`{.Agda}. Indirectly, it is passed to the chapter on the composition of injections, whose constructions separate new graphs from a bounding set, a step for which `L` needs it.
<!--zh-->
## 小结

后继基数之下的每个序数都单射到 `κ`{.Agda} 中 (`below-succ-injects`{.Agda})。证明是一次成员关系归纳，其步骤由序数的三分律拆开。当 `α`{.Agda} 属于 `κ`{.Agda} 或与之相等时，一个包含关系被编码成单射。当 `κ`{.Agda} 属于 `α`{.Agda} 时，后继基数的极小性说明 `α'`{.Agda} 不是基数，对 `Ex`{.Agda} 的分情形给出更小的目标，再用编码单射的复合收尾。零化命题降级被使用了两次。直接使用时，它经由 `byCases`{.Agda} 提供对 `Ex`{.Agda} 的分情形。间接使用时，它被传给关于单射复合的那一章，那里的构造从一个界集中分离出新的图，而 `L` 中的这一步需要它。
<!--ja-->
## まとめ

後続基数より小さいどの順序数も `κ`{.Agda} へ単射する (`below-succ-injects`{.Agda})。証明は帰属に関する帰納法であり、順序数の三分律がそのステップを分ける。`α`{.Agda} が `κ`{.Agda} に属するか等しいときは、包含が単射として符号化される。`κ`{.Agda} が `α`{.Agda} に属するときは、後続基数の極小性により `α'`{.Agda} が基数でないことが分かり、`Ex`{.Agda} についての場合分けがより小さな行き先を与え、符号化された単射の合成が仕上げる。零化命題リサイズは二度使われる。直接には、`byCases`{.Agda} を通して `Ex`{.Agda} についての場合分けを与える。間接には、単射の合成の章に渡される。その章の構成は有界な集合から新しいグラフを分出するが、`L` でのこの手順にそれが必要だからである。
<!--/-->
