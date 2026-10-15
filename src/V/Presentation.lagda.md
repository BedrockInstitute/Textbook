```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Canonical presentations
<!--zh-->
# 典范表示
<!--ja-->
# 標準的な表示
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing; isEssSmall )
```

<!--en-->
This chapter shows that every set of `V♯`{.Agda} is small: its type of members is equivalent to a type of universe level `ℓ`{.Agda}. Each set thus has a canonical presentation `⟪_⟫`{.Agda}, embedded in the hierarchy by `⟪_⟫↪`{.Agda}, and a small form `_∈ₛ_`{.Agda} of membership. The characteristic map of a set codes membership through the small truth values of the bisimulation `_~_`{.Agda}, and only these codes need a small type; membership itself is small with no assumption (`∈-small`{.Agda}). The presentations are sheaves, and a member that is the unique one satisfying a condition valued in null propositions can be extracted from a sheaf existential. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
本章证明 `V♯`{.Agda} 的每个集合都是小的：其元素类型等价于宇宙等级 `ℓ`{.Agda} 的类型。于是每个集合有一个典范的呈现 `⟪_⟫`{.Agda}，并经 `⟪_⟫↪`{.Agda} 嵌入累积层级，同时有成员关系的小版本 `_∈ₛ_`{.Agda}。集合的特征映射经由互模拟 `_~_`{.Agda} 的小真值为成员关系编码，只有这些编码需要一个小类型；成员关系本身无需假设就是小的 (`∈-small`{.Agda})。这些呈现是[层]{.term-ref #sheaf}；若某个取值于零化命题的条件恰有唯一的元素满足，则可由层化存在量化提取出该元素。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
本章は `V♯`{.Agda} のすべての集合が小さいこと、すなわち要素の型が宇宙レベル `ℓ`{.Agda} の型と同値であることを示す。これにより各集合は正準な提示 `⟪_⟫`{.Agda} をもち、`⟪_⟫↪`{.Agda} によって累積階層へ埋め込まれ、帰属関係の小さい版 `_∈ₛ_`{.Agda} も得られる。集合の特性写像は双模倣 `_~_`{.Agda} の小さな真理値を通して帰属関係を符号化し、小さな型を必要とするのはこの符号だけである。帰属関係そのものは仮定なしに小さい (`∈-small`{.Agda})。提示は層であり、零化命題に値をとる条件を満たす要素が一意に定まるとき、層化存在量化からその要素を取り出せる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module V.Presentation {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isSheaf; sepSheaf; isSheafΠ; isSheafΣnull; isSheaf→null
        ; isSheafHProp♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; absurd♯; extract )
open import Base.Resizing using ( isPropIsEssSmall; module Encoding )
open import Base.InternalClassical using ( hasSize; ∥∥♯-small; ¬¬→∥∥♯₀ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; glue; glue-β; sep; trunc; _∈_; 𝒮̃ᵥ; elimProp; Path♯; nullPath
        ; Mem; isProp∈ᵗ; _~_; ≡→~; ~→≡; ∈-small )
```

<!--en-->
## The type of members

A set `v : V♯`{.Agda} comes with the type `Mem v`{.Agda} of its members, the dependent pairs of an element `z` and a proof that `z` belongs to `v`. The elements of `V♯`{.Agda} live in `Type (ℓ-suc ℓ)`{.Agda}, so `Mem v`{.Agda} does too, while a set built by `sett`{.Agda} is indexed by a type at level `ℓ`{.Agda}. The question is whether the members of every set can nevertheless be indexed at level `ℓ`{.Agda}. Membership is not index-based. By the definition of `_∈_`{.Agda}, a member of `sett X ix`{.Agda} is only a sheaf existential of an index, so a member need not be equal to any particular `ix a`{.Agda}. We first collect what membership gives for free. In the structure `𝒮̃ᵥ`{.Agda} it is a null proposition, and `z ∈ᵗ v`{.Agda} denotes its underlying type.
<!--zh-->
## 元素类型

集合 `v : V♯`{.Agda} 带有它的元素类型 `Mem v`{.Agda}，即由元素 `z` 与 `z` 属于 `v` 的证明构成的依值对。`V♯`{.Agda} 的元素位于 `Type (ℓ-suc ℓ)`{.Agda}，所以 `Mem v`{.Agda} 也是如此；而由 `sett`{.Agda} 构造的集合以等级 `ℓ`{.Agda} 的类型为指标。问题是：每个集合的元素是否仍可在等级 `ℓ`{.Agda} 上编号。成员关系并不基于指标。按 `_∈_`{.Agda} 的定义，`sett X ix`{.Agda} 的元素只是一个指标的层化存在量化，所以元素未必等于某个具体的 `ix a`{.Agda}。我们先收集成员关系免费给出的东西。在结构 `𝒮̃ᵥ`{.Agda} 中，它是零化命题，`z ∈ᵗ v`{.Agda} 记它的底层类型。
<!--ja-->
## 要素の型

集合 `v : V♯`{.Agda} には、その要素の型 `Mem v`{.Agda} が伴う。これは、要素 `z` と `z` が `v` に属する証明との依存対である。`V♯`{.Agda} の要素は `Type (ℓ-suc ℓ)`{.Agda} に住むので `Mem v`{.Agda} もそうであるが、`sett`{.Agda} で作られる集合はレベル `ℓ`{.Agda} の型で添字づけられている。問いは、すべての集合の要素が、それでもレベル `ℓ`{.Agda} で添字づけられるかどうかである。帰属関係は添字に基づくものではない。`_∈_`{.Agda} の定義によれば `sett X ix`{.Agda} の要素は添字の層化存在量化にすぎず、要素が特定の `ix a`{.Agda} に等しいとは限らない。そこでまず、帰属関係が無償で与えるものを集める。構造 `𝒮̃ᵥ`{.Agda} では帰属関係は零化命題であり、`z ∈ᵗ v`{.Agda} はその基礎型を表す。
<!--/-->

```agda
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The arguments below compare types by equivalence. From the Cubical library we take the fibre of a function, composition and inversion of equivalences, the equivalence induced on the codomain of a dependent function type, the equivalence of two propositions from implications in both directions, and the two round-trip laws of an equivalence. We also use that functions into a set form a set, and `funExt⁻`{.Agda}, which reads a path between functions pointwise.
<!--zh-->
下面的论证通过等价来比较类型。我们从 Cubical 库取用：函数的纤维、等价的复合与求逆、依值函数类型在值域上诱导的等价、由两个方向的蕴涵得到的两个命题之间的等价，以及等价的两条往返律。我们还用到：值在集合中的函数构成集合，以及逐点读取函数之间路径的 `funExt⁻`{.Agda}。
<!--ja-->
以下の議論は型を同値によって比較する。Cubical ライブラリから、関数のファイバー、同値の合成と逆、依存関数型の値域に誘導される同値、両方向の含意から得られる二つの命題の間の同値、そして同値の二つの往復則を用いる。さらに、集合への関数が集合をなすことと、関数の間の経路を各点で読む `funExt⁻`{.Agda} も用いる。
<!--/-->

```agda
open import Cubical.Foundations.Prelude using ( funExt⁻ )
open import Cubical.Foundations.Equiv
  using ( fiber; compEquiv; invEquiv; equivΠCod; propBiimpl→Equiv; secEq; retEq )
open import Cubical.Foundations.HLevels using ( isSetΠ )
```

<!--en-->
Three further facts serve sheaves and sums. If a map becomes an equivalence after composition with an equivalence, it is itself an equivalence, which transfers the sheaf condition along an equivalence. An equivalence of the second components of a Σ type induces an equivalence of the Σ types. The total space of the fibres of a function is equivalent to its domain.
<!--zh-->
另有三条事实服务于[层]{.term-ref #sheaf}与和类型。若一个映射与某个等价复合后成为等价，则它本身是等价，[层]{.term-ref #sheaf}的条件正是借此沿等价传递。Σ 类型第二分量上的等价诱导 Σ 类型之间的等价。函数各纤维的全空间等价于它的定义域。
<!--ja-->
さらに三つの事実が層と和に使われる。ある写像が同値との合成の後で同値になるなら、その写像自身も同値であり、これによって層の条件が同値に沿って移される。Σ 型の第二成分の上の同値は、Σ 型の間の同値を誘導する。関数のファイバー全体の全空間は、その定義域と同値である。
<!--/-->

```agda
open import Cubical.Foundations.Equiv.Properties using ( isEquiv[equivFunA≃B∘f]→isEquiv[f] )
open import Cubical.Data.Sigma using ( Σ-cong-equiv-snd )
open import Cubical.Functions.Fibration using ( totalEquiv )
```

<!--en-->
**Lemma** (`isSheaf≃`{.Agda}) A type equivalent to a sheaf is a sheaf. For an irrefutable `P`{.Agda}, the constant map on `X`{.Agda}, followed by the equivalence applied pointwise, is the equivalence followed by the constant map on `Y`{.Agda}. The latter is an equivalence because `Y`{.Agda} is a sheaf, and a map that becomes an equivalence after composition with an equivalence is itself an equivalence.
<!--zh-->
**引理** (`isSheaf≃`{.Agda}) 等价于[层]{.term-ref #sheaf}的类型是[层]{.term-ref #sheaf}。对不可反驳的 `P`{.Agda}，`X`{.Agda} 上的常值映射再逐点作用等价，等于先作用等价再取 `Y`{.Agda} 上的常值映射。后者是等价，因为 `Y`{.Agda} 是[层]{.term-ref #sheaf}；而与等价复合后成为等价的映射本身就是等价。
<!--ja-->
**補題** (`isSheaf≃`{.Agda}) 層と同値な型は層である。反論不能な `P`{.Agda} に対し、`X`{.Agda} 上の定値写像に同値を各点で作用させたものは、同値を作用させてから `Y`{.Agda} 上の定値写像を取ったものに等しい。この二つ目の合成は `Y`{.Agda} が層なので同値であり、同値との合成が同値になる写像はそれ自身が同値である。
<!--/-->

```agda
isSheaf≃ : ∀ {ℓx ℓy} {X : Type ℓx} {Y : Type ℓy} → X ≃ Y → isSheaf ℓ Y → isSheaf ℓ X
isSheaf≃ e sY P d =
  isEquiv[equivFunA≃B∘f]→isEquiv[f] (λ x _ → x) (equivΠCod λ _ → e) (compEquiv e (_ , sY P d) .snd)
```

<!--en-->
**Lemma** (`isSheafMem`{.Agda}) The type of members of a set is a sheaf. Given an irrefutable `P`{.Agda} and a family of members over `⟨ P ⟩`{.Agda}, we must produce one member that agrees with each of them. The gluing constructor `glue`{.Agda} of `V♯`{.Agda} glues the underlying elements, and the result is again a member of `a`{.Agda}, because membership in `a`{.Agda} is a null proposition and holds as soon as it holds under every proof of the irrefutable hypothesis.
<!--zh-->
**引理** (`isSheafMem`{.Agda}) 集合的元素类型是[层]{.term-ref #sheaf}。给定不可反驳的 `P`{.Agda} 与 `⟨ P ⟩`{.Agda} 上的一族元素，我们必须产生一个与每个元素相合的元素。`V♯`{.Agda} 的粘合构造子 `glue`{.Agda} 粘合[底层]{.gloss}的元素，而结果仍是 `a`{.Agda} 的元素，因为 `a`{.Agda} 的成员关系命题是零化命题，只要在不可反驳的假设的每个证明之下成立就成立。
<!--ja-->
**補題** (`isSheafMem`{.Agda}) 集合の要素の型は層である。反論不能な `P`{.Agda} と `⟨ P ⟩`{.Agda} 上の要素の族が与えられたとき、それぞれに一致する一つの要素を作らなければならない。`V♯`{.Agda} の貼り合わせの構成子 `glue`{.Agda} が基礎となる元を貼り合わせ、結果は再び `a`{.Agda} の要素である。`a`{.Agda} への帰属は零化命題であり、反論不能な仮定の各証明のもとで成り立てば成り立つからである。
<!--/-->

```agda
isSheafMem : (a : V♯) → isSheaf ℓ (Mem a)
```

<!--en-->
**Proof** The constant map is shown to be an equivalence by an isomorphism whose inverse is gluing. The four components are defined in the `where` block.
<!--zh-->
**证明** 常值映射是等价，这由一个以粘合为逆的同构给出。四个组成部分在 `where` 块中定义。
<!--ja-->
**証明** 定値写像が同値であることは、逆が貼り合わせである同型によって示される。四つの構成要素は `where` ブロックで定義される。
<!--/-->

```agda
isSheafMem a P d = isoToEquiv (iso (λ w _ → w) glueM sec ret) .snd
  where
```

<!--en-->
The glued element is `glue P d (λ p → k p .fst)`{.Agda}. Its proof of membership is the nullness of membership in `a`{.Agda}, applied to the family of proofs that come with the members `k p`{.Agda}, each transported along `glue-β`{.Agda}.
<!--zh-->
粘合得到的元素是 `glue P d (λ p → k p .fst)`{.Agda}。它属于 `a`{.Agda} 的成员关系证明，是把 `a`{.Agda} 的成员关系的零化性应用到各个元素 `k p`{.Agda} 所带证明的一族上，每个证明都沿 `glue-β`{.Agda} 传输。
<!--ja-->
貼り合わせた元は `glue P d (λ p → k p .fst)`{.Agda} である。それが `a`{.Agda} に属する証明は、`a`{.Agda} への帰属の零化性を、各要素 `k p`{.Agda} に付随する証明の族に適用したものであり、各証明は `glue-β`{.Agda} に沿って輸送される。
<!--/-->

```agda
  glueM : (⟨ P ⟩ → Mem a) → Mem a
  glueM k = glue P d (λ p → k p .fst)
          , (glue P d (λ p → k p .fst) ∈ a) .snd P d
              λ p → subst (_∈ᵗ a) (sym (glue-β P d (λ p → k p .fst) p)) (k p .snd)
```

<!--en-->
Gluing a family and then restricting to a proof `p`{.Agda} returns the member `k p`{.Agda}. Membership is a proposition, so `Σ≡Prop`{.Agda} reduces the equation to the first components, where `glue-β`{.Agda} applies.
<!--zh-->
先粘合一族元素再限制到证明 `p`{.Agda}，得回元素 `k p`{.Agda}。成员关系命题是命题，所以 `Σ≡Prop`{.Agda} 把等式化为第一分量上的等式，而在那里 `glue-β`{.Agda} 适用。
<!--ja-->
族を貼り合わせてから証明 `p`{.Agda} に制限すると、要素 `k p`{.Agda} に戻る。帰属は命題なので、`Σ≡Prop`{.Agda} が等式を第一成分の等式に帰着させ、そこで `glue-β`{.Agda} が使える。
<!--/-->

```agda
  sec : (k : ⟨ P ⟩ → Mem a) → (λ _ → glueM k) ≡ k
  sec k = funExt λ p → Σ≡Prop (λ z → isProp∈ᵗ z a) (glue-β P d (λ p → k p .fst) p)
```

<!--en-->
Conversely, gluing the constant family at a member `w`{.Agda} returns `w`{.Agda}. The first components agree under the irrefutable hypothesis, by `glue-β`{.Agda}, and elements of `V♯`{.Agda} that agree under an irrefutable hypothesis are equal by the separation constructor `sep`{.Agda}.
<!--zh-->
反过来，在元素 `w`{.Agda} 处粘合常值族，得回 `w`{.Agda}。两个第一分量在不可反驳的假设之下由 `glue-β`{.Agda} 相合，而在不可反驳的假设之下相合的 `V♯`{.Agda} 的元素由分离构造子 `sep`{.Agda} 相等。
<!--ja-->
逆に、要素 `w`{.Agda} での定値の族を貼り合わせると `w`{.Agda} に戻る。第一成分は反論不能な仮定のもとで `glue-β`{.Agda} によって一致し、反論不能な仮定のもとで一致する `V♯`{.Agda} の元は分離の構成子 `sep`{.Agda} によって等しい。
<!--/-->

```agda
  ret : (w : Mem a) → glueM (λ _ → w) ≡ w
  ret w = Σ≡Prop (λ z → isProp∈ᵗ z a)
    (sep P d (glue P d (λ _ → w .fst)) (w .fst) (glue-β P d (λ _ → w .fst)))
```

<!--en-->
## Members of a glued set

A set `glue P d h`{.Agda} is glued from a family `h`{.Agda} of sets over an irrefutable proposition `P`{.Agda}. By the clause of `_∈_`{.Agda} for `glue`{.Agda}, an element belongs to the glued set exactly when it belongs to `h p`{.Agda} under every proof `p`{.Agda}. A member of the glued set is therefore a family of members, one of each `h p`{.Agda}, glued together. The module below fixes the data `P`{.Agda}, `d`{.Agda} and `h`{.Agda}.
<!--zh-->
## 粘合集合的元素

集合 `glue P d h`{.Agda} 由不可反驳命题 `P`{.Agda} 上的一族集合 `h`{.Agda} 粘合而成。按 `_∈_`{.Agda} 对 `glue`{.Agda} 的子句，一个元素属于粘合集合，恰当它在每个证明 `p`{.Agda} 之下都属于 `h p`{.Agda}。因此粘合集合的元素就是一族元素，各取自一个 `h p`{.Agda}，并被粘合在一起。下面的模块固定数据 `P`{.Agda}、`d`{.Agda} 与 `h`{.Agda}。
<!--ja-->
## 貼り合わせた集合の要素

集合 `glue P d h`{.Agda} は、反論不能な命題 `P`{.Agda} 上の集合の族 `h`{.Agda} を貼り合わせたものである。`_∈_`{.Agda} の `glue`{.Agda} についての節により、要素が貼り合わせた集合に属することは、各証明 `p`{.Agda} のもとでそれが `h p`{.Agda} に属することにほかならない。したがって貼り合わせた集合の要素は、各 `h p`{.Agda} から一つずつ取った要素の族を貼り合わせたものである。次のモジュールはデータ `P`{.Agda}、`d`{.Agda}、`h`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`glueMemIso`{.Agda}) The members of a glued set correspond to the families of members of its parts.
<!--zh-->
**构造** (`glueMemIso`{.Agda}) 粘合集合的元素对应于其各部分的元素族。
<!--ja-->
**構成** (`glueMemIso`{.Agda}) 貼り合わせた集合の要素は、その各部分の要素の族に対応する。
<!--/-->

```agda
  glueMemIso : Iso (Mem (glue P d h)) ((p : ⟨ P ⟩) → Mem (h p))
```

<!--en-->
**Proof** The isomorphism is assembled from four maps, defined in the `where` block.
<!--zh-->
**证明** 同构由四个映射装配而成，它们在 `where` 块中定义。
<!--ja-->
**証明** 同型は四つの写像から組み立てられ、それらは `where` ブロックで定義される。
<!--/-->

```agda
  glueMemIso = iso to from sec ret
    where
```

<!--en-->
A member of the glued set gives, at each `p`{.Agda}, the same element together with the `p`{.Agda}-component of its membership proof.
<!--zh-->
粘合集合的一个元素在每个 `p`{.Agda} 处给出同一个元素，并配上它的成员关系证明的 `p`{.Agda} 分量。
<!--ja-->
貼り合わせた集合の要素は、各 `p`{.Agda} で同じ元と、その帰属の証明の `p`{.Agda} 成分の対を与える。
<!--/-->

```agda
    to : Mem (glue P d h) → (p : ⟨ P ⟩) → Mem (h p)
    to w p = w .fst , w .snd p
```

<!--en-->
In the other direction a family of members is glued, and the glued element belongs to the glued set under each `p`{.Agda}, because `glue-β`{.Agda} identifies it with the element of `t p`{.Agda}, along which the membership proof of `t p`{.Agda} is transported.
<!--zh-->
反方向则粘合一族元素：粘合得到的元素在每个 `p`{.Agda} 下属于粘合集合，因为 `glue-β`{.Agda} 把它与 `t p`{.Agda} 的元素等同，`t p`{.Agda} 的成员关系证明沿此等同传输。
<!--ja-->
逆向きには要素の族が貼り合わせられる。貼り合わせた元は、各 `p`{.Agda} のもとで貼り合わせた集合に属する。`glue-β`{.Agda} がそれを `t p`{.Agda} の元と同一視し、`t p`{.Agda} の帰属の証明がこの同一視に沿って輸送されるからである。
<!--/-->

```agda
    from : ((p : ⟨ P ⟩) → Mem (h p)) → Mem (glue P d h)
    from t = glue P d (λ p → t p .fst)
           , λ p → subst (_∈ᵗ h p) (sym (glue-β P d (λ p → t p .fst) p)) (t p .snd)
```

<!--en-->
Starting from a family, gluing and then restricting returns the family: at each `p`{.Agda} the first components agree by `glue-β`{.Agda}, and membership is a proposition.
<!--zh-->
从一族元素出发，先粘合再限制，得回这一族：在每个 `p`{.Agda} 处，第一分量由 `glue-β`{.Agda} 相合，而成员关系命题是命题。
<!--ja-->
要素の族から出発して、貼り合わせてから制限すると、もとの族に戻る。各 `p`{.Agda} で第一成分は `glue-β`{.Agda} によって一致し、帰属は命題である。
<!--/-->

```agda
    sec : (t : (p : ⟨ P ⟩) → Mem (h p)) → to (from t) ≡ t
    sec t = funExt λ p → Σ≡Prop (λ z → isProp∈ᵗ z (h p)) (glue-β P d (λ p → t p .fst) p)
```

<!--en-->
Starting from a member, restricting and then gluing returns the member: the first components agree under the irrefutable hypothesis by `glue-β`{.Agda}, and are equal by `sep`{.Agda}.
<!--zh-->
从一个元素出发，先限制再粘合，得回这个元素：第一分量在不可反驳的假设之下由 `glue-β`{.Agda} 相合，因而由 `sep`{.Agda} 相等。
<!--ja-->
要素から出発して、制限してから貼り合わせると、その要素に戻る。第一成分は反論不能な仮定のもとで `glue-β`{.Agda} によって一致し、したがって `sep`{.Agda} によって等しい。
<!--/-->

```agda
    ret : (w : Mem (glue P d h)) → from (to w) ≡ w
    ret w = Σ≡Prop (λ z → isProp∈ᵗ z (glue P d h))
      (sep P d (glue P d (λ _ → w .fst)) (w .fst) (glue-β P d (λ _ → w .fst)))
```

<!--en-->
**Lemma** (`glueSmall`{.Agda}) If every set of the family has an essentially small type of members, so has the glued set. The small candidate is the product over `⟨ P ⟩`{.Agda}, a type at level `ℓ`{.Agda}, of the small types of the parts. The equivalence composes the equivalences of the factors with the inverse of the isomorphism `glueMemIso`{.Agda}.
<!--zh-->
**引理** (`glueSmall`{.Agda}) 若这一族中每个集合的元素类型都本质上是小的，则粘合集合的元素类型也是如此。小的候选类型是各部分的小类型沿 `⟨ P ⟩`{.Agda} 取的积，它位于等级 `ℓ`{.Agda}。所需的等价由各因子的等价与同构 `glueMemIso`{.Agda} 的逆复合而成。
<!--ja-->
**補題** (`glueSmall`{.Agda}) 族のどの集合も要素の型が本質的に小さいなら、貼り合わせた集合もそうである。小さな候補は、各部分の小さな型の `⟨ P ⟩`{.Agda} 上の積であり、これはレベル `ℓ`{.Agda} の型である。同値は、各因子の同値と同型 `glueMemIso`{.Agda} の逆を合成して得られる。
<!--/-->

```agda
  glueSmall : ((p : ⟨ P ⟩) → isEssSmall (Mem (h p))) → isEssSmall (Mem (glue P d h))
  glueSmall ih = ((p : ⟨ P ⟩) → ih p .fst)
               , compEquiv (equivΠCod λ p → ih p .snd) (invEquiv (isoToEquiv glueMemIso))
```

</div>
</details>

<!--en-->
## Members of a presented set

A set `sett X ix`{.Agda} is presented by an index type `X`{.Agda} at level `ℓ`{.Agda} and an indexing map. The idea is to describe a member by what it says about each index: for an index `a`{.Agda}, the truth value of `ix a ~ w`{.Agda} in the bisimulation `_~_`{.Agda}, which is a small truth value, an element of [Ω♯](Base.DoubleNegationSheaf.html#Ω♯){.Agda} at level `ℓ`{.Agda}. The type of small truth values itself lives one level above `ℓ`{.Agda}, so this coding needs the assumption. [Ω♯-resizing]{.term-ref #omega-not-not-resizing} supplies a type `Ω`{.Agda} at level `ℓ`{.Agda} equivalent to it, with the coding maps `code`{.Agda} and `decode`{.Agda}, and opening `Encoding`{.Agda} at `Ω♯r`{.Agda} brings them into scope.
<!--zh-->
## 呈现集合的元素

集合 `sett X ix`{.Agda} 由等级 `ℓ`{.Agda} 的指标类型 `X`{.Agda} 和一个指标映射呈现。思路是用一个元素对每个指标所说的话来描述它：对指标 `a`{.Agda}，取互模拟 `_~_`{.Agda} 中 `ix a ~ w`{.Agda} 的真值，它是小真值，即等级 `ℓ`{.Agda} 上的 [Ω♯](Base.DoubleNegationSheaf.html#Ω♯){.Agda} 的元素。小真值的类型本身位于 `ℓ`{.Agda} 之上一级，所以这一编码需要那条假设。[Ω♯ 降级]{.term-ref #omega-not-not-resizing}提供等级 `ℓ`{.Agda} 上与之等价的类型 `Ω`{.Agda}，以及编码映射 `code`{.Agda} 与 `decode`{.Agda}；在 `Ω♯r`{.Agda} 处打开 `Encoding`{.Agda} 就把它们引入作用域。
<!--ja-->
## 提示された集合の要素

集合 `sett X ix`{.Agda} は、レベル `ℓ`{.Agda} の添字の型 `X`{.Agda} と添字づけの写像によって提示される。考え方は、要素を、各添字について何を述べるかで記述することである。添字 `a`{.Agda} に対して、双模倣 `_~_`{.Agda} における `ix a ~ w`{.Agda} の真理値を取る。これは小さな真理値、すなわちレベル `ℓ`{.Agda} の [Ω♯](Base.DoubleNegationSheaf.html#Ω♯){.Agda} の元である。小さな真理値の型自身は `ℓ`{.Agda} の一つ上のレベルにあるので、この符号化には仮定が必要になる。[Ω♯ リサイズ]{.term-ref #omega-not-not-resizing}は、それと同値なレベル `ℓ`{.Agda} の型 `Ω`{.Agda} と、符号化の写像 `code`{.Agda} および `decode`{.Agda} を与える。`Ω♯r`{.Agda} で `Encoding`{.Agda} を開けば、それらが使えるようになる。
<!--/-->

```agda
open Encoding Ω♯r
```

<!--en-->
**Lemma** (`isSheafΩ`{.Agda}) The coding type is a sheaf. The null propositions at level `ℓ`{.Agda} form a sheaf (`isSheafHProp♯`{.Agda}), and the equivalence `Ω♯r .snd`{.Agda} between `Ω`{.Agda} and them carries the sheaf condition back by `isSheaf≃`{.Agda}.
<!--zh-->
**引理** (`isSheafΩ`{.Agda}) 编码类型是[层]{.term-ref #sheaf}。等级 `ℓ`{.Agda} 上的零化命题构成[层]{.term-ref #sheaf} (`isSheafHProp♯`{.Agda})，而 `Ω`{.Agda} 与它们之间的等价 `Ω♯r .snd`{.Agda} 经 `isSheaf≃`{.Agda} 把[层]{.term-ref #sheaf}的条件传回 `Ω`{.Agda}。
<!--ja-->
**補題** (`isSheafΩ`{.Agda}) 符号化の型は層である。レベル `ℓ`{.Agda} の零化命題は層をなし (`isSheafHProp♯`{.Agda})、`Ω`{.Agda} とそれらの間の同値 `Ω♯r .snd`{.Agda} が、`isSheaf≃`{.Agda} によって層の条件を `Ω`{.Agda} へ戻す。
<!--/-->

```agda
private
  isSheafΩ : isSheaf ℓ Ω
  isSheafΩ = isSheaf≃ (Ω♯r .snd) (isSheafHProp♯ {ℓ} {ℓ})
```

<!--en-->
The module below fixes a presentation: an index type `X`{.Agda} and an indexing map `ix`{.Agda}. Its helpers are private.
<!--zh-->
下面的模块固定一个呈现：指标类型 `X`{.Agda} 与指标映射 `ix`{.Agda}。它的辅助定义都是私有的。
<!--ja-->
次のモジュールは提示を一つ固定する。添字の型 `X`{.Agda} と添字づけの写像 `ix`{.Agda} である。その補助定義はすべて私的である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (X : Type ℓ) (ix : X → V♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We abbreviate the presented set by `v`{.Agda}.
<!--zh-->
我们把这个呈现的集合简记为 `v`{.Agda}。
<!--ja-->
提示された集合を `v`{.Agda} と略記する。
<!--/-->

```agda
  private
    v : V♯
    v = sett X ix
```

<!--en-->
**Construction** (`χ`{.Agda}) A member `w`{.Agda} of `v`{.Agda} is described by its characteristic function. At an index `a`{.Agda} it records the code of the truth value of `ix a ~ w .fst`{.Agda}, that is, of the statement that the element named by `a`{.Agda} is bisimilar to the member.
<!--zh-->
**构造** (`χ`{.Agda}) `v`{.Agda} 的元素 `w`{.Agda} 由它的特征函数描述。在指标 `a`{.Agda} 处，它记录 `ix a ~ w .fst`{.Agda} 的真值的编码，也就是「`a`{.Agda} 所命名的元素与该元素互模拟」这一陈述的编码。
<!--ja-->
**構成** (`χ`{.Agda}) `v`{.Agda} の要素 `w`{.Agda} は、その特性関数によって記述される。添字 `a`{.Agda} では、`ix a ~ w .fst`{.Agda} の真理値の符号、すなわち「`a`{.Agda} が名指す元とその要素が双模倣である」という主張の符号を記録する。
<!--/-->

```agda
    χ : Mem v → X → Ω
    χ w a = code (ix a ~ w .fst)
```

<!--en-->
**Lemma** (`χ-inj`{.Agda}) The characteristic function determines the member: from `χ w ≡ χ w'`{.Agda} it follows that `w ≡ w'`{.Agda}.
<!--zh-->
**引理** (`χ-inj`{.Agda}) 特征函数决定元素：由 `χ w ≡ χ w'`{.Agda} 得出 `w ≡ w'`{.Agda}。
<!--ja-->
**補題** (`χ-inj`{.Agda}) 特性関数は要素を決定する。`χ w ≡ χ w'`{.Agda} から `w ≡ w'`{.Agda} が従う。
<!--/-->

```agda
    χ-inj : (w w' : Mem v) → χ w ≡ χ w' → w ≡ w'
```

<!--en-->
**Proof** Membership is a proposition, so by `Σ≡Prop`{.Agda} it suffices to equate the underlying elements. That goal is a path in `V♯`{.Agda}, a null proposition by `nullPath`{.Agda}, so `rec♯`{.Agda} lets us use the membership of `w`{.Agda} in the form of an actual index.
<!--zh-->
**证明** 成员关系命题是命题，所以由 `Σ≡Prop`{.Agda}，只需等同[底层]{.gloss}的元素。这个目标是 `V♯`{.Agda} 中的路径，由 `nullPath`{.Agda} 它是零化命题，所以 `rec♯`{.Agda} 允许我们以一个实际指标的形式使用 `w`{.Agda} 的成员关系。
<!--ja-->
**証明** 帰属は命題なので、`Σ≡Prop`{.Agda} により基礎となる元を等しくすれば足りる。この目標は `V♯`{.Agda} の経路であり、`nullPath`{.Agda} によって零化命題なので、`rec♯`{.Agda} により `w`{.Agda} の帰属を実際の添字の形で使える。
<!--/-->

```agda
    χ-inj w w' q = Σ≡Prop (λ u → isProp∈ᵗ u v)
      (rec♯ (Path♯ (w .fst) (w' .fst)) (nullPath _ _) same (w .snd))
      where
```

<!--en-->
Let `a`{.Agda} be an index with `p : ix a ≡ w .fst`{.Agda}. Then `ix a`{.Agda} is bisimilar to `w .fst`{.Agda}, hence by `eq`{.Agda} to `w' .fst`{.Agda}, and `~→≡`{.Agda} turns the second bisimilarity into a path `ix a ≡ w' .fst`{.Agda}. Composing with the reverse of `p`{.Agda} gives the path from `w .fst`{.Agda} to `w' .fst`{.Agda}.
<!--zh-->
设 `a`{.Agda} 为一个指标，带有 `p : ix a ≡ w .fst`{.Agda}。于是 `ix a`{.Agda} 与 `w .fst`{.Agda} 互模拟，由 `eq`{.Agda} 也与 `w' .fst`{.Agda} 互模拟，而 `~→≡`{.Agda} 把后一个互模拟变成路径 `ix a ≡ w' .fst`{.Agda}。再与 `p`{.Agda} 的反向路径复合，就得到从 `w .fst`{.Agda} 到 `w' .fst`{.Agda} 的路径。
<!--ja-->
`a`{.Agda} を `p : ix a ≡ w .fst`{.Agda} をもつ添字とする。このとき `ix a`{.Agda} は `w .fst`{.Agda} と双模倣であり、`eq`{.Agda} により `w' .fst`{.Agda} とも双模倣である。`~→≡`{.Agda} が `w' .fst`{.Agda} との双模倣を経路 `ix a ≡ w' .fst`{.Agda} に変える。`p`{.Agda} の逆と合成すれば、`w .fst`{.Agda} から `w' .fst`{.Agda} への経路が得られる。
<!--/-->

```agda
      same : fiber ix (w .fst) → w .fst ≡ w' .fst
      same (a , p) = sym p ∙ ~→≡ (ix a) (w' .fst) (subst ⟨_⟩♯ eq (≡→~ p))
        where
```

<!--en-->
The truth values `ix a ~ w .fst`{.Agda} and `ix a ~ w' .fst`{.Agda} are equal because their codes agree at `a`{.Agda}, by the hypothesis `q`{.Agda} read pointwise with `funExt⁻`{.Agda}, and decoding a code returns the truth value (`decode-code`{.Agda}).
<!--zh-->
真值 `ix a ~ w .fst`{.Agda} 与 `ix a ~ w' .fst`{.Agda} 相等，因为它们的编码在 `a`{.Agda} 处相合：这是用 `funExt⁻`{.Agda} 逐点读取假设 `q`{.Agda} 得到的，而对编码解码得回原来的真值 (`decode-code`{.Agda})。
<!--ja-->
真理値 `ix a ~ w .fst`{.Agda} と `ix a ~ w' .fst`{.Agda} は等しい。仮定 `q`{.Agda} を `funExt⁻`{.Agda} で各点に読めば二つの符号が `a`{.Agda} で一致し、符号を復号すれば真理値に戻る (`decode-code`{.Agda}) からである。
<!--/-->

```agda
        eq : (ix a ~ w .fst) ≡ (ix a ~ w' .fst)
        eq = sym (decode-code _) ∙ cong decode (funExt⁻ q a) ∙ decode-code _
```

<!--en-->
**Construction** (`Fibₚ`{.Agda}) The fibre of `χ`{.Agda} over a function `c : X → Ω`{.Agda} is a proposition. By `χ-inj`{.Agda}, two points of the fibre have equal members, and `Σ≡Prop`{.Agda} identifies the remaining paths, since `X → Ω`{.Agda} is a set.
<!--zh-->
**构造** (`Fibₚ`{.Agda}) `χ`{.Agda} 在函数 `c : X → Ω`{.Agda} 之上的纤维是命题。由 `χ-inj`{.Agda}，纤维中的两点有相等的元素，而 `Σ≡Prop`{.Agda} 等同其余的路径，因为 `X → Ω`{.Agda} 是集合。
<!--ja-->
**構成** (`Fibₚ`{.Agda}) 関数 `c : X → Ω`{.Agda} 上の `χ`{.Agda} のファイバーは命題である。`χ-inj`{.Agda} により、ファイバーの二点は等しい要素をもち、`X → Ω`{.Agda} が集合なので、残りの経路は `Σ≡Prop`{.Agda} が同一視する。
<!--/-->

```agda
    Fibₚ : (X → Ω) → hProp (ℓ-suc ℓ)
    Fibₚ c = fiber χ c , λ u u' →
      Σ≡Prop (λ _ → isSetΠ (λ _ → isSetΩ) _ _) (χ-inj (u .fst) (u' .fst) (u .snd ∙ sym (u' .snd)))
```

<!--en-->
**Lemma** (`nullFib`{.Agda}) This proposition is null. The type `Mem v`{.Agda} is a sheaf by `isSheafMem`{.Agda}. The condition `χ w ≡ c`{.Agda} is a null proposition, because `X → Ω`{.Agda} is a sheaf (`isSheafΠ`{.Agda} and `isSheafΩ`{.Agda}) and elements of a sheaf that are equal under an irrefutable hypothesis are equal (`sepSheaf`{.Agda}). So the fibre is a sheaf (`isSheafΣnull`{.Agda}), and a proposition that is a sheaf is null (`isSheaf→null`{.Agda}).
<!--zh-->
**引理** (`nullFib`{.Agda}) 这个命题是零化的。类型 `Mem v`{.Agda} 由 `isSheafMem`{.Agda} 是[层]{.term-ref #sheaf}。条件 `χ w ≡ c`{.Agda} 是零化命题，因为 `X → Ω`{.Agda} 是[层]{.term-ref #sheaf} (`isSheafΠ`{.Agda} 与 `isSheafΩ`{.Agda})，而[层]{.term-ref #sheaf}的元素若在不可反驳的假设之下相等，则相等 (`sepSheaf`{.Agda})。于是纤维是[层]{.term-ref #sheaf} (`isSheafΣnull`{.Agda})，而作为[层]{.term-ref #sheaf}的命题是零化的 (`isSheaf→null`{.Agda})。
<!--ja-->
**補題** (`nullFib`{.Agda}) この命題は零化的である。型 `Mem v`{.Agda} は `isSheafMem`{.Agda} により層である。条件 `χ w ≡ c`{.Agda} は零化命題である。`X → Ω`{.Agda} が層 (`isSheafΠ`{.Agda} と `isSheafΩ`{.Agda}) であり、層の元は反論不能な仮定のもとで等しければ等しい (`sepSheaf`{.Agda}) からである。したがってファイバーは層 (`isSheafΣnull`{.Agda}) であり、層である命題は零化的である (`isSheaf→null`{.Agda})。
<!--/-->

```agda
    nullFib : (c : X → Ω) → isNull ℓ (Fibₚ c)
    nullFib c = isSheaf→null (Fibₚ c)
      (isSheafΣnull (isSheafMem v) (λ w → (χ w ≡ c) , isSetΠ (λ _ → isSetΩ) _ _)
        λ w P d → sepSheaf (isSheafΠ λ _ → isSheafΩ) P d (χ w) c)
```

<!--en-->
**Construction** (`Hit`{.Agda}) The fibre lives one level too high. We compare it with a type at level `ℓ`{.Agda}: the indices whose element has the code `c`{.Agda}. It need not be a proposition, since several indices may name the same element, but its double negation is one, and that is what the comparison uses.
<!--zh-->
**构造** (`Hit`{.Agda}) 纤维位于高一个等级。我们把它与等级 `ℓ`{.Agda} 上的一个类型比较：其元素是所命名元素的编码为 `c`{.Agda} 的指标。它未必是命题，因为几个指标可能命名同一个元素，但它的双重否定是命题，比较用的正是这个双重否定。
<!--ja-->
**構成** (`Hit`{.Agda}) ファイバーは一つ高いレベルにある。これをレベル `ℓ`{.Agda} の型と比べる。その元は、名指す要素の符号が `c`{.Agda} であるような添字である。いくつかの添字が同じ要素を名指しうるので命題とは限らないが、その二重否定は命題であり、比較に使うのはこの二重否定である。
<!--/-->

```agda
    Hit : (X → Ω) → Type ℓ
    Hit c = Σ[ a ∶ X ] (χ (ix a , ∣ a , refl ∣♯) ≡ c)
```

<!--en-->
**Lemma** (`Fib→`{.Agda}) If `c`{.Agda} is the code of a member `w`{.Agda}, then `Hit c`{.Agda} cannot be refuted. Let `k`{.Agda} refute `Hit c`{.Agda}. The membership of `w`{.Agda} is a sheaf existential of an index, and `absurd♯`{.Agda} refutes it by showing that every index `u`{.Agda} yields a hit: its element equals `w .fst`{.Agda}, so its code is `c`{.Agda}.
<!--zh-->
**引理** (`Fib→`{.Agda}) 若 `c`{.Agda} 是元素 `w`{.Agda} 的编码，则 `Hit c`{.Agda} 无法被反驳。设 `k`{.Agda} 驳斥 `Hit c`{.Agda}。`w`{.Agda} 的成员关系是一个指标的层化存在量化，而 `absurd♯`{.Agda} 通过说明每个指标 `u`{.Agda} 都给出一次命中来驳斥它：该指标的元素等于 `w .fst`{.Agda}，所以其编码是 `c`{.Agda}。
<!--ja-->
**補題** (`Fib→`{.Agda}) `c`{.Agda} が要素 `w`{.Agda} の符号なら、`Hit c`{.Agda} は反駁できない。`k`{.Agda} が `Hit c`{.Agda} を反証するとする。`w`{.Agda} の帰属は添字の層化存在量化であり、`absurd♯`{.Agda} は、どの添字 `u`{.Agda} も命中を与えることを示してそれを反証する。その添字の要素は `w .fst`{.Agda} に等しく、したがってその符号は `c`{.Agda} である。
<!--/-->

```agda
    Fib→ : (c : X → Ω) → ⟨ Fibₚ c ⟩ → isIrrefutable (Hit c)
    Fib→ c (w , q) k = absurd♯
      (λ u → k (u .fst , cong (λ z a → code (ix a ~ z)) (u .snd) ∙ q)) (w .snd)
```

<!--en-->
**Lemma** (`Fib←`{.Agda}) Conversely, if `Hit c`{.Agda} cannot be refuted then the fibre is inhabited. The type `Hit c`{.Agda} lies at level `ℓ`{.Agda}, the level of the tests, so `¬¬→∥∥♯₀`{.Agda} turns the hypothesis into a sheaf existential. The fibre is null by `nullFib`{.Agda}, so `rec♯`{.Agda} eliminates the sheaf existential into it: an index with the right code gives the member it names.
<!--zh-->
**引理** (`Fib←`{.Agda}) 反过来，若 `Hit c`{.Agda} 无法被反驳，则纤维有居留元。类型 `Hit c`{.Agda} 位于检验所在的等级 `ℓ`{.Agda}，所以 `¬¬→∥∥♯₀`{.Agda} 把假设变成层化存在量化。由 `nullFib`{.Agda} 纤维是零化的，所以 `rec♯`{.Agda} 把层化存在量化消去到纤维中：编码恰为 `c`{.Agda} 的指标给出它所命名的元素。
<!--ja-->
**補題** (`Fib←`{.Agda}) 逆に、`Hit c`{.Agda} が反駁できないならファイバーは住人をもつ。型 `Hit c`{.Agda} は検査のレベル `ℓ`{.Agda} にあるので、`¬¬→∥∥♯₀`{.Agda} が仮定を層化存在量化に変える。ファイバーは `nullFib`{.Agda} により零化的なので、`rec♯`{.Agda} が層化存在量化をファイバーへ除去する。適切な符号をもつ添字が、それが名指す要素を与える。
<!--/-->

```agda
    Fib← : (c : X → Ω) → isIrrefutable (Hit c) → ⟨ Fibₚ c ⟩
    Fib← c nn = rec♯ (Fibₚ c) (nullFib c)
      (λ u → (ix (u .fst) , ∣ u .fst , refl ∣♯) , u .snd) (¬¬→∥∥♯₀ nn)
```

<!--en-->
**Lemma** (`Fib≃`{.Agda}) The fibre and the double negation of `Hit c`{.Agda} are both propositions and imply each other, so they are equivalent.
<!--zh-->
**引理** (`Fib≃`{.Agda}) 纤维与 `Hit c`{.Agda} 的双重否定都是命题，且互相蕴涵，所以它们等价。
<!--ja-->
**補題** (`Fib≃`{.Agda}) ファイバーと `Hit c`{.Agda} の二重否定はどちらも命題であり、互いに含意するので同値である。
<!--/-->

```agda
    Fib≃ : (c : X → Ω) → ⟨ Fibₚ c ⟩ ≃ isIrrefutable (Hit c)
    Fib≃ c = propBiimpl→Equiv (Fibₚ c .snd) (isProp→ isProp⊥) (Fib→ c) (Fib← c)
```

<!--en-->
**Theorem** (`settSmall`{.Agda}) The type of members of a presented set is essentially small. A member is determined by its code, and the codes that occur are those `c`{.Agda} for which `Hit c`{.Agda} cannot be refuted. This type of pairs lives at level `ℓ`{.Agda}, since `X → Ω`{.Agda} and the double negation of a type at level `ℓ`{.Agda} do. The equivalence composes `Fib≃`{.Agda} on each fibre with `totalEquiv χ`{.Agda}, which identifies the total space of the fibres of `χ`{.Agda} with its domain.
<!--zh-->
**定理** (`settSmall`{.Agda}) 呈现集合的元素类型本质上是小的。元素由它的编码决定，而出现的编码恰是使 `Hit c`{.Agda} 无法被反驳的那些 `c`{.Agda}。这个序对的类型位于等级 `ℓ`{.Agda}，因为 `X → Ω`{.Agda} 以及等级 `ℓ`{.Agda} 上类型的双重否定都在该等级。所需的等价把各纤维上的 `Fib≃`{.Agda} 与 `totalEquiv χ`{.Agda} 复合，后者把 `χ`{.Agda} 的各纤维的全空间与它的定义域等同。
<!--ja-->
**定理** (`settSmall`{.Agda}) 提示された集合の要素の型は本質的に小さい。要素はその符号で決まり、現れる符号は `Hit c`{.Agda} が反駁できないような `c`{.Agda} である。この対の型はレベル `ℓ`{.Agda} にある。`X → Ω`{.Agda} と、レベル `ℓ`{.Agda} の型の二重否定がそのレベルにあるからである。同値は、各ファイバーでの `Fib≃`{.Agda} と `totalEquiv χ`{.Agda} を合成して得られ、`totalEquiv χ`{.Agda} は `χ`{.Agda} のファイバー全体の全空間をその定義域と同一視する。
<!--/-->

```agda
  settSmall : isEssSmall (Mem v)
  settSmall = (Σ[ c ∶ (X → Ω) ] isIrrefutable (Hit c))
            , compEquiv (Σ-cong-equiv-snd λ c → invEquiv (Fib≃ c)) (invEquiv (totalEquiv χ))
```

</div>
</details>

<!--en-->
## The canonical presentation

The two cases are now in place: `settSmall`{.Agda} for a set given by `sett`{.Agda}, and `glueSmall`{.Agda} for a glued set. Every set is one of these up to the path constructors, which an eliminator into propositions does not have to treat. Being essentially small is a proposition, so such an eliminator applies.
<!--zh-->
## 典范的呈现

两种情形现在都已就位：以 `sett`{.Agda} 给出的集合有 `settSmall`{.Agda}，粘合集合有 `glueSmall`{.Agda}。除路径构造子外，每个集合都属于这两种之一，而取值于命题的消去子不必处理路径构造子。本质上是小的这一性质是命题，所以这样的消去子适用。
<!--ja-->
## 正準な提示

二つの場合がこれで揃った。`sett`{.Agda} で与えられる集合には `settSmall`{.Agda}、貼り合わせた集合には `glueSmall`{.Agda} がある。経路の構成子を除けば、すべての集合はこのどちらかであり、命題への除去子は経路の構成子を扱わなくてよい。本質的に小さいことは命題なので、そのような除去子が使える。
<!--/-->

<!--en-->
**Theorem** (`small`{.Agda}) Every set has an essentially small type of members. The proof uses the eliminator `elimProp`{.Agda} of `V♯`{.Agda} into propositions, whose proposition hypothesis is `isPropIsEssSmall`{.Agda}. The case of `sett X ix`{.Agda} is `settSmall`{.Agda}, and the case of `glue P d h`{.Agda}, with induction hypothesis `ih`{.Agda}, is `glueSmall`{.Agda}.
<!--zh-->
**定理** (`small`{.Agda}) 每个集合的元素类型都本质上是小的。证明用 `V♯`{.Agda} 的取值于命题的消去子 `elimProp`{.Agda}，其命题性假设是 `isPropIsEssSmall`{.Agda}。`sett X ix`{.Agda} 的情形是 `settSmall`{.Agda}；`glue P d h`{.Agda} 的情形带归纳假设 `ih`{.Agda}，是 `glueSmall`{.Agda}。
<!--ja-->
**定理** (`small`{.Agda}) すべての集合の要素の型は本質的に小さい。証明は `V♯`{.Agda} の命題への除去子 `elimProp`{.Agda} を使い、その命題性の仮定は `isPropIsEssSmall`{.Agda} である。`sett X ix`{.Agda} の場合は `settSmall`{.Agda} であり、`glue P d h`{.Agda} の場合は、帰納法の仮定 `ih`{.Agda} とともに `glueSmall`{.Agda} である。
<!--/-->

```agda
small : (v : V♯) → isEssSmall (Mem v)
small = elimProp (λ v → isPropIsEssSmall (Mem v)) (λ X ix _ → settSmall X ix)
                 (λ P d h ih → glueSmall P d h ih)
```

<!--en-->
**Definition** (`_∈ₛ_`{.Agda}) Membership itself is small with no assumption: `∈-small a b`{.Agda} is a small copy of the underlying proposition of `a ∈ b`{.Agda}. We write `a ∈ₛ b`{.Agda} for the small proposition, the first component of `∈-small a b`{.Agda}.
<!--zh-->
**定义** (`_∈ₛ_`{.Agda}) 成员关系本身无需假设就是小的：`∈-small a b`{.Agda} 是 `a ∈ b`{.Agda} 的[底层]{.gloss}命题的一个小副本。我们把这个小命题，即 `∈-small a b`{.Agda} 的第一分量，记作 `a ∈ₛ b`{.Agda}。
<!--ja-->
**定義** (`_∈ₛ_`{.Agda}) 帰属そのものは仮定なしに小さい。`∈-small a b`{.Agda} は `a ∈ b`{.Agda} の基礎となる命題の小さな複製である。この小さな命題、すなわち `∈-small a b`{.Agda} の第一成分を `a ∈ₛ b`{.Agda} と書く。
<!--/-->

```agda
infix 20 _∈ₛ_
_∈ₛ_ : V♯ → V♯ → hProp ℓ
a ∈ₛ b = ∈-small a b .fst
```

<!--en-->
**Fact** (`∈∈ₛ`{.Agda}) Membership and its small form imply each other. The two implications are the two directions of the equivalence in `∈-small a b`{.Agda}.
<!--zh-->
**事实** (`∈∈ₛ`{.Agda}) 成员关系与它的小形式互相蕴涵。这两个蕴涵是 `∈-small a b`{.Agda} 中那个等价的两个方向。
<!--ja-->
**事実** (`∈∈ₛ`{.Agda}) 帰属とその小さな形は互いに含意する。二つの含意は、`∈-small a b`{.Agda} の同値の二つの向きである。
<!--/-->

```agda
∈∈ₛ : {a b : V♯} → (a ∈ᵗ b → ⟨ a ∈ₛ b ⟩) × (⟨ a ∈ₛ b ⟩ → a ∈ᵗ b)
∈∈ₛ {a} {b} = equivFun (∈-small a b .snd) , invEq (∈-small a b .snd)
```

<!--en-->
**Definition** (`⟪_⟫`{.Agda}) The canonical presentation of a set `v`{.Agda} is the small type `⟪ v ⟫`{.Agda} given by `small v`{.Agda}. It is declared `opaque`{.Agda}, so that consumers see only the equivalence below and do not unfold the choice.
<!--zh-->
**定义** (`⟪_⟫`{.Agda}) 集合 `v`{.Agda} 的典范呈现是由 `small v`{.Agda} 给出的小类型 `⟪ v ⟫`{.Agda}。它声明为 `opaque`{.Agda}，使使用者只见到下面的等价，而不展开那个选择。
<!--ja-->
**定義** (`⟪_⟫`{.Agda}) 集合 `v`{.Agda} の正準な提示は、`small v`{.Agda} が与える小さな型 `⟪ v ⟫`{.Agda} である。これは `opaque`{.Agda} と宣言されているので、使用者は次の同値だけを見て、その選択を展開しない。
<!--/-->

```agda
opaque
  ⟪_⟫ : V♯ → Type ℓ
  ⟪ v ⟫ = small v .fst
```

<!--en-->
**Construction** (`⟪_⟫≃`{.Agda}) The second component of `small v`{.Agda} is the equivalence between the presentation and the type of members of `v`{.Agda}.
<!--zh-->
**构造** (`⟪_⟫≃`{.Agda}) `small v`{.Agda} 的第二分量，是呈现与 `v`{.Agda} 的元素类型之间的等价。
<!--ja-->
**構成** (`⟪_⟫≃`{.Agda}) `small v`{.Agda} の第二成分は、提示と `v`{.Agda} の要素の型との間の同値である。
<!--/-->

```agda
  ⟪_⟫≃ : (v : V♯) → ⟪ v ⟫ ≃ Mem v
  ⟪ v ⟫≃ = small v .snd
```

<!--en-->
**Construction** (`⟪_⟫↪`{.Agda}) An index `m`{.Agda} of the presentation names an element of the hierarchy: the first component of the member to which the equivalence sends `m`{.Agda}.
<!--zh-->
**构造** (`⟪_⟫↪`{.Agda}) 呈现的指标 `m`{.Agda} 命名累积层级的一个元素：即等价把 `m`{.Agda} 送到的那个元素的第一分量。
<!--ja-->
**構成** (`⟪_⟫↪`{.Agda}) 提示の添字 `m`{.Agda} は累積階層の元を名指す。同値が `m`{.Agda} を送る要素の第一成分である。
<!--/-->

```agda
⟪_⟫↪ : (v : V♯) → ⟪ v ⟫ → V♯
⟪ v ⟫↪ m = equivFun ⟪ v ⟫≃ m .fst
```

<!--en-->
**Lemma** (`member`{.Agda}) Every element named by an index is a member of `v`{.Agda}, by the second component of the member the equivalence returns.
<!--zh-->
**引理** (`member`{.Agda}) 每个由指标命名的元素都属于 `v`{.Agda}，这由等价所返回元素的第二分量给出。
<!--ja-->
**補題** (`member`{.Agda}) 添字によって名指されるどの元も `v`{.Agda} に属する。これは同値が返す要素の第二成分による。
<!--/-->

```agda
member : (v : V♯) (m : ⟪ v ⟫) → ⟪ v ⟫↪ m ∈ᵗ v
member v m = equivFun ⟪ v ⟫≃ m .snd
```

<!--en-->
**Lemma** (`∈-asFiber`{.Agda}) Conversely, every member is named by an index, and the index is obtained without a truncation: apply the inverse of the equivalence to the pair `(z , r)`{.Agda}, and the section law `secEq`{.Agda} shows that the index names `z`{.Agda}. A membership proof `r`{.Agda}, which was only a sheaf existential of an index, thus yields an actual index.
<!--zh-->
**引理** (`∈-asFiber`{.Agda}) 反过来，每个元素都被某个指标命名，而且这个指标无需截断即可得到：把等价的逆作用于序对 `(z , r)`{.Agda}，截面律 `secEq`{.Agda} 说明该指标命名的是 `z`{.Agda}。成员关系证明 `r`{.Agda} 原本只是一个指标的层化存在量化，现在则给出了一个实际的指标。
<!--ja-->
**補題** (`∈-asFiber`{.Agda}) 逆に、すべての要素はある添字によって名指され、その添字は切り詰めなしに得られる。同値の逆を対 `(z , r)`{.Agda} に作用させれば、切断の法則 `secEq`{.Agda} がその添字が名指すのが `z`{.Agda} であることを示す。帰属の証明 `r`{.Agda} は添字の層化存在量化にすぎなかったが、これで実際の添字が得られる。
<!--/-->

```agda
∈-asFiber : {z v : V♯} → z ∈ᵗ v → Σ[ m ∶ ⟪ v ⟫ ] (⟪ v ⟫↪ m ≡ z)
∈-asFiber {z} {v} r = invEq ⟪ v ⟫≃ (z , r) , cong (λ w → w .fst) (secEq ⟪ v ⟫≃ (z , r))
```

<!--en-->
**Lemma** (`↪-inj`{.Agda}) Different indices name different elements: from `⟪ v ⟫↪ m ≡ ⟪ v ⟫↪ n`{.Agda} it follows that `m ≡ n`{.Agda}. Membership is a proposition, so equal elements give equal members, and the round-trip law `retEq`{.Agda} brings both members back to their indices.
<!--zh-->
**引理** (`↪-inj`{.Agda}) 不同的指标命名不同的元素：由 `⟪ v ⟫↪ m ≡ ⟪ v ⟫↪ n`{.Agda} 得出 `m ≡ n`{.Agda}。成员关系命题是命题，所以相等的元素给出相等的元素对，而往返律 `retEq`{.Agda} 把两个元素各自带回它们的指标。
<!--ja-->
**補題** (`↪-inj`{.Agda}) 異なる添字は異なる元を名指す。`⟪ v ⟫↪ m ≡ ⟪ v ⟫↪ n`{.Agda} から `m ≡ n`{.Agda} が従う。帰属は命題なので、等しい元は等しい要素を与え、往復則 `retEq`{.Agda} が二つの要素をそれぞれの添字へ戻す。
<!--/-->

```agda
↪-inj : {v : V♯} {m n : ⟪ v ⟫} → ⟪ v ⟫↪ m ≡ ⟪ v ⟫↪ n → m ≡ n
↪-inj {v} {m} {n} p = sym (retEq ⟪ v ⟫≃ m)
  ∙ cong (invEq ⟪ v ⟫≃) (Σ≡Prop (λ z → isProp∈ᵗ z v) p)
  ∙ retEq ⟪ v ⟫≃ n
```

<!--en-->
**Lemma** (`∃∈-small`{.Agda}) A sheaf existential bounded by the members of a set `v`{.Agda} has a small copy as soon as its condition `B`{.Agda} has small copies `sB`{.Agda}. The witnesses can be traded for names: the small type of names `m`{.Agda} of `⟪ v ⟫`{.Agda} at which the small copy of `B`{.Agda} holds has maps to and from the type of witnesses. The map `to`{.Agda} sends a witness `z`{.Agda} to its name given by `∈-asFiber`{.Agda}, transporting the condition along the path, and `from`{.Agda} reads a name back as the member `⟪ v ⟫↪ m`{.Agda}, with `member`{.Agda}. So `∥∥♯-small`{.Agda} gives the copy, with no resizing beyond the presentation itself.
<!--zh-->
**引理** (`∃∈-small`{.Agda}) 以集合 `v`{.Agda} 的成员为界的层化存在量化，只要其条件 `B`{.Agda} 有小副本 `sB`{.Agda}，就有小副本。见证可以换成名字：使 `B`{.Agda} 的小副本成立的那些 `⟪ v ⟫`{.Agda} 中的名字 `m`{.Agda} 构成一个小类型，它与见证的类型之间有来回映射。映射 `to`{.Agda} 把见证 `z`{.Agda} 送到 `∈-asFiber`{.Agda} 给出的名字，并沿路径搬运条件；`from`{.Agda} 借 `member`{.Agda} 把名字读回为成员 `⟪ v ⟫↪ m`{.Agda}。于是 `∥∥♯-small`{.Agda} 给出副本，除呈现本身之外不用任何降级。
<!--ja-->
**補題** (`∃∈-small`{.Agda}) 集合 `v`{.Agda} の成員で有界な層化存在量化は、条件 `B`{.Agda} が小さな複製 `sB`{.Agda} をもてば小さな複製をもつ。証人は名前と交換できる。`B`{.Agda} の小さな複製が成り立つ `⟪ v ⟫`{.Agda} の名前 `m`{.Agda} のなす小さな型は、証人の型との間に往復の写像をもつ。写像 `to`{.Agda} は証人 `z`{.Agda} を `∈-asFiber`{.Agda} が与える名前に送り、条件をパスに沿って運ぶ。`from`{.Agda} は `member`{.Agda} を用いて名前を成員 `⟪ v ⟫↪ m`{.Agda} として読み戻す。したがって `∥∥♯-small`{.Agda} が複製を与え、提示そのもの以外にリサイズは使わない。
<!--/-->

```agda
∃∈-small : ∀ {ℓb} (v : V♯) (B : V♯ → hProp ℓb) → ((z : V♯) → hasSize ℓ (B z))
         → hasSize ℓ ∥ Σ[ z ∶ V♯ ] ((z ∈ᵗ v) × ⟨ B z ⟩) ∥♯ₚ[ ℓ ]
```

<!--en-->
**Proof** `∥∥♯-small`{.Agda} is applied to the small type of names and the two maps below.
<!--zh-->
**证明** 把 `∥∥♯-small`{.Agda} 用于名字的小类型与下面的两个映射。
<!--ja-->
**証明** 名前の小さな型と以下の二つの写像に `∥∥♯-small`{.Agda} を適用する。
<!--/-->

```agda
∃∈-small v B sB = ∥∥♯-small (Σ[ m ∶ ⟪ v ⟫ ] ⟨ sB (⟪ v ⟫↪ m) .fst ⟩) to from
  where
```

<!--en-->
The map `to`{.Agda} names a witness by `∈-asFiber`{.Agda} and transports the condition back along the path from the named member.
<!--zh-->
映射 `to`{.Agda} 用 `∈-asFiber`{.Agda} 为见证命名，并沿从所命名成员出发的路径反向搬运条件。
<!--ja-->
写像 `to`{.Agda} は `∈-asFiber`{.Agda} で証人に名前を付け、名指された成員からのパスに沿って条件を逆向きに運ぶ。
<!--/-->

```agda
  to : Σ[ z ∶ V♯ ] ((z ∈ᵗ v) × ⟨ B z ⟩) → Σ[ m ∶ ⟪ v ⟫ ] ⟨ sB (⟪ v ⟫↪ m) .fst ⟩
  to (z , z∈ , b) = ∈-asFiber z∈ .fst
    , equivFun (sB (⟪ v ⟫↪ (∈-asFiber z∈ .fst)) .snd) (subst (λ w → ⟨ B w ⟩) (sym (∈-asFiber z∈ .snd)) b)
```

<!--en-->
The map `from`{.Agda} reads a name back as the member `⟪ v ⟫↪ m`{.Agda}, which belongs to `v`{.Agda} by `member`{.Agda}.
<!--zh-->
映射 `from`{.Agda} 把名字读回为成员 `⟪ v ⟫↪ m`{.Agda}，由 `member`{.Agda}，它属于 `v`{.Agda}。
<!--ja-->
写像 `from`{.Agda} は名前を成員 `⟪ v ⟫↪ m`{.Agda} として読み戻す。それは `member`{.Agda} により `v`{.Agda} に属する。
<!--/-->

```agda
  from : Σ[ m ∶ ⟪ v ⟫ ] ⟨ sB (⟪ v ⟫↪ m) .fst ⟩ → Σ[ z ∶ V♯ ] ((z ∈ᵗ v) × ⟨ B z ⟩)
  from (m , s) = ⟪ v ⟫↪ m , member v m , invEq (sB (⟪ v ⟫↪ m) .snd) s
```

<!--en-->
## Sheaf structure and extraction

The presentation inherits its structure from the type of members, through the equivalence. A sheaf existential cannot in general be opened to give data, but it can when the target is a sheaf and the witness is unique, and the presentation provides exactly such a target.
<!--zh-->
## [层]{.term-ref #sheaf}结构与提取

呈现经由那个等价，从元素类型继承结构。层化存在量化一般不能打开来给出数据，但当目标是[层]{.term-ref #sheaf}且见证唯一时可以，而呈现恰好提供这样的目标。
<!--ja-->
## 層の構造と取り出し

提示は、同値を通して、要素の型から構造を受け継ぐ。層化存在量化は一般にはデータを与えるために開けないが、目標が層で証人が一意なら開ける。提示はまさにそのような目標を与える。
<!--/-->

<!--en-->
**Lemma** (`isSheaf⟪⟫`{.Agda}) The presentation of a set is a sheaf, since it is equivalent to the sheaf of members (`isSheaf≃`{.Agda} and `isSheafMem`{.Agda}).
<!--zh-->
**引理** (`isSheaf⟪⟫`{.Agda}) 集合的呈现是[层]{.term-ref #sheaf}，因为它等价于元素所成的[层]{.term-ref #sheaf} (`isSheaf≃`{.Agda} 与 `isSheafMem`{.Agda})。
<!--ja-->
**補題** (`isSheaf⟪⟫`{.Agda}) 集合の提示は層である。それは要素のなす層と同値だからである (`isSheaf≃`{.Agda} と `isSheafMem`{.Agda})。
<!--/-->

```agda
isSheaf⟪⟫ : (a : V♯) → isSheaf ℓ ⟪ a ⟫
isSheaf⟪⟫ a = isSheaf≃ ⟪ a ⟫≃ (isSheafMem a)
```

<!--en-->
**Lemma** (`isSet⟪⟫`{.Agda}) The presentation is a set. The type of members is a Σ type over the set `V♯`{.Agda} (`trunc`{.Agda}) with propositional fibres, and being a set transfers along the equivalence.
<!--zh-->
**引理** (`isSet⟪⟫`{.Agda}) 呈现是集合。元素类型是集合 `V♯`{.Agda} (`trunc`{.Agda}) 上纤维为命题的 Σ 类型，而集合性沿等价传递。
<!--ja-->
**補題** (`isSet⟪⟫`{.Agda}) 提示は集合である。要素の型は、集合 `V♯`{.Agda} (`trunc`{.Agda}) 上のファイバーが命題である Σ 型であり、集合であることは同値に沿って移る。
<!--/-->

```agda
isSet⟪⟫ : (a : V♯) → isSet ⟪ a ⟫
isSet⟪⟫ a = isOfHLevelRespectEquiv 2 (invEquiv ⟪ a ⟫≃) (isSetΣ trunc λ z → isProp→isSet (isProp∈ᵗ z a))
```

<!--en-->
**Theorem** (`extract⟪⟫`{.Agda}) Let `φ`{.Agda} be a condition on the indices of `v`{.Agda} whose values are null propositions, and which at most one index satisfies. If some index satisfies it in the sense of the sheaf existential, then an actual index does, together with its proof. This is `extract`{.Agda} at the sheaf `⟪ v ⟫`{.Agda}, which `isSheaf⟪⟫`{.Agda} provides. The extraction is declared `opaque`{.Agda}, so consumers never meet the eliminated sheaf existential.
<!--zh-->
**定理** (`extract⟪⟫`{.Agda}) 设 `φ`{.Agda} 是 `v`{.Agda} 的指标上取值于零化命题的条件，且至多一个指标满足它。若在层化存在量化的意义下有某个指标满足它，则有一个实际的指标满足它，并带着相应的证明。这就是在[层]{.term-ref #sheaf} `⟪ v ⟫`{.Agda} 上的 `extract`{.Agda}，它的层性质由 `isSheaf⟪⟫`{.Agda} 提供。提取声明为 `opaque`{.Agda}，所以使用者永远不会遇到被消去的层化存在量化。
<!--ja-->
**定理** (`extract⟪⟫`{.Agda}) `φ`{.Agda} を、値が零化命題であり、高々一つの添字しか満たさない `v`{.Agda} の添字上の条件とする。層化存在量化の意味である添字がそれを満たすなら、実際の添字がその証明とともにそれを満たす。これは層 `⟪ v ⟫`{.Agda} 上の `extract`{.Agda} であり、層であることは `isSheaf⟪⟫`{.Agda} が与える。取り出しは `opaque`{.Agda} と宣言されているので、使用者は除去された層化存在量化に出会わない。
<!--/-->

```agda
opaque
  extract⟪⟫ : (v : V♯) (φ : ⟪ v ⟫ → hProp (ℓ-suc ℓ)) → ((m : ⟪ v ⟫) → isNull ℓ (φ m))
            → ((m n : ⟪ v ⟫) → ⟨ φ m ⟩ → ⟨ φ n ⟩ → m ≡ n)
            → ∥ Σ[ m ∶ ⟪ v ⟫ ] ⟨ φ m ⟩ ∥♯[ ℓ ] → Σ[ m ∶ ⟪ v ⟫ ] ⟨ φ m ⟩
  extract⟪⟫ v φ nφ u t = extract (isSheaf⟪⟫ v) φ nφ u t
```

<!--en-->
## Recap

Every set has a type of members equivalent to a type at level `ℓ`{.Agda}. A presented set is coded by the characteristic function of its members into the small truth values, which is where `Ω♯r`{.Agda} is used (`settSmall`{.Agda}). A glued set takes the product of the small types of its parts (`glueSmall`{.Agda}), and the eliminator `elimProp`{.Agda} gives the statement for every set (`small`{.Agda}). The canonical presentation `⟪_⟫`{.Agda} embeds into the hierarchy by `⟪_⟫↪`{.Agda}, every member is named by an index (`∈-asFiber`{.Agda}), and the embedding is injective (`↪-inj`{.Agda}). Membership has the small form `_∈ₛ_`{.Agda} with no assumption, and the presentation is a sheaf from which a unique witness can be extracted (`extract⟪⟫`{.Agda}). Thus the members of every set can be indexed at level `ℓ`{.Agda}, using Ω♯-resizing alone.
<!--zh-->
## 小结

每个集合的元素类型都等价于等级 `ℓ`{.Agda} 上的一个类型。呈现集合由其元素到小真值的特征函数编码，`Ω♯r`{.Agda} 就用在这里 (`settSmall`{.Agda})。粘合集合取各部分小类型的积 (`glueSmall`{.Agda})，消去子 `elimProp`{.Agda} 则对每个集合给出这一陈述 (`small`{.Agda})。典范呈现 `⟪_⟫`{.Agda} 经 `⟪_⟫↪`{.Agda} 嵌入累积层级，每个元素都被某个指标命名 (`∈-asFiber`{.Agda})，且嵌入是单射 (`↪-inj`{.Agda})。成员关系无需假设就有小形式 `_∈ₛ_`{.Agda}，而呈现是一个[层]{.term-ref #sheaf}，可以从中提取唯一的见证 (`extract⟪⟫`{.Agda})。因此每个集合的元素都能在等级 `ℓ`{.Agda} 上编号，只用到 Ω♯ 降级。
<!--ja-->
## まとめ

すべての集合の要素の型は、レベル `ℓ`{.Agda} の型と同値である。提示された集合は、その要素から小さな真理値への特性関数で符号化され、`Ω♯r`{.Agda} が使われるのはここである (`settSmall`{.Agda})。貼り合わせた集合は各部分の小さな型の積を取り (`glueSmall`{.Agda})、除去子 `elimProp`{.Agda} がすべての集合についての主張を与える (`small`{.Agda})。正準な提示 `⟪_⟫`{.Agda} は `⟪_⟫↪`{.Agda} によって累積階層へ埋め込まれ、すべての要素はある添字によって名指され (`∈-asFiber`{.Agda})、埋め込みは単射である (`↪-inj`{.Agda})。帰属は仮定なしに小さな形 `_∈ₛ_`{.Agda} をもち、提示は層であって、そこから一意な証人を取り出せる (`extract⟪⟫`{.Agda})。こうして、すべての集合の要素は、Ω♯ リサイズだけを用いて、レベル `ℓ`{.Agda} で添字づけられる。
<!--/-->
