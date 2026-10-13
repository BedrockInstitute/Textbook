```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module Base.Resizing where
```

<!--en-->
# Resizing principles
<!--zh-->
# 降级原理
<!--ja-->
# リサイズ原理
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isPropIsNull; isSetHProp♯
        ; isSheaf; glueSheaf; glueSheaf-β; isSheafHProp♯; null→isSheaf; isSheaf→null; isSheafΣnull
        ; null⊤; null⊥; null∥∥♯; ∥_∥♯ₚ[_]; ∣_∣♯; squash♯; decProp; irrefutableDec
        ; Ω♯; ⟨_⟩♯; Ω♯≡ )
open import Base.InternalClassical
  using ( LEM; WLEM; bit; bit♯; LEM→isEquivBit; WLEM→isEquivBit♯; LEM→isNull; lowerLEM
        ; hasSize; decided-small; null→stableˢ; null→stable
        ; Stable≡; solutions; Extraction; isSheafEquiv; extraction→sheaf )
```

<!--en-->

A predicative foundation does not allow quantification within a definition over a totality that already contains the object being defined. Cubical Agda has such a foundation, whereas the set theory formalized in this book contains impredicative constructions. This chapter therefore states the extra conditions needed for those constructions as explicit assumptions, without changing the foundation of the host.

A predicative foundation can accommodate impredicative assumptions just as intuitionistic logic can explicitly assume classical principles. The converse does not hold: once the stronger principles are built into the foundation, later results no longer reveal which of them they actually require. We therefore retain Cubical Agda's predicative foundation and name every impredicative condition at the point where it is used.
<!--zh-->

直谓主义数学基础不允许在一个定义中量化某个已经包含待定义对象的总体。Cubical Agda 建立在这样的基础之上，而本书所要形式化的集合论包含非直谓的构造。为了在直谓式的宿主中准确说明这些构造需要什么，本章专门提出一组接口：它们不改变宿主本身，而是把开展非直谓数学所需的额外条件明确列为假设。

直谓主义数学基础可以容纳这样的非直谓假设，正如直觉主义逻辑可以明确加入经典逻辑原理；反过来却不成立，因为一旦基础本身预先采用了更强的原则，就无法再分辨后续结果究竟依赖哪些额外假设。因此，本书保留 Cubical Agda 的直谓式基础，并在需要非直谓性时，通过本章的接口逐项说明所用的条件。
<!--ja-->

直謂的な基礎では、一つの定義の中で、定義される対象をすでに含む全体にわたって量化することを認めない。Cubical Agda はこのような基礎の上にあるが、本書で形式化する集合論には非可述的な構成が含まれる。そこで本章では、ホストの基礎そのものを変えずに、それらの構成に必要な追加条件を明示的な仮定として述べる。

直謂的な基礎が非可述的な仮定を受け入れられることは、直観主義論理が古典論理の原理を明示的に仮定できることに似ている。逆は成り立たない。強い原理を初めから基礎に組み込めば、後の結果がそのどれに依存するかを区別できなくなるからである。本書は Cubical Agda の直謂的な基礎を保ち、非可述性が必要な箇所で条件を一つずつ明記する。
<!--/-->

<!--en-->
The issue appears in the universe levels. All propositions whose [underlying types]{.term-ref #underlying-type} lie in `Type ℓ`{.Agda} form `hProp ℓ`{.Agda}, but this proposition universe as a whole belongs to `Type (ℓ-suc ℓ)`{.Agda}. A proposition obtained by quantifying over all of `hProp ℓ`{.Agda} need not fit at level `ℓ`{.Agda}.

For example, suppose we define a proposition `R`{.Agda} by saying that every `Q : hProp ℓ`{.Agda} implies itself, and also demand that `R`{.Agda} belong to `hProp ℓ`{.Agda}. Then the quantifier over every `Q`{.Agda} also ranges over `R`{.Agda}: the totality being quantified over already includes the proposition being defined. The claim that `Q`{.Agda} implies itself is elementary; the difficulty is the demand that this quantification produce a proposition at the same level. In Cubical Agda the quantification instead lives one universe higher. User code cannot rewrite Agda's universe-level rules, but an explicit assumption can connect the higher proposition to a lower representative with the same truth content.
<!--zh-->
困难来自宇宙等级。[底层类型]{.term-ref #underlying-type}位于 `Type ℓ`{.Agda} 的所有命题组成 `hProp ℓ`{.Agda}，而这个命题宇宙整体属于 `Type (ℓ-suc ℓ)`{.Agda}。因此，对 `hProp ℓ`{.Agda} 中所有命题量化所得的命题，不一定仍能放在等级 `ℓ`{.Agda}。

例如，试图把命题 `R`{.Agda} 定义为「每个 `Q : hProp ℓ`{.Agda} 都蕴含自身」，同时要求 `R`{.Agda} 也属于 `hProp ℓ`{.Agda}。这样，定义中的「每个 `Q`{.Agda}」也遍及 `R`{.Agda}：量化的总体已经包含正在定义的命题。「`Q`{.Agda} 蕴含自身」虽然显然成立，难点仍是要求这次量化所得的命题留在同一等级。在 Cubical Agda 中，它位于高一级的宇宙。Agda 的用户代码不能改写其宇宙等级规则，但可以通过显式假设，把这个高等级命题与真值内容相同的低等级代表联系起来。
<!--ja-->
問題は宇宙レベルに現れる。[基礎型]{.term-ref #underlying-type}が `Type ℓ`{.Agda} に属するすべての命題は `hProp ℓ`{.Agda} をなすが、この命題の宇宙全体は `Type (ℓ-suc ℓ)`{.Agda} に属する。したがって、`hProp ℓ`{.Agda} のすべての命題にわたる量化から得た命題が、再びレベル `ℓ`{.Agda} に収まるとは限らない。

例えば、命題 `R`{.Agda} を「すべての `Q : hProp ℓ`{.Agda} は自分自身を含意する」と定義し、同時に `R`{.Agda} も `hProp ℓ`{.Agda} に属すると要求してみる。このとき、定義中の「すべての `Q`{.Agda}」は `R`{.Agda} 自身にも及ぶ。量化する全体が、定義中の命題をすでに含んでいるのである。「`Q`{.Agda} は自分自身を含意する」という主張は明らかであるが、その量化から得た命題を同じレベルに置くという要求が問題である。Cubical Agda では、この量化は一つ上の宇宙に属する。Agda のユーザーコードから宇宙レベルの規則を書き換えることはできないが、明示的な仮定によって、上位の命題と真理内容が同じ下位の代表を結び付けられる。
<!--/-->

<!--en-->
The preceding chapter showed which classical reasoning is free and left two things that are not: external excluded middle, and extraction one level up. This chapter places both among the resizing principles. We ask three questions of a universe of truth values, for all propositions and for the stable ones:

- Is it the two-element type?
- Does it stay the same one level up, that is, is the lift from level `ℓ`{.Agda} to level `ℓ-suc ℓ`{.Agda} an equivalence?
- Is it small, that is, equivalent to a type at its own level?

The first question is external excluded middle, which the preceding chapter answered with `bit`{.Agda} and `bit♯`{.Agda}. This chapter states the principles that answer yes to the other two. For invariance they are [propositional resizing]{.term-ref #propositional-resizing} and [stable resizing]{.term-ref #stable-resizing}, with [null resizing]{.term-ref #null-resizing} between them; for smallness they are [Ω-resizing]{.term-ref #omega-resizing} and [Ω♯-resizing]{.term-ref #omega-not-not-resizing}. Excluded middle implies each principle of its row. The invariance principles then turn out to be statements about objects: they say which sets are sheaves one level up, which is exactly when extraction one level up holds. The book's assumption is one principle of each kind: the [description principle]{.term-ref #description-principle}, that the [cumulative hierarchy]{.term-ref #cumulative-hierarchy} is a sheaf one level up, and [Ω♯-resizing]{.term-ref #omega-not-not-resizing}.
<!--zh-->
上一章说明了哪些经典推理是免费的，并留下两件不免费的事：外部排中律，以及高一级的提取。本章把这两件事放到降级原理之中。对一个真值宇宙，无论取所有命题还是只取稳定命题，我们都问三个问题：

- 它是否就是二元类型？
- 抬一级之后它是否不变，即从等级 `ℓ`{.Agda} 到等级 `ℓ-suc ℓ`{.Agda} 的抬升是否是等价？
- 它是否是小的，即是否等价于它自身等级上的一个类型？

第一个问题就是外部排中律，上一章已借 `bit`{.Agda} 与 `bit♯`{.Agda} 回答。本章陈述对另外两个问题回答「是」的原理。关于不变的是[命题降级]{.term-ref #propositional-resizing}与[稳定命题降级]{.term-ref #stable-resizing}，两者之间还有[零化命题降级]{.term-ref #null-resizing}；关于小的是 [Ω 降级]{.term-ref #omega-resizing}与 [Ω♯ 降级]{.term-ref #omega-not-not-resizing}。排中律蕴涵它所在那一行的每条原理。随后可以看到，不变性原理其实是关于对象的陈述：它们说明哪些集合是高一级的层，而这恰好就是高一级的提取成立之时。本书的假设是每类各一条原理：[描述原理]{.term-ref #description-principle}，即[累积层级]{.term-ref #cumulative-hierarchy}是高一级的层，以及 [Ω♯ 降级]{.term-ref #omega-not-not-resizing}。
<!--ja-->
前章は、どの古典的推論が無償であるかを示し、無償でない二つのこと、すなわち外部の排中律と一つ上のレベルでの抽出を残した。本章はその二つをリサイズの原理の間に位置づける。真理値の宇宙について、すべての命題をとる場合と安定な命題だけをとる場合のそれぞれに、三つの問いを立てる。

- それは二元型か。
- 一つ上のレベルでも変わらないか。すなわち、レベル `ℓ`{.Agda} からレベル `ℓ-suc ℓ`{.Agda} への持ち上げは同値か。
- それは小さいか。すなわち、自分のレベルの型と同値か。

第一の問いは外部の排中律であり、前章で `bit`{.Agda} と `bit♯`{.Agda} によって答えた。本章は、残る二つの問いに「はい」と答える原理を述べる。不変性については[命題リサイズ]{.term-ref #propositional-resizing}と[安定命題リサイズ]{.term-ref #stable-resizing}があり、その間に[零化命題リサイズ]{.term-ref #null-resizing}がある。小ささについては [Ω リサイズ]{.term-ref #omega-resizing}と [Ω♯ リサイズ]{.term-ref #omega-not-not-resizing}がある。排中律は、その行のそれぞれの原理を含意する。続いて、不変性の原理が実は対象についての主張であることがわかる。それらはどの集合が一つ上のレベルの層であるかを述べ、それはちょうど一つ上のレベルでの抽出が成り立つときである。本書の仮定は各種類から一つずつの原理である。[累積階層]{.term-ref #cumulative-hierarchy}が一つ上のレベルの層であるという[記述原理]{.term-ref #description-principle}と、[Ω♯ リサイズ]{.term-ref #omega-not-not-resizing}である。
<!--/-->

<!--en-->
## Essentially small types

The preceding chapter measured the size of one proposition by its small copy (`hasSize`{.Agda}). The size of a whole type is measured in the same way. The universes of propositions below are types one level above their members, and the question is whether they have a copy one level down.

**Definition** (`isEssSmall`{.Agda}) A type at level `ℓ-suc ℓ`{.Agda} is essentially small when it is equivalent to a type at level `ℓ`{.Agda}.
<!--zh-->
## 本质上小的类型

上一章用小副本 (`hasSize`{.Agda}) 度量单个命题的尺寸。整个类型的尺寸也以同样的方式度量。下面的命题宇宙都是比其成员高一个等级的类型，问题在于它们在低一级是否有副本。

**定义** (`isEssSmall`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上的类型若等价于等级 `ℓ`{.Agda} 上的类型，就称它本质上是小的。
<!--ja-->
## 本質的に小さな型

前章は、一つの命題の大きさをその小さな複製 (`hasSize`{.Agda}) によって測った。型全体の大きさも同じように測る。以下の命題の宇宙はどれもその成員より一つ上のレベルの型であり、問題はそれらが一つ下のレベルに複製をもつかどうかである。

**定義** (`isEssSmall`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} の型は、レベル `ℓ`{.Agda} の型と同値であるとき、本質的に小さいという。
<!--/-->

```agda
isEssSmall : ∀ {ℓ} → Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
isEssSmall {ℓ} A = Σ[ X ∶ Type ℓ ] (X ≃ A)
```

<!--en-->
**Lemma** (`isPropIsEssSmall`{.Agda}) Being essentially small is a proposition. Two small copies are equivalent through `A`{.Agda}; univalence turns that equivalence into a path, and `ua→`{.Agda} shows that the two equivalences to `A`{.Agda} agree along it.
<!--zh-->
**引理** (`isPropIsEssSmall`{.Agda}) 本质上是小的这一性质是命题。两个小副本经由 `A`{.Agda} 等价；泛等性把这个等价变成路径，`ua→`{.Agda} 则说明两个到 `A`{.Agda} 的等价沿这条路径一致。
<!--ja-->
**補題** (`isPropIsEssSmall`{.Agda}) 本質的に小さいことは命題である。二つの小さな複製は `A`{.Agda} を通して同値である。[一価性]{.term-ref #univalence}がその同値をパスに変え、`ua→`{.Agda} は `A`{.Agda} への二つの同値がそのパスに沿って一致することを示す。
<!--/-->

```agda
open import Cubical.Foundations.Univalence using ( ua; ua→ )
open import Cubical.Foundations.Equiv using ( compEquiv; invEquiv; secEq; equivPathP )
open import Cubical.Data.Sigma using ( ΣPathP )

isPropIsEssSmall : ∀ {ℓ} (A : Type (ℓ-suc ℓ)) → isProp (isEssSmall A)
```

<!--en-->
The first components are identified by `ua`{.Agda} applied to the composite of the two equivalences. For the second components, `equivPathP`{.Agda} reduces the claim to a pointwise statement, which `ua→`{.Agda} proves from the section law of `e'`{.Agda}.
<!--zh-->
第一分量由 `ua`{.Agda} 作用于两个等价的复合而被等同。对于第二分量，`equivPathP`{.Agda} 把论断化归为逐点的陈述，`ua→`{.Agda} 再由 `e'`{.Agda} 的截面律证明它。
<!--ja-->
第一成分は、二つの同値の合成に `ua`{.Agda} を適用して同一視される。第二成分については、`equivPathP`{.Agda} が主張を各点での主張に帰着させ、`ua→`{.Agda} が `e'`{.Agda} の切断則からそれを証明する。
<!--/-->

```agda
isPropIsEssSmall A (X , e) (X' , e') =
  ΣPathP (ua (compEquiv e (invEquiv e')) , equivPathP (ua→ λ s → sym (secEq e' (equivFun e s))))
```

<!--en-->
## The chain of truth values

Two rows of truth values are compared, all propositions and the stable ones. In each row the Booleans map to the truth values at level `ℓ`{.Agda}, by `bit`{.Agda} and `bit♯`{.Agda} of the preceding chapter, and these lift to the truth values at level `ℓ-suc ℓ`{.Agda}. The stable propositions at level `ℓ-suc ℓ`{.Agda} are `Ω♯ (ℓ-suc ℓ)`{.Agda}: at its own level a null proposition is stable (`null→stable`{.Agda}), and conversely every stable proposition is null. They are the truth values of the stable reading.

**Construction** (`liftHProp`{.Agda} `liftΩ♯`{.Agda}) The two lifts of the chain:

- `liftHProp`{.Agda} lifts a proposition at level `ℓ`{.Agda} to level `ℓ-suc ℓ`{.Agda} by `Lift`{.Agda};
- `liftΩ♯`{.Agda} lifts a small truth value `Q`{.Agda} in the same way, and the lift is null at its own level. Under an irrefutable `P`{.Agda} with a map `f`{.Agda} into the lift, `Q`{.Agda} itself is irrefutable, since a refutation of `Q`{.Agda} composed with `f`{.Agda} refutes `P`{.Agda}; the nullness of `Q`{.Agda}, applied to `Q`{.Agda}, then proves `Q`{.Agda}.
<!--zh-->
## 真值的链

我们比较两行真值：所有命题与稳定命题。在每一行中，布尔值经上一章的 `bit`{.Agda} 与 `bit♯`{.Agda} 映到等级 `ℓ`{.Agda} 上的真值，这些真值再抬升到等级 `ℓ-suc ℓ`{.Agda} 上的真值。等级 `ℓ-suc ℓ`{.Agda} 上的稳定命题是 `Ω♯ (ℓ-suc ℓ)`{.Agda}：在自身等级上，零化命题是稳定的 (`null→stable`{.Agda})，反过来每个稳定命题都是零化命题。它们就是稳定读法的真值。

**构造** (`liftHProp`{.Agda} `liftΩ♯`{.Agda}) 链上的两个抬升：

- `liftHProp`{.Agda} 用 `Lift`{.Agda} 把等级 `ℓ`{.Agda} 上的命题抬升到等级 `ℓ-suc ℓ`{.Agda}；
- `liftΩ♯`{.Agda} 以同样的方式抬升小真值 `Q`{.Agda}，抬升后在自身等级上是零化的。设 `P`{.Agda} 不可反驳，并有映到抬升的映射 `f`{.Agda}，则 `Q`{.Agda} 本身不可反驳，因为 `Q`{.Agda} 的反驳与 `f`{.Agda} 复合后就反驳了 `P`{.Agda}；于是把 `Q`{.Agda} 的零化性作用于 `Q`{.Agda} 便证明了 `Q`{.Agda}。
<!--ja-->
## 真理値の鎖

すべての命題と安定な命題という、真理値の二つの行を比べる。各行で、ブール値は前章の `bit`{.Agda} と `bit♯`{.Agda} によってレベル `ℓ`{.Agda} の真理値へ写り、それらはレベル `ℓ-suc ℓ`{.Agda} の真理値へ持ち上がる。レベル `ℓ-suc ℓ`{.Agda} の安定な命題は `Ω♯ (ℓ-suc ℓ)`{.Agda} である。自分のレベルでは零化命題は安定であり (`null→stable`{.Agda})、逆に安定な命題はすべて零化命題だからである。これらが安定な読み方の真理値である。

**構成** (`liftHProp`{.Agda} `liftΩ♯`{.Agda}) 鎖の二つの持ち上げ。

- `liftHProp`{.Agda} は、レベル `ℓ`{.Agda} の命題を `Lift`{.Agda} によってレベル `ℓ-suc ℓ`{.Agda} へ持ち上げる。
- `liftΩ♯`{.Agda} は小さな真理値 `Q`{.Agda} を同じように持ち上げ、その持ち上げは自分のレベルで零化命題である。反論不能な `P`{.Agda} と持ち上げへの写像 `f`{.Agda} が与えられたとき、`Q`{.Agda} そのものが反論不能である。`Q`{.Agda} の反駁を `f`{.Agda} と合成すると `P`{.Agda} の反駁になるからである。そこで `Q`{.Agda} の零化性を `Q`{.Agda} に適用すれば `Q`{.Agda} が証明される。
<!--/-->

```agda
liftHProp : ∀ {ℓ} → hProp ℓ → hProp (ℓ-suc ℓ)
liftHProp {ℓ} Q = Lift {ℓ} {ℓ-suc ℓ} ⟨ Q ⟩ , isOfHLevelLift 1 ⟨ Q ⟩isProp

liftΩ♯ : ∀ {ℓ} → Ω♯ ℓ → Ω♯ (ℓ-suc ℓ)
liftΩ♯ {ℓ} (Q , n) = (Lift {ℓ} {ℓ-suc ℓ} ⟨ Q ⟩ , isOfHLevelLift 1 ⟨ Q ⟩isProp)
                   , λ P d f → lift (n Q (λ nq → d λ p → nq (lower (f p))) λ q → q)
```

<!--en-->
For each row, the three questions of this chapter ask whether the map from the Booleans is an equivalence (the preceding chapter: `LEM`{.Agda} and `WLEM`{.Agda}), whether the lift is an equivalence, and whether the middle type, `hProp ℓ`{.Agda} or `Ω♯ ℓ`{.Agda}, is equivalent to a type at level `ℓ`{.Agda}.
<!--zh-->
对每一行，本章的三个问题分别问：来自布尔值的映射是否为等价 (上一章：`LEM`{.Agda} 与 `WLEM`{.Agda})，抬升是否为等价，以及中间的类型 `hProp ℓ`{.Agda} 或 `Ω♯ ℓ`{.Agda} 是否等价于等级 `ℓ`{.Agda} 上的一个类型。
<!--ja-->
各行について、本章の三つの問いは、ブール値からの写像が同値であるか (前章の `LEM`{.Agda} と `WLEM`{.Agda})、持ち上げが同値であるか、そして中央の型 `hProp ℓ`{.Agda} あるいは `Ω♯ ℓ`{.Agda} がレベル `ℓ`{.Agda} の型と同値であるかを問う。
<!--/-->

<!--en-->
## Invariance one level up

The lift of all propositions is an equivalence exactly when every proposition one level up has a copy at level `ℓ`{.Agda}.

**Definition** (`PropResizing`{.Agda}) [Propositional resizing]{.term-intro #propositional-resizing} at level `ℓ`{.Agda} gives every proposition at level `ℓ-suc ℓ`{.Agda} a small copy at level `ℓ`{.Agda}.
<!--zh-->
## 抬一级的不变性

所有命题的抬升是等价，恰好当高一级的每个命题都在等级 `ℓ`{.Agda} 上有副本。

**定义** (`PropResizing`{.Agda}) 等级 `ℓ`{.Agda} 上的[命题降级]{.term-intro #propositional-resizing}为等级 `ℓ-suc ℓ`{.Agda} 上的每个命题提供等级 `ℓ`{.Agda} 上的小副本。
<!--ja-->
## 一つ上のレベルでの不変性

すべての命題の持ち上げが同値であるのは、ちょうど一つ上のレベルのすべての命題がレベル `ℓ`{.Agda} に複製をもつときである。

**定義** (`PropResizing`{.Agda}) レベル `ℓ`{.Agda} の[命題リサイズ]{.term-intro #propositional-resizing}は、レベル `ℓ-suc ℓ`{.Agda} のすべての命題にレベル `ℓ`{.Agda} の小さな複製を与える。
<!--/-->

```agda
PropResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
PropResizing ℓ = (A : hProp (ℓ-suc ℓ)) → hasSize ℓ A
```

<!--en-->
**Lemma** (`PropResizing→isEquivLiftHProp`{.Agda}) Under propositional resizing, `liftHProp`{.Agda} is an equivalence. Its inverse sends a proposition `A`{.Agda} to its small copy `pr A .fst`{.Agda}.
<!--zh-->
**引理** (`PropResizing→isEquivLiftHProp`{.Agda}) 在命题降级之下，`liftHProp`{.Agda} 是等价。它的逆把命题 `A`{.Agda} 送到它的小副本 `pr A .fst`{.Agda}。
<!--ja-->
**補題** (`PropResizing→isEquivLiftHProp`{.Agda}) 命題リサイズのもとで、`liftHProp`{.Agda} は同値である。その逆は命題 `A`{.Agda} をその小さな複製 `pr A .fst`{.Agda} に送る。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( isEquiv; secEq; invEquiv; propBiimpl→Equiv )

PropResizing→isEquivLiftHProp : ∀ {ℓ} → PropResizing ℓ → isEquiv (liftHProp {ℓ})
PropResizing→isEquivLiftHProp {ℓ} pr = isoToEquiv (iso liftHProp (λ A → pr A .fst) up-down down-up) .snd
  where
```

<!--en-->
Both round trips are logical equivalences read off the equivalence supplied by `pr`{.Agda} and the maps `lift`{.Agda} and `lower`{.Agda}; `⇔toPath`{.Agda} turns them into paths of propositions.
<!--zh-->
两个往返都是逻辑等价，可以从 `pr`{.Agda} 提供的等价以及映射 `lift`{.Agda} 与 `lower`{.Agda} 读出；`⇔toPath`{.Agda} 把它们变成命题之间的路径。
<!--ja-->
二つの往復はどちらも論理的同値であり、`pr`{.Agda} の与える同値と写像 `lift`{.Agda}、`lower`{.Agda} から読み取れる。`⇔toPath`{.Agda} がそれらを命題の間のパスに変える。
<!--/-->

```agda
  up-down : (A : hProp (ℓ-suc ℓ)) → liftHProp (pr A .fst) ≡ A
  up-down A = ⇔toPath (λ q → invEq (pr A .snd) (lower q)) (λ a → lift (equivFun (pr A .snd) a))
  down-up : (Q : hProp ℓ) → pr (liftHProp Q) .fst ≡ Q
  down-up Q = ⇔toPath (λ q → lower (invEq (pr (liftHProp Q) .snd) q))
                      (λ q → equivFun (pr (liftHProp Q) .snd) (lift q))
```

<!--en-->
**Lemma** (`isEquivLiftHProp→PropResizing`{.Agda}) Conversely, if `liftHProp`{.Agda} is an equivalence, propositional resizing holds. For a proposition `A`{.Agda} at level `ℓ-suc ℓ`{.Agda}, the inverse gives a proposition `Q`{.Agda} at level `ℓ`{.Agda} together with a path `p`{.Agda} from the lift of `Q`{.Agda} to `A`{.Agda}, and `Q`{.Agda} is the copy. A proof of `A`{.Agda} is transported back along `p`{.Agda} and lowered, and a proof of the copy is lifted and transported forward.
<!--zh-->
**引理** (`isEquivLiftHProp→PropResizing`{.Agda}) 反过来，若 `liftHProp`{.Agda} 是等价，则命题降级成立。对等级 `ℓ-suc ℓ`{.Agda} 上的命题 `A`{.Agda}，逆映射给出等级 `ℓ`{.Agda} 上的命题 `Q`{.Agda}，以及从 `Q`{.Agda} 的抬升到 `A`{.Agda} 的路径 `p`{.Agda}；`Q`{.Agda} 就是副本。`A`{.Agda} 的证明沿 `p`{.Agda} 反向搬运后再降下来，副本的证明则先抬升，再沿 `p`{.Agda} 正向搬运。
<!--ja-->
**補題** (`isEquivLiftHProp→PropResizing`{.Agda}) 逆に、`liftHProp`{.Agda} が同値であれば命題リサイズが成り立つ。レベル `ℓ-suc ℓ`{.Agda} の命題 `A`{.Agda} について、逆写像はレベル `ℓ`{.Agda} の命題 `Q`{.Agda} と、`Q`{.Agda} の持ち上げから `A`{.Agda} へのパス `p`{.Agda} を与え、`Q`{.Agda} が複製である。`A`{.Agda} の証明は `p`{.Agda} に沿って逆向きに運んでから下ろし、複製の証明は持ち上げてから `p`{.Agda} に沿って順向きに運ぶ。
<!--/-->

```agda
isEquivLiftHProp→PropResizing : ∀ {ℓ} → isEquiv (liftHProp {ℓ}) → PropResizing ℓ
isEquivLiftHProp→PropResizing {ℓ} h A = Q , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ Q ⟩isProp
    (λ a → lower (subst ⟨_⟩ (sym p) a)) (λ q → subst ⟨_⟩ p (lift q))
  where
```

<!--en-->
Here `Q`{.Agda} is the preimage and `p`{.Agda} the path given by `secEq`{.Agda}.
<!--zh-->
这里 `Q`{.Agda} 是原像，`p`{.Agda} 是 `secEq`{.Agda} 给出的路径。
<!--ja-->
ここで `Q`{.Agda} は逆像、`p`{.Agda} は `secEq`{.Agda} が与えるパスである。
<!--/-->

```agda
  Q : hProp ℓ
  Q = invEq (liftHProp , h) A
  p : liftHProp Q ≡ A
  p = secEq (liftHProp , h) A
```

<!--en-->
**Corollary** (`PropResizing↔isEquivLiftHProp`{.Agda}) Propositional resizing holds exactly when the lift `liftHProp`{.Agda} of all propositions is an equivalence.
<!--zh-->
**推论** (`PropResizing↔isEquivLiftHProp`{.Agda}) 命题降级成立，恰好当所有命题的抬升 `liftHProp`{.Agda} 是等价。
<!--ja-->
**系** (`PropResizing↔isEquivLiftHProp`{.Agda}) 命題リサイズが成り立つのは、ちょうどすべての命題の持ち上げ `liftHProp`{.Agda} が同値であるときである。
<!--/-->

```agda
PropResizing↔isEquivLiftHProp : ∀ {ℓ} → (PropResizing ℓ → isEquiv (liftHProp {ℓ})) × (isEquiv (liftHProp {ℓ}) → PropResizing ℓ)
PropResizing↔isEquivLiftHProp = PropResizing→isEquivLiftHProp , isEquivLiftHProp→PropResizing
```

<!--en-->
The truth values of set theory need copies only of some propositions one level up. A weaker principle asks only for the propositions at level `ℓ-suc ℓ`{.Agda} that are null for the irrefutable propositions at level `ℓ`{.Agda}, tested one level below.

**Definition** (`NullResizing`{.Agda}) [Null resizing]{.term-intro #null-resizing} at level `ℓ`{.Agda} gives every null proposition at level `ℓ-suc ℓ`{.Agda} an equivalent proposition at level `ℓ`{.Agda}.
<!--zh-->
集合论的真值只需要高一级的部分命题的副本。一条较弱的原理只对等级 `ℓ-suc ℓ`{.Agda} 上、相对于等级 `ℓ`{.Agda} 的不可反驳命题为零化的命题要求副本，这些命题在低一级接受检验。

**定义** (`NullResizing`{.Agda}) 等级 `ℓ`{.Agda} 上的[零化命题降级]{.term-intro #null-resizing}为等级 `ℓ-suc ℓ`{.Agda} 上的每个零化命题提供等级 `ℓ`{.Agda} 上的一个等价命题。
<!--ja-->
集合論の真理値に必要なのは、一つ上のレベルの命題の一部の複製だけである。より弱い原理は、レベル `ℓ-suc ℓ`{.Agda} の命題のうち、レベル `ℓ`{.Agda} の反論不能な命題に関して零化命題であるもの、すなわち一つ下のレベルで検査されるものだけに複製を求める。

**定義** (`NullResizing`{.Agda}) レベル `ℓ`{.Agda} の[零化命題リサイズ]{.term-intro #null-resizing}は、レベル `ℓ-suc ℓ`{.Agda} のすべての零化命題に、レベル `ℓ`{.Agda} の同値な命題を与える。
<!--/-->

```agda
NullResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
NullResizing ℓ = (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → hasSize ℓ A
```

<!--en-->
**Lemma** (`PropResizing→NullResizing`{.Agda}) Propositional resizing implies null resizing: it resizes a null proposition as a proposition and ignores the proof of nullness.
<!--zh-->
**引理** (`PropResizing→NullResizing`{.Agda}) 命题降级蕴涵零化命题降级：它把零化命题当作命题来降级，不理会零化性的证明。
<!--ja-->
**補題** (`PropResizing→NullResizing`{.Agda}) 命題リサイズは零化命題リサイズを含意する。零化命題を命題としてリサイズし、零化性の証明は無視する。
<!--/-->

```agda
PropResizing→NullResizing : ∀ {ℓ} → PropResizing ℓ → NullResizing ℓ
PropResizing→NullResizing pr A _ = pr A
```

<!--en-->
Testing the same propositions at their own level leaves fewer of them: the stable propositions `Ω♯ (ℓ-suc ℓ)`{.Agda}. The principle for them is null resizing with the irrefutable hypotheses moved up to the level of the propositions they test.

**Definition** (`StableResizing`{.Agda}) [Stable resizing]{.term-intro #stable-resizing} at level `ℓ`{.Agda} gives every stable proposition at level `ℓ-suc ℓ`{.Agda}, presented as a proposition null for the irrefutable propositions at its own level, an equivalent proposition at level `ℓ`{.Agda}.
<!--zh-->
在自身等级上检验同样的命题，剩下的就少了：稳定命题 `Ω♯ (ℓ-suc ℓ)`{.Agda}。关于它们的原理就是零化命题降级，只是把不可反驳的假设升到它们所检验的命题所在的等级。

**定义** (`StableResizing`{.Agda}) 等级 `ℓ`{.Agda} 上的[稳定命题降级]{.term-intro #stable-resizing}为等级 `ℓ-suc ℓ`{.Agda} 上的每个稳定命题 (呈现为相对于自身等级的不可反驳命题为零化的命题) 提供等级 `ℓ`{.Agda} 上的一个等价命题。
<!--ja-->
同じ命題を自分のレベルで検査すると、残るものは少なくなる。安定な命題 `Ω♯ (ℓ-suc ℓ)`{.Agda} である。それについての原理は、反論不能な仮定を、それが検査する命題のレベルまで上げた零化命題リサイズである。

**定義** (`StableResizing`{.Agda}) レベル `ℓ`{.Agda} の[安定命題リサイズ]{.term-intro #stable-resizing}は、レベル `ℓ-suc ℓ`{.Agda} のすべての安定な命題 (自分のレベルの反論不能な命題に関する零化命題として提示されたもの) に、レベル `ℓ`{.Agda} の同値な命題を与える。
<!--/-->

```agda
StableResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
StableResizing ℓ = (A : hProp (ℓ-suc ℓ)) → isNull (ℓ-suc ℓ) A → hasSize ℓ A
```

<!--en-->
A stable proposition one level up is also null for the tests at level `ℓ`{.Agda}, because an irrefutable proposition at level `ℓ`{.Agda} stays irrefutable when it is lifted.

**Lemma** (`lowerNull`{.Agda}) A proposition that is null for the irrefutable propositions at level `ℓ-suc ℓ`{.Agda} is null for those at level `ℓ`{.Agda}. Given an irrefutable `P : hProp ℓ`{.Agda} and a map from `⟨ P ⟩`{.Agda} into `A`{.Agda}, the lift of `P`{.Agda} is irrefutable at level `ℓ-suc ℓ`{.Agda}, and composing with `lower`{.Agda} gives a map from the lift into `A`{.Agda}; the nullness of `A`{.Agda} at level `ℓ-suc ℓ`{.Agda} then proves `A`{.Agda}.
<!--zh-->
高一级的稳定命题相对于等级 `ℓ`{.Agda} 上的检验也是零化的，因为等级 `ℓ`{.Agda} 上的不可反驳命题在升级之后仍然不可反驳。

**引理** (`lowerNull`{.Agda}) 相对于等级 `ℓ-suc ℓ`{.Agda} 的不可反驳命题为零化的命题，相对于等级 `ℓ`{.Agda} 的不可反驳命题也是零化的。给定不可反驳的 `P : hProp ℓ`{.Agda} 以及从 `⟨ P ⟩`{.Agda} 到 `A`{.Agda} 的映射，`P`{.Agda} 的抬升在等级 `ℓ-suc ℓ`{.Agda} 上不可反驳，与 `lower`{.Agda} 复合便得到从这个抬升到 `A`{.Agda} 的映射；于是 `A`{.Agda} 在等级 `ℓ-suc ℓ`{.Agda} 上的零化性证明了 `A`{.Agda}。
<!--ja-->
一つ上のレベルの安定な命題は、レベル `ℓ`{.Agda} の検査に関しても零化命題である。レベル `ℓ`{.Agda} の反論不能な命題は、持ち上げても反論不能なままだからである。

**補題** (`lowerNull`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} の反論不能な命題に関して零化命題であるものは、レベル `ℓ`{.Agda} の反論不能な命題に関しても零化命題である。反論不能な `P : hProp ℓ`{.Agda} と `⟨ P ⟩`{.Agda} から `A`{.Agda} への写像が与えられたとき、`P`{.Agda} の持ち上げはレベル `ℓ-suc ℓ`{.Agda} で反論不能であり、`lower`{.Agda} と合成すれば持ち上げから `A`{.Agda} への写像が得られる。そこで `A`{.Agda} のレベル `ℓ-suc ℓ`{.Agda} での零化性が `A`{.Agda} を証明する。
<!--/-->

```agda
lowerNull : ∀ {ℓ ℓa} (A : hProp ℓa) → isNull (ℓ-suc ℓ) A → isNull ℓ A
lowerNull {ℓ} A nA P d f =
  nA (Lift {ℓ} {ℓ-suc ℓ} ⟨ P ⟩ , isOfHLevelLift 1 ⟨ P ⟩isProp) (λ k → d λ p → k (lift p)) λ q → f (lower q)
```

<!--en-->
**Lemma** (`NullResizing→StableResizing`{.Agda}) Null resizing implies stable resizing: a stable proposition is resized as a null one, after `lowerNull`{.Agda} has lowered its nullness.
<!--zh-->
**引理** (`NullResizing→StableResizing`{.Agda}) 零化命题降级蕴涵稳定命题降级：先用 `lowerNull`{.Agda} 降低稳定命题的零化性，再把它当作零化命题来降级。
<!--ja-->
**補題** (`NullResizing→StableResizing`{.Agda}) 零化命題リサイズは安定命題リサイズを含意する。`lowerNull`{.Agda} で零化性を下げたうえで、安定な命題を零化命題としてリサイズすればよい。
<!--/-->

```agda
NullResizing→StableResizing : ∀ {ℓ} → NullResizing ℓ → StableResizing ℓ
NullResizing→StableResizing nr A nA = nr A (lowerNull A nA)
```

<!--en-->
**Corollary** (`PropResizing→StableResizing`{.Agda}) Propositional resizing implies stable resizing, again by ignoring the proof of nullness.
<!--zh-->
**推论** (`PropResizing→StableResizing`{.Agda}) 命题降级蕴涵稳定命题降级，理由同样是不理会零化性的证明。
<!--ja-->
**系** (`PropResizing→StableResizing`{.Agda}) 命題リサイズは安定命題リサイズを含意する。ここでも零化性の証明を無視すればよい。
<!--/-->

```agda
PropResizing→StableResizing : ∀ {ℓ} → PropResizing ℓ → StableResizing ℓ
PropResizing→StableResizing pr A _ = pr A
```

<!--en-->
Stable resizing has the same characterization as propositional resizing, now through the lift `liftΩ♯`{.Agda}.

**Lemma** (`StableResizing→isEquivLiftΩ♯`{.Agda}) Under stable resizing, `liftΩ♯`{.Agda} is an equivalence. Its inverse `down`{.Agda} sends a stable proposition `A`{.Agda} to its small copy `sr A nA .fst`{.Agda}. The copy is null at level `ℓ`{.Agda}: `lowerNull`{.Agda} moves the nullness of `A`{.Agda} down to level `ℓ`{.Agda}, and it passes along the equivalence.
<!--zh-->
稳定命题降级有与命题降级同样的刻画，只是现在经由抬升 `liftΩ♯`{.Agda}。

**引理** (`StableResizing→isEquivLiftΩ♯`{.Agda}) 在稳定命题降级之下，`liftΩ♯`{.Agda} 是等价。它的逆 `down`{.Agda} 把稳定命题 `A`{.Agda} 送到它的小副本 `sr A nA .fst`{.Agda}。这个副本在等级 `ℓ`{.Agda} 上是零化的：`lowerNull`{.Agda} 把 `A`{.Agda} 的零化性降到等级 `ℓ`{.Agda}，零化性再沿等价传递。
<!--ja-->
安定命題リサイズにも命題リサイズと同じ特徴づけがある。今度は持ち上げ `liftΩ♯`{.Agda} を通す。

**補題** (`StableResizing→isEquivLiftΩ♯`{.Agda}) 安定命題リサイズのもとでは、`liftΩ♯`{.Agda} は同値である。その逆 `down`{.Agda} は安定な命題 `A`{.Agda} をその小さな複製 `sr A nA .fst`{.Agda} に送る。この複製はレベル `ℓ`{.Agda} で零化命題である。`lowerNull`{.Agda} が `A`{.Agda} の零化性をレベル `ℓ`{.Agda} へ下げ、それが同値に沿って移る。
<!--/-->

```agda
StableResizing→isEquivLiftΩ♯ : ∀ {ℓ} → StableResizing ℓ → isEquiv (liftΩ♯ {ℓ})
StableResizing→isEquivLiftΩ♯ {ℓ} sr = isoToEquiv (iso liftΩ♯ down up-down down-up) .snd
  where
```

<!--en-->
The map `down`{.Agda} pairs the small copy with its nullness, here lowered first by `lowerNull`{.Agda}.
<!--zh-->
映射 `down`{.Agda} 把小副本与它的零化性配成一对，只是这里先用 `lowerNull`{.Agda} 降低零化性。
<!--ja-->
写像 `down`{.Agda} は小さな複製とその零化性を対にする。ここでは先に `lowerNull`{.Agda} で零化性を下げる。
<!--/-->

```agda
  down : Ω♯ (ℓ-suc ℓ) → Ω♯ ℓ
  down (A , nA) = sr A nA .fst
                , λ P d f → equivFun (sr A nA .snd) (lowerNull A nA P d λ p → invEq (sr A nA .snd) (f p))
```

<!--en-->
The two round trips are logical equivalences read off the equivalence supplied by `sr`{.Agda} and the maps `lift`{.Agda} and `lower`{.Agda}, as for `liftHProp`{.Agda}; `Ω♯≡`{.Agda}, at level `ℓ-suc ℓ`{.Agda} and at level `ℓ`{.Agda}, turns them into paths.
<!--zh-->
两条往返是逻辑等价，与 `liftHProp`{.Agda} 的情形一样，由 `sr`{.Agda} 提供的等价以及映射 `lift`{.Agda} 与 `lower`{.Agda} 读出；分别在等级 `ℓ-suc ℓ`{.Agda} 与等级 `ℓ`{.Agda} 上的 `Ω♯≡`{.Agda} 把它们变成路径。
<!--ja-->
二つの往復は論理的同値であり、`liftHProp`{.Agda} の場合と同じく、`sr`{.Agda} の与える同値と写像 `lift`{.Agda}、`lower`{.Agda} から読み取れる。レベル `ℓ-suc ℓ`{.Agda} とレベル `ℓ`{.Agda} での `Ω♯≡`{.Agda} がそれらをパスに変える。
<!--/-->

```agda
  up-down : (P : Ω♯ (ℓ-suc ℓ)) → liftΩ♯ (down P) ≡ P
  up-down (A , nA) = Ω♯≡ {ℓ-suc ℓ} (λ q → invEq (sr A nA .snd) (lower q)) (λ a → lift (equivFun (sr A nA .snd) a))
  down-up : (T : Ω♯ ℓ) → down (liftΩ♯ T) ≡ T
  down-up T = Ω♯≡ (λ q → lower (invEq (sr (liftΩ♯ T .fst) (liftΩ♯ T .snd) .snd) q))
                  (λ q → equivFun (sr (liftΩ♯ T .fst) (liftΩ♯ T .snd) .snd) (lift q))
```

<!--en-->
**Lemma** (`isEquivLiftΩ♯→StableResizing`{.Agda}) Conversely, if `liftΩ♯`{.Agda} is an equivalence, stable resizing holds, by the argument of `isEquivLiftHProp→PropResizing`{.Agda}: the preimage of a stable proposition `A`{.Agda} is a small truth value whose proposition is a copy of `A`{.Agda}.
<!--zh-->
**引理** (`isEquivLiftΩ♯→StableResizing`{.Agda}) 反过来，若 `liftΩ♯`{.Agda} 是等价，则稳定命题降级成立，论证与 `isEquivLiftHProp→PropResizing`{.Agda} 相同：稳定命题 `A`{.Agda} 的原像是一个小真值，它的命题就是 `A`{.Agda} 的副本。
<!--ja-->
**補題** (`isEquivLiftΩ♯→StableResizing`{.Agda}) 逆に、`liftΩ♯`{.Agda} が同値であれば、`isEquivLiftHProp→PropResizing`{.Agda} と同じ議論によって安定命題リサイズが成り立つ。安定な命題 `A`{.Agda} の逆像は小さな真理値であり、その命題が `A`{.Agda} の複製である。
<!--/-->

```agda
isEquivLiftΩ♯→StableResizing : ∀ {ℓ} → isEquiv (liftΩ♯ {ℓ}) → StableResizing ℓ
isEquivLiftΩ♯→StableResizing {ℓ} h A nA = T .fst , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ T .fst ⟩isProp
    (λ a → lower (subst ⟨_⟩♯ (sym p) a)) (λ t → subst ⟨_⟩♯ p (lift t))
  where
```

<!--en-->
As before, `T`{.Agda} is the preimage and `p`{.Agda} the path given by `secEq`{.Agda}.
<!--zh-->
与前面一样，`T`{.Agda} 是原像，`p`{.Agda} 是 `secEq`{.Agda} 给出的路径。
<!--ja-->
前と同じく、`T`{.Agda} は逆像、`p`{.Agda} は `secEq`{.Agda} の与えるパスである。
<!--/-->

```agda
  T : Ω♯ ℓ
  T = invEq (liftΩ♯ , h) (A , nA)
  p : liftΩ♯ T ≡ (A , nA)
  p = secEq (liftΩ♯ , h) (A , nA)
```

<!--en-->
**Corollary** (`StableResizing↔isEquivLiftΩ♯`{.Agda}) Stable resizing holds exactly when the lift `liftΩ♯`{.Agda} from the small truth values to the stable propositions `Ω♯ (ℓ-suc ℓ)`{.Agda} is an equivalence.
<!--zh-->
**推论** (`StableResizing↔isEquivLiftΩ♯`{.Agda}) 稳定命题降级成立，恰好当从小真值到稳定命题 `Ω♯ (ℓ-suc ℓ)`{.Agda} 的抬升 `liftΩ♯`{.Agda} 是等价。
<!--ja-->
**系** (`StableResizing↔isEquivLiftΩ♯`{.Agda}) 安定命題リサイズが成り立つのは、小さな真理値から安定な命題 `Ω♯ (ℓ-suc ℓ)`{.Agda} への持ち上げ `liftΩ♯`{.Agda} が同値であるときであり、そのときに限る。
<!--/-->

```agda
StableResizing↔isEquivLiftΩ♯ : ∀ {ℓ} → (StableResizing ℓ → isEquiv (liftΩ♯ {ℓ})) × (isEquiv (liftΩ♯ {ℓ}) → StableResizing ℓ)
StableResizing↔isEquivLiftΩ♯ = StableResizing→isEquivLiftΩ♯ , isEquivLiftΩ♯→StableResizing
```

<!--en-->
Null resizing lies between the two principles of this section. It has no lift of its own in the chain: its characterization is by objects, in the section on sheaves one level up below.
<!--zh-->
零化命题降级介于本节的两条原理之间。它在链上没有自己的抬升：它的刻画借助对象给出，见下文关于高一级的层的一节。
<!--ja-->
零化命題リサイズは本節の二つの原理の間にある。それは鎖の上に自分の持ち上げをもたず、その特徴づけは対象によって与えられる。下の一つ上のレベルの層についての節で述べる。
<!--/-->

<!--en-->
## Small types of truth values

The third question asks for a size, not for copies: a type at level `ℓ`{.Agda} that presents all truth values of a row at once.

**Definition** (`ΩResizing`{.Agda}) [Ω-resizing]{.term-intro #omega-resizing} at level `ℓ`{.Agda} says that `hProp ℓ`{.Agda} is essentially small.
<!--zh-->
## 小的真值类型

第三个问题要求的是尺寸，而不是副本：等级 `ℓ`{.Agda} 上的一个类型，一次呈现一行中的所有真值。

**定义** (`ΩResizing`{.Agda}) 等级 `ℓ`{.Agda} 上的 [Ω 降级]{.term-intro #omega-resizing}说 `hProp ℓ`{.Agda} 本质上是小的。
<!--ja-->
## 小さな真理値の型

第三の問いが求めるのは複製ではなく大きさである。一つの行のすべての真理値を一度に提示する、レベル `ℓ`{.Agda} の型である。

**定義** (`ΩResizing`{.Agda}) レベル `ℓ`{.Agda} の [Ω リサイズ]{.term-intro #omega-resizing}は、`hProp ℓ`{.Agda} が本質的に小さいことを述べる。
<!--/-->

```agda
ΩResizing : (ℓ : Level) → Type (ℓ-suc ℓ)
ΩResizing ℓ = isEssSmall (hProp ℓ)
```

<!--en-->
**Definition** (`Ω♯Resizing`{.Agda}) [Ω♯-resizing]{.term-intro #omega-not-not-resizing} is the statement `Ω♯Resizing ℓ`{.Agda} that the small truth values `Ω♯ ℓ`{.Agda} form an essentially small type.
<!--zh-->
**定义** (`Ω♯Resizing`{.Agda}) [Ω♯ 降级]{.term-intro #omega-not-not-resizing}是小真值 `Ω♯ ℓ`{.Agda} 构成本质上小的类型这一陈述 `Ω♯Resizing ℓ`{.Agda}。
<!--ja-->
**定義** (`Ω♯Resizing`{.Agda}) [Ω♯ リサイズ]{.term-intro #omega-not-not-resizing}とは、小さな真理値 `Ω♯ ℓ`{.Agda} が本質的に小さな型をなすという主張 `Ω♯Resizing ℓ`{.Agda} である。
<!--/-->

```agda
Ω♯Resizing : (ℓ : Level) → Type (ℓ-suc ℓ)
Ω♯Resizing ℓ = isEssSmall (Ω♯ ℓ)
```

<!--en-->
The small truth values are the stable propositions at level `ℓ`{.Agda}, so Ω♯-resizing says that the stable propositions of a level are small; de Jong and Escardó call it Ω¬¬-resizing. The statement is itself a null proposition: if a small copy of `Ω♯ ℓ`{.Agda} exists under every proof of an irrefutable proposition, gluing those copies gives one outright. Its internal form therefore says nothing less than the external one.

Copies one level down and smallness ask for different data. In the figure, null resizing `nr`{.Agda} sends each truth value $(P_i, n_i)$ of $\Omega_{\sharp}{}^{+}\,\ell$, a proposition with its proof of nullness, to a small proposition $Q_i$ and an equivalence $e_i$; Ω♯-resizing gives one type $\Omega$ at level $\ell$ and one equivalence $e$, under which each small truth value $T_i$ has a code $c_i$.
<!--zh-->
小真值就是等级 `ℓ`{.Agda} 上的稳定命题，所以 Ω♯ 降级说的是一个等级上的稳定命题是小的；de Jong 与 Escardó 称之为 Ω¬¬ 降级。这个陈述本身是零化命题：如果在某个不可反驳命题的每个证明之下，`Ω♯ ℓ`{.Agda} 都有小副本，那么把这些副本粘合起来就直接得到一个。因此它的内部形式说的并不比外部形式少。

低一级的副本与小，要求的是不同的数据。图中的零化命题降级 `nr`{.Agda} 把 $\Omega_{\sharp}{}^{+}\,\ell$ 的每个真值 $(P_i, n_i)$ (一个命题连同它的零化性证明) 送到小命题 $Q_i$ 与等价 $e_i$；Ω♯ 降级则给出等级 $\ell$ 上的一个类型 $\Omega$ 与一个等价 $e$，在它之下每个小真值 $T_i$ 都有编码 $c_i$。
<!--ja-->
小さな真理値はレベル `ℓ`{.Agda} の安定な命題なので、Ω♯ リサイズは、一つのレベルの安定な命題が小さいことを述べる。de Jong と Escardó はこれを Ω¬¬ リサイズと呼ぶ。この主張はそれ自体が零化命題である。反論不能な命題のどの証明のもとでも `Ω♯ ℓ`{.Agda} に小さな複製があるなら、それらを貼り合わせると直接一つ得られる。したがってその内部の形は外部の形より少ないことを述べてはいない。

一つ下のレベルの複製と小ささは、異なるデータを求める。図中の零化命題リサイズ `nr`{.Agda} は、$\Omega_{\sharp}{}^{+}\,\ell$ の各真理値 $(P_i, n_i)$、すなわち命題とその零化性の証明を、小さな命題 $Q_i$ と同値 $e_i$ に送る。Ω♯ リサイズは、レベル $\ell$ の一つの型 $\Omega$ と一つの同値 $e$ を与え、そのもとで各小さな真理値 $T_i$ は符号 $c_i$ をもつ。
<!--/-->

<figure class="book-diagram type-comparison resizing-comparison" id="fig-pointwise-and-size" aria-describedby="fig-pointwise-and-size-caption">
<section class="diagram-panel resizing-case">
<!--en-->
<p class="type-comparison-title"><strong>null resizing</strong></p>
<!--zh-->
<p class="type-comparison-title"><strong>零化命题降级</strong></p>
<!--ja-->
<p class="type-comparison-title"><strong>零化命題リサイズ</strong></p>
<!--/-->
<!--en-->
<p class="resizing-note">Null resizing replaces each null proposition by a type-equivalent copy one universe level down.</p>
<!--zh-->
<p class="resizing-note">零化命题降级为每个零化命题在低一个宇宙等级中选取一个类型等价的副本。</p>
<!--ja-->
<p class="resizing-note">零化命題リサイズは、各零化命題を一つ下の宇宙レベルにある型同値な複製で置き換える。</p>
<!--/-->

$$\mathit{nr} : \operatorname{NullResizing}\,\ell$$

<div class="resizing-scene">
<div class="resizing-label">

$$(P_i,n_i) : \Omega_{\sharp}{}^{+}\,\ell$$

</div>
<div></div>
<div class="resizing-label">

$$Q_i : \operatorname{hProp}\,\ell$$

</div>
<div class="diagram-space resizing-type">

$$\langle P_1\rangle$$

</div>
<div class="resizing-bridge">

$$\overset{e_1}{\simeq}$$

</div>
<div class="diagram-space resizing-type">

$$\langle Q_1\rangle$$

</div>
<div class="diagram-space resizing-type">

$$\langle P_2\rangle$$

</div>
<div class="resizing-bridge">

$$\overset{e_2}{\simeq}$$

</div>
<div class="diagram-space resizing-type">

$$\langle Q_2\rangle$$

</div>
<div class="resizing-label">

$$\vdots$$

</div>
<div></div>
<div class="resizing-label">

$$\vdots$$

</div>
</div>

$$\mathit{nr}\,P_i\,n_i = (Q_i,e_i)$$

</section>
<section class="diagram-panel resizing-case">
<!--en-->
<p class="type-comparison-title"><strong>Ω♯-resizing</strong></p>
<!--zh-->
<p class="type-comparison-title"><strong>Ω♯ 降级</strong></p>
<!--ja-->
<p class="type-comparison-title"><strong>Ω♯ リサイズ</strong></p>
<!--/-->
<!--en-->
<p class="resizing-note">Ω♯-resizing presents the whole type of small truth values by a type one universe level down.</p>
<!--zh-->
<p class="resizing-note">Ω♯ 降级用低一个宇宙等级中的一个类型呈现小真值的整个类型。</p>
<!--ja-->
<p class="resizing-note">Ω♯ リサイズは、小さな真理値の型全体を一つ下の宇宙レベルの型で提示する。</p>
<!--/-->

$$(\Omega,e) : \Omega_{\sharp}\operatorname{Resizing}\,\ell$$

<div class="resizing-scene resizing-whole">
<div class="diagram-space resizing-universe">

$$\Omega_{\sharp}\,\ell$$

<div class="resizing-points">
<div class="resizing-point">

$$T_1$$

</div>
<div class="resizing-point">

$$T_2$$

</div>
<div class="resizing-point">

$$\cdots$$

</div>
</div>
</div>
<div class="resizing-bridge">

$$\overset{e}{\simeq}$$

</div>
<div class="diagram-space resizing-universe">

$$\Omega : \operatorname{Type}_{\ell}$$

<div class="resizing-points">
<div class="resizing-point">

$$c_1$$

</div>
<div class="resizing-point">

$$c_2$$

</div>
<div class="resizing-point">

$$\cdots$$

</div>
</div>
</div>
</div>

$$c_i = \operatorname{invEq}\,e\,T_i : \Omega$$

</section>
<figcaption id="fig-pointwise-and-size-caption">
<!--en-->
Copying each null proposition and presenting the whole type of small truth values ask for different data
<!--zh-->
逐个复制零化命题与呈现小真值的整个类型，要求的是不同的数据
<!--ja-->
零化命題を一つずつ複製することと小さな真理値の型全体を提示することは、異なるデータを要求する
<!--/-->
</figcaption>
</figure>

<!--en-->
Under Ω-resizing, a quantification over all propositions at level `ℓ`{.Agda} can run over their codes instead. Nullness is such a quantification, so the small truth values become small as well.

**Lemma** (`ΩResizing→Ω♯Resizing`{.Agda}) Ω-resizing implies Ω♯-resizing.
<!--zh-->
在 Ω 降级之下，对等级 `ℓ`{.Agda} 上所有命题的量化可以改为对它们的编码的量化。零化性正是这样的量化，所以小真值也变成小的。

**引理** (`ΩResizing→Ω♯Resizing`{.Agda}) Ω 降级蕴涵 Ω♯ 降级。
<!--ja-->
Ω リサイズのもとでは、レベル `ℓ`{.Agda} のすべての命題にわたる量化を、それらの符号にわたる量化に置き換えられる。零化性はそのような量化なので、小さな真理値も小さくなる。

**補題** (`ΩResizing→Ω♯Resizing`{.Agda}) Ω リサイズは Ω♯ リサイズを含意する。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( compEquiv )
open import Cubical.Data.Sigma using ( Σ-cong-equiv-snd; Σ-cong-equiv-fst )

ΩResizing→Ω♯Resizing : ∀ {ℓ} → ΩResizing ℓ → Ω♯Resizing ℓ
```

<!--en-->
**Proof** Let a type `X`{.Agda} at level `ℓ`{.Agda} with `e : X ≃ hProp ℓ`{.Agda} be given. A small truth value is a proposition together with a proof of nullness. Replace the proposition by its code in `X`{.Agda} (`Σ-cong-equiv-fst`{.Agda}), and the proof of nullness by an equivalent proof `smallNull`{.Agda} that quantifies over codes (`Σ-cong-equiv-snd`{.Agda}). The resulting pairs form a type at level `ℓ`{.Agda}.
<!--zh-->
**证明** 给定等级 `ℓ`{.Agda} 上的类型 `X`{.Agda} 以及 `e : X ≃ hProp ℓ`{.Agda}。小真值是命题与零化性证明组成的对。把命题换成它在 `X`{.Agda} 中的编码 (`Σ-cong-equiv-fst`{.Agda})，把零化性证明换成量化编码的等价证明 `smallNull`{.Agda} (`Σ-cong-equiv-snd`{.Agda})。所得的对构成等级 `ℓ`{.Agda} 上的类型。
<!--ja-->
**証明** レベル `ℓ`{.Agda} の型 `X`{.Agda} と `e : X ≃ hProp ℓ`{.Agda} が与えられたとする。小さな真理値は、命題と零化性の証明の対である。命題を `X`{.Agda} におけるその符号に置き換え (`Σ-cong-equiv-fst`{.Agda})、零化性の証明を、符号にわたって量化する同値な証明 `smallNull`{.Agda} に置き換える (`Σ-cong-equiv-snd`{.Agda})。得られる対はレベル `ℓ`{.Agda} の型をなす。
<!--/-->

```agda
ΩResizing→Ω♯Resizing {ℓ} (X , e) = (Σ[ x ∶ X ] smallNull (equivFun e x))
  , compEquiv (Σ-cong-equiv-snd λ x → invEquiv (null≃ (equivFun e x))) (Σ-cong-equiv-fst e)
  where
```

<!--en-->
The type `smallNull Q`{.Agda} is the nullness of `Q`{.Agda} with the irrefutable propositions given by their codes `x`{.Agda}; it lies at level `ℓ`{.Agda}.
<!--zh-->
类型 `smallNull Q`{.Agda} 是 `Q`{.Agda} 的零化性，其中不可反驳命题由它们的编码 `x`{.Agda} 给出；它位于等级 `ℓ`{.Agda}。
<!--ja-->
型 `smallNull Q`{.Agda} は、反論不能な命題をその符号 `x`{.Agda} で与えた `Q`{.Agda} の零化性であり、レベル `ℓ`{.Agda} にある。
<!--/-->

```agda
  smallNull : hProp ℓ → Type ℓ
  smallNull Q = (x : X) → isIrrefutable (equivFun e x) → (⟨ equivFun e x ⟩ → ⟨ Q ⟩) → ⟨ Q ⟩
```

<!--en-->
Both forms of nullness are propositions, so maps in the two directions give the equivalence `null≃`{.Agda}. Forwards, nullness is applied to the decoded propositions. Backwards, a proposition `P`{.Agda} is the decoding of its code `invEq e P`{.Agda} up to the path `secEq e P`{.Agda}, along which the irrefutability and the map are transported.
<!--zh-->
两种形式的零化性都是命题，所以两个方向的映射给出等价 `null≃`{.Agda}。正向把零化性用于解码所得的命题。反向时，命题 `P`{.Agda} 在路径 `secEq e P`{.Agda} 的意义下是其编码 `invEq e P`{.Agda} 的解码，不可反驳性与映射沿这条路径搬运。
<!--ja-->
二つの形の零化性はどちらも命題なので、二つの向きの写像が同値 `null≃`{.Agda} を与える。順方向では、零化性を復号した命題に適用する。逆方向では、命題 `P`{.Agda} はパス `secEq e P`{.Agda} を除いてその符号 `invEq e P`{.Agda} の復号であり、反論不能性と写像をこのパスに沿って運ぶ。
<!--/-->

```agda
  null≃ : (Q : hProp ℓ) → isNull ℓ Q ≃ smallNull Q
  null≃ Q = propBiimpl→Equiv (isPropIsNull ℓ Q) (isPropΠ2 λ _ _ → isProp→ ⟨ Q ⟩isProp)
    (λ n x → n (equivFun e x))
    (λ m P d f → m (invEq e P) (subst isIrrefutable (sym (secEq e P)) d)
                   (λ q → f (subst ⟨_⟩ (secEq e P) q)))
```

<!--en-->
## Small codes for small truth values

A construction that has to stay at level `ℓ`{.Agda} cannot range over `Ω♯ ℓ`{.Agda}, which lies at level `ℓ-suc ℓ`{.Agda}. Ω♯-resizing gives the small truth values a copy `Ω`{.Agda} at level `ℓ`{.Agda}, so a truth value can be replaced by its code. The module below fixes an instance `Ω♯r`{.Agda} and states the encoding and its basic laws once.
<!--zh-->
## 小真值的小编码

必须停留在等级 `ℓ`{.Agda} 的构造不能遍及位于等级 `ℓ-suc ℓ`{.Agda} 的 `Ω♯ ℓ`{.Agda}。Ω♯ 降级为小真值提供等级 `ℓ`{.Agda} 上的副本 `Ω`{.Agda}，于是真值可以换成它的编码。下面的模块固定一个实例 `Ω♯r`{.Agda}，把编码及其基本规律一次性陈述清楚。
<!--ja-->
## 小さな真理値の小さな符号

レベル `ℓ`{.Agda} にとどまらなければならない構成は、レベル `ℓ-suc ℓ`{.Agda} にある `Ω♯ ℓ`{.Agda} を範囲にとれない。Ω♯ リサイズは小さな真理値にレベル `ℓ`{.Agda} の複製 `Ω`{.Agda} を与えるので、真理値をその符号で置き換えられる。次のモジュールは実例 `Ω♯r`{.Agda} を固定し、符号化とその基本法則を一度だけ述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Encoding {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`Ω`{.Agda} `decode`{.Agda} `code`{.Agda})

- `Ω`{.Agda} is the small type given by `Ω♯r`{.Agda}.
- `decode`{.Agda} is the forward map of its equivalence with `Ω♯ ℓ`{.Agda}.
- `code`{.Agda} is the inverse map.
<!--zh-->
**构造** (`Ω`{.Agda} `decode`{.Agda} `code`{.Agda})

- `Ω`{.Agda} 是 `Ω♯r`{.Agda} 给出的小类型。
- `decode`{.Agda} 是它与 `Ω♯ ℓ`{.Agda} 之间等价的正向映射。
- `code`{.Agda} 是逆映射。
<!--ja-->
**構成** (`Ω`{.Agda} `decode`{.Agda} `code`{.Agda})

- `Ω`{.Agda} は `Ω♯r`{.Agda} の与える小さな型である。
- `decode`{.Agda} は `Ω♯ ℓ`{.Agda} との同値の順方向の写像である。
- `code`{.Agda} は逆写像である。
<!--/-->

```agda
  Ω : Type ℓ
  Ω = Ω♯r .fst

  decode : Ω → Ω♯ ℓ
  decode = equivFun (Ω♯r .snd)
```

<!--en-->
The map `code`{.Agda} is the inverse of that equivalence.
<!--zh-->
映射 `code`{.Agda} 是这个等价的逆。
<!--ja-->
写像 `code`{.Agda} は、その同値の逆である。
<!--/-->

```agda
  code : Ω♯ ℓ → Ω
  code = invEq (Ω♯r .snd)
```

<!--en-->
**Construction** (`decode-code`{.Agda} `isSetΩ`{.Agda})

- `decode-code`{.Agda} says that decoding a code returns the truth value, by `secEq`{.Agda}.
- `isSetΩ`{.Agda} says that `Ω`{.Agda} is a set, because it is equivalent to the set `Ω♯ ℓ`{.Agda}.
<!--zh-->
**构造** (`decode-code`{.Agda} `isSetΩ`{.Agda})

- `decode-code`{.Agda} 说明，由 `secEq`{.Agda}，对编码解码得回原来的真值。
- `isSetΩ`{.Agda} 说明 `Ω`{.Agda} 是集合，因为它等价于集合 `Ω♯ ℓ`{.Agda}。
<!--ja-->
**構成** (`decode-code`{.Agda} `isSetΩ`{.Agda})

- `decode-code`{.Agda} は、`secEq`{.Agda} により、符号を復号するともとの真理値に戻ることである。
- `isSetΩ`{.Agda} は、`Ω`{.Agda} が集合 `Ω♯ ℓ`{.Agda} と同値なので集合であることである。
<!--/-->

```agda
  decode-code : (Q : Ω♯ ℓ) → decode (code Q) ≡ Q
  decode-code = secEq (Ω♯r .snd)

  isSetΩ : isSet Ω
  isSetΩ = isOfHLevelRespectEquiv 2 (invEquiv (Ω♯r .snd)) (isSetHProp♯ ℓ ℓ)
```

</div>
</details>

<!--en-->
## Excluded middle and resizing

The first column implies the principles of its row. A type equivalent to the Booleans is small, so the external principles at level `ℓ`{.Agda} give smallness; taken one level up, they give invariance.

**Construction** (`LEM→ΩResizing`{.Agda} `WLEM→Ω♯Resizing`{.Agda}) Excluded middle and its weak form at level `ℓ`{.Agda} give the smallness of their row, with the Booleans lifted to level `ℓ`{.Agda} as the small copy.

- `LEM→ΩResizing`{.Agda} uses `bit`{.Agda}, an equivalence onto `hProp ℓ`{.Agda} under excluded middle (`LEM→isEquivBit`{.Agda});
- `WLEM→Ω♯Resizing`{.Agda} uses `bit♯`{.Agda}, an equivalence onto `Ω♯ ℓ`{.Agda} under weak excluded middle (`WLEM→isEquivBit♯`{.Agda}).
<!--zh-->
## 排中律与降级

第一列蕴涵它所在那一行的原理。与布尔值等价的类型是小的，所以等级 `ℓ`{.Agda} 上的外部原理给出小性；取在高一级时，它们给出不变性。

**构造** (`LEM→ΩResizing`{.Agda} `WLEM→Ω♯Resizing`{.Agda}) 等级 `ℓ`{.Agda} 上的排中律及其弱形式给出它们那一行的小性，小副本是抬升到等级 `ℓ`{.Agda} 的布尔值。

- `LEM→ΩResizing`{.Agda} 使用 `bit`{.Agda}，它在排中律之下是到 `hProp ℓ`{.Agda} 的等价 (`LEM→isEquivBit`{.Agda})；
- `WLEM→Ω♯Resizing`{.Agda} 使用 `bit♯`{.Agda}，它在弱排中律之下是到 `Ω♯ ℓ`{.Agda} 的等价 (`WLEM→isEquivBit♯`{.Agda})。
<!--ja-->
## 排中律とリサイズ

第一の列は、その行の原理を含意する。ブール値と同値な型は小さいので、レベル `ℓ`{.Agda} の外部の原理は小ささを与え、一つ上のレベルでとれば不変性を与える。

**構成** (`LEM→ΩResizing`{.Agda} `WLEM→Ω♯Resizing`{.Agda}) レベル `ℓ`{.Agda} の排中律とその弱い形は、その行の小ささを与える。小さな複製は、レベル `ℓ`{.Agda} へ持ち上げたブール値である。

- `LEM→ΩResizing`{.Agda} は `bit`{.Agda} を使う。これは排中律のもとで `hProp ℓ`{.Agda} への同値である (`LEM→isEquivBit`{.Agda})。
- `WLEM→Ω♯Resizing`{.Agda} は `bit♯`{.Agda} を使う。これは弱排中律のもとで `Ω♯ ℓ`{.Agda} への同値である (`WLEM→isEquivBit♯`{.Agda})。
<!--/-->

```agda
LEM→ΩResizing : ∀ {ℓ} → LEM ℓ → ΩResizing ℓ
LEM→ΩResizing {ℓ} em = Lift {ℓ-zero} {ℓ} Bool , bit , LEM→isEquivBit em

WLEM→Ω♯Resizing : ∀ {ℓ} → WLEM ℓ → Ω♯Resizing ℓ
WLEM→Ω♯Resizing {ℓ} wem = Lift {ℓ-zero} {ℓ} Bool , bit♯ , WLEM→isEquivBit♯ wem
```

<!--en-->
**Construction** (`LEM→PropResizing`{.Agda} `WLEM→StableResizing`{.Agda}) One level up, excluded middle and its weak form give the invariance of their row. A proposition that is null for level `ℓ`{.Agda} and decided in the sheaf existential has a copy (`decided-small`{.Agda}), so it suffices to supply the nullness and the decision.

- `LEM→PropResizing`{.Agda} lowers excluded middle at level `ℓ-suc ℓ`{.Agda} to level `ℓ`{.Agda} (`lowerLEM`{.Agda}), under which every proposition is null for level `ℓ`{.Agda} (`LEM→isNull`{.Agda}); the decision is that of the proposition itself.
- `WLEM→StableResizing`{.Agda} takes the nullness of a stable proposition `A`{.Agda} for level `ℓ`{.Agda} from `lowerNull`{.Agda}. Weak excluded middle at level `ℓ-suc ℓ`{.Agda} either refutes `A`{.Agda} or proves its double negation, and then `A`{.Agda} holds by stability (`null→stable`{.Agda}).
<!--zh-->
**构造** (`LEM→PropResizing`{.Agda} `WLEM→StableResizing`{.Agda}) 取在高一级时，排中律及其弱形式给出它们那一行的不变性。相对于等级 `ℓ`{.Agda} 为零化、且在层化存在量化中被判定的命题有副本 (`decided-small`{.Agda})，所以只需提供零化性与判定。

- `LEM→PropResizing`{.Agda} 把等级 `ℓ-suc ℓ`{.Agda} 上的排中律降到等级 `ℓ`{.Agda} (`lowerLEM`{.Agda})，在它之下每个命题相对于等级 `ℓ`{.Agda} 都是零化的 (`LEM→isNull`{.Agda})；判定就是该命题本身的判定。
- `WLEM→StableResizing`{.Agda} 由 `lowerNull`{.Agda} 得到稳定命题 `A`{.Agda} 相对于等级 `ℓ`{.Agda} 的零化性。等级 `ℓ-suc ℓ`{.Agda} 上的弱排中律要么反驳 `A`{.Agda}，要么证明它的双重否定，而后者之下 `A`{.Agda} 由稳定性成立 (`null→stable`{.Agda})。
<!--ja-->
**構成** (`LEM→PropResizing`{.Agda} `WLEM→StableResizing`{.Agda}) 一つ上のレベルでとると、排中律とその弱い形はその行の不変性を与える。レベル `ℓ`{.Agda} に関して零化命題であり、層化存在量化の中で判定される命題は複製をもつ (`decided-small`{.Agda}) ので、零化性と判定を与えればよい。

- `LEM→PropResizing`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の排中律をレベル `ℓ`{.Agda} へ下ろす (`lowerLEM`{.Agda})。そのもとではすべての命題がレベル `ℓ`{.Agda} に関して零化命題である (`LEM→isNull`{.Agda})。判定は命題そのものの判定である。
- `WLEM→StableResizing`{.Agda} は、安定な命題 `A`{.Agda} のレベル `ℓ`{.Agda} に関する零化性を `lowerNull`{.Agda} から得る。レベル `ℓ-suc ℓ`{.Agda} の弱排中律は `A`{.Agda} を反駁するか、その二重否定を証明し、後者の場合には安定性によって `A`{.Agda} が成り立つ (`null→stable`{.Agda})。
<!--/-->

```agda
LEM→PropResizing : ∀ {ℓ} → LEM (ℓ-suc ℓ) → PropResizing ℓ
LEM→PropResizing em A = decided-small A (LEM→isNull (lowerLEM em) A) ∣ em A ∣♯

WLEM→StableResizing : ∀ {ℓ} → WLEM (ℓ-suc ℓ) → StableResizing ℓ
WLEM→StableResizing wem A nA = decided-small A (lowerNull A nA)
  ∣ ⊎-rec inr (λ nna → inl (null→stable (A , nA) nna)) (wem A) ∣♯
```

<!--en-->
So in each row excluded middle implies the resizing principles of its row: at level `ℓ`{.Agda} smallness, and at level `ℓ-suc ℓ`{.Agda}, which also gives level `ℓ`{.Agda}, both smallness and invariance.
<!--zh-->
所以在每一行中，排中律蕴涵它那一行的降级原理：取在等级 `ℓ`{.Agda} 时给出小性；取在等级 `ℓ-suc ℓ`{.Agda} 时，由于它也给出等级 `ℓ`{.Agda} 上的排中律，所以同时给出小性与不变性。
<!--ja-->
したがって各行で、排中律はその行のリサイズの原理を含意する。レベル `ℓ`{.Agda} でとれば小ささを、レベル `ℓ-suc ℓ`{.Agda} でとれば、それはレベル `ℓ`{.Agda} の排中律も与えるので、小ささと不変性の両方を与える。
<!--/-->

<!--en-->
## Sheaves one level up and resizing

The preceding chapter showed that, for a set with stable identity, the extraction principle is the sheaf condition one level up. An irrefutable proposition at level `ℓ`{.Agda} stays irrefutable when it is lifted, so a sheaf one level up is also a sheaf for level `ℓ`{.Agda}. The converse is the question of this section: when does a sheaf for level `ℓ`{.Agda} at level `ℓ-suc ℓ`{.Agda} remain a sheaf for the tests at its own level? Asked of every set with stable identity at once, the answer is null resizing; asked of the small truth values `Ω♯ ℓ`{.Agda} alone, it is stable resizing. Asked of the [cumulative hierarchy]{.term-ref #cumulative-hierarchy}, it is the [description principle]{.term-ref #description-principle}, one of the two assumptions of the book.

**Definition** (`SheafLift`{.Agda}) The [sheaf lift]{.term-intro #sheaf-lift} at level `ℓ`{.Agda} says that every set at level `ℓ-suc ℓ`{.Agda} with stable identity that is a sheaf for level `ℓ`{.Agda} is a sheaf one level up.
<!--zh-->
## 高一级的层与降级

上一章证明了：对有稳定相等的集合，提取原理就是在高一级上的[层]{.term-ref #sheaf}条件。等级 `ℓ`{.Agda} 上的不可反驳命题抬升后仍不可反驳，所以高一级的层也是相对于等级 `ℓ`{.Agda} 的[层]{.term-ref #sheaf}。本节的问题是反方向：等级 `ℓ-suc ℓ`{.Agda} 上相对于等级 `ℓ`{.Agda} 的[层]{.term-ref #sheaf}，何时对自身等级上的检验仍是[层]{.term-ref #sheaf}？若对所有有稳定相等的集合同时提问，答案是零化命题降级；若只对小真值 `Ω♯ ℓ`{.Agda} 提问，答案是稳定命题降级。若对[累积层级]{.term-ref #cumulative-hierarchy}提问，答案就是本书的两个假设之一，[描述原理]{.term-ref #description-principle}。

**定义** (`SheafLift`{.Agda}) 等级 `ℓ`{.Agda} 上的[层抬升]{.term-intro #sheaf-lift}说：等级 `ℓ-suc ℓ`{.Agda} 上每个有稳定相等、且相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}的集合，都是高一级的层。
<!--ja-->
## 一つ上のレベルの層とリサイズ

前章では、安定な相等をもつ集合について、抽出原理が一つ上のレベルでの層条件であることを示した。レベル `ℓ`{.Agda} の反論不能な命題は持ち上げても反論不能なので、一つ上のレベルの層はレベル `ℓ`{.Agda} に関する層でもある。本節の問いはその逆である。レベル `ℓ-suc ℓ`{.Agda} にあるレベル `ℓ`{.Agda} に関する層は、いつ自分のレベルの検査に関しても層であり続けるか。安定な相等をもつすべての集合について一度に問えば、答えは零化命題リサイズである。小さな真理値 `Ω♯ ℓ`{.Agda} だけについて問えば、答えは安定命題リサイズである。[累積階層]{.term-ref #cumulative-hierarchy}について問えば、答えは本書の二つの仮定の一つ、[記述原理]{.term-ref #description-principle}である。

**定義** (`SheafLift`{.Agda}) レベル `ℓ`{.Agda} の[層の持ち上げ]{.term-intro #sheaf-lift}とは、レベル `ℓ-suc ℓ`{.Agda} の集合で、安定な相等をもちレベル `ℓ`{.Agda} に関して層であるものが、すべて一つ上のレベルの層であることをいう。
<!--/-->

```agda
SheafLift : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
SheafLift ℓ = (X : Type (ℓ-suc ℓ)) → isSet X → isSheaf ℓ X → Stable≡ X → isSheaf (ℓ-suc ℓ) X
```

<!--en-->
**Lemma** (`NullResizing→SheafLift`{.Agda}) Null resizing implies the sheaf lift.
<!--zh-->
**引理** (`NullResizing→SheafLift`{.Agda}) 零化命题降级蕴涵层抬升。
<!--ja-->
**補題** (`NullResizing→SheafLift`{.Agda}) 零化命題リサイズは層の持ち上げを含意する。
<!--/-->

```agda
NullResizing→SheafLift : ∀ {ℓ} → NullResizing ℓ → SheafLift ℓ
```

<!--en-->
**Proof** Let `X`{.Agda} be a set with stable identity that is a sheaf for level `ℓ`{.Agda}. By `extraction→sheaf`{.Agda} it suffices to prove the extraction principle for `X`{.Agda}.
<!--zh-->
**证明** 设 `X`{.Agda} 是有稳定相等、且相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}的集合。由 `extraction→sheaf`{.Agda}，只需对 `X`{.Agda} 证明提取原理。
<!--ja-->
**証明** `X`{.Agda} を、安定な相等をもちレベル `ℓ`{.Agda} に関して層である集合とする。`extraction→sheaf`{.Agda} により、`X`{.Agda} について抽出原理を示せばよい。
<!--/-->

```agda
NullResizing→SheafLift {ℓ} nr X setX sX st = extraction→sheaf X setX st extract
  where
```

<!--en-->
Let a unique predicate `φ`{.Agda}, with uniqueness `u`{.Agda}, and an irrefutable existence `nn`{.Agda} be given. The proposition `W`{.Agda} of its solutions is null for level `ℓ`{.Agda}, as shown below, and null resizing gives it a small copy; `null→stableˢ`{.Agda} then removes the double negation from the truncated existence.
<!--zh-->
给定唯一谓词 `φ`{.Agda} 及其唯一性 `u`{.Agda}，以及不可反驳的存在 `nn`{.Agda}。由下文，其解构成的命题 `W`{.Agda} 相对于等级 `ℓ`{.Agda} 是零化命题，零化命题降级为它提供小副本；于是 `null→stableˢ`{.Agda} 去掉截断存在上的双重否定。
<!--ja-->
一意性 `u`{.Agda} をもつ述語 `φ`{.Agda} と、反論不能な存在 `nn`{.Agda} が与えられたとする。その解の命題 `W`{.Agda} は、下で示すようにレベル `ℓ`{.Agda} に関して零化命題であり、零化命題リサイズがそれに小さな複製を与える。そこで `null→stableˢ`{.Agda} が切り詰めた存在から二重否定を外す。
<!--/-->

```agda
  extract : Extraction X
  extract φ u nn = null→stableˢ W (nr W nW) nW λ k → nn (rec₁ isProp⊥ k)
    where
```

<!--en-->
The proposition `W`{.Agda} is `solutions φ u`{.Agda}. As a type it restricts the sheaf `X`{.Agda} by a family of null propositions, so it is a sheaf for level `ℓ`{.Agda} (`isSheafΣnull`{.Agda}): each `φ y`{.Agda} is null for level `ℓ-suc ℓ`{.Agda}, hence for level `ℓ`{.Agda} (`lowerNull`{.Agda}). A proposition that is a sheaf is null (`isSheaf→null`{.Agda}).
<!--zh-->
命题 `W`{.Agda} 就是 `solutions φ u`{.Agda}。作为类型，它是[层]{.term-ref #sheaf} `X`{.Agda} 按一族零化命题的限制，所以相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf} (`isSheafΣnull`{.Agda})：每个 `φ y`{.Agda} 相对于等级 `ℓ-suc ℓ`{.Agda} 是零化的，因而相对于等级 `ℓ`{.Agda} 也是零化的 (`lowerNull`{.Agda})。是[层]{.term-ref #sheaf}的命题是零化命题 (`isSheaf→null`{.Agda})。
<!--ja-->
命題 `W`{.Agda} は `solutions φ u`{.Agda} である。型としては層 `X`{.Agda} を零化命題の族で制限したものなので、レベル `ℓ`{.Agda} に関して層である (`isSheafΣnull`{.Agda})。各 `φ y`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} に関して零化命題であり、したがってレベル `ℓ`{.Agda} に関しても零化命題である (`lowerNull`{.Agda})。層である命題は零化命題である (`isSheaf→null`{.Agda})。
<!--/-->

```agda
    W : hProp (ℓ-suc ℓ)
    W = solutions φ u
    nW : isNull ℓ W
    nW = isSheaf→null W (isSheafΣnull sX (λ y → φ y .fst) λ y → lowerNull (φ y .fst) (φ y .snd))
```

<!--en-->
**Lemma** (`SheafLift→NullResizing`{.Agda}) Conversely, the sheaf lift implies null resizing.
<!--zh-->
**引理** (`SheafLift→NullResizing`{.Agda}) 反过来，层抬升蕴涵零化命题降级。
<!--ja-->
**補題** (`SheafLift→NullResizing`{.Agda}) 逆に、層の持ち上げは零化命題リサイズを含意する。
<!--/-->

```agda
SheafLift→NullResizing : ∀ {ℓ} → SheafLift ℓ → NullResizing ℓ
```

<!--en-->
**Proof** Let `A`{.Agda} be a null proposition at level `ℓ-suc ℓ`{.Agda}. Its decision `D`{.Agda} in the sheaf existential at level `ℓ`{.Agda} is a proposition at level `ℓ-suc ℓ`{.Agda}. As a type it is a set, a sheaf for level `ℓ`{.Agda}, and it has stable identity, since any two of its elements are equal. The sheaf lift makes it a sheaf one level up, so `D`{.Agda} is null at its own level and therefore stable (`null→stable`{.Agda}). It is irrefutable, so it holds, and `decided-small`{.Agda} gives the copy of `A`{.Agda}.
<!--zh-->
**证明** 设 `A`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上的零化命题。它在等级 `ℓ`{.Agda} 的层化存在量化中的判定 `D`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上的命题。作为类型，它是集合，相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}，并且有稳定相等，因为它的任意两个元素都相等。层抬升使它成为高一级的层，所以 `D`{.Agda} 在自身等级上是零化的，因而是稳定的 (`null→stable`{.Agda})。它不可反驳，所以成立，`decided-small`{.Agda} 便给出 `A`{.Agda} 的副本。
<!--ja-->
**証明** `A`{.Agda} をレベル `ℓ-suc ℓ`{.Agda} の零化命題とする。レベル `ℓ`{.Agda} の層化存在量化におけるその判定 `D`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の命題である。型としては集合であり、レベル `ℓ`{.Agda} に関して層であり、任意の二つの元が等しいので安定な相等をもつ。層の持ち上げによって `D`{.Agda} は一つ上のレベルの層になるので、自分のレベルで零化命題であり、したがって安定である (`null→stable`{.Agda})。`D`{.Agda} は反論不能なので成り立ち、`decided-small`{.Agda} が `A`{.Agda} の複製を与える。
<!--/-->

```agda
SheafLift→NullResizing {ℓ} sl A nA = decided-small A nA (null→stable (D , nD) λ k → k ∣ inr (λ a → k ∣ inl a ∣♯) ∣♯)
  where
```

<!--en-->
The decision is `D`{.Agda}. Its nullness `nD`{.Agda} at its own level comes from the sheaf lift applied to the type `⟨ D ⟩`{.Agda}, which is a sheaf for level `ℓ`{.Agda} by `null→isSheaf`{.Agda}.
<!--zh-->
判定就是 `D`{.Agda}。它在自身等级上的零化性 `nD`{.Agda} 来自把层抬升用于类型 `⟨ D ⟩`{.Agda}，后者由 `null→isSheaf`{.Agda} 相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}。
<!--ja-->
判定が `D`{.Agda} である。自分のレベルでのその零化性 `nD`{.Agda} は、層の持ち上げを型 `⟨ D ⟩`{.Agda} に適用して得られる。この型は `null→isSheaf`{.Agda} によってレベル `ℓ`{.Agda} に関して層である。
<!--/-->

```agda
  D : hProp (ℓ-suc ℓ)
  D = ∥ ⟨ A ⟩ ⊎ ⟨ ¬ A ⟩ ∥♯ₚ[ ℓ ]
  nD : isNull (ℓ-suc ℓ) D
  nD = isSheaf→null D (sl ⟨ D ⟩ (isProp→isSet squash♯) (null→isSheaf D (null∥∥♯ _)) λ x y _ → squash♯ x y)
```

<!--en-->
**Corollary** (`NullResizing↔SheafLift`{.Agda}) Null resizing is equivalent to the sheaf lift.
<!--zh-->
**推论** (`NullResizing↔SheafLift`{.Agda}) 零化命题降级等价于层抬升。
<!--ja-->
**系** (`NullResizing↔SheafLift`{.Agda}) 零化命題リサイズは層の持ち上げと同値である。
<!--/-->

```agda
NullResizing↔SheafLift : ∀ {ℓ} → (NullResizing ℓ → SheafLift ℓ) × (SheafLift ℓ → NullResizing ℓ)
NullResizing↔SheafLift = NullResizing→SheafLift , SheafLift→NullResizing
```

<!--en-->
The sheaf lift asks for the sheaf condition on every set at once. Asked of one set, it can be weaker. A sheaf one level up with two points that a small predicate separates already gives stable resizing: glue the two points along the decision of a stable proposition, and read off the predicate at the glued point.

**Lemma** (`Separated`{.Agda}) Let `X`{.Agda} be a sheaf one level up, `a₀`{.Agda} and `a₁`{.Agda} two of its points, and `S`{.Agda} a predicate with values in `hProp ℓ`{.Agda} that holds at `a₀`{.Agda} and is refuted at `a₁`{.Agda}. Then stable resizing holds. For a stable proposition `A`{.Agda}, the copy is `S x`{.Agda} at the point `x`{.Agda} glued from `a₀`{.Agda} under a proof of `A`{.Agda} and from `a₁`{.Agda} under a refutation.
<!--zh-->
层抬升同时对所有集合要求[层]{.term-ref #sheaf}条件。只对一个集合提出时，要求可以更弱。一个高一级的层，若有两个点被一个小谓词分开，就已经给出稳定命题降级：沿一个稳定命题的判定粘合这两个点，再在粘合所得的点处读出谓词。

**引理** (`Separated`{.Agda}) 设 `X`{.Agda} 是高一级的层，`a₀`{.Agda} 与 `a₁`{.Agda} 是它的两个点，`S`{.Agda} 是取值于 `hProp ℓ`{.Agda}、在 `a₀`{.Agda} 处成立而在 `a₁`{.Agda} 处被反驳的谓词，则稳定命题降级成立。对稳定命题 `A`{.Agda}，副本是 `S x`{.Agda}，其中点 `x`{.Agda} 在 `A`{.Agda} 的证明之下由 `a₀`{.Agda}、在反驳之下由 `a₁`{.Agda} 粘合而得。
<!--ja-->
層の持ち上げは、すべての集合について一度に層条件を求める。一つの集合だけについて求めるなら、より弱くなりうる。小さな述語で分けられる二点をもつ一つ上のレベルの層は、すでに安定命題リサイズを与える。安定な命題の判定に沿って二点を貼り合わせ、貼り合わせた点で述語を読み取ればよい。

**補題** (`Separated`{.Agda}) `X`{.Agda} を一つ上のレベルの層、`a₀`{.Agda} と `a₁`{.Agda} をその二点、`S`{.Agda} を `hProp ℓ`{.Agda} に値をとり、`a₀`{.Agda} で成り立ち `a₁`{.Agda} で反駁される述語とする。このとき安定命題リサイズが成り立つ。安定な命題 `A`{.Agda} について、複製は `S x`{.Agda} である。ここで点 `x`{.Agda} は、`A`{.Agda} の証明のもとでは `a₀`{.Agda} から、反駁のもとでは `a₁`{.Agda} から貼り合わされる。
<!--/-->

```agda
Separated : ∀ {ℓ} (X : Type (ℓ-suc ℓ)) → isSheaf (ℓ-suc ℓ) X → (a₀ a₁ : X)
          → (S : X → hProp ℓ) → ⟨ S a₀ ⟩ → (⟨ S a₁ ⟩ → ⊥₀) → StableResizing ℓ
Separated X s a₀ a₁ S s₀ s₁ A nA = S x , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ S x ⟩isProp to from
  where
```

<!--en-->
The family `h`{.Agda} over the irrefutable decision `decProp A`{.Agda} chooses `a₀`{.Agda} in the left case and `a₁`{.Agda} in the right case.
<!--zh-->
不可反驳的判定 `decProp A`{.Agda} 上的族 `h`{.Agda} 在左侧情形取 `a₀`{.Agda}，在右侧情形取 `a₁`{.Agda}。
<!--ja-->
反論不能な判定 `decProp A`{.Agda} 上の族 `h`{.Agda} は、左の場合に `a₀`{.Agda} を、右の場合に `a₁`{.Agda} を選ぶ。
<!--/-->

```agda
  h : ⟨ decProp A ⟩ → X
  h = ⊎-rec (λ _ → a₀) (λ _ → a₁)
```

<!--en-->
Gluing `h`{.Agda} gives the point `x`{.Agda}, and the gluing law `β`{.Agda} identifies it with each member of the family.
<!--zh-->
粘合 `h`{.Agda} 得到点 `x`{.Agda}，粘合律 `β`{.Agda} 把它与族的每个成员等同起来。
<!--ja-->
`h`{.Agda} を貼り合わせると点 `x`{.Agda} が得られ、貼り合わせ則 `β`{.Agda} がそれを族の各成員と同一視する。
<!--/-->

```agda
  x : X
  x = glueSheaf s (decProp A) (irrefutableDec A) h
  β : (p : ⟨ decProp A ⟩) → x ≡ h p
  β = glueSheaf-β s (decProp A) (irrefutableDec A) h
```

<!--en-->
A proof `a`{.Agda} of `A`{.Agda} makes `x`{.Agda} equal to `a₀`{.Agda}, where `S`{.Agda} holds. Conversely, `A`{.Agda} is stable, so it suffices to refute a refutation `na`{.Agda}; under it `x`{.Agda} equals `a₁`{.Agda}, where `S`{.Agda} is refuted.
<!--zh-->
`A`{.Agda} 的证明 `a`{.Agda} 使 `x`{.Agda} 等于 `a₀`{.Agda}，而 `S`{.Agda} 在那里成立。反过来，`A`{.Agda} 是稳定的，所以只需反驳一个反驳 `na`{.Agda}；在它之下 `x`{.Agda} 等于 `a₁`{.Agda}，而 `S`{.Agda} 在那里被反驳。
<!--ja-->
`A`{.Agda} の証明 `a`{.Agda} のもとでは `x`{.Agda} は `a₀`{.Agda} に等しく、そこで `S`{.Agda} が成り立つ。逆に、`A`{.Agda} は安定なので、反駁 `na`{.Agda} を反駁すればよい。そのもとでは `x`{.Agda} は `a₁`{.Agda} に等しく、そこで `S`{.Agda} は反駁される。
<!--/-->

```agda
  to : ⟨ A ⟩ → ⟨ S x ⟩
  to a = subst (λ y → ⟨ S y ⟩) (sym (β (inl a))) s₀
  from : ⟨ S x ⟩ → ⟨ A ⟩
  from t = null→stable (A , nA) λ na → s₁ (subst (λ y → ⟨ S y ⟩) (β (inr na)) t)
```

<!--en-->
The lemma has two instances in the book. In this chapter the sheaf is the small truth values `Ω♯ ℓ`{.Agda}, the points are truth and falsity, and the predicate is the proposition of a truth value. In [V♯](V.Hierarchy.html#V♯){.Agda}, the type of sets of the later chapters, the points are the empty set and the set whose only member is the empty set, and the predicate is a small copy of membership of the empty set; this is how the chapter on the [description principle]{.term-ref #description-principle} derives stable resizing from it.

**Lemma** (`isSheafΩ♯→StableResizing`{.Agda}) If the small truth values `Ω♯ ℓ`{.Agda} form a sheaf one level up, stable resizing holds. Truth and falsity are two points of `Ω♯ ℓ`{.Agda}, separated by the proposition of a truth value itself.
<!--zh-->
这个引理在本书中有两个实例。在本章中，层是小真值 `Ω♯ ℓ`{.Agda}，两个点是真与假，谓词是真值自身的命题。在后面各章的集合类型 [V♯](V.Hierarchy.html#V♯){.Agda} 中，两个点是空集与仅以空集为元素的集合，谓词是空集成员关系的小副本；关于[描述原理]{.term-ref #description-principle}的一章正是这样由它推出稳定命题降级。

**引理** (`isSheafΩ♯→StableResizing`{.Agda}) 若小真值 `Ω♯ ℓ`{.Agda} 构成高一级的层，则稳定命题降级成立。真与假是 `Ω♯ ℓ`{.Agda} 的两个点，由真值自身的命题分开。
<!--ja-->
この補題には本書で二つの実例がある。本章では、層は小さな真理値 `Ω♯ ℓ`{.Agda} であり、二点は真と偽、述語は真理値そのものの命題である。後の章の集合の型 [V♯](V.Hierarchy.html#V♯){.Agda} では、二点は空集合と空集合だけを要素とする集合であり、述語は空集合の帰属の小さな複製である。[記述原理]{.term-ref #description-principle}の章は、このようにしてそれから安定命題リサイズを導く。

**補題** (`isSheafΩ♯→StableResizing`{.Agda}) 小さな真理値 `Ω♯ ℓ`{.Agda} が一つ上のレベルの層をなすならば、安定命題リサイズが成り立つ。真と偽は `Ω♯ ℓ`{.Agda} の二点であり、真理値そのものの命題によって分けられる。
<!--/-->

```agda
isSheafΩ♯→StableResizing : ∀ {ℓ} → isSheaf (ℓ-suc ℓ) (Ω♯ ℓ) → StableResizing ℓ
isSheafΩ♯→StableResizing {ℓ} s = Separated (Ω♯ ℓ) s (⊤ , null⊤ ℓ) (⊥ , null⊥ ℓ) (λ T → T .fst) tt* ⊥*-rec
```

<!--en-->
**Lemma** (`StableResizing→isSheafΩ♯`{.Agda}) Conversely, under stable resizing `Ω♯ ℓ`{.Agda} is a sheaf one level up. The stable propositions `Ω♯ (ℓ-suc ℓ)`{.Agda} form a sheaf at their own level (`isSheafHProp♯`{.Agda}), stable resizing makes `liftΩ♯`{.Agda} an equivalence onto them, and `isSheafEquiv`{.Agda} carries the sheaf condition back along it.
<!--zh-->
**引理** (`StableResizing→isSheafΩ♯`{.Agda}) 反过来，在稳定命题降级之下，`Ω♯ ℓ`{.Agda} 是高一级的层。稳定命题 `Ω♯ (ℓ-suc ℓ)`{.Agda} 在自身等级上构成[层]{.term-ref #sheaf} (`isSheafHProp♯`{.Agda})，稳定命题降级使 `liftΩ♯`{.Agda} 成为到它们的等价，`isSheafEquiv`{.Agda} 再沿这个等价把[层]{.term-ref #sheaf}条件带回来。
<!--ja-->
**補題** (`StableResizing→isSheafΩ♯`{.Agda}) 逆に、安定命題リサイズのもとで `Ω♯ ℓ`{.Agda} は一つ上のレベルの層である。安定な命題 `Ω♯ (ℓ-suc ℓ)`{.Agda} は自分のレベルで層をなし (`isSheafHProp♯`{.Agda})、安定命題リサイズは `liftΩ♯`{.Agda} をそれへの同値にし、`isSheafEquiv`{.Agda} がこの同値に沿って層条件を運び戻す。
<!--/-->

```agda
StableResizing→isSheafΩ♯ : ∀ {ℓ} → StableResizing ℓ → isSheaf (ℓ-suc ℓ) (Ω♯ ℓ)
StableResizing→isSheafΩ♯ {ℓ} sr = isSheafEquiv (liftΩ♯ , StableResizing→isEquivLiftΩ♯ sr) (isSheafHProp♯ {ℓ-suc ℓ} {ℓ-suc ℓ})
```

<!--en-->
**Corollary** (`StableResizing↔isSheafΩ♯`{.Agda}) Stable resizing holds exactly when `Ω♯ ℓ`{.Agda} is a sheaf one level up.
<!--zh-->
**推论** (`StableResizing↔isSheafΩ♯`{.Agda}) 稳定命题降级成立，恰好当 `Ω♯ ℓ`{.Agda} 是高一级的层。
<!--ja-->
**系** (`StableResizing↔isSheafΩ♯`{.Agda}) 安定命題リサイズが成り立つのは、ちょうど `Ω♯ ℓ`{.Agda} が一つ上のレベルの層であるときである。
<!--/-->

```agda
StableResizing↔isSheafΩ♯ : ∀ {ℓ} → (StableResizing ℓ → isSheaf (ℓ-suc ℓ) (Ω♯ ℓ))
                                 × (isSheaf (ℓ-suc ℓ) (Ω♯ ℓ) → StableResizing ℓ)
StableResizing↔isSheafΩ♯ = StableResizing→isSheafΩ♯ , isSheafΩ♯→StableResizing
```

<!--en-->
The type [V♯](V.Hierarchy.html#V♯){.Agda} of sets of the later chapters is a set with stable identity and a sheaf for level `ℓ`{.Agda}. The [description principle]{.term-ref #description-principle} [Description](V.Description.html#Description){.Agda} says that it is a sheaf one level up. It is defined there, with its two relations to this section: the sheaf lift gives it, and it gives stable resizing through `Separated`{.Agda}. The converse of the first is not expected: a Kripke [model]{.term-ref #model} with a constant small universe satisfies the principle, stable resizing and Ω♯-resizing, but not null resizing. The book does not formalize it.

The principles of the middle column are thus sheaf conditions one level up, for every set with stable identity, for [V♯](V.Hierarchy.html#V♯){.Agda}, or for one small set.

| Principle | Sheaves one level up | Result |
| --- | --- | --- |
| `NullResizing ℓ`{.Agda} | every set at level `ℓ-suc ℓ`{.Agda} with stable identity that is a sheaf for level `ℓ`{.Agda} | `NullResizing↔SheafLift`{.Agda} |
| [Description](V.Description.html#Description){.Agda} | the sets [V♯](V.Hierarchy.html#V♯){.Agda} | its definition |
| `StableResizing ℓ`{.Agda} | the small truth values `Ω♯ ℓ`{.Agda} | `StableResizing↔isSheafΩ♯`{.Agda} |
: The invariance principles as sheaf conditions one level up
<!--zh-->
后面各章的集合类型 [V♯](V.Hierarchy.html#V♯){.Agda} 是有稳定相等的集合，并且相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}。[描述原理]{.term-ref #description-principle} [Description](V.Description.html#Description){.Agda} 说它是高一级的层。它在那里定义，连同它与本节的两个关系：层抬升给出它，它又经由 `Separated`{.Agda} 给出稳定命题降级。第一个关系的逆预计不成立：一个具有恒定小宇宙的 Kripke [模型]{.term-ref #model}满足这条原理、稳定命题降级与 Ω♯ 降级，却不满足零化命题降级。本书不形式化它。

于是，中间一列的原理都是在高一级上的[层]{.term-ref #sheaf}条件，分别针对所有有稳定相等的集合、[V♯](V.Hierarchy.html#V♯){.Agda}，或者一个小集合。

| 原理 | 成为高一级的层的类型 | 结果 |
| --- | --- | --- |
| `NullResizing ℓ`{.Agda} | 等级 `ℓ-suc ℓ`{.Agda} 上每个有稳定相等、且相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}的集合 | `NullResizing↔SheafLift`{.Agda} |
| [Description](V.Description.html#Description){.Agda} | 集合 [V♯](V.Hierarchy.html#V♯){.Agda} | 定义本身 |
| `StableResizing ℓ`{.Agda} | 小真值 `Ω♯ ℓ`{.Agda} | `StableResizing↔isSheafΩ♯`{.Agda} |
: 作为在高一级上的层条件的不变性原理
<!--ja-->
後の章の集合の型 [V♯](V.Hierarchy.html#V♯){.Agda} は、安定な相等をもち、レベル `ℓ`{.Agda} に関して層である集合である。[記述原理]{.term-ref #description-principle} [Description](V.Description.html#Description){.Agda} は、それが一つ上のレベルの層であることを述べる。それはそこで定義され、本節との二つの関係も示される。層の持ち上げはそれを与え、それは `Separated`{.Agda} を通して安定命題リサイズを与える。第一の関係の逆は期待されない。一定の小さな宇宙をもつ Kripke [モデル]{.term-ref #model}は、この原理、安定命題リサイズ、Ω♯ リサイズを満たすが、零化命題リサイズを満たさない。本書はそれを形式化しない。

こうして中央の列の原理は、安定な相等をもつすべての集合、[V♯](V.Hierarchy.html#V♯){.Agda}、あるいは一つの小さな集合についての、一つ上のレベルでの層条件である。

| 原理 | 一つ上のレベルの層となる型 | 結果 |
| --- | --- | --- |
| `NullResizing ℓ`{.Agda} | レベル `ℓ-suc ℓ`{.Agda} の集合で、安定な相等をもちレベル `ℓ`{.Agda} に関して層であるものすべて | `NullResizing↔SheafLift`{.Agda} |
| [Description](V.Description.html#Description){.Agda} | 集合 [V♯](V.Hierarchy.html#V♯){.Agda} | 定義そのもの |
| `StableResizing ℓ`{.Agda} | 小さな真理値 `Ω♯ ℓ`{.Agda} | `StableResizing↔isSheafΩ♯`{.Agda} |
: 一つ上のレベルでの層条件としての不変性の原理
<!--/-->

<!--en-->
## The grid of resizing principles

The principles of this chapter fill a grid. Its columns are the three questions; its rows are all propositions and the stable ones, with the two principles of the middle column that lie between them.

| Row | The Booleans | Invariant one level up | Small at its level |
| --- | --- | --- | --- |
| all propositions | `LEM ℓ`{.Agda} | `PropResizing ℓ`{.Agda} | `ΩResizing ℓ`{.Agda} |
| null propositions, tested one level below | | `NullResizing ℓ`{.Agda} | |
| the sets [V♯](V.Hierarchy.html#V♯){.Agda} | | [Description](V.Description.html#Description){.Agda} | |
| stable propositions | `WLEM ℓ`{.Agda} | `StableResizing ℓ`{.Agda} | `Ω♯Resizing ℓ`{.Agda} |
: The grid of resizing principles at level `ℓ`{.Agda}

In each column every principle implies those below it: in the first column excluded middle implies its weak form, by the preceding chapter; in the second `PropResizing→NullResizing`{.Agda}, then the two relations of the [description principle]{.term-ref #description-principle} to null resizing and stable resizing shown in its chapter; `ΩResizing→Ω♯Resizing`{.Agda} in the third. In each row excluded middle implies the other two principles of its row (`LEM→ΩResizing`{.Agda}, `LEM→PropResizing`{.Agda}, `WLEM→Ω♯Resizing`{.Agda}, `WLEM→StableResizing`{.Agda}), invariance from excluded middle one level up. The first column is neither provable nor assumed; it anchors the grid in the familiar principles.

The top row holds the principles of the literature, studied by de Jong and Escardó in [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023). In their naming the right cell `ΩResizing ℓ`{.Agda}, the smallness of `hProp ℓ`{.Agda}, is Ω-resizing for a single universe, and their Ω¬¬-resizing is the bottom right cell, Ω♯-resizing. Propositional resizing and Ω-resizing together, the middle and right cells of the top row, give every principle of the grid outside the first column, and with them both assumptions of the book: propositional resizing gives the [description principle]{.term-ref #description-principle} through null resizing, and Ω-resizing gives Ω♯-resizing. Together the two are equivalent to the smallness of `hProp (ℓ-suc ℓ)`{.Agda} at level `ℓ`{.Agda}, which is de Jong and Escardó's Ω-resizing from the universe one level up into level `ℓ`{.Agda}. Ω-resizing alone gives Ω♯-resizing; the [description principle]{.term-ref #description-principle} comes from the middle column.
<!--zh-->
## 降级原理的格局

本章的原理排成一个格局。它的三列是三个问题；它的行是所有命题与稳定命题，中间一列另有两条原理位于两行之间。

| 行 | 布尔值 | 抬一级不变 | 在自身等级上是小的 |
| --- | --- | --- | --- |
| 所有命题 | `LEM ℓ`{.Agda} | `PropResizing ℓ`{.Agda} | `ΩResizing ℓ`{.Agda} |
| 零化命题，在低一级检验 | | `NullResizing ℓ`{.Agda} | |
| 集合 [V♯](V.Hierarchy.html#V♯){.Agda} | | [Description](V.Description.html#Description){.Agda} | |
| 稳定命题 | `WLEM ℓ`{.Agda} | `StableResizing ℓ`{.Agda} | `Ω♯Resizing ℓ`{.Agda} |
: 等级 `ℓ`{.Agda} 上降级原理的格局

在每一列中，每条原理都蕴涵它下面的原理：第一列中，排中律蕴涵它的弱形式，见上一章；第二列是 `PropResizing→NullResizing`{.Agda}，以及[描述原理]{.term-ref #description-principle}一章中它与零化命题降级、稳定命题降级的两个关系；第三列是 `ΩResizing→Ω♯Resizing`{.Agda}。在每一行中，排中律蕴涵该行的另外两条原理 (`LEM→ΩResizing`{.Agda}、`LEM→PropResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda}、`WLEM→StableResizing`{.Agda})，其中不变性来自高一级的排中律。第一列既无法证明，也不被假设；它把格局锚定在熟悉的原理上。

最上面一行是文献中的原理，de Jong 与 Escardó 在 [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023) 中研究了它们。按他们的说法，右边一格 `ΩResizing ℓ`{.Agda}，即 `hProp ℓ`{.Agda} 是小的，是单个宇宙的 Ω-resizing；他们的 Ω¬¬-resizing 就是右下一格，即 Ω♯ 降级。命题降级与 Ω 降级合起来，即最上面一行的中间与右边两格，给出格局中第一列以外的每条原理，从而给出本书的两个假设：命题降级经由零化命题降级给出[描述原理]{.term-ref #description-principle}，Ω 降级给出 Ω♯ 降级。两者合起来等价于 `hProp (ℓ-suc ℓ)`{.Agda} 在等级 `ℓ`{.Agda} 上是小的，这是 de Jong 与 Escardó 从高一级的宇宙到等级 `ℓ`{.Agda} 的 Ω-resizing。单独的 Ω 降级给出 Ω♯ 降级；[描述原理]{.term-ref #description-principle}则来自中间一列。
<!--ja-->
## リサイズの原理の配置

本章の原理は一つの表を埋める。列は三つの問いであり、行はすべての命題と安定な命題である。中央の列には、二つの行の間にさらに二つの原理がある。

| 行 | ブール値 | 一つ上のレベルで不変 | 自分のレベルで小さい |
| --- | --- | --- | --- |
| すべての命題 | `LEM ℓ`{.Agda} | `PropResizing ℓ`{.Agda} | `ΩResizing ℓ`{.Agda} |
| 零化命題、一つ下のレベルで検査 | | `NullResizing ℓ`{.Agda} | |
| 集合 [V♯](V.Hierarchy.html#V♯){.Agda} | | [Description](V.Description.html#Description){.Agda} | |
| 安定な命題 | `WLEM ℓ`{.Agda} | `StableResizing ℓ`{.Agda} | `Ω♯Resizing ℓ`{.Agda} |
: レベル `ℓ`{.Agda} のリサイズの原理の配置

各列では、どの原理もその下の原理を含意する。第一の列では前章により排中律がその弱い形を含意し、第二の列では `PropResizing→NullResizing`{.Agda} と、[記述原理]{.term-ref #description-principle}の章で示す零化命題リサイズ、安定命題リサイズとの二つの関係、第三の列では `ΩResizing→Ω♯Resizing`{.Agda} である。各行では、排中律がその行の残る二つの原理を含意する (`LEM→ΩResizing`{.Agda}、`LEM→PropResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda}、`WLEM→StableResizing`{.Agda})。不変性は一つ上のレベルの排中律から得る。第一の列は証明できず、仮定もしない。それはこの表をよく知られた原理につなぎ留める。

最上段の行は文献の原理であり、de Jong と Escardó が [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023) で調べている。その用語では、右の枠 `ΩResizing ℓ`{.Agda}、すなわち `hProp ℓ`{.Agda} が小さいことは一つの宇宙についての Ω-resizing であり、その Ω¬¬-resizing は右下の枠、すなわち Ω♯ リサイズである。命題リサイズと Ω リサイズを合わせたもの、すなわち最上段の中央と右の枠は、第一の列以外の表のすべての原理を与え、それを通して本書の二つの仮定を与える。命題リサイズは零化命題リサイズを通して[記述原理]{.term-ref #description-principle}を与え、Ω リサイズは Ω♯ リサイズを与える。二つを合わせたものは、`hProp (ℓ-suc ℓ)`{.Agda} がレベル `ℓ`{.Agda} で小さいことと同値であり、これは de Jong と Escardó の、一つ上の宇宙からレベル `ℓ`{.Agda} への Ω-resizing である。Ω リサイズ単独から得られるのは Ω♯ リサイズであり、[記述原理]{.term-ref #description-principle}は中央の列から来る。
<!--/-->

<!--en-->
## The book's assumption

The book assumes one principle from each of the last two columns: the [description principle]{.term-ref #description-principle}, that [V♯](V.Hierarchy.html#V♯){.Agda} is a sheaf one level up, and Ω♯-resizing, taken as two separate parameters of types [Description](V.Description.html#Description){.Agda} and `Ω♯Resizing ℓ`{.Agda}. Stable resizing is derived from the first and passed to the parts that use it alone. Null resizing, propositional resizing, Ω-resizing and excluded middle are studied in this chapter but assumed nowhere. Both assumptions follow from propositional resizing and Ω-resizing together, and neither is a principle of logic: the truth values of set theory are read in the stable reading, which is classical at no cost. Each part of the development takes only what it uses. Presentations of sets need only Ω♯-resizing, and the [description principle]{.term-ref #description-principle} enters only where a set described uniquely up to double negation must be produced as data.
<!--zh-->
## 本书的假设

本书在后两列中各假设一条原理：[描述原理]{.term-ref #description-principle}，即 [V♯](V.Hierarchy.html#V♯){.Agda} 是高一级的层，以及 Ω♯ 降级，作为类型分别为 [Description](V.Description.html#Description){.Agda} 与 `Ω♯Resizing ℓ`{.Agda} 的两个分开的参数。稳定命题降级由前者推出，并传给只用到它的部分。零化命题降级、命题降级、Ω 降级与排中律在本章中得到研究，但在任何地方都不被假设。两条假设都由命题降级与 Ω 降级合起来推出，而且都不是逻辑原理：集合论的真值按稳定读法来读，它无需代价就是经典的。本书的每一部分只取它用到的假设。集合的呈现只需要 Ω♯ 降级；[描述原理]{.term-ref #description-principle}只在必须把一个在双重否定意义下被唯一刻画的集合作为数据给出时才进场。
<!--ja-->
## 本書の仮定

本書は後ろの二つの列から一つずつ原理を仮定する。[V♯](V.Hierarchy.html#V♯){.Agda} が一つ上のレベルの層であるという[記述原理]{.term-ref #description-principle}と、Ω♯ リサイズであり、型 [Description](V.Description.html#Description){.Agda} と `Ω♯Resizing ℓ`{.Agda} の別々の引数としてとる。安定命題リサイズは前者から導き、それだけを使う部分に渡す。零化命題リサイズ、命題リサイズ、Ω リサイズ、排中律は本章で調べるが、どこでも仮定しない。二つの仮定はどちらも命題リサイズと Ω リサイズを合わせたものから従い、どちらも論理の原理ではない。集合論の真理値は安定な読み方で読まれ、それは代価なしに古典的である。展開の各部分は、自分が使う仮定だけをとる。集合の提示に要るのは Ω♯ リサイズだけであり、[記述原理]{.term-ref #description-principle}は、二重否定の意味で一意に記述される集合をデータとして与えなければならないところでだけ現れる。
<!--/-->

<!--en-->
## Recap

Essential smallness is measured by equivalence (`isEssSmall`{.Agda}, `isPropIsEssSmall`{.Agda}). Two rows of truth values, all propositions and the stable ones, form a chain from the Booleans through level `ℓ`{.Agda} to level `ℓ-suc ℓ`{.Agda} (`liftHProp`{.Agda}, `liftΩ♯`{.Agda}). Propositional resizing (`PropResizing`{.Agda}) holds exactly when the lift of all propositions is an equivalence (`PropResizing↔isEquivLiftHProp`{.Agda}), and stable resizing (`StableResizing`{.Agda}) exactly when the lift of the small truth values is one (`StableResizing↔isEquivLiftΩ♯`{.Agda}); null resizing (`NullResizing`{.Agda}) lies between them (`PropResizing→NullResizing`{.Agda}, `lowerNull`{.Agda}, `NullResizing→StableResizing`{.Agda}, `PropResizing→StableResizing`{.Agda}). Ω-resizing (`ΩResizing`{.Agda}) gives Ω♯-resizing (`Ω♯Resizing`{.Agda}, `ΩResizing→Ω♯Resizing`{.Agda}), which gives the small truth values small codes (`Encoding`{.Agda}). Excluded middle implies the principles of its row (`LEM→ΩResizing`{.Agda}, `WLEM→Ω♯Resizing`{.Agda}, `LEM→PropResizing`{.Agda}, `WLEM→StableResizing`{.Agda}). The invariance principles are sheaf conditions one level up: null resizing is the sheaf lift (`SheafLift`{.Agda}, `NullResizing↔SheafLift`{.Agda}), two points that a small predicate separates in a sheaf one level up give stable resizing (`Separated`{.Agda}), and stable resizing is the sheaf condition one level up on the small truth values (`isSheafΩ♯→StableResizing`{.Agda}, `StableResizing↔isSheafΩ♯`{.Agda}). Thus external excluded middle is the first column of the grid, extraction one level up is its middle column read on objects, and the book assumes the [description principle]{.term-ref #description-principle} and Ω♯-resizing.
<!--zh-->
## 小结

本质上小由等价来衡量 (`isEssSmall`{.Agda}、`isPropIsEssSmall`{.Agda})。所有命题与稳定命题这两行真值，构成从布尔值经等级 `ℓ`{.Agda} 到等级 `ℓ-suc ℓ`{.Agda} 的链 (`liftHProp`{.Agda}、`liftΩ♯`{.Agda})。命题降级 (`PropResizing`{.Agda}) 成立，恰好当所有命题的抬升是等价 (`PropResizing↔isEquivLiftHProp`{.Agda})；稳定命题降级 (`StableResizing`{.Agda}) 成立，恰好当小真值的抬升是等价 (`StableResizing↔isEquivLiftΩ♯`{.Agda})；零化命题降级 (`NullResizing`{.Agda}) 介于两者之间 (`PropResizing→NullResizing`{.Agda}、`lowerNull`{.Agda}、`NullResizing→StableResizing`{.Agda}、`PropResizing→StableResizing`{.Agda})。Ω 降级 (`ΩResizing`{.Agda}) 给出 Ω♯ 降级 (`Ω♯Resizing`{.Agda}、`ΩResizing→Ω♯Resizing`{.Agda})，后者为小真值提供小编码 (`Encoding`{.Agda})。排中律蕴涵它那一行的原理 (`LEM→ΩResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda}、`LEM→PropResizing`{.Agda}、`WLEM→StableResizing`{.Agda})。不变性原理都是在高一级上的[层]{.term-ref #sheaf}条件：零化命题降级就是层抬升 (`SheafLift`{.Agda}、`NullResizing↔SheafLift`{.Agda})，高一级的层中被小谓词分开的两个点给出稳定命题降级 (`Separated`{.Agda})，而稳定命题降级就是小真值上在高一级的[层]{.term-ref #sheaf}条件 (`isSheafΩ♯→StableResizing`{.Agda}、`StableResizing↔isSheafΩ♯`{.Agda})。因此，外部排中律是格局的第一列，高一级的提取是在对象上读出的中间一列，而本书假设[描述原理]{.term-ref #description-principle}与 Ω♯ 降级。
<!--ja-->
## まとめ

本質的な小ささは同値によって測られる (`isEssSmall`{.Agda}、`isPropIsEssSmall`{.Agda})。すべての命題と安定な命題という真理値の二つの行は、ブール値からレベル `ℓ`{.Agda} を経てレベル `ℓ-suc ℓ`{.Agda} に至る鎖をなす (`liftHProp`{.Agda}、`liftΩ♯`{.Agda})。命題リサイズ (`PropResizing`{.Agda}) が成り立つのは、ちょうどすべての命題の持ち上げが同値であるときであり (`PropResizing↔isEquivLiftHProp`{.Agda})、安定命題リサイズ (`StableResizing`{.Agda}) が成り立つのは、ちょうど小さな真理値の持ち上げが同値であるときである (`StableResizing↔isEquivLiftΩ♯`{.Agda})。零化命題リサイズ (`NullResizing`{.Agda}) はその間にある (`PropResizing→NullResizing`{.Agda}、`lowerNull`{.Agda}、`NullResizing→StableResizing`{.Agda}、`PropResizing→StableResizing`{.Agda})。Ω リサイズ (`ΩResizing`{.Agda}) は Ω♯ リサイズを与え (`Ω♯Resizing`{.Agda}、`ΩResizing→Ω♯Resizing`{.Agda})、それは小さな真理値に小さな符号を与える (`Encoding`{.Agda})。排中律はその行の原理を含意する (`LEM→ΩResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda}、`LEM→PropResizing`{.Agda}、`WLEM→StableResizing`{.Agda})。不変性の原理は一つ上のレベルでの層条件である。零化命題リサイズは層の持ち上げであり (`SheafLift`{.Agda}、`NullResizing↔SheafLift`{.Agda})、一つ上のレベルの層で小さな述語が分ける二点は安定命題リサイズを与え (`Separated`{.Agda})、安定命題リサイズは小さな真理値についての一つ上のレベルでの層条件である (`isSheafΩ♯→StableResizing`{.Agda}、`StableResizing↔isSheafΩ♯`{.Agda})。したがって、外部の排中律は表の第一の列であり、一つ上のレベルでの抽出は対象の上で読んだ中央の列であり、本書は[記述原理]{.term-ref #description-principle}と Ω♯ リサイズを仮定する。
<!--/-->
