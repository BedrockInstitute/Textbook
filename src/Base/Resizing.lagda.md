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

In the figure, the rows are all propositions and the stable ones, and the columns are the Booleans, level $\ell$ and level $\ell+1$, where $\ell+1$ stands for `ℓ-suc ℓ`{.Agda}. The horizontal arrows are `bit`{.Agda}, `bit♯`{.Agda}, `liftHProp`{.Agda} and `liftΩ♯`{.Agda}; below each arrow is the principle that holds exactly when it is an equivalence. The vertical arrows forget the proof of nullness, and each middle type carries the principle that makes it essentially small. The first column was settled in the preceding chapter; the rest of this chapter proves the other labels.
<!--zh-->
对每一行，本章的三个问题分别问：来自布尔值的映射是否为等价 (上一章：`LEM`{.Agda} 与 `WLEM`{.Agda})，抬升是否为等价，以及中间的类型 `hProp ℓ`{.Agda} 或 `Ω♯ ℓ`{.Agda} 是否等价于等级 `ℓ`{.Agda} 上的一个类型。

图中的两行是所有命题与稳定命题，三列是布尔值、等级 $\ell$ 与等级 $\ell+1$，其中 $\ell+1$ 代表 `ℓ-suc ℓ`{.Agda}。横向箭头是 `bit`{.Agda}、`bit♯`{.Agda}、`liftHProp`{.Agda} 与 `liftΩ♯`{.Agda}；每个箭头下方写着恰好在它是等价时成立的原理。纵向箭头忘掉零化性的证明，中间的每个类型旁写着使它本质上小的原理。第一列已在上一章解决；本章其余部分证明其他标注。
<!--ja-->
各行について、本章の三つの問いは、ブール値からの写像が同値であるか (前章の `LEM`{.Agda} と `WLEM`{.Agda})、持ち上げが同値であるか、そして中央の型 `hProp ℓ`{.Agda} あるいは `Ω♯ ℓ`{.Agda} がレベル `ℓ`{.Agda} の型と同値であるかを問う。

図中の二つの行はすべての命題と安定な命題であり、三つの列はブール値、レベル $\ell$、レベル $\ell+1$ である。$\ell+1$ は `ℓ-suc ℓ`{.Agda} を表す。横の矢印は `bit`{.Agda}、`bit♯`{.Agda}、`liftHProp`{.Agda}、`liftΩ♯`{.Agda} であり、各矢印の下には、それが同値であるときにちょうど成り立つ原理を書く。縦の矢印は零化性の証明を忘れ、中央の各型には、それを本質的に小さくする原理を添える。第一の列は前章で決着しており、本章の残りが他の書き込みを証明する。
<!--/-->

<figure class="book-diagram" id="fig-truth-value-chain" aria-describedby="fig-truth-value-chain-caption">
<div class="diagram-framed">
<div class="hlevel-link-right">
<div class="path-stage" style="aspect-ratio:760 / 350">
<svg viewBox="0 0 760 350" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="35" y="85" width="120" height="60"/>
<rect class="diagram-space-shape" x="35" y="250" width="120" height="60"/>
<rect class="diagram-space-shape" x="295" y="85" width="170" height="60"/>
<rect class="diagram-space-shape" x="595" y="85" width="150" height="60"/>
<rect class="diagram-space-shape" x="295" y="250" width="170" height="60"/>
<rect class="diagram-space-shape" x="595" y="250" width="150" height="60"/>
<path class="diagram-map-line" d="M158 115 L292 115"/>
<path class="diagram-map-tip" d="M285.0 110.8 L292 115 L285.0 119.2"/>
<path class="diagram-map-line" d="M468 115 L592 115"/>
<path class="diagram-map-tip" d="M585.0 110.8 L592 115 L585.0 119.2"/>
<path class="diagram-map-line" d="M158 280 L292 280"/>
<path class="diagram-map-tip" d="M285.0 275.8 L292 280 L285.0 284.2"/>
<path class="diagram-map-line" d="M468 280 L592 280"/>
<path class="diagram-map-tip" d="M585.0 275.8 L592 280 L585.0 284.2"/>
<path class="diagram-map-line" d="M380 247 L380 148"/>
<path class="diagram-map-tip" d="M375.8 155.0 L380 148 L384.2 155.0"/>
<path class="diagram-map-line" d="M670 247 L670 148"/>
<path class="diagram-map-tip" d="M665.8 155.0 L670 148 L674.2 155.0"/>
</svg>
<!--en-->
<span class="factorization-label" style="left:12.5%;top:6.2857%">the Booleans</span>
<!--zh-->
<span class="factorization-label" style="left:12.5%;top:6.2857%">布尔值</span>
<!--ja-->
<span class="factorization-label" style="left:12.5%;top:6.2857%">ブール値</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:50%;top:6.2857%">level $\ell$</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:6.2857%">等级 $\ell$</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:6.2857%">レベル $\ell$</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:88.1579%;top:6.2857%">level $\ell+1$</span>
<!--zh-->
<span class="factorization-label" style="left:88.1579%;top:6.2857%">等级 $\ell+1$</span>
<!--ja-->
<span class="factorization-label" style="left:88.1579%;top:6.2857%">レベル $\ell+1$</span>
<!--/-->
<span class="factorization-label" style="left:12.5%;top:32.8571%">$\operatorname{Lift}\,\operatorname{Bool}$</span>
<span class="factorization-label" style="left:12.5%;top:80%">$\operatorname{Lift}\,\operatorname{Bool}$</span>
<span class="factorization-label" style="left:50%;top:30%">$\operatorname{hProp}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:36.5714%">$\scriptstyle \operatorname{isEssSmall}:\ \Omega\mathrm{Resizing}\,\ell$</span>
<span class="factorization-label" style="left:88.1579%;top:32.8571%">$\operatorname{hProp}\,(\ell+1)$</span>
<span class="factorization-label" style="left:50%;top:77.1429%">$\Omega_\sharp\,\ell$</span>
<span class="factorization-label" style="left:50%;top:83.7143%">$\scriptstyle \operatorname{isEssSmall}:\ \Omega_\sharp\mathrm{Resizing}\,\ell$</span>
<span class="factorization-label" style="left:88.1579%;top:77.1429%">$\Omega_\sharp\,(\ell+1)$</span>
<!--en-->
<span class="factorization-label" style="left:88.1579%;top:83.7143%">stable reading</span>
<!--zh-->
<span class="factorization-label" style="left:88.1579%;top:83.7143%">稳定读法</span>
<!--ja-->
<span class="factorization-label" style="left:88.1579%;top:83.7143%">安定な読み方</span>
<!--/-->
<span class="factorization-label" style="left:29.6053%;top:28.8571%">$\scriptstyle \operatorname{bit}$</span>
<span class="factorization-label" style="left:29.6053%;top:37.4286%">$\scriptstyle\operatorname{isEquiv}\ \Leftrightarrow$</span>
<span class="factorization-label" style="left:29.6053%;top:42.5714%">$\scriptstyle \operatorname{LEM}\,\ell$</span>
<span class="factorization-label" style="left:69.7368%;top:28.8571%">$\scriptstyle \operatorname{liftHProp}$</span>
<span class="factorization-label" style="left:69.7368%;top:37.4286%">$\scriptstyle\operatorname{isEquiv}\ \Leftrightarrow$</span>
<span class="factorization-label" style="left:69.7368%;top:42.5714%">$\scriptstyle \operatorname{PropResizing}\,\ell$</span>
<span class="factorization-label" style="left:29.6053%;top:76%">$\scriptstyle \operatorname{bit}_\sharp$</span>
<span class="factorization-label" style="left:29.6053%;top:84.5714%">$\scriptstyle\operatorname{isEquiv}\ \Leftrightarrow$</span>
<span class="factorization-label" style="left:29.6053%;top:89.7143%">$\scriptstyle \operatorname{WLEM}\,\ell$</span>
<span class="factorization-label" style="left:69.7368%;top:76%">$\scriptstyle \mathrm{lift}\Omega_\sharp$</span>
<span class="factorization-label" style="left:69.7368%;top:84.5714%">$\scriptstyle\operatorname{isEquiv}\ \Leftrightarrow$</span>
<span class="factorization-label" style="left:69.7368%;top:89.7143%">$\scriptstyle \operatorname{StableResizing}\,\ell$</span>
<span class="factorization-label" style="left:52.8947%;top:56.4286%">$\scriptstyle\operatorname{fst}$</span>
<span class="factorization-label" style="left:91.0526%;top:56.4286%">$\scriptstyle\operatorname{fst}$</span>
<!--en-->
<span class="factorization-label" style="left:12.5%;top:19.1429%">all propositions</span>
<!--zh-->
<span class="factorization-label" style="left:12.5%;top:19.1429%">所有命题</span>
<!--ja-->
<span class="factorization-label" style="left:12.5%;top:19.1429%">すべての命題</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:12.5%;top:66.2857%">stable propositions</span>
<!--zh-->
<span class="factorization-label" style="left:12.5%;top:66.2857%">稳定命题</span>
<!--ja-->
<span class="factorization-label" style="left:12.5%;top:66.2857%">安定な命題</span>
<!--/-->
</div>
</div>
<div class="hlevel-link-down">
<div class="path-stage diagram-compact-stage" style="aspect-ratio:340 / 430">
<svg viewBox="0 0 340 430" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="28" y="48" width="120" height="44"/>
<rect class="diagram-space-shape" x="192" y="48" width="120" height="44"/>
<rect class="diagram-space-shape" x="13" y="203" width="150" height="54"/>
<rect class="diagram-space-shape" x="177" y="203" width="150" height="54"/>
<rect class="diagram-space-shape" x="13" y="363" width="150" height="54"/>
<rect class="diagram-space-shape" x="177" y="363" width="150" height="54"/>
<path class="diagram-map-line" d="M48 95 L48 200"/>
<path class="diagram-map-tip" d="M52.2 193.0 L48 200 L43.8 193.0"/>
<path class="diagram-map-line" d="M48 260 L48 360"/>
<path class="diagram-map-tip" d="M52.2 353.0 L48 360 L43.8 353.0"/>
<path class="diagram-map-line" d="M212 95 L212 200"/>
<path class="diagram-map-tip" d="M216.2 193.0 L212 200 L207.8 193.0"/>
<path class="diagram-map-line" d="M212 260 L212 360"/>
<path class="diagram-map-tip" d="M216.2 353.0 L212 360 L207.8 353.0"/>
<path class="diagram-map-line" d="M174 230 L166 230"/>
<path class="diagram-map-tip" d="M171.0 233.0 L166 230 L171.0 227.0"/>
<path class="diagram-map-line" d="M174 390 L166 390"/>
<path class="diagram-map-tip" d="M171.0 393.0 L166 390 L171.0 387.0"/>
</svg>
<!--en-->
<span class="factorization-label" style="left:25.8824%;top:4.186%">all propositions</span>
<!--zh-->
<span class="factorization-label" style="left:25.8824%;top:4.186%">所有命题</span>
<!--ja-->
<span class="factorization-label" style="left:25.8824%;top:4.186%">すべての命題</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:74.1176%;top:4.186%">stable propositions</span>
<!--zh-->
<span class="factorization-label" style="left:74.1176%;top:4.186%">稳定命题</span>
<!--ja-->
<span class="factorization-label" style="left:74.1176%;top:4.186%">安定な命題</span>
<!--/-->
<span class="factorization-label" style="left:25.8824%;top:16.2791%">$\operatorname{Lift}\,\operatorname{Bool}$</span>
<span class="factorization-label" style="left:74.1176%;top:16.2791%">$\operatorname{Lift}\,\operatorname{Bool}$</span>
<span class="factorization-label" style="left:25.8824%;top:51.6279%">$\operatorname{hProp}\,\ell$</span>
<span class="factorization-label" style="left:25.8824%;top:55.9302%">$\scriptstyle \operatorname{isEssSmall}:\ \Omega\mathrm{Resizing}\,\ell$</span>
<span class="factorization-label" style="left:74.1176%;top:51.6279%">$\Omega_\sharp\,\ell$</span>
<span class="factorization-label" style="left:74.1176%;top:55.9302%">$\scriptstyle \operatorname{isEssSmall}:\ \Omega_\sharp\mathrm{Resizing}\,\ell$</span>
<span class="factorization-label" style="left:25.8824%;top:90.6977%">$\operatorname{hProp}\,(\ell+1)$</span>
<span class="factorization-label" style="left:74.1176%;top:88.8372%">$\Omega_\sharp\,(\ell+1)$</span>
<!--en-->
<span class="factorization-label" style="left:74.1176%;top:93.1395%">stable reading</span>
<!--zh-->
<span class="factorization-label" style="left:74.1176%;top:93.1395%">稳定读法</span>
<!--ja-->
<span class="factorization-label" style="left:74.1176%;top:93.1395%">安定な読み方</span>
<!--/-->
<span class="factorization-label" style="left:28.2353%;top:28.2558%">$\scriptstyle \operatorname{bit}$</span>
<span class="factorization-label" style="left:28.2353%;top:34.3023%">$\scriptstyle\operatorname{isEquiv}\Leftrightarrow$</span>
<span class="factorization-label" style="left:28.2353%;top:38.9535%">$\scriptstyle \operatorname{LEM}\,\ell$</span>
<span class="factorization-label" style="left:28.2353%;top:66.0465%">$\scriptstyle \operatorname{liftHProp}$</span>
<span class="factorization-label" style="left:28.2353%;top:72.093%">$\scriptstyle\operatorname{isEquiv}\Leftrightarrow$</span>
<span class="factorization-label" style="left:28.2353%;top:76.7442%">$\scriptstyle \operatorname{PropResizing}\,\ell$</span>
<span class="factorization-label" style="left:76.4706%;top:28.2558%">$\scriptstyle \operatorname{bit}_\sharp$</span>
<span class="factorization-label" style="left:76.4706%;top:34.3023%">$\scriptstyle\operatorname{isEquiv}\Leftrightarrow$</span>
<span class="factorization-label" style="left:76.4706%;top:38.9535%">$\scriptstyle \operatorname{WLEM}\,\ell$</span>
<span class="factorization-label" style="left:76.4706%;top:66.0465%">$\scriptstyle \mathrm{lift}\Omega_\sharp$</span>
<span class="factorization-label" style="left:76.4706%;top:72.093%">$\scriptstyle\operatorname{isEquiv}\Leftrightarrow$</span>
<span class="factorization-label" style="left:76.4706%;top:76.7442%">$\scriptstyle \operatorname{StableResizing}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:50.6977%">$\scriptstyle\operatorname{fst}$</span>
<span class="factorization-label" style="left:50%;top:87.907%">$\scriptstyle\operatorname{fst}$</span>
</div>
</div>
</div>
<figcaption id="fig-truth-value-chain-caption">
<!--en-->
Three questions of a type of truth values: is it the Booleans, is it invariant one level up, is it small at its level
<!--zh-->
关于真值类型的三个问题：是否就是布尔值，抬一级是否不变，在本级是否小
<!--ja-->
真理値の型への三つの問い。ブール値か、一つ上で不変か、自分のレベルで小さいか
<!--/-->
</figcaption>
</figure>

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

Copies one level down and smallness ask for different data. In the figure, null resizing `nr`{.Agda} sends each null proposition $(P_i, n_i)$ of $\operatorname{hProp}_{\sharp}\,\ell\,(\ell+1)$, a proposition one level up with its proof of nullness, to a small proposition $Q_i$ and an equivalence $e_i$; Ω♯-resizing gives one type $\Omega$ at level $\ell$ and one equivalence $e$, under which each small truth value $T_i$ has a code $c_i$.
<!--zh-->
小真值就是等级 `ℓ`{.Agda} 上的稳定命题，所以 Ω♯ 降级说的是一个等级上的稳定命题是小的；de Jong 与 Escardó 称之为 Ω¬¬ 降级。这个陈述本身是零化命题：如果在某个不可反驳命题的每个证明之下，`Ω♯ ℓ`{.Agda} 都有小副本，那么把这些副本粘合起来就直接得到一个。因此它的内部形式说的并不比外部形式少。

低一级的副本与小，要求的是不同的数据。图中的零化命题降级 `nr`{.Agda} 把 $\operatorname{hProp}_{\sharp}\,\ell\,(\ell+1)$ 的每个零化命题 $(P_i, n_i)$ (高一级的命题连同它的零化性证明) 送到小命题 $Q_i$ 与等价 $e_i$；Ω♯ 降级则给出等级 $\ell$ 上的一个类型 $\Omega$ 与一个等价 $e$，在它之下每个小真值 $T_i$ 都有编码 $c_i$。
<!--ja-->
小さな真理値はレベル `ℓ`{.Agda} の安定な命題なので、Ω♯ リサイズは、一つのレベルの安定な命題が小さいことを述べる。de Jong と Escardó はこれを Ω¬¬ リサイズと呼ぶ。この主張はそれ自体が零化命題である。反論不能な命題のどの証明のもとでも `Ω♯ ℓ`{.Agda} に小さな複製があるなら、それらを貼り合わせると直接一つ得られる。したがってその内部の形は外部の形より少ないことを述べてはいない。

一つ下のレベルの複製と小ささは、異なるデータを求める。図中の零化命題リサイズ `nr`{.Agda} は、$\operatorname{hProp}_{\sharp}\,\ell\,(\ell+1)$ の各零化命題 $(P_i, n_i)$、すなわち一つ上のレベルの命題とその零化性の証明を、小さな命題 $Q_i$ と同値 $e_i$ に送る。Ω♯ リサイズは、レベル $\ell$ の一つの型 $\Omega$ と一つの同値 $e$ を与え、そのもとで各小さな真理値 $T_i$ は符号 $c_i$ をもつ。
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

$$(P_i,n_i) : \operatorname{hProp}_{\sharp}\,\ell\,(\ell+1)$$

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
  smallNull Q = (x : X) → isIrrefutable ⟨ equivFun e x ⟩ → (⟨ equivFun e x ⟩ → ⟨ Q ⟩) → ⟨ Q ⟩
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
    (λ m P d f → m (invEq e P) (subst (λ R → isIrrefutable ⟨ R ⟩) (sym (secEq e P)) d)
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
Let a unique predicate `φ`{.Agda}, with uniqueness `u`{.Agda}, and an irrefutable existence `nn`{.Agda} be given. The proposition `W`{.Agda} of its solutions is null for level `ℓ`{.Agda}, as shown below, and null resizing gives it a small copy; `null→stableˢ`{.Agda} then removes the double negation from `nn`{.Agda}, a proof of `isIrrefutable ⟨ W ⟩`{.Agda}.
<!--zh-->
给定唯一谓词 `φ`{.Agda} 及其唯一性 `u`{.Agda}，以及不可反驳的存在 `nn`{.Agda}。由下文，其解构成的命题 `W`{.Agda} 相对于等级 `ℓ`{.Agda} 是零化命题，零化命题降级为它提供小副本；于是 `null→stableˢ`{.Agda} 去掉 `nn`{.Agda} 上的双重否定，`nn`{.Agda} 是 `isIrrefutable ⟨ W ⟩`{.Agda} 的证明。
<!--ja-->
一意性 `u`{.Agda} をもつ述語 `φ`{.Agda} と、反論不能な存在 `nn`{.Agda} が与えられたとする。その解の命題 `W`{.Agda} は、下で示すようにレベル `ℓ`{.Agda} に関して零化命題であり、零化命題リサイズがそれに小さな複製を与える。そこで `null→stableˢ`{.Agda} が、`isIrrefutable ⟨ W ⟩`{.Agda} の証明 `nn`{.Agda} から二重否定を外す。
<!--/-->

```agda
  extract : Extraction X
  extract φ u nn = null→stableˢ W (nr W nW) nW nn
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
  D = ∥ ⟨ A ⟩ ⊎ (⟨ A ⟩ → ⊥₀) ∥♯ₚ[ ℓ ]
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
isSheafΩ♯→StableResizing {ℓ} s = Separated (Ω♯ ℓ) s ((⊤* , isProp⊤*) , null⊤ ℓ) ((⊥* , isProp⊥*) , null⊥ ℓ) (λ T → T .fst) tt* ⊥*-rec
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

The principles of the middle column are thus sheaf conditions one level up, for every set with stable identity, for [V♯](V.Hierarchy.html#V♯){.Agda}, or for one small set. In the figure, the left column holds the three principles that give copies one level down, each named by the propositions it copies: all propositions at level $\ell+1$, those null for level $\ell$, and those null for level $\ell+1$, where $\ell+1$ stands for `ℓ-suc ℓ`{.Agda}. The right column reads the same principles as sheaf conditions one level up: the sheaf lift for every set with stable identity that is a sheaf for level $\ell$, the [description principle]{.term-ref #description-principle} for $V_\sharp$, and the small truth values. The sign between two boxes is an equivalence of this section, and an arrow is an implication: down the left column `PropResizing→NullResizing`{.Agda} and `NullResizing→StableResizing`{.Agda}, and from the sheaf lift to the condition on $V_\sharp$ by taking that instance. At the bottom is the lemma `Separated`{.Agda} with its two instances, the points $\top$ and $\bot$ of `Ω♯ ℓ`{.Agda} and the points $\varnothing$ and $\{\varnothing\}$ of $V_\sharp$. Propositional resizing is not the sheaf condition of one object, so the top right cell is empty. The dashed frame marks the condition on $V_\sharp$, an assumption of the book.
<!--zh-->
后面各章的集合类型 [V♯](V.Hierarchy.html#V♯){.Agda} 是有稳定相等的集合，并且相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}。[描述原理]{.term-ref #description-principle} [Description](V.Description.html#Description){.Agda} 说它是高一级的层。它在那里定义，连同它与本节的两个关系：层抬升给出它，它又经由 `Separated`{.Agda} 给出稳定命题降级。第一个关系的逆预计不成立：一个具有恒定小宇宙的 Kripke [模型]{.term-ref #model}满足这条原理、稳定命题降级与 Ω♯ 降级，却不满足零化命题降级。本书不形式化它。

于是，中间一列的原理都是在高一级上的[层]{.term-ref #sheaf}条件，分别针对所有有稳定相等的集合、[V♯](V.Hierarchy.html#V♯){.Agda}，或者一个小集合。图中的左列是给出低一级副本的三条原理，各按它所复制的命题命名：等级 $\ell+1$ 上的所有命题、相对于等级 $\ell$ 的零化命题，以及相对于等级 $\ell+1$ 的零化命题，其中 $\ell+1$ 代表 `ℓ-suc ℓ`{.Agda}。右列把同样的原理读作高一级的[层]{.term-ref #sheaf}条件：对每个有稳定相等、且相对于等级 $\ell$ 是[层]{.term-ref #sheaf}的集合的层抬升，对 $V_\sharp$ 的[描述原理]{.term-ref #description-principle}，以及对小真值的条件。两个框之间的记号是本节的等价，箭头是蕴涵：左列向下是 `PropResizing→NullResizing`{.Agda} 与 `NullResizing→StableResizing`{.Agda}，从层抬升到 $V_\sharp$ 上的条件则是取这个实例。最下面是引理 `Separated`{.Agda} 及其两个实例：`Ω♯ ℓ`{.Agda} 的两点 $\top$ 与 $\bot$，以及 $V_\sharp$ 的两点 $\varnothing$ 与 $\{\varnothing\}$。命题降级不是某一个对象的[层]{.term-ref #sheaf}条件，所以右上一格是空的。虚线框标出 $V_\sharp$ 上的条件，它是本书的假设之一。
<!--ja-->
後の章の集合の型 [V♯](V.Hierarchy.html#V♯){.Agda} は、安定な相等をもち、レベル `ℓ`{.Agda} に関して層である集合である。[記述原理]{.term-ref #description-principle} [Description](V.Description.html#Description){.Agda} は、それが一つ上のレベルの層であることを述べる。それはそこで定義され、本節との二つの関係も示される。層の持ち上げはそれを与え、それは `Separated`{.Agda} を通して安定命題リサイズを与える。第一の関係の逆は期待されない。一定の小さな宇宙をもつ Kripke [モデル]{.term-ref #model}は、この原理、安定命題リサイズ、Ω♯ リサイズを満たすが、零化命題リサイズを満たさない。本書はそれを形式化しない。

こうして中央の列の原理は、安定な相等をもつすべての集合、[V♯](V.Hierarchy.html#V♯){.Agda}、あるいは一つの小さな集合についての、一つ上のレベルでの層条件である。図中の左の列は、一つ下のレベルの複製を与える三つの原理であり、それぞれ複製する命題によって名付けられている。レベル $\ell+1$ のすべての命題、レベル $\ell$ に関する零化命題、レベル $\ell+1$ に関する零化命題である。$\ell+1$ は `ℓ-suc ℓ`{.Agda} を表す。右の列は同じ原理を一つ上のレベルでの層条件として読む。安定な相等をもちレベル $\ell$ に関して層であるすべての集合についての層の持ち上げ、$V_\sharp$ についての[記述原理]{.term-ref #description-principle}、そして小さな真理値についての条件である。二つの枠の間の記号は本節の同値であり、矢印は含意である。左の列を下る `PropResizing→NullResizing`{.Agda} と `NullResizing→StableResizing`{.Agda}、そして層の持ち上げから実例 $V_\sharp$ をとって $V_\sharp$ についての条件へ至る含意である。最下段は補題 `Separated`{.Agda} とその二つの実例、`Ω♯ ℓ`{.Agda} の二点 $\top$ と $\bot$、$V_\sharp$ の二点 $\varnothing$ と $\{\varnothing\}$ である。命題リサイズは一つの対象の層条件ではないので、右上の枠は空である。破線の枠は $V_\sharp$ についての条件を示し、これは本書の仮定の一つである。
<!--/-->

<figure class="book-diagram" id="fig-copies-and-sheaf-lifts" aria-describedby="fig-copies-and-sheaf-lifts-caption">
<div class="diagram-framed">
<div class="hlevel-link-right">
<div class="path-stage" style="aspect-ratio:790 / 600">
<svg viewBox="0 0 790 600" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="170" y="68" width="220" height="64"/>
<rect class="diagram-space-shape" x="170" y="168" width="220" height="64"/>
<rect class="diagram-space-shape" x="170" y="368" width="220" height="64"/>
<rect class="diagram-space-shape" x="480" y="168" width="240" height="64"/>
<rect class="diagram-space-shape" x="480" y="268" width="240" height="64"/>
<path class="diagram-guide" d="M474 262 H726 V338 H474 V262"/>
<rect class="diagram-space-shape" x="480" y="368" width="240" height="64"/>
<path class="diagram-map-line" d="M280 135 L280 165"/>
<path class="diagram-map-tip" d="M284.2 158.0 L280 165 L275.8 158.0"/>
<path class="diagram-map-line" d="M280 235 L280 365"/>
<path class="diagram-map-tip" d="M284.2 358.0 L280 365 L275.8 358.0"/>
<path class="diagram-map-line" d="M600 235 L600 259"/>
<path class="diagram-map-tip" d="M604.2 252.0 L600 259 L595.8 252.0"/>
<rect class="diagram-space-shape" x="240" y="492" width="400" height="66"/>
<path class="diagram-map-line" d="M540 435 L510 489"/>
<path class="diagram-map-tip" d="M517.1 484.9 L510 489 L509.7 480.8"/>
<path class="diagram-map-line" d="M726 300 Q785 545 643 533"/>
<path class="diagram-map-tip" d="M649.6 537.8 L643 533 L650.3 529.4"/>
<path class="diagram-map-line" d="M330 489 L270 435"/>
<path class="diagram-map-tip" d="M272.4 442.8 L270 435 L278.0 436.6"/>
</svg>
<!--en-->
<span class="factorization-label" style="left:35.443%;top:4%">copies one level down</span>
<!--zh-->
<span class="factorization-label" style="left:35.443%;top:4%">低一级的副本</span>
<!--ja-->
<span class="factorization-label" style="left:35.443%;top:4%">一つ下のレベルの複製</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:75.9494%;top:4%">sheaves one level up</span>
<!--zh-->
<span class="factorization-label" style="left:75.9494%;top:4%">高一级的层</span>
<!--ja-->
<span class="factorization-label" style="left:75.9494%;top:4%">一つ上のレベルの層</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:8.8608%;top:16.6667%">all propositions</span>
<!--zh-->
<span class="factorization-label" style="left:8.8608%;top:16.6667%">所有命题</span>
<!--ja-->
<span class="factorization-label" style="left:8.8608%;top:16.6667%">すべての命題</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:8.8608%;top:33.3333%">null propositions</span>
<!--zh-->
<span class="factorization-label" style="left:8.8608%;top:33.3333%">零化命题</span>
<!--ja-->
<span class="factorization-label" style="left:8.8608%;top:33.3333%">零化命題</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:8.8608%;top:50%">the sets $V_\sharp$</span>
<!--zh-->
<span class="factorization-label" style="left:8.8608%;top:50%">集合 $V_\sharp$</span>
<!--ja-->
<span class="factorization-label" style="left:8.8608%;top:50%">集合 $V_\sharp$</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:8.8608%;top:66.6667%">stable propositions</span>
<!--zh-->
<span class="factorization-label" style="left:8.8608%;top:66.6667%">稳定命题</span>
<!--ja-->
<span class="factorization-label" style="left:8.8608%;top:66.6667%">安定な命題</span>
<!--/-->
<span class="factorization-label" style="left:35.443%;top:15%">$\operatorname{PropResizing}\,\ell$</span>
<span class="factorization-label" style="left:35.443%;top:18.8333%">$\scriptstyle A : \operatorname{hProp}\,(\ell+1)$</span>
<span class="factorization-label" style="left:35.443%;top:31.6667%">$\operatorname{NullResizing}\,\ell$</span>
<span class="factorization-label" style="left:35.443%;top:35.5%">$\scriptstyle \operatorname{isNull}\,\ell\,A$</span>
<span class="factorization-label" style="left:35.443%;top:65%">$\operatorname{StableResizing}\,\ell$</span>
<span class="factorization-label" style="left:35.443%;top:68.8333%">$\scriptstyle \operatorname{isNull}\,(\ell+1)\,A$</span>
<span class="factorization-label" style="left:75.9494%;top:31.6667%">$\operatorname{SheafLift}\,\ell$</span>
<span class="factorization-label" style="left:75.9494%;top:35.5%">$\scriptstyle \operatorname{isSet}\,X,\ \operatorname{isSheaf}\,\ell\,X,\ \operatorname{Stable{\equiv}}\,X$</span>
<span class="factorization-label" style="left:75.9494%;top:48.3333%">$\operatorname{Description}\,\ell$</span>
<span class="factorization-label" style="left:75.9494%;top:52.1667%">$\scriptstyle =\ \operatorname{isSheaf}\,(\ell+1)\,V_\sharp$</span>
<span class="factorization-label" style="left:75.9494%;top:66.6667%">$\operatorname{isSheaf}\,(\ell+1)\,(\Omega_\sharp\,\ell)$</span>
<span class="factorization-label" style="left:55.0633%;top:33.3333%">$\Leftrightarrow$</span>
<span class="factorization-label" style="left:55.0633%;top:66.6667%">$\Leftrightarrow$</span>
<span class="factorization-label" style="left:55.6962%;top:85.8333%">$\operatorname{Separated}$</span>
<span class="factorization-label" style="left:55.6962%;top:89.6667%">$\scriptstyle \operatorname{isSheaf}\,(\ell+1)\,X,\ \ S\,a_0,\ \ \neg\,S\,a_1\ \ \Rightarrow\ \ \operatorname{StableResizing}\,\ell$</span>
<!--en-->
<span class="factorization-label" style="left:8.8608%;top:87.5%">the lemma</span>
<!--zh-->
<span class="factorization-label" style="left:8.8608%;top:87.5%">引理</span>
<!--ja-->
<span class="factorization-label" style="left:8.8608%;top:87.5%">補題</span>
<!--/-->
<span class="factorization-label" style="left:75.443%;top:77%">$\scriptstyle\top,\ \bot$</span>
<span class="factorization-label" style="left:89.1139%;top:78%">$\scriptstyle\varnothing,\ \{\varnothing\}$</span>
<!--en-->
<span class="factorization-label" style="left:55.6962%;top:97.5%">dashed frame: assumed by the book</span>
<!--zh-->
<span class="factorization-label" style="left:55.6962%;top:97.5%">虚线框：本书的假设</span>
<!--ja-->
<span class="factorization-label" style="left:55.6962%;top:97.5%">破線の枠：本書の仮定</span>
<!--/-->
</div>
</div>
<div class="hlevel-link-down">
<div class="path-stage diagram-compact-stage" style="aspect-ratio:340 / 470">
<svg viewBox="0 0 340 470" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="10" y="54" width="152" height="58"/>
<rect class="diagram-space-shape" x="10" y="152" width="152" height="58"/>
<rect class="diagram-space-shape" x="10" y="250" width="152" height="58"/>
<rect class="diagram-space-shape" x="178" y="152" width="152" height="58"/>
<rect class="diagram-space-shape" x="178" y="250" width="152" height="58"/>
<rect class="diagram-space-shape" x="178" y="354" width="152" height="58"/>
<path class="diagram-guide" d="M173 349 H335 V417 H173 V349"/>
<rect class="diagram-space-shape" x="10" y="354" width="152" height="58"/>
<path class="diagram-map-line" d="M86 115 L86 149"/>
<path class="diagram-map-tip" d="M90.2 142.0 L86 149 L81.8 142.0"/>
<path class="diagram-map-line" d="M86 213 L86 247"/>
<path class="diagram-map-tip" d="M90.2 240.0 L86 247 L81.8 240.0"/>
<path class="diagram-map-line" d="M116 351 L116 311"/>
<path class="diagram-map-tip" d="M111.8 318.0 L116 311 L120.2 318.0"/>
<path class="diagram-map-line" d="M214 311 L165 371"/>
<path class="diagram-map-tip" d="M170.5 369.0 L165 371 L165.8 365.2"/>
<path class="diagram-map-line" d="M170 393 L165 393"/>
<path class="diagram-map-tip" d="M170.0 396.0 L165 393 L170.0 390.0"/>
<path class="diagram-map-line" d="M331 191 Q340 282 304 346"/>
<path class="diagram-map-tip" d="M309.1 343.1 L304 346 L303.8 340.2"/>
</svg>
<!--en-->
<span class="factorization-label" style="left:25.2941%;top:3.4043%">copies one level down</span>
<!--zh-->
<span class="factorization-label" style="left:25.2941%;top:3.4043%">低一级的副本</span>
<!--ja-->
<span class="factorization-label" style="left:25.2941%;top:3.4043%">一つ下の複製</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:74.7059%;top:3.4043%">sheaves one level up</span>
<!--zh-->
<span class="factorization-label" style="left:74.7059%;top:3.4043%">高一级的层</span>
<!--ja-->
<span class="factorization-label" style="left:74.7059%;top:3.4043%">一つ上の層</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:50%;top:8.5106%">all propositions</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:8.5106%">所有命题</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:8.5106%">すべての命題</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:50%;top:29.3617%">null propositions</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:29.3617%">零化命题</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:29.3617%">零化命題</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:50%;top:50.2128%">stable propositions</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:50.2128%">稳定命题</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:50.2128%">安定な命題</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:74.7059%;top:71.0638%">the sets $V_\sharp$</span>
<!--zh-->
<span class="factorization-label" style="left:74.7059%;top:71.0638%">集合 $V_\sharp$</span>
<!--ja-->
<span class="factorization-label" style="left:74.7059%;top:71.0638%">集合 $V_\sharp$</span>
<!--/-->
<span class="factorization-label" style="left:25.2941%;top:17.6596%">$\operatorname{PropResizing}\,\ell$</span>
<span class="factorization-label" style="left:25.2941%;top:38.5106%">$\operatorname{NullResizing}\,\ell$</span>
<span class="factorization-label" style="left:25.2941%;top:59.3617%">$\operatorname{StableResizing}\,\ell$</span>
<span class="factorization-label" style="left:74.7059%;top:38.5106%">$\operatorname{SheafLift}\,\ell$</span>
<span class="factorization-label" style="left:74.7059%;top:57.1277%">$\operatorname{isSheaf}\,(\ell+1)$</span>
<span class="factorization-label" style="left:74.7059%;top:61.5957%">$(\Omega_\sharp\,\ell)$</span>
<span class="factorization-label" style="left:74.7059%;top:79.7872%">$\operatorname{Description}\,\ell$</span>
<span class="factorization-label" style="left:74.7059%;top:83.7234%">$\scriptstyle =\operatorname{isSheaf}\,(\ell+1)\,V_\sharp$</span>
<span class="factorization-label" style="left:25.2941%;top:79.7872%">$\operatorname{Separated}$</span>
<span class="factorization-label" style="left:25.2941%;top:83.7234%">$\scriptstyle S\,a_0,\ \neg\,S\,a_1$</span>
<span class="factorization-label" style="left:50%;top:38.5106%">$\scriptstyle\Leftrightarrow$</span>
<span class="factorization-label" style="left:50%;top:59.3617%">$\scriptstyle\Leftrightarrow$</span>
<span class="factorization-label" style="left:42.3529%;top:69.5745%">$\scriptstyle\top,\ \bot$</span>
<span class="factorization-label" style="left:50%;top:91.0638%">$\scriptstyle\varnothing,\ \{\varnothing\}$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:96.1702%">dashed frame: assumed by the book</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:96.1702%">虚线框：本书的假设</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:96.1702%">破線の枠：本書の仮定</span>
<!--/-->
</div>
</div>
</div>
<figcaption id="fig-copies-and-sheaf-lifts-caption">
<!--en-->
Each copying principle of the middle column is a sheaf condition one level up, and a sheaf one level up with two separated points gives stable resizing
<!--zh-->
中间一列的每条复制原理都是高一级的层条件，而有两个被分开的点的高一级的层给出稳定命题降级
<!--ja-->
中央の列の複製の原理はそれぞれ一つ上のレベルでの層条件であり、分けられた二点をもつ一つ上のレベルの層は安定命題リサイズを与える
<!--/-->
</figcaption>
</figure>

<!--en-->
## The grid of resizing principles

The principles of this chapter fill a grid. Its columns are the three questions. Its rows are all propositions and the stable ones, and the middle column has two more principles between them: null resizing and the [description principle]{.term-ref #description-principle}.

In each column every principle implies those below it: in the first column excluded middle implies its weak form, by the preceding chapter; in the second `PropResizing→NullResizing`{.Agda}, then the two relations of the [description principle]{.term-ref #description-principle} to null resizing and stable resizing shown in its chapter; `ΩResizing→Ω♯Resizing`{.Agda} in the third. In each row excluded middle implies the other two principles of its row (`LEM→ΩResizing`{.Agda}, `LEM→PropResizing`{.Agda}, `WLEM→Ω♯Resizing`{.Agda}, `WLEM→StableResizing`{.Agda}), invariance from excluded middle one level up. The first column is neither provable nor assumed; it anchors the grid in the familiar principles.

The top row holds the principles of the literature, studied by de Jong and Escardó in [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023). In their naming the right cell `ΩResizing ℓ`{.Agda}, the smallness of `hProp ℓ`{.Agda}, is Ω-resizing for a single universe, and their Ω¬¬-resizing is the bottom right cell, Ω♯-resizing. The smallness of `hProp (ℓ-suc ℓ)`{.Agda} at level `ℓ`{.Agda}, their Ω-resizing from the universe one level up into level `ℓ`{.Agda}, is what this book writes [Ω⁺-resizing]{.term-intro #proposition-universe-resizing}. It is equivalent to propositional resizing and Ω-resizing together, the middle and right cells of the top row, and so gives every principle of the grid outside the first column, and with them both assumptions of the book: propositional resizing gives the [description principle]{.term-ref #description-principle} through null resizing, and Ω-resizing gives Ω♯-resizing. Ω-resizing alone gives Ω♯-resizing; the [description principle]{.term-ref #description-principle} comes from the middle column.

In the figure, the columns are the three questions and the rows the propositions or sets concerned; $\ell+1$ stands for `ℓ-suc ℓ`{.Agda}. Each box names its principle and the characterization proved for it. An arrow is an implication: down each column, and from excluded middle to the other principles of its row, where the arrows marked $\ell+1$ start from excluded middle one level up. The dashed frames mark the two assumptions of the book.
<!--zh-->
## 降级原理的格局

本章的原理排成一个格局。它的三列是三个问题；它的行是所有命题与稳定命题，中间一列在两行之间另有两条原理：零化命题降级与[描述原理]{.term-ref #description-principle}。

在每一列中，每条原理都蕴涵它下面的原理：第一列中，排中律蕴涵它的弱形式，见上一章；第二列是 `PropResizing→NullResizing`{.Agda}，以及[描述原理]{.term-ref #description-principle}一章中它与零化命题降级、稳定命题降级的两个关系；第三列是 `ΩResizing→Ω♯Resizing`{.Agda}。在每一行中，排中律蕴涵该行的另外两条原理 (`LEM→ΩResizing`{.Agda}、`LEM→PropResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda}、`WLEM→StableResizing`{.Agda})，其中不变性来自高一级的排中律。第一列既无法证明，也不被假设；它把格局锚定在熟悉的原理上。

最上面一行是文献中的原理，de Jong 与 Escardó 在 [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023) 中研究了它们。按他们的说法，右边一格 `ΩResizing ℓ`{.Agda}，即 `hProp ℓ`{.Agda} 是小的，是单个宇宙的 Ω-resizing；他们的 Ω¬¬-resizing 就是右下一格，即 Ω♯ 降级。`hProp (ℓ-suc ℓ)`{.Agda} 在等级 `ℓ`{.Agda} 上是小的，即他们从高一级的宇宙到等级 `ℓ`{.Agda} 的 Ω-resizing，本书记作 [Ω⁺ 降级]{.term-intro #proposition-universe-resizing}。它等价于命题降级与 Ω 降级合起来，即最上面一行的中间与右边两格，所以给出格局中第一列以外的每条原理，从而给出本书的两个假设：命题降级经由零化命题降级给出[描述原理]{.term-ref #description-principle}，Ω 降级给出 Ω♯ 降级。单独的 Ω 降级给出 Ω♯ 降级；[描述原理]{.term-ref #description-principle}则来自中间一列。

图中的三列是三个问题，各行是所涉及的命题或集合；$\ell+1$ 代表 `ℓ-suc ℓ`{.Agda}。每个框写出它的原理以及为它证明的刻画。箭头是蕴涵：沿每一列向下，以及从排中律到同一行的其他原理，其中标有 $\ell+1$ 的箭头从高一级的排中律出发。虚线框标出本书的两个假设。
<!--ja-->
## リサイズの原理の配置

本章の原理は一つの表を埋める。列は三つの問いであり、行はすべての命題と安定な命題である。中央の列には、二つの行の間にさらに二つの原理、零化命題リサイズと[記述原理]{.term-ref #description-principle}がある。

各列では、どの原理もその下の原理を含意する。第一の列では前章により排中律がその弱い形を含意し、第二の列では `PropResizing→NullResizing`{.Agda} と、[記述原理]{.term-ref #description-principle}の章で示す零化命題リサイズ、安定命題リサイズとの二つの関係、第三の列では `ΩResizing→Ω♯Resizing`{.Agda} である。各行では、排中律がその行の残る二つの原理を含意する (`LEM→ΩResizing`{.Agda}、`LEM→PropResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda}、`WLEM→StableResizing`{.Agda})。不変性は一つ上のレベルの排中律から得る。第一の列は証明できず、仮定もしない。それはこの表をよく知られた原理につなぎ留める。

最上段の行は文献の原理であり、de Jong と Escardó が [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023) で調べている。その用語では、右の枠 `ΩResizing ℓ`{.Agda}、すなわち `hProp ℓ`{.Agda} が小さいことは一つの宇宙についての Ω-resizing であり、その Ω¬¬-resizing は右下の枠、すなわち Ω♯ リサイズである。`hProp (ℓ-suc ℓ)`{.Agda} がレベル `ℓ`{.Agda} で小さいこと、すなわち一つ上の宇宙からレベル `ℓ`{.Agda} への彼らの Ω-resizing を、本書は [Ω⁺ リサイズ]{.term-intro #proposition-universe-resizing}と書く。それは命題リサイズと Ω リサイズを合わせたもの、すなわち最上段の中央と右の枠と同値であり、したがって第一の列以外の表のすべての原理を与え、それを通して本書の二つの仮定を与える。命題リサイズは零化命題リサイズを通して[記述原理]{.term-ref #description-principle}を与え、Ω リサイズは Ω♯ リサイズを与える。Ω リサイズ単独から得られるのは Ω♯ リサイズであり、[記述原理]{.term-ref #description-principle}は中央の列から来る。

図中の三つの列は三つの問いであり、各行は関係する命題または集合である。$\ell+1$ は `ℓ-suc ℓ`{.Agda} を表す。各枠には、その原理と、それについて証明した特徴づけを書く。矢印は含意であり、各列を下る含意と、排中律からその行の他の原理への含意である。$\ell+1$ と記した矢印は一つ上のレベルの排中律から出る。破線の枠は本書の二つの仮定を示す。
<!--/-->

<figure class="book-diagram" id="fig-resizing-grid" aria-describedby="fig-resizing-grid-caption">
<div class="diagram-framed">
<div class="hlevel-link-right">
<div class="path-stage" style="aspect-ratio:760 / 590">
<svg viewBox="0 0 760 590" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="133" y="98" width="184" height="74"/>
<rect class="diagram-space-shape" x="133" y="413" width="184" height="74"/>
<rect class="diagram-space-shape" x="348" y="98" width="184" height="74"/>
<rect class="diagram-space-shape" x="348" y="203" width="184" height="74"/>
<rect class="diagram-space-shape" x="348" y="308" width="184" height="74"/>
<rect class="diagram-space-shape" x="348" y="413" width="184" height="74"/>
<rect class="diagram-space-shape" x="563" y="98" width="184" height="74"/>
<rect class="diagram-space-shape" x="563" y="413" width="184" height="74"/>
<path class="diagram-guide" d="M341 301 H539 V389 H341 V301"/>
<path class="diagram-guide" d="M556 406 H754 V494 H556 V406"/>
<path class="diagram-map-line" d="M440 174 L440 201"/>
<path class="diagram-map-tip" d="M444.2 194.0 L440 201 L435.8 194.0"/>
<path class="diagram-map-line" d="M440 279 L440 299"/>
<path class="diagram-map-tip" d="M444.2 292.0 L440 299 L435.8 292.0"/>
<path class="diagram-map-line" d="M440 391 L440 411"/>
<path class="diagram-map-tip" d="M444.2 404.0 L440 411 L435.8 404.0"/>
<path class="diagram-map-line" d="M225 174 L225 411"/>
<path class="diagram-map-tip" d="M229.2 404.0 L225 411 L220.8 404.0"/>
<path class="diagram-map-line" d="M655 174 L655 404"/>
<path class="diagram-map-tip" d="M659.2 397.0 L655 404 L650.8 397.0"/>
<path class="diagram-map-line" d="M319 135 L346 135"/>
<path class="diagram-map-tip" d="M339.0 130.8 L346 135 L339.0 139.2"/>
<path class="diagram-map-line" d="M319 450 L346 450"/>
<path class="diagram-map-tip" d="M339.0 445.8 L346 450 L339.0 454.2"/>
<path class="diagram-map-line" d="M225 96 Q440 28 655 96"/>
<path class="diagram-map-tip" d="M649.6 89.9 L655 96 L647.1 97.9"/>
<path class="diagram-map-line" d="M225 489 Q440 557 655 496"/>
<path class="diagram-map-tip" d="M647.1 493.9 L655 496 L649.4 502.0"/>
</svg>
<!--en-->
<span class="factorization-label" style="left:29.6053%;top:3.7288%">the Booleans?</span>
<!--zh-->
<span class="factorization-label" style="left:29.6053%;top:3.7288%">是否就是布尔值</span>
<!--ja-->
<span class="factorization-label" style="left:29.6053%;top:3.7288%">ブール値か</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:57.8947%;top:3.7288%">invariant one level up?</span>
<!--zh-->
<span class="factorization-label" style="left:57.8947%;top:3.7288%">抬一级是否不变</span>
<!--ja-->
<span class="factorization-label" style="left:57.8947%;top:3.7288%">一つ上で不変か</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:86.1842%;top:3.7288%">small at its level?</span>
<!--zh-->
<span class="factorization-label" style="left:86.1842%;top:3.7288%">本级是否小</span>
<!--ja-->
<span class="factorization-label" style="left:86.1842%;top:3.7288%">自分のレベルで小さいか</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:7.8947%;top:22.8814%">all<br>propositions</span>
<!--zh-->
<span class="factorization-label" style="left:7.8947%;top:22.8814%">所有命题</span>
<!--ja-->
<span class="factorization-label" style="left:7.8947%;top:22.8814%">すべての<br>命題</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:7.8947%;top:40.678%">null<br>propositions</span>
<!--zh-->
<span class="factorization-label" style="left:7.8947%;top:40.678%">零化命题</span>
<!--ja-->
<span class="factorization-label" style="left:7.8947%;top:40.678%">零化命題</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:7.8947%;top:58.4746%">the sets<br>$V_\sharp$</span>
<!--zh-->
<span class="factorization-label" style="left:7.8947%;top:58.4746%">集合 $V_\sharp$</span>
<!--ja-->
<span class="factorization-label" style="left:7.8947%;top:58.4746%">集合 $V_\sharp$</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:7.8947%;top:76.2712%">stable<br>propositions</span>
<!--zh-->
<span class="factorization-label" style="left:7.8947%;top:76.2712%">稳定命题</span>
<!--ja-->
<span class="factorization-label" style="left:7.8947%;top:76.2712%">安定な命題</span>
<!--/-->
<span class="factorization-label" style="left:29.6053%;top:21.1864%">$\operatorname{LEM}\,\ell$</span>
<span class="factorization-label" style="left:29.6053%;top:25.0847%">$\scriptstyle \Leftrightarrow\ \operatorname{isEquiv}\,\operatorname{bit}$</span>
<span class="factorization-label" style="left:29.6053%;top:74.5763%">$\operatorname{WLEM}\,\ell$</span>
<span class="factorization-label" style="left:29.6053%;top:78.4746%">$\scriptstyle \Leftrightarrow\ \operatorname{isEquiv}\,\operatorname{bit}_\sharp$</span>
<span class="factorization-label" style="left:57.8947%;top:21.1864%">$\operatorname{PropResizing}\,\ell$</span>
<span class="factorization-label" style="left:57.8947%;top:25.0847%">$\scriptstyle \Leftrightarrow\ \operatorname{isEquiv}\,\operatorname{liftHProp}$</span>
<span class="factorization-label" style="left:57.8947%;top:38.9831%">$\operatorname{NullResizing}\,\ell$</span>
<span class="factorization-label" style="left:57.8947%;top:42.8814%">$\scriptstyle \Leftrightarrow\ \operatorname{SheafLift}\,\ell$</span>
<span class="factorization-label" style="left:57.8947%;top:56.7797%">$\operatorname{Description}\,\ell$</span>
<span class="factorization-label" style="left:57.8947%;top:60.678%">$\scriptstyle =\ \operatorname{isSheaf}\,(\ell+1)\,V_\sharp$</span>
<span class="factorization-label" style="left:57.8947%;top:72.8814%">$\operatorname{StableResizing}\,\ell$</span>
<span class="factorization-label" style="left:57.8947%;top:76.7797%">$\scriptstyle \Leftrightarrow\ \operatorname{isEquiv}\,\mathrm{lift}\Omega_\sharp$</span>
<span class="factorization-label" style="left:57.8947%;top:80.1695%">$\scriptstyle \Leftrightarrow\ \operatorname{isSheaf}\,(\ell+1)\,(\Omega_\sharp\,\ell)$</span>
<span class="factorization-label" style="left:86.1842%;top:21.1864%">$\Omega\mathrm{Resizing}\,\ell$</span>
<span class="factorization-label" style="left:86.1842%;top:25.0847%">$\scriptstyle =\ \operatorname{isEssSmall}\,(\operatorname{hProp}\,\ell)$</span>
<span class="factorization-label" style="left:86.1842%;top:74.5763%">$\Omega_\sharp\mathrm{Resizing}\,\ell$</span>
<span class="factorization-label" style="left:86.1842%;top:78.4746%">$\scriptstyle =\ \operatorname{isEssSmall}\,(\Omega_\sharp\,\ell)$</span>
<span class="factorization-label" style="left:43.75%;top:20.678%">$\scriptstyle\ell+1$</span>
<span class="factorization-label" style="left:43.75%;top:74.0678%">$\scriptstyle\ell+1$</span>
<!--en-->
<span class="factorization-label" style="left:57.8947%;top:95.7627%">dashed frame: assumed by the book</span>
<!--zh-->
<span class="factorization-label" style="left:57.8947%;top:95.7627%">虚线框：本书的假设</span>
<!--ja-->
<span class="factorization-label" style="left:57.8947%;top:95.7627%">破線の枠：本書の仮定</span>
<!--/-->
</div>
</div>
<div class="hlevel-link-down">
<div class="path-stage diagram-compact-stage" style="aspect-ratio:340 / 998">
<svg viewBox="0 0 340 998" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="25" y="50" width="290" height="74"/>
<path class="diagram-map-line" d="M170 126 L170 154"/>
<path class="diagram-map-tip" d="M174.2 147.0 L170 154 L165.8 147.0"/>
<rect class="diagram-space-shape" x="25" y="156" width="290" height="74"/>
<rect class="diagram-space-shape" x="25" y="298" width="290" height="74"/>
<path class="diagram-map-line" d="M170 374 L170 402"/>
<path class="diagram-map-tip" d="M174.2 395.0 L170 402 L165.8 395.0"/>
<rect class="diagram-space-shape" x="25" y="404" width="290" height="74"/>
<path class="diagram-map-line" d="M170 480 L170 502"/>
<path class="diagram-map-tip" d="M174.2 495.0 L170 502 L165.8 495.0"/>
<rect class="diagram-space-shape" x="25" y="510" width="290" height="74"/>
<path class="diagram-guide" d="M19 504 H321 V590 H19 V504"/>
<path class="diagram-map-line" d="M170 592 L170 614"/>
<path class="diagram-map-tip" d="M174.2 607.0 L170 614 L165.8 607.0"/>
<rect class="diagram-space-shape" x="25" y="616" width="290" height="74"/>
<rect class="diagram-space-shape" x="25" y="758" width="290" height="74"/>
<path class="diagram-map-line" d="M170 834 L170 856"/>
<path class="diagram-map-tip" d="M174.2 849.0 L170 856 L165.8 849.0"/>
<rect class="diagram-space-shape" x="25" y="864" width="290" height="74"/>
<path class="diagram-guide" d="M19 858 H321 V944 H19 V858"/>
</svg>
<!--en-->
<span class="factorization-label" style="left:50%;top:2.004%">the Booleans?</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:2.004%">是否就是布尔值</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:2.004%">ブール値か</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:50%;top:6.8637%">all propositions</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:6.8637%">所有命题</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:6.8637%">すべての命題</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:8.7174%">$\operatorname{LEM}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:10.5711%">$\scriptstyle \Leftrightarrow\ \operatorname{isEquiv}\,\operatorname{bit}$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:17.485%">stable propositions</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:17.485%">稳定命题</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:17.485%">安定な命題</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:19.3387%">$\operatorname{WLEM}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:21.1924%">$\scriptstyle \Leftrightarrow\ \operatorname{isEquiv}\,\operatorname{bit}_\sharp$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:26.8537%">invariant one level up?</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:26.8537%">抬一级是否不变</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:26.8537%">一つ上で不変か</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:50%;top:31.7134%">all propositions</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:31.7134%">所有命题</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:31.7134%">すべての命題</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:33.5671%">$\operatorname{PropResizing}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:35.4208%">$\scriptstyle \Leftrightarrow\ \operatorname{isEquiv}\,\operatorname{liftHProp},\quad\Leftarrow\ \operatorname{LEM}\,(\ell+1)$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:42.3347%">null propositions</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:42.3347%">零化命题</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:42.3347%">零化命題</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:44.1884%">$\operatorname{NullResizing}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:46.0421%">$\scriptstyle \Leftrightarrow\ \operatorname{SheafLift}\,\ell$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:52.9559%">the sets $V_\sharp$</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:52.9559%">集合 $V_\sharp$</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:52.9559%">集合 $V_\sharp$</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:54.8096%">$\operatorname{Description}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:56.6633%">$\scriptstyle =\ \operatorname{isSheaf}\,(\ell+1)\,V_\sharp$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:62.7756%">stable propositions</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:62.7756%">稳定命题</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:62.7756%">安定な命題</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:64.6293%">$\operatorname{StableResizing}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:66.483%">$\scriptstyle \Leftrightarrow\ \operatorname{isEquiv}\,\mathrm{lift}\Omega_\sharp,\quad\Leftarrow\ \operatorname{WLEM}\,(\ell+1)$</span>
<span class="factorization-label" style="left:50%;top:68.0862%">$\scriptstyle \Leftrightarrow\ \operatorname{isSheaf}\,(\ell+1)\,(\Omega_\sharp\,\ell)$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:72.9459%">small at its level?</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:72.9459%">本级是否小</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:72.9459%">自分のレベルで小さいか</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:50%;top:77.8056%">all propositions</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:77.8056%">所有命题</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:77.8056%">すべての命題</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:79.6593%">$\Omega\mathrm{Resizing}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:81.513%">$\scriptstyle =\ \operatorname{isEssSmall}\,(\operatorname{hProp}\,\ell),\quad\Leftarrow\ \operatorname{LEM}\,\ell$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:88.4269%">stable propositions</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:88.4269%">稳定命题</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:88.4269%">安定な命題</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:90.2806%">$\Omega_\sharp\mathrm{Resizing}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:92.1343%">$\scriptstyle =\ \operatorname{isEssSmall}\,(\Omega_\sharp\,\ell),\quad\Leftarrow\ \operatorname{WLEM}\,\ell$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:97.7956%">dashed frame: assumed by the book</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:97.7956%">虚线框：本书的假设</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:97.7956%">破線の枠：本書の仮定</span>
<!--/-->
</div>
</div>
</div>
<figcaption id="fig-resizing-grid-caption">
<!--en-->
The grid of resizing principles: implications run down each column and from excluded middle along each row; the book assumes the two principles in dashed frames
<!--zh-->
降级原理的格局：蕴涵沿每一列向下，并从排中律沿每一行展开；本书假设虚线框中的两条原理
<!--ja-->
リサイズの原理の配置。含意は各列を下り、排中律から各行に沿って進む。本書は破線の枠の二つの原理を仮定する
<!--/-->
</figcaption>
</figure>

<!--en-->
The book assumes one principle from each of the last two columns: the [description principle]{.term-ref #description-principle}, that [V♯](V.Hierarchy.html#V♯){.Agda} is a sheaf one level up, and Ω♯-resizing, taken as two separate parameters of types [Description](V.Description.html#Description){.Agda} and `Ω♯Resizing ℓ`{.Agda}. Stable resizing is derived from the first and passed to the parts that use it alone. Null resizing, propositional resizing, Ω-resizing and excluded middle are studied in this chapter but assumed nowhere. Both assumptions follow from Ω⁺-resizing, and neither is a principle of logic: the truth values of set theory are read in the stable reading, which is classical at no cost. Each part of the development takes only what it uses. Presentations of sets need only Ω♯-resizing, and the [description principle]{.term-ref #description-principle} enters only where a set described uniquely up to double negation must be produced as data.
<!--zh-->
本书在后两列中各假设一条原理：[描述原理]{.term-ref #description-principle}，即 [V♯](V.Hierarchy.html#V♯){.Agda} 是高一级的层，以及 Ω♯ 降级，作为类型分别为 [Description](V.Description.html#Description){.Agda} 与 `Ω♯Resizing ℓ`{.Agda} 的两个分开的参数。稳定命题降级由前者推出，并传给只用到它的部分。零化命题降级、命题降级、Ω 降级与排中律在本章中得到研究，但在任何地方都不被假设。两条假设都由 Ω⁺ 降级推出，而且都不是逻辑原理：集合论的真值按稳定读法来读，它无需代价就是经典的。本书的每一部分只取它用到的假设。集合的呈现只需要 Ω♯ 降级；[描述原理]{.term-ref #description-principle}只在必须把一个在双重否定意义下被唯一刻画的集合作为数据给出时才进场。
<!--ja-->
本書は後ろの二つの列から一つずつ原理を仮定する。[V♯](V.Hierarchy.html#V♯){.Agda} が一つ上のレベルの層であるという[記述原理]{.term-ref #description-principle}と、Ω♯ リサイズであり、型 [Description](V.Description.html#Description){.Agda} と `Ω♯Resizing ℓ`{.Agda} の別々の引数としてとる。安定命題リサイズは前者から導き、それだけを使う部分に渡す。零化命題リサイズ、命題リサイズ、Ω リサイズ、排中律は本章で調べるが、どこでも仮定しない。二つの仮定はどちらも Ω⁺ リサイズから従い、どちらも論理の原理ではない。集合論の真理値は安定な読み方で読まれ、それは代価なしに古典的である。展開の各部分は、自分が使う仮定だけをとる。集合の提示に要るのは Ω♯ リサイズだけであり、[記述原理]{.term-ref #description-principle}は、二重否定の意味で一意に記述される集合をデータとして与えなければならないところでだけ現れる。
<!--/-->

<!--en-->
## Recap

Essential smallness is measured by equivalence (`isEssSmall`{.Agda}, `isPropIsEssSmall`{.Agda}). Two rows of truth values, all propositions and the stable ones, form a chain from the Booleans through level `ℓ`{.Agda} to level `ℓ-suc ℓ`{.Agda} (`liftHProp`{.Agda}, `liftΩ♯`{.Agda}), and the chapter asked three questions of it. Whether a type of truth values is the Booleans is external excluded middle, settled in the preceding chapter. Invariance one level up is propositional resizing for all propositions (`PropResizing`{.Agda}, `PropResizing↔isEquivLiftHProp`{.Agda}) and stable resizing for the stable ones (`StableResizing`{.Agda}, `StableResizing↔isEquivLiftΩ♯`{.Agda}), with null resizing between them (`NullResizing`{.Agda}, `PropResizing→NullResizing`{.Agda}, `lowerNull`{.Agda}, `NullResizing→StableResizing`{.Agda}, `PropResizing→StableResizing`{.Agda}). Smallness at level `ℓ`{.Agda} is Ω-resizing and Ω♯-resizing (`ΩResizing`{.Agda}, `Ω♯Resizing`{.Agda}, `ΩResizing→Ω♯Resizing`{.Agda}), and Ω♯-resizing gives the small truth values small codes (`Encoding`{.Agda}). Excluded middle implies the principles of its row (`LEM→ΩResizing`{.Agda}, `WLEM→Ω♯Resizing`{.Agda}, `LEM→PropResizing`{.Agda}, `WLEM→StableResizing`{.Agda}). Read on objects, the invariance principles say which sets are sheaves one level up: null resizing is the sheaf lift (`SheafLift`{.Agda}, `NullResizing↔SheafLift`{.Agda}), two points that a small predicate separates in a sheaf one level up give stable resizing (`Separated`{.Agda}), and stable resizing is the sheaf condition one level up on the small truth values (`isSheafΩ♯→StableResizing`{.Agda}, `StableResizing↔isSheafΩ♯`{.Agda}). Thus the two things that the preceding chapter left are the first column of the grid and its middle column read on objects, and the book assumes one principle from each of the last two columns: the [description principle]{.term-ref #description-principle} and Ω♯-resizing.

This chapter and the two before it fit into one figure. In the figure, the first band is the chapter on double-negation sheaves: a test and the two notions it judges, null propositions and sheaves, which agree for propositions. The second band is the chapter on internal classical logic. It separates the reasoning that is free, at the level of the tests, through a small copy, or one level up in the stable reading, from the two things that are not free, and dashed lines carry these into the third band. There they become the first column and the middle column of the grid of this chapter. As in the grid, $\ell+1$ stands for `ℓ-suc ℓ`{.Agda}, an arrow is an implication, and the dashed frames mark the assumption of the book.
<!--zh-->
## 小结

本质上小由等价来衡量 (`isEssSmall`{.Agda}、`isPropIsEssSmall`{.Agda})。所有命题与稳定命题这两行真值，构成从布尔值经等级 `ℓ`{.Agda} 到等级 `ℓ-suc ℓ`{.Agda} 的链 (`liftHProp`{.Agda}、`liftΩ♯`{.Agda})，本章对它提出了三个问题。真值类型是否就是布尔值，这是外部排中律，已在上一章解决。抬一级的不变性，对所有命题是命题降级 (`PropResizing`{.Agda}、`PropResizing↔isEquivLiftHProp`{.Agda})，对稳定命题是稳定命题降级 (`StableResizing`{.Agda}、`StableResizing↔isEquivLiftΩ♯`{.Agda})，零化命题降级介于两者之间 (`NullResizing`{.Agda}、`PropResizing→NullResizing`{.Agda}、`lowerNull`{.Agda}、`NullResizing→StableResizing`{.Agda}、`PropResizing→StableResizing`{.Agda})。在本级是小的，就是 Ω 降级与 Ω♯ 降级 (`ΩResizing`{.Agda}、`Ω♯Resizing`{.Agda}、`ΩResizing→Ω♯Resizing`{.Agda})，Ω♯ 降级为小真值提供小编码 (`Encoding`{.Agda})。排中律蕴涵它那一行的原理 (`LEM→ΩResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda}、`LEM→PropResizing`{.Agda}、`WLEM→StableResizing`{.Agda})。在对象上读，不变性原理说的是哪些集合是高一级的[层]{.term-ref #sheaf}：零化命题降级就是层抬升 (`SheafLift`{.Agda}、`NullResizing↔SheafLift`{.Agda})，高一级的层中被小谓词分开的两个点给出稳定命题降级 (`Separated`{.Agda})，而稳定命题降级就是小真值上在高一级的[层]{.term-ref #sheaf}条件 (`isSheafΩ♯→StableResizing`{.Agda}、`StableResizing↔isSheafΩ♯`{.Agda})。因此，上一章留下的两件事，一件是格局的第一列，另一件是在对象上读出的中间一列；本书在后两列中各假设一条原理：[描述原理]{.term-ref #description-principle}与 Ω♯ 降级。

本章与前两章可以合成一张图。图中的第一带是双重否定层一章：一个检验，以及它所检验的两个概念，即零化命题与[层]{.term-ref #sheaf}，二者在命题上一致。第二带是内部经典逻辑一章。它把免费的推理，即在检验所在的等级上、借助小副本、或在高一级的稳定读法中的推理，与两件不免费的事分开，虚线把这两件事带到第三带。在那里，它们成为本章格局的第一列与中间一列。与格局图一样，$\ell+1$ 代表 `ℓ-suc ℓ`{.Agda}，箭头是蕴涵，虚线框标出本书的假设。
<!--ja-->
## まとめ

本質的な小ささは同値によって測られる (`isEssSmall`{.Agda}、`isPropIsEssSmall`{.Agda})。すべての命題と安定な命題という真理値の二つの行は、ブール値からレベル `ℓ`{.Agda} を経てレベル `ℓ-suc ℓ`{.Agda} に至る鎖をなし (`liftHProp`{.Agda}、`liftΩ♯`{.Agda})、本章はそれに三つの問いを立てた。真理値の型がブール値であるかどうかは外部の排中律であり、前章で決着した。一つ上のレベルでの不変性は、すべての命題については命題リサイズであり (`PropResizing`{.Agda}、`PropResizing↔isEquivLiftHProp`{.Agda})、安定な命題については安定命題リサイズであり (`StableResizing`{.Agda}、`StableResizing↔isEquivLiftΩ♯`{.Agda})、零化命題リサイズがその間にある (`NullResizing`{.Agda}、`PropResizing→NullResizing`{.Agda}、`lowerNull`{.Agda}、`NullResizing→StableResizing`{.Agda}、`PropResizing→StableResizing`{.Agda})。自分のレベルで小さいことは Ω リサイズと Ω♯ リサイズであり (`ΩResizing`{.Agda}、`Ω♯Resizing`{.Agda}、`ΩResizing→Ω♯Resizing`{.Agda})、Ω♯ リサイズは小さな真理値に小さな符号を与える (`Encoding`{.Agda})。排中律はその行の原理を含意する (`LEM→ΩResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda}、`LEM→PropResizing`{.Agda}、`WLEM→StableResizing`{.Agda})。対象の上で読むと、不変性の原理はどの集合が一つ上のレベルの層であるかを述べる。零化命題リサイズは層の持ち上げであり (`SheafLift`{.Agda}、`NullResizing↔SheafLift`{.Agda})、一つ上のレベルの層で小さな述語が分ける二点は安定命題リサイズを与え (`Separated`{.Agda})、安定命題リサイズは小さな真理値についての一つ上のレベルでの層条件である (`isSheafΩ♯→StableResizing`{.Agda}、`StableResizing↔isSheafΩ♯`{.Agda})。したがって、前章が残した二つのことは、表の第一の列と、対象の上で読んだ中央の列であり、本書は後ろの二つの列から一つずつ原理を仮定する。[記述原理]{.term-ref #description-principle}と Ω♯ リサイズである。

本章と前の二つの章は一枚の図にまとまる。図中の第一の帯は二重否定層の章であり、検査と、それが検査する二つの概念、すなわち零化命題と層を示す。二つは命題については一致する。第二の帯は内部古典論理の章である。検査のレベルで、小さな複製を通して、あるいは一つ上の安定な読み方で行う無償の推論を、無償でない二つのことから分け、破線がその二つを第三の帯へ運ぶ。そこでそれらは本章の表の第一の列と中央の列になる。表の図と同じく、$\ell+1$ は `ℓ-suc ℓ`{.Agda} を表し、矢印は含意であり、破線の枠は本書の仮定を示す。
<!--/-->

<figure class="book-diagram" id="fig-base-summary" aria-describedby="fig-base-summary-caption">
<div class="diagram-framed">
<div class="hlevel-link-right">
<div class="path-stage" style="aspect-ratio:760 / 875">
<svg viewBox="0 0 760 875" aria-hidden="true" focusable="false">
<path class="diagram-guide" d="M15 8 L745 8"/>
<rect class="diagram-space-shape" x="110" y="56" width="190" height="58"/>
<rect class="diagram-space-shape" x="345" y="56" width="190" height="58"/>
<rect class="diagram-space-shape" x="560" y="56" width="190" height="58"/>
<path class="diagram-guide" d="M300.0 85 L345.0 85"/>
<path class="diagram-guide" d="M15 140 L745 140"/>
<rect class="diagram-space-shape" x="110" y="186" width="190" height="58"/>
<rect class="diagram-space-shape" x="345" y="186" width="190" height="58"/>
<rect class="diagram-space-shape" x="560" y="186" width="190" height="58"/>
<rect class="diagram-space-shape" x="110" y="276" width="190" height="58"/>
<rect class="diagram-space-shape" x="560" y="276" width="190" height="58"/>
<path class="diagram-guide" d="M554 270 H756 V340 H554 V270"/>
<path class="diagram-guide" d="M15 360 L745 360"/>
<path class="diagram-guide" d="M205 336 L205 410"/>
<path class="diagram-guide" d="M655 342 Q655 395 440 410"/>
<rect class="diagram-space-shape" x="110" y="475" width="190" height="50"/>
<rect class="diagram-space-shape" x="110" y="730" width="190" height="50"/>
<rect class="diagram-space-shape" x="345" y="475" width="190" height="50"/>
<rect class="diagram-space-shape" x="345" y="560" width="190" height="50"/>
<rect class="diagram-space-shape" x="345" y="645" width="190" height="50"/>
<rect class="diagram-space-shape" x="345" y="730" width="190" height="50"/>
<rect class="diagram-space-shape" x="560" y="475" width="190" height="50"/>
<rect class="diagram-space-shape" x="560" y="730" width="190" height="50"/>
<path class="diagram-guide" d="M339 639 H541 V701 H339 V639"/>
<path class="diagram-guide" d="M554 724 H756 V786 H554 V724"/>
<path class="diagram-map-line" d="M440 527 L440 558"/>
<path class="diagram-map-tip" d="M444.2 551.0 L440 558 L435.8 551.0"/>
<path class="diagram-map-line" d="M440 612 L440 637"/>
<path class="diagram-map-tip" d="M444.2 630.0 L440 637 L435.8 630.0"/>
<path class="diagram-map-line" d="M440 703 L440 728"/>
<path class="diagram-map-tip" d="M444.2 721.0 L440 728 L435.8 721.0"/>
<path class="diagram-map-line" d="M205 527 L205 728"/>
<path class="diagram-map-tip" d="M209.2 721.0 L205 728 L200.8 721.0"/>
<path class="diagram-map-line" d="M655 527 L655 722"/>
<path class="diagram-map-tip" d="M659.2 715.0 L655 722 L650.8 715.0"/>
<path class="diagram-map-line" d="M302 500 L343 500"/>
<path class="diagram-map-tip" d="M336.0 495.8 L343 500 L336.0 504.2"/>
<path class="diagram-map-line" d="M302 755 L343 755"/>
<path class="diagram-map-tip" d="M336.0 750.8 L343 755 L336.0 759.2"/>
<path class="diagram-map-line" d="M205 473 Q440 415 655 473"/>
<path class="diagram-map-tip" d="M649.3 467.1 L655 473 L647.1 475.2"/>
<path class="diagram-map-line" d="M205 782 Q440 840 655 788"/>
<path class="diagram-map-tip" d="M647.2 785.6 L655 788 L649.2 793.7"/>
</svg>
<!--en-->
<span class="factorization-label" style="left:50%;top:3.2%">Chapter 1: double-negation sheaves</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:3.2%">第 1 章：双重否定层</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:3.2%">第 1 章：二重否定層</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:26.9737%;top:8.2286%">test</span>
<!--zh-->
<span class="factorization-label" style="left:26.9737%;top:8.2286%">检验</span>
<!--ja-->
<span class="factorization-label" style="left:26.9737%;top:8.2286%">検査</span>
<!--/-->
<span class="factorization-label" style="left:26.9737%;top:10.8571%">$\operatorname{isIrrefutable}\,P$</span>
<span class="factorization-label" style="left:57.8947%;top:8.5714%">$\operatorname{isNull}\,\ell_0\,Q$</span>
<span class="factorization-label" style="left:57.8947%;top:11.2%">$\scriptstyle \Omega_\sharp\,\ell,\ \ \|X\|_\sharp[\ell_0],\ \ \operatorname{rec}_\sharp$</span>
<span class="factorization-label" style="left:86.1842%;top:8.5714%">$\operatorname{isSheaf}\,\ell_0\,Y$</span>
<span class="factorization-label" style="left:86.1842%;top:11.2%">$\scriptstyle \operatorname{caseSheaf},\ \mathfrak{B}\,\ell_0\,\ell,\ \operatorname{extract}$</span>
<span class="factorization-label" style="left:72.0395%;top:9.7143%">$\Leftrightarrow$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:18.2857%">Chapter 2: internal classical logic</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:18.2857%">第 2 章：内部经典逻辑</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:18.2857%">第 2 章：内部古典論理</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:5.2632%;top:24.5714%">free</span>
<!--zh-->
<span class="factorization-label" style="left:5.2632%;top:24.5714%">免费</span>
<!--ja-->
<span class="factorization-label" style="left:5.2632%;top:24.5714%">無償</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:5.2632%;top:34.8571%">not free</span>
<!--zh-->
<span class="factorization-label" style="left:5.2632%;top:34.8571%">不免费</span>
<!--ja-->
<span class="factorization-label" style="left:5.2632%;top:34.8571%">無償でない</span>
<!--/-->
<span class="factorization-label" style="left:26.9737%;top:23.4286%">$\operatorname{excluded-middle}_0$</span>
<!--en-->
<span class="factorization-label" style="left:26.9737%;top:26.0571%">same level</span>
<!--zh-->
<span class="factorization-label" style="left:26.9737%;top:26.0571%">同层</span>
<!--ja-->
<span class="factorization-label" style="left:26.9737%;top:26.0571%">同じレベル</span>
<!--/-->
<span class="factorization-label" style="left:57.8947%;top:23.4286%">$\operatorname{byCases}^{\mathrm s}$</span>
<!--en-->
<span class="factorization-label" style="left:57.8947%;top:26.0571%">with a small copy</span>
<!--zh-->
<span class="factorization-label" style="left:57.8947%;top:26.0571%">借小副本</span>
<!--ja-->
<span class="factorization-label" style="left:57.8947%;top:26.0571%">小さな複製で</span>
<!--/-->
<span class="factorization-label" style="left:86.1842%;top:23.4286%">$\operatorname{classical}$</span>
<span class="factorization-label" style="left:86.1842%;top:26.0571%">$\scriptstyle \Omega_\sharp\,(\ell+1)$</span>
<span class="factorization-label" style="left:26.9737%;top:33.7143%">$\operatorname{LEM}\,\ell,\ \ \operatorname{WLEM}\,\ell$</span>
<!--en-->
<span class="factorization-label" style="left:26.9737%;top:36.3429%">cannot be proved</span>
<!--zh-->
<span class="factorization-label" style="left:26.9737%;top:36.3429%">无法证明</span>
<!--ja-->
<span class="factorization-label" style="left:26.9737%;top:36.3429%">証明できない</span>
<!--/-->
<span class="factorization-label" style="left:86.1842%;top:33.7143%">$\operatorname{Extraction}\,X$</span>
<span class="factorization-label" style="left:86.1842%;top:36.3429%">$\scriptstyle \Leftrightarrow\ \operatorname{isSheaf}\,(\ell+1)\,X$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:43.4286%">Chapter 3: resizing principles</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:43.4286%">第 3 章：降级原理</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:43.4286%">第 3 章：リサイズ原理</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:26.9737%;top:48.5714%">the Booleans?</span>
<!--zh-->
<span class="factorization-label" style="left:26.9737%;top:48.5714%">是否就是布尔值</span>
<!--ja-->
<span class="factorization-label" style="left:26.9737%;top:48.5714%">ブール値か</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:57.8947%;top:48.5714%">invariant one level up?</span>
<!--zh-->
<span class="factorization-label" style="left:57.8947%;top:48.5714%">抬一级是否不变</span>
<!--ja-->
<span class="factorization-label" style="left:57.8947%;top:48.5714%">一つ上で不変か</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:86.1842%;top:48.5714%">small at its level?</span>
<!--zh-->
<span class="factorization-label" style="left:86.1842%;top:48.5714%">本级是否小</span>
<!--ja-->
<span class="factorization-label" style="left:86.1842%;top:48.5714%">自分のレベルで小さいか</span>
<!--/-->
<span class="factorization-label" style="left:26.9737%;top:57.1429%">$\operatorname{LEM}\,\ell$</span>
<span class="factorization-label" style="left:26.9737%;top:86.2857%">$\operatorname{WLEM}\,\ell$</span>
<span class="factorization-label" style="left:57.8947%;top:57.1429%">$\operatorname{PropResizing}\,\ell$</span>
<span class="factorization-label" style="left:57.8947%;top:66.8571%">$\operatorname{NullResizing}\,\ell$</span>
<span class="factorization-label" style="left:57.8947%;top:76.5714%">$\operatorname{Description}\,\ell$</span>
<span class="factorization-label" style="left:57.8947%;top:86.2857%">$\operatorname{StableResizing}\,\ell$</span>
<span class="factorization-label" style="left:86.1842%;top:57.1429%">$\Omega\mathrm{Resizing}\,\ell$</span>
<span class="factorization-label" style="left:86.1842%;top:86.2857%">$\Omega_\sharp\mathrm{Resizing}\,\ell$</span>
<!--en-->
<span class="factorization-label" style="left:57.8947%;top:97.1429%">the assumption of the book (dashed): $\operatorname{Description}\,\ell$ and $\Omega_\sharp\mathrm{Resizing}\,\ell$</span>
<!--zh-->
<span class="factorization-label" style="left:57.8947%;top:97.1429%">本书的假设 (虚线框)：$\operatorname{Description}\,\ell$ 与 $\Omega_\sharp\mathrm{Resizing}\,\ell$</span>
<!--ja-->
<span class="factorization-label" style="left:57.8947%;top:97.1429%">本書の仮定 (破線の枠)：$\operatorname{Description}\,\ell$ と $\Omega_\sharp\mathrm{Resizing}\,\ell$</span>
<!--/-->
</div>
</div>
<div class="hlevel-link-down">
<div class="path-stage diagram-compact-stage" style="aspect-ratio:340 / 1204">
<svg viewBox="0 0 340 1204" aria-hidden="true" focusable="false">
<path class="diagram-guide" d="M10 6 L330 6"/>
<rect class="diagram-space-shape" x="25" y="50" width="290" height="48"/>
<rect class="diagram-space-shape" x="13" y="112" width="150" height="48"/>
<rect class="diagram-space-shape" x="177" y="112" width="150" height="48"/>
<path class="diagram-guide" d="M10 180 L330 180"/>
<rect class="diagram-space-shape" x="25" y="240" width="290" height="48"/>
<rect class="diagram-space-shape" x="25" y="302" width="290" height="48"/>
<rect class="diagram-space-shape" x="25" y="364" width="290" height="48"/>
<rect class="diagram-space-shape" x="25" y="442" width="290" height="48"/>
<rect class="diagram-space-shape" x="25" y="508" width="290" height="48"/>
<path class="diagram-guide" d="M20 503 H320 V561 H20 V503"/>
<path class="diagram-guide" d="M10 576 L330 576"/>
<rect class="diagram-space-shape" x="25" y="638" width="290" height="36"/>
<path class="diagram-map-line" d="M170 676 L170 698"/>
<path class="diagram-map-tip" d="M173.0 693.0 L170 698 L167.0 693.0"/>
<rect class="diagram-space-shape" x="25" y="700" width="290" height="36"/>
<rect class="diagram-space-shape" x="25" y="784" width="290" height="36"/>
<path class="diagram-map-line" d="M170 822 L170 844"/>
<path class="diagram-map-tip" d="M173.0 839.0 L170 844 L167.0 839.0"/>
<rect class="diagram-space-shape" x="25" y="846" width="290" height="36"/>
<path class="diagram-map-line" d="M170 884 L170 901"/>
<path class="diagram-map-tip" d="M173.0 896.0 L170 901 L167.0 896.0"/>
<rect class="diagram-space-shape" x="25" y="908" width="290" height="36"/>
<path class="diagram-guide" d="M20 903 H320 V949 H20 V903"/>
<path class="diagram-map-line" d="M170 951 L170 968"/>
<path class="diagram-map-tip" d="M173.0 963.0 L170 968 L167.0 963.0"/>
<rect class="diagram-space-shape" x="25" y="970" width="290" height="36"/>
<rect class="diagram-space-shape" x="25" y="1054" width="290" height="36"/>
<path class="diagram-map-line" d="M170 1092 L170 1109"/>
<path class="diagram-map-tip" d="M173.0 1104.0 L170 1109 L167.0 1104.0"/>
<rect class="diagram-space-shape" x="25" y="1116" width="290" height="36"/>
<path class="diagram-guide" d="M20 1111 H320 V1157 H20 V1111"/>
</svg>
<!--en-->
<span class="factorization-label" style="left:50%;top:1.9934%">Chapter 1: double-negation sheaves</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:1.9934%">第 1 章：双重否定层</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:1.9934%">第 1 章：二重否定層</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:50%;top:5.2741%">test</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:5.2741%">检验</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:5.2741%">検査</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:6.8106%">$\operatorname{isIrrefutable}\,P$</span>
<span class="factorization-label" style="left:25.8824%;top:10.6312%">$\operatorname{isNull}\,\ell_0\,Q$</span>
<span class="factorization-label" style="left:25.8824%;top:12.1678%">$\scriptstyle \Omega_\sharp\,\ell,\ \|X\|_\sharp[\ell_0],\ \operatorname{rec}_\sharp$</span>
<span class="factorization-label" style="left:74.1176%;top:10.6312%">$\operatorname{isSheaf}\,\ell_0\,Y$</span>
<span class="factorization-label" style="left:74.1176%;top:12.1678%">$\scriptstyle \operatorname{caseSheaf},\ \mathfrak{B},\ \operatorname{extract}$</span>
<span class="factorization-label" style="left:50%;top:11.2957%">$\scriptstyle\Leftrightarrow$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:16.4452%">Chapter 2: internal classical logic</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:16.4452%">第 2 章：内部经典逻辑</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:16.4452%">第 2 章：内部古典論理</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:50%;top:18.6047%">free</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:18.6047%">免费</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:18.6047%">無償</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:21.2625%">$\operatorname{excluded-middle}_0$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:22.799%">same level</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:22.799%">同层</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:22.799%">同じレベル</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:26.412%">$\operatorname{byCases}^{\mathrm s}$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:27.9485%">with a small copy</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:27.9485%">借小副本</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:27.9485%">小さな複製で</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:31.5615%">$\operatorname{classical}$</span>
<span class="factorization-label" style="left:50%;top:33.098%">$\scriptstyle \Omega_\sharp\,(\ell+1)$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:35.3821%">not free</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:35.3821%">不免费</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:35.3821%">無償でない</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:38.0399%">$\operatorname{LEM}\,\ell,\ \operatorname{WLEM}\,\ell$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:39.5764%">cannot be proved</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:39.5764%">无法证明</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:39.5764%">証明できない</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:43.5216%">$\operatorname{Extraction}\,X$</span>
<span class="factorization-label" style="left:50%;top:45.0581%">$\scriptstyle \Leftrightarrow\ \operatorname{isSheaf}\,(\ell+1)\,X$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:49.3355%">Chapter 3: resizing principles</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:49.3355%">第 3 章：降级原理</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:49.3355%">第 3 章：リサイズ原理</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:50%;top:51.495%">the Booleans?</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:51.495%">是否就是布尔值</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:51.495%">ブール値か</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:54.485%">$\operatorname{LEM}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:59.6346%">$\operatorname{WLEM}\,\ell$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:63.6213%">invariant one level up?</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:63.6213%">抬一级是否不变</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:63.6213%">一つ上で不変か</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:66.6113%">$\operatorname{PropResizing}\,\ell\ \ \Leftarrow\ \operatorname{LEM}\,(\ell+1)$</span>
<span class="factorization-label" style="left:50%;top:71.7608%">$\operatorname{NullResizing}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:76.9103%">$\operatorname{Description}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:82.0598%">$\operatorname{StableResizing}\,\ell\ \ \Leftarrow\ \operatorname{WLEM}\,(\ell+1)$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:86.0465%">small at its level?</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:86.0465%">本级是否小</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:86.0465%">自分のレベルで小さいか</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:89.0365%">$\Omega\mathrm{Resizing}\,\ell\ \ \Leftarrow\ \operatorname{LEM}\,\ell$</span>
<span class="factorization-label" style="left:50%;top:94.186%">$\Omega_\sharp\mathrm{Resizing}\,\ell\ \ \Leftarrow\ \operatorname{WLEM}\,\ell$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:98.505%">dashed frame: assumed by the book</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:98.505%">虚线框：本书的假设</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:98.505%">破線の枠：本書の仮定</span>
<!--/-->
</div>
</div>
</div>
<figcaption id="fig-base-summary-caption">
<!--en-->
Three chapters in one figure: the sheaves, the reasoning that is free in them, and the principles needed for the rest; the book assumes the two principles in dashed frames
<!--zh-->
三章合一：层，层中免费的推理，以及其余部分所需的原理；本书假设虚线框中的两条原理
<!--ja-->
三つの章をまとめると、層、層の中で無償の推論、残りに必要な原理。本書は破線の枠の二つの原理を仮定する
<!--/-->
</figcaption>
</figure>
