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
Such a lower representative is a small copy in the sense of the preceding chapter, which decided propositions one level up through their small copies with no assumption. That chapter also left two things that are not free: external excluded middle, and extraction one level up. Both become questions about a type of truth values. We ask three of them, once for all propositions and once for the stable ones:

- Is it the two-element type?
- Is it invariant one level up, that is, is the lift from level `ℓ`{.Agda} to level `ℓ-suc ℓ`{.Agda} an equivalence?
- Is it small, that is, equivalent to a type at its own level?

The preceding chapter answered the first question with `bit`{.Agda} and `bit♯`{.Agda}: it is external excluded middle. This chapter states the principles that answer yes to the other two. For invariance they are [propositional resizing]{.term-ref #propositional-resizing} and [stable resizing]{.term-ref #stable-resizing}, with [null resizing]{.term-ref #null-resizing} between them; for smallness they are [Ω-resizing]{.term-ref #omega-resizing} and [Ω♯-resizing]{.term-ref #omega-not-not-resizing}. We then show that excluded middle implies each of them, and read the invariance principles as conditions on objects: they say which h-sets are sheaves one level up, and for an h-set with stable identity this is exactly extraction one level up. The principles fill a grid, in which the book assumes one principle of each kind: the [description principle]{.term-ref #description-principle}, that the [cumulative hierarchy]{.term-ref #cumulative-hierarchy} is a sheaf one level up, and [Ω♯-resizing]{.term-ref #omega-not-not-resizing}.
<!--zh-->
这样的低等级代表，就是上一章意义下的小副本：借助它，高一级的命题无需假设就能判定。上一章还留下两件不免费的事：外部排中律，以及高一级的提取。两者都化为关于真值类型的问题。我们先对所有命题、再对稳定命题，各问三个问题：

- 它是否就是二元类型？
- 抬一级之后它是否不变，即从等级 `ℓ`{.Agda} 到等级 `ℓ-suc ℓ`{.Agda} 的抬升是否是等价？
- 它是否是小的，即是否等价于它自身等级上的一个类型？

上一章借 `bit`{.Agda} 与 `bit♯`{.Agda} 回答了第一个问题：它就是外部排中律。本章陈述对另外两个问题回答「是」的原理。关于不变性的是[命题降级]{.term-ref #propositional-resizing}与[稳定命题降级]{.term-ref #stable-resizing}，两者之间还有[零化命题降级]{.term-ref #null-resizing}；关于小性的是 [Ω 降级]{.term-ref #omega-resizing}与 [Ω♯ 降级]{.term-ref #omega-not-not-resizing}。接着证明排中律蕴涵其中每一条，再把不变性原理读作关于对象的条件：它们说明哪些 h-集合是高一级的层，而对有稳定相等的 h-集合，这恰好就是高一级的提取。这些原理排成一个格局，本书在其中每类各假设一条：[描述原理]{.term-ref #description-principle}，即[累积层级]{.term-ref #cumulative-hierarchy}是高一级的层，以及 [Ω♯ 降级]{.term-ref #omega-not-not-resizing}。
<!--ja-->
このような下位の代表は、前章の意味での小さな複製であり、それを通せば一つ上のレベルの命題を仮定なしに判定できる。前章はまた、無償でない二つのこと、すなわち外部の排中律と一つ上のレベルでの抽出を残した。どちらも真理値の型についての問いになる。すべての命題をとる場合と安定な命題だけをとる場合のそれぞれに、三つの問いを立てる。

- それは二元型か。
- 一つ上のレベルで不変か。すなわち、レベル `ℓ`{.Agda} からレベル `ℓ-suc ℓ`{.Agda} への持ち上げは同値か。
- それは小さいか。すなわち、自分のレベルの型と同値か。

前章は第一の問いに `bit`{.Agda} と `bit♯`{.Agda} によって答えた。それは外部の排中律である。本章は、残る二つの問いに「はい」と答える原理を述べる。不変性については[命題リサイズ]{.term-ref #propositional-resizing}と[安定命題リサイズ]{.term-ref #stable-resizing}があり、その間に[零化命題リサイズ]{.term-ref #null-resizing}がある。小ささについては [Ω リサイズ]{.term-ref #omega-resizing}と [Ω♯ リサイズ]{.term-ref #omega-not-not-resizing}がある。続いて、排中律がそのそれぞれを含意することを示し、不変性の原理を対象についての条件として読む。それらはどの h-集合が一つ上のレベルの層であるかを述べ、安定な相等をもつ h-集合については、これはちょうど一つ上のレベルでの抽出である。これらの原理は一つの表を埋め、本書はその中から各種類一つずつの原理を仮定する。[累積階層]{.term-ref #cumulative-hierarchy}が一つ上のレベルの層であるという[記述原理]{.term-ref #description-principle}と、[Ω♯ リサイズ]{.term-ref #omega-not-not-resizing}である。
<!--/-->

<!--en-->
## Essentially small types

A small copy (`hasSize`{.Agda}) measures the size of one proposition. The universes of propositions studied below are types one level above their members, and we ask whether such a type, as a whole, has a copy at the level of its members.

**Definition** (`isEssSmall`{.Agda}) For a type `A : Type (ℓ-suc ℓ)`{.Agda}, the type `isEssSmall A`{.Agda} pairs a type `X : Type ℓ`{.Agda} with an equivalence `X ≃ A`{.Agda}. When it has an element, `A`{.Agda} is called [essentially small]{.term-intro #essentially-small}.
<!--zh-->
## 本质上小的类型

小副本 (`hasSize`{.Agda}) 度量单个命题的尺寸。下面研究的命题宇宙都是比其成员高一级的类型；我们要问，这样的类型作为整体，能否在其成员的等级上有副本。

**定义** (`isEssSmall`{.Agda}) 给定类型 `A : Type (ℓ-suc ℓ)`{.Agda}，类型 `isEssSmall A`{.Agda} 由类型 `X : Type ℓ`{.Agda} 与等价 `X ≃ A`{.Agda} 配对而成。它有元素时，称 `A`{.Agda} 是[本质上小的]{.term-intro #essentially-small}。
<!--ja-->
## 本質的に小さな型

小さな複製 (`hasSize`{.Agda}) は一つの命題の大きさを測る。以下で調べる命題の宇宙は、どれもその成員より一つ上のレベルの型である。そのような型が全体として、成員のレベルに複製をもつかどうかを問う。

**定義** (`isEssSmall`{.Agda}) 型 `A : Type (ℓ-suc ℓ)`{.Agda} に対し、型 `isEssSmall A`{.Agda} は型 `X : Type ℓ`{.Agda} と同値 `X ≃ A`{.Agda} の対からなる。これが元をもつとき、`A`{.Agda} を[本質的に小さな]{.term-intro #essentially-small}型と呼ぶ。
<!--/-->

```agda
isEssSmall : ∀ {ℓ} → Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
isEssSmall {ℓ} A = Σ[ X ∶ Type ℓ ] (X ≃ A)
```

<!--en-->
The pair records a chosen copy. Can two choices differ?

**Lemma** (`isPropIsEssSmall`{.Agda}) Being essentially small is a proposition: any two small copies of `A`{.Agda}, together with their equivalences, are equal.
<!--zh-->
这个对记录了选定的副本。两种选择会不同吗？

**引理** (`isPropIsEssSmall`{.Agda}) 本质上是小的这一性质是命题：`A`{.Agda} 的任意两个小副本连同各自的等价都相等。
<!--ja-->
この対は選んだ複製を記録している。二つの選び方は異なりうるだろうか。

**補題** (`isPropIsEssSmall`{.Agda}) 本質的に小さいことは命題である。`A`{.Agda} の任意の二つの小さな複製は、それぞれの同値も含めて等しい。
<!--/-->

```agda
open import Cubical.Foundations.Univalence using ( ua; ua→ )
open import Cubical.Foundations.Equiv using ( compEquiv; invEquiv; secEq; equivPathP )
open import Cubical.Data.Sigma using ( ΣPathP )

isPropIsEssSmall : ∀ {ℓ} (A : Type (ℓ-suc ℓ)) → isProp (isEssSmall A)
```

<!--en-->
**Proof** Let two small copies `(X , e)`{.Agda} and `(X' , e')`{.Agda} be given. They are equivalent through `A`{.Agda}, by the composite `compEquiv e (invEquiv e')`{.Agda}, and univalence turns this equivalence into a path `ua (compEquiv e (invEquiv e'))`{.Agda} from `X`{.Agda} to `X'`{.Agda}. This identifies the first components. Along this path, the two equivalences agree as soon as their maps do (`equivPathP`{.Agda}), and `ua→`{.Agda} reduces this to a pointwise equation. For each `s : X`{.Agda}, the goal becomes that `equivFun e s`{.Agda} equals `equivFun e' (invEq e' (equivFun e s))`{.Agda}, which is the section law `secEq e'`{.Agda} read backwards.
<!--zh-->
**证明** 给定两个小副本 `(X , e)`{.Agda} 与 `(X' , e')`{.Agda}。它们经由 `A`{.Agda} 的复合 `compEquiv e (invEquiv e')`{.Agda} 等价，泛等性把这个等价变成从 `X`{.Agda} 到 `X'`{.Agda} 的路径 `ua (compEquiv e (invEquiv e'))`{.Agda}，从而等同第一分量。沿这条路径，两个等价只要映射一致就一致 (`equivPathP`{.Agda})，`ua→`{.Agda} 再把这一点化为逐点的等式。对每个 `s : X`{.Agda}，目标化为 `equivFun e s`{.Agda} 等于 `equivFun e' (invEq e' (equivFun e s))`{.Agda}，这正是反过来读的截面律 `secEq e'`{.Agda}。
<!--ja-->
**証明** 二つの小さな複製 `(X , e)`{.Agda} と `(X' , e')`{.Agda} が与えられたとする。それらは `A`{.Agda} を通して合成 `compEquiv e (invEquiv e')`{.Agda} により同値であり、[一価性]{.term-ref #univalence}がこの同値を `X`{.Agda} から `X'`{.Agda} へのパス `ua (compEquiv e (invEquiv e'))`{.Agda} に変える。これで第一成分が同一視される。このパスに沿って、二つの同値は写像が一致すれば一致し (`equivPathP`{.Agda})、`ua→`{.Agda} がこれを各点の等式に帰着させる。各 `s : X`{.Agda} について、ゴールは `equivFun e s`{.Agda} が `equivFun e' (invEq e' (equivFun e s))`{.Agda} に等しいことになる。これは切断則 `secEq e'`{.Agda} を逆向きに読んだものである。
<!--/-->

```agda
isPropIsEssSmall A (X , e) (X' , e') =
  ΣPathP (ua (compEquiv e (invEquiv e')) , equivPathP (ua→ λ s → sym (secEq e' (equivFun e s))))
```

<!--en-->
## The chain of truth values

The three questions concern two rows of truth values, all propositions and the stable ones. In each row the Booleans map to the truth values at level `ℓ`{.Agda}, by `bit`{.Agda} and `bit♯`{.Agda} of the preceding chapter, and these lift to the truth values at level `ℓ-suc ℓ`{.Agda}. In the second row the target is `Ω♯ (ℓ-suc ℓ)`{.Agda}, the truth values of the stable reading: tested at their own level, the null propositions are exactly the stable ones (`null→stable`{.Agda} and its converse).

**Construction** (`liftHProp`{.Agda} `liftΩ♯`{.Agda}) For a level `ℓ`{.Agda}, the two lifts copy a truth value at level `ℓ`{.Agda} to level `ℓ-suc ℓ`{.Agda} by `Lift`{.Agda}.

- `liftHProp`{.Agda} lifts a proposition, with the propositionhood certificate `isOfHLevelLift 1 ⟨ Q ⟩isProp`{.Agda}.
- `liftΩ♯`{.Agda} lifts a small truth value `Q`{.Agda} in the same way, and the lift is null at its own level. Let an irrefutable `P`{.Agda} and a map `f`{.Agda} from `⟨ P ⟩`{.Agda} into the lift be given. Then `Q`{.Agda} is irrefutable, since a refutation of `Q`{.Agda}, composed with `f`{.Agda} and `lower`{.Agda}, refutes `P`{.Agda}. The nullness of `Q`{.Agda}, applied to `Q`{.Agda} itself and the identity map, then proves `Q`{.Agda}.
<!--zh-->
## 真值的链

这三个问题涉及两行真值：所有命题与稳定命题。在每一行中，布尔值经上一章的 `bit`{.Agda} 与 `bit♯`{.Agda} 映到等级 `ℓ`{.Agda} 上的真值，这些真值再抬升到等级 `ℓ-suc ℓ`{.Agda} 上的真值。第二行的终点是 `Ω♯ (ℓ-suc ℓ)`{.Agda}，即稳定读法的真值：在自身等级上接受检验时，零化命题恰好就是稳定命题 (`null→stable`{.Agda} 及其逆)。

**构造** (`liftHProp`{.Agda} `liftΩ♯`{.Agda}) 给定等级 `ℓ`{.Agda}，两个抬升都用 `Lift`{.Agda} 把等级 `ℓ`{.Agda} 上的真值复制到等级 `ℓ-suc ℓ`{.Agda}。

- `liftHProp`{.Agda} 抬升命题，命题性证书是 `isOfHLevelLift 1 ⟨ Q ⟩isProp`{.Agda}。
- `liftΩ♯`{.Agda} 以同样的方式抬升小真值 `Q`{.Agda}，抬升后在自身等级上是零化的。给定不可反驳的 `P`{.Agda}，以及从 `⟨ P ⟩`{.Agda} 到抬升的映射 `f`{.Agda}。这时 `Q`{.Agda} 不可反驳，因为 `Q`{.Agda} 的反驳与 `f`{.Agda} 及 `lower`{.Agda} 复合后就反驳了 `P`{.Agda}。于是把 `Q`{.Agda} 的零化性作用于 `Q`{.Agda} 本身与恒等映射，便证明了 `Q`{.Agda}。
<!--ja-->
## 真理値の鎖

三つの問いは、すべての命題と安定な命題という真理値の二つの行にかかわる。各行で、ブール値は前章の `bit`{.Agda} と `bit♯`{.Agda} によってレベル `ℓ`{.Agda} の真理値へ写り、それらはレベル `ℓ-suc ℓ`{.Agda} の真理値へ持ち上がる。第二の行の行き先は、安定な読み方の真理値 `Ω♯ (ℓ-suc ℓ)`{.Agda} である。自分のレベルで検査すると、零化命題はちょうど安定な命題である (`null→stable`{.Agda} とその逆)。

**構成** (`liftHProp`{.Agda} `liftΩ♯`{.Agda}) レベル `ℓ`{.Agda} に対し、二つの持ち上げはどちらも `Lift`{.Agda} によってレベル `ℓ`{.Agda} の真理値をレベル `ℓ-suc ℓ`{.Agda} へ複製する。

- `liftHProp`{.Agda} は命題を持ち上げる。命題性の証明書は `isOfHLevelLift 1 ⟨ Q ⟩isProp`{.Agda} である。
- `liftΩ♯`{.Agda} は小さな真理値 `Q`{.Agda} を同じように持ち上げ、その持ち上げは自分のレベルで零化命題である。反論不能な `P`{.Agda} と、`⟨ P ⟩`{.Agda} から持ち上げへの写像 `f`{.Agda} が与えられたとする。このとき `Q`{.Agda} は反論不能である。`Q`{.Agda} の反駁を `f`{.Agda} と `lower`{.Agda} に合成すると `P`{.Agda} の反駁になるからである。そこで `Q`{.Agda} の零化性を `Q`{.Agda} 自身と恒等写像に適用すれば、`Q`{.Agda} が証明される。
<!--/-->

```agda
liftHProp : ∀ {ℓ} → hProp ℓ → hProp (ℓ-suc ℓ)
liftHProp {ℓ} Q = Lift {ℓ} {ℓ-suc ℓ} ⟨ Q ⟩ , isOfHLevelLift 1 ⟨ Q ⟩isProp

liftΩ♯ : ∀ {ℓ} → Ω♯ ℓ → Ω♯ (ℓ-suc ℓ)
liftΩ♯ {ℓ} (Q , n) = (Lift {ℓ} {ℓ-suc ℓ} ⟨ Q ⟩ , isOfHLevelLift 1 ⟨ Q ⟩isProp)
                   , λ P d f → lift (n Q (λ nq → d λ p → nq (lower (f p))) λ q → q)
```

<!--en-->
In each row the three questions become questions about the chain: whether the map from the Booleans is an equivalence (`LEM`{.Agda} and `WLEM`{.Agda} in the preceding chapter), whether the lift is an equivalence, and whether the middle type, `hProp ℓ`{.Agda} or `Ω♯ ℓ`{.Agda}, is equivalent to a type at level `ℓ`{.Agda}.

In the figure, the rows are all propositions and the stable ones, and the columns are the Booleans, level $\ell$ and level $\ell+1$, where $\ell+1$ stands for `ℓ-suc ℓ`{.Agda}. The horizontal arrows are `bit`{.Agda}, `bit♯`{.Agda}, `liftHProp`{.Agda} and `liftΩ♯`{.Agda}; below each arrow is the principle that holds exactly when it is an equivalence. The vertical arrows forget the proof of nullness, and each middle type carries the principle stating that it is essentially small. The first column was settled in the preceding chapter; the rest of this chapter proves the other labels.
<!--zh-->
在每一行中，三个问题都成为关于这条链的问题：来自布尔值的映射是否为等价 (上一章的 `LEM`{.Agda} 与 `WLEM`{.Agda})，抬升是否为等价，以及中间的类型 `hProp ℓ`{.Agda} 或 `Ω♯ ℓ`{.Agda} 是否等价于等级 `ℓ`{.Agda} 上的一个类型。

图中的两行是所有命题与稳定命题，三列是布尔值、等级 $\ell$ 与等级 $\ell+1$，其中 $\ell+1$ 代表 `ℓ-suc ℓ`{.Agda}。横向箭头是 `bit`{.Agda}、`bit♯`{.Agda}、`liftHProp`{.Agda} 与 `liftΩ♯`{.Agda}；每个箭头下方写着恰好在它是等价时成立的原理。纵向箭头忘掉零化性的证明，中间的每个类型旁写着断言它本质上小的原理。第一列已在上一章解决；本章其余部分证明其他标注。
<!--ja-->
各行で、三つの問いは鎖についての問いになる。ブール値からの写像が同値であるか (前章の `LEM`{.Agda} と `WLEM`{.Agda})、持ち上げが同値であるか、そして中央の型 `hProp ℓ`{.Agda} あるいは `Ω♯ ℓ`{.Agda} がレベル `ℓ`{.Agda} の型と同値であるかである。

図中の二つの行はすべての命題と安定な命題であり、三つの列はブール値、レベル $\ell$、レベル $\ell+1$ である。$\ell+1$ は `ℓ-suc ℓ`{.Agda} を表す。横の矢印は `bit`{.Agda}、`bit♯`{.Agda}、`liftHProp`{.Agda}、`liftΩ♯`{.Agda} であり、各矢印の下には、それが同値であるときにちょうど成り立つ原理を書く。縦の矢印は零化性の証明を忘れ、中央の各型には、それが本質的に小さいことを述べる原理を添える。第一の列は前章で決着しており、本章の残りが他の書き込みを証明する。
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

When is the lift `liftHProp`{.Agda} of all propositions an equivalence? Its inverse would send each proposition one level up to a proposition at level `ℓ`{.Agda} with the same content, so every proposition one level up needs a small copy.

**Definition** (`PropResizing`{.Agda}) For a level `ℓ`{.Agda}, `PropResizing ℓ`{.Agda} gives every proposition `A : hProp (ℓ-suc ℓ)`{.Agda} a small copy `hasSize ℓ A`{.Agda}. This principle is called [propositional resizing]{.term-intro #propositional-resizing} at level `ℓ`{.Agda}.
<!--zh-->
## 抬一级的不变性

所有命题的抬升 `liftHProp`{.Agda} 何时是等价？它的逆必须把高一级的每个命题送到等级 `ℓ`{.Agda} 上内容相同的命题，所以高一级的每个命题都需要小副本。

**定义** (`PropResizing`{.Agda}) 给定等级 `ℓ`{.Agda}，`PropResizing ℓ`{.Agda} 为每个命题 `A : hProp (ℓ-suc ℓ)`{.Agda} 提供小副本 `hasSize ℓ A`{.Agda}。这条原理称为等级 `ℓ`{.Agda} 上的[命题降级]{.term-intro #propositional-resizing}。
<!--ja-->
## 一つ上のレベルでの不変性

すべての命題の持ち上げ `liftHProp`{.Agda} は、いつ同値になるだろうか。その逆は、一つ上のレベルの各命題を、内容が同じレベル `ℓ`{.Agda} の命題に送らなければならない。したがって、一つ上のレベルのすべての命題に小さな複製が必要である。

**定義** (`PropResizing`{.Agda}) レベル `ℓ`{.Agda} に対し、`PropResizing ℓ`{.Agda} はすべての命題 `A : hProp (ℓ-suc ℓ)`{.Agda} に小さな複製 `hasSize ℓ A`{.Agda} を与える。この原理をレベル `ℓ`{.Agda} の[命題リサイズ]{.term-intro #propositional-resizing}と呼ぶ。
<!--/-->

```agda
PropResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
PropResizing ℓ = (A : hProp (ℓ-suc ℓ)) → hasSize ℓ A
```

<!--en-->
**Lemma** (`PropResizing→isEquivLiftHProp`{.Agda}) Under propositional resizing, `liftHProp`{.Agda} is an equivalence.
<!--zh-->
**引理** (`PropResizing→isEquivLiftHProp`{.Agda}) 在命题降级之下，`liftHProp`{.Agda} 是等价。
<!--ja-->
**補題** (`PropResizing→isEquivLiftHProp`{.Agda}) 命題リサイズのもとで、`liftHProp`{.Agda} は同値である。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( isEquiv; secEq; invEquiv; propBiimpl→Equiv )

PropResizing→isEquivLiftHProp : ∀ {ℓ} → PropResizing ℓ → isEquiv (liftHProp {ℓ})
```

<!--en-->
**Proof** Let `pr`{.Agda} be given. The inverse sends a proposition `A`{.Agda} to its small copy `pr A .fst`{.Agda}, and `isoToEquiv`{.Agda} turns the two maps into an equivalence once the two round-trip laws `up-down`{.Agda} and `down-up`{.Agda} hold.
<!--zh-->
**证明** 给定 `pr`{.Agda}。逆映射把命题 `A`{.Agda} 送到它的小副本 `pr A .fst`{.Agda}；只要两条往返律 `up-down`{.Agda} 与 `down-up`{.Agda} 成立，`isoToEquiv`{.Agda} 就把这两个映射变成等价。
<!--ja-->
**証明** `pr`{.Agda} が与えられたとする。逆写像は命題 `A`{.Agda} をその小さな複製 `pr A .fst`{.Agda} に送る。二つの往復則 `up-down`{.Agda} と `down-up`{.Agda} が成り立てば、`isoToEquiv`{.Agda} がこの二つの写像を同値にする。
<!--/-->

```agda
PropResizing→isEquivLiftHProp {ℓ} pr = isoToEquiv (iso liftHProp (λ A → pr A .fst) up-down down-up) .snd
  where
```

<!--en-->
Each round-trip law is a path between propositions, so by `⇔toPath`{.Agda} it suffices to give maps in both directions. They come from the equivalence `pr A .snd`{.Agda} between `A`{.Agda} and its copy, together with `lift`{.Agda} and `lower`{.Agda}: `up-down`{.Agda} compares the lifted copy of `A`{.Agda} with `A`{.Agda}, and `down-up`{.Agda} compares the copy of a lifted `Q`{.Agda} with `Q`{.Agda}.
<!--zh-->
每条往返律都是命题之间的路径，所以由 `⇔toPath`{.Agda}，只需给出两个方向的映射。它们来自 `A`{.Agda} 与其副本之间的等价 `pr A .snd`{.Agda}，以及 `lift`{.Agda} 与 `lower`{.Agda}：`up-down`{.Agda} 比较 `A`{.Agda} 的副本抬升后与 `A`{.Agda}，`down-up`{.Agda} 比较抬升后的 `Q`{.Agda} 的副本与 `Q`{.Agda}。
<!--ja-->
各往復則は命題の間のパスなので、`⇔toPath`{.Agda} により両方向の写像を与えればよい。それらは `A`{.Agda} とその複製の間の同値 `pr A .snd`{.Agda} と、`lift`{.Agda}、`lower`{.Agda} から得られる。`up-down`{.Agda} は `A`{.Agda} の複製を持ち上げたものと `A`{.Agda} を比べ、`down-up`{.Agda} は持ち上げた `Q`{.Agda} の複製と `Q`{.Agda} を比べる。
<!--/-->

```agda
  up-down : (A : hProp (ℓ-suc ℓ)) → liftHProp (pr A .fst) ≡ A
  up-down A = ⇔toPath (λ q → invEq (pr A .snd) (lower q)) (λ a → lift (equivFun (pr A .snd) a))
  down-up : (Q : hProp ℓ) → pr (liftHProp Q) .fst ≡ Q
  down-up Q = ⇔toPath (λ q → lower (invEq (pr (liftHProp Q) .snd) q))
                      (λ q → equivFun (pr (liftHProp Q) .snd) (lift q))
```

<!--en-->
**Lemma** (`isEquivLiftHProp→PropResizing`{.Agda}) Conversely, if `liftHProp`{.Agda} is an equivalence, propositional resizing holds.
<!--zh-->
**引理** (`isEquivLiftHProp→PropResizing`{.Agda}) 反过来，若 `liftHProp`{.Agda} 是等价，则命题降级成立。
<!--ja-->
**補題** (`isEquivLiftHProp→PropResizing`{.Agda}) 逆に、`liftHProp`{.Agda} が同値であれば命題リサイズが成り立つ。
<!--/-->

```agda
isEquivLiftHProp→PropResizing : ∀ {ℓ} → isEquiv (liftHProp {ℓ}) → PropResizing ℓ
```

<!--en-->
**Proof** Let `h`{.Agda} say that `liftHProp`{.Agda} is an equivalence, and fix a proposition `A`{.Agda} at level `ℓ-suc ℓ`{.Agda}. Its preimage `Q`{.Agda} at level `ℓ`{.Agda} is the copy, and a path `p`{.Agda} leads from the lift of `Q`{.Agda} to `A`{.Agda}. Both are propositions, so `propBiimpl→Equiv`{.Agda} needs only maps in both directions. A proof of `A`{.Agda} is transported back along `p`{.Agda} and lowered; a proof of `Q`{.Agda} is lifted and transported forward.
<!--zh-->
**证明** 设 `h`{.Agda} 说明 `liftHProp`{.Agda} 是等价，并固定等级 `ℓ-suc ℓ`{.Agda} 上的命题 `A`{.Agda}。它在等级 `ℓ`{.Agda} 上的原像 `Q`{.Agda} 就是副本，并有从 `Q`{.Agda} 的抬升到 `A`{.Agda} 的路径 `p`{.Agda}。两者都是命题，所以 `propBiimpl→Equiv`{.Agda} 只需两个方向的映射。`A`{.Agda} 的证明先沿 `p`{.Agda} 反向搬运，再降下来；`Q`{.Agda} 的证明先抬升，再沿 `p`{.Agda} 正向搬运。
<!--ja-->
**証明** `h`{.Agda} が `liftHProp`{.Agda} は同値であることを述べるとし、レベル `ℓ-suc ℓ`{.Agda} の命題 `A`{.Agda} を固定する。そのレベル `ℓ`{.Agda} の逆像 `Q`{.Agda} が複製であり、パス `p`{.Agda} が `Q`{.Agda} の持ち上げから `A`{.Agda} へ至る。どちらも命題なので、`propBiimpl→Equiv`{.Agda} には両方向の写像を与えればよい。`A`{.Agda} の証明は `p`{.Agda} に沿って逆向きに運んでから下ろし、`Q`{.Agda} の証明は持ち上げてから `p`{.Agda} に沿って順向きに運ぶ。
<!--/-->

```agda
isEquivLiftHProp→PropResizing {ℓ} h A = Q , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ Q ⟩isProp
    (λ a → lower (subst ⟨_⟩ (sym p) a)) (λ q → subst ⟨_⟩ p (lift q))
  where
```

<!--en-->
The preimage `Q`{.Agda} is given by the inverse `invEq`{.Agda}, and the path `p`{.Agda} by the section law `secEq`{.Agda}.
<!--zh-->
原像 `Q`{.Agda} 由逆映射 `invEq`{.Agda} 给出，路径 `p`{.Agda} 由截面律 `secEq`{.Agda} 给出。
<!--ja-->
逆像 `Q`{.Agda} は逆写像 `invEq`{.Agda} が与え、パス `p`{.Agda} は切断則 `secEq`{.Agda} が与える。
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
Set theory needs copies only of its truth values. These are the stable propositions `Ω♯ (ℓ-suc ℓ)`{.Agda} of the stable reading, and the propositions of their strong form, which constructions provide: the propositions at level `ℓ-suc ℓ`{.Agda} that are null for the irrefutable propositions at level `ℓ`{.Agda}. A weaker principle asks for copies of the strong form only.

**Definition** (`NullResizing`{.Agda}) For a level `ℓ`{.Agda}, `NullResizing ℓ`{.Agda} gives every proposition `A : hProp (ℓ-suc ℓ)`{.Agda} that is null for level `ℓ`{.Agda} a small copy at level `ℓ`{.Agda}. This principle is called [null resizing]{.term-intro #null-resizing} at level `ℓ`{.Agda}.
<!--zh-->
集合论只需要它的真值的副本。这些真值是稳定读法中的稳定命题 `Ω♯ (ℓ-suc ℓ)`{.Agda}，以及由构造给出的强形式中的命题，即等级 `ℓ-suc ℓ`{.Agda} 上相对于等级 `ℓ`{.Agda} 的不可反驳命题为零化的命题。一条较弱的原理只要求强形式中的命题有副本。

**定义** (`NullResizing`{.Agda}) 给定等级 `ℓ`{.Agda}，`NullResizing ℓ`{.Agda} 为每个相对于等级 `ℓ`{.Agda} 为零化的命题 `A : hProp (ℓ-suc ℓ)`{.Agda} 提供等级 `ℓ`{.Agda} 上的小副本。这条原理称为等级 `ℓ`{.Agda} 上的[零化命题降级]{.term-intro #null-resizing}。
<!--ja-->
集合論に必要なのは、その真理値の複製だけである。真理値は、安定な読み方の安定な命題 `Ω♯ (ℓ-suc ℓ)`{.Agda} と、構成が与える強い形の命題、すなわちレベル `ℓ-suc ℓ`{.Agda} の命題でレベル `ℓ`{.Agda} の反論不能な命題に関して零化命題であるものである。より弱い原理は、強い形の命題だけに複製を求める。

**定義** (`NullResizing`{.Agda}) レベル `ℓ`{.Agda} に対し、`NullResizing ℓ`{.Agda} は、レベル `ℓ`{.Agda} に関して零化命題であるすべての命題 `A : hProp (ℓ-suc ℓ)`{.Agda} に、レベル `ℓ`{.Agda} の小さな複製を与える。この原理をレベル `ℓ`{.Agda} の[零化命題リサイズ]{.term-intro #null-resizing}と呼ぶ。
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
Testing propositions at their own level leaves fewer of them: only the stable propositions `Ω♯ (ℓ-suc ℓ)`{.Agda} pass. The principle for them is null resizing with the irrefutable hypotheses moved up to the level of the propositions they test.

**Definition** (`StableResizing`{.Agda}) For a level `ℓ`{.Agda}, `StableResizing ℓ`{.Agda} gives every proposition `A : hProp (ℓ-suc ℓ)`{.Agda} that is null for level `ℓ-suc ℓ`{.Agda}, that is, every stable proposition one level up, a small copy at level `ℓ`{.Agda}. This principle is called [stable resizing]{.term-intro #stable-resizing} at level `ℓ`{.Agda}.
<!--zh-->
在自身等级上检验命题，通过的就少了：只剩稳定命题 `Ω♯ (ℓ-suc ℓ)`{.Agda}。关于它们的原理就是零化命题降级，只是把不可反驳的假设升到它们所检验的命题所在的等级。

**定义** (`StableResizing`{.Agda}) 给定等级 `ℓ`{.Agda}，`StableResizing ℓ`{.Agda} 为每个相对于等级 `ℓ-suc ℓ`{.Agda} 为零化的命题 `A : hProp (ℓ-suc ℓ)`{.Agda}，即高一级的每个稳定命题，提供等级 `ℓ`{.Agda} 上的小副本。这条原理称为等级 `ℓ`{.Agda} 上的[稳定命题降级]{.term-intro #stable-resizing}。
<!--ja-->
命題を自分のレベルで検査すると、通るものは少なくなる。安定な命題 `Ω♯ (ℓ-suc ℓ)`{.Agda} だけが残る。それについての原理は、反論不能な仮定を、それが検査する命題のレベルまで上げた零化命題リサイズである。

**定義** (`StableResizing`{.Agda}) レベル `ℓ`{.Agda} に対し、`StableResizing ℓ`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} に関して零化命題であるすべての命題 `A : hProp (ℓ-suc ℓ)`{.Agda}、すなわち一つ上のレベルのすべての安定な命題に、レベル `ℓ`{.Agda} の小さな複製を与える。この原理をレベル `ℓ`{.Agda} の[安定命題リサイズ]{.term-intro #stable-resizing}と呼ぶ。
<!--/-->

```agda
StableResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
StableResizing ℓ = (A : hProp (ℓ-suc ℓ)) → isNull (ℓ-suc ℓ) A → hasSize ℓ A
```

<!--en-->
A stable proposition one level up is also null for the tests at level `ℓ`{.Agda}, because an irrefutable proposition at level `ℓ`{.Agda} stays irrefutable when it is lifted.

**Lemma** (`lowerNull`{.Agda}) A proposition `A`{.Agda} that is null for level `ℓ-suc ℓ`{.Agda} is null for level `ℓ`{.Agda}.
<!--zh-->
高一级的稳定命题相对于等级 `ℓ`{.Agda} 上的检验也是零化的，因为等级 `ℓ`{.Agda} 上的不可反驳命题在抬升之后仍然不可反驳。

**引理** (`lowerNull`{.Agda}) 相对于等级 `ℓ-suc ℓ`{.Agda} 为零化的命题 `A`{.Agda}，相对于等级 `ℓ`{.Agda} 也是零化的。
<!--ja-->
一つ上のレベルの安定な命題は、レベル `ℓ`{.Agda} の検査に関しても零化命題である。レベル `ℓ`{.Agda} の反論不能な命題は、持ち上げても反論不能なままだからである。

**補題** (`lowerNull`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} に関して零化命題である命題 `A`{.Agda} は、レベル `ℓ`{.Agda} に関しても零化命題である。
<!--/-->

```agda
lowerNull : ∀ {ℓ ℓa} (A : hProp ℓa) → isNull (ℓ-suc ℓ) A → isNull ℓ A
```

<!--en-->
**Proof** Let an irrefutable `P : hProp ℓ`{.Agda}, with irrefutability `d`{.Agda}, and a map `f`{.Agda} from `⟨ P ⟩`{.Agda} into `A`{.Agda} be given. We test `A`{.Agda} with the lift of `P`{.Agda} to level `ℓ-suc ℓ`{.Agda}. The lift is irrefutable: a refutation `k`{.Agda} of it gives the refutation `λ p → k (lift p)`{.Agda} of `P`{.Agda}, which `d`{.Agda} excludes. Composing `f`{.Agda} with `lower`{.Agda} gives a map from the lift into `A`{.Agda}, so the nullness of `A`{.Agda} at level `ℓ-suc ℓ`{.Agda} proves `A`{.Agda}.
<!--zh-->
**证明** 给定不可反驳的 `P : hProp ℓ`{.Agda} 及其不可反驳性 `d`{.Agda}，以及从 `⟨ P ⟩`{.Agda} 到 `A`{.Agda} 的映射 `f`{.Agda}。我们用 `P`{.Agda} 抬升到等级 `ℓ-suc ℓ`{.Agda} 后的命题来检验 `A`{.Agda}。这个抬升不可反驳：它的反驳 `k`{.Agda} 给出 `P`{.Agda} 的反驳 `λ p → k (lift p)`{.Agda}，而 `d`{.Agda} 排除了这一点。`f`{.Agda} 与 `lower`{.Agda} 复合，得到从这个抬升到 `A`{.Agda} 的映射，于是 `A`{.Agda} 在等级 `ℓ-suc ℓ`{.Agda} 上的零化性证明了 `A`{.Agda}。
<!--ja-->
**証明** 反論不能な `P : hProp ℓ`{.Agda} とその反論不能性 `d`{.Agda}、そして `⟨ P ⟩`{.Agda} から `A`{.Agda} への写像 `f`{.Agda} が与えられたとする。`P`{.Agda} をレベル `ℓ-suc ℓ`{.Agda} へ持ち上げた命題で `A`{.Agda} を検査する。この持ち上げは反論不能である。その反駁 `k`{.Agda} は `P`{.Agda} の反駁 `λ p → k (lift p)`{.Agda} を与え、これは `d`{.Agda} が排除する。`f`{.Agda} を `lower`{.Agda} と合成すると持ち上げから `A`{.Agda} への写像が得られるので、`A`{.Agda} のレベル `ℓ-suc ℓ`{.Agda} での零化性が `A`{.Agda} を証明する。
<!--/-->

```agda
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

**Lemma** (`StableResizing→isEquivLiftΩ♯`{.Agda}) Under stable resizing, `liftΩ♯`{.Agda} is an equivalence.
<!--zh-->
稳定命题降级有与命题降级同样的刻画，只是现在经由抬升 `liftΩ♯`{.Agda}。

**引理** (`StableResizing→isEquivLiftΩ♯`{.Agda}) 在稳定命题降级之下，`liftΩ♯`{.Agda} 是等价。
<!--ja-->
安定命題リサイズにも命題リサイズと同じ特徴づけがある。今度は持ち上げ `liftΩ♯`{.Agda} を通す。

**補題** (`StableResizing→isEquivLiftΩ♯`{.Agda}) 安定命題リサイズのもとでは、`liftΩ♯`{.Agda} は同値である。
<!--/-->

```agda
StableResizing→isEquivLiftΩ♯ : ∀ {ℓ} → StableResizing ℓ → isEquiv (liftΩ♯ {ℓ})
```

<!--en-->
**Proof** Let `sr`{.Agda} be given. As for `liftHProp`{.Agda}, the inverse `down`{.Agda} sends a stable proposition `A`{.Agda} with nullness `nA`{.Agda} to its small copy `sr A nA .fst`{.Agda}, and `isoToEquiv`{.Agda} assembles the equivalence from the two round-trip laws. The copy must now also be a small truth value, null for level `ℓ`{.Agda}.
<!--zh-->
**证明** 给定 `sr`{.Agda}。与 `liftHProp`{.Agda} 的情形一样，逆映射 `down`{.Agda} 把带零化性 `nA`{.Agda} 的稳定命题 `A`{.Agda} 送到它的小副本 `sr A nA .fst`{.Agda}，`isoToEquiv`{.Agda} 再由两条往返律组装出等价。现在副本还必须是小真值，即相对于等级 `ℓ`{.Agda} 为零化。
<!--ja-->
**証明** `sr`{.Agda} が与えられたとする。`liftHProp`{.Agda} の場合と同じく、逆写像 `down`{.Agda} は零化性 `nA`{.Agda} をもつ安定な命題 `A`{.Agda} をその小さな複製 `sr A nA .fst`{.Agda} に送り、`isoToEquiv`{.Agda} が二つの往復則から同値を組み立てる。今度は複製が小さな真理値、すなわちレベル `ℓ`{.Agda} に関して零化命題でもなければならない。
<!--/-->

```agda
StableResizing→isEquivLiftΩ♯ {ℓ} sr = isoToEquiv (iso liftΩ♯ down up-down down-up) .snd
  where
```

<!--en-->
The nullness of the copy comes from that of `A`{.Agda}. Given a test `P`{.Agda} and a map `f`{.Agda} into the copy, the inverse of the equivalence `sr A nA .snd`{.Agda} turns `f`{.Agda} into a map into `A`{.Agda}; `lowerNull`{.Agda} lets the nullness of `A`{.Agda} answer the test at level `ℓ`{.Agda}, and the forward map carries the proof of `A`{.Agda} back to the copy.
<!--zh-->
副本的零化性来自 `A`{.Agda} 的零化性。给定检验 `P`{.Agda} 以及映到副本的映射 `f`{.Agda}，等价 `sr A nA .snd`{.Agda} 的逆把 `f`{.Agda} 变成映到 `A`{.Agda} 的映射；`lowerNull`{.Agda} 使 `A`{.Agda} 的零化性能回应等级 `ℓ`{.Agda} 上的检验，正向映射再把 `A`{.Agda} 的证明带回副本。
<!--ja-->
複製の零化性は `A`{.Agda} の零化性から得られる。検査 `P`{.Agda} と複製への写像 `f`{.Agda} が与えられると、同値 `sr A nA .snd`{.Agda} の逆が `f`{.Agda} を `A`{.Agda} への写像に変える。`lowerNull`{.Agda} によって `A`{.Agda} の零化性がレベル `ℓ`{.Agda} の検査に答え、順方向の写像が `A`{.Agda} の証明を複製へ戻す。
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
**Lemma** (`isEquivLiftΩ♯→StableResizing`{.Agda}) Conversely, if `liftΩ♯`{.Agda} is an equivalence, stable resizing holds.
<!--zh-->
**引理** (`isEquivLiftΩ♯→StableResizing`{.Agda}) 反过来，若 `liftΩ♯`{.Agda} 是等价，则稳定命题降级成立。
<!--ja-->
**補題** (`isEquivLiftΩ♯→StableResizing`{.Agda}) 逆に、`liftΩ♯`{.Agda} が同値であれば安定命題リサイズが成り立つ。
<!--/-->

```agda
isEquivLiftΩ♯→StableResizing : ∀ {ℓ} → isEquiv (liftΩ♯ {ℓ}) → StableResizing ℓ
```

<!--en-->
**Proof** The argument of `isEquivLiftHProp→PropResizing`{.Agda} applies. The preimage `T`{.Agda} of a stable proposition `A`{.Agda} with nullness `nA`{.Agda} is a small truth value, and its proposition `T .fst`{.Agda} is the copy of `A`{.Agda}. Proofs are transported along the path `p`{.Agda} from the lift of `T`{.Agda} to `(A , nA)`{.Agda}, now through the underlying types `⟨_⟩♯`{.Agda} of small truth values.
<!--zh-->
**证明** `isEquivLiftHProp→PropResizing`{.Agda} 的论证同样适用。带零化性 `nA`{.Agda} 的稳定命题 `A`{.Agda} 的原像 `T`{.Agda} 是小真值，它的命题 `T .fst`{.Agda} 就是 `A`{.Agda} 的副本。证明沿从 `T`{.Agda} 的抬升到 `(A , nA)`{.Agda} 的路径 `p`{.Agda} 搬运，现在经由小真值的底层类型 `⟨_⟩♯`{.Agda}。
<!--ja-->
**証明** `isEquivLiftHProp→PropResizing`{.Agda} の議論がそのまま使える。零化性 `nA`{.Agda} をもつ安定な命題 `A`{.Agda} の逆像 `T`{.Agda} は小さな真理値であり、その命題 `T .fst`{.Agda} が `A`{.Agda} の複製である。証明は `T`{.Agda} の持ち上げから `(A , nA)`{.Agda} へのパス `p`{.Agda} に沿って運ぶ。今度は小さな真理値の基礎型 `⟨_⟩♯`{.Agda} を通す。
<!--/-->

```agda
isEquivLiftΩ♯→StableResizing {ℓ} h A nA = T .fst , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ T .fst ⟩isProp
    (λ a → lower (subst ⟨_⟩♯ (sym p) a)) (λ t → subst ⟨_⟩♯ p (lift t))
  where
```

<!--en-->
As before, `T`{.Agda} is given by the inverse `invEq`{.Agda} and `p`{.Agda} by the section law `secEq`{.Agda}.
<!--zh-->
与前面一样，`T`{.Agda} 由逆映射 `invEq`{.Agda} 给出，`p`{.Agda} 由截面律 `secEq`{.Agda} 给出。
<!--ja-->
前と同じく、`T`{.Agda} は逆写像 `invEq`{.Agda} が与え、`p`{.Agda} は切断則 `secEq`{.Agda} が与える。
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
Null resizing lies between the two principles of this section, but no lift in the chain characterizes it. Its characterization is a sheaf condition on sets, in the section on sheaves one level up below.
<!--zh-->
零化命题降级介于本节的两条原理之间，但链上没有刻画它的抬升。它的刻画是关于集合的[层]{.term-ref #sheaf}条件，见下文关于高一级的层的一节。
<!--ja-->
零化命題リサイズは本節の二つの原理の間にあるが、鎖の上にそれを特徴づける持ち上げはない。その特徴づけは集合についての層条件であり、下の一つ上のレベルの層についての節で述べる。
<!--/-->

<!--en-->
## Small types of truth values

The third question asks for a size, not for copies: a type at level `ℓ`{.Agda} that presents all the truth values of a row at once.

**Definition** (`ΩResizing`{.Agda}) For a level `ℓ`{.Agda}, `ΩResizing ℓ`{.Agda} says that `hProp ℓ`{.Agda} is essentially small: some type at level `ℓ`{.Agda} is equivalent to it. Every proposition at level `ℓ`{.Agda} then has a code in that type, and every code decodes to such a proposition. This principle is called [Ω-resizing]{.term-intro #omega-resizing} at level `ℓ`{.Agda}.
<!--zh-->
## 小的真值类型

第三个问题要求的是尺寸，而不是副本：等级 `ℓ`{.Agda} 上的一个类型，一次呈现一行中的所有真值。

**定义** (`ΩResizing`{.Agda}) 给定等级 `ℓ`{.Agda}，`ΩResizing ℓ`{.Agda} 说 `hProp ℓ`{.Agda} 本质上是小的：等级 `ℓ`{.Agda} 上有一个类型与它等价。于是等级 `ℓ`{.Agda} 上的每个命题在这个类型中都有编码，每个编码也都解码为这样的命题。这条原理称为等级 `ℓ`{.Agda} 上的 [Ω 降级]{.term-intro #omega-resizing}。
<!--ja-->
## 小さな真理値の型

第三の問いが求めるのは複製ではなく大きさである。一つの行のすべての真理値を一度に提示する、レベル `ℓ`{.Agda} の型である。

**定義** (`ΩResizing`{.Agda}) レベル `ℓ`{.Agda} に対し、`ΩResizing ℓ`{.Agda} は `hProp ℓ`{.Agda} が本質的に小さいこと、すなわちレベル `ℓ`{.Agda} のある型がそれと同値であることを述べる。このときレベル `ℓ`{.Agda} の各命題はその型に符号をもち、各符号はそのような命題へ復号される。この原理をレベル `ℓ`{.Agda} の [Ω リサイズ]{.term-intro #omega-resizing}と呼ぶ。
<!--/-->

```agda
ΩResizing : (ℓ : Level) → Type (ℓ-suc ℓ)
ΩResizing ℓ = isEssSmall (hProp ℓ)
```

<!--en-->
**Definition** (`Ω♯Resizing`{.Agda}) For a level `ℓ`{.Agda}, `Ω♯Resizing ℓ`{.Agda} says that the small truth values `Ω♯ ℓ`{.Agda} form an essentially small type. This principle is called [Ω♯-resizing]{.term-intro #omega-not-not-resizing} at level `ℓ`{.Agda}.
<!--zh-->
**定义** (`Ω♯Resizing`{.Agda}) 给定等级 `ℓ`{.Agda}，`Ω♯Resizing ℓ`{.Agda} 说小真值 `Ω♯ ℓ`{.Agda} 构成本质上小的类型。这条原理称为等级 `ℓ`{.Agda} 上的 [Ω♯ 降级]{.term-intro #omega-not-not-resizing}。
<!--ja-->
**定義** (`Ω♯Resizing`{.Agda}) レベル `ℓ`{.Agda} に対し、`Ω♯Resizing ℓ`{.Agda} は小さな真理値 `Ω♯ ℓ`{.Agda} が本質的に小さな型をなすことを述べる。この原理をレベル `ℓ`{.Agda} の [Ω♯ リサイズ]{.term-intro #omega-not-not-resizing}と呼ぶ。
<!--/-->

```agda
Ω♯Resizing : (ℓ : Level) → Type (ℓ-suc ℓ)
Ω♯Resizing ℓ = isEssSmall (Ω♯ ℓ)
```

<!--en-->
The small truth values are the stable propositions at level `ℓ`{.Agda}, so Ω♯-resizing says that the stable propositions of a level form a small type; de Jong and Escardó call it Ω¬¬-resizing. The statement is itself null for level `ℓ`{.Agda}. Suppose that `Ω♯ ℓ`{.Agda} has a small copy under every proof of an irrefutable `P`{.Agda}. The dependent functions over the proofs of `P`{.Agda}, with values in these copies, then form a small copy outright, since `Ω♯ ℓ`{.Agda} is a sheaf. Assuming Ω♯-resizing under an irrefutable hypothesis is therefore as strong as assuming it.

Copies one level down and smallness ask for different data. In the figure, null resizing `nr`{.Agda} sends each null proposition $(P_i, n_i)$ of $\operatorname{hProp}_{\sharp}\,\ell\,(\ell+1)$, a proposition one level up with its proof of nullness, to a small proposition $Q_i$ and an equivalence $e_i$; Ω♯-resizing gives one type $\Omega$ at level $\ell$ and one equivalence $e$, under which each small truth value $T_i$ has a code $c_i$.
<!--zh-->
小真值就是等级 `ℓ`{.Agda} 上的稳定命题，所以 Ω♯ 降级说的是，一个等级上的稳定命题构成小类型；de Jong 与 Escardó 称之为 Ω¬¬ 降级。这个陈述本身相对于等级 `ℓ`{.Agda} 是零化的。设在不可反驳命题 `P`{.Agda} 的每个证明之下，`Ω♯ ℓ`{.Agda} 都有小副本。由于 `Ω♯ ℓ`{.Agda} 是[层]{.term-ref #sheaf}，以 `P`{.Agda} 的证明为定义域、取值于这些副本的依值函数便直接构成一个小副本。因此，在不可反驳的假设下假设 Ω♯ 降级，与直接假设它一样强。

低一级的副本与小，要求的是不同的数据。图中的零化命题降级 `nr`{.Agda} 把 $\operatorname{hProp}_{\sharp}\,\ell\,(\ell+1)$ 的每个零化命题 $(P_i, n_i)$ (高一级的命题连同它的零化性证明) 送到小命题 $Q_i$ 与等价 $e_i$；Ω♯ 降级则给出等级 $\ell$ 上的一个类型 $\Omega$ 与一个等价 $e$，在它之下每个小真值 $T_i$ 都有编码 $c_i$。
<!--ja-->
小さな真理値はレベル `ℓ`{.Agda} の安定な命題なので、Ω♯ リサイズは、一つのレベルの安定な命題が小さな型をなすことを述べる。de Jong と Escardó はこれを Ω¬¬ リサイズと呼ぶ。この主張はそれ自体がレベル `ℓ`{.Agda} に関して零化命題である。反論不能な `P`{.Agda} のどの証明のもとでも `Ω♯ ℓ`{.Agda} に小さな複製があるとする。`Ω♯ ℓ`{.Agda} は層なので、`P`{.Agda} の証明の上でそれらの複製に値をとる依存関数が、そのまま一つの小さな複製をなす。したがって、反論不能な仮定のもとで Ω♯ リサイズを仮定することは、それを直接仮定することと同じ強さである。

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
**Construction** (`Ω`{.Agda} `decode`{.Agda})

- `Ω`{.Agda} is the small type given by `Ω♯r`{.Agda}.
- `decode`{.Agda} is the forward map of its equivalence with `Ω♯ ℓ`{.Agda}: it reads a point of `Ω`{.Agda} as a small truth value.
<!--zh-->
**构造** (`Ω`{.Agda} `decode`{.Agda})

- `Ω`{.Agda} 是 `Ω♯r`{.Agda} 给出的小类型。
- `decode`{.Agda} 是它与 `Ω♯ ℓ`{.Agda} 之间等价的正向映射：它把 `Ω`{.Agda} 的点读作小真值。
<!--ja-->
**構成** (`Ω`{.Agda} `decode`{.Agda})

- `Ω`{.Agda} は `Ω♯r`{.Agda} の与える小さな型である。
- `decode`{.Agda} は `Ω♯ ℓ`{.Agda} との同値の順方向の写像であり、`Ω`{.Agda} の点を小さな真理値として読む。
<!--/-->

```agda
  Ω : Type ℓ
  Ω = Ω♯r .fst

  decode : Ω → Ω♯ ℓ
  decode = equivFun (Ω♯r .snd)
```

<!--en-->
**Construction** (`code`{.Agda}) The inverse map `code`{.Agda} gives each small truth value `Q`{.Agda} its code `code Q`{.Agda} in `Ω`{.Agda}. A construction that has to stay at level `ℓ`{.Agda} uses the code in place of the truth value.
<!--zh-->
**构造** (`code`{.Agda}) 逆映射 `code`{.Agda} 给每个小真值 `Q`{.Agda} 指定它在 `Ω`{.Agda} 中的编码 `code Q`{.Agda}。必须停留在等级 `ℓ`{.Agda} 的构造用编码代替真值。
<!--ja-->
**構成** (`code`{.Agda}) 逆写像 `code`{.Agda} は、各小さな真理値 `Q`{.Agda} に `Ω`{.Agda} での符号 `code Q`{.Agda} を与える。レベル `ℓ`{.Agda} にとどまらなければならない構成は、真理値の代わりに符号を使う。
<!--/-->

```agda
  code : Ω♯ ℓ → Ω
  code = invEq (Ω♯r .snd)
```

<!--en-->
**Construction** (`decode-code`{.Agda} `isSetΩ`{.Agda})

- `decode-code`{.Agda} says that decoding a code returns the truth value, by `secEq`{.Agda}.
- `isSetΩ`{.Agda} says that `Ω`{.Agda} is an h-set, because it is equivalent to the h-set `Ω♯ ℓ`{.Agda}.
<!--zh-->
**构造** (`decode-code`{.Agda} `isSetΩ`{.Agda})

- `decode-code`{.Agda} 说明，由 `secEq`{.Agda}，对编码解码得回原来的真值。
- `isSetΩ`{.Agda} 说明 `Ω`{.Agda} 是 h-集合，因为它等价于 h-集合 `Ω♯ ℓ`{.Agda}。
<!--ja-->
**構成** (`decode-code`{.Agda} `isSetΩ`{.Agda})

- `decode-code`{.Agda} は、符号を復号するともとの真理値に戻ることを `secEq`{.Agda} によって示す。
- `isSetΩ`{.Agda} は、`Ω`{.Agda} が h-集合であることを示す。h-集合 `Ω♯ ℓ`{.Agda} と同値だからである。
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

Excluded middle, the first column of the chain, implies the other principles of its row. A type equivalent to the Booleans is small, so the external principles at level `ℓ`{.Agda} give smallness; taken one level up, they give invariance.

**Construction** (`LEM→ΩResizing`{.Agda} `WLEM→Ω♯Resizing`{.Agda}) Excluded middle and its weak form at level `ℓ`{.Agda} give the smallness of their row, with the Booleans lifted to level `ℓ`{.Agda} as the small copy.

- `LEM→ΩResizing`{.Agda} uses `bit`{.Agda}, an equivalence onto `hProp ℓ`{.Agda} under excluded middle (`LEM→isEquivBit`{.Agda}).
- `WLEM→Ω♯Resizing`{.Agda} uses `bit♯`{.Agda}, an equivalence onto `Ω♯ ℓ`{.Agda} under weak excluded middle (`WLEM→isEquivBit♯`{.Agda}).
<!--zh-->
## 排中律与降级

排中律，即链的第一列，蕴涵它所在那一行的其他原理。与布尔值等价的类型是小的，所以等级 `ℓ`{.Agda} 上的外部原理给出小性；取在高一级时，它们给出不变性。

**构造** (`LEM→ΩResizing`{.Agda} `WLEM→Ω♯Resizing`{.Agda}) 等级 `ℓ`{.Agda} 上的排中律及其弱形式给出它们那一行的小性，小副本是抬升到等级 `ℓ`{.Agda} 的布尔值。

- `LEM→ΩResizing`{.Agda} 使用 `bit`{.Agda}，它在排中律之下是到 `hProp ℓ`{.Agda} 的等价 (`LEM→isEquivBit`{.Agda})。
- `WLEM→Ω♯Resizing`{.Agda} 使用 `bit♯`{.Agda}，它在弱排中律之下是到 `Ω♯ ℓ`{.Agda} 的等价 (`WLEM→isEquivBit♯`{.Agda})。
<!--ja-->
## 排中律とリサイズ

鎖の第一の列である排中律は、その行の他の原理を含意する。ブール値と同値な型は小さいので、レベル `ℓ`{.Agda} の外部の原理は小ささを与え、一つ上のレベルでとれば不変性を与える。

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
Thus in each row excluded middle implies the resizing principles of its row: taken at level `ℓ`{.Agda} it gives smallness, and taken at level `ℓ-suc ℓ`{.Agda}, which also gives it at level `ℓ`{.Agda}, it gives both smallness and invariance.
<!--zh-->
因此在每一行中，排中律蕴涵它那一行的降级原理：取在等级 `ℓ`{.Agda} 时给出小性；取在等级 `ℓ-suc ℓ`{.Agda} 时，由于它也给出等级 `ℓ`{.Agda} 上的排中律，所以同时给出小性与不变性。
<!--ja-->
したがって各行で、排中律はその行のリサイズの原理を含意する。レベル `ℓ`{.Agda} でとれば小ささを、レベル `ℓ-suc ℓ`{.Agda} でとれば、それはレベル `ℓ`{.Agda} の排中律も与えるので、小ささと不変性の両方を与える。
<!--/-->

<!--en-->
## Sheaves one level up and resizing

The preceding chapter showed that, for an h-set with stable identity, the extraction principle is the sheaf condition one level up. An irrefutable proposition at level `ℓ`{.Agda} stays irrefutable when it is lifted, so a sheaf one level up is also a sheaf for level `ℓ`{.Agda}. The converse is the question of this section: when does a type at level `ℓ-suc ℓ`{.Agda} that is a sheaf for level `ℓ`{.Agda} remain a sheaf for the tests at its own level? Asked of every h-set with stable identity at once, the answer is null resizing; asked of the small truth values `Ω♯ ℓ`{.Agda} alone, it is stable resizing. Asked of the [cumulative hierarchy]{.term-ref #cumulative-hierarchy}, the question is the [description principle]{.term-ref #description-principle}, one of the two assumptions of the book.

**Definition** (`SheafLift`{.Agda}) For a level `ℓ`{.Agda}, `SheafLift ℓ`{.Agda} says that every h-set `X`{.Agda} at level `ℓ-suc ℓ`{.Agda} with stable identity that is a sheaf for level `ℓ`{.Agda} is a sheaf one level up. This principle is called the [sheaf lift]{.term-intro #sheaf-lift} at level `ℓ`{.Agda}.
<!--zh-->
## 高一级的层与降级

上一章证明了：对有稳定相等的 h-集合，提取原理就是在高一级上的[层]{.term-ref #sheaf}条件。等级 `ℓ`{.Agda} 上的不可反驳命题抬升后仍不可反驳，所以高一级的层也是相对于等级 `ℓ`{.Agda} 的[层]{.term-ref #sheaf}。本节的问题是反方向：等级 `ℓ-suc ℓ`{.Agda} 上相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}的类型，何时对自身等级上的检验仍是[层]{.term-ref #sheaf}？若对所有有稳定相等的 h-集合同时提问，答案是零化命题降级；若只对小真值 `Ω♯ ℓ`{.Agda} 提问，答案是稳定命题降级。若对[累积层级]{.term-ref #cumulative-hierarchy}提问，这个问题就是本书的两个假设之一，[描述原理]{.term-ref #description-principle}。

**定义** (`SheafLift`{.Agda}) 给定等级 `ℓ`{.Agda}，`SheafLift ℓ`{.Agda} 说：等级 `ℓ-suc ℓ`{.Agda} 上每个有稳定相等、且相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}的 h-集合 `X`{.Agda}，都是高一级的层。这条原理称为等级 `ℓ`{.Agda} 上的[层抬升]{.term-intro #sheaf-lift}。
<!--ja-->
## 一つ上のレベルの層とリサイズ

前章では、安定な相等をもつ h-集合について、抽出原理が一つ上のレベルでの層条件であることを示した。レベル `ℓ`{.Agda} の反論不能な命題は持ち上げても反論不能なので、一つ上のレベルの層はレベル `ℓ`{.Agda} に関する層でもある。本節の問いはその逆である。レベル `ℓ-suc ℓ`{.Agda} の型でレベル `ℓ`{.Agda} に関して層であるものは、いつ自分のレベルの検査に関しても層であり続けるだろうか。安定な相等をもつすべての h-集合について一度に問えば、答えは零化命題リサイズである。小さな真理値 `Ω♯ ℓ`{.Agda} だけについて問えば、答えは安定命題リサイズである。[累積階層]{.term-ref #cumulative-hierarchy}について問えば、この問い自体が本書の二つの仮定の一つ、[記述原理]{.term-ref #description-principle}である。

**定義** (`SheafLift`{.Agda}) レベル `ℓ`{.Agda} に対し、`SheafLift ℓ`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の h-集合 `X`{.Agda} で、安定な相等をもちレベル `ℓ`{.Agda} に関して層であるものが、すべて一つ上のレベルの層であることを述べる。この原理をレベル `ℓ`{.Agda} の[層の持ち上げ]{.term-intro #sheaf-lift}と呼ぶ。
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
**Proof** Let `X`{.Agda} be an h-set with stable identity that is a sheaf for level `ℓ`{.Agda}. By `extraction→sheaf`{.Agda} it suffices to prove the extraction principle for `X`{.Agda}.
<!--zh-->
**证明** 设 `X`{.Agda} 是有稳定相等、且相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}的 h-集合。由 `extraction→sheaf`{.Agda}，只需对 `X`{.Agda} 证明提取原理。
<!--ja-->
**証明** `X`{.Agda} を、安定な相等をもちレベル `ℓ`{.Agda} に関して層である h-集合とする。`extraction→sheaf`{.Agda} により、`X`{.Agda} について抽出原理を示せばよい。
<!--/-->

```agda
NullResizing→SheafLift {ℓ} nr X setX sX st = extraction→sheaf X setX st extract
  where
```

<!--en-->
Let a unique predicate `φ`{.Agda}, with uniqueness `u`{.Agda}, and an irrefutable existence `nn`{.Agda} be given; the goal is a solution as data. The proposition `W`{.Agda} of its solutions is null for level `ℓ`{.Agda}, as shown below, and null resizing gives it a small copy. Its existence `nn`{.Agda} is a proof of `isIrrefutable ⟨ W ⟩`{.Agda}, and `null→stableˢ`{.Agda} removes the double negation through the copy.
<!--zh-->
给定唯一谓词 `φ`{.Agda} 及其唯一性 `u`{.Agda}，以及不可反驳的存在 `nn`{.Agda}；目标是作为数据的解。由下文，其解构成的命题 `W`{.Agda} 相对于等级 `ℓ`{.Agda} 是零化命题，零化命题降级为它提供小副本。存在 `nn`{.Agda} 是 `isIrrefutable ⟨ W ⟩`{.Agda} 的证明，`null→stableˢ`{.Agda} 借助副本去掉其中的双重否定。
<!--ja-->
一意性 `u`{.Agda} をもつ述語 `φ`{.Agda} と、反論不能な存在 `nn`{.Agda} が与えられたとする。ゴールはデータとしての解である。その解の命題 `W`{.Agda} は、下で示すようにレベル `ℓ`{.Agda} に関して零化命題であり、零化命題リサイズがそれに小さな複製を与える。存在 `nn`{.Agda} は `isIrrefutable ⟨ W ⟩`{.Agda} の証明であり、`null→stableˢ`{.Agda} が複製を通してその二重否定を外す。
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
**Proof** Let `A`{.Agda} be a null proposition at level `ℓ-suc ℓ`{.Agda}. Its decision `D`{.Agda} in the sheaf existential at level `ℓ`{.Agda} is a proposition at level `ℓ-suc ℓ`{.Agda}. As a type it is an h-set, a sheaf for level `ℓ`{.Agda}, and it has stable identity, since any two of its elements are equal. The sheaf lift makes it a sheaf one level up, so `D`{.Agda} is null at its own level and therefore stable (`null→stable`{.Agda}). It is irrefutable, so it holds, and `decided-small`{.Agda} gives the copy of `A`{.Agda}.
<!--zh-->
**证明** 设 `A`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上的零化命题。它在等级 `ℓ`{.Agda} 的层化存在量化中的判定 `D`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上的命题。作为类型，它是 h-集合，相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}，并且有稳定相等，因为它的任意两个元素都相等。层抬升使它成为高一级的层，所以 `D`{.Agda} 在自身等级上是零化的，因而是稳定的 (`null→stable`{.Agda})。它不可反驳，所以成立，`decided-small`{.Agda} 便给出 `A`{.Agda} 的副本。
<!--ja-->
**証明** `A`{.Agda} をレベル `ℓ-suc ℓ`{.Agda} の零化命題とする。レベル `ℓ`{.Agda} の層化存在量化におけるその判定 `D`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の命題である。型としては h-集合であり、レベル `ℓ`{.Agda} に関して層であり、任意の二つの元が等しいので安定な相等をもつ。層の持ち上げによって `D`{.Agda} は一つ上のレベルの層になるので、自分のレベルで零化命題であり、したがって安定である (`null→stable`{.Agda})。`D`{.Agda} は反論不能なので成り立ち、`decided-small`{.Agda} が `A`{.Agda} の複製を与える。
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
The sheaf lift asks for the sheaf condition one level up on every h-set with stable identity that is a sheaf for level `ℓ`{.Agda}. Asked of one type, the condition can be weaker and still give stable resizing. It suffices that the type is a sheaf one level up with two points that a small predicate separates: glue the two points along the decision of a stable proposition, and read off the predicate at the glued point.

**Lemma** (`Separated`{.Agda}) Let `X`{.Agda} be a sheaf one level up, `a₀`{.Agda} and `a₁`{.Agda} two of its points, and `S`{.Agda} a predicate with values in `hProp ℓ`{.Agda} that holds at `a₀`{.Agda} and is refuted at `a₁`{.Agda}. Then stable resizing holds.
<!--zh-->
层抬升对每个有稳定相等、且相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}的 h-集合，都要求高一级的[层]{.term-ref #sheaf}条件。只对一个类型提出时，条件可以更弱，却仍给出稳定命题降级。只要这个类型是高一级的层，并有两个点被一个小谓词分开：沿一个稳定命题的判定粘合这两个点，再在粘合所得的点处读出谓词。

**引理** (`Separated`{.Agda}) 设 `X`{.Agda} 是高一级的层，`a₀`{.Agda} 与 `a₁`{.Agda} 是它的两个点，`S`{.Agda} 是取值于 `hProp ℓ`{.Agda}、在 `a₀`{.Agda} 处成立而在 `a₁`{.Agda} 处被反驳的谓词，则稳定命题降级成立。
<!--ja-->
層の持ち上げは、安定な相等をもちレベル `ℓ`{.Agda} に関して層であるすべての h-集合について、一つ上のレベルでの層条件を求める。一つの型だけについて求めるなら、条件はより弱くても安定命題リサイズを与えうる。その型が一つ上のレベルの層であり、小さな述語で分けられる二点をもてばよい。安定な命題の判定に沿って二点を貼り合わせ、貼り合わせた点で述語を読み取るのである。

**補題** (`Separated`{.Agda}) `X`{.Agda} を一つ上のレベルの層、`a₀`{.Agda} と `a₁`{.Agda} をその二点、`S`{.Agda} を `hProp ℓ`{.Agda} に値をとり、`a₀`{.Agda} で成り立ち `a₁`{.Agda} で反駁される述語とする。このとき安定命題リサイズが成り立つ。
<!--/-->

```agda
Separated : ∀ {ℓ} (X : Type (ℓ-suc ℓ)) → isSheaf (ℓ-suc ℓ) X → (a₀ a₁ : X)
          → (S : X → hProp ℓ) → ⟨ S a₀ ⟩ → (⟨ S a₁ ⟩ → ⊥₀) → StableResizing ℓ
```

<!--en-->
**Proof** Let a stable proposition `A`{.Agda}, with nullness `nA`{.Agda}, be given. We glue a point `x`{.Agda} of `X`{.Agda} from `a₀`{.Agda} under a proof of `A`{.Agda} and from `a₁`{.Agda} under a refutation, and take `S x`{.Agda}, a proposition at level `ℓ`{.Agda}, as the copy of `A`{.Agda}. Both are propositions, so it remains to give maps `to`{.Agda} and `from`{.Agda} in both directions.
<!--zh-->
**证明** 给定带零化性 `nA`{.Agda} 的稳定命题 `A`{.Agda}。我们在 `A`{.Agda} 的证明之下由 `a₀`{.Agda}、在反驳之下由 `a₁`{.Agda} 粘合出 `X`{.Agda} 的点 `x`{.Agda}，并取等级 `ℓ`{.Agda} 上的命题 `S x`{.Agda} 作为 `A`{.Agda} 的副本。两者都是命题，所以接下来只需给出两个方向的映射 `to`{.Agda} 与 `from`{.Agda}。
<!--ja-->
**証明** 零化性 `nA`{.Agda} をもつ安定な命題 `A`{.Agda} が与えられたとする。`A`{.Agda} の証明のもとでは `a₀`{.Agda} から、反駁のもとでは `a₁`{.Agda} から、`X`{.Agda} の点 `x`{.Agda} を貼り合わせ、レベル `ℓ`{.Agda} の命題 `S x`{.Agda} を `A`{.Agda} の複製とする。どちらも命題なので、あとは両方向の写像 `to`{.Agda} と `from`{.Agda} を与えればよい。
<!--/-->

```agda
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
The lemma has two instances. In the first, the sheaf is the small truth values `Ω♯ ℓ`{.Agda}, the points are truth and falsity, and the predicate is the proposition of a truth value. In the second, the sheaf is the [cumulative hierarchy]{.term-ref #cumulative-hierarchy} [V♯](V.Hierarchy.html#V♯){.Agda}, assumed to be a sheaf one level up. Its points are the set whose only member is the empty set, and the empty set; the predicate at a set is a small copy of the proposition that the empty set belongs to it.

**Lemma** (`isSheafΩ♯→StableResizing`{.Agda}) If the small truth values `Ω♯ ℓ`{.Agda} form a sheaf one level up, stable resizing holds. Truth and falsity are two points of `Ω♯ ℓ`{.Agda}, separated by the proposition of a truth value itself.
<!--zh-->
这个引理有两个实例。在第一个实例中，层是小真值 `Ω♯ ℓ`{.Agda}，两个点是真与假，谓词是真值自身的命题。在第二个实例中，层是[累积层级]{.term-ref #cumulative-hierarchy} [V♯](V.Hierarchy.html#V♯){.Agda}，并假设它是高一级的层。两个点是仅以空集为元素的集合与空集；谓词在一个集合处的值，是「空集属于它」这一成员关系命题的小副本。

**引理** (`isSheafΩ♯→StableResizing`{.Agda}) 若小真值 `Ω♯ ℓ`{.Agda} 构成高一级的层，则稳定命题降级成立。真与假是 `Ω♯ ℓ`{.Agda} 的两个点，由真值自身的命题分开。
<!--ja-->
この補題には二つの実例がある。第一の実例では、層は小さな真理値 `Ω♯ ℓ`{.Agda} であり、二点は真と偽、述語は真理値そのものの命題である。第二の実例では、層は一つ上のレベルの層であると仮定した[累積階層]{.term-ref #cumulative-hierarchy} [V♯](V.Hierarchy.html#V♯){.Agda} である。二点は空集合だけを要素とする集合と空集合であり、ある集合での述語の値は、空集合がその集合に属するという帰属命題の小さな複製である。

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
The [cumulative hierarchy]{.term-ref #cumulative-hierarchy} [V♯](V.Hierarchy.html#V♯){.Agda} is an h-set with stable identity and a sheaf for level `ℓ`{.Agda}. The [description principle]{.term-ref #description-principle} [Description](V.Description.html#Description){.Agda} says that it is a sheaf one level up. This principle has two relations to this section. The sheaf lift gives it, by taking the instance [V♯](V.Hierarchy.html#V♯){.Agda}. It gives stable resizing through `Separated`{.Agda}, by the second instance above. The converse of the first relation is expected to fail: in a Kripke semantics with a constant small universe, the principle, stable resizing and Ω♯-resizing hold, while null resizing fails. This semantics is a construction on paper; the book does not formalize it.

Null resizing and stable resizing are thus sheaf conditions one level up: the first on every h-set with stable identity that is a sheaf for level `ℓ`{.Agda}, the second on the small truth values `Ω♯ ℓ`{.Agda}. The [description principle]{.term-ref #description-principle} is the same condition on [V♯](V.Hierarchy.html#V♯){.Agda}, and lies between them. In the figure, the rows are named by what the principles concern: all propositions at level $\ell+1$, those null for level $\ell$, the sets $V_\sharp$, and the stable propositions, those null for level $\ell+1$; here $\ell+1$ stands for `ℓ-suc ℓ`{.Agda}. The left column holds the three principles that give copies one level down, and the right column reads them as sheaf conditions one level up. The sign between two boxes is an equivalence of this section, and an arrow is an implication: down the left column `PropResizing→NullResizing`{.Agda} and `NullResizing→StableResizing`{.Agda}, and from the sheaf lift to the [description principle]{.term-ref #description-principle} by taking the instance $V_\sharp$. At the bottom is the lemma `Separated`{.Agda}. Two arrows enter it from the sheaves it is applied to, labelled by their points, $\top$ and $\bot$ of `Ω♯ ℓ`{.Agda} and $\{\varnothing\}$ and $\varnothing$ of $V_\sharp$, and one arrow leaves it for stable resizing. Propositional resizing is not the sheaf condition of one type, so the top right cell is empty. The dashed frame marks the [description principle]{.term-ref #description-principle}, an assumption of the book.
<!--zh-->
[累积层级]{.term-ref #cumulative-hierarchy} [V♯](V.Hierarchy.html#V♯){.Agda} 是有稳定相等的 h-集合，并且相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}。[描述原理]{.term-ref #description-principle} [Description](V.Description.html#Description){.Agda} 说它是高一级的层。这条原理与本节有两个关系。层抬升取实例 [V♯](V.Hierarchy.html#V♯){.Agda}，就给出这条原理。这条原理又经由 `Separated`{.Agda} 的上述第二个实例给出稳定命题降级。第一个关系的逆预计不成立：在具有恒定小宇宙的 Kripke 语义中，这条原理、稳定命题降级与 Ω♯ 降级都成立，零化命题降级却不成立。这一语义只在纸面上构造，本书不将其形式化。

于是，零化命题降级与稳定命题降级都是在高一级上的[层]{.term-ref #sheaf}条件：前者针对每个有稳定相等、且相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}的 h-集合，后者针对小真值 `Ω♯ ℓ`{.Agda}。[描述原理]{.term-ref #description-principle}是针对 [V♯](V.Hierarchy.html#V♯){.Agda} 的同一条件，介于两者之间。图中的各行按原理所涉及的对象命名：等级 $\ell+1$ 上的所有命题、相对于等级 $\ell$ 的零化命题、集合 $V_\sharp$，以及稳定命题，即相对于等级 $\ell+1$ 的零化命题；其中 $\ell+1$ 代表 `ℓ-suc ℓ`{.Agda}。左列是给出低一级副本的三条原理，右列把它们读作高一级的[层]{.term-ref #sheaf}条件。两个框之间的记号是本节的等价，箭头是蕴涵：左列向下是 `PropResizing→NullResizing`{.Agda} 与 `NullResizing→StableResizing`{.Agda}，从层抬升到[描述原理]{.term-ref #description-principle}则是取实例 $V_\sharp$。最下面是引理 `Separated`{.Agda}。两个箭头从它所应用的[层]{.term-ref #sheaf}进入它，标着各自的两点：`Ω♯ ℓ`{.Agda} 的 $\top$ 与 $\bot$，以及 $V_\sharp$ 的 $\{\varnothing\}$ 与 $\varnothing$；一个箭头从它指向稳定命题降级。命题降级不是某一个类型的[层]{.term-ref #sheaf}条件，所以右上一格是空的。虚线框标出[描述原理]{.term-ref #description-principle}，它是本书的假设之一。
<!--ja-->
[累積階層]{.term-ref #cumulative-hierarchy} [V♯](V.Hierarchy.html#V♯){.Agda} は、安定な相等をもち、レベル `ℓ`{.Agda} に関して層である h-集合である。[記述原理]{.term-ref #description-principle} [Description](V.Description.html#Description){.Agda} は、それが一つ上のレベルの層であることを述べる。この原理は本節と二つの関係をもつ。層の持ち上げは、実例 [V♯](V.Hierarchy.html#V♯){.Agda} をとればこの原理を与える。この原理は、上の第二の実例として `Separated`{.Agda} を通し、安定命題リサイズを与える。第一の関係の逆は成り立たないと見込まれる。一定の小さな宇宙をもつ Kripke 意味論では、この原理、安定命題リサイズ、Ω♯ リサイズが成り立ち、零化命題リサイズは成り立たない。この意味論は紙の上の構成であり、本書では形式化しない。

こうして零化命題リサイズと安定命題リサイズは、一つ上のレベルでの層条件である。前者は安定な相等をもちレベル `ℓ`{.Agda} に関して層であるすべての h-集合について、後者は小さな真理値 `Ω♯ ℓ`{.Agda} についての条件である。[記述原理]{.term-ref #description-principle}は [V♯](V.Hierarchy.html#V♯){.Agda} についての同じ条件であり、二つの間にある。図中の各行は、原理が関わる対象によって名付けられている。レベル $\ell+1$ のすべての命題、レベル $\ell$ に関する零化命題、集合 $V_\sharp$、そして安定な命題、すなわちレベル $\ell+1$ に関する零化命題である。$\ell+1$ は `ℓ-suc ℓ`{.Agda} を表す。左の列は一つ下のレベルの複製を与える三つの原理であり、右の列はそれらを一つ上のレベルでの層条件として読む。二つの枠の間の記号は本節の同値であり、矢印は含意である。左の列を下る `PropResizing→NullResizing`{.Agda} と `NullResizing→StableResizing`{.Agda}、そして層の持ち上げから実例 $V_\sharp$ をとって[記述原理]{.term-ref #description-principle}へ至る含意である。最下段は補題 `Separated`{.Agda} である。二本の矢印が、それを適用する層から入り、それぞれの二点、`Ω♯ ℓ`{.Agda} の $\top$ と $\bot$、$V_\sharp$ の $\{\varnothing\}$ と $\varnothing$ が添えられている。一本の矢印がそこから安定命題リサイズへ出る。命題リサイズは一つの型の層条件ではないので、右上の枠は空である。破線の枠は[記述原理]{.term-ref #description-principle}を示し、これは本書の仮定の一つである。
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
<span class="factorization-label" style="left:55.6962%;top:89.6667%">$\scriptstyle \operatorname{isSheaf}\,(\ell+1)\,X,\ \ S\,a_0,\ \ S\,a_1\to\bot_0\ \ \Rightarrow\ \ \operatorname{StableResizing}\,\ell$</span>
<!--en-->
<span class="factorization-label" style="left:8.8608%;top:87.5%">the lemma</span>
<!--zh-->
<span class="factorization-label" style="left:8.8608%;top:87.5%">引理</span>
<!--ja-->
<span class="factorization-label" style="left:8.8608%;top:87.5%">補題</span>
<!--/-->
<span class="factorization-label" style="left:75.443%;top:77%">$\scriptstyle\top,\ \bot$</span>
<span class="factorization-label" style="left:89.1139%;top:78%">$\scriptstyle\{\varnothing\},\ \varnothing$</span>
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
<span class="factorization-label" style="left:25.2941%;top:83.7234%">$\scriptstyle S\,a_0,\ S\,a_1\to\bot_0$</span>
<span class="factorization-label" style="left:50%;top:38.5106%">$\scriptstyle\Leftrightarrow$</span>
<span class="factorization-label" style="left:50%;top:59.3617%">$\scriptstyle\Leftrightarrow$</span>
<span class="factorization-label" style="left:42.3529%;top:69.5745%">$\scriptstyle\top,\ \bot$</span>
<span class="factorization-label" style="left:50%;top:91.0638%">$\scriptstyle\{\varnothing\},\ \varnothing$</span>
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
Null resizing, the [description principle]{.term-ref #description-principle} and stable resizing are sheaf conditions one level up; a sheaf one level up with two separated points gives stable resizing
<!--zh-->
零化命题降级、[描述原理]{.term-ref #description-principle}与稳定命题降级都是高一级的层条件；有两个被分开的点的高一级的层给出稳定命题降级
<!--ja-->
零化命題リサイズ、[記述原理]{.term-ref #description-principle}、安定命題リサイズは一つ上のレベルでの層条件であり、分けられた二点をもつ一つ上のレベルの層は安定命題リサイズを与える
<!--/-->
</figcaption>
</figure>

<!--en-->
## The grid of resizing principles

The principles of this chapter fill a grid. Its columns are the three questions. Its rows are all propositions and the stable ones, and the middle column has two more principles between them: null resizing and the [description principle]{.term-ref #description-principle}.

In each column every principle implies those below it. In the first column, excluded middle implies its weak form, by the preceding chapter. In the second, `PropResizing→NullResizing`{.Agda} is followed by the two relations of the [description principle]{.term-ref #description-principle} stated above, to null resizing and to stable resizing. In the third, `ΩResizing→Ω♯Resizing`{.Agda}. In each row excluded middle implies the other two principles of its row (`LEM→ΩResizing`{.Agda}, `LEM→PropResizing`{.Agda}, `WLEM→Ω♯Resizing`{.Agda}, `WLEM→StableResizing`{.Agda}), where invariance needs excluded middle one level up. The first column is neither provable nor assumed; it shows where the familiar classical principles stand.

The top row holds the principles of the literature, studied by de Jong and Escardó in [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023). In their naming the right cell `ΩResizing ℓ`{.Agda}, the smallness of `hProp ℓ`{.Agda}, is Ω-resizing for a single universe, and their Ω¬¬-resizing is the bottom right cell, Ω♯-resizing. Their Ω-resizing from the universe one level up into level `ℓ`{.Agda}, the smallness of `hProp (ℓ-suc ℓ)`{.Agda} at level `ℓ`{.Agda}, is what this book calls [Ω⁺-resizing]{.term-intro #proposition-universe-resizing}. It is equivalent to the middle and right cells of the top row together, propositional resizing and Ω-resizing. Given both, `liftHProp`{.Agda} identifies `hProp (ℓ-suc ℓ)`{.Agda} with `hProp ℓ`{.Agda}, which is small. Conversely, suppose that `hProp (ℓ-suc ℓ)`{.Agda} is equivalent to a small type, and code its propositions there. A proposition `A`{.Agda} one level up then has a small copy: the type of paths from the code of truth to the code of `A`{.Agda}, which lies at level `ℓ`{.Agda}. So propositional resizing holds, and `hProp ℓ`{.Agda} is small through `liftHProp`{.Agda}. Ω⁺-resizing therefore gives every principle of the grid outside the first column, and with them both assumptions of the book: propositional resizing gives the [description principle]{.term-ref #description-principle} through null resizing, and Ω-resizing gives Ω♯-resizing.

In the figure, the columns are the three questions and the rows the propositions or sets concerned; $\ell+1$ stands for `ℓ-suc ℓ`{.Agda}. Each box names its principle and the characterization proved for it. An arrow is an implication: down each column, and from excluded middle to the other principles of its row, where the arrows marked $\ell+1$ start from excluded middle one level up. The dashed frames mark the two assumptions of the book.
<!--zh-->
## 降级原理的格局

本章的原理排成一个格局。它的三列是三个问题；它的行是所有命题与稳定命题，中间一列在两行之间另有两条原理：零化命题降级与[描述原理]{.term-ref #description-principle}。

在每一列中，每条原理都蕴涵它下面的原理。第一列中，排中律蕴涵它的弱形式，见上一章。第二列中，`PropResizing→NullResizing`{.Agda} 之后是上文所述[描述原理]{.term-ref #description-principle}与零化命题降级、稳定命题降级的两个关系。第三列是 `ΩResizing→Ω♯Resizing`{.Agda}。在每一行中，排中律蕴涵该行的另外两条原理 (`LEM→ΩResizing`{.Agda}、`LEM→PropResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda}、`WLEM→StableResizing`{.Agda})，其中不变性需要高一级的排中律。第一列既无法证明，也不被假设；它标出熟悉的经典原理在格局中的位置。

最上面一行是文献中的原理，de Jong 与 Escardó 在 [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023) 中研究了它们。按他们的说法，右边一格 `ΩResizing ℓ`{.Agda}，即 `hProp ℓ`{.Agda} 是小的，是单个宇宙的 Ω-resizing；他们的 Ω¬¬-resizing 就是右下一格，即 Ω♯ 降级。他们从高一级的宇宙到等级 `ℓ`{.Agda} 的 Ω-resizing，即 `hProp (ℓ-suc ℓ)`{.Agda} 在等级 `ℓ`{.Agda} 上是小的，本书称为 [Ω⁺ 降级]{.term-intro #proposition-universe-resizing}。它等价于最上面一行的中间与右边两格合起来，即命题降级与 Ω 降级。若两者都成立，`liftHProp`{.Agda} 把 `hProp (ℓ-suc ℓ)`{.Agda} 等同于小的 `hProp ℓ`{.Agda}。反过来，设 `hProp (ℓ-suc ℓ)`{.Agda} 等价于一个小类型，并在其中为它的命题编码。高一级的命题 `A`{.Agda} 便有小副本：从真命题的编码到 `A`{.Agda} 的编码的路径类型，它位于等级 `ℓ`{.Agda}。所以命题降级成立，`hProp ℓ`{.Agda} 也经由 `liftHProp`{.Agda} 成为小的。因此 Ω⁺ 降级给出格局中第一列以外的每条原理，从而给出本书的两个假设：命题降级经由零化命题降级给出[描述原理]{.term-ref #description-principle}，Ω 降级给出 Ω♯ 降级。

图中的三列是三个问题，各行是所涉及的命题或集合；$\ell+1$ 代表 `ℓ-suc ℓ`{.Agda}。每个框写出它的原理以及为它证明的刻画。箭头是蕴涵：沿每一列向下，以及从排中律到同一行的其他原理，其中标有 $\ell+1$ 的箭头从高一级的排中律出发。虚线框标出本书的两个假设。
<!--ja-->
## リサイズの原理の配置

本章の原理は一つの表を埋める。列は三つの問いであり、行はすべての命題と安定な命題である。中央の列には、二つの行の間にさらに二つの原理、零化命題リサイズと[記述原理]{.term-ref #description-principle}がある。

各列では、どの原理もその下の原理を含意する。第一の列では、前章により排中律がその弱い形を含意する。第二の列では、`PropResizing→NullResizing`{.Agda} に続いて、上で述べた[記述原理]{.term-ref #description-principle}と零化命題リサイズ、安定命題リサイズとの二つの関係がある。第三の列は `ΩResizing→Ω♯Resizing`{.Agda} である。各行では、排中律がその行の残る二つの原理を含意する (`LEM→ΩResizing`{.Agda}、`LEM→PropResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda}、`WLEM→StableResizing`{.Agda})。不変性には一つ上のレベルの排中律が要る。第一の列は証明できず、仮定もしない。それは、よく知られた古典的な原理が表のどこに位置するかを示す。

最上段の行は文献の原理であり、de Jong と Escardó が [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023) で調べている。その用語では、右の枠 `ΩResizing ℓ`{.Agda}、すなわち `hProp ℓ`{.Agda} が小さいことは一つの宇宙についての Ω-resizing であり、その Ω¬¬-resizing は右下の枠、すなわち Ω♯ リサイズである。一つ上の宇宙からレベル `ℓ`{.Agda} への彼らの Ω-resizing、すなわち `hProp (ℓ-suc ℓ)`{.Agda} がレベル `ℓ`{.Agda} で小さいことを、本書は [Ω⁺ リサイズ]{.term-intro #proposition-universe-resizing}と呼ぶ。これは最上段の中央と右の枠を合わせたもの、すなわち命題リサイズと Ω リサイズと同値である。両方が成り立てば、`liftHProp`{.Agda} は `hProp (ℓ-suc ℓ)`{.Agda} を小さな `hProp ℓ`{.Agda} と同一視する。逆に、`hProp (ℓ-suc ℓ)`{.Agda} が小さな型と同値であるとし、その命題をそこで符号化する。すると一つ上のレベルの命題 `A`{.Agda} は小さな複製をもつ。真の命題の符号から `A`{.Agda} の符号へのパスの型であり、これはレベル `ℓ`{.Agda} にある。したがって命題リサイズが成り立ち、`hProp ℓ`{.Agda} も `liftHProp`{.Agda} を通して小さい。こうして Ω⁺ リサイズは第一の列以外の表のすべての原理を与え、それを通して本書の二つの仮定を与える。命題リサイズは零化命題リサイズを通して[記述原理]{.term-ref #description-principle}を与え、Ω リサイズは Ω♯ リサイズを与える。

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
The book assumes one principle from each of the last two columns, as two separate hypotheses: the [description principle]{.term-ref #description-principle} [Description](V.Description.html#Description){.Agda}, that [V♯](V.Hierarchy.html#V♯){.Agda} is a sheaf one level up, and Ω♯-resizing `Ω♯Resizing ℓ`{.Agda}. Stable resizing follows from the first. Null resizing, propositional resizing, Ω-resizing and excluded middle in both forms are studied in this chapter but assumed nowhere. Both assumptions follow from Ω⁺-resizing, and neither is a principle of logic: the truth values of set theory are read in the stable reading, which is classical at no cost. Read through extraction, the [description principle]{.term-ref #description-principle} says that a set described uniquely up to double negation exists as data.
<!--zh-->
本书在后两列中各假设一条原理，作为两个分开的假设：[描述原理]{.term-ref #description-principle} [Description](V.Description.html#Description){.Agda}，即 [V♯](V.Hierarchy.html#V♯){.Agda} 是高一级的层，以及 Ω♯ 降级 `Ω♯Resizing ℓ`{.Agda}。稳定命题降级由前者推出。零化命题降级、命题降级、Ω 降级以及两种形式的排中律在本章中得到研究，但在任何地方都不被假设。两条假设都由 Ω⁺ 降级推出，而且都不是逻辑原理：集合论的真值按稳定读法来读，它无需代价就是经典的。经由提取来读，[描述原理]{.term-ref #description-principle}说的是：在双重否定意义下被唯一刻画的集合作为数据存在。
<!--ja-->
本書は後ろの二つの列から一つずつ原理を、別々の仮定として仮定する。[V♯](V.Hierarchy.html#V♯){.Agda} が一つ上のレベルの層であるという[記述原理]{.term-ref #description-principle} [Description](V.Description.html#Description){.Agda} と、Ω♯ リサイズ `Ω♯Resizing ℓ`{.Agda} である。安定命題リサイズは前者から従う。零化命題リサイズ、命題リサイズ、Ω リサイズ、二つの形の排中律は本章で調べるが、どこでも仮定しない。二つの仮定はどちらも Ω⁺ リサイズから従い、どちらも論理の原理ではない。集合論の真理値は安定な読み方で読まれ、それは代価なしに古典的である。抽出を通して読めば、[記述原理]{.term-ref #description-principle}は、二重否定の意味で一意に記述される集合がデータとして存在することを述べる。
<!--/-->

<!--en-->
## Recap

Essential smallness is measured by equivalence (`isEssSmall`{.Agda}, `isPropIsEssSmall`{.Agda}). Two rows of truth values, all propositions and the stable ones, form a chain from the Booleans through level `ℓ`{.Agda} to level `ℓ-suc ℓ`{.Agda} (`liftHProp`{.Agda}, `liftΩ♯`{.Agda}), and the chapter asked three questions of it. Whether a type of truth values is the Booleans is external excluded middle, settled in the preceding chapter. Invariance one level up is propositional resizing for all propositions (`PropResizing`{.Agda}, `PropResizing↔isEquivLiftHProp`{.Agda}) and stable resizing for the stable ones (`StableResizing`{.Agda}, `StableResizing↔isEquivLiftΩ♯`{.Agda}), with null resizing between them (`NullResizing`{.Agda}, `PropResizing→NullResizing`{.Agda}, `lowerNull`{.Agda}, `NullResizing→StableResizing`{.Agda}, `PropResizing→StableResizing`{.Agda}). Smallness at level `ℓ`{.Agda} is Ω-resizing and Ω♯-resizing (`ΩResizing`{.Agda}, `Ω♯Resizing`{.Agda}, `ΩResizing→Ω♯Resizing`{.Agda}), and Ω♯-resizing gives the small truth values small codes (`Encoding`{.Agda}). Excluded middle implies the other principles of its row (`LEM→ΩResizing`{.Agda}, `WLEM→Ω♯Resizing`{.Agda}, `LEM→PropResizing`{.Agda}, `WLEM→StableResizing`{.Agda}). Read on objects, the invariance principles say which h-sets are sheaves one level up: null resizing is the sheaf lift (`SheafLift`{.Agda}, `NullResizing↔SheafLift`{.Agda}), two points that a small predicate separates in a sheaf one level up give stable resizing (`Separated`{.Agda}), and stable resizing is the sheaf condition one level up on the small truth values (`isSheafΩ♯→StableResizing`{.Agda}, `StableResizing↔isSheafΩ♯`{.Agda}). Thus the two things that the preceding chapter left are the first column of the grid and its middle column read on objects, and the book assumes one principle from each of the last two columns: the [description principle]{.term-ref #description-principle} and Ω♯-resizing.

This chapter and the two before it fit into one figure. In the figure, $\ell_0$ is the level of the tests. The first band is the chapter on double-negation sheaves: a test and the two notions it judges, null propositions and sheaves, which agree for propositions. The second band is the chapter on internal classical logic. It separates the reasoning that is free, at the level of the tests, through a small copy, or one level up in the stable reading, from the two things that are not free, and dashed lines carry these into the third band. There they become the first column and the middle column of the grid of this chapter. As in the grid, $\ell+1$ stands for `ℓ-suc ℓ`{.Agda}, an arrow is an implication, and the dashed frames mark the assumption of the book.
<!--zh-->
## 小结

本质上小由等价来衡量 (`isEssSmall`{.Agda}、`isPropIsEssSmall`{.Agda})。所有命题与稳定命题这两行真值，构成从布尔值经等级 `ℓ`{.Agda} 到等级 `ℓ-suc ℓ`{.Agda} 的链 (`liftHProp`{.Agda}、`liftΩ♯`{.Agda})，本章对它提出了三个问题。真值类型是否就是布尔值，这是外部排中律，已在上一章解决。抬一级的不变性，对所有命题是命题降级 (`PropResizing`{.Agda}、`PropResizing↔isEquivLiftHProp`{.Agda})，对稳定命题是稳定命题降级 (`StableResizing`{.Agda}、`StableResizing↔isEquivLiftΩ♯`{.Agda})，零化命题降级介于两者之间 (`NullResizing`{.Agda}、`PropResizing→NullResizing`{.Agda}、`lowerNull`{.Agda}、`NullResizing→StableResizing`{.Agda}、`PropResizing→StableResizing`{.Agda})。在本级是小的，就是 Ω 降级与 Ω♯ 降级 (`ΩResizing`{.Agda}、`Ω♯Resizing`{.Agda}、`ΩResizing→Ω♯Resizing`{.Agda})，Ω♯ 降级为小真值提供小编码 (`Encoding`{.Agda})。排中律蕴涵它那一行的其他原理 (`LEM→ΩResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda}、`LEM→PropResizing`{.Agda}、`WLEM→StableResizing`{.Agda})。在对象上读，不变性原理说的是哪些 h-集合是高一级的[层]{.term-ref #sheaf}：零化命题降级就是层抬升 (`SheafLift`{.Agda}、`NullResizing↔SheafLift`{.Agda})，高一级的层中被小谓词分开的两个点给出稳定命题降级 (`Separated`{.Agda})，而稳定命题降级就是小真值上在高一级的[层]{.term-ref #sheaf}条件 (`isSheafΩ♯→StableResizing`{.Agda}、`StableResizing↔isSheafΩ♯`{.Agda})。因此，上一章留下的两件事，一件是格局的第一列，另一件是在对象上读出的中间一列；本书在后两列中各假设一条原理：[描述原理]{.term-ref #description-principle}与 Ω♯ 降级。

本章与前两章可以合成一张图。图中的 $\ell_0$ 是检验所在的等级。第一带是双重否定层一章：一个检验，以及它所检验的两个概念，即零化命题与[层]{.term-ref #sheaf}，二者在命题上一致。第二带是内部经典逻辑一章。它把免费的推理，即在检验所在的等级上、借助小副本、或在高一级的稳定读法中的推理，与两件不免费的事分开，虚线把这两件事带到第三带。在那里，它们成为本章格局的第一列与中间一列。与格局图一样，$\ell+1$ 代表 `ℓ-suc ℓ`{.Agda}，箭头是蕴涵，虚线框标出本书的假设。
<!--ja-->
## まとめ

本質的な小ささは同値によって測られる (`isEssSmall`{.Agda}、`isPropIsEssSmall`{.Agda})。すべての命題と安定な命題という真理値の二つの行は、ブール値からレベル `ℓ`{.Agda} を経てレベル `ℓ-suc ℓ`{.Agda} に至る鎖をなし (`liftHProp`{.Agda}、`liftΩ♯`{.Agda})、本章はそれに三つの問いを立てた。真理値の型がブール値であるかどうかは外部の排中律であり、前章で決着した。一つ上のレベルでの不変性は、すべての命題については命題リサイズであり (`PropResizing`{.Agda}、`PropResizing↔isEquivLiftHProp`{.Agda})、安定な命題については安定命題リサイズであり (`StableResizing`{.Agda}、`StableResizing↔isEquivLiftΩ♯`{.Agda})、零化命題リサイズがその間にある (`NullResizing`{.Agda}、`PropResizing→NullResizing`{.Agda}、`lowerNull`{.Agda}、`NullResizing→StableResizing`{.Agda}、`PropResizing→StableResizing`{.Agda})。自分のレベルで小さいことは Ω リサイズと Ω♯ リサイズであり (`ΩResizing`{.Agda}、`Ω♯Resizing`{.Agda}、`ΩResizing→Ω♯Resizing`{.Agda})、Ω♯ リサイズは小さな真理値に小さな符号を与える (`Encoding`{.Agda})。排中律はその行の他の原理を含意する (`LEM→ΩResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda}、`LEM→PropResizing`{.Agda}、`WLEM→StableResizing`{.Agda})。対象の上で読むと、不変性の原理はどの h-集合が一つ上のレベルの層であるかを述べる。零化命題リサイズは層の持ち上げであり (`SheafLift`{.Agda}、`NullResizing↔SheafLift`{.Agda})、一つ上のレベルの層で小さな述語が分ける二点は安定命題リサイズを与え (`Separated`{.Agda})、安定命題リサイズは小さな真理値についての一つ上のレベルでの層条件である (`isSheafΩ♯→StableResizing`{.Agda}、`StableResizing↔isSheafΩ♯`{.Agda})。したがって、前章が残した二つのことは、表の第一の列と、対象の上で読んだ中央の列であり、本書は後ろの二つの列から一つずつ原理を仮定する。[記述原理]{.term-ref #description-principle}と Ω♯ リサイズである。

本章と前の二つの章は一枚の図にまとまる。図中の $\ell_0$ は検査のレベルである。第一の帯は二重否定層の章であり、検査と、それが検査する二つの概念、すなわち零化命題と層を示す。二つは命題については一致する。第二の帯は内部古典論理の章である。検査のレベルで、小さな複製を通して、あるいは一つ上の安定な読み方で行う無償の推論を、無償でない二つのことから分け、破線がその二つを第三の帯へ運ぶ。そこでそれらは本章の表の第一の列と中央の列になる。表の図と同じく、$\ell+1$ は `ℓ-suc ℓ`{.Agda} を表し、矢印は含意であり、破線の枠は本書の仮定を示す。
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
<span class="factorization-label" style="left:50%;top:3.2%">Double-negation sheaves</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:3.2%">双重否定层</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:3.2%">二重否定層</span>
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
<span class="factorization-label" style="left:50%;top:18.2857%">Internal classical logic</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:18.2857%">内部经典逻辑</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:18.2857%">内部古典論理</span>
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
<span class="factorization-label" style="left:26.9737%;top:26.0571%">同一等级</span>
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
<span class="factorization-label" style="left:50%;top:43.4286%">Resizing principles</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:43.4286%">降级原理</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:43.4286%">リサイズ原理</span>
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
<span class="factorization-label" style="left:50%;top:1.9934%">Double-negation sheaves</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:1.9934%">双重否定层</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:1.9934%">二重否定層</span>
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
<span class="factorization-label" style="left:50%;top:16.4452%">Internal classical logic</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:16.4452%">内部经典逻辑</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:16.4452%">内部古典論理</span>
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
<span class="factorization-label" style="left:50%;top:22.799%">同一等级</span>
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
<span class="factorization-label" style="left:50%;top:49.3355%">Resizing principles</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:49.3355%">降级原理</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:49.3355%">リサイズ原理</span>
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
