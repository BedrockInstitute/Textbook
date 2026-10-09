```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module Base.Resizing where
```

<!--en-->
# Resizing
<!--zh-->
# 降级
<!--ja-->
# リサイズ
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isPropIsNull; isSheaf; glueSheaf; glueSheaf-β; sepSheaf
        ; hProp♯; hProp♯≡; isSetHProp♯; isSheafHProp♯; glueHProp♯; glueHProp♯-β; sepHProp♯
        ; Ω♯⁺; Ω♯; ⟨_⟩♯; Ω♯≡; Ω♯⁺≡; ↑⁺; null⊤; null⊥; null¬; decProp; irrefutableDec )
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
We express this connection using the type equivalence `A ≃ B`{.Agda} introduced in the foundational vocabulary. It can relate types in different universes while preserving their elements and paths. There are two distinct size requirements: finding a representative for each proposition, and finding one type that represents an entire proposition universe. Both arise for all propositions, and again for the null propositions of the preceding chapter, whose truth values `Ω♯⁺ ℓ`{.Agda} sit one level above the irrefutable hypotheses that test them. The preceding chapter leaves two questions about these truth values:

- Does every truth value of `Ω♯⁺ ℓ`{.Agda} have an equivalent copy among the small truth values `Ω♯ ℓ`{.Agda}?
- Is there a type at level `ℓ`{.Agda} equivalent to `Ω♯⁺ ℓ`{.Agda}?

We define the size of a proposition and of a type, state the resizing principles for all propositions, for null propositions and for the stable propositions one level up, and prove that each principle for a whole universe splits into a pointwise half and the smallness of the universe one level down. The null and the stable principles are compared through the order in which sheafifying and lifting are applied, and excluded middle and its weak form take their places on the resulting map as the statements that a type of truth values is the two-element type.
<!--zh-->
我们用基础词汇中介绍的类型等价 `A ≃ B`{.Agda} 表达这种联系。它允许两个类型位于不同宇宙，同时保留其中的元素与路径。尺寸要求有两种：逐个为命题寻找代表，以及用一个类型呈现整个命题宇宙。两种要求既针对所有命题提出，也针对上一章的零化命题再次提出；后者的真值 `Ω♯⁺ ℓ`{.Agda} 比检验它们的不可反驳假设高一个等级。上一章就这些真值留下两个问题：

- `Ω♯⁺ ℓ`{.Agda} 的每个真值是否都在小真值 `Ω♯ ℓ`{.Agda} 中有等价的副本？
- 是否有等级 `ℓ`{.Agda} 上的类型与 `Ω♯⁺ ℓ`{.Agda} 等价？

我们定义命题与类型的尺寸，分别对所有命题、零化命题以及高一级的稳定命题陈述降级原理，并证明关于整个宇宙的每条原理都分解为逐点的一半，以及低一级的宇宙是小的这一半。零化命题与稳定命题的原理经由层化与升级的先后顺序相比较；排中律及其弱形式则作为「某个真值类型就是二元类型」的陈述，在由此得到的全图中各得其位。
<!--ja-->
この結び付きには、基礎語彙で導入した型同値 `A ≃ B`{.Agda} を使う。これは、異なる宇宙の型を、その要素とパスを保ちながら結び付けられる。大きさの要求は二つある。各命題の代表を個別に求めることと、命題の宇宙全体を一つの型で提示することである。どちらの要求も、すべての命題について現れ、前章の零化命題についてもう一度現れる。後者の真理値 `Ω♯⁺ ℓ`{.Agda} は、それを検査する反論不能な仮定より一つ上のレベルにある。前章はこれらの真理値について二つの問いを残している。

- `Ω♯⁺ ℓ`{.Agda} の各真理値は、小さな真理値 `Ω♯ ℓ`{.Agda} の中に同値な複製をもつか。
- `Ω♯⁺ ℓ`{.Agda} と同値なレベル `ℓ`{.Agda} の型はあるか。

命題と型の大きさを定義し、すべての命題、零化命題、一つ上のレベルの安定な命題のそれぞれについてリサイズの原理を述べ、宇宙全体についての各原理が、各点の半分と、一つ下の宇宙が小さいという半分とに分かれることを証明する。零化命題と安定な命題の原理は、層化と持ち上げを施す順序を通して比較される。排中律とその弱い形は、ある真理値の型が二元型であるという主張として、こうして得られる全体図の中に位置づけられる。
<!--/-->

<!--en-->
## Size

Given `P : hProp ℓ₁`{.Agda}, Agda does not let us change the level at which `P`{.Agda} lives. What we can ask for is another proposition `Q : hProp ℓ₂`{.Agda} whose underlying type is connected to that of `P`{.Agda} by a [type equivalence]{.term-ref #type-equivalence}.

**Definition** (`hasSize`{.Agda}) We read `hasSize ℓ₂ P`{.Agda} as saying that `P`{.Agda} has size `ℓ₂`{.Agda}, and define it as the dependent pair below. Its first component chooses `Q`{.Agda}, and its second component gives the type equivalence showing that `Q`{.Agda} has exactly the truth content of `P`{.Agda}.
<!--zh-->
## 尺寸

给定 `P : hProp ℓ₁`{.Agda}，Agda 不允许我们直接改变 `P`{.Agda} 所在的等级；能够提出的要求，是在目标等级找到另一个命题 `Q : hProp ℓ₂`{.Agda}，使二者的底层类型[类型等价]{.term-ref #type-equivalence}。

**定义** (`hasSize`{.Agda}) 我们把「`P`{.Agda} 具有尺寸 `ℓ₂`{.Agda}」记作 `hasSize ℓ₂ P`{.Agda}，并将其定义为以下依值对：第一分量选出 `Q`{.Agda}，第二分量给出[类型等价]{.term-ref #type-equivalence}，表明 `Q`{.Agda} 与 `P`{.Agda} 具有完全相同的真值内容。
<!--ja-->
## サイズ

`P : hProp ℓ₁`{.Agda} が与えられても、Agda では `P`{.Agda} の属するレベルを直接変更できない。代わりに、目標レベルの別の命題 `Q : hProp ℓ₂`{.Agda} を見つけ、その基礎型が `P`{.Agda} の基礎型と[型同値]{.term-ref #type-equivalence}であることを要求できる。

**定義** (`hasSize`{.Agda}) ここでは「`P`{.Agda} はサイズ `ℓ₂`{.Agda} をもつ」を `hasSize ℓ₂ P`{.Agda} と表し、次の依存対として定義する。第一成分は `Q`{.Agda} を選び、第二成分は `Q`{.Agda} と `P`{.Agda} の真理内容が完全に一致することを示す[型同値]{.term-ref #type-equivalence}を与える。
<!--/-->

```agda
hasSize : ∀ {ℓ₁} (ℓ₂ : Level) → hProp ℓ₁ → Type (ℓ-max ℓ₁ (ℓ-suc ℓ₂))
hasSize ℓ₂ P = Σ[ Q ∶ hProp ℓ₂ ] (⟨ P ⟩ ≃ ⟨ Q ⟩)
```

<!--en-->
Neither level has to be larger than the other. In the applications below `ℓ₁`{.Agda} is usually the model's truth-value level and `ℓ₂`{.Agda} its indexing level, but the definition itself allows any two levels. When `ℓ₂`{.Agda} is at least `ℓ₁`{.Agda} it holds trivially, by lifting the proposition, so its content lies in the downward direction; this book uses it only from `ℓ-suc ℓ`{.Agda} down to `ℓ`{.Agda}.
<!--zh-->
这里不要求两个等级有大小顺序。在后面的应用中，`ℓ₁`{.Agda} 通常是模型真值所在的等级，`ℓ₂`{.Agda} 是索引所在的等级；但定义本身允许任意两个等级。当 `ℓ₂`{.Agda} 不低于 `ℓ₁`{.Agda} 时，把命题提升过去即可，它平凡成立，所以它的实质内容在于向下的方向；本书只把它从 `ℓ-suc ℓ`{.Agda} 用到 `ℓ`{.Agda}。
<!--ja-->
二つのレベルの大小関係は仮定しない。後の応用では通常、`ℓ₁`{.Agda} はモデルの真理値のレベル、`ℓ₂`{.Agda} は添字のレベルであるが、定義そのものは任意の二つのレベルに適用できる。`ℓ₂`{.Agda} が `ℓ₁`{.Agda} 以上であれば、命題を持ち上げるだけで自明に成り立つので、その実質は下向きの方向にある。本書はこれを `ℓ-suc ℓ`{.Agda} から `ℓ`{.Agda} への方向にだけ使う。
<!--/-->

<!--en-->
**Lemma** (`isPropHasSize`{.Agda}) A proposition has at most one copy at a given level. Two copies imply each other through the original, so `⇔toPath`{.Agda} identifies them; the equivalences need no comparison, since equivalences between propositions form a proposition (`isOfHLevel≃`{.Agda}).
<!--zh-->
**引理** (`isPropHasSize`{.Agda}) 一个命题在给定等级上至多有一个副本。两个副本经由原命题互相蕴涵，所以 `⇔toPath`{.Agda} 把它们等同起来；等价无需比较，因为命题之间的等价构成命题 (`isOfHLevel≃`{.Agda})。
<!--ja-->
**補題** (`isPropHasSize`{.Agda}) 命題は、与えられたレベルに高々一つの複製しかもたない。二つの複製は元の命題を通して互いに他を含意するので、`⇔toPath`{.Agda} がそれらを同一視する。命題の間の同値は命題をなす (`isOfHLevel≃`{.Agda}) ので、同値を比べる必要はない。
<!--/-->

```agda
open import Cubical.Foundations.HLevels using ( isOfHLevel≃ )

isPropHasSize : ∀ {ℓ₁} (ℓ₂ : Level) (A : hProp ℓ₁) → isProp (hasSize ℓ₂ A)
isPropHasSize ℓ₂ A (Q , e) (Q' , e') =
  Σ≡Prop (λ R → isOfHLevel≃ 1 ⟨ A ⟩isProp ⟨ R ⟩isProp)
         (⇔toPath (λ q → equivFun e' (invEq e q)) (λ q' → equivFun e (invEq e' q')))
```

<!--en-->
The second size requirement concerns a whole type rather than a single proposition. The universes of propositions below are types one level above their members, and the question is whether they have a copy one level down.

**Definition** (`isEssSmall`{.Agda}) A type at level `ℓ-suc ℓ`{.Agda} is essentially small when it is equivalent to a type at level `ℓ`{.Agda}.
<!--zh-->
第二种尺寸要求涉及整个类型，而不是单个命题。下面的命题宇宙都是比其成员高一个等级的类型，问题在于它们在低一级是否有副本。

**定义** (`isEssSmall`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上的类型若等价于等级 `ℓ`{.Agda} 上的类型，就称它本质上是小的。
<!--ja-->
第二の大きさの要求は、一つの命題ではなく型全体にかかわる。以下の命題の宇宙はどれもその成員より一つ上のレベルの型であり、問題はそれらが一つ下のレベルに複製をもつかどうかである。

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
**補題** (`isPropIsEssSmall`{.Agda}) 本質的に小さいことは命題である。二つの小さな複製は `A`{.Agda} を通して同値である。一価性がその同値をパスに変え、`ua→`{.Agda} は `A`{.Agda} への二つの同値がそのパスに沿って一致することを示す。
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
## Resizing all propositions

We first ask for both sizes for every proposition.

**Definition** (`PropResizing`{.Agda}) We read `PropResizing ℓ`{.Agda} as saying that propositions at level `ℓ-suc ℓ`{.Agda} can be resized to level `ℓ`{.Agda}, and define it as the dependent function below. For each `P : hProp (ℓ-suc ℓ)`{.Agda}, it returns a witness that `P`{.Agda} has size `ℓ`{.Agda}. This is [propositional resizing]{.term-intro #propositional-resizing}: it replaces a proposition by a type-equivalent representative at the target level, rather than changing the universe annotation of the original proposition.
<!--zh-->
## 所有命题的降级

我们先对所有命题提出这两种尺寸要求。

**定义** (`PropResizing`{.Agda}) 我们把「等级 `ℓ-suc ℓ`{.Agda} 的命题可降级到等级 `ℓ`{.Agda}」记作 `PropResizing ℓ`{.Agda}，并将其定义为以下[依值函数]{.term-ref #dependent-function}：对每个 `P : hProp (ℓ-suc ℓ)`{.Agda}，它返回「`P`{.Agda} 具有尺寸 `ℓ`{.Agda}」的见证。这就是[命题降级]{.term-intro #propositional-resizing}：它用目标等级中的[类型等价]{.term-ref #type-equivalence}代表替换原命题，而不是修改原命题的宇宙标注。
<!--ja-->
## すべての命題のリサイズ

まず、すべての命題について二つの大きさを求める。

**定義** (`PropResizing`{.Agda}) ここでは「レベル `ℓ-suc ℓ`{.Agda} の命題をレベル `ℓ`{.Agda} へリサイズできる」を `PropResizing ℓ`{.Agda} と表し、次の依存関数として定義する。各 `P : hProp (ℓ-suc ℓ)`{.Agda} に対して、「`P`{.Agda} はサイズ `ℓ`{.Agda} をもつ」ことの証拠を返す。これが[命題リサイズ]{.term-intro #propositional-resizing}である。元の命題の宇宙注釈を変更するのではなく、目標レベルにある[型同値]{.term-ref #type-equivalence}な代表で置き換える。
<!--/-->

```agda
PropResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
PropResizing ℓ = (P : hProp (ℓ-suc ℓ)) → hasSize ℓ P
```

<!--en-->
**Definition** (`Ω⁺Resizing`{.Agda}) We read `Ω⁺Resizing ℓ`{.Agda} as saying that the proposition universe `hProp (ℓ-suc ℓ)`{.Agda} has size `ℓ`{.Agda}, and define it as the dependent pair below. Its first component chooses a type `Ω : Type ℓ`{.Agda}; its second gives a [type equivalence]{.term-ref #type-equivalence} `hProp (ℓ-suc ℓ) ≃ Ω`{.Agda}. Thus every proposition at `ℓ-suc ℓ`{.Agda} has a code in `Ω`{.Agda}, and every element of `Ω`{.Agda} decodes to such a proposition. We call this [Ω⁺-resizing]{.term-intro #proposition-universe-resizing}.
<!--zh-->
**定义** (`Ω⁺Resizing`{.Agda}) 我们把「命题宇宙 `hProp (ℓ-suc ℓ)`{.Agda} 具有尺寸 `ℓ`{.Agda}」记作 `Ω⁺Resizing ℓ`{.Agda}，并将其定义为以下依值对：第一分量给出类型 `Ω : Type ℓ`{.Agda}，第二分量给出[类型等价]{.term-ref #type-equivalence} `hProp (ℓ-suc ℓ) ≃ Ω`{.Agda}。因此，等级 `ℓ-suc ℓ`{.Agda} 的每个命题都在 `Ω`{.Agda} 中有编码，而 `Ω`{.Agda} 的每个元素也都解码为该等级的命题。我们称之为 [Ω⁺ 降级]{.term-intro #proposition-universe-resizing}。
<!--ja-->
**定義** (`Ω⁺Resizing`{.Agda}) ここでは「命題宇宙 `hProp (ℓ-suc ℓ)`{.Agda} はサイズ `ℓ`{.Agda} をもつ」を `Ω⁺Resizing ℓ`{.Agda} と表し、次の依存対として定義する。第一成分は型 `Ω : Type ℓ`{.Agda} を与え、第二成分は[型同値]{.term-ref #type-equivalence} `hProp (ℓ-suc ℓ) ≃ Ω`{.Agda} を与える。したがって、レベル `ℓ-suc ℓ`{.Agda} の各命題は `Ω`{.Agda} に符号をもち、`Ω`{.Agda} の各要素はそのレベルの命題へ復号される。これを [Ω⁺ リサイズ]{.term-intro #proposition-universe-resizing}と呼ぶ。
<!--/-->

```agda
Ω⁺Resizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
Ω⁺Resizing ℓ = Σ[ Ω ∶ Type ℓ ] (hProp (ℓ-suc ℓ) ≃ Ω)
```


<figure class="book-diagram type-comparison resizing-comparison" id="fig-resizing-comparison" aria-describedby="fig-resizing-comparison-caption">
<section class="diagram-panel resizing-case">
<!--en-->
<p class="type-comparison-title"><strong>propositional resizing</strong></p>
<!--zh-->
<p class="type-comparison-title"><strong>命题降级</strong></p>
<!--ja-->
<p class="type-comparison-title"><strong>命題リサイズ</strong></p>
<!--/-->
<!--en-->
<p class="resizing-note">Propositional resizing replaces each proposition by a type-equivalent representative one universe level down.</p>
<!--zh-->
<p class="resizing-note">命题降级为每个命题在低一个宇宙等级中选取一个类型等价的代表。</p>
<!--ja-->
<p class="resizing-note">命題リサイズは、各命題を一つ下の宇宙レベルにある型同値な代表で置き換える。</p>
<!--/-->

$$r : \operatorname{PropResizing}\,\ell$$

<div class="resizing-scene">
<div class="resizing-label">

$$P_i : \operatorname{hProp}\,(\ell+1)$$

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

$$r(P_i) = (Q_i,e_i)$$

</section>
<section class="diagram-panel resizing-case">
<!--en-->
<p class="type-comparison-title"><strong>Ω⁺-resizing</strong></p>
<!--zh-->
<p class="type-comparison-title"><strong>Ω⁺ 降级</strong></p>
<!--ja-->
<p class="type-comparison-title"><strong>Ω⁺ リサイズ</strong></p>
<!--/-->
<!--en-->
<p class="resizing-note">Ω⁺-resizing presents an entire proposition universe by a type one universe level down.</p>
<!--zh-->
<p class="resizing-note">Ω⁺ 降级用低一个宇宙等级中的一个类型呈现整个命题宇宙。</p>
<!--ja-->
<p class="resizing-note">Ω⁺ リサイズは、命題宇宙全体を一つ下の宇宙レベルの型で提示する。</p>
<!--/-->

$$(\Omega,e) : \Omega^{+}\operatorname{Resizing}\,\ell$$

<div class="resizing-scene resizing-whole">
<div class="diagram-space resizing-universe">

$$\operatorname{hProp}\,(\ell+1)$$

<div class="resizing-points">
<div class="resizing-point">

$$P_1$$

</div>
<div class="resizing-point">

$$P_2$$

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

$$c_i = \operatorname{equivFun}\,e\,P_i : \Omega$$

</section>
<figcaption id="fig-resizing-comparison-caption">
<!--en-->
Resizing each proposition and resizing the whole proposition universe ask for different data
<!--zh-->
逐个命题降级与整个命题宇宙的降级，要求的是不同的数据
<!--ja-->
個々の命題のリサイズと命題宇宙全体のリサイズは、異なるデータを要求する
<!--/-->
</figcaption>
</figure>

<!--en-->
Next we prove that Ω⁺-resizing implies propositional resizing. The construction works for any two levels `ℓ₁`{.Agda} and `ℓ₂`{.Agda}. Suppose we are given `Ω : Type ℓ₂`{.Agda} and an equivalence `e : hProp ℓ₁ ≃ Ω`{.Agda}. This equivalence gives each proposition a code in `Ω`{.Agda}; we still need to turn that code into a proposition at level `ℓ₂`{.Agda} and prove it equivalent to the original.

In an ordinary mathematical proof, we might fix `Ω`{.Agda} and `e`{.Agda} for the argument and carry out several constructions under these shared assumptions. Agda expresses the same arrangement with the parameterized submodule `CodedTruth`{.Agda}: its declaration lists the common data, which its definitions can use without repeating the parameters. When the main theorem receives a particular `(Ω , e)`{.Agda}, it uses those constructions. `private`{.Agda} only makes the module an internal proof aid; it adds no mathematical assumption.
<!--zh-->
接下来证明：Ω⁺ 降级蕴含命题降级。这一构造对任意两个等级 `ℓ₁`{.Agda} 与 `ℓ₂`{.Agda} 都适用。假设给定 `Ω : Type ℓ₂`{.Agda} 和等价 `e : hProp ℓ₁ ≃ Ω`{.Agda}。等价使每个命题都有 `Ω`{.Agda} 中的编码；我们还需要从这个编码构造等级 `ℓ₂`{.Agda} 的命题，并证明它与原命题等价。

通常的数学证明会先说「以下固定 `Ω`{.Agda} 和 `e`{.Agda}」，再在这两个共同前提下完成一系列构造。Agda 用带参数的子模块 `CodedTruth`{.Agda} 表达同样的安排：模块声明列出共同前提，里面的定义都可以直接使用它们，不必反复写出参数。证明最后收到具体的 `(Ω , e)`{.Agda} 时，再取用这一组构造。`private`{.Agda} 只表示这个模块是本章内部的辅助工具，并未增加数学假设。
<!--ja-->
次に、Ω⁺ リサイズから命題リサイズが従うことを証明する。この構成は任意の二つのレベル `ℓ₁`{.Agda}、`ℓ₂`{.Agda} について成り立つ。`Ω : Type ℓ₂`{.Agda} と同値 `e : hProp ℓ₁ ≃ Ω`{.Agda} が与えられたとする。この同値によって各命題は `Ω`{.Agda} に符号をもつが、その符号からレベル `ℓ₂`{.Agda} の命題を構成し、元の命題との同値を示す必要がある。

通常の数学の証明なら、「以下、`Ω`{.Agda} と `e`{.Agda} を固定する」と述べ、この共通の仮定のもとでいくつかの構成を行う。Agda では、引数を持つ部分モジュール `CodedTruth`{.Agda} が同じ役割を果たす。モジュール宣言に共通のデータを並べておけば、内部の定義は毎回引数を書き直さずにそれらを使える。最後に主定理へ具体的な `(Ω , e)`{.Agda} が与えられたとき、これらの構成を呼び出す。`private`{.Agda} はこのモジュールを本章内の補助的な道具に限るだけで、新しい数学的仮定を加えない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module CodedTruth {ℓ₁ ℓ₂} (Ω : Type ℓ₂) (e : hProp ℓ₁ ≃ Ω) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Name the forward map of `e`{.Agda} by `c`{.Agda}. Then `c P`{.Agda} is the code of `P`{.Agda} in `Ω`{.Agda}.
<!--zh-->
把 `e`{.Agda} 的正向映射命名为 `c`{.Agda}。于是 `c P`{.Agda} 是 `P`{.Agda} 在 `Ω`{.Agda} 中的编码。
<!--ja-->
`e`{.Agda} の順写像を `c`{.Agda} と名付ける。すると `c P`{.Agda} が `Ω`{.Agda} における `P`{.Agda} の符号になる。
<!--/-->

```agda
  c : hProp ℓ₁ → Ω
  c = equivFun e
```

<!--en-->
**Construction** (`codedTruth`{.Agda}) The code `c P`{.Agda} is a point of `Ω`{.Agda}. To obtain a proposition, ask whether it equals the code of truth: `c ⊤ ≡ c P`{.Agda}. This path type lies at level `ℓ₂`{.Agda}. It is a proposition because `e`{.Agda} transfers the h-set structure of `hProp ℓ₁`{.Agda} to `Ω`{.Agda}. We take it as the representative of `P`{.Agda}; the isomorphism below verifies that it has the same truth content.
<!--zh-->
**构造** (`codedTruth`{.Agda}) 编码 `c P`{.Agda} 是 `Ω`{.Agda} 中的一个点。要得到命题，就问它是否等于真命题的编码：`c ⊤ ≡ c P`{.Agda}。这个路径类型位于等级 `ℓ₂`{.Agda}；`e`{.Agda} 把 `hProp ℓ₁`{.Agda} 的 h-集合结构搬运到 `Ω`{.Agda}，保证它是命题。我们取它作为 `P`{.Agda} 的代表，下面的同构将证明二者具有相同的真值内容。
<!--ja-->
**構成** (`codedTruth`{.Agda}) 符号 `c P`{.Agda} は `Ω`{.Agda} の一点である。命題を得るには、それが真の命題の符号と等しいかを問えばよい：`c ⊤ ≡ c P`{.Agda}。このパス型はレベル `ℓ₂`{.Agda} に属する。`e`{.Agda} が `hProp ℓ₁`{.Agda} の h-集合構造を `Ω`{.Agda} へ運ぶので、これは命題である。これを `P`{.Agda} の代表とし、以下の同型によって真理内容が等しいことを確かめる。
<!--/-->

```agda
  codedTruth : hProp ℓ₁ → hProp ℓ₂
  codedTruth P = (c ⊤ ≡ c P) , isOfHLevelRespectEquiv 2 e isSetHProp _ _
```


<!--en-->
The band in `Ω`{.Agda} depicts paths with endpoints `c(⊤)`{.Agda} and `c(P)`{.Agda}. Click it to unfold the path family into the second type space, with whole paths represented as points. The illustrated `q`{.Agda} and `r`{.Agda} presuppose that `P`{.Agda} has a proof; the equivalence with `⟨ P ⟩`{.Agda} holds without this assumption.
<!--zh-->
`Ω`{.Agda} 中的带状区域示意端点为 `c(⊤)`{.Agda}、`c(P)`{.Agda} 的路径族。点击它，路径族展开成第二个类型空间，整条路径改画成其中的点。图中的 `q`{.Agda}、`r`{.Agda} 以 `P`{.Agda} 有证明为前提；与 `⟨ P ⟩`{.Agda} 的类型等价本身不需要这个假设。
<!--ja-->
`Ω`{.Agda} の帯状領域は、端点を `c(⊤)`{.Agda}、`c(P)`{.Agda} とするパスの族を表す。クリックすると、この族が第二の型の空間へ広がり、パス全体がその点として描かれる。図の `q`{.Agda}、`r`{.Agda} は `P`{.Agda} の証明を前提とするが、`⟨ P ⟩`{.Agda} との型同値そのものにはこの仮定は不要である。
<!--/-->

<figure class="book-diagram type-comparison path-figure" id="fig-coded-truth" aria-describedby="fig-coded-truth-caption">
<div class="coded-truth-proof-scene">
<div class="diagram-space coded-truth-proof">

$$\langle P\rangle$$

<div class="coded-truth-universe">

$$: \operatorname{Type}_{\ell_1}$$

</div>
<div class="path-stage" style="aspect-ratio:200/140">
<svg viewBox="0 0 200 140" aria-hidden="true" focusable="false">
<circle class="diagram-point" cx="100" cy="70" r="4"/>
</svg>
<span class="path-label" style="left:50%;top:75%">$p$</span>
</div>
</div>
<div class="coded-truth-equivalence">$\simeq$</div>
<div class="diagram-space coded-truth-proof coded-truth-proof-target">

$$\langle\operatorname{codedTruth}\,P\rangle$$

<div class="coded-truth-universe">

$$: \operatorname{Type}_{\ell_2}$$

</div>
<div class="path-stage" style="aspect-ratio:200/140">
<svg viewBox="0 0 200 140" aria-hidden="true" focusable="false">
<circle class="diagram-point coded-truth-target coded-truth-target-q" cx="65" cy="70" r="4"/>
<circle class="diagram-point coded-truth-target coded-truth-target-r" cx="135" cy="70" r="4"/>
</svg>
<span class="path-label coded-truth-target" style="left:32.5%;top:75%">$q$</span>
<span class="path-label coded-truth-target" style="left:67.5%;top:75%">$r$</span>
</div>
</div>
<div class="coded-truth-detail-link">
<svg class="coded-truth-detail-horizontal" viewBox="0 0 90 30" aria-hidden="true" focusable="false">
<path class="diagram-guide" d="M0 15 L90 15"/>
</svg>
<svg class="coded-truth-detail-vertical" viewBox="0 0 30 50" aria-hidden="true" focusable="false">
<path class="diagram-guide" d="M15 0 L15 50"/>
</svg>
</div>
<div class="diagram-space coded-truth-expanded">

$$\Omega$$

<div class="coded-truth-universe">

$$: \operatorname{Type}_{\ell_2}$$

</div>
<div class="path-stage coded-truth-trigger" style="aspect-ratio:410/200">
<svg viewBox="0 0 410 200" aria-hidden="true" focusable="false">
<path class="diagram-path-space coded-truth-source-region" d="M100 95 Q205 0 310 95 Q205 190 100 95 Z"/>
<path class="diagram-path" d="M100 95 Q205 0 310 95"/>
<path class="diagram-path" d="M100 95 Q205 190 310 95"/>
<circle class="diagram-point" cx="100" cy="95" r="4"/>
<circle class="diagram-point" cx="310" cy="95" r="4"/>
<g class="coded-truth-moving-space">
<path class="diagram-path-space coded-truth-region-copy" d="M100 95 Q205 0 310 95 Q205 190 100 95 Z"/>
<g class="coded-truth-path-copy-q">
<path class="diagram-path" d="M100 95 Q205 0 310 95"/>
<circle class="diagram-point" cx="100" cy="95" r="4"/>
<circle class="diagram-point" cx="310" cy="95" r="4"/>
</g>
<g class="coded-truth-path-copy-r">
<path class="diagram-path" d="M100 95 Q205 190 310 95"/>
<circle class="diagram-point" cx="100" cy="95" r="4"/>
<circle class="diagram-point" cx="310" cy="95" r="4"/>
</g>
</g>
</svg>
<span class="path-label" style="left:50%;top:10%">$q$</span>
<span class="path-label coded-truth-region-label" style="left:50%;top:47.5%">$\langle\operatorname{codedTruth}\,P\rangle$</span>
<span class="path-label" style="left:50%;top:81%">$r$</span>
<span class="path-label" style="left:10.98%;top:47.5%">$c(\top)$</span>
<span class="path-label" style="left:89.02%;top:47.5%">$c(P)$</span>
</div>
</div>
</div>
<figcaption id="fig-coded-truth-caption">
<!--en-->
A point in `⟨ codedTruth P ⟩`{.Agda} is a whole path in `Ω`{.Agda}: `⟨ codedTruth P ⟩ = (c(⊤) ≡ c(P))`{.Agda}. The two proof types are equivalent, at levels `ℓ₁`{.Agda} and `ℓ₂`{.Agda} respectively
<!--zh-->
`⟨ codedTruth P ⟩`{.Agda} 中的一个点，就是 `Ω`{.Agda} 中的一整条路径：`⟨ codedTruth P ⟩ = (c(⊤) ≡ c(P))`{.Agda}。两个证明类型分别位于等级 `ℓ₁`{.Agda} 和 `ℓ₂`{.Agda}，彼此类型等价
<!--ja-->
`⟨ codedTruth P ⟩`{.Agda} の一点は、`Ω`{.Agda} の一本のパスそのものである：`⟨ codedTruth P ⟩ = (c(⊤) ≡ c(P))`{.Agda}。二つの証明の型はそれぞれレベル `ℓ₁`{.Agda} と `ℓ₂`{.Agda} に属し、互いに型同値である
<!--/-->
</figcaption>
</figure>

<!--en-->
**Lemma** (`codedTruthIso`{.Agda}) The underlying type of `P`{.Agda} is isomorphic to the underlying type of `codedTruth P`{.Agda}. Thus the representative constructed above really has the same truth content as `P`{.Agda}.
<!--zh-->
**引理** (`codedTruthIso`{.Agda}) `P`{.Agda} 的底层类型与 `codedTruth P`{.Agda} 的底层类型同构。因此，上面构造的代表确实与 `P`{.Agda} 具有相同的真值内容。
<!--ja-->
**補題** (`codedTruthIso`{.Agda}) `P`{.Agda} の基礎型は `codedTruth P`{.Agda} の基礎型と同型である。したがって、上で構成した代表は確かに `P`{.Agda} と同じ真理内容をもつ。
<!--/-->

```agda
  codedTruthIso : (P : hProp ℓ₁) → Iso ⟨ P ⟩ ⟨ codedTruth P ⟩
```

<!--en-->
**Proof** We construct the two maps `to`{.Agda} and `from`{.Agda}, then assemble them with `iso`{.Agda}. The source `⟨ P ⟩`{.Agda} and target `⟨ codedTruth P ⟩`{.Agda} are both propositions, so their propositionhood proves the two round-trip laws once the maps have been given. Where a map must return an inhabitant of truth, we write its unique inhabitant `tt*`{.Agda} explicitly.
<!--zh-->
**证明** 我们构造两个方向的映射 `to`{.Agda} 和 `from`{.Agda}，再用 `iso`{.Agda} 把它们组装起来。源 `⟨ P ⟩`{.Agda} 和目标 `⟨ codedTruth P ⟩`{.Agda} 都是命题，因此给出两个映射之后，两端的命题性便可直接证明两条往返律。映射需要返回真命题的元素时，我们显式写出其唯一元素 `tt*`{.Agda}。
<!--ja-->
**証明** 二方向の写像 `to`{.Agda} と `from`{.Agda} を構成し、`iso`{.Agda} でまとめる。始域 `⟨ P ⟩`{.Agda} と終域 `⟨ codedTruth P ⟩`{.Agda} はどちらも命題なので、二つの写像を与えれば、両端の命題性が二つの往復則を直接証明する。写像が真の命題の要素を返す箇所では、その唯一の要素 `tt*`{.Agda} を明示する。
<!--/-->

```agda
  codedTruthIso P = iso to from (λ q → ⟨ codedTruth P ⟩isProp _ q) (λ p → ⟨ P ⟩isProp _ p)
    where
```

<!--en-->
It remains to construct the two maps.

- For `to`{.Agda}, a proof `p : ⟨ P ⟩`{.Agda} makes `⊤`{.Agda} and `P`{.Agda} logically equivalent. Propositional extensionality gives `⊤ ≡ P`{.Agda}; applying `cong c`{.Agda} yields `c ⊤ ≡ c P`{.Agda}, a proof of `codedTruth P`{.Agda}.
<!--zh-->
现在构造两个方向的映射。

- 对于 `to`{.Agda}，证明 `p : ⟨ P ⟩`{.Agda} 使 `⊤`{.Agda} 与 `P`{.Agda} 逻辑等价。命题外延性给出路径 `⊤ ≡ P`{.Agda}，再用 `cong c`{.Agda} 得到 `c ⊤ ≡ c P`{.Agda}，即 `codedTruth P`{.Agda} 的证明。
<!--ja-->
あとは二方向の写像を構成する。

- `to`{.Agda} では、証明 `p : ⟨ P ⟩`{.Agda} によって `⊤`{.Agda} と `P`{.Agda} が論理的同値になる。命題外延性からパス `⊤ ≡ P`{.Agda} を得て、`cong c`{.Agda} によって `c ⊤ ≡ c P`{.Agda}、すなわち `codedTruth P`{.Agda} の証明を得る。
<!--/-->

```agda
    to : ⟨ P ⟩ → ⟨ codedTruth P ⟩
    to p = cong c (⇔toPath (λ _ → p) (λ _ → tt*))
```

<!--en-->
- For `from`{.Agda}, start with `q : c ⊤ ≡ c P`{.Agda}. The equivalence `congEquiv e`{.Agda} identifies paths between propositions with paths between their codes. Its inverse `invEq (congEquiv e)`{.Agda} recovers `⊤ ≡ P`{.Agda}; transporting `tt*`{.Agda} along this path with `subst ⟨_⟩`{.Agda} gives a proof of `P`{.Agda}.
<!--zh-->
- 对于 `from`{.Agda}，从 `q : c ⊤ ≡ c P`{.Agda} 出发。类型等价 `congEquiv e`{.Agda} 联系命题之间的路径与编码之间的路径；其逆映射 `invEq (congEquiv e)`{.Agda} 还原出 `⊤ ≡ P`{.Agda}，再用 `subst ⟨_⟩`{.Agda} 沿该路径搬运 `tt*`{.Agda}，便得到 `P`{.Agda} 的证明。
<!--ja-->
- `from`{.Agda} では、`q : c ⊤ ≡ c P`{.Agda} から出発する。型同値 `congEquiv e`{.Agda} は命題間のパスと符号間のパスを結ぶ。その逆写像 `invEq (congEquiv e)`{.Agda} によって `⊤ ≡ P`{.Agda} を復元し、`subst ⟨_⟩`{.Agda} でこのパスに沿って `tt*`{.Agda} を輸送すれば、`P`{.Agda} の証明が得られる。
<!--/-->

```agda
    from : ⟨ codedTruth P ⟩ → ⟨ P ⟩
    from q = subst ⟨_⟩ (invEq (congEquiv e) q) tt*
```


</div>
</details>

<!--en-->
**Theorem** (`Ω⁺Resizing→PropResizing`{.Agda}) Ω⁺-resizing implies propositional resizing.

**Proof** Given `(Ω , e)`{.Agda}, the preceding module, taken at `ℓ₁ = ℓ-suc ℓ`{.Agda} and `ℓ₂ = ℓ`{.Agda}, supplies `codedTruth P`{.Agda} at level `ℓ`{.Agda} for each `P : hProp (ℓ-suc ℓ)`{.Agda}. Convert `codedTruthIso P`{.Agda} to an equivalence with `isoToEquiv`{.Agda}; the pair is precisely `hasSize ℓ P`{.Agda}.
<!--zh-->
**定理** (`Ω⁺Resizing→PropResizing`{.Agda}) Ω⁺ 降级蕴含命题降级。

**证明** 给定 `(Ω , e)`{.Agda}，前面的模块取 `ℓ₁ = ℓ-suc ℓ`{.Agda}、`ℓ₂ = ℓ`{.Agda}，为每个 `P : hProp (ℓ-suc ℓ)`{.Agda} 提供位于等级 `ℓ`{.Agda} 的 `codedTruth P`{.Agda}。再用 `isoToEquiv`{.Agda} 将 `codedTruthIso P`{.Agda} 转成等价，所得依值对正是 `hasSize ℓ P`{.Agda}。
<!--ja-->
**定理** (`Ω⁺Resizing→PropResizing`{.Agda}) Ω⁺ リサイズは命題リサイズを導く。

**証明** `(Ω , e)`{.Agda} が与えられると、先のモジュールは `ℓ₁ = ℓ-suc ℓ`{.Agda}、`ℓ₂ = ℓ`{.Agda} として、各 `P : hProp (ℓ-suc ℓ)`{.Agda} に対してレベル `ℓ`{.Agda} の `codedTruth P`{.Agda} を与える。`codedTruthIso P`{.Agda} を `isoToEquiv`{.Agda} で同値に変換すれば、その対が `hasSize ℓ P`{.Agda} となる。
<!--/-->

```agda
Ω⁺Resizing→PropResizing : ∀ {ℓ} → Ω⁺Resizing ℓ → PropResizing ℓ
Ω⁺Resizing→PropResizing (Ω , e) P = codedTruth P , isoToEquiv (codedTruthIso P)
  where open CodedTruth Ω e
```

<!--en-->
Ω⁺-resizing compares the propositions one level up with a type one level down. The same comparison can be made within a single level.

**Definition** (`ΩResizing`{.Agda}) We read `ΩResizing ℓ`{.Agda} as saying that the proposition universe `hProp ℓ`{.Agda} has size `ℓ`{.Agda}: a type `Ω : Type ℓ`{.Agda} at the level of the propositions themselves, with a [type equivalence]{.term-ref #type-equivalence} `hProp ℓ ≃ Ω`{.Agda}. We call this [Ω-resizing]{.term-intro #omega-resizing}.
<!--zh-->
Ω⁺ 降级比较的是高一级的命题与低一级的类型。同样的比较也可以在同一个等级之内进行。

**定义** (`ΩResizing`{.Agda}) 我们把「命题宇宙 `hProp ℓ`{.Agda} 具有尺寸 `ℓ`{.Agda}」记作 `ΩResizing ℓ`{.Agda}：在命题自身所在的等级上有一个类型 `Ω : Type ℓ`{.Agda}，以及[类型等价]{.term-ref #type-equivalence} `hProp ℓ ≃ Ω`{.Agda}。我们称之为 [Ω 降级]{.term-intro #omega-resizing}。
<!--ja-->
Ω⁺ リサイズが比べるのは、一つ上のレベルの命題と一つ下のレベルの型である。同じ比較は一つのレベルの中でも行える。

**定義** (`ΩResizing`{.Agda}) ここでは「命題宇宙 `hProp ℓ`{.Agda} はサイズ `ℓ`{.Agda} をもつ」を `ΩResizing ℓ`{.Agda} と表す。命題そのものと同じレベルにある型 `Ω : Type ℓ`{.Agda} と、[型同値]{.term-ref #type-equivalence} `hProp ℓ ≃ Ω`{.Agda} からなる。これを [Ω リサイズ]{.term-intro #omega-resizing}と呼ぶ。
<!--/-->

```agda
ΩResizing : (ℓ : Level) → Type (ℓ-suc ℓ)
ΩResizing ℓ = Σ[ Ω ∶ Type ℓ ] (hProp ℓ ≃ Ω)
```

<!--en-->
The two universe principles differ by the passage from `hProp ℓ`{.Agda} to `hProp (ℓ-suc ℓ)`{.Agda}, and propositional resizing makes that passage an equivalence.

**Lemma** (`liftHProp≃`{.Agda}) Under propositional resizing, lifting is an equivalence from `hProp ℓ`{.Agda} to `hProp (ℓ-suc ℓ)`{.Agda}.
<!--zh-->
两条宇宙原理之间相差从 `hProp ℓ`{.Agda} 到 `hProp (ℓ-suc ℓ)`{.Agda} 的那一步，而命题降级使这一步成为等价。

**引理** (`liftHProp≃`{.Agda}) 在命题降级之下，抬升是从 `hProp ℓ`{.Agda} 到 `hProp (ℓ-suc ℓ)`{.Agda} 的等价。
<!--ja-->
二つの宇宙の原理の違いは `hProp ℓ`{.Agda} から `hProp (ℓ-suc ℓ)`{.Agda} への移行にあり、命題リサイズはその移行を同値にする。

**補題** (`liftHProp≃`{.Agda}) 命題リサイズのもとでは、持ち上げは `hProp ℓ`{.Agda} から `hProp (ℓ-suc ℓ)`{.Agda} への同値である。
<!--/-->

```agda
liftHProp≃ : ∀ {ℓ} → PropResizing ℓ → hProp ℓ ≃ hProp (ℓ-suc ℓ)
```

<!--en-->
**Proof** Let `pr`{.Agda} be given. The equivalence comes from an isomorphism with the maps `up`{.Agda} and `down`{.Agda}; both round trips `sec`{.Agda} and `ret`{.Agda} are logical equivalences, which `⇔toPath`{.Agda} turns into paths.
<!--zh-->
**证明** 给定 `pr`{.Agda}。这个等价来自一个同构，其两个映射是 `up`{.Agda} 与 `down`{.Agda}；两条往返 `sec`{.Agda} 与 `ret`{.Agda} 都是逻辑等价，`⇔toPath`{.Agda} 把它们变成路径。
<!--ja-->
**証明** `pr`{.Agda} が与えられたとする。この同値は写像 `up`{.Agda} と `down`{.Agda} からなる同型から得られる。二つの往復 `sec`{.Agda} と `ret`{.Agda} はどちらも論理的同値であり、`⇔toPath`{.Agda} がそれらをパスに変える。
<!--/-->

```agda
liftHProp≃ {ℓ} pr = isoToEquiv (iso up down sec ret)
  where
```

<!--en-->
The map `up`{.Agda} lifts the underlying type of a proposition, and `isOfHLevelLift`{.Agda} keeps the lift a proposition.
<!--zh-->
映射 `up`{.Agda} 抬升命题的底层类型，`isOfHLevelLift`{.Agda} 保证抬升后仍是命题。
<!--ja-->
写像 `up`{.Agda} は命題の基礎型を持ち上げ、`isOfHLevelLift`{.Agda} が持ち上げたものを命題に保つ。
<!--/-->

```agda
  up : hProp ℓ → hProp (ℓ-suc ℓ)
  up P = Lift {ℓ} {ℓ-suc ℓ} ⟨ P ⟩ , isOfHLevelLift 1 ⟨ P ⟩isProp
```

<!--en-->
The map `down`{.Agda} takes the small copy that `pr`{.Agda} supplies.
<!--zh-->
映射 `down`{.Agda} 取 `pr`{.Agda} 提供的小副本。
<!--ja-->
写像 `down`{.Agda} は `pr`{.Agda} が与える小さな複製をとる。
<!--/-->

```agda
  down : hProp (ℓ-suc ℓ) → hProp ℓ
  down Q = pr Q .fst
```

<!--en-->
Lifting the small copy of `Q`{.Agda} returns `Q`{.Agda}: the two imply each other through the equivalence `pr Q .snd`{.Agda}, with `lower`{.Agda} and `lift`{.Agda} on the lifted side.
<!--zh-->
抬升 `Q`{.Agda} 的小副本得回 `Q`{.Agda}：二者经由等价 `pr Q .snd`{.Agda} 互相蕴涵，抬升的一侧用 `lower`{.Agda} 与 `lift`{.Agda}。
<!--ja-->
`Q`{.Agda} の小さな複製を持ち上げると `Q`{.Agda} に戻る。両者は同値 `pr Q .snd`{.Agda} を通して互いに他を含意し、持ち上げた側では `lower`{.Agda} と `lift`{.Agda} を用いる。
<!--/-->

```agda
  sec : (Q : hProp (ℓ-suc ℓ)) → up (down Q) ≡ Q
  sec Q = ⇔toPath (λ q → invEq ((pr Q) .snd) (lower q)) (λ q → lift (equivFun ((pr Q) .snd) q))
```

<!--en-->
The small copy of the lift of `P`{.Agda} returns `P`{.Agda} in the same way, through the equivalence that `pr`{.Agda} supplies for the lift.
<!--zh-->
同样地，`P`{.Agda} 的抬升的小副本得回 `P`{.Agda}，这里用的是 `pr`{.Agda} 为该抬升提供的等价。
<!--ja-->
同じように、`P`{.Agda} の持ち上げの小さな複製は `P`{.Agda} に戻る。ここでは `pr`{.Agda} がその持ち上げに与える同値を用いる。
<!--/-->

```agda
  ret : (P : hProp ℓ) → down (up P) ≡ P
  ret P = ⇔toPath (λ q → lower (invEq (pr (up P) .snd) q)) (λ p → equivFun (pr (up P) .snd) (lift p))
```

<!--en-->
**Construction** (`Ω⁺Resizing→ΩResizing`{.Agda} `PropResizing×ΩResizing→Ω⁺Resizing`{.Agda}) Ω⁺-resizing and the pair of propositional resizing and Ω-resizing imply each other.

- `Ω⁺Resizing→ΩResizing`{.Agda} composes `liftHProp≃`{.Agda}, at the propositional resizing that `Ω⁺Resizing→PropResizing`{.Agda} derives, with the given equivalence.
- `PropResizing×ΩResizing→Ω⁺Resizing`{.Agda} composes the inverse of `liftHProp≃`{.Agda} with the given equivalence.
<!--zh-->
**构造** (`Ω⁺Resizing→ΩResizing`{.Agda} `PropResizing×ΩResizing→Ω⁺Resizing`{.Agda}) Ω⁺ 降级与「命题降级加 Ω 降级」互相蕴含。

- `Ω⁺Resizing→ΩResizing`{.Agda} 把 `Ω⁺Resizing→PropResizing`{.Agda} 导出的命题降级下的 `liftHProp≃`{.Agda} 与给定的等价复合。
- `PropResizing×ΩResizing→Ω⁺Resizing`{.Agda} 把 `liftHProp≃`{.Agda} 的逆与给定的等价复合。
<!--ja-->
**構成** (`Ω⁺Resizing→ΩResizing`{.Agda} `PropResizing×ΩResizing→Ω⁺Resizing`{.Agda}) Ω⁺ リサイズと、命題リサイズおよび Ω リサイズの組とは、互いに他を含意する。

- `Ω⁺Resizing→ΩResizing`{.Agda} は、`Ω⁺Resizing→PropResizing`{.Agda} が導く命題リサイズでの `liftHProp≃`{.Agda} と、与えられた同値を合成する。
- `PropResizing×ΩResizing→Ω⁺Resizing`{.Agda} は、`liftHProp≃`{.Agda} の逆と与えられた同値を合成する。
<!--/-->

```agda
Ω⁺Resizing→ΩResizing : ∀ {ℓ} → Ω⁺Resizing ℓ → ΩResizing ℓ
Ω⁺Resizing→ΩResizing Ω⁺r = Ω⁺r .fst , compEquiv (liftHProp≃ (Ω⁺Resizing→PropResizing Ω⁺r)) (Ω⁺r .snd)

PropResizing×ΩResizing→Ω⁺Resizing : ∀ {ℓ} → PropResizing ℓ → ΩResizing ℓ → Ω⁺Resizing ℓ
PropResizing×ΩResizing→Ω⁺Resizing pr (Ω , e) = Ω , compEquiv (invEquiv (liftHProp≃ pr)) e
```

<!--en-->
**Corollary** (`Ω⁺Resizing↔PropResizing×ΩResizing`{.Agda}) Ω⁺-resizing holds exactly when propositional resizing and Ω-resizing both hold.
<!--zh-->
**推论** (`Ω⁺Resizing↔PropResizing×ΩResizing`{.Agda}) Ω⁺ 降级成立，当且仅当命题降级与 Ω 降级都成立。
<!--ja-->
**系** (`Ω⁺Resizing↔PropResizing×ΩResizing`{.Agda}) Ω⁺ リサイズが成り立つのは、命題リサイズと Ω リサイズがともに成り立つときであり、そのときに限る。
<!--/-->

```agda
Ω⁺Resizing↔PropResizing×ΩResizing : ∀ {ℓ} → (Ω⁺Resizing ℓ → PropResizing ℓ × ΩResizing ℓ)
                                         × (PropResizing ℓ × ΩResizing ℓ → Ω⁺Resizing ℓ)
Ω⁺Resizing↔PropResizing×ΩResizing =
  (λ Ω⁺r → Ω⁺Resizing→PropResizing Ω⁺r , Ω⁺Resizing→ΩResizing Ω⁺r)
  , λ h → PropResizing×ΩResizing→Ω⁺Resizing (h .fst) (h .snd)
```

<!--en-->
## Resizing null propositions

The truth values `Ω♯⁺ ℓ`{.Agda} of the preceding chapter are the propositions at level `ℓ-suc ℓ`{.Agda} that are null for irrefutable propositions at level `ℓ`{.Agda}. The same two size requirements apply to them, asked now only of the null propositions.

**Definition** (`NullResizing`{.Agda}) [Null resizing]{.term-intro #null-resizing} at level `ℓ`{.Agda} gives every null proposition at level `ℓ-suc ℓ`{.Agda} an equivalent proposition at level `ℓ`{.Agda}. It is propositional resizing restricted to the null propositions.
<!--zh-->
## 零化命题的降级

上一章的真值 `Ω♯⁺ ℓ`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上、相对于等级 `ℓ`{.Agda} 的不可反驳命题为零化的命题。同样的两种尺寸要求也适用于它们，只是现在只对零化命题提出。

**定义** (`NullResizing`{.Agda}) 等级 `ℓ`{.Agda} 上的[零化命题降级]{.term-intro #null-resizing}为等级 `ℓ-suc ℓ`{.Agda} 上的每个零化命题提供等级 `ℓ`{.Agda} 上的一个等价命题。它是限制在零化命题上的命题降级。
<!--ja-->
## 零化命題のリサイズ

前章の真理値 `Ω♯⁺ ℓ`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の命題のうち、レベル `ℓ`{.Agda} の反論不能な命題に関して零化命題であるものである。同じ二つの大きさの要求がこれらにも当てはまり、今度は零化命題だけに求められる。

**定義** (`NullResizing`{.Agda}) レベル `ℓ`{.Agda} の[零化命題リサイズ]{.term-intro #null-resizing}は、レベル `ℓ-suc ℓ`{.Agda} のすべての零化命題に、レベル `ℓ`{.Agda} の同値な命題を与える。これは命題リサイズを零化命題に制限したものである。
<!--/-->

```agda
NullResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
NullResizing ℓ = (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → hasSize ℓ A
```

<!--en-->
The universe principle asks the same of the truth values taken as a whole. It is the single assumption of this book: set theory builds sets indexed by their members, and for that it needs truth values that fit into a small type.

**Definition** (`Ω♯⁺Resizing`{.Agda}) [Ω♯⁺-resizing]{.term-intro #sheaf-omega-resizing} at level `ℓ`{.Agda} is a type at level `ℓ`{.Agda} equivalent to `Ω♯⁺ ℓ`{.Agda}.
<!--zh-->
宇宙原理对整体的真值提出同样的要求。它是本书唯一的假设：集合论要构造以其成员为索引的集合，为此需要能放进一个小类型的真值。

**定义** (`Ω♯⁺Resizing`{.Agda}) 等级 `ℓ`{.Agda} 上的 [Ω♯⁺ 降级]{.term-intro #sheaf-omega-resizing}是等级 `ℓ`{.Agda} 上一个与 `Ω♯⁺ ℓ`{.Agda} 等价的类型。
<!--ja-->
宇宙の原理は、真理値全体に同じことを求める。これが本書の唯一の仮定である。集合論は成員で添字づけられた集合を構成し、そのためには小さな型に収まる真理値が必要である。

**定義** (`Ω♯⁺Resizing`{.Agda}) レベル `ℓ`{.Agda} の [Ω♯⁺ リサイズ]{.term-intro #sheaf-omega-resizing}とは、`Ω♯⁺ ℓ`{.Agda} と同値なレベル `ℓ`{.Agda} の型である。
<!--/-->

```agda
Ω♯⁺Resizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
Ω♯⁺Resizing ℓ = Σ[ Ω ∶ Type ℓ ] (Ω♯⁺ ℓ ≃ Ω)
```

<!--en-->
The shape is that of Ω⁺-resizing, `Ω⁺Resizing ℓ`{.Agda}, which asks the same of every proposition at level `ℓ-suc ℓ`{.Agda}. Here only the null ones are asked for, so the new assumption is the weaker one.

**Theorem** (`Ω⁺Resizing→Ω♯⁺Resizing`{.Agda}) Ω⁺-resizing implies Ω♯⁺-resizing.
<!--zh-->
它的形状与 Ω⁺ 降级 `Ω⁺Resizing ℓ`{.Agda} 相同，后者对等级 `ℓ-suc ℓ`{.Agda} 上的每个命题提出同样的要求。这里只要求零化命题，所以新的假设较弱。

**定理** (`Ω⁺Resizing→Ω♯⁺Resizing`{.Agda}) Ω⁺ 降级蕴涵 Ω♯⁺ 降级。
<!--ja-->
形は Ω⁺ リサイズ `Ω⁺Resizing ℓ`{.Agda} と同じであり、後者はレベル `ℓ-suc ℓ`{.Agda} のすべての命題に同じことを求める。ここでは零化命題だけが求められるので、新しい仮定のほうが弱い。

**定理** (`Ω⁺Resizing→Ω♯⁺Resizing`{.Agda}) Ω⁺ リサイズは Ω♯⁺ リサイズを含意する。
<!--/-->

```agda
Ω⁺Resizing→Ω♯⁺Resizing : ∀ {ℓ} → Ω⁺Resizing ℓ → Ω♯⁺Resizing ℓ
```

<!--en-->
**Proof** Let `Ω`{.Agda} and the equivalence `e`{.Agda} be given. An element of `Ω♯⁺ ℓ`{.Agda} is a proposition together with a proof that it is null. The proposition has the code `equivFun e`{.Agda} in `Ω`{.Agda}, and the proof of nullness, itself a proposition at level `ℓ-suc ℓ`{.Agda}, has a small copy `N`{.Agda} by the propositional resizing that `Ω⁺Resizing→PropResizing`{.Agda} derives from `e`{.Agda}. The small type pairs a code with a proof of the small copy for the decoded proposition. `Σ-cong-equiv-snd`{.Agda} replaces each proof of nullness by its copy, and `Σ-cong-equiv-fst`{.Agda} replaces each proposition by its code.
<!--zh-->
**证明** 给定 `Ω`{.Agda} 与等价 `e`{.Agda}。`Ω♯⁺ ℓ`{.Agda} 的元素是一个命题连同它是零化命题的证明。命题在 `Ω`{.Agda} 中有编码 `equivFun e`{.Agda}；零化性的证明本身是等级 `ℓ-suc ℓ`{.Agda} 上的命题，由 `Ω⁺Resizing→PropResizing`{.Agda} 从 `e`{.Agda} 导出的命题降级，它有小副本 `N`{.Agda}。小类型把一个编码与解码所得命题的小副本的证明配成一对。`Σ-cong-equiv-snd`{.Agda} 把零化性的每个证明换成它的副本，`Σ-cong-equiv-fst`{.Agda} 把每个命题换成它的编码。
<!--ja-->
**証明** `Ω`{.Agda} と同値 `e`{.Agda} が与えられたとする。`Ω♯⁺ ℓ`{.Agda} の元は、命題とそれが零化命題であることの証明の対である。命題は `Ω`{.Agda} の中に符号 `equivFun e`{.Agda} をもつ。零化性の証明はそれ自体がレベル `ℓ-suc ℓ`{.Agda} の命題であり、`Ω⁺Resizing→PropResizing`{.Agda} が `e`{.Agda} から導く命題リサイズによって、小さな複製 `N`{.Agda} をもつ。小さな型は、符号と、復号した命題についての小さな複製の証明とを対にする。`Σ-cong-equiv-snd`{.Agda} が零化性の各証明をその複製に置き換え、`Σ-cong-equiv-fst`{.Agda} が各命題をその符号に置き換える。
<!--/-->

```agda
open import Cubical.Data.Sigma using ( Σ-cong-equiv-fst; Σ-cong-equiv-snd )
```

<!--en-->
The type of the result pairs a code `c`{.Agda} with the small copy of the statement that the proposition decoded from `c`{.Agda} is null. The equivalence replaces the second components first, and then the first components.
<!--zh-->
结果的类型把编码 `c`{.Agda} 与「由 `c`{.Agda} 解码得到的命题是零化命题」这一陈述的小副本配成一对。等价先替换第二分量，再替换第一分量。
<!--ja-->
結果の型は、符号 `c`{.Agda} と、`c`{.Agda} から復号される命題が零化命題であるという主張の小さな複製とを対にする。同値は、まず第二成分を、次に第一成分を置き換える。
<!--/-->

```agda
Ω⁺Resizing→Ω♯⁺Resizing {ℓ} (Ω , e) = (Σ[ c ∶ Ω ] ⟨ N (invEq e c) ⟩)
                   , compEquiv (Σ-cong-equiv-snd eN) (invEquiv (Σ-cong-equiv-fst (invEquiv e)))
  where
```

<!--en-->
The propositional resizing `r`{.Agda} is the one that `Ω⁺Resizing→PropResizing`{.Agda} derives from the given pair.
<!--zh-->
命题降级 `r`{.Agda} 是 `Ω⁺Resizing→PropResizing`{.Agda} 从给定的序对导出的那个。
<!--ja-->
命題リサイズ `r`{.Agda} は、`Ω⁺Resizing→PropResizing`{.Agda} が与えられた対から導くものである。
<!--/-->

```agda
  r : PropResizing ℓ
  r = Ω⁺Resizing→PropResizing (Ω , e)
```

<!--en-->
The function `N`{.Agda} sends a proposition `Q`{.Agda} at level `ℓ-suc ℓ`{.Agda} to the small copy of the proposition that `Q`{.Agda} is null.
<!--zh-->
函数 `N`{.Agda} 把等级 `ℓ-suc ℓ`{.Agda} 上的命题 `Q`{.Agda} 送到「`Q`{.Agda} 是零化命题」这一命题的小副本。
<!--ja-->
関数 `N`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の命題 `Q`{.Agda} を、`Q`{.Agda} が零化命題であるという命題の小さな複製に送る。
<!--/-->

```agda
  N : hProp (ℓ-suc ℓ) → hProp ℓ
  N Q = r (isNull ℓ Q , isPropIsNull ℓ Q) .fst
```

<!--en-->
The equivalence `eN`{.Agda} identifies the nullness of `Q`{.Agda} with that copy.
<!--zh-->
等价 `eN`{.Agda} 把 `Q`{.Agda} 的零化性与这个副本等同起来。
<!--ja-->
同値 `eN`{.Agda} は、`Q`{.Agda} の零化性をその複製と同一視する。
<!--/-->

```agda
  eN : (Q : hProp (ℓ-suc ℓ)) → isNull ℓ Q ≃ ⟨ N Q ⟩
  eN Q = r (isNull ℓ Q , isPropIsNull ℓ Q) .snd
```

<!--en-->
Like Ω⁺-resizing, Ω♯⁺-resizing has two halves. The first is null resizing. The second concerns the small truth values `Ω♯ ℓ`{.Agda} of the preceding chapter, which are tested at their own level.

**Definition** (`Ω♯Resizing`{.Agda}) The second half is [Ω♯-resizing]{.term-intro #omega-not-not-resizing}, the statement `Ω♯Resizing ℓ`{.Agda} that the small truth values `Ω♯ ℓ`{.Agda} form an essentially small type.
<!--zh-->
与 Ω⁺ 降级一样，Ω♯⁺ 降级有两半。第一半是零化命题降级。第二半涉及上一章的小真值 `Ω♯ ℓ`{.Agda}，它们在自己的等级上接受检验。

**定义** (`Ω♯Resizing`{.Agda}) 第二半是 [Ω♯ 降级]{.term-intro #omega-not-not-resizing}，即小真值 `Ω♯ ℓ`{.Agda} 构成本质上小的类型这一陈述 `Ω♯Resizing ℓ`{.Agda}。
<!--ja-->
Ω⁺ リサイズと同じく、Ω♯⁺ リサイズには二つの半分がある。第一は零化命題リサイズである。第二は前章の小さな真理値 `Ω♯ ℓ`{.Agda} にかかわり、これらは自分のレベルで検査される。

**定義** (`Ω♯Resizing`{.Agda}) 第二の半分は [Ω♯ リサイズ]{.term-intro #omega-not-not-resizing}であり、小さな真理値 `Ω♯ ℓ`{.Agda} が本質的に小さな型をなすという主張 `Ω♯Resizing ℓ`{.Agda} である。
<!--/-->

```agda
Ω♯Resizing : (ℓ : Level) → Type (ℓ-suc ℓ)
Ω♯Resizing ℓ = isEssSmall (Ω♯ ℓ)
```

<!--en-->
The two halves recombine because, once null resizing is available, the two collections of truth values coincide, just as `liftHProp≃`{.Agda} identifies the two proposition universes under propositional resizing.

**Lemma** (`Ω♯⁺≃Ω♯`{.Agda}) Under null resizing, `Ω♯⁺ ℓ`{.Agda} is equivalent to `Ω♯ ℓ`{.Agda}.
<!--zh-->
两半之所以能重新合成，是因为一旦有了零化命题降级，这两组真值就重合了，正如在命题降级之下 `liftHProp≃`{.Agda} 把两个命题宇宙等同起来。

**引理** (`Ω♯⁺≃Ω♯`{.Agda}) 在零化命题降级之下，`Ω♯⁺ ℓ`{.Agda} 等价于 `Ω♯ ℓ`{.Agda}。
<!--ja-->
二つの半分が組み直せるのは、零化命題リサイズがあれば二つの真理値の集まりが一致するからである。命題リサイズのもとで `liftHProp≃`{.Agda} が二つの命題宇宙を同一視するのと同じである。

**補題** (`Ω♯⁺≃Ω♯`{.Agda}) 零化命題リサイズのもとでは、`Ω♯⁺ ℓ`{.Agda} は `Ω♯ ℓ`{.Agda} と同値である。
<!--/-->

```agda
Ω♯⁺≃Ω♯ : ∀ {ℓ} → NullResizing ℓ → Ω♯⁺ ℓ ≃ Ω♯ ℓ
```

<!--en-->
**Proof** Let `nr`{.Agda} be given. The map `down`{.Agda} sends a null proposition `A`{.Agda} to its small copy `nr A nA .fst`{.Agda}, which is null at level `ℓ`{.Agda} because nullness passes along the equivalence. In the other direction `↑⁺`{.Agda} lifts a small truth value. Both round trips are identities up to logical equivalence, read off the equivalence `nr A nA .snd`{.Agda} and the maps `lift`{.Agda} and `lower`{.Agda}; `Ω♯≡`{.Agda} and `Ω♯⁺≡`{.Agda} turn the logical equivalences into paths.
<!--zh-->
**证明** 给定 `nr`{.Agda}。映射 `down`{.Agda} 把零化命题 `A`{.Agda} 送到它的小副本 `nr A nA .fst`{.Agda}；后者在等级 `ℓ`{.Agda} 上是零化的，因为零化性沿等价传递。反方向由 `↑⁺`{.Agda} 抬升小真值。两条往返在逻辑等价的意义下都是恒等，这由等价 `nr A nA .snd`{.Agda} 以及映射 `lift`{.Agda} 与 `lower`{.Agda} 读出；`Ω♯≡`{.Agda} 与 `Ω♯⁺≡`{.Agda} 把逻辑等价变成路径。
<!--ja-->
**証明** `nr`{.Agda} が与えられたとする。写像 `down`{.Agda} は零化命題 `A`{.Agda} をその小さな複製 `nr A nA .fst`{.Agda} に送る。零化性は同値に沿って移るので、これはレベル `ℓ`{.Agda} で零化命題である。逆向きは `↑⁺`{.Agda} が小さな真理値を持ち上げる。二つの往復はどちらも論理的同値を除いて恒等であり、それは同値 `nr A nA .snd`{.Agda} と写像 `lift`{.Agda}、`lower`{.Agda} から読み取れる。`Ω♯≡`{.Agda} と `Ω♯⁺≡`{.Agda} が論理的同値をパスに変える。
<!--/-->

```agda
Ω♯⁺≃Ω♯ {ℓ} nr = isoToEquiv (iso down ↑⁺ sec ret)
  where
  down : Ω♯⁺ ℓ → Ω♯ ℓ
  down (A , nA) = nr A nA .fst
                , λ P d f → equivFun (nr A nA .snd) (nA P d λ p → invEq (nr A nA .snd) (f p))
```

<!--en-->
The first round trip starts from a small truth value `T`{.Agda}. The small copy of its lift is logically equivalent to `T`{.Agda}, using `lift`{.Agda}, `lower`{.Agda} and the equivalence supplied by `nr`{.Agda}, and `Ω♯≡`{.Agda} turns this into a path.
<!--zh-->
第一条往返从小真值 `T`{.Agda} 出发。它的抬升的小副本在逻辑上等价于 `T`{.Agda}，这用到 `lift`{.Agda}、`lower`{.Agda} 以及 `nr`{.Agda} 提供的等价，`Ω♯≡`{.Agda} 再把它变成路径。
<!--ja-->
第一の往復は小さな真理値 `T`{.Agda} から始まる。その持ち上げの小さな複製は `T`{.Agda} と論理的に同値であり、これには `lift`{.Agda}、`lower`{.Agda}、`nr`{.Agda} の与える同値を用い、`Ω♯≡`{.Agda} がそれをパスに変える。
<!--/-->

```agda
  sec : (T : Ω♯ ℓ) → down (↑⁺ T) ≡ T
  sec T = Ω♯≡ (λ q → lower (invEq (nr (↑⁺ T .fst) (↑⁺ T .snd) .snd) q))
              (λ q → equivFun (nr (↑⁺ T .fst) (↑⁺ T .snd) .snd) (lift q))
```

<!--en-->
The second round trip starts from a null proposition `A`{.Agda} with its proof `nA`{.Agda}. The lift of its small copy is logically equivalent to `A`{.Agda} in the same way, and `Ω♯⁺≡`{.Agda} turns this into a path.
<!--zh-->
第二条往返从零化命题 `A`{.Agda} 及其证明 `nA`{.Agda} 出发。它的小副本的抬升同样在逻辑上等价于 `A`{.Agda}，`Ω♯⁺≡`{.Agda} 再把它变成路径。
<!--ja-->
第二の往復は零化命題 `A`{.Agda} とその証明 `nA`{.Agda} から始まる。その小さな複製の持ち上げは、同じ仕方で `A`{.Agda} と論理的に同値であり、`Ω♯⁺≡`{.Agda} がそれをパスに変える。
<!--/-->

```agda
  ret : (P : Ω♯⁺ ℓ) → ↑⁺ (down P) ≡ P
  ret (A , nA) = Ω♯⁺≡ {ℓ} (λ q → invEq (nr A nA .snd) (lower q))
                                      (λ a → lift (equivFun (nr A nA .snd) a))
```

<!--en-->
The first half comes from the coded truth of the first section, now applied to null propositions. The construction does not depend on the levels involved, so we state it for null propositions at level `ℓ-max ℓ₀ ℓ₁`{.Agda} that are null for the irrefutable propositions at level `ℓ₀`{.Agda}; the stable propositions below will use it again at other levels.

**Construction** (`codedTruth♯`{.Agda} `Ω♯⁺Resizing→NullResizing`{.Agda} `Ω♯⁺Resizing→Ω♯Resizing`{.Agda}) A small presentation of null propositions gives each of them a small copy, and Ω♯⁺-resizing implies both halves.

- `codedTruth♯`{.Agda} takes a type `Ω : Type ℓ`{.Agda} with an equivalence `e : hProp♯ ℓ₀ ℓ₁ ≃ Ω`{.Agda}, and gives a null proposition `A`{.Agda} the small proposition that its code equals the code of truth. The codes lie in the set `Ω`{.Agda}, so this is a proposition at level `ℓ`{.Agda}; a proof of `A`{.Agda} identifies `A`{.Agda} with truth, and conversely a path between codes returns, through `congEquiv`{.Agda}, as a path from truth to `A`{.Agda}.
- `Ω♯⁺Resizing→NullResizing`{.Agda} is `codedTruth♯`{.Agda} at the levels `ℓ`{.Agda} and `ℓ-suc ℓ`{.Agda} of `Ω♯⁺ ℓ`{.Agda}.
- `Ω♯⁺Resizing→Ω♯Resizing`{.Agda} composes the inverse of the given equivalence with `Ω♯⁺≃Ω♯`{.Agda}, at the null resizing just obtained.

`-- perf:` the two halves are sealed where they are born, so that a module applied at `Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r`{.Agda} meets an atom rather than an unfolded equivalence.
<!--zh-->
第一半来自第一节的编码真值，现在用于零化命题。这一构造与所涉及的等级无关，所以我们对等级 `ℓ-max ℓ₀ ℓ₁`{.Agda} 上、相对于等级 `ℓ₀`{.Agda} 的不可反驳命题为零化的命题陈述它；下文的稳定命题会在别的等级上再次用到它。

**构造** (`codedTruth♯`{.Agda} `Ω♯⁺Resizing→NullResizing`{.Agda} `Ω♯⁺Resizing→Ω♯Resizing`{.Agda}) 零化命题的小呈现为每个零化命题提供小副本，而 Ω♯⁺ 降级蕴涵两半。

- `codedTruth♯`{.Agda} 接受类型 `Ω : Type ℓ`{.Agda} 与等价 `e : hProp♯ ℓ₀ ℓ₁ ≃ Ω`{.Agda}，为零化命题 `A`{.Agda} 提供小命题「它的编码等于真的编码」。编码位于集合 `Ω`{.Agda} 中，所以这是等级 `ℓ`{.Agda} 上的命题；`A`{.Agda} 的证明把 `A`{.Agda} 等同于真，反过来，编码之间的路径经 `congEquiv`{.Agda} 取回为从真到 `A`{.Agda} 的路径。
- `Ω♯⁺Resizing→NullResizing`{.Agda} 就是取在 `Ω♯⁺ ℓ`{.Agda} 的等级 `ℓ`{.Agda} 与 `ℓ-suc ℓ`{.Agda} 上的 `codedTruth♯`{.Agda}。
- `Ω♯⁺Resizing→Ω♯Resizing`{.Agda} 把给定等价的逆与刚得到的零化命题降级下的 `Ω♯⁺≃Ω♯`{.Agda} 复合。

`-- perf:` 两半在诞生处封装，使得在 `Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r`{.Agda} 处应用的模块遇到的是一个原子，而不是展开的等价。
<!--ja-->
第一の半分は、第一節の符号化された真理を零化命題に適用して得られる。この構成は関係するレベルによらないので、レベル `ℓ-max ℓ₀ ℓ₁`{.Agda} の命題で、レベル `ℓ₀`{.Agda} の反論不能な命題に関して零化命題であるものについて述べる。後で安定な命題について、別のレベルでもう一度用いる。

**構成** (`codedTruth♯`{.Agda} `Ω♯⁺Resizing→NullResizing`{.Agda} `Ω♯⁺Resizing→Ω♯Resizing`{.Agda}) 零化命題の小さな提示はそれぞれの零化命題に小さな複製を与え、Ω♯⁺ リサイズは二つの半分をともに含意する。

- `codedTruth♯`{.Agda} は型 `Ω : Type ℓ`{.Agda} と同値 `e : hProp♯ ℓ₀ ℓ₁ ≃ Ω`{.Agda} を受け取り、零化命題 `A`{.Agda} に、その符号が真の符号に等しいという小さな命題を与える。符号は集合 `Ω`{.Agda} にあるので、これはレベル `ℓ`{.Agda} の命題である。`A`{.Agda} の証明は `A`{.Agda} を真と同一視し、逆に符号の間のパスは `congEquiv`{.Agda} を通して真から `A`{.Agda} へのパスとして戻る。
- `Ω♯⁺Resizing→NullResizing`{.Agda} は、`Ω♯⁺ ℓ`{.Agda} のレベル `ℓ`{.Agda} と `ℓ-suc ℓ`{.Agda} でとった `codedTruth♯`{.Agda} である。
- `Ω♯⁺Resizing→Ω♯Resizing`{.Agda} は、与えられた同値の逆と、いま得た零化命題リサイズでの `Ω♯⁺≃Ω♯`{.Agda} を合成する。

`-- perf:` 二つの半分は生まれた場所で封じる。こうすると `Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r`{.Agda} で適用されたモジュールが出会うのは展開された同値ではなく原子である。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv )

opaque
  codedTruth♯ : ∀ {ℓ ℓ₀ ℓ₁} (Ω : Type ℓ) → hProp♯ ℓ₀ ℓ₁ ≃ Ω
              → (A : hProp (ℓ-max ℓ₀ ℓ₁)) → isNull ℓ₀ A → hasSize ℓ A
```

<!--en-->
The copy of `A`{.Agda} is the small proposition `Coded`{.Agda}; both are propositions, so maps in the two directions give the equivalence (`propBiimpl→Equiv`{.Agda}).
<!--zh-->
`A`{.Agda} 的副本是小命题 `Coded`{.Agda}；两者都是命题，所以两个方向的映射就给出等价 (`propBiimpl→Equiv`{.Agda})。
<!--ja-->
`A`{.Agda} の複製は小さな命題 `Coded`{.Agda} である。どちらも命題なので、二つの向きの写像が同値を与える (`propBiimpl→Equiv`{.Agda})。
<!--/-->

```agda
  codedTruth♯ {ℓ} {ℓ₀} {ℓ₁} Ω e A nA = Coded , propBiimpl→Equiv ⟨ A ⟩isProp (Coded .snd) to from
    where
```

<!--en-->
The code of a null proposition is its image under the given equivalence. The small proposition `Coded`{.Agda} says that the code of truth equals the code of `A`{.Agda}. It is a proposition because the codes lie in a set.
<!--zh-->
零化命题的编码是它在给定等价下的像。小命题 `Coded`{.Agda} 说真的编码等于 `A`{.Agda} 的编码。它是命题，因为编码位于集合中。
<!--ja-->
零化命題の符号は、与えられた同値による像である。小さな命題 `Coded`{.Agda} は、真の符号が `A`{.Agda} の符号に等しいことを述べる。符号は集合にあるので、これは命題である。
<!--/-->

```agda
    code : hProp♯ ℓ₀ ℓ₁ → Ω
    code = equivFun e
    Coded : hProp ℓ
    Coded = (code (⊤ , null⊤ ℓ₀) ≡ code (A , nA)) , isOfHLevelRespectEquiv 2 e (isSetHProp♯ ℓ₀ ℓ₁) _ _
```

<!--en-->
A proof `a`{.Agda} of `A`{.Agda} identifies `A`{.Agda} with truth by `hProp♯≡`{.Agda}, and `cong code`{.Agda} equates the codes. Conversely, `invEq (congEquiv e) q`{.Agda} returns a path of null propositions from a path of codes, and transporting `tt*`{.Agda} along it proves `A`{.Agda}.
<!--zh-->
`A`{.Agda} 的证明 `a`{.Agda} 由 `hProp♯≡`{.Agda} 把 `A`{.Agda} 等同于真，`cong code`{.Agda} 再使编码相等。反过来，`invEq (congEquiv e) q`{.Agda} 把编码之间的路径取回为零化命题之间的路径，沿它搬运 `tt*`{.Agda} 就证明了 `A`{.Agda}。
<!--ja-->
`A`{.Agda} の証明 `a`{.Agda} は `hProp♯≡`{.Agda} によって `A`{.Agda} を真と同一視し、`cong code`{.Agda} が符号を等しくする。逆に、`invEq (congEquiv e) q`{.Agda} は符号の間のパスを零化命題の間のパスとして取り戻し、それに沿って `tt*`{.Agda} を輸送すると `A`{.Agda} が証明される。
<!--/-->

```agda
    to : ⟨ A ⟩ → ⟨ Coded ⟩
    to a = cong code (hProp♯≡ {ℓ₀} {ℓ₁} (λ _ → a) (λ _ → tt*))
    from : ⟨ Coded ⟩ → ⟨ A ⟩
    from q = subst ⟨_⟩♯ (invEq (congEquiv e) q) tt*
```

<!--en-->
At the levels of `Ω♯⁺ ℓ`{.Agda}, the proposition `A`{.Agda} lies at level `ℓ-max ℓ (ℓ-suc ℓ)`{.Agda}, which Agda reduces to `ℓ-suc ℓ`{.Agda}, so `codedTruth♯`{.Agda} has exactly the type of null resizing.
<!--zh-->
在 `Ω♯⁺ ℓ`{.Agda} 的等级上，命题 `A`{.Agda} 位于等级 `ℓ-max ℓ (ℓ-suc ℓ)`{.Agda}，Agda 把它化简为 `ℓ-suc ℓ`{.Agda}，所以 `codedTruth♯`{.Agda} 恰好具有零化命题降级的类型。
<!--ja-->
`Ω♯⁺ ℓ`{.Agda} のレベルでは、命題 `A`{.Agda} はレベル `ℓ-max ℓ (ℓ-suc ℓ)`{.Agda} にあり、Agda はこれを `ℓ-suc ℓ`{.Agda} に簡約するので、`codedTruth♯`{.Agda} はちょうど零化命題リサイズの型をもつ。
<!--/-->

```agda
  Ω♯⁺Resizing→NullResizing : ∀ {ℓ} → Ω♯⁺Resizing ℓ → NullResizing ℓ
  Ω♯⁺Resizing→NullResizing {ℓ} (Ω , e) = codedTruth♯ {ℓ₀ = ℓ} {ℓ₁ = ℓ-suc ℓ} Ω e
```

<!--en-->
The second half composes the inverse of the given equivalence with `Ω♯⁺≃Ω♯`{.Agda}, at the null resizing `Ω♯⁺Resizing→NullResizing r`{.Agda} just obtained.
<!--zh-->
第二半把给定等价的逆与 `Ω♯⁺≃Ω♯`{.Agda} 复合，后者取在刚得到的零化命题降级 `Ω♯⁺Resizing→NullResizing r`{.Agda} 之下。
<!--ja-->
後半は、与えられた同値の逆と `Ω♯⁺≃Ω♯`{.Agda} を合成する。後者は、いま得た零化命題リサイズ `Ω♯⁺Resizing→NullResizing r`{.Agda} のもとでとる。
<!--/-->

```agda
  Ω♯⁺Resizing→Ω♯Resizing : ∀ {ℓ} → Ω♯⁺Resizing ℓ → Ω♯Resizing ℓ
  Ω♯⁺Resizing→Ω♯Resizing r = r .fst , compEquiv (invEquiv (r .snd)) (Ω♯⁺≃Ω♯ (Ω♯⁺Resizing→NullResizing r))
```

<!--en-->
**Theorem** (`NullResizing×Ω♯Resizing→Ω♯⁺Resizing`{.Agda}) Conversely, the two halves give Ω♯⁺-resizing back: the small copy of `Ω♯ ℓ`{.Agda} is also a small copy of `Ω♯⁺ ℓ`{.Agda}, through `Ω♯⁺≃Ω♯`{.Agda}.
<!--zh-->
**定理** (`NullResizing×Ω♯Resizing→Ω♯⁺Resizing`{.Agda}) 反过来，两半合起来给回 Ω♯⁺ 降级：经由 `Ω♯⁺≃Ω♯`{.Agda}，`Ω♯ ℓ`{.Agda} 的小副本也是 `Ω♯⁺ ℓ`{.Agda} 的小副本。
<!--ja-->
**定理** (`NullResizing×Ω♯Resizing→Ω♯⁺Resizing`{.Agda}) 逆に、二つの半分から Ω♯⁺ リサイズが戻る。`Ω♯⁺≃Ω♯`{.Agda} を通して、`Ω♯ ℓ`{.Agda} の小さな複製は `Ω♯⁺ ℓ`{.Agda} の小さな複製でもある。
<!--/-->

```agda
NullResizing×Ω♯Resizing→Ω♯⁺Resizing : ∀ {ℓ} → NullResizing ℓ → Ω♯Resizing ℓ → Ω♯⁺Resizing ℓ
NullResizing×Ω♯Resizing→Ω♯⁺Resizing nr (X , eX) = X , compEquiv (Ω♯⁺≃Ω♯ nr) (invEquiv eX)
```

<!--en-->
**Corollary** (`Ω♯⁺Resizing↔NullResizing×Ω♯Resizing`{.Agda}) Ω♯⁺-resizing holds exactly when null resizing and Ω♯-resizing both hold.
<!--zh-->
**推论** (`Ω♯⁺Resizing↔NullResizing×Ω♯Resizing`{.Agda}) Ω♯⁺ 降级成立，当且仅当零化命题降级与 Ω♯ 降级都成立。
<!--ja-->
**系** (`Ω♯⁺Resizing↔NullResizing×Ω♯Resizing`{.Agda}) Ω♯⁺ リサイズが成り立つのは、零化命題リサイズと Ω♯ リサイズがともに成り立つときであり、そのときに限る。
<!--/-->

```agda
Ω♯⁺Resizing↔NullResizing×Ω♯Resizing : ∀ {ℓ} → (Ω♯⁺Resizing ℓ → NullResizing ℓ × Ω♯Resizing ℓ)
                   × (NullResizing ℓ × Ω♯Resizing ℓ → Ω♯⁺Resizing ℓ)
Ω♯⁺Resizing↔NullResizing×Ω♯Resizing = (λ r → Ω♯⁺Resizing→NullResizing r , Ω♯⁺Resizing→Ω♯Resizing r) , λ h → NullResizing×Ω♯Resizing→Ω♯⁺Resizing (h .fst) (h .snd)
```

<!--en-->
## Stable propositions one level up

The truth values `Ω♯⁺ ℓ`{.Agda} are obtained by sheafifying at level `ℓ`{.Agda} and then lifting: they are propositions at level `ℓ-suc ℓ`{.Agda}, tested by the irrefutable propositions at level `ℓ`{.Agda}. The two steps can also be taken in the other order. Lifting first and then sheafifying at level `ℓ-suc ℓ`{.Agda} gives `Ω♯ (ℓ-suc ℓ)`{.Agda}, whose propositions are tested by the irrefutable propositions at their own level. At its own level a null proposition `A`{.Agda} is stable, since under `¬ ¬ A`{.Agda} the proposition `A`{.Agda} is itself an irrefutable hypothesis from which `A`{.Agda} follows; conversely every stable proposition is null (`stable→null`{.Agda}). So `Ω♯ (ℓ-suc ℓ)`{.Agda} consists of the stable propositions at level `ℓ-suc ℓ`{.Agda}. We write Ω⁺♯ for it in prose, to record the order of the two steps; in code it is `Ω♯ (ℓ-suc ℓ)`{.Agda}.

Every proposition in Ω⁺♯ also belongs to `Ω♯⁺ ℓ`{.Agda}, because an irrefutable proposition at level `ℓ`{.Agda} stays irrefutable when it is lifted.

**Lemma** (`lowerNull`{.Agda}) A proposition that is null for the irrefutable propositions at level `ℓ-suc ℓ`{.Agda} is null for those at level `ℓ`{.Agda}. Given an irrefutable `P : hProp ℓ`{.Agda} and a map from `⟨ P ⟩`{.Agda} into `A`{.Agda}, the lift of `P`{.Agda} is irrefutable at level `ℓ-suc ℓ`{.Agda}, and composing with `lower`{.Agda} gives a map from the lift into `A`{.Agda}; the nullness of `A`{.Agda} at level `ℓ-suc ℓ`{.Agda} then proves `A`{.Agda}.
<!--zh-->
## 高一级的稳定命题

真值 `Ω♯⁺ ℓ`{.Agda} 是先在等级 `ℓ`{.Agda} 上层化、再升级得到的：它们是等级 `ℓ-suc ℓ`{.Agda} 上的命题，接受等级 `ℓ`{.Agda} 上不可反驳命题的检验。这两步也可以按相反的顺序进行。先升级、再在等级 `ℓ-suc ℓ`{.Agda} 上层化，得到 `Ω♯ (ℓ-suc ℓ)`{.Agda}，其中的命题接受自身等级上不可反驳命题的检验。在自身等级上，零化命题 `A`{.Agda} 是稳定的，因为在 `¬ ¬ A`{.Agda} 之下，命题 `A`{.Agda} 本身就是一个不可反驳的假设，`A`{.Agda} 由它得出；反过来，每个稳定命题都是零化命题 (`stable→null`{.Agda})。所以 `Ω♯ (ℓ-suc ℓ)`{.Agda} 由等级 `ℓ-suc ℓ`{.Agda} 上的稳定命题组成。为了记下两步的顺序，我们在正文中把它写作 Ω⁺♯；在代码中它就是 `Ω♯ (ℓ-suc ℓ)`{.Agda}。

Ω⁺♯ 中的每个命题也属于 `Ω♯⁺ ℓ`{.Agda}，因为等级 `ℓ`{.Agda} 上的不可反驳命题在升级之后仍然不可反驳。

**引理** (`lowerNull`{.Agda}) 相对于等级 `ℓ-suc ℓ`{.Agda} 的不可反驳命题为零化的命题，相对于等级 `ℓ`{.Agda} 的不可反驳命题也是零化的。给定不可反驳的 `P : hProp ℓ`{.Agda} 以及从 `⟨ P ⟩`{.Agda} 到 `A`{.Agda} 的映射，`P`{.Agda} 的抬升在等级 `ℓ-suc ℓ`{.Agda} 上不可反驳，与 `lower`{.Agda} 复合便得到从这个抬升到 `A`{.Agda} 的映射；于是 `A`{.Agda} 在等级 `ℓ-suc ℓ`{.Agda} 上的零化性证明了 `A`{.Agda}。
<!--ja-->
## 一つ上のレベルの安定な命題

真理値 `Ω♯⁺ ℓ`{.Agda} は、レベル `ℓ`{.Agda} で層化してから持ち上げて得られる。すなわち、レベル `ℓ-suc ℓ`{.Agda} の命題で、レベル `ℓ`{.Agda} の反論不能な命題によって検査されるものである。二つの段階は逆の順序でも行える。先に持ち上げてからレベル `ℓ-suc ℓ`{.Agda} で層化すると `Ω♯ (ℓ-suc ℓ)`{.Agda} が得られ、その命題は自分と同じレベルの反論不能な命題によって検査される。自分のレベルでは零化命題 `A`{.Agda} は安定である。`¬ ¬ A`{.Agda} のもとでは、命題 `A`{.Agda} そのものが反論不能な仮定であり、そこから `A`{.Agda} が従うからである。逆に、安定な命題はすべて零化命題である (`stable→null`{.Agda})。したがって `Ω♯ (ℓ-suc ℓ)`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} の安定な命題からなる。二つの段階の順序を記録するため、本文ではこれを Ω⁺♯ と書く。コードではそれは `Ω♯ (ℓ-suc ℓ)`{.Agda} である。

Ω⁺♯ のすべての命題は `Ω♯⁺ ℓ`{.Agda} にも属する。レベル `ℓ`{.Agda} の反論不能な命題は、持ち上げても反論不能なままだからである。

**補題** (`lowerNull`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} の反論不能な命題に関して零化命題であるものは、レベル `ℓ`{.Agda} の反論不能な命題に関しても零化命題である。反論不能な `P : hProp ℓ`{.Agda} と `⟨ P ⟩`{.Agda} から `A`{.Agda} への写像が与えられたとき、`P`{.Agda} の持ち上げはレベル `ℓ-suc ℓ`{.Agda} で反論不能であり、`lower`{.Agda} と合成すれば持ち上げから `A`{.Agda} への写像が得られる。そこで `A`{.Agda} のレベル `ℓ-suc ℓ`{.Agda} での零化性が `A`{.Agda} を証明する。
<!--/-->

```agda
lowerNull : ∀ {ℓ ℓa} (A : hProp ℓa) → isNull (ℓ-suc ℓ) A → isNull ℓ A
lowerNull {ℓ} A nA P d f =
  nA (Lift {ℓ} {ℓ-suc ℓ} ⟨ P ⟩ , isOfHLevelLift 1 ⟨ P ⟩isProp) (λ k → d λ p → k (lift p)) λ q → f (lower q)
```

<!--en-->
**Construction** (`Ω⁺♯→Ω♯⁺`{.Agda}) The inclusion of Ω⁺♯ into `Ω♯⁺ ℓ`{.Agda} keeps the proposition and lowers the proof of its nullness with `lowerNull`{.Agda}.
<!--zh-->
**构造** (`Ω⁺♯→Ω♯⁺`{.Agda}) Ω⁺♯ 到 `Ω♯⁺ ℓ`{.Agda} 的包含映射保留命题本身，并用 `lowerNull`{.Agda} 降低其零化性的证明。
<!--ja-->
**構成** (`Ω⁺♯→Ω♯⁺`{.Agda}) Ω⁺♯ から `Ω♯⁺ ℓ`{.Agda} への包含写像は、命題そのものを保ち、その零化性の証明を `lowerNull`{.Agda} で下げる。
<!--/-->

```agda
Ω⁺♯→Ω♯⁺ : ∀ {ℓ} → Ω♯ (ℓ-suc ℓ) → Ω♯⁺ ℓ
Ω⁺♯→Ω♯⁺ (A , nA) = A , lowerNull A nA
```

<!--en-->
**Lemma** (`isEmbeddingΩ⁺♯→Ω♯⁺`{.Agda}) The inclusion is an embedding: Ω⁺♯ is a subtype of `Ω♯⁺ ℓ`{.Agda}. Two elements of Ω⁺♯ with the same image have the same proposition, and their proofs of nullness are equal because nullness is a proposition. Since `Ω♯⁺ ℓ`{.Agda} is a set, this injectivity already gives an embedding, by `injEmbedding`{.Agda}.
<!--zh-->
**引理** (`isEmbeddingΩ⁺♯→Ω♯⁺`{.Agda}) 包含映射是嵌入：Ω⁺♯ 是 `Ω♯⁺ ℓ`{.Agda} 的子类型。Ω⁺♯ 中像相同的两个元素有相同的命题，而它们的零化性证明相等，因为零化性是命题。由于 `Ω♯⁺ ℓ`{.Agda} 是集合，由 `injEmbedding`{.Agda}，这个单射性已经给出嵌入。
<!--ja-->
**補題** (`isEmbeddingΩ⁺♯→Ω♯⁺`{.Agda}) 包含写像は埋め込みである。すなわち Ω⁺♯ は `Ω♯⁺ ℓ`{.Agda} の部分型である。Ω⁺♯ の二つの元が同じ像をもてば同じ命題をもち、零化性は命題なので、それらの零化性の証明も等しい。`Ω♯⁺ ℓ`{.Agda} は集合なので、`injEmbedding`{.Agda} により、この単射性からすでに埋め込みが得られる。
<!--/-->

```agda
open import Cubical.Functions.Embedding using ( isEmbedding; injEmbedding )

isEmbeddingΩ⁺♯→Ω♯⁺ : ∀ {ℓ} → isEmbedding (Ω⁺♯→Ω♯⁺ {ℓ})
isEmbeddingΩ⁺♯→Ω♯⁺ {ℓ} = injEmbedding (isSetHProp♯ ℓ (ℓ-suc ℓ))
  λ p → Σ≡Prop (isPropIsNull (ℓ-suc ℓ)) (cong (λ A → A .fst) p)
```

<!--en-->
## Resizing stable propositions

The two size requirements apply to the stable propositions one level up as well. The pointwise principle is null resizing with the irrefutable hypotheses moved up to the level of the propositions they test.

**Definition** (`StableResizing`{.Agda}) [Stable resizing]{.term-intro #stable-resizing} at level `ℓ`{.Agda} gives every stable proposition at level `ℓ-suc ℓ`{.Agda}, presented as a proposition null for the irrefutable propositions at its own level, an equivalent proposition at level `ℓ`{.Agda}.
<!--zh-->
## 稳定命题的降级

两种尺寸要求同样适用于高一级的稳定命题。逐点的原理就是零化命题降级，只是把不可反驳的假设升到它们所检验的命题所在的等级。

**定义** (`StableResizing`{.Agda}) 等级 `ℓ`{.Agda} 上的[稳定命题降级]{.term-intro #stable-resizing}为等级 `ℓ-suc ℓ`{.Agda} 上的每个稳定命题 (呈现为相对于自身等级的不可反驳命题为零化的命题) 提供等级 `ℓ`{.Agda} 上的一个等价命题。
<!--ja-->
## 安定な命題のリサイズ

二つの大きさの要求は、一つ上のレベルの安定な命題にも当てはまる。各点の原理は、反論不能な仮定を、それが検査する命題のレベルまで上げた零化命題リサイズである。

**定義** (`StableResizing`{.Agda}) レベル `ℓ`{.Agda} の[安定命題リサイズ]{.term-intro #stable-resizing}は、レベル `ℓ-suc ℓ`{.Agda} のすべての安定な命題 (自分のレベルの反論不能な命題に関する零化命題として提示されたもの) に、レベル `ℓ`{.Agda} の同値な命題を与える。
<!--/-->

```agda
StableResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
StableResizing ℓ = (A : hProp (ℓ-suc ℓ)) → isNull (ℓ-suc ℓ) A → hasSize ℓ A
```

<!--en-->
**Definition** (`Ω⁺♯Resizing`{.Agda}) [Ω⁺♯-resizing]{.term-intro #omega-plus-sharp-resizing} at level `ℓ`{.Agda} is a type at level `ℓ`{.Agda} equivalent to Ω⁺♯, that is, to `Ω♯ (ℓ-suc ℓ)`{.Agda}.
<!--zh-->
**定义** (`Ω⁺♯Resizing`{.Agda}) 等级 `ℓ`{.Agda} 上的 [Ω⁺♯ 降级]{.term-intro #omega-plus-sharp-resizing}是等级 `ℓ`{.Agda} 上一个与 Ω⁺♯ (即 `Ω♯ (ℓ-suc ℓ)`{.Agda}) 等价的类型。
<!--ja-->
**定義** (`Ω⁺♯Resizing`{.Agda}) レベル `ℓ`{.Agda} の [Ω⁺♯ リサイズ]{.term-intro #omega-plus-sharp-resizing}とは、Ω⁺♯、すなわち `Ω♯ (ℓ-suc ℓ)`{.Agda} と同値なレベル `ℓ`{.Agda} の型である。
<!--/-->

```agda
Ω⁺♯Resizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
Ω⁺♯Resizing ℓ = Σ[ Ω ∶ Type ℓ ] (Ω♯ (ℓ-suc ℓ) ≃ Ω)
```

<!--en-->
Ω⁺♯-resizing splits in the same way as Ω♯⁺-resizing, with the same second half. Once stable resizing is available, the stable propositions at level `ℓ-suc ℓ`{.Agda} are equivalent to the small truth values.

**Lemma** (`Ω⁺♯≃Ω♯`{.Agda}) Under stable resizing, Ω⁺♯ is equivalent to `Ω♯ ℓ`{.Agda}.
<!--zh-->
Ω⁺♯ 降级与 Ω♯⁺ 降级以同样的方式分解，并且第二半相同。一旦有了稳定命题降级，等级 `ℓ-suc ℓ`{.Agda} 上的稳定命题就与小真值等价。

**引理** (`Ω⁺♯≃Ω♯`{.Agda}) 在稳定命题降级之下，Ω⁺♯ 等价于 `Ω♯ ℓ`{.Agda}。
<!--ja-->
Ω⁺♯ リサイズは Ω♯⁺ リサイズと同じ仕方で分かれ、後半も同じである。安定命題リサイズがあれば、レベル `ℓ-suc ℓ`{.Agda} の安定な命題は小さな真理値と同値になる。

**補題** (`Ω⁺♯≃Ω♯`{.Agda}) 安定命題リサイズのもとでは、Ω⁺♯ は `Ω♯ ℓ`{.Agda} と同値である。
<!--/-->

```agda
Ω⁺♯≃Ω♯ : ∀ {ℓ} → StableResizing ℓ → Ω♯ (ℓ-suc ℓ) ≃ Ω♯ ℓ
```

<!--en-->
**Proof** Let `sr`{.Agda} be given. The map `down`{.Agda} sends a stable proposition `A`{.Agda} to its small copy `sr A nA .fst`{.Agda}. The copy is null at level `ℓ`{.Agda}: `lowerNull`{.Agda} moves the nullness of `A`{.Agda} down to level `ℓ`{.Agda}, and it passes along the equivalence.
<!--zh-->
**证明** 给定 `sr`{.Agda}。映射 `down`{.Agda} 把稳定命题 `A`{.Agda} 送到它的小副本 `sr A nA .fst`{.Agda}。这个副本在等级 `ℓ`{.Agda} 上是零化的：`lowerNull`{.Agda} 把 `A`{.Agda} 的零化性降到等级 `ℓ`{.Agda}，零化性再沿等价传递。
<!--ja-->
**証明** `sr`{.Agda} が与えられたとする。写像 `down`{.Agda} は安定な命題 `A`{.Agda} をその小さな複製 `sr A nA .fst`{.Agda} に送る。この複製はレベル `ℓ`{.Agda} で零化命題である。`lowerNull`{.Agda} が `A`{.Agda} の零化性をレベル `ℓ`{.Agda} へ下げ、それが同値に沿って移る。
<!--/-->

```agda
Ω⁺♯≃Ω♯ {ℓ} sr = isoToEquiv (iso down up sec ret)
  where
  down : Ω♯ (ℓ-suc ℓ) → Ω♯ ℓ
  down (A , nA) = sr A nA .fst
                , λ P d f → equivFun (sr A nA .snd) (lowerNull A nA P d λ p → invEq (sr A nA .snd) (f p))
```

<!--en-->
The map `up`{.Agda} lifts a small truth value `Q`{.Agda}. The lift is null at level `ℓ-suc ℓ`{.Agda}: under an irrefutable `P`{.Agda} with a map `f`{.Agda} into the lift, `Q`{.Agda} itself is irrefutable, since a refutation of `Q`{.Agda} composed with `f`{.Agda} refutes `P`{.Agda}; the nullness of `Q`{.Agda}, applied to `Q`{.Agda}, then proves `Q`{.Agda}.
<!--zh-->
映射 `up`{.Agda} 抬升小真值 `Q`{.Agda}。这个抬升在等级 `ℓ-suc ℓ`{.Agda} 上是零化的：设 `P`{.Agda} 不可反驳，并有映到抬升的映射 `f`{.Agda}，则 `Q`{.Agda} 本身不可反驳，因为 `Q`{.Agda} 的反驳与 `f`{.Agda} 复合后就反驳了 `P`{.Agda}；于是把 `Q`{.Agda} 的零化性作用于 `Q`{.Agda} 便证明了 `Q`{.Agda}。
<!--ja-->
写像 `up`{.Agda} は小さな真理値 `Q`{.Agda} を持ち上げる。この持ち上げはレベル `ℓ-suc ℓ`{.Agda} で零化命題である。反論不能な `P`{.Agda} と持ち上げへの写像 `f`{.Agda} が与えられたとき、`Q`{.Agda} そのものが反論不能である。`Q`{.Agda} の反駁を `f`{.Agda} と合成すると `P`{.Agda} の反駁になるからである。そこで `Q`{.Agda} の零化性を `Q`{.Agda} に適用すれば `Q`{.Agda} が証明される。
<!--/-->

```agda
  up : Ω♯ ℓ → Ω♯ (ℓ-suc ℓ)
  up (Q , n) = (Lift {ℓ} {ℓ-suc ℓ} ⟨ Q ⟩ , isOfHLevelLift 1 ⟨ Q ⟩isProp)
             , λ P d f → lift (n Q (λ nq → d λ p → nq (lower (f p))) λ q → q)
```

<!--en-->
The two round trips are logical equivalences read off the equivalence supplied by `sr`{.Agda} and the maps `lift`{.Agda} and `lower`{.Agda}, as in `Ω♯⁺≃Ω♯`{.Agda}; `Ω♯≡`{.Agda}, at level `ℓ`{.Agda} and at level `ℓ-suc ℓ`{.Agda}, turns them into paths.
<!--zh-->
两条往返是逻辑等价，与 `Ω♯⁺≃Ω♯`{.Agda} 中一样，由 `sr`{.Agda} 提供的等价以及映射 `lift`{.Agda} 与 `lower`{.Agda} 读出；分别在等级 `ℓ`{.Agda} 与等级 `ℓ-suc ℓ`{.Agda} 上的 `Ω♯≡`{.Agda} 把它们变成路径。
<!--ja-->
二つの往復は論理的同値であり、`Ω♯⁺≃Ω♯`{.Agda} と同じく、`sr`{.Agda} の与える同値と写像 `lift`{.Agda}、`lower`{.Agda} から読み取れる。レベル `ℓ`{.Agda} とレベル `ℓ-suc ℓ`{.Agda} での `Ω♯≡`{.Agda} がそれらをパスに変える。
<!--/-->

```agda
  sec : (T : Ω♯ ℓ) → down (up T) ≡ T
  sec T = Ω♯≡ (λ q → lower (invEq (sr (up T .fst) (up T .snd) .snd) q))
              (λ q → equivFun (sr (up T .fst) (up T .snd) .snd) (lift q))
```

<!--en-->
In the other round trip, `A`{.Agda} and the lift of its small copy imply each other through the same equivalence.
<!--zh-->
在另一条往返中，`A`{.Agda} 与其小副本的抬升经由同一个等价互相蕴涵。
<!--ja-->
もう一方の往復では、`A`{.Agda} とその小さな複製の持ち上げが、同じ同値を通して互いに他を含意する。
<!--/-->

```agda
  ret : (P : Ω♯ (ℓ-suc ℓ)) → up (down P) ≡ P
  ret (A , nA) = Ω♯≡ {ℓ-suc ℓ} (λ q → invEq (sr A nA .snd) (lower q))
                               (λ a → lift (equivFun (sr A nA .snd) a))
```

<!--en-->
**Construction** (`Ω⁺♯Resizing→StableResizing`{.Agda} `Ω⁺♯Resizing→Ω♯Resizing`{.Agda}) Ω⁺♯-resizing implies both halves.

- `Ω⁺♯Resizing→StableResizing`{.Agda} is `codedTruth♯`{.Agda} at the levels of Ω⁺♯, where both the irrefutable hypotheses and the propositions are at level `ℓ-suc ℓ`{.Agda}.
- `Ω⁺♯Resizing→Ω♯Resizing`{.Agda} composes the inverse of the given equivalence with `Ω⁺♯≃Ω♯`{.Agda}, at the stable resizing just obtained.
<!--zh-->
**构造** (`Ω⁺♯Resizing→StableResizing`{.Agda} `Ω⁺♯Resizing→Ω♯Resizing`{.Agda}) Ω⁺♯ 降级蕴涵两半。

- `Ω⁺♯Resizing→StableResizing`{.Agda} 就是取在 Ω⁺♯ 的等级上的 `codedTruth♯`{.Agda}，此时不可反驳的假设与命题都位于等级 `ℓ-suc ℓ`{.Agda}。
- `Ω⁺♯Resizing→Ω♯Resizing`{.Agda} 把给定等价的逆与刚得到的稳定命题降级下的 `Ω⁺♯≃Ω♯`{.Agda} 复合。
<!--ja-->
**構成** (`Ω⁺♯Resizing→StableResizing`{.Agda} `Ω⁺♯Resizing→Ω♯Resizing`{.Agda}) Ω⁺♯ リサイズは二つの半分をともに含意する。

- `Ω⁺♯Resizing→StableResizing`{.Agda} は、Ω⁺♯ のレベルでとった `codedTruth♯`{.Agda} である。そこでは反論不能な仮定も命題もレベル `ℓ-suc ℓ`{.Agda} にある。
- `Ω⁺♯Resizing→Ω♯Resizing`{.Agda} は、与えられた同値の逆と、いま得た安定命題リサイズでの `Ω⁺♯≃Ω♯`{.Agda} を合成する。
<!--/-->

```agda
Ω⁺♯Resizing→StableResizing : ∀ {ℓ} → Ω⁺♯Resizing ℓ → StableResizing ℓ
Ω⁺♯Resizing→StableResizing {ℓ} (Ω , e) = codedTruth♯ {ℓ₀ = ℓ-suc ℓ} {ℓ₁ = ℓ-suc ℓ} Ω e

Ω⁺♯Resizing→Ω♯Resizing : ∀ {ℓ} → Ω⁺♯Resizing ℓ → Ω♯Resizing ℓ
Ω⁺♯Resizing→Ω♯Resizing r = r .fst , compEquiv (invEquiv (r .snd)) (Ω⁺♯≃Ω♯ (Ω⁺♯Resizing→StableResizing r))
```

<!--en-->
**Theorem** (`StableResizing×Ω♯Resizing→Ω⁺♯Resizing`{.Agda}) Conversely, the two halves give Ω⁺♯-resizing back: the small copy of `Ω♯ ℓ`{.Agda} is also a small copy of Ω⁺♯, through `Ω⁺♯≃Ω♯`{.Agda}.
<!--zh-->
**定理** (`StableResizing×Ω♯Resizing→Ω⁺♯Resizing`{.Agda}) 反过来，两半合起来给回 Ω⁺♯ 降级：经由 `Ω⁺♯≃Ω♯`{.Agda}，`Ω♯ ℓ`{.Agda} 的小副本也是 Ω⁺♯ 的小副本。
<!--ja-->
**定理** (`StableResizing×Ω♯Resizing→Ω⁺♯Resizing`{.Agda}) 逆に、二つの半分から Ω⁺♯ リサイズが戻る。`Ω⁺♯≃Ω♯`{.Agda} を通して、`Ω♯ ℓ`{.Agda} の小さな複製は Ω⁺♯ の小さな複製でもある。
<!--/-->

```agda
StableResizing×Ω♯Resizing→Ω⁺♯Resizing : ∀ {ℓ} → StableResizing ℓ → Ω♯Resizing ℓ → Ω⁺♯Resizing ℓ
StableResizing×Ω♯Resizing→Ω⁺♯Resizing sr (X , eX) = X , compEquiv (Ω⁺♯≃Ω♯ sr) (invEquiv eX)
```

<!--en-->
**Corollary** (`Ω⁺♯Resizing↔StableResizing×Ω♯Resizing`{.Agda}) Ω⁺♯-resizing holds exactly when stable resizing and Ω♯-resizing both hold.
<!--zh-->
**推论** (`Ω⁺♯Resizing↔StableResizing×Ω♯Resizing`{.Agda}) Ω⁺♯ 降级成立，当且仅当稳定命题降级与 Ω♯ 降级都成立。
<!--ja-->
**系** (`Ω⁺♯Resizing↔StableResizing×Ω♯Resizing`{.Agda}) Ω⁺♯ リサイズが成り立つのは、安定命題リサイズと Ω♯ リサイズがともに成り立つときであり、そのときに限る。
<!--/-->

```agda
Ω⁺♯Resizing↔StableResizing×Ω♯Resizing : ∀ {ℓ} → (Ω⁺♯Resizing ℓ → StableResizing ℓ × Ω♯Resizing ℓ)
                                             × (StableResizing ℓ × Ω♯Resizing ℓ → Ω⁺♯Resizing ℓ)
Ω⁺♯Resizing↔StableResizing×Ω♯Resizing =
  (λ r → Ω⁺♯Resizing→StableResizing r , Ω⁺♯Resizing→Ω♯Resizing r)
  , λ h → StableResizing×Ω♯Resizing→Ω⁺♯Resizing (h .fst) (h .snd)
```

<!--en-->
The stable and the null principles share their second half, and their first halves are compared through the inclusion. Since Ω⁺♯ lies inside `Ω♯⁺ ℓ`{.Agda}, the null principles restrict to Ω⁺♯.

**Construction** (`NullResizing→StableResizing`{.Agda} `Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda}) Each null principle implies the corresponding stable principle.

- `NullResizing→StableResizing`{.Agda} resizes a stable proposition as a null one, after `lowerNull`{.Agda} has lowered its nullness.
- `Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda} splits Ω♯⁺-resizing into its two halves, turns the first half into stable resizing, and recombines.
<!--zh-->
稳定命题的原理与零化命题的原理有相同的第二半，它们的第一半则经由包含映射相比较。由于 Ω⁺♯ 位于 `Ω♯⁺ ℓ`{.Agda} 之内，零化命题的原理可以限制到 Ω⁺♯ 上。

**构造** (`NullResizing→StableResizing`{.Agda} `Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda}) 每条零化命题的原理都蕴涵相应的稳定命题的原理。

- `NullResizing→StableResizing`{.Agda} 先用 `lowerNull`{.Agda} 降低稳定命题的零化性，再把它当作零化命题来降级。
- `Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda} 把 Ω♯⁺ 降级拆成两半，把第一半变成稳定命题降级，再重新合成。
<!--ja-->
安定な命題の原理と零化命題の原理は後半を共有し、前半どうしは包含写像を通して比較される。Ω⁺♯ は `Ω♯⁺ ℓ`{.Agda} の中にあるので、零化命題についての原理は Ω⁺♯ に制限できる。

**構成** (`NullResizing→StableResizing`{.Agda} `Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda}) 零化命題についての各原理は、対応する安定な命題についての原理を含意する。

- `NullResizing→StableResizing`{.Agda} は、`lowerNull`{.Agda} で零化性を下げたうえで、安定な命題を零化命題としてリサイズする。
- `Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda} は、Ω♯⁺ リサイズを二つの半分に分け、前半を安定命題リサイズに変えてから組み直す。
<!--/-->

```agda
NullResizing→StableResizing : ∀ {ℓ} → NullResizing ℓ → StableResizing ℓ
NullResizing→StableResizing nr A nA = nr A (lowerNull A nA)

Ω♯⁺Resizing→Ω⁺♯Resizing : ∀ {ℓ} → Ω♯⁺Resizing ℓ → Ω⁺♯Resizing ℓ
Ω♯⁺Resizing→Ω⁺♯Resizing r = StableResizing×Ω♯Resizing→Ω⁺♯Resizing
  (NullResizing→StableResizing (Ω♯⁺Resizing→NullResizing r)) (Ω♯⁺Resizing→Ω♯Resizing r)
```

<!--en-->
## What Ω♯-resizing says

The second half has a concrete meaning. Sheafifying the two-element type adds exactly the truth values that are glued along irrefutable propositions, and the result is `Ω♯ ℓ`{.Agda}. The sheafification is presented as a higher inductive type whose constructors glue along irrefutable propositions, like the sheaf existential of the preceding chapter.

**Definition** (`Sh♯`{.Agda}) The sheafification `Sh♯ ℓ X`{.Agda} of a type `X`{.Agda} for the irrefutable propositions at level `ℓ`{.Agda} is generated by the elements `η x`{.Agda} and by gluing a family over an irrefutable `⟨ P ⟩`{.Agda}.
<!--zh-->
## Ω♯ 降级说了什么

第二半有具体的含义。把二元类型层化，恰好添加了沿不可反驳命题粘合而得的那些真值，结果就是 `Ω♯ ℓ`{.Agda}。层化被呈现为一个高阶归纳类型，与上一章的层化存在量化一样，它的构造子沿不可反驳命题粘合。

**定义** (`Sh♯`{.Agda}) 类型 `X`{.Agda} 相对于等级 `ℓ`{.Agda} 上不可反驳命题的层化 `Sh♯ ℓ X`{.Agda}，由元素 `η x`{.Agda} 以及对不可反驳的 `⟨ P ⟩`{.Agda} 上的族的粘合生成。
<!--ja-->
## Ω♯ リサイズが述べること

第二の半分には具体的な意味がある。二元型を層化すると、反論不能な命題に沿って貼り合わされる真理値がちょうど付け加わり、その結果が `Ω♯ ℓ`{.Agda} である。層化は高階帰納型として提示する。前章の層化存在量化と同じく、その構成子は反論不能な命題に沿って貼り合わせる。

**定義** (`Sh♯`{.Agda}) 型 `X`{.Agda} の、レベル `ℓ`{.Agda} の反論不能な命題に関する層化 `Sh♯ ℓ X`{.Agda} は、元 `η x`{.Agda} と、反論不能な `⟨ P ⟩`{.Agda} 上の族の貼り合わせによって生成される。
<!--/-->

```agda
data Sh♯ {ℓx} (ℓ : Level) (X : Type ℓx) : Type (ℓ-max ℓx (ℓ-suc ℓ)) where
  η      : X → Sh♯ ℓ X
  glue   : (P : hProp ℓ) → isIrrefutable P → (⟨ P ⟩ → Sh♯ ℓ X) → Sh♯ ℓ X
```

<!--en-->
Three path constructors impose the laws of a sheaf: `glue-β`{.Agda} makes a glued element agree with each member of its family, `sep`{.Agda} identifies two elements that are equal under an irrefutable hypothesis, and `trunc`{.Agda} truncates the type to a set.
<!--zh-->
三个路径构造子施加[层]{.term-ref #sheaf}的规律：`glue-β`{.Agda} 使粘合的元素与其族的每个成员一致，`sep`{.Agda} 把在不可反驳的假设下相等的两个元素等同起来，`trunc`{.Agda} 把类型截断为集合。
<!--ja-->
三つのパス構成子が層の法則を課す。`glue-β`{.Agda} は貼り合わせた元をその族の各成員と一致させ、`sep`{.Agda} は反論不能な仮定のもとで等しい二つの元を同一視し、`trunc`{.Agda} は型を集合へ切り詰める。
<!--/-->

```agda
  glue-β : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → Sh♯ ℓ X) (p : ⟨ P ⟩) → glue P d h ≡ h p
  sep    : (P : hProp ℓ) → isIrrefutable P → (x y : Sh♯ ℓ X) → (⟨ P ⟩ → x ≡ y) → x ≡ y
  trunc  : isSet (Sh♯ ℓ X)
```

<!--en-->
The constructor `glue`{.Agda} quantifies over `hProp ℓ`{.Agda}, which lives at level `ℓ-suc ℓ`{.Agda}. So `Sh♯ ℓ X`{.Agda} lies at level `ℓ-suc ℓ`{.Agda} even when `X`{.Agda} is as small as the Booleans.

**Construction** (`Sh♯-rec`{.Agda}) A map from `X`{.Agda} into a set `Y`{.Agda} that is a sheaf extends to `Sh♯ ℓ X`{.Agda}: gluing and separation go to `glueSheaf`{.Agda} and `sepSheaf`{.Agda} of `Y`{.Agda}, and the truncation to the set structure of `Y`{.Agda}. Its law `Sh♯-rec-glue`{.Agda} at a glued element is `glueSheaf-β`{.Agda}.
<!--zh-->
构造子 `glue`{.Agda} 量化 `hProp ℓ`{.Agda}，而后者位于等级 `ℓ-suc ℓ`{.Agda}。所以即使 `X`{.Agda} 小如布尔类型，`Sh♯ ℓ X`{.Agda} 也位于等级 `ℓ-suc ℓ`{.Agda}。

**构造** (`Sh♯-rec`{.Agda}) 从 `X`{.Agda} 到一个本身是[层]{.term-ref #sheaf}的集合 `Y`{.Agda} 的映射可以延拓到 `Sh♯ ℓ X`{.Agda}：粘合与分离分别送到 `Y`{.Agda} 的 `glueSheaf`{.Agda} 与 `sepSheaf`{.Agda}，截断送到 `Y`{.Agda} 的集合结构。它在粘合元素处的规律 `Sh♯-rec-glue`{.Agda} 就是 `glueSheaf-β`{.Agda}。
<!--ja-->
構成子 `glue`{.Agda} は `hProp ℓ`{.Agda} を量化し、これはレベル `ℓ-suc ℓ`{.Agda} にある。したがって `X`{.Agda} がブール型ほど小さくても、`Sh♯ ℓ X`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} にある。

**構成** (`Sh♯-rec`{.Agda}) `X`{.Agda} から、層である集合 `Y`{.Agda} への写像は `Sh♯ ℓ X`{.Agda} へ延長される。貼り合わせと分離は `Y`{.Agda} の `glueSheaf`{.Agda} と `sepSheaf`{.Agda} へ、切り詰めは `Y`{.Agda} の集合の構造へ送られる。貼り合わせた元での法則 `Sh♯-rec-glue`{.Agda} は `glueSheaf-β`{.Agda} である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ ℓx ℓy} {X : Type ℓx} {Y : Type ℓy} (setY : isSet Y) (sY : isSheaf ℓ Y) (f : X → Y) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Sh♯-rec : Sh♯ ℓ X → Y
  Sh♯-rec (η x) = f x
  Sh♯-rec (glue P d h) = glueSheaf sY P d (λ p → Sh♯-rec (h p))
```

<!--en-->
The path constructors go to the corresponding laws of the sheaf `Y`{.Agda}, and the truncation goes to the set structure `setY`{.Agda}.
<!--zh-->
路径构造子送到[层]{.term-ref #sheaf} `Y`{.Agda} 的对应规律，截断送到集合结构 `setY`{.Agda}。
<!--ja-->
パスの構成子は層 `Y`{.Agda} の対応する法則へ、切り詰めは集合の構造 `setY`{.Agda} へ送られる。
<!--/-->

```agda
  Sh♯-rec (glue-β P d h p i) = glueSheaf-β sY P d (λ p → Sh♯-rec (h p)) p i
  Sh♯-rec (sep P d x y k i) = sepSheaf sY P d (Sh♯-rec x) (Sh♯-rec y) (λ p j → Sh♯-rec (k p j)) i
  Sh♯-rec (trunc x y p q i j) = setY (Sh♯-rec x) (Sh♯-rec y) (cong Sh♯-rec p) (cong Sh♯-rec q) i j
```

<!--en-->
At a glued element the law is the gluing law of `Y`{.Agda}.
<!--zh-->
在粘合元素处，规律就是 `Y`{.Agda} 的粘合律。
<!--ja-->
貼り合わせた元での法則は、`Y`{.Agda} の貼り合わせ則である。
<!--/-->

```agda
  Sh♯-rec-glue : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → Sh♯ ℓ X) (p : ⟨ P ⟩)
               → Sh♯-rec (glue P d h) ≡ Sh♯-rec (h p)
  Sh♯-rec-glue P d h p = glueSheaf-β sY P d (λ p → Sh♯-rec (h p)) p
```

</div>
</details>

<!--en-->
**Lemma** (`Sh♯-elimProp`{.Agda}) A family of propositions over `Sh♯ ℓ X`{.Agda} holds everywhere once it holds at each `η x`{.Agda} and passes from a family over an irrefutable `⟨ P ⟩`{.Agda} to its gluing. The path constructors need no cases: a family of propositions takes them to dependent paths by `isProp→PathP`{.Agda} and `isProp→SquareP`{.Agda}.
<!--zh-->
**引理** (`Sh♯-elimProp`{.Agda}) `Sh♯ ℓ X`{.Agda} 上的命题族，只要在每个 `η x`{.Agda} 处成立，并且能从不可反驳的 `⟨ P ⟩`{.Agda} 上的族传到它的粘合，就处处成立。路径构造子无需分情形：命题族由 `isProp→PathP`{.Agda} 与 `isProp→SquareP`{.Agda} 把它们送到依值路径。
<!--ja-->
**補題** (`Sh♯-elimProp`{.Agda}) `Sh♯ ℓ X`{.Agda} 上の命題の族は、各 `η x`{.Agda} で成り立ち、反論不能な `⟨ P ⟩`{.Agda} 上の族からその貼り合わせへ移るならば、至るところで成り立つ。パス構成子に場合分けは要らない。命題の族は `isProp→PathP`{.Agda} と `isProp→SquareP`{.Agda} によってそれらを依存パスに送る。
<!--/-->

```agda
open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
```

<!--en-->
The statement takes a family `Z`{.Agda} of propositions over `Sh♯ ℓ X`{.Agda}, a case `e`{.Agda} for the points `η x`{.Agda}, and a case `g`{.Agda} for gluing.
<!--zh-->
陈述取 `Sh♯ ℓ X`{.Agda} 上的一族命题 `Z`{.Agda}，点 `η x`{.Agda} 的情形 `e`{.Agda}，以及粘合的情形 `g`{.Agda}。
<!--ja-->
主張は、`Sh♯ ℓ X`{.Agda} 上の命題の族 `Z`{.Agda}、点 `η x`{.Agda} の場合 `e`{.Agda}、貼り合わせの場合 `g`{.Agda} を取る。
<!--/-->

```agda
Sh♯-elimProp : ∀ {ℓ ℓx ℓz} {X : Type ℓx} {Z : Sh♯ ℓ X → Type ℓz} → ((s : Sh♯ ℓ X) → isProp (Z s))
             → ((x : X) → Z (η x))
             → ((P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → Sh♯ ℓ X)
                → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h))
             → (s : Sh♯ ℓ X) → Z s
```

<!--en-->
The first two constructors use the cases directly: `η x`{.Agda} uses `e`{.Agda}, and `glue P d h`{.Agda} uses `g`{.Agda} on the recursive results.
<!--zh-->
前两个构造子直接使用这两个情形：`η x`{.Agda} 用 `e`{.Agda}，`glue P d h`{.Agda} 把 `g`{.Agda} 作用于递归得到的结果。
<!--ja-->
最初の二つの構成子は場合を直接用いる。`η x`{.Agda} は `e`{.Agda} を、`glue P d h`{.Agda} は再帰の結果に `g`{.Agda} を用いる。
<!--/-->

```agda
Sh♯-elimProp pZ e g (η x) = e x
Sh♯-elimProp pZ e g (glue P d h) = g P d h (λ p → Sh♯-elimProp pZ e g (h p))
```

<!--en-->
For `glue-β`{.Agda} and `sep`{.Agda}, `isProp→PathP`{.Agda} supplies the dependent path from the two endpoints.
<!--zh-->
对 `glue-β`{.Agda} 与 `sep`{.Agda}，`isProp→PathP`{.Agda} 由两个端点给出依值路径。
<!--ja-->
`glue-β`{.Agda} と `sep`{.Agda} では、`isProp→PathP`{.Agda} が両端点から依存パスを与える。
<!--/-->

```agda
Sh♯-elimProp pZ e g (glue-β P d h p i) =
  isProp→PathP (λ i → pZ (glue-β P d h p i))
    (g P d h (λ p → Sh♯-elimProp pZ e g (h p))) (Sh♯-elimProp pZ e g (h p)) i
Sh♯-elimProp pZ e g (sep P d x y k i) =
  isProp→PathP (λ i → pZ (sep P d x y k i)) (Sh♯-elimProp pZ e g x) (Sh♯-elimProp pZ e g y) i
```

<!--en-->
For `trunc`{.Agda}, `isProp→SquareP`{.Agda} fills the square from its four sides.
<!--zh-->
对 `trunc`{.Agda}，`isProp→SquareP`{.Agda} 由四条边填满方块。
<!--ja-->
`trunc`{.Agda} では、`isProp→SquareP`{.Agda} が四辺から正方形を埋める。
<!--/-->

```agda
Sh♯-elimProp pZ e g (trunc x y p q i j) =
  isProp→SquareP (λ i j → pZ (trunc x y p q i j))
    (λ _ → Sh♯-elimProp pZ e g x) (λ _ → Sh♯-elimProp pZ e g y)
    (cong (Sh♯-elimProp pZ e g) p) (cong (Sh♯-elimProp pZ e g) q) i j
```

<!--en-->
**Theorem** (`Bool♯≃Ω♯`{.Agda}) The sheafified Booleans `Sh♯ ℓ Bool`{.Agda} are equivalent to the small truth values `Ω♯ ℓ`{.Agda}.
<!--zh-->
**定理** (`Bool♯≃Ω♯`{.Agda}) 层化的布尔类型 `Sh♯ ℓ Bool`{.Agda} 等价于小真值 `Ω♯ ℓ`{.Agda}。
<!--ja-->
**定理** (`Bool♯≃Ω♯`{.Agda}) 層化したブール型 `Sh♯ ℓ Bool`{.Agda} は小さな真理値 `Ω♯ ℓ`{.Agda} と同値である。
<!--/-->

```agda
Bool♯≃Ω♯ : ∀ {ℓ} → Sh♯ ℓ Bool ≃ Ω♯ ℓ
```

<!--en-->
**Proof** The forward map `toΩ♯`{.Agda} extends `bit`{.Agda}, which sends `true`{.Agda} to truth and `false`{.Agda} to falsity, by `Sh♯-rec`{.Agda} into the sheaf `Ω♯ ℓ`{.Agda}. The inverse `fromΩ♯`{.Agda} glues a truth value `Q`{.Agda} along its irrefutable decision `decProp`{.Agda}: `η true`{.Agda} where `Q`{.Agda} holds and `η false`{.Agda} where it is refuted. Going to `Ω♯ ℓ`{.Agda} and back returns `Q`{.Agda}: under a proof of `Q`{.Agda} the glued value computes to truth, and under a refutation to falsity, so the two implications hold under the irrefutable decision and the nullness of each side removes it. Going to `Sh♯ ℓ Bool`{.Agda} and back is proved by `Sh♯-elimProp`{.Agda}. At `η true`{.Agda} and `η false`{.Agda}, separation along the decision of truth or of falsity reduces the claim to `glue-β`{.Agda}; at a glued element it follows from the case of each member, again by separation.
<!--zh-->
**证明** 正向映射 `toΩ♯`{.Agda} 用 `Sh♯-rec`{.Agda} 把 `bit`{.Agda} 延拓到[层]{.term-ref #sheaf} `Ω♯ ℓ`{.Agda} 中，`bit`{.Agda} 把 `true`{.Agda} 送到真，把 `false`{.Agda} 送到假。逆映射 `fromΩ♯`{.Agda} 沿真值 `Q`{.Agda} 的不可反驳的判定 `decProp`{.Agda} 粘合：`Q`{.Agda} 成立处取 `η true`{.Agda}，被反驳处取 `η false`{.Agda}。先到 `Ω♯ ℓ`{.Agda} 再回来得回 `Q`{.Agda}：在 `Q`{.Agda} 的证明之下，粘合的值计算为真，在反驳之下计算为假，所以两个蕴涵在不可反驳的判定之下成立，而两边的零化性去掉这个假设。先到 `Sh♯ ℓ Bool`{.Agda} 再回来由 `Sh♯-elimProp`{.Agda} 证明。在 `η true`{.Agda} 与 `η false`{.Agda} 处，沿真或假的判定作分离，把论断化归为 `glue-β`{.Agda}；在粘合元素处，它由每个成员的情形得出，同样借助分离。
<!--ja-->
**証明** 順方向の写像 `toΩ♯`{.Agda} は、`true`{.Agda} を真に、`false`{.Agda} を偽に送る `bit`{.Agda} を、`Sh♯-rec`{.Agda} で層 `Ω♯ ℓ`{.Agda} へ延長したものである。逆写像 `fromΩ♯`{.Agda} は真理値 `Q`{.Agda} をその反論不能な判定 `decProp`{.Agda} に沿って貼り合わせる。`Q`{.Agda} が成り立つところでは `η true`{.Agda}、反駁されるところでは `η false`{.Agda} をとる。`Ω♯ ℓ`{.Agda} へ行って戻ると `Q`{.Agda} に戻る。`Q`{.Agda} の証明のもとでは貼り合わせた値は真に、反駁のもとでは偽に計算されるので、二つの含意は反論不能な判定のもとで成り立ち、両辺の零化性がその仮定を取り除く。`Sh♯ ℓ Bool`{.Agda} へ行って戻る向きは `Sh♯-elimProp`{.Agda} で証明する。`η true`{.Agda} と `η false`{.Agda} では、真または偽の判定に沿った分離が主張を `glue-β`{.Agda} に帰着させる。貼り合わせた元では、各成員の場合から、やはり分離によって従う。
<!--/-->

```agda
Bool♯≃Ω♯ {ℓ} = isoToEquiv (iso toΩ♯ fromΩ♯ to-from from-to)
  where
  sΩ♯ : isSheaf ℓ (Ω♯ ℓ)
  sΩ♯ = isSheafHProp♯ {ℓ} {ℓ}
```

<!--en-->
The map `bit`{.Agda} sends `true`{.Agda} to truth and `false`{.Agda} to falsity. Extending it by `Sh♯-rec`{.Agda} into the sheaf `Ω♯ ℓ`{.Agda} gives the forward map `toΩ♯`{.Agda}.
<!--zh-->
映射 `bit`{.Agda} 把 `true`{.Agda} 送到真，把 `false`{.Agda} 送到假。用 `Sh♯-rec`{.Agda} 把它延拓到[层]{.term-ref #sheaf} `Ω♯ ℓ`{.Agda} 中，就得到正向映射 `toΩ♯`{.Agda}。
<!--ja-->
写像 `bit`{.Agda} は `true`{.Agda} を真に、`false`{.Agda} を偽に送る。これを `Sh♯-rec`{.Agda} で層 `Ω♯ ℓ`{.Agda} へ延長すると、順方向の写像 `toΩ♯`{.Agda} が得られる。
<!--/-->

```agda
  bit : Bool → Ω♯ ℓ
  bit true  = ⊤ , null⊤ ℓ
  bit false = ⊥ , null⊥ ℓ
  toΩ♯ : Sh♯ ℓ Bool → Ω♯ ℓ
  toΩ♯ = Sh♯-rec (isSetHProp♯ ℓ ℓ) sΩ♯ bit
```

<!--en-->
To go back, the function `pick`{.Agda} chooses `η true`{.Agda} when `Q`{.Agda} holds and `η false`{.Agda} when it is refuted. The map `fromΩ♯`{.Agda} glues these choices along the irrefutable decision `decProp (Q .fst)`{.Agda}.
<!--zh-->
为了返回，函数 `pick`{.Agda} 在 `Q`{.Agda} 成立时取 `η true`{.Agda}，被反驳时取 `η false`{.Agda}。映射 `fromΩ♯`{.Agda} 沿不可反驳的判定 `decProp (Q .fst)`{.Agda} 粘合这些选择。
<!--ja-->
戻るために、関数 `pick`{.Agda} は `Q`{.Agda} が成り立つとき `η true`{.Agda}、反駁されるとき `η false`{.Agda} を選ぶ。写像 `fromΩ♯`{.Agda} は、反論不能な判定 `decProp (Q .fst)`{.Agda} に沿ってこれらの選択を貼り合わせる。
<!--/-->

```agda
  pick : (Q : Ω♯ ℓ) → ⟨ decProp (Q .fst) ⟩ → Sh♯ ℓ Bool
  pick Q = ⊎-rec (λ _ → η true) (λ _ → η false)
  fromΩ♯ : Ω♯ ℓ → Sh♯ ℓ Bool
  fromΩ♯ Q = glue (decProp (Q .fst)) (irrefutableDec (Q .fst)) (pick Q)
```

<!--en-->
For the round trip through `Ω♯ ℓ`{.Agda}, fix `T`{.Agda}. The two truth values are equal once they imply each other, which `Ω♯≡`{.Agda} turns into a path. The implications are `fwd`{.Agda} and `bwd`{.Agda}.
<!--zh-->
对经过 `Ω♯ ℓ`{.Agda} 的往返，固定 `T`{.Agda}。两个真值只要互相蕴涵就相等，`Ω♯≡`{.Agda} 把这变成路径。两个蕴涵是 `fwd`{.Agda} 与 `bwd`{.Agda}。
<!--ja-->
`Ω♯ ℓ`{.Agda} を通る往復について、`T`{.Agda} を固定する。二つの真理値は、互いに他を含意すれば等しく、`Ω♯≡`{.Agda} がそれをパスに変える。含意は `fwd`{.Agda} と `bwd`{.Agda} である。
<!--/-->

```agda
  to-from : (T : Ω♯ ℓ) → toΩ♯ (fromΩ♯ T) ≡ T
  to-from T = Ω♯≡ fwd bwd
    where
```

<!--en-->
Write `P`{.Agda} for the decision of `T`{.Agda} and `d`{.Agda} for its irrefutability. The gluing law of `Sh♯-rec`{.Agda} gives `β`{.Agda}: under each member `s`{.Agda} of the decision, `toΩ♯ (fromΩ♯ T)`{.Agda} equals `toΩ♯ (pick T s)`{.Agda}.
<!--zh-->
记 `P`{.Agda} 为 `T`{.Agda} 的判定，`d`{.Agda} 为它的不可反驳性。`Sh♯-rec`{.Agda} 的粘合律给出 `β`{.Agda}：在判定的每个成员 `s`{.Agda} 之下，`toΩ♯ (fromΩ♯ T)`{.Agda} 等于 `toΩ♯ (pick T s)`{.Agda}。
<!--ja-->
`P`{.Agda} を `T`{.Agda} の判定、`d`{.Agda} をその反論不能性とする。`Sh♯-rec`{.Agda} の貼り合わせ則が `β`{.Agda} を与える。判定の各成員 `s`{.Agda} のもとで、`toΩ♯ (fromΩ♯ T)`{.Agda} は `toΩ♯ (pick T s)`{.Agda} に等しい。
<!--/-->

```agda
    P = decProp (T .fst)
    d = irrefutableDec (T .fst)
    β : (s : ⟨ P ⟩) → toΩ♯ (fromΩ♯ T) ≡ toΩ♯ (pick T s)
    β = Sh♯-rec-glue (isSetHProp♯ ℓ ℓ) sΩ♯ bit P d (pick T)
```

<!--en-->
For the forward implication, `T`{.Agda} is null, so it suffices to prove `T`{.Agda} under the irrefutable decision `P`{.Agda}, by the function `which`{.Agda}.
<!--zh-->
对于正向蕴涵，`T`{.Agda} 是零化命题，所以只需在不可反驳的判定 `P`{.Agda} 之下用函数 `which`{.Agda} 证明 `T`{.Agda}。
<!--ja-->
順方向の含意では、`T`{.Agda} は零化命題なので、反論不能な判定 `P`{.Agda} のもとで関数 `which`{.Agda} により `T`{.Agda} を示せばよい。
<!--/-->

```agda
    fwd : ⟨ toΩ♯ (fromΩ♯ T) ⟩♯ → ⟨ T ⟩♯
    fwd t = T .snd P d which
      where
```

<!--en-->
If `T`{.Agda} holds by `q`{.Agda}, we are done. If `T`{.Agda} is refuted by `nq`{.Agda}, the glued value computes to falsity by `β (inr nq)`{.Agda}, so the hypothesis `t`{.Agda} is absurd.
<!--zh-->
若 `T`{.Agda} 由 `q`{.Agda} 成立，则已完成。若 `T`{.Agda} 被 `nq`{.Agda} 反驳，则粘合的值由 `β (inr nq)`{.Agda} 计算为假，所以假设 `t`{.Agda} 是荒谬的。
<!--ja-->
`T`{.Agda} が `q`{.Agda} によって成り立つなら、示せている。`T`{.Agda} が `nq`{.Agda} によって反駁されるなら、貼り合わせた値は `β (inr nq)`{.Agda} によって偽に計算されるので、仮定 `t`{.Agda} は矛盾する。
<!--/-->

```agda
      which : ⟨ P ⟩ → ⟨ T ⟩♯
      which (inl q)  = q
      which (inr nq) = ⊥*-rec (subst ⟨_⟩♯ (β (inr nq)) t)
```

<!--en-->
For the converse, the glued truth value is null, so again it suffices to work under the decision `P`{.Agda}, with another function `which`{.Agda}.
<!--zh-->
对于反方向，粘合的真值是零化命题，所以同样只需在判定 `P`{.Agda} 之下，用另一个函数 `which`{.Agda} 来处理。
<!--ja-->
逆向きでは、貼り合わせた真理値は零化命題なので、やはり判定 `P`{.Agda} のもとで、別の関数 `which`{.Agda} によって示せばよい。
<!--/-->

```agda
    bwd : ⟨ T ⟩♯ → ⟨ toΩ♯ (fromΩ♯ T) ⟩♯
    bwd q = toΩ♯ (fromΩ♯ T) .snd P d which
      where
```

<!--en-->
If `T`{.Agda} holds by `q'`{.Agda}, the glued value computes to truth by `β (inl q')`{.Agda}, and `tt*`{.Agda} proves it. If `T`{.Agda} is refuted by `nq`{.Agda}, then `nq q`{.Agda} is absurd.
<!--zh-->
若 `T`{.Agda} 由 `q'`{.Agda} 成立，则粘合的值由 `β (inl q')`{.Agda} 计算为真，`tt*`{.Agda} 证明它。若 `T`{.Agda} 被 `nq`{.Agda} 反驳，则 `nq q`{.Agda} 是荒谬的。
<!--ja-->
`T`{.Agda} が `q'`{.Agda} によって成り立つなら、貼り合わせた値は `β (inl q')`{.Agda} によって真に計算され、`tt*`{.Agda} がそれを証明する。`T`{.Agda} が `nq`{.Agda} によって反駁されるなら、`nq q`{.Agda} は矛盾する。
<!--/-->

```agda
      which : ⟨ P ⟩ → ⟨ toΩ♯ (fromΩ♯ T) ⟩♯
      which (inl q') = subst ⟨_⟩♯ (sym (β (inl q'))) tt*
      which (inr nq) = ⊥₀-rec (nq q)
```

<!--en-->
The round trip through `Sh♯ ℓ Bool`{.Agda} is a proposition, so `Sh♯-elimProp`{.Agda} proves it, with a case `ηCase`{.Agda} for points and a case `glueCase`{.Agda} for gluing.
<!--zh-->
经过 `Sh♯ ℓ Bool`{.Agda} 的往返是命题，所以 `Sh♯-elimProp`{.Agda} 证明它，其中点的情形是 `ηCase`{.Agda}，粘合的情形是 `glueCase`{.Agda}。
<!--ja-->
`Sh♯ ℓ Bool`{.Agda} を通る往復は命題なので、`Sh♯-elimProp`{.Agda} で証明する。点の場合が `ηCase`{.Agda}、貼り合わせの場合が `glueCase`{.Agda} である。
<!--/-->

```agda
  from-to : (b : Sh♯ ℓ Bool) → fromΩ♯ (toΩ♯ b) ≡ b
  from-to = Sh♯-elimProp (λ b → trunc _ b) ηCase glueCase
    where
```

<!--en-->
At `η true`{.Agda}, separation along the decision of truth reduces the claim to the gluing law `glue-β`{.Agda}.
<!--zh-->
在 `η true`{.Agda} 处，沿真的判定作分离，把论断化归为粘合律 `glue-β`{.Agda}。
<!--ja-->
`η true`{.Agda} では、真の判定に沿った分離が主張を貼り合わせ則 `glue-β`{.Agda} に帰着させる。
<!--/-->

```agda
    ηCase : (x : Bool) → fromΩ♯ (bit x) ≡ η x
    ηCase true = sep P d _ _ k
      where
```

<!--en-->
Under a proof `t`{.Agda} of truth the gluing law applies, and a refutation `n`{.Agda} of truth is absurd by `n tt*`{.Agda}.
<!--zh-->
在真的证明 `t`{.Agda} 之下，粘合律适用；真的反驳 `n`{.Agda} 则由 `n tt*`{.Agda} 是荒谬的。
<!--ja-->
真の証明 `t`{.Agda} のもとでは貼り合わせ則が適用され、真の反駁 `n`{.Agda} は `n tt*`{.Agda} によって矛盾する。
<!--/-->

```agda
      P = decProp (⊤ {ℓ})
      d = irrefutableDec (⊤ {ℓ})
      k : ⟨ P ⟩ → fromΩ♯ (bit true) ≡ η true
      k (inl t) = glue-β P d (pick (bit true)) (inl t)
      k (inr n) = ⊥₀-rec (n tt*)
```

<!--en-->
At `η false`{.Agda}, the same argument runs with the decision of falsity.
<!--zh-->
在 `η false`{.Agda} 处，同样的论证以假的判定进行。
<!--ja-->
`η false`{.Agda} では、同じ議論が偽の判定で進む。
<!--/-->

```agda
    ηCase false = sep P d _ _ k
      where
```

<!--en-->
Now a proof `t`{.Agda} of falsity is absurd by `⊥*-rec t`{.Agda}, and a refutation `n`{.Agda} of falsity gives the gluing law.
<!--zh-->
现在假的证明 `t`{.Agda} 由 `⊥*-rec t`{.Agda} 是荒谬的，假的反驳 `n`{.Agda} 则给出粘合律。
<!--ja-->
今度は、偽の証明 `t`{.Agda} は `⊥*-rec t`{.Agda} によって矛盾し、偽の反駁 `n`{.Agda} が貼り合わせ則を与える。
<!--/-->

```agda
      P = decProp (⊥ {ℓ})
      d = irrefutableDec (⊥ {ℓ})
      k : ⟨ P ⟩ → fromΩ♯ (bit false) ≡ η false
      k (inl t) = ⊥*-rec t
      k (inr n) = glue-β P d (pick (bit false)) (inr n)
```

<!--en-->
At a glued element, the induction hypothesis `ih`{.Agda} handles each member. Separation along the irrefutable `P`{.Agda} reduces the claim to one equation per proof `p`{.Agda}, assembled from the gluing law of `Sh♯-rec`{.Agda}, then `ih p`{.Agda}, then the inverse of `glue-β`{.Agda}.
<!--zh-->
在粘合元素处，归纳假设 `ih`{.Agda} 处理每个成员。沿不可反驳的 `P`{.Agda} 作分离，把论断化归为每个证明 `p`{.Agda} 下的一个等式，它依次由 `Sh♯-rec`{.Agda} 的粘合律、`ih p`{.Agda} 以及 `glue-β`{.Agda} 的逆拼成。
<!--ja-->
貼り合わせた元では、帰納法の仮定 `ih`{.Agda} が各成員を処理する。反論不能な `P`{.Agda} に沿った分離が、主張を各証明 `p`{.Agda} のもとでの一つの等式に帰着させ、それは `Sh♯-rec`{.Agda} の貼り合わせ則、`ih p`{.Agda}、`glue-β`{.Agda} の逆を順に連ねたものである。
<!--/-->

```agda
    glueCase : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → Sh♯ ℓ Bool)
             → ((p : ⟨ P ⟩) → fromΩ♯ (toΩ♯ (h p)) ≡ h p)
             → fromΩ♯ (toΩ♯ (glue P d h)) ≡ glue P d h
    glueCase P d h ih = sep P d _ _ λ p →
      cong fromΩ♯ (Sh♯-rec-glue (isSetHProp♯ ℓ ℓ) sΩ♯ bit P d h p) ∙ ih p ∙ sym (glue-β P d h p)
```

<!--en-->
So Ω♯-resizing says that the sheafified Booleans are small. A further fact concerns its internal form.

**Lemma** (`nullΩ♯Resizing`{.Agda}) Ω♯-resizing is a null proposition: its internal form says nothing less than the external one.
<!--zh-->
所以 Ω♯ 降级说的是：层化的布尔类型是小的。另一个事实涉及它的内部形式。

**引理** (`nullΩ♯Resizing`{.Agda}) Ω♯ 降级是零化命题：它的内部形式说的并不比外部形式少。
<!--ja-->
したがって Ω♯ リサイズは、層化したブール型が小さいことを述べている。もう一つの事実は、その内部の形にかかわる。

**補題** (`nullΩ♯Resizing`{.Agda}) Ω♯ リサイズは零化命題である。その内部の形は外部の形より少ないことを述べてはいない。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( retEq )

nullΩ♯Resizing : ∀ {ℓ} → isNull ℓ (Ω♯Resizing ℓ , isPropIsEssSmall (Ω♯ ℓ))
```

<!--en-->
**Proof** Let an irrefutable `P`{.Agda} and a small copy `h p`{.Agda} for each `p : ⟨ P ⟩`{.Agda} be given. The small type is the type of dependent functions over `⟨ P ⟩`{.Agda} into the copies. A function is sent to the gluing of its values in `Ω♯ ℓ`{.Agda}, and a truth value `Q`{.Agda} to the function of its preimages. One round trip is `glueHProp♯-β`{.Agda} under each `p`{.Agda}; the other glues a constant family, which `sepHProp♯`{.Agda} identifies with its value.
<!--zh-->
**证明** 给定不可反驳的 `P`{.Agda}，以及对每个 `p : ⟨ P ⟩`{.Agda} 的小副本 `h p`{.Agda}。小类型取为 `⟨ P ⟩`{.Agda} 上取值于这些副本的依值函数类型。函数被送到它的值在 `Ω♯ ℓ`{.Agda} 中的粘合，真值 `Q`{.Agda} 被送到由它的原像构成的函数。一条往返是在每个 `p`{.Agda} 之下的 `glueHProp♯-β`{.Agda}；另一条粘合一个常值族，`sepHProp♯`{.Agda} 把它等同于它的值。
<!--ja-->
**証明** 反論不能な `P`{.Agda} と、各 `p : ⟨ P ⟩`{.Agda} についての小さな複製 `h p`{.Agda} が与えられたとする。小さな型は、`⟨ P ⟩`{.Agda} 上でそれらの複製に値をとる依存関数の型である。関数はその値の `Ω♯ ℓ`{.Agda} での貼り合わせに、真理値 `Q`{.Agda} はその逆像からなる関数に送られる。一方の往復は各 `p`{.Agda} のもとでの `glueHProp♯-β`{.Agda} であり、他方は定値の族を貼り合わせたもので、`sepHProp♯`{.Agda} がそれをその値と同一視する。
<!--/-->

```agda
nullΩ♯Resizing {ℓ} P d h = X , isoToEquiv (iso to from sec ret)
  where
  X : Type ℓ
  X = (p : ⟨ P ⟩) → h p .fst
```

<!--en-->
The equivalences `e p`{.Agda} are the given small copies. The function `to`{.Agda} glues the images of a family of copies along the irrefutable `P`{.Agda}.
<!--zh-->
等价 `e p`{.Agda} 就是给定的小副本。函数 `to`{.Agda} 沿不可反驳的 `P`{.Agda} 粘合一族副本的像。
<!--ja-->
同値 `e p`{.Agda} は、与えられた小さな複製である。関数 `to`{.Agda} は、複製の族の像を反論不能な `P`{.Agda} に沿って貼り合わせる。
<!--/-->

```agda
  e : (p : ⟨ P ⟩) → h p .fst ≃ Ω♯ ℓ
  e p = h p .snd
  to : X → Ω♯ ℓ
  to f = glueHProp♯ {ℓ} {ℓ} P d (λ p → equivFun (e p) (f p))
```

<!--en-->
Conversely, `from`{.Agda} sends a truth value `Q`{.Agda} to its preimage under each `e p`{.Agda}.
<!--zh-->
反过来，`from`{.Agda} 把真值 `Q`{.Agda} 送到它在每个 `e p`{.Agda} 下的原像。
<!--ja-->
逆に、`from`{.Agda} は真理値 `Q`{.Agda} を、各 `e p`{.Agda} による逆像に送る。
<!--/-->

```agda
  from : Ω♯ ℓ → X
  from Q p = invEq (e p) Q
```

<!--en-->
One round trip applies `secEq (e p) Q`{.Agda} under each `p`{.Agda}. It then glues a constant family, which `sepHProp♯`{.Agda} identifies with `Q`{.Agda} through the gluing law.
<!--zh-->
一条往返在每个 `p`{.Agda} 之下使用 `secEq (e p) Q`{.Agda}，然后粘合一个常值族，`sepHProp♯`{.Agda} 借助粘合律把它等同于 `Q`{.Agda}。
<!--ja-->
一方の往復は各 `p`{.Agda} のもとで `secEq (e p) Q`{.Agda} を用い、次に定値の族を貼り合わせる。`sepHProp♯`{.Agda} が貼り合わせ則を通してそれを `Q`{.Agda} と同一視する。
<!--/-->

```agda
  sec : (Q : Ω♯ ℓ) → to (from Q) ≡ Q
  sec Q = cong (glueHProp♯ {ℓ} {ℓ} P d) (funExt λ p → secEq (e p) Q)
        ∙ sepHProp♯ {ℓ} {ℓ} P d (glueHProp♯ {ℓ} {ℓ} P d (λ _ → Q)) Q
            (glueHProp♯-β {ℓ} {ℓ} P d (λ _ → Q))
```

<!--en-->
The other round trip is `glueHProp♯-β`{.Agda} at each `p`{.Agda}, followed by `retEq (e p) (f p)`{.Agda}.
<!--zh-->
另一条往返是在每个 `p`{.Agda} 处的 `glueHProp♯-β`{.Agda}，再接 `retEq (e p) (f p)`{.Agda}。
<!--ja-->
他方の往復は、各 `p`{.Agda} での `glueHProp♯-β`{.Agda} に `retEq (e p) (f p)`{.Agda} を続けたものである。
<!--/-->

```agda
  ret : (f : X) → from (to f) ≡ f
  ret f = funExt λ p →
    cong (invEq (e p)) (glueHProp♯-β {ℓ} {ℓ} P d (λ p' → equivFun (e p') (f p')) p) ∙ retEq (e p) (f p)
```

<!--en-->
In the language of topos theory, the null propositions are the propositions that are sheaves for the double-negation topology, and their logic is that of the subtopos of double-negation sheaves. That subtopos is Boolean, and in a Boolean topos the subobject classifier is the coproduct 1 + 1. Here that classifier appears twice: as the sheafification `Sh♯ ℓ Bool`{.Agda} of the two-element type, which is `Ω♯ ℓ`{.Agda} by `Bool♯≃Ω♯`{.Agda}, and as `Ω♯⁺ ℓ`{.Agda}, which agrees with it under null resizing. Ω♯⁺-resizing says that this Boolean classifier is small.
<!--zh-->
用拓扑斯理论的语言说，零化命题是对双重否定拓扑为[层]{.term-ref #sheaf}的命题，它们的逻辑就是双重否定[层]{.term-ref #sheaf}这个子拓扑斯的逻辑。这个子拓扑斯是布尔的，而在布尔拓扑斯中，子对象分类子是余积 1 + 1。这里这个分类子出现了两次：一次是二元类型的层化 `Sh♯ ℓ Bool`{.Agda}，由 `Bool♯≃Ω♯`{.Agda} 知它就是 `Ω♯ ℓ`{.Agda}；另一次是 `Ω♯⁺ ℓ`{.Agda}，在零化命题降级之下它与前者一致。Ω♯⁺ 降级说的是：这个布尔分类子是小的。
<!--ja-->
トポス理論の言葉でいえば、零化命題とは二重否定位相に関して層である命題であり、その論理は二重否定層の部分トポスの論理である。この部分トポスはブール的であり、ブール・トポスでは部分対象分類子は余積 1 + 1 である。ここではこの分類子が二度現れる。一度目は二元型の層化 `Sh♯ ℓ Bool`{.Agda} であり、`Bool♯≃Ω♯`{.Agda} によってこれは `Ω♯ ℓ`{.Agda} である。二度目は `Ω♯⁺ ℓ`{.Agda} であり、零化命題リサイズのもとでこれは前者と一致する。Ω♯⁺ リサイズは、このブール的な分類子が小さいことを述べる。
<!--/-->

<!--en-->
## Excluded middle and the Booleans

This book assumes neither excluded middle nor any of its weak forms, but the resizing principles can be compared with them, each taken as a hypothesis. Each excluded-middle principle says that a type of truth values is the two-element type: the map from the Booleans that sends `true`{.Agda} to truth and `false`{.Agda} to falsity is an equivalence. A type equivalent to the Booleans is small, so each principle of this kind yields resizing for its truth values.

**Definition** (`LEM`{.Agda}) Excluded middle at level `ℓ`{.Agda} decides every proposition at level `ℓ`{.Agda}: it either holds or is refuted.
<!--zh-->
## 排中律与布尔值

本书既不假设排中律，也不假设它的任何弱形式，但可以把每个这样的原理作为假设，与降级原理相比较。每条排中律类的原理都说某个真值类型就是二元类型：把 `true`{.Agda} 送到真、把 `false`{.Agda} 送到假的布尔值映射是等价。与布尔值等价的类型是小的，所以每条这样的原理都给出它那组真值的降级。

**定义** (`LEM`{.Agda}) 等级 `ℓ`{.Agda} 上的排中律判定等级 `ℓ`{.Agda} 上的每个命题：它要么成立，要么被反驳。
<!--ja-->
## 排中律とブール値

本書は排中律もその弱い形も仮定しないが、それぞれを仮説として扱えば、リサイズの原理と比較できる。排中律の類の原理はどれも、ある真理値の型が二元型であることを述べる。すなわち、`true`{.Agda} を真に、`false`{.Agda} を偽に送るブール値からの写像が同値である。ブール値と同値な型は小さいので、この種の原理はそれぞれ、その真理値のリサイズを与える。

**定義** (`LEM`{.Agda}) レベル `ℓ`{.Agda} の排中律は、レベル `ℓ`{.Agda} のすべての命題を判定する。すなわち、命題は成り立つか反駁されるかのどちらかである。
<!--/-->

```agda
LEM : (ℓ : Level) → Type (ℓ-suc ℓ)
LEM ℓ = (P : hProp ℓ) → ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩
```

<!--en-->
**Definition** (`bit`{.Agda}) The map `bit`{.Agda} sends the lifted Booleans to truth and falsity at level `ℓ`{.Agda}. The Booleans are lifted to an arbitrary level `ℓ'`{.Agda}, so that the same map compares a proposition universe with a type at any level.
<!--zh-->
**定义** (`bit`{.Agda}) 映射 `bit`{.Agda} 把抬升后的布尔值送到等级 `ℓ`{.Agda} 上的真与假。布尔值被抬升到任意等级 `ℓ'`{.Agda}，这样同一个映射就能把命题宇宙与任意等级上的类型相比较。
<!--ja-->
**定義** (`bit`{.Agda}) 写像 `bit`{.Agda} は、持ち上げたブール値をレベル `ℓ`{.Agda} の真と偽に送る。ブール値は任意のレベル `ℓ'`{.Agda} へ持ち上げておくので、同じ写像で命題宇宙と任意のレベルの型を比較できる。
<!--/-->

```agda
bit : ∀ {ℓ ℓ'} → Lift {ℓ-zero} {ℓ'} Bool → hProp ℓ
bit (lift true)  = ⊤
bit (lift false) = ⊥
```

<!--en-->
**Construction** (`LEM→isEquivBit`{.Agda} `isEquivBit→LEM`{.Agda}) Excluded middle at level `ℓ`{.Agda} holds exactly when `bit`{.Agda} is an equivalence onto `hProp ℓ`{.Agda}.

- `LEM→isEquivBit`{.Agda} encodes each proposition by its decision and checks both round trips by cases.
- `isEquivBit→LEM`{.Agda} decides a proposition `P`{.Agda} by the Boolean that the inverse of `bit`{.Agda} assigns to it: `P`{.Agda} equals truth or falsity accordingly.

Excluded middle is used only through the decisions `em P`{.Agda}, so the first direction is written for a fixed `em`{.Agda}. The function `dec`{.Agda} reads a decision as a Boolean, and `enc`{.Agda} applies it to the decision of `P`{.Agda}.
<!--zh-->
**构造** (`LEM→isEquivBit`{.Agda} `isEquivBit→LEM`{.Agda}) 等级 `ℓ`{.Agda} 上的排中律成立，恰好当 `bit`{.Agda} 是到 `hProp ℓ`{.Agda} 的等价。

- `LEM→isEquivBit`{.Agda} 用判定为每个命题编码，并分情形验证两条往返。
- `isEquivBit→LEM`{.Agda} 用 `bit`{.Agda} 的逆赋予命题 `P`{.Agda} 的布尔值来判定 `P`{.Agda}：`P`{.Agda} 相应地等于真或假。

排中律只通过判定 `em P`{.Agda} 来使用，所以第一个方向对固定的 `em`{.Agda} 写出。函数 `dec`{.Agda} 把判定读作布尔值，`enc`{.Agda} 把它作用于 `P`{.Agda} 的判定。
<!--ja-->
**構成** (`LEM→isEquivBit`{.Agda} `isEquivBit→LEM`{.Agda}) レベル `ℓ`{.Agda} の排中律が成り立つのは、`bit`{.Agda} が `hProp ℓ`{.Agda} への同値であるときであり、そのときに限る。

- `LEM→isEquivBit`{.Agda} は、各命題をその判定によって符号化し、二つの往復を場合分けで確かめる。
- `isEquivBit→LEM`{.Agda} は、`bit`{.Agda} の逆が命題 `P`{.Agda} に割り当てるブール値によって `P`{.Agda} を判定する。`P`{.Agda} はそれに応じて真または偽に等しい。

排中律は判定 `em P`{.Agda} を通してのみ使われるので、第一の向きは固定した `em`{.Agda} について書く。関数 `dec`{.Agda} は判定をブール値として読み、`enc`{.Agda} はそれを `P`{.Agda} の判定に適用する。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( isEquiv )

LEM→isEquivBit : ∀ {ℓ ℓ'} → LEM ℓ → isEquiv (bit {ℓ} {ℓ'})
LEM→isEquivBit {ℓ} {ℓ'} em = isoToEquiv (iso bit enc sec ret) .snd
  where
```

<!--en-->
A proof gives `true`{.Agda} and a refutation gives `false`{.Agda}.
<!--zh-->
证明给出 `true`{.Agda}，反驳给出 `false`{.Agda}。
<!--ja-->
証明は `true`{.Agda} を、反駁は `false`{.Agda} を与える。
<!--/-->

```agda
  dec : (P : hProp ℓ) → ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩ → Lift {ℓ-zero} {ℓ'} Bool
  dec P (inl _) = lift true
  dec P (inr _) = lift false
  enc : hProp ℓ → Lift {ℓ-zero} {ℓ'} Bool
  enc P = dec P (em P)
```

<!--en-->
Decoding the code of `P`{.Agda} returns `P`{.Agda}. The helper `lemma`{.Agda} inspects the decision: under a proof of `P`{.Agda}, truth and `P`{.Agda} imply each other, and under a refutation, falsity and `P`{.Agda} do.
<!--zh-->
对 `P`{.Agda} 的编码解码得回 `P`{.Agda}。辅助函数 `lemma`{.Agda} 检视判定：在 `P`{.Agda} 的证明之下，真与 `P`{.Agda} 互相蕴涵；在反驳之下，假与 `P`{.Agda} 互相蕴涵。
<!--ja-->
`P`{.Agda} の符号を復号すると `P`{.Agda} に戻る。補助関数 `lemma`{.Agda} が判定を調べる。`P`{.Agda} の証明のもとでは真と `P`{.Agda} が互いに他を含意し、反駁のもとでは偽と `P`{.Agda} が互いに他を含意する。
<!--/-->

```agda
  sec : (P : hProp ℓ) → bit (enc P) ≡ P
  sec P = lemma (em P)
    where
    lemma : (s : ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩) → bit (dec P s) ≡ P
    lemma (inl p)  = ⇔toPath (λ _ → p) (λ _ → tt*)
```

<!--en-->
In the refuted case, falsity implies `P`{.Agda} by `⊥*-rec`{.Agda}, and `P`{.Agda} implies falsity through its refutation.
<!--zh-->
在被反驳的情形，假由 `⊥*-rec`{.Agda} 蕴涵 `P`{.Agda}，而 `P`{.Agda} 经由它的反驳蕴涵假。
<!--ja-->
反駁された場合、偽は `⊥*-rec`{.Agda} によって `P`{.Agda} を含意し、`P`{.Agda} はその反駁を通して偽を含意する。
<!--/-->

```agda
    lemma (inr np) = ⇔toPath ⊥*-rec (λ p → ⊥₀-rec (np p))
```

<!--en-->
Encoding a decoded Boolean returns it. At `lift true`{.Agda} the decision of truth must be a proof, since a refutation of truth is absurd.
<!--zh-->
对解码所得的布尔值编码，得回原来的布尔值。在 `lift true`{.Agda} 处，真的判定必定是证明，因为真的反驳是荒谬的。
<!--ja-->
復号したブール値を符号化すると、もとのブール値に戻る。`lift true`{.Agda} では、真の反駁は矛盾するので、真の判定は証明でなければならない。
<!--/-->

```agda
  ret : (b : Lift {ℓ-zero} {ℓ'} Bool) → enc (bit b) ≡ b
  ret (lift true) = lemma (em ⊤)
    where
    lemma : (s : ⟨ ⊤ {ℓ} ⟩ ⊎ ⟨ ¬ (⊤ {ℓ}) ⟩) → dec ⊤ s ≡ lift true
    lemma (inl _) = refl
```

<!--en-->
A refutation of truth is absurd by `n tt*`{.Agda}.
<!--zh-->
真的反驳由 `n tt*`{.Agda} 是荒谬的。
<!--ja-->
真の反駁は `n tt*`{.Agda} によって矛盾する。
<!--/-->

```agda
    lemma (inr n) = ⊥₀-rec (n tt*)
```

<!--en-->
At `lift false`{.Agda} the cases are exchanged: a proof of falsity is absurd by `⊥*-rec`{.Agda}, and the refutation gives `false`{.Agda} by `refl`{.Agda}.
<!--zh-->
在 `lift false`{.Agda} 处两种情形互换：假的证明由 `⊥*-rec`{.Agda} 是荒谬的，反驳则由 `refl`{.Agda} 给出 `false`{.Agda}。
<!--ja-->
`lift false`{.Agda} では二つの場合が入れ替わる。偽の証明は `⊥*-rec`{.Agda} によって矛盾し、反駁は `refl`{.Agda} によって `false`{.Agda} を与える。
<!--/-->

```agda
  ret (lift false) = lemma (em ⊥)
    where
    lemma : (s : ⟨ ⊥ {ℓ} ⟩ ⊎ ⟨ ¬ (⊥ {ℓ}) ⟩) → dec ⊥ s ≡ lift false
    lemma (inl t) = ⊥*-rec t
    lemma (inr _) = refl
```

<!--en-->
Conversely, if `bit`{.Agda} is an equivalence, its inverse assigns to `P`{.Agda} a Boolean `b`{.Agda} with `bit b ≡ P`{.Agda} (`secEq`{.Agda}). If `b`{.Agda} is `lift true`{.Agda}, transporting `tt*`{.Agda} along this path proves `P`{.Agda}; if it is `lift false`{.Agda}, transporting a proof of `P`{.Agda} back proves falsity.
<!--zh-->
反过来，若 `bit`{.Agda} 是等价，它的逆赋予 `P`{.Agda} 一个布尔值 `b`{.Agda}，满足 `bit b ≡ P`{.Agda} (`secEq`{.Agda})。若 `b`{.Agda} 是 `lift true`{.Agda}，沿这条路径搬运 `tt*`{.Agda} 就证明了 `P`{.Agda}；若它是 `lift false`{.Agda}，把 `P`{.Agda} 的证明搬运回去就证明了假。
<!--ja-->
逆に、`bit`{.Agda} が同値なら、その逆は `P`{.Agda} に `bit b ≡ P`{.Agda} を満たすブール値 `b`{.Agda} を割り当てる (`secEq`{.Agda})。`b`{.Agda} が `lift true`{.Agda} なら、このパスに沿って `tt*`{.Agda} を輸送すると `P`{.Agda} が証明される。`lift false`{.Agda} なら、`P`{.Agda} の証明を逆向きに輸送すると偽が証明される。
<!--/-->

```agda
isEquivBit→LEM : ∀ {ℓ ℓ'} → isEquiv (bit {ℓ} {ℓ'}) → LEM ℓ
isEquivBit→LEM {ℓ} {ℓ'} h P = lemma (invEq (bit , h) P) (secEq (bit , h) P)
  where
```

<!--en-->
The helper `lemma`{.Agda} decides `P`{.Agda} from a Boolean `b`{.Agda} and a path from `bit b`{.Agda} to `P`{.Agda}.
<!--zh-->
辅助函数 `lemma`{.Agda} 由布尔值 `b`{.Agda} 与从 `bit b`{.Agda} 到 `P`{.Agda} 的路径判定 `P`{.Agda}。
<!--ja-->
補助関数 `lemma`{.Agda} は、ブール値 `b`{.Agda} と `bit b`{.Agda} から `P`{.Agda} へのパスから `P`{.Agda} を判定する。
<!--/-->

```agda
  lemma : (b : Lift {ℓ-zero} {ℓ'} Bool) → bit b ≡ P → ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩
  lemma (lift true)  q = inl (subst ⟨_⟩ q tt*)
  lemma (lift false) q = inr λ p → ⊥*-rec (subst ⟨_⟩ (sym q) p)
```

<!--en-->
**Corollary** (`LEM↔isEquivBit`{.Agda}) Excluded middle at level `ℓ`{.Agda} holds exactly when `hProp ℓ`{.Agda} is the two-element type through `bit`{.Agda}.
<!--zh-->
**推论** (`LEM↔isEquivBit`{.Agda}) 等级 `ℓ`{.Agda} 上的排中律成立，当且仅当 `hProp ℓ`{.Agda} 经由 `bit`{.Agda} 就是二元类型。
<!--ja-->
**系** (`LEM↔isEquivBit`{.Agda}) レベル `ℓ`{.Agda} の排中律が成り立つのは、`hProp ℓ`{.Agda} が `bit`{.Agda} を通して二元型であるときであり、そのときに限る。
<!--/-->

```agda
LEM↔isEquivBit : ∀ {ℓ ℓ'} → (LEM ℓ → isEquiv (bit {ℓ} {ℓ'})) × (isEquiv (bit {ℓ} {ℓ'}) → LEM ℓ)
LEM↔isEquivBit = LEM→isEquivBit , isEquivBit→LEM
```

<!--en-->
**Theorem** (`LEM→Ω⁺Resizing`{.Agda}) Excluded middle at level `ℓ-suc ℓ`{.Agda} implies Ω⁺-resizing: the Booleans lifted only to level `ℓ`{.Agda} are a small copy of `hProp (ℓ-suc ℓ)`{.Agda}.
<!--zh-->
**定理** (`LEM→Ω⁺Resizing`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上的排中律蕴涵 Ω⁺ 降级：只抬升到等级 `ℓ`{.Agda} 的布尔值就是 `hProp (ℓ-suc ℓ)`{.Agda} 的小副本。
<!--ja-->
**定理** (`LEM→Ω⁺Resizing`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} の排中律は Ω⁺ リサイズを含意する。レベル `ℓ`{.Agda} までしか持ち上げていないブール値が、`hProp (ℓ-suc ℓ)`{.Agda} の小さな複製になる。
<!--/-->

```agda
LEM→Ω⁺Resizing : ∀ {ℓ} → LEM (ℓ-suc ℓ) → Ω⁺Resizing ℓ
LEM→Ω⁺Resizing {ℓ} em = Lift {ℓ-zero} {ℓ} Bool , invEquiv (bit , LEM→isEquivBit em)
```

<!--en-->
**Definition** (`WLEM`{.Agda}) Weak excluded middle at level `ℓ`{.Agda} decides, for every proposition at level `ℓ`{.Agda}, whether it is refuted or irrefutable.
<!--zh-->
**定义** (`WLEM`{.Agda}) 等级 `ℓ`{.Agda} 上的弱排中律对等级 `ℓ`{.Agda} 上的每个命题判定：它被反驳，或者它是不可反驳的。
<!--ja-->
**定義** (`WLEM`{.Agda}) レベル `ℓ`{.Agda} の弱排中律は、レベル `ℓ`{.Agda} のすべての命題について、それが反駁されるか反論不能であるかを判定する。
<!--/-->

```agda
WLEM : (ℓ : Level) → Type (ℓ-suc ℓ)
WLEM ℓ = (P : hProp ℓ) → ⟨ ¬ P ⟩ ⊎ ⟨ ¬ ¬ P ⟩
```

<!--en-->
**Theorem** (`LEM→WLEM`{.Agda}) Excluded middle implies its weak form: the decision of `¬ P`{.Agda} is a decision between `¬ P`{.Agda} and `¬ ¬ P`{.Agda}.
<!--zh-->
**定理** (`LEM→WLEM`{.Agda}) 排中律蕴涵它的弱形式：对 `¬ P`{.Agda} 的判定，就是在 `¬ P`{.Agda} 与 `¬ ¬ P`{.Agda} 之间的判定。
<!--ja-->
**定理** (`LEM→WLEM`{.Agda}) 排中律はその弱い形を含意する。`¬ P`{.Agda} の判定は、`¬ P`{.Agda} と `¬ ¬ P`{.Agda} のどちらかの判定にほかならない。
<!--/-->

```agda
LEM→WLEM : ∀ {ℓ} → LEM ℓ → WLEM ℓ
LEM→WLEM em P = em (¬ P)
```

<!--en-->
Weak excluded middle is excluded middle for the stable propositions, and the small truth values `Ω♯ ℓ`{.Agda} are exactly those. Its canonical map is therefore `bit`{.Agda} with values in `Ω♯ ℓ`{.Agda}.

**Definition** (`bit♯`{.Agda}) The map `bit♯`{.Agda} sends the lifted Booleans to truth and falsity in `Ω♯ ℓ`{.Agda}, with their proofs of nullness.
<!--zh-->
弱排中律就是稳定命题的排中律，而小真值 `Ω♯ ℓ`{.Agda} 恰好就是这些命题。因此它的典范映射是取值于 `Ω♯ ℓ`{.Agda} 的 `bit`{.Agda}。

**定义** (`bit♯`{.Agda}) 映射 `bit♯`{.Agda} 把抬升后的布尔值送到 `Ω♯ ℓ`{.Agda} 中的真与假，并附上它们的零化性证明。
<!--ja-->
弱排中律は安定な命題についての排中律であり、小さな真理値 `Ω♯ ℓ`{.Agda} はちょうどそれらの命題である。したがって、その正準的な写像は `Ω♯ ℓ`{.Agda} に値をとる `bit`{.Agda} である。

**定義** (`bit♯`{.Agda}) 写像 `bit♯`{.Agda} は、持ち上げたブール値を `Ω♯ ℓ`{.Agda} の真と偽に、その零化性の証明とともに送る。
<!--/-->

```agda
bit♯ : ∀ {ℓ ℓ'} → Lift {ℓ-zero} {ℓ'} Bool → Ω♯ ℓ
bit♯ {ℓ} (lift true)  = ⊤ , null⊤ ℓ
bit♯ {ℓ} (lift false) = ⊥ , null⊥ ℓ
```

<!--en-->
**Construction** (`WLEM→isEquivBit♯`{.Agda} `isEquivBit♯→WLEM`{.Agda}) Weak excluded middle at level `ℓ`{.Agda} holds exactly when `bit♯`{.Agda} is an equivalence onto `Ω♯ ℓ`{.Agda}.

- `WLEM→isEquivBit♯`{.Agda} encodes a small truth value by its weak decision: a decided small truth value is truth or falsity.
- `isEquivBit♯→WLEM`{.Agda} decides a proposition `P`{.Agda} by the Boolean assigned to the small truth value `¬ ¬ P`{.Agda}.

The function `dec`{.Agda} reads a weak decision as a Boolean: refuted gives `false`{.Agda} and irrefutable gives `true`{.Agda}. The encoding `enc`{.Agda} applies it to the decision `wem (Q .fst)`{.Agda}.
<!--zh-->
**构造** (`WLEM→isEquivBit♯`{.Agda} `isEquivBit♯→WLEM`{.Agda}) 等级 `ℓ`{.Agda} 上的弱排中律成立，恰好当 `bit♯`{.Agda} 是到 `Ω♯ ℓ`{.Agda} 的等价。

- `WLEM→isEquivBit♯`{.Agda} 用弱判定为小真值编码：被判定的小真值不是真就是假。
- `isEquivBit♯→WLEM`{.Agda} 用赋予小真值 `¬ ¬ P`{.Agda} 的布尔值来判定命题 `P`{.Agda}。

函数 `dec`{.Agda} 把弱判定读作布尔值：被反驳给出 `false`{.Agda}，不可反驳给出 `true`{.Agda}。编码 `enc`{.Agda} 把它作用于判定 `wem (Q .fst)`{.Agda}。
<!--ja-->
**構成** (`WLEM→isEquivBit♯`{.Agda} `isEquivBit♯→WLEM`{.Agda}) レベル `ℓ`{.Agda} の弱排中律が成り立つのは、`bit♯`{.Agda} が `Ω♯ ℓ`{.Agda} への同値であるときであり、そのときに限る。

- `WLEM→isEquivBit♯`{.Agda} は、小さな真理値を弱い判定によって符号化する。判定された小さな真理値は真か偽である。
- `isEquivBit♯→WLEM`{.Agda} は、小さな真理値 `¬ ¬ P`{.Agda} に割り当てられたブール値によって命題 `P`{.Agda} を判定する。

関数 `dec`{.Agda} は弱い判定をブール値として読む。反駁されていれば `false`{.Agda}、反論不能であれば `true`{.Agda} を与える。符号化 `enc`{.Agda} はそれを判定 `wem (Q .fst)`{.Agda} に適用する。
<!--/-->

```agda
WLEM→isEquivBit♯ : ∀ {ℓ ℓ'} → WLEM ℓ → isEquiv (bit♯ {ℓ} {ℓ'})
WLEM→isEquivBit♯ {ℓ} {ℓ'} wem = isoToEquiv (iso bit♯ enc sec ret) .snd
  where
  dec : (Q : hProp ℓ) → ⟨ ¬ Q ⟩ ⊎ ⟨ ¬ ¬ Q ⟩ → Lift {ℓ-zero} {ℓ'} Bool
  dec Q (inl _) = lift false
```

<!--en-->
An irrefutable proposition is coded by `true`{.Agda}, and `enc`{.Agda} codes a small truth value by its weak decision.
<!--zh-->
不可反驳的命题编码为 `true`{.Agda}，`enc`{.Agda} 按弱判定为小真值编码。
<!--ja-->
反論不能な命題は `true`{.Agda} で符号化され、`enc`{.Agda} は小さな真理値をその弱い判定によって符号化する。
<!--/-->

```agda
  dec Q (inr _) = lift true
  enc : Ω♯ ℓ → Lift {ℓ-zero} {ℓ'} Bool
  enc Q = dec (Q .fst) (wem (Q .fst))
```

<!--en-->
For the first round trip, `lemma`{.Agda} inspects the decision of `T`{.Agda}.
<!--zh-->
对第一条往返，`lemma`{.Agda} 检视 `T`{.Agda} 的判定。
<!--ja-->
第一の往復では、`lemma`{.Agda} が `T`{.Agda} の判定を調べる。
<!--/-->

```agda
  sec : (T : Ω♯ ℓ) → bit♯ (enc T) ≡ T
  sec T = lemma (wem (T .fst))
    where
```

<!--en-->
If `T`{.Agda} is refuted by `nq`{.Agda}, both `bit♯ (lift false)`{.Agda} and `T`{.Agda} are false. If `¬ ¬ T`{.Agda} holds, the nullness of `T`{.Agda} applied to `T`{.Agda} itself gives `T`{.Agda}, so both it and `bit♯ (lift true)`{.Agda} hold.
<!--zh-->
若 `T`{.Agda} 被 `nq`{.Agda} 反驳，则 `bit♯ (lift false)`{.Agda} 与 `T`{.Agda} 都是假的。若 `¬ ¬ T`{.Agda} 成立，则把 `T`{.Agda} 的零化性作用于 `T`{.Agda} 本身便得到 `T`{.Agda}，于是它与 `bit♯ (lift true)`{.Agda} 都成立。
<!--ja-->
`T`{.Agda} が `nq`{.Agda} によって反駁されるなら、`bit♯ (lift false)`{.Agda} と `T`{.Agda} はどちらも偽である。`¬ ¬ T`{.Agda} が成り立つなら、`T`{.Agda} の零化性を `T`{.Agda} 自身に適用して `T`{.Agda} が得られ、それと `bit♯ (lift true)`{.Agda} はどちらも成り立つ。
<!--/-->

```agda
    lemma : (s : ⟨ ¬ T .fst ⟩ ⊎ ⟨ ¬ ¬ T .fst ⟩) → bit♯ (dec (T .fst) s) ≡ T
    lemma (inl nq)  = Ω♯≡ ⊥*-rec (λ q → ⊥₀-rec (nq q))
    lemma (inr nnq) = Ω♯≡ (λ _ → T .snd (T .fst) nnq (λ q → q)) (λ _ → tt*)
```

<!--en-->
For the second round trip, `ret`{.Agda} treats `lift true`{.Agda} and `lift false`{.Agda} separately. At `lift true`{.Agda}, a refutation of truth is absurd by `n tt*`{.Agda}.
<!--zh-->
对第二条往返，`ret`{.Agda} 分别处理 `lift true`{.Agda} 与 `lift false`{.Agda}。在 `lift true`{.Agda} 处，真的反驳由 `n tt*`{.Agda} 是荒谬的。
<!--ja-->
第二の往復では、`ret`{.Agda} は `lift true`{.Agda} と `lift false`{.Agda} を別々に扱う。`lift true`{.Agda} では、真の反駁は `n tt*`{.Agda} によって矛盾する。
<!--/-->

```agda
  ret : (b : Lift {ℓ-zero} {ℓ'} Bool) → enc (bit♯ b) ≡ b
  ret (lift true) = lemma (wem ⊤)
    where
    lemma : (s : ⟨ ¬ (⊤ {ℓ}) ⟩ ⊎ ⟨ ¬ ¬ (⊤ {ℓ}) ⟩) → dec ⊤ s ≡ lift true
    lemma (inl n) = ⊥₀-rec (n tt*)
```

<!--en-->
The irrefutable case returns `true`{.Agda} by `refl`{.Agda}.
<!--zh-->
不可反驳的情形由 `refl`{.Agda} 返回 `true`{.Agda}。
<!--ja-->
反論不能な場合は `refl`{.Agda} によって `true`{.Agda} を返す。
<!--/-->

```agda
    lemma (inr _) = refl
```

<!--en-->
At `lift false`{.Agda} the cases are exchanged. The refuted case returns `false`{.Agda} by `refl`{.Agda}, and a double negation of falsity is absurd, since `⊥*-rec`{.Agda} refutes falsity.
<!--zh-->
在 `lift false`{.Agda} 处两种情形互换。被反驳的情形由 `refl`{.Agda} 返回 `false`{.Agda}，假的双重否定则是荒谬的，因为 `⊥*-rec`{.Agda} 反驳了假。
<!--ja-->
`lift false`{.Agda} では二つの場合が入れ替わる。反駁された場合は `refl`{.Agda} によって `false`{.Agda} を返し、偽の二重否定は、`⊥*-rec`{.Agda} が偽を反駁するので矛盾する。
<!--/-->

```agda
  ret (lift false) = lemma (wem ⊥)
    where
    lemma : (s : ⟨ ¬ (⊥ {ℓ}) ⟩ ⊎ ⟨ ¬ ¬ (⊥ {ℓ}) ⟩) → dec ⊥ s ≡ lift false
    lemma (inl _)  = refl
    lemma (inr nn) = ⊥₀-rec (nn ⊥*-rec)
```

<!--en-->
Conversely, if `bit♯`{.Agda} is an equivalence, decide `P`{.Agda} through the small truth value `N`{.Agda} given by `¬ ¬ P`{.Agda}, which is null by `null¬`{.Agda}. If its Boolean is `true`{.Agda}, then `N`{.Agda} equals truth and `P`{.Agda} is irrefutable. If it is `false`{.Agda}, then `N`{.Agda} equals falsity; a proof of `P`{.Agda} would prove `N`{.Agda}, so `P`{.Agda} is refuted.
<!--zh-->
反过来，若 `bit♯`{.Agda} 是等价，就借由 `¬ ¬ P`{.Agda} 给出的小真值 `N`{.Agda} 来判定 `P`{.Agda}；由 `null¬`{.Agda} 知它是零化的。若它的布尔值是 `true`{.Agda}，则 `N`{.Agda} 等于真，`P`{.Agda} 不可反驳。若是 `false`{.Agda}，则 `N`{.Agda} 等于假；`P`{.Agda} 的证明会证明 `N`{.Agda}，所以 `P`{.Agda} 被反驳。
<!--ja-->
逆に、`bit♯`{.Agda} が同値なら、`¬ ¬ P`{.Agda} の与える小さな真理値 `N`{.Agda} を通して `P`{.Agda} を判定する。`null¬`{.Agda} によってこれは零化命題である。そのブール値が `true`{.Agda} なら `N`{.Agda} は真に等しく、`P`{.Agda} は反論不能である。`false`{.Agda} なら `N`{.Agda} は偽に等しい。`P`{.Agda} の証明は `N`{.Agda} を証明してしまうので、`P`{.Agda} は反駁される。
<!--/-->

```agda
isEquivBit♯→WLEM : ∀ {ℓ ℓ'} → isEquiv (bit♯ {ℓ} {ℓ'}) → WLEM ℓ
isEquivBit♯→WLEM {ℓ} {ℓ'} h P = lemma (invEq (bit♯ , h) N) (secEq (bit♯ , h) N)
  where
  N : Ω♯ ℓ
  N = ¬ ¬ P , null¬ ℓ (¬ P)
```

<!--en-->
The helper `lemma`{.Agda} transports along the path given by `secEq`{.Agda}: forwards from `tt*`{.Agda} in the first case, and backwards from the double negation of a proof of `P`{.Agda} in the second.
<!--zh-->
辅助函数 `lemma`{.Agda} 沿 `secEq`{.Agda} 给出的路径搬运：第一种情形从 `tt*`{.Agda} 正向搬运，第二种情形把 `P`{.Agda} 的证明的双重否定反向搬运。
<!--ja-->
補助関数 `lemma`{.Agda} は `secEq`{.Agda} の与えるパスに沿って輸送する。第一の場合は `tt*`{.Agda} から順方向に、第二の場合は `P`{.Agda} の証明の二重否定から逆方向に輸送する。
<!--/-->

```agda
  lemma : (b : Lift {ℓ-zero} {ℓ'} Bool) → bit♯ b ≡ N → ⟨ ¬ P ⟩ ⊎ ⟨ ¬ ¬ P ⟩
  lemma (lift true)  q = inr (subst ⟨_⟩♯ q tt*)
  lemma (lift false) q = inl λ p → ⊥*-rec (subst ⟨_⟩♯ (sym q) λ np → np p)
```

<!--en-->
**Corollary** (`WLEM↔isEquivBit♯`{.Agda}) Weak excluded middle at level `ℓ`{.Agda} holds exactly when the small truth values `Ω♯ ℓ`{.Agda} are the two-element type through `bit♯`{.Agda}.
<!--zh-->
**推论** (`WLEM↔isEquivBit♯`{.Agda}) 等级 `ℓ`{.Agda} 上的弱排中律成立，当且仅当小真值 `Ω♯ ℓ`{.Agda} 经由 `bit♯`{.Agda} 就是二元类型。
<!--ja-->
**系** (`WLEM↔isEquivBit♯`{.Agda}) レベル `ℓ`{.Agda} の弱排中律が成り立つのは、小さな真理値 `Ω♯ ℓ`{.Agda} が `bit♯`{.Agda} を通して二元型であるときであり、そのときに限る。
<!--/-->

```agda
WLEM↔isEquivBit♯ : ∀ {ℓ ℓ'} → (WLEM ℓ → isEquiv (bit♯ {ℓ} {ℓ'})) × (isEquiv (bit♯ {ℓ} {ℓ'}) → WLEM ℓ)
WLEM↔isEquivBit♯ = WLEM→isEquivBit♯ , isEquivBit♯→WLEM
```

<!--en-->
The two-element type is small at every level, so weak excluded middle gives both universe principles of the stable column. Compare `Bool♯≃Ω♯`{.Agda}: without any assumption, the small truth values are the sheafified Booleans, and weak excluded middle collapses them to the Booleans themselves.

**Construction** (`WLEM→Ω♯Resizing`{.Agda} `WLEM→Ω⁺♯Resizing`{.Agda} `WLEM→StableResizing`{.Agda}) Weak excluded middle yields smallness of the small and of the large stable truth values.

- `WLEM→Ω♯Resizing`{.Agda} takes the Booleans lifted to level `ℓ`{.Agda} as a small copy of `Ω♯ ℓ`{.Agda}.
- `WLEM→Ω⁺♯Resizing`{.Agda} does the same one level up: weak excluded middle at level `ℓ-suc ℓ`{.Agda} makes Ω⁺♯ equivalent to the Booleans, which lie at level `ℓ`{.Agda}.
- `WLEM→StableResizing`{.Agda} follows by `Ω⁺♯Resizing→StableResizing`{.Agda}.
<!--zh-->
二元类型在每个等级上都是小的，所以弱排中律给出稳定命题这一列的两条宇宙原理。比较 `Bool♯≃Ω♯`{.Agda}：不加任何假设时，小真值是层化的布尔值，而弱排中律把它们压缩为布尔值本身。

**构造** (`WLEM→Ω♯Resizing`{.Agda} `WLEM→Ω⁺♯Resizing`{.Agda} `WLEM→StableResizing`{.Agda}) 弱排中律使小的与大的稳定真值都成为小的。

- `WLEM→Ω♯Resizing`{.Agda} 取抬升到等级 `ℓ`{.Agda} 的布尔值作为 `Ω♯ ℓ`{.Agda} 的小副本。
- `WLEM→Ω⁺♯Resizing`{.Agda} 在高一级做同样的事：等级 `ℓ-suc ℓ`{.Agda} 上的弱排中律使 Ω⁺♯ 等价于位于等级 `ℓ`{.Agda} 的布尔值。
- `WLEM→StableResizing`{.Agda} 由 `Ω⁺♯Resizing→StableResizing`{.Agda} 得出。
<!--ja-->
二元型はどのレベルでも小さいので、弱排中律は安定な命題の列の二つの宇宙の原理を与える。`Bool♯≃Ω♯`{.Agda} と比べてみよう。仮定なしでは小さな真理値は層化したブール値であり、弱排中律はそれをブール値そのものに潰す。

**構成** (`WLEM→Ω♯Resizing`{.Agda} `WLEM→Ω⁺♯Resizing`{.Agda} `WLEM→StableResizing`{.Agda}) 弱排中律は、小さな安定な真理値と大きな安定な真理値をともに小さくする。

- `WLEM→Ω♯Resizing`{.Agda} は、レベル `ℓ`{.Agda} へ持ち上げたブール値を `Ω♯ ℓ`{.Agda} の小さな複製とする。
- `WLEM→Ω⁺♯Resizing`{.Agda} は一つ上で同じことをする。レベル `ℓ-suc ℓ`{.Agda} の弱排中律は、Ω⁺♯ をレベル `ℓ`{.Agda} にあるブール値と同値にする。
- `WLEM→StableResizing`{.Agda} は `Ω⁺♯Resizing→StableResizing`{.Agda} から従う。
<!--/-->

```agda
WLEM→Ω♯Resizing : ∀ {ℓ} → WLEM ℓ → Ω♯Resizing ℓ
WLEM→Ω♯Resizing {ℓ} wem = Lift {ℓ-zero} {ℓ} Bool , bit♯ , WLEM→isEquivBit♯ wem

WLEM→Ω⁺♯Resizing : ∀ {ℓ} → WLEM (ℓ-suc ℓ) → Ω⁺♯Resizing ℓ
WLEM→Ω⁺♯Resizing {ℓ} wem = Lift {ℓ-zero} {ℓ} Bool , invEquiv (bit♯ , WLEM→isEquivBit♯ wem)
```

<!--en-->
Stable resizing is the first half of the last principle.
<!--zh-->
稳定命题降级是上一条原理的第一半。
<!--ja-->
安定命題リサイズは、直前の原理の前半である。
<!--/-->

```agda
WLEM→StableResizing : ∀ {ℓ} → WLEM (ℓ-suc ℓ) → StableResizing ℓ
WLEM→StableResizing wem = Ω⁺♯Resizing→StableResizing (WLEM→Ω⁺♯Resizing wem)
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
## The map of resizing principles

The principles of this chapter form three columns, one for each kind of proposition: all propositions, the stable propositions one level up, and the null propositions, whose universe `Ω♯⁺ ℓ`{.Agda} holds the truth values of the set theory in this book. In each column, the universe one level up is small exactly when each of its elements has a copy one level down and the universe one level down is small. The stable and the null columns share that second half, Ω♯-resizing.

| | Propositions | Stable propositions | Null propositions |
| --- | --- | --- | --- |
| Each element one level up has a copy at level `ℓ`{.Agda} | `PropResizing ℓ`{.Agda} | `StableResizing ℓ`{.Agda} | `NullResizing ℓ`{.Agda} |
| The universe at level `ℓ`{.Agda} is small | `ΩResizing ℓ`{.Agda} | `Ω♯Resizing ℓ`{.Agda} | `Ω♯Resizing ℓ`{.Agda} |
| The universe one level up is small | `Ω⁺Resizing ℓ`{.Agda} | `Ω⁺♯Resizing ℓ`{.Agda} | `Ω♯⁺Resizing ℓ`{.Agda} |
| The last row is the first two together | `Ω⁺Resizing↔PropResizing×ΩResizing`{.Agda} | `Ω⁺♯Resizing↔StableResizing×Ω♯Resizing`{.Agda} | `Ω♯⁺Resizing↔NullResizing×Ω♯Resizing`{.Agda} |
| It follows from | `LEM (ℓ-suc ℓ)`{.Agda}, by `LEM→Ω⁺Resizing`{.Agda} | `WLEM (ℓ-suc ℓ)`{.Agda}, by `WLEM→Ω⁺♯Resizing`{.Agda}, and from the null column, by `Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda} | the propositions column, by `Ω⁺Resizing→Ω♯⁺Resizing`{.Agda} |
: The resizing principles at level `ℓ`{.Agda}; the null column's universe principle is the book's single assumption

The columns are linked through the order of sheafifying and lifting. Sheafifying after lifting gives the stable propositions Ω⁺♯, which `Ω⁺♯→Ω♯⁺`{.Agda} embeds into the null propositions `Ω♯⁺ ℓ`{.Agda} obtained in the other order. Restricting along this embedding takes each null principle to the stable one (`NullResizing→StableResizing`{.Agda}, `Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda}). Thus the assumption of this book lies between the familiar Ω⁺-resizing and its analogue for stable propositions.

Excluded middle sits at the other end. It is the statement that `hProp ℓ`{.Agda} is the two-element type (`LEM↔isEquivBit`{.Agda}), and weak excluded middle is the same statement for the stable propositions `Ω♯ ℓ`{.Agda} (`WLEM↔isEquivBit♯`{.Agda}); the first implies the second (`LEM→WLEM`{.Agda}). Weak excluded middle is to Ω⁺♯-resizing what excluded middle is to Ω⁺-resizing. Among null propositions, the classical case distinction is the gluing along the irrefutable decision `decProp`{.Agda}, and `Bool♯≃Ω♯`{.Agda} shows what it produces: the small truth values are the sheafified Booleans `Sh♯ ℓ Bool`{.Agda}, a type at level `ℓ-suc ℓ`{.Agda}, not the Booleans. Whether that type has a copy at level `ℓ`{.Agda} is exactly Ω♯-resizing.

These results follow de Jong and Escardó, [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023). Their Proposition 2.5 derives propositional resizing from the smallness of a proposition universe, as `Ω⁺Resizing→PropResizing`{.Agda} does here. Their Proposition 2.7 derives the smallness of the proposition universe from excluded middle, and the smallness of the stable propositions from weak excluded middle; `LEM→Ω⁺Resizing`{.Agda}, `WLEM→Ω♯Resizing`{.Agda} and `WLEM→Ω⁺♯Resizing`{.Agda} are their forms here. Whether the pointwise half implies the other half, in any column, is not known.
<!--zh-->
## 降级原理全图

本章的原理排成三列，每一列对应一类命题：所有命题、高一级的稳定命题，以及零化命题；后者的宇宙 `Ω♯⁺ ℓ`{.Agda} 容纳本书集合论的真值。在每一列中，高一级的宇宙是小的，当且仅当它的每个元素在低一级都有副本，并且低一级的宇宙是小的。稳定命题与零化命题两列共享这第二半，即 Ω♯ 降级。

| | 命题 | 稳定命题 | 零化命题 |
| --- | --- | --- | --- |
| 高一级的每个元素在等级 `ℓ`{.Agda} 都有副本 | `PropResizing ℓ`{.Agda} | `StableResizing ℓ`{.Agda} | `NullResizing ℓ`{.Agda} |
| 等级 `ℓ`{.Agda} 的宇宙是小的 | `ΩResizing ℓ`{.Agda} | `Ω♯Resizing ℓ`{.Agda} | `Ω♯Resizing ℓ`{.Agda} |
| 高一级的宇宙是小的 | `Ω⁺Resizing ℓ`{.Agda} | `Ω⁺♯Resizing ℓ`{.Agda} | `Ω♯⁺Resizing ℓ`{.Agda} |
| 最后一行即前两行之合 | `Ω⁺Resizing↔PropResizing×ΩResizing`{.Agda} | `Ω⁺♯Resizing↔StableResizing×Ω♯Resizing`{.Agda} | `Ω♯⁺Resizing↔NullResizing×Ω♯Resizing`{.Agda} |
| 它可由此推出 | `LEM (ℓ-suc ℓ)`{.Agda}，经由 `LEM→Ω⁺Resizing`{.Agda} | `WLEM (ℓ-suc ℓ)`{.Agda}，经由 `WLEM→Ω⁺♯Resizing`{.Agda}；以及零化命题一列，经由 `Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda} | 命题一列，经由 `Ω⁺Resizing→Ω♯⁺Resizing`{.Agda} |
: 等级 `ℓ`{.Agda} 上的降级原理；零化命题一列的宇宙原理是本书唯一的假设

各列之间经由层化与升级的顺序联系起来。先升级后层化得到稳定命题 Ω⁺♯，`Ω⁺♯→Ω♯⁺`{.Agda} 把它嵌入按另一顺序得到的零化命题 `Ω♯⁺ ℓ`{.Agda}。沿这个嵌入作限制，就把每条零化命题的原理带到相应的稳定命题的原理 (`NullResizing→StableResizing`{.Agda}、`Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda})。因此，本书的假设介于通常的 Ω⁺ 降级与它对稳定命题的类比之间。

排中律位于另一端。它说的是 `hProp ℓ`{.Agda} 就是二元类型 (`LEM↔isEquivBit`{.Agda})，弱排中律则是对稳定命题 `Ω♯ ℓ`{.Agda} 的同一陈述 (`WLEM↔isEquivBit♯`{.Agda})；前者蕴涵后者 (`LEM→WLEM`{.Agda})。弱排中律之于 Ω⁺♯ 降级，正如排中律之于 Ω⁺ 降级。在零化命题中，经典的分情形是沿不可反驳的判定 `decProp`{.Agda} 的粘合，而 `Bool♯≃Ω♯`{.Agda} 说明了它产生什么：小真值是层化的布尔类型 `Sh♯ ℓ Bool`{.Agda}，一个位于等级 `ℓ-suc ℓ`{.Agda} 的类型，而不是布尔值本身。这个类型在等级 `ℓ`{.Agda} 上是否有副本，恰好就是 Ω♯ 降级。

这些结果与 de Jong 和 Escardó 的 [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023) 一致。其命题 2.5 由命题宇宙是小的推出命题降级，正如这里的 `Ω⁺Resizing→PropResizing`{.Agda}。其命题 2.7 由排中律推出命题宇宙是小的，并由弱排中律推出稳定命题构成的宇宙是小的；`LEM→Ω⁺Resizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda} 与 `WLEM→Ω⁺♯Resizing`{.Agda} 是它们在这里的形式。无论在哪一列，逐点的一半是否蕴涵另一半，都还不知道。
<!--ja-->
## リサイズの原理の全体図

本章の原理は三つの列をなし、それぞれが命題の種類に対応する。すべての命題、一つ上のレベルの安定な命題、そして零化命題である。零化命題の宇宙 `Ω♯⁺ ℓ`{.Agda} が本書の集合論の真理値を担う。どの列でも、一つ上の宇宙が小さいのは、その各元が一つ下のレベルに複製をもち、かつ一つ下の宇宙が小さいときであり、そのときに限る。安定な命題と零化命題の二列は、この後半である Ω♯ リサイズを共有する。

| | 命題 | 安定な命題 | 零化命題 |
| --- | --- | --- | --- |
| 一つ上の各元がレベル `ℓ`{.Agda} に複製をもつ | `PropResizing ℓ`{.Agda} | `StableResizing ℓ`{.Agda} | `NullResizing ℓ`{.Agda} |
| レベル `ℓ`{.Agda} の宇宙が小さい | `ΩResizing ℓ`{.Agda} | `Ω♯Resizing ℓ`{.Agda} | `Ω♯Resizing ℓ`{.Agda} |
| 一つ上の宇宙が小さい | `Ω⁺Resizing ℓ`{.Agda} | `Ω⁺♯Resizing ℓ`{.Agda} | `Ω♯⁺Resizing ℓ`{.Agda} |
| 最後の行は前の二行を合わせたもの | `Ω⁺Resizing↔PropResizing×ΩResizing`{.Agda} | `Ω⁺♯Resizing↔StableResizing×Ω♯Resizing`{.Agda} | `Ω♯⁺Resizing↔NullResizing×Ω♯Resizing`{.Agda} |
| これを導くもの | `LEM (ℓ-suc ℓ)`{.Agda}、`LEM→Ω⁺Resizing`{.Agda} による | `WLEM (ℓ-suc ℓ)`{.Agda}、`WLEM→Ω⁺♯Resizing`{.Agda} による。また零化命題の列から、`Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda} による | 命題の列から、`Ω⁺Resizing→Ω♯⁺Resizing`{.Agda} による |
: レベル `ℓ`{.Agda} のリサイズの原理。零化命題の列の宇宙の原理が本書の唯一の仮定である

列どうしは、層化と持ち上げの順序を通して結ばれる。持ち上げてから層化すると安定な命題 Ω⁺♯ が得られ、`Ω⁺♯→Ω♯⁺`{.Agda} はそれを、逆の順序で得られる零化命題 `Ω♯⁺ ℓ`{.Agda} に埋め込む。この埋め込みに沿って制限すると、零化命題についての各原理は安定な命題についての原理に移る (`NullResizing→StableResizing`{.Agda}、`Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda})。したがって本書の仮定は、通常の Ω⁺ リサイズと、その安定な命題についての類比との間にある。

排中律は反対の端にある。排中律は `hProp ℓ`{.Agda} が二元型であるという主張であり (`LEM↔isEquivBit`{.Agda})、弱排中律は安定な命題 `Ω♯ ℓ`{.Agda} について同じことを述べる (`WLEM↔isEquivBit♯`{.Agda})。前者は後者を含意する (`LEM→WLEM`{.Agda})。弱排中律と Ω⁺♯ リサイズの関係は、排中律と Ω⁺ リサイズの関係と同じである。零化命題の中では、古典的な場合分けは反論不能な判定 `decProp`{.Agda} に沿った貼り合わせであり、`Bool♯≃Ω♯`{.Agda} がそれの生み出すものを示す。小さな真理値はブール値そのものではなく、レベル `ℓ-suc ℓ`{.Agda} の型である層化したブール型 `Sh♯ ℓ Bool`{.Agda} である。この型がレベル `ℓ`{.Agda} に複製をもつかどうかが、ちょうど Ω♯ リサイズである。

これらの結果は de Jong と Escardó の [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023) に沿っている。その命題 2.5 は、ここでの `Ω⁺Resizing→PropResizing`{.Agda} と同じく、命題宇宙が小さいことから命題リサイズを導く。その命題 2.7 は、排中律から命題宇宙が小さいことを導き、弱排中律から安定な命題の宇宙が小さいことを導く。`LEM→Ω⁺Resizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda}、`WLEM→Ω⁺♯Resizing`{.Agda} がここでのその形である。どの列でも、各点の半分がもう一方の半分を含意するかどうかは知られていない。
<!--/-->

<!--en-->
## Recap

Size is measured by equivalence: a proposition has size `ℓ`{.Agda} when it has an equivalent copy at that level (`hasSize`{.Agda}, a proposition by `isPropHasSize`{.Agda}), and a type is essentially small when it has a copy one level down (`isEssSmall`{.Agda}, `isPropIsEssSmall`{.Agda}). For all propositions, propositional resizing (`PropResizing`{.Agda}) asks for the copies one by one, Ω⁺-resizing (`Ω⁺Resizing`{.Agda}) for a small presentation of the universe one level up, and Ω-resizing (`ΩResizing`{.Agda}) for one of the universe at its own level; Ω⁺-resizing gives propositional resizing through coded truth (`Ω⁺Resizing→PropResizing`{.Agda}) and is equivalent to the other two together (`Ω⁺Resizing↔PropResizing×ΩResizing`{.Agda}). For null propositions, null resizing (`NullResizing`{.Agda}), Ω♯⁺-resizing (`Ω♯⁺Resizing`{.Agda}) and Ω♯-resizing (`Ω♯Resizing`{.Agda}) stand in the same relation (`codedTruth♯`{.Agda}, `Ω♯⁺Resizing↔NullResizing×Ω♯Resizing`{.Agda}), and Ω♯⁺-resizing follows from Ω⁺-resizing (`Ω⁺Resizing→Ω♯⁺Resizing`{.Agda}). The stable propositions one level up, Ω⁺♯, embed into the null ones (`lowerNull`{.Agda}, `Ω⁺♯→Ω♯⁺`{.Agda}, `isEmbeddingΩ⁺♯→Ω♯⁺`{.Agda}); stable resizing (`StableResizing`{.Agda}), Ω⁺♯-resizing (`Ω⁺♯Resizing`{.Agda}) and Ω♯-resizing stand in the same relation again (`Ω⁺♯Resizing↔StableResizing×Ω♯Resizing`{.Agda}), and each follows from its null counterpart (`NullResizing→StableResizing`{.Agda}, `Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda}). Ω♯-resizing says that the sheafified Booleans are small (`Bool♯≃Ω♯`{.Agda}), and it is itself null (`nullΩ♯Resizing`{.Agda}). Excluded middle and weak excluded middle say that `hProp ℓ`{.Agda} and `Ω♯ ℓ`{.Agda} are the Booleans (`LEM↔isEquivBit`{.Agda}, `WLEM↔isEquivBit♯`{.Agda}, `LEM→WLEM`{.Agda}); one level up they give Ω⁺-resizing and Ω⁺♯-resizing (`LEM→Ω⁺Resizing`{.Agda}, `WLEM→Ω⁺♯Resizing`{.Agda}, `WLEM→StableResizing`{.Agda}, `WLEM→Ω♯Resizing`{.Agda}). The module `Encoding`{.Agda} gives the small truth values small codes. Thus the two questions left by the preceding chapter are the two halves of the book's single assumption: null resizing gives every truth value of `Ω♯⁺ ℓ`{.Agda} a small copy, and Ω♯-resizing gives the small truth values a small type. The next chapter shows that null resizing is exactly what makes the logic of null propositions classical, and exactly what makes the embedding of Ω⁺♯ into `Ω♯⁺ ℓ`{.Agda} an equivalence.
<!--zh-->
## 小结

尺寸由等价来衡量：命题在某个等级上有等价副本时，就具有该等级的尺寸 (`hasSize`{.Agda}，由 `isPropHasSize`{.Agda} 知它是命题)；类型在低一级有副本时，就是本质上小的 (`isEssSmall`{.Agda}、`isPropIsEssSmall`{.Agda})。对所有命题而言，命题降级 (`PropResizing`{.Agda}) 逐个要求副本，Ω⁺ 降级 (`Ω⁺Resizing`{.Agda}) 要求高一级的宇宙有小的呈现，Ω 降级 (`ΩResizing`{.Agda}) 要求同一等级的宇宙有小的呈现；Ω⁺ 降级经由编码真值给出命题降级 (`Ω⁺Resizing→PropResizing`{.Agda})，并等价于另外两者之合 (`Ω⁺Resizing↔PropResizing×ΩResizing`{.Agda})。对零化命题而言，零化命题降级 (`NullResizing`{.Agda})、Ω♯⁺ 降级 (`Ω♯⁺Resizing`{.Agda}) 与 Ω♯ 降级 (`Ω♯Resizing`{.Agda}) 之间有同样的关系 (`codedTruth♯`{.Agda}、`Ω♯⁺Resizing↔NullResizing×Ω♯Resizing`{.Agda})，而 Ω♯⁺ 降级由 Ω⁺ 降级推出 (`Ω⁺Resizing→Ω♯⁺Resizing`{.Agda})。高一级的稳定命题 Ω⁺♯ 嵌入零化命题之中 (`lowerNull`{.Agda}、`Ω⁺♯→Ω♯⁺`{.Agda}、`isEmbeddingΩ⁺♯→Ω♯⁺`{.Agda})；稳定命题降级 (`StableResizing`{.Agda})、Ω⁺♯ 降级 (`Ω⁺♯Resizing`{.Agda}) 与 Ω♯ 降级之间再次有同样的关系 (`Ω⁺♯Resizing↔StableResizing×Ω♯Resizing`{.Agda})，并且每一条都由对应的零化命题原理推出 (`NullResizing→StableResizing`{.Agda}、`Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda})。Ω♯ 降级说的是层化的布尔类型是小的 (`Bool♯≃Ω♯`{.Agda})，它本身是零化命题 (`nullΩ♯Resizing`{.Agda})。排中律与弱排中律分别说 `hProp ℓ`{.Agda} 与 `Ω♯ ℓ`{.Agda} 就是布尔值 (`LEM↔isEquivBit`{.Agda}、`WLEM↔isEquivBit♯`{.Agda}、`LEM→WLEM`{.Agda})；在高一级，它们给出 Ω⁺ 降级与 Ω⁺♯ 降级 (`LEM→Ω⁺Resizing`{.Agda}、`WLEM→Ω⁺♯Resizing`{.Agda}、`WLEM→StableResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda})。模块 `Encoding`{.Agda} 为小真值提供小编码。因此，上一章留下的两个问题正是本书唯一假设的两半：零化命题降级为 `Ω♯⁺ ℓ`{.Agda} 的每个真值提供小副本，Ω♯ 降级为小真值提供一个小类型。下一章将说明，使零化命题的逻辑成为经典逻辑的，恰好是零化命题降级；使 Ω⁺♯ 到 `Ω♯⁺ ℓ`{.Agda} 的嵌入成为等价的，也恰好是它。
<!--ja-->
## まとめ

大きさは同値によって測られる。命題は、あるレベルに同値な複製をもつとき、そのレベルのサイズをもち (`hasSize`{.Agda}。`isPropHasSize`{.Agda} によって命題である)、型は一つ下のレベルに複製をもつとき本質的に小さい (`isEssSmall`{.Agda}、`isPropIsEssSmall`{.Agda})。すべての命題について、命題リサイズ (`PropResizing`{.Agda}) は複製を一つずつ求め、Ω⁺ リサイズ (`Ω⁺Resizing`{.Agda}) は一つ上の宇宙の小さな提示を、Ω リサイズ (`ΩResizing`{.Agda}) は同じレベルの宇宙の小さな提示を求める。Ω⁺ リサイズは符号化された真理を通して命題リサイズを与え (`Ω⁺Resizing→PropResizing`{.Agda})、残りの二つを合わせたものと同値である (`Ω⁺Resizing↔PropResizing×ΩResizing`{.Agda})。零化命題については、零化命題リサイズ (`NullResizing`{.Agda})、Ω♯⁺ リサイズ (`Ω♯⁺Resizing`{.Agda})、Ω♯ リサイズ (`Ω♯Resizing`{.Agda}) が同じ関係にあり (`codedTruth♯`{.Agda}、`Ω♯⁺Resizing↔NullResizing×Ω♯Resizing`{.Agda})、Ω♯⁺ リサイズは Ω⁺ リサイズから従う (`Ω⁺Resizing→Ω♯⁺Resizing`{.Agda})。一つ上のレベルの安定な命題 Ω⁺♯ は零化命題に埋め込まれる (`lowerNull`{.Agda}、`Ω⁺♯→Ω♯⁺`{.Agda}、`isEmbeddingΩ⁺♯→Ω♯⁺`{.Agda})。安定命題リサイズ (`StableResizing`{.Agda})、Ω⁺♯ リサイズ (`Ω⁺♯Resizing`{.Agda})、Ω♯ リサイズはふたたび同じ関係にあり (`Ω⁺♯Resizing↔StableResizing×Ω♯Resizing`{.Agda})、それぞれ対応する零化命題の原理から従う (`NullResizing→StableResizing`{.Agda}、`Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda})。Ω♯ リサイズは層化したブール型が小さいことを述べ (`Bool♯≃Ω♯`{.Agda})、それ自体が零化命題である (`nullΩ♯Resizing`{.Agda})。排中律と弱排中律は、それぞれ `hProp ℓ`{.Agda} と `Ω♯ ℓ`{.Agda} がブール値であることを述べ (`LEM↔isEquivBit`{.Agda}、`WLEM↔isEquivBit♯`{.Agda}、`LEM→WLEM`{.Agda})、一つ上のレベルでは Ω⁺ リサイズと Ω⁺♯ リサイズを与える (`LEM→Ω⁺Resizing`{.Agda}、`WLEM→Ω⁺♯Resizing`{.Agda}、`WLEM→StableResizing`{.Agda}、`WLEM→Ω♯Resizing`{.Agda})。モジュール `Encoding`{.Agda} は小さな真理値に小さな符号を与える。したがって、前章が残した二つの問いは、本書の唯一の仮定の二つの半分にほかならない。零化命題リサイズは `Ω♯⁺ ℓ`{.Agda} の各真理値に小さな複製を与え、Ω♯ リサイズは小さな真理値に小さな型を与える。次章では、零化命題の論理を古典的にするものが、ちょうど零化命題リサイズであり、Ω⁺♯ から `Ω♯⁺ ℓ`{.Agda} への埋め込みを同値にするものも、ちょうどそれであることを示す。
<!--/-->
