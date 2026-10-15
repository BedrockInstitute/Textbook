```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module Base.DoubleNegationSheaf where
```

<!--en-->
# Double-negation sheaves
<!--zh-->
# 双重否定层
<!--ja-->
# 二重否定層
<!--/-->

```agda
open import Base.Prelude
```

<!--en-->
The Prelude introduced types and propositions, but no logical connectives on propositions. This chapter builds the connectives of the book's propositional logic from the Prelude's type formers. Classical mathematics proves a proposition by refuting its negation. The foundation of this book does not assume excluded middle, so this rule is not available in general, and the question of this chapter is where classical reasoning can still take place.

Some propositions satisfy a closely related rule with no axiom at all: they hold as soon as they follow from a hypothesis that cannot be refuted. We take the [irrefutable propositions]{.term-ref #irrefutable-proposition} of a fixed level as tests and study what passes them. A proposition that passes every test is a [null proposition]{.term-ref #null-proposition}. A type in which every family indexed by a test glues to exactly one element is a [sheaf]{.term-ref #sheaf}, and for propositions the two notions agree. We first characterize the propositions that pass every test, the type formers that keep them and the [sheaves]{.term-ref #sheaf}. We then construct an existential quantification that stays among them, distinguish cases into [sheaves]{.term-ref #sheaf}, show that the [sheaves]{.term-ref #sheaf} form a [sheaf]{.term-ref #sheaf}, extract uniquely described elements and collect the connectives. Three questions guide the chapter:

- Which propositions can use a hypothesis that cannot be refuted as if it were proved, without any axiom?
- A sum or a Σ type of such propositions is in general not even a proposition. Can disjunction and existential quantification be formed so that they stay among them?
- Can a case distinction on an undecided proposition produce data?
<!--zh-->
基础词汇介绍了类型与命题，但没有给出命题上的逻辑联结词。本章从基础词汇中的类型构造出发，构建本书命题逻辑的联结词。经典数学通过反驳一个命题的否定来证明它。本书的基础不假设排中律，所以这条规则一般不可用；本章要问的是，经典推理还能在哪里进行。

有些命题无需任何公理，就满足一条与之密切相关的规则：只要它们能从一个无法被反驳的假设推出，它们就成立。我们把某个固定等级上的[不可反驳命题]{.term-ref #irrefutable-proposition}当作检验，研究经得起这些检验的对象。经得起每个检验的命题是[零化命题]{.term-ref #null-proposition}。若以检验为索引的每个族都恰好[粘合]{.term-ref #gluing}成一个元素，这样的类型就是[层]{.term-ref #sheaf}；对命题而言，这两个概念一致。我们先刻画经得起每个检验的命题、保持它们的类型构造与[层]{.term-ref #sheaf}，再构造始终停留在这类命题之中的存在量化，在[层]{.term-ref #sheaf}中分情形，证明[层]{.term-ref #sheaf}本身构成[层]{.term-ref #sheaf}，取出被唯一刻画的元素，最后汇集联结词。贯穿本章的有三个问题：

- 哪些命题无需任何公理，就能把无法被反驳的假设当作已证明的命题来使用？
- 这类命题的和类型或 Σ 类型一般连命题都不是。能否构造始终停留在这类命题之中的析取与存在量化？
- 对一个未被判定的命题分情形，能否产生数据？
<!--ja-->
基礎語彙は型と命題を導入したが、命題の上の論理結合子は与えなかった。本章は基礎語彙の型の構成から、本書の命題論理の結合子を組み立てる。古典数学は、命題をその否定の反駁によって証明する。本書の基礎は排中律を仮定しないので、この規則は一般には使えない。本章が問うのは、古典的推論がなおどこで行えるかである。

ある種の命題は、公理なしでこれと密接に関係する規則に従う。反駁できない仮定から導かれさえすれば、それらは成り立つのである。固定したレベルの[反論不能な命題]{.term-ref #irrefutable-proposition}を検査とみなし、検査に通るものを調べる。すべての検査に通る命題が[零化命題]{.term-ref #null-proposition}である。検査で添字付けられたどの族もちょうど一つの元に貼り合わさる型が[層]{.term-ref #sheaf}であり、命題については二つの概念は一致する。まずすべての検査に通る命題、それを保つ型の構成、[層]{.term-ref #sheaf}を特徴づける。続いてそのような命題の中にとどまる存在量化を構成し、[層]{.term-ref #sheaf}への場合分けを行い、[層]{.term-ref #sheaf}全体が[層]{.term-ref #sheaf}をなすことを示し、一意に記述される元を取り出し、最後に結合子をまとめる。本章を導く問いは三つである。

- どの命題が、公理なしに、反駁できない仮定を証明済みの命題として使えるか。
- そのような命題の直和型や Σ 型は、一般には命題ですらない。そのような命題の中にとどまる選言と存在量化を作れるか。
- 判定されていない命題についての場合分けは、データを作れるか。
<!--/-->

<!--en-->
## [Irrefutable propositions]{.term-intro #irrefutable-proposition}

A function into the empty type turns every element of its source into an impossibility, so it shows that the source has no elements. Such a function `X → ⊥₀`{.Agda} is a refutation of `X`{.Agda}. A refutation of all refutations says that `X`{.Agda} cannot be refuted. An element `x : X`{.Agda} gives one, refuting every refutation `k`{.Agda} by `k x`{.Agda}; the converse, recovering an element from a refutation of all refutations, is not available in general.

**Definition** (`isIrrefutable`{.Agda}) A type `X`{.Agda} is irrefutable when every refutation of it leads to an impossibility: `isIrrefutable X`{.Agda} is the double negation `(X → ⊥₀) → ⊥₀`{.Agda}. It is a proposition whatever `X`{.Agda} is, since its target `⊥₀`{.Agda} is one. We call `P : hProp ℓ`{.Agda} irrefutable when `isIrrefutable ⟨ P ⟩`{.Agda} holds. An irrefutable proposition need not be provable; it only excludes every refutation. The irrefutable propositions of a fixed level are the tests of this chapter. <span class="prose-annotation-target">The double negation is written out as a function type</span><aside class="prose-annotation-note">The cubical library calls the double negation of a type [NonEmpty](Cubical.Relation.Nullary.Base.html#NonEmpty){.Agda}. The name irrefutable says that the proposition admits no refutation. Topos theory calls such a proposition ¬¬-dense, after the topological reading in which a dense subset meets every nonempty open set.</aside>.
<!--zh-->
## [不可反驳命题]{.term-intro #irrefutable-proposition}

到空类型的函数把其定义域的每个元素都变成不可能性，因而表明定义域没有元素。这样的函数 `X → ⊥₀`{.Agda} 称为 `X`{.Agda} 的反驳。反驳一切反驳，就是说 `X`{.Agda} 无法被反驳。元素 `x : X`{.Agda} 给出这样的反驳：它用 `k x`{.Agda} 反驳每个反驳 `k`{.Agda}；反方向，即从对一切反驳的反驳恢复一个元素，一般做不到。

**定义** (`isIrrefutable`{.Agda}) 若类型 `X`{.Agda} 的每个反驳都导致不可能性，就称它是不可反驳的：`isIrrefutable X`{.Agda} 就是双重否定 `(X → ⊥₀) → ⊥₀`{.Agda}。无论 `X`{.Agda} 是什么，它都是命题，因为它的值域 `⊥₀`{.Agda} 是命题。若 `isIrrefutable ⟨ P ⟩`{.Agda} 成立，我们称 `P : hProp ℓ`{.Agda} 是不可反驳的。不可反驳命题不一定可证，它只排除了一切反驳。某个固定等级上的不可反驳命题就是本章的检验。<span class="prose-annotation-target">双重否定写成函数类型</span><aside class="prose-annotation-note">cubical 库把类型的双重否定称为 [NonEmpty](Cubical.Relation.Nullary.Base.html#NonEmpty){.Agda}。「不可反驳」一名说的是这个命题不容许任何反驳。拓扑斯理论称这样的命题为 ¬¬-稠密的，这一名称来自拓扑学的读法：稠密子集与每个非空开集相交。</aside>。
<!--ja-->
## [反論不能な命題]{.term-intro #irrefutable-proposition}

空型への関数は、定義域の各元を不可能性に変えるので、定義域に元がないことを示す。このような関数 `X → ⊥₀`{.Agda} を `X`{.Agda} の反駁と呼ぶ。すべての反駁を反駁することは、`X`{.Agda} が反駁できないことを述べる。元 `x : X`{.Agda} はそれを与える。どの反駁 `k`{.Agda} も `k x`{.Agda} によって反駁されるからである。逆に、すべての反駁の反駁から元を取り戻すことは、一般にはできない。

**定義** (`isIrrefutable`{.Agda}) 型 `X`{.Agda} のどの反駁も不可能性に至るとき、`X`{.Agda} は反論不能であるという。`isIrrefutable X`{.Agda} は二重否定 `(X → ⊥₀) → ⊥₀`{.Agda} である。終域 `⊥₀`{.Agda} が命題なので、`X`{.Agda} が何であってもこれは命題である。`isIrrefutable ⟨ P ⟩`{.Agda} が成り立つとき、`P : hProp ℓ`{.Agda} は反論不能であるという。反論不能な命題は証明可能とは限らず、あらゆる反駁を排除するだけである。固定したレベルの反論不能な命題が、本章の検査である。<span class="prose-annotation-target">二重否定を関数型として書き出す</span><aside class="prose-annotation-note">cubical ライブラリは型の二重否定を [NonEmpty](Cubical.Relation.Nullary.Base.html#NonEmpty){.Agda} と呼ぶ。「反論不能」という名前は、その命題がいかなる反駁も許さないことをいう。トポス理論では、このような命題を ¬¬-稠密という。「稠密」という呼び方は位相的な読み方による。稠密部分集合はすべての空でない開集合と交わる。</aside>。
<!--/-->

```agda
isIrrefutable : ∀ {ℓ} → Type ℓ → Type ℓ
isIrrefutable X = (X → ⊥₀) → ⊥₀
```

<!--en-->
## [Null propositions]{.term-intro #null-proposition}

This section defines nullness and the type of null propositions, then asks which type formers keep nullness and how null propositions glue along a test.

Double-negation elimination asks that `isIrrefutable ⟨ Q ⟩`{.Agda} imply `⟨ Q ⟩`{.Agda}. A closely related requirement mentions only irrefutable hypotheses: `Q`{.Agda} holds whenever it follows from one. The irrefutable hypotheses are taken at a fixed level `ℓ₀`{.Agda}, because the propositions of all levels together do not form a type.

**Definition** (`isNull`{.Agda}) Let `ℓ₀`{.Agda} be a level. A proposition `Q`{.Agda} is null for `ℓ₀`{.Agda} when, for every irrefutable `P : hProp ℓ₀`{.Agda}, every function `⟨ P ⟩ → ⟨ Q ⟩`{.Agda} yields a proof of `Q`{.Agda}. In homotopy type theory this is nullness with respect to the irrefutable propositions: since `Q`{.Agda} is a proposition, the condition says that the constant map from `⟨ Q ⟩`{.Agda} to `⟨ P ⟩ → ⟨ Q ⟩`{.Agda} is an equivalence. The name says that, from the point of view of a null proposition `Q`{.Agda}, every irrefutable proposition is nullified to the true one: deriving `Q`{.Agda} from an irrefutable proposition is as good as proving `Q`{.Agda} outright.
<!--zh-->
## [零化命题]{.term-intro #null-proposition}

本节先定义零化性与零化命题的类型，再考察哪些类型构造保持零化性，以及零化命题如何沿检验[粘合]{.term-ref #gluing}。

双重否定消去要求由 `isIrrefutable ⟨ Q ⟩`{.Agda} 推出 `⟨ Q ⟩`{.Agda}。一个与之密切相关的要求只涉及不可反驳的假设：只要 `Q`{.Agda} 能从某个不可反驳的假设推出，它就成立。不可反驳的假设取在一个固定等级 `ℓ₀`{.Agda} 上，因为所有等级的命题合在一起并不构成一个类型。

**定义** (`isNull`{.Agda}) 设 `ℓ₀`{.Agda} 为一个等级。若对每个不可反驳的 `P : hProp ℓ₀`{.Agda}，每个函数 `⟨ P ⟩ → ⟨ Q ⟩`{.Agda} 都给出 `Q`{.Agda} 的证明，就称命题 `Q`{.Agda} 相对于 `ℓ₀`{.Agda} 是零化的。在同伦类型论中，这正是相对于不可反驳命题的零化性：由于 `Q`{.Agda} 是命题，这个条件等于说从 `⟨ Q ⟩`{.Agda} 到 `⟨ P ⟩ → ⟨ Q ⟩`{.Agda} 的常值映射是等价。顾名思义，在零化命题 `Q`{.Agda} 看来，每个不可反驳命题都被「零化」成了真命题：从不可反驳命题推出 `Q`{.Agda}，就等于直接证明了 `Q`{.Agda}。
<!--ja-->
## [零化命題]{.term-intro #null-proposition}

本節では零化性と零化命題の型を定義し、続いてどの型の構成が零化性を保つか、零化命題が検査に沿ってどう貼り合わさるかを調べる。

二重否定除去は、`isIrrefutable ⟨ Q ⟩`{.Agda} から `⟨ Q ⟩`{.Agda} が導かれることを求める。これと密接に関係する要請は、反論不能な仮定だけに言及する。すなわち、`Q`{.Agda} は反論不能な仮定から導かれさえすれば成り立つ。反論不能な仮定は固定したレベル `ℓ₀`{.Agda} でとる。すべてのレベルの命題を合わせたものは型をなさないからである。

**定義** (`isNull`{.Agda}) `ℓ₀`{.Agda} をレベルとする。各反論不能な `P : hProp ℓ₀`{.Agda} について、各関数 `⟨ P ⟩ → ⟨ Q ⟩`{.Agda} が `Q`{.Agda} の証明を与えるとき、命題 `Q`{.Agda} は `ℓ₀`{.Agda} に関して零化的であるという。ホモトピー型理論では、これは反論不能な命題に関する零化性である。`Q`{.Agda} は命題なので、この条件は `⟨ Q ⟩`{.Agda} から `⟨ P ⟩ → ⟨ Q ⟩`{.Agda} への定値写像が同値であることにほかならない。名前のとおり、零化命題 `Q`{.Agda} から見ると、反論不能な命題はどれも真な命題へと「零化」されている。反論不能な命題から `Q`{.Agda} を導くことは、`Q`{.Agda} をそのまま証明することと同じである。
<!--/-->

```agda
isNull : ∀ {ℓ} (ℓ₀ : Level) → hProp ℓ → Type (ℓ-max ℓ (ℓ-suc ℓ₀))
isNull ℓ₀ Q = (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → ⟨ Q ⟩) → ⟨ Q ⟩
```

<!--en-->
**Fact** (`isPropIsNull`{.Agda}) Being null is a proposition: the condition is a function whose values lie in the proposition `⟨ Q ⟩`{.Agda}.
<!--zh-->
**事实** (`isPropIsNull`{.Agda}) 零化性本身是命题：这个条件是一个函数，其值落在命题 `⟨ Q ⟩`{.Agda} 中。
<!--ja-->
**事実** (`isPropIsNull`{.Agda}) 零化性は命題である。この条件は、値が命題 `⟨ Q ⟩`{.Agda} に属する関数だからである。
<!--/-->

```agda
open import Cubical.Foundations.HLevels using ( isPropΠ3 )

isPropIsNull : ∀ {ℓ} (ℓ₀ : Level) (Q : hProp ℓ) → isProp (isNull ℓ₀ Q)
isPropIsNull ℓ₀ Q = isPropΠ3 λ _ _ _ → ⟨ Q ⟩isProp
```

<!--en-->
**Construction** (`hProp♯`{.Agda} `⟨_⟩♯`{.Agda}) The null propositions form a type, and each has an underlying type. Throughout the book, the subscript ♯ after a name marks a [sheafified]{.term-intro #sheafified} notion, one that belongs to the side of null propositions and [sheaves]{.term-ref #sheaf}.

- `hProp♯`{.Agda} The type `hProp♯ ℓ₀ ℓ`{.Agda} pairs a proposition at level `ℓ-max ℓ₀ ℓ`{.Agda} with a proof that it is null for `ℓ₀`{.Agda}.
- `⟨_⟩♯`{.Agda} The type `⟨ A ⟩♯`{.Agda} is the underlying type of the proposition in `A`{.Agda}. Its argument is written as the unfolded pair type, from which Agda can read off both levels; from `hProp♯ ℓ₀ ℓ`{.Agda} alone it could not recover `ℓ`{.Agda} inside `ℓ-max ℓ₀ ℓ`{.Agda}.
<!--zh-->
**构造** (`hProp♯`{.Agda} `⟨_⟩♯`{.Agda}) 零化命题构成一个类型，每个零化命题都有底层类型。名字后的下标 ♯ 在全书中标记[层化]{.term-intro #sheafified}的概念，即属于零化命题与[层]{.term-ref #sheaf}这一侧的概念。

- `hProp♯`{.Agda} 类型 `hProp♯ ℓ₀ ℓ`{.Agda} 把等级 `ℓ-max ℓ₀ ℓ`{.Agda} 上的命题与「它相对于 `ℓ₀`{.Agda} 是零化命题」的证明配成一对。
- `⟨_⟩♯`{.Agda} 类型 `⟨ A ⟩♯`{.Agda} 是 `A`{.Agda} 中命题的底层类型。它的参数写成展开后的对类型，Agda 能从中读出两个等级；若只给出 `hProp♯ ℓ₀ ℓ`{.Agda}，Agda 无法从 `ℓ-max ℓ₀ ℓ`{.Agda} 中还原出 `ℓ`{.Agda}。
<!--ja-->
**構成** (`hProp♯`{.Agda} `⟨_⟩♯`{.Agda}) 零化命題は一つの型をなし、それぞれが基礎型をもつ。名前の後に付く下付きの ♯ は、本書全体で[層化]{.term-intro #sheafified}された概念、すなわち零化命題と[層]{.term-ref #sheaf}の側に属する概念を表す。

- `hProp♯`{.Agda} 型 `hProp♯ ℓ₀ ℓ`{.Agda} は、レベル `ℓ-max ℓ₀ ℓ`{.Agda} の命題と、それが `ℓ₀`{.Agda} に関して零化命題であることの証明を対にする。
- `⟨_⟩♯`{.Agda} 型 `⟨ A ⟩♯`{.Agda} は `A`{.Agda} に含まれる命題の基礎型である。引数は展開した対の型として書かれており、Agda はそこから二つのレベルを読み取れる。`hProp♯ ℓ₀ ℓ`{.Agda} だけからでは、`ℓ-max ℓ₀ ℓ`{.Agda} の中の `ℓ`{.Agda} を復元できない。
<!--/-->

```agda
hProp♯ : (ℓ₀ ℓ : Level) → Type (ℓ-max (ℓ-suc ℓ) (ℓ-suc ℓ₀))
hProp♯ ℓ₀ ℓ = Σ[ Q ∶ hProp (ℓ-max ℓ₀ ℓ) ] isNull ℓ₀ Q

⟨_⟩♯ : ∀ {ℓ₀ ℓ} → Σ[ Q ∶ hProp ℓ ] isNull ℓ₀ Q → Type ℓ
⟨ A ⟩♯ = ⟨ A .fst ⟩
```

<!--en-->
**Fact** (`isSetHProp♯`{.Agda}) The type of null propositions is an h-set. Its first components lie in the universe of propositions, which is an h-set by `isSetHProp`{.Agda}. Its second components are propositions and hence h-sets, so `isSetΣ`{.Agda} applies.
<!--zh-->
**事实** (`isSetHProp♯`{.Agda}) 零化命题的类型是 h-集合。它的第一分量取自命题宇宙，由 `isSetHProp`{.Agda} 知命题宇宙是 h-集合。第二分量都是命题，因而是 h-集合，所以 `isSetΣ`{.Agda} 适用。
<!--ja-->
**事実** (`isSetHProp♯`{.Agda}) 零化命題の型は h-集合である。第一成分は命題の宇宙からとられ、命題の宇宙は `isSetHProp`{.Agda} によって h-集合である。第二成分はすべて命題なので h-集合であり、`isSetΣ`{.Agda} が使える。
<!--/-->

```agda
open import Cubical.Foundations.HLevels using ( isSetHProp )

isSetHProp♯ : (ℓ₀ ℓ : Level) → isSet (hProp♯ ℓ₀ ℓ)
isSetHProp♯ ℓ₀ ℓ = isSetΣ isSetHProp λ Q → isProp→isSet (isPropIsNull ℓ₀ Q)
```

<!--en-->
**Lemma** (`hProp♯≡`{.Agda}) Two null propositions are equal as soon as each implies the other. Nullness is a proposition, so `Σ≡Prop`{.Agda} reduces the equation to the first components, and `⇔toPath`{.Agda} turns the two implications into a path between them.
<!--zh-->
**引理** (`hProp♯≡`{.Agda}) 两个零化命题只要互相蕴涵就相等。零化性是命题，所以 `Σ≡Prop`{.Agda} 把等式化归为第一分量之间的等式，`⇔toPath`{.Agda} 再把两个蕴涵变成它们之间的路径。
<!--ja-->
**補題** (`hProp♯≡`{.Agda}) 二つの零化命題は、互いに他を含意すれば等しい。零化性は命題なので、`Σ≡Prop`{.Agda} によって等式は第一成分の等式に帰着し、`⇔toPath`{.Agda} が二つの含意をそれらの間のパスに変える。
<!--/-->

```agda
hProp♯≡ : ∀ {ℓ₀ ℓ} {A B : hProp♯ ℓ₀ ℓ}
        → (⟨ A ⟩♯ → ⟨ B ⟩♯) → (⟨ B ⟩♯ → ⟨ A ⟩♯) → A ≡ B
hProp♯≡ {ℓ₀} f g = Σ≡Prop (isPropIsNull ℓ₀) (⇔toPath f g)
```

<!--en-->
**Lemma** (`stable→null`{.Agda}) Call `Q`{.Agda} a [stable proposition]{.term-intro #stable-proposition} when it admits double-negation elimination: `isIrrefutable ⟨ Q ⟩`{.Agda} implies `⟨ Q ⟩`{.Agda}. Every stable proposition is null, at every level `ℓ₀`{.Agda}.
<!--zh-->
**引理** (`stable→null`{.Agda}) 若 `Q`{.Agda} 能消去双重否定，即 `isIrrefutable ⟨ Q ⟩`{.Agda} 蕴涵 `⟨ Q ⟩`{.Agda}，就称 `Q`{.Agda} 为[稳定命题]{.term-intro #stable-proposition}。每个稳定命题在任意等级 `ℓ₀`{.Agda} 上都是零化命题。
<!--ja-->
**補題** (`stable→null`{.Agda}) `Q`{.Agda} が二重否定を除去できるとき、すなわち `isIrrefutable ⟨ Q ⟩`{.Agda} が `⟨ Q ⟩`{.Agda} を含意するとき、`Q`{.Agda} を[安定な命題]{.term-intro #stable-proposition}と呼ぶ。安定な命題は、どのレベル `ℓ₀`{.Agda} についても零化命題である。
<!--/-->

```agda
stable→null : ∀ {ℓ} (ℓ₀ : Level) (Q : hProp ℓ) → (isIrrefutable ⟨ Q ⟩ → ⟨ Q ⟩) → isNull ℓ₀ Q
```

<!--en-->
**Proof** Let a stability proof `st`{.Agda}, an irrefutable `P`{.Agda} with irrefutability proof `d`{.Agda}, and `f : ⟨ P ⟩ → ⟨ Q ⟩`{.Agda} be given. By stability it suffices to refute every refutation `nq`{.Agda} of `Q`{.Agda}. Composing `f`{.Agda} with `nq`{.Agda} refutes `P`{.Agda}, which `d`{.Agda} excludes. Thus `Q`{.Agda} holds.
<!--zh-->
**证明** 给定稳定性证明 `st`{.Agda}、带不可反驳性证明 `d`{.Agda} 的不可反驳命题 `P`{.Agda}，以及 `f : ⟨ P ⟩ → ⟨ Q ⟩`{.Agda}。由稳定性，只需反驳 `Q`{.Agda} 的每个反驳 `nq`{.Agda}。把 `f`{.Agda} 与 `nq`{.Agda} 复合便反驳了 `P`{.Agda}，而这被 `d`{.Agda} 排除。因此 `Q`{.Agda} 成立。
<!--ja-->
**証明** 安定性の証明 `st`{.Agda}、反論不能性の証明 `d`{.Agda} をもつ反論不能な `P`{.Agda}、そして `f : ⟨ P ⟩ → ⟨ Q ⟩`{.Agda} が与えられたとする。安定性より、`Q`{.Agda} の各反駁 `nq`{.Agda} を反駁すればよい。`f`{.Agda} と `nq`{.Agda} を合成すると `P`{.Agda} の反駁が得られるが、これは `d`{.Agda} によって排除される。したがって `Q`{.Agda} が成り立つ。
<!--/-->

```agda
stable→null ℓ₀ Q st P d f = st λ nq → d λ p → nq (f p)
```

<!--en-->
### Type formers that keep nullness
<!--zh-->
### 保持零化性的类型构造
<!--ja-->
### 零化性を保つ型の構成
<!--/-->

<!--en-->
Logical operations on propositions arise from the type formers of the Prelude. To say that every `a`{.Agda} satisfies `Q a`{.Agda} is to give a dependent function, and to say that both `Q`{.Agda} and `R`{.Agda} hold is to give a pair. An implication is a function, truth is the unit type, falsity is the empty type and a refutation is a function into it. Each of these type formers turns propositions into a proposition with no further construction, and each also keeps nullness. In every case below, a function from an irrefutable `⟨ P ⟩`{.Agda} into the compound type is taken apart into functions into its components, and the nullness of the components is applied to those. The proposition built by a type former is written together with its certificate, the closure property of the Prelude that makes it a proposition.

**Lemma** (`nullΠ`{.Agda}) For a family of propositions `Q : A → hProp ℓ`{.Agda}, universal quantification is the Π type: a proof is a dependent function that supplies a proof of `Q a`{.Agda} for every `a : A`{.Agda}. It is a proposition, since any two dependent functions agree pointwise and are equal by function extensionality; this is `isPropΠ`{.Agda}. It is null when every `Q a`{.Agda} is: given an irrefutable `P`{.Agda} and a function `f`{.Agda} into the Π type, for each `a`{.Agda} the function `λ p → f p a`{.Agda} supplies the hypothesis that the nullness of `Q a`{.Agda} needs.
<!--zh-->
命题上的逻辑运算来自基础词汇中的类型构造。说每个 `a`{.Agda} 都满足 `Q a`{.Agda}，就是给出一个依值函数；说 `Q`{.Agda} 与 `R`{.Agda} 都成立，就是给出一个序对；蕴涵是函数，真是单元类型，假是空类型，反驳是到空类型的函数。这些类型构造无须进一步加工就把命题变成命题，而且都保持零化性。下面每种情形中，从不可反驳的 `⟨ P ⟩`{.Agda} 到复合类型的函数被拆成到各组成部分的函数，再对这些函数使用各部分的零化性。由类型构造得到的命题连同其证书一起写出，证书就是基础词汇中使它成为命题的封闭性质。

**引理** (`nullΠ`{.Agda}) 对命题族 `Q : A → hProp ℓ`{.Agda}，全称量化就是 Π 类型：它的证明是一个依值函数，为每个 `a : A`{.Agda} 给出 `Q a`{.Agda} 的证明。它是命题，因为任意两个依值函数逐点相等，再由函数外延性可知它们相等；这正是 `isPropΠ`{.Agda}。只要每个 `Q a`{.Agda} 都是零化命题，它就是零化命题：给定不可反驳的 `P`{.Agda} 与到 Π 类型的函数 `f`{.Agda}，对每个 `a`{.Agda}，函数 `λ p → f p a`{.Agda} 提供 `Q a`{.Agda} 的零化性所需的假设。
<!--ja-->
命題の上の論理演算は、基礎語彙の型の構成から生じる。すべての `a`{.Agda} が `Q a`{.Agda} を満たすと述べることは依存関数を与えることであり、`Q`{.Agda} と `R`{.Agda} がともに成り立つと述べることは対を与えることである。含意は関数、真は単元型、偽は空型であり、反駁は空型への関数である。これらの型の構成は、それ以上の手を加えずに命題を命題に変え、零化性も保つ。以下のどの場合も、反論不能な `⟨ P ⟩`{.Agda} から複合した型への関数を各成分への関数に分解し、成分の零化性をそれらに適用する。型の構成で作った命題は、その証明書とともに書く。証明書は、それを命題にする基礎語彙の閉性である。

**補題** (`nullΠ`{.Agda}) 命題の族 `Q : A → hProp ℓ`{.Agda} に対する全称量化は Π 型である。その証明は、各 `a : A`{.Agda} に `Q a`{.Agda} の証明を与える依存関数である。任意の二つの依存関数は各点で等しく、関数外延性によって関数そのものも等しくなるので、これは命題である。これが `isPropΠ`{.Agda} である。各 `Q a`{.Agda} が零化命題なら、これも零化命題である。反論不能な `P`{.Agda} と Π 型への関数 `f`{.Agda} が与えられれば、各 `a`{.Agda} について関数 `λ p → f p a`{.Agda} が `Q a`{.Agda} の零化性に必要な仮定を与える。
<!--/-->

```agda
nullΠ : ∀ {ℓ ℓ'} (ℓ₀ : Level) {A : Type ℓ'} (Q : A → hProp ℓ)
      → ((a : A) → isNull ℓ₀ (Q a))
      → isNull ℓ₀ (((a : A) → ⟨ Q a ⟩) , isPropΠ λ a → ⟨ Q a ⟩isProp)
nullΠ ℓ₀ Q n P d f a = n a P d λ p → f p a
```

<!--en-->
**Lemma** (`null×`{.Agda}) Conjunction is the product, the non-dependent case of the Σ type: a proof that both `Q`{.Agda} and `R`{.Agda} hold is a pair of a proof of each. Since each component is already a proposition, any two first components are equal and any two second components are equal, so any two pairs are equal; this is `isProp×`{.Agda}. It is null when both components are: the function `f`{.Agda} into the pair is composed with the two projections, and each component is obtained from its own nullness.
<!--zh-->
**引理** (`null×`{.Agda}) 合取就是积，即 Σ 类型不带依赖时的特例：「`Q`{.Agda} 与 `R`{.Agda} 都成立」的证明，是由两者的证明组成的序对。因为两个分量本来都是命题，任意两个第一分量彼此相等，任意两个第二分量也彼此相等，所以任意两个序对相等；这正是 `isProp×`{.Agda}。只要两个分量都是零化命题，积就是零化命题：把到序对的函数 `f`{.Agda} 分别与两个投影复合，每个分量由各自的零化性得到。
<!--ja-->
**補題** (`null×`{.Agda}) 連言は積、すなわち Σ 型の依存しない特別な場合である。`Q`{.Agda} と `R`{.Agda} がともに成り立つことの証明は、それぞれの証明を一つずつ収めた対である。各成分がすでに命題なので、二つの第一成分は等しく、二つの第二成分も等しく、したがって二つの対も等しい。これが `isProp×`{.Agda} である。二つの成分が零化命題なら、積も零化命題である。対への関数 `f`{.Agda} を二つの射影とそれぞれ合成し、各成分をそれ自身の零化性から得る。
<!--/-->

```agda
null× : ∀ {ℓ ℓ'} (ℓ₀ : Level) (Q : hProp ℓ) (R : hProp ℓ')
      → isNull ℓ₀ Q → isNull ℓ₀ R
      → isNull ℓ₀ ((⟨ Q ⟩ × ⟨ R ⟩) , isProp× ⟨ Q ⟩isProp ⟨ R ⟩isProp)
null× ℓ₀ Q R nQ nR P d f = nQ P d (λ p → f p .fst) , nR P d (λ p → f p .snd)
```

<!--en-->
**Lemma** (`null→`{.Agda}) Implication is the function type, the non-dependent case of the Π type: a proof that `X`{.Agda} implies `R`{.Agda} takes each element of `X`{.Agda} to a proof of `R`{.Agda}. Because `R`{.Agda} is a proposition, any two such functions agree at every input, so the function type is a proposition however many elements `X`{.Agda} has; this is `isProp→`{.Agda}. Likewise the function type is null as soon as its conclusion is: given an element `x`{.Agda} of the premise, the function `λ p → f p x`{.Agda} leads from the irrefutable hypothesis to the conclusion.
<!--zh-->
**引理** (`null→`{.Agda}) 蕴涵就是函数类型，即 Π 类型不带依赖时的特例：「`X`{.Agda} 蕴涵 `R`{.Agda}」的证明把 `X`{.Agda} 的每个元素变成 `R`{.Agda} 的证明。由于 `R`{.Agda} 是命题，任意两个这样的函数在每个输入上都给出相等的结果，所以无论 `X`{.Agda} 有多少元素，函数类型都是命题；这正是 `isProp→`{.Agda}。同样，只要结论是零化命题，函数类型就是零化命题：给定前提的元素 `x`{.Agda}，函数 `λ p → f p x`{.Agda} 便从不可反驳的假设通向结论。
<!--ja-->
**補題** (`null→`{.Agda}) 含意は関数型、すなわち Π 型の依存しない特別な場合である。`X`{.Agda} が `R`{.Agda} を含意することの証明は、`X`{.Agda} の各元を `R`{.Agda} の証明へ送る。`R`{.Agda} が命題なので、そのような二つの関数は各入力で等しい結果を与え、`X`{.Agda} にいくつ元があっても関数型は命題である。これが `isProp→`{.Agda} である。同様に、関数型は結論が零化命題であれば零化命題である。前提の元 `x`{.Agda} が与えられれば、関数 `λ p → f p x`{.Agda} が反論不能な仮定から結論へ導く。
<!--/-->

```agda
null→ : ∀ {ℓ ℓ'} (ℓ₀ : Level) (X : Type ℓ') (R : hProp ℓ)
      → isNull ℓ₀ R → isNull ℓ₀ ((X → ⟨ R ⟩) , isProp→ ⟨ R ⟩isProp)
null→ ℓ₀ X R nR P d f x = nR P d λ p → f p x
```

<!--en-->
**Construction** (`null⊤`{.Agda} `null⊥`{.Agda}) Truth is the unit type and falsity is the empty type, propositions by the certificates `isProp⊤*`{.Agda} and `isProp⊥*`{.Agda} of the Prelude.

- `null⊤`{.Agda} Truth is null, trivially: its proof `tt*`{.Agda} needs no hypothesis.
- `null⊥`{.Agda} Falsity is null: a function from `⟨ P ⟩`{.Agda} into the empty type refutes `P`{.Agda}, which irrefutability excludes.
<!--zh-->
**构造** (`null⊤`{.Agda} `null⊥`{.Agda}) 真就是单元类型，假就是空类型，二者分别由基础词汇的证书 `isProp⊤*`{.Agda} 与 `isProp⊥*`{.Agda} 成为命题。

- `null⊤`{.Agda} 真平凡地是零化命题：它的证明 `tt*`{.Agda} 不需要任何假设。
- `null⊥`{.Agda} 假是零化命题：从 `⟨ P ⟩`{.Agda} 到空类型的函数反驳了 `P`{.Agda}，而不可反驳性排除了这一点。
<!--ja-->
**構成** (`null⊤`{.Agda} `null⊥`{.Agda}) 真は単元型、偽は空型であり、それぞれ基礎語彙の証明書 `isProp⊤*`{.Agda} と `isProp⊥*`{.Agda} によって命題である。

- `null⊤`{.Agda} 真は自明に零化命題である。その証明 `tt*`{.Agda} は仮定を必要としない。
- `null⊥`{.Agda} 偽は零化命題である。`⟨ P ⟩`{.Agda} から空型への関数は `P`{.Agda} を反駁するが、反論不能性がそれを排除する。
<!--/-->

```agda
null⊤ : ∀ {ℓ} (ℓ₀ : Level) → isNull ℓ₀ (⊤* {ℓ} , isProp⊤*)
null⊤ ℓ₀ P d f = tt*

null⊥ : ∀ {ℓ} (ℓ₀ : Level) → isNull ℓ₀ (⊥* {ℓ} , isProp⊥*)
null⊥ ℓ₀ P d f = ⊥₀-rec (d λ p → ⊥*-rec (f p))
```

<!--en-->
**Lemma** (`null¬`{.Agda}) The type `X → ⊥₀`{.Agda} of refutations of a type `X`{.Agda} is null, whatever `X`{.Agda} is; `X`{.Agda} need not even be a proposition. The type of refutations is a function type into the proposition `⊥₀`{.Agda}, so it is a proposition by `isProp→`{.Agda} and `isProp⊥`{.Agda}. Given an element `x`{.Agda}, the function `λ p → f p x`{.Agda} refutes `P`{.Agda}, which irrefutability excludes. In particular every double negation `isIrrefutable X`{.Agda} is null, being the type of refutations of `X → ⊥₀`{.Agda}.
<!--zh-->
**引理** (`null¬`{.Agda}) 无论类型 `X`{.Agda} 是什么，它的反驳构成的类型 `X → ⊥₀`{.Agda} 都是零化命题；`X`{.Agda} 甚至不必是命题。反驳的类型是到命题 `⊥₀`{.Agda} 的函数类型，所以由 `isProp→`{.Agda} 与 `isProp⊥`{.Agda} 知是命题。给定元素 `x`{.Agda}，函数 `λ p → f p x`{.Agda} 反驳了 `P`{.Agda}，而不可反驳性排除了这一点。特别地，每个双重否定 `isIrrefutable X`{.Agda} 都是零化命题，因为它就是 `X → ⊥₀`{.Agda} 的反驳构成的类型。
<!--ja-->
**補題** (`null¬`{.Agda}) 型 `X`{.Agda} が何であっても、その反駁の型 `X → ⊥₀`{.Agda} は零化命題である。`X`{.Agda} は命題である必要さえない。反駁の型は命題 `⊥₀`{.Agda} への関数型なので、`isProp→`{.Agda} と `isProp⊥`{.Agda} によって命題である。元 `x`{.Agda} が与えられれば、関数 `λ p → f p x`{.Agda} は `P`{.Agda} を反駁するが、反論不能性がそれを排除する。特に、二重否定 `isIrrefutable X`{.Agda} はどれも `X → ⊥₀`{.Agda} の反駁の型なので零化命題である。
<!--/-->

```agda
null¬ : ∀ {ℓ} (ℓ₀ : Level) (X : Type ℓ) → isNull ℓ₀ ((X → ⊥₀) , isProp→ isProp⊥)
null¬ ℓ₀ X P d f x = d λ p → f p x
```

<!--en-->
Two type formers remain, and they behave differently. Evidence for a disjunction of `Q`{.Agda} and `R`{.Agda} has the sum type: `inl q`{.Agda} records a proof `q`{.Agda} of `Q`{.Agda}, while `inr r`{.Agda} records a proof `r`{.Agda} of `R`{.Agda}. Even when `Q`{.Agda} and `R`{.Agda} are propositions, the sum need not be one: if both hold, its two constructors still record distinguishable choices. Evidence for an existential quantification has the Σ type: its dependent pairs contain both a [witness]{.term-ref #witness} `a : A`{.Agda} and a proof of `Q a`{.Agda}. Even though every `Q a`{.Agda} is a proposition, the witnesses in `A`{.Agda} may be distinguishable, so the Σ type need not be a proposition. Unlike the type formers above, these two carry data beyond the fact that the statement holds: the chosen side, or the chosen witness. The table collects the results.

| Type former | Type | Null for every `ℓ₀`{.Agda} |
| --- | --- | --- |
| dependent function type | `(a : A) → ⟨ Q a ⟩`{.Agda} | when every `Q a`{.Agda} is null |
| product | `⟨ Q ⟩ × ⟨ R ⟩`{.Agda} | when both factors are null |
| function type | `X → ⟨ R ⟩`{.Agda} | when `R`{.Agda} is null |
| unit type | `⊤*`{.Agda} | always |
| empty type | `⊥*`{.Agda} | always |
| refutation | `X → ⊥₀`{.Agda} | always |
| sum type | `⟨ Q ⟩ ⊎ ⟨ R ⟩`{.Agda} | not even a proposition in general |
| dependent pair type | `Σ[ a ∶ A ] ⟨ Q a ⟩`{.Agda} | not even a proposition in general |
: Type formers whose evidence is a function or a pair keep propositionhood and nullness; sums and Σ types record a choice

Forgetting the choice would make them propositions, but not yet null ones. For a proposition `Q`{.Agda} at level `ℓ₀`{.Agda}, the two sides of the sum `⟨ Q ⟩ ⊎ (⟨ Q ⟩ → ⊥₀)`{.Agda} exclude each other, so it records no choice and is already a proposition (`decProp`{.Agda} below); it is also irrefutable (`irrefutableDec`{.Agda} below). If it were null, it would follow from itself and decide `Q`{.Agda}. Double negation, on the other hand, makes any type a null proposition by `null¬`{.Agda}, but its proofs are built from refutations and contain no witness. Disjunction and existential quantification therefore need a construction generated by the witnesses that forgets which one was given and makes the result null. The [sheaf existential]{.term-ref #sheaf-existential} below is such a construction, and it answers the second opening question.
<!--zh-->
剩下的两种类型构造表现不同。析取的证据属于和类型：`inl q`{.Agda} 记录 `Q`{.Agda} 的证明 `q`{.Agda}，`inr r`{.Agda} 记录 `R`{.Agda} 的证明 `r`{.Agda}。即使 `Q`{.Agda} 与 `R`{.Agda} 都是命题，这个和类型也未必是命题；当两边都成立时，左右两个构造子仍然记录着可区分的选择。存在量化的证据属于 Σ 类型：其依值对同时包含[见证]{.term-ref #witness} `a : A`{.Agda} 与 `Q a`{.Agda} 的证明。即使每个 `Q a`{.Agda} 都是命题，`A`{.Agda} 中的见证仍可能彼此不同，所以这个 Σ 类型未必是命题。与上面的类型构造不同，这两种构造除了陈述成立之外还携带数据：所选的一侧，或所选的见证。下表汇总这些结果。

| 类型构造 | 类型 | 对每个 `ℓ₀`{.Agda} 都是零化命题 |
| --- | --- | --- |
| 依值函数类型 | `(a : A) → ⟨ Q a ⟩`{.Agda} | 当每个 `Q a`{.Agda} 都是零化命题时 |
| 积 | `⟨ Q ⟩ × ⟨ R ⟩`{.Agda} | 当两个因子都是零化命题时 |
| 函数类型 | `X → ⟨ R ⟩`{.Agda} | 当 `R`{.Agda} 是零化命题时 |
| 单元类型 | `⊤*`{.Agda} | 总是 |
| 空类型 | `⊥*`{.Agda} | 总是 |
| 反驳 | `X → ⊥₀`{.Agda} | 总是 |
| 和类型 | `⟨ Q ⟩ ⊎ ⟨ R ⟩`{.Agda} | 一般连命题都不是 |
| 依值对类型 | `Σ[ a ∶ A ] ⟨ Q a ⟩`{.Agda} | 一般连命题都不是 |
: 以函数或序对为证据的类型构造保持命题性与零化性；和类型与 Σ 类型记录了选择

忘掉选择会使它们成为命题，但还不能使它们成为零化命题。对等级 `ℓ₀`{.Agda} 上的命题 `Q`{.Agda}，和类型 `⟨ Q ⟩ ⊎ (⟨ Q ⟩ → ⊥₀)`{.Agda} 的两边互相排斥，所以它不记录任何选择，本身已是命题 (下文的 `decProp`{.Agda})；它还是不可反驳的 (下文的 `irrefutableDec`{.Agda})。若它是零化命题，它就能从自身推出，从而判定 `Q`{.Agda}。另一方面，由 `null¬`{.Agda}，双重否定能使任何类型成为零化命题，但它的证明由反驳构成，不含见证。因此，析取与存在量化需要一个由见证生成的构造，它忘掉给出的是哪个见证，并使结果成为零化命题。下文的[层化存在量化]{.term-ref #sheaf-existential}正是这样的构造，它回答了开篇的第二个问题。
<!--ja-->
残る二つの型の構成は振る舞いが異なる。選言の証拠は直和型に属する。`inl q`{.Agda} は `Q`{.Agda} の証明 `q`{.Agda} を、`inr r`{.Agda} は `R`{.Agda} の証明 `r`{.Agda} を記録する。`Q`{.Agda} と `R`{.Agda} がともに命題でも、この直和型は命題とは限らない。両方が成り立つとき、左右の構成子はなお区別できる選択を記録するからである。存在量化の証拠は Σ 型に属する。その依存対は、[証人]{.term-ref #witness} `a : A`{.Agda} と `Q a`{.Agda} の証明をともに含む。各 `Q a`{.Agda} が命題でも、`A`{.Agda} の証人どうしは区別できるかもしれないため、この Σ 型は命題とは限らない。上の型の構成と異なり、この二つは主張が成り立つこと以上のデータ、すなわち選ばれた側や選ばれた証人をもつ。次の表は結果をまとめたものである。

| 型の構成 | 型 | すべての `ℓ₀`{.Agda} について零化命題 |
| --- | --- | --- |
| 依存関数型 | `(a : A) → ⟨ Q a ⟩`{.Agda} | 各 `Q a`{.Agda} が零化命題のとき |
| 積 | `⟨ Q ⟩ × ⟨ R ⟩`{.Agda} | 二つの因子が零化命題のとき |
| 関数型 | `X → ⟨ R ⟩`{.Agda} | `R`{.Agda} が零化命題のとき |
| 単元型 | `⊤*`{.Agda} | つねに |
| 空型 | `⊥*`{.Agda} | つねに |
| 反駁 | `X → ⊥₀`{.Agda} | つねに |
| 直和型 | `⟨ Q ⟩ ⊎ ⟨ R ⟩`{.Agda} | 一般には命題ですらない |
| 依存対型 | `Σ[ a ∶ A ] ⟨ Q a ⟩`{.Agda} | 一般には命題ですらない |
: 関数または対を証拠とする型の構成は命題性と零化性を保つ。直和型と Σ 型は選択を記録する

選択を忘れれば命題にはなるが、まだ零化命題にはならない。レベル `ℓ₀`{.Agda} の命題 `Q`{.Agda} について、直和型 `⟨ Q ⟩ ⊎ (⟨ Q ⟩ → ⊥₀)`{.Agda} の二つの側は互いに排反なので、選択を記録せず、すでに命題である (後述の `decProp`{.Agda})。しかも反論不能である (後述の `irrefutableDec`{.Agda})。これが零化命題なら自分自身から導かれ、`Q`{.Agda} を判定してしまう。一方、二重否定は `null¬`{.Agda} によってどんな型も零化命題にするが、その証明は反駁から作られ、証人を含まない。したがって選言と存在量化には、証人から生成され、どの証人が与えられたかを忘れ、しかも結果を零化命題にする構成が必要である。後で導入する[層化存在量化]{.term-ref #sheaf-existential}がそのような構成であり、冒頭の第二の問いに答える。
<!--/-->

<!--en-->
### [Gluing]{.term-intro #gluing} null propositions

A family of null propositions indexed by an irrefutable `⟨ P ⟩`{.Agda} determines a single null proposition that agrees with each member. Combining the family into it is called gluing. Two laws describe gluing. Once a proof of `P`{.Agda} is given, the glued proposition equals the member at that proof. Two null propositions that are equal under an irrefutable hypothesis are equal; this second law is called *separation*.

The first law rests on contractibility. A proposition with a known proof has exactly one element up to paths, so it is contractible; `inhProp→isContr`{.Agda} builds the contractibility proof from the proof and the propositionhood certificate. A dependent function on a contractible type carries no more information than its value at the centre: `Π-contractDom`{.Agda} sends a contractibility proof `c`{.Agda} to the equivalence between `(x : A) → B x`{.Agda} and `B (c .fst)`{.Agda} that evaluates at the centre. Together they show that a function out of a proposition with a known proof `p`{.Agda} is determined by its value at `p`{.Agda}.
<!--zh-->
### [粘合]{.term-intro #gluing}零化命题

以不可反驳的 `⟨ P ⟩`{.Agda} 为索引的零化命题族决定唯一一个与每个成员一致的零化命题。把族合成这个命题称为粘合。粘合由两条定律刻画。一旦给出 `P`{.Agda} 的证明，粘合所得的命题就等于该证明处的成员。在不可反驳的假设下相等的两个零化命题相等；第二条定律称为*分离*。

第一条定律依赖可缩性。已知证明的命题在路径意义下恰有一个元素，因而是可缩的；`inhProp→isContr`{.Agda} 由这个证明和命题性证书构造可缩性证明。可缩类型上的依值函数所含的信息不多于它在中心处的值：`Π-contractDom`{.Agda} 把可缩性证明 `c`{.Agda} 送到 `(x : A) → B x`{.Agda} 与 `B (c .fst)`{.Agda} 之间、在中心处取值的等价。二者合起来表明，从已知证明 `p`{.Agda} 的命题出发的函数由它在 `p`{.Agda} 处的值决定。
<!--ja-->
### 零化命題の[貼り合わせ]{.term-intro #gluing}

反論不能な `⟨ P ⟩`{.Agda} で添字付けられた零化命題の族は、各成員と一致する零化命題をただ一つ定める。族をこの命題にまとめることを貼り合わせと呼ぶ。貼り合わせは二つの法則で記述される。`P`{.Agda} の証明が与えられれば、貼り合わせた命題はその証明での成員に等しい。反論不能な仮定のもとで等しい二つの零化命題は等しい。この第二の法則を*分離*と呼ぶ。

第一の法則は可縮性に基づく。証明がわかっている命題は、パスの意味でちょうど一つの元をもつので可縮である。`inhProp→isContr`{.Agda} は、その証明と命題性の証明書から可縮性の証明を作る。可縮な型上の依存関数は、中心での値以上の情報をもたない。`Π-contractDom`{.Agda} は可縮性の証明 `c`{.Agda} を、`(x : A) → B x`{.Agda} と `B (c .fst)`{.Agda} の間の、中心で評価する同値へ送る。両者を合わせると、証明 `p`{.Agda} がわかっている命題からの関数は、`p`{.Agda} での値によって決まる。
<!--/-->

```agda
open import Cubical.Foundations.HLevels using ( inhProp→isContr; Π-contractDom )
```

<!--en-->
In an ordinary proof we would say "let `ℓ₀`{.Agda} and `ℓ`{.Agda} be levels" once and prove the three results below under that convention. Agda expresses the same arrangement with a module whose parameters are the two levels. The declarations inside it use `ℓ₀`{.Agda} and `ℓ`{.Agda} freely; outside it, each of them takes the two levels as implicit arguments. The underscore leaves the module unnamed, so its declarations are used without a prefix.
<!--zh-->
通常的数学证明会先说一次「设 `ℓ₀`{.Agda} 与 `ℓ`{.Agda} 为等级」，再在这一约定下证明下面三个结果。Agda 用以这两个等级为参数的模块表达同样的做法。模块内的声明可以直接使用 `ℓ₀`{.Agda} 与 `ℓ`{.Agda}；在模块外，每个声明都以这两个等级为隐式参数。下划线表示模块没有名字，所以使用其中的声明时无需前缀。
<!--ja-->
通常の数学の証明なら、「`ℓ₀`{.Agda} と `ℓ`{.Agda} をレベルとする」と一度述べ、以下の三つの結果をその約束のもとで示す。Agda では同じことを、この二つのレベルを引数とするモジュールで表す。モジュールの中の宣言は `ℓ₀`{.Agda} と `ℓ`{.Agda} を自由に使い、モジュールの外ではどの宣言もこの二つのレベルを暗黙引数としてとる。アンダースコアはモジュールに名前を付けないことを表すので、その宣言は接頭辞なしで使える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ₀ ℓ : Level} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`glueHProp♯`{.Agda}) Given an irrefutable `P`{.Agda} and a family `h`{.Agda} of null propositions over `⟨ P ⟩`{.Agda}, the glued proposition is the dependent function type over `⟨ P ⟩`{.Agda}, which is null by `nullΠ`{.Agda}.
<!--zh-->
**构造** (`glueHProp♯`{.Agda}) 给定不可反驳的 `P`{.Agda} 和 `⟨ P ⟩`{.Agda} 上的零化命题族 `h`{.Agda}，[粘合]{.term-ref #gluing}所得的命题是 `⟨ P ⟩`{.Agda} 上的依值函数类型，由 `nullΠ`{.Agda} 知它是零化命题。
<!--ja-->
**構成** (`glueHProp♯`{.Agda}) 反論不能な `P`{.Agda} と `⟨ P ⟩`{.Agda} 上の零化命題の族 `h`{.Agda} が与えられたとき、[貼り合わせ]{.term-ref #gluing}た命題は `⟨ P ⟩`{.Agda} 上の依存関数型であり、`nullΠ`{.Agda} によって零化命題である。
<!--/-->

```agda
  glueHProp♯ : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → hProp♯ ℓ₀ ℓ) → hProp♯ ℓ₀ ℓ
  glueHProp♯ P d h = (((p : ⟨ P ⟩) → ⟨ h p ⟩♯) , isPropΠ λ p → ⟨ h p .fst ⟩isProp)
                   , nullΠ ℓ₀ (λ p → h p .fst) (λ p → h p .snd)
```

<!--en-->
**Lemma** (`glueHProp♯-β`{.Agda}) Once a proof `p`{.Agda} of `P`{.Agda} is given, the glued proposition equals `h p`{.Agda}. The domain `⟨ P ⟩`{.Agda} is then contractible, and `Π-contractDom`{.Agda} identifies a dependent function on a contractible domain with its value at the centre; its two directions are the implications required by `hProp♯≡`{.Agda}.
<!--zh-->
**引理** (`glueHProp♯-β`{.Agda}) 一旦给出 `P`{.Agda} 的证明 `p`{.Agda}，[粘合]{.term-ref #gluing}所得的命题就等于 `h p`{.Agda}。此时定义域 `⟨ P ⟩`{.Agda} 可缩，`Π-contractDom`{.Agda} 把可缩定义域上的依值函数等同于它在中心处的值；这个等价的两个方向正是 `hProp♯≡`{.Agda} 所需的两个蕴涵。
<!--ja-->
**補題** (`glueHProp♯-β`{.Agda}) `P`{.Agda} の証明 `p`{.Agda} が与えられれば、[貼り合わせ]{.term-ref #gluing}た命題は `h p`{.Agda} に等しい。このとき定義域 `⟨ P ⟩`{.Agda} は可縮であり、`Π-contractDom`{.Agda} は可縮な定義域上の依存関数をその中心での値と同一視する。この同値の二つの向きが、`hProp♯≡`{.Agda} に必要な二つの含意である。
<!--/-->

```agda
  glueHProp♯-β : (P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → hProp♯ ℓ₀ ℓ) (p : ⟨ P ⟩)
               → glueHProp♯ P d h ≡ h p
  glueHProp♯-β P d h p = hProp♯≡ {ℓ₀} {ℓ} (equivFun e) (invEq e)
    where e = Π-contractDom (inhProp→isContr p ⟨ P ⟩isProp)
```

<!--en-->
**Lemma** (`sepHProp♯`{.Agda}) Two null propositions that are equal under an irrefutable hypothesis are equal. Each implication is proved under the hypothesis by transporting along the given path, and the nullness of its target removes the hypothesis.
<!--zh-->
**引理** (`sepHProp♯`{.Agda}) 在一个不可反驳的假设下相等的两个零化命题相等。每个方向的蕴涵都先在该假设下沿给定路径搬运得到，再由目标的零化性去掉这个假设。
<!--ja-->
**補題** (`sepHProp♯`{.Agda}) 反論不能な仮定のもとで等しい二つの零化命題は等しい。それぞれの向きの含意は、まず仮定のもとで与えられたパスに沿って輸送して得られ、終域の零化性がその仮定を取り除く。
<!--/-->

```agda
  sepHProp♯ : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (A B : hProp♯ ℓ₀ ℓ) → (⟨ P ⟩ → A ≡ B) → A ≡ B
  sepHProp♯ P d A B k = hProp♯≡ {ℓ₀} {ℓ}
    (λ a → B .snd P d λ p → subst ⟨_⟩♯ (k p) a)
    (λ b → A .snd P d λ p → subst ⟨_⟩♯ (sym (k p)) b)
```

</div>
</details>

<!--en-->
## [Sheaves]{.term-ref #sheaf}

Gluing and separation make sense for every type, not only for propositions. Given a test `P`{.Agda} and a family `h : ⟨ P ⟩ → Y`{.Agda}, is there exactly one `y : Y`{.Agda} whose constant family `λ _ → y`{.Agda} equals `h`{.Agda}?

**Definition** (`isSheaf`{.Agda}) A type `Y`{.Agda} is a [sheaf]{.term-intro #sheaf} for `ℓ₀`{.Agda} when the answer is yes for every irrefutable `P : hProp ℓ₀`{.Agda}: the constant map from `Y`{.Agda} to `⟨ P ⟩ → Y`{.Agda} is an equivalence, so every family has a unique preimage under it. In topos theory these are the sheaves for the double-negation topology.
<!--zh-->
## [层]{.term-ref #sheaf}

粘合与分离对每个类型都有意义，而不只是对命题。给定检验 `P`{.Agda} 与族 `h : ⟨ P ⟩ → Y`{.Agda}，是否恰有一个 `y : Y`{.Agda}，其常值族 `λ _ → y`{.Agda} 等于 `h`{.Agda}？

**定义** (`isSheaf`{.Agda}) 若对每个不可反驳的 `P : hProp ℓ₀`{.Agda}，答案都是肯定的，就称类型 `Y`{.Agda} 是相对于 `ℓ₀`{.Agda} 的[层]{.term-intro #sheaf}：从 `Y`{.Agda} 到 `⟨ P ⟩ → Y`{.Agda} 的常值映射是等价，因而每个族在它之下都有唯一的原像。在拓扑斯理论中，它们就是双重否定拓扑的[层]{.term-ref #sheaf}。
<!--ja-->
## [層]{.term-ref #sheaf}

貼り合わせと分離は、命題に限らずすべての型について意味をもつ。検査 `P`{.Agda} と族 `h : ⟨ P ⟩ → Y`{.Agda} が与えられたとき、定値族 `λ _ → y`{.Agda} が `h`{.Agda} に等しい `y : Y`{.Agda} はちょうど一つあるだろうか。

**定義** (`isSheaf`{.Agda}) 各反論不能な `P : hProp ℓ₀`{.Agda} について答えが肯定的であるとき、型 `Y`{.Agda} を `ℓ₀`{.Agda} に関する[層]{.term-intro #sheaf}と呼ぶ。すなわち、`Y`{.Agda} から `⟨ P ⟩ → Y`{.Agda} への定値写像が同値であり、どの族もこの写像のもとでただ一つの逆像をもつ。トポス理論では、これは二重否定位相に関する層である。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( isEquiv )

isSheaf : ∀ {ℓ} (ℓ₀ : Level) → Type ℓ → Type (ℓ-max ℓ (ℓ-suc ℓ₀))
isSheaf ℓ₀ Y = (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → isEquiv (λ (y : Y) (_ : ⟨ P ⟩) → y)
```

<!--en-->
**Fact** (`isPropIsSheaf`{.Agda}) Being a sheaf is a proposition, since being an equivalence is.
<!--zh-->
**事实** (`isPropIsSheaf`{.Agda}) 一个类型是否为[层]{.term-ref #sheaf}，本身是命题，因为「是等价」是命题。
<!--ja-->
**事実** (`isPropIsSheaf`{.Agda}) 層であることは命題である。同値であることが命題だからである。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( isPropIsEquiv )

isPropIsSheaf : ∀ {ℓ} (ℓ₀ : Level) (Y : Type ℓ) → isProp (isSheaf ℓ₀ Y)
isPropIsSheaf ℓ₀ Y = isPropΠ2 λ _ _ → isPropIsEquiv _
```

<!--en-->
A sheaf supplies the gluing operation and its two laws. The module below fixes a sheaf `Y`{.Agda} with its proof `s`{.Agda}.
<!--zh-->
[层]{.term-ref #sheaf}提供粘合运算及其两条规律。下面的模块固定一个[层]{.term-ref #sheaf} `Y`{.Agda} 及其证明 `s`{.Agda}。
<!--ja-->
層は貼り合わせの演算とその二つの法則を与える。次のモジュールは層 `Y`{.Agda} とその証明 `s`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ ℓ₀ : Level} {Y : Type ℓ} (s : isSheaf ℓ₀ Y) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`glueSheaf`{.Agda}) A family over an irrefutable `⟨ P ⟩`{.Agda} is glued by the inverse of the constant map.
<!--zh-->
**构造** (`glueSheaf`{.Agda}) 不可反驳的 `⟨ P ⟩`{.Agda} 上的族用常值映射的逆粘合起来。
<!--ja-->
**構成** (`glueSheaf`{.Agda}) 反論不能な `⟨ P ⟩`{.Agda} 上の族は、定値写像の逆によって貼り合わされる。
<!--/-->

```agda
  open import Cubical.Foundations.Equiv using ( invIsEq )

  glueSheaf : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → Y) → Y
  glueSheaf P d = invIsEq (s P d)
```

<!--en-->
**Lemma** (`glueSheaf-β`{.Agda}) The glued element agrees with the family at every proof `p`{.Agda}. This is a round-trip law of the equivalence, an equation between functions, evaluated at `p`{.Agda} by `funExt⁻`{.Agda}.
<!--zh-->
**引理** (`glueSheaf-β`{.Agda}) 粘合所得的元素在每个证明 `p`{.Agda} 处与族一致。这是等价的一条往返律，即函数之间的等式，由 `funExt⁻`{.Agda} 在 `p`{.Agda} 处取值。
<!--ja-->
**補題** (`glueSheaf-β`{.Agda}) 貼り合わせた元は、各証明 `p`{.Agda} で族と一致する。これは同値の往復則の一つ、すなわち関数の間の等式を、`funExt⁻`{.Agda} によって `p`{.Agda} で評価したものである。
<!--/-->

```agda
  open import Cubical.Foundations.Prelude using ( funExt⁻ )
  open import Cubical.Foundations.Equiv using ( secIsEq )

  glueSheaf-β : (P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → Y) (p : ⟨ P ⟩)
              → glueSheaf P d h ≡ h p
  glueSheaf-β P d h p = funExt⁻ (secIsEq (s P d) h) p
```

<!--en-->
**Lemma** (`sepSheaf`{.Agda}) Two elements that are equal under an irrefutable hypothesis are equal. The hypothesis says that the two constant families agree, and an equivalence is an embedding, so the constant map is injective.
<!--zh-->
**引理** (`sepSheaf`{.Agda}) 在不可反驳的假设下相等的两个元素相等。该假设说的是两个常值族一致，而等价是嵌入，所以常值映射是单射。
<!--ja-->
**補題** (`sepSheaf`{.Agda}) 反論不能な仮定のもとで等しい二つの元は等しい。仮定は二つの定値族が一致することを述べており、同値は埋め込みなので、定値写像は単射である。
<!--/-->

```agda
  open import Cubical.Functions.Embedding using ( isEquiv→isEmbedding; isEmbedding→Inj )

  sepSheaf : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (a b : Y) → (⟨ P ⟩ → a ≡ b) → a ≡ b
  sepSheaf P d a b k = isEmbedding→Inj (isEquiv→isEmbedding (s P d)) a b (funExt k)
```

</div>
</details>

<!--en-->
**Lemma** (`isSheafFrom`{.Agda}) Conversely, a type is a sheaf as soon as it has a gluing operation `g`{.Agda} with the two laws above: the glued element agrees with the family at every proof, which is `β`{.Agda}, and elements equal under an irrefutable hypothesis are equal, which is `sp`{.Agda}.
<!--zh-->
**引理** (`isSheafFrom`{.Agda}) 反过来，只要一个类型带有满足上面两条规律的粘合运算 `g`{.Agda}，它就是[层]{.term-ref #sheaf}：粘合所得的元素在每个证明处与族一致，即 `β`{.Agda}；在不可反驳的假设下相等的元素相等，即 `sp`{.Agda}。
<!--ja-->
**補題** (`isSheafFrom`{.Agda}) 逆に、型が上の二つの法則を満たす貼り合わせの演算 `g`{.Agda} を持てば、それは層である。貼り合わせた元が各証明で族と一致するという法則が `β`{.Agda} であり、反論不能な仮定のもとで等しい元が等しいという法則が `sp`{.Agda} である。
<!--/-->

```agda
isSheafFrom : ∀ {ℓ ℓ₀} {Y : Type ℓ}
            → (g : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → Y) → Y)
            → ((P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → Y) (p : ⟨ P ⟩) → g P d h ≡ h p)
            → ((P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (a b : Y) → (⟨ P ⟩ → a ≡ b) → a ≡ b)
            → isSheaf ℓ₀ Y
```

<!--en-->
**Proof** Let an irrefutable `P`{.Agda} with irrefutability proof `d`{.Agda} be given. Then `g P d`{.Agda} inverts the constant map, and the two round-trip laws remain. One is `β`{.Agda} read pointwise. The other is `sp`{.Agda}, because `g P d (λ _ → y)`{.Agda} agrees with `y`{.Agda} under every proof of `P`{.Agda}.
<!--zh-->
**证明** 给定带不可反驳性证明 `d`{.Agda} 的不可反驳命题 `P`{.Agda}。这时 `g P d`{.Agda} 是常值映射的逆，还需验证两条往返律。一条逐点由 `β`{.Agda} 给出；另一条由 `sp`{.Agda} 给出，因为 `g P d (λ _ → y)`{.Agda} 在 `P`{.Agda} 的每个证明下都与 `y`{.Agda} 一致。
<!--ja-->
**証明** 反論不能性の証明 `d`{.Agda} をもつ反論不能な `P`{.Agda} が与えられたとする。このとき `g P d`{.Agda} は定値写像の逆になり、残るのは二つの往復則である。一方は `β`{.Agda} を各点で読んだものである。もう一方は `sp`{.Agda} による。`g P d (λ _ → y)`{.Agda} は `P`{.Agda} のどの証明のもとでも `y`{.Agda} と一致するからである。
<!--/-->

```agda
isSheafFrom g β sp P d = isoToIsEquiv (iso (λ y _ → y) (g P d) (λ h → funExt (β P d h))
  (λ y → sp P d (g P d (λ _ → y)) y (β P d (λ _ → y))))
  where open import Cubical.Foundations.Isomorphism using ( isoToIsEquiv )
```

<!--en-->
**Lemma** (`isSheafHProp♯`{.Agda}) The null propositions themselves form a sheaf: `glueHProp♯`{.Agda}, `glueHProp♯-β`{.Agda} and `sepHProp♯`{.Agda} are exactly the data that `isSheafFrom`{.Agda} asks for.
<!--zh-->
**引理** (`isSheafHProp♯`{.Agda}) 零化命题本身构成一个[层]{.term-ref #sheaf}：`glueHProp♯`{.Agda}、`glueHProp♯-β`{.Agda} 和 `sepHProp♯`{.Agda} 恰好就是 `isSheafFrom`{.Agda} 所要求的数据。
<!--ja-->
**補題** (`isSheafHProp♯`{.Agda}) 零化命題そのものが層をなす。`glueHProp♯`{.Agda}、`glueHProp♯-β`{.Agda}、`sepHProp♯`{.Agda} は、まさに `isSheafFrom`{.Agda} が要求するデータである。
<!--/-->

```agda
isSheafHProp♯ : ∀ {ℓ₀ ℓ} → isSheaf ℓ₀ (hProp♯ ℓ₀ ℓ)
isSheafHProp♯ {ℓ₀} {ℓ} = isSheafFrom (glueHProp♯ {ℓ₀} {ℓ}) (glueHProp♯-β {ℓ₀} {ℓ}) (sepHProp♯ {ℓ₀} {ℓ})
```

<!--en-->
**Lemma** (`isSheafΠ`{.Agda}) A dependent function type whose values are sheaves is a sheaf.
<!--zh-->
**引理** (`isSheafΠ`{.Agda}) 值域都是[层]{.term-ref #sheaf}的依值函数类型是[层]{.term-ref #sheaf}。
<!--ja-->
**補題** (`isSheafΠ`{.Agda}) 値がすべて層である依存関数型は層である。
<!--/-->

```agda
isSheafΠ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {A : Type ℓ'} {B : A → Type ℓ}
         → ((a : A) → isSheaf ℓ₀ (B a)) → isSheaf ℓ₀ ((a : A) → B a)
```

<!--en-->
**Proof** Let an irrefutable `P`{.Agda} be given. The constant map on `(a : A) → B a`{.Agda} is the composite of two equivalences. First, applying the constant map of each `B a`{.Agda} pointwise is an equivalence by `equivΠCod`{.Agda}; it produces a function of type `(a : A) → ⟨ P ⟩ → B a`{.Agda}. Second, swapping the two arguments is an isomorphism, whose round-trip laws hold by `refl`{.Agda}.
<!--zh-->
**证明** 给定不可反驳的 `P`{.Agda}。`(a : A) → B a`{.Agda} 上的常值映射是两个等价的复合。第一步，逐点作用每个 `B a`{.Agda} 上的常值映射，由 `equivΠCod`{.Agda} 知这是等价，得到类型为 `(a : A) → ⟨ P ⟩ → B a`{.Agda} 的函数。第二步，交换两个参数是同构，它的往返律都由 `refl`{.Agda} 成立。
<!--ja-->
**証明** 反論不能な `P`{.Agda} が与えられたとする。`(a : A) → B a`{.Agda} 上の定値写像は二つの同値の合成である。第一に、各 `B a`{.Agda} の定値写像を各点で適用することは、`equivΠCod`{.Agda} により同値であり、型 `(a : A) → ⟨ P ⟩ → B a`{.Agda} の関数を与える。第二に、二つの引数の入れ替えは同型であり、その往復則はどちらも `refl`{.Agda} で成り立つ。
<!--/-->

```agda
isSheafΠ {B = B} s P d = compEquiv (equivΠCod λ a → _ , s a P d) (isoToEquiv swap) .snd
  where
  open import Cubical.Foundations.Equiv using ( compEquiv; equivΠCod )
  swap : Iso ((a : _) → ⟨ P ⟩ → B a) (⟨ P ⟩ → (a : _) → B a)
  swap = iso (λ h p a → h a p) (λ h a p → h p a) (λ _ → refl) (λ _ → refl)
```

<!--en-->
For a proposition the two notions coincide.

**Lemma** (`null→isSheaf`{.Agda}) A null proposition is a sheaf. The constant map from `⟨ Q ⟩`{.Agda} to `⟨ P ⟩ → ⟨ Q ⟩`{.Agda} goes between two propositions, so a map in the opposite direction makes it an equivalence by `propBiimpl→Equiv`{.Agda}; nullness is that map.
<!--zh-->
对命题而言，这两个概念一致。

**引理** (`null→isSheaf`{.Agda}) 零化命题是[层]{.term-ref #sheaf}。从 `⟨ Q ⟩`{.Agda} 到 `⟨ P ⟩ → ⟨ Q ⟩`{.Agda} 的常值映射是在两个命题之间的映射，所以只要有反方向的映射，`propBiimpl→Equiv`{.Agda} 就使它成为等价；零化性提供的正是这个映射。
<!--ja-->
命題については、二つの概念は一致する。

**補題** (`null→isSheaf`{.Agda}) 零化命題は層である。`⟨ Q ⟩`{.Agda} から `⟨ P ⟩ → ⟨ Q ⟩`{.Agda} への定値写像は二つの命題の間の写像なので、逆向きの写像があれば `propBiimpl→Equiv`{.Agda} によって同値になる。零化性がまさにその写像を与える。
<!--/-->

```agda
null→isSheaf : ∀ {ℓ} {ℓ₀ : Level} (Q : hProp ℓ) → isNull ℓ₀ Q → isSheaf ℓ₀ ⟨ Q ⟩
null→isSheaf Q n P d = propBiimpl→Equiv ⟨ Q ⟩isProp (isProp→ ⟨ Q ⟩isProp) (λ q _ → q) (n P d) .snd
  where open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv )
```

<!--en-->
**Lemma** (`isSheaf→null`{.Agda}) Conversely, a proposition that is a sheaf is null: gluing in the sheaf `⟨ Q ⟩`{.Agda} is exactly the nullness condition.
<!--zh-->
**引理** (`isSheaf→null`{.Agda}) 反过来，是[层]{.term-ref #sheaf}的命题是零化命题：在[层]{.term-ref #sheaf} `⟨ Q ⟩`{.Agda} 中的粘合恰好就是零化条件。
<!--ja-->
**補題** (`isSheaf→null`{.Agda}) 逆に、層である命題は零化命題である。層 `⟨ Q ⟩`{.Agda} での貼り合わせは零化条件にほかならない。
<!--/-->

```agda
isSheaf→null : ∀ {ℓ} {ℓ₀ : Level} (Q : hProp ℓ) → isSheaf ℓ₀ ⟨ Q ⟩ → isNull ℓ₀ Q
isSheaf→null Q s = glueSheaf s
```

<!--en-->
**Lemma** (`isSheafΣnull`{.Agda}) Restricting a sheaf to the elements that satisfy a family of null propositions gives a sheaf.
<!--zh-->
**引理** (`isSheafΣnull`{.Agda}) 把一个[层]{.term-ref #sheaf}限制到满足一族零化命题的元素上，得到的仍是[层]{.term-ref #sheaf}。
<!--ja-->
**補題** (`isSheafΣnull`{.Agda}) 層を、零化命題の族を満たす元に制限したものは層である。
<!--/-->

```agda
isSheafΣnull : ∀ {ℓx ℓp ℓ₀} {X : Type ℓx} → isSheaf ℓ₀ X → (Q : X → hProp ℓp)
             → ((x : X) → isNull ℓ₀ (Q x)) → isSheaf ℓ₀ (Σ[ x ∶ X ] ⟨ Q x ⟩)
```

<!--en-->
**Proof** Apply `isSheafFrom`{.Agda}. The gluing `g`{.Agda} glues the first components in `X`{.Agda}. The glued element satisfies the predicate, because the predicate is null and, by `glueSheaf-β`{.Agda}, holds under every proof of the irrefutable hypothesis.
<!--zh-->
**证明** 使用 `isSheafFrom`{.Agda}。粘合运算 `g`{.Agda} 在 `X`{.Agda} 中粘合第一分量。粘合所得的元素满足该谓词，因为谓词是零化命题，而由 `glueSheaf-β`{.Agda}，它在不可反驳的假设的每个证明下都成立。
<!--ja-->
**証明** `isSheafFrom`{.Agda} を用いる。貼り合わせの演算 `g`{.Agda} は第一成分を `X`{.Agda} で貼り合わせる。貼り合わせた元が述語を満たすのは、述語が零化命題であり、`glueSheaf-β`{.Agda} によって反論不能な仮定のどの証明のもとでも成り立つからである。
<!--/-->

```agda
isSheafΣnull {ℓ₀ = ℓ₀} {X = X} sX Q nQ = isSheafFrom g β sp
  where
  g : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → Σ[ x ∶ X ] ⟨ Q x ⟩) → Σ[ x ∶ X ] ⟨ Q x ⟩
  g P d h = glueSheaf sX P d (λ p → h p .fst)
          , nQ _ P d λ p → subst (λ w → ⟨ Q w ⟩) (sym (glueSheaf-β sX P d (λ p → h p .fst) p)) (h p .snd)
```

<!--en-->
The second components lie in propositions, so `Σ≡Prop`{.Agda} reduces both laws to the laws of `X`{.Agda}.
<!--zh-->
第二分量位于命题之中，所以 `Σ≡Prop`{.Agda} 把两条规律都化归为 `X`{.Agda} 的规律。
<!--ja-->
第二成分は命題に属するので、`Σ≡Prop`{.Agda} によって二つの法則はどちらも `X`{.Agda} の法則に帰着する。
<!--/-->

```agda
  β : (P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → Σ[ x ∶ X ] ⟨ Q x ⟩) (p : ⟨ P ⟩) → g P d h ≡ h p
  β P d h p = Σ≡Prop (λ x → Q x .snd) (glueSheaf-β sX P d (λ p → h p .fst) p)
  sp : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (a b : Σ[ x ∶ X ] ⟨ Q x ⟩) → (⟨ P ⟩ → a ≡ b) → a ≡ b
  sp P d a b k = Σ≡Prop (λ x → Q x .snd) (sepSheaf sX P d (a .fst) (b .fst) λ p → cong (λ u → u .fst) (k p))
```

<!--en-->
## The [sheaf existential]{.term-intro #sheaf-existential}

A sum or a Σ type must be turned into a null proposition before it can serve as a disjunction or an existential quantification: the choice it records must be forgotten, and the result must be null. One type does both. Like the sum type, it is an inductive type given by constructors, but one of its constructors produces paths between elements rather than elements. Such a type is called a [higher inductive type]{.term-intro #higher-inductive-type}, abbreviated HIT. Here a further constructor produces elements glued along irrefutable propositions.

**Definition** (`∥_∥♯[_]`{.Agda}) The sheaf existential `∥ X ∥♯[ ℓ₀ ]`{.Agda} of a type `X`{.Agda} is the higher inductive type with three constructors:

- `∣_∣♯`{.Agda} makes an element of `X`{.Agda} a witness;
- `squash♯`{.Agda} makes any two elements equal, so the type is a proposition and forgets which witness was given;
- `irrefutable♯`{.Agda} produces an element from a function out of an irrefutable `⟨ P ⟩`{.Agda} with `P : hProp ℓ₀`{.Agda}, so the type is null by construction.

Its defining rules are

$$\frac{x:X}{|x|_\sharp:\|X\|_\sharp[\ell_0]}\qquad\frac{a,b:\|X\|_\sharp[\ell_0]}{\mathsf{squash}_\sharp\,a\,b:a\equiv b}$$

$$\frac{P:\operatorname{hProp}\,\ell_0\qquad d:\operatorname{isIrrefutable}\,P\qquad h:P\to\|X\|_\sharp[\ell_0]}{\mathsf{irrefutable}_\sharp\,P\,d\,h:\|X\|_\sharp[\ell_0]}$$
<!--zh-->
## [层化存在量化]{.term-intro #sheaf-existential}

和类型或 Σ 类型必须先变成零化命题，才能充当析取或存在量化：它所记录的选择必须被忘掉，结果还必须是零化命题。一个类型同时做到这两点。它与和类型一样，是由构造子给出的归纳类型，但其中一个构造子产生的不是元素，而是元素之间的路径。这样的类型称为[高阶归纳类型]{.term-intro #higher-inductive-type}，简称 HIT。这里还有一个构造子，产生沿不可反驳命题粘合出的元素。

**定义** (`∥_∥♯[_]`{.Agda}) 类型 `X`{.Agda} 的层化存在量化 `∥ X ∥♯[ ℓ₀ ]`{.Agda} 是具有三个构造子的高阶归纳类型：

- `∣_∣♯`{.Agda} 把 `X`{.Agda} 的元素作为见证；
- `squash♯`{.Agda} 使任意两个元素相等，因此这个类型是命题，并忘掉给出的是哪个见证；
- `irrefutable♯`{.Agda} 对 `P : hProp ℓ₀`{.Agda}，从不可反驳的 `⟨ P ⟩`{.Agda} 出发的函数产生一个元素，因此这个类型按构造就是零化命题。

其定义规则为

$$\frac{x:X}{|x|_\sharp:\|X\|_\sharp[\ell_0]}\qquad\frac{a,b:\|X\|_\sharp[\ell_0]}{\mathsf{squash}_\sharp\,a\,b:a\equiv b}$$

$$\frac{P:\operatorname{hProp}\,\ell_0\qquad d:\operatorname{isIrrefutable}\,P\qquad h:P\to\|X\|_\sharp[\ell_0]}{\mathsf{irrefutable}_\sharp\,P\,d\,h:\|X\|_\sharp[\ell_0]}$$
<!--ja-->
## [層化存在量化]{.term-intro #sheaf-existential}

直和型や Σ 型は、選言や存在量化として使う前に零化命題にしなければならない。記録された選択を忘れ、しかも結果を零化命題にする必要がある。一つの型がその両方を行う。それは直和型と同じく構成子で与えられる帰納型であるが、構成子の一つは元ではなく元の間のパスを作る。このような型を[高階帰納型]{.term-intro #higher-inductive-type}、略して HIT と呼ぶ。ここではさらに、反論不能な命題に沿って貼り合わせた元を作る構成子もある。

**定義** (`∥_∥♯[_]`{.Agda}) 型 `X`{.Agda} の層化存在量化 `∥ X ∥♯[ ℓ₀ ]`{.Agda} は、三つの構成子をもつ高階帰納型である。

- `∣_∣♯`{.Agda} は `X`{.Agda} の元を証人にする。
- `squash♯`{.Agda} は任意の二つの元を等しくするので、この型は命題であり、どの証人が与えられたかを忘れる。
- `irrefutable♯`{.Agda} は、`P : hProp ℓ₀`{.Agda} について反論不能な `⟨ P ⟩`{.Agda} からの関数から元を作るので、この型は構成上零化命題である。

その定義規則は次のとおりである。

$$\frac{x:X}{|x|_\sharp:\|X\|_\sharp[\ell_0]}\qquad\frac{a,b:\|X\|_\sharp[\ell_0]}{\mathsf{squash}_\sharp\,a\,b:a\equiv b}$$

$$\frac{P:\operatorname{hProp}\,\ell_0\qquad d:\operatorname{isIrrefutable}\,P\qquad h:P\to\|X\|_\sharp[\ell_0]}{\mathsf{irrefutable}_\sharp\,P\,d\,h:\|X\|_\sharp[\ell_0]}$$
<!--/-->

```agda
data ∥_∥♯[_] {ℓ} (X : Type ℓ) (ℓ₀ : Level) : Type (ℓ-max ℓ (ℓ-suc ℓ₀)) where
  ∣_∣♯    : X → ∥ X ∥♯[ ℓ₀ ]
  squash♯ : isProp ∥ X ∥♯[ ℓ₀ ]
  irrefutable♯  : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → ∥ X ∥♯[ ℓ₀ ]) → ∥ X ∥♯[ ℓ₀ ]
```

<!--en-->
The path constructor `squash♯`{.Agda} forgets the choice of witness. In the figure, the elements `a`{.Agda} and `b`{.Agda} of `X`{.Agda} may well differ, yet their witnesses `∣ a ∣♯`{.Agda} and `∣ b ∣♯`{.Agda} are joined by the path `squash♯ ∣ a ∣♯ ∣ b ∣♯`{.Agda}, so the sheaf existential keeps only that a witness exists.
<!--zh-->
路径构造子 `squash♯`{.Agda} 负责忘掉见证的选择。图中的 `a`{.Agda} 与 `b`{.Agda} 是 `X`{.Agda} 的元素，它们可能不同，但它们的见证 `∣ a ∣♯`{.Agda} 与 `∣ b ∣♯`{.Agda} 由路径 `squash♯ ∣ a ∣♯ ∣ b ∣♯`{.Agda} 相连，所以层化存在量化只保留「有见证」这一点。
<!--ja-->
パス構成子 `squash♯`{.Agda} が証人の選択を忘れさせる。図中の `a`{.Agda} と `b`{.Agda} は `X`{.Agda} の元であり、異なるかもしれないが、それらの証人 `∣ a ∣♯`{.Agda} と `∣ b ∣♯`{.Agda} はパス `squash♯ ∣ a ∣♯ ∣ b ∣♯`{.Agda} で結ばれる。したがって層化存在量化は、証人があることだけを保つ。
<!--/-->

<figure class="book-diagram type-comparison path-figure" id="fig-sheaf-witnesses" aria-describedby="fig-sheaf-witnesses-caption">
<div class="diagram-framed">
<div class="path-stage diagram-compact-stage" style="aspect-ratio:420/340">
<svg viewBox="0 0 420 340" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="15" y="10" width="390" height="100"/>
<rect class="diagram-space-shape" x="15" y="205" width="390" height="125"/>
<path class="diagram-map-line" d="M95 83 L95 249"/>
<path class="diagram-map-tip" d="M91 242 L95 249 L99 242"/>
<path class="diagram-map-line" d="M325 83 L325 249"/>
<path class="diagram-map-tip" d="M321 242 L325 249 L329 242"/>
<path class="diagram-path" d="M95 253 Q210 350 325 253"/>
<circle class="diagram-point" cx="95" cy="79" r="4"/>
<circle class="diagram-point" cx="325" cy="79" r="4"/>
<circle class="diagram-point" cx="95" cy="253" r="4"/>
<circle class="diagram-point" cx="325" cy="253" r="4"/>
</svg>
<span class="path-label" style="left:50%;top:10.2941%">$X$</span>
<span class="path-label" style="left:22.619%;top:16.4706%">$a$</span>
<span class="path-label" style="left:77.381%;top:16.4706%">$b$</span>
<span class="path-label" style="left:50%;top:45.2941%">$\lvert{-}\rvert_\sharp$</span>
<span class="path-label" style="left:50%;top:66.7647%">$\|X\|_\sharp[\ell_0]$</span>
<span class="path-label" style="left:13.0952%;top:74.4118%">$\lvert a\rvert_\sharp$</span>
<span class="path-label" style="left:86.9048%;top:74.4118%">$\lvert b\rvert_\sharp$</span>
<span class="path-label" style="left:50%;top:91.7647%">$\operatorname{squash}_\sharp\,\lvert a\rvert_\sharp\,\lvert b\rvert_\sharp$</span>
</div>
</div>
<figcaption id="fig-sheaf-witnesses-caption">
<!--en-->
Given `a b : X`{.Agda}, their witnesses in the sheaf existential are joined by the displayed path. The two witnesses need not be judgmentally equal; `squash♯`{.Agda} supplies their equality proof
<!--zh-->
给定 `a b : X`{.Agda}，它们在层化存在量化中的见证由图示路径相连。这两个见证未必判断相等；`squash♯`{.Agda} 给出它们之间的相等证明
<!--ja-->
`a b : X`{.Agda} が与えられると、層化存在量化におけるそれらの証人は図のパスで結ばれる。二つの証人が判断的に等しいとは限らず、`squash♯`{.Agda} がその等しさの証明を与える
<!--/-->
</figcaption>
</figure>

<!--en-->
**Construction** (`∥_∥♯ₚ[_]`{.Agda} `null∥∥♯`{.Agda})

- `∥_∥♯ₚ[_]`{.Agda} packages the sheaf existential as a proposition.
- `null∥∥♯`{.Agda} says that it is null; the constructor `irrefutable♯`{.Agda} has exactly the type of the nullness condition.
<!--zh-->
**构造** (`∥_∥♯ₚ[_]`{.Agda} `null∥∥♯`{.Agda})

- `∥_∥♯ₚ[_]`{.Agda} 把层化存在量化包装成命题。
- `null∥∥♯`{.Agda} 说它是零化命题；构造子 `irrefutable♯`{.Agda} 的类型恰好就是零化条件。
<!--ja-->
**構成** (`∥_∥♯ₚ[_]`{.Agda} `null∥∥♯`{.Agda})

- `∥_∥♯ₚ[_]`{.Agda} は層化存在量化を命題としてまとめる。
- `null∥∥♯`{.Agda} はそれが零化命題であることを述べる。構成子 `irrefutable♯`{.Agda} の型がちょうど零化条件である。
<!--/-->

```agda
∥_∥♯ₚ[_] : ∀ {ℓ} (X : Type ℓ) (ℓ₀ : Level) → hProp (ℓ-max ℓ (ℓ-suc ℓ₀))
∥ X ∥♯ₚ[ ℓ₀ ] = ∥ X ∥♯[ ℓ₀ ] , squash♯

null∥∥♯ : ∀ {ℓ} {ℓ₀ : Level} (X : Type ℓ) → isNull ℓ₀ ∥ X ∥♯ₚ[ ℓ₀ ]
null∥∥♯ X = irrefutable♯
```

<!--en-->
**Construction** (`rec♯`{.Agda}) A map from `X`{.Agda} into a null proposition `Q`{.Agda} extends to the sheaf existential.
<!--zh-->
**构造** (`rec♯`{.Agda}) 从 `X`{.Agda} 到零化命题 `Q`{.Agda} 的映射可以延拓到层化存在量化上。
<!--ja-->
**構成** (`rec♯`{.Agda}) `X`{.Agda} から零化命題 `Q`{.Agda} への写像は、層化存在量化へ延長できる。
<!--/-->

```agda
rec♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} (Q : hProp ℓ') → isNull ℓ₀ Q
     → (X → ⟨ Q ⟩) → ∥ X ∥♯[ ℓ₀ ] → ⟨ Q ⟩
```

<!--en-->
**Proof** Recurse on the three constructors. A witness `x`{.Agda} is sent to `f x`{.Agda}. The path `squash♯ a b`{.Agda} is sent to the path between the two recursive results that `Q`{.Agda} provides as a proposition. An element `irrefutable♯ P d h`{.Agda} is sent to the result of nullness applied to the recursive results along `h`{.Agda}. Thus every constructor has a target in `⟨ Q ⟩`{.Agda}, and the eliminator is defined.
<!--zh-->
**证明** 对三个构造子递归。见证 `x`{.Agda} 被送到 `f x`{.Agda}。路径 `squash♯ a b`{.Agda} 被送到 `Q`{.Agda} 作为命题所提供的、两个递归结果之间的路径。元素 `irrefutable♯ P d h`{.Agda} 被送到把零化性作用于沿 `h`{.Agda} 的递归结果所得的证明。因此每个构造子在 `⟨ Q ⟩`{.Agda} 中都有去处，消去子得以定义。
<!--ja-->
**証明** 三つの構成子について再帰する。証人 `x`{.Agda} は `f x`{.Agda} へ送られる。パス `squash♯ a b`{.Agda} は、命題 `Q`{.Agda} が与える二つの再帰的な結果の間のパスへ送られる。元 `irrefutable♯ P d h`{.Agda} は、`h`{.Agda} に沿った再帰的な結果に零化性を適用したものへ送られる。したがってどの構成子にも `⟨ Q ⟩`{.Agda} の中に行き先があり、除去子が定義される。
<!--/-->

```agda
rec♯ Q nQ f ∣ x ∣♯ = f x
rec♯ Q nQ f (squash♯ a b i) = ⟨ Q ⟩isProp (rec♯ Q nQ f a) (rec♯ Q nQ f b) i
rec♯ Q nQ f (irrefutable♯ P d h) = nQ P d λ p → rec♯ Q nQ f (h p)
```

<!--en-->
The figure shows the eliminator as a factorization. In the figure, $Q$ is a null proposition with nullness proof $n_Q$, and $f : X \to Q$ is the given map: `rec♯`{.Agda} extends `f`{.Agda} along the witness map. The target $Q$ must be null, not only a proposition: a proposition absorbs the path constructor, but only nullness supplies a value for the gluing constructor `irrefutable♯`{.Agda}.
<!--zh-->
下图把这个消去子画成分解。图中的 $Q$ 是零化命题，$n_Q$ 是其零化性证明，$f : X \to Q$ 是给定的映射：`rec♯`{.Agda} 沿见证映射延拓 `f`{.Agda}。目标 $Q$ 必须是零化命题，而不只是命题：命题能吸收路径构造子，但只有零化性才能为粘合构造子 `irrefutable♯`{.Agda} 提供值。
<!--ja-->
次の図は、この除去子を分解として表す。図中の $Q$ は零化命題で、$n_Q$ はその零化性の証明、$f : X \to Q$ は与えられた写像である。`rec♯`{.Agda} は `f`{.Agda} を証人の写像に沿って延長する。終域 $Q$ は命題であるだけでなく零化命題でなければならない。命題であればパス構成子を吸収できるが、貼り合わせの構成子 `irrefutable♯`{.Agda} に値を与えるのは零化性だけである。
<!--/-->

<figure class="book-diagram type-comparison" id="fig-sheaf-rec" aria-describedby="fig-sheaf-rec-caption">
<div class="diagram-framed type-comparison-panel">

$$n_Q : \operatorname{isNull}_{\ell_0}(Q), \qquad f : X \to Q$$

<div class="factorization-stage">
<svg viewBox="0 0 500 230" aria-hidden="true" focusable="false">
<path class="diagram-map-line" d="M88 50 H315"/>
<path class="diagram-map-tip" d="M306 45 L315 50 L306 55"/>
<path class="diagram-map-line" d="M358 76 V160"/>
<path class="diagram-map-tip" d="M353 151 L358 160 L363 151"/>
<path class="diagram-map-line" d="M72 74 L315 177"/>
<path class="diagram-map-tip" d="M303 179 L315 177 L308 167"/>
</svg>
<span class="factorization-label factorization-source">$X$</span>
<span class="factorization-label factorization-truncated">$\|X\|_{\sharp}[\ell_0]$</span>
<span class="factorization-label factorization-target">$Q$</span>
<span class="factorization-label factorization-top-map">$|{-}|_{\sharp}$</span>
<span class="factorization-label factorization-long-map">$f$</span>
<span class="factorization-label factorization-right-map">$\operatorname{rec}_{\sharp}\,Q\,n_Q\,f$</span>
</div>

$$\operatorname{rec}_{\sharp}\,Q\,n_Q\,f\,(|x|_{\sharp}) = f(x) \qquad (x : X)$$

</div>
<figcaption id="fig-sheaf-rec-caption">
<!--en-->
`rec♯`{.Agda} factors `f : X → ⟨ Q ⟩`{.Agda} through the sheaf existential, provided that `Q`{.Agda} is null. Both routes give `f x`{.Agda} on a witness `x`{.Agda}
<!--zh-->
当 `Q`{.Agda} 是零化命题时，`rec♯`{.Agda} 使 `f : X → ⟨ Q ⟩`{.Agda} 经由层化存在量化分解。对见证 `x`{.Agda}，两条路线都得到 `f x`{.Agda}
<!--ja-->
`Q`{.Agda} が零化命題であれば、`rec♯`{.Agda} は `f : X → ⟨ Q ⟩`{.Agda} を層化存在量化を経由して分解する。証人 `x`{.Agda} では、二つの経路はどちらも `f x`{.Agda} を与える
<!--/-->
</figcaption>
</figure>

<!--en-->
The sheaf existential is itself null, and every map from `X`{.Agda} into a null proposition factors through it; it is therefore called the *reflection* of `X`{.Agda} into the null propositions. The usual operations of existential quantification follow from the eliminator.

**Construction** (`bind♯`{.Agda}) A sheaf existential is continued by a function that produces another one: the target `∥ Y ∥♯ₚ[ ℓ₀ ]`{.Agda} is null by `null∥∥♯`{.Agda}, so `rec♯`{.Agda} applies.
<!--zh-->
层化存在量化本身是零化命题，而从 `X`{.Agda} 到零化命题的每个映射都经由它分解；因此称它为 `X`{.Agda} 到零化命题之中的*反射*。存在量化的常用运算都可以由消去子得到。

**构造** (`bind♯`{.Agda}) 用一个产生另一层化存在量化的函数来接续一个层化存在量化：目标 `∥ Y ∥♯ₚ[ ℓ₀ ]`{.Agda} 由 `null∥∥♯`{.Agda} 知是零化命题，所以可以使用 `rec♯`{.Agda}。
<!--ja-->
層化存在量化はそれ自身零化命題であり、`X`{.Agda} から零化命題へのどの写像もそれを経由して分解する。そこでこれを、`X`{.Agda} の零化命題への*反射*と呼ぶ。存在量化の通常の演算は除去子から得られる。

**構成** (`bind♯`{.Agda}) 層化存在量化は、別の層化存在量化を作る関数で継続できる。終域 `∥ Y ∥♯ₚ[ ℓ₀ ]`{.Agda} は `null∥∥♯`{.Agda} によって零化命題なので、`rec♯`{.Agda} が使える。
<!--/-->

```agda
bind♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} {Y : Type ℓ'}
      → ∥ X ∥♯[ ℓ₀ ] → (X → ∥ Y ∥♯[ ℓ₀ ]) → ∥ Y ∥♯[ ℓ₀ ]
bind♯ {Y = Y} t f = rec♯ ∥ Y ∥♯ₚ[ _ ] (null∥∥♯ Y) f t
```

<!--en-->
**Construction** (`map♯`{.Agda}) A function is applied to the witness by continuing with the new witness `∣ f x ∣♯`{.Agda}.
<!--zh-->
**构造** (`map♯`{.Agda}) 把函数作用于见证，只需以新的见证 `∣ f x ∣♯`{.Agda} 接续。
<!--ja-->
**構成** (`map♯`{.Agda}) 証人に関数を適用するには、新しい証人 `∣ f x ∣♯`{.Agda} で継続すればよい。
<!--/-->

```agda
map♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} {Y : Type ℓ'}
     → (X → Y) → ∥ X ∥♯[ ℓ₀ ] → ∥ Y ∥♯[ ℓ₀ ]
map♯ f t = bind♯ t λ x → ∣ f x ∣♯
```

<!--en-->
**Lemma** (`∥∥♯→¬¬`{.Agda}) A sheaf existential makes its type irrefutable: it refutes every refutation of `X`{.Agda}. The target `isIrrefutable X`{.Agda} is a double negation and hence null by `null¬`{.Agda}, so `rec♯`{.Agda} applies; a witness `x`{.Agda} refutes every refutation `nx`{.Agda} by `nx x`{.Agda}.
<!--zh-->
**引理** (`∥∥♯→¬¬`{.Agda}) 层化存在量化使它的类型不可反驳：它反驳 `X`{.Agda} 的每个反驳。目标 `isIrrefutable X`{.Agda} 是双重否定，由 `null¬`{.Agda} 知是零化命题，所以可以使用 `rec♯`{.Agda}；见证 `x`{.Agda} 以 `nx x`{.Agda} 反驳每个反驳 `nx`{.Agda}。
<!--ja-->
**補題** (`∥∥♯→¬¬`{.Agda}) 層化存在量化は、その型を反論不能にする。すなわち `X`{.Agda} のどの反駁も反駁する。終域 `isIrrefutable X`{.Agda} は二重否定なので `null¬`{.Agda} により零化命題であり、`rec♯`{.Agda} が使える。証人 `x`{.Agda} はどの反駁 `nx`{.Agda} も `nx x`{.Agda} によって反駁する。
<!--/-->

```agda
∥∥♯→¬¬ : ∀ {ℓ} {ℓ₀ : Level} {X : Type ℓ} → ∥ X ∥♯[ ℓ₀ ] → isIrrefutable X
∥∥♯→¬¬ {X = X} = rec♯ (isIrrefutable X , isProp→ isProp⊥) (null¬ _ (X → ⊥₀)) λ x nx → nx x
```

<!--en-->
**Lemma** (`absurd♯`{.Agda}) A refutation of every witness refutes the sheaf existential: by `∥∥♯→¬¬`{.Agda} the type of witnesses is irrefutable, and the refutation `k`{.Agda} is a refutation of that type.
<!--zh-->
**引理** (`absurd♯`{.Agda}) 反驳每个见证，就反驳了层化存在量化：由 `∥∥♯→¬¬`{.Agda}，见证的类型是不可反驳的，而反驳 `k`{.Agda} 恰好反驳了这个类型。
<!--ja-->
**補題** (`absurd♯`{.Agda}) すべての証人を反駁すれば、層化存在量化が反駁される。`∥∥♯→¬¬`{.Agda} により証人の型は反論不能であり、反駁 `k`{.Agda} はまさにその型の反駁である。
<!--/-->

```agda
absurd♯ : ∀ {ℓ} {ℓ₀ : Level} {X : Type ℓ} → (X → ⊥₀) → ∥ X ∥♯[ ℓ₀ ] → ⊥₀
absurd♯ k t = ∥∥♯→¬¬ t k
```

<!--en-->
## Case distinction into sheaves

A proposition `P`{.Agda} and its refutations `⟨ P ⟩ → ⊥₀`{.Agda} are mutually exclusive, so their sum is again a proposition. Excluded middle would say that this sum holds. Without it, the sum is still irrefutable, and that is enough to glue the two branches of a case distinction in any sheaf. The module below fixes `P`{.Agda}.
<!--zh-->
## 分情形落到[层]{.term-ref #sheaf}上

命题 `P`{.Agda} 与它的反驳 `⟨ P ⟩ → ⊥₀`{.Agda} 互相排斥，所以二者之和仍是命题。排中律会断言这个和成立。没有排中律时，这个和仍然是不可反驳的，而这已足以在任意[层]{.term-ref #sheaf}中粘合分情形的两个分支。下面的模块固定 `P`{.Agda}。
<!--ja-->
## 層への場合分け

命題 `P`{.Agda} とその反駁 `⟨ P ⟩ → ⊥₀`{.Agda} は互いに排反なので、それらの直和もまた命題である。排中律はこの直和が成り立つと主張するものである。排中律がなくてもこの直和は反論不能であり、それだけで任意の層の中で場合分けの二つの分岐を貼り合わせられる。次のモジュールは `P`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ₀ : Level} (P : hProp ℓ₀) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`decProp`{.Agda}) The proposition `⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀)`{.Agda} says that `P`{.Agda} is decided. Its propositionhood comes from `isProp⊎`{.Agda}: both summands are propositions, and a proof of `P`{.Agda} and a refutation of `P`{.Agda} cannot coexist.
<!--zh-->
**构造** (`decProp`{.Agda}) 命题 `⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀)`{.Agda} 说 `P`{.Agda} 已被判定。它的命题性来自 `isProp⊎`{.Agda}：两个加项都是命题，而 `P`{.Agda} 的证明与 `P`{.Agda} 的反驳不能同时存在。
<!--ja-->
**構成** (`decProp`{.Agda}) 命題 `⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀)`{.Agda} は、`P`{.Agda} が判定されていることを述べる。その命題性は `isProp⊎`{.Agda} による。二つの成分はどちらも命題であり、`P`{.Agda} の証明と `P`{.Agda} の反駁は共存できない。
<!--/-->

```agda
  open import Cubical.Data.Sum.Properties using ( isProp⊎ )

  decProp : hProp ℓ₀
  decProp = (⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀)) , isProp⊎ ⟨ P ⟩isProp (isProp→ isProp⊥) λ p np → np p
```

<!--en-->
**Lemma** (`irrefutableDec`{.Agda}) The decision proposition is irrefutable, with no assumption. Let a refutation `k`{.Agda} of the sum be given. Composing `k`{.Agda} with `inl`{.Agda} refutes `P`{.Agda}; that refutation, passed to `k`{.Agda} through `inr`{.Agda}, is a contradiction.
<!--zh-->
**引理** (`irrefutableDec`{.Agda}) 判定命题无需任何假设就是不可反驳的。给定这个和的反驳 `k`{.Agda}。把 `k`{.Agda} 与 `inl`{.Agda} 复合便反驳了 `P`{.Agda}；再把这个反驳经 `inr`{.Agda} 交给 `k`{.Agda}，就得到矛盾。
<!--ja-->
**補題** (`irrefutableDec`{.Agda}) 判定の命題は、仮定なしに反論不能である。直和の反駁 `k`{.Agda} が与えられたとする。`k`{.Agda} を `inl`{.Agda} と合成すると `P`{.Agda} の反駁が得られ、その反駁を `inr`{.Agda} を通して `k`{.Agda} に渡すと矛盾になる。
<!--/-->

```agda
  irrefutableDec : isIrrefutable ⟨ decProp ⟩
  irrefutableDec k = k (inr λ x → k (inl x))
```

<!--en-->
The two branches are given as maps from `⟨ P ⟩`{.Agda} and from `⟨ P ⟩ → ⊥₀`{.Agda} into a sheaf `Y`{.Agda}.
<!--zh-->
两个分支分别由从 `⟨ P ⟩`{.Agda} 与从 `⟨ P ⟩ → ⊥₀`{.Agda} 到[层]{.term-ref #sheaf} `Y`{.Agda} 的映射给出。
<!--ja-->
二つの分岐は、`⟨ P ⟩`{.Agda} と `⟨ P ⟩ → ⊥₀`{.Agda} から層 `Y`{.Agda} への写像として与えられる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {ℓ} {Y : Type ℓ} (s : isSheaf ℓ₀ Y) (f : ⟨ P ⟩ → Y) (g : (⟨ P ⟩ → ⊥₀) → Y) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`caseSheaf`{.Agda}) The case distinction glues `f`{.Agda} and `g`{.Agda}, combined by `⊎-rec`{.Agda} into one function on the decision, along the irrefutable proposition `decProp`{.Agda}.
<!--zh-->
**构造** (`caseSheaf`{.Agda}) 分情形就是把 `f`{.Agda} 与 `g`{.Agda} 用 `⊎-rec`{.Agda} 合成为判定上的一个函数，再沿不可反驳命题 `decProp`{.Agda} 粘合。
<!--ja-->
**構成** (`caseSheaf`{.Agda}) 場合分けとは、`f`{.Agda} と `g`{.Agda} を `⊎-rec`{.Agda} で判定上の一つの関数にまとめ、反論不能な命題 `decProp`{.Agda} に沿って貼り合わせることである。
<!--/-->

```agda
    caseSheaf : Y
    caseSheaf = glueSheaf s decProp irrefutableDec (⊎-rec f g)
```

<!--en-->
**Lemma** (`caseSheaf-yes`{.Agda}) If `P`{.Agda} holds by `x`{.Agda}, the case distinction equals `f x`{.Agda}: this is the gluing law at `inl x`{.Agda}.
<!--zh-->
**引理** (`caseSheaf-yes`{.Agda}) 若 `P`{.Agda} 由 `x`{.Agda} 成立，分情形的结果等于 `f x`{.Agda}：这是粘合律在 `inl x`{.Agda} 处的实例。
<!--ja-->
**補題** (`caseSheaf-yes`{.Agda}) `P`{.Agda} が `x`{.Agda} によって成り立つなら、場合分けの結果は `f x`{.Agda} に等しい。これは `inl x`{.Agda} での貼り合わせ則である。
<!--/-->

```agda
    caseSheaf-yes : (x : ⟨ P ⟩) → caseSheaf ≡ f x
    caseSheaf-yes x = glueSheaf-β s decProp irrefutableDec (⊎-rec f g) (inl x)
```

<!--en-->
**Lemma** (`caseSheaf-no`{.Agda}) If `P`{.Agda} is refuted by `y`{.Agda}, the case distinction equals `g y`{.Agda}: this is the gluing law at `inr y`{.Agda}.
<!--zh-->
**引理** (`caseSheaf-no`{.Agda}) 若 `P`{.Agda} 被 `y`{.Agda} 反驳，分情形的结果等于 `g y`{.Agda}：这是粘合律在 `inr y`{.Agda} 处的实例。
<!--ja-->
**補題** (`caseSheaf-no`{.Agda}) `P`{.Agda} が `y`{.Agda} によって反駁されるなら、場合分けの結果は `g y`{.Agda} に等しい。これは `inr y`{.Agda} での貼り合わせ則である。
<!--/-->

```agda
    caseSheaf-no : (y : ⟨ P ⟩ → ⊥₀) → caseSheaf ≡ g y
    caseSheaf-no y = glueSheaf-β s decProp irrefutableDec (⊎-rec f g) (inr y)
```

</div>
</details>

</div>
</details>

<!--en-->
The case distinction does not decide `P`{.Agda}. It produces one element of `Y`{.Agda}, and the two lemmas say what that element is once either branch becomes available; no branch is ever selected. This answers the third opening question: a case distinction on an undecided proposition produces data, provided the data lies in a sheaf.
<!--zh-->
分情形并没有判定 `P`{.Agda}。它产生 `Y`{.Agda} 的一个元素，两条引理说明一旦某个分支可用，这个元素是什么；分支从未被选中。这回答了开篇的第三个问题：只要数据位于[层]{.term-ref #sheaf}中，对未被判定的命题分情形就能产生数据。
<!--ja-->
場合分けは `P`{.Agda} を判定しない。それは `Y`{.Agda} の一つの元を作り、二つの補題は、どちらかの分岐が使えるようになったときにその元が何であるかを述べる。分岐が選ばれることはない。これで冒頭の第三の問いに答えたことになる。データが層の中にある限り、判定されていない命題についての場合分けはデータを作れる。
<!--/-->

<!--en-->
## The [universe of sheaves]{.term-intro #universe-of-sheaves}

Case distinction can also produce types, because the sheaves themselves form a sheaf.

**Definition** (`𝔅`{.Agda}) The universe of sheaves `𝔅 ℓ₀ ℓ`{.Agda} pairs a type at level `ℓ-max ℓ₀ ℓ`{.Agda} with a proof that it is a sheaf for `ℓ₀`{.Agda}.
<!--zh-->
## [层宇宙]{.term-intro #universe-of-sheaves}

分情形还能产生类型，因为[层]{.term-ref #sheaf}本身构成一个[层]{.term-ref #sheaf}。

**定义** (`𝔅`{.Agda}) 层宇宙 `𝔅 ℓ₀ ℓ`{.Agda} 把等级 `ℓ-max ℓ₀ ℓ`{.Agda} 上的类型与「它相对于 `ℓ₀`{.Agda} 是[层]{.term-ref #sheaf}」的证明配成一对。
<!--ja-->
## [層の宇宙]{.term-intro #universe-of-sheaves}

層そのものが層をなすので、場合分けは型も作れる。

**定義** (`𝔅`{.Agda}) 層の宇宙 `𝔅 ℓ₀ ℓ`{.Agda} は、レベル `ℓ-max ℓ₀ ℓ`{.Agda} の型と、それが `ℓ₀`{.Agda} に関して層であることの証明を対にする。
<!--/-->

```agda
𝔅 : (ℓ₀ ℓ : Level) → Type (ℓ-max (ℓ-suc ℓ₀) (ℓ-suc ℓ))
𝔅 ℓ₀ ℓ = Σ[ Y ∶ Type (ℓ-max ℓ₀ ℓ) ] isSheaf ℓ₀ Y
```

<!--en-->
The gluing in `𝔅`{.Agda} is the dependent function type over the irrefutable proposition. Its laws are equalities between types. In cubical type theory, `ua`{.Agda} turns an equivalence of types into a path between them; this principle is called [univalence]{.term-intro #univalence}. The module below fixes the two levels, this time as explicit parameters, so that outside it the levels are written out, as in `isSheaf𝔅 ℓ₀ ℓ`{.Agda}.
<!--zh-->
`𝔅`{.Agda} 中的粘合就是不可反驳命题上的依值函数类型。它的规律是类型之间的等式。在立方类型论中，`ua`{.Agda} 把类型之间的等价变成它们之间的路径；这一原理称为[泛等性]{.term-intro #univalence}。下面的模块固定两个等级，这次作为显式参数，所以在模块外要写出这两个等级，例如 `isSheaf𝔅 ℓ₀ ℓ`{.Agda}。
<!--ja-->
`𝔅`{.Agda} での貼り合わせは反論不能な命題上の依存関数型である。その法則は型の間の等式である。立方型理論では、`ua`{.Agda} が型の間の同値をそれらの間のパスに変える。この原理を[一価性]{.term-intro #univalence}と呼ぶ。次のモジュールは二つのレベルを、今度は明示的な引数として固定する。そのためモジュールの外では、`isSheaf𝔅 ℓ₀ ℓ`{.Agda} のようにレベルを書き出す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (ℓ₀ ℓ : Level) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`glue𝔅`{.Agda}) A family of sheaves over an irrefutable `⟨ P ⟩`{.Agda} is glued to the type of its dependent functions, which is a sheaf by `isSheafΠ`{.Agda}.
<!--zh-->
**构造** (`glue𝔅`{.Agda}) 不可反驳的 `⟨ P ⟩`{.Agda} 上的[层]{.term-ref #sheaf}族被粘合为它的依值函数类型，由 `isSheafΠ`{.Agda} 知后者是[层]{.term-ref #sheaf}。
<!--ja-->
**構成** (`glue𝔅`{.Agda}) 反論不能な `⟨ P ⟩`{.Agda} 上の層の族は、その依存関数の型へと貼り合わされる。`isSheafΠ`{.Agda} によってこれは層である。
<!--/-->

```agda
  glue𝔅 : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → 𝔅 ℓ₀ ℓ) → 𝔅 ℓ₀ ℓ
  glue𝔅 P d F = ((p : ⟨ P ⟩) → F p .fst) , isSheafΠ (λ p → F p .snd)
```

<!--en-->
**Lemma** (`glue𝔅-β`{.Agda}) The constant family at the glued type is the given family `F`{.Agda}. By function extensionality it suffices to compare them at each proof `p`{.Agda}. There the domain `⟨ P ⟩`{.Agda} is contractible, so `Π-contractDom`{.Agda} gives an equivalence from the glued type to `F p .fst`{.Agda}; univalence makes it a path, and `Σ≡Prop`{.Agda} ignores the sheaf proofs.
<!--zh-->
**引理** (`glue𝔅-β`{.Agda}) 以粘合所得类型为值的常值族就是给定的族 `F`{.Agda}。由函数外延性，只需在每个证明 `p`{.Agda} 处比较二者。此时定义域 `⟨ P ⟩`{.Agda} 可缩，所以 `Π-contractDom`{.Agda} 给出从粘合所得类型到 `F p .fst`{.Agda} 的等价；泛等性把它变成路径，`Σ≡Prop`{.Agda} 则忽略[层]{.term-ref #sheaf}性的证明。
<!--ja-->
**補題** (`glue𝔅-β`{.Agda}) 貼り合わせた型を値とする定値族は、与えられた族 `F`{.Agda} に等しい。関数外延性により、各証明 `p`{.Agda} で両者を比べればよい。そこでは定義域 `⟨ P ⟩`{.Agda} が可縮なので、`Π-contractDom`{.Agda} が貼り合わせた型から `F p .fst`{.Agda} への同値を与える。[一価性]{.term-ref #univalence}がそれをパスに変え、`Σ≡Prop`{.Agda} が層であることの証明を無視する。
<!--/-->

```agda
  open import Cubical.Foundations.Univalence using ( ua )

  glue𝔅-β : (P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (F : ⟨ P ⟩ → 𝔅 ℓ₀ ℓ) → (λ _ → glue𝔅 P d F) ≡ F
  glue𝔅-β P d F = funExt λ p →
    Σ≡Prop (isPropIsSheaf ℓ₀) (ua (Π-contractDom (inhProp→isContr p ⟨ P ⟩isProp)))
```

<!--en-->
**Lemma** (`glue𝔅-const`{.Agda}) Gluing the constant family at a sheaf `Y`{.Agda} returns `Y`{.Agda}. The glued type is `⟨ P ⟩ → Y`{.Agda}, and the constant map from `Y`{.Agda} to it is an equivalence because `Y`{.Agda} is a sheaf. Univalence turns the inverse equivalence into a path from the glued type to `Y`{.Agda}.
<!--zh-->
**引理** (`glue𝔅-const`{.Agda}) 粘合取值为[层]{.term-ref #sheaf} `Y`{.Agda} 的常值族，得回 `Y`{.Agda}。粘合所得类型是 `⟨ P ⟩ → Y`{.Agda}，因为 `Y`{.Agda} 是[层]{.term-ref #sheaf}，从 `Y`{.Agda} 到它的常值映射是等价。泛等性把逆等价变成从粘合所得类型到 `Y`{.Agda} 的路径。
<!--ja-->
**補題** (`glue𝔅-const`{.Agda}) 層 `Y`{.Agda} を値とする定値族を貼り合わせると、`Y`{.Agda} に戻る。貼り合わせた型は `⟨ P ⟩ → Y`{.Agda} であり、`Y`{.Agda} が層なので、`Y`{.Agda} からそれへの定値写像は同値である。[一価性]{.term-ref #univalence}がその逆の同値を、貼り合わせた型から `Y`{.Agda} へのパスに変える。
<!--/-->

```agda
  open import Cubical.Foundations.Equiv using ( invEquiv )

  glue𝔅-const : (P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (Y : 𝔅 ℓ₀ ℓ) → glue𝔅 P d (λ _ → Y) ≡ Y
  glue𝔅-const P d (Y , sY) = Σ≡Prop (isPropIsSheaf ℓ₀) (ua (invEquiv ((λ y _ → y) , sY P d)))
```

<!--en-->
**Theorem** (`isSheaf𝔅`{.Agda}) The universe of sheaves is a sheaf. For a test `P`{.Agda}, the constant map from `𝔅 ℓ₀ ℓ`{.Agda} to the functions from `⟨ P ⟩`{.Agda} into it has the inverse `glue𝔅 P d`{.Agda}, and the two lemmas are the two round-trip laws of this isomorphism.
<!--zh-->
**定理** (`isSheaf𝔅`{.Agda}) 层宇宙是[层]{.term-ref #sheaf}。给定检验 `P`{.Agda}，常值映射把 `𝔅 ℓ₀ ℓ`{.Agda} 送入从 `⟨ P ⟩`{.Agda} 出发、取值于 `𝔅 ℓ₀ ℓ`{.Agda} 的函数，它以 `glue𝔅 P d`{.Agda} 为逆；两条引理正是这个同构的两条往返律。
<!--ja-->
**定理** (`isSheaf𝔅`{.Agda}) 層の宇宙は層である。検査 `P`{.Agda} について、`𝔅 ℓ₀ ℓ`{.Agda} を `⟨ P ⟩`{.Agda} から `𝔅 ℓ₀ ℓ`{.Agda} への関数の型へ送る定値写像は `glue𝔅 P d`{.Agda} を逆にもち、二つの補題はこの同型の二つの往復則である。
<!--/-->

```agda
  isSheaf𝔅 : isSheaf ℓ₀ (𝔅 ℓ₀ ℓ)
  isSheaf𝔅 P d = isoToEquiv (iso (λ Y _ → Y) (glue𝔅 P d) (glue𝔅-β P d) (glue𝔅-const P d)) .snd
```

</div>
</details>

<!--en-->
With `isSheaf𝔅`{.Agda}, the case distinction `caseSheaf`{.Agda} applies to `𝔅 ℓ₀ ℓ`{.Agda} itself: a sheaf can be defined by cases on an undecided proposition, and it equals the branch that becomes available.
<!--zh-->
有了 `isSheaf𝔅`{.Agda}，分情形 `caseSheaf`{.Agda} 就可以作用于 `𝔅 ℓ₀ ℓ`{.Agda} 本身：[层]{.term-ref #sheaf}可以对未被判定的命题分情形来定义，并且等于可用的那个分支。
<!--ja-->
`isSheaf𝔅`{.Agda} により、場合分け `caseSheaf`{.Agda} は `𝔅 ℓ₀ ℓ`{.Agda} そのものに適用できる。層は判定されていない命題についての場合分けで定義でき、使えるようになった分岐に等しい。
<!--/-->

<!--en-->
## [Definite description]{.term-ref #definite-description}

A sheaf existential does not in general supply a witness. When the witness is unique and lies in a sheaf, however, it can be obtained as data. This is the [definite description]{.term-intro #definite-description} of the element satisfying a property. The module below fixes a sheaf `Y`{.Agda}, a property `φ`{.Agda} with null values, and its uniqueness.
<!--zh-->
## [限定摹状词]{.term-ref #definite-description}

层化存在量化一般不提供见证。然而当见证唯一且位于[层]{.term-ref #sheaf}中时，它可以作为数据取得。这就是满足某一性质的元素的[限定摹状词]{.term-intro #definite-description}。下面的模块固定一个[层]{.term-ref #sheaf} `Y`{.Agda}、一个取值为零化命题的性质 `φ`{.Agda}，以及它的唯一性。
<!--ja-->
## [確定記述]{.term-ref #definite-description}

層化存在量化は一般には証人を与えない。しかし証人が一意で層の中にあるときは、それをデータとして取り出せる。これが、性質を満たす元の[確定記述]{.term-intro #definite-description}である。次のモジュールは、層 `Y`{.Agda}、値が零化命題である性質 `φ`{.Agda}、およびその一意性を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ₀ ℓy ℓp : Level} {Y : Type ℓy} (sY : isSheaf ℓ₀ Y) (φ : Y → hProp ℓp)
         (nφ : (y : Y) → isNull ℓ₀ (φ y)) (unique : (y y' : Y) → ⟨ φ y ⟩ → ⟨ φ y' ⟩ → y ≡ y') where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`Described`{.Agda}) By uniqueness, the type of elements satisfying `φ`{.Agda} is a proposition: two such pairs have equal first components, and `Σ≡Prop`{.Agda} discards the second.
<!--zh-->
**构造** (`Described`{.Agda}) 由唯一性，满足 `φ`{.Agda} 的元素构成的类型是命题：两个这样的序对第一分量相等，`Σ≡Prop`{.Agda} 则忽略第二分量。
<!--ja-->
**構成** (`Described`{.Agda}) 一意性により、`φ`{.Agda} を満たす元の型は命題である。そのような二つの対は第一成分が等しく、`Σ≡Prop`{.Agda} が第二成分を無視する。
<!--/-->

```agda
  Described : hProp (ℓ-max ℓy ℓp)
  Described = (Σ[ y ∶ Y ] ⟨ φ y ⟩) , λ u v →
    Σ≡Prop (λ z → ⟨ φ z ⟩isProp) (unique (u .fst) (v .fst) (u .snd) (v .snd))
```

<!--en-->
**Theorem** (`extract`{.Agda}) A sheaf existential of a unique element of a sheaf yields that element together with its property.
<!--zh-->
**定理** (`extract`{.Agda}) [层]{.term-ref #sheaf}中唯一元素的层化存在量化给出这个元素及其性质。
<!--ja-->
**定理** (`extract`{.Agda}) 層の一意な元の層化存在量化は、その元とその性質を与える。
<!--/-->

```agda
  extract : ∥ Σ[ y ∶ Y ] ⟨ φ y ⟩ ∥♯[ ℓ₀ ] → Σ[ y ∶ Y ] ⟨ φ y ⟩
```

<!--en-->
**Proof** The pairs satisfying `φ`{.Agda} form a sheaf by `isSheafΣnull`{.Agda}, since `Y`{.Agda} is a sheaf and every value of `φ`{.Agda} is null. The proposition `Described`{.Agda} is therefore null by `isSheaf→null`{.Agda}, and `rec♯`{.Agda} eliminates the sheaf existential into it, keeping each witness as it is.
<!--zh-->
**证明** 由 `isSheafΣnull`{.Agda}，满足 `φ`{.Agda} 的序对构成[层]{.term-ref #sheaf}，因为 `Y`{.Agda} 是[层]{.term-ref #sheaf}，且 `φ`{.Agda} 的每个值都是零化命题。于是由 `isSheaf→null`{.Agda}，命题 `Described`{.Agda} 是零化命题，`rec♯`{.Agda} 把层化存在量化消去到它之中，每个见证保持原样。
<!--ja-->
**証明** `Y`{.Agda} は層であり、`φ`{.Agda} の値はすべて零化命題なので、`isSheafΣnull`{.Agda} によって `φ`{.Agda} を満たす対は層をなす。したがって `isSheaf→null`{.Agda} により命題 `Described`{.Agda} は零化命題であり、`rec♯`{.Agda} が層化存在量化をそこへ除去する。各証人はそのまま保たれる。
<!--/-->

```agda
  extract = rec♯ Described (isSheaf→null Described (isSheafΣnull sY φ nφ)) (λ s → s)
```

</div>
</details>

<!--en-->
The sheaf existential at level `ℓ₀`{.Agda} can be eliminated into any null proposition, whatever its level, and uniqueness together with the sheaf condition makes the type of witnesses such a proposition. So the witness is obtained with no assumption, even when `Y`{.Agda} and `φ`{.Agda} live at levels above `ℓ₀`{.Agda}.
<!--zh-->
等级 `ℓ₀`{.Agda} 上的层化存在量化可以消去到任何零化命题之中，不论其等级如何，而唯一性与[层]{.term-ref #sheaf}条件使见证的类型成为这样的命题。所以即使 `Y`{.Agda} 与 `φ`{.Agda} 位于高于 `ℓ₀`{.Agda} 的等级，见证也无需任何假设即可取得。
<!--ja-->
レベル `ℓ₀`{.Agda} の層化存在量化は、レベルにかかわらず任意の零化命題へ除去でき、一意性と層の条件が証人の型をそのような命題にする。したがって `Y`{.Agda} と `φ`{.Agda} が `ℓ₀`{.Agda} より上のレベルにあっても、証人は仮定なしに得られる。
<!--/-->

<!--en-->
## Truth values and connectives

At which level should the truth values lie, relative to their tests? The sheaf existential at level `ℓ₀`{.Agda} quantifies over `hProp ℓ₀`{.Agda}, a type at level `ℓ-suc ℓ₀`{.Agda}, so a disjunction or an existential quantification of propositions at level `ℓ`{.Agda} lies at level `ℓ-max ℓ (ℓ-suc ℓ₀)`{.Agda}. It stays at level `ℓ`{.Agda} exactly when `ℓ`{.Agda} is at least `ℓ-suc ℓ₀`{.Agda}. One level above the tests is therefore the lowest level at which every connective below keeps the level of its operands.

**Definition** (`Ω♯⁺`{.Agda}) The truth values of the logic of null propositions at level `ℓ`{.Agda} are the null propositions one level up: the propositions at level `ℓ-suc ℓ`{.Agda} that are null for irrefutable propositions at level `ℓ`{.Agda}.
<!--zh-->
## 真值与联结词

真值应当相对于检验位于哪个等级？等级 `ℓ₀`{.Agda} 上的层化存在量化以 `hProp ℓ₀`{.Agda} 为量化范围，这是等级 `ℓ-suc ℓ₀`{.Agda} 上的类型，所以等级 `ℓ`{.Agda} 上命题的析取或存在量化位于等级 `ℓ-max ℓ (ℓ-suc ℓ₀)`{.Agda}。它恰好在 `ℓ`{.Agda} 不低于 `ℓ-suc ℓ₀`{.Agda} 时留在等级 `ℓ`{.Agda}。因此，要让下面的每个联结词都保持运算对象的等级，命题最低要比检验高一级。

**定义** (`Ω♯⁺`{.Agda}) 等级 `ℓ`{.Agda} 上零化命题逻辑的真值，是高一级的零化命题：等级 `ℓ-suc ℓ`{.Agda} 上、相对于等级 `ℓ`{.Agda} 的不可反驳命题为零化的命题。
<!--ja-->
## 真理値と結合子

真理値は、その検査に対してどのレベルにあるべきだろうか。レベル `ℓ₀`{.Agda} の層化存在量化は、レベル `ℓ-suc ℓ₀`{.Agda} の型 `hProp ℓ₀`{.Agda} を量化するので、レベル `ℓ`{.Agda} の命題の選言や存在量化はレベル `ℓ-max ℓ (ℓ-suc ℓ₀)`{.Agda} にある。これがレベル `ℓ`{.Agda} にとどまるのは、`ℓ`{.Agda} が `ℓ-suc ℓ₀`{.Agda} 以上のときに限る。したがって、以下のどの結合子も被演算子のレベルを保つ最も低いレベルは、検査より一つ上のレベルである。

**定義** (`Ω♯⁺`{.Agda}) レベル `ℓ`{.Agda} における零化命題の論理の真理値とは、一つ上の零化命題、すなわちレベル `ℓ-suc ℓ`{.Agda} の命題のうち、レベル `ℓ`{.Agda} の反論不能な命題に関して零化命題であるものである。
<!--/-->

```agda
Ω♯⁺ : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
Ω♯⁺ ℓ = hProp♯ ℓ (ℓ-suc ℓ)
```

<!--en-->
**Lemma** (`Ω♯⁺≡`{.Agda}) Two truth values of `Ω♯⁺ ℓ`{.Agda} are equal when each implies the other. This is `hProp♯≡`{.Agda} at the levels `ℓ`{.Agda} and `ℓ-suc ℓ`{.Agda}.
<!--zh-->
**引理** (`Ω♯⁺≡`{.Agda}) `Ω♯⁺ ℓ`{.Agda} 的两个真值若互相蕴涵则相等。这就是取在等级 `ℓ`{.Agda} 与 `ℓ-suc ℓ`{.Agda} 上的 `hProp♯≡`{.Agda}。
<!--ja-->
**補題** (`Ω♯⁺≡`{.Agda}) `Ω♯⁺ ℓ`{.Agda} の二つの真理値は、互いに他を含意すれば等しい。これはレベル `ℓ`{.Agda} と `ℓ-suc ℓ`{.Agda} での `hProp♯≡`{.Agda} である。
<!--/-->

```agda
Ω♯⁺≡ : ∀ {ℓ} {A B : Ω♯⁺ ℓ} → (⟨ A ⟩♯ → ⟨ B ⟩♯) → (⟨ B ⟩♯ → ⟨ A ⟩♯) → A ≡ B
Ω♯⁺≡ {ℓ} = hProp♯≡ {ℓ} {ℓ-suc ℓ}
```

<!--en-->
**Construction** (`recΩ`{.Agda}) For a truth value `T`{.Agda} of this logic, the eliminator `rec♯`{.Agda} takes its nullness from `T`{.Agda} itself.
<!--zh-->
**构造** (`recΩ`{.Agda}) 对这一逻辑的真值 `T`{.Agda}，消去子 `rec♯`{.Agda} 所需的零化性直接取自 `T`{.Agda} 本身。
<!--ja-->
**構成** (`recΩ`{.Agda}) この論理の真理値 `T`{.Agda} については、除去子 `rec♯`{.Agda} に必要な零化性を `T`{.Agda} 自身から取る。
<!--/-->

```agda
recΩ : ∀ {ℓ ℓx} {X : Type ℓx} (T : Ω♯⁺ ℓ) → (X → ⟨ T ⟩♯) → ∥ X ∥♯[ ℓ ] → ⟨ T ⟩♯
recΩ T = rec♯ (T .fst) (T .snd)
```

<!--en-->
Taking the propositions at the same level as their tests gives a second type of truth values, one level lower. Its disjunction and existential quantification lie one level up, in `Ω♯⁺`{.Agda}.

**Definition** (`Ω♯`{.Agda}) The *small truth values* at level `ℓ`{.Agda} are the propositions at level `ℓ`{.Agda} that are null for irrefutable propositions at the same level `ℓ`{.Agda}.
<!--zh-->
把命题取在与检验相同的等级上，就得到第二种真值类型，它低一个等级。它的析取与存在量化位于高一级的 `Ω♯⁺`{.Agda} 中。

**定义** (`Ω♯`{.Agda}) 等级 `ℓ`{.Agda} 上的*小真值*，是等级 `ℓ`{.Agda} 上、相对于同一等级 `ℓ`{.Agda} 的不可反驳命题为零化的命题。
<!--ja-->
命題を検査と同じレベルにとると、一つ低いレベルにある第二の真理値の型が得られる。その選言と存在量化は、一つ上の `Ω♯⁺`{.Agda} にある。

**定義** (`Ω♯`{.Agda}) レベル `ℓ`{.Agda} の*小さな真理値*とは、レベル `ℓ`{.Agda} の命題のうち、同じレベル `ℓ`{.Agda} の反論不能な命題に関して零化命題であるものである。
<!--/-->

```agda
Ω♯ : (ℓ : Level) → Type (ℓ-suc ℓ)
Ω♯ ℓ = hProp♯ ℓ ℓ
```

<!--en-->
**Lemma** (`Ω♯≡`{.Agda}) Two small truth values are equal when each implies the other. This is `hProp♯≡`{.Agda} with both levels given: the level `ℓ-max ℓ ℓ`{.Agda} of the underlying proposition reduces to `ℓ`{.Agda}, so Agda cannot recover the two levels from it.
<!--zh-->
**引理** (`Ω♯≡`{.Agda}) 两个小真值若互相蕴涵则相等。这就是写明两个等级的 `hProp♯≡`{.Agda}：[底层]{.gloss}命题的等级 `ℓ-max ℓ ℓ`{.Agda} 化简为 `ℓ`{.Agda}，所以 Agda 无法从中还原这两个等级。
<!--ja-->
**補題** (`Ω♯≡`{.Agda}) 二つの小さな真理値は、互いに他を含意すれば等しい。これは二つのレベルを明示した `hProp♯≡`{.Agda} である。基礎となる命題のレベル `ℓ-max ℓ ℓ`{.Agda} は `ℓ`{.Agda} に簡約されるので、Agda はそこから二つのレベルを復元できない。
<!--/-->

```agda
Ω♯≡ : ∀ {ℓ} {A B : Ω♯ ℓ} → (⟨ A ⟩♯ → ⟨ B ⟩♯) → (⟨ B ⟩♯ → ⟨ A ⟩♯) → A ≡ B
Ω♯≡ {ℓ} = hProp♯≡ {ℓ} {ℓ}
```

<!--en-->
The connectives of this logic are collected in a module that fixes two levels: the level `ℓ₀`{.Agda} of the irrefutable hypotheses and the level `ℓ`{.Agda} of the propositions. The truth values `Ω♯⁺ ℓ₀`{.Agda} are the case where `ℓ`{.Agda} is `ℓ-suc ℓ₀`{.Agda}, and the small truth values `Ω♯ ℓ₀`{.Agda} are the case where the two levels agree. Unlike the modules above, this one has a name, `Connectives`{.Agda}, so that its connectives can be opened together at any pair of levels.

Each connective applies a type former to underlying types. Truth, falsity, conjunction, implication, negation and universal quantification use type formers that keep nullness, and the closure lemmas above are their proofs of nullness. Disjunction and existential quantification apply the sheaf existential to a sum or a Σ type. These two also have a weaker form, the double negation of the same sum or Σ type, which is null by `null¬`{.Agda} and follows from the strong form by `∥∥♯→¬¬`{.Agda}. A tilde above the symbol marks the strong form defined here. The other connectives have only one form and keep the plain symbols.
<!--zh-->
这一逻辑的联结词收在一个固定两个等级的模块中：不可反驳的假设所在的等级 `ℓ₀`{.Agda}，以及命题所在的等级 `ℓ`{.Agda}。真值 `Ω♯⁺ ℓ₀`{.Agda} 是 `ℓ`{.Agda} 取 `ℓ-suc ℓ₀`{.Agda} 的情形，小真值 `Ω♯ ℓ₀`{.Agda} 是两个等级相同的情形。与上面的模块不同，这个模块有名字 `Connectives`{.Agda}，所以可以在任意一对等级上一并打开其中的联结词。

每个联结词都对底层类型作用一个类型构造。真、假、合取、蕴涵、否定与全称量化使用保持零化性的类型构造，上面的封闭性引理就是它们的零化性证明。析取与存在量化则对和类型或 Σ 类型取层化存在量化。这两者还有较弱的形式，即同一个和类型或 Σ 类型的双重否定：由 `null¬`{.Agda} 知它是零化命题，由 `∥∥♯→¬¬`{.Agda} 知它可由强形式推出。符号正上方的波浪号标记这里定义的强形式。其余联结词只有一种形式，使用不带标记的符号。
<!--ja-->
この論理の結合子は、二つのレベルを固定したモジュールにまとめる。反論不能な仮定のレベル `ℓ₀`{.Agda} と、命題のレベル `ℓ`{.Agda} である。真理値 `Ω♯⁺ ℓ₀`{.Agda} は `ℓ`{.Agda} が `ℓ-suc ℓ₀`{.Agda} である場合であり、小さな真理値 `Ω♯ ℓ₀`{.Agda} は二つのレベルが一致する場合である。上のモジュールと異なり、このモジュールには `Connectives`{.Agda} という名前があるので、その結合子を任意の二つのレベルでまとめて開ける。

各結合子は、基礎型に型の構成を施す。真、偽、連言、含意、否定、全称量化は零化性を保つ型の構成を用い、上の閉性の補題がそれらの零化性の証明である。選言と存在量化は、直和型や Σ 型に層化存在量化を施す。この二つにはより弱い形もある。それは同じ直和型や Σ 型の二重否定で、`null¬`{.Agda} によって零化命題であり、`∥∥♯→¬¬`{.Agda} によって強い形から導かれる。記号の真上のチルダは、ここで定義する強い形を表す。ほかの結合子は一つの形しかもたず、印のない記号を用いる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Connectives {ℓ₀ ℓ : Level} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The connectives take the precedences of logic: negation binds most tightly, then conjunction and disjunction, then implication, and the binary connectives group to the right. Thus `¬ A ∧ B ⇒ C`{.Agda} reads as `((¬ A) ∧ B) ⇒ C`{.Agda}. Quantification binds most loosely, so in `∀[ x ] P`{.Agda} and `∃̃[ x ] P`{.Agda} the proposition `P`{.Agda} extends as far to the right as possible.
<!--zh-->
这些联结词采用逻辑中的优先级：否定结合得最紧，其次是合取与析取，再次是蕴涵；二元联结词向右结合。因此 `¬ A ∧ B ⇒ C`{.Agda} 读作 `((¬ A) ∧ B) ⇒ C`{.Agda}。量化结合得最松，所以在 `∀[ x ] P`{.Agda} 与 `∃̃[ x ] P`{.Agda} 中，命题 `P`{.Agda} 尽可能向右延伸。
<!--ja-->
これらの結合子は論理の優先順位に従う。否定が最も強く結合し、次に連言と選言、その次が含意であり、二項結合子は右に結合する。したがって `¬ A ∧ B ⇒ C`{.Agda} は `((¬ A) ∧ B) ⇒ C`{.Agda} と読む。量化は最も弱く結合するので、`∀[ x ] P`{.Agda} や `∃̃[ x ] P`{.Agda} の命題 `P`{.Agda} はできるだけ右まで及ぶ。
<!--/-->

```agda
  infixr 12 _∧_ _∨̃_
  infixr 10 _⇒_
  infix  13 ¬_
  infix  2 ∀[]-syntax ∀[∶]-syntax ∃̃[]-syntax ∃̃[∶]-syntax
```

<!--en-->
**Construction** (`⊤`{.Agda} `⊥`{.Agda})

- `⊤`{.Agda} is truth, the unit type, null by `null⊤`{.Agda}.
- `⊥`{.Agda} is falsity, the empty type, null by `null⊥`{.Agda}.
<!--zh-->
**构造** (`⊤`{.Agda} `⊥`{.Agda})

- `⊤`{.Agda} 是真，即单元类型，由 `null⊤`{.Agda} 知其为零化命题。
- `⊥`{.Agda} 是假，即空类型，由 `null⊥`{.Agda} 知其为零化命题。
<!--ja-->
**構成** (`⊤`{.Agda} `⊥`{.Agda})

- `⊤`{.Agda} は真、すなわち単元型であり、`null⊤`{.Agda} によって零化命題である。
- `⊥`{.Agda} は偽、すなわち空型であり、`null⊥`{.Agda} によって零化命題である。
<!--/-->

```agda
  ⊤ ⊥ : hProp♯ ℓ₀ ℓ
  ⊤ = (⊤* , isProp⊤*) , null⊤ ℓ₀
  ⊥ = (⊥* , isProp⊥*) , null⊥ ℓ₀
```

<!--en-->
**Construction** (`_∧_`{.Agda} `_⇒_`{.Agda})

- `_∧_`{.Agda} is conjunction, the product, null by `null×`{.Agda}.
- `_⇒_`{.Agda} is implication, the function type, null by `null→`{.Agda}.
<!--zh-->
**构造** (`_∧_`{.Agda} `_⇒_`{.Agda})

- `_∧_`{.Agda} 是合取，即积，由 `null×`{.Agda} 知其为零化命题。
- `_⇒_`{.Agda} 是蕴涵，即函数类型，由 `null→`{.Agda} 知其为零化命题。
<!--ja-->
**構成** (`_∧_`{.Agda} `_⇒_`{.Agda})

- `_∧_`{.Agda} は連言、すなわち積であり、`null×`{.Agda} によって零化命題である。
- `_⇒_`{.Agda} は含意、すなわち関数型であり、`null→`{.Agda} によって零化命題である。
<!--/-->

```agda
  _∧_ _⇒_ : hProp♯ ℓ₀ ℓ → hProp♯ ℓ₀ ℓ → hProp♯ ℓ₀ ℓ
  A ∧ B = ((⟨ A ⟩♯ × ⟨ B ⟩♯) , isProp× ⟨ A .fst ⟩isProp ⟨ B .fst ⟩isProp)
        , null× ℓ₀ (A .fst) (B .fst) (A .snd) (B .snd)
  A ⇒ B = ((⟨ A ⟩♯ → ⟨ B ⟩♯) , isProp→ ⟨ B .fst ⟩isProp) , null→ ℓ₀ ⟨ A ⟩♯ (B .fst) (B .snd)
```

<!--en-->
**Construction** (`_∨̃_`{.Agda}) Disjunction is the sheaf existential of the sum of the two underlying types. It lies at level `ℓ-max ℓ (ℓ-suc ℓ₀)`{.Agda}: for the truth values `Ω♯⁺ ℓ₀`{.Agda} this is the level of the operands, while the disjunction of two small truth values lies one level up, in `Ω♯⁺ ℓ₀`{.Agda}.
<!--zh-->
**构造** (`_∨̃_`{.Agda}) 析取是两个底层类型之和的层化存在量化。它位于等级 `ℓ-max ℓ (ℓ-suc ℓ₀)`{.Agda}。对真值 `Ω♯⁺ ℓ₀`{.Agda} 而言，这就是运算对象所在的等级；两个小真值的析取则位于高一级的 `Ω♯⁺ ℓ₀`{.Agda} 中。
<!--ja-->
**構成** (`_∨̃_`{.Agda}) 選言は、二つの基礎型の直和の層化存在量化である。これはレベル `ℓ-max ℓ (ℓ-suc ℓ₀)`{.Agda} にある。真理値 `Ω♯⁺ ℓ₀`{.Agda} では、これは被演算子のレベルにほかならない。二つの小さな真理値の選言は、一つ上の `Ω♯⁺ ℓ₀`{.Agda} にある。
<!--/-->

```agda
  _∨̃_ : hProp♯ ℓ₀ ℓ → hProp♯ ℓ₀ ℓ → hProp♯ ℓ₀ (ℓ-max ℓ (ℓ-suc ℓ₀))
  A ∨̃ B = ∥ ⟨ A ⟩♯ ⊎ ⟨ B ⟩♯ ∥♯ₚ[ ℓ₀ ] , null∥∥♯ _
```

<!--en-->
**Construction** (`¬_`{.Agda}) Negation is implication into falsity.
<!--zh-->
**构造** (`¬_`{.Agda}) 否定是到假的蕴涵。
<!--ja-->
**構成** (`¬_`{.Agda}) 否定は偽への含意である。
<!--/-->

```agda
  ¬_ : hProp♯ ℓ₀ ℓ → hProp♯ ℓ₀ ℓ
  ¬ A = A ⇒ ⊥
```

<!--en-->
**Construction** (`∀[]-syntax`{.Agda} `∃̃[]-syntax`{.Agda}) Quantification ranges over types at the level `ℓ`{.Agda} of the propositions; for `Ω♯⁺ ℓ₀`{.Agda} this is the level `ℓ-suc ℓ₀`{.Agda}, where `hProp ℓ₀`{.Agda} itself lies.

- `∀[]-syntax`{.Agda} is universal quantification, the dependent function type, null by `nullΠ`{.Agda}.
- `∃̃[]-syntax`{.Agda} is the sheaf existential of the dependent pair type. Like disjunction, it lies at level `ℓ-max ℓ (ℓ-suc ℓ₀)`{.Agda}.
<!--zh-->
**构造** (`∀[]-syntax`{.Agda} `∃̃[]-syntax`{.Agda}) 量化的范围是命题所在等级 `ℓ`{.Agda} 上的类型；对 `Ω♯⁺ ℓ₀`{.Agda} 而言，这就是 `hProp ℓ₀`{.Agda} 本身所在的等级 `ℓ-suc ℓ₀`{.Agda}。

- `∀[]-syntax`{.Agda} 是全称量化，即依值函数类型，由 `nullΠ`{.Agda} 知其为零化命题。
- `∃̃[]-syntax`{.Agda} 是依值对类型的层化存在量化。与析取一样，它位于等级 `ℓ-max ℓ (ℓ-suc ℓ₀)`{.Agda}。
<!--ja-->
**構成** (`∀[]-syntax`{.Agda} `∃̃[]-syntax`{.Agda}) 量化は、命題のレベル `ℓ`{.Agda} の型を範囲とする。`Ω♯⁺ ℓ₀`{.Agda} では、これは `hProp ℓ₀`{.Agda} 自身が属するレベル `ℓ-suc ℓ₀`{.Agda} である。

- `∀[]-syntax`{.Agda} は全称量化、すなわち依存関数型であり、`nullΠ`{.Agda} によって零化命題である。
- `∃̃[]-syntax`{.Agda} は依存対型の層化存在量化である。選言と同じく、レベル `ℓ-max ℓ (ℓ-suc ℓ₀)`{.Agda} にある。
<!--/-->

```agda
  ∀[]-syntax : {X : Type ℓ} → (X → hProp♯ ℓ₀ ℓ) → hProp♯ ℓ₀ ℓ
  ∀[]-syntax {X} F = (((x : X) → ⟨ F x ⟩♯) , isPropΠ λ x → ⟨ F x .fst ⟩isProp)
                   , nullΠ ℓ₀ (λ x → F x .fst) (λ x → F x .snd)
  ∃̃[]-syntax : {X : Type ℓ} → (X → hProp♯ ℓ₀ ℓ) → hProp♯ ℓ₀ (ℓ-max ℓ (ℓ-suc ℓ₀))
  ∃̃[]-syntax {X} F = ∥ Σ[ x ∶ X ] ⟨ F x ⟩♯ ∥♯ₚ[ ℓ₀ ] , null∥∥♯ _
```

<!--en-->
Each form of quantification has two notations: `∀[ x ] P`{.Agda} leaves the type of `x`{.Agda} to inference, and `∀[ x ∶ X ] P`{.Agda} states it. A syntax declaration attaches one notation to one name, so the second notation needs the same function under a second name.
<!--zh-->
每种量化有两种记法：`∀[ x ] P`{.Agda} 让 Agda 推断 `x`{.Agda} 的类型，`∀[ x ∶ X ] P`{.Agda} 则写明这个类型。一条 syntax 声明只能把一种记法附加到一个名字上，所以第二种记法需要换一个名字的同一个函数。
<!--ja-->
各量化には二つの記法がある。`∀[ x ] P`{.Agda} は `x`{.Agda} の型を推論に任せ、`∀[ x ∶ X ] P`{.Agda} はそれを明示する。一つの syntax 宣言は一つの名前に一つの記法しか付けられないので、型を明示する記法には、同じ関数に別の名前を付けたものが必要である。
<!--/-->

```agda
  ∀[∶]-syntax : {X : Type ℓ} → (X → hProp♯ ℓ₀ ℓ) → hProp♯ ℓ₀ ℓ
  ∀[∶]-syntax = ∀[]-syntax
  ∃̃[∶]-syntax : {X : Type ℓ} → (X → hProp♯ ℓ₀ ℓ) → hProp♯ ℓ₀ (ℓ-max ℓ (ℓ-suc ℓ₀))
  ∃̃[∶]-syntax = ∃̃[]-syntax
```

<!--en-->
The syntax declarations attach notations such as `∀[ x ] P`{.Agda} to the four functions, as the Prelude does for `Σ[∶]-syntax`{.Agda}.
<!--zh-->
syntax 声明把 `∀[ x ] P`{.Agda} 这样的记法附加到这四个函数上，与基础词汇对 `Σ[∶]-syntax`{.Agda} 的处理相同。
<!--ja-->
syntax 宣言は、基礎語彙が `Σ[∶]-syntax`{.Agda} に対して行うのと同じように、`∀[ x ] P`{.Agda} のような記法をこの四つの関数に付ける。
<!--/-->

```agda
  syntax ∀[]-syntax (λ x → P) = ∀[ x ] P
  syntax ∀[∶]-syntax {X = X} (λ x → P) = ∀[ x ∶ X ] P
  syntax ∃̃[]-syntax (λ x → P) = ∃̃[ x ] P
  syntax ∃̃[∶]-syntax {X = X} (λ x → P) = ∃̃[ x ∶ X ] P
```

</div>
</details>

<!--en-->
## Recap

We took the irrefutable propositions of a level as tests (`isIrrefutable`{.Agda}). The propositions that pass every test are the null propositions (`isNull`{.Agda}, `hProp♯`{.Agda}). Every stable proposition is null (`stable→null`{.Agda}). Null propositions are closed under the type formers whose evidence is a function or a pair, namely dependent functions, products, functions, the unit and empty types and refutations (`nullΠ`{.Agda}, `null×`{.Agda}, `null→`{.Agda}, `null⊤`{.Agda}, `null⊥`{.Agda}, `null¬`{.Agda}), and they glue along tests (`glueHProp♯`{.Agda}, `sepHProp♯`{.Agda}). The types in which every family indexed by a test glues to exactly one element are the sheaves (`isSheaf`{.Agda}, `glueSheaf`{.Agda}, `sepSheaf`{.Agda}, `isSheafFrom`{.Agda}). The null propositions form a sheaf (`isSheafHProp♯`{.Agda}), sheaves are closed under dependent functions (`isSheafΠ`{.Agda}), for propositions the two notions agree (`null→isSheaf`{.Agda}, `isSheaf→null`{.Agda}), and restricting a sheaf by a null predicate gives a sheaf (`isSheafΣnull`{.Agda}). The sheaf existential (`∥_∥♯[_]`{.Agda}, `rec♯`{.Agda}) reflects sums and Σ types, which record a choice, into the null propositions. With no assumption, a case distinction on any proposition produces data in a sheaf (`caseSheaf`{.Agda}), the universe of sheaves is a sheaf (`isSheaf𝔅`{.Agda}), and a unique element of a sheaf is extracted from its sheaf existential (`extract`{.Agda}). The truth values one level up and the small truth values (`Ω♯⁺`{.Agda}, `Ω♯`{.Agda}) carry the connectives of `Connectives`{.Agda}: type formers that keep nullness, and the sheaf existential of a sum or a Σ type. Thus the null propositions are those that can use an irrefutable hypothesis as if it were proved. The sheaf existential supplies a disjunction and an existential quantification among them, and gluing in a sheaf turns a case distinction on an undecided proposition into data. Classical reasoning takes place among the null propositions and the sheaves.

The figure collects the chapter. At the top is a test `P`{.Agda}, a proposition at level `ℓ₀`{.Agda} with `isIrrefutable ⟨ P ⟩`{.Agda}; dashed lines join it to the two notions it judges. The left column holds the propositions that pass every test, the right column the types that glue along every test, and the sign between the first two boxes marks their agreement for propositions. The rows give what the chapter defines, constructs and eliminates. In the figure, the middle box on the left lists the type formers that keep nullness, the sheaf existential $\|X\|_\sharp[\ell_0]$ and the connectives built from them, and $\mathfrak{B}\,\ell_0\,\ell$ is the universe of sheaves.
<!--zh-->
## 小结

我们把一个等级上的不可反驳命题当作检验 (`isIrrefutable`{.Agda})。经得起每个检验的命题是零化命题 (`isNull`{.Agda}、`hProp♯`{.Agda})。每个稳定命题都是零化命题 (`stable→null`{.Agda})。零化命题对以函数或序对为证据的类型构造封闭，即依值函数、积、函数、单元类型、空类型与反驳 (`nullΠ`{.Agda}、`null×`{.Agda}、`null→`{.Agda}、`null⊤`{.Agda}、`null⊥`{.Agda}、`null¬`{.Agda})，并且可以沿检验粘合 (`glueHProp♯`{.Agda}、`sepHProp♯`{.Agda})。以检验为索引的每个族都恰好粘合成一个元素的类型是[层]{.term-ref #sheaf} (`isSheaf`{.Agda}、`glueSheaf`{.Agda}、`sepSheaf`{.Agda}、`isSheafFrom`{.Agda})。零化命题本身构成[层]{.term-ref #sheaf} (`isSheafHProp♯`{.Agda})，[层]{.term-ref #sheaf}对依值函数封闭 (`isSheafΠ`{.Agda})，对命题而言两个概念一致 (`null→isSheaf`{.Agda}、`isSheaf→null`{.Agda})，把[层]{.term-ref #sheaf}限制到零化谓词上仍得到[层]{.term-ref #sheaf} (`isSheafΣnull`{.Agda})。层化存在量化 (`∥_∥♯[_]`{.Agda}、`rec♯`{.Agda}) 把记录了选择的和类型与 Σ 类型反射到零化命题之中。无需任何假设，对任意命题分情形都能在[层]{.term-ref #sheaf}中产生数据 (`caseSheaf`{.Agda})，层宇宙是[层]{.term-ref #sheaf} (`isSheaf𝔅`{.Agda})，[层]{.term-ref #sheaf}中的唯一元素可以从它的层化存在量化中取出 (`extract`{.Agda})。高一级的真值与小真值 (`Ω♯⁺`{.Agda}、`Ω♯`{.Agda}) 都带有 `Connectives`{.Agda} 中的联结词：保持零化性的类型构造，以及和类型或 Σ 类型的层化存在量化。因此，零化命题正是能把不可反驳的假设当作已证明的命题来使用的命题，层化存在量化在它们之中给出析取与存在量化，而[层]{.term-ref #sheaf}中的粘合把对未被判定的命题的分情形变成数据：经典推理在零化命题与[层]{.term-ref #sheaf}之中进行。

下图汇总本章。顶部是一个检验 `P`{.Agda}，即等级 `ℓ₀`{.Agda} 上满足 `isIrrefutable ⟨ P ⟩`{.Agda} 的命题；虚线把它与它所检验的两个概念相连。左列是经得起每个检验的命题，右列是沿每个检验粘合的类型，前两个框之间的记号表示两者在命题上一致。各行依次是本章定义、构造与消去的东西。图中的左列中间一框列出保持零化性的类型构造、层化存在量化 $\|X\|_\sharp[\ell_0]$ 以及由它们构成的联结词，$\mathfrak{B}\,\ell_0\,\ell$ 是层宇宙。
<!--ja-->
## まとめ

あるレベルの反論不能な命題を検査とみなした (`isIrrefutable`{.Agda})。すべての検査に通る命題が零化命題である (`isNull`{.Agda}、`hProp♯`{.Agda})。安定な命題はすべて零化命題である (`stable→null`{.Agda})。零化命題は、証拠が関数または対である型の構成、すなわち依存関数、積、関数、単元型、空型、反駁について閉じ (`nullΠ`{.Agda}、`null×`{.Agda}、`null→`{.Agda}、`null⊤`{.Agda}、`null⊥`{.Agda}、`null¬`{.Agda})、検査に沿って貼り合わせられる (`glueHProp♯`{.Agda}、`sepHProp♯`{.Agda})。検査で添字付けられたどの族もちょうど一つの元に貼り合わさる型が層である (`isSheaf`{.Agda}、`glueSheaf`{.Agda}、`sepSheaf`{.Agda}、`isSheafFrom`{.Agda})。零化命題そのものが層をなし (`isSheafHProp♯`{.Agda})、層は依存関数について閉じ (`isSheafΠ`{.Agda})、命題については二つの概念は一致し (`null→isSheaf`{.Agda}、`isSheaf→null`{.Agda})、層を零化命題の述語で制限したものは層である (`isSheafΣnull`{.Agda})。層化存在量化 (`∥_∥♯[_]`{.Agda}、`rec♯`{.Agda}) は選択を記録する直和型と Σ 型を零化命題の中へ反射する。仮定なしに、任意の命題についての場合分けは層の中にデータを作り (`caseSheaf`{.Agda})、層の宇宙は層であり (`isSheaf𝔅`{.Agda})、層の一意な元はその層化存在量化から取り出せる (`extract`{.Agda})。一つ上の真理値と小さな真理値 (`Ω♯⁺`{.Agda}、`Ω♯`{.Agda}) は `Connectives`{.Agda} の結合子をもつ。それらは零化性を保つ型の構成と、直和型や Σ 型の層化存在量化である。したがって、零化命題とは反論不能な仮定を証明済みの命題として使える命題であり、層化存在量化はその中で選言と存在量化を与え、層の中での貼り合わせは判定されていない命題についての場合分けをデータに変える。古典的推論は零化命題と層の中で行われる。

次の図は本章をまとめたものである。上端は検査 `P`{.Agda}、すなわち `isIrrefutable ⟨ P ⟩`{.Agda} を満たすレベル `ℓ₀`{.Agda} の命題であり、破線がそれを、それが検査する二つの概念と結ぶ。左の列はすべての検査に通る命題、右の列はすべての検査に沿って貼り合わさる型であり、最初の二つの枠の間の記号は、命題については両者が一致することを表す。各行は、本章が定義し、構成し、除去するものである。図中の左側中段の枠は、零化性を保つ型の構成、層化存在量化 $\|X\|_\sharp[\ell_0]$、それらから作られる結合子を挙げる。$\mathfrak{B}\,\ell_0\,\ell$ は層の宇宙である。
<!--/-->

<figure class="book-diagram" id="fig-dns-summary" aria-describedby="fig-dns-summary-caption">
<div class="diagram-framed">
<div class="hlevel-link-right">
<div class="path-stage" style="aspect-ratio:760 / 520">
<svg viewBox="0 0 760 520" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="257" y="16" width="330" height="58"/>
<path class="diagram-guide" d="M342 75 L255 110"/>
<path class="diagram-guide" d="M502 75 L590 110"/>
<rect class="diagram-space-shape" x="130" y="158" width="250" height="74"/>
<rect class="diagram-space-shape" x="465" y="158" width="250" height="74"/>
<rect class="diagram-space-shape" x="130" y="253" width="250" height="94"/>
<rect class="diagram-space-shape" x="465" y="253" width="250" height="94"/>
<rect class="diagram-space-shape" x="130" y="368" width="250" height="74"/>
<rect class="diagram-space-shape" x="465" y="368" width="250" height="74"/>
<path class="diagram-guide" d="M20 470 L740 470"/>
</svg>
<!--en-->
<span class="factorization-label" style="left:55.5263%;top:6.1538%">a test: an irrefutable proposition</span>
<!--zh-->
<span class="factorization-label" style="left:55.5263%;top:6.1538%">检验：不可反驳命题</span>
<!--ja-->
<span class="factorization-label" style="left:55.5263%;top:6.1538%">検査：反論不能な命題</span>
<!--/-->
<span class="factorization-label" style="left:55.5263%;top:10.5769%">$P : \operatorname{hProp}\,\ell_0,\quad \operatorname{isIrrefutable}\,\langle P\rangle$</span>
<!--en-->
<span class="factorization-label" style="left:33.5526%;top:24.0385%">propositions that pass every test</span>
<!--zh-->
<span class="factorization-label" style="left:33.5526%;top:24.0385%">经得起每个检验的命题</span>
<!--ja-->
<span class="factorization-label" style="left:33.5526%;top:24.0385%">すべての検査に通る命題</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:77.6316%;top:24.0385%">types that glue along every test</span>
<!--zh-->
<span class="factorization-label" style="left:77.6316%;top:24.0385%">沿每个检验唯一粘合的类型</span>
<!--ja-->
<span class="factorization-label" style="left:77.6316%;top:24.0385%">すべての検査に沿って一意に貼り合わさる型</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:8.1579%;top:37.5%">definition</span>
<!--zh-->
<span class="factorization-label" style="left:8.1579%;top:37.5%">定义</span>
<!--ja-->
<span class="factorization-label" style="left:8.1579%;top:37.5%">定義</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:8.1579%;top:57.6923%">construction</span>
<!--zh-->
<span class="factorization-label" style="left:8.1579%;top:57.6923%">构造</span>
<!--ja-->
<span class="factorization-label" style="left:8.1579%;top:57.6923%">構成</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:8.1579%;top:77.8846%">elimination</span>
<!--zh-->
<span class="factorization-label" style="left:8.1579%;top:77.8846%">消去</span>
<!--ja-->
<span class="factorization-label" style="left:8.1579%;top:77.8846%">除去</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:33.5526%;top:33.0769%">null proposition</span>
<!--zh-->
<span class="factorization-label" style="left:33.5526%;top:33.0769%">零化命题</span>
<!--ja-->
<span class="factorization-label" style="left:33.5526%;top:33.0769%">零化命題</span>
<!--/-->
<span class="factorization-label" style="left:33.5526%;top:37.5%">$\operatorname{isNull}\,\ell_0\,Q,\quad\Omega_\sharp\,\ell$</span>
<span class="factorization-label" style="left:33.5526%;top:41.9231%">$\scriptstyle \operatorname{stable{\to}null}$</span>
<!--en-->
<span class="factorization-label" style="left:77.6316%;top:33.0769%">sheaf</span>
<!--zh-->
<span class="factorization-label" style="left:77.6316%;top:33.0769%">层</span>
<!--ja-->
<span class="factorization-label" style="left:77.6316%;top:33.0769%">層</span>
<!--/-->
<span class="factorization-label" style="left:77.6316%;top:37.5%">$\operatorname{isSheaf}\,\ell_0\,Y$</span>
<span class="factorization-label" style="left:77.6316%;top:41.9231%">$\scriptstyle \operatorname{glueSheaf},\ \operatorname{sepSheaf},\ \operatorname{isSheafFrom}$</span>
<span class="factorization-label" style="left:55.5921%;top:37.5%">$\Leftrightarrow$</span>
<!--en-->
<span class="factorization-label" style="left:33.5526%;top:51.3462%">logic of null propositions</span>
<!--zh-->
<span class="factorization-label" style="left:33.5526%;top:51.3462%">零化命题的逻辑</span>
<!--ja-->
<span class="factorization-label" style="left:33.5526%;top:51.3462%">零化命題の論理</span>
<!--/-->
<span class="factorization-label" style="left:33.5526%;top:55.1923%">$\scriptstyle \Pi\ \ \times\ \ \to\ \ \top^{*}\ \ \bot^{*}\ \ {-}{\to}\bot_0$</span>
<span class="factorization-label" style="left:33.5526%;top:59.6154%">$\|X\|_\sharp[\ell_0]$</span>
<!--en-->
<span class="factorization-label" style="left:33.5526%;top:64.0385%"><small>⊤ ⊥ ∧ ∨̃ ⇒ ¬ ∀ ∃̃</small></span>
<!--zh-->
<span class="factorization-label" style="left:33.5526%;top:64.0385%"><small>⊤ ⊥ ∧ ∨̃ ⇒ ¬ ∀ ∃̃</small></span>
<!--ja-->
<span class="factorization-label" style="left:33.5526%;top:64.0385%"><small>⊤ ⊥ ∧ ∨̃ ⇒ ¬ ∀ ∃̃</small></span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:77.6316%;top:51.3462%">closure and the universe</span>
<!--zh-->
<span class="factorization-label" style="left:77.6316%;top:51.3462%">封闭性与层宇宙</span>
<!--ja-->
<span class="factorization-label" style="left:77.6316%;top:51.3462%">閉性と層の宇宙</span>
<!--/-->
<span class="factorization-label" style="left:77.6316%;top:55.1923%">$\scriptstyle \mathrm{isSheaf}\Pi,\ \ \mathrm{isSheaf}\Sigma\mathrm{null},\ \ \operatorname{isSheafHProp}_\sharp$</span>
<span class="factorization-label" style="left:77.6316%;top:59.6154%">$\mathfrak{B}\,\ell_0\,\ell$</span>
<span class="factorization-label" style="left:77.6316%;top:64.0385%">$\scriptstyle \mathrm{isSheaf}\mathfrak{B}$</span>
<!--en-->
<span class="factorization-label" style="left:33.5526%;top:73.4615%">into a null target</span>
<!--zh-->
<span class="factorization-label" style="left:33.5526%;top:73.4615%">消去到零化目标</span>
<!--ja-->
<span class="factorization-label" style="left:33.5526%;top:73.4615%">零化命題への除去</span>
<!--/-->
<span class="factorization-label" style="left:33.5526%;top:77.8846%">$\operatorname{rec}_\sharp$</span>
<span class="factorization-label" style="left:33.5526%;top:82.3077%">$\scriptstyle \operatorname{bind}_\sharp,\ \operatorname{map}_\sharp,\ \operatorname{absurd}_\sharp$</span>
<!--en-->
<span class="factorization-label" style="left:77.6316%;top:73.4615%">cases and description</span>
<!--zh-->
<span class="factorization-label" style="left:77.6316%;top:73.4615%">分情形与限定摹状词</span>
<!--ja-->
<span class="factorization-label" style="left:77.6316%;top:73.4615%">場合分けと確定記述</span>
<!--/-->
<span class="factorization-label" style="left:77.6316%;top:77.8846%">$\operatorname{caseSheaf}\quad\operatorname{extract}$</span>
<span class="factorization-label" style="left:77.6316%;top:82.3077%">$\scriptstyle \operatorname{caseSheaf-yes},\ \operatorname{caseSheaf-no}$</span>
<!--en-->
<span class="factorization-label" style="left:55.5263%;top:95.1923%">no assumption anywhere</span>
<!--zh-->
<span class="factorization-label" style="left:55.5263%;top:95.1923%">处处不用任何假设</span>
<!--ja-->
<span class="factorization-label" style="left:55.5263%;top:95.1923%">どこにも仮定を使わない</span>
<!--/-->
</div>
</div>
<div class="hlevel-link-down">
<div class="path-stage diagram-compact-stage" style="aspect-ratio:340 / 562">
<svg viewBox="0 0 340 562" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="20" y="8" width="300" height="56"/>
<path class="diagram-guide" d="M120 64 L87 88"/>
<path class="diagram-guide" d="M220 64 L253 88"/>
<rect class="diagram-space-shape" x="11" y="148" width="152" height="86"/>
<rect class="diagram-space-shape" x="177" y="148" width="152" height="86"/>
<rect class="diagram-space-shape" x="11" y="274" width="152" height="110"/>
<rect class="diagram-space-shape" x="177" y="274" width="152" height="110"/>
<rect class="diagram-space-shape" x="11" y="424" width="152" height="86"/>
<rect class="diagram-space-shape" x="177" y="424" width="152" height="86"/>
<path class="diagram-guide" d="M10 526 L330 526"/>
</svg>
<!--en-->
<span class="factorization-label" style="left:50%;top:4.5374%">a test: an irrefutable proposition</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:4.5374%">检验：不可反驳命题</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:4.5374%">検査：反論不能な命題</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:7.8292%">$P : \operatorname{hProp}\,\ell_0,\quad \operatorname{isIrrefutable}\,\langle P\rangle$</span>
<!--en-->
<span class="factorization-label" style="left:25.5882%;top:18.1495%">propositions</span>
<!--zh-->
<span class="factorization-label" style="left:25.5882%;top:18.1495%">命题</span>
<!--ja-->
<span class="factorization-label" style="left:25.5882%;top:18.1495%">命題</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:74.4118%;top:18.1495%">types</span>
<!--zh-->
<span class="factorization-label" style="left:74.4118%;top:18.1495%">类型</span>
<!--ja-->
<span class="factorization-label" style="left:74.4118%;top:18.1495%">型</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:50%;top:23.1317%">definition</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:23.1317%">定义</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:23.1317%">定義</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:25.5882%;top:30.694%">null proposition</span>
<!--zh-->
<span class="factorization-label" style="left:25.5882%;top:30.694%">零化命题</span>
<!--ja-->
<span class="factorization-label" style="left:25.5882%;top:30.694%">零化命題</span>
<!--/-->
<span class="factorization-label" style="left:25.5882%;top:33.9858%">$\operatorname{isNull}\,\ell_0\,Q$</span>
<span class="factorization-label" style="left:25.5882%;top:37.2776%">$\scriptstyle \Omega_\sharp\,\ell,\ \operatorname{stable{\to}null}$</span>
<!--en-->
<span class="factorization-label" style="left:74.4118%;top:29.2705%">sheaf</span>
<!--zh-->
<span class="factorization-label" style="left:74.4118%;top:29.2705%">层</span>
<!--ja-->
<span class="factorization-label" style="left:74.4118%;top:29.2705%">層</span>
<!--/-->
<span class="factorization-label" style="left:74.4118%;top:32.5623%">$\operatorname{isSheaf}\,\ell_0\,Y$</span>
<span class="factorization-label" style="left:74.4118%;top:35.8541%">$\scriptstyle \operatorname{glueSheaf},\ \operatorname{sepSheaf}$</span>
<span class="factorization-label" style="left:74.4118%;top:38.7011%">$\scriptstyle \operatorname{isSheafFrom}$</span>
<span class="factorization-label" style="left:50%;top:33.9858%">$\scriptstyle\Leftrightarrow$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:45.5516%">construction</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:45.5516%">构造</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:45.5516%">構成</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:25.5882%;top:53.8256%">logic</span>
<!--zh-->
<span class="factorization-label" style="left:25.5882%;top:53.8256%">逻辑</span>
<!--ja-->
<span class="factorization-label" style="left:25.5882%;top:53.8256%">論理</span>
<!--/-->
<span class="factorization-label" style="left:25.5882%;top:56.6726%">$\scriptstyle \Pi\ \times\ \to\ \top^{*}\ \bot^{*}\ {-}{\to}\bot_0$</span>
<span class="factorization-label" style="left:25.5882%;top:59.9644%">$\|X\|_\sharp[\ell_0]$</span>
<!--en-->
<span class="factorization-label" style="left:25.5882%;top:63.2562%"><small>∧ ∨̃ ⇒ ¬ ∀ ∃̃</small></span>
<!--zh-->
<span class="factorization-label" style="left:25.5882%;top:63.2562%"><small>∧ ∨̃ ⇒ ¬ ∀ ∃̃</small></span>
<!--ja-->
<span class="factorization-label" style="left:25.5882%;top:63.2562%"><small>∧ ∨̃ ⇒ ¬ ∀ ∃̃</small></span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:74.4118%;top:52.4021%">closure, universe</span>
<!--zh-->
<span class="factorization-label" style="left:74.4118%;top:52.4021%">封闭性、层宇宙</span>
<!--ja-->
<span class="factorization-label" style="left:74.4118%;top:52.4021%">閉性、層の宇宙</span>
<!--/-->
<span class="factorization-label" style="left:74.4118%;top:55.2491%">$\scriptstyle \mathrm{isSheaf}\Pi,\ \mathrm{isSheaf}\Sigma\mathrm{null}$</span>
<span class="factorization-label" style="left:74.4118%;top:58.0961%">$\scriptstyle \operatorname{isSheafHProp}_\sharp$</span>
<span class="factorization-label" style="left:74.4118%;top:61.3879%">$\mathfrak{B}\,\ell_0\,\ell$</span>
<span class="factorization-label" style="left:74.4118%;top:64.6797%">$\scriptstyle \mathrm{isSheaf}\mathfrak{B}$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:72.242%">elimination</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:72.242%">消去</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:72.242%">除去</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:25.5882%;top:79.8043%">null target</span>
<!--zh-->
<span class="factorization-label" style="left:25.5882%;top:79.8043%">零化目标</span>
<!--ja-->
<span class="factorization-label" style="left:25.5882%;top:79.8043%">零化命題の目標</span>
<!--/-->
<span class="factorization-label" style="left:25.5882%;top:83.0961%">$\operatorname{rec}_\sharp$</span>
<span class="factorization-label" style="left:25.5882%;top:86.3879%">$\scriptstyle \operatorname{bind}_\sharp,\ \operatorname{map}_\sharp,\ \operatorname{absurd}_\sharp$</span>
<!--en-->
<span class="factorization-label" style="left:74.4118%;top:79.3594%">cases, description</span>
<!--zh-->
<span class="factorization-label" style="left:74.4118%;top:79.3594%">分情形、摹状词</span>
<!--ja-->
<span class="factorization-label" style="left:74.4118%;top:79.3594%">場合分け、記述</span>
<!--/-->
<span class="factorization-label" style="left:74.4118%;top:82.6512%">$\operatorname{caseSheaf}$</span>
<span class="factorization-label" style="left:74.4118%;top:86.3879%">$\operatorname{extract}$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:96.7972%">no assumption anywhere</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:96.7972%">处处不用任何假设</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:96.7972%">どこにも仮定を使わない</span>
<!--/-->
</div>
</div>
</div>
<figcaption id="fig-dns-summary-caption">
<!--en-->
Null propositions pass every test and sheaves glue along every test; the constructions and eliminations of the chapter use no assumption
<!--zh-->
零化命题经得起每个检验，层沿每个检验粘合；本章的构造与消去都不用任何假设
<!--ja-->
零化命題はすべての検査に通り、層はすべての検査に沿って貼り合わさる。本章の構成と除去はどれも仮定を使わない
<!--/-->
</figcaption>
</figure>

<!--en-->
The next chapter tests propositions at their own level. There the reflection of a sum or a Σ type can be taken as double negation, and the logic of null propositions turns out to be classical with no assumption.
<!--zh-->
下一章在命题自身的等级上检验它们。那时和类型与 Σ 类型的反射可以取为双重否定，而零化命题的逻辑无需任何假设就是经典的。
<!--ja-->
次章では、命題をそれ自身のレベルで検査する。そこでは直和型と Σ 型の反射を二重否定としてとることができ、零化命題の論理は仮定なしに古典的になる。
<!--/-->
