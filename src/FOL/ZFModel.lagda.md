```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Models of ZF and ZFC
<!--zh-->
# ZF 与 ZFC 的模型
<!--ja-->
# ZF と ZFC のモデル
<!--/-->

```agda
open import Base.Prelude using ( Type; ℓ-suc )
open import FOL.Hyperdoctrine using ( TruthValues )
open import FOL.ZFStructure using ( ZFStructure; Extracts; module TruthView )
```

<!--en-->
The chapter fixes a [structure]{.term-ref #structure} `𝒮`{.Agda} whose carrier lies in `Type (ℓ-suc ℓ)`{.Agda} and whose equality and membership take values in a set `Ω`{.Agda} of truth values. A second parameter `𝒯`{.Agda} says how these truth values are read: for every type `X : Type (ℓ-suc ℓ)`{.Agda}, it gives a [truth-value object]{.term-ref #truth-value-object} `𝒯 X`{.Agda} over `X`{.Agda} with values in `Ω`{.Agda}. The axioms quantify over the carrier and use the object over it; the axiom of infinity also quantifies over the natural numbers and uses the object over them. The book has two such families. [stableTruth](FOL.ZFStructure.html#stableTruth){.Agda} gives the [stable reading]{.term-ref #stable-reading}, in which the book states set theory, and [sheafTruth](FOL.ZFStructure.html#sheafTruth){.Agda} gives the strong form of the same propositions that constructions provide. Each axiom below is stated once, for any such family.
<!--zh-->
本章固定一个[结构]{.term-ref #structure} `𝒮`{.Agda}，其载体在 `Type (ℓ-suc ℓ)`{.Agda} 中，相等与成员关系取值于真值集合 `Ω`{.Agda}。第二个参数 `𝒯`{.Agda} 规定怎样读这些真值：给定任意类型 `X : Type (ℓ-suc ℓ)`{.Agda}，它给出 `X`{.Agda} 上取值于 `Ω`{.Agda} 的[真值对象]{.term-ref #truth-value-object} `𝒯 X`{.Agda}。公理量化载体，用的是载体上的对象；无穷公理还量化自然数，用的是自然数上的对象。本书有两个这样的族：[stableTruth](FOL.ZFStructure.html#stableTruth){.Agda} 给出[稳定读法]{.term-ref #stable-reading}，本书用它陈述集合论；[sheafTruth](FOL.ZFStructure.html#sheafTruth){.Agda} 给出构造所提供的、同一些命题的强形式。下面每条公理都只陈述一次，对任何这样的族都适用。
<!--ja-->
本章は、台が `Type (ℓ-suc ℓ)`{.Agda} にあり、等号と所属が真理値の集合 `Ω`{.Agda} に値をとる[構造]{.term-ref #structure} `𝒮`{.Agda} を固定する。第二のパラメータ `𝒯`{.Agda} は、これらの真理値の読み方を定める。任意の型 `X : Type (ℓ-suc ℓ)`{.Agda} に対し、`X`{.Agda} の上で `Ω`{.Agda} に値をとる[真理値対象]{.term-ref #truth-value-object} `𝒯 X`{.Agda} を与えるのである。公理は台を量化するので台の上の対象を使い、無限公理は自然数も量化するので自然数の上の対象も使う。本書にはそのような族が二つある。[stableTruth](FOL.ZFStructure.html#stableTruth){.Agda} は本書が集合論を述べる[安定な読み方]{.term-ref #stable-reading}を与え、[sheafTruth](FOL.ZFStructure.html#sheafTruth){.Agda} は構成が与える、同じ命題の強い形を与える。以下の公理は、どの族に対しても一度だけ述べる。
<!--/-->

```agda
module FOL.ZFModel {ℓ} {Ω : Type (ℓ-suc (ℓ-suc ℓ))} (𝒮 : ZFStructure (ℓ-suc ℓ) Ω)
                   (𝒯 : (X : Type (ℓ-suc ℓ)) → TruthValues X Ω (ℓ-suc ℓ)) where
```

```agda
open import Base.Prelude
open import FOL.Syntax using ( Formula; var; con; _∈̇_ )
open import FOL.LevyHierarchy using ( Δ₀ )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.Semantics 𝒮 (𝒯 (ZFStructure.S 𝒮)) using ( module At )
```

<!--en-->

A structure assigns truth values to equality and membership, and satisfaction reads every formula in it. Nothing yet makes a structure behave like a universe of sets: its membership need not admit an empty set, pairs or unions. Which structures are [models]{.term-ref #model} of set theory? The axioms of ZF answer this question, and this chapter states them.

We first say when a set collects exactly the elements of a class, and show that such a set is unique under extensionality. We then read that set off as data, state each axiom as a named type, and collect the axioms of ZF, and then those of ZFC, into record types. Finally we group the axioms of ZF by the assumptions that their proofs may need.
<!--zh-->

结构为相等与成员关系指定真值，满足关系则在结构中解释每条公式。但到目前为止，还没有什么使结构像一个集合宇宙：它的成员关系未必容纳空集，也未必有配对或并集。什么样的结构才是集合论的[模型]{.term-ref #model}？ZF 公理回答这个问题，本章就来陈述它们。

我们先说明一个集合何时恰好收集一个类的元素，并证明在外延公理之下这样的集合唯一；再把这个集合作为数据读出，把每条公理陈述为一个具名类型，并把 ZF 的公理、随后把 ZFC 的公理汇集成记录类型；最后按证明各条公理时可能需要的假设，把 ZF 的公理分组。
<!--ja-->

構造は等号と所属に真理値を割り当て、充足関係はその中ですべての論理式を読む。しかし構造を集合の宇宙のようにふるまわせるものは、まだ何もない。その所属関係が空集合を許すとも、対や和集合をもつとも限らない。どのような構造が集合論の[モデル]{.term-ref #model}なのだろうか。ZF の公理がこの問いに答える。本章はそれを述べる。

まず、集合がいつクラスの元をちょうど集めるかを定め、外延性のもとでそのような集合が一意であることを示す。次にその集合をデータとして読み出し、各公理を名前つきの型として述べ、ZF の公理、続いて ZFC の公理をレコード型にまとめる。最後に、各公理の証明に必要となりうる仮定に従って、ZF の公理を分ける。
<!--/-->

<!--en-->
Throughout the chapter we use the carrier `S`{.Agda}, the relations `≈ˢ`{.Agda} and `∈ˢ`{.Agda}, and the Type-valued membership `x ∈ᵗ y`{.Agda} of `𝒮`{.Agda} directly. The truth-value object over the carrier is used under the name `T`{.Agda}, and the one over the natural numbers, lifted to the level of the carrier, under the name `N`{.Agda}. Formulas take their constants from the carrier itself, and the constant interpretation is the identity `id`{.Agda}: a constant in a formula denotes the set it names.
<!--zh-->
本章直接使用 `𝒮`{.Agda} 的载体 `S`{.Agda}、关系 `≈ˢ`{.Agda} 与 `∈ˢ`{.Agda}，以及 Type 值的成员关系 `x ∈ᵗ y`{.Agda}。载体上的真值对象以名字 `T`{.Agda} 使用；自然数上的真值对象先提升到载体的等级，再以名字 `N`{.Agda} 使用。公式的常元取自载体本身，常元解释是恒等函数 `id`{.Agda}：公式中的常元就指它所命名的集合。
<!--ja-->
本章では `𝒮`{.Agda} の台 `S`{.Agda}、関係 `≈ˢ`{.Agda} と `∈ˢ`{.Agda}、Type 値の所属 `x ∈ᵗ y`{.Agda} をそのまま使う。台の上の真理値対象は名前 `T`{.Agda} で使い、自然数の上の真理値対象は台のレベルへ持ち上げてから名前 `N`{.Agda} で使う。論理式の定数は台そのものからとり、定数解釈は恒等関数 `id`{.Agda} である。論理式の中の定数は、それが名指す集合を指す。
<!--/-->

```agda
open TruthView 𝒮 (𝒯 (ZFStructure.S 𝒮))
private module T = TruthValues (𝒯 (ZFStructure.S 𝒮))
private module N = TruthValues (𝒯 (Lift {ℓ-zero} {ℓ-suc ℓ} ℕ))

open At S id using ( _⊨_ )
```

<!--en-->
## Realizing a class as a set

Most axioms of ZF assert a set whose members are exactly the objects with some property: the empty set, the pair of two sets, the union of a set, and so on. Here a property of carrier elements is a predicate `Q : S → Ω`{.Agda} with values in the truth values of the structure; we call it a [class]{.term-ref #class} of the structure. When does a set `b`{.Agda} collect exactly the elements of `Q`{.Agda}? Its members must be those `x`{.Agda} at which `Q x`{.Agda} holds, so we compare the truth values `x ∈ˢ b`{.Agda} and `Q x`{.Agda} at every `x`{.Agda}.

**Construction** (`IsSetOf`{.Agda} `isPropIsSetOf`{.Agda} `SetOf`{.Agda})

- `IsSetOf`{.Agda} For a class `Q`{.Agda} and a set `b`{.Agda}, `IsSetOf Q b`{.Agda} says that `x ∈ˢ b`{.Agda} and `Q x`{.Agda} are equal elements of `Ω`{.Agda} for every `x : S`{.Agda}. We then say that `b`{.Agda} realizes `Q`{.Agda}, and call `b`{.Agda} a [realizer]{.term-intro #realizer} of `Q`{.Agda}. The type compares truth values by paths in `Ω`{.Agda}, so it lies at the level of `Ω`{.Agda}.
- `isPropIsSetOf`{.Agda} shows that realizing a class is a proposition. Since `Ω`{.Agda} is an h-set by `T.isSetΩ`{.Agda}, each path type `(x ∈ˢ b) ≡ Q x`{.Agda} is a proposition, and `isPropΠ`{.Agda} extends this to the dependent function type.
- `SetOf`{.Agda} The type `SetOf Q`{.Agda} collects the realizers of `Q`{.Agda}.
<!--zh-->
## 把类实现为集合

ZF 的大多数公理都断言某个集合存在，其元素恰好是具有某种性质的对象：空集、两个集合的配对、一个集合的并，等等。这里，载体元素的性质是一个取值于结构真值的谓词 `Q : S → Ω`{.Agda}，我们称之为结构上的[类]{.term-ref #class}。集合 `b`{.Agda} 何时恰好收集 `Q`{.Agda} 的元素？它的元素必须正是使 `Q x`{.Agda} 成立的那些 `x`{.Agda}，所以要在每个 `x`{.Agda} 处比较真值 `x ∈ˢ b`{.Agda} 与 `Q x`{.Agda}。

**构造** (`IsSetOf`{.Agda} `isPropIsSetOf`{.Agda} `SetOf`{.Agda})

- `IsSetOf`{.Agda} 给定类 `Q`{.Agda} 与集合 `b`{.Agda}，`IsSetOf Q b`{.Agda} 是说：对每个 `x : S`{.Agda}，`x ∈ˢ b`{.Agda} 与 `Q x`{.Agda} 是 `Ω`{.Agda} 中相等的元素。这时称 `b`{.Agda} 实现 `Q`{.Agda}，并称 `b`{.Agda} 为 `Q`{.Agda} 的[实现者]{.term-intro #realizer}。这个类型用 `Ω`{.Agda} 中的路径比较真值，所以它与 `Ω`{.Agda} 处于同一等级。
- `isPropIsSetOf`{.Agda} 说明「实现一个类」是命题。由 `T.isSetΩ`{.Agda}，`Ω`{.Agda} 是 h-集合，所以每个路径类型 `(x ∈ˢ b) ≡ Q x`{.Agda} 都是命题；`isPropΠ`{.Agda} 再把这一点推广到整个依值函数类型。
- `SetOf`{.Agda} 类型 `SetOf Q`{.Agda} 由 `Q`{.Agda} 的实现者组成。
<!--ja-->
## クラスを集合として実現する

ZF の公理の多くは、要素がちょうどある性質をもつ対象であるような集合の存在を主張する。空集合、二つの集合の対、集合の和集合などである。ここでは台の元の性質は、構造の真理値に値をとる述語 `Q : S → Ω`{.Agda} であり、これを構造の[クラス]{.term-ref #class}と呼ぶ。集合 `b`{.Agda} がちょうど `Q`{.Agda} の元を集めるのはいつだろうか。その要素は `Q x`{.Agda} が成り立つ `x`{.Agda} でなければならないので、各 `x`{.Agda} で真理値 `x ∈ˢ b`{.Agda} と `Q x`{.Agda} を比べる。

**構成** (`IsSetOf`{.Agda} `isPropIsSetOf`{.Agda} `SetOf`{.Agda})

- `IsSetOf`{.Agda} クラス `Q`{.Agda} と集合 `b`{.Agda} に対し、`IsSetOf Q b`{.Agda} は、すべての `x : S`{.Agda} について `x ∈ˢ b`{.Agda} と `Q x`{.Agda} が `Ω`{.Agda} の等しい元であることを述べる。このとき `b`{.Agda} は `Q`{.Agda} を実現するといい、`b`{.Agda} を `Q`{.Agda} の[実現者]{.term-intro #realizer}と呼ぶ。この型は真理値を `Ω`{.Agda} のパスで比べるので、`Ω`{.Agda} と同じレベルにある。
- `isPropIsSetOf`{.Agda} は、クラスを実現することが命題であることを示す。`T.isSetΩ`{.Agda} により `Ω`{.Agda} は h-集合なので、各パス型 `(x ∈ˢ b) ≡ Q x`{.Agda} は命題であり、`isPropΠ`{.Agda} がこれを依存関数型全体に広げる。
- `SetOf`{.Agda} 型 `SetOf Q`{.Agda} は `Q`{.Agda} の実現者を集める。
<!--/-->

```agda
IsSetOf : (S → Ω) → S → Type (ℓ-suc (ℓ-suc ℓ))
IsSetOf Q b = (x : S) → (x ∈ˢ b) ≡ Q x

isPropIsSetOf : (Q : S → Ω) (b : S) → isProp (IsSetOf Q b)
isPropIsSetOf Q b = isPropΠ (λ x → T.isSetΩ _ _)

SetOf : (S → Ω) → Type (ℓ-suc (ℓ-suc ℓ))
```

<!--en-->
A realizer is a dependent pair: a set together with a proof that it realizes `Q`{.Agda}. By `isPropIsSetOf`{.Agda}, two realizers with the same set are equal.
<!--zh-->
实现者是一个依值对：一个集合，连同它实现 `Q`{.Agda} 的证明。由 `isPropIsSetOf`{.Agda}，集合相同的两个实现者相等。
<!--ja-->
実現者は依存対、すなわち集合と、それが `Q`{.Agda} を実現することの証明との組である。`isPropIsSetOf`{.Agda} により、集合が同じ二つの実現者は等しい。
<!--/-->

```agda
SetOf Q = Σ[ b ∶ S ] IsSetOf Q b
```

<!--en-->
How many realizers can a class have? Two realizers of one class have the same members, so the answer depends on the first axiom of ZF, **extensionality**: sets with the same members are equal.

**Definition** (`Extensionality`{.Agda}) Extensionality says that sets `a`{.Agda} and `b`{.Agda} are equal, `a ≡ b`{.Agda}, as soon as `x ∈ˢ a`{.Agda} and `x ∈ˢ b`{.Agda} are equal truth values for every `x`{.Agda}. Its conclusion is a path of the carrier, not the structure's equality `a ≈ˢ b`{.Agda}: sets with the same members are the same element of the carrier.
<!--zh-->
一个类能有几个实现者？同一个类的两个实现者有相同的元素，所以答案取决于 ZF 的第一条公理，即**外延公理**：元素相同的集合相等。

**定义** (`Extensionality`{.Agda}) 外延公理是说：若对每个 `x`{.Agda}，`x ∈ˢ a`{.Agda} 与 `x ∈ˢ b`{.Agda} 都是相等的真值，则集合 `a`{.Agda} 与 `b`{.Agda} 相等，即 `a ≡ b`{.Agda}。它的结论是载体中的路径，而不是结构中的相等 `a ≈ˢ b`{.Agda}：元素相同的集合是载体中的同一个元素。
<!--ja-->
一つのクラスに実現者はいくつあるだろうか。同じクラスの二つの実現者は同じ要素をもつので、答えは ZF の最初の公理である**外延性公理**、すなわち同じ要素をもつ集合は等しいという公理に依存する。

**定義** (`Extensionality`{.Agda}) 外延性公理は、すべての `x`{.Agda} について `x ∈ˢ a`{.Agda} と `x ∈ˢ b`{.Agda} が等しい真理値であれば、集合 `a`{.Agda} と `b`{.Agda} が等しい、つまり `a ≡ b`{.Agda} であると述べる。結論は台のパスであって、構造の等号 `a ≈ˢ b`{.Agda} ではない。同じ要素をもつ集合は、台の同じ元である。
<!--/-->

```agda
Extensionality : Type (ℓ-suc (ℓ-suc ℓ))
Extensionality = {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b
```

<!--en-->
**Lemma** (`setOf-unique`{.Agda}) Assuming extensionality, a class that has a realizer has exactly one: given a realizer of `Q`{.Agda}, the type `SetOf Q`{.Agda} is contractible with that realizer as centre. Extensionality enters as a hypothesis, so the lemma applies to any structure that satisfies extensionality, whatever its other axioms.

**Proof** Let a realizer `(b , sp)`{.Agda} be given; it is the centre. It remains to give, for every realizer `(b' , sp')`{.Agda}, a path from `(b , sp)`{.Agda} to `(b' , sp')`{.Agda}. At each `x`{.Agda}, `sp x`{.Agda} and `sp' x`{.Agda} are paths from `x ∈ˢ b`{.Agda} and from `x ∈ˢ b'`{.Agda} to `Q x`{.Agda}. Composing the first with the inverse of the second gives a path from `x ∈ˢ b`{.Agda} to `x ∈ˢ b'`{.Agda}, and extensionality turns these paths into `b ≡ b'`{.Agda}. The second components are proofs of a proposition by `isPropIsSetOf`{.Agda}, so `Σ≡Prop`{.Agda} extends this path to the pairs. Thus every realizer equals the given one.
<!--zh-->
**引理** (`setOf-unique`{.Agda}) 在外延公理之下，有实现者的类恰有一个实现者：给定 `Q`{.Agda} 的一个实现者，类型 `SetOf Q`{.Agda} 以它为中心可缩。外延公理作为前提进入，所以只要结构满足外延公理，无论其他公理如何，这条引理都适用。

**证明** 给定实现者 `(b , sp)`{.Agda}，以它为中心。接下来要对每个实现者 `(b' , sp')`{.Agda} 给出从 `(b , sp)`{.Agda} 到 `(b' , sp')`{.Agda} 的路径。在每个 `x`{.Agda} 处，`sp x`{.Agda} 与 `sp' x`{.Agda} 分别是从 `x ∈ˢ b`{.Agda} 和从 `x ∈ˢ b'`{.Agda} 到 `Q x`{.Agda} 的路径。把第一条路径与第二条路径的逆复合，就得到从 `x ∈ˢ b`{.Agda} 到 `x ∈ˢ b'`{.Agda} 的路径；外延公理把这些路径变成 `b ≡ b'`{.Agda}。由 `isPropIsSetOf`{.Agda}，第二分量是同一个命题的证明，所以 `Σ≡Prop`{.Agda} 把这条路径扩展到两个依值对之间。因此每个实现者都等于给定的实现者。
<!--ja-->
**補題** (`setOf-unique`{.Agda}) 外延性のもとでは、実現者をもつクラスの実現者はちょうど一つである。`Q`{.Agda} の実現者が一つ与えられると、型 `SetOf Q`{.Agda} はそれを中心として可縮になる。外延性は仮定として入るので、この補題は、他の公理がどうであれ、外延性を満たすどの構造にも適用できる。

**証明** 実現者 `(b , sp)`{.Agda} が与えられたとし、これを中心とする。残るのは、各実現者 `(b' , sp')`{.Agda} に対し、`(b , sp)`{.Agda} から `(b' , sp')`{.Agda} へのパスを与えることである。各 `x`{.Agda} で、`sp x`{.Agda} と `sp' x`{.Agda} はそれぞれ `x ∈ˢ b`{.Agda} と `x ∈ˢ b'`{.Agda} から `Q x`{.Agda} へのパスである。第一のパスに第二のパスの逆を合成すると `x ∈ˢ b`{.Agda} から `x ∈ˢ b'`{.Agda} へのパスが得られ、外延性がこれらのパスを `b ≡ b'`{.Agda} に変える。`isPropIsSetOf`{.Agda} により第二成分は同じ命題の証明なので、`Σ≡Prop`{.Agda} がこのパスを対の間のパスに延ばす。したがって、どの実現者も与えられた実現者に等しい。
<!--/-->

```agda
setOf-unique : Extensionality → (Q : S → Ω) → SetOf Q → isContr (SetOf Q)
setOf-unique ext Q (b , sp) = (b , sp) , λ { (b' , sp') →
  Σ≡Prop (isPropIsSetOf Q) (ext (λ x → sp x ∙ sym (sp' x))) }
```

<!--en-->
## The description operator

Each existence axiom below states that a class has a realizer in the form `isContr (SetOf Q)`{.Agda}, which the book reads as unique existence: the centre is a realizer given as data, and every realizer equals it. By `setOf-unique`{.Agda}, in a structure with extensionality this asks for no more than one realizer. Why not state the existence of a realizer as a truth value, with the existential `T.∃[ f ]`{.Agda}? A truth value of existence does not in general supply a witness, and the set would then not be available as data.

Reading the set off a unique existence is its definite description: *the* set of the `Q`{.Agda}. Here it is a projection, since the centre of a contraction is already data.

**Construction** (`℩`{.Agda} `℩-spec`{.Agda})

- `℩`{.Agda} takes `c : isContr (SetOf Q)`{.Agda} to the set of its centre, the first component `c .fst .fst`{.Agda}. We read `℩`{.Agda} as *the*.
- `℩-spec`{.Agda} gives, for such `c`{.Agda}, the proof that `℩ c`{.Agda} realizes `Q`{.Agda}, the second component `c .fst .snd`{.Agda} of the centre.
<!--zh-->
## 摹状词算子

下面每条存在性公理都以 `isContr (SetOf Q)`{.Agda} 的形式陈述一个类有实现者。本书把它读作唯一存在：中心是作为数据给出的实现者，而每个实现者都等于它。由 `setOf-unique`{.Agda}，在满足外延公理的结构中，这只要求有一个实现者。为什么不用存在量化 `T.∃[ f ]`{.Agda}，把实现者的存在陈述为一个真值？因为存在性的真值一般不提供见证，那样集合就无法作为数据得到。

从唯一存在中读出集合，就是这个集合的限定摹状词：「那个由 `Q`{.Agda} 者组成的集合」。这里它只是一次投影，因为收缩的中心本身就是数据。

**构造** (`℩`{.Agda} `℩-spec`{.Agda})

- `℩`{.Agda} 把 `c : isContr (SetOf Q)`{.Agda} 映到其中心中的集合，即第一分量 `c .fst .fst`{.Agda}。我们把 `℩`{.Agda} 读作「那个」。
- `℩-spec`{.Agda} 对这样的 `c`{.Agda} 给出 `℩ c`{.Agda} 实现 `Q`{.Agda} 的证明，即中心的第二分量 `c .fst .snd`{.Agda}。
<!--ja-->
## 確定記述の演算子

以下の存在の公理は、クラスが実現者をもつことを `isContr (SetOf Q)`{.Agda} の形で述べる。本書はこれを一意存在と読む。中心はデータとして与えられた実現者であり、どの実現者もそれに等しい。`setOf-unique`{.Agda} により、外延性を満たす構造では、これは実現者が一つあること以上を求めない。実現者の存在を、存在量化 `T.∃[ f ]`{.Agda} による真理値として述べないのはなぜか。存在の真理値は一般に証人を与えないので、集合がデータとして得られなくなるからである。

一意存在から集合を読み出すことは、その集合の確定記述、すなわち「`Q`{.Agda} なるものの集合」である。ここでは収縮の中心がすでにデータなので、それは射影にすぎない。

**構成** (`℩`{.Agda} `℩-spec`{.Agda})

- `℩`{.Agda} は `c : isContr (SetOf Q)`{.Agda} をその中心の集合、すなわち第一成分 `c .fst .fst`{.Agda} に写す。`℩`{.Agda} は「その」と読む。
- `℩-spec`{.Agda} は、そのような `c`{.Agda} について、`℩ c`{.Agda} が `Q`{.Agda} を実現することの証明であり、中心の第二成分 `c .fst .snd`{.Agda} である。
<!--/-->

```agda
℩ : {Q : S → Ω} → isContr (SetOf Q) → S
℩ c = c .fst .fst
℩-spec : {Q : S → Ω} (c : isContr (SetOf Q)) → IsSetOf Q (℩ c)
℩-spec c = c .fst .snd
```

<!--en-->
## Subsets

The power-set axiom will collect the subsets of a set, so it needs the subset relation as a class, with values in `Ω`{.Agda}. The function type `(x : S) → x ∈ᵗ a → x ∈ᵗ b`{.Agda} expresses inclusion as a type rather than a truth value, so it cannot serve in a class.

**Definition** (`_⊆ˢ_`{.Agda}) For sets `a`{.Agda} and `b`{.Agda}, the truth value `a ⊆ˢ b`{.Agda} is the universal quantification, over every `x`{.Agda} of the carrier, of the implication `(x ∈ˢ a) T.⇒ (x ∈ˢ b)`{.Agda}. It has the precedence of membership.
<!--zh-->
## 子集

幂集公理要收集一个集合的子集，所以它需要把子集关系作为取值于 `Ω`{.Agda} 的类。函数类型 `(x : S) → x ∈ᵗ a → x ∈ᵗ b`{.Agda} 把包含关系表达为类型而不是真值，所以不能用在类中。

**定义** (`_⊆ˢ_`{.Agda}) 给定集合 `a`{.Agda} 与 `b`{.Agda}，真值 `a ⊆ˢ b`{.Agda} 是蕴涵 `(x ∈ˢ a) T.⇒ (x ∈ˢ b)`{.Agda} 对载体中每个 `x`{.Agda} 的全称量化。它的优先级与成员关系相同。
<!--ja-->
## 部分集合

冪集合の公理は集合の部分集合を集めるので、部分集合の関係を `Ω`{.Agda} に値をとるクラスとして必要とする。関数型 `(x : S) → x ∈ᵗ a → x ∈ᵗ b`{.Agda} は包含を真理値ではなく型として表すので、クラスの中では使えない。

**定義** (`_⊆ˢ_`{.Agda}) 集合 `a`{.Agda} と `b`{.Agda} に対し、真理値 `a ⊆ˢ b`{.Agda} を、台のすべての `x`{.Agda} にわたる含意 `(x ∈ˢ a) T.⇒ (x ∈ˢ b)`{.Agda} の全称量化と定める。優先順位は所属と同じである。
<!--/-->

```agda
infix 20 _⊆ˢ_
_⊆ˢ_ : S → S → Ω
a ⊆ˢ b = T.∀[ (λ x → (x ∈ˢ a) T.⇒ (x ∈ˢ b)) ]
```

<!--en-->
## The axioms

We state foundation first, then the axioms that assert a set by unique existence: the empty set, pairing, union, separation, replacement and the power set. Infinity follows in its own section. Separation and replacement take a formula of the object language and read it through satisfaction. As in first-order ZF, they are schemas with one instance for each formula, not axioms about arbitrary classes `S → Ω`{.Agda}.

The axiom of foundation excludes infinite descending chains of membership and allows induction along membership. Can it be stated, like the other axioms, with formulas and truth values of the structure? By the compactness theorem of classical model theory, no first-order sentence holds in exactly the well-founded structures. Suppose one did. Add a new constant for each natural number `n`{.Agda}, and require the constant for `suc n`{.Agda} to be a member of the constant for `n`{.Agda}. Every finite part of the resulting theory holds in a well-founded structure with a long enough finite chain, so by compactness some structure satisfies the whole theory. That structure satisfies the sentence but has an infinite descending chain.

Foundation is therefore stated about the Type-valued membership `x ∈ᵗ y`{.Agda}, as well-foundedness in the sense of sheafified accessibility: every element is accessible, where accessibility also glues along irrefutable propositions at level `ℓ`{.Agda}. A relation that is well-founded in the ordinary sense is well-founded in this sense too. This well-foundedness supports induction along membership into null propositions and recursion into families of sheaves, and it excludes infinite descending chains: no sequence `f : ℕ → S`{.Agda} has `f (suc n) ∈ᵗ f n`{.Agda} for every `n`{.Agda}. The targets of this induction and recursion are null propositions and sheaves, not arbitrary types.

**Definition** (`Foundation`{.Agda}) Foundation is the sheafified well-foundedness `Sheafified.WellFounded♯ _∈ᵗ_ ℓ`{.Agda} of the Type-valued membership.
<!--zh-->
## 公理

我们先陈述基础公理，再陈述以唯一存在断言集合的公理：空集、配对、并、分离、替换与幂集。无穷公理放在单独的一节。分离与替换接受对象语言的公式，并经满足关系来读它。与一阶 ZF 一样，它们是公理模式，每条公式给出一个实例，而不是关于任意类 `S → Ω`{.Agda} 的公理。

基础公理排除成员关系的无穷下降链，并允许沿成员关系作归纳。它能像其他公理那样，用结构的公式与真值来陈述吗？由经典模型论的紧致性定理，没有一阶句子恰好在良基结构中成立。假设有这样的句子。为每个自然数 `n`{.Agda} 添加一个新常元，并要求 `suc n`{.Agda} 的常元属于 `n`{.Agda} 的常元。所得理论的每个有限部分都在某个带有足够长有限链的良基结构中成立，所以由紧致性，有某个结构满足整个理论。这个结构满足那个句子，却带有无穷下降链。

因此，基础公理针对 Type 值的成员关系 `x ∈ᵗ y`{.Agda} 来陈述，取层化可及性意义下的良基性：每个元素都是可及的，而这里的可及性还沿等级 `ℓ`{.Agda} 上的不可反驳命题粘合。通常意义下良基的关系在这个意义下也良基。这种良基性支持沿成员关系向零化命题的归纳与向[层]{.term-ref #sheaf}族的递归，并排除无穷下降链：没有序列 `f : ℕ → S`{.Agda} 能对每个 `n`{.Agda} 都满足 `f (suc n) ∈ᵗ f n`{.Agda}。这种归纳与递归的目标是零化命题与[层]{.term-ref #sheaf}，而不是任意类型。

**定义** (`Foundation`{.Agda}) 基础公理是 Type 值成员关系的层化良基性 `Sheafified.WellFounded♯ _∈ᵗ_ ℓ`{.Agda}。
<!--ja-->
## 公理

まず基礎の公理を述べ、次に一意存在によって集合を主張する公理、すなわち空集合、対、和集合、分出、置換、冪集合を述べる。無限公理は独立した節で扱う。分出と置換は対象言語の論理式を受け取り、それを充足関係で読む。一階の ZF と同じく、これらは論理式ごとに一つの実例をもつ公理図式であり、任意のクラス `S → Ω`{.Agda} についての公理ではない。

基礎の公理は、所属の無限降下列を排除し、所属に沿った帰納法を可能にする。これを他の公理のように、構造の論理式と真理値で述べることはできるだろうか。古典的なモデル理論のコンパクト性定理により、ちょうど整礎な構造で成り立つ一階の文は存在しない。そのような文があったとする。各自然数 `n`{.Agda} に新しい定数を加え、`suc n`{.Agda} の定数が `n`{.Agda} の定数の要素であることを要請する。こうして得た理論のどの有限部分も、十分に長い有限の列をもつ整礎な構造で成り立つので、コンパクト性により理論全体を満たす構造が存在する。その構造はこの文を満たすが、無限降下列をもつ。

そこで基礎の公理は、Type 値の所属 `x ∈ᵗ y`{.Agda} について、層化された到達可能性の意味での整礎性として述べる。どの元も到達可能であり、ここでの到達可能性はレベル `ℓ`{.Agda} の反論不能な命題に沿っても貼り合わされる。通常の意味で整礎な関係は、この意味でも整礎である。この整礎性は所属に沿った零化命題への帰納と層の族への再帰を支え、無限降下列を排除する。すべての `n`{.Agda} について `f (suc n) ∈ᵗ f n`{.Agda} となる列 `f : ℕ → S`{.Agda} は存在しない。この帰納と再帰の行き先は零化命題と層であり、任意の型ではない。

**定義** (`Foundation`{.Agda}) 基礎の公理は、Type 値の所属の層化された整礎性 `Sheafified.WellFounded♯ _∈ᵗ_ ℓ`{.Agda} である。
<!--/-->

```agda
Foundation : Type (ℓ-suc ℓ)
Foundation = Sheafified.WellFounded♯ _∈ᵗ_ ℓ
```

<!--en-->
The empty set and the pair are the simplest sets asserted by unique existence. The pair compares elements with the structure's equality `≈ˢ`{.Agda}, because its class must take values in `Ω`{.Agda}.

**Construction** (`EmptySet`{.Agda} `Pairing`{.Agda})

- `EmptySet`{.Agda} says that the class with constant value `T.⊥`{.Agda}, which holds of no element, has exactly one realizer, the empty set.
- `Pairing`{.Agda} says that for sets `a`{.Agda} and `b`{.Agda}, the class of elements equal to `a`{.Agda} or to `b`{.Agda}, `(x ≈ˢ a) T.∨ (x ≈ˢ b)`{.Agda}, has exactly one realizer, the pair of `a`{.Agda} and `b`{.Agda}.
<!--zh-->
空集与配对是由唯一存在断言的最简单的集合。配对用结构中的相等 `≈ˢ`{.Agda} 比较元素，因为它的类必须取值于 `Ω`{.Agda}。

**构造** (`EmptySet`{.Agda} `Pairing`{.Agda})

- `EmptySet`{.Agda} 是说：取常值 `T.⊥`{.Agda} 的类不在任何元素处成立，它恰有一个实现者，即空集。
- `Pairing`{.Agda} 是说：给定集合 `a`{.Agda} 与 `b`{.Agda}，由等于 `a`{.Agda} 或等于 `b`{.Agda} 的元素组成的类 `(x ≈ˢ a) T.∨ (x ≈ˢ b)`{.Agda} 恰有一个实现者，即 `a`{.Agda} 与 `b`{.Agda} 的配对。
<!--ja-->
空集合と対は、一意存在によって主張される最も簡単な集合である。対は、クラスが `Ω`{.Agda} に値をとらなければならないので、構造の等号 `≈ˢ`{.Agda} で元を比べる。

**構成** (`EmptySet`{.Agda} `Pairing`{.Agda})

- `EmptySet`{.Agda} は、どの元でも成り立たない定数値 `T.⊥`{.Agda} のクラスが、ちょうど一つの実現者、すなわち空集合をもつことを述べる。
- `Pairing`{.Agda} は、集合 `a`{.Agda} と `b`{.Agda} に対し、`a`{.Agda} または `b`{.Agda} に等しい元のクラス `(x ≈ˢ a) T.∨ (x ≈ˢ b)`{.Agda} が、ちょうど一つの実現者、すなわち `a`{.Agda} と `b`{.Agda} の対をもつことを述べる。
<!--/-->

```agda
EmptySet : Type (ℓ-suc (ℓ-suc ℓ))
EmptySet = isContr (SetOf (λ _ → T.⊥))

Pairing : Type (ℓ-suc (ℓ-suc ℓ))
Pairing = (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) T.∨ (x ≈ˢ b)))
```

<!--en-->
Union gathers the members of the members of a set. Separation is the first axiom that takes a formula: it keeps the members of a set at which the formula holds.

**Construction** (`Union`{.Agda} `Separation`{.Agda})

- `Union`{.Agda} says that for a set `a`{.Agda}, the class of elements `x`{.Agda} that belong to some member `y`{.Agda} of `a`{.Agda}, `T.∃[ (λ y → (y ∈ˢ a) T.∧ (x ∈ˢ y)) ]`{.Agda}, has exactly one realizer, the union of `a`{.Agda}.
- `Separation`{.Agda} says that for a set `a`{.Agda} and a formula `φ : Formula S 1`{.Agda} with one free variable, the class `(x ∈ˢ a) T.∧ (x ∷ [] ⊨ φ)`{.Agda} has exactly one realizer. The environment `x ∷ []`{.Agda} gives the free variable of `φ`{.Agda} the value `x`{.Agda}.
<!--zh-->
并收集一个集合的元素的元素。分离是第一条接受公式的公理：它保留一个集合中使公式成立的那些元素。

**构造** (`Union`{.Agda} `Separation`{.Agda})

- `Union`{.Agda} 是说：给定集合 `a`{.Agda}，由属于 `a`{.Agda} 的某个元素 `y`{.Agda} 的那些 `x`{.Agda} 组成的类 `T.∃[ (λ y → (y ∈ˢ a) T.∧ (x ∈ˢ y)) ]`{.Agda} 恰有一个实现者，即 `a`{.Agda} 的并。
- `Separation`{.Agda} 是说：给定集合 `a`{.Agda} 与有一个自由变元的公式 `φ : Formula S 1`{.Agda}，类 `(x ∈ˢ a) T.∧ (x ∷ [] ⊨ φ)`{.Agda} 恰有一个实现者。环境 `x ∷ []`{.Agda} 把 `x`{.Agda} 指派给 `φ`{.Agda} 的自由变元。
<!--ja-->
和集合は、集合の要素の要素を集める。分出は論理式を受け取る最初の公理であり、集合の要素のうち論理式が成り立つものを残す。

**構成** (`Union`{.Agda} `Separation`{.Agda})

- `Union`{.Agda} は、集合 `a`{.Agda} に対し、`a`{.Agda} のある要素 `y`{.Agda} に属する元 `x`{.Agda} のクラス `T.∃[ (λ y → (y ∈ˢ a) T.∧ (x ∈ˢ y)) ]`{.Agda} が、ちょうど一つの実現者、すなわち `a`{.Agda} の和集合をもつことを述べる。
- `Separation`{.Agda} は、集合 `a`{.Agda} と自由変数を一つもつ論理式 `φ : Formula S 1`{.Agda} に対し、クラス `(x ∈ˢ a) T.∧ (x ∷ [] ⊨ φ)`{.Agda} がちょうど一つの実現者をもつことを述べる。環境 `x ∷ []`{.Agda} は `φ`{.Agda} の自由変数に値 `x`{.Agda} を与える。
<!--/-->

```agda
Union : Type (ℓ-suc (ℓ-suc ℓ))
Union = (a : S) → isContr (SetOf (λ x → T.∃[ (λ y → (y ∈ˢ a) T.∧ (x ∈ˢ y)) ]))

Separation : Type (ℓ-suc (ℓ-suc ℓ))
Separation = (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) T.∧ ((x ∷ []) ⊨ φ)))
```

<!--en-->
Separation also has a restricted form, for formulas whose quantifiers are all bounded. The record of ZF uses full separation; the records at the end of the chapter use the restricted form.

**Definition** (`SeparationΔ₀`{.Agda}) Separation by `Δ₀`{.Agda} formulas has the conclusion of separation, but only for formulas `φ`{.Agda} with a witness `Δ₀ φ`{.Agda}.
<!--zh-->
分离还有一种受限形式，只针对量词全都有界的公式。ZF 的记录类型使用完整的分离；本章末尾的记录类型使用受限形式。

**定义** (`SeparationΔ₀`{.Agda}) 按 `Δ₀`{.Agda} 公式的分离与分离有相同的结论，但只针对带有见证 `Δ₀ φ`{.Agda} 的公式 `φ`{.Agda}。
<!--ja-->
分出には、量化子がすべて有界な論理式に限った制限形もある。ZF のレコード型は完全な分出を使い、本章の最後のレコード型は制限形を使う。

**定義** (`SeparationΔ₀`{.Agda}) `Δ₀`{.Agda} の論理式による分出は、分出と同じ結論をもつが、証拠 `Δ₀ φ`{.Agda} をもつ論理式 `φ`{.Agda} だけを対象とする。
<!--/-->

```agda
SeparationΔ₀ : Type (ℓ-suc (ℓ-suc ℓ))
SeparationΔ₀ = (a : S) (φ : Formula S 1) → Δ₀ φ
             → isContr (SetOf (λ x → (x ∈ˢ a) T.∧ ((x ∷ []) ⊨ φ)))
```

<!--en-->
Replacement has a hypothesis of its own: the formula must be functional on the given set, assigning exactly one value to each member. This hypothesis is a truth value, so we first express *there is exactly one* among truth values.

**Definition** (`∃!ˢ`{.Agda}) For a family `f : S → Ω`{.Agda}, the truth value `∃!ˢ f`{.Agda}, read *there is exactly one element at which `f`{.Agda} holds*, is the conjunction of the existential `T.∃[ f ]`{.Agda} with the statement that any two elements `y`{.Agda} and `z`{.Agda} at which `f`{.Agda} holds satisfy `y ≈ˢ z`{.Agda}. Unlike `isContr`{.Agda}, it is a truth value and supplies no witness, and its uniqueness uses the structure's equality.
<!--zh-->
替换自带一个前提：公式在给定集合上必须是函数性的，为每个元素指派恰好一个值。这个前提是一个真值，所以先在真值中表达「恰有一个」。

**定义** (`∃!ˢ`{.Agda}) 给定族 `f : S → Ω`{.Agda}，真值 `∃!ˢ f`{.Agda} 读作「恰有一个元素使 `f`{.Agda} 成立」，定义为存在量化 `T.∃[ f ]`{.Agda} 与下述陈述的合取：任意两个使 `f`{.Agda} 成立的元素 `y`{.Agda} 与 `z`{.Agda} 都满足 `y ≈ˢ z`{.Agda}。与 `isContr`{.Agda} 不同，它是真值，不提供见证，而且它的唯一性用的是结构中的相等。
<!--ja-->
置換にはそれ自身の仮定がある。論理式が与えられた集合の上で関数的であり、各要素にちょうど一つの値を割り当てることである。この仮定は真理値なので、まず真理値の中で「ちょうど一つ存在する」を表す。

**定義** (`∃!ˢ`{.Agda}) 族 `f : S → Ω`{.Agda} に対し、真理値 `∃!ˢ f`{.Agda} を「`f`{.Agda} が成り立つ元がちょうど一つ存在する」と読み、存在量化 `T.∃[ f ]`{.Agda} と、`f`{.Agda} が成り立つ任意の二つの元 `y`{.Agda} と `z`{.Agda} が `y ≈ˢ z`{.Agda} を満たすという主張との連言と定める。`isContr`{.Agda} と違って、これは真理値であり証人を与えず、その一意性は構造の等号を使う。
<!--/-->

```agda
∃!ˢ : (S → Ω) → Ω
∃!ˢ f = T.∃[ f ] T.∧ T.∀[ (λ y → T.∀[ (λ z → f y T.∧ f z T.⇒ (y ≈ˢ z)) ]) ]
```

<!--en-->
**Definition** (`Replacement`{.Agda}) For a set `a`{.Agda} and a formula `φ : Formula S 2`{.Agda}, read `φ`{.Agda} in the environment `y ∷ x ∷ []`{.Agda}: its first variable is the value `y`{.Agda}, its second the input `x`{.Agda}. Replacement says that if `φ`{.Agda} is functional on `a`{.Agda}, that is, if the truth value stating that each member `x`{.Agda} of `a`{.Agda} has exactly one value holds, then the class of elements `y`{.Agda} related by `φ`{.Agda} to some member of `a`{.Agda} has exactly one realizer, the image of `a`{.Agda} under `φ`{.Agda}. The hypothesis is a single truth value, while the image is given as data, like every set of this chapter.
<!--zh-->
**定义** (`Replacement`{.Agda}) 给定集合 `a`{.Agda} 与公式 `φ : Formula S 2`{.Agda}，在环境 `y ∷ x ∷ []`{.Agda} 中读 `φ`{.Agda}：它的第一个变元是值 `y`{.Agda}，第二个变元是输入 `x`{.Agda}。替换公理是说：若 `φ`{.Agda} 在 `a`{.Agda} 上是函数性的，即「`a`{.Agda} 的每个元素 `x`{.Agda} 恰有一个值」这个真值成立，则由与 `a`{.Agda} 的某个元素有关系 `φ`{.Agda} 的元素 `y`{.Agda} 组成的类恰有一个实现者，即 `a`{.Agda} 在 `φ`{.Agda} 下的像。前提是单个真值，而像与本章的其他集合一样作为数据给出。
<!--ja-->
**定義** (`Replacement`{.Agda}) 集合 `a`{.Agda} と論理式 `φ : Formula S 2`{.Agda} に対し、`φ`{.Agda} を環境 `y ∷ x ∷ []`{.Agda} で読む。第一の変数は値 `y`{.Agda}、第二の変数は入力 `x`{.Agda} である。置換公理は、`φ`{.Agda} が `a`{.Agda} の上で関数的であるなら、すなわち `a`{.Agda} の各要素 `x`{.Agda} がちょうど一つの値をもつという真理値が成り立つなら、`a`{.Agda} のある要素と関係 `φ`{.Agda} にある元 `y`{.Agda} のクラスが、ちょうど一つの実現者、すなわち `φ`{.Agda} による `a`{.Agda} の像をもつことを述べる。仮定は一つの真理値であり、像は本章の他の集合と同じくデータとして与えられる。
<!--/-->

```agda
Replacement : Type (ℓ-suc (ℓ-suc ℓ))
Replacement = (a : S) (φ : Formula S 2)
            → T.⟨ T.∀[ (λ x → (x ∈ˢ a) T.⇒ ∃!ˢ (λ y → (y ∷ x ∷ []) ⊨ φ)) ] ⟩
            → isContr (SetOf (λ y → T.∃[ (λ x → (x ∈ˢ a) T.∧ ((y ∷ x ∷ []) ⊨ φ)) ]))
```

<!--en-->
How is replacement proved in a concrete [model]{.term-ref #model}? A construction of the image usually needs, for each member `x`{.Agda} of `a`{.Agda}, its value as data: a contractible type of values `Σ[ y ∶ S ] T.⟨ y ∷ x ∷ [] ⊨ φ ⟩`{.Agda}. The hypothesis of the axiom gives only a truth value. Where unique witnesses can be extracted from truth values, that truth value yields the data, and a proof of replacement in the data form proves the axiom.

**Lemma** (`replacement-from-data`{.Agda}) Suppose that the truth-value object `𝒯 S`{.Agda} extracts unique witnesses, `Extracts (𝒯 S)`{.Agda}, and that the structure's equality gives paths, `T.⟨ x ≈ˢ y ⟩ → x ≡ y`{.Agda}. Then replacement with the values given as data implies `Replacement`{.Agda}.
<!--zh-->
在具体[模型]{.term-ref #model}中怎样证明替换？构造像时，通常需要把 `a`{.Agda} 的每个元素 `x`{.Agda} 的值作为数据，即一个由值组成的可缩类型 `Σ[ y ∶ S ] T.⟨ y ∷ x ∷ [] ⊨ φ ⟩`{.Agda}。公理的前提只给出一个真值。在能从真值中提取唯一见证的地方，这个真值就给出所需的数据，于是以数据形式给出的替换证明就证明了公理。

**引理** (`replacement-from-data`{.Agda}) 设真值对象 `𝒯 S`{.Agda} 能提取唯一的见证，即 `Extracts (𝒯 S)`{.Agda}，且结构中的相等给出路径，即 `T.⟨ x ≈ˢ y ⟩ → x ≡ y`{.Agda}。那么值作为数据给出的替换蕴涵 `Replacement`{.Agda}。
<!--ja-->
具体的な[モデル]{.term-ref #model}で置換はどう証明するのか。像を構成するには、ふつう `a`{.Agda} の各要素 `x`{.Agda} の値がデータとして必要になる。値の可縮な型 `Σ[ y ∶ S ] T.⟨ y ∷ x ∷ [] ⊨ φ ⟩`{.Agda} である。公理の仮定は真理値しか与えない。真理値から一意な証人を取り出せるところでは、その真理値がデータを与えるので、データの形での置換の証明が公理を証明する。

**補題** (`replacement-from-data`{.Agda}) 真理値対象 `𝒯 S`{.Agda} が一意な証人を取り出せ (`Extracts (𝒯 S)`{.Agda})、構造の等号がパスを与える (`T.⟨ x ≈ˢ y ⟩ → x ≡ y`{.Agda}) とする。このとき、値をデータとして与える置換は `Replacement`{.Agda} を導く。
<!--/-->

```agda
replacement-from-data : Extracts (𝒯 S) → ({x y : S} → T.⟨ x ≈ˢ y ⟩ → x ≡ y)
  → ((a : S) (φ : Formula S 2)
     → ((x : S) → T.⟨ x ∈ˢ a ⟩ → isContr (Σ[ y ∶ S ] T.⟨ (y ∷ x ∷ []) ⊨ φ ⟩))
     → isContr (SetOf (λ y → T.∃[ (λ x → (x ∈ˢ a) T.∧ ((y ∷ x ∷ []) ⊨ φ)) ])))
  → Replacement
```

<!--en-->
**Proof** Let `a`{.Agda}, `φ`{.Agda} and the hypothesis `h`{.Agda} be given, and apply the data form `rep`{.Agda} to them. It remains to show, for each member `x`{.Agda} of `a`{.Agda} with membership proof `m`{.Agda}, that the type of values of `x`{.Agda} is contractible; this is `unique`{.Agda}. Its centre is a value `w`{.Agda}, and by a map `same`{.Agda} every value `v`{.Agda} has the same first component as `w`{.Agda}; both are constructed below. The second components agree because they prove the same truth value.
<!--zh-->
**证明** 给定 `a`{.Agda}、`φ`{.Agda} 与前提 `h`{.Agda}，把数据形式 `rep`{.Agda} 用于它们。接下来要对 `a`{.Agda} 的每个元素 `x`{.Agda} 及其成员关系证明 `m`{.Agda}，证明 `x`{.Agda} 的值组成的类型可缩；这就是 `unique`{.Agda}。它的中心是一个值 `w`{.Agda}；由映射 `same`{.Agda}，每个值 `v`{.Agda} 的第一分量都等于 `w`{.Agda} 的第一分量。`w`{.Agda} 与 `same`{.Agda} 都在下面构造。第二分量相等，因为它们证明的是同一个真值。
<!--ja-->
**証明** `a`{.Agda}、`φ`{.Agda}、仮定 `h`{.Agda} が与えられたとし、データの形 `rep`{.Agda} をそれらに適用する。残るのは、`a`{.Agda} の各要素 `x`{.Agda} とその所属の証明 `m`{.Agda} に対し、`x`{.Agda} の値の型が可縮であることを示すことであり、これが `unique`{.Agda} である。その中心は値 `w`{.Agda} であり、写像 `same`{.Agda} により、どの値 `v`{.Agda} も第一成分が `w`{.Agda} の第一成分に等しい。`w`{.Agda} と `same`{.Agda} は以下で構成する。第二成分は同じ真理値の証明なので等しい。
<!--/-->

```agda
replacement-from-data e r rep a φ h = rep a φ unique
  where
  unique : (x : S) → T.⟨ x ∈ˢ a ⟩ → isContr (Σ[ y ∶ S ] T.⟨ (y ∷ x ∷ []) ⊨ φ ⟩)
  unique x m = w , λ v → Σ≡Prop (λ y → T.⟨ (y ∷ x ∷ []) ⊨ φ ⟩isProp) (same (w .fst) (v .fst) (w .snd) (v .snd))
    where
```

<!--en-->
At the member `x`{.Agda}, the hypothesis `h`{.Agda} gives `u`{.Agda}, a proof that `x`{.Agda} has exactly one value. Its second half says that two values are equal in the structure, and `r`{.Agda} turns this equality into a path; this gives `same`{.Agda}.
<!--zh-->
在元素 `x`{.Agda} 处，前提 `h`{.Agda} 给出 `u`{.Agda}，即「`x`{.Agda} 恰有一个值」的证明。它的后一半说两个值在结构中相等，`r`{.Agda} 把这个相等变成路径，由此得到 `same`{.Agda}。
<!--ja-->
要素 `x`{.Agda} で、仮定 `h`{.Agda} は `u`{.Agda}、すなわち `x`{.Agda} の値がちょうど一つであることの証明を与える。その後半は二つの値が構造の中で等しいことを述べ、`r`{.Agda} がこの等しさをパスに変える。これで `same`{.Agda} が得られる。
<!--/-->

```agda
    u : T.⟨ ∃!ˢ (λ y → (y ∷ x ∷ []) ⊨ φ) ⟩
    u = T.⇒-elim (T.∀-elim h x) m
    same : (y z : S) → T.⟨ (y ∷ x ∷ []) ⊨ φ ⟩ → T.⟨ (z ∷ x ∷ []) ⊨ φ ⟩ → y ≡ z
    same y z p q = r (T.⇒-elim (T.∀-elim (T.∀-elim (T.∧-snd u) y) z) (T.∧-in p q))
```

<!--en-->
The first half of `u`{.Agda} says that a value exists. Together with the uniqueness `same`{.Agda}, `e`{.Agda} extracts a value `w`{.Agda} as data, and this value is the centre. Thus the type of values of each member is contractible, and the data form gives the axiom.
<!--zh-->
`u`{.Agda} 的前一半说值存在。结合唯一性 `same`{.Agda}，`e`{.Agda} 把一个值 `w`{.Agda} 作为数据提取出来，它就是中心。因此每个元素的值组成的类型都可缩，数据形式给出公理。
<!--ja-->
`u`{.Agda} の前半は値が存在することを述べる。一意性 `same`{.Agda} とあわせて、`e`{.Agda} が値 `w`{.Agda} をデータとして取り出し、これが中心である。したがって各要素の値の型は可縮であり、データの形から公理が得られる。
<!--/-->

```agda
    w : Σ[ y ∶ S ] T.⟨ (y ∷ x ∷ []) ⊨ φ ⟩
    w = e (λ y → (y ∷ x ∷ []) ⊨ φ) same (T.∧-fst u)
```

<!--en-->
**Definition** (`PowerSet`{.Agda}) The power-set axiom says that for a set `a`{.Agda}, the class of its subsets, `x ⊆ˢ a`{.Agda}, has exactly one realizer, the power set of `a`{.Agda}.
<!--zh-->
**定义** (`PowerSet`{.Agda}) 幂集公理是说：给定集合 `a`{.Agda}，由它的子集组成的类 `x ⊆ˢ a`{.Agda} 恰有一个实现者，即 `a`{.Agda} 的幂集。
<!--ja-->
**定義** (`PowerSet`{.Agda}) 冪集合の公理は、集合 `a`{.Agda} に対し、その部分集合のクラス `x ⊆ˢ a`{.Agda} が、ちょうど一つの実現者、すなわち `a`{.Agda} の冪集合をもつことを述べる。
<!--/-->

```agda
PowerSet : Type (ℓ-suc (ℓ-suc ℓ))
PowerSet = (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))
```

<!--en-->
## Infinity

The axioms so far build sets from given ones. The axiom of infinity asserts a set of all natural numbers. In set theory the natural numbers are the von Neumann naturals: zero is the empty set, and the successor of a number has as members that number and its members. The sets of a structure that play these roles are called [numerals]{.term-intro #numeral}.

The numerals could be defined from the empty set, pairing and union of a [model]{.term-ref #model}, but then every fact about them would require unfolding `℩`{.Agda}. Instead, the axiom takes a sequence `numeral : ℕ → S`{.Agda} as data, fixed by two conditions stated with membership and equality alone, so that each structure can supply its numerals in the form that suits its carrier. By induction on `n`{.Agda} and extensionality, two sequences satisfying both conditions agree. The three types below take the sequence as an argument named `numeral`{.Agda}, like the field of the same name below.

**Definition** (`NumeralZero`{.Agda}) The zeroth numeral has no members: a proof that some `z`{.Agda} belongs to it yields an element of the empty type `⊥₀`{.Agda}.
<!--zh-->
## 无穷

到目前为止的公理都由给定的集合构造集合。无穷公理断言所有自然数组成的集合存在。在集合论中，自然数是冯·诺伊曼自然数：零是空集，一个数的后继以这个数及其元素为元素。结构中扮演这些角色的集合称为[数码]{.term-intro #numeral}。

数码可以由[模型]{.term-ref #model}的空集、配对与并来定义，但那样一来，关于它们的每个事实都要展开 `℩`{.Agda} 才能证明。因此，公理把序列 `numeral : ℕ → S`{.Agda} 作为数据，并用两条只涉及成员关系与相等的条件确定它；这样，每个结构都可以用最适合其载体的形式提供数码。对 `n`{.Agda} 归纳并利用外延公理，可知满足这两个条件的两个序列相等。下面三个类型都以这个序列为参数，并像下文的同名字段那样把它命名为 `numeral`{.Agda}。

**定义** (`NumeralZero`{.Agda}) 第零个数码没有元素：任何 `z`{.Agda} 属于它的证明都给出空类型 `⊥₀`{.Agda} 的元素。
<!--ja-->
## 無限

ここまでの公理は、与えられた集合から集合を作る。無限公理は、すべての自然数からなる集合の存在を主張する。集合論では自然数はフォン・ノイマンの自然数である。零は空集合であり、ある数の次の数は、その数とその要素を要素とする。構造の中でこれらの役割を果たす集合を[数項]{.term-intro #numeral}と呼ぶ。

数項は[モデル]{.term-ref #model}の空集合、対、和集合から定義することもできるが、そうすると数項についての事実を示すたびに `℩`{.Agda} を展開しなければならない。そこで公理は列 `numeral : ℕ → S`{.Agda} をデータとして受け取り、所属と等号だけで述べた二つの条件でそれを定める。こうすれば、各構造は台に合った形で数項を与えられる。`n`{.Agda} についての帰納法と外延性により、二つの条件を満たす二つの列は一致する。以下の三つの型はこの列を引数にとり、後に出てくる同名のフィールドと同じく `numeral`{.Agda} と名づける。

**定義** (`NumeralZero`{.Agda}) 第零の数項は要素をもたない。ある `z`{.Agda} がそれに属することの証明からは、空の型 `⊥₀`{.Agda} の元が得られる。
<!--/-->

```agda
NumeralZero : (ℕ → S) → Type (ℓ-suc ℓ)
NumeralZero numeral = (z : S) → T.⟨ z ∈ˢ numeral zero ⟩ → ⊥₀
```

<!--en-->
**Definition** (`NumeralSuc`{.Agda}) For every `n`{.Agda}, the members of `numeral (suc n)`{.Agda} are exactly the members of `numeral n`{.Agda} and the elements equal to `numeral n`{.Agda} in the structure. The two directions are maps between underlying types: membership in `numeral (suc n)`{.Agda} gives the disjunction `(z ∈ˢ numeral n) T.∨ (z ≈ˢ numeral n)`{.Agda}, and conversely.
<!--zh-->
**定义** (`NumeralSuc`{.Agda}) 对每个 `n`{.Agda}，`numeral (suc n)`{.Agda} 的元素恰是 `numeral n`{.Agda} 的元素，以及在结构中等于 `numeral n`{.Agda} 的元素。两个方向都是底层类型之间的映射：属于 `numeral (suc n)`{.Agda} 给出析取 `(z ∈ˢ numeral n) T.∨ (z ≈ˢ numeral n)`{.Agda}，反之亦然。
<!--ja-->
**定義** (`NumeralSuc`{.Agda}) すべての `n`{.Agda} について、`numeral (suc n)`{.Agda} の要素はちょうど、`numeral n`{.Agda} の要素と、構造の中で `numeral n`{.Agda} に等しい元である。二つの向きはどちらも基礎型の間の写像である。`numeral (suc n)`{.Agda} への所属から選言 `(z ∈ˢ numeral n) T.∨ (z ≈ˢ numeral n)`{.Agda} が得られ、逆も成り立つ。
<!--/-->

```agda
NumeralSuc : (ℕ → S) → Type (ℓ-suc ℓ)
NumeralSuc numeral = (n : ℕ) (z : S)
                   → (T.⟨ z ∈ˢ numeral (suc n) ⟩ → T.⟨ (z ∈ˢ numeral n) T.∨ (z ≈ˢ numeral n) ⟩)
                   × (T.⟨ (z ∈ˢ numeral n) T.∨ (z ≈ˢ numeral n) ⟩ → T.⟨ z ∈ˢ numeral (suc n) ⟩)
```

<!--en-->
**Definition** (`Infinity`{.Agda}) The axiom of infinity says that the class of elements equal to some numeral, `N.∃[ (λ n → x ≈ˢ numeral (lower n)) ]`{.Agda}, has exactly one realizer, whose members are exactly the elements equal in the structure to some numeral. The existential ranges over the natural numbers, so it uses the truth-value object `N`{.Agda}. The family `𝒯`{.Agda} gives objects over types in `Type (ℓ-suc ℓ)`{.Agda}, so `N`{.Agda} is the object over `Lift ℕ`{.Agda}, and `lower n`{.Agda} recovers the natural number.
<!--zh-->
**定义** (`Infinity`{.Agda}) 无穷公理是说：由等于某个数码的元素组成的类 `N.∃[ (λ n → x ≈ˢ numeral (lower n)) ]`{.Agda} 恰有一个实现者，其元素恰是在结构中等于某个数码的元素。这里的存在量化遍历自然数，所以用的是真值对象 `N`{.Agda}。族 `𝒯`{.Agda} 给出的是 `Type (ℓ-suc ℓ)`{.Agda} 中类型上的对象，所以 `N`{.Agda} 是 `Lift ℕ`{.Agda} 上的对象，`lower n`{.Agda} 再取回自然数。
<!--ja-->
**定義** (`Infinity`{.Agda}) 無限公理は、ある数項に等しい元のクラス `N.∃[ (λ n → x ≈ˢ numeral (lower n)) ]`{.Agda} が、ちょうど一つの実現者をもつことを述べる。その要素はちょうど、構造の中である数項に等しい元である。存在量化は自然数にわたるので、真理値対象 `N`{.Agda} を使う。族 `𝒯`{.Agda} が与えるのは `Type (ℓ-suc ℓ)`{.Agda} の型の上の対象なので、`N`{.Agda} は `Lift ℕ`{.Agda} の上の対象であり、`lower n`{.Agda} が自然数を取り戻す。
<!--/-->

```agda
Infinity : (ℕ → S) → Type (ℓ-suc (ℓ-suc ℓ))
Infinity numeral = isContr (SetOf (λ x → N.∃[ (λ n → x ≈ˢ numeral (lower n)) ]))
```

<!--en-->
## [Models]{.term-intro #model} of ZF

A structure, read through a family of truth-value objects, together with a proof of every axiom of ZF is called a model of ZF.

**Definition** (`isZFModel`{.Agda}) The record type `isZFModel`{.Agda} has one field for each axiom of ZF, and the type of each field is the named axiom it supplies. The fields begin with extensionality, foundation and the empty set.
<!--zh-->
## ZF 的[模型]{.term-intro #model}

结构经一族真值对象来读，再配上 ZF 每条公理的证明，就称为 ZF 的模型。

**定义** (`isZFModel`{.Agda}) 记录类型 `isZFModel`{.Agda} 为 ZF 的每条公理设一个字段，字段的类型就是它所提供的具名公理。最前面的字段是外延公理、基础公理与空集。
<!--ja-->
## ZF の[モデル]{.term-intro #model}

一族の真理値対象を通して読む構造に、ZF のすべての公理の証明を合わせたものを、ZF のモデルと呼ぶ。

**定義** (`isZFModel`{.Agda}) レコード型 `isZFModel`{.Agda} は ZF の公理ごとにフィールドを一つもち、各フィールドの型はそれが与える名前つきの公理である。最初のフィールドは外延性公理、基礎の公理、空集合である。
<!--/-->

```agda
record isZFModel : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    extensional    : Extensionality
    foundation     : Foundation
    hasEmpty       : EmptySet
```

<!--en-->
Pairing, union, the two schemas and the power set follow.
<!--zh-->
接着是配对、并、两条公理模式与幂集。
<!--ja-->
続いて、対、和集合、二つの公理図式、冪集合が並ぶ。
<!--/-->

```agda
    hasPair        : Pairing
    hasUnion       : Union
    hasSeparation  : Separation
    hasReplacement : Replacement
    hasPower       : PowerSet
```

<!--en-->
Infinity closes the record. The sequence of numerals is a field of its own, and since a later field may depend on earlier ones, the two conditions and the axiom of infinity concern the numerals of this model.
<!--zh-->
无穷公理结束这个记录类型。数码序列本身是一个字段；由于后面的字段可以依赖前面的字段，两个条件与无穷公理谈论的正是这个模型的数码。
<!--ja-->
無限公理がレコードを締めくくる。数項の列はそれ自身一つのフィールドであり、後のフィールドは前のフィールドに依存できるので、二つの条件と無限公理はこのモデルの数項について述べる。
<!--/-->

```agda
    numeral        : ℕ → S
    numeral-zero   : NumeralZero numeral
    numeral-suc    : NumeralSuc numeral
    hasInfinity    : Infinity numeral
```

<!--en-->
## Operations of a model

Inside the record, `℩`{.Agda} turns each existence axiom into an operation, and `℩-spec`{.Agda} gives its specification. We define the empty set, pairs, unions and binary union, separation, power sets, the set of numerals and, from separation, binary intersection.

**Construction** (`∅`{.Agda} `pair`{.Agda} `pair-spec`{.Agda})

- `∅`{.Agda} is `℩ hasEmpty`{.Agda}.
- `pair`{.Agda} takes `a`{.Agda} and `b`{.Agda} to `℩ (hasPair a b)`{.Agda}.
- `pair-spec`{.Agda} says that `pair a b`{.Agda} realizes the class `(x ≈ˢ a) T.∨ (x ≈ˢ b)`{.Agda}.
<!--zh-->
## 模型的运算

在记录类型内部，`℩`{.Agda} 把每条存在性公理变成一个运算，`℩-spec`{.Agda} 给出它的规格。我们依次定义空集、配对、并与二元并、分离、幂集、数码的集合，最后由分离定义二元交。

**构造** (`∅`{.Agda} `pair`{.Agda} `pair-spec`{.Agda})

- `∅`{.Agda} 是 `℩ hasEmpty`{.Agda}。
- `pair`{.Agda} 把 `a`{.Agda} 与 `b`{.Agda} 映到 `℩ (hasPair a b)`{.Agda}。
- `pair-spec`{.Agda} 说 `pair a b`{.Agda} 实现类 `(x ≈ˢ a) T.∨ (x ≈ˢ b)`{.Agda}。
<!--ja-->
## モデルの演算

レコードの中では、`℩`{.Agda} が存在の公理をそれぞれ演算に変え、`℩-spec`{.Agda} がその仕様を与える。空集合、対、和集合と二項の和集合、分出、冪集合、数項の集合を定め、最後に分出から二項の共通部分を定める。

**構成** (`∅`{.Agda} `pair`{.Agda} `pair-spec`{.Agda})

- `∅`{.Agda} は `℩ hasEmpty`{.Agda} である。
- `pair`{.Agda} は `a`{.Agda} と `b`{.Agda} を `℩ (hasPair a b)`{.Agda} に写す。
- `pair-spec`{.Agda} は、`pair a b`{.Agda} がクラス `(x ≈ˢ a) T.∨ (x ≈ˢ b)`{.Agda} を実現することを述べる。
<!--/-->

```agda
  ∅ : S
  ∅ = ℩ hasEmpty

  pair : S → S → S
  pair a b = ℩ (hasPair a b)

  pair-spec : ∀ a b → IsSetOf (λ x → (x ≈ˢ a) T.∨ (x ≈ˢ b)) (pair a b)
```

<!--en-->
The specification of the pair is `℩-spec`{.Agda} at the same field.
<!--zh-->
配对的规格就是同一字段处的 `℩-spec`{.Agda}。
<!--ja-->
対の仕様は、同じフィールドでの `℩-spec`{.Agda} である。
<!--/-->

```agda
  pair-spec a b = ℩-spec (hasPair a b)
```

<!--en-->
Binary union needs no axiom of its own: it is the union of a pair.

**Construction** (`⋃`{.Agda} `_∪_`{.Agda})

- `⋃`{.Agda} takes `a`{.Agda} to `℩ (hasUnion a)`{.Agda}.
- `_∪_`{.Agda} takes `a`{.Agda} and `b`{.Agda} to `⋃ (pair a b)`{.Agda}.
<!--zh-->
二元并不需要单独的公理：它是一个配对的并。

**构造** (`⋃`{.Agda} `_∪_`{.Agda})

- `⋃`{.Agda} 把 `a`{.Agda} 映到 `℩ (hasUnion a)`{.Agda}。
- `_∪_`{.Agda} 把 `a`{.Agda} 与 `b`{.Agda} 映到 `⋃ (pair a b)`{.Agda}。
<!--ja-->
二項の和集合に専用の公理は要らない。それは対の和集合である。

**構成** (`⋃`{.Agda} `_∪_`{.Agda})

- `⋃`{.Agda} は `a`{.Agda} を `℩ (hasUnion a)`{.Agda} に写す。
- `_∪_`{.Agda} は `a`{.Agda} と `b`{.Agda} を `⋃ (pair a b)`{.Agda} に写す。
<!--/-->

```agda
  ⋃ : S → S
  ⋃ a = ℩ (hasUnion a)

  _∪_ : S → S → S
  a ∪ b = ⋃ (pair a b)
```

<!--en-->
**Construction** (`separate`{.Agda} `separate-spec`{.Agda})

- `separate`{.Agda} takes `a`{.Agda} and a formula `φ`{.Agda} of the object language to `℩ (hasSeparation a φ)`{.Agda}.
- `separate-spec`{.Agda} says that `x ∈ˢ separate a φ`{.Agda} equals `(x ∈ˢ a) T.∧ (x ∷ [] ⊨ φ)`{.Agda} for every `x`{.Agda}.
<!--zh-->
**构造** (`separate`{.Agda} `separate-spec`{.Agda})

- `separate`{.Agda} 把 `a`{.Agda} 与对象语言的公式 `φ`{.Agda} 映到 `℩ (hasSeparation a φ)`{.Agda}。
- `separate-spec`{.Agda} 说：对每个 `x`{.Agda}，`x ∈ˢ separate a φ`{.Agda} 等于 `(x ∈ˢ a) T.∧ (x ∷ [] ⊨ φ)`{.Agda}。
<!--ja-->
**構成** (`separate`{.Agda} `separate-spec`{.Agda})

- `separate`{.Agda} は `a`{.Agda} と対象言語の論理式 `φ`{.Agda} を `℩ (hasSeparation a φ)`{.Agda} に写す。
- `separate-spec`{.Agda} は、すべての `x`{.Agda} について `x ∈ˢ separate a φ`{.Agda} が `(x ∈ˢ a) T.∧ (x ∷ [] ⊨ φ)`{.Agda} に等しいことを述べる。
<!--/-->

```agda
  separate : (a : S) → Formula S 1 → S
  separate a φ = ℩ (hasSeparation a φ)

  separate-spec : ∀ a φ → IsSetOf (λ x → (x ∈ˢ a) T.∧ ((x ∷ []) ⊨ φ)) (separate a φ)
  separate-spec a φ = ℩-spec (hasSeparation a φ)
```

<!--en-->
**Construction** (`𝒫`{.Agda}) The power set `𝒫 a`{.Agda} is `℩ (hasPower a)`{.Agda}; by `℩-spec`{.Agda}, membership in it is the truth value `x ⊆ˢ a`{.Agda}.
<!--zh-->
**构造** (`𝒫`{.Agda}) 幂集 `𝒫 a`{.Agda} 是 `℩ (hasPower a)`{.Agda}；由 `℩-spec`{.Agda}，属于它的成员关系就是真值 `x ⊆ˢ a`{.Agda}。
<!--ja-->
**構成** (`𝒫`{.Agda}) 冪集合 `𝒫 a`{.Agda} は `℩ (hasPower a)`{.Agda} である。`℩-spec`{.Agda} により、それへの所属は真理値 `x ⊆ˢ a`{.Agda} である。
<!--/-->

```agda
  𝒫 : S → S
  𝒫 a = ℩ (hasPower a)
```

<!--en-->
**Construction** (`ω`{.Agda}) The set of numerals `ω`{.Agda} is `℩ hasInfinity`{.Agda}; by `℩-spec`{.Agda}, membership in it is the truth value that an element equals some numeral.
<!--zh-->
**构造** (`ω`{.Agda}) 数码的集合 `ω`{.Agda} 是 `℩ hasInfinity`{.Agda}；由 `℩-spec`{.Agda}，属于它的成员关系就是「该元素等于某个数码」这一真值。
<!--ja-->
**構成** (`ω`{.Agda}) 数項の集合 `ω`{.Agda} は `℩ hasInfinity`{.Agda} である。`℩-spec`{.Agda} により、それへの所属は、元がある数項に等しいという真理値である。
<!--/-->

```agda
  ω : S
  ω = ℩ hasInfinity
```

<!--en-->
Binary intersection has no axiom of its own. Can separation produce it? The atomic formula `var zero ∈̇ con b`{.Agda} says that its free variable belongs to the constant `b`{.Agda}, so separating `a`{.Agda} by it keeps the members of `a`{.Agda} that belong to `b`{.Agda}.

**Construction** (`_∩_`{.Agda} `∩-spec`{.Agda})

- `_∩_`{.Agda} takes `a`{.Agda} and `b`{.Agda} to the separation of `a`{.Agda} by the formula `var zero ∈̇ con b`{.Agda}.
- `∩-spec`{.Agda} says that `x ∈ˢ (a ∩ b)`{.Agda} equals `(x ∈ˢ a) T.∧ (x ∈ˢ b)`{.Agda}. It is `separate-spec`{.Agda} at this formula: the constant `b`{.Agda} denotes itself, so satisfaction of the formula at `x ∷ []`{.Agda} computes to `x ∈ˢ b`{.Agda}.
<!--zh-->
二元交没有单独的公理。分离能给出它吗？原子公式 `var zero ∈̇ con b`{.Agda} 说它的自由变元属于常元 `b`{.Agda}，所以按它分离 `a`{.Agda}，就保留 `a`{.Agda} 中属于 `b`{.Agda} 的元素。

**构造** (`_∩_`{.Agda} `∩-spec`{.Agda})

- `_∩_`{.Agda} 把 `a`{.Agda} 与 `b`{.Agda} 映到按公式 `var zero ∈̇ con b`{.Agda} 对 `a`{.Agda} 的分离。
- `∩-spec`{.Agda} 说 `x ∈ˢ (a ∩ b)`{.Agda} 等于 `(x ∈ˢ a) T.∧ (x ∈ˢ b)`{.Agda}。它就是 `separate-spec`{.Agda} 在这条公式处的实例：常元 `b`{.Agda} 指它自身，所以这条公式在 `x ∷ []`{.Agda} 处的满足关系计算为 `x ∈ˢ b`{.Agda}。
<!--ja-->
二項の共通部分には専用の公理がない。分出でそれを作れるだろうか。原子論理式 `var zero ∈̇ con b`{.Agda} は、その自由変数が定数 `b`{.Agda} に属することを述べる。したがってこれで `a`{.Agda} を分出すれば、`a`{.Agda} の要素のうち `b`{.Agda} に属するものが残る。

**構成** (`_∩_`{.Agda} `∩-spec`{.Agda})

- `_∩_`{.Agda} は `a`{.Agda} と `b`{.Agda} を、論理式 `var zero ∈̇ con b`{.Agda} による `a`{.Agda} の分出に写す。
- `∩-spec`{.Agda} は、`x ∈ˢ (a ∩ b)`{.Agda} が `(x ∈ˢ a) T.∧ (x ∈ˢ b)`{.Agda} に等しいことを述べる。これはこの論理式での `separate-spec`{.Agda} である。定数 `b`{.Agda} は自分自身を指すので、`x ∷ []`{.Agda} でのこの論理式の充足は `x ∈ˢ b`{.Agda} へと計算される。
<!--/-->

```agda
  _∩_ : S → S → S
  a ∩ b = separate a (var zero ∈̇ con b)

  ∩-spec : ∀ a b x → (x ∈ˢ (a ∩ b)) ≡ ((x ∈ˢ a) T.∧ (x ∈ˢ b))
  ∩-spec a b x = separate-spec a (var zero ∈̇ con b) x
```

<!--en-->
## Models of ZFC

The axiom of choice is not an axiom of ZF. As a field of `isZFModel`{.Agda}, it would have to be supplied by every model of ZF, so a model of ZFC is a separate record that extends a model of ZF. We take choice in the form of choice sets: if the members of a set `a`{.Agda} are nonempty and pairwise disjoint, some set meets each member of `a`{.Agda} in exactly one element.

**Definition** (`isZFCModel`{.Agda}) A model of ZFC consists of a model `zf`{.Agda} of ZF and the axiom of choice `hasChoice`{.Agda}. The line `open isZFModel zf public`{.Agda} re-exports the fields and operations of `zf`{.Agda} from the record, so the axioms and operations of ZF apply to a model of ZFC directly, and `hasChoice`{.Agda} can use the intersection of `zf`{.Agda}.
<!--zh-->
## ZFC 的模型

选择公理不是 ZF 的公理。若把它设为 `isZFModel`{.Agda} 的字段，ZF 的每个模型都必须提供它，所以 ZFC 的模型是扩展 ZF 模型的另一个记录类型。我们采用选择集形式的选择公理：若集合 `a`{.Agda} 的元素都非空且两两不交，则存在一个集合，它与 `a`{.Agda} 的每个元素恰交于一个元素。

**定义** (`isZFCModel`{.Agda}) ZFC 的模型由 ZF 的模型 `zf`{.Agda} 与选择公理 `hasChoice`{.Agda} 组成。`open isZFModel zf public`{.Agda} 这一行从该记录类型中再导出 `zf`{.Agda} 的字段与运算，所以 ZF 的公理与运算可以直接用于 ZFC 的模型，`hasChoice`{.Agda} 也可以使用 `zf`{.Agda} 的交。
<!--ja-->
## ZFC のモデル

選択公理は ZF の公理ではない。`isZFModel`{.Agda} のフィールドにすると、ZF のどのモデルもそれを与えなければならなくなるので、ZFC のモデルは ZF のモデルを拡張する別のレコード型とする。選択公理は選択集合の形でとる。集合 `a`{.Agda} の要素がすべて空でなく互いに素なら、`a`{.Agda} の各要素とちょうど一つの元で交わる集合が存在する。

**定義** (`isZFCModel`{.Agda}) ZFC のモデルは、ZF のモデル `zf`{.Agda} と選択公理 `hasChoice`{.Agda} からなる。`open isZFModel zf public`{.Agda} の行が `zf`{.Agda} のフィールドと演算をこのレコードから再エクスポートするので、ZF の公理と演算を ZFC のモデルにそのまま使え、`hasChoice`{.Agda} も `zf`{.Agda} の共通部分を使える。
<!--/-->

```agda
record isZFCModel : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    zf : isZFModel
  open isZFModel zf public
  field
```

<!--en-->
The two hypotheses of `hasChoice`{.Agda} are stated with truth values. Each member `x`{.Agda} of `a`{.Agda} is nonempty, `T.∃[ (λ y → y ∈ˢ x) ]`{.Agda}, without a chosen element. Two members that share an element are equal; this conclusion is a path `x ≡ y`{.Agda} of the carrier, not the structure's equality.
<!--zh-->
`hasChoice`{.Agda} 的两条前提用真值陈述。`a`{.Agda} 的每个元素 `x`{.Agda} 非空，即 `T.∃[ (λ y → y ∈ˢ x) ]`{.Agda}，但没有选定的元素。有公共元素的两个元素相等；这个结论是载体中的路径 `x ≡ y`{.Agda}，而不是结构中的相等。
<!--ja-->
`hasChoice`{.Agda} の二つの仮定は真理値で述べる。`a`{.Agda} の各要素 `x`{.Agda} は空でない、すなわち `T.∃[ (λ y → y ∈ˢ x) ]`{.Agda} であるが、要素が選ばれているわけではない。共通の元をもつ二つの要素は等しい。この結論は台のパス `x ≡ y`{.Agda} であり、構造の等号ではない。
<!--/-->

```agda
    hasChoice :
      (a : S)
      → ((x : S) → T.⟨ x ∈ˢ a ⟩ → T.⟨ T.∃[ (λ y → y ∈ˢ x) ] ⟩)
      → ((x y : S) → T.⟨ x ∈ˢ a ⟩ → T.⟨ y ∈ˢ a ⟩
           → T.⟨ T.∃[ (λ z → (z ∈ˢ x) T.∧ (z ∈ˢ y)) ] ⟩ → x ≡ y)
```

<!--en-->
The conclusion is again a truth value: some set `c`{.Agda} meets each member `x`{.Agda} of `a`{.Agda} in exactly one element, `∃!ˢ (λ z → z ∈ˢ (c ∩ x))`{.Agda}. Unlike the other axioms, choice asserts its set only as a truth value, not as data.
<!--zh-->
结论同样是真值：存在集合 `c`{.Agda}，与 `a`{.Agda} 的每个元素 `x`{.Agda} 恰交于一个元素，即 `∃!ˢ (λ z → z ∈ˢ (c ∩ x))`{.Agda}。与其他公理不同，选择公理只以真值断言它的集合存在，而不把集合作为数据给出。
<!--ja-->
結論もまた真理値である。ある集合 `c`{.Agda} が `a`{.Agda} の各要素 `x`{.Agda} とちょうど一つの元で交わる、すなわち `∃!ˢ (λ z → z ∈ˢ (c ∩ x))`{.Agda} である。他の公理と違い、選択公理はその集合を真理値として主張するだけで、データとしては与えない。
<!--/-->

```agda
      → T.⟨ T.∃[ (λ c → T.∀[ (λ x → (x ∈ˢ a) T.⇒ ∃!ˢ (λ z → z ∈ˢ (c ∩ x))) ]) ] ⟩
```

<!--en-->
## Weak models and their lifts

Some axioms of ZF can hold in a structure built with no assumption, while others may need an additional principle. Extensionality, foundation, the empty set, pairing, separation by `Δ₀`{.Agda} formulas and infinity can be of the first kind; union, the power set, separation by every formula and replacement may be of the second. Replacement belongs to the second kind because its hypothesis is a truth value: turning a unique existence among truth values into a value given as data is the extraction of unique witnesses, a property of the truth values rather than a construction. To record which axioms need what, we split the axioms of ZF into two records. Since every axiom is a named type, each record lists the named axioms it holds, and the split restates nothing.

**Definition** (`isZF₀Model`{.Agda}) A **weak model** of ZF provides extensionality, foundation, the empty set, pairing, separation by `Δ₀`{.Agda} formulas and infinity. The fields it shares with `isZFModel`{.Agda} have the same names and the same named axioms as types.
<!--zh-->
## 弱模型及其提升

ZF 的一些公理可以在不借助任何假设构造的结构中成立，另一些则可能需要额外的原理。外延公理、基础公理、空集、配对、按 `Δ₀`{.Agda} 公式的分离与无穷公理可以属于前一类；并、幂集、按任意公式的分离与替换则可能属于后一类。替换属于后一类，是因为它的前提是一个真值：把真值中的唯一存在变成作为数据给出的值，就是提取唯一的见证，这是真值的一种性质，而不是一个构造。为了记录哪些公理需要什么，我们把 ZF 的公理拆成两个记录类型。由于每条公理都是具名类型，每个记录类型只需列出它所持有的具名公理，拆分不必重述任何陈述。

**定义** (`isZF₀Model`{.Agda}) ZF 的**弱模型**提供外延公理、基础公理、空集、配对、按 `Δ₀`{.Agda} 公式的分离与无穷公理。它与 `isZFModel`{.Agda} 共有的字段名字相同，类型也是相同的具名公理。
<!--ja-->
## 弱いモデルとその持ち上げ

ZF の公理には、仮定なしに構成した構造で成り立ちうるものと、追加の原理を必要としうるものがある。外延性公理、基礎の公理、空集合、対、`Δ₀`{.Agda} の論理式による分出、無限公理は前の種類でありうる。和集合、冪集合、任意の論理式による分出、置換は後の種類でありうる。置換が後の種類に入るのは、その仮定が真理値だからである。真理値の中の一意存在をデータとして与えられた値に変えることは一意な証人の取り出しであり、構成ではなく真理値の性質である。どの公理が何を必要とするかを記録するため、ZF の公理を二つのレコード型に分ける。どの公理も名前つきの型なので、各レコード型は自分のもつ名前つきの公理を並べるだけであり、分けても言明を書き直す必要はない。

**定義** (`isZF₀Model`{.Agda}) ZF の**弱いモデル**は、外延性公理、基礎の公理、空集合、対、`Δ₀`{.Agda} の論理式による分出、無限公理を与える。`isZFModel`{.Agda} と共通のフィールドは、同じ名前と、型として同じ名前つきの公理をもつ。
<!--/-->

```agda
record isZF₀Model : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    extensional     : Extensionality
    foundation      : Foundation
    hasEmpty        : EmptySet
```

<!--en-->
Pairing keeps its form, and separation is the restricted axiom `SeparationΔ₀`{.Agda}.
<!--zh-->
配对保持原来的形式，分离则是受限的公理 `SeparationΔ₀`{.Agda}。
<!--ja-->
対はそのままの形であり、分出は制限された公理 `SeparationΔ₀`{.Agda} である。
<!--/-->

```agda
    hasPair         : Pairing
    hasSeparationΔ₀ : SeparationΔ₀
```

<!--en-->
The numerals and infinity are the same four fields as in `isZFModel`{.Agda}.
<!--zh-->
数码与无穷公理就是 `isZFModel`{.Agda} 中的那四个字段。
<!--ja-->
数項と無限公理は `isZFModel`{.Agda} と同じ四つのフィールドである。
<!--/-->

```agda
    numeral         : ℕ → S
    numeral-zero    : NumeralZero numeral
    numeral-suc     : NumeralSuc numeral
    hasInfinity     : Infinity numeral
```

<!--en-->
**Definition** (`ZFLift`{.Agda}) A **lift** of a weak model supplies the four remaining axioms: union, separation by every formula, replacement and the power set. These axioms do not mention the weak model, so the record takes no parameter; the weak model and its lift meet only in `assemble`{.Agda} below.
<!--zh-->
**定义** (`ZFLift`{.Agda}) 弱模型的**提升**提供其余四条公理：并、按任意公式的分离、替换与幂集。这些公理不涉及弱模型，所以这个记录类型不带参数；弱模型与它的提升只在下面的 `assemble`{.Agda} 中相遇。
<!--ja-->
**定義** (`ZFLift`{.Agda}) 弱いモデルの**持ち上げ**は、残る四つの公理、すなわち和集合、任意の論理式による分出、置換、冪集合を与える。これらの公理は弱いモデルに言及しないので、このレコード型はパラメータをとらない。弱いモデルとその持ち上げは、以下の `assemble`{.Agda} で初めて出会う。
<!--/-->

```agda
record ZFLift : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    hasUnion       : Union
    hasSeparation  : Separation
```

<!--en-->
Replacement is the full axiom, with its hypothesis as a truth value, and the power set closes the record.
<!--zh-->
替换是完整的公理，其前提是真值；幂集结束这个记录类型。
<!--ja-->
置換は仮定を真理値とする完全な公理であり、冪集合がレコードを締めくくる。
<!--/-->

```agda
    hasReplacement : Replacement
    hasPower       : PowerSet
```

<!--en-->
**Construction** (`assemble`{.Agda}) A weak model and a lift form a model of ZF. A record expression can take its fields from modules: here from the fields of the weak model except `hasSeparationΔ₀`{.Agda}, and from those of the lift. Each field of `isZFModel`{.Agda} is found under its own name, and since the three records use the same named axioms, it already has the required type.
<!--zh-->
**构造** (`assemble`{.Agda}) 弱模型与提升合成 ZF 的模型。记录表达式可以从模块中取字段：这里取弱模型中除 `hasSeparationΔ₀`{.Agda} 以外的字段，以及提升的字段。`isZFModel`{.Agda} 的每个字段都按名字找到；由于三个记录类型使用相同的具名公理，找到的定义已经具有所需的类型。
<!--ja-->
**構成** (`assemble`{.Agda}) 弱いモデルと持ち上げから ZF のモデルが得られる。レコード式はフィールドをモジュールからとることができる。ここでは `hasSeparationΔ₀`{.Agda} を除いた弱いモデルのフィールドと、持ち上げのフィールドからとる。`isZFModel`{.Agda} の各フィールドは同じ名前で見つかり、三つのレコード型が同じ名前つきの公理を使うので、その型はすでに求められる型になっている。
<!--/-->

```agda
assemble : isZF₀Model → ZFLift → isZFModel
assemble zf₀ lf = record { isZF₀Model zf₀ hiding ( hasSeparationΔ₀ ) ; ZFLift lf }
```

<!--en-->
The record `isZFModel`{.Agda} does not mention the split. A model theorem stated as `assemble`{.Agda} of a weak model and a lift shows which axioms use which assumptions: an assumption that only the lift uses serves only union, separation by every formula, replacement and the power set.
<!--zh-->
记录类型 `isZFModel`{.Agda} 并不提及这次拆分。把模型定理陈述为弱模型与提升经 `assemble`{.Agda} 的合成，就表明了哪些公理用到哪些假设：只被提升用到的假设，只用于并、按任意公式的分离、替换与幂集。
<!--ja-->
レコード型 `isZFModel`{.Agda} はこの分割に言及しない。モデルの定理を弱いモデルと持ち上げの `assemble`{.Agda} として述べれば、どの公理がどの仮定を使うかがわかる。持ち上げだけが使う仮定は、和集合、任意の論理式による分出、置換、冪集合にしか使われない。
<!--/-->

<!--en-->
## Basic models and their lifts

A model may also be obtained by a construction that already uses part of an assumption. Then every axiom depends on that part, so the split separates instead the axioms that need nothing beyond the construction. Extensionality, foundation, the empty set, pairing, union, separation by `Δ₀`{.Agda} formulas and infinity form the basic axioms; separation by every formula, replacement and the power set form the lift. Unlike the first split, union is among the basic axioms.

**Definition** (`isBasicModel`{.Agda}) A **basic model** provides the basic axioms. Its fields have the names and the named axioms of the corresponding fields of `isZFModel`{.Agda}, except that separation is the restricted axiom `SeparationΔ₀`{.Agda}.
<!--zh-->
## 基本模型及其提升

模型也可能由一个本身已经用到部分假设的构造得到。这时每条公理都依赖这部分假设，所以拆分改为区分哪些公理在构造之外不再需要任何东西。外延公理、基础公理、空集、配对、并、按 `Δ₀`{.Agda} 公式的分离与无穷公理构成基本公理；按任意公式的分离、替换与幂集构成提升。与第一种拆分不同，并属于基本公理。

**定义** (`isBasicModel`{.Agda}) **基本模型**提供各条基本公理。它的字段沿用 `isZFModel`{.Agda} 中对应字段的名字与具名公理，只是分离换成受限的公理 `SeparationΔ₀`{.Agda}。
<!--ja-->
## 基本モデルとその持ち上げ

モデルは、それ自体がすでに仮定の一部を使う構成から得られることもある。そのときはどの公理もその部分に依存するので、分割はかわりに、構成以上のものを何も必要としない公理を区別する。外延性公理、基礎の公理、空集合、対、和集合、`Δ₀`{.Agda} の論理式による分出、無限公理が基本公理をなし、任意の論理式による分出、置換、冪集合が持ち上げをなす。最初の分割と違い、和集合は基本公理に入る。

**定義** (`isBasicModel`{.Agda}) **基本モデル**は基本公理を与える。そのフィールドは `isZFModel`{.Agda} の対応するフィールドの名前と名前つきの公理をそのまま使う。ただし分出は制限された公理 `SeparationΔ₀`{.Agda} である。
<!--/-->

```agda
record isBasicModel : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    extensional     : Extensionality
    foundation      : Foundation
    hasEmpty        : EmptySet
```

<!--en-->
Pairing and union build sets from given ones, and `Δ₀`{.Agda} separation cuts a set by a formula whose quantifiers are bounded.
<!--zh-->
配对与并由给定的集合构造集合，`Δ₀`{.Agda} 分离则按量词有界的公式切分一个集合。
<!--ja-->
対と和集合は与えられた集合から集合を作り、`Δ₀`{.Agda} 分出は量化子が有界な論理式で集合を切り出す。
<!--/-->

```agda
    hasPair         : Pairing
    hasUnion        : Union
    hasSeparationΔ₀ : SeparationΔ₀
```

<!--en-->
The numerals and infinity are again the four fields of `isZFModel`{.Agda}.
<!--zh-->
数码与无穷公理仍是 `isZFModel`{.Agda} 中的那四个字段。
<!--ja-->
数項と無限公理は、ここでも `isZFModel`{.Agda} と同じ四つのフィールドである。
<!--/-->

```agda
    numeral         : ℕ → S
    numeral-zero    : NumeralZero numeral
    numeral-suc     : NumeralSuc numeral
    hasInfinity     : Infinity numeral
```

<!--en-->
**Definition** (`BasicLift`{.Agda}) A lift of a basic model supplies separation by every formula, replacement and the power set. Like `ZFLift`{.Agda}, it takes no parameter.
<!--zh-->
**定义** (`BasicLift`{.Agda}) 基本模型的提升提供按任意公式的分离、替换与幂集。与 `ZFLift`{.Agda} 一样，它不带参数。
<!--ja-->
**定義** (`BasicLift`{.Agda}) 基本モデルの持ち上げは、任意の論理式による分出、置換、冪集合を与える。`ZFLift`{.Agda} と同じく、パラメータをとらない。
<!--/-->

```agda
record BasicLift : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    hasSeparation  : Separation
    hasReplacement : Replacement
    hasPower       : PowerSet
```

<!--en-->
**Construction** (`assembleBasic`{.Agda}) A basic model and its lift form a model of ZF in the same way: from the fields of the basic model except `hasSeparationΔ₀`{.Agda}, and from those of the lift.
<!--zh-->
**构造** (`assembleBasic`{.Agda}) 基本模型与它的提升以同样的方式合成 ZF 的模型：取基本模型中除 `hasSeparationΔ₀`{.Agda} 以外的字段，以及提升的字段。
<!--ja-->
**構成** (`assembleBasic`{.Agda}) 基本モデルとその持ち上げも、同じやり方で ZF のモデルになる。`hasSeparationΔ₀`{.Agda} を除いた基本モデルのフィールドと、持ち上げのフィールドからとる。
<!--/-->

```agda
assembleBasic : isBasicModel → BasicLift → isZFModel
assembleBasic zb lf = record { isBasicModel zb hiding ( hasSeparationΔ₀ ) ; BasicLift lf }
```

<!--en-->
## Recap

A model of ZF is a structure, read through a family of truth-value objects, together with a proof of each axiom. Each axiom is stated once as a named type; since it uses only the operations of the truth-value objects, one statement serves the stable reading and the strong form alike. Most axioms say that a class has exactly one realizer. Extensionality makes realizers unique, and the description operator reads the realizer off as a set, so each such axiom becomes an operation of a model whose specification is a projection. Separation and replacement range over formulas of the object language; replacement assumes functionality as a truth value and gives its image as data. Foundation is the sheafified well-foundedness of membership, and infinity fixes a sequence of numerals by conditions on membership. Choice extends a model of ZF to a model of ZFC and asserts its choice sets only as a truth value. Weak models and basic models, with their lifts, split the same named axioms by the assumptions they need, and each split assembles into a model of ZF.

No structure has yet been shown to be a model of ZF.
<!--zh-->
## 小结

ZF 的模型是一个经一族真值对象来读的结构，连同每条公理的证明。每条公理都作为具名类型只陈述一次；由于它只用到真值对象的运算，同一个陈述既适用于稳定读法，也适用于强形式。大多数公理说某个类恰有一个实现者。外延公理使实现者唯一，摹状词算子把实现者作为集合读出，于是每条这样的公理都成为模型的一个运算，其规格是一次投影。分离与替换遍历对象语言的公式；替换把函数性前提作为真值，而把像作为数据给出。基础公理是成员关系的层化良基性，无穷公理用成员关系上的条件确定数码序列。选择公理把 ZF 的模型扩展为 ZFC 的模型，并且只以真值断言选择集存在。弱模型与基本模型连同它们的提升，按所需的假设拆分同样的具名公理，每种拆分都能合成 ZF 的模型。

目前还没有证明任何结构是 ZF 的模型。
<!--ja-->
## まとめ

ZF のモデルとは、一族の真理値対象を通して読む構造と、各公理の証明との組である。各公理は名前つきの型として一度だけ述べられ、真理値対象の演算しか使わないので、同じ言明が安定な読み方にも強い形にも使える。公理の多くは、あるクラスがちょうど一つの実現者をもつことを述べる。外延性が実現者を一意にし、確定記述の演算子が実現者を集合として読み出すので、そのような公理はどれも、仕様が射影であるモデルの演算になる。分出と置換は対象言語の論理式にわたり、置換は関数性を真理値として仮定し、像をデータとして与える。基礎の公理は所属の層化された整礎性であり、無限公理は所属についての条件で数項の列を定める。選択公理は ZF のモデルを ZFC のモデルに拡張し、選択集合の存在を真理値として主張するだけである。弱いモデルと基本モデルはその持ち上げとともに、同じ名前つきの公理を必要な仮定に従って分け、どちらの分割も ZF のモデルに組み上がる。

どの構造についても、ZF のモデルであることはまだ示されていない。
<!--/-->
