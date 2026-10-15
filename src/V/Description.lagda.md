```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module V.Description where
```

<!--en-->
# The description principle
<!--zh-->
# 描述原理
<!--ja-->
# 記述原理
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; Ω♯; Ω♯⁺; ⟨_⟩♯; isSheaf; isNull; stable→null; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯
        ; absurd♯; extract; ∥∥♯→¬¬; module Connectives )
open import Base.InternalClassical
  using ( hasSize; null→stable; null→stableˢ; Stable≡; Extraction; isSheaf↔Extraction; byCasesˢ; ∃̄[∶]-syntax )
open import Base.Resizing
  using ( NullResizing; StableResizing; NullResizing↔SheafLift; Separated; Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; stableTruth; Extracts; module TruthView )
open import V.Hierarchy
  using ( V♯; sett; trunc; Path♯; nullPath; locallySmall; isProp∈ᵗ; ∈-smallNull; isSheafV♯ )
import V.Presentation
import V.Ordinal
import V.Ordinal.Linear
```

<!--en-->
The cumulative hierarchy `V♯`{.Agda} lives at level `ℓ-suc ℓ`{.Agda}, and its gluing constructor glues a family of sets along any irrefutable proposition of level `ℓ`{.Agda}. The stable reading, the logic in which the book states set theory, takes truth values at the level of the sets themselves, in `Ω♯ (ℓ-suc ℓ)`{.Agda}, where classical logic holds at no cost. This chapter reads the hierarchy in that logic and asks what the reading costs. Logic and the atomic truth values cost nothing. Membership and equality of sets have small copies, so they are stable propositions at level `ℓ-suc ℓ`{.Agda}. Existence is different. A set that is described uniquely up to double negation is a solution of a predicate whose solutions form a proposition of level `ℓ-suc ℓ`{.Agda}, and the hierarchy has no constructor that glues along propositions of that level. The [description principle]{.term-intro #description-principle} assumes exactly this gluing: the hierarchy is a sheaf one level up. The chapter states the principle, shows that it is equivalent to obtaining every uniquely described set as data, and places it between two resizing principles: null resizing implies it, and it implies stable resizing. Its first application is to ordinals: a least ordinal is unique, so a stable property of ordinals that is satisfied up to double negation has its least ordinal as data. The book assumes this principle, together with Ω♯-resizing; null resizing is not assumed, and stable resizing is obtained from the principle wherever it is used. The chapter has no parameters; its definitions fix a universe level `ℓ`{.Agda} where they need one, and its last section, on least ordinals, is a module that also takes an instance of Ω♯-resizing.
<!--zh-->
累积层级 `V♯`{.Agda} 位于等级 `ℓ-suc ℓ`{.Agda}，它的粘合构造子沿等级 `ℓ`{.Agda} 上任意不可反驳命题粘合一族集合。稳定读法是本书陈述集合论所用的逻辑，它把真值取在集合本身所在的等级，即 `Ω♯ (ℓ-suc ℓ)`{.Agda} 中，在那里经典逻辑无需代价地成立。本章在这种逻辑中阅读累积层级，并追问这种读法的代价。逻辑与原子真值不花任何代价。集合之间的成员关系与相等都有小副本，所以它们是等级 `ℓ-suc ℓ`{.Agda} 上的稳定命题。存在则不同。在双重否定意义下被唯一刻画的集合，是某个谓词的解，而这个谓词的解构成等级 `ℓ-suc ℓ`{.Agda} 上的命题；累积层级没有沿该等级的命题粘合的构造子。[描述原理]{.term-intro #description-principle}所假设的正是这种粘合：累积层级是高一级的层。本章陈述这条原理，证明它等价于把每个被唯一刻画的集合作为数据给出，并把它放在两条降级原理之间：零化命题降级蕴涵它，它又蕴涵稳定命题降级。它的第一个应用在序数上：最小序数是唯一的，所以在双重否定意义下被满足的序数稳定性质，其最小序数作为数据存在。本书假设这条原理以及 Ω♯ 降级；零化命题降级不被假设，稳定命题降级则在用到之处由这条原理推出。本章没有参数；各定义在需要时自己固定宇宙等级 `ℓ`{.Agda}，而关于最小序数的最后一节是一个还以 Ω♯ 降级的实例为参数的模块。
<!--ja-->
累積階層 `V♯`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} にあり、その貼り合わせの構成子は、レベル `ℓ`{.Agda} の任意の反論不能な命題に沿って集合の族を貼り合わせる。安定な読み方は、本書が集合論を述べる論理であり、真理値を集合そのもののレベル、すなわち `Ω♯ (ℓ-suc ℓ)`{.Agda} にとり、そこでは古典論理が代価なしに成り立つ。本章はその論理で累積階層を読み、その読み方の代価を問う。論理と原子的な真理値には代価がない。集合の帰属と等しさは小さな複製をもつので、レベル `ℓ-suc ℓ`{.Agda} の安定な命題である。存在は事情が異なる。二重否定の意味で一意に記述される集合は、ある述語の解であり、その述語の解はレベル `ℓ-suc ℓ`{.Agda} の命題をなす。累積階層には、そのレベルの命題に沿って貼り合わせる構成子がない。[記述原理]{.term-intro #description-principle}が仮定するのは、まさにこの貼り合わせ、すなわち累積階層が一つ上のレベルの層であることである。本章はこの原理を述べ、それが一意に記述されるすべての集合をデータとして得ることと同値であることを示し、二つのリサイズ原理の間に位置づける。零化命題リサイズはそれを導き、それは安定命題リサイズを導く。その最初の応用は順序数である。最小の順序数は一意なので、二重否定の意味で満たされる順序数の安定な性質は、その最小の順序数をデータとしてもつ。本書はこの原理と Ω♯ リサイズを仮定する。零化命題リサイズは仮定せず、安定命題リサイズは使う場所でこの原理から得る。本章はパラメータをもたない。各定義は必要なところで宇宙レベル `ℓ`{.Agda} を固定し、最小の順序数についての最後の節は、Ω♯ リサイズの実例も引数にとるモジュールである。
<!--/-->

<!--en-->
## Stable identity

Two sets that are not unequal are equal. The proof needs no assumption: the type of paths between two sets is a null proposition (`nullPath`{.Agda}), and it has a small copy, the bisimulation of the hierarchy chapter (`locallySmall`{.Agda}). A null proposition with a small copy is stable.
<!--zh-->
## 稳定的相等

不是不相等的两个集合相等。证明不需要任何假设：两个集合之间的路径类型是零化命题 (`nullPath`{.Agda})，它还有小副本，即累积层级一章中的互模拟 (`locallySmall`{.Agda})。有小副本的零化命题是稳定的。
<!--ja-->
## 安定な相等

等しくないことのない二つの集合は等しい。証明に仮定は要らない。二つの集合の間のパスの型は零化命題であり (`nullPath`{.Agda})、累積階層の章の双模倣という小さな複製をもつ (`locallySmall`{.Agda})。小さな複製をもつ零化命題は安定である。
<!--/-->

<!--en-->
**Lemma** (`stable≡V♯`{.Agda}) The hierarchy has stable identity at every level. This is `null→stableˢ`{.Agda} of the chapter on internal logic, applied to the path type with its small copy and its nullness.
<!--zh-->
**引理** (`stable≡V♯`{.Agda}) 在每个等级上，累积层级都有稳定的相等。这就是内部逻辑一章的 `null→stableˢ`{.Agda}，作用于路径类型、它的小副本与它的零化性。
<!--ja-->
**補題** (`stable≡V♯`{.Agda}) どのレベルでも、累積階層は安定な相等をもつ。これは内部論理の章の `null→stableˢ`{.Agda} を、パスの型とその小さな複製と零化性に適用したものである。
<!--/-->

```agda
stable≡V♯ : ∀ {ℓ} → Stable≡ (V♯ {ℓ})
stable≡V♯ x y = null→stableˢ (Path♯ x y) (locallySmall x y) (nullPath x y)
```

<!--en-->
## The stable structure

The hierarchy chapter made `V♯`{.Agda} a structure `𝒮̃ᵥ`{.Agda} whose truth values are the null propositions one level up, tested at level `ℓ`{.Agda}. The stable reading needs a second structure on the same carrier, with truth values in `Ω♯ (ℓ-suc ℓ)`{.Agda}. Its definitions sit in a module that fixes the level `ℓ`{.Agda}. The structure `𝒮̃ᵥ`{.Agda} gives the strong form of the same propositions, which implies the stable one. Where the two forms differ, the symbol carries the marks of the chapter on internal classical logic: a tilde for the strong form, as in `𝒮̃ᵥ`{.Agda}, and a bar for the weak form of the stable reading, as in `𝒮̄ᵥ`{.Agda}.
<!--zh-->
## 稳定结构

累积层级一章把 `V♯`{.Agda} 做成结构 `𝒮̃ᵥ`{.Agda}，其真值是在等级 `ℓ`{.Agda} 上检验的高一级零化命题。稳定读法需要同一载体上的第二个结构，其真值位于 `Ω♯ (ℓ-suc ℓ)`{.Agda}。它的定义位于一个固定等级 `ℓ`{.Agda} 的模块中。结构 `𝒮̃ᵥ`{.Agda} 给出同一批命题的强形式，强形式推出稳定的形式。两种形式不同之处，符号带有内部经典逻辑一章的标记：波浪号表示强形式，例如 `𝒮̃ᵥ`{.Agda}；横线表示稳定读法的弱形式，例如 `𝒮̄ᵥ`{.Agda}。
<!--ja-->
## 安定な構造

累積階層の章は `V♯`{.Agda} を、レベル `ℓ`{.Agda} で検査される一つ上の零化命題を真理値とする構造 `𝒮̃ᵥ`{.Agda} にした。安定な読み方には、同じ台の上の、`Ω♯ (ℓ-suc ℓ)`{.Agda} に真理値をとる第二の構造が要る。その定義はレベル `ℓ`{.Agda} を固定するモジュールに置く。構造 `𝒮̃ᵥ`{.Agda} は同じ命題の強い形を与え、強い形は安定な形を導く。二つの形が異なるところでは、記号に内部古典論理の章の印をつける。波線は強い形を表し (`𝒮̃ᵥ`{.Agda} など)、横線は安定な読み方の弱い形を表す (`𝒮̄ᵥ`{.Agda} など)。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ : Level} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Membership in the hierarchy chapter is the null proposition `x ∈ y`{.Agda} one level up, and `x ∈ᵗ y`{.Agda} is its underlying type. That type is taken from the truth-value view of the structure `V.Hierarchy.𝒮̃ᵥ`{.Agda}, which the module refers to by its full name.
<!--zh-->
在累积层级一章中，成员关系是高一级的零化命题 `x ∈ y`{.Agda}，而 `x ∈ᵗ y`{.Agda} 是它的底层类型。这个类型取自结构 `V.Hierarchy.𝒮̃ᵥ`{.Agda} 的真值视图，本模块用全名引用那个结构。
<!--ja-->
累積階層の章では、帰属は一つ上の零化命題 `x ∈ y`{.Agda} であり、`x ∈ᵗ y`{.Agda} はその基礎型である。この型は構造 `V.Hierarchy.𝒮̃ᵥ`{.Agda} の真理値の見方から取る。このモジュールはその構造を完全な名前で参照する。
<!--/-->

```agda
  open TruthView (V.Hierarchy.𝒮̃ᵥ {ℓ}) (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
**Lemma** (`stable∈`{.Agda}) Membership satisfies double-negation elimination. Its small copy `s`{.Agda}, given by `V.Hierarchy.∈-small`{.Agda} of the hierarchy chapter, is a small truth value with nullness `∈-smallNull`{.Agda}, hence stable by `null→stable`{.Agda}. A double negation of the membership becomes, through the equivalence `s .snd`{.Agda}, a double negation of the copy, and the proof of the copy goes back along the inverse.
<!--zh-->
**引理** (`stable∈`{.Agda}) 成员关系满足双重否定消除。它的小副本 `s`{.Agda} 由累积层级一章的 `V.Hierarchy.∈-small`{.Agda} 给出，是带有零化性 `∈-smallNull`{.Agda} 的小真值，因而由 `null→stable`{.Agda} 是稳定的。成员关系的双重否定经等价 `s .snd`{.Agda} 变为副本的双重否定，副本的证明再沿逆映射回到成员关系。
<!--ja-->
**補題** (`stable∈`{.Agda}) 帰属は二重否定除去を満たす。累積階層の章の `V.Hierarchy.∈-small`{.Agda} が与えるその小さな複製 `s`{.Agda} は、零化性 `∈-smallNull`{.Agda} をもつ小さな真理値であり、`null→stable`{.Agda} により安定である。帰属の二重否定は同値 `s .snd`{.Agda} によって複製の二重否定になり、複製の証明は逆写像に沿って帰属へ戻る。
<!--/-->

```agda
  stable∈ : (x y : V♯ {ℓ}) → ((x ∈ᵗ y → ⊥₀) → ⊥₀) → x ∈ᵗ y
  stable∈ x y nn = invEq (s .snd) (null→stable (s .fst , ∈-smallNull x y) λ k → nn λ m → k (equivFun (s .snd) m))
    where
    s : hasSize ℓ (x ∈ᵗ y , isProp∈ᵗ x y)
    s = V.Hierarchy.∈-small x y
```

<!--en-->
**Construction** (`_≈_`{.Agda} `_∈_`{.Agda}) The stable atoms of the hierarchy have the same underlying types as the atoms of the hierarchy chapter; only their certificate changes. A stable proposition is null at its own level (`stable→null`{.Agda}), so each atom is a truth value of `Ω♯ (ℓ-suc ℓ)`{.Agda}.

- `_≈_`{.Agda} is the path type `Path♯ x y`{.Agda}, stable by `stable≡V♯`{.Agda}.
- `_∈_`{.Agda} is the membership type `x ∈ᵗ y`{.Agda}, stable by `stable∈`{.Agda}.

Both atoms are sealed with `opaque`{.Agda} where they are defined, together with the lemmas that read them. Consumers pass through those lemmas and never unfold the atoms, so the atoms stay small terms when structures built from them are copied through module applications.
<!--zh-->
**构造** (`_≈_`{.Agda} `_∈_`{.Agda}) 累积层级的稳定原子与累积层级一章的原子有相同的底层类型，改变的只是它们的证书。稳定命题在自身等级上是零化的 (`stable→null`{.Agda})，所以每个原子都是 `Ω♯ (ℓ-suc ℓ)`{.Agda} 的真值。

- `_≈_`{.Agda} 是路径类型 `Path♯ x y`{.Agda}，由 `stable≡V♯`{.Agda} 知其稳定。
- `_∈_`{.Agda} 是成员关系类型 `x ∈ᵗ y`{.Agda}，由 `stable∈`{.Agda} 知其稳定。

两个原子都在定义处用 `opaque`{.Agda} 封住，读取它们的引理也在同一处。使用者只经由这些引理，从不展开原子，因此由原子构成的结构经模块应用复制时，原子仍是小的项。
<!--ja-->
**構成** (`_≈_`{.Agda} `_∈_`{.Agda}) 累積階層の安定な原子は、累積階層の章の原子と同じ基礎型をもつ。変わるのはその証明書だけである。安定な命題は自分のレベルで零化的である (`stable→null`{.Agda}) ので、各原子は `Ω♯ (ℓ-suc ℓ)`{.Agda} の真理値である。

- `_≈_`{.Agda} はパスの型 `Path♯ x y`{.Agda} であり、`stable≡V♯`{.Agda} により安定である。
- `_∈_`{.Agda} は帰属の型 `x ∈ᵗ y`{.Agda} であり、`stable∈`{.Agda} により安定である。

二つの原子は、それを読む補題とともに、定義の場所で `opaque`{.Agda} によって封じられる。使用者はこれらの補題を通るだけで原子を展開しないので、原子から作った構造がモジュールの適用を通して複製されても、原子は小さな項のままである。
<!--/-->

```agda
  infix 20 _≈_ _∈_
  opaque
    _≈_ _∈_ : V♯ {ℓ} → V♯ {ℓ} → Ω♯ (ℓ-suc ℓ)
    x ≈ y = Path♯ x y , stable→null (ℓ-suc ℓ) (Path♯ x y) (stable≡V♯ x y)
    x ∈ y = (x ∈ᵗ y , isProp∈ᵗ x y) , stable→null (ℓ-suc ℓ) (x ∈ᵗ y , isProp∈ᵗ x y) (stable∈ x y)
```

<!--en-->
**Construction** (`≈→`{.Agda} `≈←`{.Agda}) Inside the seal, a stable equality is a path and conversely.

- `≈→`{.Agda} reads a path off a stable equality.
- `≈←`{.Agda} turns a path into a stable equality.
<!--zh-->
**构造** (`≈→`{.Agda} `≈←`{.Agda}) 在封装内部，稳定的相等就是路径，反之亦然。

- `≈→`{.Agda} 从稳定的相等读出路径。
- `≈←`{.Agda} 把路径变成稳定的相等。
<!--ja-->
**構成** (`≈→`{.Agda} `≈←`{.Agda}) 封印の内側では、安定な相等はパスであり、逆も成り立つ。

- `≈→`{.Agda} は安定な相等からパスを読み取る。
- `≈←`{.Agda} はパスを安定な相等に変える。
<!--/-->

```agda
    ≈→ : {x y : V♯ {ℓ}} → ⟨ x ≈ y ⟩♯ → x ≡ y
    ≈→ p = p
    ≈← : {x y : V♯ {ℓ}} → x ≡ y → ⟨ x ≈ y ⟩♯
    ≈← p = p
```

<!--en-->
**Construction** (`∈→`{.Agda} `∈←`{.Agda}) In the same way, a stable membership is a membership of the hierarchy chapter and conversely.

- `∈→`{.Agda} reads a membership `x ∈ᵗ y`{.Agda} off a stable membership.
- `∈←`{.Agda} turns a membership into a stable membership.
<!--zh-->
**构造** (`∈→`{.Agda} `∈←`{.Agda}) 同样，稳定的成员关系就是累积层级一章的成员关系，反之亦然。

- `∈→`{.Agda} 从稳定的成员关系读出成员关系 `x ∈ᵗ y`{.Agda}。
- `∈←`{.Agda} 把成员关系变成稳定的成员关系。
<!--ja-->
**構成** (`∈→`{.Agda} `∈←`{.Agda}) 同様に、安定な帰属は累積階層の章の帰属であり、逆も成り立つ。

- `∈→`{.Agda} は安定な帰属から帰属 `x ∈ᵗ y`{.Agda} を読み取る。
- `∈←`{.Agda} は帰属を安定な帰属に変える。
<!--/-->

```agda
    ∈→ : {x y : V♯ {ℓ}} → ⟨ x ∈ y ⟩♯ → x ∈ᵗ y
    ∈→ m = m
    ∈← : {x y : V♯ {ℓ}} → x ∈ᵗ y → ⟨ x ∈ y ⟩♯
    ∈← m = m
```

<!--en-->
**Construction** (`stable∈-small`{.Agda}) Stable membership has a small copy, the copy `V.Hierarchy.∈-small`{.Agda} of its underlying type.
<!--zh-->
**构造** (`stable∈-small`{.Agda}) 稳定的成员关系有小副本，就是其底层类型的副本 `V.Hierarchy.∈-small`{.Agda}。
<!--ja-->
**構成** (`stable∈-small`{.Agda}) 安定な帰属は小さな複製をもち、それは基礎型の複製 `V.Hierarchy.∈-small`{.Agda} である。
<!--/-->

```agda
    stable∈-small : (x y : V♯ {ℓ}) → hasSize ℓ ((x ∈ y) .fst)
    stable∈-small = V.Hierarchy.∈-small
```

<!--en-->
**Construction** (`𝒮̄ᵥ`{.Agda}) The stable structure of the hierarchy has carrier `V♯`{.Agda}, a set by `trunc`{.Agda}, and the two stable atoms as its relations.
<!--zh-->
**构造** (`𝒮̄ᵥ`{.Agda}) 累积层级的稳定结构以 `V♯`{.Agda} 为载体 (由 `trunc`{.Agda} 知其为集合)，以两个稳定原子为关系。
<!--ja-->
**構成** (`𝒮̄ᵥ`{.Agda}) 累積階層の安定な構造は、`V♯`{.Agda} を台とし (`trunc`{.Agda} により集合である)、二つの安定な原子を関係とする。
<!--/-->

```agda
  𝒮̄ᵥ : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))
  𝒮̄ᵥ = record { S = V♯ ; isSetS = trunc ; _≈ˢ_ = _≈_ ; _∈ˢ_ = _∈_ }
```

</div>
</details>

<!--en-->
## The principle

Unbounded existence is another matter. Let `φ`{.Agda} be a predicate on sets with values in `Ω♯ (ℓ-suc ℓ)`{.Agda} whose solutions are unique, and suppose that a solution exists in the stable reading, that is, its existence is irrefutable. The solutions form a proposition at level `ℓ-suc ℓ`{.Agda}, and to obtain the solution as data one would glue, along that proposition, the family that sends each solution to its set. The gluing constructor of `V♯`{.Agda} glues only along propositions of level `ℓ`{.Agda}, which is why `V♯`{.Agda} is a sheaf at level `ℓ`{.Agda} for free (`isSheafV♯`{.Agda}). A constructor that glued along every proposition of level `ℓ-suc ℓ`{.Agda} would quantify over `hProp (ℓ-suc ℓ)`{.Agda}, a type at level `ℓ-suc (ℓ-suc ℓ)`{.Agda}, so the inductive type would move up one universe, and the same question would recur one level higher. The property is therefore assumed, not constructed.

**Definition** (`Description`{.Agda}) The description principle at level `ℓ`{.Agda} says that the hierarchy is a sheaf one level up: a sheaf for the irrefutable propositions of its own level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
## 原理

无界的存在是另一回事。设 `φ`{.Agda} 是集合上取值于 `Ω♯ (ℓ-suc ℓ)`{.Agda} 的谓词，它的解唯一，并设在稳定读法中有解，即它的存在不可反驳。这些解构成等级 `ℓ-suc ℓ`{.Agda} 上的命题；要把解作为数据取出，就要沿这个命题粘合「把每个解送到它的集合」的族。`V♯`{.Agda} 的粘合构造子只沿等级 `ℓ`{.Agda} 的命题粘合，这正是 `V♯`{.Agda} 无需代价地成为等级 `ℓ`{.Agda} 上的[层]{.term-ref #sheaf}的原因 (`isSheafV♯`{.Agda})。若有构造子沿等级 `ℓ-suc ℓ`{.Agda} 的每个命题粘合，它就要对位于等级 `ℓ-suc (ℓ-suc ℓ)`{.Agda} 的类型 `hProp (ℓ-suc ℓ)`{.Agda} 量化，于是这个归纳类型要上移一个宇宙，同样的问题又在高一级处出现。因此这个性质是假设的，而不是构造的。

**定义** (`Description`{.Agda}) 等级 `ℓ`{.Agda} 上的描述原理说：累积层级是高一级的层，即相对于其自身等级 `ℓ-suc ℓ`{.Agda} 上的不可反驳命题是[层]{.term-ref #sheaf}。
<!--ja-->
## 原理

有界でない存在は別の問題である。`φ`{.Agda} を、集合上の `Ω♯ (ℓ-suc ℓ)`{.Agda} に値をとる述語で、解が一意であるものとし、安定な読み方で解が存在する、すなわちその存在が反論不能であるとする。解はレベル `ℓ-suc ℓ`{.Agda} の命題をなし、解をデータとして得るには、各解をその集合に送る族をその命題に沿って貼り合わせればよい。`V♯`{.Agda} の貼り合わせの構成子はレベル `ℓ`{.Agda} の命題に沿ってしか貼り合わせない。だからこそ `V♯`{.Agda} はレベル `ℓ`{.Agda} で無償に層である (`isSheafV♯`{.Agda})。レベル `ℓ-suc ℓ`{.Agda} のすべての命題に沿って貼り合わせる構成子は、レベル `ℓ-suc (ℓ-suc ℓ)`{.Agda} の型 `hProp (ℓ-suc ℓ)`{.Agda} にわたって量化することになり、帰納型は一つ上の宇宙へ移り、同じ問いが一つ上のレベルで繰り返される。したがってこの性質は構成されるのではなく仮定される。

**定義** (`Description`{.Agda}) レベル `ℓ`{.Agda} の記述原理は、累積階層が一つ上のレベルの層である、すなわち自分のレベル `ℓ-suc ℓ`{.Agda} の反論不能な命題に関して層であることを述べる。
<!--/-->

```agda
Description : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
Description ℓ = isSheaf (ℓ-suc ℓ) (V♯ {ℓ})
```

<!--en-->
**Theorem** (`Description↔Extraction`{.Agda}) The description principle holds exactly when the hierarchy satisfies the extraction principle: every unique predicate whose solution exists in the stable reading has a solution as data. The chapter on internal logic proved this equivalence for every set with stable identity (`isSheaf↔Extraction`{.Agda}); the hierarchy is a set by `trunc`{.Agda} and has stable identity by `stable≡V♯`{.Agda}.
<!--zh-->
**定理** (`Description↔Extraction`{.Agda}) 描述原理成立，恰好当累积层级满足提取原理：每个在稳定读法中有解的唯一谓词都有作为数据的解。内部逻辑一章对每个有稳定相等的集合证明了这个等价 (`isSheaf↔Extraction`{.Agda})；累积层级由 `trunc`{.Agda} 是集合，并由 `stable≡V♯`{.Agda} 有稳定的相等。
<!--ja-->
**定理** (`Description↔Extraction`{.Agda}) 記述原理が成り立つのは、累積階層が抽出原理を満たすとき、すなわち安定な読み方で解が存在する一意な述語がすべてデータとしての解をもつとき、ちょうどそのときである。内部論理の章は、安定な相等をもつすべての集合についてこの同値を証明した (`isSheaf↔Extraction`{.Agda})。累積階層は `trunc`{.Agda} により集合であり、`stable≡V♯`{.Agda} により安定な相等をもつ。
<!--/-->

```agda
Description↔Extraction : ∀ {ℓ} → (Description ℓ → Extraction (V♯ {ℓ})) × (Extraction (V♯ {ℓ}) → Description ℓ)
Description↔Extraction = isSheaf↔Extraction V♯ trunc stable≡V♯
```

<!--en-->
**Corollary** (`describe`{.Agda}) Under the description principle, a set described uniquely up to double negation exists as data. This is the definite description of the stable reading. In the vocabulary of the structure chapter, the stable truth values over the carrier `V♯`{.Agda} extract unique witnesses (`Extracts`{.Agda}): the two statements have the same shape, because existence in `stableTruth`{.Agda} is the double negation of a Σ type.
<!--zh-->
**推论** (`describe`{.Agda}) 在描述原理之下，在双重否定意义下被唯一刻画的集合作为数据存在。这就是稳定读法中的限定摹状词。用结构一章的词汇来说，载体 `V♯`{.Agda} 上的稳定真值能提取唯一的见证 (`Extracts`{.Agda})：两个陈述形状相同，因为 `stableTruth`{.Agda} 中的存在是 Σ 类型的双重否定。
<!--ja-->
**系** (`describe`{.Agda}) 記述原理のもとでは、二重否定の意味で一意に記述される集合はデータとして存在する。これが安定な読み方における確定記述である。構造の章の語彙でいえば、台 `V♯`{.Agda} の上の安定な真理値は一意な証人を取り出す (`Extracts`{.Agda})。`stableTruth`{.Agda} における存在は Σ 型の二重否定なので、二つの言明は同じ形をしている。
<!--/-->

```agda
describe : ∀ {ℓ} → Description ℓ → Extracts (stableTruth (V♯ {ℓ}))
describe ds = Description↔Extraction .fst ds
```

<!--en-->
## Between two resizing principles

The description principle is not a resizing principle: it speaks about one carrier, not about a universe of propositions. It nevertheless sits between two of them. The book assumes the principle itself rather than null resizing, since only the hierarchy has to be a sheaf one level up, and it derives stable resizing from the principle.

**Theorem** (`NullResizing→Description`{.Agda}) Null resizing implies the description principle. Under null resizing, every set with stable identity that is a sheaf at level `ℓ`{.Agda} is a sheaf one level up (`NullResizing↔SheafLift`{.Agda}). The hierarchy is such a set, a sheaf at level `ℓ`{.Agda} by `isSheafV♯`{.Agda}.
<!--zh-->
## 两条降级原理之间

描述原理不是降级原理：它谈论的是一个载体，而不是命题的宇宙。尽管如此，它位于两条降级原理之间。本书假设的是这条原理本身，而不是零化命题降级，因为只有累积层级需要是高一级的层；稳定命题降级则由这条原理推出。

**定理** (`NullResizing→Description`{.Agda}) 零化命题降级蕴涵描述原理。在零化命题降级之下，每个有稳定相等、且在等级 `ℓ`{.Agda} 上是[层]{.term-ref #sheaf}的集合，都是高一级的层 (`NullResizing↔SheafLift`{.Agda})。累积层级就是这样的集合，它由 `isSheafV♯`{.Agda} 是等级 `ℓ`{.Agda} 上的[层]{.term-ref #sheaf}。
<!--ja-->
## 二つのリサイズ原理の間

記述原理はリサイズ原理ではない。それが語るのは命題の宇宙ではなく一つの台である。それでも記述原理は二つのリサイズ原理の間にある。本書が仮定するのは零化命題リサイズではなくこの原理そのものである。一つ上のレベルの層である必要があるのは累積階層だけだからである。安定命題リサイズはこの原理から導く。

**定理** (`NullResizing→Description`{.Agda}) 零化命題リサイズは記述原理を導く。零化命題リサイズのもとでは、安定な相等をもち、レベル `ℓ`{.Agda} で層である集合はどれも一つ上のレベルの層である (`NullResizing↔SheafLift`{.Agda})。累積階層はそのような集合であり、`isSheafV♯`{.Agda} によりレベル `ℓ`{.Agda} で層である。
<!--/-->

```agda
NullResizing→Description : ∀ {ℓ} → NullResizing ℓ → Description ℓ
NullResizing→Description nr = NullResizing↔SheafLift .fst nr V♯ trunc isSheafV♯ stable≡V♯
```

<!--en-->
**Theorem** (`Description→StableResizing`{.Agda}) The description principle implies stable resizing. The lemma `Separated`{.Agda} of the chapter on resizing gives stable resizing from a sheaf one level up with two points that a small predicate separates. Here the sheaf is the hierarchy, the two points are `one`{.Agda}, the set `{∅}`{.Agda}, and the empty set `∅`{.Agda}, and the predicate is the small copy of the stable membership of `∅`{.Agda}.
<!--zh-->
**定理** (`Description→StableResizing`{.Agda}) 描述原理蕴涵稳定命题降级。降级一章的引理 `Separated`{.Agda} 由一个高一级的层及其上被某个小谓词分开的两个点，给出稳定命题降级。这里的层是累积层级，两个点是 `one`{.Agda} (即集合 `{∅}`{.Agda}) 与空集 `∅`{.Agda}，谓词是 `∅`{.Agda} 的稳定成员关系的小副本。
<!--ja-->
**定理** (`Description→StableResizing`{.Agda}) 記述原理は安定命題リサイズを導く。リサイズの章の補題 `Separated`{.Agda} は、一つ上のレベルの層と、小さな述語が分ける二つの点から、安定命題リサイズを与える。ここでは層は累積階層、二つの点は `one`{.Agda}、すなわち集合 `{∅}`{.Agda} と空集合 `∅`{.Agda} であり、述語は `∅`{.Agda} の安定な帰属の小さな複製である。
<!--/-->

```agda
Description→StableResizing : ∀ {ℓ} → Description ℓ → StableResizing ℓ
Description→StableResizing {ℓ} ds = Separated V♯ ds one ∅ (λ y → stable∈-small ∅ y .fst) s₀ s₁
```

<!--en-->
The empty set is indexed by the empty type, and `one`{.Agda} by one point sent to `∅`{.Agda}.
<!--zh-->
空集以空类型为索引，`one`{.Agda} 以一个点为索引，该点被送到 `∅`{.Agda}。
<!--ja-->
空集合は空型で添字づけられ、`one`{.Agda} は `∅`{.Agda} に送られる一点で添字づけられる。
<!--/-->

```agda
  where
  ∅ one : V♯ {ℓ}
  ∅ = sett (⊥* {ℓ}) (λ ())
  one = sett (⊤* {ℓ}) (λ _ → ∅)
```

<!--en-->
The predicate holds at `one`{.Agda}: the empty set belongs to it at its only index, and `∈←`{.Agda} and the copy carry this membership to the small predicate.
<!--zh-->
谓词在 `one`{.Agda} 处成立：空集在其唯一的索引处属于它，`∈←`{.Agda} 与副本把这个成员关系带到小谓词。
<!--ja-->
述語は `one`{.Agda} で成り立つ。空集合はその唯一の添字で `one`{.Agda} に属し、`∈←`{.Agda} と複製がこの帰属を小さな述語へ運ぶ。
<!--/-->

```agda
  s₀ : ⟨ stable∈-small ∅ one .fst ⟩
  s₀ = equivFun (stable∈-small ∅ one .snd) (∈← ∣ tt* , refl ∣♯)
```

<!--en-->
The predicate fails at `∅`{.Agda}: a member of the empty set would have an index in the empty type, which `absurd♯`{.Agda} refutes under the sheaf existential.
<!--zh-->
谓词在 `∅`{.Agda} 处不成立：空集的元素将有一个位于空类型中的索引，`absurd♯`{.Agda} 在层化存在量化之下反驳它。
<!--ja-->
述語は `∅`{.Agda} では成り立たない。空集合の要素は空型の中に添字をもつことになり、`absurd♯`{.Agda} がそれを層化存在量化のもとで反駁する。
<!--/-->

```agda
  s₁ : ⟨ stable∈-small ∅ ∅ .fst ⟩ → ⊥₀
  s₁ t = absurd♯ (λ u → ⊥*-rec (u .fst)) (∈→ (invEq (stable∈-small ∅ ∅ .snd) t))
```

<!--en-->
**Corollary** (`stable-small`{.Agda}) Under the description principle, a stable proposition one level up has a small copy. A stable proposition is null at its own level (`stable→null`{.Agda}), so stable resizing applies to it. The later chapters use this form, since they establish stability by double-negation elimination.
<!--zh-->
**推论** (`stable-small`{.Agda}) 在描述原理之下，高一级的稳定命题有小副本。稳定命题在自身等级上是零化的 (`stable→null`{.Agda})，所以稳定命题降级适用于它。后面各章通过双重否定消除来确立稳定性，所以使用这个形式。
<!--ja-->
**系** (`stable-small`{.Agda}) 記述原理のもとで、一つ上のレベルの安定な命題は小さな複製をもつ。安定な命題は自分のレベルで零化的である (`stable→null`{.Agda}) ので、安定命題リサイズが適用できる。後の章は二重否定除去によって安定性を示すので、この形を使う。
<!--/-->

```agda
stable-small : ∀ {ℓ} → Description ℓ → (A : hProp (ℓ-suc ℓ)) → (isIrrefutable ⟨ A ⟩ → ⟨ A ⟩) → hasSize ℓ A
stable-small {ℓ} ds A sA = Description→StableResizing ds A (stable→null (ℓ-suc ℓ) A sA)
```

<!--en-->
## Least ordinals

Definite descriptions find their first use with ordinals. A property of ordinals is often known to hold only as a sheaf existential, or only up to double negation, and neither can be opened to produce data. A least ordinal removes this obstacle, because it is unique. A property of ordinals with null values and small copies that some ordinal satisfies is satisfied by a least ordinal, and uniqueness lets the definite description `extract`{.Agda} at level `ℓ`{.Agda} recover it as data, with no assumption. A stable property satisfied only up to double negation has a least ordinal as well, but recovering it is a definite description one level up, which is what the description principle provides (`describeLeastOrd`{.Agda}). The [constructible hierarchy]{.term-ref #constructible-hierarchy} uses both: the first gives each constructible set the least [stage]{.term-ref #stage} that contains it, and the second gives the least [stages]{.term-ref #stage} that arguments over the whole constructible universe need.
<!--zh-->
## 最小序数

限定摹状词首先用在序数上。序数的某个性质往往只以层化存在量化的方式成立，或者只在双重否定的意义下成立，二者都不能被打开以产生数据。最小序数消除了这一障碍，因为它是唯一的。取值于零化命题、有小副本、且被某个序数满足的序数性质，必有一个满足它的最小序数；唯一性使等级 `ℓ`{.Agda} 上的限定摹状词 `extract`{.Agda} 无需任何假设就能把它作为数据取回。只在双重否定意义下被满足的稳定性质同样有最小序数，但取回它是高一级的限定摹状词，这正是描述原理所提供的 (`describeLeastOrd`{.Agda})。[可构造层级]{.term-ref #constructible-hierarchy}两者都要用：前者给每个可构造集合指定包含它的最小[层]{.term-ref #stage}，后者给出关于整个可构造宇宙的论证所需的最小[层]{.term-ref #stage}。
<!--ja-->
## 最小の順序数

確定記述がまず使われるのは順序数である。順序数の性質は、層化存在量化としてしか、あるいは二重否定の意味でしか成り立つことが分からない場合が多く、どちらからもデータを取り出すことはできない。最小の順序数は一意なので、この障害を取り除く。零化命題に値をとり小さな複製をもつ順序数の性質は、ある順序数がそれを満たすなら、それを満たす最小の順序数をもち、一意性によって、レベル `ℓ`{.Agda} の確定記述 `extract`{.Agda} が仮定なしにそれをデータとして取り戻す。二重否定の意味でしか満たされない安定な性質も最小の順序数をもつが、それを取り戻すのは一つ上のレベルの確定記述であり、それこそ記述原理が与えるものである (`describeLeastOrd`{.Agda})。[構成可能階層]{.term-ref #constructible-hierarchy}は両方を使う。前者は各構成可能集合にそれを含む最小の[段階]{.term-ref #stage}を与え、後者は構成可能宇宙全体にわたる議論が必要とする最小の[段階]{.term-ref #stage}を与える。
<!--/-->

<!--en-->
The section is a module `LeastOrdinal`{.Agda} with a universe level `ℓ`{.Agda} and an instance `Ω♯r`{.Agda} of Ω♯-resizing as parameters. The search for a least ordinal compares ordinals by trichotomy and bounds existentials by the members of a set, and both rest on the presentations of sets, which Ω♯-resizing provides. The description principle is an explicit argument of the one theorem that needs it.
<!--zh-->
本节是一个模块 `LeastOrdinal`{.Agda}，以宇宙等级 `ℓ`{.Agda} 与 Ω♯ 降级的实例 `Ω♯r`{.Agda} 为参数。寻找最小序数时要用三分律比较序数，并以集合的成员为界作存在量化，二者都依赖于由 Ω♯ 降级提供的集合的呈现。描述原理是唯一需要它的那条定理的显式参数。
<!--ja-->
この節は、宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズの実例 `Ω♯r`{.Agda} を引数にとるモジュール `LeastOrdinal`{.Agda} である。最小の順序数の探索は、順序数を三分律で比べ、存在量化を集合の成員で上界づける。どちらも Ω♯ リサイズが与える集合の提示に依存する。記述原理は、それを必要とする唯一の定理の明示的な引数である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module LeastOrdinal {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module uses the hierarchy at level `ℓ`{.Agda} with its structure `𝒮̃ᵥ`{.Agda}, together with separation `sep`{.Agda} and induction `∈-induction`{.Agda} along membership. From the chapters on ordinals it takes the ordinal predicate with its closure facts and the comparison `ord-tri`{.Agda}, and from the presentations the small copies `∃∈-small`{.Agda} of bounded existentials.
<!--zh-->
本模块使用等级 `ℓ`{.Agda} 上的累积层级及其结构 `𝒮̃ᵥ`{.Agda}，以及分离 `sep`{.Agda} 与沿成员关系的归纳 `∈-induction`{.Agda}。它从关于序数的各章取来序数谓词及其封闭性事实与比较 `ord-tri`{.Agda}，从呈现一章取来有界存在量化的小副本 `∃∈-small`{.Agda}。
<!--ja-->
このモジュールは、レベル `ℓ`{.Agda} の累積階層とその構造 `𝒮̃ᵥ`{.Agda}、分離 `sep`{.Agda}、帰属関係に沿った帰納法 `∈-induction`{.Agda} を使う。順序数の章からは順序数の述語とその閉性、比較 `ord-tri`{.Agda} を取り、提示の章からは有界な存在量化の小さな複製 `∃∈-small`{.Agda} を取る。
<!--/-->

```agda
  open V.Hierarchy {ℓ} using ( 𝒮̃ᵥ; sep; ∈-induction )
  open V.Presentation {ℓ} Ω♯r using ( ∃∈-small )
  open V.Ordinal {ℓ} Ω♯r using ( IsOrd; IsOrdₚ; isPropIsOrd; nullIsOrd; mem-ord )
  open V.Ordinal.Linear {ℓ} Ω♯r using ( Tri; ord-tri )
```

<!--en-->
As in the chapters on ordinals, we open the structure `𝒮̃ᵥ`{.Agda}, write `x ∈ᵗ y`{.Agda} for the membership type, and decide propositions with small copies by `byCasesˢ`{.Agda}. A small copy of the property is therefore a hypothesis of the existence theorems below; membership has one with no assumption, so membership of a fixed set in a set built from the ordinal is such a property, as membership in a [stage]{.term-ref #stage} of the [constructible hierarchy]{.term-ref #constructible-hierarchy} will be. For an unbounded property the copies are not available; there the description principle supplies the least ordinal directly, provided the property is stable (`describeLeastOrd`{.Agda}).
<!--zh-->
与关于序数的各章一样，我们打开结构 `𝒮̃ᵥ`{.Agda}，用 `x ∈ᵗ y`{.Agda} 表示成员关系的类型，并用 `byCasesˢ`{.Agda} 判定有小副本的命题。因此性质的小副本是下面存在性定理的前提；成员关系无需任何假设就有小副本，所以一个固定集合属于由序数构造的集合，就是这样的性质；属于[可构造层级]{.term-ref #constructible-hierarchy}的某一[层]{.term-ref #stage}将是一例。对无界的性质没有这样的副本；只要性质是稳定的，描述原理就直接提供最小序数 (`describeLeastOrd`{.Agda})。
<!--ja-->
順序数の章と同様に、構造 `𝒮̃ᵥ`{.Agda} を開き、帰属の型を `x ∈ᵗ y`{.Agda} と書き、小さな複製をもつ命題を `byCasesˢ`{.Agda} で判定する。したがって性質の小さな複製は、以下の存在定理の仮定である。帰属は仮定なしに複製をもつので、固定した集合が順序数から作られる集合に属することはそのような性質であり、[構成可能階層]{.term-ref #constructible-hierarchy}の[段階]{.term-ref #stage}への所属がその例になる。有界でない性質にはそのような複製がない。そこでは、性質が安定でありさえすれば、記述原理が最小の順序数を直接与える (`describeLeastOrd`{.Agda})。
<!--/-->

```agda
  open ZFStructure 𝒮̃ᵥ
  open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
**Lemma** (`stableIsOrd`{.Agda}) Being an ordinal is stable. Both components conclude a membership, and membership is stable by `stable∈`{.Agda}; a double negation of the ordinal property gives a double negation of each such membership.
<!--zh-->
**引理** (`stableIsOrd`{.Agda}) 是序数这一性质是稳定的。两个分量的结论都是成员关系，而成员关系由 `stable∈`{.Agda} 是稳定的；序数性质的双重否定给出每个这样的成员关系的双重否定。
<!--ja-->
**補題** (`stableIsOrd`{.Agda}) 順序数であることは安定である。二つの成分の結論はどちらも帰属であり、帰属は `stable∈`{.Agda} により安定である。順序数であることの二重否定から、そのような帰属のそれぞれの二重否定が得られる。
<!--/-->

```agda
  stableIsOrd : (α : S) → ((IsOrd α → ⊥₀) → ⊥₀) → IsOrd α
  stableIsOrd α nn = (λ {x} {y} y∈x x∈α → stable∈ y α λ k → nn λ o → k (o .fst y∈x x∈α))
                   , λ x x∈α {u} {v} v∈u u∈x → stable∈ v x λ k → nn λ o → k (o .snd x x∈α v∈u u∈x)
```

<!--en-->
The module below fixes a property `P`{.Agda} of sets whose values are null propositions. An ordinal `α`{.Agda} is least for `P`{.Agda} when no ordinal element `γ`{.Agda} of `α`{.Agda} satisfies `P`{.Agda}.
<!--zh-->
下面的模块固定一个性质 `P`{.Agda}，它在集合上取值于零化命题。若 `α`{.Agda} 的任何序数元素 `γ`{.Agda} 都不满足 `P`{.Agda}，就称序数 `α`{.Agda} 对 `P`{.Agda} 是最小的。
<!--ja-->
次のモジュールは、集合上で零化命題に値をとる性質 `P`{.Agda} を固定する。`α`{.Agda} の順序数である要素 `γ`{.Agda} がどれも `P`{.Agda} を満たさないとき、順序数 `α`{.Agda} は `P`{.Agda} について最小であるという。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (P : S → Ω♯⁺ ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`isLeastOrd`{.Agda}) For a set `α`{.Agda}, the type `isLeastOrd α`{.Agda} says that every ordinal `γ`{.Agda} satisfying `P`{.Agda} fails to belong to `α`{.Agda}.
<!--zh-->
**定义** (`isLeastOrd`{.Agda}) 对集合 `α`{.Agda}，类型 `isLeastOrd α`{.Agda} 说：每个满足 `P`{.Agda} 的序数 `γ`{.Agda} 都不属于 `α`{.Agda}。
<!--ja-->
**定義** (`isLeastOrd`{.Agda}) 集合 `α`{.Agda} について、型 `isLeastOrd α`{.Agda} は、`P`{.Agda} を満たすすべての順序数 `γ`{.Agda} が `α`{.Agda} に属さないことを述べる。
<!--/-->

```agda
    isLeastOrd : S → Type (ℓ-suc ℓ)
    isLeastOrd α = (γ : S) → IsOrd γ → ⟨ P γ ⟩♯ → γ ∈ᵗ α → ⊥₀
```

<!--en-->
**Lemma** (`isPropIsLeastOrd`{.Agda}) Being least is a proposition, since it is a function into the empty type.
<!--zh-->
**引理** (`isPropIsLeastOrd`{.Agda}) 最小性是命题，因为它是通向空类型的函数。
<!--ja-->
**補題** (`isPropIsLeastOrd`{.Agda}) 最小であることは命題である。それは空型への関数だからである。
<!--/-->

```agda
    private
      isPropIsLeastOrd : (α : S) → isProp (isLeastOrd α)
      isPropIsLeastOrd α = isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isProp⊥
```

<!--en-->
**Definition** (`Least`{.Agda}) A set `α`{.Agda} is a least witness when it is an ordinal, satisfies `P`{.Agda}, and is least. This is a proposition, being a product of propositions.
<!--zh-->
**定义** (`Least`{.Agda}) 集合 `α`{.Agda} 是最小见证，当且仅当它是序数、满足 `P`{.Agda}，并且是最小的。它是命题，因为它是若干命题的积。
<!--ja-->
**定義** (`Least`{.Agda}) 集合 `α`{.Agda} は、順序数であり、`P`{.Agda} を満たし、かつ最小であるとき、最小の証人であるという。これは命題の積なので命題である。
<!--/-->

```agda
      Least : S → hProp (ℓ-suc ℓ)
      Least α = (IsOrd α × ⟨ P α ⟩♯ × isLeastOrd α)
              , isProp× (isPropIsOrd α) (isProp× (P α .fst .snd) (isPropIsLeastOrd α))
```

<!--en-->
**Lemma** (`nullLeast`{.Agda}) The proposition `Least α`{.Agda} is null. The first two components are null by `nullIsOrd`{.Agda} and by the nullness of the values of `P`{.Agda}. The third is a negation, and a negation is null: given a family `f`{.Agda} over an irrefutable proposition `Q`{.Agda}, the function `λ q → f q γ o p m`{.Agda} refutes `Q`{.Agda}, which irrefutability excludes. Joined by the conjunction `_∧_`{.Agda} of `Connectives`{.Agda}, the three null propositions form one whose underlying proposition is `Least α`{.Agda}, and its second component is the nullness.
<!--zh-->
**引理** (`nullLeast`{.Agda}) 命题 `Least α`{.Agda} 是零化命题。前两个分量分别由 `nullIsOrd`{.Agda} 以及 `P`{.Agda} 取值的零化性知是零化命题。第三个分量是否定，而否定是零化命题：给定不可反驳命题 `Q`{.Agda} 上的族 `f`{.Agda}，函数 `λ q → f q γ o p m`{.Agda} 反驳 `Q`{.Agda}，而不可反驳性排除了这一点。用 `Connectives`{.Agda} 的合取 `_∧_`{.Agda} 把这三个零化命题连起来，得到一个底层命题为 `Least α`{.Agda} 的零化命题，它的第二分量就是零化性。
<!--ja-->
**補題** (`nullLeast`{.Agda}) 命題 `Least α`{.Agda} は零化命題である。最初の二つの成分は、`nullIsOrd`{.Agda} と `P`{.Agda} の値の零化性により零化命題である。第三の成分は否定であり、否定は零化命題である。反論不能な命題 `Q`{.Agda} 上の族 `f`{.Agda} に対し、関数 `λ q → f q γ o p m`{.Agda} は `Q`{.Agda} を反駁するが、反論不能性がそれを排除する。`Connectives`{.Agda} の連言 `_∧_`{.Agda} でこの三つの零化命題を結ぶと、基礎の命題が `Least α`{.Agda} である零化命題が得られ、その第二成分が零化性である。
<!--/-->

```agda
      nullLeast : (α : S) → isNull ℓ (Least α)
      nullLeast α = ((IsOrdₚ α , nullIsOrd α) ∧ P α
        ∧ ((isLeastOrd α , isPropIsLeastOrd α) , λ Q d f γ o p m → d λ q → f q γ o p m)) .snd
        where open Connectives {ℓ} {ℓ-suc ℓ} using ( _∧_ )
```

<!--en-->
**Definition** (`LeastOrd`{.Agda}) The type of least ordinals for `P`{.Agda} consists of the sets `α`{.Agda} together with a proof of `Least α`{.Agda}.
<!--zh-->
**定义** (`LeastOrd`{.Agda}) `P`{.Agda} 的最小序数的类型，由集合 `α`{.Agda} 连同 `Least α`{.Agda} 的证明组成。
<!--ja-->
**定義** (`LeastOrd`{.Agda}) `P`{.Agda} の最小の順序数の型は、集合 `α`{.Agda} と `Least α`{.Agda} の証明の組からなる。
<!--/-->

```agda
    LeastOrd : Type (ℓ-suc ℓ)
    LeastOrd = Σ[ α ∶ S ] ⟨ Least α ⟩
```

<!--en-->
**Lemma** (`least-unique`{.Agda}) Two least witnesses are equal.
<!--zh-->
**引理** (`least-unique`{.Agda}) 两个最小见证相等。
<!--ja-->
**補題** (`least-unique`{.Agda}) 二つの最小の証人は等しい。
<!--/-->

```agda
    least-unique : (α α' : S) → ⟨ Least α ⟩ → ⟨ Least α' ⟩ → α ≡ α'
```

<!--en-->
**Proof** The sheaf existential from `ord-tri`{.Agda} compares the two ordinals. The goal `α ≡ α'`{.Agda} is null, because the hierarchy is separated for irrefutable propositions, by `sep`{.Agda}, so `rec♯`{.Agda} lets us consider the three alternatives one at a time, in the function `decide`{.Agda}.
<!--zh-->
**证明** `ord-tri`{.Agda} 给出的层化存在量化比较这两个序数。目标 `α ≡ α'`{.Agda} 是零化命题，因为累积层级对不可反驳命题是分离的，即 `sep`{.Agda}，所以 `rec♯`{.Agda} 允许我们逐个考虑这三种情形，即函数 `decide`{.Agda}。
<!--ja-->
**証明** `ord-tri`{.Agda} が与える層化存在量化が二つの順序数を比較する。ゴール `α ≡ α'`{.Agda} は、累積階層が反論不能な命題に関して分離的、すなわち `sep`{.Agda} なので零化命題であり、`rec♯`{.Agda} により三つの場合を一つずつ考えられる。これが関数 `decide`{.Agda} である。
<!--/-->

```agda
    least-unique α α' (ordα , pα , leastα) (ordα' , pα' , leastα') =
      rec♯ ((α ≡ α') , trunc α α') (λ Q d f → sep Q d α α' f) decide (ord-tri α ordα α' ordα')
      where
```

<!--en-->
If `α ∈ᵗ α'`{.Agda}, then `α`{.Agda} is an ordinal satisfying `P`{.Agda} below `α'`{.Agda}, which contradicts the leastness of `α'`{.Agda}. The case `α'∈α`{.Agda} is symmetric, and the middle case is the equation we want.
<!--zh-->
若 `α ∈ᵗ α'`{.Agda}，则 `α`{.Agda} 是 `α'`{.Agda} 之下满足 `P`{.Agda} 的序数，与 `α'`{.Agda} 的最小性矛盾。情形 `α'∈α`{.Agda} 对称，而中间的情形正是所要的等式。
<!--ja-->
`α ∈ᵗ α'`{.Agda} なら、`α`{.Agda} は `α'`{.Agda} の下にあって `P`{.Agda} を満たす順序数であり、`α'`{.Agda} の最小性に反する。`α'∈α`{.Agda} の場合は対称的で、中間の場合が求める等式である。
<!--/-->

```agda
      decide : Tri α α' → α ≡ α'
      decide (inl α∈α')       = ⊥₀-rec (leastα' α ordα pα α∈α')
      decide (inr (inl e))    = e
      decide (inr (inr α'∈α)) = ⊥₀-rec (leastα α' ordα' pα' α'∈α)
```

<!--en-->
**Lemma** (`leastOrdBelow`{.Agda}) If `P`{.Agda} has small copies `sP`{.Agda} and an ordinal `α`{.Agda} satisfies `P`{.Agda}, then a least ordinal for `P`{.Agda} exists as a sheaf existential.
<!--zh-->
**引理** (`leastOrdBelow`{.Agda}) 若 `P`{.Agda} 有小副本 `sP`{.Agda}，且序数 `α`{.Agda} 满足 `P`{.Agda}，则 `P`{.Agda} 的最小序数以层化存在量化的形式存在。
<!--ja-->
**補題** (`leastOrdBelow`{.Agda}) `P`{.Agda} が小さな複製 `sP`{.Agda} をもち、順序数 `α`{.Agda} が `P`{.Agda} を満たすなら、`P`{.Agda} について最小の順序数が層化存在量化として存在する。
<!--/-->

```agda
    leastOrdBelow : ((β : S) → hasSize ℓ (P β .fst))
                  → (α : S) → IsOrd α → ⟨ P α ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ]
```

<!--en-->
**Proof** We induct along membership on `α`{.Agda}, into the null proposition `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda}.
<!--zh-->
**证明** 对 `α`{.Agda} 沿成员关系归纳，目标是零化命题 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda}。
<!--ja-->
**証明** `α`{.Agda} について帰属関係に沿って、零化命題 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} への帰納を行う。
<!--/-->

```agda
    leastOrdBelow sP = ∈-induction Z nullZ step
      where
```

<!--en-->
The predicate `Z`{.Agda} asks that an ordinal `α`{.Agda} satisfying `P`{.Agda} yield a least ordinal. It is a proposition because its target is.
<!--zh-->
谓词 `Z`{.Agda} 要求：满足 `P`{.Agda} 的序数 `α`{.Agda} 给出一个最小序数。它是命题，因为它的目标是命题。
<!--ja-->
述語 `Z`{.Agda} は、`P`{.Agda} を満たす順序数 `α`{.Agda} が最小の順序数を与えることを求める。目標が命題なので、これは命題である。
<!--/-->

```agda
      Z : S → hProp (ℓ-suc ℓ)
      Z α = (IsOrd α → ⟨ P α ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ])
          , isPropΠ λ _ → isPropΠ λ _ → ∥ LeastOrd ∥♯ₚ[ ℓ ] .snd
```

<!--en-->
It is null for the same reason: the target `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} is null.
<!--zh-->
它因同样的原因是零化的：目标 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} 是零化命题。
<!--ja-->
同じ理由でこれは零化的である。目標 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} が零化命題だからである。
<!--/-->

```agda
      nullZ : (α : S) → isNull ℓ (Z α)
      nullZ α Q d f o p = null∥∥♯ _ Q d λ q → f q o p
```

<!--en-->
In the inductive step, the hypothesis `IH`{.Agda} gives a least ordinal below `α`{.Agda} from any ordinal element of `α`{.Agda} that satisfies `P`{.Agda}.
<!--zh-->
在归纳步中，对 `α`{.Agda} 的任何满足 `P`{.Agda} 的序数元素，假设 `IH`{.Agda} 都给出一个最小序数。
<!--ja-->
帰納ステップでは、`α`{.Agda} の要素で `P`{.Agda} を満たす順序数があれば、仮定 `IH`{.Agda} が最小の順序数を与える。
<!--/-->

```agda
      step : (α : S) → (∀ β → β ∈ᵗ α → IsOrd β → ⟨ P β ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ])
           → IsOrd α → ⟨ P α ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ]
```

<!--en-->
The proposition `Smaller`{.Agda} says that some element of `α`{.Agda} satisfies `P`{.Agda}; that element is an ordinal by `mem-ord`{.Agda}. We split on it with `byCasesˢ`{.Agda}, through its small copy `smallSmaller`{.Agda}. If it holds, `rec♯`{.Agda} eliminates the sheaf existential into the null goal, and `IH`{.Agda} applied to the witness gives a least ordinal. If it fails, then `α`{.Agda} itself is least: an ordinal `γ`{.Agda} below `α`{.Agda} satisfying `P`{.Agda} would make `Smaller`{.Agda} hold, contradicting `¬S`{.Agda}.
<!--zh-->
命题 `Smaller`{.Agda} 说 `α`{.Agda} 有某个元素满足 `P`{.Agda}；由 `mem-ord`{.Agda}，这个元素是序数。我们经由它的小副本 `smallSmaller`{.Agda}，用 `byCasesˢ`{.Agda} 对它分情形。若它成立，`rec♯`{.Agda} 把层化存在量化消去到零化的目标中，`IH`{.Agda} 作用于见证便给出一个最小序数。若它不成立，则 `α`{.Agda} 本身是最小的：`α`{.Agda} 之下满足 `P`{.Agda} 的序数 `γ`{.Agda} 会使 `Smaller`{.Agda} 成立，与 `¬S`{.Agda} 矛盾。
<!--ja-->
命題 `Smaller`{.Agda} は、`α`{.Agda} のある要素が `P`{.Agda} を満たすことを述べる。その要素は `mem-ord`{.Agda} により順序数である。これをその小さな複製 `smallSmaller`{.Agda} を通して `byCasesˢ`{.Agda} で場合分けする。成り立つなら、`rec♯`{.Agda} が層化存在量化を零化命題であるゴールへ除去し、証人に `IH`{.Agda} を適用して最小の順序数を得る。成り立たないなら、`α`{.Agda} 自身が最小である。`α`{.Agda} の下にあって `P`{.Agda} を満たす順序数 `γ`{.Agda} があれば `Smaller`{.Agda} が成り立ち、`¬S`{.Agda} に反するからである。
<!--/-->

```agda
      step α IH ordα pα = byCasesˢ Smaller smallSmaller ∥ LeastOrd ∥♯ₚ[ ℓ ] (null∥∥♯ _)
        (rec♯ ∥ LeastOrd ∥♯ₚ[ ℓ ] (null∥∥♯ _)
          λ t → IH (t .fst) (t .snd .fst) (mem-ord {A = α} ordα (t .fst) (t .snd .fst)) (t .snd .snd))
        (λ ¬S → ∣ α , (ordα , pα , λ γ ordγ pγ γ∈α → ¬S ∣ γ , (γ∈α , pγ) ∣♯) ∣♯)
        where
```

<!--en-->
The proposition `Smaller`{.Agda} is the sheaf existential of an element of `α`{.Agda} satisfying `P`{.Agda}. It lives at level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
命题 `Smaller`{.Agda} 是「`α`{.Agda} 有满足 `P`{.Agda} 的元素」的层化存在量化。它位于等级 `ℓ-suc ℓ`{.Agda}。
<!--ja-->
命題 `Smaller`{.Agda} は、「`α`{.Agda} に `P`{.Agda} を満たす要素がある」ことの層化存在量化である。これはレベル `ℓ-suc ℓ`{.Agda} にある。
<!--/-->

```agda
        Smaller : hProp (ℓ-suc ℓ)
        Smaller = ∥ Σ[ β ∶ S ] ((β ∈ᵗ α) × ⟨ P β ⟩♯) ∥♯ₚ[ ℓ ]
```

<!--en-->
`Smaller`{.Agda} has a small copy, by `∃∈-small`{.Agda}: it is a sheaf existential bounded by the members of `α`{.Agda}, and the bounded property `P`{.Agda} has small copies `sP`{.Agda}.
<!--zh-->
由 `∃∈-small`{.Agda}，`Smaller`{.Agda} 有小副本：它是以 `α`{.Agda} 的成员为界的层化存在量化，而受界的性质 `P`{.Agda} 有小副本 `sP`{.Agda}。
<!--ja-->
`∃∈-small`{.Agda} により、`Smaller`{.Agda} は小さな複製をもつ。これは `α`{.Agda} の要素で有界な層化存在量化であり、有界にされる性質 `P`{.Agda} は小さな複製 `sP`{.Agda} をもつからである。
<!--/-->

```agda
        smallSmaller : hasSize ℓ Smaller
        smallSmaller = ∃∈-small α (λ β → P β .fst) sP
```

<!--en-->
**Theorem** (`leastOrd`{.Agda}) If `P`{.Agda} has small copies and some ordinal satisfies `P`{.Agda}, in the sense of the sheaf existential, then there is a least ordinal for `P`{.Agda}, as data. The existence part is `leastOrdBelow`{.Agda}, eliminated into the null proposition `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda}. Since `Least`{.Agda} is null and `least-unique`{.Agda} holds, `extract`{.Agda} turns that sheaf existential into an element of `LeastOrd`{.Agda}, because the hierarchy is a sheaf.
<!--zh-->
**定理** (`leastOrd`{.Agda}) 若 `P`{.Agda} 有小副本，且在层化存在量化的意义下某个序数满足 `P`{.Agda}，则存在 `P`{.Agda} 的最小序数，并且是作为数据给出的。存在性部分是 `leastOrdBelow`{.Agda}，被消去到零化命题 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} 中。由于 `Least`{.Agda} 是零化的且 `least-unique`{.Agda} 成立，又因累积层级是[层]{.term-ref #sheaf}，`extract`{.Agda} 把这个层化存在量化变成 `LeastOrd`{.Agda} 的一个元素。
<!--ja-->
**定理** (`leastOrd`{.Agda}) `P`{.Agda} が小さな複製をもち、層化存在量化の意味である順序数が `P`{.Agda} を満たすなら、`P`{.Agda} について最小の順序数がデータとして存在する。存在の部分は `leastOrdBelow`{.Agda} であり、零化命題 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} へ除去される。`Least`{.Agda} は零化的で `least-unique`{.Agda} が成り立ち、累積階層は層なので、`extract`{.Agda} がこの層化存在量化を `LeastOrd`{.Agda} の元に変える。
<!--/-->

```agda
    opaque
      leastOrd : ((β : S) → hasSize ℓ (P β .fst)) → ∥ Σ[ α ∶ S ] (IsOrd α × ⟨ P α ⟩♯) ∥♯[ ℓ ] → LeastOrd
      leastOrd sP t = extract isSheafV♯ Least nullLeast least-unique
        (rec♯ ∥ LeastOrd ∥♯ₚ[ ℓ ] (null∥∥♯ _) (λ u → leastOrdBelow sP (u .fst) (u .snd .fst) (u .snd .snd)) t)
```

<!--en-->
**Theorem** (`describeLeastOrd`{.Agda}) Under the description principle, if the values of `P`{.Agda} are stable and it is not refutable that some ordinal satisfies `P`{.Agda}, then there is a least ordinal for `P`{.Agda}, as data. The hypothesis is a double negation rather than a sheaf existential, so the search of `leastOrdBelow`{.Agda} yields a least witness only up to double negation; the description principle turns it into data by a definite description one level up.
<!--zh-->
**定理** (`describeLeastOrd`{.Agda}) 在描述原理之下，若 `P`{.Agda} 的值都是稳定的，并且「某个序数满足 `P`{.Agda}」不可反驳，则存在 `P`{.Agda} 的最小序数，并且是作为数据给出的。前提是双重否定而不是层化存在量化，所以 `leastOrdBelow`{.Agda} 的搜索只在双重否定的意义下给出最小见证；描述原理用高一级的限定摹状词把它变成数据。
<!--ja-->
**定理** (`describeLeastOrd`{.Agda}) 記述原理のもとで、`P`{.Agda} の値が安定であり、ある順序数が `P`{.Agda} を満たすことが反論不能なら、`P`{.Agda} について最小の順序数がデータとして存在する。仮定は層化存在量化ではなく二重否定なので、`leastOrdBelow`{.Agda} の探索は最小の証人を二重否定の意味でしか与えない。記述原理は一つ上のレベルの確定記述によってそれをデータにする。
<!--/-->

```agda
    opaque
      describeLeastOrd : Description ℓ → ((β : S) → ((⟨ P β ⟩♯ → ⊥₀) → ⊥₀) → ⟨ P β ⟩♯)
                       → ((Σ[ α ∶ S ] (IsOrd α × ⟨ P α ⟩♯) → ⊥₀) → ⊥₀) → LeastOrd
      describeLeastOrd ds stab nn = describe ds LeastΩ least-unique exists
        where
```

<!--en-->
**Proof** The proposition `Least α`{.Agda} is stable, componentwise: ordinals by `stableIsOrd`{.Agda}, the values of `P`{.Agda} by hypothesis, and leastness because it is a negation. A stable proposition is null at its own level, so `LeastΩ`{.Agda} is a predicate with values in `Ω♯ (ℓ-suc ℓ)`{.Agda}, the form that the definite descriptions `describe`{.Agda} of the description chapter accept.
<!--zh-->
**证明** 命题 `Least α`{.Agda} 逐分量是稳定的：序数性由 `stableIsOrd`{.Agda}，`P`{.Agda} 的值由前提，最小性因为它是否定。稳定命题在自身等级上是零化的，所以 `LeastΩ`{.Agda} 是取值于 `Ω♯ (ℓ-suc ℓ)`{.Agda} 的谓词，这正是描述原理一章的限定摹状词 `describe`{.Agda} 所接受的形式。
<!--ja-->
**証明** 命題 `Least α`{.Agda} は成分ごとに安定である。順序数であることは `stableIsOrd`{.Agda} により、`P`{.Agda} の値は仮定により、最小性は否定であることにより安定である。安定な命題は自分のレベルで零化的なので、`LeastΩ`{.Agda} は `Ω♯ (ℓ-suc ℓ)`{.Agda} に値をとる述語であり、記述原理の章の確定記述 `describe`{.Agda} が受け付ける形をしている。
<!--/-->

```agda
        LeastΩ : S → Ω♯ (ℓ-suc ℓ)
        LeastΩ α = Least α , stable→null (ℓ-suc ℓ) (Least α) λ nl →
            stableIsOrd α (λ k → nl λ l → k (l .fst))
          , stab α (λ k → nl λ l → k (l .snd .fst))
          , λ γ o p m → nl λ l → l .snd .snd γ o p m
```

<!--en-->
Two least witnesses are equal by `least-unique`{.Agda}. It remains to show that a least witness exists up to double negation. Under the double negation of the hypothesis an ordinal satisfying `P`{.Agda} is given, and the search `leastOrdBelow`{.Agda} below it finds a least witness as a sheaf existential, which implies its double negation (`∥∥♯→¬¬`{.Agda}). The search needs small copies of the values of `P`{.Agda}; they are stable, so the description principle gives them (`stable-small`{.Agda}).
<!--zh-->
两个最小见证由 `least-unique`{.Agda} 相等。剩下要证明，在双重否定的意义下最小见证存在。在前提的双重否定之下给定一个满足 `P`{.Agda} 的序数，在它下面进行的搜索 `leastOrdBelow`{.Agda} 以层化存在量化的形式找到最小见证，而层化存在量化蕴涵它的双重否定 (`∥∥♯→¬¬`{.Agda})。搜索需要 `P`{.Agda} 的值的小副本；这些值是稳定的，所以描述原理给出它们 (`stable-small`{.Agda})。
<!--ja-->
二つの最小の証人は `least-unique`{.Agda} により等しい。残るのは、二重否定の意味で最小の証人が存在することである。仮定の二重否定のもとで `P`{.Agda} を満たす順序数が与えられ、その下での探索 `leastOrdBelow`{.Agda} が最小の証人を層化存在量化として見つける。層化存在量化はその二重否定を導く (`∥∥♯→¬¬`{.Agda})。探索には `P`{.Agda} の値の小さな複製が要る。それらは安定なので、記述原理が与える (`stable-small`{.Agda})。
<!--/-->

```agda
        exists : ⟨ ∃̄[ α ∶ S ] LeastΩ α ⟩♯
        exists k = nn λ (α , o , p) → ∥∥♯→¬¬ (leastOrdBelow (λ β → stable-small ds (P β .fst) (stab β)) α o p) k
```

</div>
</details>

</div>
</details>

<!--en-->
## Recap

The stable reading of the hierarchy costs nothing at the level of truth values: equality and membership are stable because they have small copies, and they form the structure `𝒮̄ᵥ`{.Agda}. What the reading cannot provide for free is unbounded existence as data. The description principle `Description ℓ`{.Agda} supplies it: the hierarchy is a sheaf one level up, which is the same as the extraction principle for `V♯`{.Agda} and gives the definite descriptions `describe`{.Agda}. It is a property of one carrier, placed between two principles about propositions: null resizing implies it (`NullResizing→Description`{.Agda}), and it implies stable resizing (`Description→StableResizing`{.Agda}). The book assumes the principle itself, together with Ω♯-resizing; both follow from Ω⁺-resizing. Its first use is the least ordinal: a property of ordinals with small copies that some ordinal satisfies has a least ordinal as data with no assumption (`leastOrd`{.Agda}), because least ordinals are unique (`least-unique`{.Agda}), and under the description principle a stable property satisfied up to double negation has one too (`describeLeastOrd`{.Agda}).

| Statement | Cost |
| --- | --- |
| stable identity `stable≡V♯`{.Agda} | none |
| stable atoms and `𝒮̄ᵥ`{.Agda} | none |
| definite descriptions `describe`{.Agda} | the description principle |
| stable resizing `Description→StableResizing`{.Agda} | the description principle |
| least ordinals `leastOrd`{.Agda} | Ω♯-resizing |
| least ordinals from a double negation `describeLeastOrd`{.Agda} | the description principle and Ω♯-resizing |
: What the stable reading of the hierarchy and its least ordinals cost
<!--zh-->
## 小结

累积层级的稳定读法在真值层面不花任何代价：相等与成员关系有小副本，因而是稳定的；它们构成结构 `𝒮̄ᵥ`{.Agda}。这种读法不能免费提供的，是作为数据的无界存在。描述原理 `Description ℓ`{.Agda} 提供它：累积层级是高一级的层，这与 `V♯`{.Agda} 的提取原理相同，并给出限定摹状词 `describe`{.Agda}。它是一个载体的性质，位于两条关于命题的原理之间：零化命题降级蕴涵它 (`NullResizing→Description`{.Agda})，它又蕴涵稳定命题降级 (`Description→StableResizing`{.Agda})。本书假设的是这条原理本身，以及 Ω♯ 降级；二者都由 Ω⁺ 降级推出。它的第一个用处是最小序数：有小副本、且被某个序数满足的序数性质，无需任何假设就有作为数据的最小序数 (`leastOrd`{.Agda})，因为最小序数是唯一的 (`least-unique`{.Agda})；在描述原理之下，在双重否定意义下被满足的稳定性质也有最小序数 (`describeLeastOrd`{.Agda})。

| 陈述 | 代价 |
| --- | --- |
| 稳定的相等 `stable≡V♯`{.Agda} | 无 |
| 稳定原子与 `𝒮̄ᵥ`{.Agda} | 无 |
| 限定摹状词 `describe`{.Agda} | 描述原理 |
| 稳定命题降级 `Description→StableResizing`{.Agda} | 描述原理 |
| 最小序数 `leastOrd`{.Agda} | Ω♯ 降级 |
| 由双重否定得到的最小序数 `describeLeastOrd`{.Agda} | 描述原理与 Ω♯ 降级 |
: 累积层级的稳定读法及其最小序数的代价
<!--ja-->
## まとめ

累積階層の安定な読み方は、真理値の段では代価がない。相等と帰属は小さな複製をもつので安定であり、それらは構造 `𝒮̄ᵥ`{.Agda} をなす。この読み方が無償で与えられないのは、データとしての有界でない存在である。記述原理 `Description ℓ`{.Agda} がそれを与える。累積階層は一つ上のレベルの層であり、これは `V♯`{.Agda} の抽出原理と同じことであって、確定記述 `describe`{.Agda} を与える。それは一つの台の性質であり、命題についての二つの原理の間に位置する。零化命題リサイズはそれを導き (`NullResizing→Description`{.Agda})、それは安定命題リサイズを導く (`Description→StableResizing`{.Agda})。本書が仮定するのはこの原理そのものと Ω♯ リサイズであり、どちらも Ω⁺ リサイズから従う。その最初の用途は最小の順序数である。小さな複製をもち、ある順序数が満たす順序数の性質は、仮定なしに最小の順序数をデータとしてもつ (`leastOrd`{.Agda})。最小の順序数は一意だからである (`least-unique`{.Agda})。記述原理のもとでは、二重否定の意味で満たされる安定な性質も最小の順序数をもつ (`describeLeastOrd`{.Agda})。

| 言明 | 代価 |
| --- | --- |
| 安定な相等 `stable≡V♯`{.Agda} | なし |
| 安定な原子と `𝒮̄ᵥ`{.Agda} | なし |
| 確定記述 `describe`{.Agda} | 記述原理 |
| 安定命題リサイズ `Description→StableResizing`{.Agda} | 記述原理 |
| 最小の順序数 `leastOrd`{.Agda} | Ω♯ リサイズ |
| 二重否定からの最小の順序数 `describeLeastOrd`{.Agda} | 記述原理と Ω♯ リサイズ |
: 累積階層の安定な読み方とその最小の順序数の代価
<!--/-->
