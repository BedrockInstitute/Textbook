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
  using ( Ω♯; ⟨_⟩♯; isSheaf; stable→null; ∥_∥♯[_]; ∣_∣♯; rec♯; absurd♯; module Connectives )
open import Base.InternalClassical
  using ( hasSize; isPropHasSize; nullHasSize; null→stable; null→stableˢ; ¬¬♯; Stable≡; Extraction
        ; isSheaf↔Extraction )
open import Base.Resizing using ( NullResizing; StableResizing; lowerNull; NullResizing↔SheafLift; Separated )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; stableTruth; Extracts; module TruthView )
open import FOL.Syntax using ( Formula; ⊥̇; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
import FOL.Semantics
open import V.Hierarchy
  using ( V♯; sett; trunc; Path♯; nullPath; locallySmall; isProp∈ᵗ; ∈-smallNull; isSheafV♯; presented )
```

<!--en-->
The cumulative hierarchy `V♯`{.Agda} lives at level `ℓ-suc ℓ`{.Agda}, and its gluing constructor glues a family of sets along any irrefutable proposition of level `ℓ`{.Agda}. The stable reading takes truth values at the level of the sets themselves, in `Ω♯ (ℓ-suc ℓ)`{.Agda}, where classical logic holds at no cost. This chapter reads the hierarchy in that logic and asks what the reading costs. Logic and the atomic truth values cost nothing. Membership and equality of sets have small copies, so they are stable propositions at level `ℓ-suc ℓ`{.Agda}, and the truth values of formulas with only bounded quantifiers keep small copies. Existence is different. A set that is described uniquely up to double negation is a solution of a predicate whose solutions form a proposition of level `ℓ-suc ℓ`{.Agda}, and the hierarchy has no constructor that glues along propositions of that level. The [description principle]{.term-intro #description-principle} assumes exactly this gluing: the hierarchy is a sheaf one level up. The chapter states the principle, shows that it is equivalent to obtaining every uniquely described set as data, and places it between two resizing principles: null resizing implies it, and it implies stable resizing. The book assumes this principle, together with Ω♯-resizing; null resizing is not assumed, and stable resizing is obtained from the principle wherever it is used. The chapter has no parameters; its definitions fix a universe level `ℓ`{.Agda} where they need one.
<!--zh-->
累积层级 `V♯`{.Agda} 位于等级 `ℓ-suc ℓ`{.Agda}，它的粘合构造子沿等级 `ℓ`{.Agda} 上任意不可反驳命题粘合一族集合。稳定读法把真值取在集合本身所在的等级，即 `Ω♯ (ℓ-suc ℓ)`{.Agda} 中，在那里经典逻辑无需代价地成立。本章在这种逻辑中阅读累积层级，并追问这种读法的代价。逻辑与原子真值不花任何代价。集合之间的成员关系与相等都有小副本，所以它们是等级 `ℓ-suc ℓ`{.Agda} 上的稳定命题；只含有界量词的公式，其真值也保有小副本。存在则不同。在双重否定意义下被唯一刻画的集合，是某个谓词的解，而这个谓词的解构成等级 `ℓ-suc ℓ`{.Agda} 上的命题；累积层级没有沿该等级的命题粘合的构造子。[描述原理]{.term-intro #description-principle}所假设的正是这种粘合：累积层级是高一级的层。本章陈述这条原理，证明它等价于把每个被唯一刻画的集合作为数据给出，并把它放在两条降级原理之间：零化命题降级蕴涵它，它又蕴涵稳定命题降级。本书假设这条原理以及 Ω♯ 降级；零化命题降级不被假设，稳定命题降级则在用到之处由这条原理推出。本章没有参数；各定义在需要时自己固定宇宙等级 `ℓ`{.Agda}。
<!--ja-->
累積階層 `V♯`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} にあり、その貼り合わせの構成子は、レベル `ℓ`{.Agda} の任意の反論不能な命題に沿って集合の族を貼り合わせる。安定な読み方は真理値を集合そのもののレベル、すなわち `Ω♯ (ℓ-suc ℓ)`{.Agda} にとり、そこでは古典論理が代価なしに成り立つ。本章はその論理で累積階層を読み、その読み方の代価を問う。論理と原子的な真理値には代価がない。集合の帰属と等しさは小さな複製をもつので、レベル `ℓ-suc ℓ`{.Agda} の安定な命題であり、有界量化子だけをもつ論理式の真理値も小さな複製を保つ。存在は事情が異なる。二重否定の意味で一意に記述される集合は、ある述語の解であり、その述語の解はレベル `ℓ-suc ℓ`{.Agda} の命題をなす。累積階層には、そのレベルの命題に沿って貼り合わせる構成子がない。[記述原理]{.term-intro #description-principle}が仮定するのは、まさにこの貼り合わせ、すなわち累積階層が一つ上のレベルの層であることである。本章はこの原理を述べ、それが一意に記述されるすべての集合をデータとして得ることと同値であることを示し、二つのリサイズ原理の間に位置づける。零化命題リサイズはそれを導き、それは安定命題リサイズを導く。本書はこの原理と Ω♯ リサイズを仮定する。零化命題リサイズは仮定せず、安定命題リサイズは使う場所でこの原理から得る。本章はパラメータをもたない。各定義は必要なところで宇宙レベル `ℓ`{.Agda} を固定する。
<!--/-->

<!--en-->
## Stable identity

Two sets that are not unequal are equal. The proof needs no assumption: the type of paths between two sets is a null proposition (`nullPath`{.Agda}), and it has a small copy, the bisimulation of the hierarchy chapter (`locallySmall`{.Agda}). A null proposition with a small copy is stable. The fibres and the equivalences used below are taken from the cubical library.
<!--zh-->
## 稳定的相等

不是不相等的两个集合相等。证明不需要任何假设：两个集合之间的路径类型是零化命题 (`nullPath`{.Agda})，它还有小副本，即累积层级一章中的互模拟 (`locallySmall`{.Agda})。有小副本的零化命题是稳定的。下面用到的纤维与等价取自 cubical 库。
<!--ja-->
## 安定な相等

等しくないことのない二つの集合は等しい。証明に仮定は要らない。二つの集合の間のパスの型は零化命題であり (`nullPath`{.Agda})、累積階層の章の双模倣という小さな複製をもつ (`locallySmall`{.Agda})。小さな複製をもつ零化命題は安定である。以下で使うファイバーと同値は cubical ライブラリから取る。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( fiber; propBiimpl→Equiv )
```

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

The hierarchy chapter made `V♯`{.Agda} a structure `𝒮ᵥ`{.Agda} whose truth values are the null propositions `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}, tested at level `ℓ`{.Agda}. The stable reading needs a second structure on the same carrier, with truth values in `Ω♯ (ℓ-suc ℓ)`{.Agda}. Its names are collected in the module `Stable`{.Agda}, which fixes the level `ℓ`{.Agda}; outside the module they are written with the prefix, as in `Stable.𝒮ᵥ`{.Agda}, which keeps them apart from the names of the hierarchy chapter.
<!--zh-->
## 稳定结构

累积层级一章把 `V♯`{.Agda} 做成结构 `𝒮ᵥ`{.Agda}，其真值是在等级 `ℓ`{.Agda} 上检验的零化命题 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}。稳定读法需要同一载体上的第二个结构，其真值位于 `Ω♯ (ℓ-suc ℓ)`{.Agda}。它的名字都收在固定等级 `ℓ`{.Agda} 的模块 `Stable`{.Agda} 中；在模块之外，这些名字带着前缀书写，例如 `Stable.𝒮ᵥ`{.Agda}，从而与累积层级一章的名字区分开。
<!--ja-->
## 安定な構造

累積階層の章は `V♯`{.Agda} を、レベル `ℓ`{.Agda} で検査される零化命題 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} を真理値とする構造 `𝒮ᵥ`{.Agda} にした。安定な読み方には、同じ台の上の、`Ω♯ (ℓ-suc ℓ)`{.Agda} に真理値をとる第二の構造が要る。その名前はレベル `ℓ`{.Agda} を固定するモジュール `Stable`{.Agda} にまとめる。モジュールの外では `Stable.𝒮ᵥ`{.Agda} のように接頭辞をつけて書き、累積階層の章の名前と区別する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Stable {ℓ : Level} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Membership in the hierarchy chapter is the null proposition `x ∈ y`{.Agda} of `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}, and `x ∈ᵗ y`{.Agda} is its underlying type. That type is taken from the truth-value view of the structure `V.Hierarchy.𝒮ᵥ`{.Agda}; the module defines its own membership below, so it refers to that structure by its full name.
<!--zh-->
在累积层级一章中，成员关系是 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 中的零化命题 `x ∈ y`{.Agda}，而 `x ∈ᵗ y`{.Agda} 是它的底层类型。这个类型取自结构 `V.Hierarchy.𝒮ᵥ`{.Agda} 的真值视图；由于本模块在下面定义自己的成员关系，它用全名引用那个结构。
<!--ja-->
累積階層の章では、帰属は `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の零化命題 `x ∈ y`{.Agda} であり、`x ∈ᵗ y`{.Agda} はその基礎型である。この型は構造 `V.Hierarchy.𝒮ᵥ`{.Agda} の真理値の見方から取る。このモジュールは以下で自分の帰属を定義するので、その構造を完全な名前で参照する。
<!--/-->

```agda
  open TruthView (V.Hierarchy.𝒮ᵥ {ℓ}) (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
**Lemma** (`stable∈`{.Agda}) Membership satisfies double-negation elimination. Its small copy `s`{.Agda}, given by `∈-small`{.Agda} of the hierarchy chapter, is a small truth value with nullness `∈-smallNull`{.Agda}, hence stable by `null→stable`{.Agda}. A double negation of the membership becomes, through the equivalence `s .snd`{.Agda}, a double negation of the copy, and the proof of the copy goes back along the inverse.
<!--zh-->
**引理** (`stable∈`{.Agda}) 成员关系满足双重否定消除。它的小副本 `s`{.Agda} 由累积层级一章的 `∈-small`{.Agda} 给出，是带有零化性 `∈-smallNull`{.Agda} 的小真值，因而由 `null→stable`{.Agda} 是稳定的。成员关系的双重否定经等价 `s .snd`{.Agda} 变为副本的双重否定，副本的证明再沿逆映射回到成员关系。
<!--ja-->
**補題** (`stable∈`{.Agda}) 帰属は二重否定除去を満たす。累積階層の章の `∈-small`{.Agda} が与えるその小さな複製 `s`{.Agda} は、零化性 `∈-smallNull`{.Agda} をもつ小さな真理値であり、`null→stable`{.Agda} により安定である。帰属の二重否定は同値 `s .snd`{.Agda} によって複製の二重否定になり、複製の証明は逆写像に沿って帰属へ戻る。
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
**Construction** (`≈-small`{.Agda} `∈-small`{.Agda}) The stable atoms have small copies, the same copies as their underlying types.

- `≈-small`{.Agda} is the copy `locallySmall`{.Agda} of equality.
- `∈-small`{.Agda} is the copy `V.Hierarchy.∈-small`{.Agda} of membership.
<!--zh-->
**构造** (`≈-small`{.Agda} `∈-small`{.Agda}) 稳定原子有小副本，就是其底层类型的那些副本。

- `≈-small`{.Agda} 是相等的副本 `locallySmall`{.Agda}。
- `∈-small`{.Agda} 是成员关系的副本 `V.Hierarchy.∈-small`{.Agda}。
<!--ja-->
**構成** (`≈-small`{.Agda} `∈-small`{.Agda}) 安定な原子は小さな複製をもち、それは基礎型の複製と同じである。

- `≈-small`{.Agda} は相等の複製 `locallySmall`{.Agda} である。
- `∈-small`{.Agda} は帰属の複製 `V.Hierarchy.∈-small`{.Agda} である。
<!--/-->

```agda
    ≈-small : (x y : V♯ {ℓ}) → hasSize ℓ ((x ≈ y) .fst)
    ≈-small = locallySmall
    ∈-small : (x y : V♯ {ℓ}) → hasSize ℓ ((x ∈ y) .fst)
    ∈-small = V.Hierarchy.∈-small
```

<!--en-->
**Construction** (`𝒮ᵥ`{.Agda}) The stable structure of the hierarchy has carrier `V♯`{.Agda}, a set by `trunc`{.Agda}, and the two stable atoms as its relations.
<!--zh-->
**构造** (`𝒮ᵥ`{.Agda}) 累积层级的稳定结构以 `V♯`{.Agda} 为载体 (由 `trunc`{.Agda} 知其为集合)，以两个稳定原子为关系。
<!--ja-->
**構成** (`𝒮ᵥ`{.Agda}) 累積階層の安定な構造は、`V♯`{.Agda} を台とし (`trunc`{.Agda} により集合である)、二つの安定な原子を関係とする。
<!--/-->

```agda
  𝒮ᵥ : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))
  𝒮ᵥ = record { S = V♯ ; isSetS = trunc ; _≈ˢ_ = _≈_ ; _∈ˢ_ = _∈_ }
```

<!--en-->
### Bounded formulas are small

A formula is read in the stable structure through the semantics of `FOL.Semantics`{.Agda} with the truth values `stableTruth V♯`{.Agda}, at the identity interpretation of constants. Its conjunction, implication and universal quantifier are those of `Connectives`{.Agda} at level `ℓ-suc ℓ`{.Agda}; its disjunction and existence are reflections `¬¬♯`{.Agda} of a sum and of a Σ type.
<!--zh-->
### 有界公式是小的

公式在稳定结构中经 `FOL.Semantics`{.Agda} 的语义读出，真值为 `stableTruth V♯`{.Agda}，常元取恒等解释。它的合取、蕴涵与全称量化是等级 `ℓ-suc ℓ`{.Agda} 上 `Connectives`{.Agda} 的那些；它的析取与存在是和类型与 Σ 类型的反射 `¬¬♯`{.Agda}。
<!--ja-->
### 有界な論理式は小さい

論理式は、`FOL.Semantics`{.Agda} の意味論によって、真理値 `stableTruth V♯`{.Agda} と定数の恒等解釈のもとで安定な構造の中で読まれる。その連言、含意、全称量化はレベル `ℓ-suc ℓ`{.Agda} の `Connectives`{.Agda} のものであり、選言と存在は直和型と Σ 型の反射 `¬¬♯`{.Agda} である。
<!--/-->

```agda
  open FOL.Semantics 𝒮ᵥ (stableTruth V♯) using ( module At )
  open At V♯ (λ x → x) using ( _⊨_; ⟦_⟧ )
  open Connectives {ℓ-suc ℓ} {ℓ-suc ℓ} using ( _∧̃_; _⇒̃_; ∀̃[∶]-syntax )
```

<!--en-->
A small copy of a proposition `A`{.Agda} at level `ℓ-suc ℓ`{.Agda} is given by a proposition `Q`{.Agda} at level `ℓ`{.Agda} and maps in both directions (`copy`{.Agda}), since two propositions that imply each other are equivalent.
<!--zh-->
等级 `ℓ-suc ℓ`{.Agda} 上命题 `A`{.Agda} 的小副本，由等级 `ℓ`{.Agda} 上的命题 `Q`{.Agda} 与两个方向的映射给出 (`copy`{.Agda})，因为互相蕴涵的两个命题是等价的。
<!--ja-->
レベル `ℓ-suc ℓ`{.Agda} の命題 `A`{.Agda} の小さな複製は、レベル `ℓ`{.Agda} の命題 `Q`{.Agda} と両方向の写像から得られる (`copy`{.Agda})。互いに含意する二つの命題は同値だからである。
<!--/-->

```agda
  private
    copy : (A : hProp (ℓ-suc ℓ)) (Q : hProp ℓ) → (⟨ A ⟩ → ⟨ Q ⟩) → (⟨ Q ⟩ → ⟨ A ⟩) → hasSize ℓ A
    copy A Q f g = Q , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ Q ⟩isProp f g
```

<!--en-->
The connectives preserve small copies. For a conjunction and an implication the copy is the conjunction and the implication of the copies, converted componentwise by the two equivalences.
<!--zh-->
联结词保持小副本。合取与蕴涵的副本就是副本的合取与蕴涵，由两个等价逐分量转换。
<!--ja-->
結合子は小さな複製を保つ。連言と含意の複製は複製の連言と含意であり、二つの同値によって成分ごとに変換する。
<!--/-->

```agda
    ∧-copy : (A B : hProp (ℓ-suc ℓ)) → hasSize ℓ A → hasSize ℓ B → hasSize ℓ (A ∧ B)
    ∧-copy A B (A' , e) (B' , f) = copy (A ∧ B) (A' ∧ B')
      (λ h → equivFun e (h .fst) , equivFun f (h .snd)) (λ q → invEq e (q .fst) , invEq f (q .snd))
    ⇒-copy : (A B : hProp (ℓ-suc ℓ)) → hasSize ℓ A → hasSize ℓ B → hasSize ℓ (A ⇒ B)
    ⇒-copy A B (A' , e) (B' , f) = copy (A ⇒ B) (A' ⇒ B') (λ h a → equivFun f (h (invEq e a))) (λ k a → invEq f (k (equivFun e a)))
```

<!--en-->
A disjunction is the reflection of a sum, a double negation. Its copy is the double negation of the sum of the copies: once the summands are converted, a refutation of the one sum is a refutation of the other.
<!--zh-->
析取是和类型的反射，即一个双重否定。它的副本是副本之和的双重否定：把被加项转换之后，一个和的反驳就是另一个和的反驳。
<!--ja-->
選言は直和型の反射、すなわち二重否定である。その複製は複製の直和の二重否定である。各成分を変換すれば、一方の直和の反駁は他方の直和の反駁になる。
<!--/-->

```agda
    ∨-copy : (A B : hProp (ℓ-suc ℓ)) → hasSize ℓ A → hasSize ℓ B → hasSize ℓ (¬¬♯ (⟨ A ⟩ ⊎ ⟨ B ⟩) .fst)
    ∨-copy A B (A' , e) (B' , f) = copy (¬¬♯ (⟨ A ⟩ ⊎ ⟨ B ⟩) .fst) (¬ ¬ ∥ ⟨ A' ⟩ ⊎ ⟨ B' ⟩ ∥ₚ)
      (λ nn k → nn (rec₁ isProp⊥ λ s → k ∣ ⊎-rec (λ a → inl (equivFun e a)) (λ b → inr (equivFun f b)) s ∣₁))
      (λ nn k → nn (rec₁ isProp⊥ λ s → k ∣ ⊎-rec (λ a → inl (invEq e a)) (λ b → inr (invEq f b)) s ∣₁))
```

<!--en-->
A bounded quantifier ranges over the members of a set. The set is merely presented as `sett X ix`{.Agda} (`presented`{.Agda}), a sheaf existential at level `ℓ`{.Agda}. Having a small copy is a null proposition (`nullHasSize`{.Agda}) once the truth value is null at level `ℓ`{.Agda}, which `lowerNull`{.Agda} obtains from its nullness at level `ℓ-suc ℓ`{.Agda}. So the presentation may be used as data (`byPresentation`{.Agda}).
<!--zh-->
有界量词遍历一个集合的元素。这个集合只是单纯地被呈现为 `sett X ix`{.Agda} (`presented`{.Agda})，这是等级 `ℓ`{.Agda} 上的层化存在量化。只要真值在等级 `ℓ`{.Agda} 上是零化的，「有小副本」就是零化命题 (`nullHasSize`{.Agda})；而 `lowerNull`{.Agda} 由真值在等级 `ℓ-suc ℓ`{.Agda} 上的零化性得到这一点。所以呈现可以当作数据使用 (`byPresentation`{.Agda})。
<!--ja-->
有界量化子は集合の要素にわたる。その集合は `sett X ix`{.Agda} として単に提示されているだけであり (`presented`{.Agda})、これはレベル `ℓ`{.Agda} の層化存在量化である。真理値がレベル `ℓ`{.Agda} で零化的であれば、小さな複製をもつことは零化命題であり (`nullHasSize`{.Agda})、`lowerNull`{.Agda} がそれをレベル `ℓ-suc ℓ`{.Agda} での零化性から得る。したがって提示をデータとして使える (`byPresentation`{.Agda})。
<!--/-->

```agda
    byPresentation : (v : V♯ {ℓ}) (A : Ω♯ (ℓ-suc ℓ))
                   → ((X : Type ℓ) (ix : X → V♯) → sett X ix ≡ v → hasSize ℓ (A .fst)) → hasSize ℓ (A .fst)
    byPresentation v A k = rec♯ (hasSize ℓ (A .fst) , isPropHasSize ℓ (A .fst))
      (nullHasSize (A .fst) (lowerNull (A .fst) (A .snd))) (λ pr → k (pr .fst) (pr .snd .fst) (pr .snd .snd)) (presented v)
```

<!--en-->
The private module `Bounded`{.Agda} handles a set `v`{.Agda} given as `sett X ix`{.Agda} by a path `pv`{.Agda}, a truth value `B`{.Agda} depending on a set, and a small copy `Q`{.Agda} of `B`{.Agda} at every set. Quantifying over the members of `v`{.Agda} is then quantifying over the small index type `X`{.Agda}.
<!--zh-->
私有模块 `Bounded`{.Agda} 处理由路径 `pv`{.Agda} 给成 `sett X ix`{.Agda} 的集合 `v`{.Agda}、依赖于集合的真值 `B`{.Agda}，以及 `B`{.Agda} 在每个集合处的小副本 `Q`{.Agda}。此时对 `v`{.Agda} 的元素量化，就是对小索引类型 `X`{.Agda} 量化。
<!--ja-->
private モジュール `Bounded`{.Agda} は、パス `pv`{.Agda} によって `sett X ix`{.Agda} として与えられた集合 `v`{.Agda}、集合に依存する真理値 `B`{.Agda}、各集合での `B`{.Agda} の小さな複製 `Q`{.Agda} を扱う。このとき `v`{.Agda} の要素についての量化は、小さな添字型 `X`{.Agda} についての量化である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  private module Bounded (v : V♯ {ℓ}) (X : Type ℓ) (ix : X → V♯) (pv : sett X ix ≡ v) (B : V♯ → Ω♯ (ℓ-suc ℓ)) (Q : (x : V♯) → hasSize ℓ (B x .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`mem`{.Agda}) Each index `x`{.Agda} gives a stable member `ix x`{.Agda} of `v`{.Agda}: it belongs to `sett X ix`{.Agda} at the index `x`{.Agda}, and `pv`{.Agda} transports this to `v`{.Agda}.
<!--zh-->
**引理** (`mem`{.Agda}) 每个索引 `x`{.Agda} 给出 `v`{.Agda} 的一个稳定元素 `ix x`{.Agda}：它在索引 `x`{.Agda} 处属于 `sett X ix`{.Agda}，再由 `pv`{.Agda} 传输到 `v`{.Agda}。
<!--ja-->
**補題** (`mem`{.Agda}) 各添字 `x`{.Agda} は `v`{.Agda} の安定な要素 `ix x`{.Agda} を与える。それは添字 `x`{.Agda} で `sett X ix`{.Agda} に属し、`pv`{.Agda} がこれを `v`{.Agda} へ運ぶ。
<!--/-->

```agda
    mem : (x : X) → ⟨ ix x ∈ v ⟩♯
    mem x = ∈← (subst (ix x ∈ᵗ_) pv ∣ x , refl ∣♯)
```

<!--en-->
**Lemma** (`out`{.Agda}) Conversely, every stable member `z`{.Agda} of `v`{.Agda} is merely the image of an index, in the sense of the sheaf existential at level `ℓ`{.Agda}.
<!--zh-->
**引理** (`out`{.Agda}) 反过来，`v`{.Agda} 的每个稳定元素 `z`{.Agda} 都单纯地是某个索引的像，这是在等级 `ℓ`{.Agda} 上层化存在量化的意义下说的。
<!--ja-->
**補題** (`out`{.Agda}) 逆に、`v`{.Agda} の安定な要素 `z`{.Agda} はどれも、レベル `ℓ`{.Agda} の層化存在量化の意味で、ある添字の像である。
<!--/-->

```agda
    out : (z : V♯) → ⟨ z ∈ v ⟩♯ → ∥ fiber ix z ∥♯[ ℓ ]
    out z m = subst (z ∈ᵗ_) (sym pv) (∈→ m)
```

<!--en-->
**Lemma** (`all-small`{.Agda}) The bounded universal quantification of `B`{.Agda} over `v`{.Agda} has a small copy, the quantification `∀[ x ∶ X ] Q (ix x) .fst`{.Agda} over the indices. From the bounded statement, instantiate at the member given by `mem`{.Agda}. Conversely, a member `z`{.Agda} is merely an index by `out`{.Agda}; the goal `B z`{.Agda} is stable, hence null at level `ℓ`{.Agda} by `lowerNull`{.Agda}, so `rec♯`{.Agda} eliminates that sheaf existential and the conclusion at the index is transported to `z`{.Agda}.
<!--zh-->
**引理** (`all-small`{.Agda}) `B`{.Agda} 在 `v`{.Agda} 上的有界全称量化有小副本，即对索引的量化 `∀[ x ∶ X ] Q (ix x) .fst`{.Agda}。由有界陈述出发，在 `mem`{.Agda} 给出的元素处实例化即可。反过来，由 `out`{.Agda}，元素 `z`{.Agda} 单纯地是某个索引的像；目标 `B z`{.Agda} 是稳定的，由 `lowerNull`{.Agda} 在等级 `ℓ`{.Agda} 上是零化的，所以 `rec♯`{.Agda} 消去这个层化存在量化，再把索引处的结论传输到 `z`{.Agda}。
<!--ja-->
**補題** (`all-small`{.Agda}) `v`{.Agda} 上の `B`{.Agda} の有界全称量化は小さな複製をもつ。添字にわたる量化 `∀[ x ∶ X ] Q (ix x) .fst`{.Agda} である。有界な言明からは、`mem`{.Agda} が与える要素で具体化すればよい。逆に、`out`{.Agda} により要素 `z`{.Agda} はある添字の像である。目標 `B z`{.Agda} は安定なので `lowerNull`{.Agda} によりレベル `ℓ`{.Agda} で零化的であり、`rec♯`{.Agda} がその層化存在量化を消去し、添字での結論を `z`{.Agda} へ運ぶ。
<!--/-->

```agda
    all-small : hasSize ℓ ((∀̃[ z ∶ V♯ ] (z ∈ v) ⇒̃ B z) .fst)
    all-small = copy ((∀̃[ z ∶ V♯ ] (z ∈ v) ⇒̃ B z) .fst) (∀[ x ∶ X ] Q (ix x) .fst)
      (λ H x → equivFun (Q (ix x) .snd) (H (ix x) (mem x)))
      (λ K z m → rec♯ (B z .fst) (lowerNull (B z .fst) (B z .snd))
          (λ u → subst (λ z → ⟨ B z ⟩♯) (u .snd) (invEq (Q (ix (u .fst)) .snd) (K (u .fst)))) (out z m))
```

<!--en-->
**Lemma** (`some-small`{.Agda}) The bounded existence of `B`{.Agda} over `v`{.Agda}, the reflection of a Σ type, has as its small copy the double negation `¬ ¬ W`{.Agda} of the mere existence `W`{.Agda} of an index at which the copy of `B`{.Agda} holds. From the bounded existence: under a refutation `k`{.Agda} of `W`{.Agda}, a witness `u`{.Agda} gives an index by `out`{.Agda}, and that index would contradict `k`{.Agda}, which `absurd♯`{.Agda} derives under the sheaf existential.
<!--zh-->
**引理** (`some-small`{.Agda}) `B`{.Agda} 在 `v`{.Agda} 上的有界存在是一个 Σ 类型的反射，它的小副本是双重否定 `¬ ¬ W`{.Agda}，其中 `W`{.Agda} 是「有某个索引使 `B`{.Agda} 的副本成立」的单纯存在。从有界存在出发：在 `W`{.Agda} 的反驳 `k`{.Agda} 之下，见证 `u`{.Agda} 由 `out`{.Agda} 给出一个索引，而这个索引会与 `k`{.Agda} 矛盾，`absurd♯`{.Agda} 在层化存在量化之下导出这个矛盾。
<!--ja-->
**補題** (`some-small`{.Agda}) `v`{.Agda} 上の `B`{.Agda} の有界な存在は Σ 型の反射であり、その小さな複製は二重否定 `¬ ¬ W`{.Agda} である。ここで `W`{.Agda} は、`B`{.Agda} の複製が成り立つ添字が単に存在することである。有界な存在からは次のようにする。`W`{.Agda} の反駁 `k`{.Agda} のもとで、証人 `u`{.Agda} は `out`{.Agda} により添字を与え、その添字は `k`{.Agda} に矛盾する。`absurd♯`{.Agda} がこの矛盾を層化存在量化のもとで導く。
<!--/-->

```agda
    some-small : hasSize ℓ (¬¬♯ (Σ[ z ∶ V♯ ] ⟨ (z ∈ v) ∧̃ B z ⟩♯) .fst)
    some-small = copy (¬¬♯ (Σ[ z ∶ V♯ ] ⟨ (z ∈ v) ∧̃ B z ⟩♯) .fst) (¬ ¬ W)
      (λ nn k → nn (rec₁ isProp⊥ λ u → absurd♯
         (λ w → k ∣ w .fst , equivFun (Q (ix (w .fst)) .snd) (subst (λ z → ⟨ B z ⟩♯) (sym (w .snd)) (u .snd .snd)) ∣₁)
         (out (u .fst) (u .snd .fst))))
```

<!--en-->
In the other direction, a refutation `k`{.Agda} of the bounded existence refutes `W`{.Agda}: an index `w .fst`{.Agda} with its proof gives the member `ix (w .fst)`{.Agda} of `v`{.Agda} by `mem`{.Agda}, at which `B`{.Agda} holds by the inverse of the copy.
<!--zh-->
另一个方向上，有界存在的反驳 `k`{.Agda} 也反驳 `W`{.Agda}：索引 `w .fst`{.Agda} 连同其证明，由 `mem`{.Agda} 给出 `v`{.Agda} 的元素 `ix (w .fst)`{.Agda}，而由副本的逆映射，`B`{.Agda} 在该元素处成立。
<!--ja-->
もう一方の向きでは、有界な存在の反駁 `k`{.Agda} は `W`{.Agda} を反駁する。添字 `w .fst`{.Agda} とその証明は、`mem`{.Agda} により `v`{.Agda} の要素 `ix (w .fst)`{.Agda} を与え、複製の逆写像によりそこで `B`{.Agda} が成り立つ。
<!--/-->

```agda
      (λ nn k → nn (rec₁ isProp⊥ λ w → k ∣ ix (w .fst) , mem (w .fst) , invEq (Q (ix (w .fst)) .snd) (w .snd) ∣₁))
```

<!--en-->
The proposition `W`{.Agda} is the mere existence of an index satisfying the small copy of `B`{.Agda}. It lives at level `ℓ`{.Agda}, and so does its double negation.
<!--zh-->
命题 `W`{.Agda} 是「有满足 `B`{.Agda} 的小副本的索引」的单纯存在。它位于等级 `ℓ`{.Agda}，它的双重否定也是。
<!--ja-->
命題 `W`{.Agda} は、`B`{.Agda} の小さな複製を満たす添字が単に存在することである。それはレベル `ℓ`{.Agda} にあり、その二重否定も同様である。
<!--/-->

```agda
      where
      W : hProp ℓ
      W = ∃[ x ∶ X ] Q (ix x) .fst
```

</div>
</details>

<!--en-->
**Lemma** (`Δ₀-small`{.Agda}) For a `Δ₀`{.Agda} formula `φ`{.Agda} and an environment `γ`{.Agda}, the stable truth value of `φ`{.Agda} at `γ`{.Agda} has a small copy. The proof follows the derivation of `Δ₀ φ`{.Agda}. The atomic formulas are small by `∈-small`{.Agda} and `≈-small`{.Agda}, applied to the values of the two terms.
<!--zh-->
**引理** (`Δ₀-small`{.Agda}) 对 `Δ₀`{.Agda} 公式 `φ`{.Agda} 与环境 `γ`{.Agda}，`φ`{.Agda} 在 `γ`{.Agda} 处的稳定真值有小副本。证明沿 `Δ₀ φ`{.Agda} 的推导进行。原子公式由 `∈-small`{.Agda} 与 `≈-small`{.Agda} 作用于两个词项的值而是小的。
<!--ja-->
**補題** (`Δ₀-small`{.Agda}) `Δ₀`{.Agda} の論理式 `φ`{.Agda} と環境 `γ`{.Agda} について、`γ`{.Agda} での `φ`{.Agda} の安定な真理値は小さな複製をもつ。証明は `Δ₀ φ`{.Agda} の導出に沿う。原子論理式は、二つの項の値に `∈-small`{.Agda} と `≈-small`{.Agda} を適用して小さい。
<!--/-->

```agda
  Δ₀-small : ∀ {n} {φ : Formula V♯ n} → Δ₀ φ → (γ : Vec V♯ n) → hasSize ℓ ((γ ⊨ φ) .fst)
  Δ₀-small (δ-∈ {t = t} {u}) γ = ∈-small (⟦ t ⟧ γ) (⟦ u ⟧ γ)
  Δ₀-small (δ-≐ {t = t} {u}) γ = ≈-small (⟦ t ⟧ γ) (⟦ u ⟧ γ)
```

<!--en-->
The connectives use the copies of their parts, given by the induction hypotheses. The false formula has the false proposition `⊥`{.Agda} as its copy.
<!--zh-->
联结词使用其各部分的副本，这些副本由归纳假设给出。假公式以假命题 `⊥`{.Agda} 为副本。
<!--ja-->
結合子は、帰納法の仮定が与える各部分の複製を使う。偽の論理式は偽の命題 `⊥`{.Agda} を複製とする。
<!--/-->

```agda
  Δ₀-small (δ-∧ {φ = φ} {ψ} dφ dψ) γ = ∧-copy ((γ ⊨ φ) .fst) ((γ ⊨ ψ) .fst) (Δ₀-small dφ γ) (Δ₀-small dψ γ)
  Δ₀-small (δ-∨ {φ = φ} {ψ} dφ dψ) γ = ∨-copy ((γ ⊨ φ) .fst) ((γ ⊨ ψ) .fst) (Δ₀-small dφ γ) (Δ₀-small dψ γ)
  Δ₀-small (δ-⇒ {φ = φ} {ψ} dφ dψ) γ = ⇒-copy ((γ ⊨ φ) .fst) ((γ ⊨ ψ) .fst) (Δ₀-small dφ γ) (Δ₀-small dψ γ)
  Δ₀-small δ-⊥ γ = copy ((γ ⊨ ⊥̇) .fst) ⊥ ⊥*-rec ⊥*-rec
```

<!--en-->
A bounded quantifier `∀̇∈ t φ`{.Agda} or `∃̇∈ t φ`{.Agda} ranges over the members of the set `⟦ t ⟧ γ`{.Agda}. By `byPresentation`{.Agda} that set may be taken as `sett X ix`{.Agda}, and `Bounded.all-small`{.Agda} or `Bounded.some-small`{.Agda} applies to the body in the extended environment, whose copies come from the induction hypothesis.
<!--zh-->
有界量词 `∀̇∈ t φ`{.Agda} 或 `∃̇∈ t φ`{.Agda} 遍历集合 `⟦ t ⟧ γ`{.Agda} 的元素。由 `byPresentation`{.Agda}，可以把这个集合取为 `sett X ix`{.Agda}，再把 `Bounded.all-small`{.Agda} 或 `Bounded.some-small`{.Agda} 用于扩展环境中的公式体，其副本来自归纳假设。
<!--ja-->
有界量化子 `∀̇∈ t φ`{.Agda} または `∃̇∈ t φ`{.Agda} は集合 `⟦ t ⟧ γ`{.Agda} の要素にわたる。`byPresentation`{.Agda} によりその集合を `sett X ix`{.Agda} としてよく、拡張された環境での本体に `Bounded.all-small`{.Agda} または `Bounded.some-small`{.Agda} を適用する。本体の複製は帰納法の仮定から来る。
<!--/-->

```agda
  Δ₀-small (δ-∀∈ {t = t} {φ} dφ) γ = byPresentation (⟦ t ⟧ γ) (γ ⊨ ∀̇∈ t φ) λ X ix pv →
    Bounded.all-small (⟦ t ⟧ γ) X ix pv (λ x → (x ∷ γ) ⊨ φ) (λ x → Δ₀-small dφ (x ∷ γ))
  Δ₀-small (δ-∃∈ {t = t} {φ} dφ) γ = byPresentation (⟦ t ⟧ γ) (γ ⊨ ∃̇∈ t φ) λ X ix pv →
    Bounded.some-small (⟦ t ⟧ γ) X ix pv (λ x → (x ∷ γ) ⊨ φ) (λ x → Δ₀-small dφ (x ∷ γ))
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
**Corollary** (`describe`{.Agda}) Under the description principle, a set described uniquely up to double negation exists as data. This is the definite description of the stable reading. In the vocabulary of the structure chapter, the stable truth values over the carrier `V♯`{.Agda} extract unique witnesses (`Extracts`{.Agda}): the two statements have the same shape, because existence in `stableTruth`{.Agda} is the reflection `¬¬♯`{.Agda} of a Σ type.
<!--zh-->
**推论** (`describe`{.Agda}) 在描述原理之下，在双重否定意义下被唯一刻画的集合作为数据存在。这就是稳定读法中的限定摹状词。用结构一章的词汇来说，载体 `V♯`{.Agda} 上的稳定真值能提取唯一的见证 (`Extracts`{.Agda})：两个陈述形状相同，因为 `stableTruth`{.Agda} 中的存在是 Σ 类型的反射 `¬¬♯`{.Agda}。
<!--ja-->
**系** (`describe`{.Agda}) 記述原理のもとでは、二重否定の意味で一意に記述される集合はデータとして存在する。これが安定な読み方における確定記述である。構造の章の語彙でいえば、台 `V♯`{.Agda} の上の安定な真理値は一意な証人を取り出す (`Extracts`{.Agda})。`stableTruth`{.Agda} における存在は Σ 型の反射 `¬¬♯`{.Agda} なので、二つの言明は同じ形をしている。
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
Description→StableResizing {ℓ} ds = Separated V♯ ds one ∅ (λ y → Stable.∈-small ∅ y .fst) s₀ s₁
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
  s₀ : ⟨ Stable.∈-small ∅ one .fst ⟩
  s₀ = equivFun (Stable.∈-small ∅ one .snd) (Stable.∈← ∣ tt* , refl ∣♯)
```

<!--en-->
The predicate fails at `∅`{.Agda}: a member of the empty set would have an index in the empty type, which `absurd♯`{.Agda} refutes under the sheaf existential.
<!--zh-->
谓词在 `∅`{.Agda} 处不成立：空集的元素将有一个位于空类型中的索引，`absurd♯`{.Agda} 在层化存在量化之下反驳它。
<!--ja-->
述語は `∅`{.Agda} では成り立たない。空集合の要素は空型の中に添字をもつことになり、`absurd♯`{.Agda} がそれを層化存在量化のもとで反駁する。
<!--/-->

```agda
  s₁ : ⟨ Stable.∈-small ∅ ∅ .fst ⟩ → ⊥₀
  s₁ t = absurd♯ (λ u → ⊥*-rec (u .fst)) (Stable.∈→ (invEq (Stable.∈-small ∅ ∅ .snd) t))
```

<!--en-->
## Recap

The stable reading of the hierarchy costs nothing at the level of truth values: equality and membership are stable because they have small copies, the module `Stable`{.Agda} packages them as the structure `Stable.𝒮ᵥ`{.Agda}, and every `Δ₀`{.Agda} formula keeps a small copy. What the reading cannot provide for free is unbounded existence as data. The description principle `Description ℓ`{.Agda} supplies it: the hierarchy is a sheaf one level up, which is the same as the extraction principle for `V♯`{.Agda} and gives the definite descriptions `describe`{.Agda}. It is a property of one carrier, placed between two principles about propositions: null resizing implies it (`NullResizing→Description`{.Agda}), and it implies stable resizing (`Description→StableResizing`{.Agda}). The book assumes the principle itself, together with Ω♯-resizing; both follow from propositional resizing and Ω-resizing taken together.

| Statement | Cost |
| --- | --- |
| stable identity `stable≡V♯`{.Agda} | none |
| stable atoms and `Stable.𝒮ᵥ`{.Agda} | none |
| small copies of `Δ₀`{.Agda} formulas `Stable.Δ₀-small`{.Agda} | none |
| definite descriptions `describe`{.Agda} | the description principle |
| stable resizing `Description→StableResizing`{.Agda} | the description principle |
: What the stable reading of the hierarchy costs
<!--zh-->
## 小结

累积层级的稳定读法在真值层面不花任何代价：相等与成员关系有小副本，因而是稳定的；模块 `Stable`{.Agda} 把它们包装为结构 `Stable.𝒮ᵥ`{.Agda}；每个 `Δ₀`{.Agda} 公式都保有小副本。这种读法不能免费提供的，是作为数据的无界存在。描述原理 `Description ℓ`{.Agda} 提供它：累积层级是高一级的层，这与 `V♯`{.Agda} 的提取原理相同，并给出限定摹状词 `describe`{.Agda}。它是一个载体的性质，位于两条关于命题的原理之间：零化命题降级蕴涵它 (`NullResizing→Description`{.Agda})，它又蕴涵稳定命题降级 (`Description→StableResizing`{.Agda})。本书假设的是这条原理本身，以及 Ω♯ 降级；二者都由命题降级与 Ω 降级合起来推出。

| 陈述 | 代价 |
| --- | --- |
| 稳定的相等 `stable≡V♯`{.Agda} | 无 |
| 稳定原子与 `Stable.𝒮ᵥ`{.Agda} | 无 |
| `Δ₀`{.Agda} 公式的小副本 `Stable.Δ₀-small`{.Agda} | 无 |
| 限定摹状词 `describe`{.Agda} | 描述原理 |
| 稳定命题降级 `Description→StableResizing`{.Agda} | 描述原理 |
: 累积层级的稳定读法的代价
<!--ja-->
## まとめ

累積階層の安定な読み方は、真理値の段では代価がない。相等と帰属は小さな複製をもつので安定であり、モジュール `Stable`{.Agda} がそれらを構造 `Stable.𝒮ᵥ`{.Agda} にまとめ、`Δ₀`{.Agda} の論理式はどれも小さな複製を保つ。この読み方が無償で与えられないのは、データとしての有界でない存在である。記述原理 `Description ℓ`{.Agda} がそれを与える。累積階層は一つ上のレベルの層であり、これは `V♯`{.Agda} の抽出原理と同じことであって、確定記述 `describe`{.Agda} を与える。それは一つの台の性質であり、命題についての二つの原理の間に位置する。零化命題リサイズはそれを導き (`NullResizing→Description`{.Agda})、それは安定命題リサイズを導く (`Description→StableResizing`{.Agda})。本書が仮定するのはこの原理そのものと Ω♯ リサイズであり、どちらも命題リサイズと Ω リサイズを合わせたものから従う。

| 言明 | 代価 |
| --- | --- |
| 安定な相等 `stable≡V♯`{.Agda} | なし |
| 安定な原子と `Stable.𝒮ᵥ`{.Agda} | なし |
| `Δ₀`{.Agda} の論理式の小さな複製 `Stable.Δ₀-small`{.Agda} | なし |
| 確定記述 `describe`{.Agda} | 記述原理 |
| 安定命題リサイズ `Description→StableResizing`{.Agda} | 記述原理 |
: 累積階層の安定な読み方の代価
<!--/-->
