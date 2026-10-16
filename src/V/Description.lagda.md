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
The stable reading is the logic in which the book states set theory. Its truth values are the stable propositions `Ω♯ (ℓ-suc ℓ)`{.Agda}, at the level of the sets of the cumulative hierarchy `V♯`{.Agda}, and classical logic holds in it at no cost. What does it cost to read the hierarchy in this logic? Equality and membership of sets cost nothing: they are null propositions with small copies, hence stable propositions at level `ℓ-suc ℓ`{.Agda}. Existence is different. A set described uniquely up to double negation is the solution of a predicate whose solutions form an irrefutable proposition at level `ℓ-suc ℓ`{.Agda}. The gluing constructor of `V♯`{.Agda} glues only along propositions at level `ℓ`{.Agda}. The [description principle]{.term-intro #description-principle} assumes the missing gluing: the hierarchy is a sheaf one level up.

We first give the hierarchy its stable structure `𝒮̄ᵥ`{.Agda}. We then state the principle, show that it is equivalent to obtaining every uniquely described set as data, and place it between null resizing and stable resizing. Finally we use it to obtain least ordinals as data.

The chapter has no parameters. Its definitions fix a universe level `ℓ`{.Agda} where they need one, and its last section is a module that also takes an instance of Ω♯-resizing.
<!--zh-->
稳定读法是本书陈述集合论所用的逻辑。它的真值是稳定命题 `Ω♯ (ℓ-suc ℓ)`{.Agda}，与累积层级 `V♯`{.Agda} 中的集合位于同一等级，经典逻辑在其中无需代价地成立。用这种逻辑来读累积层级，要付出什么代价？集合之间的相等与成员关系不花代价：它们是有小副本的零化命题，因而是等级 `ℓ-suc ℓ`{.Agda} 上的稳定命题。存在则不同。在双重否定意义下被唯一刻画的集合是某个谓词的解，这个谓词的解构成等级 `ℓ-suc ℓ`{.Agda} 上的不可反驳命题，而 `V♯`{.Agda} 的粘合构造子只沿等级 `ℓ`{.Agda} 的命题粘合。[描述原理]{.term-intro #description-principle}假设的正是所缺的这种粘合：累积层级是高一级的层。

我们先为累积层级给出稳定结构 `𝒮̄ᵥ`{.Agda}，再陈述这条原理，证明它等价于把每个被唯一刻画的集合作为数据给出，并把它放在零化命题降级与稳定命题降级之间；最后用它把最小序数作为数据取出。

本章没有参数。各定义在需要时自己固定宇宙等级 `ℓ`{.Agda}，最后一节是一个还以 Ω♯ 降级的实例为参数的模块。
<!--ja-->
安定な読み方は、本書が集合論を述べる論理である。その真理値は安定な命題 `Ω♯ (ℓ-suc ℓ)`{.Agda} であって、累積階層 `V♯`{.Agda} の集合と同じレベルにあり、そこでは古典論理が代価なしに成り立つ。累積階層をこの論理で読むと、何が代価になるだろうか。集合の相等と帰属には代価がない。これらは小さな複製をもつ零化命題なので、レベル `ℓ-suc ℓ`{.Agda} の安定な命題である。存在は事情が異なる。二重否定の意味で一意に記述される集合はある述語の解であり、その述語の解はレベル `ℓ-suc ℓ`{.Agda} の反論不能な命題をなす。ところが `V♯`{.Agda} の貼り合わせの構成子は、レベル `ℓ`{.Agda} の命題に沿ってしか貼り合わせない。[記述原理]{.term-intro #description-principle}は、欠けているこの貼り合わせを仮定する。すなわち、累積階層は一つ上のレベルの層である。

まず累積階層に安定な構造 `𝒮̄ᵥ`{.Agda} を与え、次にこの原理を述べ、それが一意に記述されるすべての集合をデータとして得ることと同値であることを示し、零化命題リサイズと安定命題リサイズの間に位置づける。最後に、それを使って最小の順序数をデータとして得る。

本章はパラメータをもたない。各定義は必要なところで宇宙レベル `ℓ`{.Agda} を固定し、最後の節は Ω♯ リサイズの実例も引数にとるモジュールである。
<!--/-->

<!--en-->
## Stable identity

The equality atom of the stable reading must be a stable proposition. Are two sets that are not unequal equal? The answer needs no assumption. The type of paths between two sets is a null proposition (`nullPath`{.Agda}) with a small copy, the bisimulation (`locallySmall`{.Agda}). A null proposition with a small copy is stable (`null→stableˢ`{.Agda}).

**Lemma** (`stable≡V♯`{.Agda}) At every level `ℓ`{.Agda}, the hierarchy `V♯ {ℓ}`{.Agda} has stable identity: for sets `x`{.Agda} and `y`{.Agda}, a double negation of `x ≡ y`{.Agda} gives `x ≡ y`{.Agda}.
<!--zh-->
## 稳定的相等

稳定读法中的相等原子必须是稳定命题。不是不相等的两个集合是否相等？回答不需要任何假设。两个集合之间的路径类型是零化命题 (`nullPath`{.Agda})，它有小副本，即互模拟 (`locallySmall`{.Agda})，而有小副本的零化命题是稳定的 (`null→stableˢ`{.Agda})。

**引理** (`stable≡V♯`{.Agda}) 在每个等级 `ℓ`{.Agda} 上，累积层级 `V♯ {ℓ}`{.Agda} 都有稳定的相等：对集合 `x`{.Agda} 与 `y`{.Agda}，`x ≡ y`{.Agda} 的双重否定给出 `x ≡ y`{.Agda}。
<!--ja-->
## 安定な相等

安定な読み方の相等の原子は、安定な命題でなければならない。等しくないことのない二つの集合は等しいだろうか。答えに仮定は要らない。二つの集合の間のパスの型は零化命題であり (`nullPath`{.Agda})、双模倣という小さな複製をもつ (`locallySmall`{.Agda})。そして小さな複製をもつ零化命題は安定である (`null→stableˢ`{.Agda})。

**補題** (`stable≡V♯`{.Agda}) どのレベル `ℓ`{.Agda} でも、累積階層 `V♯ {ℓ}`{.Agda} は安定な相等をもつ。すなわち集合 `x`{.Agda} と `y`{.Agda} について、`x ≡ y`{.Agda} の二重否定から `x ≡ y`{.Agda} が得られる。
<!--/-->

```agda
stable≡V♯ : ∀ {ℓ} → Stable≡ (V♯ {ℓ})
stable≡V♯ x y = null→stableˢ (Path♯ x y) (locallySmall x y) (nullPath x y)
```

<!--en-->
## The stable structure

The hierarchy chapter gave `V♯`{.Agda} the structure `𝒮̃ᵥ`{.Agda}, whose truth values are null propositions one level up, tested at level `ℓ`{.Agda}. It gives the strong form of the propositions of set theory, which implies their stable form. The stable reading needs a second structure on the same carrier, with truth values in `Ω♯ (ℓ-suc ℓ)`{.Agda}. In a module that fixes the level `ℓ`{.Agda}, we first show that membership is stable. We then define the two stable atoms with the maps that read them, give stable membership its small copy, and assemble the structure `𝒮̄ᵥ`{.Agda}.
<!--zh-->
## 稳定结构

累积层级一章给 `V♯`{.Agda} 配备了结构 `𝒮̃ᵥ`{.Agda}，其真值是在等级 `ℓ`{.Agda} 上检验的高一级零化命题。它给出集合论命题的强形式，强形式推出这些命题的稳定形式。稳定读法需要同一载体上的第二个结构，其真值位于 `Ω♯ (ℓ-suc ℓ)`{.Agda}。在一个固定等级 `ℓ`{.Agda} 的模块中，我们先证明成员关系是稳定的，再定义两个稳定原子及读取它们的映射，然后为稳定的成员关系给出小副本，最后组装出结构 `𝒮̄ᵥ`{.Agda}。
<!--ja-->
## 安定な構造

累積階層の章は `V♯`{.Agda} に構造 `𝒮̃ᵥ`{.Agda} を与えた。その真理値は、レベル `ℓ`{.Agda} で検査される一つ上の零化命題である。この構造は集合論の命題の強い形を与え、強い形はその安定な形を導く。安定な読み方には、同じ台の上の、`Ω♯ (ℓ-suc ℓ)`{.Agda} に真理値をとる第二の構造が要る。レベル `ℓ`{.Agda} を固定するモジュールの中で、まず帰属が安定であることを示し、次に二つの安定な原子とそれを読む写像を定め、安定な帰属に小さな複製を与え、最後に構造 `𝒮̄ᵥ`{.Agda} を組み立てる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ : Level} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Membership as a type, `x ∈ᵗ y`{.Agda}, is taken from the structure `V.Hierarchy.𝒮̃ᵥ`{.Agda} of the strong form: it is the underlying type of the membership truth value of that structure.
<!--zh-->
成员关系的类型 `x ∈ᵗ y`{.Agda} 取自强形式的结构 `V.Hierarchy.𝒮̃ᵥ`{.Agda}：它是该结构中成员关系真值的底层类型。
<!--ja-->
帰属の型 `x ∈ᵗ y`{.Agda} は、強い形の構造 `V.Hierarchy.𝒮̃ᵥ`{.Agda} から取る。これはその構造の帰属の真理値の基礎型である。
<!--/-->

```agda
  open TruthView (V.Hierarchy.𝒮̃ᵥ {ℓ}) (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
**Lemma** (`stable∈`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, a double negation of `x ∈ᵗ y`{.Agda} gives `x ∈ᵗ y`{.Agda}: membership is stable. The hierarchy chapter gives membership a small copy `s`{.Agda} (`V.Hierarchy.∈-small`{.Agda}), a proposition `s .fst`{.Agda} at level `ℓ`{.Agda} with an equivalence `s .snd`{.Agda} from `x ∈ᵗ y`{.Agda} to it. The copy is null at its own level by `∈-smallNull`{.Agda}, hence stable by `null→stable`{.Agda}. Through the equivalence, a double negation of the membership becomes a double negation of the copy. Stability gives a proof of the copy, and the inverse `invEq (s .snd)`{.Agda} brings it back to membership.
<!--zh-->
**引理** (`stable∈`{.Agda}) 对集合 `x`{.Agda} 与 `y`{.Agda}，`x ∈ᵗ y`{.Agda} 的双重否定给出 `x ∈ᵗ y`{.Agda}：成员关系是稳定的。累积层级一章为成员关系给出了小副本 `s`{.Agda} (`V.Hierarchy.∈-small`{.Agda})，即等级 `ℓ`{.Agda} 上的命题 `s .fst`{.Agda}，连同从 `x ∈ᵗ y`{.Agda} 到它的等价 `s .snd`{.Agda}。由 `∈-smallNull`{.Agda}，副本在自身等级上是零化的，因而由 `null→stable`{.Agda} 是稳定的。成员关系的双重否定经这个等价变为副本的双重否定；稳定性给出副本的证明，逆映射 `invEq (s .snd)`{.Agda} 再把它带回成员关系。
<!--ja-->
**補題** (`stable∈`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} について、`x ∈ᵗ y`{.Agda} の二重否定から `x ∈ᵗ y`{.Agda} が得られる。すなわち帰属は安定である。累積階層の章は帰属に小さな複製 `s`{.Agda} を与えた (`V.Hierarchy.∈-small`{.Agda})。これはレベル `ℓ`{.Agda} の命題 `s .fst`{.Agda} と、`x ∈ᵗ y`{.Agda} からそれへの同値 `s .snd`{.Agda} からなる。複製は `∈-smallNull`{.Agda} により自分のレベルで零化的であり、したがって `null→stable`{.Agda} により安定である。帰属の二重否定はこの同値によって複製の二重否定になり、安定性が複製の証明を与え、逆写像 `invEq (s .snd)`{.Agda} がそれを帰属へ戻す。
<!--/-->

```agda
  stable∈ : (x y : V♯ {ℓ}) → ((x ∈ᵗ y → ⊥₀) → ⊥₀) → x ∈ᵗ y
  stable∈ x y nn = invEq (s .snd) (null→stable (s .fst , ∈-smallNull x y) λ k → nn λ m → k (equivFun (s .snd) m))
    where
    s : hasSize ℓ (x ∈ᵗ y , isProp∈ᵗ x y)
    s = V.Hierarchy.∈-small x y
```

<!--en-->
**Construction** (`_≈_`{.Agda} `_∈_`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, the stable atoms have the same underlying types as the atoms of the hierarchy chapter; only their certificates change. A stable proposition is null at its own level (`stable→null`{.Agda}), so each atom is a truth value of `Ω♯ (ℓ-suc ℓ)`{.Agda}.

- `_≈_`{.Agda} is the path type `Path♯ x y`{.Agda}, stable by `stable≡V♯`{.Agda}.
- `_∈_`{.Agda} is the membership type `x ∈ᵗ y`{.Agda}, stable by `stable∈`{.Agda}.

Both atoms are sealed with `opaque`{.Agda} where they are defined, together with the maps that read them. Consumers use only those maps and never unfold the atoms, so the atoms stay small terms when structures built from them are copied through module applications.
<!--zh-->
**构造** (`_≈_`{.Agda} `_∈_`{.Agda}) 对集合 `x`{.Agda} 与 `y`{.Agda}，稳定原子与累积层级一章的原子有相同的底层类型，改变的只是它们的证书。稳定命题在自身等级上是零化的 (`stable→null`{.Agda})，所以每个原子都是 `Ω♯ (ℓ-suc ℓ)`{.Agda} 的真值。

- `_≈_`{.Agda} 是路径类型 `Path♯ x y`{.Agda}，由 `stable≡V♯`{.Agda} 知其稳定。
- `_∈_`{.Agda} 是成员关系类型 `x ∈ᵗ y`{.Agda}，由 `stable∈`{.Agda} 知其稳定。

两个原子都在定义处用 `opaque`{.Agda} 封住，读取它们的映射也在同一处。使用者只经由这些映射，从不展开原子，因此由原子构成的结构经模块应用复制时，原子仍是小的项。
<!--ja-->
**構成** (`_≈_`{.Agda} `_∈_`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} に対し、安定な原子は累積階層の章の原子と同じ基礎型をもつ。変わるのはその証明書だけである。安定な命題は自分のレベルで零化的である (`stable→null`{.Agda}) ので、各原子は `Ω♯ (ℓ-suc ℓ)`{.Agda} の真理値である。

- `_≈_`{.Agda} はパスの型 `Path♯ x y`{.Agda} であり、`stable≡V♯`{.Agda} により安定である。
- `_∈_`{.Agda} は帰属の型 `x ∈ᵗ y`{.Agda} であり、`stable∈`{.Agda} により安定である。

二つの原子は、それを読む写像とともに、定義の場所で `opaque`{.Agda} によって封じられる。使用者はこれらの写像だけを使い、原子を展開しないので、原子から作った構造がモジュールの適用を通して複製されても、原子は小さな項のままである。
<!--/-->

```agda
  infix 20 _≈_ _∈_
  opaque
    _≈_ _∈_ : V♯ {ℓ} → V♯ {ℓ} → Ω♯ (ℓ-suc ℓ)
    x ≈ y = Path♯ x y , stable→null (ℓ-suc ℓ) (Path♯ x y) (stable≡V♯ x y)
    x ∈ y = (x ∈ᵗ y , isProp∈ᵗ x y) , stable→null (ℓ-suc ℓ) (x ∈ᵗ y , isProp∈ᵗ x y) (stable∈ x y)
```

<!--en-->
**Construction** (`≈→`{.Agda} `≈←`{.Agda}) Inside the seal, a stable equality of `x`{.Agda} and `y`{.Agda} is a path `x ≡ y`{.Agda}, and conversely.

- `≈→`{.Agda} reads a path off a stable equality.
- `≈←`{.Agda} turns a path into a stable equality.
<!--zh-->
**构造** (`≈→`{.Agda} `≈←`{.Agda}) 在封装内部，`x`{.Agda} 与 `y`{.Agda} 的稳定相等就是路径 `x ≡ y`{.Agda}，反之亦然。

- `≈→`{.Agda} 从稳定的相等读出路径。
- `≈←`{.Agda} 把路径变成稳定的相等。
<!--ja-->
**構成** (`≈→`{.Agda} `≈←`{.Agda}) 封印の内側では、`x`{.Agda} と `y`{.Agda} の安定な相等はパス `x ≡ y`{.Agda} であり、逆も成り立つ。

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
**Construction** (`∈→`{.Agda} `∈←`{.Agda}) In the same way, a stable membership is a membership `x ∈ᵗ y`{.Agda} of the hierarchy chapter, and conversely.

- `∈→`{.Agda} reads a membership off a stable membership.
- `∈←`{.Agda} turns a membership into a stable membership.
<!--zh-->
**构造** (`∈→`{.Agda} `∈←`{.Agda}) 同样，稳定的成员关系就是累积层级一章的成员关系 `x ∈ᵗ y`{.Agda}，反之亦然。

- `∈→`{.Agda} 从稳定的成员关系读出成员关系。
- `∈←`{.Agda} 把成员关系变成稳定的成员关系。
<!--ja-->
**構成** (`∈→`{.Agda} `∈←`{.Agda}) 同様に、安定な帰属は累積階層の章の帰属 `x ∈ᵗ y`{.Agda} であり、逆も成り立つ。

- `∈→`{.Agda} は安定な帰属から帰属を読み取る。
- `∈←`{.Agda} は帰属を安定な帰属に変える。
<!--/-->

```agda
    ∈→ : {x y : V♯ {ℓ}} → ⟨ x ∈ y ⟩♯ → x ∈ᵗ y
    ∈→ m = m
    ∈← : {x y : V♯ {ℓ}} → x ∈ᵗ y → ⟨ x ∈ y ⟩♯
    ∈← m = m
```

<!--en-->
**Construction** (`stable∈-small`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, stable membership has a small copy: the copy `V.Hierarchy.∈-small x y`{.Agda} of its underlying type.
<!--zh-->
**构造** (`stable∈-small`{.Agda}) 对集合 `x`{.Agda} 与 `y`{.Agda}，稳定的成员关系有小副本，就是其底层类型的副本 `V.Hierarchy.∈-small x y`{.Agda}。
<!--ja-->
**構成** (`stable∈-small`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} について、安定な帰属は小さな複製をもつ。それは基礎型の複製 `V.Hierarchy.∈-small x y`{.Agda} である。
<!--/-->

```agda
    stable∈-small : (x y : V♯ {ℓ}) → hasSize ℓ ((x ∈ y) .fst)
    stable∈-small = V.Hierarchy.∈-small
```

<!--en-->
**Construction** (`𝒮̄ᵥ`{.Agda}) The stable structure of the hierarchy has carrier `V♯`{.Agda}, a set by `trunc`{.Agda}, and the two stable atoms as its relations. The bar marks the weak form, the stable reading, as the tilde of `𝒮̃ᵥ`{.Agda} marks the strong form.
<!--zh-->
**构造** (`𝒮̄ᵥ`{.Agda}) 累积层级的稳定结构以 `V♯`{.Agda} 为载体 (由 `trunc`{.Agda} 知其为集合)，以两个稳定原子为关系。横线标记弱形式，即稳定读法，正如 `𝒮̃ᵥ`{.Agda} 的波浪号标记强形式。
<!--ja-->
**構成** (`𝒮̄ᵥ`{.Agda}) 累積階層の安定な構造は、`V♯`{.Agda} を台とし (`trunc`{.Agda} により集合である)、二つの安定な原子を関係とする。横線は弱い形、すなわち安定な読み方を表し、`𝒮̃ᵥ`{.Agda} の波線は強い形を表す。
<!--/-->

```agda
  𝒮̄ᵥ : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))
  𝒮̄ᵥ = record { S = V♯ ; isSetS = trunc ; _≈ˢ_ = _≈_ ; _∈ˢ_ = _∈_ }
```

</div>
</details>

<!--en-->
## The principle

Existence is where the stable reading has a cost. Let `φ`{.Agda} be a predicate on sets with values in `Ω♯ (ℓ-suc ℓ)`{.Agda} whose solutions are unique. Suppose that a solution exists in the stable reading, that is, its existence is irrefutable. The solutions form a proposition at level `ℓ-suc ℓ`{.Agda}. To obtain the solution as data, we would glue, along that proposition, the family that sends each solution to its set. The gluing constructor of `V♯`{.Agda} glues only along propositions at level `ℓ`{.Agda}, which is why `V♯`{.Agda} is a sheaf at level `ℓ`{.Agda} for free (`isSheafV♯`{.Agda}). A constructor that glued along every proposition at level `ℓ-suc ℓ`{.Agda} would quantify over `hProp (ℓ-suc ℓ)`{.Agda}, a type at level `ℓ-suc (ℓ-suc ℓ)`{.Agda}. The inductive type would then move up one universe, and the same question would recur one level higher. The property is therefore assumed, not constructed.

**Definition** (`Description`{.Agda}) For a level `ℓ`{.Agda}, the description principle `Description ℓ`{.Agda} says that the hierarchy is a sheaf one level up: a sheaf for the irrefutable propositions at its own level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
## 原理

稳定读法的代价在于存在。设 `φ`{.Agda} 是集合上取值于 `Ω♯ (ℓ-suc ℓ)`{.Agda} 的谓词，它的解唯一，并设在稳定读法中有解，即它的存在不可反驳。这些解构成等级 `ℓ-suc ℓ`{.Agda} 上的命题。要把解作为数据取出，就要沿这个命题粘合「把每个解送到它的集合」的族。`V♯`{.Agda} 的粘合构造子只沿等级 `ℓ`{.Agda} 的命题粘合，这正是 `V♯`{.Agda} 无需代价地成为等级 `ℓ`{.Agda} 上的[层]{.term-ref #sheaf}的原因 (`isSheafV♯`{.Agda})。若有构造子沿等级 `ℓ-suc ℓ`{.Agda} 的每个命题粘合，它就要对位于等级 `ℓ-suc (ℓ-suc ℓ)`{.Agda} 的类型 `hProp (ℓ-suc ℓ)`{.Agda} 量化。于是这个归纳类型要上移一个宇宙，同样的问题又在高一级处出现。因此这个性质是假设的，而不是构造的。

**定义** (`Description`{.Agda}) 给定等级 `ℓ`{.Agda}，描述原理 `Description ℓ`{.Agda} 说：累积层级是高一级的层，即相对于其自身等级 `ℓ-suc ℓ`{.Agda} 上的不可反驳命题是[层]{.term-ref #sheaf}。
<!--ja-->
## 原理

安定な読み方の代価は存在にある。`φ`{.Agda} を、集合上の `Ω♯ (ℓ-suc ℓ)`{.Agda} に値をとる述語で、解が一意であるものとし、安定な読み方で解が存在する、すなわちその存在が反論不能であるとする。解はレベル `ℓ-suc ℓ`{.Agda} の命題をなす。解をデータとして得るには、各解をその集合に送る族を、その命題に沿って貼り合わせればよい。`V♯`{.Agda} の貼り合わせの構成子はレベル `ℓ`{.Agda} の命題に沿ってしか貼り合わせない。だからこそ `V♯`{.Agda} はレベル `ℓ`{.Agda} で無償に層である (`isSheafV♯`{.Agda})。レベル `ℓ-suc ℓ`{.Agda} のすべての命題に沿って貼り合わせる構成子は、レベル `ℓ-suc (ℓ-suc ℓ)`{.Agda} の型 `hProp (ℓ-suc ℓ)`{.Agda} にわたって量化することになる。すると帰納型は一つ上の宇宙へ移り、同じ問いが一つ上のレベルで繰り返される。したがってこの性質は構成されるのではなく仮定される。

**定義** (`Description`{.Agda}) レベル `ℓ`{.Agda} に対し、記述原理 `Description ℓ`{.Agda} は、累積階層が一つ上のレベルの層である、すなわち自分のレベル `ℓ-suc ℓ`{.Agda} の反論不能な命題に関して層であることを述べる。
<!--/-->

```agda
Description : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
Description ℓ = isSheaf (ℓ-suc ℓ) (V♯ {ℓ})
```

<!--en-->
**Theorem** (`Description↔Extraction`{.Agda}) The description principle holds exactly when the hierarchy satisfies the extraction principle: every unique predicate whose solution exists in the stable reading has a solution as data. The chapter on internal classical logic proved this equivalence for every set with stable identity (`isSheaf↔Extraction`{.Agda}). The hierarchy is a set by `trunc`{.Agda} and has stable identity by `stable≡V♯`{.Agda}.
<!--zh-->
**定理** (`Description↔Extraction`{.Agda}) 描述原理成立，恰好当累积层级满足提取原理：每个在稳定读法中有解的唯一谓词都有作为数据的解。内部经典逻辑一章对每个有稳定相等的集合证明了这个等价 (`isSheaf↔Extraction`{.Agda})；累积层级由 `trunc`{.Agda} 是集合，并由 `stable≡V♯`{.Agda} 有稳定的相等。
<!--ja-->
**定理** (`Description↔Extraction`{.Agda}) 記述原理が成り立つのは、累積階層が抽出原理を満たすとき、すなわち安定な読み方で解が存在する一意な述語がすべてデータとしての解をもつとき、ちょうどそのときである。内部古典論理の章は、安定な相等をもつすべての集合についてこの同値を証明した (`isSheaf↔Extraction`{.Agda})。累積階層は `trunc`{.Agda} により集合であり、`stable≡V♯`{.Agda} により安定な相等をもつ。
<!--/-->

```agda
Description↔Extraction : ∀ {ℓ} → (Description ℓ → Extraction (V♯ {ℓ})) × (Extraction (V♯ {ℓ}) → Description ℓ)
Description↔Extraction = isSheaf↔Extraction V♯ trunc stable≡V♯
```

<!--en-->
**Corollary** (`describe`{.Agda}) Under the description principle, a set described uniquely up to double negation exists as data: the stable truth values over the carrier `V♯`{.Agda} extract unique witnesses (`Extracts`{.Agda}). This is the definite description of the stable reading. It is the first half of `Description↔Extraction`{.Agda}, read in the vocabulary of the structure chapter. Existence in `stableTruth`{.Agda} is the double negation of a Σ type, so the two statements unfold to the same type.
<!--zh-->
**推论** (`describe`{.Agda}) 在描述原理之下，在双重否定意义下被唯一刻画的集合作为数据存在：载体 `V♯`{.Agda} 上的稳定真值能提取唯一的见证 (`Extracts`{.Agda})。这就是稳定读法中的限定摹状词。它是 `Description↔Extraction`{.Agda} 的前一半，只是用结构一章的词汇来读：`stableTruth`{.Agda} 中的存在是 Σ 类型的双重否定，所以两个陈述展开后是同一个类型。
<!--ja-->
**系** (`describe`{.Agda}) 記述原理のもとでは、二重否定の意味で一意に記述される集合はデータとして存在する。すなわち、台 `V♯`{.Agda} の上の安定な真理値は一意な証人を取り出す (`Extracts`{.Agda})。これが安定な読み方における確定記述である。これは `Description↔Extraction`{.Agda} の前半を構造の章の語彙で読んだものである。`stableTruth`{.Agda} における存在は Σ 型の二重否定なので、二つの言明は展開すると同じ型になる。
<!--/-->

```agda
describe : ∀ {ℓ} → Description ℓ → Extracts (stableTruth (V♯ {ℓ}))
describe ds = Description↔Extraction .fst ds
```

<!--en-->
## Between two resizing principles

The description principle is not a resizing principle: it speaks about one carrier, not about a universe of propositions. It nevertheless sits between two resizing principles, as the table below shows: null resizing implies it, and it implies stable resizing. The book assumes the principle itself, together with Ω♯-resizing, rather than null resizing, since only the hierarchy has to be a sheaf one level up. Stable resizing is derived from the principle where it is used.

| principle | what it says |
| --- | --- |
| null resizing `NullResizing ℓ`{.Agda} | every null proposition one level up has a small copy |
| the description principle `Description ℓ`{.Agda} | `V♯`{.Agda} is a sheaf one level up |
| stable resizing `StableResizing ℓ`{.Agda} | every stable proposition one level up has a small copy |
: Each principle implies the one below it

**Theorem** (`NullResizing→Description`{.Agda}) For a level `ℓ`{.Agda}, null resizing implies the description principle. Under null resizing, every h-set with stable identity that is a sheaf at level `ℓ`{.Agda} is a sheaf one level up (`NullResizing↔SheafLift`{.Agda}). The hierarchy is such a set: an h-set by `trunc`{.Agda}, a sheaf at level `ℓ`{.Agda} by `isSheafV♯`{.Agda}, with stable identity by `stable≡V♯`{.Agda}.
<!--zh-->
## 两条降级原理之间

描述原理不是降级原理：它谈论的是一个载体，而不是命题的宇宙。尽管如此，如下表所示，它位于两条降级原理之间：零化命题降级蕴涵它，它又蕴涵稳定命题降级。本书假设的是这条原理本身以及 Ω♯ 降级，而不是零化命题降级，因为只有累积层级需要是高一级的层；稳定命题降级则在用到之处由这条原理推出。

| 原理 | 内容 |
| --- | --- |
| 零化命题降级 `NullResizing ℓ`{.Agda} | 高一级的每个零化命题都有小副本 |
| 描述原理 `Description ℓ`{.Agda} | `V♯`{.Agda} 是高一级的层 |
| 稳定命题降级 `StableResizing ℓ`{.Agda} | 高一级的每个稳定命题都有小副本 |
: 每条原理都蕴涵它下面的一条

**定理** (`NullResizing→Description`{.Agda}) 给定等级 `ℓ`{.Agda}，零化命题降级蕴涵描述原理。在零化命题降级之下，每个有稳定相等、且在等级 `ℓ`{.Agda} 上是[层]{.term-ref #sheaf}的 h-集合，都是高一级的层 (`NullResizing↔SheafLift`{.Agda})。累积层级就是这样的集合：由 `trunc`{.Agda} 是 h-集合，由 `isSheafV♯`{.Agda} 是等级 `ℓ`{.Agda} 上的[层]{.term-ref #sheaf}，并由 `stable≡V♯`{.Agda} 有稳定的相等。
<!--ja-->
## 二つのリサイズ原理の間

記述原理はリサイズ原理ではない。それが語るのは命題の宇宙ではなく一つの台である。それでも、下の表のとおり、記述原理は二つのリサイズ原理の間にある。零化命題リサイズは記述原理を導き、記述原理は安定命題リサイズを導く。本書が仮定するのは、零化命題リサイズではなく、この原理そのものと Ω♯ リサイズである。一つ上のレベルの層である必要があるのは累積階層だけだからである。安定命題リサイズは、使う場所でこの原理から導く。

| 原理 | 内容 |
| --- | --- |
| 零化命題リサイズ `NullResizing ℓ`{.Agda} | 一つ上のレベルのすべての零化命題が小さな複製をもつ |
| 記述原理 `Description ℓ`{.Agda} | `V♯`{.Agda} は一つ上のレベルの層である |
| 安定命題リサイズ `StableResizing ℓ`{.Agda} | 一つ上のレベルのすべての安定な命題が小さな複製をもつ |
: 各原理はその下の原理を導く

**定理** (`NullResizing→Description`{.Agda}) レベル `ℓ`{.Agda} に対し、零化命題リサイズは記述原理を導く。零化命題リサイズのもとでは、安定な相等をもち、レベル `ℓ`{.Agda} で層である h-集合はどれも一つ上のレベルの層である (`NullResizing↔SheafLift`{.Agda})。累積階層はそのような集合である。`trunc`{.Agda} により h-集合であり、`isSheafV♯`{.Agda} によりレベル `ℓ`{.Agda} で層であり、`stable≡V♯`{.Agda} により安定な相等をもつ。
<!--/-->

```agda
NullResizing→Description : ∀ {ℓ} → NullResizing ℓ → Description ℓ
NullResizing→Description nr = NullResizing↔SheafLift .fst nr V♯ trunc isSheafV♯ stable≡V♯
```

<!--en-->
**Theorem** (`Description→StableResizing`{.Agda}) For a level `ℓ`{.Agda}, the description principle implies stable resizing.
<!--zh-->
**定理** (`Description→StableResizing`{.Agda}) 给定等级 `ℓ`{.Agda}，描述原理蕴涵稳定命题降级。
<!--ja-->
**定理** (`Description→StableResizing`{.Agda}) レベル `ℓ`{.Agda} に対し、記述原理は安定命題リサイズを導く。
<!--/-->

```agda
Description→StableResizing : ∀ {ℓ} → Description ℓ → StableResizing ℓ
```

<!--en-->
**Proof** The lemma `Separated`{.Agda} of the chapter on resizing principles gives stable resizing from a sheaf one level up with two points and a small predicate. The predicate must hold at the first point and be refuted at the second. We take the hierarchy as the sheaf and the small copy of the stable membership of `∅`{.Agda} as the predicate. The two points are the set `one`{.Agda}, whose only element is `∅`{.Agda}, and the empty set `∅`{.Agda}. It remains to define the two points and to show that the predicate separates them.
<!--zh-->
**证明** 降级原理一章的引理 `Separated`{.Agda} 由一个高一级的层、其上的两个点，以及在第一个点成立、在第二个点被反驳的小谓词，给出稳定命题降级。我们取累积层级为[层]{.term-ref #sheaf}，取唯一元素为 `∅`{.Agda} 的集合 `one`{.Agda} 与空集 `∅`{.Agda} 为两个点，取 `∅`{.Agda} 的稳定成员关系的小副本为谓词。接下来要定义这两个点，并证明谓词把它们分开。
<!--ja-->
**証明** リサイズ原理の章の補題 `Separated`{.Agda} は、一つ上のレベルの層と、その二点と、第一の点で成り立ち第二の点で反駁される小さな述語から、安定命題リサイズを与える。層として累積階層をとり、二点として、唯一の要素が `∅`{.Agda} である集合 `one`{.Agda} と空集合 `∅`{.Agda} をとり、述語として `∅`{.Agda} の安定な帰属の小さな複製をとる。残るのは、二点を定め、述語がそれらを分けることを示すことである。
<!--/-->

```agda
Description→StableResizing {ℓ} ds = Separated V♯ ds one ∅ (λ y → stable∈-small ∅ y .fst) s₀ s₁
```

<!--en-->
The empty set is presented by the empty type, and `one`{.Agda} by the one-point type, whose point names `∅`{.Agda}.
<!--zh-->
空集由空类型呈现，`one`{.Agda} 由单点类型呈现，其中的点命名 `∅`{.Agda}。
<!--ja-->
空集合は空型で提示され、`one`{.Agda} は一点型で提示される。その点は `∅`{.Agda} を名指す。
<!--/-->

```agda
  where
  ∅ one : V♯ {ℓ}
  ∅ = sett (⊥* {ℓ}) (λ ())
  one = sett (⊤* {ℓ}) (λ _ → ∅)
```

<!--en-->
The predicate holds at `one`{.Agda}. The empty set belongs to `one`{.Agda} at its only index `tt*`{.Agda}, with the path `refl`{.Agda}. The map `∈←`{.Agda} turns this membership into a stable membership, and the equivalence of the copy carries it to the small predicate.
<!--zh-->
谓词在 `one`{.Agda} 处成立。空集在 `one`{.Agda} 的唯一索引 `tt*`{.Agda} 处属于 `one`{.Agda}，所用路径是 `refl`{.Agda}。映射 `∈←`{.Agda} 把这个成员关系变为稳定的成员关系，副本的等价再把它带到小谓词。
<!--ja-->
述語は `one`{.Agda} で成り立つ。空集合は `one`{.Agda} の唯一の添字 `tt*`{.Agda} で、パス `refl`{.Agda} によって `one`{.Agda} に属する。写像 `∈←`{.Agda} がこの帰属を安定な帰属に変え、複製の同値がそれを小さな述語へ運ぶ。
<!--/-->

```agda
  s₀ : ⟨ stable∈-small ∅ one .fst ⟩
  s₀ = equivFun (stable∈-small ∅ one .snd) (∈← ∣ tt* , refl ∣♯)
```

<!--en-->
The predicate is refuted at `∅`{.Agda}. Going back along the equivalence and through `∈→`{.Agda}, a proof of the copy gives a membership in the empty set. That membership is a sheaf existential of an index in the empty type. Each such index is refuted by `⊥*-rec`{.Agda}, and `absurd♯`{.Agda} carries the refutation through the sheaf existential. Thus the predicate separates the two points.
<!--zh-->
谓词在 `∅`{.Agda} 处被反驳。沿等价返回并经过 `∈→`{.Agda}，副本的证明给出空集中的成员关系，它是空类型中某个索引的层化存在量化。每个这样的索引都被 `⊥*-rec`{.Agda} 反驳，`absurd♯`{.Agda} 再把反驳穿过层化存在量化。因此谓词把两个点分开。
<!--ja-->
述語は `∅`{.Agda} で反駁される。同値を逆にたどり `∈→`{.Agda} を通すと、複製の証明から空集合への帰属が得られる。これは空型の添字の層化存在量化である。そのような添字はどれも `⊥*-rec`{.Agda} によって反駁され、`absurd♯`{.Agda} がその反駁を層化存在量化の中へ運ぶ。したがって述語は二点を分ける。
<!--/-->

```agda
  s₁ : ⟨ stable∈-small ∅ ∅ .fst ⟩ → ⊥₀
  s₁ t = absurd♯ (λ u → ⊥*-rec (u .fst)) (∈→ (invEq (stable∈-small ∅ ∅ .snd) t))
```

<!--en-->
**Corollary** (`stable-small`{.Agda}) Under the description principle, every proposition `A`{.Agda} at level `ℓ-suc ℓ`{.Agda} that satisfies double-negation elimination has a small copy. Unlike `StableResizing`{.Agda}, the hypothesis is double-negation elimination, `isIrrefutable ⟨ A ⟩ → ⟨ A ⟩`{.Agda}, rather than nullness for level `ℓ-suc ℓ`{.Agda}; `stable→null`{.Agda} converts the first into the second.
<!--zh-->
**推论** (`stable-small`{.Agda}) 在描述原理之下，等级 `ℓ-suc ℓ`{.Agda} 上每个满足双重否定消除的命题 `A`{.Agda} 都有小副本。与 `StableResizing`{.Agda} 不同，这里的前提是双重否定消除 `isIrrefutable ⟨ A ⟩ → ⟨ A ⟩`{.Agda}，而不是相对于等级 `ℓ-suc ℓ`{.Agda} 的零化性；`stable→null`{.Agda} 把前者转换为后者。
<!--ja-->
**系** (`stable-small`{.Agda}) 記述原理のもとで、二重否定除去を満たすレベル `ℓ-suc ℓ`{.Agda} の命題 `A`{.Agda} はどれも小さな複製をもつ。`StableResizing`{.Agda} とは異なり、仮定はレベル `ℓ-suc ℓ`{.Agda} に関する零化性ではなく、二重否定除去 `isIrrefutable ⟨ A ⟩ → ⟨ A ⟩`{.Agda} である。`stable→null`{.Agda} が二重否定除去を零化性に変える。
<!--/-->

```agda
stable-small : ∀ {ℓ} → Description ℓ → (A : hProp (ℓ-suc ℓ)) → (isIrrefutable ⟨ A ⟩ → ⟨ A ⟩) → hasSize ℓ A
stable-small {ℓ} ds A sA = Description→StableResizing ds A (stable→null (ℓ-suc ℓ) A sA)
```

<!--en-->
## Least ordinals

Suppose that some ordinal satisfies a property `P`{.Agda}, but only as a sheaf existential, or only up to double negation. Neither form can be opened to produce an ordinal as data. Which ordinal should we take? The least one: at most one ordinal satisfying `P`{.Agda} is least, so a definite description applies to it. The two forms differ in what they cost.

- If the values of `P`{.Agda} are null propositions with small copies and some ordinal satisfies `P`{.Agda} as a sheaf existential, then a least ordinal exists as a sheaf existential as well. The hierarchy is a sheaf at level `ℓ`{.Agda}, so the definite description `extract`{.Agda} recovers it without the description principle (`leastOrd`{.Agda}).
- If the values of `P`{.Agda} are stable and some ordinal satisfies `P`{.Agda} only up to double negation, then a least ordinal exists only up to double negation. Recovering it is a definite description one level up, which the description principle provides (`describeLeastOrd`{.Agda}).

The section is a module `LeastOrdinal`{.Agda} with a universe level `ℓ`{.Agda} and an instance `Ω♯r`{.Agda} of Ω♯-resizing as parameters. Least ordinals are compared by trichotomy, and the search for one bounds existentials by the members of a set. Both rest on the presentations of sets, which Ω♯-resizing provides. The description principle is an explicit argument of the one theorem that needs it.
<!--zh-->
## 最小序数

设某个序数满足性质 `P`{.Agda}，但只以层化存在量化的方式成立，或者只在双重否定的意义下成立。二者都不能被打开以产生作为数据的序数。应当取哪个序数？取最小的那个：满足 `P`{.Agda} 的序数中至多有一个是最小的，所以限定摹状词适用于它。两种形式的代价不同。

- 若 `P`{.Agda} 的值是有小副本的零化命题，且某个序数以层化存在量化的方式满足 `P`{.Agda}，则最小序数同样以层化存在量化的方式存在。累积层级是等级 `ℓ`{.Agda} 上的[层]{.term-ref #sheaf}，所以限定摹状词 `extract`{.Agda} 无需描述原理就能把它取回 (`leastOrd`{.Agda})。
- 若 `P`{.Agda} 的值是稳定的，且某个序数只在双重否定的意义下满足 `P`{.Agda}，则最小序数只在双重否定的意义下存在。取回它是高一级的限定摹状词，这正是描述原理所提供的 (`describeLeastOrd`{.Agda})。

本节是一个模块 `LeastOrdinal`{.Agda}，以宇宙等级 `ℓ`{.Agda} 与 Ω♯ 降级的实例 `Ω♯r`{.Agda} 为参数。最小序数之间要用三分律来比较，寻找最小序数时又要以集合的元素为界作存在量化；二者都依赖于由 Ω♯ 降级提供的集合的呈现。描述原理是唯一需要它的那条定理的显式参数。
<!--ja-->
## 最小の順序数

ある順序数が性質 `P`{.Agda} を満たすが、それが層化存在量化としてしか、あるいは二重否定の意味でしか分からないとする。どちらの形からも、順序数をデータとして取り出すことはできない。どの順序数をとるべきだろうか。最小のものである。`P`{.Agda} を満たす順序数のうち最小のものは高々一つなので、確定記述がそれに適用できる。二つの形では代価が異なる。

- `P`{.Agda} の値が小さな複製をもつ零化命題であり、ある順序数が層化存在量化として `P`{.Agda} を満たすなら、最小の順序数も層化存在量化として存在する。累積階層はレベル `ℓ`{.Agda} で層なので、確定記述 `extract`{.Agda} が記述原理なしにそれを取り戻す (`leastOrd`{.Agda})。
- `P`{.Agda} の値が安定であり、ある順序数が二重否定の意味でしか `P`{.Agda} を満たさないなら、最小の順序数も二重否定の意味でしか存在しない。それを取り戻すのは一つ上のレベルの確定記述であり、それこそ記述原理が与えるものである (`describeLeastOrd`{.Agda})。

この節は、宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズの実例 `Ω♯r`{.Agda} を引数にとるモジュール `LeastOrdinal`{.Agda} である。最小の順序数どうしは三分律で比べられ、最小の順序数の探索は存在量化を集合の要素で有界にする。どちらも Ω♯ リサイズが与える集合の提示に依存する。記述原理は、それを必要とする唯一の定理の明示的な引数である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module LeastOrdinal {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The search uses separation `sep`{.Agda} and induction `∈-induction`{.Agda} along membership in the hierarchy. From the ordinals it uses the predicate `IsOrd`{.Agda} with its nullness and its closure under members, and the trichotomy `ord-tri`{.Agda}. It also uses the small copies `∃∈-small`{.Agda} of sheaf existentials bounded by the members of a set.
<!--zh-->
搜索要用到累积层级中的分离 `sep`{.Agda} 与沿成员关系的归纳 `∈-induction`{.Agda}，序数谓词 `IsOrd`{.Agda} 及其零化性和对元素的封闭性，序数的三分律 `ord-tri`{.Agda}，以及以集合的元素为界的层化存在量化的小副本 `∃∈-small`{.Agda}。
<!--ja-->
探索に使うのは、累積階層の分離 `sep`{.Agda} と帰属関係に沿った帰納 `∈-induction`{.Agda}、順序数の述語 `IsOrd`{.Agda} とその零化性および要素についての閉性、順序数の三分律 `ord-tri`{.Agda}、そして集合の要素で有界な層化存在量化の小さな複製 `∃∈-small`{.Agda} である。
<!--/-->

```agda
  open V.Hierarchy {ℓ} using ( 𝒮̃ᵥ; sep; ∈-induction )
  open V.Presentation {ℓ} Ω♯r using ( ∃∈-small )
  open V.Ordinal {ℓ} Ω♯r using ( IsOrd; IsOrdₚ; isPropIsOrd; nullIsOrd; mem-ord )
  open V.Ordinal.Linear {ℓ} Ω♯r using ( Tri; ord-tri )
```

<!--en-->
As in the chapters on ordinals, we open the structure `𝒮̃ᵥ`{.Agda} and write `x ∈ᵗ y`{.Agda} for membership.
<!--zh-->
与序数的各章一样，我们打开结构 `𝒮̃ᵥ`{.Agda}，并用 `x ∈ᵗ y`{.Agda} 表示成员关系。
<!--ja-->
順序数の章と同様に、構造 `𝒮̃ᵥ`{.Agda} を開き、帰属を `x ∈ᵗ y`{.Agda} と書く。
<!--/-->

```agda
  open ZFStructure 𝒮̃ᵥ
  open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
**Lemma** (`stableIsOrd`{.Agda}) For a set `α`{.Agda}, a double negation of `IsOrd α`{.Agda} gives `IsOrd α`{.Agda}: being an ordinal is stable. Once all their arguments are given, both components of `IsOrd α`{.Agda} conclude a membership, and membership is stable by `stable∈`{.Agda}. A double negation of the ordinal property gives a double negation of each such membership.
<!--zh-->
**引理** (`stableIsOrd`{.Agda}) 对集合 `α`{.Agda}，`IsOrd α`{.Agda} 的双重否定给出 `IsOrd α`{.Agda}：是序数这一性质是稳定的。给齐全部参数之后，`IsOrd α`{.Agda} 的两个分量的结论都是成员关系，而由 `stable∈`{.Agda}，成员关系是稳定的。序数性质的双重否定给出每个这样的成员关系的双重否定。
<!--ja-->
**補題** (`stableIsOrd`{.Agda}) 集合 `α`{.Agda} について、`IsOrd α`{.Agda} の二重否定から `IsOrd α`{.Agda} が得られる。すなわち順序数であることは安定である。すべての引数を与えると、`IsOrd α`{.Agda} の二つの成分の結論はどちらも帰属であり、帰属は `stable∈`{.Agda} により安定である。順序数であることの二重否定から、そのような帰属のそれぞれの二重否定が得られる。
<!--/-->

```agda
  stableIsOrd : (α : S) → ((IsOrd α → ⊥₀) → ⊥₀) → IsOrd α
  stableIsOrd α nn = (λ {x} {y} y∈x x∈α → stable∈ y α λ k → nn λ o → k (o .fst y∈x x∈α))
                   , λ x x∈α {u} {v} v∈u u∈x → stable∈ v x λ k → nn λ o → k (o .snd x x∈α v∈u u∈x)
```

<!--en-->
The module below fixes a property `P`{.Agda} of sets whose values are null propositions one level up, in `Ω♯⁺ ℓ`{.Agda}. An ordinal `α`{.Agda} is least for `P`{.Agda} when no ordinal satisfying `P`{.Agda} belongs to `α`{.Agda}.
<!--zh-->
下面的模块固定集合的一个性质 `P`{.Agda}，其值是高一级的零化命题，位于 `Ω♯⁺ ℓ`{.Agda}。若没有满足 `P`{.Agda} 的序数属于 `α`{.Agda}，就称序数 `α`{.Agda} 对 `P`{.Agda} 是最小的。
<!--ja-->
次のモジュールは、集合の性質 `P`{.Agda} を固定する。その値は一つ上の零化命題であり、`Ω♯⁺ ℓ`{.Agda} にある。`P`{.Agda} を満たす順序数がどれも `α`{.Agda} に属さないとき、順序数 `α`{.Agda} は `P`{.Agda} について最小であるという。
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
**定义** (`isLeastOrd`{.Agda}) 给定集合 `α`{.Agda}，类型 `isLeastOrd α`{.Agda} 说：每个满足 `P`{.Agda} 的序数 `γ`{.Agda} 都不属于 `α`{.Agda}。
<!--ja-->
**定義** (`isLeastOrd`{.Agda}) 集合 `α`{.Agda} に対し、型 `isLeastOrd α`{.Agda} は、`P`{.Agda} を満たすすべての順序数 `γ`{.Agda} が `α`{.Agda} に属さないことを述べる。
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
**Definition** (`Least`{.Agda}) For a set `α`{.Agda}, the proposition `Least α`{.Agda} says that `α`{.Agda} is an ordinal, satisfies `P`{.Agda} and is least; such an `α`{.Agda} is a [least witness]{.term-intro #least-witness}. It is a proposition, being a product of propositions.
<!--zh-->
**定义** (`Least`{.Agda}) 给定集合 `α`{.Agda}，命题 `Least α`{.Agda} 说：`α`{.Agda} 是序数、满足 `P`{.Agda}，并且是最小的；这样的 `α`{.Agda} 是[最小见证]{.term-intro #least-witness}。它是若干命题的积，因而是命题。
<!--ja-->
**定義** (`Least`{.Agda}) 集合 `α`{.Agda} に対し、命題 `Least α`{.Agda} は、`α`{.Agda} が順序数であり、`P`{.Agda} を満たし、かつ最小であることを述べる。そのような `α`{.Agda} が[最小の証人]{.term-intro #least-witness}である。これは命題の積なので命題である。
<!--/-->

```agda
      Least : S → hProp (ℓ-suc ℓ)
      Least α = (IsOrd α × ⟨ P α ⟩♯ × isLeastOrd α)
              , isProp× (isPropIsOrd α) (isProp× (P α .fst .snd) (isPropIsLeastOrd α))
```

<!--en-->
**Lemma** (`nullLeast`{.Agda}) For a set `α`{.Agda}, the proposition `Least α`{.Agda} is null. The first two components are null by `nullIsOrd`{.Agda} and by the nullness of the values of `P`{.Agda}. The third is a negation, and a negation is null. Given a family `f`{.Agda} of its proofs over an irrefutable proposition `Q`{.Agda}, the function `λ q → f q γ o p m`{.Agda} refutes `Q`{.Agda}, which irrefutability excludes. Joined by the conjunction `_∧_`{.Agda} of `Connectives`{.Agda}, the three null propositions form one whose underlying proposition is `Least α`{.Agda}, and its second component is the nullness.
<!--zh-->
**引理** (`nullLeast`{.Agda}) 给定集合 `α`{.Agda}，命题 `Least α`{.Agda} 是零化命题。前两个分量分别由 `nullIsOrd`{.Agda} 以及 `P`{.Agda} 取值的零化性知是零化命题。第三个分量是否定，而否定是零化命题：给定它的证明在不可反驳命题 `Q`{.Agda} 上的族 `f`{.Agda}，函数 `λ q → f q γ o p m`{.Agda} 反驳 `Q`{.Agda}，而不可反驳性排除了这一点。用 `Connectives`{.Agda} 的合取 `_∧_`{.Agda} 把这三个零化命题连起来，得到一个底层命题为 `Least α`{.Agda} 的零化命题，它的第二分量就是零化性。
<!--ja-->
**補題** (`nullLeast`{.Agda}) 集合 `α`{.Agda} に対し、命題 `Least α`{.Agda} は零化命題である。最初の二つの成分は、`nullIsOrd`{.Agda} と `P`{.Agda} の値の零化性により零化命題である。第三の成分は否定であり、否定は零化命題である。反論不能な命題 `Q`{.Agda} 上のその証明の族 `f`{.Agda} に対し、関数 `λ q → f q γ o p m`{.Agda} は `Q`{.Agda} を反駁するが、反論不能性がそれを排除する。`Connectives`{.Agda} の連言 `_∧_`{.Agda} でこの三つの零化命題を結ぶと、基礎の命題が `Least α`{.Agda} である零化命題が得られ、その第二成分が零化性である。
<!--/-->

```agda
      nullLeast : (α : S) → isNull ℓ (Least α)
      nullLeast α = ((IsOrdₚ α , nullIsOrd α) ∧ P α
        ∧ ((isLeastOrd α , isPropIsLeastOrd α) , λ Q d f γ o p m → d λ q → f q γ o p m)) .snd
        where open Connectives {ℓ} {ℓ-suc ℓ} using ( _∧_ )
```

<!--en-->
**Definition** (`LeastOrd`{.Agda}) The type `LeastOrd`{.Agda} of least ordinals for `P`{.Agda} consists of the sets `α`{.Agda} together with a proof of `Least α`{.Agda}.
<!--zh-->
**定义** (`LeastOrd`{.Agda}) `P`{.Agda} 的最小序数的类型 `LeastOrd`{.Agda}，由集合 `α`{.Agda} 连同 `Least α`{.Agda} 的证明组成。
<!--ja-->
**定義** (`LeastOrd`{.Agda}) `P`{.Agda} について最小の順序数の型 `LeastOrd`{.Agda} は、集合 `α`{.Agda} と `Least α`{.Agda} の証明の組からなる。
<!--/-->

```agda
    LeastOrd : Type (ℓ-suc ℓ)
    LeastOrd = Σ[ α ∶ S ] ⟨ Least α ⟩
```

<!--en-->
Can two different sets be least witnesses? Two ordinals are comparable, and a least witness has no ordinal satisfying `P`{.Agda} among its elements, so neither can belong to the other.

**Lemma** (`least-unique`{.Agda}) For sets `α`{.Agda} and `α'`{.Agda} that are both least witnesses, `α ≡ α'`{.Agda}.
<!--zh-->
两个不同的集合能否都是最小见证？两个序数总可以比较，而最小见证的元素中没有满足 `P`{.Agda} 的序数，所以二者都不能属于对方。

**引理** (`least-unique`{.Agda}) 对都是最小见证的集合 `α`{.Agda} 与 `α'`{.Agda}，`α ≡ α'`{.Agda}。
<!--ja-->
異なる二つの集合がともに最小の証人になりうるだろうか。二つの順序数は比較でき、最小の証人の要素には `P`{.Agda} を満たす順序数がないので、どちらも他方に属することはできない。

**補題** (`least-unique`{.Agda}) ともに最小の証人である集合 `α`{.Agda} と `α'`{.Agda} について、`α ≡ α'`{.Agda} である。
<!--/-->

```agda
    least-unique : (α α' : S) → ⟨ Least α ⟩ → ⟨ Least α' ⟩ → α ≡ α'
```

<!--en-->
**Proof** Let the two least witnesses be given with their components. By `ord-tri`{.Agda} the two ordinals are comparable, as a sheaf existential of `Tri α α'`{.Agda}. The goal `α ≡ α'`{.Agda} is a null proposition: the constructor `sep`{.Agda} says that sets equal under every proof of an irrefutable proposition are equal. So `rec♯`{.Agda} eliminates the sheaf existential, and it remains to treat the three alternatives one at a time, in the function `decide`{.Agda}.
<!--zh-->
**证明** 给定两个最小见证及其各分量。由 `ord-tri`{.Agda}，这两个序数可以比较，结果是 `Tri α α'`{.Agda} 的层化存在量化。目标 `α ≡ α'`{.Agda} 是零化命题：构造子 `sep`{.Agda} 说，在不可反驳命题的每个证明之下相等的集合是相等的。于是 `rec♯`{.Agda} 消去层化存在量化，接下来只需在函数 `decide`{.Agda} 中逐个处理三种情形。
<!--ja-->
**証明** 二つの最小の証人とその成分が与えられたとする。`ord-tri`{.Agda} により、二つの順序数は `Tri α α'`{.Agda} の層化存在量化として比較できる。ゴール `α ≡ α'`{.Agda} は零化命題である。構成子 `sep`{.Agda} は、反論不能な命題の各証明のもとで等しい集合は等しいことを述べるからである。そこで `rec♯`{.Agda} が層化存在量化を除去し、残るのは関数 `decide`{.Agda} で三つの場合を一つずつ扱うことである。
<!--/-->

```agda
    least-unique α α' (ordα , pα , leastα) (ordα' , pα' , leastα') =
      rec♯ ((α ≡ α') , trunc α α') (λ Q d f → sep Q d α α' f) decide (ord-tri α ordα α' ordα')
      where
```

<!--en-->
Split on the three alternatives. If `α ∈ᵗ α'`{.Agda}, then `α`{.Agda} is an ordinal satisfying `P`{.Agda} that belongs to `α'`{.Agda}, which the leastness of `α'`{.Agda} refutes. If `α ≡ α'`{.Agda}, this is the goal. If `α' ∈ᵗ α`{.Agda}, the leastness of `α`{.Agda} refutes it in the same way. Thus `α ≡ α'`{.Agda} in every case.
<!--zh-->
对三种情形分情形。若 `α ∈ᵗ α'`{.Agda}，则 `α`{.Agda} 是属于 `α'`{.Agda} 且满足 `P`{.Agda} 的序数，这被 `α'`{.Agda} 的最小性反驳。若 `α ≡ α'`{.Agda}，这正是目标。若 `α' ∈ᵗ α`{.Agda}，则同样被 `α`{.Agda} 的最小性反驳。因此在每种情形下都有 `α ≡ α'`{.Agda}。
<!--ja-->
三つの場合に分ける。`α ∈ᵗ α'`{.Agda} なら、`α`{.Agda} は `α'`{.Agda} に属し `P`{.Agda} を満たす順序数であり、`α'`{.Agda} の最小性がこれを反駁する。`α ≡ α'`{.Agda} なら、これがゴールである。`α' ∈ᵗ α`{.Agda} なら、同様に `α`{.Agda} の最小性がこれを反駁する。したがってどの場合も `α ≡ α'`{.Agda} である。
<!--/-->

```agda
      decide : Tri α α' → α ≡ α'
      decide (inl α∈α')       = ⊥₀-rec (leastα' α ordα pα α∈α')
      decide (inr (inl e))    = e
      decide (inr (inr α'∈α)) = ⊥₀-rec (leastα α' ordα' pα' α'∈α)
```

<!--en-->
How do we find a least ordinal below a given ordinal `α`{.Agda} that satisfies `P`{.Agda}? Ask whether some element of `α`{.Agda} satisfies `P`{.Agda}. If one does, it is an ordinal, and we search below it; if none does, `α`{.Agda} itself is least. The question is decided by `byCasesˢ`{.Agda}, which needs a small copy of the proposition it decides, so the search assumes small copies of the values of `P`{.Agda}.

**Lemma** (`leastOrdBelow`{.Agda}) Given small copies `sP`{.Agda} of the values of `P`{.Agda}, every ordinal `α`{.Agda} satisfying `P`{.Agda} yields the sheaf existential of a least ordinal for `P`{.Agda}.
<!--zh-->
给定满足 `P`{.Agda} 的序数 `α`{.Agda}，怎样在它下面找到最小序数？问 `α`{.Agda} 是否有某个元素满足 `P`{.Agda}。若有，这个元素是序数，就在它下面继续搜索；若没有，`α`{.Agda} 本身就是最小的。这个问题由 `byCasesˢ`{.Agda} 判定，而它需要所判定命题的小副本，所以搜索以 `P`{.Agda} 的值的小副本为前提。

**引理** (`leastOrdBelow`{.Agda}) 给定 `P`{.Agda} 的值的小副本 `sP`{.Agda}，每个满足 `P`{.Agda} 的序数 `α`{.Agda} 都给出 `P`{.Agda} 的最小序数的层化存在量化。
<!--ja-->
`P`{.Agda} を満たす順序数 `α`{.Agda} が与えられたとき、その下で最小の順序数をどう見つければよいか。`α`{.Agda} のある要素が `P`{.Agda} を満たすかを問う。満たすものがあれば、それは順序数なので、その下で探索を続ける。なければ、`α`{.Agda} 自身が最小である。この問いは `byCasesˢ`{.Agda} で判定する。`byCasesˢ`{.Agda} は判定する命題の小さな複製を必要とするので、探索は `P`{.Agda} の値の小さな複製を仮定する。

**補題** (`leastOrdBelow`{.Agda}) `P`{.Agda} の値の小さな複製 `sP`{.Agda} が与えられれば、`P`{.Agda} を満たすどの順序数 `α`{.Agda} からも、`P`{.Agda} について最小の順序数の層化存在量化が得られる。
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
谓词 `Z`{.Agda} 要求：满足 `P`{.Agda} 的序数 `α`{.Agda} 给出一个最小序数。它的目标是命题，所以它是命题。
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
In the inductive step, the hypothesis `IH`{.Agda} gives a least ordinal from any ordinal element of `α`{.Agda} that satisfies `P`{.Agda}.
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
Let `α`{.Agda} be an ordinal satisfying `P`{.Agda}. Write `Smaller`{.Agda} for the proposition that some element of `α`{.Agda} satisfies `P`{.Agda}, and `smallSmaller`{.Agda} for its small copy; both are defined below. We split on `Smaller`{.Agda} with `byCasesˢ`{.Agda}, into the null goal. If `Smaller`{.Agda} holds, `rec♯`{.Agda} eliminates its sheaf existential, and the witness, an ordinal by `mem-ord`{.Agda}, gives a least ordinal by `IH`{.Agda}. If it is refuted by `¬S`{.Agda}, then `α`{.Agda} itself is least: an ordinal `γ`{.Agda} in `α`{.Agda} satisfying `P`{.Agda} would make `Smaller`{.Agda} hold, which `¬S`{.Agda} refutes.
<!--zh-->
设 `α`{.Agda} 是满足 `P`{.Agda} 的序数。记 `Smaller`{.Agda} 为「`α`{.Agda} 有某个元素满足 `P`{.Agda}」这一命题，`smallSmaller`{.Agda} 为它的小副本；二者都在下面定义。我们用 `byCasesˢ`{.Agda} 对 `Smaller`{.Agda} 分情形，目标是零化的。若 `Smaller`{.Agda} 成立，`rec♯`{.Agda} 消去它的层化存在量化；由 `mem-ord`{.Agda}，见证是序数，于是 `IH`{.Agda} 给出一个最小序数。若它被 `¬S`{.Agda} 反驳，则 `α`{.Agda} 本身是最小的：`α`{.Agda} 中满足 `P`{.Agda} 的序数 `γ`{.Agda} 会使 `Smaller`{.Agda} 成立，而 `¬S`{.Agda} 反驳这一点。
<!--ja-->
`α`{.Agda} を `P`{.Agda} を満たす順序数とする。「`α`{.Agda} のある要素が `P`{.Agda} を満たす」という命題を `Smaller`{.Agda}、その小さな複製を `smallSmaller`{.Agda} と書く。どちらも下で定める。`byCasesˢ`{.Agda} で `Smaller`{.Agda} について場合分けし、零化的なゴールを示す。`Smaller`{.Agda} が成り立つなら、`rec♯`{.Agda} がその層化存在量化を除去する。証人は `mem-ord`{.Agda} により順序数なので、`IH`{.Agda} が最小の順序数を与える。`Smaller`{.Agda} が `¬S`{.Agda} によって反駁されるなら、`α`{.Agda} 自身が最小である。`α`{.Agda} の中に `P`{.Agda} を満たす順序数 `γ`{.Agda} があれば `Smaller`{.Agda} が成り立つが、`¬S`{.Agda} がそれを反駁するからである。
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
`Smaller`{.Agda} has a small copy by `∃∈-small`{.Agda}: it is a sheaf existential bounded by the members of `α`{.Agda}, and the bounded property `P`{.Agda} has small copies `sP`{.Agda}.
<!--zh-->
由 `∃∈-small`{.Agda}，`Smaller`{.Agda} 有小副本：它是以 `α`{.Agda} 的元素为界的层化存在量化，而受界的性质 `P`{.Agda} 有小副本 `sP`{.Agda}。
<!--ja-->
`∃∈-small`{.Agda} により、`Smaller`{.Agda} は小さな複製をもつ。これは `α`{.Agda} の要素で有界な層化存在量化であり、有界にされる性質 `P`{.Agda} は小さな複製 `sP`{.Agda} をもつからである。
<!--/-->

```agda
        smallSmaller : hasSize ℓ Smaller
        smallSmaller = ∃∈-small α (λ β → P β .fst) sP
```

<!--en-->
`-- perf:` `leastOrd`{.Agda} and `describeLeastOrd`{.Agda} are sealed where they are defined; their consumers use only the result type `LeastOrd`{.Agda}. Unsealed, the cold single-process typecheck of the book takes the same time, but its peak memory rises from at most 1.39 GiB to 1.58–1.64 GiB (seven sealed and three unsealed runs).
<!--zh-->
`-- perf:` `leastOrd`{.Agda} 与 `describeLeastOrd`{.Agda} 在定义处封装；使用者只用到结果类型 `LeastOrd`{.Agda}。去掉封装后，全书单进程冷类型检查的时间不变，但峰值内存由至多 1.39 GiB 升至 1.58–1.64 GiB (封装时测七次，去掉封装时测三次)。
<!--ja-->
`-- perf:` `leastOrd`{.Agda} と `describeLeastOrd`{.Agda} は定義の場所で封じてある。利用者は結果の型 `LeastOrd`{.Agda} だけを使う。封じないと、本全体の単一プロセスでの冷えた型検査は時間が変わらないが、ピークメモリが最大で 1.39 GiB であったものが 1.58–1.64 GiB に上がる (封じた場合に七回、封じない場合に三回測定)。
<!--/-->

<!--en-->
**Theorem** (`leastOrd`{.Agda}) Given small copies of the values of `P`{.Agda} and a sheaf existential of an ordinal satisfying `P`{.Agda}, there is a least ordinal for `P`{.Agda}, as data.
<!--zh-->
**定理** (`leastOrd`{.Agda}) 给定 `P`{.Agda} 的值的小副本，以及满足 `P`{.Agda} 的序数的层化存在量化，则有 `P`{.Agda} 的最小序数，并且是作为数据给出的。
<!--ja-->
**定理** (`leastOrd`{.Agda}) `P`{.Agda} の値の小さな複製と、`P`{.Agda} を満たす順序数の層化存在量化が与えられれば、`P`{.Agda} について最小の順序数がデータとして存在する。
<!--/-->

```agda
    opaque
      leastOrd : ((β : S) → hasSize ℓ (P β .fst)) → ∥ Σ[ α ∶ S ] (IsOrd α × ⟨ P α ⟩♯) ∥♯[ ℓ ] → LeastOrd
```

<!--en-->
**Proof** Let `sP`{.Agda} and the sheaf existential `t`{.Agda} be given. Eliminating `t`{.Agda} into the null proposition `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda}, `leastOrdBelow`{.Agda} gives a least ordinal as a sheaf existential. The hierarchy is a sheaf at level `ℓ`{.Agda} (`isSheafV♯`{.Agda}), `Least`{.Agda} has null values (`nullLeast`{.Agda}), and it has at most one solution (`least-unique`{.Agda}). So the definite description `extract`{.Agda} turns the sheaf existential into an element of `LeastOrd`{.Agda}.
<!--zh-->
**证明** 给定 `sP`{.Agda} 与层化存在量化 `t`{.Agda}。把 `t`{.Agda} 消去到零化命题 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} 中，`leastOrdBelow`{.Agda} 便以层化存在量化的形式给出最小序数。累积层级是等级 `ℓ`{.Agda} 上的[层]{.term-ref #sheaf} (`isSheafV♯`{.Agda})，`Least`{.Agda} 取值于零化命题 (`nullLeast`{.Agda})，并且至多有一个解 (`least-unique`{.Agda})。所以限定摹状词 `extract`{.Agda} 把这个层化存在量化变成 `LeastOrd`{.Agda} 的一个元素。
<!--ja-->
**証明** `sP`{.Agda} と層化存在量化 `t`{.Agda} が与えられたとする。`t`{.Agda} を零化命題 `∥ LeastOrd ∥♯ₚ[ ℓ ]`{.Agda} へ除去すると、`leastOrdBelow`{.Agda} が最小の順序数を層化存在量化として与える。累積階層はレベル `ℓ`{.Agda} で層であり (`isSheafV♯`{.Agda})、`Least`{.Agda} は零化命題に値をとり (`nullLeast`{.Agda})、解は高々一つである (`least-unique`{.Agda})。そこで確定記述 `extract`{.Agda} が、この層化存在量化を `LeastOrd`{.Agda} の元に変える。
<!--/-->

```agda
      leastOrd sP t = extract isSheafV♯ Least nullLeast least-unique
        (rec♯ ∥ LeastOrd ∥♯ₚ[ ℓ ] (null∥∥♯ _) (λ u → leastOrdBelow sP (u .fst) (u .snd .fst) (u .snd .snd)) t)
```

<!--en-->
`-- perf:` `describeLeastOrd`{.Agda} is sealed for the same reason as `leastOrd`{.Agda}.
<!--zh-->
`-- perf:` `describeLeastOrd`{.Agda} 的封装理由与 `leastOrd`{.Agda} 相同。
<!--ja-->
`-- perf:` `describeLeastOrd`{.Agda} を封じる理由は `leastOrd`{.Agda} と同じである。
<!--/-->

<!--en-->
**Theorem** (`describeLeastOrd`{.Agda}) Under the description principle, if the values of `P`{.Agda} are stable and it is irrefutable that some ordinal satisfies `P`{.Agda}, then there is a least ordinal for `P`{.Agda}, as data. The hypothesis is a double negation rather than a sheaf existential, so the search `leastOrdBelow`{.Agda} yields a least witness only up to double negation. The description principle turns it into data by a definite description one level up.
<!--zh-->
**定理** (`describeLeastOrd`{.Agda}) 在描述原理之下，若 `P`{.Agda} 的值都是稳定的，并且「某个序数满足 `P`{.Agda}」不可反驳，则有 `P`{.Agda} 的最小序数，并且是作为数据给出的。前提是双重否定而不是层化存在量化，所以搜索 `leastOrdBelow`{.Agda} 只在双重否定的意义下给出最小见证；描述原理用高一级的限定摹状词把它变成数据。
<!--ja-->
**定理** (`describeLeastOrd`{.Agda}) 記述原理のもとで、`P`{.Agda} の値が安定であり、ある順序数が `P`{.Agda} を満たすことが反論不能なら、`P`{.Agda} について最小の順序数がデータとして存在する。仮定は層化存在量化ではなく二重否定なので、探索 `leastOrdBelow`{.Agda} は最小の証人を二重否定の意味でしか与えない。記述原理は、一つ上のレベルの確定記述によってそれをデータにする。
<!--/-->

```agda
    opaque
      describeLeastOrd : Description ℓ → ((β : S) → ((⟨ P β ⟩♯ → ⊥₀) → ⊥₀) → ⟨ P β ⟩♯)
                       → ((Σ[ α ∶ S ] (IsOrd α × ⟨ P α ⟩♯) → ⊥₀) → ⊥₀) → LeastOrd
```

<!--en-->
**Proof** Let `ds`{.Agda}, the stability `stab`{.Agda} of the values of `P`{.Agda}, and the double negation `nn`{.Agda} be given. We apply the definite description `describe ds`{.Agda} to the predicate `LeastΩ`{.Agda}, which is `Least`{.Agda} with values in `Ω♯ (ℓ-suc ℓ)`{.Agda}. It needs uniqueness, which is `least-unique`{.Agda}, and existence in the stable reading, `exists`{.Agda}; both `LeastΩ`{.Agda} and `exists`{.Agda} are defined below.
<!--zh-->
**证明** 给定 `ds`{.Agda}、`P`{.Agda} 的值的稳定性 `stab`{.Agda} 与双重否定 `nn`{.Agda}。我们把限定摹状词 `describe ds`{.Agda} 用于谓词 `LeastΩ`{.Agda}，它就是取值于 `Ω♯ (ℓ-suc ℓ)`{.Agda} 的 `Least`{.Agda}。它需要唯一性，即 `least-unique`{.Agda}，以及稳定读法中的存在，即 `exists`{.Agda}；`LeastΩ`{.Agda} 与 `exists`{.Agda} 都在下面定义。
<!--ja-->
**証明** `ds`{.Agda}、`P`{.Agda} の値の安定性 `stab`{.Agda}、二重否定 `nn`{.Agda} が与えられたとする。確定記述 `describe ds`{.Agda} を述語 `LeastΩ`{.Agda} に適用する。これは `Ω♯ (ℓ-suc ℓ)`{.Agda} に値をとる `Least`{.Agda} である。必要なのは一意性、すなわち `least-unique`{.Agda} と、安定な読み方での存在 `exists`{.Agda} である。`LeastΩ`{.Agda} と `exists`{.Agda} はどちらも下で定める。
<!--/-->

```agda
      describeLeastOrd ds stab nn = describe ds LeastΩ least-unique exists
        where
```

<!--en-->
The proposition `Least α`{.Agda} is stable, componentwise: being an ordinal by `stableIsOrd`{.Agda}, the value of `P`{.Agda} by `stab`{.Agda}, and leastness because it is a negation. A stable proposition is null at its own level (`stable→null`{.Agda}), so `LeastΩ`{.Agda} takes values in `Ω♯ (ℓ-suc ℓ)`{.Agda}, the form that `describe`{.Agda} accepts.
<!--zh-->
命题 `Least α`{.Agda} 逐分量是稳定的：序数性由 `stableIsOrd`{.Agda}，`P`{.Agda} 的值由 `stab`{.Agda}，最小性因为它是否定。稳定命题在自身等级上是零化的 (`stable→null`{.Agda})，所以 `LeastΩ`{.Agda} 取值于 `Ω♯ (ℓ-suc ℓ)`{.Agda}，这正是 `describe`{.Agda} 所接受的形式。
<!--ja-->
命題 `Least α`{.Agda} は成分ごとに安定である。順序数であることは `stableIsOrd`{.Agda} により、`P`{.Agda} の値は `stab`{.Agda} により、最小性は否定であることにより安定である。安定な命題は自分のレベルで零化的である (`stable→null`{.Agda}) ので、`LeastΩ`{.Agda} は `Ω♯ (ℓ-suc ℓ)`{.Agda} に値をとり、`describe`{.Agda} が受け付ける形をしている。
<!--/-->

```agda
        LeastΩ : S → Ω♯ (ℓ-suc ℓ)
        LeastΩ α = Least α , stable→null (ℓ-suc ℓ) (Least α) λ nl →
            stableIsOrd α (λ k → nl λ l → k (l .fst))
          , stab α (λ k → nl λ l → k (l .snd .fst))
          , λ γ o p m → nl λ l → l .snd .snd γ o p m
```

<!--en-->
It remains to show that a least witness exists up to double negation. Under the double negation `nn`{.Agda}, an ordinal `α`{.Agda} satisfying `P`{.Agda} is given. The search `leastOrdBelow`{.Agda} below it finds a least witness as a sheaf existential, which implies its double negation (`∥∥♯→¬¬`{.Agda}). The search needs small copies of the values of `P`{.Agda}; they are stable, so the description principle gives them (`stable-small`{.Agda}). Thus `describe`{.Agda} returns the least ordinal as data.
<!--zh-->
剩下要证明，最小见证在双重否定的意义下存在。在双重否定 `nn`{.Agda} 之下给定一个满足 `P`{.Agda} 的序数 `α`{.Agda}，在它下面进行的搜索 `leastOrdBelow`{.Agda} 以层化存在量化的形式找到最小见证，而层化存在量化蕴涵它的双重否定 (`∥∥♯→¬¬`{.Agda})。搜索需要 `P`{.Agda} 的值的小副本；这些值是稳定的，所以描述原理给出它们 (`stable-small`{.Agda})。因此 `describe`{.Agda} 把最小序数作为数据返回。
<!--ja-->
残るのは、二重否定の意味で最小の証人が存在することである。二重否定 `nn`{.Agda} のもとで `P`{.Agda} を満たす順序数 `α`{.Agda} が与えられ、その下での探索 `leastOrdBelow`{.Agda} が最小の証人を層化存在量化として見つける。層化存在量化はその二重否定を導く (`∥∥♯→¬¬`{.Agda})。探索には `P`{.Agda} の値の小さな複製が要る。それらの値は安定なので、記述原理が複製を与える (`stable-small`{.Agda})。したがって `describe`{.Agda} は最小の順序数をデータとして返す。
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

Reading the hierarchy in the stable reading costs nothing at the level of truth values. Equality and membership are stable, because they are null propositions with small copies (`stable≡V♯`{.Agda}, `stable∈`{.Agda}), and they form the structure `𝒮̄ᵥ`{.Agda}. What the reading cannot provide for free is existence as data. The description principle `Description ℓ`{.Agda} supplies it: the hierarchy is a sheaf one level up. This amounts to the extraction principle for `V♯`{.Agda} (`Description↔Extraction`{.Agda}) and gives the definite descriptions `describe`{.Agda}. It is a property of one carrier, placed between two principles about propositions: null resizing implies it (`NullResizing→Description`{.Agda}), and it implies stable resizing (`Description→StableResizing`{.Agda}, `stable-small`{.Agda}). The book assumes the principle itself, together with Ω♯-resizing; both follow from Ω⁺-resizing. Least ordinals are unique (`least-unique`{.Agda}). So a property of ordinals with small copies that some ordinal satisfies as a sheaf existential has a least ordinal as data without the description principle (`leastOrd`{.Agda}). Under the description principle, a stable property satisfied up to double negation has one too (`describeLeastOrd`{.Agda}). Thus the stable reading costs nothing on truth values and exactly the description principle on existence as data, as the table records.

| Statement | Cost |
| --- | --- |
| stable identity `stable≡V♯`{.Agda} | none |
| stable atoms and `𝒮̄ᵥ`{.Agda} | none |
| definite descriptions `describe`{.Agda} | the description principle |
| stable resizing `Description→StableResizing`{.Agda} | the description principle |
| least ordinals `leastOrd`{.Agda} | Ω♯-resizing |
| least ordinals from a double negation `describeLeastOrd`{.Agda} | the description principle and Ω♯-resizing |
: What the stable reading of the hierarchy and its least ordinals cost

The next chapter states the axioms of ZF in the structure `𝒮̄ᵥ`{.Agda} and records, axiom by axiom, what each one assumes.
<!--zh-->
## 小结

在稳定读法中读累积层级，在真值层面不花任何代价。相等与成员关系是有小副本的零化命题，因而是稳定的 (`stable≡V♯`{.Agda}、`stable∈`{.Agda})，它们构成结构 `𝒮̄ᵥ`{.Agda}。这种读法不能免费提供的，是作为数据的存在。描述原理 `Description ℓ`{.Agda} 提供它：累积层级是高一级的层，这相当于 `V♯`{.Agda} 的提取原理 (`Description↔Extraction`{.Agda})，并给出限定摹状词 `describe`{.Agda}。它是一个载体的性质，位于两条关于命题的原理之间：零化命题降级蕴涵它 (`NullResizing→Description`{.Agda})，它又蕴涵稳定命题降级 (`Description→StableResizing`{.Agda}、`stable-small`{.Agda})。本书假设的是这条原理本身以及 Ω♯ 降级；二者都由 Ω⁺ 降级推出。最小序数是唯一的 (`least-unique`{.Agda})。所以，有小副本、且以层化存在量化的方式被某个序数满足的序数性质，无需描述原理就有作为数据的最小序数 (`leastOrd`{.Agda})；在描述原理之下，在双重否定意义下被满足的稳定性质也有最小序数 (`describeLeastOrd`{.Agda})。因此，如下表所记，稳定读法在真值上不花代价，在作为数据的存在上恰好花费描述原理。

| 陈述 | 代价 |
| --- | --- |
| 稳定的相等 `stable≡V♯`{.Agda} | 无 |
| 稳定原子与 `𝒮̄ᵥ`{.Agda} | 无 |
| 限定摹状词 `describe`{.Agda} | 描述原理 |
| 稳定命题降级 `Description→StableResizing`{.Agda} | 描述原理 |
| 最小序数 `leastOrd`{.Agda} | Ω♯ 降级 |
| 由双重否定得到的最小序数 `describeLeastOrd`{.Agda} | 描述原理与 Ω♯ 降级 |
: 累积层级的稳定读法及其最小序数的代价

下一章在结构 `𝒮̄ᵥ`{.Agda} 中陈述 ZF 的公理，并逐条记录每条公理所需的假设。
<!--ja-->
## まとめ

累積階層を安定な読み方で読むことは、真理値の段では代価がない。相等と帰属は小さな複製をもつ零化命題なので安定であり (`stable≡V♯`{.Agda}、`stable∈`{.Agda})、それらは構造 `𝒮̄ᵥ`{.Agda} をなす。この読み方が無償では与えないのは、データとしての存在である。記述原理 `Description ℓ`{.Agda} がそれを与える。累積階層は一つ上のレベルの層であり、これは `V♯`{.Agda} の抽出原理にあたり (`Description↔Extraction`{.Agda})、確定記述 `describe`{.Agda} を与える。記述原理は一つの台の性質であり、命題についての二つの原理の間に位置する。零化命題リサイズは記述原理を導き (`NullResizing→Description`{.Agda})、記述原理は安定命題リサイズを導く (`Description→StableResizing`{.Agda}、`stable-small`{.Agda})。本書が仮定するのはこの原理そのものと Ω♯ リサイズであり、どちらも Ω⁺ リサイズから従う。最小の順序数は一意である (`least-unique`{.Agda})。そのため、小さな複製をもち、ある順序数が層化存在量化として満たす順序数の性質は、記述原理なしに最小の順序数をデータとしてもつ (`leastOrd`{.Agda})。記述原理のもとでは、二重否定の意味で満たされる安定な性質も最小の順序数をもつ (`describeLeastOrd`{.Agda})。したがって、表のとおり、安定な読み方は真理値には代価がなく、データとしての存在にはちょうど記述原理を代価とする。

| 言明 | 代価 |
| --- | --- |
| 安定な相等 `stable≡V♯`{.Agda} | なし |
| 安定な原子と `𝒮̄ᵥ`{.Agda} | なし |
| 確定記述 `describe`{.Agda} | 記述原理 |
| 安定命題リサイズ `Description→StableResizing`{.Agda} | 記述原理 |
| 最小の順序数 `leastOrd`{.Agda} | Ω♯ リサイズ |
| 二重否定からの最小の順序数 `describeLeastOrd`{.Agda} | 記述原理と Ω♯ リサイズ |
: 累積階層の安定な読み方とその最小の順序数の代価

次の章では構造 `𝒮̄ᵥ`{.Agda} の中で ZF の公理を述べ、公理ごとに、それが何を仮定するかを記録する。
<!--/-->
