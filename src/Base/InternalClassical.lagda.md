```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module Base.InternalClassical where
```

<!--en-->
# Internal classical logic
<!--zh-->
# 内部经典逻辑
<!--ja-->
# 内部の古典論理
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity
  using ( hasSize; PropResizing; Ω⁺Resizing; Ω⁺Resizing→PropResizing )
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isPropIsNull; stable→null; isSheaf; isPropIsSheaf; glueSheaf
        ; glueSheaf-β; sepSheaf; isSheafΠ; isSheafΣnull; isSheaf→null
        ; Ω♯⁺≡; isSetΩ♯[]; isSheafΩ♯[]; glueΩ♯[]; glueΩ♯[]-β; sepΩ♯[]
        ; null∥∥♯; null∧; null⇒; null⊤; null⊥; nullΠ
        ; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; squash♯; irrefutable♯; rec♯; map♯; ∥∥♯→¬¬
        ; Ω♯⁺; ⟨_⟩♯; Ω♯; Ω♯≡; ↑⁺; module Connectives )
```

<!--en-->
Excluded middle would decide every proposition from outside, and the choice principles of classical set theory already imply it (Diaconescu's theorem), so this book assumes neither. Classical reasoning is recovered inside instead: within the logic of null propositions, a proposition either holds or is refuted, although nothing outside that logic learns which. This chapter establishes that internal classical logic and identifies exactly what it costs. We show that case distinction into a sheaf needs no axiom, that the sheaves form a sheaf, and that a unique element of a sheaf can be extracted. Once every null proposition has a copy one universe level down, every null proposition is stable, so that excluded middle holds internally. We then state the book's single assumption, prove that it splits into two halves, one for the logic and one for the size of the small truth values, and show that the half used by the logic cannot be found inside it. Two questions remain from the preceding chapters:

- Can a case distinction on an undecided proposition produce data?
- What must be added to the logic of null propositions to make it classical?
<!--zh-->
排中律会从外部判定每个命题，而经典集合论中的选择原理已经蕴涵它 (Diaconescu 定理)，所以本书两者都不假设。经典推理改为在内部恢复：在零化命题的逻辑中，一个命题要么成立、要么被反驳，只是这个逻辑之外的任何东西都不知道是哪一种。本章建立这种内部经典逻辑，并确切地指出它的代价。我们证明分情形落到[层]{.term-ref #sheaf}上无需公理，[层]{.term-ref #sheaf}构成一个[层]{.term-ref #sheaf}，[层]{.term-ref #sheaf}中的唯一元素可以被取出。一旦每个零化命题都在低一个宇宙等级中有副本，每个零化命题就都是稳定命题，从而排中律在内部成立。随后我们陈述本书唯一的假设，证明它分解为两半，一半供逻辑使用，另一半关乎小真值的大小，并说明逻辑所用的那一半无法在逻辑内部找到。前面几章留下两个问题：

- 对一个未被判定的命题分情形，能否产生数据？
- 要使零化命题的逻辑成为经典逻辑，必须添加什么？
<!--ja-->
排中律は外部からすべての命題を判定するものであり、古典集合論の選択原理はすでにそれを含意する (Diaconescu の定理)。そのため本書はどちらも仮定しない。古典的推論は代わりに内部で回復される。零化命題の論理の中では、命題は成り立つか反駁されるかのどちらかであるが、その論理の外にあるものはどちらであるかを知らない。本章はこの内部の古典論理を確立し、その代価を正確に特定する。層への場合分けには公理が要らないこと、層全体が層をなすこと、層の一意な元を取り出せることを示す。すべての零化命題が一つ下の宇宙レベルに複製をもてば、すべての零化命題は安定であり、内部で排中律が成り立つ。続いて本書の唯一の仮定を述べ、それが論理のための半分と小さな真理値の大きさのための半分に分かれることを証明し、論理が使う半分は論理の内部では見いだせないことを示す。これまでの章から二つの問いが残っている。

- 判定されていない命題についての場合分けは、データを作れるか。
- 零化命題の論理を古典的にするには、何を加えなければならないか。
<!--/-->

<!--en-->
## Case distinction into sheaves

A proposition `P`{.Agda} and its negation are mutually exclusive, so their sum is again a proposition. Excluded middle would say that this sum holds. Without it, the sum is still irrefutable, and that is enough to glue the two branches of a case distinction in any sheaf. The module below fixes `P`{.Agda}.
<!--zh-->
## 分情形落到[层]{.term-ref #sheaf}上

命题 `P`{.Agda} 与它的否定互相排斥，所以二者之和仍是命题。排中律会断言这个和成立。没有排中律时，这个和仍然是不可反驳的，而这已足以在任意[层]{.term-ref #sheaf}中粘合分情形的两个分支。下面的模块固定 `P`{.Agda}。
<!--ja-->
## 層への場合分け

命題 `P`{.Agda} とその否定は互いに排反なので、それらの直和もまた命題である。排中律はこの直和が成り立つと主張するものである。排中律がなくてもこの直和は反論不能であり、それだけで任意の層の中で場合分けの二つの分岐を貼り合わせられる。次のモジュールは `P`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ₀ : Level} (P : hProp ℓ₀) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`decProp`{.Agda}) The proposition `⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda} says that `P`{.Agda} is decided. Its propositionhood comes from `isProp⊎`{.Agda}: both summands are propositions, and a proof of `P`{.Agda} and a refutation of `P`{.Agda} cannot coexist.
<!--zh-->
**构造** (`decProp`{.Agda}) 命题 `⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda} 说 `P`{.Agda} 已被判定。它的命题性来自 `isProp⊎`{.Agda}：两个加项都是命题，而 `P`{.Agda} 的证明与 `P`{.Agda} 的反驳不能同时存在。
<!--ja-->
**構成** (`decProp`{.Agda}) 命題 `⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda} は、`P`{.Agda} が判定されていることを述べる。その命題性は `isProp⊎`{.Agda} による。二つの成分はどちらも命題であり、`P`{.Agda} の証明と `P`{.Agda} の反駁は共存できない。
<!--/-->

```agda
  open import Cubical.Data.Sum.Properties using ( isProp⊎ )

  decProp : hProp ℓ₀
  decProp = (⟨ P ⟩ ⊎ ⟨ ¬ P ⟩) , isProp⊎ ⟨ P ⟩isProp ⟨ ¬ P ⟩isProp λ p np → np p
```

<!--en-->
**Lemma** (`irrefutableDec`{.Agda}) The decision proposition is irrefutable, constructively. Let a refutation `k`{.Agda} of the sum be given. Composing `k`{.Agda} with `inl`{.Agda} refutes `P`{.Agda}; that refutation, passed to `k`{.Agda} through `inr`{.Agda}, is a contradiction.
<!--zh-->
**引理** (`irrefutableDec`{.Agda}) 判定命题是不可反驳的，而且这是构造性的。给定这个和的反驳 `k`{.Agda}。把 `k`{.Agda} 与 `inl`{.Agda} 复合便反驳了 `P`{.Agda}；再把这个反驳经 `inr`{.Agda} 交给 `k`{.Agda}，就得到矛盾。
<!--ja-->
**補題** (`irrefutableDec`{.Agda}) 判定の命題は構成的に反論不能である。直和の反駁 `k`{.Agda} が与えられたとする。`k`{.Agda} を `inl`{.Agda} と合成すると `P`{.Agda} の反駁が得られ、その反駁を `inr`{.Agda} を通して `k`{.Agda} に渡すと矛盾になる。
<!--/-->

```agda
  irrefutableDec : isIrrefutable decProp
  irrefutableDec k = k (inr λ x → k (inl x))
```

<!--en-->
The two branches are given as maps from `⟨ P ⟩`{.Agda} and from `⟨ ¬ P ⟩`{.Agda} into a sheaf `Y`{.Agda}.
<!--zh-->
两个分支分别由从 `⟨ P ⟩`{.Agda} 与从 `⟨ ¬ P ⟩`{.Agda} 到[层]{.term-ref #sheaf} `Y`{.Agda} 的映射给出。
<!--ja-->
二つの分岐は、`⟨ P ⟩`{.Agda} と `⟨ ¬ P ⟩`{.Agda} から層 `Y`{.Agda} への写像として与えられる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {ℓ} {Y : Type ℓ} (s : isSheaf ℓ₀ Y) (f : ⟨ P ⟩ → Y) (g : ⟨ ¬ P ⟩ → Y) where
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
    caseSheaf-no : (y : ⟨ ¬ P ⟩) → caseSheaf ≡ g y
    caseSheaf-no y = glueSheaf-β s decProp irrefutableDec (⊎-rec f g) (inr y)
```

</div>
</details>

</div>
</details>

<!--en-->
The case distinction does not decide `P`{.Agda}. It produces one element of `Y`{.Agda}, and the two lemmas say what that element is once either branch becomes available; no branch is ever selected. This answers the first question for sheaf targets: a case distinction on an undecided proposition produces data, provided the data lives in a sheaf.
<!--zh-->
分情形并没有判定 `P`{.Agda}。它产生 `Y`{.Agda} 的一个元素，两条引理说明一旦某个分支可用，这个元素是什么；分支从未被选中。对于以[层]{.term-ref #sheaf}为目标的情形，这回答了第一个问题：只要数据位于[层]{.term-ref #sheaf}中，对未被判定的命题分情形就能产生数据。
<!--ja-->
場合分けは `P`{.Agda} を判定しない。それは `Y`{.Agda} の一つの元を作り、二つの補題は、どちらかの分岐が使えるようになったときにその元が何であるかを述べる。分岐が選ばれることはない。層を行き先とする場合について、これで第一の問いに答えたことになる。データが層の中にある限り、判定されていない命題についての場合分けはデータを作れる。
<!--/-->

<!--en-->
## The [universe of sheaves]{.term-intro #universe-of-sheaves}

Case distinction can also produce types and structures, because the sheaves themselves form a sheaf.

**Definition** (`𝔅`{.Agda}) The universe of sheaves `𝔅 ℓ₀ ℓ`{.Agda} pairs a type at level `ℓ-max ℓ₀ ℓ`{.Agda} with a proof that it is a sheaf for `ℓ₀`{.Agda}.
<!--zh-->
## [层宇宙]{.term-intro #universe-of-sheaves}

分情形还能产生类型与结构，因为[层]{.term-ref #sheaf}本身构成一个[层]{.term-ref #sheaf}。

**定义** (`𝔅`{.Agda}) 层宇宙 `𝔅 ℓ₀ ℓ`{.Agda} 把等级 `ℓ-max ℓ₀ ℓ`{.Agda} 上的类型与「它相对于 `ℓ₀`{.Agda} 是[层]{.term-ref #sheaf}」的证明配成一对。
<!--ja-->
## [層の宇宙]{.term-intro #universe-of-sheaves}

層そのものが層をなすので、場合分けは型や構造も作れる。

**定義** (`𝔅`{.Agda}) 層の宇宙 `𝔅 ℓ₀ ℓ`{.Agda} は、レベル `ℓ-max ℓ₀ ℓ`{.Agda} の型と、それが `ℓ₀`{.Agda} に関して層であることの証明を対にする。
<!--/-->

```agda
𝔅 : (ℓ₀ ℓ : Level) → Type (ℓ-max (ℓ-suc ℓ₀) (ℓ-suc ℓ))
𝔅 ℓ₀ ℓ = Σ[ Y ∶ Type (ℓ-max ℓ₀ ℓ) ] isSheaf ℓ₀ Y
```

<!--en-->
The gluing in `𝔅`{.Agda} is the dependent function type over the irrefutable proposition, and univalence turns the required equivalences of types into paths. The module below fixes the two levels.
<!--zh-->
`𝔅`{.Agda} 中的粘合就是不可反驳命题上的依值函数类型，泛等性把所需的类型等价变成路径。下面的模块固定两个等级。
<!--ja-->
`𝔅`{.Agda} での貼り合わせは反論不能な命題上の依存関数型であり、一価性が必要な型同値をパスに変える。次のモジュールは二つのレベルを固定する。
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
  glue𝔅 : (P : hProp ℓ₀) → isIrrefutable P → (⟨ P ⟩ → 𝔅 ℓ₀ ℓ) → 𝔅 ℓ₀ ℓ
  glue𝔅 P d F = ((p : ⟨ P ⟩) → F p .fst) , isSheafΠ (λ p → F p .snd)
```

<!--en-->
**Lemma** (`glue𝔅-β`{.Agda}) Gluing and then restricting returns the family. At a proof `p`{.Agda}, the domain `⟨ P ⟩`{.Agda} is contractible, so `Π-contractDom`{.Agda} gives an equivalence from the glued type to `F p .fst`{.Agda}; univalence makes it a path, and `Σ≡Prop`{.Agda} ignores the sheaf proofs.
<!--zh-->
**引理** (`glue𝔅-β`{.Agda}) 先粘合再限制，得回原来的族。在证明 `p`{.Agda} 处，定义域 `⟨ P ⟩`{.Agda} 可缩，所以 `Π-contractDom`{.Agda} 给出从粘合所得类型到 `F p .fst`{.Agda} 的等价；泛等性把它变成路径，`Σ≡Prop`{.Agda} 则忽略[层]{.term-ref #sheaf}性的证明。
<!--ja-->
**補題** (`glue𝔅-β`{.Agda}) 貼り合わせてから制限すると、元の族に戻る。証明 `p`{.Agda} では定義域 `⟨ P ⟩`{.Agda} が可縮なので、`Π-contractDom`{.Agda} が貼り合わせた型から `F p .fst`{.Agda} への同値を与える。一価性がそれをパスに変え、`Σ≡Prop`{.Agda} が層であることの証明を無視する。
<!--/-->

```agda
  open import Cubical.Foundations.Univalence using ( ua )

  glue𝔅-β : (P : hProp ℓ₀) (d : isIrrefutable P) (F : ⟨ P ⟩ → 𝔅 ℓ₀ ℓ) → (λ _ → glue𝔅 P d F) ≡ F
  glue𝔅-β P d F = funExt λ p →
    Σ≡Prop (isPropIsSheaf ℓ₀) (ua (Π-contractDom (inhProp→isContr p ⟨ P ⟩isProp)))
```

<!--en-->
**Lemma** (`glue𝔅-const`{.Agda}) Gluing a constant family returns its value. For a sheaf `Y`{.Agda}, the constant map from `Y`{.Agda} to `⟨ P ⟩ → Y`{.Agda} is an equivalence by assumption, and its inverse, made a path by univalence, identifies the glued type with `Y`{.Agda}.
<!--zh-->
**引理** (`glue𝔅-const`{.Agda}) 粘合常值族得回其值。对[层]{.term-ref #sheaf} `Y`{.Agda}，从 `Y`{.Agda} 到 `⟨ P ⟩ → Y`{.Agda} 的常值映射按假设是等价，它的逆经泛等性成为路径，把粘合所得类型等同于 `Y`{.Agda}。
<!--ja-->
**補題** (`glue𝔅-const`{.Agda}) 定値の族を貼り合わせると、その値に戻る。層 `Y`{.Agda} では、`Y`{.Agda} から `⟨ P ⟩ → Y`{.Agda} への定値写像は仮定により同値であり、その逆を一価性でパスにすると、貼り合わせた型が `Y`{.Agda} と同一視される。
<!--/-->

```agda
  open import Cubical.Foundations.Equiv using ( invEquiv )

  glue𝔅-const : (P : hProp ℓ₀) (d : isIrrefutable P) (Y : 𝔅 ℓ₀ ℓ) → glue𝔅 P d (λ _ → Y) ≡ Y
  glue𝔅-const P d (Y , sY) = Σ≡Prop (isPropIsSheaf ℓ₀) (ua (invEquiv ((λ y _ → y) , sY P d)))
```

<!--en-->
**Theorem** (`isSheaf𝔅`{.Agda}) The universe of sheaves is a sheaf. The two lemmas are the two round-trip laws of an isomorphism between `𝔅 ℓ₀ ℓ`{.Agda} and its functions out of an irrefutable `⟨ P ⟩`{.Agda}, whose forward map is the constant map.
<!--zh-->
**定理** (`isSheaf𝔅`{.Agda}) 层宇宙是[层]{.term-ref #sheaf}。两条引理正是 `𝔅 ℓ₀ ℓ`{.Agda} 与从不可反驳的 `⟨ P ⟩`{.Agda} 出发到它的函数之间一个同构的两条往返律，这个同构的正向映射就是常值映射。
<!--ja-->
**定理** (`isSheaf𝔅`{.Agda}) 層の宇宙は層である。二つの補題は、`𝔅 ℓ₀ ℓ`{.Agda} と、反論不能な `⟨ P ⟩`{.Agda} からそれへの関数との間の同型の二つの往復則であり、この同型の順方向の写像が定値写像である。
<!--/-->

```agda
  isSheaf𝔅 : isSheaf ℓ₀ (𝔅 ℓ₀ ℓ)
  isSheaf𝔅 P d = isoToEquiv (iso (λ Y _ → Y) (glue𝔅 P d) (glue𝔅-β P d) (glue𝔅-const P d)) .snd
```

</div>
</details>

<!--en-->
## Definite description

A sheaf existential does not in general supply a witness. When the witness is unique and lies in a sheaf, however, it can be obtained as data. This is the [definite description]{.term-intro #definite-description} of the element satisfying a property. The module below fixes a sheaf `Y`{.Agda}, a property `φ`{.Agda} with null values, and its uniqueness.
<!--zh-->
## 限定摹状词

层化存在量化一般不提供见证。然而当见证唯一且位于[层]{.term-ref #sheaf}中时，它可以作为数据取得。这就是满足某一性质的元素的[限定摹状词]{.term-intro #definite-description}。下面的模块固定一个[层]{.term-ref #sheaf} `Y`{.Agda}、一个取值为零化命题的性质 `φ`{.Agda}，以及它的唯一性。
<!--ja-->
## 確定記述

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
No resizing enters. The sheaf existential at level `ℓ₀`{.Agda} can be eliminated into any null proposition, whatever its level, and uniqueness makes the type of witnesses such a proposition.
<!--zh-->
这里没有用到任何降级。等级 `ℓ₀`{.Agda} 上的层化存在量化可以消去到任何零化命题之中，不论其等级如何，而唯一性使见证的类型成为这样的命题。
<!--ja-->
ここにリサイズは現れない。レベル `ℓ₀`{.Agda} の層化存在量化は、レベルにかかわらず任意の零化命題へ除去でき、一意性が証人の型をそのような命題にする。
<!--/-->

<!--en-->
## [Null resizing]{.term-intro #null-resizing} and stability

The preceding chapter showed that stable propositions are null. The converse needs one more ingredient. Nullness only tests irrefutable hypotheses at the level `ℓ`{.Agda}, while for a truth value `A`{.Agda} at level `ℓ-suc ℓ`{.Agda} the hypothesis `¬ ¬ A`{.Agda} concerns `A`{.Agda} itself. To use `¬ ¬ A`{.Agda} as an irrefutable hypothesis, `A`{.Agda} needs an equivalent copy at level `ℓ`{.Agda}. Only null propositions will ever need one.

**Definition** (`NullResizing`{.Agda}) Null resizing at level `ℓ`{.Agda} gives every null proposition at level `ℓ-suc ℓ`{.Agda} an equivalent proposition at level `ℓ`{.Agda}.
<!--zh-->
## [零化命题降级]{.term-intro #null-resizing}与稳定性

上一章证明了稳定命题都是零化命题。反方向还需要一样东西。零化性只检验等级 `ℓ`{.Agda} 上的不可反驳的假设，而对等级 `ℓ-suc ℓ`{.Agda} 上的真值 `A`{.Agda}，假设 `¬ ¬ A`{.Agda} 涉及的是 `A`{.Agda} 本身。要把 `¬ ¬ A`{.Agda} 当作不可反驳的假设使用，`A`{.Agda} 需要在等级 `ℓ`{.Agda} 上有一个等价副本。需要这种副本的只会是零化命题。

**定义** (`NullResizing`{.Agda}) 等级 `ℓ`{.Agda} 上的零化命题降级为等级 `ℓ-suc ℓ`{.Agda} 上的每个零化命题提供等级 `ℓ`{.Agda} 上的一个等价命题。
<!--ja-->
## [零化命題リサイズ]{.term-intro #null-resizing}と安定性

前章では、安定な命題が零化命題であることを示した。逆向きにはもう一つの材料が要る。零化性はレベル `ℓ`{.Agda} の反論不能な仮定だけを検査するが、レベル `ℓ-suc ℓ`{.Agda} の真理値 `A`{.Agda} にとって、仮定 `¬ ¬ A`{.Agda} は `A`{.Agda} 自身にかかわる。`¬ ¬ A`{.Agda} を反論不能な仮定として使うには、`A`{.Agda} がレベル `ℓ`{.Agda} に同値な複製をもつ必要がある。そのような複製を必要とするのは零化命題だけである。

**定義** (`NullResizing`{.Agda}) レベル `ℓ`{.Agda} の零化命題リサイズは、レベル `ℓ-suc ℓ`{.Agda} のすべての零化命題に、レベル `ℓ`{.Agda} の同値な命題を与える。
<!--/-->

```agda
NullResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
NullResizing ℓ = (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → hasSize ℓ A
```

<!--en-->
**Lemma** (`isPropHasSize`{.Agda}) A proposition has at most one copy at a given level. Two copies imply each other through the original, so `⇔toPath`{.Agda} identifies them; the equivalences need no comparison, since equivalences between propositions form a proposition (`isOfHLevel≃`{.Agda}). In particular, null resizing is itself a proposition.
<!--zh-->
**引理** (`isPropHasSize`{.Agda}) 一个命题在给定等级上至多有一个副本。两个副本经由原命题互相蕴涵，所以 `⇔toPath`{.Agda} 把它们等同起来；等价无需比较，因为命题之间的等价构成命题 (`isOfHLevel≃`{.Agda})。特别地，零化命题降级本身是一个命题。
<!--ja-->
**補題** (`isPropHasSize`{.Agda}) 命題は、与えられたレベルに高々一つの複製しかもたない。二つの複製は元の命題を通して互いに他を含意するので、`⇔toPath`{.Agda} がそれらを同一視する。命題の間の同値は命題をなす (`isOfHLevel≃`{.Agda}) ので、同値を比べる必要はない。特に、零化命題リサイズそれ自体が命題である。
<!--/-->

```agda
open import Cubical.Foundations.HLevels using ( isOfHLevel≃ )

isPropHasSize : ∀ {ℓ₁} (ℓ₂ : Level) (A : hProp ℓ₁) → isProp (hasSize ℓ₂ A)
isPropHasSize ℓ₂ A (Q , e) (Q' , e') =
  Σ≡Prop (λ R → isOfHLevel≃ 1 ⟨ A ⟩isProp ⟨ R ⟩isProp)
         (⇔toPath (λ q → equivFun e' (invEq e q)) (λ q' → equivFun e (invEq e' q')))
```

<!--en-->
The module below assumes null resizing as the parameter `nr`{.Agda}. Its only role is to make an irrefutable hypothesis small enough to be tested.
<!--zh-->
下面的模块把零化命题降级作为参数 `nr`{.Agda} 假设下来。它唯一的作用是把不可反驳的假设变得足够小，从而可以被检验。
<!--ja-->
次のモジュールは零化命題リサイズを引数 `nr`{.Agda} として仮定する。その唯一の役割は、反論不能な仮定を検査できるほど小さくすることである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Classical {ℓ : Level} (nr : NullResizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`null→stable`{.Agda}) Every null proposition at level `ℓ-suc ℓ`{.Agda} is stable.
<!--zh-->
**引理** (`null→stable`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上的每个零化命题都是稳定命题。
<!--ja-->
**補題** (`null→stable`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} のすべての零化命題は安定である。
<!--/-->

```agda
  null→stable : (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → ⟨ ¬ ¬ A ⟩ → ⟨ A ⟩
```

<!--en-->
**Proof** Let `A`{.Agda} be null with proof `nA`{.Agda}, and let `nna : ⟨ ¬ ¬ A ⟩`{.Agda} be given. Null resizing gives a proposition `nr A nA .fst`{.Agda} at level `ℓ`{.Agda} with an equivalence `nr A nA .snd`{.Agda} from `⟨ A ⟩`{.Agda}. The small proposition is irrefutable: a refutation of it, composed with the equivalence, refutes `A`{.Agda}, which `nna`{.Agda} excludes. Nullness, applied to this irrefutable hypothesis and to the inverse of the equivalence, proves `A`{.Agda}.
<!--zh-->
**证明** 设 `A`{.Agda} 是零化命题，证明为 `nA`{.Agda}，并给定 `nna : ⟨ ¬ ¬ A ⟩`{.Agda}。零化命题降级给出等级 `ℓ`{.Agda} 上的命题 `nr A nA .fst`{.Agda}，以及从 `⟨ A ⟩`{.Agda} 到它的等价 `nr A nA .snd`{.Agda}。这个小命题是不可反驳的：它的反驳与该等价复合后反驳了 `A`{.Agda}，而这被 `nna`{.Agda} 排除。把零化性作用于这个不可反驳的假设与等价的逆，便证明了 `A`{.Agda}。
<!--ja-->
**証明** `A`{.Agda} を零化命題とし、その証明を `nA`{.Agda} とする。さらに `nna : ⟨ ¬ ¬ A ⟩`{.Agda} が与えられたとする。零化命題リサイズにより、レベル `ℓ`{.Agda} の命題 `nr A nA .fst`{.Agda} と、`⟨ A ⟩`{.Agda} からの同値 `nr A nA .snd`{.Agda} が得られる。この小さな命題は反論不能である。その反駁を同値と合成すると `A`{.Agda} の反駁になるが、これは `nna`{.Agda} によって排除される。この反論不能な仮定と同値の逆に零化性を適用すれば、`A`{.Agda} が証明される。
<!--/-->

```agda
  null→stable A nA nna =
    nA (nr A nA .fst) (λ nq → nna λ a → nq (equivFun (nr A nA .snd) a)) (invEq (nr A nA .snd))
```

<!--en-->
**Corollary** (`stable↔null`{.Agda}) Under null resizing, a proposition at level `ℓ-suc ℓ`{.Agda} is null exactly when it is stable: one direction is `stable→null`{.Agda}, the other is the lemma above.
<!--zh-->
**推论** (`stable↔null`{.Agda}) 在零化命题降级之下，等级 `ℓ-suc ℓ`{.Agda} 上的命题是零化命题当且仅当它是稳定命题：一个方向是 `stable→null`{.Agda}，另一个方向是上面的引理。
<!--ja-->
**系** (`stable↔null`{.Agda}) 零化命題リサイズのもとでは、レベル `ℓ-suc ℓ`{.Agda} の命題が零化命題であることと安定であることは同値である。一方の向きは `stable→null`{.Agda}、他方は上の補題である。
<!--/-->

```agda
  stable↔null : (Q : hProp (ℓ-suc ℓ))
              → ((⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩) → isNull ℓ Q) × (isNull ℓ Q → ⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩)
  stable↔null Q = stable→null ℓ Q , null→stable Q
```

<!--en-->
**Lemma** (`¬¬→∥∥♯`{.Agda}) Under null resizing, an irrefutable truncated existential yields the sheaf existential. The sheaf existential is a null proposition, and it is irrefutable, because a refutation of it refutes every truncated witness. So `null→stable`{.Agda} proves it.
<!--zh-->
**引理** (`¬¬→∥∥♯`{.Agda}) 在零化命题降级之下，不可反驳的截断存在给出层化存在量化。层化存在量化是零化命题，而且是不可反驳的，因为它的反驳会反驳每个截断的见证。所以 `null→stable`{.Agda} 证明了它。
<!--ja-->
**補題** (`¬¬→∥∥♯`{.Agda}) 零化命題リサイズのもとでは、反論不能な切り詰めた存在から層化存在量化が得られる。層化存在量化は零化命題であり、しかも反論不能である。その反駁はすべての切り詰めた証人を反駁するからである。したがって `null→stable`{.Agda} がそれを証明する。
<!--/-->

```agda
  ¬¬→∥∥♯ : {X : Type (ℓ-suc ℓ)} → isIrrefutable ∥ X ∥ₚ → ∥ X ∥♯[ ℓ ]
  ¬¬→∥∥♯ {X} nnx =
    null→stable ∥ X ∥♯ₚ[ ℓ ] (null∥∥♯ X) λ k → nnx (rec₁ isProp⊥ λ x → k ∣ x ∣♯)
```

<!--en-->
**Theorem** (`excluded-middle`{.Agda}) Under null resizing, every proposition at level `ℓ-suc ℓ`{.Agda} is decided in the sheaf existential. The truncated decision is irrefutable by the argument of `irrefutableDec`{.Agda}, and the previous lemma turns it into the sheaf existential.
<!--zh-->
**定理** (`excluded-middle`{.Agda}) 在零化命题降级之下，等级 `ℓ-suc ℓ`{.Agda} 上的每个命题都在层化存在量化中被判定。截断的判定按 `irrefutableDec`{.Agda} 的论证是不可反驳的，前一条引理把它变成层化存在量化。
<!--ja-->
**定理** (`excluded-middle`{.Agda}) 零化命題リサイズのもとでは、レベル `ℓ-suc ℓ`{.Agda} のすべての命題は層化存在量化の中で判定される。切り詰めた判定は `irrefutableDec`{.Agda} の論証によって反論不能であり、前の補題がそれを層化存在量化に変える。
<!--/-->

```agda
  excluded-middle : (Q : hProp (ℓ-suc ℓ)) → ∥ ⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩ ∥♯[ ℓ ]
  excluded-middle Q = ¬¬→∥∥♯ λ k → k ∣ inr (λ q → k ∣ inl q ∣₁) ∣₁
```

<!--en-->
**Corollary** (`byCases`{.Agda}) A null goal can be proved by cases on any proposition at level `ℓ-suc ℓ`{.Agda}: eliminate the internal decision into the goal with `rec♯`{.Agda}.
<!--zh-->
**推论** (`byCases`{.Agda}) 零化的目标可以对等级 `ℓ-suc ℓ`{.Agda} 上的任意命题分情形来证明：用 `rec♯`{.Agda} 把内部判定消去到目标中。
<!--ja-->
**系** (`byCases`{.Agda}) 零化命題であるゴールは、レベル `ℓ-suc ℓ`{.Agda} の任意の命題についての場合分けで証明できる。`rec♯`{.Agda} で内部の判定をゴールへ除去すればよい。
<!--/-->

```agda
  byCases : ∀ {ℓ'} (Q : hProp (ℓ-suc ℓ)) (Z : hProp ℓ') → isNull ℓ Z
          → (⟨ Q ⟩ → ⟨ Z ⟩) → (⟨ ¬ Q ⟩ → ⟨ Z ⟩) → ⟨ Z ⟩
  byCases Q Z nZ f g = rec♯ Z nZ (⊎-rec f g) (excluded-middle Q)
```

</div>
</details>

<!--en-->
## What the assumption says

Null resizing is what the logic consumes, but the book does not assume it alone. Set theory also builds sets indexed by their members, and for that it needs truth values that fit into a small type. A single assumption covers both needs. It asks that the truth values of the logic of null propositions, taken as a whole, have a copy one level down.

**Definition** (`Ω♯⁺Resizing`{.Agda}) [Ω♯⁺-resizing]{.term-intro #sheaf-omega-resizing} at level `ℓ`{.Agda} is a type at level `ℓ`{.Agda} equivalent to `Ω♯⁺ ℓ`{.Agda}.
<!--zh-->
## 假设说了什么

逻辑所消耗的是零化命题降级，但本书并不单独假设它。集合论还要构造以其成员为索引的集合，为此需要能放进一个小类型的真值。一个假设同时满足这两项需要。它要求零化命题逻辑的真值作为整体在低一级有一个副本。

**定义** (`Ω♯⁺Resizing`{.Agda}) 等级 `ℓ`{.Agda} 上的 [Ω♯⁺ 降级]{.term-intro #sheaf-omega-resizing}是等级 `ℓ`{.Agda} 上一个与 `Ω♯⁺ ℓ`{.Agda} 等价的类型。
<!--ja-->
## 仮定が述べること

論理が消費するのは零化命題リサイズであるが、本書はそれだけを仮定するのではない。集合論は成員で添字づけられた集合も構成し、そのためには小さな型に収まる真理値が必要である。一つの仮定がこの二つの必要をともに満たす。それは、零化命題の論理の真理値が全体として一つ下のレベルに複製をもつことを求める。

**定義** (`Ω♯⁺Resizing`{.Agda}) レベル `ℓ`{.Agda} の [Ω♯⁺ リサイズ]{.term-intro #sheaf-omega-resizing}とは、`Ω♯⁺ ℓ`{.Agda} と同値なレベル `ℓ`{.Agda} の型である。
<!--/-->

```agda
Ω♯⁺Resizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
Ω♯⁺Resizing ℓ = Σ[ Ω ∶ Type ℓ ] (Ω♯⁺ ℓ ≃ Ω)
```

<!--en-->
The shape is that of [Ω⁺-resizing]{.term-ref #proposition-universe-resizing}, `Ω⁺Resizing ℓ`{.Agda}, which asks the same of every proposition at level `ℓ-suc ℓ`{.Agda}. Here only the null ones are asked for, so the new assumption is the weaker one.

**Theorem** (`Ω⁺Resizing→Ω♯⁺Resizing`{.Agda}) Ω⁺-resizing implies Ω♯⁺-resizing.
<!--zh-->
它的形状与 [Ω⁺ 降级]{.term-ref #proposition-universe-resizing} `Ω⁺Resizing ℓ`{.Agda} 相同，后者对等级 `ℓ-suc ℓ`{.Agda} 上的每个命题提出同样的要求。这里只要求零化命题，所以新的假设较弱。

**定理** (`Ω⁺Resizing→Ω♯⁺Resizing`{.Agda}) Ω⁺ 降级蕴涵 Ω♯⁺ 降级。
<!--ja-->
形は [Ω⁺ リサイズ]{.term-ref #proposition-universe-resizing} `Ω⁺Resizing ℓ`{.Agda} と同じであり、後者はレベル `ℓ-suc ℓ`{.Agda} のすべての命題に同じことを求める。ここでは零化命題だけが求められるので、新しい仮定のほうが弱い。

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
open import Cubical.Foundations.Equiv using ( compEquiv; invEquiv; propBiimpl→Equiv; secEq; retEq )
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
Ω♯⁺-resizing has two halves. The first is null resizing. The second concerns the small truth values `Ω♯ ℓ`{.Agda} of the preceding chapter, which are tested at their own level.

**Definition** (`isEssSmall`{.Agda}) A type at level `ℓ-suc ℓ`{.Agda} is essentially small when it is equivalent to a type at level `ℓ`{.Agda}.
<!--zh-->
Ω♯⁺ 降级有两半。第一半是零化命题降级。第二半涉及上一章的小真值 `Ω♯ ℓ`{.Agda}，它们在自己的等级上接受检验。

**定义** (`isEssSmall`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上的类型若等价于等级 `ℓ`{.Agda} 上的类型，就称它本质上是小的。
<!--ja-->
Ω♯⁺ リサイズには二つの半分がある。第一は零化命題リサイズである。第二は前章の小さな真理値 `Ω♯ ℓ`{.Agda} にかかわり、これらは自分のレベルで検査される。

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
open import Cubical.Foundations.Equiv using ( equivPathP )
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
**Definition** (`Ω♯Resizing`{.Agda}) The second half is [Ω♯-resizing]{.term-intro #omega-not-not-resizing}, the statement `Ω♯Resizing ℓ`{.Agda} that the small truth values `Ω♯ ℓ`{.Agda} form an essentially small type.
<!--zh-->
**定义** (`Ω♯Resizing`{.Agda}) 第二半是 [Ω♯ 降级]{.term-intro #omega-not-not-resizing}，即小真值 `Ω♯ ℓ`{.Agda} 构成本质上小的类型这一陈述 `Ω♯Resizing ℓ`{.Agda}。
<!--ja-->
**定義** (`Ω♯Resizing`{.Agda}) 第二の半分は [Ω♯ リサイズ]{.term-intro #omega-not-not-resizing}であり、小さな真理値 `Ω♯ ℓ`{.Agda} が本質的に小さな型をなすという主張 `Ω♯Resizing ℓ`{.Agda} である。
<!--/-->

```agda
Ω♯Resizing : (ℓ : Level) → Type (ℓ-suc ℓ)
Ω♯Resizing ℓ = isEssSmall (Ω♯ ℓ)
```

<!--en-->
The two halves recombine because, once null resizing is available, the two collections of truth values coincide.

**Lemma** (`Ω♯⁺≃Ω♯`{.Agda}) Under null resizing, `Ω♯⁺ ℓ`{.Agda} is equivalent to `Ω♯ ℓ`{.Agda}.
<!--zh-->
两半之所以能重新合成，是因为一旦有了零化命题降级，这两组真值就重合了。

**引理** (`Ω♯⁺≃Ω♯`{.Agda}) 在零化命题降级之下，`Ω♯⁺ ℓ`{.Agda} 等价于 `Ω♯ ℓ`{.Agda}。
<!--ja-->
二つの半分が組み直せるのは、零化命題リサイズがあれば二つの真理値の集まりが一致するからである。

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
**Construction** (`Ω♯⁺Resizing→NullResizing`{.Agda} `Ω♯⁺Resizing→Ω♯Resizing`{.Agda}) Ω♯⁺-resizing implies both halves.

- `Ω♯⁺Resizing→NullResizing`{.Agda} gives a null proposition `A`{.Agda} the small proposition that its code equals the code of truth. The code lies in the set `Ω`{.Agda}, so this is a proposition at level `ℓ`{.Agda}; a proof of `A`{.Agda} identifies `A`{.Agda} with truth, and conversely a path between codes returns, through `congEquiv`{.Agda}, as a path from truth to `A`{.Agda}.
- `Ω♯⁺Resizing→Ω♯Resizing`{.Agda} composes the inverse of the given equivalence with `Ω♯⁺≃Ω♯`{.Agda}, at the null resizing just obtained.

`-- perf:` the two halves are sealed where they are born, so that a module applied at `Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r`{.Agda} meets an atom rather than an unfolded equivalence.
<!--zh-->
**构造** (`Ω♯⁺Resizing→NullResizing`{.Agda} `Ω♯⁺Resizing→Ω♯Resizing`{.Agda}) Ω♯⁺ 降级蕴涵两半。

- `Ω♯⁺Resizing→NullResizing`{.Agda} 为零化命题 `A`{.Agda} 提供小命题「它的编码等于真的编码」。编码位于集合 `Ω`{.Agda} 中，所以这是等级 `ℓ`{.Agda} 上的命题；`A`{.Agda} 的证明把 `A`{.Agda} 等同于真，反过来，编码之间的路径经 `congEquiv`{.Agda} 取回为从真到 `A`{.Agda} 的路径。
- `Ω♯⁺Resizing→Ω♯Resizing`{.Agda} 把给定等价的逆与刚得到的零化命题降级下的 `Ω♯⁺≃Ω♯`{.Agda} 复合。

`-- perf:` 两半在诞生处封装，使得在 `Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r`{.Agda} 处应用的模块遇到的是一个原子，而不是展开的等价。
<!--ja-->
**構成** (`Ω♯⁺Resizing→NullResizing`{.Agda} `Ω♯⁺Resizing→Ω♯Resizing`{.Agda}) Ω♯⁺ リサイズは二つの半分をともに含意する。

- `Ω♯⁺Resizing→NullResizing`{.Agda} は零化命題 `A`{.Agda} に、その符号が真の符号に等しいという小さな命題を与える。符号は集合 `Ω`{.Agda} にあるので、これはレベル `ℓ`{.Agda} の命題である。`A`{.Agda} の証明は `A`{.Agda} を真と同一視し、逆に符号の間のパスは `congEquiv`{.Agda} を通して真から `A`{.Agda} へのパスとして戻る。
- `Ω♯⁺Resizing→Ω♯Resizing`{.Agda} は、与えられた同値の逆と、いま得た零化命題リサイズでの `Ω♯⁺≃Ω♯`{.Agda} を合成する。

`-- perf:` 二つの半分は生まれた場所で封じる。こうすると `Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r`{.Agda} で適用されたモジュールが出会うのは展開された同値ではなく原子である。
<!--/-->

```agda
opaque
  Ω♯⁺Resizing→NullResizing : ∀ {ℓ} → Ω♯⁺Resizing ℓ → NullResizing ℓ
  Ω♯⁺Resizing→NullResizing {ℓ} (Ω , e) A nA = Coded , propBiimpl→Equiv ⟨ A ⟩isProp (Coded .snd) to from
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
    code : Ω♯⁺ ℓ → Ω
    code = equivFun e
    Coded : hProp ℓ
    Coded = (code (⊤ , null⊤ ℓ) ≡ code (A , nA)) , isOfHLevelRespectEquiv 2 e (isSetΩ♯[] ℓ (ℓ-suc ℓ)) _ _
```

<!--en-->
A proof `a`{.Agda} of `A`{.Agda} identifies `A`{.Agda} with truth by `Ω♯⁺≡`{.Agda}, and `cong code`{.Agda} equates the codes. Conversely, `invEq (congEquiv e) q`{.Agda} returns a path of null propositions from a path of codes, and transporting `tt*`{.Agda} along it proves `A`{.Agda}.
<!--zh-->
`A`{.Agda} 的证明 `a`{.Agda} 由 `Ω♯⁺≡`{.Agda} 把 `A`{.Agda} 等同于真，`cong code`{.Agda} 再使编码相等。反过来，`invEq (congEquiv e) q`{.Agda} 把编码之间的路径取回为零化命题之间的路径，沿它搬运 `tt*`{.Agda} 就证明了 `A`{.Agda}。
<!--ja-->
`A`{.Agda} の証明 `a`{.Agda} は `Ω♯⁺≡`{.Agda} によって `A`{.Agda} を真と同一視し、`cong code`{.Agda} が符号を等しくする。逆に、`invEq (congEquiv e) q`{.Agda} は符号の間のパスを零化命題の間のパスとして取り戻し、それに沿って `tt*`{.Agda} を輸送すると `A`{.Agda} が証明される。
<!--/-->

```agda
    to : ⟨ A ⟩ → ⟨ Coded ⟩
    to a = cong code (Ω♯⁺≡ {ℓ} (λ _ → a) (λ _ → tt*))
    from : ⟨ Coded ⟩ → ⟨ A ⟩
    from q = subst ⟨_⟩♯ (invEq (congEquiv e) q) tt*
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
The second half has a concrete meaning. Sheafifying the two-element type adds exactly the truth values that are glued along irrefutable propositions, and the result is `Ω♯ ℓ`{.Agda}. The sheafification is presented as a higher inductive type with the gluing constructors of the [cumulative hierarchy]{.term-ref #cumulative-hierarchy}.

**Definition** (`Sh♯`{.Agda}) The sheafification `Sh♯ ℓ X`{.Agda} of a type `X`{.Agda} for the irrefutable propositions at level `ℓ`{.Agda} is generated by the elements `η x`{.Agda}, by gluing a family over an irrefutable `⟨ P ⟩`{.Agda}, with its law `glue-β`{.Agda}, and by separation along an irrefutable `⟨ P ⟩`{.Agda}; it is truncated to a set.
<!--zh-->
第二半有具体的含义。把二元类型层化，恰好添加了沿不可反驳命题粘合而得的那些真值，结果就是 `Ω♯ ℓ`{.Agda}。层化被呈现为一个高阶归纳类型，其粘合构造子与[累积层级]{.term-ref #cumulative-hierarchy}的相同。

**定义** (`Sh♯`{.Agda}) 类型 `X`{.Agda} 相对于等级 `ℓ`{.Agda} 上不可反驳命题的层化 `Sh♯ ℓ X`{.Agda}，由元素 `η x`{.Agda}、对不可反驳的 `⟨ P ⟩`{.Agda} 上的族的粘合 (连同其规律 `glue-β`{.Agda})，以及沿不可反驳的 `⟨ P ⟩`{.Agda} 的分离生成，并截断为集合。
<!--ja-->
第二の半分には具体的な意味がある。二元型を層化すると、反論不能な命題に沿って貼り合わされる真理値がちょうど付け加わり、その結果が `Ω♯ ℓ`{.Agda} である。層化は、[累積階層]{.term-ref #cumulative-hierarchy}と同じ貼り合わせの構成子をもつ高階帰納型として提示する。

**定義** (`Sh♯`{.Agda}) 型 `X`{.Agda} の、レベル `ℓ`{.Agda} の反論不能な命題に関する層化 `Sh♯ ℓ X`{.Agda} は、元 `η x`{.Agda}、反論不能な `⟨ P ⟩`{.Agda} 上の族の貼り合わせ (その法則 `glue-β`{.Agda} とともに)、反論不能な `⟨ P ⟩`{.Agda} に沿った分離によって生成され、集合へ切り詰められる。
<!--/-->

```agda
data Sh♯ {ℓx} (ℓ : Level) (X : Type ℓx) : Type (ℓ-max ℓx (ℓ-suc ℓ)) where
  η      : X → Sh♯ ℓ X
  glue   : (P : hProp ℓ) → isIrrefutable P → (⟨ P ⟩ → Sh♯ ℓ X) → Sh♯ ℓ X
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
  sΩ♯ = isSheafΩ♯[] {ℓ} {ℓ}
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
  toΩ♯ = Sh♯-rec (isSetΩ♯[] ℓ ℓ) sΩ♯ bit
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
    β = Sh♯-rec-glue (isSetΩ♯[] ℓ ℓ) sΩ♯ bit P d (pick T)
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
      cong fromΩ♯ (Sh♯-rec-glue (isSetΩ♯[] ℓ ℓ) sΩ♯ bit P d h p) ∙ ih p ∙ sym (glue-β P d h p)
```

<!--en-->
So Ω♯-resizing says that the sheafified Booleans are small. Two further facts locate it among the principles of the logic.

**Lemma** (`nullΩ♯Resizing`{.Agda}) Ω♯-resizing is a null proposition: its internal form says nothing less than the external one.
<!--zh-->
所以 Ω♯ 降级说的是：层化的布尔类型是小的。另外两个事实确定了它在这个逻辑的诸原理中的位置。

**引理** (`nullΩ♯Resizing`{.Agda}) Ω♯ 降级是零化命题：它的内部形式说的并不比外部形式少。
<!--ja-->
したがって Ω♯ リサイズは、層化したブール型が小さいことを述べている。さらに二つの事実が、論理の諸原理の中でのその位置を定める。

**補題** (`nullΩ♯Resizing`{.Agda}) Ω♯ リサイズは零化命題である。その内部の形は外部の形より少ないことを述べてはいない。
<!--/-->

```agda
nullΩ♯Resizing : ∀ {ℓ} → isNull ℓ (Ω♯Resizing ℓ , isPropIsEssSmall (Ω♯ ℓ))
```

<!--en-->
**Proof** Let an irrefutable `P`{.Agda} and a small copy `h p`{.Agda} for each `p : ⟨ P ⟩`{.Agda} be given. The small type is the type of dependent functions over `⟨ P ⟩`{.Agda} into the copies. A function is sent to the gluing of its values in `Ω♯ ℓ`{.Agda}, and a truth value `Q`{.Agda} to the function of its preimages. One round trip is `glueΩ♯[]-β`{.Agda} under each `p`{.Agda}; the other glues a constant family, which `sepΩ♯[]`{.Agda} identifies with its value.
<!--zh-->
**证明** 给定不可反驳的 `P`{.Agda}，以及对每个 `p : ⟨ P ⟩`{.Agda} 的小副本 `h p`{.Agda}。小类型取为 `⟨ P ⟩`{.Agda} 上取值于这些副本的依值函数类型。函数被送到它的值在 `Ω♯ ℓ`{.Agda} 中的粘合，真值 `Q`{.Agda} 被送到由它的原像构成的函数。一条往返是在每个 `p`{.Agda} 之下的 `glueΩ♯[]-β`{.Agda}；另一条粘合一个常值族，`sepΩ♯[]`{.Agda} 把它等同于它的值。
<!--ja-->
**証明** 反論不能な `P`{.Agda} と、各 `p : ⟨ P ⟩`{.Agda} についての小さな複製 `h p`{.Agda} が与えられたとする。小さな型は、`⟨ P ⟩`{.Agda} 上でそれらの複製に値をとる依存関数の型である。関数はその値の `Ω♯ ℓ`{.Agda} での貼り合わせに、真理値 `Q`{.Agda} はその逆像からなる関数に送られる。一方の往復は各 `p`{.Agda} のもとでの `glueΩ♯[]-β`{.Agda} であり、他方は定値の族を貼り合わせたもので、`sepΩ♯[]`{.Agda} がそれをその値と同一視する。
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
  to f = glueΩ♯[] {ℓ} {ℓ} P d (λ p → equivFun (e p) (f p))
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
One round trip applies `secEq (e p) Q`{.Agda} under each `p`{.Agda}. It then glues a constant family, which `sepΩ♯[]`{.Agda} identifies with `Q`{.Agda} through the gluing law.
<!--zh-->
一条往返在每个 `p`{.Agda} 之下使用 `secEq (e p) Q`{.Agda}，然后粘合一个常值族，`sepΩ♯[]`{.Agda} 借助粘合律把它等同于 `Q`{.Agda}。
<!--ja-->
一方の往復は各 `p`{.Agda} のもとで `secEq (e p) Q`{.Agda} を用い、次に定値の族を貼り合わせる。`sepΩ♯[]`{.Agda} が貼り合わせ則を通してそれを `Q`{.Agda} と同一視する。
<!--/-->

```agda
  sec : (Q : Ω♯ ℓ) → to (from Q) ≡ Q
  sec Q = cong (glueΩ♯[] {ℓ} {ℓ} P d) (funExt λ p → secEq (e p) Q)
        ∙ sepΩ♯[] {ℓ} {ℓ} P d (glueΩ♯[] {ℓ} {ℓ} P d (λ _ → Q)) Q
            (glueΩ♯[]-β {ℓ} {ℓ} P d (λ _ → Q))
```

<!--en-->
The other round trip is `glueΩ♯[]-β`{.Agda} at each `p`{.Agda}, followed by `retEq (e p) (f p)`{.Agda}.
<!--zh-->
另一条往返是在每个 `p`{.Agda} 处的 `glueΩ♯[]-β`{.Agda}，再接 `retEq (e p) (f p)`{.Agda}。
<!--ja-->
他方の往復は、各 `p`{.Agda} での `glueΩ♯[]-β`{.Agda} に `retEq (e p) (f p)`{.Agda} を続けたものである。
<!--/-->

```agda
  ret : (f : X) → from (to f) ≡ f
  ret f = funExt λ p →
    cong (invEq (e p)) (glueΩ♯[]-β {ℓ} {ℓ} P d (λ p' → equivFun (e p') (f p')) p) ∙ retEq (e p) (f p)
```

<!--en-->
**Definition** (`WEM`{.Agda}) Weak excluded middle at level `ℓ`{.Agda} decides, for every proposition at level `ℓ`{.Agda}, whether it is refuted or irrefutable.
<!--zh-->
**定义** (`WEM`{.Agda}) 等级 `ℓ`{.Agda} 上的弱排中律对等级 `ℓ`{.Agda} 上的每个命题判定：它被反驳，或者它是不可反驳的。
<!--ja-->
**定義** (`WEM`{.Agda}) レベル `ℓ`{.Agda} の弱排中律は、レベル `ℓ`{.Agda} のすべての命題について、それが反駁されるか反論不能であるかを判定する。
<!--/-->

```agda
WEM : (ℓ : Level) → Type (ℓ-suc ℓ)
WEM ℓ = (Q : hProp ℓ) → ⟨ ¬ Q ⟩ ⊎ ⟨ ¬ ¬ Q ⟩
```

<!--en-->
**Theorem** (`WEM→Ω♯Resizing`{.Agda}) Weak excluded middle implies Ω♯-resizing. It decides every small truth value, and a decided small truth value is truth or falsity, so `Ω♯ ℓ`{.Agda} is equivalent to `Lift Bool`{.Agda}.
<!--zh-->
**定理** (`WEM→Ω♯Resizing`{.Agda}) 弱排中律蕴涵 Ω♯ 降级。它判定每个小真值，而被判定的小真值不是真就是假，所以 `Ω♯ ℓ`{.Agda} 等价于 `Lift Bool`{.Agda}。
<!--ja-->
**定理** (`WEM→Ω♯Resizing`{.Agda}) 弱排中律は Ω♯ リサイズを含意する。それはすべての小さな真理値を判定し、判定された小さな真理値は真か偽なので、`Ω♯ ℓ`{.Agda} は `Lift Bool`{.Agda} と同値である。
<!--/-->

```agda
WEM→Ω♯Resizing : ∀ {ℓ} → WEM ℓ → Ω♯Resizing ℓ
WEM→Ω♯Resizing {ℓ} wem = Lift {ℓ-zero} {ℓ} Bool , isoToEquiv (iso (λ b → bit (lower b)) enc sec ret)
  where
```

<!--en-->
The map `bit`{.Agda} sends the Booleans to truth and falsity.
<!--zh-->
映射 `bit`{.Agda} 把布尔值送到真与假。
<!--ja-->
写像 `bit`{.Agda} はブール値を真と偽に送る。
<!--/-->

```agda
  bit : Bool → Ω♯ ℓ
  bit true  = ⊤ , null⊤ ℓ
  bit false = ⊥ , null⊥ ℓ
```

<!--en-->
The function `dec`{.Agda} reads a decision of weak excluded middle as a Boolean: refuted gives `false`{.Agda} and irrefutable gives `true`{.Agda}. The encoding `enc`{.Agda} applies it to the decision `wem (Q .fst)`{.Agda}.
<!--zh-->
函数 `dec`{.Agda} 把弱排中律的一个判定读作布尔值：被反驳给出 `false`{.Agda}，不可反驳给出 `true`{.Agda}。编码 `enc`{.Agda} 把它作用于判定 `wem (Q .fst)`{.Agda}。
<!--ja-->
関数 `dec`{.Agda} は弱排中律の判定をブール値として読む。反駁されていれば `false`{.Agda}、反論不能であれば `true`{.Agda} を与える。符号化 `enc`{.Agda} はそれを判定 `wem (Q .fst)`{.Agda} に適用する。
<!--/-->

```agda
  dec : (Q : hProp ℓ) → ⟨ ¬ Q ⟩ ⊎ ⟨ ¬ ¬ Q ⟩ → Bool
  dec Q (inl _) = false
  dec Q (inr _) = true
  enc : Ω♯ ℓ → Lift Bool
  enc Q = lift (dec (Q .fst) (wem (Q .fst)))
```

<!--en-->
For the first round trip, `lemma`{.Agda} inspects the decision of `T`{.Agda}.
<!--zh-->
对第一条往返，`lemma`{.Agda} 检视 `T`{.Agda} 的判定。
<!--ja-->
第一の往復では、`lemma`{.Agda} が `T`{.Agda} の判定を調べる。
<!--/-->

```agda
  sec : (T : Ω♯ ℓ) → bit (dec (T .fst) (wem (T .fst))) ≡ T
  sec T = lemma (wem (T .fst))
    where
```

<!--en-->
If `T`{.Agda} is refuted by `nq`{.Agda}, both `bit false`{.Agda} and `T`{.Agda} are false. If `¬ ¬ T`{.Agda} holds, the nullness of `T`{.Agda} applied to `T`{.Agda} itself gives `T`{.Agda}, so both it and `bit true`{.Agda} hold.
<!--zh-->
若 `T`{.Agda} 被 `nq`{.Agda} 反驳，则 `bit false`{.Agda} 与 `T`{.Agda} 都是假的。若 `¬ ¬ T`{.Agda} 成立，则把 `T`{.Agda} 的零化性作用于 `T`{.Agda} 本身便得到 `T`{.Agda}，于是它与 `bit true`{.Agda} 都成立。
<!--ja-->
`T`{.Agda} が `nq`{.Agda} によって反駁されるなら、`bit false`{.Agda} と `T`{.Agda} はどちらも偽である。`¬ ¬ T`{.Agda} が成り立つなら、`T`{.Agda} の零化性を `T`{.Agda} 自身に適用して `T`{.Agda} が得られ、それと `bit true`{.Agda} はどちらも成り立つ。
<!--/-->

```agda
    lemma : (s : ⟨ ¬ T .fst ⟩ ⊎ ⟨ ¬ ¬ T .fst ⟩) → bit (dec (T .fst) s) ≡ T
    lemma (inl nq)  = Ω♯≡ ⊥*-rec (λ q → ⊥₀-rec (nq q))
    lemma (inr nnq) = Ω♯≡ (λ _ → T .snd (T .fst) nnq (λ q → q)) (λ _ → tt*)
```

<!--en-->
For the second round trip, `ret`{.Agda} treats `lift true`{.Agda} and `lift false`{.Agda} separately. At `lift true`{.Agda}, a `lemma`{.Agda} inspects the decision of `⊤`{.Agda}.
<!--zh-->
对第二条往返，`ret`{.Agda} 分别处理 `lift true`{.Agda} 与 `lift false`{.Agda}。在 `lift true`{.Agda} 处，一条 `lemma`{.Agda} 检视 `⊤`{.Agda} 的判定。
<!--ja-->
第二の往復では、`ret`{.Agda} は `lift true`{.Agda} と `lift false`{.Agda} を別々に扱う。`lift true`{.Agda} では、`lemma`{.Agda} が `⊤`{.Agda} の判定を調べる。
<!--/-->

```agda
  ret : (b : Lift Bool) → enc (bit (lower b)) ≡ b
  ret (lift true) = cong lift (lemma (wem ⊤))
    where
```

<!--en-->
A refutation of truth is absurd by `n tt*`{.Agda}, and the irrefutable case returns `true`{.Agda} by `refl`{.Agda}.
<!--zh-->
真的反驳由 `n tt*`{.Agda} 是荒谬的，不可反驳的情形由 `refl`{.Agda} 返回 `true`{.Agda}。
<!--ja-->
真の反駁は `n tt*`{.Agda} によって矛盾し、反論不能な場合は `refl`{.Agda} によって `true`{.Agda} を返す。
<!--/-->

```agda
    lemma : (s : ⟨ ¬ (⊤ {ℓ}) ⟩ ⊎ ⟨ ¬ ¬ (⊤ {ℓ}) ⟩) → dec ⊤ s ≡ true
    lemma (inl n) = ⊥₀-rec (n tt*)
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
  ret (lift false) = cong lift (lemma (wem ⊥))
    where
    lemma : (s : ⟨ ¬ (⊥ {ℓ}) ⟩ ⊎ ⟨ ¬ ¬ (⊥ {ℓ}) ⟩) → dec ⊥ s ≡ false
    lemma (inl _)  = refl
    lemma (inr nn) = ⊥₀-rec (nn ⊥*-rec)
```

<!--en-->
In the language of topos theory, the null propositions are the propositions that are sheaves for the double-negation topology, and their logic is that of the subtopos of double-negation sheaves. That subtopos is Boolean, and in a Boolean topos the subobject classifier is the coproduct 1 + 1. Here that classifier appears twice: as the sheafification `Sh♯ ℓ Bool`{.Agda} of the two-element type, which is `Ω♯ ℓ`{.Agda} by `Bool♯≃Ω♯`{.Agda}, and as `Ω♯⁺ ℓ`{.Agda}, which agrees with it under null resizing. Ω♯⁺-resizing says that this Boolean classifier is small. At a single level the logic is Boolean with no assumption, as the section after Theorem 0 shows; what is assumed is the size of the classifier, and that size already contains the passage across levels.
<!--zh-->
用拓扑斯理论的语言说，零化命题是对双重否定拓扑为[层]{.term-ref #sheaf}的命题，它们的逻辑就是双重否定[层]{.term-ref #sheaf}这个子拓扑斯的逻辑。这个子拓扑斯是布尔的，而在布尔拓扑斯中，子对象分类子是余积 1 + 1。这里这个分类子出现了两次：一次是二元类型的层化 `Sh♯ ℓ Bool`{.Agda}，由 `Bool♯≃Ω♯`{.Agda} 知它就是 `Ω♯ ℓ`{.Agda}；另一次是 `Ω♯⁺ ℓ`{.Agda}，在零化命题降级之下它与前者一致。Ω♯⁺ 降级说的是：这个布尔分类子是小的。在同一个等级上，逻辑无需任何假设就是布尔的，定理 0 之后的一节将说明这一点；被假设的是分类子的大小，而这个大小已经包含了跨越等级的那一步。
<!--ja-->
トポス理論の言葉でいえば、零化命題とは二重否定位相に関して層である命題であり、その論理は二重否定層の部分トポスの論理である。この部分トポスはブール的であり、ブール・トポスでは部分対象分類子は余積 1 + 1 である。ここではこの分類子が二度現れる。一度目は二元型の層化 `Sh♯ ℓ Bool`{.Agda} であり、`Bool♯≃Ω♯`{.Agda} によってこれは `Ω♯ ℓ`{.Agda} である。二度目は `Ω♯⁺ ℓ`{.Agda} であり、零化命題リサイズのもとでこれは前者と一致する。Ω♯⁺ リサイズは、このブール的な分類子が小さいことを述べる。同じレベルでは、論理は仮定なしにブール的であり、それは定理 0 の後の節で示す。仮定されるのは分類子の大きさであり、その大きさはすでにレベルを越える一歩を含んでいる。
<!--/-->

<!--en-->
## Theorem 0

At the levels used for set theory, the truth values are `Ω♯⁺ ℓ`{.Agda}: propositions at level `ℓ-suc ℓ`{.Agda} that are null for irrefutable propositions at level `ℓ`{.Agda}. The module below takes only null resizing `nr`{.Agda}, the half of [Ω♯⁺-resizing]{.term-ref #sheaf-omega-resizing} that the theorem needs, opens `Classical`{.Agda} at it, and opens the connectives of `Ω♯⁺ ℓ`{.Agda}. Nothing less would do: one level up, the statement of the theorem is equivalent to null resizing, as the next section shows.
<!--zh-->
## 定理 0

在集合论所用的等级上，真值是 `Ω♯⁺ ℓ`{.Agda}：等级 `ℓ-suc ℓ`{.Agda} 上、相对于等级 `ℓ`{.Agda} 的不可反驳命题为零化的命题。下面的模块只接受零化命题降级 `nr`{.Agda}，即定理所需的那一半 [Ω♯⁺ 降级]{.term-ref #sheaf-omega-resizing}；它在 `nr`{.Agda} 处打开 `Classical`{.Agda}，并打开 `Ω♯⁺ ℓ`{.Agda} 的联结词。不能再少了：高一个等级时，这条定理的陈述与零化命题降级等价，下一节将说明这一点。
<!--ja-->
## 定理 0

集合論で使うレベルでは、真理値は `Ω♯⁺ ℓ`{.Agda} である。すなわち、レベル `ℓ-suc ℓ`{.Agda} の命題のうち、レベル `ℓ`{.Agda} の反論不能な命題に関して零化命題であるものである。次のモジュールは、定理が必要とする [Ω♯⁺ リサイズ]{.term-ref #sheaf-omega-resizing}の半分である零化命題リサイズ `nr`{.Agda} だけを受け取り、そこで `Classical`{.Agda} を開き、`Ω♯⁺ ℓ`{.Agda} の結合子を開く。これより少なくはできない。一つ上のレベルでは、この定理の主張は零化命題リサイズと同値であり、次の節でそれを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ : Level} (nr : NullResizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Classical nr
  open Connectives {ℓ}
```

<!--en-->
**Theorem** (`internal-excluded-middle`{.Agda}) Every truth value `Q : Ω♯⁺ ℓ`{.Agda} satisfies [internal excluded middle]{.term-intro #internal-excluded-middle}: `Q ∨̃ ¬̃ Q`{.Agda} holds. The decision given by `excluded-middle`{.Agda} has a refutation of the underlying proposition in its right branch; `map♯`{.Agda} rewrites that branch into the refutation required by `¬̃ Q`{.Agda}, whose target is the lifted falsity.
<!--zh-->
**定理** (`internal-excluded-middle`{.Agda}) 每个真值 `Q : Ω♯⁺ ℓ`{.Agda} 都满足[内部排中律]{.term-intro #internal-excluded-middle}：`Q ∨̃ ¬̃ Q`{.Agda} 成立。`excluded-middle`{.Agda} 给出的判定在右分支中带着[底层]{.gloss}命题的反驳；`map♯`{.Agda} 把这个分支改写成 `¬̃ Q`{.Agda} 所要求的反驳，后者的目标是抬升后的假。
<!--ja-->
**定理** (`internal-excluded-middle`{.Agda}) すべての真理値 `Q : Ω♯⁺ ℓ`{.Agda} は[内部排中律]{.term-intro #internal-excluded-middle}を満たす。すなわち `Q ∨̃ ¬̃ Q`{.Agda} が成り立つ。`excluded-middle`{.Agda} の与える判定は、右の分岐に基礎となる命題の反駁をもつ。`map♯`{.Agda} はその分岐を、終域が持ち上げた偽である `¬̃ Q`{.Agda} の要求する反駁に書き換える。
<!--/-->

```agda
  internal-excluded-middle : (Q : Ω♯⁺ ℓ) → ⟨ Q ∨̃ ¬̃ Q ⟩♯
  internal-excluded-middle Q =
    map♯ (⊎-rec inl (λ nq → inr λ q → ⊥₀-rec (nq q))) (excluded-middle (Q .fst))
```

<!--en-->
**Theorem** (`internal-double-negation`{.Agda}) Every truth value `A : Ω♯⁺ ℓ`{.Agda} satisfies double-negation elimination internally: `¬̃ ¬̃ A ⇒̃ A`{.Agda} holds. Translate the internal double negation, whose falsity is lifted, into the host double negation, and apply `null→stable`{.Agda}.
<!--zh-->
**定理** (`internal-double-negation`{.Agda}) 每个真值 `A : Ω♯⁺ ℓ`{.Agda} 都在内部满足双重否定消去：`¬̃ ¬̃ A ⇒̃ A`{.Agda} 成立。把内部的双重否定 (其中的假经过抬升) 翻译成宿主的双重否定，再使用 `null→stable`{.Agda}。
<!--ja-->
**定理** (`internal-double-negation`{.Agda}) すべての真理値 `A : Ω♯⁺ ℓ`{.Agda} は内部で二重否定除去を満たす。すなわち `¬̃ ¬̃ A ⇒̃ A`{.Agda} が成り立つ。内部の二重否定 (偽は持ち上げられている) をホストの二重否定に翻訳し、`null→stable`{.Agda} を適用すればよい。
<!--/-->

```agda
  internal-double-negation : (A : Ω♯⁺ ℓ) → ⟨ ¬̃ ¬̃ A ⇒̃ A ⟩♯
  internal-double-negation A nna =
    null→stable (A .fst) (A .snd) λ na → ⊥*-rec (nna λ a → lift (na a))
```

</div>
</details>

<!--en-->
The three principles that the chapter separates supply different things.

| Principle | Statement | Supplies |
| --- | --- | --- |
| excluded middle, not assumed | `⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda} for every `P`{.Agda} | a decision that can be inspected |
| internal excluded middle | `Q ∨̃ ¬̃ Q`{.Agda} for every `Q : Ω♯⁺ ℓ`{.Agda} | proof by cases of any null goal |
| stability | `¬̃ ¬̃ Q ⇒̃ Q`{.Agda} for every `Q : Ω♯⁺ ℓ`{.Agda} | proof by contradiction inside `Ω♯⁺ ℓ`{.Agda} |
: Internal excluded middle proves null goals by cases but never hands out a decision

Internal excluded middle does not yield the external decision `⟨ Q .fst ⟩ ⊎ ⟨ ¬ Q .fst ⟩`{.Agda}. That decision is a proposition, and it is irrefutable, but it is not null in general; if it were, `byCases`{.Agda} would prove it and decide `Q`{.Agda} from outside.
<!--zh-->
本章区分的三条原理提供的东西各不相同。

| 原理 | 陈述 | 提供 |
| --- | --- | --- |
| 排中律，不假设 | 对每个 `P`{.Agda}，`⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda} | 可以检视的判定 |
| 内部排中律 | 对每个 `Q : Ω♯⁺ ℓ`{.Agda}，`Q ∨̃ ¬̃ Q`{.Agda} | 对任何零化目标分情形证明 |
| 稳定性 | 对每个 `Q : Ω♯⁺ ℓ`{.Agda}，`¬̃ ¬̃ Q ⇒̃ Q`{.Agda} | 在 `Ω♯⁺ ℓ`{.Agda} 内部的反证法 |
: 内部排中律可以分情形证明零化目标，但从不交出判定

内部排中律并不给出外部判定 `⟨ Q .fst ⟩ ⊎ ⟨ ¬ Q .fst ⟩`{.Agda}。这个判定是命题，也是不可反驳的，但一般不是零化命题；若它是零化命题，`byCases`{.Agda} 就会证明它，从而从外部判定 `Q`{.Agda}。
<!--ja-->
本章が区別する三つの原理は、それぞれ異なるものを与える。

| 原理 | 主張 | 与えるもの |
| --- | --- | --- |
| 排中律、仮定しない | 各 `P`{.Agda} について `⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda} | 検査できる判定 |
| 内部排中律 | 各 `Q : Ω♯⁺ ℓ`{.Agda} について `Q ∨̃ ¬̃ Q`{.Agda} | 零化命題であるゴールの場合分けによる証明 |
| 安定性 | 各 `Q : Ω♯⁺ ℓ`{.Agda} について `¬̃ ¬̃ Q ⇒̃ Q`{.Agda} | `Ω♯⁺ ℓ`{.Agda} の内部での背理法 |
: 内部排中律は零化命題のゴールを場合分けで証明するが、判定を手渡すことはない

内部排中律は外部の判定 `⟨ Q .fst ⟩ ⊎ ⟨ ¬ Q .fst ⟩`{.Agda} を与えない。この判定は命題であり反論不能でもあるが、一般には零化命題ではない。もし零化命題なら、`byCases`{.Agda} がそれを証明し、外部から `Q`{.Agda} を判定してしまう。
<!--/-->

<!--en-->
## Resizing cannot be found inside

Theorem 0 found excluded middle inside the logic of null propositions, but only after assuming Ω♯⁺-resizing. Excluded middle was not assumed; perhaps resizing need not be assumed either, and an internal form of it holds outright. This section shows that it does not. At a single level all of the preceding chapter's logic is free. One level up, internal excluded middle, the stability of null propositions, internal resizing and null resizing are one and the same statement.

At a single level, an irrefutable proposition and the proposition it tests live together, and nothing has to be resized.

**Lemma** (`null→stable₀`{.Agda}) A proposition at level `ℓ`{.Agda} that is null for the irrefutable propositions at its own level is stable: under `¬ ¬ A`{.Agda}, the proposition `A`{.Agda} is itself an irrefutable hypothesis from which `A`{.Agda} follows.
<!--zh-->
## 降级无法在内部找到

定理 0 在零化命题的逻辑内部找到了排中律，但这是在假设 Ω♯⁺ 降级之后。排中律并非被假设的；也许降级同样不必假设，它的某个内部形式会直接成立。本节说明并非如此。在同一个等级上，上一章的全部逻辑都是免费的。高一个等级时，内部排中律、零化命题的稳定性、内部降级与零化命题降级是同一个陈述。

在同一个等级上，不可反驳命题与它所检验的命题位于一处，没有什么需要降级。

**引理** (`null→stable₀`{.Agda}) 等级 `ℓ`{.Agda} 上相对于自身等级的不可反驳命题为零化的命题是稳定的：在 `¬ ¬ A`{.Agda} 之下，命题 `A`{.Agda} 本身就是一个不可反驳的假设，`A`{.Agda} 由它得出。
<!--ja-->
## リサイズは内部では見いだせない

定理 0 は零化命題の論理の内部に排中律を見いだしたが、それは Ω♯⁺ リサイズを仮定した後のことであった。排中律は仮定されたのではない。それならリサイズも仮定しなくてよく、その内部の形がそのまま成り立つのかもしれない。本節はそうではないことを示す。同じレベルでは、前章の論理はすべて無償である。一つ上のレベルでは、内部排中律、零化命題の安定性、内部リサイズ、零化命題リサイズはまったく同じ主張になる。

同じレベルでは、反論不能な命題とそれが検査する命題は同じ場所にあり、リサイズすべきものは何もない。

**補題** (`null→stable₀`{.Agda}) レベル `ℓ`{.Agda} の命題で、自分のレベルの反論不能な命題に関して零化命題であるものは安定である。`¬ ¬ A`{.Agda} のもとでは、命題 `A`{.Agda} そのものが反論不能な仮定であり、そこから `A`{.Agda} が従う。
<!--/-->

```agda
null→stable₀ : ∀ {ℓ} (A : hProp ℓ) → isNull ℓ A → ⟨ ¬ ¬ A ⟩ → ⟨ A ⟩
null→stable₀ A nA nna = nA A nna (λ a → a)
```

<!--en-->
**Construction** (`¬¬→∥∥♯₀`{.Agda} `∥∥♯≃¬¬`{.Agda}) For a type `X`{.Agda} at level `ℓ`{.Agda}, the sheaf existential at level `ℓ`{.Agda} is the double negation of `∥ X ∥ₚ`{.Agda}.

- `¬¬→∥∥♯₀`{.Agda} glues along the irrefutable `∥ X ∥ₚ`{.Agda} itself.
- `∥∥♯≃¬¬`{.Agda} pairs it with `∥∥♯→¬¬`{.Agda}; both sides are propositions.
<!--zh-->
**构造** (`¬¬→∥∥♯₀`{.Agda} `∥∥♯≃¬¬`{.Agda}) 对等级 `ℓ`{.Agda} 上的类型 `X`{.Agda}，等级 `ℓ`{.Agda} 上的层化存在量化就是 `∥ X ∥ₚ`{.Agda} 的双重否定。

- `¬¬→∥∥♯₀`{.Agda} 沿不可反驳的 `∥ X ∥ₚ`{.Agda} 本身粘合。
- `∥∥♯≃¬¬`{.Agda} 把它与 `∥∥♯→¬¬`{.Agda} 配成一对；两边都是命题。
<!--ja-->
**構成** (`¬¬→∥∥♯₀`{.Agda} `∥∥♯≃¬¬`{.Agda}) レベル `ℓ`{.Agda} の型 `X`{.Agda} については、レベル `ℓ`{.Agda} の層化存在量化は `∥ X ∥ₚ`{.Agda} の二重否定である。

- `¬¬→∥∥♯₀`{.Agda} は反論不能な `∥ X ∥ₚ`{.Agda} そのものに沿って貼り合わせる。
- `∥∥♯≃¬¬`{.Agda} はそれを `∥∥♯→¬¬`{.Agda} と対にする。両辺はともに命題である。
<!--/-->

```agda
¬¬→∥∥♯₀ : ∀ {ℓ} {X : Type ℓ} → isIrrefutable ∥ X ∥ₚ → ∥ X ∥♯[ ℓ ]
¬¬→∥∥♯₀ {X = X} nnx = irrefutable♯ ∥ X ∥ₚ nnx (rec₁ squash♯ ∣_∣♯)

∥∥♯≃¬¬ : ∀ {ℓ} (X : Type ℓ) → ∥ X ∥♯[ ℓ ] ≃ isIrrefutable ∥ X ∥ₚ
∥∥♯≃¬¬ X = propBiimpl→Equiv squash♯ (isPropΠ λ _ → isProp⊥) ∥∥♯→¬¬ ¬¬→∥∥♯₀
```

<!--en-->
**Construction** (`excluded-middle₀`{.Agda} `byCases₀`{.Agda}) Every proposition at level `ℓ`{.Agda} is decided in the sheaf existential at level `ℓ`{.Agda}, with no assumption, and a null goal can be proved by cases on it.

- `excluded-middle₀`{.Agda} glues along the irrefutable decision `decProp`{.Agda}.
- `byCases₀`{.Agda} applies the nullness of the goal to the same irrefutable decision.
<!--zh-->
**构造** (`excluded-middle₀`{.Agda} `byCases₀`{.Agda}) 等级 `ℓ`{.Agda} 上的每个命题都在等级 `ℓ`{.Agda} 的层化存在量化中被判定，无需任何假设，零化的目标可以对它分情形来证明。

- `excluded-middle₀`{.Agda} 沿不可反驳的判定 `decProp`{.Agda} 粘合。
- `byCases₀`{.Agda} 把目标的零化性作用于同一个不可反驳的判定。
<!--ja-->
**構成** (`excluded-middle₀`{.Agda} `byCases₀`{.Agda}) レベル `ℓ`{.Agda} のすべての命題は、仮定なしに、レベル `ℓ`{.Agda} の層化存在量化の中で判定され、零化命題であるゴールはそれについての場合分けで証明できる。

- `excluded-middle₀`{.Agda} は反論不能な判定 `decProp`{.Agda} に沿って貼り合わせる。
- `byCases₀`{.Agda} はゴールの零化性を同じ反論不能な判定に適用する。
<!--/-->

```agda
excluded-middle₀ : ∀ {ℓ} (Q : hProp ℓ) → ∥ ⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩ ∥♯[ ℓ ]
excluded-middle₀ Q = irrefutable♯ (decProp Q) (irrefutableDec Q) ∣_∣♯

byCases₀ : ∀ {ℓ ℓ'} (Q : hProp ℓ) (Z : hProp ℓ') → isNull ℓ Z
         → (⟨ Q ⟩ → ⟨ Z ⟩) → (⟨ ¬ Q ⟩ → ⟨ Z ⟩) → ⟨ Z ⟩
byCases₀ Q Z nZ f g = nZ (decProp Q) (irrefutableDec Q) (⊎-rec f g)
```

<!--en-->
The level of a proposition is a matter of its type, not of its content. A proposition at a higher level that already has a small copy, `hasSize ℓ`{.Agda}, can be decided through that copy, so the same two principles hold for it with no assumption. These are the forms in which later chapters reason classically about membership and other bounded statements of set theory: such statements quantify only over the members of a given set, and therefore have small copies, although their types live one level up.

**Construction** (`byCasesˢ`{.Agda} `null→stableˢ`{.Agda}) For a proposition `Q`{.Agda} at any level with a small copy at level `ℓ`{.Agda}:

- `byCasesˢ`{.Agda} proves a null goal by cases on `Q`{.Agda}, applying `byCases₀`{.Agda} to the copy and transporting each branch along the equivalence;
- `null→stableˢ`{.Agda} removes a double negation from `Q`{.Agda} when `Q`{.Agda} is null: the copy is irrefutable under `¬ ¬ Q`{.Agda}, and the nullness of `Q`{.Agda} glues along it.
<!--zh-->
命题的等级取决于它的类型，而不是它的内容。一个更高等级的命题若已经有小副本 (`hasSize ℓ`{.Agda})，就可以借这个副本来判定，于是同样的两条原理对它也无需任何假设。后面各章正是以这种形式，对成员关系以及集合论中其他有界陈述做经典推理：这类陈述只量化某个给定集合的成员，因此有小副本，尽管它们的类型位于高一个等级。

**构造** (`byCasesˢ`{.Agda} `null→stableˢ`{.Agda}) 对任意等级上、在等级 `ℓ`{.Agda} 有小副本的命题 `Q`{.Agda}：

- `byCasesˢ`{.Agda} 对 `Q`{.Agda} 分情形证明零化的目标：把 `byCases₀`{.Agda} 用于副本，再沿等价搬运每个分支；
- `null→stableˢ`{.Agda} 在 `Q`{.Agda} 是零化命题时去掉 `Q`{.Agda} 上的双重否定：在 `¬ ¬ Q`{.Agda} 之下副本是不可反驳的，`Q`{.Agda} 的零化性沿它粘合。
<!--ja-->
命題のレベルは、その内容ではなく型によって決まる。より高いレベルの命題でも、すでに小さな複製 (`hasSize ℓ`{.Agda}) をもつならば、その複製を通して判定できる。したがって同じ二つの原理が、仮定なしにそれについても成り立つ。後の章は、所属関係や集合論のほかの有界な主張について、まさにこの形で古典的に推論する。そのような主張は与えられた集合の要素だけを量化するので、型は一つ上のレベルにあっても小さな複製をもつ。

**構成** (`byCasesˢ`{.Agda} `null→stableˢ`{.Agda}) 任意のレベルの命題 `Q`{.Agda} で、レベル `ℓ`{.Agda} に小さな複製をもつものについて：

- `byCasesˢ`{.Agda} は零化命題であるゴールを `Q`{.Agda} についての場合分けで証明する。複製に `byCases₀`{.Agda} を適用し、各分岐を同値に沿って運ぶ。
- `null→stableˢ`{.Agda} は、`Q`{.Agda} が零化命題であるとき、`Q`{.Agda} から二重否定を外す。`¬ ¬ Q`{.Agda} のもとで複製は反論不能であり、`Q`{.Agda} の零化性がそれに沿って貼り合わせる。
<!--/-->

```agda
byCasesˢ : ∀ {ℓ ℓq ℓ'} (Q : hProp ℓq) → hasSize ℓ Q → (Z : hProp ℓ') → isNull ℓ Z
         → (⟨ Q ⟩ → ⟨ Z ⟩) → (⟨ ¬ Q ⟩ → ⟨ Z ⟩) → ⟨ Z ⟩
byCasesˢ Q (R , e) Z nZ f g =
  byCases₀ R Z nZ (λ r → f (invEq e r)) (λ nr → g (λ q → nr (equivFun e q)))

null→stableˢ : ∀ {ℓ ℓq} (Q : hProp ℓq) → hasSize ℓ Q → isNull ℓ Q → ⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩
null→stableˢ Q (R , e) nQ nn = nQ R (λ nr → nn (λ q → nr (equivFun e q))) (invEq e)
```

<!--en-->
Set theory cannot stay at a single level. Its sets live at level `ℓ-suc ℓ`{.Agda}, so quantifying over all sets produces a proposition at level `ℓ-suc ℓ`{.Agda}, not an element of `Ω♯ ℓ`{.Agda}. The irrefutable hypotheses cannot follow the truth values up. The gluing constructor of a sheafification at level `ℓ-suc ℓ`{.Agda}, as in `Sh♯`{.Agda}, quantifies over `hProp ℓ`{.Agda}; a constructor quantifying over `hProp (ℓ-suc ℓ)`{.Agda} would itself live at level `ℓ-suc (ℓ-suc ℓ)`{.Agda} and could not build an element of a type at level `ℓ-suc ℓ`{.Agda}. Raising everything by one level reproduces the same gap one level higher. The truth values therefore sit one level above the irrefutable hypotheses, and the following statements measure what crossing that gap requires.

**Construction** (`IRₚ`{.Agda} `IEM`{.Agda} `NS`{.Agda} `IR`{.Agda} `IEM♯`{.Agda}) Five statements at level `ℓ`{.Agda}:

- `IRₚ`{.Agda} is internal resizing, the null proposition that every truth value of `Ω♯⁺ ℓ`{.Agda} is, in the sheaf existential, logically equivalent to some small truth value;
- `IEM`{.Agda} is internal excluded middle for the propositions at level `ℓ-suc ℓ`{.Agda};
- `NS`{.Agda} is the stability of the null propositions at level `ℓ-suc ℓ`{.Agda};
- `IR`{.Agda} is the underlying type of `IRₚ`{.Agda};
- `IEM♯`{.Agda} is the form of internal excluded middle proved in Theorem 0.
<!--zh-->
集合论无法停留在单一等级上。它的集合位于等级 `ℓ-suc ℓ`{.Agda}，所以对所有集合的量化产生等级 `ℓ-suc ℓ`{.Agda} 上的命题，而不是 `Ω♯ ℓ`{.Agda} 的元素。不可反驳的假设无法随真值一起升级。等级 `ℓ-suc ℓ`{.Agda} 上的层化，例如 `Sh♯`{.Agda}，其粘合构造子量化 `hProp ℓ`{.Agda}；一个量化 `hProp (ℓ-suc ℓ)`{.Agda} 的构造子本身会位于等级 `ℓ-suc (ℓ-suc ℓ)`{.Agda}，无法构造等级 `ℓ-suc ℓ`{.Agda} 上类型的元素。把一切都升高一级，只会在高一级处重现同样的缺口。因此真值比不可反驳的假设高一个等级，而下面的陈述度量跨越这个缺口需要什么。

**构造** (`IRₚ`{.Agda} `IEM`{.Agda} `NS`{.Agda} `IR`{.Agda} `IEM♯`{.Agda}) 等级 `ℓ`{.Agda} 上的五个陈述：

- `IRₚ`{.Agda} 是内部降级，即零化命题「`Ω♯⁺ ℓ`{.Agda} 的每个真值在层化存在量化中逻辑等价于某个小真值」；
- `IEM`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上命题的内部排中律；
- `NS`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上零化命题的稳定性；
- `IR`{.Agda} 是 `IRₚ`{.Agda} 的底层类型；
- `IEM♯`{.Agda} 是定理 0 所证明的内部排中律形式。
<!--ja-->
集合論は一つのレベルにとどまれない。その集合はレベル `ℓ-suc ℓ`{.Agda} にあるので、すべての集合にわたる量化はレベル `ℓ-suc ℓ`{.Agda} の命題を生み、`Ω♯ ℓ`{.Agda} の元にはならない。反論不能な仮定は真理値と一緒に上がることができない。`Sh♯`{.Agda} のようなレベル `ℓ-suc ℓ`{.Agda} の層化の貼り合わせ構成子は `hProp ℓ`{.Agda} を量化する。`hProp (ℓ-suc ℓ)`{.Agda} を量化する構成子はそれ自体がレベル `ℓ-suc (ℓ-suc ℓ)`{.Agda} にあり、レベル `ℓ-suc ℓ`{.Agda} の型の元を作れない。すべてを一つ上げても、同じ隔たりが一つ上で再現されるだけである。したがって真理値は反論不能な仮定より一つ上のレベルにあり、次の主張は、その隔たりを越えるのに何が要るかを測る。

**構成** (`IRₚ`{.Agda} `IEM`{.Agda} `NS`{.Agda} `IR`{.Agda} `IEM♯`{.Agda}) レベル `ℓ`{.Agda} の五つの主張。

- `IRₚ`{.Agda} は内部リサイズ、すなわち `Ω♯⁺ ℓ`{.Agda} のすべての真理値が、層化存在量化の中で、ある小さな真理値と論理的に同値であるという零化命題である。
- `IEM`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の命題についての内部排中律である。
- `NS`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の零化命題の安定性である。
- `IR`{.Agda} は `IRₚ`{.Agda} の基礎となる型である。
- `IEM♯`{.Agda} は、定理 0 で証明した形の内部排中律である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (ℓ : Level) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Connectives {ℓ} using ( _∨̃_; ¬̃_ )

  IRₚ : hProp (ℓ-suc (ℓ-suc ℓ))
  IRₚ = ∀[ P ∶ Ω♯⁺ ℓ ] ∥ Σ[ Q ∶ Ω♯ ℓ ] ⟨ (P .fst ⇒ Q .fst) ∧ (Q .fst ⇒ P .fst) ⟩ ∥♯ₚ[ ℓ ]
```

<!--en-->
The other four statements are types at level `ℓ-suc (ℓ-suc ℓ)`{.Agda}: internal excluded middle for the propositions at level `ℓ-suc ℓ`{.Agda}, stability of the null propositions at that level, the underlying type of `IRₚ`{.Agda}, and internal excluded middle for the truth values.
<!--zh-->
其余四个陈述是等级 `ℓ-suc (ℓ-suc ℓ)`{.Agda} 上的类型：等级 `ℓ-suc ℓ`{.Agda} 上命题的内部排中律、该等级上零化命题的稳定性、`IRₚ`{.Agda} 的底层类型，以及真值的内部排中律。
<!--ja-->
残る四つの主張はレベル `ℓ-suc (ℓ-suc ℓ)`{.Agda} の型である。レベル `ℓ-suc ℓ`{.Agda} の命題についての内部排中律、そのレベルの零化命題の安定性、`IRₚ`{.Agda} の基礎となる型、真理値についての内部排中律である。
<!--/-->

```agda
  IEM NS IR IEM♯ : Type (ℓ-suc (ℓ-suc ℓ))
  IEM = (P : hProp (ℓ-suc ℓ)) → ∥ ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩ ∥♯[ ℓ ]
  NS = (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → ⟨ ¬ ¬ A ⟩ → ⟨ A ⟩
  IR = ⟨ IRₚ ⟩
  IEM♯ = (Q : Ω♯⁺ ℓ) → ⟨ Q ∨̃ ¬̃ Q ⟩♯
```

</div>
</details>

<!--en-->
**Lemma** (`nullIR`{.Agda}) Internal resizing is a null proposition, as a universal quantification of sheaf existentials. Its internal statement is therefore its own sheaf existential.
<!--zh-->
**引理** (`nullIR`{.Agda}) 内部降级作为层化存在量化的全称量化，是零化命题。因此它的内部陈述就是它自己的层化存在量化。
<!--ja-->
**補題** (`nullIR`{.Agda}) 内部リサイズは、層化存在量化の全称量化として零化命題である。したがってその内部の主張は、それ自身の層化存在量化である。
<!--/-->

```agda
nullIR : ∀ {ℓ} → isNull ℓ (IRₚ ℓ)
nullIR {ℓ} = nullΠ ℓ (λ P → ∥ Σ[ Q ∶ Ω♯ ℓ ] ⟨ (P .fst ⇒ Q .fst) ∧ (Q .fst ⇒ P .fst) ⟩ ∥♯ₚ[ ℓ ])
  λ P → null∥∥♯ _
```

<!--en-->
**Construction** (`IEM→IR`{.Agda} `IR→NullResizing`{.Agda} `NullResizing→NS`{.Agda} `NS→IEM`{.Agda}) At every level `ℓ`{.Agda}, internal excluded middle, internal resizing, null resizing and the stability of null propositions imply one another in a cycle.

- `IEM→IR`{.Agda} decides `P`{.Agda} internally and takes truth or falsity as its small equivalent.
- `IR→NullResizing`{.Agda} uses that the small equivalent of a null `A`{.Agda} is unique, lies in the sheaf `Ω♯ ℓ`{.Agda}, and satisfies a null condition, so `extract`{.Agda} obtains it from the sheaf existential.
- `NullResizing→NS`{.Agda} is `null→stable`{.Agda}.
- `NS→IEM`{.Agda} observes that the internal decision of `P`{.Agda} is null and irrefutable, by the argument of `irrefutableDec`{.Agda}, hence true.
<!--zh-->
**构造** (`IEM→IR`{.Agda} `IR→NullResizing`{.Agda} `NullResizing→NS`{.Agda} `NS→IEM`{.Agda}) 在每个等级 `ℓ`{.Agda} 上，内部排中律、内部降级、零化命题降级与零化命题的稳定性沿一个循环互相蕴涵。

- `IEM→IR`{.Agda} 在内部判定 `P`{.Agda}，取真或假作为它的小等价物。
- `IR→NullResizing`{.Agda} 利用零化命题 `A`{.Agda} 的小等价物是唯一的，位于[层]{.term-ref #sheaf} `Ω♯ ℓ`{.Agda} 中，并满足一个零化条件，所以 `extract`{.Agda} 从层化存在量化中取出它。
- `NullResizing→NS`{.Agda} 就是 `null→stable`{.Agda}。
- `NS→IEM`{.Agda} 指出 `P`{.Agda} 的内部判定是零化命题，并按 `irrefutableDec`{.Agda} 的论证是不可反驳的，因而为真。
<!--ja-->
**構成** (`IEM→IR`{.Agda} `IR→NullResizing`{.Agda} `NullResizing→NS`{.Agda} `NS→IEM`{.Agda}) 各レベル `ℓ`{.Agda} で、内部排中律、内部リサイズ、零化命題リサイズ、零化命題の安定性は、循環をなして互いに含意しあう。

- `IEM→IR`{.Agda} は、`P`{.Agda} を内部で判定し、真または偽をその小さな同値物とする。
- `IR→NullResizing`{.Agda} では、零化命題 `A`{.Agda} の小さな同値物は一意であり、層 `Ω♯ ℓ`{.Agda} にあり、零化的な条件を満たすので、`extract`{.Agda} が層化存在量化からそれを取り出す。
- `NullResizing→NS`{.Agda} は `null→stable`{.Agda} そのものである。
- `NS→IEM`{.Agda} では、`P`{.Agda} の内部の判定は零化命題であり、`irrefutableDec`{.Agda} の論証によって反論不能であるから、真である。
<!--/-->

```agda
IEM→IR : ∀ {ℓ} → IEM ℓ → IR ℓ
IEM→IR {ℓ} iem P = map♯ which (iem (P .fst))
  where
```

<!--en-->
The helper `which`{.Agda} turns a decision into a small equivalent: truth if `P`{.Agda} holds, and falsity if it is refuted.
<!--zh-->
辅助函数 `which`{.Agda} 把判定变成小等价物：`P`{.Agda} 成立时是真，被反驳时是假。
<!--ja-->
補助関数 `which`{.Agda} は判定を小さな同値物に変える。`P`{.Agda} が成り立てば真、反駁されれば偽である。
<!--/-->

```agda
  which : ⟨ P ⟩♯ ⊎ ⟨ ¬ P .fst ⟩ → Σ[ Q ∶ Ω♯ ℓ ] ⟨ (P .fst ⇒ Q .fst) ∧ (Q .fst ⇒ P .fst) ⟩
  which (inl p)  = (⊤ , null⊤ ℓ) , (λ _ → tt*) , (λ _ → p)
  which (inr np) = (⊥ , null⊥ ℓ) , (λ p → ⊥₀-rec (np p)) , ⊥*-rec
```

<!--en-->
Internal resizing gives null resizing by extracting the small equivalent of a null proposition `A`{.Agda}.
<!--zh-->
内部降级给出零化命题降级，办法是取出零化命题 `A`{.Agda} 的小等价物。
<!--ja-->
内部リサイズは、零化命題 `A`{.Agda} の小さな同値物を取り出すことで、零化命題リサイズを与える。
<!--/-->

```agda
IR→NullResizing : ∀ {ℓ} → IR ℓ → NullResizing ℓ
IR→NullResizing {ℓ} ir A nA = w .fst .fst , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ w .fst .fst ⟩isProp
                                (w .snd .fst) (w .snd .snd)
  where
```

<!--en-->
The property `Same Q`{.Agda} says that the small truth value `Q`{.Agda} and `A`{.Agda} imply each other.
<!--zh-->
性质 `Same Q`{.Agda} 说小真值 `Q`{.Agda} 与 `A`{.Agda} 互相蕴涵。
<!--ja-->
性質 `Same Q`{.Agda} は、小さな真理値 `Q`{.Agda} と `A`{.Agda} が互いに他を含意することを述べる。
<!--/-->

```agda
  Same : Ω♯ ℓ → hProp (ℓ-suc ℓ)
  Same Q = (A ⇒ Q .fst) ∧ (Q .fst ⇒ A)
```

<!--en-->
The pair `w`{.Agda} of a small equivalent and its property comes from `extract`{.Agda}. The property is null, because implications between null propositions are null, and any two small equivalents are equal by `Ω♯≡`{.Agda}; the target `Ω♯ ℓ`{.Agda} is a sheaf.
<!--zh-->
小等价物及其性质所成的序对 `w`{.Agda} 来自 `extract`{.Agda}。该性质是零化命题，因为零化命题之间的蕴涵是零化命题；任意两个小等价物由 `Ω♯≡`{.Agda} 相等；目标 `Ω♯ ℓ`{.Agda} 是[层]{.term-ref #sheaf}。
<!--ja-->
小さな同値物とその性質の対 `w`{.Agda} は `extract`{.Agda} から得られる。零化命題の間の含意は零化命題なので、この性質は零化的であり、任意の二つの小さな同値物は `Ω♯≡`{.Agda} によって等しい。行き先 `Ω♯ ℓ`{.Agda} は層である。
<!--/-->

```agda
  w : Σ[ Q ∶ Ω♯ ℓ ] ⟨ Same Q ⟩
  w = extract (isSheafΩ♯[] {ℓ} {ℓ}) Same
        (λ T → null∧ ℓ (A ⇒ T .fst) (T .fst ⇒ A) (null⇒ ℓ A (T .fst) (T .snd)) (null⇒ ℓ (T .fst) A nA))
        (λ Q Q' s s' → Ω♯≡ (λ q → s' .fst (s .snd q)) (λ q' → s .fst (s' .snd q')))
        (ir (A , nA))
```

<!--en-->
Null resizing gives stability by `null→stable`{.Agda}, applied at the resizing.
<!--zh-->
零化命题降级给出稳定性，这就是在该降级处使用 `null→stable`{.Agda}。
<!--ja-->
零化命題リサイズは、そのリサイズで `null→stable`{.Agda} を適用することにより、安定性を与える。
<!--/-->

```agda
NullResizing→NS : ∀ {ℓ} → NullResizing ℓ → NS ℓ
NullResizing→NS nr = Classical.null→stable nr
```

<!--en-->
Stability gives internal excluded middle: the internal decision of `P`{.Agda} is null, and it is irrefutable, so stability returns it.
<!--zh-->
稳定性给出内部排中律：`P`{.Agda} 的内部判定是零化命题，并且是不可反驳的，所以稳定性把它交回来。
<!--ja-->
安定性は内部排中律を与える。`P`{.Agda} の内部の判定は零化命題であり、反論不能でもあるので、安定性がそれを返す。
<!--/-->

```agda
NS→IEM : ∀ {ℓ} → NS ℓ → IEM ℓ
NS→IEM {ℓ} ns P = ns ∥ ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩ ∥♯ₚ[ ℓ ] (null∥∥♯ _) λ k → k ∣ inr (λ p → k ∣ inl p ∣♯) ∣♯
```

<!--en-->
**Theorem (resizing cannot be found inside)** (`IEM↔NullResizing`{.Agda}) Internal excluded middle for the propositions at level `ℓ-suc ℓ`{.Agda} is equivalent to null resizing. Each direction runs around the cycle.
<!--zh-->
**定理 (降级无法在内部找到)** (`IEM↔NullResizing`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上命题的内部排中律等价于零化命题降级。每个方向都沿循环走一圈。
<!--ja-->
**定理 (リサイズは内部では見いだせない)** (`IEM↔NullResizing`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} の命題についての内部排中律は、零化命題リサイズと同値である。どちらの向きも循環に沿って進む。
<!--/-->

```agda
IEM↔NullResizing : ∀ {ℓ} → (IEM ℓ → NullResizing ℓ) × (NullResizing ℓ → IEM ℓ)
IEM↔NullResizing = (λ iem → IR→NullResizing (IEM→IR iem)) , λ nr → NS→IEM (NullResizing→NS nr)
```

<!--en-->
**Construction** (`IEM→IEM♯`{.Agda} `IEM♯→NS`{.Agda}) The form `IEM♯`{.Agda} of Theorem 0 belongs to the same cycle.

- `IEM→IEM♯`{.Agda} rewrites the right branch as in `internal-excluded-middle`{.Agda}.
- `IEM♯→NS`{.Agda} eliminates the internal decision of a null `A`{.Agda} into `A`{.Agda}; the right branch contradicts `¬ ¬ A`{.Agda}.
<!--zh-->
**构造** (`IEM→IEM♯`{.Agda} `IEM♯→NS`{.Agda}) 定理 0 的形式 `IEM♯`{.Agda} 属于同一个循环。

- `IEM→IEM♯`{.Agda} 像 `internal-excluded-middle`{.Agda} 中那样改写右分支。
- `IEM♯→NS`{.Agda} 把零化命题 `A`{.Agda} 的内部判定消去到 `A`{.Agda} 中；右分支与 `¬ ¬ A`{.Agda} 矛盾。
<!--ja-->
**構成** (`IEM→IEM♯`{.Agda} `IEM♯→NS`{.Agda}) 定理 0 の形 `IEM♯`{.Agda} も同じ循環に属する。

- `IEM→IEM♯`{.Agda} は、`internal-excluded-middle`{.Agda} と同じように右の分岐を書き換える。
- `IEM♯→NS`{.Agda} は零化命題 `A`{.Agda} の内部の判定を `A`{.Agda} へ除去する。右の分岐は `¬ ¬ A`{.Agda} と矛盾する。
<!--/-->

```agda
IEM→IEM♯ : ∀ {ℓ} → IEM ℓ → IEM♯ ℓ
IEM→IEM♯ iem Q = map♯ (⊎-rec inl (λ nq → inr λ q → ⊥₀-rec (nq q))) (iem (Q .fst))

IEM♯→NS : ∀ {ℓ} → IEM♯ ℓ → NS ℓ
IEM♯→NS iem A nA nna =
  rec♯ A nA (⊎-rec (λ a → a) (λ na → ⊥₀-rec (nna λ a → ⊥*-rec (na a)))) (iem (A , nA))
```

<!--en-->
The cycle answers the question that Theorem 0 leaves open. The internal excluded middle proved there is equivalent to null resizing, so finding it inside would have been finding the assumption inside. Internal resizing gives nothing more: its witness lies in a sheaf and is unique, so the internal statement extracts to the external one. What is free is everything at one level; what is assumed is exactly the passage from level `ℓ-suc ℓ`{.Agda} to level `ℓ`{.Agda}.

| Statement | At level `ℓ`{.Agda} | One level up |
| --- | --- | --- |
| stability of null propositions | `null→stable₀`{.Agda} | `NS`{.Agda}, equivalent to null resizing |
| internal excluded middle | `excluded-middle₀`{.Agda} | `IEM`{.Agda}, equivalent to null resizing |
| sheaf existential as double negation | `∥∥♯≃¬¬`{.Agda} | `Classical.¬¬→∥∥♯`{.Agda}, under null resizing |
: What holds for free at one level costs exactly null resizing one level up
<!--zh-->
这个循环回答了定理 0 留下的问题。那里证明的内部排中律等价于零化命题降级，所以在内部找到它，就等于在内部找到了这个假设。内部降级也给不出更多：它的见证位于[层]{.term-ref #sheaf}中且唯一，因此内部陈述可以提取为外部陈述。免费的是同一等级上的一切；被假设的恰好是从等级 `ℓ-suc ℓ`{.Agda} 到等级 `ℓ`{.Agda} 的跨越。

| 陈述 | 在等级 `ℓ`{.Agda} | 高一个等级 |
| --- | --- | --- |
| 零化命题的稳定性 | `null→stable₀`{.Agda} | `NS`{.Agda}，等价于零化命题降级 |
| 内部排中律 | `excluded-middle₀`{.Agda} | `IEM`{.Agda}，等价于零化命题降级 |
| 层化存在量化即双重否定 | `∥∥♯≃¬¬`{.Agda} | `Classical.¬¬→∥∥♯`{.Agda}，在零化命题降级之下 |
: 同一等级上免费成立的东西，在高一个等级上恰好需要零化命题降级
<!--ja-->
この循環は、定理 0 が残した問いに答える。そこで証明した内部排中律は零化命題リサイズと同値であり、それを内部で見いだすことは、仮定を内部で見いだすことにほかならなかった。内部リサイズもそれ以上のものを与えない。その証人は層の中にあって一意なので、内部の主張は外部の主張として取り出される。無償なのは同じレベルでのすべてであり、仮定されるのは、ちょうどレベル `ℓ-suc ℓ`{.Agda} からレベル `ℓ`{.Agda} への移行である。

| 主張 | レベル `ℓ`{.Agda} で | 一つ上のレベルで |
| --- | --- | --- |
| 零化命題の安定性 | `null→stable₀`{.Agda} | `NS`{.Agda}、零化命題リサイズと同値 |
| 内部排中律 | `excluded-middle₀`{.Agda} | `IEM`{.Agda}、零化命題リサイズと同値 |
| 二重否定としての層化存在量化 | `∥∥♯≃¬¬`{.Agda} | `Classical.¬¬→∥∥♯`{.Agda}、零化命題リサイズのもとで |
: 同じレベルで無償に成り立つものは、一つ上のレベルではちょうど零化命題リサイズを要する
<!--/-->

<!--en-->
## Small codes for small truth values

A set built at level `ℓ`{.Agda} can only be indexed by small types, so a truth value must be coded before it can select members. [Ω♯-resizing]{.term-ref #omega-not-not-resizing} gives the small truth values `Ω♯ ℓ`{.Agda} a copy `Ω`{.Agda} at level `ℓ`{.Agda}. Several chapters of the [cumulative hierarchy]{.term-ref #cumulative-hierarchy} work with this copy directly, so the encoding and its basic laws are stated here once.
<!--zh-->
## 小真值的小编码

在等级 `ℓ`{.Agda} 上构造的集合只能由小类型索引，所以真值必须先编码，才能用来挑选元素。[Ω♯ 降级]{.term-ref #omega-not-not-resizing}为小真值 `Ω♯ ℓ`{.Agda} 提供等级 `ℓ`{.Agda} 上的副本 `Ω`{.Agda}。[累积层级]{.term-ref #cumulative-hierarchy}的若干章节直接使用这个副本，所以这里把编码及其基本规律一次性陈述清楚。
<!--ja-->
## 小さな真理値の小さな符号

レベル `ℓ`{.Agda} で構成する集合は小さな型でしか添字づけられないので、真理値は元を選ぶ前に符号化されなければならない。[Ω♯ リサイズ]{.term-ref #omega-not-not-resizing}は、小さな真理値 `Ω♯ ℓ`{.Agda} にレベル `ℓ`{.Agda} の複製 `Ω`{.Agda} を与える。[累積階層]{.term-ref #cumulative-hierarchy}のいくつかの章はこの複製を直接使うので、ここで符号化とその基本法則を一度だけ述べる。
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
  isSetΩ = isOfHLevelRespectEquiv 2 (invEquiv (Ω♯r .snd)) (isSetΩ♯[] ℓ ℓ)
```

</div>
</details>

<!--en-->
## Recap

Case distinction on any proposition produces data in a sheaf (`caseSheaf`{.Agda}), the universe of sheaves is a sheaf (`isSheaf𝔅`{.Agda}), and a unique element of a sheaf can be extracted with no assumption (`extract`{.Agda}). Under null resizing (`NullResizing`{.Agda}), null and stable propositions coincide (`null→stable`{.Agda}, `stable↔null`{.Agda}), an irrefutable truncated existential gives the sheaf existential (`¬¬→∥∥♯`{.Agda}), and excluded middle holds in the sheaf existential (`excluded-middle`{.Agda}, `byCases`{.Agda}). The book's single assumption, Ω♯⁺-resizing (`Ω♯⁺Resizing`{.Agda}), follows from Ω⁺-resizing (`Ω⁺Resizing→Ω♯⁺Resizing`{.Agda}) and splits into null resizing and Ω♯-resizing (`Ω♯⁺Resizing↔NullResizing×Ω♯Resizing`{.Agda}); the second half says that the sheafified Booleans are small (`Bool♯≃Ω♯`{.Agda}), is itself null (`nullΩ♯Resizing`{.Agda}), and follows from weak excluded middle (`WEM→Ω♯Resizing`{.Agda}). Under null resizing alone, every truth value in `Ω♯⁺ ℓ`{.Agda} satisfies internal excluded middle and double-negation elimination (`internal-excluded-middle`{.Agda}, `internal-double-negation`{.Agda}). At a single level all of this is free (`null→stable₀`{.Agda}, `∥∥♯≃¬¬`{.Agda}, `excluded-middle₀`{.Agda}, `byCases₀`{.Agda}); one level up, internal excluded middle, stability and internal resizing are each equivalent to null resizing (`IEM↔NullResizing`{.Agda}, through `IEM→IR`{.Agda}, `IR→NullResizing`{.Agda}, `NullResizing→NS`{.Agda}, `NS→IEM`{.Agda}). Thus a case distinction on an undecided proposition produces data whenever the target is a sheaf, and what makes the logic of null propositions classical is exactly the resizing of null propositions across one level, which no internal argument supplies. The module `Encoding`{.Agda} gives small truth values small codes (`code`{.Agda}, `decode`{.Agda}) for the chapters that index sets by them.
<!--zh-->
## 小结

对任意命题分情形都能在[层]{.term-ref #sheaf}中产生数据 (`caseSheaf`{.Agda})，层宇宙是[层]{.term-ref #sheaf} (`isSheaf𝔅`{.Agda})，[层]{.term-ref #sheaf}中的唯一元素无需假设即可取出 (`extract`{.Agda})。在零化命题降级 (`NullResizing`{.Agda}) 之下，零化命题与稳定命题一致 (`null→stable`{.Agda}、`stable↔null`{.Agda})，不可反驳的截断存在给出层化存在量化 (`¬¬→∥∥♯`{.Agda})，排中律在层化存在量化中成立 (`excluded-middle`{.Agda}、`byCases`{.Agda})。本书唯一的假设 Ω♯⁺ 降级 (`Ω♯⁺Resizing`{.Agda}) 由 Ω⁺ 降级推出 (`Ω⁺Resizing→Ω♯⁺Resizing`{.Agda})，并分解为零化命题降级与 Ω♯ 降级 (`Ω♯⁺Resizing↔NullResizing×Ω♯Resizing`{.Agda})；后一半说的是层化的布尔类型是小的 (`Bool♯≃Ω♯`{.Agda})，它本身是零化命题 (`nullΩ♯Resizing`{.Agda})，并由弱排中律推出 (`WEM→Ω♯Resizing`{.Agda})。仅在零化命题降级之下，`Ω♯⁺ ℓ`{.Agda} 中的每个真值就都满足内部排中律与双重否定消去 (`internal-excluded-middle`{.Agda}、`internal-double-negation`{.Agda})。在同一个等级上，这一切都是免费的 (`null→stable₀`{.Agda}、`∥∥♯≃¬¬`{.Agda}、`excluded-middle₀`{.Agda}、`byCases₀`{.Agda})；高一个等级时，内部排中律、稳定性与内部降级各自等价于零化命题降级 (`IEM↔NullResizing`{.Agda}，经由 `IEM→IR`{.Agda}、`IR→NullResizing`{.Agda}、`NullResizing→NS`{.Agda}、`NS→IEM`{.Agda})。因此，只要目标是[层]{.term-ref #sheaf}，对未被判定的命题分情形就能产生数据；而使零化命题的逻辑成为经典逻辑的，恰好是零化命题跨越一个等级的降级，这是任何内部论证都提供不了的。模块 `Encoding`{.Agda} 为小真值提供小编码 (`code`{.Agda}、`decode`{.Agda})，供以它们索引集合的章节使用。
<!--ja-->
## まとめ

任意の命題についての場合分けは層の中にデータを作り (`caseSheaf`{.Agda})、層の宇宙は層であり (`isSheaf𝔅`{.Agda})、層の一意な元は仮定なしに取り出せる (`extract`{.Agda})。零化命題リサイズ (`NullResizing`{.Agda}) のもとでは、零化命題と安定な命題は一致し (`null→stable`{.Agda}、`stable↔null`{.Agda})、反論不能な切り詰めた存在は層化存在量化を与え (`¬¬→∥∥♯`{.Agda})、排中律は層化存在量化の中で成り立つ (`excluded-middle`{.Agda}、`byCases`{.Agda})。本書の唯一の仮定である Ω♯⁺ リサイズ (`Ω♯⁺Resizing`{.Agda}) は Ω⁺ リサイズから従い (`Ω⁺Resizing→Ω♯⁺Resizing`{.Agda})、零化命題リサイズと Ω♯ リサイズに分かれる (`Ω♯⁺Resizing↔NullResizing×Ω♯Resizing`{.Agda})。後半は層化したブール型が小さいことを述べ (`Bool♯≃Ω♯`{.Agda})、それ自体が零化命題であり (`nullΩ♯Resizing`{.Agda})、弱排中律から従う (`WEM→Ω♯Resizing`{.Agda})。零化命題リサイズだけのもとで、`Ω♯⁺ ℓ`{.Agda} のすべての真理値が内部排中律と二重否定除去を満たす (`internal-excluded-middle`{.Agda}、`internal-double-negation`{.Agda})。同じレベルではこれらはすべて無償であり (`null→stable₀`{.Agda}、`∥∥♯≃¬¬`{.Agda}、`excluded-middle₀`{.Agda}、`byCases₀`{.Agda})、一つ上のレベルでは、内部排中律、安定性、内部リサイズはそれぞれ零化命題リサイズと同値である (`IEM↔NullResizing`{.Agda}。`IEM→IR`{.Agda}、`IR→NullResizing`{.Agda}、`NullResizing→NS`{.Agda}、`NS→IEM`{.Agda} による)。したがって、行き先が層であれば、判定されていない命題についての場合分けはデータを作る。そして零化命題の論理を古典的にするものは、ちょうど一つのレベルを越える零化命題のリサイズであり、それはどんな内部の論証も与えない。モジュール `Encoding`{.Agda} は、小さな真理値で集合を添字づける章のために、それらに小さな符号 (`code`{.Agda}、`decode`{.Agda}) を与える。
<!--/-->
