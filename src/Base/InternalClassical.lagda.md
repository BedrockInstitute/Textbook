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
  using ( Resizing; ΩResizing; ΩResizing→Resizing )
open import Base.DoubleNegationSheaf
  using ( isDense; isNull; stable→null; isSheaf; isPropIsSheaf; glueSheaf; glueSheaf-β
        ; isSheafΠ; ∥_∥♯[_]; ∣_∣♯; squash♯; dense♯; rec♯; map♯; ∥∥♯→¬¬
        ; Ω♯; ⟨_⟩♯; module Connectives )
```

<!--en-->
Excluded middle would decide every proposition from outside, and the choice principles of classical set theory already imply it (Diaconescu's theorem), so this book assumes neither. Classical reasoning is recovered inside instead: within the logic of null propositions, a proposition either holds or is refuted, although nothing outside that logic learns which. This chapter establishes that internal classical logic. We show that case distinction into a sheaf needs no axiom, that the sheaves form a sheaf, and that under propositional resizing every null proposition is stable, so that excluded middle holds internally. Two questions remain from the preceding chapters:

- Can a case distinction on an undecided proposition produce data?
- What does propositional resizing add to the logic of null propositions?
<!--zh-->
排中律会从外部判定每个命题，而经典集合论中的选择原理已经蕴涵它 (Diaconescu 定理)，所以本书两者都不假设。经典推理改为在内部恢复：在零化命题的逻辑中，一个命题要么成立、要么被反驳，只是这个逻辑之外的任何东西都不知道是哪一种。本章建立这种内部经典逻辑。我们证明分情形落到层上无需公理，层构成一个层，并且在命题换级之下每个零化命题都是稳定命题，从而排中律在内部成立。前面几章留下两个问题：

- 对一个未被判定的命题分情形，能否产生数据？
- 命题换级给零化命题的逻辑增加了什么？
<!--ja-->
排中律は外部からすべての命題を判定するものであり、古典集合論の選択原理はすでにそれを含意する (Diaconescu の定理)。そのため本書はどちらも仮定しない。古典的推論は代わりに内部で回復される。零化命題の論理の中では、命題は成り立つか反駁されるかのどちらかであるが、その論理の外にあるものはどちらであるかを知らない。本章はこの内部の古典論理を確立する。層への場合分けには公理が要らないこと、層全体が層をなすこと、そして命題リサイズのもとではすべての零化命題が安定であり、内部で排中律が成り立つことを示す。これまでの章から二つの問いが残っている。

- 判定されていない命題についての場合分けは、データを作れるか。
- 命題リサイズは、零化命題の論理に何を加えるか。
<!--/-->

<!--en-->
## Case distinction into sheaves

A proposition `P`{.Agda} and its negation are mutually exclusive, so their sum is again a proposition. Excluded middle would say that this sum holds. Without it, the sum is still dense, and that is enough to glue the two branches of a case distinction in any sheaf. The module below fixes `P`{.Agda}.
<!--zh-->
## 分情形落到层上

命题 `P`{.Agda} 与它的否定互相排斥，所以二者之和仍是命题。排中律会断言这个和成立。没有排中律时，这个和仍然是稠密的，而这已足以在任意层中粘合分情形的两个分支。下面的模块固定 `P`{.Agda}。
<!--ja-->
## 層への場合分け

命題 `P`{.Agda} とその否定は互いに排反なので、それらの直和もまた命題である。排中律はこの直和が成り立つと主張するものである。排中律がなくてもこの直和は稠密であり、それだけで任意の層の中で場合分けの二つの分岐を貼り合わせられる。次のモジュールは `P`{.Agda} を固定する。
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
**Lemma** (`denseDec`{.Agda}) The decision proposition is dense, constructively. Let a refutation `k`{.Agda} of the sum be given. Composing `k`{.Agda} with `inl`{.Agda} refutes `P`{.Agda}; that refutation, passed to `k`{.Agda} through `inr`{.Agda}, is a contradiction.
<!--zh-->
**引理** (`denseDec`{.Agda}) 判定命题是稠密的，而且这是构造性的。给定这个和的反驳 `k`{.Agda}。把 `k`{.Agda} 与 `inl`{.Agda} 复合便反驳了 `P`{.Agda}；再把这个反驳经 `inr`{.Agda} 交给 `k`{.Agda}，就得到矛盾。
<!--ja-->
**補題** (`denseDec`{.Agda}) 判定の命題は構成的に稠密である。直和の反駁 `k`{.Agda} が与えられたとする。`k`{.Agda} を `inl`{.Agda} と合成すると `P`{.Agda} の反駁が得られ、その反駁を `inr`{.Agda} を通して `k`{.Agda} に渡すと矛盾になる。
<!--/-->

```agda
  denseDec : isDense decProp
  denseDec k = k (inr λ x → k (inl x))
```

<!--en-->
The two branches are given as maps from `⟨ P ⟩`{.Agda} and from `⟨ ¬ P ⟩`{.Agda} into a sheaf `Y`{.Agda}.
<!--zh-->
两个分支分别由从 `⟨ P ⟩`{.Agda} 与从 `⟨ ¬ P ⟩`{.Agda} 到层 `Y`{.Agda} 的映射给出。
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
**Construction** (`caseSheaf`{.Agda}) The case distinction glues `f`{.Agda} and `g`{.Agda}, combined by `⊎-rec`{.Agda} into one function on the decision, along the dense proposition `decProp`{.Agda}.
<!--zh-->
**构造** (`caseSheaf`{.Agda}) 分情形就是把 `f`{.Agda} 与 `g`{.Agda} 用 `⊎-rec`{.Agda} 合成为判定上的一个函数，再沿稠密命题 `decProp`{.Agda} 粘合。
<!--ja-->
**構成** (`caseSheaf`{.Agda}) 場合分けとは、`f`{.Agda} と `g`{.Agda} を `⊎-rec`{.Agda} で判定上の一つの関数にまとめ、稠密命題 `decProp`{.Agda} に沿って貼り合わせることである。
<!--/-->

```agda
    caseSheaf : Y
    caseSheaf = glueSheaf s decProp denseDec (⊎-rec f g)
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
    caseSheaf-yes x = glueSheaf-β s decProp denseDec (⊎-rec f g) (inl x)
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
    caseSheaf-no y = glueSheaf-β s decProp denseDec (⊎-rec f g) (inr y)
```

</div>
</details>

</div>
</details>

<!--en-->
The case distinction does not decide `P`{.Agda}. It produces one element of `Y`{.Agda}, and the two lemmas say what that element is once either branch becomes available; no branch is ever selected. This answers the first question for sheaf targets: a case distinction on an undecided proposition produces data, provided the data lives in a sheaf.
<!--zh-->
分情形并没有判定 `P`{.Agda}。它产生 `Y`{.Agda} 的一个元素，两条引理说明一旦某个分支可用，这个元素是什么；分支从未被选中。对于以层为目标的情形，这回答了第一个问题：只要数据位于层中，对未被判定的命题分情形就能产生数据。
<!--ja-->
場合分けは `P`{.Agda} を判定しない。それは `Y`{.Agda} の一つの元を作り、二つの補題は、どちらかの分岐が使えるようになったときにその元が何であるかを述べる。分岐が選ばれることはない。層を行き先とする場合について、これで第一の問いに答えたことになる。データが層の中にある限り、判定されていない命題についての場合分けはデータを作れる。
<!--/-->

<!--en-->
## The [universe of sheaves]{.term-intro #universe-of-sheaves}

Case distinction can also produce types and structures, because the sheaves themselves form a sheaf.

**Definition** (`𝔅`{.Agda}) The universe of sheaves `𝔅 ℓ₀ ℓ`{.Agda} pairs a type at level `ℓ-max ℓ₀ ℓ`{.Agda} with a proof that it is a sheaf for `ℓ₀`{.Agda}.
<!--zh-->
## [层宇宙]{.term-intro #universe-of-sheaves}

分情形还能产生类型与结构，因为层本身构成一个层。

**定义** (`𝔅`{.Agda}) 层宇宙 `𝔅 ℓ₀ ℓ`{.Agda} 把层级 `ℓ-max ℓ₀ ℓ`{.Agda} 上的类型与「它相对于 `ℓ₀`{.Agda} 是层」的证明配成一对。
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
The gluing in `𝔅`{.Agda} is the dependent function type over the dense proposition, and univalence turns the required equivalences of types into paths. The module below fixes the two levels.
<!--zh-->
`𝔅`{.Agda} 中的粘合就是稠密命题上的依值函数类型，单值性把所需的类型等价变成路径。下面的模块固定两个层级。
<!--ja-->
`𝔅`{.Agda} での貼り合わせは稠密命題上の依存関数型であり、一価性が必要な型同値をパスに変える。次のモジュールは二つのレベルを固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (ℓ₀ ℓ : Level) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`glue𝔅`{.Agda}) A family of sheaves over a dense `⟨ P ⟩`{.Agda} is glued to the type of its dependent functions, which is a sheaf by `isSheafΠ`{.Agda}.
<!--zh-->
**构造** (`glue𝔅`{.Agda}) 稠密的 `⟨ P ⟩`{.Agda} 上的层族被粘合为它的依值函数类型，由 `isSheafΠ`{.Agda} 知后者是层。
<!--ja-->
**構成** (`glue𝔅`{.Agda}) 稠密な `⟨ P ⟩`{.Agda} 上の層の族は、その依存関数の型へと貼り合わされる。`isSheafΠ`{.Agda} によってこれは層である。
<!--/-->

```agda
  glue𝔅 : (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → 𝔅 ℓ₀ ℓ) → 𝔅 ℓ₀ ℓ
  glue𝔅 P d F = ((p : ⟨ P ⟩) → F p .fst) , isSheafΠ (λ p → F p .snd)
```

<!--en-->
**Lemma** (`glue𝔅-β`{.Agda}) Gluing and then restricting returns the family. At a proof `p`{.Agda}, the domain `⟨ P ⟩`{.Agda} is contractible, so `Π-contractDom`{.Agda} gives an equivalence from the glued type to `F p .fst`{.Agda}; univalence makes it a path, and `Σ≡Prop`{.Agda} ignores the sheaf proofs.
<!--zh-->
**引理** (`glue𝔅-β`{.Agda}) 先粘合再限制，得回原来的族。在证明 `p`{.Agda} 处，定义域 `⟨ P ⟩`{.Agda} 可缩，所以 `Π-contractDom`{.Agda} 给出从粘合所得类型到 `F p .fst`{.Agda} 的等价；单值性把它变成路径，`Σ≡Prop`{.Agda} 则忽略层性的证明。
<!--ja-->
**補題** (`glue𝔅-β`{.Agda}) 貼り合わせてから制限すると、元の族に戻る。証明 `p`{.Agda} では定義域 `⟨ P ⟩`{.Agda} が可縮なので、`Π-contractDom`{.Agda} が貼り合わせた型から `F p .fst`{.Agda} への同値を与える。一価性がそれをパスに変え、`Σ≡Prop`{.Agda} が層であることの証明を無視する。
<!--/-->

```agda
  open import Cubical.Foundations.Univalence using ( ua )

  glue𝔅-β : (P : hProp ℓ₀) (d : isDense P) (F : ⟨ P ⟩ → 𝔅 ℓ₀ ℓ) → (λ _ → glue𝔅 P d F) ≡ F
  glue𝔅-β P d F = funExt λ p →
    Σ≡Prop (isPropIsSheaf ℓ₀) (ua (Π-contractDom (inhProp→isContr p ⟨ P ⟩isProp)))
```

<!--en-->
**Lemma** (`glue𝔅-const`{.Agda}) Gluing a constant family returns its value. For a sheaf `Y`{.Agda}, the constant map from `Y`{.Agda} to `⟨ P ⟩ → Y`{.Agda} is an equivalence by assumption, and its inverse, made a path by univalence, identifies the glued type with `Y`{.Agda}.
<!--zh-->
**引理** (`glue𝔅-const`{.Agda}) 粘合常值族得回其值。对层 `Y`{.Agda}，从 `Y`{.Agda} 到 `⟨ P ⟩ → Y`{.Agda} 的常值映射按假设是等价，它的逆经单值性成为路径，把粘合所得类型等同于 `Y`{.Agda}。
<!--ja-->
**補題** (`glue𝔅-const`{.Agda}) 定値の族を貼り合わせると、その値に戻る。層 `Y`{.Agda} では、`Y`{.Agda} から `⟨ P ⟩ → Y`{.Agda} への定値写像は仮定により同値であり、その逆を一価性でパスにすると、貼り合わせた型が `Y`{.Agda} と同一視される。
<!--/-->

```agda
  open import Cubical.Foundations.Equiv using ( invEquiv )

  glue𝔅-const : (P : hProp ℓ₀) (d : isDense P) (Y : 𝔅 ℓ₀ ℓ) → glue𝔅 P d (λ _ → Y) ≡ Y
  glue𝔅-const P d (Y , sY) = Σ≡Prop (isPropIsSheaf ℓ₀) (ua (invEquiv ((λ y _ → y) , sY P d)))
```

<!--en-->
**Theorem** (`isSheaf𝔅`{.Agda}) The universe of sheaves is a sheaf. The two lemmas are the two round-trip laws of an isomorphism between `𝔅 ℓ₀ ℓ`{.Agda} and its functions out of a dense `⟨ P ⟩`{.Agda}, whose forward map is the constant map.
<!--zh-->
**定理** (`isSheaf𝔅`{.Agda}) 层宇宙是层。两条引理正是 `𝔅 ℓ₀ ℓ`{.Agda} 与从稠密的 `⟨ P ⟩`{.Agda} 出发到它的函数之间一个同构的两条往返律，这个同构的正向映射就是常值映射。
<!--ja-->
**定理** (`isSheaf𝔅`{.Agda}) 層の宇宙は層である。二つの補題は、`𝔅 ℓ₀ ℓ`{.Agda} と、稠密な `⟨ P ⟩`{.Agda} からそれへの関数との間の同型の二つの往復則であり、この同型の順方向の写像が定値写像である。
<!--/-->

```agda
  isSheaf𝔅 : isSheaf ℓ₀ (𝔅 ℓ₀ ℓ)
  isSheaf𝔅 P d = isoToEquiv (iso (λ Y _ → Y) (glue𝔅 P d) (glue𝔅-β P d) (glue𝔅-const P d)) .snd
```

</div>
</details>

<!--en-->
## Resizing and stability

The preceding chapter showed that stable propositions are null. The converse needs one more ingredient. Nullness only tests dense hypotheses at the level `ℓ₀`{.Agda}, while `¬ ¬ Q`{.Agda} concerns a proposition `Q`{.Agda} at a higher level `ℓ₁`{.Agda}. [Propositional resizing]{.term-ref #propositional-resizing} from `ℓ₁`{.Agda} to `ℓ₀`{.Agda} closes this gap: it provides, for each such `Q`{.Agda}, an equivalent proposition at level `ℓ₀`{.Agda}. The module below assumes it as the parameter `r`{.Agda}. Its only role in what follows is to make a dense hypothesis small enough to be tested.
<!--zh-->
## 换级与稳定性

上一章证明了稳定命题都是零化命题。反方向还需要一样东西。零化性只检验层级 `ℓ₀`{.Agda} 上的稠密假设，而 `¬ ¬ Q`{.Agda} 涉及的是较高层级 `ℓ₁`{.Agda} 上的命题 `Q`{.Agda}。从 `ℓ₁`{.Agda} 到 `ℓ₀`{.Agda} 的[命题换级]{.term-ref #propositional-resizing}填补这个缺口：它为每个这样的 `Q`{.Agda} 提供层级 `ℓ₀`{.Agda} 上的一个等价命题。下面的模块把它作为参数 `r`{.Agda} 假设下来。在后文中，它唯一的作用是把稠密假设变得足够小，从而可以被检验。
<!--ja-->
## リサイズと安定性

前章では、安定な命題が零化命題であることを示した。逆向きにはもう一つの材料が要る。零化性はレベル `ℓ₀`{.Agda} の稠密な仮定だけを検査するが、`¬ ¬ Q`{.Agda} はより高いレベル `ℓ₁`{.Agda} の命題 `Q`{.Agda} にかかわる。`ℓ₁`{.Agda} から `ℓ₀`{.Agda} への[命題リサイズ]{.term-ref #propositional-resizing}がこの隔たりを埋める。それはそのような各 `Q`{.Agda} に対して、レベル `ℓ₀`{.Agda} の同値な命題を与える。次のモジュールはそれを引数 `r`{.Agda} として仮定する。以下でのその唯一の役割は、稠密な仮定を検査できるほど小さくすることである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Classical {ℓ₁ ℓ₀ : Level} (r : Resizing ℓ₁ ℓ₀) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`null→stable`{.Agda}) Every null proposition at level `ℓ₁`{.Agda} is stable.
<!--zh-->
**引理** (`null→stable`{.Agda}) 层级 `ℓ₁`{.Agda} 上的每个零化命题都是稳定命题。
<!--ja-->
**補題** (`null→stable`{.Agda}) レベル `ℓ₁`{.Agda} のすべての零化命題は安定である。
<!--/-->

```agda
  null→stable : (A : hProp ℓ₁) → isNull ℓ₀ A → ⟨ ¬ ¬ A ⟩ → ⟨ A ⟩
```

<!--en-->
**Proof** Let `A`{.Agda} be null with proof `nA`{.Agda}, and let `nna : ⟨ ¬ ¬ A ⟩`{.Agda} be given. Resizing gives a proposition `r A .fst`{.Agda} at level `ℓ₀`{.Agda} with an equivalence `r A .snd`{.Agda} from `⟨ A ⟩`{.Agda}. The small proposition is dense: a refutation of it, composed with the equivalence, refutes `A`{.Agda}, which `nna`{.Agda} excludes. Nullness, applied to this dense hypothesis and to the inverse of the equivalence, proves `A`{.Agda}.
<!--zh-->
**证明** 设 `A`{.Agda} 是零化命题，证明为 `nA`{.Agda}，并给定 `nna : ⟨ ¬ ¬ A ⟩`{.Agda}。换级给出层级 `ℓ₀`{.Agda} 上的命题 `r A .fst`{.Agda}，以及从 `⟨ A ⟩`{.Agda} 到它的等价 `r A .snd`{.Agda}。这个小命题是稠密的：它的反驳与该等价复合后反驳了 `A`{.Agda}，而这被 `nna`{.Agda} 排除。把零化性作用于这个稠密假设与等价的逆，便证明了 `A`{.Agda}。
<!--ja-->
**証明** `A`{.Agda} を零化命題とし、その証明を `nA`{.Agda} とする。さらに `nna : ⟨ ¬ ¬ A ⟩`{.Agda} が与えられたとする。リサイズにより、レベル `ℓ₀`{.Agda} の命題 `r A .fst`{.Agda} と、`⟨ A ⟩`{.Agda} からの同値 `r A .snd`{.Agda} が得られる。この小さな命題は稠密である。その反駁を同値と合成すると `A`{.Agda} の反駁になるが、これは `nna`{.Agda} によって排除される。この稠密な仮定と同値の逆に零化性を適用すれば、`A`{.Agda} が証明される。
<!--/-->

```agda
  null→stable A nA nna =
    nA (r A .fst) (λ nr → nna λ a → nr (equivFun (r A .snd) a)) (invEq (r A .snd))
```

<!--en-->
**Corollary** (`stable↔null`{.Agda}) Under resizing, a proposition at level `ℓ₁`{.Agda} is null exactly when it is stable: one direction is `stable→null`{.Agda}, the other is the lemma above.
<!--zh-->
**推论** (`stable↔null`{.Agda}) 在换级之下，层级 `ℓ₁`{.Agda} 上的命题是零化命题当且仅当它是稳定命题：一个方向是 `stable→null`{.Agda}，另一个方向是上面的引理。
<!--ja-->
**系** (`stable↔null`{.Agda}) リサイズのもとでは、レベル `ℓ₁`{.Agda} の命題が零化命題であることと安定であることは同値である。一方の向きは `stable→null`{.Agda}、他方は上の補題である。
<!--/-->

```agda
  stable↔null : (Q : hProp ℓ₁)
              → ((⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩) → isNull ℓ₀ Q) × (isNull ℓ₀ Q → ⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩)
  stable↔null Q = stable→null ℓ₀ Q , null→stable Q
```

<!--en-->
**Lemma** (`¬¬→∥∥♯`{.Agda}) Under resizing, a dense truncated existential yields the sheaf existential. The small copy of `∥ X ∥ₚ`{.Agda} is dense by the same composition as before, so the constructor `dense♯`{.Agda} applies to it; each of its proofs is turned back into a truncated witness, which `rec₁`{.Agda} sends into the sheaf existential.
<!--zh-->
**引理** (`¬¬→∥∥♯`{.Agda}) 在换级之下，稠密的截断存在给出层化存在量化。`∥ X ∥ₚ`{.Agda} 的小副本按同样的复合是稠密的，所以可以对它使用构造子 `dense♯`{.Agda}；它的每个证明被变回截断的见证，再由 `rec₁`{.Agda} 送入层化存在量化。
<!--ja-->
**補題** (`¬¬→∥∥♯`{.Agda}) リサイズのもとでは、稠密な切り詰めた存在から層化存在量化が得られる。`∥ X ∥ₚ`{.Agda} の小さな複製は先と同じ合成によって稠密なので、構成子 `dense♯`{.Agda} が適用できる。その各証明は切り詰めた証人に戻され、`rec₁`{.Agda} によって層化存在量化へ送られる。
<!--/-->

```agda
  ¬¬→∥∥♯ : {X : Type ℓ₁} → isDense ∥ X ∥ₚ → ∥ X ∥♯[ ℓ₀ ]
  ¬¬→∥∥♯ {X} nnx = dense♯ (r ∥ X ∥ₚ .fst)
    (λ nr → nnx λ x → nr (equivFun (r ∥ X ∥ₚ .snd) x))
    (λ q → rec₁ squash♯ ∣_∣♯ (invEq (r ∥ X ∥ₚ .snd) q))
```

<!--en-->
**Theorem** (`excluded-middle`{.Agda}) Under resizing, every proposition at level `ℓ₁`{.Agda} is decided in the sheaf existential. The truncated decision is dense by the argument of `denseDec`{.Agda}, and the previous lemma turns it into the sheaf existential.
<!--zh-->
**定理** (`excluded-middle`{.Agda}) 在换级之下，层级 `ℓ₁`{.Agda} 上的每个命题都在层化存在量化中被判定。截断的判定按 `denseDec`{.Agda} 的论证是稠密的，前一条引理把它变成层化存在量化。
<!--ja-->
**定理** (`excluded-middle`{.Agda}) リサイズのもとでは、レベル `ℓ₁`{.Agda} のすべての命題は層化存在量化の中で判定される。切り詰めた判定は `denseDec`{.Agda} の論証によって稠密であり、前の補題がそれを層化存在量化に変える。
<!--/-->

```agda
  excluded-middle : (Q : hProp ℓ₁) → ∥ ⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩ ∥♯[ ℓ₀ ]
  excluded-middle Q = ¬¬→∥∥♯ λ k → k ∣ inr (λ q → k ∣ inl q ∣₁) ∣₁
```

<!--en-->
**Corollary** (`byCases`{.Agda}) A null goal can be proved by cases on any proposition at level `ℓ₁`{.Agda}: eliminate the internal decision into the goal with `rec♯`{.Agda}.
<!--zh-->
**推论** (`byCases`{.Agda}) 零化的目标可以对层级 `ℓ₁`{.Agda} 上的任意命题分情形来证明：用 `rec♯`{.Agda} 把内部判定消去到目标中。
<!--ja-->
**系** (`byCases`{.Agda}) 零化命題であるゴールは、レベル `ℓ₁`{.Agda} の任意の命題についての場合分けで証明できる。`rec♯`{.Agda} で内部の判定をゴールへ除去すればよい。
<!--/-->

```agda
  byCases : ∀ {ℓ'} (Q : hProp ℓ₁) (Z : hProp ℓ') → isNull ℓ₀ Z
          → (⟨ Q ⟩ → ⟨ Z ⟩) → (⟨ ¬ Q ⟩ → ⟨ Z ⟩) → ⟨ Z ⟩
  byCases Q Z nZ f g = rec♯ Z nZ (⊎-rec f g) (excluded-middle Q)
```

<!--en-->
A sheaf existential does not in general supply a witness. When the witness is unique and lies in a sheaf, however, it can be obtained as data. This is the [definite description]{.term-intro #definite-description} of the element satisfying a property. The module below fixes a sheaf `Y`{.Agda}, a property `φ`{.Agda} with null values, and its uniqueness.
<!--zh-->
层化存在量化一般不提供见证。然而当见证唯一且位于层中时，它可以作为数据取得。这就是满足某一性质的元素的[限定摹状词]{.term-intro #definite-description}。下面的模块固定一个层 `Y`{.Agda}、一个取值为零化命题的性质 `φ`{.Agda}，以及它的唯一性。
<!--ja-->
層化存在量化は一般には証人を与えない。しかし証人が一意で層の中にあるときは、それをデータとして取り出せる。これが、性質を満たす元の[確定記述]{.term-intro #definite-description}である。次のモジュールは、層 `Y`{.Agda}、値が零化命題である性質 `φ`{.Agda}、およびその一意性を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {Y : Type ℓ₁} (sY : isSheaf ℓ₀ Y) (φ : Y → hProp ℓ₁) (nφ : (y : Y) → isNull ℓ₀ (φ y))
           (unique : (y y' : Y) → ⟨ φ y ⟩ → ⟨ φ y' ⟩ → y ≡ y') where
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
    Described : hProp ℓ₁
    Described = (Σ[ y ∶ Y ] ⟨ φ y ⟩) , λ u v →
      Σ≡Prop (λ z → ⟨ φ z ⟩isProp) (unique (u .fst) (v .fst) (u .snd) (v .snd))
```

<!--en-->
**Construction** (`small`{.Agda} `pick`{.Agda}) Resizing gives the proposition `small`{.Agda} at level `ℓ₀`{.Agda}, equivalent to `Described`{.Agda}, and `pick`{.Agda} reads the element off a proof of it.

- `small`{.Agda} is the resized copy of `Described`{.Agda}.
- `pick`{.Agda} sends a proof of `small`{.Agda} back through the equivalence and projects the element.
<!--zh-->
**构造** (`small`{.Agda} `pick`{.Agda}) 换级给出层级 `ℓ₀`{.Agda} 上与 `Described`{.Agda} 等价的命题 `small`{.Agda}，`pick`{.Agda} 则从它的证明中读出元素。

- `small`{.Agda} 是 `Described`{.Agda} 换级后的副本。
- `pick`{.Agda} 把 `small`{.Agda} 的证明沿等价送回，再投影出元素。
<!--ja-->
**構成** (`small`{.Agda} `pick`{.Agda}) リサイズによって、`Described`{.Agda} と同値なレベル `ℓ₀`{.Agda} の命題 `small`{.Agda} が得られ、`pick`{.Agda} はその証明から元を読み取る。

- `small`{.Agda} は `Described`{.Agda} をリサイズした複製である。
- `pick`{.Agda} は `small`{.Agda} の証明を同値に沿って戻し、元を射影する。
<!--/-->

```agda
    small : hProp ℓ₀
    small = r Described .fst

    pick : ⟨ small ⟩ → Y
    pick q = invEq (r Described .snd) q .fst
```

<!--en-->
**Lemma** (`denseSmall`{.Agda}) A sheaf existential of a satisfying element makes `small`{.Agda} dense: a refutation of `small`{.Agda} refutes every truncated witness, which `∥∥♯→¬¬`{.Agda} excludes.
<!--zh-->
**引理** (`denseSmall`{.Agda}) 满足性质的元素的层化存在量化使 `small`{.Agda} 稠密：`small`{.Agda} 的反驳会反驳每个截断的见证，而这被 `∥∥♯→¬¬`{.Agda} 排除。
<!--ja-->
**補題** (`denseSmall`{.Agda}) 性質を満たす元の層化存在量化があれば、`small`{.Agda} は稠密である。`small`{.Agda} の反駁はすべての切り詰めた証人を反駁するが、これは `∥∥♯→¬¬`{.Agda} によって排除される。
<!--/-->

```agda
    denseSmall : ∥ Σ[ y ∶ Y ] ⟨ φ y ⟩ ∥♯[ ℓ₀ ] → isDense small
    denseSmall t nr = ∥∥♯→¬¬ t (rec₁ isProp⊥ λ w → nr (equivFun (r Described .snd) w))
```

<!--en-->
**Theorem** (`extract`{.Agda}) A sheaf existential of a unique element of a sheaf yields that element together with its property.
<!--zh-->
**定理** (`extract`{.Agda}) 层中唯一元素的层化存在量化给出这个元素及其性质。
<!--ja-->
**定理** (`extract`{.Agda}) 層の一意な元の層化存在量化は、その元とその性質を与える。
<!--/-->

```agda
    extract : ∥ Σ[ y ∶ Y ] ⟨ φ y ⟩ ∥♯[ ℓ₀ ] → Σ[ y ∶ Y ] ⟨ φ y ⟩
```

<!--en-->
**Proof** Let `t`{.Agda} be given, and write `d`{.Agda} for the density of `small`{.Agda}. The element is the gluing of `pick`{.Agda} along `small`{.Agda} in the sheaf `Y`{.Agda}. Its property is null, so it suffices to prove it under a proof `q`{.Agda} of `small`{.Agda}. There the glued element equals `pick q`{.Agda} by `glueSheaf-β`{.Agda}, and `pick q`{.Agda} satisfies `φ`{.Agda} by construction; `subst`{.Agda} transports this along the equation.
<!--zh-->
**证明** 给定 `t`{.Agda}，记 `small`{.Agda} 的稠密性为 `d`{.Agda}。所求元素是 `pick`{.Agda} 在层 `Y`{.Agda} 中沿 `small`{.Agda} 的粘合。它的性质是零化命题，所以只需在 `small`{.Agda} 的证明 `q`{.Agda} 之下证明它。此时由 `glueSheaf-β`{.Agda}，粘合所得的元素等于 `pick q`{.Agda}，而 `pick q`{.Agda} 按构造满足 `φ`{.Agda}；`subst`{.Agda} 把这一点沿等式搬运过去。
<!--ja-->
**証明** `t`{.Agda} が与えられたとし、`small`{.Agda} の稠密性を `d`{.Agda} と書く。求める元は、層 `Y`{.Agda} の中で `pick`{.Agda} を `small`{.Agda} に沿って貼り合わせたものである。その性質は零化命題なので、`small`{.Agda} の証明 `q`{.Agda} のもとで示せばよい。そこでは `glueSheaf-β`{.Agda} により貼り合わせた元が `pick q`{.Agda} に等しく、`pick q`{.Agda} は構成上 `φ`{.Agda} を満たす。`subst`{.Agda} がこれを等式に沿って運ぶ。
<!--/-->

```agda
    extract t = glueSheaf sY small d pick , nφ _ small d λ q →
      subst (λ z → ⟨ φ z ⟩) (sym (glueSheaf-β sY small d pick q)) (invEq (r Described .snd) q .snd)
      where d : isDense small
            d = denseSmall t
```

</div>
</details>

</div>
</details>

<!--en-->
## Theorem 0

At the levels used for set theory, the truth values are `Ω♯ ℓ`{.Agda}: propositions at level `ℓ-suc ℓ`{.Agda} that are null for dense propositions at level `ℓ`{.Agda}. Resizing from `ℓ-suc ℓ`{.Agda} to `ℓ`{.Agda} follows from [Ω-resizing]{.term-ref #proposition-universe-resizing}, which is the one assumption of the book's metatheory. The module below takes it as the parameter `Ωr`{.Agda} and opens the connectives of `Ω♯ ℓ`{.Agda}.
<!--zh-->
## 定理 0

在集合论所用的层级上，真值是 `Ω♯ ℓ`{.Agda}：层级 `ℓ-suc ℓ`{.Agda} 上、相对于层级 `ℓ`{.Agda} 的稠密命题为零化的命题。从 `ℓ-suc ℓ`{.Agda} 到 `ℓ`{.Agda} 的换级由[命题宇宙换级]{.term-ref #proposition-universe-resizing}推出，而后者是本书元理论唯一的假设。下面的模块把它作为参数 `Ωr`{.Agda}，并打开 `Ω♯ ℓ`{.Agda} 的联结词。
<!--ja-->
## 定理 0

集合論で使うレベルでは、真理値は `Ω♯ ℓ`{.Agda} である。すなわち、レベル `ℓ-suc ℓ`{.Agda} の命題のうち、レベル `ℓ`{.Agda} の稠密命題に関して零化命題であるものである。`ℓ-suc ℓ`{.Agda} から `ℓ`{.Agda} へのリサイズは[命題宇宙リサイズ]{.term-ref #proposition-universe-resizing}から従い、これが本書のメタ理論の唯一の仮定である。次のモジュールはそれを引数 `Ωr`{.Agda} として受け取り、`Ω♯ ℓ`{.Agda} の結合子を開く。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The resizing that `Classical`{.Agda} needs is obtained from `Ωr`{.Agda} by `ΩResizing→Resizing`{.Agda}.
<!--zh-->
`Classical`{.Agda} 所需的换级由 `ΩResizing→Resizing`{.Agda} 从 `Ωr`{.Agda} 得到。
<!--ja-->
`Classical`{.Agda} が必要とするリサイズは、`ΩResizing→Resizing`{.Agda} によって `Ωr`{.Agda} から得られる。
<!--/-->

```agda
  open Classical (ΩResizing→Resizing Ωr)
  open Connectives {ℓ}
```

<!--en-->
**Theorem** (`internal-excluded-middle`{.Agda}) Every truth value `Q : Ω♯ ℓ`{.Agda} satisfies [internal excluded middle]{.term-intro #internal-excluded-middle}: `Q ∨̃ ¬̃ Q`{.Agda} holds. The decision given by `excluded-middle`{.Agda} has a refutation of the underlying proposition in its right branch; `map♯`{.Agda} rewrites that branch into the refutation required by `¬̃ Q`{.Agda}, whose target is the lifted falsity.
<!--zh-->
**定理** (`internal-excluded-middle`{.Agda}) 每个真值 `Q : Ω♯ ℓ`{.Agda} 都满足[内部排中律]{.term-intro #internal-excluded-middle}：`Q ∨̃ ¬̃ Q`{.Agda} 成立。`excluded-middle`{.Agda} 给出的判定在右分支中带着底层命题的反驳；`map♯`{.Agda} 把这个分支改写成 `¬̃ Q`{.Agda} 所要求的反驳，后者的目标是抬升后的假。
<!--ja-->
**定理** (`internal-excluded-middle`{.Agda}) すべての真理値 `Q : Ω♯ ℓ`{.Agda} は[内部排中律]{.term-intro #internal-excluded-middle}を満たす。すなわち `Q ∨̃ ¬̃ Q`{.Agda} が成り立つ。`excluded-middle`{.Agda} の与える判定は、右の分岐に基礎となる命題の反駁をもつ。`map♯`{.Agda} はその分岐を、終域が持ち上げた偽である `¬̃ Q`{.Agda} の要求する反駁に書き換える。
<!--/-->

```agda
  internal-excluded-middle : (Q : Ω♯ ℓ) → ⟨ Q ∨̃ ¬̃ Q ⟩♯
  internal-excluded-middle Q =
    map♯ (⊎-rec inl (λ nq → inr λ q → ⊥₀-rec (nq q))) (excluded-middle (Q .fst))
```

<!--en-->
**Theorem** (`internal-double-negation`{.Agda}) Every truth value `A : Ω♯ ℓ`{.Agda} satisfies double-negation elimination internally: `¬̃ ¬̃ A ⇒̃ A`{.Agda} holds. Translate the internal double negation, whose falsity is lifted, into the host double negation, and apply `null→stable`{.Agda}.
<!--zh-->
**定理** (`internal-double-negation`{.Agda}) 每个真值 `A : Ω♯ ℓ`{.Agda} 都在内部满足双重否定消去：`¬̃ ¬̃ A ⇒̃ A`{.Agda} 成立。把内部的双重否定 (其中的假经过抬升) 翻译成宿主的双重否定，再使用 `null→stable`{.Agda}。
<!--ja-->
**定理** (`internal-double-negation`{.Agda}) すべての真理値 `A : Ω♯ ℓ`{.Agda} は内部で二重否定除去を満たす。すなわち `¬̃ ¬̃ A ⇒̃ A`{.Agda} が成り立つ。内部の二重否定 (偽は持ち上げられている) をホストの二重否定に翻訳し、`null→stable`{.Agda} を適用すればよい。
<!--/-->

```agda
  internal-double-negation : (A : Ω♯ ℓ) → ⟨ ¬̃ ¬̃ A ⇒̃ A ⟩♯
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
| internal excluded middle | `Q ∨̃ ¬̃ Q`{.Agda} for every `Q : Ω♯ ℓ`{.Agda} | proof by cases of any null goal |
| stability | `¬̃ ¬̃ Q ⇒̃ Q`{.Agda} for every `Q : Ω♯ ℓ`{.Agda} | proof by contradiction inside `Ω♯ ℓ`{.Agda} |
: Internal excluded middle proves null goals by cases but never hands out a decision

Internal excluded middle does not yield the external decision `⟨ Q .fst ⟩ ⊎ ⟨ ¬ Q .fst ⟩`{.Agda}. That decision is a proposition, and it is dense, but it is not null in general; if it were, `byCases`{.Agda} would prove it and decide `Q`{.Agda} from outside.
<!--zh-->
本章区分的三条原理提供的东西各不相同。

| 原理 | 陈述 | 提供 |
| --- | --- | --- |
| 排中律，不假设 | 对每个 `P`{.Agda}，`⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda} | 可以检视的判定 |
| 内部排中律 | 对每个 `Q : Ω♯ ℓ`{.Agda}，`Q ∨̃ ¬̃ Q`{.Agda} | 对任何零化目标分情形证明 |
| 稳定性 | 对每个 `Q : Ω♯ ℓ`{.Agda}，`¬̃ ¬̃ Q ⇒̃ Q`{.Agda} | 在 `Ω♯ ℓ`{.Agda} 内部的反证法 |
: 内部排中律可以分情形证明零化目标，但从不交出判定

内部排中律并不给出外部判定 `⟨ Q .fst ⟩ ⊎ ⟨ ¬ Q .fst ⟩`{.Agda}。这个判定是命题，也是稠密的，但一般不是零化命题；若它是零化命题，`byCases`{.Agda} 就会证明它，从而从外部判定 `Q`{.Agda}。
<!--ja-->
本章が区別する三つの原理は、それぞれ異なるものを与える。

| 原理 | 主張 | 与えるもの |
| --- | --- | --- |
| 排中律、仮定しない | 各 `P`{.Agda} について `⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda} | 検査できる判定 |
| 内部排中律 | 各 `Q : Ω♯ ℓ`{.Agda} について `Q ∨̃ ¬̃ Q`{.Agda} | 零化命題であるゴールの場合分けによる証明 |
| 安定性 | 各 `Q : Ω♯ ℓ`{.Agda} について `¬̃ ¬̃ Q ⇒̃ Q`{.Agda} | `Ω♯ ℓ`{.Agda} の内部での背理法 |
: 内部排中律は零化命題のゴールを場合分けで証明するが、判定を手渡すことはない

内部排中律は外部の判定 `⟨ Q .fst ⟩ ⊎ ⟨ ¬ Q .fst ⟩`{.Agda} を与えない。この判定は命題であり稠密でもあるが、一般には零化命題ではない。もし零化命題なら、`byCases`{.Agda} がそれを証明し、外部から `Q`{.Agda} を判定してしまう。
<!--/-->

<!--en-->
## Small codes for propositions

[Ω-resizing]{.term-ref #proposition-universe-resizing} gives the propositions at level `ℓ-suc ℓ`{.Agda} an equivalent copy `Ω`{.Agda} at level `ℓ`{.Agda}. Several chapters of the cumulative hierarchy work with this small copy directly: a set built at level `ℓ`{.Agda} can only be indexed by small types, so a proposition must be coded before it can select members. The encoding and its basic laws are stated here once.
<!--zh-->
## 命题的小编码

[命题宇宙换级]{.term-ref #proposition-universe-resizing}为层级 `ℓ-suc ℓ`{.Agda} 上的命题提供层级 `ℓ`{.Agda} 上的一个等价副本 `Ω`{.Agda}。累积层级的若干章节直接使用这个小副本：在层级 `ℓ`{.Agda} 上构造的集合只能由小类型索引，所以命题必须先编码，才能用来挑选元素。这里把编码及其基本规律一次性陈述清楚。
<!--ja-->
## 命題の小さな符号

[命題宇宙リサイズ]{.term-ref #proposition-universe-resizing}は、レベル `ℓ-suc ℓ`{.Agda} の命題に、レベル `ℓ`{.Agda} にある同値な複製 `Ω`{.Agda} を与える。累積階層のいくつかの章は、この小さな複製を直接使う。レベル `ℓ`{.Agda} で構成する集合は小さな型でしか添字づけられないので、命題は元を選ぶ前に符号化されなければならない。ここで符号化とその基本法則を一度だけ述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Encoding {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`code`{.Agda}) The small type `Ω`{.Agda} is the first component of `Ωr`{.Agda}, and `code`{.Agda} is the forward map of its equivalence with `hProp (ℓ-suc ℓ)`{.Agda}. Because `hProp (ℓ-suc ℓ)`{.Agda} is a set, so is the equivalent type `Ω`{.Agda} (`isSetΩ`{.Agda}).
<!--zh-->
**构造** (`code`{.Agda}) 小类型 `Ω`{.Agda} 是 `Ωr`{.Agda} 的第一分量，`code`{.Agda} 是它与 `hProp (ℓ-suc ℓ)`{.Agda} 之间等价的正向映射。由于 `hProp (ℓ-suc ℓ)`{.Agda} 是集合，与之等价的类型 `Ω`{.Agda} 也是集合 (`isSetΩ`{.Agda})。
<!--ja-->
**構成** (`code`{.Agda}) 小さな型 `Ω`{.Agda} は `Ωr`{.Agda} の第一成分であり、`code`{.Agda} は `hProp (ℓ-suc ℓ)`{.Agda} との同値の順方向の写像である。`hProp (ℓ-suc ℓ)`{.Agda} は集合なので、それと同値な型 `Ω`{.Agda} も集合である (`isSetΩ`{.Agda})。
<!--/-->

```agda
  Ω : Type ℓ
  Ω = Ωr .fst

  code : hProp (ℓ-suc ℓ) → Ω
  code = equivFun (Ωr .snd)

  isSetΩ : isSet Ω
  isSetΩ = isOfHLevelRespectEquiv 2 (Ωr .snd) isSetHProp
```

<!--en-->
**Lemma** (`code-inj`{.Agda}) Equal codes have interchangeable proofs. An equivalence is an embedding, so a path between codes comes back as a path between the propositions, along which a proof is transported.
<!--zh-->
**引理** (`code-inj`{.Agda}) 编码相等的命题，其证明可以互换。等价是嵌入，所以编码之间的路径可以取回为命题之间的路径，再沿它搬运证明。
<!--ja-->
**補題** (`code-inj`{.Agda}) 符号が等しい命題の証明は互いに移し合える。同値は埋め込みなので、符号の間の道は命題の間の道として取り戻され、それに沿って証明を輸送できる。
<!--/-->

```agda
  code-inj : (Q R : hProp (ℓ-suc ℓ)) → code Q ≡ code R → ⟨ Q ⟩ → ⟨ R ⟩
  code-inj Q R q = subst ⟨_⟩ (invEq (congEquiv (Ωr .snd)) q)
```

<!--en-->
**Construction** (`decode`{.Agda}) A code is read back as a proposition at level `ℓ`{.Agda} by asking whether it equals the code of truth; this is a proposition because `Ω`{.Agda} is a set. Reading back a code recovers the original proposition up to logical equivalence: `decode-code→`{.Agda} is `code-inj`{.Agda} from truth, and `decode-code←`{.Agda} identifies an inhabited proposition with truth by propositional extensionality.
<!--zh-->
**构造** (`decode`{.Agda}) 把一个编码读回为层级 `ℓ`{.Agda} 上的命题，办法是问它是否等于真的编码；由于 `Ω`{.Agda} 是集合，这是一个命题。读回编码得到的命题与原命题逻辑等价：`decode-code→`{.Agda} 是从真出发的 `code-inj`{.Agda}，`decode-code←`{.Agda} 则用命题外延性把有证明的命题等同于真。
<!--ja-->
**構成** (`decode`{.Agda}) 符号がレベル `ℓ`{.Agda} の命題として読み戻されるのは、それが真の符号に等しいかを問うことによる。`Ω`{.Agda} は集合なので、これは命題である。符号を読み戻すと、もとの命題が論理的同値を除いて回復する。`decode-code→`{.Agda} は真から出発する `code-inj`{.Agda} であり、`decode-code←`{.Agda} は命題外延性によって証明をもつ命題を真と同一視する。
<!--/-->

```agda
  decode : Ω → hProp ℓ
  decode c = (code ⊤ ≡ c) , isSetΩ _ _

  decode-code→ : (Q : hProp (ℓ-suc ℓ)) → ⟨ decode (code Q) ⟩ → ⟨ Q ⟩
  decode-code→ Q q = code-inj ⊤ Q q tt*

  decode-code← : (Q : hProp (ℓ-suc ℓ)) → ⟨ Q ⟩ → ⟨ decode (code Q) ⟩
  decode-code← Q x = cong code (⇔toPath (λ _ → x) (λ _ → tt*))
```

</div>
</details>

<!--en-->
## Recap

Case distinction on any proposition produces data in a sheaf (`caseSheaf`{.Agda}), and the universe of sheaves is a sheaf (`isSheaf𝔅`{.Agda}), so types and structures can be defined by cases as well. Under propositional resizing, null and stable propositions coincide (`null→stable`{.Agda}, `stable↔null`{.Agda}), a dense truncated existential gives the sheaf existential (`¬¬→∥∥♯`{.Agda}), excluded middle holds in the sheaf existential (`excluded-middle`{.Agda}, `byCases`{.Agda}), and a unique element of a sheaf can be extracted (`extract`{.Agda}). Under Ω-resizing, every truth value in `Ω♯ ℓ`{.Agda} satisfies internal excluded middle and double-negation elimination (`internal-excluded-middle`{.Agda}, `internal-double-negation`{.Agda}). Thus a case distinction on an undecided proposition produces data whenever the target is a sheaf, and propositional resizing makes the logic of null propositions classical without any external decision. The module `Encoding`{.Agda} gives propositions small codes (`code`{.Agda}, `decode`{.Agda}) for the chapters that index sets by them.
<!--zh-->
## 小结

对任意命题分情形都能在层中产生数据 (`caseSheaf`{.Agda})，而层宇宙是层 (`isSheaf𝔅`{.Agda})，所以类型与结构也可以按情形定义。在命题换级之下，零化命题与稳定命题一致 (`null→stable`{.Agda}、`stable↔null`{.Agda})，稠密的截断存在给出层化存在量化 (`¬¬→∥∥♯`{.Agda})，排中律在层化存在量化中成立 (`excluded-middle`{.Agda}、`byCases`{.Agda})，层中的唯一元素可以被取出 (`extract`{.Agda})。在命题宇宙换级之下，`Ω♯ ℓ`{.Agda} 中的每个真值都满足内部排中律与双重否定消去 (`internal-excluded-middle`{.Agda}、`internal-double-negation`{.Agda})。因此，只要目标是层，对未被判定的命题分情形就能产生数据；命题换级使零化命题的逻辑成为经典逻辑，而无需任何外部判定。模块 `Encoding`{.Agda} 为命题提供小编码 (`code`{.Agda}、`decode`{.Agda})，供以命题索引集合的章节使用。
<!--ja-->
## まとめ

任意の命題についての場合分けは層の中にデータを作り (`caseSheaf`{.Agda})、層の宇宙は層である (`isSheaf𝔅`{.Agda}) ので、型や構造も場合分けで定義できる。命題リサイズのもとでは、零化命題と安定な命題は一致し (`null→stable`{.Agda}、`stable↔null`{.Agda})、稠密な切り詰めた存在は層化存在量化を与え (`¬¬→∥∥♯`{.Agda})、排中律は層化存在量化の中で成り立ち (`excluded-middle`{.Agda}、`byCases`{.Agda})、層の一意な元を取り出せる (`extract`{.Agda})。命題宇宙リサイズのもとでは、`Ω♯ ℓ`{.Agda} のすべての真理値が内部排中律と二重否定除去を満たす (`internal-excluded-middle`{.Agda}、`internal-double-negation`{.Agda})。したがって、行き先が層であれば、判定されていない命題についての場合分けはデータを作り、命題リサイズは外部の判定なしに零化命題の論理を古典的にする。モジュール `Encoding`{.Agda} は、命題で集合を添字づける章のために、命題に小さな符号 (`code`{.Agda}、`decode`{.Agda}) を与える。
<!--/-->
