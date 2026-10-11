```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module Base.InternalLEM where
```

<!--en-->
# Internal excluded middle
<!--zh-->
# 内部排中律
<!--ja-->
# 内部排中律
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isSheaf; glueSheaf; glueSheaf-β; sepSheaf
        ; isSetHProp♯; isSheafHProp♯; null⊤; null⊥; null¬
        ; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; squash♯; irrefutable♯; rec♯; map♯; null∥∥♯
        ; decProp; irrefutableDec; Ω♯⁺; Ω♯; ⟨_⟩♯; Ω♯≡; module Connectives )
```

<!--en-->
Excluded middle would decide every proposition from outside, and the choice principles of classical set theory already imply it (Diaconescu's theorem), so this book assumes neither. Classical reasoning is recovered inside instead: within the logic of null propositions, a proposition either holds or is refuted, although nothing outside that logic learns which. This chapter shows that when a proposition is tested at its own level, this costs nothing. We show that an irrefutable existence then holds in the sheaf existential, that every small truth value satisfies [internal excluded middle]{.term-ref #internal-excluded-middle}, and that the small truth values are exactly the sheafified Booleans. We then measure the size of propositions and types, and show that a proposition at a higher level is decided for free as soon as it has a [small copy]{.term-intro #small-copy}. The preceding chapter leaves two questions:

- A case distinction on an undecided proposition produces data in a sheaf. Can it also prove a null goal?
- Which classical principles hold among the small truth values `Ω♯ ℓ`{.Agda}, with no assumption, and which propositions at a higher level share them?
<!--zh-->
排中律会从外部判定每个命题，而经典集合论中的选择原理已经蕴涵它 (Diaconescu 定理)，所以本书两者都不假设。经典推理改为在内部恢复：在零化命题的逻辑中，一个命题要么成立、要么被反驳，只是这个逻辑之外的任何东西都不知道是哪一种。本章说明，当命题在自身的等级上接受检验时，这一切不需要任何代价。我们证明，这时不可反驳的存在在层化存在量化中成立，每个小真值都满足[内部排中律]{.term-ref #internal-excluded-middle}，并且小真值恰好就是层化的布尔值。随后我们度量命题与类型的尺寸，并说明更高等级的命题只要有[小副本]{.term-intro #small-copy}，也可以免费判定。上一章留下两个问题：

- 对未被判定的命题分情形，能在[层]{.term-ref #sheaf}中产生数据。它能否也证明零化的目标？
- 不加任何假设，小真值 `Ω♯ ℓ`{.Agda} 之间有哪些经典原理成立？更高等级上的哪些命题也享有它们？
<!--ja-->
排中律は外部からすべての命題を判定するものであり、古典集合論の選択原理はすでにそれを含意する (Diaconescu の定理)。そのため本書はどちらも仮定しない。古典的推論は代わりに内部で回復される。零化命題の論理の中では、命題は成り立つか反駁されるかのどちらかであるが、その論理の外にあるものはどちらであるかを知らない。本章は、命題が自分自身のレベルで検査されるとき、これに何の代価も要らないことを示す。そのとき反論不能な存在が層化存在量化の中で成り立つこと、すべての小さな真理値が[内部排中律]{.term-ref #internal-excluded-middle}を満たすこと、小さな真理値がちょうど層化したブール値であることを示す。続いて命題と型の大きさを測り、より高いレベルの命題も、[小さな複製]{.term-intro #small-copy}をもちさえすれば無償で判定できることを示す。前章から二つの問いが残っている。

- 判定されていない命題についての場合分けは、層の中にデータを作る。零化命題であるゴールも証明できるか。
- 仮定なしに、小さな真理値 `Ω♯ ℓ`{.Agda} の間でどの古典的原理が成り立つか。より高いレベルのどの命題がそれを共有するか。
<!--/-->

<!--en-->
## Irrefutable existence at a single level

The preceding chapter showed, at every level, that a sheaf existential makes the truncated existential irrefutable. The converse needs a test at the right level. The sheaf existential `∥ X ∥♯[ ℓ₀ ]`{.Agda} glues only along irrefutable propositions at level `ℓ₀`{.Agda}. When `X`{.Agda} lies at that same level, the truncation `∥ X ∥ₚ`{.Agda} is itself such a proposition, and it can serve as its own test.

**Lemma** (`¬¬→∥∥♯₀`{.Agda}) For a type `X`{.Agda} at level `ℓ`{.Agda}, an irrefutable truncated existential gives the sheaf existential at level `ℓ`{.Agda}. Glue along the irrefutable proposition `∥ X ∥ₚ`{.Agda} itself: under a proof of it, `rec₁`{.Agda} turns the truncated witness into a sheaf existential, since the target is a proposition.
<!--zh-->
## 同一等级上的不可反驳存在

上一章证明了，在任何等级上，层化存在量化都使截断的存在成为不可反驳命题。反方向需要一个处在恰当等级上的检验。层化存在量化 `∥ X ∥♯[ ℓ₀ ]`{.Agda} 只能沿等级 `ℓ₀`{.Agda} 上的不可反驳命题粘合。当 `X`{.Agda} 恰好位于这个等级时，截断 `∥ X ∥ₚ`{.Agda} 本身就是这样的命题，它可以充当自己的检验。

**引理** (`¬¬→∥∥♯₀`{.Agda}) 对等级 `ℓ`{.Agda} 上的类型 `X`{.Agda}，不可反驳的截断存在给出等级 `ℓ`{.Agda} 上的层化存在量化。沿不可反驳命题 `∥ X ∥ₚ`{.Agda} 本身粘合：在它的证明之下，由于目标是命题，`rec₁`{.Agda} 把截断的见证变成层化存在量化。
<!--ja-->
## 同じレベルでの反論不能な存在

前章では、どのレベルでも、層化存在量化が切り詰めた存在を反論不能にすることを示した。逆向きには、適切なレベルにある検査が要る。層化存在量化 `∥ X ∥♯[ ℓ₀ ]`{.Agda} は、レベル `ℓ₀`{.Agda} の反論不能な命題に沿ってしか貼り合わせられない。`X`{.Agda} がちょうどそのレベルにあるとき、切り詰め `∥ X ∥ₚ`{.Agda} 自身がそのような命題であり、自分自身の検査になれる。

**補題** (`¬¬→∥∥♯₀`{.Agda}) レベル `ℓ`{.Agda} の型 `X`{.Agda} について、反論不能な切り詰めた存在は、レベル `ℓ`{.Agda} の層化存在量化を与える。反論不能な命題 `∥ X ∥ₚ`{.Agda} そのものに沿って貼り合わせればよい。その証明のもとでは、終域が命題なので、`rec₁`{.Agda} が切り詰めた証人を層化存在量化に変える。
<!--/-->

```agda
¬¬→∥∥♯₀ : ∀ {ℓ} {X : Type ℓ} → isIrrefutable ∥ X ∥ₚ → ∥ X ∥♯[ ℓ ]
¬¬→∥∥♯₀ {X = X} nnx = irrefutable♯ ∥ X ∥ₚ nnx (rec₁ squash♯ ∣_∣♯)
```

<!--en-->
Together with the preceding chapter's direction, the sheaf existential at the level of `X`{.Agda} is exactly the double negation of `∥ X ∥ₚ`{.Agda}: at a single level, holding in the sheaf sense and being irrefutable are the same.
<!--zh-->
结合上一章的那个方向，在 `X`{.Agda} 所在等级上的层化存在量化恰好就是 `∥ X ∥ₚ`{.Agda} 的双重否定：在同一个等级上，层化地成立与不可反驳是一回事。
<!--ja-->
前章の向きと合わせると、`X`{.Agda} のレベルでの層化存在量化は、ちょうど `∥ X ∥ₚ`{.Agda} の二重否定である。同じレベルでは、層の意味で成り立つことと反論不能であることは同じである。
<!--/-->

<!--en-->
## Excluded middle inside the sheaf

A proposition `P`{.Agda} and its negation are mutually exclusive, and their sum `decProp P`{.Agda} is irrefutable (`irrefutableDec`{.Agda}). By the lemma above, an irrefutable proposition holds in the sheaf existential as soon as it is tested at its own level. Inside the logic of null propositions, this is excluded middle.

**Definition** (`LEM♯`{.Agda}) [Internal excluded middle]{.term-intro #internal-excluded-middle} at level `ℓ`{.Agda} says that every small truth value `Q : Ω♯ ℓ`{.Agda} satisfies `Q ∨̃ ¬̃ Q`{.Agda}. The connectives are those of `Connectives`{.Agda} with both levels at `ℓ`{.Agda}; the disjunction is a sheaf existential and lies one level up.
<!--zh-->
## 层内的排中律

命题 `P`{.Agda} 与它的否定互相排斥，它们的和 `decProp P`{.Agda} 是不可反驳的 (`irrefutableDec`{.Agda})。由上面的引理，不可反驳的命题只要在自身的等级上接受检验，就在层化存在量化中成立。在零化命题的逻辑内部，这就是排中律。

**定义** (`LEM♯`{.Agda}) 等级 `ℓ`{.Agda} 上的[内部排中律]{.term-intro #internal-excluded-middle}是说：每个小真值 `Q : Ω♯ ℓ`{.Agda} 都满足 `Q ∨̃ ¬̃ Q`{.Agda}。这里的联结词取自两个等级都为 `ℓ`{.Agda} 的 `Connectives`{.Agda}；析取是层化存在量化，位于高一级。
<!--ja-->
## 層の内側の排中律

命題 `P`{.Agda} とその否定は互いに排反であり、それらの直和 `decProp P`{.Agda} は反論不能である (`irrefutableDec`{.Agda})。上の補題により、反論不能な命題は、自分自身のレベルで検査されれば層化存在量化の中で成り立つ。零化命題の論理の内部では、これが排中律である。

**定義** (`LEM♯`{.Agda}) レベル `ℓ`{.Agda} の[内部排中律]{.term-intro #internal-excluded-middle}とは、すべての小さな真理値 `Q : Ω♯ ℓ`{.Agda} が `Q ∨̃ ¬̃ Q`{.Agda} を満たすことである。結合子は、二つのレベルをともに `ℓ`{.Agda} とした `Connectives`{.Agda} のものである。選言は層化存在量化であり、一つ上のレベルにある。
<!--/-->

```agda
LEM♯ : (ℓ : Level) → Type (ℓ-suc ℓ)
LEM♯ ℓ = (Q : Ω♯ ℓ) → ⟨ Q ∨̃ ¬̃ Q ⟩♯
  where open Connectives {ℓ} {ℓ}
```

<!--en-->
**Theorem** (`excluded-middle₀`{.Agda}) Internal excluded middle holds at every level, with no assumption. Glue along the irrefutable decision `decProp`{.Agda} of the underlying proposition: under a decision, the disjunction has a witness. In the right branch, a refutation of `Q`{.Agda} into the empty type becomes the refutation that `¬̃ Q`{.Agda} asks for, whose target is falsity.
<!--zh-->
**定理** (`excluded-middle₀`{.Agda}) 内部排中律在每个等级上都无需任何假设地成立。沿底层命题的不可反驳的判定 `decProp`{.Agda} 粘合：在一个判定之下，析取有见证。在右分支中，`Q`{.Agda} 到空类型的反驳变成 `¬̃ Q`{.Agda} 所要求的、以假为目标的反驳。
<!--ja-->
**定理** (`excluded-middle₀`{.Agda}) 内部排中律は、どのレベルでも仮定なしに成り立つ。基礎となる命題の反論不能な判定 `decProp`{.Agda} に沿って貼り合わせればよい。判定のもとでは、選言は証人をもつ。右の分岐では、空型への `Q`{.Agda} の反駁を、`¬̃ Q`{.Agda} が求める偽への反駁に変える。
<!--/-->

```agda
excluded-middle₀ : ∀ {ℓ} → LEM♯ ℓ
excluded-middle₀ Q = irrefutable♯ (decProp (Q .fst)) (irrefutableDec (Q .fst))
  λ d → ∣ ⊎-rec inl (λ nq → inr λ q → ⊥₀-rec (nq q)) d ∣♯
```

<!--en-->
The decision is used through elimination: a null goal can be proved by cases. Here the proposition may be any proposition at the level of the tests, not only a null one.

**Lemma** (`byCases₀`{.Agda}) A null goal `Z`{.Agda} can be proved by cases on any proposition `Q`{.Agda} at level `ℓ`{.Agda}. The nullness of `Z`{.Agda} applies directly to the irrefutable decision of `Q`{.Agda}, and `⊎-rec`{.Agda} combines the two branches into a map from that decision into `Z`{.Agda}.
<!--zh-->
判定通过消去来使用：零化的目标可以分情形来证明。这里的命题可以是检验所在等级上的任意命题，不必是零化命题。

**引理** (`byCases₀`{.Agda}) 零化的目标 `Z`{.Agda} 可以对等级 `ℓ`{.Agda} 上的任意命题 `Q`{.Agda} 分情形来证明。把 `Z`{.Agda} 的零化性直接作用于 `Q`{.Agda} 的不可反驳的判定，`⊎-rec`{.Agda} 则把两个分支合成为从这个判定到 `Z`{.Agda} 的映射。
<!--ja-->
判定は除去を通して使われる。零化命題であるゴールは場合分けで証明できる。ここでの命題は、零化命題に限らず、検査のレベルの任意の命題でよい。

**補題** (`byCases₀`{.Agda}) 零化命題であるゴール `Z`{.Agda} は、レベル `ℓ`{.Agda} の任意の命題 `Q`{.Agda} についての場合分けで証明できる。`Z`{.Agda} の零化性を `Q`{.Agda} の反論不能な判定にそのまま適用し、`⊎-rec`{.Agda} が二つの分岐をその判定から `Z`{.Agda} への写像にまとめる。
<!--/-->

```agda
byCases₀ : ∀ {ℓ ℓ'} (Q : hProp ℓ) (Z : hProp ℓ') → isNull ℓ Z
         → (⟨ Q ⟩ → ⟨ Z ⟩) → (⟨ ¬ Q ⟩ → ⟨ Z ⟩) → ⟨ Z ⟩
byCases₀ Q Z nZ f g = nZ (decProp Q) (irrefutableDec Q) (⊎-rec f g)
```

<!--en-->
External and internal excluded middle supply different things.

| Principle | Statement | Supplies |
| --- | --- | --- |
| excluded middle, not assumed | `⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda} for every `P`{.Agda} | a decision that can be inspected |
| internal excluded middle | `Q ∨̃ ¬̃ Q`{.Agda} for every `Q : Ω♯ ℓ`{.Agda} | proof by cases of any null goal |
: Internal excluded middle proves null goals by cases but never hands out a decision

Internal excluded middle does not yield the external decision `⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda}. That decision is a proposition, and it is irrefutable, but it is not null in general; if it were, `byCases₀`{.Agda} would prove it and decide `P`{.Agda} from outside.
<!--zh-->
外部排中律与内部排中律提供的东西不同。

| 原理 | 陈述 | 提供 |
| --- | --- | --- |
| 排中律，不假设 | 对每个 `P`{.Agda}，`⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda} | 可以检视的判定 |
| 内部排中律 | 对每个 `Q : Ω♯ ℓ`{.Agda}，`Q ∨̃ ¬̃ Q`{.Agda} | 对任何零化目标分情形证明 |
: 内部排中律可以分情形证明零化目标，但从不交出判定

内部排中律并不给出外部判定 `⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda}。这个判定是命题，也是不可反驳的，但一般不是零化命题；若它是零化命题，`byCases₀`{.Agda} 就会证明它，从而从外部判定 `P`{.Agda}。
<!--ja-->
外部の排中律と内部排中律は、それぞれ異なるものを与える。

| 原理 | 主張 | 与えるもの |
| --- | --- | --- |
| 排中律、仮定しない | 各 `P`{.Agda} について `⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda} | 検査できる判定 |
| 内部排中律 | 各 `Q : Ω♯ ℓ`{.Agda} について `Q ∨̃ ¬̃ Q`{.Agda} | 零化命題であるゴールの場合分けによる証明 |
: 内部排中律は零化命題のゴールを場合分けで証明するが、判定を手渡すことはない

内部排中律は外部の判定 `⟨ P ⟩ ⊎ ⟨ ¬ P ⟩`{.Agda} を与えない。この判定は命題であり反論不能でもあるが、一般には零化命題ではない。もし零化命題なら、`byCases₀`{.Agda} がそれを証明し、外部から `P`{.Agda} を判定してしまう。
<!--/-->

<!--en-->
## The sheafified Booleans

Internal excluded middle says that each small truth value is, inside the sheaf existential, true or false. The same picture can be drawn as a type. Take the two Booleans, true and false, and add the values glued from them along irrefutable hypotheses: the result is `Ω♯ ℓ`{.Agda}. These sheafified Booleans are presented as a higher inductive type whose constructors glue along irrefutable propositions, like the sheaf existential of the preceding chapter.

**Definition** (`Bool♯`{.Agda}) The sheafified Booleans `Bool♯ ℓ`{.Agda} for the irrefutable propositions at level `ℓ`{.Agda} are generated by the two points `true♯`{.Agda} and `false♯`{.Agda} and by gluing a family over an irrefutable `⟨ P ⟩`{.Agda}. A glued value is a Boolean known only under the hypothesis `P`{.Agda}, for example the one chosen by deciding whether a proposition holds or is refuted.
<!--zh-->
## 层化的布尔值

内部排中律说，每个小真值在层化存在量化之中非真即假。同样的图景可以画成一个类型。取两个布尔值真与假，再添入沿不可反驳的假设由它们粘合而得的值，结果就是 `Ω♯ ℓ`{.Agda}。这些层化的布尔值被呈现为一个高阶归纳类型，与上一章的层化存在量化一样，它的构造子沿不可反驳命题粘合。

**定义** (`Bool♯`{.Agda}) 相对于等级 `ℓ`{.Agda} 上不可反驳命题的层化的布尔类型 `Bool♯ ℓ`{.Agda}，由两个点 `true♯`{.Agda} 与 `false♯`{.Agda} 以及对不可反驳的 `⟨ P ⟩`{.Agda} 上的族的粘合生成。粘合而得的值是只在假设 `P`{.Agda} 之下才知道的布尔值，例如通过判定某个命题成立还是被反驳而选出的那个值。
<!--ja-->
## 層化したブール値

内部排中律は、各小さな真理値が層化存在量化の中で真か偽かのどちらかであることを述べる。同じ描像は型としても描ける。二つのブール値である真と偽をとり、反論不能な仮定に沿ってそれらから貼り合わされる値を付け加えると、その結果が `Ω♯ ℓ`{.Agda} である。この層化したブール値は高階帰納型として提示する。前章の層化存在量化と同じく、その構成子は反論不能な命題に沿って貼り合わせる。

**定義** (`Bool♯`{.Agda}) レベル `ℓ`{.Agda} の反論不能な命題に関する層化したブール型 `Bool♯ ℓ`{.Agda} は、二つの点 `true♯`{.Agda} と `false♯`{.Agda}、および反論不能な `⟨ P ⟩`{.Agda} 上の族の貼り合わせによって生成される。貼り合わせた値は、仮定 `P`{.Agda} のもとでだけ分かるブール値である。たとえば、ある命題が成り立つか反駁されるかを判定して選ばれる値がそれにあたる。
<!--/-->

```agda
data Bool♯ (ℓ : Level) : Type (ℓ-suc ℓ) where
  true♯ false♯ : Bool♯ ℓ
  glue   : (P : hProp ℓ) → isIrrefutable P → (⟨ P ⟩ → Bool♯ ℓ) → Bool♯ ℓ
```

<!--en-->
Three path constructors impose the laws of a sheaf: `glue-β`{.Agda} makes a glued element agree with each member of its family, `sep`{.Agda} identifies two elements that are equal under an irrefutable hypothesis, and `trunc`{.Agda} truncates the type to a set.
<!--zh-->
三个路径构造子施加[层]{.term-ref #sheaf}的规律：`glue-β`{.Agda} 使粘合的元素与其族的每个成员一致，`sep`{.Agda} 把在不可反驳的假设下相等的两个元素等同起来，`trunc`{.Agda} 把类型截断为集合。
<!--ja-->
三つのパス構成子が層の法則を課す。`glue-β`{.Agda} は貼り合わせた元をその族の各成員と一致させ、`sep`{.Agda} は反論不能な仮定のもとで等しい二つの元を同一視し、`trunc`{.Agda} は型を集合へ切り詰める。
<!--/-->

```agda
  glue-β : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → Bool♯ ℓ) (p : ⟨ P ⟩) → glue P d h ≡ h p
  sep    : (P : hProp ℓ) → isIrrefutable P → (x y : Bool♯ ℓ) → (⟨ P ⟩ → x ≡ y) → x ≡ y
  trunc  : isSet (Bool♯ ℓ)
```

<!--en-->
The constructor `glue`{.Agda} quantifies over `hProp ℓ`{.Agda}, which lives at level `ℓ-suc ℓ`{.Agda}. So `Bool♯ ℓ`{.Agda} lies at level `ℓ-suc ℓ`{.Agda}, although the Booleans themselves are small.

**Construction** (`Bool♯-rec`{.Agda}) Two points `t`{.Agda} and `f`{.Agda} of a set `Y`{.Agda} that is a sheaf determine a map from `Bool♯ ℓ`{.Agda} to `Y`{.Agda}: `true♯`{.Agda} and `false♯`{.Agda} go to `t`{.Agda} and `f`{.Agda}, gluing and separation go to `glueSheaf`{.Agda} and `sepSheaf`{.Agda} of `Y`{.Agda}, and the truncation to the set structure of `Y`{.Agda}. Its law `Bool♯-rec-glue`{.Agda} at a glued element is `glueSheaf-β`{.Agda}.
<!--zh-->
构造子 `glue`{.Agda} 量化 `hProp ℓ`{.Agda}，而后者位于等级 `ℓ-suc ℓ`{.Agda}。所以尽管布尔值本身是小的，`Bool♯ ℓ`{.Agda} 却位于等级 `ℓ-suc ℓ`{.Agda}。

**构造** (`Bool♯-rec`{.Agda}) 一个本身是[层]{.term-ref #sheaf}的集合 `Y`{.Agda} 中的两个点 `t`{.Agda} 与 `f`{.Agda} 决定一个从 `Bool♯ ℓ`{.Agda} 到 `Y`{.Agda} 的映射：`true♯`{.Agda} 与 `false♯`{.Agda} 分别送到 `t`{.Agda} 与 `f`{.Agda}，粘合与分离分别送到 `Y`{.Agda} 的 `glueSheaf`{.Agda} 与 `sepSheaf`{.Agda}，截断送到 `Y`{.Agda} 的集合结构。它在粘合元素处的规律 `Bool♯-rec-glue`{.Agda} 就是 `glueSheaf-β`{.Agda}。
<!--ja-->
構成子 `glue`{.Agda} は `hProp ℓ`{.Agda} を量化し、これはレベル `ℓ-suc ℓ`{.Agda} にある。したがってブール値そのものは小さいにもかかわらず、`Bool♯ ℓ`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} にある。

**構成** (`Bool♯-rec`{.Agda}) 層である集合 `Y`{.Agda} の二つの点 `t`{.Agda} と `f`{.Agda} は、`Bool♯ ℓ`{.Agda} から `Y`{.Agda} への写像を定める。`true♯`{.Agda} と `false♯`{.Agda} はそれぞれ `t`{.Agda} と `f`{.Agda} へ、貼り合わせと分離は `Y`{.Agda} の `glueSheaf`{.Agda} と `sepSheaf`{.Agda} へ、切り詰めは `Y`{.Agda} の集合の構造へ送られる。貼り合わせた元での法則 `Bool♯-rec-glue`{.Agda} は `glueSheaf-β`{.Agda} である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ ℓy} {Y : Type ℓy} (setY : isSet Y) (sY : isSheaf ℓ Y) (t f : Y) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Bool♯-rec : Bool♯ ℓ → Y
  Bool♯-rec true♯ = t
  Bool♯-rec false♯ = f
  Bool♯-rec (glue P d h) = glueSheaf sY P d (λ p → Bool♯-rec (h p))
```

<!--en-->
The path constructors go to the corresponding laws of the sheaf `Y`{.Agda}, and the truncation goes to the set structure `setY`{.Agda}.
<!--zh-->
路径构造子送到[层]{.term-ref #sheaf} `Y`{.Agda} 的对应规律，截断送到集合结构 `setY`{.Agda}。
<!--ja-->
パスの構成子は層 `Y`{.Agda} の対応する法則へ、切り詰めは集合の構造 `setY`{.Agda} へ送られる。
<!--/-->

```agda
  Bool♯-rec (glue-β P d h p i) = glueSheaf-β sY P d (λ p → Bool♯-rec (h p)) p i
  Bool♯-rec (sep P d x y k i) = sepSheaf sY P d (Bool♯-rec x) (Bool♯-rec y) (λ p j → Bool♯-rec (k p j)) i
  Bool♯-rec (trunc x y p q i j) = setY (Bool♯-rec x) (Bool♯-rec y) (cong Bool♯-rec p) (cong Bool♯-rec q) i j
```

<!--en-->
At a glued element the law is the gluing law of `Y`{.Agda}.
<!--zh-->
在粘合元素处，规律就是 `Y`{.Agda} 的粘合律。
<!--ja-->
貼り合わせた元での法則は、`Y`{.Agda} の貼り合わせ則である。
<!--/-->

```agda
  Bool♯-rec-glue : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → Bool♯ ℓ) (p : ⟨ P ⟩)
                 → Bool♯-rec (glue P d h) ≡ Bool♯-rec (h p)
  Bool♯-rec-glue P d h p = glueSheaf-β sY P d (λ p → Bool♯-rec (h p)) p
```

</div>
</details>

<!--en-->
**Lemma** (`Bool♯-elimProp`{.Agda}) A family of propositions over `Bool♯ ℓ`{.Agda} holds everywhere once it holds at `true♯`{.Agda} and at `false♯`{.Agda} and passes from a family over an irrefutable `⟨ P ⟩`{.Agda} to its gluing. The path constructors need no cases: a family of propositions takes them to dependent paths by `isProp→PathP`{.Agda} and `isProp→SquareP`{.Agda}.
<!--zh-->
**引理** (`Bool♯-elimProp`{.Agda}) `Bool♯ ℓ`{.Agda} 上的命题族，只要在 `true♯`{.Agda} 与 `false♯`{.Agda} 处成立，并且能从不可反驳的 `⟨ P ⟩`{.Agda} 上的族传到它的粘合，就处处成立。路径构造子无需分情形：命题族由 `isProp→PathP`{.Agda} 与 `isProp→SquareP`{.Agda} 把它们送到依值路径。
<!--ja-->
**補題** (`Bool♯-elimProp`{.Agda}) `Bool♯ ℓ`{.Agda} 上の命題の族は、`true♯`{.Agda} と `false♯`{.Agda} で成り立ち、反論不能な `⟨ P ⟩`{.Agda} 上の族からその貼り合わせへ移るならば、至るところで成り立つ。パス構成子に場合分けは要らない。命題の族は `isProp→PathP`{.Agda} と `isProp→SquareP`{.Agda} によってそれらを依存パスに送る。
<!--/-->

```agda
open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
```

<!--en-->
The statement takes a family `Z`{.Agda} of propositions over `Bool♯ ℓ`{.Agda}, cases `t`{.Agda} and `f`{.Agda} for the two points, and a case `g`{.Agda} for gluing.
<!--zh-->
陈述取 `Bool♯ ℓ`{.Agda} 上的一族命题 `Z`{.Agda}，两个点的情形 `t`{.Agda} 与 `f`{.Agda}，以及粘合的情形 `g`{.Agda}。
<!--ja-->
主張は、`Bool♯ ℓ`{.Agda} 上の命題の族 `Z`{.Agda}、二つの点の場合 `t`{.Agda} と `f`{.Agda}、貼り合わせの場合 `g`{.Agda} を取る。
<!--/-->

```agda
Bool♯-elimProp : ∀ {ℓ ℓz} {Z : Bool♯ ℓ → Type ℓz} → ((s : Bool♯ ℓ) → isProp (Z s))
               → Z true♯ → Z false♯
               → ((P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → Bool♯ ℓ)
                  → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h))
               → (s : Bool♯ ℓ) → Z s
```

<!--en-->
The first three constructors use the cases directly: `true♯`{.Agda} and `false♯`{.Agda} use `t`{.Agda} and `f`{.Agda}, and `glue P d h`{.Agda} uses `g`{.Agda} on the recursive results.
<!--zh-->
前三个构造子直接使用这些情形：`true♯`{.Agda} 与 `false♯`{.Agda} 分别用 `t`{.Agda} 与 `f`{.Agda}，`glue P d h`{.Agda} 把 `g`{.Agda} 作用于递归得到的结果。
<!--ja-->
最初の三つの構成子は場合を直接用いる。`true♯`{.Agda} と `false♯`{.Agda} はそれぞれ `t`{.Agda} と `f`{.Agda} を、`glue P d h`{.Agda} は再帰の結果に `g`{.Agda} を用いる。
<!--/-->

```agda
Bool♯-elimProp pZ t f g true♯ = t
Bool♯-elimProp pZ t f g false♯ = f
Bool♯-elimProp pZ t f g (glue P d h) = g P d h (λ p → Bool♯-elimProp pZ t f g (h p))
```

<!--en-->
For `glue-β`{.Agda} and `sep`{.Agda}, `isProp→PathP`{.Agda} supplies the dependent path from the two endpoints.
<!--zh-->
对 `glue-β`{.Agda} 与 `sep`{.Agda}，`isProp→PathP`{.Agda} 由两个端点给出依值路径。
<!--ja-->
`glue-β`{.Agda} と `sep`{.Agda} では、`isProp→PathP`{.Agda} が両端点から依存パスを与える。
<!--/-->

```agda
Bool♯-elimProp pZ t f g (glue-β P d h p i) =
  isProp→PathP (λ i → pZ (glue-β P d h p i))
    (g P d h (λ p → Bool♯-elimProp pZ t f g (h p))) (Bool♯-elimProp pZ t f g (h p)) i
Bool♯-elimProp pZ t f g (sep P d x y k i) =
  isProp→PathP (λ i → pZ (sep P d x y k i)) (Bool♯-elimProp pZ t f g x) (Bool♯-elimProp pZ t f g y) i
```

<!--en-->
For `trunc`{.Agda}, `isProp→SquareP`{.Agda} fills the square from its four sides.
<!--zh-->
对 `trunc`{.Agda}，`isProp→SquareP`{.Agda} 由四条边填满方块。
<!--ja-->
`trunc`{.Agda} では、`isProp→SquareP`{.Agda} が四辺から正方形を埋める。
<!--/-->

```agda
Bool♯-elimProp pZ t f g (trunc x y p q i j) =
  isProp→SquareP (λ i j → pZ (trunc x y p q i j))
    (λ _ → Bool♯-elimProp pZ t f g x) (λ _ → Bool♯-elimProp pZ t f g y)
    (cong (Bool♯-elimProp pZ t f g) p) (cong (Bool♯-elimProp pZ t f g) q) i j
```

<!--en-->
**Theorem** (`Bool♯≃Ω♯`{.Agda}) The sheafified Booleans `Bool♯ ℓ`{.Agda} are equivalent to the small truth values `Ω♯ ℓ`{.Agda}.
<!--zh-->
**定理** (`Bool♯≃Ω♯`{.Agda}) 层化的布尔类型 `Bool♯ ℓ`{.Agda} 等价于小真值 `Ω♯ ℓ`{.Agda}。
<!--ja-->
**定理** (`Bool♯≃Ω♯`{.Agda}) 層化したブール型 `Bool♯ ℓ`{.Agda} は小さな真理値 `Ω♯ ℓ`{.Agda} と同値である。
<!--/-->

```agda
Bool♯≃Ω♯ : ∀ {ℓ} → Bool♯ ℓ ≃ Ω♯ ℓ
```

<!--en-->
**Proof** The forward map `toΩ♯`{.Agda} sends `true♯`{.Agda} to truth and `false♯`{.Agda} to falsity, and `Bool♯-rec`{.Agda} extends it into the sheaf `Ω♯ ℓ`{.Agda}. The inverse `fromΩ♯`{.Agda} glues a truth value `Q`{.Agda} along its irrefutable decision `decProp`{.Agda}: `true♯`{.Agda} where `Q`{.Agda} holds and `false♯`{.Agda} where it is refuted. Going to `Ω♯ ℓ`{.Agda} and back returns `Q`{.Agda}: under a proof of `Q`{.Agda} the glued value computes to truth, and under a refutation to falsity, so the two implications hold under the irrefutable decision and the nullness of each side removes it. Going to `Bool♯ ℓ`{.Agda} and back is proved by `Bool♯-elimProp`{.Agda}. At `true♯`{.Agda} and `false♯`{.Agda}, separation along the decision of truth or of falsity reduces the claim to `glue-β`{.Agda}; at a glued element it follows from the case of each member, again by separation.
<!--zh-->
**证明** 正向映射 `toΩ♯`{.Agda} 把 `true♯`{.Agda} 送到真，把 `false♯`{.Agda} 送到假，再由 `Bool♯-rec`{.Agda} 延拓到[层]{.term-ref #sheaf} `Ω♯ ℓ`{.Agda} 中。逆映射 `fromΩ♯`{.Agda} 沿真值 `Q`{.Agda} 的不可反驳的判定 `decProp`{.Agda} 粘合：`Q`{.Agda} 成立处取 `true♯`{.Agda}，被反驳处取 `false♯`{.Agda}。先到 `Ω♯ ℓ`{.Agda} 再回来得回 `Q`{.Agda}：在 `Q`{.Agda} 的证明之下，粘合的值计算为真，在反驳之下计算为假，所以两个蕴涵在不可反驳的判定之下成立，而两边的零化性去掉这个假设。先到 `Bool♯ ℓ`{.Agda} 再回来由 `Bool♯-elimProp`{.Agda} 证明。在 `true♯`{.Agda} 与 `false♯`{.Agda} 处，沿真或假的判定作分离，把论断化归为 `glue-β`{.Agda}；在粘合元素处，它由每个成员的情形得出，同样借助分离。
<!--ja-->
**証明** 順方向の写像 `toΩ♯`{.Agda} は `true♯`{.Agda} を真に、`false♯`{.Agda} を偽に送り、`Bool♯-rec`{.Agda} がそれを層 `Ω♯ ℓ`{.Agda} へ延長する。逆写像 `fromΩ♯`{.Agda} は真理値 `Q`{.Agda} をその反論不能な判定 `decProp`{.Agda} に沿って貼り合わせる。`Q`{.Agda} が成り立つところでは `true♯`{.Agda}、反駁されるところでは `false♯`{.Agda} をとる。`Ω♯ ℓ`{.Agda} へ行って戻ると `Q`{.Agda} に戻る。`Q`{.Agda} の証明のもとでは貼り合わせた値は真に、反駁のもとでは偽に計算されるので、二つの含意は反論不能な判定のもとで成り立ち、両辺の零化性がその仮定を取り除く。`Bool♯ ℓ`{.Agda} へ行って戻る向きは `Bool♯-elimProp`{.Agda} で証明する。`true♯`{.Agda} と `false♯`{.Agda} では、真または偽の判定に沿った分離が主張を `glue-β`{.Agda} に帰着させる。貼り合わせた元では、各成員の場合から、やはり分離によって従う。
<!--/-->

```agda
Bool♯≃Ω♯ {ℓ} = isoToEquiv (iso toΩ♯ fromΩ♯ to-from from-to)
  where
  sΩ♯ : isSheaf ℓ (Ω♯ ℓ)
  sΩ♯ = isSheafHProp♯ {ℓ} {ℓ}
```

<!--en-->
The forward map `toΩ♯`{.Agda} sends `true♯`{.Agda} to truth and `false♯`{.Agda} to falsity, each with its proof of nullness. `Bool♯-rec`{.Agda} extends these two values into the sheaf `Ω♯ ℓ`{.Agda}.
<!--zh-->
正向映射 `toΩ♯`{.Agda} 把 `true♯`{.Agda} 送到真，把 `false♯`{.Agda} 送到假，各自附上零化性的证明。`Bool♯-rec`{.Agda} 把这两个值延拓到[层]{.term-ref #sheaf} `Ω♯ ℓ`{.Agda} 中。
<!--ja-->
順方向の写像 `toΩ♯`{.Agda} は `true♯`{.Agda} を真に、`false♯`{.Agda} を偽に、それぞれの零化性の証明とともに送る。`Bool♯-rec`{.Agda} がこの二つの値を層 `Ω♯ ℓ`{.Agda} へ延長する。
<!--/-->

```agda
  toΩ♯ : Bool♯ ℓ → Ω♯ ℓ
  toΩ♯ = Bool♯-rec (isSetHProp♯ ℓ ℓ) sΩ♯ (⊤ , null⊤ ℓ) (⊥ , null⊥ ℓ)
```

<!--en-->
To go back, the function `pick`{.Agda} chooses `true♯`{.Agda} when `Q`{.Agda} holds and `false♯`{.Agda} when it is refuted. The map `fromΩ♯`{.Agda} glues these choices along the irrefutable decision `decProp (Q .fst)`{.Agda}.
<!--zh-->
为了返回，函数 `pick`{.Agda} 在 `Q`{.Agda} 成立时取 `true♯`{.Agda}，被反驳时取 `false♯`{.Agda}。映射 `fromΩ♯`{.Agda} 沿不可反驳的判定 `decProp (Q .fst)`{.Agda} 粘合这些选择。
<!--ja-->
戻るために、関数 `pick`{.Agda} は `Q`{.Agda} が成り立つとき `true♯`{.Agda}、反駁されるとき `false♯`{.Agda} を選ぶ。写像 `fromΩ♯`{.Agda} は、反論不能な判定 `decProp (Q .fst)`{.Agda} に沿ってこれらの選択を貼り合わせる。
<!--/-->

```agda
  pick : (Q : Ω♯ ℓ) → ⟨ decProp (Q .fst) ⟩ → Bool♯ ℓ
  pick Q = ⊎-rec (λ _ → true♯) (λ _ → false♯)
  fromΩ♯ : Ω♯ ℓ → Bool♯ ℓ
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
Write `P`{.Agda} for the decision of `T`{.Agda} and `d`{.Agda} for its irrefutability. The gluing law of `Bool♯-rec`{.Agda} gives `β`{.Agda}: under each member `s`{.Agda} of the decision, `toΩ♯ (fromΩ♯ T)`{.Agda} equals `toΩ♯ (pick T s)`{.Agda}.
<!--zh-->
记 `P`{.Agda} 为 `T`{.Agda} 的判定，`d`{.Agda} 为它的不可反驳性。`Bool♯-rec`{.Agda} 的粘合律给出 `β`{.Agda}：在判定的每个成员 `s`{.Agda} 之下，`toΩ♯ (fromΩ♯ T)`{.Agda} 等于 `toΩ♯ (pick T s)`{.Agda}。
<!--ja-->
`P`{.Agda} を `T`{.Agda} の判定、`d`{.Agda} をその反論不能性とする。`Bool♯-rec`{.Agda} の貼り合わせ則が `β`{.Agda} を与える。判定の各成員 `s`{.Agda} のもとで、`toΩ♯ (fromΩ♯ T)`{.Agda} は `toΩ♯ (pick T s)`{.Agda} に等しい。
<!--/-->

```agda
    P = decProp (T .fst)
    d = irrefutableDec (T .fst)
    β : (s : ⟨ P ⟩) → toΩ♯ (fromΩ♯ T) ≡ toΩ♯ (pick T s)
    β = Bool♯-rec-glue (isSetHProp♯ ℓ ℓ) sΩ♯ (⊤ , null⊤ ℓ) (⊥ , null⊥ ℓ) P d (pick T)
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
The round trip through `Bool♯ ℓ`{.Agda} is a proposition, so `Bool♯-elimProp`{.Agda} proves it, with cases `trueCase`{.Agda} and `falseCase`{.Agda} for the two points and a case `glueCase`{.Agda} for gluing.
<!--zh-->
经过 `Bool♯ ℓ`{.Agda} 的往返是命题，所以 `Bool♯-elimProp`{.Agda} 证明它，其中两个点的情形是 `trueCase`{.Agda} 与 `falseCase`{.Agda}，粘合的情形是 `glueCase`{.Agda}。
<!--ja-->
`Bool♯ ℓ`{.Agda} を通る往復は命題なので、`Bool♯-elimProp`{.Agda} で証明する。二つの点の場合が `trueCase`{.Agda} と `falseCase`{.Agda}、貼り合わせの場合が `glueCase`{.Agda} である。
<!--/-->

```agda
  from-to : (b : Bool♯ ℓ) → fromΩ♯ (toΩ♯ b) ≡ b
  from-to = Bool♯-elimProp (λ b → trunc _ b) trueCase falseCase glueCase
    where
```

<!--en-->
At `true♯`{.Agda}, separation along the decision of truth reduces the claim to the gluing law `glue-β`{.Agda}.
<!--zh-->
在 `true♯`{.Agda} 处，沿真的判定作分离，把论断化归为粘合律 `glue-β`{.Agda}。
<!--ja-->
`true♯`{.Agda} では、真の判定に沿った分離が主張を貼り合わせ則 `glue-β`{.Agda} に帰着させる。
<!--/-->

```agda
    trueCase : fromΩ♯ (toΩ♯ true♯) ≡ true♯
    trueCase = sep P d _ _ k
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
      k : ⟨ P ⟩ → fromΩ♯ (toΩ♯ true♯) ≡ true♯
      k (inl t) = glue-β P d (pick (toΩ♯ true♯)) (inl t)
      k (inr n) = ⊥₀-rec (n tt*)
```

<!--en-->
At `false♯`{.Agda}, the same argument runs with the decision of falsity.
<!--zh-->
在 `false♯`{.Agda} 处，同样的论证以假的判定进行。
<!--ja-->
`false♯`{.Agda} では、同じ議論が偽の判定で進む。
<!--/-->

```agda
    falseCase : fromΩ♯ (toΩ♯ false♯) ≡ false♯
    falseCase = sep P d _ _ k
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
      k : ⟨ P ⟩ → fromΩ♯ (toΩ♯ false♯) ≡ false♯
      k (inl t) = ⊥*-rec t
      k (inr n) = glue-β P d (pick (toΩ♯ false♯)) (inr n)
```

<!--en-->
At a glued element, the induction hypothesis `ih`{.Agda} handles each member. Separation along the irrefutable `P`{.Agda} reduces the claim to one equation per proof `p`{.Agda}, assembled from the gluing law of `Bool♯-rec`{.Agda}, then `ih p`{.Agda}, then the inverse of `glue-β`{.Agda}.
<!--zh-->
在粘合元素处，归纳假设 `ih`{.Agda} 处理每个成员。沿不可反驳的 `P`{.Agda} 作分离，把论断化归为每个证明 `p`{.Agda} 下的一个等式，它依次由 `Bool♯-rec`{.Agda} 的粘合律、`ih p`{.Agda} 以及 `glue-β`{.Agda} 的逆拼成。
<!--ja-->
貼り合わせた元では、帰納法の仮定 `ih`{.Agda} が各成員を処理する。反論不能な `P`{.Agda} に沿った分離が、主張を各証明 `p`{.Agda} のもとでの一つの等式に帰着させ、それは `Bool♯-rec`{.Agda} の貼り合わせ則、`ih p`{.Agda}、`glue-β`{.Agda} の逆を順に連ねたものである。
<!--/-->

```agda
    glueCase : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → Bool♯ ℓ)
             → ((p : ⟨ P ⟩) → fromΩ♯ (toΩ♯ (h p)) ≡ h p)
             → fromΩ♯ (toΩ♯ (glue P d h)) ≡ glue P d h
    glueCase P d h ih = sep P d _ _ λ p →
      cong fromΩ♯ (Bool♯-rec-glue (isSetHProp♯ ℓ ℓ) sΩ♯ (⊤ , null⊤ ℓ) (⊥ , null⊥ ℓ) P d h p) ∙ ih p ∙ sym (glue-β P d h p)
```

<!--en-->
So the small truth values are the sheafified Booleans, and internal excluded middle is the statement that each of them is true or false inside the sheaf existential. In the language of topos theory, the null propositions are the propositions that are sheaves for the double-negation topology, and their logic is that of the subtopos of double-negation sheaves. That subtopos is Boolean, and in a Boolean topos the subobject classifier is the coproduct 1 + 1. Here the classifier is `Bool♯ ℓ`{.Agda}, the sheafification of the two-element type, which is `Ω♯ ℓ`{.Agda} by `Bool♯≃Ω♯`{.Agda}.
<!--zh-->
所以小真值就是层化的布尔值，而内部排中律说的是：它们中的每一个在层化存在量化之中非真即假。用拓扑斯理论的语言说，零化命题是对双重否定拓扑为[层]{.term-ref #sheaf}的命题，它们的逻辑就是双重否定层这个子拓扑斯的逻辑。这个子拓扑斯是布尔的，而在布尔拓扑斯中，子对象分类子是余积 1 + 1。这里的分类子就是 `Bool♯ ℓ`{.Agda}，即二元类型的层化；由 `Bool♯≃Ω♯`{.Agda}，它就是 `Ω♯ ℓ`{.Agda}。
<!--ja-->
したがって小さな真理値は層化したブール値であり、内部排中律は、そのそれぞれが層化存在量化の中で真か偽かのどちらかであるという主張である。トポス理論の言葉でいえば、零化命題とは二重否定位相に関して層である命題であり、その論理は二重否定層の部分トポスの論理である。この部分トポスはブール的であり、ブール・トポスでは部分対象分類子は余積 1 + 1 である。ここではその分類子が `Bool♯ ℓ`{.Agda}、すなわち二元型の層化であり、`Bool♯≃Ω♯`{.Agda} によってそれは `Ω♯ ℓ`{.Agda} である。
<!--/-->

<!--en-->
## Size

A proposition one level above its tests may still have the same content as a proposition at their level, and then the reasoning above applies to it through that proposition. We express this connection by the type equivalence `A ≃ B`{.Agda} of the foundational vocabulary, which relates types in different universes while preserving their elements and paths.

Given `P : hProp ℓ₁`{.Agda}, Agda does not let us change the level at which `P`{.Agda} lives. What we can ask for is another proposition `Q : hProp ℓ₂`{.Agda} whose underlying type is connected to that of `P`{.Agda} by a [type equivalence]{.term-ref #type-equivalence}.

**Definition** (`hasSize`{.Agda}) We read `hasSize ℓ₂ P`{.Agda} as saying that `P`{.Agda} has size `ℓ₂`{.Agda}, and define it as the dependent pair below. Its first component chooses `Q`{.Agda}, and its second component gives the type equivalence showing that `Q`{.Agda} has exactly the truth content of `P`{.Agda}.
<!--zh-->
## 尺寸

比检验高一级的命题，仍可能与检验所在等级上的某个命题内容相同，这时上面的推理就借这个命题适用于它。我们用基础词汇中的类型等价 `A ≃ B`{.Agda} 表达这种联系，它允许两个类型位于不同宇宙，同时保留其中的元素与路径。

给定 `P : hProp ℓ₁`{.Agda}，Agda 不允许我们直接改变 `P`{.Agda} 所在的等级；能够提出的要求，是在目标等级找到另一个命题 `Q : hProp ℓ₂`{.Agda}，使二者的底层类型[类型等价]{.term-ref #type-equivalence}。

**定义** (`hasSize`{.Agda}) 我们把「`P`{.Agda} 具有尺寸 `ℓ₂`{.Agda}」记作 `hasSize ℓ₂ P`{.Agda}，并将其定义为以下依值对：第一分量选出 `Q`{.Agda}，第二分量给出[类型等价]{.term-ref #type-equivalence}，表明 `Q`{.Agda} 与 `P`{.Agda} 具有完全相同的真值内容。
<!--ja-->
## サイズ

検査より一つ上のレベルの命題でも、検査のレベルのある命題と内容が同じであることがあり、そのときは上の推論がその命題を通して当てはまる。この結び付きは、基礎語彙の型同値 `A ≃ B`{.Agda} で表す。これは、異なる宇宙の型を、その要素とパスを保ちながら結び付けられる。

`P : hProp ℓ₁`{.Agda} が与えられても、Agda では `P`{.Agda} の属するレベルを直接変更できない。代わりに、目標レベルの別の命題 `Q : hProp ℓ₂`{.Agda} を見つけ、その基礎型が `P`{.Agda} の基礎型と[型同値]{.term-ref #type-equivalence}であることを要求できる。

**定義** (`hasSize`{.Agda}) ここでは「`P`{.Agda} はサイズ `ℓ₂`{.Agda} をもつ」を `hasSize ℓ₂ P`{.Agda} と表し、次の依存対として定義する。第一成分は `Q`{.Agda} を選び、第二成分は `Q`{.Agda} と `P`{.Agda} の真理内容が完全に一致することを示す[型同値]{.term-ref #type-equivalence}を与える。
<!--/-->

```agda
hasSize : ∀ {ℓ₁} (ℓ₂ : Level) → hProp ℓ₁ → Type (ℓ-max ℓ₁ (ℓ-suc ℓ₂))
hasSize ℓ₂ P = Σ[ Q ∶ hProp ℓ₂ ] (⟨ P ⟩ ≃ ⟨ Q ⟩)
```

<!--en-->
Neither level has to be larger than the other. In the applications below `ℓ₁`{.Agda} is usually the [model]{.term-ref #model}'s truth-value level and `ℓ₂`{.Agda} its indexing level, but the definition itself allows any two levels. When `ℓ₂`{.Agda} is at least `ℓ₁`{.Agda} it holds trivially, by lifting the proposition, so its content lies in the downward direction; this book uses it only from `ℓ-suc ℓ`{.Agda} down to `ℓ`{.Agda}.
<!--zh-->
这里不要求两个等级有大小顺序。在后面的应用中，`ℓ₁`{.Agda} 通常是[模型]{.term-ref #model}真值所在的等级，`ℓ₂`{.Agda} 是索引所在的等级；但定义本身允许任意两个等级。当 `ℓ₂`{.Agda} 不低于 `ℓ₁`{.Agda} 时，把命题提升过去即可，它平凡成立，所以它的实质内容在于向下的方向；本书只把它从 `ℓ-suc ℓ`{.Agda} 用到 `ℓ`{.Agda}。
<!--ja-->
二つのレベルの大小関係は仮定しない。後の応用では通常、`ℓ₁`{.Agda} は[モデル]{.term-ref #model}の真理値のレベル、`ℓ₂`{.Agda} は添字のレベルであるが、定義そのものは任意の二つのレベルに適用できる。`ℓ₂`{.Agda} が `ℓ₁`{.Agda} 以上であれば、命題を持ち上げるだけで自明に成り立つので、その実質は下向きの方向にある。本書はこれを `ℓ-suc ℓ`{.Agda} から `ℓ`{.Agda} への方向にだけ使う。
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
## Reasoning with small copies

The level of a proposition is a matter of its type, not of its content. A proposition at a higher level that already has a small copy can be decided through that copy, so the reasoning of this chapter applies to it with no assumption. Bounded statements of set theory, which quantify only over the members of a given set, are of this kind: they have small copies, although their types live one level up.

**Construction** (`byCasesˢ`{.Agda} `null→stableˢ`{.Agda}) For a proposition `Q`{.Agda} at any level with a small copy at level `ℓ`{.Agda}:

- `byCasesˢ`{.Agda} proves a null goal by cases on `Q`{.Agda}, applying `byCases₀`{.Agda} to the copy and transporting each branch along the equivalence;
- `null→stableˢ`{.Agda} removes a double negation from `Q`{.Agda} when `Q`{.Agda} is null: the copy is irrefutable under `¬ ¬ Q`{.Agda}, and the nullness of `Q`{.Agda} glues along it.
<!--zh-->
## 借助小副本推理

命题的等级取决于它的类型，而不是它的内容。一个更高等级的命题若已经有小副本，就可以借这个副本来判定，于是本章的推理无需任何假设也适用于它。集合论中的有界陈述就属于这一类：它们只量化某个给定集合的元素，因此有小副本，尽管它们的类型位于高一个等级。

**构造** (`byCasesˢ`{.Agda} `null→stableˢ`{.Agda}) 对任意等级上、在等级 `ℓ`{.Agda} 有小副本的命题 `Q`{.Agda}：

- `byCasesˢ`{.Agda} 对 `Q`{.Agda} 分情形证明零化的目标：把 `byCases₀`{.Agda} 用于副本，再沿等价搬运每个分支；
- `null→stableˢ`{.Agda} 在 `Q`{.Agda} 是零化命题时去掉 `Q`{.Agda} 上的双重否定：在 `¬ ¬ Q`{.Agda} 之下副本是不可反驳的，`Q`{.Agda} 的零化性沿它粘合。
<!--ja-->
## 小さな複製による推論

命題のレベルは、その内容ではなく型によって決まる。より高いレベルの命題でも、すでに小さな複製をもつならば、その複製を通して判定できる。したがって本章の推論が、仮定なしにそれについても使える。集合論の有界な主張はこの種のものである。そのような主張は与えられた集合の要素だけを量化するので、型は一つ上のレベルにあっても小さな複製をもつ。

**構成** (`byCasesˢ`{.Agda} `null→stableˢ`{.Agda}) 任意のレベルの命題 `Q`{.Agda} で、レベル `ℓ`{.Agda} に小さな複製をもつものについて：

- `byCasesˢ`{.Agda} は零化命題であるゴールを `Q`{.Agda} についての場合分けで証明する。複製に `byCases₀`{.Agda} を適用し、各分岐を同値に沿って運ぶ。
- `null→stableˢ`{.Agda} は、`Q`{.Agda} が零化命題であるとき、`Q`{.Agda} から二重否定を外す。`¬ ¬ Q`{.Agda} のもとで複製は反論不能であり、`Q`{.Agda} の零化性がそれに沿って貼り合わせる。
<!--/-->

```agda
byCasesˢ : ∀ {ℓ ℓq ℓ'} (Q : hProp ℓq) → hasSize ℓ Q → (Z : hProp ℓ') → isNull ℓ Z
         → (⟨ Q ⟩ → ⟨ Z ⟩) → (⟨ ¬ Q ⟩ → ⟨ Z ⟩) → ⟨ Z ⟩
byCasesˢ Q (R , e) Z nZ f g =
  byCases₀ R Z nZ (λ r → f (invEq e r)) (λ nr → g (λ q → nr (equivFun e q)))
```

<!--en-->
In `null→stableˢ`{.Agda}, a refutation of the copy, composed with the equivalence, refutes `Q`{.Agda}, which `¬ ¬ Q`{.Agda} excludes; the nullness of `Q`{.Agda} then applies along the inverse of the equivalence.
<!--zh-->
在 `null→stableˢ`{.Agda} 中，副本的反驳与等价复合后反驳了 `Q`{.Agda}，而这被 `¬ ¬ Q`{.Agda} 排除；随后 `Q`{.Agda} 的零化性沿等价的逆起作用。
<!--ja-->
`null→stableˢ`{.Agda} では、複製の反駁を同値と合成すると `Q`{.Agda} の反駁になり、これは `¬ ¬ Q`{.Agda} によって排除される。そのうえで `Q`{.Agda} の零化性が同値の逆に沿って働く。
<!--/-->

```agda
null→stableˢ : ∀ {ℓ ℓq} (Q : hProp ℓq) → hasSize ℓ Q → isNull ℓ Q → ⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩
null→stableˢ Q (R , e) nQ nn = nQ R (λ nr → nn (λ q → nr (equivFun e q))) (invEq e)
```

<!--en-->
**Construction** (`excluded-middleˢ`{.Agda} `∥∥♯-small`{.Agda}) Small copies also give decisions and new small copies.

- `excluded-middleˢ`{.Agda} decides a proposition with a small copy in the sheaf existential at level `ℓ`{.Agda}. The sheaf existential is null, so `byCasesˢ`{.Agda} proves it, with a witness in each branch.
- `∥∥♯-small`{.Agda} gives the sheaf existential of a type `X`{.Agda} a small copy, once `X`{.Agda} has maps to and from a type `X'`{.Agda} at level `ℓ`{.Agda}. The copy is the double negation of `∥ X' ∥ₚ`{.Agda}. Since a negation is null, `rec♯`{.Agda} proves it from the sheaf existential; conversely, `¬¬→∥∥♯₀`{.Agda} at level `ℓ`{.Agda} returns a sheaf existential of `X'`{.Agda}, which `map♯`{.Agda} carries back to `X`{.Agda}.
<!--zh-->
**构造** (`excluded-middleˢ`{.Agda} `∥∥♯-small`{.Agda}) 小副本还能给出判定与新的小副本。

- `excluded-middleˢ`{.Agda} 在等级 `ℓ`{.Agda} 的层化存在量化中判定一个有小副本的命题。层化存在量化是零化命题，所以 `byCasesˢ`{.Agda} 证明它，每个分支各给一个见证。
- `∥∥♯-small`{.Agda} 在类型 `X`{.Agda} 与等级 `ℓ`{.Agda} 上的类型 `X'`{.Agda} 之间有来回映射时，为 `X`{.Agda} 的层化存在量化提供小副本。副本是 `∥ X' ∥ₚ`{.Agda} 的双重否定。否定是零化命题，所以 `rec♯`{.Agda} 由层化存在量化证明它；反过来，等级 `ℓ`{.Agda} 上的 `¬¬→∥∥♯₀`{.Agda} 给回 `X'`{.Agda} 的层化存在量化，`map♯`{.Agda} 再把它带回 `X`{.Agda}。
<!--ja-->
**構成** (`excluded-middleˢ`{.Agda} `∥∥♯-small`{.Agda}) 小さな複製からは、判定と新しい小さな複製も得られる。

- `excluded-middleˢ`{.Agda} は、小さな複製をもつ命題をレベル `ℓ`{.Agda} の層化存在量化の中で判定する。層化存在量化は零化命題なので、`byCasesˢ`{.Agda} がそれを証明し、各分岐が証人を与える。
- `∥∥♯-small`{.Agda} は、型 `X`{.Agda} がレベル `ℓ`{.Agda} の型 `X'`{.Agda} との間に行き来する写像をもつとき、`X`{.Agda} の層化存在量化に小さな複製を与える。複製は `∥ X' ∥ₚ`{.Agda} の二重否定である。否定は零化命題なので、`rec♯`{.Agda} が層化存在量化からそれを証明する。逆に、レベル `ℓ`{.Agda} での `¬¬→∥∥♯₀`{.Agda} が `X'`{.Agda} の層化存在量化を返し、`map♯`{.Agda} がそれを `X`{.Agda} へ運ぶ。
<!--/-->

```agda
excluded-middleˢ : ∀ {ℓ ℓq} (Q : hProp ℓq) → hasSize ℓ Q → ∥ ⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩ ∥♯[ ℓ ]
excluded-middleˢ {ℓ} Q sQ =
  byCasesˢ Q sQ ∥ ⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩ ∥♯ₚ[ ℓ ] (null∥∥♯ _) (λ q → ∣ inl q ∣♯) (λ nq → ∣ inr nq ∣♯)
```

<!--en-->
The copy in `∥∥♯-small`{.Agda} and the sheaf existential are both propositions, so the two maps give the equivalence (`propBiimpl→Equiv`{.Agda}).
<!--zh-->
`∥∥♯-small`{.Agda} 中的副本与层化存在量化都是命题，所以两个方向的映射就给出等价 (`propBiimpl→Equiv`{.Agda})。
<!--ja-->
`∥∥♯-small`{.Agda} の複製と層化存在量化はどちらも命題なので、二つの向きの写像が同値を与える (`propBiimpl→Equiv`{.Agda})。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv )

∥∥♯-small : ∀ {ℓ ℓx} {X : Type ℓx} (X' : Type ℓ) → (X → X') → (X' → X) → hasSize ℓ ∥ X ∥♯ₚ[ ℓ ]
∥∥♯-small {ℓ} X' f g = ¬ ¬ ∥ X' ∥ₚ , propBiimpl→Equiv squash♯ ⟨ ¬ ¬ ∥ X' ∥ₚ ⟩isProp
  (rec♯ (¬ ¬ ∥ X' ∥ₚ) (null¬ ℓ (¬ ∥ X' ∥ₚ)) λ x k → k ∣ f x ∣₁) (λ nn → map♯ g (¬¬→∥∥♯₀ nn))
```

<!--en-->
Having a small copy is itself a proposition (`isPropHasSize`{.Agda}). For a null proposition it is even a null proposition, so a small copy can be found inside the sheaf existential and then taken out.

**Lemma** (`nullHasSize`{.Agda}) If `A`{.Agda} is null for level `ℓ`{.Agda}, so is the proposition that `A`{.Agda} has size `ℓ`{.Agda}. Let an irrefutable `P : hProp ℓ`{.Agda} and a small copy `f p`{.Agda} of `A`{.Agda} under each proof `p`{.Agda} be given. The universal quantification of the copies over `⟨ P ⟩`{.Agda} is a proposition at level `ℓ`{.Agda}, and it is a copy of `A`{.Agda}. A proof of `A`{.Agda} gives every copy through its equivalence; conversely, the inverses give `A`{.Agda} under each `p`{.Agda}, and the nullness of `A`{.Agda} removes the hypothesis.
<!--zh-->
「有小副本」本身是命题 (`isPropHasSize`{.Agda})。对零化命题而言，它甚至是零化命题，所以小副本可以先在层化存在量化之中找到，再取出来。

**引理** (`nullHasSize`{.Agda}) 若 `A`{.Agda} 相对于等级 `ℓ`{.Agda} 是零化命题，则「`A`{.Agda} 具有尺寸 `ℓ`{.Agda}」这一命题也是。给定不可反驳的 `P : hProp ℓ`{.Agda}，以及在每个证明 `p`{.Agda} 之下 `A`{.Agda} 的小副本 `f p`{.Agda}。这些副本对 `⟨ P ⟩`{.Agda} 的全称量化是等级 `ℓ`{.Agda} 上的命题，并且是 `A`{.Agda} 的副本。`A`{.Agda} 的证明经由各自的等价给出每个副本；反过来，各等价的逆在每个 `p`{.Agda} 之下给出 `A`{.Agda}，而 `A`{.Agda} 的零化性去掉这个假设。
<!--ja-->
小さな複製をもつことはそれ自体が命題である (`isPropHasSize`{.Agda})。零化命題については、それは零化命題でさえある。したがって小さな複製は、層化存在量化の中で見つけてから取り出せる。

**補題** (`nullHasSize`{.Agda}) `A`{.Agda} がレベル `ℓ`{.Agda} に関して零化命題であれば、`A`{.Agda} がサイズ `ℓ`{.Agda} をもつという命題も零化命題である。反論不能な `P : hProp ℓ`{.Agda} と、各証明 `p`{.Agda} のもとでの `A`{.Agda} の小さな複製 `f p`{.Agda} が与えられたとする。複製の `⟨ P ⟩`{.Agda} についての全称量化はレベル `ℓ`{.Agda} の命題であり、`A`{.Agda} の複製になる。`A`{.Agda} の証明はそれぞれの同値を通してすべての複製を与え、逆に同値の逆は各 `p`{.Agda} のもとで `A`{.Agda} を与え、`A`{.Agda} の零化性がその仮定を取り除く。
<!--/-->

```agda
nullHasSize : ∀ {ℓ ℓa} (A : hProp ℓa) → isNull ℓ A → isNull ℓ (hasSize ℓ A , isPropHasSize ℓ A)
nullHasSize A nA P d f = (∀[ p ∶ ⟨ P ⟩ ] f p .fst)
  , propBiimpl→Equiv ⟨ A ⟩isProp (isPropΠ λ p → ⟨ f p .fst ⟩isProp)
      (λ a p → equivFun (f p .snd) a) (λ k → nA P d λ p → invEq (f p .snd) (k p))
```

<!--en-->
**Lemma** (`decided-small`{.Agda}) A null proposition that is decided in the sheaf existential at level `ℓ`{.Agda} has a small copy. By `nullHasSize`{.Agda} the goal is null, so `rec♯`{.Agda} eliminates the decision into it, and each branch gives its copy.
<!--zh-->
**引理** (`decided-small`{.Agda}) 在等级 `ℓ`{.Agda} 的层化存在量化中被判定的零化命题有小副本。由 `nullHasSize`{.Agda}，目标是零化命题，所以 `rec♯`{.Agda} 把判定消去到它之中，每个分支各给出一个副本。
<!--ja-->
**補題** (`decided-small`{.Agda}) レベル `ℓ`{.Agda} の層化存在量化の中で判定される零化命題は、小さな複製をもつ。`nullHasSize`{.Agda} によってゴールは零化命題なので、`rec♯`{.Agda} が判定をそこへ除去し、各分岐がそれぞれ複製を与える。
<!--/-->

```agda
decided-small : ∀ {ℓ ℓx} (X : hProp ℓx) → isNull ℓ X → ∥ ⟨ X ⟩ ⊎ ⟨ ¬ X ⟩ ∥♯[ ℓ ] → hasSize ℓ X
decided-small {ℓ} X nX = rec♯ (hasSize ℓ X , isPropHasSize ℓ X) (nullHasSize X nX) (⊎-rec yes no)
  where
```

<!--en-->
If `X`{.Agda} holds, truth is its copy; if `X`{.Agda} is refuted, falsity is. In both cases the two propositions imply each other.
<!--zh-->
若 `X`{.Agda} 成立，真就是它的副本；若 `X`{.Agda} 被反驳，假就是它的副本。两种情形下，这两个命题都互相蕴涵。
<!--ja-->
`X`{.Agda} が成り立てば真がその複製であり、`X`{.Agda} が反駁されれば偽がその複製である。どちらの場合も、二つの命題は互いに他を含意する。
<!--/-->

```agda
  yes : ⟨ X ⟩ → hasSize ℓ X
  yes x = ⊤ , propBiimpl→Equiv ⟨ X ⟩isProp ⟨ ⊤ {ℓ} ⟩isProp (λ _ → tt*) (λ _ → x)
  no : ⟨ ¬ X ⟩ → hasSize ℓ X
  no nx = ⊥ , propBiimpl→Equiv ⟨ X ⟩isProp ⟨ ⊥ {ℓ} ⟩isProp (λ x → ⊥₀-rec (nx x)) ⊥*-rec
```

<!--en-->
Small copies of truth values in `Ω♯⁺ ℓ`{.Agda} combine along the connectives. The module below fixes the level and opens the connectives of `Ω♯⁺ ℓ`{.Agda}.
<!--zh-->
`Ω♯⁺ ℓ`{.Agda} 中真值的小副本可以沿联结词组合。下面的模块固定等级，并打开 `Ω♯⁺ ℓ`{.Agda} 的联结词。
<!--ja-->
`Ω♯⁺ ℓ`{.Agda} の真理値の小さな複製は、結合子に沿って組み合わせられる。次のモジュールはレベルを固定し、`Ω♯⁺ ℓ`{.Agda} の結合子を開く。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ : Level} where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Connectives {ℓ} {ℓ-suc ℓ} using ( _∧̃_; _∨̃_; _⇒̃_ )
```

<!--en-->
**Construction** (`sizeBy`{.Agda}) A small proposition `Q`{.Agda} that implies a truth value `P`{.Agda} and is implied by it is a copy of `P`{.Agda}.

`-- perf:` the four constructions of this module are sealed where they are born (as the performance handbook advises for constructions that consumers use only through their types). Their consumers compose small copies along large propositions and use only the types of these copies.
<!--zh-->
**构造** (`sizeBy`{.Agda}) 与真值 `P`{.Agda} 互相蕴涵的小命题 `Q`{.Agda} 是 `P`{.Agda} 的副本。

`-- perf:` 本模块的四个构造在诞生处封装 (性能手册建议对使用者只通过类型使用的构造这样做)。它们的使用者沿着很大的命题组合小副本，只用到这些副本的类型。
<!--ja-->
**構成** (`sizeBy`{.Agda}) 真理値 `P`{.Agda} と互いに他を含意する小さな命題 `Q`{.Agda} は、`P`{.Agda} の複製である。

`-- perf:` このモジュールの四つの構成は、生まれた場所で封じる (利用者が型だけを通して使う構成について、性能ハンドブックが勧めるとおりである)。その利用者は大きな命題に沿って小さな複製を組み合わせ、これらの複製の型だけを使う。
<!--/-->

```agda
  opaque
    sizeBy : (P : Ω♯⁺ ℓ) (Q : hProp ℓ) → (⟨ P ⟩♯ → ⟨ Q ⟩) → (⟨ Q ⟩ → ⟨ P ⟩♯) → hasSize ℓ (P .fst)
    sizeBy P Q f g = Q , propBiimpl→Equiv ⟨ P .fst ⟩isProp ⟨ Q ⟩isProp f g
```

<!--en-->
**Lemma** (`∧̃-small`{.Agda}) A conjunction of truth values with small copies has the conjunction of the copies as its copy. The maps act on each component through the given equivalences.
<!--zh-->
**引理** (`∧̃-small`{.Agda}) 有小副本的真值之合取，以副本的合取为副本。映射经由给定的等价逐分量作用。
<!--ja-->
**補題** (`∧̃-small`{.Agda}) 小さな複製をもつ真理値の連言は、複製の連言を複製にもつ。写像は与えられた同値を通して各成分に働く。
<!--/-->

```agda
    ∧̃-small : (P Q : Ω♯⁺ ℓ) → hasSize ℓ (P .fst) → hasSize ℓ (Q .fst) → hasSize ℓ ((P ∧̃ Q) .fst)
    ∧̃-small P Q sP sQ = sizeBy (P ∧̃ Q) (sP .fst ∧ sQ .fst)
      (λ h → equivFun (sP .snd) (h .fst) , equivFun (sQ .snd) (h .snd))
      (λ q → invEq (sP .snd) (q .fst) , invEq (sQ .snd) (q .snd))
```

<!--en-->
**Lemma** (`∨̃-small`{.Agda}) A disjunction of truth values with small copies has a small copy. The disjunction is a sheaf existential of a sum, and the sum of the copies is a small type with maps in both directions, so `∥∥♯-small`{.Agda} applies.
<!--zh-->
**引理** (`∨̃-small`{.Agda}) 有小副本的真值之析取有小副本。析取是一个和类型的层化存在量化，而副本之和是一个与它有来回映射的小类型，所以 `∥∥♯-small`{.Agda} 适用。
<!--ja-->
**補題** (`∨̃-small`{.Agda}) 小さな複製をもつ真理値の選言は、小さな複製をもつ。選言は直和の層化存在量化であり、複製の直和はそれとの間に行き来する写像をもつ小さな型なので、`∥∥♯-small`{.Agda} が使える。
<!--/-->

```agda
    ∨̃-small : (P Q : Ω♯⁺ ℓ) → hasSize ℓ (P .fst) → hasSize ℓ (Q .fst) → hasSize ℓ ((P ∨̃ Q) .fst)
    ∨̃-small P Q sP sQ = ∥∥♯-small (⟨ sP .fst ⟩ ⊎ ⟨ sQ .fst ⟩)
      (⊎-rec (λ a → inl (equivFun (sP .snd) a)) (λ b → inr (equivFun (sQ .snd) b)))
      (⊎-rec (λ a → inl (invEq (sP .snd) a)) (λ b → inr (invEq (sQ .snd) b)))
```

<!--en-->
**Lemma** (`⇒̃-small`{.Agda}) An implication between truth values with small copies has the implication between the copies as its copy. A function is translated by composing with the equivalence on one side and its inverse on the other.
<!--zh-->
**引理** (`⇒̃-small`{.Agda}) 有小副本的真值之间的蕴涵，以副本之间的蕴涵为副本。函数的翻译是在一侧复合等价、在另一侧复合它的逆。
<!--ja-->
**補題** (`⇒̃-small`{.Agda}) 小さな複製をもつ真理値の間の含意は、複製の間の含意を複製にもつ。関数は、一方の側で同値を、もう一方の側でその逆を合成して翻訳する。
<!--/-->

```agda
    ⇒̃-small : (P Q : Ω♯⁺ ℓ) → hasSize ℓ (P .fst) → hasSize ℓ (Q .fst) → hasSize ℓ ((P ⇒̃ Q) .fst)
    ⇒̃-small P Q sP sQ = sizeBy (P ⇒̃ Q) (sP .fst ⇒ sQ .fst)
      (λ h q → equivFun (sQ .snd) (h (invEq (sP .snd) q)))
      (λ k a → invEq (sQ .snd) (k (equivFun (sP .snd) a)))
```

</div>
</details>


<!--en-->
## Where the free reasoning stops

Everything above holds for propositions tested at their own level, and for propositions with a small copy there. Set theory needs more. Its sets live at level `ℓ-suc ℓ`{.Agda}, so a quantification over all sets is a proposition at level `ℓ-suc ℓ`{.Agda}, and nothing in this chapter gives it a small copy. The irrefutable hypotheses cannot follow the truth values up. The gluing constructor of `Bool♯ ℓ`{.Agda} quantifies over `hProp ℓ`{.Agda}, so `Bool♯ ℓ`{.Agda} already lies at level `ℓ-suc ℓ`{.Agda}; a constructor quantifying over `hProp (ℓ-suc ℓ)`{.Agda} would lie at level `ℓ-suc (ℓ-suc ℓ)`{.Agda}. Raising everything by one level reproduces the same gap one level higher. The truth values of set theory therefore sit one level above the irrefutable hypotheses that test them. A proposition there without a small copy cannot serve as a test, and `¬¬→∥∥♯₀`{.Agda}, `excluded-middle₀`{.Agda} and `byCasesˢ`{.Agda}, which all glue along a proposition at the level of the tests, no longer apply to it.
<!--zh-->
## 免费的推理止于何处

以上的一切，对在自身等级上接受检验的命题成立，对在那里有小副本的命题也成立。集合论需要更多。它的集合位于等级 `ℓ-suc ℓ`{.Agda}，所以对所有集合的量化是等级 `ℓ-suc ℓ`{.Agda} 上的命题，而本章没有任何东西为它提供小副本。不可反驳的假设无法随真值一起升级。`Bool♯ ℓ`{.Agda} 的粘合构造子量化 `hProp ℓ`{.Agda}，所以 `Bool♯ ℓ`{.Agda} 已经位于等级 `ℓ-suc ℓ`{.Agda}；一个量化 `hProp (ℓ-suc ℓ)`{.Agda} 的构造子则会位于等级 `ℓ-suc (ℓ-suc ℓ)`{.Agda}。把一切都升高一级，只会在高一级处重现同样的缺口。因此，集合论的真值比检验它们的不可反驳假设高一个等级。那里没有小副本的命题不能充当检验，而 `¬¬→∥∥♯₀`{.Agda}、`excluded-middle₀`{.Agda} 与 `byCasesˢ`{.Agda} 都沿检验所在等级上的命题粘合，对它不再适用。
<!--ja-->
## 無償の推論はどこで止まるか

ここまでのことはすべて、自分自身のレベルで検査される命題と、そこに小さな複製をもつ命題について成り立つ。集合論にはそれ以上が要る。その集合はレベル `ℓ-suc ℓ`{.Agda} にあるので、すべての集合にわたる量化はレベル `ℓ-suc ℓ`{.Agda} の命題であり、本章のどれもそれに小さな複製を与えない。反論不能な仮定は真理値と一緒に上がることができない。`Bool♯ ℓ`{.Agda} の貼り合わせの構成子は `hProp ℓ`{.Agda} を量化するので、`Bool♯ ℓ`{.Agda} はすでにレベル `ℓ-suc ℓ`{.Agda} にある。`hProp (ℓ-suc ℓ)`{.Agda} を量化する構成子は、レベル `ℓ-suc (ℓ-suc ℓ)`{.Agda} にあることになる。すべてを一つ上げても、同じ隔たりが一つ上で再現されるだけである。したがって集合論の真理値は、それを検査する反論不能な仮定より一つ上のレベルにある。そこで小さな複製をもたない命題は検査になれず、検査のレベルの命題に沿って貼り合わせる `¬¬→∥∥♯₀`{.Agda}、`excluded-middle₀`{.Agda}、`byCasesˢ`{.Agda} は、それにはもう使えない。
<!--/-->

<!--en-->
## Recap

At a single level, an irrefutable truncated existential holds in the sheaf existential (`¬¬→∥∥♯₀`{.Agda}). Internal excluded middle (`LEM♯`{.Agda}) holds with no assumption (`excluded-middle₀`{.Agda}), and a null goal can be proved by cases on any proposition at the level of the tests (`byCases₀`{.Agda}), although no external decision results. The small truth values are the sheafified Booleans (`Bool♯`{.Agda}, `Bool♯-rec`{.Agda}, `Bool♯-elimProp`{.Agda}, `Bool♯≃Ω♯`{.Agda}). Size is measured by equivalence (`hasSize`{.Agda}, `isPropHasSize`{.Agda}, `isEssSmall`{.Agda}, `isPropIsEssSmall`{.Agda}), and a proposition with a small copy is decided and reasoned about with no assumption (`byCasesˢ`{.Agda}, `null→stableˢ`{.Agda}, `excluded-middleˢ`{.Agda}). Small copies combine (`∥∥♯-small`{.Agda}, `sizeBy`{.Agda}, `∧̃-small`{.Agda}, `∨̃-small`{.Agda}, `⇒̃-small`{.Agda}), and a null proposition decided in the sheaf existential has one (`nullHasSize`{.Agda}, `decided-small`{.Agda}). Thus a case distinction proves null goals and the small truth values are classical inside the sheaf, at no cost, and so is every proposition with a small copy. The next chapter asks when small copies exist.
<!--zh-->
## 小结

在同一个等级上，不可反驳的截断存在在层化存在量化中成立 (`¬¬→∥∥♯₀`{.Agda})。内部排中律 (`LEM♯`{.Agda}) 无需任何假设地成立 (`excluded-middle₀`{.Agda})，零化的目标可以对检验所在等级上的任意命题分情形来证明 (`byCases₀`{.Agda})，尽管这不产生外部判定。小真值就是层化的布尔值 (`Bool♯`{.Agda}、`Bool♯-rec`{.Agda}、`Bool♯-elimProp`{.Agda}、`Bool♯≃Ω♯`{.Agda})。尺寸由等价来衡量 (`hasSize`{.Agda}、`isPropHasSize`{.Agda}、`isEssSmall`{.Agda}、`isPropIsEssSmall`{.Agda})，有小副本的命题无需任何假设就可以判定和推理 (`byCasesˢ`{.Agda}、`null→stableˢ`{.Agda}、`excluded-middleˢ`{.Agda})。小副本可以组合 (`∥∥♯-small`{.Agda}、`sizeBy`{.Agda}、`∧̃-small`{.Agda}、`∨̃-small`{.Agda}、`⇒̃-small`{.Agda})，在层化存在量化中被判定的零化命题有小副本 (`nullHasSize`{.Agda}、`decided-small`{.Agda})。因此，分情形可以证明零化的目标，小真值在[层]{.term-ref #sheaf}的内部是经典的，这不需要代价；每个有小副本的命题也是如此。下一章探讨小副本何时存在。
<!--ja-->
## まとめ

同じレベルでは、反論不能な切り詰めた存在は層化存在量化の中で成り立つ (`¬¬→∥∥♯₀`{.Agda})。内部排中律 (`LEM♯`{.Agda}) は仮定なしに成り立ち (`excluded-middle₀`{.Agda})、零化命題であるゴールは、検査のレベルの任意の命題についての場合分けで証明できる (`byCases₀`{.Agda})。ただし外部の判定は得られない。小さな真理値は層化したブール値である (`Bool♯`{.Agda}、`Bool♯-rec`{.Agda}、`Bool♯-elimProp`{.Agda}、`Bool♯≃Ω♯`{.Agda})。大きさは同値によって測られ (`hasSize`{.Agda}、`isPropHasSize`{.Agda}、`isEssSmall`{.Agda}、`isPropIsEssSmall`{.Agda})、小さな複製をもつ命題は仮定なしに判定し推論できる (`byCasesˢ`{.Agda}、`null→stableˢ`{.Agda}、`excluded-middleˢ`{.Agda})。小さな複製は組み合わせられ (`∥∥♯-small`{.Agda}、`sizeBy`{.Agda}、`∧̃-small`{.Agda}、`∨̃-small`{.Agda}、`⇒̃-small`{.Agda})、層化存在量化の中で判定される零化命題は小さな複製をもつ (`nullHasSize`{.Agda}、`decided-small`{.Agda})。したがって、場合分けは零化命題のゴールを証明し、小さな真理値は層の内部で古典的であり、これには何の代価も要らない。小さな複製をもつ命題もすべて同様である。次章では、小さな複製がいつ存在するかを問う。
<!--/-->
