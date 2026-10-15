```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module Base.InternalClassical where
```

<!--en-->
# Internal classical logic
<!--zh-->
# 内部经典逻辑
<!--ja-->
# 内部古典論理
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isSheaf; isSheafFrom; glueSheaf; glueSheaf-β; sepSheaf
        ; stable→null; null⊤; null⊥; null¬
        ; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; squash♯; irrefutable♯; rec♯; map♯; null∥∥♯; ∥∥♯→¬¬
        ; decProp; irrefutableDec; Ω♯⁺; Ω♯; ⟨_⟩♯; Ω♯≡; module Connectives )
```

<!--en-->
The preceding chapter located classical reasoning among the null propositions and the sheaves. This chapter asks which of that reasoning needs no assumption and which does. Excluded middle would decide every proposition from outside, and the choice principles of classical set theory already imply it (Diaconescu's theorem), so this book assumes neither. Classical reasoning is recovered inside instead: within the logic of null propositions, a proposition either holds or is refuted, although nothing outside that logic learns which. The answer depends on the level at which a proposition is tested. Tested at its own level, it costs nothing: an irrefutable existence then holds in the sheaf existential, and every small truth value satisfies [internal excluded middle]{.term-ref #internal-excluded-middle}. A proposition one level above its tests is decided for free as soon as it has a [small copy]{.term-intro #small-copy} at the level of the tests. And the truth values of set theory, tested at their own level, obey classical logic at no cost. Two things are not free. External excluded middle cannot be proved; it says that a type of truth values is the two-element type, and the book studies it only as a hypothesis. The extraction of a uniquely described element one level up is the sheaf condition at that level, which the reasoning of this chapter does not supply. The preceding chapter leaves two questions:

- A case distinction on an undecided proposition produces data in a sheaf. Can it also prove a null goal?
- Which classical principles hold among the small truth values `Ω♯ ℓ`{.Agda}, with no assumption, and which propositions at a higher level share them?
<!--zh-->
上一章把经典推理安放在零化命题与[层]{.term-ref #sheaf}之中。本章要问的是，这些推理中哪些不需要假设，哪些需要。排中律会从外部判定每个命题，而经典集合论中的选择原理已经蕴涵它 (Diaconescu 定理)，所以本书两者都不假设。经典推理改为在内部恢复：在零化命题的逻辑中，一个命题要么成立、要么被反驳，只是这个逻辑之外的任何东西都不知道是哪一种。答案取决于命题在哪个等级上接受检验。在自身的等级上接受检验时，这不需要任何代价：这时不可反驳的存在在层化存在量化中成立，每个小真值都满足[内部排中律]{.term-ref #internal-excluded-middle}。比检验高一级的命题，只要在检验所在的等级上有[小副本]{.term-intro #small-copy}，也可以免费判定。集合论的真值若在自身的等级上接受检验，也无需代价地服从经典逻辑。有两件事不免费。外部排中律无法证明；它说某个真值类型就是二元类型，本书只把它作为假设来研究。高一级地取出被唯一刻画的元素，就是该等级上的[层]{.term-ref #sheaf}条件，本章的推理并不提供它。上一章留下两个问题：

- 对未被判定的命题分情形，能在[层]{.term-ref #sheaf}中产生数据。它能否也证明零化的目标？
- 不加任何假设，小真值 `Ω♯ ℓ`{.Agda} 之间有哪些经典原理成立？更高等级上的哪些命题也享有它们？
<!--ja-->
前章は、古典的推論の場所を零化命題と層の中に見いだした。本章は、その推論のうちどれが仮定を要せず、どれが要するかを問う。排中律は外部からすべての命題を判定するものであり、古典集合論の選択原理はすでにそれを含意する (Diaconescu の定理)。そのため本書はどちらも仮定しない。古典的推論は代わりに内部で回復される。零化命題の論理の中では、命題は成り立つか反駁されるかのどちらかであるが、その論理の外にあるものはどちらであるかを知らない。答えは、命題がどのレベルで検査されるかによって決まる。自分自身のレベルで検査されるとき、代価は要らない。そのとき反論不能な存在が層化存在量化の中で成り立ち、すべての小さな真理値が[内部排中律]{.term-ref #internal-excluded-middle}を満たす。検査より一つ上のレベルの命題も、検査のレベルに[小さな複製]{.term-intro #small-copy}をもちさえすれば無償で判定できる。集合論の真理値も、自分のレベルで検査すれば代価なしに古典論理に従う。無償でないことが二つある。外部の排中律は証明できない。それはある真理値の型が二元型であることを述べ、本書はそれを仮説としてだけ調べる。一意に記述される元を一つ上のレベルで取り出すことは、そのレベルでの層条件であり、本章の推論はそれを与えない。前章から二つの問いが残っている。

- 判定されていない命題についての場合分けは、層の中にデータを作る。零化命題であるゴールも証明できるか。
- 仮定なしに、小さな真理値 `Ω♯ ℓ`{.Agda} の間でどの古典的原理が成り立つか。より高いレベルのどの命題がそれを共有するか。
<!--/-->

<!--en-->
## Irrefutable existence at a single level

The preceding chapter showed, at every level, that a sheaf existential makes its type irrefutable (`∥∥♯→¬¬`{.Agda}). The converse needs a test at the right level. The sheaf existential `∥ X ∥♯[ ℓ₀ ]`{.Agda} glues only along irrefutable propositions at level `ℓ₀`{.Agda}, and it has to glue along one whose proofs carry a witness: a proof of `isIrrefutable X`{.Agda} contains no element of `X`{.Agda}, so the double negation cannot serve as the test itself. What is needed is a proposition at the level of `X`{.Agda} that keeps a witness while forgetting which one it is.

This is the [propositional truncation]{.term-intro #propositional-truncation} `∥ X ∥₁`{.Agda}. Like the sheaf existential, it is a higher inductive type, but it has only two of the three constructors: the point constructor `∣_∣₁`{.Agda} sends each `x : X`{.Agda} to `∣ x ∣₁ : ∥ X ∥₁`{.Agda}, and the path constructor `squash₁`{.Agda} identifies every two elements. Its defining rules are

$$\frac{x:X}{|x|_1:\|X\|_1}\qquad\frac{a,b:\|X\|_1}{\mathsf{squash}_1\,a\,b:a\equiv b}$$

Consequently `∥ X ∥₁`{.Agda} is always a proposition, even when `X`{.Agda} carries distinguishable data. Having no gluing constructor, which would quantify over the tests, it stays at the level of `X`{.Agda}; for the same reason it need not be null, and here it serves only as a test. By the **[mere existence]{.term-intro #mere-existence}** of an element of `X`{.Agda}, we mean an element of `∥ X ∥₁`{.Agda}, without specifying an element of `X`{.Agda}. The recursor `rec₁`{.Agda} may expose a representative only while constructing a target already known to be a proposition; this restriction prevents a hidden choice from escaping as ordinary data.

<div class="single-line-code"><code>`rec₁ : isProp P → (X → P) → ∥ X ∥₁ → P`{.Agda}</code></div>

It is the eliminator `rec♯`{.Agda} of the preceding chapter with the requirement on the target weakened from nullness to propositionhood, since there is no gluing constructor to interpret.
<!--zh-->
## 同一等级上的不可反驳存在

上一章证明了，在任何等级上，层化存在量化都使它的类型不可反驳 (`∥∥♯→¬¬`{.Agda})。反方向需要一个处在恰当等级上的检验。层化存在量化 `∥ X ∥♯[ ℓ₀ ]`{.Agda} 只能沿等级 `ℓ₀`{.Agda} 上的不可反驳命题粘合，而且必须沿一个其证明携带见证的命题粘合：`isIrrefutable X`{.Agda} 的证明并不含有 `X`{.Agda} 的元素，所以双重否定本身不能充当这个检验。需要的是 `X`{.Agda} 所在等级上的一个命题，它保留见证，却忘去见证是哪一个。

这就是[命题截断]{.term-intro #propositional-truncation} `∥ X ∥₁`{.Agda}。它和层化存在量化一样是高阶归纳类型，但只有三个构造子中的两个：点构造子 `∣_∣₁`{.Agda} 把每个 `x : X`{.Agda} 送到 `∣ x ∣₁ : ∥ X ∥₁`{.Agda}，路径构造子 `squash₁`{.Agda} 把任意两个元素认同起来。其定义规则为

$$\frac{x:X}{|x|_1:\|X\|_1}\qquad\frac{a,b:\|X\|_1}{\mathsf{squash}_1\,a\,b:a\equiv b}$$

因此，即使 `X`{.Agda} 携带可区分的资料，`∥ X ∥₁`{.Agda} 仍然总是命题。它没有量化检验的粘合构造子，所以停留在 `X`{.Agda} 所在的等级；也正因如此，它未必是零化命题，在这里只充当检验。本书说 `X`{.Agda} 的元素**[仅仅存在]{.term-intro #mere-existence}**，意指 `∥ X ∥₁`{.Agda} 有元素，而没有指定 `X`{.Agda} 中的某个元素。递归子 `rec₁`{.Agda} 只有在目标已经证明为命题时，才允许局部取出一个代表；这项限制防止隐藏的选择逸出为普通资料。

<div class="single-line-code"><code>`rec₁ : isProp P → (X → P) → ∥ X ∥₁ → P`{.Agda}</code></div>

它就是上一章的消去子 `rec♯`{.Agda}，只是对目标的要求从「是零化命题」减弱为「是命题」，因为这里没有需要解释的粘合构造子。
<!--ja-->
## 同じレベルでの反論不能な存在

前章では、どのレベルでも、層化存在量化がその型を反論不能にすることを示した (`∥∥♯→¬¬`{.Agda})。逆向きには、適切なレベルにある検査が要る。層化存在量化 `∥ X ∥♯[ ℓ₀ ]`{.Agda} は、レベル `ℓ₀`{.Agda} の反論不能な命題に沿ってしか貼り合わせられず、しかもその証明が証人を運ぶ命題に沿って貼り合わせなければならない。`isIrrefutable X`{.Agda} の証明は `X`{.Agda} の元を含まないので、二重否定そのものはこの検査になれない。必要なのは、`X`{.Agda} のレベルにある命題で、証人を保ちつつ、それがどれであるかを忘れるものである。

これが[命題的切り詰め]{.term-intro #propositional-truncation} `∥ X ∥₁`{.Agda} である。層化存在量化と同じく高階帰納型であるが、三つの構成子のうち二つしかもたない。点構成子 `∣_∣₁`{.Agda} は各 `x : X`{.Agda} を `∣ x ∣₁ : ∥ X ∥₁`{.Agda} へ送り、パス構成子 `squash₁`{.Agda} は任意の二要素を同一視する。その定義規則は次のとおりである。

$$\frac{x:X}{|x|_1:\|X\|_1}\qquad\frac{a,b:\|X\|_1}{\mathsf{squash}_1\,a\,b:a\equiv b}$$

したがって `X`{.Agda} が区別可能なデータをもっていても、`∥ X ∥₁`{.Agda} は常に命題である。検査を量化する貼り合わせの構成子をもたないので、`X`{.Agda} のレベルにとどまる。同じ理由で零化命題とは限らず、ここでは検査としてだけ用いる。本書で `X`{.Agda} の要素の**[単なる存在]{.term-intro #mere-existence}**と言うときは、`X`{.Agda} の特定の要素ではなく、`∥ X ∥₁`{.Agda} の要素が与えられることを意味する。再帰子 `rec₁`{.Agda} が代表を局所的に取り出せるのは、行き先が命題であるとすでに証明されている場合だけである。この制限により、隠された選択が通常のデータとして外へ出ることを防ぐ。

<div class="single-line-code"><code>`rec₁ : isProp P → (X → P) → ∥ X ∥₁ → P`{.Agda}</code></div>

これは前章の除去子 `rec♯`{.Agda} で、終域への要請を零化命題であることから命題であることへ弱めたものである。解釈すべき貼り合わせの構成子がないからである。
<!--/-->

```agda
open import Cubical.HITs.PropositionalTruncation
  using ( ∥_∥₁; ∣_∣₁; squash₁ ) renaming ( rec to rec₁ )
```

<!--en-->
**Lemma** (`¬¬→∥∥♯₀`{.Agda}) For a type `X`{.Agda} at level `ℓ`{.Agda}, an irrefutable `X`{.Agda} gives the sheaf existential at level `ℓ`{.Agda}. Glue along the truncation `∥ X ∥₁`{.Agda}, a proposition at level `ℓ`{.Agda}. It is irrefutable: a refutation of it, composed with `∣_∣₁`{.Agda}, refutes `X`{.Agda}, which the hypothesis excludes. Under a proof of it, `rec₁`{.Agda} turns the truncated witness into a sheaf existential, since the target is a proposition.
<!--zh-->
**引理** (`¬¬→∥∥♯₀`{.Agda}) 对等级 `ℓ`{.Agda} 上的类型 `X`{.Agda}，不可反驳的 `X`{.Agda} 给出等级 `ℓ`{.Agda} 上的层化存在量化。沿截断 `∥ X ∥₁`{.Agda} 粘合，它是等级 `ℓ`{.Agda} 上的命题。它是不可反驳的：它的反驳与 `∣_∣₁`{.Agda} 复合后反驳了 `X`{.Agda}，而假设排除了这一点。在它的证明之下，由于目标是命题，`rec₁`{.Agda} 把截断的见证变成层化存在量化。
<!--ja-->
**補題** (`¬¬→∥∥♯₀`{.Agda}) レベル `ℓ`{.Agda} の型 `X`{.Agda} について、反論不能な `X`{.Agda} はレベル `ℓ`{.Agda} の層化存在量化を与える。レベル `ℓ`{.Agda} の命題である切り詰め `∥ X ∥₁`{.Agda} に沿って貼り合わせればよい。これは反論不能である。その反駁を `∣_∣₁`{.Agda} と合成すると `X`{.Agda} の反駁になり、仮定がそれを排除するからである。その証明のもとでは、終域が命題なので、`rec₁`{.Agda} が切り詰めた証人を層化存在量化に変える。
<!--/-->

```agda
¬¬→∥∥♯₀ : ∀ {ℓ} {X : Type ℓ} → isIrrefutable X → ∥ X ∥♯[ ℓ ]
¬¬→∥∥♯₀ {X = X} nnx = irrefutable♯ (∥ X ∥₁ , squash₁) (λ k → nnx λ x → k ∣ x ∣₁) (rec₁ squash♯ ∣_∣♯)
```

<!--en-->
Together with the preceding chapter's direction, the sheaf existential at the level of `X`{.Agda} is exactly the double negation `isIrrefutable X`{.Agda}: at a single level, holding in the sheaf sense and being irrefutable are the same. This is the one place where the book needs the propositional truncation; everywhere else, existence is a sheaf existential or a double negation.
<!--zh-->
结合上一章的那个方向，在 `X`{.Agda} 所在等级上的层化存在量化恰好就是双重否定 `isIrrefutable X`{.Agda}：在同一个等级上，层化地成立与不可反驳是一回事。本书只在这里需要命题截断；其余各处的存在，要么是层化存在量化，要么是双重否定。
<!--ja-->
前章の向きと合わせると、`X`{.Agda} のレベルでの層化存在量化は、ちょうど二重否定 `isIrrefutable X`{.Agda} である。同じレベルでは、層の意味で成り立つことと反論不能であることは同じである。本書が命題的切り詰めを必要とするのはここだけである。ほかの場所の存在は、層化存在量化か二重否定のどちらかである。
<!--/-->

<!--en-->
## Excluded middle inside the sheaf

A proposition `P`{.Agda} and its negation are mutually exclusive, and their sum `decProp P`{.Agda} is irrefutable (`irrefutableDec`{.Agda}). By the lemma above, an irrefutable proposition holds in the sheaf existential as soon as it is tested at its own level. Inside the logic of null propositions, this is excluded middle.

**Definition** (`LEM♯`{.Agda}) [Internal excluded middle]{.term-intro #internal-excluded-middle} at level `ℓ`{.Agda} says that every small truth value `Q : Ω♯ ℓ`{.Agda} satisfies `Q ∨̃ ¬ Q`{.Agda}. The connectives are those of `Connectives`{.Agda} with both levels at `ℓ`{.Agda}; the disjunction is a sheaf existential and lies one level up.
<!--zh-->
## 层内的排中律

命题 `P`{.Agda} 与它的否定互相排斥，它们的和 `decProp P`{.Agda} 是不可反驳的 (`irrefutableDec`{.Agda})。由上面的引理，不可反驳的命题只要在自身的等级上接受检验，就在层化存在量化中成立。在零化命题的逻辑内部，这就是排中律。

**定义** (`LEM♯`{.Agda}) 等级 `ℓ`{.Agda} 上的[内部排中律]{.term-intro #internal-excluded-middle}是说：每个小真值 `Q : Ω♯ ℓ`{.Agda} 都满足 `Q ∨̃ ¬ Q`{.Agda}。这里的联结词取自两个等级都为 `ℓ`{.Agda} 的 `Connectives`{.Agda}；析取是层化存在量化，位于高一级。
<!--ja-->
## 層の内側の排中律

命題 `P`{.Agda} とその否定は互いに排反であり、それらの直和 `decProp P`{.Agda} は反論不能である (`irrefutableDec`{.Agda})。上の補題により、反論不能な命題は、自分自身のレベルで検査されれば層化存在量化の中で成り立つ。零化命題の論理の内部では、これが排中律である。

**定義** (`LEM♯`{.Agda}) レベル `ℓ`{.Agda} の[内部排中律]{.term-intro #internal-excluded-middle}とは、すべての小さな真理値 `Q : Ω♯ ℓ`{.Agda} が `Q ∨̃ ¬ Q`{.Agda} を満たすことである。結合子は、二つのレベルをともに `ℓ`{.Agda} とした `Connectives`{.Agda} のものである。選言は層化存在量化であり、一つ上のレベルにある。
<!--/-->

```agda
LEM♯ : (ℓ : Level) → Type (ℓ-suc ℓ)
LEM♯ ℓ = (Q : Ω♯ ℓ) → ⟨ Q ∨̃ ¬ Q ⟩♯
  where open Connectives {ℓ} {ℓ}
```

<!--en-->
**Theorem** (`excluded-middle₀`{.Agda}) Internal excluded middle holds at every level, with no assumption. Glue along the irrefutable decision `decProp`{.Agda} of the underlying proposition: under a decision, the disjunction has a witness. In the right branch, a refutation of `Q`{.Agda} into the empty type becomes the refutation that `¬ Q`{.Agda} asks for, whose target is falsity.
<!--zh-->
**定理** (`excluded-middle₀`{.Agda}) 内部排中律在每个等级上都无需任何假设地成立。沿底层命题的不可反驳的判定 `decProp`{.Agda} 粘合：在一个判定之下，析取有见证。在右分支中，`Q`{.Agda} 到空类型的反驳变成 `¬ Q`{.Agda} 所要求的、以假为目标的反驳。
<!--ja-->
**定理** (`excluded-middle₀`{.Agda}) 内部排中律は、どのレベルでも仮定なしに成り立つ。基礎となる命題の反論不能な判定 `decProp`{.Agda} に沿って貼り合わせればよい。判定のもとでは、選言は証人をもつ。右の分岐では、空型への `Q`{.Agda} の反駁を、`¬ Q`{.Agda} が求める偽への反駁に変える。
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
         → (⟨ Q ⟩ → ⟨ Z ⟩) → ((⟨ Q ⟩ → ⊥₀) → ⟨ Z ⟩) → ⟨ Z ⟩
byCases₀ Q Z nZ f g = nZ (decProp Q) (irrefutableDec Q) (⊎-rec f g)
```

<!--en-->
External and internal excluded middle supply different things.

| Principle | Statement | Supplies |
| --- | --- | --- |
| excluded middle, not assumed | `⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀)`{.Agda} for every `P`{.Agda} | a decision that can be inspected |
| internal excluded middle | `Q ∨̃ ¬ Q`{.Agda} for every `Q : Ω♯ ℓ`{.Agda} | proof by cases of any null goal |
: Internal excluded middle proves null goals by cases but never hands out a decision

Internal excluded middle does not yield the external decision `⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀)`{.Agda}. That decision is a proposition, and it is irrefutable, but it is not null in general; if it were, `byCases₀`{.Agda} would prove it and decide `P`{.Agda} from outside.
<!--zh-->
外部排中律与内部排中律提供的东西不同。

| 原理 | 陈述 | 提供 |
| --- | --- | --- |
| 排中律，不假设 | 对每个 `P`{.Agda}，`⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀)`{.Agda} | 可以检视的判定 |
| 内部排中律 | 对每个 `Q : Ω♯ ℓ`{.Agda}，`Q ∨̃ ¬ Q`{.Agda} | 对任何零化目标分情形证明 |
: 内部排中律可以分情形证明零化目标，但从不交出判定

内部排中律并不给出外部判定 `⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀)`{.Agda}。这个判定是命题，也是不可反驳的，但一般不是零化命题；若它是零化命题，`byCases₀`{.Agda} 就会证明它，从而从外部判定 `P`{.Agda}。
<!--ja-->
外部の排中律と内部排中律は、それぞれ異なるものを与える。

| 原理 | 主張 | 与えるもの |
| --- | --- | --- |
| 排中律、仮定しない | 各 `P`{.Agda} について `⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀)`{.Agda} | 検査できる判定 |
| 内部排中律 | 各 `Q : Ω♯ ℓ`{.Agda} について `Q ∨̃ ¬ Q`{.Agda} | 零化命題であるゴールの場合分けによる証明 |
: 内部排中律は零化命題のゴールを場合分けで証明するが、判定を手渡すことはない

内部排中律は外部の判定 `⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀)`{.Agda} を与えない。この判定は命題であり反論不能でもあるが、一般には零化命題ではない。もし零化命題なら、`byCases₀`{.Agda} がそれを証明し、外部から `P`{.Agda} を判定してしまう。
<!--/-->

<!--en-->
## External excluded middle

Internal excluded middle needs no assumption, but it never hands out a decision. Its external form cannot be proved, and this book assumes neither it nor its weak form; each is studied only as the hypothesis of a lemma, for comparison. Each of them says that a type of truth values at level `ℓ`{.Agda} is the two-element type: the map from the Booleans that sends `true`{.Agda} to truth and `false`{.Agda} to falsity is an equivalence.

**Definition** (`LEM`{.Agda}) Excluded middle at level `ℓ`{.Agda} decides every proposition at level `ℓ`{.Agda}: it either holds or is refuted.
<!--zh-->
## 外部排中律

内部排中律不需要任何假设，但从不交出判定。它的外部形式无法证明，本书既不假设它，也不假设它的弱形式；两者都只作为引理的假设来研究，以资对照。它们每一条都说等级 `ℓ`{.Agda} 上的某个真值类型就是二元类型：把 `true`{.Agda} 送到真、把 `false`{.Agda} 送到假的布尔值映射是等价。

**定义** (`LEM`{.Agda}) 等级 `ℓ`{.Agda} 上的排中律判定等级 `ℓ`{.Agda} 上的每个命题：它要么成立，要么被反驳。
<!--ja-->
## 外部の排中律

内部排中律は仮定を要しないが、判定を手渡すことはない。その外部の形は証明できず、本書はそれもその弱い形も仮定しない。どちらも比較のために補題の仮説としてだけ調べる。どちらも、レベル `ℓ`{.Agda} のある真理値の型が二元型であることを述べる。すなわち、`true`{.Agda} を真に、`false`{.Agda} を偽に送るブール値からの写像が同値である。

**定義** (`LEM`{.Agda}) レベル `ℓ`{.Agda} の排中律は、レベル `ℓ`{.Agda} のすべての命題を判定する。すなわち、命題は成り立つか反駁されるかのどちらかである。
<!--/-->

```agda
LEM : (ℓ : Level) → Type (ℓ-suc ℓ)
LEM ℓ = (P : hProp ℓ) → ⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀)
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
bit (lift true)  = ⊤* , isProp⊤*
bit (lift false) = ⊥* , isProp⊥*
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
open import Cubical.Foundations.Equiv using ( isEquiv; secEq; propBiimpl→Equiv )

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
  dec : (P : hProp ℓ) → ⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀) → Lift {ℓ-zero} {ℓ'} Bool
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
    lemma : (s : ⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀)) → bit (dec P s) ≡ P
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
  ret (lift true) = lemma (em (⊤* , isProp⊤*))
    where
    lemma : (s : ⊤* {ℓ} ⊎ (⊤* {ℓ} → ⊥₀)) → dec (⊤* , isProp⊤*) s ≡ lift true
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
  ret (lift false) = lemma (em (⊥* , isProp⊥*))
    where
    lemma : (s : ⊥* {ℓ} ⊎ (⊥* {ℓ} → ⊥₀)) → dec (⊥* , isProp⊥*) s ≡ lift false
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
  lemma : (b : Lift {ℓ-zero} {ℓ'} Bool) → bit b ≡ P → ⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀)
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
**Definition** (`WLEM`{.Agda}) Weak excluded middle at level `ℓ`{.Agda} decides, for every proposition at level `ℓ`{.Agda}, whether it is refuted or irrefutable.
<!--zh-->
**定义** (`WLEM`{.Agda}) 等级 `ℓ`{.Agda} 上的弱排中律对等级 `ℓ`{.Agda} 上的每个命题判定：它被反驳，或者它是不可反驳的。
<!--ja-->
**定義** (`WLEM`{.Agda}) レベル `ℓ`{.Agda} の弱排中律は、レベル `ℓ`{.Agda} のすべての命題について、それが反駁されるか反論不能であるかを判定する。
<!--/-->

```agda
WLEM : (ℓ : Level) → Type (ℓ-suc ℓ)
WLEM ℓ = (P : hProp ℓ) → (⟨ P ⟩ → ⊥₀) ⊎ isIrrefutable ⟨ P ⟩
```

<!--en-->
**Theorem** (`LEM→WLEM`{.Agda}) Excluded middle implies its weak form: the decision of `⟨ P ⟩ → ⊥₀`{.Agda} is a decision between `⟨ P ⟩ → ⊥₀`{.Agda} and `isIrrefutable ⟨ P ⟩`{.Agda}.
<!--zh-->
**定理** (`LEM→WLEM`{.Agda}) 排中律蕴涵它的弱形式：对 `⟨ P ⟩ → ⊥₀`{.Agda} 的判定，就是在 `⟨ P ⟩ → ⊥₀`{.Agda} 与 `isIrrefutable ⟨ P ⟩`{.Agda} 之间的判定。
<!--ja-->
**定理** (`LEM→WLEM`{.Agda}) 排中律はその弱い形を含意する。`⟨ P ⟩ → ⊥₀`{.Agda} の判定は、`⟨ P ⟩ → ⊥₀`{.Agda} と `isIrrefutable ⟨ P ⟩`{.Agda} のどちらかの判定にほかならない。
<!--/-->

```agda
LEM→WLEM : ∀ {ℓ} → LEM ℓ → WLEM ℓ
LEM→WLEM em P = em ((⟨ P ⟩ → ⊥₀) , isProp→ isProp⊥)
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
bit♯ {ℓ} (lift true)  = (⊤* , isProp⊤*) , null⊤ ℓ
bit♯ {ℓ} (lift false) = (⊥* , isProp⊥*) , null⊥ ℓ
```

<!--en-->
**Construction** (`WLEM→isEquivBit♯`{.Agda} `isEquivBit♯→WLEM`{.Agda}) Weak excluded middle at level `ℓ`{.Agda} holds exactly when `bit♯`{.Agda} is an equivalence onto `Ω♯ ℓ`{.Agda}.

- `WLEM→isEquivBit♯`{.Agda} encodes a small truth value by its weak decision: a decided small truth value is truth or falsity.
- `isEquivBit♯→WLEM`{.Agda} decides a proposition `P`{.Agda} by the Boolean assigned to the small truth value `isIrrefutable ⟨ P ⟩`{.Agda}.

The function `dec`{.Agda} reads a weak decision as a Boolean: refuted gives `false`{.Agda} and irrefutable gives `true`{.Agda}. The encoding `enc`{.Agda} applies it to the decision `wem (Q .fst)`{.Agda}.
<!--zh-->
**构造** (`WLEM→isEquivBit♯`{.Agda} `isEquivBit♯→WLEM`{.Agda}) 等级 `ℓ`{.Agda} 上的弱排中律成立，恰好当 `bit♯`{.Agda} 是到 `Ω♯ ℓ`{.Agda} 的等价。

- `WLEM→isEquivBit♯`{.Agda} 用弱判定为小真值编码：被判定的小真值不是真就是假。
- `isEquivBit♯→WLEM`{.Agda} 用赋予小真值 `isIrrefutable ⟨ P ⟩`{.Agda} 的布尔值来判定命题 `P`{.Agda}。

函数 `dec`{.Agda} 把弱判定读作布尔值：被反驳给出 `false`{.Agda}，不可反驳给出 `true`{.Agda}。编码 `enc`{.Agda} 把它作用于判定 `wem (Q .fst)`{.Agda}。
<!--ja-->
**構成** (`WLEM→isEquivBit♯`{.Agda} `isEquivBit♯→WLEM`{.Agda}) レベル `ℓ`{.Agda} の弱排中律が成り立つのは、`bit♯`{.Agda} が `Ω♯ ℓ`{.Agda} への同値であるときであり、そのときに限る。

- `WLEM→isEquivBit♯`{.Agda} は、小さな真理値を弱い判定によって符号化する。判定された小さな真理値は真か偽である。
- `isEquivBit♯→WLEM`{.Agda} は、小さな真理値 `isIrrefutable ⟨ P ⟩`{.Agda} に割り当てられたブール値によって命題 `P`{.Agda} を判定する。

関数 `dec`{.Agda} は弱い判定をブール値として読む。反駁されていれば `false`{.Agda}、反論不能であれば `true`{.Agda} を与える。符号化 `enc`{.Agda} はそれを判定 `wem (Q .fst)`{.Agda} に適用する。
<!--/-->

```agda
WLEM→isEquivBit♯ : ∀ {ℓ ℓ'} → WLEM ℓ → isEquiv (bit♯ {ℓ} {ℓ'})
WLEM→isEquivBit♯ {ℓ} {ℓ'} wem = isoToEquiv (iso bit♯ enc sec ret) .snd
  where
  dec : (Q : hProp ℓ) → (⟨ Q ⟩ → ⊥₀) ⊎ isIrrefutable ⟨ Q ⟩ → Lift {ℓ-zero} {ℓ'} Bool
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
If `T`{.Agda} is refuted by `nq`{.Agda}, both `bit♯ (lift false)`{.Agda} and `T`{.Agda} are false. If `isIrrefutable ⟨ T ⟩♯`{.Agda} holds, the nullness of `T`{.Agda} applied to `T`{.Agda} itself gives `T`{.Agda}, so both it and `bit♯ (lift true)`{.Agda} hold.
<!--zh-->
若 `T`{.Agda} 被 `nq`{.Agda} 反驳，则 `bit♯ (lift false)`{.Agda} 与 `T`{.Agda} 都是假的。若 `isIrrefutable ⟨ T ⟩♯`{.Agda} 成立，则把 `T`{.Agda} 的零化性作用于 `T`{.Agda} 本身便得到 `T`{.Agda}，于是它与 `bit♯ (lift true)`{.Agda} 都成立。
<!--ja-->
`T`{.Agda} が `nq`{.Agda} によって反駁されるなら、`bit♯ (lift false)`{.Agda} と `T`{.Agda} はどちらも偽である。`isIrrefutable ⟨ T ⟩♯`{.Agda} が成り立つなら、`T`{.Agda} の零化性を `T`{.Agda} 自身に適用して `T`{.Agda} が得られ、それと `bit♯ (lift true)`{.Agda} はどちらも成り立つ。
<!--/-->

```agda
    lemma : (s : (⟨ T ⟩♯ → ⊥₀) ⊎ isIrrefutable ⟨ T ⟩♯) → bit♯ (dec (T .fst) s) ≡ T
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
  ret (lift true) = lemma (wem (⊤* , isProp⊤*))
    where
    lemma : (s : (⊤* {ℓ} → ⊥₀) ⊎ isIrrefutable (⊤* {ℓ})) → dec (⊤* , isProp⊤*) s ≡ lift true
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
  ret (lift false) = lemma (wem (⊥* , isProp⊥*))
    where
    lemma : (s : (⊥* {ℓ} → ⊥₀) ⊎ isIrrefutable (⊥* {ℓ})) → dec (⊥* , isProp⊥*) s ≡ lift false
    lemma (inl _)  = refl
    lemma (inr nn) = ⊥₀-rec (nn ⊥*-rec)
```

<!--en-->
Conversely, if `bit♯`{.Agda} is an equivalence, decide `P`{.Agda} through the small truth value `N`{.Agda} given by `isIrrefutable ⟨ P ⟩`{.Agda}, which is null by `null¬`{.Agda}. If its Boolean is `true`{.Agda}, then `N`{.Agda} equals truth and `P`{.Agda} is irrefutable. If it is `false`{.Agda}, then `N`{.Agda} equals falsity; a proof of `P`{.Agda} would prove `N`{.Agda}, so `P`{.Agda} is refuted.
<!--zh-->
反过来，若 `bit♯`{.Agda} 是等价，就借由 `isIrrefutable ⟨ P ⟩`{.Agda} 给出的小真值 `N`{.Agda} 来判定 `P`{.Agda}；由 `null¬`{.Agda} 知它是零化的。若它的布尔值是 `true`{.Agda}，则 `N`{.Agda} 等于真，`P`{.Agda} 不可反驳。若是 `false`{.Agda}，则 `N`{.Agda} 等于假；`P`{.Agda} 的证明会证明 `N`{.Agda}，所以 `P`{.Agda} 被反驳。
<!--ja-->
逆に、`bit♯`{.Agda} が同値なら、`isIrrefutable ⟨ P ⟩`{.Agda} の与える小さな真理値 `N`{.Agda} を通して `P`{.Agda} を判定する。`null¬`{.Agda} によってこれは零化命題である。そのブール値が `true`{.Agda} なら `N`{.Agda} は真に等しく、`P`{.Agda} は反論不能である。`false`{.Agda} なら `N`{.Agda} は偽に等しい。`P`{.Agda} の証明は `N`{.Agda} を証明してしまうので、`P`{.Agda} は反駁される。
<!--/-->

```agda
isEquivBit♯→WLEM : ∀ {ℓ ℓ'} → isEquiv (bit♯ {ℓ} {ℓ'}) → WLEM ℓ
isEquivBit♯→WLEM {ℓ} {ℓ'} h P = lemma (invEq (bit♯ , h) N) (secEq (bit♯ , h) N)
  where
  N : Ω♯ ℓ
  N = (isIrrefutable ⟨ P ⟩ , isProp→ isProp⊥) , null¬ ℓ (⟨ P ⟩ → ⊥₀)
```

<!--en-->
The helper `lemma`{.Agda} transports along the path given by `secEq`{.Agda}: forwards from `tt*`{.Agda} in the first case, and backwards from the double negation of a proof of `P`{.Agda} in the second.
<!--zh-->
辅助函数 `lemma`{.Agda} 沿 `secEq`{.Agda} 给出的路径搬运：第一种情形从 `tt*`{.Agda} 正向搬运，第二种情形把 `P`{.Agda} 的证明的双重否定反向搬运。
<!--ja-->
補助関数 `lemma`{.Agda} は `secEq`{.Agda} の与えるパスに沿って輸送する。第一の場合は `tt*`{.Agda} から順方向に、第二の場合は `P`{.Agda} の証明の二重否定から逆方向に輸送する。
<!--/-->

```agda
  lemma : (b : Lift {ℓ-zero} {ℓ'} Bool) → bit♯ b ≡ N → (⟨ P ⟩ → ⊥₀) ⊎ isIrrefutable ⟨ P ⟩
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
Excluded middle at level `ℓ`{.Agda} removes the distinction that the logic of null propositions draws. Under it, the only irrefutable propositions at level `ℓ`{.Agda} are the true ones, so the tests at level `ℓ`{.Agda} see everything.

**Lemma** (`LEM→isNull`{.Agda}) Under excluded middle at level `ℓ`{.Agda}, every proposition, at any level, is null for level `ℓ`{.Agda}. Decide the irrefutable hypothesis `P`{.Agda}: a proof of it gives the conclusion through `f`{.Agda}, and a refutation is excluded by irrefutability.
<!--zh-->
等级 `ℓ`{.Agda} 上的排中律抹去了零化命题的逻辑所作的区分。在它之下，等级 `ℓ`{.Agda} 上的不可反驳命题只有真命题，所以等级 `ℓ`{.Agda} 上的检验能看见一切。

**引理** (`LEM→isNull`{.Agda}) 在等级 `ℓ`{.Agda} 上的排中律之下，任意等级上的每个命题相对于等级 `ℓ`{.Agda} 都是零化的。判定不可反驳的假设 `P`{.Agda}：它的证明经由 `f`{.Agda} 给出结论，它的反驳则被不可反驳性排除。
<!--ja-->
レベル `ℓ`{.Agda} の排中律は、零化命題の論理が設ける区別を消し去る。そのもとでは、レベル `ℓ`{.Agda} の反論不能な命題は真な命題だけなので、レベル `ℓ`{.Agda} の検査はすべてを見る。

**補題** (`LEM→isNull`{.Agda}) レベル `ℓ`{.Agda} の排中律のもとでは、任意のレベルのすべての命題がレベル `ℓ`{.Agda} に関して零化命題である。反論不能な仮定 `P`{.Agda} を判定すればよい。その証明は `f`{.Agda} を通して結論を与え、その反駁は反論不能性によって排除される。
<!--/-->

```agda
LEM→isNull : ∀ {ℓ ℓ'} → LEM ℓ → (A : hProp ℓ') → isNull ℓ A
LEM→isNull em A P d f = ⊎-rec f (λ np → ⊥₀-rec (d np)) (em P)
```

<!--en-->
An external principle at a higher level gives the same principle at a lower level.

**Lemma** (`lowerLEM`{.Agda}) Excluded middle at level `ℓ-suc ℓ`{.Agda} gives it at level `ℓ`{.Agda}: decide the lift of `P`{.Agda} to level `ℓ-suc ℓ`{.Agda} and carry the decision back along `lower`{.Agda} and `lift`{.Agda}.
<!--zh-->
较高等级上的外部原理给出较低等级上的同一原理。

**引理** (`lowerLEM`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上的排中律给出等级 `ℓ`{.Agda} 上的排中律：判定 `P`{.Agda} 抬升到等级 `ℓ-suc ℓ`{.Agda} 后的命题，再经由 `lower`{.Agda} 与 `lift`{.Agda} 把判定带回来。
<!--ja-->
高いレベルの外部の原理は、低いレベルの同じ原理を与える。

**補題** (`lowerLEM`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} の排中律はレベル `ℓ`{.Agda} の排中律を与える。`P`{.Agda} をレベル `ℓ-suc ℓ`{.Agda} へ持ち上げた命題を判定し、その判定を `lower`{.Agda} と `lift`{.Agda} によって持ち帰ればよい。
<!--/-->

```agda
lowerLEM : ∀ {ℓ} → LEM (ℓ-suc ℓ) → LEM ℓ
lowerLEM {ℓ} em P = ⊎-rec (λ p → inl (lower p)) (λ np → inr λ p → np (lift p))
  (em (Lift {ℓ} {ℓ-suc ℓ} ⟨ P ⟩ , isOfHLevelLift 1 ⟨ P ⟩isProp))
```

<!--en-->
**Lemma** (`lowerWLEM`{.Agda}) Weak excluded middle at level `ℓ-suc ℓ`{.Agda} gives it at level `ℓ`{.Agda}, again by deciding the lift of `P`{.Agda} and carrying the refutation or the irrefutability back along `lift`{.Agda} and `lower`{.Agda}.
<!--zh-->
**引理** (`lowerWLEM`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上的弱排中律给出等级 `ℓ`{.Agda} 上的弱排中律，办法同样是判定 `P`{.Agda} 的抬升，再经由 `lift`{.Agda} 与 `lower`{.Agda} 把反驳或不可反驳性带回来。
<!--ja-->
**補題** (`lowerWLEM`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} の弱排中律はレベル `ℓ`{.Agda} の弱排中律を与える。ここでも `P`{.Agda} の持ち上げを判定し、反駁または反論不能性を `lift`{.Agda} と `lower`{.Agda} によって持ち帰る。
<!--/-->

```agda
lowerWLEM : ∀ {ℓ} → WLEM (ℓ-suc ℓ) → WLEM ℓ
lowerWLEM {ℓ} wem P = ⊎-rec (λ np → inl λ p → np (lift p)) (λ nnp → inr λ np → nnp λ p → np (lower p))
  (wem (Lift {ℓ} {ℓ-suc ℓ} ⟨ P ⟩ , isOfHLevelLift 1 ⟨ P ⟩isProp))
```

<!--en-->
So internal excluded middle is free, while external excluded middle is neither provable nor assumed.
<!--zh-->
所以内部排中律是免费的，而外部排中律既无法证明也不被假设。
<!--ja-->
したがって内部排中律は無償であり、外部の排中律は証明できず仮定もされない。
<!--/-->

<!--en-->
## Small copies

A proposition one level above its tests may still have the same content as a proposition at their level, and then the reasoning above applies to it through that proposition. We express this connection by the type equivalence `A ≃ B`{.Agda} of the foundational vocabulary, which relates types in different universes while preserving their elements and paths.

Given `P : hProp ℓ₁`{.Agda}, Agda does not let us change the level at which `P`{.Agda} lives. What we can ask for is another proposition `Q : hProp ℓ₂`{.Agda} whose underlying type is connected to that of `P`{.Agda} by a [type equivalence]{.term-ref #type-equivalence}.

**Definition** (`hasSize`{.Agda}) We read `hasSize ℓ₂ P`{.Agda} as saying that `P`{.Agda} has size `ℓ₂`{.Agda}, and define it as the dependent pair below. Its first component chooses `Q`{.Agda}, and its second component gives the type equivalence showing that `Q`{.Agda} has exactly the truth content of `P`{.Agda}.
<!--zh-->
## 小副本

比检验高一级的命题，仍可能与检验所在等级上的某个命题内容相同，这时上面的推理就借这个命题适用于它。我们用基础词汇中的类型等价 `A ≃ B`{.Agda} 表达这种联系，它允许两个类型位于不同宇宙，同时保留其中的元素与路径。

给定 `P : hProp ℓ₁`{.Agda}，Agda 不允许我们直接改变 `P`{.Agda} 所在的等级；能够提出的要求，是在目标等级找到另一个命题 `Q : hProp ℓ₂`{.Agda}，使二者的底层类型[类型等价]{.term-ref #type-equivalence}。

**定义** (`hasSize`{.Agda}) 我们把「`P`{.Agda} 具有尺寸 `ℓ₂`{.Agda}」记作 `hasSize ℓ₂ P`{.Agda}，并将其定义为以下依值对：第一分量选出 `Q`{.Agda}，第二分量给出[类型等价]{.term-ref #type-equivalence}，表明 `Q`{.Agda} 与 `P`{.Agda} 具有完全相同的真值内容。
<!--ja-->
## 小さな複製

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
The level of a proposition is a matter of its type, not of its content. A proposition at a higher level that already has a small copy can be decided through that copy, so the reasoning of this chapter applies to it with no assumption. Bounded statements of set theory, which quantify only over the members of a given set, are of this kind: they have small copies, although their types live one level up.

**Construction** (`byCasesˢ`{.Agda} `null→stableˢ`{.Agda}) For a proposition `Q`{.Agda} at any level with a small copy at level `ℓ`{.Agda}:

- `byCasesˢ`{.Agda} proves a null goal by cases on `Q`{.Agda}, applying `byCases₀`{.Agda} to the copy and transporting each branch along the equivalence;
- `null→stableˢ`{.Agda} removes a double negation from `Q`{.Agda} when `Q`{.Agda} is null: the copy is irrefutable under `isIrrefutable ⟨ Q ⟩`{.Agda}, and the nullness of `Q`{.Agda} glues along it.
<!--zh-->
命题的等级取决于它的类型，而不是它的内容。一个更高等级的命题若已经有小副本，就可以借这个副本来判定，于是本章的推理无需任何假设也适用于它。集合论中的有界陈述就属于这一类：它们只量化某个给定集合的元素，因此有小副本，尽管它们的类型位于高一个等级。

**构造** (`byCasesˢ`{.Agda} `null→stableˢ`{.Agda}) 对任意等级上、在等级 `ℓ`{.Agda} 有小副本的命题 `Q`{.Agda}：

- `byCasesˢ`{.Agda} 对 `Q`{.Agda} 分情形证明零化的目标：把 `byCases₀`{.Agda} 用于副本，再沿等价搬运每个分支；
- `null→stableˢ`{.Agda} 在 `Q`{.Agda} 是零化命题时去掉 `Q`{.Agda} 上的双重否定：在 `isIrrefutable ⟨ Q ⟩`{.Agda} 之下副本是不可反驳的，`Q`{.Agda} 的零化性沿它粘合。
<!--ja-->
命題のレベルは、その内容ではなく型によって決まる。より高いレベルの命題でも、すでに小さな複製をもつならば、その複製を通して判定できる。したがって本章の推論が、仮定なしにそれについても使える。集合論の有界な主張はこの種のものである。そのような主張は与えられた集合の要素だけを量化するので、型は一つ上のレベルにあっても小さな複製をもつ。

**構成** (`byCasesˢ`{.Agda} `null→stableˢ`{.Agda}) 任意のレベルの命題 `Q`{.Agda} で、レベル `ℓ`{.Agda} に小さな複製をもつものについて：

- `byCasesˢ`{.Agda} は零化命題であるゴールを `Q`{.Agda} についての場合分けで証明する。複製に `byCases₀`{.Agda} を適用し、各分岐を同値に沿って運ぶ。
- `null→stableˢ`{.Agda} は、`Q`{.Agda} が零化命題であるとき、`Q`{.Agda} から二重否定を外す。`isIrrefutable ⟨ Q ⟩`{.Agda} のもとで複製は反論不能であり、`Q`{.Agda} の零化性がそれに沿って貼り合わせる。
<!--/-->

```agda
byCasesˢ : ∀ {ℓ ℓq ℓ'} (Q : hProp ℓq) → hasSize ℓ Q → (Z : hProp ℓ') → isNull ℓ Z
         → (⟨ Q ⟩ → ⟨ Z ⟩) → ((⟨ Q ⟩ → ⊥₀) → ⟨ Z ⟩) → ⟨ Z ⟩
byCasesˢ Q (R , e) Z nZ f g =
  byCases₀ R Z nZ (λ r → f (invEq e r)) (λ nr → g (λ q → nr (equivFun e q)))
```

<!--en-->
In `null→stableˢ`{.Agda}, a refutation of the copy, composed with the equivalence, refutes `Q`{.Agda}, which `isIrrefutable ⟨ Q ⟩`{.Agda} excludes; the nullness of `Q`{.Agda} then applies along the inverse of the equivalence.
<!--zh-->
在 `null→stableˢ`{.Agda} 中，副本的反驳与等价复合后反驳了 `Q`{.Agda}，而这被 `isIrrefutable ⟨ Q ⟩`{.Agda} 排除；随后 `Q`{.Agda} 的零化性沿等价的逆起作用。
<!--ja-->
`null→stableˢ`{.Agda} では、複製の反駁を同値と合成すると `Q`{.Agda} の反駁になり、これは `isIrrefutable ⟨ Q ⟩`{.Agda} によって排除される。そのうえで `Q`{.Agda} の零化性が同値の逆に沿って働く。
<!--/-->

```agda
null→stableˢ : ∀ {ℓ ℓq} (Q : hProp ℓq) → hasSize ℓ Q → isNull ℓ Q → isIrrefutable ⟨ Q ⟩ → ⟨ Q ⟩
null→stableˢ Q (R , e) nQ nn = nQ R (λ nr → nn (λ q → nr (equivFun e q))) (invEq e)
```

<!--en-->
**Construction** (`excluded-middleˢ`{.Agda} `∥∥♯-small`{.Agda}) Small copies also give decisions and new small copies.

- `excluded-middleˢ`{.Agda} decides a proposition with a small copy in the sheaf existential at level `ℓ`{.Agda}. The sheaf existential is null, so `byCasesˢ`{.Agda} proves it, with a witness in each branch.
- `∥∥♯-small`{.Agda} gives the sheaf existential of a type `X`{.Agda} a small copy, once `X`{.Agda} has maps to and from a type `X'`{.Agda} at level `ℓ`{.Agda}. The copy is the double negation `isIrrefutable X'`{.Agda}. Since a negation is null, `rec♯`{.Agda} proves it from the sheaf existential; conversely, `¬¬→∥∥♯₀`{.Agda} at level `ℓ`{.Agda} returns a sheaf existential of `X'`{.Agda}, which `map♯`{.Agda} carries back to `X`{.Agda}.
<!--zh-->
**构造** (`excluded-middleˢ`{.Agda} `∥∥♯-small`{.Agda}) 小副本还能给出判定与新的小副本。

- `excluded-middleˢ`{.Agda} 在等级 `ℓ`{.Agda} 的层化存在量化中判定一个有小副本的命题。层化存在量化是零化命题，所以 `byCasesˢ`{.Agda} 证明它，每个分支各给一个见证。
- `∥∥♯-small`{.Agda} 在类型 `X`{.Agda} 与等级 `ℓ`{.Agda} 上的类型 `X'`{.Agda} 之间有来回映射时，为 `X`{.Agda} 的层化存在量化提供小副本。副本是双重否定 `isIrrefutable X'`{.Agda}。否定是零化命题，所以 `rec♯`{.Agda} 由层化存在量化证明它；反过来，等级 `ℓ`{.Agda} 上的 `¬¬→∥∥♯₀`{.Agda} 给回 `X'`{.Agda} 的层化存在量化，`map♯`{.Agda} 再把它带回 `X`{.Agda}。
<!--ja-->
**構成** (`excluded-middleˢ`{.Agda} `∥∥♯-small`{.Agda}) 小さな複製からは、判定と新しい小さな複製も得られる。

- `excluded-middleˢ`{.Agda} は、小さな複製をもつ命題をレベル `ℓ`{.Agda} の層化存在量化の中で判定する。層化存在量化は零化命題なので、`byCasesˢ`{.Agda} がそれを証明し、各分岐が証人を与える。
- `∥∥♯-small`{.Agda} は、型 `X`{.Agda} がレベル `ℓ`{.Agda} の型 `X'`{.Agda} との間に行き来する写像をもつとき、`X`{.Agda} の層化存在量化に小さな複製を与える。複製は二重否定 `isIrrefutable X'`{.Agda} である。否定は零化命題なので、`rec♯`{.Agda} が層化存在量化からそれを証明する。逆に、レベル `ℓ`{.Agda} での `¬¬→∥∥♯₀`{.Agda} が `X'`{.Agda} の層化存在量化を返し、`map♯`{.Agda} がそれを `X`{.Agda} へ運ぶ。
<!--/-->

```agda
excluded-middleˢ : ∀ {ℓ ℓq} (Q : hProp ℓq) → hasSize ℓ Q → ∥ ⟨ Q ⟩ ⊎ (⟨ Q ⟩ → ⊥₀) ∥♯[ ℓ ]
excluded-middleˢ {ℓ} Q sQ =
  byCasesˢ Q sQ ∥ ⟨ Q ⟩ ⊎ (⟨ Q ⟩ → ⊥₀) ∥♯ₚ[ ℓ ] (null∥∥♯ _) (λ q → ∣ inl q ∣♯) (λ nq → ∣ inr nq ∣♯)
```

<!--en-->
The copy in `∥∥♯-small`{.Agda} and the sheaf existential are both propositions, so the two maps give the equivalence (`propBiimpl→Equiv`{.Agda}).
<!--zh-->
`∥∥♯-small`{.Agda} 中的副本与层化存在量化都是命题，所以两个方向的映射就给出等价 (`propBiimpl→Equiv`{.Agda})。
<!--ja-->
`∥∥♯-small`{.Agda} の複製と層化存在量化はどちらも命題なので、二つの向きの写像が同値を与える (`propBiimpl→Equiv`{.Agda})。
<!--/-->

```agda
∥∥♯-small : ∀ {ℓ ℓx} {X : Type ℓx} (X' : Type ℓ) → (X → X') → (X' → X) → hasSize ℓ ∥ X ∥♯ₚ[ ℓ ]
∥∥♯-small {ℓ} X' f g = (isIrrefutable X' , isProp→ isProp⊥) , propBiimpl→Equiv squash♯ (isProp→ isProp⊥)
  (rec♯ (isIrrefutable X' , isProp→ isProp⊥) (null¬ ℓ (X' → ⊥₀)) λ x k → k (f x)) (λ nn → map♯ g (¬¬→∥∥♯₀ nn))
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
nullHasSize A nA P d f = (((p : ⟨ P ⟩) → ⟨ f p .fst ⟩) , isPropΠ λ p → ⟨ f p .fst ⟩isProp)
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
decided-small : ∀ {ℓ ℓx} (X : hProp ℓx) → isNull ℓ X → ∥ ⟨ X ⟩ ⊎ (⟨ X ⟩ → ⊥₀) ∥♯[ ℓ ] → hasSize ℓ X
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
  yes x = (⊤* , isProp⊤*) , propBiimpl→Equiv ⟨ X ⟩isProp isProp⊤* (λ _ → tt*) (λ _ → x)
  no : (⟨ X ⟩ → ⊥₀) → hasSize ℓ X
  no nx = (⊥* , isProp⊥*) , propBiimpl→Equiv ⟨ X ⟩isProp isProp⊥* (λ x → ⊥₀-rec (nx x)) ⊥*-rec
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
  open Connectives {ℓ} {ℓ-suc ℓ} using ( _∧_; _∨̃_; _⇒_ )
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
**Lemma** (`∧-small`{.Agda}) A conjunction of truth values with small copies has the product of the copies as its copy. The maps act on each component through the given equivalences.
<!--zh-->
**引理** (`∧-small`{.Agda}) 有小副本的真值之合取，以副本的积为副本。映射经由给定的等价逐分量作用。
<!--ja-->
**補題** (`∧-small`{.Agda}) 小さな複製をもつ真理値の連言は、複製の積を複製にもつ。写像は与えられた同値を通して各成分に働く。
<!--/-->

```agda
    ∧-small : (P Q : Ω♯⁺ ℓ) → hasSize ℓ (P .fst) → hasSize ℓ (Q .fst) → hasSize ℓ ((P ∧ Q) .fst)
    ∧-small P Q sP sQ = sizeBy (P ∧ Q) ((⟨ sP .fst ⟩ × ⟨ sQ .fst ⟩) , isProp× ⟨ sP .fst ⟩isProp ⟨ sQ .fst ⟩isProp)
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
**Lemma** (`⇒-small`{.Agda}) An implication between truth values with small copies has the function type between the copies as its copy. A function is translated by composing with the equivalence on one side and its inverse on the other.
<!--zh-->
**引理** (`⇒-small`{.Agda}) 有小副本的真值之间的蕴涵，以副本之间的函数类型为副本。函数的翻译是在一侧复合等价、在另一侧复合它的逆。
<!--ja-->
**補題** (`⇒-small`{.Agda}) 小さな複製をもつ真理値の間の含意は、複製の間の関数型を複製にもつ。関数は、一方の側で同値を、もう一方の側でその逆を合成して翻訳する。
<!--/-->

```agda
    ⇒-small : (P Q : Ω♯⁺ ℓ) → hasSize ℓ (P .fst) → hasSize ℓ (Q .fst) → hasSize ℓ ((P ⇒ Q) .fst)
    ⇒-small P Q sP sQ = sizeBy (P ⇒ Q) ((⟨ sP .fst ⟩ → ⟨ sQ .fst ⟩) , isProp→ ⟨ sQ .fst ⟩isProp)
      (λ h q → equivFun (sQ .snd) (h (invEq (sP .snd) q)))
      (λ k a → invEq (sQ .snd) (k (equivFun (sP .snd) a)))
```

</div>
</details>

<!--en-->
## Truth values one level up, tested at their own level

Everything above holds for propositions tested at their own level, and for propositions with a small copy there. Set theory needs more. Its sets live at level `ℓ-suc ℓ`{.Agda}, so a quantification over all sets is a proposition at level `ℓ-suc ℓ`{.Agda}, and nothing in this chapter gives it a small copy. The irrefutable hypotheses cannot follow the truth values up. The gluing constructor of the sheaf existential `∥ X ∥♯[ ℓ ]`{.Agda} quantifies over `hProp ℓ`{.Agda}, so the sheaf existential already lies at level `ℓ-suc ℓ`{.Agda}; a constructor gluing along `hProp (ℓ-suc ℓ)`{.Agda} would lie at level `ℓ-suc (ℓ-suc ℓ)`{.Agda}. Raising everything by one level reproduces the same gap one level higher. As long as disjunction and existence are sheaf existentials, the truth values of set theory therefore sit one level above the irrefutable hypotheses that test them. A proposition there without a small copy cannot serve as a test, and `¬¬→∥∥♯₀`{.Agda}, `excluded-middle₀`{.Agda} and `byCasesˢ`{.Agda}, which all glue along a proposition at the level of the tests, no longer apply to it.
<!--zh-->
## 在自身等级上检验的高一级真值

以上的一切，对在自身等级上接受检验的命题成立，对在那里有小副本的命题也成立。集合论需要更多。它的集合位于等级 `ℓ-suc ℓ`{.Agda}，所以对所有集合的量化是等级 `ℓ-suc ℓ`{.Agda} 上的命题，而本章没有任何东西为它提供小副本。不可反驳的假设无法随真值一起升级。层化存在量化 `∥ X ∥♯[ ℓ ]`{.Agda} 的粘合构造子量化 `hProp ℓ`{.Agda}，所以层化存在量化已经位于等级 `ℓ-suc ℓ`{.Agda}；一个沿 `hProp (ℓ-suc ℓ)`{.Agda} 粘合的构造子则会位于等级 `ℓ-suc (ℓ-suc ℓ)`{.Agda}。把一切都升高一级，只会在高一级处重现同样的缺口。因此，只要析取与存在仍取层化存在量化，集合论的真值就比检验它们的不可反驳假设高一个等级。那里没有小副本的命题不能充当检验，而 `¬¬→∥∥♯₀`{.Agda}、`excluded-middle₀`{.Agda} 与 `byCasesˢ`{.Agda} 都沿检验所在等级上的命题粘合，对它不再适用。
<!--ja-->
## 自分のレベルで検査される一つ上の真理値

ここまでのことはすべて、自分自身のレベルで検査される命題と、そこに小さな複製をもつ命題について成り立つ。集合論にはそれ以上が要る。その集合はレベル `ℓ-suc ℓ`{.Agda} にあるので、すべての集合にわたる量化はレベル `ℓ-suc ℓ`{.Agda} の命題であり、本章のどれもそれに小さな複製を与えない。反論不能な仮定は真理値と一緒に上がることができない。層化存在量化 `∥ X ∥♯[ ℓ ]`{.Agda} の貼り合わせの構成子は `hProp ℓ`{.Agda} を量化するので、層化存在量化はすでにレベル `ℓ-suc ℓ`{.Agda} にある。`hProp (ℓ-suc ℓ)`{.Agda} に沿って貼り合わせる構成子は、レベル `ℓ-suc (ℓ-suc ℓ)`{.Agda} にあることになる。すべてを一つ上げても、同じ隔たりが一つ上で再現されるだけである。したがって、選言と存在が層化存在量化である限り、集合論の真理値は、それを検査する反論不能な仮定より一つ上のレベルにある。そこで小さな複製をもたない命題は検査になれず、検査のレベルの命題に沿って貼り合わせる `¬¬→∥∥♯₀`{.Agda}、`excluded-middle₀`{.Agda}、`byCasesˢ`{.Agda} は、それにはもう使えない。
<!--/-->

<!--en-->
This gap lies between two levels: the truth values `Ω♯⁺ ℓ`{.Agda} sit at level `ℓ-suc ℓ`{.Agda}, and their tests at level `ℓ`{.Agda}. Nothing forces the tests to stay below. The propositions at level `ℓ-suc ℓ`{.Agda} that are null for the irrefutable propositions at their own level are the small truth values of the next level, `Ω♯ (ℓ-suc ℓ)`{.Agda}, and everything this chapter proved at a single level applies to them. The truth values of set theory are taken here. It remains to choose their connectives, and one principle chooses all of them. Each connective applies a type former, the product, the function type, the dependent function type, negation, the sum type or the Σ type, and then reflects the resulting type back into the truth values. At a single level this reflection is double negation, and on a type that is already a truth value it changes nothing. Products, function types and dependent function types of truth values are again truth values, so conjunction, implication, negation and universal quantification are the type formers themselves, exactly as in `Connectives`{.Agda}. A sum or a Σ type of truth values is in general not even a proposition, so disjunction and existence are the double negations of a sum and of a Σ type. Reading logic in `Ω♯ (ℓ-suc ℓ)`{.Agda} with these connectives is the book's [stable reading]{.term-intro #stable-reading}: from now on every statement about sets is understood in it. Its disjunction and existence are those of the negative translation of Gödel and Gentzen. The sheaf existentials of `Connectives`{.Agda} would give equivalent disjunction and existence, but they quantify over the tests and therefore lie one level higher, at level `ℓ-suc (ℓ-suc ℓ)`{.Agda}.

**Lemma** (`null→stable`{.Agda}) A proposition that is null for the irrefutable propositions at its own level is stable. Write the truth value as a proposition `A`{.Agda} with its nullness `nA`{.Agda}. Under a proof of `isIrrefutable ⟨ A ⟩`{.Agda}, the proposition `A`{.Agda} is itself an irrefutable test at the right level, and `nA`{.Agda} glues the identity map from `A`{.Agda} to `A`{.Agda} to a proof of `A`{.Agda}.
<!--zh-->
这个缺口位于两个等级之间：真值 `Ω♯⁺ ℓ`{.Agda} 位于等级 `ℓ-suc ℓ`{.Agda}，检验它们的命题却位于等级 `ℓ`{.Agda}。没有什么迫使检验停留在低一级。等级 `ℓ-suc ℓ`{.Agda} 上相对于自身等级的不可反驳命题为零化的命题，就是下一个等级的小真值 `Ω♯ (ℓ-suc ℓ)`{.Agda}，本章在同一等级上证明的一切都适用于它们。集合论的真值就取在这里。剩下的是为它们选定联结词，而一条原理就选定了全部联结词。每个联结词先作用一个类型构造，即积、函数类型、依值函数类型、否定、和类型或 Σ 类型，再把所得的类型反射回真值之中。在同一个等级上，这个反射就是双重否定；对本身已是真值的类型，它什么也不改变。真值的积、函数类型与依值函数类型仍是真值，所以合取、蕴涵、否定与全称量化就是类型构造本身，与 `Connectives`{.Agda} 中完全相同。真值的和类型或 Σ 类型一般连命题都不是，所以析取与存在是和类型与 Σ 类型的双重否定。用这些联结词在 `Ω♯ (ℓ-suc ℓ)`{.Agda} 中读逻辑，就是本书的[稳定读法]{.term-intro #stable-reading}：此后关于集合的每个陈述，都按它来理解。它的析取与存在正是 Gödel 与 Gentzen 的否定翻译所用的形式。`Connectives`{.Agda} 中的层化存在量化也会给出等价的析取与存在，但它们量化检验，因而高出一级，位于等级 `ℓ-suc (ℓ-suc ℓ)`{.Agda}。

**引理** (`null→stable`{.Agda}) 相对于自身等级的不可反驳命题为零化的命题是稳定命题。把真值写成命题 `A`{.Agda} 及其零化性 `nA`{.Agda}。在 `isIrrefutable ⟨ A ⟩`{.Agda} 的证明之下，命题 `A`{.Agda} 本身就是恰当等级上的不可反驳检验，`nA`{.Agda} 把从 `A`{.Agda} 到 `A`{.Agda} 的恒等映射粘合成 `A`{.Agda} 的证明。
<!--ja-->
この隔たりは二つのレベルの間にある。真理値 `Ω♯⁺ ℓ`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} にあり、その検査はレベル `ℓ`{.Agda} にある。検査を下にとどめておく必要はない。レベル `ℓ-suc ℓ`{.Agda} の命題で、自分のレベルの反論不能な命題に関して零化命題であるものは、次のレベルの小さな真理値 `Ω♯ (ℓ-suc ℓ)`{.Agda} であり、本章が同じレベルで示したことはすべてそれに当てはまる。集合論の真理値はここにとる。残るのはその結合子を選ぶことであり、一つの原理がそのすべてを選ぶ。各結合子は、積、関数型、依存関数型、否定、直和型、Σ 型のいずれかの型の構成を施し、得られた型を真理値の中へ反射し戻す。同じレベルではこの反射は二重否定であり、すでに真理値である型に対しては何も変えない。真理値の積、関数型、依存関数型はふたたび真理値なので、連言、含意、否定、全称量化は型の構成そのものであり、`Connectives`{.Agda} のものとまったく同じである。真理値の直和型や Σ 型は一般に命題ですらないので、選言と存在は直和型と Σ 型の二重否定である。これらの結合子を用いて `Ω♯ (ℓ-suc ℓ)`{.Agda} で論理を読むことを、本書の[安定な読み方]{.term-intro #stable-reading}と呼ぶ。以後、集合についての主張はすべてこれに従って理解する。その選言と存在は、Gödel と Gentzen の否定翻訳のものである。`Connectives`{.Agda} の層化存在量化も同値な選言と存在を与えるが、それらは検査を量化するので一つ上のレベル `ℓ-suc (ℓ-suc ℓ)`{.Agda} にある。

**補題** (`null→stable`{.Agda}) 自分のレベルの反論不能な命題に関して零化命題である命題は安定である。真理値を命題 `A`{.Agda} とその零化性 `nA`{.Agda} の対として書く。`isIrrefutable ⟨ A ⟩`{.Agda} の証明のもとでは、命題 `A`{.Agda} 自身が適切なレベルの反論不能な検査であり、`nA`{.Agda} が `A`{.Agda} から `A`{.Agda} への恒等写像を貼り合わせて `A`{.Agda} の証明にする。
<!--/-->

```agda
null→stable : ∀ {ℓ} (Q : Ω♯ ℓ) → isIrrefutable ⟨ Q ⟩♯ → ⟨ Q ⟩♯
null→stable (A , nA) nn = nA A nn (λ a → a)
```

<!--en-->
Conversely every stable proposition is null (`stable→null`{.Agda}), so `Ω♯ (ℓ-suc ℓ)`{.Agda} consists exactly of the stable propositions at level `ℓ-suc ℓ`{.Agda}. The reflection needs no particular level: it sends a type at any level `ℓ`{.Agda} to a small truth value of the same level.

**Construction** (`¬¬♯`{.Agda}) The reflection `¬¬♯ X`{.Agda} of a type `X`{.Agda} at level `ℓ`{.Agda} into `Ω♯ ℓ`{.Agda} is its double negation `isIrrefutable X`{.Agda}. A negation is a proposition whatever the negated type, and it is null at every level (`null¬`{.Agda}), so this is a truth value, and no truncation is needed: the double negation already forgets the choice that a sum or a Σ type records. Its proofs are the hypotheses of `¬¬→∥∥♯₀`{.Agda}.
<!--zh-->
反过来，每个稳定命题都是零化命题 (`stable→null`{.Agda})，所以 `Ω♯ (ℓ-suc ℓ)`{.Agda} 恰好由等级 `ℓ-suc ℓ`{.Agda} 上的稳定命题组成。反射不需要特定的等级：它把任意等级 `ℓ`{.Agda} 上的类型送到同一等级的小真值。

**构造** (`¬¬♯`{.Agda}) 等级 `ℓ`{.Agda} 上的类型 `X`{.Agda} 到 `Ω♯ ℓ`{.Agda} 中的反射 `¬¬♯ X`{.Agda}，就是它的双重否定 `isIrrefutable X`{.Agda}。无论被否定的类型是什么，否定都是命题，而且在每个等级上都是零化命题 (`null¬`{.Agda})，所以它是真值，并且不需要截断：双重否定已经忘掉了和类型或 Σ 类型所记录的选择。它的证明正是 `¬¬→∥∥♯₀`{.Agda} 的假设。
<!--ja-->
逆に、すべての安定な命題は零化命題である (`stable→null`{.Agda})。したがって `Ω♯ (ℓ-suc ℓ)`{.Agda} はちょうどレベル `ℓ-suc ℓ`{.Agda} の安定な命題からなる。反射は特定のレベルを必要としない。任意のレベル `ℓ`{.Agda} の型を、同じレベルの小さな真理値に送る。

**構成** (`¬¬♯`{.Agda}) レベル `ℓ`{.Agda} の型 `X`{.Agda} の `Ω♯ ℓ`{.Agda} への反射 `¬¬♯ X`{.Agda} は、その二重否定 `isIrrefutable X`{.Agda} である。否定される型が何であっても否定は命題であり、どのレベルでも零化命題である (`null¬`{.Agda}) ので、これは真理値であり、切り詰めは要らない。二重否定は、直和型や Σ 型が記録する選択をすでに忘れている。その証明は、まさに `¬¬→∥∥♯₀`{.Agda} の仮定である。
<!--/-->

```agda
¬¬♯ : ∀ {ℓ} → Type ℓ → Ω♯ ℓ
¬¬♯ {ℓ} X = (isIrrefutable X , isProp→ isProp⊥) , null¬ ℓ (X → ⊥₀)
```

<!--en-->
The reflection gives the two connectives in which the stable reading differs from `Connectives`{.Agda}: disjunction and existence. The book marks these notions, and only these, on the symbol. A tilde marks the strong form, the sheafified one that `Connectives`{.Agda} provides with `_∨̃_`{.Agda} and `∃̃[]-syntax`{.Agda}; a bar marks the weak form, the double negation `¬¬♯`{.Agda}. Conjunction, implication, negation and universal quantification are the same functions in both forms, so they keep the single names `_∧_`{.Agda}, `_⇒_`{.Agda}, `¬_`{.Agda} and `∀[]-syntax`{.Agda} of `Connectives`{.Agda}. The notions that later chapters build from disjunction and existence carry the same marks.

**Construction** (`_∨̄_`{.Agda}) Disjunction in the stable reading is the reflection of the sum of the two underlying types. It and the existence below take the precedences of their strong counterparts.
<!--zh-->
反射给出稳定读法与 `Connectives`{.Agda} 不同的两个联结词：析取与存在。本书只在这两个概念的符号上加标记。波浪号表示强形式，即 `Connectives`{.Agda} 用 `_∨̃_`{.Agda} 与 `∃̃[]-syntax`{.Agda} 提供的层化形式；横线表示弱形式，即双重否定 `¬¬♯`{.Agda}。合取、蕴涵、否定与全称量化在两种形式中是同一个函数，所以保留 `Connectives`{.Agda} 中唯一的名字 `_∧_`{.Agda}、`_⇒_`{.Agda}、`¬_`{.Agda} 与 `∀[]-syntax`{.Agda}。后面各章由析取与存在构成的概念也沿用同样的标记。

**构造** (`_∨̄_`{.Agda}) 稳定读法中的析取是两个底层类型之和的反射。它与下面的存在取与强形式中对应者相同的优先级。
<!--ja-->
反射は、安定な読み方が `Connectives`{.Agda} と異なる二つの結合子、すなわち選言と存在を与える。本書はこれらの概念にだけ、記号の上の印をつける。波線は強い形、すなわち `Connectives`{.Agda} が `_∨̃_`{.Agda} と `∃̃[]-syntax`{.Agda} で与える層化された形を表し、横線は弱い形、すなわち二重否定 `¬¬♯`{.Agda} を表す。連言、含意、否定、全称量化は二つの形で同じ関数なので、`Connectives`{.Agda} の一つの名前 `_∧_`{.Agda}、`_⇒_`{.Agda}、`¬_`{.Agda}、`∀[]-syntax`{.Agda} をそのまま使う。後の章が選言と存在から作る概念も、同じ印を受け継ぐ。

**構成** (`_∨̄_`{.Agda}) 安定な読み方の選言は、二つの基礎型の直和型の反射である。これと次の存在は、強い形で対応するものと同じ優先順位をとる。
<!--/-->

```agda
infixr 12 _∨̄_
infix  2 ∃̄[]-syntax ∃̄[∶]-syntax
_∨̄_ : ∀ {ℓ} → Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
A ∨̄ B = ¬¬♯ (⟨ A ⟩♯ ⊎ ⟨ B ⟩♯)
```

<!--en-->
**Construction** (`∃̄[]-syntax`{.Agda}) Existence in the stable reading is the reflection of the dependent pair type. As in `Connectives`{.Agda}, `∃̄[∶]-syntax`{.Agda} is the same function under another name, for the notation that states the type.
<!--zh-->
**构造** (`∃̄[]-syntax`{.Agda}) 稳定读法中的存在是依值对类型的反射。与 `Connectives`{.Agda} 中一样，`∃̄[∶]-syntax`{.Agda} 是换了名字的同一个函数，用于写明类型的记法。
<!--ja-->
**構成** (`∃̄[]-syntax`{.Agda}) 安定な読み方の存在は、依存対型の反射である。`Connectives`{.Agda} と同じく、`∃̄[∶]-syntax`{.Agda} は型を明示する記法のための、名前を変えた同じ関数である。
<!--/-->

```agda
∃̄[]-syntax ∃̄[∶]-syntax : ∀ {ℓ} {X : Type ℓ} → (X → Ω♯ ℓ) → Ω♯ ℓ
∃̄[]-syntax {X = X} F = ¬¬♯ (Σ[ x ∶ X ] ⟨ F x ⟩♯)
∃̄[∶]-syntax = ∃̄[]-syntax
```

<!--en-->
The syntax declarations attach the notations `∃̄[ x ] P`{.Agda} and `∃̄[ x ∶ X ] P`{.Agda}, as `Connectives`{.Agda} does for the sheaf existential.
<!--zh-->
syntax 声明附加记法 `∃̄[ x ] P`{.Agda} 与 `∃̄[ x ∶ X ] P`{.Agda}，与 `Connectives`{.Agda} 对层化存在量化的处理相同。
<!--ja-->
syntax 宣言が記法 `∃̄[ x ] P`{.Agda} と `∃̄[ x ∶ X ] P`{.Agda} を与える。`Connectives`{.Agda} が層化存在量化について行うのと同じである。
<!--/-->

```agda
syntax ∃̄[]-syntax (λ x → P) = ∃̄[ x ] P
syntax ∃̄[∶]-syntax {X = X} (λ x → P) = ∃̄[ x ∶ X ] P
```

<!--en-->
**Lemma** (`¬¬♯-stable`{.Agda}) On a small truth value the reflection changes nothing: reflecting the underlying type of `Q`{.Agda} gives `Q`{.Agda} back. A proof `q`{.Agda} of `Q`{.Agda} refutes every refutation `nq`{.Agda} by `nq q`{.Agda}. Conversely `Q`{.Agda} is stable (`null→stable`{.Agda}), which is the other direction.
<!--zh-->
**引理** (`¬¬♯-stable`{.Agda}) 在小真值上，反射什么也不改变：反射 `Q`{.Agda} 的底层类型，得到的仍是 `Q`{.Agda}。`Q`{.Agda} 的证明 `q`{.Agda} 以 `nq q`{.Agda} 反驳每个反驳 `nq`{.Agda}。反过来，`Q`{.Agda} 是稳定的 (`null→stable`{.Agda})，这正是另一个方向。
<!--ja-->
**補題** (`¬¬♯-stable`{.Agda}) 小さな真理値の上では、反射は何も変えない。`Q`{.Agda} の基礎型を反射すると `Q`{.Agda} に戻る。`Q`{.Agda} の証明 `q`{.Agda} は、どの反駁 `nq`{.Agda} も `nq q`{.Agda} によって反駁する。逆に `Q`{.Agda} は安定であり (`null→stable`{.Agda})、これがもう一方の向きである。
<!--/-->

```agda
¬¬♯-stable : ∀ {ℓ} (Q : Ω♯ ℓ) → ¬¬♯ ⟨ Q ⟩♯ ≡ Q
¬¬♯-stable Q = Ω♯≡ (null→stable Q) (λ q nq → nq q)
```

<!--en-->
The reflection of a product, a function type or a dependent function type of truth values is therefore that type itself, which is why four of the connectives need no reflection. For a sum and a Σ type the reflection matters, and at a single level it agrees with the sheaf existential.

**Lemma** (`¬¬♯≃∥∥♯`{.Agda}) For a type `X`{.Agda} at level `ℓ`{.Agda}, the reflection `¬¬♯ X`{.Agda} holds exactly when the sheaf existential `∥ X ∥♯[ ℓ ]`{.Agda} does. Both sides are propositions, so maps in the two directions give the equivalence: `¬¬→∥∥♯₀`{.Agda} from the first section of this chapter, and `∥∥♯→¬¬`{.Agda} from the preceding chapter. The two sides differ in level: the reflection stays at level `ℓ`{.Agda}, while the sheaf existential lies at level `ℓ-suc ℓ`{.Agda}. Applied to a sum and to a Σ type, the lemma says that the disjunction and existence of the stable reading agree with the sheaf disjunction and existence at the same level.
<!--zh-->
因此，真值的积、函数类型或依值函数类型的反射就是该类型本身，这正是四个联结词不需要反射的原因。对和类型与 Σ 类型，反射是必要的，而在同一个等级上，它与层化存在量化一致。

**引理** (`¬¬♯≃∥∥♯`{.Agda}) 对等级 `ℓ`{.Agda} 上的类型 `X`{.Agda}，反射 `¬¬♯ X`{.Agda} 成立，恰好当层化存在量化 `∥ X ∥♯[ ℓ ]`{.Agda} 成立。两边都是命题，所以两个方向的映射给出等价：一个方向是本章第一节的 `¬¬→∥∥♯₀`{.Agda}，另一个方向是上一章的 `∥∥♯→¬¬`{.Agda}。两边所在的等级不同：反射留在等级 `ℓ`{.Agda}，层化存在量化则位于等级 `ℓ-suc ℓ`{.Agda}。把这个引理用于和类型与 Σ 类型，就得到：稳定读法的析取与存在，与同一等级上层化的析取与存在一致。
<!--ja-->
したがって、真理値の積、関数型、依存関数型の反射はその型自身であり、四つの結合子に反射が要らないのはこのためである。直和型と Σ 型では反射が意味をもち、同じレベルではそれは層化存在量化と一致する。

**補題** (`¬¬♯≃∥∥♯`{.Agda}) レベル `ℓ`{.Agda} の型 `X`{.Agda} について、反射 `¬¬♯ X`{.Agda} が成り立つのは、ちょうど層化存在量化 `∥ X ∥♯[ ℓ ]`{.Agda} が成り立つときである。両辺は命題なので、二つの向きの写像が同値を与える。一方の向きは本章の最初の節の `¬¬→∥∥♯₀`{.Agda} であり、もう一方の向きは前章の `∥∥♯→¬¬`{.Agda} である。両辺はレベルが異なる。反射はレベル `ℓ`{.Agda} にとどまり、層化存在量化はレベル `ℓ-suc ℓ`{.Agda} にある。この補題を直和型と Σ 型に適用すると、安定な読み方の選言と存在は、同じレベルの層化された選言と存在と一致する。
<!--/-->

```agda
¬¬♯≃∥∥♯ : ∀ {ℓ} (X : Type ℓ) → ⟨ ¬¬♯ X ⟩♯ ≃ ∥ X ∥♯[ ℓ ]
¬¬♯≃∥∥♯ X = propBiimpl→Equiv ⟨ ¬¬♯ X .fst ⟩isProp squash♯ ¬¬→∥∥♯₀ ∥∥♯→¬¬
```

<!--en-->
The theorem of this section concerns the stable reading at level `ℓ-suc ℓ`{.Agda}, so a module fixes the level `ℓ`{.Agda}.
<!--zh-->
本节的定理涉及等级 `ℓ-suc ℓ`{.Agda} 上的稳定读法，所以一个模块固定等级 `ℓ`{.Agda}。
<!--ja-->
本節の定理はレベル `ℓ-suc ℓ`{.Agda} の安定な読み方にかかわるので、モジュールがレベル `ℓ`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ : Level} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Negation in the stable reading is `¬_`{.Agda} of `Connectives`{.Agda} with both levels at `ℓ-suc ℓ`{.Agda}: implication into falsity, which needs no reflection.
<!--zh-->
稳定读法中的否定是两个等级都为 `ℓ-suc ℓ`{.Agda} 的 `Connectives`{.Agda} 中的 `¬_`{.Agda}：到假的蕴涵，它不需要反射。
<!--ja-->
安定な読み方の否定は、二つのレベルをともに `ℓ-suc ℓ`{.Agda} とした `Connectives`{.Agda} の `¬_`{.Agda} である。偽への含意であり、反射は要らない。
<!--/-->

```agda
  open Connectives {ℓ-suc ℓ} {ℓ-suc ℓ} using ( ¬_ )
```

<!--en-->
**Theorem** (`classical`{.Agda}) In the stable reading, every truth value `Q`{.Agda} satisfies excluded middle with no assumption: the weak disjunction `Q ∨̄ ¬ Q`{.Agda}, the reflection of the sum of `Q`{.Agda} and its negation `¬ Q`{.Agda}, holds. This is internal excluded middle at level `ℓ-suc ℓ`{.Agda}: `excluded-middle₀`{.Agda} gives the sheaf disjunction at that level, and `¬¬♯≃∥∥♯`{.Agda} turns it into the reflected one.
<!--zh-->
**定理** (`classical`{.Agda}) 在稳定读法中，每个真值 `Q`{.Agda} 都无需任何假设地满足排中律：弱析取 `Q ∨̄ ¬ Q`{.Agda}，即 `Q`{.Agda} 与其否定 `¬ Q`{.Agda} 的和类型的反射，成立。这就是等级 `ℓ-suc ℓ`{.Agda} 上的内部排中律：`excluded-middle₀`{.Agda} 给出该等级上层化的析取，`¬¬♯≃∥∥♯`{.Agda} 再把它变成反射的形式。
<!--ja-->
**定理** (`classical`{.Agda}) 安定な読み方では、すべての真理値 `Q`{.Agda} が仮定なしに排中律を満たす。すなわち `Q`{.Agda} とその否定 `¬ Q`{.Agda} の直和型の反射である弱い選言 `Q ∨̄ ¬ Q`{.Agda} が成り立つ。これはレベル `ℓ-suc ℓ`{.Agda} での内部排中律である。`excluded-middle₀`{.Agda} がそのレベルの層化された選言を与え、`¬¬♯≃∥∥♯`{.Agda} がそれを反射の形に変える。
<!--/-->

```agda
  classical : (Q : Ω♯ (ℓ-suc ℓ)) → ⟨ Q ∨̄ ¬ Q ⟩♯
  classical Q = invEq (¬¬♯≃∥∥♯ (⟨ Q ⟩♯ ⊎ ⟨ ¬ Q ⟩♯)) (excluded-middle₀ Q)
```

</div>
</details>

<!--en-->
At level `ℓ-suc ℓ`{.Agda}, besides the stable propositions, one also meets the null propositions `Ω♯⁺ ℓ`{.Agda} of the preceding chapter. The two differ only in the level of their tests, but their roles differ.

| Truth values | Tested at level | Disjunction and existence | Excluded middle | Role |
| --- | --- | --- | --- | --- |
| `Ω♯⁺ ℓ`{.Agda} | `ℓ`{.Agda} | `_∨̃_`{.Agda}, `∃̃[]-syntax`{.Agda}: sheaf existentials at level `ℓ`{.Agda} | not given by this chapter | the strong form, given by constructions |
| `Ω♯ (ℓ-suc ℓ)`{.Agda} | `ℓ-suc ℓ`{.Agda} | `_∨̄_`{.Agda}, `∃̄[]-syntax`{.Agda}: double negations (`¬¬♯`{.Agda}) | free (`classical`{.Agda}) | the truth values of set theory |
: The truth values of set theory are the stable propositions and obey classical logic at no cost; the null propositions tested one level lower are their strong form

Both rows follow the same principle of the chapter on double-negation sheaves: a connective is the reflection of its type former, and only the reflection of a sum and of a Σ type depends on the level of the tests. Tested one level down, the reflection is the sheaf existential `∥ X ∥♯[ ℓ ]`{.Agda}; tested at the same level, it is `¬¬♯`{.Agda}. But the two rows are not two logics. Set theory has one kind of truth value, the stable propositions of the second row. The first row is the strong form of the same propositions: a null proposition `A`{.Agda} tested one level down implies its double negation `¬¬♯ ⟨ A ⟩♯`{.Agda}, the corresponding stable truth value. Constructions often provide the strong form directly, for example an existence expressed by the sheaf existential, which eliminates into null goals and gives data when the solution is unique. The converse, from a stable truth value back to the strong form, is in general not free. The book therefore states the results of set theory only in the stable reading; in proofs, wherever a construction already gives the strong form, it keeps the strong form until the weak form is needed. The marks introduced with `_∨̄_`{.Agda} record exactly this: a tilde on the strong form, a bar on the weak form.
<!--zh-->
在等级 `ℓ-suc ℓ`{.Agda} 上，除了稳定命题，还会遇到上一章的零化命题 `Ω♯⁺ ℓ`{.Agda}。两者只差在检验所在的等级，地位却不同。

| 真值 | 检验所在等级 | 析取与存在 | 排中律 | 角色 |
| --- | --- | --- | --- | --- |
| `Ω♯⁺ ℓ`{.Agda} | `ℓ`{.Agda} | `_∨̃_`{.Agda}、`∃̃[]-syntax`{.Agda}：等级 `ℓ`{.Agda} 的层化存在量化 | 本章不提供 | 强形式，由构造给出 |
| `Ω♯ (ℓ-suc ℓ)`{.Agda} | `ℓ-suc ℓ`{.Agda} | `_∨̄_`{.Agda}、`∃̄[]-syntax`{.Agda}：双重否定 (`¬¬♯`{.Agda}) | 免费成立 (`classical`{.Agda}) | 集合论的真值 |
: 集合论的真值是稳定命题，无需代价地服从经典逻辑；低一级检验的零化命题是它们的强形式

两行遵循双重否定层一章的同一条原理：联结词是其类型构造的反射，只有和类型与 Σ 类型的反射取决于检验所在的等级。低一级检验时，反射是层化存在量化 `∥ X ∥♯[ ℓ ]`{.Agda}；同级检验时，反射是 `¬¬♯`{.Agda}。但两行并不是两种逻辑。集合论的真值只有一种，就是第二行的稳定命题。第一行是同一类命题的强形式：低一级检验的零化命题 `A`{.Agda} 推出它的双重否定 `¬¬♯ ⟨ A ⟩♯`{.Agda}，也就是对应的稳定真值。构造常常直接给出强形式，例如用层化存在量化表达的存在，它可以消去到零化的目标，并在解唯一时给出数据。反方向，从稳定真值回到强形式，一般不是免费的。所以本书只用稳定读法陈述集合论的结论；在证明中，凡是构造已经给出强形式的地方，就保留强形式，直到需要它的弱形式时再转过去。随 `_∨̄_`{.Agda} 引入的标记记录的正是这一点：波浪号标在强形式上，横线标在弱形式上。
<!--ja-->
レベル `ℓ-suc ℓ`{.Agda} では、安定な命題のほかに、前章の零化命題 `Ω♯⁺ ℓ`{.Agda} にも出会う。両者は検査のレベルだけが異なるが、役割は異なる。

| 真理値 | 検査のレベル | 選言と存在 | 排中律 | 役割 |
| --- | --- | --- | --- | --- |
| `Ω♯⁺ ℓ`{.Agda} | `ℓ`{.Agda} | `_∨̃_`{.Agda}、`∃̃[]-syntax`{.Agda}：レベル `ℓ`{.Agda} の層化存在量化 | 本章では得られない | 強い形、構成が与える |
| `Ω♯ (ℓ-suc ℓ)`{.Agda} | `ℓ-suc ℓ`{.Agda} | `_∨̄_`{.Agda}、`∃̄[]-syntax`{.Agda}：二重否定 (`¬¬♯`{.Agda}) | 無償で成り立つ (`classical`{.Agda}) | 集合論の真理値 |
: 集合論の真理値は安定な命題であり、代価なしに古典論理に従う。一つ下で検査される零化命題はその強い形である

二つの行は、二重否定層の章の同じ原理に従う。結合子はその型の構成の反射であり、検査のレベルによって変わるのは直和型と Σ 型の反射だけである。一つ下のレベルで検査するとき、反射は層化存在量化 `∥ X ∥♯[ ℓ ]`{.Agda} であり、同じレベルで検査するとき、反射は `¬¬♯`{.Agda} である。しかし二つの行は二つの論理ではない。集合論の真理値は一種類だけであり、それは第二の行の安定な命題である。第一の行は同じ命題の強い形である。一つ下で検査される零化命題 `A`{.Agda} は、その二重否定 `¬¬♯ ⟨ A ⟩♯`{.Agda}、すなわち対応する安定な真理値を含意する。構成はしばしば強い形を直接与える。たとえば層化存在量化で表された存在は、零化命題である目標へ除去でき、解が一意ならデータを与える。逆向き、つまり安定な真理値から強い形へ戻ることは、一般には無償でない。したがって本書は集合論の結果を安定な読み方だけで述べる。証明の中では、構成がすでに強い形を与えているところでは強い形を保ち、弱い形が必要になったときに移る。`_∨̄_`{.Agda} とともに導入した印が記録するのは、まさにこのことである。波線は強い形に、横線は弱い形につく。
<!--/-->

<!--en-->
## Extraction one level up

The preceding chapter took the unique element of a sheaf out of a sheaf existential. In the stable reading, existence is irrefutability, and the same question becomes: when does an irrefutable existence of a uniquely described element give that element as data? For a set whose paths are stable propositions, the answer is the sheaf condition at the level of the set itself.

**Definition** (`Stable≡`{.Agda}) A type has stable identity when each of its path types satisfies double-negation elimination: two elements that are not unequal are equal.
<!--zh-->
## 高一级的提取

上一章从层化存在量化中取出了[层]{.term-ref #sheaf}的唯一元素。在稳定读法中，存在就是不可反驳，同一个问题于是变成：被唯一刻画的元素的不可反驳存在，何时把这个元素作为数据给出？对路径都是稳定命题的集合，答案是集合自身等级上的[层]{.term-ref #sheaf}条件。

**定义** (`Stable≡`{.Agda}) 若一个类型的每个路径类型都满足双重否定消除，就说它有稳定的相等：不是不相等的两个元素相等。
<!--ja-->
## 一つ上のレベルでの抽出

前章は、層の一意な元を層化存在量化から取り出した。安定な読み方では存在は反論不能性であり、同じ問いは次のようになる。一意に記述される元の反論不能な存在は、いつその元をデータとして与えるか。パスが安定な命題である集合については、答えは集合自身のレベルでの層条件である。

**定義** (`Stable≡`{.Agda}) 型のすべてのパス型が二重否定除去を満たすとき、その型は安定な相等をもつという。等しくないことのない二つの元は等しい。
<!--/-->

```agda
Stable≡ : ∀ {ℓx} → Type ℓx → Type ℓx
Stable≡ X = (x y : X) → ((x ≡ y → ⊥₀) → ⊥₀) → x ≡ y
```

<!--en-->
The remaining definitions concern a type at level `ℓ-suc ℓ`{.Agda} and predicates in the stable reading; a module fixes the level `ℓ`{.Agda}.
<!--zh-->
其余定义涉及等级 `ℓ-suc ℓ`{.Agda} 上的类型与稳定读法中的谓词；一个模块固定等级 `ℓ`{.Agda}。
<!--ja-->
残りの定義は、レベル `ℓ-suc ℓ`{.Agda} の型と安定な読み方の述語にかかわる。モジュールがレベル `ℓ`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ : Level} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Unique`{.Agda}) A predicate `φ`{.Agda} on `X`{.Agda} with values in `Ω♯ (ℓ-suc ℓ)`{.Agda} is unique when any two elements that satisfy it are equal.
<!--zh-->
**定义** (`Unique`{.Agda}) `X`{.Agda} 上取值于 `Ω♯ (ℓ-suc ℓ)`{.Agda} 的谓词 `φ`{.Agda}，若满足它的任意两个元素都相等，就称它是唯一的。
<!--ja-->
**定義** (`Unique`{.Agda}) `X`{.Agda} 上の `Ω♯ (ℓ-suc ℓ)`{.Agda} に値をとる述語 `φ`{.Agda} は、それを満たす任意の二つの元が等しいとき、一意であるという。
<!--/-->

```agda
  Unique : {X : Type (ℓ-suc ℓ)} → (X → Ω♯ (ℓ-suc ℓ)) → Type (ℓ-suc ℓ)
  Unique {X} φ = (y y' : X) → ⟨ φ y ⟩♯ → ⟨ φ y' ⟩♯ → y ≡ y'
```

<!--en-->
**Construction** (`solutions`{.Agda}) The solutions of a unique predicate `φ`{.Agda} form a proposition `solutions φ u`{.Agda} at level `ℓ-suc ℓ`{.Agda}: two solutions have equal first components by uniqueness, and their second components are proofs of a proposition.
<!--zh-->
**构造** (`solutions`{.Agda}) 唯一谓词 `φ`{.Agda} 的解构成等级 `ℓ-suc ℓ`{.Agda} 上的命题 `solutions φ u`{.Agda}：由唯一性，两个解的第一分量相等，而第二分量是同一命题的证明。
<!--ja-->
**構成** (`solutions`{.Agda}) 一意な述語 `φ`{.Agda} の解は、レベル `ℓ-suc ℓ`{.Agda} の命題 `solutions φ u`{.Agda} をなす。一意性により二つの解の第一成分は等しく、第二成分は同じ命題の証明である。
<!--/-->

```agda
  solutions : {X : Type (ℓ-suc ℓ)} (φ : X → Ω♯ (ℓ-suc ℓ)) → Unique φ → hProp (ℓ-suc ℓ)
  solutions {X} φ u = (Σ[ y ∶ X ] ⟨ φ y ⟩♯)
    , λ w w' → Σ≡Prop (λ y → ⟨ φ y .fst ⟩isProp) (u (w .fst) (w' .fst) (w .snd) (w' .snd))
```

<!--en-->
**Definition** (`Extraction`{.Agda}) A type `X`{.Agda} at level `ℓ-suc ℓ`{.Agda} satisfies the [extraction principle]{.term-intro #extraction-principle} when every unique predicate `φ`{.Agda} whose solution exists in the stable reading has a solution as data. Existence in the stable reading is the weak existence `∃̄[]-syntax`{.Agda}, the reflection `¬¬♯`{.Agda} of the Σ type of solutions.
<!--zh-->
**定义** (`Extraction`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上的类型 `X`{.Agda} 满足[提取原理]{.term-intro #extraction-principle}，是说每个在稳定读法中有解的唯一谓词 `φ`{.Agda} 都有作为数据的解。稳定读法中的存在是弱存在 `∃̄[]-syntax`{.Agda}，即解的 Σ 类型的反射 `¬¬♯`{.Agda}。
<!--ja-->
**定義** (`Extraction`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} の型 `X`{.Agda} が[抽出原理]{.term-intro #extraction-principle}を満たすとは、安定な読み方で解が存在する一意な述語 `φ`{.Agda} がすべて、データとしての解をもつことである。安定な読み方での存在は弱い存在 `∃̄[]-syntax`{.Agda}、すなわち解の Σ 型の反射 `¬¬♯`{.Agda} である。
<!--/-->

```agda
  Extraction : Type (ℓ-suc ℓ) → Type (ℓ-suc (ℓ-suc ℓ))
  Extraction X = (φ : X → Ω♯ (ℓ-suc ℓ)) → Unique φ
               → ⟨ ∃̄[ y ∶ X ] φ y ⟩♯ → Σ[ y ∶ X ] ⟨ φ y ⟩♯
```

<!--en-->
A type at level `ℓ-suc ℓ`{.Agda} is a [sheaf one level up]{.term-intro #sheaf-one-level-up} when it is a sheaf for the irrefutable propositions at its own level `ℓ-suc ℓ`{.Agda}, the level of the tests of the stable reading. This is the sheaf condition of the preceding chapter at that level, `isSheaf (ℓ-suc ℓ) X`{.Agda}.

**Lemma** (`sheaf→extraction`{.Agda}) Every sheaf one level up satisfies the extraction principle.
<!--zh-->
等级 `ℓ-suc ℓ`{.Agda} 上的类型，若相对于自身等级 `ℓ-suc ℓ`{.Agda}，即稳定读法的检验所在等级上的不可反驳命题是[层]{.term-ref #sheaf}，就称它是[高一级的层]{.term-intro #sheaf-one-level-up}。这就是上一章的[层]{.term-ref #sheaf}条件在该等级上的情形 `isSheaf (ℓ-suc ℓ) X`{.Agda}。

**引理** (`sheaf→extraction`{.Agda}) 每个高一级的层都满足提取原理。
<!--ja-->
レベル `ℓ-suc ℓ`{.Agda} の型は、自分のレベル `ℓ-suc ℓ`{.Agda}、すなわち安定な読み方の検査のレベルの反論不能な命題に関して層であるとき、[一つ上のレベルの層]{.term-intro #sheaf-one-level-up}であるという。これは前章の層条件をそのレベルで述べた `isSheaf (ℓ-suc ℓ) X`{.Agda} である。

**補題** (`sheaf→extraction`{.Agda}) 一つ上のレベルの層はすべて抽出原理を満たす。
<!--/-->

```agda
  sheaf→extraction : (X : Type (ℓ-suc ℓ)) → isSheaf (ℓ-suc ℓ) X → Extraction X
```

<!--en-->
**Proof** Let a unique predicate `φ`{.Agda}, with uniqueness `u`{.Agda}, and an irrefutable existence `nn`{.Agda} be given. Its solutions form a proposition `W`{.Agda} at level `ℓ-suc ℓ`{.Agda}, a test of the right level, and gluing the first projection along `W`{.Agda} gives a point `y`{.Agda}. It remains to show `φ y`{.Agda}. That truth value is stable (`null→stable`{.Agda}), so it suffices to refute a refutation `k`{.Agda} of it. By `nn`{.Agda} a solution `w`{.Agda} may be assumed, and `y`{.Agda} equals its first component, so `w .snd`{.Agda} transported to `y`{.Agda} contradicts `k`{.Agda}.
<!--zh-->
**证明** 给定唯一谓词 `φ`{.Agda} 及其唯一性 `u`{.Agda}，以及不可反驳的存在 `nn`{.Agda}。它的解构成等级 `ℓ-suc ℓ`{.Agda} 上的命题 `W`{.Agda}，这是恰当等级上的检验；沿 `W`{.Agda} 粘合第一投影，得到点 `y`{.Agda}。接下来要证明 `φ y`{.Agda}。这个真值是稳定的 (`null→stable`{.Agda})，所以只需反驳它的一个反驳 `k`{.Agda}。由 `nn`{.Agda}，可以假设有一个解 `w`{.Agda}，而 `y`{.Agda} 等于它的第一分量，所以把 `w .snd`{.Agda} 搬运到 `y`{.Agda} 就与 `k`{.Agda} 矛盾。
<!--ja-->
**証明** 一意性 `u`{.Agda} をもつ述語 `φ`{.Agda} と、反論不能な存在 `nn`{.Agda} が与えられたとする。その解はレベル `ℓ-suc ℓ`{.Agda} の命題 `W`{.Agda} をなし、これは適切なレベルの検査である。`W`{.Agda} に沿って第一射影を貼り合わせ、点 `y`{.Agda} を得る。残るのは `φ y`{.Agda} を示すことである。この真理値は安定である (`null→stable`{.Agda}) ので、その反駁 `k`{.Agda} を反駁すればよい。`nn`{.Agda} により解 `w`{.Agda} を仮定してよく、`y`{.Agda} はその第一成分に等しいので、`w .snd`{.Agda} を `y`{.Agda} へ運ぶと `k`{.Agda} と矛盾する。
<!--/-->

```agda
  sheaf→extraction X s φ u nn = y , null→stable (φ y) λ k →
      nn λ w → k (subst (λ z → ⟨ φ z ⟩♯) (sym (β w)) (w .snd))
    where
```

<!--en-->
The proposition `W`{.Agda} is irrefutable: its underlying type is the Σ type of solutions, and the irrefutability of that type is exactly the hypothesis `nn`{.Agda}.
<!--zh-->
命题 `W`{.Agda} 是不可反驳的：它的底层类型就是解的 Σ 类型，而这个类型的不可反驳性正是假设 `nn`{.Agda}。
<!--ja-->
命題 `W`{.Agda} は反論不能である。その基礎型は解の Σ 型であり、その型の反論不能性がまさに仮定 `nn`{.Agda} である。
<!--/-->

```agda
    W : hProp (ℓ-suc ℓ)
    W = solutions φ u
    d : isIrrefutable ⟨ W ⟩
    d = nn
```

<!--en-->
Gluing the first projection along `W`{.Agda} gives the point `y`{.Agda}, and the gluing law `β`{.Agda} says that `y`{.Agda} equals the first component of every solution.
<!--zh-->
沿 `W`{.Agda} 粘合第一投影得到点 `y`{.Agda}，粘合律 `β`{.Agda} 说 `y`{.Agda} 等于每个解的第一分量。
<!--ja-->
`W`{.Agda} に沿って第一射影を貼り合わせると点 `y`{.Agda} が得られ、貼り合わせ則 `β`{.Agda} は、`y`{.Agda} がすべての解の第一成分に等しいことを述べる。
<!--/-->

```agda
    y : X
    y = glueSheaf s W d (λ w → w .fst)
    β : (w : ⟨ W ⟩) → y ≡ w .fst
    β = glueSheaf-β s W d (λ w → w .fst)
```

<!--en-->
**Lemma** (`extraction→sheaf`{.Agda}) Conversely, a set with stable identity that satisfies the extraction principle is a sheaf one level up.
<!--zh-->
**引理** (`extraction→sheaf`{.Agda}) 反过来，有稳定相等且满足提取原理的集合是高一级的层。
<!--ja-->
**補題** (`extraction→sheaf`{.Agda}) 逆に、安定な相等をもち抽出原理を満たす集合は、一つ上のレベルの層である。
<!--/-->

```agda
  extraction→sheaf : (X : Type (ℓ-suc ℓ)) → isSet X → Stable≡ X → Extraction X → isSheaf (ℓ-suc ℓ) X
```

<!--en-->
**Proof** Apply `isSheafFrom`{.Agda}: it suffices to give a gluing `g`{.Agda}, its law `β`{.Agda} and separation `sp`{.Agda}. Fix an irrefutable `P`{.Agda} at level `ℓ-suc ℓ`{.Agda} and a family `h`{.Agda} over `⟨ P ⟩`{.Agda}. The glued point should be the element equal to every member of `h`{.Agda}; we describe it by a predicate and extract it.
<!--zh-->
**证明** 应用 `isSheafFrom`{.Agda}：只需给出粘合 `g`{.Agda}、它的规律 `β`{.Agda} 与分离 `sp`{.Agda}。固定等级 `ℓ-suc ℓ`{.Agda} 上的不可反驳命题 `P`{.Agda} 以及 `⟨ P ⟩`{.Agda} 上的族 `h`{.Agda}。粘合的点应当是与 `h`{.Agda} 的每个成员都相等的元素；我们用谓词刻画它，再把它提取出来。
<!--ja-->
**証明** `isSheafFrom`{.Agda} を適用する。貼り合わせ `g`{.Agda}、その法則 `β`{.Agda}、分離 `sp`{.Agda} を与えればよい。レベル `ℓ-suc ℓ`{.Agda} の反論不能な命題 `P`{.Agda} と `⟨ P ⟩`{.Agda} 上の族 `h`{.Agda} を固定する。貼り合わせた点は `h`{.Agda} のすべての成員に等しい元であるべきなので、それを述語で記述し、抽出する。
<!--/-->

```agda
  extraction→sheaf X setX st ex = isSheafFrom g β sp
    where
```

<!--en-->
The paths of `X`{.Agda} are propositions, since `X`{.Agda} is a set, and they are stable, so each path type is a truth value `pathTruth x y`{.Agda} of the stable reading.
<!--zh-->
`X`{.Agda} 是集合，所以它的路径是命题；它们又是稳定的，所以每个路径类型都是稳定读法中的真值 `pathTruth x y`{.Agda}。
<!--ja-->
`X`{.Agda} は集合なのでそのパスは命題であり、しかも安定なので、各パス型は安定な読み方の真理値 `pathTruth x y`{.Agda} になる。
<!--/-->

```agda
    pathTruth : X → X → Ω♯ (ℓ-suc ℓ)
    pathTruth x y = ((x ≡ y) , setX x y) , stable→null (ℓ-suc ℓ) ((x ≡ y) , setX x y) (st x y)
```

<!--en-->
The predicate `φ P h`{.Agda} says that an element equals `h p`{.Agda} for every proof `p`{.Agda} of `P`{.Agda}. Universal quantification in the stable reading is the dependent function type itself, written `∀[ p ∶ ⟨ P ⟩ ] pathTruth (h p) y`{.Agda} with `Connectives`{.Agda} at level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
谓词 `φ P h`{.Agda} 说：一个元素对 `P`{.Agda} 的每个证明 `p`{.Agda} 都等于 `h p`{.Agda}。稳定读法中的全称量化就是依值函数类型本身，用等级 `ℓ-suc ℓ`{.Agda} 上的 `Connectives`{.Agda} 写作 `∀[ p ∶ ⟨ P ⟩ ] pathTruth (h p) y`{.Agda}。
<!--ja-->
述語 `φ P h`{.Agda} は、元が `P`{.Agda} のすべての証明 `p`{.Agda} について `h p`{.Agda} に等しいことを述べる。安定な読み方の全称量化は依存関数型そのものであり、レベル `ℓ-suc ℓ`{.Agda} の `Connectives`{.Agda} を用いて `∀[ p ∶ ⟨ P ⟩ ] pathTruth (h p) y`{.Agda} と書く。
<!--/-->

```agda
    open Connectives {ℓ-suc ℓ} {ℓ-suc ℓ} using ( ∀[∶]-syntax )
    φ : (P : hProp (ℓ-suc ℓ)) → (⟨ P ⟩ → X) → X → Ω♯ (ℓ-suc ℓ)
    φ P h y = ∀[ p ∶ ⟨ P ⟩ ] pathTruth (h p) y
```

<!--en-->
The predicate is unique. Two solutions `y`{.Agda} and `y'`{.Agda} are equal under any proof `p`{.Agda}, through `h p`{.Agda}; since `P`{.Agda} is irrefutable, they are not unequal, and stable identity makes them equal.
<!--zh-->
这个谓词是唯一的。两个解 `y`{.Agda} 与 `y'`{.Agda} 在任何证明 `p`{.Agda} 之下都经由 `h p`{.Agda} 相等；由于 `P`{.Agda} 不可反驳，它们不是不相等的，稳定相等便使它们相等。
<!--ja-->
この述語は一意である。二つの解 `y`{.Agda} と `y'`{.Agda} は、どの証明 `p`{.Agda} のもとでも `h p`{.Agda} を通して等しい。`P`{.Agda} は反論不能なので、それらが等しくないことはなく、安定な相等によって等しい。
<!--/-->

```agda
    unique : (P : hProp (ℓ-suc ℓ)) → isIrrefutable ⟨ P ⟩ → (h : ⟨ P ⟩ → X) → Unique (φ P h)
    unique P d h y y' f f' = st y y' λ k → d λ p → k (sym (f p) ∙ f' p)
```

<!--en-->
A solution exists in the stable reading. Under a proof `p`{.Agda}, the member `h p`{.Agda} is a solution, because `P`{.Agda} is a proposition and so `h`{.Agda} is constant on its proofs.
<!--zh-->
解在稳定读法中存在。在证明 `p`{.Agda} 之下，成员 `h p`{.Agda} 就是解，因为 `P`{.Agda} 是命题，所以 `h`{.Agda} 在它的证明上是常值的。
<!--ja-->
安定な読み方で解が存在する。証明 `p`{.Agda} のもとでは成員 `h p`{.Agda} が解である。`P`{.Agda} は命題なので、`h`{.Agda} はその証明の上で定数だからである。
<!--/-->

```agda
    exists : (P : hProp (ℓ-suc ℓ)) → isIrrefutable ⟨ P ⟩ → (h : ⟨ P ⟩ → X)
           → ⟨ ∃̄[ y ∶ X ] φ P h y ⟩♯
    exists P d h k = d λ p → k (h p , (λ p' → cong h (⟨ P ⟩isProp p' p)))
```

<!--en-->
The extraction principle now gives the solution `w P d h`{.Agda} as data.
<!--zh-->
于是提取原理把解 `w P d h`{.Agda} 作为数据给出。
<!--ja-->
こうして抽出原理が解 `w P d h`{.Agda} をデータとして与える。
<!--/-->

```agda
    w : (P : hProp (ℓ-suc ℓ)) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → X) → Σ[ y ∶ X ] ⟨ φ P h y ⟩♯
    w P d h = ex (φ P h) (unique P d h) (exists P d h)
```

<!--en-->
The gluing `g`{.Agda} is its first component, and the law `β`{.Agda} is its second component read backwards.
<!--zh-->
粘合 `g`{.Agda} 是它的第一分量，规律 `β`{.Agda} 是反过来读的第二分量。
<!--ja-->
貼り合わせ `g`{.Agda} はその第一成分であり、法則 `β`{.Agda} は第二成分を逆向きに読んだものである。
<!--/-->

```agda
    g : (P : hProp (ℓ-suc ℓ)) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → X) → X
    g P d h = w P d h .fst
    β : (P : hProp (ℓ-suc ℓ)) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → X) (p : ⟨ P ⟩) → g P d h ≡ h p
    β P d h p = sym (w P d h .snd p)
```

<!--en-->
Separation is stable identity again: two elements equal under an irrefutable hypothesis are not unequal.
<!--zh-->
分离再次来自稳定相等：在不可反驳的假设下相等的两个元素不是不相等的。
<!--ja-->
分離もまた安定な相等から従う。反論不能な仮定のもとで等しい二つの元が、等しくないことはない。
<!--/-->

```agda
    sp : (P : hProp (ℓ-suc ℓ)) → isIrrefutable ⟨ P ⟩ → (a b : X) → (⟨ P ⟩ → a ≡ b) → a ≡ b
    sp P d a b k = st a b λ k' → d λ p → k' (k p)
```

<!--en-->
**Corollary** (`isSheaf↔Extraction`{.Agda}) For a set with stable identity, being a sheaf one level up and satisfying the extraction principle are equivalent.
<!--zh-->
**推论** (`isSheaf↔Extraction`{.Agda}) 对有稳定相等的集合，是高一级的层与满足提取原理等价。
<!--ja-->
**系** (`isSheaf↔Extraction`{.Agda}) 安定な相等をもつ集合について、一つ上のレベルの層であることと抽出原理を満たすことは同値である。
<!--/-->

```agda
  isSheaf↔Extraction : (X : Type (ℓ-suc ℓ)) → isSet X → Stable≡ X
                     → (isSheaf (ℓ-suc ℓ) X → Extraction X) × (Extraction X → isSheaf (ℓ-suc ℓ) X)
  isSheaf↔Extraction X setX st = sheaf→extraction X , extraction→sheaf X setX st
```

</div>
</details>

<!--en-->
At every level, the sheaf condition is preserved by equivalences of types.

**Lemma** (`isSheafEquiv`{.Agda}) A type equivalent to a sheaf is a sheaf.
<!--zh-->
在任何等级上，[层]{.term-ref #sheaf}条件都在类型的等价下保持。

**引理** (`isSheafEquiv`{.Agda}) 与[层]{.term-ref #sheaf}等价的类型是层。
<!--ja-->
どのレベルでも、層条件は型の同値によって保たれる。

**補題** (`isSheafEquiv`{.Agda}) 層と同値な型は層である。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( retEq )

isSheafEquiv : ∀ {ℓx ℓy ℓ₀} {X : Type ℓx} {Y : Type ℓy} → X ≃ Y → isSheaf ℓ₀ Y → isSheaf ℓ₀ X
```

<!--en-->
**Proof** Apply `isSheafFrom`{.Agda} again. The gluing `g`{.Agda} carries a family into `Y`{.Agda} along `e`{.Agda}, glues it there, and carries the result back.
<!--zh-->
**证明** 再次应用 `isSheafFrom`{.Agda}。粘合 `g`{.Agda} 沿 `e`{.Agda} 把族带到 `Y`{.Agda}，在那里粘合，再把结果带回来。
<!--ja-->
**証明** ここでも `isSheafFrom`{.Agda} を適用する。貼り合わせ `g`{.Agda} は族を `e`{.Agda} に沿って `Y`{.Agda} へ運び、そこで貼り合わせ、結果を運び戻す。
<!--/-->

```agda
isSheafEquiv {ℓ₀ = ℓ₀} {X} {Y} e sY = isSheafFrom g β sp
  where
  g : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → X) → X
  g P d h = invEq e (glueSheaf sY P d (λ p → equivFun e (h p)))
```

<!--en-->
Its law follows from the gluing law of `Y`{.Agda}, followed by the round-trip law `retEq`{.Agda} of the equivalence.
<!--zh-->
它的规律由 `Y`{.Agda} 的粘合律得出，后接等价的往返律 `retEq`{.Agda}。
<!--ja-->
その法則は、`Y`{.Agda} の貼り合わせ則に、同値の往復則 `retEq`{.Agda} を続けて得られる。
<!--/-->

```agda
  β : (P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → X) (p : ⟨ P ⟩) → g P d h ≡ h p
  β P d h p = cong (invEq e) (glueSheaf-β sY P d (λ p → equivFun e (h p)) p) ∙ retEq e (h p)
```

<!--en-->
For separation, carry the paths into `Y`{.Agda}, separate there, and carry the resulting path back, correcting both ends by `retEq`{.Agda}.
<!--zh-->
对于分离，把路径带到 `Y`{.Agda}，在那里分离，再把所得的路径带回来，两端用 `retEq`{.Agda} 修正。
<!--ja-->
分離では、パスを `Y`{.Agda} へ運んでそこで分離し、得られたパスを運び戻して、両端を `retEq`{.Agda} で補正する。
<!--/-->

```agda
  sp : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (a b : X) → (⟨ P ⟩ → a ≡ b) → a ≡ b
  sp P d a b k = sym (retEq e a)
    ∙ cong (invEq e) (sepSheaf sY P d (equivFun e a) (equivFun e b) λ p → cong (equivFun e) (k p))
    ∙ retEq e b
```

<!--en-->
## Recap

Whether reasoning is free depends on the level of its tests. Tested at the same level, an irrefutable type has a sheaf existential, obtained through the propositional truncation (`¬¬→∥∥♯₀`{.Agda}), internal excluded middle holds (`LEM♯`{.Agda}, `excluded-middle₀`{.Agda}), and a null goal can be proved by cases on any proposition (`byCases₀`{.Agda}), although no external decision results. With a small copy (`hasSize`{.Agda}, `isPropHasSize`{.Agda}), a proposition one level up is decided and reasoned about in the same way (`byCasesˢ`{.Agda}, `null→stableˢ`{.Agda}, `excluded-middleˢ`{.Agda}). Small copies combine along the connectives and arise from decisions (`∥∥♯-small`{.Agda}, `sizeBy`{.Agda}, `∧-small`{.Agda}, `∨̃-small`{.Agda}, `⇒-small`{.Agda}, `nullHasSize`{.Agda}, `decided-small`{.Agda}). Tested at their own level, the truth values one level up are exactly the stable propositions (`null→stable`{.Agda}). Each connective of the stable reading is the reflection of a type former, which at a single level is double negation (`¬¬♯`{.Agda}, `_∨̄_`{.Agda}, `∃̄[]-syntax`{.Agda}); the reflection changes nothing on a truth value (`¬¬♯-stable`{.Agda}) and agrees with the sheaf existential (`¬¬♯≃∥∥♯`{.Agda}), and excluded middle holds in the stable reading with no assumption (`classical`{.Agda}). The stable reading is the logic in which the book states set theory; the null propositions tested one level down are the strong form of its propositions, which constructions provide and which implies the weak form for free. Two things are not free. External excluded middle and its weak form (`LEM`{.Agda}, `WLEM`{.Agda}) say that `hProp ℓ`{.Agda} and `Ω♯ ℓ`{.Agda} are the Booleans (`bit`{.Agda}, `LEM↔isEquivBit`{.Agda}, `bit♯`{.Agda}, `WLEM↔isEquivBit♯`{.Agda}); the first implies the second (`LEM→WLEM`{.Agda}) and makes every proposition null (`LEM→isNull`{.Agda}), and both pass down one level (`lowerLEM`{.Agda}, `lowerWLEM`{.Agda}). For a set with stable identity (`Stable≡`{.Agda}), extraction one level up (`Unique`{.Agda}, `solutions`{.Agda}, `Extraction`{.Agda}) is the sheaf condition one level up (`sheaf→extraction`{.Agda}, `extraction→sheaf`{.Agda}, `isSheaf↔Extraction`{.Agda}), which equivalences preserve (`isSheafEquiv`{.Agda}). Thus reasoning tested at its own level or through a small copy needs no assumption, and only external excluded middle and extraction one level up are not free.

In the figure, the columns are the three places of the tests: the level of the small truth values $\Omega_\sharp\,\ell$, the level of a small copy of a proposition $Q$, and one level up, among the truth values $\Omega_\sharp\,(\ell+1)$ tested there; $\ell+1$ stands for `ℓ-suc ℓ`{.Agda}. The first row is logic and the second extraction, and every box with a solid frame in these rows is free. The dashed box is extraction one level up, which holds exactly for the sheaves one level up. The last row holds the external principles, which are not assumed; its arrow is `LEM→WLEM`{.Agda}. The name $\|{\cdot}\|_\sharp$-small is `∥∥♯-small`{.Agda}, and the line below it lists `∧-small`{.Agda}, `∨̃-small`{.Agda} and `⇒-small`{.Agda}. The second line of the box `classical`{.Agda} shows the weak disjunction and existence of the stable reading, `_∨̄_`{.Agda} and `∃̄[]-syntax`{.Agda}.
<!--zh-->
## 小结

推理是否免费，取决于检验所在的等级。在同一等级上检验时，不可反驳的类型借助命题截断给出层化存在量化 (`¬¬→∥∥♯₀`{.Agda})，内部排中律成立 (`LEM♯`{.Agda}、`excluded-middle₀`{.Agda})，零化的目标可以对任意命题分情形来证明 (`byCases₀`{.Agda})，尽管这不产生外部判定。有了小副本 (`hasSize`{.Agda}、`isPropHasSize`{.Agda})，高一级的命题也能以同样的方式判定和推理 (`byCasesˢ`{.Agda}、`null→stableˢ`{.Agda}、`excluded-middleˢ`{.Agda})。小副本沿联结词组合，也由判定产生 (`∥∥♯-small`{.Agda}、`sizeBy`{.Agda}、`∧-small`{.Agda}、`∨̃-small`{.Agda}、`⇒-small`{.Agda}、`nullHasSize`{.Agda}、`decided-small`{.Agda})。在自身等级上检验时，高一级的真值恰好是稳定命题 (`null→stable`{.Agda})。稳定读法的每个联结词都是某个类型构造的反射，在同一等级上这个反射就是双重否定 (`¬¬♯`{.Agda}、`_∨̄_`{.Agda}、`∃̄[]-syntax`{.Agda})；它在真值上什么也不改变 (`¬¬♯-stable`{.Agda})，并与层化存在量化一致 (`¬¬♯≃∥∥♯`{.Agda})，排中律在稳定读法中无需任何假设地成立 (`classical`{.Agda})。本书用稳定读法陈述集合论；低一级检验的零化命题是它的命题的强形式，由构造给出，并免费推出弱形式。有两件事不免费。外部排中律及其弱形式 (`LEM`{.Agda}、`WLEM`{.Agda}) 分别说 `hProp ℓ`{.Agda} 与 `Ω♯ ℓ`{.Agda} 就是布尔值 (`bit`{.Agda}、`LEM↔isEquivBit`{.Agda}、`bit♯`{.Agda}、`WLEM↔isEquivBit♯`{.Agda})；前者蕴涵后者 (`LEM→WLEM`{.Agda})，并使每个命题都成为零化命题 (`LEM→isNull`{.Agda})，两者都可以下传一个等级 (`lowerLEM`{.Agda}、`lowerWLEM`{.Agda})。对有稳定相等的集合 (`Stable≡`{.Agda})，高一级的提取 (`Unique`{.Agda}、`solutions`{.Agda}、`Extraction`{.Agda}) 就是高一级的[层]{.term-ref #sheaf}条件 (`sheaf→extraction`{.Agda}、`extraction→sheaf`{.Agda}、`isSheaf↔Extraction`{.Agda})，这个条件在等价下保持 (`isSheafEquiv`{.Agda})。因此，在自身等级上或借助小副本检验的推理不需要任何假设，不免费的只有外部排中律与高一级的提取。

图中的三列是检验所在的三种位置：小真值 $\Omega_\sharp\,\ell$ 所在的等级，命题 $Q$ 的小副本所在的等级，以及高一级、在那里接受检验的真值 $\Omega_\sharp\,(\ell+1)$；$\ell+1$ 代表 `ℓ-suc ℓ`{.Agda}。第一行是逻辑，第二行是提取，这两行中的实线框都是免费的。虚线框是高一级的提取，它恰好对高一级的层成立。最后一行是外部原理，它们不被假设；其中的箭头是 `LEM→WLEM`{.Agda}。名称 $\|{\cdot}\|_\sharp$-small 指 `∥∥♯-small`{.Agda}，它下面一行列出 `∧-small`{.Agda}、`∨̃-small`{.Agda} 与 `⇒-small`{.Agda}。框 `classical`{.Agda} 的第二行是稳定读法的弱析取与弱存在 `_∨̄_`{.Agda} 与 `∃̄[]-syntax`{.Agda}。
<!--ja-->
## まとめ

推論が無償であるかどうかは、検査のレベルで決まる。同じレベルで検査するとき、反論不能な型は命題的切り詰めを通して層化存在量化を与え (`¬¬→∥∥♯₀`{.Agda})、内部排中律が成り立ち (`LEM♯`{.Agda}、`excluded-middle₀`{.Agda})、零化命題であるゴールは任意の命題についての場合分けで証明できる (`byCases₀`{.Agda})。ただし外部の判定は得られない。小さな複製があれば (`hasSize`{.Agda}、`isPropHasSize`{.Agda})、一つ上のレベルの命題も同じように判定し推論できる (`byCasesˢ`{.Agda}、`null→stableˢ`{.Agda}、`excluded-middleˢ`{.Agda})。小さな複製は結合子に沿って組み合わせられ、判定からも得られる (`∥∥♯-small`{.Agda}、`sizeBy`{.Agda}、`∧-small`{.Agda}、`∨̃-small`{.Agda}、`⇒-small`{.Agda}、`nullHasSize`{.Agda}、`decided-small`{.Agda})。自分のレベルで検査すると、一つ上のレベルの真理値はちょうど安定な命題である (`null→stable`{.Agda})。安定な読み方の各結合子は型の構成の反射であり、同じレベルではその反射は二重否定である (`¬¬♯`{.Agda}、`_∨̄_`{.Agda}、`∃̄[]-syntax`{.Agda})。反射は真理値の上では何も変えず (`¬¬♯-stable`{.Agda})、層化存在量化と一致し (`¬¬♯≃∥∥♯`{.Agda})、安定な読み方では排中律が仮定なしに成り立つ (`classical`{.Agda})。本書は集合論を安定な読み方で述べる。一つ下で検査される零化命題はその命題の強い形であり、構成が与え、弱い形を無償で含意する。無償でないことが二つある。外部の排中律とその弱い形 (`LEM`{.Agda}、`WLEM`{.Agda}) は、それぞれ `hProp ℓ`{.Agda} と `Ω♯ ℓ`{.Agda} がブール値であることを述べる (`bit`{.Agda}、`LEM↔isEquivBit`{.Agda}、`bit♯`{.Agda}、`WLEM↔isEquivBit♯`{.Agda})。前者は後者を含意し (`LEM→WLEM`{.Agda})、すべての命題を零化命題にし (`LEM→isNull`{.Agda})、どちらも一つ下のレベルへ下ろせる (`lowerLEM`{.Agda}、`lowerWLEM`{.Agda})。安定な相等をもつ集合 (`Stable≡`{.Agda}) については、一つ上のレベルでの抽出 (`Unique`{.Agda}、`solutions`{.Agda}、`Extraction`{.Agda}) は一つ上のレベルでの層条件であり (`sheaf→extraction`{.Agda}、`extraction→sheaf`{.Agda}、`isSheaf↔Extraction`{.Agda})、この条件は同値によって保たれる (`isSheafEquiv`{.Agda})。したがって、自分のレベルで、あるいは小さな複製を通して検査される推論は仮定を要せず、無償でないのは外部の排中律と一つ上のレベルでの抽出だけである。

図中の三つの列は、検査が置かれる三つの場所である。小さな真理値 $\Omega_\sharp\,\ell$ のレベル、命題 $Q$ の小さな複製のレベル、そして一つ上でそのレベルで検査される真理値 $\Omega_\sharp\,(\ell+1)$ である。$\ell+1$ は `ℓ-suc ℓ`{.Agda} を表す。第一の行は論理、第二の行は抽出であり、これらの行の実線の枠はどれも無償である。破線の枠は一つ上のレベルでの抽出であり、これはちょうど一つ上のレベルの層について成り立つ。最後の行は外部の原理であり、仮定しない。その矢印は `LEM→WLEM`{.Agda} である。名前 $\|{\cdot}\|_\sharp$-small は `∥∥♯-small`{.Agda} であり、その下の行には `∧-small`{.Agda}、`∨̃-small`{.Agda}、`⇒-small`{.Agda} が並ぶ。枠 `classical`{.Agda} の第二の行は、安定な読み方の弱い選言と弱い存在 `_∨̄_`{.Agda}、`∃̄[]-syntax`{.Agda} である。
<!--/-->

<figure class="book-diagram" id="fig-internal-classical-summary" aria-describedby="fig-internal-classical-summary-caption">
<div class="diagram-framed">
<div class="hlevel-link-right">
<div class="path-stage" style="aspect-ratio:760 / 500">
<svg viewBox="0 0 760 500" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="142" y="83" width="196" height="84"/>
<rect class="diagram-space-shape" x="352" y="83" width="196" height="84"/>
<rect class="diagram-space-shape" x="562" y="83" width="196" height="84"/>
<rect class="diagram-space-shape" x="142" y="193" width="196" height="84"/>
<rect class="diagram-space-shape" x="352" y="193" width="196" height="84"/>
<rect class="diagram-space-shape" x="562" y="193" width="196" height="84"/>
<path class="diagram-guide" d="M556 187 H764 V283 H556 V187"/>
<path class="diagram-guide" d="M20 310 L740 310"/>
<rect class="diagram-space-shape" x="142" y="348" width="196" height="74"/>
<rect class="diagram-space-shape" x="352" y="348" width="196" height="74"/>
<path class="diagram-map-line" d="M340 385 L350 385"/>
<path class="diagram-map-tip" d="M343.0 380.8 L350 385 L343.0 389.2"/>
<rect class="diagram-space-shape" x="562" y="348" width="196" height="74"/>
</svg>
<!--en-->
<span class="factorization-label" style="left:31.5789%;top:4.4%">tested at the same level</span>
<!--zh-->
<span class="factorization-label" style="left:31.5789%;top:4.4%">同层检验</span>
<!--ja-->
<span class="factorization-label" style="left:31.5789%;top:4.4%">同じレベルで検査</span>
<!--/-->
<span class="factorization-label" style="left:31.5789%;top:9.2%">$\scriptstyle \Omega_\sharp\,\ell$</span>
<!--en-->
<span class="factorization-label" style="left:59.2105%;top:4.4%">with a small copy</span>
<!--zh-->
<span class="factorization-label" style="left:59.2105%;top:4.4%">借小副本</span>
<!--ja-->
<span class="factorization-label" style="left:59.2105%;top:4.4%">小さな複製を借りる</span>
<!--/-->
<span class="factorization-label" style="left:59.2105%;top:9.2%">$\scriptstyle \operatorname{hasSize}\,\ell\,Q$</span>
<!--en-->
<span class="factorization-label" style="left:86.8421%;top:4.4%">one level up, tested there</span>
<!--zh-->
<span class="factorization-label" style="left:86.8421%;top:4.4%">高一级，在自身等级检验</span>
<!--ja-->
<span class="factorization-label" style="left:86.8421%;top:4.4%">一つ上、そのレベルで検査</span>
<!--/-->
<span class="factorization-label" style="left:86.8421%;top:9.2%">$\scriptstyle \Omega_\sharp\,(\ell+1)$</span>
<!--en-->
<span class="factorization-label" style="left:9.2105%;top:25%">logic</span>
<!--zh-->
<span class="factorization-label" style="left:9.2105%;top:25%">逻辑</span>
<!--ja-->
<span class="factorization-label" style="left:9.2105%;top:25%">論理</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:9.2105%;top:47%">extraction</span>
<!--zh-->
<span class="factorization-label" style="left:9.2105%;top:47%">提取</span>
<!--ja-->
<span class="factorization-label" style="left:9.2105%;top:47%">抽出</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:9.2105%;top:77%">external,<br>not assumed</span>
<!--zh-->
<span class="factorization-label" style="left:9.2105%;top:77%">外部，<br>不假设</span>
<!--ja-->
<span class="factorization-label" style="left:9.2105%;top:77%">外部、<br>仮定しない</span>
<!--/-->
<span class="factorization-label" style="left:31.5789%;top:21%">$\operatorname{LEM}_\sharp\,\ell$</span>
<span class="factorization-label" style="left:31.5789%;top:25.6%">$\scriptstyle \operatorname{excluded-middle}_0$</span>
<span class="factorization-label" style="left:31.5789%;top:29.6%">$\scriptstyle \operatorname{byCases}_0,\ \ \neg\neg{\to}\|{\cdot}\|_{\sharp 0}$</span>
<span class="factorization-label" style="left:59.2105%;top:21%">$\operatorname{excluded-middle}^{\mathrm s}$</span>
<span class="factorization-label" style="left:59.2105%;top:25.6%">$\scriptstyle \operatorname{byCases}^{\mathrm s}$</span>
<span class="factorization-label" style="left:59.2105%;top:29.6%">$\scriptstyle \operatorname{null{\to}stable}^{\mathrm s}$</span>
<span class="factorization-label" style="left:86.8421%;top:21%">$\operatorname{classical}$</span>
<!--en-->
<span class="factorization-label" style="left:86.8421%;top:25.6%">$\scriptstyle A$ <small>∨̄</small> $\scriptstyle B,$ <small>∃̄</small> $\scriptstyle x.\,A\,x$</span>
<!--zh-->
<span class="factorization-label" style="left:86.8421%;top:25.6%">$\scriptstyle A$ <small>∨̄</small> $\scriptstyle B,$ <small>∃̄</small> $\scriptstyle x.\,A\,x$</span>
<!--ja-->
<span class="factorization-label" style="left:86.8421%;top:25.6%">$\scriptstyle A$ <small>∨̄</small> $\scriptstyle B,$ <small>∃̄</small> $\scriptstyle x.\,A\,x$</span>
<!--/-->
<span class="factorization-label" style="left:86.8421%;top:29.6%">$\scriptstyle \neg\neg_\sharp X\simeq\|X\|_\sharp[\ell]$</span>
<span class="factorization-label" style="left:31.5789%;top:45%">$\operatorname{extract}$</span>
<!--en-->
<span class="factorization-label" style="left:31.5789%;top:49.6%">previous chapter</span>
<!--zh-->
<span class="factorization-label" style="left:31.5789%;top:49.6%">上一章</span>
<!--ja-->
<span class="factorization-label" style="left:31.5789%;top:49.6%">前章</span>
<!--/-->
<span class="factorization-label" style="left:59.2105%;top:43%">$\operatorname{decided-small}$</span>
<span class="factorization-label" style="left:59.2105%;top:47.6%">$\scriptstyle \operatorname{nullHasSize},\ \ \|{\cdot}\|_\sharp\operatorname{-small}$</span>
<!--en-->
<span class="factorization-label" style="left:59.2105%;top:51.6%"><small>∧</small>$\scriptstyle\operatorname{-small},$ <small>∨̃</small>$\scriptstyle\operatorname{-small},$ <small>⇒</small>$\scriptstyle\operatorname{-small}$</span>
<!--zh-->
<span class="factorization-label" style="left:59.2105%;top:51.6%"><small>∧</small>$\scriptstyle\operatorname{-small},$ <small>∨̃</small>$\scriptstyle\operatorname{-small},$ <small>⇒</small>$\scriptstyle\operatorname{-small}$</span>
<!--ja-->
<span class="factorization-label" style="left:59.2105%;top:51.6%"><small>∧</small>$\scriptstyle\operatorname{-small},$ <small>∨̃</small>$\scriptstyle\operatorname{-small},$ <small>⇒</small>$\scriptstyle\operatorname{-small}$</span>
<!--/-->
<span class="factorization-label" style="left:86.8421%;top:43%">$\operatorname{Extraction}\,X$</span>
<span class="factorization-label" style="left:86.8421%;top:47.6%">$\scriptstyle \Leftrightarrow\ \operatorname{isSheaf}\,(\ell+1)\,X$</span>
<span class="factorization-label" style="left:86.8421%;top:51.6%">$\scriptstyle \operatorname{isSet}\,X,\ \ \operatorname{Stable{\equiv}}\,X$</span>
<span class="factorization-label" style="left:31.5789%;top:73%">$\operatorname{LEM}\,\ell$</span>
<span class="factorization-label" style="left:31.5789%;top:77.6%">$\scriptstyle \Leftrightarrow\ \operatorname{isEquiv}\,\operatorname{bit}$</span>
<span class="factorization-label" style="left:31.5789%;top:81.6%">$\scriptstyle \operatorname{LEM{\to}isNull}$</span>
<span class="factorization-label" style="left:59.2105%;top:75%">$\operatorname{WLEM}\,\ell$</span>
<span class="factorization-label" style="left:59.2105%;top:79.6%">$\scriptstyle \Leftrightarrow\ \operatorname{isEquiv}\,\operatorname{bit}_\sharp$</span>
<span class="factorization-label" style="left:86.8421%;top:72.4%">$\operatorname{lowerLEM}$</span>
<span class="factorization-label" style="left:86.8421%;top:77.6%">$\operatorname{lowerWLEM}$</span>
<span class="factorization-label" style="left:86.8421%;top:82.2%">$\scriptstyle \operatorname{LEM}\,(\ell+1)\to\operatorname{LEM}\,\ell$</span>
<!--en-->
<span class="factorization-label" style="left:59.2105%;top:94%">solid frames: free; dashed frame and last row: not free</span>
<!--zh-->
<span class="factorization-label" style="left:59.2105%;top:94%">实线框：免费；虚线框与最后一行：不免费</span>
<!--ja-->
<span class="factorization-label" style="left:59.2105%;top:94%">実線の枠：無償；破線の枠と最後の行：無償でない</span>
<!--/-->
</div>
</div>
<div class="hlevel-link-down">
<div class="path-stage diagram-compact-stage" style="aspect-ratio:340 / 810">
<svg viewBox="0 0 340 810" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="25" y="66" width="290" height="50"/>
<rect class="diagram-space-shape" x="25" y="132" width="290" height="50"/>
<rect class="diagram-space-shape" x="25" y="248" width="290" height="50"/>
<rect class="diagram-space-shape" x="25" y="314" width="290" height="66"/>
<rect class="diagram-space-shape" x="25" y="446" width="290" height="66"/>
<rect class="diagram-space-shape" x="25" y="532" width="290" height="50"/>
<path class="diagram-guide" d="M19 526 H321 V588 H19 V526"/>
<path class="diagram-guide" d="M10 598 L330 598"/>
<rect class="diagram-space-shape" x="13" y="640" width="150" height="66"/>
<rect class="diagram-space-shape" x="177" y="640" width="150" height="66"/>
<path class="diagram-map-line" d="M165 673 L175 673"/>
<path class="diagram-map-tip" d="M170.0 670.0 L175 673 L170.0 676.0"/>
<rect class="diagram-space-shape" x="25" y="722" width="290" height="50"/>
</svg>
<!--en-->
<span class="factorization-label" style="left:50%;top:2.963%">tested at the same level</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:2.963%">同层检验</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:2.963%">同じレベルで検査</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:5.4321%">$\scriptstyle \Omega_\sharp\,\ell$</span>
<span class="factorization-label" style="left:50%;top:10.2469%">$\operatorname{LEM}_\sharp\,\ell$</span>
<span class="factorization-label" style="left:50%;top:12.5309%">$\scriptstyle \operatorname{excluded-middle}_0,\ \operatorname{byCases}_0,\ \neg\neg{\to}\|{\cdot}\|_{\sharp 0}$</span>
<span class="factorization-label" style="left:50%;top:18.3951%">$\operatorname{extract}$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:20.679%">previous chapter</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:20.679%">上一章</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:20.679%">前章</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:50%;top:25.4321%">with a small copy</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:25.4321%">借小副本</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:25.4321%">小さな複製を借りる</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:27.9012%">$\scriptstyle \operatorname{hasSize}\,\ell\,Q$</span>
<span class="factorization-label" style="left:50%;top:32.716%">$\operatorname{excluded-middle}^{\mathrm s}$</span>
<span class="factorization-label" style="left:50%;top:35%">$\scriptstyle \operatorname{byCases}^{\mathrm s},\ \operatorname{null{\to}stable}^{\mathrm s}$</span>
<span class="factorization-label" style="left:50%;top:40.8642%">$\operatorname{decided-small}$</span>
<span class="factorization-label" style="left:50%;top:43.1481%">$\scriptstyle \operatorname{nullHasSize},\ \|{\cdot}\|_\sharp\operatorname{-small}$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:45.1235%"><small>∧</small>$\scriptstyle\operatorname{-small},$ <small>∨̃</small>$\scriptstyle\operatorname{-small},$ <small>⇒</small>$\scriptstyle\operatorname{-small}$</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:45.1235%"><small>∧</small>$\scriptstyle\operatorname{-small},$ <small>∨̃</small>$\scriptstyle\operatorname{-small},$ <small>⇒</small>$\scriptstyle\operatorname{-small}$</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:45.1235%"><small>∧</small>$\scriptstyle\operatorname{-small},$ <small>∨̃</small>$\scriptstyle\operatorname{-small},$ <small>⇒</small>$\scriptstyle\operatorname{-small}$</span>
<!--/-->
<!--en-->
<span class="factorization-label" style="left:50%;top:49.8765%">one level up, tested there</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:49.8765%">高一级，在自身等级检验</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:49.8765%">一つ上、そのレベルで検査</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:52.3457%">$\scriptstyle \Omega_\sharp\,(\ell+1)$</span>
<span class="factorization-label" style="left:50%;top:57.1605%">$\operatorname{classical}$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:59.4444%">$\scriptstyle A$ <small>∨̄</small> $\scriptstyle B,$ <small>∃̄</small> $\scriptstyle x.\,A\,x$</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:59.4444%">$\scriptstyle A$ <small>∨̄</small> $\scriptstyle B,$ <small>∃̄</small> $\scriptstyle x.\,A\,x$</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:59.4444%">$\scriptstyle A$ <small>∨̄</small> $\scriptstyle B,$ <small>∃̄</small> $\scriptstyle x.\,A\,x$</span>
<!--/-->
<span class="factorization-label" style="left:50%;top:61.4198%">$\scriptstyle \neg\neg_\sharp X\simeq\|X\|_\sharp[\ell]$</span>
<span class="factorization-label" style="left:50%;top:67.7778%">$\operatorname{Extraction}\,X$</span>
<span class="factorization-label" style="left:50%;top:70.0617%">$\scriptstyle \Leftrightarrow\ \operatorname{isSheaf}\,(\ell+1)\,X\quad(\operatorname{isSet}\,X,\ \operatorname{Stable{\equiv}}\,X)$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:76.5432%">external, not assumed</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:76.5432%">外部，不假设</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:76.5432%">外部、仮定しない</span>
<!--/-->
<span class="factorization-label" style="left:25.8824%;top:81.1111%">$\operatorname{LEM}\,\ell$</span>
<span class="factorization-label" style="left:25.8824%;top:83.3951%">$\scriptstyle \Leftrightarrow\operatorname{isEquiv}\,\operatorname{bit}$</span>
<span class="factorization-label" style="left:25.8824%;top:85.3704%">$\scriptstyle \operatorname{LEM{\to}isNull}$</span>
<span class="factorization-label" style="left:74.1176%;top:82.0988%">$\operatorname{WLEM}\,\ell$</span>
<span class="factorization-label" style="left:74.1176%;top:84.3827%">$\scriptstyle \Leftrightarrow\operatorname{isEquiv}\,\operatorname{bit}_\sharp$</span>
<span class="factorization-label" style="left:50%;top:91.2346%">$\operatorname{lowerLEM},\ \operatorname{lowerWLEM}$</span>
<span class="factorization-label" style="left:50%;top:93.5185%">$\scriptstyle \operatorname{LEM}\,(\ell+1)\to\operatorname{LEM}\,\ell$</span>
<!--en-->
<span class="factorization-label" style="left:50%;top:97.7778%">solid: free; dashed and external: not free</span>
<!--zh-->
<span class="factorization-label" style="left:50%;top:97.7778%">实线：免费；虚线与外部：不免费</span>
<!--ja-->
<span class="factorization-label" style="left:50%;top:97.7778%">実線：無償；破線と外部：無償でない</span>
<!--/-->
</div>
</div>
</div>
<figcaption id="fig-internal-classical-summary-caption">
<!--en-->
Logic is free wherever the tests sit at the level of the proposition or of a small copy; external excluded middle and extraction one level up are not free
<!--zh-->
只要检验位于命题或其小副本所在的等级，逻辑就是免费的；外部排中律与高一级的提取不免费
<!--ja-->
検査が命題またはその小さな複製のレベルにある限り論理は無償である。外部の排中律と一つ上のレベルでの抽出は無償でない
<!--/-->
</figcaption>
</figure>

<!--en-->
The next chapter places the two things that are not free among the resizing principles. External excluded middle asks whether a type of truth values is the Booleans, and extraction one level up asks which sets are sheaves one level up.
<!--zh-->
下一章把这两件不免费的事放到降级原理之中。外部排中律问真值类型是否就是布尔值，高一级的提取问哪些集合是高一级的[层]{.term-ref #sheaf}。
<!--ja-->
次章は、無償でない二つのことをリサイズの原理の間に位置づける。外部の排中律は真理値の型がブール値であるかを問い、一つ上のレベルでの抽出はどの集合が一つ上のレベルの層であるかを問う。
<!--/-->
