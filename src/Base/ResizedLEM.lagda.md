```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module Base.ResizedLEM where
```

<!--en-->
# Excluded middle one level up
<!--zh-->
# 高一级的排中律
<!--ja-->
# 一つ上のレベルの排中律
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf
  using ( isNull; stable→null; null⊤; null⊥; null⇒; null¬
        ; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯; null∥∥♯; decProp
        ; Ω♯⁺; Ω♯; ⟨_⟩♯; Ω♯≡; Ω♯⁺≡; module Connectives )
open import Base.InternalLEM using ( null→stableˢ; byCasesˢ; decided-small )
open import Base.Resizing
  using ( NullResizing; StableResizing; Ω♯Resizing; CoveredResizing; Ω♭Resizing
        ; Ω♭; lowerNull; Ω⁺♯→Ω♯⁺ )
```

<!--en-->
The truth values of set theory, `Ω♯⁺ ℓ`{.Agda}, sit one level above the irrefutable hypotheses that test them. At a single level, internal excluded middle costs nothing; one level up, the preceding chapter measured what can be assumed in atoms of resizing. This chapter shows that internal excluded middle one level up costs exactly one atom. We prove internal excluded middle for `Ω♯⁺ ℓ`{.Agda} under null resizing, and its converse; we show that the weak form is exactly stable resizing; and we place the external principles, excluded middle and weak excluded middle, beside the atoms. Throughout, one equation recurs: excluded middle one level up is excluded middle at the level below together with internal excluded middle one level up. The preceding chapter leaves two questions:

- Can null resizing be found inside the logic of null propositions, as excluded middle was?
- How do the external excluded-middle principles, which this book never assumes, relate to the atoms?
<!--zh-->
集合论的真值 `Ω♯⁺ ℓ`{.Agda} 比检验它们的不可反驳假设高一个等级。在同一个等级上，内部排中律不需要代价；高一个等级时，上一章用降级的原子度量了可以假设什么。本章说明，高一级的内部排中律恰好要付出一个原子的代价。我们证明在零化命题降级之下 `Ω♯⁺ ℓ`{.Agda} 的内部排中律，以及它的逆；说明其弱形式恰好就是稳定命题降级；并把外部原理，即排中律与弱排中律，放到原子旁边。贯穿全章的是同一个等式：高一级的排中律，就是低一级的排中律加上高一级的内部排中律。上一章留下两个问题：

- 零化命题降级能否像排中律那样在零化命题的逻辑内部找到？
- 本书从不假设的外部排中律类原理，与原子有什么关系？
<!--ja-->
集合論の真理値 `Ω♯⁺ ℓ`{.Agda} は、それを検査する反論不能な仮定より一つ上のレベルにある。同じレベルでは内部排中律に代価は要らない。一つ上のレベルについては、前章がリサイズの原子によって何を仮定できるかを測った。本章は、一つ上のレベルの内部排中律の代価がちょうど一つの原子であることを示す。零化命題リサイズのもとでの `Ω♯⁺ ℓ`{.Agda} の内部排中律とその逆を証明し、その弱い形がちょうど安定命題リサイズであることを示し、外部の原理である排中律と弱排中律を原子の傍らに置く。全体を通して一つの等式が繰り返し現れる。一つ上のレベルの排中律は、一つ下のレベルの排中律と一つ上のレベルの内部排中律を合わせたものである。前章から二つの問いが残っている。

- 零化命題リサイズは、排中律と同じように、零化命題の論理の内部で見いだせるか。
- 本書がどこでも仮定しない外部の排中律の類の原理は、原子とどう関係するか。
<!--/-->

<!--en-->
## Internal excluded middle one level up

The connectives of `Ω♯⁺ ℓ`{.Agda} are those of `Connectives`{.Agda} with the levels `ℓ`{.Agda} and `ℓ-suc ℓ`{.Agda}. With them, excluded middle and its weak form can be stated inside the logic of null propositions one level up.

**Construction** (`LEM♯⁺`{.Agda} `WLEM♯⁺`{.Agda})

- `LEM♯⁺`{.Agda} is internal excluded middle one level up: every truth value `Q : Ω♯⁺ ℓ`{.Agda} satisfies `Q ∨̃ ¬̃ Q`{.Agda}.
- `WLEM♯⁺`{.Agda} is internal weak excluded middle one level up: every truth value is internally refuted or irrefutable, `¬̃ Q ∨̃ ¬̃ ¬̃ Q`{.Agda}.
<!--zh-->
## 高一级的内部排中律

`Ω♯⁺ ℓ`{.Agda} 的联结词是两个等级取 `ℓ`{.Agda} 与 `ℓ-suc ℓ`{.Agda} 的 `Connectives`{.Agda} 中的联结词。借助它们，排中律及其弱形式可以在高一级的零化命题逻辑内部陈述。

**构造** (`LEM♯⁺`{.Agda} `WLEM♯⁺`{.Agda})

- `LEM♯⁺`{.Agda} 是高一级的内部排中律：每个真值 `Q : Ω♯⁺ ℓ`{.Agda} 都满足 `Q ∨̃ ¬̃ Q`{.Agda}。
- `WLEM♯⁺`{.Agda} 是高一级的内部弱排中律：每个真值在内部要么被反驳，要么不可反驳，即 `¬̃ Q ∨̃ ¬̃ ¬̃ Q`{.Agda}。
<!--ja-->
## 一つ上のレベルの内部排中律

`Ω♯⁺ ℓ`{.Agda} の結合子は、レベルを `ℓ`{.Agda} と `ℓ-suc ℓ`{.Agda} とした `Connectives`{.Agda} のものである。それらを使えば、排中律とその弱い形を一つ上のレベルの零化命題の論理の内部で述べられる。

**構成** (`LEM♯⁺`{.Agda} `WLEM♯⁺`{.Agda})

- `LEM♯⁺`{.Agda} は一つ上のレベルの内部排中律である。すべての真理値 `Q : Ω♯⁺ ℓ`{.Agda} は `Q ∨̃ ¬̃ Q`{.Agda} を満たす。
- `WLEM♯⁺`{.Agda} は一つ上のレベルの内部弱排中律である。すべての真理値は内部で反駁されるか反論不能であるかのどちらかであり、`¬̃ Q ∨̃ ¬̃ ¬̃ Q`{.Agda} が成り立つ。
<!--/-->

```agda
LEM♯⁺ WLEM♯⁺ : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
LEM♯⁺ ℓ = (Q : Ω♯⁺ ℓ) → ⟨ Q ∨̃ ¬̃ Q ⟩♯
  where open Connectives {ℓ} {ℓ-suc ℓ}
WLEM♯⁺ ℓ = (Q : Ω♯⁺ ℓ) → ⟨ ¬̃ Q ∨̃ ¬̃ ¬̃ Q ⟩♯
  where open Connectives {ℓ} {ℓ-suc ℓ}
```

<!--en-->
## Excluded middle under null resizing

At a single level, a proposition and its decision are tested at their own level, and the decision glues along itself. One level up, the decision `Q ∨̃ ¬̃ Q`{.Agda} is still null and irrefutable, but it is too large to be a test. Null resizing gives it a small copy, and the copy can serve as the test. The module below takes null resizing as its parameter `nr`{.Agda}; its only role is to make the decision small enough to be tested.
<!--zh-->
## 零化命题降级之下的排中律

在同一个等级上，命题与它的判定都在自身的等级上接受检验，判定沿它自己粘合。高一个等级时，判定 `Q ∨̃ ¬̃ Q`{.Agda} 仍然是零化且不可反驳的，但它太大，不能充当检验。零化命题降级给它一个小副本，这个副本就可以充当检验。下面的模块把零化命题降级取为参数 `nr`{.Agda}；它唯一的作用，是把判定变得足够小，从而可以被检验。
<!--ja-->
## 零化命題リサイズのもとでの排中律

同じレベルでは、命題とその判定は自分のレベルで検査され、判定は自分自身に沿って貼り合わされる。一つ上のレベルでも、判定 `Q ∨̃ ¬̃ Q`{.Agda} は零化命題であり反論不能であるが、検査になるには大きすぎる。零化命題リサイズがそれに小さな複製を与え、その複製が検査になる。次のモジュールは零化命題リサイズを引数 `nr`{.Agda} としてとる。その唯一の役割は、判定を検査できるほど小さくすることである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Classical {ℓ : Level} (nr : NullResizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Connectives {ℓ} {ℓ-suc ℓ}
```

<!--en-->
**Theorem** (`excluded-middle`{.Agda}) Under null resizing, [internal excluded middle]{.term-ref #internal-excluded-middle} holds one level up: every truth value `Q : Ω♯⁺ ℓ`{.Agda} satisfies `Q ∨̃ ¬̃ Q`{.Agda}. The decision `D`{.Agda} is null, being a sheaf existential, and it is irrefutable: a refutation `k`{.Agda} of it refutes `Q`{.Agda}, and then the right alternative contradicts `k`{.Agda}. Its copy given by `nr`{.Agda} lets `null→stableˢ`{.Agda} remove the double negation.
<!--zh-->
**定理** (`excluded-middle`{.Agda}) 在零化命题降级之下，高一级的[内部排中律]{.term-ref #internal-excluded-middle}成立：每个真值 `Q : Ω♯⁺ ℓ`{.Agda} 都满足 `Q ∨̃ ¬̃ Q`{.Agda}。判定 `D`{.Agda} 作为层化存在量化是零化命题，并且是不可反驳的：它的反驳 `k`{.Agda} 会反驳 `Q`{.Agda}，于是右边的选项与 `k`{.Agda} 矛盾。`nr`{.Agda} 给出的副本让 `null→stableˢ`{.Agda} 去掉双重否定。
<!--ja-->
**定理** (`excluded-middle`{.Agda}) 零化命題リサイズのもとで、一つ上のレベルの[内部排中律]{.term-ref #internal-excluded-middle}が成り立つ。すなわち、すべての真理値 `Q : Ω♯⁺ ℓ`{.Agda} は `Q ∨̃ ¬̃ Q`{.Agda} を満たす。判定 `D`{.Agda} は層化存在量化なので零化命題であり、しかも反論不能である。その反駁 `k`{.Agda} は `Q`{.Agda} を反駁し、すると右の選択肢が `k`{.Agda} と矛盾する。`nr`{.Agda} の与える複製によって、`null→stableˢ`{.Agda} が二重否定を外す。
<!--/-->

```agda
  excluded-middle : LEM♯⁺ ℓ
  excluded-middle Q = null→stableˢ (D .fst) (nr (D .fst) (D .snd)) (D .snd)
    λ k → k ∣ inr (λ q → ⊥₀-rec (k ∣ inl q ∣♯)) ∣♯
    where
```

<!--en-->
The decision `D`{.Agda} is the internal disjunction of `Q`{.Agda} and its negation, a truth value of `Ω♯⁺ ℓ`{.Agda}.
<!--zh-->
判定 `D`{.Agda} 是 `Q`{.Agda} 与其否定的内部析取，它是 `Ω♯⁺ ℓ`{.Agda} 的真值。
<!--ja-->
判定 `D`{.Agda} は `Q`{.Agda} とその否定の内部の選言であり、`Ω♯⁺ ℓ`{.Agda} の真理値である。
<!--/-->

```agda
    D : Ω♯⁺ ℓ
    D = Q ∨̃ ¬̃ Q
```

<!--en-->
**Corollary** (`byCases`{.Agda}) A null goal can be proved by cases on any proposition `Q`{.Agda} at level `ℓ-suc ℓ`{.Agda}, null or not. Decide its sheaf existential `∥ ⟨ Q ⟩ ∥♯ₚ[ ℓ ]`{.Agda}, which is a truth value of `Ω♯⁺ ℓ`{.Agda}, by `excluded-middle`{.Agda}. In the left branch, `rec♯`{.Agda} eliminates the sheaf existential into the goal through `f`{.Agda}; in the right branch, a refutation of the sheaf existential refutes `Q`{.Agda}, and `g`{.Agda} applies.
<!--zh-->
**推论** (`byCases`{.Agda}) 零化的目标可以对等级 `ℓ-suc ℓ`{.Agda} 上的任意命题 `Q`{.Agda} 分情形来证明，无论它是否零化。由 `excluded-middle`{.Agda} 判定它的层化存在量化 `∥ ⟨ Q ⟩ ∥♯ₚ[ ℓ ]`{.Agda}，后者是 `Ω♯⁺ ℓ`{.Agda} 的一个真值。在左分支中，`rec♯`{.Agda} 经由 `f`{.Agda} 把层化存在量化消去到目标中；在右分支中，层化存在量化的反驳反驳了 `Q`{.Agda}，于是可以使用 `g`{.Agda}。
<!--ja-->
**系** (`byCases`{.Agda}) 零化命題であるゴールは、零化命題であるかどうかによらず、レベル `ℓ-suc ℓ`{.Agda} の任意の命題 `Q`{.Agda} についての場合分けで証明できる。`Ω♯⁺ ℓ`{.Agda} の真理値であるその層化存在量化 `∥ ⟨ Q ⟩ ∥♯ₚ[ ℓ ]`{.Agda} を `excluded-middle`{.Agda} で判定する。左の分岐では、`rec♯`{.Agda} が `f`{.Agda} を通して層化存在量化をゴールへ除去する。右の分岐では、層化存在量化の反駁が `Q`{.Agda} を反駁し、`g`{.Agda} が使える。
<!--/-->

```agda
  byCases : ∀ {ℓ'} (Q : hProp (ℓ-suc ℓ)) (Z : hProp ℓ') → isNull ℓ Z
          → (⟨ Q ⟩ → ⟨ Z ⟩) → (⟨ ¬ Q ⟩ → ⟨ Z ⟩) → ⟨ Z ⟩
  byCases Q Z nZ f g = rec♯ Z nZ (⊎-rec (rec♯ Z nZ f) (λ n → g λ q → ⊥*-rec (n ∣ q ∣♯)))
    (excluded-middle (∥ ⟨ Q ⟩ ∥♯ₚ[ ℓ ] , null∥∥♯ ⟨ Q ⟩))
```

</div>
</details>

<!--en-->
Internal excluded middle does not yield the external decision `⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩`{.Agda}. That decision is a proposition, and it is irrefutable, but it is not null in general; if it were, `byCases`{.Agda} would prove it and decide `Q`{.Agda} from outside.

## Resizing cannot be found inside

The theorem `excluded-middle`{.Agda} found excluded middle inside the logic of null propositions, but only after assuming null resizing. Excluded middle was not assumed; perhaps resizing need not be assumed either, and an internal argument supplies it. This section shows that it does not: one level up, internal excluded middle is null resizing.

**Lemma** (`LEM♯⁺→NullResizing`{.Agda}) Internal excluded middle one level up implies null resizing. A null proposition `A`{.Agda} is a truth value of `Ω♯⁺ ℓ`{.Agda}, so internal excluded middle decides it in the sheaf existential, and `decided-small`{.Agda} takes the copy out: truth if `A`{.Agda} holds, falsity if it is refuted.
<!--zh-->
内部排中律并不给出外部判定 `⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩`{.Agda}。这个判定是命题，也是不可反驳的，但一般不是零化命题；若它是零化命题，`byCases`{.Agda} 就会证明它，从而从外部判定 `Q`{.Agda}。

## 降级无法在内部找到

定理 `excluded-middle`{.Agda} 在零化命题的逻辑内部找到了排中律，但这是在假设零化命题降级之后。排中律并非被假设的；也许降级同样不必假设，某个内部论证会提供它。本节说明并非如此：高一个等级时，内部排中律就是零化命题降级。

**引理** (`LEM♯⁺→NullResizing`{.Agda}) 高一级的内部排中律蕴涵零化命题降级。零化命题 `A`{.Agda} 是 `Ω♯⁺ ℓ`{.Agda} 的真值，所以内部排中律在层化存在量化中判定它，`decided-small`{.Agda} 再取出副本：`A`{.Agda} 成立时是真，被反驳时是假。
<!--ja-->
内部排中律は外部の判定 `⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩`{.Agda} を与えない。この判定は命題であり反論不能でもあるが、一般には零化命題ではない。もし零化命題なら、`byCases`{.Agda} がそれを証明し、外部から `Q`{.Agda} を判定してしまう。

## リサイズは内部では見いだせない

定理 `excluded-middle`{.Agda} は零化命題の論理の内部に排中律を見いだしたが、それは零化命題リサイズを仮定した後のことであった。排中律は仮定されたのではない。それならリサイズも仮定しなくてよく、内部の論証がそれを与えるのかもしれない。本節はそうではないことを示す。一つ上のレベルでは、内部排中律は零化命題リサイズにほかならない。

**補題** (`LEM♯⁺→NullResizing`{.Agda}) 一つ上のレベルの内部排中律は零化命題リサイズを含意する。零化命題 `A`{.Agda} は `Ω♯⁺ ℓ`{.Agda} の真理値なので、内部排中律がそれを層化存在量化の中で判定し、`decided-small`{.Agda} が複製を取り出す。`A`{.Agda} が成り立てば真、反駁されれば偽である。
<!--/-->

```agda
LEM♯⁺→NullResizing : ∀ {ℓ} → LEM♯⁺ ℓ → NullResizing ℓ
LEM♯⁺→NullResizing iem A nA =
  decided-small A nA (map♯ (⊎-rec inl (λ n → inr λ a → ⊥*-rec (n a))) (iem (A , nA)))
```

<!--en-->
**Theorem (resizing cannot be found inside)** (`LEM♯⁺↔NullResizing`{.Agda}) Internal excluded middle one level up is equivalent to null resizing. Forward is `LEM♯⁺→NullResizing`{.Agda}; backward is `excluded-middle`{.Agda} in the module `Classical`{.Agda}.
<!--zh-->
**定理 (降级无法在内部找到)** (`LEM♯⁺↔NullResizing`{.Agda}) 高一级的内部排中律等价于零化命题降级。正方向是 `LEM♯⁺→NullResizing`{.Agda}，反方向是模块 `Classical`{.Agda} 中的 `excluded-middle`{.Agda}。
<!--ja-->
**定理 (リサイズは内部では見いだせない)** (`LEM♯⁺↔NullResizing`{.Agda}) 一つ上のレベルの内部排中律は、零化命題リサイズと同値である。順方向は `LEM♯⁺→NullResizing`{.Agda} であり、逆方向はモジュール `Classical`{.Agda} の `excluded-middle`{.Agda} である。
<!--/-->

```agda
LEM♯⁺↔NullResizing : ∀ {ℓ} → (LEM♯⁺ ℓ → NullResizing ℓ) × (NullResizing ℓ → LEM♯⁺ ℓ)
LEM♯⁺↔NullResizing = LEM♯⁺→NullResizing , Classical.excluded-middle
```

<!--en-->
So finding internal excluded middle one level up would have been finding the assumption itself. What holds for free at a single level, internal excluded middle, costs exactly null resizing one level up, and nothing in the logic of null propositions supplies it.

## Weak excluded middle is stable resizing

The same two arguments, restricted to the stable propositions, relate the weak form to the weaker atom. A refutation `¬̃ Q`{.Agda} is a negation, so it is stable at every level, and stable resizing applies to its double negation.

**Lemma** (`StableResizing→WLEM♯⁺`{.Agda}) Stable resizing implies internal weak excluded middle one level up. The double negation `N`{.Agda} of a truth value `Q`{.Agda} is null at its own level, by `null⇒`{.Agda}, so stable resizing gives it a small copy. By cases on `N`{.Agda} through that copy (`byCasesˢ`{.Agda}): if `N`{.Agda} holds, the right alternative holds; if `N`{.Agda} is refuted, then so is every proof of `Q`{.Agda}, and the left alternative holds.
<!--zh-->
所以，在高一级找到内部排中律，就等于找到了这个假设本身。在同一等级上免费成立的内部排中律，在高一个等级上恰好需要零化命题降级，零化命题的逻辑中没有任何东西能提供它。

## 弱排中律即稳定命题降级

把同样的两个论证限制到稳定命题上，就把弱形式与较弱的原子联系起来。反驳 `¬̃ Q`{.Agda} 是否定，所以在每个等级上都是稳定的，稳定命题降级可以作用于它的双重否定。

**引理** (`StableResizing→WLEM♯⁺`{.Agda}) 稳定命题降级蕴涵高一级的内部弱排中律。真值 `Q`{.Agda} 的双重否定 `N`{.Agda} 由 `null⇒`{.Agda} 在自身等级上是零化的，所以稳定命题降级给它一个小副本。借这个副本对 `N`{.Agda} 分情形 (`byCasesˢ`{.Agda})：若 `N`{.Agda} 成立，右边的选项成立；若 `N`{.Agda} 被反驳，则 `Q`{.Agda} 的每个证明也被反驳，左边的选项成立。
<!--ja-->
したがって、一つ上のレベルで内部排中律を見いだすことは、仮定そのものを見いだすことにほかならなかった。同じレベルでは無償に成り立つ内部排中律は、一つ上のレベルではちょうど零化命題リサイズを要し、零化命題の論理の中のどんなものもそれを与えない。

## 弱排中律は安定命題リサイズである

同じ二つの論証を安定な命題に制限すると、弱い形がより弱い原子と結び付く。反駁 `¬̃ Q`{.Agda} は否定なので、どのレベルでも安定であり、その二重否定に安定命題リサイズが適用できる。

**補題** (`StableResizing→WLEM♯⁺`{.Agda}) 安定命題リサイズは、一つ上のレベルの内部弱排中律を含意する。真理値 `Q`{.Agda} の二重否定 `N`{.Agda} は、`null⇒`{.Agda} によって自分のレベルで零化命題なので、安定命題リサイズがそれに小さな複製を与える。その複製を通して `N`{.Agda} について場合分けする (`byCasesˢ`{.Agda})。`N`{.Agda} が成り立てば右の選択肢が成り立つ。`N`{.Agda} が反駁されれば `Q`{.Agda} のどの証明も反駁され、左の選択肢が成り立つ。
<!--/-->

```agda
StableResizing→WLEM♯⁺ : ∀ {ℓ} → StableResizing ℓ → WLEM♯⁺ ℓ
StableResizing→WLEM♯⁺ {ℓ} sr Q = byCasesˢ (N .fst) (sr (N .fst) nN) ((¬̃ Q ∨̃ N) .fst) ((¬̃ Q ∨̃ N) .snd)
  (λ nnq → ∣ inr nnq ∣♯) (λ n → ∣ inl (λ q → ⊥₀-rec (n λ nq → nq q)) ∣♯)
  where
```

<!--en-->
Here `N`{.Agda} is `¬̃ ¬̃ Q`{.Agda}, and `nN`{.Agda} is its nullness at level `ℓ-suc ℓ`{.Agda}: an implication into falsity is null wherever falsity is.
<!--zh-->
这里 `N`{.Agda} 是 `¬̃ ¬̃ Q`{.Agda}，`nN`{.Agda} 是它在等级 `ℓ-suc ℓ`{.Agda} 上的零化性：只要假是零化的，到假的蕴涵就是零化的。
<!--ja-->
ここで `N`{.Agda} は `¬̃ ¬̃ Q`{.Agda} であり、`nN`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} でのその零化性である。偽への含意は、偽が零化命題であるところではどこでも零化命題である。
<!--/-->

```agda
  open Connectives {ℓ} {ℓ-suc ℓ}
  N : Ω♯⁺ ℓ
  N = ¬̃ ¬̃ Q
  nN : isNull (ℓ-suc ℓ) (N .fst)
  nN = null⇒ (ℓ-suc ℓ) ((¬̃ Q) .fst) ⊥ (null⊥ (ℓ-suc ℓ))
```

<!--en-->
**Lemma** (`WLEM♯⁺→StableResizing`{.Agda}) Conversely, internal weak excluded middle one level up implies stable resizing. A stable proposition `A`{.Agda} is null for level `ℓ`{.Agda} by `lowerNull`{.Agda}, so weak excluded middle applies to it. Its stability turns irrefutability into a proof, which turns the weak decision into a decision of `A`{.Agda}, and `decided-small`{.Agda} takes the copy out.
<!--zh-->
**引理** (`WLEM♯⁺→StableResizing`{.Agda}) 反过来，高一级的内部弱排中律蕴涵稳定命题降级。由 `lowerNull`{.Agda}，稳定命题 `A`{.Agda} 相对于等级 `ℓ`{.Agda} 是零化的，所以弱排中律适用于它。它的稳定性把不可反驳性变成证明，从而把弱判定变成 `A`{.Agda} 的判定，`decided-small`{.Agda} 再取出副本。
<!--ja-->
**補題** (`WLEM♯⁺→StableResizing`{.Agda}) 逆に、一つ上のレベルの内部弱排中律は安定命題リサイズを含意する。安定な命題 `A`{.Agda} は `lowerNull`{.Agda} によってレベル `ℓ`{.Agda} に関して零化命題なので、弱排中律が適用できる。その安定性が反論不能性を証明に変え、弱い判定を `A`{.Agda} の判定に変える。`decided-small`{.Agda} が複製を取り出す。
<!--/-->

```agda
WLEM♯⁺→StableResizing : ∀ {ℓ} → WLEM♯⁺ ℓ → StableResizing ℓ
WLEM♯⁺→StableResizing {ℓ} w A nA = decided-small A (lowerNull A nA) (map♯ decide (w (A , lowerNull A nA)))
  where
```

<!--en-->
The helper `decide`{.Agda} reads the two alternatives. A refutation into the lifted falsity becomes a refutation into the empty type. An irrefutability proof gives the double negation of `A`{.Agda}, and the nullness of `A`{.Agda} at its own level, applied to `A`{.Agda} itself, proves `A`{.Agda}.
<!--zh-->
辅助函数 `decide`{.Agda} 读取两个选项。到抬升后的假的反驳变成到空类型的反驳。不可反驳性的证明给出 `A`{.Agda} 的双重否定，而 `A`{.Agda} 在自身等级上的零化性作用于 `A`{.Agda} 本身，便证明了 `A`{.Agda}。
<!--ja-->
補助関数 `decide`{.Agda} は二つの選択肢を読む。持ち上げた偽への反駁は空型への反駁になる。反論不能性の証明は `A`{.Agda} の二重否定を与え、`A`{.Agda} の自分のレベルでの零化性を `A`{.Agda} 自身に適用すれば `A`{.Agda} が証明される。
<!--/-->

```agda
  open Connectives {ℓ} {ℓ-suc ℓ}
  decide : ⟨ ¬̃ (A , lowerNull A nA) ⟩♯ ⊎ ⟨ ¬̃ ¬̃ (A , lowerNull A nA) ⟩♯ → ⟨ A ⟩ ⊎ ⟨ ¬ A ⟩
  decide (inl na)  = inr λ a → ⊥*-rec (na a)
  decide (inr nna) = inl (nA A (λ na → ⊥*-rec (nna λ a → ⊥₀-rec (na a))) λ a → a)
```

<!--en-->
**Corollary** (`StableResizing↔WLEM♯⁺`{.Agda}) Stable resizing is equivalent to internal weak excluded middle one level up.
<!--zh-->
**推论** (`StableResizing↔WLEM♯⁺`{.Agda}) 稳定命题降级等价于高一级的内部弱排中律。
<!--ja-->
**系** (`StableResizing↔WLEM♯⁺`{.Agda}) 安定命題リサイズは、一つ上のレベルの内部弱排中律と同値である。
<!--/-->

```agda
StableResizing↔WLEM♯⁺ : ∀ {ℓ} → (StableResizing ℓ → WLEM♯⁺ ℓ) × (WLEM♯⁺ ℓ → StableResizing ℓ)
StableResizing↔WLEM♯⁺ = StableResizing→WLEM♯⁺ , WLEM♯⁺→StableResizing
```

<!--en-->
## External excluded middle

This book assumes neither excluded middle nor its weak form, but each can be taken as a hypothesis and compared with the atoms. Each of them says that a type of truth values at level `ℓ`{.Agda} is the two-element type: the map from the Booleans that sends `true`{.Agda} to truth and `false`{.Agda} to falsity is an equivalence. A type equivalent to the Booleans is small, so each principle of this kind yields atoms of resizing.

**Definition** (`LEM`{.Agda}) Excluded middle at level `ℓ`{.Agda} decides every proposition at level `ℓ`{.Agda}: it either holds or is refuted.
<!--zh-->
## 外部排中律

本书既不假设排中律，也不假设它的弱形式，但可以把它们分别作为假设，与原子相比较。它们每一条都说等级 `ℓ`{.Agda} 上的某个真值类型就是二元类型：把 `true`{.Agda} 送到真、把 `false`{.Agda} 送到假的布尔值映射是等价。与布尔值等价的类型是小的，所以每条这样的原理都给出降级的原子。

**定义** (`LEM`{.Agda}) 等级 `ℓ`{.Agda} 上的排中律判定等级 `ℓ`{.Agda} 上的每个命题：它要么成立，要么被反驳。
<!--ja-->
## 外部の排中律

本書は排中律もその弱い形も仮定しないが、それぞれを仮説として扱えば、原子と比較できる。どちらも、レベル `ℓ`{.Agda} のある真理値の型が二元型であることを述べる。すなわち、`true`{.Agda} を真に、`false`{.Agda} を偽に送るブール値からの写像が同値である。ブール値と同値な型は小さいので、この種の原理はそれぞれリサイズの原子を与える。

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
The two-element type is small at every level. Weak excluded middle collapses the small truth values, the sheafified Booleans, to the Booleans themselves, and so it gives the size atom inside the sheaf.

**Lemma** (`WLEM→Ω♯Resizing`{.Agda}) Weak excluded middle at level `ℓ`{.Agda} implies Ω♯-resizing: the Booleans lifted to level `ℓ`{.Agda} are a small copy of `Ω♯ ℓ`{.Agda}, through `bit♯`{.Agda}.
<!--zh-->
二元类型在每个等级上都是小的。弱排中律把小真值，即层化的布尔值，压缩为布尔值本身，所以它给出层内的大小原子。

**引理** (`WLEM→Ω♯Resizing`{.Agda}) 等级 `ℓ`{.Agda} 上的弱排中律蕴涵 Ω♯ 降级：抬升到等级 `ℓ`{.Agda} 的布尔值经由 `bit♯`{.Agda} 成为 `Ω♯ ℓ`{.Agda} 的小副本。
<!--ja-->
二元型はどのレベルでも小さい。弱排中律は小さな真理値、すなわち層化したブール値をブール値そのものに潰すので、層の内側の大きさの原子を与える。

**補題** (`WLEM→Ω♯Resizing`{.Agda}) レベル `ℓ`{.Agda} の弱排中律は Ω♯ リサイズを含意する。レベル `ℓ`{.Agda} へ持ち上げたブール値が、`bit♯`{.Agda} を通して `Ω♯ ℓ`{.Agda} の小さな複製になる。
<!--/-->

```agda
WLEM→Ω♯Resizing : ∀ {ℓ} → WLEM ℓ → Ω♯Resizing ℓ
WLEM→Ω♯Resizing {ℓ} wem = Lift {ℓ-zero} {ℓ} Bool , bit♯ , WLEM→isEquivBit♯ wem
```

<!--en-->
Excluded middle also reaches the two atoms outside the sheaf. Under it, the only irrefutable propositions at level `ℓ`{.Agda} are the true ones, so the tests at level `ℓ`{.Agda} see everything.

**Lemma** (`LEM→isNull`{.Agda}) Under excluded middle at level `ℓ`{.Agda}, every proposition, at any level, is null for level `ℓ`{.Agda}. Decide the irrefutable hypothesis `P`{.Agda}: a proof of it gives the conclusion through `f`{.Agda}, and a refutation is excluded by irrefutability.
<!--zh-->
排中律还触及层外的两个原子。在它之下，等级 `ℓ`{.Agda} 上的不可反驳命题只有真命题，所以等级 `ℓ`{.Agda} 上的检验能看见一切。

**引理** (`LEM→isNull`{.Agda}) 在等级 `ℓ`{.Agda} 上的排中律之下，任意等级上的每个命题相对于等级 `ℓ`{.Agda} 都是零化的。判定不可反驳的假设 `P`{.Agda}：它的证明经由 `f`{.Agda} 给出结论，它的反驳则被不可反驳性排除。
<!--ja-->
排中律は層の外の二つの原子にも届く。そのもとでは、レベル `ℓ`{.Agda} の反論不能な命題は真な命題だけなので、レベル `ℓ`{.Agda} の検査はすべてを見る。

**補題** (`LEM→isNull`{.Agda}) レベル `ℓ`{.Agda} の排中律のもとでは、任意のレベルのすべての命題がレベル `ℓ`{.Agda} に関して零化命題である。反論不能な仮定 `P`{.Agda} を判定すればよい。その証明は `f`{.Agda} を通して結論を与え、その反駁は反論不能性によって排除される。
<!--/-->

```agda
LEM→isNull : ∀ {ℓ ℓ'} → LEM ℓ → (A : hProp ℓ') → isNull ℓ A
LEM→isNull em A P d f = ⊎-rec f (λ np → ⊥₀-rec (d np)) (em P)
```

<!--en-->
**Lemma** (`LEM→CoveredResizing`{.Agda}) Excluded middle at level `ℓ`{.Agda} implies covered resizing. A covered proposition `P`{.Agda} is null by `LEM→isNull`{.Agda}, so its sheaf existential gives a proof of it through `rec♯`{.Agda}, and truth is its copy.
<!--zh-->
**引理** (`LEM→CoveredResizing`{.Agda}) 等级 `ℓ`{.Agda} 上的排中律蕴涵覆盖命题降级。由 `LEM→isNull`{.Agda}，被覆盖的命题 `P`{.Agda} 是零化的，所以它的层化存在量化经由 `rec♯`{.Agda} 给出它的证明，而真就是它的副本。
<!--ja-->
**補題** (`LEM→CoveredResizing`{.Agda}) レベル `ℓ`{.Agda} の排中律は被覆命題リサイズを含意する。被覆された命題 `P`{.Agda} は `LEM→isNull`{.Agda} によって零化命題なので、その層化存在量化は `rec♯`{.Agda} を通して `P`{.Agda} の証明を与え、真がその複製になる。
<!--/-->

```agda
LEM→CoveredResizing : ∀ {ℓ} → LEM ℓ → CoveredResizing ℓ
LEM→CoveredResizing {ℓ} em P t = ⊤ , propBiimpl→Equiv ⟨ P ⟩isProp ⟨ ⊤ {ℓ} ⟩isProp (λ _ → tt*)
  (λ _ → rec♯ P (LEM→isNull em P) (λ p → p) t)
```

<!--en-->
**Lemma** (`LEM→Ω♭Resizing`{.Agda}) Excluded middle at level `ℓ`{.Agda} implies Ω♭-resizing: every irrefutable proposition equals truth, so the unit type at level `ℓ`{.Agda} is a small copy of `Ω♭ ℓ`{.Agda}. Irrefutability is a proposition, so `Σ≡Prop`{.Agda} reduces the equation to the propositions, and the decision of `Q`{.Agda} proves `Q`{.Agda}, its refutation being excluded.
<!--zh-->
**引理** (`LEM→Ω♭Resizing`{.Agda}) 等级 `ℓ`{.Agda} 上的排中律蕴涵 Ω♭ 降级：每个不可反驳命题都等于真，所以等级 `ℓ`{.Agda} 上的单位类型是 `Ω♭ ℓ`{.Agda} 的小副本。不可反驳性是命题，所以 `Σ≡Prop`{.Agda} 把等式化归为命题之间的等式，而 `Q`{.Agda} 的判定证明了 `Q`{.Agda}，因为它的反驳被排除。
<!--ja-->
**補題** (`LEM→Ω♭Resizing`{.Agda}) レベル `ℓ`{.Agda} の排中律は Ω♭ リサイズを含意する。反論不能な命題はすべて真に等しいので、レベル `ℓ`{.Agda} の単位型が `Ω♭ ℓ`{.Agda} の小さな複製になる。反論不能性は命題なので、`Σ≡Prop`{.Agda} が等式を命題の間の等式に帰着させ、`Q`{.Agda} の判定が `Q`{.Agda} を証明する。その反駁は排除されるからである。
<!--/-->

```agda
LEM→Ω♭Resizing : ∀ {ℓ} → LEM ℓ → Ω♭Resizing ℓ
LEM→Ω♭Resizing {ℓ} em = ⊤* , isoToEquiv (iso (λ _ → ⊤ , λ k → k tt*) (λ _ → tt*) collapse (λ _ → refl))
  where
```

<!--en-->
The helper `collapse`{.Agda} identifies every irrefutable proposition with truth.
<!--zh-->
辅助函数 `collapse`{.Agda} 把每个不可反驳命题等同于真。
<!--ja-->
補助関数 `collapse`{.Agda} は、反論不能な命題をすべて真と同一視する。
<!--/-->

```agda
  collapse : (D : Ω♭ ℓ) → (⊤ , λ k → k tt*) ≡ D
  collapse (Q , d) = Σ≡Prop (λ _ → isPropΠ λ _ → isProp⊥)
    (⇔toPath (λ _ → ⊎-rec (λ q → q) (λ nq → ⊥₀-rec (d nq)) (em Q)) (λ _ → tt*))
```

<!--en-->
The external principles at level `ℓ`{.Agda} thus give atoms of resizing, though not null resizing, which concerns the level above.

| External principle | Says | Gives |
| --- | --- | --- |
| `LEM ℓ`{.Agda} | `hProp ℓ`{.Agda} is the Booleans | covered resizing, Ω♭-resizing, and weak excluded middle |
| `WLEM ℓ`{.Agda} | `Ω♯ ℓ`{.Agda} is the Booleans | Ω♯-resizing |
: The external principles at level `ℓ`{.Agda} and the atoms they give
<!--zh-->
于是等级 `ℓ`{.Agda} 上的外部原理给出若干降级原子，但不给出零化命题降级，因为后者涉及高一级。

| 外部原理 | 内容 | 给出 |
| --- | --- | --- |
| `LEM ℓ`{.Agda} | `hProp ℓ`{.Agda} 就是布尔值 | 覆盖命题降级、Ω♭ 降级以及弱排中律 |
| `WLEM ℓ`{.Agda} | `Ω♯ ℓ`{.Agda} 就是布尔值 | Ω♯ 降级 |
: 等级 `ℓ`{.Agda} 上的外部原理及其给出的原子
<!--ja-->
したがってレベル `ℓ`{.Agda} の外部の原理はリサイズの原子を与えるが、零化命題リサイズは与えない。零化命題リサイズは一つ上のレベルにかかわるからである。

| 外部の原理 | 内容 | 与えるもの |
| --- | --- | --- |
| `LEM ℓ`{.Agda} | `hProp ℓ`{.Agda} がブール値である | 被覆命題リサイズ、Ω♭ リサイズ、弱排中律 |
| `WLEM ℓ`{.Agda} | `Ω♯ ℓ`{.Agda} がブール値である | Ω♯ リサイズ |
: レベル `ℓ`{.Agda} の外部の原理とそれが与える原子
<!--/-->

<!--en-->
## External excluded middle one level up

One level up, an external principle splits into the same principle at the level below and an internal principle one level up. Both parts of the split begin by passing a principle down one level.

**Lemma** (`lowerLEM`{.Agda}) Excluded middle at level `ℓ-suc ℓ`{.Agda} gives it at level `ℓ`{.Agda}: decide the lift of `P`{.Agda} to level `ℓ-suc ℓ`{.Agda} and carry the decision back along `lower`{.Agda} and `lift`{.Agda}.
<!--zh-->
## 高一级的外部排中律

高一个等级时，外部原理拆成低一级的同一原理与高一级的内部原理。拆分的两个部分都从把原理下传一个等级开始。

**引理** (`lowerLEM`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上的排中律给出等级 `ℓ`{.Agda} 上的排中律：判定 `P`{.Agda} 抬升到等级 `ℓ-suc ℓ`{.Agda} 后的命题，再经由 `lower`{.Agda} 与 `lift`{.Agda} 把判定带回来。
<!--ja-->
## 一つ上のレベルの外部の排中律

一つ上のレベルでは、外部の原理は、一つ下のレベルの同じ原理と一つ上のレベルの内部の原理とに分かれる。分解の二つの部分はどちらも、原理を一つ下のレベルへ下ろすことから始まる。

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
**Theorem** (`LEM↔LEM×LEM♯⁺`{.Agda}) Excluded middle at level `ℓ-suc ℓ`{.Agda} holds exactly when excluded middle at level `ℓ`{.Agda} and internal excluded middle one level up both hold. Forward, `fwd`{.Agda} lowers excluded middle by `lowerLEM`{.Agda} and wraps each external decision of a truth value into the sheaf existential.
<!--zh-->
**定理** (`LEM↔LEM×LEM♯⁺`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上的排中律成立，恰好当等级 `ℓ`{.Agda} 上的排中律与高一级的内部排中律都成立。正方向上，`fwd`{.Agda} 用 `lowerLEM`{.Agda} 把排中律降下来，并把真值的每个外部判定装进层化存在量化。
<!--ja-->
**定理** (`LEM↔LEM×LEM♯⁺`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} の排中律が成り立つのは、レベル `ℓ`{.Agda} の排中律と一つ上のレベルの内部排中律がともに成り立つときであり、そのときに限る。順方向では、`fwd`{.Agda} が `lowerLEM`{.Agda} で排中律を下ろし、真理値の各外部判定を層化存在量化に包む。
<!--/-->

```agda
LEM↔LEM×LEM♯⁺ : ∀ {ℓ} → (LEM (ℓ-suc ℓ) → LEM ℓ × LEM♯⁺ ℓ) × (LEM ℓ × LEM♯⁺ ℓ → LEM (ℓ-suc ℓ))
LEM↔LEM×LEM♯⁺ {ℓ} = fwd , bwd
  where
  fwd : LEM (ℓ-suc ℓ) → LEM ℓ × LEM♯⁺ ℓ
  fwd em = lowerLEM em , λ Q → ∣ ⊎-rec inl (λ nq → inr λ q → ⊥₀-rec (nq q)) (em (Q .fst)) ∣♯
```

<!--en-->
Backward, `bwd`{.Agda} decides a proposition `P`{.Agda} at level `ℓ-suc ℓ`{.Agda}. Excluded middle at level `ℓ`{.Agda} makes `P`{.Agda} null (`LEM→isNull`{.Agda}), so it is a truth value of `Ω♯⁺ ℓ`{.Agda} and internal excluded middle decides it in the sheaf existential. Its decision is null for the same reason, so `rec♯`{.Agda} takes the decision out of the sheaf existential.
<!--zh-->
反方向上，`bwd`{.Agda} 判定等级 `ℓ-suc ℓ`{.Agda} 上的命题 `P`{.Agda}。等级 `ℓ`{.Agda} 上的排中律使 `P`{.Agda} 成为零化命题 (`LEM→isNull`{.Agda})，所以它是 `Ω♯⁺ ℓ`{.Agda} 的真值，内部排中律在层化存在量化中判定它。出于同样的理由，它的判定也是零化命题，所以 `rec♯`{.Agda} 把判定从层化存在量化中取出来。
<!--ja-->
逆方向では、`bwd`{.Agda} がレベル `ℓ-suc ℓ`{.Agda} の命題 `P`{.Agda} を判定する。レベル `ℓ`{.Agda} の排中律は `P`{.Agda} を零化命題にする (`LEM→isNull`{.Agda}) ので、`P`{.Agda} は `Ω♯⁺ ℓ`{.Agda} の真理値であり、内部排中律がそれを層化存在量化の中で判定する。同じ理由でその判定も零化命題なので、`rec♯`{.Agda} が判定を層化存在量化から取り出す。
<!--/-->

```agda
  bwd : LEM ℓ × LEM♯⁺ ℓ → LEM (ℓ-suc ℓ)
  bwd (em , iem) P = rec♯ (decProp P) (LEM→isNull em (decProp P))
    (⊎-rec inl (λ n → inr λ p → ⊥*-rec (n p))) (iem (P , LEM→isNull em P))
```

<!--en-->
**Theorem** (`WLEM↔WLEM×WLEM♯⁺`{.Agda}) Weak excluded middle at level `ℓ-suc ℓ`{.Agda} holds exactly when weak excluded middle at level `ℓ`{.Agda} and internal weak excluded middle one level up both hold. Forward is as before, with `lowerWLEM`{.Agda}: each external weak decision, with its targets lifted, is wrapped into the sheaf existential.
<!--zh-->
**定理** (`WLEM↔WLEM×WLEM♯⁺`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上的弱排中律成立，恰好当等级 `ℓ`{.Agda} 上的弱排中律与高一级的内部弱排中律都成立。正方向与前面相同，用 `lowerWLEM`{.Agda}：每个外部弱判定在目标抬升之后装进层化存在量化。
<!--ja-->
**定理** (`WLEM↔WLEM×WLEM♯⁺`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} の弱排中律が成り立つのは、レベル `ℓ`{.Agda} の弱排中律と一つ上のレベルの内部弱排中律がともに成り立つときであり、そのときに限る。順方向は前と同じく `lowerWLEM`{.Agda} を使い、外部の弱い判定を、終域を持ち上げたうえで層化存在量化に包む。
<!--/-->

```agda
WLEM↔WLEM×WLEM♯⁺ : ∀ {ℓ} → (WLEM (ℓ-suc ℓ) → WLEM ℓ × WLEM♯⁺ ℓ) × (WLEM ℓ × WLEM♯⁺ ℓ → WLEM (ℓ-suc ℓ))
WLEM↔WLEM×WLEM♯⁺ {ℓ} = fwd , bwd
  where
```

<!--en-->
In `fwd`{.Agda}, a refutation into the empty type becomes one into the lifted falsity, and a double negation is translated in the same way.
<!--zh-->
在 `fwd`{.Agda} 中，到空类型的反驳变成到抬升后的假的反驳，双重否定也以同样的方式翻译。
<!--ja-->
`fwd`{.Agda} では、空型への反駁を持ち上げた偽への反駁に変え、二重否定も同じように翻訳する。
<!--/-->

```agda
  fwd : WLEM (ℓ-suc ℓ) → WLEM ℓ × WLEM♯⁺ ℓ
  fwd wem = lowerWLEM wem , λ Q → ∣ ⊎-rec (λ nq → inl λ q → ⊥₀-rec (nq q))
    (λ nnq → inr λ nq → ⊥₀-rec (nnq λ q → ⊥*-rec (nq q))) (wem (Q .fst)) ∣♯
```

<!--en-->
Backward goes through stable resizing. Internal weak excluded middle gives the stable proposition `¬ P`{.Agda} a small copy `C`{.Agda} (`WLEM♯⁺→StableResizing`{.Agda}), and weak excluded middle at level `ℓ`{.Agda} decides `C`{.Agda}. If `C`{.Agda} is refuted, so is `¬ P`{.Agda}, and `P`{.Agda} is irrefutable; if `C`{.Agda} is irrefutable, so is `¬ P`{.Agda}, and since a triple negation is a negation, `P`{.Agda} is refuted.
<!--zh-->
反方向经由稳定命题降级。内部弱排中律为稳定命题 `¬ P`{.Agda} 提供小副本 `C`{.Agda} (`WLEM♯⁺→StableResizing`{.Agda})，等级 `ℓ`{.Agda} 上的弱排中律判定 `C`{.Agda}。若 `C`{.Agda} 被反驳，则 `¬ P`{.Agda} 被反驳，`P`{.Agda} 不可反驳；若 `C`{.Agda} 不可反驳，则 `¬ P`{.Agda} 不可反驳，而三重否定就是否定，所以 `P`{.Agda} 被反驳。
<!--ja-->
逆方向は安定命題リサイズを経由する。内部弱排中律は安定な命題 `¬ P`{.Agda} に小さな複製 `C`{.Agda} を与え (`WLEM♯⁺→StableResizing`{.Agda})、レベル `ℓ`{.Agda} の弱排中律が `C`{.Agda} を判定する。`C`{.Agda} が反駁されれば `¬ P`{.Agda} も反駁され、`P`{.Agda} は反論不能である。`C`{.Agda} が反論不能なら `¬ P`{.Agda} も反論不能であり、三重否定は否定なので、`P`{.Agda} は反駁される。
<!--/-->

```agda
  bwd : WLEM ℓ × WLEM♯⁺ ℓ → WLEM (ℓ-suc ℓ)
  bwd (wem , w) P = ⊎-rec (λ nc → inr λ np → nc (equivFun (c .snd) np))
    (λ nnc → inl λ p → nnc λ x → invEq (c .snd) x p) (wem (c .fst))
    where c = WLEM♯⁺→StableResizing w (¬ P) (null¬ (ℓ-suc ℓ) P)
```

<!--en-->
In the figure, the left column holds the external principles at level $\ell$, the middle column the external principles at level $\ell+1$, and the right column the internal principles one level up. The dashed lines assemble each principle at level $\ell+1$ from its two factors, as the two theorems state. The arrow is `LEM→WLEM`{.Agda}; beside the internal principles stand the atoms they are equivalent to.
<!--zh-->
图中的左列是等级 $\ell$ 上的外部原理，中列是等级 $\ell+1$ 上的外部原理，右列是高一级的内部原理。虚线按两条定理所述，把等级 $\ell+1$ 上的每条原理由它的两个因子组装起来。箭头是 `LEM→WLEM`{.Agda}；内部原理旁边标出与它们等价的原子。
<!--ja-->
図中の左の列はレベル $\ell$ の外部の原理、中央の列はレベル $\ell+1$ の外部の原理、右の列は一つ上のレベルの内部の原理である。破線は、二つの定理が述べるとおり、レベル $\ell+1$ の各原理をその二つの因子から組み立てる。矢印は `LEM→WLEM`{.Agda} であり、内部の原理の傍らにはそれと同値な原子を記す。
<!--/-->

<figure class="book-diagram" id="fig-excluded-middle-atoms" aria-describedby="fig-excluded-middle-atoms-caption">
<div class="diagram-framed">
<div class="path-stage" style="aspect-ratio:560/330">
<svg viewBox="0 0 560 330" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="205" y="10" width="150" height="40"/>
<rect class="diagram-space-shape" x="20" y="110" width="150" height="40"/>
<rect class="diagram-space-shape" x="390" y="110" width="150" height="40"/>
<rect class="diagram-space-shape" x="205" y="170" width="150" height="40"/>
<rect class="diagram-space-shape" x="20" y="270" width="150" height="40"/>
<rect class="diagram-space-shape" x="390" y="270" width="150" height="40"/>
<path class="diagram-guide" d="M262 82 L120 110 M298 82 L440 110 M262 242 L120 270 M298 242 L440 270"/>
<path class="diagram-map-line" d="M60 150 V266"/>
<path class="diagram-map-tip" d="M55 257 L60 266 L65 257"/>
</svg>
<span class="path-label" style="left:50%;top:9.1%">$\operatorname{LEM}\,(\ell+1)$</span>
<span class="path-label" style="left:50%;top:21.8%">$\times$</span>
<span class="path-label" style="left:17%;top:39.4%">$\operatorname{LEM}\,\ell$</span>
<span class="path-label" style="left:83%;top:39.4%">$\operatorname{LEM}_{\sharp}{}^{+}\,\ell$</span>
<span class="path-label" style="left:83%;top:51.5%">$\Leftrightarrow \operatorname{NullResizing}\,\ell$</span>
<span class="path-label" style="left:50%;top:57.6%">$\operatorname{WLEM}\,(\ell+1)$</span>
<span class="path-label" style="left:50%;top:70.3%">$\times$</span>
<span class="path-label" style="left:17%;top:87.9%">$\operatorname{WLEM}\,\ell$</span>
<span class="path-label" style="left:83%;top:87.9%">$\operatorname{WLEM}_{\sharp}{}^{+}\,\ell$</span>
<span class="path-label" style="left:83%;top:97%">$\Leftrightarrow \operatorname{StableResizing}\,\ell$</span>
</div>
</div>
<figcaption id="fig-excluded-middle-atoms-caption">
<!--en-->
Excluded middle one level up is excluded middle at the level below together with internal excluded middle one level up, and likewise for the weak form; the internal parts are the atoms null resizing and stable resizing
<!--zh-->
高一级的排中律就是低一级的排中律加上高一级的内部排中律，弱形式亦然；内部的部分就是原子零化命题降级与稳定命题降级
<!--ja-->
一つ上のレベルの排中律は、一つ下のレベルの排中律と一つ上のレベルの内部排中律を合わせたものであり、弱い形についても同様である。内部の部分は原子である零化命題リサイズと安定命題リサイズにあたる
<!--/-->
</figcaption>
</figure>

<!--en-->
## The atoms on the chain

The truth-value types of this book form a chain. The Booleans map into the small truth values by `bit♯`{.Agda}, these lift into Ω⁺♯ by [liftΩ♯](Base.Resizing.html#liftΩ♯){.Agda}, and Ω⁺♯ includes into `Ω♯⁺ ℓ`{.Agda} by `Ω⁺♯→Ω♯⁺`{.Agda}; the composite of the last two is [↑⁺](Base.DoubleNegationSheaf.html#↑⁺){.Agda}, up to proofs of nullness. Each pointwise principle inside the sheaf says that a map on the chain is an equivalence: weak excluded middle for `bit♯`{.Agda}, stable resizing for [liftΩ♯](Base.Resizing.html#liftΩ♯){.Agda}, and null resizing for [↑⁺](Base.DoubleNegationSheaf.html#↑⁺){.Agda}. Null resizing also says that the last map alone is an equivalence.

**Lemma** (`NullResizing→isEquivΩ⁺♯→Ω♯⁺`{.Agda}) Under null resizing, the inclusion `Ω⁺♯→Ω♯⁺`{.Agda} is an equivalence. Its inverse `inv`{.Agda} keeps the proposition and replaces its nullness by nullness at level `ℓ-suc ℓ`{.Agda}: a null proposition with a small copy is stable (`null→stableˢ`{.Agda}), and a stable proposition is null at every level (`stable→null`{.Agda}). Both round trips keep the proposition, so `Ω♯⁺≡`{.Agda} and `Ω♯≡`{.Agda} identify them.
<!--zh-->
## 链上的原子

本书的真值类型构成一条链。布尔值经 `bit♯`{.Agda} 映到小真值，小真值经 [liftΩ♯](Base.Resizing.html#liftΩ♯){.Agda} 抬升到 Ω⁺♯，Ω⁺♯ 再经 `Ω⁺♯→Ω♯⁺`{.Agda} 包含到 `Ω♯⁺ ℓ`{.Agda} 中；后两者的复合就是 [↑⁺](Base.DoubleNegationSheaf.html#↑⁺){.Agda}，至多相差零化性的证明。层内的每条逐点原理都说链上某个映射是等价：弱排中律对应 `bit♯`{.Agda}，稳定命题降级对应 [liftΩ♯](Base.Resizing.html#liftΩ♯){.Agda}，零化命题降级对应 [↑⁺](Base.DoubleNegationSheaf.html#↑⁺){.Agda}。零化命题降级还说最后一个映射单独就是等价。

**引理** (`NullResizing→isEquivΩ⁺♯→Ω♯⁺`{.Agda}) 在零化命题降级之下，包含映射 `Ω⁺♯→Ω♯⁺`{.Agda} 是等价。它的逆 `inv`{.Agda} 保留命题，并把它的零化性换成在等级 `ℓ-suc ℓ`{.Agda} 上的零化性：有小副本的零化命题是稳定的 (`null→stableˢ`{.Agda})，而稳定命题在每个等级上都是零化的 (`stable→null`{.Agda})。两条往返都保留命题本身，所以 `Ω♯⁺≡`{.Agda} 与 `Ω♯≡`{.Agda} 把它们等同起来。
<!--ja-->
## 鎖の上の原子

本書の真理値の型は一本の鎖をなす。ブール値は `bit♯`{.Agda} によって小さな真理値へ写り、それは [liftΩ♯](Base.Resizing.html#liftΩ♯){.Agda} によって Ω⁺♯ へ持ち上がり、Ω⁺♯ は `Ω⁺♯→Ω♯⁺`{.Agda} によって `Ω♯⁺ ℓ`{.Agda} に含まれる。後の二つの合成は、零化性の証明を除いて [↑⁺](Base.DoubleNegationSheaf.html#↑⁺){.Agda} である。層の内側の各点の原理はどれも、鎖の上のある写像が同値であることを述べる。弱排中律は `bit♯`{.Agda}、安定命題リサイズは [liftΩ♯](Base.Resizing.html#liftΩ♯){.Agda}、零化命題リサイズは [↑⁺](Base.DoubleNegationSheaf.html#↑⁺){.Agda} についてである。零化命題リサイズは、最後の写像だけでも同値であることを述べる。

**補題** (`NullResizing→isEquivΩ⁺♯→Ω♯⁺`{.Agda}) 零化命題リサイズのもとでは、包含写像 `Ω⁺♯→Ω♯⁺`{.Agda} は同値である。その逆 `inv`{.Agda} は命題を保ち、その零化性をレベル `ℓ-suc ℓ`{.Agda} での零化性に取り替える。小さな複製をもつ零化命題は安定であり (`null→stableˢ`{.Agda})、安定な命題はどのレベルでも零化命題である (`stable→null`{.Agda})。二つの往復はどちらも命題そのものを保つので、`Ω♯⁺≡`{.Agda} と `Ω♯≡`{.Agda} がそれらを同一視する。
<!--/-->

```agda
NullResizing→isEquivΩ⁺♯→Ω♯⁺ : ∀ {ℓ} → NullResizing ℓ → isEquiv (Ω⁺♯→Ω♯⁺ {ℓ})
NullResizing→isEquivΩ⁺♯→Ω♯⁺ {ℓ} nr = isoToEquiv (iso Ω⁺♯→Ω♯⁺ inv (λ _ → Ω♯⁺≡ (λ a → a) (λ a → a))
                                                            (λ _ → Ω♯≡ {ℓ-suc ℓ} (λ a → a) (λ a → a))) .snd
  where
```

<!--en-->
The inverse `inv`{.Agda} replaces the nullness at level `ℓ`{.Agda} by nullness at level `ℓ-suc ℓ`{.Agda}, through stability.
<!--zh-->
逆映射 `inv`{.Agda} 经由稳定性，把等级 `ℓ`{.Agda} 上的零化性换成等级 `ℓ-suc ℓ`{.Agda} 上的零化性。
<!--ja-->
逆写像 `inv`{.Agda} は、安定性を通して、レベル `ℓ`{.Agda} での零化性をレベル `ℓ-suc ℓ`{.Agda} での零化性に取り替える。
<!--/-->

```agda
  inv : Ω♯⁺ ℓ → Ω♯ (ℓ-suc ℓ)
  inv (A , nA) = A , stable→null (ℓ-suc ℓ) A (null→stableˢ A (nr A nA) nA)
```

<!--en-->
**Lemma** (`isEquivΩ⁺♯→Ω♯⁺→NullResizing`{.Agda}) Conversely, if the inclusion is an equivalence, null resizing holds. Every truth value `A`{.Agda} of `Ω♯⁺ ℓ`{.Agda} is then the image of a proposition null at its own level, which is stable, so `A`{.Agda} is stable. In particular the decision `Q ∨̃ ¬̃ Q`{.Agda}, which is irrefutable, holds, and `LEM♯⁺→NullResizing`{.Agda} finishes.
<!--zh-->
**引理** (`isEquivΩ⁺♯→Ω♯⁺→NullResizing`{.Agda}) 反过来，若包含映射是等价，则零化命题降级成立。这时 `Ω♯⁺ ℓ`{.Agda} 的每个真值 `A`{.Agda} 都是一个在自身等级上零化的命题的像，而后者是稳定的，所以 `A`{.Agda} 是稳定的。特别地，不可反驳的判定 `Q ∨̃ ¬̃ Q`{.Agda} 成立，`LEM♯⁺→NullResizing`{.Agda} 完成证明。
<!--ja-->
**補題** (`isEquivΩ⁺♯→Ω♯⁺→NullResizing`{.Agda}) 逆に、包含写像が同値であれば零化命題リサイズが成り立つ。このとき `Ω♯⁺ ℓ`{.Agda} の各真理値 `A`{.Agda} は、自分のレベルで零化命題である命題の像であり、それは安定なので、`A`{.Agda} も安定である。特に、反論不能な判定 `Q ∨̃ ¬̃ Q`{.Agda} が成り立ち、`LEM♯⁺→NullResizing`{.Agda} が証明を終える。
<!--/-->

```agda
isEquivΩ⁺♯→Ω♯⁺→NullResizing : ∀ {ℓ} → isEquiv (Ω⁺♯→Ω♯⁺ {ℓ}) → NullResizing ℓ
isEquivΩ⁺♯→Ω♯⁺→NullResizing {ℓ} h =
  LEM♯⁺→NullResizing λ Q → stable (Q ∨̃ ¬̃ Q) λ k → k ∣ inr (λ q → ⊥₀-rec (k ∣ inl q ∣♯)) ∣♯
  where
  open Connectives {ℓ} {ℓ-suc ℓ}
```

<!--en-->
Write `e`{.Agda} for the inclusion, made an equivalence by the hypothesis `h`{.Agda}.
<!--zh-->
把包含映射连同假设 `h`{.Agda} 记作等价 `e`{.Agda}。
<!--ja-->
包含写像を仮定 `h`{.Agda} によって同値としたものを `e`{.Agda} と書く。
<!--/-->

```agda
  e : Ω♯ (ℓ-suc ℓ) ≃ Ω♯⁺ ℓ
  e = Ω⁺♯→Ω♯⁺ , h
```

<!--en-->
Then the helper `stable`{.Agda} takes the preimage of `A`{.Agda} under the equivalence `e`{.Agda}. That preimage is null at its own level, so applied to itself it proves its proposition, once its double negation is obtained from that of `A`{.Agda} along the path `secEq e A`{.Agda}; the proof is then transported forward to `A`{.Agda}.
<!--zh-->
辅助函数 `stable`{.Agda} 取 `A`{.Agda} 在等价 `e`{.Agda} 下的原像。这个原像在自身等级上是零化的，所以只要沿路径 `secEq e A`{.Agda} 由 `A`{.Agda} 的双重否定得到它的双重否定，把它的零化性作用于它自身，便证明了它的命题；这个证明再正向搬运到 `A`{.Agda}。
<!--ja-->
補助関数 `stable`{.Agda} は、同値 `e`{.Agda} による `A`{.Agda} の逆像をとる。その逆像は自分のレベルで零化命題なので、パス `secEq e A`{.Agda} に沿って `A`{.Agda} の二重否定からその二重否定を得れば、零化性を自分自身に適用してその命題が証明される。その証明を `A`{.Agda} へ順方向に運ぶ。
<!--/-->

```agda
  stable : (A : Ω♯⁺ ℓ) → ⟨ ¬ ¬ A .fst ⟩ → ⟨ A ⟩♯
  stable A nna = subst ⟨_⟩♯ (secEq e A) (invEq e A .snd (invEq e A .fst) nnb λ b → b)
    where nnb : ⟨ ¬ ¬ invEq e A .fst ⟩
          nnb nb = nna λ a → nb (subst ⟨_⟩♯ (sym (secEq e A)) a)
```

<!--en-->
**Corollary** (`isEquivΩ⁺♯→Ω♯⁺↔NullResizing`{.Agda}) The inclusion `Ω⁺♯→Ω♯⁺`{.Agda} is an equivalence exactly under null resizing: sheafifying and lifting commute exactly when null resizing holds.
<!--zh-->
**推论** (`isEquivΩ⁺♯→Ω♯⁺↔NullResizing`{.Agda}) 包含映射 `Ω⁺♯→Ω♯⁺`{.Agda} 恰好在零化命题降级之下是等价：层化与升级恰好在零化命题降级成立时可交换。
<!--ja-->
**系** (`isEquivΩ⁺♯→Ω♯⁺↔NullResizing`{.Agda}) 包含写像 `Ω⁺♯→Ω♯⁺`{.Agda} は、ちょうど零化命題リサイズのもとで同値になる。層化と持ち上げは、零化命題リサイズが成り立つときにちょうど可換になる。
<!--/-->

```agda
isEquivΩ⁺♯→Ω♯⁺↔NullResizing : ∀ {ℓ} → (isEquiv (Ω⁺♯→Ω♯⁺ {ℓ}) → NullResizing ℓ)
                                    × (NullResizing ℓ → isEquiv (Ω⁺♯→Ω♯⁺ {ℓ}))
isEquivΩ⁺♯→Ω♯⁺↔NullResizing = isEquivΩ⁺♯→Ω♯⁺→NullResizing , NullResizing→isEquivΩ⁺♯→Ω♯⁺
```

<!--en-->
So null resizing is the collapse of the whole lift [↑⁺](Base.DoubleNegationSheaf.html#↑⁺){.Agda} and also the collapse of its last link alone: the collapse of the last link already implies that of the first. This is why null resizing does not split into stable resizing and a further atom. In the figure, the top row is the chain, with the name of each map; $\uparrow^{+}$ is the composite of $\operatorname{lift}\Omega_{\sharp}$ and the inclusion. Below each map stands the atom that makes it an equivalence.
<!--zh-->
所以零化命题降级既是整段抬升 [↑⁺](Base.DoubleNegationSheaf.html#↑⁺){.Agda} 的坍缩，也是它最后一环单独的坍缩：最后一环的坍缩已经推出第一环的坍缩。这就是零化命题降级不能拆成稳定命题降级与另一个原子的原因。图中的顶行是这条链，箭头上标着映射的名字；$\uparrow^{+}$ 是 $\operatorname{lift}\Omega_{\sharp}$ 与包含映射的复合。每个映射下方是使它成为等价的原子。
<!--ja-->
したがって零化命題リサイズは、持ち上げ [↑⁺](Base.DoubleNegationSheaf.html#↑⁺){.Agda} 全体の崩壊であると同時に、その最後の環だけの崩壊でもある。最後の環の崩壊は、すでに最初の環の崩壊を含意する。零化命題リサイズが安定命題リサイズと別の原子とに分かれないのは、このためである。図中の上の行がこの鎖であり、矢印には写像の名前を記す。$\uparrow^{+}$ は $\operatorname{lift}\Omega_{\sharp}$ と包含写像の合成である。各写像の下には、それを同値にする原子を記す。
<!--/-->

<figure class="book-diagram" id="fig-chain-atoms" aria-describedby="fig-chain-atoms-caption">
<div class="diagram-framed">
<div class="path-stage" style="aspect-ratio:560/150">
<svg viewBox="0 0 560 150" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="10" y="52" width="80" height="36"/>
<rect class="diagram-space-shape" x="160" y="52" width="80" height="36"/>
<rect class="diagram-space-shape" x="310" y="52" width="80" height="36"/>
<rect class="diagram-space-shape" x="460" y="52" width="80" height="36"/>
<path class="diagram-map-line" d="M90 70 H158 M240 70 H308 M390 70 H458"/>
<path class="diagram-map-tip" d="M150 65 L158 70 L150 75 M300 65 L308 70 L300 75 M450 65 L458 70 L450 75"/>
<path class="diagram-map-line" d="M200 52 Q350 0 500 52"/>
<path class="diagram-map-tip" d="M488 41 L500 52 L485 52"/>
<path class="diagram-guide" d="M125 96 V122 M275 96 V122 M425 96 V122"/>
</svg>
<span class="path-label" style="left:8.9%;top:46.7%">$\operatorname{Bool}$</span>
<span class="path-label" style="left:35.7%;top:46.7%">$\Omega_{\sharp}\,\ell$</span>
<span class="path-label" style="left:62.5%;top:46.7%">$\Omega_{\sharp}\,(\ell+1)$</span>
<span class="path-label" style="left:89.3%;top:46.7%">$\Omega_{\sharp}{}^{+}\,\ell$</span>
<span class="path-label" style="left:22.3%;top:57%">$\operatorname{bit}_{\sharp}$</span>
<span class="path-label" style="left:49.1%;top:57%">$\operatorname{lift}\Omega_{\sharp}$</span>
<span class="path-label" style="left:75.9%;top:57%">$\subseteq$</span>
<span class="path-label" style="left:62.5%;top:12%">$\uparrow^{+}$</span>
<span class="path-label" style="left:22.3%;top:92%">$\operatorname{WLEM}\,\ell$</span>
<span class="path-label" style="left:49.1%;top:92%">$\operatorname{StableResizing}\,\ell$</span>
<span class="path-label" style="left:75.9%;top:92%">$\operatorname{NullResizing}\,\ell$</span>
</div>
</div>
<figcaption id="fig-chain-atoms-caption">
<!--en-->
Each pointwise atom inside the sheaf makes a map on the chain an equivalence; null resizing makes both the inclusion and the whole lift equivalences
<!--zh-->
层内的每个逐点原子都使链上的某个映射成为等价；零化命题降级既使包含映射成为等价，也使整个抬升成为等价
<!--ja-->
層の内側の各点の原子は、鎖の上のある写像を同値にする。零化命題リサイズは、包含写像と持ち上げ全体の両方を同値にする
<!--/-->
</figcaption>
</figure>

<!--en-->
## Recap

Internal excluded middle one level up (`LEM♯⁺`{.Agda}) holds under null resizing (`excluded-middle`{.Agda} in the module `Classical`{.Agda}), with proof by cases on any proposition one level up (`byCases`{.Agda}); conversely it implies null resizing (`LEM♯⁺→NullResizing`{.Agda}, `LEM♯⁺↔NullResizing`{.Agda}). Its weak form (`WLEM♯⁺`{.Agda}) is stable resizing (`StableResizing↔WLEM♯⁺`{.Agda}). Excluded middle and weak excluded middle (`LEM`{.Agda}, `WLEM`{.Agda}) say that `hProp ℓ`{.Agda} and `Ω♯ ℓ`{.Agda} are the Booleans (`LEM↔isEquivBit`{.Agda}, `WLEM↔isEquivBit♯`{.Agda}, `LEM→WLEM`{.Agda}), and give atoms at their level (`WLEM→Ω♯Resizing`{.Agda}, `LEM→CoveredResizing`{.Agda}, `LEM→Ω♭Resizing`{.Agda}). One level up they split into the principle below and the internal principle (`LEM↔LEM×LEM♯⁺`{.Agda}, `WLEM↔WLEM×WLEM♯⁺`{.Agda}). On the chain of truth-value types, null resizing is the collapse of the inclusion of Ω⁺♯ into `Ω♯⁺ ℓ`{.Agda} (`isEquivΩ⁺♯→Ω♯⁺↔NullResizing`{.Agda}). Thus null resizing cannot be found inside the logic of null propositions: it is exactly what makes that logic classical one level up, and the external principles add to it only their own level.
<!--zh-->
## 小结

高一级的内部排中律 (`LEM♯⁺`{.Agda}) 在零化命题降级之下成立 (模块 `Classical`{.Agda} 中的 `excluded-middle`{.Agda})，并可对高一级的任意命题分情形证明 (`byCases`{.Agda})；反过来，它蕴涵零化命题降级 (`LEM♯⁺→NullResizing`{.Agda}、`LEM♯⁺↔NullResizing`{.Agda})。它的弱形式 (`WLEM♯⁺`{.Agda}) 就是稳定命题降级 (`StableResizing↔WLEM♯⁺`{.Agda})。排中律与弱排中律 (`LEM`{.Agda}、`WLEM`{.Agda}) 分别说 `hProp ℓ`{.Agda} 与 `Ω♯ ℓ`{.Agda} 就是布尔值 (`LEM↔isEquivBit`{.Agda}、`WLEM↔isEquivBit♯`{.Agda}、`LEM→WLEM`{.Agda})，并在它们的等级上给出原子 (`WLEM→Ω♯Resizing`{.Agda}、`LEM→CoveredResizing`{.Agda}、`LEM→Ω♭Resizing`{.Agda})。在高一级，它们拆成低一级的原理与内部原理 (`LEM↔LEM×LEM♯⁺`{.Agda}、`WLEM↔WLEM×WLEM♯⁺`{.Agda})。在真值类型的链上，零化命题降级就是 Ω⁺♯ 到 `Ω♯⁺ ℓ`{.Agda} 的包含映射的坍缩 (`isEquivΩ⁺♯→Ω♯⁺↔NullResizing`{.Agda})。因此，零化命题降级无法在零化命题的逻辑内部找到：它恰好就是使这一逻辑在高一级成为经典逻辑的东西，而外部原理在它之上添加的只是它们自身等级的内容。
<!--ja-->
## まとめ

一つ上のレベルの内部排中律 (`LEM♯⁺`{.Agda}) は零化命題リサイズのもとで成り立ち (モジュール `Classical`{.Agda} の `excluded-middle`{.Agda})、一つ上のレベルの任意の命題についての場合分けによる証明を与える (`byCases`{.Agda})。逆にそれは零化命題リサイズを含意する (`LEM♯⁺→NullResizing`{.Agda}、`LEM♯⁺↔NullResizing`{.Agda})。その弱い形 (`WLEM♯⁺`{.Agda}) は安定命題リサイズである (`StableResizing↔WLEM♯⁺`{.Agda})。排中律と弱排中律 (`LEM`{.Agda}、`WLEM`{.Agda}) は、それぞれ `hProp ℓ`{.Agda} と `Ω♯ ℓ`{.Agda} がブール値であることを述べ (`LEM↔isEquivBit`{.Agda}、`WLEM↔isEquivBit♯`{.Agda}、`LEM→WLEM`{.Agda})、そのレベルで原子を与える (`WLEM→Ω♯Resizing`{.Agda}、`LEM→CoveredResizing`{.Agda}、`LEM→Ω♭Resizing`{.Agda})。一つ上のレベルでは、それらは一つ下の原理と内部の原理に分かれる (`LEM↔LEM×LEM♯⁺`{.Agda}、`WLEM↔WLEM×WLEM♯⁺`{.Agda})。真理値の型の鎖の上では、零化命題リサイズは Ω⁺♯ から `Ω♯⁺ ℓ`{.Agda} への包含写像の崩壊である (`isEquivΩ⁺♯→Ω♯⁺↔NullResizing`{.Agda})。したがって、零化命題リサイズは零化命題の論理の内部では見いだせない。それはちょうど、その論理を一つ上のレベルで古典的にするものであり、外部の原理がそれに加えるのは自分のレベルの内容だけである。
<!--/-->
