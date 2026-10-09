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
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; stable→null; isSheafHProp♯
        ; null∥∥♯; null∧; null⇒; null⊤; null⊥; nullΠ
        ; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; squash♯; irrefutable♯; rec♯; map♯; ∥∥♯→¬¬
        ; Ω♯⁺; ⟨_⟩♯; Ω♯; Ω♯≡; Ω♯⁺≡; module Connectives; decProp; irrefutableDec; extract )
open import Base.Resizing
  using ( hasSize; NullResizing; Ω♯⁺Resizing; Ω⁺♯Resizing; Ω⁺♯→Ω♯⁺
        ; Ω♯⁺Resizing→NullResizing; Ω♯⁺Resizing→Ω⁺♯Resizing )
```

<!--en-->
Excluded middle would decide every proposition from outside, and the choice principles of classical set theory already imply it (Diaconescu's theorem), so this book assumes neither. Classical reasoning is recovered inside instead: within the logic of null propositions, a proposition either holds or is refuted, although nothing outside that logic learns which. This chapter establishes that internal classical logic and identifies exactly what it costs. We show that null resizing makes every null proposition stable, so that excluded middle holds internally; that at a single level the same holds with no assumption (`LEM♯`{.Agda}); and that one level up, [internal excluded middle]{.term-ref #internal-excluded-middle} (`LEM♯⁺`{.Agda}) and stability (`NullStable⁺`{.Agda}) are each equivalent to null resizing, as are the classicality of the truth values and the agreement of the two orders of sheafifying and lifting. The preceding chapters leave two questions:

- What must be added to the logic of null propositions to make it classical?
- Can that addition be found inside the logic itself?
<!--zh-->
排中律会从外部判定每个命题，而经典集合论中的选择原理已经蕴涵它 (Diaconescu 定理)，所以本书两者都不假设。经典推理改为在内部恢复：在零化命题的逻辑中，一个命题要么成立、要么被反驳，只是这个逻辑之外的任何东西都不知道是哪一种。本章建立这种内部经典逻辑，并确切地指出它的代价。我们证明零化命题降级使每个零化命题都是稳定命题，从而排中律在内部成立；在同一个等级上，同样的结论无需任何假设 (`LEM♯`{.Agda})；而高一个等级时，[内部排中律]{.term-ref #internal-excluded-middle} (`LEM♯⁺`{.Agda}) 与稳定性 (`NullStable⁺`{.Agda}) 都等价于零化命题降级，真值的经典性以及层化与升级两种顺序的一致也是如此。前面几章留下两个问题：

- 要使零化命题的逻辑成为经典逻辑，必须添加什么？
- 所添加的东西能否在这个逻辑内部找到？
<!--ja-->
排中律は外部からすべての命題を判定するものであり、古典集合論の選択原理はすでにそれを含意する (Diaconescu の定理)。そのため本書はどちらも仮定しない。古典的推論は代わりに内部で回復される。零化命題の論理の中では、命題は成り立つか反駁されるかのどちらかであるが、その論理の外にあるものはどちらであるかを知らない。本章はこの内部の古典論理を確立し、その代価を正確に特定する。零化命題リサイズのもとですべての零化命題が安定であり、内部で排中律が成り立つこと、同じレベルでは同じことが仮定なしに成り立つこと (`LEM♯`{.Agda})、一つ上のレベルでは[内部排中律]{.term-ref #internal-excluded-middle} (`LEM♯⁺`{.Agda}) と安定性 (`NullStable⁺`{.Agda}) がどちらも零化命題リサイズと同値であり、真理値が古典的であることも、層化と持ち上げの二つの順序が一致することもそれと同値であることを示す。これまでの章から二つの問いが残っている。

- 零化命題の論理を古典的にするには、何を加えなければならないか。
- 加えるべきものは、その論理の内部で見いだせるか。
<!--/-->

<!--en-->
## Null resizing and stability

Every stable proposition is null (`stable→null`{.Agda}). The converse needs one more ingredient. Nullness only tests irrefutable hypotheses at the level `ℓ`{.Agda}, while for a truth value `A`{.Agda} at level `ℓ-suc ℓ`{.Agda} the hypothesis `¬ ¬ A`{.Agda} concerns `A`{.Agda} itself. To use `¬ ¬ A`{.Agda} as an irrefutable hypothesis, `A`{.Agda} needs an equivalent copy at level `ℓ`{.Agda}, and null resizing (`NullResizing`{.Agda}) supplies it. Only null propositions will ever need one.
<!--zh-->
## 零化命题降级与稳定性

每个稳定命题都是零化命题 (`stable→null`{.Agda})。反方向还需要一样东西。零化性只检验等级 `ℓ`{.Agda} 上的不可反驳的假设，而对等级 `ℓ-suc ℓ`{.Agda} 上的真值 `A`{.Agda}，假设 `¬ ¬ A`{.Agda} 涉及的是 `A`{.Agda} 本身。要把 `¬ ¬ A`{.Agda} 当作不可反驳的假设使用，`A`{.Agda} 需要在等级 `ℓ`{.Agda} 上有一个等价副本，零化命题降级 (`NullResizing`{.Agda}) 提供的正是它。需要这种副本的只会是零化命题。
<!--ja-->
## 零化命題リサイズと安定性

安定な命題はすべて零化命題である (`stable→null`{.Agda})。逆向きにはもう一つの材料が要る。零化性はレベル `ℓ`{.Agda} の反論不能な仮定だけを検査するが、レベル `ℓ-suc ℓ`{.Agda} の真理値 `A`{.Agda} にとって、仮定 `¬ ¬ A`{.Agda} は `A`{.Agda} 自身にかかわる。`¬ ¬ A`{.Agda} を反論不能な仮定として使うには、`A`{.Agda} がレベル `ℓ`{.Agda} に同値な複製をもつ必要があり、零化命題リサイズ (`NullResizing`{.Agda}) がそれを与える。そのような複製を必要とするのは零化命題だけである。
<!--/-->

<!--en-->
**Definition** (`NullStable⁺`{.Agda}) Stability one level up says that every proposition at level `ℓ-suc ℓ`{.Agda} that is null for the irrefutable propositions at level `ℓ`{.Agda} is stable.
<!--zh-->
**定义** (`NullStable⁺`{.Agda}) 高一级的稳定性是说：等级 `ℓ-suc ℓ`{.Agda} 上相对于等级 `ℓ`{.Agda} 的不可反驳命题为零化的每个命题都是稳定的。
<!--ja-->
**定義** (`NullStable⁺`{.Agda}) 一つ上のレベルの安定性とは、レベル `ℓ-suc ℓ`{.Agda} の命題で、レベル `ℓ`{.Agda} の反論不能な命題に関して零化命題であるものが、すべて安定であることである。
<!--/-->

```agda
NullStable⁺ : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
NullStable⁺ ℓ = (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → ⟨ ¬ ¬ A ⟩ → ⟨ A ⟩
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
**Lemma** (`null→stable`{.Agda}) Under null resizing, stability one level up holds: every null proposition at level `ℓ-suc ℓ`{.Agda} is stable.
<!--zh-->
**引理** (`null→stable`{.Agda}) 在零化命题降级之下，高一级的稳定性成立：等级 `ℓ-suc ℓ`{.Agda} 上的每个零化命题都是稳定命题。
<!--ja-->
**補題** (`null→stable`{.Agda}) 零化命題リサイズのもとでは、一つ上のレベルの安定性が成り立つ。すなわち、レベル `ℓ-suc ℓ`{.Agda} のすべての零化命題は安定である。
<!--/-->

```agda
  null→stable : NullStable⁺ ℓ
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
## Classical reasoning at a single level

Null resizing is needed only because the truth values sit one level above the irrefutable hypotheses that test them. At a single level, an irrefutable proposition and the proposition it tests live together, and nothing has to be resized.

**Definition** (`NullStable`{.Agda}) Stability at level `ℓ`{.Agda} says that every proposition at level `ℓ`{.Agda} that is null for the irrefutable propositions at its own level is stable.
<!--zh-->
## 同一等级上的经典推理

之所以需要零化命题降级，只是因为真值比检验它们的不可反驳假设高一个等级。在同一个等级上，不可反驳命题与它所检验的命题位于一处，没有什么需要降级。

**定义** (`NullStable`{.Agda}) 等级 `ℓ`{.Agda} 上的稳定性是说：等级 `ℓ`{.Agda} 上相对于自身等级的不可反驳命题为零化的每个命题都是稳定的。
<!--ja-->
## 同じレベルでの古典的推論

零化命題リサイズが必要になるのは、真理値がそれを検査する反論不能な仮定より一つ上のレベルにあるからにすぎない。同じレベルでは、反論不能な命題とそれが検査する命題は同じ場所にあり、リサイズすべきものは何もない。

**定義** (`NullStable`{.Agda}) レベル `ℓ`{.Agda} の安定性とは、レベル `ℓ`{.Agda} の命題で、自分のレベルの反論不能な命題に関して零化命題であるものが、すべて安定であることである。
<!--/-->

```agda
NullStable : (ℓ : Level) → Type (ℓ-suc ℓ)
NullStable ℓ = (A : hProp ℓ) → isNull ℓ A → ⟨ ¬ ¬ A ⟩ → ⟨ A ⟩
```

<!--en-->
**Lemma** (`null→stable₀`{.Agda}) Stability holds at every level with no assumption: under `¬ ¬ A`{.Agda}, the proposition `A`{.Agda} is itself an irrefutable hypothesis from which `A`{.Agda} follows.
<!--zh-->
**引理** (`null→stable₀`{.Agda}) 稳定性在每个等级上都无需任何假设地成立：在 `¬ ¬ A`{.Agda} 之下，命题 `A`{.Agda} 本身就是一个不可反驳的假设，`A`{.Agda} 由它得出。
<!--ja-->
**補題** (`null→stable₀`{.Agda}) 安定性はどのレベルでも仮定なしに成り立つ。`¬ ¬ A`{.Agda} のもとでは、命題 `A`{.Agda} そのものが反論不能な仮定であり、そこから `A`{.Agda} が従う。
<!--/-->

```agda
null→stable₀ : ∀ {ℓ} → NullStable ℓ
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

open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv )

∥∥♯≃¬¬ : ∀ {ℓ} (X : Type ℓ) → ∥ X ∥♯[ ℓ ] ≃ isIrrefutable ∥ X ∥ₚ
∥∥♯≃¬¬ X = propBiimpl→Equiv squash♯ (isPropΠ λ _ → isProp⊥) ∥∥♯→¬¬ ¬¬→∥∥♯₀
```

<!--en-->
At a single level, excluded middle inside the logic of null propositions needs no assumption at all.

**Definition** (`LEM♯`{.Agda}) [Internal excluded middle]{.term-ref #internal-excluded-middle} at level `ℓ`{.Agda} decides every proposition at level `ℓ`{.Agda} in the sheaf existential at the same level.
<!--zh-->
在同一个等级上，零化命题逻辑内部的排中律完全不需要假设。

**定义** (`LEM♯`{.Agda}) 等级 `ℓ`{.Agda} 上的[内部排中律]{.term-ref #internal-excluded-middle}在同一等级的层化存在量化中判定等级 `ℓ`{.Agda} 上的每个命题。
<!--ja-->
同じレベルでは、零化命題の論理の内部での排中律はまったく仮定を必要としない。

**定義** (`LEM♯`{.Agda}) レベル `ℓ`{.Agda} の[内部排中律]{.term-ref #internal-excluded-middle}は、レベル `ℓ`{.Agda} のすべての命題を、同じレベルの層化存在量化の中で判定する。
<!--/-->

```agda
LEM♯ : (ℓ : Level) → Type (ℓ-suc ℓ)
LEM♯ ℓ = (P : hProp ℓ) → ∥ ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩ ∥♯[ ℓ ]
```

<!--en-->
**Construction** (`excluded-middle₀`{.Agda} `byCases₀`{.Agda}) [Internal excluded middle]{.term-ref #internal-excluded-middle} holds at every level with no assumption, and a null goal can be proved by cases on any proposition at its level.

- `excluded-middle₀`{.Agda} proves `LEM♯ ℓ`{.Agda} by gluing along the irrefutable decision `decProp`{.Agda}.
- `byCases₀`{.Agda} applies the nullness of the goal to the same irrefutable decision.
<!--zh-->
**构造** (`excluded-middle₀`{.Agda} `byCases₀`{.Agda}) [内部排中律]{.term-ref #internal-excluded-middle}在每个等级上都无需任何假设地成立，零化的目标可以对其等级上的任意命题分情形来证明。

- `excluded-middle₀`{.Agda} 沿不可反驳的判定 `decProp`{.Agda} 粘合，从而证明 `LEM♯ ℓ`{.Agda}。
- `byCases₀`{.Agda} 把目标的零化性作用于同一个不可反驳的判定。
<!--ja-->
**構成** (`excluded-middle₀`{.Agda} `byCases₀`{.Agda}) [内部排中律]{.term-ref #internal-excluded-middle}はどのレベルでも仮定なしに成り立ち、零化命題であるゴールは、そのレベルの任意の命題についての場合分けで証明できる。

- `excluded-middle₀`{.Agda} は反論不能な判定 `decProp`{.Agda} に沿って貼り合わせ、`LEM♯ ℓ`{.Agda} を証明する。
- `byCases₀`{.Agda} はゴールの零化性を同じ反論不能な判定に適用する。
<!--/-->

```agda
excluded-middle₀ : ∀ {ℓ} → LEM♯ ℓ
excluded-middle₀ Q = irrefutable♯ (decProp Q) (irrefutableDec Q) ∣_∣♯

byCases₀ : ∀ {ℓ ℓ'} (Q : hProp ℓ) (Z : hProp ℓ') → isNull ℓ Z
         → (⟨ Q ⟩ → ⟨ Z ⟩) → (⟨ ¬ Q ⟩ → ⟨ Z ⟩) → ⟨ Z ⟩
byCases₀ Q Z nZ f g = nZ (decProp Q) (irrefutableDec Q) (⊎-rec f g)
```

<!--en-->
The level of a proposition is a matter of its type, not of its content. A proposition at a higher level that already has a small copy, `hasSize ℓ`{.Agda}, can be decided through that copy, so the same two principles hold for it with no assumption. Bounded statements of set theory, which quantify only over the members of a given set, are of this kind: they have small copies, although their types live one level up.

**Construction** (`byCasesˢ`{.Agda} `null→stableˢ`{.Agda}) For a proposition `Q`{.Agda} at any level with a small copy at level `ℓ`{.Agda}:

- `byCasesˢ`{.Agda} proves a null goal by cases on `Q`{.Agda}, applying `byCases₀`{.Agda} to the copy and transporting each branch along the equivalence;
- `null→stableˢ`{.Agda} removes a double negation from `Q`{.Agda} when `Q`{.Agda} is null: the copy is irrefutable under `¬ ¬ Q`{.Agda}, and the nullness of `Q`{.Agda} glues along it.
<!--zh-->
命题的等级取决于它的类型，而不是它的内容。一个更高等级的命题若已经有小副本 (`hasSize ℓ`{.Agda})，就可以借这个副本来判定，于是同样的两条原理对它也无需任何假设。集合论中的有界陈述就属于这一类：它们只量化某个给定集合的成员，因此有小副本，尽管它们的类型位于高一个等级。

**构造** (`byCasesˢ`{.Agda} `null→stableˢ`{.Agda}) 对任意等级上、在等级 `ℓ`{.Agda} 有小副本的命题 `Q`{.Agda}：

- `byCasesˢ`{.Agda} 对 `Q`{.Agda} 分情形证明零化的目标：把 `byCases₀`{.Agda} 用于副本，再沿等价搬运每个分支；
- `null→stableˢ`{.Agda} 在 `Q`{.Agda} 是零化命题时去掉 `Q`{.Agda} 上的双重否定：在 `¬ ¬ Q`{.Agda} 之下副本是不可反驳的，`Q`{.Agda} 的零化性沿它粘合。
<!--ja-->
命題のレベルは、その内容ではなく型によって決まる。より高いレベルの命題でも、すでに小さな複製 (`hasSize ℓ`{.Agda}) をもつならば、その複製を通して判定できる。したがって同じ二つの原理が、仮定なしにそれについても成り立つ。集合論の有界な主張はこの種のものである。そのような主張は与えられた集合の要素だけを量化するので、型は一つ上のレベルにあっても小さな複製をもつ。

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

Theorem 0 found excluded middle inside the logic of null propositions, but only after assuming null resizing. Excluded middle was not assumed; perhaps resizing need not be assumed either, and an internal form of it holds outright. This section shows that it does not. At a single level the logic is free, as shown above. One level up, internal excluded middle, the stability of null propositions, internal resizing and null resizing are one and the same statement.
<!--zh-->
## 降级无法在内部找到

定理 0 在零化命题的逻辑内部找到了排中律，但这是在假设零化命题降级之后。排中律并非被假设的；也许降级同样不必假设，它的某个内部形式会直接成立。本节说明并非如此。如前所述，在同一个等级上，逻辑是免费的。高一个等级时，内部排中律、零化命题的稳定性、内部降级与零化命题降级是同一个陈述。
<!--ja-->
## リサイズは内部では見いだせない

定理 0 は零化命題の論理の内部に排中律を見いだしたが、それは零化命題リサイズを仮定した後のことであった。排中律は仮定されたのではない。それならリサイズも仮定しなくてよく、その内部の形がそのまま成り立つのかもしれない。本節はそうではないことを示す。すでに見たように、同じレベルでは論理は無償である。一つ上のレベルでは、内部排中律、零化命題の安定性、内部リサイズ、零化命題リサイズはまったく同じ主張になる。
<!--/-->

<!--en-->
Set theory cannot stay at a single level. Its sets live at level `ℓ-suc ℓ`{.Agda}, so quantifying over all sets produces a proposition at level `ℓ-suc ℓ`{.Agda}, not an element of `Ω♯ ℓ`{.Agda}. The irrefutable hypotheses cannot follow the truth values up. The gluing constructor of a sheafification at level `ℓ-suc ℓ`{.Agda}, such as the sheafified Booleans of the preceding chapter, quantifies over `hProp ℓ`{.Agda}; a constructor quantifying over `hProp (ℓ-suc ℓ)`{.Agda} would itself live at level `ℓ-suc (ℓ-suc ℓ)`{.Agda} and could not build an element of a type at level `ℓ-suc ℓ`{.Agda}. Raising everything by one level reproduces the same gap one level higher. The truth values therefore sit one level above the irrefutable hypotheses, and the following statements measure what crossing that gap requires.

**Construction** (`NullResizing♯ₚ`{.Agda} `LEM♯⁺`{.Agda} `NullResizing♯`{.Agda}) Besides stability `NullStable⁺`{.Agda}, three statements at level `ℓ`{.Agda}:

- `NullResizing♯ₚ`{.Agda} is internal resizing, the internal version of null resizing: the null proposition that every truth value of `Ω♯⁺ ℓ`{.Agda} is, in the sheaf existential, logically equivalent to some small truth value;
- `LEM♯⁺`{.Agda} is internal excluded middle for the propositions at level `ℓ-suc ℓ`{.Agda};
- `NullResizing♯`{.Agda} is the underlying type of `NullResizing♯ₚ`{.Agda}.
<!--zh-->
集合论无法停留在单一等级上。它的集合位于等级 `ℓ-suc ℓ`{.Agda}，所以对所有集合的量化产生等级 `ℓ-suc ℓ`{.Agda} 上的命题，而不是 `Ω♯ ℓ`{.Agda} 的元素。不可反驳的假设无法随真值一起升级。等级 `ℓ-suc ℓ`{.Agda} 上的层化，例如上一章的层化布尔类型，其粘合构造子量化 `hProp ℓ`{.Agda}；一个量化 `hProp (ℓ-suc ℓ)`{.Agda} 的构造子本身会位于等级 `ℓ-suc (ℓ-suc ℓ)`{.Agda}，无法构造等级 `ℓ-suc ℓ`{.Agda} 上类型的元素。把一切都升高一级，只会在高一级处重现同样的缺口。因此真值比不可反驳的假设高一个等级，而下面的陈述度量跨越这个缺口需要什么。

**构造** (`NullResizing♯ₚ`{.Agda} `LEM♯⁺`{.Agda} `NullResizing♯`{.Agda}) 除稳定性 `NullStable⁺`{.Agda} 之外，等级 `ℓ`{.Agda} 上还有三个陈述：

- `NullResizing♯ₚ`{.Agda} 是内部降级，即零化命题降级的内部版本：零化命题「`Ω♯⁺ ℓ`{.Agda} 的每个真值在层化存在量化中逻辑等价于某个小真值」；
- `LEM♯⁺`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上命题的内部排中律；
- `NullResizing♯`{.Agda} 是 `NullResizing♯ₚ`{.Agda} 的底层类型。
<!--ja-->
集合論は一つのレベルにとどまれない。その集合はレベル `ℓ-suc ℓ`{.Agda} にあるので、すべての集合にわたる量化はレベル `ℓ-suc ℓ`{.Agda} の命題を生み、`Ω♯ ℓ`{.Agda} の元にはならない。反論不能な仮定は真理値と一緒に上がることができない。前章の層化したブール型のようなレベル `ℓ-suc ℓ`{.Agda} の層化の貼り合わせ構成子は `hProp ℓ`{.Agda} を量化する。`hProp (ℓ-suc ℓ)`{.Agda} を量化する構成子はそれ自体がレベル `ℓ-suc (ℓ-suc ℓ)`{.Agda} にあり、レベル `ℓ-suc ℓ`{.Agda} の型の元を作れない。すべてを一つ上げても、同じ隔たりが一つ上で再現されるだけである。したがって真理値は反論不能な仮定より一つ上のレベルにあり、次の主張は、その隔たりを越えるのに何が要るかを測る。

**構成** (`NullResizing♯ₚ`{.Agda} `LEM♯⁺`{.Agda} `NullResizing♯`{.Agda}) 安定性 `NullStable⁺`{.Agda} のほかに、レベル `ℓ`{.Agda} の三つの主張がある。

- `NullResizing♯ₚ`{.Agda} は内部リサイズ、すなわち零化命題リサイズの内部版であり、`Ω♯⁺ ℓ`{.Agda} のすべての真理値が、層化存在量化の中で、ある小さな真理値と論理的に同値であるという零化命題である。
- `LEM♯⁺`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の命題についての内部排中律である。
- `NullResizing♯`{.Agda} は `NullResizing♯ₚ`{.Agda} の基礎となる型である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (ℓ : Level) where
```
</summary>
<div class="submodule-fold-content">

```agda
  NullResizing♯ₚ : hProp (ℓ-suc (ℓ-suc ℓ))
  NullResizing♯ₚ = ∀[ P ∶ Ω♯⁺ ℓ ] ∥ Σ[ Q ∶ Ω♯ ℓ ] ⟨ (P .fst ⇒ Q .fst) ∧ (Q .fst ⇒ P .fst) ⟩ ∥♯ₚ[ ℓ ]
```

<!--en-->
The other two statements are types at level `ℓ-suc (ℓ-suc ℓ)`{.Agda}, as `NullStable⁺ ℓ`{.Agda} is: internal excluded middle for the propositions at level `ℓ-suc ℓ`{.Agda}, and the underlying type of `NullResizing♯ₚ`{.Agda}.
<!--zh-->
其余两个陈述与 `NullStable⁺ ℓ`{.Agda} 一样，是等级 `ℓ-suc (ℓ-suc ℓ)`{.Agda} 上的类型：等级 `ℓ-suc ℓ`{.Agda} 上命题的内部排中律，以及 `NullResizing♯ₚ`{.Agda} 的底层类型。
<!--ja-->
残る二つの主張は、`NullStable⁺ ℓ`{.Agda} と同じく、レベル `ℓ-suc (ℓ-suc ℓ)`{.Agda} の型である。レベル `ℓ-suc ℓ`{.Agda} の命題についての内部排中律と、`NullResizing♯ₚ`{.Agda} の基礎となる型である。
<!--/-->

```agda
  LEM♯⁺ NullResizing♯ : Type (ℓ-suc (ℓ-suc ℓ))
  LEM♯⁺ = (P : hProp (ℓ-suc ℓ)) → ∥ ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩ ∥♯[ ℓ ]
  NullResizing♯ = ⟨ NullResizing♯ₚ ⟩
```

</div>
</details>

<!--en-->
**Lemma** (`nullNullResizing♯`{.Agda}) Internal resizing is a null proposition, as a universal quantification of sheaf existentials. Its internal statement is therefore its own sheaf existential.
<!--zh-->
**引理** (`nullNullResizing♯`{.Agda}) 内部降级作为层化存在量化的全称量化，是零化命题。因此它的内部陈述就是它自己的层化存在量化。
<!--ja-->
**補題** (`nullNullResizing♯`{.Agda}) 内部リサイズは、層化存在量化の全称量化として零化命題である。したがってその内部の主張は、それ自身の層化存在量化である。
<!--/-->

```agda
nullNullResizing♯ : ∀ {ℓ} → isNull ℓ (NullResizing♯ₚ ℓ)
nullNullResizing♯ {ℓ} = nullΠ ℓ (λ P → ∥ Σ[ Q ∶ Ω♯ ℓ ] ⟨ (P .fst ⇒ Q .fst) ∧ (Q .fst ⇒ P .fst) ⟩ ∥♯ₚ[ ℓ ])
  λ P → null∥∥♯ _
```

<!--en-->
**Construction** (`LEM♯⁺→NullResizing♯`{.Agda} `NullResizing♯→NullResizing`{.Agda} `NullResizing→NullStable⁺`{.Agda} `NullStable⁺→LEM♯⁺`{.Agda}) At every level `ℓ`{.Agda}, internal excluded middle, internal resizing, null resizing and stability one level up imply one another around the main cycle.

- `LEM♯⁺→NullResizing♯`{.Agda} decides `P`{.Agda} internally and takes truth or falsity as its small equivalent.
- `NullResizing♯→NullResizing`{.Agda} is the bridge from inside to outside. It uses that the small equivalent of a null `A`{.Agda} is unique, lies in the sheaf `Ω♯ ℓ`{.Agda}, and satisfies a null condition, so `extract`{.Agda} obtains it from the sheaf existential.
- `NullResizing→NullStable⁺`{.Agda} is `null→stable`{.Agda}.
- `NullStable⁺→LEM♯⁺`{.Agda} observes that the internal decision of `P`{.Agda} is null and irrefutable, by the argument of `irrefutableDec`{.Agda}, hence true.
<!--zh-->
**构造** (`LEM♯⁺→NullResizing♯`{.Agda} `NullResizing♯→NullResizing`{.Agda} `NullResizing→NullStable⁺`{.Agda} `NullStable⁺→LEM♯⁺`{.Agda}) 在每个等级 `ℓ`{.Agda} 上，内部排中律、内部降级、零化命题降级与高一级的稳定性沿主循环互相蕴涵。

- `LEM♯⁺→NullResizing♯`{.Agda} 在内部判定 `P`{.Agda}，取真或假作为它的小等价物。
- `NullResizing♯→NullResizing`{.Agda} 是从内部到外部的桥。它利用零化命题 `A`{.Agda} 的小等价物是唯一的，位于[层]{.term-ref #sheaf} `Ω♯ ℓ`{.Agda} 中，并满足一个零化条件，所以 `extract`{.Agda} 从层化存在量化中取出它。
- `NullResizing→NullStable⁺`{.Agda} 就是 `null→stable`{.Agda}。
- `NullStable⁺→LEM♯⁺`{.Agda} 指出 `P`{.Agda} 的内部判定是零化命题，并按 `irrefutableDec`{.Agda} 的论证是不可反驳的，因而为真。
<!--ja-->
**構成** (`LEM♯⁺→NullResizing♯`{.Agda} `NullResizing♯→NullResizing`{.Agda} `NullResizing→NullStable⁺`{.Agda} `NullStable⁺→LEM♯⁺`{.Agda}) 各レベル `ℓ`{.Agda} で、内部排中律、内部リサイズ、零化命題リサイズ、一つ上のレベルの安定性は、主循環をなして互いに含意しあう。

- `LEM♯⁺→NullResizing♯`{.Agda} は、`P`{.Agda} を内部で判定し、真または偽をその小さな同値物とする。
- `NullResizing♯→NullResizing`{.Agda} は内部から外部への橋である。零化命題 `A`{.Agda} の小さな同値物は一意であり、層 `Ω♯ ℓ`{.Agda} にあり、零化的な条件を満たすので、`extract`{.Agda} が層化存在量化からそれを取り出す。
- `NullResizing→NullStable⁺`{.Agda} は `null→stable`{.Agda} そのものである。
- `NullStable⁺→LEM♯⁺`{.Agda} では、`P`{.Agda} の内部の判定は零化命題であり、`irrefutableDec`{.Agda} の論証によって反論不能であるから、真である。
<!--/-->

```agda
LEM♯⁺→NullResizing♯ : ∀ {ℓ} → LEM♯⁺ ℓ → NullResizing♯ ℓ
LEM♯⁺→NullResizing♯ {ℓ} iem P = map♯ which (iem (P .fst))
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
NullResizing♯→NullResizing : ∀ {ℓ} → NullResizing♯ ℓ → NullResizing ℓ
NullResizing♯→NullResizing {ℓ} ir A nA =
  w .fst .fst , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ w .fst .fst ⟩isProp (w .snd .fst) (w .snd .snd)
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
  w = extract (isSheafHProp♯ {ℓ} {ℓ}) Same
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
NullResizing→NullStable⁺ : ∀ {ℓ} → NullResizing ℓ → NullStable⁺ ℓ
NullResizing→NullStable⁺ nr = Classical.null→stable nr
```

<!--en-->
Stability gives internal excluded middle: the internal decision of `P`{.Agda} is null, and it is irrefutable, so stability returns it.
<!--zh-->
稳定性给出内部排中律：`P`{.Agda} 的内部判定是零化命题，并且是不可反驳的，所以稳定性把它交回来。
<!--ja-->
安定性は内部排中律を与える。`P`{.Agda} の内部の判定は零化命題であり、反論不能でもあるので、安定性がそれを返す。
<!--/-->

```agda
NullStable⁺→LEM♯⁺ : ∀ {ℓ} → NullStable⁺ ℓ → LEM♯⁺ ℓ
NullStable⁺→LEM♯⁺ {ℓ} ns P = ns ∥ ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩ ∥♯ₚ[ ℓ ] (null∥∥♯ _) λ k → k ∣ inr (λ p → k ∣ inl p ∣♯) ∣♯
```

<!--en-->
**Theorem (resizing cannot be found inside)** (`LEM♯⁺↔NullResizing`{.Agda}) Internal excluded middle for the propositions at level `ℓ-suc ℓ`{.Agda} is equivalent to null resizing. Each direction runs around the cycle.
<!--zh-->
**定理 (降级无法在内部找到)** (`LEM♯⁺↔NullResizing`{.Agda}) 等级 `ℓ-suc ℓ`{.Agda} 上命题的内部排中律等价于零化命题降级。每个方向都沿循环走一圈。
<!--ja-->
**定理 (リサイズは内部では見いだせない)** (`LEM♯⁺↔NullResizing`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} の命題についての内部排中律は、零化命題リサイズと同値である。どちらの向きも循環に沿って進む。
<!--/-->

```agda
LEM♯⁺↔NullResizing : ∀ {ℓ} → (LEM♯⁺ ℓ → NullResizing ℓ) × (NullResizing ℓ → LEM♯⁺ ℓ)
LEM♯⁺↔NullResizing = (λ iem → NullResizing♯→NullResizing (LEM♯⁺→NullResizing♯ iem)) , λ nr → NullStable⁺→LEM♯⁺ (NullResizing→NullStable⁺ nr)
```

<!--en-->
**Construction** (`NullStable⁺→NullResizing`{.Agda} `NullResizing↔NullStable⁺`{.Agda}) Null resizing is equivalent to stability one level up.

- `NullStable⁺→NullResizing`{.Agda} goes around the cycle from stability through internal excluded middle and internal resizing.
- `NullResizing↔NullStable⁺`{.Agda} pairs it with `NullResizing→NullStable⁺`{.Agda}.
<!--zh-->
**构造** (`NullStable⁺→NullResizing`{.Agda} `NullResizing↔NullStable⁺`{.Agda}) 零化命题降级等价于高一级的稳定性。

- `NullStable⁺→NullResizing`{.Agda} 从稳定性出发，经由内部排中律与内部降级，沿循环走一圈。
- `NullResizing↔NullStable⁺`{.Agda} 把它与 `NullResizing→NullStable⁺`{.Agda} 配成一对。
<!--ja-->
**構成** (`NullStable⁺→NullResizing`{.Agda} `NullResizing↔NullStable⁺`{.Agda}) 零化命題リサイズは、一つ上のレベルの安定性と同値である。

- `NullStable⁺→NullResizing`{.Agda} は、安定性から内部排中律と内部リサイズを経て、循環に沿って一周する。
- `NullResizing↔NullStable⁺`{.Agda} は、それを `NullResizing→NullStable⁺`{.Agda} と対にする。
<!--/-->

```agda
NullStable⁺→NullResizing : ∀ {ℓ} → NullStable⁺ ℓ → NullResizing ℓ
NullStable⁺→NullResizing ns = NullResizing♯→NullResizing (LEM♯⁺→NullResizing♯ (NullStable⁺→LEM♯⁺ ns))

NullResizing↔NullStable⁺ : ∀ {ℓ} → (NullResizing ℓ → NullStable⁺ ℓ) × (NullStable⁺ ℓ → NullResizing ℓ)
NullResizing↔NullStable⁺ = NullResizing→NullStable⁺ , NullStable⁺→NullResizing
```

<!--en-->
Theorem 0 is internal excluded middle for the truth values `Ω♯⁺ ℓ`{.Agda} themselves, stated with the connectives of `Ω♯⁺ ℓ`{.Agda}, which the module below opens. Its converse also goes around the cycle.
<!--zh-->
定理 0 是真值 `Ω♯⁺ ℓ`{.Agda} 本身的内部排中律，用 `Ω♯⁺ ℓ`{.Agda} 的联结词陈述；下面的模块打开这些联结词。它的逆同样沿这个循环进行。
<!--ja-->
定理 0 は真理値 `Ω♯⁺ ℓ`{.Agda} そのものについての内部排中律であり、`Ω♯⁺ ℓ`{.Agda} の結合子で述べられる。次のモジュールはそれらの結合子を開く。その逆もまたこの循環を通る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ : Level} where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Connectives {ℓ} using ( _∨̃_; ¬̃_ )
```

<!--en-->
**Theorem** (`internal-excluded-middle⁻¹`{.Agda}) If every truth value `Q : Ω♯⁺ ℓ`{.Agda} satisfies `Q ∨̃ ¬̃ Q`{.Agda}, then null resizing holds. With Theorem 0, the truth values of `Ω♯⁺ ℓ`{.Agda} are classical exactly under null resizing. It suffices to prove `NullStable⁺ ℓ`{.Agda}: eliminate the internal decision of a null `A`{.Agda} into `A`{.Agda}, where the right branch contradicts `¬ ¬ A`{.Agda}.
<!--zh-->
**定理** (`internal-excluded-middle⁻¹`{.Agda}) 若每个真值 `Q : Ω♯⁺ ℓ`{.Agda} 都满足 `Q ∨̃ ¬̃ Q`{.Agda}，则零化命题降级成立。结合定理 0，`Ω♯⁺ ℓ`{.Agda} 的真值恰好在零化命题降级之下是经典的。只需证明 `NullStable⁺ ℓ`{.Agda}：把零化命题 `A`{.Agda} 的内部判定消去到 `A`{.Agda} 中，其中右分支与 `¬ ¬ A`{.Agda} 矛盾。
<!--ja-->
**定理** (`internal-excluded-middle⁻¹`{.Agda}) すべての真理値 `Q : Ω♯⁺ ℓ`{.Agda} が `Q ∨̃ ¬̃ Q`{.Agda} を満たすならば、零化命題リサイズが成り立つ。定理 0 と合わせると、`Ω♯⁺ ℓ`{.Agda} の真理値が古典的であるのは、ちょうど零化命題リサイズのもとである。`NullStable⁺ ℓ`{.Agda} を証明すれば足りる。零化命題 `A`{.Agda} の内部の判定を `A`{.Agda} へ除去すればよく、右の分岐は `¬ ¬ A`{.Agda} と矛盾する。
<!--/-->

```agda
  internal-excluded-middle⁻¹ : ((Q : Ω♯⁺ ℓ) → ⟨ Q ∨̃ ¬̃ Q ⟩♯) → NullResizing ℓ
  internal-excluded-middle⁻¹ h = NullStable⁺→NullResizing λ A nA nna →
    rec♯ A nA (⊎-rec (λ a → a) (λ na → ⊥₀-rec (nna λ a → ⊥*-rec (na a)))) (h (A , nA))
```

</div>
</details>

<!--en-->
The cycle answers the question that Theorem 0 leaves open. Theorem 0 and its converse read the cycle on the truth values: `Ω♯⁺ ℓ`{.Agda} is classical exactly under null resizing, so finding its excluded middle inside would have been finding the assumption inside. The bridge `NullResizing♯→NullResizing`{.Agda} shows that the internal version of null resizing gives nothing more: its witness lies in a sheaf and is unique, so the internal statement extracts to the external one. The next section reads the cycle on objects, as the commutation of sheafifying and lifting. Each principle one level up has a twin at a single level that holds for free, and what is assumed is exactly the passage from level `ℓ-suc ℓ`{.Agda} to level `ℓ`{.Agda}. That passage is null resizing, the pointwise half of Ω♯⁺-resizing; the other half, Ω♯-resizing, is the smallness of the sheafified Booleans.

| Face | At level `ℓ`{.Agda}, free | One level up, equivalent to null resizing |
| --- | --- | --- |
| size | trivial | `NullResizing`{.Agda} |
| stability | `NullStable`{.Agda}, by `null→stable₀`{.Agda} | `NullStable⁺`{.Agda} |
| excluded middle | `LEM♯`{.Agda}, by `excluded-middle₀`{.Agda} | `LEM♯⁺`{.Agda} |
: What holds for free at one level costs exactly null resizing one level up
<!--zh-->
这个循环回答了定理 0 留下的问题。定理 0 与它的逆在真值上解读这个循环：`Ω♯⁺ ℓ`{.Agda} 恰好在零化命题降级之下是经典的，所以在内部找到它的排中律，就等于在内部找到了这个假设。桥 `NullResizing♯→NullResizing`{.Agda} 说明零化命题降级的内部版本也给不出更多：它的见证位于[层]{.term-ref #sheaf}中且唯一，因此内部陈述可以提取为外部陈述。下一节在对象上解读这个循环，即层化与升级的可交换性。高一个等级的每条原理在同一等级上都有一个免费成立的对应原理，被假设的恰好是从等级 `ℓ-suc ℓ`{.Agda} 到等级 `ℓ`{.Agda} 的跨越。这个跨越就是零化命题降级，即 Ω♯⁺ 降级逐点的那一半；另一半 Ω♯ 降级，说的是层化的布尔类型是小的。

| 方面 | 在等级 `ℓ`{.Agda}，免费 | 高一个等级，等价于零化命题降级 |
| --- | --- | --- |
| 大小 | 平凡 | `NullResizing`{.Agda} |
| 稳定性 | `NullStable`{.Agda}，由 `null→stable₀`{.Agda} | `NullStable⁺`{.Agda} |
| 排中律 | `LEM♯`{.Agda}，由 `excluded-middle₀`{.Agda} | `LEM♯⁺`{.Agda} |
: 同一等级上免费成立的东西，在高一个等级上恰好需要零化命题降级
<!--ja-->
この循環は、定理 0 が残した問いに答える。定理 0 とその逆は、真理値の上でこの循環を読む。`Ω♯⁺ ℓ`{.Agda} が古典的であるのはちょうど零化命題リサイズのもとであり、その排中律を内部で見いだすことは、仮定を内部で見いだすことにほかならなかった。橋 `NullResizing♯→NullResizing`{.Agda} は、零化命題リサイズの内部版もそれ以上のものを与えないことを示す。その証人は層の中にあって一意なので、内部の主張は外部の主張として取り出される。次の節は、層化と持ち上げの可換性として、対象の上でこの循環を読む。一つ上のレベルの各原理には、同じレベルで無償に成り立つ対応物があり、仮定されるのは、ちょうどレベル `ℓ-suc ℓ`{.Agda} からレベル `ℓ`{.Agda} への移行である。この移行が零化命題リサイズであり、Ω♯⁺ リサイズの各点の半分である。もう一方の半分である Ω♯ リサイズは、層化したブール型が小さいことを述べる。

| 側面 | レベル `ℓ`{.Agda} で、無償 | 一つ上のレベルで、零化命題リサイズと同値 |
| --- | --- | --- |
| 大きさ | 自明 | `NullResizing`{.Agda} |
| 安定性 | `NullStable`{.Agda}、`null→stable₀`{.Agda} による | `NullStable⁺`{.Agda} |
| 排中律 | `LEM♯`{.Agda}、`excluded-middle₀`{.Agda} による | `LEM♯⁺`{.Agda} |
: 同じレベルで無償に成り立つものは、一つ上のレベルではちょうど零化命題リサイズを要する
<!--/-->

<!--en-->
## When sheafifying and lifting commute

The preceding chapter compared two ways of reaching truth values one level up. Sheafifying at level `ℓ`{.Agda} and then lifting gives `Ω♯⁺ ℓ`{.Agda}; lifting and then sheafifying at level `ℓ-suc ℓ`{.Agda} gives the stable propositions Ω⁺♯, written `Ω♯ (ℓ-suc ℓ)`{.Agda}. The inclusion `Ω⁺♯→Ω♯⁺`{.Agda} is an embedding. Whether the two orders give the same truth values is the question whether the inclusion is an equivalence, and the cycle above answers it.

**Construction** (`NullStable⁺→isEquivΩ⁺♯→Ω♯⁺`{.Agda} `isEquivΩ⁺♯→Ω♯⁺→NullStable⁺`{.Agda}) The inclusion is an equivalence exactly when the null propositions one level up are stable.

- `NullStable⁺→isEquivΩ⁺♯→Ω♯⁺`{.Agda} inverts the inclusion: by the hypothesis `ns`{.Agda}, a proposition in `Ω♯⁺ ℓ`{.Agda} is stable, and a stable proposition is null at its own level by `stable→null`{.Agda}. Both round trips keep the proposition, so `Ω♯⁺≡`{.Agda} and `Ω♯≡`{.Agda} identify them.
- `isEquivΩ⁺♯→Ω♯⁺→NullStable⁺`{.Agda} proves a null proposition one level up from its double negation through its preimage, which is stable.
<!--zh-->
## 层化与升级何时可交换

上一章比较了到达高一级真值的两条途径。先在等级 `ℓ`{.Agda} 上层化再升级，得到 `Ω♯⁺ ℓ`{.Agda}；先升级再在等级 `ℓ-suc ℓ`{.Agda} 上层化，得到稳定命题 Ω⁺♯，记作 `Ω♯ (ℓ-suc ℓ)`{.Agda}。包含映射 `Ω⁺♯→Ω♯⁺`{.Agda} 是嵌入。两种顺序是否给出相同的真值，就是包含映射是否为等价的问题，而上面的循环回答了它。

**构造** (`NullStable⁺→isEquivΩ⁺♯→Ω♯⁺`{.Agda} `isEquivΩ⁺♯→Ω♯⁺→NullStable⁺`{.Agda}) 包含映射是等价，恰好当高一级的零化命题都是稳定的。

- `NullStable⁺→isEquivΩ⁺♯→Ω♯⁺`{.Agda} 给出包含映射的逆：由假设 `ns`{.Agda}，`Ω♯⁺ ℓ`{.Agda} 中的命题是稳定的，而由 `stable→null`{.Agda}，稳定命题在自身等级上是零化的。两条往返都保留命题本身，所以 `Ω♯⁺≡`{.Agda} 与 `Ω♯≡`{.Agda} 把它们等同起来。
- `isEquivΩ⁺♯→Ω♯⁺→NullStable⁺`{.Agda} 借助高一级零化命题的原像 (它是稳定的)，由该命题的双重否定证明该命题。
<!--ja-->
## 層化と持ち上げが可換になるとき

前章では、一つ上のレベルの真理値に至る二つの道を比べた。レベル `ℓ`{.Agda} で層化してから持ち上げると `Ω♯⁺ ℓ`{.Agda} が得られ、持ち上げてからレベル `ℓ-suc ℓ`{.Agda} で層化すると安定な命題 Ω⁺♯、すなわち `Ω♯ (ℓ-suc ℓ)`{.Agda} が得られる。包含写像 `Ω⁺♯→Ω♯⁺`{.Agda} は埋め込みである。二つの順序が同じ真理値を与えるかどうかは、包含写像が同値かどうかという問いであり、上の循環がそれに答える。

**構成** (`NullStable⁺→isEquivΩ⁺♯→Ω♯⁺`{.Agda} `isEquivΩ⁺♯→Ω♯⁺→NullStable⁺`{.Agda}) 包含写像が同値であるのは、一つ上のレベルの零化命題がすべて安定であるときであり、そのときに限る。

- `NullStable⁺→isEquivΩ⁺♯→Ω♯⁺`{.Agda} は包含写像の逆を与える。仮定 `ns`{.Agda} によって `Ω♯⁺ ℓ`{.Agda} の命題は安定であり、安定な命題は `stable→null`{.Agda} によって自分のレベルで零化命題である。二つの往復はどちらも命題そのものを保つので、`Ω♯⁺≡`{.Agda} と `Ω♯≡`{.Agda} がそれらを同一視する。
- `isEquivΩ⁺♯→Ω♯⁺→NullStable⁺`{.Agda} は、一つ上のレベルの零化命題を、安定なその逆像を通して、二重否定から証明する。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( isEquiv; secEq )

NullStable⁺→isEquivΩ⁺♯→Ω♯⁺ : ∀ {ℓ} → NullStable⁺ ℓ → isEquiv (Ω⁺♯→Ω♯⁺ {ℓ})
NullStable⁺→isEquivΩ⁺♯→Ω♯⁺ {ℓ} ns = isoToEquiv (iso Ω⁺♯→Ω♯⁺ inv (λ _ → Ω♯⁺≡ (λ a → a) (λ a → a))
                                                              (λ _ → Ω♯≡ {ℓ-suc ℓ} (λ a → a) (λ a → a))) .snd
  where
```

<!--en-->
The inverse `inv`{.Agda} keeps the proposition and replaces its nullness by the nullness at level `ℓ-suc ℓ`{.Agda} that stability provides.
<!--zh-->
逆映射 `inv`{.Agda} 保留命题，并把它的零化性换成稳定性所提供的、在等级 `ℓ-suc ℓ`{.Agda} 上的零化性。
<!--ja-->
逆写像 `inv`{.Agda} は命題を保ち、その零化性を、安定性が与えるレベル `ℓ-suc ℓ`{.Agda} での零化性に取り替える。
<!--/-->

```agda
  inv : Ω♯⁺ ℓ → Ω♯ (ℓ-suc ℓ)
  inv (A , nA) = A , stable→null (ℓ-suc ℓ) A (ns A nA)
```

<!--en-->
The converse `isEquivΩ⁺♯→Ω♯⁺→NullStable⁺`{.Agda} takes a null proposition `A`{.Agda} one level up to its preimage `B`{.Agda} under the inclusion, with the path `secEq e (A , nA)`{.Agda} from the image of `B`{.Agda} to `A`{.Agda}. The proposition `B`{.Agda} is null at its own level, hence stable: under `¬ ¬ B`{.Agda} it is itself an irrefutable hypothesis. The double negation of `A`{.Agda} transports back to one of `B`{.Agda}, and the proof of `B`{.Agda} transports forward to a proof of `A`{.Agda}.
<!--zh-->
反方向的 `isEquivΩ⁺♯→Ω♯⁺→NullStable⁺`{.Agda} 把高一级的零化命题 `A`{.Agda} 送到它在包含映射下的原像 `B`{.Agda}，并得到从 `B`{.Agda} 的像到 `A`{.Agda} 的路径 `secEq e (A , nA)`{.Agda}。命题 `B`{.Agda} 在自身等级上是零化的，因而是稳定的：在 `¬ ¬ B`{.Agda} 之下，它本身就是一个不可反驳的假设。`A`{.Agda} 的双重否定反向搬运为 `B`{.Agda} 的双重否定，`B`{.Agda} 的证明再正向搬运为 `A`{.Agda} 的证明。
<!--ja-->
逆向きの `isEquivΩ⁺♯→Ω♯⁺→NullStable⁺`{.Agda} は、一つ上のレベルの零化命題 `A`{.Agda} を包含写像による逆像 `B`{.Agda} に送り、`B`{.Agda} の像から `A`{.Agda} へのパス `secEq e (A , nA)`{.Agda} を得る。命題 `B`{.Agda} は自分のレベルで零化命題なので安定である。`¬ ¬ B`{.Agda} のもとでは、それ自身が反論不能な仮定だからである。`A`{.Agda} の二重否定を逆向きに輸送すると `B`{.Agda} の二重否定になり、`B`{.Agda} の証明を順方向に輸送すると `A`{.Agda} の証明になる。
<!--/-->

```agda
isEquivΩ⁺♯→Ω♯⁺→NullStable⁺ : ∀ {ℓ} → isEquiv (Ω⁺♯→Ω♯⁺ {ℓ}) → NullStable⁺ ℓ
isEquivΩ⁺♯→Ω♯⁺→NullStable⁺ {ℓ} h A nA nna = subst ⟨_⟩♯ p (B .snd (B .fst) nnb λ b → b)
  where
```

<!--en-->
Here `e`{.Agda} is the inclusion as an equivalence, `B`{.Agda} the preimage of `A`{.Agda}, and `p`{.Agda} the path given by `secEq`{.Agda}.
<!--zh-->
这里 `e`{.Agda} 是作为等价的包含映射，`B`{.Agda} 是 `A`{.Agda} 的原像，`p`{.Agda} 是 `secEq`{.Agda} 给出的路径。
<!--ja-->
ここで `e`{.Agda} は同値としての包含写像、`B`{.Agda} は `A`{.Agda} の逆像、`p`{.Agda} は `secEq`{.Agda} の与えるパスである。
<!--/-->

```agda
  e : Ω♯ (ℓ-suc ℓ) ≃ Ω♯⁺ ℓ
  e = Ω⁺♯→Ω♯⁺ , h
  B : Ω♯ (ℓ-suc ℓ)
  B = invEq e (A , nA)
```

<!--en-->
The path `p`{.Agda} identifies the image of `B`{.Agda} with `A`{.Agda} together with its nullness.
<!--zh-->
路径 `p`{.Agda} 把 `B`{.Agda} 的像与 `A`{.Agda} 及其零化性等同起来。
<!--ja-->
パス `p`{.Agda} は、`B`{.Agda} の像を、零化性を含めて `A`{.Agda} と同一視する。
<!--/-->

```agda
  p : Ω⁺♯→Ω♯⁺ B ≡ (A , nA)
  p = secEq e (A , nA)
```

<!--en-->
The double negation of `B`{.Agda} comes from that of `A`{.Agda} by transporting a proof of `A`{.Agda} back along `p`{.Agda}.
<!--zh-->
`B`{.Agda} 的双重否定来自 `A`{.Agda} 的双重否定：把 `A`{.Agda} 的证明沿 `p`{.Agda} 反向搬运。
<!--ja-->
`B`{.Agda} の二重否定は、`A`{.Agda} の証明を `p`{.Agda} に沿って逆向きに輸送することで、`A`{.Agda} の二重否定から得られる。
<!--/-->

```agda
  nnb : ⟨ ¬ ¬ B .fst ⟩
  nnb nb = nna λ a → nb (subst ⟨_⟩♯ (sym p) a)
```

<!--en-->
**Corollary** (`isEquivΩ⁺♯→Ω♯⁺↔NullResizing`{.Agda}) Sheafifying and lifting commute exactly under null resizing: the inclusion `Ω⁺♯→Ω♯⁺`{.Agda} is an equivalence if and only if null resizing holds.
<!--zh-->
**推论** (`isEquivΩ⁺♯→Ω♯⁺↔NullResizing`{.Agda}) 层化与升级恰好在零化命题降级之下可交换：包含映射 `Ω⁺♯→Ω♯⁺`{.Agda} 是等价，当且仅当零化命题降级成立。
<!--ja-->
**系** (`isEquivΩ⁺♯→Ω♯⁺↔NullResizing`{.Agda}) 層化と持ち上げは、ちょうど零化命題リサイズのもとで可換になる。包含写像 `Ω⁺♯→Ω♯⁺`{.Agda} が同値であるのは、零化命題リサイズが成り立つときであり、そのときに限る。
<!--/-->

```agda
isEquivΩ⁺♯→Ω♯⁺↔NullResizing : ∀ {ℓ} → (isEquiv (Ω⁺♯→Ω♯⁺ {ℓ}) → NullResizing ℓ)
                                    × (NullResizing ℓ → isEquiv (Ω⁺♯→Ω♯⁺ {ℓ}))
isEquivΩ⁺♯→Ω♯⁺↔NullResizing =
    (λ h → NullStable⁺→NullResizing (isEquivΩ⁺♯→Ω♯⁺→NullStable⁺ h))
  , (λ nr → NullStable⁺→isEquivΩ⁺♯→Ω♯⁺ (NullResizing→NullStable⁺ nr))
```

<!--en-->
The book's single assumption now splits along the other order as well. Ω♯⁺-resizing is the commutation of sheafifying and lifting together with the smallness of Ω⁺♯, and by the cycle, the commutation is internal excluded middle one level up.

**Theorem** (`Ω♯⁺Resizing↔isEquivΩ⁺♯→Ω♯⁺×Ω⁺♯Resizing`{.Agda}) Ω♯⁺-resizing holds exactly when the inclusion `Ω⁺♯→Ω♯⁺`{.Agda} is an equivalence and Ω⁺♯-resizing holds. Forward, null resizing gives the equivalence and `Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda} gives the smallness of Ω⁺♯. Backward, the inverse of the inclusion followed by the small presentation of Ω⁺♯ presents `Ω♯⁺ ℓ`{.Agda}.
<!--zh-->
本书唯一的假设现在也可以沿另一种顺序分解。Ω♯⁺ 降级就是层化与升级的可交换性，加上 Ω⁺♯ 的小性；而由循环，可交换性就是高一级的内部排中律。

**定理** (`Ω♯⁺Resizing↔isEquivΩ⁺♯→Ω♯⁺×Ω⁺♯Resizing`{.Agda}) Ω♯⁺ 降级成立，当且仅当包含映射 `Ω⁺♯→Ω♯⁺`{.Agda} 是等价并且 Ω⁺♯ 降级成立。正方向上，零化命题降级给出这个等价，`Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda} 给出 Ω⁺♯ 的小性。反方向上，包含映射的逆接上 Ω⁺♯ 的小呈现，就呈现了 `Ω♯⁺ ℓ`{.Agda}。
<!--ja-->
本書の唯一の仮定は、もう一方の順序に沿っても分かれる。Ω♯⁺ リサイズは、層化と持ち上げの可換性と Ω⁺♯ の小ささを合わせたものであり、循環によって、可換性は一つ上のレベルの内部排中律である。

**定理** (`Ω♯⁺Resizing↔isEquivΩ⁺♯→Ω♯⁺×Ω⁺♯Resizing`{.Agda}) Ω♯⁺ リサイズが成り立つのは、包含写像 `Ω⁺♯→Ω♯⁺`{.Agda} が同値であり、かつ Ω⁺♯ リサイズが成り立つときであり、そのときに限る。順方向では、零化命題リサイズがその同値を与え、`Ω♯⁺Resizing→Ω⁺♯Resizing`{.Agda} が Ω⁺♯ の小ささを与える。逆方向では、包含写像の逆に Ω⁺♯ の小さな提示を続けると、`Ω♯⁺ ℓ`{.Agda} が提示される。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( compEquiv; invEquiv )

Ω♯⁺Resizing↔isEquivΩ⁺♯→Ω♯⁺×Ω⁺♯Resizing : ∀ {ℓ}
  → (Ω♯⁺Resizing ℓ → isEquiv (Ω⁺♯→Ω♯⁺ {ℓ}) × Ω⁺♯Resizing ℓ)
  × (isEquiv (Ω⁺♯→Ω♯⁺ {ℓ}) × Ω⁺♯Resizing ℓ → Ω♯⁺Resizing ℓ)
```

<!--en-->
In the forward direction, the null resizing comes from the sealed projection `Ω♯⁺Resizing→NullResizing`{.Agda}.
<!--zh-->
正方向上的零化命题降级来自封装的投影 `Ω♯⁺Resizing→NullResizing`{.Agda}。
<!--ja-->
順方向の零化命題リサイズは、封じられた射影 `Ω♯⁺Resizing→NullResizing`{.Agda} から得る。
<!--/-->

```agda
Ω♯⁺Resizing↔isEquivΩ⁺♯→Ω♯⁺×Ω⁺♯Resizing =
  (λ r → NullStable⁺→isEquivΩ⁺♯→Ω♯⁺ (NullResizing→NullStable⁺ (Ω♯⁺Resizing→NullResizing r)) , Ω♯⁺Resizing→Ω⁺♯Resizing r)
  , λ h → h .snd .fst , compEquiv (invEquiv (Ω⁺♯→Ω♯⁺ , h .fst)) (h .snd .snd)
```

<!--en-->
## Recap

Null resizing (`NullResizing`{.Agda}) makes every null proposition one level up stable (`null→stable`{.Agda}, `NullStable⁺`{.Agda}), so that null and stable propositions coincide (`stable↔null`{.Agda}), an irrefutable truncated existential gives the sheaf existential (`¬¬→∥∥♯`{.Agda}), and excluded middle holds in the sheaf existential (`excluded-middle`{.Agda}, `byCases`{.Agda}). At a single level all of this is free (`NullStable`{.Agda}, `null→stable₀`{.Agda}, `∥∥♯≃¬¬`{.Agda}, `LEM♯`{.Agda}, `excluded-middle₀`{.Agda}, `byCases₀`{.Agda}), and so it is for a proposition with a small copy (`byCasesˢ`{.Agda}, `null→stableˢ`{.Agda}). Under null resizing alone, every truth value in `Ω♯⁺ ℓ`{.Agda} satisfies internal excluded middle and double-negation elimination (`internal-excluded-middle`{.Agda}, `internal-double-negation`{.Agda}). One level up, internal excluded middle, stability and internal resizing are each equivalent to null resizing (`LEM♯⁺↔NullResizing`{.Agda}, through `LEM♯⁺→NullResizing♯`{.Agda}, `NullResizing♯→NullResizing`{.Agda}, `NullResizing→NullStable⁺`{.Agda}, `NullStable⁺→LEM♯⁺`{.Agda}; `NullResizing↔NullStable⁺`{.Agda}), and Theorem 0 has a converse (`internal-excluded-middle⁻¹`{.Agda}), so the truth values `Ω♯⁺ ℓ`{.Agda} are classical exactly under null resizing. The same condition makes the two orders of sheafifying and lifting agree (`isEquivΩ⁺♯→Ω♯⁺↔NullResizing`{.Agda}), so the book's assumption is that agreement together with Ω⁺♯-resizing (`Ω♯⁺Resizing↔isEquivΩ⁺♯→Ω♯⁺×Ω⁺♯Resizing`{.Agda}). Thus what makes the logic of null propositions classical is exactly the resizing of null propositions across one level, and no internal argument supplies it.
<!--zh-->
## 小结

零化命题降级 (`NullResizing`{.Agda}) 使高一级的每个零化命题都是稳定命题 (`null→stable`{.Agda}、`NullStable⁺`{.Agda})，于是零化命题与稳定命题一致 (`stable↔null`{.Agda})，不可反驳的截断存在给出层化存在量化 (`¬¬→∥∥♯`{.Agda})，排中律在层化存在量化中成立 (`excluded-middle`{.Agda}、`byCases`{.Agda})。在同一个等级上，这一切都是免费的 (`NullStable`{.Agda}、`null→stable₀`{.Agda}、`∥∥♯≃¬¬`{.Agda}、`LEM♯`{.Agda}、`excluded-middle₀`{.Agda}、`byCases₀`{.Agda})，对有小副本的命题也是如此 (`byCasesˢ`{.Agda}、`null→stableˢ`{.Agda})。仅在零化命题降级之下，`Ω♯⁺ ℓ`{.Agda} 中的每个真值就都满足内部排中律与双重否定消去 (`internal-excluded-middle`{.Agda}、`internal-double-negation`{.Agda})。高一个等级时，内部排中律、稳定性与内部降级各自等价于零化命题降级 (`LEM♯⁺↔NullResizing`{.Agda}，经由 `LEM♯⁺→NullResizing♯`{.Agda}、`NullResizing♯→NullResizing`{.Agda}、`NullResizing→NullStable⁺`{.Agda}、`NullStable⁺→LEM♯⁺`{.Agda}；`NullResizing↔NullStable⁺`{.Agda})，而定理 0 有逆 (`internal-excluded-middle⁻¹`{.Agda})，所以真值 `Ω♯⁺ ℓ`{.Agda} 恰好在零化命题降级之下是经典的。同一条件使层化与升级的两种顺序一致 (`isEquivΩ⁺♯→Ω♯⁺↔NullResizing`{.Agda})，所以本书的假设就是这种一致加上 Ω⁺♯ 降级 (`Ω♯⁺Resizing↔isEquivΩ⁺♯→Ω♯⁺×Ω⁺♯Resizing`{.Agda})。因此，使零化命题的逻辑成为经典逻辑的，恰好是零化命题跨越一个等级的降级，这是任何内部论证都提供不了的。
<!--ja-->
## まとめ

零化命題リサイズ (`NullResizing`{.Agda}) は一つ上のレベルのすべての零化命題を安定にし (`null→stable`{.Agda}、`NullStable⁺`{.Agda})、零化命題と安定な命題は一致し (`stable↔null`{.Agda})、反論不能な切り詰めた存在は層化存在量化を与え (`¬¬→∥∥♯`{.Agda})、排中律は層化存在量化の中で成り立つ (`excluded-middle`{.Agda}、`byCases`{.Agda})。同じレベルではこれらはすべて無償であり (`NullStable`{.Agda}、`null→stable₀`{.Agda}、`∥∥♯≃¬¬`{.Agda}、`LEM♯`{.Agda}、`excluded-middle₀`{.Agda}、`byCases₀`{.Agda})、小さな複製をもつ命題についても同様である (`byCasesˢ`{.Agda}、`null→stableˢ`{.Agda})。零化命題リサイズだけのもとで、`Ω♯⁺ ℓ`{.Agda} のすべての真理値が内部排中律と二重否定除去を満たす (`internal-excluded-middle`{.Agda}、`internal-double-negation`{.Agda})。一つ上のレベルでは、内部排中律、安定性、内部リサイズはそれぞれ零化命題リサイズと同値であり (`LEM♯⁺↔NullResizing`{.Agda}。`LEM♯⁺→NullResizing♯`{.Agda}、`NullResizing♯→NullResizing`{.Agda}、`NullResizing→NullStable⁺`{.Agda}、`NullStable⁺→LEM♯⁺`{.Agda}、`NullResizing↔NullStable⁺`{.Agda} による)、定理 0 には逆がある (`internal-excluded-middle⁻¹`{.Agda})。したがって真理値 `Ω♯⁺ ℓ`{.Agda} が古典的であるのは、ちょうど零化命題リサイズのもとである。同じ条件が層化と持ち上げの二つの順序を一致させるので (`isEquivΩ⁺♯→Ω♯⁺↔NullResizing`{.Agda})、本書の仮定はこの一致と Ω⁺♯ リサイズを合わせたものである (`Ω♯⁺Resizing↔isEquivΩ⁺♯→Ω♯⁺×Ω⁺♯Resizing`{.Agda})。したがって、零化命題の論理を古典的にするものは、ちょうど一つのレベルを越える零化命題のリサイズであり、それはどんな内部の論証も与えない。
<!--/-->
