```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module Base.Resizing where
```

<!--en-->
# Resizing
<!--zh-->
# 降级
<!--ja-->
# リサイズ
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isPropIsNull; isSetHProp♯; ∥_∥♯[_]; map♯; null¬
        ; isSheaf; glueSheaf; glueSheaf-β; isSheafHProp♯; null→isSheaf; isSheaf→null; isSheafΣnull
        ; null⊤; null⊥; null∥∥♯; ∥_∥♯ₚ[_]; ∣_∣♯; squash♯; decProp; irrefutableDec
        ; Ω♯⁺; Ω♯; ⟨_⟩♯; Ω♯≡; Ω♯⁺≡; ↑⁺ )
open import Base.InternalLEM
  using ( hasSize; isEssSmall; decided-small; null→stableˢ; null→stable
        ; Stable≡; solutions; Extraction; isSheafEquiv; extraction→sheaf )
```

<!--en-->

A predicative foundation does not allow quantification within a definition over a totality that already contains the object being defined. Cubical Agda has such a foundation, whereas the set theory formalized in this book contains impredicative constructions. This chapter therefore states the extra conditions needed for those constructions as explicit assumptions, without changing the foundation of the host.

A predicative foundation can accommodate impredicative assumptions just as intuitionistic logic can explicitly assume classical principles. The converse does not hold: once the stronger principles are built into the foundation, later results no longer reveal which of them they actually require. We therefore retain Cubical Agda's predicative foundation and name every impredicative condition at the point where it is used.
<!--zh-->

直谓主义数学基础不允许在一个定义中量化某个已经包含待定义对象的总体。Cubical Agda 建立在这样的基础之上，而本书所要形式化的集合论包含非直谓的构造。为了在直谓式的宿主中准确说明这些构造需要什么，本章专门提出一组接口：它们不改变宿主本身，而是把开展非直谓数学所需的额外条件明确列为假设。

直谓主义数学基础可以容纳这样的非直谓假设，正如直觉主义逻辑可以明确加入经典逻辑原理；反过来却不成立，因为一旦基础本身预先采用了更强的原则，就无法再分辨后续结果究竟依赖哪些额外假设。因此，本书保留 Cubical Agda 的直谓式基础，并在需要非直谓性时，通过本章的接口逐项说明所用的条件。
<!--ja-->

直謂的な基礎では、一つの定義の中で、定義される対象をすでに含む全体にわたって量化することを認めない。Cubical Agda はこのような基礎の上にあるが、本書で形式化する集合論には非可述的な構成が含まれる。そこで本章では、ホストの基礎そのものを変えずに、それらの構成に必要な追加条件を明示的な仮定として述べる。

直謂的な基礎が非可述的な仮定を受け入れられることは、直観主義論理が古典論理の原理を明示的に仮定できることに似ている。逆は成り立たない。強い原理を初めから基礎に組み込めば、後の結果がそのどれに依存するかを区別できなくなるからである。本書は Cubical Agda の直謂的な基礎を保ち、非可述性が必要な箇所で条件を一つずつ明記する。
<!--/-->

<!--en-->
The issue appears in the universe levels. All propositions whose [underlying types]{.term-ref #underlying-type} lie in `Type ℓ`{.Agda} form `hProp ℓ`{.Agda}, but this proposition universe as a whole belongs to `Type (ℓ-suc ℓ)`{.Agda}. A proposition obtained by quantifying over all of `hProp ℓ`{.Agda} need not fit at level `ℓ`{.Agda}.

For example, suppose we define a proposition `R`{.Agda} by saying that every `Q : hProp ℓ`{.Agda} implies itself, and also demand that `R`{.Agda} belong to `hProp ℓ`{.Agda}. Then the quantifier over every `Q`{.Agda} also ranges over `R`{.Agda}: the totality being quantified over already includes the proposition being defined. The claim that `Q`{.Agda} implies itself is elementary; the difficulty is the demand that this quantification produce a proposition at the same level. In Cubical Agda the quantification instead lives one universe higher. User code cannot rewrite Agda's universe-level rules, but an explicit assumption can connect the higher proposition to a lower representative with the same truth content.
<!--zh-->
困难来自宇宙等级。[底层类型]{.term-ref #underlying-type}位于 `Type ℓ`{.Agda} 的所有命题组成 `hProp ℓ`{.Agda}，而这个命题宇宙整体属于 `Type (ℓ-suc ℓ)`{.Agda}。因此，对 `hProp ℓ`{.Agda} 中所有命题量化所得的命题，不一定仍能放在等级 `ℓ`{.Agda}。

例如，试图把命题 `R`{.Agda} 定义为「每个 `Q : hProp ℓ`{.Agda} 都蕴含自身」，同时要求 `R`{.Agda} 也属于 `hProp ℓ`{.Agda}。这样，定义中的「每个 `Q`{.Agda}」也遍及 `R`{.Agda}：量化的总体已经包含正在定义的命题。「`Q`{.Agda} 蕴含自身」虽然显然成立，难点仍是要求这次量化所得的命题留在同一等级。在 Cubical Agda 中，它位于高一级的宇宙。Agda 的用户代码不能改写其宇宙等级规则，但可以通过显式假设，把这个高等级命题与真值内容相同的低等级代表联系起来。
<!--ja-->
問題は宇宙レベルに現れる。[基礎型]{.term-ref #underlying-type}が `Type ℓ`{.Agda} に属するすべての命題は `hProp ℓ`{.Agda} をなすが、この命題の宇宙全体は `Type (ℓ-suc ℓ)`{.Agda} に属する。したがって、`hProp ℓ`{.Agda} のすべての命題にわたる量化から得た命題が、再びレベル `ℓ`{.Agda} に収まるとは限らない。

例えば、命題 `R`{.Agda} を「すべての `Q : hProp ℓ`{.Agda} は自分自身を含意する」と定義し、同時に `R`{.Agda} も `hProp ℓ`{.Agda} に属すると要求してみる。このとき、定義中の「すべての `Q`{.Agda}」は `R`{.Agda} 自身にも及ぶ。量化する全体が、定義中の命題をすでに含んでいるのである。「`Q`{.Agda} は自分自身を含意する」という主張は明らかであるが、その量化から得た命題を同じレベルに置くという要求が問題である。Cubical Agda では、この量化は一つ上の宇宙に属する。Agda のユーザーコードから宇宙レベルの規則を書き換えることはできないが、明示的な仮定によって、上位の命題と真理内容が同じ下位の代表を結び付けられる。
<!--/-->

<!--en-->
The preceding chapter measured this connection as size (`hasSize`{.Agda}, `isEssSmall`{.Agda}) and showed that a proposition with a small copy is decided for free. The question of this chapter is when small copies exist. The truth values `Ω♯⁺ ℓ`{.Agda} of set theory sit one level above their tests, and two questions about them remain:

- Does every truth value of `Ω♯⁺ ℓ`{.Agda} have an equivalent copy among the small truth values `Ω♯ ℓ`{.Agda}?
- Is there a type at level `ℓ`{.Agda} equivalent to the small truth values `Ω♯ ℓ`{.Agda}?

We state the resizing principles as atoms, principles that do not split into weaker ones. [Null resizing]{.term-ref #null-resizing} answers the first question and [Ω♯-resizing]{.term-ref #omega-not-not-resizing} the second; [stable resizing]{.term-ref #stable-resizing} weakens the first. We characterize the pointwise atoms by maps between types of truth values. Splitting an arbitrary proposition into a part inside the sheaf and a part outside it then shows what the atoms inside the sheaf cannot see, and two further atoms, [covered resizing]{.term-ref #covered-resizing} and [Ω♭-resizing]{.term-ref #omega-flat-resizing}, concern exactly that. All five atoms are arranged in one map. Two composite principles, [propositional resizing]{.term-ref #propositional-resizing} and [Ω-resizing]{.term-ref #omega-resizing}, receive definitions of their own, and the pointwise atoms inside the sheaf turn out to be sheaf conditions one level up. The book's assumption is the pair that answers the two questions.
<!--zh-->
上一章把这种联系度量为尺寸 (`hasSize`{.Agda}、`isEssSmall`{.Agda})，并说明有小副本的命题可以免费判定。本章的问题是：小副本何时存在？集合论的真值 `Ω♯⁺ ℓ`{.Agda} 比它们的检验高一个等级，关于它们还剩下两个问题：

- `Ω♯⁺ ℓ`{.Agda} 的每个真值是否都在小真值 `Ω♯ ℓ`{.Agda} 中有等价的副本？
- 是否有等级 `ℓ`{.Agda} 上的类型与小真值 `Ω♯ ℓ`{.Agda} 等价？

我们把降级原理陈述为原子，即不能再拆成更弱原理的原理。[零化命题降级]{.term-ref #null-resizing}回答第一个问题，[Ω♯ 降级]{.term-ref #omega-not-not-resizing}回答第二个问题；[稳定命题降级]{.term-ref #stable-resizing}是前者的减弱。我们用真值类型之间的映射刻画逐点的原子。随后把任意命题拆成层内部分与层外部分，由此看出层内的原子看不见什么；另外两个原子，即[覆盖命题降级]{.term-ref #covered-resizing}与 [Ω♭ 降级]{.term-ref #omega-flat-resizing}，恰好涉及这一部分。五个原子排进同一张全图。两个组合原理，即[命题降级]{.term-ref #propositional-resizing}与 [Ω 降级]{.term-ref #omega-resizing}，得到各自的定义，而层内的逐点原子原来就是在高一级上的[层]{.term-ref #sheaf}条件。本书的假设就是回答这两个问题的那一对原子。
<!--ja-->
前章はこの結び付きを大きさとして測り (`hasSize`{.Agda}、`isEssSmall`{.Agda})、小さな複製をもつ命題が無償で判定されることを示した。本章の問いは、小さな複製がいつ存在するかである。集合論の真理値 `Ω♯⁺ ℓ`{.Agda} はその検査より一つ上のレベルにあり、それについて二つの問いが残る。

- `Ω♯⁺ ℓ`{.Agda} の各真理値は、小さな真理値 `Ω♯ ℓ`{.Agda} の中に同値な複製をもつか。
- 小さな真理値 `Ω♯ ℓ`{.Agda} と同値なレベル `ℓ`{.Agda} の型はあるか。

リサイズの原理を原子、すなわちより弱い原理に分かれない原理として述べる。[零化命題リサイズ]{.term-ref #null-resizing}が第一の問いに、[Ω♯ リサイズ]{.term-ref #omega-not-not-resizing}が第二の問いに答え、[安定命題リサイズ]{.term-ref #stable-resizing}は[零化命題リサイズ]{.term-ref #null-resizing}を弱めたものである。各点の原子を真理値の型の間の写像によって特徴づける。続いて任意の命題を層内部分と層外部分に分け、層の内側の原子から何が見えないかを示す。残る二つの原子、[被覆命題リサイズ]{.term-ref #covered-resizing}と [Ω♭ リサイズ]{.term-ref #omega-flat-resizing}は、ちょうどその部分にかかわる。五つの原子を一つの全体図に配置する。二つの複合的な原理、[命題リサイズ]{.term-ref #propositional-resizing}と [Ω リサイズ]{.term-ref #omega-resizing}にはそれぞれ定義を与え、層の内側の各点の原子は一つ上のレベルでの層条件であることがわかる。本書の仮定は二つの問いに答える一対の原子である。
<!--/-->


<!--en-->
## Resizing null propositions

The truth values `Ω♯⁺ ℓ`{.Agda} are the propositions at level `ℓ-suc ℓ`{.Agda} that are null for irrefutable propositions at level `ℓ`{.Agda}. The first question asks for their copies, one at a time.

**Definition** (`NullResizing`{.Agda}) [Null resizing]{.term-intro #null-resizing} at level `ℓ`{.Agda} gives every null proposition at level `ℓ-suc ℓ`{.Agda} an equivalent proposition at level `ℓ`{.Agda}.
<!--zh-->
## 零化命题的降级

真值 `Ω♯⁺ ℓ`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上、相对于等级 `ℓ`{.Agda} 的不可反驳命题为零化的命题。第一个问题逐个地要求它们的副本。

**定义** (`NullResizing`{.Agda}) 等级 `ℓ`{.Agda} 上的[零化命题降级]{.term-intro #null-resizing}为等级 `ℓ-suc ℓ`{.Agda} 上的每个零化命题提供等级 `ℓ`{.Agda} 上的一个等价命题。
<!--ja-->
## 零化命題のリサイズ

真理値 `Ω♯⁺ ℓ`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の命題のうち、レベル `ℓ`{.Agda} の反論不能な命題に関して零化命題であるものである。第一の問いは、それらの複製を一つずつ求める。

**定義** (`NullResizing`{.Agda}) レベル `ℓ`{.Agda} の[零化命題リサイズ]{.term-intro #null-resizing}は、レベル `ℓ-suc ℓ`{.Agda} のすべての零化命題に、レベル `ℓ`{.Agda} の同値な命題を与える。
<!--/-->

```agda
NullResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
NullResizing ℓ = (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → hasSize ℓ A
```

<!--en-->
A copy of a null proposition is again null, since nullness passes along an equivalence, and so it is a small truth value. Null resizing is therefore a statement about the map `↑⁺ : Ω♯ ℓ → Ω♯⁺ ℓ`{.Agda}, which lifts a small truth value.

**Lemma** (`NullResizing→isEquiv↑⁺`{.Agda}) Under null resizing, `↑⁺`{.Agda} is an equivalence. Its inverse `down`{.Agda} sends a null proposition `A`{.Agda} to its small copy `nr A nA .fst`{.Agda}, which is null at level `ℓ`{.Agda}: a hypothesis about the copy is carried to `A`{.Agda} by the inverse of the equivalence, and the conclusion is carried back.
<!--zh-->
零化命题的副本仍是零化命题，因为零化性沿等价传递，所以它是一个小真值。因此零化命题降级是关于映射 `↑⁺ : Ω♯ ℓ → Ω♯⁺ ℓ`{.Agda} 的陈述，这个映射抬升小真值。

**引理** (`NullResizing→isEquiv↑⁺`{.Agda}) 在零化命题降级之下，`↑⁺`{.Agda} 是等价。它的逆 `down`{.Agda} 把零化命题 `A`{.Agda} 送到它的小副本 `nr A nA .fst`{.Agda}；后者在等级 `ℓ`{.Agda} 上是零化的：关于副本的假设经由等价的逆被带到 `A`{.Agda}，结论再被带回来。
<!--ja-->
零化命題の複製はふたたび零化命題である。零化性は同値に沿って移るからである。したがってそれは小さな真理値であり、零化命題リサイズは、小さな真理値を持ち上げる写像 `↑⁺ : Ω♯ ℓ → Ω♯⁺ ℓ`{.Agda} についての主張である。

**補題** (`NullResizing→isEquiv↑⁺`{.Agda}) 零化命題リサイズのもとでは、`↑⁺`{.Agda} は同値である。その逆 `down`{.Agda} は零化命題 `A`{.Agda} をその小さな複製 `nr A nA .fst`{.Agda} に送る。これはレベル `ℓ`{.Agda} で零化命題である。複製についての仮定は同値の逆によって `A`{.Agda} へ運ばれ、結論は運び戻される。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( isEquiv; secEq; invEquiv; propBiimpl→Equiv )

NullResizing→isEquiv↑⁺ : ∀ {ℓ} → NullResizing ℓ → isEquiv (↑⁺ {ℓ})
NullResizing→isEquiv↑⁺ {ℓ} nr = isoToEquiv (iso ↑⁺ down up-down down-up) .snd
  where
```

<!--en-->
The map `down`{.Agda} pairs the small copy with its nullness, carried across the equivalence in both directions.
<!--zh-->
映射 `down`{.Agda} 把小副本与它的零化性配成一对，零化性经由等价在两个方向上传递。
<!--ja-->
写像 `down`{.Agda} は小さな複製とその零化性を対にする。零化性は同値を通して両方向に運ばれる。
<!--/-->

```agda
  down : Ω♯⁺ ℓ → Ω♯ ℓ
  down (A , nA) = nr A nA .fst
                , λ P d f → equivFun (nr A nA .snd) (nA P d λ p → invEq (nr A nA .snd) (f p))
```

<!--en-->
Both round trips are identities up to logical equivalence, read off the equivalence supplied by `nr`{.Agda} and the maps `lift`{.Agda} and `lower`{.Agda}; `Ω♯⁺≡`{.Agda} and `Ω♯≡`{.Agda} turn the logical equivalences into paths.
<!--zh-->
两条往返在逻辑等价的意义下都是恒等，这由 `nr`{.Agda} 提供的等价以及映射 `lift`{.Agda} 与 `lower`{.Agda} 读出；`Ω♯⁺≡`{.Agda} 与 `Ω♯≡`{.Agda} 把逻辑等价变成路径。
<!--ja-->
二つの往復はどちらも論理的同値を除いて恒等であり、それは `nr`{.Agda} の与える同値と写像 `lift`{.Agda}、`lower`{.Agda} から読み取れる。`Ω♯⁺≡`{.Agda} と `Ω♯≡`{.Agda} が論理的同値をパスに変える。
<!--/-->

```agda
  up-down : (P : Ω♯⁺ ℓ) → ↑⁺ (down P) ≡ P
  up-down (A , nA) = Ω♯⁺≡ {ℓ} (λ q → invEq (nr A nA .snd) (lower q)) (λ a → lift (equivFun (nr A nA .snd) a))
  down-up : (T : Ω♯ ℓ) → down (↑⁺ T) ≡ T
  down-up T = Ω♯≡ (λ q → lower (invEq (nr (↑⁺ T .fst) (↑⁺ T .snd) .snd) q))
                  (λ q → equivFun (nr (↑⁺ T .fst) (↑⁺ T .snd) .snd) (lift q))
```

<!--en-->
**Lemma** (`isEquiv↑⁺→NullResizing`{.Agda}) Conversely, if `↑⁺`{.Agda} is an equivalence, null resizing holds. For a null proposition `A`{.Agda}, the inverse gives a small truth value `T`{.Agda} together with a path `p`{.Agda} from the lift of `T`{.Agda} to `A`{.Agda}; the proposition of `T`{.Agda} is the copy. A proof of `A`{.Agda} is transported back along `p`{.Agda} and lowered, and a proof of the copy is lifted and transported forward.
<!--zh-->
**引理** (`isEquiv↑⁺→NullResizing`{.Agda}) 反过来，若 `↑⁺`{.Agda} 是等价，则零化命题降级成立。对零化命题 `A`{.Agda}，逆映射给出小真值 `T`{.Agda}，以及从 `T`{.Agda} 的抬升到 `A`{.Agda} 的路径 `p`{.Agda}；`T`{.Agda} 的命题就是副本。`A`{.Agda} 的证明沿 `p`{.Agda} 反向搬运后再降下来，副本的证明则先抬升，再沿 `p`{.Agda} 正向搬运。
<!--ja-->
**補題** (`isEquiv↑⁺→NullResizing`{.Agda}) 逆に、`↑⁺`{.Agda} が同値であれば零化命題リサイズが成り立つ。零化命題 `A`{.Agda} について、逆写像は小さな真理値 `T`{.Agda} と、`T`{.Agda} の持ち上げから `A`{.Agda} へのパス `p`{.Agda} を与える。`T`{.Agda} の命題が複製である。`A`{.Agda} の証明は `p`{.Agda} に沿って逆向きに運んでから下ろし、複製の証明は持ち上げてから `p`{.Agda} に沿って順向きに運ぶ。
<!--/-->

```agda
isEquiv↑⁺→NullResizing : ∀ {ℓ} → isEquiv (↑⁺ {ℓ}) → NullResizing ℓ
isEquiv↑⁺→NullResizing {ℓ} h A nA = T .fst , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ T .fst ⟩isProp
    (λ a → lower (subst ⟨_⟩♯ (sym p) a)) (λ t → subst ⟨_⟩♯ p (lift t))
  where
```

<!--en-->
Here `T`{.Agda} is the preimage of `A`{.Agda} and `p`{.Agda} the path given by `secEq`{.Agda}.
<!--zh-->
这里 `T`{.Agda} 是 `A`{.Agda} 的原像，`p`{.Agda} 是 `secEq`{.Agda} 给出的路径。
<!--ja-->
ここで `T`{.Agda} は `A`{.Agda} の逆像、`p`{.Agda} は `secEq`{.Agda} の与えるパスである。
<!--/-->

```agda
  T : Ω♯ ℓ
  T = invEq (↑⁺ , h) (A , nA)
  p : ↑⁺ T ≡ (A , nA)
  p = secEq (↑⁺ , h) (A , nA)
```

<!--en-->
**Corollary** (`NullResizing↔isEquiv↑⁺`{.Agda}) Null resizing holds exactly when the lift `↑⁺`{.Agda} from the small truth values to `Ω♯⁺ ℓ`{.Agda} is an equivalence.
<!--zh-->
**推论** (`NullResizing↔isEquiv↑⁺`{.Agda}) 零化命题降级成立，恰好当从小真值到 `Ω♯⁺ ℓ`{.Agda} 的抬升 `↑⁺`{.Agda} 是等价。
<!--ja-->
**系** (`NullResizing↔isEquiv↑⁺`{.Agda}) 零化命題リサイズが成り立つのは、小さな真理値から `Ω♯⁺ ℓ`{.Agda} への持ち上げ `↑⁺`{.Agda} が同値であるときであり、そのときに限る。
<!--/-->

```agda
NullResizing↔isEquiv↑⁺ : ∀ {ℓ} → (NullResizing ℓ → isEquiv (↑⁺ {ℓ})) × (isEquiv (↑⁺ {ℓ}) → NullResizing ℓ)
NullResizing↔isEquiv↑⁺ = NullResizing→isEquiv↑⁺ , isEquiv↑⁺→NullResizing
```

<!--en-->
## Stable propositions one level up

The truth values `Ω♯⁺ ℓ`{.Agda} are obtained by sheafifying at level `ℓ`{.Agda} and then lifting: they are propositions at level `ℓ-suc ℓ`{.Agda}, tested by the irrefutable propositions at level `ℓ`{.Agda}. The two steps can also be taken in the other order. Lifting first and then sheafifying at level `ℓ-suc ℓ`{.Agda} gives `Ω♯ (ℓ-suc ℓ)`{.Agda}, whose propositions are tested by the irrefutable propositions at their own level. At its own level a null proposition `A`{.Agda} is stable, since under `¬ ¬ A`{.Agda} the proposition `A`{.Agda} is itself an irrefutable hypothesis from which `A`{.Agda} follows; conversely every stable proposition is null. So `Ω♯ (ℓ-suc ℓ)`{.Agda} consists of the stable propositions at level `ℓ-suc ℓ`{.Agda}. We write Ω⁺♯ for it in prose, to record the order of the two steps; in code it is `Ω♯ (ℓ-suc ℓ)`{.Agda}.

Every proposition in Ω⁺♯ also belongs to `Ω♯⁺ ℓ`{.Agda}, because an irrefutable proposition at level `ℓ`{.Agda} stays irrefutable when it is lifted.

**Lemma** (`lowerNull`{.Agda}) A proposition that is null for the irrefutable propositions at level `ℓ-suc ℓ`{.Agda} is null for those at level `ℓ`{.Agda}. Given an irrefutable `P : hProp ℓ`{.Agda} and a map from `⟨ P ⟩`{.Agda} into `A`{.Agda}, the lift of `P`{.Agda} is irrefutable at level `ℓ-suc ℓ`{.Agda}, and composing with `lower`{.Agda} gives a map from the lift into `A`{.Agda}; the nullness of `A`{.Agda} at level `ℓ-suc ℓ`{.Agda} then proves `A`{.Agda}.
<!--zh-->
## 高一级的稳定命题

真值 `Ω♯⁺ ℓ`{.Agda} 是先在等级 `ℓ`{.Agda} 上层化、再升级得到的：它们是等级 `ℓ-suc ℓ`{.Agda} 上的命题，接受等级 `ℓ`{.Agda} 上不可反驳命题的检验。这两步也可以按相反的顺序进行。先升级、再在等级 `ℓ-suc ℓ`{.Agda} 上层化，得到 `Ω♯ (ℓ-suc ℓ)`{.Agda}，其中的命题接受自身等级上不可反驳命题的检验。在自身等级上，零化命题 `A`{.Agda} 是稳定的，因为在 `¬ ¬ A`{.Agda} 之下，命题 `A`{.Agda} 本身就是一个不可反驳的假设，`A`{.Agda} 由它得出；反过来，每个稳定命题都是零化命题。所以 `Ω♯ (ℓ-suc ℓ)`{.Agda} 由等级 `ℓ-suc ℓ`{.Agda} 上的稳定命题组成。为了记下两步的顺序，我们在正文中把它写作 Ω⁺♯；在代码中它就是 `Ω♯ (ℓ-suc ℓ)`{.Agda}。

Ω⁺♯ 中的每个命题也属于 `Ω♯⁺ ℓ`{.Agda}，因为等级 `ℓ`{.Agda} 上的不可反驳命题在升级之后仍然不可反驳。

**引理** (`lowerNull`{.Agda}) 相对于等级 `ℓ-suc ℓ`{.Agda} 的不可反驳命题为零化的命题，相对于等级 `ℓ`{.Agda} 的不可反驳命题也是零化的。给定不可反驳的 `P : hProp ℓ`{.Agda} 以及从 `⟨ P ⟩`{.Agda} 到 `A`{.Agda} 的映射，`P`{.Agda} 的抬升在等级 `ℓ-suc ℓ`{.Agda} 上不可反驳，与 `lower`{.Agda} 复合便得到从这个抬升到 `A`{.Agda} 的映射；于是 `A`{.Agda} 在等级 `ℓ-suc ℓ`{.Agda} 上的零化性证明了 `A`{.Agda}。
<!--ja-->
## 一つ上のレベルの安定な命題

真理値 `Ω♯⁺ ℓ`{.Agda} は、レベル `ℓ`{.Agda} で層化してから持ち上げて得られる。すなわち、レベル `ℓ-suc ℓ`{.Agda} の命題で、レベル `ℓ`{.Agda} の反論不能な命題によって検査されるものである。二つの段階は逆の順序でも行える。先に持ち上げてからレベル `ℓ-suc ℓ`{.Agda} で層化すると `Ω♯ (ℓ-suc ℓ)`{.Agda} が得られ、その命題は自分と同じレベルの反論不能な命題によって検査される。自分のレベルでは零化命題 `A`{.Agda} は安定である。`¬ ¬ A`{.Agda} のもとでは、命題 `A`{.Agda} そのものが反論不能な仮定であり、そこから `A`{.Agda} が従うからである。逆に、安定な命題はすべて零化命題である。したがって `Ω♯ (ℓ-suc ℓ)`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} の安定な命題からなる。二つの段階の順序を記録するため、本文ではこれを Ω⁺♯ と書く。コードではそれは `Ω♯ (ℓ-suc ℓ)`{.Agda} である。

Ω⁺♯ のすべての命題は `Ω♯⁺ ℓ`{.Agda} にも属する。レベル `ℓ`{.Agda} の反論不能な命題は、持ち上げても反論不能なままだからである。

**補題** (`lowerNull`{.Agda}) レベル `ℓ-suc ℓ`{.Agda} の反論不能な命題に関して零化命題であるものは、レベル `ℓ`{.Agda} の反論不能な命題に関しても零化命題である。反論不能な `P : hProp ℓ`{.Agda} と `⟨ P ⟩`{.Agda} から `A`{.Agda} への写像が与えられたとき、`P`{.Agda} の持ち上げはレベル `ℓ-suc ℓ`{.Agda} で反論不能であり、`lower`{.Agda} と合成すれば持ち上げから `A`{.Agda} への写像が得られる。そこで `A`{.Agda} のレベル `ℓ-suc ℓ`{.Agda} での零化性が `A`{.Agda} を証明する。
<!--/-->

```agda
lowerNull : ∀ {ℓ ℓa} (A : hProp ℓa) → isNull (ℓ-suc ℓ) A → isNull ℓ A
lowerNull {ℓ} A nA P d f =
  nA (Lift {ℓ} {ℓ-suc ℓ} ⟨ P ⟩ , isOfHLevelLift 1 ⟨ P ⟩isProp) (λ k → d λ p → k (lift p)) λ q → f (lower q)
```

<!--en-->
**Construction** (`Ω⁺♯→Ω♯⁺`{.Agda}) The inclusion of Ω⁺♯ into `Ω♯⁺ ℓ`{.Agda} keeps the proposition and lowers the proof of its nullness with `lowerNull`{.Agda}.
<!--zh-->
**构造** (`Ω⁺♯→Ω♯⁺`{.Agda}) Ω⁺♯ 到 `Ω♯⁺ ℓ`{.Agda} 的包含映射保留命题本身，并用 `lowerNull`{.Agda} 降低其零化性的证明。
<!--ja-->
**構成** (`Ω⁺♯→Ω♯⁺`{.Agda}) Ω⁺♯ から `Ω♯⁺ ℓ`{.Agda} への包含写像は、命題そのものを保ち、その零化性の証明を `lowerNull`{.Agda} で下げる。
<!--/-->

```agda
Ω⁺♯→Ω♯⁺ : ∀ {ℓ} → Ω♯ (ℓ-suc ℓ) → Ω♯⁺ ℓ
Ω⁺♯→Ω♯⁺ (A , nA) = A , lowerNull A nA
```

<!--en-->
**Lemma** (`isEmbeddingΩ⁺♯→Ω♯⁺`{.Agda}) The inclusion is an embedding: Ω⁺♯ is a subtype of `Ω♯⁺ ℓ`{.Agda}. Two elements of Ω⁺♯ with the same image have the same proposition, and their proofs of nullness are equal because nullness is a proposition. Since `Ω♯⁺ ℓ`{.Agda} is a set, this injectivity already gives an embedding, by `injEmbedding`{.Agda}.
<!--zh-->
**引理** (`isEmbeddingΩ⁺♯→Ω♯⁺`{.Agda}) 包含映射是嵌入：Ω⁺♯ 是 `Ω♯⁺ ℓ`{.Agda} 的子类型。Ω⁺♯ 中像相同的两个元素有相同的命题，而它们的零化性证明相等，因为零化性是命题。由于 `Ω♯⁺ ℓ`{.Agda} 是集合，由 `injEmbedding`{.Agda}，这个单射性已经给出嵌入。
<!--ja-->
**補題** (`isEmbeddingΩ⁺♯→Ω♯⁺`{.Agda}) 包含写像は埋め込みである。すなわち Ω⁺♯ は `Ω♯⁺ ℓ`{.Agda} の部分型である。Ω⁺♯ の二つの元が同じ像をもてば同じ命題をもち、零化性は命題なので、それらの零化性の証明も等しい。`Ω♯⁺ ℓ`{.Agda} は集合なので、`injEmbedding`{.Agda} により、この単射性からすでに埋め込みが得られる。
<!--/-->

```agda
open import Cubical.Functions.Embedding using ( isEmbedding; injEmbedding )

isEmbeddingΩ⁺♯→Ω♯⁺ : ∀ {ℓ} → isEmbedding (Ω⁺♯→Ω♯⁺ {ℓ})
isEmbeddingΩ⁺♯→Ω♯⁺ {ℓ} = injEmbedding (isSetHProp♯ ℓ (ℓ-suc ℓ))
  λ p → Σ≡Prop (isPropIsNull (ℓ-suc ℓ)) (cong (λ A → A .fst) p)
```

<!--en-->
A small truth value can also be lifted into Ω⁺♯ directly.

**Construction** (`liftΩ♯`{.Agda}) The lift of a small truth value `Q`{.Agda} to level `ℓ-suc ℓ`{.Agda} is null at its own level. Under an irrefutable `P`{.Agda} with a map `f`{.Agda} into the lift, `Q`{.Agda} itself is irrefutable, since a refutation of `Q`{.Agda} composed with `f`{.Agda} refutes `P`{.Agda}; the nullness of `Q`{.Agda}, applied to `Q`{.Agda}, then proves `Q`{.Agda}.
<!--zh-->
小真值也可以直接抬升到 Ω⁺♯ 中。

**构造** (`liftΩ♯`{.Agda}) 小真值 `Q`{.Agda} 抬升到等级 `ℓ-suc ℓ`{.Agda} 后，在自身等级上是零化的。设 `P`{.Agda} 不可反驳，并有映到抬升的映射 `f`{.Agda}，则 `Q`{.Agda} 本身不可反驳，因为 `Q`{.Agda} 的反驳与 `f`{.Agda} 复合后就反驳了 `P`{.Agda}；于是把 `Q`{.Agda} 的零化性作用于 `Q`{.Agda} 便证明了 `Q`{.Agda}。
<!--ja-->
小さな真理値は、Ω⁺♯ へ直接持ち上げることもできる。

**構成** (`liftΩ♯`{.Agda}) 小さな真理値 `Q`{.Agda} をレベル `ℓ-suc ℓ`{.Agda} へ持ち上げたものは、自分のレベルで零化命題である。反論不能な `P`{.Agda} と持ち上げへの写像 `f`{.Agda} が与えられたとき、`Q`{.Agda} そのものが反論不能である。`Q`{.Agda} の反駁を `f`{.Agda} と合成すると `P`{.Agda} の反駁になるからである。そこで `Q`{.Agda} の零化性を `Q`{.Agda} に適用すれば `Q`{.Agda} が証明される。
<!--/-->

```agda
liftΩ♯ : ∀ {ℓ} → Ω♯ ℓ → Ω♯ (ℓ-suc ℓ)
liftΩ♯ {ℓ} (Q , n) = (Lift {ℓ} {ℓ-suc ℓ} ⟨ Q ⟩ , isOfHLevelLift 1 ⟨ Q ⟩isProp)
                   , λ P d f → lift (n Q (λ nq → d λ p → nq (lower (f p))) λ q → q)
```

<!--en-->
The lift `↑⁺`{.Agda} into `Ω♯⁺ ℓ`{.Agda} lifts the same proposition, so it is `liftΩ♯`{.Agda} followed by the inclusion `Ω⁺♯→Ω♯⁺`{.Agda}, up to the proof of nullness, which is a proposition. The lift from the small truth values to `Ω♯⁺ ℓ`{.Agda} thus passes through Ω⁺♯.
<!--zh-->
到 `Ω♯⁺ ℓ`{.Agda} 的抬升 `↑⁺`{.Agda} 抬升的是同一个命题，所以它就是 `liftΩ♯`{.Agda} 后接包含映射 `Ω⁺♯→Ω♯⁺`{.Agda}，至多相差零化性的证明，而后者是命题。于是从小真值到 `Ω♯⁺ ℓ`{.Agda} 的抬升经过 Ω⁺♯。
<!--ja-->
`Ω♯⁺ ℓ`{.Agda} への持ち上げ `↑⁺`{.Agda} は同じ命題を持ち上げるので、零化性の証明 (これは命題である) を除けば、`liftΩ♯`{.Agda} の後に包含写像 `Ω⁺♯→Ω♯⁺`{.Agda} を続けたものである。したがって小さな真理値から `Ω♯⁺ ℓ`{.Agda} への持ち上げは Ω⁺♯ を経由する。
<!--/-->

<!--en-->
## Resizing stable propositions

Copies can also be asked for the stable propositions one level up alone. The principle is null resizing with the irrefutable hypotheses moved up to the level of the propositions they test.

**Definition** (`StableResizing`{.Agda}) [Stable resizing]{.term-intro #stable-resizing} at level `ℓ`{.Agda} gives every stable proposition at level `ℓ-suc ℓ`{.Agda}, presented as a proposition null for the irrefutable propositions at its own level, an equivalent proposition at level `ℓ`{.Agda}.
<!--zh-->
## 稳定命题的降级

也可以只对高一级的稳定命题要求副本。这条原理就是零化命题降级，只是把不可反驳的假设升到它们所检验的命题所在的等级。

**定义** (`StableResizing`{.Agda}) 等级 `ℓ`{.Agda} 上的[稳定命题降级]{.term-intro #stable-resizing}为等级 `ℓ-suc ℓ`{.Agda} 上的每个稳定命题 (呈现为相对于自身等级的不可反驳命题为零化的命题) 提供等级 `ℓ`{.Agda} 上的一个等价命题。
<!--ja-->
## 安定な命題のリサイズ

一つ上のレベルの安定な命題だけに複製を求めることもできる。この原理は、反論不能な仮定を、それが検査する命題のレベルまで上げた零化命題リサイズである。

**定義** (`StableResizing`{.Agda}) レベル `ℓ`{.Agda} の[安定命題リサイズ]{.term-intro #stable-resizing}は、レベル `ℓ-suc ℓ`{.Agda} のすべての安定な命題 (自分のレベルの反論不能な命題に関する零化命題として提示されたもの) に、レベル `ℓ`{.Agda} の同値な命題を与える。
<!--/-->

```agda
StableResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
StableResizing ℓ = (A : hProp (ℓ-suc ℓ)) → isNull (ℓ-suc ℓ) A → hasSize ℓ A
```

<!--en-->
Ω⁺♯ lies inside `Ω♯⁺ ℓ`{.Agda}, so null resizing restricts to the stable propositions.

**Lemma** (`NullResizing→StableResizing`{.Agda}) Null resizing implies stable resizing: a stable proposition is resized as a null one, after `lowerNull`{.Agda} has lowered its nullness.
<!--zh-->
Ω⁺♯ 位于 `Ω♯⁺ ℓ`{.Agda} 之内，所以零化命题降级可以限制到稳定命题上。

**引理** (`NullResizing→StableResizing`{.Agda}) 零化命题降级蕴涵稳定命题降级：先用 `lowerNull`{.Agda} 降低稳定命题的零化性，再把它当作零化命题来降级。
<!--ja-->
Ω⁺♯ は `Ω♯⁺ ℓ`{.Agda} の中にあるので、零化命題リサイズは安定な命題に制限できる。

**補題** (`NullResizing→StableResizing`{.Agda}) 零化命題リサイズは安定命題リサイズを含意する。`lowerNull`{.Agda} で零化性を下げたうえで、安定な命題を零化命題としてリサイズすればよい。
<!--/-->

```agda
NullResizing→StableResizing : ∀ {ℓ} → NullResizing ℓ → StableResizing ℓ
NullResizing→StableResizing nr A nA = nr A (lowerNull A nA)
```

<!--en-->
Stable resizing has the same kind of characterization as null resizing, now through the lift `liftΩ♯`{.Agda}.

**Lemma** (`StableResizing→isEquivLiftΩ♯`{.Agda}) Under stable resizing, `liftΩ♯`{.Agda} is an equivalence. Its inverse `down`{.Agda} sends a stable proposition `A`{.Agda} to its small copy `sr A nA .fst`{.Agda}. The copy is null at level `ℓ`{.Agda}: `lowerNull`{.Agda} moves the nullness of `A`{.Agda} down to level `ℓ`{.Agda}, and it passes along the equivalence.
<!--zh-->
稳定命题降级有与零化命题降级同样的刻画，只是现在经由抬升 `liftΩ♯`{.Agda}。

**引理** (`StableResizing→isEquivLiftΩ♯`{.Agda}) 在稳定命题降级之下，`liftΩ♯`{.Agda} 是等价。它的逆 `down`{.Agda} 把稳定命题 `A`{.Agda} 送到它的小副本 `sr A nA .fst`{.Agda}。这个副本在等级 `ℓ`{.Agda} 上是零化的：`lowerNull`{.Agda} 把 `A`{.Agda} 的零化性降到等级 `ℓ`{.Agda}，零化性再沿等价传递。
<!--ja-->
安定命題リサイズにも零化命題リサイズと同じ種類の特徴づけがある。今度は持ち上げ `liftΩ♯`{.Agda} を通す。

**補題** (`StableResizing→isEquivLiftΩ♯`{.Agda}) 安定命題リサイズのもとでは、`liftΩ♯`{.Agda} は同値である。その逆 `down`{.Agda} は安定な命題 `A`{.Agda} をその小さな複製 `sr A nA .fst`{.Agda} に送る。この複製はレベル `ℓ`{.Agda} で零化命題である。`lowerNull`{.Agda} が `A`{.Agda} の零化性をレベル `ℓ`{.Agda} へ下げ、それが同値に沿って移る。
<!--/-->

```agda
StableResizing→isEquivLiftΩ♯ : ∀ {ℓ} → StableResizing ℓ → isEquiv (liftΩ♯ {ℓ})
StableResizing→isEquivLiftΩ♯ {ℓ} sr = isoToEquiv (iso liftΩ♯ down up-down down-up) .snd
  where
```

<!--en-->
The map `down`{.Agda} again pairs the small copy with its nullness, here lowered first by `lowerNull`{.Agda}.
<!--zh-->
映射 `down`{.Agda} 同样把小副本与它的零化性配成一对，只是这里先用 `lowerNull`{.Agda} 降低零化性。
<!--ja-->
写像 `down`{.Agda} もやはり小さな複製とその零化性を対にする。ここでは先に `lowerNull`{.Agda} で零化性を下げる。
<!--/-->

```agda
  down : Ω♯ (ℓ-suc ℓ) → Ω♯ ℓ
  down (A , nA) = sr A nA .fst
                , λ P d f → equivFun (sr A nA .snd) (lowerNull A nA P d λ p → invEq (sr A nA .snd) (f p))
```

<!--en-->
The two round trips are logical equivalences read off the equivalence supplied by `sr`{.Agda} and the maps `lift`{.Agda} and `lower`{.Agda}, as for `↑⁺`{.Agda}; `Ω♯≡`{.Agda}, at level `ℓ-suc ℓ`{.Agda} and at level `ℓ`{.Agda}, turns them into paths.
<!--zh-->
两条往返是逻辑等价，与 `↑⁺`{.Agda} 的情形一样，由 `sr`{.Agda} 提供的等价以及映射 `lift`{.Agda} 与 `lower`{.Agda} 读出；分别在等级 `ℓ-suc ℓ`{.Agda} 与等级 `ℓ`{.Agda} 上的 `Ω♯≡`{.Agda} 把它们变成路径。
<!--ja-->
二つの往復は論理的同値であり、`↑⁺`{.Agda} の場合と同じく、`sr`{.Agda} の与える同値と写像 `lift`{.Agda}、`lower`{.Agda} から読み取れる。レベル `ℓ-suc ℓ`{.Agda} とレベル `ℓ`{.Agda} での `Ω♯≡`{.Agda} がそれらをパスに変える。
<!--/-->

```agda
  up-down : (P : Ω♯ (ℓ-suc ℓ)) → liftΩ♯ (down P) ≡ P
  up-down (A , nA) = Ω♯≡ {ℓ-suc ℓ} (λ q → invEq (sr A nA .snd) (lower q)) (λ a → lift (equivFun (sr A nA .snd) a))
  down-up : (T : Ω♯ ℓ) → down (liftΩ♯ T) ≡ T
  down-up T = Ω♯≡ (λ q → lower (invEq (sr (liftΩ♯ T .fst) (liftΩ♯ T .snd) .snd) q))
                  (λ q → equivFun (sr (liftΩ♯ T .fst) (liftΩ♯ T .snd) .snd) (lift q))
```

<!--en-->
**Lemma** (`isEquivLiftΩ♯→StableResizing`{.Agda}) Conversely, if `liftΩ♯`{.Agda} is an equivalence, stable resizing holds, by the argument of `isEquiv↑⁺→NullResizing`{.Agda}: the preimage of a stable proposition `A`{.Agda} is a small truth value whose proposition is a copy of `A`{.Agda}.
<!--zh-->
**引理** (`isEquivLiftΩ♯→StableResizing`{.Agda}) 反过来，若 `liftΩ♯`{.Agda} 是等价，则稳定命题降级成立，论证与 `isEquiv↑⁺→NullResizing`{.Agda} 相同：稳定命题 `A`{.Agda} 的原像是一个小真值，它的命题就是 `A`{.Agda} 的副本。
<!--ja-->
**補題** (`isEquivLiftΩ♯→StableResizing`{.Agda}) 逆に、`liftΩ♯`{.Agda} が同値であれば、`isEquiv↑⁺→NullResizing`{.Agda} と同じ議論によって安定命題リサイズが成り立つ。安定な命題 `A`{.Agda} の逆像は小さな真理値であり、その命題が `A`{.Agda} の複製である。
<!--/-->

```agda
isEquivLiftΩ♯→StableResizing : ∀ {ℓ} → isEquiv (liftΩ♯ {ℓ}) → StableResizing ℓ
isEquivLiftΩ♯→StableResizing {ℓ} h A nA = T .fst , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ T .fst ⟩isProp
    (λ a → lower (subst ⟨_⟩♯ (sym p) a)) (λ t → subst ⟨_⟩♯ p (lift t))
  where
```

<!--en-->
As before, `T`{.Agda} is the preimage and `p`{.Agda} the path given by `secEq`{.Agda}.
<!--zh-->
与前面一样，`T`{.Agda} 是原像，`p`{.Agda} 是 `secEq`{.Agda} 给出的路径。
<!--ja-->
前と同じく、`T`{.Agda} は逆像、`p`{.Agda} は `secEq`{.Agda} の与えるパスである。
<!--/-->

```agda
  T : Ω♯ ℓ
  T = invEq (liftΩ♯ , h) (A , nA)
  p : liftΩ♯ T ≡ (A , nA)
  p = secEq (liftΩ♯ , h) (A , nA)
```

<!--en-->
**Corollary** (`StableResizing↔isEquivLiftΩ♯`{.Agda}) Stable resizing holds exactly when the lift `liftΩ♯`{.Agda} from the small truth values to Ω⁺♯ is an equivalence.
<!--zh-->
**推论** (`StableResizing↔isEquivLiftΩ♯`{.Agda}) 稳定命题降级成立，恰好当从小真值到 Ω⁺♯ 的抬升 `liftΩ♯`{.Agda} 是等价。
<!--ja-->
**系** (`StableResizing↔isEquivLiftΩ♯`{.Agda}) 安定命題リサイズが成り立つのは、小さな真理値から Ω⁺♯ への持ち上げ `liftΩ♯`{.Agda} が同値であるときであり、そのときに限る。
<!--/-->

```agda
StableResizing↔isEquivLiftΩ♯ : ∀ {ℓ} → (StableResizing ℓ → isEquiv (liftΩ♯ {ℓ})) × (isEquiv (liftΩ♯ {ℓ}) → StableResizing ℓ)
StableResizing↔isEquivLiftΩ♯ = StableResizing→isEquivLiftΩ♯ , isEquivLiftΩ♯→StableResizing
```


<!--en-->
## Resizing the small truth values

The second question asks for a size, not for copies: a type at level `ℓ`{.Agda} that presents all small truth values at once.

**Definition** (`Ω♯Resizing`{.Agda}) [Ω♯-resizing]{.term-intro #omega-not-not-resizing} is the statement `Ω♯Resizing ℓ`{.Agda} that the small truth values `Ω♯ ℓ`{.Agda} form an essentially small type.
<!--zh-->
## 小真值的降级

第二个问题要求的是尺寸，而不是副本：等级 `ℓ`{.Agda} 上的一个类型，一次呈现所有小真值。

**定义** (`Ω♯Resizing`{.Agda}) [Ω♯ 降级]{.term-intro #omega-not-not-resizing}是小真值 `Ω♯ ℓ`{.Agda} 构成本质上小的类型这一陈述 `Ω♯Resizing ℓ`{.Agda}。
<!--ja-->
## 小さな真理値のリサイズ

第二の問いが求めるのは複製ではなく大きさである。すべての小さな真理値を一度に提示する、レベル `ℓ`{.Agda} の型である。

**定義** (`Ω♯Resizing`{.Agda}) [Ω♯ リサイズ]{.term-intro #omega-not-not-resizing}とは、小さな真理値 `Ω♯ ℓ`{.Agda} が本質的に小さな型をなすという主張 `Ω♯Resizing ℓ`{.Agda} である。
<!--/-->

```agda
Ω♯Resizing : (ℓ : Level) → Type (ℓ-suc ℓ)
Ω♯Resizing ℓ = isEssSmall (Ω♯ ℓ)
```

<!--en-->
The small truth values are the stable propositions at level `ℓ`{.Agda}, and the preceding chapter identified them with the sheafified Booleans. So Ω♯-resizing says that the sheafified Booleans are small; de Jong and Escardó call it Ω¬¬-resizing. The statement is itself a null proposition: if a small copy of `Ω♯ ℓ`{.Agda} exists under every proof of an irrefutable proposition, gluing those copies gives one outright. Its internal form therefore says nothing less than the external one.

The two answers ask for different data. In the figure, null resizing `nr`{.Agda} sends each truth value $(P_i, n_i)$ of $\Omega_{\sharp}{}^{+}\,\ell$, a proposition with its proof of nullness, to a small proposition $Q_i$ and an equivalence $e_i$; Ω♯-resizing gives one type $\Omega$ at level $\ell$ and one equivalence $e$, under which each small truth value $T_i$ has a code $c_i$.
<!--zh-->
小真值就是等级 `ℓ`{.Agda} 上的稳定命题，上一章把它们等同于层化的布尔值。所以 Ω♯ 降级说的是层化的布尔值是小的；de Jong 与 Escardó 称之为 Ω¬¬ 降级。这个陈述本身是零化命题：如果在某个不可反驳命题的每个证明之下，`Ω♯ ℓ`{.Agda} 都有小副本，那么把这些副本粘合起来就直接得到一个。因此它的内部形式说的并不比外部形式少。

两个回答要求的是不同的数据。图中的零化命题降级 `nr`{.Agda} 把 $\Omega_{\sharp}{}^{+}\,\ell$ 的每个真值 $(P_i, n_i)$ (一个命题连同它的零化性证明) 送到小命题 $Q_i$ 与等价 $e_i$；Ω♯ 降级则给出等级 $\ell$ 上的一个类型 $\Omega$ 与一个等价 $e$，在它之下每个小真值 $T_i$ 都有编码 $c_i$。
<!--ja-->
小さな真理値はレベル `ℓ`{.Agda} の安定な命題であり、前章ではそれを層化したブール値と同一視した。したがって Ω♯ リサイズは、層化したブール値が小さいことを述べる。de Jong と Escardó はこれを Ω¬¬ リサイズと呼ぶ。この主張はそれ自体が零化命題である。反論不能な命題のどの証明のもとでも `Ω♯ ℓ`{.Agda} に小さな複製があるなら、それらを貼り合わせると直接一つ得られる。したがってその内部の形は外部の形より少ないことを述べてはいない。

二つの答えは異なるデータを求める。図中の零化命題リサイズ `nr`{.Agda} は、$\Omega_{\sharp}{}^{+}\,\ell$ の各真理値 $(P_i, n_i)$、すなわち命題とその零化性の証明を、小さな命題 $Q_i$ と同値 $e_i$ に送る。Ω♯ リサイズは、レベル $\ell$ の一つの型 $\Omega$ と一つの同値 $e$ を与え、そのもとで各小さな真理値 $T_i$ は符号 $c_i$ をもつ。
<!--/-->

<figure class="book-diagram type-comparison resizing-comparison" id="fig-pointwise-and-size" aria-describedby="fig-pointwise-and-size-caption">
<section class="diagram-panel resizing-case">
<!--en-->
<p class="type-comparison-title"><strong>null resizing</strong></p>
<!--zh-->
<p class="type-comparison-title"><strong>零化命题降级</strong></p>
<!--ja-->
<p class="type-comparison-title"><strong>零化命題リサイズ</strong></p>
<!--/-->
<!--en-->
<p class="resizing-note">Null resizing replaces each null proposition by a type-equivalent copy one universe level down.</p>
<!--zh-->
<p class="resizing-note">零化命题降级为每个零化命题在低一个宇宙等级中选取一个类型等价的副本。</p>
<!--ja-->
<p class="resizing-note">零化命題リサイズは、各零化命題を一つ下の宇宙レベルにある型同値な複製で置き換える。</p>
<!--/-->

$$\mathit{nr} : \operatorname{NullResizing}\,\ell$$

<div class="resizing-scene">
<div class="resizing-label">

$$(P_i,n_i) : \Omega_{\sharp}{}^{+}\,\ell$$

</div>
<div></div>
<div class="resizing-label">

$$Q_i : \operatorname{hProp}\,\ell$$

</div>
<div class="diagram-space resizing-type">

$$\langle P_1\rangle$$

</div>
<div class="resizing-bridge">

$$\overset{e_1}{\simeq}$$

</div>
<div class="diagram-space resizing-type">

$$\langle Q_1\rangle$$

</div>
<div class="diagram-space resizing-type">

$$\langle P_2\rangle$$

</div>
<div class="resizing-bridge">

$$\overset{e_2}{\simeq}$$

</div>
<div class="diagram-space resizing-type">

$$\langle Q_2\rangle$$

</div>
<div class="resizing-label">

$$\vdots$$

</div>
<div></div>
<div class="resizing-label">

$$\vdots$$

</div>
</div>

$$\mathit{nr}\,P_i\,n_i = (Q_i,e_i)$$

</section>
<section class="diagram-panel resizing-case">
<!--en-->
<p class="type-comparison-title"><strong>Ω♯-resizing</strong></p>
<!--zh-->
<p class="type-comparison-title"><strong>Ω♯ 降级</strong></p>
<!--ja-->
<p class="type-comparison-title"><strong>Ω♯ リサイズ</strong></p>
<!--/-->
<!--en-->
<p class="resizing-note">Ω♯-resizing presents the whole type of small truth values by a type one universe level down.</p>
<!--zh-->
<p class="resizing-note">Ω♯ 降级用低一个宇宙等级中的一个类型呈现小真值的整个类型。</p>
<!--ja-->
<p class="resizing-note">Ω♯ リサイズは、小さな真理値の型全体を一つ下の宇宙レベルの型で提示する。</p>
<!--/-->

$$(\Omega,e) : \Omega_{\sharp}\operatorname{Resizing}\,\ell$$

<div class="resizing-scene resizing-whole">
<div class="diagram-space resizing-universe">

$$\Omega_{\sharp}\,\ell$$

<div class="resizing-points">
<div class="resizing-point">

$$T_1$$

</div>
<div class="resizing-point">

$$T_2$$

</div>
<div class="resizing-point">

$$\cdots$$

</div>
</div>
</div>
<div class="resizing-bridge">

$$\overset{e}{\simeq}$$

</div>
<div class="diagram-space resizing-universe">

$$\Omega : \operatorname{Type}_{\ell}$$

<div class="resizing-points">
<div class="resizing-point">

$$c_1$$

</div>
<div class="resizing-point">

$$c_2$$

</div>
<div class="resizing-point">

$$\cdots$$

</div>
</div>
</div>
</div>

$$c_i = \operatorname{invEq}\,e\,T_i : \Omega$$

</section>
<figcaption id="fig-pointwise-and-size-caption">
<!--en-->
Copying each null proposition and presenting the whole type of small truth values ask for different data
<!--zh-->
逐个复制零化命题与呈现小真值的整个类型，要求的是不同的数据
<!--ja-->
零化命題を一つずつ複製することと小さな真理値の型全体を提示することは、異なるデータを要求する
<!--/-->
</figcaption>
</figure>

<!--en-->
## Small codes for small truth values

A construction that has to stay at level `ℓ`{.Agda} cannot range over `Ω♯ ℓ`{.Agda}, which lies at level `ℓ-suc ℓ`{.Agda}. Ω♯-resizing gives the small truth values a copy `Ω`{.Agda} at level `ℓ`{.Agda}, so a truth value can be replaced by its code. The module below fixes an instance `Ω♯r`{.Agda} and states the encoding and its basic laws once.
<!--zh-->
## 小真值的小编码

必须停留在等级 `ℓ`{.Agda} 的构造不能遍及位于等级 `ℓ-suc ℓ`{.Agda} 的 `Ω♯ ℓ`{.Agda}。Ω♯ 降级为小真值提供等级 `ℓ`{.Agda} 上的副本 `Ω`{.Agda}，于是真值可以换成它的编码。下面的模块固定一个实例 `Ω♯r`{.Agda}，把编码及其基本规律一次性陈述清楚。
<!--ja-->
## 小さな真理値の小さな符号

レベル `ℓ`{.Agda} にとどまらなければならない構成は、レベル `ℓ-suc ℓ`{.Agda} にある `Ω♯ ℓ`{.Agda} を範囲にとれない。Ω♯ リサイズは小さな真理値にレベル `ℓ`{.Agda} の複製 `Ω`{.Agda} を与えるので、真理値をその符号で置き換えられる。次のモジュールは実例 `Ω♯r`{.Agda} を固定し、符号化とその基本法則を一度だけ述べる。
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
  isSetΩ = isOfHLevelRespectEquiv 2 (invEquiv (Ω♯r .snd)) (isSetHProp♯ ℓ ℓ)
```

</div>
</details>

<!--en-->
## Two atoms outside the sheaf

Null resizing, stable resizing and Ω♯-resizing speak only about null propositions. To see what lies outside the sheaf, we take an arbitrary proposition apart.

### The inner part and the outer part of a proposition

How far is an arbitrary proposition from a null one? It splits into a part inside the sheaf and a part outside it. For `A : hProp ℓ`{.Agda}, the double negation `¬ ¬ A`{.Agda} is null, since every negation is (`null¬`{.Agda}); we call it the *inner part* of `A`{.Agda}. The rest is the implication `(¬ ¬ A) ⇒ A`{.Agda}, which says that the inner part already suffices for `A`{.Agda}; we call it the *outer part* of `A`{.Agda}.

**Lemma** (`split`{.Agda}) Every proposition is equivalent to the conjunction of its inner part and its outer part. Both sides are propositions, so maps in the two directions give the equivalence (`propBiimpl→Equiv`{.Agda}). A proof `a`{.Agda} gives the double negation `λ na → na a`{.Agda} and the constant implication `λ _ → a`{.Agda}; conversely, the implication applied to the double negation returns a proof of `A`{.Agda}.
<!--zh-->
## 层外的两个原子

零化命题降级、稳定命题降级与 Ω♯ 降级只谈论零化命题。为了看清[层]{.term-ref #sheaf}之外有什么，我们把任意命题拆开。

### 命题的层内部分与层外部分

任意一个命题离零化命题有多远？它可以拆成层内的部分和层外的部分。对 `A : hProp ℓ`{.Agda}，双重否定 `¬ ¬ A`{.Agda} 是零化命题，因为每个否定都是零化命题 (`null¬`{.Agda})；我们称它为 `A`{.Agda} 的*层内部分*。其余的是蕴涵 `(¬ ¬ A) ⇒ A`{.Agda}，它说层内部分已足以推出 `A`{.Agda}；我们称它为 `A`{.Agda} 的*层外部分*。

**引理** (`split`{.Agda}) 每个命题都等价于它的层内部分与层外部分的合取。两边都是命题，所以两个方向的映射就给出等价 (`propBiimpl→Equiv`{.Agda})。证明 `a`{.Agda} 给出双重否定 `λ na → na a`{.Agda} 与常值蕴涵 `λ _ → a`{.Agda}；反过来，把蕴涵作用于双重否定，就得到 `A`{.Agda} 的证明。
<!--ja-->
## 層の外の二つの原子

零化命題リサイズ、安定命題リサイズ、Ω♯ リサイズは零化命題についてだけ語る。層の外に何があるかを見るため、任意の命題を分解する。

### 命題の層内部分と層外部分

任意の命題は、零化命題からどれほど離れているか。命題は層の内側の部分と外側の部分に分かれる。`A : hProp ℓ`{.Agda} について、二重否定 `¬ ¬ A`{.Agda} は零化命題である。否定はすべて零化命題だからである (`null¬`{.Agda})。これを `A`{.Agda} の*層内部分*と呼ぶ。残りは含意 `(¬ ¬ A) ⇒ A`{.Agda} であり、層内部分だけで `A`{.Agda} に足りることを述べる。これを `A`{.Agda} の*層外部分*と呼ぶ。

**補題** (`split`{.Agda}) すべての命題は、その層内部分と層外部分の連言と同値である。両辺は命題なので、二つの向きの写像が同値を与える (`propBiimpl→Equiv`{.Agda})。証明 `a`{.Agda} は二重否定 `λ na → na a`{.Agda} と定値の含意 `λ _ → a`{.Agda} を与える。逆に、含意を二重否定に適用すれば `A`{.Agda} の証明が得られる。
<!--/-->

```agda
split : ∀ {ℓ} (A : hProp ℓ) → ⟨ A ⟩ ≃ (⟨ ¬ ¬ A ⟩ × ⟨ (¬ ¬ A) ⇒ A ⟩)
split A = propBiimpl→Equiv ⟨ A ⟩isProp (isProp× ⟨ ¬ ¬ A ⟩isProp ⟨ (¬ ¬ A) ⇒ A ⟩isProp)
  (λ a → (λ na → na a) , (λ _ → a)) (λ u → u .snd (u .fst))
```

<!--en-->
**Lemma** (`irrefutableOuter`{.Agda}) The outer part of every proposition is irrefutable. Let a refutation `k`{.Agda} of the implication be given. A proof `a`{.Agda} of `A`{.Agda} would give the constant implication `λ _ → a`{.Agda}, which `k`{.Agda} refutes, so `A`{.Agda} is refuted. Then the double negation of `A`{.Agda} is absurd, the implication holds vacuously, and `k`{.Agda} refutes it: a contradiction.
<!--zh-->
**引理** (`irrefutableOuter`{.Agda}) 每个命题的层外部分都是不可反驳的。给定这个蕴涵的反驳 `k`{.Agda}。`A`{.Agda} 的证明 `a`{.Agda} 会给出常值蕴涵 `λ _ → a`{.Agda}，而它被 `k`{.Agda} 反驳，所以 `A`{.Agda} 被反驳。于是 `A`{.Agda} 的双重否定是荒谬的，蕴涵空洞地成立，又被 `k`{.Agda} 反驳：矛盾。
<!--ja-->
**補題** (`irrefutableOuter`{.Agda}) どの命題の層外部分も反論不能である。含意の反駁 `k`{.Agda} が与えられたとする。`A`{.Agda} の証明 `a`{.Agda} があれば定値の含意 `λ _ → a`{.Agda} が得られるが、それは `k`{.Agda} によって反駁されるので、`A`{.Agda} は反駁される。すると `A`{.Agda} の二重否定は矛盾し、含意は空虚に成り立ち、それを `k`{.Agda} が反駁する。これは矛盾である。
<!--/-->

```agda
irrefutableOuter : ∀ {ℓ} (A : hProp ℓ) → isIrrefutable ((¬ ¬ A) ⇒ A)
irrefutableOuter A k = k λ nna → ⊥₀-rec (nna λ a → k λ _ → a)
```

<!--en-->
The inner part carries everything that the logic of null propositions can see. The outer part is invisible to that logic: a null goal that follows from an irrefutable proposition holds outright. The two kinds meet only at truth, since a proposition that is both null and irrefutable is simply true. Collected over one level, the outer parts form a type.

**Definition** (`Ω♭`{.Agda}) The outer parts at level `ℓ`{.Agda} form the type `Ω♭ ℓ`{.Agda}, which pairs a proposition with a proof that it is irrefutable. Every outer part is irrefutable (`irrefutableOuter`{.Agda}), and an irrefutable proposition is its own outer part, because its double negation already holds. Likewise the small truth values `Ω♯ ℓ`{.Agda} are exactly the inner parts: every inner part is null, and a null proposition is its own inner part. The flat sign pairs with the sharp sign of the sheaf: `Ω♯ ℓ`{.Agda} collects what the sheaf can see, and `Ω♭ ℓ`{.Agda} collects what it cannot tell from truth. This ♭ is not the flat modality of cohesive type theory.
<!--zh-->
层内部分承载了零化命题的逻辑所能看见的一切。层外部分对这一逻辑是不可见的：从不可反驳命题推出的零化目标直接成立。两类命题只在真处相遇，因为既零化又不可反驳的命题就是真的。在一个等级上把层外部分收集起来，就得到一个类型。

**定义** (`Ω♭`{.Agda}) 等级 `ℓ`{.Agda} 上的层外部分构成类型 `Ω♭ ℓ`{.Agda}，它把一个命题与「它不可反驳」的证明配成一对。每个层外部分都是不可反驳的 (`irrefutableOuter`{.Agda})；反过来，不可反驳命题的双重否定已经成立，所以它就是它自己的层外部分。同样，小真值 `Ω♯ ℓ`{.Agda} 恰好就是层内部分：每个层内部分都是零化命题，而零化命题就是它自己的层内部分。降号 ♭ 与层的升号 ♯ 成对：`Ω♯ ℓ`{.Agda} 收集层能看见的真值，`Ω♭ ℓ`{.Agda} 收集层无法与真区分的命题。这里的 ♭ 不是内聚类型论中的 flat 模态。
<!--ja-->
層内部分は、零化命題の論理から見えるものをすべて担う。層外部分はその論理からは見えない。反論不能な命題から導かれる零化命題のゴールは、そのまま成り立つからである。二種類の命題は真においてのみ出会う。零化的で反論不能な命題は単に真だからである。一つのレベルで層外部分を集めると、一つの型が得られる。

**定義** (`Ω♭`{.Agda}) レベル `ℓ`{.Agda} の層外部分は型 `Ω♭ ℓ`{.Agda} をなす。これは命題と、それが反論不能であることの証明を対にする。層外部分はすべて反論不能であり (`irrefutableOuter`{.Agda})、逆に反論不能な命題はその二重否定がすでに成り立つので、それ自身の層外部分である。同様に、小さな真理値 `Ω♯ ℓ`{.Agda} はちょうど層内部分である。層内部分はすべて零化命題であり、零化命題はそれ自身の層内部分だからである。フラット ♭ は層のシャープ ♯ と対をなす。`Ω♯ ℓ`{.Agda} は層から見える真理値を集め、`Ω♭ ℓ`{.Agda} は層が真と区別できない命題を集める。この ♭ は凝集型理論の flat モダリティではない。
<!--/-->

```agda
Ω♭ : (ℓ : Level) → Type (ℓ-suc ℓ)
Ω♭ ℓ = Σ[ Q ∶ hProp ℓ ] isIrrefutable Q
```

<!--en-->
The splitting of one proposition extends to the whole universe `hProp ℓ`{.Agda}. Group the propositions by their inner part, a small truth value `R : Ω♯ ℓ`{.Agda}. Within the group of `R`{.Agda}, a proposition is determined by what it says under a proof of `R`{.Agda}, and there it is irrefutable. The proof is staged in a private module that fixes the level.
<!--zh-->
单个命题的拆分可以推广到整个命题宇宙 `hProp ℓ`{.Agda}。按层内部分把命题分组，层内部分是一个小真值 `R : Ω♯ ℓ`{.Agda}。在 `R`{.Agda} 这一组中，命题由它在 `R`{.Agda} 的证明之下所说的内容决定，而在那里它是不可反驳的。证明放在一个固定等级的私有模块中。
<!--ja-->
一つの命題の分解は、命題宇宙 `hProp ℓ`{.Agda} 全体へ広がる。命題をその層内部分、すなわち小さな真理値 `R : Ω♯ ℓ`{.Agda} によって分類する。`R`{.Agda} の組の中では、命題は `R`{.Agda} の証明のもとで述べる内容によって決まり、そこでは反論不能である。証明はレベルを固定した私的なモジュールの中で段階的に進める。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module Decomposition {ℓ : Level} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`innerPart`{.Agda} `Fibre`{.Agda})

- `innerPart`{.Agda} sends a proposition to its inner part, as a small truth value.
- `Fibre`{.Agda} sends a small truth value `R`{.Agda} to the type of propositions whose inner part is `R`{.Agda}.
<!--zh-->
**构造** (`innerPart`{.Agda} `Fibre`{.Agda})

- `innerPart`{.Agda} 把命题送到它的层内部分，作为小真值。
- `Fibre`{.Agda} 把小真值 `R`{.Agda} 送到层内部分为 `R`{.Agda} 的命题所成的类型。
<!--ja-->
**構成** (`innerPart`{.Agda} `Fibre`{.Agda})

- `innerPart`{.Agda} は命題をその層内部分に、小さな真理値として送る。
- `Fibre`{.Agda} は小さな真理値 `R`{.Agda} を、層内部分が `R`{.Agda} である命題の型に送る。
<!--/-->

```agda
  innerPart : hProp ℓ → Ω♯ ℓ
  innerPart Q = (¬ ¬ Q) , null¬ ℓ (¬ Q)

  Fibre : Ω♯ ℓ → Type (ℓ-suc ℓ)
  Fibre R = Σ[ Q ∶ hProp ℓ ] (innerPart Q ≡ R)
```

<!--en-->
**Lemma** (`byFibres`{.Agda}) The propositions are the pairs of a small truth value and an element of its fibre. A proposition `Q`{.Agda} goes to its own inner part, with `Q`{.Agda} and `refl`{.Agda}; a pair goes to its proposition. Going from a proposition to a pair and back is `refl`{.Agda}.
<!--zh-->
**引理** (`byFibres`{.Agda}) 命题就是「小真值与其纤维中的元素」所成的序对。命题 `Q`{.Agda} 被送到它自己的层内部分，附上 `Q`{.Agda} 与 `refl`{.Agda}；序对被送到其中的命题。从命题到序对再回来，就是 `refl`{.Agda}。
<!--ja-->
**補題** (`byFibres`{.Agda}) 命題とは、小さな真理値とそのファイバーの元の対にほかならない。命題 `Q`{.Agda} は、`Q`{.Agda} と `refl`{.Agda} を伴って自分の層内部分へ送られ、対はその命題へ送られる。命題から対へ行って戻る往復は `refl`{.Agda} である。
<!--/-->

```agda
  open import Cubical.Data.Sigma using ( ΣPathP )
  open import Cubical.Foundations.Prelude using ( isProp→PathP )

  byFibres : hProp ℓ ≃ (Σ[ R ∶ Ω♯ ℓ ] Fibre R)
  byFibres = isoToEquiv (iso (λ Q → innerPart Q , Q , refl) (λ u → u .snd .fst) back (λ _ → refl))
    where
```

<!--en-->
In the other round trip, the pair `(R , Q , p)`{.Agda} is reached from `(innerPart Q , Q , refl)`{.Agda} along `p`{.Agda} in the first component. The path component needs no work: `Ω♯ ℓ`{.Agda} is a set, so its paths form propositions, and `isProp→PathP`{.Agda} connects `refl`{.Agda} to `p`{.Agda} over the moving endpoint.
<!--zh-->
在另一条往返中，序对 `(R , Q , p)`{.Agda} 是从 `(innerPart Q , Q , refl)`{.Agda} 出发，在第一分量上沿 `p`{.Agda} 到达的。路径分量无需处理：`Ω♯ ℓ`{.Agda} 是集合，所以它的路径构成命题，`isProp→PathP`{.Agda} 在移动的端点之上把 `refl`{.Agda} 与 `p`{.Agda} 连接起来。
<!--ja-->
もう一方の往復では、対 `(R , Q , p)`{.Agda} には `(innerPart Q , Q , refl)`{.Agda} から第一成分の `p`{.Agda} に沿って到達する。パスの成分には手間がかからない。`Ω♯ ℓ`{.Agda} は集合なのでそのパスは命題をなし、`isProp→PathP`{.Agda} が動く端点の上で `refl`{.Agda} と `p`{.Agda} をつなぐ。
<!--/-->

```agda
    back : (u : Σ[ R ∶ Ω♯ ℓ ] Fibre R) → (innerPart (u .snd .fst) , u .snd .fst , refl) ≡ u
    back (R , Q , p) = ΣPathP (p , ΣPathP (refl , isProp→PathP (λ i → isSetHProp♯ ℓ ℓ (innerPart Q) (p i)) refl p))
```

<!--en-->
**Lemma** (`fibre≃`{.Agda}) The fibre of `R`{.Agda} is equivalent to the families of outer parts over `⟨ R ⟩♯`{.Agda}.
<!--zh-->
**引理** (`fibre≃`{.Agda}) `R`{.Agda} 的纤维等价于 `⟨ R ⟩♯`{.Agda} 上的层外部分族。
<!--ja-->
**補題** (`fibre≃`{.Agda}) `R`{.Agda} のファイバーは、`⟨ R ⟩♯`{.Agda} 上の層外部分の族と同値である。
<!--/-->

```agda
  fibre≃ : (R : Ω♯ ℓ) → Fibre R ≃ (⟨ R ⟩♯ → Ω♭ ℓ)
```

<!--en-->
**Proof** The equivalence comes from an isomorphism with the maps `to`{.Agda} and `from`{.Agda}. A proposition `Q`{.Agda} with `p : innerPart Q ≡ R`{.Agda} gives, under each proof `r`{.Agda} of `R`{.Agda}, the proposition `Q`{.Agda} itself. It is irrefutable, because `r`{.Agda}, carried back along `p`{.Agda}, is a proof of `¬ ¬ Q`{.Agda}.
<!--zh-->
**证明** 这个等价来自一个同构，其两个映射是 `to`{.Agda} 与 `from`{.Agda}。带有 `p : innerPart Q ≡ R`{.Agda} 的命题 `Q`{.Agda}，在 `R`{.Agda} 的每个证明 `r`{.Agda} 之下给出命题 `Q`{.Agda} 本身。它是不可反驳的，因为把 `r`{.Agda} 沿 `p`{.Agda} 搬运回去，就是 `¬ ¬ Q`{.Agda} 的证明。
<!--ja-->
**証明** この同値は、写像 `to`{.Agda} と `from`{.Agda} からなる同型から得られる。`p : innerPart Q ≡ R`{.Agda} をもつ命題 `Q`{.Agda} は、`R`{.Agda} の各証明 `r`{.Agda} のもとで命題 `Q`{.Agda} そのものを与える。それは反論不能である。`r`{.Agda} を `p`{.Agda} に沿って逆向きに運ぶと、`¬ ¬ Q`{.Agda} の証明になるからである。
<!--/-->

```agda
  fibre≃ R = isoToEquiv (iso to from to-from from-to)
    where
    to : Fibre R → ⟨ R ⟩♯ → Ω♭ ℓ
    to (Q , p) r = Q , subst ⟨_⟩♯ (sym p) r
```

<!--en-->
Conversely, a family `f`{.Agda} of irrefutable propositions gathers into one proposition `gather f`{.Agda}: a proof of `R`{.Agda} together with a proof of the member at it.
<!--zh-->
反过来，不可反驳命题族 `f`{.Agda} 汇集成一个命题 `gather f`{.Agda}：`R`{.Agda} 的一个证明，连同族在该证明处的成员的证明。
<!--ja-->
逆に、反論不能な命題の族 `f`{.Agda} は一つの命題 `gather f`{.Agda} にまとまる。`R`{.Agda} の証明と、そこでの族の成員の証明の対である。
<!--/-->

```agda
    gather : (⟨ R ⟩♯ → Ω♭ ℓ) → hProp ℓ
    gather f = (Σ[ r ∶ ⟨ R ⟩♯ ] ⟨ f r .fst ⟩) , isPropΣ ⟨ R .fst ⟩isProp (λ r → ⟨ f r .fst ⟩isProp)
```

<!--en-->
The inner part of `gather f`{.Agda} is `R`{.Agda}, so it lies in the fibre of `R`{.Agda}. By `Ω♯≡`{.Agda} it suffices to give two implications. From the double negation of the gathered proposition, `R`{.Agda} follows: `R`{.Agda} is null, and the double negation refutes every refutation of `R`{.Agda}. From a proof `r`{.Agda} of `R`{.Agda}, the irrefutability of the member `f r`{.Agda} refutes every refutation of the gathered proposition.
<!--zh-->
`gather f`{.Agda} 的层内部分是 `R`{.Agda}，所以它位于 `R`{.Agda} 的纤维中。由 `Ω♯≡`{.Agda}，只需给出两个蕴涵。由汇集所得命题的双重否定可推出 `R`{.Agda}：`R`{.Agda} 是零化命题，而这个双重否定反驳了 `R`{.Agda} 的每个反驳。由 `R`{.Agda} 的证明 `r`{.Agda}，成员 `f r`{.Agda} 的不可反驳性反驳了汇集所得命题的每个反驳。
<!--ja-->
`gather f`{.Agda} の層内部分は `R`{.Agda} なので、これは `R`{.Agda} のファイバーに属する。`Ω♯≡`{.Agda} により、二つの含意を与えればよい。まとめた命題の二重否定からは `R`{.Agda} が従う。`R`{.Agda} は零化命題であり、その二重否定は `R`{.Agda} のどの反駁も反駁するからである。`R`{.Agda} の証明 `r`{.Agda} からは、成員 `f r`{.Agda} の反論不能性が、まとめた命題のどの反駁も反駁する。
<!--/-->

```agda
    from : (⟨ R ⟩♯ → Ω♭ ℓ) → Fibre R
    from f = gather f , Ω♯≡ (λ nn → R .snd (R .fst) (λ nr → nn λ s → nr (s .fst)) (λ r → r))
                            (λ r k → f r .snd λ x → k (r , x))
```

<!--en-->
Both round trips compare propositions, which are equal once they imply each other (`⇔toPath`{.Agda}); the remaining components are proofs of irrefutability or paths in the set `Ω♯ ℓ`{.Agda}, which `Σ≡Prop`{.Agda} ignores. Going from a family to the fibre and back, the member at `r`{.Agda} becomes the gathered proposition, which holds exactly when `f r`{.Agda} does, because `⟨ R ⟩♯`{.Agda} is a proposition.
<!--zh-->
两条往返比较的都是命题，而命题互相蕴涵即相等 (`⇔toPath`{.Agda})；其余分量是不可反驳性的证明或集合 `Ω♯ ℓ`{.Agda} 中的路径，`Σ≡Prop`{.Agda} 不必理会它们。从族到纤维再回来，在 `r`{.Agda} 处的成员变成汇集所得的命题；由于 `⟨ R ⟩♯`{.Agda} 是命题，它恰好在 `f r`{.Agda} 成立时成立。
<!--ja-->
二つの往復はどちらも命題を比べ、命題は互いに他を含意すれば等しい (`⇔toPath`{.Agda})。残りの成分は反論不能性の証明か集合 `Ω♯ ℓ`{.Agda} のパスであり、`Σ≡Prop`{.Agda} がそれらを無視する。族からファイバーへ行って戻ると、`r`{.Agda} での成員はまとめた命題になる。`⟨ R ⟩♯`{.Agda} は命題なので、それはちょうど `f r`{.Agda} が成り立つときに成り立つ。
<!--/-->

```agda
    to-from : (f : ⟨ R ⟩♯ → Ω♭ ℓ) → to (from f) ≡ f
    to-from f = funExt λ r → Σ≡Prop (λ _ → isPropΠ λ _ → isProp⊥)
      (⇔toPath (λ s → subst (λ r' → ⟨ f r' .fst ⟩) (⟨ R .fst ⟩isProp (s .fst) r) (s .snd)) (λ x → r , x))
```

<!--en-->
Going from the fibre to a family and back, the gathered proposition pairs a proof of `R`{.Agda} with a proof of `Q`{.Agda}. A proof `q`{.Agda} of `Q`{.Agda} supplies its own double negation `λ nq → nq q`{.Agda}, which `p`{.Agda} carries to a proof of `R`{.Agda}.
<!--zh-->
从纤维到族再回来，汇集所得的命题把 `R`{.Agda} 的证明与 `Q`{.Agda} 的证明配成一对。`Q`{.Agda} 的证明 `q`{.Agda} 提供它自己的双重否定 `λ nq → nq q`{.Agda}，`p`{.Agda} 再把它搬运为 `R`{.Agda} 的证明。
<!--ja-->
ファイバーから族へ行って戻ると、まとめた命題は `R`{.Agda} の証明と `Q`{.Agda} の証明を対にする。`Q`{.Agda} の証明 `q`{.Agda} は自分自身の二重否定 `λ nq → nq q`{.Agda} を与え、`p`{.Agda} がそれを `R`{.Agda} の証明へ運ぶ。
<!--/-->

```agda
    from-to : (u : Fibre R) → from (to u) ≡ u
    from-to (Q , p) = Σ≡Prop (λ _ → isSetHProp♯ ℓ ℓ _ _)
      (⇔toPath (λ s → s .snd) (λ q → subst ⟨_⟩♯ p (λ nq → nq q) , q))
```

</div>
</details>

<!--en-->
**Theorem** (`hProp≃ΣΩ♭`{.Agda}) The universe `hProp ℓ`{.Agda} is equivalent to the type of pairs of a small truth value `R`{.Agda} and a family of outer parts over `⟨ R ⟩♯`{.Agda}. The equivalence is `byFibres`{.Agda} followed by `fibre≃`{.Agda} in each fibre, assembled by `Σ-cong-equiv-snd`{.Agda}.
<!--zh-->
**定理** (`hProp≃ΣΩ♭`{.Agda}) 命题宇宙 `hProp ℓ`{.Agda} 等价于由一个小真值 `R`{.Agda} 与 `⟨ R ⟩♯`{.Agda} 上的一族层外部分所成的序对的类型。这个等价是 `byFibres`{.Agda} 后接每个纤维上的 `fibre≃`{.Agda}，由 `Σ-cong-equiv-snd`{.Agda} 组装起来。
<!--ja-->
**定理** (`hProp≃ΣΩ♭`{.Agda}) 命題宇宙 `hProp ℓ`{.Agda} は、小さな真理値 `R`{.Agda} と `⟨ R ⟩♯`{.Agda} 上の層外部分の族との対の型と同値である。この同値は、`byFibres`{.Agda} の後に各ファイバーでの `fibre≃`{.Agda} を続けたものであり、`Σ-cong-equiv-snd`{.Agda} がそれらを組み立てる。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( compEquiv )
open import Cubical.Data.Sigma using ( Σ-cong-equiv-snd )

hProp≃ΣΩ♭ : ∀ {ℓ} → hProp ℓ ≃ (Σ[ R ∶ Ω♯ ℓ ] (⟨ R ⟩♯ → Ω♭ ℓ))
hProp≃ΣΩ♭ = compEquiv byFibres (Σ-cong-equiv-snd fibre≃)
  where open Decomposition
```

<!--en-->
Neither decomposition uses an assumption. In the figure, the left panel shows one proposition $A$: its inner part $\neg\neg A$ and its outer part $\neg\neg A \Rightarrow A$ are assembled, by the dashed lines, into a conjunction equivalent to $A$. The right panel shows the universe $\operatorname{hProp}\,\ell$ assembled in the same way from a small truth value $R$ and a family of outer parts in $\Omega_{\flat}\,\ell$ over the proofs of $R$.
<!--zh-->
两个分解都不使用任何假设。图中的左栏是单个命题 $A$：它的层内部分 $\neg\neg A$ 与层外部分 $\neg\neg A \Rightarrow A$ 由虚线组装成一个与 $A$ 等价的合取。右栏是命题宇宙 $\operatorname{hProp}\,\ell$，它以同样的方式由一个小真值 $R$ 与 $R$ 的证明之上取值于 $\Omega_{\flat}\,\ell$ 的层外部分族组装而成。
<!--ja-->
どちらの分解も仮定を用いない。図中の左の欄は一つの命題 $A$ を示す。その層内部分 $\neg\neg A$ と層外部分 $\neg\neg A \Rightarrow A$ が、破線によって $A$ と同値な連言に組み立てられる。右の欄は命題宇宙 $\operatorname{hProp}\,\ell$ を示す。それは同じように、小さな真理値 $R$ と、$R$ の証明の上で $\Omega_{\flat}\,\ell$ に値をとる層外部分の族とから組み立てられる。
<!--/-->

<figure class="book-diagram type-comparison" id="fig-inner-outer-parts" aria-describedby="fig-inner-outer-parts-caption">
<div class="type-comparison-panels">
<div class="diagram-panel type-comparison-panel">
<!--en-->
<p class="type-comparison-title"><strong>one proposition</strong></p>
<!--zh-->
<p class="type-comparison-title"><strong>单个命题</strong></p>
<!--ja-->
<p class="type-comparison-title"><strong>一つの命題</strong></p>
<!--/-->
<div class="path-stage diagram-compact-stage" style="aspect-ratio:320/190">
<svg viewBox="0 0 320 190" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="100" y="8" width="120" height="40"/>
<rect class="diagram-space-shape" x="10" y="140" width="130" height="40"/>
<rect class="diagram-space-shape" x="180" y="140" width="130" height="40"/>
<path class="diagram-guide" d="M152 108 L80 140 M168 108 L240 140"/>
</svg>
<span class="path-label" style="left:50%;top:14.7%">$\langle A\rangle$</span>
<span class="path-label" style="left:50%;top:38%">$\simeq$</span>
<span class="path-label" style="left:50%;top:53%">$\times$</span>
<span class="path-label" style="left:23.4%;top:84.2%">$\neg\neg A$</span>
<span class="path-label" style="left:76.6%;top:84.2%">$\neg\neg A \Rightarrow A$</span>
</div>
</div>
<div class="diagram-panel type-comparison-panel">
<!--en-->
<p class="type-comparison-title"><strong>all propositions of a level</strong></p>
<!--zh-->
<p class="type-comparison-title"><strong>一个等级上的全部命题</strong></p>
<!--ja-->
<p class="type-comparison-title"><strong>一つのレベルのすべての命題</strong></p>
<!--/-->
<div class="path-stage diagram-compact-stage" style="aspect-ratio:320/190">
<svg viewBox="0 0 320 190" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="100" y="8" width="120" height="40"/>
<rect class="diagram-space-shape" x="10" y="140" width="130" height="40"/>
<rect class="diagram-space-shape" x="160" y="140" width="150" height="40"/>
<path class="diagram-guide" d="M152 108 L80 140 M168 108 L235 140"/>
</svg>
<span class="path-label" style="left:50%;top:14.7%">$\operatorname{hProp}\,\ell$</span>
<span class="path-label" style="left:50%;top:38%">$\simeq$</span>
<span class="path-label" style="left:50%;top:53%">$\Sigma$</span>
<span class="path-label" style="left:23.4%;top:84.2%">$R : \Omega_{\sharp}\,\ell$</span>
<span class="path-label" style="left:73.4%;top:84.2%">$\langle R\rangle_{\sharp} \to \Omega_{\flat}\,\ell$</span>
</div>
</div>
</div>
<figcaption id="fig-inner-outer-parts-caption">
<!--en-->
A proposition is its null inner part together with its irrefutable outer part; grouped by inner part, the propositions of a level form a dependent sum over the small truth values
<!--zh-->
命题就是它的零化的层内部分加上不可反驳的层外部分；按层内部分分组，一个等级上的命题构成小真值上的依值和
<!--ja-->
命題は、零化的な層内部分と反論不能な層外部分とを合わせたものである。層内部分で分類すると、一つのレベルの命題は小さな真理値の上の依存和をなす
<!--/-->
</figcaption>
</figure>

<!--en-->
### Two atoms for the outer part

The inner part of a proposition is a small truth value, and the atoms inside the sheaf speak about it. The outer part is what the logic of null propositions cannot tell from truth, and the two remaining atoms concern it: one asks for copies of propositions that are not null, the other for a small type of outer parts.

**Definition** (`CoveredResizing`{.Agda}) [Covered resizing]{.term-intro #covered-resizing} at level `ℓ`{.Agda} gives an equivalent proposition at level `ℓ`{.Agda} to every proposition at level `ℓ-suc ℓ`{.Agda} that holds in the sheaf existential at level `ℓ`{.Agda}, that is, to every proposition covered by irrefutable propositions at level `ℓ`{.Agda}.
<!--zh-->
### 关于层外部分的两个原子

命题的层内部分是一个小真值，层内的原子谈论的正是它。层外部分则是零化命题的逻辑无法与真区分的东西，剩下的两个原子涉及的正是它：一个为非零化命题要求副本，另一个要求层外部分构成小类型。

**定义** (`CoveredResizing`{.Agda}) 等级 `ℓ`{.Agda} 上的[覆盖命题降级]{.term-intro #covered-resizing}，为等级 `ℓ-suc ℓ`{.Agda} 上在等级 `ℓ`{.Agda} 的层化存在量化中成立的每个命题，即被等级 `ℓ`{.Agda} 上的不可反驳命题覆盖的每个命题，提供等级 `ℓ`{.Agda} 上的一个等价命题。
<!--ja-->
### 層外部分にかかわる二つの原子

命題の層内部分は小さな真理値であり、層の内側の原子はそれについて語る。層外部分は、零化命題の論理からは真と区別できないものであり、残る二つの原子はそれにかかわる。一つは零化命題でない命題の複製を求め、もう一つは層外部分の小さな型を求める。

**定義** (`CoveredResizing`{.Agda}) レベル `ℓ`{.Agda} の[被覆命題リサイズ]{.term-intro #covered-resizing}は、レベル `ℓ-suc ℓ`{.Agda} の命題のうち、レベル `ℓ`{.Agda} の層化存在量化の中で成り立つもの、すなわちレベル `ℓ`{.Agda} の反論不能な命題で被覆されるものすべてに、レベル `ℓ`{.Agda} の同値な命題を与える。
<!--/-->

```agda
CoveredResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
CoveredResizing ℓ = (P : hProp (ℓ-suc ℓ)) → ∥ ⟨ P ⟩ ∥♯[ ℓ ] → hasSize ℓ P
```

<!--en-->
**Lemma** (`coveredNull→hasSize`{.Agda}) For a null proposition, covered resizing holds with no assumption. A covered null proposition is decided in the sheaf existential, by the left summand, so `decided-small`{.Agda} gives its copy. The whole content of covered resizing therefore lies in propositions that are not null.
<!--zh-->
**引理** (`coveredNull→hasSize`{.Agda}) 对零化命题而言，覆盖命题降级无需任何假设就成立。被覆盖的零化命题经由左加项在层化存在量化中被判定，所以 `decided-small`{.Agda} 给出它的副本。因此覆盖命题降级的全部内容都在非零化命题上。
<!--ja-->
**補題** (`coveredNull→hasSize`{.Agda}) 零化命題については、被覆命題リサイズは仮定なしに成り立つ。被覆された零化命題は、左の成分によって層化存在量化の中で判定されるので、`decided-small`{.Agda} がその複製を与える。したがって被覆命題リサイズの内容はすべて、零化命題でない命題にある。
<!--/-->

```agda
coveredNull→hasSize : ∀ {ℓ ℓp} (P : hProp ℓp) → isNull ℓ P → ∥ ⟨ P ⟩ ∥♯[ ℓ ] → hasSize ℓ P
coveredNull→hasSize P nP t = decided-small P nP (map♯ inl t)
```

<!--en-->
**Definition** (`Ω♭Resizing`{.Agda}) [Ω♭-resizing]{.term-intro #omega-flat-resizing} at level `ℓ`{.Agda} says that the outer parts `Ω♭ ℓ`{.Agda} form an essentially small type.
<!--zh-->
**定义** (`Ω♭Resizing`{.Agda}) 等级 `ℓ`{.Agda} 上的 [Ω♭ 降级]{.term-intro #omega-flat-resizing}是说：层外部分 `Ω♭ ℓ`{.Agda} 构成本质上小的类型。
<!--ja-->
**定義** (`Ω♭Resizing`{.Agda}) レベル `ℓ`{.Agda} の [Ω♭ リサイズ]{.term-intro #omega-flat-resizing}とは、層外部分 `Ω♭ ℓ`{.Agda} が本質的に小さな型をなすことである。
<!--/-->

```agda
Ω♭Resizing : (ℓ : Level) → Type (ℓ-suc ℓ)
Ω♭Resizing ℓ = isEssSmall (Ω♭ ℓ)
```


<!--en-->
## The map of the atoms

The five atoms fall into a two-by-two arrangement. A pointwise atom gives copies of propositions one at a time; a size atom presents a whole type of truth values at level `ℓ`{.Agda}. An atom inside the sheaf concerns null propositions; an atom outside concerns what the logic of null propositions does not see. Stable resizing is a weakening of null resizing and shares its cell. The only implication among the atoms is `NullResizing→StableResizing`{.Agda}.

| Atom | Says | Kind | Position |
| --- | --- | --- | --- |
| `NullResizing ℓ`{.Agda} | null propositions one level up have copies at level `ℓ`{.Agda} | pointwise | inside the sheaf |
| `StableResizing ℓ`{.Agda} | stable propositions one level up have copies at level `ℓ`{.Agda} | pointwise, weaker | inside the sheaf |
| `Ω♯Resizing ℓ`{.Agda} | `Ω♯ ℓ`{.Agda} is essentially small | size | inside the sheaf |
| `CoveredResizing ℓ`{.Agda} | covered propositions one level up have copies at level `ℓ`{.Agda} | pointwise | outside the sheaf |
| `Ω♭Resizing ℓ`{.Agda} | `Ω♭ ℓ`{.Agda} is essentially small | size | outside the sheaf |
: The five atoms of resizing at level `ℓ`{.Agda}

In the figure, the columns separate the atoms inside the sheaf from those outside it, and the rows separate the pointwise atoms from the size atoms. The arrow from $\operatorname{NullResizing}$ to $\operatorname{StableResizing}$ is the function `NullResizing→StableResizing`{.Agda}; no other atom implies another.
<!--zh-->
## 降级原子全图

五个原子排成二乘二的格局。逐点的原子逐个为命题提供副本；大小的原子用等级 `ℓ`{.Agda} 上的类型一次呈现整个真值类型。层内的原子涉及零化命题；层外的原子涉及零化命题的逻辑看不见的东西。稳定命题降级是零化命题降级的减弱，与它同在一格。原子之间唯一的蕴涵是 `NullResizing→StableResizing`{.Agda}。

| 原子 | 内容 | 种类 | 位置 |
| --- | --- | --- | --- |
| `NullResizing ℓ`{.Agda} | 高一级的零化命题在等级 `ℓ`{.Agda} 有副本 | 逐点 | 层内 |
| `StableResizing ℓ`{.Agda} | 高一级的稳定命题在等级 `ℓ`{.Agda} 有副本 | 逐点，较弱 | 层内 |
| `Ω♯Resizing ℓ`{.Agda} | `Ω♯ ℓ`{.Agda} 本质上是小的 | 大小 | 层内 |
| `CoveredResizing ℓ`{.Agda} | 高一级的被覆盖命题在等级 `ℓ`{.Agda} 有副本 | 逐点 | 层外 |
| `Ω♭Resizing ℓ`{.Agda} | `Ω♭ ℓ`{.Agda} 本质上是小的 | 大小 | 层外 |
: 等级 `ℓ`{.Agda} 上的五个降级原子

图中的两列把层内的原子与层外的原子分开，两行把逐点的原子与大小的原子分开。从 $\operatorname{NullResizing}$ 到 $\operatorname{StableResizing}$ 的箭头就是函数 `NullResizing→StableResizing`{.Agda}；其余原子互不蕴涵。
<!--ja-->
## リサイズの原子の全体図

五つの原子は二行二列の配置をなす。各点の原子は命題の複製を一つずつ与え、大きさの原子は真理値の型全体をレベル `ℓ`{.Agda} の型で一度に提示する。層の内側の原子は零化命題にかかわり、外側の原子は零化命題の論理から見えないものにかかわる。安定命題リサイズは零化命題リサイズを弱めたものであり、同じ枠に入る。原子の間の含意は `NullResizing→StableResizing`{.Agda} だけである。

| 原子 | 内容 | 種類 | 位置 |
| --- | --- | --- | --- |
| `NullResizing ℓ`{.Agda} | 一つ上のレベルの零化命題がレベル `ℓ`{.Agda} に複製をもつ | 各点 | 層の内側 |
| `StableResizing ℓ`{.Agda} | 一つ上のレベルの安定な命題がレベル `ℓ`{.Agda} に複製をもつ | 各点、より弱い | 層の内側 |
| `Ω♯Resizing ℓ`{.Agda} | `Ω♯ ℓ`{.Agda} が本質的に小さい | 大きさ | 層の内側 |
| `CoveredResizing ℓ`{.Agda} | 一つ上のレベルの被覆された命題がレベル `ℓ`{.Agda} に複製をもつ | 各点 | 層の外側 |
| `Ω♭Resizing ℓ`{.Agda} | `Ω♭ ℓ`{.Agda} が本質的に小さい | 大きさ | 層の外側 |
: レベル `ℓ`{.Agda} の五つのリサイズの原子

図中の二つの列は層の内側の原子と外側の原子を分け、二つの行は各点の原子と大きさの原子を分ける。$\operatorname{NullResizing}$ から $\operatorname{StableResizing}$ への矢印は関数 `NullResizing→StableResizing`{.Agda} であり、それ以外の原子は互いを含意しない。
<!--/-->

<figure class="book-diagram" id="fig-resizing-atoms" aria-describedby="fig-resizing-atoms-caption">
<div class="diagram-framed">
<div class="path-stage diagram-compact-stage" style="aspect-ratio:520/330">
<svg viewBox="0 0 520 330" aria-hidden="true" focusable="false">
<path class="diagram-guide" d="M96 8 V322 M308 8 V322 M8 44 H512 M8 220 H512"/>
<rect class="diagram-space-shape" x="104" y="64" width="200" height="40"/>
<rect class="diagram-space-shape" x="104" y="164" width="200" height="40"/>
<rect class="diagram-space-shape" x="314" y="110" width="200" height="40"/>
<rect class="diagram-space-shape" x="104" y="250" width="200" height="40"/>
<rect class="diagram-space-shape" x="314" y="250" width="200" height="40"/>
<path class="diagram-map-line" d="M204 104 V161"/>
<path class="diagram-map-tip" d="M199 152 L204 161 L209 152"/>
</svg>
<!--en-->
<span class="path-label" style="left:39.2%;top:6.7%">inside the sheaf</span>
<span class="path-label" style="left:79.6%;top:6.7%">outside the sheaf</span>
<span class="path-label" style="left:9.2%;top:40%">pointwise</span>
<span class="path-label" style="left:9.2%;top:81.8%">size</span>
<!--zh-->
<span class="path-label" style="left:39.2%;top:6.7%">层内</span>
<span class="path-label" style="left:79.6%;top:6.7%">层外</span>
<span class="path-label" style="left:9.2%;top:40%">逐点</span>
<span class="path-label" style="left:9.2%;top:81.8%">大小</span>
<!--ja-->
<span class="path-label" style="left:39.2%;top:6.7%">層の内側</span>
<span class="path-label" style="left:79.6%;top:6.7%">層の外側</span>
<span class="path-label" style="left:9.2%;top:40%">各点</span>
<span class="path-label" style="left:9.2%;top:81.8%">大きさ</span>
<!--/-->
<span class="path-label" style="left:39.2%;top:25.5%">$\operatorname{NullResizing}$</span>
<span class="path-label" style="left:39.2%;top:55.8%">$\operatorname{StableResizing}$</span>
<span class="path-label" style="left:79.6%;top:39.4%">$\operatorname{CoveredResizing}$</span>
<span class="path-label" style="left:39.2%;top:81.8%">$\Omega_{\sharp}\operatorname{Resizing}$</span>
<span class="path-label" style="left:79.6%;top:81.8%">$\Omega_{\flat}\operatorname{Resizing}$</span>
</div>
</div>
<figcaption id="fig-resizing-atoms-caption">
<!--en-->
The atoms of resizing: pointwise or size, inside or outside the sheaf; the book assumes the left column without stable resizing
<!--zh-->
降级的原子：逐点或大小，层内或层外；本书假设的是左列中除稳定命题降级以外的两个原子
<!--ja-->
リサイズの原子は、各点か大きさか、層の内側か外側かで分かれる。本書が仮定するのは、左の列のうち安定命題リサイズを除く二つの原子である
<!--/-->
</figcaption>
</figure>

<!--en-->
Conjunctions of atoms recover the principles studied in the literature, and the principles of earlier versions of this book; the book assumes none of them, and the next section defines the first two. [Propositional resizing]{.term-intro #propositional-resizing}, which gives every proposition at level `ℓ-suc ℓ`{.Agda} a copy at level `ℓ`{.Agda}, is equivalent to null resizing together with covered resizing. [Ω-resizing]{.term-intro #omega-resizing}, the smallness of `hProp ℓ`{.Agda}, is equivalent to Ω♯-resizing together with Ω♭-resizing. The smallness of `hProp (ℓ-suc ℓ)`{.Agda}, which de Jong and Escardó call Ω-resizing and this book writes [Ω⁺-resizing]{.term-intro #proposition-universe-resizing}, is equivalent to all four cells together. Inside the sheaf, [Ω♯⁺-resizing]{.term-intro #sheaf-omega-resizing}, the smallness of `Ω♯⁺ ℓ`{.Agda}, is null resizing together with Ω♯-resizing, and [Ω⁺♯-resizing]{.term-intro #omega-plus-sharp-resizing}, the smallness of the stable propositions `Ω♯ (ℓ-suc ℓ)`{.Agda} one level up, is stable resizing together with Ω♯-resizing.

| Principle | Smallness of | Atoms |
| --- | --- | --- |
| propositional resizing | each proposition one level up | null resizing, covered resizing |
| Ω-resizing | `hProp ℓ`{.Agda} | Ω♯-resizing, Ω♭-resizing |
| Ω⁺-resizing | `hProp (ℓ-suc ℓ)`{.Agda} | all four cells |
| Ω♯⁺-resizing | `Ω♯⁺ ℓ`{.Agda} | null resizing, Ω♯-resizing |
| Ω⁺♯-resizing | `Ω♯ (ℓ-suc ℓ)`{.Agda} | stable resizing, Ω♯-resizing |
: Composite resizing principles as conjunctions of atoms

These results follow de Jong and Escardó, [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023), whose Ω-resizing is the third row of the table.
<!--zh-->
原子的合取给出文献中研究的原理，以及本书早先版本中的原理；本书不假设其中任何一个，下一节定义前两个。[命题降级]{.term-intro #propositional-resizing}为等级 `ℓ-suc ℓ`{.Agda} 上的每个命题提供等级 `ℓ`{.Agda} 上的副本，它等价于零化命题降级与覆盖命题降级之合取。[Ω 降级]{.term-intro #omega-resizing}说 `hProp ℓ`{.Agda} 是小的，它等价于 Ω♯ 降级与 Ω♭ 降级之合取。`hProp (ℓ-suc ℓ)`{.Agda} 是小的，这被 de Jong 与 Escardó 称为 Ω-resizing，本书记作 [Ω⁺ 降级]{.term-intro #proposition-universe-resizing}，它等价于全部四格之合取。在层内，[Ω♯⁺ 降级]{.term-intro #sheaf-omega-resizing}说 `Ω♯⁺ ℓ`{.Agda} 是小的，它就是零化命题降级与 Ω♯ 降级之合取；[Ω⁺♯ 降级]{.term-intro #omega-plus-sharp-resizing}说高一级的稳定命题 `Ω♯ (ℓ-suc ℓ)`{.Agda} 是小的，它就是稳定命题降级与 Ω♯ 降级之合取。

| 原理 | 何者是小的 | 原子 |
| --- | --- | --- |
| 命题降级 | 高一级的每个命题 | 零化命题降级、覆盖命题降级 |
| Ω 降级 | `hProp ℓ`{.Agda} | Ω♯ 降级、Ω♭ 降级 |
| Ω⁺ 降级 | `hProp (ℓ-suc ℓ)`{.Agda} | 全部四格 |
| Ω♯⁺ 降级 | `Ω♯⁺ ℓ`{.Agda} | 零化命题降级、Ω♯ 降级 |
| Ω⁺♯ 降级 | `Ω♯ (ℓ-suc ℓ)`{.Agda} | 稳定命题降级、Ω♯ 降级 |
: 作为原子合取的组合降级原理

这些结果与 de Jong 和 Escardó 的 [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023) 一致，其中的 Ω-resizing 就是表中的第三行。
<!--ja-->
原子の連言は、文献で研究される原理と、本書の以前の版の原理を与える。本書はそのどれも仮定せず、次節で最初の二つを定義する。[命題リサイズ]{.term-intro #propositional-resizing}は、レベル `ℓ-suc ℓ`{.Agda} のすべての命題にレベル `ℓ`{.Agda} の複製を与えるものであり、零化命題リサイズと被覆命題リサイズを合わせたものと同値である。[Ω リサイズ]{.term-intro #omega-resizing}は `hProp ℓ`{.Agda} が小さいことであり、Ω♯ リサイズと Ω♭ リサイズを合わせたものと同値である。`hProp (ℓ-suc ℓ)`{.Agda} が小さいことを de Jong と Escardó は Ω-resizing と呼び、本書は [Ω⁺ リサイズ]{.term-intro #proposition-universe-resizing}と書く。これは四つの枠すべてを合わせたものと同値である。層の内側では、`Ω♯⁺ ℓ`{.Agda} が小さいという [Ω♯⁺ リサイズ]{.term-intro #sheaf-omega-resizing}は零化命題リサイズと Ω♯ リサイズを合わせたものであり、一つ上のレベルの安定な命題 `Ω♯ (ℓ-suc ℓ)`{.Agda} が小さいという [Ω⁺♯ リサイズ]{.term-intro #omega-plus-sharp-resizing}は安定命題リサイズと Ω♯ リサイズを合わせたものである。

| 原理 | 小さいもの | 原子 |
| --- | --- | --- |
| 命題リサイズ | 一つ上のレベルの各命題 | 零化命題リサイズ、被覆命題リサイズ |
| Ω リサイズ | `hProp ℓ`{.Agda} | Ω♯ リサイズ、Ω♭ リサイズ |
| Ω⁺ リサイズ | `hProp (ℓ-suc ℓ)`{.Agda} | 四つの枠すべて |
| Ω♯⁺ リサイズ | `Ω♯⁺ ℓ`{.Agda} | 零化命題リサイズ、Ω♯ リサイズ |
| Ω⁺♯ リサイズ | `Ω♯ (ℓ-suc ℓ)`{.Agda} | 安定命題リサイズ、Ω♯ リサイズ |
: 原子の連言としての複合的なリサイズの原理

これらの結果は de Jong と Escardó の [*On Small Types in Univalent Foundations*](https://arxiv.org/abs/2111.00482) (LMCS 19:2, 2023) に沿っており、その Ω-resizing が表の三行目にあたる。
<!--/-->

<!--en-->
## Resizing every proposition

Propositional resizing asks for a copy of every proposition one level up, null or not. It has the same characterization as null resizing and stable resizing, now through the lift of all propositions.

**Construction** (`liftHProp`{.Agda}) A proposition at level `ℓ`{.Agda} is lifted to level `ℓ-suc ℓ`{.Agda} by `Lift`{.Agda}.
<!--zh-->
## 降级每个命题

命题降级要求高一级的每个命题都有副本，无论它是否零化。它与零化命题降级、稳定命题降级有同样的刻画，只是现在经由所有命题的抬升。

**构造** (`liftHProp`{.Agda}) 等级 `ℓ`{.Agda} 上的命题由 `Lift`{.Agda} 抬升到等级 `ℓ-suc ℓ`{.Agda}。
<!--ja-->
## すべての命題のリサイズ

命題リサイズは、零化命題であってもなくても、一つ上のレベルのすべての命題に複製を求める。これは零化命題リサイズや安定命題リサイズと同じ特徴づけをもち、今度はすべての命題の持ち上げを通して述べられる。

**構成** (`liftHProp`{.Agda}) レベル `ℓ`{.Agda} の命題は、`Lift`{.Agda} によってレベル `ℓ-suc ℓ`{.Agda} へ持ち上げられる。
<!--/-->

```agda
liftHProp : ∀ {ℓ} → hProp ℓ → hProp (ℓ-suc ℓ)
liftHProp {ℓ} Q = Lift {ℓ} {ℓ-suc ℓ} ⟨ Q ⟩ , isOfHLevelLift 1 ⟨ Q ⟩isProp
```

<!--en-->
**Definition** (`PropResizing`{.Agda}) Propositional resizing at level `ℓ`{.Agda} gives every proposition at level `ℓ-suc ℓ`{.Agda} a small copy at level `ℓ`{.Agda}.
<!--zh-->
**定义** (`PropResizing`{.Agda}) 等级 `ℓ`{.Agda} 上的命题降级为等级 `ℓ-suc ℓ`{.Agda} 上的每个命题提供等级 `ℓ`{.Agda} 上的小副本。
<!--ja-->
**定義** (`PropResizing`{.Agda}) レベル `ℓ`{.Agda} の命題リサイズは、レベル `ℓ-suc ℓ`{.Agda} のすべての命題にレベル `ℓ`{.Agda} の小さな複製を与える。
<!--/-->

```agda
PropResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
PropResizing ℓ = (A : hProp (ℓ-suc ℓ)) → hasSize ℓ A
```

<!--en-->
**Lemma** (`PropResizing→isEquivLiftHProp`{.Agda}) Under propositional resizing, `liftHProp`{.Agda} is an equivalence. Its inverse sends a proposition `A`{.Agda} to its small copy `pr A .fst`{.Agda}.
<!--zh-->
**引理** (`PropResizing→isEquivLiftHProp`{.Agda}) 在命题降级之下，`liftHProp`{.Agda} 是等价。它的逆把命题 `A`{.Agda} 送到它的小副本 `pr A .fst`{.Agda}。
<!--ja-->
**補題** (`PropResizing→isEquivLiftHProp`{.Agda}) 命題リサイズのもとで、`liftHProp`{.Agda} は同値である。その逆は命題 `A`{.Agda} をその小さな複製 `pr A .fst`{.Agda} に送る。
<!--/-->

```agda
PropResizing→isEquivLiftHProp : ∀ {ℓ} → PropResizing ℓ → isEquiv (liftHProp {ℓ})
PropResizing→isEquivLiftHProp {ℓ} pr = isoToEquiv (iso liftHProp (λ A → pr A .fst) up-down down-up) .snd
  where
```

<!--en-->
As for `liftΩ♯`{.Agda}, both round trips are logical equivalences read off the equivalence supplied by `pr`{.Agda} and the maps `lift`{.Agda} and `lower`{.Agda}; here `⇔toPath`{.Agda} turns them into paths of propositions.
<!--zh-->
与 `liftΩ♯`{.Agda} 的情形一样，两个往返都是逻辑等价，可以从 `pr`{.Agda} 提供的等价以及映射 `lift`{.Agda} 与 `lower`{.Agda} 读出；这里由 `⇔toPath`{.Agda} 把它们变成命题之间的路径。
<!--ja-->
`liftΩ♯`{.Agda} の場合と同じく、二つの往復はどちらも論理的同値であり、`pr`{.Agda} の与える同値と写像 `lift`{.Agda}、`lower`{.Agda} から読み取れる。ここでは `⇔toPath`{.Agda} がそれらを命題の間のパスに変える。
<!--/-->

```agda
  up-down : (A : hProp (ℓ-suc ℓ)) → liftHProp (pr A .fst) ≡ A
  up-down A = ⇔toPath (λ q → invEq (pr A .snd) (lower q)) (λ a → lift (equivFun (pr A .snd) a))
  down-up : (Q : hProp ℓ) → pr (liftHProp Q) .fst ≡ Q
  down-up Q = ⇔toPath (λ q → lower (invEq (pr (liftHProp Q) .snd) q))
                      (λ q → equivFun (pr (liftHProp Q) .snd) (lift q))
```

<!--en-->
**Lemma** (`isEquivLiftHProp→PropResizing`{.Agda}) Conversely, if `liftHProp`{.Agda} is an equivalence, propositional resizing holds, by the argument of `isEquivLiftΩ♯→StableResizing`{.Agda}: the preimage of a proposition `A`{.Agda} is its copy.
<!--zh-->
**引理** (`isEquivLiftHProp→PropResizing`{.Agda}) 反过来，若 `liftHProp`{.Agda} 是等价，则命题降级成立，论证与 `isEquivLiftΩ♯→StableResizing`{.Agda} 相同：命题 `A`{.Agda} 的原像就是它的副本。
<!--ja-->
**補題** (`isEquivLiftHProp→PropResizing`{.Agda}) 逆に、`liftHProp`{.Agda} が同値であれば、`isEquivLiftΩ♯→StableResizing`{.Agda} と同じ議論によって命題リサイズが成り立つ。命題 `A`{.Agda} の逆像がその複製である。
<!--/-->

```agda
isEquivLiftHProp→PropResizing : ∀ {ℓ} → isEquiv (liftHProp {ℓ}) → PropResizing ℓ
isEquivLiftHProp→PropResizing {ℓ} h A = Q , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ Q ⟩isProp
    (λ a → lower (subst ⟨_⟩ (sym p) a)) (λ q → subst ⟨_⟩ p (lift q))
  where
```

<!--en-->
Here `Q`{.Agda} is the preimage and `p`{.Agda} the path given by `secEq`{.Agda}.
<!--zh-->
这里 `Q`{.Agda} 是原像，`p`{.Agda} 是 `secEq`{.Agda} 给出的路径。
<!--ja-->
ここで `Q`{.Agda} は逆像、`p`{.Agda} は `secEq`{.Agda} が与えるパスである。
<!--/-->

```agda
  Q : hProp ℓ
  Q = invEq (liftHProp , h) A
  p : liftHProp Q ≡ A
  p = secEq (liftHProp , h) A
```

<!--en-->
**Corollary** (`PropResizing↔isEquivLiftHProp`{.Agda}) Propositional resizing holds exactly when the lift `liftHProp`{.Agda} of all propositions is an equivalence.
<!--zh-->
**推论** (`PropResizing↔isEquivLiftHProp`{.Agda}) 命题降级成立，恰好当所有命题的抬升 `liftHProp`{.Agda} 是等价。
<!--ja-->
**系** (`PropResizing↔isEquivLiftHProp`{.Agda}) 命題リサイズが成り立つのは、ちょうどすべての命題の持ち上げ `liftHProp`{.Agda} が同値であるときである。
<!--/-->

```agda
PropResizing↔isEquivLiftHProp : ∀ {ℓ} → (PropResizing ℓ → isEquiv (liftHProp {ℓ})) × (isEquiv (liftHProp {ℓ}) → PropResizing ℓ)
PropResizing↔isEquivLiftHProp = PropResizing→isEquivLiftHProp , isEquivLiftHProp→PropResizing
```

<!--en-->
**Construction** (`PropResizing→NullResizing`{.Agda} `PropResizing→StableResizing`{.Agda}) Propositional resizing ignores the proof of nullness, so it gives both pointwise atoms inside the sheaf.

- `PropResizing→NullResizing`{.Agda} resizes a null proposition as a proposition.
- `PropResizing→StableResizing`{.Agda} does the same for a stable proposition.
<!--zh-->
**构造** (`PropResizing→NullResizing`{.Agda} `PropResizing→StableResizing`{.Agda}) 命题降级不理会零化性的证明，所以它给出层内的两个逐点原子。

- `PropResizing→NullResizing`{.Agda} 把零化命题当作命题来降级。
- `PropResizing→StableResizing`{.Agda} 对稳定命题做同样的事。
<!--ja-->
**構成** (`PropResizing→NullResizing`{.Agda} `PropResizing→StableResizing`{.Agda}) 命題リサイズは零化性の証明を無視するので、層の内側の二つの各点の原子を与える。

- `PropResizing→NullResizing`{.Agda} は、零化命題を命題としてリサイズする。
- `PropResizing→StableResizing`{.Agda} は、安定な命題について同じことをする。
<!--/-->

```agda
PropResizing→NullResizing : ∀ {ℓ} → PropResizing ℓ → NullResizing ℓ
PropResizing→NullResizing pr A _ = pr A
PropResizing→StableResizing : ∀ {ℓ} → PropResizing ℓ → StableResizing ℓ
PropResizing→StableResizing pr A _ = pr A
```

<!--en-->
Ω-resizing asks for a size instead: the proposition universe `hProp ℓ`{.Agda} itself has a copy at level `ℓ`{.Agda}.

**Definition** (`ΩResizing`{.Agda}) Ω-resizing at level `ℓ`{.Agda} says that `hProp ℓ`{.Agda} is essentially small.
<!--zh-->
Ω 降级要求的则是尺寸：命题宇宙 `hProp ℓ`{.Agda} 本身在等级 `ℓ`{.Agda} 上有副本。

**定义** (`ΩResizing`{.Agda}) 等级 `ℓ`{.Agda} 上的 Ω 降级说 `hProp ℓ`{.Agda} 本质上是小的。
<!--ja-->
Ω リサイズが求めるのは大きさである。命題宇宙 `hProp ℓ`{.Agda} そのものがレベル `ℓ`{.Agda} に複製をもつ。

**定義** (`ΩResizing`{.Agda}) レベル `ℓ`{.Agda} の Ω リサイズは、`hProp ℓ`{.Agda} が本質的に小さいことを述べる。
<!--/-->

```agda
ΩResizing : (ℓ : Level) → Type (ℓ-suc ℓ)
ΩResizing ℓ = isEssSmall (hProp ℓ)
```

<!--en-->
Under Ω-resizing, a quantification over all propositions at level `ℓ`{.Agda} can run over their codes instead. Nullness is such a quantification, so the small truth values become small as well.

**Lemma** (`ΩResizing→Ω♯Resizing`{.Agda}) Ω-resizing implies Ω♯-resizing.
<!--zh-->
在 Ω 降级之下，对等级 `ℓ`{.Agda} 上所有命题的量化可以改为对它们的编码的量化。零化性正是这样的量化，所以小真值也变成小的。

**引理** (`ΩResizing→Ω♯Resizing`{.Agda}) Ω 降级蕴涵 Ω♯ 降级。
<!--ja-->
Ω リサイズのもとでは、レベル `ℓ`{.Agda} のすべての命題にわたる量化を、それらの符号にわたる量化に置き換えられる。零化性はそのような量化なので、小さな真理値も小さくなる。

**補題** (`ΩResizing→Ω♯Resizing`{.Agda}) Ω リサイズは Ω♯ リサイズを含意する。
<!--/-->

```agda
open import Cubical.Data.Sigma using ( Σ-cong-equiv-fst )

ΩResizing→Ω♯Resizing : ∀ {ℓ} → ΩResizing ℓ → Ω♯Resizing ℓ
```

<!--en-->
**Proof** Let a type `X`{.Agda} at level `ℓ`{.Agda} with `e : X ≃ hProp ℓ`{.Agda} be given. A small truth value is a proposition together with a proof of nullness. Replace the proposition by its code in `X`{.Agda} (`Σ-cong-equiv-fst`{.Agda}), and the proof of nullness by an equivalent proof `smallNull`{.Agda} that quantifies over codes (`Σ-cong-equiv-snd`{.Agda}). The resulting pairs form a type at level `ℓ`{.Agda}.
<!--zh-->
**证明** 给定等级 `ℓ`{.Agda} 上的类型 `X`{.Agda} 以及 `e : X ≃ hProp ℓ`{.Agda}。小真值是命题与零化性证明组成的对。把命题换成它在 `X`{.Agda} 中的编码 (`Σ-cong-equiv-fst`{.Agda})，把零化性证明换成量化编码的等价证明 `smallNull`{.Agda} (`Σ-cong-equiv-snd`{.Agda})。所得的对构成等级 `ℓ`{.Agda} 上的类型。
<!--ja-->
**証明** レベル `ℓ`{.Agda} の型 `X`{.Agda} と `e : X ≃ hProp ℓ`{.Agda} が与えられたとする。小さな真理値は、命題と零化性の証明の対である。命題を `X`{.Agda} におけるその符号に置き換え (`Σ-cong-equiv-fst`{.Agda})、零化性の証明を、符号にわたって量化する同値な証明 `smallNull`{.Agda} に置き換える (`Σ-cong-equiv-snd`{.Agda})。得られる対はレベル `ℓ`{.Agda} の型をなす。
<!--/-->

```agda
ΩResizing→Ω♯Resizing {ℓ} (X , e) = (Σ[ x ∶ X ] smallNull (equivFun e x))
  , compEquiv (Σ-cong-equiv-snd λ x → invEquiv (null≃ (equivFun e x))) (Σ-cong-equiv-fst e)
  where
```

<!--en-->
The type `smallNull Q`{.Agda} is the nullness of `Q`{.Agda} with the irrefutable propositions given by their codes `x`{.Agda}; it lies at level `ℓ`{.Agda}.
<!--zh-->
类型 `smallNull Q`{.Agda} 是 `Q`{.Agda} 的零化性，其中不可反驳命题由它们的编码 `x`{.Agda} 给出；它位于等级 `ℓ`{.Agda}。
<!--ja-->
型 `smallNull Q`{.Agda} は、反論不能な命題をその符号 `x`{.Agda} で与えた `Q`{.Agda} の零化性であり、レベル `ℓ`{.Agda} にある。
<!--/-->

```agda
  smallNull : hProp ℓ → Type ℓ
  smallNull Q = (x : X) → isIrrefutable (equivFun e x) → (⟨ equivFun e x ⟩ → ⟨ Q ⟩) → ⟨ Q ⟩
```

<!--en-->
Both forms of nullness are propositions, so maps in the two directions give the equivalence `null≃`{.Agda}. Forwards, nullness is applied to the decoded propositions. Backwards, a proposition `P`{.Agda} is the decoding of its code `invEq e P`{.Agda} up to the path `secEq e P`{.Agda}, along which the irrefutability and the map are transported.
<!--zh-->
两种形式的零化性都是命题，所以两个方向的映射给出等价 `null≃`{.Agda}。正向把零化性用于解码所得的命题。反向时，命题 `P`{.Agda} 在路径 `secEq e P`{.Agda} 的意义下是其编码 `invEq e P`{.Agda} 的解码，不可反驳性与映射沿这条路径搬运。
<!--ja-->
二つの形の零化性はどちらも命題なので、二つの向きの写像が同値 `null≃`{.Agda} を与える。順方向では、零化性を復号した命題に適用する。逆方向では、命題 `P`{.Agda} はパス `secEq e P`{.Agda} を除いてその符号 `invEq e P`{.Agda} の復号であり、反論不能性と写像をこのパスに沿って運ぶ。
<!--/-->

```agda
  null≃ : (Q : hProp ℓ) → isNull ℓ Q ≃ smallNull Q
  null≃ Q = propBiimpl→Equiv (isPropIsNull ℓ Q) (isPropΠ2 λ _ _ → isProp→ ⟨ Q ⟩isProp)
    (λ n x → n (equivFun e x))
    (λ m P d f → m (invEq e P) (subst isIrrefutable (sym (secEq e P)) d)
                   (λ q → f (subst ⟨_⟩ (secEq e P) q)))
```

<!--en-->
## Sheaves one level up and resizing

The preceding chapter showed that, for a set with stable identity, the extraction principle is the sheaf condition one level up. An irrefutable proposition at level `ℓ`{.Agda} stays irrefutable when it is lifted, so a sheaf one level up is also a sheaf for level `ℓ`{.Agda}. The converse is the question of this section: when does a sheaf for level `ℓ`{.Agda} at level `ℓ-suc ℓ`{.Agda} remain a sheaf for the tests at its own level? Asked of every set with stable identity at once, the answer is null resizing; asked of the small truth values `Ω♯ ℓ`{.Agda} alone, it is stable resizing.

**Definition** (`SheafLift`{.Agda}) The [sheaf lift]{.term-intro #sheaf-lift} at level `ℓ`{.Agda} says that every set at level `ℓ-suc ℓ`{.Agda} with stable identity that is a sheaf for level `ℓ`{.Agda} is a sheaf one level up.
<!--zh-->
## 高一级的层与降级

上一章证明了：对有稳定相等的集合，提取原理就是在高一级上的[层]{.term-ref #sheaf}条件。等级 `ℓ`{.Agda} 上的不可反驳命题抬升后仍不可反驳，所以高一级的层也是相对于等级 `ℓ`{.Agda} 的[层]{.term-ref #sheaf}。本节的问题是反方向：等级 `ℓ-suc ℓ`{.Agda} 上相对于等级 `ℓ`{.Agda} 的[层]{.term-ref #sheaf}，何时对自身等级上的检验仍是[层]{.term-ref #sheaf}？若对所有有稳定相等的集合同时提问，答案是零化命题降级；若只对小真值 `Ω♯ ℓ`{.Agda} 提问，答案是稳定命题降级。

**定义** (`SheafLift`{.Agda}) 等级 `ℓ`{.Agda} 上的[层抬升]{.term-intro #sheaf-lift}说：等级 `ℓ-suc ℓ`{.Agda} 上每个有稳定相等、且相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}的集合，都是高一级的层。
<!--ja-->
## 一つ上のレベルの層とリサイズ

前章では、安定な相等をもつ集合について、抽出原理が一つ上のレベルでの層条件であることを示した。レベル `ℓ`{.Agda} の反論不能な命題は持ち上げても反論不能なので、一つ上のレベルの層はレベル `ℓ`{.Agda} に関する層でもある。本節の問いはその逆である。レベル `ℓ-suc ℓ`{.Agda} にあるレベル `ℓ`{.Agda} に関する層は、いつ自分のレベルの検査に関しても層であり続けるか。安定な相等をもつすべての集合について一度に問えば、答えは零化命題リサイズである。小さな真理値 `Ω♯ ℓ`{.Agda} だけについて問えば、答えは安定命題リサイズである。

**定義** (`SheafLift`{.Agda}) レベル `ℓ`{.Agda} の[層の持ち上げ]{.term-intro #sheaf-lift}とは、レベル `ℓ-suc ℓ`{.Agda} の集合で、安定な相等をもちレベル `ℓ`{.Agda} に関して層であるものが、すべて一つ上のレベルの層であることをいう。
<!--/-->

```agda
SheafLift : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
SheafLift ℓ = (X : Type (ℓ-suc ℓ)) → isSet X → isSheaf ℓ X → Stable≡ X → isSheaf (ℓ-suc ℓ) X
```

<!--en-->
**Lemma** (`NullResizing→SheafLift`{.Agda}) Null resizing implies the sheaf lift.
<!--zh-->
**引理** (`NullResizing→SheafLift`{.Agda}) 零化命题降级蕴涵层抬升。
<!--ja-->
**補題** (`NullResizing→SheafLift`{.Agda}) 零化命題リサイズは層の持ち上げを含意する。
<!--/-->

```agda
NullResizing→SheafLift : ∀ {ℓ} → NullResizing ℓ → SheafLift ℓ
```

<!--en-->
**Proof** Let `X`{.Agda} be a set with stable identity that is a sheaf for level `ℓ`{.Agda}. By `extraction→sheaf`{.Agda} it suffices to prove the extraction principle for `X`{.Agda}.
<!--zh-->
**证明** 设 `X`{.Agda} 是有稳定相等、且相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}的集合。由 `extraction→sheaf`{.Agda}，只需对 `X`{.Agda} 证明提取原理。
<!--ja-->
**証明** `X`{.Agda} を、安定な相等をもちレベル `ℓ`{.Agda} に関して層である集合とする。`extraction→sheaf`{.Agda} により、`X`{.Agda} について抽出原理を示せばよい。
<!--/-->

```agda
NullResizing→SheafLift {ℓ} nr X setX sX st = extraction→sheaf X setX st extract
  where
```

<!--en-->
Let a unique predicate `φ`{.Agda}, with uniqueness `u`{.Agda}, and an irrefutable existence `nn`{.Agda} be given. The proposition `W`{.Agda} of its solutions is null for level `ℓ`{.Agda}, as shown below, and null resizing gives it a small copy; `null→stableˢ`{.Agda} then removes the double negation from the truncated existence.
<!--zh-->
给定唯一谓词 `φ`{.Agda} 及其唯一性 `u`{.Agda}，以及不可反驳的存在 `nn`{.Agda}。由下文，其解构成的命题 `W`{.Agda} 相对于等级 `ℓ`{.Agda} 是零化命题，零化命题降级为它提供小副本；于是 `null→stableˢ`{.Agda} 去掉截断存在上的双重否定。
<!--ja-->
一意性 `u`{.Agda} をもつ述語 `φ`{.Agda} と、反論不能な存在 `nn`{.Agda} が与えられたとする。その解の命題 `W`{.Agda} は、下で示すようにレベル `ℓ`{.Agda} に関して零化命題であり、零化命題リサイズがそれに小さな複製を与える。そこで `null→stableˢ`{.Agda} が切り詰めた存在から二重否定を外す。
<!--/-->

```agda
  extract : Extraction X
  extract φ u nn = null→stableˢ W (nr W nW) nW λ k → nn (rec₁ isProp⊥ k)
    where
```

<!--en-->
The proposition `W`{.Agda} is `solutions φ u`{.Agda}. As a type it restricts the sheaf `X`{.Agda} by a family of null propositions, so it is a sheaf for level `ℓ`{.Agda} (`isSheafΣnull`{.Agda}): each `φ y`{.Agda} is null for level `ℓ-suc ℓ`{.Agda}, hence for level `ℓ`{.Agda} (`lowerNull`{.Agda}). A proposition that is a sheaf is null (`isSheaf→null`{.Agda}).
<!--zh-->
命题 `W`{.Agda} 就是 `solutions φ u`{.Agda}。作为类型，它是[层]{.term-ref #sheaf} `X`{.Agda} 按一族零化命题的限制，所以相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf} (`isSheafΣnull`{.Agda})：每个 `φ y`{.Agda} 相对于等级 `ℓ-suc ℓ`{.Agda} 是零化的，因而相对于等级 `ℓ`{.Agda} 也是零化的 (`lowerNull`{.Agda})。是[层]{.term-ref #sheaf}的命题是零化命题 (`isSheaf→null`{.Agda})。
<!--ja-->
命題 `W`{.Agda} は `solutions φ u`{.Agda} である。型としては層 `X`{.Agda} を零化命題の族で制限したものなので、レベル `ℓ`{.Agda} に関して層である (`isSheafΣnull`{.Agda})。各 `φ y`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} に関して零化命題であり、したがってレベル `ℓ`{.Agda} に関しても零化命題である (`lowerNull`{.Agda})。層である命題は零化命題である (`isSheaf→null`{.Agda})。
<!--/-->

```agda
    W : hProp (ℓ-suc ℓ)
    W = solutions φ u
    nW : isNull ℓ W
    nW = isSheaf→null W (isSheafΣnull sX (λ y → φ y .fst) λ y → lowerNull (φ y .fst) (φ y .snd))
```

<!--en-->
**Lemma** (`SheafLift→NullResizing`{.Agda}) Conversely, the sheaf lift implies null resizing.
<!--zh-->
**引理** (`SheafLift→NullResizing`{.Agda}) 反过来，层抬升蕴涵零化命题降级。
<!--ja-->
**補題** (`SheafLift→NullResizing`{.Agda}) 逆に、層の持ち上げは零化命題リサイズを含意する。
<!--/-->

```agda
SheafLift→NullResizing : ∀ {ℓ} → SheafLift ℓ → NullResizing ℓ
```

<!--en-->
**Proof** Let `A`{.Agda} be a null proposition at level `ℓ-suc ℓ`{.Agda}. Its decision `D`{.Agda} in the sheaf existential at level `ℓ`{.Agda} is a proposition at level `ℓ-suc ℓ`{.Agda}. As a type it is a set, a sheaf for level `ℓ`{.Agda}, and it has stable identity, since any two of its elements are equal. The sheaf lift makes it a sheaf one level up, so `D`{.Agda} is null at its own level and therefore stable (`null→stable`{.Agda}). It is irrefutable, so it holds, and `decided-small`{.Agda} gives the copy of `A`{.Agda}.
<!--zh-->
**证明** 设 `A`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上的零化命题。它在等级 `ℓ`{.Agda} 的层化存在量化中的判定 `D`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上的命题。作为类型，它是集合，相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}，并且有稳定相等，因为它的任意两个元素都相等。层抬升使它成为高一级的层，所以 `D`{.Agda} 在自身等级上是零化的，因而是稳定的 (`null→stable`{.Agda})。它不可反驳，所以成立，`decided-small`{.Agda} 便给出 `A`{.Agda} 的副本。
<!--ja-->
**証明** `A`{.Agda} をレベル `ℓ-suc ℓ`{.Agda} の零化命題とする。レベル `ℓ`{.Agda} の層化存在量化におけるその判定 `D`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の命題である。型としては集合であり、レベル `ℓ`{.Agda} に関して層であり、任意の二つの元が等しいので安定な相等をもつ。層の持ち上げによって `D`{.Agda} は一つ上のレベルの層になるので、自分のレベルで零化命題であり、したがって安定である (`null→stable`{.Agda})。`D`{.Agda} は反論不能なので成り立ち、`decided-small`{.Agda} が `A`{.Agda} の複製を与える。
<!--/-->

```agda
SheafLift→NullResizing {ℓ} sl A nA = decided-small A nA (null→stable (D , nD) λ k → k ∣ inr (λ a → k ∣ inl a ∣♯) ∣♯)
  where
```

<!--en-->
The decision is `D`{.Agda}. Its nullness `nD`{.Agda} at its own level comes from the sheaf lift applied to the type `⟨ D ⟩`{.Agda}, which is a sheaf for level `ℓ`{.Agda} by `null→isSheaf`{.Agda}.
<!--zh-->
判定就是 `D`{.Agda}。它在自身等级上的零化性 `nD`{.Agda} 来自把层抬升用于类型 `⟨ D ⟩`{.Agda}，后者由 `null→isSheaf`{.Agda} 相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}。
<!--ja-->
判定が `D`{.Agda} である。自分のレベルでのその零化性 `nD`{.Agda} は、層の持ち上げを型 `⟨ D ⟩`{.Agda} に適用して得られる。この型は `null→isSheaf`{.Agda} によってレベル `ℓ`{.Agda} に関して層である。
<!--/-->

```agda
  D : hProp (ℓ-suc ℓ)
  D = ∥ ⟨ A ⟩ ⊎ ⟨ ¬ A ⟩ ∥♯ₚ[ ℓ ]
  nD : isNull (ℓ-suc ℓ) D
  nD = isSheaf→null D (sl ⟨ D ⟩ (isProp→isSet squash♯) (null→isSheaf D (null∥∥♯ _)) λ x y _ → squash♯ x y)
```

<!--en-->
**Corollary** (`NullResizing↔SheafLift`{.Agda}) Null resizing is equivalent to the sheaf lift.
<!--zh-->
**推论** (`NullResizing↔SheafLift`{.Agda}) 零化命题降级等价于层抬升。
<!--ja-->
**系** (`NullResizing↔SheafLift`{.Agda}) 零化命題リサイズは層の持ち上げと同値である。
<!--/-->

```agda
NullResizing↔SheafLift : ∀ {ℓ} → (NullResizing ℓ → SheafLift ℓ) × (SheafLift ℓ → NullResizing ℓ)
NullResizing↔SheafLift = NullResizing→SheafLift , SheafLift→NullResizing
```

<!--en-->
The sheaf lift asks for the sheaf condition on every set at once. Asked of one set, it can be weaker. A sheaf one level up with two points that a small predicate separates already gives stable resizing: glue the two points along the decision of a stable proposition, and read off the predicate at the glued point. The module `Separated`{.Agda} fixes such data: a sheaf `X`{.Agda} one level up, two points `a₀`{.Agda} and `a₁`{.Agda}, and a predicate `S`{.Agda} with values in `hProp ℓ`{.Agda} that holds at `a₀`{.Agda} and is refuted at `a₁`{.Agda}.
<!--zh-->
层抬升同时对所有集合要求[层]{.term-ref #sheaf}条件。只对一个集合提出时，要求可以更弱。一个高一级的层，若有两个点被一个小谓词分开，就已经给出稳定命题降级：沿一个稳定命题的判定粘合这两个点，再在粘合所得的点处读出谓词。模块 `Separated`{.Agda} 固定这样的资料：高一级的层 `X`{.Agda}，两个点 `a₀`{.Agda} 与 `a₁`{.Agda}，以及取值于 `hProp ℓ`{.Agda}、在 `a₀`{.Agda} 处成立而在 `a₁`{.Agda} 处被反驳的谓词 `S`{.Agda}。
<!--ja-->
層の持ち上げは、すべての集合について一度に層条件を求める。一つの集合だけについて求めるなら、より弱くなりうる。小さな述語で分けられる二点をもつ一つ上のレベルの層は、すでに安定命題リサイズを与える。安定な命題の判定に沿って二点を貼り合わせ、貼り合わせた点で述語を読み取ればよい。モジュール `Separated`{.Agda} はそのようなデータを固定する。一つ上のレベルの層 `X`{.Agda}、二点 `a₀`{.Agda} と `a₁`{.Agda}、そして `hProp ℓ`{.Agda} に値をとり、`a₀`{.Agda} で成り立ち `a₁`{.Agda} で反駁される述語 `S`{.Agda} である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Separated {ℓ : Level} (X : Type (ℓ-suc ℓ)) (s : isSheaf (ℓ-suc ℓ) X) (a₀ a₁ : X)
  (S : X → hProp ℓ) (s₀ : ⟨ S a₀ ⟩) (s₁ : ⟨ S a₁ ⟩ → ⊥₀) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`stableResizing`{.Agda}) The data give stable resizing. For a stable proposition `A`{.Agda}, the copy is `S x`{.Agda} at the point `x`{.Agda} glued from `a₀`{.Agda} under a proof of `A`{.Agda} and from `a₁`{.Agda} under a refutation.
<!--zh-->
**引理** (`stableResizing`{.Agda}) 这些资料给出稳定命题降级。对稳定命题 `A`{.Agda}，副本是 `S x`{.Agda}，其中点 `x`{.Agda} 在 `A`{.Agda} 的证明之下由 `a₀`{.Agda}、在反驳之下由 `a₁`{.Agda} 粘合而得。
<!--ja-->
**補題** (`stableResizing`{.Agda}) これらのデータは安定命題リサイズを与える。安定な命題 `A`{.Agda} について、複製は `S x`{.Agda} である。ここで点 `x`{.Agda} は、`A`{.Agda} の証明のもとでは `a₀`{.Agda} から、反駁のもとでは `a₁`{.Agda} から貼り合わされる。
<!--/-->

```agda
  stableResizing : StableResizing ℓ
  stableResizing A nA = S x , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ S x ⟩isProp to from
    where
```

<!--en-->
The family `h`{.Agda} over the irrefutable decision `decProp A`{.Agda} chooses `a₀`{.Agda} in the left case and `a₁`{.Agda} in the right case.
<!--zh-->
不可反驳的判定 `decProp A`{.Agda} 上的族 `h`{.Agda} 在左侧情形取 `a₀`{.Agda}，在右侧情形取 `a₁`{.Agda}。
<!--ja-->
反論不能な判定 `decProp A`{.Agda} 上の族 `h`{.Agda} は、左の場合に `a₀`{.Agda} を、右の場合に `a₁`{.Agda} を選ぶ。
<!--/-->

```agda
    h : ⟨ decProp A ⟩ → X
    h = ⊎-rec (λ _ → a₀) (λ _ → a₁)
```

<!--en-->
Gluing `h`{.Agda} gives the point `x`{.Agda}, and the gluing law `β`{.Agda} identifies it with each member of the family.
<!--zh-->
粘合 `h`{.Agda} 得到点 `x`{.Agda}，粘合律 `β`{.Agda} 把它与族的每个成员等同起来。
<!--ja-->
`h`{.Agda} を貼り合わせると点 `x`{.Agda} が得られ、貼り合わせ則 `β`{.Agda} がそれを族の各成員と同一視する。
<!--/-->

```agda
    x : X
    x = glueSheaf s (decProp A) (irrefutableDec A) h
    β : (p : ⟨ decProp A ⟩) → x ≡ h p
    β = glueSheaf-β s (decProp A) (irrefutableDec A) h
```

<!--en-->
A proof `a`{.Agda} of `A`{.Agda} makes `x`{.Agda} equal to `a₀`{.Agda}, where `S`{.Agda} holds. Conversely, `A`{.Agda} is stable, so it suffices to refute a refutation `na`{.Agda}; under it `x`{.Agda} equals `a₁`{.Agda}, where `S`{.Agda} is refuted.
<!--zh-->
`A`{.Agda} 的证明 `a`{.Agda} 使 `x`{.Agda} 等于 `a₀`{.Agda}，而 `S`{.Agda} 在那里成立。反过来，`A`{.Agda} 是稳定的，所以只需反驳一个反驳 `na`{.Agda}；在它之下 `x`{.Agda} 等于 `a₁`{.Agda}，而 `S`{.Agda} 在那里被反驳。
<!--ja-->
`A`{.Agda} の証明 `a`{.Agda} のもとでは `x`{.Agda} は `a₀`{.Agda} に等しく、そこで `S`{.Agda} が成り立つ。逆に、`A`{.Agda} は安定なので、反駁 `na`{.Agda} を反駁すればよい。そのもとでは `x`{.Agda} は `a₁`{.Agda} に等しく、そこで `S`{.Agda} は反駁される。
<!--/-->

```agda
    to : ⟨ A ⟩ → ⟨ S x ⟩
    to a = subst (λ y → ⟨ S y ⟩) (sym (β (inl a))) s₀
    from : ⟨ S x ⟩ → ⟨ A ⟩
    from t = null→stable (A , nA) λ na → s₁ (subst (λ y → ⟨ S y ⟩) (β (inr na)) t)
```

</div>
</details>

<!--en-->
**Lemma** (`isSheafΩ♯→StableResizing`{.Agda}) If the small truth values `Ω♯ ℓ`{.Agda} form a sheaf one level up, stable resizing holds. Truth and falsity are two points of `Ω♯ ℓ`{.Agda}, separated by the proposition of a truth value itself.
<!--zh-->
**引理** (`isSheafΩ♯→StableResizing`{.Agda}) 若小真值 `Ω♯ ℓ`{.Agda} 构成高一级的层，则稳定命题降级成立。真与假是 `Ω♯ ℓ`{.Agda} 的两个点，由真值自身的命题分开。
<!--ja-->
**補題** (`isSheafΩ♯→StableResizing`{.Agda}) 小さな真理値 `Ω♯ ℓ`{.Agda} が一つ上のレベルの層をなすならば、安定命題リサイズが成り立つ。真と偽は `Ω♯ ℓ`{.Agda} の二点であり、真理値そのものの命題によって分けられる。
<!--/-->

```agda
isSheafΩ♯→StableResizing : ∀ {ℓ} → isSheaf (ℓ-suc ℓ) (Ω♯ ℓ) → StableResizing ℓ
isSheafΩ♯→StableResizing {ℓ} s = Separated.stableResizing (Ω♯ ℓ) s (⊤ , null⊤ ℓ) (⊥ , null⊥ ℓ) (λ T → T .fst) tt* ⊥*-rec
```

<!--en-->
**Lemma** (`StableResizing→isSheafΩ♯`{.Agda}) Conversely, under stable resizing `Ω♯ ℓ`{.Agda} is a sheaf one level up. The stable propositions `Ω♯ (ℓ-suc ℓ)`{.Agda} form a sheaf at their own level (`isSheafHProp♯`{.Agda}), stable resizing makes `liftΩ♯`{.Agda} an equivalence onto them, and `isSheafEquiv`{.Agda} carries the sheaf condition back along it.
<!--zh-->
**引理** (`StableResizing→isSheafΩ♯`{.Agda}) 反过来，在稳定命题降级之下，`Ω♯ ℓ`{.Agda} 是高一级的层。稳定命题 `Ω♯ (ℓ-suc ℓ)`{.Agda} 在自身等级上构成[层]{.term-ref #sheaf} (`isSheafHProp♯`{.Agda})，稳定命题降级使 `liftΩ♯`{.Agda} 成为到它们的等价，`isSheafEquiv`{.Agda} 再沿这个等价把[层]{.term-ref #sheaf}条件带回来。
<!--ja-->
**補題** (`StableResizing→isSheafΩ♯`{.Agda}) 逆に、安定命題リサイズのもとで `Ω♯ ℓ`{.Agda} は一つ上のレベルの層である。安定な命題 `Ω♯ (ℓ-suc ℓ)`{.Agda} は自分のレベルで層をなし (`isSheafHProp♯`{.Agda})、安定命題リサイズは `liftΩ♯`{.Agda} をそれへの同値にし、`isSheafEquiv`{.Agda} がこの同値に沿って層条件を運び戻す。
<!--/-->

```agda
StableResizing→isSheafΩ♯ : ∀ {ℓ} → StableResizing ℓ → isSheaf (ℓ-suc ℓ) (Ω♯ ℓ)
StableResizing→isSheafΩ♯ {ℓ} sr = isSheafEquiv (liftΩ♯ , StableResizing→isEquivLiftΩ♯ sr) (isSheafHProp♯ {ℓ-suc ℓ} {ℓ-suc ℓ})
```

<!--en-->
**Corollary** (`StableResizing↔isSheafΩ♯`{.Agda}) Stable resizing holds exactly when `Ω♯ ℓ`{.Agda} is a sheaf one level up.
<!--zh-->
**推论** (`StableResizing↔isSheafΩ♯`{.Agda}) 稳定命题降级成立，恰好当 `Ω♯ ℓ`{.Agda} 是高一级的层。
<!--ja-->
**系** (`StableResizing↔isSheafΩ♯`{.Agda}) 安定命題リサイズが成り立つのは、ちょうど `Ω♯ ℓ`{.Agda} が一つ上のレベルの層であるときである。
<!--/-->

```agda
StableResizing↔isSheafΩ♯ : ∀ {ℓ} → (StableResizing ℓ → isSheaf (ℓ-suc ℓ) (Ω♯ ℓ))
                                 × (isSheaf (ℓ-suc ℓ) (Ω♯ ℓ) → StableResizing ℓ)
StableResizing↔isSheafΩ♯ = StableResizing→isSheafΩ♯ , isSheafΩ♯→StableResizing
```

<!--en-->
The two pointwise atoms inside the sheaf are thus sheaf conditions one level up, for every set with stable identity or for one set.

| Atom | Sheaves one level up | Result |
| --- | --- | --- |
| `NullResizing ℓ`{.Agda} | every set at level `ℓ-suc ℓ`{.Agda} with stable identity that is a sheaf for level `ℓ`{.Agda} | `NullResizing↔SheafLift`{.Agda} |
| `StableResizing ℓ`{.Agda} | the small truth values `Ω♯ ℓ`{.Agda} | `StableResizing↔isSheafΩ♯`{.Agda} |
: Null resizing and stable resizing as sheaf conditions one level up
<!--zh-->
于是，层内的两个逐点原子都是在高一级上的[层]{.term-ref #sheaf}条件，前者针对所有有稳定相等的集合，后者针对一个集合。

| 原子 | 成为高一级的层的类型 | 结果 |
| --- | --- | --- |
| `NullResizing ℓ`{.Agda} | 等级 `ℓ-suc ℓ`{.Agda} 上每个有稳定相等、且相对于等级 `ℓ`{.Agda} 是[层]{.term-ref #sheaf}的集合 | `NullResizing↔SheafLift`{.Agda} |
| `StableResizing ℓ`{.Agda} | 小真值 `Ω♯ ℓ`{.Agda} | `StableResizing↔isSheafΩ♯`{.Agda} |
: 作为在高一级上的层条件的零化命题降级与稳定命题降级
<!--ja-->
こうして層の内側の二つの各点の原子は、安定な相等をもつすべての集合について、あるいは一つの集合についての、一つ上のレベルでの層条件である。

| 原子 | 一つ上のレベルの層となる型 | 結果 |
| --- | --- | --- |
| `NullResizing ℓ`{.Agda} | レベル `ℓ-suc ℓ`{.Agda} の集合で、安定な相等をもちレベル `ℓ`{.Agda} に関して層であるものすべて | `NullResizing↔SheafLift`{.Agda} |
| `StableResizing ℓ`{.Agda} | 小さな真理値 `Ω♯ ℓ`{.Agda} | `StableResizing↔isSheafΩ♯`{.Agda} |
: 一つ上のレベルでの層条件としての零化命題リサイズと安定命題リサイズ
<!--/-->

<!--en-->
## The book's assumption

The book assumes the two atoms that answer the questions of this chapter: null resizing and Ω♯-resizing, taken as two separate parameters `nr : NullResizing ℓ`{.Agda} and `Ω♯r : Ω♯Resizing ℓ`{.Agda}. Together they are Ω♯⁺-resizing, so the assumption follows from the familiar Ω⁺-resizing, and it says nothing about the propositions outside the sheaf. Each part of the development takes only the atoms it uses. Presentations of sets need only Ω♯-resizing, and null resizing enters only where a proposition quantifies over a whole universe of sets.
<!--zh-->
## 本书的假设

本书假设的是回答本章两个问题的那两个原子：零化命题降级与 Ω♯ 降级，作为两个分开的参数 `nr : NullResizing ℓ`{.Agda} 与 `Ω♯r : Ω♯Resizing ℓ`{.Agda}。两者合起来就是 Ω♯⁺ 降级，所以这一假设由通常的 Ω⁺ 降级推出，而且它对[层]{.term-ref #sheaf}外的命题不作任何断言。本书的每一部分只取它用到的原子。集合的呈现只需要 Ω♯ 降级，零化命题降级只在命题对整个集合宇宙量化时才进场。
<!--ja-->
## 本書の仮定

本書が仮定するのは、本章の二つの問いに答える二つの原子、すなわち零化命題リサイズと Ω♯ リサイズであり、別々の引数 `nr : NullResizing ℓ`{.Agda} と `Ω♯r : Ω♯Resizing ℓ`{.Agda} としてとる。二つを合わせたものが Ω♯⁺ リサイズなので、この仮定は通常の Ω⁺ リサイズから従い、層の外の命題については何も述べない。展開の各部分は、自分が使う原子だけをとる。集合の提示に要るのは Ω♯ リサイズだけであり、零化命題リサイズは、命題が集合の宇宙全体にわたって量化するところでだけ現れる。
<!--/-->

<!--en-->
## Recap

Null resizing (`NullResizing`{.Agda}) holds exactly when the lift `↑⁺`{.Agda} is an equivalence (`NullResizing↔isEquiv↑⁺`{.Agda}). The stable propositions one level up embed into the null ones (`lowerNull`{.Agda}, `Ω⁺♯→Ω♯⁺`{.Agda}, `isEmbeddingΩ⁺♯→Ω♯⁺`{.Agda}), and stable resizing (`StableResizing`{.Agda}) follows from null resizing (`NullResizing→StableResizing`{.Agda}) and holds exactly when `liftΩ♯`{.Agda} is an equivalence (`StableResizing↔isEquivLiftΩ♯`{.Agda}). Ω♯-resizing (`Ω♯Resizing`{.Agda}) gives the small truth values small codes (`Encoding`{.Agda}). Every proposition splits into its null inner part and its irrefutable outer part (`split`{.Agda}, `irrefutableOuter`{.Agda}), and the propositions of a level form a dependent sum of small truth values and families in `Ω♭`{.Agda} (`hProp≃ΣΩ♭`{.Agda}). Outside the sheaf, covered resizing (`CoveredResizing`{.Agda}) is free for null propositions (`coveredNull→hasSize`{.Agda}), and Ω♭-resizing (`Ω♭Resizing`{.Agda}) asks for a small type of irrefutable propositions. Propositional resizing (`PropResizing`{.Agda}) holds exactly when the lift of all propositions is an equivalence (`liftHProp`{.Agda}, `PropResizing↔isEquivLiftHProp`{.Agda}) and gives both pointwise atoms inside the sheaf (`PropResizing→NullResizing`{.Agda}, `PropResizing→StableResizing`{.Agda}); Ω-resizing (`ΩResizing`{.Agda}) gives Ω♯-resizing (`ΩResizing→Ω♯Resizing`{.Agda}). Null resizing is the sheaf lift (`SheafLift`{.Agda}, `NullResizing↔SheafLift`{.Agda}), and stable resizing is the sheaf condition one level up on the small truth values (`Separated`{.Agda}, `StableResizing↔isSheafΩ♯`{.Agda}). Thus the two questions of this chapter are answered by two atoms, null resizing and Ω♯-resizing, and these are the book's assumption. The next chapter shows that null resizing is exactly internal excluded middle one level up.
<!--zh-->
## 小结

零化命题降级 (`NullResizing`{.Agda}) 成立，恰好当抬升 `↑⁺`{.Agda} 是等价 (`NullResizing↔isEquiv↑⁺`{.Agda})。高一级的稳定命题嵌入零化命题之中 (`lowerNull`{.Agda}、`Ω⁺♯→Ω♯⁺`{.Agda}、`isEmbeddingΩ⁺♯→Ω♯⁺`{.Agda})；稳定命题降级 (`StableResizing`{.Agda}) 由零化命题降级推出 (`NullResizing→StableResizing`{.Agda})，并且恰好当 `liftΩ♯`{.Agda} 是等价时成立 (`StableResizing↔isEquivLiftΩ♯`{.Agda})。Ω♯ 降级 (`Ω♯Resizing`{.Agda}) 为小真值提供小编码 (`Encoding`{.Agda})。每个命题都拆成零化的层内部分与不可反驳的层外部分 (`split`{.Agda}、`irrefutableOuter`{.Agda})，一个等级上的命题构成小真值与 `Ω♭`{.Agda} 中的族所成的依值和 (`hProp≃ΣΩ♭`{.Agda})。在层外，覆盖命题降级 (`CoveredResizing`{.Agda}) 对零化命题是免费的 (`coveredNull→hasSize`{.Agda})，Ω♭ 降级 (`Ω♭Resizing`{.Agda}) 要求不可反驳命题构成小类型。命题降级 (`PropResizing`{.Agda}) 成立，恰好当所有命题的抬升是等价 (`liftHProp`{.Agda}、`PropResizing↔isEquivLiftHProp`{.Agda})，它给出层内的两个逐点原子 (`PropResizing→NullResizing`{.Agda}、`PropResizing→StableResizing`{.Agda})；Ω 降级 (`ΩResizing`{.Agda}) 给出 Ω♯ 降级 (`ΩResizing→Ω♯Resizing`{.Agda})。零化命题降级就是层抬升 (`SheafLift`{.Agda}、`NullResizing↔SheafLift`{.Agda})，稳定命题降级就是小真值上在高一级的[层]{.term-ref #sheaf}条件 (`Separated`{.Agda}、`StableResizing↔isSheafΩ♯`{.Agda})。因此，本章的两个问题由两个原子回答，即零化命题降级与 Ω♯ 降级，它们就是本书的假设。下一章说明，零化命题降级恰好就是高一级的内部排中律。
<!--ja-->
## まとめ

零化命題リサイズ (`NullResizing`{.Agda}) が成り立つのは、ちょうど持ち上げ `↑⁺`{.Agda} が同値であるときである (`NullResizing↔isEquiv↑⁺`{.Agda})。一つ上のレベルの安定な命題は零化命題に埋め込まれ (`lowerNull`{.Agda}、`Ω⁺♯→Ω♯⁺`{.Agda}、`isEmbeddingΩ⁺♯→Ω♯⁺`{.Agda})、安定命題リサイズ (`StableResizing`{.Agda}) は零化命題リサイズから従い (`NullResizing→StableResizing`{.Agda})、ちょうど `liftΩ♯`{.Agda} が同値であるときに成り立つ (`StableResizing↔isEquivLiftΩ♯`{.Agda})。Ω♯ リサイズ (`Ω♯Resizing`{.Agda}) は小さな真理値に小さな符号を与える (`Encoding`{.Agda})。すべての命題は零化的な層内部分と反論不能な層外部分に分かれ (`split`{.Agda}、`irrefutableOuter`{.Agda})、一つのレベルの命題は、小さな真理値と `Ω♭`{.Agda} の族との依存和をなす (`hProp≃ΣΩ♭`{.Agda})。層の外では、被覆命題リサイズ (`CoveredResizing`{.Agda}) は零化命題については無償であり (`coveredNull→hasSize`{.Agda})、Ω♭ リサイズ (`Ω♭Resizing`{.Agda}) は反論不能な命題の小さな型を求める。命題リサイズ (`PropResizing`{.Agda}) が成り立つのは、ちょうどすべての命題の持ち上げが同値であるときであり (`liftHProp`{.Agda}、`PropResizing↔isEquivLiftHProp`{.Agda})、それは層の内側の二つの各点の原子を与える (`PropResizing→NullResizing`{.Agda}、`PropResizing→StableResizing`{.Agda})。Ω リサイズ (`ΩResizing`{.Agda}) は Ω♯ リサイズを与える (`ΩResizing→Ω♯Resizing`{.Agda})。零化命題リサイズは層の持ち上げであり (`SheafLift`{.Agda}、`NullResizing↔SheafLift`{.Agda})、安定命題リサイズは小さな真理値についての一つ上のレベルでの層条件である (`Separated`{.Agda}、`StableResizing↔isSheafΩ♯`{.Agda})。したがって、本章の二つの問いは二つの原子、零化命題リサイズと Ω♯ リサイズによって答えられ、これらが本書の仮定である。次章では、零化命題リサイズがちょうど一つ上のレベルの内部排中律であることを示す。
<!--/-->
