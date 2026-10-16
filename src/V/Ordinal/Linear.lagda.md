```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Ordinals are linearly ordered by membership
<!--zh-->
# 序数由成员关系线性排序
<!--ja-->
# 順序数は帰属関係によって線形に順序付けられる
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
Classically, membership satisfies trichotomy on the ordinals: of any two ordinals, one belongs to the other or the two are equal. The ordinal predicate `IsOrd`{.Agda} does not ask for this. Can it be proved without excluded middle? It can, in the strong form, with the sheaf existential in place of the disjunction (`ord-tri`{.Agda}). The proof needs one classical step: if `A`{.Agda} is not included in `B`{.Agda}, then some element of `A`{.Agda} lies outside `B`{.Agda}. Small copies of membership and inclusion make this step available in the logic of null propositions. We first establish the step, then compare two ordinals by a double induction along membership that splits on inclusions. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
在经典集合论中，成员关系在序数上满足三分律：任意两个序数中，一个属于另一个，或者二者相等。序数谓词 `IsOrd`{.Agda} 并不要求这一点。不用排中律能否证明它？可以，只是以强形式陈述：用层化存在量化代替析取 (`ord-tri`{.Agda})。证明需要一个经典的步骤：若 `A`{.Agda} 不包含于 `B`{.Agda}，则 `A`{.Agda} 中有元素在 `B`{.Agda} 之外。成员关系与包含关系的小副本使这一步在零化命题的逻辑中可用。我们先建立这一步，再通过沿成员关系的双重归纳比较两个序数，归纳中对包含关系分情形。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
古典的には、帰属関係は順序数の上で三分律を満たす。任意の二つの順序数について、一方が他方に属するか、二つが等しい。順序数の述語 `IsOrd`{.Agda} はこれを求めていない。排中律なしにこれを証明できるだろうか。選言の代わりに層化存在量化を用いる強い形でなら証明できる (`ord-tri`{.Agda})。証明には古典的なステップが一つ必要である。`A`{.Agda} が `B`{.Agda} に含まれないなら、`A`{.Agda} のある要素が `B`{.Agda} の外にある。帰属と包含の小さな複製が、このステップを零化命題の論理の中で使えるようにする。まずこのステップを確立し、次に、包含について場合分けしながら帰属関係に沿った二重帰納によって二つの順序数を比較する。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module V.Ordinal.Linear {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯ )
open import Base.InternalClassical using ( hasSize; byCasesˢ; null→stableˢ; ¬¬→∥∥♯₀ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ; extensionality; ∈-induction; ∈-small; isProp∈ᵗ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; mem-ord )
```

<!--en-->
## Inclusion and its failure

This section defines inclusion, gives it a small copy, and recovers equality from mutual inclusion. It then turns a refuted inclusion of `A`{.Agda} in `B`{.Agda} into an element of `A`{.Agda} outside `B`{.Agda}, given as a sheaf existential.

We work in the hierarchy with its structure `𝒮̃ᵥ`{.Agda} and write `x ∈ᵗ y`{.Agda} for the underlying type of a membership. Membership and inclusion are propositions at level `ℓ-suc ℓ`{.Agda}, one level above the irrefutable propositions that test nullness. Both have small copies: membership with no assumption (`∈-small`{.Agda}), and inclusion through the small type `⟪ A ⟫`{.Agda} that presents the members of `A`{.Agda}. With a small copy, `byCasesˢ`{.Agda} splits a null goal on such a proposition, and `null→stableˢ`{.Agda} removes a double negation from it when it is null. The equivalence between a proposition and its copy is built from two implications by `propBiimpl→Equiv`{.Agda}.
<!--zh-->
## 包含及其不成立

本节先定义包含关系，再给出它的小副本，并由相互包含得到相等；最后，若 `A`{.Agda} 包含于 `B`{.Agda} 被反驳，就以层化存在量化的形式得到 `A`{.Agda} 中在 `B`{.Agda} 之外的元素。

我们在累积层级及其结构 `𝒮̃ᵥ`{.Agda} 中工作，并用 `x ∈ᵗ y`{.Agda} 表示成员关系的底层类型。成员关系与包含关系都是等级 `ℓ-suc ℓ`{.Agda} 上的命题，比检验零化性的不可反驳命题高一级。二者都有小副本：成员关系的小副本无需任何假设 (`∈-small`{.Agda})，包含关系的小副本来自呈现 `A`{.Agda} 的元素的小类型 `⟪ A ⟫`{.Agda}。有了小副本，`byCasesˢ`{.Agda} 就能对这样的命题拆分零化的目标；当它本身是零化命题时，`null→stableˢ`{.Agda} 能去掉它的双重否定。命题与其副本之间的等价由 `propBiimpl→Equiv`{.Agda} 从两个蕴涵构造。
<!--ja-->
## 包含とその不成立

この節では包含を定義し、その小さな複製を与え、相互の包含から等しさを導く。最後に、`A`{.Agda} の `B`{.Agda} への包含が反駁されるとき、`A`{.Agda} の要素で `B`{.Agda} の外にあるものを層化存在量化として得る。

累積階層とその構造 `𝒮̃ᵥ`{.Agda} の中で議論し、帰属の基礎型を `x ∈ᵗ y`{.Agda} と書く。帰属と包含はレベル `ℓ-suc ℓ`{.Agda} の命題であり、零化性を検査する反論不能な命題より一つ上のレベルにある。どちらも小さな複製をもつ。帰属は仮定なしに (`∈-small`{.Agda})、包含は `A`{.Agda} の要素を提示する小さな型 `⟪ A ⟫`{.Agda} を通して複製をもつ。小さな複製があれば、`byCasesˢ`{.Agda} はそのような命題について零化命題であるゴールを場合分けでき、それ自身が零化命題なら `null→stableˢ`{.Agda} がその二重否定を外す。命題とその複製の間の同値は、`propBiimpl→Equiv`{.Agda} が二つの含意から作る。
<!--/-->

```agda
open ZFStructure 𝒮̃ᵥ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv )
```

<!--en-->
**Construction** (`_⊆ᵇ_`{.Agda} `⊆ᵇ-prop`{.Agda}) For sets `A`{.Agda} and `B`{.Agda}:

- `_⊆ᵇ_`{.Agda} The inclusion `A ⊆ᵇ B`{.Agda} says that every element of `A`{.Agda} is an element of `B`{.Agda}.
- `⊆ᵇ-prop`{.Agda} packages the inclusion as a proposition at level `ℓ-suc ℓ`{.Agda}; each membership `x ∈ᵗ B`{.Agda} is a proposition by `isProp∈ᵗ`{.Agda}.
<!--zh-->
**构造** (`_⊆ᵇ_`{.Agda} `⊆ᵇ-prop`{.Agda}) 给定集合 `A`{.Agda} 与 `B`{.Agda}：

- `_⊆ᵇ_`{.Agda} 包含关系 `A ⊆ᵇ B`{.Agda} 说 `A`{.Agda} 的每个元素都是 `B`{.Agda} 的元素。
- `⊆ᵇ-prop`{.Agda} 把包含关系打包成等级 `ℓ-suc ℓ`{.Agda} 上的命题；每个成员关系 `x ∈ᵗ B`{.Agda} 由 `isProp∈ᵗ`{.Agda} 是命题。
<!--ja-->
**構成** (`_⊆ᵇ_`{.Agda} `⊆ᵇ-prop`{.Agda}) 集合 `A`{.Agda} と `B`{.Agda} に対し、

- `_⊆ᵇ_`{.Agda} 包含 `A ⊆ᵇ B`{.Agda} は、`A`{.Agda} のすべての要素が `B`{.Agda} の要素であることを述べる。
- `⊆ᵇ-prop`{.Agda} は包含をレベル `ℓ-suc ℓ`{.Agda} の命題としてまとめる。各帰属 `x ∈ᵗ B`{.Agda} は `isProp∈ᵗ`{.Agda} により命題である。
<!--/-->

```agda
_⊆ᵇ_ : S → S → Type (ℓ-suc ℓ)
A ⊆ᵇ B = (x : S) → x ∈ᵗ A → x ∈ᵗ B

⊆ᵇ-prop : (A B : S) → hProp (ℓ-suc ℓ)
⊆ᵇ-prop A B = (A ⊆ᵇ B) , isPropΠ (λ x → isPropΠ (λ _ → isProp∈ᵗ x B))
```

<!--en-->
**Lemma** (`⊆ᵇ-small`{.Agda}) For sets `A`{.Agda} and `B`{.Agda}, the inclusion `⊆ᵇ-prop A B`{.Agda} has a small copy at level `ℓ`{.Agda}: the proposition that, for every index `m : ⟪ A ⟫`{.Agda}, the small copy of the membership of `⟪ A ⟫↪ m`{.Agda} in `B`{.Agda} holds. It is a proposition by `isPropΠ`{.Agda}.
<!--zh-->
**引理** (`⊆ᵇ-small`{.Agda}) 给定集合 `A`{.Agda} 与 `B`{.Agda}，包含关系 `⊆ᵇ-prop A B`{.Agda} 有等级 `ℓ`{.Agda} 上的小副本，即命题「对每个索引 `m : ⟪ A ⟫`{.Agda}，`⟪ A ⟫↪ m`{.Agda} 属于 `B`{.Agda} 的小副本成立」。它由 `isPropΠ`{.Agda} 是命题。
<!--ja-->
**補題** (`⊆ᵇ-small`{.Agda}) 集合 `A`{.Agda} と `B`{.Agda} に対し、包含 `⊆ᵇ-prop A B`{.Agda} はレベル `ℓ`{.Agda} の小さな複製をもつ。それは「各添字 `m : ⟪ A ⟫`{.Agda} について、`⟪ A ⟫↪ m`{.Agda} の `B`{.Agda} への帰属の小さな複製が成り立つ」という命題であり、`isPropΠ`{.Agda} により命題である。
<!--/-->

```agda
⊆ᵇ-small : (A B : S) → hasSize ℓ (⊆ᵇ-prop A B)
⊆ᵇ-small A B = (((m : ⟪ A ⟫) → ⟨ ∈-small (⟪ A ⟫↪ m) B .fst ⟩) , isPropΠ λ m → ⟨ ∈-small (⟪ A ⟫↪ m) B .fst ⟩isProp)
```

<!--en-->
**Proof** It remains to give the equivalence. Both sides are propositions, so `propBiimpl→Equiv`{.Agda} builds it from two implications. Forward, an inclusion is restricted to the named members, and `equivFun`{.Agda} turns each of their memberships into its copy. Backward, an element `x`{.Agda} of `A`{.Agda} has a name by `∈-asFiber`{.Agda}; `invEq`{.Agda} turns the copy for that name back into a membership in `B`{.Agda}, and transport along the fibre path gives `x ∈ᵗ B`{.Agda}.
<!--zh-->
**证明** 接下来要给出等价。两边都是命题，所以 `propBiimpl→Equiv`{.Agda} 由两个蕴涵构造它。正向，把包含关系限制到被命名的元素上，`equivFun`{.Agda} 把它们的每个成员关系变成对应的副本。反向，`A`{.Agda} 的元素 `x`{.Agda} 由 `∈-asFiber`{.Agda} 得到名字；`invEq`{.Agda} 把这个名字的副本变回属于 `B`{.Agda} 的成员关系，再沿纤维中的路径传输，就得到 `x ∈ᵗ B`{.Agda}。
<!--ja-->
**証明** あとは同値を与えればよい。両辺は命題なので、`propBiimpl→Equiv`{.Agda} が二つの含意からそれを作る。順方向では、包含を名前のついた要素に制限し、`equivFun`{.Agda} がそれらの各帰属をその複製に変える。逆方向では、`A`{.Agda} の要素 `x`{.Agda} は `∈-asFiber`{.Agda} により名前をもつ。`invEq`{.Agda} がその名前についての複製を `B`{.Agda} への帰属に戻し、ファイバーのパスに沿って輸送すると `x ∈ᵗ B`{.Agda} が得られる。
<!--/-->

```agda
  , propBiimpl→Equiv ⟨ ⊆ᵇ-prop A B ⟩isProp (isPropΠ λ m → ⟨ ∈-small (⟪ A ⟫↪ m) B .fst ⟩isProp)
      (λ h m → equivFun (∈-small (⟪ A ⟫↪ m) B .snd) (h (⟪ A ⟫↪ m) (member A m)))
      (λ k x x∈A → subst (_∈ᵗ B) (∈-asFiber x∈A .snd)
         (invEq (∈-small (⟪ A ⟫↪ (∈-asFiber x∈A .fst)) B .snd) (k (∈-asFiber x∈A .fst))))
```

<!--en-->
**Lemma** (`ext-⊆ᵇ`{.Agda}) Mutual inclusion gives equality: from `A ⊆ᵇ B`{.Agda} and `B ⊆ᵇ A`{.Agda} follows `A ≡ B`{.Agda}. This is `extensionality`{.Agda} with the two inclusions as its hypotheses.
<!--zh-->
**引理** (`ext-⊆ᵇ`{.Agda}) 相互包含给出相等：由 `A ⊆ᵇ B`{.Agda} 与 `B ⊆ᵇ A`{.Agda} 得到 `A ≡ B`{.Agda}。这就是以两个包含关系为假设的 `extensionality`{.Agda}。
<!--ja-->
**補題** (`ext-⊆ᵇ`{.Agda}) 相互の包含は等しさを与える。`A ⊆ᵇ B`{.Agda} と `B ⊆ᵇ A`{.Agda} から `A ≡ B`{.Agda} が従う。これは、二つの包含を仮定とする `extensionality`{.Agda} である。
<!--/-->

```agda
ext-⊆ᵇ : {A B : S} → A ⊆ᵇ B → B ⊆ᵇ A → A ≡ B
ext-⊆ᵇ {A} {B} = extensionality A B
```

<!--en-->
**Lemma** (`¬⊆ᵇ→witness`{.Agda}) For sets `A`{.Agda} and `B`{.Agda}, if `A ⊆ᵇ B`{.Agda} is refuted, then an element of `A`{.Agda} outside `B`{.Agda} exists in the sense of the sheaf existential.
<!--zh-->
**引理** (`¬⊆ᵇ→witness`{.Agda}) 给定集合 `A`{.Agda} 与 `B`{.Agda}，若 `A ⊆ᵇ B`{.Agda} 被反驳，则在层化存在量化的意义下，存在 `A`{.Agda} 的一个在 `B`{.Agda} 之外的元素。
<!--ja-->
**補題** (`¬⊆ᵇ→witness`{.Agda}) 集合 `A`{.Agda} と `B`{.Agda} に対し、`A ⊆ᵇ B`{.Agda} が反駁されるなら、層化存在量化の意味で、`A`{.Agda} の要素で `B`{.Agda} の外にあるものが存在する。
<!--/-->

```agda
¬⊆ᵇ→witness : (A B : S) → (A ⊆ᵇ B → ⊥₀)
            → ∥ Σ[ a ∶ S ] ((a ∈ᵗ A) × (a ∈ᵗ B → ⊥₀)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** We look for the witness among the names of the members of `A`{.Agda}, the indices of `⟪ A ⟫`{.Agda}. Let `X`{.Agda} be the type of the names whose member lies outside `B`{.Agda}. It lies at level `ℓ`{.Agda}, the level of the tests, so an irrefutable `X`{.Agda} has a sheaf existential by `¬¬→∥∥♯₀`{.Agda}, and `map♯`{.Agda} turns it into a witness through `out`{.Agda}. It remains to show that `X`{.Agda} is irrefutable.
<!--zh-->
**证明** 我们在 `A`{.Agda} 的元素的名字中，即 `⟪ A ⟫`{.Agda} 的索引中，寻找见证。设 `X`{.Agda} 为其元素在 `B`{.Agda} 之外的那些名字构成的类型。它位于检验所在的等级 `ℓ`{.Agda}，所以若 `X`{.Agda} 不可反驳，`¬¬→∥∥♯₀`{.Agda} 就给出它的层化存在量化，`map♯`{.Agda} 再经由 `out`{.Agda} 把它变成见证。接下来要证明 `X`{.Agda} 不可反驳。
<!--ja-->
**証明** 証人を `A`{.Agda} の要素の名前、すなわち `⟪ A ⟫`{.Agda} の添字の中から探す。要素が `B`{.Agda} の外にあるような名前の型を `X`{.Agda} とする。`X`{.Agda} は検査のレベル `ℓ`{.Agda} にあるので、反論不能な `X`{.Agda} は `¬¬→∥∥♯₀`{.Agda} により層化存在量化をもち、`map♯`{.Agda} が `out`{.Agda} を通してそれを証人に変える。あとは `X`{.Agda} が反論不能であることを示せばよい。
<!--/-->

```agda
¬⊆ᵇ→witness A B ¬sub = map♯ out (¬¬→∥∥♯₀ irrefutable)
  where
```

<!--en-->
The type `X`{.Agda} pairs a name `m`{.Agda} with a refutation of the small copy of the membership of `⟪ A ⟫↪ m`{.Agda} in `B`{.Agda}.
<!--zh-->
类型 `X`{.Agda} 把名字 `m`{.Agda} 与「`⟪ A ⟫↪ m`{.Agda} 属于 `B`{.Agda}」的小副本的反驳配成一对。
<!--ja-->
型 `X`{.Agda} は、名前 `m`{.Agda} と、`⟪ A ⟫↪ m`{.Agda} の `B`{.Agda} への帰属の小さな複製に対する反駁との対である。
<!--/-->

```agda
  X : Type ℓ
  X = Σ[ m ∶ ⟪ A ⟫ ] (⟨ ∈-small (⟪ A ⟫↪ m) B .fst ⟩ → ⊥₀)
```

<!--en-->
A name in `X`{.Agda} gives a witness. Its member `⟪ A ⟫↪ m`{.Agda} lies in `A`{.Agda} by `member`{.Agda}, and a membership in `B`{.Agda} would, through `equivFun`{.Agda}, prove the small copy that `¬m`{.Agda} refutes.
<!--zh-->
`X`{.Agda} 中的名字给出见证。它所命名的元素 `⟪ A ⟫↪ m`{.Agda} 由 `member`{.Agda} 属于 `A`{.Agda}；若它属于 `B`{.Agda}，`equivFun`{.Agda} 就会给出被 `¬m`{.Agda} 反驳的那个小副本的证明。
<!--ja-->
`X`{.Agda} の名前は証人を与える。その名前が指す要素 `⟪ A ⟫↪ m`{.Agda} は `member`{.Agda} により `A`{.Agda} に属する。もし `B`{.Agda} に属するなら、`equivFun`{.Agda} を通して、`¬m`{.Agda} が反駁する小さな複製の証明が得られてしまう。
<!--/-->

```agda
  out : X → Σ[ a ∶ S ] ((a ∈ᵗ A) × (a ∈ᵗ B → ⊥₀))
  out (m , ¬m) = ⟪ A ⟫↪ m , member A m , λ h → ¬m (equivFun (∈-small (⟪ A ⟫↪ m) B .snd) h)
```

<!--en-->
For irrefutability, suppose that `¬x`{.Agda} refutes `X`{.Agda}, so that no name lies in `X`{.Agda}. We contradict `¬sub`{.Agda} by proving `A ⊆ᵇ B`{.Agda}; let `x`{.Agda} with `x∈A`{.Agda} be given.
<!--zh-->
为证明不可反驳性，设 `¬x`{.Agda} 反驳 `X`{.Agda}，即没有名字属于 `X`{.Agda}。我们通过证明 `A ⊆ᵇ B`{.Agda} 与 `¬sub`{.Agda} 导出矛盾；为此设给定 `x`{.Agda} 与 `x∈A`{.Agda}。
<!--ja-->
反論不能性を示すため、`¬x`{.Agda} が `X`{.Agda} を反駁する、すなわちどの名前も `X`{.Agda} に属さないとする。`A ⊆ᵇ B`{.Agda} を示して `¬sub`{.Agda} と矛盾させる。そのために `x`{.Agda} と `x∈A`{.Agda} が与えられたとする。
<!--/-->

```agda
  irrefutable : isIrrefutable X
  irrefutable ¬x = ¬sub λ x x∈A →
```

<!--en-->
The goal `x ∈ᵗ B`{.Agda} is null and has the small copy `∈-small x B`{.Agda}, so `null→stableˢ`{.Agda} makes it stable: it suffices to refute a refutation `¬x∈B`{.Agda}. Given `¬x∈B`{.Agda}, the name of `x`{.Agda} from `∈-asFiber`{.Agda} lies in `X`{.Agda}: a proof `s`{.Agda} of its small copy would give, by `invEq`{.Agda} and transport along the fibre path, a proof of `x ∈ᵗ B`{.Agda}, which `¬x∈B`{.Agda} refutes. This element of `X`{.Agda} contradicts `¬x`{.Agda}.
<!--zh-->
目标 `x ∈ᵗ B`{.Agda} 是零化命题，并有小副本 `∈-small x B`{.Agda}，所以 `null→stableˢ`{.Agda} 说明它是稳定的：只需反驳一个反驳 `¬x∈B`{.Agda}。给定 `¬x∈B`{.Agda}，`x`{.Agda} 由 `∈-asFiber`{.Agda} 得到的名字属于 `X`{.Agda}：它的小副本的证明 `s`{.Agda} 经 `invEq`{.Agda} 并沿纤维中的路径传输，会给出 `x ∈ᵗ B`{.Agda} 的证明，而 `¬x∈B`{.Agda} 反驳它。`X`{.Agda} 的这个元素与 `¬x`{.Agda} 矛盾。
<!--ja-->
ゴール `x ∈ᵗ B`{.Agda} は零化命題であり小さな複製 `∈-small x B`{.Agda} をもつので、`null→stableˢ`{.Agda} によって安定である。したがって反駁 `¬x∈B`{.Agda} を反駁すれば十分である。`¬x∈B`{.Agda} が与えられると、`∈-asFiber`{.Agda} による `x`{.Agda} の名前は `X`{.Agda} に属する。その小さな複製の証明 `s`{.Agda} があれば、`invEq`{.Agda} とファイバーのパスに沿った輸送によって `x ∈ᵗ B`{.Agda} の証明が得られ、これは `¬x∈B`{.Agda} に反駁されるからである。`X`{.Agda} のこの元は `¬x`{.Agda} と矛盾する。
<!--/-->

```agda
    null→stableˢ ((x ∈ˢ B) .fst) (∈-small x B) ((x ∈ˢ B) .snd) λ ¬x∈B →
      ¬x (∈-asFiber x∈A .fst
         , (λ s → ¬x∈B (subst (_∈ᵗ B) (∈-asFiber x∈A .snd)
                          (invEq (∈-small (⟪ A ⟫↪ (∈-asFiber x∈A .fst)) B .snd) s))))
```

<!--en-->
## Comparing two ordinals

Two ordinals are compared by trichotomy. The type `Tri A B`{.Agda} lists its three alternatives, and the theorem states them under the sheaf existential.
<!--zh-->
## 比较两个序数

两个序数按三分律比较。类型 `Tri A B`{.Agda} 列出三分律的三种情形，定理则在层化存在量化之下陈述它们。
<!--ja-->
## 二つの順序数の比較

二つの順序数は三分律によって比較される。型 `Tri A B`{.Agda} がその三つの場合を並べ、定理はそれらを層化存在量化のもとで述べる。
<!--/-->

<!--en-->
**Construction** (`Tri`{.Agda} `Tri♯`{.Agda}) For sets `A`{.Agda} and `B`{.Agda}:

- `Tri`{.Agda} The type `Tri A B`{.Agda} is the sum of `A ∈ᵗ B`{.Agda}, `A ≡ B`{.Agda} and `B ∈ᵗ A`{.Agda}.
- `Tri♯`{.Agda} The proposition `Tri♯ A B`{.Agda} packages its sheaf existential by `∥_∥♯ₚ[_]`{.Agda}; it is null by `null∥∥♯`{.Agda}.
<!--zh-->
**构造** (`Tri`{.Agda} `Tri♯`{.Agda}) 给定集合 `A`{.Agda} 与 `B`{.Agda}：

- `Tri`{.Agda} 类型 `Tri A B`{.Agda} 是 `A ∈ᵗ B`{.Agda}、`A ≡ B`{.Agda} 与 `B ∈ᵗ A`{.Agda} 的和。
- `Tri♯`{.Agda} 命题 `Tri♯ A B`{.Agda} 由 `∥_∥♯ₚ[_]`{.Agda} 把它的层化存在量化打包成命题；它由 `null∥∥♯`{.Agda} 是零化的。
<!--ja-->
**構成** (`Tri`{.Agda} `Tri♯`{.Agda}) 集合 `A`{.Agda} と `B`{.Agda} に対し、

- `Tri`{.Agda} 型 `Tri A B`{.Agda} は `A ∈ᵗ B`{.Agda}、`A ≡ B`{.Agda}、`B ∈ᵗ A`{.Agda} の直和である。
- `Tri♯`{.Agda} 命題 `Tri♯ A B`{.Agda} は、その層化存在量化を `∥_∥♯ₚ[_]`{.Agda} で命題としてまとめたものであり、`null∥∥♯`{.Agda} により零化的である。
<!--/-->

```agda
Tri : S → S → Type (ℓ-suc ℓ)
Tri A B = (A ∈ᵗ B) ⊎ ((A ≡ B) ⊎ (B ∈ᵗ A))

Tri♯ : S → S → hProp (ℓ-suc ℓ)
Tri♯ A B = ∥ Tri A B ∥♯ₚ[ ℓ ]
```

<!--en-->
**Theorem** (`ord-tri`{.Agda}) For ordinals `A`{.Agda} and `B`{.Agda}, one of `A ∈ᵗ B`{.Agda}, `A ≡ B`{.Agda} and `B ∈ᵗ A`{.Agda} holds in the sense of the sheaf existential.
<!--zh-->
**定理** (`ord-tri`{.Agda}) 给定序数 `A`{.Agda} 与 `B`{.Agda}，在层化存在量化的意义下，`A ∈ᵗ B`{.Agda}、`A ≡ B`{.Agda}、`B ∈ᵗ A`{.Agda} 三者之一成立。
<!--ja-->
**定理** (`ord-tri`{.Agda}) 順序数 `A`{.Agda} と `B`{.Agda} に対し、層化存在量化の意味で、`A ∈ᵗ B`{.Agda}、`A ≡ B`{.Agda}、`B ∈ᵗ A`{.Agda} のいずれかが成り立つ。
<!--/-->

```agda
ord-tri : (A : S) → IsOrd A → (B : S) → IsOrd B → ∥ Tri A B ∥♯[ ℓ ]
```

<!--en-->
**Proof** We induct along membership on `A`{.Agda}, and, for fixed `A`{.Agda}, on `B`{.Agda}. The induction principle `∈-induction`{.Agda} proves only null predicates; both predicates below end in the sheaf existential, so they are null.
<!--zh-->
**证明** 先对 `A`{.Agda} 沿成员关系归纳，再对固定的 `A`{.Agda} 关于 `B`{.Agda} 归纳。归纳原理 `∈-induction`{.Agda} 只证明零化的谓词；下面两个谓词都以层化存在量化结尾，所以都是零化的。
<!--ja-->
**証明** まず `A`{.Agda} について、次に `A`{.Agda} を固定して `B`{.Agda} について、帰属関係に沿って帰納する。帰納法の原理 `∈-induction`{.Agda} は零化的な述語しか証明しない。以下の二つの述語はどちらも層化存在量化で終わるので、零化的である。
<!--/-->

```agda
ord-tri = ∈-induction ZA nullZA stepA
  where
```

<!--en-->
The outer predicate `ZA A`{.Agda} says that, if `A`{.Agda} is an ordinal, then `Tri♯ A B`{.Agda} holds for every ordinal `B`{.Agda}. It is a proposition because its values are.
<!--zh-->
外层谓词 `ZA A`{.Agda} 说：若 `A`{.Agda} 是序数，则对每个序数 `B`{.Agda} 都有 `Tri♯ A B`{.Agda}。它的取值都是命题，所以它是命题。
<!--ja-->
外側の述語 `ZA A`{.Agda} は、`A`{.Agda} が順序数ならばすべての順序数 `B`{.Agda} について `Tri♯ A B`{.Agda} が成り立つことを述べる。値が命題なので、これは命題である。
<!--/-->

```agda
  ZA : S → hProp (ℓ-suc ℓ)
  ZA A = (IsOrd A → (B : S) → IsOrd B → ∥ Tri A B ∥♯[ ℓ ])
       , isPropΠ λ _ → isPropΠ λ B → isPropΠ λ _ → Tri♯ A B .snd
```

<!--en-->
It is null. Let an irrefutable `P`{.Agda}, its irrefutability `d`{.Agda} and a proof `f p`{.Agda} of `ZA A`{.Agda} under each proof `p`{.Agda} of `P`{.Agda} be given, and fix `o`{.Agda}, `B`{.Agda} and `o'`{.Agda}. The goal is a sheaf existential, null by `null∥∥♯`{.Agda}, so it follows from the values `f p o B o'`{.Agda}.
<!--zh-->
它是零化的。设给定不可反驳的 `P`{.Agda}、它的不可反驳性 `d`{.Agda}，以及在 `P`{.Agda} 的每个证明 `p`{.Agda} 之下的 `ZA A`{.Agda} 的证明 `f p`{.Agda}，再固定 `o`{.Agda}、`B`{.Agda} 与 `o'`{.Agda}。目标是层化存在量化，由 `null∥∥♯`{.Agda} 是零化命题，所以它由各个值 `f p o B o'`{.Agda} 得出。
<!--ja-->
これは零化的である。反論不能な `P`{.Agda}、その反論不能性 `d`{.Agda}、`P`{.Agda} の各証明 `p`{.Agda} のもとでの `ZA A`{.Agda} の証明 `f p`{.Agda} が与えられたとし、`o`{.Agda}、`B`{.Agda}、`o'`{.Agda} を固定する。ゴールは層化存在量化であり `null∥∥♯`{.Agda} により零化命題なので、値 `f p o B o'`{.Agda} から従う。
<!--/-->

```agda
  nullZA : (A : S) → isNull ℓ (ZA A)
  nullZA A P d f o B o' = null∥∥♯ _ P d λ p → f p o B o'
```

<!--en-->
In the outer step, let `A`{.Agda} be given with the induction hypothesis `IHA`{.Agda}, which gives `ZA A'`{.Agda} for every `A'`{.Agda} with `A' ∈ᵗ A`{.Agda}, and assume that `A`{.Agda} is an ordinal, by `ordA`{.Agda}. For this fixed `A`{.Agda}, we induct again, on `B`{.Agda}.
<!--zh-->
在外层归纳步中，设给定 `A`{.Agda} 及归纳假设 `IHA`{.Agda}，它对每个满足 `A' ∈ᵗ A`{.Agda} 的 `A'`{.Agda} 给出 `ZA A'`{.Agda}；再设 `ordA`{.Agda} 说明 `A`{.Agda} 是序数。对这个固定的 `A`{.Agda}，我们再对 `B`{.Agda} 归纳。
<!--ja-->
外側のステップでは、`A`{.Agda} と帰納法の仮定 `IHA`{.Agda} が与えられたとする。`IHA`{.Agda} は `A' ∈ᵗ A`{.Agda} を満たす各 `A'`{.Agda} について `ZA A'`{.Agda} を与える。さらに `ordA`{.Agda} により `A`{.Agda} は順序数であるとする。この `A`{.Agda} を固定して、`B`{.Agda} についてもう一度帰納する。
<!--/-->

```agda
  stepA : (A : S) → (∀ A' → A' ∈ᵗ A → ⟨ ZA A' ⟩) → ⟨ ZA A ⟩
  stepA A IHA ordA = ∈-induction ZB nullZB stepB
    where
```

<!--en-->
For fixed `A`{.Agda}, the inner predicate `ZB B`{.Agda} says that, if `B`{.Agda} is an ordinal, then `Tri♯ A B`{.Agda} holds. It is null for the same reason.
<!--zh-->
对固定的 `A`{.Agda}，内层谓词 `ZB B`{.Agda} 说：若 `B`{.Agda} 是序数，则 `Tri♯ A B`{.Agda} 成立。它因同样的原因是零化的。
<!--ja-->
`A`{.Agda} を固定したとき、内側の述語 `ZB B`{.Agda} は、`B`{.Agda} が順序数ならば `Tri♯ A B`{.Agda} が成り立つことを述べる。同じ理由でこれも零化的である。
<!--/-->

```agda
    ZB : S → hProp (ℓ-suc ℓ)
    ZB B = (IsOrd B → ∥ Tri A B ∥♯[ ℓ ]) , isPropΠ λ _ → Tri♯ A B .snd
    nullZB : (B : S) → isNull ℓ (ZB B)
    nullZB B P d f o = null∥∥♯ _ P d λ p → f p o
```

<!--en-->
In the inner step, let `B`{.Agda} be given with the induction hypothesis `IHB`{.Agda}, which gives `Tri♯ A B'`{.Agda} for every ordinal `B'`{.Agda} with `B' ∈ᵗ B`{.Agda}, and assume that `B`{.Agda} is an ordinal, by `ordB`{.Agda}.
<!--zh-->
在内层归纳步中，设给定 `B`{.Agda} 及归纳假设 `IHB`{.Agda}，它对每个满足 `B' ∈ᵗ B`{.Agda} 的序数 `B'`{.Agda} 给出 `Tri♯ A B'`{.Agda}；再设 `ordB`{.Agda} 说明 `B`{.Agda} 是序数。
<!--ja-->
内側のステップでは、`B`{.Agda} と帰納法の仮定 `IHB`{.Agda} が与えられたとする。`IHB`{.Agda} は `B' ∈ᵗ B`{.Agda} を満たす各順序数 `B'`{.Agda} について `Tri♯ A B'`{.Agda} を与える。さらに `ordB`{.Agda} により `B`{.Agda} は順序数であるとする。
<!--/-->

```agda
    stepB : (B : S) → (∀ B' → B' ∈ᵗ B → IsOrd B' → ∥ Tri A B' ∥♯[ ℓ ])
          → IsOrd B → ∥ Tri A B ∥♯[ ℓ ]
```

<!--en-->
The goal `Tri♯ A B`{.Agda} is null, and `⊆ᵇ-prop A B`{.Agda} has the small copy `⊆ᵇ-small A B`{.Agda}, so `byCasesˢ`{.Agda} splits on whether `A`{.Agda} is included in `B`{.Agda}. In the first branch it splits again, on `B ⊆ᵇ A`{.Agda}. Each of the three branches produces one alternative of `Tri A B`{.Agda}:

| `A ⊆ᵇ B`{.Agda} | `B ⊆ᵇ A`{.Agda} | alternative | obtained by |
| --- | --- | --- | --- |
| holds | holds | `A ≡ B`{.Agda} | `ext-⊆ᵇ`{.Agda} |
| holds | refuted | `A ∈ᵗ B`{.Agda} | `fromB`{.Agda} |
| refuted | not split | `B ∈ᵗ A`{.Agda} | `fromA`{.Agda} |
: Each branch of the two inclusion splits produces one alternative of trichotomy
<!--zh-->
目标 `Tri♯ A B`{.Agda} 是零化命题，且 `⊆ᵇ-prop A B`{.Agda} 有小副本 `⊆ᵇ-small A B`{.Agda}，所以 `byCasesˢ`{.Agda} 对 `A`{.Agda} 是否包含于 `B`{.Agda} 分情形。在第一个分支中，它再对 `B ⊆ᵇ A`{.Agda} 分情形。三个分支各给出 `Tri A B`{.Agda} 的一种情形：

| `A ⊆ᵇ B`{.Agda} | `B ⊆ᵇ A`{.Agda} | 情形 | 得自 |
| --- | --- | --- | --- |
| 成立 | 成立 | `A ≡ B`{.Agda} | `ext-⊆ᵇ`{.Agda} |
| 成立 | 被反驳 | `A ∈ᵗ B`{.Agda} | `fromB`{.Agda} |
| 被反驳 | 不再拆分 | `B ∈ᵗ A`{.Agda} | `fromA`{.Agda} |
: 对包含关系的两次拆分中，每个分支各给出三分律的一种情形
<!--ja-->
ゴール `Tri♯ A B`{.Agda} は零化命題であり、`⊆ᵇ-prop A B`{.Agda} は小さな複製 `⊆ᵇ-small A B`{.Agda} をもつので、`byCasesˢ`{.Agda} で `A`{.Agda} が `B`{.Agda} に含まれるかどうかによって場合分けする。第一の場合では、さらに `B ⊆ᵇ A`{.Agda} で場合分けする。三つの場合はそれぞれ `Tri A B`{.Agda} の一つの場合を与える。

| `A ⊆ᵇ B`{.Agda} | `B ⊆ᵇ A`{.Agda} | 場合 | 根拠 |
| --- | --- | --- | --- |
| 成り立つ | 成り立つ | `A ≡ B`{.Agda} | `ext-⊆ᵇ`{.Agda} |
| 成り立つ | 反駁される | `A ∈ᵗ B`{.Agda} | `fromB`{.Agda} |
| 反駁される | 分けない | `B ∈ᵗ A`{.Agda} | `fromA`{.Agda} |
: 包含についての二度の場合分けでは、どの場合も三分律の一つの場合を与える
<!--/-->

```agda
    stepB B IHB ordB =
      byCasesˢ (⊆ᵇ-prop A B) (⊆ᵇ-small A B) (Tri♯ A B) (null∥∥♯ _)
```

<!--en-->
Suppose `A ⊆ᵇ B`{.Agda} and split on `B ⊆ᵇ A`{.Agda}. If both inclusions hold, `ext-⊆ᵇ`{.Agda} gives `A ≡ B`{.Agda}.
<!--zh-->
设 `A ⊆ᵇ B`{.Agda}，再对 `B ⊆ᵇ A`{.Agda} 分情形。若两个包含都成立，`ext-⊆ᵇ`{.Agda} 给出 `A ≡ B`{.Agda}。
<!--ja-->
`A ⊆ᵇ B`{.Agda} とし、`B ⊆ᵇ A`{.Agda} で場合分けする。両方の包含が成り立つなら、`ext-⊆ᵇ`{.Agda} が `A ≡ B`{.Agda} を与える。
<!--/-->

```agda
        (λ A⊆B → byCasesˢ (⊆ᵇ-prop B A) (⊆ᵇ-small B A) (Tri♯ A B) (null∥∥♯ _)
          (λ B⊆A → ∣ inr (inl (ext-⊆ᵇ A⊆B B⊆A)) ∣♯)
```

<!--en-->
If `B ⊆ᵇ A`{.Agda} is refuted, `¬⊆ᵇ→witness`{.Agda} gives an element of `B`{.Agda} outside `A`{.Agda}, as a sheaf existential. The goal `A ∈ᵗ B`{.Agda} is null, so `rec♯`{.Agda} passes the element to `fromB`{.Agda}.
<!--zh-->
若 `B ⊆ᵇ A`{.Agda} 被反驳，`¬⊆ᵇ→witness`{.Agda} 以层化存在量化的形式给出 `B`{.Agda} 中在 `A`{.Agda} 之外的元素。目标 `A ∈ᵗ B`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 把这个元素交给 `fromB`{.Agda}。
<!--ja-->
`B ⊆ᵇ A`{.Agda} が反駁されるなら、`¬⊆ᵇ→witness`{.Agda} が `B`{.Agda} の要素で `A`{.Agda} の外にあるものを層化存在量化として与える。ゴール `A ∈ᵗ B`{.Agda} は零化命題なので、`rec♯`{.Agda} がその要素を `fromB`{.Agda} に渡す。
<!--/-->

```agda
          (λ ¬B⊆A → ∣ inl (rec♯ ((A ∈ˢ B) .fst) ((A ∈ˢ B) .snd) fromB
                                (¬⊆ᵇ→witness B A ¬B⊆A)) ∣♯))
```

<!--en-->
If `A ⊆ᵇ B`{.Agda} is refuted, the same lemma gives an element of `A`{.Agda} outside `B`{.Agda}, and `fromA`{.Agda} turns it into `B ∈ᵗ A`{.Agda}. In every branch, `∣_∣♯`{.Agda} injects the alternative into the sheaf existential.
<!--zh-->
若 `A ⊆ᵇ B`{.Agda} 被反驳，同一引理给出 `A`{.Agda} 中在 `B`{.Agda} 之外的元素，`fromA`{.Agda} 把它变成 `B ∈ᵗ A`{.Agda}。在每个分支中，`∣_∣♯`{.Agda} 都把所得的情形放入层化存在量化。
<!--ja-->
`A ⊆ᵇ B`{.Agda} が反駁されるなら、同じ補題が `A`{.Agda} の要素で `B`{.Agda} の外にあるものを与え、`fromA`{.Agda} がそれを `B ∈ᵗ A`{.Agda} に変える。どの場合も、`∣_∣♯`{.Agda} が得られた場合を層化存在量化に入れる。
<!--/-->

```agda
        (λ ¬A⊆B → ∣ inr (inr (rec♯ ((B ∈ˢ A) .fst) ((B ∈ˢ A) .snd) fromA
                                   (¬⊆ᵇ→witness A B ¬A⊆B))) ∣♯)
      where
```

<!--en-->
An element `b`{.Agda} of `B`{.Agda} outside `A`{.Agda} gives `A ∈ᵗ B`{.Agda}. The element `b`{.Agda} is an ordinal by `mem-ord`{.Agda}, so the inner induction hypothesis `IHB`{.Agda} compares `A`{.Agda} with `b`{.Agda}. The goal `A ∈ᵗ B`{.Agda} is null, so `rec♯`{.Agda} lets us treat the three alternatives one at a time, in `at`{.Agda}.
<!--zh-->
`B`{.Agda} 中在 `A`{.Agda} 之外的元素 `b`{.Agda} 给出 `A ∈ᵗ B`{.Agda}。由 `mem-ord`{.Agda}，`b`{.Agda} 是序数，所以内层归纳假设 `IHB`{.Agda} 比较 `A`{.Agda} 与 `b`{.Agda}。目标 `A ∈ᵗ B`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 允许我们在 `at`{.Agda} 中逐个处理三种情形。
<!--ja-->
`B`{.Agda} の要素で `A`{.Agda} の外にある `b`{.Agda} は `A ∈ᵗ B`{.Agda} を与える。`b`{.Agda} は `mem-ord`{.Agda} により順序数なので、内側の帰納法の仮定 `IHB`{.Agda} が `A`{.Agda} と `b`{.Agda} を比較する。ゴール `A ∈ᵗ B`{.Agda} は零化命題なので、`rec♯`{.Agda} により三つの場合を `at`{.Agda} で一つずつ扱える。
<!--/-->

```agda
      fromB : Σ[ b ∶ S ] ((b ∈ᵗ B) × (b ∈ᵗ A → ⊥₀)) → A ∈ᵗ B
      fromB (b , (b∈B , ¬b∈A)) = rec♯ ((A ∈ˢ B) .fst) ((A ∈ˢ B) .snd) at
        (IHB b b∈B (mem-ord {A = B} ordB b b∈B))
        where
```

<!--en-->
If `A ∈ᵗ b`{.Agda}, then `A ∈ᵗ B`{.Agda}, because `b ∈ᵗ B`{.Agda} and the ordinal `B`{.Agda} is transitive. If `A ≡ b`{.Agda}, then `b ∈ᵗ B`{.Agda} transports to `A ∈ᵗ B`{.Agda}. The third alternative, `b ∈ᵗ A`{.Agda}, contradicts the hypothesis `¬b∈A`{.Agda}. Thus `A ∈ᵗ B`{.Agda} in every case.
<!--zh-->
若 `A ∈ᵗ b`{.Agda}，则因 `b ∈ᵗ B`{.Agda} 且序数 `B`{.Agda} 传递，得 `A ∈ᵗ B`{.Agda}。若 `A ≡ b`{.Agda}，则 `b ∈ᵗ B`{.Agda} 传输为 `A ∈ᵗ B`{.Agda}。第三种情形 `b ∈ᵗ A`{.Agda} 与假设 `¬b∈A`{.Agda} 矛盾。因此在每种情形下都有 `A ∈ᵗ B`{.Agda}。
<!--ja-->
`A ∈ᵗ b`{.Agda} なら、`b ∈ᵗ B`{.Agda} かつ順序数 `B`{.Agda} が推移的なので `A ∈ᵗ B`{.Agda} である。`A ≡ b`{.Agda} なら、`b ∈ᵗ B`{.Agda} を輸送して `A ∈ᵗ B`{.Agda} を得る。第三の場合 `b ∈ᵗ A`{.Agda} は仮定 `¬b∈A`{.Agda} に反する。したがってどの場合も `A ∈ᵗ B`{.Agda} である。
<!--/-->

```agda
        at : Tri A b → A ∈ᵗ B
        at (inl A∈b)       = ordB .fst A∈b b∈B
        at (inr (inl A≡b)) = subst (_∈ᵗ B) (sym A≡b) b∈B
        at (inr (inr b∈A)) = ⊥₀-rec (¬b∈A b∈A)
```

<!--en-->
Symmetrically, an element `a`{.Agda} of `A`{.Agda} outside `B`{.Agda} gives `B ∈ᵗ A`{.Agda}. It is an ordinal by `mem-ord`{.Agda}, and the outer induction hypothesis `IHA`{.Agda}, applied to `a`{.Agda} and the ordinal `B`{.Agda}, compares them. Again `rec♯`{.Agda} treats the three alternatives one at a time.
<!--zh-->
对称地，`A`{.Agda} 中在 `B`{.Agda} 之外的元素 `a`{.Agda} 给出 `B ∈ᵗ A`{.Agda}。由 `mem-ord`{.Agda}，它是序数；外层归纳假设 `IHA`{.Agda} 作用于 `a`{.Agda} 与序数 `B`{.Agda}，比较二者。`rec♯`{.Agda} 仍然逐个处理三种情形。
<!--ja-->
対称的に、`A`{.Agda} の要素で `B`{.Agda} の外にある `a`{.Agda} は `B ∈ᵗ A`{.Agda} を与える。`a`{.Agda} は `mem-ord`{.Agda} により順序数であり、外側の帰納法の仮定 `IHA`{.Agda} を `a`{.Agda} と順序数 `B`{.Agda} に適用して両者を比較する。ここでも `rec♯`{.Agda} が三つの場合を一つずつ扱う。
<!--/-->

```agda
      fromA : Σ[ a ∶ S ] ((a ∈ᵗ A) × (a ∈ᵗ B → ⊥₀)) → B ∈ᵗ A
      fromA (a , (a∈A , ¬a∈B)) = rec♯ ((B ∈ˢ A) .fst) ((B ∈ˢ A) .snd) at
        (IHA a a∈A (mem-ord {A = A} ordA a a∈A) B ordB)
        where
```

<!--en-->
The alternative `a ∈ᵗ B`{.Agda} contradicts `¬a∈B`{.Agda}. If `a ≡ B`{.Agda}, then `a ∈ᵗ A`{.Agda} transports to `B ∈ᵗ A`{.Agda}. If `B ∈ᵗ a`{.Agda}, then `B ∈ᵗ A`{.Agda}, because `a ∈ᵗ A`{.Agda} and the ordinal `A`{.Agda} is transitive. Thus `B ∈ᵗ A`{.Agda} in every case.
<!--zh-->
情形 `a ∈ᵗ B`{.Agda} 与 `¬a∈B`{.Agda} 矛盾。若 `a ≡ B`{.Agda}，则 `a ∈ᵗ A`{.Agda} 传输为 `B ∈ᵗ A`{.Agda}。若 `B ∈ᵗ a`{.Agda}，则因 `a ∈ᵗ A`{.Agda} 且序数 `A`{.Agda} 传递，得 `B ∈ᵗ A`{.Agda}。因此在每种情形下都有 `B ∈ᵗ A`{.Agda}。
<!--ja-->
場合 `a ∈ᵗ B`{.Agda} は `¬a∈B`{.Agda} に反する。`a ≡ B`{.Agda} なら、`a ∈ᵗ A`{.Agda} を輸送して `B ∈ᵗ A`{.Agda} を得る。`B ∈ᵗ a`{.Agda} なら、`a ∈ᵗ A`{.Agda} かつ順序数 `A`{.Agda} が推移的なので `B ∈ᵗ A`{.Agda} である。したがってどの場合も `B ∈ᵗ A`{.Agda} である。
<!--/-->

```agda
        at : Tri a B → B ∈ᵗ A
        at (inl a∈B)       = ⊥₀-rec (¬a∈B a∈B)
        at (inr (inl a≡B)) = subst (_∈ᵗ A) a≡B a∈A
        at (inr (inr B∈a)) = ordA .fst B∈a a∈A
```

<!--en-->
## Recap

Of any two ordinals, one belongs to the other or the two are equal, in the strong form of a sheaf existential (`ord-tri`{.Agda}). The proof is a double induction along membership into null propositions. Its classical steps are the case splits of `byCasesˢ`{.Agda} on inclusions and the witness of a failed inclusion (`¬⊆ᵇ→witness`{.Agda}), obtained with `null→stableˢ`{.Agda} and `¬¬→∥∥♯₀`{.Agda}. All of them act through small copies of membership and inclusion (`∈-small`{.Agda}, `⊆ᵇ-small`{.Agda}). Thus trichotomy of ordinals holds without excluded middle; Ω♯-resizing enters through the presentations that give inclusion its small copy. The next chapter uses this comparison to show that a least ordinal with a given property is unique.
<!--zh-->
## 小结

任意两个序数中，一个属于另一个，或者二者相等，这以层化存在量化的强形式成立 (`ord-tri`{.Agda})。证明是沿成员关系、以零化命题为目标的双重归纳。其中经典的步骤是 `byCasesˢ`{.Agda} 对包含关系的分情形，以及包含不成立时的见证 (`¬⊆ᵇ→witness`{.Agda})，后者借助 `null→stableˢ`{.Agda} 与 `¬¬→∥∥♯₀`{.Agda} 得到。它们都经由成员关系与包含关系的小副本起作用 (`∈-small`{.Agda}、`⊆ᵇ-small`{.Agda})。因此，序数的三分律无需排中律即成立；Ω♯ 降级经由呈现进入论证，呈现给出了包含关系的小副本。下一章用这一比较证明：具有给定性质的最小序数是唯一的。
<!--ja-->
## まとめ

任意の二つの順序数について、一方が他方に属するか二つが等しいことが、層化存在量化という強い形で成り立つ (`ord-tri`{.Agda})。証明は、零化命題を目標とする帰属関係に沿った二重帰納である。古典的なステップは、包含についての `byCasesˢ`{.Agda} による場合分けと、包含が成り立たないときの証人 (`¬⊆ᵇ→witness`{.Agda}) であり、この証人は `null→stableˢ`{.Agda} と `¬¬→∥∥♯₀`{.Agda} によって得られる。いずれも帰属と包含の小さな複製を通して働く (`∈-small`{.Agda}、`⊆ᵇ-small`{.Agda})。したがって、順序数の三分律は排中律なしに成り立つ。Ω♯ リサイズは、包含に小さな複製を与える提示を通して論証に入る。次章では、この比較を用いて、与えられた性質をもつ最小の順序数が一意であることを示す。
<!--/-->
