```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Cantor–Schröder–Bernstein for small presentations
<!--zh-->
# 小呈现上的 Cantor–Schröder–Bernstein 定理
<!--ja-->
# 小さな提示に対する Cantor–Schröder–Bernstein の定理
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter proves the Cantor–Schröder–Bernstein theorem for the small presentations of sets of `V♯`{.Agda}. Given injections in both directions between the member types of two sets, `cantor-bernstein`{.Agda} gives an injection from the first to the second that is surjective in the sense of the sheaf existential; the argument reasons classically inside the logic of sheaves, and `MutualInj`{.Agda} packages the result for any family of presented types. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
本章对 `V♯`{.Agda} 中集合的小呈现证明 Cantor–Schröder–Bernstein 定理。给定两个集合的成员类型之间双向的单射，`cantor-bernstein`{.Agda} 给出从前者到后者的一个单射，它在层化存在量化的意义下是满射；论证在[层]{.term-ref #sheaf}的逻辑内部作经典推理，而 `MutualInj`{.Agda} 把结果打包，适用于任何由呈现给出的类型族。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
本章は `V♯`{.Agda} の集合の小さい提示に対して Cantor–Schröder–Bernstein の定理を証明する。二つの集合の成員の型の間に両方向の単射があるとき、`cantor-bernstein`{.Agda} は一つ目の集合の成員の型から二つ目の集合の成員の型への単射で、層化存在量化の意味で全射であるものを与える。論証は層の論理の内部で古典的に推論し、`MutualInj`{.Agda} は結果を、提示で与えられる任意の型の族に対してまとめる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module V.CantorBernstein {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; isSheaf; glueSheaf; glueSheaf-β; sepSheaf; ∥_∥♯[_]; ∣_∣♯; squash♯; rec♯; bind♯
        ; caseSheaf; caseSheaf-yes; caseSheaf-no; irrefutable♯; decProp; irrefutableDec )
open import V.Hierarchy {ℓ} using ( V♯ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; isSet⟪⟫; isSheaf⟪⟫ )
```

<!--en-->
## The classical proof in the logic of sheaves

The Cantor–Schröder–Bernstein theorem says that injections `f : A → B`{.Agda} and `g : B → A`{.Agda} yield a bijection between `A`{.Agda} and `B`{.Agda}. The classical proof sorts the elements of `A`{.Agda} into two classes. The class `C`{.Agda} consists of the elements reached from outside the image of `g`{.Agda} by iterating `λ a → g (f a)`{.Agda}. An element of `C`{.Agda} is sent forward by `f`{.Agda}, and an element outside `C`{.Agda} is sent back along the inverse of `g`{.Agda}. Excluded middle is used twice, to decide whether an element lies in `C`{.Agda} and to choose a preimage under `g`{.Agda}.

Here neither use is available as an external principle. Instead the two types are assumed to be sheaves at level `ℓ`{.Agda}, as the small presentations of sets are, and the logic of sheaves supplies two tools in place of excluded middle. A null proposition is stable under double negation: if its refutation is refuted, it holds. And in a sheaf, a case distinction on any proposition is available as data, glued along the irrefutable decision of that proposition. The module below takes the types `A`{.Agda} and `B`{.Agda} as sheaves at level `ℓ`{.Agda}, with `A`{.Agda} a set, and the two injections as functions with their injectivity proofs. The result is an injection that is surjective in the sense of the sheaf existential.
<!--zh-->
## 层的逻辑中的经典证明

Cantor–Schröder–Bernstein 定理说，单射 `f : A → B`{.Agda} 与 `g : B → A`{.Agda} 给出 `A`{.Agda} 与 `B`{.Agda} 之间的双射。经典证明把 `A`{.Agda} 的元素分成两类。类 `C`{.Agda} 由从 `g`{.Agda} 的像之外出发、反复施行 `λ a → g (f a)`{.Agda} 所到达的元素组成。`C`{.Agda} 的元素由 `f`{.Agda} 向前送出，`C`{.Agda} 之外的元素沿 `g`{.Agda} 的逆送回。排中律被用了两次：判定一个元素是否属于 `C`{.Agda}，以及在 `g`{.Agda} 下选取原像。

在这里两种用法都不能作为外部原理使用。取而代之的是，假设两个类型都是等级 `ℓ`{.Agda} 的[层]{.term-ref #sheaf}，正如集合的小呈现那样，而[层]{.term-ref #sheaf}的逻辑提供两个工具来代替排中律。零化命题对双重否定是稳定的：若它的反驳被反驳，则它成立。并且在[层]{.term-ref #sheaf}中，对任意命题的分情形都可以作为数据得到，它沿该命题的不可反驳的判定粘合。下面的模块把类型 `A`{.Agda} 与 `B`{.Agda} 取为等级 `ℓ`{.Agda} 的[层]{.term-ref #sheaf}，且 `A`{.Agda} 是集合，并把两个单射取为函数连同它们的单射性证明。结果是一个单射，它在层化存在量化的意义下是满射。
<!--ja-->
## 層の論理における古典的な証明

Cantor–Schröder–Bernstein の定理は、単射 `f : A → B`{.Agda} と `g : B → A`{.Agda} から `A`{.Agda} と `B`{.Agda} の間の全単射が得られると述べる。古典的な証明は `A`{.Agda} の要素を二つの類に分ける。類 `C`{.Agda} は、`g`{.Agda} の像の外から出発して `λ a → g (f a)`{.Agda} を繰り返して到達される要素からなる。`C`{.Agda} の要素は `f`{.Agda} で前へ送られ、`C`{.Agda} の外の要素は `g`{.Agda} の逆に沿って戻される。排中律は二度使われる。要素が `C`{.Agda} に属するかを判定するときと、`g`{.Agda} による原像を選ぶときである。

ここでは、どちらの使い方も外部の原理としては使えない。代わりに二つの型は、集合の小さな提示がそうであるように、レベル `ℓ`{.Agda} の[層]{.term-ref #sheaf}であると仮定され、層の論理が排中律の代わりに二つの道具を与える。零化命題は二重否定について安定である。その反駁が反駁されるなら、それは成り立つ。そして層の中では、任意の命題についての場合分けがデータとして得られ、その命題の反論不能な判定に沿って貼り合わされる。次のモジュールは、型 `A`{.Agda} と `B`{.Agda} をレベル `ℓ`{.Agda} の[層]{.term-ref #sheaf}とし、`A`{.Agda} は集合であるとして、二つの単射を、単射性の証明をもつ関数として受け取る。結果は、層化存在量化の意味で全射である単射である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Bernstein {A B : Type ℓ} (setA : isSet A) (sA : isSheaf ℓ A) (sB : isSheaf ℓ B)
                 (f : A → B) (fi : (x y : A) → f x ≡ f y → x ≡ y)
                 (g : B → A) (gi : (x y : B) → g x ≡ g y → x ≡ y) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`fiberG-prop`{.Agda}) For each `x`{.Agda} in `A`{.Agda}, the fibre of `g`{.Agda} over `x`{.Agda} is a proposition.
<!--zh-->
**引理** (`fiberG-prop`{.Agda}) 对 `A`{.Agda} 中每个 `x`{.Agda}，`g`{.Agda} 在 `x`{.Agda} 上的纤维是命题。
<!--ja-->
**補題** (`fiberG-prop`{.Agda}) `A`{.Agda} の各 `x`{.Agda} について、`x`{.Agda} 上の `g`{.Agda} のファイバーは命題である。
<!--/-->

```agda
  fiberG-prop : (x : A) → isProp (Σ[ y ∶ B ] (g y ≡ x))
```

<!--en-->
**Proof** Take two points `(y , p)`{.Agda} and `(y' , p')`{.Agda} of the fibre. The paths `p`{.Agda} and `p'`{.Agda} give `g y ≡ g y'`{.Agda}, so injectivity of `g`{.Agda} identifies `y`{.Agda} and `y'`{.Agda}. The second component is an equation in `A`{.Agda}, a proposition because `A`{.Agda} is a set, and `Σ≡Prop`{.Agda} extends the equation of the first components to the whole pair.
<!--zh-->
**证明** 取纤维的两个点 `(y , p)`{.Agda} 与 `(y' , p')`{.Agda}。路径 `p`{.Agda} 与 `p'`{.Agda} 给出 `g y ≡ g y'`{.Agda}，所以 `g`{.Agda} 的单射性使 `y`{.Agda} 与 `y'`{.Agda} 相等。第二分量是 `A`{.Agda} 中的等式，因为 `A`{.Agda} 是集合，它是命题，于是 `Σ≡Prop`{.Agda} 把第一分量的等式扩展到整个序对。
<!--ja-->
**証明** ファイバーの二点 `(y , p)`{.Agda} と `(y' , p')`{.Agda} をとる。パス `p`{.Agda} と `p'`{.Agda} から `g y ≡ g y'`{.Agda} が得られ、`g`{.Agda} の単射性が `y`{.Agda} と `y'`{.Agda} を同一視する。第二成分は `A`{.Agda} の等式であり、`A`{.Agda} が集合なので命題である。`Σ≡Prop`{.Agda} が第一成分の等式を対全体へ広げる。
<!--/-->

```agda
  fiberG-prop x (y , p) (y' , p') = Σ≡Prop {A = B} {B = λ y → g y ≡ x}
    (λ y → setA (g y) x) (gi y y' (p ∙ sym p'))
```

<!--en-->
**Definition** (`imG`{.Agda}) The image of `g`{.Agda} is the family of propositions given by these fibres: `imG x`{.Agda} says that `x`{.Agda} has a preimage under `g`{.Agda}. No truncation is needed, because injectivity already makes the fibre a proposition, and a preimage can be read off from a proof of `imG x`{.Agda} as data.
<!--zh-->
**定义** (`imG`{.Agda}) `g`{.Agda} 的像是由这些纤维给出的命题族：`imG x`{.Agda} 说 `x`{.Agda} 在 `g`{.Agda} 下有原像。这里无需截断，因为单射性已经使纤维成为命题，并且可以从 `imG x`{.Agda} 的证明中把原像作为数据读出。
<!--ja-->
**定義** (`imG`{.Agda}) `g`{.Agda} の像は、これらのファイバーが与える命題の族である。`imG x`{.Agda} は、`x`{.Agda} が `g`{.Agda} による原像をもつことを述べる。切り詰めは要らない。単射性がすでにファイバーを命題にしており、原像は `imG x`{.Agda} の証明からデータとして読み出せるからである。
<!--/-->

```agda
  imG : A → hProp ℓ
  imG x = (Σ[ y ∶ B ] (g y ≡ x)) , fiberG-prop x
```

<!--en-->
**Lemma** (`nullImG`{.Agda}) Each proposition `imG x`{.Agda} is null.
<!--zh-->
**引理** (`nullImG`{.Agda}) 每个命题 `imG x`{.Agda} 都是零化命题。
<!--ja-->
**補題** (`nullImG`{.Agda}) 各命題 `imG x`{.Agda} は零化命題である。
<!--/-->

```agda
  nullImG : (x : A) → isNull ℓ (imG x)
```

<!--en-->
**Proof** Let `P`{.Agda} be irrefutable and let `k`{.Agda} give, over `P`{.Agda}, a preimage of `x`{.Agda}. Since `B`{.Agda} is a sheaf, `glueSheaf`{.Agda} glues the preimages into one element of `B`{.Agda}. Its image under `g`{.Agda} equals `x`{.Agda} under every proof of `P`{.Agda}, by the gluing law `glueSheaf-β`{.Agda} and the given equations. Since `A`{.Agda} is a sheaf, `sepSheaf`{.Agda} turns this into an equation outright.
<!--zh-->
**证明** 设 `P`{.Agda} 不可反驳，`k`{.Agda} 在 `P`{.Agda} 之上给出 `x`{.Agda} 的原像。因为 `B`{.Agda} 是[层]{.term-ref #sheaf}，`glueSheaf`{.Agda} 把这些原像粘合成 `B`{.Agda} 的一个元素。由粘合律 `glueSheaf-β`{.Agda} 和给定的等式，它在 `g`{.Agda} 下的像在 `P`{.Agda} 的每个证明之下都等于 `x`{.Agda}。因为 `A`{.Agda} 是[层]{.term-ref #sheaf}，`sepSheaf`{.Agda} 把这个等式变成无条件的等式。
<!--ja-->
**証明** `P`{.Agda} を反論不能とし、`k`{.Agda} が `P`{.Agda} の上で `x`{.Agda} の原像を与えるとする。`B`{.Agda} は層なので、`glueSheaf`{.Agda} がそれらの原像を `B`{.Agda} の一つの要素に貼り合わせる。貼り合わせの法則 `glueSheaf-β`{.Agda} と与えられた等式により、その `g`{.Agda} による像は `P`{.Agda} のどの証明のもとでも `x`{.Agda} に等しい。`A`{.Agda} は層なので、`sepSheaf`{.Agda} がこれを無条件の等式にする。
<!--/-->

```agda
  nullImG x P d k = glueSheaf sB P d (λ p → k p .fst)
    , sepSheaf sA P d _ x λ p → cong g (glueSheaf-β sB P d (λ p → k p .fst) p) ∙ k p .snd
```

<!--en-->
**Definition** (`C₀`{.Agda}) The chains start outside the image of `g`{.Agda}: an element `x`{.Agda} is in `C₀`{.Agda} when `imG x`{.Agda} is refuted. A refutation is a function into the empty type, so this is a proposition.
<!--zh-->
**定义** (`C₀`{.Agda}) 链从 `g`{.Agda} 的像之外开始：当 `imG x`{.Agda} 被反驳时，元素 `x`{.Agda} 属于 `C₀`{.Agda}。反驳是进入空类型的函数，所以这是命题。
<!--ja-->
**定義** (`C₀`{.Agda}) 鎖は `g`{.Agda} の像の外から始まる。`imG x`{.Agda} が反駁されているとき、要素 `x`{.Agda} は `C₀`{.Agda} に属する。反駁は空型への関数なので、これは命題である。
<!--/-->

```agda
  C₀ : A → hProp ℓ
  C₀ x = ¬ imG x
```

<!--en-->
**Definition** (`C₊`{.Agda}) One step of the chain. Given a family `C`{.Agda}, the element `x`{.Agda} is in `C₊ C`{.Agda} when there are `y`{.Agda} in `B`{.Agda} and `z`{.Agda} in `A`{.Agda} with `g y ≡ x`{.Agda}, `f z ≡ y`{.Agda} and `z`{.Agda} in `C`{.Agda}. The existential is a propositional truncation, so reaching an element means that such a `z`{.Agda} merely exists.
<!--zh-->
**定义** (`C₊`{.Agda}) 链的一步。给定族 `C`{.Agda}，当存在 `B`{.Agda} 中的 `y`{.Agda} 与 `A`{.Agda} 中的 `z`{.Agda}，使 `g y ≡ x`{.Agda}、`f z ≡ y`{.Agda} 且 `z`{.Agda} 属于 `C`{.Agda} 时，元素 `x`{.Agda} 属于 `C₊ C`{.Agda}。这个存在量化是命题截断，所以到达一个元素，意思是这样的 `z`{.Agda} 仅仅存在。
<!--ja-->
**定義** (`C₊`{.Agda}) 鎖の一歩。族 `C`{.Agda} が与えられたとき、`B`{.Agda} の `y`{.Agda} と `A`{.Agda} の `z`{.Agda} があって `g y ≡ x`{.Agda}、`f z ≡ y`{.Agda} であり `z`{.Agda} が `C`{.Agda} に属するなら、要素 `x`{.Agda} は `C₊ C`{.Agda} に属する。存在量化は命題的切り詰めなので、要素に到達するとは、そのような `z`{.Agda} が単に存在することである。
<!--/-->

```agda
  C₊ : (A → hProp ℓ) → A → hProp ℓ
  C₊ C x = ∥ Σ[ y ∶ B ] Σ[ z ∶ A ] ((g y ≡ x) × ((f z ≡ y) × ⟨ C z ⟩)) ∥ₚ
```

<!--en-->
**Definition** (`Cₙ`{.Agda}) Iterating the step from the base gives the chains of each length. An element of `Cₙ n`{.Agda} is reached from outside the image of `g`{.Agda} by `n`{.Agda} steps of `λ a → g (f a)`{.Agda}.
<!--zh-->
**定义** (`Cₙ`{.Agda}) 从基础出发迭代这一步，得到各个长度的链。`Cₙ n`{.Agda} 的元素是从 `g`{.Agda} 的像之外出发、经 `n`{.Agda} 步 `λ a → g (f a)`{.Agda} 所到达的。
<!--ja-->
**定義** (`Cₙ`{.Agda}) 基底からこの一歩を反復すると、各長さの鎖が得られる。`Cₙ n`{.Agda} の要素は、`g`{.Agda} の像の外から `λ a → g (f a)`{.Agda} を `n`{.Agda} 回施して到達される。
<!--/-->

```agda
  Cₙ : ℕ → A → hProp ℓ
  Cₙ zero = C₀
  Cₙ (suc n) = C₊ (Cₙ n)
```

<!--en-->
**Definition** (`C`{.Agda}) The class `C`{.Agda} collects all lengths: `x`{.Agda} is in `C`{.Agda} when it is in some `Cₙ n`{.Agda}, again as a propositional truncation. This collapses the infinitely many levels into one proposition.
<!--zh-->
**定义** (`C`{.Agda}) 类 `C`{.Agda} 汇集所有长度：当 `x`{.Agda} 属于某个 `Cₙ n`{.Agda} 时，它属于 `C`{.Agda}，同样是命题截断。这把无穷多层压缩成一个命题。
<!--ja-->
**定義** (`C`{.Agda}) 類 `C`{.Agda} はすべての長さを集める。`x`{.Agda} がある `Cₙ n`{.Agda} に属するとき `C`{.Agda} に属し、これも命題的切り詰めである。これにより無限に多くの段階が一つの命題にまとまる。
<!--/-->

```agda
  C : A → hProp ℓ
  C x = ∥ Σ[ n ∶ ℕ ] ⟨ Cₙ n x ⟩ ∥ₚ
```

<!--en-->
**Lemma** (`c-in`{.Agda}) Membership in `Cₙ n`{.Agda} for any fixed `n`{.Agda} gives membership in `C`{.Agda}. The pair of `n`{.Agda} and the proof is a witness of the truncated existential. Every later argument that produces a chain of some length passes through this map.
<!--zh-->
**引理** (`c-in`{.Agda}) 对任意固定的 `n`{.Agda}，属于 `Cₙ n`{.Agda} 蕴含属于 `C`{.Agda}。`n`{.Agda} 与该证明构成的序对是被截断的存在量化的见证。之后每个产生某一长度的链的论证，都经过这个映射。
<!--ja-->
**補題** (`c-in`{.Agda}) 固定された任意の `n`{.Agda} について、`Cₙ n`{.Agda} への帰属は `C`{.Agda} への帰属を与える。`n`{.Agda} と証明の対が、切り詰められた存在量化の証人である。ある長さの鎖を作るこの後の議論はすべて、この写像を通る。
<!--/-->

```agda
  c-in : {x : A} {n : ℕ} → ⟨ Cₙ n x ⟩ → ⟨ C x ⟩
  c-in {x} {n} h = ∣ n , h ∣₁
```

<!--en-->
**Lemma** (`gf-closed`{.Agda}) If `x`{.Agda} is in `C`{.Agda}, so is `g (f x)`{.Agda}. This is the one structural fact the construction needs about `C`{.Agda}.
<!--zh-->
**引理** (`gf-closed`{.Agda}) 若 `x`{.Agda} 属于 `C`{.Agda}，则 `g (f x)`{.Agda} 也属于 `C`{.Agda}。这是构造所需的关于 `C`{.Agda} 的唯一结构性事实。
<!--ja-->
**補題** (`gf-closed`{.Agda}) `x`{.Agda} が `C`{.Agda} に属するなら、`g (f x)`{.Agda} も `C`{.Agda} に属する。これは、構成が `C`{.Agda} について必要とする唯一の構造的な事実である。
<!--/-->

```agda
  gf-closed : {x : A} → ⟨ C x ⟩ → ⟨ C (g (f x)) ⟩
```

<!--en-->
**Proof** The hypothesis is a truncated existential, and the conclusion is a proposition, so the truncation is eliminated by `rec₁`{.Agda}.
<!--zh-->
**证明** 假设是被截断的存在量化，而结论是命题，所以用 `rec₁`{.Agda} 消去截断。
<!--ja-->
**証明** 仮定は切り詰められた存在量化であり、結論は命題なので、切り詰めは `rec₁`{.Agda} で除去される。
<!--/-->

```agda
  gf-closed {x} = rec₁ ((C (g (f x))) .snd) go
    where
```

<!--en-->
Given a chain of length `n`{.Agda} ending at `x`{.Agda}, extend it by one step: `x`{.Agda} serves as `z`{.Agda} and `f x`{.Agda} as `y`{.Agda}. The required equations `g (f x) ≡ g (f x)`{.Agda} and `f x ≡ f x`{.Agda} hold by `refl`{.Agda}, and the old chain is the tail. The result is a chain of length `suc n`{.Agda} ending at `g (f x)`{.Agda}.
<!--zh-->
给定以 `x`{.Agda} 结尾、长度为 `n`{.Agda} 的链，把它延长一步：`x`{.Agda} 充当 `z`{.Agda}，`f x`{.Agda} 充当 `y`{.Agda}。所需的等式 `g (f x) ≡ g (f x)`{.Agda} 与 `f x ≡ f x`{.Agda} 都由 `refl`{.Agda} 成立，旧的链是尾部。结果是以 `g (f x)`{.Agda} 结尾、长度为 `suc n`{.Agda} 的链。
<!--ja-->
`x`{.Agda} で終わる長さ `n`{.Agda} の鎖が与えられたとき、それを一歩延ばす。`x`{.Agda} が `z`{.Agda} の役を、`f x`{.Agda} が `y`{.Agda} の役を果たす。必要な等式 `g (f x) ≡ g (f x)`{.Agda} と `f x ≡ f x`{.Agda} はどちらも `refl`{.Agda} で成り立ち、古い鎖が尾部になる。結果は `g (f x)`{.Agda} で終わる長さ `suc n`{.Agda} の鎖である。
<!--/-->

```agda
    go : Σ[ n ∶ ℕ ] ⟨ Cₙ n x ⟩ → ⟨ C (g (f x)) ⟩
    go (n , cx) = c-in {x = g (f x)} {n = suc n} ∣ f x , x , (refl , (refl , cx)) ∣₁
```

<!--en-->
**Lemma** (`C-view`{.Agda}) Closure under `λ a → g (f a)`{.Agda} says that membership in `C`{.Agda} propagates forward. To route elements through the map built below, we also need a look one step backward: an element of `C`{.Agda} is either outside the image of `g`{.Agda}, or of the form `g (f z)`{.Agda} with `z`{.Agda} in `C`{.Agda}. The target is itself a truncation, so eliminating into it is unproblematic although the case analysis on the length is genuine data.
<!--zh-->
**引理** (`C-view`{.Agda}) 对 `λ a → g (f a)`{.Agda} 封闭，说明属于 `C`{.Agda} 向前传播。为了让元素经过下面构造的映射，我们还需要向后看一步：`C`{.Agda} 的元素要么在 `g`{.Agda} 的像之外，要么形如 `g (f z)`{.Agda}，其中 `z`{.Agda} 属于 `C`{.Agda}。目标本身是截断，所以消去到其中没有问题，尽管对长度的分情形是真正的数据。
<!--ja-->
**補題** (`C-view`{.Agda}) `λ a → g (f a)`{.Agda} について閉じていることは、`C`{.Agda} への帰属が前向きに伝わることを述べる。後で作る写像に要素を通すには、一歩後ろも見る必要がある。`C`{.Agda} の要素は、`g`{.Agda} の像の外にあるか、`z`{.Agda} が `C`{.Agda} に属する `g (f z)`{.Agda} の形をしているかのどちらかである。目標自身が切り詰めなので、そこへの除去に問題はなく、長さについての場合分けが真のデータであってもよい。
<!--/-->

```agda
  C-view : {x : A} → ⟨ C x ⟩ → ∥ (⟨ C₀ x ⟩ ⊎ (Σ[ z ∶ A ] ((g (f z) ≡ x) × ⟨ C z ⟩))) ∥₁
```

<!--en-->
**Proof** The target is a truncation, so `rec₁`{.Agda} eliminates the truncated length. The helper `go`{.Agda} splits on the recorded length.
<!--zh-->
**证明** 目标是截断，所以 `rec₁`{.Agda} 消去被截断的长度。辅助函数 `go`{.Agda} 对记录的长度分情形。
<!--ja-->
**証明** 目標は切り詰めなので、`rec₁`{.Agda} が切り詰められた長さを除去する。補助関数 `go`{.Agda} は、記録された長さで場合分けする。
<!--/-->

```agda
  C-view {x} = rec₁ squash₁ go
    where
    go : Σ[ n ∶ ℕ ] ⟨ Cₙ n x ⟩ → ∥ (⟨ C₀ x ⟩ ⊎ (Σ[ z ∶ A ] ((g (f z) ≡ x) × ⟨ C z ⟩))) ∥₁
```

<!--en-->
At length zero, the chain asserts that `x`{.Agda} is outside the image of `g`{.Agda}, which is the left alternative verbatim.
<!--zh-->
长度为零时，链断言 `x`{.Agda} 在 `g`{.Agda} 的像之外，这就是左边的选项本身。
<!--ja-->
長さが零のとき、鎖は `x`{.Agda} が `g`{.Agda} の像の外にあると主張し、これは左の選択肢そのものである。
<!--/-->

```agda
    go (zero , c0) = ∣ inl c0 ∣₁
```

<!--en-->
At length `suc n`{.Agda}, the stored witness is a triple with `g y ≡ x`{.Agda}, `f z ≡ y`{.Agda} and a chain of length `n`{.Agda} for `z`{.Agda}. Composing the two paths through `g`{.Agda} gives `g (f z) ≡ x`{.Agda}, and `c-in`{.Agda} includes the shorter chain. The right alternative is the pair of `z`{.Agda}, that path and that proof, inside the truncation.
<!--zh-->
长度为 `suc n`{.Agda} 时，所存的见证是一个三元组，含有 `g y ≡ x`{.Agda}、`f z ≡ y`{.Agda} 以及 `z`{.Agda} 的长度为 `n`{.Agda} 的链。经 `g`{.Agda} 复合两条路径，得到 `g (f z) ≡ x`{.Agda}，而 `c-in`{.Agda} 把较短的链并入 `C`{.Agda}。右边的选项就是 `z`{.Agda}、这条路径和这个证明构成的序对，放在截断之内。
<!--ja-->
長さが `suc n`{.Agda} のとき、保存された証人は、`g y ≡ x`{.Agda}、`f z ≡ y`{.Agda}、そして `z`{.Agda} の長さ `n`{.Agda} の鎖からなる三つ組である。二つのパスを `g`{.Agda} を通して合成すると `g (f z) ≡ x`{.Agda} になり、`c-in`{.Agda} がより短い鎖を取り込む。右の選択肢は、`z`{.Agda}、そのパス、その証明の対であり、切り詰めの中に置かれる。
<!--/-->

```agda
    go (suc n , cs) = map₁ inr (map₁ (λ { (y , z , gy , fz , cz) →
        z , ((cong g fz ∙ gy) , c-in {x = z} {n = n} cz) }) cs)
```

<!--en-->
**Lemma** (`notC→imG`{.Agda}) An element outside `C`{.Agda} is in the image of `g`{.Agda}. This is the first tool of the logic of sheaves in place of excluded middle. Suppose `x`{.Agda} is not in `C`{.Agda}. Then `imG x`{.Agda} is irrefutable, because a refutation of it would put `x`{.Agda} in `C₀`{.Agda}, hence in `C`{.Agda} by `c-in`{.Agda}. Since `imG x`{.Agda} is null, applying nullness to `imG x`{.Agda} itself and the identity function yields a proof of `imG x`{.Agda}.
<!--zh-->
**引理** (`notC→imG`{.Agda}) `C`{.Agda} 之外的元素属于 `g`{.Agda} 的像。这是[层]{.term-ref #sheaf}的逻辑中代替排中律的第一个工具。设 `x`{.Agda} 不属于 `C`{.Agda}。那么 `imG x`{.Agda} 是不可反驳的，因为它的反驳会使 `x`{.Agda} 属于 `C₀`{.Agda}，从而由 `c-in`{.Agda} 属于 `C`{.Agda}。由于 `imG x`{.Agda} 是零化命题，把零化性应用于 `imG x`{.Agda} 自身和恒等函数，就得到 `imG x`{.Agda} 的证明。
<!--ja-->
**補題** (`notC→imG`{.Agda}) `C`{.Agda} の外の要素は `g`{.Agda} の像にある。これは排中律の代わりに層の論理が与える第一の道具である。`x`{.Agda} が `C`{.Agda} に属さないとする。すると `imG x`{.Agda} は反論不能である。その反駁があれば `x`{.Agda} は `C₀`{.Agda} に属し、したがって `c-in`{.Agda} により `C`{.Agda} に属するからである。`imG x`{.Agda} は零化命題なので、零化性を `imG x`{.Agda} 自身と恒等関数に適用すれば、`imG x`{.Agda} の証明が得られる。
<!--/-->

```agda
  notC→imG : {x : A} → ⟨ ¬ C x ⟩ → ⟨ imG x ⟩
  notC→imG {x} nC = nullImG x (imG x) (λ nI → nC (c-in {n = zero} nI)) (λ i → i)
```

<!--en-->
**Construction** (`ginv`{.Agda} `ginv-spec`{.Agda})

- `ginv`{.Agda} sends an element outside `C`{.Agda} to its preimage under `g`{.Agda}. This is a choice-free preimage: it is the first component of the proof of `imG x`{.Agda}, which is a fibre that injectivity makes unique.
- `ginv-spec`{.Agda} records that `g (ginv nC)`{.Agda} equals `x`{.Agda}, the second component of the same fibre.
<!--zh-->
**构造** (`ginv`{.Agda} `ginv-spec`{.Agda})

- `ginv`{.Agda} 把 `C`{.Agda} 之外的元素送到它在 `g`{.Agda} 下的原像。这是无需选择的原像：它是 `imG x`{.Agda} 的证明的第一分量，而单射性使这条纤维唯一。
- `ginv-spec`{.Agda} 记录 `g (ginv nC)`{.Agda} 等于 `x`{.Agda}，即同一条纤维的第二分量。
<!--ja-->
**構成** (`ginv`{.Agda} `ginv-spec`{.Agda})

- `ginv`{.Agda} は `C`{.Agda} の外の要素を、`g`{.Agda} による原像へ送る。これは選択を要しない原像であり、`imG x`{.Agda} の証明の第一成分である。単射性がこのファイバーを一意にしている。
- `ginv-spec`{.Agda} は、`g (ginv nC)`{.Agda} が `x`{.Agda} に等しいことを記録する。これは同じファイバーの第二成分である。
<!--/-->

```agda
  ginv : {x : A} → ⟨ ¬ C x ⟩ → B
  ginv nC = notC→imG nC .fst

  ginv-spec : {x : A} (nC : ⟨ ¬ C x ⟩) → g (ginv nC) ≡ x
  ginv-spec nC = notC→imG nC .snd
```

<!--en-->
**Construction** (`h`{.Agda}) The candidate bijection is defined relative to a decision of whether `x`{.Agda} is in `C`{.Agda}: it sends `x`{.Agda} to `f x`{.Agda} when `x`{.Agda} is in `C`{.Agda}, and to `ginv nC`{.Agda} when `nC`{.Agda} refutes it. Taking the decision as an explicit argument keeps the case analysis honest. The two lemmas that follow, injectivity and surjectivity relative to a decision, are combined with a decision supplied by the sheaf at the end of the section.
<!--zh-->
**构造** (`h`{.Agda}) 候选的双射是相对于「`x`{.Agda} 是否属于 `C`{.Agda}」的判定来定义的：当 `x`{.Agda} 属于 `C`{.Agda} 时把 `x`{.Agda} 送到 `f x`{.Agda}，当 `nC`{.Agda} 反驳它时送到 `ginv nC`{.Agda}。把判定作为显式参数，使分情形保持诚实。接下来的两个引理，即相对于判定的单射性和满射性，在本节末与由[层]{.term-ref #sheaf}提供的判定结合起来。
<!--ja-->
**構成** (`h`{.Agda}) 全単射の候補は、`x`{.Agda} が `C`{.Agda} に属するかの判定に相対的に定義される。`x`{.Agda} が `C`{.Agda} に属するときは `f x`{.Agda} へ、`nC`{.Agda} がそれを反駁するときは `ginv nC`{.Agda} へ送る。判定を明示的な引数にすることで、場合分けが正直に保たれる。続く二つの補題、すなわち判定に相対的な単射性と全射性は、この節の終わりで、層が与える判定と組み合わされる。
<!--/-->

```agda
  h : (x : A) → ⟨ C x ⟩ ⊎ ⟨ ¬ C x ⟩ → B
  h x (inl _) = f x
  h x (inr nC) = ginv nC
```

<!--en-->
**Lemma** (`h-inj`{.Agda}) For any decisions of the two elements, `h`{.Agda} is injective.
<!--zh-->
**引理** (`h-inj`{.Agda}) 对两个元素的任意判定，`h`{.Agda} 是单射。
<!--ja-->
**補題** (`h-inj`{.Agda}) 二つの要素の任意の判定について、`h`{.Agda} は単射である。
<!--/-->

```agda
  h-inj : (x x' : A) (dx : ⟨ C x ⟩ ⊎ ⟨ ¬ C x ⟩) (dx' : ⟨ C x' ⟩ ⊎ ⟨ ¬ C x' ⟩)
        → h x dx ≡ h x' dx' → x ≡ x'
```

<!--en-->
**Proof** There are four cases on the pair of decisions. When both elements are in `C`{.Agda}, `h`{.Agda} is `f`{.Agda} on both sides, and injectivity of `f`{.Agda} finishes the case.
<!--zh-->
**证明** 对两个判定的组合有四种情形。当两个元素都属于 `C`{.Agda} 时，`h`{.Agda} 在两边都是 `f`{.Agda}，由 `f`{.Agda} 的单射性完成这一情形。
<!--ja-->
**証明** 二つの判定の組について四つの場合がある。両方の要素が `C`{.Agda} に属するとき、`h`{.Agda} は両側で `f`{.Agda} であり、`f`{.Agda} の単射性でこの場合が終わる。
<!--/-->

```agda
  h-inj x x' (inl cx) (inl cx') e = fi x x' e
```

<!--en-->
When `x`{.Agda} is in `C`{.Agda} and `x'`{.Agda} is not, the hypothesis says `f x ≡ ginv nCx'`{.Agda}. Applying `g`{.Agda} and the spec of `ginv`{.Agda} gives `g (f x) ≡ x'`{.Agda}. Closure under `λ a → g (f a)`{.Agda} puts `g (f x)`{.Agda} in `C`{.Agda}, and transporting along this path puts `x'`{.Agda} in `C`{.Agda}, contradicting `nCx'`{.Agda}.
<!--zh-->
当 `x`{.Agda} 属于 `C`{.Agda} 而 `x'`{.Agda} 不属于时，假设说 `f x ≡ ginv nCx'`{.Agda}。应用 `g`{.Agda} 和 `ginv`{.Agda} 的规格，得到 `g (f x) ≡ x'`{.Agda}。对 `λ a → g (f a)`{.Agda} 封闭使 `g (f x)`{.Agda} 属于 `C`{.Agda}，沿这条路径传输使 `x'`{.Agda} 属于 `C`{.Agda}，与 `nCx'`{.Agda} 矛盾。
<!--ja-->
`x`{.Agda} が `C`{.Agda} に属し `x'`{.Agda} が属さないとき、仮定は `f x ≡ ginv nCx'`{.Agda} を述べる。`g`{.Agda} と `ginv`{.Agda} の仕様を適用すると `g (f x) ≡ x'`{.Agda} が得られる。`λ a → g (f a)`{.Agda} について閉じていることから `g (f x)`{.Agda} は `C`{.Agda} に属し、このパスに沿って輸送すると `x'`{.Agda} が `C`{.Agda} に属して、`nCx'`{.Agda} と矛盾する。
<!--/-->

```agda
  h-inj x x' (inl cx) (inr nCx') e =
    ⊥₀-rec (nCx' (subst (λ w → ⟨ C w ⟩) (cong g e ∙ ginv-spec nCx') (gf-closed {x = x} cx)))
```

<!--en-->
The mirror case, `x`{.Agda} outside `C`{.Agda} and `x'`{.Agda} inside, is symmetric: the transport runs along the reversed path and refutes `x`{.Agda} instead.
<!--zh-->
镜像情形，即 `x`{.Agda} 在 `C`{.Agda} 之外而 `x'`{.Agda} 在其中，是对称的：传输沿反转的路径进行，转而驳倒 `x`{.Agda}。
<!--ja-->
鏡像の場合、すなわち `x`{.Agda} が `C`{.Agda} の外にあり `x'`{.Agda} が中にある場合は対称である。輸送は逆にしたパスに沿って行われ、代わりに `x`{.Agda} を反駁する。
<!--/-->

```agda
  h-inj x x' (inr nCx) (inl cx') e =
    ⊥₀-rec (nCx (subst (λ w → ⟨ C w ⟩) (sym (cong g e) ∙ ginv-spec nCx) (gf-closed {x = x'} cx')))
```

<!--en-->
When both are outside `C`{.Agda}, `h`{.Agda} is `ginv`{.Agda} on both sides and the equation reads `ginv nCx ≡ ginv nCx'`{.Agda}. Applying `g`{.Agda} and chaining the two specs of `ginv`{.Agda} gives `x ≡ x'`{.Agda}. Injectivity is pure case analysis on the decisions.
<!--zh-->
当两者都在 `C`{.Agda} 之外时，`h`{.Agda} 在两边都是 `ginv`{.Agda}，等式读作 `ginv nCx ≡ ginv nCx'`{.Agda}。应用 `g`{.Agda} 并把 `ginv`{.Agda} 的两条规格相接，得到 `x ≡ x'`{.Agda}。单射性纯粹是对判定的分情形。
<!--ja-->
両方が `C`{.Agda} の外にあるとき、`h`{.Agda} は両側で `ginv`{.Agda} であり、等式は `ginv nCx ≡ ginv nCx'`{.Agda} となる。`g`{.Agda} を適用し、`ginv`{.Agda} の二つの仕様を連結すると `x ≡ x'`{.Agda} が得られる。単射性は判定についての場合分けだけである。
<!--/-->

```agda
  h-inj x x' (inr nCx) (inr nCx') e = sym (ginv-spec nCx) ∙ cong g e ∙ ginv-spec nCx'
```

<!--en-->
**Lemma** (`h-surj`{.Agda}) Surjectivity relative to a decision is stated for each `y`{.Agda} in `B`{.Agda}, with the decision taken on the element `g y`{.Agda} of `A`{.Agda}. The conclusion is a truncated existential of an element and a decision with `h x dx ≡ y`{.Agda}.
<!--zh-->
**引理** (`h-surj`{.Agda}) 相对于判定的满射性对 `B`{.Agda} 中每个 `y`{.Agda} 陈述，判定取在 `A`{.Agda} 的元素 `g y`{.Agda} 上。结论是一个元素与一个判定的被截断的存在量化，满足 `h x dx ≡ y`{.Agda}。
<!--ja-->
**補題** (`h-surj`{.Agda}) 判定に相対的な全射性は、`B`{.Agda} の各 `y`{.Agda} について、`A`{.Agda} の要素 `g y`{.Agda} に対する判定をとって述べられる。結論は、`h x dx ≡ y`{.Agda} をみたす要素と判定の、切り詰められた存在量化である。
<!--/-->

```agda
  h-surj : (y : B) (d : ⟨ C (g y) ⟩ ⊎ ⟨ ¬ C (g y) ⟩)
         → ∥ Σ[ x ∶ A ] Σ[ dx ∶ ⟨ C x ⟩ ⊎ ⟨ ¬ C x ⟩ ] (h x dx ≡ y) ∥₁
```

<!--en-->
**Proof** If `g y`{.Agda} is outside `C`{.Agda}, the preimage is `g y`{.Agda} itself. The map `h`{.Agda} sends it to `ginv (g y)`{.Agda}, and the spec of `ginv`{.Agda} together with injectivity of `g`{.Agda} identifies that value with `y`{.Agda}.
<!--zh-->
**证明** 若 `g y`{.Agda} 在 `C`{.Agda} 之外，则原像就是 `g y`{.Agda} 自身。映射 `h`{.Agda} 把它送到 `ginv (g y)`{.Agda}，由 `ginv`{.Agda} 的规格和 `g`{.Agda} 的单射性，这个值等于 `y`{.Agda}。
<!--ja-->
**証明** `g y`{.Agda} が `C`{.Agda} の外にあるなら、原像は `g y`{.Agda} 自身である。`h`{.Agda} はそれを `ginv (g y)`{.Agda} へ送り、`ginv`{.Agda} の仕様と `g`{.Agda} の単射性がその値を `y`{.Agda} と同一視する。
<!--/-->

```agda
  h-surj y (inr nCgy) = ∣ g y , inr nCgy , gi (ginv nCgy) y (ginv-spec nCgy) ∣₁
```

<!--en-->
If `g y`{.Agda} is in `C`{.Agda}, then `C-view`{.Agda} decomposes this membership into two alternatives. The first says that `g y`{.Agda} is outside the image of `g`{.Agda}, which `y`{.Agda} itself contradicts by `refl`{.Agda}. The second gives `z`{.Agda} in `C`{.Agda} with `g (f z) ≡ g y`{.Agda}. Then `z`{.Agda} is the preimage: `h`{.Agda} sends it to `f z`{.Agda}, and injectivity of `g`{.Agda} identifies `f z`{.Agda} with `y`{.Agda}. The witnesses are packaged in one truncation.
<!--zh-->
若 `g y`{.Agda} 属于 `C`{.Agda}，则 `C-view`{.Agda} 把这个成员关系分解为两个选项。第一个说 `g y`{.Agda} 在 `g`{.Agda} 的像之外，而 `y`{.Agda} 自身以 `refl`{.Agda} 与之矛盾。第二个给出属于 `C`{.Agda} 的 `z`{.Agda}，满足 `g (f z) ≡ g y`{.Agda}。于是 `z`{.Agda} 就是原像：`h`{.Agda} 把它送到 `f z`{.Agda}，而 `g`{.Agda} 的单射性使 `f z`{.Agda} 与 `y`{.Agda} 相等。见证被包装在同一个截断之中。
<!--ja-->
`g y`{.Agda} が `C`{.Agda} に属するなら、`C-view`{.Agda} がこの帰属を二つの選択肢に分解する。第一は、`g y`{.Agda} が `g`{.Agda} の像の外にあるというもので、`y`{.Agda} 自身が `refl`{.Agda} によってそれと矛盾する。第二は、`g (f z) ≡ g y`{.Agda} をみたす `C`{.Agda} の `z`{.Agda} を与える。すると `z`{.Agda} が原像である。`h`{.Agda} はそれを `f z`{.Agda} へ送り、`g`{.Agda} の単射性が `f z`{.Agda} を `y`{.Agda} と同一視する。証人は一つの切り詰めの中に包まれる。
<!--/-->

```agda
  h-surj y (inl cgy) = rec₁ squash₁
    (λ { (inl c0) → ⊥₀-rec (c0 (y , refl)) ; (inr (z , gfy , cz)) → ∣ z , inl cz , gi (f z) y gfy ∣₁ })
    (C-view {x = g y} cgy)
```

<!--en-->
**Construction** (`ĥ`{.Agda}) The map `h`{.Agda} was defined relative to a decision, yet the theorem needs a single function on `A`{.Agda}. The second tool of the logic of sheaves supplies it. The type `B`{.Agda} is a sheaf, so `caseSheaf`{.Agda} produces an element of `B`{.Agda} by cases on `C x`{.Agda}: `f x`{.Agda} if `x`{.Agda} is in `C`{.Agda} and `ginv`{.Agda} of the refutation otherwise. The decision of `C x`{.Agda} need not be available. It is glued along the irrefutable proposition that says `C x`{.Agda} is decided.
<!--zh-->
**构造** (`ĥ`{.Agda}) 映射 `h`{.Agda} 是相对于判定定义的，而定理需要的是 `A`{.Agda} 上的单个函数。[层]{.term-ref #sheaf}的逻辑的第二个工具提供了它。类型 `B`{.Agda} 是[层]{.term-ref #sheaf}，所以 `caseSheaf`{.Agda} 通过对 `C x`{.Agda} 分情形产生 `B`{.Agda} 的一个元素：若 `x`{.Agda} 属于 `C`{.Agda} 则是 `f x`{.Agda}，否则是该反驳的 `ginv`{.Agda}。`C x`{.Agda} 的判定不必已经具备。它沿着表示「`C x`{.Agda} 已被判定」的不可反驳命题粘合。
<!--ja-->
**構成** (`ĥ`{.Agda}) 写像 `h`{.Agda} は判定に相対的に定義されたが、定理が必要とするのは `A`{.Agda} 上の単一の関数である。層の論理の第二の道具がそれを与える。型 `B`{.Agda} は層なので、`caseSheaf`{.Agda} は `C x`{.Agda} についての場合分けで `B`{.Agda} の要素を作る。`x`{.Agda} が `C`{.Agda} に属すれば `f x`{.Agda}、そうでなければその反駁の `ginv`{.Agda} である。`C x`{.Agda} の判定が手元にある必要はない。それは `C x`{.Agda} が判定されていることを表す反論不能な命題に沿って貼り合わされる。
<!--/-->

```agda
  ĥ : A → B
  ĥ x = caseSheaf (C x) sB (λ _ → f x) ginv
```

<!--en-->
**Lemma** (`ĥ≡h`{.Agda}) For any decision of `x`{.Agda}, the map `ĥ`{.Agda} agrees with `h`{.Agda}. If the decision is positive, this is the gluing law `caseSheaf-yes`{.Agda}, and if it is a refutation, it is `caseSheaf-no`{.Agda}.
<!--zh-->
**引理** (`ĥ≡h`{.Agda}) 对 `x`{.Agda} 的任意判定，映射 `ĥ`{.Agda} 与 `h`{.Agda} 一致。若判定为肯定，这是粘合律 `caseSheaf-yes`{.Agda}；若是反驳，则是 `caseSheaf-no`{.Agda}。
<!--ja-->
**補題** (`ĥ≡h`{.Agda}) `x`{.Agda} の任意の判定について、写像 `ĥ`{.Agda} は `h`{.Agda} と一致する。判定が肯定なら貼り合わせの法則 `caseSheaf-yes`{.Agda} であり、反駁なら `caseSheaf-no`{.Agda} である。
<!--/-->

```agda
  ĥ≡h : (x : A) (dx : ⟨ C x ⟩ ⊎ ⟨ ¬ C x ⟩) → ĥ x ≡ h x dx
  ĥ≡h x (inl c) = caseSheaf-yes (C x) sB (λ _ → f x) ginv c
  ĥ≡h x (inr n) = caseSheaf-no (C x) sB (λ _ → f x) ginv n
```

<!--en-->
**Lemma** (`ĥ-inj`{.Agda}) The map `ĥ`{.Agda} is injective.
<!--zh-->
**引理** (`ĥ-inj`{.Agda}) 映射 `ĥ`{.Agda} 是单射。
<!--ja-->
**補題** (`ĥ-inj`{.Agda}) 写像 `ĥ`{.Agda} は単射である。
<!--/-->

```agda
  ĥ-inj : (x x' : A) → ĥ x ≡ ĥ x' → x ≡ x'
```

<!--en-->
**Proof** The goal is an equation in the set `A`{.Agda}, a proposition that is null because `A`{.Agda} is a sheaf. So it suffices to have decisions of `x`{.Agda} and `x'`{.Agda} merely in the sense of the sheaf existential, and that is available for free: the proposition saying that a decision exists is irrefutable, and `irrefutable♯`{.Agda} turns it into an element of the sheaf existential. We eliminate the two sheaf existentials with `rec♯`{.Agda} into the null proposition of the equation.
<!--zh-->
**证明** 目标是集合 `A`{.Agda} 中的等式，它是命题，并且因为 `A`{.Agda} 是[层]{.term-ref #sheaf}而是零化命题。所以只需要在层化存在量化的意义下得到 `x`{.Agda} 与 `x'`{.Agda} 的判定，而这是免费的：说判定存在的命题是不可反驳的，`irrefutable♯`{.Agda} 把它变成层化存在量化的元素。我们用 `rec♯`{.Agda} 把这两个层化存在量化消去到该等式的零化命题中。
<!--ja-->
**証明** 目標は集合 `A`{.Agda} の等式であり、命題で、`A`{.Agda} が層なので零化命題でもある。したがって `x`{.Agda} と `x'`{.Agda} の判定が層化存在量化の意味で得られれば足り、それは無償で得られる。判定が存在すると述べる命題は反論不能であり、`irrefutable♯`{.Agda} がそれを層化存在量化の要素に変える。二つの層化存在量化を `rec♯`{.Agda} で、その等式の零化命題へ除去する。
<!--/-->

```agda
  ĥ-inj x x' e = rec♯ Eq nullEq
```

<!--en-->
With the two decisions in hand, `ĥ≡h`{.Agda} converts the hypothesis about `ĥ`{.Agda} into the same hypothesis about `h`{.Agda}, and `h-inj`{.Agda} concludes.
<!--zh-->
有了两个判定，`ĥ≡h`{.Agda} 把关于 `ĥ`{.Agda} 的假设转化为关于 `h`{.Agda} 的同一假设，`h-inj`{.Agda} 得出结论。
<!--ja-->
二つの判定が手元にあれば、`ĥ≡h`{.Agda} が `ĥ`{.Agda} についての仮定を `h`{.Agda} についての同じ仮定に変え、`h-inj`{.Agda} が結論を与える。
<!--/-->

```agda
    (λ dx → rec♯ Eq nullEq (λ dx' → h-inj x x' dx dx' (sym (ĥ≡h x dx) ∙ e ∙ ĥ≡h x' dx'))
                 (irrefutable♯ (decProp (C x')) (irrefutableDec (C x')) ∣_∣♯))
```

<!--en-->
The decision of `x`{.Agda} is the outer scrutinee, obtained from `irrefutable♯`{.Agda} in the same way.
<!--zh-->
`x`{.Agda} 的判定是外层的被检视对象，同样由 `irrefutable♯`{.Agda} 得到。
<!--ja-->
`x`{.Agda} の判定は外側の検査される項であり、同じように `irrefutable♯`{.Agda} から得られる。
<!--/-->

```agda
    (irrefutable♯ (decProp (C x)) (irrefutableDec (C x)) ∣_∣♯)
```

<!--en-->
The equation to be proved lives in `A`{.Agda}, a set and a sheaf. Its propositionhood comes from `setA`{.Agda}, and its nullness from `sepSheaf`{.Agda}: elements that agree under an irrefutable hypothesis are equal.
<!--zh-->
要证的等式在 `A`{.Agda} 中，`A`{.Agda} 既是集合又是[层]{.term-ref #sheaf}。它的命题性来自 `setA`{.Agda}，零化性来自 `sepSheaf`{.Agda}：在不可反驳的假设之下一致的元素是相等的。
<!--ja-->
証明すべき等式は、集合であり層でもある `A`{.Agda} の中にある。その命題性は `setA`{.Agda} から、零化性は `sepSheaf`{.Agda} から来る。反論不能な仮定のもとで一致する要素は等しい。
<!--/-->

```agda
    where
    Eq : hProp ℓ
    Eq = (x ≡ x') , setA x x'
    nullEq : isNull ℓ Eq
    nullEq P d k = sepSheaf sA P d x x' k
```

<!--en-->
**Lemma** (`ĥ-surj`{.Agda}) For each `y`{.Agda} in `B`{.Agda}, some `x`{.Agda} with `ĥ x ≡ y`{.Agda} exists in the sense of the sheaf existential.
<!--zh-->
**引理** (`ĥ-surj`{.Agda}) 对 `B`{.Agda} 中每个 `y`{.Agda}，在层化存在量化的意义下存在 `x`{.Agda} 使 `ĥ x ≡ y`{.Agda}。
<!--ja-->
**補題** (`ĥ-surj`{.Agda}) `B`{.Agda} の各 `y`{.Agda} について、層化存在量化の意味で、`ĥ x ≡ y`{.Agda} をみたす `x`{.Agda} が存在する。
<!--/-->

```agda
  ĥ-surj : (y : B) → ∥ Σ[ x ∶ A ] (ĥ x ≡ y) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The decision of `C (g y)`{.Agda} is again available in the sheaf existential, and `bind♯`{.Agda} extracts it. Then `h-surj`{.Agda} gives a truncated triple, and the sheaf existential is a proposition by `squash♯`{.Agda}, so the truncation can be eliminated into it. The equation `ĥ≡h`{.Agda} replaces the value of `h`{.Agda} by that of `ĥ`{.Agda}.
<!--zh-->
**证明** `C (g y)`{.Agda} 的判定在层化存在量化中同样可得，`bind♯`{.Agda} 把它取出。然后 `h-surj`{.Agda} 给出一个被截断的三元组，而层化存在量化由 `squash♯`{.Agda} 是命题，所以可以把截断消去到其中。等式 `ĥ≡h`{.Agda} 把 `h`{.Agda} 的值换成 `ĥ`{.Agda} 的值。
<!--ja-->
**証明** `C (g y)`{.Agda} の判定は、ここでも層化存在量化の中で得られ、`bind♯`{.Agda} がそれを取り出す。そのうえで `h-surj`{.Agda} が切り詰められた三つ組を与え、層化存在量化は `squash♯`{.Agda} により命題なので、切り詰めをその中へ除去できる。等式 `ĥ≡h`{.Agda} が `h`{.Agda} の値を `ĥ`{.Agda} の値に取り替える。
<!--/-->

```agda
  ĥ-surj y = bind♯ (irrefutable♯ (decProp (C (g y))) (irrefutableDec (C (g y))) ∣_∣♯) λ d →
    rec₁ squash♯ (λ t → ∣ t .fst , ĥ≡h (t .fst) (t .snd .fst) ∙ t .snd .snd ∣♯) (h-surj y d)
```

</div>
</details>

<!--en-->
## The theorem for presentations

The abstract construction now applies to the cumulative hierarchy. Each set `a`{.Agda} of `V♯`{.Agda} has a presentation `⟪ a ⟫`{.Agda}, the small type of its members, and the presentation is a set and a sheaf at level `ℓ`{.Agda}, by `isSet⟪⟫`{.Agda} and `isSheaf⟪⟫`{.Agda}. These are the structures the module `Bernstein`{.Agda} asks of its types, so the theorem for presentations is one instantiation.

**Theorem** (`cantor-bernstein`{.Agda}) Given injections `f`{.Agda} from `⟪ a ⟫`{.Agda} to `⟪ b ⟫`{.Agda} and `g`{.Agda} from `⟪ b ⟫`{.Agda} to `⟪ a ⟫`{.Agda}, each with its injectivity proof, there is a function `h`{.Agda} from `⟪ a ⟫`{.Agda} to `⟪ b ⟫`{.Agda} that is injective and is surjective in the sense of the sheaf existential. The result is an explicit dependent triple. Injectivity is honest data, while surjectivity is only an existence statement, which mirrors the abstract construction.
<!--zh-->
## 呈现上的定理

抽象的构造现在应用到累积层级上。`V♯`{.Agda} 的每个集合 `a`{.Agda} 有呈现 `⟪ a ⟫`{.Agda}，即其成员的小类型，由 `isSet⟪⟫`{.Agda} 与 `isSheaf⟪⟫`{.Agda}，这个呈现是等级 `ℓ`{.Agda} 的集合，也是[层]{.term-ref #sheaf}。这些正是模块 `Bernstein`{.Agda} 对其类型的要求，所以呈现上的定理就是一次实例化。

**定理** (`cantor-bernstein`{.Agda}) 给定从 `⟪ a ⟫`{.Agda} 到 `⟪ b ⟫`{.Agda} 的单射 `f`{.Agda} 与从 `⟪ b ⟫`{.Agda} 到 `⟪ a ⟫`{.Agda} 的单射 `g`{.Agda}，各自带有单射性证明，则存在从 `⟪ a ⟫`{.Agda} 到 `⟪ b ⟫`{.Agda} 的函数 `h`{.Agda}，它是单射，并且在层化存在量化的意义下是满射。结果是一个显式的依值三元组。单射性是真正的数据，而满射性只是存在陈述，这与抽象构造一致。
<!--ja-->
## 提示に対する定理

抽象的な構成を累積階層に適用する。`V♯`{.Agda} の各集合 `a`{.Agda} は提示 `⟪ a ⟫`{.Agda}、すなわちその要素の小さな型をもち、`isSet⟪⟫`{.Agda} と `isSheaf⟪⟫`{.Agda} により、この提示はレベル `ℓ`{.Agda} の集合であり層でもある。これらはモジュール `Bernstein`{.Agda} がその型に求める構造なので、提示に対する定理は一つの具体化である。

**定理** (`cantor-bernstein`{.Agda}) `⟪ a ⟫`{.Agda} から `⟪ b ⟫`{.Agda} への単射 `f`{.Agda} と `⟪ b ⟫`{.Agda} から `⟪ a ⟫`{.Agda} への単射 `g`{.Agda} が、それぞれ単射性の証明とともに与えられたとき、`⟪ a ⟫`{.Agda} から `⟪ b ⟫`{.Agda} への関数 `h`{.Agda} で、単射であり、層化存在量化の意味で全射であるものが存在する。結果は明示的な依存三つ組である。単射性は本物のデータであり、全射性は存在の主張にすぎず、これは抽象的な構成を映している。
<!--/-->

```agda
cantor-bernstein : (a b : V♯) (f : ⟪ a ⟫ → ⟪ b ⟫)
    → ((x y : ⟪ a ⟫) → f x ≡ f y → x ≡ y)
    → (g : ⟪ b ⟫ → ⟪ a ⟫) → ((x y : ⟪ b ⟫) → g x ≡ g y → x ≡ y)
```

<!--en-->
The result type consists of the function, its injectivity as a proposition-valued component, and surjectivity as a sheaf existential for each `y`{.Agda} of `⟪ b ⟫`{.Agda}.
<!--zh-->
结果类型由函数、作为命题值分量的单射性，以及对 `⟪ b ⟫`{.Agda} 的每个 `y`{.Agda} 的层化存在量化形式的满射性组成。
<!--ja-->
結果の型は、関数、命題に値をとる成分としての単射性、`⟪ b ⟫`{.Agda} の各 `y`{.Agda} についての層化存在量化としての全射性からなる。
<!--/-->

```agda
    → Σ[ h ∶ (⟪ a ⟫ → ⟪ b ⟫) ]
        (((x y : ⟪ a ⟫) → h x ≡ h y → x ≡ y)
      × ((y : ⟪ b ⟫) → ∥ Σ[ x ∶ ⟪ a ⟫ ] (h x ≡ y) ∥♯[ ℓ ]))
```

<!--en-->
**Proof** Instantiate the module `Bernstein`{.Agda} at `A = ⟪ a ⟫`{.Agda} and `B = ⟪ b ⟫`{.Agda}, with the set and sheaf structures of the presentations and the two injections passed through unchanged. The components `ĥ`{.Agda}, `ĥ-inj`{.Agda} and `ĥ-surj`{.Agda} assemble the triple, and all the work of the construction is reused without modification.
<!--zh-->
**证明** 在 `A = ⟪ a ⟫`{.Agda} 与 `B = ⟪ b ⟫`{.Agda} 处实例化模块 `Bernstein`{.Agda}，呈现的集合与[层]{.term-ref #sheaf}结构以及两个单射原样传入。分量 `ĥ`{.Agda}、`ĥ-inj`{.Agda} 与 `ĥ-surj`{.Agda} 组装出三元组，构造的全部工作都原样重用。
<!--ja-->
**証明** モジュール `Bernstein`{.Agda} を `A = ⟪ a ⟫`{.Agda} と `B = ⟪ b ⟫`{.Agda} で具体化し、提示の集合と層の構造と二つの単射をそのまま渡す。成分 `ĥ`{.Agda}、`ĥ-inj`{.Agda}、`ĥ-surj`{.Agda} が三つ組を組み立て、構成のすべての作業が変更なしに再利用される。
<!--/-->

```agda
cantor-bernstein a b f fi g gi = M.ĥ , (M.ĥ-inj , M.ĥ-surj)
  where
  module M = Bernstein (isSet⟪⟫ a) (isSheaf⟪⟫ a) (isSheaf⟪⟫ b) f fi g gi
```

<!--en-->
## Mutual injections

The theorem above fixes the member types of `V♯`{.Agda}. A more reusable form keeps the setting abstract: a carrier `C`{.Agda} of codes, an assignment `P`{.Agda} of a small type to each code, and a relation `R a b`{.Agda} saying that `a`{.Agda} codes an injection from `P a`{.Agda} to `P b`{.Agda}. What ties the abstraction to the construction is the readback `read`{.Agda}: from an inhabitant of `R a b`{.Agda} it extracts an actual function together with its injectivity proof.

The parameters spell out the strength required. The carrier `C`{.Agda} lives at its own level `ℓ₁`{.Agda} and the relation `R`{.Agda} at `ℓ₂`{.Agda}, so codes and their relations need not be small. What must be small is each `P a`{.Agda}, which lives at the level `ℓ`{.Agda} and is assumed to be a set and a sheaf there. Nothing about `R`{.Agda} is assumed beyond the readback, so the extracted injection is honest data, not a truncated existence.
<!--zh-->
## 互相的单射

上面的定理固定了 `V♯`{.Agda} 的成员类型。更便于重用的形式让情形保持抽象：一个编码的载体 `C`{.Agda}，一个给每个编码指派小类型的 `P`{.Agda}，以及一个关系 `R a b`{.Agda}，它说 `a`{.Agda} 编码一个从 `P a`{.Agda} 到 `P b`{.Agda} 的单射。把抽象与构造联系起来的是读回 `read`{.Agda}：从 `R a b`{.Agda} 的一个居留者取出一个实际的函数及其单射性证明。

参数明确了所需的强度。载体 `C`{.Agda} 住在自己的等级 `ℓ₁`{.Agda}，关系 `R`{.Agda} 住在 `ℓ₂`{.Agda}，所以编码和它们的关系不必是小的。必须是小的是每个 `P a`{.Agda}，它住在等级 `ℓ`{.Agda}，并假设在那里是集合也是[层]{.term-ref #sheaf}。除读回之外，对 `R`{.Agda} 不作任何假设，所以取出的单射是真正的数据，而不是被截断的存在。
<!--ja-->
## 相互の単射

上の定理は `V♯`{.Agda} の要素の型を固定している。より再利用しやすい形は、設定を抽象的に保つ。符号の台 `C`{.Agda}、各符号に小さな型を割り当てる `P`{.Agda}、そして `a`{.Agda} が `P a`{.Agda} から `P b`{.Agda} への単射を符号化することを述べる関係 `R a b`{.Agda} である。抽象を構成に結びつけるのは読み戻し `read`{.Agda} であり、`R a b`{.Agda} の住人から実際の関数とその単射性の証明を取り出す。

引数は必要な強さをはっきり示す。台 `C`{.Agda} は自分のレベル `ℓ₁`{.Agda} に、関係 `R`{.Agda} は `ℓ₂`{.Agda} に住むので、符号とその関係は小さくなくてよい。小さくなければならないのは各 `P a`{.Agda} で、それはレベル `ℓ`{.Agda} に住み、そこで集合であり層であると仮定される。読み戻し以外に `R`{.Agda} について何も仮定しないので、取り出される単射は本物のデータであり、切り詰められた存在ではない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module MutualInj {ℓ₁ ℓ₂ : Level} (C : Type ℓ₁) (P : C → Type ℓ)
    (R : (a b : C) → Type ℓ₂)
    (setP : (a : C) → isSet (P a)) (sheafP : (a : C) → isSheaf ℓ (P a))
    (read : (a b : C) → R a b
          → Σ[ f ∶ (P a → P b) ] ((x y : P a) → f x ≡ f y → x ≡ y)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Theorem** (`mutual→bijection`{.Agda}) The first entry point takes the two coded injections as explicit arguments. From a forward code in `R a b`{.Agda} and a backward code in `R b a`{.Agda}, it returns the bijection between `P a`{.Agda} and `P b`{.Agda} as a triple, in the shape of the preceding theorem. The statement quantifies over inhabitants of the relation, not over their truncation, so the codes are available as data throughout.
<!--zh-->
**定理** (`mutual→bijection`{.Agda}) 第一个入口把两个编码单射作为显式参数。由 `R a b`{.Agda} 中的一个正向编码和 `R b a`{.Agda} 中的一个反向编码，它以上一个定理的形状，返回 `P a`{.Agda} 与 `P b`{.Agda} 之间的双射三元组。这个陈述是对关系的居留者量化，而不是对它们的截断量化，所以编码始终可作为数据使用。
<!--ja-->
**定理** (`mutual→bijection`{.Agda}) 第一の入口は、二つの符号化された単射を明示的な引数としてとる。`R a b`{.Agda} の順方向の符号と `R b a`{.Agda} の逆方向の符号から、直前の定理と同じ形で、`P a`{.Agda} と `P b`{.Agda} の間の全単射を三つ組として返す。主張は関係の住人に対して量化されており、その切り詰めに対してではないので、符号は終始データとして使える。
<!--/-->

```agda
  mutual→bijection : (a b : C) → R a b → R b a
    → Σ[ h ∶ (P a → P b) ]
        (((x y : P a) → h x ≡ h y → x ≡ y)
      × ((y : P b) → ∥ Σ[ x ∶ P a ] (h x ≡ y) ∥♯[ ℓ ]))
```

<!--en-->
**Proof** The definition instantiates the module `Bernstein`{.Agda} at `A = P a`{.Agda} and `B = P b`{.Agda}, and this is where the readback is spent. The forward code is unpacked by `read a b`{.Agda} into its function and injectivity proof, and the backward code likewise with the roles of `a`{.Agda} and `b`{.Agda} exchanged. The set and sheaf structures of the presentations come from `setP a`{.Agda}, `sheafP a`{.Agda} and `sheafP b`{.Agda}. What reaches `Bernstein`{.Agda} are genuine injections, and everything proved there applies unchanged.
<!--zh-->
**证明** 这个定义在 `A = P a`{.Agda} 与 `B = P b`{.Agda} 处实例化模块 `Bernstein`{.Agda}，读回就在这里被用掉。正向编码由 `read a b`{.Agda} 拆成它的函数和单射性证明，反向编码同样，只是 `a`{.Agda} 与 `b`{.Agda} 的角色交换。集合与[层]{.term-ref #sheaf}的结构来自 `setP a`{.Agda}、`sheafP a`{.Agda} 与 `sheafP b`{.Agda}。到达 `Bernstein`{.Agda} 的是真正的单射，那里证明的一切原样适用。
<!--ja-->
**証明** この定義はモジュール `Bernstein`{.Agda} を `A = P a`{.Agda} と `B = P b`{.Agda} で具体化し、読み戻しが使われるのはここである。順方向の符号は `read a b`{.Agda} によって関数と単射性の証明に開かれ、逆方向の符号も `a`{.Agda} と `b`{.Agda} の役割を入れ替えて同様に開かれる。集合と層の構造は `setP a`{.Agda}、`sheafP a`{.Agda}、`sheafP b`{.Agda} から来る。`Bernstein`{.Agda} に届くのは本物の単射であり、そこで証明されたことはそのまま適用できる。
<!--/-->

```agda
  mutual→bijection a b fwd bwd = M.ĥ , (M.ĥ-inj , M.ĥ-surj)
    where
    module M = Bernstein (setP a) (sheafP a) (sheafP b)
      (read a b fwd .fst) (read a b fwd .snd)
      (read b a bwd .fst) (read b a bwd .snd)
```

<!--en-->
**Theorem** (`∃bijection`{.Agda}) The second entry point weakens the input to mere existence: instead of codes, it receives truncated statements that such codes exist. The conclusion is weakened accordingly. The bijection statement itself is truncated, and surjectivity was already a sheaf existential inside it. So the final type asserts that a bijection merely exists, not that any particular one can be named. The weakening is irreversible, since a truncated input can be eliminated only into a proposition.
<!--zh-->
**定理** (`∃bijection`{.Agda}) 第二个入口把输入减弱为仅仅存在：它接收的不是编码，而是「这样的编码存在」的被截断陈述。结论也相应减弱。双射陈述本身被截断，而满射性在其内部原本就是层化存在量化。所以最终类型断言的是双射仅仅存在，而不是能指出某个具体的双射。这种减弱是不可逆的，因为被截断的输入只能消去到命题中。
<!--ja-->
**定理** (`∃bijection`{.Agda}) 第二の入口は入力を単なる存在に弱める。符号ではなく、そのような符号が存在するという切り詰められた主張を受け取る。結論もそれに応じて弱まる。全単射の主張自体が切り詰められ、全射性はその内部ですでに層化存在量化だった。したがって最終的な型が主張するのは全単射が単に存在することであり、特定のものを名指せることではない。この弱化は不可逆である。切り詰められた入力は命題へしか除去できないからである。
<!--/-->

```agda
  ∃bijection : (a b : C) → ∥ R a b ∥₁ → ∥ R b a ∥₁
    → ∥ Σ[ h ∶ (P a → P b) ]
        (((x y : P a) → h x ≡ h y → x ≡ y)
      × ((y : P b) → ∥ Σ[ x ∶ P a ] (h x ≡ y) ∥♯[ ℓ ])) ∥₁
```

<!--en-->
**Proof** The proof nests two eliminations of truncations. Eliminating the forward statement yields a code, and eliminating the backward statement yields another. The target of the inner elimination is the truncation of the whole bijection statement, which is a proposition, so producing the explicit triple with `mutual→bijection`{.Agda} and injecting it into the truncation is legitimate. The order of the two eliminations does not matter, since both targets are propositions.
<!--zh-->
**证明** 证明嵌套了两次截断的消去。消去正向陈述得到一个编码，消去反向陈述得到另一个。内层消去的目标是整个双射陈述的截断，它是命题，所以用 `mutual→bijection`{.Agda} 产生显式的三元组并把它注入截断是合法的。两次消去的先后无关紧要，因为两个目标都是命题。
<!--ja-->
**証明** 証明は切り詰めの除去を二重に入れ子にする。順方向の主張を除去すると符号が一つ得られ、逆方向の主張を除去するともう一つ得られる。内側の除去の目標は全単射の主張全体の切り詰めであり、それは命題なので、`mutual→bijection`{.Agda} で明示的な三つ組を作ってそれを切り詰めへ入れることは正当である。二つの除去の順序は問題にならない。どちらの目標も命題だからである。
<!--/-->

```agda
  ∃bijection a b fwd bwd = rec₁ squash₁
    (λ w → rec₁ squash₁ (λ w' → ∣ mutual→bijection a b w w' ∣₁) bwd)
    fwd
```

</div>
</details>

<!--en-->
## Recap

The chapter proves the Cantor–Schröder–Bernstein theorem for sheaves. Under injections in both directions, the module `Bernstein`{.Agda} sorts the elements of `A`{.Agda} by the class `C`{.Agda}, built from the chains `Cₙ`{.Agda} that start outside the image `imG`{.Agda}, and shows that the class is closed under `λ a → g (f a)`{.Agda} (`gf-closed`{.Agda}) and viewed one step back (`C-view`{.Agda}). The two classical uses of excluded middle are replaced by tools of the logic of sheaves: the stability of the null proposition `imG`{.Agda} gives preimages outside `C`{.Agda} (`notC→imG`{.Agda}, `ginv`{.Agda}), and the gluing of a case distinction in a sheaf (`caseSheaf`{.Agda}) turns the decision-relative map `h`{.Agda} into the single map `ĥ`{.Agda}, which is injective (`ĥ-inj`{.Agda}) and surjective in the sense of the sheaf existential (`ĥ-surj`{.Agda}). The theorem `cantor-bernstein`{.Agda} instantiates this at the presentations of two sets of `V♯`{.Agda}, and `MutualInj`{.Agda} packages it for any family of presented types, with mutual coded injections as data (`mutual→bijection`{.Agda}) or merely (`∃bijection`{.Agda}).
<!--zh-->
## 小结

本章对[层]{.term-ref #sheaf}证明 Cantor–Schröder–Bernstein 定理。在两个方向都有单射的条件下，模块 `Bernstein`{.Agda} 按类 `C`{.Agda} 对 `A`{.Agda} 的元素分类，这个类由从像 `imG`{.Agda} 之外开始的链 `Cₙ`{.Agda} 构成，并证明它对 `λ a → g (f a)`{.Agda} 封闭 (`gf-closed`{.Agda})，且可向后看一步 (`C-view`{.Agda})。排中律的两处经典用法被[层]{.term-ref #sheaf}的逻辑的工具所取代：零化命题 `imG`{.Agda} 的稳定性给出 `C`{.Agda} 之外的原像 (`notC→imG`{.Agda}、`ginv`{.Agda})，[层]{.term-ref #sheaf}中分情形的粘合 (`caseSheaf`{.Agda}) 把相对于判定的映射 `h`{.Agda} 变成单个映射 `ĥ`{.Agda}，它是单射 (`ĥ-inj`{.Agda})，并在层化存在量化的意义下是满射 (`ĥ-surj`{.Agda})。定理 `cantor-bernstein`{.Agda} 把这一切实例化到 `V♯`{.Agda} 中两个集合的呈现上，而 `MutualInj`{.Agda} 把它打包，适用于任何由呈现给出的类型族，互相的编码单射可以作为数据 (`mutual→bijection`{.Agda})，也可以只是存在 (`∃bijection`{.Agda})。
<!--ja-->
## まとめ

本章は層に対して Cantor–Schröder–Bernstein の定理を証明する。両方向に単射があるとき、モジュール `Bernstein`{.Agda} は像 `imG`{.Agda} の外から始まる鎖 `Cₙ`{.Agda} から作られる類 `C`{.Agda} によって `A`{.Agda} の要素を分け、この類が `λ a → g (f a)`{.Agda} について閉じていること (`gf-closed`{.Agda}) と、一歩後ろを見られること (`C-view`{.Agda}) を示す。排中律の二つの古典的な使い方は、層の論理の道具に置き換えられる。零化命題 `imG`{.Agda} の安定性が `C`{.Agda} の外の原像を与え (`notC→imG`{.Agda}、`ginv`{.Agda})、層の中での場合分けの貼り合わせ (`caseSheaf`{.Agda}) が判定に相対的な写像 `h`{.Agda} を単一の写像 `ĥ`{.Agda} に変える。それは単射であり (`ĥ-inj`{.Agda})、層化存在量化の意味で全射である (`ĥ-surj`{.Agda})。定理 `cantor-bernstein`{.Agda} はこれを `V♯`{.Agda} の二つの集合の提示で具体化し、`MutualInj`{.Agda} は提示で与えられる任意の型の族に対してまとめ、相互の符号化された単射をデータとして (`mutual→bijection`{.Agda})、あるいは単なる存在として (`∃bijection`{.Agda}) 扱う。
<!--/-->
