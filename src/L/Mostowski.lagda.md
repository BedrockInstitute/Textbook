```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Collapsing a transitive well-founded relation
<!--zh-->
# 传递良基关系的塌缩
<!--ja-->
# 推移的な整礎関係の崩壊
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter forms the Mostowski collapse of a small type with a well-founded transitive relation. The function `col`{.Agda}, defined by recursion on the relation, sends each point to the set of the collapse values of its predecessors; the chapter shows that membership between collapse values is exactly the relation (`col-in`{.Agda}, `col-out`{.Agda}) and that every collapse value is an ordinal (`col-ord`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
本章对带有良基传递关系的小类型构造 Mostowski 塌缩。函数 `col`{.Agda} 沿该关系递归地定义，把每个点送到其各前驱的塌缩值所构成的集合；本章证明塌缩值之间的成员关系恰好就是该关系 (`col-in`{.Agda}、`col-out`{.Agda})，并证明每个塌缩值都是序数 (`col-ord`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
本章は、整礎で推移的な関係をもつ小さい型に対して Mostowski 崩壊を構成する。関数 `col`{.Agda} はその関係に沿った再帰で定義され、各点をその前者たちの崩壊値の集合に送る。崩壊値の間の帰属関係がちょうどその関係であること (`col-in`{.Agda}、`col-out`{.Agda}) と、すべての崩壊値が順序数であること (`col-ord`{.Agda}) を示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。Ω♯ リサイズは、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module L.Mostowski {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_]; ∣_∣♯; rec♯; map♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import Base.SheafAccessibility using ( module Sheafified )
open import V.Hierarchy {ℓ} using ( V♯; sett; trunc; 𝒮̃ᵥ; isSheafV♯ )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; IsOrdₚ; nullIsOrd; isTransV; isTransVₚ; nullIsTransV )
```

<!--en-->
## The collapse of a relation

How much set-theoretic structure does a relation carry on its own? Fix a small type `A`{.Agda} with a transitive relation `_≺_`{.Agda} that is well-founded in the sense of sheafified accessibility. Mostowski's answer is that the relation alone determines a function `col : A → V♯`{.Agda} by recursion, with the collapsing equation that each point is sent to the set of the collapse values of its predecessors. Membership between collapse values then reproduces the relation, and transitivity of the relation makes every collapse value an ordinal, a transitive set all of whose members are transitive.

A finite example shows the mechanism. Take three points `s`{.Agda}, `r`{.Agda} and `p`{.Agda} with `s ≺ r`{.Agda}, `r ≺ p`{.Agda} and, by transitivity, `s ≺ p`{.Agda}, and no other relations. Then `col s`{.Agda} has no members, `col r`{.Agda} is the set whose only member is `col s`{.Agda}, and `col p`{.Agda} has the two members `col s`{.Agda} and `col r`{.Agda}. This is the von Neumann picture of the numbers 0, 1 and 2. The recursion never inspects the points themselves, only their predecessors. No extensionality hypothesis on `_≺_`{.Agda} appears, so two points with the same predecessors are not distinguished: the collapse is canonical, but it is not claimed to be injective.
<!--zh-->
## 关系的塌缩

仅凭一个关系，能带来多少集合论的结构？固定一个小类型 `A`{.Agda}，以及其上的传递关系 `_≺_`{.Agda}，它在层化可及性的意义下是良基的。Mostowski 的回答是：这个关系本身就沿递归决定一个函数 `col : A → V♯`{.Agda}，塌缩等式说每个点被送到其各前驱的塌缩值所构成的集合。于是塌缩值之间的成员关系重现了该关系，而关系的传递性使每个塌缩值都是序数，即传递集，且其所有成员都传递。

一个有限的例子可以展示这一机制。取三个点 `s`{.Agda}、`r`{.Agda}、`p`{.Agda}，有 `s ≺ r`{.Agda}、`r ≺ p`{.Agda}，由传递性有 `s ≺ p`{.Agda}，没有别的关系。于是 `col s`{.Agda} 没有成员，`col r`{.Agda} 是只以 `col s`{.Agda} 为成员的集合，`col p`{.Agda} 有 `col s`{.Agda} 与 `col r`{.Agda} 两个成员。这正是 0、1、2 的冯·诺伊曼图景。递归从不检查点本身，只检查它们的前驱。`_≺_`{.Agda} 上没有任何外延性假设，所以前驱相同的两个点不被区分：塌缩是典范的，但并不声称它是单射。
<!--ja-->
## 関係の崩壊

関係だけで、集合論のどれだけの構造が決まるだろうか。小さい型 `A`{.Agda} と、その上の推移的な関係 `_≺_`{.Agda} を固定する。この関係は層化された到達可能性の意味で整礎であるとする。Mostowski の答えは、関係だけが再帰によって関数 `col : A → V♯`{.Agda} を決める、というものである。崩壊の等式は、各点がその前者たちの崩壊値の集合に送られることを述べる。すると崩壊値の間の帰属関係はもとの関係を再現し、関係の推移性によって、すべての崩壊値は順序数、すなわち推移的で、すべての要素が推移的な集合になる。

有限の例で仕組みを見る。三つの点 `s`{.Agda}、`r`{.Agda}、`p`{.Agda} をとり、`s ≺ r`{.Agda}、`r ≺ p`{.Agda}、推移性により `s ≺ p`{.Agda} があり、他の関係はないとする。すると `col s`{.Agda} は要素をもたず、`col r`{.Agda} は `col s`{.Agda} だけを要素とする集合であり、`col p`{.Agda} は `col s`{.Agda} と `col r`{.Agda} の二つを要素とする。これは 0、1、2 のフォン・ノイマンの像にほかならない。再帰は点そのものを調べず、その前者だけを調べる。`_≺_`{.Agda} には外延性の仮定がないので、前者が同じ二つの点は区別されない。崩壊は正準だが、単射であるとは主張されない。
<!--/-->

<!--en-->
The collapse lands in the carrier of the cumulative hierarchy, so its output consists of genuine sets and not of points of `A`{.Agda}. Opening the structure `𝒮̃ᵥ`{.Agda} gives the carrier `S`{.Agda}, which here is the type of sets of `V♯`{.Agda}, and its membership `_∈ˢ_`{.Agda}, whose truth values are null propositions. The underlying type of that membership is written `b ∈ᵗ a`{.Agda}. These are the relation and type in which membership of collapse values is stated.
<!--zh-->
塌缩落在累积层级的载体中，所以它的输出是真正的集合，而不是 `A`{.Agda} 的点。打开结构 `𝒮̃ᵥ`{.Agda} 就得到载体 `S`{.Agda}，它在这里是 `V♯`{.Agda} 的集合所成的类型，以及它的成员关系 `_∈ˢ_`{.Agda}，其真值是零化命题。该成员关系的底层类型记作 `b ∈ᵗ a`{.Agda}。塌缩值的成员关系就用这个关系和这个类型陈述。
<!--ja-->
崩壊は累積階層の台に値をとるので、その出力は `A`{.Agda} の点ではなく本物の集合からなる。構造 `𝒮̃ᵥ`{.Agda} を開くと台 `S`{.Agda} が得られる。ここではそれは `V♯`{.Agda} の集合の型であり、真理値が零化命題である帰属関係 `_∈ˢ_`{.Agda} も得られる。その帰属関係の基礎型を `b ∈ᵗ a`{.Agda} と書く。崩壊値の帰属は、この関係とこの型で述べられる。
<!--/-->

```agda
open ZFStructure 𝒮̃ᵥ using ( S; _∈ˢ_ )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The module below takes the type `A`{.Agda} and the relation `_≺_`{.Agda}, both at level `ℓ`{.Agda}, a proof `wf`{.Agda} that the relation is well-founded as sheafified accessibility, and a proof `≺-trans`{.Agda} that it is transitive. The sheafified accessibility is accessibility that can also be glued along irrefutable propositions. It supports recursion into families of sets that are sheaves and induction for null propositions, and both are used below.
<!--zh-->
下面的模块取类型 `A`{.Agda} 与关系 `_≺_`{.Agda} (二者都在等级 `ℓ`{.Agda})，证明该关系是层化可及性意义下良基的 `wf`{.Agda}，以及证明它传递的 `≺-trans`{.Agda}。层化可及性是还可以沿不可反驳命题粘合的可及性。它支持对取值于是[层]{.term-ref #sheaf}的集合的族作递归，也支持对零化命题作归纳，两者下面都会用到。
<!--ja-->
次のモジュールは、型 `A`{.Agda} と関係 `_≺_`{.Agda} (どちらもレベル `ℓ`{.Agda})、関係が層化された到達可能性の意味で整礎であることの証明 `wf`{.Agda}、そして推移的であることの証明 `≺-trans`{.Agda} を受け取る。層化された到達可能性は、反論不能な命題に沿って貼り合わせることもできる到達可能性である。それは層である集合の族への再帰と、零化命題についての帰納を支え、どちらも以下で使われる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Mostowski (A : Type ℓ) (_≺_ : A → A → Type ℓ)
                 (wf : Sheafified.WellFounded♯ _≺_ ℓ)
                 (≺-trans : {x y z : A} → x ≺ y → y ≺ z → x ≺ z) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module `W`{.Agda} collects the accessibility notions for `_≺_`{.Agda} at level `ℓ`{.Agda}: the recursion principle `W.Rec`{.Agda}, its computation law `W.RecLaw`{.Agda}, and the induction principle.
<!--zh-->
模块 `W`{.Agda} 汇集等级 `ℓ`{.Agda} 上 `_≺_`{.Agda} 的可及性概念：递归原理 `W.Rec`{.Agda}、它的计算律 `W.RecLaw`{.Agda}，以及归纳原理。
<!--ja-->
モジュール `W`{.Agda} は、レベル `ℓ`{.Agda} での `_≺_`{.Agda} の到達可能性の概念、すなわち再帰の原理 `W.Rec`{.Agda}、その計算の法則 `W.RecLaw`{.Agda}、帰納の原理をまとめる。
<!--/-->

```agda
  private module W = Sheafified _≺_ ℓ
```

<!--en-->
**Definition** (`colStep`{.Agda}) The recursion step is the image of the predecessors. Given `p`{.Agda} and a recursive call `rec`{.Agda} that already gives a set for each `r ≺ p`{.Agda}, the step forms `sett`{.Agda} of the index type of pairs `(r , r ≺ p)`{.Agda}, with the family that sends such a pair to `rec r`{.Agda}. The index type is small, since `A`{.Agda} and the relation lie in `Type ℓ`{.Agda}, and this is exactly what the constructor `sett`{.Agda} of the hierarchy needs. Abstractly, the step is the set of the values `rec r`{.Agda} for `r ≺ p`{.Agda}.
<!--zh-->
**定义** (`colStep`{.Agda}) 递归步是前驱的像。给定 `p`{.Agda} 和一个已经对每个 `r ≺ p`{.Agda} 给出集合的递归调用 `rec`{.Agda}，这一步对由序对 `(r , r ≺ p)`{.Agda} 构成的指标类型取 `sett`{.Agda}，其族把这样的序对送到 `rec r`{.Agda}。指标类型是小的，因为 `A`{.Agda} 与关系都在 `Type ℓ`{.Agda} 中，这正是层级的构造子 `sett`{.Agda} 所需要的。抽象地说，这一步就是 `r ≺ p`{.Agda} 时各个值 `rec r`{.Agda} 所构成的集合。
<!--ja-->
**定義** (`colStep`{.Agda}) 再帰の段階は、前者たちの像である。`p`{.Agda} と、各 `r ≺ p`{.Agda} についてすでに集合を与える再帰呼び出し `rec`{.Agda} が与えられたとき、この段階は対 `(r , r ≺ p)`{.Agda} の添字の型に `sett`{.Agda} を適用し、族としてそのような対を `rec r`{.Agda} へ送るものを使う。添字の型は小さい。`A`{.Agda} と関係が `Type ℓ`{.Agda} にあるからであり、これはまさに階層の構成子 `sett`{.Agda} が必要とするものである。抽象的には、この段階は `r ≺ p`{.Agda} をみたす `r`{.Agda} についての値 `rec r`{.Agda} の集合である。
<!--/-->

```agda
  colStep : (p : A) → (∀ r → r ≺ p → S) → S
  colStep p rec = sett (Σ[ r ∶ A ] (r ≺ p)) (λ z → rec (z .fst) (z .snd))
```

<!--en-->
**Construction** (`R`{.Agda}) The recursion principle of sheafified accessibility asks that its target be a family of sets that are sheaves. The type `V♯`{.Agda} is a set, by `trunc`{.Agda}, and a sheaf, by `isSheafV♯`{.Agda}, so the step `colStep`{.Agda} can be iterated along the accessibility evidence.
<!--zh-->
**构造** (`R`{.Agda}) 层化可及性的递归原理要求它的目标是一族本身是[层]{.term-ref #sheaf}的集合。类型 `V♯`{.Agda} 是集合，由 `trunc`{.Agda} 给出，也是[层]{.term-ref #sheaf}，由 `isSheafV♯`{.Agda} 给出，所以步 `colStep`{.Agda} 可以沿可及性证据迭代。
<!--ja-->
**構成** (`R`{.Agda}) 層化された到達可能性の再帰の原理は、目標が層である集合の族であることを求める。型 `V♯`{.Agda} は `trunc`{.Agda} により集合であり、`isSheafV♯`{.Agda} により層であるので、段階 `colStep`{.Agda} を到達可能性の証拠に沿って反復できる。
<!--/-->

```agda
  private module R = W.Rec (λ _ → trunc) (λ _ → isSheafV♯) colStep
```

<!--en-->
**Definition** (`col`{.Agda}) The collapse of `p`{.Agda} is the recursion value at the accessibility evidence `wf p`{.Agda}. It is declared `opaque`{.Agda}, so that later proofs use it only through its computation rule.
<!--zh-->
**定义** (`col`{.Agda}) `p`{.Agda} 的塌缩是递归在可及性证据 `wf p`{.Agda} 处的值。它声明为 `opaque`{.Agda}，使之后的证明只通过它的计算规则使用它。
<!--ja-->
**定義** (`col`{.Agda}) `p`{.Agda} の崩壊は、到達可能性の証拠 `wf p`{.Agda} での再帰の値である。これは `opaque`{.Agda} と宣言され、以後の証明は計算規則を通してだけそれを使う。
<!--/-->

```agda
  opaque
    col : A → S
    col p = R.rec (wf p)
```

<!--en-->
**Lemma** (`col-eq`{.Agda}) The computation rule identifies `col p`{.Agda} with the image of the predecessors of `p`{.Agda} under `col`{.Agda} itself. Later membership proofs use this equation to pass between the recursively defined value and the explicit image, where membership has the classification supplied by `sett`{.Agda}.
<!--zh-->
**引理** (`col-eq`{.Agda}) 计算规则把 `col p`{.Agda} 与 `p`{.Agda} 的各前驱在 `col`{.Agda} 自身下的像等同起来。之后的成员关系证明用这个等式在递归定义的值和显式的像之间转换，后者的成员关系有 `sett`{.Agda} 所给的刻画。
<!--ja-->
**補題** (`col-eq`{.Agda}) 計算規則は、`col p`{.Agda} を、`p`{.Agda} の前者たちの `col`{.Agda} 自身による像と同一視する。以後の帰属の証明は、この等式を使って、再帰で定義された値と明示的な像の間を行き来する。明示的な像への帰属には `sett`{.Agda} が与える特徴づけがある。
<!--/-->

```agda
    col-eq : (p : A) → col p ≡ sett (Σ[ r ∶ A ] (r ≺ p)) (λ z → col (z .fst))
```

<!--en-->
**Proof** The computation law `W.RecLaw.rec-eq`{.Agda} says that `col p`{.Agda} is `colStep`{.Agda} applied to the recursive values at `W.access (wf p) z`{.Agda}, the accessibility evidence obtained from `wf p`{.Agda}.
<!--zh-->
**证明** 计算律 `W.RecLaw.rec-eq`{.Agda} 说 `col p`{.Agda} 是 `colStep`{.Agda} 作用于递归在 `W.access (wf p) z`{.Agda} 处的值，这里的可及性证据是由 `wf p`{.Agda} 得到的。
<!--ja-->
**証明** 計算の法則 `W.RecLaw.rec-eq`{.Agda} は、`col p`{.Agda} が `colStep`{.Agda} を、`wf p`{.Agda} から得られる到達可能性の証拠 `W.access (wf p) z`{.Agda} での再帰の値に適用したものであると述べる。
<!--/-->

```agda
    col-eq p = W.RecLaw.rec-eq (λ _ → trunc) (λ _ → isSheafV♯) colStep (wf p)
```

<!--en-->
That evidence differs from the evidence `wf (z .fst)`{.Agda} that `col`{.Agda} uses. Accessibility evidence is a proposition, by `W.isPropAcc♯`{.Agda}, so the two recursive values agree, and congruence under `sett`{.Agda} finishes the equation.
<!--zh-->
这份证据与 `col`{.Agda} 所用的证据 `wf (z .fst)`{.Agda} 不同。可及性证据是命题，由 `W.isPropAcc♯`{.Agda}，所以两个递归值一致，再在 `sett`{.Agda} 之下取同余，等式即告完成。
<!--ja-->
その証拠は、`col`{.Agda} が使う証拠 `wf (z .fst)`{.Agda} とは異なる。到達可能性の証拠は `W.isPropAcc♯`{.Agda} により命題なので、二つの再帰の値は一致し、`sett`{.Agda} の下での合同で等式が終わる。
<!--/-->

```agda
      ∙ cong (sett (Σ[ r ∶ A ] (r ≺ p))) (funExt λ z →
          cong (R.rec {z .fst}) (W.isPropAcc♯ (W.access (wf p) (z .fst) (z .snd)) (wf (z .fst))))
```

<!--en-->
**Lemma** (`col-in`{.Agda}) If `r ≺ p`{.Agda}, then `col r`{.Agda} is a member of `col p`{.Agda}. Membership in a set built by `sett`{.Agda} is a sheaf existential of an index that hits the element.
<!--zh-->
**引理** (`col-in`{.Agda}) 若 `r ≺ p`{.Agda}，则 `col r`{.Agda} 是 `col p`{.Agda} 的成员。属于 `sett`{.Agda} 所构成的集合，就是某个指标命中该元素的层化存在量化。
<!--ja-->
**補題** (`col-in`{.Agda}) `r ≺ p`{.Agda} なら、`col r`{.Agda} は `col p`{.Agda} の要素である。`sett`{.Agda} で作られた集合への帰属は、ある添字がその要素に当たるという層化存在量化である。
<!--/-->

```agda
  col-in : (p r : A) → r ≺ p → col r ∈ᵗ col p
```

<!--en-->
**Proof** The witness is the index `(r , rp)`{.Agda} together with the path `refl`{.Agda}, which records that `col r`{.Agda} is hit at this index. This is a member of the explicit image, and transporting along `col-eq p`{.Agda}, in the reversed form since the equation was proved in the other direction, moves it into the type `col r ∈ᵗ col p`{.Agda}.
<!--zh-->
**证明** 见证是指标 `(r , rp)`{.Agda} 连同路径 `refl`{.Agda}，后者记录 `col r`{.Agda} 在这个指标处被命中。这是显式的像的一个成员，沿 `col-eq p`{.Agda} 传输 (用反过来的形式，因为这个等式是在另一个方向上证明的)，就把它移入类型 `col r ∈ᵗ col p`{.Agda}。
<!--ja-->
**証明** 証人は添字 `(r , rp)`{.Agda} とパス `refl`{.Agda} であり、このパスは `col r`{.Agda} がこの添字で当たることを記録する。これは明示的な像の要素であり、`col-eq p`{.Agda} に沿って輸送すると、等式は逆向きに証明されているので逆の形で用いて、型 `col r ∈ᵗ col p`{.Agda} に移される。
<!--/-->

```agda
  col-in p r rp = subst (col r ∈ᵗ_) (sym (col-eq p)) ∣ (r , rp) , refl ∣♯
```

<!--en-->
**Lemma** (`col-out`{.Agda}) Conversely, an arbitrary member `b`{.Agda} of `col p`{.Agda} reflects to a predecessor `r ≺ p`{.Agda} with `col r ≡ b`{.Agda}, in the sense of the sheaf existential. The input is explicit and the output is a sheaf existential, because membership in the image does not select an index.
<!--zh-->
**引理** (`col-out`{.Agda}) 反过来，`col p`{.Agda} 的任意成员 `b`{.Agda} 反射出一个前驱 `r ≺ p`{.Agda}，满足 `col r ≡ b`{.Agda}，这是层化存在量化意义下的。输入是显式的，输出是层化存在量化，因为属于这个像并不挑选指标。
<!--ja-->
**補題** (`col-out`{.Agda}) 逆に、`col p`{.Agda} の任意の要素 `b`{.Agda} は、`col r ≡ b`{.Agda} をみたす前者 `r ≺ p`{.Agda} へ、層化存在量化の意味で反射される。入力は明示的で、出力は層化存在量化である。像への帰属は添字を選ばないからである。
<!--/-->

```agda
  col-out : (p : A) (b : S) → b ∈ᵗ col p
          → ∥ Σ[ r ∶ A ] ((r ≺ p) × (col r ≡ b)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** Transport the membership along `col-eq p`{.Agda} to a membership in the explicit image, which is a sheaf existential of an index. Then `map♯`{.Agda} relabels the index data as a predecessor with the required equation. Nothing here selects a particular `r`{.Agda}.
<!--zh-->
**证明** 沿 `col-eq p`{.Agda} 把成员关系传输为属于显式的像，这是指标的层化存在量化。然后 `map♯`{.Agda} 把指标数据重新标记为一个前驱以及所需的等式。这里没有挑选任何具体的 `r`{.Agda}。
<!--ja-->
**証明** 帰属を `col-eq p`{.Agda} に沿って明示的な像への帰属に輸送すると、それは添字の層化存在量化である。そこで `map♯`{.Agda} が添字のデータを、前者 `r ≺ p`{.Agda} と必要な等式の組として付け替える。特定の `r`{.Agda} を選ぶことはどこにもない。
<!--/-->

```agda
  col-out p b b∈ =
    map♯ (λ z → (z .fst) .fst , (z .fst) .snd , z .snd)
      (subst (b ∈ᵗ_) (col-eq p) b∈)
```

<!--en-->
**Theorem** (`col-ord`{.Agda}) Every collapse value is an ordinal. The statement `IsOrd (col p)`{.Agda} unpacks to a pair: `col p`{.Agda} is transitive, and each member of `col p`{.Agda} is transitive.
<!--zh-->
**定理** (`col-ord`{.Agda}) 每个塌缩值都是序数。陈述 `IsOrd (col p)`{.Agda} 展开为一个序对：`col p`{.Agda} 是传递的，且 `col p`{.Agda} 的每个成员都传递。
<!--ja-->
**定理** (`col-ord`{.Agda}) すべての崩壊値は順序数である。主張 `IsOrd (col p)`{.Agda} は対に展開される。`col p`{.Agda} は推移的であり、`col p`{.Agda} の各要素は推移的である。
<!--/-->

```agda
  col-ord : (p : A) → IsOrd (col p)
```

<!--en-->
**Proof** The proof is by induction on the accessibility of `p`{.Agda}. The statement `IsOrd (col p)`{.Agda} is a null proposition, by `nullIsOrd`{.Agda}, so the induction principle of sheafified accessibility applies. The induction hypothesis `rec`{.Agda} provides `IsOrd (col r)`{.Agda} for every predecessor `r ≺ p`{.Agda}.
<!--zh-->
**证明** 对 `p`{.Agda} 的可及性作归纳。陈述 `IsOrd (col p)`{.Agda} 是零化命题，由 `nullIsOrd`{.Agda}，所以层化可及性的归纳原理适用。归纳假设 `rec`{.Agda} 对每个前驱 `r ≺ p`{.Agda} 提供 `IsOrd (col r)`{.Agda}。
<!--ja-->
**証明** 証明は `p`{.Agda} の到達可能性についての帰納による。主張 `IsOrd (col p)`{.Agda} は `nullIsOrd`{.Agda} により零化命題なので、層化された到達可能性の帰納の原理が適用できる。帰納の仮定 `rec`{.Agda} は、各前者 `r ≺ p`{.Agda} について `IsOrd (col r)`{.Agda} を与える。
<!--/-->

```agda
  col-ord = W.induction wf (λ p → IsOrdₚ (col p)) (λ p → nullIsOrd (col p)) ih
    where
```

<!--en-->
The induction step builds `IsOrd (col p)`{.Agda} from the hypothesis `rec`{.Agda}. Its goal is assembled from the two components, the transitivity `tr`{.Agda} of `col p`{.Agda} and the transitivity `mem`{.Agda} of its members, which are defined next.
<!--zh-->
归纳步从假设 `rec`{.Agda} 构造 `IsOrd (col p)`{.Agda}。目标由两个分量组装：`col p`{.Agda} 的传递性 `tr`{.Agda} 和它各成员的传递性 `mem`{.Agda}，二者接下来定义。
<!--ja-->
帰納の段階は、仮定 `rec`{.Agda} から `IsOrd (col p)`{.Agda} を作る。その目標は二つの成分、すなわち `col p`{.Agda} の推移性 `tr`{.Agda} とその要素の推移性 `mem`{.Agda} から組み立てられ、これらは次に定義される。
<!--/-->

```agda
    ih : (p : A) → (∀ r → r ≺ p → IsOrd (col r)) → IsOrd (col p)
    ih p rec = tr , mem
      where
```

<!--en-->
The first component says that every member of `col p`{.Agda} is transitive. For a member `x`{.Agda}, `col-out p x`{.Agda} gives a predecessor `r ≺ p`{.Agda} with an equation `col r ≡ x`{.Agda}, in the sense of the sheaf existential. The induction hypothesis supplies the transitivity of `col r`{.Agda}, and `subst isTransV`{.Agda} along the equation transports it to `x`{.Agda}.
<!--zh-->
第一个分量说 `col p`{.Agda} 的每个成员都传递。对成员 `x`{.Agda}，`col-out p x`{.Agda} 在层化存在量化的意义下给出前驱 `r ≺ p`{.Agda} 以及等式 `col r ≡ x`{.Agda}。归纳假设提供 `col r`{.Agda} 的传递性，沿等式作 `subst isTransV`{.Agda} 就把它传输给 `x`{.Agda}。
<!--ja-->
第一の成分は、`col p`{.Agda} の各要素が推移的であることである。要素 `x`{.Agda} について、`col-out p x`{.Agda} は、層化存在量化の意味で、前者 `r ≺ p`{.Agda} と等式 `col r ≡ x`{.Agda} を与える。帰納の仮定が `col r`{.Agda} の推移性を供給し、等式に沿った `subst isTransV`{.Agda} がそれを `x`{.Agda} へ輸送する。
<!--/-->

```agda
      mem : (x : S) → x ∈ᵗ col p → isTransV x
```

<!--en-->
The elimination of the sheaf existential is legitimate because the target `isTransV x`{.Agda} is a null proposition, by `nullIsTransV`{.Agda}. No witness is extracted. A proposition is established from the case analysis that merely exists.
<!--zh-->
消去层化存在量化是合法的，因为目标 `isTransV x`{.Agda} 是零化命题，由 `nullIsTransV`{.Agda}。这里没有提取见证，而是从仅仅存在的分情形中建立一个命题。
<!--ja-->
層化存在量化の除去が正当なのは、目標 `isTransV x`{.Agda} が `nullIsTransV`{.Agda} により零化命題だからである。証人は取り出されない。単に存在する場合分けから、命題が確立される。
<!--/-->

```agda
      mem x x∈ = rec♯ (isTransVₚ x) (nullIsTransV x)
        (λ z → subst isTransV ((z .snd) .snd) (rec (z .fst) ((z .snd) .fst) .fst))
        (col-out p x x∈)
```

<!--en-->
The second component proves that `col p`{.Agda} itself is transitive: given `y ∈ᵗ x`{.Agda} and `x ∈ᵗ col p`{.Agda}, show `y ∈ᵗ col p`{.Agda}. Here the hypothesis `≺-trans`{.Agda} is used. The goal `y ∈ᵗ col p`{.Agda} is a membership, hence a null proposition, so the sheaf existentials can be eliminated into it.
<!--zh-->
第二个分量证明 `col p`{.Agda} 自身是传递的：给定 `y ∈ᵗ x`{.Agda} 和 `x ∈ᵗ col p`{.Agda}，要证 `y ∈ᵗ col p`{.Agda}。这里用到假设 `≺-trans`{.Agda}。目标 `y ∈ᵗ col p`{.Agda} 是成员关系，因而是零化命题，所以层化存在量化可以消去到其中。
<!--ja-->
第二の成分は、`col p`{.Agda} 自身が推移的であることを示す。`y ∈ᵗ x`{.Agda} と `x ∈ᵗ col p`{.Agda} が与えられたとき、`y ∈ᵗ col p`{.Agda} を示す。ここで仮定 `≺-trans`{.Agda} が使われる。目標 `y ∈ᵗ col p`{.Agda} は帰属であり零化命題なので、層化存在量化をその中へ除去できる。
<!--/-->

```agda
      tr : isTransV (col p)
```

<!--en-->
First, `col-out p x`{.Agda} peels `x ∈ᵗ col p`{.Agda} into a predecessor `r ≺ p`{.Agda} with `col r ≡ x`{.Agda}, in the sense of the sheaf existential.
<!--zh-->
首先，`col-out p x`{.Agda} 把 `x ∈ᵗ col p`{.Agda} 剥成一个前驱 `r ≺ p`{.Agda} 以及 `col r ≡ x`{.Agda}，这是层化存在量化意义下的。
<!--ja-->
まず `col-out p x`{.Agda} が `x ∈ᵗ col p`{.Agda} を、前者 `r ≺ p`{.Agda} と `col r ≡ x`{.Agda} に、層化存在量化の意味で剥がす。
<!--/-->

```agda
      tr {x} {y} y∈x x∈col = rec♯ ((y ∈ˢ col p) .fst) ((y ∈ˢ col p) .snd) outer (col-out p x x∈col)
        where
```

<!--en-->
The helper `outer`{.Agda} handles such a predecessor.
<!--zh-->
辅助函数 `outer`{.Agda} 处理这样的前驱。
<!--ja-->
補助関数 `outer`{.Agda} は、そのような前者 `r`{.Agda} を扱う。
<!--/-->

```agda
        outer : Σ[ r ∶ A ] ((r ≺ p) × (col r ≡ x)) → y ∈ᵗ col p
```

<!--en-->
The equation transports the hypothesis `y ∈ᵗ x`{.Agda} into `y ∈ᵗ col r`{.Agda}. Then `col-out r y`{.Agda} gives, again in the sense of the sheaf existential, a predecessor of `r`{.Agda}, which the helper `inner`{.Agda} below handles.
<!--zh-->
等式把假设 `y ∈ᵗ x`{.Agda} 传输为 `y ∈ᵗ col r`{.Agda}。然后 `col-out r y`{.Agda} 同样在层化存在量化的意义下给出 `r`{.Agda} 的一个前驱，下面的辅助函数 `inner`{.Agda} 处理它。
<!--ja-->
等式が仮定 `y ∈ᵗ x`{.Agda} を `y ∈ᵗ col r`{.Agda} に輸送する。そのうえで `col-out r y`{.Agda} が、ここでも層化存在量化の意味で、`r`{.Agda} の前者を与え、これを以下の補助関数 `inner`{.Agda} が扱う。
<!--/-->

```agda
        outer (r , rp , e) =
          rec♯ ((y ∈ˢ col p) .fst) ((y ∈ˢ col p) .snd) inner
            (col-out r y (subst (y ∈ᵗ_) (sym e) y∈x))
```

<!--en-->
The helper `inner`{.Agda} receives a predecessor `s ≺ r`{.Agda} with `col s ≡ y`{.Agda}.
<!--zh-->
辅助函数 `inner`{.Agda} 接收 `s ≺ r`{.Agda} 的前驱，以及 `col s ≡ y`{.Agda}。
<!--ja-->
補助関数 `inner`{.Agda} は、`s ≺ r`{.Agda} をみたす前者と `col s ≡ y`{.Agda} を受け取る。
<!--/-->

```agda
          where
          inner : Σ[ s ∶ A ] ((s ≺ r) × (col s ≡ y)) → y ∈ᵗ col p
```

<!--en-->
Now the chain closes. Transitivity of the relation composes `s ≺ r`{.Agda} with `r ≺ p`{.Agda} to give `s ≺ p`{.Agda}, and `col-in p s`{.Agda} promotes `col s`{.Agda} to a member of `col p`{.Agda}. Transport along the equation `e2`{.Agda} replaces `col s`{.Agda} by `y`{.Agda}, which delivers `y ∈ᵗ col p`{.Agda}.
<!--zh-->
现在链闭合了。关系的传递性把 `s ≺ r`{.Agda} 与 `r ≺ p`{.Agda} 复合为 `s ≺ p`{.Agda}，`col-in p s`{.Agda} 把 `col s`{.Agda} 提升为 `col p`{.Agda} 的成员。沿等式 `e2`{.Agda} 传输，把 `col s`{.Agda} 换成 `y`{.Agda}，就得到 `y ∈ᵗ col p`{.Agda}。
<!--ja-->
これで鎖が閉じる。関係の推移性が `s ≺ r`{.Agda} と `r ≺ p`{.Agda} を合成して `s ≺ p`{.Agda} を与え、`col-in p s`{.Agda} が `col s`{.Agda} を `col p`{.Agda} の要素に引き上げる。等式 `e2`{.Agda} に沿った輸送が `col s`{.Agda} を `y`{.Agda} に取り替え、`y ∈ᵗ col p`{.Agda} が得られる。
<!--/-->

```agda
          inner (s , sr , e2) = subst (_∈ᵗ col p) e2 (col-in p s (≺-trans sr rp))
```

</div>
</details>

<!--en-->
## Recap

The Mostowski collapse sends each point of a small type with a transitive well-founded relation to the set of the collapse values of its predecessors. The function `col`{.Agda} is defined by recursion along sheafified accessibility, with the step `colStep`{.Agda} and the computation rule `col-eq`{.Agda}. Membership between collapse values is the relation: `col-in`{.Agda} gives a member from a predecessor, and `col-out`{.Agda} returns, in the sense of the sheaf existential, a predecessor from a member. Induction on accessibility, together with transitivity of the relation, shows that every collapse value is an ordinal (`col-ord`{.Agda}). Thus a relation alone determines a canonical family of ordinals that reproduces it under membership.
<!--zh-->
## 小结

Mostowski 塌缩把带有传递良基关系的小类型的每个点，送到其各前驱的塌缩值所构成的集合。函数 `col`{.Agda} 沿层化可及性递归定义，用步 `colStep`{.Agda} 和计算规则 `col-eq`{.Agda}。塌缩值之间的成员关系就是该关系：`col-in`{.Agda} 由前驱给出成员，`col-out`{.Agda} 由成员在层化存在量化的意义下返回前驱。对可及性的归纳，连同关系的传递性，说明每个塌缩值都是序数 (`col-ord`{.Agda})。因此仅凭一个关系，就决定了一族典范的序数，它们在成员关系之下重现这个关系。
<!--ja-->
## まとめ

Mostowski 崩壊は、推移的で整礎な関係をもつ小さい型の各点を、その前者たちの崩壊値の集合に送る。関数 `col`{.Agda} は、層化された到達可能性に沿った再帰で、段階 `colStep`{.Agda} と計算規則 `col-eq`{.Agda} によって定義される。崩壊値の間の帰属関係はもとの関係である。`col-in`{.Agda} は各前者 `r ≺ p`{.Agda} から要素を与え、`col-out`{.Agda} は要素から、層化存在量化の意味で前者を返す。到達可能性についての帰納と関係の推移性により、すべての崩壊値は順序数である (`col-ord`{.Agda})。こうして、関係だけが、帰属のもとでその関係を再現する正準な順序数の族を決める。
<!--/-->
