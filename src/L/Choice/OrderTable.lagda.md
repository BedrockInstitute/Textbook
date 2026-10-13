```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# An internal table of stage orders
<!--zh-->
# 层序的内部表
<!--ja-->
# 段階順序の内部の表
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter gives every ordinal `α`{.Agda} a strict well-order `orderAt α oα`{.Agda} of the members of the stage `Lset α`{.Agda}; the order itself belongs to the host, as a relation on the type `Mem (Lset α)`{.Agda}, and is not a set of the constructible universe, so a formula interpreted there cannot yet quantify over it. We represent the order by a set of the constructible universe (`relL`{.Agda}) whose members are the Kuratowski ordered pairs of related members. First we say which class of pairs the order determines and what it means for a set to realize that class. Then we collect the realizing sets of all earlier ordinals into a table. Finally we show that the recursion producing these sets goes through as soon as one step of it is described correctly by a formula. This formula is a parameter of the module `Described`{.Agda}. The table that collects the sets over the ordinals is built by the module `Table`{.Agda}, the same construction that collects the stages of the constructible hierarchy. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章为每个序数 `α`{.Agda} 提供[层]{.term-ref #stage} `Lset α`{.Agda} 的元素上的严格良序 `orderAt α oα`{.Agda}。这条序属于宿主，是类型 `Mem (Lset α)`{.Agda} 上的关系，而不是可构造宇宙中的集合，所以在宇宙中解释的公式还不能对它量化。我们用可构造宇宙中的集合 (`relL`{.Agda}) 来表示这条序，它的元素是相关元素的 Kuratowski 有序对。我们先说明这条序决定了怎样一个由对组成的类，以及集合实现该类是什么意思；再把所有更早序数处的实现集合收集成表；最后证明，只要有一条公式正确地描述了递归的一步，产生这些集合的递归就能进行。该公式是模块 `Described`{.Agda} 的参数。把这些集合沿序数收集起来的表由模块 `Table`{.Agda} 构造，它与收集可构造层级各[层]{.term-ref #stage}的构造相同。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、各順序数 `α`{.Agda} に対して、段階 `Lset α`{.Agda} の要素上の狭義整列順序 `orderAt α oα`{.Agda} を与える。この順序はホストに属し、型 `Mem (Lset α)`{.Agda} 上の関係であって構成可能宇宙の集合ではないので、そこで解釈される論理式はまだそれに対して量化できない。そこでこの順序を構成可能宇宙の集合 (`relL`{.Agda}) で表す。その要素は、関係にある要素の Kuratowski 順序対である。まず、この順序がどのような対のクラスを定めるか、また集合がそのクラスを実現するとはどういうことかを述べる。次に、すべての前の順序数での実現集合を表に集める。最後に、再帰の一ステップを論理式が正しく記述しさえすれば、これらの集合を生む再帰が成立することを示す。この論理式はモジュール `Described`{.Agda} の引数である。これらの集合を順序数にわたって集める表はモジュール `Table`{.Agda} によって構成され、これは構成可能階層の各段階を集める構成と同じである。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Choice.OrderTable {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( hProp♯; ⟨_⟩♯; hProp♯≡; ∣_∣♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; PathΩ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; Lset; Lset→isL; IsOrd; isPropIsOrd; _⊨_ )
open import L.Axioms.Basic {ℓ} Ω♯r using ( extensionalL )
open import L.Axioms.Full {ℓ} ds Ω♯r using ( hasSeparationL )
open import L.Recursion {ℓ} ds Ω♯r using ( smallDom )
open import L.Coding.Model {ℓ} Ω♯r using ( prʟ; prʟ-fst )
open import L.Coding.Expressions {ℓ} Ω♯r using ( extAt; extAt-in; extAt-out; extAt-in-both )
open import L.Hierarchy {ℓ} ds Ω♯r using ( module Table )
open import L.Choice.StageOrders {ℓ} Ω♯r using ( Mem; relOf; orderData; orderAt; carry )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯ )
```

<!--en-->
## Sets of the constructible universe

Everything here happens inside the constructible universe. Its structure `𝒮ʟ`{.Agda} has as elements the sets of the hierarchy together with a proof that they are constructible, so an element `z`{.Agda} of the carrier `S`{.Agda} has an underlying set `z .fst`{.Agda}, and membership is read through it. The members of a stage, on the other hand, are plain sets of the hierarchy. The difference matters below, because a set that is meant to contain an order must be tested on elements of `S`{.Agda}, while the order compares plain members. We write `x ∈ᵗ y`{.Agda} for the type of proofs of membership, and we reason in the logic of null propositions `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}, whose connectives and quantifiers come from the module `Connectives`{.Agda}.
<!--zh-->
## 可构造宇宙的集合

本章的一切都发生在可构造宇宙之内。它的结构 `𝒮ʟ`{.Agda} 的元素是[层级]{.term-ref #hierarchy}中的集合连同「其可构造」的证明，所以载体 `S`{.Agda} 的元素 `z`{.Agda} 有[底层]{.gloss}集合 `z .fst`{.Agda}，成员关系经由它来读取。而[层]{.term-ref #stage}的元素则只是[层级]{.term-ref #hierarchy}中的普通集合。下文要注意这一差别：要包含一条序的集合，必须在 `S`{.Agda} 的元素上检验，而序比较的却是普通元素。我们用 `x ∈ᵗ y`{.Agda} 表示成员关系证明的类型，并在零化命题 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的逻辑中推理，其联结词与量词来自模块 `Connectives`{.Agda}。
<!--ja-->
## 構成可能宇宙の集合

本章のすべては構成可能宇宙の内部で起こる。その構造 `𝒮ʟ`{.Agda} の要素は、階層の集合に構成可能であることの証明を添えたものである。したがって台 `S`{.Agda} の要素 `z`{.Agda} には基礎の集合 `z .fst`{.Agda} があり、所属はそれを通して読まれる。一方、段階の要素は階層のふつうの集合である。この違いは以下で効いてくる。順序を含むべき集合は `S`{.Agda} の要素について検査しなければならないが、順序が比較するのはふつうの要素だからである。所属の証明の型を `x ∈ᵗ y`{.Agda} と書き、零化命題 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の論理の中で推論する。その結合子と量化子はモジュール `Connectives`{.Agda} から来る。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
A class of the model is a predicate on `S`{.Agda} valued in null propositions, and a set realizes it when its membership truth value at every element equals the value of the class there. The type `SetOf Q`{.Agda} collects the sets realizing a class `Q`{.Agda}, and the separation property of the constructible universe, used below, delivers its set in this form. Formulas are judged at environments of constructible sets: `γ ⊨ φ`{.Agda} is satisfaction in the constructible structure, the relation that `L.Constructible`{.Agda} obtains once from the structure `𝒮ᵥ`{.Agda} of the hierarchy and the transitive class `isL`{.Agda} and shares with every later chapter, and `⟨ γ ⊨ φ ⟩♯`{.Agda} is the type of proofs that `φ`{.Agda} holds at `γ`{.Agda}.
<!--zh-->
取值于零化命题的类，是 `S`{.Agda} 上的谓词；集合实现一个类，是指它在每个元素处的成员关系真值都等于该类在此处的值。类型 `SetOf Q`{.Agda} 收集实现类 `Q`{.Agda} 的集合，下文使用的可构造宇宙的分离性质正是以这种形式交出它的集合。公式在可构造集合的环境处判定：`γ ⊨ φ`{.Agda} 是可构造结构中的满足关系，它由 `L.Constructible`{.Agda} 从[层级]{.term-ref #hierarchy}的结构 `𝒮ᵥ`{.Agda} 与传递类 `isL`{.Agda} 一次性得到，并为后续各章共用；而 `⟨ γ ⊨ φ ⟩♯`{.Agda} 是「`φ`{.Agda} 在 `γ`{.Agda} 处成立」的证明所构成的类型。
<!--ja-->
零化命題に値をとるクラスは `S`{.Agda} 上の述語であり、集合がそれを実現するとは、各要素での所属の真理値がそのクラスの値に等しいことをいう。型 `SetOf Q`{.Agda} はクラス `Q`{.Agda} を実現する集合を集め、以下で使う構成可能宇宙の分出の性質は、その集合をこの形で渡す。論理式は構成可能集合の環境で判定される。`γ ⊨ φ`{.Agda} は構成可能な構造での充足関係であり、`L.Constructible`{.Agda} が階層の構造 `𝒮ᵥ`{.Agda} と推移的クラス `isL`{.Agda} から一度だけ作り、後の章と共有するものである。`⟨ γ ⊨ φ ⟩♯`{.Agda} は、`φ`{.Agda} が `γ`{.Agda} で成り立つことの証明の型である。
<!--/-->

```agda
module ModelL = FOL.ZFModel 𝒮ʟ sheafTruth
open ModelL using ( SetOf )
```

<!--en-->
## The comparison as a class of pairs

To represent the order of the stage `Lset α`{.Agda} by a set, we first need it as a class, that is, as something whose membership can be tested. The relation of the order data of the stage already takes values in the null propositions, so it yields a truth value directly.

**Definition** (`Ordering`{.Agda}) For an ordinal `α`{.Agda} with certificate `oα`{.Agda} and members `a`{.Agda}, `b`{.Agda} of `Lset α`{.Agda}, the truth value `Ordering α oα a b`{.Agda} is the value of the relation of `orderData α oα`{.Agda} at `a`{.Agda} and `b`{.Agda}.
<!--zh-->
## 作为由对组成的类的比较

要用集合表示[层]{.term-ref #stage} `Lset α`{.Agda} 上的序，首先要把它看成一个类，也就是可以检验成员关系的东西。该[层]{.term-ref #stage}的次序数据中的关系本来就取值于零化命题，所以它直接给出一个真值。

**定义** (`Ordering`{.Agda}) 设 `α`{.Agda} 是带证书 `oα`{.Agda} 的序数，`a`{.Agda}、`b`{.Agda} 是 `Lset α`{.Agda} 的元素。真值 `Ordering α oα a b`{.Agda} 是 `orderData α oα`{.Agda} 的关系在 `a`{.Agda} 与 `b`{.Agda} 处的值。
<!--ja-->
## 対からなるクラスとしての比較

段階 `Lset α`{.Agda} 上の順序を集合で表すには、まずそれをクラス、すなわち所属を検査できるものとして捉える必要がある。この段階の順序データの関係はもともと零化命題に値をとるので、そのまま真理値を与える。

**定義** (`Ordering`{.Agda}) `α`{.Agda} を証明書 `oα`{.Agda} をもつ順序数とし、`a`{.Agda}、`b`{.Agda} を `Lset α`{.Agda} の要素とする。真理値 `Ordering α oα a b`{.Agda} は、`orderData α oα`{.Agda} の関係の `a`{.Agda} と `b`{.Agda} での値である。
<!--/-->

```agda
Ordering : (α : V♯) → IsOrd α → Mem (Lset α) → Mem (Lset α) → hProp♯ ℓ (ℓ-suc ℓ)
Ordering α oα a b = orderData α oα .fst a b
```

<!--en-->
**Lemma** (`strict`{.Agda}) A proof of this truth value is a proof of the strict comparison `relOf (orderAt α oα) a b`{.Agda}. The proof is the identity, because `orderAt`{.Agda} is built from this very relation; the lemma records the identification so that later steps can pass between the two readings without any computation.
<!--zh-->
**引理** (`strict`{.Agda}) 这个真值的证明就是严格比较 `relOf (orderAt α oα) a b`{.Agda} 的证明。证明是恒等函数，因为 `orderAt`{.Agda} 正是由这条关系构造的；这条引理把这个等同记录下来，使后面的步骤可以在两种读法之间转换而无需任何计算。
<!--ja-->
**補題** (`strict`{.Agda}) この真理値の証明は、狭義の比較 `relOf (orderAt α oα) a b`{.Agda} の証明である。証明は恒等関数である。`orderAt`{.Agda} がまさにこの関係から作られているからである。この補題はその同一視を記録し、後の段階が計算なしに二つの読みを行き来できるようにする。
<!--/-->

```agda
strict : (α : V♯) (oα : IsOrd α) (a b : Mem (Lset α))
       → ⟨ Ordering α oα a b ⟩♯ → relOf (orderAt α oα) a b
strict α oα a b h = h
```

<!--en-->
**Definition** (`Related`{.Agda}) The class of pairs has a truth value `Related α z`{.Agda} for every set `z`{.Agda} of the hierarchy. It says that for some ordinal certificate `oα`{.Agda} and some members `a`{.Agda}, `b`{.Agda} of `Lset α`{.Agda}, the set `z`{.Agda} is the Kuratowski pair `pr (a .fst) (b .fst)`{.Agda} and `Ordering α oα a b`{.Agda} holds. The three quantifiers are sheaf existentials, and `PathΩ`{.Agda} is the equation as a truth value. The ordinal certificate is quantified inside the class: `Ordering`{.Agda} needs one, but the class should be defined for every `α`{.Agda} and should not depend on a chosen certificate.
<!--zh-->
**定义** (`Related`{.Agda}) 这个由对组成的类对[层级]{.term-ref #hierarchy}的每个集合 `z`{.Agda} 有一个真值 `Related α z`{.Agda}。它说：对某个序数证书 `oα`{.Agda} 以及 `Lset α`{.Agda} 的某两个元素 `a`{.Agda}、`b`{.Agda}，集合 `z`{.Agda} 是 Kuratowski 有序对 `pr (a .fst) (b .fst)`{.Agda}，且 `Ordering α oα a b`{.Agda} 成立。三个量词都是层化存在量化，`PathΩ`{.Agda} 是作为真值的等式。序数证书在类的内部量化：`Ordering`{.Agda} 需要一个证书，但这个类应当对每个 `α`{.Agda} 都有定义，且不依赖于所选的证书。
<!--ja-->
**定義** (`Related`{.Agda}) 対からなるこのクラスは、階層の各集合 `z`{.Agda} に真理値 `Related α z`{.Agda} を与える。これは、ある順序数の証明書 `oα`{.Agda} と `Lset α`{.Agda} のある要素 `a`{.Agda}、`b`{.Agda} について、集合 `z`{.Agda} が Kuratowski 対 `pr (a .fst) (b .fst)`{.Agda} であり、かつ `Ordering α oα a b`{.Agda} が成り立つことを述べる。三つの量化子はいずれも層化存在量化であり、`PathΩ`{.Agda} は真理値としての等式である。順序数の証明書はクラスの内部で量化される。`Ordering`{.Agda} は証明書を必要とするが、このクラスはすべての `α`{.Agda} に対して定義され、選ばれた証明書に依存しないべきだからである。
<!--/-->

```agda
Related : V♯ → V♯ → hProp♯ ℓ (ℓ-suc ℓ)
Related α z = ∃̃[ oα ∶ IsOrd α ] (∃̃[ a ∶ Mem (Lset α) ] (∃̃[ b ∶ Mem (Lset α) ]
  (PathΩ z (pr (a .fst) (b .fst)) ∧̃ Ordering α oα a b)))
```

<!--en-->
**Definition** (`Realizes`{.Agda}) A constructible set `r`{.Agda} realizes the class at `α`{.Agda} when its members are exactly the sets `z`{.Agda} with `Related α z`{.Agda}: membership implies relatedness, and relatedness implies membership. It suffices to quantify over elements of `S`{.Agda}, since the members of a constructible set are constructible.
<!--zh-->
**定义** (`Realizes`{.Agda}) 可构造集合 `r`{.Agda} 在 `α`{.Agda} 处实现这个类，当且仅当它的元素恰是满足 `Related α z`{.Agda} 的集合 `z`{.Agda}：属于蕴涵相关，相关蕴涵属于。只需对 `S`{.Agda} 的元素量化，因为可构造集合的元素是可构造的。
<!--ja-->
**定義** (`Realizes`{.Agda}) 構成可能集合 `r`{.Agda} が `α`{.Agda} でこのクラスを実現するとは、その要素がちょうど `Related α z`{.Agda} を満たす集合 `z`{.Agda} であることをいう。所属は関係を含意し、関係は所属を含意する。構成可能集合の要素は構成可能なので、量化は `S`{.Agda} の要素にわたるだけで足りる。
<!--/-->

```agda
Realizes : V♯ → S → hProp♯ ℓ (ℓ-suc ℓ)
Realizes α r = ∀̃[ z ∶ S ] (((z .fst ∈ r .fst) ⇒̃ Related α (z .fst))
                          ∧̃ (Related α (z .fst) ⇒̃ (z .fst ∈ r .fst)))
```

<!--en-->
**Definition** (`IsRel`{.Agda}) The type `IsRel α r`{.Agda} is the underlying type of this truth value, the type of proofs that `r`{.Agda} realizes the class at `α`{.Agda}. It says nothing more about `r`{.Agda}: in particular it does not claim that `r`{.Agda} is a well-order in the object language.
<!--zh-->
**定义** (`IsRel`{.Agda}) 类型 `IsRel α r`{.Agda} 是这个真值的底层类型，即「`r`{.Agda} 在 `α`{.Agda} 处实现这个类」的证明的类型。它对 `r`{.Agda} 不多说什么：特别是并不断言 `r`{.Agda} 在对象语言中是良序。
<!--ja-->
**定義** (`IsRel`{.Agda}) 型 `IsRel α r`{.Agda} はこの真理値の基礎型であり、`r`{.Agda} が `α`{.Agda} でこのクラスを実現することの証明の型である。これは `r`{.Agda} についてそれ以上のことを述べない。特に、`r`{.Agda} が対象言語で整列順序であるとは主張しない。
<!--/-->

```agda
IsRel : V♯ → S → Type (ℓ-suc ℓ)
IsRel α r = ⟨ Realizes α r ⟩♯
```

<!--en-->
**Lemma** (`rel-path`{.Agda}) If `r`{.Agda} realizes the class, then at every element `z`{.Agda} the truth value of membership in `r`{.Agda} equals `Related α (z .fst)`{.Agda}. The two components of the realization proof are exactly the two implications that `hProp♯≡`{.Agda} asks for. This path is the rewriting principle used whenever membership in an arbitrary realizing set must be exchanged for the class.
<!--zh-->
**引理** (`rel-path`{.Agda}) 若 `r`{.Agda} 实现这个类，则在每个元素 `z`{.Agda} 处，属于 `r`{.Agda} 的真值等于 `Related α (z .fst)`{.Agda}。实现证明的两个分量恰是 `hProp♯≡`{.Agda} 所要求的两个蕴涵。每当需要把对任意实现集合的成员关系换成该类时，就用这条路径来改写。
<!--ja-->
**補題** (`rel-path`{.Agda}) `r`{.Agda} がこのクラスを実現するなら、各要素 `z`{.Agda} で、`r`{.Agda} への所属の真理値は `Related α (z .fst)`{.Agda} に等しい。実現の証明の二つの成分は、`hProp♯≡`{.Agda} が求める二つの含意にほかならない。任意の実現集合への所属をクラスに置き換えたいときは、この経路で書き換える。
<!--/-->

```agda
rel-path : (α : V♯) (r : S) → IsRel α r
         → (z : S) → (z .fst ∈ r .fst) ≡ Related α (z .fst)
rel-path α r p z = hProp♯≡ (p z .fst) (p z .snd)
```

<!--en-->
**Lemma** (`rel-unique`{.Agda}) A class has at most one realizing set. Two realizing sets `r`{.Agda}, `r'`{.Agda} agree at every element, since both equal the class there by `rel-path`{.Agda}, and extensionality of the constructible universe (`extensionalL`{.Agda}) identifies them. This is uniqueness of the realizing set only: it does not make the choice of ordinal certificate, endpoints or comparison inside `Related`{.Agda} unique.
<!--zh-->
**引理** (`rel-unique`{.Agda}) 一个类至多有一个实现它的集合。两个实现集合 `r`{.Agda}、`r'`{.Agda} 在每个元素处一致，因为由 `rel-path`{.Agda} 它们在此处都等于该类；可构造宇宙的外延性 (`extensionalL`{.Agda}) 于是把它们等同起来。这只是实现集合的唯一性：它并不使 `Related`{.Agda} 内部的序数证书、端点和比较的选取变得唯一。
<!--ja-->
**補題** (`rel-unique`{.Agda}) クラスを実現する集合は高々一つである。二つの実現集合 `r`{.Agda}、`r'`{.Agda} は各要素で一致する。`rel-path`{.Agda} によりどちらもそこでクラスに等しいからである。構成可能宇宙の外延性 (`extensionalL`{.Agda}) がそれらを同一視する。これは実現集合の一意性にすぎず、`Related`{.Agda} の内部での順序数の証明書、端点、比較の選び方が一意になるわけではない。
<!--/-->

```agda
rel-unique : (α : V♯) (r r' : S) → IsRel α r → IsRel α r' → r ≡ r'
rel-unique α r r' p q = extensionalL
  (λ z → rel-path α r p z ∙ sym (rel-path α r' q z))
```

<!--en-->
**Lemma** (`related-elim`{.Agda}) A related set can be taken apart when the goal is a null proposition `G`{.Agda}. To prove `G`{.Agda} from `Related α z`{.Agda}, it suffices to prove it for every ordinal certificate `o`{.Agda} and all members `a`{.Agda}, `b`{.Agda} of `Lset α`{.Agda} with `z ≡ pr (a .fst) (b .fst)`{.Agda} and `Ordering α o a b`{.Agda}.
<!--zh-->
**引理** (`related-elim`{.Agda}) 当目标是零化命题 `G`{.Agda} 时，可以拆开一个相关的集合。要由 `Related α z`{.Agda} 证明 `G`{.Agda}，只需对每个序数证书 `o`{.Agda} 以及满足 `z ≡ pr (a .fst) (b .fst)`{.Agda} 与 `Ordering α o a b`{.Agda} 的 `Lset α`{.Agda} 的元素 `a`{.Agda}、`b`{.Agda} 证明它。
<!--ja-->
**補題** (`related-elim`{.Agda}) 目標が零化命題 `G`{.Agda} であるとき、関係にある集合は分解できる。`Related α z`{.Agda} から `G`{.Agda} を示すには、各順序数の証明書 `o`{.Agda} と、`z ≡ pr (a .fst) (b .fst)`{.Agda} かつ `Ordering α o a b`{.Agda} を満たす `Lset α`{.Agda} の各要素 `a`{.Agda}、`b`{.Agda} について `G`{.Agda} を示せば十分である。
<!--/-->

```agda
related-elim : (α z : V♯) (G : hProp♯ ℓ (ℓ-suc ℓ))
             → ((o : IsOrd α) (a b : Mem (Lset α))
                → z ≡ pr (a .fst) (b .fst) → ⟨ Ordering α o a b ⟩♯ → ⟨ G ⟩♯)
             → ⟨ Related α z ⟩♯ → ⟨ G ⟩♯
```

<!--en-->
**Proof** The proposition `Related α z`{.Agda} consists of three nested sheaf existentials. Because `G`{.Agda} is null, `recΩ G`{.Agda} eliminates them one after another, and the hypothesis `k`{.Agda} consumes the certificate, the two endpoints, and the pair of the equation with the comparison that these eliminations provide.
<!--zh-->
**证明** 命题 `Related α z`{.Agda} 由三重嵌套的层化存在量化组成。由于 `G`{.Agda} 是零化命题，`recΩ G`{.Agda} 逐重消去它们，而假设 `k`{.Agda} 使用这些消去所提供的证书、两个端点，以及等式与比较所成的对。
<!--ja-->
**証明** 命題 `Related α z`{.Agda} は三重の層化存在量化からなる。`G`{.Agda} が零化命題なので、`recΩ G`{.Agda} がそれらを順に除去し、仮定 `k`{.Agda} がこれらの除去が与える証明書、二つの端点、そして等式と比較の対を消費する。
<!--/-->

```agda
related-elim α z G k = recΩ G λ s →
  recΩ G (λ t → recΩ G (λ u → k (s .fst) (t .fst) (u .fst) (u .snd .fst) (u .snd .snd)) (t .snd))
    (s .snd)
```

<!--en-->
## Reading a pair as a comparison

For fixed members `a`{.Agda} and `b`{.Agda}, the class and the order must say the same thing: the pair of `a`{.Agda} and `b`{.Agda} is related exactly when `a`{.Agda} precedes `b`{.Agda}. One direction only has to produce witnesses. The other is harder, because `Related`{.Agda} only provides some certificate and some endpoints whose pair equals the given one, and these have to be identified with the fixed ones.
<!--zh-->
## 把对读作比较

对固定的元素 `a`{.Agda} 与 `b`{.Agda}，类与序必须说同一件事：`a`{.Agda} 与 `b`{.Agda} 的对相关，当且仅当 `a`{.Agda} 在 `b`{.Agda} 之前。一个方向只需造出见证；另一个方向较难，因为 `Related`{.Agda} 只提供某个证书和某两个端点，它们的对等于给定的对，而这些必须与固定的证书和端点等同起来。
<!--ja-->
## 対を比較として読む

固定された要素 `a`{.Agda} と `b`{.Agda} について、クラスと順序は同じことを述べなければならない。`a`{.Agda} と `b`{.Agda} の対が関係にあるのは、`a`{.Agda} が `b`{.Agda} に先行するときに限る。一方の向きは証人を作るだけでよい。もう一方は難しい。`Related`{.Agda} が与えるのは、対が与えられた対に等しいようなある証明書とある端点にすぎず、それらを固定されたものと同一視しなければならないからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (α : V♯) (oα : IsOrd α) (a b : Mem (Lset α)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`related-in`{.Agda}) If `a`{.Agda} precedes `b`{.Agda} in the order of the stage, then their pair is related. The witnesses are the certificate `oα`{.Agda}, the endpoints `a`{.Agda} and `b`{.Agda} themselves, and the reflexive equation.
<!--zh-->
**引理** (`related-in`{.Agda}) 若 `a`{.Agda} 在该[层]{.term-ref #stage}的序中先于 `b`{.Agda}，则它们的对相关。见证是证书 `oα`{.Agda}、端点 `a`{.Agda} 与 `b`{.Agda} 本身，以及自反的等式。
<!--ja-->
**補題** (`related-in`{.Agda}) `a`{.Agda} がこの段階の順序で `b`{.Agda} に先行するなら、それらの対は関係にある。証人は、証明書 `oα`{.Agda}、端点 `a`{.Agda} と `b`{.Agda} 自身、そして反射的な等式である。
<!--/-->

```agda
  related-in : relOf (orderAt α oα) a b → ⟨ Related α (pr (a .fst) (b .fst)) ⟩♯
  related-in h = ∣ oα , ∣ a , ∣ b , (refl , h) ∣♯ ∣♯ ∣♯
```

<!--en-->
**Lemma** (`related-out`{.Agda}) Conversely, if the pair of `a`{.Agda} and `b`{.Agda} is related, then `a`{.Agda} precedes `b`{.Agda}.
<!--zh-->
**引理** (`related-out`{.Agda}) 反过来，若 `a`{.Agda} 与 `b`{.Agda} 的对相关，则 `a`{.Agda} 在 `b`{.Agda} 之前。
<!--ja-->
**補題** (`related-out`{.Agda}) 逆に、`a`{.Agda} と `b`{.Agda} の対が関係にあるなら、`a`{.Agda} は `b`{.Agda} に先行する。
<!--/-->

```agda
  related-out : ⟨ Related α (pr (a .fst) (b .fst)) ⟩♯ → relOf (orderAt α oα) a b
```

<!--en-->
**Proof** The goal `Ordering α oα a b`{.Agda} is a null proposition, so `related-elim`{.Agda} applies. It remains to treat the data it provides, which the local function `atOrd`{.Agda} consumes.
<!--zh-->
**证明** 目标 `Ordering α oα a b`{.Agda} 是零化命题，所以 `related-elim`{.Agda} 适用。剩下要处理的是它提供的数据，局部函数 `atOrd`{.Agda} 负责使用它们。
<!--ja-->
**証明** 目標 `Ordering α oα a b`{.Agda} は零化命題なので、`related-elim`{.Agda} が適用できる。残るのはそれが与えるデータの処理であり、局所関数 `atOrd`{.Agda} がそれを消費する。
<!--/-->

```agda
  related-out = related-elim α (pr (a .fst) (b .fst)) (Ordering α oα a b) atOrd
    where
```

<!--en-->
Here `o`{.Agda} is some certificate that `α`{.Agda} is an ordinal, `a'`{.Agda} and `b'`{.Agda} are some endpoints, `q`{.Agda} says that the pair of `a`{.Agda} and `b`{.Agda} equals the pair of `a'`{.Agda} and `b'`{.Agda}, and `k`{.Agda} is the comparison of `a'`{.Agda} and `b'`{.Agda} under `o`{.Agda}. We have to move this comparison to the fixed data.
<!--zh-->
这里 `o`{.Agda} 是 `α`{.Agda} 为序数的某个证书，`a'`{.Agda} 与 `b'`{.Agda} 是某两个端点，`q`{.Agda} 说 `a`{.Agda} 与 `b`{.Agda} 的对等于 `a'`{.Agda} 与 `b'`{.Agda} 的对，`k`{.Agda} 是在 `o`{.Agda} 之下 `a'`{.Agda} 与 `b'`{.Agda} 的比较。我们要把这个比较移到固定的数据上。
<!--ja-->
ここで `o`{.Agda} は `α`{.Agda} が順序数であることのある証明書、`a'`{.Agda} と `b'`{.Agda} はある端点であり、`q`{.Agda} は `a`{.Agda} と `b`{.Agda} の対が `a'`{.Agda} と `b'`{.Agda} の対に等しいことを述べ、`k`{.Agda} は `o`{.Agda} のもとでの `a'`{.Agda} と `b'`{.Agda} の比較である。この比較を固定されたデータの上へ移さなければならない。
<!--/-->

```agda
    atOrd : (o : IsOrd α) (a' b' : Mem (Lset α))
          → pr (a .fst) (b .fst) ≡ pr (a' .fst) (b' .fst)
          → ⟨ Ordering α o a' b' ⟩♯ → ⟨ Ordering α oα a b ⟩♯
```

<!--en-->
Being an ordinal is a proposition (`isPropIsOrd`{.Agda}), so `o`{.Agda} and `oα`{.Agda} are equal, and transport along this equation replaces the certificate. Equalities `ea`{.Agda} and `eb`{.Agda} between the old and the new endpoints then transport the comparison to `a`{.Agda} and `b`{.Agda}. The three identifications together turn `k`{.Agda} into the required comparison.
<!--zh-->
是序数是命题 (`isPropIsOrd`{.Agda})，所以 `o`{.Agda} 与 `oα`{.Agda} 相等，沿这个等式传输即替换了证书。新旧端点之间的等式 `ea`{.Agda} 与 `eb`{.Agda} 再把比较传输到 `a`{.Agda} 与 `b`{.Agda}。这三个等同合起来把 `k`{.Agda} 变成所需的比较。
<!--ja-->
順序数であることは命題なので (`isPropIsOrd`{.Agda})、`o`{.Agda} と `oα`{.Agda} は等しく、この等式に沿った輸送が証明書を置き換える。続いて、古い端点と新しい端点の間の等式 `ea`{.Agda} と `eb`{.Agda} が、比較を `a`{.Agda} と `b`{.Agda} へ輸送する。この三つの同一視により、`k`{.Agda} は求める比較になる。
<!--/-->

```agda
    atOrd o a' b' q k = subst2 (relOf (orderAt α oα)) (sym ea) (sym eb)
      (subst (λ o' → relOf (orderAt α o') a' b') (isPropIsOrd α o oα) k)
      where
```

<!--en-->
The endpoints are identified by injectivity of the pair. A member of a stage is a dependent pair of a set and a proof of membership in `Lset α`{.Agda}. Injectivity of `pr`{.Agda} (`pr-inj`{.Agda}) gives equal underlying sets, and since membership is a proposition, `Σ≡Prop`{.Agda} lifts this to equality of the members. Here is the first endpoint.
<!--zh-->
端点由对的单射性等同起来。[层]{.term-ref #stage}的元素是集合与它属于 `Lset α`{.Agda} 的证明所成的依值对。`pr`{.Agda} 的单射性 (`pr-inj`{.Agda}) 给出[底层]{.gloss}集合相等，又因为成员关系是命题，`Σ≡Prop`{.Agda} 把它提升为元素相等。下面是第一个端点。
<!--ja-->
端点は対の単射性で同一視される。段階の要素は、集合と、それが `Lset α`{.Agda} に属することの証明の依存対である。`pr`{.Agda} の単射性 (`pr-inj`{.Agda}) が基礎の集合の等しさを与え、所属は命題なので、`Σ≡Prop`{.Agda} がそれを要素の等しさへ持ち上げる。まず第一の端点である。
<!--/-->

```agda
      ea : a ≡ a'
      ea = Σ≡Prop (λ x → (x ∈ Lset α) .fst .snd) (pr-inj q .fst)
```

<!--en-->
The second endpoint is identified in the same way, from the second component of `pr-inj q`{.Agda}.
<!--zh-->
第二个端点用同样的办法等同，取自 `pr-inj q`{.Agda} 的第二个分量。
<!--ja-->
第二の端点も同様に、`pr-inj q`{.Agda} の第二成分から同一視される。
<!--/-->

```agda
      eb : b ≡ b'
      eb = Σ≡Prop (λ x → (x ∈ Lset α) .fst .snd) (pr-inj q .snd)
```

</div>
</details>

<!--en-->
## Any realizing set, read at both shapes

The representation results below are stated for an arbitrary set `r`{.Agda} that realizes the class, not only for the set that the recursion will construct. They say that `r`{.Agda} contains the pair of two members exactly when the order compares them. The realization proof, however, speaks about elements of `S`{.Agda}, while the pair of two plain members is a plain set. To bridge the gap, each member becomes an element of `S`{.Agda} (this uses that `α`{.Agda} is an ordinal), and the internal pair `prʟ`{.Agda} of the model has the plain pair as its underlying set (`prʟ-fst`{.Agda}). The four private functions below transport membership in `r`{.Agda} and relatedness along this equation, in both directions.
<!--zh-->
## 任意的实现集合，在两种形状下读取

下面的表示结果是对任意实现这个类的集合 `r`{.Agda} 陈述的，而不仅仅对递归将要构造的那个集合。它们说：`r`{.Agda} 包含两个元素的对，当且仅当序比较这两个元素。然而实现证明谈论的是 `S`{.Agda} 的元素，两个普通元素的对却是一个普通集合。为了弥合这一差距，每个元素都被变成 `S`{.Agda} 的元素 (这用到 `α`{.Agda} 是序数)，而模型的内部对 `prʟ`{.Agda} 以普通对为[底层]{.gloss}集合 (`prʟ-fst`{.Agda})。下面四个私有函数沿这个等式在两个方向上传输对 `r`{.Agda} 的成员关系与相关性。
<!--ja-->
## 任意の実現集合を二つの形で読む

以下の表現の結果は、再帰が構成する集合だけでなく、このクラスを実現する任意の集合 `r`{.Agda} について述べられる。それらは、`r`{.Agda} が二つの要素の対を含むのは、順序がそれらを比較するときに限ることを述べる。ところが実現の証明が語るのは `S`{.Agda} の要素であり、二つのふつうの要素の対はふつうの集合である。この隔たりを埋めるために、各要素を `S`{.Agda} の要素にする (これには `α`{.Agda} が順序数であることを使う)。モデルの内部の対 `prʟ`{.Agda} は、ふつうの対を基礎の集合としてもつ (`prʟ-fst`{.Agda})。以下の四つの私的な関数は、この等式に沿って `r`{.Agda} への所属と関係を両方向に輸送する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (α : V♯) (oα : IsOrd α) (r : S) (hr : IsRel α r) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
First, `memL`{.Agda} sends a member of `Lset α`{.Agda} to an element of `S`{.Agda}, with `Lset→isL`{.Agda} supplying the proof that it is constructible.
<!--zh-->
首先，`memL`{.Agda} 把 `Lset α`{.Agda} 的元素送到 `S`{.Agda} 的元素，其可构造性的证明由 `Lset→isL`{.Agda} 提供。
<!--ja-->
まず `memL`{.Agda} は `Lset α`{.Agda} の要素を `S`{.Agda} の要素に送る。構成可能であることの証明は `Lset→isL`{.Agda} が与える。
<!--/-->

```agda
  private
    memL : Mem (Lset α) → S
    memL c = c .fst , Lset→isL α oα (c .fst) (c .snd)
```

<!--en-->
The function `toPlain`{.Agda} moves membership in `r`{.Agda} from the internal pair of the two elements to the plain pair of the underlying sets.
<!--zh-->
函数 `toPlain`{.Agda} 把对 `r`{.Agda} 的成员关系从两个元素的内部对移到[底层]{.gloss}集合的普通对。
<!--ja-->
関数 `toPlain`{.Agda} は、`r`{.Agda} への所属を、二つの要素の内部の対から基礎の集合のふつうの対へ移す。
<!--/-->

```agda
    toPlain : (a b : Mem (Lset α)) → (prʟ (memL a) (memL b)) .fst ∈ᵗ r .fst
            → pr (a .fst) (b .fst) ∈ᵗ r .fst
    toPlain a b = subst (λ x → x ∈ᵗ r .fst) (prʟ-fst (memL a) (memL b))
```

<!--en-->
The function `fromPlain`{.Agda} moves it back, using the inverse of the same equation.
<!--zh-->
函数 `fromPlain`{.Agda} 用同一个等式的逆把它移回来。
<!--ja-->
関数 `fromPlain`{.Agda} は、同じ等式の逆を使ってそれを戻す。
<!--/-->

```agda
    fromPlain : (a b : Mem (Lset α)) → pr (a .fst) (b .fst) ∈ᵗ r .fst
              → (prʟ (memL a) (memL b)) .fst ∈ᵗ r .fst
    fromPlain a b = subst (λ x → x ∈ᵗ r .fst) (sym (prʟ-fst (memL a) (memL b)))
```

<!--en-->
The function `relToPlain`{.Agda} does the same for the class itself, moving the relatedness of the internal pair to the relatedness of the plain pair.
<!--zh-->
函数 `relToPlain`{.Agda} 对类本身做同样的事，把内部对的相关性移到普通对的相关性。
<!--ja-->
関数 `relToPlain`{.Agda} は、クラスそのものについて同じことを行い、内部の対の関係をふつうの対の関係へ移す。
<!--/-->

```agda
    relToPlain : (a b : Mem (Lset α)) → ⟨ Related α ((prʟ (memL a) (memL b)) .fst) ⟩♯
               → ⟨ Related α (pr (a .fst) (b .fst)) ⟩♯
    relToPlain a b = subst (λ x → ⟨ Related α x ⟩♯) (prʟ-fst (memL a) (memL b))
```

<!--en-->
The function `relFromPlain`{.Agda} is its inverse.
<!--zh-->
函数 `relFromPlain`{.Agda} 是它的逆。
<!--ja-->
関数 `relFromPlain`{.Agda} はその逆である。
<!--/-->

```agda
    relFromPlain : (a b : Mem (Lset α)) → ⟨ Related α (pr (a .fst) (b .fst)) ⟩♯
                 → ⟨ Related α ((prʟ (memL a) (memL b)) .fst) ⟩♯
    relFromPlain a b = subst (λ x → ⟨ Related α x ⟩♯) (sym (prʟ-fst (memL a) (memL b)))
```

<!--en-->
**Lemma** (`rel-fill`{.Agda}) Every pair compared by the order occurs in a realizing set `r`{.Agda}: the pair of `a`{.Agda} and `b`{.Agda} belongs to `r`{.Agda} whenever `a`{.Agda} precedes `b`{.Agda}.
<!--zh-->
**引理** (`rel-fill`{.Agda}) 序所比较的每个对都出现在实现集合 `r`{.Agda} 中：只要 `a`{.Agda} 在 `b`{.Agda} 之前，`a`{.Agda} 与 `b`{.Agda} 的对就属于 `r`{.Agda}。
<!--ja-->
**補題** (`rel-fill`{.Agda}) 順序が比較するすべての対は実現集合 `r`{.Agda} に現れる。`a`{.Agda} が `b`{.Agda} に先行するなら、`a`{.Agda} と `b`{.Agda} の対は `r`{.Agda} に属する。
<!--/-->

```agda
  rel-fill : (a b : Mem (Lset α)) → relOf (orderAt α oα) a b
           → pr (a .fst) (b .fst) ∈ᵗ r .fst
```

<!--en-->
**Proof** By `related-in`{.Agda} the plain pair is related, `relFromPlain`{.Agda} reads this at the internal pair, the second component of the realization proof gives membership of the internal pair in `r`{.Agda}, and `toPlain`{.Agda} returns to the plain pair.
<!--zh-->
**证明** 由 `related-in`{.Agda}，普通对相关；`relFromPlain`{.Agda} 把这一点读到内部对上；实现证明的第二个分量给出内部对属于 `r`{.Agda}；最后 `toPlain`{.Agda} 回到普通对。
<!--ja-->
**証明** `related-in`{.Agda} によりふつうの対は関係にあり、`relFromPlain`{.Agda} がこれを内部の対で読み、実現の証明の第二成分が内部の対の `r`{.Agda} への所属を与え、`toPlain`{.Agda} がふつうの対へ戻る。
<!--/-->

```agda
  rel-fill a b h = toPlain a b
    (hr (prʟ (memL a) (memL b)) .snd (relFromPlain a b (related-in α oα a b h)))
```

<!--en-->
**Lemma** (`rel-rep`{.Agda}) Conversely, if the pair of `a`{.Agda} and `b`{.Agda} belongs to `r`{.Agda}, then `a`{.Agda} precedes `b`{.Agda}.
<!--zh-->
**引理** (`rel-rep`{.Agda}) 反过来，若 `a`{.Agda} 与 `b`{.Agda} 的对属于 `r`{.Agda}，则 `a`{.Agda} 在 `b`{.Agda} 之前。
<!--ja-->
**補題** (`rel-rep`{.Agda}) 逆に、`a`{.Agda} と `b`{.Agda} の対が `r`{.Agda} に属するなら、`a`{.Agda} は `b`{.Agda} に先行する。
<!--/-->

```agda
  rel-rep : (a b : Mem (Lset α))
          → pr (a .fst) (b .fst) ∈ᵗ r .fst → relOf (orderAt α oα) a b
```

<!--en-->
**Proof** The route of `rel-fill`{.Agda} is reversed. Membership of the plain pair becomes membership of the internal pair by `fromPlain`{.Agda}; the first component of the realization proof reads it as relatedness; `relToPlain`{.Agda} returns to the plain pair; and `related-out`{.Agda} turns relatedness into the comparison.
<!--zh-->
**证明** 把 `rel-fill`{.Agda} 的路线倒过来。普通对的成员关系经 `fromPlain`{.Agda} 变成内部对的成员关系；实现证明的第一个分量把它读作相关性；`relToPlain`{.Agda} 回到普通对；最后 `related-out`{.Agda} 把相关性变成比较。
<!--ja-->
**証明** `rel-fill`{.Agda} の道筋を逆にたどる。ふつうの対への所属は `fromPlain`{.Agda} で内部の対への所属になり、実現の証明の第一成分がそれを関係として読み、`relToPlain`{.Agda} がふつうの対へ戻り、`related-out`{.Agda} が関係を比較に変える。
<!--/-->

```agda
  rel-rep a b h = related-out α oα a b
    (relToPlain a b (hr (prʟ (memL a) (memL b)) .fst (fromPlain a b h)))
```

<!--en-->
Later arguments do not index the members of a stage by dependent pairs but by its canonical small presentation `⟪ Lset α ⟫`{.Agda}, because the type of members of a set may be too large. An index `m`{.Agda} embeds into the hierarchy by `⟪ Lset α ⟫↪`{.Agda} and carries the proof of membership that `member`{.Agda} supplies, so it determines a member of `Lset α`{.Agda}.
<!--zh-->
后面的论证不用依值对来索引[层]{.term-ref #stage}的元素，而用它的典范小呈现 `⟪ Lset α ⟫`{.Agda}，因为一个集合的元素所成的类型可能太大。下标 `m`{.Agda} 经 `⟪ Lset α ⟫↪`{.Agda} 嵌入[层级]{.term-ref #hierarchy}，并带着 `member`{.Agda} 所提供的成员关系证明，所以它确定了 `Lset α`{.Agda} 的一个元素。
<!--ja-->
後の議論は、段階の要素を依存対ではなく、その標準的な小さな提示 `⟪ Lset α ⟫`{.Agda} で添字づける。集合の要素の型は大きすぎることがあるからである。添字 `m`{.Agda} は `⟪ Lset α ⟫↪`{.Agda} によって階層に埋め込まれ、`member`{.Agda} が与える所属の証明を伴うので、`Lset α`{.Agda} の一つの要素を定める。
<!--/-->

```agda
  private
    atIx : ⟪ Lset α ⟫ → Mem (Lset α)
    atIx m = ⟪ Lset α ⟫↪ m , member (Lset α) m
```

<!--en-->
Carrying the order of the stage along this correspondence gives a strict order on the small index type, written `≺ᶜ`{.Agda}. It is the same comparison seen through the embedding, so the two statements below need no new order-theoretic argument.
<!--zh-->
沿这个对应传送该[层]{.term-ref #stage}的序，便得到小下标类型上的严格序，记作 `≺ᶜ`{.Agda}。它是经由嵌入看到的同一个比较，所以下面两条陈述不需要新的序论证明。
<!--ja-->
この対応に沿って段階の順序を運ぶと、小さな添字型上の狭義順序が得られ、これを `≺ᶜ`{.Agda} と書く。これは埋め込みを通して見た同じ比較なので、以下の二つの主張に新しい順序論の議論は要らない。
<!--/-->

```agda
  open SWO♯ (carry (Lset α) (orderAt α oα)) using () renaming ( _<∙_ to _≺ᶜ_ )
```

<!--en-->
**Lemma** (`ixRel-fill`{.Agda}) If the index `u`{.Agda} precedes the index `v`{.Agda}, then the pair of the members that they embed belongs to `r`{.Agda}. This is `rel-fill`{.Agda} at the members named by the indices.
<!--zh-->
**引理** (`ixRel-fill`{.Agda}) 若下标 `u`{.Agda} 先于下标 `v`{.Agda}，则它们所嵌入的元素的对属于 `r`{.Agda}。这就是 `rel-fill`{.Agda} 在下标所指名的元素上的情形。
<!--ja-->
**補題** (`ixRel-fill`{.Agda}) 添字 `u`{.Agda} が添字 `v`{.Agda} に先行するなら、それらが埋め込む要素の対は `r`{.Agda} に属する。これは添字が指す要素での `rel-fill`{.Agda} である。
<!--/-->

```agda
  ixRel-fill : (u v : ⟪ Lset α ⟫) → u ≺ᶜ v
             → pr (⟪ Lset α ⟫↪ u) (⟪ Lset α ⟫↪ v) ∈ᵗ r .fst
  ixRel-fill u v = rel-fill (atIx u) (atIx v)
```

<!--en-->
**Lemma** (`ixRel-rep`{.Agda}) Conversely, membership of that pair in `r`{.Agda} means that `u`{.Agda} precedes `v`{.Agda}. This is `rel-rep`{.Agda} at the same members.
<!--zh-->
**引理** (`ixRel-rep`{.Agda}) 反过来，该对属于 `r`{.Agda} 意味着 `u`{.Agda} 先于 `v`{.Agda}。这就是 `rel-rep`{.Agda} 在同样的元素上的情形。
<!--ja-->
**補題** (`ixRel-rep`{.Agda}) 逆に、その対が `r`{.Agda} に属するなら、`u`{.Agda} は `v`{.Agda} に先行する。これは同じ要素での `rel-rep`{.Agda} である。
<!--/-->

```agda
  ixRel-rep : (u v : ⟪ Lset α ⟫)
            → pr (⟪ Lset α ⟫↪ u) (⟪ Lset α ⟫↪ v) ∈ᵗ r .fst → u ≺ᶜ v
  ixRel-rep u v = rel-rep (atIx u) (atIx v)
```

</div>
</details>

<!--en-->
## Tables of stage relations

A set realizing the class at `α`{.Agda} is produced by recursion along the ordinals, so the relations at all smaller indices must be available at once, as one set of pairs `pr c r`{.Agda} where `r`{.Agda} realizes the class at `c`{.Agda}. This is a table in the sense of the module `Table`{.Agda}, with `Realizes`{.Agda} as the relation that says what to record at an index. Two of its conditions on a table `h`{.Agda} over a bound `B`{.Agda} are used below. Correctness (`Values h B`{.Agda}) says that if the pair of an index `c`{.Agda} below `B`{.Agda} with some `r`{.Agda} is recorded in `h`{.Agda}, then `r`{.Agda} realizes the class at `c`{.Agda}. Completeness (`Entries h B`{.Agda}) says that at every `c`{.Agda} below `B`{.Agda} some entry is recorded, in the sense of the sheaf existential.
<!--zh-->
## [层]{.term-ref #stage}序关系的表

在 `α`{.Agda} 处实现这个类的集合是沿序数递归产生的，所以所有更小的下标处的关系必须同时可用，作为一个由对 `pr c r`{.Agda} 组成的集合，其中 `r`{.Agda} 在 `c`{.Agda} 处实现这个类。这就是模块 `Table`{.Agda} 意义下的表，其中 `Realizes`{.Agda} 是说明在每个下标处应记录什么的关系。界集 `B`{.Agda} 上的表 `h`{.Agda} 的两个条件将在下文用到。正确性 (`Values h B`{.Agda}) 说：若 `B`{.Agda} 之下的下标 `c`{.Agda} 与某个 `r`{.Agda} 所成的对记录在 `h`{.Agda} 中，则 `r`{.Agda} 在 `c`{.Agda} 处实现这个类。完备性 (`Entries h B`{.Agda}) 说：在 `B`{.Agda} 之下的每个 `c`{.Agda} 处都记录了某个条目，这里取层化存在量化的意义。
<!--ja-->
## 段階の関係の表

`α`{.Agda} でクラスを実現する集合は順序数に沿った再帰で作られるので、より小さいすべての添字での関係を一度に使えなければならない。それは、対 `pr c r`{.Agda} からなる一つの集合であり、`r`{.Agda} は `c`{.Agda} でクラスを実現する。これはモジュール `Table`{.Agda} の意味での表であり、各添字で何を記録するかを述べる関係として `Realizes`{.Agda} を用いる。界集合 `B`{.Agda} 上の表 `h`{.Agda} についての二つの条件を以下で使う。正しさ (`Values h B`{.Agda}) は、`B`{.Agda} の下の添字 `c`{.Agda} とある `r`{.Agda} の対が `h`{.Agda} に記録されているなら、`r`{.Agda} が `c`{.Agda} でクラスを実現することを述べる。完備さ (`Entries h B`{.Agda}) は、`B`{.Agda} の下のすべての `c`{.Agda} で何らかの項目が記録されていることを、層化存在量化の意味で述べる。
<!--/-->

```agda
private module RT = Table Realizes
open RT public using ( Values; Entries )
```

<!--en-->
## One step of the recursion, described by a formula

The table is built by recursion along the ordinals. At an ordinal `B`{.Agda} the table below `B`{.Agda} is given, and one step must produce the set that realizes the class at `B`{.Agda}. In the constructible universe this step has to be a formula of the object language, because the sets involved are obtained by replacement and separation, which are stated for formulas. This chapter does not fix such a formula. It assumes one, in two forms. The formula `Cond b f`{.Agda} has the candidate member at its first position and refers to the bound and to the table by the positions `b`{.Agda} and `f`{.Agda} of the environment; this is the form needed when the bound and the table are bound variables inside the graph of the recursion. The formula `Cond₀ B F`{.Agda} has the candidate as its only free variable and names the bound `B`{.Agda} and the table `F`{.Agda} as constants; separation needs this form. Two hypotheses say what the formulas mean. If the bound is an ordinal and the table is correct and complete below it, then a candidate `z`{.Agda} satisfies the formula exactly when `Related`{.Agda} holds of `z`{.Agda} at the bound. This meaning is an equality of truth values, so the two sides are interchangeable in proofs.
<!--zh-->
## 递归的一步，由公式描述

表是沿序数递归构造的。在序数 `B`{.Agda} 处，`B`{.Agda} 之下的表已经给定，递归的一步必须产生在 `B`{.Agda} 处实现这个类的集合。在可构造宇宙中，这一步必须是对象语言的公式，因为所涉及的集合由替换与分离得到，而替换与分离是针对公式陈述的。本章并不固定这样的公式，而是假设有一条，且分两种形式。公式 `Cond b f`{.Agda} 把候选元素放在第一个位置，并通过环境中的位置 `b`{.Agda} 与 `f`{.Agda} 指称界集和表；当界集和表在递归的图中是约束变元时，需要这一形式。公式 `Cond₀ B F`{.Agda} 以候选元素为唯一的自由变元，把界集 `B`{.Agda} 与表 `F`{.Agda} 当作常元；分离需要这一形式。两条假设说明这两条公式的含义：若界集是序数，且表在它之下正确而完备，则候选元素 `z`{.Agda} 满足公式，当且仅当 `Related`{.Agda} 在该界集处对 `z`{.Agda} 成立。这一含义是真值之间的等式，所以两边在证明中可以互换。
<!--ja-->
## 再帰の一ステップを論理式で記述する

表は順序数に沿った再帰で構成される。順序数 `B`{.Agda} では `B`{.Agda} の下の表が与えられており、再帰の一ステップは `B`{.Agda} でクラスを実現する集合を作らなければならない。構成可能宇宙では、このステップは対象言語の論理式でなければならない。関わる集合は置換と分出で得られ、これらは論理式について述べられるからである。本章はそのような論理式を固定せず、二つの形のものを仮定する。論理式 `Cond b f`{.Agda} は候補の要素を最初の位置に置き、界集合と表を環境の位置 `b`{.Agda} と `f`{.Agda} で参照する。界集合と表が再帰のグラフの内部で束縛変数であるときに、この形が必要になる。論理式 `Cond₀ B F`{.Agda} は候補だけを唯一の自由変数とし、界集合 `B`{.Agda} と表 `F`{.Agda} を定数として名指す。分出はこの形を必要とする。二つの仮定が論理式の意味を述べる。界集合が順序数で、表がその下で正しく完備であれば、候補 `z`{.Agda} が論理式を満たすのは、その界集合で `Related`{.Agda} が `z`{.Agda} について成り立つときに限る。この意味は真理値の間の等式なので、証明の中で両辺を取り替えられる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Described
  (Cond : ∀ {n} → Fin n → Fin n → Formula S (suc n))
  (Cond₀ : S → S → Formula S 1)
  (cond-spec : ∀ {n} (b f : Fin n) (γ : Vec S n) → IsOrd ((lookup b γ) .fst)
             → Values (lookup f γ) ((lookup b γ) .fst)
             → Entries (lookup f γ) ((lookup b γ) .fst)
             → (z : S)
             → ((z ∷ γ) ⊨ Cond b f) ≡ Related ((lookup b γ) .fst) (z .fst))
  (cond₀-spec : (b f : S) → IsOrd (b .fst)
              → Values f (b .fst) → Entries f (b .fst)
              → (z : S) → ((z ∷ []) ⊨ Cond₀ b f) ≡ Related (b .fst) (z .fst))
  where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`StepAt`{.Agda}) From the variable form we obtain the formula that the recursion iterates. `StepAt v b f`{.Agda} says that the set at position `v`{.Agda} has exactly the members that satisfy `Cond b f`{.Agda}, by `extAt`{.Agda}. It describes a candidate set by extension. Whether such a set exists is a separate matter, settled below.
<!--zh-->
**定义** (`StepAt`{.Agda}) 由变元形式我们得到递归所迭代的公式。`StepAt v b f`{.Agda} 借助 `extAt`{.Agda} 说：位置 `v`{.Agda} 处的集合恰以满足 `Cond b f`{.Agda} 的元素为元素。它按外延描述一个候选集合，这样的集合是否存在是另一个问题，下文再解决。
<!--ja-->
**定義** (`StepAt`{.Agda}) 変数の形から、再帰が反復する論理式が得られる。`StepAt v b f`{.Agda} は、`extAt`{.Agda} により、位置 `v`{.Agda} の集合が `Cond b f`{.Agda} を満たす要素をちょうど要素にもつことを述べる。これは候補の集合を外延で記述するだけであり、そのような集合が存在するかどうかは別の問題で、以下で解決される。
<!--/-->

```agda
  StepAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
  StepAt v b f = extAt v (Cond b f)
```

<!--en-->
The step formula is adequate for the class when it is read at a good environment. Fix an environment `γ`{.Agda} whose position `b`{.Agda} holds an ordinal and whose position `f`{.Agda} holds a table that is correct and complete below it. By the first hypothesis, satisfaction of `Cond b f`{.Agda} is then the same as relatedness. The two lemmas below read `StepAt`{.Agda} in both directions: the set at `v`{.Agda} satisfies the step exactly when it realizes the class. They are what the table construction demands of a step.
<!--zh-->
步进公式在好的环境中读取时，对这个类是充分的。固定一个环境 `γ`{.Agda}，其位置 `b`{.Agda} 保存一个序数，位置 `f`{.Agda} 保存一个在它之下正确而完备的表。由第一条假设，`Cond b f`{.Agda} 的满足就与相关性相同。下面两条引理在两个方向上读取 `StepAt`{.Agda}：`v`{.Agda} 处的集合满足这一步，当且仅当它实现这个类。它们正是表的构造对步进所要求的。
<!--ja-->
ステップの論理式は、良い環境で読むとクラスに対して妥当である。環境 `γ`{.Agda} を固定し、その位置 `b`{.Agda} は順序数を、位置 `f`{.Agda} はその下で正しく完備な表を保持するとする。第一の仮定により、`Cond b f`{.Agda} の充足は関係と同じになる。以下の二つの補題は `StepAt`{.Agda} を両方向に読む。`v`{.Agda} の集合がステップを満たすのは、それがクラスを実現するときに限る。これらは、表の構成がステップに要求するものである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (v b f : Fin n) (γ : Vec S n)
           (ob : IsOrd ((lookup b γ) .fst))
           (vals : Values (lookup f γ) ((lookup b γ) .fst))
           (ents : Entries (lookup f γ) ((lookup b γ) .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The first hypothesis, applied to the fixed data, gives `same`{.Agda}: for every element `z`{.Agda}, satisfaction of `Cond b f`{.Agda} at `z ∷ γ`{.Agda} equals relatedness of `z`{.Agda} at the ordinal in position `b`{.Agda}.
<!--zh-->
把第一条假设用于固定的数据，得到 `same`{.Agda}：对每个元素 `z`{.Agda}，`Cond b f`{.Agda} 在 `z ∷ γ`{.Agda} 处的满足等于 `z`{.Agda} 在位置 `b`{.Agda} 的序数处的相关性。
<!--ja-->
第一の仮定を固定されたデータに適用すると `same`{.Agda} が得られる。各要素 `z`{.Agda} について、`Cond b f`{.Agda} の `z ∷ γ`{.Agda} での充足は、位置 `b`{.Agda} の順序数での `z`{.Agda} の関係に等しい。
<!--/-->

```agda
    private
      same : (z : S) → ((z ∷ γ) ⊨ Cond b f) ≡ Related ((lookup b γ) .fst) (z .fst)
      same = cond-spec b f γ ob vals ents
```

<!--en-->
**Lemma** (`step-rel`{.Agda}) If the set at position `v`{.Agda} satisfies `StepAt v b f`{.Agda}, then it realizes the class at the ordinal in position `b`{.Agda}.
<!--zh-->
**引理** (`step-rel`{.Agda}) 若位置 `v`{.Agda} 处的集合满足 `StepAt v b f`{.Agda}，则它在位置 `b`{.Agda} 的序数处实现这个类。
<!--ja-->
**補題** (`step-rel`{.Agda}) 位置 `v`{.Agda} の集合が `StepAt v b f`{.Agda} を満たすなら、それは位置 `b`{.Agda} の順序数でクラスを実現する。
<!--/-->

```agda
    step-rel : ⟨ γ ⊨ StepAt v b f ⟩♯ → IsRel ((lookup b γ) .fst) (lookup v γ)
```

<!--en-->
**Proof** The realization has two components. Membership in the set at `v`{.Agda} gives satisfaction of `Cond b f`{.Agda} by `extAt-out`{.Agda}, and `same`{.Agda} turns it into relatedness. Conversely, relatedness becomes satisfaction by the inverse of `same`{.Agda}, and `extAt-in`{.Agda} turns satisfaction into membership.
<!--zh-->
**证明** 实现有两个分量。属于 `v`{.Agda} 处的集合，由 `extAt-out`{.Agda} 给出 `Cond b f`{.Agda} 的满足，`same`{.Agda} 再把它变成相关性。反过来，相关性经 `same`{.Agda} 的逆变成满足，`extAt-in`{.Agda} 再把满足变成成员关系。
<!--ja-->
**証明** 実現には二つの成分がある。`v`{.Agda} の集合への所属は、`extAt-out`{.Agda} により `Cond b f`{.Agda} の充足を与え、`same`{.Agda} がそれを関係に変える。逆に、関係は `same`{.Agda} の逆で充足になり、`extAt-in`{.Agda} が充足を所属に変える。
<!--/-->

```agda
    step-rel h z =
        (λ hz → subst ⟨_⟩♯ (same z) (extAt-out v (Cond b f) γ h z hz))
      , (λ hz → extAt-in v (Cond b f) γ h z (subst ⟨_⟩♯ (sym (same z)) hz))
```

<!--en-->
**Lemma** (`step-table`{.Agda}) Conversely, if the set at position `v`{.Agda} realizes the class, then it satisfies `StepAt v b f`{.Agda}.
<!--zh-->
**引理** (`step-table`{.Agda}) 反过来，若位置 `v`{.Agda} 处的集合实现这个类，则它满足 `StepAt v b f`{.Agda}。
<!--ja-->
**補題** (`step-table`{.Agda}) 逆に、位置 `v`{.Agda} の集合がクラスを実現するなら、それは `StepAt v b f`{.Agda} を満たす。
<!--/-->

```agda
    step-table : IsRel ((lookup b γ) .fst) (lookup v γ) → ⟨ γ ⊨ StepAt v b f ⟩♯
```

<!--en-->
**Proof** The formula `StepAt v b f`{.Agda} consists of two implications, and `extAt-in-both`{.Agda} packages them. From membership to satisfaction we use the first component of the realization and the inverse of `same`{.Agda}. From satisfaction to membership we use `same`{.Agda} and then the second component.
<!--zh-->
**证明** 公式 `StepAt v b f`{.Agda} 由两个蕴涵组成，`extAt-in-both`{.Agda} 把它们打包。从成员关系到满足，用实现的第一个分量和 `same`{.Agda} 的逆；从满足到成员关系，用 `same`{.Agda}，再用第二个分量。
<!--ja-->
**証明** 論理式 `StepAt v b f`{.Agda} は二つの含意からなり、`extAt-in-both`{.Agda} がそれらをまとめる。所属から充足へは、実現の第一成分と `same`{.Agda} の逆を使う。充足から所属へは、`same`{.Agda} を使い、続いて第二成分を使う。
<!--/-->

```agda
    step-table sp = extAt-in-both v (Cond b f) γ
      (λ z hz → subst ⟨_⟩♯ (sym (same z)) (sp z .fst hz))
      (λ z h → sp z .snd (subst ⟨_⟩♯ (same z) h))
```

</div>
</details>

<!--en-->
## A container for the related pairs

Separation cuts a set out of a given set, so before the class can be realized we need one constructible set that contains every related pair. The members of a stage form a type that is too large for `smallDom`{.Agda}, which needs a small index type. The canonical presentation of the stage supplies one, so the container is obtained from the pairs of indices.

**Lemma** (`bound`{.Agda}) For every ordinal `α`{.Agda} there is a constructible set `D`{.Agda} that contains every `z`{.Agda} for which `Related α (z .fst)`{.Agda} holds.
<!--zh-->
## 相关的对的容器

分离是从一个给定的集合中截出集合，所以在实现这个类之前，需要一个包含每个相关的对的可构造集合。[层]{.term-ref #stage}的元素所成的类型对 `smallDom`{.Agda} 来说太大，而 `smallDom`{.Agda} 需要小的下标类型。该[层]{.term-ref #stage}的典范呈现提供了这样的类型，所以容器可由下标的对得到。

**引理** (`bound`{.Agda}) 对每个序数 `α`{.Agda}，都有一个可构造集合 `D`{.Agda}，它包含每个满足 `Related α (z .fst)`{.Agda} 的 `z`{.Agda}。
<!--ja-->
## 関係にある対の容器

分出は与えられた集合から集合を切り出すので、クラスを実現する前に、関係にあるすべての対を含む構成可能集合が一つ必要になる。段階の要素の型は、小さな添字型を要求する `smallDom`{.Agda} には大きすぎる。段階の標準的な提示がそのような型を与えるので、容器は添字の対から得られる。

**補題** (`bound`{.Agda}) 各順序数 `α`{.Agda} に対して、`Related α (z .fst)`{.Agda} が成り立つすべての `z`{.Agda} を含む構成可能集合 `D`{.Agda} が存在する。
<!--/-->

```agda
  bound : (α : V♯) (oα : IsOrd α)
        → Σ[ D ∶ S ] ((z : S) → ⟨ Related α (z .fst) ⟩♯ → z .fst ∈ᵗ D .fst)
```

<!--en-->
**Proof** The set is the first component of a pair `d`{.Agda}, constructed below. The second component `confine`{.Agda} shows that it contains the related sets.
<!--zh-->
**证明** 这个集合是下面构造的对 `d`{.Agda} 的第一个分量。第二个分量 `confine`{.Agda} 说明它包含相关的集合。
<!--ja-->
**証明** この集合は、以下で構成する対 `d`{.Agda} の第一成分である。第二成分 `confine`{.Agda} は、それが関係にある集合を含むことを示す。
<!--/-->

```agda
  bound α oα = d .fst , confine
    where
```

<!--en-->
For an index `m`{.Agda} of the presentation, `ixL m`{.Agda} is the member that it embeds, viewed as an element of `S`{.Agda}.
<!--zh-->
对呈现的下标 `m`{.Agda}，`ixL m`{.Agda} 是它所嵌入的元素，视作 `S`{.Agda} 的元素。
<!--ja-->
提示の添字 `m`{.Agda} に対して、`ixL m`{.Agda} はそれが埋め込む要素を `S`{.Agda} の要素と見なしたものである。
<!--/-->

```agda
    ixL : ⟪ Lset α ⟫ → S
    ixL m = ⟪ Lset α ⟫↪ m , Lset→isL α oα (⟪ Lset α ⟫↪ m) (member (Lset α) m)
```

<!--en-->
The principle `smallDom`{.Agda} applies to the small type of pairs of indices and to the family that sends a pair to the internal pair of the two embedded members. It returns a constructible set `d`{.Agda} that contains each of these internal pairs.
<!--zh-->
原理 `smallDom`{.Agda} 适用于下标的对所成的小类型，以及把一个下标对送到两个被嵌入元素的内部对的族。它返回一个可构造集合 `d`{.Agda}，包含这些内部对中的每一个。
<!--ja-->
原理 `smallDom`{.Agda} は、添字の対からなる小さな型と、添字の対を二つの埋め込まれた要素の内部の対へ送る族に適用される。これは、これらの内部の対をすべて含む構成可能集合 `d`{.Agda} を返す。
<!--/-->

```agda
    d : Σ[ D ∶ S ] ((p : ⟪ Lset α ⟫ × ⟪ Lset α ⟫)
                    → ⟨ prʟ (ixL (p .fst)) (ixL (p .snd)) ∈ˢ D ⟩♯)
    d = smallDom (⟪ Lset α ⟫ × ⟪ Lset α ⟫) (λ p → prʟ (ixL (p .fst)) (ixL (p .snd)))
```

<!--en-->
The set `d`{.Agda} also contains the plain pair of any two members of the stage. This is `onPair`{.Agda}.
<!--zh-->
集合 `d`{.Agda} 也包含该[层]{.term-ref #stage}任意两个元素的普通对。这就是 `onPair`{.Agda}。
<!--ja-->
集合 `d`{.Agda} は、段階の任意の二つの要素のふつうの対も含む。これが `onPair`{.Agda} である。
<!--/-->

```agda
    onPair : (a b : Mem (Lset α)) → pr (a .fst) (b .fst) ∈ᵗ (d .fst) .fst
```

<!--en-->
To prove it, present each member by an index, as the fibre statements `fa`{.Agda} and `fb`{.Agda} below do. Membership of the internal pair of the indexed members in `d`{.Agda} is given by `smallDom`{.Agda}, and transport along `prʟ-fst`{.Agda}, composed with the equations of the two fibres, turns the internal pair into the plain pair of `a`{.Agda} and `b`{.Agda}.
<!--zh-->
证明时，用下标呈现每个元素，下面的纤维陈述 `fa`{.Agda} 与 `fb`{.Agda} 就是这样做的。被索引元素的内部对属于 `d`{.Agda}，这由 `smallDom`{.Agda} 给出；沿 `prʟ-fst`{.Agda} 传输，再复合两个纤维的等式，就把内部对变成 `a`{.Agda} 与 `b`{.Agda} 的普通对。
<!--ja-->
証明では、以下のファイバーの主張 `fa`{.Agda} と `fb`{.Agda} が行うように、各要素を添字で提示する。添字づけられた要素の内部の対が `d`{.Agda} に属することは `smallDom`{.Agda} が与え、`prʟ-fst`{.Agda} に沿った輸送と二つのファイバーの等式の合成が、内部の対を `a`{.Agda} と `b`{.Agda} のふつうの対に変える。
<!--/-->

```agda
    onPair a b = subst (λ x → x ∈ᵗ (d .fst) .fst)
      (prʟ-fst (ixL (fa .fst)) (ixL (fb .fst))
        ∙ cong₂ pr (fa .snd) (fb .snd))
      (d .snd (fa .fst , fb .fst))
      where
```

<!--en-->
The fibre statements say that a member of the stage is the image of an index of the presentation: `∈-asFiber`{.Agda} gives an index `m`{.Agda} with `⟪ Lset α ⟫↪ m ≡ a .fst`{.Agda}, and likewise for `b`{.Agda}.
<!--zh-->
纤维陈述说，[层]{.term-ref #stage}的元素是呈现的某个下标的像：`∈-asFiber`{.Agda} 给出下标 `m`{.Agda}，使 `⟪ Lset α ⟫↪ m ≡ a .fst`{.Agda}，对 `b`{.Agda} 也一样。
<!--ja-->
ファイバーの主張は、段階の要素が提示の添字の像であることを述べる。`∈-asFiber`{.Agda} は `⟪ Lset α ⟫↪ m ≡ a .fst`{.Agda} となる添字 `m`{.Agda} を与え、`b`{.Agda} についても同様である。
<!--/-->

```agda
      fa : Σ[ m ∶ ⟪ Lset α ⟫ ] (⟪ Lset α ⟫↪ m ≡ a .fst)
      fa = ∈-asFiber {z = a .fst} {v = Lset α} (a .snd)
      fb : Σ[ m ∶ ⟪ Lset α ⟫ ] (⟪ Lset α ⟫↪ m ≡ b .fst)
      fb = ∈-asFiber {z = b .fst} {v = Lset α} (b .snd)
```

<!--en-->
It remains to show that `d`{.Agda} contains every related set. Membership in `d`{.Agda} is a null proposition, so `related-elim`{.Agda} lets us take a related `z`{.Agda} apart, and `at`{.Agda} treats the resulting case.
<!--zh-->
剩下要证明 `d`{.Agda} 包含每个相关的集合。属于 `d`{.Agda} 是零化命题，所以 `related-elim`{.Agda} 允许我们拆开相关的 `z`{.Agda}，而 `at`{.Agda} 处理所得到的情形。
<!--ja-->
残るのは、`d`{.Agda} が関係にあるすべての集合を含むことを示すことである。`d`{.Agda} への所属は零化命題なので、`related-elim`{.Agda} により関係にある `z`{.Agda} を分解でき、`at`{.Agda} が得られた場合を処理する。
<!--/-->

```agda
    confine : (z : S) → ⟨ Related α (z .fst) ⟩♯ → z .fst ∈ᵗ (d .fst) .fst
    confine z = related-elim α (z .fst) (z .fst ∈ (d .fst) .fst) at
      where
```

<!--en-->
In that case `q`{.Agda} identifies `z`{.Agda} with the pair of two members of the stage. Only this shape of `z`{.Agda} matters, since the container contains all pairs of members, so the comparison is ignored. Membership in `d`{.Agda} follows from `onPair`{.Agda} by rewriting along `q`{.Agda}.
<!--zh-->
在这种情形下，`q`{.Agda} 把 `z`{.Agda} 等同于该[层]{.term-ref #stage}两个元素的对。重要的只是 `z`{.Agda} 的这一形状，因为容器包含元素的所有对，所以比较被忽略。沿 `q`{.Agda} 改写，由 `onPair`{.Agda} 即得属于 `d`{.Agda}。
<!--ja-->
この場合、`q`{.Agda} は `z`{.Agda} を段階の二つの要素の対と同一視する。重要なのは `z`{.Agda} のこの形だけである。容器は要素のすべての対を含むので、比較は無視される。`q`{.Agda} に沿って書き換えれば、`onPair`{.Agda} から `d`{.Agda} への所属が従う。
<!--/-->

```agda
      at : (o : IsOrd α) (a b : Mem (Lset α))
         → z .fst ≡ pr (a .fst) (b .fst) → ⟨ Ordering α o a b ⟩♯
         → z .fst ∈ᵗ (d .fst) .fst
      at o a b q _ = subst (λ x → x ∈ᵗ (d .fst) .fst) (sym q) (onPair a b)
```

<!--en-->
## A realizing set by separation

At an ordinal `A`{.Agda} whose earlier table `H`{.Agda} is correct and complete, we can now produce a set that realizes the class. Cut the container of the previous section by the constant form `Cond₀ A H`{.Agda}. Separation in the constructible universe (`hasSeparationL`{.Agda}) gives, for every formula with one free variable, exactly one set whose members are the elements of the container that satisfy it.

**Lemma** (`relAt`{.Agda}) Let `A`{.Agda} be an ordinal and let `H`{.Agda} be a table that is correct and complete below `A`{.Agda}. Then some set realizes the class at `A`{.Agda}. This is the existence statement that the table construction asks for.
<!--zh-->
## 由分离得到的实现集合

在序数 `A`{.Agda} 处，若其更早的表 `H`{.Agda} 正确而完备，我们现在就能产生一个实现这个类的集合：用常元形式 `Cond₀ A H`{.Agda} 去截取上一节的容器。可构造宇宙中的分离 (`hasSeparationL`{.Agda}) 对每个带一个自由变元的公式，给出恰好一个集合，其元素是容器中满足该公式的元素。

**引理** (`relAt`{.Agda}) 设 `A`{.Agda} 是序数，`H`{.Agda} 是在 `A`{.Agda} 之下正确而完备的表。则某个集合在 `A`{.Agda} 处实现这个类。这正是表的构造所要求的存在性陈述。
<!--ja-->
## 分出による実現集合

順序数 `A`{.Agda} で、それ以前の表 `H`{.Agda} が正しく完備であるとき、クラスを実現する集合を作れる。前節の容器を、定数の形 `Cond₀ A H`{.Agda} で切り出せばよい。構成可能宇宙での分出 (`hasSeparationL`{.Agda}) は、自由変数を一つもつ各論理式に対し、容器の要素のうちそれを満たすものをちょうど要素とする集合を、ただ一つ与える。

**補題** (`relAt`{.Agda}) `A`{.Agda} を順序数とし、`H`{.Agda} を `A`{.Agda} の下で正しく完備な表とする。このとき、ある集合が `A`{.Agda} でクラスを実現する。これは表の構成が求める存在の主張である。
<!--/-->

```agda
  relAt : (A H : S) → IsOrd (A .fst) → Values H (A .fst) → Entries H (A .fst)
        → Σ[ r ∶ S ] IsRel (A .fst) r
```

<!--en-->
**Proof** The realizing set is the separated set, and `rspec`{.Agda} verifies the realization.
<!--zh-->
**证明** 实现集合就是分离出的集合，`rspec`{.Agda} 验证它的实现性。
<!--ja-->
**証明** 実現集合は分出された集合であり、`rspec`{.Agda} がその実現を検証する。
<!--/-->

```agda
  relAt A H oA vals ents = sep .fst .fst , rspec
    where
```

<!--en-->
The separation takes the container for `A`{.Agda} and the constant form `Cond₀ A H`{.Agda}. Its set has the members of the container that satisfy `Cond₀ A H`{.Agda}.
<!--zh-->
分离取 `A`{.Agda} 的容器和常元形式 `Cond₀ A H`{.Agda}。它的集合以容器中满足 `Cond₀ A H`{.Agda} 的元素为元素。
<!--ja-->
分出は `A`{.Agda} の容器と定数の形 `Cond₀ A H`{.Agda} をとる。その集合は、容器の要素のうち `Cond₀ A H`{.Agda} を満たすものを要素にもつ。
<!--/-->

```agda
    sep : isContr (SetOf (λ x → (x ∈ˢ bound (A .fst) oA .fst)
                              ∧̃ ((x ∷ []) ⊨ Cond₀ A H)))
    sep = hasSeparationL (bound (A .fst) oA .fst) (Cond₀ A H)
```

<!--en-->
To check the realization, fix an element `z`{.Agda}. We must show that membership implies relatedness and that relatedness implies membership.
<!--zh-->
为验证实现性，固定一个元素 `z`{.Agda}。要证明属于蕴涵相关，相关蕴涵属于。
<!--ja-->
実現を確かめるために、要素 `z`{.Agda} を固定する。所属が関係を含意し、関係が所属を含意することを示さなければならない。
<!--/-->

```agda
    rspec : IsRel (A .fst) (sep .fst .fst)
    rspec z =
```

<!--en-->
If `z`{.Agda} belongs to the separated set, the separation equation gives satisfaction of `Cond₀ A H`{.Agda}, and the second hypothesis turns it into relatedness.
<!--zh-->
若 `z`{.Agda} 属于分离出的集合，分离的等式给出 `Cond₀ A H`{.Agda} 的满足，第二条假设再把它变成相关性。
<!--ja-->
`z`{.Agda} が分出された集合に属するなら、分出の等式が `Cond₀ A H`{.Agda} の充足を与え、第二の仮定がそれを関係に変える。
<!--/-->

```agda
        (λ hz → subst ⟨_⟩♯ (cond₀-spec A H oA vals ents z)
                  (subst ⟨_⟩♯ (sep .fst .snd z) hz .snd))
```

<!--en-->
If `z`{.Agda} is related, then `bound`{.Agda} places it in the container, and the second hypothesis, read in the other direction, gives satisfaction of `Cond₀ A H`{.Agda}. The separation equation then yields membership in the separated set.
<!--zh-->
若 `z`{.Agda} 相关，则 `bound`{.Agda} 把它放进容器，第二条假设反方向读取，给出 `Cond₀ A H`{.Agda} 的满足。分离的等式于是给出属于分离出的集合。
<!--ja-->
`z`{.Agda} が関係にあるなら、`bound`{.Agda} がそれを容器に入れ、第二の仮定を逆向きに読むと `Cond₀ A H`{.Agda} の充足が得られる。分出の等式から、分出された集合への所属が従う。
<!--/-->

```agda
      , (λ hz → subst ⟨_⟩♯ (sym (sep .fst .snd z))
                  ( bound (A .fst) oA .snd z hz
                  , subst ⟨_⟩♯ (sym (cond₀-spec A H oA vals ents z)) hz ))
```

<!--en-->
## The relation at each ordinal

The table construction asks for a step formula, its two readings, uniqueness of the recorded set, and its existence below a good table. We have all of them: `StepAt`{.Agda} with `step-rel`{.Agda} and `step-table`{.Agda}, uniqueness by `rel-unique`{.Agda}, and existence by `relAt`{.Agda}. The module `Table.Build`{.Agda} of the table construction, applied to them, builds by recursion along the ordinals a table at every constructible ordinal.
<!--zh-->
## 每个序数处的关系

表的构造要求一条步进公式、它的两种读法、被记录集合的唯一性，以及在好的表之下的存在性。这些我们都有：`StepAt`{.Agda} 及其读法 `step-rel`{.Agda} 与 `step-table`{.Agda}，唯一性由 `rel-unique`{.Agda} 给出，存在性由 `relAt`{.Agda} 给出。表的构造的模块 `Table.Build`{.Agda} 应用于它们，便沿序数递归地在每个可构造序数处建出一张表。
<!--ja-->
## 各順序数での関係

表の構成が求めるのは、ステップの論理式、その二つの読み、記録される集合の一意性、そして良い表の下での存在である。これらはすべて揃っている。`StepAt`{.Agda} とその読み `step-rel`{.Agda}、`step-table`{.Agda}、一意性は `rel-unique`{.Agda}、存在は `relAt`{.Agda} である。表の構成のモジュール `Table.Build`{.Agda} をこれらに適用すると、順序数に沿った再帰によって、各構成可能順序数での表が作られる。
<!--/-->

```agda
  private module RB = RT.Build StepAt step-rel step-table rel-unique relAt
```

<!--en-->
**Definition** (`relL`{.Agda}) At a constructible ordinal `α`{.Agda}, the construction yields a table below `α`{.Agda} together with the set recorded at `α`{.Agda}. The set `relL α hα oα`{.Agda} is that recorded set.
<!--zh-->
**定义** (`relL`{.Agda}) 在可构造序数 `α`{.Agda} 处，这个构造产生 `α`{.Agda} 之下的一张表，以及在 `α`{.Agda} 处被记录的集合。集合 `relL α hα oα`{.Agda} 就是这个被记录的集合。
<!--ja-->
**定義** (`relL`{.Agda}) 構成可能順序数 `α`{.Agda} で、この構成は `α`{.Agda} の下の表と、`α`{.Agda} で記録される集合を与える。集合 `relL α hα oα`{.Agda} は、この記録される集合である。
<!--/-->

```agda
  relL : (α : V♯) → ⟨ isL α ⟩ → IsOrd α → S
  relL α hα oα = RB.tableAt α hα oα .snd .fst
```

<!--en-->
**Lemma** (`relL-spec`{.Agda}) The set `relL α hα oα`{.Agda} realizes the class at `α`{.Agda}. The proof is the last component of the data that the construction produced.
<!--zh-->
**引理** (`relL-spec`{.Agda}) 集合 `relL α hα oα`{.Agda} 在 `α`{.Agda} 处实现这个类。证明是构造所产生的数据的最后一个分量。
<!--ja-->
**補題** (`relL-spec`{.Agda}) 集合 `relL α hα oα`{.Agda} は `α`{.Agda} でクラスを実現する。証明は、構成が作ったデータの最後の成分である。
<!--/-->

```agda
  relL-spec : (α : V♯) (hα : ⟨ isL α ⟩) (oα : IsOrd α) → IsRel α (relL α hα oα)
  relL-spec α hα oα = RB.tableAt α hα oα .snd .snd .snd
```

<!--en-->
With the ordinal `α`{.Agda}, its constructibility `hα`{.Agda} and its certificate `oα`{.Agda} fixed, the two readings of a realizing set apply to `relL α hα oα`{.Agda} through `relL-spec`{.Agda}.
<!--zh-->
固定序数 `α`{.Agda}、它的可构造性 `hα`{.Agda} 与它的证书 `oα`{.Agda} 后，实现集合的两种读法经由 `relL-spec`{.Agda} 适用于 `relL α hα oα`{.Agda}。
<!--ja-->
順序数 `α`{.Agda}、その構成可能性 `hα`{.Agda}、その証明書 `oα`{.Agda} を固定すると、実現集合の二つの読みが、`relL-spec`{.Agda} を通して `relL α hα oα`{.Agda} に適用できる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (α : V♯) (hα : ⟨ isL α ⟩) (oα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`relL-fill`{.Agda}) The set `relL α hα oα`{.Agda} contains the pair of any two members that the order of the stage compares. This is `rel-fill`{.Agda} for this realizing set.
<!--zh-->
**引理** (`relL-fill`{.Agda}) 集合 `relL α hα oα`{.Agda} 包含该[层]{.term-ref #stage}的序所比较的任意两个元素的对。这就是 `rel-fill`{.Agda} 对这个实现集合的情形。
<!--ja-->
**補題** (`relL-fill`{.Agda}) 集合 `relL α hα oα`{.Agda} は、段階の順序が比較する任意の二つの要素の対を含む。これはこの実現集合についての `rel-fill`{.Agda} である。
<!--/-->

```agda
    relL-fill : (a b : Mem (Lset α)) → relOf (orderAt α oα) a b
              → pr (a .fst) (b .fst) ∈ᵗ (relL α hα oα) .fst
    relL-fill = rel-fill α oα (relL α hα oα) (relL-spec α hα oα)
```

<!--en-->
**Lemma** (`relL-rep`{.Agda}) Conversely, if the pair of two members belongs to `relL α hα oα`{.Agda}, then the order of the stage compares them. This is `rel-rep`{.Agda}.
<!--zh-->
**引理** (`relL-rep`{.Agda}) 反过来，若两个元素的对属于 `relL α hα oα`{.Agda}，则该[层]{.term-ref #stage}的序比较这两个元素。这就是 `rel-rep`{.Agda}。
<!--ja-->
**補題** (`relL-rep`{.Agda}) 逆に、二つの要素の対が `relL α hα oα`{.Agda} に属するなら、段階の順序はそれらを比較する。これは `rel-rep`{.Agda} である。
<!--/-->

```agda
    relL-rep : (a b : Mem (Lset α))
             → pr (a .fst) (b .fst) ∈ᵗ (relL α hα oα) .fst
             → relOf (orderAt α oα) a b
    relL-rep = rel-rep α oα (relL α hα oα) (relL-spec α hα oα)
```

</div>
</details>

</div>
</details>

<!--en-->
## Recap

A constructible set realizes the order of the stage `Lset α`{.Agda} when its members are exactly the Kuratowski pairs of related members (`Realizes`{.Agda}, `IsRel`{.Agda}). Such a set is unique (`rel-unique`{.Agda}), and membership in it is read in both directions, for members (`rel-fill`{.Agda}, `rel-rep`{.Agda}) and for indices of the small presentation (`ixRel-fill`{.Agda}, `ixRel-rep`{.Agda}). Tables of such sets are governed by correctness and completeness (`Values`{.Agda}, `Entries`{.Agda}). Given formulas `Cond`{.Agda} and `Cond₀`{.Agda} that describe one step, the step formula `StepAt`{.Agda} is adequate for the class (`step-rel`{.Agda}, `step-table`{.Agda}). A container for the related pairs (`bound`{.Agda}) and separation by `Cond₀`{.Agda} realize the class at any ordinal that has a good table below it (`relAt`{.Agda}). The table construction then yields the set `relL`{.Agda} at every constructible ordinal, with its specification (`relL-spec`{.Agda}) and the two readings (`relL-fill`{.Agda}, `relL-rep`{.Agda}). The next chapter writes such formulas and proves them adequate, leaving only the comparison inside a single birth stage as a parameter.
<!--zh-->
## 小结

可构造集合实现[层]{.term-ref #stage} `Lset α`{.Agda} 上的序，是指它的元素恰是相关元素的 Kuratowski 有序对 (`Realizes`{.Agda}、`IsRel`{.Agda})。这样的集合是唯一的 (`rel-unique`{.Agda})，对它的成员关系可以在两个方向上读取，既针对元素 (`rel-fill`{.Agda}、`rel-rep`{.Agda})，也针对小呈现的下标 (`ixRel-fill`{.Agda}、`ixRel-rep`{.Agda})。这类集合的表由正确性与完备性 (`Values`{.Agda}、`Entries`{.Agda}) 控制。给定描述一步的公式 `Cond`{.Agda} 与 `Cond₀`{.Agda}，步进公式 `StepAt`{.Agda} 对这个类是充分的 (`step-rel`{.Agda}、`step-table`{.Agda})。相关的对的容器 (`bound`{.Agda}) 与按 `Cond₀`{.Agda} 的分离，在任何其下有好表的序数处实现这个类 (`relAt`{.Agda})。表的构造于是在每个可构造序数处给出集合 `relL`{.Agda}，连同它的规格 (`relL-spec`{.Agda}) 与两种读法 (`relL-fill`{.Agda}、`relL-rep`{.Agda})。下一章写出这样的公式并证明它们充分，只把固定诞生层内部的比较留作参数。
<!--ja-->
## まとめ

構成可能集合が段階 `Lset α`{.Agda} の順序を実現するとは、その要素がちょうど関係にある要素の Kuratowski 順序対であることをいう (`Realizes`{.Agda}、`IsRel`{.Agda})。そのような集合は一意であり (`rel-unique`{.Agda})、それへの所属は両方向に読める。要素について (`rel-fill`{.Agda}、`rel-rep`{.Agda})、また小さな提示の添字について (`ixRel-fill`{.Agda}、`ixRel-rep`{.Agda}) である。そのような集合の表は、正しさと完備さ (`Values`{.Agda}、`Entries`{.Agda}) で制御される。一ステップを記述する論理式 `Cond`{.Agda} と `Cond₀`{.Agda} が与えられれば、ステップの論理式 `StepAt`{.Agda} はクラスに対して妥当である (`step-rel`{.Agda}、`step-table`{.Agda})。関係にある対の容器 (`bound`{.Agda}) と `Cond₀`{.Agda} による分出は、その下に良い表がある任意の順序数でクラスを実現する (`relAt`{.Agda})。表の構成は、各構成可能順序数で集合 `relL`{.Agda} を、その仕様 (`relL-spec`{.Agda}) と二つの読み (`relL-fill`{.Agda}、`relL-rep`{.Agda}) とともに与える。次の章はそのような論理式を書き下してその妥当性を証明し、固定された誕生段階の内部での比較だけを引数として残す。
<!--/-->
