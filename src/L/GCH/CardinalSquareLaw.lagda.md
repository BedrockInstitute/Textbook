```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The square law for infinite L-cardinals
<!--zh-->
# L 中无穷基数的平方律
<!--ja-->
# L の無限基数における平方律
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter proves the square law for the infinite cardinals of the constructible universe: the set of ordered pairs of elements of an infinite cardinal injects into the cardinal by an internal coded injection (`square-law-L`{.Agda}). The proof orders the pairs by the Gödel order, collapses it to its order type and compares that order type with the cardinal, by induction on the cardinal. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章证明可构造宇宙中无穷基数的平方律：一个无穷基数的元素的有序对所成之集，经内部编码单射注入该基数自身 (`square-law-L`{.Agda})。证明按 Gödel 序排列这些有序对，把这条序塌缩到序型，再对基数作归纳，将序型与该基数比较。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、構成可能宇宙の無限基数に対する平方律を証明する。無限基数の要素の順序対からなる集合は、内部の符号化された単射によってその基数自身へ注入される (`square-law-L`{.Agda})。証明では、順序対を Gödel 順序で並べ、その順序を順序型へ崩壊させ、基数に関する帰納法によって順序型とその基数を比較する。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.GCH.CardinalSquareLaw {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null×; Ω♯⁺; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; squash♯; rec♯; map♯; module Connectives
        ; absurd♯; extract )
open import Base.InternalClassical using ( byCasesˢ )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; ¬̇_; ∃̇_ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; trunc; 𝒮̃ᵥ; foundationV; ∈-irrefl; nullPath; ∈-small )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj; extract⟪⟫ )
open import V.Constructions {ℓ} Ω♯r
  using ( ∅; ∅-empty; ω; sucV; ∈sucV→; ∈sucV-inl; self∈sucV )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj )
open import L.Choice.FirstIntersectionStage {ℓ} Ω♯r using ( ord-suc-inj )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; mem-ord; suc-ord; ω-ord; #∈ω )
open import V.Ordinal.Linear {ℓ} Ω♯r using ( ord-tri )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; isL; isL-trans; isSheafL; nullPathL; L≡; _⊨̃_ )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( ordL )
import L.Ordinal.SquareLaw {ℓ} Ω♯r as SQ
open import L.WellOrder.Base {ℓ} using ( lt; eq; gt ) renaming ( Tri to TriW )
open import L.Axioms.Basic {ℓ} Ω♯r using ( ∅ʟ )
open import L.Axioms.Infinity {ℓ} Ω♯r using ( ωʟ )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( sucʟ; sucʟ-fst )
open import L.Coding.Model {ℓ} Ω♯r
  using ( prAtL; prAtL-adequate; prʟ; prʟ-fst; svAt; svAt-out; domAt; appC; appC-adequate; Holds )
open import L.Coding.Expressions {ℓ} Ω♯r using ( sucAtL; sucAtL-adequate; i0; i1; i2; i3; i4; i5; sh6 )
open import L.Coding.Injection {ℓ} Ω♯r using ( injAt; module Extract; module Small )
open import L.Cardinal {ℓ} Ω♯r using ( InjCode; InjL; IsCardinalL; _↪_ )
open import L.InjectionComposition {ℓ} ds Ω♯r
  using ( inclusion-coded; injl-trans; ω-limit; finite-excl-ω )
open import L.GCH.CardinalRepresentative {ℓ} ds Ω♯r using ( cardOf )
open import L.DefinableInjection {ℓ} ds Ω♯r using ( DefinableMap; module Inj )
open import L.GCH.OrderType {ℓ} ds Ω♯r using ( module Code )
open import L.InjectionComposition {ℓ} ds Ω♯r public using ( module Relation )
```

<!--en-->
## The strategy

Let `κ`{.Agda} be an infinite cardinal of `L`. We want a coded injection of the set of ordered pairs of members of `κ`{.Agda} into `κ`{.Agda} itself. The classical argument orders the pairs by the Gödel order, which compares the larger coordinate first and then compares lexicographically, and shows that every proper initial segment of this well-order is smaller than `κ`{.Agda}. The order type of the pairs is then at most `κ`{.Agda}, and the collapse injects the pairs into it. Here the argument runs inside `L`, in five steps.

1. The set of pairs and the Gödel order are written as sets of `L`, by formulas of the object language.
2. The internal order is compared with the external Gödel order on the indices of `κ`{.Agda}, which is already known to be well-founded, transitive and trichotomous. The Mostowski collapse then injects the pairs into their order type.
3. Two counting tools are proved: a coded injection reads as an injection of presentations, and an infinite ordinal does not inject into a finite one. A coded injection of sets induces one of their products, and an infinite ordinal receives an injection from its successor.
4. Induction along membership on the cardinal shows that every collapse value lies below `κ`{.Agda}. If the largest coordinate of a pair is finite, the collapse value is finite. Otherwise it injects into the square of a smaller infinite ordinal, which the induction hypothesis reduces to the ordinal itself, and `κ`{.Agda} cannot inject into one of its own members.
5. The order type is thus contained in `κ`{.Agda}, and composing the inclusion with the collapse gives the square law.
<!--zh-->
## 证明策略

设 `κ`{.Agda} 是 `L` 的一个无穷基数。我们要把 `κ`{.Agda} 的元素的有序对所成之集，经编码单射注入 `κ`{.Agda} 自身。经典论证按 Gödel 序排列这些有序对：这条序先比较较大的坐标，再按字典序比较，并且证明这条良序的每个真初始段都小于 `κ`{.Agda}。于是这些有序对的序型至多是 `κ`{.Agda}，塌缩把有序对注入这个序型。这里论证在 `L` 内部进行，分五步。

1. 有序对之集与 Gödel 序借助对象语言的公式，写成 `L` 的集合。
2. 把内部的序与 `κ`{.Agda} 的指标上的外部 Gödel 序比较；后者已知是良基、传递且满足三分律的。Mostowski 塌缩随后把有序对注入它们的序型。
3. 证明两个计数工具：编码单射可读作呈现之间的单射，无穷序数不能注入有限序数。集合之间的编码单射诱导它们的乘积之间的编码单射，而无穷序数的后继可以注入该序数自身。
4. 对基数沿成员关系归纳，证明每个塌缩值都属于 `κ`{.Agda}。若一个有序对的最大坐标是有限的，塌缩值就是有限的；否则它注入某个更小的无穷序数的平方，归纳假设把这个平方化归为该序数本身，而 `κ`{.Agda} 不能注入自己的成员。
5. 于是序型包含在 `κ`{.Agda} 中，把这个包含与塌缩复合，就得到平方律。
<!--ja-->
## 証明の方針

`κ`{.Agda} を `L` の無限基数とする。`κ`{.Agda} の要素の順序対からなる集合を、符号化された単射で `κ`{.Agda} 自身へ注入したい。古典的な議論は、順序対を Gödel 順序で並べる。この順序はまず大きい方の座標を比べ、次に辞書式に比べる。そして、この整列順序のどの真の始切片も `κ`{.Agda} より小さいことを示す。すると順序対の順序型はせいぜい `κ`{.Agda} であり、崩壊が順序対をその順序型へ注入する。ここでは議論を `L` の内部で、五つの段階に分けて行う。

1. 順序対の集合と Gödel 順序を、対象言語の論理式によって `L` の集合として書く。
2. 内部の順序を `κ`{.Agda} の添字の上の外部の Gödel 順序と比べる。この外部の順序は、すでに整礎、推移的で三分律をみたすことがわかっている。Mostowski 崩壊は順序対をその順序型へ注入する。
3. 二つの数え上げの道具を示す。符号化された単射は提示の間の単射として読める。無限順序数は有限順序数へ注入されない。集合の間の符号化された単射はその積の間の符号化された単射を導き、無限順序数の後者はその順序数自身へ注入される。
4. 基数に関する帰属に沿った帰納法で、崩壊値がすべて `κ`{.Agda} に属することを示す。順序対の最大の座標が有限なら崩壊値は有限である。そうでなければ、崩壊値はより小さい無限順序数の平方へ注入され、帰納法の仮定がその平方をその順序数自身へ帰着させる。`κ`{.Agda} は自分自身の要素へ注入されない。
5. こうして順序型は `κ`{.Agda} に含まれ、この包含を崩壊と合成すれば平方律が得られる。
<!--/-->

<!--en-->
The carrier `S`{.Agda} of the constructible structure consists of the sets of the hierarchy `V♯`{.Agda} together with a proof of constructibility, and it is an h-set (`isSetS`{.Agda}). Membership of the hierarchy is a null proposition, and `x ∈ᵗ y`{.Agda} is its underlying type. We apply it to the underlying sets `x .fst`{.Agda} and `y .fst`{.Agda} of elements of `S`{.Agda}. Conjunction of null propositions is `_∧_`{.Agda}.
<!--zh-->
可构造结构的载体 `S`{.Agda} 由层级 `V♯`{.Agda} 的集合连同可构造性的证明组成，它是 h-集合 (`isSetS`{.Agda})。层级的成员关系是零化命题，`x ∈ᵗ y`{.Agda} 是它的底层类型。我们把它用于 `S`{.Agda} 的元素的底层集合 `x .fst`{.Agda} 与 `y .fst`{.Agda}。零化命题的合取是 `_∧_`{.Agda}。
<!--ja-->
構成可能構造の台 `S`{.Agda} は、階層 `V♯`{.Agda} の集合に構成可能性の証明を添えたものからなり、h-集合である (`isSetS`{.Agda})。階層の帰属関係は零化命題であり、`x ∈ᵗ y`{.Agda} はその基礎型である。これを `S`{.Agda} の要素の基礎となる集合 `x .fst`{.Agda} と `y .fst`{.Agda} に適用する。零化命題の連言は `_∧_`{.Agda} である。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S; isSetS )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ} using ( _∧_ )
```

<!--en-->
Satisfaction `γ ⊨̃ φ`{.Agda} is satisfaction in the constructible structure: the environment `γ`{.Agda} lists elements of `S`{.Agda}, so the unbounded quantifiers of `φ`{.Agda} range over constructible sets. Every order and every graph below is described by a formula read in this way. It is the shared relation of the constructible universe, imported from `L.Constructible`{.Agda}.
<!--zh-->
满足关系 `γ ⊨̃ φ`{.Agda} 是可构造结构中的满足关系：环境 `γ`{.Agda} 列出 `S`{.Agda} 的元素，所以 `φ`{.Agda} 的无界量词取遍可构造集合。下面的每条序和每张图，都由以这种方式解读的公式描述。它是各章共用的可构造宇宙的满足关系，从 `L.Constructible`{.Agda} 导入。
<!--ja-->
充足 `γ ⊨̃ φ`{.Agda} は構成可能構造での充足である。環境 `γ`{.Agda} が `S`{.Agda} の要素を並べるので、`φ`{.Agda} の非有界の量化子は構成可能集合を走る。以下のすべての順序とグラフは、このように読まれる論理式によって記述される。これは各章が共有する構成可能宇宙の充足関係であり、`L.Constructible`{.Agda} から取り込む。
<!--/-->

<!--en-->
**Lemma** (`isPropInjL`{.Agda}) Being injected is a proposition: `InjL x y`{.Agda} is a sheaf existential, and `∥ Σ[ F ∶ S ] InjCode F x y ∥♯ₚ[ ℓ ]`{.Agda} packages it together with the proof that it is a proposition. The induction at the end of the chapter needs it, because the statement proved for each cardinal must be a proposition.
<!--zh-->
**引理** (`isPropInjL`{.Agda}) 能被注入是一个命题：`InjL x y`{.Agda} 是层化存在量化，而 `∥ Σ[ F ∶ S ] InjCode F x y ∥♯ₚ[ ℓ ]`{.Agda} 把它与它是命题的证明打包在一起。本章末尾的归纳需要这一点，因为对每个基数所证明的陈述必须是命题。
<!--ja-->
**補題** (`isPropInjL`{.Agda}) 注入されることは命題である。`InjL x y`{.Agda} は層化存在量化であり、`∥ Σ[ F ∶ S ] InjCode F x y ∥♯ₚ[ ℓ ]`{.Agda} は、それが命題であることの証明とともにそれをまとめる。章末の帰納法はこれを必要とする。基数ごとに証明する主張は命題でなければならないからである。
<!--/-->

```agda
isPropInjL : (x y : S) → isProp (InjL x y)
isPropInjL x y = ∥ Σ[ F ∶ S ] InjCode F x y ∥♯ₚ[ ℓ ] .snd
```

<!--en-->
## The set of pairs

The square law concerns the set of ordered pairs of members of `κ`{.Agda}. This section builds that set in `L` and proves the two facts about it that every later step uses. The coded pair of two members of `κ`{.Agda} belongs to it, and every member of it is such a pair. The second fact is delicate: separation only says that some pair exists in the sense of a sheaf existential, and we show that the coordinates can nevertheless be named by actual indices of the presentation of `κ`{.Agda}.
<!--zh-->
## 有序对之集

平方律讨论的是 `κ`{.Agda} 的元素的有序对所成之集。本节在 `L` 中构造这个集合，并证明后面每一步都要用到的两个事实：`κ`{.Agda} 的两个元素的编码有序对属于它，而它的每个元素都是这样的有序对。第二个事实比较微妙：分离只在层化存在量化的意义下说存在某个有序对，而我们要证明，坐标仍然可以由 `κ`{.Agda} 的呈现的实际指标指出。
<!--ja-->
## 順序対の集合

平方律が扱うのは、`κ`{.Agda} の要素の順序対からなる集合である。本節ではこの集合を `L` の中に構成し、以後のすべての段階が使う二つの事実を示す。`κ`{.Agda} の二つの要素の符号化された順序対はこの集合に属し、この集合のどの要素もそのような順序対である。第二の事実は微妙な点を含む。分出は層化存在量化の意味である順序対が存在することしか述べないが、それでも座標は `κ`{.Agda} の提示の実際の添字で指せることを示す。
<!--/-->

<!--en-->
**Lemma** (`pair≡`{.Agda}) A path in a product is a pair of paths: from `a ≡ a'`{.Agda} and `b ≡ b'`{.Agda} we obtain `(a , b) ≡ (a' , b')`{.Agda}, pointwise in the interval variable. The lemma is `opaque`{.Agda}, because later proofs use it only as an equation between pairs.
<!--zh-->
**引理** (`pair≡`{.Agda}) 乘积中的路径是路径的序对：由 `a ≡ a'`{.Agda} 与 `b ≡ b'`{.Agda} 得到 `(a , b) ≡ (a' , b')`{.Agda}，对区间变量逐点给出。该引理声明为 `opaque`{.Agda}，因为之后的证明只把它用作有序对之间的等式。
<!--ja-->
**補題** (`pair≡`{.Agda}) 積の中のパスはパスの対である。`a ≡ a'`{.Agda} と `b ≡ b'`{.Agda} から `(a , b) ≡ (a' , b')`{.Agda} が、区間変数について各点ごとに得られる。この補題は `opaque`{.Agda} と宣言される。以後の証明は、これを対の間の等式としてだけ使うからである。
<!--/-->

```agda
opaque
  pair≡ : {A : Type ℓ} {B : Type ℓ} {a a' : A} {b b' : B}
        → a ≡ a' → b ≡ b' → (a , b) ≡ (a' , b')
  pair≡ e1 e2 = λ i → e1 i , e2 i
```

<!--en-->
**Construction** (`Product`{.Agda}) The module `Relation`{.Agda} of the chapter on composing coded injections carves a relation out of a bound by separation: it collects the coded pairs of `x`{.Agda} and `y`{.Agda} for which a given formula holds. Separation for a formula of arbitrary complexity is available in `L` by the description principle, which this chapter receives as `ds`{.Agda}. For the product, both factors are the same set `K`{.Agda}, the formula says that `x`{.Agda} and `y`{.Agda} belong to `K`{.Agda}, and the predicate is the conjunction of the two memberships. The formula and the predicate agree by the identity in both directions. We call the resulting module `Product`{.Agda}.
<!--zh-->
**构造** (`Product`{.Agda}) 关于编码单射复合的那一章中的模块 `Relation`{.Agda} 通过分离从一个界中雕出关系：它收集使给定公式成立的 `x`{.Agda} 与 `y`{.Agda} 的编码有序对。`L` 中对任意复杂度的公式都有分离，这依赖描述原理，本章以 `ds`{.Agda} 接收它。对于乘积，两个因子是同一个集合 `K`{.Agda}，公式说 `x`{.Agda} 与 `y`{.Agda} 属于 `K`{.Agda}，谓词是这两个成员关系的合取。公式与谓词在两个方向上都由恒等映射对应。我们把得到的模块称为 `Product`{.Agda}。
<!--ja-->
**構成** (`Product`{.Agda}) 符号化された単射の合成を扱った章のモジュール `Relation`{.Agda} は、分出によって上界から関係を切り出す。与えられた論理式が成り立つ `x`{.Agda} と `y`{.Agda} の符号化された順序対を集める。任意の複雑さの論理式に対する分出は `L` では記述原理により使え、本章はそれを `ds`{.Agda} として受け取る。積では二つの因子は同じ集合 `K`{.Agda} であり、論理式は `x`{.Agda} と `y`{.Agda} が `K`{.Agda} に属することを述べ、述語はこの二つの帰属の連言である。論理式と述語は、両方向とも恒等写像で対応する。得られるモジュールを `Product`{.Agda} と呼ぶ。
<!--/-->

```agda
private module Product (K : S) = Relation K K
          ((var (suc zero) ∈̇ con K) ∧̇ (var zero ∈̇ con K))
          (λ x y → (x .fst ∈ K .fst) ∧ (y .fst ∈ K .fst))
          (λ x y e h → h) (λ x y e h → h)
```

<!--en-->
**Construction** (`prodL`{.Agda}) The relation of the module `Product`{.Agda} is the set of the coded pairs of two members of `K`{.Agda}. We call it `prodL K`{.Agda}; it is the set whose injection into `K`{.Agda} the chapter constructs.
<!--zh-->
**构造** (`prodL`{.Agda}) 模块 `Product`{.Agda} 的关系，是 `K`{.Agda} 的两个元素的编码有序对所成之集。我们称它为 `prodL K`{.Agda}；本章要构造的就是它到 `K`{.Agda} 的单射。
<!--ja-->
**構成** (`prodL`{.Agda}) モジュール `Product`{.Agda} の関係は、`K`{.Agda} の二つの要素の符号化された順序対からなる集合である。これを `prodL K`{.Agda} と呼ぶ。本章が `K`{.Agda} への単射を構成する対象はこの集合である。
<!--/-->

```agda
prodL : S → S
prodL = Product.rel
```

<!--en-->
**Definition** (`InProd`{.Agda}) The statement that `e`{.Agda} is the coded pair of two members of `K`{.Agda}, in the form separation delivers it: some `a`{.Agda} and `b`{.Agda} in `S`{.Agda} belong to `K`{.Agda}, and `e`{.Agda} equals their coded pair, all under a sheaf existential. The type gives no access to `a`{.Agda} and `b`{.Agda}; they are only asserted to exist.
<!--zh-->
**定义** (`InProd`{.Agda}) 这是「`e`{.Agda} 是 `K`{.Agda} 的两个元素的编码有序对」这一陈述，取分离所给出的形式：`S`{.Agda} 中有某两个属于 `K`{.Agda} 的 `a`{.Agda} 与 `b`{.Agda}，且 `e`{.Agda} 等于它们的编码有序对，整体处于层化存在量化之下。这个类型不提供对 `a`{.Agda} 与 `b`{.Agda} 的访问，只断言它们存在。
<!--ja-->
**定義** (`InProd`{.Agda}) これは「`e`{.Agda} は `K`{.Agda} の二つの要素の符号化された順序対である」という主張を、分出が与える形で述べたものである。`S`{.Agda} のある `a`{.Agda} と `b`{.Agda} が `K`{.Agda} に属し、`e`{.Agda} がそれらの符号化された順序対に等しい。全体が層化存在量化の下にある。この型は `a`{.Agda} と `b`{.Agda} へのアクセスを与えず、それらが存在すると主張するだけである。
<!--/-->

```agda
InProd : S → V♯ → Type (ℓ-suc ℓ)
InProd K e = ∥ Σ[ a ∶ S ] Σ[ b ∶ S ]
               ((a .fst ∈ᵗ K .fst) × (b .fst ∈ᵗ K .fst)
                × (e ≡ pr (a .fst) (b .fst))) ∥♯[ ℓ ]
```

<!--en-->
**Lemma** (`prodL-in`{.Agda}) The coded pair of two members of `K`{.Agda} belongs to the product. This is the introduction rule of the relation `Product`{.Agda}, applied to the two memberships.
<!--zh-->
**引理** (`prodL-in`{.Agda}) `K`{.Agda} 的两个元素的编码有序对属于乘积。这就是关系 `Product`{.Agda} 的引入规则，作用于这两个成员关系。
<!--ja-->
**補題** (`prodL-in`{.Agda}) `K`{.Agda} の二つの要素の符号化された順序対は積に属する。これは関係 `Product`{.Agda} の導入則を二つの帰属に適用したものである。
<!--/-->

```agda
prodL-in : (K a b : S) → a .fst ∈ᵗ K .fst → b .fst ∈ᵗ K .fst
         → pr (a .fst) (b .fst) ∈ᵗ (prodL K) .fst
prodL-in K a b ma mb = Product.into K a b ma mb (ma , mb)
```

<!--en-->
**Lemma** (`prodL-out`{.Agda}) Conversely, a member of the product satisfies `InProd`{.Agda}. The elimination rule of `Product`{.Agda} lists the components in the order of the predicate, and `map♯`{.Agda} reorders them under the sheaf existential.
<!--zh-->
**引理** (`prodL-out`{.Agda}) 反过来，乘积的元素满足 `InProd`{.Agda}。`Product`{.Agda} 的消去规则按谓词的次序列出各分量，`map♯`{.Agda} 在层化存在量化之下重排它们。
<!--ja-->
**補題** (`prodL-out`{.Agda}) 逆に、積の要素は `InProd`{.Agda} を満たす。`Product`{.Agda} の除去則は成分を述語の順序に並べ、`map♯`{.Agda} が層化存在量化の下でそれらを並べ替える。
<!--/-->

```agda
prodL-out : (K e : S) → e .fst ∈ᵗ (prodL K) .fst → InProd K (e .fst)
prodL-out K e h = map♯ (λ { (a , b , q , ma , mb) → a , b , ma , mb , q }) (Product.out K e h)
```

<!--en-->
A sheaf existential does not give a witness in general, but these witnesses are unique and `S`{.Agda} is a sheaf (`isSheafL`{.Agda}). The coding of pairs is injective (`pr-inj`{.Agda}), so the first coordinate is determined by `e`{.Agda}, and once it is fixed the second is too. Hence `extract`{.Agda}, applied twice, turns the sheaf existential into actual coordinates. The result is used whenever a later step needs the coordinates of a member of a product, so it is sealed.
<!--zh-->
一般而言，层化存在量化并不给出见证，但这里的见证是唯一的，而且 `S`{.Agda} 是[层]{.term-ref #sheaf} (`isSheafL`{.Agda})。有序对的编码是单射 (`pr-inj`{.Agda})，所以第一个坐标由 `e`{.Agda} 决定，第一个坐标确定之后第二个也随之确定。因此两次使用 `extract`{.Agda}，就能把层化存在量化变成实际的坐标。后面每当需要乘积的元素的坐标时都要用到这个结果，所以把它封装起来。
<!--ja-->
層化存在量化は一般には証人を与えない。しかしここでの証人は一意であり、`S`{.Agda} は[層]{.term-ref #sheaf}である (`isSheafL`{.Agda})。順序対の符号化は単射なので (`pr-inj`{.Agda})、第一座標は `e`{.Agda} で決まり、それを固定すれば第二座標も決まる。したがって `extract`{.Agda} を二度適用すれば、層化存在量化から実際の座標が得られる。以後、積の要素の座標が必要になるたびにこの結果を使うので、結果を封じる。
<!--/-->

<!--en-->
`-- perf:` `decomp`{.Agda} and `prodL-fst`{.Agda} are sealed extractions, so consumers never meet the glued element.
<!--zh-->
`-- perf:` `decomp`{.Agda} 与 `prodL-fst`{.Agda} 是封装起来的提取，所以使用者永远不会遇到被粘合的元素。
<!--ja-->
`-- perf:` `decomp`{.Agda} と `prodL-fst`{.Agda} は封じた取り出しであり、利用者は貼り合わされた要素に出会わない。
<!--/-->

<!--en-->
**Lemma** (`decomp`{.Agda}) Let `e`{.Agda} satisfy `InProd K e`{.Agda}. Then there are actual `a`{.Agda} and `b`{.Agda} in `S`{.Agda}, both members of `K`{.Agda}, with `e`{.Agda} equal to their coded pair.
<!--zh-->
**引理** (`decomp`{.Agda}) 设 `e`{.Agda} 满足 `InProd K e`{.Agda}。则 `S`{.Agda} 中有实际的 `a`{.Agda} 与 `b`{.Agda}，都属于 `K`{.Agda}，且 `e`{.Agda} 等于它们的编码有序对。
<!--ja-->
**補題** (`decomp`{.Agda}) `e`{.Agda} が `InProd K e`{.Agda} を満たすとする。このとき `S`{.Agda} の実際の `a`{.Agda} と `b`{.Agda} が存在し、どちらも `K`{.Agda} に属し、`e`{.Agda} はそれらの符号化された順序対に等しい。
<!--/-->

```agda
opaque
  decomp : (K : S) (e : V♯) → InProd K e
         → Σ[ a ∶ S ] Σ[ b ∶ S ]
             ((a .fst ∈ᵗ K .fst) × (b .fst ∈ᵗ K .fst) × (e ≡ pr (a .fst) (b .fst)))
```

<!--en-->
**Proof** The result is assembled from the first coordinate `a₀`{.Agda} and a second coordinate extracted afterwards. The local definitions below set up the two extractions.
<!--zh-->
**证明** 结果由第一个坐标 `a₀`{.Agda} 和随后提取的第二个坐标装配而成。下面的局部定义准备这两次提取。
<!--ja-->
**証明** 結果は、第一座標 `a₀`{.Agda} と、その後で取り出される第二座標から組み立てられる。以下の局部定義が二つの取り出しを用意する。
<!--/-->

```agda
  decomp K e t = a₀ , second .fst , first .snd .fst , second .snd .fst , second .snd .snd
    where
```

<!--en-->
For the first coordinate, the proposition `A a`{.Agda} says that `a`{.Agda} belongs to `K`{.Agda} and that some second coordinate completes it to `e`{.Agda}, again under a sheaf existential.
<!--zh-->
对第一个坐标，命题 `A a`{.Agda} 说 `a`{.Agda} 属于 `K`{.Agda}，并且某个第二坐标能把它补成 `e`{.Agda}，后者仍处于层化存在量化之下。
<!--ja-->
第一座標については、命題 `A a`{.Agda} が、`a`{.Agda} が `K`{.Agda} に属し、ある第二座標によって `e`{.Agda} へ補われることを述べる。この第二座標の存在もやはり層化存在量化の下にある。
<!--/-->

```agda
    A : S → hProp (ℓ-suc ℓ)
    A a = (⟨ a .fst ∈ K .fst ⟩♯ × ∥ Σ[ b ∶ S ] ((b .fst ∈ᵗ K .fst) × (e ≡ pr (a .fst) (b .fst))) ∥♯[ ℓ ])
        , isProp× ⟨ (a .fst ∈ K .fst) .fst ⟩isProp squash♯
```

<!--en-->
Extraction asks that the values of the condition be null propositions. A product of null propositions is null (`null×`{.Agda}), membership is null, and so is a sheaf existential (`null∥∥♯`{.Agda}).
<!--zh-->
提取要求条件的取值是零化命题。零化命题的积仍是零化命题 (`null×`{.Agda})，成员关系是零化命题，层化存在量化也是 (`null∥∥♯`{.Agda})。
<!--ja-->
取り出しは、条件の値が零化命題であることを要求する。零化命題の積は零化命題であり (`null×`{.Agda})、帰属は零化命題であり、層化存在量化もそうである (`null∥∥♯`{.Agda})。
<!--/-->

```agda
    nA : (a : S) → isNull ℓ (A a)
    nA a = null× ℓ ((a .fst ∈ K .fst) .fst)
      ∥ Σ[ b ∶ S ] ((b .fst ∈ᵗ K .fst) × (e ≡ pr (a .fst) (b .fst))) ∥♯ₚ[ ℓ ]
      ((a .fst ∈ K .fst) .snd) (null∥∥♯ _)
```

<!--en-->
Uniqueness is the point. Two candidates `a`{.Agda} and `a'`{.Agda} for the first coordinate are both coordinates of `e`{.Agda}, and they must be equal.
<!--zh-->
关键在于唯一性。第一个坐标的两个候选 `a`{.Agda} 与 `a'`{.Agda} 都是 `e`{.Agda} 的坐标，它们必须相等。
<!--ja-->
要点は一意性である。第一座標の二つの候補 `a`{.Agda} と `a'`{.Agda} はどちらも `e`{.Agda} の座標であり、等しくなければならない。
<!--/-->

```agda
    uA : (a a' : S) → ⟨ A a ⟩ → ⟨ A a' ⟩ → a ≡ a'
```

<!--en-->
The goal `a ≡ a'`{.Agda} is a proposition since `S`{.Agda} is an h-set, and it is null (`nullPathL`{.Agda}), so `rec♯`{.Agda} opens the sheaf existentials inside both hypotheses. The injectivity of the coded pair identifies the underlying sets, and `Σ≡Prop`{.Agda} adds the proof of constructibility, which is a proposition.
<!--zh-->
因为 `S`{.Agda} 是 h-集合，目标 `a ≡ a'`{.Agda} 是命题，且它是零化命题 (`nullPathL`{.Agda})，所以 `rec♯`{.Agda} 可以拆开两个假设中的层化存在量化。编码有序对的单射性使两个底层集合相等，再由 `Σ≡Prop`{.Agda} 补上可构造性的证明，后者是命题。
<!--ja-->
`S`{.Agda} は h-集合なので目標 `a ≡ a'`{.Agda} は命題であり、しかも零化命題である (`nullPathL`{.Agda})。したがって `rec♯`{.Agda} は二つの仮定の中の層化存在量化を開ける。符号化された順序対の単射性が基礎となる集合を等しくし、`Σ≡Prop`{.Agda} が命題である構成可能性の証明を補う。
<!--/-->

```agda
    uA a a' h h' = rec♯ ((a ≡ a') , isSetS a a') (nullPathL a a')
      (λ s → rec♯ ((a ≡ a') , isSetS a a') (nullPathL a a')
        (λ s' → Σ≡Prop (λ v → (isL v) .snd) (pr-inj (sym (s .snd .snd) ∙ s' .snd .snd) .fst))
        (h' .snd))
      (h .snd)
```

<!--en-->
The first coordinate is now extracted from the hypothesis `t`{.Agda}. The function `map♯`{.Agda} reshapes its witnesses into the form of `A`{.Agda}.
<!--zh-->
现在从假设 `t`{.Agda} 中提取第一个坐标。函数 `map♯`{.Agda} 把它的见证重塑为 `A`{.Agda} 的形式。
<!--ja-->
次に仮定 `t`{.Agda} から第一座標を取り出す。関数 `map♯`{.Agda} がその証人を `A`{.Agda} の形に整える。
<!--/-->

```agda
    first : Σ[ a ∶ S ] ⟨ A a ⟩
    first = extract isSheafL A nA uA
      (map♯ (λ s → s .fst , (s .snd .snd .fst
                            , ∣ s .snd .fst , (s .snd .snd .snd .fst , s .snd .snd .snd .snd) ∣♯)) t)
```

<!--en-->
The extracted element is `a₀`{.Agda}, the first coordinate of `e`{.Agda}.
<!--zh-->
提取出的元素是 `a₀`{.Agda}，即 `e`{.Agda} 的第一个坐标。
<!--ja-->
取り出された要素が `a₀`{.Agda}、すなわち `e`{.Agda} の第一座標である。
<!--/-->

```agda
    a₀ : S
    a₀ = first .fst
```

<!--en-->
The second coordinate is treated in the same way, with `a₀`{.Agda} fixed. The condition `B b`{.Agda} says that `b`{.Agda} belongs to `K`{.Agda} and completes `a₀`{.Agda} to `e`{.Agda}.
<!--zh-->
第二个坐标的处理方式相同，此时 `a₀`{.Agda} 已固定。条件 `B b`{.Agda} 说 `b`{.Agda} 属于 `K`{.Agda} 并把 `a₀`{.Agda} 补成 `e`{.Agda}。
<!--ja-->
第二座標も同じ方法で扱う。このとき `a₀`{.Agda} は固定されている。条件 `B b`{.Agda} は、`b`{.Agda} が `K`{.Agda} に属して `a₀`{.Agda} を `e`{.Agda} へ補うことを述べる。
<!--/-->

```agda
    B : S → hProp (ℓ-suc ℓ)
    B b = (⟨ b .fst ∈ K .fst ⟩♯ × (e ≡ pr (a₀ .fst) (b .fst))) , isProp× ⟨ (b .fst ∈ K .fst) .fst ⟩isProp (trunc _ _)
```

<!--en-->
It is null, because its two conjuncts are: membership, and an equation in `V♯`{.Agda}.
<!--zh-->
它是零化命题，因为它的两个合取支都是：成员关系，以及 `V♯`{.Agda} 中的等式。
<!--ja-->
これは零化命題である。二つの連言肢、すなわち帰属と `V♯`{.Agda} の等式がそうだからである。
<!--/-->

```agda
    nB : (b : S) → isNull ℓ (B b)
    nB b = null× ℓ ((b .fst ∈ K .fst) .fst) ((e ≡ pr (a₀ .fst) (b .fst)) , trunc _ _)
      ((b .fst ∈ K .fst) .snd) (nullPath _ _)
```

<!--en-->
It is unique by the injectivity of the coded pair, applied to the second coordinates.
<!--zh-->
由编码有序对对第二坐标的单射性，它是唯一的。
<!--ja-->
符号化された順序対の第二座標についての単射性により、これは一意である。
<!--/-->

```agda
    uB : (b b' : S) → ⟨ B b ⟩ → ⟨ B b' ⟩ → b ≡ b'
    uB b b' h h' = Σ≡Prop (λ v → (isL v) .snd) (pr-inj (sym (h .snd) ∙ h' .snd) .snd)
```

<!--en-->
The remaining sheaf existential, the second component of the first extraction, supplies the input of the second extraction.
<!--zh-->
第一次提取留下的层化存在量化，即其第二分量，为第二次提取提供输入。
<!--ja-->
最初の取り出しの第二成分として残った層化存在量化が、二度目の取り出しの入力になる。
<!--/-->

```agda
    second : Σ[ b ∶ S ] ⟨ B b ⟩
    second = extract isSheafL B nB uB (first .snd .snd)
```

<!--en-->
**Lemma** (`prodL-fst`{.Agda}) Every member `e`{.Agda} of the product is the coded pair of the elements named by two indices of the presentation of `K`{.Agda}. The coordinates are indices, so they come with the injectivity of the naming, and no truncation is left.
<!--zh-->
**引理** (`prodL-fst`{.Agda}) 乘积的每个元素 `e`{.Agda} 都是 `K`{.Agda} 的呈现的两个指标所命名的元素的编码有序对。坐标是指标，因此带着命名的单射性，不再有任何截断。
<!--ja-->
**補題** (`prodL-fst`{.Agda}) 積の各要素 `e`{.Agda} は、`K`{.Agda} の提示の二つの添字が指す要素の符号化された順序対である。座標は添字なので、命名の単射性を伴い、切り詰めはもう残らない。
<!--/-->

```agda
opaque
  prodL-fst : (K e : S) → e .fst ∈ᵗ (prodL K) .fst
            → Σ[ a ∶ ⟪ K .fst ⟫ ] Σ[ b ∶ ⟪ K .fst ⟫ ]
                (e .fst ≡ pr (⟪ K .fst ⟫↪ a) (⟪ K .fst ⟫↪ b))
```

<!--en-->
**Proof** The decomposition `decomp`{.Agda} gives two coordinates in `S`{.Agda} that are members of `K`{.Agda}. A member of `K`{.Agda} is named by an index, `∈-asFiber`{.Agda}, so each coordinate is replaced by its index, and the equation for `e`{.Agda} is transported along the two naming equations.
<!--zh-->
**证明** 分解 `decomp`{.Agda} 给出 `S`{.Agda} 中两个属于 `K`{.Agda} 的坐标。`K`{.Agda} 的元素由一个指标命名，即 `∈-asFiber`{.Agda}，所以每个坐标都换成它的指标，关于 `e`{.Agda} 的等式沿两条命名等式传输。
<!--ja-->
**証明** 分解 `decomp`{.Agda} は `K`{.Agda} に属する `S`{.Agda} の二つの座標を与える。`K`{.Agda} の要素は添字で指される (`∈-asFiber`{.Agda})。そこで各座標をその添字に置き換え、`e`{.Agda} についての等式を二つの命名の等式に沿って輸送する。
<!--/-->

```agda
  prodL-fst K e h = ∈-asFiber {v = K .fst} ma .fst , ∈-asFiber {v = K .fst} mb .fst
    , q ∙ cong₂ pr (sym (∈-asFiber {v = K .fst} ma .snd)) (sym (∈-asFiber {v = K .fst} mb .snd))
    where
```

<!--en-->
The decomposition of the member is named `d`{.Agda}; its first two parts are the coordinates in `S`{.Agda}.
<!--zh-->
成员的分解记作 `d`{.Agda}；它的前两部分是 `S`{.Agda} 中的坐标。
<!--ja-->
要素の分解を `d`{.Agda} と名づける。その最初の二つの部分は `S`{.Agda} の座標である。
<!--/-->

```agda
    d : Σ[ a ∶ S ] Σ[ b ∶ S ]
          ((a .fst ∈ᵗ K .fst) × (b .fst ∈ᵗ K .fst) × (e .fst ≡ pr (a .fst) (b .fst)))
    d = decomp K (e .fst) (prodL-out K e h)
```

<!--en-->
The part `ma`{.Agda} is the membership of the first coordinate in `K`{.Agda}.
<!--zh-->
部分 `ma`{.Agda} 是第一个坐标属于 `K`{.Agda} 的成员关系。
<!--ja-->
部分 `ma`{.Agda} は、第一座標が `K`{.Agda} に属することである。
<!--/-->

```agda
    ma : d .fst .fst ∈ᵗ K .fst
    ma = d .snd .snd .fst
```

<!--en-->
The part `mb`{.Agda} is the same for the second coordinate, and `q`{.Agda} is the equation that writes `e`{.Agda} as the coded pair of the two coordinates.
<!--zh-->
部分 `mb`{.Agda} 对第二个坐标说同样的话，而 `q`{.Agda} 是把 `e`{.Agda} 写成两个坐标的编码有序对的等式。
<!--ja-->
部分 `mb`{.Agda} は第二座標について同じことを述べ、`q`{.Agda} は `e`{.Agda} を二つの座標の符号化された順序対として書く等式である。
<!--/-->

```agda
    mb : d .snd .fst .fst ∈ᵗ K .fst
    mb = d .snd .snd .snd .fst

    q : e .fst ≡ pr (d .fst .fst) (d .snd .fst .fst)
    q = d .snd .snd .snd .snd
```

<!--en-->
## The Gödel order as a formula

The Gödel order compares two pairs by their larger coordinates first, then by their first coordinates, and finally by their second coordinates. To make it a set of `L` we need it in two forms. Separation takes a formula of the object language, and the proofs take a statement of the metatheory in the shape that the semantics of that formula produces. This section defines both, `ltAt`{.Agda} and `Lt`{.Agda}, proves that they agree, and separates from the pairs of a set `P`{.Agda} the set `godel P`{.Agda} of related pairs.
<!--zh-->
## 作为公式的 Gödel 序

Gödel 序比较两个有序对时，先比较较大的坐标，再比较第一个坐标，最后比较第二个坐标。要让它成为 `L` 的集合，需要两种形式：分离接受对象语言的公式，而证明需要一个元理论的陈述，其形状是该公式的语义所产生的形状。本节定义这两者 `ltAt`{.Agda} 与 `Lt`{.Agda}，证明它们一致，并从集合 `P`{.Agda} 的有序对中分离出相关有序对之集 `godel P`{.Agda}。
<!--ja-->
## 論理式としての Gödel 順序

Gödel 順序は二つの順序対を、まず大きい方の座標で、次に第一座標で、最後に第二座標で比べる。これを `L` の集合にするには二つの形が要る。分出は対象言語の論理式を受け取り、証明はその論理式の意味論が生む形をしたメタ理論の主張を必要とする。本節はこの二つ `ltAt`{.Agda} と `Lt`{.Agda} を定義し、それらが一致することを示し、集合 `P`{.Agda} の順序対から、関係する順序対の集合 `godel P`{.Agda} を分出する。
<!--/-->

<!--en-->
**Definition** (`MaxIs₀`{.Agda}) The statement `MaxIs₀ m a b`{.Agda} says that `m`{.Agda} is the larger of `a`{.Agda} and `b`{.Agda}: either `a`{.Agda} belongs to `b`{.Agda} and `m`{.Agda} is `b`{.Agda}, or `a`{.Agda} does not belong to `b`{.Agda} and `m`{.Agda} is `a`{.Agda}. For ordinals this is the maximum, because by trichotomy the second case covers both `a`{.Agda} equal to `b`{.Agda} and `b`{.Agda} belonging to `a`{.Agda}.
<!--zh-->
**定义** (`MaxIs₀`{.Agda}) 陈述 `MaxIs₀ m a b`{.Agda} 说 `m`{.Agda} 是 `a`{.Agda} 与 `b`{.Agda} 中较大者：要么 `a`{.Agda} 属于 `b`{.Agda} 且 `m`{.Agda} 是 `b`{.Agda}，要么 `a`{.Agda} 不属于 `b`{.Agda} 且 `m`{.Agda} 是 `a`{.Agda}。对序数而言这就是最大值，因为由三分律，第二种情形同时涵盖 `a`{.Agda} 等于 `b`{.Agda} 与 `b`{.Agda} 属于 `a`{.Agda}。
<!--ja-->
**定義** (`MaxIs₀`{.Agda}) 主張 `MaxIs₀ m a b`{.Agda} は、`m`{.Agda} が `a`{.Agda} と `b`{.Agda} の大きい方であることを述べる。すなわち、`a`{.Agda} が `b`{.Agda} に属して `m`{.Agda} は `b`{.Agda} であるか、`a`{.Agda} が `b`{.Agda} に属さず `m`{.Agda} は `a`{.Agda} であるかのいずれかである。順序数については、三分律により第二の場合が `a`{.Agda} と `b`{.Agda} が等しい場合と `b`{.Agda} が `a`{.Agda} に属する場合の両方を含むので、これが最大値である。
<!--/-->

```agda
MaxIs₀ : S → S → S → Type (ℓ-suc ℓ)
MaxIs₀ m a b =
    ((a .fst ∈ᵗ b .fst) × (m .fst ≡ b .fst))
  ⊎ ((a .fst ∈ᵗ b .fst → ⊥₀) × (m .fst ≡ a .fst))
```

<!--en-->
**Definition** (`MaxIs`{.Agda}) The two alternatives are joined under a sheaf existential, not by a disjunction of the metatheory. Whether `a`{.Agda} belongs to `b`{.Agda} is not decided, so we can only assert that one of the two cases holds. This is also how the semantics of the object-language disjunction reads, which the next lemmas rely on.
<!--zh-->
**定义** (`MaxIs`{.Agda}) 两种情形在层化存在量化之下相连，而不是用元理论的析取。`a`{.Agda} 是否属于 `b`{.Agda} 并未判定，所以我们只能断言两种情形之一成立。对象语言的析取的语义也是这样解读的，后面的引理依赖于此。
<!--ja-->
**定義** (`MaxIs`{.Agda}) 二つの場合は、メタ理論の選言ではなく層化存在量化の下で結ばれる。`a`{.Agda} が `b`{.Agda} に属するかどうかは決定されないので、二つの場合のどちらかが成り立つと主張できるだけである。対象言語の選言の意味論もこのように読まれ、次の補題はこれに依拠する。
<!--/-->

```agda
MaxIs : S → S → S → Type (ℓ-suc ℓ)
MaxIs m a b = ∥ MaxIs₀ m a b ∥♯[ ℓ ]
```

<!--en-->
**Definition** (`OrdIs₀`{.Agda}) Let `m`{.Agda} and `n`{.Agda} be the maxima of the pairs `(a , b)`{.Agda} and `(c , d)`{.Agda}. The pair `(a , b)`{.Agda} is below `(c , d)`{.Agda} when `m`{.Agda} belongs to `n`{.Agda}, or when `m`{.Agda} equals `n`{.Agda} and the pairs are compared lexicographically: `a`{.Agda} belongs to `c`{.Agda}, or `a`{.Agda} equals `c`{.Agda} and `b`{.Agda} belongs to `d`{.Agda}. The inner alternative is again a sheaf existential.
<!--zh-->
**定义** (`OrdIs₀`{.Agda}) 设 `m`{.Agda} 与 `n`{.Agda} 分别是有序对 `(a , b)`{.Agda} 与 `(c , d)`{.Agda} 的最大值。当 `m`{.Agda} 属于 `n`{.Agda}，或者 `m`{.Agda} 等于 `n`{.Agda} 且两个有序对按字典序比较，即 `a`{.Agda} 属于 `c`{.Agda}，或 `a`{.Agda} 等于 `c`{.Agda} 且 `b`{.Agda} 属于 `d`{.Agda}，则 `(a , b)`{.Agda} 低于 `(c , d)`{.Agda}。内层的选择仍是层化存在量化。
<!--ja-->
**定義** (`OrdIs₀`{.Agda}) `m`{.Agda} と `n`{.Agda} をそれぞれ順序対 `(a , b)`{.Agda} と `(c , d)`{.Agda} の最大値とする。`m`{.Agda} が `n`{.Agda} に属するか、`m`{.Agda} が `n`{.Agda} に等しく二つの順序対が辞書式に比べられる、すなわち `a`{.Agda} が `c`{.Agda} に属するか、`a`{.Agda} が `c`{.Agda} に等しく `b`{.Agda} が `d`{.Agda} に属するとき、`(a , b)`{.Agda} は `(c , d)`{.Agda} より下にある。内側の選択もやはり層化存在量化である。
<!--/-->

```agda
OrdIs₀ : S → S → S → S → S → S → Type (ℓ-suc ℓ)
OrdIs₀ m n a b c d =
    (m .fst ∈ᵗ n .fst)
  ⊎ ((m .fst ≡ n .fst)
     × ∥ (a .fst ∈ᵗ c .fst) ⊎ ((a .fst ≡ c .fst) × (b .fst ∈ᵗ d .fst)) ∥♯[ ℓ ])
```

<!--en-->
**Definition** (`OrdIs`{.Agda}) The outer alternative is likewise asserted under a sheaf existential.
<!--zh-->
**定义** (`OrdIs`{.Agda}) 外层的选择同样在层化存在量化之下断言。
<!--ja-->
**定義** (`OrdIs`{.Agda}) 外側の選択も同様に、層化存在量化の下で主張される。
<!--/-->

```agda
OrdIs : S → S → S → S → S → S → Type (ℓ-suc ℓ)
OrdIs m n a b c d = ∥ OrdIs₀ m n a b c d ∥♯[ ℓ ]
```

<!--en-->
**Construction** (`maxAt`{.Agda}) The formula of the object language that expresses `MaxIs`{.Agda}. In a context of `k`{.Agda} variables it relates the variables at the positions `m`{.Agda}, `a`{.Agda} and `b`{.Agda}. The first disjunct says that `a`{.Agda} belongs to `b`{.Agda} and `m`{.Agda} equals `b`{.Agda}. The second negates the membership, and says that `m`{.Agda} equals `a`{.Agda}.
<!--zh-->
**构造** (`maxAt`{.Agda}) 表达 `MaxIs`{.Agda} 的对象语言公式。在含 `k`{.Agda} 个变元的语境中，它联系位置 `m`{.Agda}、`a`{.Agda} 与 `b`{.Agda} 处的变元。第一个析取支说 `a`{.Agda} 属于 `b`{.Agda} 且 `m`{.Agda} 等于 `b`{.Agda}。第二个支否定这个成员关系，并说 `m`{.Agda} 等于 `a`{.Agda}。
<!--ja-->
**構成** (`maxAt`{.Agda}) `MaxIs`{.Agda} を表す対象言語の論理式。`k`{.Agda} 個の変数の文脈で、位置 `m`{.Agda}、`a`{.Agda}、`b`{.Agda} の変数を関係づける。第一の選言肢は、`a`{.Agda} が `b`{.Agda} に属して `m`{.Agda} が `b`{.Agda} に等しいと述べる。第二の選言肢は、この帰属を否定し、`m`{.Agda} が `a`{.Agda} に等しいと述べる。
<!--/-->

```agda
maxAt : ∀ {k} → Fin k → Fin k → Fin k → Formula S k
maxAt m a b = ((var a ∈̇ var b) ∧̇ (var m ≐ var b))
            ∨̇ ((¬̇ (var a ∈̇ var b)) ∧̇ (var m ≐ var a))
```

<!--en-->
**Construction** (`ordAt`{.Agda}) The comparison of two pairs, as a formula with the six positions `m`{.Agda}, `n`{.Agda}, `a`{.Agda}, `b`{.Agda}, `c`{.Agda} and `d`{.Agda}. Its priorities are explicit. The first maximum is below the second, or the maxima are equal and the first coordinates are compared, and if those are equal as well, the second coordinates are compared.
<!--zh-->
**构造** (`ordAt`{.Agda}) 两个有序对的比较，写成含六个位置 `m`{.Agda}、`n`{.Agda}、`a`{.Agda}、`b`{.Agda}、`c`{.Agda}、`d`{.Agda} 的公式。优先次序是明确的：第一个最大值低于第二个，或者两个最大值相等而比较第一个坐标，若第一个坐标也相等，再比较第二个坐标。
<!--ja-->
**構成** (`ordAt`{.Agda}) 二つの順序対の比較を、六つの位置 `m`{.Agda}、`n`{.Agda}、`a`{.Agda}、`b`{.Agda}、`c`{.Agda}、`d`{.Agda} をもつ論理式として書く。優先順位は明示されている。第一の最大値が第二の最大値より下にあるか、最大値が等しくて第一座標が比べられ、それも等しければ第二座標が比べられる。
<!--/-->

```agda
ordAt : ∀ {k} → Fin k → Fin k → Fin k → Fin k → Fin k → Fin k → Formula S k
ordAt m n a b c d =
    (var m ∈̇ var n)
  ∨̇ ((var m ≐ var n)
     ∧̇ ((var a ∈̇ var c) ∨̇ ((var a ≐ var c) ∧̇ (var b ∈̇ var d))))
```

<!--en-->
**Definition** (`LtWit`{.Agda}) The data that `p`{.Agda} is below `q`{.Agda} in the Gödel order. They consist of the coordinates `a`{.Agda}, `b`{.Agda} of `p`{.Agda} and `c`{.Agda}, `d`{.Agda} of `q`{.Agda}, the maxima `m`{.Agda} and `n`{.Agda}, the two equations that make `p`{.Agda} and `q`{.Agda} coded pairs, and the comparisons `MaxIs`{.Agda} and `OrdIs`{.Agda} just defined. All six witnesses are elements of `S`{.Agda}.
<!--zh-->
**定义** (`LtWit`{.Agda}) 这是「在 Gödel 序中 `p`{.Agda} 低于 `q`{.Agda}」的数据。它由 `p`{.Agda} 的坐标 `a`{.Agda}、`b`{.Agda}，`q`{.Agda} 的坐标 `c`{.Agda}、`d`{.Agda}，最大值 `m`{.Agda} 与 `n`{.Agda}，使 `p`{.Agda} 与 `q`{.Agda} 成为编码有序对的两条等式，以及刚定义的比较 `MaxIs`{.Agda} 与 `OrdIs`{.Agda} 组成。六个见证都是 `S`{.Agda} 的元素。
<!--ja-->
**定義** (`LtWit`{.Agda}) Gödel 順序で `p`{.Agda} が `q`{.Agda} より下にあることのデータ。それは、`p`{.Agda} の座標 `a`{.Agda}、`b`{.Agda}、`q`{.Agda} の座標 `c`{.Agda}、`d`{.Agda}、最大値 `m`{.Agda} と `n`{.Agda}、`p`{.Agda} と `q`{.Agda} を符号化された順序対とする二つの等式、そして今定義した比較 `MaxIs`{.Agda} と `OrdIs`{.Agda} からなる。六つの証人はすべて `S`{.Agda} の要素である。
<!--/-->

```agda
LtWit : V♯ → V♯ → Type (ℓ-suc ℓ)
LtWit p q = Σ[ a ∶ S ] Σ[ b ∶ S ] Σ[ c ∶ S ] Σ[ d ∶ S ] Σ[ m ∶ S ] Σ[ n ∶ S ]
              ( (p ≡ pr (a .fst) (b .fst)) × (q ≡ pr (c .fst) (d .fst))
              × MaxIs m a b × MaxIs n c d × OrdIs m n a b c d )
```

<!--en-->
**Definition** (`LtP`{.Agda}) The order itself asserts that such witnesses exist, as a sheaf existential. This is a null proposition, hence a truth value of the structure in `Ω♯⁺ ℓ`{.Agda}.
<!--zh-->
**定义** (`LtP`{.Agda}) 序本身断言这样的见证存在，取层化存在量化的形式。这是零化命题，因而是该结构在 `Ω♯⁺ ℓ`{.Agda} 中的真值。
<!--ja-->
**定義** (`LtP`{.Agda}) 順序そのものは、そのような証人が存在することを層化存在量化として主張する。これは零化命題であり、したがって構造の `Ω♯⁺ ℓ`{.Agda} における真理値である。
<!--/-->

```agda
LtP : V♯ → V♯ → Ω♯⁺ ℓ
LtP p q = ∥ LtWit p q ∥♯ₚ[ ℓ ] , null∥∥♯ _
```

<!--en-->
**Definition** (`Lt`{.Agda}) The underlying type of the truth value `LtP p q`{.Agda}. This is the statement that the proofs below manipulate.
<!--zh-->
**定义** (`Lt`{.Agda}) 真值 `LtP p q`{.Agda} 的底层类型。后面的证明处理的就是这个陈述。
<!--ja-->
**定義** (`Lt`{.Agda}) 真理値 `LtP p q`{.Agda} の基礎型。以下の証明が扱うのはこの主張である。
<!--/-->

```agda
Lt : V♯ → V♯ → Type (ℓ-suc ℓ)
Lt p q = ⟨ LtP p q ⟩♯
```

<!--en-->
The formula `ltAt`{.Agda} below quantifies six variables, so it is read in a context six positions longer than the caller's. The shift `sh6`{.Agda} from the chapter on formula expressions moves a position of the caller's context past the six new ones.
<!--zh-->
下面的公式 `ltAt`{.Agda} 量化六个变元，所以它在比调用者的语境长六个位置的语境中解读。公式表达式那一章的移位 `sh6`{.Agda} 把调用者语境的一个位置移到六个新位置之后。
<!--ja-->
次の論理式 `ltAt`{.Agda} は六つの変数を量化するので、呼び出し側の文脈より六つ長い文脈で読まれる。論理式表現の章のずらし `sh6`{.Agda} は、呼び出し側の文脈の位置を六つの新しい位置の後ろへずらす。
<!--/-->

<!--en-->
**Construction** (`ltAt`{.Agda}) The formula that `p`{.Agda} is below `q`{.Agda}. Its signature is that of a relation between two positions of a context. It is `opaque`{.Agda}: later proofs know the formula only through the readings `lt-out`{.Agda} and `lt-in`{.Agda}.
<!--zh-->
**构造** (`ltAt`{.Agda}) 这是表达「`p`{.Agda} 低于 `q`{.Agda}」的公式。它的签名是语境中两个位置之间的关系。它是 `opaque`{.Agda} 的：之后的证明只通过读法 `lt-out`{.Agda} 与 `lt-in`{.Agda} 了解这条公式。
<!--ja-->
**構成** (`ltAt`{.Agda}) `p`{.Agda} が `q`{.Agda} より下にあるという論理式。その型は、文脈の二つの位置の間の関係である。これは `opaque`{.Agda} であり、以後の証明は読み `lt-out`{.Agda} と `lt-in`{.Agda} を通してのみこの論理式を知る。
<!--/-->

```agda
opaque
  ltAt : ∀ {k} → Fin k → Fin k → Formula S k
```

<!--en-->
The body quantifies the six witnesses existentially. The six variables are named `i0`{.Agda} to `i5`{.Agda}, innermost first. After the quantifiers, `i5`{.Agda} and `i4`{.Agda} are the coordinates of `p`{.Agda}, `i3`{.Agda} and `i2`{.Agda} those of `q`{.Agda}, and `i1`{.Agda} and `i0`{.Agda} the maxima of `p`{.Agda} and `q`{.Agda}. The first two conjuncts are pair atoms: `prAtL x a b`{.Agda} says that `x`{.Agda} is the coded pair of `a`{.Agda} and `b`{.Agda}.
<!--zh-->
公式体对六个见证作存在量化。六个变元记作 `i0`{.Agda} 到 `i5`{.Agda}，最内层的为先。量词之后，`i5`{.Agda} 与 `i4`{.Agda} 是 `p`{.Agda} 的坐标，`i3`{.Agda} 与 `i2`{.Agda} 是 `q`{.Agda} 的坐标，`i1`{.Agda} 与 `i0`{.Agda} 是 `p`{.Agda} 与 `q`{.Agda} 的最大值。前两个合取支是对原子：`prAtL x a b`{.Agda} 说 `x`{.Agda} 是 `a`{.Agda} 与 `b`{.Agda} 的编码有序对。
<!--ja-->
本体は六つの証人を存在量化する。六つの変数は、最も内側のものから順に `i0`{.Agda} から `i5`{.Agda} と名づけられる。量化子の後では、`i5`{.Agda} と `i4`{.Agda} が `p`{.Agda} の座標、`i3`{.Agda} と `i2`{.Agda} が `q`{.Agda} の座標、`i1`{.Agda} と `i0`{.Agda} が `p`{.Agda} と `q`{.Agda} の最大値である。最初の二つの連言肢は対原子であり、`prAtL x a b`{.Agda} は `x`{.Agda} が `a`{.Agda} と `b`{.Agda} の符号化された順序対であることを述べる。
<!--/-->

```agda
  ltAt p q = ∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (
        prAtL (sh6 p) i5 i4
     ∧̇ (prAtL (sh6 q) i3 i2
```

<!--en-->
The remaining conjuncts say that `i1`{.Agda} is the maximum of the coordinates of `p`{.Agda}, that `i0`{.Agda} is that of `q`{.Agda}, and that the maxima and coordinates stand in the Gödel comparison.
<!--zh-->
其余的合取支说，`i1`{.Agda} 是 `p`{.Agda} 的坐标的最大值，`i0`{.Agda} 是 `q`{.Agda} 的坐标的最大值，并且最大值与坐标满足 Gödel 比较。
<!--ja-->
残りの連言肢は、`i1`{.Agda} が `p`{.Agda} の座標の最大値、`i0`{.Agda} が `q`{.Agda} の座標の最大値であること、そして最大値と座標が Gödel の比較をみたすことを述べる。
<!--/-->

```agda
     ∧̇ (maxAt i1 i5 i4
     ∧̇ (maxAt i0 i3 i2
     ∧̇ ordAt i1 i0 i5 i4 i3 i2)))))))))
```

<!--en-->
Reading the formula back takes some bookkeeping. The environment that holds the six witnesses puts the newest one first, so `env`{.Agda} lists `n`{.Agda}, `m`{.Agda}, `d`{.Agda}, `c`{.Agda}, `b`{.Agda}, `a`{.Agda} in front of the caller's environment `γ`{.Agda}, matching the positions `i0`{.Agda} to `i5`{.Agda}.
<!--zh-->
把公式读回来需要一些记账工作。保存六个见证的环境把最新的放在最前面，所以 `env`{.Agda} 在调用者的环境 `γ`{.Agda} 之前依次列出 `n`{.Agda}、`m`{.Agda}、`d`{.Agda}、`c`{.Agda}、`b`{.Agda}、`a`{.Agda}，与位置 `i0`{.Agda} 到 `i5`{.Agda} 对应。
<!--ja-->
論理式を読み戻すには、いくらかの整理が要る。六つの証人を保持する環境は最も新しいものを先頭に置くので、`env`{.Agda} は呼び出し側の環境 `γ`{.Agda} の前に `n`{.Agda}、`m`{.Agda}、`d`{.Agda}、`c`{.Agda}、`b`{.Agda}、`a`{.Agda} を並べ、位置 `i0`{.Agda} から `i5`{.Agda} に対応する。
<!--/-->

```agda
  private
    env : ∀ {k} → Vec S k → S → S → S → S → S → S
        → Vec S (suc (suc (suc (suc (suc (suc k))))))
    env γ a b c d m n = n ∷ m ∷ d ∷ c ∷ b ∷ a ∷ γ
```

<!--en-->
**Lemma** (`atP`{.Agda}) Satisfaction of the pair atom for `p`{.Agda} in this environment is the equation that `p`{.Agda} is the coded pair of `a`{.Agda} and `b`{.Agda}. This is the adequacy of the pair atom, `prAtL-adequate`{.Agda}, at the longer context.
<!--zh-->
**引理** (`atP`{.Agda}) 在这个环境中，`p`{.Agda} 的对原子的满足关系，就是「`p`{.Agda} 是 `a`{.Agda} 与 `b`{.Agda} 的编码有序对」这条等式。这是对原子的充分性 `prAtL-adequate`{.Agda} 在较长语境中的实例。
<!--ja-->
**補題** (`atP`{.Agda}) この環境での `p`{.Agda} の対原子の充足は、「`p`{.Agda} が `a`{.Agda} と `b`{.Agda} の符号化された順序対である」という等式である。これは対原子の妥当性 `prAtL-adequate`{.Agda} を、より長い文脈で用いたものである。
<!--/-->

```agda
    atP : ∀ {k} (p : Fin k) (γ : Vec S k) (a b c d m n : S)
        → ⟨ env γ a b c d m n ⊨̃ prAtL (sh6 p) i5 i4 ⟩♯
        ≡ ((lookup p γ) .fst ≡ pr (a .fst) (b .fst))
    atP p γ a b c d m n = cong ⟨_⟩♯ (prAtL-adequate (sh6 p) i5 i4 (env γ a b c d m n))
```

<!--en-->
**Lemma** (`atQ`{.Agda}) The same holds for the pair atom of `q`{.Agda}, with the coordinates `c`{.Agda} and `d`{.Agda}.
<!--zh-->
**引理** (`atQ`{.Agda}) 对 `q`{.Agda} 的对原子，同样的结论对坐标 `c`{.Agda} 与 `d`{.Agda} 成立。
<!--ja-->
**補題** (`atQ`{.Agda}) `q`{.Agda} の対原子についても、座標 `c`{.Agda} と `d`{.Agda} に対して同じことが成り立つ。
<!--/-->

```agda
    atQ : ∀ {k} (q : Fin k) (γ : Vec S k) (a b c d m n : S)
        → ⟨ env γ a b c d m n ⊨̃ prAtL (sh6 q) i3 i2 ⟩♯
        ≡ ((lookup q γ) .fst ≡ pr (c .fst) (d .fst))
    atQ q γ a b c d m n = cong ⟨_⟩♯ (prAtL-adequate (sh6 q) i3 i2 (env γ a b c d m n))
```

<!--en-->
**Lemma** (`maxRead`{.Agda}) The maximum atoms are satisfied exactly when `MaxIs`{.Agda} holds, but the two sides differ in one detail. Satisfaction of a negation lands in the empty type lifted to level `ℓ-suc ℓ`{.Agda}, whereas `MaxIs₀`{.Agda} uses the empty type itself. The reading goes from satisfaction to `MaxIs`{.Agda}.
<!--zh-->
**引理** (`maxRead`{.Agda}) 最大值的原子公式恰在 `MaxIs`{.Agda} 成立时被满足，但两边有一个细节不同：否定的满足关系落在提升到等级 `ℓ-suc ℓ`{.Agda} 的空类型中，而 `MaxIs₀`{.Agda} 用的是空类型本身。读法从满足关系走到 `MaxIs`{.Agda}。
<!--ja-->
**補題** (`maxRead`{.Agda}) 最大値の原子論理式が充足されるのは、ちょうど `MaxIs`{.Agda} が成り立つときであるが、両辺は一点だけ異なる。否定の充足はレベル `ℓ-suc ℓ`{.Agda} へ持ち上げた空型に落ちるが、`MaxIs₀`{.Agda} は空型そのものを使う。読みは充足から `MaxIs`{.Agda} へ進む。
<!--/-->

```agda
    maxRead : (m a b : S)
            → ∥ ((a .fst ∈ᵗ b .fst) × (m .fst ≡ b .fst))
              ⊎ ((a .fst ∈ᵗ b .fst → Lift {j = ℓ-suc ℓ} ⊥₀) × (m .fst ≡ a .fst)) ∥♯[ ℓ ]
            → MaxIs m a b
```

<!--en-->
**Proof** Under the sheaf existential, `map♯`{.Agda} removes the lift with `lower`{.Agda} in the second case and leaves the first case unchanged.
<!--zh-->
**证明** 在层化存在量化之下，`map♯`{.Agda} 在第二种情形用 `lower`{.Agda} 去掉提升，第一种情形保持不变。
<!--ja-->
**証明** 層化存在量化の下で、`map♯`{.Agda} は第二の場合に `lower`{.Agda} で持ち上げを外し、第一の場合はそのままにする。
<!--/-->

```agda
    maxRead m a b = map♯ (λ { (inl h) → inl h
                            ; (inr (n , e)) → inr ((λ k → lower (n k)) , e) })
```

<!--en-->
**Lemma** (`maxFill`{.Agda}) The converse direction adds the lift with `lift`{.Agda}, in the same way.
<!--zh-->
**引理** (`maxFill`{.Agda}) 反方向同样地用 `lift`{.Agda} 加上提升。
<!--ja-->
**補題** (`maxFill`{.Agda}) 逆向きは、同じようにして `lift`{.Agda} で持ち上げを加える。
<!--/-->

```agda
    maxFill : (m a b : S) → MaxIs m a b
            → ∥ ((a .fst ∈ᵗ b .fst) × (m .fst ≡ b .fst))
              ⊎ ((a .fst ∈ᵗ b .fst → Lift {j = ℓ-suc ℓ} ⊥₀) × (m .fst ≡ a .fst)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** Again `map♯`{.Agda} acts under the sheaf existential, and `lift`{.Agda} replaces `lower`{.Agda} in the second case.
<!--zh-->
**证明** 同样由 `map♯`{.Agda} 在层化存在量化之下作用，第二种情形用 `lift`{.Agda} 代替 `lower`{.Agda}。
<!--ja-->
**証明** ここでも `map♯`{.Agda} が層化存在量化の下で働き、第二の場合には `lower`{.Agda} の代わりに `lift`{.Agda} が使われる。
<!--/-->

```agda
    maxFill m a b = map♯ (λ { (inl h) → inl h
                            ; (inr (n , e)) → inr ((λ k → lift (n k)) , e) })
```

<!--en-->
**Lemma** (`lt-out`{.Agda}) Satisfaction of `ltAt p q`{.Agda} in an environment `γ`{.Agda} gives `Lt`{.Agda} of the elements at the positions `p`{.Agda} and `q`{.Agda}.
<!--zh-->
**引理** (`lt-out`{.Agda}) 在环境 `γ`{.Agda} 中，`ltAt p q`{.Agda} 的满足关系给出位置 `p`{.Agda} 和 `q`{.Agda} 处元素的 `Lt`{.Agda}。
<!--ja-->
**補題** (`lt-out`{.Agda}) 環境 `γ`{.Agda} での `ltAt p q`{.Agda} の充足は、位置 `p`{.Agda} と `q`{.Agda} の要素についての `Lt`{.Agda} を与える。
<!--/-->

```agda
  lt-out : ∀ {k} (p q : Fin k) (γ : Vec S k) → ⟨ γ ⊨̃ ltAt p q ⟩♯
         → Lt ((lookup p γ) .fst) ((lookup q γ) .fst)
```

<!--en-->
**Proof** The goal `G`{.Agda} is a null proposition, so `rec♯`{.Agda} opens the six existential quantifiers one after another. Each opening yields a witness together with the rest of the formula.
<!--zh-->
**证明** 目标 `G`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 依次拆开六个存在量词。每次拆开都给出一个见证和公式的其余部分。
<!--ja-->
**証明** 目標 `G`{.Agda} は零化命題なので、`rec♯`{.Agda} が六つの存在量化子を順に開く。開くたびに、証人と論理式の残りが得られる。
<!--/-->

```agda
  lt-out p q γ = rec♯ G (null∥∥♯ _) (λ { (a , ha) → rec♯ G (null∥∥♯ _) (λ { (b , hb) →
    rec♯ G (null∥∥♯ _) (λ { (c , hc) → rec♯ G (null∥∥♯ _) (λ { (d , hd) →
    rec♯ G (null∥∥♯ _) (λ { (m , hm) → rec♯ G (null∥∥♯ _) (λ { (n , (hp , (hq , (hM , (hN , hO))))) →
```

<!--en-->
The innermost conjunction gives the five atoms. With the six witnesses, the first two components of the witness of `Lt`{.Agda} are the pair equations, which we transport along `atP`{.Agda} and `atQ`{.Agda}.
<!--zh-->
最内层的合取给出五个原子公式。有了六个见证，`Lt`{.Agda} 的见证的前两个分量就是两条有序对等式，我们沿 `atP`{.Agda} 与 `atQ`{.Agda} 传输它们。
<!--ja-->
最も内側の連言が五つの原子論理式を与える。六つの証人が得られたので、`Lt`{.Agda} の証人の最初の二つの成分は二つの順序対の等式であり、これを `atP`{.Agda} と `atQ`{.Agda} に沿って輸送する。
<!--/-->

```agda
      ∣ a , b , c , d , m , n
      , ( transport (atP p γ a b c d m n) hp
        , transport (atQ q γ a b c d m n) hq
```

<!--en-->
The two maximum atoms are converted by `maxRead`{.Agda}, and the order atom is already in the form of `OrdIs`{.Agda}, since the semantics of the connectives in `ordAt`{.Agda} gives the types written in `OrdIs₀`{.Agda}.
<!--zh-->
两个最大值原子由 `maxRead`{.Agda} 转换，而顺序原子已经具有 `OrdIs`{.Agda} 的形式，因为 `ordAt`{.Agda} 中联结词的语义恰好给出 `OrdIs₀`{.Agda} 所写的类型。
<!--ja-->
二つの最大値の原子は `maxRead`{.Agda} で変換される。順序の原子はすでに `OrdIs`{.Agda} の形をしている。`ordAt`{.Agda} の結合子の意味論が、`OrdIs₀`{.Agda} に書かれた型をちょうど与えるからである。
<!--/-->

```agda
        , maxRead m a b hM
        , maxRead n c d hN
        , hO ) ∣♯ }) hm }) hd }) hc }) hb }) ha })
```

<!--en-->
The local name `G`{.Agda} is the goal, the proposition `Lt`{.Agda} for the two elements of the environment.
<!--zh-->
局部名称 `G`{.Agda} 是目标，即环境中那两个元素的命题 `Lt`{.Agda}。
<!--ja-->
局部の名前 `G`{.Agda} は目標であり、環境の二つの要素についての命題 `Lt`{.Agda} である。
<!--/-->

```agda
    where
    G : hProp (ℓ-suc ℓ)
    G = LtP ((lookup p γ) .fst) ((lookup q γ) .fst) .fst
```

<!--en-->
**Lemma** (`lt-in`{.Agda}) Conversely, `Lt`{.Agda} of the elements at the positions `p`{.Agda} and `q`{.Agda} gives satisfaction of `ltAt p q`{.Agda}.
<!--zh-->
**引理** (`lt-in`{.Agda}) 反过来，位置 `p`{.Agda} 和 `q`{.Agda} 处元素的 `Lt`{.Agda} 给出 `ltAt p q`{.Agda} 的满足关系。
<!--ja-->
**補題** (`lt-in`{.Agda}) 逆に、位置 `p`{.Agda} と `q`{.Agda} の要素についての `Lt`{.Agda} は、`ltAt p q`{.Agda} の充足を与える。
<!--/-->

```agda
  lt-in : ∀ {k} (p q : Fin k) (γ : Vec S k)
        → Lt ((lookup p γ) .fst) ((lookup q γ) .fst) → ⟨ γ ⊨̃ ltAt p q ⟩♯
```

<!--en-->
**Proof** What we have to show is satisfaction of the formula, which is a null proposition, so `rec♯`{.Agda} opens the sheaf existential in `Lt`{.Agda}.
<!--zh-->
**证明** 要证的是公式的满足关系，它是零化命题，所以 `rec♯`{.Agda} 拆开 `Lt`{.Agda} 中的层化存在量化。
<!--ja-->
**証明** 示すべきは論理式の充足であり、それは零化命題なので、`rec♯`{.Agda} が `Lt`{.Agda} の中の層化存在量化を開く。
<!--/-->

<!--en-->
The pattern gives the six witnesses and the five components of the witness of `Lt`{.Agda}.
<!--zh-->
模式匹配给出六个见证和 `Lt`{.Agda} 的见证的五个分量。
<!--ja-->
パターンは六つの証人と、`Lt`{.Agda} の証人の五つの成分を与える。
<!--/-->

```agda
  lt-in p q γ = rec♯ ((γ ⊨̃ ltAt p q) .fst) ((γ ⊨̃ ltAt p q) .snd)
    (λ { (a , b , c , d , m , n , (ep , eq' , hM , hN , hO)) →
```

<!--en-->
The existential quantifiers are re-entered with the same six witnesses, by `∣_∣♯`{.Agda}, and the pair equations are transported along the adequacy paths in the reverse direction.
<!--zh-->
用同样的六个见证，经 `∣_∣♯`{.Agda} 重新进入存在量词，两条有序对等式沿充分性路径反向传输。
<!--ja-->
同じ六つの証人で `∣_∣♯`{.Agda} により存在量化子へ再び入り、順序対の等式は妥当性のパスに沿って逆向きに輸送される。
<!--/-->

```agda
      ∣ a , ∣ b , ∣ c , ∣ d , ∣ m , ∣ n
      , ( transport (sym (atP p γ a b c d m n)) ep
        , ( transport (sym (atQ q γ a b c d m n)) eq'
```

<!--en-->
The maximum data are lifted back by `maxFill`{.Agda}, and the order datum closes the conjunction. The six closing brackets `∣♯`{.Agda} wrap the result in the six existentials.
<!--zh-->
最大值数据由 `maxFill`{.Agda} 提升回去，顺序数据完成合取。六个收尾的 `∣♯`{.Agda} 把结果包进六个存在量词之中。
<!--ja-->
最大値のデータは `maxFill`{.Agda} で持ち上げ戻され、順序のデータが連言を閉じる。末尾の六つの `∣♯`{.Agda} が結果を六つの存在量化子で包む。
<!--/-->

```agda
        , ( maxFill m a b hM
          , ( maxFill n c d hN
            , hO )))) ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ })
```

<!--en-->
**Construction** (`Godel`{.Agda}) The relation `godel P`{.Agda} is carved out of the pairs of members of `P`{.Agda} by the same module `Relation`{.Agda}. Its formula says that `p`{.Agda} and `q`{.Agda} belong to `P`{.Agda} and that `ltAt`{.Agda} holds between the two positions. Its predicate is the conjunction of the two memberships and `LtP`{.Agda}. The two directions are `lt-out`{.Agda} and `lt-in`{.Agda} in the environment `q ∷ p ∷ e ∷ []`{.Agda}, where `p`{.Agda} and `q`{.Agda} sit at the positions `suc zero`{.Agda} and `zero`{.Agda}.
<!--zh-->
**构造** (`Godel`{.Agda}) 关系 `godel P`{.Agda} 由同一个模块 `Relation`{.Agda} 从 `P`{.Agda} 的元素的有序对中雕出。它的公式说 `p`{.Agda} 与 `q`{.Agda} 属于 `P`{.Agda}，且两个位置之间 `ltAt`{.Agda} 成立。它的谓词是这两个成员关系与 `LtP`{.Agda} 的合取。两个方向是 `lt-out`{.Agda} 与 `lt-in`{.Agda} 在环境 `q ∷ p ∷ e ∷ []`{.Agda} 中的实例，其中 `p`{.Agda} 与 `q`{.Agda} 位于位置 `suc zero`{.Agda} 与 `zero`{.Agda}。集合 `godel P`{.Agda} 就是 `P`{.Agda} 上的 Gödel 序，作为 `L` 的集合。
<!--ja-->
**構成** (`Godel`{.Agda}) 関係 `godel P`{.Agda} は、同じモジュール `Relation`{.Agda} によって、`P`{.Agda} の要素の順序対から切り出される。その論理式は、`p`{.Agda} と `q`{.Agda} が `P`{.Agda} に属し、二つの位置の間で `ltAt`{.Agda} が成り立つことを述べる。述語は二つの帰属と `LtP`{.Agda} の連言である。二つの方向は、環境 `q ∷ p ∷ e ∷ []`{.Agda} での `lt-out`{.Agda} と `lt-in`{.Agda} であり、`p`{.Agda} と `q`{.Agda} は位置 `suc zero`{.Agda} と `zero`{.Agda} にある。集合 `godel P`{.Agda} は `P`{.Agda} の上の Gödel 順序であり、`L` の集合である。
<!--/-->

```agda
private module Godel (P : S) = Relation P P
          ((var (suc zero) ∈̇ con P) ∧̇ ((var zero ∈̇ con P) ∧̇ ltAt (suc zero) zero))
          (λ p q → (p .fst ∈ P .fst) ∧ ((q .fst ∈ P .fst) ∧ LtP (p .fst) (q .fst)))
          (λ p q e h → h .fst , h .snd .fst , lt-out (suc zero) zero (q ∷ p ∷ e ∷ []) (h .snd .snd))
          (λ p q e h → h .fst , h .snd .fst , lt-in (suc zero) zero (q ∷ p ∷ e ∷ []) (h .snd .snd))
```

<!--en-->
**Construction** (`godel`{.Agda}) The set `godel P`{.Agda} is the relation of the module `Godel`{.Agda}: the Gödel order on `P`{.Agda}, as a set of `L`.
<!--zh-->
**构造** (`godel`{.Agda}) 集合 `godel P`{.Agda} 是模块 `Godel`{.Agda} 的关系，即 `P`{.Agda} 上的 Gödel 序，作为 `L` 的集合。
<!--ja-->
**構成** (`godel`{.Agda}) 集合 `godel P`{.Agda} は、モジュール `Godel`{.Agda} の関係、すなわち `P`{.Agda} の上の Gödel 順序であり、`L` の集合である。
<!--/-->

```agda
godel : S → S
godel = Godel.rel
```

<!--en-->
**Lemma** (`godel-in`{.Agda}) For members `p`{.Agda} and `q`{.Agda} of `P`{.Agda} with `Lt`{.Agda} between them, the coded pair of `p`{.Agda} and `q`{.Agda} belongs to `godel P`{.Agda}. This is the introduction rule of the relation.
<!--zh-->
**引理** (`godel-in`{.Agda}) 若 `P`{.Agda} 的元素 `p`{.Agda} 与 `q`{.Agda} 之间满足 `Lt`{.Agda}，则 `p`{.Agda} 与 `q`{.Agda} 的编码有序对属于 `godel P`{.Agda}。这就是关系的引入规则。
<!--ja-->
**補題** (`godel-in`{.Agda}) `P`{.Agda} の要素 `p`{.Agda} と `q`{.Agda} の間に `Lt`{.Agda} が成り立つなら、`p`{.Agda} と `q`{.Agda} の符号化された順序対は `godel P`{.Agda} に属する。これは関係の導入則である。
<!--/-->

```agda
godel-in : (P p q : S) → p .fst ∈ᵗ P .fst → q .fst ∈ᵗ P .fst
         → Lt (p .fst) (q .fst) → pr (p .fst) (q .fst) ∈ᵗ (godel P) .fst
godel-in P p q mp mq l = Godel.into P p q mp mq (mp , mq , l)
```

<!--en-->
**Lemma** (`godel-out`{.Agda}) Conversely, if the coded pair of `p`{.Agda} and `q`{.Agda} belongs to `godel P`{.Agda}, then `p`{.Agda} and `q`{.Agda} belong to `P`{.Agda} and `Lt`{.Agda} holds between them. This is `Godel.pair-out`{.Agda}, which applies to genuine coded pairs and returns the memberships and the order without a sheaf existential.
<!--zh-->
**引理** (`godel-out`{.Agda}) 反过来，若 `p`{.Agda} 与 `q`{.Agda} 的编码有序对属于 `godel P`{.Agda}，则 `p`{.Agda} 与 `q`{.Agda} 属于 `P`{.Agda}，且二者之间满足 `Lt`{.Agda}。这就是 `Godel.pair-out`{.Agda}，它适用于真正的编码有序对，并且不经层化存在量化直接返回成员关系与序。
<!--ja-->
**補題** (`godel-out`{.Agda}) 逆に、`p`{.Agda} と `q`{.Agda} の符号化された順序対が `godel P`{.Agda} に属するなら、`p`{.Agda} と `q`{.Agda} は `P`{.Agda} に属し、それらの間に `Lt`{.Agda} が成り立つ。これは `Godel.pair-out`{.Agda} であり、本物の符号化された順序対に適用でき、層化存在量化を介さずに帰属と順序を返す。
<!--/-->

```agda
godel-out : (P p q : S) → pr (p .fst) (q .fst) ∈ᵗ (godel P) .fst
          → (p .fst ∈ᵗ P .fst) × (q .fst ∈ᵗ P .fst) × Lt (p .fst) (q .fst)
godel-out = Godel.pair-out
```

<!--en-->
## From the internal order to the external order

The set `godel P`{.Agda} is defined for any set `P`{.Agda}. For the square law, `P`{.Agda} is the product of an ordinal `κ`{.Agda} with itself, and the pairs carry a second order, defined outside `L`: the Gödel order on pairs of indices of `κ`{.Agda} from the earlier chapter on ordinal indices, which is already known to be well-founded, transitive and trichotomous. The module `Order`{.Agda} fixes `κ`{.Agda} and compares the two orders on the codes of pairs of indices. The comparison is not symmetric. The external order implies the internal one outright (`≺→lt`{.Agda}), but the internal one yields the external one only under a sheaf existential (`lt→≺`{.Agda}), because the witnesses of `Lt`{.Agda} are only asserted to exist.
<!--zh-->
## 从内部的序到外部的序

集合 `godel P`{.Agda} 对任意集合 `P`{.Agda} 都有定义。对平方律来说，`P`{.Agda} 是序数 `κ`{.Agda} 与自身的乘积，而这些有序对带有第二条在 `L` 之外定义的序：来自前面关于序数指标的一章的、`κ`{.Agda} 的指标有序对上的 Gödel 序，已知它是良基、传递且满足三分律的。模块 `Order`{.Agda} 固定 `κ`{.Agda}，在指标有序对的编码上比较这两条序。这个比较并不对称。外部的序直接蕴涵内部的序 (`≺→lt`{.Agda})，而内部的序只在层化存在量化之下给出外部的序 (`lt→≺`{.Agda})，因为 `Lt`{.Agda} 的见证只是被断言存在。
<!--ja-->
## 内部の順序から外部の順序へ

集合 `godel P`{.Agda} は任意の集合 `P`{.Agda} に対して定義される。平方律では `P`{.Agda} は順序数 `κ`{.Agda} とそれ自身の積であり、順序対は `L` の外で定義された第二の順序をもつ。それは順序数の添字を扱った先の章に由来する、`κ`{.Agda} の添字の順序対の上の Gödel 順序であり、整礎、推移的で三分律をみたすことがすでにわかっている。モジュール `Order`{.Agda} は `κ`{.Agda} を固定し、添字の順序対の符号の上で二つの順序を比べる。この比較は対称ではない。外部の順序は内部の順序をそのまま含意する (`≺→lt`{.Agda}) が、内部の順序が外部の順序を与えるのは層化存在量化の下でだけである (`lt→≺`{.Agda})。`Lt`{.Agda} の証人は存在が主張されるだけだからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Order (κ : S) (oκ : IsOrd (κ .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The set `K`{.Agda} is the underlying set of `κ`{.Agda}. An index `m`{.Agda} of its presentation names a member `↑ m`{.Agda}, and the index type is the carrier on which the external order lives.
<!--zh-->
集合 `K`{.Agda} 是 `κ`{.Agda} 的底层集合。它的呈现的一个指标 `m`{.Agda} 命名一个成员 `↑ m`{.Agda}，外部的序所在的载体就是这个指标类型。
<!--ja-->
集合 `K`{.Agda} は `κ`{.Agda} の基礎となる集合である。その提示の添字 `m`{.Agda} は要素 `↑ m`{.Agda} を指し、外部の順序が載っている台はこの添字の型である。
<!--/-->

```agda
  K : V♯
  K = κ .fst

  ↑ : ⟪ K ⟫ → V♯
  ↑ = ⟪ K ⟫↪
```

<!--en-->
A member of a constructible set is constructible, so the set named by an index is an element of `S`{.Agda}, which `upK`{.Agda} records.
<!--zh-->
可构造集合的成员是可构造的，所以指标所命名的集合是 `S`{.Agda} 的元素，这由 `upK`{.Agda} 记录。
<!--ja-->
構成可能集合の要素は構成可能なので、添字が指す集合は `S`{.Agda} の要素であり、それを `upK`{.Agda} が記録する。
<!--/-->

```agda
  upK : ⟪ K ⟫ → S
  upK m = ↑ m , isL-trans {x = K} {y = ↑ m} (member K m) (κ .snd)
```

<!--en-->
A pair of indices is a pair of elements of the index type. The module `O`{.Agda} instantiates the development of the external order at the ordinal `κ`{.Agda}.
<!--zh-->
指标有序对就是指标类型的元素的序对。模块 `O`{.Agda} 在序数 `κ`{.Agda} 处实例化外部的序的发展。
<!--ja-->
添字の順序対は、添字の型の要素の対である。モジュール `O`{.Agda} は、外部の順序の展開を順序数 `κ`{.Agda} で具体化する。
<!--/-->

```agda
  Pair : Type ℓ
  Pair = ⟪ K ⟫ × ⟪ K ⟫

  private module O = SQ.OnOrdinal K oκ
```

<!--en-->
Three notions of that development are used here. An index is below another when the set it names is a member of the other (`_≺₁_`{.Agda}). Pairs are ordered by the Gödel order `_≺ₚ_`{.Agda}, which is the external counterpart of `Lt`{.Agda}. Both take values at level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
这里用到该发展的三个概念。若一个指标所命名的集合是另一个指标所命名的集合的成员，就称前者低于后者 (`_≺₁_`{.Agda})。有序对按 Gödel 序 `_≺ₚ_`{.Agda} 排列，它是 `Lt`{.Agda} 的外部对应物。两者的取值都在层级 `ℓ-suc ℓ`{.Agda}。
<!--ja-->
その展開から三つの概念を使う。添字 `m`{.Agda} が指す集合が添字 `n`{.Agda} が指す集合の要素であるとき、`m`{.Agda} は `n`{.Agda} より下にある (`_≺₁_`{.Agda})。順序対は Gödel 順序 `_≺ₚ_`{.Agda} で並べられ、これは `Lt`{.Agda} の外部での対応物である。どちらもレベル `ℓ-suc ℓ`{.Agda} に値をとる。
<!--/-->

```agda
  _≺₁_ : ⟪ K ⟫ → ⟪ K ⟫ → Type (ℓ-suc ℓ)
  _≺₁_ = O._≺₁_

  _≺ₚ_ : Pair → Pair → Type (ℓ-suc ℓ)
  _≺ₚ_ = O._≺_
```

<!--en-->
The larger of two indices is `maxOrd`{.Agda}. It is again taken from the external development, and it is the maximum only because the indices name ordinals.
<!--zh-->
两个指标中较大者是 `maxOrd`{.Agda}。它同样取自外部的发展，它之所以是最大值，只是因为这些指标命名的是序数。
<!--ja-->
二つの添字の大きい方は `maxOrd`{.Agda} である。これも外部の展開から取られ、添字が順序数を指すからこそ最大値になる。
<!--/-->

```agda
  maxOrd : ⟪ K ⟫ → ⟪ K ⟫ → ⟪ K ⟫
  maxOrd = O.maxOrd
```

<!--en-->
The named elements are ordinals, being members of the ordinal `κ`{.Agda}. This is the fact `mem-ord`{.Agda}, in the form needed below.
<!--zh-->
被命名的元素是序数，因为它们是序数 `κ`{.Agda} 的成员。这就是事实 `mem-ord`{.Agda}，写成下面需要的形式。
<!--ja-->
指される要素は、順序数 `κ`{.Agda} の要素なので順序数である。これは事実 `mem-ord`{.Agda} を、以下で必要な形で述べたものである。
<!--/-->

```agda
  ord↑ : (m : ⟪ K ⟫) → IsOrd (↑ m)
  ord↑ m = mem-ord {A = K} oκ (↑ m) (member K m)
```

<!--en-->
**Lemma** (`max-out`{.Agda}) Let the elements `a`{.Agda} and `b`{.Agda} of `S`{.Agda} name the indices `a'`{.Agda} and `b'`{.Agda}. If `m`{.Agda} satisfies `MaxIs m a b`{.Agda}, then `m`{.Agda} names the index `maxOrd a' b'`{.Agda}.
<!--zh-->
**引理** (`max-out`{.Agda}) 设 `S`{.Agda} 的元素 `a`{.Agda} 与 `b`{.Agda} 分别命名指标 `a'`{.Agda} 与 `b'`{.Agda}。若 `m`{.Agda} 满足 `MaxIs m a b`{.Agda}，则 `m`{.Agda} 命名指标 `maxOrd a' b'`{.Agda}。
<!--ja-->
**補題** (`max-out`{.Agda}) `S`{.Agda} の要素 `a`{.Agda} と `b`{.Agda} がそれぞれ添字 `a'`{.Agda} と `b'`{.Agda} を指すとする。`m`{.Agda} が `MaxIs m a b`{.Agda} を満たすなら、`m`{.Agda} は添字 `maxOrd a' b'`{.Agda} を指す。
<!--/-->

```agda
  max-out : (a b m : S) (a' b' : ⟪ K ⟫) → a .fst ≡ ↑ a' → b .fst ≡ ↑ b'
          → MaxIs m a b → m .fst ≡ ↑ (maxOrd a' b')
```

<!--en-->
**Proof** The goal is an equation in `V♯`{.Agda}, and such equations are null propositions (`nullPath`{.Agda}). So `rec♯`{.Agda} eliminates the sheaf existential in `MaxIs`{.Agda} into the two cases, which the function `go`{.Agda} treats.
<!--zh-->
**证明** 目标是 `V♯`{.Agda} 中的等式，这类等式是零化命题 (`nullPath`{.Agda})。所以 `rec♯`{.Agda} 把 `MaxIs`{.Agda} 中的层化存在量化消去为两种情形，由函数 `go`{.Agda} 处理。
<!--ja-->
**証明** 目標は `V♯`{.Agda} の等式であり、そのような等式は零化命題である (`nullPath`{.Agda})。したがって `rec♯`{.Agda} は `MaxIs`{.Agda} の中の層化存在量化を二つの場合へ除去し、それを関数 `go`{.Agda} が処理する。
<!--/-->

```agda
  max-out a b m a' b' ea eb = rec♯ ((m .fst ≡ ↑ (maxOrd a' b')) , trunc _ _) (nullPath _ _) go
    where
    go : MaxIs₀ m a b → m .fst ≡ ↑ (maxOrd a' b')
```

<!--en-->
In the first case `a`{.Agda} belongs to `b`{.Agda} and `m`{.Agda} equals `b`{.Agda}. Transporting the membership along the namings shows that `a'`{.Agda} is below `b'`{.Agda}, so the external development says that `maxOrd a' b'`{.Agda} is `b'`{.Agda} (`O.max-lt`{.Agda}), and the chain of equations closes.
<!--zh-->
在第一种情形，`a`{.Agda} 属于 `b`{.Agda}，且 `m`{.Agda} 等于 `b`{.Agda}。沿命名传输这个成员关系，知 `a'`{.Agda} 低于 `b'`{.Agda}，所以外部的发展说 `maxOrd a' b'`{.Agda} 就是 `b'`{.Agda} (`O.max-lt`{.Agda})，等式链即告闭合。
<!--ja-->
第一の場合、`a`{.Agda} は `b`{.Agda} に属し、`m`{.Agda} は `b`{.Agda} に等しい。帰属を命名に沿って輸送すると `a'`{.Agda} が `b'`{.Agda} より下にあることがわかるので、外部の展開は `maxOrd a' b'`{.Agda} が `b'`{.Agda} であると述べ (`O.max-lt`{.Agda})、等式の連鎖が閉じる。
<!--/-->

```agda
    go (inl (a∈b , e)) = e ∙ eb ∙ cong ↑ (sym (O.max-lt a' b' (subst2 _∈ᵗ_ ea eb a∈b)))
```

<!--en-->
In the second case the membership of `a`{.Agda} in `b`{.Agda} is refuted and `m`{.Agda} equals `a`{.Agda}. The refutation transports to a refutation that `a'`{.Agda} is below `b'`{.Agda}, and the external development gives `maxOrd a' b'`{.Agda} as `a'`{.Agda} (`O.max-nlt`{.Agda}).
<!--zh-->
在第二种情形，`a`{.Agda} 属于 `b`{.Agda} 被否定，且 `m`{.Agda} 等于 `a`{.Agda}。这个否定传输为「`a'`{.Agda} 低于 `b'`{.Agda}」的否定，外部的发展给出 `maxOrd a' b'`{.Agda} 就是 `a'`{.Agda} (`O.max-nlt`{.Agda})。
<!--ja-->
第二の場合、`a`{.Agda} が `b`{.Agda} に属することは反駁され、`m`{.Agda} は `a`{.Agda} に等しい。この反駁は「`a'`{.Agda} が `b'`{.Agda} より下にある」ことの反駁へ輸送され、外部の展開は `maxOrd a' b'`{.Agda} が `a'`{.Agda} であることを与える (`O.max-nlt`{.Agda})。
<!--/-->

```agda
    go (inr (na , e))  = e ∙ ea ∙ cong ↑ (sym (O.max-nlt a' b'
      (λ h → na (subst2 _∈ᵗ_ (sym ea) (sym eb) h))))
```

<!--en-->
**Lemma** (`max-in`{.Agda}) Conversely, the elements named by two indices and by their maximum satisfy `MaxIs`{.Agda}.
<!--zh-->
**引理** (`max-in`{.Agda}) 反过来，由两个指标及其最大值所命名的元素满足 `MaxIs`{.Agda}。
<!--ja-->
**補題** (`max-in`{.Agda}) 逆に、二つの添字とその最大値が指す要素は `MaxIs`{.Agda} を満たす。
<!--/-->

```agda
  max-in : (a' b' : ⟪ K ⟫) → MaxIs (upK (maxOrd a' b')) (upK a') (upK b')
```

<!--en-->
**Proof** Whether `↑ a'`{.Agda} belongs to `↑ b'`{.Agda} is not decided, but this membership has a small copy (`∈-small`{.Agda}), and `byCasesˢ`{.Agda} splits on a proposition with a small copy whenever the goal is a null proposition. The goal is a sheaf existential, which is null by `null∥∥♯`{.Agda}. If the membership holds, the first alternative of `MaxIs₀`{.Agda} applies, and `O.max-lt`{.Agda} identifies the maximum. If it fails, the second alternative applies, and `O.max-nlt`{.Agda} identifies the maximum.
<!--zh-->
**证明** `↑ a'`{.Agda} 是否属于 `↑ b'`{.Agda} 并未判定，但这个成员关系有小副本 (`∈-small`{.Agda})，而只要目标是零化命题，`byCasesˢ`{.Agda} 就能对带小副本的命题作情形分析。这里的目标是层化存在量化，由 `null∥∥♯`{.Agda} 知它是零化命题。若成员关系成立，适用 `MaxIs₀`{.Agda} 的第一种选择，`O.max-lt`{.Agda} 确定最大值。若不成立，适用第二种选择，`O.max-nlt`{.Agda} 确定最大值。
<!--ja-->
**証明** `↑ a'`{.Agda} が `↑ b'`{.Agda} に属するかどうかは決定されないが、この帰属には小さな複製がある (`∈-small`{.Agda})。目標が零化命題であれば、`byCasesˢ`{.Agda} は小さな複製をもつ命題について場合分けできる。ここでの目標は層化存在量化であり、`null∥∥♯`{.Agda} によって零化命題である。帰属が成り立てば `MaxIs₀`{.Agda} の第一の選択肢が当てはまり、`O.max-lt`{.Agda} が最大値を定める。成り立たなければ第二の選択肢が当てはまり、`O.max-nlt`{.Agda} が最大値を定める。
<!--/-->

```agda
  max-in a' b' = byCasesˢ ((↑ a' ∈ ↑ b') .fst) (∈-small (↑ a') (↑ b'))
    ∥ MaxIs₀ (upK (maxOrd a' b')) (upK a') (upK b') ∥♯ₚ[ ℓ ] (null∥∥♯ _)
    (λ h → ∣ inl (h , cong ↑ (O.max-lt a' b' h)) ∣♯)
    (λ nh → ∣ inr (nh , cong ↑ (O.max-nlt a' b' nh)) ∣♯)
```

<!--en-->
**Definition** (`code`{.Agda}) The code of a pair of indices is the coded pair of the two sets they name. The comparison below relates the order `Lt`{.Agda} on codes to the order `_≺ₚ_`{.Agda} on pairs of indices.
<!--zh-->
**定义** (`code`{.Agda}) 指标有序对的编码，是它们所命名的两个集合的编码有序对。下面的比较把编码上的序 `Lt`{.Agda} 与指标有序对上的序 `_≺ₚ_`{.Agda} 联系起来。
<!--ja-->
**定義** (`code`{.Agda}) 添字の順序対の符号は、それらが指す二つの集合の符号化された順序対である。以下の比較は、符号の上の順序 `Lt`{.Agda} と添字の順序対の上の順序 `_≺ₚ_`{.Agda} を結びつける。
<!--/-->

```agda
  code : Pair → V♯
  code p = pr (↑ (p .fst)) (↑ (p .snd))
```

<!--en-->
**Lemma** (`lt→≺`{.Agda}) If `Lt`{.Agda} holds between the codes of two pairs of indices, then the pairs are related by `_≺ₚ_`{.Agda}, in the sense of a sheaf existential.
<!--zh-->
**引理** (`lt→≺`{.Agda}) 若两个指标有序对的编码之间满足 `Lt`{.Agda}，则这两个有序对满足 `_≺ₚ_`{.Agda}，处于层化存在量化之下。
<!--ja-->
**補題** (`lt→≺`{.Agda}) 二つの添字の順序対の符号の間に `Lt`{.Agda} が成り立つなら、その二つの順序対は `_≺ₚ_`{.Agda} で関係づけられる。ただし、それは層化存在量化の下でのことである。
<!--/-->

```agda
  lt→≺ : (p q : Pair) → Lt (code p) (code q) → ∥ p ≺ₚ q ∥♯[ ℓ ]
```

<!--en-->
**Proof** The goal is a null proposition, so `rec♯`{.Agda} opens the sheaf existential of `Lt`{.Agda}. The function `read`{.Agda} receives the six witnesses with their equations and comparisons.
<!--zh-->
**证明** 目标是零化命题，所以 `rec♯`{.Agda} 拆开 `Lt`{.Agda} 的层化存在量化。函数 `read`{.Agda} 接收六个见证及其等式与比较。
<!--ja-->
**証明** 目標は零化命題なので、`rec♯`{.Agda} が `Lt`{.Agda} の層化存在量化を開く。関数 `read`{.Agda} は六つの証人とその等式、比較を受け取る。
<!--/-->

```agda
  lt→≺ (a' , b') (c' , d') = rec♯ ∥ (a' , b') ≺ₚ (c' , d') ∥♯ₚ[ ℓ ] (null∥∥♯ _) read
    where
    read : LtWit (code (a' , b')) (code (c' , d')) → ∥ (a' , b') ≺ₚ (c' , d') ∥♯[ ℓ ]
```

<!--en-->
The order datum `OrdIs`{.Agda} is a sheaf existential as well, and the goal is still a null proposition, so a second `rec♯`{.Agda} opens it and hands the cases to the function `outer`{.Agda}.
<!--zh-->
顺序数据 `OrdIs`{.Agda} 也是层化存在量化，目标仍是零化命题，所以第二个 `rec♯`{.Agda} 拆开它，把各情形交给函数 `outer`{.Agda}。
<!--ja-->
順序のデータ `OrdIs`{.Agda} も層化存在量化であり、目標はなお零化命題なので、二つ目の `rec♯`{.Agda} がそれを開き、各場合を関数 `outer`{.Agda} に渡す。
<!--/-->

```agda
    read (a , b , c , d , m , n , (ep , eq' , hM , hN , hO)) =
      rec♯ ∥ (a' , b') ≺ₚ (c' , d') ∥♯ₚ[ ℓ ] (null∥∥♯ _) outer hO
      where
```

<!--en-->
The coding equations determine the witnesses. Since `p`{.Agda} is the code of `(a' , b')`{.Agda} and also the coded pair of `a`{.Agda} and `b`{.Agda}, the injectivity of the coded pair (`pr-inj`{.Agda}) shows that `a`{.Agda} and `b`{.Agda} name the indices `a'`{.Agda} and `b'`{.Agda}.
<!--zh-->
编码等式决定了各个见证。因为 `p`{.Agda} 既是 `(a' , b')`{.Agda} 的编码，又是 `a`{.Agda} 与 `b`{.Agda} 的编码有序对，编码有序对的单射性 (`pr-inj`{.Agda}) 说明 `a`{.Agda} 与 `b`{.Agda} 命名指标 `a'`{.Agda} 与 `b'`{.Agda}。
<!--ja-->
符号化の等式が証人を定める。`p`{.Agda} は `(a' , b')`{.Agda} の符号であり、同時に `a`{.Agda} と `b`{.Agda} の符号化された順序対でもあるので、符号化された順序対の単射性 (`pr-inj`{.Agda}) により、`a`{.Agda} と `b`{.Agda} は添字 `a'`{.Agda} と `b'`{.Agda} を指す。
<!--/-->

```agda
      ea : a .fst ≡ ↑ a'
      ea = sym (pr-inj ep .fst)
      eb : b .fst ≡ ↑ b'
      eb = sym (pr-inj ep .snd)
```

<!--en-->
The same argument for `q`{.Agda} shows that `c`{.Agda} and `d`{.Agda} name `c'`{.Agda} and `d'`{.Agda}.
<!--zh-->
对 `q`{.Agda} 作同样的论证，知 `c`{.Agda} 与 `d`{.Agda} 命名 `c'`{.Agda} 与 `d'`{.Agda}。
<!--ja-->
`q`{.Agda} についても同じ議論により、`c`{.Agda} と `d`{.Agda} は `c'`{.Agda} と `d'`{.Agda} を指す。
<!--/-->

```agda
      ec : c .fst ≡ ↑ c'
      ec = sym (pr-inj eq' .fst)
      ed : d .fst ≡ ↑ d'
      ed = sym (pr-inj eq' .snd)
```

<!--en-->
The maxima follow from `max-out`{.Agda}: `m`{.Agda} names the larger of `a'`{.Agda} and `b'`{.Agda}, and `n`{.Agda} names the larger of `c'`{.Agda} and `d'`{.Agda}. Now every ingredient of the internal comparison is expressed through indices.
<!--zh-->
最大值由 `max-out`{.Agda} 得出：`m`{.Agda} 命名 `a'`{.Agda} 与 `b'`{.Agda} 中较大者，`n`{.Agda} 命名 `c'`{.Agda} 与 `d'`{.Agda} 中较大者。至此内部比较的每个成分都已通过指标表达。
<!--ja-->
最大値は `max-out`{.Agda} から従う。`m`{.Agda} は `a'`{.Agda} と `b'`{.Agda} の大きい方を指し、`n`{.Agda} は `c'`{.Agda} と `d'`{.Agda} の大きい方を指す。これで内部の比較のすべての成分が添字で表された。
<!--/-->

```agda
      em : m .fst ≡ ↑ (maxOrd a' b')
      em = max-out a b m a' b' ea eb hM
      en : n .fst ≡ ↑ (maxOrd c' d')
      en = max-out c d n c' d' ec ed hN
```

<!--en-->
The function `inner`{.Agda} translates the lexicographic alternative. A membership between named sets is a comparison of the indices, by transport along the namings.
<!--zh-->
函数 `inner`{.Agda} 翻译字典序的选择。被命名的集合之间的成员关系，沿命名传输后就是指标的比较。
<!--ja-->
関数 `inner`{.Agda} は辞書式の選択肢を翻訳する。指される集合の間の帰属は、命名に沿って輸送すれば添字の比較である。
<!--/-->

```agda
      inner : (a .fst ∈ᵗ c .fst) ⊎ ((a .fst ≡ c .fst) × (b .fst ∈ᵗ d .fst))
            → (a' ≺₁ c') ⊎ ((a' ≡ c') × (b' ≺₁ d'))
```

<!--en-->
An equation of the named sets is an equation of the indices, because the naming of members of `K`{.Agda} is injective (`↪-inj`{.Agda}).
<!--zh-->
被命名的集合的等式就是指标的等式，因为 `K`{.Agda} 的成员的命名是单射 (`↪-inj`{.Agda})。
<!--ja-->
指される集合の等式は添字の等式である。`K`{.Agda} の要素の命名が単射だからである (`↪-inj`{.Agda})。
<!--/-->

```agda
      inner (inl h)       = inl (subst2 _∈ᵗ_ ea ec h)
      inner (inr (e , h)) =
        inr ( ↪-inj {v = K} (sym ea ∙ e ∙ ec)
            , subst2 _∈ᵗ_ eb ed h )
```

<!--en-->
The function `outer`{.Agda} does the same for the first stage of the comparison. If the maxima are related by membership, transport along `em`{.Agda} and `en`{.Agda} gives the first alternative of `_≺ₚ_`{.Agda}. If the maxima are equal, the equation of the named maxima becomes an equation of indices, and `inner`{.Agda} translates the sheaf existential of the lexicographic alternative under `map♯`{.Agda}.
<!--zh-->
函数 `outer`{.Agda} 对比较的第一阶段作同样的事。若两个最大值由成员关系联系，沿 `em`{.Agda} 与 `en`{.Agda} 传输就得到 `_≺ₚ_`{.Agda} 的第一种选择。若两个最大值相等，被命名的最大值的等式变成指标的等式，`inner`{.Agda} 则在 `map♯`{.Agda} 之下翻译字典序选择中的层化存在量化。
<!--ja-->
関数 `outer`{.Agda} は比較の第一段階について同じことを行う。最大値が帰属で結ばれていれば、`em`{.Agda} と `en`{.Agda} に沿った輸送が `_≺ₚ_`{.Agda} の第一の選択肢を与える。最大値が等しければ、指される最大値の等式が添字の等式になり、`inner`{.Agda} が辞書式の選択肢の中の層化存在量化を `map♯`{.Agda} の下で翻訳する。
<!--/-->

```agda
      outer : OrdIs₀ m n a b c d → ∥ (a' , b') ≺ₚ (c' , d') ∥♯[ ℓ ]
      outer (inl h)       = ∣ inl (subst2 _∈ᵗ_ em en h) ∣♯
      outer (inr (e , h)) = map♯ (λ w → inr (↪-inj {v = K} (sym em ∙ e ∙ en) , inner w)) h
```

<!--en-->
**Lemma** (`≺→lt`{.Agda}) Conversely, if two pairs of indices are related by `_≺ₚ_`{.Agda}, then `Lt`{.Agda} holds between their codes. No truncation is lost in this direction: the external order determines the witnesses.
<!--zh-->
**引理** (`≺→lt`{.Agda}) 反过来，若两个指标有序对满足 `_≺ₚ_`{.Agda}，则它们的编码之间满足 `Lt`{.Agda}。这个方向不损失截断信息：外部的序决定了见证。
<!--ja-->
**補題** (`≺→lt`{.Agda}) 逆に、二つの添字の順序対が `_≺ₚ_`{.Agda} で関係づけられるなら、それらの符号の間に `Lt`{.Agda} が成り立つ。この向きでは情報が失われない。外部の順序が証人を定める。
<!--/-->

```agda
  ≺→lt : (p q : Pair) → p ≺ₚ q → Lt (code p) (code q)
```

<!--en-->
**Proof** The six witnesses are the named coordinates and the named maxima. The two coding equations hold by `refl`{.Agda}, since the code is by definition the pair of the named sets. The maximum data come from `max-in`{.Agda}, and the order datum `ord k`{.Agda} is built from the given comparison.
<!--zh-->
**证明** 六个见证是被命名的坐标和被命名的最大值。两条编码等式由 `refl`{.Agda} 成立，因为编码按定义就是被命名集合的有序对。最大值数据来自 `max-in`{.Agda}，顺序数据 `ord k`{.Agda} 由给定的比较构造。
<!--ja-->
**証明** 六つの証人は、指される座標と指される最大値である。二つの符号化の等式は `refl`{.Agda} で成り立つ。符号が定義により、指される集合の対だからである。最大値のデータは `max-in`{.Agda} から来て、順序のデータ `ord k`{.Agda} は与えられた比較から作られる。
<!--/-->

```agda
  ≺→lt (a' , b') (c' , d') k =
    ∣ upK a' , upK b' , upK c' , upK d' , upK (maxOrd a' b') , upK (maxOrd c' d')
    , ( refl , refl , max-in a' b' , max-in c' d' , ord k ) ∣♯
    where
```

<!--en-->
The datum `ord`{.Agda} is read off the three alternatives of `_≺ₚ_`{.Agda}. A comparison of the maxima is passed as it is. An equation of the maxima is carried over to the named sets by `cong ↑`{.Agda}, and the second stage is either a comparison of the first coordinates or an equation of the first coordinates with a comparison of the second.
<!--zh-->
数据 `ord`{.Agda} 由 `_≺ₚ_`{.Agda} 的三种选择读出。最大值的比较原样传递。最大值的等式经 `cong ↑`{.Agda} 带到被命名的集合上，第二阶段或是第一坐标的比较，或是第一坐标的等式加上第二坐标的比较。
<!--ja-->
データ `ord`{.Agda} は `_≺ₚ_`{.Agda} の三つの選択肢から読み取られる。最大値の比較はそのまま渡される。最大値の等式は `cong ↑`{.Agda} で指される集合へ運ばれ、第二段階は第一座標の比較か、第一座標の等式と第二座標の比較のいずれかである。
<!--/-->

```agda
    ord : (a' , b') ≺ₚ (c' , d')
        → OrdIs (upK (maxOrd a' b')) (upK (maxOrd c' d')) (upK a') (upK b') (upK c') (upK d')
    ord (inl h)                 = ∣ inl h ∣♯
    ord (inr (e , inl h))       = ∣ inr (cong ↑ e , ∣ inl h ∣♯) ∣♯
    ord (inr (e , inr (f , h))) = ∣ inr (cong ↑ e , ∣ inr (cong ↑ f , h) ∣♯) ∣♯
```

<!--en-->
The last two facts compare pairs with the successor of a larger coordinate. They rest on a small lemma about indices. Let `x O.≤₁ y`{.Agda} mean that `y`{.Agda} is not below `x`{.Agda}. If `x O.≤₁ y`{.Agda} and `y`{.Agda} is below `z`{.Agda}, then `x`{.Agda} is below `z`{.Agda}. By trichotomy of indices, `x`{.Agda} is below `y`{.Agda}, equal to `y`{.Agda}, or above `y`{.Agda}. The first case composes the two comparisons, the second transports the second comparison, and the third contradicts the hypothesis. The goal is a null membership, so the sheaf existential of the trichotomy can be opened.
<!--zh-->
最后两个事实把有序对与较大坐标的后继相比较，它们依赖一个关于指标的小引理。以 `x O.≤₁ y`{.Agda} 表示 `y`{.Agda} 不低于 `x`{.Agda}。若 `x O.≤₁ y`{.Agda} 且 `y`{.Agda} 低于 `z`{.Agda}，则 `x`{.Agda} 低于 `z`{.Agda}。由指标的三分律，`x`{.Agda} 低于 `y`{.Agda}、等于 `y`{.Agda}，或高于 `y`{.Agda}。第一种情形复合两个比较，第二种情形传输第二个比较，第三种情形与假设矛盾。目标是零化的成员关系，所以可以拆开三分律中的层化存在量化。
<!--ja-->
最後の二つの事実は、順序対を大きい方の座標の後者と比べる。それらは添字についての小さな補題に基づく。`x O.≤₁ y`{.Agda} で「`y`{.Agda} が `x`{.Agda} より下にない」ことを表す。`x O.≤₁ y`{.Agda} かつ `y`{.Agda} が `z`{.Agda} より下にあるなら、`x`{.Agda} は `z`{.Agda} より下にある。添字の三分律により、`x`{.Agda} は `y`{.Agda} より下にあるか、`y`{.Agda} に等しいか、`y`{.Agda} より上にある。第一の場合は二つの比較を合成し、第二の場合は第二の比較を輸送し、第三の場合は仮定に反する。目標は零化命題である帰属なので、三分律の層化存在量化を開ける。
<!--/-->

```agda
  private
    ≤→≺ : (x y z : ⟪ K ⟫) → x O.≤₁ y → y ≺₁ z → x ≺₁ z
    ≤→≺ x y z nle h' = rec♯ ((↑ x ∈ ↑ z) .fst) ((↑ x ∈ ↑ z) .snd) go (O.tri₁ x y)
      where
```

<!--en-->
The case function `go`{.Agda} treats the three outcomes of the trichotomy.
<!--zh-->
情形函数 `go`{.Agda} 处理三分律的三种结果。
<!--ja-->
場合分けの関数 `go`{.Agda} が三分律の三つの結果を扱う。
<!--/-->

```agda
      go : TriW (x ≺₁ y) (x ≡ y) (y ≺₁ x) → x ≺₁ z
      go (lt h) = O.trans₁ x y z h h'
      go (eq e) = subst (_≺₁ z) (sym e) h'
      go (gt h) = ⊥₀-rec (nle h)
```

<!--en-->
The second small lemma is the version for the successor. If `x O.≤₁ y`{.Agda} and `y`{.Agda} equals `y'`{.Agda}, then `↑ x`{.Agda} is a member of the successor of `↑ y'`{.Agda}.
<!--zh-->
第二个小引理是后继的版本。若 `x O.≤₁ y`{.Agda} 且 `y`{.Agda} 等于 `y'`{.Agda}，则 `↑ x`{.Agda} 是 `↑ y'`{.Agda} 的后继的成员。
<!--ja-->
第二の小さな補題は後者についての版である。`x O.≤₁ y`{.Agda} かつ `y`{.Agda} が `y'`{.Agda} に等しいなら、`↑ x`{.Agda} は `↑ y'`{.Agda} の後者の要素である。
<!--/-->

```agda
    ≤→∈suc : (x y y' : ⟪ K ⟫) → x O.≤₁ y → y ≡ y' → ↑ x ∈ᵗ sucV (↑ y')
```

<!--en-->
The argument is the same case split, on the trichotomy of `x`{.Agda} and `y`{.Agda}, whose sheaf existential is opened because the goal is a null membership.
<!--zh-->
论证是同一个情形分析，对 `x`{.Agda} 与 `y`{.Agda} 的三分律进行，因为目标是零化的成员关系，所以可以拆开其中的层化存在量化。
<!--ja-->
議論は同じ場合分けで、`x`{.Agda} と `y`{.Agda} の三分律について行う。目標が零化命題である帰属なので、その層化存在量化を開ける。
<!--/-->

```agda
    ≤→∈suc x y y' nle e =
      rec♯ ((↑ x ∈ sucV (↑ y')) .fst) ((↑ x ∈ sucV (↑ y')) .snd) go (O.tri₁ x y)
      where
```

<!--en-->
If `x`{.Agda} is below `y`{.Agda}, then `↑ x`{.Agda} belongs to `↑ y'`{.Agda}, hence to its successor. If `x`{.Agda} equals `y`{.Agda}, then `↑ x`{.Agda} is `↑ y'`{.Agda}, which belongs to its own successor. The third case contradicts the hypothesis.
<!--zh-->
若 `x`{.Agda} 低于 `y`{.Agda}，则 `↑ x`{.Agda} 属于 `↑ y'`{.Agda}，从而属于它的后继。若 `x`{.Agda} 等于 `y`{.Agda}，则 `↑ x`{.Agda} 就是 `↑ y'`{.Agda}，它属于自己的后继。第三种情形与假设矛盾。
<!--ja-->
`x`{.Agda} が `y`{.Agda} より下にあれば、`↑ x`{.Agda} は `↑ y'`{.Agda} に属し、したがってその後者に属する。`x`{.Agda} が `y`{.Agda} に等しければ、`↑ x`{.Agda} は `↑ y'`{.Agda} であり、それは自分の後者に属する。第三の場合は仮定に反する。
<!--/-->

```agda
      go : TriW (x ≺₁ y) (x ≡ y) (y ≺₁ x) → ↑ x ∈ᵗ sucV (↑ y')
      go (lt h) = ∈sucV-inl (subst (x ≺₁_) e h)
      go (eq q) = subst (λ w → ↑ w ∈ᵗ sucV (↑ y')) (sym (q ∙ e)) (self∈sucV (↑ y'))
      go (gt h) = ⊥₀-rec (nle h)
```

<!--en-->
**Lemma** (`fst∈suc`{.Agda}) If the pair `r`{.Agda} is below the pair `p`{.Agda}, then the first coordinate of `r`{.Agda} is a member of the successor of the larger coordinate of `p`{.Agda}. This is what keeps the segments below a pair inside a fixed finite or smaller set.
<!--zh-->
**引理** (`fst∈suc`{.Agda}) 若有序对 `r`{.Agda} 低于有序对 `p`{.Agda}，则 `r`{.Agda} 的第一个坐标是 `p`{.Agda} 的较大坐标的后继的成员。正是这一点使一个有序对之下的各段保持在固定的有限集或更小的集合之内。
<!--ja-->
**補題** (`fst∈suc`{.Agda}) 順序対 `r`{.Agda} が順序対 `p`{.Agda} より下にあるなら、`r`{.Agda} の第一座標は `p`{.Agda} の大きい方の座標の後者の要素である。これが、順序対の下にある切片を固定された有限集合やより小さい集合の中にとどめる。
<!--/-->

```agda
  fst∈suc : (r p : Pair) → r ≺ₚ p
          → ↑ (r .fst) ∈ᵗ sucV (↑ (maxOrd (p .fst) (p .snd)))
```

<!--en-->
**Proof** If the maximum of `r`{.Agda} is below the maximum of `p`{.Agda}, the first coordinate of `r`{.Agda} is at most the maximum of `r`{.Agda} (`O.max-spec`{.Agda}), hence below the maximum of `p`{.Agda}, and so a member of its successor.
<!--zh-->
**证明** 若 `r`{.Agda} 的最大值低于 `p`{.Agda} 的最大值，则 `r`{.Agda} 的第一个坐标至多是 `r`{.Agda} 的最大值 (`O.max-spec`{.Agda})，所以低于 `p`{.Agda} 的最大值，从而是它的后继的成员。
<!--ja-->
**証明** `r`{.Agda} の最大値が `p`{.Agda} の最大値より下にあれば、`r`{.Agda} の第一座標は `r`{.Agda} の最大値以下であり (`O.max-spec`{.Agda})、したがって `p`{.Agda} の最大値より下にあり、その後者の要素である。
<!--/-->

```agda
  fst∈suc (a , b) (c , d) (inl h) =
    ∈sucV-inl (≤→≺ a (maxOrd a b) (maxOrd c d) (O.max-spec a b .fst) h)
```

<!--en-->
If the two maxima are equal, the first coordinate of `r`{.Agda} is at most this common maximum, which the second lemma turns into membership in its successor.
<!--zh-->
若两个最大值相等，则 `r`{.Agda} 的第一个坐标至多是这个共同的最大值，第二个小引理把这一点变成对它的后继的成员关系。
<!--ja-->
二つの最大値が等しければ、`r`{.Agda} の第一座標はこの共通の最大値以下であり、第二の小さな補題がこれを後者への帰属に変える。
<!--/-->

```agda
  fst∈suc (a , b) (c , d) (inr (e , _)) =
    ≤→∈suc a (maxOrd a b) (maxOrd c d) (O.max-spec a b .fst) e
```

<!--en-->
**Lemma** (`snd∈suc`{.Agda}) The same holds for the second coordinate of `r`{.Agda}, with the same proof: the second coordinate is also at most the maximum of `r`{.Agda}.
<!--zh-->
**引理** (`snd∈suc`{.Agda}) 对 `r`{.Agda} 的第二个坐标同样成立，证明相同：第二个坐标也至多是 `r`{.Agda} 的最大值。
<!--ja-->
**補題** (`snd∈suc`{.Agda}) `r`{.Agda} の第二座標についても同じことが成り立ち、証明も同じである。第二座標も `r`{.Agda} の最大値以下だからである。
<!--/-->

```agda
  snd∈suc : (r p : Pair) → r ≺ₚ p
          → ↑ (r .snd) ∈ᵗ sucV (↑ (maxOrd (p .fst) (p .snd)))
```

<!--en-->
**Proof** The two cases are those of `fst∈suc`{.Agda}: a strictly smaller maximum for the strict case, and an equal maximum for the other.
<!--zh-->
**证明** 两种情形与 `fst∈suc`{.Agda} 相同：最大值严格较小的情形，以及最大值相等的情形。
<!--ja-->
**証明** 二つの場合は `fst∈suc`{.Agda} と同じで、最大値が真に小さい場合と、最大値が等しい場合である。
<!--/-->

```agda
  snd∈suc (a , b) (c , d) (inl h) =
    ∈sucV-inl (≤→≺ b (maxOrd a b) (maxOrd c d) (O.max-spec a b .snd) h)
  snd∈suc (a , b) (c , d) (inr (e , _)) =
    ≤→∈suc b (maxOrd a b) (maxOrd c d) (O.max-spec a b .snd) e
```

</div>
</details>

<!--en-->
## Collapsing the Gödel order

The order `godel P`{.Agda} of the product is now an order of `L` that agrees with a well-founded, transitive and trichotomous external order. This section collapses it. The order-type construction of the earlier chapter takes a set and a relation on it, given as a set of pairs, and produces the Mostowski collapse of the indices, the order type as a set of `L`, and, once trichotomy is known, a coded injection of the original set into the order type. The module `Coll`{.Agda} supplies its hypotheses by transfer along a map that reads an index of the product as a pair of indices of `κ`{.Agda}.
<!--zh-->
## 塌缩 Gödel 序

乘积的序 `godel P`{.Agda} 现在是 `L` 的一条序，并与一条良基、传递且满足三分律的外部序一致。本节对它作塌缩。前面一章的序型构造接受一个集合和它上面的关系 (以有序对之集给出)，产生指标的 Mostowski 塌缩、作为 `L` 的集合的序型，并且在三分律已知时，产生原集合到序型的编码单射。模块 `Coll`{.Agda} 通过沿一个映射传递来提供它的各个假设，这个映射把乘积的一个指标读作 `κ`{.Agda} 的指标有序对。
<!--ja-->
## Gödel 順序の崩壊

積の順序 `godel P`{.Agda} は、いまや `L` の順序であり、整礎、推移的で三分律をみたす外部の順序と一致する。本節ではこれを崩壊させる。先の章の順序型の構成は、集合とその上の関係 (順序対の集合として与えられる) を受け取り、添字の Mostowski 崩壊と、`L` の集合としての順序型を作り、三分律がわかれば、元の集合から順序型への符号化された単射を与える。モジュール `Coll`{.Agda} は、積の添字を `κ`{.Agda} の添字の順序対として読む写像に沿って移すことで、その仮定を供給する。
<!--/-->

<!--en-->
`-- perf:` `wf`{.Agda}, `≺-trans`{.Agda} and `tri`{.Agda} are sealed: transparent, the well-founded proof was unfolded while solving path endpoints over `C.col`{.Agda}, and `seg`{.Agda} alone ran past 40 s; sealed, the whole module checks in 6.6 s.
<!--zh-->
`-- perf:` `wf`{.Agda}、`≺-trans`{.Agda} 与 `tri`{.Agda} 是封装的：若透明，求解 `C.col`{.Agda} 上的路径端点时会展开良基证明，仅 `seg`{.Agda} 就超过 40 秒；封装之后整个模块 6.6 秒即可检查完。
<!--ja-->
`-- perf:` `wf`{.Agda}、`≺-trans`{.Agda}、`tri`{.Agda} は封じてある。透明にしておくと、`C.col`{.Agda} 上のパスの端点を解く際に整礎性の証明が展開され、`seg`{.Agda} だけで 40 秒を超えた。封じると、モジュール全体が 6.6 秒で検査できる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Coll (κ : S) (oκ : IsOrd (κ .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We open `Order`{.Agda} at the ordinal. The set `P`{.Agda} is the product of `κ`{.Agda} with itself, and `R`{.Agda} is the Gödel order on it.
<!--zh-->
我们在这个序数处打开 `Order`{.Agda}。集合 `P`{.Agda} 是 `κ`{.Agda} 与自身的乘积，`R`{.Agda} 是其上的 Gödel 序。
<!--ja-->
`Order`{.Agda} をこの順序数で開く。集合 `P`{.Agda} は `κ`{.Agda} とそれ自身の積であり、`R`{.Agda} はその上の Gödel 順序である。
<!--/-->

```agda
  open Order κ oκ

  P : S
  P = prodL κ

  R : S
  R = godel P
```

<!--en-->
**Lemma** (`Rsub`{.Agda}) The order-type construction asks that the relation hold only between members of the set. For the Gödel order this is immediate from `godel-out`{.Agda}: whenever `y`{.Agda} is related to `x`{.Agda}, both are members of the product.
<!--zh-->
**引理** (`Rsub`{.Agda}) 序型构造要求关系只在集合的成员之间成立。对 Gödel 序，这由 `godel-out`{.Agda} 直接得到：只要 `y`{.Agda} 与 `x`{.Agda} 相关，两者都是乘积的成员。
<!--ja-->
**補題** (`Rsub`{.Agda}) 順序型の構成は、関係が集合の要素の間でだけ成り立つことを要求する。Gödel 順序では、これは `godel-out`{.Agda} からただちに従う。`y`{.Agda} が `x`{.Agda} と関係するなら、両者は積の要素である。
<!--/-->

```agda
  Rsub : (y x : S) → Holds R y x → (y .fst ∈ᵗ P .fst) × (x .fst ∈ᵗ P .fst)
  Rsub y x h = godel-out P y x h .fst , godel-out P y x h .snd .fst
```

<!--en-->
The module `OT`{.Agda} instantiates the order-type construction at `P`{.Agda} and `R`{.Agda}. The type `Dom`{.Agda} is the type of indices of the presentation of `P`{.Agda}, `↪`{.Agda} names the set an index presents, and `up`{.Agda} regards it as an element of `S`{.Agda}. The relation `_≺_`{.Agda} on indices holds when the coded pair of the two named sets belongs to `R`{.Agda}, with `≺-in`{.Agda} and `≺-out`{.Agda} translating between this and `Holds`{.Agda}. Its values are null propositions (`null≺`{.Agda}). The submodule `Conjuncts`{.Agda} is applied later, once the hypotheses are available.
<!--zh-->
模块 `OT`{.Agda} 在 `P`{.Agda} 与 `R`{.Agda} 处实例化序型构造。类型 `Dom`{.Agda} 是 `P`{.Agda} 的呈现的指标类型，`↪`{.Agda} 给出指标所呈现的集合，`up`{.Agda} 把它视为 `S`{.Agda} 的元素。指标上的关系 `_≺_`{.Agda} 在两个被命名集合的编码有序对属于 `R`{.Agda} 时成立，`≺-in`{.Agda} 与 `≺-out`{.Agda} 在这个关系与 `Holds`{.Agda} 之间转换。它的取值是零化命题 (`null≺`{.Agda})。子模块 `Conjuncts`{.Agda} 留待假设齐备之后应用。
<!--ja-->
モジュール `OT`{.Agda} は順序型の構成を `P`{.Agda} と `R`{.Agda} で具体化する。型 `Dom`{.Agda} は `P`{.Agda} の提示の添字の型であり、`↪`{.Agda} は添字が提示する集合を与え、`up`{.Agda} はそれを `S`{.Agda} の要素とみなす。添字の上の関係 `_≺_`{.Agda} は、指される二つの集合の符号化された順序対が `R`{.Agda} に属するときに成り立ち、`≺-in`{.Agda} と `≺-out`{.Agda} がこれと `Holds`{.Agda} の間を翻訳する。その値は零化命題である (`null≺`{.Agda})。部分モジュール `Conjuncts`{.Agda} は、仮定がそろってから適用する。
<!--/-->

```agda
  module OT = Code P R Rsub
    using (Dom; Dom≡; isProp≺; toDom; up; up-mem; up-toDom; ↪; _≺_; ≺-in; ≺-out; null≺; module Conjuncts)
```

<!--en-->
**Construction** (`φ`{.Agda}) An index of the product presents a member of the product, which by `prodL-fst`{.Agda} is the coded pair of the sets named by two indices of `κ`{.Agda}. The map `φ`{.Agda} returns these two indices, as a pair of indices.
<!--zh-->
**构造** (`φ`{.Agda}) 乘积的一个指标呈现乘积的一个成员，由 `prodL-fst`{.Agda}，它是 `κ`{.Agda} 的两个指标所命名的集合的编码有序对。映射 `φ`{.Agda} 把这两个指标作为指标有序对返回。
<!--ja-->
**構成** (`φ`{.Agda}) 積の添字は積の要素を提示し、`prodL-fst`{.Agda} により、それは `κ`{.Agda} の二つの添字が指す集合の符号化された順序対である。写像 `φ`{.Agda} はこの二つの添字を、添字の順序対として返す。
<!--/-->

```agda
  φ : OT.Dom → Pair
  φ m = prodL-fst κ (OT.up m) (OT.up-mem m) .fst
      , prodL-fst κ (OT.up m) (OT.up-mem m) .snd .fst
```

<!--en-->
**Lemma** (`φ-eq`{.Agda}) The set presented by an index is the code of its pair of indices. This equation links the internal and the external order, since `Lt`{.Agda} is stated on codes.
<!--zh-->
**引理** (`φ-eq`{.Agda}) 一个指标所呈现的集合，就是它的指标有序对的编码。这条等式把内部的序与外部的序联系起来，因为 `Lt`{.Agda} 是对编码陈述的。
<!--ja-->
**補題** (`φ-eq`{.Agda}) 添字が提示する集合は、その添字の順序対の符号である。`Lt`{.Agda} は符号について述べられるので、この等式が内部の順序と外部の順序を結びつける。
<!--/-->

```agda
  φ-eq : (m : OT.Dom) → OT.↪ m ≡ code (φ m)
  φ-eq m = prodL-fst κ (OT.up m) (OT.up-mem m) .snd .snd
```

<!--en-->
**Lemma** (`φ-inj`{.Agda}) The map `φ`{.Agda} is injective. If two indices have the same pair of indices, they present the same set by `φ-eq`{.Agda}, and the presentation distinguishes indices by the sets they present (`Dom≡`{.Agda}).
<!--zh-->
**引理** (`φ-inj`{.Agda}) 映射 `φ`{.Agda} 是单射。若两个指标有相同的指标有序对，由 `φ-eq`{.Agda} 它们呈现相同的集合，而呈现按所呈现的集合区分指标 (`Dom≡`{.Agda})。
<!--ja-->
**補題** (`φ-inj`{.Agda}) 写像 `φ`{.Agda} は単射である。二つの添字が同じ添字の順序対をもつなら、`φ-eq`{.Agda} によりそれらは同じ集合を提示し、提示は提示する集合によって添字を区別する (`Dom≡`{.Agda})。
<!--/-->

```agda
  φ-inj : (m n : OT.Dom) → φ m ≡ φ n → m ≡ n
  φ-inj m n e = OT.Dom≡ (φ-eq m ∙ cong code e ∙ sym (φ-eq n))
```

<!--en-->
**Lemma** (`≺-fwd`{.Agda}) If `m ≺ n`{.Agda}, then `φ m`{.Agda} is below `φ n`{.Agda} in the external order, under a sheaf existential. The membership of the coded pair in `R`{.Agda} gives `Lt`{.Agda} between the named sets by `godel-out`{.Agda}, the equation `φ-eq`{.Agda} turns these sets into the codes of `φ m`{.Agda} and `φ n`{.Agda}, and `lt→≺`{.Agda} concludes.
<!--zh-->
**引理** (`≺-fwd`{.Agda}) 若 `m ≺ n`{.Agda}，则在层化存在量化之下，`φ m`{.Agda} 在外部的序中低于 `φ n`{.Agda}。编码有序对属于 `R`{.Agda}，由 `godel-out`{.Agda} 给出被命名集合之间的 `Lt`{.Agda}，等式 `φ-eq`{.Agda} 把这些集合变成 `φ m`{.Agda} 与 `φ n`{.Agda} 的编码，再由 `lt→≺`{.Agda} 得出结论。
<!--ja-->
**補題** (`≺-fwd`{.Agda}) `m ≺ n`{.Agda} なら、層化存在量化の下で、`φ m`{.Agda} は外部の順序で `φ n`{.Agda} より下にある。符号化された順序対が `R`{.Agda} に属することから、`godel-out`{.Agda} が指される集合の間の `Lt`{.Agda} を与え、等式 `φ-eq`{.Agda} がこれらの集合を `φ m`{.Agda} と `φ n`{.Agda} の符号にし、`lt→≺`{.Agda} が結論を与える。
<!--/-->

```agda
  ≺-fwd : (m n : OT.Dom) → m OT.≺ n → ∥ φ m ≺ₚ φ n ∥♯[ ℓ ]
  ≺-fwd m n k = lt→≺ (φ m) (φ n)
    (subst2 Lt (φ-eq m) (φ-eq n) (godel-out P (OT.up m) (OT.up n) (OT.≺-out m n k) .snd .snd))
```

<!--en-->
**Lemma** (`≺-bwd`{.Agda}) Conversely, if `φ m`{.Agda} is below `φ n`{.Agda}, then `m ≺ n`{.Agda}. The comparison `≺→lt`{.Agda} gives `Lt`{.Agda} between the codes, `godel-in`{.Agda} puts the coded pair into `R`{.Agda}, and `≺-in`{.Agda} reads this as the relation on indices.
<!--zh-->
**引理** (`≺-bwd`{.Agda}) 反过来，若 `φ m`{.Agda} 低于 `φ n`{.Agda}，则 `m ≺ n`{.Agda}。比较 `≺→lt`{.Agda} 给出编码之间的 `Lt`{.Agda}，`godel-in`{.Agda} 把编码有序对放入 `R`{.Agda}，`≺-in`{.Agda} 再把它读作指标上的关系。
<!--ja-->
**補題** (`≺-bwd`{.Agda}) 逆に、`φ m`{.Agda} が `φ n`{.Agda} より下にあるなら、`m ≺ n`{.Agda} である。`≺→lt`{.Agda} が符号の間の `Lt`{.Agda} を与え、`godel-in`{.Agda} が符号化された順序対を `R`{.Agda} に入れ、`≺-in`{.Agda} がこれを添字の上の関係として読む。
<!--/-->

```agda
  ≺-bwd : (m n : OT.Dom) → φ m ≺ₚ φ n → m OT.≺ n
  ≺-bwd m n k = OT.≺-in m n
    (godel-in P (OT.up m) (OT.up n) (OT.up-mem m) (OT.up-mem n)
      (subst2 Lt (sym (φ-eq m)) (sym (φ-eq n)) (≺→lt (φ m) (φ n) k)))
```

<!--en-->
**Lemma** (`bwd♯`{.Agda}) The backward direction also holds when the external comparison is only asserted under a sheaf existential. The goal `m ≺ n`{.Agda} is a null proposition, being a membership, so `rec♯`{.Agda} opens the hypothesis and applies `≺-bwd`{.Agda} to the comparison it contains.
<!--zh-->
**引理** (`bwd♯`{.Agda}) 当外部的比较只在层化存在量化之下被断言时，反方向也成立。目标 `m ≺ n`{.Agda} 是成员关系，因而是零化命题，所以 `rec♯`{.Agda} 拆开假设，对其中的比较应用 `≺-bwd`{.Agda}。
<!--ja-->
**補題** (`bwd♯`{.Agda}) 外部の比較が層化存在量化の下で主張されているだけの場合にも、逆向きは成り立つ。目標 `m ≺ n`{.Agda} は帰属なので零化命題であり、`rec♯`{.Agda} が仮定を開き、中にある比較に `≺-bwd`{.Agda} を適用する。
<!--/-->

```agda
  bwd♯ : (m n : OT.Dom) → ∥ φ m ≺ₚ φ n ∥♯[ ℓ ] → m OT.≺ n
  bwd♯ m n t = OT.≺-in m n
    (rec♯ ((pr (OT.↪ m) (OT.↪ n) ∈ R .fst) .fst) ((pr (OT.↪ m) (OT.↪ n) ∈ R .fst) .snd)
      (λ k → OT.≺-out m n (≺-bwd m n k)) t)
```

<!--en-->
The relation `_≺_`{.Agda} is now related to the external order in both directions, and with it we obtain the three properties that the collapse needs. We first collect the sheafified accessibility of `_≺_`{.Agda} in the module `WD`{.Agda}.
<!--zh-->
关系 `_≺_`{.Agda} 现在在两个方向上都与外部的序相联系，有了它就能得到塌缩所需的三条性质。我们先在模块 `WD`{.Agda} 中收集 `_≺_`{.Agda} 的层化可及性。
<!--ja-->
関係 `_≺_`{.Agda} は両方向で外部の順序に結びついたので、これを使って崩壊に必要な三つの性質が得られる。まず `_≺_`{.Agda} の層化された到達可能性を、モジュール `WD`{.Agda} に集める。
<!--/-->

```agda
  private module WD = Sheafified OT._≺_ ℓ
```

<!--en-->
**Lemma** (`wf`{.Agda}) The relation `_≺_`{.Agda} is well-founded in the sense of sheafified accessibility. We pull back the well-foundedness of the external Gödel order `SQ.wf≺`{.Agda} along `φ`{.Agda}: we induct on a pair `t`{.Agda} of indices, proving that every index `n`{.Agda} with `φ n ≡ t`{.Agda} is accessible. The lemma is `opaque`{.Agda}.
<!--zh-->
**引理** (`wf`{.Agda}) 关系 `_≺_`{.Agda} 在层化可及性的意义下是良基的。我们沿 `φ`{.Agda} 拉回外部 Gödel 序的良基性 `SQ.wf≺`{.Agda}：对指标有序对 `t`{.Agda} 归纳，证明满足 `φ n ≡ t`{.Agda} 的每个指标 `n`{.Agda} 都是可及的。该引理是 `opaque`{.Agda} 的。
<!--ja-->
**補題** (`wf`{.Agda}) 関係 `_≺_`{.Agda} は、層化された到達可能性の意味で整礎である。外部の Gödel 順序の整礎性 `SQ.wf≺`{.Agda} を `φ`{.Agda} に沿って引き戻す。添字の順序対 `t`{.Agda} についての帰納法で、`φ n ≡ t`{.Agda} をみたすすべての添字 `n`{.Agda} が到達可能であることを示す。この補題は `opaque`{.Agda} である。
<!--/-->

```agda
  opaque
    wf : WD.WellFounded♯
    wf m = Sheafified.induction _≺ₚ_ ℓ (SQ.wf≺ K oκ) Z nZ step (φ m) m refl
```

<!--en-->
**Proof** The statement `Z t`{.Agda} says that every index `n`{.Agda} with `φ n ≡ t`{.Agda} is accessible. It is a proposition, since accessibility evidence is.
<!--zh-->
**证明** 陈述 `Z t`{.Agda} 说，满足 `φ n ≡ t`{.Agda} 的每个指标 `n`{.Agda} 都是可及的。它是命题，因为可及性证据是命题。
<!--ja-->
**証明** 主張 `Z t`{.Agda} は、`φ n ≡ t`{.Agda} をみたすすべての添字 `n`{.Agda} が到達可能であることを述べる。到達可能性の証拠が命題なので、これは命題である。
<!--/-->

```agda
      where
      Z : Pair → hProp (ℓ-suc ℓ)
      Z t = ((n : OT.Dom) → φ n ≡ t → WD.Acc♯ n) , isPropΠ λ _ → isPropΠ λ _ → WD.isPropAcc♯
```

<!--en-->
The statement is also null (`nZ`{.Agda}), because accessibility is null (`WD.nullAcc♯`{.Agda}). That is what induction along sheafified accessibility asks of the family.
<!--zh-->
这个陈述还是零化命题 (`nZ`{.Agda})，因为可及性是零化命题 (`WD.nullAcc♯`{.Agda})。这正是沿层化可及性归纳对这个族的要求。
<!--ja-->
この主張は零化命題でもある (`nZ`{.Agda})。到達可能性が零化命題だからである (`WD.nullAcc♯`{.Agda})。層化された到達可能性に沿った帰納法がこの族に求めるのはこれである。
<!--/-->

```agda
      nZ : (t : Pair) → isNull ℓ (Z t)
      nZ t P' d g n e = WD.nullAcc♯ n P' d λ p → g p n e
```

<!--en-->
In the induction step, let `n`{.Agda} be an index with `φ n ≡ t`{.Agda}. Every index `n'`{.Agda} below `n`{.Agda} has `φ n'`{.Agda} below `t`{.Agda}, but `≺-fwd`{.Agda} gives this only under a sheaf existential. That suffices, because the goal, accessibility of `n'`{.Agda}, is null. The induction hypothesis at `φ n'`{.Agda} then applies.
<!--zh-->
在归纳步骤中，设 `n`{.Agda} 是满足 `φ n ≡ t`{.Agda} 的指标。`n`{.Agda} 之下的每个指标 `n'`{.Agda} 都使 `φ n'`{.Agda} 低于 `t`{.Agda}，但 `≺-fwd`{.Agda} 只在层化存在量化之下给出这一点。这就够了，因为目标，即 `n'`{.Agda} 的可及性，是零化命题。随后可以应用 `φ n'`{.Agda} 处的归纳假设。
<!--ja-->
帰納段階では、`φ n ≡ t`{.Agda} をみたす添字 `n`{.Agda} をとる。`n`{.Agda} より下のどの添字 `n'`{.Agda} についても `φ n'`{.Agda} は `t`{.Agda} より下にあるが、`≺-fwd`{.Agda} がこれを与えるのは層化存在量化の下でだけである。目標である `n'`{.Agda} の到達可能性は零化命題なので、それで足りる。そのうえで `φ n'`{.Agda} での帰納法の仮定が使える。
<!--/-->

```agda
      step : (t : Pair) → ((s : Pair) → s ≺ₚ t → ⟨ Z s ⟩) → ⟨ Z t ⟩
      step t ih n e = WD.acc λ n' k → rec♯ (WD.Acc♯ n' , WD.isPropAcc♯) (WD.nullAcc♯ n')
        (λ k' → ih (φ n') (subst (φ n' ≺ₚ_) e k') n' refl) (≺-fwd n' n k)
```

<!--en-->
**Lemma** (`≺-trans`{.Agda}) The relation is transitive. Given `a ≺ b`{.Agda} and `b ≺ c`{.Agda}, the forward transfer gives the two external comparisons, the external order composes them (`SQ.trans≺`{.Agda}), and `bwd♯`{.Agda} brings the result back. The lemma is `opaque`{.Agda}.
<!--zh-->
**引理** (`≺-trans`{.Agda}) 这个关系是传递的。给定 `a ≺ b`{.Agda} 与 `b ≺ c`{.Agda}，前向传递给出两个外部比较，外部的序把它们复合 (`SQ.trans≺`{.Agda})，`bwd♯`{.Agda} 把结果带回来。该引理是 `opaque`{.Agda} 的。
<!--ja-->
**補題** (`≺-trans`{.Agda}) この関係は推移的である。`a ≺ b`{.Agda} と `b ≺ c`{.Agda} が与えられると、前向きの移送が二つの外部の比較を与え、外部の順序がそれらを合成し (`SQ.trans≺`{.Agda})、`bwd♯`{.Agda} が結果を戻す。この補題は `opaque`{.Agda} である。
<!--/-->

```agda
  opaque
    ≺-trans : {a b c : OT.Dom} → a OT.≺ b → b OT.≺ c → a OT.≺ c
```

<!--en-->
**Proof** The forward transfer turns the two internal steps into two external comparisons under sheaf existentials. The goal `∥ φ a ≺ₚ φ c ∥♯[ ℓ ]`{.Agda} is null, so `rec♯`{.Agda} opens the first and `map♯`{.Agda} acts on the second.
<!--zh-->
**证明** 前向传递把两个内部步骤变成层化存在量化之下的两个外部比较。目标 `∥ φ a ≺ₚ φ c ∥♯[ ℓ ]`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 拆开第一个，`map♯`{.Agda} 作用于第二个。
<!--ja-->
**証明** 前向きの移送は、二つの内部の段階を、層化存在量化の下にある二つの外部の比較に変える。目標 `∥ φ a ≺ₚ φ c ∥♯[ ℓ ]`{.Agda} は零化命題なので、`rec♯`{.Agda} が最初のものを開き、`map♯`{.Agda} が二番目に作用する。
<!--/-->

```agda
    ≺-trans {a} {b} {c} k k' = bwd♯ a c
      (rec♯ ∥ φ a ≺ₚ φ c ∥♯ₚ[ ℓ ] (null∥∥♯ _)
        (λ x → map♯ (λ y → SQ.trans≺ K oκ (φ a) (φ b) (φ c) x y) (≺-fwd b c k'))
        (≺-fwd a b k))
```

<!--en-->
**Lemma** (`tri`{.Agda}) Any two indices are comparable, under a sheaf existential. The external order compares the two pairs of indices (`SQ.tri≺`{.Agda}), and `map♯`{.Agda} translates the outcome under the sheaf existential.
<!--zh-->
**引理** (`tri`{.Agda}) 任意两个指标都可比较，处于层化存在量化之下。外部的序比较这两个指标有序对 (`SQ.tri≺`{.Agda})，`map♯`{.Agda} 在层化存在量化之下翻译比较的结果。
<!--ja-->
**補題** (`tri`{.Agda}) 任意の二つの添字は、層化存在量化の下で比較可能である。外部の順序が二つの添字の順序対を比べ (`SQ.tri≺`{.Agda})、`map♯`{.Agda} が結果を層化存在量化の下で翻訳する。
<!--/-->

```agda
    tri : (a b : OT.Dom) → ∥ (a OT.≺ b) ⊎ ((a ≡ b) ⊎ (b OT.≺ a)) ∥♯[ ℓ ]
    tri a b = map♯ go (SQ.tri≺ K oκ (φ a) (φ b))
      where
```

<!--en-->
**Proof** The function `go`{.Agda} translates the three outcomes. A strict comparison transfers back by `≺-bwd`{.Agda}, and an equation of pairs of indices is an equation of indices by `φ-inj`{.Agda}.
<!--zh-->
**证明** 函数 `go`{.Agda} 翻译三种结果。严格的比较由 `≺-bwd`{.Agda} 传回，指标有序对的等式由 `φ-inj`{.Agda} 成为指标的等式。
<!--ja-->
**証明** 関数 `go`{.Agda} が三つの結果を翻訳する。真の比較は `≺-bwd`{.Agda} で戻され、添字の順序対の等式は `φ-inj`{.Agda} によって添字の等式になる。
<!--/-->

```agda
      go : TriW (φ a ≺ₚ φ b) (φ a ≡ φ b) (φ b ≺ₚ φ a)
         → (a OT.≺ b) ⊎ ((a ≡ b) ⊎ (b OT.≺ a))
      go (lt h) = inl (≺-bwd a b h)
      go (eq e) = inr (inl (φ-inj a b e))
      go (gt h) = inr (inr (≺-bwd b a h))
```

<!--en-->
**Construction** (`C`{.Agda} `I`{.Agda})

- `C`{.Agda} Well-foundedness and transitivity give the Mostowski collapse of the indices. The function `col`{.Agda} sends an index to the set of the collapse values of its predecessors, every collapse value is an ordinal (`col-ord`{.Agda}), and `col-out`{.Agda} returns, under a sheaf existential, a predecessor for each member of a collapse value. The module also gives the order type `otL`{.Agda}, the set of all collapse values, and the graph `colTable`{.Agda} of the collapse.
- `I`{.Agda} Trichotomy makes the collapse injective (`col-inj`{.Agda}) and the graph a coded injection `code`{.Agda}. The submodule `Inverse`{.Agda} reverses this injection on the segments below an index, as used later.
<!--zh-->
**构造** (`C`{.Agda} `I`{.Agda})

- `C`{.Agda} 良基性与传递性给出指标的 Mostowski 塌缩。函数 `col`{.Agda} 把一个指标送到其各前驱的塌缩值所构成的集合，每个塌缩值都是序数 (`col-ord`{.Agda})，而 `col-out`{.Agda} 对塌缩值的每个成员，在层化存在量化之下返回一个前驱。该模块还给出序型 `otL`{.Agda}，即全部塌缩值之集，以及塌缩的图 `colTable`{.Agda}。
- `I`{.Agda} 三分律使塌缩成为单射 (`col-inj`{.Agda})，并使图成为编码单射 `code`{.Agda}。子模块 `Inverse`{.Agda} 在一个指标之下的各段上反转这个单射，后面会用到。
<!--ja-->
**構成** (`C`{.Agda} `I`{.Agda})

- `C`{.Agda} 整礎性と推移性が添字の Mostowski 崩壊を与える。関数 `col`{.Agda} は添字を、その前者たちの崩壊値の集合に送る。すべての崩壊値は順序数であり (`col-ord`{.Agda})、`col-out`{.Agda} は崩壊値の各要素に対して、層化存在量化の下で前者を返す。このモジュールは、すべての崩壊値の集合である順序型 `otL`{.Agda} と、崩壊のグラフ `colTable`{.Agda} も与える。
- `I`{.Agda} 三分律が崩壊を単射にし (`col-inj`{.Agda})、グラフを符号化された単射 `code`{.Agda} にする。部分モジュール `Inverse`{.Agda} は、この単射を添字より下の切片の上で逆向きにし、後で使われる。
<!--/-->

```agda
  module C = OT.Conjuncts wf ≺-trans
    using (module Inj; col; col-ord; col-out; colTable; colTable-in; colTable-pair; colʟ; otL; otL-out)
  module I = C.Inj tri using (code; col-inj; module Inverse)
```

<!--en-->
**Lemma** (`injL-ot`{.Agda}) The product injects into its order type. The coded injection is the graph of the collapse, under the introduction of the sheaf existential.
<!--zh-->
**引理** (`injL-ot`{.Agda}) 乘积注入它的序型。这个编码单射就是塌缩的图，置于层化存在量化的引入之下。
<!--ja-->
**補題** (`injL-ot`{.Agda}) 積はその順序型へ注入される。符号化された単射は崩壊のグラフであり、層化存在量化の導入の下に置かれる。
<!--/-->

```agda
  injL-ot : InjL P C.otL
  injL-ot = ∣ C.colTable , I.code ∣♯
```

</div>
</details>

<!--en-->
## Counting tools

To compare the order type with `κ`{.Agda} we need two kinds of facts about injections. One is an external reading: a coded injection, which lives in `L`, yields an actual injective function between presentations, which we can compose and apply. The other is the exclusion of finite targets: an infinite ordinal does not inject into a finite one. This section proves both, together with the inclusion of presentations that connects them.
<!--zh-->
## 计数工具

要把序型与 `κ`{.Agda} 比较，需要两类关于单射的事实。一类是外部的读法：位于 `L` 中的编码单射，给出呈现之间实际的单射函数，我们可以复合并应用它。另一类是对有限目标的排除：无穷序数不能注入有限序数。本节证明这两类事实，以及把它们连接起来的呈现之间的包含。
<!--ja-->
## 数え上げの道具

順序型を `κ`{.Agda} と比べるには、単射についての二種類の事実が要る。一つは外部からの読みである。`L` の中にある符号化された単射から、提示の間の実際の単射関数が得られ、それを合成したり適用したりできる。もう一つは有限の行き先の排除であり、無限順序数は有限順序数へ注入されない。本節はこの二つと、それらを結ぶ提示の間の包含を証明する。
<!--/-->

<!--en-->
**Lemma** (`incl`{.Agda}) If every member of `a`{.Agda} is a member of `b`{.Agda}, then the presentation of `a`{.Agda} injects into that of `b`{.Agda}. The injection is a pair of a function and a proof of injectivity.
<!--zh-->
**引理** (`incl`{.Agda}) 若 `a`{.Agda} 的每个成员都是 `b`{.Agda} 的成员，则 `a`{.Agda} 的呈现注入 `b`{.Agda} 的呈现。这个单射是一个函数和一条单射性证明构成的序对。
<!--ja-->
**補題** (`incl`{.Agda}) `a`{.Agda} のどの要素も `b`{.Agda} の要素なら、`a`{.Agda} の提示は `b`{.Agda} の提示へ注入される。この単射は、関数と単射性の証明の対である。
<!--/-->

```agda
incl : (a b : V♯) → ((z : V♯) → z ∈ᵗ a → z ∈ᵗ b) → ⟪ a ⟫ ↪ ⟪ b ⟫
incl a b sub = ι , ι-inj
  where
```

<!--en-->
**Proof** An index `m`{.Agda} of `a`{.Agda} names a member of `a`{.Agda}, hence of `b`{.Agda}, and a member of `b`{.Agda} is named by an index (`∈-asFiber`{.Agda}). This index is `ι m`{.Agda}.
<!--zh-->
**证明** `a`{.Agda} 的指标 `m`{.Agda} 命名 `a`{.Agda} 的一个成员，从而命名 `b`{.Agda} 的一个成员，而 `b`{.Agda} 的成员由某个指标命名 (`∈-asFiber`{.Agda})。这个指标就是 `ι m`{.Agda}。
<!--ja-->
**証明** `a`{.Agda} の添字 `m`{.Agda} は `a`{.Agda} の要素を指し、したがって `b`{.Agda} の要素を指し、`b`{.Agda} の要素は添字で指される (`∈-asFiber`{.Agda})。この添字が `ι m`{.Agda} である。
<!--/-->

```agda
  ι : ⟪ a ⟫ → ⟪ b ⟫
  ι m = ∈-asFiber {v = b} (sub (⟪ a ⟫↪ m) (member a m)) .fst
```

<!--en-->
If `ι m`{.Agda} and `ι n`{.Agda} agree, they name the same member of `b`{.Agda}. By the naming equations, the sets named by `m`{.Agda} and `n`{.Agda} are equal, and the naming of `a`{.Agda} is injective (`↪-inj`{.Agda}).
<!--zh-->
若 `ι m`{.Agda} 与 `ι n`{.Agda} 相等，它们命名 `b`{.Agda} 的同一个成员。由命名等式，`m`{.Agda} 与 `n`{.Agda} 所命名的集合相等，而 `a`{.Agda} 的命名是单射 (`↪-inj`{.Agda})。
<!--ja-->
`ι m`{.Agda} と `ι n`{.Agda} が一致すれば、それらは `b`{.Agda} の同じ要素を指す。命名の等式により `m`{.Agda} と `n`{.Agda} が指す集合は等しく、`a`{.Agda} の命名は単射である (`↪-inj`{.Agda})。
<!--/-->

```agda
  ι-inj : (m n : ⟪ a ⟫) → ι m ≡ ι n → m ≡ n
  ι-inj m n e = ↪-inj {v = a}
    (sym (∈-asFiber {v = b} (sub (⟪ a ⟫↪ m) (member a m)) .snd)
     ∙ cong ⟪ b ⟫↪ e
     ∙ ∈-asFiber {v = b} (sub (⟪ a ⟫↪ n) (member a n)) .snd)
```

<!--en-->
**Lemma** (`coded→ambient`{.Agda}) A graph `F`{.Agda} satisfying the four conditions of `InjCode F a b`{.Agda} gives an injection between the presentations of the underlying sets of `a`{.Agda} and `b`{.Agda}. The module `Small`{.Agda} of the chapter on coded injections reads the function off the graph, using single-valuedness and the domain, and carries injectivity over. The lemma is `opaque`{.Agda}.
<!--zh-->
**引理** (`coded→ambient`{.Agda}) 满足 `InjCode F a b`{.Agda} 的四个条件的图 `F`{.Agda}，给出 `a`{.Agda} 与 `b`{.Agda} 的底层集合的呈现之间的单射。关于编码单射的那一章中的模块 `Small`{.Agda} 利用单值性和定义域从图中读出函数，并带过单射性。该引理是 `opaque`{.Agda} 的。
<!--ja-->
**補題** (`coded→ambient`{.Agda}) `InjCode F a b`{.Agda} の四つの条件をみたすグラフ `F`{.Agda} は、`a`{.Agda} と `b`{.Agda} の基礎となる集合の提示の間の単射を与える。符号化された単射を扱った章のモジュール `Small`{.Agda} が、一価性と定義域を使ってグラフから関数を読み取り、単射性を引き継ぐ。この補題は `opaque`{.Agda} である。
<!--/-->

```agda
opaque
  coded→ambient : (a b : S) → Σ[ F ∶ S ] InjCode F a b → ⟪ a .fst ⟫ ↪ ⟪ b .fst ⟫
  coded→ambient a b (F , sv , dm , ij , ran) = Sm.small , Sm.small-inj
    where module Sm = Small F a b sv dm ij ran
```

<!--en-->
**Lemma** (`ω⊆`{.Agda}) An ordinal `a`{.Agda} that is not a member of `ω`{.Agda} contains every member of `ω`{.Agda}.
<!--zh-->
**引理** (`ω⊆`{.Agda}) 不属于 `ω`{.Agda} 的序数 `a`{.Agda} 包含 `ω`{.Agda} 的每个成员。
<!--ja-->
**補題** (`ω⊆`{.Agda}) `ω`{.Agda} に属さない順序数 `a`{.Agda} は、`ω`{.Agda} のすべての要素を含む。
<!--/-->

```agda
ω⊆ : (a : V♯) → IsOrd a → (a ∈ᵗ ω → ⊥₀)
   → (z : V♯) → z ∈ᵗ ω → z ∈ᵗ a
```

<!--en-->
**Proof** The membership of `z`{.Agda} in `a`{.Agda} is a null proposition, so the trichotomy of the ordinals `a`{.Agda} and `ω`{.Agda}, a sheaf existential, can be opened.
<!--zh-->
**证明** `z`{.Agda} 属于 `a`{.Agda} 是零化命题，所以可以拆开序数 `a`{.Agda} 与 `ω`{.Agda} 的三分律，它是一个层化存在量化。
<!--ja-->
**証明** `z`{.Agda} が `a`{.Agda} に属することは零化命題なので、順序数 `a`{.Agda} と `ω`{.Agda} の三分律、すなわち層化存在量化を開ける。
<!--/-->

```agda
ω⊆ a oa a∉ω z z∈ω = rec♯ ((z ∈ a) .fst) ((z ∈ a) .snd) go (ord-tri a oa ω ω-ord)
  where
  go : (a ∈ᵗ ω) ⊎ ((a ≡ ω) ⊎ (ω ∈ᵗ a)) → z ∈ᵗ a
```

<!--en-->
If `a`{.Agda} belonged to `ω`{.Agda}, that would contradict the hypothesis. If `a`{.Agda} equals `ω`{.Agda}, the membership of `z`{.Agda} in `ω`{.Agda} transports. If `ω`{.Agda} belongs to `a`{.Agda}, the transitivity of the ordinal `a`{.Agda} carries `z`{.Agda}, a member of `ω`{.Agda}, into `a`{.Agda}.
<!--zh-->
若 `a`{.Agda} 属于 `ω`{.Agda}，则与假设矛盾。若 `a`{.Agda} 等于 `ω`{.Agda}，`z`{.Agda} 属于 `ω`{.Agda} 的成员关系可以传输。若 `ω`{.Agda} 属于 `a`{.Agda}，序数 `a`{.Agda} 的传递性把 `ω`{.Agda} 的成员 `z`{.Agda} 带入 `a`{.Agda}。
<!--ja-->
`a`{.Agda} が `ω`{.Agda} に属すれば仮定に反する。`a`{.Agda} が `ω`{.Agda} に等しければ、`z`{.Agda} が `ω`{.Agda} に属することが輸送される。`ω`{.Agda} が `a`{.Agda} に属すれば、順序数 `a`{.Agda} の推移性が `ω`{.Agda} の要素 `z`{.Agda} を `a`{.Agda} に運ぶ。
<!--/-->

```agda
  go (inl h)         = ⊥₀-rec (a∉ω h)
  go (inr (inl e))   = subst (z ∈ᵗ_) (sym e) z∈ω
  go (inr (inr ω∈a)) = oa .fst z∈ω ω∈a
```

<!--en-->
**Lemma** (`no-fin`{.Agda}) No infinite ordinal `a`{.Agda} has a coded injection into a finite ordinal `b`{.Agda}. Both are elements of `S`{.Agda}, `a`{.Agda} is not a member of `ω`{.Agda}, and `b`{.Agda} is. A member of `ω`{.Agda} is already an ordinal, so no separate ordinality of `b`{.Agda} is assumed.
<!--zh-->
**引理** (`no-fin`{.Agda}) 无穷序数 `a`{.Agda} 没有到有限序数 `b`{.Agda} 的编码单射。两者都是 `S`{.Agda} 的元素，`a`{.Agda} 不属于 `ω`{.Agda}，而 `b`{.Agda} 属于 `ω`{.Agda}。`ω`{.Agda} 的成员本身就是序数，所以不另外假设 `b`{.Agda} 的序数性。
<!--ja-->
**補題** (`no-fin`{.Agda}) 無限順序数 `a`{.Agda} から有限順序数 `b`{.Agda} への符号化された単射は存在しない。どちらも `S`{.Agda} の要素であり、`a`{.Agda} は `ω`{.Agda} に属さず、`b`{.Agda} は `ω`{.Agda} に属する。`ω`{.Agda} の要素はそれ自体順序数なので、`b`{.Agda} の順序数性は別に仮定しない。
<!--/-->

```agda
no-fin : (a b : S) → IsOrd (a .fst) → (a .fst ∈ᵗ ω → ⊥₀)
       → b .fst ∈ᵗ ω → InjL a b → ⊥₀
```

<!--en-->
**Proof** The statement `InjL a b`{.Agda} is a sheaf existential and the goal is the empty type, so `absurd♯`{.Agda} reduces the claim to a refutation for each graph `c`{.Agda}. For a given graph, the diagonal `λ x → (h c x , h c x)`{.Agda} maps `ω`{.Agda} into the square of the finite ordinal `b`{.Agda}, and `finite-excl-ω`{.Agda} excludes such an injection.
<!--zh-->
**证明** 陈述 `InjL a b`{.Agda} 是层化存在量化，而目标是空类型，所以 `absurd♯`{.Agda} 把断言化归为对每张图 `c`{.Agda} 的反驳。对给定的图，对角映射 `λ x → (h c x , h c x)`{.Agda} 把 `ω`{.Agda} 映入有限序数 `b`{.Agda} 的平方，而 `finite-excl-ω`{.Agda} 排除这样的单射。
<!--ja-->
**証明** 主張 `InjL a b`{.Agda} は層化存在量化であり、目標は空型なので、`absurd♯`{.Agda} は主張を各グラフ `c`{.Agda} に対する反駁へ帰着させる。与えられたグラフについて、対角写像 `λ x → (h c x , h c x)`{.Agda} は `ω`{.Agda} を有限順序数 `b`{.Agda} の平方へ写し、`finite-excl-ω`{.Agda} がそのような単射を排除する。
<!--/-->

```agda
no-fin a b oa a∉ω b∈ω = absurd♯ (λ c →
  finite-excl-ω (b .fst) b∈ω (λ x → h c x , h c x)
```

<!--en-->
It remains to see that the diagonal is injective. This follows from the injectivity of `h c`{.Agda}, which is the composition of the inclusion of `ω`{.Agda} into `a`{.Agda}, defined below, with the external reading of the graph, `coded→ambient`{.Agda}.
<!--zh-->
还需要说明对角映射是单射。这由 `h c`{.Agda} 的单射性得出，`h c`{.Agda} 是下面定义的 `ω`{.Agda} 到 `a`{.Agda} 的包含与图的外部读法 `coded→ambient`{.Agda} 的复合。
<!--ja-->
対角写像が単射であることを確かめる必要がある。これは `h c`{.Agda} の単射性から従う。`h c`{.Agda} は、下で定義する `ω`{.Agda} から `a`{.Agda} への包含と、グラフの外部からの読み `coded→ambient`{.Agda} の合成である。
<!--/-->

```agda
    (λ x y e → ι .snd x y
       (coded→ambient a b c .snd (ι .fst x) (ι .fst y) (cong (λ p → p .fst) e))))
  where
```

<!--en-->
The inclusion `ι`{.Agda} of `ω`{.Agda} into `a`{.Agda} comes from `incl`{.Agda} and `ω⊆`{.Agda}.
<!--zh-->
`ω`{.Agda} 到 `a`{.Agda} 的包含 `ι`{.Agda} 来自 `incl`{.Agda} 与 `ω⊆`{.Agda}。
<!--ja-->
`ω`{.Agda} から `a`{.Agda} への包含 `ι`{.Agda} は `incl`{.Agda} と `ω⊆`{.Agda} から得られる。
<!--/-->

```agda
  ι : ⟪ ω ⟫ ↪ ⟪ a .fst ⟫
  ι = incl ω (a .fst) (ω⊆ (a .fst) oa a∉ω)
```

<!--en-->
The function `h`{.Agda} applies the external reading of the graph after the inclusion.
<!--zh-->
函数 `h`{.Agda} 在包含之后应用图的外部读法。
<!--ja-->
関数 `h`{.Agda} は、包含の後でグラフの外部からの読みを適用する。
<!--/-->

```agda
  h : Σ[ F ∶ S ] InjCode F a b → ⟪ ω ⟫ → ⟪ b .fst ⟫
  h c x = coded→ambient a b c .fst (ι .fst x)
```

<!--en-->
## Products of injections

The induction below applies the square law at a cardinal `μ`{.Agda} that is equinumerous with a smaller infinite ordinal `γ`{.Agda}, and must carry the result back to `γ`{.Agda}. A coded injection of sets therefore has to induce a coded injection of their products. The map acts coordinatewise: the pair of `x`{.Agda} and `y`{.Agda} goes to the pair of their values. The module `ProdMap`{.Agda} builds it as a definable map, to which the replacement principle of the earlier chapter applies. This is where the sealed decomposition `decomp`{.Agda} is needed, to read the coordinates of a member of the product.
<!--zh-->
## 单射的乘积

下面的归纳在基数 `μ`{.Agda} 处应用平方律，`μ`{.Agda} 与某个更小的无穷序数 `γ`{.Agda} 等势，并且要把结果带回 `γ`{.Agda}。因此，集合之间的编码单射必须诱导它们的乘积之间的编码单射。这个映射逐坐标作用：`x`{.Agda} 与 `y`{.Agda} 的有序对送到它们的像的有序对。模块 `ProdMap`{.Agda} 把它构造为可定义映射，前面一章的替换原理适用于它。读出乘积的元素的坐标时，要用到前面封装的分解 `decomp`{.Agda}。
<!--ja-->
## 単射の積

以下の帰納法は、基数 `μ`{.Agda} で平方律を適用する。`μ`{.Agda} はより小さい無限順序数 `γ`{.Agda} と対等であり、結果を `γ`{.Agda} へ戻さなければならない。そのために、集合の間の符号化された単射が、それらの積の間の符号化された単射を導く必要がある。写像は座標ごとに作用し、`x`{.Agda} と `y`{.Agda} の順序対は、それらの値の順序対へ行く。モジュール `ProdMap`{.Agda} はこれを定義可能な写像として構成し、先の章の置換の原理がそれに適用される。積の要素の座標を読み出すところで、先に封じた分解 `decomp`{.Agda} が必要になる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module ProdMap (a b F : S)
               (sv : ⟨ (F ∷ a ∷ []) ⊨̃ svAt zero ⟩♯)
               (dm : ⟨ (F ∷ a ∷ []) ⊨̃ domAt zero (suc zero) ⟩♯)
               (ij : ⟨ (F ∷ a ∷ []) ⊨̃ injAt zero ⟩♯)
               (ran : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst
                    → y .fst ∈ᵗ b .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module fixes a coded injection of `a`{.Agda} into `b`{.Agda}, given by its graph `F`{.Agda} and the four conditions of `InjCode`{.Agda}: single-valuedness `sv`{.Agda}, domain `dm`{.Agda}, injectivity `ij`{.Agda}, and the bound `ran`{.Agda} on the values. The extraction module reads the function from the graph: `toFun`{.Agda} gives the value at each member of `a`{.Agda}, `toFun-graph`{.Agda} says that the pair belongs to the graph, and `toFun-inj`{.Agda} carries injectivity over.
<!--zh-->
该模块固定一个 `a`{.Agda} 到 `b`{.Agda} 的编码单射，由它的图 `F`{.Agda} 和 `InjCode`{.Agda} 的四个条件给出：单值性 `sv`{.Agda}、定义域 `dm`{.Agda}、单射性 `ij`{.Agda}，以及取值的界 `ran`{.Agda}。提取模块从图中读出函数：`toFun`{.Agda} 给出 `a`{.Agda} 的每个成员处的值，`toFun-graph`{.Agda} 说明该有序对属于图，`toFun-inj`{.Agda} 带过单射性。
<!--ja-->
このモジュールは、`a`{.Agda} から `b`{.Agda} への符号化された単射を、グラフ `F`{.Agda} と `InjCode`{.Agda} の四つの条件で固定する。一価性 `sv`{.Agda}、定義域 `dm`{.Agda}、単射性 `ij`{.Agda}、値の上界 `ran`{.Agda} である。取り出しのモジュールはグラフから関数を読み取る。`toFun`{.Agda} は `a`{.Agda} の各要素での値を与え、`toFun-graph`{.Agda} はその順序対がグラフに属することを述べ、`toFun-inj`{.Agda} は単射性を引き継ぐ。
<!--/-->

```agda
  module E = Extract F a sv dm using (toFun; toFun-graph; toFun-inj)
```

<!--en-->
A member `p`{.Agda} of the product of `a`{.Agda} comes with a decomposition: two members `x`{.Agda} and `y`{.Agda} of `a`{.Agda} whose coded pair is `p`{.Agda}.
<!--zh-->
`a`{.Agda} 的乘积的成员 `p`{.Agda} 带有一个分解：`a`{.Agda} 的两个成员 `x`{.Agda} 与 `y`{.Agda}，它们的编码有序对是 `p`{.Agda}。
<!--ja-->
`a`{.Agda} の積の要素 `p`{.Agda} には分解が伴う。`a`{.Agda} の二つの要素 `x`{.Agda} と `y`{.Agda} で、その符号化された順序対が `p`{.Agda} になるものである。
<!--/-->

```agda
  Mem : S → Type (ℓ-suc ℓ)
  Mem p = p .fst ∈ᵗ (prodL a) .fst

  Comp : S → Type (ℓ-suc ℓ)
  Comp p = Σ[ x ∶ S ] Σ[ y ∶ S ]
             ((x .fst ∈ᵗ a .fst) × (y .fst ∈ᵗ a .fst) × (p .fst ≡ pr (x .fst) (y .fst)))
```

<!--en-->
**Lemma** (`comp`{.Agda}) Every member of the product has a decomposition. This is `decomp`{.Agda}, applied to the reading `prodL-out`{.Agda} of the membership.
<!--zh-->
**引理** (`comp`{.Agda}) 乘积的每个成员都有分解。这就是 `decomp`{.Agda}，作用于成员关系的读法 `prodL-out`{.Agda}。
<!--ja-->
**補題** (`comp`{.Agda}) 積のどの要素にも分解がある。これは `decomp`{.Agda} を、帰属の読み `prodL-out`{.Agda} に適用したものである。
<!--/-->

```agda
  comp : (p : S) → Mem p → Comp p
  comp p mp = decomp a (p .fst) (prodL-out a p mp)
```

<!--en-->
**Construction** (`val`{.Agda}) The value of the function at a member `x`{.Agda} of `a`{.Agda}. It is `opaque`{.Agda}, since later proofs need only its two properties.
<!--zh-->
**构造** (`val`{.Agda}) 函数在 `a`{.Agda} 的成员 `x`{.Agda} 处的值。它是 `opaque`{.Agda} 的，因为之后的证明只需要它的两条性质。
<!--ja-->
**構成** (`val`{.Agda}) 関数の `a`{.Agda} の要素 `x`{.Agda} での値。後の証明が必要とするのはその二つの性質だけなので、これは `opaque`{.Agda} である。
<!--/-->

```agda
  opaque
    val : (x : S) → x .fst ∈ᵗ a .fst → S
    val x mx = E.toFun (x , mx)
```

<!--en-->
**Lemma** (`val-graph`{.Agda}) The pair of `x`{.Agda} and its value belongs to the graph `F`{.Agda}. This is the record of the assignment, kept for every member of `a`{.Agda}.
<!--zh-->
**引理** (`val-graph`{.Agda}) `x`{.Agda} 与它的值所成的有序对属于图 `F`{.Agda}。这是赋值的记录，对 `a`{.Agda} 的每个成员都保留着。
<!--ja-->
**補題** (`val-graph`{.Agda}) `x`{.Agda} とその値の順序対はグラフ `F`{.Agda} に属する。これは対応づけの記録であり、`a`{.Agda} の各要素について保たれる。
<!--/-->

```agda
    val-graph : (x : S) (mx : x .fst ∈ᵗ a .fst)
              → pr (x .fst) ((val x mx) .fst) ∈ᵗ F .fst
    val-graph x mx = E.toFun-graph (x , mx)
```

<!--en-->
**Lemma** (`val-inj`{.Agda}) The values at two members of `a`{.Agda} are equal only if the members are. The injectivity `ij`{.Agda} of the graph transfers to the function.
<!--zh-->
**引理** (`val-inj`{.Agda}) 只有当 `a`{.Agda} 的两个成员相等时，函数在它们处的值才相等。图的单射性 `ij`{.Agda} 转移到函数上。
<!--ja-->
**補題** (`val-inj`{.Agda}) `a`{.Agda} の二つの要素での値が等しいのは、要素が等しいときに限る。グラフの単射性 `ij`{.Agda} が関数へ移る。
<!--/-->

```agda
    val-inj : (x : S) (mx : x .fst ∈ᵗ a .fst) (x' : S) (mx' : x' .fst ∈ᵗ a .fst)
            → (val x mx) .fst ≡ (val x' mx') .fst → x .fst ≡ x' .fst
    val-inj x mx x' mx' = E.toFun-inj ij (x , mx) (x' , mx')
```

<!--en-->
**Construction** (`fn`{.Agda}) The function on the product applies the function coordinatewise. A member `p`{.Agda} is decomposed into `x`{.Agda} and `y`{.Agda}, and its image is the coded pair of the values at `x`{.Agda} and `y`{.Agda}, as an element of `S`{.Agda} (`prʟ`{.Agda}).
<!--zh-->
**构造** (`fn`{.Agda}) 乘积上的函数逐坐标地应用原函数。成员 `p`{.Agda} 分解为 `x`{.Agda} 与 `y`{.Agda}，它的像是 `x`{.Agda} 与 `y`{.Agda} 处的值的编码有序对，作为 `S`{.Agda} 的元素 (`prʟ`{.Agda})。
<!--ja-->
**構成** (`fn`{.Agda}) 積の上の関数は、元の関数を座標ごとに適用する。要素 `p`{.Agda} は `x`{.Agda} と `y`{.Agda} に分解され、その像は `x`{.Agda} と `y`{.Agda} での値の符号化された順序対であり、`S`{.Agda} の要素として与えられる (`prʟ`{.Agda})。
<!--/-->

```agda
  fn : (p : S) → Mem p → S
  fn p mp = prʟ (val (comp p mp .fst) (comp p mp .snd .snd .fst))
                (val (comp p mp .snd .fst) (comp p mp .snd .snd .snd .fst))
```

<!--en-->
**Lemma** (`into`{.Agda}) The image of a member of the product lies in the product of `b`{.Agda}. Both values belong to `b`{.Agda} by the bound `ran`{.Agda}, so `prodL-in`{.Agda} applies, after transport along the computation `prʟ-fst`{.Agda} of the coded pair.
<!--zh-->
**引理** (`into`{.Agda}) 乘积的成员的像落在 `b`{.Agda} 的乘积中。两个值由界 `ran`{.Agda} 属于 `b`{.Agda}，所以在沿编码有序对的计算 `prʟ-fst`{.Agda} 传输之后，`prodL-in`{.Agda} 适用。
<!--ja-->
**補題** (`into`{.Agda}) 積の要素の像は `b`{.Agda} の積の中にある。二つの値は上界 `ran`{.Agda} により `b`{.Agda} に属するので、符号化された順序対の計算 `prʟ-fst`{.Agda} に沿った輸送の後で、`prodL-in`{.Agda} が適用できる。
<!--/-->

```agda
  into : (p : S) (mp : Mem p) → (fn p mp) .fst ∈ᵗ (prodL b) .fst
  into p mp =
    subst (_∈ᵗ (prodL b) .fst) (sym (prʟ-fst (val x mx) (val y my)))
      (prodL-in b (val x mx) (val y my)
        (ran x (val x mx) (val-graph x mx)) (ran y (val y my) (val-graph y my)))
```

<!--en-->
The coordinates and their memberships are named once, so the statements below can refer to them.
<!--zh-->
坐标及其成员关系只命名一次，下面的陈述可以引用它们。
<!--ja-->
座標とその帰属は一度だけ名づけられ、以下の主張はそれらを参照できる。
<!--/-->

```agda
    where
    x = comp p mp .fst
    y = comp p mp .snd .fst
    mx = comp p mp .snd .snd .fst
    my = comp p mp .snd .snd .snd .fst
```

<!--en-->
**Definition** (`Chain`{.Agda}) The type `Chain q p x y x' y'`{.Agda} collects what must hold for `q`{.Agda} to be the image of `p`{.Agda}. The set `p`{.Agda} is the coded pair of `x`{.Agda} and `y`{.Agda}, the set `q`{.Agda} is that of `x'`{.Agda} and `y'`{.Agda}, and the graph `F`{.Agda} contains the pair of `x`{.Agda} and `x'`{.Agda} and the pair of `y`{.Agda} and `y'`{.Agda}.
<!--zh-->
**定义** (`Chain`{.Agda}) 类型 `Chain q p x y x' y'`{.Agda} 汇集了「`q`{.Agda} 是 `p`{.Agda} 的像」所需成立的条件。集合 `p`{.Agda} 是 `x`{.Agda} 与 `y`{.Agda} 的编码有序对，集合 `q`{.Agda} 是 `x'`{.Agda} 与 `y'`{.Agda} 的编码有序对，图 `F`{.Agda} 含有 `x`{.Agda} 与 `x'`{.Agda} 的有序对以及 `y`{.Agda} 与 `y'`{.Agda} 的有序对。
<!--ja-->
**定義** (`Chain`{.Agda}) 型 `Chain q p x y x' y'`{.Agda} は、`q`{.Agda} が `p`{.Agda} の像であるために成り立つべきことを集める。集合 `p`{.Agda} は `x`{.Agda} と `y`{.Agda} の符号化された順序対、集合 `q`{.Agda} は `x'`{.Agda} と `y'`{.Agda} のそれであり、グラフ `F`{.Agda} は `x`{.Agda} と `x'`{.Agda} の順序対、および `y`{.Agda} と `y'`{.Agda} の順序対を含む。
<!--/-->

```agda
  Chain : S → S → S → S → S → S → Type (ℓ-suc ℓ)
  Chain q p x y x' y' =
      (p .fst ≡ pr (x .fst) (y .fst)) × (q .fst ≡ pr (x' .fst) (y' .fst))
    × (pr (x .fst) (x' .fst) ∈ᵗ F .fst) × (pr (y .fst) (y' .fst) ∈ᵗ F .fst)
```

<!--en-->
**Construction** (`mapFo`{.Agda}) The graph of the product map is a formula of the object language in two positions, the image `q`{.Agda} and the argument `p`{.Agda}. It quantifies the four coordinates existentially, and states `Chain`{.Agda} by atoms. The definition is `opaque`{.Agda}.
<!--zh-->
**构造** (`mapFo`{.Agda}) 乘积映射的图是对象语言中含两个位置的公式，位置是像 `q`{.Agda} 与自变元 `p`{.Agda}。它对四个坐标作存在量化，并用原子公式陈述 `Chain`{.Agda}。该定义是 `opaque`{.Agda} 的。
<!--ja-->
**構成** (`mapFo`{.Agda}) 積の写像のグラフは、像 `q`{.Agda} と引数 `p`{.Agda} の二つの位置をもつ対象言語の論理式である。四つの座標を存在量化し、`Chain`{.Agda} を原子論理式で述べる。この定義は `opaque`{.Agda} である。
<!--/-->

```agda
  opaque
    mapFo : Formula S 2
```

<!--en-->
The first two atoms are pair atoms: `p`{.Agda} is the coded pair of the coordinates `x`{.Agda} and `y`{.Agda}, and `q`{.Agda} is that of `x'`{.Agda} and `y'`{.Agda}.
<!--zh-->
前两个原子公式是对原子：`p`{.Agda} 是坐标 `x`{.Agda} 与 `y`{.Agda} 的编码有序对，`q`{.Agda} 是 `x'`{.Agda} 与 `y'`{.Agda} 的编码有序对。
<!--ja-->
最初の二つの原子論理式は対原子である。`p`{.Agda} は座標 `x`{.Agda} と `y`{.Agda} の符号化された順序対であり、`q`{.Agda} は `x'`{.Agda} と `y'`{.Agda} のそれである。
<!--/-->

```agda
    mapFo = ∃̇ (∃̇ (∃̇ (∃̇ (
          prAtL i5 i3 i2
       ∧̇ (prAtL i4 i1 i0
```

<!--en-->
The last two atoms are applications of the graph: the pair of `x`{.Agda} and `x'`{.Agda} belongs to `F`{.Agda}, and so does the pair of `y`{.Agda} and `y'`{.Agda}.
<!--zh-->
最后两个原子公式是图的应用：`x`{.Agda} 与 `x'`{.Agda} 的有序对属于 `F`{.Agda}，`y`{.Agda} 与 `y'`{.Agda} 的有序对也属于 `F`{.Agda}。
<!--ja-->
最後の二つの原子論理式はグラフの適用である。`x`{.Agda} と `x'`{.Agda} の順序対が `F`{.Agda} に属し、`y`{.Agda} と `y'`{.Agda} の順序対も `F`{.Agda} に属する。
<!--/-->

```agda
       ∧̇ (appC F i3 i1
       ∧̇ appC F i2 i0))))))
```

<!--en-->
The environment that holds the four witnesses puts the newest first, followed by `q`{.Agda} and `p`{.Agda}, so the positions of the atoms match the numbering `i0`{.Agda} to `i5`{.Agda}.
<!--zh-->
保存四个见证的环境把最新的放在最前，其后是 `q`{.Agda} 与 `p`{.Agda}，所以各原子公式的位置与编号 `i0`{.Agda} 到 `i5`{.Agda} 一致。
<!--ja-->
四つの証人を保持する環境は最も新しいものを先頭に置き、その後に `q`{.Agda} と `p`{.Agda} が続くので、各原子論理式の位置は番号 `i0`{.Agda} から `i5`{.Agda} と一致する。
<!--/-->

```agda
    private
      env₄ : S → S → S → S → S → S → Vec S 6
      env₄ q p x y x' y' = y' ∷ x' ∷ y ∷ x ∷ q ∷ p ∷ []
```

<!--en-->
**Lemma** (`at1`{.Agda}) Satisfaction of the first atom is the equation that `p`{.Agda} is the coded pair of `x`{.Agda} and `y`{.Agda}. This is the adequacy `prAtL-adequate`{.Agda} of the pair atom.
<!--zh-->
**引理** (`at1`{.Agda}) 第一个原子公式的满足关系，就是「`p`{.Agda} 是 `x`{.Agda} 与 `y`{.Agda} 的编码有序对」这条等式。这是对原子的充分性 `prAtL-adequate`{.Agda}。
<!--ja-->
**補題** (`at1`{.Agda}) 最初の原子論理式の充足は、「`p`{.Agda} が `x`{.Agda} と `y`{.Agda} の符号化された順序対である」という等式である。これは対原子の妥当性 `prAtL-adequate`{.Agda} である。
<!--/-->

```agda
      at1 : (q p x y x' y' : S)
          → ⟨ env₄ q p x y x' y' ⊨̃ prAtL i5 i3 i2 ⟩♯ ≡ (p .fst ≡ pr (x .fst) (y .fst))
      at1 q p x y x' y' = cong ⟨_⟩♯ (prAtL-adequate i5 i3 i2 (env₄ q p x y x' y'))
```

<!--en-->
**Lemma** (`at2`{.Agda}) The second atom is the same statement for `q`{.Agda}, `x'`{.Agda} and `y'`{.Agda}.
<!--zh-->
**引理** (`at2`{.Agda}) 第二个原子公式对 `q`{.Agda}、`x'`{.Agda} 与 `y'`{.Agda} 是同样的陈述。
<!--ja-->
**補題** (`at2`{.Agda}) 二番目の原子論理式は、`q`{.Agda}、`x'`{.Agda}、`y'`{.Agda} についての同じ主張である。
<!--/-->

```agda
      at2 : (q p x y x' y' : S)
          → ⟨ env₄ q p x y x' y' ⊨̃ prAtL i4 i1 i0 ⟩♯ ≡ (q .fst ≡ pr (x' .fst) (y' .fst))
      at2 q p x y x' y' = cong ⟨_⟩♯ (prAtL-adequate i4 i1 i0 (env₄ q p x y x' y'))
```

<!--en-->
**Lemma** (`at3`{.Agda}) The third atom is satisfied exactly when the pair of `x`{.Agda} and `x'`{.Agda} belongs to the graph `F`{.Agda}. This is the adequacy `appC-adequate`{.Agda} of the application atom.
<!--zh-->
**引理** (`at3`{.Agda}) 第三个原子公式被满足，恰当 `x`{.Agda} 与 `x'`{.Agda} 的有序对属于图 `F`{.Agda}。这是应用原子的充分性 `appC-adequate`{.Agda}。
<!--ja-->
**補題** (`at3`{.Agda}) 三番目の原子論理式が充足されるのは、`x`{.Agda} と `x'`{.Agda} の順序対がグラフ `F`{.Agda} に属するときに限る。これは適用原子の妥当性 `appC-adequate`{.Agda} である。
<!--/-->

```agda
      at3 : (q p x y x' y' : S)
          → ⟨ env₄ q p x y x' y' ⊨̃ appC F i3 i1 ⟩♯ ≡ (pr (x .fst) (x' .fst) ∈ᵗ F .fst)
      at3 q p x y x' y' = cong ⟨_⟩♯ (appC-adequate F i3 i1 (env₄ q p x y x' y'))
```

<!--en-->
**Lemma** (`at4`{.Agda}) The fourth atom does the same for `y`{.Agda} and `y'`{.Agda}. With these four equations, satisfaction of `mapFo`{.Agda} is interchangeable with the data of `Chain`{.Agda}.
<!--zh-->
**引理** (`at4`{.Agda}) 第四个原子公式对 `y`{.Agda} 与 `y'`{.Agda} 做同样的事。有了这四条等式，`mapFo`{.Agda} 的满足关系就可以与 `Chain`{.Agda} 的数据互换。
<!--ja-->
**補題** (`at4`{.Agda}) 四番目の原子論理式は `y`{.Agda} と `y'`{.Agda} について同じことを行う。この四つの等式により、`mapFo`{.Agda} の充足は `Chain`{.Agda} のデータと互換になる。
<!--/-->

```agda
      at4 : (q p x y x' y' : S)
          → ⟨ env₄ q p x y x' y' ⊨̃ appC F i2 i0 ⟩♯ ≡ (pr (y .fst) (y' .fst) ∈ᵗ F .fst)
      at4 q p x y x' y' = cong ⟨_⟩♯ (appC-adequate F i2 i0 (env₄ q p x y x' y'))
```

<!--en-->
**Lemma** (`mapFo-out`{.Agda}) If `mapFo`{.Agda} is satisfied by `q`{.Agda} and `p`{.Agda}, then a chain exists, under a sheaf existential. The sheaf existential of the conclusion is a null proposition, so `rec♯`{.Agda} opens the four quantifiers one after another.
<!--zh-->
**引理** (`mapFo-out`{.Agda}) 若 `q`{.Agda} 与 `p`{.Agda} 满足 `mapFo`{.Agda}，则在层化存在量化之下存在一条链。结论中的层化存在量化是零化命题，所以 `rec♯`{.Agda} 依次拆开四个量词。
<!--ja-->
**補題** (`mapFo-out`{.Agda}) `q`{.Agda} と `p`{.Agda} が `mapFo`{.Agda} を満たすなら、層化存在量化の下で鎖が存在する。結論の層化存在量化は零化命題なので、`rec♯`{.Agda} が四つの量化子を順に開く。
<!--/-->

```agda
    mapFo-out : (q p : S) → ⟨ (q ∷ p ∷ []) ⊨̃ mapFo ⟩♯
              → ∥ Σ[ x ∶ S ] Σ[ y ∶ S ] Σ[ x' ∶ S ] Σ[ y' ∶ S ] Chain q p x y x' y' ∥♯[ ℓ ]
```

<!--en-->
**Proof** The first three quantifiers are opened by `rec♯`{.Agda}, and the last by `map♯`{.Agda}, which also assembles the chain.
<!--zh-->
**证明** 前三个量词由 `rec♯`{.Agda} 拆开，最后一个由 `map♯`{.Agda} 拆开，后者同时装配出链。
<!--ja-->
**証明** 最初の三つの量化子は `rec♯`{.Agda} が開き、最後の一つは `map♯`{.Agda} が開いて、同時に鎖を組み立てる。
<!--/-->

```agda
    mapFo-out q p = rec♯ G (null∥∥♯ _) (λ { (x , hx) → rec♯ G (null∥∥♯ _) (λ { (y , hy) →
      rec♯ G (null∥∥♯ _) (λ { (x' , hx') → map♯ (λ { (y' , (h1 , (h2 , (h3 , h4)))) →
```

<!--en-->
Each of the four atoms is transported along its adequacy path, so that the chain records ordinary equations and memberships and not satisfaction judgments.
<!--zh-->
四个原子公式各自沿其充分性路径传输，这样链记录的是普通的等式与成员关系，而不是满足关系的判断。
<!--ja-->
四つの原子論理式は、それぞれの妥当性のパスに沿って輸送される。こうして鎖は、充足の判断ではなく、通常の等式と帰属を記録する。
<!--/-->

```agda
        x , y , x' , y'
        , ( transport (at1 q p x y x' y') h1 , transport (at2 q p x y x' y') h2
          , transport (at3 q p x y x' y') h3 , transport (at4 q p x y x' y') h4 ) })
        hx' }) hy }) hx })
```

<!--en-->
The local name `G`{.Agda} is the goal.
<!--zh-->
局部名称 `G`{.Agda} 是目标。
<!--ja-->
局部の名前 `G`{.Agda} は目標である。
<!--/-->

```agda
      where
      G : hProp (ℓ-suc ℓ)
      G = ∥ Σ[ x ∶ S ] Σ[ y ∶ S ] Σ[ x' ∶ S ] Σ[ y' ∶ S ] Chain q p x y x' y' ∥♯ₚ[ ℓ ]
```

<!--en-->
**Lemma** (`mapFo-in`{.Agda}) Conversely, a chain gives satisfaction of `mapFo`{.Agda}. The four witnesses re-enter the quantifiers by `∣_∣♯`{.Agda}.
<!--zh-->
**引理** (`mapFo-in`{.Agda}) 反过来，一条链给出 `mapFo`{.Agda} 的满足关系。四个见证经 `∣_∣♯`{.Agda} 重新进入量词。
<!--ja-->
**補題** (`mapFo-in`{.Agda}) 逆に、鎖は `mapFo`{.Agda} の充足を与える。四つの証人は `∣_∣♯`{.Agda} によって量化子に再び入る。
<!--/-->

```agda
    mapFo-in : (q p x y x' y' : S) → Chain q p x y x' y' → ⟨ (q ∷ p ∷ []) ⊨̃ mapFo ⟩♯
    mapFo-in q p x y x' y' (h1 , h2 , h3 , h4) =
      ∣ x , ∣ y , ∣ x' , ∣ y'
```

<!--en-->
**Proof** The four atoms are transported along the adequacy paths in the reverse direction, and the conjunction is assembled.
<!--zh-->
**证明** 四个原子公式沿充分性路径反向传输，并装配成合取。
<!--ja-->
**証明** 四つの原子論理式を妥当性のパスに沿って逆向きに輸送し、連言を組み立てる。
<!--/-->

```agda
      , ( transport (sym (at1 q p x y x' y')) h1
        , ( transport (sym (at2 q p x y x' y')) h2
        , ( transport (sym (at3 q p x y x' y')) h3
          , transport (sym (at4 q p x y x' y')) h4 ))) ∣♯ ∣♯ ∣♯ ∣♯
```

<!--en-->
**Lemma** (`only`{.Agda}) The graph determines the image: if `q`{.Agda} is related to `p`{.Agda} by `mapFo`{.Agda}, then `q`{.Agda} is `fn p mp`{.Agda}. The equation lives in an h-set and is null, so `rec♯`{.Agda} opens the chain given by `mapFo-out`{.Agda}.
<!--zh-->
**引理** (`only`{.Agda}) 图决定像：若 `q`{.Agda} 与 `p`{.Agda} 满足 `mapFo`{.Agda}，则 `q`{.Agda} 就是 `fn p mp`{.Agda}。这条等式处于 h-集合中，且是零化命题，所以 `rec♯`{.Agda} 拆开 `mapFo-out`{.Agda} 给出的链。
<!--ja-->
**補題** (`only`{.Agda}) グラフは像を定める。`q`{.Agda} が `p`{.Agda} と `mapFo`{.Agda} で関係づけられるなら、`q`{.Agda} は `fn p mp`{.Agda} である。この等式は h-集合の中にあり零化命題なので、`rec♯`{.Agda} は `mapFo-out`{.Agda} が与える鎖を開く。
<!--/-->

```agda
  only : (p : S) (mp : Mem p) (q : S) → ⟨ (q ∷ p ∷ []) ⊨̃ mapFo ⟩♯ → q ≡ fn p mp
  only p mp q h = rec♯ ((q ≡ fn p mp) , isSetS q (fn p mp)) (nullPathL q (fn p mp))
    step (mapFo-out q p h)
    where
```

<!--en-->
The decomposition of `p`{.Agda} is named once, so that the argument can refer to it.
<!--zh-->
`p`{.Agda} 的分解只命名一次，以便论证引用它。
<!--ja-->
`p`{.Agda} の分解は一度だけ名づけられ、議論はそれを参照できる。
<!--/-->

```agda
    x = comp p mp .fst
    y = comp p mp .snd .fst
    mx = comp p mp .snd .snd .fst
    my = comp p mp .snd .snd .snd .fst
    e = comp p mp .snd .snd .snd .snd
```

<!--en-->
**Proof** The chain describes `q`{.Agda} through its own coordinates `x₁`{.Agda}, `y₁`{.Agda}, `x₁'`{.Agda} and `y₁'`{.Agda}. The function `step`{.Agda} shows from such a chain that `q`{.Agda} is the image.
<!--zh-->
**证明** 链通过 `q`{.Agda} 自己的坐标 `x₁`{.Agda}、`y₁`{.Agda}、`x₁'`{.Agda} 与 `y₁'`{.Agda} 描述 `q`{.Agda}。函数 `step`{.Agda} 由这样的链证明 `q`{.Agda} 就是像。
<!--ja-->
**証明** 鎖は `q`{.Agda} を、自身の座標 `x₁`{.Agda}、`y₁`{.Agda}、`x₁'`{.Agda}、`y₁'`{.Agda} によって記述する。関数 `step`{.Agda} は、そのような鎖から `q`{.Agda} が像であることを示す。
<!--/-->

```agda
    step : Σ[ x₁ ∶ S ] Σ[ y₁ ∶ S ] Σ[ x₁' ∶ S ] Σ[ y₁' ∶ S ] Chain q p x₁ y₁ x₁' y₁'
         → q ≡ fn p mp
```

<!--en-->
Equality in `S`{.Agda} is equality of the underlying sets, since constructibility is a proposition (`Σ≡Prop`{.Agda}). The chain gives `q`{.Agda} as the coded pair of `x₁'`{.Agda} and `y₁'`{.Agda}, and the image is the coded pair of the two recorded values. So it suffices to identify the coordinates with the recorded values, which `ex`{.Agda} and `ey`{.Agda} do.
<!--zh-->
`S`{.Agda} 中的相等就是底层集合的相等，因为可构造性是命题 (`Σ≡Prop`{.Agda})。链把 `q`{.Agda} 给成 `x₁'`{.Agda} 与 `y₁'`{.Agda} 的编码有序对，而像是两个记录的值的编码有序对。所以只需把这些坐标与记录的值等同，这由 `ex`{.Agda} 与 `ey`{.Agda} 完成。
<!--ja-->
`S`{.Agda} での等しさは基礎となる集合の等しさである。構成可能性が命題だからである (`Σ≡Prop`{.Agda})。鎖は `q`{.Agda} を `x₁'`{.Agda} と `y₁'`{.Agda} の符号化された順序対として与え、像は二つの記録された値の符号化された順序対である。したがって、座標を記録された値と同一視すれば足り、それを `ex`{.Agda} と `ey`{.Agda} が行う。
<!--/-->

```agda
    step (x₁ , y₁ , x₁' , y₁' , (e₁ , e₂ , h3 , h4)) =
      Σ≡Prop (λ v → (isL v) .snd)
        (e₂ ∙ cong₂ pr ex ey ∙ sym (prʟ-fst (val x mx) (val y my)))
      where
```

<!--en-->
The coding equations of `p`{.Agda}, in the chain and in the fixed decomposition, identify `x₁`{.Agda} with `x`{.Agda} and `y₁`{.Agda} with `y`{.Agda}, by the injectivity of the coded pair.
<!--zh-->
链中和固定分解中关于 `p`{.Agda} 的编码等式，由编码有序对的单射性，使 `x₁`{.Agda} 与 `x`{.Agda}、`y₁`{.Agda} 与 `y`{.Agda} 等同。
<!--ja-->
鎖の中と固定した分解の中にある `p`{.Agda} の符号化の等式は、符号化された順序対の単射性により、`x₁`{.Agda} と `x`{.Agda}、`y₁`{.Agda} と `y`{.Agda} を同一視する。
<!--/-->

```agda
      x₁≡x : x₁ .fst ≡ x .fst
      x₁≡x = pr-inj (sym e₁ ∙ e) .fst
      y₁≡y : y₁ .fst ≡ y .fst
      y₁≡y = pr-inj (sym e₁ ∙ e) .snd
```

<!--en-->
Next, single-valuedness of the graph `F`{.Agda} (`svAt-out`{.Agda}) identifies `x₁'`{.Agda} with the recorded value at `x`{.Agda}: both are partners of `x`{.Agda} in the graph.
<!--zh-->
接着，图 `F`{.Agda} 的单值性 (`svAt-out`{.Agda}) 使 `x₁'`{.Agda} 与 `x`{.Agda} 处记录的值等同：两者都是 `x`{.Agda} 在图中的伙伴。
<!--ja-->
次に、グラフ `F`{.Agda} の一価性 (`svAt-out`{.Agda}) が `x₁'`{.Agda} と `x`{.Agda} での記録された値を同一視する。どちらもグラフの中での `x`{.Agda} の相手だからである。
<!--/-->

```agda
      ex : x₁' .fst ≡ (val x mx) .fst
      ex = svAt-out zero (F ∷ a ∷ []) sv x x₁' (val x mx)
             (subst (λ w → pr w (x₁' .fst) ∈ᵗ F .fst) x₁≡x h3) (val-graph x mx)
```

<!--en-->
The second coordinate is treated in the same way, which completes the identification of `q`{.Agda} with the image `fn p mp`{.Agda}.
<!--zh-->
第二个坐标的处理方式相同，这就完成了 `q`{.Agda} 与像 `fn p mp`{.Agda} 的等同。
<!--ja-->
第二座標も同じ方法で扱う。これで `q`{.Agda} と像 `fn p mp`{.Agda} の同一視が完成する。
<!--/-->

```agda
      ey : y₁' .fst ≡ (val y my) .fst
      ey = svAt-out zero (F ∷ a ∷ []) sv y y₁' (val y my)
             (subst (λ w → pr w (y₁' .fst) ∈ᵗ F .fst) y₁≡y h4) (val-graph y my)
```

<!--en-->
**Construction** (`M`{.Agda}) The data assemble into a definable map from the product of `a`{.Agda} to the product of `b`{.Agda}. Its function is `fn`{.Agda}, its landing in the codomain is `into`{.Agda}, and its graph is the formula `mapFo`{.Agda}.
<!--zh-->
**构造** (`M`{.Agda}) 这些数据装配成从 `a`{.Agda} 的乘积到 `b`{.Agda} 的乘积的可定义映射。它的函数是 `fn`{.Agda}，落入余域由 `into`{.Agda} 保证，它的图是公式 `mapFo`{.Agda}。
<!--ja-->
**構成** (`M`{.Agda}) これらのデータは、`a`{.Agda} の積から `b`{.Agda} の積への定義可能な写像にまとまる。その関数は `fn`{.Agda}、余域への着地は `into`{.Agda}、グラフは論理式 `mapFo`{.Agda} である。
<!--/-->

```agda
  M : DefinableMap
  M = record
    { dom = prodL a ; cod = prodL b ; fn = fn ; into = into ; graph = mapFo
```

<!--en-->
The field `defines`{.Agda} says that the image satisfies the graph. The chain for `p`{.Agda} and its image consists of the values of the two coordinates and the evidence assembled above.
<!--zh-->
字段 `defines`{.Agda} 说像满足图。关于 `p`{.Agda} 及其像的链，由两个坐标处的值和上面装配的证据构成。
<!--ja-->
フィールド `defines`{.Agda} は、像がグラフを満たすことを述べる。`p`{.Agda} とその像についての鎖は、二つの座標での値と、上で組み立てた証拠からなる。
<!--/-->

```agda
    ; defines = λ p mp →
        mapFo-in (fn p mp) p (comp p mp .fst) (comp p mp .snd .fst)
          (val (comp p mp .fst) (comp p mp .snd .snd .fst))
          (val (comp p mp .snd .fst) (comp p mp .snd .snd .snd .fst))
```

<!--en-->
The chain needs the decomposition equation of `p`{.Agda}, the computation `prʟ-fst`{.Agda} of the image, and the two records `val-graph`{.Agda}. The field `only`{.Agda} is the uniqueness proved above.
<!--zh-->
这条链需要 `p`{.Agda} 的分解等式、像的计算 `prʟ-fst`{.Agda}，以及两条记录 `val-graph`{.Agda}。字段 `only`{.Agda} 就是上面证明的唯一性。
<!--ja-->
この鎖には、`p`{.Agda} の分解の等式、像の計算 `prʟ-fst`{.Agda}、二つの記録 `val-graph`{.Agda} が必要である。フィールド `only`{.Agda} は上で証明した一意性である。
<!--/-->

```agda
          ( comp p mp .snd .snd .snd .snd
          , prʟ-fst _ _
          , val-graph (comp p mp .fst) (comp p mp .snd .snd .fst)
          , val-graph (comp p mp .snd .fst) (comp p mp .snd .snd .snd .fst) )
    ; only = only }
```

<!--en-->
**Lemma** (`inj`{.Agda}) The map on products is injective. Two members whose images have the same underlying set are equal, because their decompositions can be compared coordinate by coordinate.
<!--zh-->
**引理** (`inj`{.Agda}) 乘积上的映射是单射。若两个成员的像有相同的底层集合，则它们相等，因为可以逐坐标比较它们的分解。
<!--ja-->
**補題** (`inj`{.Agda}) 積の上の写像は単射である。像の基礎となる集合が等しい二つの要素は等しい。それらの分解を座標ごとに比べられるからである。
<!--/-->

```agda
  inj : (p : S) (mp : Mem p) (p' : S) (mp' : Mem p')
      → (fn p mp) .fst ≡ (fn p' mp') .fst → p .fst ≡ p' .fst
  inj p mp p' mp' e = e₀ ∙ cong₂ pr ex ey ∙ sym e₀'
    where
```

<!--en-->
**Proof** The first member is decomposed into the coordinates `x`{.Agda} and `y`{.Agda}, with their memberships and the equation `e₀`{.Agda} that writes it as their coded pair.
<!--zh-->
**证明** 第一个成员分解为坐标 `x`{.Agda} 与 `y`{.Agda}，连同它们的成员关系，以及把它写成这两个坐标的编码有序对的等式 `e₀`{.Agda}。
<!--ja-->
**証明** 最初の要素は座標 `x`{.Agda} と `y`{.Agda} に分解される。それぞれの帰属と、要素をその二つの座標の符号化された順序対として書く等式 `e₀`{.Agda} が伴う。
<!--/-->

```agda
    x = comp p mp .fst
    y = comp p mp .snd .fst
    mx = comp p mp .snd .snd .fst
    my = comp p mp .snd .snd .snd .fst
    e₀ = comp p mp .snd .snd .snd .snd
```

<!--en-->
The second member is decomposed in the same way, with primes on all the names.
<!--zh-->
第二个成员以同样方式分解，所有名称都加撇。
<!--ja-->
二番目の要素も同じように分解され、すべての名前にダッシュが付く。
<!--/-->

```agda
    x' = comp p' mp' .fst
    y' = comp p' mp' .snd .fst
    mx' = comp p' mp' .snd .snd .fst
    my' = comp p' mp' .snd .snd .snd .fst
    e₀' = comp p' mp' .snd .snd .snd .snd
```

<!--en-->
The assumed equation of images is an equation of coded pairs. Its injectivity splits it into an equation of the values at the first coordinates and an equation of the values at the second.
<!--zh-->
假设的像的等式是编码有序对的等式。由单射性，它拆成第一坐标处的值的等式与第二坐标处的值的等式。
<!--ja-->
仮定した像の等式は符号化された順序対の等式である。単射性により、それは第一座標での値の等式と第二座標での値の等式に分かれる。
<!--/-->

```agda
    q : ((val x mx) .fst ≡ (val x' mx') .fst) × ((val y my) .fst ≡ (val y' my') .fst)
    q = pr-inj (sym (prʟ-fst (val x mx) (val y my)) ∙ e ∙ prʟ-fst (val x' mx') (val y' my'))
```

<!--en-->
Each of the two equations is fed to `val-inj`{.Agda}, which returns the equation of the coordinates. The decomposition equations of the two members then give the equation of the members.
<!--zh-->
这两条等式各自送入 `val-inj`{.Agda}，得到坐标的等式。两个成员的分解等式随后给出成员的等式。
<!--ja-->
二つの等式をそれぞれ `val-inj`{.Agda} に渡すと、座標の等式が得られる。二つの要素の分解の等式が、要素の等式を与える。
<!--/-->

```agda
    ex : x .fst ≡ x' .fst
    ex = val-inj x mx x' mx' (q .fst)
    ey : y .fst ≡ y' .fst
    ey = val-inj y my y' my' (q .snd)
```

<!--en-->
**Lemma** (`injL`{.Agda}) The definable map and its injectivity give a coded injection of the product of `a`{.Agda} into the product of `b`{.Agda}. The principle used is the construction of the graph by replacement, in the chapter on definable injections.
<!--zh-->
**引理** (`injL`{.Agda}) 可定义映射及其单射性给出 `a`{.Agda} 的乘积到 `b`{.Agda} 的乘积的编码单射。所用的原理是可定义单射那一章中通过替换构造图。
<!--ja-->
**補題** (`injL`{.Agda}) 定義可能な写像とその単射性は、`a`{.Agda} の積から `b`{.Agda} の積への符号化された単射を与える。用いる原理は、定義可能な単射を扱った章での、置換によるグラフの構成である。
<!--/-->

```agda
  injL : InjL (prodL a) (prodL b)
  injL = Inj.injL M inj
```

</div>
</details>

<!--en-->
**Lemma** (`prod-inj`{.Agda}) For arbitrary sets `a`{.Agda} and `b`{.Agda}, a coded injection of `a`{.Agda} into `b`{.Agda} induces one of their products. The statement `InjL a b`{.Agda} is a sheaf existential and the goal `InjL (prodL a) (prodL b)`{.Agda} is a null proposition, so `rec♯`{.Agda} opens it and applies the module `ProdMap`{.Agda} to the graph it contains.
<!--zh-->
**引理** (`prod-inj`{.Agda}) 对任意集合 `a`{.Agda} 与 `b`{.Agda}，`a`{.Agda} 到 `b`{.Agda} 的编码单射诱导它们的乘积之间的编码单射。陈述 `InjL a b`{.Agda} 是层化存在量化，而目标 `InjL (prodL a) (prodL b)`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 拆开它，把模块 `ProdMap`{.Agda} 应用于其中的图。
<!--ja-->
**補題** (`prod-inj`{.Agda}) 任意の集合 `a`{.Agda} と `b`{.Agda} について、`a`{.Agda} から `b`{.Agda} への符号化された単射は、それらの積の間の符号化された単射を導く。主張 `InjL a b`{.Agda} は層化存在量化であり、目標 `InjL (prodL a) (prodL b)`{.Agda} は零化命題なので、`rec♯`{.Agda} がそれを開き、その中にあるグラフにモジュール `ProdMap`{.Agda} を適用する。
<!--/-->

```agda
prod-inj : (a b : S) → InjL a b → InjL (prodL a) (prodL b)
prod-inj a b = rec♯ ∥ Σ[ F ∶ S ] InjCode F (prodL a) (prodL b) ∥♯ₚ[ ℓ ] (null∥∥♯ _)
  (λ { (F , sv , dm , ij , ran) → ProdMap.injL a b F sv dm ij ran })
```

<!--en-->
## Absorbing the top element

An infinite ordinal `m`{.Agda} has as many elements as its successor `sucV m`{.Agda}, as in the story of Hilbert's hotel. Move every finite ordinal up by one, leave the other members of `m`{.Agda} in place, and send the new top element `m`{.Agda} to the empty set, which is available because no successor is empty. The result is an injection of the successor of `m`{.Agda} into `m`{.Agda}. It will show that an infinite cardinal is closed under successors: if `m`{.Agda} belonged to a cardinal `κ`{.Agda} and the successor of `m`{.Agda} were `κ`{.Agda}, then `κ`{.Agda} would inject into its own member `m`{.Agda}.
<!--zh-->
## 吸收顶元素

无穷序数 `m`{.Agda} 与它的后继 `sucV m`{.Agda} 有同样多的元素，正如希尔伯特旅馆的故事。把每个有限序数上移一位，让 `m`{.Agda} 的其他成员留在原处，再把新的顶元素 `m`{.Agda} 送到空集，空集可以用作像，因为没有任何后继是空的。结果是 `m`{.Agda} 的后继到 `m`{.Agda} 的单射。它将说明无穷基数对后继封闭：若 `m`{.Agda} 属于基数 `κ`{.Agda} 且 `m`{.Agda} 的后继就是 `κ`{.Agda}，则 `κ`{.Agda} 会注入它自己的成员 `m`{.Agda}。
<!--ja-->
## 最大の要素の吸収

無限順序数 `m`{.Agda} は、その後者 `sucV m`{.Agda} と同じだけの要素をもつ。ヒルベルトのホテルの話と同じである。有限順序数をすべて一つ上へずらし、`m`{.Agda} の他の要素はそのままにして、新しい最大の要素 `m`{.Agda} を空集合へ送る。後者が空であることはないので、空集合は像として使える。その結果が `m`{.Agda} の後者から `m`{.Agda} への単射である。これは、無限基数が後者について閉じていることを示すのに使われる。`m`{.Agda} が基数 `κ`{.Agda} に属し、`m`{.Agda} の後者が `κ`{.Agda} だとすれば、`κ`{.Agda} は自分自身の要素 `m`{.Agda} へ注入されることになるからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Shift (mL : S) (om : IsOrd (mL .fst)) (m∉ω : mL .fst ∈ᵗ ω → ⊥₀) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Let `m`{.Agda} be the underlying set of `mL`{.Agda}, and `D`{.Agda} the successor of `mL`{.Agda} in `L`, the domain of the injection.
<!--zh-->
设 `m`{.Agda} 是 `mL`{.Agda} 的底层集合，`D`{.Agda} 是 `mL`{.Agda} 在 `L` 中的后继，即单射的定义域。
<!--ja-->
`m`{.Agda} を `mL`{.Agda} の基礎となる集合とし、`D`{.Agda} を `mL`{.Agda} の `L` での後者、すなわち単射の定義域とする。
<!--/-->

```agda
  private
    m : V♯
    m = mL .fst

    D : S
    D = sucʟ mL
```

<!--en-->
Since `m`{.Agda} is infinite, every member of `ω`{.Agda} belongs to it. Membership in the domain is `Mem`{.Agda}.
<!--zh-->
因为 `m`{.Agda} 是无穷的，`ω`{.Agda} 的每个成员都属于它。属于定义域记作 `Mem`{.Agda}。
<!--ja-->
`m`{.Agda} は無限なので、`ω`{.Agda} のすべての要素が `m`{.Agda} に属する。定義域への帰属が `Mem`{.Agda} である。
<!--/-->

```agda
    ω⊆m : (z : V♯) → z ∈ᵗ ω → z ∈ᵗ m
    ω⊆m = ω⊆ m om m∉ω

    Mem : S → Type (ℓ-suc ℓ)
    Mem x = x .fst ∈ᵗ D .fst
```

<!--en-->
Two small facts exclude overlaps between the three cases of the map. An element cannot be both a member of `m`{.Agda} and equal to `m`{.Agda}, by the irreflexivity of membership. A member of `ω`{.Agda} cannot equal `m`{.Agda}, since `m`{.Agda} is not in `ω`{.Agda}.
<!--zh-->
两个小事实排除映射的三种情形之间的重叠。一个元素不可能既是 `m`{.Agda} 的成员又等于 `m`{.Agda}，这是成员关系的非自反性。`ω`{.Agda} 的成员不可能等于 `m`{.Agda}，因为 `m`{.Agda} 不在 `ω`{.Agda} 中。
<!--ja-->
二つの小さな事実が、写像の三つの場合の間の重なりを排除する。ある要素が `m`{.Agda} の要素でありかつ `m`{.Agda} に等しいことはなく、これは帰属の非反射性による。`ω`{.Agda} の要素が `m`{.Agda} に等しいこともなく、`m`{.Agda} が `ω`{.Agda} にないからである。
<!--/-->

```agda
    not-both : (x : S) → x .fst ∈ᵗ m → x .fst ≡ m → ⊥₀
    not-both x k q = ∈-irrefl m (subst (_∈ᵗ m) q k)

    ω-fin : (x : S) → x .fst ∈ᵗ ω → x .fst ≡ m → ⊥₀
    ω-fin x k q = m∉ω (subst (_∈ᵗ ω) q k)
```

<!--en-->
A successor is never empty: `a`{.Agda} belongs to its successor, so an equation of the successor with the empty set would put `a`{.Agda} in the empty set. This is what makes the empty set available as the image of the top element.
<!--zh-->
后继永远不是空的：`a`{.Agda} 属于它的后继，所以后继与空集的等式会把 `a`{.Agda} 放进空集。这使空集可以用作顶元素的像。
<!--ja-->
後者は決して空でない。`a`{.Agda} はその後者に属するので、後者が空集合に等しければ `a`{.Agda} が空集合に入ってしまう。これにより、空集合を最大の要素の像として使える。
<!--/-->

```agda
    suc≢∅ : (a : V♯) → sucV a ≡ ∅ → ⊥₀
    suc≢∅ a e = ∅-empty a (subst (a ∈ᵗ_) e (self∈sucV a))
```

<!--en-->
**Definition** (`Wit₀`{.Agda}) The data that `y`{.Agda} is the image of `x`{.Agda}, in three alternatives: `x`{.Agda} is finite and `y`{.Agda} is its successor, or `x`{.Agda} is a member of `m`{.Agda} that is not finite and `y`{.Agda} is `x`{.Agda}, or `x`{.Agda} is `m`{.Agda} and `y`{.Agda} is empty.
<!--zh-->
**定义** (`Wit₀`{.Agda}) 这是「`y`{.Agda} 是 `x`{.Agda} 的像」的数据，分三种情形：`x`{.Agda} 是有限的且 `y`{.Agda} 是它的后继，或 `x`{.Agda} 是 `m`{.Agda} 的非有限成员且 `y`{.Agda} 就是 `x`{.Agda}，或 `x`{.Agda} 是 `m`{.Agda} 且 `y`{.Agda} 是空集。
<!--ja-->
**定義** (`Wit₀`{.Agda}) これは「`y`{.Agda} が `x`{.Agda} の像である」ことのデータで、三つの場合がある。`x`{.Agda} が有限で `y`{.Agda} がその後者であるか、`x`{.Agda} が `m`{.Agda} の有限でない要素で `y`{.Agda} が `x`{.Agda} であるか、`x`{.Agda} が `m`{.Agda} で `y`{.Agda} が空集合であるかである。
<!--/-->

```agda
    Wit₀ : (y x : S) → Type (ℓ-suc ℓ)
    Wit₀ y x = ((x .fst ∈ᵗ ω) × (y .fst ≡ sucV (x .fst)))
             ⊎ ( ((x .fst ∈ᵗ ω → ⊥₀) × (x .fst ∈ᵗ m) × (y .fst ≡ x .fst))
               ⊎ ((x .fst ≡ m) × (y .fst ≡ ∅)) )
```

<!--en-->
**Construction** (`graph`{.Agda}) The graph of the map is a formula in two positions, the image `y`{.Agda} and the argument `x`{.Agda}. Its first disjunct is the finite case: `x`{.Agda} belongs to `ω`{.Agda}, and `y`{.Agda} is its successor, by the successor atom `sucAtL`{.Agda}. The definition is `opaque`{.Agda}.
<!--zh-->
**构造** (`graph`{.Agda}) 映射的图是含两个位置的公式，位置是像 `y`{.Agda} 与自变元 `x`{.Agda}。它的第一个析取支是有限的情形：`x`{.Agda} 属于 `ω`{.Agda}，且 `y`{.Agda} 是它的后继，由后继原子 `sucAtL`{.Agda} 表达。该定义是 `opaque`{.Agda} 的。
<!--ja-->
**構成** (`graph`{.Agda}) 写像のグラフは、像 `y`{.Agda} と引数 `x`{.Agda} の二つの位置をもつ論理式である。第一の選言肢は有限の場合であり、`x`{.Agda} が `ω`{.Agda} に属し、`y`{.Agda} がその後者であることを、後者原子 `sucAtL`{.Agda} で述べる。この定義は `opaque`{.Agda} である。
<!--/-->

```agda
  opaque
    graph : Formula S 2
    graph = ((var (suc zero) ∈̇ con ωʟ) ∧̇ sucAtL (suc zero) zero)
```

<!--en-->
The other two disjuncts are the middle case, where `x`{.Agda} is not in `ω`{.Agda}, belongs to `m`{.Agda} and is its own image, and the top case, where `x`{.Agda} equals the constant `m`{.Agda} and `y`{.Agda} equals the constant empty set.
<!--zh-->
另外两个析取支是中间的情形，即 `x`{.Agda} 不在 `ω`{.Agda} 中、属于 `m`{.Agda} 并且是它自己的像，以及顶端的情形，即 `x`{.Agda} 等于常元 `m`{.Agda} 且 `y`{.Agda} 等于常元空集。
<!--ja-->
残りの二つの選言肢は、`x`{.Agda} が `ω`{.Agda} になく `m`{.Agda} に属してそれ自身が像となる中間の場合と、`x`{.Agda} が定数 `m`{.Agda} に等しく `y`{.Agda} が定数の空集合に等しい最大の場合である。
<!--/-->

```agda
          ∨̇ ( ( (¬̇ (var (suc zero) ∈̇ con ωʟ))
              ∧̇ ((var (suc zero) ∈̇ con mL) ∧̇ (var zero ≐ var (suc zero))) )
            ∨̇ ((var (suc zero) ≐ con mL) ∧̇ (var zero ≐ con ∅ʟ)) )
```

<!--en-->
The successor atom is satisfied exactly when `y`{.Agda} is the successor of `x`{.Agda}, by the adequacy `sucAtL-adequate`{.Agda}.
<!--zh-->
后继原子恰在 `y`{.Agda} 是 `x`{.Agda} 的后继时被满足，这是充分性 `sucAtL-adequate`{.Agda}。
<!--ja-->
後者原子が充足されるのは、`y`{.Agda} が `x`{.Agda} の後者であるときに限る。これは妥当性 `sucAtL-adequate`{.Agda} による。
<!--/-->

```agda
    private
      sa : (y x : S) → ⟨ (y ∷ x ∷ []) ⊨̃ sucAtL (suc zero) zero ⟩♯ ≡ (y .fst ≡ sucV (x .fst))
      sa y x = cong ⟨_⟩♯ (sucAtL-adequate (suc zero) zero (y ∷ x ∷ []))
```

<!--en-->
**Lemma** (`graph-out`{.Agda}) Satisfaction of the graph gives the data `Wit₀`{.Agda}, under a sheaf existential. The target is a null proposition, so `rec♯`{.Agda} opens the disjunction.
<!--zh-->
**引理** (`graph-out`{.Agda}) 图的满足关系给出数据 `Wit₀`{.Agda}，处于层化存在量化之下。目标是零化命题，所以 `rec♯`{.Agda} 拆开析取。
<!--ja-->
**補題** (`graph-out`{.Agda}) グラフの充足は、層化存在量化の下でデータ `Wit₀`{.Agda} を与える。目標は零化命題なので、`rec♯`{.Agda} が選言を開く。
<!--/-->

```agda
    graph-out : (y x : S) → ⟨ (y ∷ x ∷ []) ⊨̃ graph ⟩♯ → ∥ Wit₀ y x ∥♯[ ℓ ]
```

<!--en-->
**Proof** The finite case converts the successor atom by adequacy.
<!--zh-->
**证明** 有限的情形通过充分性转换后继原子。
<!--ja-->
**証明** 有限の場合は、後者原子を妥当性によって変換する。
<!--/-->

```agda
    graph-out y x = rec♯ ∥ Wit₀ y x ∥♯ₚ[ ℓ ] (null∥∥♯ _)
      (λ { (inl (k , e)) → ∣ inl (k , transport (sa y x) e) ∣♯
```

<!--en-->
The other two cases lie under one more sheaf existential, opened by `map♯`{.Agda}. The refutation of membership in `ω`{.Agda} is lowered out of the lifted empty type, and the top case already has the required form.
<!--zh-->
其余两种情形处于又一层层化存在量化之下，由 `map♯`{.Agda} 拆开。对属于 `ω`{.Agda} 的否定从提升后的空类型中降下来，顶端的情形已经具有所需的形式。
<!--ja-->
残りの二つの場合は、もう一つの層化存在量化の下にあり、`map♯`{.Agda} が開く。`ω`{.Agda} への帰属の反駁は、持ち上げた空型から降ろされ、最大の場合はすでに必要な形をしている。
<!--/-->

```agda
         ; (inr h) → map♯ (λ { (inl (n , (k , e))) →
                                  inr (inl ((λ hx → lower (n hx)) , k , e))
                              ; (inr (q , e)) → inr (inr (q , e)) }) h })
```

<!--en-->
**Lemma** (`in-fin`{.Agda}) A finite `x`{.Agda} and its successor satisfy the graph.
<!--zh-->
**引理** (`in-fin`{.Agda}) 有限的 `x`{.Agda} 及其后继满足图。
<!--ja-->
**補題** (`in-fin`{.Agda}) 有限な `x`{.Agda} とその後者はグラフを満たす。
<!--/-->

```agda
    in-fin : (y x : S) → x .fst ∈ᵗ ω → y .fst ≡ sucV (x .fst) → ⟨ (y ∷ x ∷ []) ⊨̃ graph ⟩♯
    in-fin y x k e = ∣ inl (k , transport (sym (sa y x)) e) ∣♯
```

<!--en-->
**Lemma** (`in-mid`{.Agda}) A member `x`{.Agda} of `m`{.Agda} that is not finite satisfies the graph together with itself. The refutation of finiteness is lifted back into the object language.
<!--zh-->
**引理** (`in-mid`{.Agda}) `m`{.Agda} 的非有限成员 `x`{.Agda} 与它自己满足图。对有限性的否定被提升回对象语言。
<!--ja-->
**補題** (`in-mid`{.Agda}) `m`{.Agda} の有限でない要素 `x`{.Agda} は、それ自身とともにグラフを満たす。有限性の反駁は対象言語へ持ち上げ戻される。
<!--/-->

```agda
    in-mid : (y x : S) → (x .fst ∈ᵗ ω → ⊥₀) → x .fst ∈ᵗ m → y .fst ≡ x .fst
           → ⟨ (y ∷ x ∷ []) ⊨̃ graph ⟩♯
    in-mid y x n k e = ∣ inr ∣ inl ((λ hx → lift (n hx)) , (k , e)) ∣♯ ∣♯
```

<!--en-->
**Lemma** (`in-top`{.Agda}) The top element `x`{.Agda}, equal to `m`{.Agda}, and the empty set satisfy the graph.
<!--zh-->
**引理** (`in-top`{.Agda}) 顶元素 `x`{.Agda}，即等于 `m`{.Agda} 者，与空集满足图。
<!--ja-->
**補題** (`in-top`{.Agda}) `m`{.Agda} に等しい最大の要素 `x`{.Agda} と空集合は、グラフを満たす。
<!--/-->

```agda
    in-top : (y x : S) → x .fst ≡ m → y .fst ≡ ∅ → ⟨ (y ∷ x ∷ []) ⊨̃ graph ⟩♯
    in-top y x q e = ∣ inr ∣ inr (q , e) ∣♯ ∣♯
```

<!--en-->
The satisfaction of the graph at an input `x`{.Agda} and a candidate image `y`{.Agda} is a proposition `Sat x y`{.Agda}. The next lemma says that it has at most one solution `y`{.Agda}.
<!--zh-->
图在输入 `x`{.Agda} 与候选的像 `y`{.Agda} 处的满足关系是命题 `Sat x y`{.Agda}。下一个引理说它至多有一个解 `y`{.Agda}。
<!--ja-->
入力 `x`{.Agda} と像の候補 `y`{.Agda} でのグラフの充足は、命題 `Sat x y`{.Agda} である。次の補題は、その解 `y`{.Agda} が高々一つであることを述べる。
<!--/-->

```agda
  private
    Sat : S → S → hProp (ℓ-suc ℓ)
    Sat x y = ((y ∷ x ∷ []) ⊨̃ graph) .fst
```

<!--en-->
**Lemma** (`uniq`{.Agda}) Two images of the same input are equal. The goal is an equation in an h-set that is null, so `rec♯`{.Agda} opens both witnesses, and the function `go`{.Agda} compares the three cases of each.
<!--zh-->
**引理** (`uniq`{.Agda}) 同一输入的两个像相等。目标是 h-集合中的等式，它是零化命题，所以 `rec♯`{.Agda} 拆开两个见证，函数 `go`{.Agda} 比较各自的三种情形。
<!--ja-->
**補題** (`uniq`{.Agda}) 同じ入力の二つの像は等しい。目標は h-集合の中の等式で零化命題なので、`rec♯`{.Agda} が二つの証人を開き、関数 `go`{.Agda} がそれぞれの三つの場合を比べる。
<!--/-->

```agda
    uniq : (x y y' : S) → ⟨ Sat x y ⟩ → ⟨ Sat x y' ⟩ → y ≡ y'
    uniq x y y' h h' = rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y')
      (λ w → rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y') (go w) (graph-out y' x h'))
      (graph-out y x h)
```

<!--en-->
The nine combinations of cases fall into two kinds. Combinations of the same kind give an equation of the images, and mixed combinations are impossible by the facts above. We read them by the kind of the first witness.
<!--zh-->
九种情形的组合分成两类。同类的组合给出像的等式，混合的组合由上面的事实知为不可能。我们按第一个见证的类型来读它们。
<!--ja-->
九つの場合の組合せは二種類に分かれる。同種の組合せは像の等式を与え、異種の組合せは上の事実により不可能である。第一の証人の種類ごとに読む。
<!--/-->

```agda
      where
      go : Wit₀ y x → Wit₀ y' x → y ≡ y'
```

<!--en-->
The first witness is the finite case. The finite case against itself gives equal successors. The finite case against the middle case contradicts finiteness, and against the top case it contradicts `ω-fin`{.Agda}.
<!--zh-->
第一个见证是有限的情形。有限情形对有限情形，给出相等的后继。有限情形对中间情形与有限性矛盾，对顶端情形与 `ω-fin`{.Agda} 矛盾。
<!--ja-->
第一の証人が有限の場合である。有限の場合どうしは、等しい後者を与える。有限の場合と中間の場合は有限性に反し、最大の場合とは `ω-fin`{.Agda} に反する。
<!--/-->

```agda
      go (inl (_ , e))           (inl (_ , e'))           = L≡ (e ∙ sym e')
      go (inl (k , _))           (inr (inl (n , _ , _)))  = ⊥₀-rec (n k)
      go (inl (k , _))           (inr (inr (q , _)))      = ⊥₀-rec (ω-fin x k q)
```

<!--en-->
The first witness is the middle case. Against a finite case it contradicts finiteness. Against itself it gives equal images, and against the top case it contradicts `not-both`{.Agda}, since a member of `m`{.Agda} cannot equal `m`{.Agda}.
<!--zh-->
第一个见证是中间的情形。对有限情形，它与有限性矛盾。对自身，它给出相等的像；对顶端情形，它与 `not-both`{.Agda} 矛盾，因为 `m`{.Agda} 的成员不可能等于 `m`{.Agda}。
<!--ja-->
第一の証人が中間の場合である。有限の場合とは有限性に反する。自分自身とは像が等しくなり、最大の場合とは `not-both`{.Agda} に反する。`m`{.Agda} の要素が `m`{.Agda} に等しいことはないからである。
<!--/-->

```agda
      go (inr (inl (n , _ , _))) (inl (k , _))            = ⊥₀-rec (n k)
      go (inr (inl (_ , _ , e))) (inr (inl (_ , _ , e'))) = L≡ (e ∙ sym e')
      go (inr (inl (_ , k , _))) (inr (inr (q , _)))      = ⊥₀-rec (not-both x k q)
```

<!--en-->
The first witness is the top case. Against a finite case it contradicts `ω-fin`{.Agda}, against the middle case it contradicts `not-both`{.Agda}, and against itself the images are both the empty set.
<!--zh-->
第一个见证是顶端的情形。对有限情形，它与 `ω-fin`{.Agda} 矛盾；对中间情形，它与 `not-both`{.Agda} 矛盾；对自身，两个像都是空集。
<!--ja-->
第一の証人が最大の場合である。有限の場合とは `ω-fin`{.Agda} に反し、中間の場合とは `not-both`{.Agda} に反し、自分自身とは像がどちらも空集合である。
<!--/-->

```agda
      go (inr (inr (q , _)))     (inl (k , _))            = ⊥₀-rec (ω-fin x k q)
      go (inr (inr (q , _)))     (inr (inl (_ , k , _)))  = ⊥₀-rec (not-both x k q)
      go (inr (inr (_ , e)))     (inr (inr (_ , e')))     = L≡ (e ∙ sym e')
```

<!--en-->
**Lemma** (`exists`{.Agda}) Every input in the domain has an image, under a sheaf existential. Whether `x`{.Agda} belongs to `ω`{.Agda} is not decided, but this membership has a small copy (`∈-small`{.Agda}), and the target is a null proposition, so `byCasesˢ`{.Agda} splits on it.
<!--zh-->
**引理** (`exists`{.Agda}) 定义域中的每个输入都有像，处于层化存在量化之下。`x`{.Agda} 是否属于 `ω`{.Agda} 并未判定，但这个成员关系有小副本 (`∈-small`{.Agda})，目标又是零化命题，所以 `byCasesˢ`{.Agda} 可以对它作情形分析。
<!--ja-->
**補題** (`exists`{.Agda}) 定義域の各入力には、層化存在量化の下で像が存在する。`x`{.Agda} が `ω`{.Agda} に属するかどうかは決定されないが、この帰属には小さな複製があり (`∈-small`{.Agda})、目標は零化命題なので、`byCasesˢ`{.Agda} がそれについて場合分けできる。
<!--/-->

```agda
    exists : (x : S) → Mem x → ∥ Σ[ y ∶ S ] ⟨ Sat x y ⟩ ∥♯[ ℓ ]
```

<!--en-->
**Proof** If `x`{.Agda} is in `ω`{.Agda}, its image is its successor. If not, `x`{.Agda} belongs to the successor of `m`{.Agda}, and a member of a successor either belongs to `m`{.Agda} or equals `m`{.Agda}, under a sheaf existential (`∈sucV→`{.Agda}). The first alternative gives the middle case and the second the top case.
<!--zh-->
**证明** 若 `x`{.Agda} 在 `ω`{.Agda} 中，它的像是它的后继。若不然，`x`{.Agda} 属于 `m`{.Agda} 的后继，而后继的成员要么属于 `m`{.Agda}，要么等于 `m`{.Agda}，处于层化存在量化之下 (`∈sucV→`{.Agda})。第一种选择给出中间的情形，第二种给出顶端的情形。
<!--ja-->
**証明** `x`{.Agda} が `ω`{.Agda} にあれば、その像はその後者である。そうでなければ、`x`{.Agda} は `m`{.Agda} の後者に属し、後者の要素は `m`{.Agda} に属するか `m`{.Agda} に等しいかのいずれかで、層化存在量化の下にある (`∈sucV→`{.Agda})。第一の選択肢は中間の場合を、第二は最大の場合を与える。
<!--/-->

```agda
    exists x h = byCasesˢ ((x .fst ∈ ω) .fst) (∈-small (x .fst) ω) ∥ Σ[ y ∶ S ] ⟨ Sat x y ⟩ ∥♯ₚ[ ℓ ] (null∥∥♯ _)
      (λ k → ∣ sucʟ x , in-fin (sucʟ x) x k (sucʟ-fst x) ∣♯)
      (λ n → map♯ (⊎-rec (λ k → x , in-mid x x n k refl) (λ q → ∅ʟ , in-top ∅ʟ x q refl))
         (∈sucV→ (subst (x .fst ∈ᵗ_) (sucʟ-fst mL) h)))
```

<!--en-->
**Construction** (`choose`{.Agda}) The image is extracted from the sheaf existential. The images are unique (`uniq`{.Agda}), the carrier `S`{.Agda} is a sheaf, and the satisfaction of the graph is a null proposition, so `extract`{.Agda} returns an actual image together with its proof. The construction is `opaque`{.Agda}, so consumers never meet the glued element.
<!--zh-->
**构造** (`choose`{.Agda}) 像从层化存在量化中提取出来。像是唯一的 (`uniq`{.Agda})，载体 `S`{.Agda} 是[层]{.term-ref #sheaf}，图的满足关系是零化命题，所以 `extract`{.Agda} 返回一个实际的像及其证明。该构造是 `opaque`{.Agda} 的，所以使用者永远不会遇到被粘合的元素。
<!--ja-->
**構成** (`choose`{.Agda}) 像は層化存在量化から取り出される。像は一意であり (`uniq`{.Agda})、台 `S`{.Agda} は[層]{.term-ref #sheaf}であり、グラフの充足は零化命題なので、`extract`{.Agda} は実際の像とその証明を返す。この構成は `opaque`{.Agda} であり、利用者は貼り合わされた要素に出会わない。
<!--/-->

```agda
  opaque
    choose : (x : S) → Mem x → Σ[ y ∶ S ] ⟨ Sat x y ⟩
    choose x h = extract isSheafL (Sat x) (λ y → ((y ∷ x ∷ []) ⊨̃ graph) .snd) (uniq x) (exists x h)
```

<!--en-->
The extracted image is the function `fn`{.Agda} of the definable map.
<!--zh-->
提取出的像就是可定义映射的函数 `fn`{.Agda}。
<!--ja-->
取り出された像が、定義可能な写像の関数 `fn`{.Agda} である。
<!--/-->

```agda
  private
    fn : (x : S) → Mem x → S
    fn x h = choose x h .fst
```

<!--en-->
The proof that the extracted image satisfies the graph is the field `defines`{.Agda}.
<!--zh-->
提取出的像满足图的证明，就是字段 `defines`{.Agda}。
<!--ja-->
取り出された像がグラフを満たすことの証明が、フィールド `defines`{.Agda} である。
<!--/-->

```agda
    defines : (x : S) (h : Mem x) → ⟨ (fn x h ∷ x ∷ []) ⊨̃ graph ⟩♯
    defines x h = choose x h .snd
```

<!--en-->
Uniqueness of the satisfying values gives the field `only`{.Agda}: any `y`{.Agda} that satisfies the graph at `x`{.Agda} equals the extracted image.
<!--zh-->
满足图的值的唯一性给出字段 `only`{.Agda}：在 `x`{.Agda} 处满足图的任何 `y`{.Agda} 都等于提取出的像。
<!--ja-->
グラフを満たす値の一意性がフィールド `only`{.Agda} を与える。`x`{.Agda} でグラフを満たす任意の `y`{.Agda} は、取り出された像に等しい。
<!--/-->

```agda
    only : (x : S) (h : Mem x) (y : S) → ⟨ (y ∷ x ∷ []) ⊨̃ graph ⟩♯ → y ≡ fn x h
    only x h y hy = uniq x y (fn x h) hy (defines x h)
```

<!--en-->
**Lemma** (`into`{.Agda}) The image lies in `m`{.Agda}.
<!--zh-->
**引理** (`into`{.Agda}) 像落在 `m`{.Agda} 中。
<!--ja-->
**補題** (`into`{.Agda}) 像は `m`{.Agda} の中にある。
<!--/-->

```agda
    into : (x : S) (h : Mem x) → (fn x h) .fst ∈ᵗ m
    into x h = rec♯ ((fn x h .fst ∈ m) .fst) ((fn x h .fst ∈ m) .snd) go
      (graph-out (fn x h) x (defines x h))
```

<!--en-->
**Proof** The witness of the graph is opened by `rec♯`{.Agda}, and `go`{.Agda} treats the three cases. The successor of a finite element belongs to `ω`{.Agda} (`ω-limit`{.Agda}), hence to `m`{.Agda}. A non-finite member of `m`{.Agda} is its own image. The empty set belongs to `ω`{.Agda}, hence to `m`{.Agda}.
<!--zh-->
**证明** 图的见证由 `rec♯`{.Agda} 拆开，`go`{.Agda} 处理三种情形。有限元素的后继属于 `ω`{.Agda} (`ω-limit`{.Agda})，从而属于 `m`{.Agda}。`m`{.Agda} 的非有限成员的像就是它自己。空集属于 `ω`{.Agda}，从而属于 `m`{.Agda}。
<!--ja-->
**証明** グラフの証人は `rec♯`{.Agda} が開き、`go`{.Agda} が三つの場合を扱う。有限な要素の後者は `ω`{.Agda} に属し (`ω-limit`{.Agda})、したがって `m`{.Agda} に属する。`m`{.Agda} の有限でない要素の像はそれ自身である。空集合は `ω`{.Agda} に属し、したがって `m`{.Agda} に属する。
<!--/-->

```agda
      where
      go : Wit₀ (fn x h) x → (fn x h) .fst ∈ᵗ m
      go (inl (k , e))           = subst (_∈ᵗ m) (sym e) (ω⊆m (sucV (x .fst)) (ω-limit (x .fst) k))
      go (inr (inl (_ , k , e))) = subst (_∈ᵗ m) (sym e) k
      go (inr (inr (_ , e)))     = subst (_∈ᵗ m) (sym e) (ω⊆m ∅ (#∈ω zero))
```

<!--en-->
**Construction** (`M`{.Agda}) The data assemble into a definable map from the successor `D`{.Agda} to `mL`{.Agda}, with graph the formula `graph`{.Agda}.
<!--zh-->
**构造** (`M`{.Agda}) 这些数据装配成从后继 `D`{.Agda} 到 `mL`{.Agda} 的可定义映射，图是公式 `graph`{.Agda}。
<!--ja-->
**構成** (`M`{.Agda}) これらのデータは、後者 `D`{.Agda} から `mL`{.Agda} への定義可能な写像にまとまり、そのグラフは論理式 `graph`{.Agda} である。
<!--/-->

```agda
    M : DefinableMap
    M = record
      { dom = D ; cod = mL ; fn = fn ; into = into
      ; graph = graph ; defines = defines ; only = only }
```

<!--en-->
**Lemma** (`inj`{.Agda}) The map is injective. Let two inputs have images with the same underlying set. The sheaf existential of each witness is opened by `rec♯`{.Agda}, and the function `go`{.Agda} compares the nine combinations of cases.
<!--zh-->
**引理** (`inj`{.Agda}) 这个映射是单射。设两个输入的像有相同的底层集合。每个见证的层化存在量化由 `rec♯`{.Agda} 拆开，函数 `go`{.Agda} 比较九种情形的组合。
<!--ja-->
**補題** (`inj`{.Agda}) この写像は単射である。二つの入力の像の基礎となる集合が等しいとする。各証人の層化存在量化は `rec♯`{.Agda} が開き、関数 `go`{.Agda} が九つの場合の組合せを比べる。
<!--/-->

```agda
    inj : (x : S) (h : Mem x) (x' : S) (h' : Mem x')
        → (fn x h) .fst ≡ (fn x' h') .fst → x .fst ≡ x' .fst
```

<!--en-->
**Proof** The goal is an equation in `V♯`{.Agda}, which is null. So `rec♯`{.Agda} opens the witness of each of the two images.
<!--zh-->
**证明** 目标是 `V♯`{.Agda} 中的等式，它是零化命题。所以 `rec♯`{.Agda} 拆开两个像各自的见证。
<!--ja-->
**証明** 目標は `V♯`{.Agda} の等式であり、零化命題である。そこで `rec♯`{.Agda} が二つの像それぞれの証人を開く。
<!--/-->

```agda
    inj x h x' h' e = rec♯ ((x .fst ≡ x' .fst) , trunc _ _) (nullPath _ _)
      (λ w → rec♯ ((x .fst ≡ x' .fst) , trunc _ _) (nullPath _ _) (go w)
        (graph-out (fn x' h') x' (defines x' h')))
      (graph-out (fn x h) x (defines x h))
```

<!--en-->
The two images are named `y`{.Agda} and `y'`{.Agda}, and `go`{.Agda} compares the nine combinations of the alternatives.
<!--zh-->
两个像命名为 `y`{.Agda} 与 `y'`{.Agda}，`go`{.Agda} 比较各个选择的九种组合。
<!--ja-->
二つの像を `y`{.Agda} と `y'`{.Agda} と名づけ、`go`{.Agda} が選択肢の九つの組合せを比べる。
<!--/-->

```agda
      where
      y y' : S
      y = fn x h
      y' = fn x' h'
```

<!--en-->
If both inputs are finite, equal images mean equal successors, and the injectivity of the successor on ordinals (`ord-suc-inj`{.Agda}) gives equal inputs.
<!--zh-->
若两个输入都是有限的，相等的像意味着相等的后继，而序数上后继的单射性 (`ord-suc-inj`{.Agda}) 给出相等的输入。
<!--ja-->
二つの入力がどちらも有限なら、像が等しいことは後者が等しいことであり、順序数の上での後者の単射性 (`ord-suc-inj`{.Agda}) が入力の等しさを与える。
<!--/-->

```agda
      go : Wit₀ y x → Wit₀ y' x' → x .fst ≡ x' .fst
      go (inl (k , ey)) (inl (_ , ey')) =
        ord-suc-inj (x .fst) (x' .fst) (mem-ord {A = ω} ω-ord (x .fst) k) (sym ey ∙ e ∙ ey')
```

<!--en-->
A finite input cannot share its image with a non-finite member: the image of the former lies in `ω`{.Agda} and the image of the latter is the member itself, which would then be finite. It cannot share it with the top input either, because a successor is not empty.
<!--zh-->
有限的输入不能与非有限成员共享像：前者的像在 `ω`{.Agda} 中，后者的像就是该成员本身，那样它就成了有限的。它也不能与顶端输入共享像，因为后继不是空的。
<!--ja-->
有限な入力は、有限でない要素と像を共有できない。有限な入力の像は `ω`{.Agda} にあり、有限でない要素の像はその要素自身なので、その要素が有限になってしまう。最大の入力とも像を共有できない。後者は空でないからである。
<!--/-->

```agda
      go (inl (k , ey)) (inr (inl (n' , _ , ey'))) =
        ⊥₀-rec (n' (subst (_∈ᵗ ω) (sym ey ∙ e ∙ ey') (ω-limit (x .fst) k)))
      go (inl (_ , ey)) (inr (inr (_ , ey'))) =
        ⊥₀-rec (suc≢∅ (x .fst) (sym ey ∙ e ∙ ey'))
```

<!--en-->
The reverse mixed cases give the same contradictions. Two non-finite members with equal images are equal, since each is its own image. A non-finite member cannot share its image with the top input, because that image is the empty set, which is finite.
<!--zh-->
反过来的混合情形给出同样的矛盾。像相等的两个非有限成员本身相等，因为各自就是自己的像。非有限成员不能与顶端输入共享像，因为那个像是空集，而空集是有限的。
<!--ja-->
逆向きの異種の場合も同じ矛盾を与える。像が等しい二つの有限でない要素は、それぞれが自分自身の像なので等しい。有限でない要素は最大の入力と像を共有できない。その像は空集合であり、有限だからである。
<!--/-->

```agda
      go (inr (inl (n , _ , ey))) (inl (k' , ey')) =
        ⊥₀-rec (n (subst (_∈ᵗ ω) (sym ey' ∙ sym e ∙ ey) (ω-limit (x' .fst) k')))
      go (inr (inl (_ , _ , ey))) (inr (inl (_ , _ , ey'))) = sym ey ∙ e ∙ ey'
      go (inr (inl (n , _ , ey))) (inr (inr (_ , ey'))) =
        ⊥₀-rec (n (subst (_∈ᵗ ω) (sym ey' ∙ sym e ∙ ey) (#∈ω zero)))
```

<!--en-->
For the top input, a finite partner would make a successor empty, and a non-finite partner would make the member empty and hence finite. If both inputs are the top, their equations with `m`{.Agda} identify them.
<!--zh-->
对顶端输入，有限的对手会使一个后继为空，非有限的对手会使该成员为空，从而是有限的。若两个输入都是顶端，它们与 `m`{.Agda} 的等式使它们等同。
<!--ja-->
最大の入力については、有限な相手なら後者が空になり、有限でない相手ならその要素が空になって有限になってしまう。両方の入力が最大なら、それらと `m`{.Agda} の等式がそれらを同一視する。
<!--/-->

```agda
      go (inr (inr (_ , ey))) (inl (_ , ey')) =
        ⊥₀-rec (suc≢∅ (x' .fst) (sym ey' ∙ sym e ∙ ey))
      go (inr (inr (_ , ey))) (inr (inl (n' , _ , ey'))) =
        ⊥₀-rec (n' (subst (_∈ᵗ ω) (sym ey ∙ e ∙ ey') (#∈ω zero)))
      go (inr (inr (q , _))) (inr (inr (q' , _))) = q ∙ sym q'
```

<!--en-->
**Lemma** (`injL`{.Agda}) The definable map and its injectivity give a coded injection of the successor `sucʟ mL`{.Agda} into `mL`{.Agda}, by the principle of replacement from the chapter on definable injections.
<!--zh-->
**引理** (`injL`{.Agda}) 可定义映射及其单射性给出后继 `sucʟ mL`{.Agda} 到 `mL`{.Agda} 的编码单射，所用的是可定义单射那一章的替换原理。
<!--ja-->
**補題** (`injL`{.Agda}) 定義可能な写像とその単射性は、定義可能な単射を扱った章の置換の原理により、後者 `sucʟ mL`{.Agda} から `mL`{.Agda} への符号化された単射を与える。
<!--/-->

```agda
  injL : InjL (sucʟ mL) mL
  injL = Inj.injL M inj
```

</div>
</details>

<!--en-->
## The induction on cardinals

The square law is proved by induction along membership on the cardinal. The statement for a set `a`{.Agda} says that if `a`{.Agda} is a constructible ordinal, a cardinal of `L`, and not finite, then the product of `a`{.Agda} with itself injects into `a`{.Agda}. Finite cardinals are excluded because the law fails for them: the product of 2 with itself has four elements. The inductive step assumes the statement for the members of `a`{.Agda} and proves it for `a`{.Agda}. Its heart is the claim that every collapse value of the Gödel order on the product lies in `a`{.Agda}. The claim is proved by bounding the segment below a pair by the larger coordinate of the pair, and by comparing the bound with `a`{.Agda} through the cardinality of `a`{.Agda}.
<!--zh-->
## 对基数的归纳

平方律通过对基数沿成员关系归纳来证明。关于集合 `a`{.Agda} 的陈述是：若 `a`{.Agda} 是可构造的序数、是 `L` 的基数且不是有限的，则 `a`{.Agda} 与自身的乘积注入 `a`{.Agda}。有限基数被排除在外，因为这条定律对它们不成立：2 与自身的乘积有四个元素。归纳步骤假设该陈述对 `a`{.Agda} 的成员成立，并证明它对 `a`{.Agda} 成立。其核心是断言乘积上 Gödel 序的每个塌缩值都属于 `a`{.Agda}。证明这个断言的办法，是用有序对的较大坐标界住它之下的段，再借助 `a`{.Agda} 是基数这一点，把这个界与 `a`{.Agda} 比较。
<!--ja-->
## 基数に関する帰納法

平方律は、基数に関する帰属に沿った帰納法で証明される。集合 `a`{.Agda} についての主張は、`a`{.Agda} が構成可能な順序数であり、`L` の基数であり、有限でないなら、`a`{.Agda} とそれ自身の積が `a`{.Agda} へ注入される、というものである。有限基数は除かれる。この法則は有限基数では成り立たないからである。2 とそれ自身の積は四つの要素をもつ。帰納段階は、この主張を `a`{.Agda} の要素について仮定して `a`{.Agda} について証明する。その核心は、積の上の Gödel 順序のすべての崩壊値が `a`{.Agda} に属するという主張である。これは、順序対の下にある切片を、その順序対の大きい方の座標で抑え、`a`{.Agda} が基数であることを使って、その上界を `a`{.Agda} と比べることで証明される。
<!--/-->

<!--en-->
**Lemma** (`fiber-inj`{.Agda}) Two members of a set `g`{.Agda} that are named by equal indices are equal. This is the naming equation of the presentation of `g`{.Agda}, composed with the congruence of the equal indices.
<!--zh-->
**引理** (`fiber-inj`{.Agda}) 集合 `g`{.Agda} 的两个成员若由相等的指标命名，则它们相等。这是 `g`{.Agda} 的呈现的命名等式，与相等指标的同余复合的结果。
<!--ja-->
**補題** (`fiber-inj`{.Agda}) 集合 `g`{.Agda} の二つの要素が等しい添字で指されるなら、それらは等しい。これは `g`{.Agda} の提示の命名の等式を、等しい添字の合同性と合成したものである。
<!--/-->

```agda
opaque
  fiber-inj : (g : V♯) {x y : V♯} (mx : x ∈ᵗ g) (my : y ∈ᵗ g)
            → ∈-asFiber {v = g} mx .fst ≡ ∈-asFiber {v = g} my .fst → x ≡ y
  fiber-inj g mx my e = sym (∈-asFiber {v = g} mx .snd) ∙ cong ⟪ g ⟫↪ e ∙ ∈-asFiber {v = g} my .snd
```

<!--en-->
**Definition** (`Goal`{.Agda}) The statement to be proved for `a`{.Agda}. Given that `a`{.Agda} is constructible, an ordinal, a cardinal of `L` and not finite, the product of `a`{.Agda} with itself has a coded injection into `a`{.Agda}.
<!--zh-->
**定义** (`Goal`{.Agda}) 要对 `a`{.Agda} 证明的陈述。已知 `a`{.Agda} 是可构造的、是序数、是 `L` 的基数且不是有限的，则 `a`{.Agda} 与自身的乘积有到 `a`{.Agda} 的编码单射。
<!--ja-->
**定義** (`Goal`{.Agda}) `a`{.Agda} について証明すべき主張。`a`{.Agda} が構成可能で、順序数であり、`L` の基数であり、有限でないとき、`a`{.Agda} とそれ自身の積から `a`{.Agda} への符号化された単射がある。
<!--/-->

```agda
Goal : V♯ → Type (ℓ-suc ℓ)
Goal a = (la : ⟨ isL a ⟩) → IsOrd a → IsCardinalL (a , la)
       → (a ∈ᵗ ω → ⊥₀) → InjL (prodL (a , la)) (a , la)
```

<!--en-->
The module `Step`{.Agda} takes a set `a`{.Agda}, the hypothesis `ih`{.Agda} for its members, and the four assumptions on `a`{.Agda}. The cardinality assumption is the exclusion of coded injections from `a`{.Agda} into any of its members, in the form used by the counting below.
<!--zh-->
模块 `Step`{.Agda} 接受集合 `a`{.Agda}、关于其成员的归纳假设 `ih`{.Agda}，以及对 `a`{.Agda} 的四条假设。基数假设是排除 `a`{.Agda} 到它任何成员的编码单射，写成下面的计数所用的形式。
<!--ja-->
モジュール `Step`{.Agda} は、集合 `a`{.Agda}、その要素についての仮定 `ih`{.Agda}、そして `a`{.Agda} についての四つの仮定をとる。基数であるという仮定は、`a`{.Agda} からその任意の要素への符号化された単射の排除であり、以下の数え上げで使われる形で述べられる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Step (a : V♯) (ih : (a' : V♯) → a' ∈ᵗ a → Goal a')
            (la : ⟨ isL a ⟩) (oa : IsOrd a) (carda : IsCardinalL (a , la))
            (a∉ω : a ∈ᵗ ω → ⊥₀) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The set `κ`{.Agda} is `a`{.Agda} together with its constructibility, so that internal constructions can be applied to it. Both modules of the earlier sections are opened at `κ`{.Agda}, which brings in the order on pairs of indices and the collapse of the product.
<!--zh-->
集合 `κ`{.Agda} 是 `a`{.Agda} 连同它的可构造性，这样就可以对它作内部构造。前面各节的两个模块都在 `κ`{.Agda} 处打开，由此引入指标有序对上的序和乘积的塌缩。
<!--ja-->
集合 `κ`{.Agda} は `a`{.Agda} にその構成可能性を添えたものであり、内部の構成を適用できる。前の節の二つのモジュールを `κ`{.Agda} で開き、添字の順序対の上の順序と積の崩壊を取り込む。
<!--/-->

```agda
  κ : S
  κ = a , la

  open Order κ oa
  open Coll κ oa
```

<!--en-->
Since `a`{.Agda} is not finite, it contains every finite ordinal.
<!--zh-->
因为 `a`{.Agda} 不是有限的，它包含每个有限序数。
<!--ja-->
`a`{.Agda} は有限でないので、すべての有限順序数を含む。
<!--/-->

```agda
  ω⊆a : (z : V♯) → z ∈ᵗ ω → z ∈ᵗ a
  ω⊆a = ω⊆ a oa a∉ω
```

<!--en-->
**Lemma** (`suc∈`{.Agda}) The cardinal `a`{.Agda} is closed under successors: if `m`{.Agda} belongs to `a`{.Agda}, so does its successor. By trichotomy the successor of `m`{.Agda} is below `a`{.Agda}, equal to `a`{.Agda}, or above `a`{.Agda}. We rule out the last two cases.
<!--zh-->
**引理** (`suc∈`{.Agda}) 基数 `a`{.Agda} 对后继封闭：若 `m`{.Agda} 属于 `a`{.Agda}，则它的后继也属于 `a`{.Agda}。由三分律，`m`{.Agda} 的后继低于 `a`{.Agda}、等于 `a`{.Agda} 或高于 `a`{.Agda}。我们排除后两种情形。
<!--ja-->
**補題** (`suc∈`{.Agda}) 基数 `a`{.Agda} は後者について閉じている。`m`{.Agda} が `a`{.Agda} に属するなら、その後者も `a`{.Agda} に属する。三分律により、`m`{.Agda} の後者は `a`{.Agda} より下にあるか、`a`{.Agda} に等しいか、`a`{.Agda} より上にある。後の二つを排除する。
<!--/-->

```agda
  suc∈ : (m : V♯) → m ∈ᵗ a → sucV m ∈ᵗ a
  suc∈ m m∈a = rec♯ ((sucV m ∈ a) .fst) ((sucV m ∈ a) .snd) go
    (ord-tri (sucV m) (suc-ord om) a oa)
    where
```

<!--en-->
**Proof** The set `m`{.Agda} is an ordinal, as a member of the ordinal `a`{.Agda}, and it is an element `mL`{.Agda} of `S`{.Agda}. The goal is a membership, hence null, so the trichotomy, a sheaf existential, can be opened.
<!--zh-->
**证明** 集合 `m`{.Agda} 是序数，因为它是序数 `a`{.Agda} 的成员，并且它是 `S`{.Agda} 的元素 `mL`{.Agda}。目标是成员关系，因而是零化命题，所以可以拆开三分律这个层化存在量化。
<!--ja-->
**証明** 集合 `m`{.Agda} は順序数 `a`{.Agda} の要素なので順序数であり、`S`{.Agda} の要素 `mL`{.Agda} である。目標は帰属であり零化命題なので、層化存在量化である三分律を開ける。
<!--/-->

```agda
    om : IsOrd m
    om = mem-ord {A = a} oa m m∈a

    mL : S
    mL = ordL m om
```

<!--en-->
The first case is the goal. In the second case the successor of `m`{.Agda} equals `a`{.Agda}, and we derive a contradiction by comparing `m`{.Agda} with `ω`{.Agda}. The statement is a refutation, so `absurd♯`{.Agda} applies to the trichotomy of `m`{.Agda} and `ω`{.Agda}.
<!--zh-->
第一种情形就是目标。在第二种情形，`m`{.Agda} 的后继等于 `a`{.Agda}，我们通过比较 `m`{.Agda} 与 `ω`{.Agda} 来导出矛盾。这个陈述是一个否定，所以 `absurd♯`{.Agda} 可作用于 `m`{.Agda} 与 `ω`{.Agda} 的三分律。
<!--ja-->
第一の場合は目標そのものである。第二の場合、`m`{.Agda} の後者が `a`{.Agda} に等しく、`m`{.Agda} を `ω`{.Agda} と比べて矛盾を導く。主張は反駁なので、`absurd♯`{.Agda} が `m`{.Agda} と `ω`{.Agda} の三分律に適用される。
<!--/-->

```agda
    go : (sucV m ∈ᵗ a) ⊎ ((sucV m ≡ a) ⊎ (a ∈ᵗ sucV m)) → sucV m ∈ᵗ a
    go (inl h) = h
    go (inr (inl e)) = ⊥₀-rec (absurd♯ fin (ord-tri m om ω ω-ord))
```

<!--en-->
If `m`{.Agda} belongs to `ω`{.Agda}, its successor does too (`ω-limit`{.Agda}), so `a`{.Agda} would be a member of `ω`{.Agda}, against the assumption.
<!--zh-->
若 `m`{.Agda} 属于 `ω`{.Agda}，它的后继也属于 `ω`{.Agda} (`ω-limit`{.Agda})，于是 `a`{.Agda} 属于 `ω`{.Agda}，与假设矛盾。
<!--ja-->
`m`{.Agda} が `ω`{.Agda} に属するなら、その後者も `ω`{.Agda} に属し (`ω-limit`{.Agda})、`a`{.Agda} が `ω`{.Agda} に属することになって、仮定に反する。
<!--/-->

```agda
      where
      fin : (m ∈ᵗ ω) ⊎ ((m ≡ ω) ⊎ (ω ∈ᵗ m)) → ⊥₀
      fin (inl m∈ω) = a∉ω (subst (_∈ᵗ ω) e (ω-limit m m∈ω))
```

<!--en-->
Otherwise `m`{.Agda} equals `ω`{.Agda} or contains it, so `m`{.Agda} is infinite. The shift defined above is then a coded injection of the successor of `mL`{.Agda} into `mL`{.Agda}. That successor is `κ`{.Agda}, so `κ`{.Agda} would inject into its member `m`{.Agda}, which the cardinality of `a`{.Agda} refutes.
<!--zh-->
否则 `m`{.Agda} 等于 `ω`{.Agda} 或包含 `ω`{.Agda}，于是 `m`{.Agda} 是无穷的。上面定义的移位就是 `mL`{.Agda} 的后继到 `mL`{.Agda} 的编码单射。该后继就是 `κ`{.Agda}，所以 `κ`{.Agda} 会注入它的成员 `m`{.Agda}，这与 `a`{.Agda} 是基数矛盾。
<!--ja-->
そうでなければ `m`{.Agda} は `ω`{.Agda} に等しいか `ω`{.Agda} を含むので、`m`{.Agda} は無限である。上で定義した移動は、`mL`{.Agda} の後者から `mL`{.Agda} への符号化された単射である。その後者は `κ`{.Agda} なので、`κ`{.Agda} が自分自身の要素 `m`{.Agda} へ注入されることになり、`a`{.Agda} が基数であることがそれを反駁する。
<!--/-->

```agda
      fin (inr r) =
        carda mL m∈a (subst (λ w → InjL w mL) sucL≡κ (Shift.injL mL om m∉ω))
        where
```

<!--en-->
The infiniteness of `m`{.Agda} is the refutation of its membership in `ω`{.Agda}, which we prove from the trichotomy of `m`{.Agda} and `ω`{.Agda}.
<!--zh-->
`m`{.Agda} 的无穷性就是对「`m`{.Agda} 属于 `ω`{.Agda}」的否定，我们由 `m`{.Agda} 与 `ω`{.Agda} 的三分律来证明它。
<!--ja-->
`m`{.Agda} が無限であることは、`m`{.Agda} が `ω`{.Agda} に属することの反駁であり、これを `m`{.Agda} と `ω`{.Agda} の三分律から証明する。
<!--/-->

```agda
        m∉ω : m ∈ᵗ ω → ⊥₀
        m∉ω h = rr r
```

<!--en-->
Equality with `ω`{.Agda} and membership of `ω`{.Agda} in `m`{.Agda} both lead to `ω`{.Agda} belonging to itself, by irreflexivity and the transitivity of the ordinal `ω`{.Agda}.
<!--zh-->
等于 `ω`{.Agda} 与 `ω`{.Agda} 属于 `m`{.Agda} 两种情形，由非自反性和序数 `ω`{.Agda} 的传递性，都推出 `ω`{.Agda} 属于自身。
<!--ja-->
`ω`{.Agda} に等しい場合と、`ω`{.Agda} が `m`{.Agda} に属する場合はどちらも、非反射性と順序数 `ω`{.Agda} の推移性により、`ω`{.Agda} が自分自身に属することを導く。
<!--/-->

```agda
          where
          rr : (m ≡ ω) ⊎ (ω ∈ᵗ m) → ⊥₀
          rr (inl e')  = ∈-irrefl ω (subst (_∈ᵗ ω) e' h)
          rr (inr ω∈m) = ∈-irrefl ω (ω-ord .fst ω∈m h)
```

<!--en-->
The identification of the successor of `mL`{.Agda} with `κ`{.Agda} is the equation `e`{.Agda} of underlying sets, lifted by `Σ≡Prop`{.Agda}.
<!--zh-->
`mL`{.Agda} 的后继与 `κ`{.Agda} 的等同，就是底层集合的等式 `e`{.Agda}，经 `Σ≡Prop`{.Agda} 提升。
<!--ja-->
`mL`{.Agda} の後者と `κ`{.Agda} の同一視は、基礎となる集合の等式 `e`{.Agda} を `Σ≡Prop`{.Agda} で持ち上げたものである。
<!--/-->

```agda
        sucL≡κ : sucʟ mL ≡ κ
        sucL≡κ = Σ≡Prop (λ v → (isL v) .snd) (sucʟ-fst mL ∙ e)
```

<!--en-->
The third case, in which `a`{.Agda} belongs to the successor of `m`{.Agda}, is impossible. A member of the successor either belongs to `m`{.Agda} or equals `m`{.Agda}, under a sheaf existential. The first alternative puts `a`{.Agda} into itself by the transitivity of `a`{.Agda}, and the second puts `m`{.Agda} into itself.
<!--zh-->
第三种情形，即 `a`{.Agda} 属于 `m`{.Agda} 的后继，是不可能的。后继的成员要么属于 `m`{.Agda}，要么等于 `m`{.Agda}，处于层化存在量化之下。第一种选择由 `a`{.Agda} 的传递性把 `a`{.Agda} 放进自身，第二种把 `m`{.Agda} 放进自身。
<!--ja-->
第三の場合、すなわち `a`{.Agda} が `m`{.Agda} の後者に属する場合は不可能である。後者の要素は `m`{.Agda} に属するか `m`{.Agda} に等しいかのいずれかで、層化存在量化の下にある。第一の選択肢は `a`{.Agda} の推移性により `a`{.Agda} を自分自身に入れ、第二は `m`{.Agda} を自分自身に入れる。
<!--/-->

```agda
    go (inr (inr h)) = ⊥₀-rec (absurd♯
      (⊎-rec (λ a∈m → ∈-irrefl a (oa .fst a∈m m∈a))
             (λ a≡m → ∈-irrefl m (subst (m ∈ᵗ_) a≡m m∈a)))
      (∈sucV→ h))
```

<!--en-->
**Lemma** (`prod-into`{.Agda}) Let `γ`{.Agda} be an infinite ordinal in `S`{.Agda} that is a member of `a`{.Agda}. Then the product of `γ`{.Agda} with itself injects into `γ`{.Agda}. The induction hypothesis is stated for cardinals only, so we pass through a cardinal representative of `γ`{.Agda}.
<!--zh-->
**引理** (`prod-into`{.Agda}) 设 `γ`{.Agda} 是 `S`{.Agda} 中属于 `a`{.Agda} 的无穷序数。则 `γ`{.Agda} 与自身的乘积注入 `γ`{.Agda}。归纳假设只对基数陈述，所以我们经过 `γ`{.Agda} 的基数代表。
<!--ja-->
**補題** (`prod-into`{.Agda}) `γ`{.Agda} を `S`{.Agda} の無限順序数で `a`{.Agda} の要素であるものとする。このとき `γ`{.Agda} とそれ自身の積は `γ`{.Agda} へ注入される。帰納法の仮定は基数についてだけ述べられているので、`γ`{.Agda} の基数代表を経由する。
<!--/-->

```agda
  prod-into : (γ : S) → IsOrd (γ .fst) → γ .fst ∈ᵗ a
            → (γ .fst ∈ᵗ ω → ⊥₀) → InjL (prodL γ) γ
```

<!--en-->
**Proof** The chapter on cardinal representatives provides, under a sheaf existential, a cardinal `μ`{.Agda} contained in `γ`{.Agda} with coded injections in both directions between `γ`{.Agda} and `μ`{.Agda}. The goal is a null proposition, so `rec♯`{.Agda} opens it.
<!--zh-->
**证明** 基数代表那一章在层化存在量化之下，给出包含在 `γ`{.Agda} 中的基数 `μ`{.Agda}，以及 `γ`{.Agda} 与 `μ`{.Agda} 之间两个方向的编码单射。目标是零化命题，所以 `rec♯`{.Agda} 拆开它。
<!--ja-->
**証明** 基数代表を扱った章は、層化存在量化の下で、`γ`{.Agda} に含まれる基数 `μ`{.Agda} と、`γ`{.Agda} と `μ`{.Agda} の間の両方向の符号化された単射を与える。目標は零化命題なので、`rec♯`{.Agda} がそれを開く。
<!--/-->

```agda
  prod-into γ oγ γ∈a γ∉ω = rec♯ ∥ Σ[ F ∶ S ] InjCode F (prodL γ) γ ∥♯ₚ[ ℓ ] (null∥∥♯ _)
    build (cardOf γ oγ)
    where
```

<!--en-->
The function `build`{.Agda} receives this data.
<!--zh-->
函数 `build`{.Agda} 接收这些数据。
<!--ja-->
関数 `build`{.Agda} がこのデータを受け取る。
<!--/-->

```agda
    build : Σ[ μ ∶ S ]
              ( IsOrd (μ .fst) × IsCardinalL μ
              × ((z : V♯) → z ∈ᵗ μ .fst → z ∈ᵗ γ .fst)
              × InjL γ μ × InjL μ γ )
          → InjL (prodL γ) γ
```

<!--en-->
The injection is a composition of three. The product of the injection of `γ`{.Agda} into `μ`{.Agda} (`prod-inj`{.Agda}) takes the product of `γ`{.Agda} into the product of `μ`{.Agda}. The induction hypothesis at `μ`{.Agda} takes the product of `μ`{.Agda} into `μ`{.Agda}. The injection of `μ`{.Agda} into `γ`{.Agda} returns to `γ`{.Agda}. Composition is `injl-trans`{.Agda}. The hypothesis at `μ`{.Agda} needs two facts, proved below: `μ`{.Agda} belongs to `a`{.Agda}, and `μ`{.Agda} is not finite.
<!--zh-->
这个单射是三个单射的复合。`γ`{.Agda} 到 `μ`{.Agda} 的单射的乘积 (`prod-inj`{.Agda}) 把 `γ`{.Agda} 的乘积送入 `μ`{.Agda} 的乘积。`μ`{.Agda} 处的归纳假设把 `μ`{.Agda} 的乘积送入 `μ`{.Agda}。`μ`{.Agda} 到 `γ`{.Agda} 的单射再回到 `γ`{.Agda}。复合用 `injl-trans`{.Agda}。`μ`{.Agda} 处的假设需要下面证明的两个事实：`μ`{.Agda} 属于 `a`{.Agda}，且 `μ`{.Agda} 不是有限的。
<!--ja-->
この単射は三つの単射の合成である。`γ`{.Agda} から `μ`{.Agda} への単射の積 (`prod-inj`{.Agda}) は、`γ`{.Agda} の積を `μ`{.Agda} の積へ送る。`μ`{.Agda} での帰納法の仮定は、`μ`{.Agda} の積を `μ`{.Agda} へ送る。`μ`{.Agda} から `γ`{.Agda} への単射は `γ`{.Agda} へ戻る。合成は `injl-trans`{.Agda} である。`μ`{.Agda} での仮定には、以下で証明する二つの事実、すなわち `μ`{.Agda} が `a`{.Agda} に属すること、`μ`{.Agda} が有限でないことが必要である。
<!--/-->

```agda
    build (μ , oμ , cardμ , μ⊆γ , γ↪μ , μ↪γ) =
      injl-trans (prodL γ) (prodL μ) γ (prod-inj γ μ γ↪μ)
        (injl-trans (prodL μ) μ γ (ih (μ .fst) μ∈a (μ .snd) oμ cardμ μ∉ω) μ↪γ)
      where
```

<!--en-->
The representative `μ`{.Agda} belongs to `a`{.Agda}. The proof compares `μ`{.Agda} with `γ`{.Agda} by trichotomy, and the goal is a membership, so the sheaf existential can be opened.
<!--zh-->
代表 `μ`{.Agda} 属于 `a`{.Agda}。证明用三分律把 `μ`{.Agda} 与 `γ`{.Agda} 比较，目标是成员关系，所以可以拆开层化存在量化。
<!--ja-->
代表 `μ`{.Agda} は `a`{.Agda} に属する。証明は `μ`{.Agda} を `γ`{.Agda} と三分律で比べる。目標は帰属なので、層化存在量化を開ける。
<!--/-->

```agda
      μ∈a : μ .fst ∈ᵗ a
      μ∈a = rec♯ ((μ .fst ∈ a) .fst) ((μ .fst ∈ a) .snd) go (ord-tri (μ .fst) oμ (γ .fst) oγ)
        where
```

<!--en-->
If `μ`{.Agda} belongs to `γ`{.Agda}, the transitivity of `a`{.Agda} carries it through `γ ∈ a`{.Agda}. If `μ`{.Agda} equals `γ`{.Agda}, the membership transports. The last alternative, `γ`{.Agda} belonging to `μ`{.Agda}, is impossible, because `μ`{.Agda} is contained in `γ`{.Agda}, which would put `γ`{.Agda} into itself.
<!--zh-->
若 `μ`{.Agda} 属于 `γ`{.Agda}，`a`{.Agda} 的传递性经 `γ ∈ a`{.Agda} 把它带入 `a`{.Agda}。若 `μ`{.Agda} 等于 `γ`{.Agda}，成员关系可以传输。最后一种可能，即 `γ`{.Agda} 属于 `μ`{.Agda}，是不可能的，因为 `μ`{.Agda} 包含在 `γ`{.Agda} 中，那会把 `γ`{.Agda} 放进自身。
<!--ja-->
`μ`{.Agda} が `γ`{.Agda} に属するなら、`a`{.Agda} の推移性が `γ ∈ a`{.Agda} を通してそれを運ぶ。`μ`{.Agda} が `γ`{.Agda} に等しければ、帰属が輸送される。最後の可能性、すなわち `γ`{.Agda} が `μ`{.Agda} に属する場合は不可能である。`μ`{.Agda} は `γ`{.Agda} に含まれるので、`γ`{.Agda} が自分自身に入ってしまうからである。
<!--/-->

```agda
        go : (μ .fst ∈ᵗ γ .fst) ⊎ ((μ .fst ≡ γ .fst) ⊎ (γ .fst ∈ᵗ μ .fst)) → μ .fst ∈ᵗ a
        go (inl h)       = oa .fst h γ∈a
        go (inr (inl e)) = subst (_∈ᵗ a) (sym e) γ∈a
        go (inr (inr h)) = ⊥₀-rec (∈-irrefl (γ .fst) (μ⊆γ (γ .fst) h))
```

<!--en-->
The representative `μ`{.Agda} is not finite. If it were, the injection of `γ`{.Agda} into `μ`{.Agda} would be a coded injection of an infinite ordinal into a finite one, which `no-fin`{.Agda} excludes.
<!--zh-->
代表 `μ`{.Agda} 不是有限的。若它是有限的，`γ`{.Agda} 到 `μ`{.Agda} 的单射就是无穷序数到有限序数的编码单射，而 `no-fin`{.Agda} 排除这种单射。
<!--ja-->
代表 `μ`{.Agda} は有限でない。有限だとすると、`γ`{.Agda} から `μ`{.Agda} への単射は無限順序数から有限順序数への符号化された単射となり、`no-fin`{.Agda} がそれを排除する。
<!--/-->

```agda
      μ∉ω : μ .fst ∈ᵗ ω → ⊥₀
      μ∉ω h = no-fin γ μ oγ γ∉ω h γ↪μ
```

<!--en-->
The collapse of the product has to be controlled segment by segment. For an index `p`{.Agda} of the product, the segment below it is the set of the indices `r`{.Agda} with `r ≺ p`{.Agda}. The collapse value `C.col p`{.Agda} consists of the collapse values of these indices. The datum `Seg p b`{.Agda} records, for a set `b`{.Agda}, a predecessor `r`{.Agda} of `p`{.Agda} whose collapse value is `b`{.Agda}.
<!--zh-->
乘积的塌缩必须逐段控制。对乘积的指标 `p`{.Agda}，它之下的段是满足 `r ≺ p`{.Agda} 的指标 `r`{.Agda} 之集。塌缩值 `C.col p`{.Agda} 由这些指标的塌缩值构成。数据 `Seg p b`{.Agda} 对集合 `b`{.Agda} 记录 `p`{.Agda} 的一个前驱 `r`{.Agda}，它的塌缩值是 `b`{.Agda}。
<!--ja-->
積の崩壊は切片ごとに制御しなければならない。積の添字 `p`{.Agda} について、その下の切片は `r ≺ p`{.Agda} をみたす添字 `r`{.Agda} の集合である。崩壊値 `C.col p`{.Agda} は、これらの添字の崩壊値からなる。データ `Seg p b`{.Agda} は、集合 `b`{.Agda} について、崩壊値が `b`{.Agda} である `p`{.Agda} の前者 `r`{.Agda} を記録する。
<!--/-->

```agda
  Seg : OT.Dom → V♯ → Type (ℓ-suc ℓ)
  Seg p b = Σ[ r ∶ OT.Dom ] ((r OT.≺ p) × (C.col r ≡ b))
```

<!--en-->
**Lemma** (`seg`{.Agda}) Every member `b`{.Agda} of the collapse value `C.col p`{.Agda} has such a predecessor as an actual element. The reflection `C.col-out`{.Agda} gives a predecessor only under a sheaf existential. The predecessor is unique, because the collapse is injective on indices, so `extract⟪⟫`{.Agda} returns it. The extraction needs a family of null propositions.
<!--zh-->
**引理** (`seg`{.Agda}) 塌缩值 `C.col p`{.Agda} 的每个成员 `b`{.Agda} 都有这样的前驱，并且是一个实际的元素。反射 `C.col-out`{.Agda} 只在层化存在量化之下给出前驱。前驱是唯一的，因为塌缩在指标上是单射，所以 `extract⟪⟫`{.Agda} 把它返回。提取需要一个取值于零化命题的族。
<!--ja-->
**補題** (`seg`{.Agda}) 崩壊値 `C.col p`{.Agda} のどの要素 `b`{.Agda} にも、そのような前者が実際の要素として存在する。反射 `C.col-out`{.Agda} が前者を与えるのは層化存在量化の下でだけである。前者は一意である。崩壊は添字の上で単射だからであり、そこで `extract⟪⟫`{.Agda} がそれを返す。取り出しには零化命題の族が要る。
<!--/-->

```agda
  seg : (p : OT.Dom) (b : V♯) → b ∈ᵗ C.col p → Seg p b
  seg p b h = extract⟪⟫ (P .fst) Φ nΦ uΦ (C.col-out p b h)
    where
```

<!--en-->
The two conditions on a candidate `r`{.Agda} are that `r`{.Agda} lies below `p`{.Agda}, and that its collapse value is `b`{.Agda}.
<!--zh-->
对候选的 `r`{.Agda} 有两个条件：`r`{.Agda} 低于 `p`{.Agda}，且它的塌缩值是 `b`{.Agda}。
<!--ja-->
候補 `r`{.Agda} についての条件は二つある。`r`{.Agda} が `p`{.Agda} より下にあること、そしてその崩壊値が `b`{.Agda} であることである。
<!--/-->

```agda
    Below : OT.Dom → hProp ℓ
    Below r = (r OT.≺ p) , OT.isProp≺ r p

    Hits : OT.Dom → hProp (ℓ-suc ℓ)
    Hits r = (C.col r ≡ b) , trunc (C.col r) b
```

<!--en-->
The family `Φ r`{.Agda} is their conjunction. Both conjuncts are null, the first by `OT.null≺`{.Agda} and the second as an equation in `V♯`{.Agda}, so the conjunction is null (`nΦ`{.Agda}).
<!--zh-->
族 `Φ r`{.Agda} 是它们的合取。两个合取支都是零化命题，前者由 `OT.null≺`{.Agda}，后者因为是 `V♯`{.Agda} 中的等式，所以合取是零化命题 (`nΦ`{.Agda})。
<!--ja-->
族 `Φ r`{.Agda} はそれらの連言である。二つの連言肢はどちらも零化命題である。一つ目は `OT.null≺`{.Agda} により、二つ目は `V♯`{.Agda} の等式であることによる。したがって、連言は零化命題である (`nΦ`{.Agda})。
<!--/-->

```agda
    Φ : OT.Dom → hProp (ℓ-suc ℓ)
    Φ r = (⟨ Below r ⟩ × ⟨ Hits r ⟩) , isProp× ⟨ Below r ⟩isProp ⟨ Hits r ⟩isProp

    nΦ : (r : OT.Dom) → isNull ℓ (Φ r)
    nΦ r = null× ℓ (Below r) (Hits r) (OT.null≺ r p) (nullPath (C.col r) b)
```

<!--en-->
Uniqueness is the injectivity of the collapse (`I.col-inj`{.Agda}): two indices with the same collapse value are equal.
<!--zh-->
唯一性是塌缩的单射性 (`I.col-inj`{.Agda})：塌缩值相同的两个指标相等。
<!--ja-->
一意性は崩壊の単射性 (`I.col-inj`{.Agda}) である。崩壊値が同じ二つの添字は等しい。
<!--/-->

```agda
    uΦ : (r r' : OT.Dom) → ⟨ Φ r ⟩ → ⟨ Φ r' ⟩ → r ≡ r'
    uΦ r r' u u' = I.col-inj r r' (u .snd ∙ sym (u' .snd))
```

<!--en-->
Let `mx p`{.Agda} be the larger of the two coordinates of the pair presented by `p`{.Agda}, and `mV p`{.Agda} the set it names. By the bounds `fst∈suc`{.Agda} and `snd∈suc`{.Agda}, every coordinate of a predecessor of `p`{.Agda} lies in the successor of `mV p`{.Agda}. This keeps all the segments below `p`{.Agda} inside the square of one set.
<!--zh-->
记 `mx p`{.Agda} 为 `p`{.Agda} 所呈现的有序对的两个坐标中较大者，`mV p`{.Agda} 为它所命名的集合。由界 `fst∈suc`{.Agda} 与 `snd∈suc`{.Agda}，`p`{.Agda} 的前驱的每个坐标都在 `mV p`{.Agda} 的后继中。这使 `p`{.Agda} 之下的所有段都保持在同一个集合的平方之内。
<!--ja-->
`mx p`{.Agda} を `p`{.Agda} が提示する順序対の二つの座標の大きい方とし、`mV p`{.Agda} をそれが指す集合とする。界 `fst∈suc`{.Agda} と `snd∈suc`{.Agda} により、`p`{.Agda} の前者の座標はすべて `mV p`{.Agda} の後者に属する。これにより、`p`{.Agda} の下にあるすべての切片が、一つの集合の平方の中にとどまる。
<!--/-->

```agda
  mx : OT.Dom → ⟪ K ⟫
  mx p = maxOrd (φ p .fst) (φ p .snd)

  mV : OT.Dom → V♯
  mV p = ↑ (mx p)
```

<!--en-->
**Lemma** (`seg-fst`{.Agda}) If `r ≺ p`{.Agda}, the set named by the first coordinate of `r`{.Agda} lies in the successor of `mV p`{.Agda}. The external comparison of `r`{.Agda} and `p`{.Agda} is available only under a sheaf existential, and the goal is a membership, so `rec♯`{.Agda} opens it and applies `fst∈suc`{.Agda}. The lemma is `opaque`{.Agda}.
<!--zh-->
**引理** (`seg-fst`{.Agda}) 若 `r ≺ p`{.Agda}，则 `r`{.Agda} 的第一个坐标所命名的集合在 `mV p`{.Agda} 的后继中。`r`{.Agda} 与 `p`{.Agda} 的外部比较只在层化存在量化之下可得，而目标是成员关系，所以 `rec♯`{.Agda} 拆开它并应用 `fst∈suc`{.Agda}。该引理是 `opaque`{.Agda} 的。
<!--ja-->
**補題** (`seg-fst`{.Agda}) `r ≺ p`{.Agda} なら、`r`{.Agda} の第一座標が指す集合は `mV p`{.Agda} の後者に属する。`r`{.Agda} と `p`{.Agda} の外部での比較は層化存在量化の下でしか得られず、目標は帰属なので、`rec♯`{.Agda} がそれを開いて `fst∈suc`{.Agda} を適用する。この補題は `opaque`{.Agda} である。
<!--/-->

```agda
  opaque
    seg-fst : (p r : OT.Dom) → r OT.≺ p → ↑ (φ r .fst) ∈ᵗ sucV (mV p)
    seg-fst p r k = rec♯ ((↑ (φ r .fst) ∈ sucV (mV p)) .fst) ((↑ (φ r .fst) ∈ sucV (mV p)) .snd)
      (fst∈suc (φ r) (φ p)) (≺-fwd r p k)
```

<!--en-->
**Lemma** (`seg-snd`{.Agda}) The same holds for the second coordinate, by `snd∈suc`{.Agda}.
<!--zh-->
**引理** (`seg-snd`{.Agda}) 第二个坐标同样成立，由 `snd∈suc`{.Agda} 得出。
<!--ja-->
**補題** (`seg-snd`{.Agda}) 第二座標についても同じことが成り立ち、`snd∈suc`{.Agda} による。
<!--/-->

```agda
    seg-snd : (p r : OT.Dom) → r OT.≺ p → ↑ (φ r .snd) ∈ᵗ sucV (mV p)
    seg-snd p r k = rec♯ ((↑ (φ r .snd) ∈ sucV (mV p)) .fst) ((↑ (φ r .snd) ∈ sucV (mV p)) .snd)
      (snd∈suc (φ r) (φ p)) (≺-fwd r p k)
```

<!--en-->
**Construction** (`gfin`{.Agda}) The common carrier of the coordinates of the predecessors of `p`{.Agda} is the successor of `mV p`{.Agda}. If `mV p`{.Agda} is finite, this carrier is a finite ordinal.
<!--zh-->
**构造** (`gfin`{.Agda}) `p`{.Agda} 的前驱的坐标的共同载体，是 `mV p`{.Agda} 的后继。若 `mV p`{.Agda} 是有限的，这个载体就是有限序数。
<!--ja-->
**構成** (`gfin`{.Agda}) `p`{.Agda} の前者たちの座標の共通の台は、`mV p`{.Agda} の後者である。`mV p`{.Agda} が有限なら、この台は有限順序数である。
<!--/-->

```agda
  gfin : OT.Dom → V♯
  gfin p = sucV (mV p)
```

<!--en-->
**Construction** (`h`{.Agda}) For a predecessor `r`{.Agda} of `p`{.Agda}, the two bounds select two indices in the presentation of `gfin p`{.Agda}, and `h p r`{.Agda} is the pair of these indices. It codes `r`{.Agda} inside the square of `gfin p`{.Agda}. The construction is `opaque`{.Agda}.
<!--zh-->
**构造** (`h`{.Agda}) 对 `p`{.Agda} 的前驱 `r`{.Agda}，两个界在 `gfin p`{.Agda} 的呈现中选出两个指标，`h p r`{.Agda} 就是这两个指标的有序对。它把 `r`{.Agda} 编码在 `gfin p`{.Agda} 的平方之中。该构造是 `opaque`{.Agda} 的。
<!--ja-->
**構成** (`h`{.Agda}) `p`{.Agda} の前者 `r`{.Agda} について、二つの界が `gfin p`{.Agda} の提示の二つの添字を選び、`h p r`{.Agda} はこの二つの添字の順序対である。これは `r`{.Agda} を `gfin p`{.Agda} の平方の中に符号化する。この構成は `opaque`{.Agda} である。
<!--/-->

```agda
  opaque
    h : (p r : OT.Dom) (k : r OT.≺ p) → ⟪ gfin p ⟫ × ⟪ gfin p ⟫
    h p r k = ∈-asFiber {v = gfin p} (seg-fst p r k) .fst , ∈-asFiber {v = gfin p} (seg-snd p r k) .fst
```

<!--en-->
**Lemma** (`h-fst`{.Agda}) If two codes `h p r`{.Agda} and `h p r'`{.Agda} agree, so do their first indices.
<!--zh-->
**引理** (`h-fst`{.Agda}) 若两个编码 `h p r`{.Agda} 与 `h p r'`{.Agda} 相等，则它们的第一个指标相等。
<!--ja-->
**補題** (`h-fst`{.Agda}) 二つの符号 `h p r`{.Agda} と `h p r'`{.Agda} が等しければ、それらの第一の添字も等しい。
<!--/-->

```agda
    h-fst : (p r r' : OT.Dom) (k : r OT.≺ p) (k' : r' OT.≺ p)
          → h p r k ≡ h p r' k'
          → ∈-asFiber {v = gfin p} (seg-fst p r k) .fst ≡ ∈-asFiber {v = gfin p} (seg-fst p r' k') .fst
    h-fst p r r' k k' e = cong (λ p → p .fst) e
```

<!--en-->
**Lemma** (`h-snd`{.Agda}) Likewise for the second indices. Equality of fibre pairs controls both components separately.
<!--zh-->
**引理** (`h-snd`{.Agda}) 第二个指标同理。纤维有序对的相等分别控制两个分量。
<!--ja-->
**補題** (`h-snd`{.Agda}) 第二の添字についても同様である。ファイバーの対の等しさは、二つの成分を別々に制御する。
<!--/-->

```agda
    h-snd : (p r r' : OT.Dom) (k : r OT.≺ p) (k' : r' OT.≺ p)
          → h p r k ≡ h p r' k'
          → ∈-asFiber {v = gfin p} (seg-snd p r k) .fst ≡ ∈-asFiber {v = gfin p} (seg-snd p r' k') .fst
    h-snd p r r' k k' e = cong (λ p → p .snd) e
```

<!--en-->
**Lemma** (`step-e1`{.Agda}) Equal codes give equal first coordinates of `φ r`{.Agda} and `φ r'`{.Agda}. Equal indices in the presentation of `gfin p`{.Agda} name equal sets (`fiber-inj`{.Agda}), and the naming of `K`{.Agda} is injective (`↪-inj`{.Agda}).
<!--zh-->
**引理** (`step-e1`{.Agda}) 相等的编码给出 `φ r`{.Agda} 与 `φ r'`{.Agda} 相等的第一个坐标。`gfin p`{.Agda} 的呈现中相等的指标命名相等的集合 (`fiber-inj`{.Agda})，而 `K`{.Agda} 的命名是单射 (`↪-inj`{.Agda})。
<!--ja-->
**補題** (`step-e1`{.Agda}) 符号が等しければ、`φ r`{.Agda} と `φ r'`{.Agda} の第一座標も等しい。`gfin p`{.Agda} の提示の等しい添字は等しい集合を指し (`fiber-inj`{.Agda})、`K`{.Agda} の命名は単射である (`↪-inj`{.Agda})。
<!--/-->

```agda
  step-e1 : (p r r' : OT.Dom) (k : r OT.≺ p) (k' : r' OT.≺ p)
          → h p r k ≡ h p r' k' → φ r .fst ≡ φ r' .fst
  step-e1 p r r' k k' e =
    ↪-inj {v = K} (fiber-inj (gfin p) (seg-fst p r k) (seg-fst p r' k') (h-fst p r r' k k' e))
```

<!--en-->
**Lemma** (`step-e2`{.Agda}) The same for the second coordinates.
<!--zh-->
**引理** (`step-e2`{.Agda}) 第二个坐标同理。
<!--ja-->
**補題** (`step-e2`{.Agda}) 第二座標についても同じである。
<!--/-->

```agda
  step-e2 : (p r r' : OT.Dom) (k : r OT.≺ p) (k' : r' OT.≺ p)
          → h p r k ≡ h p r' k' → φ r .snd ≡ φ r' .snd
  step-e2 p r r' k k' e =
    ↪-inj {v = K} (fiber-inj (gfin p) (seg-snd p r k) (seg-snd p r' k') (h-snd p r r' k k' e))
```

<!--en-->
**Lemma** (`step-inj`{.Agda}) The coding of the predecessors of `p`{.Agda} is injective. Equal codes give equal coordinates, the pair of coordinates is equal by `pair≡`{.Agda}, and the injectivity of `φ`{.Agda} gives `r ≡ r'`{.Agda}.
<!--zh-->
**引理** (`step-inj`{.Agda}) `p`{.Agda} 的前驱的编码是单射。相等的编码给出相等的坐标，坐标的有序对由 `pair≡`{.Agda} 相等，`φ`{.Agda} 的单射性给出 `r ≡ r'`{.Agda}。
<!--ja-->
**補題** (`step-inj`{.Agda}) `p`{.Agda} の前者たちの符号化は単射である。符号が等しければ座標が等しく、座標の対は `pair≡`{.Agda} によって等しく、`φ`{.Agda} の単射性が `r ≡ r'`{.Agda} を与える。
<!--/-->

```agda
  step-inj : (p r r' : OT.Dom) (k : r OT.≺ p) (k' : r' OT.≺ p)
           → h p r k ≡ h p r' k' → r ≡ r'
  step-inj p r r' k k' e =
    φ-inj r r' (pair≡ (step-e1 p r r' k k' e) (step-e2 p r r' k k' e))
```

<!--en-->
**Lemma** (`col-fin`{.Agda}) If the larger coordinate of `p`{.Agda} is finite, so is the collapse value of `p`{.Agda}. By trichotomy the collapse value is in `ω`{.Agda}, equal to `ω`{.Agda}, or above it, and the goal is null.
<!--zh-->
**引理** (`col-fin`{.Agda}) 若 `p`{.Agda} 的较大坐标是有限的，则 `p`{.Agda} 的塌缩值也是有限的。由三分律，塌缩值在 `ω`{.Agda} 中、等于 `ω`{.Agda}，或高于 `ω`{.Agda}，而目标是零化命题。
<!--ja-->
**補題** (`col-fin`{.Agda}) `p`{.Agda} の大きい方の座標が有限なら、`p`{.Agda} の崩壊値も有限である。三分律により、崩壊値は `ω`{.Agda} に属するか、`ω`{.Agda} に等しいか、その上にあり、目標は零化命題である。
<!--/-->

```agda
  col-fin : (p : OT.Dom) → mV p ∈ᵗ ω → C.col p ∈ᵗ ω
  col-fin p m∈ω = rec♯ ((C.col p ∈ ω) .fst) ((C.col p ∈ ω) .snd) go
    (ord-tri (C.col p) (C.col-ord p) ω ω-ord)
```

<!--en-->
**Proof** Let `g`{.Agda} be the successor of the finite ordinal `mV p`{.Agda}.
<!--zh-->
**证明** 设 `g`{.Agda} 是有限序数 `mV p`{.Agda} 的后继。
<!--ja-->
**証明** `g`{.Agda} を有限順序数 `mV p`{.Agda} の後者とする。
<!--/-->

```agda
    where
    g : V♯
    g = sucV (mV p)
```

<!--en-->
By the limit property of `ω`{.Agda}, the set `g`{.Agda} belongs to `ω`{.Agda}, so it is a finite ordinal.
<!--zh-->
由 `ω`{.Agda} 的极限性质，集合 `g`{.Agda} 属于 `ω`{.Agda}，因而是有限序数。
<!--ja-->
`ω`{.Agda} の極限の性質により、集合 `g`{.Agda} は `ω`{.Agda} に属し、したがって有限順序数である。
<!--/-->

```agda
    g∈ω : g ∈ᵗ ω
    g∈ω = ω-limit (mV p) m∈ω
```

<!--en-->
The collapse value cannot contain `ω`{.Agda}. Assume it does. Then every index of `ω`{.Agda} names a member of the collapse value, and `seg`{.Agda} gives the unique predecessor `s x`{.Agda} of `p`{.Agda} whose collapse value is that member. We build an injection of `ω`{.Agda} into the square of the finite ordinal `g`{.Agda}, against `finite-excl-ω`{.Agda}.
<!--zh-->
塌缩值不可能包含 `ω`{.Agda}。假设它包含。则 `ω`{.Agda} 的每个指标命名塌缩值的一个成员，`seg`{.Agda} 给出 `p`{.Agda} 的唯一前驱 `s x`{.Agda}，其塌缩值就是该成员。我们构造 `ω`{.Agda} 到有限序数 `g`{.Agda} 的平方的单射，与 `finite-excl-ω`{.Agda} 矛盾。
<!--ja-->
崩壊値が `ω`{.Agda} を含むことはない。含むと仮定する。すると `ω`{.Agda} の各添字は崩壊値の要素を指し、`seg`{.Agda} は、崩壊値がその要素である `p`{.Agda} の一意な前者 `s x`{.Agda} を与える。`ω`{.Agda} から有限順序数 `g`{.Agda} の平方への単射を作り、`finite-excl-ω`{.Agda} に反することを示す。
<!--/-->

```agda
    refute : ((z : V♯) → z ∈ᵗ ω → z ∈ᵗ C.col p) → ⊥₀
    refute sub = finite-excl-ω g g∈ω f f-inj
      where
```

<!--en-->
The predecessor of `p`{.Agda} attached to an index `x`{.Agda} of `ω`{.Agda} is `s x`{.Agda}.
<!--zh-->
与 `ω`{.Agda} 的指标 `x`{.Agda} 相连的 `p`{.Agda} 的前驱是 `s x`{.Agda}。
<!--ja-->
`ω`{.Agda} の添字 `x`{.Agda} に対応する `p`{.Agda} の前者が `s x`{.Agda} である。
<!--/-->

```agda
      s : (x : ⟪ ω ⟫) → Seg p (⟪ ω ⟫↪ x)
      s x = seg p (⟪ ω ⟫↪ x) (sub (⟪ ω ⟫↪ x) (member ω x))
```

<!--en-->
The map `f`{.Agda} sends `x`{.Agda} to the code of this predecessor in the square of `g`{.Agda}.
<!--zh-->
映射 `f`{.Agda} 把 `x`{.Agda} 送到这个前驱在 `g`{.Agda} 的平方中的编码。
<!--ja-->
写像 `f`{.Agda} は `x`{.Agda} を、この前者の `g`{.Agda} の平方の中での符号へ送る。
<!--/-->

```agda
      f : ⟪ ω ⟫ → ⟪ g ⟫ × ⟪ g ⟫
      f x = h p (s x .fst) (s x .snd .fst)
```

<!--en-->
The map `f`{.Agda} is injective. Compose three equations: the collapse value of the predecessor `s x`{.Agda} is the member named by `x`{.Agda}; the predecessors `s x`{.Agda} and `s y`{.Agda} are equal by `step-inj`{.Agda}; and the collapse value of `s y`{.Agda} is the member named by `y`{.Agda}. The injectivity of the naming of `ω`{.Agda} concludes.
<!--zh-->
映射 `f`{.Agda} 是单射。复合三条等式：前驱 `s x`{.Agda} 的塌缩值是 `x`{.Agda} 所命名的成员；前驱 `s x`{.Agda} 与 `s y`{.Agda} 由 `step-inj`{.Agda} 相等；`s y`{.Agda} 的塌缩值是 `y`{.Agda} 所命名的成员。`ω`{.Agda} 的命名的单射性给出结论。
<!--ja-->
写像 `f`{.Agda} は単射である。三つの等式を合成する。前者 `s x`{.Agda} の崩壊値は `x`{.Agda} が指す要素である。前者 `s x`{.Agda} と `s y`{.Agda} は `step-inj`{.Agda} によって等しい。`s y`{.Agda} の崩壊値は `y`{.Agda} が指す要素である。`ω`{.Agda} の命名の単射性が結論を与える。
<!--/-->

```agda
      f-inj : (x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y
      f-inj x y e = ↪-inj {v = ω}
        (sym (s x .snd .snd)
         ∙ cong C.col (step-inj p (s x .fst) (s y .fst) (s x .snd .fst) (s y .snd .fst) e)
         ∙ s y .snd .snd)
```

<!--en-->
Trichotomy now finishes the proof. If the collapse value is in `ω`{.Agda}, that is the claim. If it equals `ω`{.Agda}, or if `ω`{.Agda} belongs to it and the transitivity of the ordinal moves every member of `ω`{.Agda} into it, then the collapse value contains `ω`{.Agda}, which was refuted.
<!--zh-->
现在由三分律完成证明。若塌缩值在 `ω`{.Agda} 中，这就是所要的结论。若它等于 `ω`{.Agda}，或者 `ω`{.Agda} 属于它而该序数的传递性把 `ω`{.Agda} 的每个成员移入其中，则塌缩值包含 `ω`{.Agda}，而这已被否定。
<!--ja-->
三分律で証明が終わる。崩壊値が `ω`{.Agda} に属するなら、それが主張である。`ω`{.Agda} に等しいか、`ω`{.Agda} がそれに属し順序数の推移性が `ω`{.Agda} のすべての要素をその中へ移すなら、崩壊値は `ω`{.Agda} を含むことになり、これは反駁された。
<!--/-->

```agda
    go : (C.col p ∈ᵗ ω) ⊎ ((C.col p ≡ ω) ⊎ (ω ∈ᵗ C.col p)) → C.col p ∈ᵗ ω
    go (inl k)         = k
    go (inr (inl e))   = ⊥₀-rec (refute (λ z z∈ω → subst (z ∈ᵗ_) (sym e) z∈ω))
    go (inr (inr ω∈c)) = ⊥₀-rec (refute (λ z z∈ω → C.col-ord p .fst z∈ω ω∈c))
```

<!--en-->
For an infinite maximal coordinate, the segment below `p`{.Agda} is controlled by an inverse of the collapse. The submodule `Inv`{.Agda} fixes an index `p`{.Agda}, a set `g`{.Agda}, and bounds saying that all the coordinates of the predecessors of `p`{.Agda} lie in `g`{.Agda}. It yields an injection of the collapse value of `p`{.Agda} into the product of `g`{.Agda}: each member of the collapse value returns to its unique predecessor, and the predecessor to its pair of coordinates.
<!--zh-->
当最大坐标是无穷的，`p`{.Agda} 之下的段由塌缩的逆来控制。子模块 `Inv`{.Agda} 固定一个指标 `p`{.Agda}、一个集合 `g`{.Agda}，以及说明 `p`{.Agda} 的前驱的所有坐标都在 `g`{.Agda} 中的界。它给出 `p`{.Agda} 的塌缩值到 `g`{.Agda} 的乘积的单射：塌缩值的每个成员回到它唯一的前驱，前驱再回到它的坐标有序对。
<!--ja-->
最大の座標が無限の場合、`p`{.Agda} の下にある切片は崩壊の逆写像で制御される。部分モジュール `Inv`{.Agda} は、添字 `p`{.Agda}、集合 `g`{.Agda}、そして `p`{.Agda} の前者たちの座標がすべて `g`{.Agda} に属するという界を固定する。それは、`p`{.Agda} の崩壊値から `g`{.Agda} の積への単射を与える。崩壊値の各要素はその一意な前者へ戻り、前者はその座標の順序対へ戻る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Inv (p : OT.Dom) (g : S)
             (bfst : (r : OT.Dom) → r OT.≺ p → ↑ (φ r .fst) ∈ᵗ g .fst)
             (bsnd : (r : OT.Dom) → r OT.≺ p → ↑ (φ r .snd) ∈ᵗ g .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The inverse needs two things. The first is the preimage `pre`{.Agda} of a member `x`{.Agda} of the collapse value, which is the predecessor given by `seg`{.Agda}.
<!--zh-->
这个逆需要两样东西。第一样是塌缩值的成员 `x`{.Agda} 的原像 `pre`{.Agda}，它是 `seg`{.Agda} 给出的前驱。
<!--ja-->
逆写像には二つのものが要る。第一は崩壊値の要素 `x`{.Agda} の原像 `pre`{.Agda} であり、それは `seg`{.Agda} が与える前者である。
<!--/-->

```agda
    private
      pre : (x : S) → x .fst ∈ᵗ C.col p → Σ[ r ∶ OT.Dom ] (C.col r ≡ x .fst)
      pre x mx = seg p (x .fst) mx .fst , seg p (x .fst) mx .snd .snd
```

<!--en-->
The second is the bound `bound`{.Agda}: the code of this predecessor, the coded pair of its coordinates, lies in the product of `g`{.Agda}.
<!--zh-->
第二样是界 `bound`{.Agda}：这个前驱的编码，即它的坐标的编码有序对，在 `g`{.Agda} 的乘积中。
<!--ja-->
第二は界 `bound`{.Agda} であり、この前者の符号、すなわちその座標の符号化された順序対が `g`{.Agda} の積の中にある。
<!--/-->

```agda
      bound : (x : S) (mx : x .fst ∈ᵗ C.col p) → OT.↪ (pre x mx .fst) ∈ᵗ (prodL g) .fst
```

<!--en-->
This follows from the two bounds on the coordinates, by `prodL-in`{.Agda} and the equation `φ-eq`{.Agda}.
<!--zh-->
这由关于坐标的两个界，经 `prodL-in`{.Agda} 与等式 `φ-eq`{.Agda} 得出。
<!--ja-->
これは座標についての二つの界から、`prodL-in`{.Agda} と等式 `φ-eq`{.Agda} によって従う。
<!--/-->

```agda
      bound x mx = subst (_∈ᵗ (prodL g) .fst) (sym (φ-eq (seg p (x .fst) mx .fst)))
        (prodL-in g (upK (φ (seg p (x .fst) mx .fst) .fst))
                    (upK (φ (seg p (x .fst) mx .fst) .snd))
                    (bfst _ (seg p (x .fst) mx .snd .fst))
                    (bsnd _ (seg p (x .fst) mx .snd .fst)))
```

<!--en-->
The inverse of the collapse, as a definable map from the collapse value of `p`{.Agda} to the product of `g`{.Agda}, comes from the module `Inverse`{.Agda} of the order-type construction. It yields the coded injection `injL`{.Agda}, which is the only part used below.
<!--zh-->
塌缩的逆，作为从 `p`{.Agda} 的塌缩值到 `g`{.Agda} 的乘积的可定义映射，来自序型构造的模块 `Inverse`{.Agda}。它给出编码单射 `injL`{.Agda}，下面用到的只有这一部分。
<!--ja-->
崩壊の逆写像は、`p`{.Agda} の崩壊値から `g`{.Agda} の積への定義可能な写像として、順序型の構成のモジュール `Inverse`{.Agda} から得られる。それは符号化された単射 `injL`{.Agda} を与え、以下で使うのはこの部分だけである。
<!--/-->

```agda
    open I.Inverse (C.colʟ p) (prodL g) pre bound public
      using ( fn; graph; at; only; M; inj; injL ) renaming ( SourceMem to Mem )
```

</div>
</details>

<!--en-->
**Lemma** (`colIn`{.Agda}) Every collapse value lies in `a`{.Agda}. Compare the larger coordinate `mV p`{.Agda} with `ω`{.Agda} by trichotomy. The goal is a membership, so the sheaf existential can be opened.
<!--zh-->
**引理** (`colIn`{.Agda}) 每个塌缩值都属于 `a`{.Agda}。用三分律把较大坐标 `mV p`{.Agda} 与 `ω`{.Agda} 比较。目标是成员关系，所以可以拆开层化存在量化。
<!--ja-->
**補題** (`colIn`{.Agda}) すべての崩壊値は `a`{.Agda} に属する。大きい方の座標 `mV p`{.Agda} を `ω`{.Agda} と三分律で比べる。目標は帰属なので、層化存在量化を開ける。
<!--/-->

```agda
  colIn : (p : OT.Dom) → C.col p ∈ᵗ a
  colIn p = rec♯ ((C.col p ∈ a) .fst) ((C.col p ∈ a) .snd) go (ord-tri (mV p) (ord↑ (mx p)) ω ω-ord)
    where
```

<!--en-->
**Proof** If `mV p`{.Agda} is in `ω`{.Agda}, the collapse value is finite by `col-fin`{.Agda}, and `ω`{.Agda} is contained in `a`{.Agda}. Otherwise `mV p`{.Agda} is not finite, and the comparison of the collapse value with `a`{.Agda} is made by a further trichotomy.
<!--zh-->
**证明** 若 `mV p`{.Agda} 在 `ω`{.Agda} 中，由 `col-fin`{.Agda} 塌缩值是有限的，而 `ω`{.Agda} 包含在 `a`{.Agda} 中。否则 `mV p`{.Agda} 不是有限的，塌缩值与 `a`{.Agda} 的比较通过再一次三分律进行。
<!--ja-->
**証明** `mV p`{.Agda} が `ω`{.Agda} にあれば、`col-fin`{.Agda} により崩壊値は有限であり、`ω`{.Agda} は `a`{.Agda} に含まれる。そうでなければ `mV p`{.Agda} は有限でなく、崩壊値と `a`{.Agda} の比較は、もう一度三分律で行う。
<!--/-->

```agda
    go : (mV p ∈ᵗ ω) ⊎ ((mV p ≡ ω) ⊎ (ω ∈ᵗ mV p)) → C.col p ∈ᵗ a
    go (inl m∈ω) = ω⊆a (C.col p) (col-fin p m∈ω)
    go (inr inf) = rec♯ ((C.col p ∈ a) .fst) ((C.col p ∈ a) .snd) go'
      (ord-tri (C.col p) (C.col-ord p) a oa)
```

<!--en-->
In the infinite case we first see that `mV p`{.Agda} is not in `ω`{.Agda}. The refutation is by cases on the trichotomy.
<!--zh-->
在无穷的情形，我们先说明 `mV p`{.Agda} 不在 `ω`{.Agda} 中。否定通过对三分律的情形分析进行。
<!--ja-->
無限の場合、まず `mV p`{.Agda} が `ω`{.Agda} にないことを見る。反駁は三分律の場合分けによる。
<!--/-->

```agda
      where
      m∉ω : mV p ∈ᵗ ω → ⊥₀
      m∉ω h = rr inf
```

<!--en-->
Equality with `ω`{.Agda} and membership of `ω`{.Agda} in `mV p`{.Agda} both put `ω`{.Agda} into itself, by irreflexivity and the transitivity of the ordinal `ω`{.Agda}.
<!--zh-->
等于 `ω`{.Agda} 与 `ω`{.Agda} 属于 `mV p`{.Agda} 两种情形，由非自反性和序数 `ω`{.Agda} 的传递性，都把 `ω`{.Agda} 放进自身。
<!--ja-->
`ω`{.Agda} に等しい場合も、`ω`{.Agda} が `mV p`{.Agda} に属する場合も、非反射性と順序数 `ω`{.Agda} の推移性により、`ω`{.Agda} が自分自身に入る。
<!--/-->

```agda
        where
        rr : (mV p ≡ ω) ⊎ (ω ∈ᵗ mV p) → ⊥₀
        rr (inl e)   = ∈-irrefl ω (subst (_∈ᵗ ω) e h)
        rr (inr ω∈m) = ∈-irrefl ω (ω-ord .fst ω∈m h)
```

<!--en-->
The carrier `g`{.Agda} is the successor of `mV p`{.Agda}. It is an ordinal, since `mV p`{.Agda} is a member of the ordinal `κ`{.Agda}.
<!--zh-->
载体 `g`{.Agda} 是 `mV p`{.Agda} 的后继。因为 `mV p`{.Agda} 是序数 `κ`{.Agda} 的成员，它是序数。
<!--ja-->
台 `g`{.Agda} は `mV p`{.Agda} の後者である。`mV p`{.Agda} は順序数 `κ`{.Agda} の要素なので、`g`{.Agda} は順序数である。
<!--/-->

```agda
      g : V♯
      g = sucV (mV p)

      og : IsOrd g
      og = suc-ord (ord↑ (mx p))
```

<!--en-->
The set `gL`{.Agda} is the corresponding element of `S`{.Agda}.
<!--zh-->
集合 `gL`{.Agda} 是 `S`{.Agda} 中对应的元素。
<!--ja-->
集合 `gL`{.Agda} は `S`{.Agda} の対応する要素である。
<!--/-->

```agda
      gL : S
      gL = ordL g og
```

<!--en-->
The carrier belongs to `a`{.Agda} by `suc∈`{.Agda}, since `mV p`{.Agda} is a member of `κ`{.Agda}.
<!--zh-->
载体属于 `a`{.Agda}，由 `suc∈`{.Agda} 得出，因为 `mV p`{.Agda} 是 `κ`{.Agda} 的成员。
<!--ja-->
台は、`mV p`{.Agda} が `κ`{.Agda} の要素なので、`suc∈`{.Agda} により `a`{.Agda} に属する。
<!--/-->

```agda
      g∈a : g ∈ᵗ a
      g∈a = suc∈ (mV p) (member K (mx p))
```

<!--en-->
The carrier is not finite: if `g`{.Agda} were in `ω`{.Agda}, then `mV p`{.Agda}, a member of `g`{.Agda}, would be in `ω`{.Agda} by the transitivity of `ω`{.Agda}, which was refuted.
<!--zh-->
载体不是有限的：若 `g`{.Agda} 在 `ω`{.Agda} 中，则作为 `g`{.Agda} 的成员的 `mV p`{.Agda} 由 `ω`{.Agda} 的传递性也在 `ω`{.Agda} 中，而这已被否定。
<!--ja-->
台は有限でない。`g`{.Agda} が `ω`{.Agda} にあるとすると、`g`{.Agda} の要素である `mV p`{.Agda} が `ω`{.Agda} の推移性により `ω`{.Agda} に入ることになり、これは反駁された。
<!--/-->

```agda
      g∉ω : g ∈ᵗ ω → ⊥₀
      g∉ω h = m∉ω (ω-ord .fst (self∈sucV (mV p)) h)
```

<!--en-->
For every predecessor of `p`{.Agda}, the bounds `seg-fst`{.Agda} and `seg-snd`{.Agda} place both coordinates in `g`{.Agda}. The module `Inv`{.Agda} therefore gives a coded injection of the collapse value of `p`{.Agda} into the product of `gL`{.Agda}.
<!--zh-->
对 `p`{.Agda} 的每个前驱，界 `seg-fst`{.Agda} 与 `seg-snd`{.Agda} 把两个坐标都放入 `g`{.Agda}。于是模块 `Inv`{.Agda} 给出 `p`{.Agda} 的塌缩值到 `gL`{.Agda} 的乘积的编码单射。
<!--ja-->
`p`{.Agda} のどの前者についても、界 `seg-fst`{.Agda} と `seg-snd`{.Agda} が二つの座標を `g`{.Agda} に入れる。したがってモジュール `Inv`{.Agda} は、`p`{.Agda} の崩壊値から `gL`{.Agda} の積への符号化された単射を与える。
<!--/-->

```agda
      module IV = Inv p gL (seg-fst p) (seg-snd p) using (injL)
```

<!--en-->
Composing it with `prod-into`{.Agda}, which applies the induction through a cardinal representative of `gL`{.Agda}, injects the collapse value of `p`{.Agda} into `gL`{.Agda}.
<!--zh-->
把它与 `prod-into`{.Agda} 复合，后者通过 `gL`{.Agda} 的基数代表应用归纳，就得到 `p`{.Agda} 的塌缩值到 `gL`{.Agda} 的单射。
<!--ja-->
これを `prod-into`{.Agda} と合成すると、`p`{.Agda} の崩壊値が `gL`{.Agda} へ注入される。`prod-into`{.Agda} は `gL`{.Agda} の基数代表を通して帰納法を適用する。
<!--/-->

```agda
      col↪g : InjL (C.colʟ p) gL
      col↪g = injl-trans (C.colʟ p) (prodL gL) gL IV.injL (prod-into gL og g∈a g∉ω)
```

<!--en-->
If `a`{.Agda} were contained in the collapse value, the inclusion would compose with this injection to give a coded injection of `κ`{.Agda} into its own member `gL`{.Agda}, which the cardinality of `a`{.Agda} refutes.
<!--zh-->
若 `a`{.Agda} 包含在塌缩值中，这个包含与上述单射复合，就得到 `κ`{.Agda} 到它自己的成员 `gL`{.Agda} 的编码单射，这与 `a`{.Agda} 是基数矛盾。
<!--ja-->
`a`{.Agda} が崩壊値に含まれるとすると、その包含はこの単射と合成されて、`κ`{.Agda} から自分自身の要素 `gL`{.Agda} への符号化された単射を与えるが、`a`{.Agda} が基数であることがこれを反駁する。
<!--/-->

```agda
      absurd : ((z : V♯) → z ∈ᵗ a → z ∈ᵗ C.col p) → ⊥₀
      absurd sub = carda gL g∈a
        (injl-trans κ (C.colʟ p) gL (inclusion-coded κ (C.colʟ p) sub) col↪g)
```

<!--en-->
In the trichotomy of the collapse value and `a`{.Agda}, the case of equality and the case of `a`{.Agda} belonging to the collapse value both give this inclusion, so both are refuted. The remaining case is the claim.
<!--zh-->
在塌缩值与 `a`{.Agda} 的三分律中，相等的情形和 `a`{.Agda} 属于塌缩值的情形都给出这个包含，所以两者都被否定。剩下的情形就是所要的断言。
<!--ja-->
崩壊値と `a`{.Agda} の三分律では、等しい場合も、`a`{.Agda} が崩壊値に属する場合も、この包含が従うので、どちらも反駁される。残る場合が主張である。
<!--/-->

```agda
      go' : (C.col p ∈ᵗ a) ⊎ ((C.col p ≡ a) ⊎ (a ∈ᵗ C.col p)) → C.col p ∈ᵗ a
      go' (inl h)       = h
      go' (inr (inl e)) = ⊥₀-rec (absurd (λ z z∈a → subst (z ∈ᵗ_) (sym e) z∈a))
      go' (inr (inr h)) = ⊥₀-rec (absurd (λ z z∈a → C.col-ord p .fst z∈a h))
```

<!--en-->
**Lemma** (`result`{.Agda}) The product of `κ`{.Agda} injects into `κ`{.Agda}. It injects into its order type (`injL-ot`{.Agda}), and the order type is contained in `κ`{.Agda}, which gives the inclusion `ot⊆a`{.Agda} and a coded injection by `inclusion-coded`{.Agda}. The two injections compose.
<!--zh-->
**引理** (`result`{.Agda}) `κ`{.Agda} 的乘积注入 `κ`{.Agda}。它注入它的序型 (`injL-ot`{.Agda})，而序型包含在 `κ`{.Agda} 中，这给出包含 `ot⊆a`{.Agda}，并由 `inclusion-coded`{.Agda} 得到编码单射。两个单射复合。
<!--ja-->
**補題** (`result`{.Agda}) `κ`{.Agda} の積は `κ`{.Agda} へ注入される。それは順序型へ注入され (`injL-ot`{.Agda})、順序型は `κ`{.Agda} に含まれる。これが包含 `ot⊆a`{.Agda} を与え、`inclusion-coded`{.Agda} により符号化された単射が得られる。二つの単射は合成される。
<!--/-->

```agda
  result : InjL (prodL κ) κ
  result = injl-trans P C.otL κ injL-ot (inclusion-coded C.otL κ ot⊆a)
```

<!--en-->
**Proof** A member `z`{.Agda} of the order type is, under a sheaf existential, the collapse value of some index `b`{.Agda}. The goal is a membership, so the sheaf existential can be opened, and `colIn`{.Agda} places that collapse value in `a`{.Agda}.
<!--zh-->
**证明** 序型的成员 `z`{.Agda} 在层化存在量化之下是某个指标 `b`{.Agda} 的塌缩值。目标是成员关系，所以可以拆开层化存在量化，而 `colIn`{.Agda} 把该塌缩值放入 `a`{.Agda}。
<!--ja-->
**証明** 順序型の要素 `z`{.Agda} は、層化存在量化の下で、ある添字 `b`{.Agda} の崩壊値である。目標は帰属なので層化存在量化を開け、`colIn`{.Agda} がその崩壊値を `a`{.Agda} に入れる。
<!--/-->

```agda
    where
    ot⊆a : (z : V♯) → z ∈ᵗ C.otL .fst → z ∈ᵗ a
    ot⊆a z hz = rec♯ ((z ∈ a) .fst) ((z ∈ a) .snd)
      (λ { (b , e) → subst (_∈ᵗ a) e (colIn b) }) (C.otL-out z hz)
```

</div>
</details>

<!--en-->
Induction along membership needs a statement that is a null proposition. The proposition `GoalP a`{.Agda} packages `Goal a`{.Agda} with the proof that it is a proposition, which comes from `isPropInjL`{.Agda}.
<!--zh-->
沿成员关系的归纳需要零化命题的陈述。命题 `GoalP a`{.Agda} 把 `Goal a`{.Agda} 与它是命题的证明打包，后者来自 `isPropInjL`{.Agda}。
<!--ja-->
帰属に沿った帰納法は、零化命題である主張を必要とする。命題 `GoalP a`{.Agda} は `Goal a`{.Agda} を、それが命題であることの証明とともにまとめ、その証明は `isPropInjL`{.Agda} から来る。
<!--/-->

```agda
private
  GoalP : V♯ → hProp (ℓ-suc ℓ)
  GoalP a = Goal a , isPropΠ λ la → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ →
    isPropInjL (prodL (a , la)) (a , la)
```

<!--en-->
The proposition is null, because `InjL`{.Agda} is a sheaf existential, and a function into a null proposition is again null (`nullGoal`{.Agda}).
<!--zh-->
这个命题是零化命题，因为 `InjL`{.Agda} 是层化存在量化，而到零化命题的函数仍是零化命题 (`nullGoal`{.Agda})。
<!--ja-->
この命題は零化命題である。`InjL`{.Agda} は層化存在量化であり、零化命題への関数はやはり零化命題だからである (`nullGoal`{.Agda})。
<!--/-->

```agda
  nullGoal : (a : V♯) → isNull ℓ (GoalP a)
  nullGoal a P d f la oa ca n = null∥∥♯ _ P d (λ p → f p la oa ca n)
```

<!--en-->
**Theorem** (`pair-law`{.Agda}) For an ordinal `κ`{.Agda} that is a cardinal of `L` and not finite, the product of `κ`{.Agda} with itself injects into `κ`{.Agda}. The proof is induction along the membership of `V♯`{.Agda}, whose well-foundedness is `foundationV`{.Agda}, applied to the family `GoalP`{.Agda}. The inductive step is the result of the module `Step`{.Agda}.
<!--zh-->
**定理** (`pair-law`{.Agda}) 对作为 `L` 的基数且不是有限的序数 `κ`{.Agda}，`κ`{.Agda} 与自身的乘积注入 `κ`{.Agda}。证明是对 `V♯`{.Agda} 的成员关系的归纳，其良基性是 `foundationV`{.Agda}，作用于族 `GoalP`{.Agda}。归纳步骤就是模块 `Step`{.Agda} 的结果。
<!--ja-->
**定理** (`pair-law`{.Agda}) `L` の基数であり有限でない順序数 `κ`{.Agda} について、`κ`{.Agda} とそれ自身の積は `κ`{.Agda} へ注入される。証明は `V♯`{.Agda} の帰属に沿った帰納法で、その整礎性は `foundationV`{.Agda} であり、族 `GoalP`{.Agda} に適用される。帰納段階はモジュール `Step`{.Agda} の結果である。
<!--/-->

```agda
pair-law : (κ : S) → IsOrd (κ .fst) → IsCardinalL κ → (κ .fst ∈ᵗ ω → ⊥₀)
         → InjL (prodL κ) κ
```

<!--en-->
**Proof** The induction takes the element `κ .fst`{.Agda} of the hierarchy, and the step is given the hypotheses on all its members.
<!--zh-->
**证明** 归纳取层级的元素 `κ .fst`{.Agda}，归纳步骤得到关于它所有成员的假设。
<!--ja-->
**証明** 帰納法は階層の要素 `κ .fst`{.Agda} をとり、帰納段階には、そのすべての要素についての仮定が与えられる。
<!--/-->

```agda
pair-law κ oκ cκ κ∉ω =
  Sheafified.induction _∈ᵗ_ ℓ foundationV GoalP nullGoal
    (λ a ih la oa ca a∉ω → Step.result a ih la oa ca a∉ω)
    (κ .fst) (κ .snd) oκ cκ κ∉ω
```

<!--en-->
**Theorem** (`square-law-L`{.Agda}) The square law for the infinite cardinals of the constructible universe: if `κ`{.Agda} is an ordinal that is a cardinal of `L` and `ω`{.Agda} belongs to `κ`{.Agda}, then the product of `κ`{.Agda} with itself has a coded injection into `κ`{.Agda}. The hypothesis that `κ`{.Agda} is not finite follows from `ω ∈ κ`{.Agda}: if `κ`{.Agda} belonged to `ω`{.Agda}, the transitivity of the ordinal `ω`{.Agda} would put `ω`{.Agda} into itself.
<!--zh-->
**定理** (`square-law-L`{.Agda}) 可构造宇宙中无穷基数的平方律：若 `κ`{.Agda} 是作为 `L` 的基数的序数，且 `ω`{.Agda} 属于 `κ`{.Agda}，则 `κ`{.Agda} 与自身的乘积有到 `κ`{.Agda} 的编码单射。`κ`{.Agda} 不是有限的这一假设由 `ω ∈ κ`{.Agda} 推出：若 `κ`{.Agda} 属于 `ω`{.Agda}，序数 `ω`{.Agda} 的传递性会把 `ω`{.Agda} 放进自身。
<!--ja-->
**定理** (`square-law-L`{.Agda}) 構成可能宇宙の無限基数に対する平方律。`κ`{.Agda} が `L` の基数である順序数で、`ω`{.Agda} が `κ`{.Agda} に属するなら、`κ`{.Agda} とそれ自身の積から `κ`{.Agda} への符号化された単射がある。`κ`{.Agda} が有限でないという仮定は `ω ∈ κ`{.Agda} から従う。`κ`{.Agda} が `ω`{.Agda} に属するなら、順序数 `ω`{.Agda} の推移性が `ω`{.Agda} を自分自身に入れてしまうからである。
<!--/-->

```agda
square-law-L :
    (κ : S) → IsOrd (κ .fst) → IsCardinalL κ → ω ∈ᵗ κ .fst
  → InjL (prodL κ) κ
square-law-L κ oκ cκ ω∈κ = pair-law κ oκ cκ (λ κ∈ω → ∈-irrefl ω (ω-ord .fst ω∈κ κ∈ω))
```

<!--en-->
## Recap

The chapter proves the square law for the infinite cardinals of `L`. The product of a cardinal with itself is a set of `L` (`prodL`{.Agda}), whose members are read back as pairs of indices (`prodL-fst`{.Agda}). The Gödel order is written as a formula (`ltAt`{.Agda}) and separated as the set `godel`{.Agda}, and the module `Order`{.Agda} identifies it with the external Gödel order. The module `Coll`{.Agda} transfers well-foundedness, transitivity and trichotomy, and collapses the product to its order type with a coded injection (`injL-ot`{.Agda}). The counting tools (`no-fin`{.Agda}, `coded→ambient`{.Agda}), the product of injections (`prod-inj`{.Agda}) and the shift (`Shift`{.Agda}) feed the module `Step`{.Agda}, in which every collapse value is bounded below the cardinal, so the order type is contained in it. The description principle is consumed by the separations and the replacements of arbitrary formulas that build these sets. The next chapter, on least witnesses, turns pointwise existence of witnesses into a definable map.
<!--zh-->
## 小结

本章证明了 `L` 中无穷基数的平方律。基数与自身的乘积是 `L` 的集合 (`prodL`{.Agda})，它的成员可以读回为指标有序对 (`prodL-fst`{.Agda})。Gödel 序写成公式 (`ltAt`{.Agda})，并分离为集合 `godel`{.Agda}，模块 `Order`{.Agda} 把它与外部的 Gödel 序等同。模块 `Coll`{.Agda} 传递良基性、传递性与三分律，并把乘积塌缩到它的序型，同时给出编码单射 (`injL-ot`{.Agda})。计数工具 (`no-fin`{.Agda}、`coded→ambient`{.Agda})、单射的乘积 (`prod-inj`{.Agda}) 与移位 (`Shift`{.Agda}) 供给模块 `Step`{.Agda}，在其中每个塌缩值都被界在基数之下，于是序型包含在基数之中。描述原理用于构造这些集合所用的、对任意公式的分离与替换。下一章关于最小见证，把逐点的见证存在性转化为可定义映射。
<!--ja-->
## まとめ

本章は `L` の無限基数に対する平方律を証明した。基数とそれ自身の積は `L` の集合であり (`prodL`{.Agda})、その要素は添字の順序対として読み戻される (`prodL-fst`{.Agda})。Gödel 順序は論理式として書かれ (`ltAt`{.Agda})、集合 `godel`{.Agda} として分出され、モジュール `Order`{.Agda} がそれを外部の Gödel 順序と同一視する。モジュール `Coll`{.Agda} は整礎性、推移性、三分律を移し、積をその順序型へ崩壊させて、符号化された単射 (`injL-ot`{.Agda}) を与える。数え上げの道具 (`no-fin`{.Agda}、`coded→ambient`{.Agda})、単射の積 (`prod-inj`{.Agda})、移動 (`Shift`{.Agda}) がモジュール `Step`{.Agda} を支え、そこですべての崩壊値が基数より下に抑えられ、順序型は基数に含まれる。記述原理は、これらの集合を作る任意の論理式に対する分出と置換で消費される。次の章は最小の証人を扱い、各点での証人の存在を定義可能な写像に変える。
<!--/-->
