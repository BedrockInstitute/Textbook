```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Coding formulas over the constructible model
<!--zh-->
# 可构造模型上的公式符号化
<!--ja-->
# 構成可能モデル上の論理式の符号化
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter carries the pair and graph readers over to the constructible universe, whose elements are sets paired with a proof of constructibility, and proves adequacy for `prAtL`{.Agda}, graph application, single-valuedness and domain. It assembles `envOverAt`{.Agda}, the predicate saying that a set is an environment over a given domain into a given range, and shows with `codeBridge`{.Agda} that coding a formula inside the model projects to coding it in the cumulative hierarchy. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章把配对与图的读式搬到可构造宇宙上，其元素是带有可构造性证明的集合，并对 `prAtL`{.Agda}、图的作用、单值性和定义域证明充分性定理。本章还组装出 `envOverAt`{.Agda}，即「某个集合是给定定义域到给定值域上的环境」这一谓词，并用 `codeBridge`{.Agda} 证明在模型内部对公式的编码，投影后就是在累积层级中对它的编码。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は対とグラフの読解式を構成可能宇宙へ移す。構成可能宇宙の要素は、構成可能性の証明を伴う集合である。`prAtL`{.Agda}、グラフの適用、一価性、定義域について妥当性定理を示す。さらに、ある集合が与えられた定義域から与えられた値域への環境であることを述べる述語 `envOverAt`{.Agda} を組み立て、モデル内部での論理式の符号化が射影すると累積階層での符号化になることを `codeBridge`{.Agda} で示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Coding.Model {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( hProp♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇
        ; ∀̇_; ∀̇∈; ∃̇_; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo )
import FOL.Coding
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; Path♯; nullPath )
open import V.Constructions {ℓ} Ω♯r using ( ⁅_,_⁆; pair-singleton )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; #-inj′; module VCode )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; _⊨_; ⟦_⟧ )
open import L.Absoluteness {ℓ} Ω♯r using ( liftFo; transferFo )
open import L.Coding.PairFormulas {ℓ} Ω♯r
  using ( prAt; Δ₀-prAt; prAt-adequate; ∈pair-introL; ∈pair-introR )
open import L.Axioms.Numerals {ℓ} Ω♯r
  using ( numeralL; numeralL-fst; pairʟ; pairʟ-fst )
```

<!--en-->
## Entries and their underlying sets

An element of the constructible universe is not a bare set. It is a set of the hierarchy together with a certificate that it is constructible. A formula evaluated in the universe therefore has quantifiers that range over such pairs, while the facts we want, such as the membership of a Kuratowski pair in a graph, are facts about the underlying sets. An environment for the inner language is a vector of elements of the carrier `S`{.Agda}, and an ambient fact is stated about the first projections of its entries. Every adequacy theorem of this chapter identifies a satisfaction at an environment `γ`{.Agda} of elements of `S`{.Agda} with such a fact about the projected entries.

The chapter builds this dictionary in two parts. The first part reads formulas of the model outward: pairs, graphs, single-valuedness, domains and environments. The second part builds things inside the model whose projections are the ambient sets: pairs and codes. Truth values are null propositions in `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}. Opening the structure `𝒮ʟ`{.Agda} makes the carrier `S`{.Agda} available, `x ∈ᵗ y`{.Agda} is the underlying type of the membership of the hierarchy, and the module `Connectives`{.Agda} provides the sheaf existential `∃̃[ y ∶ S ] P y`{.Agda} that some adequacy statements need.
<!--zh-->
## 元素及其[底层]{.gloss}集合

可构造宇宙的元素不是裸的集合，而是[层级]{.term-ref #hierarchy}中的一个集合连同它可构造的证书。因此在这个宇宙中求值的公式，其量词取遍这样的对，而我们真正需要的事实，例如一个 Kuratowski 有序对属于某个图，是关于[底层]{.gloss}集合的事实。内层语言的环境是载体 `S`{.Agda} 的元素组成的向量，外围的事实则是关于这些元素的第一投影来陈述的。本章的每条充分性定理，都把 `S`{.Agda} 的元素所成环境 `γ`{.Agda} 处的满足关系，等同于关于投影后各元素的这样一个事实。

本章分两部分构造这部词典。第一部分把模型中的公式向外读出：对、图、单值性、定义域和环境。第二部分在模型内部构造出这样的东西，它们的投影就是外围的集合：对与码。真值是 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 中的零化命题。打开结构 `𝒮ʟ`{.Agda} 就得到载体 `S`{.Agda}，`x ∈ᵗ y`{.Agda} 是[层级]{.term-ref #hierarchy}成员关系的底层类型，模块 `Connectives`{.Agda} 提供某些充分性陈述所需的层化存在量化 `∃̃[ y ∶ S ] P y`{.Agda}。
<!--ja-->
## 要素とその基礎となる集合

構成可能宇宙の要素は裸の集合ではなく、階層の集合とそれが構成可能であることの証明書の対である。そのため、この宇宙で評価される論理式の量化子はこのような対を走る。ところが、実際に必要な事実、たとえば Kuratowski 順序対がグラフに属するという事実は、基礎となる集合についての事実である。内側の言語の環境は台 `S`{.Agda} の要素のベクトルであり、外側の事実はその項目の第一射影について述べられる。本章の妥当性定理はどれも、`S`{.Agda} の要素からなる環境 `γ`{.Agda} での充足を、射影された項目についてのそのような事実と同一視する。

本章はこの辞書を二つの部分で作る。前半はモデルの論理式を外側へ読む。対、グラフ、一価性、定義域、環境である。後半はモデルの内部に、射影が外側の集合になるものを作る。対と符号である。真理値は `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の零化命題である。構造 `𝒮ʟ`{.Agda} を開くと台 `S`{.Agda} が使え、`x ∈ᵗ y`{.Agda} は階層の帰属関係の基礎型であり、モジュール `Connectives`{.Agda} は一部の妥当性の主張が必要とする層化存在量化 `∃̃[ y ∶ S ] P y`{.Agda} を与える。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
Satisfaction in the constructible universe comes from the absoluteness machinery, instantiated once in `L.Constructible`{.Agda} at the hierarchy `𝒮ᵥ`{.Agda}, the class `isL`{.Agda} and its transitivity `isL-trans`{.Agda}, and shared by every later chapter. We write `γ ⊨ φ`{.Agda} for the truth value of the formula `φ`{.Agda} in an environment `γ`{.Agda} of elements of `S`{.Agda}, and `⟦ t ⟧ γ`{.Agda} for the element of `S`{.Agda} that the term `t`{.Agda} denotes. Transitivity is also what makes a member of a constructible set constructible, which will supply witnesses inside the model.
<!--zh-->
可构造宇宙中的满足关系来自绝对性的一般设施，它在 `L.Constructible`{.Agda} 中于[层级]{.term-ref #hierarchy} `𝒮ᵥ`{.Agda}、类 `isL`{.Agda} 及其传递性 `isL-trans`{.Agda} 上实例化一次，并为后续各章共用。我们用 `γ ⊨ φ`{.Agda} 表示公式 `φ`{.Agda} 在 `S`{.Agda} 的元素所成环境 `γ`{.Agda} 中的真值，用 `⟦ t ⟧ γ`{.Agda} 表示项 `t`{.Agda} 所指的 `S`{.Agda} 的元素。传递性也使可构造集合的成员仍是可构造的，这将在模型内部提供见证。
<!--ja-->
構成可能宇宙での充足関係は絶対性の一般的な仕組みから得られる。それは `L.Constructible`{.Agda} で階層 `𝒮ᵥ`{.Agda}、クラス `isL`{.Agda} とその推移性 `isL-trans`{.Agda} によって一度だけ具体化され、後の章が共有する。`S`{.Agda} の要素からなる環境 `γ`{.Agda} での論理式 `φ`{.Agda} の真理値を `γ ⊨ φ`{.Agda} と書き、項 `t`{.Agda} が指す `S`{.Agda} の要素を `⟦ t ⟧ γ`{.Agda} と書く。推移性は、構成可能集合の成員が構成可能であることも保証し、これがモデルの内部で証人を与える。
<!--/-->

<!--en-->
## Lookup in a projected environment

Every adequacy theorem compares a satisfaction at an environment `γ`{.Agda} with a fact about the projected environment, in which each entry has lost its certificate. The two environments are different objects, so looking up a position in the projected environment must be compared with the projection of the lookup in the original.

**Lemma** (`lookup-fst`{.Agda}) Looking up a position in the projected environment gives the first projection of the lookup in `γ`{.Agda}.
<!--zh-->
## 在投影环境中查值

每条充分性定理都把环境 `γ`{.Agda} 处的满足关系与关于投影后环境的事实作比较，在投影后的环境中，每个元素都丢掉了证书。这两个环境是不同的对象，所以在投影环境中按位置查值，必须与在原环境中查值再取投影作比较。

**引理** (`lookup-fst`{.Agda}) 在投影后的环境中按位置查值，得到在 `γ`{.Agda} 中查值的第一投影。
<!--ja-->
## 射影された環境での参照

どの妥当性定理も、環境 `γ`{.Agda} での充足を、射影された環境についての事実と比べる。射影された環境では各要素が証明書を失っている。二つの環境は別の対象なので、射影された環境である位置を参照した結果は、元の環境での参照の射影と比べなければならない。

**補題** (`lookup-fst`{.Agda}) 射影された環境で位置を参照すると、`γ`{.Agda} での参照の第一射影が得られる。
<!--/-->

```agda
lookup-fst : ∀ {n} (i : Fin n) (γ : Vec S n)
           → lookup i (map (λ p → p .fst) γ) ≡ (lookup i γ) .fst
```

<!--en-->
**Proof** By recursion on the position. At `zero`{.Agda} both sides reduce to the projection of the head, so the equation holds by `refl`{.Agda}. At a successor both lookups advance by one entry, and the recursive call finishes the argument. Constructibility is not used, so the lemma holds for any environment of pairs.
<!--zh-->
**证明** 对位置作递归。在 `zero`{.Agda} 处两边都化为首项的投影，所以等式由 `refl`{.Agda} 成立。在后继处，两次查值都前进一项，递归调用完成论证。这里没有用到可构造性，所以引理对任何由对组成的环境都成立。
<!--ja-->
**証明** 位置についての再帰による。`zero`{.Agda} では両辺とも先頭の射影に簡約されるので、等式は `refl`{.Agda} で成り立つ。後者の位置では、二つの参照がともに一項進み、再帰呼び出しが議論を完成させる。構成可能性は使わないので、補題は対からなる任意の環境で成り立つ。
<!--/-->

```agda
lookup-fst zero    (x ∷ γ) = refl
lookup-fst (suc i) (x ∷ γ) = lookup-fst i γ
```

<!--en-->
## The Kuratowski pair

The first entry of the dictionary is the recognition of ordered pairs. Adequacy statements compare truth values, so the ambient fact has to be a truth value as well.

**Definition** (`PairIs`{.Agda}) The proposition `PairIs a p`{.Agda} is the equation `a ≡ p`{.Agda} between sets of the hierarchy, as an element of `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}. It is a null proposition because of `nullPath`{.Agda}.
<!--zh-->
## Kuratowski 有序对

词典的第一项是对有序对的识别。充分性陈述比较的是真值，所以外围的事实也必须是一个真值。

**定义** (`PairIs`{.Agda}) 命题 `PairIs a p`{.Agda} 是[层级]{.term-ref #hierarchy}中集合之间的等式 `a ≡ p`{.Agda}，作为 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的元素。由 `nullPath`{.Agda} 知它是零化命题。
<!--ja-->
## Kuratowski 順序対

辞書の最初の項目は、順序対の認識である。妥当性の主張は真理値を比べるので、外側の事実も真理値でなければならない。

**定義** (`PairIs`{.Agda}) 命題 `PairIs a p`{.Agda} は、階層の集合の間の等式 `a ≡ p`{.Agda} を `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の要素としたものである。`nullPath`{.Agda} により零化命題である。
<!--/-->

```agda
PairIs : V♯ → V♯ → hProp♯ ℓ (ℓ-suc ℓ)
PairIs a p = Path♯ a p , nullPath a p
```

<!--en-->
**Construction** (`prAtL`{.Agda}) The reader `prAt q u v`{.Agda} of the hierarchy says that the set at `q`{.Agda} is the Kuratowski pair of the sets at `u`{.Agda} and `v`{.Agda}. Its relabelling `prAtL q u v`{.Agda} to the model is `liftFo`{.Agda} of it. The formula names no constant, so the certificate that `liftFo`{.Agda} requires is trivial.
<!--zh-->
**构造** (`prAtL`{.Agda}) [层级]{.term-ref #hierarchy}一侧的读式 `prAt q u v`{.Agda} 说 `q`{.Agda} 处的集合是 `u`{.Agda} 与 `v`{.Agda} 处集合的 Kuratowski 有序对。它在模型中的改名 `prAtL q u v`{.Agda} 就是对它施行 `liftFo`{.Agda}。这条公式不含常元，所以 `liftFo`{.Agda} 所要求的证书是平凡的。
<!--ja-->
**構成** (`prAtL`{.Agda}) 階層側の読解式 `prAt q u v`{.Agda} は、`q`{.Agda} の集合が `u`{.Agda} と `v`{.Agda} の集合の Kuratowski 順序対であることを述べる。そのモデルへの改名 `prAtL q u v`{.Agda} は、それに `liftFo`{.Agda} を施したものである。この論理式は定数を含まないので、`liftFo`{.Agda} が要求する証明書は自明である。
<!--/-->

```agda
prAtL : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
prAtL q u v = liftFo (prAt q u v) _
```

<!--en-->
**Theorem** (`prAtL-adequate`{.Agda}) For every environment `γ`{.Agda} of elements of `S`{.Agda}, satisfaction of `prAtL q u v`{.Agda} equals `PairIs`{.Agda} of the projected entry at `q`{.Agda} with the Kuratowski pair of the projected entries at `u`{.Agda} and `v`{.Agda}.
<!--zh-->
**定理** (`prAtL-adequate`{.Agda}) 对 `S`{.Agda} 的元素所成的每个环境 `γ`{.Agda}，`prAtL q u v`{.Agda} 的满足关系，等于 `q`{.Agda} 处元素的投影与 `u`{.Agda}、`v`{.Agda} 处元素的投影所成 Kuratowski 有序对的 `PairIs`{.Agda}。
<!--ja-->
**定理** (`prAtL-adequate`{.Agda}) `S`{.Agda} の要素からなる任意の環境 `γ`{.Agda} について、`prAtL q u v`{.Agda} の充足は、`q`{.Agda} の要素の射影と、`u`{.Agda}、`v`{.Agda} の要素の射影の Kuratowski 順序対との `PairIs`{.Agda} に等しい。
<!--/-->

```agda
prAtL-adequate : ∀ {n} (q u v : Fin n) (γ : Vec S n)
  → (γ ⊨ prAtL q u v)
  ≡ PairIs ((lookup q γ) .fst) (pr ((lookup u γ) .fst) ((lookup v γ) .fst))
```

<!--en-->
**Proof** Three paths compose. The transfer theorem `transferFo`{.Agda} equates satisfaction in the model with satisfaction of `prAt q u v`{.Agda} at the projected environment, because `prAt q u v`{.Agda} is Δ₀ by `Δ₀-prAt`{.Agda}.
<!--zh-->
**证明** 三条路径复合。转移定理 `transferFo`{.Agda} 把模型中的满足关系等同于 `prAt q u v`{.Agda} 在投影后环境中的满足关系，因为由 `Δ₀-prAt`{.Agda}，`prAt q u v`{.Agda} 是 Δ₀ 的。
<!--ja-->
**証明** 三つのパスを合成する。転送定理 `transferFo`{.Agda} は、モデルでの充足を、射影された環境での `prAt q u v`{.Agda} の充足と等しくする。`Δ₀-prAt`{.Agda} により `prAt q u v`{.Agda} は Δ₀ だからである。
<!--/-->

```agda
prAtL-adequate q u v γ =
    transferFo (prAt q u v) _ (Δ₀-prAt q u v) γ
```

<!--en-->
The adequacy theorem `prAt-adequate`{.Agda} of the hierarchy then rewrites that satisfaction as an equation between the interpreted values.
<!--zh-->
[层级]{.term-ref #hierarchy}一侧的充分性定理 `prAt-adequate`{.Agda} 随后把这个满足关系改写为所解释的值之间的等式。
<!--ja-->
続いて階層側の妥当性定理 `prAt-adequate`{.Agda} が、その充足を解釈された値の間の等式として書き換える。
<!--/-->

```agda
  ∙ prAt-adequate q u v (map (λ p → p .fst) γ)
```

<!--en-->
Finally `lookup-fst`{.Agda} moves the lookups of the projected environment to projections of lookups in `γ`{.Agda}, and `cong₂`{.Agda} reassembles the equation under `PairIs`{.Agda} and `pr`{.Agda}.
<!--zh-->
最后 `lookup-fst`{.Agda} 把投影后环境中的查值移成 `γ`{.Agda} 中查值的投影，`cong₂`{.Agda} 再在 `PairIs`{.Agda} 与 `pr`{.Agda} 之下重新装配这个等式。
<!--ja-->
最後に `lookup-fst`{.Agda} が射影された環境での参照を `γ`{.Agda} での参照の射影に移し、`cong₂`{.Agda} が `PairIs`{.Agda} と `pr`{.Agda} の下で等式を組み立て直す。
<!--/-->

```agda
  ∙ cong₂ PairIs (lookup-fst q γ)
      (cong₂ pr (lookup-fst u γ) (lookup-fst v γ))
```

<!--en-->
## Application

A graph is a set of ordered pairs, and the question asked of one is whether a given pair belongs to it. The reader `appTerm F x y`{.Agda} expresses this as a bounded existential over the members of whatever set the term `F`{.Agda} denotes. Its body is the pair reader: the member at position `zero`{.Agda} must be the pair of the entries at `x`{.Agda} and `y`{.Agda}, which are shifted by one under the binder. The reader is private, and the public forms below fix the graph.
<!--zh-->
## 作用

图是有序对的集合，对图提出的问题是某个给定的对是否属于它。读式 `appTerm F x y`{.Agda} 把这个问题表达为对项 `F`{.Agda} 所指集合的成员的有界存在量化。它的主体是对的读式：位置 `zero`{.Agda} 处的成员必须是 `x`{.Agda} 与 `y`{.Agda} 处元素的对，二者在约束子之下要加一位移。这个读式是私有的，下面的公开形式固定了图。
<!--ja-->
## 適用

グラフは順序対の集合であり、グラフについて問うのは、与えられた対がそれに属するかどうかである。読解式 `appTerm F x y`{.Agda} は、これを、項 `F`{.Agda} が表す集合の成員に関する有界存在量化として表す。その本体は対の読解式であり、位置 `zero`{.Agda} の成員は `x`{.Agda} と `y`{.Agda} の要素の対でなければならない。この二つは束縛子の下で一つずれる。この読解式は private であり、以下の公開形がグラフを固定する。
<!--/-->

```agda
private
  appTerm : ∀ {n} → Term S n → Fin n → Fin n → Formula S n
  appTerm F x y = ∃̇∈ F (prAtL zero (suc x) (suc y))
```

<!--en-->
**Lemma** (`appTerm-adequate`{.Agda}) Satisfaction of `appTerm F x y`{.Agda} equals the membership of the Kuratowski pair of the projected entries at `x`{.Agda} and `y`{.Agda} in the underlying set of `⟦ F ⟧ γ`{.Agda}.
<!--zh-->
**引理** (`appTerm-adequate`{.Agda}) `appTerm F x y`{.Agda} 的满足关系，等于 `x`{.Agda}、`y`{.Agda} 处元素的投影所成 Kuratowski 有序对属于 `⟦ F ⟧ γ`{.Agda} 的[底层]{.gloss}集合。
<!--ja-->
**補題** (`appTerm-adequate`{.Agda}) `appTerm F x y`{.Agda} の充足は、`x`{.Agda}、`y`{.Agda} の要素の射影の Kuratowski 順序対が `⟦ F ⟧ γ`{.Agda} の基礎となる集合に属することに等しい。
<!--/-->

```agda
  appTerm-adequate : ∀ {n} (F : Term S n) (x y : Fin n) (γ : Vec S n)
    → (γ ⊨ appTerm F x y)
    ≡ (pr ((lookup x γ) .fst) ((lookup y γ) .fst) ∈ (⟦ F ⟧ γ) .fst)
```

<!--en-->
**Proof** Both sides are null propositions, so `hProp♯≡`{.Agda} reduces the equation to two implications, `fwd`{.Agda} and `bwd`{.Agda}. The local definitions fix their data.
<!--zh-->
**证明** 两边都是零化命题，所以 `hProp♯≡`{.Agda} 把等式化为两个蕴含 `fwd`{.Agda} 与 `bwd`{.Agda}。局部定义固定了它们的数据。
<!--ja-->
**証明** 両辺は零化命題なので、`hProp♯≡`{.Agda} が等式を二つの含意 `fwd`{.Agda} と `bwd`{.Agda} に帰着させる。局所的な定義がそのデータを定める。
<!--/-->

```agda
  appTerm-adequate F x y γ = hProp♯≡ fwd bwd
    where
```

<!--en-->
The sets `a`{.Agda} and `b`{.Agda} are the projected entries at `x`{.Agda} and `y`{.Agda}.
<!--zh-->
集合 `a`{.Agda} 与 `b`{.Agda} 是 `x`{.Agda}、`y`{.Agda} 处元素的投影。
<!--ja-->
集合 `a`{.Agda} と `b`{.Agda} は、`x`{.Agda} と `y`{.Agda} の要素の射影である。
<!--/-->

```agda
    a : V♯
    a = (lookup x γ) .fst
    b : V♯
    b = (lookup y γ) .fst
```

<!--en-->
The element `G`{.Agda} of `S`{.Agda} is the graph that `F`{.Agda} denotes, a set with its certificate.
<!--zh-->
`S`{.Agda} 的元素 `G`{.Agda} 是 `F`{.Agda} 所指的图，即带证书的集合。
<!--ja-->
`S`{.Agda} の要素 `G`{.Agda} は `F`{.Agda} が指すグラフであり、証明書を伴う集合である。
<!--/-->

```agda
    G : S
    G = ⟦ F ⟧ γ
```

<!--en-->
The helper `read`{.Agda} unpacks one witness. For an element `z`{.Agda} of the model whose extended environment satisfies the pair reader, the adequacy of `prAtL`{.Agda} says that the underlying set of `z`{.Agda} is the pair of `a`{.Agda} and `b`{.Agda}.
<!--zh-->
辅助函数 `read`{.Agda} 拆开一个见证。对模型的元素 `z`{.Agda}，若扩张后的环境满足对的读式，则由 `prAtL`{.Agda} 的充分性，`z`{.Agda} 的[底层]{.gloss}集合就是 `a`{.Agda} 与 `b`{.Agda} 的对。
<!--ja-->
補助関数 `read`{.Agda} は一つの証人を開く。モデルの要素 `z`{.Agda} について、拡張された環境が対の読解式を充足するなら、`prAtL`{.Agda} の妥当性により、`z`{.Agda} の基礎となる集合は `a`{.Agda} と `b`{.Agda} の対である。
<!--/-->

```agda
    read : (z : S) → ⟨ (z ∷ γ) ⊨ prAtL zero (suc x) (suc y) ⟩♯ → z .fst ≡ pr a b
    read z h = subst ⟨_⟩♯ (prAtL-adequate zero (suc x) (suc y) (z ∷ γ)) h
```

<!--en-->
The forward direction receives a sheaf existential. Its goal is a membership, which is a null proposition, so `recΩ`{.Agda} eliminates it. In the branch for the witness `t`{.Agda}, the membership of `t .fst`{.Agda} in `G`{.Agda} is transported along the equation that `read`{.Agda} supplies.
<!--zh-->
正向的假设是一个层化存在量化。它的目标是成员关系，即零化命题，所以 `recΩ`{.Agda} 可以消去它。在见证 `t`{.Agda} 的分支里，`t .fst`{.Agda} 属于 `G`{.Agda} 的成员关系沿 `read`{.Agda} 给出的等式传输。
<!--ja-->
順方向は層化存在量化を受け取る。ゴールは帰属関係、すなわち零化命題なので、`recΩ`{.Agda} がそれを除去する。証人 `t`{.Agda} の枝では、`t .fst`{.Agda} の `G`{.Agda} への帰属を、`read`{.Agda} が与える等式に沿って輸送する。
<!--/-->

```agda
    fwd : ⟨ γ ⊨ appTerm F x y ⟩♯ → pr a b ∈ᵗ G .fst
    fwd = recΩ (pr a b ∈ G .fst)
      (λ t → subst (_∈ᵗ G .fst) (read (t .fst) (t .snd .snd)) (t .snd .fst))
```

<!--en-->
The backward direction must produce an element of the model, while the hypothesis supplies only a set. The pair `pr a b`{.Agda} is constructible because it belongs to the underlying set of `G`{.Agda}, which is constructible, and `isL-trans`{.Agda} turns these two facts into a certificate. This is the one step that is specific to the model.
<!--zh-->
反向必须产生模型的一个元素，而假设只提供一个集合。对 `pr a b`{.Agda} 是可构造的，因为它属于 `G`{.Agda} 的[底层]{.gloss}集合，而后者是可构造的，`isL-trans`{.Agda} 把这两件事实变成证书。这是唯一特属于模型的一步。
<!--ja-->
逆方向はモデルの要素を作らなければならないが、仮定が与えるのは集合だけである。対 `pr a b`{.Agda} は、構成可能な `G`{.Agda} の基礎となる集合に属するので構成可能であり、`isL-trans`{.Agda} がこの二つの事実を証明書に変える。モデルに固有なのは、この一段だけである。
<!--/-->

```agda
    zS : pr a b ∈ᵗ G .fst → S
    zS h = pr a b , isL-trans {x = G .fst} {y = pr a b} h (G .snd)
```

<!--en-->
With the element `zS h`{.Agda} in hand, the membership is `h`{.Agda} itself. The reader holds because the underlying set of `zS h`{.Agda} is `pr a b`{.Agda} by construction, so `refl`{.Agda} transported backwards along the adequacy of `prAtL`{.Agda} proves it. The witness is injected into the existential by `∣_∣♯`{.Agda}.
<!--zh-->
有了元素 `zS h`{.Agda}，成员关系就是 `h`{.Agda} 本身。读式成立，是因为 `zS h`{.Agda} 的[底层]{.gloss}集合按构造就是 `pr a b`{.Agda}，所以把 `refl`{.Agda} 沿 `prAtL`{.Agda} 的充分性反向传输即可证明。见证由 `∣_∣♯`{.Agda} 放进存在量化。
<!--ja-->
要素 `zS h`{.Agda} が得られれば、帰属関係は `h`{.Agda} 自身である。読解式が成り立つのは、`zS h`{.Agda} の基礎となる集合が構成により `pr a b`{.Agda} だからで、`refl`{.Agda} を `prAtL`{.Agda} の妥当性に沿って逆向きに輸送すれば証明できる。証人は `∣_∣♯`{.Agda} で存在量化に入れられる。
<!--/-->

```agda
    bwd : pr a b ∈ᵗ G .fst → ⟨ γ ⊨ appTerm F x y ⟩♯
    bwd h = ∣ zS h , (h , subst ⟨_⟩♯
        (sym (prAtL-adequate zero (suc x) (suc y) (zS h ∷ γ))) refl) ∣♯
```

<!--en-->
**Construction** (`appAt`{.Agda}) The public form fixes the graph to sit at a position `f`{.Agda}, so `appAt f x y`{.Agda} says that the pair of the entries at `x`{.Agda} and `y`{.Agda} belongs to the graph at `f`{.Agda}.
<!--zh-->
**构造** (`appAt`{.Agda}) 公开形式把图固定在位置 `f`{.Agda} 处，所以 `appAt f x y`{.Agda} 说 `x`{.Agda}、`y`{.Agda} 处元素所成的对属于 `f`{.Agda} 处的图。
<!--ja-->
**構成** (`appAt`{.Agda}) 公開形はグラフを位置 `f`{.Agda} に固定する。したがって `appAt f x y`{.Agda} は、`x`{.Agda} と `y`{.Agda} の要素の対が `f`{.Agda} のグラフに属することを述べる。
<!--/-->

```agda
appAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
appAt f = appTerm (var f)
```

<!--en-->
**Theorem** (`appAt-adequate`{.Agda}) Satisfaction of `appAt f x y`{.Agda} equals the membership of the Kuratowski pair of the projected entries at `x`{.Agda} and `y`{.Agda} in the underlying set of the entry at `f`{.Agda}. After projection, every occurrence of a graph has this uniform form, so later arguments use one membership statement throughout.
<!--zh-->
**定理** (`appAt-adequate`{.Agda}) `appAt f x y`{.Agda} 的满足关系，等于 `x`{.Agda}、`y`{.Agda} 处元素的投影所成 Kuratowski 有序对属于 `f`{.Agda} 处元素的[底层]{.gloss}集合。投影之后，图的每次出现都具有这种统一的形式，所以后面的论证可以始终使用同一个成员关系陈述。
<!--ja-->
**定理** (`appAt-adequate`{.Agda}) `appAt f x y`{.Agda} の充足は、`x`{.Agda} と `y`{.Agda} の要素の射影の Kuratowski 順序対が `f`{.Agda} の要素の基礎となる集合に属することに等しい。射影の後は、グラフの出現はどれもこの一様な形をもつので、後の議論は一つの帰属関係の主張を通して使える。
<!--/-->

```agda
appAt-adequate : ∀ {n} (f x y : Fin n) (γ : Vec S n)
  → (γ ⊨ appAt f x y)
  ≡ (pr ((lookup x γ) .fst) ((lookup y γ) .fst) ∈ (lookup f γ) .fst)
```

<!--en-->
**Proof** It is the previous lemma at the term `var f`{.Agda}.
<!--zh-->
**证明** 这是上一条引理在项 `var f`{.Agda} 处的实例。
<!--ja-->
**証明** 前の補題を項 `var f`{.Agda} で具体化したものである。
<!--/-->

```agda
appAt-adequate f = appTerm-adequate (var f)
```

<!--en-->
**Construction** (`appC`{.Agda}) A graph need not sit in the environment. It may be a fixed element `F`{.Agda} of the model, named by a constant, and `appC F x y`{.Agda} is `appTerm`{.Agda} at the term `con F`{.Agda}.
<!--zh-->
**构造** (`appC`{.Agda}) 图不必处于环境之中，它也可以是模型中一个固定的元素 `F`{.Agda}，由常元命名，而 `appC F x y`{.Agda} 就是 `appTerm`{.Agda} 在项 `con F`{.Agda} 处的实例。
<!--ja-->
**構成** (`appC`{.Agda}) グラフは環境の中にある必要はない。定数で名指されるモデルの固定された要素 `F`{.Agda} でもよく、`appC F x y`{.Agda} は `appTerm`{.Agda} を項 `con F`{.Agda} で具体化したものである。
<!--/-->

```agda
appC : ∀ {n} → S → Fin n → Fin n → Formula S n
appC F = appTerm (con F)
```

<!--en-->
**Theorem** (`appC-adequate`{.Agda}) Satisfaction of `appC F x y`{.Agda} equals the membership of the projected pair in `F .fst`{.Agda}. The constant is interpreted as the element `F`{.Agda} itself, so the environment plays no role for the graph.
<!--zh-->
**定理** (`appC-adequate`{.Agda}) `appC F x y`{.Agda} 的满足关系，等于投影后的对属于 `F .fst`{.Agda}。常元被解释为元素 `F`{.Agda} 本身，所以对图而言环境不起作用。
<!--ja-->
**定理** (`appC-adequate`{.Agda}) `appC F x y`{.Agda} の充足は、射影された対が `F .fst`{.Agda} に属することに等しい。定数は要素 `F`{.Agda} 自身として解釈されるので、グラフについて環境は何の役割も果たさない。
<!--/-->

```agda
appC-adequate : ∀ {n} (F : S) (x y : Fin n) (γ : Vec S n)
  → (γ ⊨ appC F x y)
  ≡ (pr ((lookup x γ) .fst) ((lookup y γ) .fst) ∈ F .fst)
```

<!--en-->
**Proof** It is again the lemma `appTerm-adequate`{.Agda}, now at the term `con F`{.Agda}.
<!--zh-->
**证明** 这又是引理 `appTerm-adequate`{.Agda}，此时在项 `con F`{.Agda} 处。
<!--ja-->
**証明** これも補題 `appTerm-adequate`{.Agda} で、今回は項 `con F`{.Agda} で具体化する。
<!--/-->

```agda
appC-adequate F = appTerm-adequate (con F)
```

<!--en-->
**Definition** (`Holds`{.Agda}) Both adequacy theorems end in the same membership statement, which later chapters use on its own. For constructible sets `F`{.Agda}, `x`{.Agda} and `y`{.Agda}, the type `Holds F x y`{.Agda} says that the Kuratowski pair of the underlying sets of `x`{.Agda} and `y`{.Agda} belongs to the underlying set of `F`{.Agda}: read as a graph, `F`{.Agda} sends `x`{.Agda} to `y`{.Agda}. It is what `appAt f x y`{.Agda} says of the graph at position `f`{.Agda}, and what `appC F x y`{.Agda} says of the constant `F`{.Agda}.
<!--zh-->
**定义** (`Holds`{.Agda}) 两条充分性定理都落到同一个成员关系陈述上，后面的章节会单独使用它。对可构造集合 `F`{.Agda}、`x`{.Agda}、`y`{.Agda}，类型 `Holds F x y`{.Agda} 说 `x`{.Agda} 与 `y`{.Agda} 的[底层]{.gloss}集合所成的 Kuratowski 有序对属于 `F`{.Agda} 的[底层]{.gloss}集合：把 `F`{.Agda} 读作图，它把 `x`{.Agda} 送到 `y`{.Agda}。这正是 `appAt f x y`{.Agda} 对位置 `f`{.Agda} 处的图所说的，也是 `appC F x y`{.Agda} 对常元 `F`{.Agda} 所说的。
<!--ja-->
**定義** (`Holds`{.Agda}) 二つの妥当性定理はどちらも同じ帰属の主張に行き着き、後の章はこの主張を単独で使う。構成可能集合 `F`{.Agda}、`x`{.Agda}、`y`{.Agda} について、型 `Holds F x y`{.Agda} は、`x`{.Agda} と `y`{.Agda} の基礎となる集合の Kuratowski 順序対が `F`{.Agda} の基礎となる集合に属することを述べる。`F`{.Agda} をグラフと読めば、`F`{.Agda} は `x`{.Agda} を `y`{.Agda} に送る。これは `appAt f x y`{.Agda} が位置 `f`{.Agda} のグラフについて述べることであり、`appC F x y`{.Agda} が定数 `F`{.Agda} について述べることである。
<!--/-->

```agda
Holds : S → S → S → Type (ℓ-suc ℓ)
Holds F x y = pr (x .fst) (y .fst) ∈ᵗ F .fst
```

<!--en-->
## Single-valuedness

A graph is single-valued when any two pairs in it with the same first component have the same second component. For all `x`{.Agda}, `y`{.Agda} and `y'`{.Agda}, if the pair of `x`{.Agda} and `y`{.Agda} belongs to the graph and the pair of `x`{.Agda} and `y'`{.Agda} also belongs to it, then `y`{.Agda} equals `y'`{.Agda}. This says nothing about which arguments occur in the graph, which is the business of the domain condition below.

**Definition** (`svAt`{.Agda}) The formula `svAt f`{.Agda} states single-valuedness of the graph at `f`{.Agda} with three unbounded universal quantifiers and two applications. In the innermost environment `x`{.Agda} is at position two, `y`{.Agda} at position one and `y'`{.Agda} at position zero, and the position of the graph is shifted by three.
<!--zh-->
## 单值性

一个图是单值的，当且仅当其中任意两个第一分量相同的对，第二分量也相同。对所有 `x`{.Agda}、`y`{.Agda} 和 `y'`{.Agda}，若 `x`{.Agda} 与 `y`{.Agda} 的对属于该图，`x`{.Agda} 与 `y'`{.Agda} 的对也属于该图，则 `y`{.Agda} 等于 `y'`{.Agda}。这并未说明哪些自变元出现在图中，那是下面定义域条件的事。

**定义** (`svAt`{.Agda}) 公式 `svAt f`{.Agda} 用三个无界全称量词和两个作用陈述 `f`{.Agda} 处的图是单值的。在最内层的环境中，`x`{.Agda} 在位置二，`y`{.Agda} 在位置一，`y'`{.Agda} 在位置零，图的位置移了三格。
<!--ja-->
## 一価性

グラフが一価であるとは、第一成分が同じ任意の二つの対が、第二成分も同じであることである。すべての `x`{.Agda}、`y`{.Agda}、`y'`{.Agda} について、`x`{.Agda} と `y`{.Agda} の対がグラフに属し、`x`{.Agda} と `y'`{.Agda} の対も属するなら、`y`{.Agda} は `y'`{.Agda} に等しい。これはグラフにどの引数が現れるかについては何も述べず、それは下の定義域の条件の問題である。

**定義** (`svAt`{.Agda}) 論理式 `svAt f`{.Agda} は、三つの非有界の全称量化子と二つの適用で、`f`{.Agda} のグラフの一価性を述べる。最も内側の環境では、`x`{.Agda} は位置二、`y`{.Agda} は位置一、`y'`{.Agda} は位置零にあり、グラフの位置は三つずれる。
<!--/-->

```agda
svAt : ∀ {n} → Fin n → Formula S n
svAt f = ∀̇ (∀̇ (∀̇ (
      appAt (suc (suc (suc f))) (suc (suc zero)) (suc zero)
  ⇒̇ (appAt (suc (suc (suc f))) (suc (suc zero)) zero
  ⇒̇ (var (suc zero) ≐ var zero)))))
```

<!--en-->
Both directions are stated for a fixed graph position `f`{.Agda} and a fixed environment `γ`{.Agda}, so that the external meaning is recorded once.
<!--zh-->
两个方向都是对固定的图位置 `f`{.Agda} 与固定的环境 `γ`{.Agda} 陈述的，使外部的含义只记录一次。
<!--ja-->
二つの向きは、固定されたグラフの位置 `f`{.Agda} と固定された環境 `γ`{.Agda} について述べられ、外側の意味は一度だけ記録される。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (f : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`at`{.Agda}) In the environment extended by `x`{.Agda}, `y`{.Agda} and `y'`{.Agda}, the first application is satisfied exactly when the pair of `x`{.Agda} and `y`{.Agda} belongs to the graph.
<!--zh-->
**引理** (`at`{.Agda}) 在被 `x`{.Agda}、`y`{.Agda}、`y'`{.Agda} 扩张后的环境中，第一个作用被满足，当且仅当 `x`{.Agda} 与 `y`{.Agda} 的对属于该图。
<!--ja-->
**補題** (`at`{.Agda}) `x`{.Agda}、`y`{.Agda}、`y'`{.Agda} で拡張された環境で、第一の適用が充足されるのは、`x`{.Agda} と `y`{.Agda} の対がグラフに属するときに限る。
<!--/-->

```agda
  private
    at : (x y y' : S)
       → ((y' ∷ y ∷ x ∷ γ) ⊨ appAt (suc (suc (suc f))) (suc (suc zero)) (suc zero))
       ≡ (pr (x .fst) (y .fst) ∈ (lookup f γ) .fst)
```

<!--en-->
**Proof** It is `appAt-adequate`{.Agda} at the shifted positions.
<!--zh-->
**证明** 这是 `appAt-adequate`{.Agda} 在位移后的位置处的实例。
<!--ja-->
**証明** これはずらされた位置での `appAt-adequate`{.Agda} である。
<!--/-->

```agda
    at x y y' = appAt-adequate (suc (suc (suc f))) (suc (suc zero)) (suc zero)
                  (y' ∷ y ∷ x ∷ γ)
```

<!--en-->
**Lemma** (`at'`{.Agda}) The same holds for the second application, with the pair of `x`{.Agda} and `y'`{.Agda}. Since both are paths between propositions, a proof can be moved across either of them by transport.
<!--zh-->
**引理** (`at'`{.Agda}) 对第二个作用同样成立，对应 `x`{.Agda} 与 `y'`{.Agda} 的对。二者都是命题之间的路径，所以证明可以沿其中任何一条传输。
<!--ja-->
**補題** (`at'`{.Agda}) 第二の適用についても、`x`{.Agda} と `y'`{.Agda} の対について同じことが成り立つ。どちらも命題の間のパスなので、証明は輸送によっていずれのパスを越えても移せる。
<!--/-->

```agda
    at' : (x y y' : S)
        → ((y' ∷ y ∷ x ∷ γ) ⊨ appAt (suc (suc (suc f))) (suc (suc zero)) zero)
        ≡ (pr (x .fst) (y' .fst) ∈ (lookup f γ) .fst)
    at' x y y' = appAt-adequate (suc (suc (suc f))) (suc (suc zero)) zero
                   (y' ∷ y ∷ x ∷ γ)
```

<!--en-->
**Lemma** (`svAt-out`{.Agda}) If `svAt f`{.Agda} is satisfied and the pairs of `x`{.Agda} with `y`{.Agda} and of `x`{.Agda} with `y'`{.Agda} both belong to the graph, then the underlying sets of `y`{.Agda} and `y'`{.Agda} are equal.
<!--zh-->
**引理** (`svAt-out`{.Agda}) 若 `svAt f`{.Agda} 被满足，且 `x`{.Agda} 与 `y`{.Agda} 的对、`x`{.Agda} 与 `y'`{.Agda} 的对都属于该图，则 `y`{.Agda} 与 `y'`{.Agda} 的[底层]{.gloss}集合相等。
<!--ja-->
**補題** (`svAt-out`{.Agda}) `svAt f`{.Agda} が充足され、`x`{.Agda} と `y`{.Agda} の対、`x`{.Agda} と `y'`{.Agda} の対がともにグラフに属するなら、`y`{.Agda} と `y'`{.Agda} の基礎となる集合は等しい。
<!--/-->

```agda
  svAt-out : ⟨ γ ⊨ svAt f ⟩♯
           → (x y y' : S) → Holds (lookup f γ) x y → Holds (lookup f γ) x y' → y .fst ≡ y' .fst
```

<!--en-->
**Proof** Satisfaction of the universal quantifiers is a function, which we apply at `x`{.Agda}, `y`{.Agda} and `y'`{.Agda}. The two memberships are first transported backwards along `at`{.Agda} and `at'`{.Agda} into the satisfactions of the antecedents. The conclusion is an equation of underlying sets, not of the elements of the model.
<!--zh-->
**证明** 全称量词的满足关系是一个函数，我们把它作用于 `x`{.Agda}、`y`{.Agda}、`y'`{.Agda}。两个成员关系先沿 `at`{.Agda} 与 `at'`{.Agda} 反向传输，变成前提的满足关系。结论是[底层]{.gloss}集合的等式，而不是模型元素的等式。
<!--ja-->
**証明** 全称量化子の充足は関数であり、これを `x`{.Agda}、`y`{.Agda}、`y'`{.Agda} に適用する。二つの帰属関係は、まず `at`{.Agda} と `at'`{.Agda} に沿って逆向きに輸送され、前提の充足になる。結論は基礎となる集合の等式であり、モデルの要素の等式ではない。
<!--/-->

```agda
  svAt-out h x y y' p q = h x y y'
    (subst ⟨_⟩♯ (sym (at x y y')) p) (subst ⟨_⟩♯ (sym (at' x y y')) q)
```

<!--en-->
**Lemma** (`svAt-in`{.Agda}) Conversely, a function that sends any two memberships with the same first component to the equality of the underlying sets of the values gives the satisfaction of `svAt f`{.Agda}.
<!--zh-->
**引理** (`svAt-in`{.Agda}) 反过来，把任何两个第一分量相同的成员关系送到值的[底层]{.gloss}集合之等式的函数，给出 `svAt f`{.Agda} 的满足关系。
<!--ja-->
**補題** (`svAt-in`{.Agda}) 逆に、第一成分が同じ二つの帰属関係を、値の基礎となる集合の等式に送る関数は、`svAt f`{.Agda} の充足を与える。
<!--/-->

```agda
  svAt-in : ((x y y' : S) → Holds (lookup f γ) x y → Holds (lookup f γ) x y' → y .fst ≡ y' .fst)
          → ⟨ γ ⊨ svAt f ⟩♯
```

<!--en-->
**Proof** This mirrors the extraction. The function `h`{.Agda} is applied to the data, with each external membership carried forward along `at`{.Agda} or `at'`{.Agda} into the satisfaction that the quantifiers expect.
<!--zh-->
**证明** 这是提取的镜像。函数 `h`{.Agda} 作用于这些数据，每个外部成员关系沿 `at`{.Agda} 或 `at'`{.Agda} 向前传输，变成量词所期待的满足关系。
<!--ja-->
**証明** これは取り出しの鏡像である。関数 `h`{.Agda} をこれらのデータに適用し、各外側の帰属関係を `at`{.Agda} または `at'`{.Agda} に沿って前向きに輸送して、量化子が期待する充足にする。
<!--/-->

```agda
  svAt-in h x y y' p q = h x y y'
    (subst ⟨_⟩♯ (at x y y') p) (subst ⟨_⟩♯ (at' x y y') q)
```

</div>
</details>

<!--en-->
## The domain

The application reader tells whether a given pair belongs to the graph. A graph may meet some arguments and miss others, so the next property asks which arguments have an entry at all. Having a value is a single unbounded existential: `inDomAt f x`{.Agda} says that some `y`{.Agda} has the pair of `x`{.Agda} and `y`{.Agda} in the graph at `f`{.Agda}. The quantifier ranges over the carrier `S`{.Agda} of the model, not over a stage of the hierarchy.

**Construction** (`inDomAt`{.Agda}) The formula `inDomAt f x`{.Agda} is this existential quantifier over the application reader.
<!--zh-->
## 定义域

作用读式告诉我们给定的对是否属于图。图可能在某些自变元处有条目而在另一些处没有，所以下一条性质问的是哪些自变元有条目。有取值是一个无界存在量化：`inDomAt f x`{.Agda} 说存在某个 `y`{.Agda}，使 `x`{.Agda} 与 `y`{.Agda} 的对属于 `f`{.Agda} 处的图。这个量词取遍模型的载体 `S`{.Agda}，而不是[层级]{.term-ref #hierarchy}的某一[层]{.term-ref #stage}。

**构造** (`inDomAt`{.Agda}) 公式 `inDomAt f x`{.Agda} 就是作用读式之上的这个存在量词。
<!--ja-->
## 定義域

適用の読解式は、与えられた対がグラフに属するかどうかを教える。グラフにはある引数で項目があり、別の引数では項目がないこともあるので、次の性質は、どの引数が項目をもつかを問う。値をもつことは一つの非有界存在量化である。`inDomAt f x`{.Agda} は、ある `y`{.Agda} について、`x`{.Agda} と `y`{.Agda} の対が `f`{.Agda} のグラフに属することを述べる。この量化子は、階層のある段階ではなく、モデルの台 `S`{.Agda} を走る。

**構成** (`inDomAt`{.Agda}) 論理式 `inDomAt f x`{.Agda} は、適用の読解式の上のこの存在量化子である。
<!--/-->

```agda
inDomAt : ∀ {n} → Fin n → Fin n → Formula S n
inDomAt f x = ∃̇ (appAt (suc f) (suc x) zero)
```

<!--en-->
**Theorem** (`inDomAt-adequate`{.Agda}) Satisfaction of `inDomAt f x`{.Agda} equals the sheaf existential over `S`{.Agda}: there merely is a `y`{.Agda} such that the pair of the projected entry at `x`{.Agda} with the projection of `y`{.Agda} belongs to the graph at `f`{.Agda}.
<!--zh-->
**定理** (`inDomAt-adequate`{.Agda}) `inDomAt f x`{.Agda} 的满足关系，等于 `S`{.Agda} 上的层化存在量化：仅仅存在 `y`{.Agda}，使 `x`{.Agda} 处元素的投影与 `y`{.Agda} 的投影所成的对属于 `f`{.Agda} 处的图。
<!--ja-->
**定理** (`inDomAt-adequate`{.Agda}) `inDomAt f x`{.Agda} の充足は `S`{.Agda} 上の層化存在量化に等しい。すなわち、`x`{.Agda} の要素の射影と `y`{.Agda} の射影の対が `f`{.Agda} のグラフに属するような `y`{.Agda} が、単に存在する。
<!--/-->

```agda
inDomAt-adequate : ∀ {n} (f x : Fin n) (γ : Vec S n)
  → (γ ⊨ inDomAt f x)
  ≡ (∃̃[ y ∶ S ] (pr ((lookup x γ) .fst) (y .fst) ∈ (lookup f γ) .fst))
```

<!--en-->
**Proof** Satisfaction of the existential is the sheaf existential of its fibres, so it suffices that the two sides agree at each `y`{.Agda}. That is `appAt-adequate`{.Agda} in the environment extended by `y`{.Agda}, and `funExt`{.Agda} with `cong`{.Agda} lifts it.
<!--zh-->
**证明** 存在量化的满足关系是其各纤维的层化存在量化，所以只需两边在每个 `y`{.Agda} 处一致。这就是 `appAt-adequate`{.Agda} 在被 `y`{.Agda} 扩张的环境中的实例，再由 `funExt`{.Agda} 与 `cong`{.Agda} 提升。
<!--ja-->
**証明** 存在量化の充足はそのファイバーの層化存在量化なので、両辺が各 `y`{.Agda} で一致すれば足りる。これは `y`{.Agda} で拡張された環境での `appAt-adequate`{.Agda} であり、`funExt`{.Agda} と `cong`{.Agda} がそれを持ち上げる。
<!--/-->

```agda
inDomAt-adequate f x γ =
  cong (λ (P : S → hProp♯ ℓ (ℓ-suc ℓ)) → ∃̃[ y ∶ S ] P y)
       (funExt (λ y → appAt-adequate (suc f) (suc x) zero (y ∷ γ)))
```

<!--en-->
**Construction** (`domAt`{.Agda}) The domain condition `domAt f d`{.Agda} compares a candidate set at `d`{.Agda} with the graph at `f`{.Agda}. For every element `x`{.Agda}, having a value implies membership in `d`{.Agda}, and membership in `d`{.Agda} implies having a value. The two implications are joined by a conjunction, since the object language has no biconditional.
<!--zh-->
**构造** (`domAt`{.Agda}) 定义域条件 `domAt f d`{.Agda} 把 `d`{.Agda} 处的候选集合与 `f`{.Agda} 处的图作比较。对每个元素 `x`{.Agda}，有取值蕴含属于 `d`{.Agda}，属于 `d`{.Agda} 也蕴含有取值。两个蕴含用合取连接，因为对象语言没有双条件。
<!--ja-->
**構成** (`domAt`{.Agda}) 定義域の条件 `domAt f d`{.Agda} は、`d`{.Agda} の候補の集合を `f`{.Agda} のグラフと比べる。各要素 `x`{.Agda} について、値をもつなら `d`{.Agda} に属し、`d`{.Agda} に属するなら値をもつ。対象言語には双条件がないので、二つの含意は連言で結ぶ。
<!--/-->

```agda
domAt : ∀ {n} → Fin n → Fin n → Formula S n
domAt f d = ∀̇ ( (inDomAt (suc f) zero ⇒̇ (var zero ∈̇ var (suc d)))
             ∧̇ ((var zero ∈̇ var (suc d)) ⇒̇ inDomAt (suc f) zero) )
```

<!--en-->
The three lemmas below are stated for a fixed graph position `f`{.Agda}, a candidate position `d`{.Agda} and an environment `γ`{.Agda}. The helper `step`{.Agda} fixes once the adequacy path for the quantified body.
<!--zh-->
下面三条引理是对固定的图位置 `f`{.Agda}、候选位置 `d`{.Agda} 和环境 `γ`{.Agda} 陈述的。辅助项 `step`{.Agda} 一次性固定了被量化主体的充分性路径。
<!--ja-->
以下の三つの補題は、固定されたグラフの位置 `f`{.Agda}、候補の位置 `d`{.Agda}、環境 `γ`{.Agda} について述べられる。補助項 `step`{.Agda} が、量化された本体の妥当性のパスを一度だけ固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (f d : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`step`{.Agda}) At an element `x`{.Agda}, satisfaction of the having-a-value formula equals the sheaf existential of the entries in the graph. Every transport below goes through this path.
<!--zh-->
**引理** (`step`{.Agda}) 在元素 `x`{.Agda} 处，「有取值」这条公式的满足关系，等于图中条目的层化存在量化。下面的每次传输都经过这条路径。
<!--ja-->
**補題** (`step`{.Agda}) 要素 `x`{.Agda} で、値をもつという論理式の充足は、グラフの項目の層化存在量化に等しい。以下の輸送はすべてこのパスを通る。
<!--/-->

```agda
  private
    step : (x : S)
         → ((x ∷ γ) ⊨ inDomAt (suc f) zero)
         ≡ (∃̃[ y ∶ S ] (pr (x .fst) (y .fst) ∈ (lookup f γ) .fst))
    step x = inDomAt-adequate (suc f) zero (x ∷ γ)
```

<!--en-->
**Lemma** (`domAt-out`{.Agda}) If `domAt f d`{.Agda} is satisfied and the pair of `x`{.Agda} and `y`{.Agda} belongs to the graph at `f`{.Agda}, then `x`{.Agda} belongs to `d`{.Agda}.
<!--zh-->
**引理** (`domAt-out`{.Agda}) 若 `domAt f d`{.Agda} 被满足，且 `x`{.Agda} 与 `y`{.Agda} 的对属于 `f`{.Agda} 处的图，则 `x`{.Agda} 属于 `d`{.Agda}。
<!--ja-->
**補題** (`domAt-out`{.Agda}) `domAt f d`{.Agda} が充足され、`x`{.Agda} と `y`{.Agda} の対が `f`{.Agda} のグラフに属するなら、`x`{.Agda} は `d`{.Agda} に属する。
<!--/-->

```agda
  domAt-out : ⟨ γ ⊨ domAt f d ⟩♯ → (x y : S)
            → pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst
            → x .fst ∈ᵗ (lookup d γ) .fst
```

<!--en-->
**Proof** The actual entry gives the sheaf existential `∣ y , p ∣♯`{.Agda}, which is transported backwards along `step x`{.Agda} into the satisfaction that the first implication expects. The output is a plain membership, with no existential left.
<!--zh-->
**证明** 实际的条目给出层化存在量化 `∣ y , p ∣♯`{.Agda}，它沿 `step x`{.Agda} 反向传输，变成第一个蕴含所期待的满足关系。输出是朴素的成员关系，不再有存在量化。
<!--ja-->
**証明** 実際の項目が層化存在量化 `∣ y , p ∣♯`{.Agda} を与え、これは `step x`{.Agda} に沿って逆向きに輸送されて、第一の含意が期待する充足になる。出力は素朴な帰属関係で、存在量化は残らない。
<!--/-->

```agda
  domAt-out h x y p = h x .fst (subst ⟨_⟩♯ (sym (step x)) ∣ y , p ∣♯)
```

<!--en-->
**Lemma** (`domAt-in`{.Agda}) Conversely, if `domAt f d`{.Agda} is satisfied and `x`{.Agda} belongs to `d`{.Agda}, then some entry of `x`{.Agda} merely exists in the graph. The existential is kept, because membership in the domain does not say which entry exists.
<!--zh-->
**引理** (`domAt-in`{.Agda}) 反过来，若 `domAt f d`{.Agda} 被满足，且 `x`{.Agda} 属于 `d`{.Agda}，则图中仅仅存在 `x`{.Agda} 的某个条目。存在量化被保留，因为属于定义域并不说明哪个条目存在。
<!--ja-->
**補題** (`domAt-in`{.Agda}) 逆に、`domAt f d`{.Agda} が充足され、`x`{.Agda} が `d`{.Agda} に属するなら、グラフに `x`{.Agda} の項目が単に存在する。存在量化は残される。定義域に属することは、どの項目が存在するかを述べないからである。
<!--/-->

```agda
  domAt-in : ⟨ γ ⊨ domAt f d ⟩♯ → (x : S) → x .fst ∈ᵗ (lookup d γ) .fst
           → ∥ (Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** Membership of `x`{.Agda} in `d`{.Agda} is fed to the second implication, and the result is transported forward along `step x`{.Agda}.
<!--zh-->
**证明** 把 `x`{.Agda} 属于 `d`{.Agda} 喂给第二个蕴含，再沿 `step x`{.Agda} 向前传输其结果。
<!--ja-->
**証明** `x`{.Agda} が `d`{.Agda} に属することを第二の含意に渡し、その結果を `step x`{.Agda} に沿って前向きに輸送する。
<!--/-->

```agda
  domAt-in h x m = subst ⟨_⟩♯ (step x) (h x .snd m)
```

<!--en-->
**Lemma** (`domAt-intro`{.Agda}) A candidate set can be certified from external evidence. Let `g`{.Agda} be a function that gives, for each element `x`{.Agda} of `S`{.Agda}, a pair of implications:
<!--zh-->
**引理** (`domAt-intro`{.Agda}) 候选集合可以由外部证据来验证。设 `g`{.Agda} 是这样的函数：对 `S`{.Agda} 的每个元素 `x`{.Agda}，它给出一对蕴含：
<!--ja-->
**補題** (`domAt-intro`{.Agda}) 候補の集合は、外側の証拠から認定できる。`g`{.Agda} を、`S`{.Agda} の各要素 `x`{.Agda} に対して、次の二つの含意の対を与える関数とする。
<!--/-->

```agda
  domAt-intro : ((x : S)
                 → (∥ (Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst)) ∥♯[ ℓ ]
                    → x .fst ∈ᵗ (lookup d γ) .fst)
```

<!--en-->
one from the merely existing entry of `x`{.Agda} to membership in `d`{.Agda}, and one in the other direction. Then `domAt f d`{.Agda} is satisfied.
<!--zh-->
一个从 `x`{.Agda} 的条目仅仅存在到属于 `d`{.Agda}，另一个反向。那么 `domAt f d`{.Agda} 被满足。
<!--ja-->
一つは `x`{.Agda} の項目が単に存在することから `d`{.Agda} への帰属へ、もう一つはその逆である。このとき `domAt f d`{.Agda} は充足される。
<!--/-->

```agda
                 × (x .fst ∈ᵗ (lookup d γ) .fst
                    → ∥ (Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst)) ∥♯[ ℓ ]))
              → ⟨ γ ⊨ domAt f d ⟩♯
```

<!--en-->
**Proof** For each `x`{.Agda} the proof is a pair. Its two components apply the two functions of `g x`{.Agda}, with the transport along `step x`{.Agda} in the direction that each side requires.
<!--zh-->
**证明** 对每个 `x`{.Agda}，证明是一个对。它的两个分量作用 `g x`{.Agda} 的两个函数，传输沿 `step x`{.Agda}，方向取决于两侧各自的需要。
<!--ja-->
**証明** 各 `x`{.Agda} について、証明は対である。その二つの成分は `g x`{.Agda} の二つの関数を適用し、`step x`{.Agda} に沿う輸送は各側が要求する向きに行う。
<!--/-->

```agda
  domAt-intro g x = (λ h → g x .fst (subst ⟨_⟩♯ (step x) h))
                  , (λ m → subst ⟨_⟩♯ (sym (step x)) (g x .snd m))
```

</div>
</details>

<!--en-->
## Pairs and codes inside the model

The adequacy theorems so far read formulas of the model outward. The remaining task runs the other way: to build, inside the model, sets whose projections are the ambient sets that the readers talk about. Everything rests on the Kuratowski pair of two elements of the model. The model has its own pairing `pairʟ`{.Agda}, and applying it along the Kuratowski scheme gives an internal pair of any two elements. It lies in the carrier by construction and needs no certificate.

**Construction** (`prʟ`{.Agda}) The internal pair `prʟ a b`{.Agda} is `pairʟ (pairʟ a a) (pairʟ a b)`{.Agda}, the model's version of `pr a b`{.Agda}, the pair of the singleton of `a`{.Agda} with `⁅ a , b ⁆`{.Agda}.
<!--zh-->
## 模型内部的对与码

到目前为止的充分性定理都是把模型中的公式向外读出。剩下的任务方向相反：在模型内部构造出这样的集合，它们的投影就是读式所谈论的外围集合。一切都建立在模型中两个元素的 Kuratowski 有序对上。模型有自己的配对 `pairʟ`{.Agda}，沿 Kuratowski 的方案应用它，就得到任意两个元素的内部对。这个对按构造落在载体中，不需要证书。

**构造** (`prʟ`{.Agda}) 内部的对 `prʟ a b`{.Agda} 是 `pairʟ (pairʟ a a) (pairʟ a b)`{.Agda}，即模型中的 `pr a b`{.Agda}，也就是 `a`{.Agda} 的单元素集与 `⁅ a , b ⁆`{.Agda} 构成的对。
<!--ja-->
## モデルの内部の対と符号

ここまでの妥当性定理は、モデルの論理式を外側へ読むものであった。残る課題は逆向きで、モデルの内部に、射影が読解式の語る外側の集合になるような集合を作ることである。すべてはモデルの二つの要素の Kuratowski 順序対に基づく。モデルは自身の対 `pairʟ`{.Agda} をもち、これを Kuratowski の方式に沿って適用すれば、任意の二つの要素の内部の対が得られる。それは構成により台に入り、証明書を要しない。

**構成** (`prʟ`{.Agda}) 内部の対 `prʟ a b`{.Agda} は `pairʟ (pairʟ a a) (pairʟ a b)`{.Agda} であり、`pr a b`{.Agda}、すなわち `a`{.Agda} の一元集合と `⁅ a , b ⁆`{.Agda} の対のモデルでの版である。
<!--/-->

```agda
prʟ : S → S → S
prʟ a b = pairʟ (pairʟ a a) (pairʟ a b)
```

<!--en-->
**Lemma** (`prʟ-fst`{.Agda}) The underlying set of the internal pair is the ambient pair of the underlying sets.
<!--zh-->
**引理** (`prʟ-fst`{.Agda}) 内部的对的[底层]{.gloss}集合，是各[底层]{.gloss}集合的外围对。
<!--ja-->
**補題** (`prʟ-fst`{.Agda}) 内部の対の基礎となる集合は、基礎となる集合の外側の対である。
<!--/-->

```agda
prʟ-fst : (a b : S) → (prʟ a b) .fst ≡ pr (a .fst) (b .fst)
```

<!--en-->
**Proof** The outer projection gives the pair of the two projections, by `pairʟ-fst`{.Agda}. The first component projects to the unordered pair of `a .fst`{.Agda} with itself, which `pair-singleton`{.Agda} collapses to the singleton of `a .fst`{.Agda}. The result is `pr (a .fst) (b .fst)`{.Agda}. Every code will be projected through this equation.
<!--zh-->
**证明** 外层的投影由 `pairʟ-fst`{.Agda} 给出两个投影的对。第一个分量投影为 `a .fst`{.Agda} 与自身的无序对，`pair-singleton`{.Agda} 把它塌缩成 `a .fst`{.Agda} 的单元素集。结果是 `pr (a .fst) (b .fst)`{.Agda}。每个码都要经由这个等式来投影。
<!--ja-->
**証明** 外側の射影は `pairʟ-fst`{.Agda} により二つの射影の対を与える。第一成分は `a .fst`{.Agda} とそれ自身の非順序対に射影され、`pair-singleton`{.Agda} がそれを `a .fst`{.Agda} の一元集合に畳む。結果は `pr (a .fst) (b .fst)`{.Agda} である。すべての符号はこの等式を通して射影される。
<!--/-->

```agda
prʟ-fst a b =
    pairʟ-fst (pairʟ a a) (pairʟ a b)
  ∙ cong₂ ⁅_,_⁆ (pairʟ-fst a a ∙ pair-singleton (a .fst)) (pairʟ-fst a b)
```

<!--en-->
**Lemma** (`prʟ-inj`{.Agda}) Equal internal pairs have equal components.
<!--zh-->
**引理** (`prʟ-inj`{.Agda}) 相等的内部对有相等的分量。
<!--ja-->
**補題** (`prʟ-inj`{.Agda}) 等しい内部の対は等しい成分をもつ。
<!--/-->

```agda
prʟ-inj : {a b c d : S} → prʟ a b ≡ prʟ c d → (a ≡ c) × (b ≡ d)
```

<!--en-->
**Proof** The injectivity `pr-inj`{.Agda} of the ambient pairing recovers the equations of the projected components from the equation `q`{.Agda} of ambient pairs. An element of the model is a set with a certificate, and the certificate `isL v`{.Agda} is a proposition, so `Σ≡Prop`{.Agda} concludes the equality of the elements from the equality of their first components.
<!--zh-->
**证明** 外围配对的单射性 `pr-inj`{.Agda} 从外围对的等式 `q`{.Agda} 还原出投影后各分量的等式。模型的元素是带证书的集合，而证书 `isL v`{.Agda} 是命题，所以 `Σ≡Prop`{.Agda} 由第一分量的相等推出元素的相等。
<!--ja-->
**証明** 外側の対の単射性 `pr-inj`{.Agda} が、外側の対の等式 `q`{.Agda} から射影された成分の等式を復元する。モデルの要素は証明書を伴う集合で、証明書 `isL v`{.Agda} は命題なので、`Σ≡Prop`{.Agda} が第一成分の等しさから要素の等しさを結論する。
<!--/-->

```agda
prʟ-inj {a} {b} {c} {d} e =
    Σ≡Prop (λ v → (isL v) .snd) (pr-inj q .fst)
  , Σ≡Prop (λ v → (isL v) .snd) (pr-inj q .snd)
```

<!--en-->
The equation `q`{.Agda} of ambient pairs is obtained by projecting the hypothesis: reverse `prʟ-fst a b`{.Agda}, apply the assumed equality under `fst`{.Agda}, and project the right pair by `prʟ-fst c d`{.Agda}.
<!--zh-->
外围对的等式 `q`{.Agda} 由投影假设得到：把 `prʟ-fst a b`{.Agda} 反过来用，在 `fst`{.Agda} 之下作用假设的等式，再用 `prʟ-fst c d`{.Agda} 投影右边的对。
<!--ja-->
外側の対の等式 `q`{.Agda} は仮定を射影して得られる。`prʟ-fst a b`{.Agda} を逆向きに使い、仮定の等式を `fst`{.Agda} の下で適用し、右の対を `prʟ-fst c d`{.Agda} で射影する。
<!--/-->

```agda
  where
  q : pr (a .fst) (b .fst) ≡ pr (c .fst) (d .fst)
  q = sym (prʟ-fst a b) ∙ cong (λ p → p .fst) e ∙ prʟ-fst c d
```

<!--en-->
**Lemma** (`numeralL-inj`{.Agda}) Internal numerals are injective. The proof projects with `numeralL-fst`{.Agda} and recovers the equality of the indices from the injectivity `#-inj′`{.Agda} of the ambient numerals.
<!--zh-->
**引理** (`numeralL-inj`{.Agda}) 内部数码是单射的。证明用 `numeralL-fst`{.Agda} 作投影，再由外围数码的单射性 `#-inj′`{.Agda} 还原出序号的相等。
<!--ja-->
**補題** (`numeralL-inj`{.Agda}) 内部の数項は単射である。証明は `numeralL-fst`{.Agda} で射影し、外側の数項の単射性 `#-inj′`{.Agda} から添字の等しさを復元する。
<!--/-->

```agda
numeralL-inj : {j k : ℕ} → numeralL j ≡ numeralL k → j ≡ k
numeralL-inj {j} {k} e =
  #-inj′ (sym (numeralL-fst j) ∙ cong (λ p → p .fst) e ∙ numeralL-fst k)
```

<!--en-->
**Construction** (`LCode`{.Agda}) The generic coding of syntax asks for an injective pairing and an injective numeral map on the carrier. With `prʟ`{.Agda} and `numeralL`{.Agda} instantiated at `𝒮ʟ`{.Agda} it codes terms and formulas into `S`{.Agda}. A code is an element of the model by construction, and distinct syntax has distinct codes.
<!--zh-->
**构造** (`LCode`{.Agda}) 语法的通用编码要求载体上有单射的配对和单射的数码映射。把 `prʟ`{.Agda} 与 `numeralL`{.Agda} 实例化在 `𝒮ʟ`{.Agda} 上，它就把词项和公式编码到 `S`{.Agda} 中。码按构造是模型的元素，不同的语法有不同的码。
<!--ja-->
**構成** (`LCode`{.Agda}) 構文の一般的な符号化は、台の上の単射な対の操作と単射な数項の写像を要求する。`prʟ`{.Agda} と `numeralL`{.Agda} を `𝒮ʟ`{.Agda} で具体化すると、項と論理式が `S`{.Agda} に符号化される。符号は構成によりモデルの要素であり、異なる構文は異なる符号をもつ。
<!--/-->

```agda
module LCode = FOL.Coding {ℓ} 𝒮ʟ prʟ prʟ-inj numeralL numeralL-inj
```

<!--en-->
**Lemma** (`tagBridge`{.Agda}) A tag pairs a numeral with a payload, so the internal tag projects to the ambient tag of the projected payload. The proof is `prʟ-fst`{.Agda} followed by `numeralL-fst`{.Agda} for the numeral.
<!--zh-->
**引理** (`tagBridge`{.Agda}) 标签把数码与载荷配成对，所以内部标签投影为投影后载荷的外围标签。证明是 `prʟ-fst`{.Agda}，再对数码用 `numeralL-fst`{.Agda}。
<!--ja-->
**補題** (`tagBridge`{.Agda}) タグは数項とペイロードの対なので、内部のタグは射影されたペイロードの外側のタグに射影される。証明は `prʟ-fst`{.Agda} と、数項についての `numeralL-fst`{.Agda} である。
<!--/-->

```agda
tagBridge : (k : ℕ) (x : S) → (LCode.mkTag k x) .fst ≡ VCode.mkTag k (x .fst)
tagBridge k x = prʟ-fst (numeralL k) x ∙ cong₂ pr (numeralL-fst k) refl
```

<!--en-->
**Lemma** (`codeBridgeTm`{.Agda}) The internal code of a term projects to the ambient code of the term whose constants are projected by `fst`{.Agda}. A constant is coded as the tag zero applied to itself, so this case is `tagBridge 0`{.Agda}.
<!--zh-->
**引理** (`codeBridgeTm`{.Agda}) 词项的内部码投影为这个词项的外围码，其中常元用 `fst`{.Agda} 投影。常元的码是对它自身施行标签零，所以这一情形就是 `tagBridge 0`{.Agda}。
<!--ja-->
**補題** (`codeBridgeTm`{.Agda}) 項の内部の符号は、定数を `fst`{.Agda} で射影した項の外側の符号に射影される。定数の符号はそれ自身にタグ零を付けたものなので、この場合は `tagBridge 0`{.Agda} である。
<!--/-->

```agda
codeBridgeTm : ∀ {n} (t : Term S n) → (LCode.⌜ t ⌝ᵗ) .fst ≡ VCode.⌜ mapTm (λ p → p .fst) t ⌝ᵗ
codeBridgeTm (con c) = tagBridge 0 c
```

<!--en-->
A variable is coded as the tag one applied to the numeral of its index. The extra `cong`{.Agda} moves the projection law `numeralL-fst`{.Agda} of that numeral under the tag.
<!--zh-->
变元的码是对其序号的数码施行标签一。多出来的 `cong`{.Agda} 把该数码的投影律 `numeralL-fst`{.Agda} 搬到标签之下。
<!--ja-->
変数の符号は、その添字の数項にタグ一を付けたものである。追加の `cong`{.Agda} は、その数項の射影の法則 `numeralL-fst`{.Agda} をタグの下へ移す。
<!--/-->

```agda
codeBridgeTm (var i) =
  tagBridge 1 (numeralL (toℕ i)) ∙ cong (VCode.mkTag 1) (numeralL-fst (toℕ i))
```

<!--en-->
**Theorem** (`codeBridge`{.Agda}) The internal code of a formula projects to the ambient code of the formula whose constants are projected by `fst`{.Agda}. This is what lets the ambient readers analyze codes built inside the model.
<!--zh-->
**定理** (`codeBridge`{.Agda}) 公式的内部码投影为这条公式的外围码，其中常元用 `fst`{.Agda} 投影。这使外围的读式可以分析模型内部构造的码。
<!--ja-->
**定理** (`codeBridge`{.Agda}) 論理式の内部の符号は、定数を `fst`{.Agda} で射影した論理式の外側の符号に射影される。これにより、外側の読解式がモデルの内部で作られた符号を解析できる。
<!--/-->

```agda
codeBridge : ∀ {n} (φ : Formula S n) → (LCode.⌜ φ ⌝) .fst ≡ VCode.⌜ mapFo (λ p → p .fst) φ ⌝
```

<!--en-->
**Proof** By recursion on the formula, one constructor at a time. The atoms pair two term codes under the tags zero and one: the payload path is `prʟ-fst`{.Agda} followed by `cong₂ pr`{.Agda} over the two bridges for terms.
<!--zh-->
**证明** 对公式作递归，一个构造子一个构造子地进行。原子公式在标签零和一之下把两个词项码配成对：载荷的路径是 `prʟ-fst`{.Agda}，再对两个词项桥用 `cong₂ pr`{.Agda}。
<!--ja-->
**証明** 論理式についての再帰により、構成子を一つずつ扱う。原子論理式はタグ零と一の下で二つの項の符号を対にする。ペイロードのパスは `prʟ-fst`{.Agda} と、二つの項の橋に対する `cong₂ pr`{.Agda} である。
<!--/-->

```agda
codeBridge (t ∈̇ u) = tagBridge 0 _ ∙ cong (VCode.mkTag 0)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridgeTm t) (codeBridgeTm u))
codeBridge (t ≐ u) = tagBridge 1 _ ∙ cong (VCode.mkTag 1)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridgeTm t) (codeBridgeTm u))
```

<!--en-->
The conjunction pairs the codes of its two subformulas under the tag two, so the payload path is `prʟ-fst`{.Agda} followed by `cong₂ pr`{.Agda} over the two recursive bridges.
<!--zh-->
合取在标签二之下把两个子公式的码配成对，所以载荷的路径是 `prʟ-fst`{.Agda}，再对两个递归的桥用 `cong₂ pr`{.Agda}。
<!--ja-->
連言はタグ二の下で二つの部分式の符号を対にするので、ペイロードのパスは `prʟ-fst`{.Agda} と、二つの再帰的な橋に対する `cong₂ pr`{.Agda} である。
<!--/-->

```agda
codeBridge (a ∧̇ b) = tagBridge 2 _ ∙ cong (VCode.mkTag 2)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridge a) (codeBridge b))
```

<!--en-->
Disjunction and implication repeat the pattern under the tags three and four.
<!--zh-->
析取与蕴含在标签三和四之下重复这一模式。
<!--ja-->
選言と含意は、タグ三と四の下で同じ型を繰り返す。
<!--/-->

```agda
codeBridge (a ∨̇ b) = tagBridge 3 _ ∙ cong (VCode.mkTag 3)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridge a) (codeBridge b))
codeBridge (a ⇒̇ b) = tagBridge 4 _ ∙ cong (VCode.mkTag 4)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridge a) (codeBridge b))
```

<!--en-->
Falsity has no subformula, and its code is the tag five applied to the numeral of zero, so one tag equation and the projection of that numeral suffice. The unbounded quantifiers carry a single subformula, so no pairing occurs and the payload path is the recursive bridge of the body.
<!--zh-->
假没有子公式，它的码是对零的数码施行标签五，所以一条标签等式加上该数码的投影就够了。无界量词只带一个子公式，所以不出现配对，载荷的路径就是主体的递归桥。
<!--ja-->
偽は部分式をもたず、その符号は零の数項にタグ五を付けたものなので、一つのタグの等式とその数項の射影で足りる。非有界量化子は部分式を一つだけもつので、対は現れず、ペイロードのパスは本体の再帰的な橋である。
<!--/-->

```agda
codeBridge ⊥̇       = tagBridge 5 _ ∙ cong (VCode.mkTag 5) (numeralL-fst 0)
codeBridge (∃̇ a)   = tagBridge 6 _ ∙ cong (VCode.mkTag 6) (codeBridge a)
codeBridge (∀̇ a)   = tagBridge 7 _ ∙ cong (VCode.mkTag 7) (codeBridge a)
```

<!--en-->
The bounded quantifiers pair a term with a formula. The payload path projects the outer pair and then applies the bridge for the term and the bridge for the formula to the two components. With this, the recursion covers all ten constructors.
<!--zh-->
有界量词把一个词项与一个公式配成对。载荷的路径先投影外层的对，再对两个分量分别用词项的桥和公式的桥。至此递归覆盖了全部十个构造子。
<!--ja-->
有界量化子は項と論理式を対にする。ペイロードのパスは外側の対を射影し、二つの成分に項の橋と論理式の橋をそれぞれ適用する。これで再帰は十個の構成子すべてを覆う。
<!--/-->

```agda
codeBridge (∀̇∈ t a) = tagBridge 8 _ ∙ cong (VCode.mkTag 8)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridgeTm t) (codeBridge a))
codeBridge (∃̇∈ t a) = tagBridge 9 _ ∙ cong (VCode.mkTag 9)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridgeTm t) (codeBridge a))
```

<!--en-->
## Environments

An environment over a domain `d`{.Agda} with values in `B`{.Agda} is a function whose values all lie in `B`{.Agda}. A candidate set `e`{.Agda}, a graph, qualifies when four conditions hold. It is single-valued, its domain is `d`{.Agda}, its values lie in `B`{.Agda}, and every member of `e`{.Agda} is a pair of a member of `d`{.Agda} with a member of `B`{.Agda}. The conditions are independent. The first three speak only about the members of `e`{.Agda} that are pairs, so a set with additional members that are not pairs would pass them, and the fourth condition excludes such members. Their conjunction `envOverAt`{.Agda} classifies a candidate, and it does not construct the set of all environments.

The single-valuedness and the domain are already available. We state the other two conditions, beginning with the values.
<!--zh-->
## 环境

定义域为 `d`{.Agda}、取值于 `B`{.Agda} 的环境，是取值全落在 `B`{.Agda} 中的函数。候选集合 `e`{.Agda}，即一张图，在四个条件同时成立时才合格：它是单值的，它的定义域是 `d`{.Agda}，它的取值落在 `B`{.Agda} 中，并且 `e`{.Agda} 的每个成员都是 `d`{.Agda} 的一个成员与 `B`{.Agda} 的一个成员所成的对。这些条件彼此独立。前三条只谈论 `e`{.Agda} 中是对的成员，所以带有额外的非对成员的集合也能通过它们，第四条条件把这样的成员排除。它们的合取 `envOverAt`{.Agda} 对候选作分类，而并不构造全部环境之集。

单值性和定义域已经有了。我们陈述另外两个条件，先从取值开始。
<!--ja-->
## 環境

定義域 `d`{.Agda} 上で `B`{.Agda} に値をとる環境とは、値がすべて `B`{.Agda} にある関数である。候補の集合 `e`{.Agda}、すなわちグラフが適格であるのは、四つの条件が成り立つときである。一価であること、定義域が `d`{.Agda} であること、値が `B`{.Agda} にあること、そして `e`{.Agda} の各成員が `d`{.Agda} の成員と `B`{.Agda} の成員の対であることである。これらの条件は互いに独立である。最初の三つは `e`{.Agda} の成員のうち対であるものだけについて述べるので、対でない成員を余分にもつ集合もそれらを通過する。第四の条件がそのような成員を排除する。これらの連言 `envOverAt`{.Agda} は候補を分類するだけで、すべての環境の集合を構成するわけではない。

一価性と定義域はすでにある。残る二つの条件を、値から順に述べる。
<!--/-->

<!--en-->
**Construction** (`valuesInAt`{.Agda}) The formula `valuesInAt f B`{.Agda} says that whenever the pair of `x`{.Agda} and `y`{.Agda} belongs to the graph at `f`{.Agda}, the value `y`{.Agda} belongs to the set at `B`{.Agda}. It constrains the existing entries only. It does not require a particular `x`{.Agda} to have a value, which is the domain condition.
<!--zh-->
**构造** (`valuesInAt`{.Agda}) 公式 `valuesInAt f B`{.Agda} 说，只要 `x`{.Agda} 与 `y`{.Agda} 的对属于 `f`{.Agda} 处的图，取值 `y`{.Agda} 就属于 `B`{.Agda} 处的集合。它只约束已有的条目，并不要求某个特定的 `x`{.Agda} 有取值，那是定义域条件的事。
<!--ja-->
**構成** (`valuesInAt`{.Agda}) 論理式 `valuesInAt f B`{.Agda} は、`x`{.Agda} と `y`{.Agda} の対が `f`{.Agda} のグラフに属するなら、値 `y`{.Agda} が `B`{.Agda} の集合に属することを述べる。これは既存の項目だけを制約する。特定の `x`{.Agda} が値をもつことは要求せず、それは定義域の条件の役目である。
<!--/-->

```agda
valuesInAt : ∀ {n} → Fin n → Fin n → Formula S n
valuesInAt f B = ∀̇ (∀̇ ( appAt (suc (suc f)) (suc zero) zero
                     ⇒̇ (var zero ∈̇ var (suc (suc B))) ))
```

<!--en-->
**Lemma** (`valuesInAt-out`{.Agda}) If `valuesInAt f B`{.Agda} is satisfied, then every pair of `x`{.Agda} and `y`{.Agda} in the graph at `f`{.Agda} has its value `y`{.Agda} in the set at `B`{.Agda}.
<!--zh-->
**引理** (`valuesInAt-out`{.Agda}) 若 `valuesInAt f B`{.Agda} 被满足，则 `f`{.Agda} 处的图中每个 `x`{.Agda} 与 `y`{.Agda} 的对，其取值 `y`{.Agda} 都在 `B`{.Agda} 处的集合中。
<!--ja-->
**補題** (`valuesInAt-out`{.Agda}) `valuesInAt f B`{.Agda} が充足されるなら、`f`{.Agda} のグラフにある `x`{.Agda} と `y`{.Agda} の各対について、値 `y`{.Agda} は `B`{.Agda} の集合にある。
<!--/-->

```agda
valuesInAt-out : ∀ {n} (f B : Fin n) (γ : Vec S n)
               → ⟨ γ ⊨ valuesInAt f B ⟩♯ → (x y : S)
               → pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst
               → y .fst ∈ᵗ (lookup B γ) .fst
```

<!--en-->
**Proof** Apply the quantifiers at `x`{.Agda} and `y`{.Agda}. The membership `p`{.Agda} is transported backwards along `appAt-adequate`{.Agda}, in the environment `y ∷ x ∷ γ`{.Agda}, into the satisfaction of the antecedent. No existential is involved.
<!--zh-->
**证明** 把量词作用于 `x`{.Agda} 与 `y`{.Agda}。成员关系 `p`{.Agda} 沿 `appAt-adequate`{.Agda} 在环境 `y ∷ x ∷ γ`{.Agda} 中反向传输，变成前提的满足关系。这里不涉及存在量化。
<!--ja-->
**証明** 量化子を `x`{.Agda} と `y`{.Agda} に適用する。帰属関係 `p`{.Agda} は、環境 `y ∷ x ∷ γ`{.Agda} で `appAt-adequate`{.Agda} に沿って逆向きに輸送され、前提の充足になる。存在量化は関わらない。
<!--/-->

```agda
valuesInAt-out f B γ h x y p = h x y
  (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc f)) (suc zero) zero (y ∷ x ∷ γ))) p)
```

<!--en-->
**Construction** (`pairsInAt`{.Agda}) The formula `pairsInAt e d B`{.Agda} is written with bounded quantifiers alone. For every member `s`{.Agda} of the graph at `e`{.Agda} there are a member `u`{.Agda} of the set at `d`{.Agda} and a member `v`{.Agda} of the set at `B`{.Agda} such that `s`{.Agda} is their pair. The body is `prAtL`{.Agda} at positions shifted by the three binders.
<!--zh-->
**构造** (`pairsInAt`{.Agda}) 公式 `pairsInAt e d B`{.Agda} 只用有界量词写成。对 `e`{.Agda} 处的图的每个成员 `s`{.Agda}，存在 `d`{.Agda} 处集合的成员 `u`{.Agda} 与 `B`{.Agda} 处集合的成员 `v`{.Agda}，使 `s`{.Agda} 是它们的对。主体是 `prAtL`{.Agda}，位置按三个约束子位移。
<!--ja-->
**構成** (`pairsInAt`{.Agda}) 論理式 `pairsInAt e d B`{.Agda} は有界量化子だけで書かれる。`e`{.Agda} のグラフの各成員 `s`{.Agda} について、`d`{.Agda} の集合の成員 `u`{.Agda} と `B`{.Agda} の集合の成員 `v`{.Agda} があって、`s`{.Agda} はそれらの対である。本体は三つの束縛子の分だけ位置をずらした `prAtL`{.Agda} である。
<!--/-->

```agda
pairsInAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
pairsInAt e d B =
  ∀̇∈ (var e) (∃̇∈ (var (suc d)) (∃̇∈ (var (suc (suc B)))
    (prAtL (suc (suc zero)) (suc zero) zero)))
```

<!--en-->
**Lemma** (`pairsIn-out`{.Agda}) If `pairsInAt e d B`{.Agda} is satisfied and `s`{.Agda} belongs to the graph at `e`{.Agda}, then there merely exist `u`{.Agda} in the set at `d`{.Agda} and `v`{.Agda} in the set at `B`{.Agda} such that the underlying set of `s`{.Agda} is the pair of the underlying sets of `u`{.Agda} and `v`{.Agda}. The conclusion is a sheaf existential, because the formula asserts the witnesses only merely.
<!--zh-->
**引理** (`pairsIn-out`{.Agda}) 若 `pairsInAt e d B`{.Agda} 被满足，且 `s`{.Agda} 属于 `e`{.Agda} 处的图，则仅仅存在 `d`{.Agda} 处集合中的 `u`{.Agda} 与 `B`{.Agda} 处集合中的 `v`{.Agda}，使 `s`{.Agda} 的[底层]{.gloss}集合是它们的[底层]{.gloss}集合所成的对。结论是层化存在量化，因为公式只是仅仅断言有见证。
<!--ja-->
**補題** (`pairsIn-out`{.Agda}) `pairsInAt e d B`{.Agda} が充足され、`s`{.Agda} が `e`{.Agda} のグラフに属するなら、`d`{.Agda} の集合の `u`{.Agda} と `B`{.Agda} の集合の `v`{.Agda} で、`s`{.Agda} の基礎となる集合がそれらの基礎となる集合の対であるものが、単に存在する。この論理式は証人を単に存在すると主張するだけなので、結論は層化存在量化である。
<!--/-->

```agda
pairsIn-out : ∀ {n} (e d B : Fin n) (γ : Vec S n) → ⟨ γ ⊨ pairsInAt e d B ⟩♯
            → (s : S) → s .fst ∈ᵗ (lookup e γ) .fst
```

<!--en-->
The conclusion lists the two witnesses with their memberships and the equation, under the sheaf existential.
<!--zh-->
结论在层化存在量化之下列出两个见证、它们的成员关系以及那条等式。
<!--ja-->
結論は、層化存在量化の下で、二つの証人とそれらの帰属関係、そして等式を並べる。
<!--/-->

```agda
            → ∥ (Σ[ u ∶ S ] (Σ[ v ∶ S ]
                  ((u .fst ∈ᵗ (lookup d γ) .fst)
                   × ((v .fst ∈ᵗ (lookup B γ) .fst)
                      × (s .fst ≡ pr (u .fst) (v .fst)))))) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The hypothesis applied to `s`{.Agda} is a sheaf existential for `u`{.Agda} with witness `t`{.Agda}, and its body is another one for `v`{.Agda}. The operations `bind♯`{.Agda} and `map♯`{.Agda} peel the two layers into a sheaf existential of the result.
<!--zh-->
**证明** 假设作用于 `s`{.Agda} 得到关于 `u`{.Agda} 的层化存在量化，见证为 `t`{.Agda}，它的主体是关于 `v`{.Agda} 的另一个。运算 `bind♯`{.Agda} 与 `map♯`{.Agda} 把两重剥开，得到结果的层化存在量化。
<!--ja-->
**証明** 仮定を `s`{.Agda} に適用すると `u`{.Agda} についての層化存在量化が得られ、その証人が `t`{.Agda} で、本体は `v`{.Agda} についてのもう一つの層化存在量化である。演算 `bind♯`{.Agda} と `map♯`{.Agda} が二つの段を剥がして、結果の層化存在量化にする。
<!--/-->

```agda
pairsIn-out e d B γ h s s∈ = bind♯ (h s s∈) (λ t →
  map♯ (λ r → t .fst , (r .fst , (t .snd .fst , (r .snd .fst ,
```

<!--en-->
The equation comes from `prAtL-adequate`{.Agda} in the environment `r .fst ∷ t .fst ∷ s ∷ γ`{.Agda}, which turns the satisfaction of the pair reader into `s .fst ≡ pr (u .fst) (v .fst)`{.Agda}.
<!--zh-->
等式来自 `prAtL-adequate`{.Agda} 在环境 `r .fst ∷ t .fst ∷ s ∷ γ`{.Agda} 中的实例，它把对的读式的满足关系变成 `s .fst ≡ pr (u .fst) (v .fst)`{.Agda}。
<!--ja-->
等式は、環境 `r .fst ∷ t .fst ∷ s ∷ γ`{.Agda} での `prAtL-adequate`{.Agda} から来て、対の読解式の充足を `s .fst ≡ pr (u .fst) (v .fst)`{.Agda} に変える。
<!--/-->

```agda
         subst ⟨_⟩♯ (prAtL-adequate (suc (suc zero)) (suc zero) zero
                       (r .fst ∷ t .fst ∷ s ∷ γ)) (r .snd .snd)))))
```

<!--en-->
The last argument is the proof for the inner layer.
<!--zh-->
最后一个参数是内层的证明。
<!--ja-->
最後の引数は内側の段の証明である。
<!--/-->

```agda
       (t .snd .snd))
```

<!--en-->
**Lemma** (`pairsIn-in`{.Agda}) Conversely, let a function give, for each member `s`{.Agda} of the graph at `e`{.Agda}, the merely existing witnesses `u`{.Agda} and `v`{.Agda} as above
<!--zh-->
**引理** (`pairsIn-in`{.Agda}) 反过来，设有一个函数，对 `e`{.Agda} 处的图的每个成员 `s`{.Agda}，给出如上所述仅仅存在的见证 `u`{.Agda} 与 `v`{.Agda}
<!--ja-->
**補題** (`pairsIn-in`{.Agda}) 逆に、関数が、`e`{.Agda} のグラフの各成員 `s`{.Agda} に対して、上のように単に存在する証人 `u`{.Agda} と `v`{.Agda} を与えるとする
<!--/-->

```agda
pairsIn-in : ∀ {n} (e d B : Fin n) (γ : Vec S n)
           → ((s : S) → s .fst ∈ᵗ (lookup e γ) .fst
              → ∥ (Σ[ u ∶ S ] (Σ[ v ∶ S ]
```

<!--en-->
with their memberships and the equation. Then `pairsInAt e d B`{.Agda} is satisfied.
<!--zh-->
连同它们的成员关系与那条等式。那么 `pairsInAt e d B`{.Agda} 被满足。
<!--ja-->
それらの帰属関係と等式とともに。このとき `pairsInAt e d B`{.Agda} は充足される。
<!--/-->

```agda
                    ((u .fst ∈ᵗ (lookup d γ) .fst)
                     × ((v .fst ∈ᵗ (lookup B γ) .fst)
                        × (s .fst ≡ pr (u .fst) (v .fst)))))) ∥♯[ ℓ ])
           → ⟨ γ ⊨ pairsInAt e d B ⟩♯
```

<!--en-->
**Proof** The data of the hypothesis are rearranged under the sheaf existential by `map♯`{.Agda}, so the existential is rebuilt around the rearranged data rather than eliminated. The witnesses pass through with their memberships.
<!--zh-->
**证明** 假设中的数据在层化存在量化之下由 `map♯`{.Agda} 重新排列，所以存在量化是围绕重排后的数据重建的，而不是被消去。见证连同它们的成员关系原样通过。
<!--ja-->
**証明** 仮定のデータは、層化存在量化の下で `map♯`{.Agda} によって並べ替えられる。したがって存在量化は除去されるのではなく、並べ替えられたデータの周りに作り直される。証人はその帰属関係とともにそのまま通る。
<!--/-->

```agda
pairsIn-in e d B γ k s s∈ = map♯
  (λ t → t .fst , (t .snd .snd .fst , ∣ t .snd .fst , (t .snd .snd .snd .fst ,
```

<!--en-->
The pair equation is carried to the satisfaction of the body of `pairsInAt`{.Agda} by transporting backwards along `prAtL-adequate`{.Agda}, in the environment extended by the witnesses.
<!--zh-->
对的等式沿 `prAtL-adequate`{.Agda} 在被见证扩张的环境中反向传输，变成 `pairsInAt`{.Agda} 的主体的满足关系。
<!--ja-->
対の等式は、証人で拡張された環境で `prAtL-adequate`{.Agda} に沿って逆向きに輸送されて、`pairsInAt`{.Agda} の本体の充足になる。
<!--/-->

```agda
     subst ⟨_⟩♯ (sym (prAtL-adequate (suc (suc zero)) (suc zero) zero
                        (t .snd .fst ∷ t .fst ∷ s ∷ γ))) (t .snd .snd .snd .snd)) ∣♯))
```

<!--en-->
The remaining argument is the function itself, applied at `s`{.Agda} and its membership.
<!--zh-->
剩下的参数是函数本身，作用于 `s`{.Agda} 及其成员关系。
<!--ja-->
残る引数は関数そのもので、`s`{.Agda} とその帰属関係に適用される。
<!--/-->

```agda
  (k s s∈)
```

<!--en-->
**Definition** (`envOverAt`{.Agda}) The formula `envOverAt e d B`{.Agda} conjoins the four conditions: single-valuedness of the graph at `e`{.Agda}, its domain `d`{.Agda}, its values in `B`{.Agda}, and its members being pairs of a member of `d`{.Agda} with a member of `B`{.Agda}. It says when a given set is an environment over `d`{.Agda} into `B`{.Agda}.
<!--zh-->
**定义** (`envOverAt`{.Agda}) 公式 `envOverAt e d B`{.Agda} 把四个条件合取起来：`e`{.Agda} 处的图是单值的，它的定义域是 `d`{.Agda}，它的取值在 `B`{.Agda} 中，它的成员都是 `d`{.Agda} 的成员与 `B`{.Agda} 的成员所成的对。它说明一个给定的集合在何时是 `d`{.Agda} 上取值于 `B`{.Agda} 的环境。
<!--ja-->
**定義** (`envOverAt`{.Agda}) 論理式 `envOverAt e d B`{.Agda} は四つの条件の連言である。`e`{.Agda} のグラフが一価であること、定義域が `d`{.Agda} であること、値が `B`{.Agda} にあること、成員が `d`{.Agda} の成員と `B`{.Agda} の成員の対であること。これは、与えられた集合がいつ `d`{.Agda} 上で `B`{.Agda} に値をとる環境であるかを述べる。
<!--/-->

```agda
envOverAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
envOverAt e d B =
  svAt e ∧̇ (domAt e d ∧̇ (valuesInAt e B ∧̇ pairsInAt e d B))
```

<!--en-->
An anonymous module fixes the length, the three positions, an environment `γ`{.Agda} and a proof `h`{.Agda} that `γ`{.Agda} satisfies the conjunction, so that the four projections can be stated once.
<!--zh-->
一个匿名模块固定长度、三个位置、环境 `γ`{.Agda} 以及 `γ`{.Agda} 满足该合取的证明 `h`{.Agda}，使四个投影只需陈述一次。
<!--ja-->
無名モジュールが、長さ、三つの位置、環境 `γ`{.Agda}、そして `γ`{.Agda} がこの連言を充足するという証明 `h`{.Agda} を固定し、四つの射影を一度だけ述べればよいようにする。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (e d B : Fin n) (γ : Vec S n) (h : ⟨ γ ⊨ envOverAt e d B ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`envOver-sv`{.Agda} `envOver-dom`{.Agda} `envOver-values`{.Agda} `envOver-pairs`{.Agda})

- `envOver-sv`{.Agda} is the single-valuedness of the graph at `e`{.Agda}.
- `envOver-dom`{.Agda} is the domain condition relating the graph at `e`{.Agda} and the set at `d`{.Agda}.
- `envOver-values`{.Agda} is the value condition toward the set at `B`{.Agda}.
- `envOver-pairs`{.Agda} is the pairs condition.

Each is a component of the nested pair that satisfaction of a fourfold conjunction is. An argument that needs one aspect of being an environment can take it without rebuilding the conjunction.
<!--zh-->
**构造** (`envOver-sv`{.Agda} `envOver-dom`{.Agda} `envOver-values`{.Agda} `envOver-pairs`{.Agda})

- `envOver-sv`{.Agda} 是 `e`{.Agda} 处的图的单值性。
- `envOver-dom`{.Agda} 是联系 `e`{.Agda} 处的图与 `d`{.Agda} 处集合的定义域条件。
- `envOver-values`{.Agda} 是朝向 `B`{.Agda} 处集合的取值条件。
- `envOver-pairs`{.Agda} 是成员皆为对的条件。

每一个都是四重合取的满足关系这一嵌套对的一个分量。只需要环境性的某一方面的论证，可以直接取用它，而不必重建合取。
<!--ja-->
**構成** (`envOver-sv`{.Agda} `envOver-dom`{.Agda} `envOver-values`{.Agda} `envOver-pairs`{.Agda})

- `envOver-sv`{.Agda} は `e`{.Agda} のグラフの一価性である。
- `envOver-dom`{.Agda} は `e`{.Agda} のグラフと `d`{.Agda} の集合を関係づける定義域の条件である。
- `envOver-values`{.Agda} は `B`{.Agda} の集合へ向かう値の条件である。
- `envOver-pairs`{.Agda} は成員がすべて対であるという条件である。

どれも、四重の連言の充足である入れ子の対の一つの成分である。環境であることの一つの側面だけが要る議論は、連言を作り直さずにそれを取り出せる。
<!--/-->

```agda
  envOver-sv     : ⟨ γ ⊨ svAt e ⟩♯
  envOver-sv     = h .fst
  envOver-dom    : ⟨ γ ⊨ domAt e d ⟩♯
  envOver-dom    = h .snd .fst
```

<!--en-->
The value and pairs conditions are the remaining two components.
<!--zh-->
取值条件与成员皆为对的条件是其余两个分量。
<!--ja-->
値の条件と対の条件が、残る二つの成分である。
<!--/-->

```agda
  envOver-values : ⟨ γ ⊨ valuesInAt e B ⟩♯
  envOver-values = h .snd .snd .fst
  envOver-pairs  : ⟨ γ ⊨ pairsInAt e d B ⟩♯
  envOver-pairs  = h .snd .snd .snd
```

</div>
</details>

<!--en-->
**Lemma** (`valuesInAt-in`{.Agda}) The introduction direction of the value condition was not extracted earlier. Let a function send any pair of `x`{.Agda} and `y`{.Agda} in the graph at `f`{.Agda} to the membership of `y`{.Agda} in the set at `B`{.Agda}. Then `valuesInAt f B`{.Agda} is satisfied.
<!--zh-->
**引理** (`valuesInAt-in`{.Agda}) 取值条件的引入方向前面还没有提取过。设有一个函数，把 `f`{.Agda} 处的图中任一 `x`{.Agda} 与 `y`{.Agda} 的对送到 `y`{.Agda} 属于 `B`{.Agda} 处集合的成员关系。那么 `valuesInAt f B`{.Agda} 被满足。
<!--ja-->
**補題** (`valuesInAt-in`{.Agda}) 値の条件の導入の向きは、これまで取り出していない。関数が、`f`{.Agda} のグラフにある `x`{.Agda} と `y`{.Agda} の任意の対を、`y`{.Agda} が `B`{.Agda} の集合に属するという帰属関係に送るとする。このとき `valuesInAt f B`{.Agda} は充足される。
<!--/-->

```agda
valuesInAt-in : ∀ {n} (f B : Fin n) (γ : Vec S n)
              → ((x y : S) → pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst
                 → y .fst ∈ᵗ (lookup B γ) .fst)
              → ⟨ γ ⊨ valuesInAt f B ⟩♯
```

<!--en-->
**Proof** The two quantifiers are applied, and the external membership is carried forward along `appAt-adequate`{.Agda} into the satisfaction of the antecedent.
<!--zh-->
**证明** 把两个量词作用上去，外部的成员关系沿 `appAt-adequate`{.Agda} 向前传输，变成前提的满足关系。
<!--ja-->
**証明** 二つの量化子を適用し、外側の帰属関係を `appAt-adequate`{.Agda} に沿って前向きに輸送して前提の充足にする。
<!--/-->

```agda
valuesInAt-in f B γ k x y hp = k x y
  (subst ⟨_⟩♯ (appAt-adequate (suc (suc f)) (suc zero) zero (y ∷ x ∷ γ)) hp)
```

<!--en-->
Every reader above inspects only the underlying sets that the environment places at its positions. The description of an environment therefore depends on an environment only through three projected sets: the graph, the domain and the range. If two environments, possibly of different lengths, place the same three sets at the positions that the description consults, the description holds in one exactly when it holds in the other.

**Theorem** (`envOverAt-transport`{.Agda}) Let `γ`{.Agda} and `γ'`{.Agda} be environments of lengths `n`{.Agda} and `n'`{.Agda}, with three positions chosen in each.
<!--zh-->
上面的每个读式，都只检查环境放在各位置上的[底层]{.gloss}集合。因此环境的描述只通过三个投影后的集合依赖于环境：图、定义域和值域。若两个环境 (长度可以不同) 在描述所查阅的位置上放着同样的三个集合，则描述在其中一个环境中成立，当且仅当它在另一个中成立。

**定理** (`envOverAt-transport`{.Agda}) 设 `γ`{.Agda} 与 `γ'`{.Agda} 是长度分别为 `n`{.Agda} 与 `n'`{.Agda} 的环境，各自选定三个位置。
<!--ja-->
上の読解式はどれも、環境が各位置に置く基礎となる集合だけを調べる。したがって環境の記述は、環境に依存するのは三つの射影された集合、すなわちグラフ、定義域、値域を通してだけである。二つの環境が、長さは異なってもよいが、記述が参照する位置に同じ三つの集合を置くなら、記述は一方で成り立つことと他方で成り立つことが同値である。

**定理** (`envOverAt-transport`{.Agda}) `γ`{.Agda} と `γ'`{.Agda} を長さ `n`{.Agda} と `n'`{.Agda} の環境とし、それぞれに三つの位置を選ぶ。
<!--/-->

```agda
envOverAt-transport : ∀ {n n'} (γ : Vec S n) (γ' : Vec S n')
                      (e d B : Fin n) (e' d' B' : Fin n')
```

<!--en-->
Suppose that the underlying sets of the graph, the domain and the range agree between the two sides, by the paths `qe`{.Agda}, `qd`{.Agda} and `qb`{.Agda}. Then `γ`{.Agda} satisfies `envOverAt e d B`{.Agda} only if `γ'`{.Agda} satisfies `envOverAt e' d' B'`{.Agda}. Nothing is assumed about how the positions on the two sides are related.
<!--zh-->
设图、定义域和值域的[底层]{.gloss}集合在两侧一致，由路径 `qe`{.Agda}、`qd`{.Agda}、`qb`{.Agda} 给出。那么只要 `γ`{.Agda} 满足 `envOverAt e d B`{.Agda}，`γ'`{.Agda} 就满足 `envOverAt e' d' B'`{.Agda}。关于两侧的位置如何相互联系，不作任何假设。
<!--ja-->
グラフ、定義域、値域の基礎となる集合が両側で一致し、パス `qe`{.Agda}、`qd`{.Agda}、`qb`{.Agda} で与えられるとする。このとき `γ`{.Agda} が `envOverAt e d B`{.Agda} を充足するなら、`γ'`{.Agda} は `envOverAt e' d' B'`{.Agda} を充足する。両側の位置がどう関係するかについては、何も仮定しない。
<!--/-->

```agda
                    → (lookup e γ) .fst ≡ (lookup e' γ') .fst
                    → (lookup d γ) .fst ≡ (lookup d' γ') .fst
                    → (lookup B γ) .fst ≡ (lookup B' γ') .fst
                    → ⟨ γ ⊨ envOverAt e d B ⟩♯ → ⟨ γ' ⊨ envOverAt e' d' B' ⟩♯
```

<!--en-->
**Proof** The satisfaction of the conjunction is built conjunct by conjunct. For single-valuedness, the extraction lemma `svAt-out`{.Agda} at `γ`{.Agda} is composed with the introduction lemma `svAt-in`{.Agda} at `γ'`{.Agda}, and the memberships of the two pairs are moved between the graphs along the path `at`{.Agda}. The equality of the values needs no transport, since it is an equation of underlying sets.
<!--zh-->
**证明** 合取的满足关系逐个合取项地构造。对单值性，把 `γ`{.Agda} 处的提取引理 `svAt-out`{.Agda} 与 `γ'`{.Agda} 处的引入引理 `svAt-in`{.Agda} 复合，两个对的成员关系沿路径 `at`{.Agda} 在两张图之间移动。取值的相等不需要传输，因为它是[底层]{.gloss}集合的等式。
<!--ja-->
**証明** 連言の充足は連言項ごとに作る。一価性については、`γ`{.Agda} での取り出しの補題 `svAt-out`{.Agda} と `γ'`{.Agda} での導入の補題 `svAt-in`{.Agda} を合成し、二つの対の帰属関係をパス `at`{.Agda} に沿って二つのグラフの間で移す。値の等しさは基礎となる集合の等式なので、輸送は要らない。
<!--/-->

```agda
envOverAt-transport γ γ' e d B e' d' B' qe qd qb h =
    svAt-in e' γ' (λ x y y' p q →
      svAt-out e γ (envOver-sv e d B γ h) x y y'
        (subst ⟨_⟩♯ (sym (at x y)) p) (subst ⟨_⟩♯ (sym (at x y')) q))
```

<!--en-->
For the domain, the introduction lemma `domAt-intro`{.Agda} at `γ'`{.Agda} asks for two implications. The first reads: having a value forces membership in the domain. Membership in `d`{.Agda} is obtained from the existing entry by `domAt-out`{.Agda} at `γ`{.Agda}, with the existential eliminated by `recΩ`{.Agda}, since the goal is a membership.
<!--zh-->
对定义域，`γ'`{.Agda} 处的引入引理 `domAt-intro`{.Agda} 要求两个蕴含。第一个是：有取值蕴含属于定义域。属于 `d`{.Agda} 由 `γ`{.Agda} 处的 `domAt-out`{.Agda} 从已有的条目得到，存在量化用 `recΩ`{.Agda} 消去，因为目标是成员关系。
<!--ja-->
定義域については、`γ'`{.Agda} での導入の補題 `domAt-intro`{.Agda} が二つの含意を求める。第一は、値をもつなら定義域に属する、というものである。`d`{.Agda} への帰属は、`γ`{.Agda} での `domAt-out`{.Agda} により既存の項目から得られ、存在量化は `recΩ`{.Agda} で除去される。ゴールが帰属関係だからである。
<!--/-->

```agda
  , ( domAt-intro e' d' γ'
      (λ x → (λ m → subst (x .fst ∈ᵗ_) qd
                (recΩ (x .fst ∈ (lookup d γ) .fst)
```

<!--en-->
The resulting membership is carried across to `d'`{.Agda} by the path `qd`{.Agda}.
<!--zh-->
所得的成员关系再沿路径 `qd`{.Agda} 搬到 `d'`{.Agda}。
<!--ja-->
得られた帰属関係は、パス `qd`{.Agda} によって `d'`{.Agda} へ運ばれる。
<!--/-->

```agda
                  (λ t → domAt-out e d γ (envOver-dom e d B γ h) x (t .fst)
                           (subst ⟨_⟩♯ (sym (at x (t .fst))) (t .snd)))
                  m))
```

<!--en-->
The second implication reads in the other direction: membership in the domain forces an entry. A membership in `d'`{.Agda} is moved back along the symmetry of `qd`{.Agda}, `domAt-in`{.Agda} at `γ`{.Agda} gives the merely existing entry, and `map♯`{.Agda} replaces the satisfaction in its body by the form at `γ'`{.Agda}. The value passes through unchanged, because the entries are elements of `S`{.Agda} on both sides.
<!--zh-->
第二个蕴含朝另一个方向：属于定义域蕴含有条目。`d'`{.Agda} 中的成员关系沿 `qd`{.Agda} 的对称搬回，`γ`{.Agda} 处的 `domAt-in`{.Agda} 给出仅仅存在的条目，`map♯`{.Agda} 把它主体中的满足关系换成 `γ'`{.Agda} 处的形式。取值原样通过，因为条目在两侧都是 `S`{.Agda} 的元素。
<!--ja-->
第二の含意は逆向きである。定義域に属するなら項目がある。`d'`{.Agda} への帰属を `qd`{.Agda} の対称に沿って戻し、`γ`{.Agda} での `domAt-in`{.Agda} が単に存在する項目を与え、`map♯`{.Agda} がその本体の充足を `γ'`{.Agda} での形に置き換える。項目は両側で `S`{.Agda} の要素なので、値はそのまま通る。
<!--/-->

```agda
            , (λ hx → map♯ (λ t → t .fst , subst ⟨_⟩♯ (at x (t .fst)) (t .snd))
                (domAt-in e d γ (envOver-dom e d B γ h) x
                  (subst (x .fst ∈ᵗ_) (sym qd) hx))))
```

<!--en-->
For the values, a pair in the graph at `e'`{.Agda} is moved to the graph at `e`{.Agda} along the path `at`{.Agda}, `valuesInAt-out`{.Agda} at `γ`{.Agda} gives the membership of the value in the set at `B`{.Agda}, and one transport along `qb`{.Agda} gives the membership in the set at `B'`{.Agda}. Then `valuesInAt-in`{.Agda} at `γ'`{.Agda} closes the clause.
<!--zh-->
对取值，`e'`{.Agda} 处图中的一个对沿路径 `at`{.Agda} 移到 `e`{.Agda} 处的图，`γ`{.Agda} 处的 `valuesInAt-out`{.Agda} 给出取值属于 `B`{.Agda} 处集合的成员关系，再沿 `qb`{.Agda} 传输一次，就得到属于 `B'`{.Agda} 处集合的成员关系。然后 `γ'`{.Agda} 处的 `valuesInAt-in`{.Agda} 合上这条子句。
<!--ja-->
値については、`e'`{.Agda} のグラフにある対を、パス `at`{.Agda} に沿って `e`{.Agda} のグラフへ移し、`γ`{.Agda} での `valuesInAt-out`{.Agda} が値の `B`{.Agda} の集合への帰属を与え、`qb`{.Agda} に沿って一度輸送すると `B'`{.Agda} の集合への帰属が得られる。続いて `γ'`{.Agda} での `valuesInAt-in`{.Agda} が節を閉じる。
<!--/-->

```agda
    , ( valuesInAt-in e' B' γ'
        (λ x y p → subst (y .fst ∈ᵗ_) qb
          (valuesInAt-out e B γ (envOver-values e d B γ h) x y
            (subst ⟨_⟩♯ (sym (at x y)) p)))
```

<!--en-->
The pairs clause is the last to move, and the transports stay inside the sheaf existential. Reading the clause at `γ`{.Agda} through `pairsIn-out`{.Agda} gives, merely, witnesses for the pair of a member of the graph, and `pairsIn-in`{.Agda} at `γ'`{.Agda} rebuilds the clause.
<!--zh-->
成员皆为对的子句最后移动，传输都留在层化存在量化之内。通过 `pairsIn-out`{.Agda} 读出 `γ`{.Agda} 处的子句，仅仅得到图的成员作为对的见证，`γ'`{.Agda} 处的 `pairsIn-in`{.Agda} 再把子句重建出来。
<!--ja-->
対の節が最後に移され、輸送は層化存在量化の内側にとどまる。`pairsIn-out`{.Agda} で `γ`{.Agda} の節を読むと、グラフの成員が対であることの証人が単に得られ、`γ'`{.Agda} での `pairsIn-in`{.Agda} が節を作り直す。
<!--/-->

```agda
      , pairsIn-in e' d' B' γ'
        (λ s s∈ → map♯
```

<!--en-->
The two memberships of the witnesses are carried to the sets at `d'`{.Agda} and `B'`{.Agda} by `qd`{.Agda} and `qb`{.Agda}. The pair equation needs no transport at all: it concerns underlying sets, and the hypotheses say that these agree.
<!--zh-->
两个见证的成员关系分别由 `qd`{.Agda} 与 `qb`{.Agda} 搬到 `d'`{.Agda} 与 `B'`{.Agda} 处的集合。对的等式完全不需要传输：它谈的是[底层]{.gloss}集合，而假设说的正是这些集合一致。
<!--ja-->
二つの証人の帰属関係は、`qd`{.Agda} と `qb`{.Agda} によって `d'`{.Agda} と `B'`{.Agda} の集合へ運ばれる。対の等式には輸送がまったく要らない。それは基礎となる集合についてのもので、仮定はまさにそれらが一致することを述べているからである。
<!--/-->

```agda
          (λ t → t .fst , (t .snd .fst ,
                   (subst (t .fst .fst ∈ᵗ_) qd (t .snd .snd .fst)
                   , (subst ((t .snd .fst) .fst ∈ᵗ_) qb (t .snd .snd .snd .fst)
                   , t .snd .snd .snd .snd))))
```

<!--en-->
The membership of `s`{.Agda} in the graph at `e'`{.Agda} is first moved back to the graph at `e`{.Agda} along the symmetry of `qe`{.Agda}.
<!--zh-->
`s`{.Agda} 属于 `e'`{.Agda} 处的图的成员关系，先沿 `qe`{.Agda} 的对称搬回 `e`{.Agda} 处的图。
<!--ja-->
`s`{.Agda} の `e'`{.Agda} のグラフへの帰属は、まず `qe`{.Agda} の対称に沿って `e`{.Agda} のグラフへ戻される。
<!--/-->

```agda
          (pairsIn-out e d B γ (envOver-pairs e d B γ h) s
            (subst (s .fst ∈ᵗ_) (sym qe) s∈))) ) )
```

<!--en-->
The path `at`{.Agda} identifies, for each `x`{.Agda} and `y`{.Agda}, the membership of their pair in the graph at `e`{.Agda} with the membership in the graph at `e'`{.Agda}. It is congruence applied to `qe`{.Agda}. Every transport concerning the graph goes through it, so the argument rests on the three given paths alone.
<!--zh-->
路径 `at`{.Agda} 对每个 `x`{.Agda} 与 `y`{.Agda}，把它们的对属于 `e`{.Agda} 处图的成员关系，等同于属于 `e'`{.Agda} 处图的成员关系。它是对 `qe`{.Agda} 施行同余。凡涉及图的传输都经过它，所以整个论证只依赖那三条给定的路径。
<!--ja-->
パス `at`{.Agda} は、各 `x`{.Agda} と `y`{.Agda} について、その対の `e`{.Agda} のグラフへの帰属を `e'`{.Agda} のグラフへの帰属と同一視する。これは `qe`{.Agda} に合同を施したものである。グラフに関するすべての輸送はこれを通るので、議論は与えられた三つのパスだけに基づく。
<!--/-->

```agda
  where
  at : (x y : S) → (pr (x .fst) (y .fst) ∈ (lookup e γ) .fst)
                 ≡ (pr (x .fst) (y .fst) ∈ (lookup e' γ') .fst)
  at x y = cong (λ w → pr (x .fst) (y .fst) ∈ w) qe
```

<!--en-->
## A container for pair components

Reading a pair-shaped code exposes its two components, and it is convenient to have both available as members of one constructible set. The candidate is forced by the mathematics. If the underlying set of `x`{.Agda} is the pair of the underlying sets of `u`{.Agda} and `v`{.Agda}, then the unordered pair of `u .fst`{.Agda} and `v .fst`{.Agda} is a member of it, hence constructible by transitivity, and both components are members of that pair.

**Definition** (`Container`{.Agda}) The type `Container x u v`{.Agda} packages an element `s`{.Agda} of `S`{.Agda} with three memberships stated after projection: the underlying set of `s`{.Agda} belongs to that of `x`{.Agda}, and those of `u`{.Agda} and `v`{.Agda} belong to that of `s`{.Agda}.
<!--zh-->
## 容纳对分量的容器

读取形如对的码会暴露它的两个分量，而把两者都作为同一个可构造集合的成员取用是很方便的。这个候选是由数学内容决定的。若 `x`{.Agda} 的[底层]{.gloss}集合是 `u`{.Agda} 与 `v`{.Agda} 的[底层]{.gloss}集合所成的对，那么 `u .fst`{.Agda} 与 `v .fst`{.Agda} 的无序对是它的一个成员，因而由传递性是可构造的，而两个分量都是这个无序对的成员。

**定义** (`Container`{.Agda}) 类型 `Container x u v`{.Agda} 把 `S`{.Agda} 的一个元素 `s`{.Agda} 与三个投影后陈述的成员关系打包在一起：`s`{.Agda} 的[底层]{.gloss}集合属于 `x`{.Agda} 的[底层]{.gloss}集合，`u`{.Agda} 与 `v`{.Agda} 的[底层]{.gloss}集合属于 `s`{.Agda} 的[底层]{.gloss}集合。
<!--ja-->
## 対の成分のための容器

対の形をした符号を読むと二つの成分が現れるが、両方を一つの構成可能集合の成員として扱えると便利である。その候補は数学により定まる。`x`{.Agda} の基礎となる集合が `u`{.Agda} と `v`{.Agda} の基礎となる集合の対であるなら、`u .fst`{.Agda} と `v .fst`{.Agda} の非順序対はその成員であり、したがって推移性により構成可能で、二つの成分はその非順序対の成員である。

**定義** (`Container`{.Agda}) 型 `Container x u v`{.Agda} は、`S`{.Agda} の要素 `s`{.Agda} と、射影の後で述べられる三つの帰属関係をまとめる。`s`{.Agda} の基礎となる集合が `x`{.Agda} の基礎となる集合に属し、`u`{.Agda} と `v`{.Agda} の基礎となる集合が `s`{.Agda} の基礎となる集合に属する。
<!--/-->

```agda
Container : (x u v : S) → Type (ℓ-suc ℓ)
Container x u v =
  Σ[ s ∶ S ] ((s .fst ∈ᵗ x .fst) × ((u .fst ∈ᵗ s .fst) × (v .fst ∈ᵗ s .fst)))
```

<!--en-->
**Construction** (`container`{.Agda}) Given the equation that the underlying set of `x`{.Agda} is the pair of those of `u`{.Agda} and `v`{.Agda}, the witness is the unordered pair of the two underlying sets. The definition is opaque, so later arguments use only its type.
<!--zh-->
**构造** (`container`{.Agda}) 给定「`x`{.Agda} 的[底层]{.gloss}集合是 `u`{.Agda} 与 `v`{.Agda} 的[底层]{.gloss}集合所成的对」这一等式，见证就是这两个[底层]{.gloss}集合的无序对。这个定义是不透明的，所以后面的论证只使用它的类型。
<!--ja-->
**構成** (`container`{.Agda}) `x`{.Agda} の基礎となる集合が `u`{.Agda} と `v`{.Agda} の基礎となる集合の対であるという等式が与えられたとき、証人はその二つの基礎となる集合の非順序対である。この定義は opaque なので、後の議論は型だけを使う。
<!--/-->

```agda
opaque
  container : (x u v : S) → x .fst ≡ pr (u .fst) (v .fst) → Container x u v
  container x u v e = s , (s∈ , (∈pair-introL refl , ∈pair-introR refl))
    where
```

<!--en-->
The unordered pair is a member of the outer pair of the Kuratowski scheme by `∈pair-introR`{.Agda}, and transporting along the hypothesis `e`{.Agda} moves that membership into `x .fst`{.Agda}.
<!--zh-->
这个无序对是 Kuratowski 方案中外层对的成员，由 `∈pair-introR`{.Agda} 得出，沿假设 `e`{.Agda} 传输就把这一成员关系移到 `x .fst`{.Agda}。
<!--ja-->
この非順序対は、Kuratowski の方式の外側の対の成員であり、これは `∈pair-introR`{.Agda} による。仮定 `e`{.Agda} に沿って輸送すると、この帰属関係が `x .fst`{.Agda} に移る。
<!--/-->

```agda
    s∈ : ⁅ u .fst , v .fst ⁆ ∈ᵗ x .fst
    s∈ = subst (⁅ u .fst , v .fst ⁆ ∈ᵗ_) (sym e) (∈pair-introR refl)
```

<!--en-->
Since this pair is a member of the constructible set `x`{.Agda}, `isL-trans`{.Agda} gives it a certificate, so it is an element `s`{.Agda} of `S`{.Agda}. The memberships of `u .fst`{.Agda} and `v .fst`{.Agda} in it are the introduction rules `∈pair-introL`{.Agda} and `∈pair-introR`{.Agda} at `refl`{.Agda}.
<!--zh-->
这个对是可构造集合 `x`{.Agda} 的成员，`isL-trans`{.Agda} 给了它证书，所以它是 `S`{.Agda} 的元素 `s`{.Agda}。`u .fst`{.Agda} 与 `v .fst`{.Agda} 属于它，是引入规则 `∈pair-introL`{.Agda} 与 `∈pair-introR`{.Agda} 在 `refl`{.Agda} 处的实例。
<!--ja-->
この対は構成可能集合 `x`{.Agda} の成員なので、`isL-trans`{.Agda} が証明書を与え、`S`{.Agda} の要素 `s`{.Agda} になる。`u .fst`{.Agda} と `v .fst`{.Agda} がそれに属することは、導入規則 `∈pair-introL`{.Agda} と `∈pair-introR`{.Agda} を `refl`{.Agda} で使うことで得られる。
<!--/-->

```agda
    s : S
    s = ⁅ u .fst , v .fst ⁆ , isL-trans s∈ (x .snd)
```

<!--en-->
## Recap

The chapter closes the gap between the two sides of the semantics. Formulas are satisfied in the constructible universe at environments of constructible elements, while the facts they express are about underlying sets, and the adequacy theorems connect the two by paths of truth values. Pair recognition `prAtL-adequate`{.Agda} is absolute, application `appAt-adequate`{.Agda} acquires its witness in the model from the transitivity of `isL`{.Agda}, and single-valuedness `svAt`{.Agda} and the domain `domAt`{.Agda} each have their two directions. Together with the value and pairs conditions they make up `envOverAt`{.Agda}, which depends on the environment only through three projected sets, as `envOverAt-transport`{.Agda} shows. Inside the model, `prʟ`{.Agda} and `numeralL`{.Agda} instantiate the coding `LCode`{.Agda}, and `codeBridge`{.Agda} shows that an internal code projects to the ambient code of the projected formula. Finally `container`{.Agda} gives, for a pair-shaped set, one constructible set that holds both components. Thus the facts that the readers of the hierarchy express can be applied to the sets and codes that the model builds.
<!--zh-->
## 小结

本章弥合了语义两侧之间的缝隙。公式在可构造宇宙中于可构造元素所成的环境处被满足，而它们表达的事实却是关于[底层]{.gloss}集合的，充分性定理用真值之间的路径把二者联系起来。对的识别 `prAtL-adequate`{.Agda} 是绝对的，作用 `appAt-adequate`{.Agda} 在模型中的见证来自 `isL`{.Agda} 的传递性，单值性 `svAt`{.Agda} 与定义域 `domAt`{.Agda} 各有两个方向。它们连同取值条件与成员皆为对的条件，构成 `envOverAt`{.Agda}，而如 `envOverAt-transport`{.Agda} 所示，它只通过三个投影后的集合依赖于环境。在模型内部，`prʟ`{.Agda} 与 `numeralL`{.Agda} 实例化出编码 `LCode`{.Agda}，`codeBridge`{.Agda} 说明内部的码投影为投影后公式的外围码。最后，对形如对的集合，`container`{.Agda} 给出一个容纳两个分量的可构造集合。于是，[层级]{.term-ref #hierarchy}一侧的读式所表达的事实，可以应用到模型所构造的集合和码上。
<!--ja-->
## まとめ

本章は意味論の二つの側の隙間を埋める。論理式は構成可能宇宙で構成可能な要素の環境において充足されるのに対し、それが表す事実は基礎となる集合についてのものであり、妥当性定理が両者を真理値のパスで結ぶ。対の認識 `prAtL-adequate`{.Agda} は絶対的であり、適用 `appAt-adequate`{.Agda} のモデルでの証人は `isL`{.Agda} の推移性から得られ、一価性 `svAt`{.Agda} と定義域 `domAt`{.Agda} はそれぞれ二つの向きをもつ。これらは値の条件と対の条件とともに `envOverAt`{.Agda} をなし、`envOverAt-transport`{.Agda} が示すとおり、これは環境に三つの射影された集合を通してだけ依存する。モデルの内部では、`prʟ`{.Agda} と `numeralL`{.Agda} が符号化 `LCode`{.Agda} を具体化し、`codeBridge`{.Agda} は内部の符号が射影された論理式の外側の符号に射影されることを示す。最後に `container`{.Agda} は、対の形をした集合に対して、二つの成分を収める一つの構成可能集合を与える。こうして、階層側の読解式が表す事実を、モデルが作る集合と符号に適用できる。
<!--/-->
