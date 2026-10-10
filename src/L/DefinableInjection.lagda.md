```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Turning a definable injection into an internal code
<!--zh-->
# 把可定义单射化为内部编码
<!--ja-->
# 定義可能な単射を内部コードにする
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter turns an injection that is definable in the metatheory into an injection coded inside the constructible universe. For a `DefinableMap`{.Agda}, replacement collects the graph as a constructible set and yields the coded injection `injL`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章把元理论中可定义的单射转化为在可构造宇宙内部编码的单射。对 `DefinableMap`{.Agda}，由替换把图收集为可构造集合，得到编码单射 `injL`{.Agda}。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章はメタ理論で定義可能な単射を、構成可能宇宙の内部で符号化された単射に変える。`DefinableMap`{.Agda} に対して、置換によってグラフを構成可能集合として集め、符号化された単射 `injL`{.Agda} を得る。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.DefinableInjection {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans )
open import L.Recursion {ℓ} nr Ω♯r using ( Recursion )
open import L.Recursion.Graph {ℓ} nr Ω♯r using () renaming ( module Graph to RecursionGraph )
open import L.Coding.Injection {ℓ} Ω♯r using ( injAt; injAt-in )
open import L.Cardinal {ℓ} Ω♯r using ( InjCode; InjL )
```

<!--en-->
## From a rule to a set of pairs

A rule described in the metatheory is not yet an object over which `L` can quantify. To compare cardinalities inside `L` we need a constructible set of ordered pairs that records the values of the rule, together with the four clauses of `InjCode`{.Agda} for it. This chapter shows how definability and pointwise uniqueness let Replacement collect such a set, and how an injectivity hypothesis then makes the set a coded injection.

As before, `S`{.Agda} is the carrier of the constructible structure, `x ∈ᵗ y`{.Agda} is the underlying type of membership in the hierarchy, and `γ ⊨ φ`{.Agda} is satisfaction in the structure `𝒮ʟ`{.Agda}. The environment `γ`{.Agda} lists elements of `S`{.Agda}, so the unbounded quantifiers of `φ`{.Agda} range over constructible sets. A formula, its satisfaction and the ambient code `pr`{.Agda} of an ordered pair of underlying sets are three different things, and the proofs below keep them apart.
<!--zh-->
## 从规则到有序对的集合

在元理论中描述的规则，还不是 `L` 可以对之量化的对象。要在 `L` 内部比较基数，需要一个由有序对组成的可构造集合来记录规则的取值，并为它给出 `InjCode`{.Agda} 的四个条款。本章说明，可定义性与逐点唯一性如何使替换把这样的集合收集起来，以及单射性的假设如何使该集合成为编码单射。

如前，`S`{.Agda} 是可构造结构的载体，`x ∈ᵗ y`{.Agda} 是[层级]{.term-ref #hierarchy}成员关系的底层类型，`γ ⊨ φ`{.Agda} 是结构 `𝒮ʟ`{.Agda} 中的满足关系。环境 `γ`{.Agda} 列出 `S`{.Agda} 的元素，所以 `φ`{.Agda} 的无界量词取遍可构造集合。公式、它的满足关系，以及[底层]{.gloss}集合之有序对的外围编码 `pr`{.Agda}，是三种不同的东西，下面的证明始终把它们区分开。
<!--ja-->
## 規則から順序対の集合へ

メタ理論で記述された規則は、まだ `L` が量化できる対象ではない。`L` の内部で基数を比べるには、規則の値を記録する順序対からなる構成可能集合と、それに対する `InjCode`{.Agda} の四つの条項が要る。本章は、定義可能性と各点での一意性によって、置換がそのような集合をどう集めるか、そして単射性の仮定がその集合をどう符号化された単射にするかを示す。

これまでどおり、`S`{.Agda} は構成可能構造の台であり、`x ∈ᵗ y`{.Agda} は階層の帰属関係の基礎型、`γ ⊨ φ`{.Agda} は構造 `𝒮ʟ`{.Agda} での充足である。環境 `γ`{.Agda} は `S`{.Agda} の要素を並べるので、`φ`{.Agda} の非有界の量化子は構成可能集合を走る。論理式、その充足、基礎となる集合の順序対の外側の符号 `pr`{.Agda} は互いに異なるものであり、以下の証明はこれらを区別し続ける。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

<!--en-->
## What it means for a map to be definable

A map is definable here when a rule in the metatheory, which assigns a constructible value to each element of a constructible domain, comes with a formula of the object language that describes the same values. The rule `fn`{.Agda} is defined only for a pair of an element `x : S`{.Agda} and a proof `m`{.Agda} that `x`{.Agda} belongs to the domain, and no value outside the domain is required. The type allows `fn x m`{.Agda} to depend on `m`{.Agda}. Since membership is a proposition, any two such proofs are equal, so the value does not depend on which proof was used.

The domain `dom`{.Agda} and the codomain `cod`{.Agda} are arbitrary constructible sets. They need not be ordinals or cardinals. The field `into`{.Agda} proves that every selected value belongs to `cod`{.Agda}.
<!--zh-->
## 映射可定义意味着什么

这里，一个映射是可定义的，是指：元理论中的一条规则给可构造定义域的每个元素指派一个可构造的取值，并且附有一条对象语言的公式，描述同样的取值。规则 `fn`{.Agda} 只对 `x : S`{.Agda} 和「`x`{.Agda} 属于定义域」的证明 `m`{.Agda} 构成的序对有定义，不要求在定义域之外有取值。该类型允许 `fn x m`{.Agda} 依赖于 `m`{.Agda}。由于成员关系是命题，任意两个这样的证明相等，所以取值并不依赖于所用的证明。

定义域 `dom`{.Agda} 与余域 `cod`{.Agda} 是任意的可构造集合，不必是序数或基数。字段 `into`{.Agda} 证明每个被选出的取值都属于 `cod`{.Agda}。
<!--ja-->
## 写像が定義可能であるということ

ここで写像が定義可能であるとは、メタ理論の規則が構成可能な定義域の各要素に構成可能な値を割り当て、同じ値を記述する対象言語の論理式がそれに付随していることをいう。規則 `fn`{.Agda} は、要素 `x : S`{.Agda} と、`x`{.Agda} が定義域に属することの証明 `m`{.Agda} の対に対してだけ定義され、定義域の外での値は要求されない。この型は `fn x m`{.Agda} が `m`{.Agda} に依存することを許す。帰属は命題なので、そのような二つの証明は等しく、値はどの証明を使ったかに依存しない。

定義域 `dom`{.Agda} と余域 `cod`{.Agda} は任意の構成可能集合であり、順序数や基数である必要はない。フィールド `into`{.Agda} は、選ばれたすべての値が `cod`{.Agda} に属することを証明する。
<!--/-->

```agda
record DefinableMap : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    dom cod : S
    fn      : (x : S) → x .fst ∈ᵗ dom .fst → S
    into    : (x : S) (m : x .fst ∈ᵗ dom .fst) → (fn x m) .fst ∈ᵗ cod .fst
```

<!--en-->
The remaining fields connect the values of the rule to the formula. The formula `graph`{.Agda} has two free variables, the value in the first and the input in the second, and it may contain constants from `S`{.Agda}. It need not be bounded. At every input `x`{.Agda} in the domain, the field `defines`{.Agda} proves that the chosen value, placed first in the environment, satisfies `graph`{.Agda}.
<!--zh-->
其余字段把规则的取值与公式联系起来。公式 `graph`{.Agda} 有两个自由变元，值在第一个，输入在第二个，它可以含有取自 `S`{.Agda} 的常元，也不必是有界的。在定义域的每个输入 `x`{.Agda} 处，字段 `defines`{.Agda} 证明被选出的取值放在环境最前面时满足 `graph`{.Agda}。
<!--ja-->
残りのフィールドは、規則の値を論理式に結びつける。論理式 `graph`{.Agda} は二つの自由変数をもち、値が第一、入力が第二であり、`S`{.Agda} から取った定数を含んでよい。有界である必要はない。定義域の各入力 `x`{.Agda} で、フィールド `defines`{.Agda} は、選ばれた値を環境の先頭に置いたとき `graph`{.Agda} を満たすことを証明する。
<!--/-->

```agda
    graph   : Formula S 2
    defines : (x : S) (m : x .fst ∈ᵗ dom .fst) → ⟨ (fn x m ∷ x ∷ []) ⊨ graph ⟩♯
```

<!--en-->
The field `only`{.Agda} proves the converse: every `y`{.Agda} satisfying `graph`{.Agda} at `x`{.Agda} equals the chosen value `fn x m`{.Agda} in `S`{.Agda}. These conditions say nothing about inputs outside the domain, and `only`{.Agda} does not assume that its candidate `y`{.Agda} belongs to `cod`{.Agda}. Containment in the codomain is supplied separately by `into`{.Agda} and concerns only the selected values.
<!--zh-->
字段 `only`{.Agda} 证明其逆：在 `x`{.Agda} 处满足 `graph`{.Agda} 的每个 `y`{.Agda}，在 `S`{.Agda} 中等于被选出的取值 `fn x m`{.Agda}。这些条件对定义域之外的输入什么也没说，而且 `only`{.Agda} 并不假设它的候选者 `y`{.Agda} 属于 `cod`{.Agda}。余域的包含由 `into`{.Agda} 单独提供，只涉及被选出的取值。
<!--ja-->
フィールド `only`{.Agda} はその逆を証明する。`x`{.Agda} で `graph`{.Agda} を満たす各 `y`{.Agda} は、選ばれた値 `fn x m`{.Agda} に `S`{.Agda} の中で等しい。これらの条件は定義域の外の入力について何も述べず、`only`{.Agda} は候補 `y`{.Agda} が `cod`{.Agda} に属するとも仮定しない。余域への包含は `into`{.Agda} が別に供給し、選ばれた値だけに関わる。
<!--/-->

```agda
    only    : (x : S) (m : x .fst ∈ᵗ dom .fst) (y : S)
            → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → y ≡ fn x m
```

<!--en-->
## Constructing the graph in the constructible universe

The first construction assumes only definability. From a definable map `M`{.Agda} it forms the complete graph as a constructible set, and it gives ways to insert and read its ordered-pair entries. Injectivity is postponed on purpose: the same construction applies to definable maps whose purpose does not require them to be injective.

The defining formula reads the value in its first position and the input in its second, whereas the set stores the entry as the ordered pair `pr (x .fst) (y .fst)`{.Agda}, with the input first. Keeping these two orders apart is essential when the graph is built and read back. The module `Graph`{.Agda} below opens the fields of `M`{.Agda} and constructs the graph.
<!--zh-->
## 在可构造宇宙内部构造图

第一个构造只假设可定义性。从可定义映射 `M`{.Agda} 出发，它把完整的图构造成可构造集合，并给出插入和读出其有序对条目的方法。单射性被有意推迟：同一个构造也适用于那些并不要求单射的可定义映射。

定义公式把值读在第一个位置、输入读在第二个位置，而集合把条目存为有序对 `pr (x .fst) (y .fst)`{.Agda}，输入在前。构造图和读回图时，必须把这两种次序分清。下面的模块 `Graph`{.Agda} 展开 `M`{.Agda} 的字段并构造这张图。
<!--ja-->
## 構成可能宇宙の内部でのグラフの構成

最初の構成は定義可能性だけを仮定する。定義可能な写像 `M`{.Agda} から、完全なグラフを構成可能集合として作り、その順序対の項目を挿入し読み出す方法を与える。単射性は意図的に後回しにする。同じ構成は、単射である必要のない定義可能な写像にも適用できる。

定義の論理式は値を第一の位置、入力を第二の位置に読むが、集合は項目を入力を先にした順序対 `pr (x .fst) (y .fst)`{.Agda} として保つ。グラフを作るときも読み戻すときも、この二つの順序を区別し続けることが本質的である。以下のモジュール `Graph`{.Agda} は `M`{.Agda} のフィールドを開き、グラフを構成する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Graph (M : DefinableMap) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The construction rests on a recursion in the sense of `Recursion`{.Agda}: a domain, a value formula, and a proof that at each point of the domain the type of satisfying values is contractible. Opening `DefinableMap M`{.Agda} publicly makes its fields available to every user of `Graph`{.Agda}.
<!--zh-->
这个构造依赖于 `Recursion`{.Agda} 意义下的一个递归：一个定义域、一条取值公式，以及在定义域每一点上满足该公式的取值构成的类型是可缩的证明。公开地展开 `DefinableMap M`{.Agda}，使 `Graph`{.Agda} 的每个使用者都能用到它的字段。
<!--ja-->
この構成は `Recursion`{.Agda} の意味での再帰、すなわち定義域、値の論理式、定義域の各点で論理式を満たす値の型が可縮であることの証明に基づく。`DefinableMap M`{.Agda} を公開で開くことで、`Graph`{.Agda} のすべての使用者がそのフィールドを使える。
<!--/-->

```agda
  open DefinableMap M public
```

<!--en-->
**Construction** (`R`{.Agda}) To meet the hypothesis of a recursion, retain `dom`{.Agda} and `graph`{.Agda}, and prove that the type of satisfying values at each point of the domain has a centre. The centre is the pair `(fn x m , defines x m)`{.Agda}: the given value together with its proof of satisfaction. The membership proof `m`{.Agda} goes directly to `fn`{.Agda}, so the construction does not extend the rule beyond `dom`{.Agda}. Neither `into`{.Agda} nor injectivity is needed.
<!--zh-->
**构造** (`R`{.Agda}) 为满足递归的假设，保留 `dom`{.Agda} 与 `graph`{.Agda}，并证明定义域每一点上满足公式的取值所成类型有一个中心。中心是序对 `(fn x m , defines x m)`{.Agda}：给定的取值连同它满足公式的证明。成员关系证明 `m`{.Agda} 直接交给 `fn`{.Agda}，所以这个构造并不把规则延伸到 `dom`{.Agda} 之外。这里既不需要 `into`{.Agda}，也不需要单射性。
<!--ja-->
**構成** (`R`{.Agda}) 再帰の仮定を満たすために、`dom`{.Agda} と `graph`{.Agda} を保ち、定義域の各点で論理式を満たす値の型が中心をもつことを証明する。中心は対 `(fn x m , defines x m)`{.Agda}、すなわち与えられた値とその充足の証明である。帰属の証明 `m`{.Agda} は直接 `fn`{.Agda} に渡されるので、この構成は規則を `dom`{.Agda} の外へ延ばさない。`into`{.Agda} も単射性も必要ない。
<!--/-->

```agda
  private
    R : Recursion
    R = record
      { dom = dom ; graph = graph
      ; funct = λ x m → (fn x m , defines x m)
```

<!--en-->
It remains to contract every candidate `(y , h)`{.Agda} to that centre. The field `only`{.Agda} gives `y ≡ fn x m`{.Agda}, but contractibility asks for a path from the centre to the candidate, so we reverse it with `sym`{.Agda}. The second component is a satisfaction proof, which is a proposition, and `Σ≡Prop`{.Agda} lifts the reversed equation of values to an equation of the whole pairs. This establishes the unique existence that a recursion requires, with no choice.
<!--zh-->
还需要把每个候选者 `(y , h)`{.Agda} 收缩到这个中心。字段 `only`{.Agda} 给出 `y ≡ fn x m`{.Agda}，但可缩性要求的是从中心到候选者的路径，所以用 `sym`{.Agda} 把它反转。第二分量是满足关系的证明，它是命题，于是 `Σ≡Prop`{.Agda} 把反转后的取值等式提升为整个序对的等式。这就无需任何选择地建立了递归所要求的唯一存在。
<!--ja-->
残るのは、各候補 `(y , h)`{.Agda} をこの中心へ収縮させることである。フィールド `only`{.Agda} は `y ≡ fn x m`{.Agda} を与えるが、可縮性が求めるのは中心から候補へのパスなので、`sym`{.Agda} で逆にする。第二成分は充足の証明であり命題なので、`Σ≡Prop`{.Agda} が逆にした値の等式を対全体の等式へ持ち上げる。これにより、再帰が要求する一意存在が、選択なしに確立される。
<!--/-->

```agda
          , λ v → Σ≡Prop (λ w → ((w ∷ x ∷ []) ⊨ graph) .fst .snd) (sym (only x m (v .fst) (v .snd))) }
```

<!--en-->
Replacement applied to the recursion `R`{.Agda} collects the ordered pairs of an input and its value into a constructible set `F`{.Agda}. The imported module `RecursionGraph`{.Agda} does this, and it is instantiated at both `nr`{.Agda} and `Ω♯r`{.Agda}. This is the step that consumes null resizing, because replacement for an arbitrary formula quantifies over the whole constructible universe. The module provides the following.

- `F-in`{.Agda} inserts every prescribed entry, and `F-out`{.Agda} says, in a sheaf existential, that every member has such an origin.
- `pair-out`{.Agda} strengthens the membership of `pr (x .fst) (y .fst)`{.Agda} in `F`{.Agda} to a proof `m`{.Agda} that `x`{.Agda} is in the domain and an equation of `y`{.Agda} with `fn x m`{.Agda}. It can do so because the type `Fib`{.Agda} of such data is a proposition.
- `sv`{.Agda} shows that `F`{.Agda} is single-valued, and `dm`{.Agda} shows that its domain is exactly `dom`{.Agda}, both in the environment `γ`{.Agda} that lists `F`{.Agda} and the domain.
<!--zh-->
替换作用于递归 `R`{.Agda}，把输入与其取值构成的有序对收集为可构造集合 `F`{.Agda}。这由被导入的模块 `RecursionGraph`{.Agda} 完成，它在 `nr`{.Agda} 和 `Ω♯r`{.Agda} 两处被实例化。零化命题降级正是在这一步被用到，因为对任意公式的替换要对整个可构造宇宙量化。该模块提供以下内容。

- `F-in`{.Agda} 插入每个被规定的条目，`F-out`{.Agda} 以层化存在量化说明每个成员都有这样的来源。
- `pair-out`{.Agda} 把 `pr (x .fst) (y .fst)`{.Agda} 属于 `F`{.Agda} 加强为：`x`{.Agda} 在定义域中的证明 `m`{.Agda}，以及 `y`{.Agda} 与 `fn x m`{.Agda} 的等式。它能这样做，是因为这类数据的类型 `Fib`{.Agda} 是命题。
- `sv`{.Agda} 说明 `F`{.Agda} 是单值的，`dm`{.Agda} 说明它的定义域恰为 `dom`{.Agda}，二者都在列出 `F`{.Agda} 与定义域的环境 `γ`{.Agda} 中。
<!--ja-->
置換を再帰 `R`{.Agda} に適用すると、入力とその値の順序対が構成可能集合 `F`{.Agda} に集められる。これはインポートされるモジュール `RecursionGraph`{.Agda} が行い、`nr`{.Agda} と `Ω♯r`{.Agda} の両方で具体化される。零化命題リサイズが使われるのはこの段階である。任意の論理式に対する置換は、構成可能宇宙全体にわたって量化するからである。このモジュールは次のものを与える。

- `F-in`{.Agda} は規定された各項目を挿入し、`F-out`{.Agda} は、各要素がそのような由来をもつことを層化存在量化で述べる。
- `pair-out`{.Agda} は、`pr (x .fst) (y .fst)`{.Agda} が `F`{.Agda} に属することを、`x`{.Agda} が定義域にあることの証明 `m`{.Agda} と `y`{.Agda} が `fn x m`{.Agda} に等しいことの等式へ強める。そうできるのは、そのようなデータの型 `Fib`{.Agda} が命題だからである。
- `sv`{.Agda} は `F`{.Agda} が一価であることを、`dm`{.Agda} はその定義域がちょうど `dom`{.Agda} であることを示す。どちらも `F`{.Agda} と定義域を並べた環境 `γ`{.Agda} での主張である。
<!--/-->

```agda
  open RecursionGraph R public
    using ( Mem; isPropMem; F; F-in; F-out; Fib; isPropFib; pair-out; γ; sv; dm )
```

<!--en-->
**Lemma** (`ran`{.Agda}) The fourth clause of the eventual code is containment in the codomain: every value that occurs in the graph belongs to `cod`{.Agda}. Given a graph entry `pr (x .fst) (y .fst)`{.Agda} in `F`{.Agda}, the lemma `pair-out`{.Agda} yields `m : x ∈ dom`{.Agda} and an equation of `y`{.Agda} with `fn x m`{.Agda}. The field `into x m`{.Agda} puts `fn x m`{.Agda} in `cod`{.Agda}, and the transport must follow the reversed equation, from the chosen value back to `y`{.Agda}. This proves only that the image lies in the codomain, not that every element of the codomain occurs.
<!--zh-->
**引理** (`ran`{.Agda}) 最终编码的第四个条款是余域包含：图中出现的每个取值都属于 `cod`{.Agda}。给定 `F`{.Agda} 中的图条目 `pr (x .fst) (y .fst)`{.Agda}，引理 `pair-out`{.Agda} 给出 `m : x ∈ dom`{.Agda} 以及 `y`{.Agda} 与 `fn x m`{.Agda} 的等式。字段 `into x m`{.Agda} 把 `fn x m`{.Agda} 放入 `cod`{.Agda}，而传输必须沿反转后的等式，从被选出的取值回到 `y`{.Agda}。这只证明像落在余域之内，并不说余域的每个元素都出现。
<!--ja-->
**補題** (`ran`{.Agda}) 最終的な符号の第四の条項は余域への包含、すなわちグラフに現れるすべての値が `cod`{.Agda} に属することである。`F`{.Agda} のグラフの項目 `pr (x .fst) (y .fst)`{.Agda} が与えられたとき、補題 `pair-out`{.Agda} は `m : x ∈ dom`{.Agda} と、`y`{.Agda} が `fn x m`{.Agda} に等しいという等式を与える。フィールド `into x m`{.Agda} が `fn x m`{.Agda} を `cod`{.Agda} に入れ、輸送は逆にした等式に沿って、選ばれた値から `y`{.Agda} へ戻らなければならない。これが示すのは像が余域に含まれることだけであり、余域のすべての要素が現れるとは述べない。
<!--/-->

```agda
  ran : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst → y .fst ∈ᵗ cod .fst
  ran x y h = subst (_∈ᵗ cod .fst) (sym ((pair-out x y h) .snd)) (into x ((pair-out x y h) .fst))
```

</div>
</details>

<!--en-->
## From injectivity to a coded injection

To turn the graph into an injection code, add the one new hypothesis, injectivity of the rule. For two inputs with proofs of membership in the domain, equality of the underlying sets of their selected values implies equality of the underlying sets of the inputs. The membership arguments stay explicit because `fn`{.Agda} depends on them. Their proof irrelevance guarantees coherence between different proofs, but the hypothesis is stated with the exact evidence supplied at the two inputs. Its conclusion has the strength that the equality clause of `injAt`{.Agda} requires.
<!--zh-->
## 从单射性到编码单射

要把图变成单射编码，只需加上一个新假设，即规则的单射性。对属于定义域的两个输入 (连同各自的成员关系证明)，所选取值的[底层]{.gloss}集合相等，蕴含两个输入的[底层]{.gloss}集合相等。成员关系的参数保持显式，因为 `fn`{.Agda} 依赖于它们。证明无关性保证了不同证明之间的相容，但假设是用两个输入处所提供的确切证据来陈述的。它的结论恰好有 `injAt`{.Agda} 的等式条款所要求的强度。
<!--ja-->
## 単射性から符号化された単射へ

グラフを単射の符号にするには、新しい仮定を一つだけ加える。規則の単射性である。定義域への帰属の証明をもつ二つの入力について、選ばれた値の基礎となる集合が等しければ、入力の基礎となる集合も等しい。帰属の引数が明示的に残るのは、`fn`{.Agda} がそれらに依存するからである。それらの証明の無関係性が異なる証明の間の整合性を保証するが、仮定は二つの入力で与えられた正確な証拠を使って述べられる。その結論は、`injAt`{.Agda} の等式の条項が要求する強さをちょうど備えている。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Inj (M : DefinableMap)
           (inj : (x : S) (m : x .fst ∈ᵗ (DefinableMap.dom M) .fst)
                  (x' : S) (m' : x' .fst ∈ᵗ (DefinableMap.dom M) .fst)
                → (DefinableMap.fn M x m) .fst ≡ (DefinableMap.fn M x' m') .fst
                → x .fst ≡ x' .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Opening `Graph M`{.Agda} makes the graph `F`{.Agda} and its proved properties available in the injective case. Two conclusions are then at hand. One may keep the particular graph `F`{.Agda} together with its code, when a later construction has to name or combine graphs. One may instead use `injL`{.Agda}, which remembers only that some coded injection exists. The difference is between concrete data and its mere existence.
<!--zh-->
展开 `Graph M`{.Agda} 后，图 `F`{.Agda} 及其已证明的性质在单射的情形下都可使用。于是手边有两个结论。当后面的构造需要命名或组合各个图时，可以保留具体的图 `F`{.Agda} 及其编码。也可以改用 `injL`{.Agda}，它只记得存在某个编码单射。区别在于具体数据与它的仅仅存在。
<!--ja-->
`Graph M`{.Agda} を開くと、グラフ `F`{.Agda} とその証明された性質が単射の場合にも使える。すると二つの結論が手元にある。後の構成がグラフを名指したり組み合わせたりする必要があるときは、特定のグラフ `F`{.Agda} をその符号とともに保てる。そうでなければ、何らかの符号化された単射が存在することだけを覚えている `injL`{.Agda} を使える。違いは、具体的なデータとその単なる存在の間にある。
<!--/-->

```agda
  open Graph M public
```

<!--en-->
**Lemma** (`ij`{.Agda}) The graph is injective in the object language: `injAt zero`{.Agda} holds in the environment `γ`{.Agda}. By `injAt-in`{.Agda} it is enough to show that two entries `pr (x .fst) (y .fst)`{.Agda} and `pr (x' .fst) (y .fst)`{.Agda} with the same output have equal inputs.
<!--zh-->
**引理** (`ij`{.Agda}) 图在对象语言中是单射：`injAt zero`{.Agda} 在环境 `γ`{.Agda} 中成立。由 `injAt-in`{.Agda}，只需证明输出相同的两个条目 `pr (x .fst) (y .fst)`{.Agda} 与 `pr (x' .fst) (y .fst)`{.Agda} 的输入相等。
<!--ja-->
**補題** (`ij`{.Agda}) グラフは対象言語で単射である。すなわち `injAt zero`{.Agda} が環境 `γ`{.Agda} で成り立つ。`injAt-in`{.Agda} により、出力が同じ二つの項目 `pr (x .fst) (y .fst)`{.Agda} と `pr (x' .fst) (y .fst)`{.Agda} の入力が等しいことを示せば足りる。
<!--/-->

```agda
  ij : ⟨ γ ⊨ injAt zero ⟩♯
  ij = injAt-in zero γ (λ y x x' p q →
```

<!--en-->
**Proof** Applying `pair-out`{.Agda} to the first entry gives a proof of membership of `x`{.Agda} and an equation of `y`{.Agda} with `fn x`{.Agda}. Applying it to the second entry gives the same for `x'`{.Agda}. Chaining the first equation reversed with the second gives an equation of the values `fn x`{.Agda} and `fn x'`{.Agda}, and the hypothesis `inj`{.Agda} turns it into an equation of the inputs. The argument uses injectivity, not merely `only`{.Agda}, which compares outputs at one fixed input and underlies single-valuedness.
<!--zh-->
**证明** 对第一个条目应用 `pair-out`{.Agda}，得到 `x`{.Agda} 的成员关系证明，以及 `y`{.Agda} 与 `fn x`{.Agda} 的等式。对第二个条目应用它，对 `x'`{.Agda} 得到同样的结果。把第一个等式反转后与第二个等式相接，得到取值 `fn x`{.Agda} 与 `fn x'`{.Agda} 的等式，再由假设 `inj`{.Agda} 化为输入的等式。这个论证用的是单射性，而不只是 `only`{.Agda}；后者在一个固定输入处比较输出，是单值性的基础。
<!--ja-->
**証明** 最初の項目に `pair-out`{.Agda} を適用すると、`x`{.Agda} の帰属の証明と、`y`{.Agda} が `fn x`{.Agda} に等しいという等式が得られる。第二の項目に適用すると、`x'`{.Agda} について同じものが得られる。第一の等式を逆にして第二の等式と連結すると、値 `fn x`{.Agda} と `fn x'`{.Agda} の等式になり、仮定 `inj`{.Agda} がそれを入力の等式に変える。この議論が使うのは単射性であり、`only`{.Agda} だけではない。`only`{.Agda} は一つの固定された入力で出力を比べるもので、一価性の基礎となる。
<!--/-->

```agda
    inj x ((pair-out x y p) .fst) x' ((pair-out x' y q) .fst)
      (sym ((pair-out x y p) .snd) ∙ (pair-out x' y q) .snd))
```

<!--en-->
**Construction** (`code`{.Agda}) The tuple `sv , dm , ij , ran`{.Agda} fills the four fields of `InjCode F dom cod`{.Agda} in order. Single-valuedness, the exact domain and injectivity are judged in the environment `F ∷ dom ∷ []`{.Agda}, and the range clause is the external statement of `ran`{.Agda}. Nothing in this code asserts surjectivity, so it describes an injection into `cod`{.Agda}, not a bijection onto it.
<!--zh-->
**构造** (`code`{.Agda}) 元组 `sv , dm , ij , ran`{.Agda} 依次填满 `InjCode F dom cod`{.Agda} 的四个字段。单值性、定义域恰当和单射性在环境 `F ∷ dom ∷ []`{.Agda} 中判断，值域条款则是 `ran`{.Agda} 的外部陈述。这个编码中没有任何东西断言满射性，所以它描述的是进入 `cod`{.Agda} 的单射，而不是到 `cod`{.Agda} 上的双射。
<!--ja-->
**構成** (`code`{.Agda}) 組 `sv , dm , ij , ran`{.Agda} が `InjCode F dom cod`{.Agda} の四つのフィールドを順に埋める。一価性、定義域が正確であること、単射性は環境 `F ∷ dom ∷ []`{.Agda} で判断され、値域の条項は `ran`{.Agda} の外側の主張である。この符号には全射性を主張するものがないので、これは `cod`{.Agda} への単射を記述するのであって、`cod`{.Agda} の上への全単射ではない。
<!--/-->

```agda
  code : InjCode F dom cod
  code = sv , dm , ij , ran
```

<!--en-->
**Construction** (`injL`{.Agda}) Finally, the pair of `F`{.Agda} and `code`{.Agda} is placed under the sheaf existential. The term `injL : InjL dom cod`{.Agda} states that a constructible graph carrying an injection code exists, and it forgets which graph was constructed. This is the proposition that comparisons of cardinals need, and it can be eliminated when the desired conclusion is a null proposition. The particular `F`{.Agda} and `code`{.Agda} remain available in the instantiated module when a construction needs them. Thus it is the coded graph, not the external rule itself, that has been internalized in `L`.
<!--zh-->
**构造** (`injL`{.Agda}) 最后，`F`{.Agda} 与 `code`{.Agda} 构成的序对被放到层化存在量化之下。项 `injL : InjL dom cod`{.Agda} 陈述存在一个带有单射编码的可构造图，同时忘掉具体构造的是哪个图。这是基数比较所需要的命题；当所需的结论是零化命题时，可以消去它。当某个构造需要时，具体的 `F`{.Agda} 与 `code`{.Agda} 仍可在实例化的模块中取用。因此被内部化到 `L` 中的是带编码的图，而不是外部的规则本身。
<!--ja-->
**構成** (`injL`{.Agda}) 最後に、`F`{.Agda} と `code`{.Agda} の対を層化存在量化の下に入れる。項 `injL : InjL dom cod`{.Agda} は、単射の符号を運ぶ構成可能グラフが存在することを述べ、どのグラフが構成されたかは忘れる。これは基数の比較が必要とする命題であり、望む結論が零化命題のときには除去できる。具体的な `F`{.Agda} と `code`{.Agda} は、構成が必要とするときには、具体化されたモジュールの中で使える。したがって `L` に内部化されたのは、外側の規則そのものではなく、符号化されたグラフである。
<!--/-->

```agda
  injL : InjL dom cod
  injL = ∣ F , code ∣♯
```

</div>
</details>

<!--en-->
## Recap

For a `DefinableMap`{.Agda}, the module `Graph`{.Agda} turns the rule into a recursion and collects its graph `F`{.Agda} by Replacement, which is where null resizing is consumed, and it proves single-valuedness `sv`{.Agda}, the exact domain `dm`{.Agda} and the range clause `ran`{.Agda}. With injectivity of the rule, the module `Inj`{.Agda} adds `ij`{.Agda}, assembles `code`{.Agda}, and forgets the graph in `injL`{.Agda}. Thus a definable injection from `dom`{.Agda} to `cod`{.Agda} yields an internal coded injection inside `L`.
<!--zh-->
## 小结

对 `DefinableMap`{.Agda}，模块 `Graph`{.Agda} 把规则变成递归，并用替换收集出它的图 `F`{.Agda}，零化命题降级正是在这里被用到，同时证明单值性 `sv`{.Agda}、定义域恰当 `dm`{.Agda} 和值域条款 `ran`{.Agda}。有了规则的单射性，模块 `Inj`{.Agda} 添上 `ij`{.Agda}，组装 `code`{.Agda}，并在 `injL`{.Agda} 中忘掉具体的图。因此从 `dom`{.Agda} 到 `cod`{.Agda} 的可定义单射，在 `L` 内部产生一个内部的编码单射。
<!--ja-->
## まとめ

`DefinableMap`{.Agda} について、モジュール `Graph`{.Agda} は規則を再帰に変え、置換によってそのグラフ `F`{.Agda} を集める。零化命題リサイズが使われるのはここである。さらに一価性 `sv`{.Agda}、定義域が正確であること `dm`{.Agda}、値域の条項 `ran`{.Agda} を証明する。規則の単射性があれば、モジュール `Inj`{.Agda} は `ij`{.Agda} を加えて `code`{.Agda} を組み立て、`injL`{.Agda} で具体的なグラフを忘れる。こうして `dom`{.Agda} から `cod`{.Agda} への定義可能な単射は、`L` の内部で内部の符号化された単射を与える。
<!--/-->
