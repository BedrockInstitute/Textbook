```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Recursion along the finite ordinals
<!--zh-->
# 沿有限序数的递归
<!--ja-->
# 有限順序数に沿った再帰
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter represents inside the constructible universe the finite iterates of a definable step from a starting set. Finite correct tables give each iterate and prove it unique, replacement gathers the iterates and their indexed graph (`iter`{.Agda}), and union collects every member reached after finitely many steps (`iterUnion`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章在可构造宇宙内部表示可定义步骤从一个起始集合出发的各次有限迭代。有限的正确表给出每次迭代并证明其唯一，替换收集这些迭代及其带索引的图 (`iter`{.Agda})，并集则收集经有限步到达的全部元素 (`iterUnion`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、定義可能な操作を始集合から有限回反復した結果を、構成可能宇宙の内部で表す。有限な正しい表が各反復を与えてその一意性を示し、置換が反復と添字つきグラフを集め (`iter`{.Agda})、和集合が有限回の後に到達するすべての要素を集める (`iterUnion`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.GCH.OmegaRecursion {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_ )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; recPath )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; #-inj )
open import V.Constructions {ℓ} Ω♯r using ( sucV; #_; self∈sucV; pair←; ⋃←; ⋃→ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono; L≡ )
open import L.Ordinal {ℓ} Ω♯r using ( #∈ω; ∈#-elim; boundingOrd )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ω♯r using ( finSet; finSet-in; finSet-out; module FinOf )
open import L.Axioms.Numerals {ℓ} Ω♯r
  using ( pairʟ; pairʟ-fst; unionʟ; unionʟ-fst )
open import L.Axioms.Infinity {ℓ} Ω♯r using ( ωʟ )
open import L.Recursion {ℓ} nr Ω♯r using ( Recursion; module Of; mereFunct )
open import L.Recursion.Graph {ℓ} nr Ω♯r using () renaming ( module Graph to RecursionGraph )
open import L.Coding.Model {ℓ} Ω♯r using ( appAt; appAt-adequate; prʟ; prʟ-fst )
open import L.Coding.Expressions {ℓ} Ω♯r using ( sucAtL; sucAtL-adequate; numL )
```

<!--en-->
## Graphs and numerals in the constructible universe

Iterating a step is a recursion of the metatheory: from a set `a`{.Agda} and a function `step`{.Agda} it produces the sequence `a`{.Agda}, `step a`{.Agda}, `step (step a)`{.Agda}, and so on. Such a sequence is a function out of the natural numbers of the metatheory, not a set of the constructible universe, so nothing yet says that its terms can be gathered into one set. Replacement gathers the values of a relation that is definable by a formula and has exactly one value at each point of a set. The plan is therefore to describe the relation "`y`{.Agda} is the `n`{.Agda}-th iterate" by a formula, to show that it has exactly one value at each internal numeral, and to apply replacement. This section fixes the vocabulary for that description: how a finite set of ordered pairs records the first values of the sequence, and how numerals, unordered pairs and unions are read in the universe.

Tables of bounded length are indexed by finite types and compared with the order on the natural numbers. The next imports bring the order lemmas and the conversions between a bounded index and a natural number.
<!--zh-->
## 可构造宇宙中的图与数码

迭代一个步骤是元理论中的递归：由集合 `a`{.Agda} 和函数 `step`{.Agda} 得到序列 `a`{.Agda}、`step a`{.Agda}、`step (step a)`{.Agda} 等等。这样的序列是以元理论的自然数为定义域的函数，而不是可构造宇宙中的集合，所以尚无任何结论说明它的各项可以收集成一个集合。替换收集的是这样一个关系的值：该关系可由公式定义，并且在集合的每一点上恰有一个值。因此计划是：用公式描述关系「`y`{.Agda} 是第 `n`{.Agda} 次迭代」，证明它在每个内部数码上恰有一个值，再应用替换。本节固定这一描述所需的词汇：有限的有序对集合如何记录序列的前若干个值，以及数码、无序对与并集在宇宙中如何读取。

有界长度的表由有限类型索引，并按自然数的序比较。下面的导入提供序的引理，以及有界下标与自然数之间的转换。
<!--ja-->
## 構成可能宇宙におけるグラフと数項

操作を反復することはメタ理論の再帰であり、集合 `a`{.Agda} と関数 `step`{.Agda} から列 `a`{.Agda}、`step a`{.Agda}、`step (step a)`{.Agda} などが得られる。このような列は、メタ理論の自然数を定義域とする関数であって、構成可能宇宙の集合ではないので、その項を一つの集合に集められるかどうかは、まだ何も言えていない。置換が集めるのは、論理式で定義可能で、集合の各点でちょうど一つの値をもつ関係の値である。そこで方針は、「`y`{.Agda} は第 `n`{.Agda} 反復である」という関係を論理式で記述し、それが各内部数項でちょうど一つの値をもつことを示し、置換を適用することである。本節は、その記述に必要な語彙を定める。すなわち、順序対の有限集合が列の最初の値をどう記録するか、そして数項、非順序対、和集合が宇宙の中でどう読まれるかである。

長さが有界な表は有限型で添字づけられ、自然数の順序で比べられる。次の import は、順序の補題と、有界な添字と自然数の間の変換を与える。
<!--/-->

```agda
open import Cubical.Data.Nat.Order
  using ( _≤_; ≤-refl; ≤-trans; <-weaken; pred-≤-pred; suc-≤-suc )
open import Cubical.Data.FinData.Properties using ( toℕ<n; fromℕ'; toFromId' )
```

<!--en-->
The elements of the constructible universe are the constructible sets, and `S`{.Agda} is their carrier. Membership in the ambient hierarchy `V♯`{.Agda}, which we use to speak about the entries of a table, is written with the underlying type `x ∈ᵗ y`{.Agda} of a membership truth value.
<!--zh-->
可构造宇宙的元素是可构造集合，`S`{.Agda} 是它们的载体。我们用 `x ∈ᵗ y`{.Agda} 表示外围[层级]{.term-ref #hierarchy} `V♯`{.Agda} 中成员关系真值的底层类型，借以谈论表的各个条目。
<!--ja-->
構成可能宇宙の要素は構成可能集合であり、`S`{.Agda} がその台である。表の項目について述べるために使う周囲の[階層]{.term-ref #hierarchy} `V♯`{.Agda} の帰属は、帰属の真理値の基礎型 `x ∈ᵗ y`{.Agda} で書く。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
A formula is evaluated in the universe by the module `AbsL`{.Agda}, which instantiates the absoluteness machinery at the hierarchy, the constructibility predicate `isL`{.Agda} and its transitivity `isL-trans`{.Agda}. Its satisfaction `γ ⊨ φ`{.Agda} is a null proposition for every [environment]{.term-ref #variable-environment} `γ`{.Agda} of elements of `S`{.Agda}. A formula with two free variables reads its value first and its index second, so it is evaluated at an environment `y ∷ x ∷ []`{.Agda}.
<!--zh-->
公式在宇宙中的求值由模块 `AbsL`{.Agda} 完成，它在[层级]{.term-ref #hierarchy}、可构造性谓词 `isL`{.Agda} 及其传递性 `isL-trans`{.Agda} 处实例化绝对性的机制。对由 `S`{.Agda} 的元素组成的每个[环境]{.term-ref #variable-environment} `γ`{.Agda}，它的满足关系 `γ ⊨ φ`{.Agda} 都是零化命题。带两个自由变元的公式先读取值，再读取索引，所以在环境 `y ∷ x ∷ []`{.Agda} 处求值。
<!--ja-->
論理式は、モジュール `AbsL`{.Agda} によって宇宙の中で評価される。このモジュールは、絶対性の仕組みを階層、構成可能性の述語 `isL`{.Agda}、およびその推移性 `isL-trans`{.Agda} で具体化したものである。その充足関係 `γ ⊨ φ`{.Agda} は、`S`{.Agda} の要素からなる各[環境]{.term-ref #variable-environment} `γ`{.Agda} について零化命題である。自由変数を二つもつ論理式は、値を先に、添字を後に読むので、環境 `y ∷ x ∷ []`{.Agda} で評価される。
<!--/-->

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

<!--en-->
The formulas below place a table in a longer environment than the one a given step formula expects. The renaming theorem `Ren.⊨-rename`{.Agda} bridges the two: if two environments agree along a renaming of positions, as `Ren.Agrees`{.Agda} states, then a renamed formula holds in the longer environment exactly when the original holds in the shorter one.
<!--zh-->
下面的公式把表放进比给定步骤公式所期望的更长的环境。改名定理 `Ren.⊨-rename`{.Agda} 连接了二者：若两个环境沿位置的改名一致，即 `Ren.Agrees`{.Agda} 所陈述的，则改名后的公式在较长环境中成立，当且仅当原公式在较短环境中成立。
<!--ja-->
以下の論理式は、与えられた操作の論理式が想定するよりも長い環境に表を置く。改名定理 `Ren.⊨-rename`{.Agda} が両者をつなぐ。位置の改名に沿って二つの環境が一致する (`Ren.Agrees`{.Agda} が述べる) なら、改名された論理式が長い環境で成り立つことと、もとの論理式が短い環境で成り立つことは同値である。
<!--/-->

```agda
module Ren = Sat 𝒮ʟ id using ( Agrees; ⊨-rename )
```

<!--en-->
**Definition** (`Holds`{.Agda}) A table is a set of ordered pairs. We write `Holds F x y`{.Agda} for the statement that the Kuratowski pair of the underlying sets of `x`{.Agda} and `y`{.Agda} belongs to `F`{.Agda}: the table `F`{.Agda} records the value `y`{.Agda} at the index `x`{.Agda}. The statement lives in `Type (ℓ-suc ℓ)`{.Agda}, as membership in the hierarchy does.
<!--zh-->
**定义** (`Holds`{.Agda}) 表是有序对的集合。我们用 `Holds F x y`{.Agda} 表示 `x`{.Agda} 与 `y`{.Agda} 的底层集合所成的 Kuratowski 有序对属于 `F`{.Agda}：表 `F`{.Agda} 在索引 `x`{.Agda} 处记录了值 `y`{.Agda}。这个陈述位于 `Type (ℓ-suc ℓ)`{.Agda}，正如[层级]{.term-ref #hierarchy}中的成员关系那样。
<!--ja-->
**定義** (`Holds`{.Agda}) 表は順序対の集合である。`x`{.Agda} と `y`{.Agda} の基礎となる集合の Kuratowski 順序対が `F`{.Agda} に属することを `Holds F x y`{.Agda} と書く。表 `F`{.Agda} が添字 `x`{.Agda} に値 `y`{.Agda} を記録している、という意味である。この主張は、[階層]{.term-ref #hierarchy}の帰属と同じく `Type (ℓ-suc ℓ)`{.Agda} にある。
<!--/-->

```agda
Holds : S → S → S → Type (ℓ-suc ℓ)
Holds F x y = pr (x .fst) (y .fst) ∈ᵗ F .fst
```

<!--en-->
**Definition** (`nn`{.Agda}) The indices of a table are numerals. For a natural number `k`{.Agda}, the element `nn k`{.Agda} of `S`{.Agda} is the numeral `# k`{.Agda} of the hierarchy together with its proof `numL k`{.Agda} of constructibility.
<!--zh-->
**定义** (`nn`{.Agda}) 表的索引是数码。对自然数 `k`{.Agda}，`S`{.Agda} 的元素 `nn k`{.Agda} 是[层级]{.term-ref #hierarchy}的数码 `# k`{.Agda} 连同它可构造的证明 `numL k`{.Agda}。
<!--ja-->
**定義** (`nn`{.Agda}) 表の添字は数項である。自然数 `k`{.Agda} に対し、`S`{.Agda} の要素 `nn k`{.Agda} は、[階層]{.term-ref #hierarchy}の数項 `# k`{.Agda} とその構成可能性の証明 `numL k`{.Agda} の組である。
<!--/-->

```agda
nn : ℕ → S
nn k = # k , numL k
```

<!--en-->
**Lemma** (`pairʟ-in`{.Agda}) An element enters the unordered pair `pairʟ a b`{.Agda} of the universe as soon as its underlying set equals the underlying set of `a`{.Agda} or that of `b`{.Agda}. The underlying set of `pairʟ a b`{.Agda} is the pair of the underlying sets (`pairʟ-fst`{.Agda}), so we transport along that equation the membership that `pair←`{.Agda} gives to the alternative, injected by `∣_∣♯`{.Agda}.
<!--zh-->
**引理** (`pairʟ-in`{.Agda}) 只要一个元素的底层集合等于 `a`{.Agda} 的底层集合或 `b`{.Agda} 的底层集合，它就属于宇宙的无序对 `pairʟ a b`{.Agda}。`pairʟ a b`{.Agda} 的底层集合是两个底层集合所成的对 (`pairʟ-fst`{.Agda})，所以我们沿这条等式传输 `pair←`{.Agda} 赋予这个选择支的成员关系，选择支由 `∣_∣♯`{.Agda} 注入。
<!--ja-->
**補題** (`pairʟ-in`{.Agda}) 要素の基礎となる集合が `a`{.Agda} の基礎となる集合または `b`{.Agda} の基礎となる集合に等しければ、その要素は宇宙の非順序対 `pairʟ a b`{.Agda} に属する。`pairʟ a b`{.Agda} の基礎となる集合は、二つの基礎となる集合の対である (`pairʟ-fst`{.Agda})。そこで、`∣_∣♯`{.Agda} で注入した選択肢に `pair←`{.Agda} が与える帰属を、この等式に沿って輸送する。
<!--/-->

```agda
pairʟ-in : (a b y : S) → (y .fst ≡ a .fst) ⊎ (y .fst ≡ b .fst) → y .fst ∈ᵗ (pairʟ a b) .fst
pairʟ-in a b y k = subst (λ w → y .fst ∈ᵗ w) (sym (pairʟ-fst a b)) (pair← ∣ k ∣♯)
```

<!--en-->
**Lemma** (`unionʟ-in`{.Agda}) To place `y`{.Agda} in the union `unionʟ A`{.Agda}, it suffices to exhibit one element `B`{.Agda} of `A`{.Agda} with `y`{.Agda} among its members. The pair of these two memberships is the witness of the membership that `⋃←`{.Agda} defines, and `unionʟ-fst`{.Agda} transports it to the union of the universe.
<!--zh-->
**引理** (`unionʟ-in`{.Agda}) 要把 `y`{.Agda} 放进并集 `unionʟ A`{.Agda}，只需给出 `A`{.Agda} 的一个元素 `B`{.Agda}，使 `y`{.Agda} 属于 `B`{.Agda}。这两个成员关系所成的对，是 `⋃←`{.Agda} 所定义的成员关系的见证，再由 `unionʟ-fst`{.Agda} 传输到宇宙的并集。
<!--ja-->
**補題** (`unionʟ-in`{.Agda}) `y`{.Agda} を和集合 `unionʟ A`{.Agda} に入れるには、`A`{.Agda} の要素 `B`{.Agda} で、`y`{.Agda} をその要素にもつものを一つ示せば十分である。この二つの帰属の対が、`⋃←`{.Agda} が定める帰属の証人であり、`unionʟ-fst`{.Agda} がそれを宇宙の和集合へ輸送する。
<!--/-->

```agda
unionʟ-in : (A y B : S) → B .fst ∈ᵗ A .fst → y .fst ∈ᵗ B .fst → y .fst ∈ᵗ (unionʟ A) .fst
unionʟ-in A y B hB hy = subst (λ w → y .fst ∈ᵗ w) (sym (unionʟ-fst A)) (⋃← ∣ B .fst , (hB , hy) ∣♯)
```

<!--en-->
**Lemma** (`unionʟ-out`{.Agda}) Conversely, a member `y`{.Agda} of the union lies, in the sense of the sheaf existential, in some member `B`{.Agda} of `A`{.Agda}. The set `B`{.Agda} is only an element of the hierarchy, with no proof of constructibility of its own, so the lemma states its conclusion in `V♯`{.Agda}.
<!--zh-->
**引理** (`unionʟ-out`{.Agda}) 反过来，并集的元素 `y`{.Agda} 在层化存在量化的意义下属于 `A`{.Agda} 的某个元素 `B`{.Agda}。集合 `B`{.Agda} 只是[层级]{.term-ref #hierarchy}的元素，没有自己的可构造性证明，所以引理把结论陈述在 `V♯`{.Agda} 中。
<!--ja-->
**補題** (`unionʟ-out`{.Agda}) 逆に、和集合の要素 `y`{.Agda} は、層化存在量化の意味で、`A`{.Agda} のある要素 `B`{.Agda} に属する。集合 `B`{.Agda} は[階層]{.term-ref #hierarchy}の要素にすぎず、それ自身の構成可能性の証明をもたないので、補題は結論を `V♯`{.Agda} の中で述べる。
<!--/-->

```agda
unionʟ-out : (A y : S) → y .fst ∈ᵗ (unionʟ A) .fst
           → ∥ Σ[ B ∶ V♯ ] ((B ∈ᵗ A .fst) × (y .fst ∈ᵗ B)) ∥♯[ ℓ ]
unionʟ-out A y h = ⋃→ (subst (λ w → y .fst ∈ᵗ w) (unionʟ-fst A) h)
```

<!--en-->
## Finite iterates of a definable step

The module `Iterate`{.Agda} receives the input of the whole chapter. There is a starting set `a`{.Agda}, a formula `stepFo`{.Agda} with two free variables, output first and input second, and a function `step`{.Agda} of the metatheory. Two hypotheses say that the formula defines the function: `defines`{.Agda} says that the formula holds of every input and its value, and `only`{.Agda} says that no other output satisfies it. Both quantify over the whole of `S`{.Agda}, so totality of the step is part of the data.
<!--zh-->
## 可定义步骤的有限迭代

模块 `Iterate`{.Agda} 接收全章的输入：一个起始集合 `a`{.Agda}，一个带两个自由变元、先输出后输入的公式 `stepFo`{.Agda}，以及一个元理论中的函数 `step`{.Agda}。两个假设说明该公式定义了这个函数：`defines`{.Agda} 说明公式对每个输入及其值成立，`only`{.Agda} 说明没有别的输出满足它。两者都对整个 `S`{.Agda} 量化，所以步骤的全域性是数据的一部分。
<!--ja-->
## 定義可能な操作の有限反復

モジュール `Iterate`{.Agda} は、章全体の入力を受け取る。始集合 `a`{.Agda}、出力を先に入力を後にして自由変数を二つもつ論理式 `stepFo`{.Agda}、メタ理論の関数 `step`{.Agda} である。二つの仮定が、この論理式が関数を定義することを述べる。`defines`{.Agda} は、論理式がすべての入力とその値について成り立つことを述べ、`only`{.Agda} は、それ以外の出力がこれを満たさないことを述べる。どちらも `S`{.Agda} 全体にわたって量化するので、操作の全域性はデータの一部である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Iterate (a : S) (stepFo : Formula S 2) (step : S → S)
               (defines : (x : S) → ⟨ (step x ∷ x ∷ []) ⊨ stepFo ⟩♯)
               (only : (x y : S) → ⟨ (y ∷ x ∷ []) ⊨ stepFo ⟩♯ → y ≡ step x) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`it`{.Agda}) The iterates are defined by recursion on the natural numbers of the metatheory: `it 0`{.Agda} is `a`{.Agda}, and `it (suc n)`{.Agda} is `step (it n)`{.Agda}. This is a sequence of the metatheory, a function `ℕ → S`{.Agda}; the rest of the chapter represents it inside the universe.
<!--zh-->
**定义** (`it`{.Agda}) 迭代沿元理论的自然数递归定义：`it 0`{.Agda} 是 `a`{.Agda}，`it (suc n)`{.Agda} 是 `step (it n)`{.Agda}。这是元理论中的序列，即函数 `ℕ → S`{.Agda}；本章其余部分在宇宙内部表示它。
<!--ja-->
**定義** (`it`{.Agda}) 反復は、メタ理論の自然数に関する再帰で定義される。`it 0`{.Agda} は `a`{.Agda} であり、`it (suc n)`{.Agda} は `step (it n)`{.Agda} である。これはメタ理論の列、すなわち関数 `ℕ → S`{.Agda} であり、章の残りはこれを宇宙の内部で表す。
<!--/-->

```agda
  it : ℕ → S
  it 0    = a
  it (suc n) = step (it n)
```

<!--en-->
How can a formula single out the pair of `n`{.Agda} and the `n`{.Agda}-th iterate? The pair is determined by the finite history of the recursion, so we describe the history by a table that starts at `a`{.Agda} and passes each entry on to its successor. A table is *correct* when it satisfies the three clauses below. They are weak on purpose: they fix the value at an index if one is recorded, but they neither demand that a value be recorded nor fix the domain of the table.

**Definition** (`Zero`{.Agda}) Every value that the table `F`{.Agda} records at the numeral zero is the starting set.
<!--zh-->
一个公式如何挑出 `n`{.Agda} 与第 `n`{.Agda} 次迭代所成的对？这个对由递归的有限历史决定，所以我们用一张表描述历史：它从 `a`{.Agda} 出发，并把每个条目传给它的后继。当表满足下面三个子句时，称它为*正确*的。这些子句有意取得很弱：如果某个索引处记录了值，它们就确定该值；但它们既不要求一定记录了值，也不确定表的论域。

**定义** (`Zero`{.Agda}) 表 `F`{.Agda} 在数码零处记录的每个值都是起始集合。
<!--ja-->
論理式は、`n`{.Agda} と第 `n`{.Agda} 反復の対をどのようにして取り出せるのか。この対は再帰の有限な履歴で決まるので、履歴を表で記述する。表は `a`{.Agda} から始まり、各項目をその後者へ受け渡す。表が次の三つの節を満たすとき、その表は*正しい*という。これらの節は意図的に弱く、ある添字に値が記録されていればその値を定めるが、値が記録されていることを要求せず、表の論域も定めない。

**定義** (`Zero`{.Agda}) 表 `F`{.Agda} が数項零に記録する値は、どれも始集合である。
<!--/-->

```agda
  Zero : S → Type (ℓ-suc ℓ)
  Zero F = (v : S) → Holds F (nn 0) v → v .fst ≡ a .fst
```

<!--en-->
**Definition** (`Step`{.Agda}) If `F`{.Agda} records `v`{.Agda} at `x`{.Agda} and `v'`{.Agda} at `x'`{.Agda}, and `x'`{.Agda} is the successor `sucV`{.Agda} of `x`{.Agda}, then the step formula relates `v'`{.Agda} to `v`{.Agda}: it is satisfied at the environment `v' ∷ v ∷ []`{.Agda}.
<!--zh-->
**定义** (`Step`{.Agda}) 若 `F`{.Agda} 在 `x`{.Agda} 处记录 `v`{.Agda}，在 `x'`{.Agda} 处记录 `v'`{.Agda}，并且 `x'`{.Agda} 是 `x`{.Agda} 的后继 `sucV`{.Agda}，则步骤公式把 `v'`{.Agda} 与 `v`{.Agda} 联系起来：它在环境 `v' ∷ v ∷ []`{.Agda} 处被满足。
<!--ja-->
**定義** (`Step`{.Agda}) `F`{.Agda} が `x`{.Agda} に `v`{.Agda} を、`x'`{.Agda} に `v'`{.Agda} を記録し、`x'`{.Agda} が `x`{.Agda} の後者 `sucV`{.Agda} であるなら、操作の論理式は `v'`{.Agda} と `v`{.Agda} を結ぶ。すなわち環境 `v' ∷ v ∷ []`{.Agda} で充足される。
<!--/-->

```agda
  Step : S → Type (ℓ-suc ℓ)
  Step F = (x v x' v' : S) → Holds F x v → Holds F x' v'
         → x' .fst ≡ sucV (x .fst) → ⟨ (v' ∷ v ∷ []) ⊨ stepFo ⟩♯
```

<!--en-->
**Definition** (`Down`{.Agda}) If `F`{.Agda} records a value at `x'`{.Agda} and `x`{.Agda} is a member of `x'`{.Agda}, then `F`{.Agda} records some value at `x`{.Agda}. The conclusion is a sheaf existential: the clause asserts that a value is recorded and does not choose one. It makes the domain of the table closed downward along membership.
<!--zh-->
**定义** (`Down`{.Agda}) 若 `F`{.Agda} 在 `x'`{.Agda} 处记录了一个值，并且 `x`{.Agda} 是 `x'`{.Agda} 的元素，则 `F`{.Agda} 在 `x`{.Agda} 处也记录了某个值。结论是层化存在量化：子句断言记录了某个值，而不选取它。它使表的论域沿成员关系向下封闭。
<!--ja-->
**定義** (`Down`{.Agda}) `F`{.Agda} が `x'`{.Agda} に値を記録し、`x`{.Agda} が `x'`{.Agda} の要素であるなら、`F`{.Agda} は `x`{.Agda} にもある値を記録している。結論は層化存在量化であり、この節は値が記録されていると主張するだけで、値を選びはしない。この節により、表の論域は帰属に沿って下に閉じる。
<!--/-->

```agda
  Down : S → Type (ℓ-suc ℓ)
  Down F = (x' v' x : S) → Holds F x' v' → x .fst ∈ᵗ x' .fst
         → ∥ Σ[ v ∶ S ] Holds F x v ∥♯[ ℓ ]
```

<!--en-->
**Definition** (`Correct`{.Agda}) A table is correct when it satisfies all three clauses.
<!--zh-->
**定义** (`Correct`{.Agda}) 当表满足全部三个子句时，它是正确的。
<!--ja-->
**定義** (`Correct`{.Agda}) 表が三つの節をすべて満たすとき、その表は正しい。
<!--/-->

```agda
  Correct : S → Type (ℓ-suc ℓ)
  Correct F = Zero F × (Step F × Down F)
```

<!--en-->
## Correctness as a formula

Replacement needs a formula, so each clause must be expressed in the object language. The formulas below take the table from a position `f`{.Agda} of the environment `γ`{.Agda}. For every clause there are three pieces: the formula (`zeroAt`{.Agda}, `stepAt`{.Agda}, `downAt`{.Agda}), a lemma that reads a satisfied formula as the clause, and a lemma that fills the formula from the clause. The formulas are opaque, so outside their blocks they are known only through these two lemmas.

The zero clause says that for every `z`{.Agda} equal to the numeral `nn 0`{.Agda} and every `v`{.Agda} such that the table records `v`{.Agda} at `z`{.Agda}, the value `v`{.Agda} equals `a`{.Agda}. Positions count from the innermost binder, so under the two binders `v`{.Agda} sits at `zero`{.Agda}, `z`{.Agda} at `suc zero`{.Agda} and the table at `suc (suc f)`{.Agda}. The atom `appAt (suc (suc f)) (suc zero) zero`{.Agda} then says that the table records `v`{.Agda} at `z`{.Agda}. The numeral and the starting set are elements of the universe, so they appear in the formula as constants.
<!--zh-->
## 正确性作为公式

替换需要公式，所以每个子句都必须用对象语言表达。下面的公式从环境 `γ`{.Agda} 的位置 `f`{.Agda} 取出表。每个子句都有三个部分：公式 (`zeroAt`{.Agda}、`stepAt`{.Agda}、`downAt`{.Agda})，把被满足的公式读作子句的引理，以及由子句填出公式的引理。这些公式是不透明的，所以在各自的块之外，只能通过这两条引理认识它们。

零子句说：对每个等于数码 `nn 0`{.Agda} 的 `z`{.Agda}，以及表在 `z`{.Agda} 处记录的每个值 `v`{.Agda}，`v`{.Agda} 等于 `a`{.Agda}。位置从最内层的绑定算起，所以在两个绑定之下，`v`{.Agda} 在 `zero`{.Agda}，`z`{.Agda} 在 `suc zero`{.Agda}，表在 `suc (suc f)`{.Agda}。于是原子 `appAt (suc (suc f)) (suc zero) zero`{.Agda} 说的就是表在 `z`{.Agda} 处记录了 `v`{.Agda}。数码与起始集合都是宇宙的元素，所以它们作为常元出现在公式中。
<!--ja-->
## 正しさを論理式として表す

置換には論理式が必要なので、各節を対象言語で表さなければならない。以下の論理式は、環境 `γ`{.Agda} の位置 `f`{.Agda} から表を取る。各節について三つの部分がある。論理式 (`zeroAt`{.Agda}、`stepAt`{.Agda}、`downAt`{.Agda})、充足された論理式をその節として読む補題、節から論理式を満たす補題である。論理式は不透明なので、それぞれのブロックの外では、この二つの補題を通してのみ知られる。

零の節は次のように述べられる。数項 `nn 0`{.Agda} に等しいすべての `z`{.Agda} と、表が `z`{.Agda} に記録するすべての値 `v`{.Agda} について、`v`{.Agda} は `a`{.Agda} に等しい。位置は最も内側の束縛から数えるので、二つの束縛の下では `v`{.Agda} が `zero`{.Agda}、`z`{.Agda} が `suc zero`{.Agda}、表が `suc (suc f)`{.Agda} にある。したがって原子 `appAt (suc (suc f)) (suc zero) zero`{.Agda} は、表が `z`{.Agda} に `v`{.Agda} を記録することを述べる。数項と始集合は宇宙の要素なので、論理式の中では定数として現れる。
<!--/-->

```agda
  opaque
    zeroAt : ∀ {n} → Fin n → Formula S n
    zeroAt f = ∀̇ ( (var zero ≐ con (nn 0))
                 ⇒̇ ∀̇ ( appAt (suc (suc f)) (suc zero) zero ⇒̇ (var zero ≐ con a) ) )
```

<!--en-->
**Lemma** (`zero-out`{.Agda}) A satisfied `zeroAt f`{.Agda} gives the clause `Zero`{.Agda} for the table at `f`{.Agda}. Apply the formula to the numeral `nn 0`{.Agda}, with `refl`{.Agda} for the hypothesis that it equals itself, and to the given `v`{.Agda}. The adequacy `appAt-adequate`{.Agda} turns the recorded entry into the atom that the formula expects.
<!--zh-->
**引理** (`zero-out`{.Agda}) 被满足的 `zeroAt f`{.Agda} 给出 `f`{.Agda} 处的表的子句 `Zero`{.Agda}。把公式应用于数码 `nn 0`{.Agda}，等于自身这一假设用 `refl`{.Agda} 提供，再应用于给定的 `v`{.Agda}。由充分性 `appAt-adequate`{.Agda}，已记录的条目化为公式所期望的原子。
<!--ja-->
**補題** (`zero-out`{.Agda}) 充足された `zeroAt f`{.Agda} は、`f`{.Agda} にある表について節 `Zero`{.Agda} を与える。論理式を数項 `nn 0`{.Agda} に適用し、それが自分自身に等しいという仮定には `refl`{.Agda} を与え、与えられた `v`{.Agda} にも適用する。妥当性 `appAt-adequate`{.Agda} が、記録された項目を論理式が期待する原子に変える。
<!--/-->

```agda
    zero-out : ∀ {n} (f : Fin n) (γ : Vec S n) → ⟨ γ ⊨ zeroAt f ⟩♯ → Zero (lookup f γ)
    zero-out f γ h v hv = h (nn 0) refl v
      (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc f)) (suc zero) zero (v ∷ nn 0 ∷ γ))) hv)
```

<!--en-->
**Lemma** (`zero-in`{.Agda}) Conversely, the clause fills the formula. Given `z`{.Agda} with the equation `ez`{.Agda} to the numeral and a value `v`{.Agda} whose atom is satisfied, the adequacy of `appAt`{.Agda} turns the atom into the statement that the table records `v`{.Agda} at `z`{.Agda}, the equation `ez`{.Agda} rewrites the index to the numeral, and the clause applies.
<!--zh-->
**引理** (`zero-in`{.Agda}) 反过来，子句填出公式。给定 `z`{.Agda} 及其与数码的等式 `ez`{.Agda}，以及原子被满足的值 `v`{.Agda}，由 `appAt`{.Agda} 的充分性，该原子化为表在 `z`{.Agda} 处记录 `v`{.Agda} 的陈述，等式 `ez`{.Agda} 把索引改写为数码，子句即可应用。
<!--ja-->
**補題** (`zero-in`{.Agda}) 逆に、節が論理式を満たす。`z`{.Agda} とそれが数項に等しいという等式 `ez`{.Agda}、および原子が充足される値 `v`{.Agda} が与えられたとする。`appAt`{.Agda} の妥当性により原子は、表が `z`{.Agda} に `v`{.Agda} を記録するという主張になり、等式 `ez`{.Agda} が添字を数項に書き換えるので、節が適用できる。
<!--/-->

```agda
    zero-in : ∀ {n} (f : Fin n) (γ : Vec S n) → Zero (lookup f γ) → ⟨ γ ⊨ zeroAt f ⟩♯
    zero-in f γ h z ez v hv = h v
      (subst (λ t → pr t (v .fst) ∈ᵗ (lookup f γ) .fst) ez
        (subst ⟨_⟩♯ (appAt-adequate (suc (suc f)) (suc zero) zero (v ∷ z ∷ γ)) hv))
```

<!--en-->
The step clause quantifies over four entries `x`{.Agda}, `v`{.Agda}, `x'`{.Agda} and `v'`{.Agda}, from the outside in. Counted from the innermost binder, `v'`{.Agda} sits at position zero, `x'`{.Agda} at one, `v`{.Agda} at two, `x`{.Agda} at three, and the table four places beyond `f`{.Agda}. Its conclusion is the step formula, whose two variables mean output and input. Here the output is `v'`{.Agda} and the input is `v`{.Agda}, at positions zero and two, so the formula has to be moved to these positions. The renaming `ρ`{.Agda} records the move.
<!--zh-->
步骤子句对四个条目 `x`{.Agda}、`v`{.Agda}、`x'`{.Agda}、`v'`{.Agda} 由外向内量化。从最内层的绑定算起，`v'`{.Agda} 在位置零，`x'`{.Agda} 在一，`v`{.Agda} 在二，`x`{.Agda} 在三，而表在 `f`{.Agda} 之后第四个位置。它的结论是步骤公式，其两个变元分别表示输出与输入。这里输出是 `v'`{.Agda}，输入是 `v`{.Agda}，位于位置零与二，所以公式必须移到这两个位置。改名 `ρ`{.Agda} 记录这一移动。
<!--ja-->
操作の節は、四つの項目 `x`{.Agda}、`v`{.Agda}、`x'`{.Agda}、`v'`{.Agda} を外側から内側へ量化する。最も内側の束縛から数えると、`v'`{.Agda} が位置零、`x'`{.Agda} が一、`v`{.Agda} が二、`x`{.Agda} が三にあり、表は `f`{.Agda} から四つ先にある。その結論は操作の論理式であり、二つの変数は出力と入力を表す。ここでは出力が `v'`{.Agda}、入力が `v`{.Agda} で、位置は零と二なので、論理式をこの二つの位置へ移さなければならない。改名 `ρ`{.Agda} がこの移動を記録する。
<!--/-->

```agda
  private
    ρ : ∀ {n} → Fin 2 → Fin (suc (suc (suc (suc n))))
    ρ zero       = zero
    ρ (suc zero) = suc (suc zero)
```

<!--en-->
The function `ag`{.Agda} checks that the long environment `v' ∷ x' ∷ v ∷ x ∷ γ`{.Agda} and the short environment `v' ∷ v ∷ []`{.Agda} agree along `ρ`{.Agda}. Both positions hold by `refl`{.Agda}.
<!--zh-->
函数 `ag`{.Agda} 检验较长的环境 `v' ∷ x' ∷ v ∷ x ∷ γ`{.Agda} 与较短的环境 `v' ∷ v ∷ []`{.Agda} 沿 `ρ`{.Agda} 一致。两个位置都由 `refl`{.Agda} 成立。
<!--ja-->
関数 `ag`{.Agda} は、長い環境 `v' ∷ x' ∷ v ∷ x ∷ γ`{.Agda} と短い環境 `v' ∷ v ∷ []`{.Agda} が `ρ`{.Agda} に沿って一致することを確かめる。どちらの位置も `refl`{.Agda} で成り立つ。
<!--/-->

```agda
    ag : ∀ {n} (γ : Vec S n) (x v x' v' : S)
       → Ren.Agrees ρ (v' ∷ x' ∷ v ∷ x ∷ γ) (v' ∷ v ∷ [])
    ag γ x v x' v' zero       = refl
    ag γ x v x' v' (suc zero) = refl
```

<!--en-->
The formula `stepAt f`{.Agda} opens the four quantifiers. Its first two premises say that the table records `v`{.Agda} at `x`{.Agda} and `v'`{.Agda} at `x'`{.Agda}.
<!--zh-->
公式 `stepAt f`{.Agda} 打开这四个量词。它的前两个前提说，表在 `x`{.Agda} 处记录 `v`{.Agda}，在 `x'`{.Agda} 处记录 `v'`{.Agda}。
<!--ja-->
論理式 `stepAt f`{.Agda} は四つの量化子を開く。最初の二つの前提は、表が `x`{.Agda} に `v`{.Agda} を、`x'`{.Agda} に `v'`{.Agda} を記録していることである。
<!--/-->

```agda
  opaque
    stepAt : ∀ {n} → Fin n → Formula S n
    stepAt f = ∀̇ (∀̇ (∀̇ (∀̇ (
        appAt (suc (suc (suc (suc f)))) (suc (suc (suc zero))) (suc (suc zero))
      ⇒̇ ( appAt (suc (suc (suc (suc f)))) (suc zero) zero
```

<!--en-->
The third premise says that `x'`{.Agda} is the successor of `x`{.Agda}: `sucAtL`{.Agda} at positions three and one. The conclusion is the step formula renamed along `ρ`{.Agda}.
<!--zh-->
第三个前提说 `x'`{.Agda} 是 `x`{.Agda} 的后继：即位置三与一处的 `sucAtL`{.Agda}。结论是沿 `ρ`{.Agda} 改名后的步骤公式。
<!--ja-->
第三の前提は、`x'`{.Agda} が `x`{.Agda} の後者であること、すなわち位置三と一での `sucAtL`{.Agda} である。結論は `ρ`{.Agda} に沿って改名された操作の論理式である。
<!--/-->

```agda
      ⇒̇ ( sucAtL (suc (suc (suc zero))) (suc zero)
      ⇒̇ renameFo ρ stepFo ) ) ))))
```

<!--en-->
The renaming theorem converts the conclusion. The renamed formula, read in the long environment, has the same underlying type as the step formula read at `v' ∷ v ∷ []`{.Agda}. This equation of types is the private lemma `gr`{.Agda}.
<!--zh-->
改名定理转换这个结论。改名后的公式在较长环境中的读法，与步骤公式在 `v' ∷ v ∷ []`{.Agda} 处的读法具有相同的底层类型。这条类型等式就是私有引理 `gr`{.Agda}。
<!--ja-->
改名定理が結論を変換する。改名された論理式を長い環境で読んだものは、操作の論理式を `v' ∷ v ∷ []`{.Agda} で読んだものと同じ基礎型をもつ。この型の等式が、非公開の補題 `gr`{.Agda} である。
<!--/-->

```agda
    private
      gr : ∀ {n} (γ : Vec S n) (x v x' v' : S)
         → ⟨ (v' ∷ x' ∷ v ∷ x ∷ γ) ⊨ renameFo ρ stepFo ⟩♯ ≡ ⟨ (v' ∷ v ∷ []) ⊨ stepFo ⟩♯
      gr γ x v x' v' = cong ⟨_⟩♯
        (Ren.⊨-rename ρ stepFo (v' ∷ x' ∷ v ∷ x ∷ γ) (v' ∷ v ∷ []) (ag γ x v x' v'))
```

<!--en-->
**Lemma** (`step-out`{.Agda}) A satisfied `stepAt f`{.Agda} gives the clause `Step`{.Agda} for the table at `f`{.Agda}. Apply the formula to the four entries. The two table premises come from the statements `Holds`{.Agda} by the adequacy of `appAt`{.Agda}, read backwards, and the conclusion is carried to the short environment by `transport`{.Agda} along `gr`{.Agda}.
<!--zh-->
**引理** (`step-out`{.Agda}) 被满足的 `stepAt f`{.Agda} 给出 `f`{.Agda} 处的表的子句 `Step`{.Agda}。把公式应用于四个条目。两个关于表的前提由陈述 `Holds`{.Agda} 经 `appAt`{.Agda} 的充分性反向读出，结论则沿 `gr`{.Agda} 用 `transport`{.Agda} 带到较短的环境。
<!--ja-->
**補題** (`step-out`{.Agda}) 充足された `stepAt f`{.Agda} は、`f`{.Agda} にある表について節 `Step`{.Agda} を与える。論理式を四つの項目に適用する。表についての二つの前提は、主張 `Holds`{.Agda} から `appAt`{.Agda} の妥当性を逆向きに使って得られ、結論は `gr`{.Agda} に沿った `transport`{.Agda} で短い環境へ運ばれる。
<!--/-->

```agda
    step-out : ∀ {n} (f : Fin n) (γ : Vec S n) → ⟨ γ ⊨ stepAt f ⟩♯ → Step (lookup f γ)
    step-out f γ h x v x' v' p q s = transport (gr γ x v x' v')
      (h x v x' v'
        (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc (suc (suc f)))) (suc (suc (suc zero))) (suc (suc zero)) (v' ∷ x' ∷ v ∷ x ∷ γ))) p)
        (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc (suc (suc f)))) (suc zero) zero (v' ∷ x' ∷ v ∷ x ∷ γ))) q)
```

<!--en-->
The successor premise is the equation between underlying sets of the clause, turned into the satisfaction of `sucAtL`{.Agda} by `sucAtL-adequate`{.Agda}.
<!--zh-->
后继前提是子句中底层集合之间的等式，由 `sucAtL-adequate`{.Agda} 化为 `sucAtL`{.Agda} 的满足。
<!--ja-->
後者についての前提は、節に現れる基礎となる集合の間の等式であり、`sucAtL-adequate`{.Agda} によって `sucAtL`{.Agda} の充足に変えられる。
<!--/-->

```agda
        (subst ⟨_⟩♯ (sym (sucAtL-adequate (suc (suc (suc zero))) (suc zero) (v' ∷ x' ∷ v ∷ x ∷ γ))) s))
```

<!--en-->
**Lemma** (`step-in`{.Agda}) Conversely, the clause fills the formula. The argument is the same with every conversion reversed: the premises are turned into statements about the table, the clause is applied, and its conclusion is carried back to the long environment by `transport`{.Agda} along the inverse of `gr`{.Agda}.
<!--zh-->
**引理** (`step-in`{.Agda}) 反过来，子句填出公式。论证相同，只是每一步转换都取反：前提化为关于表的陈述，应用子句，再把它的结论沿 `gr`{.Agda} 的逆用 `transport`{.Agda} 带回较长的环境。
<!--ja-->
**補題** (`step-in`{.Agda}) 逆に、節が論理式を満たす。論証は同じで、すべての変換を逆にする。前提を表についての主張に変え、節を適用し、その結論を `gr`{.Agda} の逆に沿った `transport`{.Agda} で長い環境へ戻す。
<!--/-->

```agda
    step-in : ∀ {n} (f : Fin n) (γ : Vec S n) → Step (lookup f γ) → ⟨ γ ⊨ stepAt f ⟩♯
    step-in f γ h x v x' v' p q s = transport (sym (gr γ x v x' v'))
      (h x v x' v'
        (subst ⟨_⟩♯ (appAt-adequate (suc (suc (suc (suc f)))) (suc (suc (suc zero))) (suc (suc zero)) (v' ∷ x' ∷ v ∷ x ∷ γ)) p)
        (subst ⟨_⟩♯ (appAt-adequate (suc (suc (suc (suc f)))) (suc zero) zero (v' ∷ x' ∷ v ∷ x ∷ γ)) q)
```

<!--en-->
The successor premise passes in the opposite direction, from the satisfaction of `sucAtL`{.Agda} to the equation of the clause.
<!--zh-->
后继前提反向通过，从 `sucAtL`{.Agda} 的满足得到子句中的等式。
<!--ja-->
後者についての前提は逆向きに渡され、`sucAtL`{.Agda} の充足から節の等式が得られる。
<!--/-->

```agda
        (subst ⟨_⟩♯ (sucAtL-adequate (suc (suc (suc zero))) (suc zero) (v' ∷ x' ∷ v ∷ x ∷ γ)) s))
```

<!--en-->
The domain clause quantifies over `x'`{.Agda}, `v'`{.Agda} and `x`{.Agda}. Its premises say that the table records `v'`{.Agda} at `x'`{.Agda} and that `x`{.Agda}, at position zero, is a member of `x'`{.Agda}, at position two. Under these binders the table sits three places beyond `f`{.Agda}.
<!--zh-->
域子句对 `x'`{.Agda}、`v'`{.Agda}、`x`{.Agda} 量化。它的前提说，表在 `x'`{.Agda} 处记录 `v'`{.Agda}，并且位置零的 `x`{.Agda} 是位置二的 `x'`{.Agda} 的元素。在这些绑定之下，表在 `f`{.Agda} 之后第三个位置。
<!--ja-->
論域の節は `x'`{.Agda}、`v'`{.Agda}、`x`{.Agda} を量化する。その前提は、表が `x'`{.Agda} に `v'`{.Agda} を記録していること、および位置零の `x`{.Agda} が位置二の `x'`{.Agda} の要素であることである。これらの束縛の下で、表は `f`{.Agda} から三つ先にある。
<!--/-->

```agda
  opaque
    downAt : ∀ {n} → Fin n → Formula S n
    downAt f = ∀̇ (∀̇ (∀̇ (
        appAt (suc (suc (suc f))) (suc (suc zero)) (suc zero)
      ⇒̇ ( (var zero ∈̇ var (suc (suc zero)))
```

<!--en-->
The conclusion is an existential quantifier over a value, and under it the table sits four places beyond `f`{.Agda}. The satisfaction of an existential quantifier is a sheaf existential, so reading the formula gives exactly the conclusion of `Down`{.Agda}, with no value chosen.
<!--zh-->
结论是对一个值的存在量词，在它之下，表在 `f`{.Agda} 之后第四个位置。存在量词的满足是层化存在量化，所以读出这个公式恰好得到 `Down`{.Agda} 的结论，而不选取任何值。
<!--ja-->
結論は値についての存在量化子であり、その下では表は `f`{.Agda} から四つ先にある。存在量化子の充足は層化存在量化なので、この論理式を読むとちょうど `Down`{.Agda} の結論が得られ、値は何も選ばれない。
<!--/-->

```agda
      ⇒̇ ∃̇ (appAt (suc (suc (suc (suc f)))) (suc zero) zero) ) )))
```

<!--en-->
**Lemma** (`down-out`{.Agda}) A satisfied `downAt f`{.Agda} gives the clause `Down`{.Agda} for the table at `f`{.Agda}. The sheaf existential of the conclusion is mapped by `map♯`{.Agda}: the witness `v`{.Agda} is kept, and its atom becomes the statement `Holds`{.Agda} by the adequacy of `appAt`{.Agda}.
<!--zh-->
**引理** (`down-out`{.Agda}) 被满足的 `downAt f`{.Agda} 给出 `f`{.Agda} 处的表的子句 `Down`{.Agda}。结论的层化存在量化由 `map♯`{.Agda} 映射：保留见证 `v`{.Agda}，它的原子经 `appAt`{.Agda} 的充分性化为陈述 `Holds`{.Agda}。
<!--ja-->
**補題** (`down-out`{.Agda}) 充足された `downAt f`{.Agda} は、`f`{.Agda} にある表について節 `Down`{.Agda} を与える。結論の層化存在量化は `map♯`{.Agda} で写される。証人 `v`{.Agda} は保たれ、その原子は `appAt`{.Agda} の妥当性によって主張 `Holds`{.Agda} になる。
<!--/-->

```agda
    down-out : ∀ {n} (f : Fin n) (γ : Vec S n) → ⟨ γ ⊨ downAt f ⟩♯ → Down (lookup f γ)
    down-out f γ h x' v' x p m = map♯
      (λ { (v , q) → v , subst ⟨_⟩♯ (appAt-adequate (suc (suc (suc (suc f)))) (suc zero) zero (v ∷ x ∷ v' ∷ x' ∷ γ)) q })
      (h x' v' x (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc (suc f))) (suc (suc zero)) (suc zero) (x ∷ v' ∷ x' ∷ γ))) p) m)
```

<!--en-->
**Lemma** (`down-in`{.Agda}) Conversely, the clause fills the formula by the same `map♯`{.Agda}, now converting the statement `Holds`{.Agda} of the witness into the atom.
<!--zh-->
**引理** (`down-in`{.Agda}) 反过来，子句用同一个 `map♯`{.Agda} 填出公式，这时把见证的陈述 `Holds`{.Agda} 转换为原子。
<!--ja-->
**補題** (`down-in`{.Agda}) 逆に、節は同じ `map♯`{.Agda} によって論理式を満たす。今度は証人の主張 `Holds`{.Agda} を原子に変換する。
<!--/-->

```agda
    down-in : ∀ {n} (f : Fin n) (γ : Vec S n) → Down (lookup f γ) → ⟨ γ ⊨ downAt f ⟩♯
    down-in f γ h x' v' x p m = map♯
      (λ { (v , q) → v , subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc (suc (suc f)))) (suc zero) zero (v ∷ x ∷ v' ∷ x' ∷ γ))) q })
      (h x' v' x (subst ⟨_⟩♯ (appAt-adequate (suc (suc (suc f))) (suc (suc zero)) (suc zero) (x ∷ v' ∷ x' ∷ γ)) p) m)
```

<!--en-->
**Definition** (`corrAt`{.Agda}) Correctness is the conjunction of the three formulas.
<!--zh-->
**定义** (`corrAt`{.Agda}) 正确性是这三个公式的合取。
<!--ja-->
**定義** (`corrAt`{.Agda}) 正しさは、三つの論理式の連言である。
<!--/-->

```agda
  opaque
    corrAt : ∀ {n} → Fin n → Formula S n
    corrAt f = zeroAt f ∧̇ (stepAt f ∧̇ downAt f)
```

<!--en-->
**Construction** (`corr-out`{.Agda} `corr-in`{.Agda})

- `corr-out`{.Agda} reads a satisfied `corrAt f`{.Agda} as the three clauses for the table at `f`{.Agda}.
- `corr-in`{.Agda} fills the conjunction from the three clauses.

Both work componentwise, by the six lemmas above.
<!--zh-->
**构造** (`corr-out`{.Agda} `corr-in`{.Agda})

- `corr-out`{.Agda} 把被满足的 `corrAt f`{.Agda} 读作 `f`{.Agda} 处的表的三个子句。
- `corr-in`{.Agda} 由三个子句填出这个合取。

两者都逐分量地进行，用的是上面六条引理。
<!--ja-->
**構成** (`corr-out`{.Agda} `corr-in`{.Agda})

- `corr-out`{.Agda} は、充足された `corrAt f`{.Agda} を `f`{.Agda} にある表についての三つの節として読む。
- `corr-in`{.Agda} は、三つの節から連言を満たす。

どちらも、上の六つの補題によって成分ごとに行われる。
<!--/-->

```agda
    corr-out : ∀ {n} (f : Fin n) (γ : Vec S n) → ⟨ γ ⊨ corrAt f ⟩♯ → Correct (lookup f γ)
    corr-out f γ (z , (s , d)) = zero-out f γ z , (step-out f γ s , down-out f γ d)

    corr-in : ∀ {n} (f : Fin n) (γ : Vec S n) → Correct (lookup f γ) → ⟨ γ ⊨ corrAt f ⟩♯
    corr-in f γ (z , (s , d)) = zero-in f γ z , (step-in f γ s , down-in f γ d)
```

<!--en-->
**Definition** (`itFo`{.Agda}) This is the formula that replacement will use. It says that some correct table records `y`{.Agda} at `q`{.Agda}. The existential quantifier binds the table at position zero, so `corrAt zero`{.Agda} states that the table is correct, and the atom `appAt zero (suc (suc zero)) (suc zero)`{.Agda} that it records `y`{.Agda}, at position one, at `q`{.Agda}, at position two. The free variables of `itFo`{.Agda} are `y`{.Agda} and `q`{.Agda} in this order, with the value first and the index second.
<!--zh-->
**定义** (`itFo`{.Agda}) 这是替换将要使用的公式。它说存在一张正确的表，在 `q`{.Agda} 处记录了 `y`{.Agda}。存在量词把表绑定在位置零，所以 `corrAt zero`{.Agda} 陈述这张表是正确的，原子 `appAt zero (suc (suc zero)) (suc zero)`{.Agda} 陈述它在位置二的 `q`{.Agda} 处记录了位置一的 `y`{.Agda}。`itFo`{.Agda} 的自由变元依次是 `y`{.Agda} 与 `q`{.Agda}，先值后索引。
<!--ja-->
**定義** (`itFo`{.Agda}) これが置換の使う論理式である。ある正しい表が `q`{.Agda} に `y`{.Agda} を記録している、と述べる。存在量化子は表を位置零に束縛するので、`corrAt zero`{.Agda} は表が正しいことを述べ、原子 `appAt zero (suc (suc zero)) (suc zero)`{.Agda} は、表が位置二の `q`{.Agda} に位置一の `y`{.Agda} を記録していることを述べる。`itFo`{.Agda} の自由変数は `y`{.Agda}、`q`{.Agda} の順であり、値が先、添字が後である。
<!--/-->

```agda
  opaque
    itFo : Formula S 2
    itFo = ∃̇ ( corrAt zero ∧̇ appAt zero (suc (suc zero)) (suc zero) )
```

<!--en-->
**Lemma** (`itFo-out`{.Agda}) A satisfaction of `itFo`{.Agda} gives, as a sheaf existential, a table `F`{.Agda} together with `Correct F`{.Agda} and the entry `Holds F q y`{.Agda}. The formula certifies that a suitable table exists and does not say which one.
<!--zh-->
**引理** (`itFo-out`{.Agda}) `itFo`{.Agda} 的满足以层化存在量化的形式给出一张表 `F`{.Agda}，连同 `Correct F`{.Agda} 与条目 `Holds F q y`{.Agda}。公式保证存在合适的表，但并不说明是哪一张。
<!--ja-->
**補題** (`itFo-out`{.Agda}) `itFo`{.Agda} の充足は、層化存在量化の形で、表 `F`{.Agda} と `Correct F`{.Agda} と項目 `Holds F q y`{.Agda} を与える。論理式はふさわしい表が存在することを保証するだけで、どの表かは述べない。
<!--/-->

```agda
    itFo-out : (y q : S) → ⟨ (y ∷ q ∷ []) ⊨ itFo ⟩♯
             → ∥ Σ[ F ∶ S ] (Correct F × Holds F q y) ∥♯[ ℓ ]
    itFo-out y q = map♯ (λ { (F , (hc , ha)) → F
      , ( corr-out zero (F ∷ y ∷ q ∷ []) hc
        , subst ⟨_⟩♯ (appAt-adequate zero (suc (suc zero)) (suc zero) (F ∷ y ∷ q ∷ [])) ha ) })
```

<!--en-->
**Lemma** (`itFo-in`{.Agda}) Conversely, any particular correct table `F`{.Agda} that records `y`{.Agda} at `q`{.Agda} witnesses the formula. We inject it by `∣_∣♯`{.Agda} and convert its two properties with `corr-in`{.Agda} and the adequacy of `appAt`{.Agda}.
<!--zh-->
**引理** (`itFo-in`{.Agda}) 反过来，任何在 `q`{.Agda} 处记录 `y`{.Agda} 的具体正确表 `F`{.Agda} 都是公式的见证。我们用 `∣_∣♯`{.Agda} 注入它，并用 `corr-in`{.Agda} 与 `appAt`{.Agda} 的充分性转换它的两条性质。
<!--ja-->
**補題** (`itFo-in`{.Agda}) 逆に、`q`{.Agda} に `y`{.Agda} を記録する個別の正しい表 `F`{.Agda} は、どれも論理式の証人である。それを `∣_∣♯`{.Agda} で注入し、二つの性質を `corr-in`{.Agda} と `appAt`{.Agda} の妥当性で変換する。
<!--/-->

```agda
    itFo-in : (y q F : S) → Correct F → Holds F q y → ⟨ (y ∷ q ∷ []) ⊨ itFo ⟩♯
    itFo-in y q F hc hq = ∣ F
      , ( corr-in zero (F ∷ y ∷ q ∷ []) hc
        , subst ⟨_⟩♯ (sym (appAt-adequate zero (suc (suc zero)) (suc zero) (F ∷ y ∷ q ∷ []))) hq ) ∣♯
```

<!--en-->
**Lemma** (`itFo-at`{.Agda}) The satisfaction of `itFo`{.Agda} is transported along an equation between indices, with the value kept fixed.
<!--zh-->
**引理** (`itFo-at`{.Agda}) `itFo`{.Agda} 的满足可沿索引之间的等式传输，值保持不变。
<!--ja-->
**補題** (`itFo-at`{.Agda}) `itFo`{.Agda} の充足は、添字の間の等式に沿って輸送でき、値は固定されたままである。
<!--/-->

```agda
  itFo-at : (v : S) {x y : S} → x ≡ y
          → ⟨ (v ∷ x ∷ []) ⊨ itFo ⟩♯ → ⟨ (v ∷ y ∷ []) ⊨ itFo ⟩♯
  itFo-at v e = subst (λ t → ⟨ (v ∷ t ∷ []) ⊨ itFo ⟩♯) e
```

<!--en-->
## The iterates are the only values

A correct table records at the numeral `nn k`{.Agda} no value other than the iterate `it k`{.Agda}. The claim is an equation between underlying sets of the hierarchy. Equations of the hierarchy are null propositions, so `recPath`{.Agda} can eliminate a sheaf existential into them.

**Lemma** (`corr-val`{.Agda}) If a correct table `F`{.Agda} records `v`{.Agda} at `nn k`{.Agda}, then the underlying set of `v`{.Agda} is that of `it k`{.Agda}. The proof is by induction on `k`{.Agda}. At zero it is the clause `Zero`{.Agda}.
<!--zh-->
## 迭代是仅有的值

正确的表在数码 `nn k`{.Agda} 处记录的值，只能是迭代 `it k`{.Agda}。这个断言是[层级]{.term-ref #hierarchy}底层集合之间的等式。[层级]{.term-ref #hierarchy}中的等式是零化命题，所以 `recPath`{.Agda} 可以把层化存在量化消去到等式中。

**引理** (`corr-val`{.Agda}) 若正确的表 `F`{.Agda} 在 `nn k`{.Agda} 处记录 `v`{.Agda}，则 `v`{.Agda} 的底层集合就是 `it k`{.Agda} 的底层集合。证明对 `k`{.Agda} 归纳。在零处，这正是子句 `Zero`{.Agda}。
<!--ja-->
## 反復だけが値である

正しい表が数項 `nn k`{.Agda} に記録する値は、反復 `it k`{.Agda} 以外にない。この主張は[階層]{.term-ref #hierarchy}の基礎となる集合の間の等式である。[階層]{.term-ref #hierarchy}の等式は零化命題なので、`recPath`{.Agda} によって層化存在量化をその中へ除去できる。

**補題** (`corr-val`{.Agda}) 正しい表 `F`{.Agda} が `nn k`{.Agda} に `v`{.Agda} を記録するなら、`v`{.Agda} の基礎となる集合は `it k`{.Agda} のそれに等しい。証明は `k`{.Agda} についての帰納法による。零では、これは節 `Zero`{.Agda} そのものである。
<!--/-->

```agda
  corr-val : (F : S) → Correct F → (k : ℕ) (v : S)
           → Holds F (nn k) v → v .fst ≡ (it k) .fst
  corr-val F (z , (s , d)) 0    v h = z v h
```

<!--en-->
**Proof** At `suc k`{.Agda}, the clause `Down`{.Agda} applies to the entry `(nn (suc k), v)`{.Agda} and to the membership `self∈sucV (# k)`{.Agda} of `nn k`{.Agda} in its successor. It says that some value is recorded at `nn k`{.Agda}, in the sense of the sheaf existential, and `recPath`{.Agda} eliminates this into the goal.
<!--zh-->
**证明** 在 `suc k`{.Agda} 处，子句 `Down`{.Agda} 应用于条目 `(nn (suc k), v)`{.Agda}，以及 `nn k`{.Agda} 属于其后继的成员关系 `self∈sucV (# k)`{.Agda}。它说明在层化存在量化的意义下，`nn k`{.Agda} 处记录了某个值，而 `recPath`{.Agda} 把它消去到目标中。
<!--ja-->
**証明** `suc k`{.Agda} では、節 `Down`{.Agda} を項目 `(nn (suc k), v)`{.Agda} と、`nn k`{.Agda} がその後者に属すること `self∈sucV (# k)`{.Agda} に適用する。すると層化存在量化の意味で `nn k`{.Agda} にある値が記録されていることが分かり、`recPath`{.Agda} がそれをゴールへ除去する。
<!--/-->

```agda
  corr-val F (z , (s , d)) (suc k) v h =
    recPath (v .fst) ((it (suc k)) .fst) read

      (d (nn (suc k)) v (nn k) h (self∈sucV (# k)))
```

<!--en-->
For the recorded value `u`{.Agda}, the hypothesis `only`{.Agda} says that every output of the step formula at the input `it k`{.Agda} equals `step (it k)`{.Agda}, which is `it (suc k)`{.Agda}. It remains to show that `v`{.Agda} satisfies the step formula at the input `it k`{.Agda}.
<!--zh-->
对已记录的值 `u`{.Agda}，假设 `only`{.Agda} 说明步骤公式在输入 `it k`{.Agda} 处的每个输出都等于 `step (it k)`{.Agda}，也就是 `it (suc k)`{.Agda}。剩下要证明 `v`{.Agda} 在输入 `it k`{.Agda} 处满足步骤公式。
<!--ja-->
記録された値 `u`{.Agda} について、仮定 `only`{.Agda} は、操作の論理式の入力 `it k`{.Agda} での出力がどれも `step (it k)`{.Agda}、すなわち `it (suc k)`{.Agda} に等しいことを述べる。残るのは、`v`{.Agda} が入力 `it k`{.Agda} で操作の論理式を満たすことを示すことである。
<!--/-->

```agda
    where
    read : Σ[ u ∶ S ] Holds F (nn k) u → v .fst ≡ (it (suc k)) .fst
    read (u , hu) = cong (λ p → p .fst) (only (it k) v
```

<!--en-->
The clause `Step`{.Agda} for the entries `(nn k, u)`{.Agda} and `(nn (suc k), v)`{.Agda} relates `v`{.Agda} to `u`{.Agda}, and the second index is the successor of the first by `refl`{.Agda}. The induction hypothesis identifies `u`{.Agda} with `it k`{.Agda} as elements of `S`{.Agda}, by `L≡`{.Agda}, and `subst`{.Agda} replaces the input slot.
<!--zh-->
子句 `Step`{.Agda} 作用于条目 `(nn k, u)`{.Agda} 与 `(nn (suc k), v)`{.Agda}，把 `v`{.Agda} 与 `u`{.Agda} 联系起来，而第二个索引是第一个的后继，由 `refl`{.Agda} 成立。归纳假设经 `L≡`{.Agda} 把 `u`{.Agda} 与 `it k`{.Agda} 等同为 `S`{.Agda} 的元素，再由 `subst`{.Agda} 替换输入位置。
<!--ja-->
節 `Step`{.Agda} を項目 `(nn k, u)`{.Agda} と `(nn (suc k), v)`{.Agda} に適用すると、`v`{.Agda} と `u`{.Agda} が結ばれる。第二の添字は第一の後者であり、これは `refl`{.Agda} で成り立つ。帰納法の仮定が `L≡`{.Agda} によって `u`{.Agda} を `S`{.Agda} の要素として `it k`{.Agda} に等しくし、`subst`{.Agda} が入力の位置を置き換える。
<!--/-->

```agda
      (subst (λ t → ⟨ (v ∷ t ∷ []) ⊨ stepFo ⟩♯)

        (L≡ (corr-val F (z , (s , d)) k u hu))
        (s (nn k) u (nn (suc k)) v hu h refl)))
```

<!--en-->
**Lemma** (`itFo-val`{.Agda}) The same holds for the formula: a value `v`{.Agda} that satisfies `itFo`{.Agda} at the numeral `nn k`{.Agda} has the underlying set of `it k`{.Agda}. By `itFo-out`{.Agda} the satisfaction provides a correct table, in the sense of the sheaf existential, and `corr-val`{.Agda} finishes the proof under `recPath`{.Agda}.
<!--zh-->
**引理** (`itFo-val`{.Agda}) 对公式也是如此：在数码 `nn k`{.Agda} 处满足 `itFo`{.Agda} 的值 `v`{.Agda}，其底层集合就是 `it k`{.Agda} 的底层集合。由 `itFo-out`{.Agda}，该满足在层化存在量化的意义下给出一张正确的表，再在 `recPath`{.Agda} 之下用 `corr-val`{.Agda} 完成证明。
<!--ja-->
**補題** (`itFo-val`{.Agda}) 論理式についても同じことが成り立つ。数項 `nn k`{.Agda} で `itFo`{.Agda} を満たす値 `v`{.Agda} の基礎となる集合は、`it k`{.Agda} のそれである。`itFo-out`{.Agda} により、充足は層化存在量化の意味で正しい表を与えるので、`recPath`{.Agda} の下で `corr-val`{.Agda} が証明を完成する。
<!--/-->

```agda
  itFo-val : (k : ℕ) (v : S) → ⟨ (v ∷ nn k ∷ []) ⊨ itFo ⟩♯ → v .fst ≡ (it k) .fst
  itFo-val k v h = recPath (v .fst) ((it k) .fst)
    (λ { (F , (hc , hv)) → corr-val F hc k v hv }) (itFo-out v (nn k) h)
```

<!--en-->
## Finite tables in the universe

It remains to show that the formula has a value at each numeral. For each `n`{.Agda} we construct a correct table inside the universe that records `it k`{.Agda} at `nn k`{.Agda} for every `k ≤ n`{.Agda}. The table is the finite set of the entries for `k`{.Agda} from zero to `n`{.Agda}, where the entry for `k`{.Agda} is the ordered pair of `nn k`{.Agda} and `it k`{.Agda}. A finite set of elements of the universe is constructible once its elements lie in one stage, and we need one stage that serves every `n`{.Agda}. So we bound all entries at once.

The entry for `k`{.Agda} is the internal pair of the numeral and the iterate.
<!--zh-->
## 宇宙中的有限表

剩下要证明公式在每个数码处都有值。对每个 `n`{.Agda}，我们在宇宙内部构造一张正确的表，它对每个 `k ≤ n`{.Agda} 在 `nn k`{.Agda} 处记录 `it k`{.Agda}。这张表是 `k`{.Agda} 从 0 到 `n`{.Agda} 的各条目所成的有限集，其中 `k`{.Agda} 对应的条目是 `nn k`{.Agda} 与 `it k`{.Agda} 的有序对。宇宙中元素的有限集一旦其元素都落在同一个[层]{.term-ref #stage}中，就是可构造的，而我们需要一个对每个 `n`{.Agda} 都适用的[层]{.term-ref #stage}。所以我们一次性界定全部条目。

`k`{.Agda} 对应的条目是数码与迭代的内部有序对。
<!--ja-->
## 宇宙における有限表

残るのは、論理式が各数項で値をもつことを示すことである。各 `n`{.Agda} について、宇宙の内部に、すべての `k ≤ n`{.Agda} で `nn k`{.Agda} に `it k`{.Agda} を記録する正しい表を構成する。表は `k`{.Agda} が 0 から `n`{.Agda} までの項目のなす有限集合であり、`k`{.Agda} に対する項目は `nn k`{.Agda} と `it k`{.Agda} の順序対である。宇宙の要素からなる有限集合は、その要素が一つの段階に入っていれば構成可能であり、すべての `n`{.Agda} に通用する段階が一つ要る。そこですべての項目を一度に有界にする。

`k`{.Agda} に対する項目は、数項と反復の内部の順序対である。
<!--/-->

```agda
  private
    e : ℕ → S
    e k = prʟ (nn k) (it k)
```

<!--en-->
Each entry belongs to some stage of the constructible hierarchy: `stage`{.Agda} gives the index of a stage that contains it, an ordinal by `stage-ord`{.Agda}. The entries are indexed by the lifted natural numbers, a small type, so the bounding principle `boundingOrd`{.Agda} yields one ordinal above all these indices.
<!--zh-->
每个条目都属于可构造层级的某个[层]{.term-ref #stage}：`stage`{.Agda} 给出包含它的[层]{.term-ref #stage}的索引，由 `stage-ord`{.Agda} 它是序数。条目由提升后的自然数索引，这是一个小类型，所以上界原理 `boundingOrd`{.Agda} 给出一个高于所有这些索引的序数。
<!--ja-->
各項目は構成可能階層のある段階に属する。`stage`{.Agda} はそれを含む段階の添字を与え、`stage-ord`{.Agda} によりそれは順序数である。項目は持ち上げた自然数で添字づけられ、これは小さな型なので、上界の原理 `boundingOrd`{.Agda} が、これらすべての添字より上にある順序数を一つ与える。
<!--/-->

```agda
  private
    entryStages = boundingOrd (Lift {ℓ-zero} {ℓ} ℕ)
      (λ k → stage ((e (lower k)) .fst) (e (lower k) .snd))
      (λ k → stage-ord ((e (lower k)) .fst) (e (lower k) .snd))
```

<!--en-->
We name this bound `entryBound`{.Agda}, with its certificate `entryBound-ord`{.Agda}. No leastness is needed: any ordinal above the entry stages will do. The point of the name is that every finite table, whatever its length, is built within the same stage.
<!--zh-->
我们把这个上界命名为 `entryBound`{.Agda}，其证书是 `entryBound-ord`{.Agda}。不需要最小性：任何高于各条目所在[层]{.term-ref #stage}的序数都行。命名的意义在于，无论长度如何，每张有限表都在同一个[层]{.term-ref #stage}中构造。
<!--ja-->
この上界を `entryBound`{.Agda} と名づけ、その証明書を `entryBound-ord`{.Agda} とする。最小性は要らず、項目の段階より上にある順序数なら何でもよい。名づける意味は、長さによらずすべての有限表が同じ段階の中で作られることにある。
<!--/-->

```agda
    entryBound : V♯
    entryBound = entryStages .fst

    entryBound-ord : IsOrd entryBound
    entryBound-ord = entryStages .snd .fst
```

<!--en-->
Every entry belongs to the stage `Lset entryBound`{.Agda}: it belongs to the stage at its own index by `stage-mem`{.Agda}, and `Lset-mono`{.Agda} carries this membership along the comparison supplied by `boundingOrd`{.Agda}.
<!--zh-->
每个条目都属于[层]{.term-ref #stage} `Lset entryBound`{.Agda}：由 `stage-mem`{.Agda}，它属于自己索引所在的[层]{.term-ref #stage}，而 `Lset-mono`{.Agda} 沿 `boundingOrd`{.Agda} 提供的比较把这个成员关系带上去。
<!--ja-->
どの項目も段階 `Lset entryBound`{.Agda} に属する。`stage-mem`{.Agda} により、項目は自分の添字の段階に属し、`Lset-mono`{.Agda} が `boundingOrd`{.Agda} の与える比較に沿ってこの帰属を持ち上げる。
<!--/-->

```agda
    entry-in-bound : (k : ℕ) → (e k) .fst ∈ᵗ Lset entryBound
    entry-in-bound k = Lset-mono (entryStages .snd .snd (lift k))
      (stage-mem ((e k) .fst) (e k .snd))
```

<!--en-->
**Definition** (`Fn`{.Agda}) For each `n`{.Agda}, the table `Fn n`{.Agda} is the finite set `finSet (suc n)`{.Agda} of the entries for the indices from zero to `n`{.Agda}, indexed by `Fin (suc n)`{.Agda} lifted to level `ℓ`{.Agda}. Its constructibility is `FinOf.finSetL`{.Agda} at the common bound, which asks only that each entry lie in `Lset entryBound`{.Agda}. So `Fn n`{.Agda} is an element of `S`{.Agda}.
<!--zh-->
**定义** (`Fn`{.Agda}) 对每个 `n`{.Agda}，表 `Fn n`{.Agda} 是索引从 0 到 `n`{.Agda} 的各条目所成的有限集 `finSet (suc n)`{.Agda}，由提升到等级 `ℓ`{.Agda} 的 `Fin (suc n)`{.Agda} 索引。它的可构造性是 `FinOf.finSetL`{.Agda} 在公共上界处的结论，只要求每个条目属于 `Lset entryBound`{.Agda}。因此 `Fn n`{.Agda} 是 `S`{.Agda} 的元素。
<!--ja-->
**定義** (`Fn`{.Agda}) 各 `n`{.Agda} について、表 `Fn n`{.Agda} は添字が 0 から `n`{.Agda} までの項目のなす有限集合 `finSet (suc n)`{.Agda} であり、レベル `ℓ`{.Agda} へ持ち上げた `Fin (suc n)`{.Agda} で添字づけられる。その構成可能性は共通の上界での `FinOf.finSetL`{.Agda} であり、各項目が `Lset entryBound`{.Agda} に属することだけを要求する。したがって `Fn n`{.Agda} は `S`{.Agda} の要素である。
<!--/-->

```agda
  Fn : ℕ → S
  Fn n = finSet (suc n) (λ i → (e (toℕ i)) .fst) ,
    FinOf.finSetL entryBound entryBound-ord
      (suc n) (λ i → (e (toℕ i)) .fst) (λ i → entry-in-bound (toℕ i))
```

<!--en-->
**Lemma** (`Fn-in`{.Agda}) If `k ≤ n`{.Agda}, the table `Fn n`{.Agda} records `it k`{.Agda} at `nn k`{.Agda}. The entry is the member with the index `fromℕ' (suc n) k`{.Agda}, which exists because `k < suc n`{.Agda}, and `toFromId'`{.Agda} shows that this index returns `k`{.Agda}. Then `finSet-in`{.Agda} gives the membership, and `prʟ-fst`{.Agda} identifies the internal pair with the ambient pair.
<!--zh-->
**引理** (`Fn-in`{.Agda}) 若 `k ≤ n`{.Agda}，则表 `Fn n`{.Agda} 在 `nn k`{.Agda} 处记录 `it k`{.Agda}。该条目是索引为 `fromℕ' (suc n) k`{.Agda} 的元素，这个索引存在是因为 `k < suc n`{.Agda}，而 `toFromId'`{.Agda} 说明这个索引还原为 `k`{.Agda}。然后 `finSet-in`{.Agda} 给出成员关系，`prʟ-fst`{.Agda} 把内部有序对等同于外围有序对。
<!--ja-->
**補題** (`Fn-in`{.Agda}) `k ≤ n`{.Agda} なら、表 `Fn n`{.Agda} は `nn k`{.Agda} に `it k`{.Agda} を記録する。この項目は添字 `fromℕ' (suc n) k`{.Agda} をもつ要素であり、`k < suc n`{.Agda} なのでこの添字は存在し、`toFromId'`{.Agda} がこの添字が `k`{.Agda} に戻ることを示す。そして `finSet-in`{.Agda} が帰属を与え、`prʟ-fst`{.Agda} が内部の順序対を周囲の順序対と同一視する。
<!--/-->

```agda
  Fn-in : (n k : ℕ) → k ≤ n → Holds (Fn n) (nn k) (it k)
  Fn-in n k p = subst (λ w → w ∈ᵗ (Fn n) .fst) (prʟ-fst (nn k) (it k))
    (finSet-in (suc n) (λ i → (e (toℕ i)) .fst) ((e k) .fst)
      ∣ fromℕ' (suc n) k (suc-≤-suc p)
      , cong (λ j → (e j) .fst) (toFromId' (suc n) k (suc-≤-suc p)) ∣♯)
```

<!--en-->
**Lemma** (`Fn-out`{.Agda}) Conversely, a member of `Fn n`{.Agda} is, in the sense of the sheaf existential, the ambient pair of `# k`{.Agda} and the underlying set of `it k`{.Agda} for some `k ≤ n`{.Agda}. The lemma `finSet-out`{.Agda} gives an index `i`{.Agda}. Its number `toℕ i`{.Agda} is below `suc n`{.Agda} by `toℕ<n`{.Agda}, and `prʟ-fst`{.Agda} identifies the entry with the ambient pair.
<!--zh-->
**引理** (`Fn-out`{.Agda}) 反过来，`Fn n`{.Agda} 的元素在层化存在量化的意义下，是某个 `k ≤ n`{.Agda} 对应的 `# k`{.Agda} 与 `it k`{.Agda} 的底层集合所成的外围有序对。引理 `finSet-out`{.Agda} 给出一个下标 `i`{.Agda}。由 `toℕ<n`{.Agda}，它的编号 `toℕ i`{.Agda} 小于 `suc n`{.Agda}，而 `prʟ-fst`{.Agda} 把该条目等同于外围有序对。
<!--ja-->
**補題** (`Fn-out`{.Agda}) 逆に、`Fn n`{.Agda} の要素は、層化存在量化の意味で、ある `k ≤ n`{.Agda} についての `# k`{.Agda} と `it k`{.Agda} の基礎となる集合の周囲の順序対である。補題 `finSet-out`{.Agda} が添字 `i`{.Agda} を与える。`toℕ<n`{.Agda} により、その番号 `toℕ i`{.Agda} は `suc n`{.Agda} より小さく、`prʟ-fst`{.Agda} がこの項目を周囲の順序対と同一視する。
<!--/-->

```agda
  Fn-out : (n : ℕ) (y : S) → y .fst ∈ᵗ (Fn n) .fst
         → ∥ Σ[ k ∶ ℕ ] ((k ≤ n) × (y .fst ≡ pr (# k) ((it k) .fst))) ∥♯[ ℓ ]
  Fn-out n y h = map♯ (λ { (i , q) → toℕ i
    , (pred-≤-pred (toℕ<n i) , sym q ∙ prʟ-fst (nn (toℕ i)) (it (toℕ i))) })
    (finSet-out (suc n) (λ i → (e (toℕ i)) .fst) (y .fst) h)
```

<!--en-->
**Lemma** (`Fn-pair`{.Agda}) If `Fn n`{.Agda} records `v`{.Agda} at `x`{.Agda}, then, in the sense of the sheaf existential, some `k ≤ n`{.Agda} has the numeral `# k`{.Agda} as the underlying set of `x`{.Agda} and the underlying set of `it k`{.Agda} as that of `v`{.Agda}. We apply `Fn-out`{.Agda} to the pair `prʟ x v`{.Agda} and separate its two components by the injectivity `pr-inj`{.Agda} of the Kuratowski pair.
<!--zh-->
**引理** (`Fn-pair`{.Agda}) 若 `Fn n`{.Agda} 在 `x`{.Agda} 处记录 `v`{.Agda}，则在层化存在量化的意义下，存在 `k ≤ n`{.Agda}，使 `x`{.Agda} 的底层集合是数码 `# k`{.Agda}，`v`{.Agda} 的底层集合是 `it k`{.Agda} 的底层集合。我们把 `Fn-out`{.Agda} 应用于有序对 `prʟ x v`{.Agda}，并用 Kuratowski 有序对的单射性 `pr-inj`{.Agda} 分开它的两个分量。
<!--ja-->
**補題** (`Fn-pair`{.Agda}) `Fn n`{.Agda} が `x`{.Agda} に `v`{.Agda} を記録するなら、層化存在量化の意味で、ある `k ≤ n`{.Agda} が存在して、`x`{.Agda} の基礎となる集合は数項 `# k`{.Agda} であり、`v`{.Agda} の基礎となる集合は `it k`{.Agda} のそれである。`Fn-out`{.Agda} を対 `prʟ x v`{.Agda} に適用し、Kuratowski 順序対の単射性 `pr-inj`{.Agda} で二つの成分を分ける。
<!--/-->

```agda
  Fn-pair : (n : ℕ) (x v : S) → Holds (Fn n) x v
          → ∥ Σ[ k ∶ ℕ ] ((k ≤ n) × ((x .fst ≡ # k) × (v .fst ≡ (it k) .fst))) ∥♯[ ℓ ]
  Fn-pair n x v h = map♯ (λ { (k , (p , q)) → k , (p , pr-inj (sym (prʟ-fst x v) ∙ q)) })
    (Fn-out n (prʟ x v) (subst (λ w → w ∈ᵗ (Fn n) .fst) (sym (prʟ-fst x v)) h))
```

<!--en-->
**Theorem** (`Fn-correct`{.Agda}) Every table `Fn n`{.Agda} is correct. The three clauses are proved in turn in a local block, and each begins by reading its entries with `Fn-pair`{.Agda}.
<!--zh-->
**定理** (`Fn-correct`{.Agda}) 每张表 `Fn n`{.Agda} 都是正确的。三个子句在一个局部块中依次证明，每个都从用 `Fn-pair`{.Agda} 读取其条目开始。
<!--ja-->
**定理** (`Fn-correct`{.Agda}) どの表 `Fn n`{.Agda} も正しい。三つの節は局所ブロックの中で順に証明され、どれも `Fn-pair`{.Agda} で項目を読むことから始まる。
<!--/-->

```agda
  Fn-correct : (n : ℕ) → Correct (Fn n)
  Fn-correct n = zeroC , (stepC , downC)
    where
```

<!--en-->
**Proof** The clause `Zero`{.Agda}. A value `v`{.Agda} recorded at `nn 0`{.Agda} comes with a number `k`{.Agda} such that `# 0`{.Agda} equals `# k`{.Agda} and `v`{.Agda} is `it k`{.Agda}. The injectivity `#-inj`{.Agda} of numerals gives `k = 0`{.Agda}, and `it 0`{.Agda} is `a`{.Agda}.
<!--zh-->
**证明** 子句 `Zero`{.Agda}。在 `nn 0`{.Agda} 处记录的值 `v`{.Agda} 附带一个编号 `k`{.Agda}，使 `# 0`{.Agda} 等于 `# k`{.Agda}，并且 `v`{.Agda} 是 `it k`{.Agda}。数码的单射性 `#-inj`{.Agda} 给出 `k = 0`{.Agda}，而 `it 0`{.Agda} 就是 `a`{.Agda}。
<!--ja-->
**証明** 節 `Zero`{.Agda}。`nn 0`{.Agda} に記録された値 `v`{.Agda} には番号 `k`{.Agda} が付いており、`# 0`{.Agda} は `# k`{.Agda} に等しく、`v`{.Agda} は `it k`{.Agda} である。数項の単射性 `#-inj`{.Agda} が `k = 0`{.Agda} を与え、`it 0`{.Agda} は `a`{.Agda} である。
<!--/-->

```agda
    zeroC : Zero (Fn n)
    zeroC v h = recPath (v .fst) (a .fst)

      (λ { (k , (_ , (ex , ev))) → ev ∙ cong (λ j → (it j) .fst) (sym (#-inj 0 k ex)) })
      (Fn-pair n (nn 0) v h)
```

<!--en-->
The clause `Step`{.Agda}. Let the table record `v`{.Agda} at `x`{.Agda} and `v'`{.Agda} at `x'`{.Agda}, with `s`{.Agda} the equation saying that `x'`{.Agda} is the successor of `x`{.Agda}. The goal is a truth value of the universe, hence a null proposition, so `recΩ`{.Agda} eliminates the sheaf existentials that `Fn-pair`{.Agda} provides for the two entries. We start with the entry `(x, v)`{.Agda}.
<!--zh-->
子句 `Step`{.Agda}。设表在 `x`{.Agda} 处记录 `v`{.Agda}，在 `x'`{.Agda} 处记录 `v'`{.Agda}，并设 `s`{.Agda} 是说明 `x'`{.Agda} 为 `x`{.Agda} 的后继的等式。目标是宇宙的真值，因而是零化命题，所以 `recΩ`{.Agda} 可以消去 `Fn-pair`{.Agda} 为两个条目提供的层化存在量化。我们先处理条目 `(x, v)`{.Agda}。
<!--ja-->
節 `Step`{.Agda}。表が `x`{.Agda} に `v`{.Agda} を、`x'`{.Agda} に `v'`{.Agda} を記録し、`s`{.Agda} を `x'`{.Agda} が `x`{.Agda} の後者であることを表す等式とする。ゴールは宇宙の真理値であり、したがって零化命題なので、`recΩ`{.Agda} は `Fn-pair`{.Agda} が二つの項目について与える層化存在量化を除去できる。まず項目 `(x, v)`{.Agda} から始める。
<!--/-->

```agda
    stepC : Step (Fn n)
    stepC x v x' v' hxv hx'v' s = recΩ ((v' ∷ v ∷ []) ⊨ stepFo) outer (Fn-pair n x v hxv)
      where
      outer : Σ[ k ∶ ℕ ] ((k ≤ n) × ((x .fst ≡ # k) × (v .fst ≡ (it k) .fst)))
            → ⟨ (v' ∷ v ∷ []) ⊨ stepFo ⟩♯
```

<!--en-->
The first reading gives a number `k`{.Agda} with `x`{.Agda} equal to `# k`{.Agda} and `v`{.Agda} equal to `it k`{.Agda}. The second, for the entry `(x', v')`{.Agda}, gives a number `k'`{.Agda} with `x'`{.Agda} equal to `# k'`{.Agda} and `v'`{.Agda} equal to `it k'`{.Agda}.
<!--zh-->
第一次读取给出编号 `k`{.Agda}，使 `x`{.Agda} 等于 `# k`{.Agda}，`v`{.Agda} 等于 `it k`{.Agda}。第二次针对条目 `(x', v')`{.Agda}，给出编号 `k'`{.Agda}，使 `x'`{.Agda} 等于 `# k'`{.Agda}，`v'`{.Agda} 等于 `it k'`{.Agda}。
<!--ja-->
最初の読み取りは、`x`{.Agda} が `# k`{.Agda} に、`v`{.Agda} が `it k`{.Agda} に等しい番号 `k`{.Agda} を与える。二つ目は項目 `(x', v')`{.Agda} についてのもので、`x'`{.Agda} が `# k'`{.Agda} に、`v'`{.Agda} が `it k'`{.Agda} に等しい番号 `k'`{.Agda} を与える。
<!--/-->

```agda
      outer (k , (_ , (ex , ev))) = recΩ ((v' ∷ v ∷ []) ⊨ stepFo) inner (Fn-pair n x' v' hx'v')
        where
        inner : Σ[ k' ∶ ℕ ] ((k' ≤ n) × ((x' .fst ≡ # k') × (v' .fst ≡ (it k') .fst)))
              → ⟨ (v' ∷ v ∷ []) ⊨ stepFo ⟩♯
```

<!--en-->
With both readings in hand, `v'`{.Agda} is `it (suc k)`{.Agda} and `v`{.Agda} is `it k`{.Agda}. The hypothesis `defines`{.Agda} says that `step (it k)`{.Agda} satisfies the step formula at the input `it k`{.Agda}, so it suffices to move the output and the input along these two equations. The function `subst2`{.Agda} does this, with the equations of underlying sets promoted to equations in `S`{.Agda} by `L≡`{.Agda}.
<!--zh-->
有了两次读取，`v'`{.Agda} 是 `it (suc k)`{.Agda}，`v`{.Agda} 是 `it k`{.Agda}。假设 `defines`{.Agda} 说明 `step (it k)`{.Agda} 在输入 `it k`{.Agda} 处满足步骤公式，所以只需沿这两条等式移动输出与输入。函数 `subst2`{.Agda} 完成这一点，其中底层集合的等式由 `L≡`{.Agda} 提升为 `S`{.Agda} 中的等式。
<!--ja-->
二つの読み取りが得られれば、`v'`{.Agda} は `it (suc k)`{.Agda}、`v`{.Agda} は `it k`{.Agda} である。仮定 `defines`{.Agda} は `step (it k)`{.Agda} が入力 `it k`{.Agda} で操作の論理式を満たすことを述べるので、出力と入力をこの二つの等式に沿って動かせば十分である。それを行うのが `subst2`{.Agda} であり、基礎となる集合の等式は `L≡`{.Agda} によって `S`{.Agda} の等式に持ち上げられる。
<!--/-->

```agda
        inner (k' , (_ , (ex' , ev'))) =

          subst2 (λ p q → ⟨ (p ∷ q ∷ []) ⊨ stepFo ⟩♯)
            (L≡ (sym (ev' ∙ cong (λ j → (it j) .fst) k'≡)))
            (L≡ (sym ev))
            (defines (it k))
```

<!--en-->
The number `k'`{.Agda} is `suc k`{.Agda}. The equations `x' = # k'`{.Agda}, `s`{.Agda} and `x = # k`{.Agda} give `# k'`{.Agda} equal to `sucV (# k)`{.Agda}, which is `# (suc k)`{.Agda}, and `#-inj`{.Agda} concludes.
<!--zh-->
编号 `k'`{.Agda} 就是 `suc k`{.Agda}。等式 `x' = # k'`{.Agda}、`s`{.Agda} 与 `x = # k`{.Agda} 给出 `# k'`{.Agda} 等于 `sucV (# k)`{.Agda}，即 `# (suc k)`{.Agda}，再由 `#-inj`{.Agda} 得出结论。
<!--ja-->
番号 `k'`{.Agda} は `suc k`{.Agda} である。等式 `x' = # k'`{.Agda}、`s`{.Agda}、`x = # k`{.Agda} から、`# k'`{.Agda} は `sucV (# k)`{.Agda}、すなわち `# (suc k)`{.Agda} に等しく、`#-inj`{.Agda} が結論を与える。
<!--/-->

```agda
          where

          k'≡ : k' ≡ suc k
          k'≡ = #-inj k' (suc k) (sym ex' ∙ s ∙ cong sucV ex)
```

<!--en-->
The clause `Down`{.Agda}. Let the table record `v'`{.Agda} at `x'`{.Agda} and let `x`{.Agda} be a member of `x'`{.Agda}. The lemma `Fn-pair`{.Agda} shows, in the sense of the sheaf existential, that `x'`{.Agda} is `# k'`{.Agda} for some `k' ≤ n`{.Agda}. The goal is again a sheaf existential, so `bind♯`{.Agda} continues from this reading.
<!--zh-->
子句 `Down`{.Agda}。设表在 `x'`{.Agda} 处记录 `v'`{.Agda}，并设 `x`{.Agda} 是 `x'`{.Agda} 的元素。引理 `Fn-pair`{.Agda} 在层化存在量化的意义下说明，对某个 `k' ≤ n`{.Agda}，`x'`{.Agda} 是 `# k'`{.Agda}。目标仍是层化存在量化，所以 `bind♯`{.Agda} 从这次读取继续。
<!--ja-->
節 `Down`{.Agda}。表が `x'`{.Agda} に `v'`{.Agda} を記録し、`x`{.Agda} が `x'`{.Agda} の要素であるとする。補題 `Fn-pair`{.Agda} は、層化存在量化の意味で、ある `k' ≤ n`{.Agda} について `x'`{.Agda} が `# k'`{.Agda} であることを示す。ゴールもまた層化存在量化なので、`bind♯`{.Agda} がこの読み取りから先へ進む。
<!--/-->

```agda
    downC : Down (Fn n)
    downC x' v' x h m = bind♯ (Fn-pair n x' v' h) outer
      where
      outer : Σ[ k' ∶ ℕ ] ((k' ≤ n) × ((x' .fst ≡ # k') × (v' .fst ≡ (it k') .fst)))
            → ∥ Σ[ v ∶ S ] Holds (Fn n) x v ∥♯[ ℓ ]
```

<!--en-->
A member `x`{.Agda} of `# k'`{.Agda} is a numeral `# j`{.Agda} with `j < k'`{.Agda}, in the sense of the sheaf existential, by `∈#-elim`{.Agda}. Then `j ≤ n`{.Agda}, so the entry for `j`{.Agda} lies in `Fn n`{.Agda} by `Fn-in`{.Agda}, and `it j`{.Agda} is the value recorded at `x`{.Agda}.
<!--zh-->
由 `∈#-elim`{.Agda}，`# k'`{.Agda} 的元素 `x`{.Agda} 在层化存在量化的意义下是数码 `# j`{.Agda}，其中 `j < k'`{.Agda}。于是 `j ≤ n`{.Agda}，所以 `j`{.Agda} 对应的条目由 `Fn-in`{.Agda} 属于 `Fn n`{.Agda}，而 `it j`{.Agda} 就是在 `x`{.Agda} 处记录的值。
<!--ja-->
`∈#-elim`{.Agda} により、`# k'`{.Agda} の要素 `x`{.Agda} は、層化存在量化の意味で `j < k'`{.Agda} を満たす数項 `# j`{.Agda} である。すると `j ≤ n`{.Agda} なので、`j`{.Agda} に対する項目は `Fn-in`{.Agda} により `Fn n`{.Agda} に属し、`it j`{.Agda} が `x`{.Agda} に記録された値である。
<!--/-->

```agda
      outer (k' , (p' , (ex' , _))) = map♯
        (λ { (j , (j< , ej)) → it j
           , subst (λ t → pr t ((it j) .fst) ∈ᵗ (Fn n) .fst) (sym ej)
               (Fn-in n j (≤-trans (<-weaken j<) p')) })
        (∈#-elim k' (x .fst) (subst (λ w → x .fst ∈ᵗ w) ex' m))
```

<!--en-->
**Lemma** (`it-graph`{.Agda}) Every iterate satisfies the formula at its own numeral. The table `Fn k`{.Agda} is correct by `Fn-correct`{.Agda} and records `it k`{.Agda} at `nn k`{.Agda} by `Fn-in`{.Agda}, so `itFo-in`{.Agda} applies. Each numeral thus has its own table.
<!--zh-->
**引理** (`it-graph`{.Agda}) 每个迭代在自己的数码处满足该公式。表 `Fn k`{.Agda} 由 `Fn-correct`{.Agda} 是正确的，并由 `Fn-in`{.Agda} 在 `nn k`{.Agda} 处记录 `it k`{.Agda}，所以 `itFo-in`{.Agda} 适用。于是每个数码都有它自己的表。
<!--ja-->
**補題** (`it-graph`{.Agda}) 各反復は、自分の数項で論理式を満たす。表 `Fn k`{.Agda} は `Fn-correct`{.Agda} により正しく、`Fn-in`{.Agda} により `nn k`{.Agda} に `it k`{.Agda} を記録するので、`itFo-in`{.Agda} が適用できる。こうして各数項にはそれ自身の表がある。
<!--/-->

```agda
  it-graph : (k : ℕ) → ⟨ (it k ∷ nn k ∷ []) ⊨ itFo ⟩♯
  it-graph k = itFo-in (it k) (nn k) (Fn k) (Fn-correct k) (Fn-in k k ≤-refl)
```

<!--en-->
**Definition** (`Num`{.Agda}) A numeral representation of an element `q`{.Agda} is a natural number `k`{.Agda} together with the equation `nn k ≡ q`{.Agda}.
<!--zh-->
**定义** (`Num`{.Agda}) 元素 `q`{.Agda} 的数码表示，是一个自然数 `k`{.Agda} 连同等式 `nn k ≡ q`{.Agda}。
<!--ja-->
**定義** (`Num`{.Agda}) 要素 `q`{.Agda} の数項表示とは、自然数 `k`{.Agda} と等式 `nn k ≡ q`{.Agda} の組である。
<!--/-->

```agda
  Num : S → Type (ℓ-suc ℓ)
  Num q = Σ[ k ∶ ℕ ] (nn k ≡ q)
```

<!--en-->
**Lemma** (`ω-num`{.Agda}) A member of the set `ωʟ`{.Agda} of internal natural numbers has a numeral representation only in the sense of the sheaf existential. This suffices for the uniqueness arguments below, whose conclusions are equations. The lemma `map♯`{.Agda} reads the index of the member as a natural number, and `L≡`{.Agda} promotes the equation.
<!--zh-->
**引理** (`ω-num`{.Agda}) 内部自然数集合 `ωʟ`{.Agda} 的元素只在层化存在量化的意义下才有数码表示。这对下面的唯一性论证已经足够，因为它们的结论都是等式。引理 `map♯`{.Agda} 把元素的索引读作自然数，`L≡`{.Agda} 提升其等式。
<!--ja-->
**補題** (`ω-num`{.Agda}) 内部の自然数の集合 `ωʟ`{.Agda} の要素は、層化存在量化の意味でのみ数項表示をもつ。これは以下の一意性の議論には十分であり、それらの結論は等式だからである。補題 `map♯`{.Agda} が要素の添字を自然数として読み、`L≡`{.Agda} が等式を持ち上げる。
<!--/-->

```agda
  ω-num : (q : S) → q .fst ∈ᵗ ωʟ .fst → ∥ Num q ∥♯[ ℓ ]
  ω-num q = map♯ (λ { (i , p) → lower i , L≡ p })
```

<!--en-->
## The recursion over ω

The formula `itFo`{.Agda} is now a total and single-valued relation on the internal natural numbers `ωʟ`{.Agda}, which is what a `Recursion`{.Agda} asks for. We package it as one in the private record `valR`{.Agda}.

**Construction** (`valR`{.Agda}) The domain of the recursion is `ωʟ`{.Agda}, and its graph is `itFo`{.Agda}.
<!--zh-->
## ω 上的递归

公式 `itFo`{.Agda} 现在是内部自然数 `ωʟ`{.Agda} 上的全域单值关系，这正是 `Recursion`{.Agda} 所要求的。我们把它打包成一个递归，即私有记录 `valR`{.Agda}。

**构造** (`valR`{.Agda}) 递归的论域是 `ωʟ`{.Agda}，图是 `itFo`{.Agda}。
<!--ja-->
## ω 上の再帰

論理式 `itFo`{.Agda} は、内部の自然数 `ωʟ`{.Agda} の上で全域的かつ一価な関係になった。これはまさに `Recursion`{.Agda} が要求するものである。そこで、これを再帰として、非公開のレコード `valR`{.Agda} にまとめる。

**構成** (`valR`{.Agda}) 再帰の論域は `ωʟ`{.Agda} であり、グラフは `itFo`{.Agda} である。
<!--/-->

```agda
  private
    valR : Recursion
    valR = record
      { dom   = ωʟ
      ; graph = itFo
```

<!--en-->
The third field, functionality, asks that at each `q`{.Agda} in the domain the type of values be contractible. The lemma `mereFunct`{.Agda} gives contractibility from a unique value known only in the sense of the sheaf existential, and that is what we have, since `q`{.Agda} is a numeral only in that sense by `ω-num`{.Agda}. So it suffices to provide a unique value for each numeral representation of `q`{.Agda}, which is the function `wit`{.Agda}.
<!--zh-->
第三个字段是函数性，要求在论域的每个 `q`{.Agda} 处，值的类型是可缩的。引理 `mereFunct`{.Agda} 能由仅在层化存在量化意义下已知的唯一值得到可缩性，而这正是我们手中所有的，因为由 `ω-num`{.Agda}，`q`{.Agda} 只在这个意义下是数码。所以只需对 `q`{.Agda} 的每个数码表示给出一个唯一的值，这就是函数 `wit`{.Agda}。
<!--ja-->
第三のフィールドである関数性は、論域の各 `q`{.Agda} で値の型が可縮であることを求める。補題 `mereFunct`{.Agda} は、層化存在量化の意味でしか知られていない一意な値から可縮性を与え、手元にあるのはまさにそれである。`ω-num`{.Agda} により、`q`{.Agda} はその意味でしか数項ではないからだ。そこで、`q`{.Agda} の各数項表示に対して一意な値を与えれば十分であり、それが関数 `wit`{.Agda} である。
<!--/-->

```agda
      ; funct = λ q q∈ → mereFunct itFo q (map♯ (wit q) (ω-num q q∈)) }
```

<!--en-->
The function `wit`{.Agda} states what is to be proved: a value `y`{.Agda} that satisfies `itFo`{.Agda} at `q`{.Agda}, and the fact that every other value that satisfies it equals `y`{.Agda}.
<!--zh-->
函数 `wit`{.Agda} 陈述要证明的内容：一个在 `q`{.Agda} 处满足 `itFo`{.Agda} 的值 `y`{.Agda}，以及任何其他满足它的值都等于 `y`{.Agda}。
<!--ja-->
関数 `wit`{.Agda} は証明すべきことを述べる。`q`{.Agda} で `itFo`{.Agda} を満たす値 `y`{.Agda} と、それを満たす他の値がどれも `y`{.Agda} に等しいことである。
<!--/-->

```agda
      where
      wit : (q : S) → Num q
          → Σ[ y ∶ S ] (⟨ (y ∷ q ∷ []) ⊨ itFo ⟩♯
                       × ((y' : S) → ⟨ (y' ∷ q ∷ []) ⊨ itFo ⟩♯ → y' ≡ y))
```

<!--en-->
For a representation `nn k ≡ q`{.Agda}, the value is `it k`{.Agda}. Its satisfaction at `nn k`{.Agda} is `it-graph k`{.Agda}, moved to `q`{.Agda} by `itFo-at`{.Agda}. A competing value is moved back to `nn k`{.Agda} in the same way and identified with `it k`{.Agda} by `itFo-val`{.Agda}.
<!--zh-->
对数码表示 `nn k ≡ q`{.Agda}，值是 `it k`{.Agda}。它在 `nn k`{.Agda} 处的满足是 `it-graph k`{.Agda}，由 `itFo-at`{.Agda} 移到 `q`{.Agda}。竞争的值以同样方式移回 `nn k`{.Agda}，并由 `itFo-val`{.Agda} 与 `it k`{.Agda} 等同。
<!--ja-->
数項表示 `nn k ≡ q`{.Agda} に対して、値は `it k`{.Agda} である。`nn k`{.Agda} での充足は `it-graph k`{.Agda} であり、`itFo-at`{.Agda} によって `q`{.Agda} へ移される。競合する値も同じようにして `nn k`{.Agda} へ戻され、`itFo-val`{.Agda} によって `it k`{.Agda} と同一視される。
<!--/-->

```agda
      wit q (k , eq) = it k
        , ( itFo-at (it k) eq (it-graph k)
          , λ y h → L≡ (itFo-val k y (itFo-at y (sym eq) h)) )
```

<!--en-->
Replacement for the recursion `valR`{.Agda} is available through the module `Of`{.Agda}, which we open under the name `VR`{.Agda}. It provides the set of values with its membership rules, and the uniqueness of the value at each index.
<!--zh-->
递归 `valR`{.Agda} 的替换由模块 `Of`{.Agda} 提供，我们以名字 `VR`{.Agda} 打开它。它给出值的集合及其成员关系规则，以及每个索引处值的唯一性。
<!--ja-->
再帰 `valR`{.Agda} に対する置換は、モジュール `Of`{.Agda} から得られる。これを名前 `VR`{.Agda} で開く。それは値の集合とその帰属の規則、および各添字での値の一意性を与える。
<!--/-->

```agda
    module VR = Of valR
```

<!--en-->
**Definition** (`values`{.Agda}) The set `values`{.Agda} is the replacement image of `ωʟ`{.Agda} under `itFo`{.Agda}: it collects the finite iterates, and a value attained at several numerals appears once. It is a set of values, not the indexed graph of a later section.
<!--zh-->
**定义** (`values`{.Agda}) 集合 `values`{.Agda} 是 `ωʟ`{.Agda} 在 `itFo`{.Agda} 之下的替换像：它收集各次有限迭代，在多个数码处取到的值只出现一次。它是值的集合，而不是后面一节中带索引的图。
<!--ja-->
**定義** (`values`{.Agda}) 集合 `values`{.Agda} は、`ωʟ`{.Agda} の `itFo`{.Agda} による置換像であり、有限回の反復を集める。複数の数項で取られる値は一度だけ現れる。これは値の集合であり、後の節の添字つきグラフではない。
<!--/-->

```agda
  values : S
  values = VR.table
```

<!--en-->
**Lemma** (`values-in`{.Agda}) Every iterate belongs to `values`{.Agda}. The numeral `nn n`{.Agda} lies in `ωʟ`{.Agda} by `#∈ω`{.Agda}, and `it-graph n`{.Agda} gives the satisfaction that `table-in`{.Agda} needs.
<!--zh-->
**引理** (`values-in`{.Agda}) 每个迭代都属于 `values`{.Agda}。数码 `nn n`{.Agda} 由 `#∈ω`{.Agda} 属于 `ωʟ`{.Agda}，而 `it-graph n`{.Agda} 给出 `table-in`{.Agda} 所需的满足。
<!--ja-->
**補題** (`values-in`{.Agda}) どの反復も `values`{.Agda} に属する。数項 `nn n`{.Agda} は `#∈ω`{.Agda} により `ωʟ`{.Agda} に属し、`it-graph n`{.Agda} が `table-in`{.Agda} の必要とする充足を与える。
<!--/-->

```agda
  values-in : (n : ℕ) → (it n) .fst ∈ᵗ values .fst
  values-in n = VR.table-in (nn n) (it n) (#∈ω n) (it-graph n)
```

<!--en-->
**Lemma** (`values-out`{.Agda}) Conversely, every member of `values`{.Agda} is, in the sense of the sheaf existential, the underlying set of some iterate. The rule `table-out`{.Agda} gives a numeral `q`{.Agda} in the domain at which the member satisfies the formula, `ω-num`{.Agda} reads `q`{.Agda} as `nn k`{.Agda}, and `itFo-val`{.Agda} identifies the member with `it k`{.Agda}.
<!--zh-->
**引理** (`values-out`{.Agda}) 反过来，`values`{.Agda} 的每个元素在层化存在量化的意义下都是某个迭代的底层集合。规则 `table-out`{.Agda} 给出论域中的数码 `q`{.Agda}，该元素在 `q`{.Agda} 处满足公式；`ω-num`{.Agda} 把 `q`{.Agda} 读作 `nn k`{.Agda}；`itFo-val`{.Agda} 把该元素与 `it k`{.Agda} 等同。
<!--ja-->
**補題** (`values-out`{.Agda}) 逆に、`values`{.Agda} のどの要素も、層化存在量化の意味で、ある反復の基礎となる集合である。規則 `table-out`{.Agda} は、その要素が論理式を満たす論域の数項 `q`{.Agda} を与え、`ω-num`{.Agda} が `q`{.Agda} を `nn k`{.Agda} として読み、`itFo-val`{.Agda} がその要素を `it k`{.Agda} と同一視する。
<!--/-->

```agda
  values-out : (y : S) → y .fst ∈ᵗ values .fst → ∥ Σ[ n ∶ ℕ ] (y .fst ≡ (it n) .fst) ∥♯[ ℓ ]
  values-out y hy = bind♯ (VR.table-out y hy)
    (λ { (q , (q∈ , h)) → map♯
      (λ { (k , eq) → k , itFo-val k y (itFo-at y (sym eq) h) }) (ω-num q q∈) })
```

<!--en-->
## The union of the iterates

The union of the value set collects every member that appears after finitely many steps.

**Definition** (`iterUnion`{.Agda}) The set `iterUnion`{.Agda} is the union `unionʟ values`{.Agda}, formed by the union operation of the universe.
<!--zh-->
## 迭代的并集

值集合的并集收集经有限步出现的每个元素。

**定义** (`iterUnion`{.Agda}) 集合 `iterUnion`{.Agda} 是并集 `unionʟ values`{.Agda}，由宇宙的并集运算构成。
<!--ja-->
## 反復の和集合

値の集合の和集合は、有限回の操作の後に現れるすべての要素を集める。

**定義** (`iterUnion`{.Agda}) 集合 `iterUnion`{.Agda} は和集合 `unionʟ values`{.Agda} であり、宇宙の和集合演算で作られる。
<!--/-->

```agda
  iterUnion : S
  iterUnion = unionʟ values
```

<!--en-->
**Lemma** (`iterUnion-in`{.Agda}) Every member of an iterate belongs to `iterUnion`{.Agda}. By `values-in`{.Agda} the iterate itself is a member of `values`{.Agda}, and `unionʟ-in`{.Agda} places each of its members in the union. This shows that `it n`{.Agda} is included in `iterUnion`{.Agda}, not that `it n`{.Agda} is a member of it.
<!--zh-->
**引理** (`iterUnion-in`{.Agda}) 迭代的每个元素都属于 `iterUnion`{.Agda}。由 `values-in`{.Agda}，迭代本身是 `values`{.Agda} 的元素，而 `unionʟ-in`{.Agda} 把它的每个元素放进并集。这说明 `it n`{.Agda} 包含于 `iterUnion`{.Agda}，而不是说 `it n`{.Agda} 是它的元素。
<!--ja-->
**補題** (`iterUnion-in`{.Agda}) 反復の各要素は `iterUnion`{.Agda} に属する。`values-in`{.Agda} により反復自身が `values`{.Agda} の要素であり、`unionʟ-in`{.Agda} がその各要素を和集合に入れる。これは `it n`{.Agda} が `iterUnion`{.Agda} に含まれることを示すのであって、`it n`{.Agda} がその要素であることを示すのではない。
<!--/-->

```agda
  iterUnion-in : (n : ℕ) (z : S) → z .fst ∈ᵗ (it n) .fst → z .fst ∈ᵗ iterUnion .fst
  iterUnion-in n z hz = unionʟ-in values z (it n) (values-in n) hz
```

<!--en-->
**Lemma** (`iterUnion-out`{.Agda}) Conversely, every member of the union lies, in the sense of the sheaf existential, in some iterate. The lemma `unionʟ-out`{.Agda} gives an intermediate set `B`{.Agda} in `values`{.Agda} with `z`{.Agda} among its members. The transitivity `isL-trans`{.Agda} of the universe supplies the proof of constructibility that turns `B`{.Agda} into an element of `S`{.Agda}, and `values-out`{.Agda} identifies it with some `it n`{.Agda}.
<!--zh-->
**引理** (`iterUnion-out`{.Agda}) 反过来，并集的每个元素在层化存在量化的意义下属于某个迭代。引理 `unionʟ-out`{.Agda} 给出 `values`{.Agda} 中的一个中间集合 `B`{.Agda}，`z`{.Agda} 属于它。宇宙的传递性 `isL-trans`{.Agda} 提供可构造性证明，使 `B`{.Agda} 成为 `S`{.Agda} 的元素，再由 `values-out`{.Agda} 把它与某个 `it n`{.Agda} 等同。
<!--ja-->
**補題** (`iterUnion-out`{.Agda}) 逆に、和集合のどの要素も、層化存在量化の意味で、ある反復に属する。補題 `unionʟ-out`{.Agda} は、`z`{.Agda} をその要素にもつ `values`{.Agda} の中間の集合 `B`{.Agda} を与える。宇宙の推移性 `isL-trans`{.Agda} が構成可能性の証明を供給して `B`{.Agda} を `S`{.Agda} の要素にし、`values-out`{.Agda} がそれをある `it n`{.Agda} と同一視する。
<!--/-->

```agda
  iterUnion-out : (z : S) → z .fst ∈ᵗ iterUnion .fst → ∥ Σ[ n ∶ ℕ ] (z .fst ∈ᵗ (it n) .fst) ∥♯[ ℓ ]
  iterUnion-out z h = bind♯ (unionʟ-out values z h)
    (λ { (B , (hB , hz)) → map♯
      (λ { (n , eB) → n , subst (λ w → z .fst ∈ᵗ w) eB hz })
      (values-out (B , isL-trans {x = values .fst} {y = B} hB (values .snd)) hB) })
```

<!--en-->
## The indexed graph

The set `values`{.Agda} forgets at which numeral each value occurs. The graph of the iteration keeps this information, since it records the iterate at each numeral. The same recursion `valR`{.Agda} determines it: the module `Graph`{.Agda} of the construction of recursion graphs collects the ordered pairs of an input and its value into a set `F`{.Agda}, with the membership rules `F-in`{.Agda} and `F-out`{.Agda}.
<!--zh-->
## 带索引的图

集合 `values`{.Agda} 忘记了每个值出现在哪个数码处。迭代的图保留了这一信息，因为它在每个数码处记录相应的迭代。同一个递归 `valR`{.Agda} 决定了它：递归之图的构造中的模块 `Graph`{.Agda} 把输入及其值的有序对收集成集合 `F`{.Agda}，并带有成员关系规则 `F-in`{.Agda} 与 `F-out`{.Agda}。
<!--ja-->
## 添字つきグラフ

集合 `values`{.Agda} は、各値がどの数項で現れるかを忘れている。反復のグラフは、各数項での反復を記録するので、この情報を保つ。同じ再帰 `valR`{.Agda} がそれを決める。再帰のグラフの構成にあるモジュール `Graph`{.Agda} が、入力とその値の順序対を集合 `F`{.Agda} に集め、帰属の規則 `F-in`{.Agda} と `F-out`{.Agda} を与える。
<!--/-->

```agda
  private module TR = RecursionGraph valR using ( F; F-in; F-out )
```

<!--en-->
**Definition** (`iter`{.Agda}) The indexed graph `iter`{.Agda} is this set `F`{.Agda}.
<!--zh-->
**定义** (`iter`{.Agda}) 带索引的图 `iter`{.Agda} 就是这个集合 `F`{.Agda}。
<!--ja-->
**定義** (`iter`{.Agda}) 添字つきグラフ `iter`{.Agda} は、この集合 `F`{.Agda} である。
<!--/-->

```agda
  iter : S
  iter = TR.F
```

<!--en-->
**Lemma** (`iter-in`{.Agda}) Every pair of a numeral and the corresponding iterate is a member of `iter`{.Agda}. The rule `F-in`{.Agda} gives the pair of `nn n`{.Agda} with the value of the recursion at `nn n`{.Agda}, and the uniqueness `val-uniq`{.Agda} identifies that value with `it n`{.Agda}.
<!--zh-->
**引理** (`iter-in`{.Agda}) 数码与相应迭代所成的每个对都是 `iter`{.Agda} 的元素。规则 `F-in`{.Agda} 给出 `nn n`{.Agda} 与递归在 `nn n`{.Agda} 处的值所成的对，而唯一性 `val-uniq`{.Agda} 把这个值与 `it n`{.Agda} 等同。
<!--ja-->
**補題** (`iter-in`{.Agda}) 数項と対応する反復の対は、どれも `iter`{.Agda} の要素である。規則 `F-in`{.Agda} が `nn n`{.Agda} と、再帰の `nn n`{.Agda} での値との対を与え、一意性 `val-uniq`{.Agda} がその値を `it n`{.Agda} と同一視する。
<!--/-->

```agda
  iter-in : (n : ℕ) → pr (# n) ((it n) .fst) ∈ᵗ iter .fst
  iter-in n = subst (λ v → pr (# n) (v .fst) ∈ᵗ iter .fst)
    (VR.val-uniq (nn n) (#∈ω n) (it n) (it-graph n)) (TR.F-in (nn n) (#∈ω n))
```

<!--en-->
**Lemma** (`iter-out`{.Agda}) Conversely, every member of `iter`{.Agda} is, in the sense of the sheaf existential, the pair of some `# n`{.Agda} with the underlying set of `it n`{.Agda}. The rule `F-out`{.Agda} gives a source `q`{.Agda} in `ωʟ`{.Agda} and an equation for the member. Then `ω-num`{.Agda} reads `q`{.Agda} as a numeral `nn k`{.Agda}, and `val-uniq`{.Agda} identifies the second component of the pair with `it k`{.Agda}. The natural number stays under the sheaf existential.
<!--zh-->
**引理** (`iter-out`{.Agda}) 反过来，`iter`{.Agda} 的每个元素在层化存在量化的意义下，是某个 `# n`{.Agda} 与 `it n`{.Agda} 的底层集合所成的对。规则 `F-out`{.Agda} 给出 `ωʟ`{.Agda} 中的来源 `q`{.Agda} 以及该元素的一条等式。然后 `ω-num`{.Agda} 把 `q`{.Agda} 读作数码 `nn k`{.Agda}，`val-uniq`{.Agda} 把对的第二个分量与 `it k`{.Agda} 等同。自然数始终留在层化存在量化之下。
<!--ja-->
**補題** (`iter-out`{.Agda}) 逆に、`iter`{.Agda} のどの要素も、層化存在量化の意味で、ある `# n`{.Agda} と `it n`{.Agda} の基礎となる集合の対である。規則 `F-out`{.Agda} は `ωʟ`{.Agda} の中の源 `q`{.Agda} と、その要素についての等式を与える。次に `ω-num`{.Agda} が `q`{.Agda} を数項 `nn k`{.Agda} として読み、`val-uniq`{.Agda} が対の第二成分を `it k`{.Agda} と同一視する。自然数は層化存在量化の下に留まる。
<!--/-->

```agda
  iter-out : (y : S) → y .fst ∈ᵗ iter .fst → ∥ Σ[ n ∶ ℕ ] (y .fst ≡ pr (# n) ((it n) .fst)) ∥♯[ ℓ ]
  iter-out y hy = bind♯ (TR.F-out (y .fst) hy)
    (λ { (q , q∈ , e) → map♯ (λ { (k , eq) → k
      , e ∙ cong₂ pr (cong (λ p → p .fst) (sym eq))
        (cong (λ p → p .fst) (VR.val-uniq q q∈ (it k) (itFo-at (it k) eq (it-graph k)))) }) (ω-num q q∈) })
```

<!--en-->
## Growth of the iterates

If each set is contained in its image under the step, the iterates grow. The module below takes this as a hypothesis `grows`{.Agda}: every member of `x`{.Agda} is a member of `step x`{.Agda}.
<!--zh-->
## 迭代的增长

若每个集合都包含于它在步骤下的像，则迭代递增。下面的模块把这一点取作假设 `grows`{.Agda}：`x`{.Agda} 的每个元素都是 `step x`{.Agda} 的元素。
<!--ja-->
## 反復の増大

各集合がその操作による像に含まれるなら、反復は増大する。次のモジュールはこれを仮定 `grows`{.Agda} としてとる。`x`{.Agda} のどの要素も `step x`{.Agda} の要素である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Closure (grows : (x z : S) → z .fst ∈ᵗ x .fst → z .fst ∈ᵗ (step x) .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`it-mono`{.Agda}) The hypothesis gives containment between adjacent iterates: every member of `it n`{.Agda} is a member of `it (suc n)`{.Agda}.
<!--zh-->
**引理** (`it-mono`{.Agda}) 假设给出相邻迭代之间的包含：`it n`{.Agda} 的每个元素都是 `it (suc n)`{.Agda} 的元素。
<!--ja-->
**補題** (`it-mono`{.Agda}) 仮定から、隣り合う反復の間の包含が得られる。`it n`{.Agda} のどの要素も `it (suc n)`{.Agda} の要素である。
<!--/-->

```agda
    it-mono : (n : ℕ) (z : S) → z .fst ∈ᵗ (it n) .fst → z .fst ∈ᵗ (it (suc n)) .fst
    it-mono n z = grows (it n) z
```

<!--en-->
**Lemma** (`it-up`{.Agda}) Iterating the adjacent containment `k`{.Agda} times gives `it n ⊆ it (k + n)`{.Agda}. The induction counts the additional steps, so the lemma compares two stages separated by an explicit number of steps.
<!--zh-->
**引理** (`it-up`{.Agda}) 把相邻包含重复 `k`{.Agda} 次，得到 `it n ⊆ it (k + n)`{.Agda}。归纳计数的是额外的步数，所以引理比较的是相隔明确步数的两个[层]{.term-ref #stage}。
<!--ja-->
**補題** (`it-up`{.Agda}) 隣り合う反復の包含を `k`{.Agda} 回繰り返すと、`it n ⊆ it (k + n)`{.Agda} が得られる。帰納法は追加の操作の回数を数えるので、この補題は明示された回数だけ離れた二つの段階を比べる。
<!--/-->

```agda
    it-up : (n k : ℕ) (z : S) → z .fst ∈ᵗ (it n) .fst → z .fst ∈ᵗ (it (k + n)) .fst
    it-up n 0    z h = h
    it-up n (suc k) z h = it-mono (k + n) z (it-up n k z h)
```

</div>
</details>

</div>
</details>

<!--en-->
## Recap

The iterates of a definable step were represented inside the constructible universe. A correct table is a set of numeral-value pairs that starts at `a`{.Agda}, passes each entry to its successor and is closed downward (`Correct`{.Agda}), and the formula `itFo`{.Agda} says that some correct table records a value at a numeral. Such a value is unique (`corr-val`{.Agda}, `itFo-val`{.Agda}), and it exists because the finite sets `Fn n`{.Agda}, all built at the one stage `entryBound`{.Agda}, are correct and record the first iterates (`Fn-correct`{.Agda}, `it-graph`{.Agda}). So `itFo`{.Agda} is a recursion on `ωʟ`{.Agda}, and replacement gathers the iterates into `values`{.Agda}. Union then gives `iterUnion`{.Agda}, whose members are exactly the members of some iterate (`iterUnion-in`{.Agda}, `iterUnion-out`{.Agda}), and the graph construction gives the indexed graph `iter`{.Agda} (`iter-in`{.Agda}, `iter-out`{.Agda}). Under the growth hypothesis the iterates are nested (`it-up`{.Agda}).
<!--zh-->
## 小结

可定义步骤的各次迭代已在可构造宇宙内部得到表示。正确的表是数码与值所成对的集合：它从 `a`{.Agda} 出发，把每个条目传给其后继，并且向下封闭 (`Correct`{.Agda})；公式 `itFo`{.Agda} 说有一张正确的表在某个数码处记录了值。这样的值是唯一的 (`corr-val`{.Agda}、`itFo-val`{.Agda})，并且存在，因为全部在同一个[层]{.term-ref #stage} `entryBound`{.Agda} 构造的有限集 `Fn n`{.Agda} 是正确的，并记录了最初的各次迭代 (`Fn-correct`{.Agda}、`it-graph`{.Agda})。于是 `itFo`{.Agda} 是 `ωʟ`{.Agda} 上的递归，替换把各次迭代收集成 `values`{.Agda}。并集随后给出 `iterUnion`{.Agda}，它的元素恰是某个迭代的元素 (`iterUnion-in`{.Agda}、`iterUnion-out`{.Agda})，而图的构造给出带索引的图 `iter`{.Agda} (`iter-in`{.Agda}、`iter-out`{.Agda})。在增长假设之下，各次迭代是嵌套的 (`it-up`{.Agda})。
<!--ja-->
## まとめ

定義可能な操作の反復は、構成可能宇宙の内部で表された。正しい表とは、数項と値の対の集合であって、`a`{.Agda} から始まり、各項目をその後者へ渡し、下に閉じているものである (`Correct`{.Agda})。論理式 `itFo`{.Agda} は、ある正しい表が数項に値を記録していることを述べる。そのような値は一意であり (`corr-val`{.Agda}、`itFo-val`{.Agda})、また存在する。同じ一つの段階 `entryBound`{.Agda} で作られた有限集合 `Fn n`{.Agda} が正しく、最初の反復を記録するからである (`Fn-correct`{.Agda}、`it-graph`{.Agda})。したがって `itFo`{.Agda} は `ωʟ`{.Agda} 上の再帰であり、置換が反復を `values`{.Agda} に集める。和集合は `iterUnion`{.Agda} を与え、その要素はちょうどある反復の要素である (`iterUnion-in`{.Agda}、`iterUnion-out`{.Agda})。グラフの構成は添字つきグラフ `iter`{.Agda} を与える (`iter-in`{.Agda}、`iter-out`{.Agda})。増大の仮定のもとで、反復は入れ子になる (`it-up`{.Agda})。
<!--/-->
