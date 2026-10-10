```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The least-witness map inside a constructible stage
<!--zh-->
# 可构造层内的最小见证映射
<!--ja-->
# 構成可能な段階における最小の証人の写像
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter turns pointwise existence of witnesses into a definable map. When, for each element of a set, some member of a stage satisfying a formula exists as a sheaf existential, the least such member under the canonical well-ordering of the stage is selected, the selection is expressed by a formula, and its graph is collected as a set of the constructible universe (`Dmap`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.

A formula does not choose. If a witness of `P`{.Agda} exists at each input only as a sheaf existential, no witness is singled out, and a graph needs exactly one value per input. The stage supplies the missing choice: its canonical well-ordering has a least witness, and the order itself is represented by a set, so that "least" can be written in the language of set theory. We select this witness at each input (`fn`{.Agda}), write its specification as a formula (`fo`{.Agda}), and obtain a definable map whose graph is a set of the constructible universe.
<!--zh-->
本章把逐点的见证存在性转化为可定义映射。若对集合的每个元素，在层化存在量化的意义下存在该[层]{.term-ref #stage}中满足某条公式的元素，则按该[层]{.term-ref #stage}的典范良序选取其中最小者，用公式表达这一选取，并把它的图收集为可构造宇宙的集合 (`Dmap`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。

公式本身不作选择。若每个输入处 `P`{.Agda} 的见证只以层化存在量化的方式存在，就没有哪个见证被指定，而图要求每个输入恰有一个取值。[层]{.term-ref #stage}提供了缺失的选择：它的典范良序下存在最小的见证，并且这个序本身由一个集合表示，所以「最小」可以用集合论的语言写出。我们在每个输入处选出这个见证 (`fn`{.Agda})，把它的规格写成公式 (`fo`{.Agda})，得到一个可定义映射，其图是可构造宇宙的集合。
<!--ja-->
本章は、各点での証人の存在を定義可能な写像に変える。集合の各要素に対し、ある論理式を満たす段階の要素が層化存在量化の意味で存在するとき、その段階の正準整列順序に関して最小のものを選び、この選択を論理式で表し、そのグラフを構成可能宇宙の集合として集める (`Dmap`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。

論理式は選択を行わない。各入力での `P`{.Agda} の証人が層化存在量化としてしか存在しないなら、どの証人も指定されないが、グラフは入力ごとにちょうど一つの値を要求する。段階が欠けている選択を与える。その正準整列順序のもとで最小の証人が存在し、順序自体が集合で表されるので、「最小」を集合論の言語で書ける。各入力でこの証人を選び (`fn`{.Agda})、その仕様を論理式として書き (`fo`{.Agda})、グラフが構成可能宇宙の集合である定義可能な写像を得る。
<!--/-->

```agda
module L.GCH.LeastWitnessMap {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( Ω♯⁺; ⟨_⟩♯; isSheaf; ∥_∥♯[_]; rec♯; map♯; isSheafΣnull )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; ¬̇_; ∀̇∈ )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; trunc; 𝒮ᵥ; isSheafV♯; nullPath )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset→isL; L≡ )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( isL-ord )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS )
open import L.Choice.StageOrders {ℓ} Ω♯r using ( orderAt; relOf ) renaming ( Mem to MemOf )
open import L.Choice.InternalWellOrder {ℓ} nr Ω♯r using ( relL; relL-fill; relL-rep )
import L.WellOrder.Base {ℓ} as WO
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯; IsLeast; lt; eq; gt ) renaming ( Tri to Tri∙ )
open import L.DefinableInjection {ℓ} nr Ω♯r using ( DefinableMap; module Graph )
open import L.Coding.Model {ℓ} Ω♯r using ( appC; appC-adequate )
open import L.Coding.Expressions {ℓ} Ω♯r using ( i0; i1 )
```

<!--en-->
## Formulas in the constructible universe

The formula `P`{.Agda} has two free variables and is interpreted in the structure `𝒮ʟ`{.Agda} of the constructible universe. The carrier `S`{.Agda} of this structure consists of the sets of `V♯`{.Agda} together with a proof that they are constructible, so an element of `S`{.Agda} can occupy a place in an environment and can occur in a formula as a constant. Its first projection `x .fst`{.Agda} is the underlying set, and membership between underlying sets is the type `_∈ᵗ_`{.Agda}.
<!--zh-->
## 可构造宇宙中的公式

公式 `P`{.Agda} 有两个自由变元，在可构造宇宙的结构 `𝒮ʟ`{.Agda} 中解释。这个结构的载体 `S`{.Agda} 由 `V♯`{.Agda} 的集合连同「它们可构造」的证明组成，所以 `S`{.Agda} 的元素既能占据环境中的一项，也能作为常元出现在公式里。它的第一投影 `x .fst`{.Agda} 是底层集合，底层集合之间的成员关系是类型 `_∈ᵗ_`{.Agda}。
<!--ja-->
## 構成可能宇宙における論理式

論理式 `P`{.Agda} は二つの自由変数をもち、構成可能宇宙の構造 `𝒮ʟ`{.Agda} で解釈される。この構造の台 `S`{.Agda} は、`V♯`{.Agda} の集合とそれが構成可能であるという証明の組からなるので、`S`{.Agda} の要素は環境の項目になれるうえ、定数として論理式に現れることもできる。その第一射影 `x .fst`{.Agda} が基礎となる集合であり、基礎となる集合の間の帰属は型 `_∈ᵗ_`{.Agda} である。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The satisfaction `γ ⊨ φ`{.Agda} of a formula `φ`{.Agda} in an environment `γ`{.Agda} of constructible sets is provided by the absoluteness module for the transitive class `isL`{.Agda}, and we write it `_⊨_`{.Agda}. It is a truth value of `Ω♯⁺ ℓ`{.Agda}, that is, a null proposition one level above the irrefutable hypotheses that test it, and `⟨ γ ⊨ φ ⟩♯`{.Agda} is its underlying type.
<!--zh-->
公式 `φ`{.Agda} 在可构造集合的环境 `γ`{.Agda} 中的满足关系 `γ ⊨ φ`{.Agda} 由传递类 `isL`{.Agda} 的绝对性模块提供，我们把它写作 `_⊨_`{.Agda}。它是 `Ω♯⁺ ℓ`{.Agda} 的真值，也就是比检验它的不可反驳假设高一个等级的零化命题；`⟨ γ ⊨ φ ⟩♯`{.Agda} 是它的底层类型。
<!--ja-->
論理式 `φ`{.Agda} の、構成可能集合の環境 `γ`{.Agda} における充足関係 `γ ⊨ φ`{.Agda} は、推移的クラス `isL`{.Agda} の絶対性のモジュールが与える。これを `_⊨_`{.Agda} と書く。それは `Ω♯⁺ ℓ`{.Agda} の真理値、すなわちそれを検査する反論不能な仮定より一つ上のレベルの零化命題であり、`⟨ γ ⊨ φ ⟩♯`{.Agda} がその基礎型である。
<!--/-->

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

<!--en-->
Leastness will be tested in an environment with one more entry than the one in which `P`{.Agda} is given. Renaming the variable positions of a formula along a map `ρ`{.Agda} (`renameFo`{.Agda}) does not change what the formula says, provided the new environment agrees with the old one along `ρ`{.Agda}. The type `Agrees`{.Agda} states this agreement, and `⊨-rename`{.Agda} concludes that the renamed formula and the original have the same satisfaction. We open both through the module `Ren`{.Agda}.
<!--zh-->
最小性要在比给出 `P`{.Agda} 的环境多一项的环境里检验。沿映射 `ρ`{.Agda} 改名公式的变元位置 (`renameFo`{.Agda}) 不改变公式的含义，只要新环境沿 `ρ`{.Agda} 与旧环境相符。类型 `Agrees`{.Agda} 陈述这种相符，而 `⊨-rename`{.Agda} 得出：改名后的公式与原公式的满足关系相同。我们通过模块 `Ren`{.Agda} 打开这两者。
<!--ja-->
最小性は、`P`{.Agda} が与えられた環境より項目が一つ多い環境で検査される。写像 `ρ`{.Agda} に沿って論理式の変数位置を改名しても (`renameFo`{.Agda})、新しい環境が `ρ`{.Agda} に沿って古い環境と一致するなら、論理式の意味は変わらない。型 `Agrees`{.Agda} がこの一致を述べ、`⊨-rename`{.Agda} が、改名された論理式ともとの論理式の充足が同じであることを結論する。両者をモジュール `Ren`{.Agda} を通して開く。
<!--/-->

```agda
module Ren = Sat 𝒮ʟ id using ( Agrees; ⊨-rename )
```

<!--en-->
## The least-witness module

The module `Least`{.Agda} below fixes the data of the problem. The ordinal `γ`{.Agda}, with its ordinalness `oγ`{.Agda}, determines the stage `Lset γ`{.Agda} from which candidates are drawn. The set `X`{.Agda} is the set of inputs, and the formula `P`{.Agda} is the condition on a candidate `w`{.Agda} and an input `x`{.Agda}, evaluated in the environment `w ∷ x ∷ []`{.Agda}. The hypothesis `have`{.Agda} says that every input in `X`{.Agda} has a candidate in the stage that satisfies `P`{.Agda}, in the sense of a sheaf existential. This existence is a fact without a name: a sheaf existential can be eliminated only into a null proposition, so no candidate can be read off from it. The module obtains one by taking the least candidate.
<!--zh-->
## 最小见证模块

下面的模块 `Least`{.Agda} 固定问题的数据。序数 `γ`{.Agda} 连同它的序数性 `oγ`{.Agda} 确定候选所取自的[层]{.term-ref #stage} `Lset γ`{.Agda}。集合 `X`{.Agda} 是输入的集合，公式 `P`{.Agda} 是关于候选 `w`{.Agda} 与输入 `x`{.Agda} 的条件，在环境 `w ∷ x ∷ []`{.Agda} 中求值。假设 `have`{.Agda} 说，`X`{.Agda} 的每个输入在该[层]{.term-ref #stage}中都有满足 `P`{.Agda} 的候选，这是在层化存在量化的意义下说的。这种存在是一个没有名字的事实：层化存在量化只能消去到零化命题中，所以无法从中读出任何候选。模块通过取最小的候选来得到一个候选。
<!--ja-->
## 最小の証人のモジュール

次のモジュール `Least`{.Agda} は問題のデータを固定する。順序数 `γ`{.Agda} とその順序数性 `oγ`{.Agda} が、候補を取る段階 `Lset γ`{.Agda} を定める。集合 `X`{.Agda} は入力の集合であり、論理式 `P`{.Agda} は候補 `w`{.Agda} と入力 `x`{.Agda} についての条件で、環境 `w ∷ x ∷ []`{.Agda} で評価される。仮定 `have`{.Agda} は、`X`{.Agda} の各入力に対して、`P`{.Agda} を満たす候補が段階の中に層化存在量化の意味で存在すると述べる。この存在は名前のない事実である。層化存在量化は零化命題へしか除去できないので、そこから候補を読み出すことはできない。モジュールは最小の候補をとることで一つの候補を得る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Least (γ : V♯) (oγ : IsOrd γ) (X : S) (P : Formula S 2)
  (have : (x : S) → x .fst ∈ᵗ X .fst
        → ∥ Σ[ w ∶ S ] ((w .fst ∈ᵗ Lset γ) × ⟨ (w ∷ x ∷ []) ⊨ P ⟩♯) ∥♯[ ℓ ]) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
## The stage and its order

A formula can mention a stage only as a constant, and it can mention an order only as a set. The stage therefore becomes an element of `S`{.Agda}, and its canonical well-ordering a set of ordered pairs.

**Construction** (`Lγ`{.Agda} `Lγ-fst`{.Agda})

- `Lγ`{.Agda} is the stage `Lset γ`{.Agda} packaged with its proof of constructibility (`LsetS`{.Agda}), so that formulas can use it as a constant.
- `Lγ-fst`{.Agda} identifies the underlying set of `Lγ`{.Agda} with `Lset γ`{.Agda}. Membership proofs cross this equation when they pass between the stage as a set and the stage as a constant of a formula.
<!--zh-->
## 层与它的序

公式只能把[层]{.term-ref #stage}当作常元提到，只能把序当作集合提到。因此[层]{.term-ref #stage}要成为 `S`{.Agda} 的元素，它的典范良序要成为有序对的集合。

**构造** (`Lγ`{.Agda} `Lγ-fst`{.Agda})

- `Lγ`{.Agda} 是连同可构造性证明一起打包的[层]{.term-ref #stage} `Lset γ`{.Agda} (`LsetS`{.Agda})，所以公式可以把它当作常元使用。
- `Lγ-fst`{.Agda} 把 `Lγ`{.Agda} 的底层集合认同为 `Lset γ`{.Agda}。成员关系证明在「作为集合的[层]{.term-ref #stage}」与「作为公式常元的[层]{.term-ref #stage}」之间转换时，沿这条等式搬运。
<!--ja-->
## 段階とその順序

論理式が段階に言及できるのは定数としてだけであり、順序に言及できるのは集合としてだけである。そこで段階は `S`{.Agda} の要素となり、その正準整列順序は順序対の集合となる。

**構成** (`Lγ`{.Agda} `Lγ-fst`{.Agda})

- `Lγ`{.Agda} は、構成可能性の証明とともにまとめた段階 `Lset γ`{.Agda} (`LsetS`{.Agda}) であり、論理式が定数として使える。
- `Lγ-fst`{.Agda} は `Lγ`{.Agda} の基礎となる集合を `Lset γ`{.Agda} と同一視する。帰属の証明は、集合としての段階と論理式の定数としての段階の間を移るとき、この等式に沿って輸送される。
<!--/-->

```agda
  opaque
    Lγ : S
    Lγ = LsetS γ oγ

    Lγ-fst : Lγ .fst ≡ Lset γ
    Lγ-fst = refl
```

<!--en-->
**Lemma** (`hγ`{.Agda}) The ordinal `γ`{.Agda} is constructible. Every ordinal is constructible (`isL-ord`{.Agda}), and `oγ`{.Agda} supplies the ordinalness. The set of ordered pairs defined next is built from `γ`{.Agda} together with this fact.
<!--zh-->
**引理** (`hγ`{.Agda}) 序数 `γ`{.Agda} 是可构造的。每个序数都是可构造的 (`isL-ord`{.Agda})，而 `oγ`{.Agda} 提供了序数性。接下来定义的有序对集合，由 `γ`{.Agda} 连同这一事实构造。
<!--ja-->
**補題** (`hγ`{.Agda}) 順序数 `γ`{.Agda} は構成可能である。すべての順序数は構成可能であり (`isL-ord`{.Agda})、`oγ`{.Agda} が順序数性を与える。次に定義する順序対の集合は、`γ`{.Agda} とこの事実から作られる。
<!--/-->

```agda
    hγ : ⟨ isL γ ⟩
    hγ = isL-ord γ oγ
```

<!--en-->
**Construction** (`Rγ`{.Agda}) The canonical well-ordering of the stage, `orderAt γ oγ`{.Agda}, is a relation of the metatheory, over which a formula cannot quantify. Its representative inside the constructible universe is the set `Rγ`{.Agda} (`relL`{.Agda}) of coded ordered pairs, one for each pair of elements of the stage that the order compares. Two readings pass between the views: `relL-fill`{.Agda} sends a comparison to its pair in `Rγ`{.Agda}, and `relL-rep`{.Agda} sends a pair of `Rγ`{.Agda} back to the comparison.
<!--zh-->
**构造** (`Rγ`{.Agda}) [层]{.term-ref #stage}的典范良序 `orderAt γ oγ`{.Agda} 是元理论中的关系，公式不能对它量化。它在可构造宇宙内部的代表是编码有序对的集合 `Rγ`{.Agda} (`relL`{.Agda})：序所比较的每一对层元素对应其中一个有序对。两个读法在两种观点之间转换：`relL-fill`{.Agda} 把一个比较送到它在 `Rγ`{.Agda} 中的有序对，`relL-rep`{.Agda} 把 `Rγ`{.Agda} 的有序对送回那个比较。
<!--ja-->
**構成** (`Rγ`{.Agda}) 段階の正準整列順序 `orderAt γ oγ`{.Agda} はメタ理論の関係であり、論理式はそれについて量化できない。構成可能宇宙の内部でのその代表は、符号化された順序対の集合 `Rγ`{.Agda} (`relL`{.Agda}) であり、順序が比較する段階の要素の各対に一つの順序対が対応する。二つの読みが両者の見方の間を移る。`relL-fill`{.Agda} は比較をその `Rγ`{.Agda} の順序対へ送り、`relL-rep`{.Agda} は `Rγ`{.Agda} の順序対をその比較へ送り返す。
<!--/-->

```agda
  Rγ : S
  Rγ = relL γ hγ oγ
```

<!--en-->
**Definition** (`Mem`{.Agda}) An input is admissible when it belongs to `X`{.Agda}, and `Mem x`{.Agda} is the type of proofs of this membership. It restricts the inputs only; the candidates range over the whole stage.
<!--zh-->
**定义** (`Mem`{.Agda}) 输入是容许的，当且仅当它属于 `X`{.Agda}；`Mem x`{.Agda} 是这一成员关系的证明所成的类型。它只限制输入，候选取遍整个[层]{.term-ref #stage}。
<!--ja-->
**定義** (`Mem`{.Agda}) 入力が許容されるのは `X`{.Agda} に属するときであり、`Mem x`{.Agda} はこの帰属の証明の型である。それが制限するのは入力だけであり、候補は段階の全体を動く。
<!--/-->

```agda
  Mem : S → Type (ℓ-suc ℓ)
  Mem x = x .fst ∈ᵗ X .fst
```

<!--en-->
## The least-element search

The search for a least candidate runs along the order of the stage, which compares elements of the stage and not arbitrary elements of `S`{.Agda}. We therefore carry the candidates in a type of their own, prove the two structural properties that the search requires of it, and then run the search.

**Construction** (`Mγ`{.Agda} `memS`{.Agda})

- `Mγ`{.Agda} is the type of the elements of `Lset γ`{.Agda} (`MemOf`{.Agda}): a set of `V♯`{.Agda} together with a proof that it belongs to the stage.
- `memS`{.Agda} sends such an element to `S`{.Agda}. Every element of a constructible stage is constructible (`Lset→isL`{.Agda}), so `memS`{.Agda} keeps the underlying set and adds the proof of constructibility. The proof of membership in the stage remains available as the bound on the candidate.
<!--zh-->
## 最小元搜索

对最小候选的搜索沿着[层]{.term-ref #stage}的序进行，而这个序比较的是层元素，不是 `S`{.Agda} 的任意元素。因此我们把候选放在专门的类型里，先证明搜索对它要求的两条结构性质，再运行搜索。

**构造** (`Mγ`{.Agda} `memS`{.Agda})

- `Mγ`{.Agda} 是 `Lset γ`{.Agda} 的元素所成的类型 (`MemOf`{.Agda})：一个 `V♯`{.Agda} 的集合，连同它属于该[层]{.term-ref #stage}的证明。
- `memS`{.Agda} 把这样的元素送到 `S`{.Agda}。可构造[层]{.term-ref #stage}的每个元素都是可构造的 (`Lset→isL`{.Agda})，所以 `memS`{.Agda} 保留底层集合并添上可构造性证明。属于该[层]{.term-ref #stage}的证明仍然保留，作为候选的界。
<!--ja-->
## 最小要素の探索

最小の候補の探索は段階の順序に沿って進む。この順序が比較するのは段階の要素であり、`S`{.Agda} の任意の要素ではない。そこで候補を専用の型に入れ、探索がそれに要求する二つの構造的な性質を証明し、そのうえで探索を行う。

**構成** (`Mγ`{.Agda} `memS`{.Agda})

- `Mγ`{.Agda} は `Lset γ`{.Agda} の要素の型 (`MemOf`{.Agda}) であり、`V♯`{.Agda} の集合とそれが段階に属するという証明の組である。
- `memS`{.Agda} はそのような要素を `S`{.Agda} へ送る。構成可能な段階の各要素は構成可能なので (`Lset→isL`{.Agda})、`memS`{.Agda} は基礎となる集合を保ち、構成可能性の証明を加える。段階への帰属の証明は、候補の境界としてそのまま残る。
<!--/-->

```agda
  private
    Mγ : Type (ℓ-suc ℓ)
    Mγ = MemOf (Lset γ)

    memS : Mγ → S
    memS c = c .fst , Lset→isL γ oγ (c .fst) (c .snd)
```

<!--en-->
**Lemma** (`setMγ`{.Agda}) The type `Mγ`{.Agda} is a set. It is a dependent pair of a set of `V♯`{.Agda} (`trunc`{.Agda}) and a proof of membership, which is a proposition.
<!--zh-->
**引理** (`setMγ`{.Agda}) 类型 `Mγ`{.Agda} 是集合。它是一个 `V♯`{.Agda} 的集合 (`trunc`{.Agda}) 与一个成员关系证明构成的依值对，而成员关系证明是命题。
<!--ja-->
**補題** (`setMγ`{.Agda}) 型 `Mγ`{.Agda} は集合である。それは `V♯`{.Agda} の集合 (`trunc`{.Agda}) と帰属の証明の依存対であり、帰属の証明は命題である。
<!--/-->

```agda
    setMγ : isSet Mγ
    setMγ = isSetΣ trunc (λ x → isProp→isSet ((x ∈ Lset γ) .fst .snd))
```

<!--en-->
**Lemma** (`sheafMγ`{.Agda}) The type `Mγ`{.Agda} is a sheaf. The hierarchy `V♯`{.Agda} is a sheaf (`isSheafV♯`{.Agda}), and a sheaf restricted to the elements that satisfy a family of null propositions is again a sheaf (`isSheafΣnull`{.Agda}). Membership in `Lset γ`{.Agda} is such a null proposition.
<!--zh-->
**引理** (`sheafMγ`{.Agda}) 类型 `Mγ`{.Agda} 是[层]{.term-ref #sheaf}。层级 `V♯`{.Agda} 是[层]{.term-ref #sheaf} (`isSheafV♯`{.Agda})，而限制到满足一族零化命题的元素上的[层]{.term-ref #sheaf}仍是[层]{.term-ref #sheaf} (`isSheafΣnull`{.Agda})。属于 `Lset γ`{.Agda} 正是这样的零化命题。
<!--ja-->
**補題** (`sheafMγ`{.Agda}) 型 `Mγ`{.Agda} は層である。階層 `V♯`{.Agda} は層であり (`isSheafV♯`{.Agda})、層を零化命題の族を満たす要素に制限したものは再び層である (`isSheafΣnull`{.Agda})。`Lset γ`{.Agda} への帰属はそのような零化命題である。
<!--/-->

```agda
    sheafMγ : isSheaf ℓ Mγ
    sheafMγ = isSheafΣnull isSheafV♯ (λ x → (x ∈ Lset γ) .fst) (λ x → (x ∈ Lset γ) .snd)
```

<!--en-->
**Construction** (`LW`{.Agda}) The search is the module `WO.Least`{.Agda} of `L.WellOrder.Base`{.Agda}. It takes the strict well-order `orderAt γ oγ`{.Agda} of the stage, the two properties of `Mγ`{.Agda} just proved, and null resizing `nr`{.Agda}. The assumption is spent here for the following reason. The search descends along the order, and at each element it asks whether some smaller element belongs to the family being minimized. That question quantifies over `Mγ`{.Agda}, a type of level `ℓ-suc ℓ`{.Agda}, so it is a proposition one level above the irrefutable hypotheses that test the truth values, and it is decided by [internal excluded middle]{.term-ref #internal-excluded-middle} one level up. That principle is equivalent to null resizing. With `nr`{.Agda} in hand, the search returns, for every family of truth values on `Mγ`{.Agda} and every sheaf existential proof that the family is inhabited, an actual least element. Two least elements are equal by trichotomy, so the type of least elements is a proposition. It is null as well, so on a carrier that is a set and a sheaf it can be extracted from the sheaf existential.
<!--zh-->
**构造** (`LW`{.Agda}) 搜索就是 `L.WellOrder.Base`{.Agda} 的模块 `WO.Least`{.Agda}。它接收[层]{.term-ref #stage}的严格良序 `orderAt γ oγ`{.Agda}、刚证明的 `Mγ`{.Agda} 的两条性质，以及零化命题降级 `nr`{.Agda}。这条假设在此处被用掉，理由如下。搜索沿着序下降，在每个元素处问：是否有更小的元素属于被最小化的族。这个问题对 `Mγ`{.Agda} 量化，而 `Mγ`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 的类型，所以它是比检验真值的不可反驳假设高一个等级的命题，需要由高一级的[内部排中律]{.term-ref #internal-excluded-middle}来判定。这条原理等价于零化命题降级。有了 `nr`{.Agda}，对 `Mγ`{.Agda} 上的每个真值族，以及该族非空的每个层化存在量化证明，搜索都返回一个实际的最小元。由三分律，两个最小元相等，所以最小元的类型是命题。它同时是零化的，所以在既是集合又是[层]{.term-ref #sheaf}的载体上，可以从层化存在量化中提取出来。
<!--ja-->
**構成** (`LW`{.Agda}) 探索は `L.WellOrder.Base`{.Agda} のモジュール `WO.Least`{.Agda} である。それは段階の狭義整列順序 `orderAt γ oγ`{.Agda}、いま証明した `Mγ`{.Agda} の二つの性質、そして零化命題リサイズ `nr`{.Agda} を受け取る。この仮定がここで消費される理由は次のとおりである。探索は順序に沿って降下し、各要素で、最小化される族に属するより小さい要素があるかを問う。この問いは `Mγ`{.Agda} にわたって量化する。`Mγ`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} の型なので、問いは真理値を検査する反論不能な仮定より一つ上のレベルの命題であり、一つ上のレベルの[内部排中律]{.term-ref #internal-excluded-middle}で判定される。この原理は零化命題リサイズと同値である。`nr`{.Agda} があれば、探索は、`Mγ`{.Agda} 上の真理値の任意の族と、その族が空でないという層化存在量化の任意の証明に対して、実際の最小要素を返す。三分律により二つの最小要素は等しいので、最小要素の型は命題である。それは零化的でもあるので、集合かつ層である台の上では、層化存在量化から取り出せる。
<!--/-->

```agda
    module LW = WO.Least nr (orderAt γ oγ) setMγ sheafMγ
```

<!--en-->
**Construction** (`At`{.Agda} `Good`{.Agda})

- `At`{.Agda} sends a candidate `w`{.Agda} and an input `x`{.Agda} to the satisfaction of `P`{.Agda} at them.
- `Good`{.Agda} transfers it along `memS`{.Agda} to the elements of the stage. An element `c`{.Agda} is good for the input `x`{.Agda} when its image in `S`{.Agda} satisfies `P`{.Agda} there.

Both are truth values of `Ω♯⁺ ℓ`{.Agda}, as `WO.Least`{.Agda} requires of the family to be minimized.
<!--zh-->
**构造** (`At`{.Agda} `Good`{.Agda})

- `At`{.Agda} 把候选 `w`{.Agda} 与输入 `x`{.Agda} 送到 `P`{.Agda} 在它们处的满足关系。
- `Good`{.Agda} 沿 `memS`{.Agda} 把它转到层元素上。对输入 `x`{.Agda}，元素 `c`{.Agda} 是合格的，当且仅当它在 `S`{.Agda} 中的像在那里满足 `P`{.Agda}。

二者都是 `Ω♯⁺ ℓ`{.Agda} 的真值，这正是 `WO.Least`{.Agda} 对被最小化的族所要求的。
<!--ja-->
**構成** (`At`{.Agda} `Good`{.Agda})

- `At`{.Agda} は、候補 `w`{.Agda} と入力 `x`{.Agda} に、それらにおける `P`{.Agda} の充足を対応させる。
- `Good`{.Agda} はそれを `memS`{.Agda} に沿って段階の要素へ移す。入力 `x`{.Agda} について要素 `c`{.Agda} が良いのは、その `S`{.Agda} での像がそこで `P`{.Agda} を満たすときである。

どちらも `Ω♯⁺ ℓ`{.Agda} の真理値であり、これは `WO.Least`{.Agda} が最小化される族に要求することである。
<!--/-->

```agda
    At : S → S → Ω♯⁺ ℓ
    At w x = (w ∷ x ∷ []) ⊨ P

    Good : S → Mγ → Ω♯⁺ ℓ
    Good x c = At (memS c) x
```

<!--en-->
**Lemma** (`toMem`{.Agda}) A candidate `w`{.Agda} with a proof `hw`{.Agda} that it belongs to the stage is good, as the stage element `(w .fst , hw)`{.Agda}, whenever it satisfies `P`{.Agda}. The two sides differ only in the proof of constructibility inside `memS`{.Agda}. Constructibility is a proposition, so the two elements of `S`{.Agda} are equal (`L≡`{.Agda}), and satisfaction is transported along this equality.
<!--zh-->
**引理** (`toMem`{.Agda}) 候选 `w`{.Agda} 连同它属于该[层]{.term-ref #stage}的证明 `hw`{.Agda}，只要满足 `P`{.Agda}，作为层元素 `(w .fst , hw)`{.Agda} 就是合格的。两边只在 `memS`{.Agda} 内部的可构造性证明上不同。可构造性是命题，所以 `S`{.Agda} 的两个元素相等 (`L≡`{.Agda})，满足关系沿这条等式搬运。
<!--ja-->
**補題** (`toMem`{.Agda}) 候補 `w`{.Agda} が、段階に属するという証明 `hw`{.Agda} とともに `P`{.Agda} を満たすなら、段階の要素 `(w .fst , hw)`{.Agda} として良い。両辺が異なるのは、`memS`{.Agda} の内部にある構成可能性の証明だけである。構成可能性は命題なので、`S`{.Agda} の二つの要素は等しく (`L≡`{.Agda})、充足はこの等式に沿って輸送される。
<!--/-->

```agda
    toMem : (x w : S) (hw : w .fst ∈ᵗ Lset γ) → ⟨ At w x ⟩♯ → ⟨ Good x (w .fst , hw) ⟩♯
    toMem x w hw = subst (λ v → ⟨ At v x ⟩♯) (L≡ refl)
```

<!--en-->
## Selecting at one input

Selection happens at one input `x`{.Agda}, with the evidence `m`{.Agda} that `x`{.Agda} belongs to `X`{.Agda}. The evidence licenses the use of `have`{.Agda}; it neither puts a candidate in `X`{.Agda} nor gives `X`{.Agda} an order.
<!--zh-->
## 在一个输入处选取

选取在一个输入 `x`{.Agda} 处进行，并带有 `x`{.Agda} 属于 `X`{.Agda} 的证据 `m`{.Agda}。这条证据允许使用 `have`{.Agda}；它既不把候选放进 `X`{.Agda}，也不给 `X`{.Agda} 配备一个序。
<!--ja-->
## 一つの入力での選択

選択は一つの入力 `x`{.Agda} と、`x`{.Agda} が `X`{.Agda} に属するという証拠 `m`{.Agda} のもとで行う。この証拠によって `have`{.Agda} を使えるが、候補が `X`{.Agda} に入ることも、`X`{.Agda} に順序が入ることも意味しない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Sel (x : S) (m : Mem x) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`nonempty`{.Agda}) Applied to the evidence `m`{.Agda}, the hypothesis `have`{.Agda} gives a sheaf existential of candidates. Repackaging each candidate as an element of the stage by `toMem`{.Agda}, through `map♯`{.Agda}, turns it into a sheaf existential of good elements of `Mγ`{.Agda}. Only the representation of the possible witnesses has changed; no element has been chosen.
<!--zh-->
**构造** (`nonempty`{.Agda}) 把假设 `have`{.Agda} 用于证据 `m`{.Agda}，得到候选的层化存在量化。经 `map♯`{.Agda} 用 `toMem`{.Agda} 把每个候选重新打包为层元素，它就成为 `Mγ`{.Agda} 中合格元素的层化存在量化。改变的只是各可能见证的表示；没有选定任何元素。
<!--ja-->
**構成** (`nonempty`{.Agda}) 仮定 `have`{.Agda} を証拠 `m`{.Agda} に適用すると、候補の層化存在量化が得られる。`map♯`{.Agda} を通して各候補を `toMem`{.Agda} で段階の要素として包み直すと、`Mγ`{.Agda} の良い要素の層化存在量化になる。変わるのは可能な各証人の表現だけであり、要素はまだ選ばれていない。
<!--/-->

```agda
    private
      nonempty : ∥ Σ[ c ∶ Mγ ] ⟨ Good x c ⟩♯ ∥♯[ ℓ ]
      nonempty = map♯ (λ { (w , hw , hp) → (w .fst , hw) , toMem x w hw hp }) (have x m)
```

<!--en-->
**Construction** (`pick`{.Agda}) The search `LW.leastOf`{.Agda}, applied to the family `Good x`{.Agda} and to `nonempty`{.Agda}, returns an actual pair: an element `c`{.Agda} of the stage together with a proof that `c`{.Agda} is least in the sense of `IsLeast`{.Agda}. The definition is sealed with `opaque`{.Agda}, so that the rest of the chapter sees only the three consequences below.
<!--zh-->
**构造** (`pick`{.Agda}) 把搜索 `LW.leastOf`{.Agda} 用于族 `Good x`{.Agda} 和 `nonempty`{.Agda}，得到一个实际的序对：层的一个元素 `c`{.Agda}，连同 `c`{.Agda} 在 `IsLeast`{.Agda} 意义下最小的证明。该定义用 `opaque`{.Agda} 封装，所以本章其余部分只看到下面的三个推论。
<!--ja-->
**構成** (`pick`{.Agda}) 探索 `LW.leastOf`{.Agda} を族 `Good x`{.Agda} と `nonempty`{.Agda} に適用すると、実際の対が得られる。段階の要素 `c`{.Agda} と、`c`{.Agda} が `IsLeast`{.Agda} の意味で最小であるという証明である。定義は `opaque`{.Agda} で封じるので、本章の残りは次の三つの帰結だけを見る。
<!--/-->

```agda
    opaque
      pick : Σ[ c ∶ Mγ ] IsLeast (orderAt γ oγ) (Good x) c
      pick = LW.leastOf (Good x) nonempty
```

<!--en-->
**Construction** (`c`{.Agda} `c-good`{.Agda})

- `c`{.Agda} is the selected element of the stage.
- `c-good`{.Agda} says that `c`{.Agda} is good: `P`{.Agda} holds at it and the input `x`{.Agda}.
<!--zh-->
**构造** (`c`{.Agda} `c-good`{.Agda})

- `c`{.Agda} 是被选出的层元素。
- `c-good`{.Agda} 说明 `c`{.Agda} 是合格的：`P`{.Agda} 在它与输入 `x`{.Agda} 处成立。
<!--ja-->
**構成** (`c`{.Agda} `c-good`{.Agda})

- `c`{.Agda} は選ばれた段階の要素である。
- `c-good`{.Agda} は `c`{.Agda} が良いこと、すなわち `c`{.Agda} と入力 `x`{.Agda} で `P`{.Agda} が成り立つことを述べる。
<!--/-->

```agda
      c : Mγ
      c = pick .fst

      c-good : ⟨ Good x c ⟩♯
      c-good = pick .snd .fst
```

<!--en-->
**Lemma** (`minimal`{.Agda}) No good element `c'`{.Agda} lies below `c`{.Agda} in the order of the stage (`relOf`{.Agda}). This is the minimality that the graph formula has to reproduce.
<!--zh-->
**引理** (`minimal`{.Agda}) 没有合格元素 `c'`{.Agda} 在[层]{.term-ref #stage}的序 (`relOf`{.Agda}) 中低于 `c`{.Agda}。这正是图公式必须重现的最小性。
<!--ja-->
**補題** (`minimal`{.Agda}) 段階の順序 (`relOf`{.Agda}) において `c`{.Agda} より下にある良い要素 `c'`{.Agda} はない。これはグラフの論理式が再現しなければならない最小性である。
<!--/-->

```agda
      minimal : (c' : Mγ) → ⟨ Good x c' ⟩♯ → relOf (orderAt γ oγ) c' c → ⊥₀
      minimal = pick .snd .snd
```

<!--en-->
**Construction** (`e`{.Agda}) The order compares elements of `Mγ`{.Agda}, whereas a satisfaction environment holds elements of `S`{.Agda}. The element `e`{.Agda} is the selected element carried to `S`{.Agda} by `memS`{.Agda}.
<!--zh-->
**构造** (`e`{.Agda}) 序比较的是 `Mγ`{.Agda} 的元素，而满足关系的环境容纳的是 `S`{.Agda} 的元素。元素 `e`{.Agda} 是经 `memS`{.Agda} 带到 `S`{.Agda} 中的被选元素。
<!--ja-->
**構成** (`e`{.Agda}) 順序が比較するのは `Mγ`{.Agda} の要素であるが、充足の環境に入るのは `S`{.Agda} の要素である。要素 `e`{.Agda} は、選ばれた要素を `memS`{.Agda} で `S`{.Agda} へ運んだものである。
<!--/-->

```agda
    e : S
    e = memS c
```

<!--en-->
**Lemma** (`e-holds`{.Agda}) Goodness was defined through the same repackaging, so `e`{.Agda} satisfies `P`{.Agda} at the input `x`{.Agda} with no further argument.
<!--zh-->
**引理** (`e-holds`{.Agda}) 合格性正是经同一个重新打包定义的，所以 `e`{.Agda} 在输入 `x`{.Agda} 处满足 `P`{.Agda}，无需再作论证。
<!--ja-->
**補題** (`e-holds`{.Agda}) 良いことはまさにこの同じ包み直しを通して定義されているので、`e`{.Agda} は入力 `x`{.Agda} で `P`{.Agda} を満たし、これ以上の議論は要らない。
<!--/-->

```agda
    e-holds : ⟨ (e ∷ x ∷ []) ⊨ P ⟩♯
    e-holds = c-good
```

<!--en-->
**Lemma** (`e∈Lγ`{.Agda}) The proof of membership carried by `c`{.Agda} places `e`{.Agda} in the stage. Satisfaction and the stage bound therefore come from one and the same least element.
<!--zh-->
**引理** (`e∈Lγ`{.Agda}) `c`{.Agda} 携带的成员关系证明把 `e`{.Agda} 放入该[层]{.term-ref #stage}。因此满足关系与层界来自同一个最小元。
<!--ja-->
**補題** (`e∈Lγ`{.Agda}) `c`{.Agda} がもつ帰属の証明が `e`{.Agda} を段階に入れる。したがって、充足と段階の境界は同じ一つの最小要素から得られる。
<!--/-->

```agda
    e∈Lγ : e .fst ∈ᵗ Lset γ
    e∈Lγ = c .snd
```

</div>
</details>

<!--en-->
## The selected value

Outside the submodule `Sel`{.Agda}, the selected element becomes a function of the input and the evidence of its membership in `X`{.Agda}. Three facts about the value are needed for the graph: it satisfies `P`{.Agda}, it lies in the stage, and no satisfying element of the stage is recorded below it.

**Construction** (`fn`{.Agda}) The function `fn`{.Agda} returns the element selected at `x`{.Agda}. The evidence `m`{.Agda} is an explicit argument because `have`{.Agda} is available only for the inputs in `X`{.Agda}.
<!--zh-->
## 被选取的值

在子模块 `Sel`{.Agda} 之外，被选元素成为输入以及它属于 `X`{.Agda} 的证据的函数。图需要关于这个取值的三件事：它满足 `P`{.Agda}，它属于该[层]{.term-ref #stage}，并且该[层]{.term-ref #stage}中没有满足谓词的元素被记录为低于它。

**构造** (`fn`{.Agda}) 函数 `fn`{.Agda} 返回在 `x`{.Agda} 处选出的元素。证据 `m`{.Agda} 是显式参数，因为 `have`{.Agda} 只对 `X`{.Agda} 中的输入可用。
<!--ja-->
## 選ばれた値

部分モジュール `Sel`{.Agda} の外では、選ばれた要素は、入力と、それが `X`{.Agda} に属するという証拠の関数になる。グラフに必要なこの値についての事実は三つある。値は `P`{.Agda} を満たし、段階に属し、段階の中でそれより小さいと記録される充足要素はない。

**構成** (`fn`{.Agda}) 関数 `fn`{.Agda} は `x`{.Agda} で選ばれた要素を返す。証拠 `m`{.Agda} が明示的な引数なのは、`have`{.Agda} が `X`{.Agda} の入力に対してだけ使えるからである。
<!--/-->

```agda
  fn : (x : S) → Mem x → S
  fn x m = Sel.e x m
```

<!--en-->
**Lemma** (`fn-holds`{.Agda}) At every input of `X`{.Agda}, the value satisfies `P`{.Agda} in the environment `fn x m ∷ x ∷ []`{.Agda}, with the value first and the input second.
<!--zh-->
**引理** (`fn-holds`{.Agda}) 在 `X`{.Agda} 的每个输入处，取值在环境 `fn x m ∷ x ∷ []`{.Agda} 中满足 `P`{.Agda}，取值在前，输入在后。
<!--ja-->
**補題** (`fn-holds`{.Agda}) `X`{.Agda} の各入力で、値は環境 `fn x m ∷ x ∷ []`{.Agda} において `P`{.Agda} を満たす。値が先、入力が後である。
<!--/-->

```agda
  fn-holds : (x : S) (m : Mem x) → ⟨ (fn x m ∷ x ∷ []) ⊨ P ⟩♯
  fn-holds x m = Sel.e-holds x m
```

<!--en-->
**Lemma** (`fn-in`{.Agda}) The value lies in the stage `Lset γ`{.Agda}. This statement will give the map its codomain `Lγ`{.Agda}; it does not place the value in the input set `X`{.Agda}.
<!--zh-->
**引理** (`fn-in`{.Agda}) 取值属于[层]{.term-ref #stage} `Lset γ`{.Agda}。这条陈述将给映射以陪域 `Lγ`{.Agda}；它并不把取值放入输入集 `X`{.Agda}。
<!--ja-->
**補題** (`fn-in`{.Agda}) 値は段階 `Lset γ`{.Agda} に属する。この主張が写像に終域 `Lγ`{.Agda} を与える。値が入力集合 `X`{.Agda} に属するという意味ではない。
<!--/-->

```agda
  fn-in : (x : S) (m : Mem x) → (fn x m) .fst ∈ᵗ Lset γ
  fn-in x m = Sel.e∈Lγ x m
```

<!--en-->
**Lemma** (`fn-least`{.Agda}) Leastness has to be stated in a form that a formula can express. Suppose that the internal relation `Rγ`{.Agda} records a satisfying element `w'`{.Agda} of the stage below `fn x m`{.Agda}, that is, that the coded pair of `w'`{.Agda} and `fn x m`{.Agda} belongs to `Rγ`{.Agda}. The reading `relL-rep`{.Agda} turns this entry into a comparison in `orderAt γ oγ`{.Agda}, and `Sel.minimal`{.Agda} refutes it. Only satisfying elements of the stage are excluded, and only with respect to this one order.
<!--zh-->
**引理** (`fn-least`{.Agda}) 最小性必须陈述成公式能够表达的形式。设内部关系 `Rγ`{.Agda} 记录了[层]{.term-ref #stage}中某个满足谓词的元素 `w'`{.Agda} 低于 `fn x m`{.Agda}，即 `w'`{.Agda} 与 `fn x m`{.Agda} 的编码有序对属于 `Rγ`{.Agda}。读法 `relL-rep`{.Agda} 把这个条目转成 `orderAt γ oγ`{.Agda} 中的比较，而 `Sel.minimal`{.Agda} 反驳它。被排除的只有该[层]{.term-ref #stage}中满足谓词的元素，并且只相对于这一条序。
<!--ja-->
**補題** (`fn-least`{.Agda}) 最小性は、論理式が表せる形で述べなければならない。内部関係 `Rγ`{.Agda} が、`fn x m`{.Agda} より小さい段階の充足要素 `w'`{.Agda} を記録していると仮定する。すなわち `w'`{.Agda} と `fn x m`{.Agda} の符号化された順序対が `Rγ`{.Agda} に属するとする。読み `relL-rep`{.Agda} がこの項目を `orderAt γ oγ`{.Agda} での比較に直し、`Sel.minimal`{.Agda} がそれを反駁する。排除されるのは段階の充足要素だけであり、しかもこの一つの順序に関してだけである。
<!--/-->

```agda
  fn-least : (x : S) (m : Mem x) (w' : S) → w' .fst ∈ᵗ Lset γ → ⟨ (w' ∷ x ∷ []) ⊨ P ⟩♯
           → pr (w' .fst) ((fn x m) .fst) ∈ᵗ Rγ .fst → ⊥₀
  fn-least x m w' hw' hp hr = Sel.minimal x m (w' .fst , hw') (toMem x w' hw' hp)
    (relL-rep γ hγ oγ (w' .fst , hw') (Sel.c x m) hr)
```

<!--en-->
## Uniqueness of the least witness

A graph has one value per input. The selected value is least, and by trichotomy two least elements coincide. We first isolate the specification that the graph has to express and then prove that it determines the value.

**Definition** (`TWit`{.Agda}) For a candidate `w`{.Agda} and an input `x`{.Agda}, the type `TWit w x`{.Agda} is a conjunction of three conditions. The first two are that `w`{.Agda} satisfies `P`{.Agda} at `x`{.Agda}, and that `w`{.Agda} belongs to the stage.
<!--zh-->
## 最小见证的唯一性

图在每个输入处有一个取值。被选取值是最小的，而由三分律，两个最小元重合。我们先把图必须表达的规格单独列出，再证明它决定这个取值。

**定义** (`TWit`{.Agda}) 对候选 `w`{.Agda} 与输入 `x`{.Agda}，类型 `TWit w x`{.Agda} 是三个条件的合取。前两个条件是：`w`{.Agda} 在 `x`{.Agda} 处满足 `P`{.Agda}，并且 `w`{.Agda} 属于该[层]{.term-ref #stage}。
<!--ja-->
## 最小の証人の一意性

グラフは入力ごとに一つの値をもつ。選ばれた値は最小であり、三分律により二つの最小要素は一致する。まずグラフが表すべき仕様を取り出し、次にそれが値を定めることを証明する。

**定義** (`TWit`{.Agda}) 候補 `w`{.Agda} と入力 `x`{.Agda} について、型 `TWit w x`{.Agda} は三つの条件の連言である。最初の二つは、`w`{.Agda} が `x`{.Agda} で `P`{.Agda} を満たすこと、そして `w`{.Agda} が段階に属することである。
<!--/-->

```agda
  TWit : (w x : S) → Type (ℓ-suc ℓ)
  TWit w x =
      ⟨ (w ∷ x ∷ []) ⊨ P ⟩♯
    × w .fst ∈ᵗ Lset γ
```

<!--en-->
The third condition is leastness. For every `w'`{.Agda} that belongs to the stage and satisfies `P`{.Agda} at `x`{.Agda}, the coded pair of `w'`{.Agda} and `w`{.Agda} is not in `Rγ`{.Agda}. It is stated with the internal relation so that the formula `fo`{.Agda} below can express it. The specification `TWit`{.Agda} itself is a statement of the metatheory, written before any formula.
<!--zh-->
第三个条件是最小性：对每个属于该[层]{.term-ref #stage}并在 `x`{.Agda} 处满足 `P`{.Agda} 的 `w'`{.Agda}，`w'`{.Agda} 与 `w`{.Agda} 的编码有序对都不在 `Rγ`{.Agda} 中。它用内部关系陈述，这样下面的公式 `fo`{.Agda} 才能表达它。规格 `TWit`{.Agda} 本身是元理论中的陈述，先于任何公式写出。
<!--ja-->
第三の条件は最小性である。段階に属し `x`{.Agda} で `P`{.Agda} を満たす任意の `w'`{.Agda} について、`w'`{.Agda} と `w`{.Agda} の符号化された順序対は `Rγ`{.Agda} に属さない。これを内部関係で述べるのは、後の論理式 `fo`{.Agda} がそれを表せるようにするためである。仕様 `TWit`{.Agda} 自体はメタ理論の主張であり、論理式より先に書かれる。
<!--/-->

```agda
    × ((w' : S) → w' .fst ∈ᵗ Lset γ → ⟨ (w' ∷ x ∷ []) ⊨ P ⟩♯
        → pr (w' .fst) (w .fst) ∈ᵗ Rγ .fst → ⊥₀)
```

<!--en-->
**Lemma** (`fn-unique`{.Agda}) If `w`{.Agda} meets the specification `TWit w x`{.Agda}, then `w`{.Agda} and the selected value `fn x m`{.Agda} have the same underlying set. The statement is about `TWit`{.Agda}; the formula `P`{.Agda} alone may have many witnesses in the stage.
<!--zh-->
**引理** (`fn-unique`{.Agda}) 若 `w`{.Agda} 满足规格 `TWit w x`{.Agda}，则 `w`{.Agda} 与被选取值 `fn x m`{.Agda} 有相同的底层集合。这条陈述针对的是 `TWit`{.Agda}；仅就公式 `P`{.Agda} 而言，它在该[层]{.term-ref #stage}中可以有许多见证。
<!--ja-->
**補題** (`fn-unique`{.Agda}) `w`{.Agda} が仕様 `TWit w x`{.Agda} を満たすなら、`w`{.Agda} と選ばれた値 `fn x m`{.Agda} は基礎となる集合が等しい。主張は `TWit`{.Agda} についてのものであり、論理式 `P`{.Agda} だけなら、段階の中に多数の証人があってもよい。
<!--/-->

```agda
  fn-unique : (x : S) (m : Mem x) (w : S) → TWit w x → w .fst ≡ (fn x m) .fst
```

<!--en-->
**Proof** Compare `w`{.Agda}, as an element of the stage, with the selected element by trichotomy of `orderAt γ oγ`{.Agda} (`SWO♯.tri∙`{.Agda}). Trichotomy is known only as a sheaf existential. The goal is an equality of sets of `V♯`{.Agda}, and such equalities are null propositions (`nullPath`{.Agda}), so `rec♯`{.Agda} eliminates the sheaf existential into it. It remains to treat the three outcomes of the comparison.
<!--zh-->
**证明** 把 `w`{.Agda} 作为层元素，与被选元素按 `orderAt γ oγ`{.Agda} 的三分律 (`SWO♯.tri∙`{.Agda}) 比较。三分律只以层化存在量化的形式已知。目标是 `V♯`{.Agda} 中两个集合的相等，这类相等是零化命题 (`nullPath`{.Agda})，所以 `rec♯`{.Agda} 可以把层化存在量化消去到其中。剩下要处理比较的三种结果。
<!--ja-->
**証明** `w`{.Agda} を段階の要素として、選ばれた要素と `orderAt γ oγ`{.Agda} の三分律 (`SWO♯.tri∙`{.Agda}) で比較する。三分律は層化存在量化の形でしか知られていない。ゴールは `V♯`{.Agda} の二つの集合の等しさであり、このような等しさは零化命題 (`nullPath`{.Agda}) なので、`rec♯`{.Agda} が層化存在量化をその中へ除去する。残るのは比較の三つの結果を扱うことである。
<!--/-->

```agda
  fn-unique x m w (hp , hw , mn) =
    rec♯ ((w .fst ≡ (fn x m) .fst) , trunc (w .fst) ((fn x m) .fst))
      (nullPath (w .fst) ((fn x m) .fst)) go
      (SWO♯.tri∙ (orderAt γ oγ) c' (Sel.c x m))
```

<!--en-->
The stage element determined by `w`{.Agda} and the proof `hw`{.Agda} is `c'`{.Agda}.
<!--zh-->
由 `w`{.Agda} 与证明 `hw`{.Agda} 决定的层元素记作 `c'`{.Agda}。
<!--ja-->
`w`{.Agda} と証明 `hw`{.Agda} が定める段階の要素を `c'`{.Agda} とする。
<!--/-->

```agda
    where
    c' : Mγ
    c' = w .fst , hw
```

<!--en-->
The function `go`{.Agda} treats the three outcomes of comparing `c'`{.Agda} with the selected element `Sel.c x m`{.Agda}: `c'`{.Agda} is below it, equal to it, or above it.
<!--zh-->
函数 `go`{.Agda} 处理 `c'`{.Agda} 与被选元素 `Sel.c x m`{.Agda} 比较的三种结果：`c'`{.Agda} 低于它、等于它或高于它。
<!--ja-->
関数 `go`{.Agda} は、`c'`{.Agda} と選ばれた要素 `Sel.c x m`{.Agda} の比較の三つの結果を扱う。`c'`{.Agda} がそれより下か、等しいか、上かである。
<!--/-->

```agda
    go : Tri∙ (relOf (orderAt γ oγ) c' (Sel.c x m)) (c' ≡ Sel.c x m)
              (relOf (orderAt γ oγ) (Sel.c x m) c')
       → w .fst ≡ (fn x m) .fst
```

<!--en-->
If `c'`{.Agda} is below the selected element, `Sel.minimal`{.Agda} refutes the comparison, since `c'`{.Agda} is good by `toMem`{.Agda}. If the two are equal, their first components are equal, and that is the claim.
<!--zh-->
若 `c'`{.Agda} 低于被选元素，则由 `Sel.minimal`{.Agda} 反驳这一比较，因为 `c'`{.Agda} 由 `toMem`{.Agda} 是合格的。若二者相等，则它们的第一分量相等，这正是所要证的。
<!--ja-->
`c'`{.Agda} が選ばれた要素より下なら、`c'`{.Agda} は `toMem`{.Agda} により良いので、`Sel.minimal`{.Agda} がこの比較を反駁する。二つが等しければ、第一成分が等しく、これが主張である。
<!--/-->

```agda
    go (lt k) = ⊥₀-rec (Sel.minimal x m c' (toMem x w hw hp) k)
    go (eq q) = cong (λ p → p .fst) q
```

<!--en-->
If the selected element is below `c'`{.Agda}, then `relL-fill`{.Agda} turns the comparison into a pair of `Rγ`{.Agda}. This contradicts the leastness component `mn`{.Agda} of `TWit w x`{.Agda}, applied to the selected value, which satisfies `P`{.Agda} (`fn-holds`{.Agda}) and lies in the stage (`fn-in`{.Agda}). Thus the underlying sets agree in all three cases.
<!--zh-->
若被选元素低于 `c'`{.Agda}，则 `relL-fill`{.Agda} 把这一比较转成 `Rγ`{.Agda} 的有序对。这与 `TWit w x`{.Agda} 的最小性分量 `mn`{.Agda} 矛盾，因为把 `mn`{.Agda} 用于被选取值时，该值满足 `P`{.Agda} (`fn-holds`{.Agda}) 并属于该[层]{.term-ref #stage} (`fn-in`{.Agda})。因此在三种情形下底层集合都相同。
<!--ja-->
選ばれた要素が `c'`{.Agda} より下なら、`relL-fill`{.Agda} がこの比較を `Rγ`{.Agda} の順序対に変える。これは `TWit w x`{.Agda} の最小性の成分 `mn`{.Agda} と矛盾する。`mn`{.Agda} を選ばれた値に適用するとき、その値は `P`{.Agda} を満たし (`fn-holds`{.Agda})、段階に属する (`fn-in`{.Agda}) からである。したがって、三つの場合のすべてで基礎となる集合は一致する。
<!--/-->

```agda
    go (gt k) = ⊥₀-rec (mn (fn x m) (fn-in x m) (fn-holds x m)
      (relL-fill γ hγ oγ (Sel.c x m) c' k))
```

<!--en-->
## The graph as a formula

The specification `TWit`{.Agda} now has to be written as a formula with two free variables, the value and the input. The first two conditions are `P`{.Agda} and membership in the constant `Lγ`{.Agda}. The third is a bounded universal statement over `Lγ`{.Agda}: no `w'`{.Agda} of the stage has its coded pair with `w`{.Agda} in `Rγ`{.Agda} while also satisfying `P`{.Agda} at the input. Inside the bounded quantifier the environment is `w' ∷ w ∷ x ∷ []`{.Agda}, whereas `P`{.Agda} expects a candidate and an input. A renaming reconciles the two.

**Construction** (`ρ`{.Agda}) The renaming `ρ`{.Agda} sends variable position 0 of `P`{.Agda} to position 0, which holds the competitor `w'`{.Agda}, and variable position 1 to position 2, which holds the input `x`{.Agda}. Position 1 is skipped: it holds the proposed value `w`{.Agda}, against which `w'`{.Agda} is compared.
<!--zh-->
## 作为公式的图

现在要把规格 `TWit`{.Agda} 写成带两个自由变元的公式，两个变元分别是取值与输入。前两个条件是 `P`{.Agda} 以及属于常元 `Lγ`{.Agda}。第三个是对 `Lγ`{.Agda} 的有界全称陈述：该[层]{.term-ref #stage}中没有 `w'`{.Agda}，使得它与 `w`{.Agda} 的编码有序对在 `Rγ`{.Agda} 中，同时它在该输入处又满足 `P`{.Agda}。在有界量词之内，环境是 `w' ∷ w ∷ x ∷ []`{.Agda}，而 `P`{.Agda} 期待的是一个候选与一个输入。改名使二者相合。

**构造** (`ρ`{.Agda}) 改名 `ρ`{.Agda} 把 `P`{.Agda} 的变元位置 0 送到位置 0，那里放着竞争者 `w'`{.Agda}；把变元位置 1 送到位置 2，那里放着输入 `x`{.Agda}。位置 1 被跳过：它放着被提议的取值 `w`{.Agda}，`w'`{.Agda} 要与它比较。
<!--ja-->
## 論理式としてのグラフ

仕様 `TWit`{.Agda} を、値と入力という二つの自由変数をもつ論理式として書かなければならない。最初の二つの条件は `P`{.Agda} と定数 `Lγ`{.Agda} への所属である。第三は `Lγ`{.Agda} 上の有界な全称の主張である。段階の `w'`{.Agda} で、`w`{.Agda} との符号化された順序対が `Rγ`{.Agda} に属し、かつ入力で `P`{.Agda} も満たすものはない。有界量化子の内側の環境は `w' ∷ w ∷ x ∷ []`{.Agda} であるが、`P`{.Agda} が期待するのは候補と入力である。改名が両者を合わせる。

**構成** (`ρ`{.Agda}) 改名 `ρ`{.Agda} は、`P`{.Agda} の変数位置 0 を、比較候補 `w'`{.Agda} のある位置 0 へ、変数位置 1 を、入力 `x`{.Agda} のある位置 2 へ送る。位置 1 は飛ばされる。そこには値の候補 `w`{.Agda} があり、`w'`{.Agda} はそれと比較されるからである。
<!--/-->

```agda
  private
    ρ : Fin 2 → Fin 3
    ρ zero       = zero
    ρ (suc zero) = suc (suc zero)
```

<!--en-->
**Lemma** (`ag`{.Agda}) The environments `w' ∷ w ∷ x ∷ []`{.Agda} and `w' ∷ x ∷ []`{.Agda} agree along `ρ`{.Agda}. Position 0 reads `w'`{.Agda} in both, and position 1 of the second environment, `x`{.Agda}, is position 2 of the first. Both equations hold by `refl`{.Agda}.
<!--zh-->
**引理** (`ag`{.Agda}) 环境 `w' ∷ w ∷ x ∷ []`{.Agda} 与 `w' ∷ x ∷ []`{.Agda} 沿 `ρ`{.Agda} 相符。位置 0 在两个环境中读出的都是 `w'`{.Agda}；第二个环境的位置 1，即 `x`{.Agda}，是第一个环境的位置 2。两个等式都由 `refl`{.Agda} 成立。
<!--ja-->
**補題** (`ag`{.Agda}) 環境 `w' ∷ w ∷ x ∷ []`{.Agda} と `w' ∷ x ∷ []`{.Agda} は `ρ`{.Agda} に沿って一致する。位置 0 はどちらの環境でも `w'`{.Agda} を読み、第二の環境の位置 1、すなわち `x`{.Agda} は、第一の環境の位置 2 である。どちらの等式も `refl`{.Agda} で成り立つ。
<!--/-->

```agda
    ag : (w' w x : S) → Ren.Agrees ρ (w' ∷ w ∷ x ∷ []) (w' ∷ x ∷ [])
    ag w' w x zero       = refl
    ag w' w x (suc zero) = refl
```

<!--en-->
**Construction** (`leastFo`{.Agda}) The leastness clause is a bounded universal quantifier over the constant `Lγ`{.Agda}, applied to the negation of a conjunction of two statements. The first says that the coded pair of `w'`{.Agda} and `w`{.Agda} belongs to `Rγ`{.Agda} (`appC`{.Agda}); the second says that `P`{.Agda} holds of `w'`{.Agda} and the input, which is `renameFo ρ P`{.Agda}. The definition is sealed in an `opaque`{.Agda} block, so the formula is used only through the readings proved below.
<!--zh-->
**构造** (`leastFo`{.Agda}) 最小性子句是对常元 `Lγ`{.Agda} 的有界全称量词，作用于两个陈述的合取的否定。第一个陈述说 `w'`{.Agda} 与 `w`{.Agda} 的编码有序对属于 `Rγ`{.Agda} (`appC`{.Agda})；第二个说 `P`{.Agda} 对 `w'`{.Agda} 与输入成立，即 `renameFo ρ P`{.Agda}。该定义封装在 `opaque`{.Agda} 块中，所以这条公式只通过下面证明的读法使用。
<!--ja-->
**構成** (`leastFo`{.Agda}) 最小性の節は、定数 `Lγ`{.Agda} 上の有界な全称量化子であり、二つの主張の連言の否定に作用する。第一は `w'`{.Agda} と `w`{.Agda} の符号化された順序対が `Rγ`{.Agda} に属すること (`appC`{.Agda}) を述べ、第二は `P`{.Agda} が `w'`{.Agda} と入力について成り立つこと、すなわち `renameFo ρ P`{.Agda} を述べる。定義は `opaque`{.Agda} のブロックに封じられるので、この論理式は以下で証明する読みを通してだけ使われる。
<!--/-->

```agda
  opaque
    private
      leastFo : Formula S 2
      leastFo = ∀̇∈ (con Lγ) (¬̇ (appC Rγ i0 i1 ∧̇ renameFo ρ P))
```

<!--en-->
**Lemma** (`ren`{.Agda}) Satisfaction of the renamed formula in `w' ∷ w ∷ x ∷ []`{.Agda} equals satisfaction of `P`{.Agda} in `w' ∷ x ∷ []`{.Agda}. This is the theorem `⊨-rename`{.Agda} for the renaming `ρ`{.Agda} and the agreement `ag`{.Agda}. The proposed value `w`{.Agda} occurs only in the order comparison, never in the test of `P`{.Agda} on the competitor.
<!--zh-->
**引理** (`ren`{.Agda}) 改名后的公式在 `w' ∷ w ∷ x ∷ []`{.Agda} 中的满足关系，等于 `P`{.Agda} 在 `w' ∷ x ∷ []`{.Agda} 中的满足关系。这是定理 `⊨-rename`{.Agda} 用于改名 `ρ`{.Agda} 与相符性 `ag`{.Agda}。被提议的取值 `w`{.Agda} 只出现在序的比较中，从不出现在对竞争者检验 `P`{.Agda} 之处。
<!--ja-->
**補題** (`ren`{.Agda}) 改名された論理式の `w' ∷ w ∷ x ∷ []`{.Agda} における充足は、`P`{.Agda} の `w' ∷ x ∷ []`{.Agda} における充足に等しい。これは改名 `ρ`{.Agda} と一致 `ag`{.Agda} に対する定理 `⊨-rename`{.Agda} である。値の候補 `w`{.Agda} は順序の比較にだけ現れ、比較候補についての `P`{.Agda} の検査には現れない。
<!--/-->

```agda
      ren : (w' w x : S)
          → ((w' ∷ w ∷ x ∷ []) ⊨ renameFo ρ P) ≡ ((w' ∷ x ∷ []) ⊨ P)
      ren w' w x = Ren.⊨-rename ρ P (w' ∷ w ∷ x ∷ []) (w' ∷ x ∷ []) (ag w' w x)
```

<!--en-->
**Construction** (`fo`{.Agda}) The graph formula conjoins `P`{.Agda}, membership of the value in the constant `Lγ`{.Agda}, and the leastness clause. It does not contain the condition that the input lies in `X`{.Agda}; that restriction is imposed when `fo`{.Agda} is used as the graph of a definable map. Thus `X`{.Agda} controls the inputs at which a value must exist, while the stage controls the candidates compared for an input.
<!--zh-->
**构造** (`fo`{.Agda}) 图公式把 `P`{.Agda}、取值属于常元 `Lγ`{.Agda}，以及最小性子句合取起来。它不含「输入属于 `X`{.Agda}」这个条件；这一限制在 `fo`{.Agda} 被用作可定义映射的图时施加。因此，`X`{.Agda} 控制哪些输入必须取得值，而[层]{.term-ref #stage}控制为某个输入参与比较的候选。
<!--ja-->
**構成** (`fo`{.Agda}) グラフの論理式は、`P`{.Agda}、値が定数 `Lγ`{.Agda} に属すること、そして最小性の節を連言する。入力が `X`{.Agda} に属するという条件は含まない。この制限は、`fo`{.Agda} を定義可能な写像のグラフとして使うときに課される。したがって `X`{.Agda} は値が存在すべき入力を制御し、段階は入力ごとに比較される候補を制御する。
<!--/-->

```agda
    fo : Formula S 2
    fo = P ∧̇ ((var i0 ∈̇ con Lγ) ∧̇ leastFo)
```

<!--en-->
**Lemma** (`fo-out`{.Agda}) A satisfied `fo`{.Agda} yields the specification `TWit w x`{.Agda}.
<!--zh-->
**引理** (`fo-out`{.Agda}) 被满足的 `fo`{.Agda} 给出规格 `TWit w x`{.Agda}。
<!--ja-->
**補題** (`fo-out`{.Agda}) 満たされた `fo`{.Agda} は仕様 `TWit w x`{.Agda} を与える。
<!--/-->

```agda
    fo-out : (w x : S) → ⟨ (w ∷ x ∷ []) ⊨ fo ⟩♯ → TWit w x
```

<!--en-->
**Proof** The three conjuncts of `fo`{.Agda} give the three components of `TWit w x`{.Agda}. The first is the satisfaction of `P`{.Agda}. The second is the membership of `w`{.Agda} in the constant `Lγ`{.Agda}, which `Lγ-fst`{.Agda} turns into membership in `Lset γ`{.Agda}.
<!--zh-->
**证明** `fo`{.Agda} 的三个合取项给出 `TWit w x`{.Agda} 的三个分量。第一个是 `P`{.Agda} 的满足关系。第二个是 `w`{.Agda} 属于常元 `Lγ`{.Agda}，`Lγ-fst`{.Agda} 把它变成属于 `Lset γ`{.Agda}。
<!--ja-->
**証明** `fo`{.Agda} の三つの連言項が `TWit w x`{.Agda} の三つの成分を与える。第一は `P`{.Agda} の充足である。第二は `w`{.Agda} が定数 `Lγ`{.Agda} に属することであり、`Lγ-fst`{.Agda} がそれを `Lset γ`{.Agda} への所属に変える。
<!--/-->

```agda
    fo-out w x (hp , (hl , hm)) =
        hp
      , subst (λ v → w .fst ∈ᵗ v) Lγ-fst hl
```

<!--en-->
For the minimality component, fix `w'`{.Agda} in the stage and suppose that the coded pair of `w'`{.Agda} and `w`{.Agda} belongs to `Rγ`{.Agda} and that `P`{.Agda} holds at `w'`{.Agda}. The adequacy `appC-adequate`{.Agda} of the application atom turns the first assumption into satisfaction of `appC Rγ i0 i1`{.Agda}, and `ren`{.Agda} turns the second into satisfaction of the renamed `P`{.Agda}. The leastness clause `hm`{.Agda} then yields falsity in the structure, a lift of `⊥₀`{.Agda}, and `lower`{.Agda} brings it back to `⊥₀`{.Agda}.
<!--zh-->
对于最小性分量，固定[层]{.term-ref #stage}中的 `w'`{.Agda}，并假设 `w'`{.Agda} 与 `w`{.Agda} 的编码有序对属于 `Rγ`{.Agda}，且 `P`{.Agda} 在 `w'`{.Agda} 处成立。应用原子的充分性 `appC-adequate`{.Agda} 把第一个假设变成 `appC Rγ i0 i1`{.Agda} 的满足关系，`ren`{.Agda} 把第二个假设变成改名后的 `P`{.Agda} 的满足关系。最小性子句 `hm`{.Agda} 随即给出结构中的假，即 `⊥₀`{.Agda} 的一个提升，`lower`{.Agda} 把它带回 `⊥₀`{.Agda}。
<!--ja-->
最小性の成分については、段階の `w'`{.Agda} を固定し、`w'`{.Agda} と `w`{.Agda} の符号化された順序対が `Rγ`{.Agda} に属し、かつ `w'`{.Agda} で `P`{.Agda} が成り立つと仮定する。適用原子の妥当性 `appC-adequate`{.Agda} が第一の仮定を `appC Rγ i0 i1`{.Agda} の充足に変え、`ren`{.Agda} が第二の仮定を改名された `P`{.Agda} の充足に変える。すると最小性の節 `hm`{.Agda} が構造の中の偽、すなわち `⊥₀`{.Agda} の持ち上げを与え、`lower`{.Agda} がそれを `⊥₀`{.Agda} に戻す。
<!--/-->

```agda
      , λ w' hw' hp' hr → lower (hm w' (subst (λ v → w' .fst ∈ᵗ v) (sym Lγ-fst) hw')
          ( subst ⟨_⟩♯ (sym (appC-adequate Rγ i0 i1 (w' ∷ w ∷ x ∷ []))) hr
          , subst ⟨_⟩♯ (sym (ren w' w x)) hp' ))
```

<!--en-->
**Lemma** (`fo-in`{.Agda}) Conversely, a candidate that meets the specification `TWit w x`{.Agda} satisfies the formula `fo`{.Agda}.
<!--zh-->
**引理** (`fo-in`{.Agda}) 反过来，满足规格 `TWit w x`{.Agda} 的候选满足公式 `fo`{.Agda}。
<!--ja-->
**補題** (`fo-in`{.Agda}) 逆に、仕様 `TWit w x`{.Agda} を満たす候補は論理式 `fo`{.Agda} を満たす。
<!--/-->

```agda
    fo-in : (w x : S) → TWit w x → ⟨ (w ∷ x ∷ []) ⊨ fo ⟩♯
```

<!--en-->
**Proof** The first two conjuncts are the satisfaction of `P`{.Agda} and the membership of `w`{.Agda} in the stage, now transported along `Lγ-fst`{.Agda} in the other direction.
<!--zh-->
**证明** 前两个合取项是 `P`{.Agda} 的满足关系，以及 `w`{.Agda} 属于该[层]{.term-ref #stage}，后者现在沿 `Lγ-fst`{.Agda} 反方向搬运。
<!--ja-->
**証明** 最初の二つの連言項は `P`{.Agda} の充足と `w`{.Agda} が段階に属することであり、後者は今度は `Lγ-fst`{.Agda} に沿って逆向きに輸送する。
<!--/-->

```agda
    fo-in w x (hp , hl , mn) =
        hp
      , subst (λ v → w .fst ∈ᵗ v) (sym Lγ-fst) hl
```

<!--en-->
For the leastness clause, take `w'`{.Agda} in the stage and a proof `hc`{.Agda} of the conjunction that the clause negates. Renaming and application adequacy convert the two components of `hc`{.Agda}, in the forward direction, into the arguments that `mn`{.Agda} expects, and the refutation that `mn`{.Agda} gives is lifted by `lift`{.Agda}. Together, `fo-out`{.Agda} and `fo-in`{.Agda} show that `fo`{.Agda} expresses exactly the specification `TWit`{.Agda}.
<!--zh-->
对于最小性子句，取[层]{.term-ref #stage}中的 `w'`{.Agda}，以及子句所否定的那个合取的证明 `hc`{.Agda}。改名与应用的充分性沿正方向把 `hc`{.Agda} 的两个分量转成 `mn`{.Agda} 所期待的参数，而 `mn`{.Agda} 给出的反驳由 `lift`{.Agda} 提升。合起来，`fo-out`{.Agda} 与 `fo-in`{.Agda} 说明 `fo`{.Agda} 恰好表达规格 `TWit`{.Agda}。
<!--ja-->
最小性の節については、段階の `w'`{.Agda} と、節が否定する連言の証明 `hc`{.Agda} を取る。改名と適用の妥当性が、`hc`{.Agda} の二つの成分を順方向に `mn`{.Agda} が期待する引数へ変え、`mn`{.Agda} が与える反駁は `lift`{.Agda} で持ち上げられる。`fo-out`{.Agda} と `fo-in`{.Agda} を合わせると、`fo`{.Agda} が仕様 `TWit`{.Agda} をちょうど表すことが分かる。
<!--/-->

```agda
      , λ w' hw' hc → lift (mn w' (subst (λ v → w' .fst ∈ᵗ v) Lγ-fst hw')
          (subst ⟨_⟩♯ (ren w' w x) (hc .snd))
          (subst ⟨_⟩♯ (appC-adequate Rγ i0 i1 (w' ∷ w ∷ x ∷ [])) (hc .fst)))
```

<!--en-->
## The definable map and its graph

A definable map pairs a rule of the metatheory with a formula that describes the same values. Here the rule is `fn`{.Agda} and the formula is `fo`{.Agda}, and `fo-in`{.Agda} and `fo-out`{.Agda} make them agree. Once the record is assembled, replacement collects the graph as a set of the constructible universe.

**Construction** (`Dmap`{.Agda}) The map has domain `X`{.Agda}, codomain `Lγ`{.Agda} and rule `fn`{.Agda}. The field `into`{.Agda} places each value in the codomain, by `fn-in`{.Agda} transported along `Lγ-fst`{.Agda}. The graph formula is `fo`{.Agda}, whose first variable is the value and whose second is the input.
<!--zh-->
## 可定义映射及其图

可定义映射把元理论中的一条规则与描述同样取值的一条公式配成一对。这里规则是 `fn`{.Agda}，公式是 `fo`{.Agda}，`fo-in`{.Agda} 与 `fo-out`{.Agda} 使二者相符。记录一旦装配完成，替换就把图收集为可构造宇宙的集合。

**构造** (`Dmap`{.Agda}) 映射的定义域是 `X`{.Agda}，陪域是 `Lγ`{.Agda}，规则是 `fn`{.Agda}。字段 `into`{.Agda} 把每个取值放入陪域，用的是沿 `Lγ-fst`{.Agda} 搬运的 `fn-in`{.Agda}。图公式是 `fo`{.Agda}，它的第一个变元是取值，第二个是输入。
<!--ja-->
## 定義可能な写像とそのグラフ

定義可能な写像は、メタ理論の規則と、同じ値を記述する論理式を対にする。ここで規則は `fn`{.Agda}、論理式は `fo`{.Agda} であり、`fo-in`{.Agda} と `fo-out`{.Agda} が両者を一致させる。レコードが組み上がれば、置換がグラフを構成可能宇宙の集合として集める。

**構成** (`Dmap`{.Agda}) 写像の定義域は `X`{.Agda}、終域は `Lγ`{.Agda}、規則は `fn`{.Agda} である。フィールド `into`{.Agda} は、`Lγ-fst`{.Agda} に沿って輸送した `fn-in`{.Agda} によって、各値を終域に入れる。グラフの論理式は `fo`{.Agda} であり、その第一変数が値、第二変数が入力である。
<!--/-->

```agda
  Dmap : DefinableMap
  Dmap = record
    { dom = X ; cod = Lγ ; fn = fn
    ; into = λ x m → subst (λ v → (fn x m) .fst ∈ᵗ v) (sym Lγ-fst) (fn-in x m)
    ; graph = fo
```

<!--en-->
The field `defines`{.Agda} says that the selected value satisfies `fo`{.Agda}: it meets the three conditions of `TWit`{.Agda} by `fn-holds`{.Agda}, `fn-in`{.Agda} and `fn-least`{.Agda}. The field `only`{.Agda} is the converse. A value `w`{.Agda} that satisfies `fo`{.Agda} meets `TWit`{.Agda} by `fo-out`{.Agda}, so it has the same underlying set as the selected value by `fn-unique`{.Agda}, and `L≡`{.Agda} lifts this equality of underlying sets to an equality in `S`{.Agda}. The uniqueness thus comes from the leastness of both values and the trichotomy of the order, not from any uniqueness of the witnesses of `P`{.Agda}.
<!--zh-->
字段 `defines`{.Agda} 说，被选取值满足 `fo`{.Agda}：由 `fn-holds`{.Agda}、`fn-in`{.Agda} 与 `fn-least`{.Agda}，它满足 `TWit`{.Agda} 的三个条件。字段 `only`{.Agda} 是其逆。满足 `fo`{.Agda} 的取值 `w`{.Agda} 由 `fo-out`{.Agda} 满足 `TWit`{.Agda}，因而由 `fn-unique`{.Agda}，它与被选取值有相同的底层集合，而 `L≡`{.Agda} 把底层集合的这一相等提升为 `S`{.Agda} 中的相等。所以唯一性来自两个取值各自的最小性以及序的三分律，而不是来自 `P`{.Agda} 的见证唯一。
<!--ja-->
フィールド `defines`{.Agda} は、選ばれた値が `fo`{.Agda} を満たすことを述べる。値は `fn-holds`{.Agda}、`fn-in`{.Agda}、`fn-least`{.Agda} によって `TWit`{.Agda} の三つの条件を満たす。フィールド `only`{.Agda} はその逆である。`fo`{.Agda} を満たす値 `w`{.Agda} は `fo-out`{.Agda} によって `TWit`{.Agda} を満たし、したがって `fn-unique`{.Agda} により選ばれた値と基礎となる集合が等しい。`L≡`{.Agda} が、基礎となる集合のこの等しさを `S`{.Agda} での等しさへ持ち上げる。こうして一意性は、二つの値がそれぞれ最小であることと順序の三分律から従い、`P`{.Agda} の証人の一意性から従うのではない。
<!--/-->

```agda
    ; defines = λ x m → fo-in (fn x m) x (fn-holds x m , fn-in x m , fn-least x m)
    ; only = λ x m w h → L≡ (fn-unique x m w (fo-out w x h)) }
```

<!--en-->
**Construction** (`T`{.Agda}) The module `Graph`{.Agda} of `L.DefinableInjection`{.Agda} collects the graph of a definable map into a set of the constructible universe. This step consumes null resizing as well, because replacement for an arbitrary formula quantifies over the whole constructible universe. We open it at `Dmap`{.Agda} under the name `Gr`{.Agda}, taking the collected set `F`{.Agda}, its insertion lemma `F-in`{.Agda} and its reading `pair-out`{.Agda}.
<!--zh-->
**构造** (`T`{.Agda}) `L.DefinableInjection`{.Agda} 的模块 `Graph`{.Agda} 把可定义映射的图收集为可构造宇宙的集合。这一步同样用到零化命题降级，因为对任意公式的替换要对整个可构造宇宙量化。我们在 `Dmap`{.Agda} 处以名字 `Gr`{.Agda} 打开它，取出收集所得的集合 `F`{.Agda}、插入引理 `F-in`{.Agda} 与读法 `pair-out`{.Agda}。
<!--ja-->
**構成** (`T`{.Agda}) `L.DefinableInjection`{.Agda} のモジュール `Graph`{.Agda} は、定義可能な写像のグラフを構成可能宇宙の集合として集める。この段階も零化命題リサイズを使う。任意の論理式に対する置換は構成可能宇宙全体にわたって量化するからである。`Dmap`{.Agda} でこれを `Gr`{.Agda} という名前で開き、集められた集合 `F`{.Agda}、その挿入補題 `F-in`{.Agda}、読み `pair-out`{.Agda} を取る。
<!--/-->

```agda
  private module Gr = Graph Dmap using ( F; F-in; pair-out )
```

<!--en-->
The entries of this set are ordered pairs of an input and its value, with the input first. This reverses the order of the environment `value ∷ input ∷ []`{.Agda} in which the formula is read. We name the set `T`{.Agda}.
<!--zh-->
这个集合的条目是输入与其取值的有序对，输入在前。这与公式读取时所用的环境 `value ∷ input ∷ []`{.Agda} 的次序相反。我们把这个集合记作 `T`{.Agda}。
<!--ja-->
この集合の項目は入力とその値の順序対であり、入力が先である。これは論理式を読むときの環境 `value ∷ input ∷ []`{.Agda} の順序と逆である。この集合を `T`{.Agda} と名づける。
<!--/-->

```agda
  T : S
  T = Gr.F
```

<!--en-->
**Lemma** (`T-in`{.Agda}) For every input `x`{.Agda} in `X`{.Agda}, the set `T`{.Agda} contains the pair of `x`{.Agda} and `fn x m`{.Agda}. The choices made input by input are thus all recorded in one constructible set.
<!--zh-->
**引理** (`T-in`{.Agda}) 对 `X`{.Agda} 中的每个输入 `x`{.Agda}，集合 `T`{.Agda} 含有 `x`{.Agda} 与 `fn x m`{.Agda} 的有序对。于是逐个输入作出的选取都被记录在同一个可构造集合中。
<!--ja-->
**補題** (`T-in`{.Agda}) `X`{.Agda} の各入力 `x`{.Agda} について、集合 `T`{.Agda} は `x`{.Agda} と `fn x m`{.Agda} の順序対を含む。入力ごとに行った選択は、こうしてすべて一つの構成可能集合に記録される。
<!--/-->

```agda
  T-in : (x : S) (m : Mem x) → pr (x .fst) ((fn x m) .fst) ∈ᵗ T .fst
  T-in = Gr.F-in
```

<!--en-->
**Lemma** (`T-out`{.Agda}) Conversely, if the pair of `x`{.Agda} and `w`{.Agda} belongs to `T`{.Agda}, then `x`{.Agda} lies in `X`{.Agda}, by a proof `m`{.Agda} of membership, and the underlying set of `w`{.Agda} is that of `fn x m`{.Agda}.
<!--zh-->
**引理** (`T-out`{.Agda}) 反过来，若 `x`{.Agda} 与 `w`{.Agda} 的有序对属于 `T`{.Agda}，则 `x`{.Agda} 属于 `X`{.Agda}，并有成员关系证明 `m`{.Agda}，而且 `w`{.Agda} 的底层集合就是 `fn x m`{.Agda} 的底层集合。
<!--ja-->
**補題** (`T-out`{.Agda}) 逆に、`x`{.Agda} と `w`{.Agda} の順序対が `T`{.Agda} に属するなら、`x`{.Agda} は帰属の証明 `m`{.Agda} によって `X`{.Agda} に属し、`w`{.Agda} の基礎となる集合は `fn x m`{.Agda} のそれである。
<!--/-->

```agda
  T-out : (x w : S) → pr (x .fst) (w .fst) ∈ᵗ T .fst
        → Σ[ m ∶ Mem x ] (w .fst ≡ (fn x m) .fst)
  T-out = Gr.pair-out
```

</div>
</details>

<!--en-->
## Recap

The hypothesis `have`{.Agda} gave, at each input of `X`{.Agda}, only the sheaf existence of a witness in the stage. The least-element search `LW`{.Agda} turned it into the actual element `fn`{.Agda}, which satisfies `P`{.Agda}, lies in the stage `Lγ`{.Agda} and has no satisfying element below it in the order recorded by `Rγ`{.Agda} (`fn-holds`{.Agda}, `fn-in`{.Agda}, `fn-least`{.Agda}). By trichotomy this specification determines the value (`fn-unique`{.Agda}), and the formula `fo`{.Agda} expresses it exactly (`fo-out`{.Agda}, `fo-in`{.Agda}). Thus `Dmap`{.Agda} is a definable map, and its graph is the constructible set `T`{.Agda} (`T-in`{.Agda}, `T-out`{.Agda}). Null resizing is consumed twice: in the search, to decide whether a smaller element exists, and in the collection of the graph, where replacement for the formula `fo`{.Agda} quantifies over the whole constructible universe.
<!--zh-->
## 回顾

假设 `have`{.Agda} 在 `X`{.Agda} 的每个输入处只给出该[层]{.term-ref #stage}中见证的层化存在量化。最小元搜索 `LW`{.Agda} 把它变成实际的元素 `fn`{.Agda}：它满足 `P`{.Agda}，属于[层]{.term-ref #stage} `Lγ`{.Agda}，并且在 `Rγ`{.Agda} 所记录的序中，其下没有满足谓词的元素 (`fn-holds`{.Agda}、`fn-in`{.Agda}、`fn-least`{.Agda})。由三分律，这一规格决定取值 (`fn-unique`{.Agda})，而公式 `fo`{.Agda} 恰好表达它 (`fo-out`{.Agda}、`fo-in`{.Agda})。于是 `Dmap`{.Agda} 是可定义映射，它的图是可构造集合 `T`{.Agda} (`T-in`{.Agda}、`T-out`{.Agda})。零化命题降级被用了两次：一次在搜索中，用来判定是否存在更小的元素；一次在收集图时，其中对公式 `fo`{.Agda} 的替换要对整个可构造宇宙量化。
<!--ja-->
## まとめ

仮定 `have`{.Agda} が `X`{.Agda} の各入力で与えたのは、段階の中の証人の層化存在量化だけであった。最小要素の探索 `LW`{.Agda} がそれを実際の要素 `fn`{.Agda} に変えた。それは `P`{.Agda} を満たし、段階 `Lγ`{.Agda} に属し、`Rγ`{.Agda} が記録する順序でそれより下に充足要素をもたない (`fn-holds`{.Agda}、`fn-in`{.Agda}、`fn-least`{.Agda})。三分律により、この仕様は値を定め (`fn-unique`{.Agda})、論理式 `fo`{.Agda} がそれをちょうど表す (`fo-out`{.Agda}、`fo-in`{.Agda})。こうして `Dmap`{.Agda} は定義可能な写像であり、そのグラフは構成可能集合 `T`{.Agda} である (`T-in`{.Agda}、`T-out`{.Agda})。零化命題リサイズは二度使われる。一度は探索で、より小さい要素が存在するかを判定するため、もう一度はグラフを集めるときで、論理式 `fo`{.Agda} に対する置換が構成可能宇宙全体にわたって量化するためである。
<!--/-->
