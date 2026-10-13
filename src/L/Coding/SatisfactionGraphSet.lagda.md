```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# An internal graph of uniform satisfaction
<!--zh-->
# 统一满足关系的内部图
<!--ja-->
# 一様な充足関係の内部グラフ
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
For a constructible set, this chapter collects the uniform satisfaction values into one element `pairs`{.Agda} of the constructible universe, whose members are exactly the ordered pairs of a code in `AllCodes`{.Agda} with its satisfaction value. This is an instance of replacement applied to the uniquely valued graph formula, and it gives uniform satisfaction an internal graph. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.

The uniform satisfaction table `Table`{.Agda} assigns to each code in `AllCodes`{.Agda} a value, but a rule that assigns values from outside is not an element of the constructible universe, and constructions inside the universe act on sets. The question is how to turn the rule into a set. The answer is the usual one for a function: its graph. The chapter's own declarations mention neither `ds`{.Agda} nor `Ω♯r`{.Agda}; both are passed on to the imported chapters. Those on codes, uniform satisfaction, recursions and graphs take both, and the chapters on ordered pairs and on constructibility take `Ω♯r`{.Agda}.
<!--zh-->
对于一个可构造集合，本章把一致满足关系的各个取值汇集成可构造宇宙的一个元素 `pairs`{.Agda}，其成员恰是 `AllCodes`{.Agda} 中的码与它的满足关系取值所成的有序对。这是把替换公理用于取值唯一的图公式的一个实例，它给一致满足关系提供了内部的图。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。

一致满足关系表 `Table`{.Agda} 给 `AllCodes`{.Agda} 中的每个码指定一个取值，但这条从外部指定取值的规则并不是可构造宇宙的元素，而宇宙内部的构造作用于集合。问题在于如何把这条规则变成集合。答案是处理函数的通常办法：取它的图。本章自己的声明既不提到 `ds`{.Agda}，也不提到 `Ω♯r`{.Agda}；两者都被传给所导入的各章。关于码、一致满足关系、递归与图的各章同时带有这两个参数，关于有序对与可构造性的各章带有 `Ω♯r`{.Agda}。
<!--ja-->
構成可能集合に対して、本章は一様な充足関係の値を、構成可能宇宙の一つの要素 `pairs`{.Agda} に集める。その要素は、`AllCodes`{.Agda} の符号とその充足関係の値の順序対にちょうど一致する。これは値が一意なグラフの論理式に置換公理を適用した例であり、一様な充足関係に内部のグラフを与える。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。

一様な充足関係表 `Table`{.Agda} は `AllCodes`{.Agda} の各符号に値を割り当てるが、外から値を割り当てる規則は構成可能宇宙の要素ではなく、宇宙の内部の構成は集合に働く。問題は、この規則をどう集合にするかである。答えは関数についての通常のやり方、すなわちそのグラフをとることである。本章自身の宣言は `ds`{.Agda} にも `Ω♯r`{.Agda} にも触れず、両方が取り込む各章に渡される。符号、一様な充足関係、再帰、グラフの各章は両方を引数にとり、順序対と構成可能性の各章は `Ω♯r`{.Agda} を引数にとる。
<!--/-->

```agda
module L.Coding.SatisfactionGraphSet {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_] )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; _⊨̃_ )
open import L.Coding.CodeSet {ℓ} ds Ω♯r using ( AllCodes )
open import FOL.Syntax using ( Formula )
open import L.Coding.UniformSatisfaction {ℓ} ds Ω♯r using ( module Table )
open import L.Recursion {ℓ} ds Ω♯r using ( Recursion )
open import L.Recursion.Graph {ℓ} ds Ω♯r using () renaming ( module Graph to MapGraph )
```

<!--en-->
## The structure of the constructible universe

The elements of the constructible universe are sets together with a proof of constructibility, and `S`{.Agda} is the type of these elements. Membership in the ambient hierarchy is written `_∈ᵗ_`{.Agda}; it is the underlying type of the null proposition that membership gives.
<!--zh-->
## 可构造宇宙的结构

可构造宇宙的元素是带有可构造性证明的集合，`S`{.Agda} 是这些元素的类型。环境层级中的成员关系写作 `_∈ᵗ_`{.Agda}，它是成员关系所给出的零化命题的底层类型。
<!--ja-->
## 構成可能宇宙の構造

構成可能宇宙の要素は、構成可能性の証明を伴う集合であり、`S`{.Agda} はこれらの要素の型である。周囲の階層での帰属関係は `_∈ᵗ_`{.Agda} と書き、帰属関係が与える零化命題の基礎型である。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Formulas are read in the constructible universe by the shared satisfaction relation, imported from `L.Constructible`{.Agda}. It gives the satisfaction `_⊨̃_`{.Agda} of a formula under an environment as a null proposition. The structure is the ambient one restricted to the constructible sets, which is `𝒮̃ʟ`{.Agda}, and constants are interpreted by themselves. So `_⊨̃_`{.Agda} says directly that a formula holds in the constructible universe, with no comparison with the ambient semantics.
<!--zh-->
公式在可构造宇宙中由共用的满足关系读取，该关系从 `L.Constructible`{.Agda} 导入。它把一条公式在某个环境下的满足关系 `_⊨̃_`{.Agda} 给成零化命题。这里的结构是限制到可构造集合上的环境结构，即 `𝒮̃ʟ`{.Agda}，常元由它们自身解释。所以 `_⊨̃_`{.Agda} 直接说明一条公式在可构造宇宙中成立，而不需要与环境语义作比较。
<!--ja-->
論理式は、`L.Constructible`{.Agda} から取り込む共有の充足関係によって構成可能宇宙で読まれる。これは、環境のもとでの論理式の充足関係 `_⊨̃_`{.Agda} を零化命題として与える。構造は周囲の構造を構成可能集合に制限したもの、すなわち `𝒮̃ʟ`{.Agda} であり、定数はそれ自身によって解釈される。したがって `_⊨̃_`{.Agda} は、論理式が構成可能宇宙で成り立つことを直接述べ、周囲の意味論との比較は要らない。
<!--/-->

<!--en-->
## The graph of the satisfaction table

Fix a constructible set `W`{.Agda}. It serves twice: as the alphabet from which the constants of formulas are drawn, and as the range of the values that environments may take. The uniform satisfaction table assigns to every code in `AllCodes W`{.Agda} the set of environments that satisfy the coded formula. The module below builds the graph of this assignment. It first names the value at a code and records that the graph formula has exactly that value there. It then packages this as a recursion, whose graph set is collected by replacement.
<!--zh-->
## 满足关系表的图

固定可构造集合 `W`{.Agda}。它起两个作用：作为公式的常元所取自的字母表，以及作为环境可以取的值的范围。一致满足关系表给 `AllCodes W`{.Agda} 中的每个码指定满足该码所编码的公式的环境所成的集合。下面的模块构造这一指定的图。它先给出码处的取值的名字，并记录图公式在该处恰有这个取值；再把这些打包成一个递归，其图集合由替换公理收集。
<!--ja-->
## 充足関係表のグラフ

構成可能集合 `W`{.Agda} を固定する。これは二つの役割をもつ。論理式の定数が取られるアルファベットと、環境が取りうる値の範囲である。一様な充足関係表は、`AllCodes W`{.Agda} の各符号に、その符号が符号化する論理式を満たす環境の集合を割り当てる。次のモジュールは、この割り当てのグラフを作る。まず符号での値に名前を付け、グラフの論理式がそこでちょうどその値をもつことを記録する。次にそれを再帰としてまとめ、そのグラフの集合を置換によって集める。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module SatGraph (W : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`valOf`{.Agda}) For a code `x`{.Agda} in the domain, with a proof `mx`{.Agda} of membership in `AllCodes W`{.Agda}, the value `valOf x mx`{.Agda} is the unique value of the table at `x`{.Agda}. Here the table is `Table`{.Agda}, built from the recursion on all codes, and both of its parameters are the set `W`{.Agda}. The definition is opaque, so that later goals mention `valOf`{.Agda} and do not unfold the table.
<!--zh-->
**构造** (`valOf`{.Agda}) 对定义域中的码 `x`{.Agda}，连同属于 `AllCodes W`{.Agda} 的证明 `mx`{.Agda}，值 `valOf x mx`{.Agda} 是表在 `x`{.Agda} 处的唯一取值。这里的表是 `Table`{.Agda}，由全体码上的递归构造，它的两个参数都取集合 `W`{.Agda}。这个定义是不透明的，使后面的目标提到的是 `valOf`{.Agda}，而不展开这张表。
<!--ja-->
**構成** (`valOf`{.Agda}) 定義域の符号 `x`{.Agda} と、`AllCodes W`{.Agda} への所属の証明 `mx`{.Agda} に対して、値 `valOf x mx`{.Agda} は表の `x`{.Agda} での唯一の値である。ここでの表は `Table`{.Agda} であり、すべての符号の上の再帰から作られ、二つの引数はどちらも集合 `W`{.Agda} である。この定義は不透明であり、後のゴールに現れるのは `valOf`{.Agda} で、表は展開されない。
<!--/-->

```agda
  opaque
    valOf : (x : S) → x .fst ∈ᵗ (AllCodes W) .fst → S
    valOf x mx = Table.val W W x mx
```

<!--en-->
**Lemma** (`valOf≡`{.Agda}) The value is definitionally the table value. The equation holds by `refl`{.Agda} inside the opaque block, where the definition is visible, and it is the only way for the rest of the module to look through the seal.
<!--zh-->
**引理** (`valOf≡`{.Agda}) 这个值按定义就是表的取值。该等式在不透明块之内，即定义可见之处，由 `refl`{.Agda} 成立，它是模块其余部分透视这层封装的唯一途径。
<!--ja-->
**補題** (`valOf≡`{.Agda}) この値は定義上、表の値である。等式は不透明ブロックの内側、すなわち定義が見える場所で `refl`{.Agda} により成り立ち、モジュールの残りの部分が封印の中を見通す唯一の方法である。
<!--/-->

```agda
    valOf≡ : (x : S) (mx : x .fst ∈ᵗ (AllCodes W) .fst) → valOf x mx ≡ Table.val W W x mx
    valOf≡ x mx = refl
```

<!--en-->
**Construction** (`gr`{.Agda}) The graph formula of the table is the formula with two free variables, `Table.graph W W`{.Agda}. Its first position receives a proposed value and its second position receives a code, so the relation it defines is the candidate relation between codes and values. The block is private and opaque, and the clause `unfolding valOf`{.Agda} lets it see the definition of `valOf`{.Agda}; the two facts about the graph below live in the same block.
<!--zh-->
**构造** (`gr`{.Agda}) 表的图公式是带两个自由变元的公式 `Table.graph W W`{.Agda}。它的第一个位置接收一个拟取的值，第二个位置接收一个码，所以它所定义的关系，就是码与值之间的候选关系。这个块是私有且不透明的，子句 `unfolding valOf`{.Agda} 让它能看到 `valOf`{.Agda} 的定义；下面关于图的两个事实在同一个块中。
<!--ja-->
**構成** (`gr`{.Agda}) 表のグラフの論理式は、二つの自由変数をもつ論理式 `Table.graph W W`{.Agda} である。その第一の位置は仮の値を、第二の位置は符号を受け取るので、それが定める関係は、符号と値の間の候補の関係である。このブロックは非公開かつ不透明であり、節 `unfolding valOf`{.Agda} によって `valOf`{.Agda} の定義が見える。グラフについての以下の二つの事実は同じブロックの中にある。
<!--/-->

```agda
  private
    opaque
      unfolding valOf
      gr : Formula S 2
      gr = Table.graph W W
```

<!--en-->
Two facts make the graph formula functional. The first, existence, says that the table value satisfies the formula at its code. This is the centre of the contractibility `Table.funct`{.Agda} of values.

**Lemma** (`defines'`{.Agda}) For a code `x`{.Agda} in the domain, the environment `valOf x mx ∷ x ∷ []`{.Agda} satisfies `gr`{.Agda}.
<!--zh-->
两个事实使图公式具有函数性。第一个是存在性，说明表的取值在它的码处满足该公式。这是取值的可缩性 `Table.funct`{.Agda} 的中心。

**引理** (`defines'`{.Agda}) 对定义域中的码 `x`{.Agda}，环境 `valOf x mx ∷ x ∷ []`{.Agda} 满足 `gr`{.Agda}。
<!--ja-->
二つの事実がグラフの論理式を関数的にする。第一は存在であり、表の値がその符号でこの論理式を満たすことを述べる。これは値の可縮性 `Table.funct`{.Agda} の中心である。

**補題** (`defines'`{.Agda}) 定義域の符号 `x`{.Agda} について、環境 `valOf x mx ∷ x ∷ []`{.Agda} は `gr`{.Agda} を満たす。
<!--/-->

```agda
      defines' : (x : S) (mx : x .fst ∈ᵗ (AllCodes W) .fst) → ⟨ (valOf x mx ∷ x ∷ []) ⊨̃ gr ⟩♯
      defines' x mx = Table.funct W W x mx .fst .snd
```

<!--en-->
The second fact, uniqueness, says that any other value satisfying the formula at the same code is the table value. It is the symmetry of the uniqueness principle `Table.val-uniq`{.Agda} of the table.

**Lemma** (`only'`{.Agda}) If an environment `y ∷ x ∷ []`{.Agda} satisfies `gr`{.Agda}, then `y`{.Agda} equals `valOf x mx`{.Agda}.
<!--zh-->
第二个事实是唯一性，说明在同一个码处满足该公式的任何其他取值就是表的取值。它是表的唯一性原理 `Table.val-uniq`{.Agda} 的对称形式。

**引理** (`only'`{.Agda}) 若环境 `y ∷ x ∷ []`{.Agda} 满足 `gr`{.Agda}，则 `y`{.Agda} 等于 `valOf x mx`{.Agda}。
<!--ja-->
第二は一意性であり、同じ符号でこの論理式を満たす他の値は表の値に等しいことを述べる。これは表の一意性原理 `Table.val-uniq`{.Agda} の対称形である。

**補題** (`only'`{.Agda}) 環境 `y ∷ x ∷ []`{.Agda} が `gr`{.Agda} を満たすなら、`y`{.Agda} は `valOf x mx`{.Agda} に等しい。
<!--/-->

```agda
      only' : (x : S) (mx : x .fst ∈ᵗ (AllCodes W) .fst) (y : S) → ⟨ (y ∷ x ∷ []) ⊨̃ gr ⟩♯ → y ≡ valOf x mx
      only' x mx y h = sym (Table.val-uniq W W x mx y h)
```

<!--en-->
**Construction** (`M`{.Agda}) For each code, the type of solutions of `gr`{.Agda} is contractible. Its centre is the pair of `valOf x mx`{.Agda} and the proof `defines'`{.Agda} that this value satisfies `gr`{.Agda}. Given another solution `(y , h)`{.Agda}, `only'`{.Agda} identifies the values. The remaining components are proofs of a proposition, so `Σ≡Prop`{.Agda} lifts the equality of values to equality of the pairs. This contractibility is the functionality that replacement requires, and with the domain `AllCodes W`{.Agda} and the formula `gr`{.Agda} it makes a recursion.
<!--zh-->
**构造** (`M`{.Agda}) 对每个码，`gr`{.Agda} 的解所成的类型是可缩的。它的中心是 `valOf x mx`{.Agda} 与证明 `defines'`{.Agda} 的序对，后者说明这个值满足 `gr`{.Agda}。给定另一个解 `(y , h)`{.Agda}，`only'`{.Agda} 把两个值等同。其余分量是命题的证明，所以 `Σ≡Prop`{.Agda} 把取值的相等提升为序对的相等。这一可缩性就是替换公理所需要的函数性，连同定义域 `AllCodes W`{.Agda} 与公式 `gr`{.Agda}，它构成一个递归。
<!--ja-->
**構成** (`M`{.Agda}) 各符号について、`gr`{.Agda} の解の型は可縮である。その中心は `valOf x mx`{.Agda} と、この値が `gr`{.Agda} を満たすことの証明 `defines'`{.Agda} の対である。別の解 `(y , h)`{.Agda} が与えられたら、`only'`{.Agda} が値を同一視する。残りの成分は命題の証明なので、`Σ≡Prop`{.Agda} が値の等式を対の等式に持ち上げる。この可縮性が置換の要求する関数性であり、定義域 `AllCodes W`{.Agda} と論理式 `gr`{.Agda} とともに再帰をなす。
<!--/-->

```agda
    M : Recursion
    M = record
      { dom = AllCodes W ; graph = gr
      ; funct = λ x mx → (valOf x mx , defines' x mx)
          , λ { (y , h) → Σ≡Prop (λ w → ((w ∷ x ∷ []) ⊨̃ gr) .fst .snd) (sym (only' x mx y h)) } }
```

<!--en-->
The module [Graph](L.Recursion.Graph.html#Graph){.Agda} of the chapter on graphs, imported here as `MapGraph`{.Agda}, applies replacement to a recursion and collects the ordered pairs of an input and its value. We open it at `M`{.Agda} under the name `G`{.Agda}, keeping the set `F`{.Agda} of pairs and the two laws about it that the next declarations quote.
<!--zh-->
关于图的章节中的模块 [Graph](L.Recursion.Graph.html#Graph){.Agda} 在本章以 `MapGraph`{.Agda} 之名引入，它把替换公理用于一个递归，收集输入与其取值的有序对。我们在 `M`{.Agda} 处以 `G`{.Agda} 之名打开它，保留有序对的集合 `F`{.Agda}，以及下面的声明所引用的关于它的两条定律。
<!--ja-->
グラフの章のモジュール [Graph](L.Recursion.Graph.html#Graph){.Agda} は、本章では `MapGraph`{.Agda} という名前で読み込まれ、再帰に置換を適用して、入力とその値の順序対を集める。これを `M`{.Agda} で `G`{.Agda} という名前で開き、順序対の集合 `F`{.Agda} と、以下の宣言が引用するそれについての二つの法則を残す。
<!--/-->

```agda
    module G = MapGraph M using ( F; F-in; pair-out )
```

<!--en-->
**Construction** (`pairs`{.Agda}) The graph set is the set `F`{.Agda} of the pair recursion. It is a constructible set, so the graph is internal to the constructible universe: the domain, the values and the pairs are all constructible, and replacement forms their pairs as one set. The ordered pairs themselves are formed in the ambient hierarchy by `pr`{.Agda}. The block is opaque, and the three laws that follow are written inside it, where `pairs`{.Agda} is visible.
<!--zh-->
**构造** (`pairs`{.Agda}) 图集合是对偶递归的集合 `F`{.Agda}。它是可构造集合，所以这张图在可构造宇宙内部：定义域、取值与有序对都是可构造的，替换公理把它们的有序对形成一个集合。有序对本身由 `pr`{.Agda} 在环境层级中形成。这个块是不透明的，随后的三条定律就写在块内，在那里 `pairs`{.Agda} 是可见的。
<!--ja-->
**構成** (`pairs`{.Agda}) グラフの集合は、対の再帰の集合 `F`{.Agda} である。それは構成可能集合なので、このグラフは構成可能宇宙の内部にある。定義域、値、対はすべて構成可能であり、置換がそれらの対を一つの集合として形成する。順序対そのものは `pr`{.Agda} によって周囲の階層で作られる。このブロックは不透明であり、続く三つの法則はその内側に書かれ、そこでは `pairs`{.Agda} が見える。
<!--/-->

```agda
  opaque
    pairs : S
    pairs = G.F
```

<!--en-->
**Lemma** (`pairs-in`{.Agda}) Every code in `AllCodes W`{.Agda} contributes its pair: the ordered pair of the underlying code and its satisfaction value belongs to `pairs`{.Agda}. This is the law `F-in`{.Agda} of the graph.
<!--zh-->
**引理** (`pairs-in`{.Agda}) `AllCodes W`{.Agda} 中的每个码都贡献它的有序对：底层的码与它的满足关系取值的有序对属于 `pairs`{.Agda}。这是图的定律 `F-in`{.Agda}。
<!--ja-->
**補題** (`pairs-in`{.Agda}) `AllCodes W`{.Agda} の各符号がその対を寄与する。基礎となる符号とその充足関係の値の順序対は `pairs`{.Agda} に属する。これはグラフの法則 `F-in`{.Agda} である。
<!--/-->

```agda
    pairs-in : (x : S) (mx : x .fst ∈ᵗ (AllCodes W) .fst) → pr (x .fst) ((valOf x mx) .fst) ∈ᵗ pairs .fst
    pairs-in = G.F-in
```

<!--en-->
**Lemma** (`pairs-out`{.Agda}) Conversely, suppose that the ordered pair of `x`{.Agda} and `y`{.Agda} belongs to `pairs`{.Agda}. Then `x`{.Agda} belongs to `AllCodes W`{.Agda}, and `y`{.Agda} is the value at `x`{.Agda}. The conclusion is an actual pair of a membership proof and an equation, with no truncation, because the graph law behind it eliminates its sheaf existential into a null proposition.
<!--zh-->
**引理** (`pairs-out`{.Agda}) 反过来，设 `x`{.Agda} 与 `y`{.Agda} 的有序对属于 `pairs`{.Agda}。则 `x`{.Agda} 属于 `AllCodes W`{.Agda}，并且 `y`{.Agda} 是 `x`{.Agda} 处的取值。结论是成员关系证明与等式的真正序对，没有截断，因为它所依据的图定律把其中的层化存在量化消去到了一个零化命题之中。
<!--ja-->
**補題** (`pairs-out`{.Agda}) 逆に、`x`{.Agda} と `y`{.Agda} の順序対が `pairs`{.Agda} に属するとする。このとき `x`{.Agda} は `AllCodes W`{.Agda} に属し、`y`{.Agda} は `x`{.Agda} での値である。結論は所属の証明と等式の実際の対であり、切り詰めはない。その根拠となるグラフの法則が、層化存在量化を零化命題の中へ除去しているからである。
<!--/-->

```agda
    pairs-out : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ pairs .fst
              → Σ[ mx ∶ x .fst ∈ᵗ (AllCodes W) .fst ] (y .fst ≡ (valOf x mx) .fst)
    pairs-out = G.pair-out
```

<!--en-->
**Lemma** (`pairs-shape`{.Agda}) An arbitrary member of `pairs`{.Agda} need not be displayed as an ordered pair. The general image law therefore gives only a sheaf existential: a code `x`{.Agda}, a membership proof `mx`{.Agda} and an equation exhibiting the member as the pair of `x`{.Agda} and its value. The weakness is inherited from membership in the image of replacement.
<!--zh-->
**引理** (`pairs-shape`{.Agda}) `pairs`{.Agda} 的任意元素不一定直接显示为有序对。所以一般的像定律只给出层化存在量化：一个码 `x`{.Agda}、一个成员关系证明 `mx`{.Agda} 以及一个等式，把这个元素表示为 `x`{.Agda} 与它的取值的有序对。这种较弱的形式继承自替换的像中的成员关系。
<!--ja-->
**補題** (`pairs-shape`{.Agda}) `pairs`{.Agda} の任意の要素が、順序対として表示されているとは限らない。したがって一般の像の法則が与えるのは層化存在量化だけである。符号 `x`{.Agda}、所属の証明 `mx`{.Agda}、要素を `x`{.Agda} とその値の対として示す等式である。この弱さは、置換の像への所属から受け継がれる。
<!--/-->

```agda
    pairs-shape : (e : S) → e .fst ∈ᵗ pairs .fst
                → ∥ Σ[ x ∶ S ] Σ[ mx ∶ x .fst ∈ᵗ (AllCodes W) .fst ] (e .fst ≡ pr (x .fst) ((valOf x mx) .fst)) ∥♯[ ℓ ]
    pairs-shape e h = MapGraph.F-out M (e .fst) h
```

</div>
</details>

<!--en-->
## Recap

The chapter turned the uniform satisfaction table into a set. The value at a code and the two facts about the graph formula, existence by `defines'`{.Agda} and uniqueness by `only'`{.Agda}, make the table a recursion `M`{.Agda}. Replacement collects its graph into the set `pairs`{.Agda}, and three laws describe that set: `pairs-in`{.Agda} for the displayed pairs, `pairs-out`{.Agda} for reading both coordinates of a pair known to lie in it, and `pairs-shape`{.Agda} for an arbitrary member. Thus uniform satisfaction has an internal graph for the formulas whose constants and environments range over `W`{.Agda}.
<!--zh-->
## 回顾

本章把一致满足关系表变成了集合。码处的取值，以及图公式的两个事实，即由 `defines'`{.Agda} 给出的存在性与由 `only'`{.Agda} 给出的唯一性，使这张表成为递归 `M`{.Agda}。替换公理把它的图收集成集合 `pairs`{.Agda}，三条定律描述这个集合：`pairs-in`{.Agda} 针对显示出的有序对，`pairs-out`{.Agda} 用于读出已知属于它的有序对的两个坐标，`pairs-shape`{.Agda} 针对任意元素。因此，对于常元与环境都取自 `W`{.Agda} 的公式，一致满足关系有了内部的图。
<!--ja-->
## まとめ

本章は一様な充足関係表を集合に変えた。符号での値と、グラフの論理式についての二つの事実、すなわち `defines'`{.Agda} による存在と `only'`{.Agda} による一意性が、この表を再帰 `M`{.Agda} にする。置換がそのグラフを集合 `pairs`{.Agda} に集め、三つの法則がこの集合を記述する。`pairs-in`{.Agda} は表示された対について、`pairs-out`{.Agda} はそれに属すと分かっている対の二つの座標を読み取るために、`pairs-shape`{.Agda} は任意の要素についてである。したがって、定数と環境が `W`{.Agda} にわたる論理式について、一様な充足関係は内部のグラフをもつ。
<!--/-->
