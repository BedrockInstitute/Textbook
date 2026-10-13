```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Soundness and completeness of the closed code domain
<!--zh-->
# 封闭码定义域的可靠性与完备性
<!--ja-->
# 閉じた符号の定義域の健全性と完全性
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter proves that the description `codesAt`{.Agda} of the closed code domain is adequate in both directions. Sets satisfying its shape half have members that decode to formula keys (`CodesSound`{.Agda}), the key of every formula over the alphabet belongs to any set satisfying its closure half (`CodesComplete`{.Agda}), and the set `AllCodes`{.Agda} satisfies `codesAt`{.Agda} (`CodesHolds`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章证明描述封闭公式码定义域的 `codesAt`{.Agda} 在两个方向上都是充分的。满足其形状部分的集合，其成员都能解码为公式的键 (`CodesSound`{.Agda})；以该字母表为常元的每条公式的键都属于任何满足其封闭部分的集合 (`CodesComplete`{.Agda})；集合 `AllCodes`{.Agda} 则满足 `codesAt`{.Agda}(`CodesHolds`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、閉じた符号の定義域を記述する `codesAt`{.Agda} が両方向で妥当であることを証明する。その形の部分を満たす集合の要素は論理式の鍵へ復号される (`CodesSound`{.Agda})。そのアルファベット上のすべての論理式の鍵は、閉性の部分を満たす任意の集合に属する (`CodesComplete`{.Agda})。そして集合 `AllCodes`{.Agda} は `codesAt`{.Agda} を満たす (`CodesHolds`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.CodeDomainAdequacy {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯⁺; ⟨_⟩♯; ∥_∥♯[_]; isNull; null∥∥♯; squash♯; ∣_∣♯; map♯; bind♯; null⊥
        ; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; Term; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∃̇∈; ∀̇∈ )
open import V.Hierarchy {ℓ} using ( V♯; trunc; sep; _∈_; 𝒮̃ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( #_; sucV )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; #-inj′; #mono )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; _⊨̃_ )
open import L.Coding.Environment {ℓ} Ω♯r using ( env )
open import L.Coding.EnvironmentSet {ℓ} ds Ω♯r using ( envSet )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( numeralL-fst; sucʟ; sucʟ-fst )
open import L.Coding.Model {ℓ} Ω♯r using ( appAt; appAt-adequate; container )
open import L.Coding.Expressions {ℓ} Ω♯r using
  ( sucAtL; tagAtL-adequate; i0; i1; i2; i3; i4; i5; i6; i7; i8; sh; nn )
import L.Coding.Expressions {ℓ} Ω♯r as CodingExpressions
open import L.Coding.Quantification {ℓ} Ω♯r using
  ( pr-out; pr-in; down; fstS; sndS; suc-out; suc-in; sndEx; sndAll; bothEx; sndEx-out; sndAll-in; bothEx-out; bothAll-in; fillSnd; fillBoth; useSnd; useBoth; f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; bigOr-in; bigOr-out )
open import L.Coding.EnvironmentTower {ℓ} ds Ω♯r using ( module Tower )
open import L.Coding.CodeDomain {ℓ} Ω♯r using
  ( isTm; keyUp; keyExpr; atomKeyExpr; bndKeyExpr
  ; unKey; binKey; atomKey; bndKey
  ; Tags; shN; module Shape; shapeAt; module Close; closeAt; codesAt )
open import L.Coding.CodeAlphabet {ℓ} Ω♯r using ( module Alphabet )
open import L.Coding.Closure {ℓ} Ω♯r using ( closedAt; closedAt-in; binSameClosed-in; unSuccClosed-in; binSuccClosed-in )
open import L.Coding.CodeShape {ℓ} Ω♯r using
  ( shapedAt; shaped-in; ShapeWit; BinWit; bothTm; fstTm; noneB; isTmAt )
open import L.Coding.CodeSet {ℓ} ds Ω♯r using
  ( AllCodes; AllCodes-out; key∈AllCodes; keyS; codeS; witnessAt-out )
open import V.Ordinal {ℓ} Ω♯r using ( ∈#-elim )
```

<!--en-->
## Two directions of adequacy

The description `codesAt`{.Agda} of the closed code domain has two halves. The shape half `shapeAt`{.Agda} inspects the members of a candidate set: each must be a key, an arity taken from a tower of arities, paired with a tagged payload of one of ten forms. The closure half `closeAt`{.Agda} goes in the generating direction: whenever the legal terms and subkeys that a constructor demands are present, the key built from them is present. Taken together they should single out the keys of the formulas over the alphabet, and this chapter proves it in two directions. Soundness needs the shape half and the fact that the recorded arities are numerals, and shows that every member decodes to a formula key. Completeness needs the closure half and the fact that the tower holds the canonical entries, and shows that the key of every formula belongs to the set. The set `AllCodes`{.Agda} satisfies both halves.

Every existence claim below is a sheaf existential, so no decoding of a member is ever chosen. A sheaf existential is eliminated only into a null proposition: by `recΩ`{.Agda} when the goal is given as a truth value, and by `bind♯`{.Agda} or `map♯`{.Agda} when the goal is again a sheaf existential. The description principle enters only through the imported chapters that construct the environment sets, the environment tower and the set of all codes. Membership in the [hierarchy]{.term-ref #hierarchy} is written `_∈ᵗ_`{.Agda}.
<!--zh-->
## 充分性的两个方向

封闭码定义域的描述 `codesAt`{.Agda} 由两部分组成。形状部分 `shapeAt`{.Agda} 检查候选集合的成员：每个成员都必须是一个键，即取自元数之塔的元数，配上十种形式之一的带标签载荷。封闭部分 `closeAt`{.Agda} 沿生成的方向陈述：只要某个构造子所要求的合法词项与子键都在，由它们造出的键也在。两部分合起来，应当恰好挑出以该字母表为常元的公式的键，本章从两个方向证明这一点。可靠性需要形状部分，以及所记录的元数都是数码这一事实，并说明每个成员都能解码为公式的键。完备性需要封闭部分，以及塔含有典范条目这一事实，并说明每条公式的键都属于该集合。集合 `AllCodes`{.Agda} 同时满足这两部分。

下面的每个存在性论断都是层化存在量化，所以从不选定某个成员的解码。层化存在量化只能向零化命题消去：目标以真值给出时用 `recΩ`{.Agda}，目标仍是层化存在量化时用 `bind♯`{.Agda} 或 `map♯`{.Agda}。描述原理只通过被导入的几章进入，这些章构造环境集、环境塔和全体码之集。[层级]{.term-ref #hierarchy}中的成员关系写作 `_∈ᵗ_`{.Agda}。
<!--ja-->
## 妥当性の二つの方向

閉じた符号の定義域の記述 `codesAt`{.Agda} は二つの部分からなる。形の部分 `shapeAt`{.Agda} は候補の集合の要素を調べる。各要素は鍵、すなわちアリティの塔から取ったアリティと、十通りの形のどれかをとるタグ付きのペイロードの組でなければならない。閉性の部分 `closeAt`{.Agda} は生成する向きの主張である。構成子が要求する正当な項と部分鍵がそろっているとき、それらから作られる鍵も存在する。二つを合わせると、アルファベット上の論理式の鍵だけが選び出されるはずであり、本章はこれを二つの方向から証明する。健全性は形の部分と、記録されたアリティが数項であるという事実を必要とし、すべての要素が論理式の鍵へ復号されることを示す。完全性は閉性の部分と、塔が正準な項目をもつという事実を必要とし、すべての論理式の鍵がその集合に属することを示す。集合 `AllCodes`{.Agda} は両方の部分を満たす。

以下の存在の主張はすべて層化存在量化であり、要素の復号が選ばれることはない。層化存在量化は零化命題へしか除去できない。目標が真理値として与えられるときは `recΩ`{.Agda} を、目標がふたたび層化存在量化であるときは `bind♯`{.Agda} または `map♯`{.Agda} を用いる。記述原理は、環境集合、環境の塔、すべての符号の集合を構成する、取り込んだ章を通してのみ入る。[階層]{.term-ref #hierarchy}での所属は `_∈ᵗ_`{.Agda} と書く。
<!--/-->

```agda
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Four pieces of vocabulary are needed. The module `E`{.Agda} is the expression language of nested pairs: a key is written once as an expression of slots and pairs, and the expression turns into a membership formula. The conversions `toℕ<n`{.Agda}, `fromℕ'`{.Agda} and `toFromId'`{.Agda} pass between a natural number below `n`{.Agda} and an index of `Fin n`{.Agda}. The carrier `S`{.Agda} holds the constructible sets, over which every formula below is read, and `_∧̃_`{.Agda} is the conjunction of null propositions.
<!--zh-->
这里需要四件词汇。模块 `E`{.Agda} 是嵌套有序对的表达式语言：一个键只写一次，写成由槽位和有序对构成的表达式，再把这个表达式变成成员关系公式。转换函数 `toℕ<n`{.Agda}、`fromℕ'`{.Agda} 与 `toFromId'`{.Agda} 在小于 `n`{.Agda} 的自然数与 `Fin n`{.Agda} 的下标之间往返。载体 `S`{.Agda} 含有可构造集合，下面的每条公式都在它上面读出；`_∧̃_`{.Agda} 是零化命题的合取。
<!--ja-->
ここでは四つの語彙が要る。モジュール `E`{.Agda} は入れ子の順序対の式の言語である。鍵はスロットと順序対からなる式として一度だけ書かれ、その式が所属の論理式になる。変換 `toℕ<n`{.Agda}、`fromℕ'`{.Agda}、`toFromId'`{.Agda} は、`n`{.Agda} より小さい自然数と `Fin n`{.Agda} の添字の間を行き来する。台 `S`{.Agda} は構成可能集合を含み、以下の論理式はすべてその上で読まれる。`_∧̃_`{.Agda} は零化命題の連言である。
<!--/-->

```agda
module E = CodingExpressions.PairExpression
open import Cubical.Data.FinData.Properties using ( toℕ<n; fromℕ'; toFromId' )
open ZFStructure 𝒮̃ʟ using ( S )
open Connectives {ℓ} using ( _∧̃_ )
```

<!--en-->
Satisfaction of a formula over `S`{.Agda} comes from the absoluteness framework instantiated at the constructible universe, an instance that `L.Constructible`{.Agda} applies once and shares with every later chapter. We write it `δ ⊨̃ φ`{.Agda} for an environment `δ`{.Agda} and a formula `φ`{.Agda}; it is a null proposition, and `⟨ δ ⊨̃ φ ⟩♯`{.Agda} is its underlying type.
<!--zh-->
`S`{.Agda} 上公式的满足关系来自绝对性框架在可构造宇宙处的实例；这个实例由 `L.Constructible`{.Agda} 只应用一次，并为后续各章共用。对环境 `δ`{.Agda} 与公式 `φ`{.Agda}，我们把它写作 `δ ⊨̃ φ`{.Agda}；它是零化命题，`⟨ δ ⊨̃ φ ⟩♯`{.Agda} 是它的底层类型。
<!--ja-->
`S`{.Agda} 上の論理式の充足関係は、絶対性の枠組みを構成可能宇宙で具体化したものから来る。この実例は `L.Constructible`{.Agda} が一度だけ適用し、後の章が共有する。環境 `δ`{.Agda} と論理式 `φ`{.Agda} に対してそれを `δ ⊨̃ φ`{.Agda} と書く。これは零化命題であり、`⟨ δ ⊨̃ φ ⟩♯`{.Agda} がその基礎となる型である。
<!--/-->

<!--en-->
## Keys in the ambient hierarchy

The formulas `shapeAt`{.Agda} and `closeAt`{.Agda} speak about a candidate set from inside the model. To compare them with the grammar of formulas we first need the same conditions as statements about sets of the hierarchy, outside the model: when is a set the code of a term, and when is a set a key? This section states these conditions. The sections after it show that satisfying the formulas is equivalent to them.

**Definition** (`IsTmV`{.Agda}) The statement `IsTmV Wv t ar`{.Agda} says that `t`{.Agda} is the code of a term at the arity `ar`{.Agda}, with constants taken from the working set `Wv`{.Agda}. Merely, `t`{.Agda} is either the pair of the tag zero with an element `x`{.Agda} of `Wv`{.Agda}, the code of a constant, or the pair of the tag one with an element `i`{.Agda} of `ar`{.Agda}, the code of a variable. Here `ar`{.Agda} is an arbitrary set. Only when it is the numeral of a number does membership in it mean a variable position below that arity.
<!--zh-->
## 外围层级中的键

公式 `shapeAt`{.Agda} 与 `closeAt`{.Agda} 从模型内部谈论一个候选集合。要把它们与公式的文法相比较，我们首先需要把同样的条件表述为关于[层级]{.term-ref #hierarchy}中集合的断言，也就是模型之外的断言：一个集合何时是词项的码，一个集合何时是键？本节陈述这些条件，其后各节证明：满足这两条公式与这些条件等价。

**定义** (`IsTmV`{.Agda}) 断言 `IsTmV Wv t ar`{.Agda} 说，`t`{.Agda} 是元数 `ar`{.Agda} 处某个词项的码，其中的常元取自工作集 `Wv`{.Agda}。`t`{.Agda} 仅仅是下列两者之一：标签零与 `Wv`{.Agda} 的某个元素 `x`{.Agda} 的有序对，即常元的码；标签一与 `ar`{.Agda} 的某个元素 `i`{.Agda} 的有序对，即变元的码。这里的 `ar`{.Agda} 是任意集合。只有当它是某个自然数的数码时，属于它才表示低于该元数的变元位置。
<!--ja-->
## 外側の階層での鍵

論理式 `shapeAt`{.Agda} と `closeAt`{.Agda} は、候補の集合についてモデルの内側から語る。これらを論理式の文法と比べるには、まず同じ条件を、モデルの外にある階層の集合についての主張として述べる必要がある。集合はいつ項の符号であり、集合はいつ鍵であるのか。本節がこれらの条件を述べ、続く各節で、これらの論理式を充足することがそれらの条件と同値であることを示す。

**定義** (`IsTmV`{.Agda}) 主張 `IsTmV Wv t ar`{.Agda} は、`t`{.Agda} がアリティ `ar`{.Agda} での項の符号であり、その定数が作業集合 `Wv`{.Agda} から取られていることを述べる。単に存在する形で、`t`{.Agda} はタグ零と `Wv`{.Agda} の要素 `x`{.Agda} の順序対、すなわち定数の符号であるか、タグ一と `ar`{.Agda} の要素 `i`{.Agda} の順序対、すなわち変数の符号である。ここで `ar`{.Agda} は任意の集合である。それがある自然数の数項であるときにだけ、それへの所属はそのアリティより小さい変数の位置を意味する。
<!--/-->

```agda
IsTmV : V♯ → V♯ → V♯ → Type (ℓ-suc ℓ)
IsTmV Wv t ar = ∥ (Σ[ x ∶ V♯ ] ((t ≡ pr (# 0) x) × (x ∈ᵗ Wv)))
                ⊎ (Σ[ i ∶ V♯ ] ((t ≡ pr (# 1) i) × (i ∈ᵗ ar))) ∥♯[ ℓ ]
```

<!--en-->
The payload of a key is subject to five kinds of condition, one for each shape of constructor. The module below fixes a working set `Wv`{.Agda} of constants and a candidate domain `Cv`{.Agda}, and states the five conditions about sets, the choice among them by the tag number, and finally what it means to be a key. Throughout, `ar`{.Agda} is the arity and `r`{.Agda} the payload.
<!--zh-->
键的载荷要满足五类条件，每种构造子形状各有一类。下面的模块固定常元的工作集 `Wv`{.Agda} 与候选定义域 `Cv`{.Agda}，对集合陈述这五个条件，陈述如何按标签编号在其中选择，最后陈述成为键是什么意思。在整个模块中，`ar`{.Agda} 是元数，`r`{.Agda} 是载荷。
<!--ja-->
鍵のペイロードには、構成子の形ごとに一つずつ、五種類の条件が課される。次のモジュールは、定数の作業集合 `Wv`{.Agda} と候補の定義域 `Cv`{.Agda} を固定し、集合についての五つの条件、タグの番号によるそれらの選択、そして最後に鍵であるとは何かを述べる。モジュールを通じて、`ar`{.Agda} はアリティ、`r`{.Agda} はペイロードである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module CodesSem (Wv Cv : V♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`AtomP`{.Agda} `BinP`{.Agda} `ConP`{.Agda}) The first three conditions all take an arity and a payload, so one signature serves for all five.

- `AtomP`{.Agda} Merely, the payload is a pair of two term codes at the arity `ar`{.Agda}.
- `BinP`{.Agda} Merely, the payload is a pair `(a , b)`{.Agda} such that the keys `pr ar a`{.Agda} and `pr ar b`{.Agda}, the codes `a`{.Agda} and `b`{.Agda} at the same arity, belong to `Cv`{.Agda}.
- `ConP`{.Agda} The payload is the numeral zero. This is a plain equation, with no existential witness.
<!--zh-->
**构造** (`AtomP`{.Agda} `BinP`{.Agda} `ConP`{.Agda}) 前三个条件都以一个元数和一个载荷为参数，所以五个条件共用同一个签名。

- `AtomP`{.Agda} 载荷仅仅是元数 `ar`{.Agda} 处两个词项码所成的有序对。
- `BinP`{.Agda} 载荷仅仅是有序对 `(a , b)`{.Agda}，使得键 `pr ar a`{.Agda} 与 `pr ar b`{.Agda}，即同一元数处的码 `a`{.Agda} 与 `b`{.Agda}，都属于 `Cv`{.Agda}。
- `ConP`{.Agda} 载荷是数码零。这是一个单纯的等式，不含存在见证。
<!--ja-->
**構成** (`AtomP`{.Agda} `BinP`{.Agda} `ConP`{.Agda}) 最初の三つの条件はどれもアリティとペイロードを取るので、五つの条件が一つのシグネチャを共有する。

- `AtomP`{.Agda} 単に存在する形で、ペイロードはアリティ `ar`{.Agda} での二つの項の符号の順序対である。
- `BinP`{.Agda} 単に存在する形で、ペイロードは順序対 `(a , b)`{.Agda} であり、同じアリティでの符号 `a`{.Agda} と `b`{.Agda} の鍵 `pr ar a`{.Agda} と `pr ar b`{.Agda} がともに `Cv`{.Agda} に属する。
- `ConP`{.Agda} ペイロードは数項の零である。これは単なる等式であり、存在の証人を含まない。
<!--/-->

```agda
  AtomP BinP ConP QuP BqP : V♯ → V♯ → Type (ℓ-suc ℓ)
  AtomP ar r = ∥ Σ[ t ∶ V♯ ] Σ[ u ∶ V♯ ] ((r ≡ pr t u) × (IsTmV Wv t ar × IsTmV Wv u ar)) ∥♯[ ℓ ]
  BinP ar r = ∥ Σ[ a ∶ V♯ ] Σ[ b ∶ V♯ ] ((r ≡ pr a b) × ((pr ar a ∈ᵗ Cv) × (pr ar b ∈ᵗ Cv))) ∥♯[ ℓ ]
  ConP ar r = r ≡ # 0
```

<!--en-->
**Construction** (`QuP`{.Agda} `BqP`{.Agda}) The two quantifier conditions move to the successor arity, because the body of a quantifier binds one more variable.

- `QuP`{.Agda} The key `pr (sucV ar) r`{.Agda}, of the successor arity with the payload as its code, belongs to `Cv`{.Agda}. This is a membership, not an existential.
- `BqP`{.Agda} Merely, the payload is a pair `(t , a)`{.Agda} of a term code `t`{.Agda} at the arity `ar`{.Agda} and a body code `a`{.Agda} such that `pr (sucV ar) a`{.Agda} belongs to `Cv`{.Agda}.
<!--zh-->
**构造** (`QuP`{.Agda} `BqP`{.Agda}) 两个量词条件移到后继元数，因为量词的主体多约束一个变元。

- `QuP`{.Agda} 以后继元数为元数、以载荷为码的键 `pr (sucV ar) r`{.Agda} 属于 `Cv`{.Agda}。这是一个成员关系，不是存在量化。
- `BqP`{.Agda} 载荷仅仅是有序对 `(t , a)`{.Agda}，其中 `t`{.Agda} 是元数 `ar`{.Agda} 处的词项码，`a`{.Agda} 是主体的码，使得 `pr (sucV ar) a`{.Agda} 属于 `Cv`{.Agda}。
<!--ja-->
**構成** (`QuP`{.Agda} `BqP`{.Agda}) 二つの量化子の条件は後者のアリティへ移る。量化子の本体がもう一つ変数を束縛するからである。

- `QuP`{.Agda} 後者のアリティをアリティとし、ペイロードを符号とする鍵 `pr (sucV ar) r`{.Agda} が `Cv`{.Agda} に属する。これは所属であり、存在量化ではない。
- `BqP`{.Agda} 単に存在する形で、ペイロードは順序対 `(t , a)`{.Agda} であり、`t`{.Agda} はアリティ `ar`{.Agda} での項の符号、`a`{.Agda} は本体の符号で、`pr (sucV ar) a`{.Agda} が `Cv`{.Agda} に属する。
<!--/-->

```agda
  QuP ar r = pr (sucV ar) r ∈ᵗ Cv
  BqP ar r = ∥ Σ[ t ∶ V♯ ] Σ[ a ∶ V♯ ] ((r ≡ pr t a) × (IsTmV Wv t ar × (pr (sucV ar) a ∈ᵗ Cv))) ∥♯[ ℓ ]
```

<!--en-->
**Construction** (`PayN`{.Agda}) The condition that applies is chosen by the number of the tag. It is defined on all natural numbers, so that the clauses can be written with numerals. The tags zero and one, membership and equality, share the atomic condition, and the tags two and three, conjunction and disjunction, share the binary condition.
<!--zh-->
**构造** (`PayN`{.Agda}) 适用哪个条件，由标签的编号选定。它定义在全体自然数上，这样各条子句就可以用数码来写。标签零与一，即成员关系与等词，共用原子条件；标签二与三，即合取与析取，共用二元条件。
<!--ja-->
**構成** (`PayN`{.Agda}) どの条件が適用されるかは、タグの番号で選ばれる。これは全自然数上で定義されるので、節を数項で書ける。タグ零と一、すなわち所属と等号は原子の条件を共有し、タグ二と三、すなわち連言と選言は二項の条件を共有する。
<!--/-->

```agda
  PayN : ℕ → V♯ → V♯ → Type (ℓ-suc ℓ)
  PayN 0 = AtomP
  PayN 1 = AtomP
  PayN 2 = BinP
  PayN 3 = BinP
```

<!--en-->
Tag four is implication, the last binary connective. Tag five is falsity, with the constant condition. Tags six and seven are the two unbounded quantifiers, and tag eight is the bounded universal quantifier.
<!--zh-->
标签四是蕴涵，是最后一个二元联结词。标签五是「假」，采用常量条件。标签六与七是两个无界量词，标签八是有界全称量词。
<!--ja-->
タグ四は含意で、最後の二項結合子である。タグ五は偽で、定数の条件を用いる。タグ六と七は二つの非有界量化子、タグ八は有界全称量化子である。
<!--/-->

```agda
  PayN 4 = BinP
  PayN 5 = ConP
  PayN 6 = QuP
  PayN 7 = QuP
  PayN 8 = BqP
```

<!--en-->
Tag nine is the bounded existential quantifier. Every number from ten on has the empty type as its condition. No key carries such a tag, because a key chooses its tag from `Fin 10`{.Agda}.
<!--zh-->
标签九是有界存在量词。从十起的每个数，其条件都是空类型。没有任何键带有这样的标签，因为键的标签取自 `Fin 10`{.Agda}。
<!--ja-->
タグ九は有界存在量化子である。十以上のどの数についても、条件は空型である。鍵はタグを `Fin 10`{.Agda} から選ぶので、そのようなタグをもつ鍵はない。
<!--/-->

```agda
  PayN 9 = BqP
  PayN (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) _ _ = ⊥*
```

<!--en-->
**Definition** (`Key`{.Agda}) The statement `Key ar p`{.Agda} says that `p`{.Agda} is a tagged payload at the arity `ar`{.Agda}. Merely, there are a tag `k`{.Agda} below ten and a payload `r`{.Agda} such that `p`{.Agda} is the pair of the numeral of `k`{.Agda} with `r`{.Agda}, and `PayN (toℕ k) ar r`{.Agda} holds. The existence is a sheaf existential. The statement is therefore not a syntax tree and does not assert that the decomposition is unique. It records only that a set splits into one of ten known shapes.
<!--zh-->
**定义** (`Key`{.Agda}) 断言 `Key ar p`{.Agda} 说，`p`{.Agda} 是元数 `ar`{.Agda} 处的带标签载荷。`p`{.Agda} 仅仅是下面的东西：有低于十的标签 `k`{.Agda} 与载荷 `r`{.Agda}，使 `p`{.Agda} 是 `k`{.Agda} 的数码与 `r`{.Agda} 的有序对，且 `PayN (toℕ k) ar r`{.Agda} 成立。这里的存在是层化存在量化。因此该断言不是语法树，也不断言分解是唯一的，它只记录一个集合可以分成十种已知形状之一。
<!--ja-->
**定義** (`Key`{.Agda}) 主張 `Key ar p`{.Agda} は、`p`{.Agda} がアリティ `ar`{.Agda} でのタグ付きペイロードであることを述べる。単に存在する形で、十より小さいタグ `k`{.Agda} とペイロード `r`{.Agda} があり、`p`{.Agda} は `k`{.Agda} の数項と `r`{.Agda} の順序対であって、`PayN (toℕ k) ar r`{.Agda} が成り立つ。この存在は層化存在量化である。したがってこの主張は構文木ではなく、分解が一意であることも主張しない。集合が既知の十通りの形のどれかに分かれることを記録するだけである。
<!--/-->

```agda
  Key : V♯ → V♯ → Type (ℓ-suc ℓ)
  Key ar p = ∥ Σ[ k ∶ Fin 10 ] Σ[ r ∶ V♯ ] ((p ≡ pr (# (toℕ k)) r) × PayN (toℕ k) ar r) ∥♯[ ℓ ]
```
</div>
</details>

<!--en-->
## Reading term codes and successor keys

Each reading below comes in two directions. The outward reading takes the satisfaction of a bounded formula to the corresponding statement about sets, and the inward reading goes back. Together they identify the formula with the statement. The first reading is that of `isTm`{.Agda}, the formula that recognizes a term code. It is a disjunction of two bounded existentials over the second coordinate of a pair, one for each term tag.

Fix an environment `δ`{.Agda} and positions `t`{.Agda}, `ar`{.Agda}, `w`{.Agda}, `N0`{.Agda} and `N1`{.Agda}, for the candidate code, the arity, the set of constants and the two positions that hold the tags. The hypotheses `q0`{.Agda} and `q1`{.Agda} say that the tag positions hold the numerals zero and one. Under them `isTm`{.Agda} can be compared exactly with `IsTmV`{.Agda}. We write `Wv`{.Agda} for the set at the position `w`{.Agda}.
<!--zh-->
## 读取词项码与后继键

下面的每个读取都有两个方向。向外读取把有界公式的满足关系变成对应的关于集合的断言，向内读取则相反。两者合起来，就把公式与该断言等同起来。第一个读取针对 `isTm`{.Agda}，即识别词项码的公式。它是两个有界存在量化的析取，量化针对有序对的第二分量，每个词项标签各有一个。

固定环境 `δ`{.Agda} 与位置 `t`{.Agda}、`ar`{.Agda}、`w`{.Agda}、`N0`{.Agda}、`N1`{.Agda}，它们依次是候选码、元数、常元集，以及保存两个标签的两个位置。假设 `q0`{.Agda} 与 `q1`{.Agda} 说，两个标签位置保存的是数码零与一。在这两个假设下，`isTm`{.Agda} 恰好可以与 `IsTmV`{.Agda} 比较。我们把位置 `w`{.Agda} 处的集合记作 `Wv`{.Agda}。
<!--ja-->
## 項の符号と後者の鍵を読む

以下の各読解には二つの方向がある。外向きの読解は有界な論理式の充足を集合についての対応する主張へ移し、内向きの読解はその逆を行う。二つを合わせて、論理式とその主張が同一視される。最初の読解は、項の符号を認識する論理式 `isTm`{.Agda} についてのものである。これは順序対の第二成分についての二つの有界な存在量化の選言であり、項のタグごとに一つずつある。

環境 `δ`{.Agda} と位置 `t`{.Agda}、`ar`{.Agda}、`w`{.Agda}、`N0`{.Agda}、`N1`{.Agda} を固定する。これらは順に、候補の符号、アリティ、定数の集合、二つのタグを保持する二つの位置である。仮定 `q0`{.Agda} と `q1`{.Agda} は、二つのタグの位置が数項の零と一を保持することを述べる。これらのもとで、`isTm`{.Agda} は `IsTmV`{.Agda} とちょうど比較できる。位置 `w`{.Agda} にある集合を `Wv`{.Agda} と書く。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {k : ℕ} (t ar w N0 N1 : Fin k) (δ : Vec S k)
  (q0 : (lookup N0 δ) .fst ≡ # 0) (q1 : (lookup N1 δ) .fst ≡ # 1) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Wv = (lookup w δ) .fst
```

<!--en-->
**Lemma** (`isTm-out`{.Agda}) If the environment satisfies `isTm t ar w N0 N1`{.Agda}, then the code at `t`{.Agda} satisfies `IsTmV`{.Agda}.

**Proof** The satisfaction of a disjunction is a sheaf existential of a sum, and the goal is again a sheaf existential, so `bind♯`{.Agda} opens the disjunction and the two branches are treated separately. In the left branch, `sndEx-out`{.Agda} returns, merely, a second coordinate `v`{.Agda} and an equation of the code with the pair of the value at `N0`{.Agda} and `v`{.Agda}. The equation `q0`{.Agda} rewrites that value to the numeral zero, and the membership of `v`{.Agda} in the set of constants becomes the second part of the left summand of `IsTmV`{.Agda}.
<!--zh-->
**引理** (`isTm-out`{.Agda}) 若环境满足 `isTm t ar w N0 N1`{.Agda}，则 `t`{.Agda} 处的码满足 `IsTmV`{.Agda}。

**证明** 析取的满足关系是和类型的层化存在量化，而目标仍是层化存在量化，所以用 `bind♯`{.Agda} 打开析取，再分别处理两个分支。在左分支中，`sndEx-out`{.Agda} 仅仅给出第二分量 `v`{.Agda}，以及该码等于 `N0`{.Agda} 处的值与 `v`{.Agda} 的有序对这一等式。等式 `q0`{.Agda} 把那个值改写成数码零，`v`{.Agda} 属于常元集的成员关系则成为 `IsTmV`{.Agda} 左项的第二部分。
<!--ja-->
**補題** (`isTm-out`{.Agda}) 環境が `isTm t ar w N0 N1`{.Agda} を充足するなら、`t`{.Agda} にある符号は `IsTmV`{.Agda} を満たす。

**証明** 選言の充足は直和型の層化存在量化であり、目標もまた層化存在量化なので、`bind♯`{.Agda} で選言を開き、二つの分岐を別々に扱う。左の分岐では、`sndEx-out`{.Agda} が単に存在する形で第二成分 `v`{.Agda} と、符号が `N0`{.Agda} の値と `v`{.Agda} の順序対に等しいという等式を返す。等式 `q0`{.Agda} がその値を数項の零に書き換え、`v`{.Agda} が定数の集合に属することが `IsTmV`{.Agda} の左の項の第二部分になる。
<!--/-->

```agda
  isTm-out : ⟨ δ ⊨̃ isTm t ar w N0 N1 ⟩♯ → IsTmV Wv ((lookup t δ) .fst) ((lookup ar δ) .fst)
  isTm-out h₀ = bind♯ h₀
    (λ { (inl h) → map♯
           (λ { (v , s , (e , v∈)) → inl (v .fst , (e ∙ cong (λ a → pr a (v .fst)) q0 , v∈)) })
           (sndEx-out t N0 (var i0 ∈̇ var (sh 2 w)) δ h)
```

<!--en-->
The right branch is the same with the tag position `N1`{.Agda}, the numeral one from `q1`{.Agda}, and the arity in place of the set of constants. It produces the right summand of `IsTmV`{.Agda}.
<!--zh-->
右分支相同，只是用标签位置 `N1`{.Agda}、来自 `q1`{.Agda} 的数码一，并以元数代替常元集。它产生 `IsTmV`{.Agda} 的右项。
<!--ja-->
右の分岐も同じで、タグの位置 `N1`{.Agda}、`q1`{.Agda} による数項の一を用い、定数の集合の代わりにアリティを用いる。これが `IsTmV`{.Agda} の右の項を作る。
<!--/-->

```agda
       ; (inr h) → map♯
           (λ { (v , s , (e , v∈)) → inr (v .fst , (e ∙ cong (λ a → pr a (v .fst)) q1 , v∈)) })
           (sndEx-out t N1 (var i0 ∈̇ var (sh 2 ar)) δ h) })
```

<!--en-->
**Lemma** (`isTm-in`{.Agda}) Conversely, a statement `IsTmV`{.Agda} about the codes gives the satisfaction of `isTm`{.Agda}.

**Proof** The goal is a satisfaction, hence a null proposition, so `recΩ`{.Agda} eliminates the sheaf existential in the hypothesis. In the constant case, `fillSnd`{.Agda} supplies the second coordinate `x`{.Agda}, presented as an element of the set of constants by `down`{.Agda}, and the equation of the code is transported along the reverse of `q0`{.Agda} to read in terms of the tag position. The disjunct is then chosen with `∣_∣♯`{.Agda}.
<!--zh-->
**引理** (`isTm-in`{.Agda}) 反过来，关于码的断言 `IsTmV`{.Agda} 给出 `isTm`{.Agda} 的满足关系。

**证明** 目标是一个满足关系，因而是零化命题，所以用 `recΩ`{.Agda} 消去假设中的层化存在量化。在常元情形，`fillSnd`{.Agda} 提供第二分量 `x`{.Agda}，由 `down`{.Agda} 把它呈现为常元集的元素；码的等式沿 `q0`{.Agda} 的逆传输，改成用标签位置来表述。然后用 `∣_∣♯`{.Agda} 选定这个析取项。
<!--ja-->
**補題** (`isTm-in`{.Agda}) 逆に、符号についての主張 `IsTmV`{.Agda} は `isTm`{.Agda} の充足を与える。

**証明** 目標は充足であり、したがって零化命題なので、`recΩ`{.Agda} が仮定の層化存在量化を除去する。定数の場合は、`fillSnd`{.Agda} が第二成分 `x`{.Agda} を与え、これは `down`{.Agda} によって定数の集合の要素として提示される。符号の等式は `q0`{.Agda} の逆に沿って輸送され、タグの位置を用いた形になる。続いて `∣_∣♯`{.Agda} で選言項を選ぶ。
<!--/-->

```agda
  isTm-in : IsTmV Wv ((lookup t δ) .fst) ((lookup ar δ) .fst) → ⟨ δ ⊨̃ isTm t ar w N0 N1 ⟩♯
  isTm-in = recΩ (δ ⊨̃ isTm t ar w N0 N1)
    (λ { (inl (x , (e , x∈))) →
           ∣ inl (fillSnd t δ (lookup N0 δ) (down (lookup w δ) x x∈)
                    (e ∙ cong (λ a → pr a x) (sym q0)) (var i0 ∈̇ var (sh 2 w)) x∈ N0 refl) ∣♯
```

<!--en-->
The variable case does the same with the element `i`{.Agda} of the arity, the position `N1`{.Agda}, the equation `q1`{.Agda}, and the right disjunct.
<!--zh-->
变元情形对元数的元素 `i`{.Agda}、位置 `N1`{.Agda}、等式 `q1`{.Agda} 做同样的事，并选取右析取项。
<!--ja-->
変数の場合は、アリティの要素 `i`{.Agda}、位置 `N1`{.Agda}、等式 `q1`{.Agda} を用いて同じことを行い、右の選言項を選ぶ。
<!--/-->

```agda
       ; (inr (i , (e , i∈))) →
           ∣ inr (fillSnd t δ (lookup N1 δ) (down (lookup ar δ) i i∈)
                    (e ∙ cong (λ a → pr a i) (sym q1)) (var i0 ∈̇ var (sh 2 ar)) i∈ N1 refl) ∣♯ })
```
</div>
</details>

<!--en-->
The formula `keyUp`{.Agda} is the other recurring clause. A quantifier's body lives one arity up, so the quantifier payloads ask whether the key of the successor arity with code `r`{.Agda} lies in a set `C`{.Agda}. The formula reaches this key through three nested bounded existentials, which find a member of `C`{.Agda}, a container inside it and a member of the container. A pair atom identifies the member of `C`{.Agda} as a pair of that coordinate with `r`{.Agda}, and a successor atom identifies the coordinate as the successor of the arity.

Its reading is the membership `pr (sucV A) R ∈ᵗ Cv`{.Agda}, where `A`{.Agda} and `R`{.Agda} are the values at `ar`{.Agda} and `r`{.Agda}. The positions are `C`{.Agda}, `ar`{.Agda} and `r`{.Agda} in an environment `δ`{.Agda}.
<!--zh-->
公式 `keyUp`{.Agda} 是另一条反复出现的子句。量词的主体高一级元数，所以量词载荷问的是：后继元数处、以 `r`{.Agda} 为码的键是否属于集合 `C`{.Agda}。该公式通过三层有界存在量化找到这个键：先找 `C`{.Agda} 的一个成员，再找它里面的一个容器，再找容器的一个成员。一个对原子把 `C`{.Agda} 的这个成员等同于那个坐标与 `r`{.Agda} 的有序对，一个后继原子则把那个坐标等同于元数的后继。

它的读取是成员关系 `pr (sucV A) R ∈ᵗ Cv`{.Agda}，其中 `A`{.Agda} 与 `R`{.Agda} 是 `ar`{.Agda} 与 `r`{.Agda} 处的值。位置 `C`{.Agda}、`ar`{.Agda}、`r`{.Agda} 位于环境 `δ`{.Agda} 中。
<!--ja-->
論理式 `keyUp`{.Agda} は、もう一つの繰り返し現れる節である。量化子の本体は一つ上のアリティにあるので、量化子のペイロードは、後者のアリティで符号が `r`{.Agda} の鍵が集合 `C`{.Agda} に属するかどうかを問う。この論理式は三重の有界な存在量化でその鍵に達する。`C`{.Agda} の要素、その中の容器、容器の要素の順に見つける。対原子が `C`{.Agda} のその要素をその座標と `r`{.Agda} の順序対と同一視し、後者の原子がその座標をアリティの後者と同一視する。

その読解は所属 `pr (sucV A) R ∈ᵗ Cv`{.Agda} である。ここで `A`{.Agda} と `R`{.Agda} は `ar`{.Agda} と `r`{.Agda} にある値である。位置 `C`{.Agda}、`ar`{.Agda}、`r`{.Agda} は環境 `δ`{.Agda} の中にある。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {k : ℕ} (C ar r : Fin k) (δ : Vec S k) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`keyUp-out`{.Agda}) If `keyUp C ar r`{.Agda} is satisfied, the key of the successor arity with code `R`{.Agda} belongs to `Cv`{.Agda}.

**Proof** The goal is a membership, hence a null proposition, so `recΩ`{.Agda} eliminates the three sheaf existentials of the formula one after another. The first gives a member `c'`{.Agda} of the candidate set together with the satisfaction of the rest, the second a container `s`{.Agda} in `c'`{.Agda}, and the third a coordinate `ar₊`{.Agda} in `s`{.Agda}, together with the two atoms.
<!--zh-->
**引理** (`keyUp-out`{.Agda}) 若 `keyUp C ar r`{.Agda} 被满足，则后继元数处、以 `R`{.Agda} 为码的键属于 `Cv`{.Agda}。

**证明** 目标是成员关系，因而是零化命题，所以用 `recΩ`{.Agda} 依次消去公式中的三个层化存在量化。第一个给出候选集合的一个成员 `c'`{.Agda} 以及其余部分的满足关系，第二个给出 `c'`{.Agda} 中的一个容器 `s`{.Agda}，第三个给出 `s`{.Agda} 中的一个坐标 `ar₊`{.Agda} 以及两个原子。
<!--ja-->
**補題** (`keyUp-out`{.Agda}) `keyUp C ar r`{.Agda} が充足されるなら、後者のアリティで符号が `R`{.Agda} の鍵は `Cv`{.Agda} に属する。

**証明** 目標は所属であり、したがって零化命題なので、`recΩ`{.Agda} が論理式の三つの層化存在量化を順に除去する。一つ目は候補の集合の要素 `c'`{.Agda} と残りの充足を与え、二つ目は `c'`{.Agda} の中の容器 `s`{.Agda} を、三つ目は `s`{.Agda} の中の座標 `ar₊`{.Agda} と二つの原子を与える。
<!--/-->

```agda
  keyUp-out : ⟨ δ ⊨̃ keyUp C ar r ⟩♯ → pr (sucV ((lookup ar δ) .fst)) ((lookup r δ) .fst) ∈ᵗ (lookup C δ) .fst
  keyUp-out = recΩ (pr (sucV ((lookup ar δ) .fst)) ((lookup r δ) .fst) ∈ (lookup C δ) .fst)
    (λ { (c' , (c'∈ , h)) → recΩ (pr (sucV ((lookup ar δ) .fst)) ((lookup r δ) .fst) ∈ (lookup C δ) .fst)
      (λ { (s , (s∈ , h')) → recΩ (pr (sucV ((lookup ar δ) .fst)) ((lookup r δ) .fst) ∈ (lookup C δ) .fst)
```

<!--en-->
In the innermost body, `pr-out`{.Agda} turns the pair atom into the equation of `c'`{.Agda} with the pair of `ar₊`{.Agda} and `R`{.Agda}, and `suc-out`{.Agda} turns the successor atom into the equation of `ar₊`{.Agda} with the successor of `A`{.Agda}. Transport of the membership `c'∈`{.Agda} along these two equations is the conclusion.
<!--zh-->
在最内层的主体中，`pr-out`{.Agda} 把对原子变成 `c'`{.Agda} 等于 `ar₊`{.Agda} 与 `R`{.Agda} 的有序对这一等式，`suc-out`{.Agda} 把后继原子变成 `ar₊`{.Agda} 等于 `A`{.Agda} 的后继这一等式。把成员关系 `c'∈`{.Agda} 沿这两个等式传输，就是结论。
<!--ja-->
最も内側の本体では、`pr-out`{.Agda} が対原子を `c'`{.Agda} が `ar₊`{.Agda} と `R`{.Agda} の順序対に等しいという等式に変え、`suc-out`{.Agda} が後者の原子を `ar₊`{.Agda} が `A`{.Agda} の後者に等しいという等式に変える。所属 `c'∈`{.Agda} をこの二つの等式に沿って輸送したものが結論である。
<!--/-->

```agda
        (λ { (ar₊ , (ar₊∈ , (e , hs))) →
          subst (λ u → u ∈ᵗ (lookup C δ) .fst)
            (pr-out i2 i0 (sh 3 r) (ar₊ ∷ s ∷ c' ∷ δ) e
             ∙ cong (λ a → pr a ((lookup r δ) .fst)) (suc-out (sh 3 ar) i0 (ar₊ ∷ s ∷ c' ∷ δ) hs))
            c'∈ })
```

<!--en-->
The remaining arguments feed the inner existentials to the eliminators: `h'`{.Agda} is the third existential and `h`{.Agda} the first.
<!--zh-->
其余的参数把内层的存在量化交给各个消去子：`h'`{.Agda} 是第三个存在量化，`h`{.Agda} 是第一个。
<!--ja-->
残りの引数は、内側の存在量化を各除去子に渡す。`h'`{.Agda} が三つ目の存在量化、`h`{.Agda} が一つ目である。
<!--/-->

```agda
        h' })
      h })
```

<!--en-->
**Lemma** (`keyUp-in`{.Agda}) Conversely, the membership of the key of the successor arity in `Cv`{.Agda} gives the satisfaction of `keyUp C ar r`{.Agda}.

**Proof** The three witnesses are the key itself, a container inside it holding both coordinates, and the successor of the arity in the model. All three are injected with `∣_∣♯`{.Agda}. The pair atom is rebuilt by `pr-in`{.Agda} from the reversed equation of the successor, and the successor atom by `suc-in`{.Agda}.
<!--zh-->
**引理** (`keyUp-in`{.Agda}) 反过来，后继元数的键属于 `Cv`{.Agda}，就给出 `keyUp C ar r`{.Agda} 的满足关系。

**证明** 三个见证是：键本身、键中同时容纳两个坐标的一个容器，以及模型中元数的后继。三者都用 `∣_∣♯`{.Agda} 注入。对原子由 `pr-in`{.Agda} 从后继的反向等式重建，后继原子由 `suc-in`{.Agda} 重建。
<!--ja-->
**補題** (`keyUp-in`{.Agda}) 逆に、後者のアリティの鍵が `Cv`{.Agda} に属するなら、`keyUp C ar r`{.Agda} の充足が得られる。

**証明** 三つの証人は、鍵そのもの、その中で二つの座標をともに保持する容器、そしてモデルにおけるアリティの後者である。三つとも `∣_∣♯`{.Agda} で注入する。対原子は後者の逆向きの等式から `pr-in`{.Agda} で作り直し、後者の原子は `suc-in`{.Agda} で作り直す。
<!--/-->

```agda
  keyUp-in : pr (sucV ((lookup ar δ) .fst)) ((lookup r δ) .fst) ∈ᵗ (lookup C δ) .fst → ⟨ δ ⊨̃ keyUp C ar r ⟩♯
  keyUp-in h = ∣ c' , (h , ∣ c .fst , (c .snd .fst , ∣ ar₊ , (c .snd .snd .fst
    , ( pr-in i2 i0 (sh 3 r) (ar₊ ∷ c .fst ∷ c' ∷ δ) (sym (cong (λ a → pr a ((lookup r δ) .fst)) (sucʟ-fst (lookup ar δ))))
      , suc-in (sh 3 ar) i0 (ar₊ ∷ c .fst ∷ c' ∷ δ) (sucʟ-fst (lookup ar δ)) )) ∣♯) ∣♯) ∣♯
    where
```

<!--en-->
The three local definitions name these witnesses. The successor `ar₊`{.Agda} is `sucʟ`{.Agda} applied to the arity, the key `c'`{.Agda} is the given membership presented as an element of `S`{.Agda}, and the container `c`{.Agda} comes from `container`{.Agda}, with the equation `sucʟ-fst`{.Agda} giving the underlying set of the successor.
<!--zh-->
三个局部定义为这些见证命名。后继 `ar₊`{.Agda} 是对元数作用 `sucʟ`{.Agda}，键 `c'`{.Agda} 是被呈现为 `S`{.Agda} 元素的那个成员关系证明，容器 `c`{.Agda} 来自 `container`{.Agda}，等式 `sucʟ-fst`{.Agda} 给出后继的底层集合。
<!--ja-->
三つの局所定義がこれらの証人に名前を与える。後者 `ar₊`{.Agda} はアリティに `sucʟ`{.Agda} を適用したもの、鍵 `c'`{.Agda} は与えられた所属を `S`{.Agda} の要素として提示したもの、容器 `c`{.Agda} は `container`{.Agda} から得られ、等式 `sucʟ-fst`{.Agda} が後者の基礎となる集合を与える。
<!--/-->

```agda
    ar₊ : S
    ar₊ = sucʟ (lookup ar δ)
    c' : S
    c' = down (lookup C δ) (pr (sucV ((lookup ar δ) .fst)) ((lookup r δ) .fst)) h
    c = container c' ar₊ (lookup r δ) (cong (λ a → pr a ((lookup r δ) .fst)) (sym (sucʟ-fst (lookup ar δ))))
```
</div>
</details>

<!--en-->
## Reading key templates

The remaining payload formulas ask whether a key of a stated form belongs to the candidate set. The four templates `unKey`{.Agda}, `binKey`{.Agda}, `atomKey`{.Agda} and `bndKey`{.Agda} build the nested pair from slots of the environment with the pair expressions of `E`{.Agda}, and each says that the result is a member of `C`{.Agda}. The adequacy of pair expressions, `E.member-out`{.Agda} and `E.member-in`{.Agda}, turns such a membership formula into a membership of the evaluated pair, so each reading is a single application.

The first template, `unKey C ar N a`{.Agda}, has a single payload: the key is the pair of the arity `A`{.Agda} with the pair of the tag `Nv`{.Agda} and the payload at `a`{.Agda}. We write `Cv`{.Agda}, `A`{.Agda} and `Nv`{.Agda} for the values at `C`{.Agda}, `ar`{.Agda} and `N`{.Agda}.
<!--zh-->
## 读取键模板

其余的载荷公式问的是：某个指定形式的键是否属于候选集合。四个模板 `unKey`{.Agda}、`binKey`{.Agda}、`atomKey`{.Agda} 与 `bndKey`{.Agda} 用 `E`{.Agda} 的有序对表达式，从环境的各个槽位搭出嵌套有序对，并断言结果是 `C`{.Agda} 的成员。有序对表达式的充分性 `E.member-out`{.Agda} 与 `E.member-in`{.Agda}，把这样的成员关系公式变成所求值有序对的成员关系，所以每个读取都只是一次应用。

第一个模板 `unKey C ar N a`{.Agda} 只有一个载荷：键是元数 `A`{.Agda} 与「标签 `Nv`{.Agda} 和 `a`{.Agda} 处载荷的有序对」所成的有序对。我们用 `Cv`{.Agda}、`A`{.Agda}、`Nv`{.Agda} 记 `C`{.Agda}、`ar`{.Agda}、`N`{.Agda} 处的值。
<!--ja-->
## 鍵のテンプレートを読む

残りのペイロードの論理式は、指定された形の鍵が候補の集合に属するかどうかを問う。四つのテンプレート `unKey`{.Agda}、`binKey`{.Agda}、`atomKey`{.Agda}、`bndKey`{.Agda} は、`E`{.Agda} の順序対の式を用いて環境のスロットから入れ子の順序対を組み立て、その結果が `C`{.Agda} の要素であると述べる。順序対の式の妥当性 `E.member-out`{.Agda} と `E.member-in`{.Agda} が、そのような所属の論理式を評価された順序対の所属へ変えるので、各読解は一回の適用で済む。

最初のテンプレート `unKey C ar N a`{.Agda} のペイロードは一つである。鍵は、アリティ `A`{.Agda} と、タグ `Nv`{.Agda} と `a`{.Agda} にあるペイロードの順序対との順序対である。`C`{.Agda}、`ar`{.Agda}、`N`{.Agda} にある値を `Cv`{.Agda}、`A`{.Agda}、`Nv`{.Agda} と書く。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {k : ℕ} (C ar N a : Fin k) (δ : Vec S k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup C δ) .fst
    A = (lookup ar δ) .fst
    Nv = (lookup N δ) .fst
```

<!--en-->
**Lemma** (`unKey-out`{.Agda}) If `unKey C ar N a`{.Agda} is satisfied, the key `pr A (pr Nv ((lookup a δ) .fst))`{.Agda} belongs to `Cv`{.Agda}. This is `E.member-out`{.Agda} at the expression `keyExpr ar N (E.slot a)`{.Agda}.
<!--zh-->
**引理** (`unKey-out`{.Agda}) 若 `unKey C ar N a`{.Agda} 被满足，则键 `pr A (pr Nv ((lookup a δ) .fst))`{.Agda} 属于 `Cv`{.Agda}。这就是 `E.member-out`{.Agda} 在表达式 `keyExpr ar N (E.slot a)`{.Agda} 处的实例。
<!--ja-->
**補題** (`unKey-out`{.Agda}) `unKey C ar N a`{.Agda} が充足されるなら、鍵 `pr A (pr Nv ((lookup a δ) .fst))`{.Agda} は `Cv`{.Agda} に属する。これは式 `keyExpr ar N (E.slot a)`{.Agda} での `E.member-out`{.Agda} である。
<!--/-->

```agda
  unKey-out : ⟨ δ ⊨̃ unKey C ar N a ⟩♯ → pr A (pr Nv ((lookup a δ) .fst)) ∈ᵗ Cv
  unKey-out = E.member-out (keyExpr ar N (E.slot a)) (var C) δ
```

<!--en-->
**Lemma** (`unKey-in`{.Agda}) Conversely, that membership gives the satisfaction, by `E.member-in`{.Agda} at the same expression.
<!--zh-->
**引理** (`unKey-in`{.Agda}) 反过来，该成员关系给出满足关系，用的是同一表达式处的 `E.member-in`{.Agda}。
<!--ja-->
**補題** (`unKey-in`{.Agda}) 逆に、その所属は充足を与える。同じ式での `E.member-in`{.Agda} による。
<!--/-->

```agda
  unKey-in : pr A (pr Nv ((lookup a δ) .fst)) ∈ᵗ Cv → ⟨ δ ⊨̃ unKey C ar N a ⟩♯
  unKey-in = E.member-in (keyExpr ar N (E.slot a)) (var C) δ
```
</div>
</details>

<!--en-->
The second template, `binKey C ar N a b`{.Agda}, has a payload that is itself a pair of two codes. Besides the abbreviations of the previous template, we write `P`{.Agda} for the pair of the values at `a`{.Agda} and `b`{.Agda}, so the key is `pr A (pr Nv P)`{.Agda}.
<!--zh-->
第二个模板 `binKey C ar N a b`{.Agda} 的载荷本身是两个码的有序对。除了上一个模板的缩写之外，我们用 `P`{.Agda} 记 `a`{.Agda} 与 `b`{.Agda} 处的值所成的有序对，于是键是 `pr A (pr Nv P)`{.Agda}。
<!--ja-->
二つ目のテンプレート `binKey C ar N a b`{.Agda} のペイロードは、それ自体が二つの符号の順序対である。前のテンプレートの略記に加えて、`a`{.Agda} と `b`{.Agda} にある値の順序対を `P`{.Agda} と書くと、鍵は `pr A (pr Nv P)`{.Agda} になる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {k : ℕ} (C ar N a b : Fin k) (δ : Vec S k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup C δ) .fst
    A = (lookup ar δ) .fst
    Nv = (lookup N δ) .fst
```

<!--en-->
The payload pair is named once, so that the two readings state their conclusion as a membership of `pr A (pr Nv P)`{.Agda}.
<!--zh-->
载荷的有序对只命名一次，这样两个读取都把结论表述为 `pr A (pr Nv P)`{.Agda} 的成员关系。
<!--ja-->
ペイロードの順序対には一度だけ名前を付ける。こうして二つの読解は、結論を `pr A (pr Nv P)`{.Agda} の所属として述べる。
<!--/-->

```agda
    P = pr ((lookup a δ) .fst) ((lookup b δ) .fst)
```

<!--en-->
**Lemma** (`binKey-out`{.Agda}) If `binKey C ar N a b`{.Agda} is satisfied, the key `pr A (pr Nv P)`{.Agda} belongs to `Cv`{.Agda}, by `E.member-out`{.Agda} at the expression that pairs the two slots.
<!--zh-->
**引理** (`binKey-out`{.Agda}) 若 `binKey C ar N a b`{.Agda} 被满足，则键 `pr A (pr Nv P)`{.Agda} 属于 `Cv`{.Agda}，由 `E.member-out`{.Agda} 在配对两个槽位的表达式处得出。
<!--ja-->
**補題** (`binKey-out`{.Agda}) `binKey C ar N a b`{.Agda} が充足されるなら、鍵 `pr A (pr Nv P)`{.Agda} は `Cv`{.Agda} に属する。二つのスロットを対にする式での `E.member-out`{.Agda} による。
<!--/-->

```agda
  binKey-out : ⟨ δ ⊨̃ binKey C ar N a b ⟩♯ → pr A (pr Nv P) ∈ᵗ Cv
  binKey-out = E.member-out (keyExpr ar N (E.pair (E.slot a) (E.slot b))) (var C) δ
```

<!--en-->
**Lemma** (`binKey-in`{.Agda}) The converse is `E.member-in`{.Agda} at the same expression.
<!--zh-->
**引理** (`binKey-in`{.Agda}) 逆命题是同一表达式处的 `E.member-in`{.Agda}。
<!--ja-->
**補題** (`binKey-in`{.Agda}) 逆は同じ式での `E.member-in`{.Agda} である。
<!--/-->

```agda
  binKey-in : pr A (pr Nv P) ∈ᵗ Cv → ⟨ δ ⊨̃ binKey C ar N a b ⟩♯
  binKey-in = E.member-in (keyExpr ar N (E.pair (E.slot a) (E.slot b))) (var C) δ
```
</div>
</details>

<!--en-->
The third template, `atomKey C ar N Nx x Ny y`{.Agda}, serves the atomic formulas. Its payload holds two term codes, each the pair of its own tag with its own value, and the two term tags `Nx`{.Agda} and `Ny`{.Agda} are separate parameters so that each side can independently be a constant or a variable. We write `T`{.Agda} and `U`{.Agda} for the two term codes, so the key is `pr A (pr Nv (pr T U))`{.Agda}.
<!--zh-->
第三个模板 `atomKey C ar N Nx x Ny y`{.Agda} 服务于原子公式。它的载荷含有两个词项码，每个都是自己的标签与自己的值所成的有序对；两个词项标签 `Nx`{.Agda} 与 `Ny`{.Agda} 是分开的参数，使每一侧都能各自是常元或变元。我们用 `T`{.Agda} 与 `U`{.Agda} 记这两个词项码，于是键是 `pr A (pr Nv (pr T U))`{.Agda}。
<!--ja-->
三つ目のテンプレート `atomKey C ar N Nx x Ny y`{.Agda} は原子論理式に使われる。そのペイロードは二つの項の符号をもち、各符号は自分のタグと自分の値の順序対である。二つの項のタグ `Nx`{.Agda} と `Ny`{.Agda} は別々の引数なので、各辺が独立に定数にも変数にもなれる。二つの項の符号を `T`{.Agda} と `U`{.Agda} と書くと、鍵は `pr A (pr Nv (pr T U))`{.Agda} になる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {k : ℕ} (C ar N Nx x Ny y : Fin k) (δ : Vec S k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup C δ) .fst
    A = (lookup ar δ) .fst
    Nv = (lookup N δ) .fst
```

<!--en-->
The two term codes are the pairs of each tag with its value.
<!--zh-->
两个词项码分别是各自标签与各自的值所成的有序对。
<!--ja-->
二つの項の符号は、それぞれのタグとその値の順序対である。
<!--/-->

```agda
    T = pr ((lookup Nx δ) .fst) ((lookup x δ) .fst)
    U = pr ((lookup Ny δ) .fst) ((lookup y δ) .fst)
```

<!--en-->
**Lemma** (`atomKey-out`{.Agda}) If `atomKey C ar N Nx x Ny y`{.Agda} is satisfied, the key `pr A (pr Nv (pr T U))`{.Agda} belongs to `Cv`{.Agda}, by `E.member-out`{.Agda} at the expression `atomKeyExpr`{.Agda}.
<!--zh-->
**引理** (`atomKey-out`{.Agda}) 若 `atomKey C ar N Nx x Ny y`{.Agda} 被满足，则键 `pr A (pr Nv (pr T U))`{.Agda} 属于 `Cv`{.Agda}，由 `E.member-out`{.Agda} 在表达式 `atomKeyExpr`{.Agda} 处得出。
<!--ja-->
**補題** (`atomKey-out`{.Agda}) `atomKey C ar N Nx x Ny y`{.Agda} が充足されるなら、鍵 `pr A (pr Nv (pr T U))`{.Agda} は `Cv`{.Agda} に属する。式 `atomKeyExpr`{.Agda} での `E.member-out`{.Agda} による。
<!--/-->

```agda
  atomKey-out : ⟨ δ ⊨̃ atomKey C ar N Nx x Ny y ⟩♯ → pr A (pr Nv (pr T U)) ∈ᵗ Cv
  atomKey-out = E.member-out (atomKeyExpr ar N Nx x Ny y) (var C) δ
```

<!--en-->
**Lemma** (`atomKey-in`{.Agda}) The converse is `E.member-in`{.Agda} at the same expression.
<!--zh-->
**引理** (`atomKey-in`{.Agda}) 逆命题是同一表达式处的 `E.member-in`{.Agda}。
<!--ja-->
**補題** (`atomKey-in`{.Agda}) 逆は同じ式での `E.member-in`{.Agda} である。
<!--/-->

```agda
  atomKey-in : pr A (pr Nv (pr T U)) ∈ᵗ Cv → ⟨ δ ⊨̃ atomKey C ar N Nx x Ny y ⟩♯
  atomKey-in = E.member-in (atomKeyExpr ar N Nx x Ny y) (var C) δ
```
</div>
</details>

<!--en-->
The fourth template, `bndKey C ar N Nx x a`{.Agda}, serves the bounded quantifiers. The payload pairs a term code, the pair `T`{.Agda} of the tag at `Nx`{.Agda} with the value at `x`{.Agda}, with the code of the body, the value `Av`{.Agda} at `a`{.Agda}. The key is therefore `pr A (pr Nv (pr T Av))`{.Agda}.
<!--zh-->
第四个模板 `bndKey C ar N Nx x a`{.Agda} 服务于有界量词。载荷把一个词项码与主体的码配成对：词项码是 `Nx`{.Agda} 处的标签与 `x`{.Agda} 处的值所成的有序对 `T`{.Agda}，主体的码是 `a`{.Agda} 处的值 `Av`{.Agda}。因此键是 `pr A (pr Nv (pr T Av))`{.Agda}。
<!--ja-->
四つ目のテンプレート `bndKey C ar N Nx x a`{.Agda} は有界量化子に使われる。ペイロードは、項の符号と本体の符号の対である。項の符号は `Nx`{.Agda} にあるタグと `x`{.Agda} にある値の順序対 `T`{.Agda}、本体の符号は `a`{.Agda} にある値 `Av`{.Agda} である。したがって鍵は `pr A (pr Nv (pr T Av))`{.Agda} になる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {k : ℕ} (C ar N Nx x a : Fin k) (δ : Vec S k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup C δ) .fst
    A = (lookup ar δ) .fst
    Nv = (lookup N δ) .fst
```

<!--en-->
The term code `T`{.Agda} and the body code `Av`{.Agda} are named so that the readings can state their conclusion as one membership.
<!--zh-->
词项码 `T`{.Agda} 与主体的码 `Av`{.Agda} 被命名，这样两个读取就能把结论表述成一个成员关系。
<!--ja-->
項の符号 `T`{.Agda} と本体の符号 `Av`{.Agda} に名前を付けることで、二つの読解は結論を一つの所属として述べられる。
<!--/-->

```agda
    T = pr ((lookup Nx δ) .fst) ((lookup x δ) .fst)
    Av = (lookup a δ) .fst
```

<!--en-->
**Lemma** (`bndKey-out`{.Agda}) If `bndKey C ar N Nx x a`{.Agda} is satisfied, the key `pr A (pr Nv (pr T Av))`{.Agda} belongs to `Cv`{.Agda}, by `E.member-out`{.Agda} at the expression `bndKeyExpr`{.Agda}. It says nothing yet about whether the term code is legal or the body code is itself a key.
<!--zh-->
**引理** (`bndKey-out`{.Agda}) 若 `bndKey C ar N Nx x a`{.Agda} 被满足，则键 `pr A (pr Nv (pr T Av))`{.Agda} 属于 `Cv`{.Agda}，由 `E.member-out`{.Agda} 在表达式 `bndKeyExpr`{.Agda} 处得出。它还没有说明词项码是否合法，也没有说明主体的码本身是不是键。
<!--ja-->
**補題** (`bndKey-out`{.Agda}) `bndKey C ar N Nx x a`{.Agda} が充足されるなら、鍵 `pr A (pr Nv (pr T Av))`{.Agda} は `Cv`{.Agda} に属する。式 `bndKeyExpr`{.Agda} での `E.member-out`{.Agda} による。項の符号が正当かどうか、本体の符号がそれ自体鍵かどうかについては、まだ何も述べない。
<!--/-->

```agda
  bndKey-out : ⟨ δ ⊨̃ bndKey C ar N Nx x a ⟩♯ → pr A (pr Nv (pr T Av)) ∈ᵗ Cv
  bndKey-out = E.member-out (bndKeyExpr ar N Nx x a) (var C) δ
```

<!--en-->
**Lemma** (`bndKey-in`{.Agda}) The converse is `E.member-in`{.Agda} at the same expression.
<!--zh-->
**引理** (`bndKey-in`{.Agda}) 逆命题是同一表达式处的 `E.member-in`{.Agda}。
<!--ja-->
**補題** (`bndKey-in`{.Agda}) 逆は同じ式での `E.member-in`{.Agda} である。
<!--/-->

```agda
  bndKey-in : pr A (pr Nv (pr T Av)) ∈ᵗ Cv → ⟨ δ ⊨̃ bndKey C ar N Nx x a ⟩♯
  bndKey-in = E.member-in (bndKeyExpr ar N Nx x a) (var C) δ
```
</div>
</details>

<!--en-->
## Reading the payloads

The five payload formulas of `Shape`{.Agda} sit under nine binders, which bring the candidate key, its arity, its two coordinates and the tag into scope. The module below fixes an environment `δ`{.Agda} of that form. The arity is then at the position `i5`{.Agda}, the payload at `i0`{.Agda}, and the hypothesis `tg`{.Agda} says that the ten tag positions, shifted by nine, hold the numerals zero through nine. For each tag number `k`{.Agda}, the lemmas `payN-out`{.Agda} and `payN-in`{.Agda} identify the formula `Sh.payN k`{.Agda} with the ambient condition `PayN k A R`{.Agda}. They are assembled from one pair of lemmas for each of the five formulas.

The candidate set and the set of constants sit at the positions of `C`{.Agda} and `w`{.Agda}, shifted by nine, and we write `Cv`{.Agda} and `Wv`{.Agda} for their values.
<!--zh-->
## 读取载荷

`Shape`{.Agda} 的五条载荷公式位于九个约束子之下，这些约束子把候选键、它的元数、它的两个坐标和标签引入语境。下面的模块固定这种形式的环境 `δ`{.Agda}。此时元数位于位置 `i5`{.Agda}，载荷位于 `i0`{.Agda}，假设 `tg`{.Agda} 说，移动了九个位置的十个标签位置保存的是数码零到九。对每个标签编号 `k`{.Agda}，引理 `payN-out`{.Agda} 与 `payN-in`{.Agda} 把公式 `Sh.payN k`{.Agda} 与外围条件 `PayN k A R`{.Agda} 等同起来。它们由五条公式各自的一对引理装配而成。

候选集合与常元集位于 `C`{.Agda} 与 `w`{.Agda} 移动九个位置之后的位置，我们用 `Cv`{.Agda} 与 `Wv`{.Agda} 记它们的值。
<!--ja-->
## ペイロードを読む

`Shape`{.Agda} の五つのペイロードの論理式は九つの束縛子の下にあり、それらが候補の鍵、そのアリティ、二つの座標、タグを文脈に導入する。次のモジュールは、その形の環境 `δ`{.Agda} を固定する。このときアリティは位置 `i5`{.Agda}、ペイロードは `i0`{.Agda} にあり、仮定 `tg`{.Agda} は、九つ分ずらした十個のタグの位置が数項の零から九を保持することを述べる。各タグの番号 `k`{.Agda} について、補題 `payN-out`{.Agda} と `payN-in`{.Agda} が論理式 `Sh.payN k`{.Agda} と外側の条件 `PayN k A R`{.Agda} を同一視する。これらは、五つの論理式それぞれの補題の組から組み立てられる。

候補の集合と定数の集合は、`C`{.Agda} と `w`{.Agda} を九つ分ずらした位置にあり、それらの値を `Cv`{.Agda} と `Wv`{.Agda} と書く。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PayRead {m : ℕ} (C w : Fin m) (N : Fin 10 → Fin m) (δ : Vec S (9 + m))
  (tg : Tags δ (shN 9 N)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup (sh 9 C) δ) .fst
    Wv = (lookup (sh 9 w) δ) .fst
```

<!--en-->
The arity `A`{.Agda} and the payload `R`{.Agda} are the values at `i5`{.Agda} and `i0`{.Agda}, and `rS`{.Agda} is the payload as an element of `S`{.Agda}. The facts `q0`{.Agda} and `q1`{.Agda} are the hypothesis `tg`{.Agda} at the tags zero and one, the two numerals that term codes carry.
<!--zh-->
元数 `A`{.Agda} 与载荷 `R`{.Agda} 是 `i5`{.Agda} 与 `i0`{.Agda} 处的值，`rS`{.Agda} 是作为 `S`{.Agda} 元素的载荷。事实 `q0`{.Agda} 与 `q1`{.Agda} 是假设 `tg`{.Agda} 在标签零与一处的取值，这是词项码所带的两个数码。
<!--ja-->
アリティ `A`{.Agda} とペイロード `R`{.Agda} は `i5`{.Agda} と `i0`{.Agda} にある値で、`rS`{.Agda} は `S`{.Agda} の要素としてのペイロードである。事実 `q0`{.Agda} と `q1`{.Agda} は、仮定 `tg`{.Agda} のタグ零と一での値であり、項の符号が運ぶ二つの数項である。
<!--/-->

```agda
    A = (lookup i5 δ) .fst
    R = (lookup i0 δ) .fst
    q0 = tg f0
    q1 = tg f1
    rS = lookup i0 δ
```

<!--en-->
The formulas come from `Shape`{.Agda}, opened under the local name `Sh`{.Agda}, and the ambient conditions from `CodesSem`{.Agda} at the sets `Wv`{.Agda} and `Cv`{.Agda}.
<!--zh-->
这些公式来自 `Shape`{.Agda}，以局部名 `Sh`{.Agda} 打开；外围条件来自 `CodesSem`{.Agda}，取集合 `Wv`{.Agda} 与 `Cv`{.Agda}。
<!--ja-->
論理式は `Shape`{.Agda} から来て、局所名 `Sh`{.Agda} で開かれる。外側の条件は、集合 `Wv`{.Agda} と `Cv`{.Agda} での `CodesSem`{.Agda} から来る。
<!--/-->

```agda
    module Sh = Shape C w N
  open CodesSem Wv Cv
```

<!--en-->
The bodies of the three formulas that have a pair payload are named under twelve binders, since the pair adds its two coordinates and the container that holds them. The atomic body asks that both coordinates be term codes, by `isTm`{.Agda} at the positions `i1`{.Agda} and `i0`{.Agda}. The binary body asks that both keys lie in the candidate set, by the atoms `appAt`{.Agda}.
<!--zh-->
有序对载荷的三条公式，其主体在十二个约束子之下命名，因为有序对加入了两个坐标和容纳它们的容器。原子主体要求两个坐标都是词项码，即在位置 `i1`{.Agda} 与 `i0`{.Agda} 处使用 `isTm`{.Agda}。二元主体要求两个键都属于候选集合，用的是原子 `appAt`{.Agda}。
<!--ja-->
ペイロードが順序対である三つの論理式の本体には、十二個の束縛子の下で名前を付ける。順序対が二つの座標とそれらを保持する容器を加えるからである。原子の本体は、位置 `i1`{.Agda} と `i0`{.Agda} での `isTm`{.Agda} により、両方の座標が項の符号であることを要求する。二項の本体は、原子 `appAt`{.Agda} により、両方の鍵が候補の集合に属することを要求する。
<!--/-->

```agda
  private
    tmBody : Formula S (12 + m)
    tmBody = isTm i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) ∧̇ isTm i0 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1))
    binBody : Formula S (12 + m)
    binBody = appAt (sh 12 C) i8 i1 ∧̇ appAt (sh 12 C) i8 i0
```

<!--en-->
The bounded body mixes the two: the first coordinate is a term code, and the key of the second coordinate at the successor arity lies in the candidate set, by `keyUp`{.Agda}.
<!--zh-->
有界主体把两者混合：第一个坐标是词项码，第二个坐标在后继元数处的键属于候选集合，用的是 `keyUp`{.Agda}。
<!--ja-->
有界の本体は両者を混ぜたものである。第一座標は項の符号であり、第二座標の後者のアリティでの鍵は、`keyUp`{.Agda} により候補の集合に属する。
<!--/-->

```agda
    bqBody : Formula S (12 + m)
    bqBody = isTm i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) ∧̇ keyUp (sh 12 C) i8 i0
```

<!--en-->
**Lemma** (`atom-out`{.Agda}) If the atomic payload formula is satisfied, then `AtomP A R`{.Agda} holds.

**Proof** The formula is a bounded existential over a pair. The lemma `bothEx-out`{.Agda} returns, merely, the two coordinates `t`{.Agda} and `u`{.Agda}, a container, the equation of the payload with their pair, and the satisfaction of the body. Under `map♯`{.Agda}, each conjunct of the body is read by `isTm-out`{.Agda}, with the tag facts `q0`{.Agda} and `q1`{.Agda}, into a term-code statement `IsTmV`{.Agda}.
<!--zh-->
**引理** (`atom-out`{.Agda}) 若原子载荷公式被满足，则 `AtomP A R`{.Agda} 成立。

**证明** 该公式是对有序对的有界存在量化。引理 `bothEx-out`{.Agda} 仅仅给出两个坐标 `t`{.Agda} 与 `u`{.Agda}、一个容器、载荷等于它们的有序对这一等式，以及主体的满足关系。在 `map♯`{.Agda} 之下，主体的每个合取项借助标签事实 `q0`{.Agda} 与 `q1`{.Agda}，由 `isTm-out`{.Agda} 读成词项码的断言 `IsTmV`{.Agda}。
<!--ja-->
**補題** (`atom-out`{.Agda}) 原子のペイロードの論理式が充足されるなら、`AtomP A R`{.Agda} が成り立つ。

**証明** この論理式は順序対についての有界な存在量化である。補題 `bothEx-out`{.Agda} が、単に存在する形で、二つの座標 `t`{.Agda} と `u`{.Agda}、容器、ペイロードがそれらの順序対に等しいという等式、本体の充足を返す。`map♯`{.Agda} の下で、本体の各連言項は、タグの事実 `q0`{.Agda} と `q1`{.Agda} を使って `isTm-out`{.Agda} により項の符号の主張 `IsTmV`{.Agda} に読まれる。
<!--/-->

```agda
  atom-out : ⟨ δ ⊨̃ Sh.atomPay ⟩♯ → AtomP A R
  atom-out h = map♯
    (λ { (t , u , s , (e , (ht , hu))) → t .fst , u .fst
       , ( e , ( isTm-out i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) (u ∷ t ∷ s ∷ δ) q0 q1 ht
               , isTm-out i0 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) (u ∷ t ∷ s ∷ δ) q0 q1 hu ) ) })
```

<!--en-->
The existential that `map♯`{.Agda} acts on is the one supplied by `bothEx-out`{.Agda}.
<!--zh-->
`map♯`{.Agda} 所作用的存在量化，就是 `bothEx-out`{.Agda} 提供的那个。
<!--ja-->
`map♯`{.Agda} が作用する存在量化は、`bothEx-out`{.Agda} が与えるものである。
<!--/-->

```agda
    (bothEx-out i0 tmBody δ h)
```

<!--en-->
**Lemma** (`atom-in`{.Agda}) Conversely, `AtomP A R`{.Agda} gives the satisfaction of the atomic payload formula.

**Proof** The goal is a satisfaction, hence a null proposition, so `recΩ`{.Agda} eliminates the sheaf existential in `AtomP`{.Agda}. Given the term codes `t`{.Agda} and `u`{.Agda}, the equation `e`{.Agda} and their legality, `fillBoth`{.Agda} introduces the existential with the coordinates presented as elements of `S`{.Agda} by `fstS`{.Agda} and `sndS`{.Agda}. The conjuncts of the body are built by `isTm-in`{.Agda}.
<!--zh-->
**引理** (`atom-in`{.Agda}) 反过来，`AtomP A R`{.Agda} 给出原子载荷公式的满足关系。

**证明** 目标是满足关系，因而是零化命题，所以用 `recΩ`{.Agda} 消去 `AtomP`{.Agda} 中的层化存在量化。给定词项码 `t`{.Agda} 与 `u`{.Agda}、等式 `e`{.Agda} 以及它们的合法性，`fillBoth`{.Agda} 引入这个存在量化，其中的坐标由 `fstS`{.Agda} 与 `sndS`{.Agda} 呈现为 `S`{.Agda} 的元素。主体的各合取项由 `isTm-in`{.Agda} 构造。
<!--ja-->
**補題** (`atom-in`{.Agda}) 逆に、`AtomP A R`{.Agda} は原子のペイロードの論理式の充足を与える。

**証明** 目標は充足であり、したがって零化命題なので、`recΩ`{.Agda} が `AtomP`{.Agda} の層化存在量化を除去する。項の符号 `t`{.Agda} と `u`{.Agda}、等式 `e`{.Agda}、それらの正当性が与えられると、`fillBoth`{.Agda} が存在量化を導入する。座標は `fstS`{.Agda} と `sndS`{.Agda} により `S`{.Agda} の要素として提示される。本体の各連言項は `isTm-in`{.Agda} で作る。
<!--/-->

```agda
  atom-in : AtomP A R → ⟨ δ ⊨̃ Sh.atomPay ⟩♯
  atom-in = recΩ (δ ⊨̃ Sh.atomPay)
    (λ { (t , u , (e , (ht , hu))) →
      fillBoth i0 δ (fstS rS t u e) (sndS rS t u e) e tmBody
        ( isTm-in i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) (δ12 t u e) q0 q1 ht
```

<!--en-->
The second conjunct is built the same way. The local environment `δ12`{.Agda} puts the two coordinates and their container on top of `δ`{.Agda}, which is exactly the environment in which the body is read.
<!--zh-->
第二个合取项以同样的方式构造。局部环境 `δ12`{.Agda} 把两个坐标及其容器放在 `δ`{.Agda} 之上，这正是读取主体所用的环境。
<!--ja-->
二つ目の連言項も同じように作る。局所環境 `δ12`{.Agda} は、二つの座標とその容器を `δ`{.Agda} の上に積んだもので、これがちょうど本体を読む環境である。
<!--/-->

```agda
        , isTm-in i0 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) (δ12 t u e) q0 q1 hu ) })
    where
    δ12 : (t u : V♯) (e : R ≡ pr t u) → Vec S (12 + m)
    δ12 t u e = sndS rS t u e ∷ fstS rS t u e ∷ container rS (fstS rS t u e) (sndS rS t u e) e .fst ∷ δ
```

<!--en-->
**Lemma** (`bin-out`{.Agda}) If the binary payload formula is satisfied, then `BinP A R`{.Agda} holds.

**Proof** As for the atomic case, `bothEx-out`{.Agda} supplies the two coordinates `a`{.Agda} and `b`{.Agda} and the equation of the payload. The adequacy `appAt-adequate`{.Agda} converts each application atom of the body into the membership of the pair of the arity with the coordinate in `Cv`{.Agda}.
<!--zh-->
**引理** (`bin-out`{.Agda}) 若二元载荷公式被满足，则 `BinP A R`{.Agda} 成立。

**证明** 与原子情形一样，`bothEx-out`{.Agda} 提供两个坐标 `a`{.Agda} 与 `b`{.Agda} 以及载荷的等式。充分性定理 `appAt-adequate`{.Agda} 把主体中的每个应用原子变成「元数与该坐标的有序对属于 `Cv`{.Agda}」这一成员关系。
<!--ja-->
**補題** (`bin-out`{.Agda}) 二項のペイロードの論理式が充足されるなら、`BinP A R`{.Agda} が成り立つ。

**証明** 原子の場合と同じく、`bothEx-out`{.Agda} が二つの座標 `a`{.Agda} と `b`{.Agda} とペイロードの等式を与える。妥当性定理 `appAt-adequate`{.Agda} が、本体の各適用原子を、アリティとその座標の順序対が `Cv`{.Agda} に属するという所属に変換する。
<!--/-->

```agda
  bin-out : ⟨ δ ⊨̃ Sh.binPay ⟩♯ → BinP A R
  bin-out h = map♯
    (λ { (a , b , s , (e , (ha , hb))) → a .fst , b .fst
       , ( e , ( subst ⟨_⟩♯ (appAt-adequate (sh 12 C) i8 i1 (b ∷ a ∷ s ∷ δ)) ha
               , subst ⟨_⟩♯ (appAt-adequate (sh 12 C) i8 i0 (b ∷ a ∷ s ∷ δ)) hb ) ) })
```

<!--en-->
Again the existential is the one that `bothEx-out`{.Agda} supplies.
<!--zh-->
这里的存在量化同样是 `bothEx-out`{.Agda} 提供的那个。
<!--ja-->
ここでも存在量化は `bothEx-out`{.Agda} が与えるものである。
<!--/-->

```agda
    (bothEx-out i0 binBody δ h)
```

<!--en-->
**Lemma** (`bin-in`{.Agda}) Conversely, `BinP A R`{.Agda} gives the satisfaction of the binary payload formula.

**Proof** We eliminate the sheaf existential in `BinP`{.Agda} with `recΩ`{.Agda} and introduce the existential of the formula with `fillBoth`{.Agda}. The two application atoms are obtained from the two memberships by transporting along the inverse of `appAt-adequate`{.Agda}.
<!--zh-->
**引理** (`bin-in`{.Agda}) 反过来，`BinP A R`{.Agda} 给出二元载荷公式的满足关系。

**证明** 我们用 `recΩ`{.Agda} 消去 `BinP`{.Agda} 中的层化存在量化，再用 `fillBoth`{.Agda} 引入公式中的存在量化。两个应用原子由两个成员关系沿 `appAt-adequate`{.Agda} 的逆传输得到。
<!--ja-->
**補題** (`bin-in`{.Agda}) 逆に、`BinP A R`{.Agda} は二項のペイロードの論理式の充足を与える。

**証明** `BinP`{.Agda} の層化存在量化を `recΩ`{.Agda} で除去し、論理式の存在量化を `fillBoth`{.Agda} で導入する。二つの適用原子は、二つの所属を `appAt-adequate`{.Agda} の逆に沿って輸送して得る。
<!--/-->

```agda
  bin-in : BinP A R → ⟨ δ ⊨̃ Sh.binPay ⟩♯
  bin-in = recΩ (δ ⊨̃ Sh.binPay)
    (λ { (a , b , (e , (ha , hb))) →
      fillBoth i0 δ (fstS rS a b e) (sndS rS a b e) e binBody
        ( subst ⟨_⟩♯ (sym (appAt-adequate (sh 12 C) i8 i1 (δ12 a b e))) ha
```

<!--en-->
The second atom is treated in the same way, and `δ12`{.Agda} is again the environment of twelve entries built from the two coordinates.
<!--zh-->
第二个原子以同样方式处理，`δ12`{.Agda} 仍然是由两个坐标搭出的十二项环境。
<!--ja-->
二つ目の原子も同じように扱い、`δ12`{.Agda} はやはり二つの座標から作る十二項目の環境である。
<!--/-->

```agda
        , subst ⟨_⟩♯ (sym (appAt-adequate (sh 12 C) i8 i0 (δ12 a b e))) hb ) })
    where
    δ12 : (a b : V♯) (e : R ≡ pr a b) → Vec S (12 + m)
    δ12 a b e = sndS rS a b e ∷ fstS rS a b e ∷ container rS (fstS rS a b e) (sndS rS a b e) e .fst ∷ δ
```

<!--en-->
**Lemma** (`con-out`{.Agda}) The falsity payload has no subordinate data. Its formula says that the payload equals the value at the tag position `N f0`{.Agda}, so composing with `q0`{.Agda} gives `ConP A R`{.Agda}.
<!--zh-->
**引理** (`con-out`{.Agda}) 对「假」而言，载荷不含从属数据。它的公式说载荷等于标签位置 `N f0`{.Agda} 处的值，所以与 `q0`{.Agda} 复合就得到 `ConP A R`{.Agda}。
<!--ja-->
**補題** (`con-out`{.Agda}) 偽のペイロードは従属するデータをもたない。その論理式は、ペイロードがタグの位置 `N f0`{.Agda} の値に等しいと述べるので、`q0`{.Agda} と合成すれば `ConP A R`{.Agda} が得られる。
<!--/-->

```agda
  con-out : ⟨ δ ⊨̃ Sh.conPay ⟩♯ → ConP A R
  con-out h = h ∙ q0
```

<!--en-->
**Lemma** (`con-in`{.Agda}) Conversely, composing `ConP A R`{.Agda} with the reverse of `q0`{.Agda} gives the equation that the formula states.
<!--zh-->
**引理** (`con-in`{.Agda}) 反过来，把 `ConP A R`{.Agda} 与 `q0`{.Agda} 的逆复合，就得到该公式所陈述的等式。
<!--ja-->
**補題** (`con-in`{.Agda}) 逆に、`ConP A R`{.Agda} を `q0`{.Agda} の逆と合成すれば、論理式が述べる等式が得られる。
<!--/-->

```agda
  con-in : ConP A R → ⟨ δ ⊨̃ Sh.conPay ⟩♯
  con-in h = h ∙ sym q0
```

<!--en-->
**Lemma** (`qu-out`{.Agda}) For the unbounded quantifiers, the payload formula is `keyUp`{.Agda} at the shifted set, the arity at `i5`{.Agda} and the payload at `i0`{.Agda}. Its outward reading is therefore `keyUp-out`{.Agda}, and it yields `QuP A R`{.Agda}.
<!--zh-->
**引理** (`qu-out`{.Agda}) 对无界量词，载荷公式就是 `keyUp`{.Agda}，取移动后的集合、`i5`{.Agda} 处的元数和 `i0`{.Agda} 处的载荷。因此它的向外读取就是 `keyUp-out`{.Agda}，得到 `QuP A R`{.Agda}。
<!--ja-->
**補題** (`qu-out`{.Agda}) 非有界量化子では、ペイロードの論理式は、ずらした集合、`i5`{.Agda} のアリティ、`i0`{.Agda} のペイロードでの `keyUp`{.Agda} である。したがってその外向きの読解は `keyUp-out`{.Agda} であり、`QuP A R`{.Agda} が得られる。
<!--/-->

```agda
  qu-out : ⟨ δ ⊨̃ Sh.quPay ⟩♯ → QuP A R
  qu-out = keyUp-out (sh 9 C) i5 i0 δ
```

<!--en-->
**Lemma** (`qu-in`{.Agda}) The inward reading is `keyUp-in`{.Agda} at the same arguments.
<!--zh-->
**引理** (`qu-in`{.Agda}) 向内读取是同样参数处的 `keyUp-in`{.Agda}。
<!--ja-->
**補題** (`qu-in`{.Agda}) 内向きの読解は、同じ引数での `keyUp-in`{.Agda} である。
<!--/-->

```agda
  qu-in : QuP A R → ⟨ δ ⊨̃ Sh.quPay ⟩♯
  qu-in = keyUp-in (sh 9 C) i5 i0 δ
```

<!--en-->
**Lemma** (`bq-out`{.Agda}) If the bounded payload formula is satisfied, then `BqP A R`{.Agda} holds.

**Proof** The shape is that of the atomic case. The lemma `bothEx-out`{.Agda} gives the coordinates `t`{.Agda} and `a`{.Agda}, the first conjunct is read by `isTm-out`{.Agda}, and the second by `keyUp-out`{.Agda}, at the set shifted by twelve.
<!--zh-->
**引理** (`bq-out`{.Agda}) 若有界载荷公式被满足，则 `BqP A R`{.Agda} 成立。

**证明** 形状与原子情形相同。引理 `bothEx-out`{.Agda} 给出坐标 `t`{.Agda} 与 `a`{.Agda}，第一个合取项由 `isTm-out`{.Agda} 读取，第二个合取项由 `keyUp-out`{.Agda} 在移动了十二个位置的集合处读取。
<!--ja-->
**補題** (`bq-out`{.Agda}) 有界のペイロードの論理式が充足されるなら、`BqP A R`{.Agda} が成り立つ。

**証明** 形は原子の場合と同じである。補題 `bothEx-out`{.Agda} が座標 `t`{.Agda} と `a`{.Agda} を与え、第一の連言項は `isTm-out`{.Agda} で、第二の連言項は十二個分ずらした集合での `keyUp-out`{.Agda} で読まれる。
<!--/-->

```agda
  bq-out : ⟨ δ ⊨̃ Sh.bqPay ⟩♯ → BqP A R
  bq-out h = map♯
    (λ { (t , a , s , (e , (ht , ha))) → t .fst , a .fst
       , ( e , ( isTm-out i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) (a ∷ t ∷ s ∷ δ) q0 q1 ht
               , keyUp-out (sh 12 C) i8 i0 (a ∷ t ∷ s ∷ δ) ha ) ) })
```

<!--en-->
The existential that `map♯`{.Agda} acts on comes from `bothEx-out`{.Agda}.
<!--zh-->
`map♯`{.Agda} 所作用的存在量化来自 `bothEx-out`{.Agda}。
<!--ja-->
`map♯`{.Agda} が作用する存在量化は `bothEx-out`{.Agda} から来る。
<!--/-->

```agda
    (bothEx-out i0 bqBody δ h)
```

<!--en-->
**Lemma** (`bq-in`{.Agda}) Conversely, `BqP A R`{.Agda} gives the satisfaction of the bounded payload formula.

**Proof** After `recΩ`{.Agda} eliminates the sheaf existential in `BqP`{.Agda}, `fillBoth`{.Agda} introduces the existential of the formula. The first conjunct is built by `isTm-in`{.Agda}.
<!--zh-->
**引理** (`bq-in`{.Agda}) 反过来，`BqP A R`{.Agda} 给出有界载荷公式的满足关系。

**证明** `recΩ`{.Agda} 消去 `BqP`{.Agda} 中的层化存在量化之后，`fillBoth`{.Agda} 引入公式中的存在量化。第一个合取项由 `isTm-in`{.Agda} 构造。
<!--ja-->
**補題** (`bq-in`{.Agda}) 逆に、`BqP A R`{.Agda} は有界のペイロードの論理式の充足を与える。

**証明** `recΩ`{.Agda} が `BqP`{.Agda} の層化存在量化を除去した後、`fillBoth`{.Agda} が論理式の存在量化を導入する。第一の連言項は `isTm-in`{.Agda} で作る。
<!--/-->

```agda
  bq-in : BqP A R → ⟨ δ ⊨̃ Sh.bqPay ⟩♯
  bq-in = recΩ (δ ⊨̃ Sh.bqPay)
    (λ { (t , a , (e , (ht , ha))) →
      fillBoth i0 δ (fstS rS t a e) (sndS rS t a e) e bqBody
        ( isTm-in i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) (δ12 t a e) q0 q1 ht
```

<!--en-->
The second conjunct is `keyUp-in`{.Agda} in the environment of twelve entries `δ12`{.Agda}, which again holds the two coordinates and their container.
<!--zh-->
第二个合取项是 `keyUp-in`{.Agda} 在十二项环境 `δ12`{.Agda} 中的实例，该环境同样含有两个坐标及其容器。
<!--ja-->
第二の連言項は、十二項目の環境 `δ12`{.Agda} での `keyUp-in`{.Agda} である。この環境もまた二つの座標とその容器を含む。
<!--/-->

```agda
        , keyUp-in (sh 12 C) i8 i0 (δ12 t a e) ha ) })
    where
    δ12 : (t a : V♯) (e : R ≡ pr t a) → Vec S (12 + m)
    δ12 t a e = sndS rS t a e ∷ fstS rS t a e ∷ container rS (fstS rS t a e) (sndS rS t a e) e .fst ∷ δ
```

<!--en-->
**Construction** (`payN-out`{.Agda}) The outward readings are collected into one function by recursion on the tag number, in the pattern of `PayN`{.Agda}. The tags zero and one use `atom-out`{.Agda}, and the tags two and three use `bin-out`{.Agda}.
<!--zh-->
**构造** (`payN-out`{.Agda}) 向外读取按照 `PayN`{.Agda} 的模式，对标签编号做递归，汇集成一个函数。标签零与一用 `atom-out`{.Agda}，标签二与三用 `bin-out`{.Agda}。
<!--ja-->
**構成** (`payN-out`{.Agda}) 外向きの読解は、`PayN`{.Agda} の型に従ってタグの番号による再帰で一つの関数にまとめられる。タグ零と一は `atom-out`{.Agda} を、タグ二と三は `bin-out`{.Agda} を使う。
<!--/-->

```agda
  payN-out : (k : ℕ) → ⟨ δ ⊨̃ Sh.payN k ⟩♯ → PayN k A R
  payN-out 0 = atom-out
  payN-out 1 = atom-out
  payN-out 2 = bin-out
  payN-out 3 = bin-out
```

<!--en-->
Tag four uses `bin-out`{.Agda} once more, tag five uses `con-out`{.Agda}, tags six and seven use `qu-out`{.Agda}, and tag eight uses `bq-out`{.Agda}.
<!--zh-->
标签四再次用 `bin-out`{.Agda}，标签五用 `con-out`{.Agda}，标签六与七用 `qu-out`{.Agda}，标签八用 `bq-out`{.Agda}。
<!--ja-->
タグ四はもう一度 `bin-out`{.Agda} を、タグ五は `con-out`{.Agda} を、タグ六と七は `qu-out`{.Agda} を、タグ八は `bq-out`{.Agda} を使う。
<!--/-->

```agda
  payN-out 4 = bin-out
  payN-out 5 = con-out
  payN-out 6 = qu-out
  payN-out 7 = qu-out
  payN-out 8 = bq-out
```

<!--en-->
Tag nine uses `bq-out`{.Agda}. For a number above nine, the formula and the condition are the same empty type, so the identity serves.
<!--zh-->
标签九用 `bq-out`{.Agda}。对大于九的数，公式与条件是同一个空类型，所以恒等函数就够了。
<!--ja-->
タグ九は `bq-out`{.Agda} を使う。九より大きい数では、論理式と条件は同じ空型なので、恒等関数で足りる。
<!--/-->

```agda
  payN-out 9 = bq-out
  payN-out (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) h = h
```

<!--en-->
**Construction** (`payN-in`{.Agda}) The inward readings are collected in the same way: `atom-in`{.Agda} for the tags zero and one, and `bin-in`{.Agda} for the tags two and three.
<!--zh-->
**构造** (`payN-in`{.Agda}) 向内读取以同样的方式汇集：标签零与一用 `atom-in`{.Agda}，标签二与三用 `bin-in`{.Agda}。
<!--ja-->
**構成** (`payN-in`{.Agda}) 内向きの読解も同じようにまとめる。タグ零と一は `atom-in`{.Agda}、タグ二と三は `bin-in`{.Agda} である。
<!--/-->

```agda
  payN-in : (k : ℕ) → PayN k A R → ⟨ δ ⊨̃ Sh.payN k ⟩♯
  payN-in 0 = atom-in
  payN-in 1 = atom-in
  payN-in 2 = bin-in
  payN-in 3 = bin-in
```

<!--en-->
Tag four is `bin-in`{.Agda}, tag five is `con-in`{.Agda}, tags six and seven are `qu-in`{.Agda}, and tag eight is `bq-in`{.Agda}.
<!--zh-->
标签四是 `bin-in`{.Agda}，标签五是 `con-in`{.Agda}，标签六与七是 `qu-in`{.Agda}，标签八是 `bq-in`{.Agda}。
<!--ja-->
タグ四は `bin-in`{.Agda}、タグ五は `con-in`{.Agda}、タグ六と七は `qu-in`{.Agda}、タグ八は `bq-in`{.Agda} である。
<!--/-->

```agda
  payN-in 4 = bin-in
  payN-in 5 = con-in
  payN-in 6 = qu-in
  payN-in 7 = qu-in
  payN-in 8 = bq-in
```

<!--en-->
Tag nine is `bq-in`{.Agda}, and the numbers above nine again use the identity of the empty type.
<!--zh-->
标签九是 `bq-in`{.Agda}，大于九的数同样使用空类型的恒等函数。
<!--ja-->
タグ九は `bq-in`{.Agda} で、九より大きい数はやはり空型の恒等関数を使う。
<!--/-->

```agda
  payN-in 9 = bq-in
  payN-in (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) h = h
```
</div>
</details>

<!--en-->
## Reading the ten-way test

A tagged payload passes the test `Sh.ten`{.Agda} when it passes the test `at j`{.Agda} for one of the ten tags `j`{.Agda}. The test for a tag `j`{.Agda} splits the tagged payload into the tag, held at the position `N j`{.Agda}, and a payload, and applies the payload formula of that tag. The module below reads the whole test as the statement `Key A P`{.Agda}. It fixes an environment `δ`{.Agda} of seven further entries, those that the shape test sits under, in which the arity `A`{.Agda} is at the position `i3`{.Agda} and the tagged payload `P`{.Agda} at `i0`{.Agda}. The hypothesis `tg`{.Agda} again fixes the tags. We write `Cv`{.Agda} and `Wv`{.Agda} for the values at the shifted positions of `C`{.Agda} and `w`{.Agda}.
<!--zh-->
## 读取十路检验

带标签的载荷通过检验 `Sh.ten`{.Agda}，当且仅当它对十个标签 `j`{.Agda} 之一通过检验 `at j`{.Agda}。标签 `j`{.Agda} 的检验把带标签的载荷分成标签 (保存在位置 `N j`{.Agda}) 与载荷两部分，再应用该标签的载荷公式。下面的模块把整个检验读成断言 `Key A P`{.Agda}。它固定一个多出七项的环境 `δ`{.Agda}，那七项是形状检验所处的约束子，其中元数 `A`{.Agda} 位于位置 `i3`{.Agda}，带标签的载荷 `P`{.Agda} 位于 `i0`{.Agda}。假设 `tg`{.Agda} 同样确定各个标签。我们用 `Cv`{.Agda} 与 `Wv`{.Agda} 记 `C`{.Agda} 与 `w`{.Agda} 移动后位置处的值。
<!--ja-->
## 十通りの検査を読む

タグ付きのペイロードが検査 `Sh.ten`{.Agda} を通るのは、十個のタグ `j`{.Agda} のうちのどれかについて検査 `at j`{.Agda} を通るときである。タグ `j`{.Agda} の検査は、タグ付きのペイロードを、位置 `N j`{.Agda} に保持されたタグとペイロードに分け、そのタグのペイロードの論理式を適用する。次のモジュールは、検査全体を主張 `Key A P`{.Agda} として読む。このモジュールは、形の検査が置かれる七つの束縛子の分だけ長い環境 `δ`{.Agda} を固定する。その中でアリティ `A`{.Agda} は位置 `i3`{.Agda}、タグ付きのペイロード `P`{.Agda} は `i0`{.Agda} にある。仮定 `tg`{.Agda} はここでもタグを固定する。ずらした `C`{.Agda} と `w`{.Agda} の位置にある値を `Cv`{.Agda} と `Wv`{.Agda} と書く。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module TenRead {m : ℕ} (C w : Fin m) (N : Fin 10 → Fin m) (δ : Vec S (7 + m))
  (tg : Tags δ (shN 7 N)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup (sh 7 C) δ) .fst
    Wv = (lookup (sh 7 w) δ) .fst
```

<!--en-->
The values `A`{.Agda} and `P`{.Agda} sit at `i3`{.Agda} and `i0`{.Agda}, and `pS`{.Agda} is the tagged payload as an element of `S`{.Agda}. As before, `Sh`{.Agda} opens `Shape`{.Agda}, and `CodesSem`{.Agda} supplies the ambient conditions.
<!--zh-->
值 `A`{.Agda} 与 `P`{.Agda} 位于 `i3`{.Agda} 与 `i0`{.Agda}，`pS`{.Agda} 是作为 `S`{.Agda} 元素的带标签载荷。与前面一样，`Sh`{.Agda} 打开 `Shape`{.Agda}，`CodesSem`{.Agda} 提供外围条件。
<!--ja-->
値 `A`{.Agda} と `P`{.Agda} は `i3`{.Agda} と `i0`{.Agda} にあり、`pS`{.Agda} は `S`{.Agda} の要素としてのタグ付きペイロードである。前と同じく `Sh`{.Agda} が `Shape`{.Agda} を開き、`CodesSem`{.Agda} が外側の条件を与える。
<!--/-->

```agda
    A = (lookup i3 δ) .fst
    P = (lookup i0 δ) .fst
    pS = lookup i0 δ
    module Sh = Shape C w N
  open CodesSem Wv Cv
```

<!--en-->
**Lemma** (`at-out`{.Agda}) If the test for a tag `j`{.Agda} is satisfied, then `Key A P`{.Agda} holds.

**Proof** The test is a bounded existential over the second coordinate of the tagged payload. Under `map♯`{.Agda}, the lemma `sndEx-out`{.Agda} gives a payload `r`{.Agda}, the equation of `P`{.Agda} with the pair of the value at the tag position and `r`{.Agda}, and the satisfaction of the payload formula. The tag fact `tg j`{.Agda} rewrites the equation to use the numeral of `j`{.Agda}, and `payN-out`{.Agda} reads the payload formula as `PayN`{.Agda}.
<!--zh-->
**引理** (`at-out`{.Agda}) 若标签 `j`{.Agda} 的检验被满足，则 `Key A P`{.Agda} 成立。

**证明** 该检验是对带标签载荷第二分量的有界存在量化。在 `map♯`{.Agda} 之下，引理 `sndEx-out`{.Agda} 给出载荷 `r`{.Agda}、`P`{.Agda} 等于「标签位置的值与 `r`{.Agda} 的有序对」这一等式，以及载荷公式的满足关系。标签事实 `tg j`{.Agda} 把等式改写成使用 `j`{.Agda} 的数码，`payN-out`{.Agda} 再把载荷公式读成 `PayN`{.Agda}。
<!--ja-->
**補題** (`at-out`{.Agda}) タグ `j`{.Agda} の検査が充足されるなら、`Key A P`{.Agda} が成り立つ。

**証明** この検査は、タグ付きペイロードの第二成分についての有界な存在量化である。`map♯`{.Agda} の下で、補題 `sndEx-out`{.Agda} がペイロード `r`{.Agda}、`P`{.Agda} がタグの位置の値と `r`{.Agda} の順序対に等しいという等式、ペイロードの論理式の充足を与える。タグの事実 `tg j`{.Agda} が等式を `j`{.Agda} の数項を使う形に書き換え、`payN-out`{.Agda} がペイロードの論理式を `PayN`{.Agda} として読む。
<!--/-->

```agda
  at-out : (j : Fin 10) → ⟨ δ ⊨̃ Sh.at j ⟩♯ → Key A P
  at-out j h = map♯
    (λ { (r , s , (e , hp)) → j , r .fst
       , ( e ∙ cong (λ a → pr a (r .fst)) (tg j)
         , PayRead.payN-out C w N (r ∷ s ∷ δ) tg (toℕ j) hp ) })
```

<!--en-->
The existential that `map♯`{.Agda} acts on is the one supplied by `sndEx-out`{.Agda}.
<!--zh-->
`map♯`{.Agda} 所作用的存在量化，就是 `sndEx-out`{.Agda} 提供的那个。
<!--ja-->
`map♯`{.Agda} が作用する存在量化は、`sndEx-out`{.Agda} が与えるものである。
<!--/-->

```agda
    (sndEx-out i0 (sh 7 (N j)) (Sh.pay j) δ h)
```

<!--en-->
**Lemma** (`at-in`{.Agda}) Conversely, a tag `j`{.Agda}, a payload `r`{.Agda} with `P`{.Agda} equal to the pair of the numeral of `j`{.Agda} and `r`{.Agda}, and the condition `PayN`{.Agda} for the payload give the satisfaction of the test for `j`{.Agda}.

**Proof** The lemma `fillSnd`{.Agda} introduces the existential, with the payload `rS`{.Agda} as the second coordinate and the equation `e'`{.Agda} stated at the tag position. The payload formula is built by `payN-in`{.Agda} in the environment extended by `rS`{.Agda} and its container.
<!--zh-->
**引理** (`at-in`{.Agda}) 反过来，给定标签 `j`{.Agda}、使 `P`{.Agda} 等于 `j`{.Agda} 的数码与 `r`{.Agda} 之有序对的载荷 `r`{.Agda}，以及该载荷满足的条件 `PayN`{.Agda}，就得到 `j`{.Agda} 的检验的满足关系。

**证明** 引理 `fillSnd`{.Agda} 引入存在量化，以载荷 `rS`{.Agda} 为第二分量，等式 `e'`{.Agda} 则在标签位置处陈述。载荷公式由 `payN-in`{.Agda} 在以 `rS`{.Agda} 及其容器扩张的环境中构造。
<!--ja-->
**補題** (`at-in`{.Agda}) 逆に、タグ `j`{.Agda}、`P`{.Agda} が `j`{.Agda} の数項と `r`{.Agda} の順序対に等しいペイロード `r`{.Agda}、そのペイロードの条件 `PayN`{.Agda} が与えられると、`j`{.Agda} の検査の充足が得られる。

**証明** 補題 `fillSnd`{.Agda} が存在量化を導入する。第二成分はペイロード `rS`{.Agda} で、等式 `e'`{.Agda} はタグの位置で述べられる。ペイロードの論理式は、`rS`{.Agda} とその容器で拡張した環境で `payN-in`{.Agda} により作る。
<!--/-->

```agda
  at-in : (j : Fin 10) (r : V♯) (e : P ≡ pr (# (toℕ j)) r) → PayN (toℕ j) A r → ⟨ δ ⊨̃ Sh.at j ⟩♯
  at-in j r e pay =
    fillSnd i0 δ (lookup (sh 7 (N j)) δ) rS e' (Sh.pay j)
      (PayRead.payN-in C w N (rS ∷ container pS (lookup (sh 7 (N j)) δ) rS e' .fst ∷ δ) tg (toℕ j) pay)
      (sh 7 (N j)) refl
```

<!--en-->
The payload `rS`{.Agda} is the second coordinate of the tagged payload, presented as an element of `S`{.Agda} by `sndS`{.Agda}. The equation `e'`{.Agda} is `e`{.Agda} with the numeral of `j`{.Agda} replaced by the value at the tag position, by the reverse of `tg j`{.Agda}.
<!--zh-->
载荷 `rS`{.Agda} 是带标签载荷的第二分量，由 `sndS`{.Agda} 呈现为 `S`{.Agda} 的元素。等式 `e'`{.Agda} 是 `e`{.Agda} 经 `tg j`{.Agda} 的逆，把 `j`{.Agda} 的数码换成标签位置处的值之后的结果。
<!--ja-->
ペイロード `rS`{.Agda} はタグ付きペイロードの第二成分で、`sndS`{.Agda} により `S`{.Agda} の要素として提示される。等式 `e'`{.Agda} は、`e`{.Agda} の中の `j`{.Agda} の数項を、`tg j`{.Agda} の逆でタグの位置の値に置き換えたものである。
<!--/-->

```agda
    where
    rS : S
    rS = sndS pS (# (toℕ j)) r e
    e' : P ≡ pr ((lookup (sh 7 (N j)) δ) .fst) (rS .fst)
    e' = e ∙ cong (λ a → pr a r) (sym (tg j))
```

<!--en-->
**Lemma** (`ten-out`{.Agda}) If the ten-way test is satisfied, then `Key A P`{.Agda} holds. The test is a finite disjunction, and `bigOr-out`{.Agda} returns under the sheaf existential the index of a disjunct that is satisfied. We open it with `bind♯`{.Agda}, since the goal is again a sheaf existential, and apply `at-out`{.Agda} at that index.
<!--zh-->
**引理** (`ten-out`{.Agda}) 若十路检验被满足，则 `Key A P`{.Agda} 成立。该检验是有限析取，`bigOr-out`{.Agda} 在层化存在量化之下给出一个被满足的析取项的下标。因为目标仍是层化存在量化，我们用 `bind♯`{.Agda} 打开它，并在该下标处应用 `at-out`{.Agda}。
<!--ja-->
**補題** (`ten-out`{.Agda}) 十通りの検査が充足されるなら、`Key A P`{.Agda} が成り立つ。この検査は有限の選言であり、`bigOr-out`{.Agda} は充足される選言項の添字を層化存在量化の下で返す。目標もまた層化存在量化なので、`bind♯`{.Agda} でそれを開き、その添字で `at-out`{.Agda} を適用する。
<!--/-->

```agda
  ten-out : ⟨ δ ⊨̃ Sh.ten ⟩♯ → Key A P
  ten-out h = bind♯ (bigOr-out δ 9 Sh.at h) (λ { (j , hj) → at-out j hj })
```

<!--en-->
**Lemma** (`ten-in`{.Agda}) Conversely, `Key A P`{.Agda} gives the satisfaction of the ten-way test. The goal is a satisfaction, so `recΩ`{.Agda} eliminates the sheaf existential in `Key`{.Agda}, and `bigOr-in`{.Agda} chooses the disjunct of the tag `j`{.Agda} that it names, which `at-in`{.Agda} supplies. Together the two lemmas say that satisfying the ten-way test is the same as carrying a key.
<!--zh-->
**引理** (`ten-in`{.Agda}) 反过来，`Key A P`{.Agda} 给出十路检验的满足关系。目标是满足关系，所以用 `recΩ`{.Agda} 消去 `Key`{.Agda} 中的层化存在量化，再由 `bigOr-in`{.Agda} 选取它所指明的标签 `j`{.Agda} 的析取项，该项由 `at-in`{.Agda} 提供。两条引理合起来说明：满足十路检验，等同于带有一个键。
<!--ja-->
**補題** (`ten-in`{.Agda}) 逆に、`Key A P`{.Agda} は十通りの検査の充足を与える。目標は充足なので、`recΩ`{.Agda} が `Key`{.Agda} の層化存在量化を除去し、`bigOr-in`{.Agda} がそれが指名するタグ `j`{.Agda} の選言項を選ぶ。その項は `at-in`{.Agda} が与える。二つの補題を合わせると、十通りの検査を充足することは鍵をもつことと同じだと言える。
<!--/-->

```agda
  ten-in : Key A P → ⟨ δ ⊨̃ Sh.ten ⟩♯
  ten-in = recΩ (δ ⊨̃ Sh.ten)
    (λ { (j , r , (e , pay)) → bigOr-in δ 9 Sh.at j (at-in j r e pay) })
```
</div>
</details>

<!--en-->
## Reading the shape clause

The shape half `shapeAt`{.Agda} quantifies over the members of `C`{.Agda}. For each member `c`{.Agda}, it finds an entry `q`{.Agda} of the tower `E`{.Agda}, splits it into an arity and a set of environments, splits `c`{.Agda} into the same arity and a tagged payload, and applies the ten-way test to the payload. Taking the arity from `E`{.Agda} lets the formula find it without an unbounded quantifier. The module below reads the whole clause as a statement about sets, in an ordinary environment `γ`{.Agda} that holds `C`{.Agda}, the set `w`{.Agda} of constants, the tower `E`{.Agda} and the tags. We write `Cv`{.Agda}, `Wv`{.Agda} and `Ev`{.Agda} for the values at `C`{.Agda}, `w`{.Agda} and `E`{.Agda}.
<!--zh-->
## 读取形状子句

形状部分 `shapeAt`{.Agda} 对 `C`{.Agda} 的成员量化。对每个成员 `c`{.Agda}，它在塔 `E`{.Agda} 中找一个条目 `q`{.Agda}，把它拆成一个元数和一个环境之集，把 `c`{.Agda} 拆成同一个元数和一个带标签的载荷，再对载荷应用十路检验。元数取自 `E`{.Agda}，使公式不必用无界量词来寻找它。下面的模块把整条子句读成关于集合的断言，所在的普通环境 `γ`{.Agda} 保存 `C`{.Agda}、常元集 `w`{.Agda}、塔 `E`{.Agda} 以及各个标签。我们用 `Cv`{.Agda}、`Wv`{.Agda}、`Ev`{.Agda} 记 `C`{.Agda}、`w`{.Agda}、`E`{.Agda} 处的值。
<!--ja-->
## 形の節を読む

形の部分 `shapeAt`{.Agda} は `C`{.Agda} の要素について量化する。各要素 `c`{.Agda} について、塔 `E`{.Agda} の項目 `q`{.Agda} を見つけ、それをアリティと環境の集合に分け、`c`{.Agda} を同じアリティとタグ付きのペイロードに分け、ペイロードに十通りの検査を適用する。アリティを `E`{.Agda} から取ることで、論理式は非有界な量化子なしにそれを見つけられる。次のモジュールは、節全体を集合についての主張として読む。環境 `γ`{.Agda} は普通の環境で、`C`{.Agda}、定数の集合 `w`{.Agda}、塔 `E`{.Agda}、タグを保持する。`C`{.Agda}、`w`{.Agda}、`E`{.Agda} にある値を `Cv`{.Agda}、`Wv`{.Agda}、`Ev`{.Agda} と書く。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module ShapeRead {m : ℕ} (C w E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup C γ) .fst
    Wv = (lookup w γ) .fst
    Ev = (lookup E γ) .fst
```

<!--en-->
The formula `inner`{.Agda} is the body under the second existential: the code `c`{.Agda} is a pair of the arity with a payload that passes the ten-way test.
<!--zh-->
公式 `inner`{.Agda} 是第二个存在量化之下的主体：码 `c`{.Agda} 是元数与某个通过十路检验的载荷所成的有序对。
<!--ja-->
論理式 `inner`{.Agda} は二つ目の存在量化の下にある本体であり、符号 `c`{.Agda} がアリティと、十通りの検査を通るペイロードの順序対であることを述べる。
<!--/-->

```agda
    module Sh = Shape C w N
    inner : Formula S (5 + m)
    inner = sndEx i4 i1 Sh.ten
  open CodesSem Wv Cv
```

<!--en-->
**Definition** (`Shaped`{.Agda}) The statement `Shaped c`{.Agda} collects what the shape clause says about a member `c`{.Agda}. Merely, there are an arity `ar`{.Agda}, a set `F`{.Agda} and a payload `p`{.Agda} such that the pair of `ar`{.Agda} with `F`{.Agda} belongs to the tower, `c`{.Agda} is the pair of `ar`{.Agda} with `p`{.Agda}, and `Key ar p`{.Agda} holds. No decomposition is chosen and none is claimed to be unique.
<!--zh-->
**定义** (`Shaped`{.Agda}) 断言 `Shaped c`{.Agda} 汇集形状子句关于成员 `c`{.Agda} 所说的一切。仅仅存在元数 `ar`{.Agda}、集合 `F`{.Agda} 与载荷 `p`{.Agda}，使 `ar`{.Agda} 与 `F`{.Agda} 的有序对属于塔，`c`{.Agda} 是 `ar`{.Agda} 与 `p`{.Agda} 的有序对，且 `Key ar p`{.Agda} 成立。这里没有选定任何分解，也不声称分解是唯一的。
<!--ja-->
**定義** (`Shaped`{.Agda}) 主張 `Shaped c`{.Agda} は、形の節が要素 `c`{.Agda} について述べることを集めたものである。単に存在する形で、アリティ `ar`{.Agda}、集合 `F`{.Agda}、ペイロード `p`{.Agda} があり、`ar`{.Agda} と `F`{.Agda} の順序対が塔に属し、`c`{.Agda} は `ar`{.Agda} と `p`{.Agda} の順序対であって、`Key ar p`{.Agda} が成り立つ。分解は選ばれておらず、一意であるとも主張されない。
<!--/-->

```agda
  Shaped : V♯ → Type (ℓ-suc ℓ)
  Shaped c = ∥ Σ[ ar ∶ V♯ ] Σ[ F ∶ V♯ ] Σ[ p ∶ V♯ ]
               ((pr ar F ∈ᵗ Ev) × ((c ≡ pr ar p) × Key ar p)) ∥♯[ ℓ ]
```

<!--en-->
**Lemma** (`shape-out`{.Agda}) If `shapeAt C w E N`{.Agda} is satisfied, every member of `Cv`{.Agda} satisfies `Shaped`{.Agda}.

**Proof** Let a member `c`{.Agda} with its membership proof be given. Applying the satisfied clause to them gives, under the sheaf existential, an entry `q`{.Agda} of the tower. We open it with `bind♯`{.Agda}, then open the existential that splits `q`{.Agda} into its arity `ar`{.Agda} and set `F`{.Agda}, with the equation `eq`{.Agda} of `q`{.Agda} with their pair. The last existential splits `c`{.Agda} and ends in `map♯`{.Agda}.
<!--zh-->
**引理** (`shape-out`{.Agda}) 若 `shapeAt C w E N`{.Agda} 被满足，则 `Cv`{.Agda} 的每个成员都满足 `Shaped`{.Agda}。

**证明** 给定成员 `c`{.Agda} 及其成员关系的证明。把被满足的子句作用于它们，就在层化存在量化之下得到塔的一个条目 `q`{.Agda}。我们用 `bind♯`{.Agda} 打开它，再打开把 `q`{.Agda} 拆成元数 `ar`{.Agda} 与集合 `F`{.Agda} 的存在量化，同时得到 `q`{.Agda} 等于二者有序对的等式 `eq`{.Agda}。最后一个存在量化拆开 `c`{.Agda}，并以 `map♯`{.Agda} 结束。
<!--ja-->
**補題** (`shape-out`{.Agda}) `shapeAt C w E N`{.Agda} が充足されるなら、`Cv`{.Agda} のすべての要素は `Shaped`{.Agda} を満たす。

**証明** 要素 `c`{.Agda} とその所属の証明が与えられたとする。充足された節をそれらに適用すると、層化存在量化の下で塔の項目 `q`{.Agda} が得られる。これを `bind♯`{.Agda} で開き、続いて `q`{.Agda} をアリティ `ar`{.Agda} と集合 `F`{.Agda} に分ける存在量化を開く。このとき `q`{.Agda} が二つの順序対に等しいという等式 `eq`{.Agda} も得られる。最後の存在量化は `c`{.Agda} を分け、`map♯`{.Agda} で終わる。
<!--/-->

```agda
  shape-out : ⟨ γ ⊨̃ shapeAt C w E N ⟩♯ → (c : S) → c .fst ∈ᵗ Cv → Shaped (c .fst)
  shape-out h c c∈ = bind♯ (h c c∈)
    (λ { (q , (q∈ , hb)) → bind♯ (bothEx-out i0 inner (q ∷ c ∷ γ) hb)
      (λ { (ar , F , s , (eq , hs)) → map♯
        (λ { (p , s' , (ec , ht)) →
```

<!--en-->
The payload `p`{.Agda} and the equation `ec`{.Agda} of `c`{.Agda} with the pair of the arity and `p`{.Agda} come from the last existential. The membership of `q`{.Agda} in the tower is transported along `eq`{.Agda} to the membership of the pair, and `ten-out`{.Agda} reads the ten-way test as `Key ar p`{.Agda}.
<!--zh-->
载荷 `p`{.Agda} 以及 `c`{.Agda} 等于元数与 `p`{.Agda} 之有序对的等式 `ec`{.Agda}，来自最后一个存在量化。`q`{.Agda} 属于塔的成员关系沿 `eq`{.Agda} 传输成该有序对的成员关系，`ten-out`{.Agda} 把十路检验读成 `Key ar p`{.Agda}。
<!--ja-->
ペイロード `p`{.Agda} と、`c`{.Agda} がアリティと `p`{.Agda} の順序対に等しいという等式 `ec`{.Agda} は、最後の存在量化から来る。`q`{.Agda} が塔に属することは `eq`{.Agda} に沿って、その順序対が塔に属することに輸送され、`ten-out`{.Agda} が十通りの検査を `Key ar p`{.Agda} として読む。
<!--/-->

```agda
          ar .fst , F .fst , p .fst
          , ( subst (λ u → u ∈ᵗ Ev) eq q∈
            , ( ec , TenRead.ten-out C w N (p ∷ s' ∷ F ∷ ar ∷ s ∷ q ∷ c ∷ γ) tg ht ) ) })
        (sndEx-out i4 i1 Sh.ten (F ∷ ar ∷ s ∷ q ∷ c ∷ γ) hs) }) })
```

<!--en-->
**Lemma** (`shape-in`{.Agda}) Conversely, if every member of `Cv`{.Agda} satisfies `Shaped`{.Agda}, then `shapeAt C w E N`{.Agda} is satisfied.

**Proof** The goal for a member `c`{.Agda} is a satisfaction, hence a null proposition, so `recΩ`{.Agda} eliminates the sheaf existential in `Shaped`{.Agda}. This gives the arity `ar`{.Agda}, the set `F`{.Agda} and the payload `p`{.Agda} with their three facts. The proof now presents these sets as elements of `S`{.Agda}, so that the quantifiers of the formula can be filled with them.
<!--zh-->
**引理** (`shape-in`{.Agda}) 反过来，若 `Cv`{.Agda} 的每个成员都满足 `Shaped`{.Agda}，则 `shapeAt C w E N`{.Agda} 被满足。

**证明** 对成员 `c`{.Agda} 的目标是满足关系，因而是零化命题，所以用 `recΩ`{.Agda} 消去 `Shaped`{.Agda} 中的层化存在量化。这给出元数 `ar`{.Agda}、集合 `F`{.Agda} 与载荷 `p`{.Agda} 以及它们的三个事实。证明接着把这些集合呈现为 `S`{.Agda} 的元素，使公式的各个量词可以用它们来填充。
<!--ja-->
**補題** (`shape-in`{.Agda}) 逆に、`Cv`{.Agda} のすべての要素が `Shaped`{.Agda} を満たすなら、`shapeAt C w E N`{.Agda} は充足される。

**証明** 要素 `c`{.Agda} についての目標は充足であり、したがって零化命題なので、`recΩ`{.Agda} が `Shaped`{.Agda} の層化存在量化を除去する。これでアリティ `ar`{.Agda}、集合 `F`{.Agda}、ペイロード `p`{.Agda} とその三つの事実が得られる。証明はこれらの集合を `S`{.Agda} の要素として提示し、論理式の量化子をそれらで満たせるようにする。
<!--/-->

```agda
  shape-in : ((c : S) → c .fst ∈ᵗ Cv → Shaped (c .fst)) → ⟨ γ ⊨̃ shapeAt C w E N ⟩♯
  shape-in k c c∈ = recΩ ((c ∷ γ) ⊨̃ ∃̇∈ (var (sh 1 E)) (bothEx i0 inner))
    (λ { (ar , F , p , (q∈ , (ec , key))) →
      let qS = down (lookup E γ) (pr ar F) q∈
          arS = fstS qS ar F refl
```

<!--en-->
The tower entry `qS`{.Agda} is the pair of `ar`{.Agda} with `F`{.Agda}, presented by `down`{.Agda}. Its coordinates `arS`{.Agda} and `FS`{.Agda} come from `fstS`{.Agda} and `sndS`{.Agda}, `cq`{.Agda} is the container that holds them, and `δ2`{.Agda} and `δ5`{.Agda} are the environments after the first and the second existential. The payload `pS`{.Agda} is taken out of `c`{.Agda} in the same way.
<!--zh-->
塔的条目 `qS`{.Agda} 是 `ar`{.Agda} 与 `F`{.Agda} 的有序对，由 `down`{.Agda} 呈现。它的坐标 `arS`{.Agda} 与 `FS`{.Agda} 来自 `fstS`{.Agda} 与 `sndS`{.Agda}，`cq`{.Agda} 是容纳它们的容器，`δ2`{.Agda} 与 `δ5`{.Agda} 是第一个、第二个存在量化之后的环境。载荷 `pS`{.Agda} 以同样的方式从 `c`{.Agda} 中取出。
<!--ja-->
塔の項目 `qS`{.Agda} は `ar`{.Agda} と `F`{.Agda} の順序対で、`down`{.Agda} により提示される。その座標 `arS`{.Agda} と `FS`{.Agda} は `fstS`{.Agda} と `sndS`{.Agda} から来て、`cq`{.Agda} はそれらを保持する容器であり、`δ2`{.Agda} と `δ5`{.Agda} は一つ目と二つ目の存在量化の後の環境である。ペイロード `pS`{.Agda} は同じ方法で `c`{.Agda} から取り出す。
<!--/-->

```agda
          FS = sndS qS ar F refl
          δ2 = qS ∷ c ∷ γ
          cq = container qS arS FS refl
          δ5 = FS ∷ arS ∷ cq .fst ∷ δ2
          pS = sndS c ar p ec
```

<!--en-->
The container `cp`{.Agda} holds the arity and the payload inside `c`{.Agda}, and `δ7`{.Agda} is the environment under which the ten-way test is read. The result chooses the entry `qS`{.Agda} with `∣_∣♯`{.Agda}, fills the middle existential with `fillBoth`{.Agda}, and fills the inner one with `fillSnd`{.Agda}, using `ten-in`{.Agda} for the payload.
<!--zh-->
容器 `cp`{.Agda} 在 `c`{.Agda} 中容纳元数与载荷，`δ7`{.Agda} 是读取十路检验所在的环境。结果用 `∣_∣♯`{.Agda} 选定条目 `qS`{.Agda}，用 `fillBoth`{.Agda} 填充中间的存在量化，再用 `fillSnd`{.Agda} 填充最内层的存在量化，其中载荷由 `ten-in`{.Agda} 提供。
<!--ja-->
容器 `cp`{.Agda} は `c`{.Agda} の中でアリティとペイロードを保持し、`δ7`{.Agda} は十通りの検査が読まれる環境である。結果は、`∣_∣♯`{.Agda} で項目 `qS`{.Agda} を選び、`fillBoth`{.Agda} で真ん中の存在量化を、`fillSnd`{.Agda} で最も内側の存在量化を満たす。ペイロードには `ten-in`{.Agda} を用いる。
<!--/-->

```agda
          cp = container c arS pS ec
          δ7 = pS ∷ cp .fst ∷ δ5
      in ∣ qS , ( q∈ , fillBoth i0 δ2 arS FS refl inner
            (fillSnd i4 δ5 arS pS ec Sh.ten
              (TenRead.ten-in C w N δ7 tg key) i1 refl) ) ∣♯ })
```

<!--en-->
The hypothesis `Shaped`{.Agda}, applied to `c`{.Agda} and its membership, is the sheaf existential that `recΩ`{.Agda} eliminates. Together with `shape-out`{.Agda}, this identifies satisfaction of the shape clause with the statement that every member is `Shaped`{.Agda}.
<!--zh-->
假设 `Shaped`{.Agda} 作用于 `c`{.Agda} 及其成员关系，就是 `recΩ`{.Agda} 所消去的层化存在量化。与 `shape-out`{.Agda} 一起，这把形状子句的满足关系与「每个成员都 `Shaped`{.Agda}」这一断言等同起来。
<!--ja-->
仮定 `Shaped`{.Agda} を `c`{.Agda} とその所属に適用したものが、`recΩ`{.Agda} が除去する層化存在量化である。`shape-out`{.Agda} と合わせて、形の節の充足は、すべての要素が `Shaped`{.Agda} であるという主張と同一視される。
<!--/-->

```agda
    (k c c∈)
```
</div>
</details>

<!--en-->
## Reading the closure clauses

The closure half `closeAt`{.Agda} quantifies over the entries of the tower and, for each entry, conjoins the family of clauses `Close.all`{.Agda}. The clauses fall into five families: atomic formulas, binary connectives, falsity, unbounded quantifiers and bounded quantifiers. Each is read under four binders, which bring an entry of the tower, its two coordinates and the set that holds them into scope, so the arity is at the position `i1`{.Agda}. The module below reads each family as a closure property of the candidate set, one pair of lemmas for each, with the tags fixed by `tg`{.Agda}. We write `Cv`{.Agda} for the candidate set, `A`{.Agda} for the arity, and `arS`{.Agda} for the arity as an element of `S`{.Agda}.
<!--zh-->
## 读取封闭子句

封闭部分 `closeAt`{.Agda} 对塔的条目量化，并对每个条目合取子句族 `Close.all`{.Agda}。这些子句分成五族：原子公式、二元联结词、「假」、无界量词与有界量词。每条子句都在四个约束子之下读出，它们把塔的一个条目、它的两个坐标以及容纳它们的集合引入语境，所以元数位于位置 `i1`{.Agda}。下面的模块把每一族读成候选集合的一条封闭性质，每族一对引理，标签由 `tg`{.Agda} 固定。我们用 `Cv`{.Agda} 记候选集合，`A`{.Agda} 记元数，`arS`{.Agda} 记作为 `S`{.Agda} 元素的元数。
<!--ja-->
## 閉性の節を読む

閉性の部分 `closeAt`{.Agda} は塔の項目について量化し、各項目について節の族 `Close.all`{.Agda} を連言する。節は五つの族、すなわち原子論理式、二項結合子、偽、非有界量化子、有界量化子に分かれる。各節は四つの束縛子の下で読まれ、それらが塔の項目、その二つの座標、それらを保持する集合を文脈に導入するので、アリティは位置 `i1`{.Agda} にある。次のモジュールは各族を候補の集合の閉性の性質として読み、族ごとに補題の組を一つ与える。タグは `tg`{.Agda} で固定される。候補の集合を `Cv`{.Agda}、アリティを `A`{.Agda}、`S`{.Agda} の要素としてのアリティを `arS`{.Agda} と書く。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module CloseRead {m : ℕ} (C w : Fin m) (N : Fin 10 → Fin m) (δ : Vec S (4 + m)) (tg : Tags δ (shN 4 N)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup (sh 4 C) δ) .fst
    A = (lookup i1 δ) .fst
    arS = lookup i1 δ
```

<!--en-->
The clauses come from `Close`{.Agda}, opened under the local name `Cl`{.Agda}.
<!--zh-->
这些子句来自 `Close`{.Agda}，以局部名 `Cl`{.Agda} 打开。
<!--ja-->
節は `Close`{.Agda} から来て、局所名 `Cl`{.Agda} で開かれる。
<!--/-->

```agda
    module Cl = Close C w N
```

<!--en-->
**Lemma** (`atomClose-out`{.Agda}) An atomic clause is fixed by an outer tag `k`{.Agda}, the two term tags `Nx`{.Agda} and `Ny`{.Agda}, and two bounds `X`{.Agda} and `Y`{.Agda}, the second read after the first has been bound. If the clause is satisfied, then for every `x`{.Agda} in the first bound and every `y`{.Agda} in the second, the atomic key of the arity `A`{.Agda}, the tag numeral of `k`{.Agda}, and the two term codes built from the tag numerals of `Nx`{.Agda} and `Ny`{.Agda} and from `x`{.Agda} and `y`{.Agda} belongs to `Cv`{.Agda}.
<!--zh-->
**引理** (`atomClose-out`{.Agda}) 原子子句由一个外层标签 `k`{.Agda}、两个词项标签 `Nx`{.Agda} 与 `Ny`{.Agda}，以及两个界 `X`{.Agda} 与 `Y`{.Agda} 确定，第二个界在第一个界被约束之后读取。若该子句被满足，则对第一个界中的每个 `x`{.Agda} 和第二个界中的每个 `y`{.Agda}，元数为 `A`{.Agda}、标签为 `k`{.Agda} 的数码、两个词项码分别由 `Nx`{.Agda}、`Ny`{.Agda} 的标签数码与 `x`{.Agda}、`y`{.Agda} 构成的原子键属于 `Cv`{.Agda}。
<!--ja-->
**補題** (`atomClose-out`{.Agda}) 原子の節は、外側のタグ `k`{.Agda}、二つの項のタグ `Nx`{.Agda} と `Ny`{.Agda}、二つの上界 `X`{.Agda} と `Y`{.Agda} で定まる。二つ目の上界は、一つ目が束縛された後で読まれる。節が充足されるなら、一つ目の上界の任意の `x`{.Agda} と二つ目の上界の任意の `y`{.Agda} に対して、アリティ `A`{.Agda}、`k`{.Agda} のタグの数項、`Nx`{.Agda} と `Ny`{.Agda} のタグの数項と `x`{.Agda}、`y`{.Agda} から作る二つの項の符号からなる原子の鍵が、`Cv`{.Agda} に属する。
<!--/-->

```agda
  atomClose-out : (k Nx Ny : Fin 10) (X : Fin (4 + m)) (Y : Fin (5 + m))
                → ⟨ δ ⊨̃ Cl.atomClose k Nx Ny X Y ⟩♯
                → (x y : S) → x .fst ∈ᵗ (lookup X δ) .fst → y .fst ∈ᵗ (lookup Y (x ∷ δ)) .fst
                → pr A (pr (# (toℕ k)) (pr (pr (# (toℕ Nx)) (x .fst)) (pr (# (toℕ Ny)) (y .fst)))) ∈ᵗ Cv
  atomClose-out k Nx Ny X Y h x y x∈ y∈ =
```

<!--en-->
**Proof** The template reading `atomKey-out`{.Agda}, applied to the clause at `x`{.Agda} and `y`{.Agda}, gives the membership of the key spelled with the values at the tag positions. The tag facts `tg k`{.Agda}, `tg Nx`{.Agda} and `tg Ny`{.Agda} rename those values to the numerals, and the membership is transported along the resulting equation.
<!--zh-->
**证明** 把模板读取 `atomKey-out`{.Agda} 作用于该子句在 `x`{.Agda} 与 `y`{.Agda} 处的取值，得到用标签位置处的值拼出的键的成员关系。标签事实 `tg k`{.Agda}、`tg Nx`{.Agda} 与 `tg Ny`{.Agda} 把这些值改名成数码，成员关系再沿所得等式传输。
<!--ja-->
**証明** テンプレートの読解 `atomKey-out`{.Agda} を、節の `x`{.Agda} と `y`{.Agda} での値に適用すると、タグの位置にある値で綴られた鍵の所属が得られる。タグの事実 `tg k`{.Agda}、`tg Nx`{.Agda}、`tg Ny`{.Agda} がそれらの値を数項に改名し、所属は得られた等式に沿って輸送される。
<!--/-->

```agda
    subst (λ u → u ∈ᵗ Cv)
      (cong (pr A) (cong₂ pr (tg k) (cong₂ pr (cong (λ a → pr a (x .fst)) (tg Nx)) (cong (λ a → pr a (y .fst)) (tg Ny)))))
      (atomKey-out (sh 6 C) i3 (sh 6 (N k)) (sh 6 (N Nx)) i1 (sh 6 (N Ny)) i0 (y ∷ x ∷ δ) (h x x∈ y y∈))
```

<!--en-->
**Lemma** (`atomClose-in`{.Agda}) Conversely, the closure property that all these keys belong to `Cv`{.Agda} gives the satisfaction of the atomic clause.
<!--zh-->
**引理** (`atomClose-in`{.Agda}) 反过来，「所有这些键都属于 `Cv`{.Agda}」这一封闭性质给出原子子句的满足关系。
<!--ja-->
**補題** (`atomClose-in`{.Agda}) 逆に、これらの鍵がすべて `Cv`{.Agda} に属するという閉性の性質は、原子の節の充足を与える。
<!--/-->

```agda
  atomClose-in : (k Nx Ny : Fin 10) (X : Fin (4 + m)) (Y : Fin (5 + m))
               → ((x y : S) → x .fst ∈ᵗ (lookup X δ) .fst → y .fst ∈ᵗ (lookup Y (x ∷ δ)) .fst
                  → pr A (pr (# (toℕ k)) (pr (pr (# (toℕ Nx)) (x .fst)) (pr (# (toℕ Ny)) (y .fst)))) ∈ᵗ Cv)
               → ⟨ δ ⊨̃ Cl.atomClose k Nx Ny X Y ⟩♯
  atomClose-in k Nx Ny X Y g x x∈ y y∈ =
```

<!--en-->
**Proof** The clause is a function of `x`{.Agda}, `x∈`{.Agda}, `y`{.Agda} and `y∈`{.Agda}. For these arguments, `atomKey-in`{.Agda} builds the satisfaction from the membership of the key, which is the given property, transported along the renaming of the tags in the reverse direction.
<!--zh-->
**证明** 该子句是 `x`{.Agda}、`x∈`{.Agda}、`y`{.Agda}、`y∈`{.Agda} 的函数。对这些参数，`atomKey-in`{.Agda} 由键的成员关系构造满足关系；该成员关系是所给的性质，并沿标签改名的反向传输。
<!--ja-->
**証明** 節は `x`{.Agda}、`x∈`{.Agda}、`y`{.Agda}、`y∈`{.Agda} の関数である。これらの引数について、`atomKey-in`{.Agda} が鍵の所属から充足を作る。その所属は与えられた性質であり、タグの改名とは逆向きに輸送される。
<!--/-->

```agda
    atomKey-in (sh 6 C) i3 (sh 6 (N k)) (sh 6 (N Nx)) i1 (sh 6 (N Ny)) i0 (y ∷ x ∷ δ)
      (subst (λ u → u ∈ᵗ Cv)
        (sym (cong (pr A) (cong₂ pr (tg k) (cong₂ pr (cong (λ a → pr a (x .fst)) (tg Nx)) (cong (λ a → pr a (y .fst)) (tg Ny))))))
        (g x y x∈ y∈))
```

<!--en-->
**Lemma** (`binClose-out`{.Agda}) If the binary clause of a tag `k`{.Agda} is satisfied, then any two members `c₁`{.Agda} and `c₂`{.Agda} of `Cv`{.Agda} that are keys of the arity `A`{.Agda}, with codes `a`{.Agda} and `b`{.Agda}, give the binary key of the tag numeral of `k`{.Agda} and the payload of `a`{.Agda} with `b`{.Agda} in `Cv`{.Agda}.
<!--zh-->
**引理** (`binClose-out`{.Agda}) 若标签 `k`{.Agda} 的二元子句被满足，则 `Cv`{.Agda} 的任意两个成员 `c₁`{.Agda} 与 `c₂`{.Agda}，只要它们是元数为 `A`{.Agda}、码分别为 `a`{.Agda} 与 `b`{.Agda} 的键，那么以 `k`{.Agda} 的标签数码和 `a`{.Agda}、`b`{.Agda} 的有序对为载荷的二元键就属于 `Cv`{.Agda}。
<!--ja-->
**補題** (`binClose-out`{.Agda}) タグ `k`{.Agda} の二項の節が充足されるなら、`Cv`{.Agda} の任意の二つの要素 `c₁`{.Agda} と `c₂`{.Agda} が、アリティ `A`{.Agda}、符号 `a`{.Agda} と `b`{.Agda} の鍵であるとき、`k`{.Agda} のタグの数項と `a`{.Agda}、`b`{.Agda} の順序対をペイロードとする二項の鍵は `Cv`{.Agda} に属する。
<!--/-->

```agda
  binClose-out : (k : Fin 10) → ⟨ δ ⊨̃ Cl.binClose k ⟩♯
               → (c₁ c₂ a b : S) → c₁ .fst ∈ᵗ Cv → c₂ .fst ∈ᵗ Cv
               → c₁ .fst ≡ pr A (a .fst) → c₂ .fst ≡ pr A (b .fst)
               → pr A (pr (# (toℕ k)) (pr (a .fst) (b .fst))) ∈ᵗ Cv
  binClose-out k h c₁ c₂ a b c₁∈ c₂∈ e₁ e₂ =
```

<!--en-->
**Proof** The clause is two universal quantifiers over members of `Cv`{.Agda}, each followed by the splitting of the member into the arity and a code. We apply it to `c₁`{.Agda} and its membership, hand over the splitting with `useSnd`{.Agda}, and do the same for `c₂`{.Agda}. The result is the satisfaction of `binKey`{.Agda} in the environment `δ10`{.Agda}, which `binKey-out`{.Agda} reads as a membership. The tag fact `tg k`{.Agda} renames the tag.
<!--zh-->
**证明** 该子句是对 `Cv`{.Agda} 成员的两层全称量化，每层之后都把成员拆成元数与一个码。我们把它作用于 `c₁`{.Agda} 及其成员关系，用 `useSnd`{.Agda} 交出这一拆分，再对 `c₂`{.Agda} 同样处理。结果是 `binKey`{.Agda} 在环境 `δ10`{.Agda} 中的满足关系，由 `binKey-out`{.Agda} 读成成员关系。标签事实 `tg k`{.Agda} 为标签改名。
<!--ja-->
**証明** 節は `Cv`{.Agda} の要素についての二重の全称量化であり、それぞれの後で要素をアリティと符号に分ける。これを `c₁`{.Agda} とその所属に適用し、`useSnd`{.Agda} でその分解を渡し、`c₂`{.Agda} についても同じことを行う。結果は環境 `δ10`{.Agda} での `binKey`{.Agda} の充足であり、`binKey-out`{.Agda} がそれを所属として読む。タグの事実 `tg k`{.Agda} がタグを改名する。
<!--/-->

```agda
    subst (λ u → u ∈ᵗ Cv) (cong (pr A) (cong (λ v → pr v (pr (a .fst) (b .fst))) (tg k)))
      (binKey-out (sh 10 C) i7 (sh 10 (N k)) i3 i0 δ10
        (useSnd i0 δ8 arS b e₂ (binKey (sh 10 C) i7 (sh 10 (N k)) i3 i0) i5 refl
          (useSnd i0 (c₁ ∷ δ) arS a e₁ inner i2 refl (h c₁ c₁∈) c₂ c₂∈)))
    where
```

<!--en-->
The formula `inner`{.Agda} is the clause after the first member has been fixed. The environment `δ7`{.Agda} adds the code `a`{.Agda}, the container that holds the arity and `a`{.Agda}, and the member `c₁`{.Agda}.
<!--zh-->
公式 `inner`{.Agda} 是第一个成员被固定之后的子句。环境 `δ7`{.Agda} 加入了码 `a`{.Agda}、容纳元数与 `a`{.Agda} 的容器，以及成员 `c₁`{.Agda}。
<!--ja-->
論理式 `inner`{.Agda} は、一つ目の要素を固定した後の節である。環境 `δ7`{.Agda} は、符号 `a`{.Agda}、アリティと `a`{.Agda} を保持する容器、要素 `c₁`{.Agda} を加える。
<!--/-->

```agda
    inner : Formula S (7 + m)
    inner = ∀̇∈ (var (sh 7 C)) (sndAll i0 i5 (binKey (sh 10 C) i7 (sh 10 (N k)) i3 i0))
    δ7 : Vec S (7 + m)
    δ7 = a ∷ container c₁ arS a e₁ .fst ∷ c₁ ∷ δ
    δ8 : Vec S (8 + m)
```

<!--en-->
The environments `δ8`{.Agda} and `δ10`{.Agda} add the second member `c₂`{.Agda}, then its code `b`{.Agda} and its container.
<!--zh-->
环境 `δ8`{.Agda} 与 `δ10`{.Agda} 依次加入第二个成员 `c₂`{.Agda}，再加入它的码 `b`{.Agda} 与它的容器。
<!--ja-->
環境 `δ8`{.Agda} と `δ10`{.Agda} は、二つ目の要素 `c₂`{.Agda}、続いてその符号 `b`{.Agda} とその容器を加える。
<!--/-->

```agda
    δ8 = c₂ ∷ δ7
    δ10 : Vec S (10 + m)
    δ10 = b ∷ container c₂ arS b e₂ .fst ∷ δ8
```

<!--en-->
**Lemma** (`binClose-in`{.Agda}) Conversely, the closure property that two members of `Cv`{.Agda} that are keys of the arity `A`{.Agda} yield the binary key gives the satisfaction of the binary clause.
<!--zh-->
**引理** (`binClose-in`{.Agda}) 反过来，「`Cv`{.Agda} 中元数为 `A`{.Agda} 的两个键生成二元键」这一封闭性质，给出二元子句的满足关系。
<!--ja-->
**補題** (`binClose-in`{.Agda}) 逆に、`Cv`{.Agda} の二つの要素がアリティ `A`{.Agda} の鍵であるなら二項の鍵が得られるという閉性の性質は、二項の節の充足を与える。
<!--/-->

```agda
  binClose-in : (k : Fin 10)
              → ((c₁ c₂ a b : S) → c₁ .fst ∈ᵗ Cv → c₂ .fst ∈ᵗ Cv
                 → c₁ .fst ≡ pr A (a .fst) → c₂ .fst ≡ pr A (b .fst)
                 → pr A (pr (# (toℕ k)) (pr (a .fst) (b .fst))) ∈ᵗ Cv)
              → ⟨ δ ⊨̃ Cl.binClose k ⟩♯
```

<!--en-->
**Proof** The mathematical closure rule is the content of the clause, and the two universal quantifiers only make the chosen members explicit. We introduce them one after the other with `sndAll-in`{.Agda}, which supplies the code, its container and the equation, and at the innermost implication the rule gives the membership of the composite key. The tag fact renames its tag, and `binKey-in`{.Agda} turns it into the satisfaction.
<!--zh-->
**证明** 数学上的封闭规则就是这条子句的内容，两层全称量化只是把所选成员明确写出。我们用 `sndAll-in`{.Agda} 依次引入它们，它提供码、容器和等式；在最内层的蕴涵处，该规则给出复合键的成员关系。标签事实为它的标签改名，`binKey-in`{.Agda} 再把它变成满足关系。
<!--ja-->
**証明** 数学的な閉性の規則が節の内容であり、二つの全称量化は選ばれた要素を明示するだけである。それらを `sndAll-in`{.Agda} で順に導入する。これは符号、その容器、等式を与える。最も内側の含意で、規則が合成した鍵の所属を与え、タグの事実がそのタグを改名し、`binKey-in`{.Agda} がそれを充足に変える。
<!--/-->

```agda
  binClose-in k g c₁ c₁∈ = sndAll-in i0 i2 (∀̇∈ (var (sh 7 C)) (sndAll i0 i5 (binKey (sh 10 C) i7 (sh 10 (N k)) i3 i0))) (c₁ ∷ δ) (λ a s s∈ a∈ e₁ c₂ c₂∈ →
    sndAll-in i0 i5 (binKey (sh 10 C) i7 (sh 10 (N k)) i3 i0) (c₂ ∷ a ∷ s ∷ c₁ ∷ δ) (λ b s' s'∈ b∈ e₂ →
      binKey-in (sh 10 C) i7 (sh 10 (N k)) i3 i0 (b ∷ s' ∷ c₂ ∷ a ∷ s ∷ c₁ ∷ δ)
        (subst (λ u → u ∈ᵗ Cv) (sym (cong (pr A) (cong (λ v → pr v (pr (a .fst) (b .fst))) (tg k))))
          (g c₁ c₂ a b c₁∈ c₂∈ e₁ e₂))))
```

<!--en-->
**Lemma** (`conClose-out`{.Agda}) The falsity clause has no subordinate code to inspect. If it is satisfied, the key of the arity `A`{.Agda}, the tag numeral of `k`{.Agda} and the payload zero belongs to `Cv`{.Agda}. This is `unKey-out`{.Agda}, with the tag facts `tg k`{.Agda} and `tg f0`{.Agda} renaming the tag and the payload.
<!--zh-->
**引理** (`conClose-out`{.Agda}) 对「假」而言，子句没有需要检查的从属码。若它被满足，则元数为 `A`{.Agda}、标签为 `k`{.Agda} 的数码、载荷为零的键属于 `Cv`{.Agda}。这就是 `unKey-out`{.Agda}，其中标签事实 `tg k`{.Agda} 与 `tg f0`{.Agda} 为标签和载荷改名。
<!--ja-->
**補題** (`conClose-out`{.Agda}) 偽の節には調べるべき従属する符号がない。それが充足されるなら、アリティ `A`{.Agda}、`k`{.Agda} のタグの数項、ペイロード零の鍵が `Cv`{.Agda} に属する。これは `unKey-out`{.Agda} であり、タグの事実 `tg k`{.Agda} と `tg f0`{.Agda} がタグとペイロードを改名する。
<!--/-->

```agda
  conClose-out : (k : Fin 10) → ⟨ δ ⊨̃ Cl.conClose k ⟩♯ → pr A (pr (# (toℕ k)) (# 0)) ∈ᵗ Cv
  conClose-out k h =
    subst (λ u → u ∈ᵗ Cv) (cong (pr A) (cong₂ pr (tg k) (tg f0)))
      (unKey-out (sh 4 C) i1 (sh 4 (N k)) (sh 4 (N f0)) δ h)
```

<!--en-->
**Lemma** (`conClose-in`{.Agda}) Conversely, the membership of that key gives the satisfaction of the falsity clause, by `unKey-in`{.Agda} after transporting along the reverse renaming. There is no premise about subkeys, since the zero payload determines the key.
<!--zh-->
**引理** (`conClose-in`{.Agda}) 反过来，该键的成员关系给出「假」子句的满足关系：先沿反向改名传输，再用 `unKey-in`{.Agda}。这里没有关于子键的前提，因为零载荷已经决定了这个键。
<!--ja-->
**補題** (`conClose-in`{.Agda}) 逆に、その鍵の所属は偽の節の充足を与える。逆向きの改名に沿って輸送した後、`unKey-in`{.Agda} を用いる。部分鍵についての前提はない。零のペイロードが鍵を定めるからである。
<!--/-->

```agda
  conClose-in : (k : Fin 10) → pr A (pr (# (toℕ k)) (# 0)) ∈ᵗ Cv → ⟨ δ ⊨̃ Cl.conClose k ⟩♯
  conClose-in k h =
    unKey-in (sh 4 C) i1 (sh 4 (N k)) (sh 4 (N f0)) δ
      (subst (λ u → u ∈ᵗ Cv) (sym (cong (pr A) (cong₂ pr (tg k) (tg f0)))) h)
```

<!--en-->
**Lemma** (`quClose-out`{.Agda}) The unbounded quantifier clause goes from a body to the quantifier. If it is satisfied, then for every member `c₁`{.Agda} of `Cv`{.Agda} that is a key `(ar₊ , a)`{.Agda} whose arity `ar₊`{.Agda} is the successor of `A`{.Agda}, the quantifier key of the arity `A`{.Agda}, the tag numeral of `k`{.Agda} and the payload `a`{.Agda} belongs to `Cv`{.Agda}.
<!--zh-->
**引理** (`quClose-out`{.Agda}) 无界量词子句从主体走向量词。若它被满足，则对 `Cv`{.Agda} 的每个成员 `c₁`{.Agda}，只要它是键 `(ar₊ , a)`{.Agda} 且元数 `ar₊`{.Agda} 是 `A`{.Agda} 的后继，那么元数为 `A`{.Agda}、标签为 `k`{.Agda} 的数码、载荷为 `a`{.Agda} 的量词键就属于 `Cv`{.Agda}。
<!--ja-->
**補題** (`quClose-out`{.Agda}) 非有界量化子の節は、本体から量化子へ進む。それが充足されるなら、`Cv`{.Agda} の各要素 `c₁`{.Agda} が鍵 `(ar₊ , a)`{.Agda} であり、そのアリティ `ar₊`{.Agda} が `A`{.Agda} の後者であるとき、アリティ `A`{.Agda}、`k`{.Agda} のタグの数項、ペイロード `a`{.Agda} の量化子の鍵が `Cv`{.Agda} に属する。
<!--/-->

```agda
  quClose-out : (k : Fin 10) → ⟨ δ ⊨̃ Cl.quClose k ⟩♯
              → (c₁ ar₊ a : S) → c₁ .fst ∈ᵗ Cv → c₁ .fst ≡ pr (ar₊ .fst) (a .fst) → ar₊ .fst ≡ sucV A
              → pr A (pr (# (toℕ k)) (a .fst)) ∈ᵗ Cv
  quClose-out k h c₁ ar₊ a c₁∈ e₁ es =
    subst (λ u → u ∈ᵗ Cv) (cong (pr A) (cong (λ v → pr v (a .fst)) (tg k)))
```

<!--en-->
**Proof** The clause is applied to `c₁`{.Agda} and its splitting with `useBoth`{.Agda}, and then to the successor fact, which `suc-in`{.Agda} turns into a satisfaction. The key reading `unKey-out`{.Agda} gives the membership in the environment `δ8`{.Agda}, and the tag fact `tg k`{.Agda} renames the tag.
<!--zh-->
**证明** 用 `useBoth`{.Agda} 把子句作用于 `c₁`{.Agda} 及其拆分，再作用于后继事实，后者由 `suc-in`{.Agda} 变成满足关系。键的读取 `unKey-out`{.Agda} 在环境 `δ8`{.Agda} 中给出成员关系，标签事实 `tg k`{.Agda} 为标签改名。
<!--ja-->
**証明** 節を `useBoth`{.Agda} で `c₁`{.Agda} とその分解に適用し、続いて後者の事実に適用する。後者の事実は `suc-in`{.Agda} が充足に変える。鍵の読解 `unKey-out`{.Agda} が環境 `δ8`{.Agda} での所属を与え、タグの事実 `tg k`{.Agda} がタグを改名する。
<!--/-->

```agda
      (unKey-out (sh 8 C) i5 (sh 8 (N k)) i0 δ8
        (useBoth i0 (c₁ ∷ δ) ar₊ a e₁ (sucAtL i5 i1 ⇒̇ unKey (sh 8 C) i5 (sh 8 (N k)) i0) (h c₁ c₁∈)
          (suc-in i5 i1 δ8 es)))
    where
    δ8 : Vec S (8 + m)
```

<!--en-->
The environment `δ8`{.Agda} packages the code `a`{.Agda}, the arity `ar₊`{.Agda}, their container and the member `c₁`{.Agda} in the order in which the formula reads them.
<!--zh-->
环境 `δ8`{.Agda} 按公式读取的顺序，打包了码 `a`{.Agda}、元数 `ar₊`{.Agda}、二者的容器以及成员 `c₁`{.Agda}。
<!--ja-->
環境 `δ8`{.Agda} は、符号 `a`{.Agda}、アリティ `ar₊`{.Agda}、その二つの容器、要素 `c₁`{.Agda} を、論理式が読む順にまとめる。
<!--/-->

```agda
    δ8 = a ∷ ar₊ ∷ container c₁ ar₊ a e₁ .fst ∷ c₁ ∷ δ
```

<!--en-->
**Lemma** (`quClose-in`{.Agda}) Conversely, the closure property that a body key of the successor arity yields the quantifier key gives the satisfaction of the unbounded quantifier clause.
<!--zh-->
**引理** (`quClose-in`{.Agda}) 反过来，「后继元数处的主体键生成量词键」这一封闭性质，给出无界量词子句的满足关系。
<!--ja-->
**補題** (`quClose-in`{.Agda}) 逆に、後者のアリティの本体の鍵から量化子の鍵が得られるという閉性の性質は、非有界量化子の節の充足を与える。
<!--/-->

```agda
  quClose-in : (k : Fin 10)
             → ((c₁ ar₊ a : S) → c₁ .fst ∈ᵗ Cv → c₁ .fst ≡ pr (ar₊ .fst) (a .fst) → ar₊ .fst ≡ sucV A
                → pr A (pr (# (toℕ k)) (a .fst)) ∈ᵗ Cv)
             → ⟨ δ ⊨̃ Cl.quClose k ⟩♯
  quClose-in k g c₁ c₁∈ = bothAll-in i0 (sucAtL i5 i1 ⇒̇ unKey (sh 8 C) i5 (sh 8 (N k)) i0) (c₁ ∷ δ) (λ ar₊ a s s∈ ar₊∈ a∈ e₁ hs →
```

<!--en-->
**Proof** We introduce the member, its splitting and the successor hypothesis with `bothAll-in`{.Agda}. Then the closure property is applied, with the successor hypothesis read back by `suc-out`{.Agda}, and the tag renaming and `unKey-in`{.Agda} give the satisfaction.
<!--zh-->
**证明** 我们用 `bothAll-in`{.Agda} 引入成员、它的拆分以及后继假设。然后应用该封闭性质，其中的后继假设由 `suc-out`{.Agda} 读回；标签改名与 `unKey-in`{.Agda} 给出满足关系。
<!--ja-->
**証明** `bothAll-in`{.Agda} で要素、その分解、後者の仮定を導入する。続いて閉性の性質を適用する。後者の仮定は `suc-out`{.Agda} で読み戻され、タグの改名と `unKey-in`{.Agda} が充足を与える。
<!--/-->

```agda
    unKey-in (sh 8 C) i5 (sh 8 (N k)) i0 (a ∷ ar₊ ∷ s ∷ c₁ ∷ δ)
      (subst (λ u → u ∈ᵗ Cv) (sym (cong (pr A) (cong (λ v → pr v (a .fst)) (tg k))))
        (g c₁ ar₊ a c₁∈ e₁ (suc-out i5 i1 (a ∷ ar₊ ∷ s ∷ c₁ ∷ δ) hs))))
```

<!--en-->
**Lemma** (`bqClose-out`{.Agda}) The bounded quantifier clause has one further premise. Besides a body key of the successor arity, it ranges over the members `x`{.Agda} of a bound `X`{.Agda}, which is read in the environment extended by the body code, the successor arity, their container and the member `c₁`{.Agda}. If the clause is satisfied, the bounded key of the arity `A`{.Agda}, the tag numeral of `k`{.Agda}, the term code of `x`{.Agda} under the tag numeral of `Nx`{.Agda}, and the body code belongs to `Cv`{.Agda}.
<!--zh-->
**引理** (`bqClose-out`{.Agda}) 有界量词子句多一个前提。除了后继元数处的主体键之外，它还遍历界 `X`{.Agda} 的成员 `x`{.Agda}，这个界在以主体的码、后继元数、二者的容器以及成员 `c₁`{.Agda} 扩张的环境中读取。若该子句被满足，则由元数 `A`{.Agda}、`k`{.Agda} 的标签数码、`Nx`{.Agda} 的标签数码下 `x`{.Agda} 的词项码以及主体的码构成的有界键属于 `Cv`{.Agda}。
<!--ja-->
**補題** (`bqClose-out`{.Agda}) 有界量化子の節には前提がもう一つある。後者のアリティの本体の鍵に加えて、上界 `X`{.Agda} の要素 `x`{.Agda} を動く。この上界は、本体の符号、後者のアリティ、それらの容器、要素 `c₁`{.Agda} で拡張した環境で読まれる。節が充足されるなら、アリティ `A`{.Agda}、`k`{.Agda} のタグの数項、`Nx`{.Agda} のタグの数項の下での `x`{.Agda} の項の符号、本体の符号からなる有界の鍵が `Cv`{.Agda} に属する。
<!--/-->

```agda
  bqClose-out : (k Nx : Fin 10) (X : Fin (8 + m)) → ⟨ δ ⊨̃ Cl.bqClose k Nx X ⟩♯
              → (c₁ ar₊ a : S) → c₁ .fst ∈ᵗ Cv → (e₁ : c₁ .fst ≡ pr (ar₊ .fst) (a .fst)) → ar₊ .fst ≡ sucV A
              → (x : S) → x .fst ∈ᵗ (lookup X (a ∷ ar₊ ∷ container c₁ ar₊ a e₁ .fst ∷ c₁ ∷ δ)) .fst
              → pr A (pr (# (toℕ k)) (pr (pr (# (toℕ Nx)) (x .fst)) (a .fst))) ∈ᵗ Cv
  bqClose-out k Nx X h c₁ ar₊ a c₁∈ e₁ es x x∈ =
```

<!--en-->
**Proof** The clause is applied to `c₁`{.Agda}, its splitting and the successor hypothesis, as in the unbounded case, and then to the member `x`{.Agda} of the bound. The template reading `bndKey-out`{.Agda} gives the membership of the key spelled with the tag positions, and the two tag facts, one for the quantifier and one for the term, rename the nested pair to the shape named in the conclusion.
<!--zh-->
**证明** 与无界情形一样，把子句作用于 `c₁`{.Agda}、它的拆分和后继假设，再作用于界中的成员 `x`{.Agda}。模板读取 `bndKey-out`{.Agda} 给出用标签位置拼出的键的成员关系，两个标签事实，一个针对量词，一个针对词项，把嵌套有序对改名成结论所写的形状。
<!--ja-->
**証明** 非有界の場合と同じく、節を `c₁`{.Agda}、その分解、後者の仮定に適用し、続いて上界の要素 `x`{.Agda} に適用する。テンプレートの読解 `bndKey-out`{.Agda} がタグの位置で綴られた鍵の所属を与え、二つのタグの事実、すなわち量化子のものと項のものが、入れ子の順序対を結論に書かれた形に改名する。
<!--/-->

```agda
    subst (λ u → u ∈ᵗ Cv)
      (cong (pr A) (cong₂ pr (tg k) (cong (λ v → pr v (a .fst)) (cong (λ v → pr v (x .fst)) (tg Nx)))))
      (bndKey-out (sh 9 C) i6 (sh 9 (N k)) (sh 9 (N Nx)) i0 i1 (x ∷ δ8)
        (useBoth i0 (c₁ ∷ δ) ar₊ a e₁ (sucAtL i5 i1 ⇒̇ ∀̇∈ (var X) (bndKey (sh 9 C) i6 (sh 9 (N k)) (sh 9 (N Nx)) i0 i1))
          (h c₁ c₁∈) (suc-in i5 i1 δ8 es) x x∈))
```

<!--en-->
The environment `δ8`{.Agda} is the one of the unbounded case, and the bound is read in it.
<!--zh-->
环境 `δ8`{.Agda} 与无界情形相同，界就在其中读取。
<!--ja-->
環境 `δ8`{.Agda} は非有界の場合と同じで、上界はその中で読まれる。
<!--/-->

```agda
    where
    δ8 : Vec S (8 + m)
    δ8 = a ∷ ar₊ ∷ container c₁ ar₊ a e₁ .fst ∷ c₁ ∷ δ
```

<!--en-->
**Lemma** (`bqClose-in`{.Agda}) Conversely, the closure property for the bounded quantifier, quantified over an arbitrary container `s`{.Agda} of the extended environment, gives the satisfaction of the bounded quantifier clause. The container is arbitrary because the bound is evaluated in that environment.
<!--zh-->
**引理** (`bqClose-in`{.Agda}) 反过来，有界量词的封闭性质对扩张环境中任意的容器 `s`{.Agda} 成立，给出有界量词子句的满足关系。容器是任意的，因为界就在该环境中求值。
<!--ja-->
**補題** (`bqClose-in`{.Agda}) 逆に、有界量化子の閉性の性質が拡張された環境の任意の容器 `s`{.Agda} について成り立つなら、有界量化子の節の充足が得られる。上界がその環境で評価されるので、容器は任意である。
<!--/-->

```agda
  bqClose-in : (k Nx : Fin 10) (X : Fin (8 + m))
             → ((c₁ ar₊ a s : S) → c₁ .fst ∈ᵗ Cv → c₁ .fst ≡ pr (ar₊ .fst) (a .fst) → ar₊ .fst ≡ sucV A
                → (x : S) → x .fst ∈ᵗ (lookup X (a ∷ ar₊ ∷ s ∷ c₁ ∷ δ)) .fst
                → pr A (pr (# (toℕ k)) (pr (pr (# (toℕ Nx)) (x .fst)) (a .fst))) ∈ᵗ Cv)
             → ⟨ δ ⊨̃ Cl.bqClose k Nx X ⟩♯
```

<!--en-->
**Proof** We introduce the member, its splitting, the successor hypothesis and the term `x`{.Agda} with `bothAll-in`{.Agda}, and then apply the closure property in the resulting environment. The two tag renamings turn its conclusion into the membership that `bndKey-in`{.Agda} needs.
<!--zh-->
**证明** 我们用 `bothAll-in`{.Agda} 引入成员、它的拆分、后继假设和词项 `x`{.Agda}，然后在所得环境中应用该封闭性质。两处标签改名把它的结论变成 `bndKey-in`{.Agda} 所需的成员关系。
<!--ja-->
**証明** `bothAll-in`{.Agda} で要素、その分解、後者の仮定、項 `x`{.Agda} を導入し、得られた環境で閉性の性質を適用する。二つのタグの改名が、その結論を `bndKey-in`{.Agda} が必要とする所属に変える。
<!--/-->

```agda
  bqClose-in k Nx X g c₁ c₁∈ = bothAll-in i0 (sucAtL i5 i1 ⇒̇ ∀̇∈ (var X) (bndKey (sh 9 C) i6 (sh 9 (N k)) (sh 9 (N Nx)) i0 i1)) (c₁ ∷ δ) (λ ar₊ a s s∈ ar₊∈ a∈ e₁ hs x x∈ →
    bndKey-in (sh 9 C) i6 (sh 9 (N k)) (sh 9 (N Nx)) i0 i1 (x ∷ a ∷ ar₊ ∷ s ∷ c₁ ∷ δ)
      (subst (λ u → u ∈ᵗ Cv)
        (sym (cong (pr A) (cong₂ pr (tg k) (cong (λ v → pr v (a .fst)) (cong (λ v → pr v (x .fst)) (tg Nx))))))
        (g c₁ ar₊ a s c₁∈ e₁ (suc-out i5 i1 (a ∷ ar₊ ∷ s ∷ c₁ ∷ δ) hs) x x∈)))
```
</div>
</details>

<!--en-->
## Soundness: decoding every member

A set that satisfies the shape clause is made of keys, but each key is described only by a sheaf existential: some arity, some tag, some payload that satisfies the condition of the tag. To obtain a formula, we want to hand the set to the decoding theorem of the set of all codes, which asks for a set that is closed under subcodes and well shaped over the alphabet. This section produces both properties from the shape clause. The closedness is read off the payload conditions. The shapedness requires explicit witnesses for the ten forms, which come from the conditions in the other direction.

### Payload conditions are null propositions

A sheaf existential can be eliminated only into a null proposition. The payload conditions will be eliminated into in several places, so we prove first that each of them is a null proposition and package it as a truth value. The argument is parametric in a working set `Wv`{.Agda} and a candidate domain `Cv`{.Agda}, with no relation between them yet.
<!--zh-->
## 可靠性：解码每个成员

满足形状子句的集合由键组成，但每个键仅由一个层化存在量化描述：存在某个元数、某个标签、某个满足该标签条件的载荷。要得到公式，我们想把这个集合交给全体码之集的解码定理，而该定理要求一个对子码封闭、且在字母表上良构的集合。本节从形状子句得出这两条性质。封闭性可以从载荷条件读出。良构性需要十种形式的显式见证，这些见证要从相反方向的条件得到。

### 载荷条件是零化命题

层化存在量化只能向零化命题消去。后面有好几处要向载荷条件消去，所以我们先证明每个载荷条件都是零化命题，并把它打包成真值。这里的论证对工作集 `Wv`{.Agda} 与候选定义域 `Cv`{.Agda} 是参数化的，二者之间暂时没有任何关系。
<!--ja-->
## 健全性：すべての要素を復号する

形の節を満たす集合は鍵からなるが、各鍵は層化存在量化でしか記述されていない。あるアリティ、あるタグ、そのタグの条件を満たすあるペイロードが存在する、というだけである。論理式を得るために、この集合をすべての符号の集合の復号定理に渡したい。その定理が要求するのは、部分符号について閉じていて、アルファベット上で整った集合である。本節は形の節からこの二つの性質を作る。閉じていることはペイロードの条件から読み取れる。整っていることには十通りの形の明示的な証人が必要で、それらは逆向きの条件から得られる。

### ペイロードの条件は零化命題である

層化存在量化は零化命題へしか除去できない。ペイロードの条件へ除去する場面が何度も出てくるので、まず各条件が零化命題であることを示し、それを真理値としてまとめる。議論は作業集合 `Wv`{.Agda} と候補の定義域 `Cv`{.Agda} について引数化されており、二つの間にはまだ何の関係もない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (Wv Cv : V♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The ambient conditions are those of `CodesSem`{.Agda} at these two sets.
<!--zh-->
外围条件是 `CodesSem`{.Agda} 在这两个集合处的条件。
<!--ja-->
外側の条件は、この二つの集合での `CodesSem`{.Agda} の条件である。
<!--/-->

```agda
  open CodesSem Wv Cv
```

<!--en-->
**Lemma** (`isPropPayN`{.Agda}) Every payload condition `PayN n ar r`{.Agda} is a proposition.

**Proof** We argue by cases on the tag number. The tags zero to three give sheaf existentials, which are propositions by `squash♯`{.Agda}.
<!--zh-->
**引理** (`isPropPayN`{.Agda}) 每个载荷条件 `PayN n ar r`{.Agda} 都是命题。

**证明** 对标签编号分情形论证。标签零到三给出层化存在量化，由 `squash♯`{.Agda} 它们是命题。
<!--ja-->
**補題** (`isPropPayN`{.Agda}) すべてのペイロードの条件 `PayN n ar r`{.Agda} は命題である。

**証明** タグの番号で場合分けする。タグ零から三は層化存在量化を与え、`squash♯`{.Agda} によりそれらは命題である。
<!--/-->

```agda
  isPropPayN : (n : ℕ) (ar r : V♯) → isProp (PayN n ar r)
  isPropPayN 0 ar r = squash♯
  isPropPayN 1 ar r = squash♯
  isPropPayN 2 ar r = squash♯
  isPropPayN 3 ar r = squash♯
```

<!--en-->
Tag four is again a sheaf existential. Tag five is an equation in `V♯`{.Agda}, a proposition because `V♯`{.Agda} is a set, by `trunc`{.Agda}. Tags six and seven are memberships, whose truth values are propositions by definition, and tag eight is a sheaf existential.
<!--zh-->
标签四同样是层化存在量化。标签五是 `V♯`{.Agda} 中的等式，因为 `V♯`{.Agda} 是集合，由 `trunc`{.Agda} 它是命题。标签六与七是成员关系，按定义其真值是命题；标签八是层化存在量化。
<!--ja-->
タグ四もまた層化存在量化である。タグ五は `V♯`{.Agda} の等式で、`V♯`{.Agda} が集合なので `trunc`{.Agda} により命題である。タグ六と七は所属で、その真理値は定義により命題であり、タグ八は層化存在量化である。
<!--/-->

```agda
  isPropPayN 4 ar r = squash♯
  isPropPayN 5 ar r = trunc r (# 0)
  isPropPayN 6 ar r = (pr (sucV ar) r ∈ Cv) .fst .snd
  isPropPayN 7 ar r = (pr (sucV ar) r ∈ Cv) .fst .snd
  isPropPayN 8 ar r = squash♯
```

<!--en-->
Tag nine is a sheaf existential. For a number above nine the condition is the empty type, which is a proposition. Thus `PayN`{.Agda} is proposition-valued at every natural number.
<!--zh-->
标签九是层化存在量化。对大于九的数，条件是空类型，它是命题。于是 `PayN`{.Agda} 在每个自然数处都取值于命题。
<!--ja-->
タグ九は層化存在量化である。九より大きい数では条件は空型で、これは命題である。こうして `PayN`{.Agda} はすべての自然数で命題の値をとる。
<!--/-->

```agda
  isPropPayN 9 ar r = squash♯
  isPropPayN (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) ar r = isProp⊥*
```

<!--en-->
**Lemma** (`nullPayN`{.Agda}) Every payload condition is a null proposition, with respect to the proof of propositionality above.

**Proof** Again by cases on the tag number. A sheaf existential is null by `null∥∥♯`{.Agda}, which settles the tags zero, one and two.
<!--zh-->
**引理** (`nullPayN`{.Agda}) 每个载荷条件相对于上面的命题性证明都是零化命题。

**证明** 同样对标签编号分情形。层化存在量化由 `null∥∥♯`{.Agda} 是零化的，这解决了标签零、一与二。
<!--ja-->
**補題** (`nullPayN`{.Agda}) すべてのペイロードの条件は、上の命題性の証明に関して零化命題である。

**証明** ここでもタグの番号で場合分けする。層化存在量化は `null∥∥♯`{.Agda} により零化的であり、これでタグ零、一、二が片づく。
<!--/-->

```agda
  nullPayN : (n : ℕ) (ar r : V♯) → isNull ℓ (PayN n ar r , isPropPayN n ar r)
  nullPayN 0 ar r = null∥∥♯ _
  nullPayN 1 ar r = null∥∥♯ _
  nullPayN 2 ar r = null∥∥♯ _
```

<!--en-->
The tags three and four are sheaf existentials, and so are null in the same way.
<!--zh-->
标签三与四是层化存在量化，因而同样是零化的。
<!--ja-->
タグ三と四は層化存在量化であり、同じ理由で零化的である。
<!--/-->

```agda
  nullPayN 3 ar r = null∥∥♯ _
  nullPayN 4 ar r = null∥∥♯ _
```

<!--en-->
Tag five is the equation of the payload with the numeral zero. An equation in `V♯`{.Agda} is null because `V♯`{.Agda} is closed under gluing along irrefutable propositions, and `sep`{.Agda} supplies the extension of a partial equation. Tags six and seven are memberships, which take values in null propositions by the definition of membership.
<!--zh-->
标签五是载荷等于数码零的等式。`V♯`{.Agda} 中的等式是零化的，因为 `V♯`{.Agda} 对沿不可反驳命题的粘合封闭，`sep`{.Agda} 提供部分等式的延拓。标签六与七是成员关系，按成员关系的定义，它们取值于零化命题。
<!--ja-->
タグ五は、ペイロードが数項の零に等しいという等式である。`V♯`{.Agda} の等式が零化的であるのは、`V♯`{.Agda} が反論不能な命題に沿った貼り合わせについて閉じていて、`sep`{.Agda} が部分的な等式の延長を与えるからである。タグ六と七は所属であり、所属の定義により零化命題に値をとる。
<!--/-->

```agda
  nullPayN 5 ar r = λ P d f → sep P d r (# 0) f
  nullPayN 6 ar r = (pr (sucV ar) r ∈ Cv) .snd
  nullPayN 7 ar r = (pr (sucV ar) r ∈ Cv) .snd
```

<!--en-->
Tags eight and nine are sheaf existentials. The empty type of the numbers above nine is null by `null⊥`{.Agda}.
<!--zh-->
标签八与九是层化存在量化。大于九的数所对应的空类型由 `null⊥`{.Agda} 是零化的。
<!--ja-->
タグ八と九は層化存在量化である。九より大きい数に対応する空型は `null⊥`{.Agda} により零化的である。
<!--/-->

```agda
  nullPayN 8 ar r = null∥∥♯ _
  nullPayN 9 ar r = null∥∥♯ _
  nullPayN (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) ar r = null⊥ ℓ
```

<!--en-->
**Definition** (`PayΩ`{.Agda}) The two lemmas package the payload condition as a truth value of `Ω♯⁺ ℓ`{.Agda}: the proposition together with the proof that it is null. This is the form that `recΩ`{.Agda} expects of its target.
<!--zh-->
**定义** (`PayΩ`{.Agda}) 这两条引理把载荷条件打包成 `Ω♯⁺ ℓ`{.Agda} 的一个真值：命题连同它是零化的证明。这正是 `recΩ`{.Agda} 对其目标所要求的形式。
<!--ja-->
**定義** (`PayΩ`{.Agda}) 二つの補題は、ペイロードの条件を `Ω♯⁺ ℓ`{.Agda} の真理値としてまとめる。命題と、それが零化的であることの証明の組である。これは `recΩ`{.Agda} が目標に求める形である。
<!--/-->

```agda
  PayΩ : ℕ → V♯ → V♯ → Ω♯⁺ ℓ
  PayΩ n ar r = (PayN n ar r , isPropPayN n ar r) , nullPayN n ar r
```

<!--en-->
**Lemma** (`keyAt`{.Agda}) A statement `Key ar p`{.Agda} records the tag and the payload only inside a sheaf existential, and the decomposition `p ≡ pr (# n) r`{.Agda} at hand may be a different one. Pair injectivity and numeral injectivity align them, and the condition for the tag `n`{.Agda} holds at the payload `r`{.Agda}.

**Proof** The goal `PayΩ n ar r`{.Agda} is a truth value, so `recΩ`{.Agda} eliminates the sheaf existential in the key. For the tag `k`{.Agda} and payload `r'`{.Agda} that it supplies, `pr-inj`{.Agda} splits the equation of the two decompositions into an equation of the tags and one of the payloads. The tag equation becomes an equation of numbers by `#-inj′`{.Agda}, and transporting the supplied condition along both equations gives the condition at `n`{.Agda} and `r`{.Agda}.
<!--zh-->
**引理** (`keyAt`{.Agda}) 断言 `Key ar p`{.Agda} 只在层化存在量化之内记录标签与载荷，而手头的分解 `p ≡ pr (# n) r`{.Agda} 可能是另一个。有序对的单射性与数码的单射性把它们对齐，于是标签 `n`{.Agda} 的条件在载荷 `r`{.Agda} 处成立。

**证明** 目标 `PayΩ n ar r`{.Agda} 是真值，所以用 `recΩ`{.Agda} 消去键中的层化存在量化。对它提供的标签 `k`{.Agda} 与载荷 `r'`{.Agda}，`pr-inj`{.Agda} 把两种分解的等式拆成标签的等式和载荷的等式。标签的等式由 `#-inj′`{.Agda} 变成数的等式，把所给的条件沿这两个等式传输，就得到 `n`{.Agda} 与 `r`{.Agda} 处的条件。
<!--ja-->
**補題** (`keyAt`{.Agda}) 主張 `Key ar p`{.Agda} はタグとペイロードを層化存在量化の中にだけ記録し、手元の分解 `p ≡ pr (# n) r`{.Agda} は別の分解かもしれない。順序対の単射性と数項の単射性がそれらを揃え、タグ `n`{.Agda} の条件がペイロード `r`{.Agda} で成り立つ。

**証明** 目標 `PayΩ n ar r`{.Agda} は真理値なので、`recΩ`{.Agda} が鍵の層化存在量化を除去する。与えられるタグ `k`{.Agda} とペイロード `r'`{.Agda} について、`pr-inj`{.Agda} が二つの分解の等式をタグの等式とペイロードの等式に分ける。タグの等式は `#-inj′`{.Agda} で数の等式になり、与えられた条件を両方の等式に沿って輸送すると、`n`{.Agda} と `r`{.Agda} での条件が得られる。
<!--/-->

```agda
  keyAt : (ar p : V♯) → Key ar p → (n : ℕ) (r : V♯) → p ≡ pr (# n) r → PayN n ar r
  keyAt ar p key n r e = recΩ (PayΩ n ar r)
    (λ { (k , r' , (e' , pay)) →
      let q = pr-inj (sym e ∙ e')
      in subst2 (λ j x → PayN j ar x) (sym (#-inj′ (q .fst))) (sym (q .snd)) pay })
```

<!--en-->
The key itself is the sheaf existential that is eliminated.
<!--zh-->
被消去的层化存在量化就是键本身。
<!--ja-->
除去される層化存在量化は、鍵そのものである。
<!--/-->

```agda
    key
```

</div>
</details>

<!--en-->
### Recovering term witnesses

The shape chapter writes term codes by `isTmAt`{.Agda}, which names the two term tags by the atoms [tagAtL](L.Coding.Expressions.html#tagAtL){.Agda} instead of by positions that hold them. Soundness must supply this form, so the term condition `IsTmV`{.Agda} has to be converted into it.

**Lemma** (`tmWit`{.Agda}) For positions `ti`{.Agda}, `Ni`{.Agda} and `Ai`{.Agda} of an environment, the statement `IsTmV`{.Agda} about the values at the code, the arity and the constants gives the satisfaction of `isTmAt ti Ni Ai`{.Agda}.

**Proof** The goal is a satisfaction, so `recΩ`{.Agda} eliminates the sheaf existential in `IsTmV`{.Agda}. In the constant case, we obtain the pair of the tag zero with `x`{.Agda} and the membership of `x`{.Agda} in the constants.
<!--zh-->
### 恢复词项见证

形状一章用 `isTmAt`{.Agda} 书写词项码，它用原子 [tagAtL](L.Coding.Expressions.html#tagAtL){.Agda} 给两个词项标签命名，而不是用保存标签的位置。可靠性必须提供这种形式，所以要把词项条件 `IsTmV`{.Agda} 转换成它。

**引理** (`tmWit`{.Agda}) 对环境的位置 `ti`{.Agda}、`Ni`{.Agda} 与 `Ai`{.Agda}，关于码、元数与常元处的值的断言 `IsTmV`{.Agda}，给出 `isTmAt ti Ni Ai`{.Agda} 的满足关系。

**证明** 目标是满足关系，所以用 `recΩ`{.Agda} 消去 `IsTmV`{.Agda} 中的层化存在量化。在常元情形，我们得到标签零与 `x`{.Agda} 的有序对，以及 `x`{.Agda} 属于常元的成员关系。
<!--ja-->
### 項の証人を取り戻す

形の章は項の符号を `isTmAt`{.Agda} で書く。これは二つの項のタグを、それを保持する位置ではなく原子 [tagAtL](L.Coding.Expressions.html#tagAtL){.Agda} で名指す。健全性はこの形を与えなければならないので、項の条件 `IsTmV`{.Agda} をそれに変換する必要がある。

**補題** (`tmWit`{.Agda}) 環境の位置 `ti`{.Agda}、`Ni`{.Agda}、`Ai`{.Agda} について、符号、アリティ、定数にある値についての主張 `IsTmV`{.Agda} は、`isTmAt ti Ni Ai`{.Agda} の充足を与える。

**証明** 目標は充足なので、`recΩ`{.Agda} が `IsTmV`{.Agda} の層化存在量化を除去する。定数の場合は、タグ零と `x`{.Agda} の順序対と、`x`{.Agda} が定数に属するという所属が得られる。
<!--/-->

```agda
tmWit : ∀ {j} (ti Ni Ai : Fin j) (env : Vec S j)
      → IsTmV ((lookup Ai env) .fst) ((lookup ti env) .fst) ((lookup Ni env) .fst)
      → ⟨ env ⊨̃ isTmAt ti Ni Ai ⟩♯
tmWit ti Ni Ai env = recΩ (env ⊨̃ isTmAt ti Ni Ai)
  (λ { (inl (x , (e , x∈))) →
```

<!--en-->
The element `x`{.Agda} is presented as an element of the set of constants by `down`{.Agda}. The adequacy `tagAtL-adequate`{.Agda} turns the pair equation into the satisfaction of the tag atom, and the membership supplies the other conjunct. Both are injected with `∣_∣♯`{.Agda} into the left disjunct. The variable case starts the same way, with an element `i`{.Agda} of the arity.
<!--zh-->
元素 `x`{.Agda} 由 `down`{.Agda} 呈现为常元集的元素。充分性定理 `tagAtL-adequate`{.Agda} 把有序对的等式变成标签原子的满足关系，成员关系则提供另一个合取项。二者都用 `∣_∣♯`{.Agda} 注入左析取项。变元情形的开头与此相同，只是取元数的一个元素 `i`{.Agda}。
<!--ja-->
要素 `x`{.Agda} は `down`{.Agda} により定数の集合の要素として提示される。妥当性定理 `tagAtL-adequate`{.Agda} が順序対の等式をタグの原子の充足に変え、所属がもう一つの連言項を与える。両方を `∣_∣♯`{.Agda} で左の選言項に注入する。変数の場合も同じように始まり、アリティの要素 `i`{.Agda} を取る。
<!--/-->

```agda
         ∣ inl ∣ down (lookup Ai env) x x∈
           , ( subst ⟨_⟩♯ (sym (tagAtL-adequate (suc ti) 0 zero (down (lookup Ai env) x x∈ ∷ env))) e
             , x∈ ) ∣♯ ∣♯
     ; (inr (i , (e , i∈))) →
         ∣ inr ∣ down (lookup Ni env) i i∈
```

<!--en-->
The variable case ends with the tag numeral one and the right disjunct, using the membership of `i`{.Agda} in the arity.
<!--zh-->
变元情形以标签数码一和右析取项结束，用到的是 `i`{.Agda} 属于元数的成员关系。
<!--ja-->
変数の場合は、タグの数項の一と右の選言項で終わり、`i`{.Agda} がアリティに属するという所属を用いる。
<!--/-->

```agda
           , ( subst ⟨_⟩♯ (sym (tagAtL-adequate (suc ti) 1 zero (down (lookup Ni env) i i∈ ∷ env))) e
             , i∈ ) ∣♯ ∣♯ })
```

<!--en-->
### The soundness theorem

We can now state soundness for a candidate domain. The module below fixes the positions of the candidate set `C`{.Agda}, the constants `w`{.Agda} and the tower `E`{.Agda}, an environment `γ`{.Agda} and the alphabet `W`{.Agda}. Its hypotheses say that the position `w`{.Agda} holds `W`{.Agda}, that the ten tag positions hold the numerals zero through nine, that every arity recorded in the tower is merely the numeral of a number, and that `C`{.Agda} satisfies the shape clause `shapeAt`{.Agda}. From them the module concludes that the candidate set is closed under subcodes (`closed`{.Agda}), and that every member of it is merely the key of a formula over the alphabet (`key-out`{.Agda}).

We write `Cv`{.Agda}, `CS`{.Agda} and `Wv`{.Agda} for the candidate set, its element of `S`{.Agda} and the set of constants. The module `SR`{.Agda} is the reading of the shape clause in `γ`{.Agda}.
<!--zh-->
### 可靠性定理

现在可以对候选定义域陈述可靠性。下面的模块固定候选集合 `C`{.Agda}、常元集 `w`{.Agda} 与塔 `E`{.Agda} 的位置，环境 `γ`{.Agda}，以及字母表 `W`{.Agda}。它的假设是：位置 `w`{.Agda} 保存的是 `W`{.Agda}；十个标签位置保存数码零到九；塔中记录的每个元数都仅仅是某个数的数码；`C`{.Agda} 满足形状子句 `shapeAt`{.Agda}。由此模块得出结论：候选集合对子码封闭 (`closed`{.Agda})，且它的每个成员都仅仅是该字母表上某条公式的键 (`key-out`{.Agda})。

我们用 `Cv`{.Agda}、`CS`{.Agda} 与 `Wv`{.Agda} 记候选集合、它作为 `S`{.Agda} 元素的形式，以及常元集。模块 `SR`{.Agda} 是形状子句在 `γ`{.Agda} 中的读取。
<!--ja-->
### 健全性定理

これで、候補の定義域について健全性を述べられる。次のモジュールは、候補の集合 `C`{.Agda}、定数 `w`{.Agda}、塔 `E`{.Agda} の位置、環境 `γ`{.Agda}、アルファベット `W`{.Agda} を固定する。仮定は、位置 `w`{.Agda} が `W`{.Agda} を保持すること、十個のタグの位置が数項の零から九を保持すること、塔に記録されたすべてのアリティが単にある数の数項であること、`C`{.Agda} が形の節 `shapeAt`{.Agda} を満たすことである。そこからモジュールは、候補の集合が部分符号について閉じていること (`closed`{.Agda})、その各要素が単にアルファベット上のある論理式の鍵であること (`key-out`{.Agda}) を結論する。

候補の集合、それを `S`{.Agda} の要素として見たもの、定数の集合を、それぞれ `Cv`{.Agda}、`CS`{.Agda}、`Wv`{.Agda} と書く。モジュール `SR`{.Agda} は、`γ`{.Agda} での形の節の読解である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module CodesSound {m : ℕ} (C w E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N)
  (arity : (n F : S) → pr (n .fst) (F .fst) ∈ᵗ (lookup E γ) .fst → ∥ Σ[ k ∶ ℕ ] (n .fst ≡ # k) ∥♯[ ℓ ])
  (hs : ⟨ γ ⊨̃ shapeAt C w E N ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup C γ) .fst
    CS = lookup C γ
    Wv = (lookup w γ) .fst
    module SR = ShapeRead C w E N γ tg
```

<!--en-->
The payload conditions are those of `CodesSem`{.Agda} at `Wv`{.Agda} and `Cv`{.Agda}.
<!--zh-->
载荷条件是 `CodesSem`{.Agda} 在 `Wv`{.Agda} 与 `Cv`{.Agda} 处的条件。
<!--ja-->
ペイロードの条件は、`Wv`{.Agda} と `Cv`{.Agda} での `CodesSem`{.Agda} の条件である。
<!--/-->

```agda
  open CodesSem Wv Cv
```

<!--en-->
For an element `c`{.Agda} of `S`{.Agda}, the environment `δ'`{.Agda} puts the candidate set and `c`{.Agda} in front of `γ`{.Agda}. This is the environment in which the closure and shape properties of the candidate set are stated for the decoding theorem.
<!--zh-->
对 `S`{.Agda} 的元素 `c`{.Agda}，环境 `δ'`{.Agda} 把候选集合和 `c`{.Agda} 放在 `γ`{.Agda} 之前。解码定理所需要的、关于候选集合的封闭性质与形状性质，就在这个环境中陈述。
<!--ja-->
`S`{.Agda} の要素 `c`{.Agda} に対して、環境 `δ'`{.Agda} は候補の集合と `c`{.Agda} を `γ`{.Agda} の前に置く。復号定理が必要とする、候補の集合の閉性の性質と形の性質は、この環境で述べられる。
<!--/-->

```agda
  private
    δ' : S → Vec S (2 + m)
    δ' c = CS ∷ c ∷ γ
```

<!--en-->
**Lemma** (`at`{.Agda}) If a member `c`{.Agda} of the candidate set is the key of an arity `ar`{.Agda}, a tag number `n`{.Agda} and a payload `r`{.Agda}, then the condition `PayN n ar r`{.Agda} holds.

**Proof** The goal is a truth value `PayΩ`{.Agda}, so `recΩ`{.Agda} eliminates the sheaf existential in `Shaped c`{.Agda}, which `shape-out`{.Agda} provides from the hypothesis. It supplies an arity `arₛ`{.Agda}, a payload `p`{.Agda}, and the equation of `c`{.Agda} with the pair of `arₛ`{.Agda} and `p`{.Agda}. Comparing the two decompositions of `c`{.Agda} by pair injectivity gives equations for the arity and the payload.
<!--zh-->
**引理** (`at`{.Agda}) 若候选集合的成员 `c`{.Agda} 是元数 `ar`{.Agda}、标签编号 `n`{.Agda}、载荷 `r`{.Agda} 的键，则条件 `PayN n ar r`{.Agda} 成立。

**证明** 目标是真值 `PayΩ`{.Agda}，所以用 `recΩ`{.Agda} 消去 `Shaped c`{.Agda} 中的层化存在量化，而它由 `shape-out`{.Agda} 从假设得出。它提供元数 `arₛ`{.Agda}、载荷 `p`{.Agda}，以及 `c`{.Agda} 等于 `arₛ`{.Agda} 与 `p`{.Agda} 之有序对的等式。用有序对的单射性比较 `c`{.Agda} 的两种分解，得到元数与载荷的等式。
<!--ja-->
**補題** (`at`{.Agda}) 候補の集合の要素 `c`{.Agda} がアリティ `ar`{.Agda}、タグの番号 `n`{.Agda}、ペイロード `r`{.Agda} の鍵であるなら、条件 `PayN n ar r`{.Agda} が成り立つ。

**証明** 目標は真理値 `PayΩ`{.Agda} なので、`recΩ`{.Agda} が `Shaped c`{.Agda} の層化存在量化を除去する。これは仮定から `shape-out`{.Agda} が与える。そこからアリティ `arₛ`{.Agda}、ペイロード `p`{.Agda}、`c`{.Agda} が `arₛ`{.Agda} と `p`{.Agda} の順序対に等しいという等式が得られる。順序対の単射性で `c`{.Agda} の二つの分解を比べると、アリティとペイロードの等式が得られる。
<!--/-->

```agda
    at : (c : S) → c .fst ∈ᵗ Cv → (n : ℕ) (ar r : V♯) → c .fst ≡ pr ar (pr (# n) r)
       → PayN n ar r
    at c c∈ n ar r e = recΩ (PayΩ Wv Cv n ar r)
      (λ { (arₛ , F , p , (q∈ , (ec , key))) →
        let q = pr-inj (sym ec ∙ e)
```

<!--en-->
The payload equation lets `keyAt`{.Agda} move the condition to the numbered decomposition. The arity equation is transported last, since the shape witness and the decomposition at hand may present the arity by different sets.
<!--zh-->
载荷的等式使 `keyAt`{.Agda} 能把条件移到带编号的分解上。元数的等式最后传输，因为形状见证与手头的分解可能用不同的集合呈现元数。
<!--ja-->
ペイロードの等式により、`keyAt`{.Agda} が条件を番号付きの分解へ移せる。アリティの等式は最後に輸送される。形の証人と手元の分解がアリティを別の集合で提示するかもしれないからである。
<!--/-->

```agda
        in subst (λ a → PayN n a r) (q .fst) (keyAt Wv Cv arₛ p key n r (q .snd)) })
      (SR.shape-out hs c c∈)
```

<!--en-->
**Lemma** (`binAt`{.Agda}) Let `k`{.Agda} be a tag whose condition is `BinP`{.Agda}, and let a member `c`{.Agda} of the candidate set be the key of an arity `ar`{.Agda}, the tag `k`{.Agda} and the payload pair of two codes `a`{.Agda} and `b`{.Agda}. Then the keys of `a`{.Agda} and of `b`{.Agda} at the same arity belong to the candidate set.

**Proof** We rewrite the condition obtained from `at`{.Agda} along the hypothesis on `PayN k`{.Agda}, so that it reads `BinP`{.Agda}. The goal is a conjunction of two memberships, which is a null proposition, so `recΩ`{.Agda} eliminates the sheaf existential in `BinP`{.Agda}.
<!--zh-->
**引理** (`binAt`{.Agda}) 设 `k`{.Agda} 是条件为 `BinP`{.Agda} 的标签，并设候选集合的成员 `c`{.Agda} 是元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷为两个码 `a`{.Agda} 与 `b`{.Agda} 之有序对的键。那么 `a`{.Agda} 与 `b`{.Agda} 在同一元数处的键都属于候选集合。

**证明** 我们把由 `at`{.Agda} 得到的条件沿关于 `PayN k`{.Agda} 的假设改写，使它读作 `BinP`{.Agda}。目标是两个成员关系的合取，是零化命题，所以用 `recΩ`{.Agda} 消去 `BinP`{.Agda} 中的层化存在量化。
<!--ja-->
**補題** (`binAt`{.Agda}) `k`{.Agda} を条件が `BinP`{.Agda} であるタグとし、候補の集合の要素 `c`{.Agda} が、アリティ `ar`{.Agda}、タグ `k`{.Agda}、二つの符号 `a`{.Agda} と `b`{.Agda} の順序対をペイロードとする鍵であるとする。このとき、`a`{.Agda} と `b`{.Agda} の同じアリティでの鍵は、ともに候補の集合に属する。

**証明** `at`{.Agda} から得た条件を `PayN k`{.Agda} についての仮定に沿って書き換え、`BinP`{.Agda} として読めるようにする。目標は二つの所属の連言で零化命題なので、`recΩ`{.Agda} が `BinP`{.Agda} の層化存在量化を除去する。
<!--/-->

```agda
    binAt : (k : ℕ) → PayN k ≡ BinP → (c ar a b : S) → c .fst ∈ᵗ Cv
          → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
          → (pr (ar .fst) (a .fst) ∈ᵗ Cv) × (pr (ar .fst) (b .fst) ∈ᵗ Cv)
    binAt k eq c ar a b c∈ e = recΩ ((pr (ar .fst) (a .fst) ∈ Cv) ∧̃ (pr (ar .fst) (b .fst) ∈ Cv))
      (λ { (a' , b' , (er , (ha , hb))) →
```

<!--en-->
The payloads that `BinP`{.Agda} supplies are compared with `a`{.Agda} and `b`{.Agda} by pair injectivity, and each membership is transported along the resulting equation.
<!--zh-->
`BinP`{.Agda} 提供的载荷，用有序对的单射性与 `a`{.Agda} 和 `b`{.Agda} 比较，每个成员关系再沿所得等式传输。
<!--ja-->
`BinP`{.Agda} が与えるペイロードは、順序対の単射性により `a`{.Agda} と `b`{.Agda} と比べられ、各所属は得られた等式に沿って輸送される。
<!--/-->

```agda
        let q = pr-inj er
        in subst (λ u → pr (ar .fst) u ∈ᵗ Cv) (sym (q .fst)) ha
         , subst (λ u → pr (ar .fst) u ∈ᵗ Cv) (sym (q .snd)) hb })
      (subst (λ P → P (ar .fst) (pr (a .fst) (b .fst))) eq (at c c∈ k (ar .fst) (pr (a .fst) (b .fst)) e))
```

<!--en-->
**Lemma** (`bqAt`{.Agda}) The bounded quantifiers need only the second component. Let `k`{.Agda} be a tag whose condition is `BqP`{.Agda}, and let a member `c`{.Agda} of the candidate set be the key of an arity `ar`{.Agda}, the tag `k`{.Agda} and the payload pair of two codes `a`{.Agda} and `b`{.Agda}. Then the key of `b`{.Agda} at the successor arity belongs to the candidate set.

**Proof** As before, the condition from `at`{.Agda} is rewritten to `BqP`{.Agda}, and `recΩ`{.Agda} eliminates its sheaf existential into the goal, which is a membership.
<!--zh-->
**引理** (`bqAt`{.Agda}) 有界量词只需要第二个分量。设 `k`{.Agda} 是条件为 `BqP`{.Agda} 的标签，并设候选集合的成员 `c`{.Agda} 是元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷为两个码 `a`{.Agda} 与 `b`{.Agda} 之有序对的键。那么 `b`{.Agda} 在后继元数处的键属于候选集合。

**证明** 与前面一样，把由 `at`{.Agda} 得到的条件改写成 `BqP`{.Agda}，再用 `recΩ`{.Agda} 把它的层化存在量化消去到目标中，目标是一个成员关系。
<!--ja-->
**補題** (`bqAt`{.Agda}) 有界量化子には第二成分だけが必要である。`k`{.Agda} を条件が `BqP`{.Agda} であるタグとし、候補の集合の要素 `c`{.Agda} が、アリティ `ar`{.Agda}、タグ `k`{.Agda}、二つの符号 `a`{.Agda} と `b`{.Agda} の順序対をペイロードとする鍵であるとする。このとき、`b`{.Agda} の後者のアリティでの鍵は候補の集合に属する。

**証明** 前と同じく、`at`{.Agda} から得た条件を `BqP`{.Agda} に書き換え、`recΩ`{.Agda} でその層化存在量化を、所属である目標へ除去する。
<!--/-->

```agda
    bqAt : (k : ℕ) → PayN k ≡ BqP → (c ar a b : S) → c .fst ∈ᵗ Cv
         → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
         → pr (sucV (ar .fst)) (b .fst) ∈ᵗ Cv
    bqAt k eq c ar a b c∈ e = recΩ (pr (sucV (ar .fst)) (b .fst) ∈ Cv)
      (λ { (t , a' , (er , (ht , ha))) →
```

<!--en-->
The body component of the payload is identified with `b`{.Agda} by pair injectivity, and the membership of its key at the successor arity is transported along that equation. The bounding term plays no further role.
<!--zh-->
载荷中的主体分量由有序对的单射性等同于 `b`{.Agda}，其后继元数处的键的成员关系沿该等式传输。界项不再起别的作用。
<!--ja-->
ペイロードの本体の成分は、順序対の単射性により `b`{.Agda} と同一視され、その後者のアリティでの鍵の所属はその等式に沿って輸送される。限定する項はこれ以上の役割をもたない。
<!--/-->

```agda
        subst (λ u → pr (sucV (ar .fst)) u ∈ᵗ Cv) (sym (pr-inj er .snd)) ha })
      (subst (λ P → P (ar .fst) (pr (a .fst) (b .fst))) eq (at c c∈ k (ar .fst) (pr (a .fst) (b .fst)) e))
```

<!--en-->
**Lemma** (`hcl`{.Agda}) For every `c`{.Agda} in `S`{.Agda}, the candidate set is closed under subcodes, in the environment `δ'`{.Agda} that places the candidate set at the position zero. This is the closure formula `closedAt`{.Agda} of its seven clauses, assembled from the lemmas that build a clause out of closure data and passed to `closedAt-in`{.Agda}.

**Proof** The three binary connectives, with the tags two, three and four, use `binSameClosed-in`{.Agda} with `binAt`{.Agda}.
<!--zh-->
**引理** (`hcl`{.Agda}) 对 `S`{.Agda} 的每个元素 `c`{.Agda}，候选集合在把它置于位置零的环境 `δ'`{.Agda} 中对子码封闭。这就是由七条子句组成的封闭公式 `closedAt`{.Agda}，它由「由封闭数据造出子句」的那几条引理装配而成，再交给 `closedAt-in`{.Agda}。

**证明** 三个二元联结词，标签为二、三、四，用 `binSameClosed-in`{.Agda} 配合 `binAt`{.Agda}。
<!--ja-->
**補題** (`hcl`{.Agda}) `S`{.Agda} の各要素 `c`{.Agda} について、候補の集合は、それを位置零に置く環境 `δ'`{.Agda} で部分符号について閉じている。これは七つの節からなる閉性の論理式 `closedAt`{.Agda} であり、閉性のデータから節を作る補題から組み立てられ、`closedAt-in`{.Agda} に渡される。

**証明** タグ二、三、四の三つの二項結合子は、`binAt`{.Agda} とともに `binSameClosed-in`{.Agda} を用いる。
<!--/-->

```agda
    hcl : (c : S) → ⟨ δ' c ⊨̃ closedAt zero ⟩♯
    hcl c = closedAt-in zero (δ' c)
      ( binSameClosed-in zero 2 (δ' c) (binAt 2 refl)
      , ( binSameClosed-in zero 3 (δ' c) (binAt 3 refl)
      , ( binSameClosed-in zero 4 (δ' c) (binAt 4 refl)
```

<!--en-->
The two unbounded quantifiers, with the tags six and seven, use `unSuccClosed-in`{.Agda}, and the payload condition is `at`{.Agda} itself. The two bounded quantifiers, with the tags eight and nine, use `binSuccClosed-in`{.Agda} with `bqAt`{.Agda}.
<!--zh-->
两个无界量词，标签为六与七，用 `unSuccClosed-in`{.Agda}，载荷条件就是 `at`{.Agda} 本身。两个有界量词，标签为八与九，用 `binSuccClosed-in`{.Agda} 配合 `bqAt`{.Agda}。
<!--ja-->
タグ六と七の二つの非有界量化子は `unSuccClosed-in`{.Agda} を用い、ペイロードの条件は `at`{.Agda} そのものである。タグ八と九の二つの有界量化子は、`bqAt`{.Agda} とともに `binSuccClosed-in`{.Agda} を用いる。
<!--/-->

```agda
      , ( unSuccClosed-in zero 6 (δ' c) (λ c' ar a c'∈ e → at c' c'∈ 6 (ar .fst) (a .fst) e)
      , ( unSuccClosed-in zero 7 (δ' c) (λ c' ar a c'∈ e → at c' c'∈ 7 (ar .fst) (a .fst) e)
      , ( binSuccClosed-in zero 8 (δ' c) (bqAt 8 refl)
      ,   binSuccClosed-in zero 9 (δ' c) (bqAt 9 refl) ))))))
```

<!--en-->
The decoding theorem also needs `shapedAt`{.Agda}, the variant of the shape clause in which the term tags are named by atoms. It is proved from shape witnesses `ShapeWit`{.Agda}, an explicit data type for each of the ten forms. From its shape data, we build such a witness for every member of the candidate set, and the witness merely exists.

**Lemma** (`wit`{.Agda}) For any `c`{.Agda} in `S`{.Agda}, which only fixes the environment, and any member `c'`{.Agda} of the candidate set, a shape witness of `c'`{.Agda} merely exists.

**Proof** The shape data of `c'`{.Agda} is a sheaf existential, and `bind♯`{.Agda} opens it, since the goal is again a sheaf existential. It gives an arity `ar`{.Agda}, a set `F`{.Agda}, the payload `p`{.Agda} and the equation `ec`{.Agda}. The key inside it is a sheaf existential, and `bind♯`{.Agda} opens it too, giving the tag `k`{.Agda}, the payload `r`{.Agda} and the condition `pay`{.Agda}.
<!--zh-->
解码定理还需要 `shapedAt`{.Agda}，即用原子来命名词项标签的形状子句的变体。它由形状见证 `ShapeWit`{.Agda} 证明，十种形式各有一个显式的数据类型。我们从形状数据出发，为候选集合的每个成员构造这样的见证，这个见证仅仅存在。

**引理** (`wit`{.Agda}) 对任意 `S`{.Agda} 的元素 `c`{.Agda} (它只用来确定环境) 和候选集合的任意成员 `c'`{.Agda}，`c'`{.Agda} 的形状见证仅仅存在。

**证明** `c'`{.Agda} 的形状数据是层化存在量化，目标仍是层化存在量化，所以用 `bind♯`{.Agda} 打开它。它给出元数 `ar`{.Agda}、集合 `F`{.Agda}、载荷 `p`{.Agda} 以及等式 `ec`{.Agda}。其中的键也是层化存在量化，`bind♯`{.Agda} 同样打开它，给出标签 `k`{.Agda}、载荷 `r`{.Agda} 与条件 `pay`{.Agda}。
<!--ja-->
復号定理は `shapedAt`{.Agda} も必要とする。これは項のタグを原子で名指す、形の節の変種である。その証明には形の証人 `ShapeWit`{.Agda} を用いる。これは十通りの形ごとの明示的なデータ型である。形のデータから、候補の集合の各要素についてそのような証人を作り、その証人は単に存在する。

**補題** (`wit`{.Agda}) 環境を定めるだけの `S`{.Agda} の任意の要素 `c`{.Agda} と候補の集合の任意の要素 `c'`{.Agda} について、`c'`{.Agda} の形の証人が単に存在する。

**証明** `c'`{.Agda} の形のデータは層化存在量化で、目標もまた層化存在量化なので、`bind♯`{.Agda} でそれを開く。アリティ `ar`{.Agda}、集合 `F`{.Agda}、ペイロード `p`{.Agda}、等式 `ec`{.Agda} が得られる。その中の鍵も層化存在量化で、`bind♯`{.Agda} がそれも開き、タグ `k`{.Agda}、ペイロード `r`{.Agda}、条件 `pay`{.Agda} が得られる。
<!--/-->

```agda
    wit : (c c' : S) → c' .fst ∈ᵗ Cv → ∥ ShapeWit (sh 2 w) (δ' c) c' ∥♯[ ℓ ]
    wit c c' c'∈ = bind♯ (SR.shape-out hs c' c'∈)
      (λ { (ar , F , p , (q∈ , (ec , key))) → bind♯ key
        (λ { (k , r , (e' , pay)) →
          let qS = down (lookup E γ) (pr ar F) q∈
```

<!--en-->
The recovered data are presented inside the sets of the model. The tower entry `qS`{.Agda} gives the arity as the element `arS`{.Agda}, the payload `p`{.Agda} gives its component `pS`{.Agda} of `c'`{.Agda}, and `pS`{.Agda} gives the inner payload `rS`{.Agda}. The equation `ek`{.Agda} composes the equations of the two decompositions into the key equation of `c'`{.Agda}.
<!--zh-->
恢复出的数据在模型的集合之内呈现。塔的条目 `qS`{.Agda} 把元数给成元素 `arS`{.Agda}，载荷 `p`{.Agda} 给出 `c'`{.Agda} 的分量 `pS`{.Agda}，`pS`{.Agda} 又给出内层载荷 `rS`{.Agda}。等式 `ek`{.Agda} 把两层分解的等式复合成 `c'`{.Agda} 的键等式。
<!--ja-->
取り戻したデータは、モデルの集合の中で提示される。塔の項目 `qS`{.Agda} はアリティを要素 `arS`{.Agda} として与え、ペイロード `p`{.Agda} は `c'`{.Agda} の成分 `pS`{.Agda} を与え、`pS`{.Agda} は内側のペイロード `rS`{.Agda} を与える。等式 `ek`{.Agda} は二段の分解の等式を合成して、`c'`{.Agda} の鍵の等式にする。
<!--/-->

```agda
              arS = fstS qS ar F refl
              pS = sndS c' ar p ec
              rS = sndS pS (# (toℕ k)) r e'
              ek : c' .fst ≡ pr (arS .fst) (pr (# (toℕ k)) (rS .fst))
              ek = ec ∙ cong (pr ar) e'
```

<!--en-->
The witness itself is built by the helper `fill`{.Agda}, which analyzes the tag. Its local definitions follow.
<!--zh-->
见证本身由辅助函数 `fill`{.Agda} 构造，它分析标签。它的局部定义随后给出。
<!--ja-->
証人そのものは補助関数 `fill`{.Agda} が作る。これはタグを分析する。その局所定義が続く。
<!--/-->

```agda
          in fill k c' arS rS pay ek }) })
      where
      env4 : (c' arS b a : S) → Vec S (6 + m)
```

<!--en-->
The environment `env4`{.Agda} puts two coordinates and an arity on top of the member `c'`{.Agda} and the environment `δ'`{.Agda}. It is the environment in which the relation of a binary witness is read.
<!--zh-->
环境 `env4`{.Agda} 把两个坐标和一个元数放在成员 `c'`{.Agda} 与环境 `δ'`{.Agda} 之上。二元见证的关系就在这个环境中读取。
<!--ja-->
環境 `env4`{.Agda} は、二つの座標とアリティを、要素 `c'`{.Agda} と環境 `δ'`{.Agda} の上に積む。二項の証人の関係はこの環境で読まれる。
<!--/-->

```agda
      env4 c' arS b a = b ∷ a ∷ arS ∷ c' ∷ δ' c
```

<!--en-->
**Construction** (`pairWit`{.Agda}) A binary witness for a tag `k`{.Agda} and a relation `rel`{.Agda} is built from a payload that is a pair of `t`{.Agda} and `u`{.Agda}. Given the key equation of `c'`{.Agda}, the equation of the payload with that pair, and a proof that `rel`{.Agda} holds in `env4`{.Agda} for any elements of `S`{.Agda} presenting `t`{.Agda} and `u`{.Agda}, the construction returns the witness.
<!--zh-->
**构造** (`pairWit`{.Agda}) 对标签 `k`{.Agda} 与关系 `rel`{.Agda}，二元见证由「载荷是 `t`{.Agda} 与 `u`{.Agda} 的有序对」构造出来。给定 `c'`{.Agda} 的键等式、载荷等于该有序对的等式，以及「对呈现 `t`{.Agda} 与 `u`{.Agda} 的任意 `S`{.Agda} 元素，`rel`{.Agda} 在 `env4`{.Agda} 中成立」的证明，这个构造就返回见证。
<!--ja-->
**構成** (`pairWit`{.Agda}) タグ `k`{.Agda} と関係 `rel`{.Agda} に対する二項の証人は、ペイロードが `t`{.Agda} と `u`{.Agda} の順序対であることから作られる。`c'`{.Agda} の鍵の等式、ペイロードがその順序対に等しいという等式、`t`{.Agda} と `u`{.Agda} を提示する `S`{.Agda} の任意の要素について `rel`{.Agda} が `env4`{.Agda} で成り立つという証明が与えられると、この構成が証人を返す。
<!--/-->

```agda
      pairWit : (k : ℕ) (rel : Formula S (4 + (2 + m))) (c' arS rS : S)
              → c' .fst ≡ pr (arS .fst) (pr (# k) (rS .fst))
              → (t u : V♯) → rS .fst ≡ pr t u
              → ((tS uS : S) → tS .fst ≡ t → uS .fst ≡ u → ⟨ env4 c' arS uS tS ⊨̃ rel ⟩♯)
              → BinWit k rel (δ' c) c'
```

<!--en-->
The coordinates of the payload are presented as elements of `S`{.Agda} by `fstS`{.Agda} and `sndS`{.Agda}, the key equation is extended by the payload equation, and the relation is checked at these presentations.
<!--zh-->
载荷的坐标由 `fstS`{.Agda} 与 `sndS`{.Agda} 呈现为 `S`{.Agda} 的元素，键等式用载荷的等式扩展，关系则在这些呈现处检验。
<!--ja-->
ペイロードの座標は `fstS`{.Agda} と `sndS`{.Agda} により `S`{.Agda} の要素として提示され、鍵の等式はペイロードの等式で延長され、関係はこれらの提示で確かめられる。
<!--/-->

```agda
      pairWit k rel c' arS rS ek t u er g =
        arS , (fstS rS t u er , (sndS rS t u er
        , ( ek ∙ cong (λ v → pr (arS .fst) (pr (# k) v)) er
          , g (fstS rS t u er) (sndS rS t u er) refl refl )))
```

<!--en-->
**Construction** (`both`{.Agda}) For the atomic tags the relation is `bothTm`{.Agda}: both coordinates must be term codes. Given the legality of the codes `t`{.Agda} and `u`{.Agda} and elements presenting them, `both`{.Agda} applies `tmWit`{.Agda} to the first coordinate, after transporting the legality along the presentation equation.
<!--zh-->
**构造** (`both`{.Agda}) 对原子标签，关系是 `bothTm`{.Agda}：两个坐标都必须是词项码。给定码 `t`{.Agda} 与 `u`{.Agda} 的合法性以及呈现它们的元素，`both`{.Agda} 先把合法性沿呈现等式传输，再对第一个坐标应用 `tmWit`{.Agda}。
<!--ja-->
**構成** (`both`{.Agda}) 原子のタグでは関係は `bothTm`{.Agda} であり、二つの座標がともに項の符号でなければならない。符号 `t`{.Agda} と `u`{.Agda} の正当性とそれらを提示する要素が与えられると、`both`{.Agda} は正当性を提示の等式に沿って輸送した上で、第一座標に `tmWit`{.Agda} を適用する。
<!--/-->

```agda
      both : (c' arS : S) (t u : V♯) → IsTmV Wv t (arS .fst) → IsTmV Wv u (arS .fst)
           → (tS uS : S) → tS .fst ≡ t → uS .fst ≡ u → ⟨ env4 c' arS uS tS ⊨̃ bothTm (sh 2 w) ⟩♯
      both c' arS t u ht hu tS uS qt qu =
          tmWit (suc zero) (suc (suc zero)) (sh 4 (sh 2 w)) (env4 c' arS uS tS)
            (subst (λ x → IsTmV Wv x (arS .fst)) (sym qt) ht)
```

<!--en-->
The second coordinate is treated in the same way, and the two witnesses make the conjunction.
<!--zh-->
第二个坐标以同样方式处理，两个见证合成合取。
<!--ja-->
第二座標も同じように扱い、二つの証人が連言を作る。
<!--/-->

```agda
        , tmWit zero (suc (suc zero)) (sh 4 (sh 2 w)) (env4 c' arS uS tS)
            (subst (λ x → IsTmV Wv x (arS .fst)) (sym qu) hu)
```

<!--en-->
**Construction** (`first`{.Agda}) For the bounded quantifiers the relation is `fstTm`{.Agda}: only the first coordinate, the bounding term, must be a term code. The construction is the first half of `both`{.Agda}.
<!--zh-->
**构造** (`first`{.Agda}) 对有界量词，关系是 `fstTm`{.Agda}：只有第一个坐标，即界项，必须是词项码。这个构造就是 `both`{.Agda} 的前一半。
<!--ja-->
**構成** (`first`{.Agda}) 有界量化子では関係は `fstTm`{.Agda} であり、第一座標、すなわち限定する項だけが項の符号でなければならない。この構成は `both`{.Agda} の前半である。
<!--/-->

```agda
      first : (c' arS : S) (t u : V♯) → IsTmV Wv t (arS .fst)
            → (tS uS : S) → tS .fst ≡ t → uS .fst ≡ u → ⟨ env4 c' arS uS tS ⊨̃ fstTm (sh 2 w) ⟩♯
      first c' arS t u ht tS uS qt qu =
        tmWit (suc zero) (suc (suc zero)) (sh 4 (sh 2 w)) (env4 c' arS uS tS)
          (subst (λ x → IsTmV Wv x (arS .fst)) (sym qt) ht)
```

<!--en-->
**Construction** (`fill`{.Agda}) The function `fill`{.Agda} turns the payload condition of a tag `k`{.Agda} into a witness, merely, by recursion on the tag. For tag zero, membership, the condition `AtomP`{.Agda} is a sheaf existential of two term codes, and `map♯`{.Agda} acts on them: the witness is `pairWit`{.Agda} at the relation `bothTm`{.Agda}, in the leftmost summand.
<!--zh-->
**构造** (`fill`{.Agda}) 函数 `fill`{.Agda} 对标签做递归，把标签 `k`{.Agda} 的载荷条件变成见证，且这个见证仅仅存在。对标签零，即成员关系，条件 `AtomP`{.Agda} 是两个词项码的层化存在量化，`map♯`{.Agda} 作用于它们：见证是关系为 `bothTm`{.Agda} 的 `pairWit`{.Agda}，位于最左边的和项。
<!--ja-->
**構成** (`fill`{.Agda}) 関数 `fill`{.Agda} は、タグによる再帰で、タグ `k`{.Agda} のペイロードの条件を、単に存在する形の証人に変える。タグ零、すなわち所属では、条件 `AtomP`{.Agda} は二つの項の符号の層化存在量化であり、`map♯`{.Agda} がそれらに作用する。証人は、関係が `bothTm`{.Agda} の `pairWit`{.Agda} で、最も左の直和項に入る。
<!--/-->

```agda
      fill : (k : Fin 10) (c' arS rS : S) → PayN (toℕ k) (arS .fst) (rS .fst)
           → c' .fst ≡ pr (arS .fst) (pr (# (toℕ k)) (rS .fst))
           → ∥ ShapeWit (sh 2 w) (δ' c) c' ∥♯[ ℓ ]
      fill zero c' arS rS pay ek = map♯
        (λ { (t , u , (er , (ht , hu))) → inl (pairWit 0 (bothTm (sh 2 w)) c' arS rS ek t u er (both c' arS t u ht hu)) })
```

<!--en-->
The condition is the existential that `map♯`{.Agda} acts on. Tag one, equality, is the same argument in the next summand. Tag two begins the binary connectives.
<!--zh-->
`map♯`{.Agda} 所作用的存在量化就是条件本身。标签一，即等词，是下一个和项中的同一论证。标签二开始二元联结词。
<!--ja-->
`map♯`{.Agda} が作用する存在量化は条件そのものである。タグ一、すなわち等号は、次の直和項での同じ議論である。タグ二から二項結合子が始まる。
<!--/-->

```agda
        pay
      fill (suc zero) c' arS rS pay ek = map♯
        (λ { (t , u , (er , (ht , hu))) → inr (inl (pairWit 1 (bothTm (sh 2 w)) c' arS rS ek t u er (both c' arS t u ht hu))) })
        pay
      fill (suc (suc zero)) c' arS rS pay ek = map♯
```

<!--en-->
For a binary connective the payload condition names two subcodes `a`{.Agda} and `b`{.Agda}, and the relation of the witness is `noneB`{.Agda}, the true formula, so the proof obligation is the trivial one. Tag two, conjunction, is built in the third summand, and tag three, disjunction, in the fourth.
<!--zh-->
对二元联结词，载荷条件给出两个子码 `a`{.Agda} 与 `b`{.Agda}，见证的关系是真公式 `noneB`{.Agda}，所以要证明的是平凡的命题。标签二，即合取，在第三个和项中构造；标签三，即析取，在第四个和项中构造。
<!--ja-->
二項結合子では、ペイロードの条件が二つの部分符号 `a`{.Agda} と `b`{.Agda} を与え、証人の関係は真の論理式 `noneB`{.Agda} なので、証明すべきことは自明である。タグ二、すなわち連言は三つ目の直和項に、タグ三、すなわち選言は四つ目の直和項に作られる。
<!--/-->

```agda
        (λ { (a , b , (er , _)) → inr (inr (inl (pairWit 2 noneB c' arS rS ek a b er (λ _ _ _ _ b → b)))) })
        pay
      fill (suc (suc (suc zero))) c' arS rS pay ek = map♯
        (λ { (a , b , (er , _)) → inr (inr (inr (inl (pairWit 3 noneB c' arS rS ek a b er (λ _ _ _ _ b → b))))) })
        pay
```

<!--en-->
Tag four, implication, is the last binary connective and sits in the fifth summand. Tag five, falsity, has the payload zero, so there is no sheaf existential to open. The witness consists of the arity, the payload, the key equation, and the equation of the payload with the numeral zero, which `numeralL-fst`{.Agda} supplies for the underlying set of the constructible numeral. It is injected into the sheaf existential by `∣_∣♯`{.Agda}.
<!--zh-->
标签四，即蕴涵，是最后一个二元联结词，位于第五个和项。标签五，即「假」，载荷为零，所以没有层化存在量化需要打开。见证由元数、载荷、键等式，以及载荷等于数码零的等式构成，该等式中构造数码的底层集合由 `numeralL-fst`{.Agda} 提供。整个见证用 `∣_∣♯`{.Agda} 注入层化存在量化。
<!--ja-->
タグ四、すなわち含意は最後の二項結合子で、五つ目の直和項にある。タグ五、すなわち偽ではペイロードが零なので、開くべき層化存在量化はない。証人は、アリティ、ペイロード、鍵の等式、ペイロードが数項の零に等しいという等式からなり、構成可能な数項の基礎となる集合については `numeralL-fst`{.Agda} が与える。証人全体は `∣_∣♯`{.Agda} で層化存在量化に注入される。
<!--/-->

```agda
      fill (suc (suc (suc (suc zero)))) c' arS rS pay ek = map♯
        (λ { (a , b , (er , _)) → inr (inr (inr (inr (inl (pairWit 4 noneB c' arS rS ek a b er (λ _ _ _ _ b → b)))))) })
        pay
      fill (suc (suc (suc (suc (suc zero))))) c' arS rS pay ek =
        ∣ inr (inr (inr (inr (inr (inl (arS , (rS , (ek , pay ∙ sym (numeralL-fst 0))))))))) ∣♯
```

<!--en-->
The two unbounded quantifiers, with the tags six and seven, have the sub-key at the successor arity as their payload, and the relation of the witness is vacuous. So the witness is the arity, the payload and the key equation, with the identity as the proof of the trivial relation. Only the position in the sum distinguishes the existential from the universal quantifier. The bounded universal quantifier, with the tag eight, begins here.
<!--zh-->
两个无界量词，标签为六与七，其载荷是后继元数处的子键，见证的关系是平凡的。所以见证由元数、载荷和键等式构成，平凡关系的证明用恒等函数。存在量词与全称量词只靠它们在和类型中的位置区分。标签为八的有界全称量词从这里开始。
<!--ja-->
タグ六と七の二つの非有界量化子は、ペイロードが後者のアリティでの部分鍵であり、証人の関係は空虚である。したがって証人は、アリティ、ペイロード、鍵の等式で、自明な関係の証明には恒等関数を使う。存在量化子と全称量化子を分けるのは、直和の中の位置だけである。タグ八の有界全称量化子はここから始まる。
<!--/-->

```agda
      fill (suc (suc (suc (suc (suc (suc zero)))))) c' arS rS pay ek =
        ∣ inr (inr (inr (inr (inr (inr (inl (arS , (rS , (ek , (λ b → b)))))))))) ∣♯
      fill (suc (suc (suc (suc (suc (suc (suc zero))))))) c' arS rS pay ek =
        ∣ inr (inr (inr (inr (inr (inr (inr (inl (arS , (rS , (ek , (λ b → b))))))))))) ∣♯
      fill (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) c' arS rS pay ek = map♯
```

<!--en-->
The bounded quantifiers have a payload that is a pair of a bounding term code `t`{.Agda} and a body code `a`{.Agda}, so the condition `BqP`{.Agda} is a sheaf existential and `map♯`{.Agda} acts on it. The witness is `pairWit`{.Agda} at the relation `fstTm`{.Agda}, whose proof `first`{.Agda} checks the legality of the bounding term. The bounded universal quantifier, tag eight, sits in the ninth summand.
<!--zh-->
有界量词的载荷是界项码 `t`{.Agda} 与主体的码 `a`{.Agda} 的有序对，所以条件 `BqP`{.Agda} 是层化存在量化，`map♯`{.Agda} 作用于它。见证是关系为 `fstTm`{.Agda} 的 `pairWit`{.Agda}，其证明 `first`{.Agda} 检验界项的合法性。有界全称量词，标签八，位于第九个和项。
<!--ja-->
有界量化子のペイロードは、限定する項の符号 `t`{.Agda} と本体の符号 `a`{.Agda} の順序対なので、条件 `BqP`{.Agda} は層化存在量化であり、`map♯`{.Agda} がそれに作用する。証人は関係が `fstTm`{.Agda} の `pairWit`{.Agda} で、その証明 `first`{.Agda} が限定する項の正当性を確かめる。有界全称量化子、タグ八は、九つ目の直和項にある。
<!--/-->

```agda
        (λ { (t , a , (er , (ht , _))) → inr (inr (inr (inr (inr (inr (inr (inr (inl
          (pairWit 8 (fstTm (sh 2 w)) c' arS rS ek t a er (first c' arS t a ht)))))))))) })
        pay
      fill (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) c' arS rS pay ek = map♯
        (λ { (t , a , (er , (ht , _))) → inr (inr (inr (inr (inr (inr (inr (inr (inr
```

<!--en-->
The bounded existential quantifier has the same payload shape and takes the last tag, nine, in the last summand. The ten cases now cover exactly the constructors of formulas: four atomic forms, three binary connectives, falsity, and the unbounded and bounded quantifiers.
<!--zh-->
有界存在量词的载荷形状相同，取最后一个标签九，位于最后一个和项。这十种情形恰好涵盖公式的所有构造子：四种原子形式、三个二元联结词、「假」，以及无界与有界量词。
<!--ja-->
有界存在量化子も同じ形のペイロードをもち、最後のタグ九を取って、最後の直和項に入る。十の場合はこれで論理式の構成子をちょうど尽くす。原子の四つの形、三つの二項結合子、偽、非有界量化子と有界量化子である。
<!--/-->

```agda
          (pairWit 9 (fstTm (sh 2 w)) c' arS rS ek t a er (first c' arS t a ht)))))))))) })
        pay
```

<!--en-->
**Lemma** (`hsh`{.Agda}) For every `c`{.Agda} in `S`{.Agda}, the candidate set is well shaped over the constants, in the environment `δ'`{.Agda}. This is `shaped-in`{.Agda} applied to the witness `wit c`{.Agda}.
<!--zh-->
**引理** (`hsh`{.Agda}) 对 `S`{.Agda} 的每个元素 `c`{.Agda}，候选集合在环境 `δ'`{.Agda} 中于常元之上良构。这就是 `shaped-in`{.Agda} 作用于见证 `wit c`{.Agda}。
<!--ja-->
**補題** (`hsh`{.Agda}) `S`{.Agda} の各要素 `c`{.Agda} について、候補の集合は環境 `δ'`{.Agda} で定数の上で整っている。これは見証 `wit c`{.Agda} への `shaped-in`{.Agda} の適用である。
<!--/-->

```agda
    hsh : (c : S) → ⟨ δ' c ⊨̃ shapedAt zero (sh 2 w) ⟩♯
    hsh c = shaped-in zero (sh 2 w) (δ' c) (wit c)
```

<!--en-->
**Lemma** (`closed`{.Agda}) The candidate set is closed under subcodes in the environment `γ`{.Agda} itself. The seven clauses are assembled exactly as in `hcl`{.Agda}, the three binary connectives by `binSameClosed-in`{.Agda} with `binAt`{.Agda}, and so on.
<!--zh-->
**引理** (`closed`{.Agda}) 候选集合在环境 `γ`{.Agda} 本身中对子码封闭。七条子句的装配方式与 `hcl`{.Agda} 完全相同：三个二元联结词用 `binSameClosed-in`{.Agda} 配合 `binAt`{.Agda}，其余类推。
<!--ja-->
**補題** (`closed`{.Agda}) 候補の集合は、環境 `γ`{.Agda} そのものでも部分符号について閉じている。七つの節は `hcl`{.Agda} とまったく同じに組み立てる。三つの二項結合子は `binAt`{.Agda} とともに `binSameClosed-in`{.Agda} で、以下同様である。
<!--/-->

```agda
  closed : ⟨ γ ⊨̃ closedAt C ⟩♯
  closed = closedAt-in C γ
    ( binSameClosed-in C 2 γ (binAt 2 refl)
    , ( binSameClosed-in C 3 γ (binAt 3 refl)
    , ( binSameClosed-in C 4 γ (binAt 4 refl)
```

<!--en-->
The unbounded quantifiers use `unSuccClosed-in`{.Agda} with `at`{.Agda}, and the bounded quantifiers use `binSuccClosed-in`{.Agda} with `bqAt`{.Agda}.
<!--zh-->
无界量词用 `unSuccClosed-in`{.Agda} 配合 `at`{.Agda}，有界量词用 `binSuccClosed-in`{.Agda} 配合 `bqAt`{.Agda}。
<!--ja-->
非有界量化子は `at`{.Agda} とともに `unSuccClosed-in`{.Agda} を、有界量化子は `bqAt`{.Agda} とともに `binSuccClosed-in`{.Agda} を用いる。
<!--/-->

```agda
    , ( unSuccClosed-in C 6 γ (λ c' ar a c'∈ e → at c' c'∈ 6 (ar .fst) (a .fst) e)
    , ( unSuccClosed-in C 7 γ (λ c' ar a c'∈ e → at c' c'∈ 7 (ar .fst) (a .fst) e)
    , ( binSuccClosed-in C 8 γ (bqAt 8 refl)
    ,   binSuccClosed-in C 9 γ (bqAt 9 refl) ))))))
```

<!--en-->
**Theorem** (`key-out`{.Agda}) Every member `c`{.Agda} of the candidate set is merely the key of a formula over the alphabet `W`{.Agda}, at some arity `k`{.Agda}. The statement asserts the existence of a matching formula key, without choosing a decoder and without claiming uniqueness.
<!--zh-->
**定理** (`key-out`{.Agda}) 候选集合的每个成员 `c`{.Agda} 都仅仅是字母表 `W`{.Agda} 上某条公式在某个元数 `k`{.Agda} 处的键。该断言主张存在一个相配的公式键，但既不选定解码器，也不主张唯一性。
<!--ja-->
**定理** (`key-out`{.Agda}) 候補の集合のすべての要素 `c`{.Agda} は、単にアルファベット `W`{.Agda} 上のある論理式の、あるアリティ `k`{.Agda} での鍵である。この主張は対応する論理式の鍵の存在を述べるが、復号器を選ぶことも、一意性を主張することもしない。
<!--/-->

```agda
  key-out : (c : S) → c .fst ∈ᵗ Cv
          → ∥ Σ[ k ∶ ℕ ] Σ[ ψ ∶ Formula ⟪ W .fst ⟫ k ] (c .fst ≡ (keyS W ψ) .fst) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The shape data of `c`{.Agda} is a sheaf existential given by `shape-out`{.Agda}, and `bind♯`{.Agda} opens it, since the goal is again a sheaf existential. It gives the tower entry `(ar , F)`{.Agda}, the payload `p`{.Agda} and the equation `ec`{.Agda} of `c`{.Agda} with their pair.
<!--zh-->
**证明** `c`{.Agda} 的形状数据是由 `shape-out`{.Agda} 给出的层化存在量化，目标仍是层化存在量化，所以用 `bind♯`{.Agda} 打开它。它给出塔的条目 `(ar , F)`{.Agda}、载荷 `p`{.Agda} 以及 `c`{.Agda} 等于二者有序对的等式 `ec`{.Agda}。
<!--ja-->
**証明** `c`{.Agda} の形のデータは `shape-out`{.Agda} が与える層化存在量化で、目標もまた層化存在量化なので、`bind♯`{.Agda} でそれを開く。塔の項目 `(ar , F)`{.Agda}、ペイロード `p`{.Agda}、`c`{.Agda} が二つの順序対に等しいという等式 `ec`{.Agda} が得られる。
<!--/-->

```agda
  key-out c c∈ = bind♯ (SR.shape-out hs c c∈)
    (λ { (ar , F , p , (q∈ , (ec , key))) → bind♯
```

<!--en-->
The hypothesis `arity`{.Agda} identifies the recorded arity with a numeral `# k`{.Agda}, again under a sheaf existential that `bind♯`{.Agda} opens. The final step uses `map♯`{.Agda} on the formula that the decoding theorem returns.
<!--zh-->
假设 `arity`{.Agda} 把所记录的元数等同于某个数码 `# k`{.Agda}，这同样处于层化存在量化之下，由 `bind♯`{.Agda} 打开。最后一步对解码定理返回的公式使用 `map♯`{.Agda}。
<!--ja-->
仮定 `arity`{.Agda} は、記録されたアリティをある数項 `# k`{.Agda} と同一視する。これもまた層化存在量化の下にあり、`bind♯`{.Agda} が開く。最後の一歩は、復号定理が返す論理式に `map♯`{.Agda} を使う。
<!--/-->

```agda
      (arity (fstS (down (lookup E γ) (pr ar F) q∈) ar F refl)
             (sndS (down (lookup E γ) (pr ar F) q∈) ar F refl) q∈)
      (λ { (k , qk) → map♯ (λ { (ψ , e) → k , ψ , e })
```

<!--en-->
The decoding theorem `witnessAt-out`{.Agda} is applied at the numeral `k`{.Agda}. Its witness is the candidate set itself, with the membership of `c`{.Agda}, the closedness `hcl c`{.Agda} and the shapedness `hsh c`{.Agda}, injected by `∣_∣♯`{.Agda}. The payload comes from the second component of `c`{.Agda}, and the arity equation is rewritten with `qk`{.Agda}. Its answer is a formula `ψ`{.Agda} and the equation of `c`{.Agda} with the key of `ψ`{.Agda}, which is the conclusion.
<!--zh-->
解码定理 `witnessAt-out`{.Agda} 在数码 `k`{.Agda} 处应用。它的见证是候选集合本身，连同 `c`{.Agda} 的成员关系、封闭性 `hcl c`{.Agda} 和良构性 `hsh c`{.Agda}，由 `∣_∣♯`{.Agda} 注入。载荷来自 `c`{.Agda} 的第二分量，元数的等式用 `qk`{.Agda} 改写。它的结果是公式 `ψ`{.Agda} 以及 `c`{.Agda} 等于 `ψ`{.Agda} 之键的等式，这就是结论。
<!--ja-->
復号定理 `witnessAt-out`{.Agda} を数項 `k`{.Agda} で適用する。その証人は候補の集合そのものであり、`c`{.Agda} の所属、閉性の性質 `hcl c`{.Agda}、整っていること `hsh c`{.Agda} とともに `∣_∣♯`{.Agda} で注入される。ペイロードは `c`{.Agda} の第二成分から取り、アリティの等式は `qk`{.Agda} で書き換える。その答えは論理式 `ψ`{.Agda} と、`c`{.Agda} が `ψ`{.Agda} の鍵に等しいという等式であり、これが結論である。
<!--/-->

```agda
        (witnessAt-out W (suc w) zero (c ∷ γ) qw
          ∣ CS , (c∈ , (hcl c , hsh c)) ∣♯
          k (sndS c ar p ec) (ec ∙ cong (λ a → pr a p) qk)) }) })
```
</div>
</details>

<!--en-->
## Completeness: encoding every formula

Completeness goes in the generating direction. A set that satisfies the closure half contains the key of every formula over the alphabet, and the proof is a structural induction on the formula. Each case instantiates one of the eighteen closure clauses at the arity of the formula, with the membership of the keys of the immediate parts supplied by the induction hypothesis.

**Construction** (`CodesComplete`{.Agda}) The module below fixes the positions of the candidate set `C`{.Agda}, the constants `w`{.Agda} and the tower `E`{.Agda}, an environment `γ`{.Agda} and the alphabet `W`{.Agda}. Its hypotheses say that the position `w`{.Agda} holds `W`{.Agda}, that the tags are in place, that the tower contains the canonical entry of every number `n`{.Agda}, the pair of the numeral of `n`{.Agda} with the environment set of that length, and that `C`{.Agda} satisfies the closure half `closeAt`{.Agda}. It concludes that the key of every formula over the alphabet belongs to `C`{.Agda}.
<!--zh-->
## 完备性：编码每条公式

完备性沿生成的方向进行。满足封闭部分的集合含有以该字母表为常元的每条公式的键，证明是对公式的结构归纳。每种情形都在公式的元数处取用十八条封闭子句之一，直接组成部分的键的成员关系由归纳假设提供。

**构造** (`CodesComplete`{.Agda}) 下面的模块固定候选集合 `C`{.Agda}、常元集 `w`{.Agda} 与塔 `E`{.Agda} 的位置，环境 `γ`{.Agda}，以及字母表 `W`{.Agda}。它的假设是：位置 `w`{.Agda} 保存的是 `W`{.Agda}；标签就位；塔含有每个数 `n`{.Agda} 的典范条目，即 `n`{.Agda} 的数码与该长度的环境集所成的有序对；`C`{.Agda} 满足封闭部分 `closeAt`{.Agda}。它得出的结论是：以该字母表为常元的每条公式的键都属于 `C`{.Agda}。
<!--ja-->
## 完全性：すべての論理式を符号化する

完全性は生成する向きに進む。閉性の部分を満たす集合は、アルファベット上のすべての論理式の鍵を含み、証明は論理式についての構造的帰納法である。各場合は、論理式のアリティで十八個の閉性の節のうち一つを具体化し、直接の部分の鍵の所属は帰納法の仮定が与える。

**構成** (`CodesComplete`{.Agda}) 次のモジュールは、候補の集合 `C`{.Agda}、定数 `w`{.Agda}、塔 `E`{.Agda} の位置、環境 `γ`{.Agda}、アルファベット `W`{.Agda} を固定する。仮定は、位置 `w`{.Agda} が `W`{.Agda} を保持すること、タグが定位置にあること、塔がすべての数 `n`{.Agda} の正準な項目、すなわち `n`{.Agda} の数項とその長さの環境集合の順序対を含むこと、`C`{.Agda} が閉性の部分 `closeAt`{.Agda} を満たすことである。結論は、アルファベット上のすべての論理式の鍵が `C`{.Agda} に属することである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module CodesComplete {m : ℕ} (C w E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N)
  (arity∈ : (n : ℕ) → pr (# n) ((envSet W n) .fst) ∈ᵗ (lookup E γ) .fst)
  (hc : ⟨ γ ⊨̃ closeAt C w E N ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module `Alphabet`{.Agda} gives the names `Ab`{.Agda} of the members of `W`{.Agda}, the embedding `ι`{.Agda} of a name into the hierarchy, and the codes `ct`{.Agda} and `cd`{.Agda} of terms and formulas.
<!--zh-->
模块 `Alphabet`{.Agda} 提供 `W`{.Agda} 的成员的名字 `Ab`{.Agda}、把名字嵌入[层级]{.term-ref #hierarchy}的 `ι`{.Agda}，以及词项与公式的码 `ct`{.Agda} 与 `cd`{.Agda}。
<!--ja-->
モジュール `Alphabet`{.Agda} は、`W`{.Agda} の要素の名前 `Ab`{.Agda}、名前を[階層]{.term-ref #hierarchy}に埋め込む `ι`{.Agda}、項と論理式の符号 `ct`{.Agda} と `cd`{.Agda} を与える。
<!--/-->

```agda
  open Alphabet W
```

<!--en-->
We write `Cv`{.Agda} for the candidate set. Completeness places every genuine formula key in this one set.
<!--zh-->
我们用 `Cv`{.Agda} 记候选集合。完备性要把每个真正的公式键都放进这一个集合里。
<!--ja-->
候補の集合を `Cv`{.Agda} と書く。完全性は、本物の論理式の鍵をすべてこの一つの集合に入れる。
<!--/-->

```agda
  private
    Cv = (lookup C γ) .fst
```

<!--en-->
**Lemma** (`ι∈w`{.Agda}) The denotation of every name belongs to the constants slot. The alphabet gives the membership in `W`{.Agda}, and the hypothesis `qw`{.Agda} identifies the slot with `W`{.Agda}.
<!--zh-->
**引理** (`ι∈w`{.Agda}) 每个名字所指称的集合都属于常元槽。字母表给出它属于 `W`{.Agda}，假设 `qw`{.Agda} 把该槽与 `W`{.Agda} 等同起来。
<!--ja-->
**補題** (`ι∈w`{.Agda}) すべての名前の表示は定数のスロットに属する。アルファベットが `W`{.Agda} への所属を与え、仮定 `qw`{.Agda} がスロットを `W`{.Agda} と同一視する。
<!--/-->

```agda
    ι∈w : (q : Ab) → ι q ∈ᵗ (lookup w γ) .fst
    ι∈w q = subst (λ u → ι q ∈ᵗ u) (sym qw) (ι∈ q)
```

<!--en-->
**Construction** (`ιS`{.Agda}) The denotation of a name, presented as an element of `S`{.Agda} by `down`{.Agda}, using the membership just proved.
<!--zh-->
**构造** (`ιS`{.Agda}) 名字的指称，用刚证明的成员关系，由 `down`{.Agda} 呈现为 `S`{.Agda} 的元素。
<!--ja-->
**構成** (`ιS`{.Agda}) 名前の表示を、いま示した所属を用いて、`down`{.Agda} により `S`{.Agda} の要素として提示したもの。
<!--/-->

```agda
    ιS : Ab → S
    ιS q = down (lookup w γ) (ι q) (ι∈w q)
```

<!--en-->
**Construction** (`qS`{.Agda}) The canonical tower entry of a number `n`{.Agda}, the pair of the numeral of `n`{.Agda} with the environment set of that length, is presented in the same way as an element of `S`{.Agda}. Its membership in the tower is the hypothesis `arity∈`{.Agda}.
<!--zh-->
**构造** (`qS`{.Agda}) 数 `n`{.Agda} 的典范塔条目，即 `n`{.Agda} 的数码与该长度的环境集所成的有序对，以同样的方式呈现为 `S`{.Agda} 的元素。它属于塔，由假设 `arity∈`{.Agda} 给出。
<!--ja-->
**構成** (`qS`{.Agda}) 数 `n`{.Agda} の正準な塔の項目、すなわち `n`{.Agda} の数項とその長さの環境集合の順序対を、同じ方法で `S`{.Agda} の要素として提示したもの。それが塔に属することは仮定 `arity∈`{.Agda} である。
<!--/-->

```agda
    qS : ℕ → S
    qS n = down (lookup E γ) (pr (# n) ((envSet W n) .fst)) (arity∈ n)
```

<!--en-->
**Construction** (`δ4`{.Agda}) The closure clauses are read in a context of four entries on top of `γ`{.Agda}. For a number `n`{.Agda}, the context holds the environment set, the numeral of `n`{.Agda}, the container that holds both inside the tower entry, and the tower entry itself.
<!--zh-->
**构造** (`δ4`{.Agda}) 封闭子句在 `γ`{.Agda} 之上加四项的语境中读出。对数 `n`{.Agda}，这个语境保存环境集、`n`{.Agda} 的数码、塔条目中容纳二者的容器，以及塔条目本身。
<!--ja-->
**構成** (`δ4`{.Agda}) 閉性の節は、`γ`{.Agda} の上に四つの項目を加えた文脈で読まれる。数 `n`{.Agda} に対して、この文脈は環境集合、`n`{.Agda} の数項、塔の項目の中で両者を保持する容器、塔の項目そのものを保持する。
<!--/-->

```agda
    δ4 : ℕ → Vec S (4 + m)
    δ4 n = envSet W n ∷ nn n ∷ container (qS n) (nn n) (envSet W n) refl .fst ∷ qS n ∷ γ
```

<!--en-->
**Lemma** (`frame`{.Agda}) The eighteen closure clauses hold in the context `δ4 n`{.Agda}. The hypothesis `hc`{.Agda} applied to the canonical entry gives them in the form of a bounded clause, and `useBoth`{.Agda} splits the entry into its two coordinates.
<!--zh-->
**引理** (`frame`{.Agda}) 十八条封闭子句在语境 `δ4 n`{.Agda} 中成立。假设 `hc`{.Agda} 作用于典范条目，就给出有界子句形式的它们，`useBoth`{.Agda} 把条目拆成它的两个坐标。
<!--ja-->
**補題** (`frame`{.Agda}) 十八個の閉性の節は文脈 `δ4 n`{.Agda} で成り立つ。仮定 `hc`{.Agda} を正準な項目に適用すると、それらが有界な節の形で得られ、`useBoth`{.Agda} が項目を二つの座標に分ける。
<!--/-->

```agda
    frame : (n : ℕ) → ⟨ δ4 n ⊨̃ Close.all C w N ⟩♯
    frame n = useBoth i0 (qS n ∷ γ) (nn n) (envSet W n) refl (Close.all C w N) (hc (qS n) (arity∈ n))
```

<!--en-->
The reader `CloseRead`{.Agda} is reopened at each number, so that every arity has its own copy of the readings of the clauses.
<!--zh-->
读取模块 `CloseRead`{.Agda} 在每个数处重新打开，使每个元数都有自己的一份子句读取。
<!--ja-->
読解のモジュール `CloseRead`{.Agda} は各数で開き直され、各アリティが節の読解の自分用の写しをもつ。
<!--/-->

```agda
    module CR (n : ℕ) = CloseRead C w N (δ4 n) tg
```

<!--en-->
**Lemma** (`var∈`{.Agda}) Every variable index below `n`{.Agda} names a numeral that belongs to the numeral of `n`{.Agda}. This is the monotonicity `#mono`{.Agda} of the numerals, applied to the bound `toℕ<n`{.Agda} on the index.
<!--zh-->
**引理** (`var∈`{.Agda}) 低于 `n`{.Agda} 的每个变元下标所指的数码，都属于 `n`{.Agda} 的数码。这是数码的单调性 `#mono`{.Agda} 作用于下标的界 `toℕ<n`{.Agda}。
<!--ja-->
**補題** (`var∈`{.Agda}) `n`{.Agda} より小さいすべての変数の添字が指す数項は、`n`{.Agda} の数項に属する。これは数項の単調性 `#mono`{.Agda} を、添字の上界 `toℕ<n`{.Agda} に適用したものである。
<!--/-->

```agda
    var∈ : (n : ℕ) (i : Fin n) → # (toℕ i) ∈ᵗ # n
    var∈ n i = #mono (toℕ i) n (toℕ<n i)
```

<!--en-->
**Theorem** (`key-in`{.Agda}) The key of every formula over the alphabet at any arity `n`{.Agda} belongs to the candidate set.

**Proof** By structural induction on the formula. The four atomic membership formulas come first. In each case we use the atomic closure clause of the tag zero at the arity `n`{.Agda}, whose two term tags say whether each side is a constant or a variable, read by `atomClose-out`{.Agda}. A constant comes from the alphabet, through `ι∈w`{.Agda}, and a variable from the numeral of `n`{.Agda}, through `var∈`{.Agda}. The clause for each combination is a different projection of `frame n`{.Agda}.
<!--zh-->
**定理** (`key-in`{.Agda}) 以该字母表为常元的每条公式，在任何元数 `n`{.Agda} 处的键都属于候选集合。

**证明** 对公式做结构归纳。先看四种原子成员关系公式。每种情形都在元数 `n`{.Agda} 处取标签零的原子封闭子句，由 `atomClose-out`{.Agda} 读取，其两个词项标签说明每一侧是常元还是变元。常元来自字母表，经 `ι∈w`{.Agda}；变元来自 `n`{.Agda} 的数码，经 `var∈`{.Agda}。每种组合的子句是 `frame n`{.Agda} 的不同投影。
<!--ja-->
**定理** (`key-in`{.Agda}) アルファベット上のすべての論理式の、任意のアリティ `n`{.Agda} での鍵は、候補の集合に属する。

**証明** 論理式についての構造的帰納法による。まず四つの原子の所属論理式を扱う。どの場合も、アリティ `n`{.Agda} でのタグ零の原子の閉性の節を用い、二つの項のタグが各辺が定数か変数かを述べる。これを `atomClose-out`{.Agda} で読む。定数は `ι∈w`{.Agda} を通してアルファベットから、変数は `var∈`{.Agda} を通して `n`{.Agda} の数項から来る。各組合せの節は `frame n`{.Agda} の異なる射影である。
<!--/-->

```agda
  key-in : ∀ {n} (ψ : Formula Ab n) → (keyS W ψ) .fst ∈ᵗ Cv
  key-in {n} (con x ∈̇ con y) = CR.atomClose-out n f0 f0 f0 (sh 4 w) (sh 5 w) (frame n .fst) (ιS x) (ιS y) (ι∈w x) (ι∈w y)
  key-in {n} (con x ∈̇ var j) = CR.atomClose-out n f0 f0 f1 (sh 4 w) i2 (frame n .snd .fst) (ιS x) (nn (toℕ j)) (ι∈w x) (var∈ n j)
  key-in {n} (var i ∈̇ con y) = CR.atomClose-out n f0 f1 f0 i1 (sh 5 w) (frame n .snd .snd .fst) (nn (toℕ i)) (ιS y) (var∈ n i) (ι∈w y)
  key-in {n} (var i ∈̇ var j) = CR.atomClose-out n f0 f1 f1 i1 i2 (frame n .snd .snd .snd .fst) (nn (toℕ i)) (nn (toℕ j)) (var∈ n i) (var∈ n j)
```

<!--en-->
The four equality atoms follow the same argument with the tag one. For a conjunction, the induction hypotheses place the keys of both subformulas in `Cv`{.Agda}, and the binary closure clause of the tag two places the key of the conjunction there as well. The two keys are presented as elements of `S`{.Agda} by `keyS`{.Agda}, and their codes by `codeS`{.Agda}.
<!--zh-->
四种原子等式公式沿用同一论证，只是标签换成一。对合取，归纳假设把两个子公式的键放入 `Cv`{.Agda}，标签二的二元封闭子句再把合取的键也放入其中。两个键由 `keyS`{.Agda} 呈现为 `S`{.Agda} 的元素，它们的码由 `codeS`{.Agda} 呈现。
<!--ja-->
四つの原子の等号論理式も、タグ一で同じ議論になる。連言では、帰納法の仮定が二つの部分論理式の鍵を `Cv`{.Agda} に入れ、タグ二の二項の閉性の節が連言の鍵もそこに入れる。二つの鍵は `keyS`{.Agda} により、それらの符号は `codeS`{.Agda} により `S`{.Agda} の要素として提示される。
<!--/-->

```agda
  key-in {n} (con x ≐ con y) = CR.atomClose-out n f1 f0 f0 (sh 4 w) (sh 5 w) (frame n .snd .snd .snd .snd .fst) (ιS x) (ιS y) (ι∈w x) (ι∈w y)
  key-in {n} (con x ≐ var j) = CR.atomClose-out n f1 f0 f1 (sh 4 w) i2 (frame n .snd .snd .snd .snd .snd .fst) (ιS x) (nn (toℕ j)) (ι∈w x) (var∈ n j)
  key-in {n} (var i ≐ con y) = CR.atomClose-out n f1 f1 f0 i1 (sh 5 w) (frame n .snd .snd .snd .snd .snd .snd .fst) (nn (toℕ i)) (ιS y) (var∈ n i) (ι∈w y)
  key-in {n} (var i ≐ var j) = CR.atomClose-out n f1 f1 f1 i1 i2 (frame n .snd .snd .snd .snd .snd .snd .snd .fst) (nn (toℕ i)) (nn (toℕ j)) (var∈ n i) (var∈ n j)
  key-in {n} (a ∧̇ b) = CR.binClose-out n f2 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (keyS W b) (codeS W a) (codeS W b) (key-in a) (key-in b) refl refl
```

<!--en-->
Disjunction and implication use the same binary step at the tags three and four. Falsity has no subformula and enters through the closure clause of the tag five with the payload zero. For either unbounded quantifier, the induction hypothesis concerns the body at the arity `suc n`{.Agda}, presented by the numeral `nn (suc n)`{.Agda}, and the closure clause of the tag six or seven turns that key into the key at the arity `n`{.Agda}.
<!--zh-->
析取与蕴涵在标签三与四处使用同一个二元步骤。「假」没有子公式，经由标签五、载荷为零的封闭子句进入。对任一无界量词，归纳假设涉及元数 `suc n`{.Agda} 处的主体，由数码 `nn (suc n)`{.Agda} 呈现，标签六或七的封闭子句把这个键变成元数 `n`{.Agda} 处的键。
<!--ja-->
選言と含意は、タグ三と四で同じ二項の段階を用いる。偽は部分論理式をもたず、タグ五のペイロード零の閉性の節を通って入る。どちらの非有界量化子でも、帰納法の仮定は本体のアリティ `suc n`{.Agda} での鍵についてのもので、数項 `nn (suc n)`{.Agda} で提示される。タグ六または七の閉性の節が、その鍵をアリティ `n`{.Agda} の鍵にする。
<!--/-->

```agda
  key-in {n} (a ∨̇ b) = CR.binClose-out n f3 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (keyS W b) (codeS W a) (codeS W b) (key-in a) (key-in b) refl refl
  key-in {n} (a ⇒̇ b) = CR.binClose-out n f4 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (keyS W b) (codeS W a) (codeS W b) (key-in a) (key-in b) refl refl
  key-in {n} ⊥̇ = CR.conClose-out n f5 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst)
  key-in {n} (∃̇ a) = CR.quClose-out n f6 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (nn (suc n)) (codeS W a) (key-in a) refl refl
  key-in {n} (∀̇ a) = CR.quClose-out n f7 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (nn (suc n)) (codeS W a) (key-in a) refl refl
```

<!--en-->
The bounded universal quantifier has two closure arguments: the key of the body at the successor arity, and a legal bounding term at the arity `n`{.Agda}. When the bound is a constant, the term comes from the alphabet through `ι∈w`{.Agda} and the bound is the constants slot. When it is a variable, the term is the numeral of its index, through `var∈`{.Agda}, and the bound is the arity. The clause is `bqClose-out`{.Agda} at the tag eight.
<!--zh-->
有界全称量词有两个封闭论据：后继元数处主体的键，以及元数 `n`{.Agda} 处合法的界项。当界是常元时，该项经 `ι∈w`{.Agda} 来自字母表，界就是常元槽。当界是变元时，该项是其下标的数码，经 `var∈`{.Agda}，界就是元数。所用的子句是标签八处的 `bqClose-out`{.Agda}。
<!--ja-->
有界全称量化子には二つの閉性の論拠がある。後者のアリティでの本体の鍵と、アリティ `n`{.Agda} での正当な限定する項である。限定が定数であるときは、項は `ι∈w`{.Agda} を通してアルファベットから来て、上界は定数のスロットである。変数であるときは、項はその添字の数項で `var∈`{.Agda} を通して得られ、上界はアリティである。節はタグ八での `bqClose-out`{.Agda} である。
<!--/-->

```agda
  key-in {n} (∀̇∈ (con x) a) =
    CR.bqClose-out n f8 f0 (sh 8 w) (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (nn (suc n)) (codeS W a) (key-in a) refl refl (ιS x) (ι∈w x)
  key-in {n} (∀̇∈ (var i) a) =
    CR.bqClose-out n f8 f1 i5 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (nn (suc n)) (codeS W a) (key-in a) refl refl (nn (toℕ i)) (var∈ n i)
  key-in {n} (∃̇∈ (con x) a) =
```

<!--en-->
The bounded existential quantifier repeats the same two arguments at the tag nine, with the constant bound and then the variable bound. This completes the induction: every formula of every arity has its key in the candidate set.
<!--zh-->
有界存在量词在标签九处重复同样的两个论据，先是常元界，再是变元界。这就完成了归纳：每个元数的每条公式，其键都在候选集合中。
<!--ja-->
有界存在量化子は、タグ九で同じ二つの論拠を繰り返す。まず定数の上界で、次に変数の上界で行う。これで帰納法が完成する。すべてのアリティのすべての論理式について、その鍵が候補の集合にある。
<!--/-->

```agda
    CR.bqClose-out n f9 f0 (sh 8 w) (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (nn (suc n)) (codeS W a) (key-in a) refl refl (ιS x) (ι∈w x)
  key-in {n} (∃̇∈ (var i) a) =
    CR.bqClose-out n f9 f1 i5 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd) (keyS W a) (nn (suc n)) (codeS W a) (key-in a) refl refl (nn (toℕ i)) (var∈ n i)
```
</div>
</details>

<!--en-->
## The canonical closed code domain

It remains to show that the canonical domain really satisfies the description. The set `AllCodes W`{.Agda} is to play the candidate set and the environment tower over `W`{.Agda} the tower of arities, and the two halves of `codesAt`{.Agda} are verified one after the other. The shape half comes from the fact that every member of `AllCodes W`{.Agda} is the key of a formula, and the closure half from the construction of the keys by the constructors.

**Construction** (`CodesHolds`{.Agda}) The module below fixes the positions of `C`{.Agda}, `w`{.Agda} and `E`{.Agda}, an environment `γ`{.Agda} and the alphabet `W`{.Agda}. Its hypotheses say that the position `w`{.Agda} holds `W`{.Agda}, that the position `C`{.Agda} holds `AllCodes W`{.Agda}, that the position `E`{.Agda} holds the tower of `W`{.Agda}, and that the tags are in place. It concludes that `codesAt`{.Agda} is satisfied, so that the description is satisfied by the set it is meant to describe.
<!--zh-->
## 典范的封闭码定义域

还需要证明，典范定义域确实满足这条描述。集合 `AllCodes W`{.Agda} 充当候选集合，`W`{.Agda} 上的环境塔充当元数之塔，`codesAt`{.Agda} 的两部分依次得到验证。形状部分来自「`AllCodes W`{.Agda} 的每个成员都是某条公式的键」这一事实，封闭部分则来自由构造子构造键的方式。

**构造** (`CodesHolds`{.Agda}) 下面的模块固定 `C`{.Agda}、`w`{.Agda} 与 `E`{.Agda} 的位置，环境 `γ`{.Agda}，以及字母表 `W`{.Agda}。它的假设是：位置 `w`{.Agda} 保存 `W`{.Agda}；位置 `C`{.Agda} 保存 `AllCodes W`{.Agda}；位置 `E`{.Agda} 保存 `W`{.Agda} 上的塔；标签就位。它得出的结论是 `codesAt`{.Agda} 被满足，也就是说，这条描述被它所要描述的集合满足。
<!--ja-->
## 正準な閉じた符号の定義域

正準な定義域が実際にこの記述を満たすことを示す必要がある。集合 `AllCodes W`{.Agda} が候補の集合の役を、`W`{.Agda} 上の環境の塔がアリティの塔の役を果たし、`codesAt`{.Agda} の二つの部分が順に検証される。形の部分は `AllCodes W`{.Agda} のすべての要素がある論理式の鍵であるという事実から、閉性の部分は構成子による鍵の構成から来る。

**構成** (`CodesHolds`{.Agda}) 次のモジュールは、`C`{.Agda}、`w`{.Agda}、`E`{.Agda} の位置、環境 `γ`{.Agda}、アルファベット `W`{.Agda} を固定する。仮定は、位置 `w`{.Agda} が `W`{.Agda} を、位置 `C`{.Agda} が `AllCodes W`{.Agda} を、位置 `E`{.Agda} が `W`{.Agda} 上の塔を保持すること、タグが定位置にあることである。結論は `codesAt`{.Agda} が充足されることで、すなわち記述は、それが記述しようとする集合によって満たされる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module CodesHolds {m : ℕ} (C w E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (qC : (lookup C γ) .fst ≡ (AllCodes W) .fst)
  (qE : (lookup E γ) .fst ≡ (Tower.tower W) .fst) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Alphabet W
  private
```

<!--en-->
We write `Cv`{.Agda}, `Wv`{.Agda} and `Ev`{.Agda} for the values at the three slots, which keep three roles apart: formula keys are tested for membership in `Cv`{.Agda}, constants in `Wv`{.Agda}, and canonical arity entries in `Ev`{.Agda}. The payload conditions are those of `CodesSem`{.Agda} at `Wv`{.Agda} and `Cv`{.Agda}.
<!--zh-->
我们用 `Cv`{.Agda}、`Wv`{.Agda} 与 `Ev`{.Agda} 记三个槽位的值，它们使三种角色相互分开：公式键检验是否属于 `Cv`{.Agda}，常元检验是否属于 `Wv`{.Agda}，典范的元数条目检验是否属于 `Ev`{.Agda}。载荷条件是 `CodesSem`{.Agda} 在 `Wv`{.Agda} 与 `Cv`{.Agda} 处的条件。
<!--ja-->
三つのスロットの値を `Cv`{.Agda}、`Wv`{.Agda}、`Ev`{.Agda} と書く。これらが三つの役割を分ける。論理式の鍵は `Cv`{.Agda} への所属で、定数は `Wv`{.Agda} への所属で、正準なアリティの項目は `Ev`{.Agda} への所属で検査される。ペイロードの条件は、`Wv`{.Agda} と `Cv`{.Agda} での `CodesSem`{.Agda} の条件である。
<!--/-->

```agda
    Cv = (lookup C γ) .fst
    Wv = (lookup w γ) .fst
    Ev = (lookup E γ) .fst
    open CodesSem Wv Cv
```

<!--en-->
**Lemma** (`tmV`{.Agda}) Let `Wv′`{.Agda} be a set that contains the denotation of every name. Then every term over the alphabet has a legal code over `Wv′`{.Agda}, at the arity given by the numeral of its number of variables. A constant uses the supplied membership of its denotation, and a variable uses the fact that the numeral of its index belongs to the numeral of the arity. In both cases the statement is introduced by `∣_∣♯`{.Agda}.
<!--zh-->
**引理** (`tmV`{.Agda}) 设 `Wv′`{.Agda} 是含有每个名字的指称的集合。那么字母表上的每个词项，在以其变元个数的数码为元数的位置，都有一个关于 `Wv′`{.Agda} 的合法码。常元用所给的、其指称的成员关系；变元用其下标的数码属于元数的数码这一事实。两种情形中，该断言都由 `∣_∣♯`{.Agda} 引入。
<!--ja-->
**補題** (`tmV`{.Agda}) `Wv′`{.Agda} をすべての名前の表示を含む集合とする。このとき、アルファベット上のすべての項は、変数の個数の数項を与えるアリティで、`Wv′`{.Agda} 上の正当な符号をもつ。定数は与えられたその表示の所属を用い、変数はその添字の数項がアリティの数項に属するという事実を用いる。どちらの場合も、この主張は `∣_∣♯`{.Agda} で導入される。
<!--/-->

```agda
    tmV : ∀ {n} (Wv′ : V♯) → ((q : Ab) → ι q ∈ᵗ Wv′) → (t : Term Ab n) → IsTmV Wv′ (ct t) (# n)
    tmV Wv′ into (con q) = ∣ inl (ι q , (refl , into q)) ∣♯
    tmV {n} Wv′ into (var i) = ∣ inr (# (toℕ i) , (refl , #mono (toℕ i) n (toℕ<n i))) ∣♯
```

<!--en-->
**Lemma** (`ι∈w`{.Agda}) The denotation of every name belongs to the constants slot, as in the previous module.
<!--zh-->
**引理** (`ι∈w`{.Agda}) 每个名字的指称都属于常元槽，与前一个模块相同。
<!--ja-->
**補題** (`ι∈w`{.Agda}) すべての名前の表示は定数のスロットに属する。前のモジュールと同じである。
<!--/-->

```agda
    ι∈w : (q : Ab) → ι q ∈ᵗ Wv
    ι∈w q = subst (λ u → ι q ∈ᵗ u) (sym qw) (ι∈ q)
```

<!--en-->
**Lemma** (`mem`{.Agda}) The key of every formula over the alphabet belongs to the code slot. By the construction of `AllCodes W`{.Agda}, the key belongs to that set, and the hypothesis `qC`{.Agda} transports the membership to `Cv`{.Agda}.
<!--zh-->
**引理** (`mem`{.Agda}) 以该字母表为常元的每条公式的键都属于码槽。由 `AllCodes W`{.Agda} 的构造，该键属于这个集合，假设 `qC`{.Agda} 再把成员关系传输到 `Cv`{.Agda}。
<!--ja-->
**補題** (`mem`{.Agda}) アルファベット上のすべての論理式の鍵は、符号のスロットに属する。`AllCodes W`{.Agda} の構成によりその鍵はこの集合に属し、仮定 `qC`{.Agda} が所属を `Cv`{.Agda} へ輸送する。
<!--/-->

```agda
    mem : ∀ {n} (ψ : Formula Ab n) → (keyS W ψ) .fst ∈ᵗ Cv
    mem ψ = subst (λ u → (keyS W ψ) .fst ∈ᵗ u) (sym qC) (key∈AllCodes W ψ)
```

<!--en-->
**Lemma** (`entry∈`{.Agda}) The canonical entry of every number belongs to the tower slot. The tower of `W`{.Agda} contains it by `Tower.tower-in′`{.Agda}, and the hypothesis `qE`{.Agda} transports the membership to `Ev`{.Agda}.
<!--zh-->
**引理** (`entry∈`{.Agda}) 每个数的典范条目都属于塔槽。`W`{.Agda} 的塔由 `Tower.tower-in′`{.Agda} 含有它，假设 `qE`{.Agda} 再把成员关系传输到 `Ev`{.Agda}。
<!--ja-->
**補題** (`entry∈`{.Agda}) すべての数の正準な項目は、塔のスロットに属する。`W`{.Agda} の塔は `Tower.tower-in′`{.Agda} によりそれを含み、仮定 `qE`{.Agda} が所属を `Ev`{.Agda} へ輸送する。
<!--/-->

```agda
    entry∈ : (n : ℕ) → pr (# n) ((envSet W n) .fst) ∈ᵗ Ev
    entry∈ n = subst (λ u → pr (# n) ((envSet W n) .fst) ∈ᵗ u) (sym qE) (Tower.tower-in′ W n)
```

<!--en-->
**Construction** (`tm`{.Agda}) The term reading for the alphabet is the instance of `tmV`{.Agda} at the constants slot.
<!--zh-->
**构造** (`tm`{.Agda}) 字母表上的词项读取，是 `tmV`{.Agda} 在常元槽处的实例。
<!--ja-->
**構成** (`tm`{.Agda}) アルファベット上の項の読解は、定数のスロットでの `tmV`{.Agda} の具体化である。
<!--/-->

```agda
    tm : ∀ {n} (t : Term Ab n) → IsTmV Wv (ct t) (# n)
    tm = tmV Wv ι∈w
```

<!--en-->
**Lemma** (`keyOf`{.Agda}) Every formula determines a legitimate tagged payload at its own arity. The proof follows the structure of the formula and gives the tag and the payload explicitly. The atomic formulas, membership with the tag zero and equality with the tag one, combine the legal codes of their two terms, and conjunction and disjunction, with the tags two and three, combine the memberships of the keys of the two subformulas.
<!--zh-->
**引理** (`keyOf`{.Agda}) 每条公式在它自己的元数处都决定一个合法的带标签载荷。证明沿公式的结构进行，并显式给出标签与载荷。原子公式，即标签为零的成员关系与标签为一的等词，把两个词项的合法码组合起来；合取与析取，标签为二和三，把两个子公式的键的成员关系组合起来。
<!--ja-->
**補題** (`keyOf`{.Agda}) すべての論理式は、自身のアリティで正当なタグ付きのペイロードを定める。証明は論理式の構造に沿い、タグとペイロードを明示的に与える。原子論理式、すなわちタグ零の所属とタグ一の等号は二つの項の正当な符号を組み合わせ、タグ二と三の連言と選言は二つの部分論理式の鍵の所属を組み合わせる。
<!--/-->

```agda
    keyOf : ∀ {n} (ψ : Formula Ab n) → Key (# n) (cd ψ)
    keyOf (t ∈̇ u) = ∣ f0 , pr (ct t) (ct u) , (refl , ∣ ct t , ct u , (refl , (tm t , tm u)) ∣♯) ∣♯
    keyOf (t ≐ u) = ∣ f1 , pr (ct t) (ct u) , (refl , ∣ ct t , ct u , (refl , (tm t , tm u)) ∣♯) ∣♯
    keyOf (a ∧̇ b) = ∣ f2 , pr (cd a) (cd b) , (refl , ∣ cd a , cd b , (refl , (mem a , mem b)) ∣♯) ∣♯
    keyOf (a ∨̇ b) = ∣ f3 , pr (cd a) (cd b) , (refl , ∣ cd a , cd b , (refl , (mem a , mem b)) ∣♯) ∣♯
```

<!--en-->
Implication, with the tag four, repeats the pairing. Falsity, with the tag five, carries the payload zero with its definitional equation. The two unbounded quantifiers, with the tags six and seven, wrap the key of the body at the successor arity, with no term requirement. The bounded universal quantifier, with the tag eight, begins the cases with a bounding term.
<!--zh-->
蕴涵，标签四，重复这一配对。「假」，标签五，带着零载荷及其定义性等式。两个无界量词，标签六与七，包裹后继元数处主体的键，没有词项要求。有界全称量词，标签八，开始带界项的情形。
<!--ja-->
含意はタグ四で、同じ対を繰り返す。偽はタグ五で、ペイロード零とその定義による等式をもつ。二つの非有界量化子はタグ六と七で、後者のアリティでの本体の鍵を包み、項への要求はない。有界全称量化子はタグ八で、限定する項をもつ場合が始まる。
<!--/-->

```agda
    keyOf (a ⇒̇ b) = ∣ f4 , pr (cd a) (cd b) , (refl , ∣ cd a , cd b , (refl , (mem a , mem b)) ∣♯) ∣♯
    keyOf ⊥̇ = ∣ f5 , # 0 , (refl , refl) ∣♯
    keyOf (∃̇ a) = ∣ f6 , cd a , (refl , mem a) ∣♯
    keyOf (∀̇ a) = ∣ f7 , cd a , (refl , mem a) ∣♯
    keyOf (∀̇∈ t a) = ∣ f8 , pr (ct t) (cd a) , (refl , ∣ ct t , cd a , (refl , (tm t , mem a)) ∣♯) ∣♯
```

<!--en-->
The bounded quantifiers pair the legal code of the bounding term with the key of the body. The bounded existential quantifier, with the tag nine, completes the recursion: `keyOf ψ`{.Agda} is a legitimate tagged payload for every formula `ψ`{.Agda}, at the arity of `ψ`{.Agda}.
<!--zh-->
有界量词把界项的合法码与主体的键配成对。有界存在量词，标签九，完成了递归：对每条公式 `ψ`{.Agda}，`keyOf ψ`{.Agda} 都是它自己的元数处的合法带标签载荷。
<!--ja-->
有界量化子は、限定する項の正当な符号と本体の鍵を対にする。タグ九の有界存在量化子で再帰が完成する。すべての論理式 `ψ`{.Agda} について、`keyOf ψ`{.Agda} は `ψ`{.Agda} のアリティでの正当なタグ付きのペイロードである。
<!--/-->

```agda
    keyOf (∃̇∈ t a) = ∣ f9 , pr (ct t) (cd a) , (refl , ∣ ct t , cd a , (refl , (tm t , mem a)) ∣♯) ∣♯
```

<!--en-->
**Lemma** (`shape`{.Agda}) The shape half of the description holds. For a member `c`{.Agda} of the code slot, the construction of `AllCodes W`{.Agda} gives, merely, a formula `ψ`{.Agda} at an arity `n`{.Agda} whose key is `c`{.Agda}. Then the tower entry is the canonical one, by `entry∈`{.Agda}, the payload is the code of `ψ`{.Agda}, and `keyOf ψ`{.Agda} is the key. The shape reader `shape-in`{.Agda} is fed these data member by member.
<!--zh-->
**引理** (`shape`{.Agda}) 描述的形状部分成立。对码槽的成员 `c`{.Agda}，`AllCodes W`{.Agda} 的构造仅仅给出某个元数 `n`{.Agda} 处的公式 `ψ`{.Agda}，其键就是 `c`{.Agda}。那么塔的条目是典范条目，由 `entry∈`{.Agda} 保证，载荷是 `ψ`{.Agda} 的码，而 `keyOf ψ`{.Agda} 就是那个键。形状读取 `shape-in`{.Agda} 逐个成员地接收这些数据。
<!--ja-->
**補題** (`shape`{.Agda}) 記述の形の部分が成り立つ。符号のスロットの要素 `c`{.Agda} に対して、`AllCodes W`{.Agda} の構成は、単に存在する形で、あるアリティ `n`{.Agda} の論理式 `ψ`{.Agda} で、その鍵が `c`{.Agda} であるものを与える。このとき塔の項目は `entry∈`{.Agda} により正準な項目であり、ペイロードは `ψ`{.Agda} の符号で、`keyOf ψ`{.Agda} が鍵である。形の読解 `shape-in`{.Agda} は、これらのデータを要素ごとに受け取る。
<!--/-->

```agda
    shape : ⟨ γ ⊨̃ shapeAt C w E N ⟩♯
    shape = ShapeRead.shape-in C w E N γ tg (λ c c∈ → map♯
      (λ { (n , ψ , e) → # n , (envSet W n) .fst , cd ψ , (entry∈ n , (e , keyOf ψ)) })
      (AllCodes-out W c (subst (λ u → c .fst ∈ᵗ u) qC c∈)))
```

<!--en-->
**Lemma** (`decodeAt`{.Agda}) Let a member `c`{.Agda} of the code slot be the pair of the numeral of `n`{.Agda} with a set `z`{.Agda}. Then there merely exists a formula `ψ`{.Agda} of arity exactly `n`{.Agda} with `z`{.Agda} equal to the code of `ψ`{.Agda}. The payload is recovered as a formula only after the outer numeral has fixed its arity.

**Proof** The construction of `AllCodes W`{.Agda} gives, merely, a formula `ψ₁`{.Agda} at some arity `n₁`{.Agda} whose key is `c`{.Agda}. We act on it with `map♯`{.Agda}, and compare the two decompositions of `c`{.Agda} by pair injectivity.
<!--zh-->
**引理** (`decodeAt`{.Agda}) 设码槽的成员 `c`{.Agda} 是 `n`{.Agda} 的数码与某个集合 `z`{.Agda} 的有序对。那么仅仅存在一条元数恰为 `n`{.Agda} 的公式 `ψ`{.Agda}，使 `z`{.Agda} 等于 `ψ`{.Agda} 的码。只有在外层数码确定了元数之后，才能把载荷恢复成公式。

**证明** `AllCodes W`{.Agda} 的构造仅仅给出某个元数 `n₁`{.Agda} 处的公式 `ψ₁`{.Agda}，其键是 `c`{.Agda}。我们用 `map♯`{.Agda} 作用于它，并用有序对的单射性比较 `c`{.Agda} 的两种分解。
<!--ja-->
**補題** (`decodeAt`{.Agda}) コード用スロットの要素 `c`{.Agda} が `n`{.Agda} の数項と集合 `z`{.Agda} の順序対であるとする。このとき、アリティがちょうど `n`{.Agda} の論理式 `ψ`{.Agda} で、`z`{.Agda} が `ψ`{.Agda} の符号に等しいものが単に存在する。ペイロードが論理式として取り戻されるのは、外側の数項がアリティを定めた後に限られる。

**証明** `AllCodes W`{.Agda} の構成は、単に存在する形で、あるアリティ `n₁`{.Agda} の論理式 `ψ₁`{.Agda} で、その鍵が `c`{.Agda} のものを与える。それに `map♯`{.Agda} を作用させ、`c`{.Agda} の二つの分解を順序対の単射性で比べる。
<!--/-->

```agda
    decodeAt : (c : S) → c .fst ∈ᵗ Cv → (n : ℕ) (z : V♯) → c .fst ≡ pr (# n) z
             → ∥ Σ[ ψ ∶ Formula Ab n ] (z ≡ cd ψ) ∥♯[ ℓ ]
    decodeAt c c∈ n z e = map♯
      (λ { (n₁ , ψ₁ , e₁) →
        let q = pr-inj (sym e₁ ∙ e)
```

<!--en-->
The pair injectivity gives an equation of the arities, which `#-inj′`{.Agda} turns into an equation of numbers, and an equation of the payloads. The formula `ψ₁`{.Agda} is transported to the arity `n`{.Agda} along the first, and `cd-subst`{.Agda} says that its code is unchanged. The second then identifies the payload with that code.
<!--zh-->
有序对的单射性给出元数的等式和载荷的等式，前者由 `#-inj′`{.Agda} 变成数的等式。公式 `ψ₁`{.Agda} 沿第一个等式传输到元数 `n`{.Agda}，`cd-subst`{.Agda} 说它的码不变。第二个等式再把载荷等同于这个码。
<!--ja-->
順序対の単射性が、アリティの等式とペイロードの等式を与える。アリティの等式は `#-inj′`{.Agda} で数の等式になる。論理式 `ψ₁`{.Agda} をアリティの等式に沿ってアリティ `n`{.Agda} へ輸送し、`cd-subst`{.Agda} がその符号が変わらないことを述べる。ペイロードの等式がペイロードをその符号と同一視する。
<!--/-->

```agda
            nq = #-inj′ (q .fst)
        in subst (Formula Ab) nq ψ₁ , (sym (q .snd) ∙ sym (cd-subst nq ψ₁)) })
      (AllCodes-out W c (subst (λ u → c .fst ∈ᵗ u) qC c∈))
```

<!--en-->
**Definition** (`TmDec`{.Agda}) The statement `TmDec Nx bound`{.Agda} says that every member `x`{.Agda} of a set `bound`{.Agda} is merely the payload of a term code under the tag `Nx`{.Agda}: there is a term `t`{.Agda} whose code is the pair of the numeral of `Nx`{.Agda} with `x`{.Agda}. It is a sheaf existential, so the term is not chosen.
<!--zh-->
**定义** (`TmDec`{.Agda}) 断言 `TmDec Nx bound`{.Agda} 说，集合 `bound`{.Agda} 的每个成员 `x`{.Agda} 都仅仅是标签 `Nx`{.Agda} 下某个词项码的载荷：有词项 `t`{.Agda}，其码是 `Nx`{.Agda} 的数码与 `x`{.Agda} 的有序对。这是层化存在量化，所以词项没有被选定。
<!--ja-->
**定義** (`TmDec`{.Agda}) 主張 `TmDec Nx bound`{.Agda} は、集合 `bound`{.Agda} の各要素 `x`{.Agda} が、単にタグ `Nx`{.Agda} の下の項の符号のペイロードであることを述べる。符号が `Nx`{.Agda} の数項と `x`{.Agda} の順序対である項 `t`{.Agda} が存在する。これは層化存在量化なので、項は選ばれない。
<!--/-->

```agda
    TmDec : ∀ {n} → Fin 10 → V♯ → Type (ℓ-suc ℓ)
    TmDec {n} Nx bound = (x : V♯) → x ∈ᵗ bound → ∥ Σ[ t ∶ Term Ab n ] (ct t ≡ pr (# (toℕ Nx)) x) ∥♯[ ℓ ]
```

<!--en-->
**Lemma** (`conDec`{.Agda}) Every member of the constants slot decodes under the tag zero. A member is the denotation of a name, by the fiber of the embedding, and the constant term of that name has the wanted code.
<!--zh-->
**引理** (`conDec`{.Agda}) 常元槽的每个成员都在标签零下解码。成员是某个名字的指称，这由嵌入的纤维给出，该名字的常元词项就具有所需的码。
<!--ja-->
**補題** (`conDec`{.Agda}) 定数のスロットのすべての要素は、タグ零の下で復号される。要素は埋め込みのファイバーにより、ある名前の表示であり、その名前の定数の項が求める符号をもつ。
<!--/-->

```agda
    conDec : ∀ {n} → TmDec {n} f0 Wv
    conDec x x∈ = ∣ con (fib .fst) , cong (pr (# 0)) (fib .snd) ∣♯
      where
      fib : Σ[ q ∶ Ab ] (ι q ≡ x)
      fib = ∈-asFiber {z = x} {v = W .fst} (subst (λ u → x ∈ᵗ u) qw x∈)
```

<!--en-->
**Lemma** (`varDec`{.Agda}) Every member of a set equal to the numeral of `n`{.Agda} decodes under the tag one. Such a member is the numeral of a number `j`{.Agda} below `n`{.Agda}, by `∈#-elim`{.Agda}, which `fromℕ'`{.Agda} converts into a valid index, and `toFromId'`{.Agda} gives the round trip.
<!--zh-->
**引理** (`varDec`{.Agda}) 等于 `n`{.Agda} 的数码的集合，其每个成员都在标签一下解码。这样的成员由 `∈#-elim`{.Agda} 是某个低于 `n`{.Agda} 的数 `j`{.Agda} 的数码，`fromℕ'`{.Agda} 把 `j`{.Agda} 变成合法下标，`toFromId'`{.Agda} 给出往返等式。
<!--ja-->
**補題** (`varDec`{.Agda}) `n`{.Agda} の数項に等しい集合のすべての要素は、タグ一の下で復号される。そのような要素は、`∈#-elim`{.Agda} により `n`{.Agda} より小さいある数 `j`{.Agda} の数項であり、`fromℕ'`{.Agda} が `j`{.Agda} を正しい添字に変え、`toFromId'`{.Agda} が往復の等式を与える。
<!--/-->

```agda
    varDec : (n : ℕ) (A : V♯) → A ≡ # n → TmDec {n} f1 A
    varDec n A qa x x∈ = map♯
      (λ { (j , (p , ex)) → var (fromℕ' n j p) , cong (pr (# 1)) (cong #_ (toFromId' n j p) ∙ sym ex) })
      (∈#-elim n x (subst (λ u → x ∈ᵗ u) qa x∈))
```

<!--en-->
The closure clauses are proved at one entry of the tower. The nested module below fixes an entry `q`{.Agda} of the tower, its two coordinates `ar`{.Agda} and `F`{.Agda}, the container `s`{.Agda} that holds them, and a number `n`{.Agda} with the equation `qa`{.Agda} that identifies the arity with the numeral of `n`{.Agda}. The context `δ4`{.Agda} holds exactly these four entries on top of `γ`{.Agda}, and `A`{.Agda} is the arity.
<!--zh-->
封闭子句在塔的一个条目处证明。下面的嵌套模块固定塔的一个条目 `q`{.Agda}、它的两个坐标 `ar`{.Agda} 与 `F`{.Agda}、容纳它们的容器 `s`{.Agda}，以及一个数 `n`{.Agda} 与等式 `qa`{.Agda}，后者把元数等同于 `n`{.Agda} 的数码。语境 `δ4`{.Agda} 恰好在 `γ`{.Agda} 之上保存这四项，`A`{.Agda} 是元数。
<!--ja-->
閉性の節は、塔の一つの項目で証明する。次の入れ子のモジュールは、塔の項目 `q`{.Agda}、その二つの座標 `ar`{.Agda} と `F`{.Agda}、それらを保持する容器 `s`{.Agda}、数 `n`{.Agda} と、アリティを `n`{.Agda} の数項と同一視する等式 `qa`{.Agda} を固定する。文脈 `δ4`{.Agda} は、`γ`{.Agda} の上にちょうどこの四つの項目を保持し、`A`{.Agda} がアリティである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
    module At (q : S) (q∈ : q .fst ∈ᵗ Ev) (ar F s : S) (n : ℕ) (qa : ar .fst ≡ # n) where
```
</summary>
<div class="submodule-fold-content">

```agda
      private
        δ4 : Vec S (4 + m)
        δ4 = F ∷ ar ∷ s ∷ q ∷ γ
        A = ar .fst
```

<!--en-->
Within this fixed context, `CR`{.Agda} turns the satisfaction of each closure clause into the corresponding closure property, and `Cl`{.Agda} supplies the clauses themselves.
<!--zh-->
在这个固定的语境中，`CR`{.Agda} 把每条封闭子句的满足关系变成对应的封闭性质，`Cl`{.Agda} 则提供子句本身。
<!--ja-->
この固定された文脈で、`CR`{.Agda} は各閉性の節の充足を対応する閉性の性質に変え、`Cl`{.Agda} は節そのものを与える。
<!--/-->

```agda
        module CR = CloseRead C w N δ4 tg
        module Cl = Close C w N
```

<!--en-->
**Lemma** (`in-key`{.Agda}) Canonical membership transports along an equality. If a set `x`{.Agda} is equal to the underlying set of the key of a formula `ψ`{.Agda}, then `x`{.Agda} belongs to `Cv`{.Agda}, because the key of `ψ`{.Agda} does, by `mem`{.Agda}.
<!--zh-->
**引理** (`in-key`{.Agda}) 典范的成员关系沿等式传输。若集合 `x`{.Agda} 等于公式 `ψ`{.Agda} 之键的底层集合，则 `x`{.Agda} 属于 `Cv`{.Agda}，因为由 `mem`{.Agda}，`ψ`{.Agda} 的键属于 `Cv`{.Agda}。
<!--ja-->
**補題** (`in-key`{.Agda}) 正準な所属は等式に沿って輸送される。集合 `x`{.Agda} が論理式 `ψ`{.Agda} の鍵の基礎となる集合に等しいなら、`mem`{.Agda} により `ψ`{.Agda} の鍵が `Cv`{.Agda} に属するので、`x`{.Agda} も `Cv`{.Agda} に属する。
<!--/-->

```agda
        in-key : ∀ {k} (ψ : Formula Ab k) (x : V♯) → x ≡ (keyS W ψ) .fst → x ∈ᵗ Cv
        in-key ψ x e = subst (λ u → u ∈ᵗ Cv) (sym e) (mem ψ)
```

<!--en-->
**Definition** (`TmAt`{.Agda}) The type `TmAt Nx x`{.Agda} is a term `t`{.Agda} of the arity `n`{.Agda} together with an equation saying that its code is the pair of the numeral of `Nx`{.Agda} with `x`{.Agda}. Unlike `TmDec`{.Agda}, this local type keeps the term as data.
<!--zh-->
**定义** (`TmAt`{.Agda}) 类型 `TmAt Nx x`{.Agda} 是元数 `n`{.Agda} 的词项 `t`{.Agda}，连同一个等式，说它的码是 `Nx`{.Agda} 的数码与 `x`{.Agda} 的有序对。与 `TmDec`{.Agda} 不同，这个局部类型把词项保留为数据。
<!--ja-->
**定義** (`TmAt`{.Agda}) 型 `TmAt Nx x`{.Agda} は、アリティ `n`{.Agda} の項 `t`{.Agda} と、その符号が `Nx`{.Agda} の数項と `x`{.Agda} の順序対であるという等式の組である。`TmDec`{.Agda} と異なり、この局所的な型は項をデータとして保つ。
<!--/-->

```agda
        TmAt : (Nx : Fin 10) (x : V♯) → Type (ℓ-suc ℓ)
        TmAt Nx x = Σ[ t ∶ Term Ab n ] (ct t ≡ pr (# (toℕ Nx)) x)
```

<!--en-->
**Definition** (`FoAt`{.Agda}) Similarly, `FoAt k z`{.Agda} is a formula `ψ`{.Agda} of the arity `k`{.Agda} together with the equation of `z`{.Agda} with its code. It keeps both the formula and the equation.
<!--zh-->
**定义** (`FoAt`{.Agda}) 类似地，`FoAt k z`{.Agda} 是元数 `k`{.Agda} 的公式 `ψ`{.Agda}，连同 `z`{.Agda} 等于它的码的等式。它同时保留公式与等式。
<!--ja-->
**定義** (`FoAt`{.Agda}) 同様に、`FoAt k z`{.Agda} は、アリティ `k`{.Agda} の論理式 `ψ`{.Agda} と、`z`{.Agda} がその符号に等しいという等式の組である。論理式と等式の両方を保つ。
<!--/-->

```agda
        FoAt : (k : ℕ) (z : V♯) → Type (ℓ-suc ℓ)
        FoAt k z = Σ[ ψ ∶ Formula Ab k ] (z ≡ cd ψ)
```

<!--en-->
**Construction** (`atomIn`{.Agda}) The atomic closure clause is proved from the decoding of its two bounds. The construction takes the outer tag `k`{.Agda}, the term tags `Nx`{.Agda} and `Ny`{.Agda}, the bounds `X`{.Agda} and `Y`{.Agda}, a constructor `op`{.Agda} of atomic formulas with the equation of its code, and a decoder for each bound. It returns the satisfaction of the clause.
<!--zh-->
**构造** (`atomIn`{.Agda}) 原子封闭子句由其两个界的解码证明。该构造接受外层标签 `k`{.Agda}、词项标签 `Nx`{.Agda} 与 `Ny`{.Agda}、界 `X`{.Agda} 与 `Y`{.Agda}、一个原子公式构造子 `op`{.Agda} 及其码的等式，以及每个界的解码器。它返回该子句的满足关系。
<!--ja-->
**構成** (`atomIn`{.Agda}) 原子の閉性の節は、二つの上界の復号から証明される。この構成は、外側のタグ `k`{.Agda}、項のタグ `Nx`{.Agda} と `Ny`{.Agda}、上界 `X`{.Agda} と `Y`{.Agda}、原子論理式の構成子 `op`{.Agda} とその符号の等式、各上界の復号器を取り、節の充足を返す。
<!--/-->

```agda
        atomIn : (k Nx Ny : Fin 10) (X : Fin (4 + m)) (Y : Fin (5 + m))
               → (op : Term Ab n → Term Ab n → Formula Ab n)
               → ((t u : Term Ab n) → cd (op t u) ≡ pr (# (toℕ k)) (pr (ct t) (ct u)))
               → TmDec Nx ((lookup X δ4) .fst) → ((x : S) → TmDec Ny ((lookup Y (x ∷ δ4)) .fst))
               → ⟨ δ4 ⊨̃ Cl.atomClose k Nx Ny X Y ⟩♯
```

<!--en-->
**Proof** The reading `atomClose-in`{.Agda} reduces the clause to the closure property for all `x`{.Agda} and `y`{.Agda} in the bounds. For such `x`{.Agda} and `y`{.Agda}, the two decoders give the terms, merely: `d1`{.Agda} for the first coordinate and `d2`{.Agda} for the second.
<!--zh-->
**证明** 读取 `atomClose-in`{.Agda} 把该子句化为：对界中所有的 `x`{.Agda} 与 `y`{.Agda} 成立的封闭性质。对这样的 `x`{.Agda} 与 `y`{.Agda}，两个解码器仅仅给出词项：`d1`{.Agda} 对应第一个坐标，`d2`{.Agda} 对应第二个。
<!--ja-->
**証明** 読解 `atomClose-in`{.Agda} は、節を上界のすべての `x`{.Agda} と `y`{.Agda} についての閉性の性質に帰着させる。そのような `x`{.Agda} と `y`{.Agda} について、二つの復号器が単に項を与える。第一座標には `d1`{.Agda}、第二座標には `d2`{.Agda} である。
<!--/-->

```agda
        atomIn k Nx Ny X Y op code dx dy = CR.atomClose-in k Nx Ny X Y (λ x y x∈ y∈ →
          let d1 : ∥ TmAt Nx (x .fst) ∥♯[ ℓ ]
              d1 = dx (x .fst) x∈
              d2 : ∥ TmAt Ny (y .fst) ∥♯[ ℓ ]
              d2 = dy x (y .fst) y∈
```

<!--en-->
The set `G`{.Agda} is the candidate atomic key built from the arity, the atomic tag and the two coded coordinates. Membership in `Cv`{.Agda} is a null proposition, so `recΩ`{.Agda} eliminates the two sheaf existentials, `d1`{.Agda} first and then `d2`{.Agda}, into the goal `G ∈ Cv`{.Agda}.
<!--zh-->
集合 `G`{.Agda} 是由元数、原子标签和两个已编码坐标拼成的候选原子键。属于 `Cv`{.Agda} 是零化命题，所以用 `recΩ`{.Agda} 把两个层化存在量化，先是 `d1`{.Agda}，再是 `d2`{.Agda}，消去到目标 `G ∈ Cv`{.Agda} 中。
<!--ja-->
集合 `G`{.Agda} は、アリティ、原子のタグ、二つの符号化された座標から作る候補の原子の鍵である。`Cv`{.Agda} への所属は零化命題なので、`recΩ`{.Agda} が二つの層化存在量化を、まず `d1`{.Agda}、次に `d2`{.Agda} の順に、目標 `G ∈ Cv`{.Agda} へ除去する。
<!--/-->

```agda
              G : V♯
              G = pr A (pr (# (toℕ k)) (pr (pr (# (toℕ Nx)) (x .fst)) (pr (# (toℕ Ny)) (y .fst))))
          in recΩ (G ∈ Cv)
            (λ { (t , et) → recΩ (G ∈ Cv)
              (λ { (u , eu) → in-key (op t u) G
```

<!--en-->
With the terms `t`{.Agda} and `u`{.Agda} in hand, the equation is assembled in three layers. The hypothesis `qa`{.Agda} aligns the outer arity, the two term-code equations align the paired payload, and the equation `code`{.Agda} for the constructor aligns the atomic tag. Then `in-key`{.Agda} gives the membership of `G`{.Agda} in `Cv`{.Agda}.
<!--zh-->
有了词项 `t`{.Agda} 与 `u`{.Agda}，等式分三层装配。假设 `qa`{.Agda} 对齐外层元数，两个词项码的等式对齐成对的载荷，构造子的等式 `code`{.Agda} 对齐原子标签。然后 `in-key`{.Agda} 给出 `G`{.Agda} 属于 `Cv`{.Agda}。
<!--ja-->
項 `t`{.Agda} と `u`{.Agda} が手に入ると、等式は三段で組み立てられる。仮定 `qa`{.Agda} が外側のアリティを揃え、二つの項の符号の等式が対のペイロードを揃え、構成子の等式 `code`{.Agda} が原子のタグを揃える。そして `in-key`{.Agda} が `G`{.Agda} の `Cv`{.Agda} への所属を与える。
<!--/-->

```agda
                (cong₂ pr qa (cong (pr (# (toℕ k))) (cong₂ pr (sym et) (sym eu)) ∙ sym (code t u))) })
              d2 })
            d1)
```

<!--en-->
**Construction** (`binIn`{.Agda}) The binary closure clause for a tag `k`{.Agda} is proved from a constructor `op`{.Agda} of formulas of the arity `n`{.Agda} with the equation of its code. Both immediate subformulas have the same arity as the compound, so the construction needs no decoder for terms.
<!--zh-->
**构造** (`binIn`{.Agda}) 标签 `k`{.Agda} 的二元封闭子句，由元数 `n`{.Agda} 的公式构造子 `op`{.Agda} 及其码的等式证明。两个直接子公式的元数与复合公式相同，所以该构造不需要词项的解码器。
<!--ja-->
**構成** (`binIn`{.Agda}) タグ `k`{.Agda} の二項の閉性の節は、アリティ `n`{.Agda} の論理式の構成子 `op`{.Agda} とその符号の等式から証明される。二つの直接の部分論理式は合成された論理式と同じアリティなので、この構成は項の復号器を必要としない。
<!--/-->

```agda
        binIn : (k : Fin 10) (op : Formula Ab n → Formula Ab n → Formula Ab n)
              → ((a b : Formula Ab n) → cd (op a b) ≡ pr (# (toℕ k)) (pr (cd a) (cd b)))
              → ⟨ δ4 ⊨̃ Cl.binClose k ⟩♯
        binIn k op code = CR.binClose-in k (λ c₁ c₂ a b c₁∈ c₂∈ e₁ e₂ →
          let d1 : ∥ FoAt n (a .fst) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The reading `binClose-in`{.Agda} reduces the clause to the closure property for two members `c₁`{.Agda} and `c₂`{.Agda} of `Cv`{.Agda}. The hypotheses present their keys with the first component `A`{.Agda}, which `qa`{.Agda} aligns with the numeral of `n`{.Agda}. Then `decodeAt`{.Agda} recovers each payload as the code of a formula of the arity `n`{.Agda}.
<!--zh-->
**证明** 读取 `binClose-in`{.Agda} 把该子句化为关于 `Cv`{.Agda} 的两个成员 `c₁`{.Agda} 与 `c₂`{.Agda} 的封闭性质。假设用第一分量 `A`{.Agda} 呈现它们的键，`qa`{.Agda} 把它与 `n`{.Agda} 的数码对齐。然后 `decodeAt`{.Agda} 把每个载荷恢复成元数 `n`{.Agda} 的公式的码。
<!--ja-->
**証明** 読解 `binClose-in`{.Agda} は、節を `Cv`{.Agda} の二つの要素 `c₁`{.Agda} と `c₂`{.Agda} についての閉性の性質に帰着させる。仮定はそれらの鍵を第一成分 `A`{.Agda} で提示し、`qa`{.Agda} がそれを `n`{.Agda} の数項と揃える。続いて `decodeAt`{.Agda} が各ペイロードを、アリティ `n`{.Agda} の論理式の符号として取り戻す。
<!--/-->

```agda
              d1 = decodeAt c₁ c₁∈ n (a .fst) (e₁ ∙ cong (λ v → pr v (a .fst)) qa)
              d2 : ∥ FoAt n (b .fst) ∥♯[ ℓ ]
              d2 = decodeAt c₂ c₂∈ n (b .fst) (e₂ ∙ cong (λ v → pr v (b .fst)) qa)
              G : V♯
              G = pr A (pr (# (toℕ k)) (pr (a .fst) (b .fst)))
```

<!--en-->
The set `G`{.Agda} is the composite key assembled from the arity, the connective tag and the two payloads. Eliminating the two sheaf existentials with `recΩ`{.Agda} reduces the goal to genuine formulas `ψ₁`{.Agda} and `ψ₂`{.Agda}. Their code equations identify `G`{.Agda} with the key of `op ψ₁ ψ₂`{.Agda}, so `in-key`{.Agda} establishes the required membership.
<!--zh-->
集合 `G`{.Agda} 是由元数、联结词标签和两个载荷拼成的复合键。用 `recΩ`{.Agda} 消去两个层化存在量化，目标就化为真正的公式 `ψ₁`{.Agda} 与 `ψ₂`{.Agda}。它们的码等式把 `G`{.Agda} 等同于 `op ψ₁ ψ₂`{.Agda} 的键，于是 `in-key`{.Agda} 确立所需的成员关系。
<!--ja-->
集合 `G`{.Agda} は、アリティ、結合子のタグ、二つのペイロードから組み立てた合成の鍵である。`recΩ`{.Agda} で二つの層化存在量化を除去すると、目標は本物の論理式 `ψ₁`{.Agda} と `ψ₂`{.Agda} についてのものになる。それらの符号の等式が `G`{.Agda} を `op ψ₁ ψ₂`{.Agda} の鍵と同一視し、`in-key`{.Agda} が求める所属を確立する。
<!--/-->

```agda
          in recΩ (G ∈ Cv)
            (λ { (ψ₁ , ea) → recΩ (G ∈ Cv)
              (λ { (ψ₂ , eb) → in-key (op ψ₁ ψ₂) G
                (cong₂ pr qa (cong (pr (# (toℕ k))) (cong₂ pr ea eb) ∙ sym (code ψ₁ ψ₂))) })
              d2 })
```

<!--en-->
The outer elimination takes the first decoding `d1`{.Agda}, and the inner one is applied to `d2`{.Agda}.
<!--zh-->
外层消去接收第一个解码 `d1`{.Agda}，内层消去则作用于 `d2`{.Agda}。
<!--ja-->
外側の除去は一つ目の復号 `d1`{.Agda} を取り、内側の除去は `d2`{.Agda} に適用される。
<!--/-->

```agda
            d1)
```

<!--en-->
**Construction** (`conIn`{.Agda}) Falsity has no subformula. Given a formula `c₀`{.Agda} of the arity `n`{.Agda} whose code is the pair of the tag numeral with zero, the clause is proved by `conClose-in`{.Agda} once the recorded arity and the tag are aligned with the key of `c₀`{.Agda}, which `in-key`{.Agda} places in the domain.
<!--zh-->
**构造** (`conIn`{.Agda}) 对「假」而言，没有子公式。给定元数 `n`{.Agda} 的公式 `c₀`{.Agda}，其码是该标签数码与零的有序对，那么只要把所记录的元数和标签与 `c₀`{.Agda} 的键对齐，该子句就由 `conClose-in`{.Agda} 证明，`c₀`{.Agda} 的键由 `in-key`{.Agda} 放入定义域。
<!--ja-->
**構成** (`conIn`{.Agda}) 偽は部分論理式をもたない。コードがタグの数項と零の順序対であるアリティ `n`{.Agda} の論理式 `c₀`{.Agda} が与えられると、記録されたアリティとタグを `c₀`{.Agda} の鍵と揃えた上で、節は `conClose-in`{.Agda} から証明される。`c₀`{.Agda} の鍵は `in-key`{.Agda} が定義域に入れる。
<!--/-->

```agda
        conIn : (k : Fin 10) (c₀ : Formula Ab n) → cd c₀ ≡ pr (# (toℕ k)) (# 0) → ⟨ δ4 ⊨̃ Cl.conClose k ⟩♯
        conIn k c₀ code = CR.conClose-in k (in-key c₀ (pr A (pr (# (toℕ k)) (# 0))) (cong₂ pr qa (sym code)))
```

<!--en-->
**Construction** (`quIn`{.Agda}) Binding one variable changes the arity of the body from `n`{.Agda} to `suc n`{.Agda}. The unbounded quantifier clause for a tag `k`{.Agda} is therefore proved from a constructor `op`{.Agda} that takes a formula of the arity `suc n`{.Agda} to one of the arity `n`{.Agda}, with the equation of its code.

**Proof** The reading `quClose-in`{.Agda} gives a member `c₁`{.Agda} whose arity is the successor of `A`{.Agda}. The decoder `decodeAt`{.Agda} recovers a formula body of exactly the arity `suc n`{.Agda}.
<!--zh-->
**构造** (`quIn`{.Agda}) 约束一个变元，使主体的元数从 `n`{.Agda} 变为 `suc n`{.Agda}。因此标签 `k`{.Agda} 的无界量词封闭子句，由一个把元数 `suc n`{.Agda} 的公式变成元数 `n`{.Agda} 的公式的构造子 `op`{.Agda} 及其码的等式证明。

**证明** 读取 `quClose-in`{.Agda} 给出一个成员 `c₁`{.Agda}，其元数是 `A`{.Agda} 的后继。解码器 `decodeAt`{.Agda} 恢复出元数恰为 `suc n`{.Agda} 的公式主体。
<!--ja-->
**構成** (`quIn`{.Agda}) 変数を一つ束縛すると、本体のアリティが `n`{.Agda} から `suc n`{.Agda} に変わる。したがってタグ `k`{.Agda} の非有界量化子の閉性の節は、アリティ `suc n`{.Agda} の論理式をアリティ `n`{.Agda} の論理式にする構成子 `op`{.Agda} とその符号の等式から証明される。

**証明** 読解 `quClose-in`{.Agda} は、アリティが `A`{.Agda} の後者である要素 `c₁`{.Agda} を与える。復号器 `decodeAt`{.Agda} は、アリティがちょうど `suc n`{.Agda} の論理式の本体を取り戻す。
<!--/-->

```agda
        quIn : (k : Fin 10) (op : Formula Ab (suc n) → Formula Ab n)
             → ((a : Formula Ab (suc n)) → cd (op a) ≡ pr (# (toℕ k)) (cd a))
             → ⟨ δ4 ⊨̃ Cl.quClose k ⟩♯
        quIn k op code = CR.quClose-in k (λ c₁ ar₊ a c₁∈ e₁ es →
          let d1 : ∥ FoAt (suc n) (a .fst) ∥♯[ ℓ ]
```

<!--en-->
Let `G`{.Agda} be the key assembled from the outer arity, the quantifier tag and the encoded body. After the sheaf existential is eliminated into the membership goal by `recΩ`{.Agda}, the body is a genuine formula `ψ₁`{.Agda}. Its code equation identifies `G`{.Agda} with the key of `op ψ₁`{.Agda}, and canonical membership proves the clause.
<!--zh-->
设 `G`{.Agda} 是由外层元数、量词标签和已编码主体拼成的键。用 `recΩ`{.Agda} 把层化存在量化消去到成员关系目标之后，主体是真正的公式 `ψ₁`{.Agda}。它的码等式把 `G`{.Agda} 等同于 `op ψ₁`{.Agda} 的键，典范成员关系证明了该子句。
<!--ja-->
`G`{.Agda} を、外側のアリティ、量化子のタグ、符号化された本体から組み立てた鍵とする。層化存在量化を `recΩ`{.Agda} で所属の目標へ除去すると、本体は本物の論理式 `ψ₁`{.Agda} になる。その符号の等式が `G`{.Agda} を `op ψ₁`{.Agda} の鍵と同一視し、正準な所属が節を証明する。
<!--/-->

```agda
              d1 = decodeAt c₁ c₁∈ (suc n) (a .fst) (e₁ ∙ cong (λ v → pr v (a .fst)) (es ∙ cong sucV qa))
              G : V♯
              G = pr A (pr (# (toℕ k)) (a .fst))
          in recΩ (G ∈ Cv)
            (λ { (ψ₁ , ea) → in-key (op ψ₁) G (cong₂ pr qa (cong (pr (# (toℕ k))) ea ∙ sym (code ψ₁))) })
```

<!--en-->
The remaining argument is the decoding `d1`{.Agda} that `recΩ`{.Agda} eliminates.
<!--zh-->
其余的参数是 `recΩ`{.Agda} 所消去的解码 `d1`{.Agda}。
<!--ja-->
残る引数は、`recΩ`{.Agda} が除去する復号 `d1`{.Agda} である。
<!--/-->

```agda
            d1)
```

<!--en-->
**Construction** (`bqIn`{.Agda}) A bounded quantifier carries a body of the arity `suc n`{.Agda} and a bounding term of the arity `n`{.Agda}. The clause for a tag `k`{.Agda} and a term tag `Nx`{.Agda} is therefore proved from a constructor `op`{.Agda} of two arguments with the equation of its code, and from a decoder for the bound `X`{.Agda}, in the environment of the clause, in addition to the decoder `decodeAt`{.Agda} for the body.
<!--zh-->
**构造** (`bqIn`{.Agda}) 有界量词带有元数 `suc n`{.Agda} 的主体和元数 `n`{.Agda} 的界项。因此标签 `k`{.Agda} 与词项标签 `Nx`{.Agda} 的子句，由带两个参数的构造子 `op`{.Agda} 及其码的等式证明，并需要子句环境中界 `X`{.Agda} 的解码器，此外还有主体的解码器 `decodeAt`{.Agda}。
<!--ja-->
**構成** (`bqIn`{.Agda}) 有界量化子は、アリティ `suc n`{.Agda} の本体とアリティ `n`{.Agda} の限定する項をもつ。したがってタグ `k`{.Agda} と項のタグ `Nx`{.Agda} の節は、二つの引数をとる構成子 `op`{.Agda} とその符号の等式から証明され、節の環境での上界 `X`{.Agda} の復号器が必要である。これに加えて本体の復号器 `decodeAt`{.Agda} も使う。
<!--/-->

```agda
        bqIn : (k Nx : Fin 10) (X : Fin (8 + m))
             → (op : Term Ab n → Formula Ab (suc n) → Formula Ab n)
             → ((t : Term Ab n) (a : Formula Ab (suc n)) → cd (op t a) ≡ pr (# (toℕ k)) (pr (ct t) (cd a)))
             → ((ar₊ a s' c₁ : S) → TmDec Nx ((lookup X (a ∷ ar₊ ∷ s' ∷ c₁ ∷ δ4)) .fst))
             → ⟨ δ4 ⊨̃ Cl.bqClose k Nx X ⟩♯
```

<!--en-->
**Proof** The reading `bqClose-in`{.Agda} gives a member `c₁`{.Agda} and a member `x`{.Agda} of the bound. The bound decoder recovers the term from `x`{.Agda}, and `decodeAt`{.Agda} recovers the body from the key at the successor arity. Both results are sheaf existentials, because the clause asks only for the membership of the finished key.
<!--zh-->
**证明** 读取 `bqClose-in`{.Agda} 给出成员 `c₁`{.Agda} 与界的成员 `x`{.Agda}。界的解码器从 `x`{.Agda} 恢复出词项，`decodeAt`{.Agda} 从后继元数处的键恢复出主体。两个结果都是层化存在量化，因为该子句只要求最终键的成员关系。
<!--ja-->
**証明** 読解 `bqClose-in`{.Agda} は要素 `c₁`{.Agda} と上界の要素 `x`{.Agda} を与える。上界の復号器が `x`{.Agda} から項を取り戻し、`decodeAt`{.Agda} が後者のアリティでの鍵から本体を取り戻す。節は完成した鍵の所属だけを要求するので、どちらの結果も層化存在量化である。
<!--/-->

```agda
        bqIn k Nx X op code dx = CR.bqClose-in k Nx X (λ c₁ ar₊ a s' c₁∈ e₁ es x x∈ →
          let d1 : ∥ TmAt Nx (x .fst) ∥♯[ ℓ ]
              d1 = dx ar₊ a s' c₁ (x .fst) x∈
              d2 : ∥ FoAt (suc n) (a .fst) ∥♯[ ℓ ]
              d2 = decodeAt c₁ c₁∈ (suc n) (a .fst) (e₁ ∙ cong (λ v → pr v (a .fst)) (es ∙ cong sucV qa))
```

<!--en-->
The key `G`{.Agda} has a nested payload: first the code of the bounding term, then the code of the body. The first elimination exposes a genuine term `t`{.Agda}, and the second will expose the formula to which the body code belongs.
<!--zh-->
键 `G`{.Agda} 有嵌套的载荷：先是界项的码，再是主体的码。第一次消去暴露出真正的词项 `t`{.Agda}，第二次将暴露主体的码所属的公式。
<!--ja-->
鍵 `G`{.Agda} のペイロードは入れ子になっている。最初に限定する項の符号、次に本体の符号である。最初の除去で本物の項 `t`{.Agda} が現れ、二つ目の除去で本体の符号が属する論理式が現れる。
<!--/-->

```agda
              G : V♯
              G = pr A (pr (# (toℕ k)) (pr (pr (# (toℕ Nx)) (x .fst)) (a .fst)))
          in recΩ (G ∈ Cv)
            (λ { (t , et) → recΩ (G ∈ Cv)
              (λ { (ψ₁ , ea) → in-key (op t ψ₁) G
```

<!--en-->
With the term `t`{.Agda} and the body `ψ₁`{.Agda} in hand, their code equations identify `G`{.Agda} with the key of `op t ψ₁`{.Agda}, and the canonical membership supplies the bounded quantifier clause. The two eliminations close in the reverse order of the witnesses they introduced.
<!--zh-->
有了词项 `t`{.Agda} 与主体 `ψ₁`{.Agda}，它们的码等式把 `G`{.Agda} 等同于 `op t ψ₁`{.Agda} 的键，典范成员关系给出有界量词子句。两次消去按所引入见证的相反顺序收尾。
<!--ja-->
項 `t`{.Agda} と本体 `ψ₁`{.Agda} が手に入ると、それらの符号の等式が `G`{.Agda} を `op t ψ₁`{.Agda} の鍵と同一視し、正準な所属が有界量化子の節を与える。二つの除去は、導入した証人とは逆の順に閉じる。
<!--/-->

```agda
                (cong₂ pr qa (cong (pr (# (toℕ k))) (cong₂ pr (sym et) ea) ∙ sym (code t ψ₁))) })
              d2 })
            d1)
```

<!--en-->
**Lemma** (`all`{.Agda}) The eighteen closure clauses are satisfied at this entry. The first eight concern the two atomic relations: for each of membership and equality, the left and right terms may independently be constants or variables, giving four clauses each. Constants are decoded by `conDec`{.Agda} through the membership in the constants slot, and variables by `varDec`{.Agda} through the membership of their index in the numeral of the arity. Here are the four clauses for membership.
<!--zh-->
**引理** (`all`{.Agda}) 十八条封闭子句在这个条目处都被满足。前八条涉及两个原子关系：成员关系与等词各有四条，因为左右两个词项可以各自独立地是常元或变元。常元由 `conDec`{.Agda} 借助属于常元槽的成员关系解码，变元由 `varDec`{.Agda} 借助其下标属于元数的数码的成员关系解码。下面是成员关系的四条子句。
<!--ja-->
**補題** (`all`{.Agda}) 十八個の閉性の節がこの項目で充足される。最初の八つは二つの原子関係に関するもので、所属と等号のそれぞれについて、左右の項が独立に定数にも変数にもなれるので、四つずつある。定数は定数のスロットへの所属を通して `conDec`{.Agda} が、変数はその添字のアリティの数項への所属を通して `varDec`{.Agda} が復号する。以下は所属の四つの節である。
<!--/-->

```agda
      all : ⟨ δ4 ⊨̃ Cl.all ⟩♯
      all =
          atomIn f0 f0 f0 (sh 4 w) (sh 5 w) _∈̇_ (λ _ _ → refl) conDec (λ _ → conDec)
        , ( atomIn f0 f0 f1 (sh 4 w) i2 _∈̇_ (λ _ _ → refl) conDec (λ _ → varDec n A qa)
        , ( atomIn f0 f1 f0 i1 (sh 5 w) _∈̇_ (λ _ _ → refl) (varDec n A qa) (λ _ → conDec)
```

<!--en-->
The fourth clause for membership has a variable on both sides. The four clauses for equality use the constructor `_≐_`{.Agda} in the same combinations.
<!--zh-->
成员关系的第四条子句两侧都是变元。等词的四条子句以同样的组合使用构造子 `_≐_`{.Agda}。
<!--ja-->
所属の四つ目の節は、両辺とも変数である。等号の四つの節は、同じ組合せで構成子 `_≐_`{.Agda} を用いる。
<!--/-->

```agda
        , ( atomIn f0 f1 f1 i1 i2 _∈̇_ (λ _ _ → refl) (varDec n A qa) (λ _ → varDec n A qa)
        , ( atomIn f1 f0 f0 (sh 4 w) (sh 5 w) _≐_ (λ _ _ → refl) conDec (λ _ → conDec)
        , ( atomIn f1 f0 f1 (sh 4 w) i2 _≐_ (λ _ _ → refl) conDec (λ _ → varDec n A qa)
        , ( atomIn f1 f1 f0 i1 (sh 5 w) _≐_ (λ _ _ → refl) (varDec n A qa) (λ _ → conDec)
        , ( atomIn f1 f1 f1 i1 i2 _≐_ (λ _ _ → refl) (varDec n A qa) (λ _ → varDec n A qa)
```

<!--en-->
The next six clauses cover conjunction, disjunction, implication, falsity, and the two unbounded quantifiers. Each constructor is paired with its tag and the equation of its code, which is definitional, so the corresponding helper can insert the constructed key directly. Conjunction, disjunction and implication use `binIn`{.Agda}.
<!--zh-->
接下来的六条子句涵盖合取、析取、蕴涵、「假」，以及两个无界量词。每个构造子都配着它的标签和它的码的等式，该等式是定义性的，所以相应的辅助函数可以直接插入所构造的键。合取、析取与蕴涵用 `binIn`{.Agda}。
<!--ja-->
次の六つの節は、連言、選言、含意、偽、二つの非有界量化子を扱う。各構成子はそのタグと符号の等式の組で与えられ、その等式は定義による等式なので、対応する補助関数は構成された鍵を直接差し込める。連言、選言、含意は `binIn`{.Agda} を用いる。
<!--/-->

```agda
        , ( binIn f2 _∧̇_ (λ _ _ → refl)
        , ( binIn f3 _∨̇_ (λ _ _ → refl)
        , ( binIn f4 _⇒̇_ (λ _ _ → refl)
        , ( conIn f5 ⊥̇ refl
        , ( quIn f6 ∃̇_ (λ _ → refl)
```

<!--en-->
The last four clauses treat the bounded universal and existential quantifiers. Each appears once with a constant bound and once with a variable bound, with `conDec`{.Agda} and `varDec`{.Agda} supplying the decoder of the bounding term. The unbounded quantifiers use `quIn`{.Agda}, and falsity uses `conIn`{.Agda}. The nested tuple now supplies every component of `Cl.all`{.Agda}.
<!--zh-->
最后四条子句处理有界全称量词与有界存在量词。每个量词各出现一次常元界、一次变元界，由 `conDec`{.Agda} 与 `varDec`{.Agda} 提供界项的解码器。无界量词用 `quIn`{.Agda}，「假」用 `conIn`{.Agda}。这个嵌套元组现在给出了 `Cl.all`{.Agda} 的每个分量。
<!--ja-->
最後の四つの節は、有界全称量化子と有界存在量化子を扱う。それぞれ、定数の上界と変数の上界で一度ずつ現れ、限定する項の復号器は `conDec`{.Agda} と `varDec`{.Agda} が与える。非有界量化子は `quIn`{.Agda}、偽は `conIn`{.Agda} を用いる。入れ子のタプルがこれで `Cl.all`{.Agda} のすべての成分を与える。
<!--/-->

```agda
        , ( quIn f7 ∀̇_ (λ _ → refl)
        , ( bqIn f8 f0 (sh 8 w) ∀̇∈ (λ _ _ → refl) (λ _ _ _ _ → conDec)
        , ( bqIn f8 f1 i5 ∀̇∈ (λ _ _ → refl) (λ _ _ _ _ → varDec n A qa)
        , ( bqIn f9 f0 (sh 8 w) ∃̇∈ (λ _ _ → refl) (λ _ _ _ _ → conDec)
        ,   bqIn f9 f1 i5 ∃̇∈ (λ _ _ → refl) (λ _ _ _ _ → varDec n A qa) ))))))))))))))))
```

</div>
</details>

<!--en-->
**Lemma** (`close`{.Agda}) The closure half holds at the tower slot. It remains to establish the clauses at every entry `q`{.Agda} of the tower, not only at the canonical ones.

**Proof** The tower theorem `Tower.tower-out`{.Agda} expresses `q`{.Agda}, merely, as the canonical entry for some number `n`{.Agda}, and `recΩ`{.Agda} eliminates this into the clauses. Its first-component equation identifies the recorded arity with the numeral of `n`{.Agda}, so the eighteen clauses assembled in `At.all`{.Agda} apply at this entry.
<!--zh-->
**引理** (`close`{.Agda}) 封闭部分在塔槽处成立。还需要对塔的每个条目 `q`{.Agda} 确立这些子句，而不仅是对典范条目。

**证明** 塔定理 `Tower.tower-out`{.Agda} 把 `q`{.Agda} 仅仅表示为某个数 `n`{.Agda} 的典范条目，`recΩ`{.Agda} 把它消去到这些子句中。它的第一分量等式把所记录的元数等同于 `n`{.Agda} 的数码，所以在 `At.all`{.Agda} 中装配的十八条子句适用于这个条目。
<!--ja-->
**補題** (`close`{.Agda}) 閉性の部分は塔のスロットで成り立つ。正準な項目だけでなく、塔のすべての項目 `q`{.Agda} で節を確立する必要がある。

**証明** 塔の定理 `Tower.tower-out`{.Agda} は、`q`{.Agda} を単にある数 `n`{.Agda} の正準な項目として表し、`recΩ`{.Agda} がこれを節へ除去する。その第一成分の等式が記録されたアリティを `n`{.Agda} の数項と同一視するので、`At.all`{.Agda} で組み立てた十八個の節がこの項目に適用できる。
<!--/-->

```agda
    close : ⟨ γ ⊨̃ closeAt C w E N ⟩♯
    close q q∈ = bothAll-in i0 (Close.all C w N) (q ∷ γ) (λ ar F s s∈ ar∈ F∈ e →
      recΩ ((F ∷ ar ∷ s ∷ q ∷ γ) ⊨̃ Close.all C w N)
        (λ { (n , qp) → At.all q q∈ ar F s n (pr-inj (sym e ∙ qp) .fst) })
        (Tower.tower-out W q (subst (λ u → q .fst ∈ᵗ u) qE q∈)))
```

<!--en-->
**Theorem** (`holds`{.Agda}) The canonical domain `AllCodes W`{.Agda} satisfies both halves of `codesAt`{.Agda}. The shape half shows that each of its members has a recorded arity and one of the ten permitted payload shapes, and the closure half shows that every key assembled from legal immediate constituents belongs to it. This is the adequacy of the code domain itself: the syntactic description contains exactly the genuine formula keys.
<!--zh-->
**定理** (`holds`{.Agda}) 典范定义域 `AllCodes W`{.Agda} 同时满足 `codesAt`{.Agda} 的两个部分。形状部分说明它的每个成员都有一个所记录的元数和十种允许的载荷形状之一，封闭部分说明由合法的直接组成部分拼成的每个键都属于它。这就是码定义域本身的充分性：语法描述恰好含有真正的公式键。
<!--ja-->
**定理** (`holds`{.Agda}) 正準な定義域 `AllCodes W`{.Agda} は `codesAt`{.Agda} の二つの部分をともに満たす。形の部分は、その各要素が記録されたアリティと許された十通りのペイロードの形のどれかをもつことを示し、閉性の部分は、正当な直接の構成要素から組み立てたすべての鍵がそれに属することを示す。これが符号の定義域そのものの妥当性である。構文的な記述は、本物の論理式の鍵をちょうど含む。
<!--/-->

```agda
  holds : ⟨ γ ⊨̃ codesAt C w E N ⟩♯
  holds = shape , close
```
</div>
</details>

<!--en-->
## Recap

The description `codesAt`{.Agda} of the closed code domain is adequate in both directions. Soundness (`CodesSound`{.Agda}) shows that a set satisfying the shape half is closed under subcodes, and that each of its members decodes, merely, to the key of a formula over the alphabet: the payload conditions are null propositions, `keyAt`{.Agda} and `at`{.Agda} align the decompositions, and `wit`{.Agda} builds the explicit shape witnesses that the decoding theorem needs. Completeness (`CodesComplete`{.Agda}) shows by structural induction that a set satisfying the closure half and containing the canonical tower entries contains the key of every formula, through the eighteen clauses read by `CloseRead`{.Agda}. Finally `CodesHolds`{.Agda} verifies both halves for `AllCodes`{.Agda} and the environment tower, so that the formula `codesAt`{.Agda} describes exactly the set of genuine formula keys.
<!--zh-->
## 小结

封闭码定义域的描述 `codesAt`{.Agda} 在两个方向上都是充分的。可靠性 (`CodesSound`{.Agda}) 说明：满足形状部分的集合对子码封闭，它的每个成员都仅仅解码为以该字母表为常元的某条公式的键。载荷条件是零化命题，`keyAt`{.Agda} 与 `at`{.Agda} 对齐各种分解，`wit`{.Agda} 构造解码定理所需的显式形状见证。完备性 (`CodesComplete`{.Agda}) 通过结构归纳说明：满足封闭部分、并含有典范塔条目的集合，经由 `CloseRead`{.Agda} 所读取的十八条子句，含有每条公式的键。最后，`CodesHolds`{.Agda} 对 `AllCodes`{.Agda} 与环境塔验证了两个部分，于是公式 `codesAt`{.Agda} 恰好描述真正的公式键之集。
<!--ja-->
## まとめ

閉じた符号の定義域の記述 `codesAt`{.Agda} は、両方向で妥当である。健全性 (`CodesSound`{.Agda}) は、形の部分を満たす集合が部分符号について閉じていて、その各要素が単にアルファベット上のある論理式の鍵へ復号されることを示す。ペイロードの条件は零化命題であり、`keyAt`{.Agda} と `at`{.Agda} が分解を揃え、`wit`{.Agda} が復号定理に必要な明示的な形の証人を作る。完全性 (`CodesComplete`{.Agda}) は、閉性の部分を満たし正準な塔の項目を含む集合が、`CloseRead`{.Agda} が読む十八個の節を通して、すべての論理式の鍵を含むことを、構造的帰納法で示す。最後に `CodesHolds`{.Agda} が `AllCodes`{.Agda} と環境の塔について二つの部分を検証し、論理式 `codesAt`{.Agda} が本物の論理式の鍵の集合をちょうど記述することになる。
<!--/-->
