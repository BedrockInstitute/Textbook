```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The constructible universe models ZFC
<!--zh-->
# 可构造宇宙是 ZFC 的模型
<!--ja-->
# 構成可能宇宙は ZFC のモデル
<!--/-->

```agda
open import Base.Prelude
```

<!--en-->
This chapter assembles the axioms proved in the preceding chapters into `L⊨ZF`{.Agda} and `L⊨ZFC`{.Agda}: the constructible universe, with its structure [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda}, is a model of Zermelo-Fraenkel set theory and, with the axiom of choice ([hasChoiceL](L.Choice.Transversal.html#hasChoiceL){.Agda}), of ZFC. Like the theorem for the cumulative hierarchy, the result carries a ledger of the assumption it consumes. The construction of the constructible universe uses Ω♯-resizing, through the small types of members of sets, and with that alone the basic axioms already hold (`L⊨Basic`{.Agda}). Null resizing is spent only on separation, replacement and the power set (`liftL`{.Agda}), and on choice. The chapter is parameterized by a universe level `ℓ`{.Agda}; its theorems take the assumptions they consume, Ω♯-resizing alone or null resizing together with Ω♯-resizing, as explicit arguments.
<!--zh-->
本章把前面各章证明的公理汇集为 `L⊨ZF`{.Agda} 与 `L⊨ZFC`{.Agda}：可构造宇宙连同其结构 [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} 是 ZF 的模型，加上选择公理 ([hasChoiceL](L.Choice.Transversal.html#hasChoiceL){.Agda}) 后是 ZFC 的模型。与累积层级的定理一样，这个结论附有它所消耗的假设的账目。可构造宇宙的构造经由集合的小成员类型使用 Ω♯ 降级，仅凭这一点，基本公理就已经成立 (`L⊨Basic`{.Agda})。零化命题降级只花在分离、替换与幂集上 (`liftL`{.Agda})，以及选择上。本章以宇宙等级 `ℓ`{.Agda} 为参数；其定理把所消耗的假设，即单独的 Ω♯ 降级，或零化命题降级连同 Ω♯ 降级，作为显式参数。
<!--ja-->
本章は前の諸章で証明された公理を `L⊨ZF`{.Agda} と `L⊨ZFC`{.Agda} にまとめる。構成可能宇宙はその構造 [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} とともに ZF のモデルであり、選択公理 ([hasChoiceL](L.Choice.Transversal.html#hasChoiceL){.Agda}) を加えて ZFC のモデルである。累積階層についての定理と同様に、この結論は自らが消費する仮定の帳簿を携える。構成可能宇宙の構成は、集合の小さな成員の型を通して Ω♯ リサイズを使い、それだけで基本公理はすでに成り立つ (`L⊨Basic`{.Agda})。零化命題リサイズは、分出、置換、冪集合 (`liftL`{.Agda}) と選択にだけ使われる。本章は宇宙レベル `ℓ`{.Agda} を引数にとる。その定理は消費する仮定、すなわち Ω♯ リサイズだけ、または零化命題リサイズと Ω♯ リサイズの両方を明示的な引数としてとる。
<!--/-->

```agda
module L.Model {ℓ : Level} where
```

```agda
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
import FOL.ZFModel
import L.Constructible
import L.Axioms.Basic
import L.Axioms.Numerals
import L.Axioms.Infinity
import L.Axioms.Separation
import L.Axioms.Full
import L.Axioms.Power
import L.Choice.Transversal
```

<!--en-->
## The basic axioms

The chapters of the axioms are imported without arguments, so that each of the two assumptions, `NullResizing`{.Agda} and `Ω♯Resizing`{.Agda}, can be supplied exactly where it is needed. The first half of the ledger needs only Ω♯-resizing, the parameter of the construction itself. Extensionality, foundation, the empty set, pairing and union come from the chapter on the basic axioms, separation by `Δ₀`{.Agda} formulas from the chapter on separation, and the numerals and infinity from their own chapters. None of these chapters uses null resizing: membership and inclusion have small copies, so the classical steps among them, such as the trichotomy of ordinals and the least stage of a set, are decided through those copies.
<!--zh-->
## 基本公理

各条公理的章节不带参数地导入，以便恰好在需要之处提供两条假设 `NullResizing`{.Agda} 与 `Ω♯Resizing`{.Agda} 中的每一条。账目的前一半只需要 Ω♯ 降级，也就是构造本身的参数。外延、基础、空集、配对与并来自基本公理一章，按 `Δ₀`{.Agda} 公式的分离来自分离一章，数码与无穷来自各自的章节。这些章节都不使用零化命题降级：成员关系与包含关系有小副本，所以其中的经典步骤，例如序数的三分律与集合的最小[层]{.term-ref #stage}，都经由这些副本来判定。
<!--ja-->
## 基本公理

公理の章は引数なしで読み込み、二つの仮定 `NullResizing`{.Agda} と `Ω♯Resizing`{.Agda} のそれぞれを、ちょうど必要な場所で与えられるようにする。帳簿の前半は、構成そのものの引数である Ω♯ リサイズだけを必要とする。外延性、基礎、空集合、対、和集合は基本公理の章から、`Δ₀`{.Agda} の論理式による分出は分出の章から、数項と無限はそれぞれの章から来る。これらの章はどれも零化命題リサイズを使わない。帰属と包含は小さな複製をもつので、順序数の三分律や集合の最小の段階のような古典的な段階は、その複製を通して判定される。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (Ω♯r : Ω♯Resizing ℓ) where
```
</summary>

<!--en-->
The modules are opened at `Ω♯r`{.Agda}. The constructible universe `C`{.Agda} and the chapter of the basic axioms `AB`{.Agda} come first, and the abbreviations are private, since they serve only the proof below.
<!--zh-->
各模块在 `Ω♯r`{.Agda} 处打开。先是可构造宇宙 `C`{.Agda} 与基本公理一章 `AB`{.Agda}；这些缩写是私有的，因为它们只服务于下面的证明。
<!--ja-->
各モジュールは `Ω♯r`{.Agda} で開く。まず構成可能宇宙 `C`{.Agda} と基本公理の章 `AB`{.Agda} が来る。これらの略記は、下の証明のためだけにあるので、非公開である。
<!--/-->

```agda
  private module C  = L.Constructible {ℓ} Ω♯r
  private module AB = L.Axioms.Basic {ℓ} Ω♯r
```

<!--en-->
The numerals `AN`{.Agda}, infinity `AI`{.Agda} and separation by `Δ₀`{.Agda} formulas `AS`{.Agda} are opened in the same way. The record `isBasicModel`{.Agda} of `FOL.ZFModel`{.Agda}, for the structure [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda}, collects the axioms that hold once the construction is given; each of its fields has as its type one of the named axioms of that chapter.
<!--zh-->
数码 `AN`{.Agda}、无穷 `AI`{.Agda} 与按 `Δ₀`{.Agda} 公式的分离 `AS`{.Agda} 以同样方式打开。`FOL.ZFModel`{.Agda} 中针对结构 [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} 的 record `isBasicModel`{.Agda}，汇集构造一经给出就成立的那些公理；它的每个字段都以该章的某条具名公理为类型。
<!--ja-->
数項 `AN`{.Agda}、無限 `AI`{.Agda}、`Δ₀`{.Agda} の論理式による分出 `AS`{.Agda} も同じように開く。構造 [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} に対する `FOL.ZFModel`{.Agda} の record `isBasicModel`{.Agda} は、構成が与えられればただちに成り立つ公理を集める。そのフィールドの型は、どれもその章の名前つきの公理の一つである。
<!--/-->

```agda
  private module AN = L.Axioms.Numerals {ℓ} Ω♯r
  private module AI = L.Axioms.Infinity {ℓ} Ω♯r
  private module AS = L.Axioms.Separation {ℓ} Ω♯r
  open FOL.ZFModel C.𝒮ʟ using ( isBasicModel )
```

<!--en-->
**Theorem** (`L⊨Basic`{.Agda}) Under Ω♯-resizing alone, the constructible universe is a basic model. The record is assembled field by field. Extensionality and foundation come first, from the chapter on the basic axioms.
<!--zh-->
**定理** (`L⊨Basic`{.Agda}) 仅在 Ω♯ 降级之下，可构造宇宙就是基本模型。这个 record 逐字段装配。首先是外延与基础，来自基本公理一章。
<!--ja-->
**定理** (`L⊨Basic`{.Agda}) Ω♯ リサイズだけのもとで、構成可能宇宙は基本モデルである。この record はフィールドごとに組み立てる。最初は外延性と基礎で、基本公理の章から来る。
<!--/-->

```agda
  L⊨Basic : isBasicModel
  L⊨Basic = record
    { extensional     = AB.extensionalL
    ; foundation      = AB.foundationL
```

<!--en-->
The empty set and pairing come from the same chapter.
<!--zh-->
空集与配对来自同一章。
<!--ja-->
空集合と対も同じ章から来る。
<!--/-->

```agda
    ; hasEmpty        = AB.hasEmptyL
    ; hasPair         = AB.hasPairL
```

<!--en-->
Union also comes from the chapter on the basic axioms. Separation by `Δ₀`{.Agda} formulas, whose quantifiers are bounded, comes from the chapter on separation.
<!--zh-->
并集也来自基本公理一章。量词有界的 `Δ₀`{.Agda} 公式的分离，来自分离一章。
<!--ja-->
和集合も基本公理の章から来る。量化子が有界である `Δ₀`{.Agda} の論理式による分出は、分出の章から来る。
<!--/-->

```agda
    ; hasUnion        = AB.hasUnionL
    ; hasSeparationΔ₀ = AS.separateΔ₀
```

<!--en-->
The numerals form the chain of von Neumann naturals, fixed by the equation for the zeroth numeral and the equation for the successor numeral. Both come, with the chain itself, from the chapter on numerals.
<!--zh-->
数码是冯·诺伊曼自然数链，由第零个数码的等式和后继数码的等式固定。链本身及这两个等式都来自数码一章。
<!--ja-->
数項はフォン・ノイマンの自然数の列であり、第零の数項の等式と後者の数項の等式で固定される。列そのものと二つの等式は、数項の章から来る。
<!--/-->

```agda
    ; numeral         = AN.numeralL
    ; numeral-zero    = AN.numeralL-zero
```

<!--en-->
The equation for the successor numeral and infinity, which says that the numerals form a set, come from the chapters on numerals and on infinity.
<!--zh-->
后继数码的等式，以及说明数码构成集合的无穷，分别来自数码一章与无穷一章。
<!--ja-->
後者の数項の等式と、数項が集合をなすことを述べる無限は、それぞれ数項の章と無限の章から来る。
<!--/-->

```agda
    ; numeral-suc     = AN.numeralL-suc
    ; hasInfinity     = AI.hasInfinityL }
```

</div>
</details>

<!--en-->
## The lift, and the full theorems

The second half spends null resizing. Separation and replacement for every formula are proved through the reflection principles, which speak about satisfaction in the whole constructible universe; such truth values quantify over all constructible sets and have no small copy without null resizing. The power set collects the constructible subsets of a set. Constructibility is a null proposition, and null resizing makes it small, so that the stages of the constructible subsets are bounded below a single ordinal. Choice picks the least element of each member in the canonical well-ordering of a stage, and the formulas that describe this ordering quantify over the whole constructible universe, so choice also consumes null resizing.
<!--zh-->
## 提升与完整的定理

后一半花费零化命题降级。对任意公式的分离与替换经由反射原理证明，而反射原理谈论整个可构造宇宙中的满足关系；这类真值量化所有可构造集合，没有零化命题降级便没有小副本。幂集收集一个集合的可构造子集。可构造性是零化命题，零化命题降级使它变小，于是这些可构造子集的[层]{.term-ref #stage}被界在同一个序数之下。选择公理在一个[层]{.term-ref #stage}的典范良序中，取每个元素的最小元，而描述这个序的公式量化整个可构造宇宙，所以选择公理也消耗零化命题降级。
<!--ja-->
## 持ち上げと完全な定理

後半は零化命題リサイズを使う。任意の論理式による分出と置換は反映原理を通して証明され、反映原理は構成可能宇宙全体での充足について語る。そのような真理値はすべての構成可能集合を量化し、零化命題リサイズなしには小さな複製をもたない。冪集合はある集合の構成可能な部分集合を集める。構成可能性は零化命題であり、零化命題リサイズがそれを小さくするので、構成可能な部分集合の段階は一つの順序数の下に抑えられる。選択は、段階の正準整列順序で各成員の最小元を取り、この順序を記述する論理式は構成可能宇宙全体を量化するので、選択も零化命題リサイズを消費する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The chapters of the lift take both assumptions, null resizing `nr`{.Agda} and Ω♯-resizing `Ω♯r`{.Agda}. Their structure is [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} at `Ω♯r`{.Agda}, the same structure as the basic model at that argument.
<!--zh-->
提升所用的章节接受两条假设：零化命题降级 `nr`{.Agda} 与 Ω♯ 降级 `Ω♯r`{.Agda}。它们的结构是在 `Ω♯r`{.Agda} 处的 [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda}，与基本模型在该参数处的结构相同。
<!--ja-->
持ち上げの章は二つの仮定、零化命題リサイズ `nr`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} をとる。その構造は `Ω♯r`{.Agda} における [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} であり、その引数での基本モデルの構造と同じである。
<!--/-->

```agda
  private module C  = L.Constructible {ℓ} Ω♯r
  private module AF = L.Axioms.Full {ℓ} nr Ω♯r
  private module AP = L.Axioms.Power {ℓ} nr Ω♯r
  private module CT = L.Choice.Transversal {ℓ} nr Ω♯r
  open FOL.ZFModel C.𝒮ʟ using ( isZFModel; isZFCModel; BasicLift; assembleBasic )
```

<!--en-->
**Construction** (`liftL`{.Agda}) Separation and replacement for every formula, and the power set, lift the basic model to ZF.
<!--zh-->
**构造** (`liftL`{.Agda}) 对任意公式的分离与替换，以及幂集，把基本模型提升为 ZF。
<!--ja-->
**構成** (`liftL`{.Agda}) 任意の論理式による分出と置換、および冪集合が、基本モデルを ZF へ持ち上げる。
<!--/-->

```agda
  liftL : BasicLift
  liftL = record
    { hasSeparation  = AF.hasSeparationL
    ; hasReplacement = AF.hasReplacementL
    ; hasPower       = AP.hasPowerL }
```

<!--en-->
**Theorem** (`L⊨ZF`{.Agda}) Under null resizing and Ω♯-resizing, the constructible universe is a model of ZF: the basic model assembled with its lift.
<!--zh-->
**定理** (`L⊨ZF`{.Agda}) 在零化命题降级与 Ω♯ 降级之下，可构造宇宙是 ZF 的模型：它是基本模型与其提升的合成。
<!--ja-->
**定理** (`L⊨ZF`{.Agda}) 零化命題リサイズと Ω♯ リサイズのもとで、構成可能宇宙は ZF のモデルである。それは基本モデルとその持ち上げを組み上げたものである。
<!--/-->

```agda
  L⊨ZF : isZFModel
  L⊨ZF = assembleBasic (L⊨Basic Ω♯r) liftL
```

<!--en-->
**Theorem** (`L⊨ZFC`{.Agda}) Under null resizing and Ω♯-resizing, the constructible universe is a model of ZFC: choice holds in it, by the well-order of its sets.
<!--zh-->
**定理** (`L⊨ZFC`{.Agda}) 在零化命题降级与 Ω♯ 降级之下，可构造宇宙是 ZFC 的模型：凭借其集合的良序，选择公理在其中成立。
<!--ja-->
**定理** (`L⊨ZFC`{.Agda}) 零化命題リサイズと Ω♯ リサイズのもとで、構成可能宇宙は ZFC のモデルである。その集合の整列順序によって、選択公理がその中で成り立つ。
<!--/-->

```agda
  L⊨ZFC : isZFCModel
  L⊨ZFC = record { zf = L⊨ZF ; hasChoice = CT.hasChoiceL L⊨ZF }
```

</div>
</details>

<!--en-->
## Recap

The ledger of the theorem, read off the two records and the choice field:

| Axiom | Consumes | Supplied by |
| --- | --- | --- |
| the construction of the constructible universe | Ω♯-resizing | [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} |
| extensionality, foundation, empty set, pairing, union | nothing more | `L⊨Basic`{.Agda} |
| separation by `Δ₀`{.Agda} formulas, infinity | nothing more | `L⊨Basic`{.Agda} |
| separation and replacement for every formula | null resizing | `liftL`{.Agda} |
| power set | null resizing | `liftL`{.Agda} |
| choice | null resizing | [hasChoiceL](L.Choice.Transversal.html#hasChoiceL){.Agda} |
: Which of the two assumptions each axiom of ZFC consumes in the constructible universe

Compared with the cumulative hierarchy, the constructible universe pays Ω♯-resizing up front, to form its stages, and then gets union for free; it pays null resizing wherever an argument quantifies over the whole universe.
<!--zh-->
## 小结

从两个 record 与选择字段读出的该定理的账目：

| 公理 | 消耗 | 提供者 |
| --- | --- | --- |
| 可构造宇宙的构造 | Ω♯ 降级 | [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} |
| 外延、基础、空集、配对、并 | 不再需要 | `L⊨Basic`{.Agda} |
| 按 `Δ₀`{.Agda} 公式分离、无穷 | 不再需要 | `L⊨Basic`{.Agda} |
| 对任意公式的分离与替换 | 零化命题降级 | `liftL`{.Agda} |
| 幂集 | 零化命题降级 | `liftL`{.Agda} |
| 选择 | 零化命题降级 | [hasChoiceL](L.Choice.Transversal.html#hasChoiceL){.Agda} |
: 在可构造宇宙中，ZFC 的每条公理消耗两条假设中的哪一条

与累积层级相比，可构造宇宙先为构造各[层]{.term-ref #stage}付出 Ω♯ 降级，于是并集无需另付；凡是论证量化整个宇宙之处，它都要付出零化命题降级。
<!--ja-->
## まとめ

二つの record と選択のフィールドから読み取れる、この定理の帳簿は次のとおりである。

| 公理 | 消費 | 与えるもの |
| --- | --- | --- |
| 構成可能宇宙の構成 | Ω♯ リサイズ | [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} |
| 外延性、基礎、空集合、対、和集合 | それ以上は不要 | `L⊨Basic`{.Agda} |
| `Δ₀`{.Agda} の論理式による分出、無限 | それ以上は不要 | `L⊨Basic`{.Agda} |
| 任意の論理式による分出と置換 | 零化命題リサイズ | `liftL`{.Agda} |
| 冪集合 | 零化命題リサイズ | `liftL`{.Agda} |
| 選択 | 零化命題リサイズ | [hasChoiceL](L.Choice.Transversal.html#hasChoiceL){.Agda} |
: 構成可能宇宙において、ZFC の各公理が二つの仮定のどちらを消費するか

累積階層と比べると、構成可能宇宙は段階を作るために先に Ω♯ リサイズを支払い、そのおかげで和集合は追加の支払いなしに得られる。宇宙全体を量化する論証では、どこでも零化命題リサイズを支払う。
<!--/-->
