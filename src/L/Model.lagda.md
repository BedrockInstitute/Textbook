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
The constructible universe was built inside the cumulative hierarchy from definable subsets, and the preceding chapters proved its axioms one at a time. This chapter assembles them into `L⊨ZF`{.Agda} and `L⊨ZFC`{.Agda}: the constructible universe, read in the stable reading with its structure [Stable.𝒮ʟ](L.Constructible.html#Stable.𝒮ʟ){.Agda}, is a model of Zermelo-Fraenkel set theory and, with the axiom of choice ([hasChoiceL](L.Choice.Transversal.html#hasChoiceL){.Agda}), of ZFC. The preceding chapters prove the axioms in the sheaf reading of [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda}; this chapter carries them over to the stable reading. Like the theorem for the cumulative hierarchy, the result carries a ledger of the assumption it consumes. The construction of the constructible universe uses Ω♯-resizing, through the small types of members of sets, and with that alone the basic axioms already hold (`L⊨Basic`{.Agda}). The description principle is spent only on separation, replacement and the power set (`liftL`{.Agda}), and on choice. The chapter closes by defining an [inner model]{.term-ref #inner-model} of the cumulative hierarchy and proving that the constructible universe is one (`isInnerModelL`{.Agda}), under the same assumptions as `L⊨ZF`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda}; its theorems take the assumptions they consume, Ω♯-resizing alone or the description principle together with Ω♯-resizing, as explicit arguments.
<!--zh-->
可构造宇宙是在累积层级内部由可定义子集构造出来的，前面各章逐条证明了它的公理。本章把这些公理汇集为 `L⊨ZF`{.Agda} 与 `L⊨ZFC`{.Agda}：在稳定读法中以结构 [Stable.𝒮ʟ](L.Constructible.html#Stable.𝒮ʟ){.Agda} 解释的可构造宇宙是 ZF 的模型，加上选择公理 ([hasChoiceL](L.Choice.Transversal.html#hasChoiceL){.Agda}) 后是 ZFC 的模型。前面各章在 [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} 的层读法中证明这些公理；本章把它们搬到稳定读法中。与累积层级的定理一样，这个结论附有它所消耗的假设的账目。可构造宇宙的构造经由集合的小成员类型使用 Ω♯ 降级，仅凭这一点，基本公理就已经成立 (`L⊨Basic`{.Agda})。描述原理只花在分离、替换与幂集上 (`liftL`{.Agda})，以及选择上。本章最后定义累积层级的[内模型]{.term-ref #inner-model}，并在与 `L⊨ZF`{.Agda} 相同的假设下证明可构造宇宙就是其中之一 (`isInnerModelL`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 为参数；其定理把所消耗的假设，即单独的 Ω♯ 降级，或描述原理连同 Ω♯ 降级，作为显式参数。
<!--ja-->
構成可能宇宙は累積階層の内部で定義可能部分集合から構成され、前の諸章はその公理を一つずつ証明した。本章は前の諸章で証明された公理を `L⊨ZF`{.Agda} と `L⊨ZFC`{.Agda} にまとめる。安定な読み方で構造 [Stable.𝒮ʟ](L.Constructible.html#Stable.𝒮ʟ){.Agda} によって読んだ構成可能宇宙は ZF のモデルであり、選択公理 ([hasChoiceL](L.Choice.Transversal.html#hasChoiceL){.Agda}) を加えて ZFC のモデルである。前の諸章はこれらの公理を [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} の層の読み方で証明しており、本章はそれを安定な読み方へ移す。累積階層についての定理と同様に、この結論は自らが消費する仮定の帳簿を携える。構成可能宇宙の構成は、集合の小さな成員の型を通して Ω♯ リサイズを使い、それだけで基本公理はすでに成り立つ (`L⊨Basic`{.Agda})。記述原理は、分出、置換、冪集合 (`liftL`{.Agda}) と選択にだけ使われる。本章の最後では、累積階層の[内部モデル]{.term-ref #inner-model}を定義し、構成可能宇宙がその一つであること (`isInnerModelL`{.Agda}) を、`L⊨ZF`{.Agda} と同じ仮定のもとで示す。本章は宇宙レベル `ℓ`{.Agda} を引数にとる。その定理は消費する仮定、すなわち Ω♯ リサイズだけ、または記述原理と Ω♯ リサイズの両方を明示的な引数としてとる。
<!--/-->

```agda
module L.Model {ℓ : Level} where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; hProp♯; ⟨_⟩♯; Ω♯≡; hProp♯≡; ∣_∣♯; map♯; ∥∥♯→¬¬; extract )
open import Base.InternalClassical using ( hasSize; null→stableˢ; null→stable )
open import Base.Resizing using ( Ω♯Resizing; lowerNull )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.Hyperdoctrine using ( TruthValues )
open import FOL.ZFStructure using ( ZFStructure; module TruthView; sheafTruth; stableTruth; Extracts; _↾_ )
open import FOL.Syntax using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
open import FOL.Manipulation.Relabelling using ( ⊨-map; mapΔ₀ )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Description using ( Description )
import V.Description
import V.Model
import FOL.ZFModel
import L.Constructible
import L.Ordinal.Stages
import L.Stage
import L.Axioms.Basic
import L.Axioms.Numerals
import L.Axioms.Infinity
import L.Axioms.Separation
import L.ExistentialReflection
import L.Axioms.Full
import L.Axioms.Power
import L.Choice.Transversal
```

<!--en-->
The stable reading of the hierarchy is referred to through a private abbreviation. Its lemmas `SV.∈←`{.Agda} and `SV.∈→`{.Agda} pass between the sealed stable membership and the membership type `x ∈ᵗ y`{.Agda}, `SV.≈←`{.Agda} and `SV.≈→`{.Agda} do the same for equality, and `SV.stable∈`{.Agda} says that membership is stable.
<!--zh-->
累积层级的稳定读法经一个私有缩写来引用。其中的引理 `SV.∈←`{.Agda} 与 `SV.∈→`{.Agda} 在封住的稳定成员关系与成员关系类型 `x ∈ᵗ y`{.Agda} 之间往返，`SV.≈←`{.Agda} 与 `SV.≈→`{.Agda} 对等词做同样的事，`SV.stable∈`{.Agda} 说成员关系是稳定的。
<!--ja-->
累積階層の安定な読み方は、非公開の略記を通して参照する。その補題 `SV.∈←`{.Agda} と `SV.∈→`{.Agda} は封じられた安定な帰属と帰属の型 `x ∈ᵗ y`{.Agda} の間を行き来し、`SV.≈←`{.Agda} と `SV.≈→`{.Agda} は等号について同じことをし、`SV.stable∈`{.Agda} は帰属が安定であることを述べる。
<!--/-->

```agda
private module SV = V.Description.Stable {ℓ}
```

<!--en-->
## Two readings

The chapters on the constructible universe and this chapter read the same formulas in two ways, and this chapter is where the two readings meet. Both have the constructible sets as carrier and the same membership; they differ in the level at which their truth values are tested, and so in disjunction and existence. As the chapter on internal classical logic explains, a connective is the reflection of its type former, and only the reflection of a sum and of a Σ type depends on that level.

| Reading | Truth values | Tested at | Disjunction and existence | Used by |
| --- | --- | --- | --- | --- |
| sheaf reading | `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} | `ℓ`{.Agda} | sheaf existential | the chapters on the axioms |
| stable reading | `Ω♯ (ℓ-suc ℓ)`{.Agda} | `ℓ-suc ℓ`{.Agda} | double negation [¬¬♯](Base.InternalClassical.html#¬¬♯){.Agda} | the theorems of this chapter |
: The two readings of the constructible universe

The axiom chapters need the sheaf reading because its existence is strong: a sheaf existential can be eliminated into any null proposition, so a witness found in a stage can be used, and in a sheaf a unique witness becomes data by definite description. The model theorems need the stable reading because there every truth value stays at its own level and classical logic costs nothing, as for the cumulative hierarchy. A sheaf existential implies its double negation, so the sheaf reading of a formula always implies the stable one. The way back is the real question. For `Δ₀`{.Agda} formulas it needs only Ω♯-resizing (`agreeΔ₀`{.Agda}). For every formula it needs the description principle (`agree`{.Agda}), because an existence over the whole constructible universe becomes stable once the least stage that may contain a witness exists as data (`stable∃L`{.Agda}). The lemma `transferSetOf`{.Agda} then carries each set specified in the sheaf reading over to the stable reading.
<!--zh-->
## 两种读法

可构造宇宙各章与本章用两种方式读同样的公式，本章是两种读法交汇之处。两者以可构造集合为载体，成员关系也相同；它们的区别在于真值在哪个等级上接受检验，因而在于析取与存在。正如内部经典逻辑一章所说，联结词是其类型构造的反射，只有和类型与 Σ 类型的反射取决于检验所在的等级。

| 读法 | 真值 | 检验所在等级 | 析取与存在 | 使用者 |
| --- | --- | --- | --- | --- |
| 层读法 | `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} | `ℓ`{.Agda} | 层化存在量化 | 各公理章 |
| 稳定读法 | `Ω♯ (ℓ-suc ℓ)`{.Agda} | `ℓ-suc ℓ`{.Agda} | 双重否定 [¬¬♯](Base.InternalClassical.html#¬¬♯){.Agda} | 本章的定理 |
: 可构造宇宙的两种读法

公理各章需要层读法，因为它的存在是强的：层化存在量化可以消去到任何零化命题中，所以在某一层中找到的见证可以拿来使用，而在[层]{.term-ref #sheaf}中，唯一的见证借助限定摹状词成为数据。模型定理需要稳定读法，因为在那里每个真值都留在自身的等级上，经典逻辑不花任何代价，这与累积层级的情形相同。层化存在量化蕴涵它的双重否定，所以公式的层读法总蕴涵其稳定读法。真正的问题是反方向。对 `Δ₀`{.Agda} 公式，它只需要 Ω♯ 降级 (`agreeΔ₀`{.Agda})。对每个公式，它需要描述原理 (`agree`{.Agda})，因为一旦可能含有见证的最小层作为数据存在，对整个可构造宇宙的存在就是稳定的 (`stable∃L`{.Agda})。引理 `transferSetOf`{.Agda} 再把每个在层读法中被刻画的集合带到稳定读法中。
<!--ja-->
## 二つの読み方

構成可能宇宙の各章と本章は、同じ論理式を二通りに読む。本章は二つの読み方が出会う場所である。どちらも構成可能集合を台とし、帰属も同じである。違いは真理値がどのレベルで検査されるかにあり、したがって選言と存在にある。内部古典論理の章で述べたとおり、結合子はその型の構成の反射であり、検査のレベルによって変わるのは直和型と Σ 型の反射だけである。

| 読み方 | 真理値 | 検査のレベル | 選言と存在 | 使う側 |
| --- | --- | --- | --- | --- |
| 層の読み方 | `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} | `ℓ`{.Agda} | 層化存在量化 | 公理の各章 |
| 安定な読み方 | `Ω♯ (ℓ-suc ℓ)`{.Agda} | `ℓ-suc ℓ`{.Agda} | 二重否定 [¬¬♯](Base.InternalClassical.html#¬¬♯){.Agda} | 本章の定理 |
: 構成可能宇宙の二つの読み方

公理の各章が層の読み方を必要とするのは、その存在が強いからである。層化存在量化は任意の零化命題へ除去できるので、ある段階で見つけた証人を使うことができ、層の中では一意な証人が確定記述によってデータになる。モデルの定理が安定な読み方を必要とするのは、そこではすべての真理値が自分のレベルにとどまり、古典論理に代価がかからないからである。これは累積階層の場合と同じである。層化存在量化はその二重否定を導くので、論理式の層の読み方はつねに安定な読み方を導く。本当の問題は逆向きである。`Δ₀`{.Agda} の論理式については Ω♯ リサイズだけで足りる (`agreeΔ₀`{.Agda})。すべての論理式については記述原理が要る (`agree`{.Agda})。証人を含みうる最小の段階がデータとして存在すれば、構成可能宇宙全体にわたる存在は安定になるからである (`stable∃L`{.Agda})。そのうえで補題 `transferSetOf`{.Agda} が、層の読み方で指定された各集合を安定な読み方へ移す。
<!--/-->

<!--en-->
## The basic axioms

The chapters of the axioms are imported without arguments, so that each of the two assumptions, `Description`{.Agda} and `Ω♯Resizing`{.Agda}, can be supplied exactly where it is needed. The first half of the ledger needs only Ω♯-resizing, the parameter of the construction itself. Extensionality, foundation, the empty set, pairing and union come from the chapter on the basic axioms, separation by `Δ₀`{.Agda} formulas from the chapter on separation, and the numerals and infinity from their own chapters. None of these chapters uses the description principle: membership and inclusion have small copies, so the classical steps among them, such as the trichotomy of ordinals and the least stage of a set, are decided through those copies.

These chapters state the axioms in the sheaf reading. Their sets serve the stable reading as well: membership is the same type in both readings, and it is stable, so a set specified in the one reading is specified in the other as soon as the two specifications imply each other up to double negation.
<!--zh-->
## 基本公理

各条公理的章节不带参数地导入，以便恰好在需要之处提供两条假设 `Description`{.Agda} 与 `Ω♯Resizing`{.Agda} 中的每一条。账目的前一半只需要 Ω♯ 降级，也就是构造本身的参数。外延、基础、空集、配对与并来自基本公理一章，按 `Δ₀`{.Agda} 公式的分离来自分离一章，数码与无穷来自各自的章节。这些章节都不使用描述原理：成员关系与包含关系有小副本，所以其中的经典步骤，例如序数的三分律与集合的最小[层]{.term-ref #stage}，都经由这些副本来判定。

这些章节在层读法中陈述公理。它们给出的集合同样适用于稳定读法：成员关系在两种读法中是同一个类型，并且是稳定的，所以只要两个规格在双重否定的意义下互相蕴涵，在一种读法中被刻画的集合就也在另一种读法中被刻画。
<!--ja-->
## 基本公理

公理の章は引数なしで読み込み、二つの仮定 `Description`{.Agda} と `Ω♯Resizing`{.Agda} のそれぞれを、ちょうど必要な場所で与えられるようにする。帳簿の前半は、構成そのものの引数である Ω♯ リサイズだけを必要とする。外延性、基礎、空集合、対、和集合は基本公理の章から、`Δ₀`{.Agda} の論理式による分出は分出の章から、数項と無限はそれぞれの章から来る。これらの章はどれも記述原理を使わない。帰属と包含は小さな複製をもつので、順序数の三分律や集合の最小の段階のような古典的な段階は、その複製を通して判定される。

これらの章は公理を層の読み方で述べる。その集合は安定な読み方にも役立つ。帰属は二つの読み方で同じ型であり、しかも安定なので、二つの仕様が二重否定の意味で互いを導きさえすれば、一方の読み方で指定された集合は他方でも指定される。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (Ω♯r : Ω♯Resizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The modules are opened at `Ω♯r`{.Agda}. The constructible universe `C`{.Agda} and the chapter of the basic axioms `AB`{.Agda} come first, and the abbreviations are private, since they serve only the proofs below.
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
The numerals `AN`{.Agda}, infinity `AI`{.Agda} and separation by `Δ₀`{.Agda} formulas `AS`{.Agda} are opened in the same way.
<!--zh-->
数码 `AN`{.Agda}、无穷 `AI`{.Agda} 与按 `Δ₀`{.Agda} 公式的分离 `AS`{.Agda} 以同样方式打开。
<!--ja-->
数項 `AN`{.Agda}、無限 `AI`{.Agda}、`Δ₀`{.Agda} の論理式による分出 `AS`{.Agda} も同じように開く。
<!--/-->

```agda
  private module AN = L.Axioms.Numerals {ℓ} Ω♯r
  private module AI = L.Axioms.Infinity {ℓ} Ω♯r
  private module AS = L.Axioms.Separation {ℓ} Ω♯r
```

<!--en-->
The vocabulary of models over the two structures of the constructible universe is `Sh`{.Agda}, for the sheaf reading of the axiom chapters, and `St`{.Agda}, for the stable reading of the theorems. The record `isBasicModel`{.Agda} of the stable reading collects the axioms that hold once the construction is given; each of its fields has as its type one of the named axioms of `FOL.ZFModel`{.Agda}. We open the carrier `S`{.Agda} of constructible sets with the stable membership `_∈ˢ_`{.Agda} and equality `_≈ˢ_`{.Agda}, and take the membership type `_∈ᵗ_`{.Agda} of the hierarchy.
<!--zh-->
可构造宇宙两种结构之上的模型词汇是 `Sh`{.Agda} 与 `St`{.Agda}：前者对应各公理章节的层读法，后者对应定理的稳定读法。稳定读法的 record `isBasicModel`{.Agda} 汇集构造一经给出就成立的那些公理；它的每个字段都以 `FOL.ZFModel`{.Agda} 的某条具名公理为类型。我们打开可构造集合的载体 `S`{.Agda} 及其稳定的成员关系 `_∈ˢ_`{.Agda} 与等词 `_≈ˢ_`{.Agda}，并取用累积层级的成员关系类型 `_∈ᵗ_`{.Agda}。
<!--ja-->
構成可能宇宙の二つの構造の上のモデルの語彙は、公理の章の層の読み方については `Sh`{.Agda}、定理の安定な読み方については `St`{.Agda} である。安定な読み方の record `isBasicModel`{.Agda} は、構成が与えられればただちに成り立つ公理を集める。そのフィールドの型は、どれも `FOL.ZFModel`{.Agda} の名前つきの公理の一つである。構成可能な集合の台 `S`{.Agda} と、安定な帰属 `_∈ˢ_`{.Agda}、等号 `_≈ˢ_`{.Agda} を開き、階層の帰属の型 `_∈ᵗ_`{.Agda} を取る。
<!--/-->

```agda
  private module Sh = FOL.ZFModel C.𝒮ʟ sheafTruth
  private module St = FOL.ZFModel C.Stable.𝒮ʟ stableTruth
  open St using ( isBasicModel )
  open ZFStructure C.Stable.𝒮ʟ using ( S; _∈ˢ_; _≈ˢ_ )
  open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Extensionality in the stable reading is extensionality in the sheaf reading: a path between two stable membership propositions gives maps between the membership types, and those maps give a path between the sheaf membership propositions.
<!--zh-->
稳定读法中的外延就是层读法中的外延：两个稳定成员命题之间的路径给出成员关系类型之间的映射，这些映射又给出层成员命题之间的路径。
<!--ja-->
安定な読み方での外延性は、層の読み方での外延性である。二つの安定な帰属命題の間のパスは帰属の型の間の写像を与え、その写像が層の帰属命題の間のパスを与える。
<!--/-->

```agda
  private
    extensionalSt : St.Extensionality
    extensionalSt h = AB.extensionalL λ x →
      hProp♯≡ (λ m → SV.∈→ (subst ⟨_⟩♯ (h x) (SV.∈← m))) (λ m → SV.∈→ (subst ⟨_⟩♯ (sym (h x)) (SV.∈← m)))
```

<!--en-->
**Lemma** (`transferSetOf`{.Agda}) A set specified in the sheaf reading by `P`{.Agda} is specified in the stable reading by `Q`{.Agda}, provided `P`{.Agda} implies `Q`{.Agda} and `Q`{.Agda} implies the double negation of `P`{.Agda}. The set is the same.
<!--zh-->
**引理** (`transferSetOf`{.Agda}) 在层读法中由 `P`{.Agda} 刻画的集合，在稳定读法中由 `Q`{.Agda} 刻画，只要 `P`{.Agda} 蕴涵 `Q`{.Agda}，且 `Q`{.Agda} 蕴涵 `P`{.Agda} 的双重否定。集合是同一个。
<!--ja-->
**補題** (`transferSetOf`{.Agda}) 層の読み方で `P`{.Agda} によって指定される集合は、`P`{.Agda} が `Q`{.Agda} を導き、`Q`{.Agda} が `P`{.Agda} の二重否定を導くなら、安定な読み方で `Q`{.Agda} によって指定される。集合は同じである。
<!--/-->

```agda
  transferSetOf : (P : S → hProp♯ ℓ (ℓ-suc ℓ)) (Q : S → Ω♯ (ℓ-suc ℓ)) → isContr (Sh.SetOf P)
                → ((x : S) → ⟨ P x ⟩♯ → ⟨ Q x ⟩♯)
                → ((x : S) → ⟨ Q x ⟩♯ → (⟨ P x ⟩♯ → ⊥₀) → ⊥₀)
                → isContr (St.SetOf Q)
```

<!--en-->
**Proof** The set `b`{.Agda} is the centre of the sheaf specification. It meets the stable specification, and is then unique by extensionality, `St.setOf-unique`{.Agda}.
<!--zh-->
**证明** 集合 `b`{.Agda} 是层规格的中心。它满足稳定规格，再由外延 `St.setOf-unique`{.Agda} 而唯一。
<!--ja-->
**証明** 集合 `b`{.Agda} は層の仕様の中心である。それは安定な仕様を満たし、外延性 `St.setOf-unique`{.Agda} により一意である。
<!--/-->

```agda
  transferSetOf P Q c to from = St.setOf-unique extensionalSt Q (b , λ x → Ω♯≡ (fwd x) (bwd x))
    where
    b : S
    b = c .fst .fst
```

<!--en-->
Membership in `b`{.Agda} implies `P`{.Agda} by the sheaf specification, and hence `Q`{.Agda}.
<!--zh-->
由层规格，属于 `b`{.Agda} 蕴涵 `P`{.Agda}，从而蕴涵 `Q`{.Agda}。
<!--ja-->
層の仕様により、`b`{.Agda} に属することは `P`{.Agda} を、したがって `Q`{.Agda} を導く。
<!--/-->

```agda
    fwd : (x : S) → ⟨ x ∈ˢ b ⟩♯ → ⟨ Q x ⟩♯
    fwd x m = to x (subst ⟨_⟩♯ (c .fst .snd x) (SV.∈→ m))
```

<!--en-->
Conversely `Q`{.Agda} refutes every refutation of the membership, and membership is stable.
<!--zh-->
反过来，`Q`{.Agda} 反驳成员关系的每个反驳，而成员关系是稳定的。
<!--ja-->
逆に `Q`{.Agda} は帰属のどの反駁も反駁し、帰属は安定である。
<!--/-->

```agda
    bwd : (x : S) → ⟨ Q x ⟩♯ → ⟨ x ∈ˢ b ⟩♯
    bwd x q = SV.∈← (SV.stable∈ (x .fst) (b .fst) λ k → from x q λ p → k (subst ⟨_⟩♯ (sym (c .fst .snd x)) p))
```

<!--en-->
Foundation in the stable reading follows from foundation in the sheaf reading. An accessibility proof for the sheaf membership is eliminated, as a proposition, into accessibility for the stable membership: each step reads the stable membership back with `SV.∈→`{.Agda}, and gluing along an irrefutable proposition is kept.
<!--zh-->
稳定读法中的基础由层读法中的基础得到。层成员关系的可达性证明作为命题被消去为稳定成员关系的可达性：每一步用 `SV.∈→`{.Agda} 把稳定的成员关系读回，沿不可反驳命题的粘合保持不变。
<!--ja-->
安定な読み方での基礎は、層の読み方での基礎から従う。層の帰属についての到達可能性の証明を、命題として、安定な帰属についての到達可能性へ除去する。各ステップでは安定な帰属を `SV.∈→`{.Agda} で読み戻し、反論不能な命題に沿った貼り合わせはそのまま保つ。
<!--/-->

```agda
  private
    foundationSt : St.Foundation
    foundationSt x = H.ElimProp.elim {Z = λ {y} _ → R.Acc♯ y} (λ _ → R.isPropAcc♯)
      (λ f ih → R.acc λ y r → ih y (SV.∈→ r)) (λ P d h ih → R.glue P d ih) (AB.foundationL x)
      where
```

<!--en-->
The two relations are the membership of constructible sets in the sheaf reading, `H`{.Agda}, and in the stable reading, `R`{.Agda}.
<!--zh-->
两个关系分别是层读法中可构造集合的成员关系 `H`{.Agda}，与稳定读法中的成员关系 `R`{.Agda}。
<!--ja-->
二つの関係は、層の読み方での構成可能集合の帰属 `H`{.Agda} と、安定な読み方での帰属 `R`{.Agda} である。
<!--/-->

```agda
      module H = Sheafified (λ (y z : S) → y .fst ∈ᵗ z .fst) ℓ
      module R = Sheafified (λ (y z : S) → ⟨ y ∈ˢ z ⟩♯) ℓ
```

<!--en-->
**Lemma** (`sameValue`{.Agda}) A term has the same value in the two readings. Constants and variables are evaluated alike, and the two evaluations differ only in the structure that indexes them.
<!--zh-->
**引理** (`sameValue`{.Agda}) 一个项在两种读法中取相同的值。常元与变元的求值方式相同，两种求值只在为它们编号的结构上有所不同。
<!--ja-->
**補題** (`sameValue`{.Agda}) 項は二つの読み方で同じ値をとる。定数と変数は同じように評価され、二つの評価は添字となる構造だけが異なる。
<!--/-->

```agda
  sameValue : ∀ {n} (t : Term S n) (γ : Vec S n) → C.⟦ t ⟧ γ ≡ C.Stable.⟦ t ⟧ γ
  sameValue (con c) γ = refl
  sameValue (var i) γ = refl
```

<!--en-->
A `Δ₀`{.Agda} formula has a small copy in the sheaf reading. The absoluteness of `Δ₀`{.Agda} formulas, `C.abs₀`{.Agda}, moves its satisfaction to the hierarchy, relabelling the constants by the first projection with `⊨-map`{.Agda} keeps it `Δ₀`{.Agda} (`mapΔ₀`{.Agda}), and the chapter on the model of the hierarchy gives the copy (`V.Model.Δ₀-small`{.Agda}).
<!--zh-->
`Δ₀`{.Agda} 公式在层读法中有小副本。`Δ₀`{.Agda} 公式的绝对性 `C.abs₀`{.Agda} 把它的满足搬到累积层级中；用 `⊨-map`{.Agda} 经第一投影给常元改名后，它仍是 `Δ₀`{.Agda} 的 (`mapΔ₀`{.Agda})；累积层级模型一章给出副本 (`V.Model.Δ₀-small`{.Agda})。
<!--ja-->
`Δ₀`{.Agda} の論理式は層の読み方で小さな複製をもつ。`Δ₀`{.Agda} の論理式の絶対性 `C.abs₀`{.Agda} がその充足を階層へ移し、`⊨-map`{.Agda} で定数を第一射影によって付け替えても `Δ₀`{.Agda} のままであり (`mapΔ₀`{.Agda})、累積階層のモデルの章が複製を与える (`V.Model.Δ₀-small`{.Agda})。
<!--/-->

```agda
  private
    smallΔ₀ : ∀ {n} {φ : Formula S n} → Δ₀ φ → (γ : Vec S n) → hasSize ℓ ((γ C.⊨ φ) .fst)
    smallΔ₀ {φ = φ} dφ γ = subst (λ A → hasSize ℓ (A .fst))
      (⊨-map 𝒮ᵥ (λ p → p .fst) (λ x → x) φ (map (λ p → p .fst) γ) ∙ sym (C.abs₀ dφ γ))
      (V.Model.Δ₀-small {ℓ} (mapΔ₀ (λ p → p .fst) dφ) (map (λ p → p .fst) γ))
```

<!--en-->
Hence the sheaf reading of a `Δ₀`{.Agda} formula is stable: a null proposition with a small copy is stable, by `null→stableˢ`{.Agda}.
<!--zh-->
因此 `Δ₀`{.Agda} 公式的层读法是稳定的：有小副本的零化命题由 `null→stableˢ`{.Agda} 是稳定的。
<!--ja-->
したがって `Δ₀`{.Agda} の論理式の層の読み方は安定である。小さな複製をもつ零化命題は `null→stableˢ`{.Agda} により安定だからである。
<!--/-->

```agda
    stableΔ₀ : ∀ {n} {φ : Formula S n} → Δ₀ φ → (γ : Vec S n) → ((⟨ γ C.⊨ φ ⟩♯ → ⊥₀) → ⊥₀) → ⟨ γ C.⊨ φ ⟩♯
    stableΔ₀ {φ = φ} dφ γ = null→stableˢ ((γ C.⊨ φ) .fst) (smallΔ₀ dφ γ) ((γ C.⊨ φ) .snd)
```

<!--en-->
**Lemma** (`agreeΔ₀`{.Agda}) The sheaf reading and the stable reading of a `Δ₀`{.Agda} formula imply each other, with Ω♯-resizing alone.
<!--zh-->
**引理** (`agreeΔ₀`{.Agda}) `Δ₀`{.Agda} 公式的层读法与稳定读法互相蕴涵，只需 Ω♯ 降级。
<!--ja-->
**補題** (`agreeΔ₀`{.Agda}) `Δ₀`{.Agda} の論理式の層の読み方と安定な読み方は、Ω♯ リサイズだけで互いを導く。
<!--/-->

```agda
  agreeΔ₀ : ∀ {n} {φ : Formula S n} → Δ₀ φ → (γ : Vec S n)
          → (⟨ γ C.⊨ φ ⟩♯ → ⟨ γ C.Stable.⊨ φ ⟩♯) × (⟨ γ C.Stable.⊨ φ ⟩♯ → ⟨ γ C.⊨ φ ⟩♯)
```

<!--en-->
**Proof** By induction on the derivation of `Δ₀ φ`{.Agda}. The atomic formulas are the same types in both readings, once the stable atoms are unsealed and the values of the terms are identified by `sameValue`{.Agda}.
<!--zh-->
**证明** 对 `Δ₀ φ`{.Agda} 的推导归纳。把稳定原子解封、并用 `sameValue`{.Agda} 等同各项的值之后，原子公式在两种读法中是同一个类型。
<!--ja-->
**証明** `Δ₀ φ`{.Agda} の導出についての帰納による。安定な原子の封を解き、項の値を `sameValue`{.Agda} で同一視すれば、原子論理式は二つの読み方で同じ型である。
<!--/-->

```agda
  agreeΔ₀ (δ-∈ {t = t} {u}) γ =
      (λ m → subst2 (λ v w → ⟨ v ∈ˢ w ⟩♯) (sameValue t γ) (sameValue u γ) (SV.∈← m))
    , (λ m → SV.∈→ (subst2 (λ v w → ⟨ v ∈ˢ w ⟩♯) (sym (sameValue t γ)) (sym (sameValue u γ)) m))
```

<!--en-->
Equality is read in the same way, with `SV.≈←`{.Agda} and `SV.≈→`{.Agda}.
<!--zh-->
等词以同样方式用 `SV.≈←`{.Agda} 与 `SV.≈→`{.Agda} 来读。
<!--ja-->
等号も同じように `SV.≈←`{.Agda} と `SV.≈→`{.Agda} で読む。
<!--/-->

```agda
  agreeΔ₀ (δ-≐ {t = t} {u}) γ =
      (λ p → subst2 (λ v w → ⟨ v ≈ˢ w ⟩♯) (sameValue t γ) (sameValue u γ) (SV.≈← p))
    , (λ p → SV.≈→ (subst2 (λ v w → ⟨ v ≈ˢ w ⟩♯) (sym (sameValue t γ)) (sym (sameValue u γ)) p))
```

<!--en-->
Conjunction, implication and falsity are the same type formers in both readings, so the two directions are assembled from those of the parts.
<!--zh-->
合取、蕴涵与假在两种读法中是相同的类型构造，所以两个方向由各部分的方向组装而成。
<!--ja-->
連言、含意、偽は二つの読み方で同じ型の構成なので、二つの方向は部分の方向から組み立てる。
<!--/-->

```agda
  agreeΔ₀ (δ-∧ dφ dψ) γ =
      (λ h → agreeΔ₀ dφ γ .fst (h .fst) , agreeΔ₀ dψ γ .fst (h .snd))
    , (λ h → agreeΔ₀ dφ γ .snd (h .fst) , agreeΔ₀ dψ γ .snd (h .snd))
```

<!--en-->
For an implication the antecedent is converted in the opposite direction, and falsity is empty in both readings.
<!--zh-->
对蕴涵，前件按相反的方向转换；假在两种读法中都是空的。
<!--ja-->
含意では前件を逆向きに変換する。偽はどちらの読み方でも空である。
<!--/-->

```agda
  agreeΔ₀ (δ-⇒ dφ dψ) γ =
      (λ f a → agreeΔ₀ dψ γ .fst (f (agreeΔ₀ dφ γ .snd a)))
    , (λ f a → agreeΔ₀ dψ γ .snd (f (agreeΔ₀ dφ γ .fst a)))
  agreeΔ₀ δ-⊥ γ = (λ b → ⊥*-rec b) , (λ b → ⊥*-rec b)
```

<!--en-->
A bounded universal quantifier is a function in both readings, and membership in the bound is read with `SV.∈←`{.Agda}, `SV.∈→`{.Agda} and `sameValue`{.Agda}.
<!--zh-->
有界全称量词在两种读法中都是函数，界中的成员关系用 `SV.∈←`{.Agda}、`SV.∈→`{.Agda} 与 `sameValue`{.Agda} 来读。
<!--ja-->
有界な全称量化子はどちらの読み方でも関数であり、上界への帰属は `SV.∈←`{.Agda}、`SV.∈→`{.Agda}、`sameValue`{.Agda} で読む。
<!--/-->

```agda
  agreeΔ₀ (δ-∀∈ {t = t} dφ) γ =
      (λ h x m → agreeΔ₀ dφ (x ∷ γ) .fst (h x (SV.∈→ (subst (λ v → ⟨ x ∈ˢ v ⟩♯) (sym (sameValue t γ)) m))))
    , (λ h x m → agreeΔ₀ dφ (x ∷ γ) .snd (h x (subst (λ v → ⟨ x ∈ˢ v ⟩♯) (sameValue t γ) (SV.∈← m))))
```

<!--en-->
Disjunction and the bounded existential quantifier are double negations in the stable reading. From the sheaf reading to the stable one, a sheaf existential implies its double negation (`∥∥♯→¬¬`{.Agda}). Back, the double negation gives the double negation of the sheaf formula, which is stable because it has a small copy (`stableΔ₀`{.Agda}).
<!--zh-->
析取与有界存在量词在稳定读法中是双重否定。从层读法到稳定读法，层化存在量化蕴涵它的双重否定 (`∥∥♯→¬¬`{.Agda})。反过来，双重否定给出层读法公式的双重否定，而层读法公式因有小副本而稳定 (`stableΔ₀`{.Agda})。
<!--ja-->
選言と有界な存在量化子は、安定な読み方では二重否定である。層の読み方から安定な読み方へは、層化存在量化がその二重否定を導く (`∥∥♯→¬¬`{.Agda})。戻りは、二重否定から層の読み方の論理式の二重否定が得られ、その論理式は小さな複製をもつので安定である (`stableΔ₀`{.Agda})。
<!--/-->

```agda
  agreeΔ₀ (δ-∨ dφ dψ) γ =
      (λ s → ∥∥♯→¬¬ (map♯ (⊎-rec (λ a → inl (agreeΔ₀ dφ γ .fst a)) (λ b → inr (agreeΔ₀ dψ γ .fst b))) s))
    , (λ nn → stableΔ₀ (δ-∨ dφ dψ) γ λ k → nn (rec₁ isProp⊥ λ s →
        k ∣ ⊎-rec (λ a → inl (agreeΔ₀ dφ γ .snd a)) (λ b → inr (agreeΔ₀ dψ γ .snd b)) s ∣♯))
```

<!--en-->
The bounded existential is treated in the same way, with the membership in its bound converted through `sameValue`{.Agda}.
<!--zh-->
有界存在量词以同样方式处理，界中的成员关系经 `sameValue`{.Agda} 转换。
<!--ja-->
有界な存在量化子も同じように扱い、上界への帰属は `sameValue`{.Agda} を通して変換する。
<!--/-->

```agda
  agreeΔ₀ (δ-∃∈ {t = t} dφ) γ =
      (λ s → ∥∥♯→¬¬ (map♯ (λ (x , m , h) → x , subst (λ v → ⟨ x ∈ˢ v ⟩♯) (sameValue t γ) (SV.∈← m)
                                              , agreeΔ₀ dφ (x ∷ γ) .fst h) s))
    , (λ nn → stableΔ₀ (δ-∃∈ {t = t} dφ) γ λ k → nn (rec₁ isProp⊥ λ (x , m , h) →
        k ∣ x , SV.∈→ (subst (λ v → ⟨ x ∈ˢ v ⟩♯) (sym (sameValue t γ)) m) , agreeΔ₀ dφ (x ∷ γ) .snd h ∣♯))
```

<!--en-->
**Theorem** (`L⊨Basic`{.Agda}) Under Ω♯-resizing alone, the constructible universe is a basic model in the stable reading. The record is assembled field by field from the sheaf-reading axioms. Extensionality and foundation come first.
<!--zh-->
**定理** (`L⊨Basic`{.Agda}) 仅在 Ω♯ 降级之下，可构造宇宙在稳定读法中就是基本模型。这个 record 由层读法中的公理逐字段装配。首先是外延与基础。
<!--ja-->
**定理** (`L⊨Basic`{.Agda}) Ω♯ リサイズだけのもとで、構成可能宇宙は安定な読み方で基本モデルである。この record は層の読み方の公理からフィールドごとに組み立てる。最初は外延性と基礎である。
<!--/-->

```agda
  L⊨Basic : isBasicModel
  L⊨Basic = record
    { extensional     = extensionalSt
    ; foundation      = foundationSt
```

<!--en-->
The empty set is specified by falsity in both readings. Pairing is specified by a disjunction of equalities, a sheaf existential on the one side and a double negation on the other; the transfer converts the equalities with `SV.≈←`{.Agda} and `SV.≈→`{.Agda}.
<!--zh-->
空集在两种读法中都由假来刻画。配对由等式的析取来刻画，一边是层化存在量化，另一边是双重否定；转移时用 `SV.≈←`{.Agda} 与 `SV.≈→`{.Agda} 转换等式。
<!--ja-->
空集合はどちらの読み方でも偽で指定される。対は等式の選言で指定され、一方では層化存在量化、他方では二重否定である。移すときは `SV.≈←`{.Agda} と `SV.≈→`{.Agda} で等式を変換する。
<!--/-->

```agda
    ; hasEmpty        = transferSetOf _ _ AB.hasEmptyL (λ x b → ⊥*-rec b) (λ x b k → ⊥*-rec b)
    ; hasPair         = λ a b → transferSetOf _ _ (AB.hasPairL a b)
        (λ x s → ∥∥♯→¬¬ (map♯ (⊎-rec (λ p → inl (SV.≈← p)) (λ p → inr (SV.≈← p))) s))
        (λ x q k → q (rec₁ isProp⊥ λ s → k ∣ ⊎-rec (λ p → inl (SV.≈→ p)) (λ p → inr (SV.≈→ p)) s ∣♯))
```

<!--en-->
Union is specified by an existential over the members of the given set, transferred in the same way.
<!--zh-->
并由对给定集合成员的存在量化来刻画，以同样方式转移。
<!--ja-->
和集合は与えられた集合の要素にわたる存在量化で指定され、同じように移される。
<!--/-->

```agda
    ; hasUnion        = λ a → transferSetOf _ _ (AB.hasUnionL a)
        (λ x s → ∥∥♯→¬¬ (map♯ (λ (y , m , n) → y , SV.∈← m , SV.∈← n) s))
        (λ x q k → q (rec₁ isProp⊥ λ (y , m , n) → k ∣ y , SV.∈→ m , SV.∈→ n ∣♯))
```

<!--en-->
Separation by a `Δ₀`{.Agda} formula is transferred by `agreeΔ₀`{.Agda}; the membership in the given set is converted with `SV.∈←`{.Agda} and `SV.∈→`{.Agda}.
<!--zh-->
按 `Δ₀`{.Agda} 公式的分离由 `agreeΔ₀`{.Agda} 转移；属于给定集合的成员关系用 `SV.∈←`{.Agda} 与 `SV.∈→`{.Agda} 转换。
<!--ja-->
`Δ₀`{.Agda} の論理式による分出は `agreeΔ₀`{.Agda} で移される。与えられた集合への帰属は `SV.∈←`{.Agda} と `SV.∈→`{.Agda} で変換する。
<!--/-->

```agda
    ; hasSeparationΔ₀ = λ a φ dφ → transferSetOf _ _ (AS.separateΔ₀ a φ dφ)
        (λ x h → SV.∈← (h .fst) , agreeΔ₀ dφ (x ∷ []) .fst (h .snd))
        (λ x h k → k (SV.∈→ (h .fst) , agreeΔ₀ dφ (x ∷ []) .snd (h .snd)))
```

<!--en-->
The numerals form the chain of von Neumann naturals, fixed by the equation for the zeroth numeral and the equation for the successor numeral. Both come, with the chain itself, from the chapter on numerals.
<!--zh-->
数码是冯·诺伊曼自然数链，由第零个数码的等式和后继数码的等式固定。链本身及这两个等式都来自数码一章。
<!--ja-->
数項はフォン・ノイマンの自然数の列であり、第零の数項の等式と後者の数項の等式で固定される。列そのものと二つの等式は数項の章から来る。
<!--/-->

```agda
    ; numeral         = AN.numeralL
    ; numeral-zero    = λ z m → AN.numeralL-zero z (SV.∈→ m)
```

<!--en-->
The successor equation turns its sheaf disjunction into a double negation; back, membership in the successor numeral is stable, so the double negation suffices.
<!--zh-->
后继数码的等式把其中的层化析取变成双重否定；反过来，属于后继数码的成员关系是稳定的，所以双重否定就够了。
<!--ja-->
後者の数項の等式は、その層化選言を二重否定に変える。逆向きは、後者の数項への帰属が安定なので、二重否定で足りる。
<!--/-->

```agda
    ; numeral-suc     = λ n z →
        (λ m → ∥∥♯→¬¬ (map♯ (⊎-rec (λ p → inl (SV.∈← p)) (λ p → inr (SV.≈← p)))
                              (AN.numeralL-suc n z .fst (SV.∈→ m))))
      , (λ q → SV.∈← (SV.stable∈ (z .fst) (AN.numeralL (suc n) .fst) λ k → q (rec₁ isProp⊥ λ s →
          k (AN.numeralL-suc n z .snd ∣ ⊎-rec (λ p → inl (SV.∈→ p)) (λ p → inr (SV.≈→ p)) s ∣♯))))
```

<!--en-->
Infinity, which says that the numerals form a set, is specified by an existential over the natural numbers and transferred like union.
<!--zh-->
说明数码构成集合的无穷，由对自然数的存在量化来刻画，并像并那样转移。
<!--ja-->
数項が集合をなすことを述べる無限は、自然数にわたる存在量化で指定され、和集合と同じように移される。
<!--/-->

```agda
    ; hasInfinity     = transferSetOf _ _ AI.hasInfinityL
        (λ x s → ∥∥♯→¬¬ (map♯ (λ (n , p) → n , SV.≈← p) s))
        (λ x q k → q (rec₁ isProp⊥ λ (n , p) → k ∣ n , SV.≈→ p ∣♯)) }
```

</div>
</details>

<!--en-->
## The lift, and the full theorems

The second half spends the description principle. Separation and replacement for every formula are proved through the reflection principles, which speak about satisfaction in the whole constructible universe. In the sheaf reading such truth values are sheaf existentials over all constructible sets; the description principle makes them stable, because the least stage at which a witness may appear exists as data (`L.ExistentialReflection.stable⊨`{.Agda}). Then the two readings of every formula agree, and the separation and replacement of the axiom chapters serve the stable reading. The power set collects the constructible subsets of a set; constructibility is stable under the description principle, and stable resizing makes it small. Choice picks the least element of each member in the canonical well-ordering of a stage, and the formulas that describe this ordering are separated with the separation of the axiom chapters.
<!--zh-->
## 提升与完整的定理

后一半花费描述原理。对任意公式的分离与替换经由反射原理证明，而反射原理谈论整个可构造宇宙中的满足关系。在层读法中，这类真值是对所有可构造集合的层化存在量化；描述原理使它们稳定，因为可能出现见证的最小[层]{.term-ref #stage}作为数据存在 (`L.ExistentialReflection.stable⊨`{.Agda})。于是每个公式的两种读法一致，各公理章节的分离与替换也适用于稳定读法。幂集收集一个集合的可构造子集；在描述原理之下可构造性是稳定的，稳定命题降级使它变小。选择公理在一个[层]{.term-ref #stage}的典范良序中取每个元素的最小元，描述这个序的公式用各公理章节的分离来分离。
<!--ja-->
## 持ち上げと完全な定理

後半は記述原理を使う。任意の論理式による分出と置換は反映原理を通して証明され、反映原理は構成可能宇宙全体での充足について語る。層の読み方では、そのような真理値はすべての構成可能集合にわたる層化存在量化である。記述原理はそれらを安定にする。証人が現れうる最小の段階がデータとして存在するからである (`L.ExistentialReflection.stable⊨`{.Agda})。すると各論理式の二つの読み方は一致し、公理の章の分出と置換が安定な読み方にも役立つ。冪集合はある集合の構成可能な部分集合を集める。記述原理のもとで構成可能性は安定であり、安定命題リサイズがそれを小さくする。選択は段階の正準整列順序で各成員の最小元を取り、この順序を記述する論理式は公理の章の分出で分出される。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The chapters of the lift take both assumptions, the description principle `ds`{.Agda} and Ω♯-resizing `Ω♯r`{.Agda}. The reflection chapter `ER`{.Agda} supplies the stability of satisfaction, and `stable∃L`{.Agda} the stability of sheaf existentials over the constructible sets. The chapters are opened as private abbreviations.
<!--zh-->
提升所用的章节接受两条假设：描述原理 `ds`{.Agda} 与 Ω♯ 降级 `Ω♯r`{.Agda}。反射一章 `ER`{.Agda} 提供满足关系的稳定性，`stable∃L`{.Agda} 提供可构造集合上层化存在量化的稳定性。这些章节以私有缩写打开。
<!--ja-->
持ち上げの章は二つの仮定、記述原理 `ds`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} をとる。反映の章 `ER`{.Agda} は充足関係の安定性を、`stable∃L`{.Agda} は構成可能集合上の層化存在量化の安定性を与える。これらの章は非公開の略記として開く。
<!--/-->

```agda
  private module C  = L.Constructible {ℓ} Ω♯r
  private module ER = L.ExistentialReflection {ℓ} ds Ω♯r
  private module AF = L.Axioms.Full {ℓ} ds Ω♯r
  private module AP = L.Axioms.Power {ℓ} ds Ω♯r
  private module CT = L.Choice.Transversal {ℓ} ds Ω♯r
```

<!--en-->
The structure is that of the basic model at the same `Ω♯r`{.Agda}, with its carrier, stable membership and equality, and the membership type of the hierarchy.
<!--zh-->
结构与同一个 `Ω♯r`{.Agda} 处的基本模型相同，连同它的载体、稳定的成员关系与等词，以及累积层级的成员关系类型。
<!--ja-->
構造は同じ `Ω♯r`{.Agda} での基本モデルの構造であり、その台、安定な帰属と等号、そして階層の帰属の型を伴う。
<!--/-->

```agda
  private module St = FOL.ZFModel C.Stable.𝒮ʟ stableTruth
  open St using ( isZFModel; isZFCModel; BasicLift; assembleBasic; replacement-from-data )
  open ZFStructure C.Stable.𝒮ʟ using ( S; _∈ˢ_; _≈ˢ_ )
  open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The stability of sheaf existentials over the constructible sets comes from the chapter on stages, and `T`{.Agda} is the truth-value object of the stable reading.
<!--zh-->
可构造集合上层化存在量化的稳定性来自[层]{.term-ref #stage}一章，`T`{.Agda} 是稳定读法的真值对象。
<!--ja-->
構成可能集合上の層化存在量化の安定性は段階の章から来る。`T`{.Agda} は安定な読み方の真理値対象である。
<!--/-->

```agda
  open L.Stage {ℓ} Ω♯r using ( stable∃L )
  private module T = TruthValues (stableTruth S)
```

<!--en-->
**Theorem** (`agree`{.Agda}) Under the description principle, the sheaf reading and the stable reading of every formula imply each other.
<!--zh-->
**定理** (`agree`{.Agda}) 在描述原理之下，每个公式的层读法与稳定读法互相蕴涵。
<!--ja-->
**定理** (`agree`{.Agda}) 記述原理のもとで、すべての論理式の層の読み方と安定な読み方は互いを導く。
<!--/-->

```agda
  agree : ∀ {n} (φ : Formula S n) (γ : Vec S n)
        → (⟨ γ C.⊨ φ ⟩♯ → ⟨ γ C.Stable.⊨ φ ⟩♯) × (⟨ γ C.Stable.⊨ φ ⟩♯ → ⟨ γ C.⊨ φ ⟩♯)
```

<!--en-->
**Proof** By induction on `φ`{.Agda}, as for `agreeΔ₀`{.Agda}, whose cases the atoms reuse. Conjunction, implication, falsity and the universal quantifiers, bounded or not, are assembled from their parts.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳，与 `agreeΔ₀`{.Agda} 相同，原子情形直接沿用它。合取、蕴涵、假以及有界或无界的全称量词由各部分组装而成。
<!--ja-->
**証明** `agreeΔ₀`{.Agda} と同じく `φ`{.Agda} についての帰納による。原子の場合はその場合をそのまま使う。連言、含意、偽、そして有界かどうかを問わず全称量化子は、部分から組み立てる。
<!--/-->

```agda
  agree (t ∈̇ u) γ = agreeΔ₀ Ω♯r (δ-∈ {t = t} {u}) γ
  agree (t ≐ u) γ = agreeΔ₀ Ω♯r (δ-≐ {t = t} {u}) γ
  agree (φ ∧̇ ψ) γ = (λ h → agree φ γ .fst (h .fst) , agree ψ γ .fst (h .snd))
                  , (λ h → agree φ γ .snd (h .fst) , agree ψ γ .snd (h .snd))
```

<!--en-->
Implication converts its antecedent in the opposite direction; falsity and the universal quantifier are pointwise.
<!--zh-->
蕴涵按相反的方向转换前件；假与全称量词逐点处理。
<!--ja-->
含意は前件を逆向きに変換する。偽と全称量化子は点ごとに扱う。
<!--/-->

```agda
  agree (φ ⇒̇ ψ) γ = (λ f a → agree ψ γ .fst (f (agree φ γ .snd a)))
                  , (λ f a → agree ψ γ .snd (f (agree φ γ .fst a)))
  agree ⊥̇ γ = (λ b → ⊥*-rec b) , (λ b → ⊥*-rec b)
  agree (∀̇ φ) γ = (λ h x → agree φ (x ∷ γ) .fst (h x)) , (λ h x → agree φ (x ∷ γ) .snd (h x))
```

<!--en-->
The bounded universal quantifier converts the membership in its bound through `sameValue`{.Agda}.
<!--zh-->
有界全称量词经 `sameValue`{.Agda} 转换界中的成员关系。
<!--ja-->
有界な全称量化子は、上界への帰属を `sameValue`{.Agda} を通して変換する。
<!--/-->

```agda
  agree (∀̇∈ t φ) γ =
      (λ h x m → agree φ (x ∷ γ) .fst (h x (SV.∈→ (subst (λ v → ⟨ x ∈ˢ v ⟩♯) (sym (sameValue Ω♯r t γ)) m))))
    , (λ h x m → agree φ (x ∷ γ) .snd (h x (subst (λ v → ⟨ x ∈ˢ v ⟩♯) (sameValue Ω♯r t γ) (SV.∈← m))))
```

<!--en-->
Disjunction and the existential quantifiers are sheaf existentials in the one reading and double negations in the other. The way back passes through the double negation of the sheaf formula, which is stable by `ER.stable⊨`{.Agda}; this is the step that consumes the description principle.
<!--zh-->
析取与存在量词在一种读法中是层化存在量化，在另一种读法中是双重否定。返回的方向经过层读法公式的双重否定，而它由 `ER.stable⊨`{.Agda} 是稳定的；正是这一步消耗描述原理。
<!--ja-->
選言と存在量化子は、一方の読み方では層化存在量化、他方では二重否定である。戻りの方向は層の読み方の論理式の二重否定を通り、それは `ER.stable⊨`{.Agda} により安定である。記述原理を消費するのはこの段階である。
<!--/-->

```agda
  agree (φ ∨̇ ψ) γ =
      (λ s → ∥∥♯→¬¬ (map♯ (⊎-rec (λ a → inl (agree φ γ .fst a)) (λ b → inr (agree ψ γ .fst b))) s))
    , (λ nn → ER.stable⊨ (φ ∨̇ ψ) γ λ k → nn (rec₁ isProp⊥ λ s →
        k ∣ ⊎-rec (λ a → inl (agree φ γ .snd a)) (λ b → inr (agree ψ γ .snd b)) s ∣♯))
```

<!--en-->
The unbounded existential is the main case: its sheaf form quantifies over all constructible sets.
<!--zh-->
无界存在量词是主要的情形：它的层形式量化所有可构造集合。
<!--ja-->
有界でない存在量化子が主な場合である。その層の形はすべての構成可能集合を量化する。
<!--/-->

```agda
  agree (∃̇ φ) γ =
      (λ s → ∥∥♯→¬¬ (map♯ (λ (x , h) → x , agree φ (x ∷ γ) .fst h) s))
    , (λ nn → ER.stable⊨ (∃̇ φ) γ λ k → nn (rec₁ isProp⊥ λ (x , h) → k ∣ x , agree φ (x ∷ γ) .snd h ∣♯))
```

<!--en-->
The bounded existential is the same, with the membership in its bound converted through `sameValue`{.Agda}.
<!--zh-->
有界存在量词相同，界中的成员关系经 `sameValue`{.Agda} 转换。
<!--ja-->
有界な存在量化子も同じであり、上界への帰属は `sameValue`{.Agda} を通して変換する。
<!--/-->

```agda
  agree (∃̇∈ t φ) γ =
      (λ s → ∥∥♯→¬¬ (map♯ (λ (x , m , h) → x , subst (λ v → ⟨ x ∈ˢ v ⟩♯) (sameValue Ω♯r t γ) (SV.∈← m)
                                              , agree φ (x ∷ γ) .fst h) s))
    , (λ nn → ER.stable⊨ (∃̇∈ t φ) γ λ k → nn (rec₁ isProp⊥ λ (x , m , h) →
        k ∣ x , SV.∈→ (subst (λ v → ⟨ x ∈ˢ v ⟩♯) (sym (sameValue Ω♯r t γ)) m) , agree φ (x ∷ γ) .snd h ∣♯))
```

<!--en-->
Replacement in the model states its hypothesis in the truth values, and `replacement-from-data`{.Agda} reduces it to the form with the images given as data, using two facts about the stable reading. The first is extraction: a unique stable predicate on constructible sets that holds up to double negation has a solution as data. The double negation becomes a sheaf existential by `stable∃L`{.Agda}, and the constructible sets form a sheaf at level `ℓ`{.Agda} (`C.isSheafL`{.Agda}), from which `extract`{.Agda} recovers the unique solution.
<!--zh-->
模型中的替换在真值中陈述它的前提，`replacement-from-data`{.Agda} 用稳定读法的两个事实，把它化归为以数据给出像的形式。第一个事实是提取：在双重否定意义下成立、关于可构造集合的唯一稳定谓词，有作为数据的解。双重否定由 `stable∃L`{.Agda} 变为层化存在量化，而可构造集合在等级 `ℓ`{.Agda} 上构成[层]{.term-ref #sheaf} (`C.isSheafL`{.Agda})，`extract`{.Agda} 由此取回唯一的解。
<!--ja-->
モデルでの置換はその仮定を真理値で述べ、`replacement-from-data`{.Agda} は安定な読み方についての二つの事実を使って、それを像がデータとして与えられた形に帰着させる。一つ目は抽出である。構成可能集合上の一意な安定な述語が二重否定の意味で成り立つなら、データとしての解をもつ。二重否定は `stable∃L`{.Agda} により層化存在量化になり、構成可能集合はレベル `ℓ`{.Agda} で層をなす (`C.isSheafL`{.Agda}) ので、`extract`{.Agda} が一意な解を取り戻す。
<!--/-->

```agda
  private
    extractsL : Extracts (stableTruth S)
    extractsL f unique nn = extract C.isSheafL (λ y → f y .fst) (λ y → lowerNull (f y .fst) (f y .snd)) unique
      (stable∃L ds (λ y → f y .fst , lowerNull (f y .fst) (f y .snd)) (λ y → null→stable (f y))
        λ k → nn (rec₁ isProp⊥ λ t → k ∣ t ∣♯))
```

<!--en-->
The second fact is the data form of replacement in the stable reading. Its hypothesis, a contractible type of values for each member, carries over to the sheaf reading by `agree`{.Agda}, and the replacement of the axiom chapter gives the image. The image is specified by a sheaf existential over the members, which `transferSetOf`{.Agda} turns into the double negation of the stable reading.
<!--zh-->
第二个事实是稳定读法中替换的数据形式。它的前提，即每个成员处取值的类型可缩，由 `agree`{.Agda} 搬到层读法中，公理章节的替换给出像。像由对成员的层化存在量化来刻画，`transferSetOf`{.Agda} 把它变成稳定读法的双重否定。
<!--ja-->
二つ目は、安定な読み方での置換のデータの形である。その仮定、すなわち各成員での値の型が可縮であることは `agree`{.Agda} によって層の読み方へ移り、公理の章の置換が像を与える。像は成員にわたる層化存在量化で指定され、`transferSetOf`{.Agda} がそれを安定な読み方の二重否定に変える。
<!--/-->

```agda
    imageL : (a : S) (φ : Formula S 2)
           → ((x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) C.Stable.⊨ φ ⟩♯))
           → isContr (St.SetOf (λ y → T.∃[ (λ x → (x ∈ˢ a) T.∧ ((y ∷ x ∷ []) C.Stable.⊨ φ)) ]))
```

<!--en-->
The image is the replacement of the axiom chapter at the hypothesis `fc₀`{.Agda}, transferred: a sheaf existential implies its double negation, and back the double negation suffices.
<!--zh-->
像是公理章节在前提 `fc₀`{.Agda} 下的替换，再经转移：层化存在量化蕴涵它的双重否定，反过来双重否定就够了。
<!--ja-->
像は、仮定 `fc₀`{.Agda} での公理の章の置換を移したものである。層化存在量化はその二重否定を導き、逆向きは二重否定で足りる。
<!--/-->

```agda
    imageL a φ fc = transferSetOf Ω♯r _ _ (AF.hasReplacementL a φ fc₀)
      (λ y s → ∥∥♯→¬¬ (map♯ (λ (x , m , h) → x , SV.∈← m , agree φ (y ∷ x ∷ []) .fst h) s))
      (λ y q k → q (rec₁ isProp⊥ λ (x , m , h) → k ∣ x , SV.∈→ m , agree φ (y ∷ x ∷ []) .snd h ∣♯))
      where
```

<!--en-->
The hypothesis in the sheaf reading: the centre of the stable hypothesis `c`{.Agda} at `x`{.Agda} is a value, and every value equals it, both read through `agree`{.Agda}.
<!--zh-->
层读法中的前提：稳定前提在 `x`{.Agda} 处的 `c`{.Agda} 的中心是一个取值，每个取值都等于它，二者都经 `agree`{.Agda} 来读。
<!--ja-->
層の読み方での仮定。`x`{.Agda} での安定な仮定 `c`{.Agda} の中心は値であり、どの値もそれに等しい。どちらも `agree`{.Agda} を通して読む。
<!--/-->

```agda
      fc₀ : (x : S) → x .fst ∈ᵗ a .fst → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) C.⊨ φ ⟩♯)
      fc₀ x m = (c .fst .fst , agree φ (c .fst .fst ∷ x ∷ []) .snd (c .fst .snd))
              , λ (y , h) → Σ≡Prop (λ y → ((y ∷ x ∷ []) C.⊨ φ) .fst .snd)
                                   (cong (λ p → p .fst) (c .snd (y , agree φ (y ∷ x ∷ []) .fst h)))
        where
```

<!--en-->
The contractible type `c`{.Agda} is the stable hypothesis at `x`{.Agda}, whose membership is read with `SV.∈←`{.Agda}.
<!--zh-->
可缩类型 `c`{.Agda} 是稳定前提在 `x`{.Agda} 处的值，其中的成员关系用 `SV.∈←`{.Agda} 来读。
<!--ja-->
可縮な型 `c`{.Agda} は `x`{.Agda} での安定な仮定であり、その帰属は `SV.∈←`{.Agda} で読む。
<!--/-->

```agda
        c = fc x (SV.∈← m)
```

<!--en-->
**Construction** (`liftL`{.Agda}) Separation and replacement for every formula, and the power set, lift the basic model to ZF. Separation is the separation of the axiom chapter, transferred by `agree`{.Agda}. Replacement is `replacement-from-data`{.Agda} at the extraction `extractsL`{.Agda} and the image `imageL`{.Agda}; equality of constructible sets is reflected by `C.L≡`{.Agda}. The power set is specified by inclusion, a universal statement that is the same function type in both readings once the memberships are converted.
<!--zh-->
**构造** (`liftL`{.Agda}) 对任意公式的分离与替换，以及幂集，把基本模型提升为 ZF。分离就是公理章节的分离，由 `agree`{.Agda} 转移。替换是取提取 `extractsL`{.Agda} 与像 `imageL`{.Agda} 的 `replacement-from-data`{.Agda}；可构造集合的相等由 `C.L≡`{.Agda} 反映。幂集由包含关系刻画，这是一个全称陈述，在转换成员关系之后，在两种读法中是同一个函数类型。
<!--ja-->
**構成** (`liftL`{.Agda}) 任意の論理式による分出と置換、および冪集合が、基本モデルを ZF へ持ち上げる。分出は公理の章の分出を `agree`{.Agda} で移したものである。置換は、抽出 `extractsL`{.Agda} と像 `imageL`{.Agda} での `replacement-from-data`{.Agda} であり、構成可能集合の相等は `C.L≡`{.Agda} が反映する。冪集合は包含で指定される。これは全称的な主張であり、帰属を変換すれば二つの読み方で同じ関数型である。
<!--/-->

```agda
  liftL : BasicLift
  liftL = record
    { hasSeparation  = λ a φ → transferSetOf Ω♯r _ _ (AF.hasSeparationL a φ)
        (λ x h → SV.∈← (h .fst) , agree φ (x ∷ []) .fst (h .snd))
        (λ x h k → k (SV.∈→ (h .fst) , agree φ (x ∷ []) .snd (h .snd)))
```

<!--en-->
Replacement passes from the data form `imageL`{.Agda} to the axiom by `replacement-from-data`{.Agda}.
<!--zh-->
替换由 `replacement-from-data`{.Agda} 从数据形式 `imageL`{.Agda} 过渡到公理。
<!--ja-->
置換は `replacement-from-data`{.Agda} によって、データの形 `imageL`{.Agda} から公理へ移る。
<!--/-->

```agda
    ; hasReplacement = replacement-from-data extractsL (λ p → C.L≡ (SV.≈→ p)) imageL
```

<!--en-->
The power set is transferred pointwise, converting the memberships.
<!--zh-->
幂集逐点转移，转换其中的成员关系。
<!--ja-->
冪集合は帰属を変換しながら点ごとに移す。
<!--/-->

```agda
    ; hasPower       = λ a → transferSetOf Ω♯r _ _ (AP.hasPowerL a)
        (λ x h z m → SV.∈← (h z (SV.∈→ m)))
        (λ x h k → k (λ z m → SV.∈→ (h z (SV.∈← m)))) }
```

<!--en-->
**Theorem** (`L⊨ZF`{.Agda}) Under the description principle and Ω♯-resizing, the constructible universe is a model of ZF in the stable reading: the basic model assembled with its lift.
<!--zh-->
**定理** (`L⊨ZF`{.Agda}) 在描述原理与 Ω♯ 降级之下，可构造宇宙在稳定读法中是 ZF 的模型：它是基本模型与其提升的合成。
<!--ja-->
**定理** (`L⊨ZF`{.Agda}) 記述原理と Ω♯ リサイズのもとで、構成可能宇宙は安定な読み方で ZF のモデルである。それは基本モデルとその持ち上げを組み上げたものである。
<!--/-->

```agda
  L⊨ZF : isZFModel
  L⊨ZF = assembleBasic (L⊨Basic Ω♯r) liftL
```

<!--en-->
**Theorem** (`L⊨ZFC`{.Agda}) Under the description principle and Ω♯-resizing, the constructible universe is a model of ZFC: choice holds in it, by the well-order of its sets.
<!--zh-->
**定理** (`L⊨ZFC`{.Agda}) 在描述原理与 Ω♯ 降级之下，可构造宇宙是 ZFC 的模型：凭借其集合的良序，选择公理在其中成立。
<!--ja-->
**定理** (`L⊨ZFC`{.Agda}) 記述原理と Ω♯ リサイズのもとで、構成可能宇宙は ZFC のモデルである。その集合の整列順序によって、選択公理がその中で成り立つ。
<!--/-->

```agda
  L⊨ZFC : isZFCModel
  L⊨ZFC = record { zf = L⊨ZF ; hasChoice = CT.hasChoiceL L⊨ZF }
```

</div>
</details>

<!--en-->
## The constructible universe inside the hierarchy

The two theorems above look at the constructible universe through its own structure [Stable.𝒮ʟ](L.Constructible.html#Stable.𝒮ʟ){.Agda}. Its sets, however, are sets of the cumulative hierarchy, and classical set theory has a name for the way such a class can sit inside the universe. An [inner model]{.term-intro #inner-model} is a transitive class that contains every ordinal and satisfies the axioms of ZF. Each condition has a role. Transitivity says that if `x`{.Agda} belongs to the class, so does every element of `x`{.Agda}; a set of the class therefore has the same elements inside the class as in the universe. Containing every ordinal says that the class is as tall as the universe: it reaches every point of the sequence of ordinals. The axioms say that the class, with the membership it inherits, is a universe of set theory in its own right.

The three conditions can already be expressed in the book. A class of the hierarchy is a predicate `M : V♯ → hProp (ℓ-suc ℓ)`{.Agda}, of the same type as the class `isL`{.Agda} of constructible sets. Transitivity is `Transitive`{.Agda}, the notion that the chapter on the constructible universe applies to `isL`{.Agda}. The ordinals are the sets that satisfy `IsOrd`{.Agda}. The structure that a class carries is the restriction `SV.𝒮ᵥ ↾ M`{.Agda} of the stable structure of the hierarchy, and the axioms of ZF are the record `isZFModel`{.Agda} at that structure. Accordingly `Transitive`{.Agda} is taken from `TruthView`{.Agda} at the stable structure.
<!--zh-->
## 累积层级中的可构造宇宙

上面两条定理通过可构造宇宙自身的结构 [Stable.𝒮ʟ](L.Constructible.html#Stable.𝒮ʟ){.Agda} 来看待它。然而它的集合都是累积层级中的集合，而对于这样的类怎样处在宇宙之中，经典集合论有一个专门的名称。[内模型]{.term-intro #inner-model}是包含所有序数并满足 ZF 公理的传递类。每个条件各有作用。传递性是说，若 `x`{.Agda} 属于这个类，则 `x`{.Agda} 的每个元素也属于它；因此类中的集合在类内拥有的元素，与它在宇宙中的元素相同。包含所有序数是说，这个类与宇宙一样高：它到达序数序列的每一处。公理则是说，这个类连同它继承的成员关系，本身就是一个集合论的宇宙。

这三个条件在本书中都已经可以表达。累积层级上的类是谓词 `M : V♯ → hProp (ℓ-suc ℓ)`{.Agda}，与可构造集合的类 `isL`{.Agda} 类型相同。传递性是 `Transitive`{.Agda}，可构造宇宙一章正是把它用于 `isL`{.Agda}。序数是满足 `IsOrd`{.Agda} 的集合。一个类所带的结构是累积层级稳定结构的限制 `SV.𝒮ᵥ ↾ M`{.Agda}，而 ZF 的公理是该结构处的 record `isZFModel`{.Agda}。相应地，`Transitive`{.Agda} 取自稳定结构处的 `TruthView`{.Agda}。
<!--ja-->
## 累積階層の中の構成可能宇宙

上の二つの定理は、構成可能宇宙をそれ自身の構造 [Stable.𝒮ʟ](L.Constructible.html#Stable.𝒮ʟ){.Agda} を通して見ている。しかしその集合は累積階層の集合であり、このようなクラスが宇宙の中にどう収まっているかについて、古典的な集合論には決まった名前がある。[内部モデル]{.term-intro #inner-model}とは、すべての順序数を含み、ZF の公理を満たす推移的クラスである。それぞれの条件には役割がある。推移性は、`x`{.Agda} がクラスに属するなら `x`{.Agda} の要素もすべてクラスに属することをいう。したがって、クラスの集合がクラスの中でもつ要素は、宇宙の中でもつ要素と同じである。すべての順序数を含むことは、クラスが宇宙と同じ高さをもつこと、すなわち順序数の列のどこにでも届くことをいう。公理は、クラスが受け継いだ帰属関係とともに、それ自体で集合論の宇宙であることをいう。

三つの条件はどれも、本書ですでに表現できる。累積階層のクラスは述語 `M : V♯ → hProp (ℓ-suc ℓ)`{.Agda} であり、構成可能な集合のクラス `isL`{.Agda} と同じ型をもつ。推移性は `Transitive`{.Agda} であり、構成可能宇宙の章はそれを `isL`{.Agda} に適用している。順序数は `IsOrd`{.Agda} を満たす集合である。クラスがもつ構造は累積階層の安定な構造の制限 `SV.𝒮ᵥ ↾ M`{.Agda} であり、ZF の公理はその構造での record `isZFModel`{.Agda} である。それに合わせて、`Transitive`{.Agda} は安定な構造での `TruthView`{.Agda} から取る。
<!--/-->

```agda
open TruthView SV.𝒮ᵥ (stableTruth V♯) using ( Transitive )
```

<!--en-->
The ordinal predicate `IsOrd`{.Agda} belongs to the chapter on the constructible universe, which takes an instance `Ω♯r`{.Agda} of Ω♯-resizing as its parameter. The definition is therefore stated in a block with that parameter. The instance serves only to name the ordinals: `IsOrd`{.Agda} is built from transitivity and does not use it.
<!--zh-->
序数谓词 `IsOrd`{.Agda} 属于可构造宇宙一章，而该章以 Ω♯ 降级的实例 `Ω♯r`{.Agda} 为参数。因此这个定义写在带有该参数的块中。这个实例只用来指称序数：`IsOrd`{.Agda} 由传递性构成，并不使用它。
<!--ja-->
順序数の述語 `IsOrd`{.Agda} は構成可能宇宙の章に属し、その章は Ω♯ リサイズの実例 `Ω♯r`{.Agda} を引数にとる。そのため、この定義はその引数をもつブロックの中で述べる。この実例は順序数を名指すためだけにある。`IsOrd`{.Agda} は推移性から作られていて、それを使わない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (Ω♯r : Ω♯Resizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Opening that chapter at `Ω♯r`{.Agda} brings `IsOrd`{.Agda} into scope: a set is an ordinal when it is transitive and each of its elements is transitive.
<!--zh-->
在 `Ω♯r`{.Agda} 处打开该章，`IsOrd`{.Agda} 便进入作用域：集合是序数，当且仅当它传递，且它的每个元素都传递。
<!--ja-->
その章を `Ω♯r`{.Agda} で開くと、`IsOrd`{.Agda} がスコープに入る。集合が順序数であるとは、推移的で、その要素がどれも推移的であることをいう。
<!--/-->

```agda
  open L.Constructible {ℓ} Ω♯r using ( IsOrd )
```

<!--en-->
**Definition** (`isInnerModel`{.Agda}) A class `M`{.Agda} of the hierarchy is an inner model when it is transitive, contains every ordinal, and its restricted structure is a model of ZF. The record has one field for each condition. The first field, `transitive`{.Agda}, is transitivity.
<!--zh-->
**定义** (`isInnerModel`{.Agda}) 累积层级上的类 `M`{.Agda} 是内模型，当且仅当它是传递的、包含所有序数，并且其限制结构是 ZF 的模型。这个 record 为每个条件各设一个字段。第一个字段 `transitive`{.Agda} 是传递性。
<!--ja-->
**定義** (`isInnerModel`{.Agda}) 累積階層のクラス `M`{.Agda} が内部モデルであるとは、推移的であり、すべての順序数を含み、その制限された構造が ZF のモデルであることをいう。この record は条件ごとに一つのフィールドをもつ。最初のフィールド `transitive`{.Agda} は推移性である。
<!--/-->

```agda
  record isInnerModel (M : V♯ → hProp (ℓ-suc ℓ)) : Type (ℓ-suc (ℓ-suc ℓ)) where
    field
      transitive : Transitive M
```

<!--en-->
The field `ordinals`{.Agda} asks that every ordinal `α`{.Agda} of the hierarchy belong to the class. These are the ordinals of the whole hierarchy, so this field makes the class as tall as `V♯`{.Agda}.
<!--zh-->
字段 `ordinals`{.Agda} 要求累积层级的每个序数 `α`{.Agda} 都属于这个类。这里的序数是整个累积层级的序数，所以正是这个字段使这个类与 `V♯`{.Agda} 一样高。
<!--ja-->
フィールド `ordinals`{.Agda} は、累積階層のすべての順序数 `α`{.Agda} がクラスに属することを求める。これは階層全体の順序数なので、このフィールドによってクラスは `V♯`{.Agda} と同じ高さをもつ。
<!--/-->

```agda
      ordinals   : (α : V♯) → IsOrd α → α ∈ᶜ M
```

<!--en-->
The field `zf`{.Agda} asks that the restricted structure `SV.𝒮ᵥ ↾ M`{.Agda} be a model of ZF in the stable reading. Its elements are the sets of `M`{.Agda} paired with proofs that they belong to `M`{.Agda}, and its membership is that of the hierarchy, read on the first components. Transitivity is what makes this inherited membership the right one: an element of the class has no elements outside it.
<!--zh-->
字段 `zf`{.Agda} 要求限制结构 `SV.𝒮ᵥ ↾ M`{.Agda} 在稳定读法中是 ZF 的模型。它的元素是 `M`{.Agda} 中的集合连同它们属于 `M`{.Agda} 的证明，它的成员关系就是累积层级的成员关系，在第一分量上读取。正是传递性使这个继承来的成员关系恰当：类中的集合没有落在类外的元素。
<!--ja-->
フィールド `zf`{.Agda} は、制限された構造 `SV.𝒮ᵥ ↾ M`{.Agda} が安定な読み方で ZF のモデルであることを求める。その要素は `M`{.Agda} の集合と、それが `M`{.Agda} に属する証明の組であり、その帰属関係は階層の帰属関係を第一成分で読んだものである。この受け継いだ帰属関係を正しいものにするのが推移性である。クラスの集合は、クラスの外に要素をもたない。
<!--/-->

```agda
      zf         : FOL.ZFModel.isZFModel (SV.𝒮ᵥ ↾ M) stableTruth
```

</div>
</details>

<!--en-->
The constructible universe meets the three conditions with results proved earlier, and these results consume different parts of the assumption. Transitivity and the ordinals come from chapters that take only Ω♯-resizing, while the model of ZF is `L⊨ZF`{.Agda}, which also spends the description principle. The theorem therefore takes the same two assumptions as `L⊨ZF`{.Agda}, and the description principle is consumed only by its last field.
<!--zh-->
可构造宇宙用前面已经证明的结果满足这三个条件，而这些结果消耗假设的不同部分。传递性与序数来自只接受 Ω♯ 降级的章节，ZF 的模型则是 `L⊨ZF`{.Agda}，它还花费描述原理。因此这条定理接受与 `L⊨ZF`{.Agda} 相同的两条假设，而描述原理只被它的最后一个字段消耗。
<!--ja-->
構成可能宇宙は、前に証明した結果によって三つの条件を満たし、それらの結果は仮定の異なる部分を消費する。推移性と順序数は Ω♯ リサイズだけをとる章から来るが、ZF のモデルは `L⊨ZF`{.Agda} であり、記述原理も使う。したがってこの定理は `L⊨ZF`{.Agda} と同じ二つの仮定をとり、記述原理を消費するのは最後のフィールドだけである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The block takes both assumptions, `ds`{.Agda} and `Ω♯r`{.Agda}. At `Ω♯r`{.Agda} it opens the class `isL`{.Agda} with its transitivity `isL-trans`{.Agda}, and the lemma `isL-ord`{.Agda} of the chapter that locates the ordinals in the stages.
<!--zh-->
这个块接受两条假设 `ds`{.Agda} 与 `Ω♯r`{.Agda}。它在 `Ω♯r`{.Agda} 处打开类 `isL`{.Agda} 及其传递性 `isL-trans`{.Agda}，以及在各[层]{.term-ref #stage}中定位序数的那一章的引理 `isL-ord`{.Agda}。
<!--ja-->
このブロックは二つの仮定 `ds`{.Agda} と `Ω♯r`{.Agda} をとる。`Ω♯r`{.Agda} で、クラス `isL`{.Agda} とその推移性 `isL-trans`{.Agda}、および順序数を段階の中に位置付ける章の補題 `isL-ord`{.Agda} を開く。
<!--/-->

```agda
  open L.Constructible {ℓ} Ω♯r using ( isL; isL-trans )
  open L.Ordinal.Stages {ℓ} Ω♯r using ( isL-ord )
```

<!--en-->
**Theorem** (`isInnerModelL`{.Agda}) Under the description principle and Ω♯-resizing, the constructible universe is an inner model of the cumulative hierarchy. The record is assembled from three results. Transitivity is `isL-trans`{.Agda}, applied after the stable membership is read with `SV.∈→`{.Agda}: stages are transitive, so an element of a set in a stage with an ordinal index lies in the same stage.
<!--zh-->
**定理** (`isInnerModelL`{.Agda}) 在描述原理与 Ω♯ 降级之下，可构造宇宙是累积层级的内模型。这个 record 由三个结果装配而成。传递性是 `isL-trans`{.Agda}，在用 `SV.∈→`{.Agda} 读出稳定成员关系之后应用：各[层]{.term-ref #stage}是传递的，所以以序数为索引的某[层]{.term-ref #stage}中的集合，其元素也在同一[层]{.term-ref #stage}中。
<!--ja-->
**定理** (`isInnerModelL`{.Agda}) 記述原理と Ω♯ リサイズのもとで、構成可能宇宙は累積階層の内部モデルである。この record は三つの結果から組み立てる。推移性は、安定な帰属を `SV.∈→`{.Agda} で読んだあとに適用する `isL-trans`{.Agda} である。段階は推移的なので、順序数を添字とする段階にある集合の要素は、同じ段階にある。
<!--/-->

```agda
  isInnerModelL : isInnerModel Ω♯r isL
  isInnerModelL = record
    { transitive = λ m → isL-trans (SV.∈→ m)
```

<!--en-->
Every ordinal is constructible, because it appears at its successor stage (`isL-ord`{.Agda}). The restricted structure `SV.𝒮ᵥ ↾ isL`{.Agda} is by definition the structure [Stable.𝒮ʟ](L.Constructible.html#Stable.𝒮ʟ){.Agda}, so its model of ZF is `L⊨ZF`{.Agda} at the same two assumptions.
<!--zh-->
每个序数都是可构造的，因为它出现在其后继层中 (`isL-ord`{.Agda})。限制结构 `SV.𝒮ᵥ ↾ isL`{.Agda} 按定义就是结构 [Stable.𝒮ʟ](L.Constructible.html#Stable.𝒮ʟ){.Agda}，所以它是 ZF 的模型这一点，就是同样两条假设下的 `L⊨ZF`{.Agda}。
<!--ja-->
すべての順序数は構成可能である。その後者段階に現れるからである (`isL-ord`{.Agda})。制限された構造 `SV.𝒮ᵥ ↾ isL`{.Agda} は定義により構造 [Stable.𝒮ʟ](L.Constructible.html#Stable.𝒮ʟ){.Agda} なので、それが ZF のモデルであることは、同じ二つの仮定のもとでの `L⊨ZF`{.Agda} である。
<!--/-->

```agda
    ; ordinals   = isL-ord
    ; zf         = L⊨ZF ds Ω♯r }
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
| separation and replacement for every formula | the description principle | `liftL`{.Agda} |
| power set | the description principle | `liftL`{.Agda} |
| choice | the description principle | [hasChoiceL](L.Choice.Transversal.html#hasChoiceL){.Agda} |
: Which of the two assumptions each axiom of ZFC consumes in the constructible universe

The axiom chapters prove the axioms in the sheaf reading. The stable reading of the theorems receives them through `transferSetOf`{.Agda}: for the basic axioms the two readings of the specifications agree with no assumption (`agreeΔ₀`{.Agda} for the `Δ₀`{.Agda} formulas), and for the rest they agree under the description principle (`agree`{.Agda}). Compared with the cumulative hierarchy, the constructible universe pays Ω♯-resizing up front, to form its stages, and then gets union for free; it pays the description principle wherever an argument quantifies over the whole universe, because there a witness is found in the least stage that may contain one, and that stage exists as data only by a definite description one level up.

Finally, `isInnerModel`{.Agda} defines an inner model of the hierarchy: a class that is transitive, contains every ordinal and restricts to a model of ZF. By `isInnerModelL`{.Agda}, the constructible universe is an inner model of `V♯`{.Agda}. Its transitivity and its ordinals need only Ω♯-resizing, and the description principle enters only through `L⊨ZF`{.Agda}.
<!--zh-->
## 小结

从两个 record 与选择字段读出的该定理的账目：

| 公理 | 消耗 | 提供者 |
| --- | --- | --- |
| 可构造宇宙的构造 | Ω♯ 降级 | [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} |
| 外延、基础、空集、配对、并 | 不再需要 | `L⊨Basic`{.Agda} |
| 按 `Δ₀`{.Agda} 公式分离、无穷 | 不再需要 | `L⊨Basic`{.Agda} |
| 对任意公式的分离与替换 | 描述原理 | `liftL`{.Agda} |
| 幂集 | 描述原理 | `liftL`{.Agda} |
| 选择 | 描述原理 | [hasChoiceL](L.Choice.Transversal.html#hasChoiceL){.Agda} |
: 在可构造宇宙中，ZFC 的每条公理消耗两条假设中的哪一条

各公理章节在层读法中证明公理。定理的稳定读法经由 `transferSetOf`{.Agda} 接收它们：对基本公理，两种读法的规格无需任何假设就一致 (对 `Δ₀`{.Agda} 公式是 `agreeΔ₀`{.Agda})；对其余公理，它们在描述原理之下一致 (`agree`{.Agda})。与累积层级相比，可构造宇宙先为构造各[层]{.term-ref #stage}付出 Ω♯ 降级，于是并集无需另付；凡是论证量化整个宇宙之处，它都要付出描述原理，因为在那里见证要在可能含有它的最小[层]{.term-ref #stage}中寻找，而这个[层]{.term-ref #stage}只有借高一级的限定摹状词才作为数据存在。

最后，`isInnerModel`{.Agda} 定义了累积层级的内模型：一个传递的、包含所有序数、并且限制后是 ZF 模型的类。由 `isInnerModelL`{.Agda}，可构造宇宙是 `V♯`{.Agda} 的内模型。它的传递性与序数只需要 Ω♯ 降级，描述原理只经由 `L⊨ZF`{.Agda} 进入。
<!--ja-->
## まとめ

二つの record と選択のフィールドから読み取れる、この定理の帳簿は次のとおりである。

| 公理 | 消費 | 与えるもの |
| --- | --- | --- |
| 構成可能宇宙の構成 | Ω♯ リサイズ | [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} |
| 外延性、基礎、空集合、対、和集合 | それ以上は不要 | `L⊨Basic`{.Agda} |
| `Δ₀`{.Agda} の論理式による分出、無限 | それ以上は不要 | `L⊨Basic`{.Agda} |
| 任意の論理式による分出と置換 | 記述原理 | `liftL`{.Agda} |
| 冪集合 | 記述原理 | `liftL`{.Agda} |
| 選択 | 記述原理 | [hasChoiceL](L.Choice.Transversal.html#hasChoiceL){.Agda} |
: 構成可能宇宙において、ZFC の各公理が二つの仮定のどちらを消費するか

公理の章は公理を層の読み方で証明する。定理の安定な読み方は `transferSetOf`{.Agda} を通してそれを受け取る。基本公理では二つの読み方の仕様は仮定なしに一致し (`Δ₀`{.Agda} の論理式では `agreeΔ₀`{.Agda})、残りの公理では記述原理のもとで一致する (`agree`{.Agda})。累積階層と比べると、構成可能宇宙は段階を作るために先に Ω♯ リサイズを支払い、そのおかげで和集合は追加の支払いなしに得られる。宇宙全体を量化する論証では、どこでも記述原理を支払う。そこでは証人を、それを含みうる最小の段階で探すが、その段階は一つ上のレベルの確定記述によってはじめてデータとして存在するからである。

最後に、`isInnerModel`{.Agda} は階層の内部モデルを定義する。それは推移的で、すべての順序数を含み、制限すると ZF のモデルになるクラスである。`isInnerModelL`{.Agda} により、構成可能宇宙は `V♯`{.Agda} の内部モデルである。その推移性と順序数は Ω♯ リサイズだけを必要とし、記述原理は `L⊨ZF`{.Agda} を通してだけ入る。
<!--/-->
