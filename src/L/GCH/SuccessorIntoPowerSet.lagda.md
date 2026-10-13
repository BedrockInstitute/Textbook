```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Injecting the successor cardinal into the power set
<!--zh-->
# 把后继基数单射到幂集
<!--ja-->
# 後続基数を冪集合へ単射する
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter proves inside the constructible universe that, given a set `κ`{.Agda}, a successor cardinal `δ`{.Agda} of `κ`{.Agda} and a coded injection of the power set of `κ`{.Agda} into `δ`{.Agda}, there is a coded injection of `δ`{.Agda} into the power set (`succ-into-power`{.Agda}). The proof pulls the order of ordinals back to the power set, collapses it to an ordinal and uses Cantor's diagonal argument to show that this ordinal does not belong to the successor cardinal. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.

Cantor's theorem, proved first inside the constructible universe, says that the power set of `κ`{.Agda} does not inject into `κ`{.Agda}. Suppose now that a graph `G`{.Agda} codes an injection of the power set into `δ`{.Agda}. The membership order of `δ`{.Agda} pulled back along `G`{.Agda} well-orders the power set, and its Mostowski collapse is an ordinal. If this ordinal belonged to `δ`{.Agda}, minimality of the successor cardinal would inject it into `κ`{.Agda}, and composing the injections would contradict Cantor's theorem. So `δ`{.Agda} is contained in the ordinal, and the inverse of the collapse carries `δ`{.Agda} into the power set.
<!--zh-->
本章在可构造宇宙内部证明：给定一个集合 `κ`{.Agda}、`κ`{.Agda} 的后继基数 `δ`{.Agda}，以及 `κ`{.Agda} 的幂集到 `δ`{.Agda} 的编码单射，就有 `δ`{.Agda} 到幂集的编码单射 (`succ-into-power`{.Agda})。证明把序数的序沿给定单射拉回到幂集，塌缩为一个序数，再用 Cantor 对角线论证说明这个序数不属于该后继基数。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。

Cantor 定理先在可构造宇宙内部证明，它说 `κ`{.Agda} 的幂集不能单射到 `κ`{.Agda}。现在设图 `G`{.Agda} 编码了幂集到 `δ`{.Agda} 的一个单射。`δ`{.Agda} 的成员关系序沿 `G`{.Agda} 拉回，就给幂集一个良序，它的 Mostowski 塌缩是一个序数。若这个序数属于 `δ`{.Agda}，后继基数的极小性就把它单射到 `κ`{.Agda}，复合两个单射便与 Cantor 定理矛盾。所以 `δ`{.Agda} 包含于这个序数，塌缩的逆把 `δ`{.Agda} 送入幂集。
<!--ja-->
本章は、構成可能宇宙の内部で次を証明する。集合 `κ`{.Agda}、`κ`{.Agda} の後続基数 `δ`{.Agda}、`κ`{.Agda} の冪集合から `δ`{.Agda} への符号化された単射が与えられたとき、`δ`{.Agda} から冪集合への符号化された単射が存在する (`succ-into-power`{.Agda})。証明では、順序数の順序を与えられた単射に沿って冪集合へ引き戻し、それを順序数へ崩壊させ、Cantor の対角線論法によってその順序数が後続基数に属さないことを示す。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。

Cantor の定理は構成可能宇宙の内部でまず証明され、`κ`{.Agda} の冪集合が `κ`{.Agda} へ単射に入らないことを述べる。いま、グラフ `G`{.Agda} が冪集合から `δ`{.Agda} への単射を符号化しているとする。`δ`{.Agda} の帰属順序を `G`{.Agda} に沿って引き戻すと冪集合の整列順序が得られ、その Mostowski 崩壊は順序数である。この順序数が `δ`{.Agda} に属すなら、後続基数の極小性によってそれは `κ`{.Agda} へ単射に入り、二つの単射を合成すると Cantor の定理に反する。したがって `δ`{.Agda} はその順序数に含まれ、崩壊の逆写像が `δ`{.Agda} を冪集合へ運ぶ。
<!--/-->

```agda
module L.GCH.SuccessorIntoPowerSet {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; hProp♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯; bind♯; module Connectives
        ; absurd♯; extract )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; stableTruth; module TruthView )
import V.Description
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _∧̇_; ¬̇_; ∃̇_; ∃̇∈ )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; trunc; sep; foundationV )
open import V.Presentation {ℓ} Ω♯r using ( extract⟪⟫ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮ʟ; IsOrd; isTransV; nullIsTransV; isTransVₚ; isSheafL; L≡; _⊨_; module Stable )
open import L.Ordinal {ℓ} Ω♯r using ( mem-ord )
open import L.Ordinal.Linear {ℓ} Ω♯r using ( Tri; ord-tri )
open import L.Axioms.Full {ℓ} ds Ω♯r using ( hasSeparationL )
open import L.Cardinal {ℓ} Ω♯r using ( InjCode; InjL; SuccCardL )
open import L.InjectionComposition {ℓ} ds Ω♯r using ( appC; appC-adequate; inclusion-coded; injl-trans; module Relation )
open import L.Coding.Model {ℓ} Ω♯r using ( svAt-out; domAt-in; Holds )
open import L.Coding.Injection {ℓ} Ω♯r using ( injAt-out )
open import L.GCH.BelowSuccessorCardinal {ℓ} ds Ω♯r using ( below-succ-injects )
open import L.GCH.Assembly {ℓ} ds Ω♯r using ( SuccIntoPower )
open import L.DefinableInjection {ℓ} ds Ω♯r using ( module Inj )
open import L.GCH.OrderType {ℓ} ds Ω♯r using ( module Code )
```

<!--en-->
## The model and its power set

Formulas are read in the structure `𝒮ʟ`{.Agda} of the constructible universe. Its carrier `S`{.Agda} consists of the sets of `V♯`{.Agda} paired with a proof that they are constructible, and its membership `_∈ˢ_`{.Agda} takes null propositions as truth values. Membership between the underlying sets is the type `_∈ᵗ_`{.Agda}, and the conjunction of truth values is `_∧̃_`{.Agda}.
<!--zh-->
## 模型与它的幂集

公式在可构造宇宙的结构 `𝒮ʟ`{.Agda} 中解释。它的载体 `S`{.Agda} 由 `V♯`{.Agda} 的集合连同「它们可构造」的证明组成，它的成员关系 `_∈ˢ_`{.Agda} 以零化命题为真值。底层集合之间的成员关系是类型 `_∈ᵗ_`{.Agda}，真值的合取是 `_∧̃_`{.Agda}。
<!--ja-->
## モデルとその冪集合

論理式は構成可能宇宙の構造 `𝒮ʟ`{.Agda} で解釈される。その台 `S`{.Agda} は `V♯`{.Agda} の集合とそれが構成可能であるという証明の組からなり、その帰属 `_∈ˢ_`{.Agda} は零化命題を真理値とする。基礎となる集合の間の帰属は型 `_∈ᵗ_`{.Agda} であり、真理値の連言は `_∧̃_`{.Agda} である。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ} using ( _∧̃_ )
```

<!--en-->
The power set is an operation of a model of ZF on this structure. The chapter works relative to such a model: `ModelL.isZFModel`{.Agda} is the record of the ZF axioms for `Stable.𝒮ʟ`{.Agda}, the constructible structure in the stable reading in which the model theorems are stated, and in which each axiom of unique existence becomes an operation, and its specification is `℩-spec`{.Agda}. In particular the field `hasPower`{.Agda} provides the power set operation `𝒫`{.Agda}. Its memberships are the stable ones; the module `SV`{.Agda} passes between them and the membership type `_∈ᵗ_`{.Agda} used by the rest of the chapter.
<!--zh-->
幂集是这个结构上 ZF 模型的一个运算。本章相对于这样一个模型工作：`ModelL.isZFModel`{.Agda} 是 `Stable.𝒮ʟ`{.Agda} 上 ZF 公理的记录，`Stable.𝒮ʟ`{.Agda} 是稳定读法中的可构造结构，模型定理就在这种读法中陈述；其中每条唯一存在的公理都成为一个运算，规格由 `℩-spec`{.Agda} 给出。特别地，字段 `hasPower`{.Agda} 提供幂集运算 `𝒫`{.Agda}。它的成员关系是稳定的成员关系；模块 `SV`{.Agda} 在它们与本章其余部分所用的成员关系类型 `_∈ᵗ_`{.Agda} 之间往返。
<!--ja-->
冪集合は、この構造の上の ZF のモデルの演算である。本章はそのようなモデルに相対的に進む。`ModelL.isZFModel`{.Agda} は `Stable.𝒮ʟ`{.Agda} の上の ZF の公理のレコードである。`Stable.𝒮ʟ`{.Agda} は安定な読み方での構成可能構造であり、モデルの定理はこの読み方で述べられる。一意存在の各公理が演算になり、その仕様は `℩-spec`{.Agda} が与える。とくにフィールド `hasPower`{.Agda} が冪集合の演算 `𝒫`{.Agda} を与える。その帰属は安定な帰属であり、モジュール `SV`{.Agda} がそれと本章の残りで使う帰属の型 `_∈ᵗ_`{.Agda} の間を行き来する。
<!--/-->

```agda
module ModelL = FOL.ZFModel Stable.𝒮ʟ stableTruth using ( isZFModel; module isZFModel; ℩-spec )
private module SV = V.Description.Stable {ℓ}
```

<!--en-->
The satisfaction `γ ⊨ φ`{.Agda} of a formula in an environment of constructible sets is the shared relation of the constructible universe, imported from `L.Constructible`{.Agda}, and we write it `_⊨_`{.Agda}.
<!--zh-->
公式在可构造集合环境中的满足关系 `γ ⊨ φ`{.Agda} 是各章共用的可构造宇宙的满足关系，从 `L.Constructible`{.Agda} 导入，我们把它写作 `_⊨_`{.Agda}。
<!--ja-->
論理式の、構成可能集合の環境における充足関係 `γ ⊨ φ`{.Agda} は、各章が共有する構成可能宇宙の充足関係であり、`L.Constructible`{.Agda} から取り込む。これを `_⊨_`{.Agda} と書く。
<!--/-->

<!--en-->
## Subsets belong to the power set

The power set of `κ`{.Agda} is characterized by its specification: a set belongs to it exactly when it is a subset of `κ`{.Agda}. For a constructible set `y`{.Agda}, being a subset is the pointwise condition that every constructible element of `y`{.Agda} belongs to `κ`{.Agda}.

**Lemma** (`into-power`{.Agda}) If every constructible element of `y`{.Agda} belongs to `κ`{.Agda}, then `y`{.Agda} belongs to the power set `𝒫 κ`{.Agda}.
<!--zh-->
## 子集属于幂集

`κ`{.Agda} 的幂集由它的规格刻画：一个集合属于它，当且仅当它是 `κ`{.Agda} 的子集。对可构造集合 `y`{.Agda}，成为子集就是逐点的条件：`y`{.Agda} 的每个可构造元素都属于 `κ`{.Agda}。

**引理** (`into-power`{.Agda}) 若 `y`{.Agda} 的每个可构造元素都属于 `κ`{.Agda}，则 `y`{.Agda} 属于幂集 `𝒫 κ`{.Agda}。
<!--ja-->
## 部分集合は冪集合に属する

`κ`{.Agda} の冪集合は、その仕様によって特徴づけられる。集合がそれに属するのは、`κ`{.Agda} の部分集合であるとき、ちょうどそのときである。構成可能集合 `y`{.Agda} については、部分集合であるとは、`y`{.Agda} の構成可能な要素がすべて `κ`{.Agda} に属するという各点での条件である。

**補題** (`into-power`{.Agda}) `y`{.Agda} の構成可能な要素がすべて `κ`{.Agda} に属するなら、`y`{.Agda} は冪集合 `𝒫 κ`{.Agda} に属する。
<!--/-->

```agda
into-power :
    (zf : ModelL.isZFModel) (κ y : S)
  → ((z : S) → z .fst ∈ᵗ y .fst → z .fst ∈ᵗ κ .fst)
  → y .fst ∈ᵗ (ModelL.isZFModel.𝒫 zf κ) .fst
```

<!--en-->
**Proof** The specification of the power set identifies membership of `y`{.Agda} in `𝒫 κ`{.Agda} with the truth value that `y`{.Agda} is a subset of `κ`{.Agda}, whose underlying type is the pointwise condition. Rewriting along this identification leaves the hypothesis `sub`{.Agda}, with the memberships converted by `SV.∈←`{.Agda} and `SV.∈→`{.Agda}.
<!--zh-->
**证明** 幂集的规格把 `y`{.Agda} 属于 `𝒫 κ`{.Agda} 认同为「`y`{.Agda} 是 `κ`{.Agda} 的子集」这个真值，其底层类型就是逐点的条件。沿这一认同改写，剩下的就是假设 `sub`{.Agda}，其中的成员关系由 `SV.∈←`{.Agda} 与 `SV.∈→`{.Agda} 转换。
<!--ja-->
**証明** 冪集合の仕様は、`y`{.Agda} が `𝒫 κ`{.Agda} に属することを、`y`{.Agda} が `κ`{.Agda} の部分集合であるという真理値と同一視し、その基礎型が各点での条件である。この同一視に沿って書き換えると、帰属を `SV.∈←`{.Agda} と `SV.∈→`{.Agda} で変換した仮定 `sub`{.Agda} が残る。
<!--/-->

```agda
into-power zf κ y sub =
  SV.∈→ (subst ⟨_⟩♯ (sym (ModelL.℩-spec (hasPower κ) y)) (λ z m → SV.∈← (sub z (SV.∈→ m))))
  where open ModelL.isZFModel zf using ( hasPower )
```

<!--en-->
## Cantor's diagonal argument

A coded injection of the power set of `κ`{.Agda} into `κ`{.Agda} cannot exist. The proof is the diagonal argument, carried out inside the constructible universe. Given a graph `F`{.Agda} that codes an injection, the diagonal set consists of those `ξ`{.Agda} in `κ`{.Agda} that are the value of some subset `A`{.Agda} of `κ`{.Agda} not containing `ξ`{.Agda}. It is itself a subset of `κ`{.Agda}, so it has a value `ξ`{.Agda}, and then `ξ`{.Agda} belongs to the diagonal set exactly when it does not. No hypothesis on `κ`{.Agda} is needed, neither infinity nor being a cardinal.
<!--zh-->
## Cantor 对角线论证

`κ`{.Agda} 的幂集到 `κ`{.Agda} 的编码单射不可能存在。证明是在可构造宇宙内部进行的对角线论证。给定编码单射的图 `F`{.Agda}，对角线集合由这样的 `κ`{.Agda} 中的 `ξ`{.Agda} 组成：它是 `κ`{.Agda} 的某个不含 `ξ`{.Agda} 的子集 `A`{.Agda} 的取值。它自己也是 `κ`{.Agda} 的子集，所以有一个取值 `ξ`{.Agda}；于是 `ξ`{.Agda} 属于对角线集合，当且仅当它不属于。对 `κ`{.Agda} 不需要任何假设，既不要求无穷，也不要求是基数。
<!--ja-->
## Cantor の対角線論法

`κ`{.Agda} の冪集合から `κ`{.Agda} への符号化された単射は存在しない。証明は、構成可能宇宙の内部で行う対角線論法である。単射を符号化するグラフ `F`{.Agda} が与えられたとき、対角線集合は、`ξ`{.Agda} を含まない `κ`{.Agda} の部分集合 `A`{.Agda} の値となる `κ`{.Agda} の要素 `ξ`{.Agda} からなる。これ自身も `κ`{.Agda} の部分集合なので値 `ξ`{.Agda} をもち、すると `ξ`{.Agda} が対角線集合に属するのは、属さないとき、ちょうどそのときである。`κ`{.Agda} には無限であることも基数であることも仮定しない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Cantor (zf : ModelL.isZFModel) (κ : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We fix the model `zf`{.Agda} and the set `κ`{.Agda}, and write `𝒫`{.Agda} for the power set operation of `zf`{.Agda}.
<!--zh-->
我们固定模型 `zf`{.Agda} 与集合 `κ`{.Agda}，并把 `zf`{.Agda} 的幂集运算写作 `𝒫`{.Agda}。
<!--ja-->
モデル `zf`{.Agda} と集合 `κ`{.Agda} を固定し、`zf`{.Agda} の冪集合の演算を `𝒫`{.Agda} と書く。
<!--/-->

```agda
  open ModelL.isZFModel zf using ( 𝒫 )
```

<!--en-->
The diagonal construction works with one graph `F`{.Agda} at a time, together with the proof `code`{.Agda} that `F`{.Agda} codes an injection of `𝒫 κ`{.Agda} into `κ`{.Agda}. The code has four components: single-valuedness, the domain, injectivity and the range. The submodule `Diag`{.Agda} reads each of them in the form the argument needs.
<!--zh-->
对角线构造每次处理一个图 `F`{.Agda}，连同证明 `F`{.Agda} 编码了 `𝒫 κ`{.Agda} 到 `κ`{.Agda} 的单射的 `code`{.Agda}。编码有四个分量：单值性、定义域、单射性和值域。子模块 `Diag`{.Agda} 把它们各读成论证所需的形式。
<!--ja-->
対角線の構成は、一度に一つのグラフ `F`{.Agda} と、`F`{.Agda} が `𝒫 κ`{.Agda} から `κ`{.Agda} への単射を符号化するという証明 `code`{.Agda} を扱う。符号には四つの成分がある。一価性、定義域、単射性、値域である。部分モジュール `Diag`{.Agda} は、それぞれを論証に必要な形で読む。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Diag (F : S) (code : InjCode F (𝒫 κ) κ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`γF`{.Agda}) The first three components of the code are satisfaction judgments in the environment that lists the graph first and the domain second.
<!--zh-->
**构造** (`γF`{.Agda}) 编码的前三个分量是环境中的满足关系判断，这个环境先列出图，再列出定义域。
<!--ja-->
**構成** (`γF`{.Agda}) 符号の最初の三つの成分は、グラフを先に、定義域を後に並べた環境での充足の判断である。
<!--/-->

```agda
    γF : Vec S 2
    γF = F ∷ 𝒫 κ ∷ []
```

<!--en-->
**Lemma** (`ranF`{.Agda}) The fourth component is the range condition. We read it through `Holds F x y`{.Agda}, which says that the ordered pair of `x`{.Agda} and `y`{.Agda} belongs to the graph `F`{.Agda}: whenever `F`{.Agda} sends `x`{.Agda} to `y`{.Agda}, the element `y`{.Agda} belongs to `κ`{.Agda}.
<!--zh-->
**引理** (`ranF`{.Agda}) 第四个分量是值域条件。我们通过 `Holds F x y`{.Agda} 来读它，后者说 `x`{.Agda} 与 `y`{.Agda} 的有序对属于图 `F`{.Agda}：只要 `F`{.Agda} 把 `x`{.Agda} 送到 `y`{.Agda}，元素 `y`{.Agda} 就属于 `κ`{.Agda}。
<!--ja-->
**補題** (`ranF`{.Agda}) 第四の成分は値域の条件である。これを `Holds F x y`{.Agda} を通して読む。`Holds F x y`{.Agda} は、`x`{.Agda} と `y`{.Agda} の順序対がグラフ `F`{.Agda} に属することを述べる。`F`{.Agda} が `x`{.Agda} を `y`{.Agda} に送るなら、要素 `y`{.Agda} は `κ`{.Agda} に属する。
<!--/-->

```agda
    ranF : (x y : S) → Holds F x y → y .fst ∈ᵗ κ .fst
    ranF = code .snd .snd .snd
```

<!--en-->
**Lemma** (`valF`{.Agda}) The domain component, read by `domAt-in`{.Agda}, says that every element of `𝒫 κ`{.Agda} has a value under `F`{.Agda}. The value exists as a sheaf existential and is not chosen.
<!--zh-->
**引理** (`valF`{.Agda}) 定义域分量经 `domAt-in`{.Agda} 读出，说 `𝒫 κ`{.Agda} 的每个元素在 `F`{.Agda} 下都有取值。取值以层化存在量化的方式存在，并没有被选定。
<!--ja-->
**補題** (`valF`{.Agda}) 定義域の成分は `domAt-in`{.Agda} で読まれ、`𝒫 κ`{.Agda} の各要素が `F`{.Agda} のもとで値をもつことを述べる。値は層化存在量化として存在し、選ばれてはいない。
<!--/-->

```agda
    valF : (x : S) → x .fst ∈ᵗ (𝒫 κ) .fst
         → ∥ Σ[ y ∶ S ] Holds F x y ∥♯[ ℓ ]
    valF = domAt-in zero (suc zero) γF (code .snd .fst)
```

<!--en-->
**Lemma** (`injF`{.Agda}) Injectivity, read by `injAt-out`{.Agda}, says that if `F`{.Agda} sends `x`{.Agda} and `x'`{.Agda} to the same `y`{.Agda}, then `x`{.Agda} and `x'`{.Agda} have the same underlying set.
<!--zh-->
**引理** (`injF`{.Agda}) 单射性经 `injAt-out`{.Agda} 读出，说若 `F`{.Agda} 把 `x`{.Agda} 与 `x'`{.Agda} 送到同一个 `y`{.Agda}，则 `x`{.Agda} 与 `x'`{.Agda} 有相同的底层集合。
<!--ja-->
**補題** (`injF`{.Agda}) 単射性は `injAt-out`{.Agda} で読まれ、`F`{.Agda} が `x`{.Agda} と `x'`{.Agda} を同じ `y`{.Agda} に送るなら、`x`{.Agda} と `x'`{.Agda} は基礎となる集合が等しいことを述べる。
<!--/-->

```agda
    injF : (y x x' : S) → Holds F x y → Holds F x' y → x .fst ≡ x' .fst
    injF = injAt-out zero γF (code .snd .snd .fst)
```

<!--en-->
**Definition** (`Diagonal`{.Agda}) An element `ξ`{.Agda} is diagonal when some subset `A`{.Agda} in `𝒫 κ`{.Agda} has value `ξ`{.Agda} under `F`{.Agda} and does not contain `ξ`{.Agda}. The existential is a sheaf existential, so no such `A`{.Agda} is chosen.
<!--zh-->
**定义** (`Diagonal`{.Agda}) 元素 `ξ`{.Agda} 是对角线的，当且仅当 `𝒫 κ`{.Agda} 中某个子集 `A`{.Agda} 在 `F`{.Agda} 下的取值是 `ξ`{.Agda}，且 `A`{.Agda} 不含 `ξ`{.Agda}。这里的存在是层化存在量化，所以没有选定这样的 `A`{.Agda}。
<!--ja-->
**定義** (`Diagonal`{.Agda}) 要素 `ξ`{.Agda} が対角線的であるとは、`𝒫 κ`{.Agda} のある部分集合 `A`{.Agda} が `F`{.Agda} のもとで値 `ξ`{.Agda} をもち、`A`{.Agda} が `ξ`{.Agda} を含まないことである。存在は層化存在量化なので、そのような `A`{.Agda} は選ばれない。
<!--/-->

```agda
    Diagonal : S → Type (ℓ-suc ℓ)
    Diagonal ξ = ∥ Σ[ A ∶ S ] ( A .fst ∈ᵗ (𝒫 κ) .fst × Holds F A ξ
                              × (ξ .fst ∈ᵗ A .fst → ⊥₀) ) ∥♯[ ℓ ]
```

<!--en-->
To form the diagonal set by separation, the condition `Diagonal`{.Agda} has to be expressed by a formula with one free variable `ξ`{.Agda}. The formula contains the application atom `appC F`{.Agda}, which says that `F`{.Agda} contains the pair of two variables, and the adequacy `appC-adequate`{.Agda} identifies its satisfaction with `Holds F A ξ`{.Agda}.

**Lemma** (`a1`{.Agda}) In the environment that lists `A`{.Agda} and then `ξ`{.Agda}, satisfaction of the application atom is the statement `Holds F A ξ`{.Agda}.
<!--zh-->
要用分离形成对角线集合，条件 `Diagonal`{.Agda} 就必须用带一个自由变元 `ξ`{.Agda} 的公式表达。这条公式含有应用原子 `appC F`{.Agda}，它说 `F`{.Agda} 含有两个变元的有序对，而充分性 `appC-adequate`{.Agda} 把它的满足关系认同为 `Holds F A ξ`{.Agda}。

**引理** (`a1`{.Agda}) 在先列出 `A`{.Agda} 再列出 `ξ`{.Agda} 的环境中，应用原子的满足关系就是陈述 `Holds F A ξ`{.Agda}。
<!--ja-->
対角線集合を分出で作るには、条件 `Diagonal`{.Agda} を自由変数 `ξ`{.Agda} を一つもつ論理式で表さなければならない。この論理式は適用原子 `appC F`{.Agda} を含み、それは `F`{.Agda} が二つの変数の順序対を含むことを述べる。その妥当性 `appC-adequate`{.Agda} が、充足を `Holds F A ξ`{.Agda} と同一視する。

**補題** (`a1`{.Agda}) `A`{.Agda}、`ξ`{.Agda} の順に並べた環境で、適用原子の充足は主張 `Holds F A ξ`{.Agda} である。
<!--/-->

```agda
    private
      a1 : (ξ A : S)
         → ⟨ (A ∷ ξ ∷ []) ⊨ appC F zero (suc zero) ⟩♯ ≡ Holds F A ξ
      a1 ξ A = cong ⟨_⟩♯ (appC-adequate F zero (suc zero) (A ∷ ξ ∷ []))
```

<!--en-->
**Construction** (`φD`{.Agda}) The formula is a bounded existential quantifier over the constant `𝒫 κ`{.Agda}. It binds `A`{.Agda}, so that inside it position 0 is `A`{.Agda} and position 1 is `ξ`{.Agda}. It says that `F`{.Agda} contains the pair of `A`{.Agda} and `ξ`{.Agda}, and that `ξ`{.Agda} is not in `A`{.Agda}. The definition is sealed, so the formula is used only through the two readings below.
<!--zh-->
**构造** (`φD`{.Agda}) 这条公式是对常元 `𝒫 κ`{.Agda} 的有界存在量词。它约束 `A`{.Agda}，所以在其内部，位置 0 是 `A`{.Agda}，位置 1 是 `ξ`{.Agda}。它说 `F`{.Agda} 含有 `A`{.Agda} 与 `ξ`{.Agda} 的有序对，并且 `ξ`{.Agda} 不属于 `A`{.Agda}。该定义被封装，所以这条公式只通过下面的两个读法使用。
<!--ja-->
**構成** (`φD`{.Agda}) この論理式は定数 `𝒫 κ`{.Agda} 上の有界な存在量化子である。それは `A`{.Agda} を束縛するので、その内側では位置 0 が `A`{.Agda}、位置 1 が `ξ`{.Agda} である。論理式は、`F`{.Agda} が `A`{.Agda} と `ξ`{.Agda} の順序対を含むこと、そして `ξ`{.Agda} が `A`{.Agda} に属さないことを述べる。定義は封じられているので、この論理式は次の二つの読みを通してだけ使われる。
<!--/-->

```agda
    opaque
      φD : Formula S 1
      φD = ∃̇∈ (con (𝒫 κ))
             (appC F zero (suc zero) ∧̇ ¬̇ (var (suc zero) ∈̇ var zero))
```

<!--en-->
**Lemma** (`φD-out`{.Agda}) A satisfied `φD`{.Agda} yields a diagonal element. The satisfaction of the existential is a sheaf existential, so `map♯`{.Agda} acts under it: it turns the witness `A`{.Agda}, its membership in `𝒫 κ`{.Agda}, the satisfaction of the application atom and the refutation of the membership of `ξ`{.Agda} in `A`{.Agda} into the data of `Diagonal`{.Agda}. The application atom becomes `Holds F A ξ`{.Agda} by `a1`{.Agda}, and `lower`{.Agda} turns the refutation into a function into `⊥₀`{.Agda}.
<!--zh-->
**引理** (`φD-out`{.Agda}) 被满足的 `φD`{.Agda} 给出一个对角线元素。存在量词的满足关系是层化存在量化，所以 `map♯`{.Agda} 在它之下作用：它把见证 `A`{.Agda}、`A`{.Agda} 属于 `𝒫 κ`{.Agda}、应用原子的满足关系，以及对「`ξ`{.Agda} 属于 `A`{.Agda}」的反驳，转成 `Diagonal`{.Agda} 的数据。应用原子由 `a1`{.Agda} 变成 `Holds F A ξ`{.Agda}，`lower`{.Agda} 把反驳变成到 `⊥₀`{.Agda} 的函数。
<!--ja-->
**補題** (`φD-out`{.Agda}) 満たされた `φD`{.Agda} は対角線的な要素を与える。存在量化子の充足は層化存在量化なので、`map♯`{.Agda} がその下で作用する。それは証人 `A`{.Agda}、`A`{.Agda} が `𝒫 κ`{.Agda} に属すること、適用原子の充足、そして `ξ`{.Agda} が `A`{.Agda} に属するという主張の反駁を、`Diagonal`{.Agda} のデータに変える。適用原子は `a1`{.Agda} によって `Holds F A ξ`{.Agda} になり、`lower`{.Agda} が反駁を `⊥₀`{.Agda} への関数に変える。
<!--/-->

```agda
      φD-out : (ξ : S) → ⟨ (ξ ∷ []) ⊨ φD ⟩♯ → Diagonal ξ
      φD-out ξ = map♯ (λ { (A , (mA , (h , n))) →
        A , mA , transport (a1 ξ A) h , (λ k → lower (n k)) })
```

<!--en-->
**Lemma** (`φD-in`{.Agda}) Conversely, a subset `A`{.Agda} in `𝒫 κ`{.Agda} that has value `ξ`{.Agda} and does not contain `ξ`{.Agda} makes `ξ`{.Agda} satisfy `φD`{.Agda}. The witness `A`{.Agda} is packaged as a sheaf existential by `∣_∣♯`{.Agda}, the application atom comes from `Holds F A ξ`{.Agda} by `a1`{.Agda} in the other direction, and `lift`{.Agda} turns the refutation into falsity in the structure.
<!--zh-->
**引理** (`φD-in`{.Agda}) 反过来，`𝒫 κ`{.Agda} 中取值为 `ξ`{.Agda} 且不含 `ξ`{.Agda} 的子集 `A`{.Agda} 使 `ξ`{.Agda} 满足 `φD`{.Agda}。见证 `A`{.Agda} 由 `∣_∣♯`{.Agda} 打包成层化存在量化，应用原子沿相反方向由 `a1`{.Agda} 从 `Holds F A ξ`{.Agda} 得到，`lift`{.Agda} 把反驳变成结构中的假。
<!--ja-->
**補題** (`φD-in`{.Agda}) 逆に、`𝒫 κ`{.Agda} の部分集合 `A`{.Agda} が値 `ξ`{.Agda} をもち `ξ`{.Agda} を含まないなら、`ξ`{.Agda} は `φD`{.Agda} を満たす。証人 `A`{.Agda} は `∣_∣♯`{.Agda} で層化存在量化としてまとめられ、適用原子は `a1`{.Agda} を逆向きに使って `Holds F A ξ`{.Agda} から得られ、`lift`{.Agda} が反駁を構造の中の偽に変える。
<!--/-->

```agda
      φD-in : (ξ A : S) → A .fst ∈ᵗ (𝒫 κ) .fst → Holds F A ξ
            → (ξ .fst ∈ᵗ A .fst → ⊥₀) → ⟨ (ξ ∷ []) ⊨ φD ⟩♯
      φD-in ξ A mA h n =
        ∣ A , (mA , (transport (sym (a1 ξ A)) h , (λ k → lift (n k)))) ∣♯
```

<!--en-->
**Construction** (`D₀`{.Agda}) Separation of `κ`{.Agda} by `φD`{.Agda} (`hasSeparationL`{.Agda}) gives the diagonal set `D₀`{.Agda}. This is separation for an arbitrary formula, whose quantifiers range over the whole constructible universe, and so it consumes the description principle.
<!--zh-->
**构造** (`D₀`{.Agda}) 用 `φD`{.Agda} 对 `κ`{.Agda} 作分离 (`hasSeparationL`{.Agda})，得到对角线集合 `D₀`{.Agda}。这是对任意公式的分离，其量词取遍整个可构造宇宙，因此用到描述原理。
<!--ja-->
**構成** (`D₀`{.Agda}) `κ`{.Agda} を `φD`{.Agda} で分出する (`hasSeparationL`{.Agda}) と、対角線集合 `D₀`{.Agda} が得られる。これは任意の論理式に対する分出であり、その量化子は構成可能宇宙全体を動くので、記述原理を使う。
<!--/-->

```agda
    D₀ : S
    D₀ = ((hasSeparationL κ φD) .fst) .fst
```

<!--en-->
**Lemma** (`D₀-spec`{.Agda}) The membership of `D₀`{.Agda} is the specification of separation: an element `ξ`{.Agda} belongs to `D₀`{.Agda} exactly when it belongs to `κ`{.Agda} and satisfies `φD`{.Agda}.
<!--zh-->
**引理** (`D₀-spec`{.Agda}) `D₀`{.Agda} 的成员关系就是分离的规格：元素 `ξ`{.Agda} 属于 `D₀`{.Agda}，当且仅当它属于 `κ`{.Agda} 并满足 `φD`{.Agda}。
<!--ja-->
**補題** (`D₀-spec`{.Agda}) `D₀`{.Agda} の帰属は分出の仕様である。要素 `ξ`{.Agda} が `D₀`{.Agda} に属するのは、`κ`{.Agda} に属し `φD`{.Agda} を満たすとき、ちょうどそのときである。
<!--/-->

```agda
    D₀-spec : (ξ : S) → (ξ ∈ˢ D₀) ≡ ((ξ ∈ˢ κ) ∧̃ ((ξ ∷ []) ⊨ φD))
    D₀-spec = ((hasSeparationL κ φD) .fst) .snd
```

<!--en-->
**Lemma** (`D₀∈𝒫κ`{.Agda}) The diagonal set is a subset of `κ`{.Agda}, because by `D₀-spec`{.Agda} each of its elements belongs to `κ`{.Agda}. Hence `into-power`{.Agda} places it in `𝒫 κ`{.Agda}.
<!--zh-->
**引理** (`D₀∈𝒫κ`{.Agda}) 对角线集合是 `κ`{.Agda} 的子集，因为由 `D₀-spec`{.Agda}，它的每个元素都属于 `κ`{.Agda}。于是 `into-power`{.Agda} 把它放入 `𝒫 κ`{.Agda}。
<!--ja-->
**補題** (`D₀∈𝒫κ`{.Agda}) 対角線集合は `κ`{.Agda} の部分集合である。`D₀-spec`{.Agda} により、その各要素が `κ`{.Agda} に属するからである。したがって `into-power`{.Agda} がそれを `𝒫 κ`{.Agda} に入れる。
<!--/-->

```agda
    D₀∈𝒫κ : D₀ .fst ∈ᵗ (𝒫 κ) .fst
    D₀∈𝒫κ = into-power zf κ D₀ (λ z h → (subst ⟨_⟩♯ (D₀-spec z) h) .fst)
```

<!--en-->
**Lemma** (`absurd`{.Agda}) The graph `F`{.Agda} gives no value to `D₀`{.Agda}. Suppose that `F`{.Agda} sends `D₀`{.Agda} to `ξ`{.Agda}. We show that `ξ`{.Agda} does not belong to `D₀`{.Agda} (`out`{.Agda}) and that it does (`inside`{.Agda}), and the contradiction is `out inside`{.Agda}.
<!--zh-->
**引理** (`absurd`{.Agda}) 图 `F`{.Agda} 不给 `D₀`{.Agda} 任何取值。设 `F`{.Agda} 把 `D₀`{.Agda} 送到 `ξ`{.Agda}。我们证明 `ξ`{.Agda} 不属于 `D₀`{.Agda} (`out`{.Agda})，又证明它属于 `D₀`{.Agda} (`inside`{.Agda})，矛盾就是 `out inside`{.Agda}。
<!--ja-->
**補題** (`absurd`{.Agda}) グラフ `F`{.Agda} は `D₀`{.Agda} にどんな値も与えない。`F`{.Agda} が `D₀`{.Agda} を `ξ`{.Agda} に送るとする。`ξ`{.Agda} が `D₀`{.Agda} に属さないこと (`out`{.Agda}) と、属すること (`inside`{.Agda}) を示し、矛盾は `out inside`{.Agda} である。
<!--/-->

```agda
    absurd : Σ[ ξ ∶ S ] Holds F D₀ ξ → ⊥₀
    absurd (ξ , h₀) = out inside
      where
```

<!--en-->
**Proof** Suppose that `ξ`{.Agda} belongs to `D₀`{.Agda}. Then it satisfies `φD`{.Agda}, and `φD-out`{.Agda} gives a sheaf existential of subsets `A`{.Agda} in `𝒫 κ`{.Agda} with `Holds F A ξ`{.Agda} and `ξ`{.Agda} not in `A`{.Agda}. The goal is `⊥₀`{.Agda}, so `absurd♯`{.Agda} lets us refute each witness separately. Because `F`{.Agda} also sends `D₀`{.Agda} to `ξ`{.Agda}, injectivity `injF`{.Agda} identifies the underlying sets of `A`{.Agda} and `D₀`{.Agda}. Transporting the assumed membership of `ξ`{.Agda} along this identification contradicts `ξ`{.Agda} not being in `A`{.Agda}.
<!--zh-->
**证明** 设 `ξ`{.Agda} 属于 `D₀`{.Agda}。则它满足 `φD`{.Agda}，`φD-out`{.Agda} 给出 `𝒫 κ`{.Agda} 中满足 `Holds F A ξ`{.Agda} 且 `ξ`{.Agda} 不属于 `A`{.Agda} 的子集 `A`{.Agda} 的层化存在量化。目标是 `⊥₀`{.Agda}，所以 `absurd♯`{.Agda} 让我们分别反驳每个见证。由于 `F`{.Agda} 也把 `D₀`{.Agda} 送到 `ξ`{.Agda}，单射性 `injF`{.Agda} 认同 `A`{.Agda} 与 `D₀`{.Agda} 的底层集合。沿这一认同搬运所设的 `ξ`{.Agda} 的成员关系，便与「`ξ`{.Agda} 不属于 `A`{.Agda}」矛盾。
<!--ja-->
**証明** `ξ`{.Agda} が `D₀`{.Agda} に属すると仮定する。すると `ξ`{.Agda} は `φD`{.Agda} を満たし、`φD-out`{.Agda} が、`Holds F A ξ`{.Agda} を満たし `ξ`{.Agda} を含まない `𝒫 κ`{.Agda} の部分集合 `A`{.Agda} の層化存在量化を与える。ゴールは `⊥₀`{.Agda} なので、`absurd♯`{.Agda} により各証人を別々に反駁すればよい。`F`{.Agda} は `D₀`{.Agda} も `ξ`{.Agda} に送るので、単射性 `injF`{.Agda} が `A`{.Agda} と `D₀`{.Agda} の基礎となる集合を同一視する。仮定した `ξ`{.Agda} の帰属をこの同一視に沿って輸送すると、`ξ`{.Agda} が `A`{.Agda} に属さないことと矛盾する。
<!--/-->

```agda
      out : ξ .fst ∈ᵗ D₀ .fst → ⊥₀
      out hm = absurd♯
        (λ { (A , _ , hA , n) →
          n (subst (λ w → ξ .fst ∈ᵗ w) (injF ξ D₀ A h₀ hA) hm) })
        (φD-out ξ ((subst ⟨_⟩♯ (D₀-spec ξ) hm) .snd))
```

<!--en-->
Conversely, the range condition `ranF`{.Agda} gives `ξ`{.Agda} in `κ`{.Agda}. By `φD-in`{.Agda} at `A = D₀`{.Agda}, with `Holds F D₀ ξ`{.Agda} and the refutation `out`{.Agda}, the element `ξ`{.Agda} satisfies `φD`{.Agda}, and `D₀-spec`{.Agda} then puts it in `D₀`{.Agda}.
<!--zh-->
反过来，值域条件 `ranF`{.Agda} 给出 `ξ`{.Agda} 属于 `κ`{.Agda}。取 `A = D₀`{.Agda} 用 `φD-in`{.Agda}，配上 `Holds F D₀ ξ`{.Agda} 和反驳 `out`{.Agda}，元素 `ξ`{.Agda} 就满足 `φD`{.Agda}，于是 `D₀-spec`{.Agda} 把它放入 `D₀`{.Agda}。
<!--ja-->
逆に、値域の条件 `ranF`{.Agda} が `ξ`{.Agda} が `κ`{.Agda} に属することを与える。`A = D₀`{.Agda} で `φD-in`{.Agda} を、`Holds F D₀ ξ`{.Agda} と反駁 `out`{.Agda} とともに使うと、要素 `ξ`{.Agda} は `φD`{.Agda} を満たし、`D₀-spec`{.Agda} がそれを `D₀`{.Agda} に入れる。
<!--/-->

```agda
      inside : ξ .fst ∈ᵗ D₀ .fst
      inside = subst ⟨_⟩♯ (sym (D₀-spec ξ))
        (ranF D₀ ξ h₀ , φD-in ξ D₀ D₀∈𝒫κ h₀ out)
```

</div>
</details>

<!--en-->
**Theorem** (`no-inj`{.Agda}) There is no coded injection of the power set `𝒫 κ`{.Agda} into `κ`{.Agda}.
<!--zh-->
**定理** (`no-inj`{.Agda}) 幂集 `𝒫 κ`{.Agda} 到 `κ`{.Agda} 不存在编码单射。
<!--ja-->
**定理** (`no-inj`{.Agda}) 冪集合 `𝒫 κ`{.Agda} から `κ`{.Agda} への符号化された単射は存在しない。
<!--/-->

```agda
  no-inj : InjL (𝒫 κ) κ → ⊥₀
```

<!--en-->
**Proof** The hypothesis `InjL`{.Agda} is a sheaf existential and the goal `⊥₀`{.Agda} is a null proposition, so `absurd♯`{.Agda} reduces the goal to the case of an actual graph `F`{.Agda} with its code. For that graph, `valF`{.Agda} at `D₀`{.Agda}, which lies in `𝒫 κ`{.Agda} by `D₀∈𝒫κ`{.Agda}, gives a sheaf existential of values. By `absurd`{.Agda} no value is possible, so `absurd♯`{.Agda} closes the proof.
<!--zh-->
**证明** 假设 `InjL`{.Agda} 是层化存在量化，而目标 `⊥₀`{.Agda} 是零化命题，所以 `absurd♯`{.Agda} 把目标化为一个实际的图 `F`{.Agda} 连同它的编码的情形。对这个图，在 `D₀`{.Agda} 处用 `valF`{.Agda}，其中 `D₀`{.Agda} 由 `D₀∈𝒫κ`{.Agda} 属于 `𝒫 κ`{.Agda}，得到取值的层化存在量化。由 `absurd`{.Agda}，任何取值都不可能，所以 `absurd♯`{.Agda} 完成证明。
<!--ja-->
**証明** 仮定 `InjL`{.Agda} は層化存在量化であり、ゴール `⊥₀`{.Agda} は零化命題なので、`absurd♯`{.Agda} がゴールを実際のグラフ `F`{.Agda} とその符号の場合に帰着させる。そのグラフについて、`D₀∈𝒫κ`{.Agda} によって `𝒫 κ`{.Agda} に属する `D₀`{.Agda} で `valF`{.Agda} を使うと、値の層化存在量化が得られる。`absurd`{.Agda} により値はどれも不可能なので、`absurd♯`{.Agda} が証明を閉じる。
<!--/-->

```agda
  no-inj = absurd♯ step
    where
    step : Σ[ F ∶ S ] InjCode F (𝒫 κ) κ → ⊥₀
    step (F , code) = absurd♯ D.absurd (D.valF D.D₀ D.D₀∈𝒫κ)
```

<!--en-->
The module `D`{.Agda} is the submodule `Diag`{.Agda} instantiated at the graph `F`{.Agda} and its code.
<!--zh-->
模块 `D`{.Agda} 是在图 `F`{.Agda} 及其编码处实例化的子模块 `Diag`{.Agda}。
<!--ja-->
モジュール `D`{.Agda} は、グラフ `F`{.Agda} とその符号で具体化した部分モジュール `Diag`{.Agda} である。
<!--/-->

```agda
      where module D = Diag F code
```

</div>
</details>

<!--en-->
## The order type of the power set

Let `δ`{.Agda} be a successor cardinal of `κ`{.Agda}, and let `G`{.Agda} be a graph coding an injection of the power set into `δ`{.Agda}. The membership order of `δ`{.Agda} is a well-order, and `G`{.Agda} pulls it back to the power set: one subset precedes another when the image of the first is an element of the image of the second. Collapsing this order gives its order type, an ordinal that is a set of `L`. The module `Build`{.Agda} constructs the pullback and the collapse, shows that the order type is an ordinal and compares it with `δ`{.Agda}.
<!--zh-->
## 幂集的序型

设 `δ`{.Agda} 是 `κ`{.Agda} 的后继基数，`G`{.Agda} 是编码幂集到 `δ`{.Agda} 的单射的图。`δ`{.Agda} 的成员关系序是良序，`G`{.Agda} 把它拉回到幂集：当第一个子集的像是第二个子集的像的元素时，前者先于后者。塌缩这个序，得到它的序型，这是一个属于可构造宇宙的序数集合。模块 `Build`{.Agda} 构造拉回与塌缩，证明序型是序数，并把它与 `δ`{.Agda} 比较。
<!--ja-->
## 冪集合の順序型

`δ`{.Agda} を `κ`{.Agda} の後続基数とし、`G`{.Agda} を冪集合から `δ`{.Agda} への単射を符号化するグラフとする。`δ`{.Agda} の帰属順序は整列順序であり、`G`{.Agda} はそれを冪集合へ引き戻す。二つの部分集合について、一つ目の像が二つ目の像の要素であるとき、一つ目が二つ目に先行する。この順序を崩壊させると順序型が得られ、それは構成可能宇宙の集合である順序数である。モジュール `Build`{.Agda} は引き戻しと崩壊を構成し、順序型が順序数であることを示し、それを `δ`{.Agda} と比較する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Build (zf : ModelL.isZFModel) (κ δ : S) (sc : SuccCardL δ κ)
             (G : S)
             (code : InjCode G (ModelL.isZFModel.𝒫 zf κ) δ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
As in the diagonal argument, `𝒫`{.Agda} is the power set operation of `zf`{.Agda}.
<!--zh-->
与对角线论证中一样，`𝒫`{.Agda} 是 `zf`{.Agda} 的幂集运算。
<!--ja-->
対角線論法と同じく、`𝒫`{.Agda} は `zf`{.Agda} の冪集合の演算である。
<!--/-->

```agda
  open ModelL.isZFModel zf using ( 𝒫 )
```

<!--en-->
**Lemma** (`ordδ`{.Agda}) The successor cardinal is an ordinal. This is the first component of the record `sc`{.Agda}.
<!--zh-->
**引理** (`ordδ`{.Agda}) 后继基数是序数。这是记录 `sc`{.Agda} 的第一分量。
<!--ja-->
**補題** (`ordδ`{.Agda}) 後続基数は順序数である。これはレコード `sc`{.Agda} の第一成分である。
<!--/-->

```agda
  ordδ : IsOrd (δ .fst)
  ordδ = sc .fst
```

<!--en-->
**Construction** (`P`{.Agda} `γG`{.Agda})

- `P`{.Agda} abbreviates `𝒫 κ`{.Agda}, the source of the comparison.
- `γG`{.Agda} is the environment that lists the graph `G`{.Agda} first and the source second, in which the first three components of the code are read.
<!--zh-->
**构造** (`P`{.Agda} `γG`{.Agda})

- `P`{.Agda} 是 `𝒫 κ`{.Agda} 的缩写，即比较的源。
- `γG`{.Agda} 是先列出图 `G`{.Agda}、再列出源的环境，编码的前三个分量在其中读出。
<!--ja-->
**構成** (`P`{.Agda} `γG`{.Agda})

- `P`{.Agda} は `𝒫 κ`{.Agda} の略記であり、比較の源である。
- `γG`{.Agda} はグラフ `G`{.Agda} を先に、源を後に並べた環境であり、符号の最初の三つの成分はその中で読まれる。
<!--/-->

```agda
  P : S
  P = 𝒫 κ
  γG : Vec S 2
  γG = G ∷ P ∷ []
```

<!--en-->
**Construction** (`ranG`{.Agda} `svG`{.Agda})

- `ranG`{.Agda} is the range condition: every value of `G`{.Agda} belongs to `δ`{.Agda}.
- `svG`{.Agda} is single-valuedness, read by `svAt-out`{.Agda}: if `G`{.Agda} sends `x`{.Agda} to both `y`{.Agda} and `y'`{.Agda}, then `y`{.Agda} and `y'`{.Agda} have the same underlying set.
<!--zh-->
**构造** (`ranG`{.Agda} `svG`{.Agda})

- `ranG`{.Agda} 是值域条件：`G`{.Agda} 的每个取值都属于 `δ`{.Agda}。
- `svG`{.Agda} 是单值性，经 `svAt-out`{.Agda} 读出：若 `G`{.Agda} 把 `x`{.Agda} 同时送到 `y`{.Agda} 与 `y'`{.Agda}，则 `y`{.Agda} 与 `y'`{.Agda} 有相同的底层集合。
<!--ja-->
**構成** (`ranG`{.Agda} `svG`{.Agda})

- `ranG`{.Agda} は値域の条件であり、`G`{.Agda} のすべての値は `δ`{.Agda} に属する。
- `svG`{.Agda} は一価性であり、`svAt-out`{.Agda} で読まれる。`G`{.Agda} が `x`{.Agda} を `y`{.Agda} と `y'`{.Agda} の両方に送るなら、`y`{.Agda} と `y'`{.Agda} は基礎となる集合が等しい。
<!--/-->

```agda
  ranG : (x y : S) → Holds G x y → y .fst ∈ᵗ δ .fst
  ranG = code .snd .snd .snd
  svG : (x y y' : S) → Holds G x y → Holds G x y' → y .fst ≡ y' .fst
  svG = svAt-out zero γG (code .fst)
```

<!--en-->
**Construction** (`valG`{.Agda} `injG`{.Agda})

- `valG`{.Agda} is totality, read by `domAt-in`{.Agda}: every element of the source has a value, as a sheaf existential.
- `injG`{.Agda} is injectivity, read by `injAt-out`{.Agda}: elements with the same value have the same underlying set.
<!--zh-->
**构造** (`valG`{.Agda} `injG`{.Agda})

- `valG`{.Agda} 是全域性，经 `domAt-in`{.Agda} 读出：源的每个元素都有取值，以层化存在量化的形式。
- `injG`{.Agda} 是单射性，经 `injAt-out`{.Agda} 读出：取值相同的元素有相同的底层集合。
<!--ja-->
**構成** (`valG`{.Agda} `injG`{.Agda})

- `valG`{.Agda} は全域性であり、`domAt-in`{.Agda} で読まれる。源の各要素は、層化存在量化の形で値をもつ。
- `injG`{.Agda} は単射性であり、`injAt-out`{.Agda} で読まれる。値が等しい要素は、基礎となる集合が等しい。
<!--/-->

```agda
  valG : (x : S) → x .fst ∈ᵗ P .fst → ∥ Σ[ y ∶ S ] Holds G x y ∥♯[ ℓ ]
  valG = domAt-in zero (suc zero) γG (code .snd .fst)
  injG : (y x x' : S) → Holds G x y → Holds G x' y → x .fst ≡ x' .fst
  injG = injAt-out zero γG (code .snd .snd .fst)
```

<!--en-->
## The pullback order

Two elements of the source are related when both lie in `P`{.Agda}, `G`{.Agda} sends them to some `x`{.Agda} and `y`{.Agda}, and `x`{.Agda} belongs to `y`{.Agda}. The values `x`{.Agda} and `y`{.Agda} are known only as a sheaf existential, so the relation takes values in the null propositions.

**Definition** (`Readₚ`{.Agda}) For `a`{.Agda} and `b`{.Agda}, the truth value `Readₚ a b`{.Agda} is the sheaf existential of two values `x`{.Agda} and `y`{.Agda} with `a`{.Agda} and `b`{.Agda} in `P`{.Agda}, `Holds G a x`{.Agda}, `Holds G b y`{.Agda} and `x`{.Agda} belonging to `y`{.Agda}. It is null by `null∥∥♯`{.Agda}.
<!--zh-->
## 拉回的序

源的两个元素相关，当且仅当二者都属于 `P`{.Agda}，`G`{.Agda} 把它们送到某个 `x`{.Agda} 与 `y`{.Agda}，且 `x`{.Agda} 属于 `y`{.Agda}。取值 `x`{.Agda} 与 `y`{.Agda} 只以层化存在量化的方式已知，所以这个关系取值于零化命题。

**定义** (`Readₚ`{.Agda}) 对 `a`{.Agda} 与 `b`{.Agda}，真值 `Readₚ a b`{.Agda} 是两个取值 `x`{.Agda}、`y`{.Agda} 的层化存在量化，其中 `a`{.Agda} 与 `b`{.Agda} 属于 `P`{.Agda}，`Holds G a x`{.Agda}，`Holds G b y`{.Agda}，且 `x`{.Agda} 属于 `y`{.Agda}。由 `null∥∥♯`{.Agda}，它是零化的。
<!--ja-->
## 引き戻しの順序

源の二つの要素が関係するのは、両方が `P`{.Agda} に属し、`G`{.Agda} がそれらをある `x`{.Agda} と `y`{.Agda} に送り、`x`{.Agda} が `y`{.Agda} に属するときである。値 `x`{.Agda} と `y`{.Agda} は層化存在量化の形でしか知られていないので、この関係は零化命題に値をとる。

**定義** (`Readₚ`{.Agda}) `a`{.Agda} と `b`{.Agda} について、真理値 `Readₚ a b`{.Agda} は、二つの値 `x`{.Agda}、`y`{.Agda} の層化存在量化であり、`a`{.Agda} と `b`{.Agda} が `P`{.Agda} に属し、`Holds G a x`{.Agda}、`Holds G b y`{.Agda} が成り立ち、`x`{.Agda} が `y`{.Agda} に属する。`null∥∥♯`{.Agda} により、それは零化的である。
<!--/-->

```agda
  Readₚ : S → S → hProp♯ ℓ (ℓ-suc ℓ)
  Readₚ a b = ∥ Σ[ x ∶ S ] Σ[ y ∶ S ]
                ( a .fst ∈ᵗ P .fst × b .fst ∈ᵗ P .fst
                × Holds G a x × Holds G b y × x .fst ∈ᵗ y .fst ) ∥♯ₚ[ ℓ ]
            , null∥∥♯ _
```

<!--en-->
**Definition** (`Read`{.Agda}) The type `Read a b`{.Agda} is the underlying type of this truth value.
<!--zh-->
**定义** (`Read`{.Agda}) 类型 `Read a b`{.Agda} 是这个真值的底层类型。
<!--ja-->
**定義** (`Read`{.Agda}) 型 `Read a b`{.Agda} は、この真理値の基礎型である。
<!--/-->

```agda
  Read : S → S → Type (ℓ-suc ℓ)
  Read a b = ⟨ Readₚ a b ⟩♯
```

<!--en-->
To make the relation a set of the constructible universe, we write it as a formula and prove that the formula reads as `Read`{.Agda} in both directions. The formula is evaluated in an environment with five entries. The two existential binders put the images `x`{.Agda} and `y`{.Agda} in front, and behind them come the entries of the environment of the free variables: the second point `B`{.Agda}, the first point `A`{.Agda} and an unused slot `p`{.Agda}.

**Construction** (`env5`{.Agda}) The environment lists `y`{.Agda}, `x`{.Agda}, `B`{.Agda}, `A`{.Agda} and `p`{.Agda} in this order.
<!--zh-->
为了使这个关系成为可构造宇宙的集合，我们把它写成公式，并证明公式在两个方向上都读作 `Read`{.Agda}。公式在带五项的环境中求值。两个存在量词的约束把像 `x`{.Agda} 与 `y`{.Agda} 放在最前面，其后是自由变元环境的各项：第二个点 `B`{.Agda}、第一个点 `A`{.Agda} 和一个不用的槽位 `p`{.Agda}。

**构造** (`env5`{.Agda}) 这个环境依次列出 `y`{.Agda}、`x`{.Agda}、`B`{.Agda}、`A`{.Agda} 与 `p`{.Agda}。
<!--ja-->
この関係を構成可能宇宙の集合にするために、論理式として書き、その論理式が両方向で `Read`{.Agda} と読めることを証明する。論理式は五つの項目をもつ環境で評価される。二つの存在量化子の束縛が像 `x`{.Agda} と `y`{.Agda} を先頭に置き、その後ろに自由変数の環境の項目が続く。二番目の点 `B`{.Agda}、一番目の点 `A`{.Agda}、使わない枠 `p`{.Agda} である。

**構成** (`env5`{.Agda}) 環境は `y`{.Agda}、`x`{.Agda}、`B`{.Agda}、`A`{.Agda}、`p`{.Agda} をこの順に並べる。
<!--/-->

```agda
  private
    env5 : S → S → S → S → S → Vec S 5
    env5 p A B x y = y ∷ x ∷ B ∷ A ∷ p ∷ []
```

<!--en-->
**Lemma** (`b1`{.Agda}) In this environment, satisfaction of the application atom at the positions of `A`{.Agda} and `x`{.Agda} is the statement `Holds G A x`{.Agda}. This is the adequacy `appC-adequate`{.Agda}.
<!--zh-->
**引理** (`b1`{.Agda}) 在这个环境中，位置 `A`{.Agda} 与 `x`{.Agda} 处应用原子的满足关系就是陈述 `Holds G A x`{.Agda}。这是充分性 `appC-adequate`{.Agda}。
<!--ja-->
**補題** (`b1`{.Agda}) この環境で、`A`{.Agda} と `x`{.Agda} の位置での適用原子の充足は、主張 `Holds G A x`{.Agda} である。これは妥当性 `appC-adequate`{.Agda} である。
<!--/-->

```agda
    b1 : (p A B x y : S)
       → ⟨ env5 p A B x y ⊨ appC G (suc (suc (suc zero))) (suc zero) ⟩♯
       ≡ Holds G A x
    b1 p A B x y = cong ⟨_⟩♯
      (appC-adequate G (suc (suc (suc zero))) (suc zero) (env5 p A B x y))
```

<!--en-->
**Lemma** (`b2`{.Agda}) In the same way, satisfaction of the application atom at the positions of `B`{.Agda} and `y`{.Agda} is the statement `Holds G B y`{.Agda}.
<!--zh-->
**引理** (`b2`{.Agda}) 同样，位置 `B`{.Agda} 与 `y`{.Agda} 处应用原子的满足关系就是陈述 `Holds G B y`{.Agda}。
<!--ja-->
**補題** (`b2`{.Agda}) 同様に、`B`{.Agda} と `y`{.Agda} の位置での適用原子の充足は、主張 `Holds G B y`{.Agda} である。
<!--/-->

```agda
    b2 : (p A B x y : S)
       → ⟨ env5 p A B x y ⊨ appC G (suc (suc zero)) zero ⟩♯ ≡ Holds G B y
    b2 p A B x y = cong ⟨_⟩♯
      (appC-adequate G (suc (suc zero)) zero (env5 p A B x y))
```

<!--en-->
**Construction** (`φR`{.Agda}) The formula has three free variables: the second point, the first point and the unused slot, in the order in which `Relation`{.Agda} reads a formula. It first says that both points lie in `P`{.Agda}. The definition is sealed, so the formula is used only through the readings below.
<!--zh-->
**构造** (`φR`{.Agda}) 这条公式有三个自由变元：第二个点、第一个点和不用的槽位，次序与 `Relation`{.Agda} 读取公式的次序相同。它先说两个点都属于 `P`{.Agda}。该定义被封装，所以这条公式只通过下面的读法使用。
<!--ja-->
**構成** (`φR`{.Agda}) この論理式は三つの自由変数をもつ。二番目の点、一番目の点、使わない枠であり、`Relation`{.Agda} が論理式を読む順序と同じである。論理式はまず、両方の点が `P`{.Agda} に属することを述べる。定義は封じられているので、この論理式は以下の読みを通してだけ使われる。
<!--/-->

```agda
  private
    opaque
      φR : Formula S 3
      φR = (var (suc zero) ∈̇ con P) ∧̇ ((var zero ∈̇ con P) ∧̇ ∃̇ (∃̇
```

<!--en-->
It then binds the two images by existential quantifiers and says that `G`{.Agda} sends the first point to the first image and the second point to the second image, and that the first image belongs to the second.
<!--zh-->
然后它用存在量词约束两个像，并说 `G`{.Agda} 把第一个点送到第一个像，把第二个点送到第二个像，且第一个像属于第二个像。
<!--ja-->
次に、二つの像を存在量化子で束縛し、`G`{.Agda} が一番目の点を一番目の像に、二番目の点を二番目の像に送ること、そして一番目の像が二番目の像に属することを述べる。
<!--/-->

```agda
        (appC G (suc (suc (suc zero))) (suc zero)
          ∧̇ (appC G (suc (suc zero)) zero ∧̇ (var (suc zero) ∈̇ var zero)))))
```

<!--en-->
**Lemma** (`read`{.Agda}) A satisfied `φR`{.Agda} yields `Read a b`{.Agda}. The two existential quantifiers are sheaf existentials, so `bind♯`{.Agda} and `map♯`{.Agda} continue under them. The two application atoms are converted into `Holds G a x`{.Agda} and `Holds G b y`{.Agda} by `b1`{.Agda} and `b2`{.Agda}.
<!--zh-->
**引理** (`read`{.Agda}) 被满足的 `φR`{.Agda} 给出 `Read a b`{.Agda}。两个存在量词是层化存在量化，所以 `bind♯`{.Agda} 与 `map♯`{.Agda} 在它们之下继续。两个应用原子由 `b1`{.Agda} 与 `b2`{.Agda} 转成 `Holds G a x`{.Agda} 与 `Holds G b y`{.Agda}。
<!--ja-->
**補題** (`read`{.Agda}) 満たされた `φR`{.Agda} は `Read a b`{.Agda} を与える。二つの存在量化子は層化存在量化なので、`bind♯`{.Agda} と `map♯`{.Agda} がその下で続ける。二つの適用原子は、`b1`{.Agda} と `b2`{.Agda} によって `Holds G a x`{.Agda} と `Holds G b y`{.Agda} に変わる。
<!--/-->

```agda
      read : (a b p : S) → ⟨ (b ∷ a ∷ p ∷ []) ⊨ φR ⟩♯ → Read a b
      read a b p (ma , mb , h) = bind♯ h
        (λ { (x , hx) → map♯ (λ { (y , ha , hb , hxy) → x , y , ma , mb
          , transport (b1 p a b x y) ha , transport (b2 p a b x y) hb , hxy }) hx })
```

<!--en-->
**Lemma** (`fill`{.Agda}) Conversely, `Read a b`{.Agda} fills the formula. The target is a satisfaction, which is a null proposition, so `rec♯`{.Agda} unwraps the sheaf existential in `Read`{.Agda}. The witnesses `x`{.Agda} and `y`{.Agda} are then repackaged with `∣_∣♯`{.Agda}, and the application atoms are recovered from `b1`{.Agda} and `b2`{.Agda} in the other direction.
<!--zh-->
**引理** (`fill`{.Agda}) 反过来，`Read a b`{.Agda} 填满这条公式。目标是满足关系，它是零化命题，所以 `rec♯`{.Agda} 拆开 `Read`{.Agda} 中的层化存在量化。见证 `x`{.Agda} 与 `y`{.Agda} 随后由 `∣_∣♯`{.Agda} 重新打包，应用原子沿相反方向由 `b1`{.Agda} 与 `b2`{.Agda} 恢复。
<!--ja-->
**補題** (`fill`{.Agda}) 逆に、`Read a b`{.Agda} は論理式を満たす。ゴールは充足であり、零化命題なので、`rec♯`{.Agda} が `Read`{.Agda} の層化存在量化を開く。証人 `x`{.Agda} と `y`{.Agda} は `∣_∣♯`{.Agda} で包み直され、適用原子は `b1`{.Agda} と `b2`{.Agda} を逆向きに使って回復される。
<!--/-->

```agda
      fill : (a b p : S) → Read a b → ⟨ (b ∷ a ∷ p ∷ []) ⊨ φR ⟩♯
      fill a b p = rec♯ (((b ∷ a ∷ p ∷ []) ⊨ φR) .fst) (((b ∷ a ∷ p ∷ []) ⊨ φR) .snd)
        (λ { (x , y , ma , mb , ha , hb , hxy) → ma , mb , ∣ x , ∣ y
          , transport (sym (b1 p a b x y)) ha
          , transport (sym (b2 p a b x y)) hb , hxy ∣♯ ∣♯ })
```

<!--en-->
**Construction** (`Pullback`{.Agda}) The module `Relation`{.Agda} carves a relation set from the pair bound of `P`{.Agda} and `P`{.Agda}, given the formula `φR`{.Agda}, the predicate `Readₚ`{.Agda} and the two readings. This is separation for an arbitrary formula, so it consumes the description principle.
<!--zh-->
**构造** (`Pullback`{.Agda}) 模块 `Relation`{.Agda} 在 `P`{.Agda} 与 `P`{.Agda} 的有序对界中雕出一个关系集合，所用的数据是公式 `φR`{.Agda}、谓词 `Readₚ`{.Agda} 与两个读法。这是对任意公式的分离，因此用到描述原理。
<!--ja-->
**構成** (`Pullback`{.Agda}) モジュール `Relation`{.Agda} は、公式 `φR`{.Agda}、述語 `Readₚ`{.Agda}、二つの読みを与えて、`P`{.Agda} と `P`{.Agda} の順序対の上界から関係の集合を切り出す。これは任意の論理式に対する分出なので、記述原理を使う。
<!--/-->

```agda
    module Pullback = Relation P P φR Readₚ read fill
```

<!--en-->
**Definition** (`R`{.Agda}) The pulled-back relation, as an element of `S`{.Agda}, is the relation set `Pullback.rel`{.Agda}.
<!--zh-->
**定义** (`R`{.Agda}) 拉回的关系，作为 `S`{.Agda} 的元素，就是关系集合 `Pullback.rel`{.Agda}。
<!--ja-->
**定義** (`R`{.Agda}) 引き戻した関係は、`S`{.Agda} の要素として、関係の集合 `Pullback.rel`{.Agda} である。
<!--/-->

```agda
  R : S
  R = Pullback.rel
```

<!--en-->
**Lemma** (`R-out`{.Agda}) An entry of `R`{.Agda} reads as `Read a b`{.Agda}. This is the reading `Pullback.pair-out`{.Agda} of the relation module.
<!--zh-->
**引理** (`R-out`{.Agda}) `R`{.Agda} 的一个条目读作 `Read a b`{.Agda}。这是关系模块的读法 `Pullback.pair-out`{.Agda}。
<!--ja-->
**補題** (`R-out`{.Agda}) `R`{.Agda} の項目は `Read a b`{.Agda} と読める。これは関係のモジュールの読み `Pullback.pair-out`{.Agda} である。
<!--/-->

```agda
  R-out : (a b : S) → Holds R a b → Read a b
  R-out = Pullback.pair-out
```

<!--en-->
**Lemma** (`R-in`{.Agda}) Conversely, if `a`{.Agda} and `b`{.Agda} lie in `P`{.Agda}, `G`{.Agda} sends them to `x`{.Agda} and `y`{.Agda}, and `x`{.Agda} belongs to `y`{.Agda}, then `a`{.Agda} and `b`{.Agda} are related by `R`{.Agda}. The data are packaged into `Read a b`{.Agda} and passed to `Pullback.into`{.Agda}.
<!--zh-->
**引理** (`R-in`{.Agda}) 反过来，若 `a`{.Agda} 与 `b`{.Agda} 属于 `P`{.Agda}，`G`{.Agda} 把它们送到 `x`{.Agda} 与 `y`{.Agda}，且 `x`{.Agda} 属于 `y`{.Agda}，则 `a`{.Agda} 与 `b`{.Agda} 由 `R`{.Agda} 相关。这些数据被打包成 `Read a b`{.Agda}，交给 `Pullback.into`{.Agda}。
<!--ja-->
**補題** (`R-in`{.Agda}) 逆に、`a`{.Agda} と `b`{.Agda} が `P`{.Agda} に属し、`G`{.Agda} がそれらを `x`{.Agda} と `y`{.Agda} に送り、`x`{.Agda} が `y`{.Agda} に属するなら、`a`{.Agda} と `b`{.Agda} は `R`{.Agda} で関係する。データは `Read a b`{.Agda} にまとめられ、`Pullback.into`{.Agda} に渡される。
<!--/-->

```agda
  R-in : (a b x y : S) → a .fst ∈ᵗ P .fst → b .fst ∈ᵗ P .fst
       → Holds G a x → Holds G b y → x .fst ∈ᵗ y .fst → Holds R a b
  R-in a b x y ma mb ha hb hxy = Pullback.into a b ma mb ∣ x , y , ma , mb , ha , hb , hxy ∣♯
```

<!--en-->
**Lemma** (`Rsub`{.Agda}) Both endpoints of an entry of `R`{.Agda} lie in `P`{.Agda}. The conclusion is a null proposition, so the sheaf existential in `Read`{.Agda} can be opened, and only the two memberships in `P`{.Agda} are kept.
<!--zh-->
**引理** (`Rsub`{.Agda}) `R`{.Agda} 的每个条目的两个端点都属于 `P`{.Agda}。结论是零化命题，所以可以拆开 `Read`{.Agda} 中的层化存在量化，只保留两个属于 `P`{.Agda} 的证明。
<!--ja-->
**補題** (`Rsub`{.Agda}) `R`{.Agda} の項目の両端点は `P`{.Agda} に属する。結論は零化命題なので、`Read`{.Agda} の層化存在量化を開くことができ、`P`{.Agda} への二つの帰属だけが残る。
<!--/-->

```agda
  Rsub : (a b : S) → Holds R a b
       → (a .fst ∈ᵗ P .fst) × (b .fst ∈ᵗ P .fst)
  Rsub a b h = rec♯ (((a .fst ∈ P .fst) ∧̃ (b .fst ∈ P .fst)) .fst)
    (((a .fst ∈ P .fst) ∧̃ (b .fst ∈ P .fst)) .snd)
    (λ { (_ , _ , ma , mb , _) → ma , mb })
```

<!--en-->
The reading `R-out a b h`{.Agda} of the given entry is the last argument.
<!--zh-->
最后一个参数是给定条目的读法 `R-out a b h`{.Agda}。
<!--ja-->
最後の引数は、与えられた項目の読み `R-out a b h`{.Agda} である。
<!--/-->

```agda
    (R-out a b h)
```

<!--en-->
## Collapsing the pulled-back order

The module `Code`{.Agda} of the order-type construction collapses a relation set of the constructible universe that lives on a set. Here the set is `P`{.Agda} and the relation set is `R`{.Agda}, with `Rsub`{.Agda} certifying that `R`{.Agda} lives on `P`{.Agda}. The module presents `P`{.Agda} by its small domain `Dom`{.Agda} with the embedding `up`{.Agda} into `S`{.Agda}. It defines the order `a ≺ b`{.Agda} on `Dom`{.Agda}, which holds when `R`{.Agda} relates `up a`{.Agda} and `up b`{.Agda}. From a well-founded transitive order it constructs the Mostowski collapse `col`{.Agda}, the ordinal `col b`{.Agda} for every index `b`{.Agda}, and the set `otL`{.Agda} of all collapse values. The graph of the collapse is a coded injection of `P`{.Agda} into `otL`{.Agda} when the order is trichotomous. We have to show that the pulled-back order has the three properties.

**Construction** (`OT`{.Agda}) We open the order-type construction at `P`{.Agda}, `R`{.Agda} and `Rsub`{.Agda}.
<!--zh-->
## 塌缩拉回的序

序型构造的模块 `Code`{.Agda} 塌缩一个定义在某集合上的、可构造宇宙中的关系集合。这里集合是 `P`{.Agda}，关系集合是 `R`{.Agda}，`Rsub`{.Agda} 保证 `R`{.Agda} 定义在 `P`{.Agda} 上。该模块用它的小定义域 `Dom`{.Agda} 来呈现 `P`{.Agda}，嵌入 `up`{.Agda} 把它送入 `S`{.Agda}。它在 `Dom`{.Agda} 上定义序 `a ≺ b`{.Agda}，当 `R`{.Agda} 把 `up a`{.Agda} 与 `up b`{.Agda} 相联时它成立。由良基而传递的序，它构造 Mostowski 塌缩 `col`{.Agda}，即每个指标 `b`{.Agda} 对应的序数 `col b`{.Agda}，以及全体塌缩值的集合 `otL`{.Agda}。当序满足三分律时，塌缩的图是 `P`{.Agda} 到 `otL`{.Agda} 的编码单射。我们要证明拉回的序具有这三条性质。

**构造** (`OT`{.Agda}) 我们在 `P`{.Agda}、`R`{.Agda} 与 `Rsub`{.Agda} 处打开序型构造。
<!--ja-->
## 引き戻した順序の崩壊

順序型の構成のモジュール `Code`{.Agda} は、ある集合の上にある構成可能宇宙の関係の集合を崩壊させる。ここで集合は `P`{.Agda}、関係の集合は `R`{.Agda} であり、`Rsub`{.Agda} が `R`{.Agda} が `P`{.Agda} の上にあることを保証する。このモジュールは `P`{.Agda} を小さな定義域 `Dom`{.Agda} で提示し、埋め込み `up`{.Agda} が `S`{.Agda} へ送る。`Dom`{.Agda} の上に順序 `a ≺ b`{.Agda} を定め、これは `R`{.Agda} が `up a`{.Agda} と `up b`{.Agda} を関係づけるときに成り立つ。整礎で推移的な順序から、各添字 `b`{.Agda} に順序数 `col b`{.Agda} を与える Mostowski 崩壊 `col`{.Agda} と、崩壊の値すべての集合 `otL`{.Agda} を構成する。順序が三分律を満たすとき、崩壊のグラフは `P`{.Agda} から `otL`{.Agda} への符号化された単射になる。引き戻した順序がこの三つの性質をもつことを示さなければならない。

**構成** (`OT`{.Agda}) 順序型の構成を `P`{.Agda}、`R`{.Agda}、`Rsub`{.Agda} で開く。
<!--/-->

```agda
  module OT = Code P R Rsub
    using ( Dom; Dom≡; toDom; up; up-mem; up-toDom; ↪; _≺_; ≺-in; ≺-out; module Conjuncts )
```

<!--en-->
**Construction** (`val`{.Agda}) Every element of `P`{.Agda} has an actual value under `G`{.Agda}, not only a sheaf existential of values. By `svG`{.Agda}, at most one value satisfies `Holds G x y`{.Agda}, and the condition is a null proposition. The carrier `S`{.Agda} is a sheaf (`isSheafL`{.Agda}), so `extract`{.Agda} turns the sheaf existential `valG x m`{.Agda} into a value. The definition is sealed.
<!--zh-->
**构造** (`val`{.Agda}) `P`{.Agda} 的每个元素在 `G`{.Agda} 下都有一个实际的取值，而不只是取值的层化存在量化。由 `svG`{.Agda}，至多一个取值满足 `Holds G x y`{.Agda}，且这个条件是零化命题。载体 `S`{.Agda} 是[层]{.term-ref #sheaf} (`isSheafL`{.Agda})，所以 `extract`{.Agda} 把层化存在量化 `valG x m`{.Agda} 变成一个取值。该定义被封装。
<!--ja-->
**構成** (`val`{.Agda}) `P`{.Agda} の各要素は、値の層化存在量化だけでなく、`G`{.Agda} のもとで実際の値をもつ。`svG`{.Agda} により、`Holds G x y`{.Agda} を満たす値は高々一つであり、この条件は零化命題である。台 `S`{.Agda} は層 (`isSheafL`{.Agda}) なので、`extract`{.Agda} が層化存在量化 `valG x m`{.Agda} を一つの値に変える。定義は封じられている。
<!--/-->

```agda
  opaque
    val : (x : S) → x .fst ∈ᵗ P .fst → Σ[ y ∶ S ] Holds G x y
    val x m = extract isSheafL (λ y → ((pr (x .fst) (y .fst)) ∈ G .fst) .fst)
      (λ y → ((pr (x .fst) (y .fst)) ∈ G .fst) .snd)
      (λ y y' h h' → L≡ (svG x y y' h h')) (valG x m)
```

<!--en-->
**Construction** (`v`{.Agda} `v-holds`{.Agda})

- `v`{.Agda} sends an index `b`{.Agda} of `Dom`{.Agda} to the value of `G`{.Agda} at the element `up b`{.Agda}.
- `v-holds`{.Agda} records that `G`{.Agda} sends `up b`{.Agda} to `v b`{.Agda}.
<!--zh-->
**构造** (`v`{.Agda} `v-holds`{.Agda})

- `v`{.Agda} 把 `Dom`{.Agda} 的指标 `b`{.Agda} 送到 `G`{.Agda} 在元素 `up b`{.Agda} 处的取值。
- `v-holds`{.Agda} 记录 `G`{.Agda} 把 `up b`{.Agda} 送到 `v b`{.Agda}。
<!--ja-->
**構成** (`v`{.Agda} `v-holds`{.Agda})

- `v`{.Agda} は `Dom`{.Agda} の添字 `b`{.Agda} を、要素 `up b`{.Agda} での `G`{.Agda} の値に送る。
- `v-holds`{.Agda} は、`G`{.Agda} が `up b`{.Agda} を `v b`{.Agda} に送ることを記録する。
<!--/-->

```agda
    v : OT.Dom → S
    v b = (val (OT.up b) (OT.up-mem b)) .fst
    v-holds : (b : OT.Dom) → Holds G (OT.up b) (v b)
    v-holds b = (val (OT.up b) (OT.up-mem b)) .snd
```

<!--en-->
**Lemma** (`v∈δ`{.Agda}) Every value `v b`{.Agda} belongs to the successor cardinal `δ`{.Agda}, by the range condition `ranG`{.Agda}.
<!--zh-->
**引理** (`v∈δ`{.Agda}) 由值域条件 `ranG`{.Agda}，每个取值 `v b`{.Agda} 都属于后继基数 `δ`{.Agda}。
<!--ja-->
**補題** (`v∈δ`{.Agda}) 値域の条件 `ranG`{.Agda} により、各値 `v b`{.Agda} は後続基数 `δ`{.Agda} に属する。
<!--/-->

```agda
  v∈δ : (b : OT.Dom) → (v b) .fst ∈ᵗ δ .fst
  v∈δ b = ranG (OT.up b) (v b) (v-holds b)
```

<!--en-->
**Lemma** (`ord-v`{.Agda}) Every value `v b`{.Agda} is an ordinal, because it is an element of the ordinal `δ`{.Agda} (`mem-ord`{.Agda}). Ordinals are compared by membership, which is what turns `v`{.Agda} into a transfer of the order from `δ`{.Agda} to `Dom`{.Agda}.
<!--zh-->
**引理** (`ord-v`{.Agda}) 每个取值 `v b`{.Agda} 都是序数，因为它是序数 `δ`{.Agda} 的元素 (`mem-ord`{.Agda})。序数之间按成员关系比较，这使 `v`{.Agda} 成为把序从 `δ`{.Agda} 转移到 `Dom`{.Agda} 的映射。
<!--ja-->
**補題** (`ord-v`{.Agda}) 各値 `v b`{.Agda} は順序数である。順序数 `δ`{.Agda} の要素だからである (`mem-ord`{.Agda})。順序数は帰属で比較され、これが `v`{.Agda} を `δ`{.Agda} から `Dom`{.Agda} への順序の移送にする。
<!--/-->

```agda
  ord-v : (b : OT.Dom) → IsOrd ((v b) .fst)
  ord-v b = mem-ord {A = δ .fst} ordδ ((v b) .fst) (v∈δ b)
```

<!--en-->
**Lemma** (`≺-fwd`{.Agda}) If `a ≺ b`{.Agda}, then `v a`{.Agda} belongs to `v b`{.Agda}.
<!--zh-->
**引理** (`≺-fwd`{.Agda}) 若 `a ≺ b`{.Agda}，则 `v a`{.Agda} 属于 `v b`{.Agda}。
<!--ja-->
**補題** (`≺-fwd`{.Agda}) `a ≺ b`{.Agda} なら、`v a`{.Agda} は `v b`{.Agda} に属する。
<!--/-->

```agda
  ≺-fwd : (a b : OT.Dom) → a OT.≺ b → (v a) .fst ∈ᵗ (v b) .fst
```

<!--en-->
**Proof** The relation `a ≺ b`{.Agda} gives an entry of `R`{.Agda}, and `R-out`{.Agda} reads it as images `x`{.Agda} and `y`{.Agda} of `up a`{.Agda} and `up b`{.Agda} with `x`{.Agda} belonging to `y`{.Agda}. The goal is a membership, a null proposition, so `rec♯`{.Agda} unwraps the sheaf existential. By single-valuedness `svG`{.Agda}, the image `x`{.Agda} is `v a`{.Agda}.
<!--zh-->
**证明** 关系 `a ≺ b`{.Agda} 给出 `R`{.Agda} 的一个条目，`R-out`{.Agda} 把它读作 `up a`{.Agda} 与 `up b`{.Agda} 的像 `x`{.Agda} 与 `y`{.Agda}，且 `x`{.Agda} 属于 `y`{.Agda}。目标是成员关系，它是零化命题，所以 `rec♯`{.Agda} 拆开层化存在量化。由单值性 `svG`{.Agda}，像 `x`{.Agda} 就是 `v a`{.Agda}。
<!--ja-->
**証明** 関係 `a ≺ b`{.Agda} は `R`{.Agda} の項目を与え、`R-out`{.Agda} がそれを `up a`{.Agda} と `up b`{.Agda} の像 `x`{.Agda} と `y`{.Agda} で `x`{.Agda} が `y`{.Agda} に属するものと読む。ゴールは帰属であり、零化命題なので、`rec♯`{.Agda} が層化存在量化を開く。一価性 `svG`{.Agda} により、像 `x`{.Agda} は `v a`{.Agda} である。
<!--/-->

```agda
  ≺-fwd a b k = rec♯ (((v a) .fst ∈ (v b) .fst) .fst) (((v a) .fst ∈ (v b) .fst) .snd)
    (λ { (x , y , _ , _ , ha , hb , hxy) →
      subst2 (λ s t → s ∈ᵗ t)
        (svG (OT.up a) x (v a) ha (v-holds a))
```

<!--en-->
Likewise the image `y`{.Agda} is `v b`{.Agda}, and transporting the membership of `x`{.Agda} in `y`{.Agda} along the two equations gives the claim. The last argument is the reading of the entry given by `≺-out`{.Agda}.
<!--zh-->
同样，像 `y`{.Agda} 就是 `v b`{.Agda}，沿这两个等式搬运 `x`{.Agda} 属于 `y`{.Agda}，即得所证。最后一个参数是 `≺-out`{.Agda} 给出的条目的读法。
<!--ja-->
同様に像 `y`{.Agda} は `v b`{.Agda} であり、`x`{.Agda} が `y`{.Agda} に属することを二つの等式に沿って輸送すれば主張が得られる。最後の引数は、`≺-out`{.Agda} が与える項目の読みである。
<!--/-->

```agda
        (svG (OT.up b) y (v b) hb (v-holds b)) hxy })
    (R-out (OT.up a) (OT.up b) (OT.≺-out a b k))
```

<!--en-->
**Lemma** (`≺-bwd`{.Agda}) Conversely, if `v a`{.Agda} belongs to `v b`{.Agda}, then `a ≺ b`{.Agda}.
<!--zh-->
**引理** (`≺-bwd`{.Agda}) 反过来，若 `v a`{.Agda} 属于 `v b`{.Agda}，则 `a ≺ b`{.Agda}。
<!--ja-->
**補題** (`≺-bwd`{.Agda}) 逆に、`v a`{.Agda} が `v b`{.Agda} に属するなら、`a ≺ b`{.Agda} である。
<!--/-->

```agda
  ≺-bwd : (a b : OT.Dom) → (v a) .fst ∈ᵗ (v b) .fst → a OT.≺ b
```

<!--en-->
**Proof** The lemma `R-in`{.Agda}, applied with the images `v a`{.Agda} and `v b`{.Agda}, the memberships `up-mem`{.Agda} and the facts `v-holds`{.Agda}, relates `up a`{.Agda} and `up b`{.Agda} in `R`{.Agda}. Then `≺-in`{.Agda} turns this into `a ≺ b`{.Agda}.
<!--zh-->
**证明** 引理 `R-in`{.Agda} 取像 `v a`{.Agda} 与 `v b`{.Agda}、成员关系 `up-mem`{.Agda} 以及事实 `v-holds`{.Agda}，使 `up a`{.Agda} 与 `up b`{.Agda} 在 `R`{.Agda} 中相关。然后 `≺-in`{.Agda} 把它变成 `a ≺ b`{.Agda}。
<!--ja-->
**証明** 補題 `R-in`{.Agda} を、像 `v a`{.Agda} と `v b`{.Agda}、帰属 `up-mem`{.Agda}、事実 `v-holds`{.Agda} に適用すると、`up a`{.Agda} と `up b`{.Agda} は `R`{.Agda} で関係する。続いて `≺-in`{.Agda} がこれを `a ≺ b`{.Agda} に変える。
<!--/-->

```agda
  ≺-bwd a b h = OT.≺-in a b
    (R-in (OT.up a) (OT.up b) (v a) (v b)
      (OT.up-mem a) (OT.up-mem b) (v-holds a) (v-holds b) h)
```

<!--en-->
## The collapse is an ordinal

Transferring the order from `δ`{.Agda} to `Dom`{.Agda} gives the three properties that the collapse needs. Well-foundedness comes from the foundation of the cumulative hierarchy, transitivity from the transitivity of `δ`{.Agda}, and trichotomy from the trichotomy of ordinals.

**Lemma** (`wf`{.Agda}) The order `≺`{.Agda} is well founded in the sheafified sense: every index is accessible. We use the module `WD`{.Agda} of sheafified accessibility for `≺`{.Agda}. An index is accessible when all its predecessors are, and accessibility can be glued along irrefutable propositions.
<!--zh-->
## 塌缩是序数

把序从 `δ`{.Agda} 转移到 `Dom`{.Agda}，得到塌缩所需的三条性质。良基性来自累积层级的基础公理，传递性来自 `δ`{.Agda} 的传递性，三分律来自序数的三分律。

**引理** (`wf`{.Agda}) 序 `≺`{.Agda} 在层化的意义下是良基的：每个指标都是可及的。我们使用 `≺`{.Agda} 的层化可及性模块 `WD`{.Agda}。一个指标是可及的，当且仅当它的所有前驱都是可及的；可及性可以沿不可反驳命题粘合。
<!--ja-->
## 崩壊は順序数である

順序を `δ`{.Agda} から `Dom`{.Agda} へ移すと、崩壊が必要とする三つの性質が得られる。整礎性は累積階層の基礎の公理から、推移性は `δ`{.Agda} の推移性から、三分律は順序数の三分律から従う。

**補題** (`wf`{.Agda}) 順序 `≺`{.Agda} は層化の意味で整礎である。すべての添字は到達可能である。`≺`{.Agda} の層化された到達可能性のモジュール `WD`{.Agda} を使う。添字が到達可能であるのは、その前者がすべて到達可能なときであり、到達可能性は反論不能な命題に沿って貼り合わせられる。
<!--/-->

<!--en-->
`-- perf:` `wf`{.Agda}, `≺-trans`{.Agda} and `tri`{.Agda} are sealed, as in the module `Coll` of the cardinal square law, so that no consumer unfolds the well-founded transfer along `v`{.Agda}.
<!--zh-->
`-- perf:` `wf`{.Agda}、`≺-trans`{.Agda} 与 `tri`{.Agda} 被封装，与平方律一章中的模块 `Coll` 相同，这样使用者就不会展开沿 `v`{.Agda} 的良基转移。
<!--ja-->
`-- perf:` `wf`{.Agda}、`≺-trans`{.Agda}、`tri`{.Agda} は、平方律の章のモジュール `Coll` と同じく封じられており、利用者が `v`{.Agda} に沿った整礎性の移送を展開しないようにしている。
<!--/-->

```agda
  private module WD = Sheafified OT._≺_ ℓ
  opaque
    wf : WD.WellFounded♯
```

<!--en-->
**Proof** By the foundation of the cumulative hierarchy (`foundationV`{.Agda}), membership is well founded, and we induct along it on the value `v b`{.Agda}. The induction runs through the sheafified accessibility of membership, whose elimination principle `Sheafified.induction`{.Agda} takes a null predicate.
<!--zh-->
**证明** 由累积层级的基础公理 (`foundationV`{.Agda})，成员关系是良基的，我们沿它对取值 `v b`{.Agda} 归纳。归纳通过成员关系的层化可及性进行，其消去原理 `Sheafified.induction`{.Agda} 接收一个零化的谓词。
<!--ja-->
**証明** 累積階層の基礎の公理 (`foundationV`{.Agda}) により、帰属は整礎であり、これに沿って値 `v b`{.Agda} について帰納する。帰納は帰属の層化された到達可能性を通して行われ、その除去原理 `Sheafified.induction`{.Agda} は零化的な述語を受け取る。
<!--/-->

```agda
    wf b = Sheafified.induction _∈ᵗ_ ℓ foundationV Z nZ step ((v b) .fst) b refl
      where
```

<!--en-->
The predicate `Z u`{.Agda} says that every index whose value is `u`{.Agda} is accessible. It is a proposition, since accessibility is one.
<!--zh-->
谓词 `Z u`{.Agda} 说，取值为 `u`{.Agda} 的每个指标都是可及的。它是命题，因为可及性是命题。
<!--ja-->
述語 `Z u`{.Agda} は、値が `u`{.Agda} であるすべての添字が到達可能であることを述べる。到達可能性が命題なので、これは命題である。
<!--/-->

```agda
      Z : V♯ → hProp (ℓ-suc ℓ)
      Z u = ((b' : OT.Dom) → (v b') .fst ≡ u → WD.Acc♯ b')
          , isPropΠ λ _ → isPropΠ λ _ → WD.isPropAcc♯
```

<!--en-->
It is also null, because accessibility is null (`WD.nullAcc♯`{.Agda}), as the induction requires.
<!--zh-->
它也是零化的，因为可及性是零化的 (`WD.nullAcc♯`{.Agda})，这正是归纳所要求的。
<!--ja-->
これは零化的でもある。到達可能性が零化的であり (`WD.nullAcc♯`{.Agda})、帰納がそれを要求するからである。
<!--/-->

```agda
      nZ : (u : V♯) → isNull ℓ (Z u)
      nZ u Q d g b' e = WD.nullAcc♯ b' Q d λ p → g p b' e
```

<!--en-->
For the induction step, let the hypothesis hold at every element `w`{.Agda} of `u`{.Agda}, and let `b'`{.Agda} be an index with value `u`{.Agda}. The index `b'`{.Agda} is accessible once every predecessor `a`{.Agda} with `a ≺ b'`{.Agda} is. For such an `a`{.Agda}, the lemma `≺-fwd`{.Agda} gives `v a`{.Agda} belonging to `u`{.Agda}, and the hypothesis at `v a`{.Agda} applies to `a`{.Agda}.
<!--zh-->
对于归纳步骤，设假设在 `u`{.Agda} 的每个元素 `w`{.Agda} 处成立，并设 `b'`{.Agda} 是取值为 `u`{.Agda} 的指标。只要每个满足 `a ≺ b'`{.Agda} 的前驱 `a`{.Agda} 都可及，`b'`{.Agda} 就可及。对这样的 `a`{.Agda}，引理 `≺-fwd`{.Agda} 给出 `v a`{.Agda} 属于 `u`{.Agda}，于是 `v a`{.Agda} 处的假设适用于 `a`{.Agda}。
<!--ja-->
帰納段階では、仮定が `u`{.Agda} の各要素 `w`{.Agda} で成り立つとし、`b'`{.Agda} を値が `u`{.Agda} である添字とする。`a ≺ b'`{.Agda} を満たす前者 `a`{.Agda} がすべて到達可能なら、`b'`{.Agda} は到達可能である。そのような `a`{.Agda} について、補題 `≺-fwd`{.Agda} が `v a`{.Agda} が `u`{.Agda} に属することを与え、`v a`{.Agda} での仮定が `a`{.Agda} に適用できる。
<!--/-->

```agda
      step : (u : V♯) → ((w : V♯) → w ∈ᵗ u → ⟨ Z w ⟩) → ⟨ Z u ⟩
      step u ih b' e = WD.acc λ a k →
        ih ((v a) .fst) (subst (λ w → (v a) .fst ∈ᵗ w) e (≺-fwd a b' k)) a refl
```

<!--en-->
**Lemma** (`≺-trans`{.Agda}) The order `≺`{.Agda} is transitive.
<!--zh-->
**引理** (`≺-trans`{.Agda}) 序 `≺`{.Agda} 是传递的。
<!--ja-->
**補題** (`≺-trans`{.Agda}) 順序 `≺`{.Agda} は推移的である。
<!--/-->

```agda
  opaque
    ≺-trans : {a b c : OT.Dom} → a OT.≺ b → b OT.≺ c → a OT.≺ c
```

<!--en-->
**Proof** From `a ≺ b`{.Agda} and `b ≺ c`{.Agda}, the lemma `≺-fwd`{.Agda} gives `v a`{.Agda} in `v b`{.Agda} and `v b`{.Agda} in `v c`{.Agda}. Since `v c`{.Agda} is an element of the ordinal `δ`{.Agda}, it is transitive (the second component of `ordδ`{.Agda}), so `v a`{.Agda} belongs to `v c`{.Agda}. Then `≺-bwd`{.Agda} gives `a ≺ c`{.Agda}.
<!--zh-->
**证明** 由 `a ≺ b`{.Agda} 与 `b ≺ c`{.Agda}，引理 `≺-fwd`{.Agda} 给出 `v a`{.Agda} 属于 `v b`{.Agda}，`v b`{.Agda} 属于 `v c`{.Agda}。`v c`{.Agda} 是序数 `δ`{.Agda} 的元素，所以它是传递的 (`ordδ`{.Agda} 的第二分量)，于是 `v a`{.Agda} 属于 `v c`{.Agda}。再由 `≺-bwd`{.Agda} 得 `a ≺ c`{.Agda}。
<!--ja-->
**証明** `a ≺ b`{.Agda} と `b ≺ c`{.Agda} から、補題 `≺-fwd`{.Agda} は `v a`{.Agda} が `v b`{.Agda} に、`v b`{.Agda} が `v c`{.Agda} に属することを与える。`v c`{.Agda} は順序数 `δ`{.Agda} の要素なので推移的であり (`ordδ`{.Agda} の第二成分)、`v a`{.Agda} は `v c`{.Agda} に属する。続いて `≺-bwd`{.Agda} が `a ≺ c`{.Agda} を与える。
<!--/-->

```agda
    ≺-trans {a} {b} {c} k k' = ≺-bwd a c
      (ordδ .snd ((v c) .fst) (v∈δ c) (≺-fwd a b k) (≺-fwd b c k'))
```

<!--en-->
**Lemma** (`tri`{.Agda}) Any two indices are comparable, as a sheaf existential: `a ≺ b`{.Agda}, or `a ≡ b`{.Agda}, or `b ≺ a`{.Agda}.
<!--zh-->
**引理** (`tri`{.Agda}) 任意两个指标都可比较，这以层化存在量化陈述：`a ≺ b`{.Agda}、`a ≡ b`{.Agda} 或 `b ≺ a`{.Agda}。
<!--ja-->
**補題** (`tri`{.Agda}) 任意の二つの添字は、層化存在量化の形で比較できる。`a ≺ b`{.Agda}、`a ≡ b`{.Agda}、`b ≺ a`{.Agda} のいずれかである。
<!--/-->

```agda
    tri : (a b : OT.Dom) → ∥ (a OT.≺ b) ⊎ ((a ≡ b) ⊎ (b OT.≺ a)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The values `v a`{.Agda} and `v b`{.Agda} are ordinals (`ord-v`{.Agda}), so the trichotomy of ordinals (`ord-tri`{.Agda}) compares them, again as a sheaf existential. The function `go`{.Agda} converts the outcome into the comparison of the indices, and `map♯`{.Agda} applies it under the sheaf existential.
<!--zh-->
**证明** 取值 `v a`{.Agda} 与 `v b`{.Agda} 是序数 (`ord-v`{.Agda})，所以序数的三分律 (`ord-tri`{.Agda}) 比较它们，结论同样是层化存在量化。函数 `go`{.Agda} 把结果转成指标的比较，`map♯`{.Agda} 在层化存在量化之下应用它。
<!--ja-->
**証明** 値 `v a`{.Agda} と `v b`{.Agda} は順序数 (`ord-v`{.Agda}) なので、順序数の三分律 (`ord-tri`{.Agda}) がそれらを、やはり層化存在量化の形で比較する。関数 `go`{.Agda} がその結果を添字の比較に変換し、`map♯`{.Agda} が層化存在量化の下でそれを適用する。
<!--/-->

```agda
    tri a b = map♯ go (ord-tri ((v a) .fst) (ord-v a) ((v b) .fst) (ord-v b))
      where
      go : Tri ((v a) .fst) ((v b) .fst)
         → (a OT.≺ b) ⊎ ((a ≡ b) ⊎ (b OT.≺ a))
```

<!--en-->
If `v a`{.Agda} belongs to `v b`{.Agda}, then `≺-bwd`{.Agda} gives `a ≺ b`{.Agda}. If `v a`{.Agda} equals `v b`{.Agda}, then the injectivity `injG`{.Agda} of `G`{.Agda} identifies the elements `up a`{.Agda} and `up b`{.Agda}, and `Dom≡`{.Agda} identifies the indices.
<!--zh-->
若 `v a`{.Agda} 属于 `v b`{.Agda}，则 `≺-bwd`{.Agda} 给出 `a ≺ b`{.Agda}。若 `v a`{.Agda} 等于 `v b`{.Agda}，则 `G`{.Agda} 的单射性 `injG`{.Agda} 认同元素 `up a`{.Agda} 与 `up b`{.Agda}，而 `Dom≡`{.Agda} 认同这两个指标。
<!--ja-->
`v a`{.Agda} が `v b`{.Agda} に属するなら、`≺-bwd`{.Agda} が `a ≺ b`{.Agda} を与える。`v a`{.Agda} が `v b`{.Agda} に等しいなら、`G`{.Agda} の単射性 `injG`{.Agda} が要素 `up a`{.Agda} と `up b`{.Agda} を同一視し、`Dom≡`{.Agda} が添字を同一視する。
<!--/-->

```agda
      go (inl h)       = inl (≺-bwd a b h)
      go (inr (inl e)) = inr (inl (OT.Dom≡
        (injG (v a) (OT.up a) (OT.up b) (v-holds a)
          (subst (λ w → pr (OT.↪ b) w ∈ᵗ G .fst) (sym e) (v-holds b)))))
```

<!--en-->
The remaining case is `v b`{.Agda} belonging to `v a`{.Agda}, for which `≺-bwd`{.Agda} gives `b ≺ a`{.Agda}.
<!--zh-->
剩下的情形是 `v b`{.Agda} 属于 `v a`{.Agda}，此时 `≺-bwd`{.Agda} 给出 `b ≺ a`{.Agda}。
<!--ja-->
残る場合は `v b`{.Agda} が `v a`{.Agda} に属するときで、`≺-bwd`{.Agda} が `b ≺ a`{.Agda} を与える。
<!--/-->

```agda
      go (inr (inr h)) = inr (inr (≺-bwd b a h))
```

<!--en-->
With well-foundedness and transitivity, the module `OT.Conjuncts`{.Agda} of the order-type construction provides the collapse `col`{.Agda} with its ordinal values (`col-ord`{.Agda}) and its membership description (`col-out`{.Agda}), the set `otL`{.Agda} of collapse values with its two readings (`otL-in`{.Agda}, `otL-out`{.Agda}), and the graph `colTable`{.Agda} of the collapse as a set of the constructible universe.
<!--zh-->
有了良基性与传递性，序型构造的模块 `OT.Conjuncts`{.Agda} 就提供塌缩 `col`{.Agda}，连同它的序数值 (`col-ord`{.Agda}) 与成员关系描述 (`col-out`{.Agda})；提供塌缩值的集合 `otL`{.Agda} 及其两个读法 (`otL-in`{.Agda}、`otL-out`{.Agda})；还提供塌缩的图 `colTable`{.Agda}，它是可构造宇宙的集合。
<!--ja-->
整礎性と推移性があれば、順序型の構成のモジュール `OT.Conjuncts`{.Agda} が、順序数の値 (`col-ord`{.Agda}) と帰属の記述 (`col-out`{.Agda}) をもつ崩壊 `col`{.Agda}、二つの読み (`otL-in`{.Agda}、`otL-out`{.Agda}) をもつ崩壊の値の集合 `otL`{.Agda}、そして構成可能宇宙の集合としての崩壊のグラフ `colTable`{.Agda} を与える。
<!--/-->

```agda
  module C = OT.Conjuncts wf ≺-trans
    using ( module Inj; col; col-ord; col-out; colTable; colTable-in
          ; colTable-pair; otL; otL-in; otL-out )
```

<!--en-->
Trichotomy `tri`{.Agda} adds injectivity of the collapse (`col-inj`{.Agda}), because two indices with the same collapse value cannot be comparable by `≺`{.Agda}. It then assembles the code `code`{.Agda}, which says that `colTable`{.Agda} codes an injection of `P`{.Agda} into `otL`{.Agda}, and provides the module `I.Inverse`{.Agda}, used below to turn the collapse around.
<!--zh-->
三分律 `tri`{.Agda} 添上塌缩的单射性 (`col-inj`{.Agda})，因为塌缩值相同的两个指标不可能由 `≺`{.Agda} 比较。随后它装配出编码 `code`{.Agda}，说明 `colTable`{.Agda} 编码了 `P`{.Agda} 到 `otL`{.Agda} 的单射，并提供模块 `I.Inverse`{.Agda}，下面用它把塌缩倒转。
<!--ja-->
三分律 `tri`{.Agda} は崩壊の単射性 (`col-inj`{.Agda}) を加える。崩壊の値が等しい二つの添字は `≺`{.Agda} で比較できないからである。続いて符号 `code`{.Agda} を組み立て、`colTable`{.Agda} が `P`{.Agda} から `otL`{.Agda} への単射を符号化することを述べ、崩壊を逆向きにするために後で使うモジュール `I.Inverse`{.Agda} を与える。
<!--/-->

```agda
  module I = C.Inj tri using ( code; col-inj; module Inverse )
```

<!--en-->
**Lemma** (`power-into-ot`{.Agda}) Forgetting the graph, the power set injects into the order type: `InjL P C.otL`{.Agda}.
<!--zh-->
**引理** (`power-into-ot`{.Agda}) 忘掉具体的图，幂集单射到序型中：`InjL P C.otL`{.Agda}。
<!--ja-->
**補題** (`power-into-ot`{.Agda}) グラフを忘れれば、冪集合は順序型へ単射に入る。`InjL P C.otL`{.Agda} である。
<!--/-->

```agda
  power-into-ot : InjL P C.otL
  power-into-ot = ∣ C.colTable , I.code ∣♯
```

<!--en-->
**Lemma** (`ot-ord`{.Agda}) The order type `otL`{.Agda} is an ordinal.

**Proof** An ordinal is a transitive set whose elements are transitive. The proof provides the two components as `tr`{.Agda} and `mem`{.Agda}. For the elements, let `x`{.Agda} belong to `otL`{.Agda}. By `otL-out`{.Agda}, the set `x`{.Agda} is a collapse value `col b`{.Agda} in the sense of a sheaf existential. The goal that `x`{.Agda} is transitive is a null proposition (`nullIsTransV`{.Agda}), so `rec♯`{.Agda} unwraps the existential.
<!--zh-->
**引理** (`ot-ord`{.Agda}) 序型 `otL`{.Agda} 是序数。

**证明** 序数是元素都传递的传递集。证明把这两个分量写作 `tr`{.Agda} 与 `mem`{.Agda}。对于元素，设 `x`{.Agda} 属于 `otL`{.Agda}。由 `otL-out`{.Agda}，集合 `x`{.Agda} 是某个塌缩值 `col b`{.Agda}，这是在层化存在量化的意义下说的。目标「`x`{.Agda} 是传递的」是零化命题 (`nullIsTransV`{.Agda})，所以 `rec♯`{.Agda} 拆开这个存在量化。
<!--ja-->
**補題** (`ot-ord`{.Agda}) 順序型 `otL`{.Agda} は順序数である。

**証明** 順序数は、要素がすべて推移的である推移的集合である。証明は二つの成分を `tr`{.Agda} と `mem`{.Agda} として与える。要素については、`x`{.Agda} が `otL`{.Agda} に属するとする。`otL-out`{.Agda} により、集合 `x`{.Agda} は、層化存在量化の意味で、ある崩壊の値 `col b`{.Agda} である。ゴール「`x`{.Agda} は推移的である」は零化命題 (`nullIsTransV`{.Agda}) なので、`rec♯`{.Agda} がこの存在量化を開く。
<!--/-->

```agda
  ot-ord : IsOrd (C.otL .fst)
  ot-ord = tr , mem
    where
    mem : (x : V♯) → x ∈ᵗ C.otL .fst → isTransV x
    mem x h = rec♯ (isTransVₚ x) (nullIsTransV x)
```

<!--en-->
Each collapse value `col b`{.Agda} is an ordinal (`col-ord`{.Agda}), hence transitive, and the equation `col b ≡ x`{.Agda} transports this to `x`{.Agda}.
<!--zh-->
每个塌缩值 `col b`{.Agda} 都是序数 (`col-ord`{.Agda})，因而传递，等式 `col b ≡ x`{.Agda} 把这一点搬运到 `x`{.Agda}。
<!--ja-->
各崩壊の値 `col b`{.Agda} は順序数 (`col-ord`{.Agda}) なので推移的であり、等式 `col b ≡ x`{.Agda} がこれを `x`{.Agda} に輸送する。
<!--/-->

```agda
      (λ { (b , e) → subst isTransV e (C.col-ord b .fst) })
      (C.otL-out x h)
```

<!--en-->
It remains to show that `otL`{.Agda} itself is transitive. Let `y`{.Agda} belong to `x`{.Agda}, and `x`{.Agda} to `otL`{.Agda}. The goal `y ∈ otL`{.Agda} is a null proposition, so we may open the existential given by `otL-out`{.Agda} and present `x`{.Agda} as `col b`{.Agda}.
<!--zh-->
还要证明 `otL`{.Agda} 本身是传递的。设 `y`{.Agda} 属于 `x`{.Agda}，`x`{.Agda} 属于 `otL`{.Agda}。目标「`y`{.Agda} 属于 `otL`{.Agda}」是零化命题，所以可以拆开 `otL-out`{.Agda} 给出的存在量化，把 `x`{.Agda} 呈现为 `col b`{.Agda}。
<!--ja-->
残るのは `otL`{.Agda} 自身が推移的であることの証明である。`y`{.Agda} が `x`{.Agda} に、`x`{.Agda} が `otL`{.Agda} に属するとする。ゴール「`y`{.Agda} が `otL`{.Agda} に属する」は零化命題なので、`otL-out`{.Agda} が与える存在量化を開いて、`x`{.Agda} を `col b`{.Agda} として提示できる。
<!--/-->

```agda
    tr : isTransV (C.otL .fst)
    tr {x} {y} y∈x x∈ot =
      rec♯ ((y ∈ C.otL .fst) .fst) ((y ∈ C.otL .fst) .snd) outer (C.otL-out x x∈ot)
      where
      outer : Σ[ b ∶ OT.Dom ] (C.col b ≡ x) → y ∈ᵗ C.otL .fst
```

<!--en-->
After replacing `x`{.Agda} by `col b`{.Agda}, the description `col-out`{.Agda} of membership in a collapse value gives, again as a sheaf existential, a predecessor `r ≺ b`{.Agda} whose collapse value is `y`{.Agda}.
<!--zh-->
把 `x`{.Agda} 换成 `col b`{.Agda} 之后，塌缩值的成员关系描述 `col-out`{.Agda} 同样以层化存在量化给出一个前驱 `r ≺ b`{.Agda}，它的塌缩值是 `y`{.Agda}。
<!--ja-->
`x`{.Agda} を `col b`{.Agda} に置き換えると、崩壊の値への帰属の記述 `col-out`{.Agda} が、やはり層化存在量化の形で、崩壊の値が `y`{.Agda} である前者 `r ≺ b`{.Agda} を与える。
<!--/-->

```agda
      outer (b , e) = rec♯ ((y ∈ C.otL .fst) .fst) ((y ∈ C.otL .fst) .snd) inner
        (C.col-out b y (subst (λ w → y ∈ᵗ w) (sym e) y∈x))
        where
        inner : Σ[ r ∶ OT.Dom ] ((r OT.≺ b) × (C.col r ≡ y))
              → y ∈ᵗ C.otL .fst
```

<!--en-->
The collapse value of the predecessor `r`{.Agda} lies in `otL`{.Agda} (`otL-in`{.Agda}), and the equation `col r ≡ y`{.Agda} transports it to `y`{.Agda}.
<!--zh-->
前驱 `r`{.Agda} 的塌缩值属于 `otL`{.Agda} (`otL-in`{.Agda})，等式 `col r ≡ y`{.Agda} 把它搬运到 `y`{.Agda}。
<!--ja-->
前者 `r`{.Agda} の崩壊の値は `otL`{.Agda} に属し (`otL-in`{.Agda})、等式 `col r ≡ y`{.Agda} がそれを `y`{.Agda} に輸送する。
<!--/-->

```agda
        inner (r , _ , e2) =
          subst (λ w → w ∈ᵗ C.otL .fst) e2 (C.otL-in r)
```

<!--en-->
## Turning the collapse around

The collapse injects the power set into `otL`{.Agda}. To go back we need, for every element of `otL`{.Agda}, the index that it collapses from. Membership in `otL`{.Agda} gives such an index only as a sheaf existential, but the index is unique, because the collapse is injective, and the extraction of unique witnesses applies.

**Lemma** (`fib`{.Agda}) Every element `w`{.Agda} of `otL`{.Agda} has an actual index `b`{.Agda} with `col b ≡ w`{.Agda}. The extraction `extract⟪⟫`{.Agda} takes the sheaf existential `otL-out`{.Agda} to the index, for the following family `Φ`{.Agda} of conditions on the indices.
<!--zh-->
## 把塌缩倒转

塌缩把幂集单射到 `otL`{.Agda} 中。要回去，对 `otL`{.Agda} 的每个元素，我们需要它由之塌缩而来的指标。属于 `otL`{.Agda} 只以层化存在量化的形式给出这样的指标，但这个指标是唯一的，因为塌缩是单射，于是可以使用唯一见证的提取。

**引理** (`fib`{.Agda}) `otL`{.Agda} 的每个元素 `w`{.Agda} 都有一个实际的指标 `b`{.Agda} 使 `col b ≡ w`{.Agda}。提取 `extract⟪⟫`{.Agda} 把层化存在量化 `otL-out`{.Agda} 带到指标，所用的是下面关于指标的条件族 `Φ`{.Agda}。
<!--ja-->
## 崩壊を逆向きにする

崩壊は冪集合を `otL`{.Agda} へ単射に入れる。戻るには、`otL`{.Agda} の各要素について、それが崩壊してできた添字が必要である。`otL`{.Agda} への帰属はそのような添字を層化存在量化の形でしか与えないが、崩壊が単射なので添字は一意であり、一意な証人の取り出しが使える。

**補題** (`fib`{.Agda}) `otL`{.Agda} の各要素 `w`{.Agda} には、`col b ≡ w`{.Agda} を満たす実際の添字 `b`{.Agda} がある。取り出し `extract⟪⟫`{.Agda} が層化存在量化 `otL-out`{.Agda} を添字へ運ぶ。用いるのは、添字についての次の条件の族 `Φ`{.Agda} である。
<!--/-->

<!--en-->
`-- perf:` `fib`{.Agda} extracts the preimage through `extract⟪⟫`{.Agda}, which is sealed, so the inverse never meets the glued element.
<!--zh-->
`-- perf:` `fib`{.Agda} 通过被封装的 `extract⟪⟫`{.Agda} 提取原像，所以逆映射永远不会碰到被粘合的元素。
<!--ja-->
`-- perf:` `fib`{.Agda} は、封じられた `extract⟪⟫`{.Agda} を通して原像を取り出すので、逆写像が貼り合わせられた要素に出会うことはない。
<!--/-->

```agda
  fib : (w : S) → w .fst ∈ᵗ C.otL .fst → Σ[ b ∶ OT.Dom ] (C.col b ≡ w .fst)
  fib w h = extract⟪⟫ (P .fst) Φ nΦ uΦ (C.otL-out (w .fst) h)
    where
```

<!--en-->
The condition `Φ b`{.Agda} says that the collapse value of `b`{.Agda} equals `w`{.Agda}. It is a proposition, because the hierarchy `V♯`{.Agda} is a set (`trunc`{.Agda}).
<!--zh-->
条件 `Φ b`{.Agda} 说 `b`{.Agda} 的塌缩值等于 `w`{.Agda}。它是命题，因为层级 `V♯`{.Agda} 是集合 (`trunc`{.Agda})。
<!--ja-->
条件 `Φ b`{.Agda} は、`b`{.Agda} の崩壊の値が `w`{.Agda} に等しいことを述べる。階層 `V♯`{.Agda} は集合 (`trunc`{.Agda}) なので、これは命題である。
<!--/-->

```agda
    Φ : OT.Dom → hProp (ℓ-suc ℓ)
    Φ b = (C.col b ≡ w .fst) , trunc (C.col b) (w .fst)
```

<!--en-->
It is null: by the separation constructor `sep`{.Agda} of `V♯`{.Agda}, an equality of two sets that holds under every proof of an irrefutable proposition holds outright.
<!--zh-->
它是零化的：由 `V♯`{.Agda} 的分离构造子 `sep`{.Agda}，两个集合的相等只要在不可反驳命题的每个证明之下成立，就直接成立。
<!--ja-->
これは零化的である。`V♯`{.Agda} の分出の構成子 `sep`{.Agda} により、反論不能な命題の各証明のもとで成り立つ二つの集合の等しさは、無条件に成り立つ。
<!--/-->

```agda
    nΦ : (b : OT.Dom) → isNull ℓ (Φ b)
    nΦ b Q d g = sep Q d (C.col b) (w .fst) g
```

<!--en-->
At most one index satisfies it: two indices with the same collapse value are equal by the injectivity `col-inj`{.Agda}.
<!--zh-->
至多一个指标满足它：塌缩值相同的两个指标由单射性 `col-inj`{.Agda} 相等。
<!--ja-->
これを満たす添字は高々一つである。崩壊の値が等しい二つの添字は、単射性 `col-inj`{.Agda} により等しい。
<!--/-->

```agda
    uΦ : (b b' : OT.Dom) → ⟨ Φ b ⟩ → ⟨ Φ b' ⟩ → b ≡ b'
    uΦ b b' e e' = I.col-inj b b' (e ∙ sym e')
```

<!--en-->
**Construction** (`Back`{.Agda}) Applying the inverse construction `I.Inverse`{.Agda} of the collapse table to the preimage function `fib`{.Agda}, and to the bound that each preimage lies in `P`{.Agda} as an element of `S`{.Agda} (`up-mem`{.Agda}), gives a coded injection of `otL`{.Agda} into `P`{.Agda}. The submodule `Back`{.Agda} exports it.
<!--zh-->
**构造** (`Back`{.Agda}) 把塌缩表的逆构造 `I.Inverse`{.Agda} 用于原像函数 `fib`{.Agda}，以及「每个原像作为 `S`{.Agda} 的元素都属于 `P`{.Agda}」这一界 (`up-mem`{.Agda})，就得到 `otL`{.Agda} 到 `P`{.Agda} 的编码单射。子模块 `Back`{.Agda} 把它导出。
<!--ja-->
**構成** (`Back`{.Agda}) 崩壊の表の逆の構成 `I.Inverse`{.Agda} を、原像の関数 `fib`{.Agda} と、各原像が `S`{.Agda} の要素として `P`{.Agda} に属するという境界 (`up-mem`{.Agda}) に適用すると、`otL`{.Agda} から `P`{.Agda} への符号化された単射が得られる。部分モジュール `Back`{.Agda} がそれを書き出す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Back where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The result we need is the injection `injL`{.Agda}, of type `InjL otL P`{.Agda}.
<!--zh-->
我们需要的结果是单射 `injL`{.Agda}，其类型为 `InjL otL P`{.Agda}。
<!--ja-->
必要な結果は単射 `injL`{.Agda} であり、その型は `InjL otL P`{.Agda} である。
<!--/-->

```agda
    open I.Inverse C.otL P fib (λ w mw → OT.up-mem (fib w mw .fst)) public
      using ( fn; graph; at; only; M; inj; injL ) renaming ( SourceMem to Mem )
```

</div>
</details>

<!--en-->
## Comparing the order type with the successor cardinal

The ordinal `otL`{.Agda} and the successor cardinal `δ`{.Agda} are comparable (`ord-tri`{.Agda}): `otL`{.Agda} belongs to `δ`{.Agda}, or they are equal, or `δ`{.Agda} belongs to `otL`{.Agda}. The goal `InjL δ P`{.Agda} is a sheaf existential, so `bind♯`{.Agda} continues under the comparison. We prove one lemma used in two of the cases.

**Lemma** (`result`{.Agda}) There is a coded injection of the successor cardinal `δ`{.Agda} into the power set.
<!--zh-->
## 比较序型与后继基数

序数 `otL`{.Agda} 与后继基数 `δ`{.Agda} 可以比较 (`ord-tri`{.Agda})：`otL`{.Agda} 属于 `δ`{.Agda}，或二者相等，或 `δ`{.Agda} 属于 `otL`{.Agda}。目标 `InjL δ P`{.Agda} 是层化存在量化，所以 `bind♯`{.Agda} 在这一比较之下继续。我们证明一条在两种情形中使用的引理。

**引理** (`result`{.Agda}) 存在后继基数 `δ`{.Agda} 到幂集的编码单射。
<!--ja-->
## 順序型と後続基数の比較

順序数 `otL`{.Agda} と後続基数 `δ`{.Agda} は比較できる (`ord-tri`{.Agda})。`otL`{.Agda} が `δ`{.Agda} に属するか、二つが等しいか、`δ`{.Agda} が `otL`{.Agda} に属するかである。ゴール `InjL δ P`{.Agda} は層化存在量化なので、`bind♯`{.Agda} がこの比較の下で続ける。二つの場合で使う補題を一つ証明する。

**補題** (`result`{.Agda}) 後続基数 `δ`{.Agda} から冪集合への符号化された単射が存在する。
<!--/-->

```agda
  result : InjL δ P
  result = bind♯ (ord-tri (C.otL .fst) ot-ord (δ .fst) ordδ) go
    where
```

<!--en-->
**Construction** (`from-sub`{.Agda}) If every element of `δ`{.Agda} belongs to `otL`{.Agda}, then `δ`{.Agda} injects into `P`{.Agda}. The inclusion of `δ`{.Agda} in `otL`{.Agda} is coded by `inclusion-coded`{.Agda}, and composing it (`injl-trans`{.Agda}) with the inverse injection `Back.injL`{.Agda} gives the injection into `P`{.Agda}.
<!--zh-->
**构造** (`from-sub`{.Agda}) 若 `δ`{.Agda} 的每个元素都属于 `otL`{.Agda}，则 `δ`{.Agda} 单射到 `P`{.Agda}。`δ`{.Agda} 到 `otL`{.Agda} 的包含由 `inclusion-coded`{.Agda} 编码，把它与逆单射 `Back.injL`{.Agda} 复合 (`injl-trans`{.Agda})，就得到到 `P`{.Agda} 的单射。
<!--ja-->
**構成** (`from-sub`{.Agda}) `δ`{.Agda} のすべての要素が `otL`{.Agda} に属するなら、`δ`{.Agda} は `P`{.Agda} へ単射に入る。`δ`{.Agda} の `otL`{.Agda} への包含は `inclusion-coded`{.Agda} で符号化され、これを逆の単射 `Back.injL`{.Agda} と合成する (`injl-trans`{.Agda}) と、`P`{.Agda} への単射が得られる。
<!--/-->

```agda
    from-sub : ((z : V♯) → z ∈ᵗ δ .fst → z ∈ᵗ C.otL .fst)
             → InjL δ P
    from-sub sub =
      injl-trans δ C.otL P (inclusion-coded δ C.otL sub) Back.injL
```

<!--en-->
If `otL`{.Agda} belongs to `δ`{.Agda}, the minimality of the successor cardinal makes `otL`{.Agda} inject into `κ`{.Agda} (`below-succ-injects`{.Agda}). Composing this with `power-into-ot`{.Agda} injects `P`{.Agda}, which is `𝒫 κ`{.Agda}, into `κ`{.Agda}, and `no-inj`{.Agda} refutes it. So this case is impossible, and `⊥₀-rec`{.Agda} proves anything from it.
<!--zh-->
若 `otL`{.Agda} 属于 `δ`{.Agda}，后继基数的极小性使 `otL`{.Agda} 单射到 `κ`{.Agda} 中 (`below-succ-injects`{.Agda})。把它与 `power-into-ot`{.Agda} 复合，就把 `P`{.Agda}，即 `𝒫 κ`{.Agda}，单射到 `κ`{.Agda} 中，而 `no-inj`{.Agda} 反驳了这一点。所以这种情形不可能，`⊥₀-rec`{.Agda} 由它推出任何结论。
<!--ja-->
`otL`{.Agda} が `δ`{.Agda} に属するなら、後続基数の極小性により `otL`{.Agda} は `κ`{.Agda} へ単射に入る (`below-succ-injects`{.Agda})。これを `power-into-ot`{.Agda} と合成すると、`P`{.Agda}、すなわち `𝒫 κ`{.Agda} が `κ`{.Agda} へ単射に入り、`no-inj`{.Agda} がこれを反駁する。したがってこの場合は不可能であり、`⊥₀-rec`{.Agda} が任意の結論を導く。
<!--/-->

```agda
    go : Tri (C.otL .fst) (δ .fst) → InjL δ P
    go (inl ot∈δ)       = ⊥₀-rec (Cantor.no-inj zf κ
      (injl-trans P C.otL κ power-into-ot
        (below-succ-injects κ δ sc C.otL ot-ord ot∈δ)))
```

<!--en-->
If `otL`{.Agda} equals `δ`{.Agda}, then transport along the equation sends each element of `δ`{.Agda} to an element of `otL`{.Agda}, and `from-sub`{.Agda} applies.
<!--zh-->
若 `otL`{.Agda} 等于 `δ`{.Agda}，沿等式搬运，就把 `δ`{.Agda} 的每个元素送成 `otL`{.Agda} 的元素，于是 `from-sub`{.Agda} 适用。
<!--ja-->
`otL`{.Agda} が `δ`{.Agda} に等しいなら、等式に沿った輸送が `δ`{.Agda} の各要素を `otL`{.Agda} の要素に送り、`from-sub`{.Agda} が適用できる。
<!--/-->

```agda
    go (inr (inl e))    =
      from-sub (λ z h → subst (λ w → z ∈ᵗ w) (sym e) h)
```

<!--en-->
If `δ`{.Agda} belongs to `otL`{.Agda}, then the transitivity of the ordinal `otL`{.Agda} (`ot-ord`{.Agda}) puts every element of `δ`{.Agda} in `otL`{.Agda}, and again `from-sub`{.Agda} applies. In both of the last two cases the successor cardinal injects into the power set.
<!--zh-->
若 `δ`{.Agda} 属于 `otL`{.Agda}，则序数 `otL`{.Agda} 的传递性 (`ot-ord`{.Agda}) 把 `δ`{.Agda} 的每个元素放入 `otL`{.Agda}，于是 `from-sub`{.Agda} 再次适用。在后两种情形中，后继基数都单射到幂集。
<!--ja-->
`δ`{.Agda} が `otL`{.Agda} に属するなら、順序数 `otL`{.Agda} の推移性 (`ot-ord`{.Agda}) が `δ`{.Agda} のすべての要素を `otL`{.Agda} に入れ、再び `from-sub`{.Agda} が適用できる。後の二つの場合のどちらでも、後続基数は冪集合へ単射に入る。
<!--/-->

```agda
    go (inr (inr δ∈ot)) =
      from-sub (λ z h → ot-ord .fst h δ∈ot)
```

</div>
</details>

<!--en-->
## The successor cardinal reaches the power set

**Theorem** (`succ-into-power`{.Agda}) For every model `zf`{.Agda} of ZF on the constructible structure, the statement `SuccIntoPower zf`{.Agda} holds: if `δ`{.Agda} is a successor cardinal of `κ`{.Agda} and `pis`{.Agda} is an injection of `𝒫 κ`{.Agda} into `δ`{.Agda}, then `δ`{.Agda} injects into `𝒫 κ`{.Agda}.
<!--zh-->
## 后继基数到达幂集

**定理** (`succ-into-power`{.Agda}) 对可构造结构上 ZF 的每个模型 `zf`{.Agda}，陈述 `SuccIntoPower zf`{.Agda} 成立：若 `δ`{.Agda} 是 `κ`{.Agda} 的后继基数，`pis`{.Agda} 是 `𝒫 κ`{.Agda} 到 `δ`{.Agda} 的单射，则 `δ`{.Agda} 单射到 `𝒫 κ`{.Agda}。
<!--ja-->
## 後続基数は冪集合に届く

**定理** (`succ-into-power`{.Agda}) 構成可能構造の上の ZF の任意のモデル `zf`{.Agda} について、主張 `SuccIntoPower zf`{.Agda} が成り立つ。`δ`{.Agda} が `κ`{.Agda} の後続基数であり、`pis`{.Agda} が `𝒫 κ`{.Agda} から `δ`{.Agda} への単射なら、`δ`{.Agda} は `𝒫 κ`{.Agda} へ単射に入る。
<!--/-->

```agda
succ-into-power : (zf : ModelL.isZFModel) → SuccIntoPower zf
```

<!--en-->
**Proof** The hypothesis `pis`{.Agda} is a sheaf existential and the goal `InjL δ (𝒫 κ)`{.Agda} is itself a sheaf existential, so `bind♯`{.Agda} exposes the graph `G`{.Agda} and its code, and `Build.result`{.Agda} finishes. The conclusion does not select the graph or give a bijection.
<!--zh-->
**证明** 假设 `pis`{.Agda} 是层化存在量化，目标 `InjL δ (𝒫 κ)`{.Agda} 本身也是层化存在量化，所以 `bind♯`{.Agda} 暴露出图 `G`{.Agda} 及其编码，再由 `Build.result`{.Agda} 完成。结论并不选定图，也不给出双射。
<!--ja-->
**証明** 仮定 `pis`{.Agda} は層化存在量化であり、ゴール `InjL δ (𝒫 κ)`{.Agda} 自身も層化存在量化なので、`bind♯`{.Agda} がグラフ `G`{.Agda} とその符号を取り出し、`Build.result`{.Agda} が仕上げる。結論はグラフを選ばず、全単射も与えない。
<!--/-->

```agda
succ-into-power zf κ δ sc pis =
  bind♯ pis (λ { (G , code) → Build.result zf κ δ sc G code })
```

<!--en-->
## Recap

The chapter first proved Cantor's theorem for coded injections inside the constructible universe (`no-inj`{.Agda}), by the diagonal set `D₀`{.Agda} that separation cuts out of `κ`{.Agda}. It then pulled the membership order of the successor cardinal back along a coded injection of the power set (`R`{.Agda}, `≺`{.Agda}). The pulled-back order is well founded by the foundation of the hierarchy (`wf`{.Agda}), transitive (`≺-trans`{.Agda}) and trichotomous (`tri`{.Agda}), so its collapse `otL`{.Agda} is an ordinal (`ot-ord`{.Agda}), into which the power set injects (`power-into-ot`{.Agda}) and from which it is recovered (`Back.injL`{.Agda}). Comparing `otL`{.Agda} with `δ`{.Agda}, the case of `otL`{.Agda} in `δ`{.Agda} contradicts Cantor's theorem, and the other two cases inject `δ`{.Agda} into the power set (`result`{.Agda}, `succ-into-power`{.Agda}). The description principle is consumed by separation for arbitrary formulas, in the diagonal set `D₀`{.Agda} and in the carving of the relation `R`{.Agda}.
<!--zh-->
## 回顾

本章先在可构造宇宙内部证明了编码单射的 Cantor 定理 (`no-inj`{.Agda})，所用的是分离从 `κ`{.Agda} 中截出的对角线集合 `D₀`{.Agda}。随后把后继基数的成员关系序沿幂集的编码单射拉回 (`R`{.Agda}、`≺`{.Agda})。拉回的序由层级的基础公理是良基的 (`wf`{.Agda})，是传递的 (`≺-trans`{.Agda}) 且满足三分律 (`tri`{.Agda})，所以它的塌缩 `otL`{.Agda} 是序数 (`ot-ord`{.Agda})，幂集单射到其中 (`power-into-ot`{.Agda})，并且可以从中恢复 (`Back.injL`{.Agda})。把 `otL`{.Agda} 与 `δ`{.Agda} 比较，`otL`{.Agda} 属于 `δ`{.Agda} 的情形与 Cantor 定理矛盾，另外两种情形把 `δ`{.Agda} 单射到幂集 (`result`{.Agda}、`succ-into-power`{.Agda})。描述原理被对任意公式的分离所用，出现在对角线集合 `D₀`{.Agda} 以及关系 `R`{.Agda} 的雕出中。
<!--ja-->
## まとめ

本章はまず、構成可能宇宙の内部で符号化された単射についての Cantor の定理を証明した (`no-inj`{.Agda})。用いたのは、分出が `κ`{.Agda} から切り出す対角線集合 `D₀`{.Agda} である。次に、後続基数の帰属順序を冪集合の符号化された単射に沿って引き戻した (`R`{.Agda}、`≺`{.Agda})。引き戻した順序は、階層の基礎の公理により整礎であり (`wf`{.Agda})、推移的 (`≺-trans`{.Agda}) で、三分律を満たす (`tri`{.Agda})。したがってその崩壊 `otL`{.Agda} は順序数であり (`ot-ord`{.Agda})、冪集合はそこへ単射に入り (`power-into-ot`{.Agda})、そこから回復される (`Back.injL`{.Agda})。`otL`{.Agda} と `δ`{.Agda} を比較すると、`otL`{.Agda} が `δ`{.Agda} に属する場合は Cantor の定理に反し、残る二つの場合は `δ`{.Agda} を冪集合へ単射に入れる (`result`{.Agda}、`succ-into-power`{.Agda})。記述原理は任意の論理式に対する分出に使われ、対角線集合 `D₀`{.Agda} と関係 `R`{.Agda} の切り出しに現れる。
<!--/-->
