```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Comparing names inside the model
<!--zh-->
# 在模型内比较名字
<!--ja-->
# モデルの内部で名前を比較する
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
A definable subset of a constructible set `A`{.Agda} has many names, and the canonical choice takes the least of them in a well-order. A name consists of an arity `k`{.Agda}, a parameter-free formula with `suc k`{.Agda} variables and `k`{.Agda} parameters from `A`{.Agda}. Its denotation is the subset of `A`{.Agda} that the formula defines when the first variable ranges over `A`{.Agda} and the other variables are replaced by the parameters. For this choice to be available inside the constructible universe, the names and their order must be described by formulas that the universe itself evaluates. This chapter writes these formulas and proves their readings. We recognise the formula and the arity of a name in the model, read the values of the satisfaction graph, describe the denotation of a name (`NameAt`{.Agda}), compare two names lexicographically, express that a name is least among the names with the same denotation (`LeastNameAt`{.Agda}) and compare two least names (`StepAt`{.Agda}). Finally we prove that the comparison formula expresses exactly the order of names defined outside the model. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
可构造集合 `A`{.Agda} 的一个可定义子集有许多名字，典范的选择取其中在良序下最小的一个。名字由元数 `k`{.Agda}、含 `suc k`{.Agda} 个变元的无参公式，以及来自 `A`{.Agda} 的 `k`{.Agda} 个参数组成。它的指称是公式在 `A`{.Agda} 中定义的子集：第一个变元在 `A`{.Agda} 中取值，其余变元代入这些参数。为了在可构造宇宙内部使用这一选择，必须用宇宙自己能够求值的公式来描述名字及其次序。本章写出这些公式并证明它们的读法。我们先在模型中识别名字的公式与元数，读出满足关系图的取值，再描述名字的指称 (`NameAt`{.Agda})，按字典序比较两个名字，表达某个名字在指称相同的名字中最小 (`LeastNameAt`{.Agda})，并比较两个最小名字 (`StepAt`{.Agda})。最后证明比较公式恰好表达模型之外定义的名字次序。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
構成可能集合 `A`{.Agda} の定義可能部分集合には多くの名前があり、正準な選択はそのうち整列順序で最小のものをとる。名前は、アリティ `k`{.Agda}、変数を `suc k`{.Agda} 個もつ無パラメータ論理式、そして `A`{.Agda} の `k`{.Agda} 個のパラメータからなる。その表示は、論理式が `A`{.Agda} の中で定める部分集合であり、第一の変数は `A`{.Agda} の上を動き、残りの変数にはパラメータが代入される。この選択を構成可能宇宙の内部で使えるようにするには、名前とその順序を、宇宙自身が評価できる論理式で記述しなければならない。本章はそれらの論理式を書き下し、その読解を証明する。まずモデルの中で名前の論理式とアリティを認識し、充足関係グラフの値を読み出し、続いて名前の表示を記述し (`NameAt`{.Agda})、二つの名前を辞書式に比較し、ある名前が同じ表示をもつ名前の中で最小であることを表し (`LeastNameAt`{.Agda})、二つの最小の名前を比較する (`StepAt`{.Agda})。最後に、比較の論理式がモデルの外で定義された名前の順序をちょうど表すことを証明する。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.NameComparison {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; recΩ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
import FOL.Absoluteness
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapFo-comp; embed )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; recPath )
open import V.Presentation {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ⟪_⟫; ⟪_⟫↪; ↪-inj; member )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ∅; ∅-empty; #_; ω; sucV )
open import V.Coding {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( pr; pr-inj; #mono; #-inj′; module VCode )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; isL; isL-trans; Lset )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ∈#-elim; #∈#-elim )
open import L.Axioms.Basic {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ∅ʟ; extensionalL )
open import L.Axioms.Infinity {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ωʟ )
open import L.Coding.Environment {ℓ} Ω♯⁺r using ( env; lookup-spec )
open import L.Coding.Model {ℓ} Ω♯⁺r using
  ( prAtL; prAtL-adequate; appAt; appAt-adequate; domAt; domAt-in; domAt-out
  ; domAt-intro; envOverAt )
open import L.Coding.Expressions {ℓ} Ω♯⁺r using ( extAt; extAt-in-both; numL; sucAtL; sucAtL-adequate; consAtL; sh2; sh3; sh4; sh5; sh6 )
open import L.Coding.Satisfaction {ℓ} Ω♯⁺r using ( Sat )
open import L.Coding.SatisfactionTable {ℓ} Ω♯⁺r
  using ( slot; satTable; total; inSlot; entry-in )
open import L.Coding.SlotClosure {ℓ} Ω♯⁺r using ( slotClosed )
open import L.Coding.SatisfactionBridge {ℓ} Ω♯⁺r using ( asConst )
open import L.Coding.CodeSet {ℓ} Ω♯⁺r
  using ( keyS; AllCodes; AllCodes-out; key∈AllCodes )
open import L.Coding.UniformSatisfaction {ℓ} Ω♯⁺r using ( keyBridge )
open import L.Coding.SatisfactionGraph {ℓ} Ω♯⁺r using
  ( satGraphAt; GraphWitAt; graphAt-in; graphAt-out
  ; Bi; Ti; Ci; Ei; NN; ev; numν; numTags )
open import L.Coding.EnvironmentTower {ℓ} Ω♯⁺r using ( towerAt; module Tower; module TowerHolds )
open import L.Coding.Quantification {ℓ} Ω♯⁺r using ( f0; f1; f2; f3; f4; f5; f6; f7; f8; f9 )
open import L.Coding.CodeDomain {ℓ} Ω♯⁺r using ( Tags )
open import L.Coding.PinnedRecursion {ℓ} Ω♯⁺r using ( module SatSoundC; module SlotHolds )
open import L.Choice.CanonicalNames {ℓ} Ω♯⁺r using ( module Naming; limitCode )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯⁺r using ( Limit; limitOrder )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯ )
```

<!--en-->
## Reading formulas in the constructible universe

The formulas of this chapter have the constructible sets as their constants and as the range of their quantifiers. The carrier `S`{.Agda} of the constructible universe consists of sets together with a proof that they are constructible, and `_∈ˢ_`{.Agda} is its membership relation. A fact about these sets is a fact about the ambient hierarchy, so we also use `x ∈ᵗ y`{.Agda}, the underlying type of the membership proposition.
<!--zh-->
## 在可构造宇宙中读公式

本章的公式以可构造集合为常元，也以可构造集合为量词的取值范围。可构造宇宙的载体 `S`{.Agda} 由集合及其可构造性的证明组成，`_∈ˢ_`{.Agda} 是它的成员关系。关于这些集合的事实是外围[层级]{.term-ref #hierarchy}中的事实，所以我们也使用 `x ∈ᵗ y`{.Agda}，即成员关系命题的底层类型。
<!--ja-->
## 構成可能宇宙で論理式を読む

本章の論理式は、構成可能集合を定数とし、量化子の動く範囲とする。構成可能宇宙の台 `S`{.Agda} は、集合とその構成可能性の証明の対からなり、`_∈ˢ_`{.Agda} はその帰属関係である。これらの集合についての事実は外側の階層の事実なので、帰属命題の基礎型 `x ∈ᵗ y`{.Agda} も用いる。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Environments and arities are indexed by natural numbers and finite indices. We use the order on `ℕ`{.Agda}, the conversions between `Fin k`{.Agda} and `ℕ`{.Agda}, and `constSubstCommSlice`{.Agda}, which says that transporting an argument along an equation of indices does not change the value of a function whose codomain does not depend on the index.
<!--zh-->
环境与元数由自然数和有限下标索引。我们用到 `ℕ`{.Agda} 上的序、`Fin k`{.Agda} 与 `ℕ`{.Agda} 之间的转换，以及 `constSubstCommSlice`{.Agda}：它说沿下标的等式传输一个参数，不改变值域不依赖下标的函数的取值。
<!--ja-->
環境とアリティは自然数と有限の添字で添字づけられる。ここでは `ℕ`{.Agda} の順序、`Fin k`{.Agda} と `ℕ`{.Agda} の間の変換、そして `constSubstCommSlice`{.Agda} を用いる。後者は、添字の等式に沿って引数を輸送しても、値域が添字に依存しない関数の値は変わらないことを述べる。
<!--/-->

```agda
open import Cubical.Data.Nat.Order
  using ( _<_; zero-≤; suc-≤-suc; pred-≤-pred; ¬-<-zero; <-trans )
open import Cubical.Data.FinData.Properties using ( toℕ<n; fromℕ'; toFromId' )
open import Cubical.Foundations.Transport using ( constSubstCommSlice )
```

<!--en-->
Satisfaction in the constructible universe is the satisfaction relation of the ambient structure `𝒮ᵥ`{.Agda} restricted to the transitive class `isL`{.Agda}, so that a constant denotes the constructible set that names it. We write it `_⊨_`{.Agda}. For `γ : Vec S n`{.Agda}, the type `⟨ γ ⊨ F ⟩♯`{.Agda} is the evidence that the formula `F`{.Agda} holds in the constructible universe under the environment `γ`{.Agda}. Every formula of this chapter is read this way.
<!--zh-->
可构造宇宙中的满足关系，是外围结构 `𝒮ᵥ`{.Agda} 的满足关系限制到传递类 `isL`{.Agda} 上的结果，所以常元指称命名它的那个可构造集合。我们把它写作 `_⊨_`{.Agda}。对 `γ : Vec S n`{.Agda}，类型 `⟨ γ ⊨ F ⟩♯`{.Agda} 是公式 `F`{.Agda} 在环境 `γ`{.Agda} 下于可构造宇宙中成立的证据。本章的每条公式都这样读。
<!--ja-->
構成可能宇宙での充足関係は、外側の構造 `𝒮ᵥ`{.Agda} の充足関係を推移的クラス `isL`{.Agda} に制限したものであり、定数はそれを名指す構成可能集合を表示する。これを `_⊨_`{.Agda} と書く。`γ : Vec S n`{.Agda} に対し、型 `⟨ γ ⊨ F ⟩♯`{.Agda} は、論理式 `F`{.Agda} が環境 `γ`{.Agda} のもとで構成可能宇宙において成り立つことの証拠である。本章のすべての論理式をこのように読む。
<!--/-->

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

<!--en-->
## Parameter-free formulas over the empty alphabet

A name contains a formula without parameters. Outside the model such a formula has the empty type `⊥*`{.Agda} as its constant domain. Inside the model the set `AllCodes ∅ʟ`{.Agda} collects the keys of the formulas whose constants are the members of the empty set `∅`{.Agda}, that is, of the formulas over the alphabet `⟪ ∅ ⟫`{.Agda}. To recognise the formula of a name by its key, we identify these two ways of having no constants and compare the codes they produce.

The first fact is that the empty alphabet has no symbols: a symbol `m`{.Agda} would put the set `⟪ ∅ ⟫↪ m`{.Agda} into `∅`{.Agda}, against `∅-empty`{.Agda}.
<!--zh-->
## 空字母表上的无参公式

名字含有一条无参公式。在模型之外，这样的公式以空类型 `⊥*`{.Agda} 为常元域。在模型之内，集合 `AllCodes ∅ʟ`{.Agda} 收集的是这样一些公式的键：其常元是空集 `∅`{.Agda} 的成员，也就是字母表 `⟪ ∅ ⟫`{.Agda} 上的公式。要通过键识别名字的公式，就要把这两种「没有常元」的说法等同起来，并比较它们产生的码。

第一个事实是空字母表没有符号：若有符号 `m`{.Agda}，则集合 `⟪ ∅ ⟫↪ m`{.Agda} 属于 `∅`{.Agda}，与 `∅-empty`{.Agda} 矛盾。
<!--ja-->
## 空のアルファベット上の無パラメータ論理式

名前は無パラメータ論理式を含む。モデルの外では、そのような論理式は空型 `⊥*`{.Agda} を定数域とする。モデルの内では、集合 `AllCodes ∅ʟ`{.Agda} が、空集合 `∅`{.Agda} の要素を定数とする論理式、すなわちアルファベット `⟪ ∅ ⟫`{.Agda} 上の論理式の鍵を集める。鍵から名前の論理式を認識するには、「定数をもたない」というこの二通りの言い方を同一視し、それらが生む符号を比較する。

第一の事実は、空のアルファベットには記号がないことである。記号 `m`{.Agda} があれば、集合 `⟪ ∅ ⟫↪ m`{.Agda} が `∅`{.Agda} に属することになり、`∅-empty`{.Agda} に反する。
<!--/-->

```agda
private
  noAlpha : ⟪ ∅ ⟫ → ⊥₀
  noAlpha m = ∅-empty (⟪ ∅ ⟫↪ m) (member ∅ m)
```

<!--en-->
Formulas over this alphabet with `n`{.Agda} variables are written `Fo∅ n`{.Agda}. Their lack of constants comes from the type of their constant symbols, not from a predicate on formulas.
<!--zh-->
这个字母表上含 `n`{.Agda} 个变元的公式记作 `Fo∅ n`{.Agda}。它们没有常元，是由常元符号的类型保证的，而不是公式上的某个谓词。
<!--ja-->
このアルファベット上で変数を `n`{.Agda} 個もつ論理式を `Fo∅ n`{.Agda} と書く。定数をもたないことは、論理式に課す述語ではなく、定数記号の型から従う。
<!--/-->

```agda
  Fo∅ : ℕ → Type ℓ
  Fo∅ = Formula ⟪ ∅ ⟫
```

<!--en-->
Since the alphabet is empty, every function out of it exists. The map `ε`{.Agda} sends it to the constant domain `⊥*`{.Agda} of the meta-level names, by eliminating the impossible symbol.
<!--zh-->
字母表为空，所以以它为定义域的函数都存在。映射 `ε`{.Agda} 把它送到元层名字的常元域 `⊥*`{.Agda}，做法是消去这个不可能存在的符号。
<!--ja-->
アルファベットが空なので、そこからの関数はすべて存在する。写像 `ε`{.Agda} は、起こりえない記号を除去することで、それをメタレベルの名前の定数域 `⊥*`{.Agda} へ送る。
<!--/-->

```agda
  ε : ⟪ ∅ ⟫ → ⊥* {ℓ}
  ε m = ⊥₀-rec (noAlpha m)
```

<!--en-->
**Lemma** (`sameCode`{.Agda}) For `ψ : Fo∅ n`{.Agda}, reading `ψ`{.Agda} directly into the hierarchy through `⟪ ∅ ⟫↪`{.Agda} gives the same formula as first relabelling it by `ε`{.Agda} and then embedding it. The two relabellings differ only by functions out of an empty set, which are equal by function extensionality, and the composition law `mapFo-comp`{.Agda} merges the two steps.
<!--zh-->
**引理** (`sameCode`{.Agda}) 对 `ψ : Fo∅ n`{.Agda}，经 `⟪ ∅ ⟫↪`{.Agda} 把 `ψ`{.Agda} 直接读入[层级]{.term-ref #hierarchy}，得到的公式与先用 `ε`{.Agda} 常元改名、再嵌入所得的公式相同。两种常元改名只相差以空集为定义域的函数，由函数外延性它们相等，复合律 `mapFo-comp`{.Agda} 再把两步合成一步。
<!--ja-->
**補題** (`sameCode`{.Agda}) `ψ : Fo∅ n`{.Agda} について、`⟪ ∅ ⟫↪`{.Agda} を通して `ψ`{.Agda} を直接階層へ読み込んだ論理式は、先に `ε`{.Agda} で定数の改名をしてから埋め込んだ論理式と一致する。二つの定数の改名の違いは空集合を定義域とする関数の違いだけであり、関数外延性によりそれらは等しい。合成則 `mapFo-comp`{.Agda} が二つの段階を一つにまとめる。
<!--/-->

```agda
  sameCode : ∀ {n} (ψ : Fo∅ n) → mapFo ⟪ ∅ ⟫↪ ψ ≡ embed (mapFo ε ψ)
  sameCode ψ = cong (λ f → mapFo f ψ) (funExt (λ m → ⊥₀-rec (noAlpha m)))
             ∙ sym (mapFo-comp ε ⊥*-rec ψ)
```

<!--en-->
**Lemma** (`sameCode'`{.Agda}) The converse comparison starts from a meta-level formula `χ : Formula (⊥* {ℓ}) n`{.Agda}. Embedding it into the empty alphabet and then relabelling by `⟪ ∅ ⟫↪`{.Agda} gives the same formula as embedding it directly into the hierarchy. By `mapFo-comp`{.Agda} the first route is a single relabelling out of `⊥*`{.Agda}, and any two relabellings out of `⊥*`{.Agda} agree.
<!--zh-->
**引理** (`sameCode'`{.Agda}) 反方向的比较从元层公式 `χ : Formula (⊥* {ℓ}) n`{.Agda} 出发。先把它嵌入空字母表、再用 `⟪ ∅ ⟫↪`{.Agda} 常元改名，所得的公式与直接把它嵌入[层级]{.term-ref #hierarchy}所得的相同。由 `mapFo-comp`{.Agda}，第一条路径是一次以 `⊥*`{.Agda} 为定义域的常元改名，而以 `⊥*`{.Agda} 为定义域的任意两个常元改名都相等。
<!--ja-->
**補題** (`sameCode'`{.Agda}) 逆向きの比較は、メタレベルの論理式 `χ : Formula (⊥* {ℓ}) n`{.Agda} から始まる。それを空のアルファベットへ埋め込んでから `⟪ ∅ ⟫↪`{.Agda} で定数の改名をした論理式は、直接階層へ埋め込んだ論理式と一致する。`mapFo-comp`{.Agda} により、第一の経路は `⊥*`{.Agda} を定義域とする一回の定数の改名であり、`⊥*`{.Agda} を定義域とする二つの定数の改名はつねに等しい。
<!--/-->

```agda
  sameCode' : ∀ {n} (χ : Formula (⊥* {ℓ}) n)
            → mapFo ⟪ ∅ ⟫↪ (embed χ) ≡ embed χ
  sameCode' χ = mapFo-comp ⊥*-rec ⟪ ∅ ⟫↪ χ
              ∙ cong (λ f → mapFo f χ) (funExt (λ b → ⊥*-rec b))
```

<!--en-->
**Lemma** (`codeShift`{.Agda}) The arity is part of the type of a formula, so an equation `e : i ≡ j`{.Agda} moves `ψ : Fo∅ i`{.Agda} to `subst Fo∅ e ψ`{.Agda}. The code of the formula must not change under this move. The code lies in the fixed type `V♯`{.Agda}, which does not depend on the arity, so `constSubstCommSlice`{.Agda} says exactly that transport leaves it unchanged.
<!--zh-->
**引理** (`codeShift`{.Agda}) 元数是公式类型的一部分，所以等式 `e : i ≡ j`{.Agda} 把 `ψ : Fo∅ i`{.Agda} 移到 `subst Fo∅ e ψ`{.Agda}。公式的码不应因这一移动而改变。码在固定的类型 `V♯`{.Agda} 中，它不依赖元数，所以 `constSubstCommSlice`{.Agda} 恰好说明传输不改变它。
<!--ja-->
**補題** (`codeShift`{.Agda}) アリティは論理式の型の一部なので、等式 `e : i ≡ j`{.Agda} は `ψ : Fo∅ i`{.Agda} を `subst Fo∅ e ψ`{.Agda} へ移す。論理式の符号はこの移動で変わってはならない。符号は固定された型 `V♯`{.Agda} に属し、アリティに依存しないので、`constSubstCommSlice`{.Agda} は輸送が符号を変えないことをちょうど述べている。
<!--/-->

```agda
  codeShift : {i j : ℕ} (e : i ≡ j) (ψ : Fo∅ i)
            → VCode.⌜ mapFo ⟪ ∅ ⟫↪ (subst Fo∅ e ψ) ⌝
            ≡ VCode.⌜ mapFo ⟪ ∅ ⟫↪ ψ ⌝
  codeShift e ψ = sym (constSubstCommSlice
    Fo∅ V♯ (λ _ u → VCode.⌜ mapFo ⟪ ∅ ⟫↪ u ⌝) e ψ)
```

<!--en-->
**Lemma** (`freeCode-in`{.Agda}) The key of every parameter-free formula `χ`{.Agda} with `k`{.Agda} variables lies in `AllCodes ∅ʟ`{.Agda}. The set contains the key of the embedded formula by `key∈AllCodes`{.Agda}, and `sameCode'`{.Agda} identifies the code of that formula with `limitCode χ`{.Agda}. The key pairs the numeral `# k`{.Agda} with this code.
<!--zh-->
**引理** (`freeCode-in`{.Agda}) 每条含 `k`{.Agda} 个变元的无参公式 `χ`{.Agda} 的键都属于 `AllCodes ∅ʟ`{.Agda}。该集合依 `key∈AllCodes`{.Agda} 含有嵌入后公式的键，而 `sameCode'`{.Agda} 把这条公式的码等同于 `limitCode χ`{.Agda}。键把数码 `# k`{.Agda} 与这个码配成对。
<!--ja-->
**補題** (`freeCode-in`{.Agda}) 変数を `k`{.Agda} 個もつ無パラメータ論理式 `χ`{.Agda} の鍵は、すべて `AllCodes ∅ʟ`{.Agda} に属する。この集合は `key∈AllCodes`{.Agda} により埋め込まれた論理式の鍵を含み、`sameCode'`{.Agda} がその論理式の符号を `limitCode χ`{.Agda} と同一視する。鍵は数項 `# k`{.Agda} とこの符号の対である。
<!--/-->

```agda
freeCode-in : (k : ℕ) (χ : Formula (⊥* {ℓ}) k)
            → pr (# k) ((limitCode χ) .fst) ∈ᵗ (AllCodes ∅ʟ) .fst
freeCode-in k χ =
  subst (λ u → pr (# k) VCode.⌜ u ⌝ ∈ᵗ (AllCodes ∅ʟ) .fst) (sameCode' χ)
    (key∈AllCodes ∅ʟ (embed χ))
```

<!--en-->
**Lemma** (`freeCode-out`{.Agda}) Conversely, if the key `pr (# k) c`{.Agda} lies in `AllCodes ∅ʟ`{.Agda}, then `c`{.Agda} is the code of some parameter-free formula `χ`{.Agda} with `k`{.Agda} variables. The conclusion is a sheaf existential, because the decoding `AllCodes-out`{.Agda} of a member of the code set is one.
<!--zh-->
**引理** (`freeCode-out`{.Agda}) 反过来，若键 `pr (# k) c`{.Agda} 属于 `AllCodes ∅ʟ`{.Agda}，则 `c`{.Agda} 是某条含 `k`{.Agda} 个变元的无参公式 `χ`{.Agda} 的码。结论是层化存在量化，因为码集成员的解码 `AllCodes-out`{.Agda} 本身就是层化存在量化。
<!--ja-->
**補題** (`freeCode-out`{.Agda}) 逆に、鍵 `pr (# k) c`{.Agda} が `AllCodes ∅ʟ`{.Agda} に属するなら、`c`{.Agda} は変数を `k`{.Agda} 個もつある無パラメータ論理式 `χ`{.Agda} の符号である。結論は層化存在量化である。符号集合の要素の復号 `AllCodes-out`{.Agda} 自体がそうだからである。
<!--/-->

```agda
freeCode-out : (k : ℕ) (c : V♯) → pr (# k) c ∈ᵗ (AllCodes ∅ʟ) .fst
             → ∥ Σ[ χ ∶ Formula (⊥* {ℓ}) k ] (c ≡ (limitCode χ) .fst) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The decoding `AllCodes-out`{.Agda} takes an element of `S`{.Agda}, a set together with a proof of constructibility. The key is a member of the constructible set `AllCodes ∅ʟ`{.Agda}, hence constructible by transitivity of `isL`{.Agda}, which gives the missing proof `cL`{.Agda}. The decoded payload is then transformed by `map♯`{.Agda} with a function `read`{.Agda}, so the result stays under the sheaf existential.
<!--zh-->
**证明** 解码 `AllCodes-out`{.Agda} 的参数是 `S`{.Agda} 的元素，即集合连同可构造性的证明。键是可构造集合 `AllCodes ∅ʟ`{.Agda} 的成员，由 `isL`{.Agda} 的传递性它是可构造的，这给出缺少的证明 `cL`{.Agda}。解码得到的内容再由 `map♯`{.Agda} 用函数 `read`{.Agda} 变换，所以结果仍在层化存在量化之下。
<!--ja-->
**証明** 復号 `AllCodes-out`{.Agda} は `S`{.Agda} の要素、すなわち集合とその構成可能性の証明の対を引数にとる。鍵は構成可能集合 `AllCodes ∅ʟ`{.Agda} の要素であり、`isL`{.Agda} の推移性により構成可能なので、足りない証明 `cL`{.Agda} が得られる。復号された内容は `map♯`{.Agda} によって関数 `read`{.Agda} で変換されるので、結果は層化存在量化の下にとどまる。
<!--/-->

```agda
freeCode-out k c h = map♯ read (AllCodes-out ∅ʟ (pr (# k) c , cL) h)
  where
  cL : ⟨ isL (pr (# k) c) ⟩
  cL = isL-trans h (AllCodes ∅ʟ .snd)
```

<!--en-->
The function `read`{.Agda} receives the arity `n`{.Agda}, a formula `ψ : Fo∅ n`{.Agda} and an equation `q`{.Agda} saying that the key `pr (# k) c`{.Agda} is the key of `ψ`{.Agda}. It returns the formula obtained from `ψ`{.Agda} by moving to arity `k`{.Agda} and relabelling with `ε`{.Agda}, together with the equation between `c`{.Agda} and its code, which is the second component of `q`{.Agda} followed by `step`{.Agda}.
<!--zh-->
函数 `read`{.Agda} 接收元数 `n`{.Agda}、公式 `ψ : Fo∅ n`{.Agda}，以及说明键 `pr (# k) c`{.Agda} 是 `ψ`{.Agda} 的键的等式 `q`{.Agda}。它返回的公式由 `ψ`{.Agda} 移到元数 `k`{.Agda} 并用 `ε`{.Agda} 常元改名得到，同时返回 `c`{.Agda} 与其码之间的等式，即 `q`{.Agda} 的第二分量接上 `step`{.Agda}。
<!--ja-->
関数 `read`{.Agda} は、アリティ `n`{.Agda}、論理式 `ψ : Fo∅ n`{.Agda}、そして鍵 `pr (# k) c`{.Agda} が `ψ`{.Agda} の鍵であることを述べる等式 `q`{.Agda} を受け取る。`ψ`{.Agda} をアリティ `k`{.Agda} へ移し `ε`{.Agda} で定数の改名をして得た論理式と、`c`{.Agda} とその符号の間の等式を返す。後者は `q`{.Agda} の第二成分に `step`{.Agda} を接続したものである。
<!--/-->

```agda
  read : Σ[ n ∶ ℕ ] Σ[ ψ ∶ Fo∅ n ] (pr (# k) c ≡ (keyS ∅ʟ ψ) .fst)
       → Σ[ χ ∶ Formula (⊥* {ℓ}) k ] (c ≡ (limitCode χ) .fst)
  read (n , (ψ , q)) = mapFo ε ψ' , (pr-inj q .snd ∙ step)
    where
```

<!--en-->
The equation `q`{.Agda} has two components, by injectivity of the pair. The first, `# k ≡ # n`{.Agda}, gives the equation `e : n ≡ k`{.Agda} by injectivity of numerals, and along `e`{.Agda} we move `ψ`{.Agda} to `ψ'`{.Agda}.
<!--zh-->
由有序对的单射性，等式 `q`{.Agda} 有两个分量。第一个是 `# k ≡ # n`{.Agda}，由数码的单射性得到等式 `e : n ≡ k`{.Agda}，我们沿 `e`{.Agda} 把 `ψ`{.Agda} 移到 `ψ'`{.Agda}。
<!--ja-->
対の単射性により、等式 `q`{.Agda} は二つの成分をもつ。第一の `# k ≡ # n`{.Agda} から、数項の単射性により等式 `e : n ≡ k`{.Agda} が得られ、`e`{.Agda} に沿って `ψ`{.Agda} を `ψ'`{.Agda} へ移す。
<!--/-->

```agda
    e : n ≡ k
    e = sym (#-inj′ (pr-inj q .fst))
    ψ' : Fo∅ k
    ψ' = subst Fo∅ e ψ
```

<!--en-->
The second component says that `c`{.Agda} is the code of `ψ`{.Agda}. By `codeShift`{.Agda} this is the code of the moved formula `ψ'`{.Agda}, and by `sameCode`{.Agda} that is the code of `embed (mapFo ε ψ')`{.Agda}, which is the equation `step`{.Agda}.
<!--zh-->
第二分量说 `c`{.Agda} 是 `ψ`{.Agda} 的码。由 `codeShift`{.Agda}，它也是移动后的公式 `ψ'`{.Agda} 的码；由 `sameCode`{.Agda}，后者又是 `embed (mapFo ε ψ')`{.Agda} 的码，这就是等式 `step`{.Agda}。
<!--ja-->
第二成分は `c`{.Agda} が `ψ`{.Agda} の符号であることを述べる。`codeShift`{.Agda} により、これは移動後の論理式 `ψ'`{.Agda} の符号でもあり、`sameCode`{.Agda} により、それはさらに `embed (mapFo ε ψ')`{.Agda} の符号である。これが等式 `step`{.Agda} である。
<!--/-->

```agda
    step : VCode.⌜ mapFo ⟪ ∅ ⟫↪ ψ ⌝ ≡ VCode.⌜ embed (mapFo ε ψ') ⌝
    step = sym (codeShift e ψ) ∙ cong VCode.⌜_⌝ (sameCode ψ')
```

<!--en-->
## Recognising the formula of a name

Inside the model a name is given by three entries of an environment: an arity `a`{.Agda}, the code `s`{.Agda} of a parameter-free formula and a parameter environment `e`{.Agda}. First we say that `s`{.Agda} is the code of a parameter-free formula with the right number of variables. The set `AllCodes ∅ʟ`{.Agda}, held at a position `C₀`{.Agda}, stores each such formula under the key that pairs the numeral of its number of variables with its code. A name with `k`{.Agda} parameters has `suc k`{.Agda} variables, one more for the candidate element, so the key to look for is the pair of the successor of `a`{.Agda} with `s`{.Agda}.

**Definition** (`FreeAt`{.Agda}) The formula `FreeAt C₀ s a`{.Agda} binds the successor of `a`{.Agda}, then binds the pair of this successor with `s`{.Agda}, and asks that the pair belong to `C₀`{.Agda}. Each binder moves the outer positions inward: under the first, `a`{.Agda} becomes `suc a`{.Agda}, and under the two binders the positions of `s`{.Agda} and `C₀`{.Agda} are shifted by `sh2`{.Agda}.
<!--zh-->
## 识别名字的公式

在模型之内，名字由环境的三个位置给出：元数 `a`{.Agda}、无参公式的码 `s`{.Agda} 与参数环境 `e`{.Agda}。我们先说 `s`{.Agda} 是变元个数正确的无参公式的码。集合 `AllCodes ∅ʟ`{.Agda} 放在位置 `C₀`{.Agda}，它把每条这样的公式存在一个键之下，键把变元个数的数码与公式的码配成对。有 `k`{.Agda} 个参数的名字含 `suc k`{.Agda} 个变元，多出的一个留给候选元素，所以要找的键是 `a`{.Agda} 的后继与 `s`{.Agda} 的对。

**定义** (`FreeAt`{.Agda}) 公式 `FreeAt C₀ s a`{.Agda} 先约束 `a`{.Agda} 的后继，再约束这个后继与 `s`{.Agda} 的对，并要求这个对属于 `C₀`{.Agda}。每个约束子都把外层的位置向内推移：在第一个之下 `a`{.Agda} 变成 `suc a`{.Agda}，在两个约束子之下 `s`{.Agda} 与 `C₀`{.Agda} 的位置要用 `sh2`{.Agda} 位移。
<!--ja-->
## 名前の論理式を認識する

モデルの内部では、名前は環境の三つの位置で与えられる。アリティ `a`{.Agda}、無パラメータ論理式の符号 `s`{.Agda}、パラメータ環境 `e`{.Agda} である。まず `s`{.Agda} が、変数の個数が正しい無パラメータ論理式の符号であることを述べる。位置 `C₀`{.Agda} に置かれた集合 `AllCodes ∅ʟ`{.Agda} は、そのような論理式を、変数の個数の数項とその符号の対である鍵のもとに格納する。パラメータが `k`{.Agda} 個の名前は変数を `suc k`{.Agda} 個もち、一つは候補の要素のために余分にあるので、探す鍵は `a`{.Agda} の後者と `s`{.Agda} の対である。

**定義** (`FreeAt`{.Agda}) 論理式 `FreeAt C₀ s a`{.Agda} は、まず `a`{.Agda} の後者を束縛し、次にこの後者と `s`{.Agda} の対を束縛して、その対が `C₀`{.Agda} に属することを要求する。各束縛子は外側の位置を内側へずらす。第一の束縛子の下では `a`{.Agda} は `suc a`{.Agda} になり、二つの束縛子の下では `s`{.Agda} と `C₀`{.Agda} の位置を `sh2`{.Agda} でずらす。
<!--/-->

```agda
FreeAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
FreeAt C₀ s a =
  ∃̇ ( sucAtL (suc a) zero
    ∧̇ ∃̇ ( prAtL zero (suc zero) (sh2 s)
         ∧̇ (var zero ∈̇ var (sh2 C₀)) ) )
```

<!--en-->
Both readings of `FreeAt`{.Agda} work in an arbitrary environment `γ`{.Agda}. The hypothesis `qa`{.Agda} says that the entry at `a`{.Agda} is the numeral `# k`{.Agda}. It is a hypothesis of the reading, not a clause of the formula.
<!--zh-->
`FreeAt`{.Agda} 的两个读法都在任意环境 `γ`{.Agda} 中进行。假设 `qa`{.Agda} 说 `a`{.Agda} 处的条目是数码 `# k`{.Agda}。它是读法的假设，而不是公式的子句。
<!--ja-->
`FreeAt`{.Agda} の二つの読解は、任意の環境 `γ`{.Agda} で行う。仮定 `qa`{.Agda} は、`a`{.Agda} の項目が数項 `# k`{.Agda} であることを述べる。これは読解の仮定であり、論理式の節ではない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (C₀ s a : Fin n) (γ : Vec S n) (k : ℕ)
         (qa : (lookup a γ) .fst ≡ # k) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`FreeAt-in`{.Agda}) Suppose the key `pr (# (suc k)) ((lookup s γ) .fst)`{.Agda} belongs to the set at `C₀`{.Agda}. Then `FreeAt C₀ s a`{.Agda} holds. The two existential quantifiers of the formula are witnessed by the numeral `# (suc k)`{.Agda} and by this key, and we check the two clauses for these witnesses.
<!--zh-->
**引理** (`FreeAt-in`{.Agda}) 设键 `pr (# (suc k)) ((lookup s γ) .fst)`{.Agda} 属于 `C₀`{.Agda} 处的集合，则 `FreeAt C₀ s a`{.Agda} 成立。公式的两个存在量词分别由数码 `# (suc k)`{.Agda} 和这个键见证，我们对这两个见证验证两条子句。
<!--ja-->
**補題** (`FreeAt-in`{.Agda}) 鍵 `pr (# (suc k)) ((lookup s γ) .fst)`{.Agda} が `C₀`{.Agda} の集合に属するとする。このとき `FreeAt C₀ s a`{.Agda} が成り立つ。論理式の二つの存在量化子は、数項 `# (suc k)`{.Agda} とこの鍵で証される。この二つの証人について二つの節を確かめる。
<!--/-->

```agda
  FreeAt-in : pr (# (suc k)) ((lookup s γ) .fst) ∈ᵗ (lookup C₀ γ) .fst
            → ⟨ γ ⊨ FreeAt C₀ s a ⟩♯
```

<!--en-->
**Proof** The existential quantifiers of the formula are sheaf existentials, so the witnesses are introduced with `∣_∣♯`{.Agda}.
<!--zh-->
**证明** 公式的存在量词是层化存在量化，所以见证用 `∣_∣♯`{.Agda} 引入。
<!--ja-->
**証明** 論理式の存在量化子は層化存在量化なので、証人は `∣_∣♯`{.Agda} で導入する。
<!--/-->

```agda
  FreeAt-in h = ∣ numAt , ( hsuc , ∣ keyAt , ( hpr , h ) ∣♯ ) ∣♯
    where
```

<!--en-->
An existential witness is an element of `S`{.Agda}, a set with a proof of constructibility. Every numeral is constructible by `numL`{.Agda}, which gives `numAt`{.Agda}. The key `keyAt`{.Agda} is a member of the constructible set at `C₀`{.Agda}, hence constructible by transitivity of `isL`{.Agda}.
<!--zh-->
存在量词的见证是 `S`{.Agda} 的元素，即带有可构造性证明的集合。每个数码都由 `numL`{.Agda} 是可构造的，这给出 `numAt`{.Agda}。键 `keyAt`{.Agda} 是 `C₀`{.Agda} 处可构造集合的成员，由 `isL`{.Agda} 的传递性它是可构造的。
<!--ja-->
存在量化子の証人は `S`{.Agda} の要素、すなわち構成可能性の証明を伴う集合である。どの数項も `numL`{.Agda} により構成可能であり、これが `numAt`{.Agda} を与える。鍵 `keyAt`{.Agda} は `C₀`{.Agda} にある構成可能集合の要素なので、`isL`{.Agda} の推移性により構成可能である。
<!--/-->

```agda
    numAt : S
    numAt = # (suc k) , numL (suc k)
    keyAt : S
    keyAt = pr (# (suc k)) ((lookup s γ) .fst) , isL-trans h (lookup C₀ γ .snd)
```

<!--en-->
The first clause says that `numAt`{.Agda} is the successor of the entry at `a`{.Agda}. By the adequacy theorem `sucAtL-adequate`{.Agda} this is an equation of sets, which follows from `qa`{.Agda} because the numeral of `suc k`{.Agda} is the successor of `# k`{.Agda}.
<!--zh-->
第一条子句说 `numAt`{.Agda} 是 `a`{.Agda} 处条目的后继。由充分性定理 `sucAtL-adequate`{.Agda}，这是集合之间的等式，它由 `qa`{.Agda} 得出，因为 `suc k`{.Agda} 的数码是 `# k`{.Agda} 的后继。
<!--ja-->
第一の節は、`numAt`{.Agda} が `a`{.Agda} の項目の後者であることを述べる。妥当性定理 `sucAtL-adequate`{.Agda} により、これは集合の間の等式であり、`suc k`{.Agda} の数項が `# k`{.Agda} の後者であることから `qa`{.Agda} によって従う。
<!--/-->

```agda
    hsuc : ⟨ (numAt ∷ γ) ⊨ sucAtL (suc a) zero ⟩♯
    hsuc = subst ⟨_⟩♯ (sym (sucAtL-adequate (suc a) zero (numAt ∷ γ)))
      (cong sucV (sym qa))
```

<!--en-->
The second clause says that `keyAt`{.Agda} is the pair of `numAt`{.Agda} and the code. By `prAtL-adequate`{.Agda} this is again an equation of sets, and it holds by `refl`{.Agda} because `keyAt`{.Agda} was defined as this pair.
<!--zh-->
第二条子句说 `keyAt`{.Agda} 是 `numAt`{.Agda} 与码的对。由 `prAtL-adequate`{.Agda}，这仍是集合之间的等式，因为 `keyAt`{.Agda} 就是按这个对定义的，它由 `refl`{.Agda} 成立。
<!--ja-->
第二の節は、`keyAt`{.Agda} が `numAt`{.Agda} と符号の対であることを述べる。`prAtL-adequate`{.Agda} により、これもまた集合の間の等式であり、`keyAt`{.Agda} がこの対として定義されているので `refl`{.Agda} で成り立つ。
<!--/-->

```agda
    hpr : ⟨ (keyAt ∷ numAt ∷ γ) ⊨ prAtL zero (suc zero) (sh2 s) ⟩♯
    hpr = subst ⟨_⟩♯
      (sym (prAtL-adequate zero (suc zero) (sh2 s) (keyAt ∷ numAt ∷ γ))) refl
```

<!--en-->
**Lemma** (`FreeAt-out`{.Agda}) Conversely, a satisfaction of `FreeAt C₀ s a`{.Agda} puts the key `pr (# (suc k)) ((lookup s γ) .fst)`{.Agda} in the set at `C₀`{.Agda}.
<!--zh-->
**引理** (`FreeAt-out`{.Agda}) 反过来，`FreeAt C₀ s a`{.Agda} 的满足把键 `pr (# (suc k)) ((lookup s γ) .fst)`{.Agda} 放进 `C₀`{.Agda} 处的集合。
<!--ja-->
**補題** (`FreeAt-out`{.Agda}) 逆に、`FreeAt C₀ s a`{.Agda} の充足は、鍵 `pr (# (suc k)) ((lookup s γ) .fst)`{.Agda} を `C₀`{.Agda} の集合に入れる。
<!--/-->

```agda
  FreeAt-out : ⟨ γ ⊨ FreeAt C₀ s a ⟩♯
             → pr (# (suc k)) ((lookup s γ) .fst) ∈ᵗ (lookup C₀ γ) .fst
```

<!--en-->
**Proof** A satisfaction of an existential formula gives its witness only under a sheaf existential. The goal is a membership proposition, a null proposition, so `recΩ`{.Agda} may eliminate the sheaf existential into it. The function `atNum`{.Agda} below handles one witness of the outer quantifier.
<!--zh-->
**证明** 存在公式的满足只在层化存在量化之下给出它的见证。目标是成员关系命题，即零化命题，所以 `recΩ`{.Agda} 可以把层化存在量化消去到它之中。下面的函数 `atNum`{.Agda} 处理外层量词的一个见证。
<!--ja-->
**証明** 存在論理式の充足は、層化存在量化の下でしか証人を与えない。目標は帰属命題、すなわち零化命題なので、`recΩ`{.Agda} は層化存在量化をそこへ除去できる。下の関数 `atNum`{.Agda} は外側の量化子の一つの証人を扱う。
<!--/-->

```agda
  FreeAt-out = recΩ (pr (# (suc k)) ((lookup s γ) .fst) ∈ (lookup C₀ γ) .fst) atNum
    where
```

<!--en-->
We name the goal `Target`{.Agda}: the intended key belongs to the set at `C₀`{.Agda}.
<!--zh-->
我们把目标命名为 `Target`{.Agda}：预期的键属于 `C₀`{.Agda} 处的集合。
<!--ja-->
目標を `Target`{.Agda} と名付ける。意図した鍵が `C₀`{.Agda} の集合に属する、という命題である。
<!--/-->

```agda
    Target : Type (ℓ-suc ℓ)
    Target = pr (# (suc k)) ((lookup s γ) .fst) ∈ᵗ (lookup C₀ γ) .fst
```

<!--en-->
The function `atKey`{.Agda} handles one witness of the inner quantifier. It receives the outer witness `z`{.Agda} with the equation that `z`{.Agda} is the successor of the entry at `a`{.Agda}, and an inner witness `y`{.Agda} that satisfies the pairing clause and belongs to the set at `C₀`{.Agda}.
<!--zh-->
函数 `atKey`{.Agda} 处理内层量词的一个见证。它接收外层见证 `z`{.Agda}，以及说 `z`{.Agda} 是 `a`{.Agda} 处条目之后继的等式，还有内层见证 `y`{.Agda}，后者满足配对子句并属于 `C₀`{.Agda} 处的集合。
<!--ja-->
関数 `atKey`{.Agda} は内側の量化子の一つの証人を扱う。外側の証人 `z`{.Agda} と、`z`{.Agda} が `a`{.Agda} の項目の後者であるという等式、そして配対の節を満たし `C₀`{.Agda} の集合に属する内側の証人 `y`{.Agda} を受け取る。
<!--/-->

```agda
    atKey : (z : S) → z .fst ≡ sucV ((lookup a γ) .fst)
          → Σ[ y ∶ S ] ( ⟨ (y ∷ z ∷ γ) ⊨ prAtL zero (suc zero) (sh2 s) ⟩♯
                       × y .fst ∈ᵗ (lookup C₀ γ) .fst )
          → Target
```

<!--en-->
By `prAtL-adequate`{.Agda}, the set `y`{.Agda} is the pair of `z`{.Agda} and the code. The equation for `z`{.Agda}, followed by `qa`{.Agda}, turns the first component into `# (suc k)`{.Agda}, so `y`{.Agda} is the intended key. Transporting the membership of `y`{.Agda} along this equation gives `Target`{.Agda}.
<!--zh-->
由 `prAtL-adequate`{.Agda}，集合 `y`{.Agda} 是 `z`{.Agda} 与码的对。关于 `z`{.Agda} 的等式接上 `qa`{.Agda}，把第一分量变成 `# (suc k)`{.Agda}，所以 `y`{.Agda} 正是预期的键。沿这个等式传输 `y`{.Agda} 的成员关系，就得到 `Target`{.Agda}。
<!--ja-->
`prAtL-adequate`{.Agda} により、集合 `y`{.Agda} は `z`{.Agda} と符号の対である。`z`{.Agda} についての等式に `qa`{.Agda} を続けると、第一成分は `# (suc k)`{.Agda} になり、`y`{.Agda} は意図した鍵である。`y`{.Agda} の所属をこの等式に沿って輸送すると `Target`{.Agda} が得られる。
<!--/-->

```agda
    atKey z qz (y , (hp , hy)) =
      subst (λ u → u ∈ᵗ (lookup C₀ γ) .fst)
        (subst ⟨_⟩♯ (prAtL-adequate zero (suc zero) (sh2 s) (y ∷ z ∷ γ)) hp
         ∙ cong (λ u → pr u ((lookup s γ) .fst)) (qz ∙ cong sucV qa)) hy
```

<!--en-->
The function `atNum`{.Agda} handles one witness `z`{.Agda} of the outer quantifier. It receives a proof that `z`{.Agda} satisfies the successor clause, and the satisfaction of the inner existential, which is still a sheaf existential.
<!--zh-->
函数 `atNum`{.Agda} 处理外层量词的一个见证 `z`{.Agda}。它接收 `z`{.Agda} 满足后继子句的证明，以及内层存在量词的满足，后者仍是层化存在量化。
<!--ja-->
関数 `atNum`{.Agda} は外側の量化子の一つの証人 `z`{.Agda} を扱う。`z`{.Agda} が後者の節を満たすことの証明と、内側の存在量化子の充足を受け取る。後者はまだ層化存在量化である。
<!--/-->

```agda
    atNum : Σ[ z ∶ S ] ( ⟨ (z ∷ γ) ⊨ sucAtL (suc a) zero ⟩♯
                       × ⟨ (z ∷ γ) ⊨ ∃̇ ( prAtL zero (suc zero) (sh2 s)
                                       ∧̇ (var zero ∈̇ var (sh2 C₀)) ) ⟩♯ )
          → Target
```

<!--en-->
The adequacy theorem `sucAtL-adequate`{.Agda} turns the first proof into the equation that `atKey`{.Agda} needs. The inner existential is then eliminated into `Target`{.Agda} in the same way, and `atKey`{.Agda} is applied to each of its witnesses.
<!--zh-->
充分性定理 `sucAtL-adequate`{.Agda} 把第一个证明变成 `atKey`{.Agda} 所需的等式。随后以同样的方式把内层存在量词消去到 `Target`{.Agda}，并对它的每个见证应用 `atKey`{.Agda}。
<!--ja-->
妥当性定理 `sucAtL-adequate`{.Agda} が、第一の証明を `atKey`{.Agda} の必要とする等式に変える。続いて内側の存在量化子を同じ仕方で `Target`{.Agda} へ除去し、その各証人に `atKey`{.Agda} を適用する。
<!--/-->

```agda
    atNum (z , (hs , hk)) = recΩ (pr (# (suc k)) ((lookup s γ) .fst)
                                         ∈ (lookup C₀ γ) .fst)
      (atKey z (subst ⟨_⟩♯ (sucAtL-adequate (suc a) zero (z ∷ γ)) hs)) hk
```

</div>
</details>

<!--en-->
Now we specialise the two positions. The equation `q₀`{.Agda} says that the entry at `C₀`{.Agda} is `AllCodes ∅ʟ`{.Agda}, and `qa`{.Agda} again says that the entry at `a`{.Agda} is `# k`{.Agda}. Under these hypotheses the membership of the key becomes a statement about parameter-free formulas, by `freeCode-in`{.Agda} and `freeCode-out`{.Agda}.
<!--zh-->
现在把这两个位置特殊化。等式 `q₀`{.Agda} 说 `C₀`{.Agda} 处的条目是 `AllCodes ∅ʟ`{.Agda}，`qa`{.Agda} 仍说 `a`{.Agda} 处的条目是 `# k`{.Agda}。在这些假设下，键的成员关系借助 `freeCode-in`{.Agda} 与 `freeCode-out`{.Agda} 变成关于无参公式的陈述。
<!--ja-->
ここで二つの位置を特殊化する。等式 `q₀`{.Agda} は `C₀`{.Agda} の項目が `AllCodes ∅ʟ`{.Agda} であることを述べ、`qa`{.Agda} は再び `a`{.Agda} の項目が `# k`{.Agda} であることを述べる。これらの仮定のもとで、鍵の所属は `freeCode-in`{.Agda} と `freeCode-out`{.Agda} により、無パラメータ論理式についての主張になる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (C₀ s a : Fin n) (γ : Vec S n) (k : ℕ)
         (q₀ : (lookup C₀ γ) .fst ≡ (AllCodes ∅ʟ) .fst)
         (qa : (lookup a γ) .fst ≡ # k) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`codeFree-out`{.Agda}) If `FreeAt C₀ s a`{.Agda} holds, then the entry at `s`{.Agda} is the code of some parameter-free formula `χ`{.Agda} with `suc k`{.Agda} variables. The conclusion is a sheaf existential: it says that such a formula exists without choosing one.
<!--zh-->
**引理** (`codeFree-out`{.Agda}) 若 `FreeAt C₀ s a`{.Agda} 成立，则 `s`{.Agda} 处的条目是某条含 `suc k`{.Agda} 个变元的无参公式 `χ`{.Agda} 的码。结论是层化存在量化：它说这样的公式存在，而不选出其中一条。
<!--ja-->
**補題** (`codeFree-out`{.Agda}) `FreeAt C₀ s a`{.Agda} が成り立つなら、`s`{.Agda} の項目は変数を `suc k`{.Agda} 個もつある無パラメータ論理式 `χ`{.Agda} の符号である。結論は層化存在量化であり、そのような論理式が存在することを述べるが、一つを選びはしない。
<!--/-->

```agda
  codeFree-out : ⟨ γ ⊨ FreeAt C₀ s a ⟩♯
               → ∥ Σ[ χ ∶ Formula (⊥* {ℓ}) (suc k) ]
                     ((lookup s γ) .fst ≡ (limitCode χ) .fst) ∥♯[ ℓ ]
```

<!--en-->
**Proof** `FreeAt-out`{.Agda} puts the key in the set at `C₀`{.Agda}, transport along `q₀`{.Agda} moves it into `AllCodes ∅ʟ`{.Agda}, and `freeCode-out`{.Agda} decodes it.
<!--zh-->
**证明** `FreeAt-out`{.Agda} 把键放进 `C₀`{.Agda} 处的集合，沿 `q₀`{.Agda} 传输把它移入 `AllCodes ∅ʟ`{.Agda}，再由 `freeCode-out`{.Agda} 解码。
<!--ja-->
**証明** `FreeAt-out`{.Agda} が鍵を `C₀`{.Agda} の集合に入れ、`q₀`{.Agda} に沿った輸送がそれを `AllCodes ∅ʟ`{.Agda} へ移し、`freeCode-out`{.Agda} がそれを復号する。
<!--/-->

```agda
  codeFree-out h = freeCode-out (suc k) ((lookup s γ) .fst)
    (subst (λ u → pr (# (suc k)) ((lookup s γ) .fst) ∈ᵗ u) q₀
      (FreeAt-out C₀ s a γ k qa h))
```

<!--en-->
**Lemma** (`codeFree-in`{.Agda}) Conversely, if the entry at `s`{.Agda} is the code of a given parameter-free formula `χ`{.Agda} with `suc k`{.Agda} variables, then `FreeAt C₀ s a`{.Agda} holds. No sheaf existential is needed, because the formula `χ`{.Agda} is part of the input.
<!--zh-->
**引理** (`codeFree-in`{.Agda}) 反过来，若 `s`{.Agda} 处的条目是给定的含 `suc k`{.Agda} 个变元的无参公式 `χ`{.Agda} 的码，则 `FreeAt C₀ s a`{.Agda} 成立。这里不需要层化存在量化，因为公式 `χ`{.Agda} 是输入的一部分。
<!--ja-->
**補題** (`codeFree-in`{.Agda}) 逆に、`s`{.Agda} の項目が、変数を `suc k`{.Agda} 個もつ与えられた無パラメータ論理式 `χ`{.Agda} の符号なら、`FreeAt C₀ s a`{.Agda} が成り立つ。論理式 `χ`{.Agda} が入力の一部なので、層化存在量化は不要である。
<!--/-->

```agda
  codeFree-in : (χ : Formula (⊥* {ℓ}) (suc k))
              → (lookup s γ) .fst ≡ (limitCode χ) .fst → ⟨ γ ⊨ FreeAt C₀ s a ⟩♯
```

<!--en-->
**Proof** `freeCode-in`{.Agda} puts the key of `χ`{.Agda} into `AllCodes ∅ʟ`{.Agda}. Transport along the equation `q`{.Agda} of codes, and then along the inverse of `q₀`{.Agda}, moves the key into the set at `C₀`{.Agda}, where `FreeAt-in`{.Agda} applies.
<!--zh-->
**证明** `freeCode-in`{.Agda} 把 `χ`{.Agda} 的键放进 `AllCodes ∅ʟ`{.Agda}。沿码的等式 `q`{.Agda}、再沿 `q₀`{.Agda} 的逆传输，就把键移入 `C₀`{.Agda} 处的集合，在那里 `FreeAt-in`{.Agda} 适用。
<!--ja-->
**証明** `freeCode-in`{.Agda} が `χ`{.Agda} の鍵を `AllCodes ∅ʟ`{.Agda} に入れる。符号の等式 `q`{.Agda} に沿い、続いて `q₀`{.Agda} の逆に沿って輸送すると、鍵は `C₀`{.Agda} の集合へ移り、そこで `FreeAt-in`{.Agda} が適用できる。
<!--/-->

```agda
  codeFree-in χ q = FreeAt-in C₀ s a γ k qa
    (subst (λ u → pr (# (suc k)) ((lookup s γ) .fst) ∈ᵗ u) (sym q₀)
      (subst (λ u → pr (# (suc k)) u ∈ᵗ (AllCodes ∅ʟ) .fst) (sym q)
        (freeCode-in (suc k) χ)))
```

</div>
</details>

<!--en-->
## Reading the arity from an environment

A name stores its parameters as an environment, the set `env g`{.Agda} of the pairs `pr (# (toℕ i)) (g i)`{.Agda} for a family `g : Fin k → V♯`{.Agda}. Its domain should be the numeral `# k`{.Agda}, which is the arity. The formula `domAt e d`{.Agda} says that `d`{.Agda} is the set of first components of the pairs in the graph at `e`{.Agda}. We first prove at the level of sets that the first components of the graph are exactly the members of the numeral, and then read and fill `domAt`{.Agda}.

**Lemma** (`memberOf`{.Agda}) A pair `pr x y`{.Agda} that belongs to `env g`{.Agda} comes from an index `i`{.Agda}, with `x`{.Agda} the numeral of `i`{.Agda} and `y`{.Agda} equal to `g i`{.Agda}. The conclusion is a sheaf existential, because membership in a set built by `sett`{.Agda} only records that a generating entry exists.
<!--zh-->
## 从环境读出元数

名字把参数存为环境，即对某个族 `g : Fin k → V♯`{.Agda} 的所有对 `pr (# (toℕ i)) (g i)`{.Agda} 构成的集合 `env g`{.Agda}。它的定义域应当是数码 `# k`{.Agda}，也就是元数。公式 `domAt e d`{.Agda} 说 `d`{.Agda} 是 `e`{.Agda} 处的图中各对的第一分量所成的集合。我们先在集合层面证明，图的第一分量恰好是这个数码的成员，再读出并填充 `domAt`{.Agda}。

**引理** (`memberOf`{.Agda}) 属于 `env g`{.Agda} 的对 `pr x y`{.Agda} 来自某个下标 `i`{.Agda}：`x`{.Agda} 是 `i`{.Agda} 的数码，`y`{.Agda} 等于 `g i`{.Agda}。结论是层化存在量化，因为用 `sett`{.Agda} 构造的集合的成员关系只记录存在一个生成条目。
<!--ja-->
## 環境からアリティを読む

名前はパラメータを環境として保持する。それは、族 `g : Fin k → V♯`{.Agda} に対する対 `pr (# (toℕ i)) (g i)`{.Agda} 全体の集合 `env g`{.Agda} である。その定義域は数項 `# k`{.Agda}、すなわちアリティであるべきだ。論理式 `domAt e d`{.Agda} は、`d`{.Agda} が `e`{.Agda} のグラフに含まれる対の第一成分の集合であることを述べる。まず集合のレベルで、グラフの第一成分がちょうどこの数項の要素であることを示し、それから `domAt`{.Agda} を読み、また満たす。

**補題** (`memberOf`{.Agda}) `env g`{.Agda} に属する対 `pr x y`{.Agda} は、ある添字 `i`{.Agda} から来る。`x`{.Agda} は `i`{.Agda} の数項であり、`y`{.Agda} は `g i`{.Agda} に等しい。`sett`{.Agda} で作られた集合への所属は生成する項目の存在しか記録しないので、結論は層化存在量化である。
<!--/-->

```agda
private
  memberOf : (k : ℕ) (g : Fin k → V♯) (x y : V♯) → pr x y ∈ᵗ env g
           → ∥ Σ[ i ∶ Fin k ] ((x ≡ # (toℕ i)) × (y ≡ g i)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The membership gives an index and an equation between the pair stored at that index and `pr x y`{.Agda}. Injectivity of the pair, `pr-inj`{.Agda}, splits it into two equations, which we reverse to the orientation of the statement.
<!--zh-->
**证明** 成员关系给出一个下标，以及该下标处存放的对与 `pr x y`{.Agda} 之间的等式。对的单射性 `pr-inj`{.Agda} 把它拆成两个等式，我们再把它们反转成命题所要的方向。
<!--ja-->
**証明** 所属から、添字と、その添字に格納された対と `pr x y`{.Agda} の間の等式が得られる。対の単射性 `pr-inj`{.Agda} がそれを二つの等式に分け、命題の向きに合うようにそれらを反転する。
<!--/-->

```agda
  memberOf k g x y = map♯
    (λ { (li , e) → lower li
       , (sym (pr-inj e .fst) , sym (pr-inj e .snd)) })
```

<!--en-->
**Lemma** (`entryOf`{.Agda}) Conversely, each index `i`{.Agda} contributes the entry `pr (# (toℕ i)) (g i)`{.Agda}: the lifted index witnesses the membership, and the generating equation holds by `refl`{.Agda}.
<!--zh-->
**引理** (`entryOf`{.Agda}) 反过来，每个下标 `i`{.Agda} 贡献条目 `pr (# (toℕ i)) (g i)`{.Agda}：提升后的下标见证成员关系，生成它的等式由 `refl`{.Agda} 成立。
<!--ja-->
**補題** (`entryOf`{.Agda}) 逆に、各添字 `i`{.Agda} は項目 `pr (# (toℕ i)) (g i)`{.Agda} を与える。持ち上げた添字が所属を証し、生成の等式は `refl`{.Agda} で成り立つ。
<!--/-->

```agda
  entryOf : (k : ℕ) (g : Fin k → V♯) (i : Fin k)
          → pr (# (toℕ i)) (g i) ∈ᵗ env g
  entryOf k g i = ∣ lift i , refl ∣♯
```

<!--en-->
**Lemma** (`dom-into`{.Agda}) If some value is paired with `x`{.Agda} in the graph of `g`{.Agda}, then `x`{.Agda} belongs to the numeral `# k`{.Agda}. The hypothesis is a sheaf existential of such a value.
<!--zh-->
**引理** (`dom-into`{.Agda}) 若图中有某个取值与 `x`{.Agda} 配对，则 `x`{.Agda} 属于数码 `# k`{.Agda}。假设是这样一个取值的层化存在量化。
<!--ja-->
**補題** (`dom-into`{.Agda}) グラフに `x`{.Agda} と対になる値があるなら、`x`{.Agda} は数項 `# k`{.Agda} に属する。仮定は、そのような値の層化存在量化である。
<!--/-->

```agda
  dom-into : (k : ℕ) (g : Fin k → V♯) (x : V♯)
           → ∥ Σ[ y ∶ S ] (pr x (y .fst) ∈ᵗ env g) ∥♯[ ℓ ] → x ∈ᵗ # k
```

<!--en-->
**Proof** The goal `x ∈ # k`{.Agda} is a membership proposition, so `recΩ`{.Agda} eliminates the sheaf existential into it, and the function `atEntry`{.Agda} handles one value `y`{.Agda}.
<!--zh-->
**证明** 目标 `x ∈ # k`{.Agda} 是成员关系命题，所以 `recΩ`{.Agda} 可以把层化存在量化消去到它之中，函数 `atEntry`{.Agda} 处理其中的一个取值 `y`{.Agda}。
<!--ja-->
**証明** 目標 `x ∈ # k`{.Agda} は帰属命題なので、`recΩ`{.Agda} は層化存在量化をそこへ除去でき、関数 `atEntry`{.Agda} が一つの値 `y`{.Agda} を扱う。
<!--/-->

```agda
  dom-into k g x = recΩ (x ∈ # k) atEntry
    where
```

<!--en-->
For an index `i`{.Agda} with `x ≡ # (toℕ i)`{.Agda}, the numeral lemma `#mono`{.Agda} puts `# (toℕ i)`{.Agda} into `# k`{.Agda}, because `toℕ i < k`{.Agda}. Transport along the equation for `x`{.Agda} gives the goal. The equation for the value is not needed.
<!--zh-->
对满足 `x ≡ # (toℕ i)`{.Agda} 的下标 `i`{.Agda}，数码引理 `#mono`{.Agda} 因 `toℕ i < k`{.Agda} 把 `# (toℕ i)`{.Agda} 放进 `# k`{.Agda}。沿 `x`{.Agda} 的等式传输就得到目标。关于取值的等式用不到。
<!--ja-->
`x ≡ # (toℕ i)`{.Agda} を満たす添字 `i`{.Agda} について、`toℕ i < k`{.Agda} なので、数項の補題 `#mono`{.Agda} が `# (toℕ i)`{.Agda} を `# k`{.Agda} に入れる。`x`{.Agda} についての等式に沿って輸送すれば目標が得られる。値についての等式は使わない。
<!--/-->

```agda
    atIndex : (u : V♯) → Σ[ i ∶ Fin k ] ((x ≡ # (toℕ i)) × (u ≡ g i))
            → x ∈ᵗ # k
    atIndex u (i , (qx , _)) = subst (λ v → v ∈ᵗ # k) (sym qx)
      (#mono (toℕ i) k (toℕ<n i))
```

<!--en-->
The function `atEntry`{.Agda} fixes the value `y`{.Agda} and applies `memberOf`{.Agda} to the graph membership. The result is again a sheaf existential, over the index, which `recΩ`{.Agda} eliminates into `x ∈ # k`{.Agda}.
<!--zh-->
函数 `atEntry`{.Agda} 固定取值 `y`{.Agda}，并对图中的成员关系应用 `memberOf`{.Agda}。结果仍是对下标的层化存在量化，`recΩ`{.Agda} 把它消去到 `x ∈ # k`{.Agda}。
<!--ja-->
関数 `atEntry`{.Agda} は値 `y`{.Agda} を固定し、グラフへの所属に `memberOf`{.Agda} を適用する。結果はやはり添字についての層化存在量化であり、`recΩ`{.Agda} がそれを `x ∈ # k`{.Agda} へ除去する。
<!--/-->

```agda
    atEntry : Σ[ y ∶ S ] (pr x (y .fst) ∈ᵗ env g) → x ∈ᵗ # k
    atEntry (y , p) = recΩ (x ∈ # k) (atIndex (y .fst))
      (memberOf k g x (y .fst) p)
```

<!--en-->
**Lemma** (`dom-from`{.Agda}) Conversely, if `x`{.Agda} belongs to `# k`{.Agda}, then some value is paired with `x`{.Agda} in the graph. A value is a witness only as an element of `S`{.Agda}, so we need each `g i`{.Agda} to be constructible, which is the hypothesis `cg`{.Agda}.
<!--zh-->
**引理** (`dom-from`{.Agda}) 反过来，若 `x`{.Agda} 属于 `# k`{.Agda}，则图中有某个取值与 `x`{.Agda} 配对。取值只有作为 `S`{.Agda} 的元素才能充当见证，所以需要每个 `g i`{.Agda} 都可构造，这就是假设 `cg`{.Agda}。
<!--ja-->
**補題** (`dom-from`{.Agda}) 逆に、`x`{.Agda} が `# k`{.Agda} に属するなら、グラフに `x`{.Agda} と対になる値がある。値は `S`{.Agda} の要素としてのみ証人になれるので、各 `g i`{.Agda} が構成可能であること、すなわち仮定 `cg`{.Agda} が必要である。
<!--/-->

```agda
  dom-from : (k : ℕ) (g : Fin k → V♯) → ((i : Fin k) → ⟨ isL (g i) ⟩)
           → (x : V♯) → x ∈ᵗ # k → ∥ Σ[ y ∶ S ] (pr x (y .fst) ∈ᵗ env g) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The elimination rule for numerals, `∈#-elim`{.Agda}, turns `x ∈ # k`{.Agda} into a sheaf existential of a number `m < k`{.Agda} with `x ≡ # m`{.Agda}. The goal is again a sheaf existential, so `map♯`{.Agda} transforms each such `m`{.Agda} with the function `atNumeral`{.Agda}, without choosing one.
<!--zh-->
**证明** 数码的消去规则 `∈#-elim`{.Agda} 把 `x ∈ # k`{.Agda} 变成关于满足 `m < k`{.Agda} 且 `x ≡ # m`{.Agda} 的数 `m`{.Agda} 的层化存在量化。目标仍是层化存在量化，所以 `map♯`{.Agda} 用函数 `atNumeral`{.Agda} 变换每个这样的 `m`{.Agda}，而不选出其中一个。
<!--ja-->
**証明** 数項の除去規則 `∈#-elim`{.Agda} は、`x ∈ # k`{.Agda} を、`m < k`{.Agda} かつ `x ≡ # m`{.Agda} を満たす数 `m`{.Agda} の層化存在量化に変える。目標もまた層化存在量化なので、`map♯`{.Agda} が関数 `atNumeral`{.Agda} でそのような各 `m`{.Agda} を、一つを選ぶことなく変換する。
<!--/-->

```agda
  dom-from k g cg x h = map♯ atNumeral (∈#-elim k x h)
    where
    atNumeral : Σ[ m ∶ ℕ ] ((m < k) × (x ≡ # m))
              → Σ[ y ∶ S ] (pr x (y .fst) ∈ᵗ env g)
```

<!--en-->
For such an `m`{.Agda}, let `i`{.Agda} be the corresponding index. The witness is `g i`{.Agda} with its constructibility proof `cg i`{.Agda}. The pair `pr (# (toℕ i)) (g i)`{.Agda} belongs to the graph by `entryOf`{.Agda}, and we transport its first component to `x`{.Agda} along `qi`{.Agda}.
<!--zh-->
对这样的 `m`{.Agda}，设 `i`{.Agda} 是与它对应的下标。见证是 `g i`{.Agda} 连同它的可构造性证明 `cg i`{.Agda}。对 `pr (# (toℕ i)) (g i)`{.Agda} 由 `entryOf`{.Agda} 属于图，我们沿 `qi`{.Agda} 把它的第一分量传输到 `x`{.Agda}。
<!--ja-->
そのような `m`{.Agda} について、`i`{.Agda} を対応する添字とする。証人は `g i`{.Agda} とその構成可能性の証明 `cg i`{.Agda} である。対 `pr (# (toℕ i)) (g i)`{.Agda} は `entryOf`{.Agda} によりグラフに属し、その第一成分を `qi`{.Agda} に沿って `x`{.Agda} へ輸送する。
<!--/-->

```agda
    atNumeral (m , (p , qx)) = (g i , cg i)
      , subst (λ u → pr u (g i) ∈ᵗ env g) (sym qi) (entryOf k g i)
      where
```

<!--en-->
The conversion `fromℕ'`{.Agda} turns the bound `p : m < k`{.Agda} into the index `i`{.Agda}. Its round-trip law `toFromId'`{.Agda} gives `toℕ i ≡ m`{.Agda}, which together with `x ≡ # m`{.Agda} yields `qi : x ≡ # (toℕ i)`{.Agda}.
<!--zh-->
转换 `fromℕ'`{.Agda} 把界 `p : m < k`{.Agda} 变成下标 `i`{.Agda}。它的往返律 `toFromId'`{.Agda} 给出 `toℕ i ≡ m`{.Agda}，再与 `x ≡ # m`{.Agda} 合起来得到 `qi : x ≡ # (toℕ i)`{.Agda}。
<!--ja-->
変換 `fromℕ'`{.Agda} は、上界 `p : m < k`{.Agda} を添字 `i`{.Agda} に変える。その往復則 `toFromId'`{.Agda} は `toℕ i ≡ m`{.Agda} を与え、これと `x ≡ # m`{.Agda} から `qi : x ≡ # (toℕ i)`{.Agda} が得られる。
<!--/-->

```agda
      i : Fin k
      i = fromℕ' k m p
      qi : x ≡ # (toℕ i)
      qi = qx ∙ cong #_ (sym (toFromId' k m p))
```

<!--en-->
Now fix a family `g`{.Agda} of constructible sets and suppose that the entry at `e`{.Agda} is its graph `env g`{.Agda}, by the equation `qe`{.Agda}. The next two lemmas read and fill the formula `domAt e d`{.Agda}.
<!--zh-->
现在固定一个由可构造集合组成的族 `g`{.Agda}，并设 `e`{.Agda} 处的条目是它的图 `env g`{.Agda}，由等式 `qe`{.Agda} 给出。接下来的两条引理读出并填充公式 `domAt e d`{.Agda}。
<!--ja-->
ここで構成可能集合の族 `g`{.Agda} を固定し、等式 `qe`{.Agda} により、`e`{.Agda} の項目がそのグラフ `env g`{.Agda} であるとする。次の二つの補題は、論理式 `domAt e d`{.Agda} を読み、また満たす。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (e d : Fin n) (γ : Vec S n)
         (k : ℕ) (g : Fin k → V♯) (cg : (i : Fin k) → ⟨ isL (g i) ⟩)
         (qe : (lookup e γ) .fst ≡ env g) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`domAt-numeral`{.Agda}) If `domAt e d`{.Agda} holds, then the entry at `d`{.Agda} is the numeral `# k`{.Agda}.
<!--zh-->
**引理** (`domAt-numeral`{.Agda}) 若 `domAt e d`{.Agda} 成立，则 `d`{.Agda} 处的条目是数码 `# k`{.Agda}。
<!--ja-->
**補題** (`domAt-numeral`{.Agda}) `domAt e d`{.Agda} が成り立つなら、`d`{.Agda} の項目は数項 `# k`{.Agda} である。
<!--/-->

```agda
  domAt-numeral : ⟨ γ ⊨ domAt e d ⟩♯ → (lookup d γ) .fst ≡ # k
```

<!--en-->
**Proof** By extensionality inside the constructible universe, `extensionalL`{.Agda}, it suffices to show for every constructible `x`{.Agda} that membership in the entry at `d`{.Agda} equals membership in `# k`{.Agda}, and we then project the equation to the underlying sets. Both sides are null propositions, so `Ω♯⁺≡`{.Agda} reduces this to two implications, `fwd`{.Agda} and `bwd`{.Agda}, assembled in `pt`{.Agda}.
<!--zh-->
**证明** 由可构造宇宙内部的外延性 `extensionalL`{.Agda}，只需对每个可构造的 `x`{.Agda} 证明属于 `d`{.Agda} 处条目与属于 `# k`{.Agda} 相等，再把等式投影到[底层]{.gloss}集合。两边都是零化命题，所以 `Ω♯⁺≡`{.Agda} 把它化归为两个蕴含 `fwd`{.Agda} 与 `bwd`{.Agda}，它们在 `pt`{.Agda} 中合成。
<!--ja-->
**証明** 構成可能宇宙の内部での外延性 `extensionalL`{.Agda} により、各構成可能な `x`{.Agda} について、`d`{.Agda} の項目への所属と `# k`{.Agda} への所属が等しいことを示せば十分であり、その後で等式を基礎となる集合へ射影する。両辺は零化命題なので、`Ω♯⁺≡`{.Agda} がこれを二つの含意 `fwd`{.Agda} と `bwd`{.Agda} に帰着させ、それらは `pt`{.Agda} で組み合わされる。
<!--/-->

```agda
  domAt-numeral h = cong (λ p → p .fst) (extensionalL {a = lookup d γ} {b = # k , numL k} pt)
    where
```

<!--en-->
In the forward direction, `domAt-in`{.Agda} turns membership in the entry at `d`{.Agda} into a sheaf existential of a value paired with `x`{.Agda} in the graph at `e`{.Agda}. Transport along `qe`{.Agda} moves it to `env g`{.Agda}, and `dom-into`{.Agda} concludes.
<!--zh-->
在正方向，`domAt-in`{.Agda} 把属于 `d`{.Agda} 处条目这一事实变成 `e`{.Agda} 处的图中与 `x`{.Agda} 配对的取值的层化存在量化。沿 `qe`{.Agda} 传输把它移到 `env g`{.Agda}，再由 `dom-into`{.Agda} 得出结论。
<!--ja-->
順方向では、`domAt-in`{.Agda} が `d`{.Agda} の項目への所属を、`e`{.Agda} のグラフで `x`{.Agda} と対になる値の層化存在量化に変える。`qe`{.Agda} に沿った輸送がそれを `env g`{.Agda} へ移し、`dom-into`{.Agda} が結論を与える。
<!--/-->

```agda
    fwd : (x : S) → x .fst ∈ᵗ (lookup d γ) .fst → x .fst ∈ᵗ # k
    fwd x hx = dom-into k g (x .fst)
      (subst (λ u → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ u) ∥♯[ ℓ ]) qe
        (domAt-in e d γ h x hx))
```

<!--en-->
In the backward direction, `dom-from`{.Agda} gives a value paired with `x`{.Agda} in `env g`{.Agda}, again under a sheaf existential. The goal is a membership proposition, so `recΩ`{.Agda} eliminates it, and the function `put`{.Agda} handles one value.
<!--zh-->
在反方向，`dom-from`{.Agda} 给出 `env g`{.Agda} 中与 `x`{.Agda} 配对的取值，仍在层化存在量化之下。目标是成员关系命题，所以 `recΩ`{.Agda} 可以消去它，函数 `put`{.Agda} 处理其中的一个取值。
<!--ja-->
逆方向では、`dom-from`{.Agda} が `env g`{.Agda} で `x`{.Agda} と対になる値を、やはり層化存在量化の下で与える。目標は帰属命題なので、`recΩ`{.Agda} がそれを除去でき、関数 `put`{.Agda} が一つの値を扱う。
<!--/-->

```agda
    bwd : (x : S) → x .fst ∈ᵗ # k → x .fst ∈ᵗ (lookup d γ) .fst
    bwd x hx = recΩ (x .fst ∈ (lookup d γ) .fst) put (dom-from k g cg (x .fst) hx)
      where
```

<!--en-->
For one value `y`{.Agda}, we transport the graph membership back along `qe`{.Agda} to the graph at `e`{.Agda}, and `domAt-out`{.Agda} gives membership of `x`{.Agda} in the entry at `d`{.Agda}.
<!--zh-->
对一个取值 `y`{.Agda}，我们沿 `qe`{.Agda} 把图中的成员关系传输回 `e`{.Agda} 处的图，再由 `domAt-out`{.Agda} 得到 `x`{.Agda} 属于 `d`{.Agda} 处的条目。
<!--ja-->
一つの値 `y`{.Agda} について、グラフへの所属を `qe`{.Agda} に沿って `e`{.Agda} のグラフへ輸送し戻すと、`domAt-out`{.Agda} が `x`{.Agda} の `d`{.Agda} の項目への所属を与える。
<!--/-->

```agda
      put : Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ env g) → x .fst ∈ᵗ (lookup d γ) .fst
      put (y , p) = domAt-out e d γ h x y
        (subst (λ u → pr (x .fst) (y .fst) ∈ᵗ u) (sym qe) p)
```

<!--en-->
The two implications give, by `Ω♯⁺≡`{.Agda}, the equality of the two membership propositions at every constructible `x`{.Agda}.
<!--zh-->
这两个蕴含由 `Ω♯⁺≡`{.Agda} 给出，对每个可构造的 `x`{.Agda}，两个成员关系命题相等。
<!--ja-->
この二つの含意から、`Ω♯⁺≡`{.Agda} により、各構成可能な `x`{.Agda} について二つの帰属命題が等しいことが得られる。
<!--/-->

```agda
    pt : (x : S) → (x ∈ˢ lookup d γ) ≡ (x ∈ˢ (# k , numL k))
    pt x = Ω♯⁺≡ (fwd x) (bwd x)
```

<!--en-->
**Lemma** (`domAt-fill`{.Agda}) Conversely, if the entry at `d`{.Agda} is `# k`{.Agda}, then `domAt e d`{.Agda} holds.
<!--zh-->
**引理** (`domAt-fill`{.Agda}) 反过来，若 `d`{.Agda} 处的条目是 `# k`{.Agda}，则 `domAt e d`{.Agda} 成立。
<!--ja-->
**補題** (`domAt-fill`{.Agda}) 逆に、`d`{.Agda} の項目が `# k`{.Agda} なら、`domAt e d`{.Agda} が成り立つ。
<!--/-->

```agda
  domAt-fill : (lookup d γ) .fst ≡ # k → ⟨ γ ⊨ domAt e d ⟩♯
```

<!--en-->
**Proof** The introduction rule `domAt-intro`{.Agda} asks, for each constructible `x`{.Agda}, for the two implications that define a domain.
<!--zh-->
**证明** 引入规则 `domAt-intro`{.Agda} 对每个可构造的 `x`{.Agda} 要求给出定义域所需的两个蕴含。
<!--ja-->
**証明** 導入規則 `domAt-intro`{.Agda} は、各構成可能な `x`{.Agda} について、定義域を定める二つの含意を要求する。
<!--/-->

```agda
  domAt-fill qd = domAt-intro e d γ step
    where
```

<!--en-->
Having a value in the graph at `e`{.Agda} must imply membership in the entry at `d`{.Agda}, and membership must imply having a value, each time under a sheaf existential.
<!--zh-->
在 `e`{.Agda} 处的图中有取值必须蕴含属于 `d`{.Agda} 处的条目，而属于该条目也必须蕴含有取值，两处都在层化存在量化之下。
<!--ja-->
`e`{.Agda} のグラフに値があれば `d`{.Agda} の項目に属し、属すれば値がある、という二つの含意が必要であり、どちらも層化存在量化の下にある。
<!--/-->

```agda
    step : (x : S)
         → (∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup e γ) .fst) ∥♯[ ℓ ]
            → x .fst ∈ᵗ (lookup d γ) .fst)
         × (x .fst ∈ᵗ (lookup d γ) .fst
            → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup e γ) .fst) ∥♯[ ℓ ])
```

<!--en-->
The first implication transports the graph to `env g`{.Agda} along `qe`{.Agda}, applies `dom-into`{.Agda}, and transports `# k`{.Agda} back to the entry at `d`{.Agda} along `qd`{.Agda}.
<!--zh-->
第一个蕴含沿 `qe`{.Agda} 把图传输到 `env g`{.Agda}，应用 `dom-into`{.Agda}，再沿 `qd`{.Agda} 把 `# k`{.Agda} 传输回 `d`{.Agda} 处的条目。
<!--ja-->
第一の含意は、グラフを `qe`{.Agda} に沿って `env g`{.Agda} へ輸送し、`dom-into`{.Agda} を適用し、`# k`{.Agda} を `qd`{.Agda} に沿って `d`{.Agda} の項目へ輸送し戻す。
<!--/-->

```agda
    step x =
        (λ hy → subst (λ u → x .fst ∈ᵗ u) (sym qd) (dom-into k g (x .fst)
          (subst (λ u → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ u) ∥♯[ ℓ ]) qe hy)))
```

<!--en-->
The second implication runs the same path backwards: it transports membership along `qd`{.Agda} to `# k`{.Agda}, obtains a value by `dom-from`{.Agda}, and transports the graph along the inverse of `qe`{.Agda}.
<!--zh-->
第二个蕴含沿同一路径反向进行：沿 `qd`{.Agda} 把成员关系传输到 `# k`{.Agda}，由 `dom-from`{.Agda} 得到取值，再沿 `qe`{.Agda} 的逆传输图。
<!--ja-->
第二の含意は同じ道筋を逆にたどる。所属を `qd`{.Agda} に沿って `# k`{.Agda} へ輸送し、`dom-from`{.Agda} で値を得て、グラフを `qe`{.Agda} の逆に沿って輸送する。
<!--/-->

```agda
      , (λ hx → subst (λ u → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ u) ∥♯[ ℓ ]) (sym qe)
          (dom-from k g cg (x .fst) (subst (λ u → x .fst ∈ᵗ u) qd hx)))
```

</div>
</details>

<!--en-->
## Values of the satisfaction graph

The formula `satGraphAt B x y`{.Agda} says that `y`{.Agda} is the value that the satisfaction graph over the carrier at `B`{.Agda} assigns to the key `x`{.Agda}. At the key of a formula `ψ`{.Agda} whose constants are members of the carrier, this value is the set `Sat Bs (mapFo (asConst Bs) ψ)`{.Agda} of the environments that satisfy `ψ`{.Agda}. We prove that the graph assigns this value, `graphAt-value`{.Agda}, and that it assigns no other, `graphAt-only`{.Agda}. Throughout, `γ`{.Agda} is an environment and `B`{.Agda}, `x`{.Agda}, `y`{.Agda} are the positions of the carrier, the key and the value.
<!--zh-->
## 满足关系图的取值

公式 `satGraphAt B x y`{.Agda} 说 `y`{.Agda} 是 `B`{.Agda} 处载体上的满足关系图赋予键 `x`{.Agda} 的取值。在常元为载体成员的公式 `ψ`{.Agda} 的键处，这个取值是满足 `ψ`{.Agda} 的环境所成的集合 `Sat Bs (mapFo (asConst Bs) ψ)`{.Agda}。我们证明满足关系图赋予这个取值 (`graphAt-value`{.Agda})，并且不赋予其他取值 (`graphAt-only`{.Agda})。下面 `γ`{.Agda} 始终是一个环境，`B`{.Agda}、`x`{.Agda}、`y`{.Agda} 是载体、键与取值所在的位置。
<!--ja-->
## 充足関係グラフの値

論理式 `satGraphAt B x y`{.Agda} は、`B`{.Agda} にある台の上の充足関係グラフが鍵 `x`{.Agda} に割り当てる値が `y`{.Agda} であることを述べる。定数が台の要素である論理式 `ψ`{.Agda} の鍵では、この値は `ψ`{.Agda} を満たす環境の集合 `Sat Bs (mapFo (asConst Bs) ψ)`{.Agda} である。グラフがこの値を割り当てること (`graphAt-value`{.Agda}) と、他の値は割り当てないこと (`graphAt-only`{.Agda}) を示す。以下では `γ`{.Agda} は環境であり、`B`{.Agda}、`x`{.Agda}、`y`{.Agda} は台、鍵、値の位置である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (B x y : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The abbreviation `Bs`{.Agda} is the carrier stored at the position `B`{.Agda}. The formulas below have the members of its underlying set as constants.
<!--zh-->
缩写 `Bs`{.Agda} 是位置 `B`{.Agda} 处存放的载体。下面的公式以它的[底层]{.gloss}集合的成员为常元。
<!--ja-->
略記 `Bs`{.Agda} は、位置 `B`{.Agda} に格納された台である。以下の論理式は、その基礎となる集合の要素を定数とする。
<!--/-->

```agda
  private
    Bs : S
    Bs = lookup B γ
```

<!--en-->
The graph formula packages a satisfaction recursion through fourteen quantified entries. For a formula `φ`{.Agda}, the environment `fr φ`{.Agda} instantiates them with the canonical data: the carrier `Bs`{.Agda}, the satisfaction table `satTable Bs φ`{.Agda}, the slot of keys `slot Bs φ`{.Agda}, the tower of environments and ten numerals for the constructor tags, all in front of the caller's environment `γ`{.Agda}.
<!--zh-->
图公式把一次满足关系的递归打包在十四个被量化的条目之中。对公式 `φ`{.Agda}，环境 `fr φ`{.Agda} 用典范的数据把它们实例化：载体 `Bs`{.Agda}、满足关系表 `satTable Bs φ`{.Agda}、键的槽位 `slot Bs φ`{.Agda}、环境塔以及构造子标签的十个数码，它们都位于调用者的环境 `γ`{.Agda} 之前。
<!--ja-->
グラフの論理式は、充足関係の再帰を十四個の量化された項目にまとめる。論理式 `φ`{.Agda} に対し、環境 `fr φ`{.Agda} は正準なデータでそれらを具体化する。台 `Bs`{.Agda}、充足関係表 `satTable Bs φ`{.Agda}、鍵のスロット `slot Bs φ`{.Agda}、環境の塔、構成子のタグの十個の数項であり、すべて呼び出し側の環境 `γ`{.Agda} の前に置かれる。
<!--/-->

```agda
    fr : ∀ {m} (φ : Formula S m) → Vec S (14 + n)
    fr φ = ev numν (Tower.tower Bs) (slot Bs φ) (satTable Bs φ) Bs γ
```

<!--en-->
The tag entries must hold the right numerals. The lemma `numTags`{.Agda} says that the canonical assignment `numν`{.Agda} satisfies `Tags`{.Agda}, whatever the other entries are.
<!--zh-->
标签条目必须保存正确的数码。引理 `numTags`{.Agda} 说无论其他条目是什么，规范指派 `numν`{.Agda} 都满足 `Tags`{.Agda}。
<!--ja-->
タグの項目は正しい数項を保持しなければならない。補題 `numTags`{.Agda} は、他の項目が何であっても、標準的な割当て `numν`{.Agda} が `Tags`{.Agda} を満たすことを述べる。
<!--/-->

```agda
    tgs : ∀ {m} (φ : Formula S m) → Tags (fr φ) NN
    tgs φ = numTags (Tower.tower Bs) (slot Bs φ) (satTable Bs φ) Bs γ
```

<!--en-->
The tower entry must be the tower of environments over the carrier. `TowerHolds.holds`{.Agda} gives `towerAt`{.Agda} for the canonical tower, with three equations by `refl`{.Agda} identifying the entries.
<!--zh-->
塔条目必须是载体上的环境塔。`TowerHolds.holds`{.Agda} 对规范的塔给出 `towerAt`{.Agda}，其中三个由 `refl`{.Agda} 成立的等式识别各个条目。
<!--ja-->
塔の項目は台の上の環境の塔でなければならない。`TowerHolds.holds`{.Agda} は標準的な塔について `towerAt`{.Agda} を与え、三つの `refl`{.Agda} による等式が各項目を同定する。
<!--/-->

```agda
    htow : ∀ {m} (φ : Formula S m) → ⟨ fr φ ⊨ towerAt Ei Bi (NN f0) ⟩♯
    htow φ = TowerHolds.holds Ei Bi (NN f0) (fr φ) Bs refl refl refl
```

<!--en-->
The domain of the table must be the slot of keys, that is, `domAt Ti Ci`{.Agda} must hold. By `domAt-intro`{.Agda}, a key paired with a value in the table lies in the slot, by `inSlot`{.Agda}, and every key of the slot has a value in the table, by `total`{.Agda}.
<!--zh-->
表的定义域必须是键的槽位，也就是 `domAt Ti Ci`{.Agda} 必须成立。由 `domAt-intro`{.Agda}，表中与某个取值配对的键位于槽位之中 (`inSlot`{.Agda})，而槽位的每个键在表中都有取值 (`total`{.Agda})。
<!--ja-->
表の定義域は鍵のスロットでなければならない。すなわち `domAt Ti Ci`{.Agda} が成り立たなければならない。`domAt-intro`{.Agda} により、表で値と対になる鍵はスロットに属し (`inSlot`{.Agda})、スロットの各鍵は表に値をもつ (`total`{.Agda})。
<!--/-->

```agda
    hdom : ∀ {m} (φ : Formula S m) → ⟨ fr φ ⊨ domAt Ti Ci ⟩♯
    hdom φ = domAt-intro Ti Ci (fr φ)
      (λ z → (λ h → recΩ (z .fst ∈ (slot Bs φ) .fst)
                 (λ { (w , hw) → inSlot Bs φ (z .fst) (w .fst) hw }) h)
           , (λ h → total Bs φ (z .fst) h))
```

<!--en-->
**Lemma** (`graphAt-value`{.Agda}) Let `ψ`{.Agda} be a formula whose constants are the members of `Bs .fst`{.Agda}. If the entry at `x`{.Agda} is its key `keyS Bs ψ`{.Agda} and the entry at `y`{.Agda} is the satisfaction set of the translated formula `mapFo (asConst Bs) ψ`{.Agda}, then `satGraphAt B x y`{.Agda} holds. The value is a set of satisfying environments, not a single truth value.
<!--zh-->
**引理** (`graphAt-value`{.Agda}) 设 `ψ`{.Agda} 是常元为 `Bs .fst`{.Agda} 之成员的公式。若 `x`{.Agda} 处的条目是它的键 `keyS Bs ψ`{.Agda}，`y`{.Agda} 处的条目是翻译后的公式 `mapFo (asConst Bs) ψ`{.Agda} 的满足关系集，则 `satGraphAt B x y`{.Agda} 成立。取值是满足的环境所成的集合，而不是单个真值。
<!--ja-->
**補題** (`graphAt-value`{.Agda}) `ψ`{.Agda} を、定数が `Bs .fst`{.Agda} の要素である論理式とする。`x`{.Agda} の項目がその鍵 `keyS Bs ψ`{.Agda} であり、`y`{.Agda} の項目が翻訳された論理式 `mapFo (asConst Bs) ψ`{.Agda} の充足関係の集合なら、`satGraphAt B x y`{.Agda} が成り立つ。値は充足する環境の集合であり、単一の真理値ではない。
<!--/-->

```agda
  graphAt-value : ∀ {m} (ψ : Formula ⟪ Bs .fst ⟫ m)
                → (lookup x γ) .fst ≡ (keyS Bs ψ) .fst
                → (lookup y γ) .fst ≡ (Sat Bs (mapFo (asConst Bs) ψ)) .fst
                → ⟨ γ ⊨ satGraphAt B x y ⟩♯
```

<!--en-->
**Proof** The reading `graphAt-in`{.Agda} takes a witness of the graph formula under a sheaf existential. The witness has the components of `GraphWitAt`{.Agda}, nested as dependent pairs, and we give them in order, starting with the tag assignment `numν`{.Agda}.
<!--zh-->
**证明** 读法 `graphAt-in`{.Agda} 接收层化存在量化之下图公式的一个见证。见证具有 `GraphWitAt`{.Agda} 的各个分量，它们嵌套成依值对，我们按顺序给出，首先是标签指派 `numν`{.Agda}。
<!--ja-->
**証明** 読解 `graphAt-in`{.Agda} は、層化存在量化の下にあるグラフの論理式の証人を受け取る。証人は `GraphWitAt`{.Agda} の成分を依存対として入れ子にしたものであり、それらを順に与える。最初はタグの割当て `numν`{.Agda} である。
<!--/-->

```agda
  graphAt-value {m} ψ qx qy = graphAt-in B x y γ
    ∣ numν
```

<!--en-->
Then come the tower, the slot of keys, the satisfaction table and the carrier `Bs`{.Agda}, all canonical for the carrier and for the translated formula `φ`{.Agda} defined at the end.
<!--zh-->
接着是环境塔、键的槽位、满足关系表和载体 `Bs`{.Agda}，它们对载体和最后定义的翻译公式 `φ`{.Agda} 都是典范的。
<!--ja-->
次に塔、鍵のスロット、充足関係表、台 `Bs`{.Agda} が続く。いずれも台と、最後に定義する翻訳された論理式 `φ`{.Agda} について正準である。
<!--/-->

```agda
    , (Tower.tower Bs
    , (slot Bs φ
    , (satTable Bs φ
    , (Bs
```

<!--en-->
The carrier equation holds by `refl`{.Agda}. Next come the certificates that the tag entries are the intended numerals, `tgs φ`{.Agda}, and that the tower entry is the tower over `Bs`{.Agda}, `htow φ`{.Agda}.
<!--zh-->
载体的等式由 `refl`{.Agda} 成立。接着是两份证书：标签条目是预期的数码 (`tgs φ`{.Agda})，塔条目是 `Bs`{.Agda} 上的环境塔 (`htow φ`{.Agda})。
<!--ja-->
台の等式は `refl`{.Agda} で成り立つ。次に、タグの項目が意図した数項であること (`tgs φ`{.Agda}) と、塔の項目が `Bs`{.Agda} 上の塔であること (`htow φ`{.Agda}) の証明書が続く。
<!--/-->

```agda
    , (refl
    , (tgs φ
    , (htow φ
```

<!--en-->
The slot of keys is closed under immediate subformulas, by `slotClosed`{.Agda}. This lets the clauses of the table at a compound key consult its entries at the subformulas. The domain of the table is the slot, `hdom φ`{.Agda}.
<!--zh-->
键的槽位对直接子公式封闭，这由 `slotClosed`{.Agda} 给出。这使表在复合公式的键处的子句可以查阅子公式处的条目。表的定义域是槽位，即 `hdom φ`{.Agda}。
<!--ja-->
鍵のスロットは直接の部分式について閉じており、これは `slotClosed`{.Agda} による。これにより、複合論理式の鍵における表の節は、部分式の鍵の項目を参照できる。表の定義域はスロットであり、これが `hdom φ`{.Agda} である。
<!--/-->

```agda
    , (slotClosed Bs φ (Tower.tower Bs ∷ numν f0 ∷ numν f1 ∷ numν f2 ∷ numν f3
         ∷ numν f4 ∷ numν f5 ∷ numν f6 ∷ numν f7 ∷ numν f8 ∷ numν f9 ∷ γ)
    , (hdom φ
```

<!--en-->
The table contains the entry of our key and value. The bridge `keyBridge`{.Agda} identifies the key `keyS Bs ψ`{.Agda} with the key of the translated formula `φ`{.Agda}, and `qx`{.Agda} and `qy`{.Agda} move the canonical entry `entry-in`{.Agda} to the given entries. Finally `SlotHolds.holds`{.Agda} proves that the table meets its specification.
<!--zh-->
表含有我们的键与取值所成的条目。桥接 `keyBridge`{.Agda} 把键 `keyS Bs ψ`{.Agda} 等同于翻译后公式 `φ`{.Agda} 的键，`qx`{.Agda} 与 `qy`{.Agda} 把典范条目 `entry-in`{.Agda} 移到给定的条目。最后 `SlotHolds.holds`{.Agda} 证明这张表满足它的规格。
<!--ja-->
表は、この鍵と値の項目を含む。橋渡し `keyBridge`{.Agda} が鍵 `keyS Bs ψ`{.Agda} を翻訳された論理式 `φ`{.Agda} の鍵と同一視し、`qx`{.Agda} と `qy`{.Agda} が正準な項目 `entry-in`{.Agda} を与えられた項目へ移す。最後に `SlotHolds.holds`{.Agda} が、表がその仕様を満たすことを証明する。
<!--/-->

```agda
    , (subst2 (λ u v → pr u v ∈ᵗ (satTable Bs φ) .fst)
         (sym (qx ∙ keyBridge Bs ψ)) (sym qy) (entry-in Bs φ)
    , SlotHolds.holds Bs Ti Bi Ci Ei NN (fr φ) refl (tgs φ) (htow φ) ψ refl refl)))))))))) ∣♯
```

<!--en-->
Here `φ`{.Agda} is the formula `ψ`{.Agda} regarded in the constructible universe. The map `asConst Bs`{.Agda} equips each constant, a member of `Bs .fst`{.Agda}, with its proof of constructibility, and `mapFo`{.Agda} applies it throughout the formula.
<!--zh-->
这里 `φ`{.Agda} 是置于可构造宇宙中的公式 `ψ`{.Agda}。映射 `asConst Bs`{.Agda} 给每个常元，即 `Bs .fst`{.Agda} 的成员，配上可构造性的证明，`mapFo`{.Agda} 把它作用到整条公式。
<!--ja-->
ここで `φ`{.Agda} は、構成可能宇宙の中で見た論理式 `ψ`{.Agda} である。写像 `asConst Bs`{.Agda} は各定数、すなわち `Bs .fst`{.Agda} の要素に構成可能性の証明を添え、`mapFo`{.Agda} がそれを論理式全体に適用する。
<!--/-->

```agda
    where
    φ : Formula S m
    φ = mapFo (asConst Bs) ψ
```

<!--en-->
**Lemma** (`graphAt-only`{.Agda}) Conversely, if the entry at `x`{.Agda} is the key of `ψ`{.Agda} and `satGraphAt B x y`{.Agda} holds, then the entry at `y`{.Agda} is the satisfaction set of `mapFo (asConst Bs) ψ`{.Agda}.
<!--zh-->
**引理** (`graphAt-only`{.Agda}) 反过来，若 `x`{.Agda} 处的条目是 `ψ`{.Agda} 的键且 `satGraphAt B x y`{.Agda} 成立，则 `y`{.Agda} 处的条目是 `mapFo (asConst Bs) ψ`{.Agda} 的满足关系集。
<!--ja-->
**補題** (`graphAt-only`{.Agda}) 逆に、`x`{.Agda} の項目が `ψ`{.Agda} の鍵で、`satGraphAt B x y`{.Agda} が成り立つなら、`y`{.Agda} の項目は `mapFo (asConst Bs) ψ`{.Agda} の充足関係の集合である。
<!--/-->

```agda
  graphAt-only : ∀ {m} (ψ : Formula ⟪ Bs .fst ⟫ m)
               → (lookup x γ) .fst ≡ (keyS Bs ψ) .fst
               → ⟨ γ ⊨ satGraphAt B x y ⟩♯
               → (lookup y γ) .fst ≡ (Sat Bs (mapFo (asConst Bs) ψ)) .fst
```

<!--en-->
**Proof** The reading `graphAt-out`{.Agda} exposes a witness only under a sheaf existential. The goal is an equation in the hierarchy, whose paths form a proposition, so `recPath`{.Agda} eliminates the existential, and the function `read`{.Agda} handles one witness.
<!--zh-->
**证明** 读法 `graphAt-out`{.Agda} 只在层化存在量化之下给出见证。目标是[层级]{.term-ref #hierarchy}中的等式，[层级]{.term-ref #hierarchy}是集合，所以其路径构成命题，`recPath`{.Agda} 因此可以消去该存在量化，函数 `read`{.Agda} 处理其中的一个见证。
<!--ja-->
**証明** 読解 `graphAt-out`{.Agda} は、層化存在量化の下でしか証人を与えない。目標は階層の中の等式であり、階層は集合なのでそのパスは命題をなす。そこで `recPath`{.Agda} が存在量化を除去でき、関数 `read`{.Agda} が一つの証人を扱う。
<!--/-->

```agda
  graphAt-only {m} ψ qx h =
    recPath ((lookup y γ) .fst) ((Sat Bs (mapFo (asConst Bs) ψ)) .fst) read (graphAt-out B x y γ h)
    where
```

<!--en-->
A witness contains a table `T`{.Agda}, a code domain `C`{.Agda}, a tower `E`{.Agda} and a carrier `b`{.Agda}, with their certificates. The domain `C`{.Agda} need not be the canonical slot. The pinning theorem `SatSoundC.pinned`{.Agda} only needs that `T`{.Agda} meets the table specification over a domain closed under subformulas, and it forces the recorded value of a key of `ψ`{.Agda} in `C`{.Agda} to be the satisfaction set.
<!--zh-->
见证含有表 `T`{.Agda}、码域 `C`{.Agda}、塔 `E`{.Agda} 与载体 `b`{.Agda}，以及它们的证书。码域 `C`{.Agda} 不必是典范的槽位。固定定理 `SatSoundC.pinned`{.Agda} 只要求 `T`{.Agda} 在一个对子公式封闭的码域上满足表规格，它迫使 `ψ`{.Agda} 的键在 `C`{.Agda} 中所记录的取值就是满足关系集。
<!--ja-->
証人は、表 `T`{.Agda}、符号の定義域 `C`{.Agda}、塔 `E`{.Agda}、台 `b`{.Agda} と、それらの証明書を含む。定義域 `C`{.Agda} は標準的なスロットでなくてよい。固定定理 `SatSoundC.pinned`{.Agda} が要求するのは、`T`{.Agda} が部分式について閉じた定義域の上で表の仕様を満たすことだけであり、`C`{.Agda} にある `ψ`{.Agda} の鍵に記録された値が充足関係の集合であることを、それは強制する。
<!--/-->

```agda
    read : GraphWitAt B x y γ → (lookup y γ) .fst ≡ (Sat Bs (mapFo (asConst Bs) ψ)) .fst
    read (ν , (E , (C , (T , (b , (eb , (tg , (hE , (hc , (hd , (ha , h12))))))))))) =
      SatSoundC.pinned Ti Bi Ci Ei NN (ev ν E C T b γ) Bs eb tg hE hc h12
```

<!--en-->
The key lies in the domain `C`{.Agda}: `domAt-out`{.Agda} applied to the table entry `ha`{.Agda} puts the entry at `x`{.Agda} in `C`{.Agda}, and `qx`{.Agda} turns it into the key of `ψ`{.Agda}.
<!--zh-->
键位于码域 `C`{.Agda} 之中：对表中的条目 `ha`{.Agda} 应用 `domAt-out`{.Agda}，把 `x`{.Agda} 处的条目放进 `C`{.Agda}，再由 `qx`{.Agda} 把它变成 `ψ`{.Agda} 的键。
<!--ja-->
鍵は定義域 `C`{.Agda} に属する。表の項目 `ha`{.Agda} に `domAt-out`{.Agda} を適用すると `x`{.Agda} の項目が `C`{.Agda} に入り、`qx`{.Agda} がそれを `ψ`{.Agda} の鍵にする。
<!--/-->

```agda
        ψ (subst (λ u → u ∈ᵗ C .fst) qx
             (domAt-out Ti Ci (ev ν E C T b γ) hd (lookup x γ) (lookup y γ) ha))
```

<!--en-->
The last two arguments are the value `lookup y γ`{.Agda} and the table entry, moved along `qx`{.Agda} to the key of `ψ`{.Agda}. The theorem then returns exactly the required equation.
<!--zh-->
最后两个参数是取值 `lookup y γ`{.Agda} 和表中的条目，后者沿 `qx`{.Agda} 移到 `ψ`{.Agda} 的键。于是定理恰好返回所需的等式。
<!--ja-->
最後の二つの引数は、値 `lookup y γ`{.Agda} と、`qx`{.Agda} に沿って `ψ`{.Agda} の鍵へ移された表の項目である。すると定理はちょうど求める等式を返す。
<!--/-->

```agda
        (lookup y γ)
        (subst (λ u → pr u ((lookup y γ) .fst) ∈ᵗ T .fst) qx ha)
```

</div>
</details>

<!--en-->
## The denotation of a name

Inside the model a name is described by three positions of the environment: the arity `a`{.Agda}, the code `s`{.Agda} of a parameter-free formula and the parameter environment `e`{.Agda}. A fourth position `d`{.Agda} holds the denotation. The denotation is not stored in the name. It is the set of those elements `z`{.Agda} of the carrier `B`{.Agda} for which the environment `e`{.Agda}, extended by `z`{.Agda} as its first variable, satisfies the formula coded by `s`{.Agda}. The condition on a candidate `z`{.Agda}, which sits at the position `zero`{.Agda}, is `DenoteBody`{.Agda}.

**Definition** (`DenoteBody`{.Agda}) The candidate must first belong to the carrier at `B`{.Agda}. The remaining conjuncts bind four auxiliary sets, and each binder moves the positions of the other parameters inward.
<!--zh-->
## 名字的指称

在模型之内，名字由环境的三个位置描述：元数 `a`{.Agda}、无参公式的码 `s`{.Agda} 与参数环境 `e`{.Agda}。第四个位置 `d`{.Agda} 保存指称。指称并不存放在名字之中。它是载体 `B`{.Agda} 中这样一些元素 `z`{.Agda} 所成的集合：把 `z`{.Agda} 作为第一个变元添加到环境 `e`{.Agda} 之前，所得的环境满足 `s`{.Agda} 所编码的公式。对候选元素 `z`{.Agda} (位于位置 `zero`{.Agda}) 的条件是 `DenoteBody`{.Agda}。

**定义** (`DenoteBody`{.Agda}) 候选元素首先必须属于 `B`{.Agda} 处的载体。其余的合取项约束四个辅助集合，每个约束子都把其他参数的位置向内推移。
<!--ja-->
## 名前の表示

モデルの内部では、名前は環境の三つの位置で記述される。アリティ `a`{.Agda}、無パラメータ論理式の符号 `s`{.Agda}、パラメータ環境 `e`{.Agda} である。第四の位置 `d`{.Agda} が表示を保持する。表示は名前の中に格納されてはいない。それは、台 `B`{.Agda} の要素 `z`{.Agda} のうち、`z`{.Agda} を第一の変数として環境 `e`{.Agda} に付け加えた環境が、`s`{.Agda} の符号化する論理式を満たすものの集合である。位置 `zero`{.Agda} にある候補 `z`{.Agda} に対する条件が `DenoteBody`{.Agda} である。

**定義** (`DenoteBody`{.Agda}) 候補はまず `B`{.Agda} の台に属さなければならない。残りの連言項は四つの補助的な集合を束縛し、各束縛子は他のパラメータの位置を内側へずらす。
<!--/-->

```agda
DenoteBody : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S (suc n)
DenoteBody B C s e =
  (var zero ∈̇ var (suc B))
```

<!--en-->
The first existential binds the extended environment `c`{.Agda} and requires `consAtL`{.Agda}: the graph `c`{.Agda} is the environment `e`{.Agda} with `z`{.Agda} added in front. Two binders now precede the original environment, so `e`{.Agda} is shifted by `sh2`{.Agda}. The second existential binds the number `k`{.Agda} of entries of `c`{.Agda}, by `domAt`{.Agda}: `k`{.Agda} is the domain of `c`{.Agda}.
<!--zh-->
第一个存在量词约束扩张后的环境 `c`{.Agda}，并要求 `consAtL`{.Agda}：图 `c`{.Agda} 是在环境 `e`{.Agda} 之前添加 `z`{.Agda} 所得的环境。现在有两个约束子位于原来的环境之前，所以 `e`{.Agda} 用 `sh2`{.Agda} 位移。第二个存在量词约束 `c`{.Agda} 的条目个数 `k`{.Agda}，方法是 `domAt`{.Agda}：`k`{.Agda} 是 `c`{.Agda} 的定义域。
<!--ja-->
第一の存在量化子は拡張された環境 `c`{.Agda} を束縛し、`consAtL`{.Agda} を要求する。グラフ `c`{.Agda} は、環境 `e`{.Agda} の前に `z`{.Agda} を加えたものである。ここで二つの束縛子が元の環境の前にあるので、`e`{.Agda} は `sh2`{.Agda} でずらす。第二の存在量化子は、`domAt`{.Agda} によって `c`{.Agda} の項目の個数 `k`{.Agda} を束縛する。`k`{.Agda} は `c`{.Agda} の定義域である。
<!--/-->

```agda
  ∧̇ ∃̇ ( consAtL zero (suc zero) (sh2 e)
       ∧̇ ∃̇ ( domAt (suc zero) zero
```

<!--en-->
The third existential binds a key. The key must belong to the code set at `C`{.Agda}, shifted by `sh4`{.Agda} because four binders now precede it, and it must be the pair of `k`{.Agda} with the code at `s`{.Agda}. When `C`{.Agda} is the set of all codes over the carrier, this is the key of the formula coded by `s`{.Agda} with `k`{.Agda} variables.
<!--zh-->
第三个存在量词约束一个键。键必须属于 `C`{.Agda} 处的码集 (现在它前面有四个约束子，所以用 `sh4`{.Agda} 位移)，并且必须是 `k`{.Agda} 与 `s`{.Agda} 处的码所成的对。当 `C`{.Agda} 是载体上全体码的集合时，这就是 `s`{.Agda} 所编码的含 `k`{.Agda} 个变元的公式的键。
<!--ja-->
第三の存在量化子は鍵を束縛する。鍵は `C`{.Agda} の符号集合に属さなければならず (その前に四つの束縛子があるので `sh4`{.Agda} でずらす)、`k`{.Agda} と `s`{.Agda} の符号の対でなければならない。`C`{.Agda} が台の上のすべての符号の集合であるとき、これは `s`{.Agda} が符号化する変数 `k`{.Agda} 個の論理式の鍵である。
<!--/-->

```agda
            ∧̇ ∃̇ ( (var zero ∈̇ var (sh4 C))
                 ∧̇ ( prAtL zero (suc zero) (sh4 s)
```

<!--en-->
The last existential binds a value `v`{.Agda} of the satisfaction graph over `B`{.Agda} at this key, with the carrier now five positions away. The final conjunct says that the extended environment `c`{.Agda} belongs to `v`{.Agda}. The value is a set of satisfying environments, not a truth value, so `c`{.Agda} satisfies the formula exactly when it is a member.
<!--zh-->
最后一个存在量词约束满足关系图在此键处于 `B`{.Agda} 上的取值 `v`{.Agda}，此时载体已在五个位置之外。最后的合取项说扩张后的环境 `c`{.Agda} 属于 `v`{.Agda}。取值是满足的环境所成的集合，而不是真值，所以 `c`{.Agda} 满足该公式当且仅当它是成员。
<!--ja-->
最後の存在量化子は、この鍵における `B`{.Agda} 上の充足関係グラフの値 `v`{.Agda} を束縛する。このとき台は五つ分の位置だけ離れている。最後の連言項は、拡張された環境 `c`{.Agda} が `v`{.Agda} に属することを述べる。値は充足する環境の集合であり真理値ではないので、`c`{.Agda} が論理式を満たすのは、それが要素であるときに限る。
<!--/-->

```agda
                   ∧̇ ∃̇ ( satGraphAt (sh5 B) (suc zero) zero
                        ∧̇ (var (suc (suc (suc zero))) ∈̇ var zero) ) ) ) ) )
```

<!--en-->
**Definition** (`NameAt`{.Agda}) The formula `NameAt B C C₀ s a e d`{.Agda} says that the entry at `d`{.Agda} is the denotation of the name given by the arity `a`{.Agda}, the formula code `s`{.Agda} and the parameters `e`{.Agda} over the carrier `B`{.Agda}. Here `C`{.Agda} holds the code set of the carrier and `C₀`{.Agda} the code set of the empty alphabet.
<!--zh-->
**定义** (`NameAt`{.Agda}) 公式 `NameAt B C C₀ s a e d`{.Agda} 说 `d`{.Agda} 处的条目是由元数 `a`{.Agda}、公式的码 `s`{.Agda} 与载体 `B`{.Agda} 上的参数 `e`{.Agda} 给出的名字的指称。这里 `C`{.Agda} 保存载体的码集，`C₀`{.Agda} 保存空字母表的码集。
<!--ja-->
**定義** (`NameAt`{.Agda}) 論理式 `NameAt B C C₀ s a e d`{.Agda} は、`d`{.Agda} の項目が、アリティ `a`{.Agda}、論理式の符号 `s`{.Agda}、台 `B`{.Agda} 上のパラメータ `e`{.Agda} で与えられる名前の表示であることを述べる。ここで `C`{.Agda} は台の符号集合を、`C₀`{.Agda} は空のアルファベットの符号集合を保持する。
<!--/-->

```agda
NameAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n
       → Formula S n
```

<!--en-->
It is a conjunction of four conditions. The code is that of a parameter-free formula with `suc a`{.Agda} variables, `FreeAt C₀ s a`{.Agda}. The arity is a member of `ω`{.Agda}. The parameters form an environment over the domain `a`{.Agda} with values in `B`{.Agda}, `envOverAt e a B`{.Agda}, so the arity fixes how many parameters there are. Finally `extAt`{.Agda} describes `d`{.Agda} by its members: they are exactly the sets that satisfy `DenoteBody`{.Agda}.
<!--zh-->
它是四个条件的合取。码是含 `suc a`{.Agda} 个变元的无参公式的码，即 `FreeAt C₀ s a`{.Agda}。元数是 `ω`{.Agda} 的成员。参数构成定义域为 `a`{.Agda}、取值于 `B`{.Agda} 的环境，即 `envOverAt e a B`{.Agda}，所以元数确定参数的个数。最后 `extAt`{.Agda} 按成员描述 `d`{.Agda}：它的成员恰是满足 `DenoteBody`{.Agda} 的集合。
<!--ja-->
これは四つの条件の連言である。符号は変数 `suc a`{.Agda} 個の無パラメータ論理式の符号であり、これが `FreeAt C₀ s a`{.Agda} である。アリティは `ω`{.Agda} の要素である。パラメータは、定義域が `a`{.Agda} で `B`{.Agda} に値をとる環境をなし、これが `envOverAt e a B`{.Agda} なので、アリティがパラメータの個数を定める。最後に `extAt`{.Agda} が `d`{.Agda} をその要素によって記述する。その要素は、`DenoteBody`{.Agda} を満たす集合にちょうど一致する。
<!--/-->

```agda
NameAt B C C₀ s a e d =
  FreeAt C₀ s a
  ∧̇ ( (var a ∈̇ con ωʟ)
    ∧̇ ( envOverAt e a B ∧̇ extAt d (DenoteBody B C s e) ) )
```

<!--en-->
To introduce `NameAt`{.Agda} we need the data that make the body hold, in unpacked form. This is the type `DenoteOf z`{.Agda} below, together with the introduction and elimination rules of the body.
<!--zh-->
要引入 `NameAt`{.Agda}，需要使公式体成立的数据的展开形式。这就是下面的类型 `DenoteOf z`{.Agda}，以及公式体的引入与消去规则。
<!--ja-->
`NameAt`{.Agda} を導入するには、本体を成り立たせるデータを展開した形で扱う必要がある。それが次の型 `DenoteOf z`{.Agda} であり、本体の導入規則と除去規則が続く。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (B C s e : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`DenoteOf`{.Agda}) For a candidate `z`{.Agda}, the type `DenoteOf z`{.Agda} collects the four witnesses of the body, an extended environment `c`{.Agda}, a number `k`{.Agda}, a key and a value `v`{.Agda}, together with the conditions that they satisfy. It uses no sheaf existential.
<!--zh-->
**定义** (`DenoteOf`{.Agda}) 对候选元素 `z`{.Agda}，类型 `DenoteOf z`{.Agda} 汇集公式体的四个见证，即扩张后的环境 `c`{.Agda}、数 `k`{.Agda}、一个键和一个取值 `v`{.Agda}，以及它们满足的条件。它不使用层化存在量化。
<!--ja-->
**定義** (`DenoteOf`{.Agda}) 候補 `z`{.Agda} に対し、型 `DenoteOf z`{.Agda} は本体の四つの証人、すなわち拡張された環境 `c`{.Agda}、数 `k`{.Agda}、鍵、値 `v`{.Agda} と、それらが満たす条件を集める。層化存在量化は使わない。
<!--/-->

```agda
  DenoteOf : (z : S) → Type (ℓ-suc ℓ)
  DenoteOf z = Σ[ c ∶ S ] Σ[ k ∶ S ] Σ[ key ∶ S ] Σ[ v ∶ S ]
```

<!--en-->
The first two conditions are the satisfactions of the clauses for `c`{.Agda} and `k`{.Agda}: `c`{.Agda} extends the environment `e`{.Agda} by `z`{.Agda}, and `k`{.Agda} is the domain of `c`{.Agda}.
<!--zh-->
前两个条件是关于 `c`{.Agda} 与 `k`{.Agda} 的子句的满足：`c`{.Agda} 是 `e`{.Agda} 添加 `z`{.Agda} 后的扩张，`k`{.Agda} 是 `c`{.Agda} 的定义域。
<!--ja-->
最初の二つの条件は、`c`{.Agda} と `k`{.Agda} についての節の充足である。`c`{.Agda} は `e`{.Agda} を `z`{.Agda} で拡張したものであり、`k`{.Agda} は `c`{.Agda} の定義域である。
<!--/-->

```agda
    ( ⟨ (c ∷ z ∷ γ) ⊨ consAtL zero (suc zero) (sh2 e) ⟩♯
    × ( ⟨ (k ∷ c ∷ z ∷ γ) ⊨ domAt (suc zero) zero ⟩♯
```

<!--en-->
Next the key belongs to the set at `C`{.Agda}, and, as an equation of sets, it is the pair of `k`{.Agda} and the code at `s`{.Agda}.
<!--zh-->
接着，键属于 `C`{.Agda} 处的集合，并且作为集合之间的等式，它是 `k`{.Agda} 与 `s`{.Agda} 处的码所成的对。
<!--ja-->
次に、鍵は `C`{.Agda} の集合に属し、集合の間の等式として、`k`{.Agda} と `s`{.Agda} の符号の対である。
<!--/-->

```agda
      × ( key .fst ∈ᵗ (lookup C γ) .fst
        × ( (key .fst ≡ pr (k .fst) ((lookup s γ) .fst))
```

<!--en-->
Last, `v`{.Agda} is the value that the satisfaction graph assigns to the key, and `c`{.Agda} belongs to it.
<!--zh-->
最后，`v`{.Agda} 是满足关系图赋予这个键的取值，并且 `c`{.Agda} 属于它。
<!--ja-->
最後に、`v`{.Agda} は充足関係グラフがこの鍵に割り当てる値であり、`c`{.Agda} はそれに属する。
<!--/-->

```agda
          × ( ⟨ (v ∷ key ∷ k ∷ c ∷ z ∷ γ) ⊨ satGraphAt (sh5 B) (suc zero) zero ⟩♯
            × c .fst ∈ᵗ v .fst ) ) ) ) )
```

<!--en-->
**Lemma** (`DenoteBody-in`{.Agda}) If `z`{.Agda} belongs to the carrier and a `DenoteOf z`{.Agda} is given, then `z`{.Agda} satisfies the body `DenoteBody B C s e`{.Agda}.
<!--zh-->
**引理** (`DenoteBody-in`{.Agda}) 若 `z`{.Agda} 属于载体且给定了 `DenoteOf z`{.Agda}，则 `z`{.Agda} 满足公式体 `DenoteBody B C s e`{.Agda}。
<!--ja-->
**補題** (`DenoteBody-in`{.Agda}) `z`{.Agda} が台に属し、`DenoteOf z`{.Agda} が与えられているなら、`z`{.Agda} は本体 `DenoteBody B C s e`{.Agda} を満たす。
<!--/-->

```agda
  DenoteBody-in : (z : S) → z .fst ∈ᵗ (lookup B γ) .fst → DenoteOf z
                → ⟨ (z ∷ γ) ⊨ DenoteBody B C s e ⟩♯
```

<!--en-->
**Proof** The carrier membership is the first conjunct. The four witnesses are wrapped by `∣_∣♯`{.Agda}, in the order of the four existential quantifiers. Most conditions are already satisfactions. The exception is the equation for the key, which `prAtL-adequate`{.Agda} converts into a satisfaction of the pairing clause.
<!--zh-->
**证明** 载体成员关系是第一个合取项。四个见证按四个存在量词的次序用 `∣_∣♯`{.Agda} 包装。大多数条件本来就是满足关系。例外是键的等式，由 `prAtL-adequate`{.Agda} 把它转换成配对子句的满足。
<!--ja-->
**証明** 台への所属が最初の連言項である。四つの証人は、四つの存在量化子の順に `∣_∣♯`{.Agda} で包まれる。ほとんどの条件は初めから充足である。例外は鍵の等式で、`prAtL-adequate`{.Agda} がそれを配対の節の充足に変換する。
<!--/-->

```agda
  DenoteBody-in z hz (c , (k , (key , (v , (hc , (hk , (hi , (hp , (hg , hm)))))))))
    = hz , ∣ c , (hc , ∣ k , (hk , ∣ key , (hi
    , ( subst ⟨_⟩♯ (sym (prAtL-adequate zero (suc zero) (sh4 s) (key ∷ k ∷ c ∷ z ∷ γ))) hp
      , ∣ v , (hg , hm) ∣♯ )) ∣♯) ∣♯) ∣♯
```

<!--en-->
**Lemma** (`DenoteBody-out`{.Agda}) Conversely, a satisfaction of the body gives the carrier membership and, under a sheaf existential, a `DenoteOf z`{.Agda}.
<!--zh-->
**引理** (`DenoteBody-out`{.Agda}) 反过来，公式体的满足给出载体成员关系，并在层化存在量化之下给出 `DenoteOf z`{.Agda}。
<!--ja-->
**補題** (`DenoteBody-out`{.Agda}) 逆に、本体の充足は、台への所属と、層化存在量化の下での `DenoteOf z`{.Agda} を与える。
<!--/-->

```agda
  DenoteBody-out : (z : S) → ⟨ (z ∷ γ) ⊨ DenoteBody B C s e ⟩♯
                 → z .fst ∈ᵗ (lookup B γ) .fst × ∥ DenoteOf z ∥♯[ ℓ ]
```

<!--en-->
**Proof** The carrier membership lies outside every existential, so it is available directly. The four witnesses are exposed one by one by `bind♯`{.Agda}, starting with the extended environment `c`{.Agda}.
<!--zh-->
**证明** 载体成员关系位于所有存在量词之外，所以可以直接取得。四个见证由 `bind♯`{.Agda} 逐个展现，首先是扩张后的环境 `c`{.Agda}。
<!--ja-->
**証明** 台への所属はすべての存在量化子の外側にあるので、直接取り出せる。四つの証人は `bind♯`{.Agda} によって一つずつ現れ、最初は拡張された環境 `c`{.Agda} である。
<!--/-->

```agda
  DenoteBody-out z (hz , hc) = hz , bind♯ hc
```

<!--en-->
The next two applications of `bind♯`{.Agda} expose the number `k`{.Agda} and the key, each with the satisfaction of its clause.
<!--zh-->
接下来的两次 `bind♯`{.Agda} 展现数 `k`{.Agda} 和键，各自带着其子句的满足。
<!--ja-->
続く二回の `bind♯`{.Agda} は、数 `k`{.Agda} と鍵を、それぞれの節の充足とともに現す。
<!--/-->

```agda
    (λ { (c , (hc , hk)) → bind♯ hk
      (λ { (k , (hk , hkey)) → bind♯ hkey
        (λ { (key , (hi , (hp , hv))) → map♯
```

<!--en-->
The innermost step uses `map♯`{.Agda}, because the result is again a sheaf existential. It exposes the value `v`{.Agda}, rebuilds the tuple, and turns the satisfaction of the pairing clause back into the equation for the key by `prAtL-adequate`{.Agda}.
<!--zh-->
最内层一步用 `map♯`{.Agda}，因为结果仍是层化存在量化。它展现取值 `v`{.Agda}，重建元组，并由 `prAtL-adequate`{.Agda} 把配对子句的满足变回键的等式。
<!--ja-->
最も内側の段階は、結果がやはり層化存在量化なので `map♯`{.Agda} を用いる。値 `v`{.Agda} を現し、組を作り直し、`prAtL-adequate`{.Agda} によって配対の節の充足を鍵の等式に戻す。
<!--/-->

```agda
          (λ { (v , (hg , hm)) → c , (k , (key , (v , (hc , (hk , (hi
            , ( subst ⟨_⟩♯
                  (prAtL-adequate zero (suc zero) (sh4 s) (key ∷ k ∷ c ∷ z ∷ γ)) hp
              , (hg , hm) ))))))) }) hv }) }) })
```

</div>
</details>

<!--en-->
The introduction rule for `NameAt`{.Agda} takes the proofs of the first three conjuncts and, for the last one, the two pointwise implications that describe the denotation by `extAt`{.Agda}. They carry the data of `DenoteOf`{.Agda} without sheaf existentials, because an introduction rule builds a satisfaction from concrete data.
<!--zh-->
`NameAt`{.Agda} 的引入规则接收前三个合取项的证明，对最后一项则接收借助 `extAt`{.Agda} 描述指称的两个逐点蕴含。它们携带不带层化存在量化的 `DenoteOf`{.Agda} 数据，因为引入规则由具体的数据构造满足关系。
<!--ja-->
`NameAt`{.Agda} の導入規則は、最初の三つの連言項の証明と、最後の項について、`extAt`{.Agda} によって表示を記述する二つの点ごとの含意を受け取る。それらは `DenoteOf`{.Agda} のデータを層化存在量化なしで運ぶ。導入規則は具体的なデータから充足を作るからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (B C C₀ s a e d : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`NameAt-in`{.Agda}) To prove `NameAt B C C₀ s a e d`{.Agda} it suffices to prove its first three conjuncts: the code condition `FreeAt C₀ s a`{.Agda}, the membership of the arity in `ω`{.Agda}, and the fact that `e`{.Agda} is an environment over `a`{.Agda} with values in `B`{.Agda}.
<!--zh-->
**引理** (`NameAt-in`{.Agda}) 要证明 `NameAt B C C₀ s a e d`{.Agda}，只需证明它的前三个合取项：码的条件 `FreeAt C₀ s a`{.Agda}、元数属于 `ω`{.Agda}，以及 `e`{.Agda} 是 `a`{.Agda} 上取值于 `B`{.Agda} 的环境。
<!--ja-->
**補題** (`NameAt-in`{.Agda}) `NameAt B C C₀ s a e d`{.Agda} を証明するには、最初の三つの連言項、すなわち符号の条件 `FreeAt C₀ s a`{.Agda}、アリティが `ω`{.Agda} に属すること、`e`{.Agda} が `a`{.Agda} 上で `B`{.Agda} に値をとる環境であることを示せば十分である。
<!--/-->

```agda
  NameAt-in : ⟨ γ ⊨ FreeAt C₀ s a ⟩♯
            → (lookup a γ) .fst ∈ᵗ ω
            → ⟨ γ ⊨ envOverAt e a B ⟩♯
```

<!--en-->
The last conjunct is replaced by two implications that describe the denotation. A member of the entry at `d`{.Agda} lies in the carrier and comes with a `DenoteOf`{.Agda}, and conversely a member of the carrier with a `DenoteOf`{.Agda} lies in the entry at `d`{.Agda}.
<!--zh-->
最后一个合取项换成描述指称的两个蕴含。`d`{.Agda} 处条目的成员属于载体并带有一份 `DenoteOf`{.Agda}；反过来，载体的成员带有 `DenoteOf`{.Agda} 时属于 `d`{.Agda} 处的条目。
<!--ja-->
最後の連言項は、表示を記述する二つの含意に置き換えられる。`d`{.Agda} の項目の要素は台に属し `DenoteOf`{.Agda} を伴う。逆に、`DenoteOf`{.Agda} を伴う台の要素は `d`{.Agda} の項目に属する。
<!--/-->

```agda
            → ((z : S) → z .fst ∈ᵗ (lookup d γ) .fst
               → z .fst ∈ᵗ (lookup B γ) .fst × DenoteOf B C s e γ z)
            → ((z : S) → z .fst ∈ᵗ (lookup B γ) .fst → DenoteOf B C s e γ z
               → z .fst ∈ᵗ (lookup d γ) .fst)
            → ⟨ γ ⊨ NameAt B C C₀ s a e d ⟩♯
```

<!--en-->
**Proof** The first three conjuncts are used as they are. The last one is `extAt-in-both`{.Agda}, which asks for the two implications between membership in the entry at `d`{.Agda} and satisfaction of the body. The first implication is `DenoteBody-in`{.Agda} applied to the data returned by `into`{.Agda}.
<!--zh-->
**证明** 前三个合取项原样使用。最后一项是 `extAt-in-both`{.Agda}，它要求给出属于 `d`{.Agda} 处条目与满足公式体之间的两个蕴含。第一个蕴含是对 `into`{.Agda} 返回的数据应用 `DenoteBody-in`{.Agda}。
<!--ja-->
**証明** 最初の三つの連言項はそのまま使う。最後の項は `extAt-in-both`{.Agda} であり、`d`{.Agda} の項目への所属と本体の充足の間の二つの含意を要求する。第一の含意は、`into`{.Agda} が返すデータに `DenoteBody-in`{.Agda} を適用したものである。
<!--/-->

```agda
  NameAt-in hf ha he into back =
    hf , (ha , (he , extAt-in-both d (DenoteBody B C s e) γ
      (λ z hz → DenoteBody-in B C s e γ z (into z hz .fst) (into z hz .snd))
```

<!--en-->
For the second implication, `DenoteBody-out`{.Agda} gives the carrier membership and a sheaf existential of the data. The goal, membership in the entry at `d`{.Agda}, is a membership proposition, so `recΩ`{.Agda} eliminates the existential, and `back`{.Agda} finishes each case.
<!--zh-->
对第二个蕴含，`DenoteBody-out`{.Agda} 给出载体成员关系和数据的层化存在量化。目标是属于 `d`{.Agda} 处条目，这是成员关系命题，所以 `recΩ`{.Agda} 消去该存在量化，`back`{.Agda} 完成每一种情形。
<!--ja-->
第二の含意については、`DenoteBody-out`{.Agda} が台への所属とデータの層化存在量化を与える。目標である `d`{.Agda} の項目への所属は帰属命題なので、`recΩ`{.Agda} が存在量化を除去し、`back`{.Agda} が各場合を完成させる。
<!--/-->

```agda
      (λ z h → recΩ (z .fst ∈ (lookup d γ) .fst)
                 (back z (DenoteBody-out B C s e γ z h .fst))
                 (DenoteBody-out B C s e γ z h .snd))))
```

</div>
</details>

<!--en-->
## Comparing two names

Names are compared lexicographically in three stages: first by the code of the formula, in the order of the limit stage, then by arity, and finally by the parameters, in the order of the elements of the set. The formula `≺At`{.Agda} follows these cases. For the codes it applies a relation supplied by a position `R`{.Agda}. For the arities it uses membership of numerals. For the parameters it needs the first position at which two environments differ, which is the formula `LexAt`{.Agda}.

**Definition** (`LexAt`{.Agda}) The formula `LexAt P a e₁ e₂`{.Agda} says that the environments `e₁`{.Agda} and `e₂`{.Agda} first differ at a position below `a`{.Agda}, where the first has the smaller value in the order of parameters at `P`{.Agda}. It begins with a bounded existential over the members `i`{.Agda} of `a`{.Agda}. When `a`{.Agda} is the numeral of an arity, these members are exactly the numerals of the positions of an environment of that length, so no order on indices is needed.
<!--zh-->
## 比较两个名字

名字分三步按字典序比较：先比较公式的码，用极限层上的序；再比较元数；最后比较参数，用集合元素上的序。公式 `≺At`{.Agda} 依照这些情形。对于码，它应用由位置 `R`{.Agda} 提供的关系。对于元数，它使用数码的成员关系。对于参数，它需要两个环境首次相异的位置，这就是公式 `LexAt`{.Agda}。

**定义** (`LexAt`{.Agda}) 公式 `LexAt P a e₁ e₂`{.Agda} 说环境 `e₁`{.Agda} 与 `e₂`{.Agda} 首次相异于 `a`{.Agda} 之下的某个位置，在该位置上第一个环境的取值按 `P`{.Agda} 处的参数序较小。它以一个有界存在量词开头，量词取遍 `a`{.Agda} 的成员 `i`{.Agda}。当 `a`{.Agda} 是某个元数的数码时，这些成员恰是该长度的环境各位置的数码，因此不需要下标上的序。
<!--ja-->
## 二つの名前を比較する

名前は三段階で辞書式に比較される。まず論理式の符号を極限段階の順序で、次にアリティを、最後にパラメータを集合の要素の順序で比べる。論理式 `≺At`{.Agda} はこれらの場合に従う。符号については、位置 `R`{.Agda} が与える関係を適用する。アリティについては、数項の所属を用いる。パラメータについては、二つの環境が最初に異なる位置が必要であり、それが論理式 `LexAt`{.Agda} である。

**定義** (`LexAt`{.Agda}) 論理式 `LexAt P a e₁ e₂`{.Agda} は、環境 `e₁`{.Agda} と `e₂`{.Agda} が `a`{.Agda} の下のある位置で最初に異なり、その位置で第一の環境の値が `P`{.Agda} にあるパラメータの順序で小さいことを述べる。それは `a`{.Agda} の要素 `i`{.Agda} にわたる有界存在量化で始まる。`a`{.Agda} があるアリティの数項であるとき、その要素はその長さの環境の各位置の数項にちょうど一致するので、添字の上の順序は不要である。
<!--/-->

```agda
LexAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
LexAt P a e₁ e₂ =
  ∃̇∈ (var a) (
```

<!--en-->
Inside it, two existentials bind the values `u`{.Agda} and `v`{.Agda} of the two graphs at `i`{.Agda}, expressed by the application formula `appAt`{.Agda}, and a third `appAt`{.Agda} says that the pair of `u`{.Agda} and `v`{.Agda} belongs to the order of parameters at `P`{.Agda}. Three binders now precede the original environment, hence `sh3`{.Agda}.
<!--zh-->
其内部，两个存在量词约束两个图在 `i`{.Agda} 处的取值 `u`{.Agda} 与 `v`{.Agda}，由应用公式 `appAt`{.Agda} 表达；第三个 `appAt`{.Agda} 说 `u`{.Agda} 与 `v`{.Agda} 的对属于 `P`{.Agda} 处的参数序。现在有三个约束子位于原来的环境之前，所以用 `sh3`{.Agda}。
<!--ja-->
その内側では、二つの存在量化子が `i`{.Agda} における二つのグラフの値 `u`{.Agda} と `v`{.Agda} を束縛し、適用の論理式 `appAt`{.Agda} で表される。第三の `appAt`{.Agda} は、`u`{.Agda} と `v`{.Agda} の対が `P`{.Agda} にあるパラメータの順序に属することを述べる。ここで三つの束縛子が元の環境の前にあるので、`sh3`{.Agda} を用いる。
<!--/-->

```agda
    ∃̇ ( ∃̇ ( appAt (sh3 e₁) (suc (suc zero)) (suc zero)
           ∧̇ ( appAt (sh3 e₂) (suc (suc zero)) zero
             ∧̇ ( appAt (sh3 P) (suc zero) zero
```

<!--en-->
Finally, a bounded universal over the earlier positions `j`{.Agda} in `i`{.Agda} requires a common value `x`{.Agda} of the two graphs at `j`{.Agda}, with the environments now five binders away, `sh5`{.Agda}. For the single-valued graphs of parameter environments, a common value means equal parameters. So the formula says: strictly smaller here, equal before.
<!--zh-->
最后，对 `i`{.Agda} 中更早位置 `j`{.Agda} 的有界全称量词要求两个图在 `j`{.Agda} 处有共同的取值 `x`{.Agda}，此时环境已在五个约束子之外，用 `sh5`{.Agda}。对参数环境的单值图而言，共同的取值意味着参数相等。所以这条公式说：此处严格较小，此前相等。
<!--ja-->
最後に、`i`{.Agda} の中の先行する位置 `j`{.Agda} にわたる有界全称量化が、二つのグラフが `j`{.Agda} で共通の値 `x`{.Agda} をもつことを要求する。このとき環境は五つの束縛子の分だけ離れ、`sh5`{.Agda} を用いる。パラメータ環境の一価なグラフでは、共通の値はパラメータが等しいことを意味する。したがって論理式の内容は、この位置では厳密に小さく、それ以前では等しい、である。
<!--/-->

```agda
               ∧̇ ∀̇∈ (var (suc (suc zero))) (
                    ∃̇ ( appAt (sh5 e₁) (suc zero) zero
                      ∧̇ appAt (sh5 e₂) (suc zero) zero ) ) ) ) ) ) )
```

<!--en-->
**Definition** (`≺At`{.Agda}) The formula `≺At R P s₁ a₁ e₁ s₂ a₂ e₂`{.Agda} says that the first name is below the second. Its first disjunct applies the relation at `R`{.Agda} to the codes at `s₁`{.Agda} and `s₂`{.Agda}: the pair of the two codes belongs to the relation. Since the relation is given by a position, the formula does not depend on a particular order of codes.
<!--zh-->
**定义** (`≺At`{.Agda}) 公式 `≺At R P s₁ a₁ e₁ s₂ a₂ e₂`{.Agda} 说第一个名字小于第二个。它的第一个析取项把 `R`{.Agda} 处的关系应用于 `s₁`{.Agda} 与 `s₂`{.Agda} 处的码：两个码的对属于这个关系。关系由位置给出，所以这条公式不依赖某个特定的码序。
<!--ja-->
**定義** (`≺At`{.Agda}) 論理式 `≺At R P s₁ a₁ e₁ s₂ a₂ e₂`{.Agda} は、第一の名前が第二の名前より小さいことを述べる。その第一の選言項は `R`{.Agda} の関係を `s₁`{.Agda} と `s₂`{.Agda} の符号に適用する。すなわち、二つの符号の対がその関係に属する。関係は位置で与えられるので、この論理式は特定の符号の順序に依存しない。
<!--/-->

```agda
≺At : ∀ {n} → Fin n → Fin n
    → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
≺At R P s₁ a₁ e₁ s₂ a₂ e₂ =
      appAt R s₁ s₂
```

<!--en-->
The second disjunct handles equal codes, `s₂ ≐ s₁`{.Agda}, and compares first the arities and then the parameters. Either `a₁ ∈̇ a₂`{.Agda}, which for numerals means that the first arity is smaller, or the arities are equal and `LexAt P a₁ e₁ e₂`{.Agda} settles the comparison.
<!--zh-->
第二个析取项处理码相等的情形 `s₂ ≐ s₁`{.Agda}，先比较元数，再比较参数。或者 `a₁ ∈̇ a₂`{.Agda}，对数码而言这表示第一个元数较小；或者元数相等，由 `LexAt P a₁ e₁ e₂`{.Agda} 决定比较结果。
<!--ja-->
第二の選言項は符号が等しい場合 `s₂ ≐ s₁`{.Agda} を扱い、まずアリティを、次にパラメータを比べる。`a₁ ∈̇ a₂`{.Agda}、これは数項については第一のアリティが小さいことを意味するか、アリティが等しく `LexAt P a₁ e₁ e₂`{.Agda} が比較を決めるかである。
<!--/-->

```agda
  ∨̇ ( (var s₂ ≐ var s₁)
    ∧̇ ( (var a₁ ∈̇ var a₂)
      ∨̇ ( (var a₂ ≐ var a₁) ∧̇ LexAt P a₁ e₁ e₂ ) ) )
```

<!--en-->
To read `LexAt`{.Agda} we describe its content in decoded form. We define the body under the agreement quantifier, the agreement itself and the data `Differs`{.Agda} of a first difference, convert between the formula's form of the agreement and the decoded one, and then prove the two readings.
<!--zh-->
要读出 `LexAt`{.Agda}，我们用解码后的形式描述它的内容。我们定义相符量词之下的公式体、相符本身以及首次相异的数据 `Differs`{.Agda}，在相符的公式形式与解码形式之间转换，然后证明两个读法。
<!--ja-->
`LexAt`{.Agda} を読むために、その内容を復号した形で記述する。一致の量化子の下にある本体、一致そのもの、最初の相違のデータ `Differs`{.Agda} を定義し、一致の論理式の形と復号した形の間を変換し、それから二つの読解を証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (P a e₁ e₂ : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The body under the agreement quantifier requires one value `x`{.Agda} that both graphs take at the position `j`{.Agda}. Five entries `x`{.Agda}, `j`{.Agda}, `v`{.Agda}, `u`{.Agda}, `i`{.Agda} now precede the original environment, so the positions of `e₁`{.Agda} and `e₂`{.Agda} are shifted by `sh5`{.Agda}.
<!--zh-->
相符量词之下的公式体要求有一个值 `x`{.Agda}，两个图在位置 `j`{.Agda} 处都取这个值。现在有五个条目 `x`{.Agda}、`j`{.Agda}、`v`{.Agda}、`u`{.Agda}、`i`{.Agda} 位于原来的环境之前，所以 `e₁`{.Agda} 与 `e₂`{.Agda} 的位置用 `sh5`{.Agda} 位移。
<!--ja-->
一致の量化子の下にある本体は、二つのグラフが位置 `j`{.Agda} で共にとる一つの値 `x`{.Agda} を要求する。ここで五つの項目 `x`{.Agda}、`j`{.Agda}、`v`{.Agda}、`u`{.Agda}、`i`{.Agda} が元の環境の前にあるので、`e₁`{.Agda} と `e₂`{.Agda} の位置は `sh5`{.Agda} でずらす。
<!--/-->

```agda
  private
    Body : Formula S (suc (suc (suc (suc (suc n)))))
    Body = appAt (sh5 e₁) (suc zero) zero ∧̇ appAt (sh5 e₂) (suc zero) zero
```

<!--en-->
**Definition** (`Inner`{.Agda}) With `i`{.Agda}, `u`{.Agda} and `v`{.Agda} fixed, `Inner i u v`{.Agda} records what remains of the formula after its first three binders. The graphs at `e₁`{.Agda} and `e₂`{.Agda} send `i`{.Agda} to `u`{.Agda} and to `v`{.Agda}, and the pair of `u`{.Agda} and `v`{.Agda} lies in the order at `P`{.Agda}. These are still satisfactions of `appAt`{.Agda}.
<!--zh-->
**定义** (`Inner`{.Agda}) 固定 `i`{.Agda}、`u`{.Agda}、`v`{.Agda} 后，`Inner i u v`{.Agda} 记录公式在前三个约束子之后剩下的内容：`e₁`{.Agda} 与 `e₂`{.Agda} 处的图分别把 `i`{.Agda} 送到 `u`{.Agda} 与 `v`{.Agda}，并且 `u`{.Agda} 与 `v`{.Agda} 的对属于 `P`{.Agda} 处的序。这些仍是 `appAt`{.Agda} 的满足。
<!--ja-->
**定義** (`Inner`{.Agda}) `i`{.Agda}、`u`{.Agda}、`v`{.Agda} を固定すると、`Inner i u v`{.Agda} は論理式の最初の三つの束縛子の後に残る内容を記録する。`e₁`{.Agda} と `e₂`{.Agda} のグラフは `i`{.Agda} をそれぞれ `u`{.Agda} と `v`{.Agda} に送り、`u`{.Agda} と `v`{.Agda} の対は `P`{.Agda} の順序に属する。これらはまだ `appAt`{.Agda} の充足である。
<!--/-->

```agda
    Inner : (i u v : S) → Type (ℓ-suc ℓ)
    Inner i u v =
      ⟨ (v ∷ u ∷ i ∷ γ) ⊨ appAt (sh3 e₁) (suc (suc zero)) (suc zero) ⟩♯
      × ( ⟨ (v ∷ u ∷ i ∷ γ) ⊨ appAt (sh3 e₂) (suc (suc zero)) zero ⟩♯
        × ( ⟨ (v ∷ u ∷ i ∷ γ) ⊨ appAt (sh3 P) (suc zero) zero ⟩♯
```

<!--en-->
The last component is the agreement below `i`{.Agda}: for every member `j`{.Agda} of `i`{.Agda}, a sheaf existential of a value `x`{.Agda} that satisfies `Body`{.Agda}.
<!--zh-->
最后一个分量是 `i`{.Agda} 之下的相符：对 `i`{.Agda} 的每个成员 `j`{.Agda}，有满足 `Body`{.Agda} 的取值 `x`{.Agda} 的层化存在量化。
<!--ja-->
最後の成分は `i`{.Agda} の下での一致である。`i`{.Agda} の各要素 `j`{.Agda} について、`Body`{.Agda} を満たす値 `x`{.Agda} の層化存在量化がある。
<!--/-->

```agda
          × ((j : S) → j .fst ∈ᵗ i .fst
             → ∥ Σ[ x ∶ S ] ⟨ (x ∷ j ∷ v ∷ u ∷ i ∷ γ) ⊨ Body ⟩♯ ∥♯[ ℓ ]) ) )
```

<!--en-->
**Definition** (`Agrees`{.Agda}) The same agreement after decoding the two applications: for every member `j`{.Agda} of `i`{.Agda}, there is a value `x`{.Agda} such that the pairs of `j`{.Agda} and `x`{.Agda} belong to both graphs. It records only a common value. The equality of the corresponding parameters is derived in the last section from the single-valuedness of environment graphs.
<!--zh-->
**定义** (`Agrees`{.Agda}) 解码两个应用之后的同一个相符：对 `i`{.Agda} 的每个成员 `j`{.Agda}，存在取值 `x`{.Agda}，使 `j`{.Agda} 与 `x`{.Agda} 的对同时属于两个图。它只记录共同的取值。相应参数的相等，要到最后一节才由环境图的单值性导出。
<!--ja-->
**定義** (`Agrees`{.Agda}) 二つの適用を復号した後の同じ一致である。`i`{.Agda} の各要素 `j`{.Agda} について、`j`{.Agda} と `x`{.Agda} の対が両方のグラフに属するような値 `x`{.Agda} が存在する。これが記録するのは共通の値だけである。対応するパラメータの等しさは、最後の節で環境グラフの一価性から導かれる。
<!--/-->

```agda
  Agrees : (i : S) → Type (ℓ-suc ℓ)
  Agrees i = (j : S) → j .fst ∈ᵗ i .fst
           → ∥ Σ[ x ∶ S ] ( pr (j .fst) (x .fst) ∈ᵗ (lookup e₁ γ) .fst
                          × pr (j .fst) (x .fst) ∈ᵗ (lookup e₂ γ) .fst ) ∥♯[ ℓ ]
```

<!--en-->
**Definition** (`Differs`{.Agda}) The decoded witness of a first difference consists of a position `i`{.Agda} in the arity `a`{.Agda}, values `u`{.Agda} and `v`{.Agda} of the two graphs at `i`{.Agda}, the membership of `i`{.Agda} in `a`{.Agda}, and the membership of the pair of `i`{.Agda} and `u`{.Agda} in the graph at `e₁`{.Agda}.
<!--zh-->
**定义** (`Differs`{.Agda}) 首次相异的解码见证由以下部分组成：元数 `a`{.Agda} 中的位置 `i`{.Agda}，两个图在 `i`{.Agda} 处的取值 `u`{.Agda} 与 `v`{.Agda}，`i`{.Agda} 属于 `a`{.Agda}，以及 `i`{.Agda} 与 `u`{.Agda} 的对属于 `e₁`{.Agda} 处的图。
<!--ja-->
**定義** (`Differs`{.Agda}) 最初の相違の復号された証人は、アリティ `a`{.Agda} の中の位置 `i`{.Agda}、`i`{.Agda} における二つのグラフの値 `u`{.Agda} と `v`{.Agda}、`i`{.Agda} の `a`{.Agda} への所属、そして `i`{.Agda} と `u`{.Agda} の対の `e₁`{.Agda} のグラフへの所属からなる。
<!--/-->

```agda
  Differs : Type (ℓ-suc ℓ)
  Differs = Σ[ i ∶ S ] Σ[ u ∶ S ] Σ[ v ∶ S ]
    ( i .fst ∈ᵗ (lookup a γ) .fst
```

<!--en-->
It also contains the membership of the pair of `i`{.Agda} and `v`{.Agda} in the graph at `e₂`{.Agda}, the membership of the pair of `u`{.Agda} and `v`{.Agda} in the order of parameters at `P`{.Agda}, and `Agrees i`{.Agda}.
<!--zh-->
它还包含 `i`{.Agda} 与 `v`{.Agda} 的对属于 `e₂`{.Agda} 处的图，`u`{.Agda} 与 `v`{.Agda} 的对属于 `P`{.Agda} 处的参数序，以及 `Agrees i`{.Agda}。
<!--ja-->
さらに、`i`{.Agda} と `v`{.Agda} の対の `e₂`{.Agda} のグラフへの所属、`u`{.Agda} と `v`{.Agda} の対の `P`{.Agda} にあるパラメータの順序への所属、そして `Agrees i`{.Agda} を含む。
<!--/-->

```agda
    × ( pr (i .fst) (u .fst) ∈ᵗ (lookup e₁ γ) .fst
      × ( pr (i .fst) (v .fst) ∈ᵗ (lookup e₂ γ) .fst
        × ( pr (u .fst) (v .fst) ∈ᵗ (lookup P γ) .fst × Agrees i ) ) ) )
```

<!--en-->
**Lemma** (`pack`{.Agda}) The agreement component of `Inner`{.Agda} gives `Agrees`{.Agda}. The other components are not used.
<!--zh-->
**引理** (`pack`{.Agda}) `Inner`{.Agda} 的相符分量给出 `Agrees`{.Agda}。其他分量用不到。
<!--ja-->
**補題** (`pack`{.Agda}) `Inner`{.Agda} の一致の成分から `Agrees`{.Agda} が得られる。他の成分は使わない。
<!--/-->

```agda
  private
    pack : (i u v : S) → Inner i u v → Agrees i
    pack i u v (_ , (_ , (_ , hj))) j hj' = map♯
```

<!--en-->
**Proof** For a member `j`{.Agda} of `i`{.Agda}, the hypothesis `hj`{.Agda} gives a sheaf existential of a value `x`{.Agda} with two satisfactions of `appAt`{.Agda}. We map over it with `map♯`{.Agda} and keep `x`{.Agda}. The adequacy theorem `appAt-adequate`{.Agda} turns the first satisfaction, for `e₁`{.Agda}, into membership of the pair in the graph at `e₁`{.Agda}.
<!--zh-->
**证明** 对 `i`{.Agda} 的成员 `j`{.Agda}，假设 `hj`{.Agda} 给出带有两个 `appAt`{.Agda} 满足的取值 `x`{.Agda} 的层化存在量化。我们用 `map♯`{.Agda} 对它作用并保留 `x`{.Agda}。充分性定理 `appAt-adequate`{.Agda} 把第一个满足 (对应 `e₁`{.Agda}) 变成该对属于 `e₁`{.Agda} 处的图。
<!--ja-->
**証明** `i`{.Agda} の要素 `j`{.Agda} について、仮定 `hj`{.Agda} は、二つの `appAt`{.Agda} の充足を伴う値 `x`{.Agda} の層化存在量化を与える。これに `map♯`{.Agda} を施し、`x`{.Agda} を保つ。妥当性定理 `appAt-adequate`{.Agda} が、`e₁`{.Agda} についての第一の充足を、対が `e₁`{.Agda} のグラフに属することに変える。
<!--/-->

```agda
      (λ { (x , (p₁ , p₂)) → x
         , ( subst ⟨_⟩♯
               (appAt-adequate (sh5 e₁) (suc zero) zero (x ∷ j ∷ v ∷ u ∷ i ∷ γ)) p₁
```

<!--en-->
The second satisfaction, for `e₂`{.Agda}, is converted in the same way, and the mapping is applied to the hypothesis at `j`{.Agda}, without choosing a witness.
<!--zh-->
第二个满足 (对应 `e₂`{.Agda}) 以同样的方式转换，映射作用于 `j`{.Agda} 处的假设，而不选取见证。
<!--ja-->
`e₂`{.Agda} についての第二の充足も同じ仕方で変換され、この写像は `j`{.Agda} における仮定に適用される。証人は選ばない。
<!--/-->

```agda
           , subst ⟨_⟩♯
               (appAt-adequate (sh5 e₂) (suc zero) zero (x ∷ j ∷ v ∷ u ∷ i ∷ γ)) p₂ ) })
      (hj j hj')
```

<!--en-->
**Lemma** (`unpack`{.Agda}) Conversely, `Agrees i`{.Agda} gives the agreement clause of `Inner`{.Agda}: for every `j`{.Agda} in `i`{.Agda}, a sheaf existential of a value `x`{.Agda} that satisfies `Body`{.Agda}.
<!--zh-->
**引理** (`unpack`{.Agda}) 反过来，`Agrees i`{.Agda} 给出 `Inner`{.Agda} 的相符子句：对 `i`{.Agda} 中每个 `j`{.Agda}，有满足 `Body`{.Agda} 的取值 `x`{.Agda} 的层化存在量化。
<!--ja-->
**補題** (`unpack`{.Agda}) 逆に、`Agrees i`{.Agda} から `Inner`{.Agda} の一致の節が得られる。`i`{.Agda} の各 `j`{.Agda} について、`Body`{.Agda} を満たす値 `x`{.Agda} の層化存在量化である。
<!--/-->

```agda
    unpack : (i u v : S) → Agrees i
           → (j : S) → j .fst ∈ᵗ i .fst
           → ∥ Σ[ x ∶ S ] ⟨ (x ∷ j ∷ v ∷ u ∷ i ∷ γ) ⊨ Body ⟩♯ ∥♯[ ℓ ]
    unpack i u v hj j hj' = map♯
```

<!--en-->
**Proof** The same adequacy equations are used in the reverse direction. Membership of the pair in the graph at `e₁`{.Agda}, transported along the reversed equation, becomes a satisfaction of the first application.
<!--zh-->
**证明** 同样的充分性等式反向使用。该对属于 `e₁`{.Agda} 处的图，沿反转的等式传输，就成为第一个应用的满足。
<!--ja-->
**証明** 同じ妥当性の等式を逆向きに用いる。対が `e₁`{.Agda} のグラフに属することは、反転した等式に沿って輸送すると、第一の適用の充足になる。
<!--/-->

```agda
      (λ { (x , (p₁ , p₂)) → x
         , ( subst ⟨_⟩♯
               (sym (appAt-adequate (sh5 e₁) (suc zero) zero (x ∷ j ∷ v ∷ u ∷ i ∷ γ))) p₁
```

<!--en-->
The second application is treated in the same way, and `map♯`{.Agda} is applied to the hypothesis at `j`{.Agda}.
<!--zh-->
第二个应用以同样的方式处理，`map♯`{.Agda} 作用于 `j`{.Agda} 处的假设。
<!--ja-->
第二の適用も同様に扱い、`map♯`{.Agda} を `j`{.Agda} における仮定に適用する。
<!--/-->

```agda
           , subst ⟨_⟩♯
               (sym (appAt-adequate (sh5 e₂) (suc zero) zero (x ∷ j ∷ v ∷ u ∷ i ∷ γ))) p₂ ) })
      (hj j hj')
```

<!--en-->
**Lemma** (`LexAt-in`{.Agda}) A first difference gives a satisfaction of `LexAt P a e₁ e₂`{.Agda}.
<!--zh-->
**引理** (`LexAt-in`{.Agda}) 首次相异给出 `LexAt P a e₁ e₂`{.Agda} 的满足。
<!--ja-->
**補題** (`LexAt-in`{.Agda}) 最初の相違から `LexAt P a e₁ e₂`{.Agda} の充足が得られる。
<!--/-->

```agda
  LexAt-in : Differs → ⟨ γ ⊨ LexAt P a e₁ e₂ ⟩♯
```

<!--en-->
**Proof** We wrap the position `i`{.Agda} and the values `u`{.Agda} and `v`{.Agda} in sheaf existentials. The membership `hi`{.Agda} of `i`{.Agda} in the entry at `a`{.Agda} is the condition of the bounded quantifier.
<!--zh-->
**证明** 我们用层化存在量化包装位置 `i`{.Agda} 与取值 `u`{.Agda}、`v`{.Agda}。`i`{.Agda} 属于 `a`{.Agda} 处条目这一事实 `hi`{.Agda} 是有界量词的条件。
<!--ja-->
**証明** 位置 `i`{.Agda} と値 `u`{.Agda}、`v`{.Agda} を層化存在量化で包む。`i`{.Agda} が `a`{.Agda} の項目に属すること `hi`{.Agda} は、有界量化子の条件である。
<!--/-->

```agda
  LexAt-in (i , (u , (v , (hi , (h₁ , (h₂ , (hp , hj)))))))
    = ∣ i , (hi , ∣ u , ∣ v
```

<!--en-->
The memberships of the pairs in the two graphs become satisfactions of the applications, by `appAt-adequate`{.Agda} in the reverse direction, in the extended environment `γ₃`{.Agda}.
<!--zh-->
两个图中对的成员关系，由反向使用的 `appAt-adequate`{.Agda}，在扩张的环境 `γ₃`{.Agda} 中变成应用的满足。
<!--ja-->
二つのグラフへの対の所属は、逆向きに用いた `appAt-adequate`{.Agda} により、拡張された環境 `γ₃`{.Agda} における適用の充足になる。
<!--/-->

```agda
    , ( subst ⟨_⟩♯ (sym (appAt-adequate (sh3 e₁) (suc (suc zero)) (suc zero) γ₃)) h₁
      , ( subst ⟨_⟩♯ (sym (appAt-adequate (sh3 e₂) (suc (suc zero)) zero γ₃)) h₂
```

<!--en-->
The membership of the pair in the order at `P`{.Agda} is converted in the same way, and the agreement below `i`{.Agda} is `unpack i u v hj`{.Agda}.
<!--zh-->
该对属于 `P`{.Agda} 处的序，以同样的方式转换；`i`{.Agda} 之下的相符则是 `unpack i u v hj`{.Agda}。
<!--ja-->
対が `P`{.Agda} の順序に属することも同じ仕方で変換され、`i`{.Agda} の下での一致は `unpack i u v hj`{.Agda} である。
<!--/-->

```agda
        , ( subst ⟨_⟩♯ (sym (appAt-adequate (sh3 P) (suc zero) zero γ₃)) hp
          , unpack i u v hj ) ) ) ∣♯ ∣♯) ∣♯
```

<!--en-->
The extended environment with the three new entries is named `γ₃`{.Agda}.
<!--zh-->
带有三个新条目的扩张环境命名为 `γ₃`{.Agda}。
<!--ja-->
三つの新しい項目をもつ拡張された環境を `γ₃`{.Agda} と名付ける。
<!--/-->

```agda
    where
    γ₃ : Vec S (suc (suc (suc n)))
    γ₃ = v ∷ u ∷ i ∷ γ
```

<!--en-->
**Lemma** (`LexAt-out`{.Agda}) Conversely, a satisfaction of `LexAt P a e₁ e₂`{.Agda} gives a first difference, under a sheaf existential.
<!--zh-->
**引理** (`LexAt-out`{.Agda}) 反过来，`LexAt P a e₁ e₂`{.Agda} 的满足在层化存在量化之下给出首次相异。
<!--ja-->
**補題** (`LexAt-out`{.Agda}) 逆に、`LexAt P a e₁ e₂`{.Agda} の充足は、層化存在量化の下で最初の相違を与える。
<!--/-->

```agda
  LexAt-out : ⟨ γ ⊨ LexAt P a e₁ e₂ ⟩♯ → ∥ Differs ∥♯[ ℓ ]
```

<!--en-->
**Proof** The three nested sheaf existentials are eliminated by `bind♯`{.Agda}, in the functions `atIndex`{.Agda}, `atFirst`{.Agda} and `atSecond`{.Agda}, which are defined from the inside out. The innermost step `atValue`{.Agda} builds the difference.
<!--zh-->
**证明** 三重嵌套的层化存在量化由 `bind♯`{.Agda} 逐重消去，用到函数 `atIndex`{.Agda}、`atFirst`{.Agda} 与 `atSecond`{.Agda}，它们由内向外定义。最内层的一步 `atValue`{.Agda} 构造相异的数据。
<!--ja-->
**証明** 入れ子になった三つの層化存在量化は `bind♯`{.Agda} で除去され、そのために関数 `atIndex`{.Agda}、`atFirst`{.Agda}、`atSecond`{.Agda} が内側から外側へ順に定義される。最も内側の段階 `atValue`{.Agda} が相違を構成する。
<!--/-->

```agda
  LexAt-out h = bind♯ h atIndex
    where
```

<!--en-->
The function `atValue`{.Agda} receives a position `i`{.Agda} with its membership `hi`{.Agda} in the entry at `a`{.Agda}, values `u`{.Agda} and `v`{.Agda}, and the `Inner`{.Agda} data. It returns the difference with the same `i`{.Agda}, `u`{.Agda}, `v`{.Agda} and `hi`{.Agda}.
<!--zh-->
函数 `atValue`{.Agda} 接收位置 `i`{.Agda} 及其属于 `a`{.Agda} 处条目的证明 `hi`{.Agda}、取值 `u`{.Agda} 与 `v`{.Agda}，以及 `Inner`{.Agda} 的数据。它返回带有同样的 `i`{.Agda}、`u`{.Agda}、`v`{.Agda} 与 `hi`{.Agda} 的相异数据。
<!--ja-->
関数 `atValue`{.Agda} は、位置 `i`{.Agda} と、それが `a`{.Agda} の項目に属することの証明 `hi`{.Agda}、値 `u`{.Agda} と `v`{.Agda}、そして `Inner`{.Agda} のデータを受け取る。同じ `i`{.Agda}、`u`{.Agda}、`v`{.Agda}、`hi`{.Agda} をもつ相違を返す。
<!--/-->

```agda
    atValue : (i u v : S) → i .fst ∈ᵗ (lookup a γ) .fst → Inner i u v → Differs
    atValue i u v hi h@(h₁ , (h₂ , (hp , _))) = i , (u , (v
      , ( hi
```

<!--en-->
The first two satisfactions of `appAt`{.Agda} become memberships of the pairs in the two graphs, by `appAt-adequate`{.Agda}.
<!--zh-->
`appAt`{.Agda} 的前两个满足，由 `appAt-adequate`{.Agda} 变成对属于两个图。
<!--ja-->
`appAt`{.Agda} の最初の二つの充足は、`appAt-adequate`{.Agda} により、対が二つのグラフに属することになる。
<!--/-->

```agda
        , ( subst ⟨_⟩♯
              (appAt-adequate (sh3 e₁) (suc (suc zero)) (suc zero) (v ∷ u ∷ i ∷ γ)) h₁
          , ( subst ⟨_⟩♯
                (appAt-adequate (sh3 e₂) (suc (suc zero)) zero (v ∷ u ∷ i ∷ γ)) h₂
```

<!--en-->
The third becomes the membership of the pair in the order at `P`{.Agda}, and `pack`{.Agda} converts the agreement clause.
<!--zh-->
第三个变成该对属于 `P`{.Agda} 处的序，`pack`{.Agda} 转换相符子句。
<!--ja-->
第三のものは対が `P`{.Agda} の順序に属することになり、`pack`{.Agda} が一致の節を変換する。
<!--/-->

```agda
            , ( subst ⟨_⟩♯
                  (appAt-adequate (sh3 P) (suc zero) zero (v ∷ u ∷ i ∷ γ)) hp
              , pack i u v h ) ) ) ) ))
```

<!--en-->
The function `atSecond`{.Agda} receives an actual value `v`{.Agda} and wraps the difference built by `atValue`{.Agda} with `∣_∣♯`{.Agda}.
<!--zh-->
函数 `atSecond`{.Agda} 接收一个实际的取值 `v`{.Agda}，并用 `∣_∣♯`{.Agda} 包装 `atValue`{.Agda} 构造的相异数据。
<!--ja-->
関数 `atSecond`{.Agda} は実際の値 `v`{.Agda} を受け取り、`atValue`{.Agda} が構成した相違を `∣_∣♯`{.Agda} で包む。
<!--/-->

```agda
    atSecond : (i u : S) → i .fst ∈ᵗ (lookup a γ) .fst
             → Σ[ v ∶ S ] Inner i u v → ∥ Differs ∥♯[ ℓ ]
    atSecond i u hi (v , h) = ∣ atValue i u v hi h ∣♯
```

<!--en-->
The function `atFirst`{.Agda} receives an actual `u`{.Agda} and eliminates the sheaf existential over `v`{.Agda} with `bind♯`{.Agda} and `atSecond`{.Agda}.
<!--zh-->
函数 `atFirst`{.Agda} 接收一个实际的 `u`{.Agda}，并用 `bind♯`{.Agda} 与 `atSecond`{.Agda} 消去关于 `v`{.Agda} 的层化存在量化。
<!--ja-->
関数 `atFirst`{.Agda} は実際の `u`{.Agda} を受け取り、`bind♯`{.Agda} と `atSecond`{.Agda} で `v`{.Agda} についての層化存在量化を除去する。
<!--/-->

```agda
    atFirst : (i : S) → i .fst ∈ᵗ (lookup a γ) .fst
            → Σ[ u ∶ S ] ∥ Σ[ v ∶ S ] Inner i u v ∥♯[ ℓ ] → ∥ Differs ∥♯[ ℓ ]
    atFirst i hi (u , h) = bind♯ h (atSecond i u hi)
```

<!--en-->
The function `atIndex`{.Agda} receives an actual position `i`{.Agda}, its membership in the entry at `a`{.Agda} and the sheaf existential over `u`{.Agda}, and passes them to `atFirst`{.Agda}.
<!--zh-->
函数 `atIndex`{.Agda} 接收一个实际的位置 `i`{.Agda}、它属于 `a`{.Agda} 处条目的证明，以及关于 `u`{.Agda} 的层化存在量化，并把它们交给 `atFirst`{.Agda}。
<!--ja-->
関数 `atIndex`{.Agda} は実際の位置 `i`{.Agda}、それが `a`{.Agda} の項目に属することの証明、`u`{.Agda} についての層化存在量化を受け取り、それらを `atFirst`{.Agda} に渡す。
<!--/-->

```agda
    atIndex : Σ[ i ∶ S ] ( i .fst ∈ᵗ (lookup a γ) .fst
                         × ∥ Σ[ u ∶ S ] ∥ Σ[ v ∶ S ] Inner i u v ∥♯[ ℓ ] ∥♯[ ℓ ] )
            → ∥ Differs ∥♯[ ℓ ]
    atIndex (i , (hi , h)) = bind♯ h (atFirst i hi)
```

</div>
</details>

<!--en-->
The formula `≺At`{.Agda} has the three cases of the order of names. Their decoded form is `Below`{.Agda}, a sum over the cases, and we prove that `≺At`{.Agda} holds exactly when `Below`{.Agda} does, with the relation at `R`{.Agda} and the order of parameters at `P`{.Agda} still arbitrary.
<!--zh-->
公式 `≺At`{.Agda} 含有名字次序的三种情形。它们的解码形式是 `Below`{.Agda}，即按情形取的和；我们证明 `≺At`{.Agda} 成立当且仅当 `Below`{.Agda} 成立，这里 `R`{.Agda} 处的关系和 `P`{.Agda} 处的参数序仍是任意的。
<!--ja-->
論理式 `≺At`{.Agda} は名前の順序の三つの場合をもつ。その復号した形が `Below`{.Agda}、すなわち場合ごとの直和であり、`≺At`{.Agda} が成り立つことと `Below`{.Agda} が成り立つことが同値であることを示す。このとき `R`{.Agda} の関係と `P`{.Agda} のパラメータの順序は任意のままである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (R P s₁ a₁ e₁ s₂ a₂ e₂ : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Below`{.Agda}) The first case is that the pair of the two codes belongs to the relation at `R`{.Agda}.
<!--zh-->
**定义** (`Below`{.Agda}) 第一种情形是两个码的对属于 `R`{.Agda} 处的关系。
<!--ja-->
**定義** (`Below`{.Agda}) 第一の場合は、二つの符号の対が `R`{.Agda} の関係に属することである。
<!--/-->

```agda
  Below : Type (ℓ-suc ℓ)
  Below = (pr ((lookup s₁ γ) .fst) ((lookup s₂ γ) .fst) ∈ᵗ (lookup R γ) .fst)
```

<!--en-->
In the second case the codes are equal, in the orientation `s₂ ≡ s₁`{.Agda} that the formula uses, and the first arity is a member of the second, that is, smaller.
<!--zh-->
第二种情形是码相等 (取公式所用的方向 `s₂ ≡ s₁`{.Agda})，并且第一个元数属于第二个元数，也就是较小。
<!--ja-->
第二の場合は、符号が論理式の用いる向き `s₂ ≡ s₁`{.Agda} で等しく、第一のアリティが第二のアリティの要素である、すなわち小さい場合である。
<!--/-->

```agda
        ⊎ ( ((lookup s₂ γ) .fst ≡ (lookup s₁ γ) .fst)
          × ( ((lookup a₁ γ) .fst ∈ᵗ (lookup a₂ γ) .fst)
```

<!--en-->
In the third case the codes and the arities are equal, and the parameter environments first differ in the sense of `Differs`{.Agda}.
<!--zh-->
第三种情形是码与元数都相等，并且参数环境按 `Differs`{.Agda} 的意义首次相异。
<!--ja-->
第三の場合は、符号とアリティが等しく、パラメータ環境が `Differs`{.Agda} の意味で最初に異なる場合である。
<!--/-->

```agda
            ⊎ ( ((lookup a₂ γ) .fst ≡ (lookup a₁ γ) .fst)
              × Differs P a₁ e₁ e₂ γ ) ) )
```

<!--en-->
**Lemma** (`≺At-in`{.Agda}) Each case of `Below`{.Agda} gives a satisfaction of `≺At`{.Agda}.
<!--zh-->
**引理** (`≺At-in`{.Agda}) `Below`{.Agda} 的每种情形都给出 `≺At`{.Agda} 的满足。
<!--ja-->
**補題** (`≺At-in`{.Agda}) `Below`{.Agda} の各場合から `≺At`{.Agda} の充足が得られる。
<!--/-->

```agda
  ≺At-in : Below → ⟨ γ ⊨ ≺At R P s₁ a₁ e₁ s₂ a₂ e₂ ⟩♯
```

<!--en-->
**Proof** In the first case `appAt-adequate`{.Agda} turns the membership of the pair into a satisfaction of the application, which we place in the left disjunct.
<!--zh-->
**证明** 在第一种情形中，`appAt-adequate`{.Agda} 把该对的成员关系变成应用的满足，我们把它放入左析取项。
<!--ja-->
**証明** 第一の場合は、`appAt-adequate`{.Agda} が対の所属を適用の充足に変え、それを左の選言項に入れる。
<!--/-->

```agda
  ≺At-in (inl h) =
    ∣ inl (subst ⟨_⟩♯ (sym (appAt-adequate R s₁ s₂ γ)) h) ∣♯
```

<!--en-->
In the second case the equation of codes and the membership of the arities are used as they are.
<!--zh-->
在第二种情形中，码的等式与元数的成员关系原样使用。
<!--ja-->
第二の場合は、符号の等式とアリティの所属をそのまま用いる。
<!--/-->

```agda
  ≺At-in (inr (q , inl h)) = ∣ inr (q , ∣ inl h ∣♯) ∣♯
```

<!--en-->
In the third case the difference is turned into a satisfaction of `LexAt`{.Agda} by `LexAt-in`{.Agda}.
<!--zh-->
在第三种情形中，由 `LexAt-in`{.Agda} 把相异数据变成 `LexAt`{.Agda} 的满足。
<!--ja-->
第三の場合は、`LexAt-in`{.Agda} が相違を `LexAt`{.Agda} の充足に変える。
<!--/-->

```agda
  ≺At-in (inr (q , inr (q' , h))) =
    ∣ inr (q , ∣ inr (q' , LexAt-in P a₁ e₁ e₂ γ h) ∣♯) ∣♯
```

<!--en-->
**Lemma** (`≺At-out`{.Agda}) Conversely, a satisfaction of `≺At`{.Agda} gives `Below`{.Agda}, under a sheaf existential.
<!--zh-->
**引理** (`≺At-out`{.Agda}) 反过来，`≺At`{.Agda} 的满足在层化存在量化之下给出 `Below`{.Agda}。
<!--ja-->
**補題** (`≺At-out`{.Agda}) 逆に、`≺At`{.Agda} の充足は、層化存在量化の下で `Below`{.Agda} を与える。
<!--/-->

```agda
  ≺At-out : ⟨ γ ⊨ ≺At R P s₁ a₁ e₁ s₂ a₂ e₂ ⟩♯ → ∥ Below ∥♯[ ℓ ]
```

<!--en-->
**Proof** The disjunctions of the formula are sheaf existentials. The function `bind♯`{.Agda} eliminates the outer one with `outer`{.Agda}, which separates the case of the code relation from the case of equal codes.
<!--zh-->
**证明** 公式的析取是层化存在量化。函数 `bind♯`{.Agda} 用 `outer`{.Agda} 消去外层的一个，它把码关系的情形与码相等的情形分开。
<!--ja-->
**証明** 論理式の選言は層化存在量化である。関数 `bind♯`{.Agda} が外側の選言を `outer`{.Agda} で除去し、`outer`{.Agda} は符号の関係の場合と符号が等しい場合を分ける。
<!--/-->

```agda
  ≺At-out h = bind♯ h outer
    where
```

<!--en-->
The function `inner`{.Agda} handles equal codes. It receives the equation of the codes and the inner disjunction as a sum: the arity case, or equal arities with a satisfaction of `LexAt`{.Agda}.
<!--zh-->
函数 `inner`{.Agda} 处理码相等的情形。它接收码的等式，以及作为和出现的内层析取：元数情形，或元数相等并带有 `LexAt`{.Agda} 的满足。
<!--ja-->
関数 `inner`{.Agda} は符号が等しい場合を扱う。符号の等式と、直和として現れる内側の選言、すなわちアリティの場合、またはアリティが等しく `LexAt`{.Agda} の充足を伴う場合を受け取る。
<!--/-->

```agda
    inner : ((lookup s₂ γ) .fst ≡ (lookup s₁ γ) .fst)
          → ((lookup a₁ γ) .fst ∈ᵗ (lookup a₂ γ) .fst)
          ⊎ ( ((lookup a₂ γ) .fst ≡ (lookup a₁ γ) .fst)
            × ⟨ γ ⊨ LexAt P a₁ e₁ e₂ ⟩♯ )
          → ∥ Below ∥♯[ ℓ ]
```

<!--en-->
The arity case is immediate. In the parameter case `LexAt-out`{.Agda} gives `Differs`{.Agda} under a sheaf existential, which `map♯`{.Agda} places into `Below`{.Agda}.
<!--zh-->
元数情形是直接的。在参数情形中，`LexAt-out`{.Agda} 在层化存在量化之下给出 `Differs`{.Agda}，`map♯`{.Agda} 把它放入 `Below`{.Agda}。
<!--ja-->
アリティの場合は直ちに従う。パラメータの場合は、`LexAt-out`{.Agda} が層化存在量化の下で `Differs`{.Agda} を与え、`map♯`{.Agda} がそれを `Below`{.Agda} に入れる。
<!--/-->

```agda
    inner q (inl h) = ∣ inr (q , inl h) ∣♯
    inner q (inr (q' , h)) =
      map♯ (λ u → inr (q , inr (q' , u))) (LexAt-out P a₁ e₁ e₂ γ h)
```

<!--en-->
The function `outer`{.Agda} receives the outer disjunction as a sum: a satisfaction of the application of `R`{.Agda}, or an equation of the codes with the satisfaction of the inner disjunction.
<!--zh-->
函数 `outer`{.Agda} 接收作为和出现的外层析取：`R`{.Agda} 的应用的满足，或者码的等式连同内层析取的满足。
<!--ja-->
関数 `outer`{.Agda} は、直和として現れる外側の選言、すなわち `R`{.Agda} の適用の充足、または符号の等式と内側の選言の充足を受け取る。
<!--/-->

```agda
    outer : ⟨ γ ⊨ appAt R s₁ s₂ ⟩♯
          ⊎ ( ((lookup s₂ γ) .fst ≡ (lookup s₁ γ) .fst)
            × ⟨ γ ⊨ ( (var a₁ ∈̇ var a₂)
                    ∨̇ ( (var a₂ ≐ var a₁) ∧̇ LexAt P a₁ e₁ e₂ ) ) ⟩♯ )
          → ∥ Below ∥♯[ ℓ ]
```

<!--en-->
In the first case `appAt-adequate`{.Agda} turns the application into the membership of the pair. In the second `bind♯`{.Agda} eliminates the inner disjunction with `inner`{.Agda}.
<!--zh-->
第一种情形中，`appAt-adequate`{.Agda} 把应用变成该对的成员关系。第二种情形中，`bind♯`{.Agda} 用 `inner`{.Agda} 消去内层析取。
<!--ja-->
第一の場合は、`appAt-adequate`{.Agda} が適用を対の所属に変える。第二の場合は、`bind♯`{.Agda} が内側の選言を `inner`{.Agda} で除去する。
<!--/-->

```agda
    outer (inl h) = ∣ inl (subst ⟨_⟩♯ (appAt-adequate R s₁ s₂ γ) h) ∣♯
    outer (inr (q , h)) = bind♯ h (inner q)
```

</div>
</details>

<!--en-->
## Least names and steps

A name is least when no other name with the same denotation is below it. To say this we compare a name with a competitor. To compare two least names in one formula we quantify over two names at once: six existential quantifiers bind the code, the arity and the parameter environment of each. Counted from the innermost binder, the positions are fixed. The first name has the positions `s6a`{.Agda}, `a6a`{.Agda} and `e6a`{.Agda}, from its code to its parameter environment.
<!--zh-->
## 最小名字与步

一个名字是最小的，当且仅当指称相同的其他名字都不小于它。要表达这一点，我们把名字与竞争者比较。为了在一条公式中比较两个最小名字，我们同时对两个名字量化：六个存在量词依次约束每个名字的码、元数与参数环境。从最内层的约束子数起，这些位置是固定的。第一个名字的位置是 `s6a`{.Agda}、`a6a`{.Agda} 与 `e6a`{.Agda}，从它的码到它的参数环境。
<!--ja-->
## 最小の名前と一歩

名前が最小であるとは、同じ表示をもつ他の名前がそれより小さくないことである。これを述べるために、名前を競合する名前と比較する。二つの最小の名前を一つの論理式で比較するには、二つの名前に同時に量化する。六つの存在量化子が、それぞれの名前の符号、アリティ、パラメータ環境を束縛する。最も内側の束縛子から数えると、位置は定まっている。第一の名前の位置は、符号からパラメータ環境の順に `s6a`{.Agda}、`a6a`{.Agda}、`e6a`{.Agda} である。
<!--/-->

```agda
private
  s6a a6a e6a s6b a6b e6b : ∀ {n} → Fin (suc (suc (suc (suc (suc (suc n))))))
  s6a = suc (suc (suc (suc (suc zero))))
  a6a = suc (suc (suc (suc zero)))
```

<!--en-->
The second name occupies the three innermost positions: `s6b`{.Agda}, `a6b`{.Agda} and `e6b`{.Agda}, with the parameter environment `e6b`{.Agda} at `zero`{.Agda}.
<!--zh-->
第二个名字占据最内层的三个位置：`s6b`{.Agda}、`a6b`{.Agda} 与 `e6b`{.Agda}，参数环境 `e6b`{.Agda} 位于 `zero`{.Agda}。
<!--ja-->
第二の名前は最も内側の三つの位置 `s6b`{.Agda}、`a6b`{.Agda}、`e6b`{.Agda} を占め、パラメータ環境 `e6b`{.Agda} は `zero`{.Agda} にある。
<!--/-->

```agda
  e6a = suc (suc (suc zero))
  s6b = suc (suc zero)
  a6b = suc zero
  e6b = zero
```

<!--en-->
**Definition** (`LeastNameAt`{.Agda}) The formula `LeastNameAt R P B C C₀ s a e d`{.Agda} is a conjunction. Its first conjunct says that the name given by `s`{.Agda}, `a`{.Agda} and `e`{.Agda} is a name of the entry at `d`{.Agda}, that is, `NameAt B C C₀ s a e d`{.Agda}.
<!--zh-->
**定义** (`LeastNameAt`{.Agda}) 公式 `LeastNameAt R P B C C₀ s a e d`{.Agda} 是一个合取。它的第一个合取项说由 `s`{.Agda}、`a`{.Agda}、`e`{.Agda} 给出的名字是 `d`{.Agda} 处条目的名字，即 `NameAt B C C₀ s a e d`{.Agda}。
<!--ja-->
**定義** (`LeastNameAt`{.Agda}) 論理式 `LeastNameAt R P B C C₀ s a e d`{.Agda} は連言である。第一の連言項は、`s`{.Agda}、`a`{.Agda}、`e`{.Agda} が与える名前が `d`{.Agda} の項目の名前であること、すなわち `NameAt B C C₀ s a e d`{.Agda} を述べる。
<!--/-->

```agda
LeastNameAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n
            → Fin n → Fin n → Fin n → Fin n → Formula S n
LeastNameAt R P B C C₀ s a e d =
  NameAt B C C₀ s a e d
```

<!--en-->
The second conjunct says that no competing name is below it. Three universal quantifiers bind the code, the arity and the parameters of a competitor, so the original positions are shifted by `sh3`{.Agda} and the competitor sits at the positions `suc (suc zero)`{.Agda}, `suc zero`{.Agda} and `zero`{.Agda}. If the competitor is a name of the same set `d`{.Agda}, it must not be below our name in the sense of `≺At`{.Agda}. The formula expresses minimality. It does not select a least name.
<!--zh-->
第二个合取项说没有竞争的名字小于它。三个全称量词约束竞争者的码、元数与参数，所以原来的位置用 `sh3`{.Agda} 位移，竞争者位于位置 `suc (suc zero)`{.Agda}、`suc zero`{.Agda} 与 `zero`{.Agda}。若竞争者是同一个集合 `d`{.Agda} 的名字，它按 `≺At`{.Agda} 就不能小于我们的名字。这条公式表达的是最小性，并不选出一个最小名字。
<!--ja-->
第二の連言項は、競合する名前がそれより小さくないことを述べる。三つの全称量化子が競合する名前の符号、アリティ、パラメータを束縛するので、元の位置は `sh3`{.Agda} でずらし、競合する名前は位置 `suc (suc zero)`{.Agda}、`suc zero`{.Agda}、`zero`{.Agda} にある。競合する名前が同じ集合 `d`{.Agda} の名前なら、それは `≺At`{.Agda} の意味でこの名前より小さくてはならない。この論理式が表すのは最小性であり、最小の名前を選ぶことはしない。
<!--/-->

```agda
  ∧̇ ∀̇ (∀̇ (∀̇ ( NameAt (sh3 B) (sh3 C) (sh3 C₀)
                      (suc (suc zero)) (suc zero) zero (sh3 d)
             ⇒̇ ¬̇ (≺At (sh3 R) (sh3 P) (suc (suc zero)) (suc zero) zero
                        (sh3 s) (sh3 a) (sh3 e)) )))
```

<!--en-->
**Lemma** (`exists-map`{.Agda}) To eliminate several nested sheaf existentials in turn, we apply a function that produces a sheaf existential under one. If every witness `x`{.Agda} with a proof of `B x`{.Agda} gives a sheaf existential of `C x`{.Agda}, then a sheaf existential of `Σ A B`{.Agda} gives one of `Σ A C`{.Agda}. The proof eliminates the outer existential with `bind♯`{.Agda} and keeps the witness with `map♯`{.Agda}.
<!--zh-->
**引理** (`exists-map`{.Agda}) 要依次消去几重嵌套的层化存在量化，我们在一重之下作用一个产生层化存在量化的函数。若每个见证 `x`{.Agda} 连同 `B x`{.Agda} 的证明都给出 `C x`{.Agda} 的层化存在量化，则 `Σ A B`{.Agda} 的层化存在量化给出 `Σ A C`{.Agda} 的层化存在量化。证明用 `bind♯`{.Agda} 消去外层存在量化，并用 `map♯`{.Agda} 保留见证。
<!--ja-->
**補題** (`exists-map`{.Agda}) 入れ子になった複数の層化存在量化を順に除去するために、層化存在量化を生む関数を一つの存在量化の下で適用する。各証人 `x`{.Agda} と `B x`{.Agda} の証明が `C x`{.Agda} の層化存在量化を与えるなら、`Σ A B`{.Agda} の層化存在量化から `Σ A C`{.Agda} の層化存在量化が得られる。証明は `bind♯`{.Agda} で外側の存在量化を除去し、`map♯`{.Agda} で証人を保つ。
<!--/-->

```agda
private
  exists-map : {A : Type (ℓ-suc ℓ)} {B C : A → Type (ℓ-suc ℓ)}
             → ((x : A) → B x → ∥ C x ∥♯[ ℓ ])
             → ∥ Σ A B ∥♯[ ℓ ] → ∥ Σ A C ∥♯[ ℓ ]
  exists-map f t = bind♯ t (λ { (x , h) → map♯ (x ,_) (f x h) })
```

<!--en-->
**Definition** (`∃₆`{.Agda}) The abbreviation `∃₆ φ`{.Agda} binds the six free variables of `φ`{.Agda} by six existential quantifiers.
<!--zh-->
**定义** (`∃₆`{.Agda}) 缩写 `∃₆ φ`{.Agda} 用六个存在量词约束 `φ`{.Agda} 的六个自由变元。
<!--ja-->
**定義** (`∃₆`{.Agda}) 略記 `∃₆ φ`{.Agda} は、`φ`{.Agda} の六つの自由変数を六つの存在量化子で束縛する。
<!--/-->

```agda
∃₆ : ∀ {n} → Formula S (suc (suc (suc (suc (suc (suc n)))))) → Formula S n
∃₆ φ = ∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ φ)))))
```

<!--en-->
Reading `∃₆ φ`{.Agda} means exposing all six witnesses at once. We state the content of the formula as a Σ-type and prove the two readings.
<!--zh-->
读出 `∃₆ φ`{.Agda} 就是一次展现全部六个见证。我们把公式的内容写成 Σ 类型，并证明两个读法。
<!--ja-->
`∃₆ φ`{.Agda} を読むとは、六つの証人を一度にすべて現すことである。論理式の内容を Σ 型として述べ、二つの読解を証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (φ : Formula S (suc (suc (suc (suc (suc (suc n))))))) (γ : Vec S n)
         where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Six`{.Agda}) The type `Six`{.Agda} consists of six constructible sets and a satisfaction of `φ`{.Agda} in the environment extended by them, in the order of the binders, the last one innermost.
<!--zh-->
**定义** (`Six`{.Agda}) 类型 `Six`{.Agda} 由六个可构造集合，以及 `φ`{.Agda} 在被它们扩张的环境中的满足组成，次序与约束子相同，最后一个在最内层。
<!--ja-->
**定義** (`Six`{.Agda}) 型 `Six`{.Agda} は、六つの構成可能集合と、それらで拡張された環境における `φ`{.Agda} の充足からなる。順序は束縛子の順で、最後のものが最も内側にある。
<!--/-->

```agda
  Six : Type (ℓ-suc ℓ)
  Six = Σ[ s₁ ∶ S ] Σ[ k₁ ∶ S ] Σ[ p₁ ∶ S ] Σ[ s₂ ∶ S ] Σ[ k₂ ∶ S ] Σ[ p₂ ∶ S ]
          ⟨ (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) ⊨ φ ⟩♯
```

<!--en-->
**Lemma** (`∃₆-in`{.Agda}) Six witnesses and a satisfaction of `φ`{.Agda} give a satisfaction of `∃₆ φ`{.Agda}: each witness is wrapped by `∣_∣♯`{.Agda}.
<!--zh-->
**引理** (`∃₆-in`{.Agda}) 六个见证连同 `φ`{.Agda} 的满足给出 `∃₆ φ`{.Agda} 的满足：每个见证都用 `∣_∣♯`{.Agda} 包装。
<!--ja-->
**補題** (`∃₆-in`{.Agda}) 六つの証人と `φ`{.Agda} の充足から `∃₆ φ`{.Agda} の充足が得られる。各証人を `∣_∣♯`{.Agda} で包む。
<!--/-->

```agda
  ∃₆-in : Six → ⟨ γ ⊨ ∃₆ φ ⟩♯
  ∃₆-in (s₁ , (k₁ , (p₁ , (s₂ , (k₂ , (p₂ , h)))))) =
    ∣ s₁ , ∣ k₁ , ∣ p₁ , ∣ s₂ , ∣ k₂ , ∣ p₂ , h ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯
```

<!--en-->
**Lemma** (`∃₆-out`{.Agda}) Conversely, a satisfaction of `∃₆ φ`{.Agda} gives `Six`{.Agda} under a sheaf existential. The first five existentials are peeled off by `exists-map`{.Agda}, one for each binder.
<!--zh-->
**引理** (`∃₆-out`{.Agda}) 反过来，`∃₆ φ`{.Agda} 的满足在层化存在量化之下给出 `Six`{.Agda}。前五个存在量词由 `exists-map`{.Agda} 逐个剥去，每个约束子一次。
<!--ja-->
**補題** (`∃₆-out`{.Agda}) 逆に、`∃₆ φ`{.Agda} の充足は、層化存在量化の下で `Six`{.Agda} を与える。最初の五つの存在量化子は、束縛子ごとに一回ずつ `exists-map`{.Agda} で剥がされる。
<!--/-->

```agda
  ∃₆-out : ⟨ γ ⊨ ∃₆ φ ⟩♯ → ∥ Six ∥♯[ ℓ ]
  ∃₆-out = exists-map (λ s₁ →
    exists-map (λ k₁ →
```

<!--en-->
The sixth is already of the required form, so `map♯`{.Agda} with the identity finishes the proof.
<!--zh-->
第六个已是所需的形式，所以用恒等映射的 `map♯`{.Agda} 即可完成证明。
<!--ja-->
第六のものはすでに求める形をしているので、恒等写像による `map♯`{.Agda} が証明を完成させる。
<!--/-->

```agda
      exists-map (λ p₁ →
        exists-map (λ s₂ →
          exists-map (λ k₂ → map♯ (λ p → p))))))
```

</div>
</details>

<!--en-->
**Definition** (`StepBody`{.Agda}) The body of the step formula speaks about the two names bound at the six positions. The first is a least name of the set at `x`{.Agda}.
<!--zh-->
**定义** (`StepBody`{.Agda}) 步公式的公式体谈论在六个位置上被约束的两个名字。第一个是 `x`{.Agda} 处集合的最小名字。
<!--ja-->
**定義** (`StepBody`{.Agda}) 一歩の論理式の本体は、六つの位置で束縛された二つの名前について述べる。第一の名前は `x`{.Agda} の集合の最小の名前である。
<!--/-->

```agda
StepBody : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n
         → Formula S (suc (suc (suc (suc (suc (suc n))))))
StepBody R P B C C₀ x y =
    LeastNameAt (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀) s6a a6a e6a (sh6 x)
```

<!--en-->
The second is a least name of the set at `y`{.Agda}, and the first is below the second in the sense of `≺At`{.Agda}. So the body says that the canonical name of `x`{.Agda} precedes the canonical name of `y`{.Agda}. All other positions are shifted by `sh6`{.Agda}.
<!--zh-->
第二个是 `y`{.Agda} 处集合的最小名字，并且第一个按 `≺At`{.Agda} 小于第二个。于是公式体说 `x`{.Agda} 的典范名字先于 `y`{.Agda} 的典范名字。其余所有位置都用 `sh6`{.Agda} 位移。
<!--ja-->
第二の名前は `y`{.Agda} の集合の最小の名前であり、第一の名前は `≺At`{.Agda} の意味で第二の名前より小さい。したがって本体は、`x`{.Agda} の正準な名前が `y`{.Agda} の正準な名前に先行することを述べる。他のすべての位置は `sh6`{.Agda} でずらす。
<!--/-->

```agda
  ∧̇ ( LeastNameAt (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀) s6b a6b e6b (sh6 y)
    ∧̇ ≺At (sh6 R) (sh6 P) s6a a6a e6a s6b a6b e6b )
```

<!--en-->
**Definition** (`StepAt`{.Agda}) Binding the six entries existentially gives the step formula `StepAt R P B C C₀ x y`{.Agda}: some least name of `x`{.Agda} is below some least name of `y`{.Agda}.
<!--zh-->
**定义** (`StepAt`{.Agda}) 用存在量词约束这六个条目，得到步公式 `StepAt R P B C C₀ x y`{.Agda}：`x`{.Agda} 的某个最小名字小于 `y`{.Agda} 的某个最小名字。
<!--ja-->
**定義** (`StepAt`{.Agda}) 六つの項目を存在量化で束縛すると、一歩の論理式 `StepAt R P B C C₀ x y`{.Agda} が得られる。`x`{.Agda} のある最小の名前が `y`{.Agda} のある最小の名前より小さい、という内容である。
<!--/-->

```agda
StepAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n
       → Formula S n
StepAt R P B C C₀ x y = ∃₆ (StepBody R P B C C₀ x y)
```

<!--en-->
The readings of `StepAt`{.Agda} are the readings of `∃₆`{.Agda} at the body `StepBody`{.Agda}.
<!--zh-->
`StepAt`{.Agda} 的读法就是 `∃₆`{.Agda} 在公式体 `StepBody`{.Agda} 处的读法。
<!--ja-->
`StepAt`{.Agda} の読解は、本体 `StepBody`{.Agda} における `∃₆`{.Agda} の読解である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (R P B C C₀ x y : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`StepOf`{.Agda}) The content of the step formula is `Six`{.Agda} at `StepBody`{.Agda}: the six entries of two names, with the statements that they are least names and that the first is below the second.
<!--zh-->
**定义** (`StepOf`{.Agda}) 步公式的内容是 `StepBody`{.Agda} 处的 `Six`{.Agda}：两个名字的六个条目，以及它们是最小名字、第一个小于第二个的陈述。
<!--ja-->
**定義** (`StepOf`{.Agda}) 一歩の論理式の内容は、`StepBody`{.Agda} における `Six`{.Agda} である。二つの名前の六つの項目と、それらが最小の名前であり第一が第二より小さいという主張からなる。
<!--/-->

```agda
  StepOf : Type (ℓ-suc ℓ)
  StepOf = Six (StepBody R P B C C₀ x y) γ
```

<!--en-->
**Lemma** (`StepAt-in`{.Agda}) Six witnesses and a proof of the body give a satisfaction of `StepAt`{.Agda}. This is `∃₆-in`{.Agda}.
<!--zh-->
**引理** (`StepAt-in`{.Agda}) 六个见证连同公式体的证明给出 `StepAt`{.Agda} 的满足。这就是 `∃₆-in`{.Agda}。
<!--ja-->
**補題** (`StepAt-in`{.Agda}) 六つの証人と本体の証明から `StepAt`{.Agda} の充足が得られる。これは `∃₆-in`{.Agda} である。
<!--/-->

```agda
  StepAt-in : StepOf → ⟨ γ ⊨ StepAt R P B C C₀ x y ⟩♯
  StepAt-in = ∃₆-in (StepBody R P B C C₀ x y) γ
```

<!--en-->
**Lemma** (`StepAt-out`{.Agda}) A satisfaction of `StepAt`{.Agda} gives `StepOf`{.Agda} under a sheaf existential. This is `∃₆-out`{.Agda}.
<!--zh-->
**引理** (`StepAt-out`{.Agda}) `StepAt`{.Agda} 的满足在层化存在量化之下给出 `StepOf`{.Agda}。这就是 `∃₆-out`{.Agda}。
<!--ja-->
**補題** (`StepAt-out`{.Agda}) `StepAt`{.Agda} の充足は、層化存在量化の下で `StepOf`{.Agda} を与える。これは `∃₆-out`{.Agda} である。
<!--/-->

```agda
  StepAt-out : ⟨ γ ⊨ StepAt R P B C C₀ x y ⟩♯ → ∥ StepOf ∥♯[ ℓ ]
  StepAt-out = ∃₆-out (StepBody R P B C C₀ x y) γ
```

</div>
</details>

<!--en-->
## Adequacy of the order of names

So far `≺At`{.Agda} has been compared only with its decoded cases `Below`{.Agda}. It remains to compare it with the order of the meta-level names, defined for a constructible set `A`{.Agda} and a strict well-order `w`{.Agda} of its elements. In an environment a name is represented by its code, by the numeral of its arity and by the graph of its parameters, and the orders of codes and of parameters are represented by sets of pairs. We prove that a name below another in the meta-level order gives a satisfaction of `≺At`{.Agda} for the entries that represent them (`order-in`{.Agda}), and that a satisfaction of `≺At`{.Agda} gives, under a sheaf existential, the meta-level order (`order-out`{.Agda}). The module `Adequacy`{.Agda} fixes the set `A`{.Agda}, a proof `pA`{.Agda} that it is constructible and the order `w`{.Agda}.
<!--zh-->
## 名字次序的充分性

到目前为止，`≺At`{.Agda} 只与它的解码情形 `Below`{.Agda} 作过比较。还需要把它与元层名字的次序比较，这个次序是为可构造集合 `A`{.Agda} 及其元素上的严格良序 `w`{.Agda} 而定义的。在环境中，名字由它的码、元数的数码以及参数的图来表示，码的次序与参数的次序则由对的集合来表示。我们证明：按元层次序一个名字小于另一个名字，就给出表示它们的条目满足 `≺At`{.Agda} (`order-in`{.Agda})；而 `≺At`{.Agda} 的满足在层化存在量化之下给出元层次序 (`order-out`{.Agda})。模块 `Adequacy`{.Agda} 固定集合 `A`{.Agda}、它可构造的证明 `pA`{.Agda} 与次序 `w`{.Agda}。
<!--ja-->
## 名前の順序の妥当性

ここまでは、`≺At`{.Agda} を復号した場合 `Below`{.Agda} とだけ比べてきた。残るのは、メタレベルの名前の順序との比較である。この順序は、構成可能集合 `A`{.Agda} とその要素の上の狭義整列順序 `w`{.Agda} に対して定義される。環境の中では、名前はその符号、アリティの数項、パラメータのグラフで表され、符号の順序とパラメータの順序は対の集合で表される。メタレベルの順序である名前が別の名前より小さければ、それらを表す項目について `≺At`{.Agda} の充足が得られること (`order-in`{.Agda})、そして `≺At`{.Agda} の充足から、層化存在量化の下でメタレベルの順序が得られること (`order-out`{.Agda}) を証明する。モジュール `Adequacy`{.Agda} は、集合 `A`{.Agda}、それが構成可能であることの証明 `pA`{.Agda}、順序 `w`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Adequacy (A : V♯) (pA : ⟨ isL A ⟩) (w : SWO♯ ⟪ A ⟫) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
A name `t`{.Agda} has an arity `arity t`{.Agda}, a vector of parameters `params t`{.Agda} and a code `codeOf t`{.Agda}. Names are compared by `_≺ₙ_`{.Agda}: first the codes, then the arities, and then the parameter vectors by `_≺ᵥ_`{.Agda}, which is defined by recursion on the vectors. The order of parameters taken from `w`{.Agda} is written `_≺ₚ_`{.Agda}.
<!--zh-->
名字 `t`{.Agda} 有元数 `arity t`{.Agda}、参数向量 `params t`{.Agda} 与码 `codeOf t`{.Agda}。名字按 `_≺ₙ_`{.Agda} 比较：先比较码，再比较元数，最后用 `_≺ᵥ_`{.Agda} 比较参数向量，后者对向量递归定义。取自 `w`{.Agda} 的参数序记作 `_≺ₚ_`{.Agda}。
<!--ja-->
名前 `t`{.Agda} は、アリティ `arity t`{.Agda}、パラメータのベクトル `params t`{.Agda}、符号 `codeOf t`{.Agda} をもつ。名前は `_≺ₙ_`{.Agda} で比較される。まず符号を、次にアリティを、最後にパラメータのベクトルを、ベクトルについての再帰で定義された `_≺ᵥ_`{.Agda} で比べる。`w`{.Agda} から得られるパラメータの順序を `_≺ₚ_`{.Agda} と書く。
<!--/-->

```agda
  private module NM = Naming A w

  open NM using ( Name; arity; params; codeOf; _≺ᵥ_; _≺ₙ_ )
  open SWO♯ w using () renaming ( _<∙_ to _≺ₚ_ )
```

<!--en-->
**Definition** (`Lex`{.Agda}) The formula `LexAt`{.Agda} describes a first difference of two parameter vectors by a position. `Lex p q`{.Agda} is the corresponding description for vectors of equal length: there is a position `i`{.Agda} where `p`{.Agda} is strictly below `q`{.Agda} in `_≺ₚ_`{.Agda}, and at every earlier position the entries are equal. We prove that it is equivalent to the recursive order `_≺ᵥ_`{.Agda}.
<!--zh-->
**定义** (`Lex`{.Agda}) 公式 `LexAt`{.Agda} 用位置描述两个参数向量的首次相异。`Lex p q`{.Agda} 是对等长向量的相应描述：存在位置 `i`{.Agda}，在该位置上 `p`{.Agda} 按 `_≺ₚ_`{.Agda} 严格小于 `q`{.Agda}，而在更早的每个位置上两者的条目相等。我们证明它与递归定义的次序 `_≺ᵥ_`{.Agda} 等价。
<!--ja-->
**定義** (`Lex`{.Agda}) 論理式 `LexAt`{.Agda} は、二つのパラメータのベクトルの最初の相違を位置で記述する。`Lex p q`{.Agda} は、等しい長さのベクトルに対する対応する記述である。位置 `i`{.Agda} が存在し、そこで `p`{.Agda} は `_≺ₚ_`{.Agda} で `q`{.Agda} より厳密に小さく、それより前のすべての位置では項目が等しい。これが再帰的に定義された順序 `_≺ᵥ_`{.Agda} と同値であることを示す。
<!--/-->

```agda
  Lex : ∀ {k} → Vec ⟪ A ⟫ k → Vec ⟪ A ⟫ k → Type (ℓ-suc ℓ)
  Lex {k} p q = Σ[ i ∶ Fin k ]
    ( (lookup i p ≺ₚ lookup i q)
    × ((j : Fin k) → toℕ j < toℕ i → lookup j p ≡ lookup j q) )
```

<!--en-->
**Lemma** (`lex-vec`{.Agda}) A first difference gives the recursive order. We argue by induction on the vectors. If the difference is at the first position, `p ≺ᵥ q`{.Agda} holds by its first disjunct.
<!--zh-->
**引理** (`lex-vec`{.Agda}) 首次相异给出递归定义的次序。我们对向量归纳。若相异发生在第一个位置，则 `p ≺ᵥ q`{.Agda} 由它的第一个析取项成立。
<!--ja-->
**補題** (`lex-vec`{.Agda}) 最初の相違から再帰的に定義された順序が得られる。ベクトルについての帰納法による。相違が最初の位置にあれば、`p ≺ᵥ q`{.Agda} は第一の選言項により成り立つ。
<!--/-->

```agda
  lex-vec : ∀ {k} (p q : Vec ⟪ A ⟫ k) → Lex p q → p ≺ᵥ q
  lex-vec (x ∷ p) (y ∷ q) (zero  , (h , _)) = inl h
```

<!--en-->
If the difference is at a later position, the first entries are equal, by the agreement hypothesis at `zero`{.Agda}, and the tails are compared by the induction hypothesis, with the position and the agreement shifted by one.
<!--zh-->
若相异发生在更后的位置，则由相符假设在 `zero`{.Agda} 处的取值，第一个条目相等，尾部按归纳假设比较，位置与相符假设都移动一位。
<!--ja-->
相違がそれより後の位置にあれば、`zero`{.Agda} における一致の仮定により最初の項目は等しく、尾部は帰納法の仮定で比較される。このとき位置と一致の仮定は一つずれる。
<!--/-->

```agda
  lex-vec (x ∷ p) (y ∷ q) (suc i , (h , ag)) =
    inr (ag zero (suc-≤-suc zero-≤) , lex-vec p q (i , (h , λ j hj → ag (suc j) (suc-≤-suc hj))))
```

<!--en-->
**Lemma** (`vec-lex`{.Agda}) Conversely, the recursive order gives a first difference. For empty vectors the order is empty. If the first entries are ordered, the difference is at the position `zero`{.Agda}, and there is no earlier position.
<!--zh-->
**引理** (`vec-lex`{.Agda}) 反过来，递归定义的次序给出首次相异。对空向量，该次序是空的。若第一个条目有序，则相异发生在位置 `zero`{.Agda}，并且没有更早的位置。
<!--ja-->
**補題** (`vec-lex`{.Agda}) 逆に、再帰的に定義された順序から最初の相違が得られる。空のベクトルでは順序は空である。最初の項目が順序づけられていれば、相違は位置 `zero`{.Agda} にあり、それより前の位置はない。
<!--/-->

```agda
  vec-lex : ∀ {k} (p q : Vec ⟪ A ⟫ k) → p ≺ᵥ q → Lex p q
  vec-lex []      []      h = ⊥*-rec h
  vec-lex (x ∷ p) (y ∷ q) (inl h) = zero , (h , λ j hj → ⊥₀-rec (¬-<-zero hj))
```

<!--en-->
If the first entries are equal, the first difference of the tails, one position further, gives the first difference of the whole vectors. The strict inequality is the one of the tails, and the agreement at earlier positions is the function `step`{.Agda}.
<!--zh-->
若第一个条目相等，则尾部的首次相异再后移一位，就是整个向量的首次相异。严格不等式取自尾部，更早位置上的相符由函数 `step`{.Agda} 给出。
<!--ja-->
最初の項目が等しければ、尾部の最初の相違を一つ後ろにずらしたものが、ベクトル全体の最初の相違になる。厳密な不等式は尾部のものであり、それより前の位置での一致は関数 `step`{.Agda} が与える。
<!--/-->

```agda
  vec-lex (x ∷ p) (y ∷ q) (inr (e , h)) = suc (vec-lex p q h .fst)
    , ( vec-lex p q h .snd .fst
      , step )
    where
```

<!--en-->
The function `step`{.Agda} proves the agreement at all earlier positions.
<!--zh-->
函数 `step`{.Agda} 证明所有更早位置上的相符。
<!--ja-->
関数 `step`{.Agda} は、それより前のすべての位置での一致を証明する。
<!--/-->

```agda
    step : (j : Fin (suc _)) → toℕ j < suc (toℕ (vec-lex p q h .fst))
         → lookup j (x ∷ p) ≡ lookup j (y ∷ q)
```

<!--en-->
At the position `zero`{.Agda} the entries are equal by `e`{.Agda}. At a later position `suc j`{.Agda}, the agreement for the tails applies, after `pred-≤-pred`{.Agda} lowers the bound.
<!--zh-->
在位置 `zero`{.Agda}，条目由 `e`{.Agda} 相等。在更后的位置 `suc j`{.Agda}，在 `pred-≤-pred`{.Agda} 降低界之后，尾部的相符适用。
<!--ja-->
位置 `zero`{.Agda} では項目は `e`{.Agda} により等しい。それより後の位置 `suc j`{.Agda} では、`pred-≤-pred`{.Agda} が上界を下げた後、尾部の一致が適用できる。
<!--/-->

```agda
    step zero    _  = e
    step (suc j) hj = vec-lex p q h .snd .snd j (pred-≤-pred hj)
```

<!--en-->
The order of codes is the order `limitOrder`{.Agda} of the limit stage, which we write `_≺ˡ_`{.Agda}.
<!--zh-->
码的次序是极限层上的次序 `limitOrder`{.Agda}，我们把它记作 `_≺ˡ_`{.Agda}。
<!--ja-->
符号の順序は極限段階の順序 `limitOrder`{.Agda} であり、これを `_≺ˡ_`{.Agda} と書く。
<!--/-->

```agda
  open SWO♯ limitOrder using () renaming ( _<∙_ to _≺ˡ_ )
```

<!--en-->
Parameters are elements of the small presentation `⟪ A ⟫`{.Agda} of `A`{.Agda}. The embedding `ix`{.Agda} sends such an element to its set in the hierarchy. The environments in the model are built from these sets.
<!--zh-->
参数是 `A`{.Agda} 的小呈现 `⟪ A ⟫`{.Agda} 的元素。嵌入 `ix`{.Agda} 把这样的元素送到它在[层级]{.term-ref #hierarchy}中的集合。模型中的环境由这些集合构成。
<!--ja-->
パラメータは `A`{.Agda} の小さな提示 `⟪ A ⟫`{.Agda} の要素である。埋め込み `ix`{.Agda} は、そのような要素を階層の中のその集合へ送る。モデルの中の環境はこれらの集合から作られる。
<!--/-->

```agda
  ix : ⟪ A ⟫ → V♯
  ix m = ⟪ A ⟫↪ m
```

<!--en-->
A member of `A`{.Agda} is constructible by transitivity of `isL`{.Agda}, since `A`{.Agda} is. So `ixL`{.Agda} gives an element of `S`{.Agda}, which can serve as a witness.
<!--zh-->
因为 `A`{.Agda} 可构造，由 `isL`{.Agda} 的传递性，`A`{.Agda} 的成员也可构造。于是 `ixL`{.Agda} 给出 `S`{.Agda} 的元素，它可以充当见证。
<!--ja-->
`A`{.Agda} が構成可能なので、`isL`{.Agda} の推移性により `A`{.Agda} の要素も構成可能である。したがって `ixL`{.Agda} は `S`{.Agda} の要素を与え、これは証人として使える。
<!--/-->

```agda
  ixL : ⟪ A ⟫ → S
  ixL m = ix m , isL-trans (member A m) pA
```

<!--en-->
The environment of a name `t`{.Agda} is the graph of the family `pfam t`{.Agda}, which sends a position to the set of the parameter at that position.
<!--zh-->
名字 `t`{.Agda} 的环境是族 `pfam t`{.Agda} 的图，该族把位置送到该位置上参数的集合。
<!--ja-->
名前 `t`{.Agda} の環境は族 `pfam t`{.Agda} のグラフであり、この族は位置を、その位置のパラメータの集合へ送る。
<!--/-->

```agda
  pfam : (t : Name) → Fin (arity t) → V♯
  pfam t i = ix (lookup i (params t))
```

<!--en-->
The embedding is injective, by `↪-inj`{.Agda}. So `ix-inj`{.Agda} turns equal sets of parameters back into equal parameters.
<!--zh-->
嵌入是单射的，由 `↪-inj`{.Agda} 得出。于是 `ix-inj`{.Agda} 把相等的参数集合变回相等的参数。
<!--ja-->
埋め込みは `↪-inj`{.Agda} により単射である。したがって `ix-inj`{.Agda} は、等しいパラメータの集合を等しいパラメータに戻す。
<!--/-->

```agda
  ix-inj : (u v : ⟪ A ⟫) → ix u ≡ ix v → u ≡ v
  ix-inj u v = ↪-inj {v = A}
```

<!--en-->
To say that a set in the model represents the order of codes or the order of parameters, we need hypotheses, and the module `Keys`{.Agda} collects them. The sets `Rs`{.Agda} and `Ps`{.Agda} represent the two orders by pairs. A pair of codes lies in `Rs`{.Agda} exactly when the codes are ordered by `_≺ˡ_`{.Agda}, as `Rrep`{.Agda} and `Rfill`{.Agda} say. A pair of the sets of two parameters lies in `Ps`{.Agda} exactly when the parameters are ordered by `_≺ₚ_`{.Agda}, as `Prep`{.Agda} and `Pfill`{.Agda} say.
<!--zh-->
要说模型中的一个集合表示码的次序或参数的次序，需要若干假设，模块 `Keys`{.Agda} 把它们收集在一起。集合 `Rs`{.Agda} 与 `Ps`{.Agda} 用对来表示两个次序。一个码的对属于 `Rs`{.Agda}，当且仅当这两个码按 `_≺ˡ_`{.Agda} 有序，这由 `Rrep`{.Agda} 与 `Rfill`{.Agda} 说明。两个参数的集合所成的对属于 `Ps`{.Agda}，当且仅当这两个参数按 `_≺ₚ_`{.Agda} 有序，这由 `Prep`{.Agda} 与 `Pfill`{.Agda} 说明。
<!--ja-->
モデルの中の集合が符号の順序やパラメータの順序を表すと言うには仮定が必要であり、モジュール `Keys`{.Agda} がそれらを集める。集合 `Rs`{.Agda} と `Ps`{.Agda} は二つの順序を対で表す。符号の対が `Rs`{.Agda} に属するのは、二つの符号が `_≺ˡ_`{.Agda} で順序づけられているときに限り、これを `Rrep`{.Agda} と `Rfill`{.Agda} が述べる。二つのパラメータの集合の対が `Ps`{.Agda} に属するのは、二つのパラメータが `_≺ₚ_`{.Agda} で順序づけられているときに限り、これを `Prep`{.Agda} と `Pfill`{.Agda} が述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Keys (Rs Ps : S)
              (Rrep : (u v : Limit) → pr (u .fst) (v .fst) ∈ᵗ Rs .fst → u ≺ˡ v)
              (Rfill : (u v : Limit) → u ≺ˡ v → pr (u .fst) (v .fst) ∈ᵗ Rs .fst)
              (Prep : (u v : ⟪ A ⟫) → pr (ix u) (ix v) ∈ᵗ Ps .fst → u ≺ₚ v)
              (Pfill : (u v : ⟪ A ⟫) → u ≺ₚ v → pr (ix u) (ix v) ∈ᵗ Ps .fst)
              where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The two lemmas about parameters work in an environment `γ`{.Agda} for two names `t₁`{.Agda} and `t₂`{.Agda}. The entry at `P`{.Agda} is the set `Ps`{.Agda} that represents the order of parameters, by `qP`{.Agda}.
<!--zh-->
关于参数的两条引理在环境 `γ`{.Agda} 中针对两个名字 `t₁`{.Agda} 与 `t₂`{.Agda} 进行。`P`{.Agda} 处的条目是表示参数序的集合 `Ps`{.Agda}，由 `qP`{.Agda} 给出。
<!--ja-->
パラメータについての二つの補題は、二つの名前 `t₁`{.Agda} と `t₂`{.Agda} について環境 `γ`{.Agda} で行う。`P`{.Agda} の項目は、パラメータの順序を表す集合 `Ps`{.Agda} であり、これが `qP`{.Agda} である。
<!--/-->

```agda
    module _ {n : ℕ} (P a₁ e₁ e₂ : Fin n) (γ : Vec S n) (t₁ t₂ : Name)
             (qP : (lookup P γ) .fst ≡ Ps .fst)
```

<!--en-->
The entry at `a₁`{.Agda} is the numeral of the arity of `t₁`{.Agda}, by `qa`{.Agda}, and the arities of the two names are equal, by `qk`{.Agda}. This is the situation of the third case of the order of names.
<!--zh-->
`a₁`{.Agda} 处的条目是 `t₁`{.Agda} 的元数的数码 (`qa`{.Agda})，两个名字的元数相等 (`qk`{.Agda})。这正是名字次序第三种情形的局面。
<!--ja-->
`a₁`{.Agda} の項目は `t₁`{.Agda} のアリティの数項であり (`qa`{.Agda})、二つの名前のアリティは等しい (`qk`{.Agda})。これは名前の順序の第三の場合の状況である。
<!--/-->

```agda
             (qa : (lookup a₁ γ) .fst ≡ # (arity t₁))
             (qk : arity t₂ ≡ arity t₁)
```

<!--en-->
The entries at `e₁`{.Agda} and `e₂`{.Agda} are the environments of the parameters of `t₁`{.Agda} and of `t₂`{.Agda}, by `q₁`{.Agda} and `q₂`{.Agda}. The parameters of `t₂`{.Agda} are transported along `qk`{.Agda}, so that both vectors have the same length.
<!--zh-->
`e₁`{.Agda} 与 `e₂`{.Agda} 处的条目分别是 `t₁`{.Agda} 与 `t₂`{.Agda} 的参数环境 (`q₁`{.Agda} 与 `q₂`{.Agda})。`t₂`{.Agda} 的参数沿 `qk`{.Agda} 传输，使两个向量等长。
<!--ja-->
`e₁`{.Agda} と `e₂`{.Agda} の項目は、それぞれ `t₁`{.Agda} と `t₂`{.Agda} のパラメータの環境である (`q₁`{.Agda} と `q₂`{.Agda})。`t₂`{.Agda} のパラメータは `qk`{.Agda} に沿って輸送され、二つのベクトルの長さが等しくなる。
<!--/-->

```agda
             (q₁ : (lookup e₁ γ) .fst ≡ env (pfam t₁))
             (q₂ : (lookup e₂ γ) .fst
                 ≡ env (λ i → ix (lookup i (subst (Vec ⟪ A ⟫) qk (params t₂)))))
             where
```

<!--en-->
The parameter of `t₁`{.Agda} at a position `i`{.Agda} is `pr₁ i`{.Agda}.
<!--zh-->
`t₁`{.Agda} 在位置 `i`{.Agda} 的参数是 `pr₁ i`{.Agda}。
<!--ja-->
位置 `i`{.Agda} における `t₁`{.Agda} のパラメータが `pr₁ i`{.Agda} である。
<!--/-->

```agda
      private
        pr₁ : Fin (arity t₁) → ⟪ A ⟫
        pr₁ i = lookup i (params t₁)
```

<!--en-->
The parameter of `t₂`{.Agda} at `i`{.Agda}, transported along `qk`{.Agda} to the arity of `t₁`{.Agda}, is `pr₂ i`{.Agda}.
<!--zh-->
`t₂`{.Agda} 在 `i`{.Agda} 处的参数，沿 `qk`{.Agda} 传输到 `t₁`{.Agda} 的元数上，是 `pr₂ i`{.Agda}。
<!--ja-->
`i`{.Agda} における `t₂`{.Agda} のパラメータを、`qk`{.Agda} に沿って `t₁`{.Agda} のアリティへ輸送したものが `pr₂ i`{.Agda} である。
<!--/-->

```agda
        pr₂ : Fin (arity t₁) → ⟪ A ⟫
        pr₂ i = lookup i (subst (Vec ⟪ A ⟫) qk (params t₂))
```

<!--en-->
**Lemma** (`at₁`{.Agda}) The lookup lemma `lookup-spec`{.Agda} says that a pair `pr (# (toℕ i)) u`{.Agda} belongs to the graph of a family exactly when `u`{.Agda} is the value of the family at `i`{.Agda}. Combined with `q₁`{.Agda}, it reads off the parameter: if the pair of the numeral of `i`{.Agda} and `u`{.Agda} lies in the entry at `e₁`{.Agda}, then `u`{.Agda} is the set of the parameter of `t₁`{.Agda} at `i`{.Agda}.
<!--zh-->
**引理** (`at₁`{.Agda}) 查值引理 `lookup-spec`{.Agda} 说，对 `pr (# (toℕ i)) u`{.Agda} 属于某个族的图，当且仅当 `u`{.Agda} 是该族在 `i`{.Agda} 处的取值。与 `q₁`{.Agda} 结合，它读出参数：若 `i`{.Agda} 的数码与 `u`{.Agda} 的对属于 `e₁`{.Agda} 处的条目，则 `u`{.Agda} 是 `t₁`{.Agda} 在 `i`{.Agda} 处的参数的集合。
<!--ja-->
**補題** (`at₁`{.Agda}) 参照の補題 `lookup-spec`{.Agda} は、対 `pr (# (toℕ i)) u`{.Agda} が族のグラフに属するのは、`u`{.Agda} が族の `i`{.Agda} における値であるときに限る、と述べる。これを `q₁`{.Agda} と組み合わせるとパラメータが読み取れる。`i`{.Agda} の数項と `u`{.Agda} の対が `e₁`{.Agda} の項目に属するなら、`u`{.Agda} は `t₁`{.Agda} の `i`{.Agda} におけるパラメータの集合である。
<!--/-->

```agda
        at₁ : (i : Fin (arity t₁)) (u : S)
            → pr (# (toℕ i)) (u .fst) ∈ᵗ (lookup e₁ γ) .fst → u .fst ≡ ix (pr₁ i)
        at₁ i u h = subst ⟨_⟩♯ (lookup-spec (pfam t₁) i (u .fst))
          (subst (λ z → pr (# (toℕ i)) (u .fst) ∈ᵗ z) q₁ h)
```

<!--en-->
**Lemma** (`at₂`{.Agda}) The same holds for the entry at `e₂`{.Agda}, which is the graph of the parameters of `t₂`{.Agda} by `q₂`{.Agda}.
<!--zh-->
**引理** (`at₂`{.Agda}) 对 `e₂`{.Agda} 处的条目同样成立，由 `q₂`{.Agda} 它是 `t₂`{.Agda} 的参数的图。
<!--ja-->
**補題** (`at₂`{.Agda}) `e₂`{.Agda} の項目についても同じことが成り立つ。`q₂`{.Agda} により、それは `t₂`{.Agda} のパラメータのグラフである。
<!--/-->

```agda
        at₂ : (i : Fin (arity t₁)) (u : S)
            → pr (# (toℕ i)) (u .fst) ∈ᵗ (lookup e₂ γ) .fst → u .fst ≡ ix (pr₂ i)
        at₂ i u h = subst ⟨_⟩♯ (lookup-spec (λ j → ix (pr₂ j)) i (u .fst))
          (subst (λ z → pr (# (toℕ i)) (u .fst) ∈ᵗ z) q₂ h)
```

<!--en-->
**Lemma** (`put₁`{.Agda}) Conversely, the pair of the numeral of `i`{.Agda} and the set of the parameter of `t₁`{.Agda} at `i`{.Agda} lies in the entry at `e₁`{.Agda}.
<!--zh-->
**引理** (`put₁`{.Agda}) 反过来，`i`{.Agda} 的数码与 `t₁`{.Agda} 在 `i`{.Agda} 处的参数的集合所成的对属于 `e₁`{.Agda} 处的条目。
<!--ja-->
**補題** (`put₁`{.Agda}) 逆に、`i`{.Agda} の数項と `t₁`{.Agda} の `i`{.Agda} におけるパラメータの集合の対は、`e₁`{.Agda} の項目に属する。
<!--/-->

```agda
        put₁ : (i : Fin (arity t₁))
             → pr (# (toℕ i)) (ix (pr₁ i)) ∈ᵗ (lookup e₁ γ) .fst
        put₁ i = subst (λ z → pr (# (toℕ i)) (ix (pr₁ i)) ∈ᵗ z) (sym q₁)
          (subst ⟨_⟩♯ (sym (lookup-spec (pfam t₁) i (ix (pr₁ i)))) refl)
```

<!--en-->
**Lemma** (`put₂`{.Agda}) Likewise for the entry at `e₂`{.Agda}.
<!--zh-->
**引理** (`put₂`{.Agda}) 对 `e₂`{.Agda} 处的条目同样如此。
<!--ja-->
**補題** (`put₂`{.Agda}) `e₂`{.Agda} の項目についても同様である。
<!--/-->

```agda
        put₂ : (i : Fin (arity t₁))
             → pr (# (toℕ i)) (ix (pr₂ i)) ∈ᵗ (lookup e₂ γ) .fst
        put₂ i = subst (λ z → pr (# (toℕ i)) (ix (pr₂ i)) ∈ᵗ z) (sym q₂)
          (subst ⟨_⟩♯ (sym (lookup-spec (λ j → ix (pr₂ j)) i (ix (pr₂ i)))) refl)
```

<!--en-->
The numeral `# m`{.Agda} is constructible by `numL`{.Agda}, which gives an element `numAt m`{.Agda} of `S`{.Agda} that can serve as a witness for a position.
<!--zh-->
数码 `# m`{.Agda} 由 `numL`{.Agda} 可构造，这给出 `S`{.Agda} 的元素 `numAt m`{.Agda}，它可以充当位置的见证。
<!--ja-->
数項 `# m`{.Agda} は `numL`{.Agda} により構成可能であり、これが `S`{.Agda} の要素 `numAt m`{.Agda} を与える。これは位置の証人として使える。
<!--/-->

```agda
        numAt : (m : ℕ) → S
        numAt m = # m , numL m
```

<!--en-->
**Lemma** (`lex-fill`{.Agda}) A first difference of the parameter vectors of `t₁`{.Agda} and `t₂`{.Agda} gives the decoded difference `Differs`{.Agda} of the two environments.
<!--zh-->
**引理** (`lex-fill`{.Agda}) `t₁`{.Agda} 与 `t₂`{.Agda} 的参数向量的首次相异，给出两个环境的解码相异数据 `Differs`{.Agda}。
<!--ja-->
**補題** (`lex-fill`{.Agda}) `t₁`{.Agda} と `t₂`{.Agda} のパラメータのベクトルの最初の相違から、二つの環境の復号された相違 `Differs`{.Agda} が得られる。
<!--/-->

```agda
      lex-fill : Lex (params t₁) (subst (Vec ⟪ A ⟫) qk (params t₂))
               → Differs P a₁ e₁ e₂ γ
```

<!--en-->
**Proof** The position is the numeral of the index `i`{.Agda} where the vectors differ. The values `u`{.Agda} and `v`{.Agda} are the sets of the two parameters at `i`{.Agda}, as the constructible elements `ixL (pr₁ i)`{.Agda} and `ixL (pr₂ i)`{.Agda}.
<!--zh-->
**证明** 位置是向量相异处的下标 `i`{.Agda} 的数码。取值 `u`{.Agda} 与 `v`{.Agda} 是两个参数在 `i`{.Agda} 处的集合，取可构造元素 `ixL (pr₁ i)`{.Agda} 与 `ixL (pr₂ i)`{.Agda}。
<!--ja-->
**証明** 位置は、ベクトルが異なる添字 `i`{.Agda} の数項である。値 `u`{.Agda} と `v`{.Agda} は `i`{.Agda} における二つのパラメータの集合であり、構成可能な要素 `ixL (pr₁ i)`{.Agda} と `ixL (pr₂ i)`{.Agda} として与える。
<!--/-->

```agda
      lex-fill (i , (hlt , agree)) = numAt (toℕ i)
        , ( ixL (pr₁ i) , ( ixL (pr₂ i)
```

<!--en-->
The numeral of `i`{.Agda} belongs to the entry at `a₁`{.Agda}, the numeral of the arity: `#mono`{.Agda} applies because `i`{.Agda} is below the arity, by `toℕ<n`{.Agda}.
<!--zh-->
`i`{.Agda} 的数码属于 `a₁`{.Agda} 处的条目，即元数的数码：`#mono`{.Agda} 适用，因为由 `toℕ<n`{.Agda}，`i`{.Agda} 小于元数。
<!--ja-->
`i`{.Agda} の数項は `a₁`{.Agda} の項目、すなわちアリティの数項に属する。`toℕ<n`{.Agda} により `i`{.Agda} はアリティより小さいので、`#mono`{.Agda} が適用できる。
<!--/-->

```agda
        , ( subst (λ z → # (toℕ i) ∈ᵗ z) (sym qa)
              (#mono (toℕ i) (arity t₁) (toℕ<n i))
```

<!--en-->
The two pairs belong to the graphs at `e₁`{.Agda} and `e₂`{.Agda} by `put₁`{.Agda} and `put₂`{.Agda}.
<!--zh-->
这两个对由 `put₁`{.Agda} 与 `put₂`{.Agda} 分别属于 `e₁`{.Agda} 与 `e₂`{.Agda} 处的图。
<!--ja-->
二つの対は、`put₁`{.Agda} と `put₂`{.Agda} により、それぞれ `e₁`{.Agda} と `e₂`{.Agda} のグラフに属する。
<!--/-->

```agda
          , ( put₁ i
            , ( put₂ i
```

<!--en-->
The pair of the two sets of parameters belongs to the entry at `P`{.Agda}: `Pfill`{.Agda} puts it into `Ps`{.Agda}, because the parameters are ordered by `hlt`{.Agda}, and `qP`{.Agda} moves it to the entry. The last component is the agreement at earlier positions, `agrees`{.Agda}.
<!--zh-->
两个参数的集合所成的对属于 `P`{.Agda} 处的条目：因为参数按 `hlt`{.Agda} 有序，`Pfill`{.Agda} 把它放进 `Ps`{.Agda}，`qP`{.Agda} 再把它移到该条目。最后一个分量是更早位置上的相符 `agrees`{.Agda}。
<!--ja-->
二つのパラメータの集合の対は `P`{.Agda} の項目に属する。パラメータは `hlt`{.Agda} により順序づけられているので、`Pfill`{.Agda} がそれを `Ps`{.Agda} に入れ、`qP`{.Agda} がそれを項目へ移す。最後の成分は、それより前の位置での一致 `agrees`{.Agda} である。
<!--/-->

```agda
              , ( subst (λ z → pr (ix (pr₁ i)) (ix (pr₂ i)) ∈ᵗ z) (sym qP)
                    (Pfill (pr₁ i) (pr₂ i) hlt)
                , agrees ) ) ) ) ) )
```

<!--en-->
To prove `agrees`{.Agda}, take a member `j`{.Agda} of the numeral of `i`{.Agda}. The elimination `∈#-elim`{.Agda} gives a sheaf existential of a number `m < toℕ i`{.Agda} with `j ≡ # m`{.Agda}, so the result is built with `map♯`{.Agda}.
<!--zh-->
为证明 `agrees`{.Agda}，取 `i`{.Agda} 的数码的一个成员 `j`{.Agda}。消去规则 `∈#-elim`{.Agda} 给出满足 `m < toℕ i`{.Agda} 且 `j ≡ # m`{.Agda} 的数 `m`{.Agda} 的层化存在量化，所以结果用 `map♯`{.Agda} 构造。
<!--ja-->
`agrees`{.Agda} を示すために、`i`{.Agda} の数項の要素 `j`{.Agda} をとる。除去規則 `∈#-elim`{.Agda} は、`m < toℕ i`{.Agda} かつ `j ≡ # m`{.Agda} を満たす数 `m`{.Agda} の層化存在量化を与えるので、結果は `map♯`{.Agda} で構成する。
<!--/-->

```agda
        where
        agrees : Agrees P a₁ e₁ e₂ γ (numAt (toℕ i))
        agrees j hj = map♯ step (∈#-elim (toℕ i) (j .fst) hj)
          where
```

<!--en-->
For such an `m`{.Agda}, we must exhibit a common value of the two graphs at `j`{.Agda}.
<!--zh-->
对这样的 `m`{.Agda}，我们必须给出两个图在 `j`{.Agda} 处的一个共同取值。
<!--ja-->
そのような `m`{.Agda} について、`j`{.Agda} における二つのグラフの共通の値を示さなければならない。
<!--/-->

```agda
          step : Σ[ m ∶ ℕ ] ((m < toℕ i) × (j .fst ≡ # m))
               → Σ[ x ∶ S ] ( pr (j .fst) (x .fst) ∈ᵗ (lookup e₁ γ) .fst
                            × pr (j .fst) (x .fst) ∈ᵗ (lookup e₂ γ) .fst )
```

<!--en-->
The common value is the set of the parameter of `t₁`{.Agda} at the index `jx`{.Agda} that corresponds to `m`{.Agda}. In the first graph it is the entry `put₁ jx`{.Agda}, moved to the position `j`{.Agda} along `qjx`{.Agda}.
<!--zh-->
共同取值是 `t₁`{.Agda} 在与 `m`{.Agda} 对应的下标 `jx`{.Agda} 处的参数的集合。在第一个图中它是条目 `put₁ jx`{.Agda}，沿 `qjx`{.Agda} 移到位置 `j`{.Agda}。
<!--ja-->
共通の値は、`m`{.Agda} に対応する添字 `jx`{.Agda} における `t₁`{.Agda} のパラメータの集合である。第一のグラフでは、それは項目 `put₁ jx`{.Agda} であり、`qjx`{.Agda} に沿って位置 `j`{.Agda} へ移される。
<!--/-->

```agda
          step (m , (hm , qj)) = ixL (pr₁ jx)
            , ( subst (λ z → pr z (ix (pr₁ jx)) ∈ᵗ (lookup e₁ γ) .fst)
                  (sym qjx) (put₁ jx)
```

<!--en-->
In the second graph the same set occurs at that position, because the parameters of the two names are equal at `jx`{.Agda}, by the agreement hypothesis `agree`{.Agda}. So `put₂ jx`{.Agda} gives the entry after a transport.
<!--zh-->
在第二个图中，同一个集合也出现在该位置，因为由相符假设 `agree`{.Agda}，两个名字的参数在 `jx`{.Agda} 处相等。于是 `put₂ jx`{.Agda} 经一次传输给出该条目。
<!--ja-->
第二のグラフでも同じ集合がその位置に現れる。一致の仮定 `agree`{.Agda} により、二つの名前のパラメータは `jx`{.Agda} で等しいからである。そこで `put₂ jx`{.Agda} が、輸送を一回経て項目を与える。
<!--/-->

```agda
              , subst (λ z → pr z (ix (pr₁ jx)) ∈ᵗ (lookup e₂ γ) .fst) (sym qjx)
                  (subst (λ y → pr (# (toℕ jx)) (ix y) ∈ᵗ (lookup e₂ γ) .fst)
                    (sym (agree jx (subst (_< toℕ i) (sym qm) hm))) (put₂ jx)) )
```

<!--en-->
The index `jx`{.Agda} is the finite index of `m`{.Agda}, which is below `toℕ i`{.Agda} and hence below the arity.
<!--zh-->
下标 `jx`{.Agda} 是 `m`{.Agda} 对应的有限下标，`m`{.Agda} 小于 `toℕ i`{.Agda}，因而小于元数。
<!--ja-->
添字 `jx`{.Agda} は `m`{.Agda} に対応する有限添字である。`m`{.Agda} は `toℕ i`{.Agda} より小さく、したがってアリティより小さい。
<!--/-->

```agda
            where
            jx : Fin (arity t₁)
            jx = fromℕ' (arity t₁) m (<-trans hm (toℕ<n i))
```

<!--en-->
The round-trip law `toFromId'`{.Agda} gives `toℕ jx ≡ m`{.Agda}, and with `j ≡ # m`{.Agda} this gives `qjx`{.Agda}.
<!--zh-->
往返律 `toFromId'`{.Agda} 给出 `toℕ jx ≡ m`{.Agda}，再与 `j ≡ # m`{.Agda} 合起来得到 `qjx`{.Agda}。
<!--ja-->
往復則 `toFromId'`{.Agda} は `toℕ jx ≡ m`{.Agda} を与え、これと `j ≡ # m`{.Agda} から `qjx`{.Agda} が得られる。
<!--/-->

```agda
            qm : toℕ jx ≡ m
            qm = toFromId' (arity t₁) m (<-trans hm (toℕ<n i))
            qjx : j .fst ≡ # (toℕ jx)
            qjx = qj ∙ cong #_ (sym qm)
```

<!--en-->
**Lemma** (`lex-read`{.Agda}) Conversely, a decoded difference of the two environments gives a first difference of the parameter vectors, under a sheaf existential.
<!--zh-->
**引理** (`lex-read`{.Agda}) 反过来，两个环境的解码相异数据在层化存在量化之下给出参数向量的首次相异。
<!--ja-->
**補題** (`lex-read`{.Agda}) 逆に、二つの環境の復号された相違から、層化存在量化の下でパラメータのベクトルの最初の相違が得られる。
<!--/-->

```agda
      lex-read : Differs P a₁ e₁ e₂ γ
               → ∥ Lex (params t₁) (subst (Vec ⟪ A ⟫) qk (params t₂)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The position `i`{.Agda} belongs to the entry at `a₁`{.Agda}, the numeral of the arity. By `∈#-elim`{.Agda} it is the numeral of a number `m`{.Agda} below the arity, as a sheaf existential, and `map♯`{.Agda} handles one such `m`{.Agda} by `atIndex`{.Agda}.
<!--zh-->
**证明** 位置 `i`{.Agda} 属于 `a₁`{.Agda} 处的条目，即元数的数码。由 `∈#-elim`{.Agda}，它是小于元数的某个数 `m`{.Agda} 的数码，这是层化存在量化，`map♯`{.Agda} 用 `atIndex`{.Agda} 处理其中的一个 `m`{.Agda}。
<!--ja-->
**証明** 位置 `i`{.Agda} は `a₁`{.Agda} の項目、すなわちアリティの数項に属する。`∈#-elim`{.Agda} により、それはアリティより小さい数 `m`{.Agda} の数項であり、これは層化存在量化である。`map♯`{.Agda} が `atIndex`{.Agda} で一つの `m`{.Agda} を扱う。
<!--/-->

```agda
      lex-read (i , (u , (v , (hi , (h₁ , (h₂ , (hp , ag))))))) =
        map♯ atIndex (∈#-elim (arity t₁) (i .fst)
          (subst (λ z → i .fst ∈ᵗ z) qa hi))
        where
```

<!--en-->
For one `m`{.Agda}, the first difference has the index `ι`{.Agda} corresponding to `m`{.Agda}. Its two further components are the strict inequality `below`{.Agda} and the agreement `agrees`{.Agda}, which we build next.
<!--zh-->
对一个 `m`{.Agda}，首次相异的下标是与 `m`{.Agda} 对应的 `ι`{.Agda}。它的另外两个分量是严格不等式 `below`{.Agda} 与相符 `agrees`{.Agda}，我们接着构造它们。
<!--ja-->
一つの `m`{.Agda} について、最初の相違の添字は `m`{.Agda} に対応する `ι`{.Agda} である。残りの二つの成分は、厳密な不等式 `below`{.Agda} と一致 `agrees`{.Agda} であり、これらを続けて構成する。
<!--/-->

```agda
        atIndex : Σ[ m ∶ ℕ ] ((m < arity t₁) × (i .fst ≡ # m))
                → Lex (params t₁) (subst (Vec ⟪ A ⟫) qk (params t₂))
        atIndex (m , (hm , qi)) = ι , (below , agrees)
          where
```

<!--en-->
The index `ι`{.Agda} is `fromℕ'`{.Agda} of `m`{.Agda}, and the round-trip law gives `qι`{.Agda}: the position `i`{.Agda} is the numeral of `toℕ ι`{.Agda}.
<!--zh-->
下标 `ι`{.Agda} 是 `m`{.Agda} 的 `fromℕ'`{.Agda}，往返律给出 `qι`{.Agda}：位置 `i`{.Agda} 是 `toℕ ι`{.Agda} 的数码。
<!--ja-->
添字 `ι`{.Agda} は `m`{.Agda} の `fromℕ'`{.Agda} であり、往復則が `qι`{.Agda} を与える。位置 `i`{.Agda} は `toℕ ι`{.Agda} の数項である。
<!--/-->

```agda
          ι : Fin (arity t₁)
          ι = fromℕ' (arity t₁) m hm
          qι : i .fst ≡ # (toℕ ι)
          qι = qi ∙ cong #_ (sym (toFromId' (arity t₁) m hm))
```

<!--en-->
The values `u`{.Agda} and `v`{.Agda} are the sets of the parameters at `ι`{.Agda}. The lemmas `at₁`{.Agda} and `at₂`{.Agda} read them off the memberships `h₁`{.Agda} and `h₂`{.Agda}, after the position is rewritten by `qι`{.Agda}.
<!--zh-->
取值 `u`{.Agda} 与 `v`{.Agda} 是 `ι`{.Agda} 处参数的集合。引理 `at₁`{.Agda} 与 `at₂`{.Agda} 在位置按 `qι`{.Agda} 改写之后，从成员关系 `h₁`{.Agda} 与 `h₂`{.Agda} 读出它们。
<!--ja-->
値 `u`{.Agda} と `v`{.Agda} は `ι`{.Agda} におけるパラメータの集合である。位置を `qι`{.Agda} で書き換えた後、補題 `at₁`{.Agda} と `at₂`{.Agda} が所属 `h₁`{.Agda} と `h₂`{.Agda} からそれらを読み取る。
<!--/-->

```agda
          qu : u .fst ≡ ix (pr₁ ι)
          qu = at₁ ι u (subst (λ z → pr z (u .fst) ∈ᵗ (lookup e₁ γ) .fst) qι h₁)
          qv : v .fst ≡ ix (pr₂ ι)
          qv = at₂ ι v (subst (λ z → pr z (v .fst) ∈ᵗ (lookup e₂ γ) .fst) qι h₂)
```

<!--en-->
The pair of `u`{.Agda} and `v`{.Agda} lies in the entry at `P`{.Agda}, which is `Ps`{.Agda} by `qP`{.Agda}. After rewriting `u`{.Agda} and `v`{.Agda}, the hypothesis `Prep`{.Agda}, which says that membership in `Ps`{.Agda} represents the order of parameters, gives `pr₁ ι ≺ₚ pr₂ ι`{.Agda}.
<!--zh-->
`u`{.Agda} 与 `v`{.Agda} 的对属于 `P`{.Agda} 处的条目，由 `qP`{.Agda} 它就是 `Ps`{.Agda}。改写 `u`{.Agda} 与 `v`{.Agda} 之后，假设 `Prep`{.Agda} (它说属于 `Ps`{.Agda} 表示参数序) 给出 `pr₁ ι ≺ₚ pr₂ ι`{.Agda}。
<!--ja-->
`u`{.Agda} と `v`{.Agda} の対は `P`{.Agda} の項目に属し、`qP`{.Agda} によりそれは `Ps`{.Agda} である。`u`{.Agda} と `v`{.Agda} を書き換えた後、`Ps`{.Agda} への所属がパラメータの順序を表すと述べる仮定 `Prep`{.Agda} が `pr₁ ι ≺ₚ pr₂ ι`{.Agda} を与える。
<!--/-->

```agda
          below : pr₁ ι ≺ₚ pr₂ ι
          below = Prep (pr₁ ι) (pr₂ ι)
            (subst2 (λ y z → pr y z ∈ᵗ Ps .fst) qu qv
              (subst (λ z → pr (u .fst) (v .fst) ∈ᵗ z) qP hp))
```

<!--en-->
At an earlier index `j`{.Agda} the parameters must be equal. Since `ix-inj`{.Agda} is injective, it suffices to show that their sets are equal.
<!--zh-->
在更早的下标 `j`{.Agda} 处，两个参数必须相等。由 `ix-inj`{.Agda} 的单射性，只需证明它们的集合相等。
<!--ja-->
それより前の添字 `j`{.Agda} では、パラメータが等しくなければならない。`ix-inj`{.Agda} が単射なので、それらの集合が等しいことを示せば十分である。
<!--/-->

```agda
          agrees : (j : Fin (arity t₁)) → toℕ j < toℕ ι → pr₁ j ≡ pr₂ j
          agrees j hj = ix-inj (pr₁ j) (pr₂ j)
```

<!--en-->
The agreement hypothesis `ag`{.Agda} at the numeral of `j`{.Agda}, which lies below `ι`{.Agda} by `#mono`{.Agda}, gives a common value in both graphs, under a sheaf existential. The equation of the two sets is a path in the hierarchy, a set, so `recPath`{.Agda} eliminates the existential.
<!--zh-->
相符假设 `ag`{.Agda} 在 `j`{.Agda} 的数码处 (由 `#mono`{.Agda} 它位于 `ι`{.Agda} 之下)，在层化存在量化之下给出两个图中的共同取值。两个集合的等式是[层级]{.term-ref #hierarchy} (它是集合) 中的路径，所以 `recPath`{.Agda} 可以消去该存在量化。
<!--ja-->
一致の仮定 `ag`{.Agda} を `j`{.Agda} の数項 (`#mono`{.Agda} により `ι`{.Agda} の下にある) で用いると、層化存在量化の下で二つのグラフにおける共通の値が得られる。二つの集合の等式は、集合である階層の中のパスなので、`recPath`{.Agda} が存在量化を除去できる。
<!--/-->

```agda
            (recPath (ix (pr₁ j)) (ix (pr₂ j)) same
              (ag (numAt (toℕ j))
                (subst (λ z → # (toℕ j) ∈ᵗ z) (sym qι) (#mono (toℕ j) (toℕ ι) hj))))
            where
```

<!--en-->
A common value `x`{.Agda} gives the equation. By `at₁`{.Agda} it is the set of the parameter of `t₁`{.Agda}, and by `at₂`{.Agda} that of `t₂`{.Agda}.
<!--zh-->
一个共同取值 `x`{.Agda} 给出这个等式。由 `at₁`{.Agda} 它是 `t₁`{.Agda} 的参数的集合，由 `at₂`{.Agda} 它是 `t₂`{.Agda} 的参数的集合。
<!--ja-->
共通の値 `x`{.Agda} が等式を与える。`at₁`{.Agda} によりそれは `t₁`{.Agda} のパラメータの集合であり、`at₂`{.Agda} により `t₂`{.Agda} のパラメータの集合である。
<!--/-->

```agda
            same : Σ[ x ∶ S ] ( pr (# (toℕ j)) (x .fst) ∈ᵗ (lookup e₁ γ) .fst
                              × pr (# (toℕ j)) (x .fst) ∈ᵗ (lookup e₂ γ) .fst )
                 → ix (pr₁ j) ≡ ix (pr₂ j)
            same (x , (k₁ , k₂)) = sym (at₁ j x k₁) ∙ at₂ j x k₂
```

<!--en-->
**Lemma** (`envShift`{.Agda}) The environment built from the parameters of a name after moving them along an equation of arities equals the environment of the original parameters.
<!--zh-->
**引理** (`envShift`{.Agda}) 把名字的参数沿元数的等式移动之后构造的环境，等于原来参数的环境。
<!--ja-->
**補題** (`envShift`{.Agda}) 名前のパラメータをアリティの等式に沿って移してから作った環境は、元のパラメータの環境に等しい。
<!--/-->

```agda
    private
      envShift : (t : Name) {k : ℕ} (e : arity t ≡ k)
               → env (λ i → ix (lookup i (subst (Vec ⟪ A ⟫) e (params t))))
               ≡ env (pfam t)
```

<!--en-->
**Proof** The environment is a function into the fixed type `V♯`{.Agda}, so `constSubstCommSlice`{.Agda} shows that the transport leaves it unchanged.
<!--zh-->
**证明** 环境是取值于固定类型 `V♯`{.Agda} 的函数，所以 `constSubstCommSlice`{.Agda} 表明传输不改变它。
<!--ja-->
**証明** 環境は固定された型 `V♯`{.Agda} への関数なので、`constSubstCommSlice`{.Agda} は輸送がそれを変えないことを示す。
<!--/-->

```agda
      envShift t e = sym (constSubstCommSlice
        (Vec ⟪ A ⟫) V♯ (λ _ v → env (λ i → ix (lookup i v))) e (params t))
```

<!--en-->
**Lemma** (`vecShift`{.Agda}) Likewise, the proposition `p ≺ᵥ q`{.Agda} does not change when `q`{.Agda} is transported along an equation of lengths, because the order lives in a type that does not depend on the lengths. The proof is again `constSubstCommSlice`{.Agda}.
<!--zh-->
**引理** (`vecShift`{.Agda}) 同样，沿长度的等式传输 `q`{.Agda} 时，命题 `p ≺ᵥ q`{.Agda} 不变，因为这个次序所在的类型不依赖长度。证明仍是 `constSubstCommSlice`{.Agda}。
<!--ja-->
**補題** (`vecShift`{.Agda}) 同様に、長さの等式に沿って `q`{.Agda} を輸送しても命題 `p ≺ᵥ q`{.Agda} は変わらない。この順序が属する型は長さに依存しないからである。証明はここでも `constSubstCommSlice`{.Agda} である。
<!--/-->

```agda
      vecShift : {i j k : ℕ} (e : i ≡ j) (p : Vec ⟪ A ⟫ k) (q : Vec ⟪ A ⟫ i)
               → (p ≺ᵥ subst (Vec ⟪ A ⟫) e q) ≡ (p ≺ᵥ q)
      vecShift e p q = sym (constSubstCommSlice
        (Vec ⟪ A ⟫) (Type (ℓ-suc ℓ)) (λ _ v → p ≺ᵥ v) e q)
```

<!--en-->
The last two lemmas relate `≺At`{.Agda} to the order of names. They work in an environment where the entries at `R`{.Agda} and `P`{.Agda} are the sets `Rs`{.Agda} and `Ps`{.Agda} that represent the orders, by `qR`{.Agda} and `qP`{.Agda}.
<!--zh-->
最后两条引理把 `≺At`{.Agda} 与名字次序联系起来。它们在这样的环境中进行：`R`{.Agda} 与 `P`{.Agda} 处的条目是表示两个次序的集合 `Rs`{.Agda} 与 `Ps`{.Agda} (`qR`{.Agda} 与 `qP`{.Agda})。
<!--ja-->
最後の二つの補題は `≺At`{.Agda} を名前の順序に結びつける。これらは、`R`{.Agda} と `P`{.Agda} の項目が二つの順序を表す集合 `Rs`{.Agda} と `Ps`{.Agda} である環境で行う (`qR`{.Agda} と `qP`{.Agda})。
<!--/-->

```agda
    module _ {n : ℕ} (R P s₁ a₁ e₁ s₂ a₂ e₂ : Fin n) (γ : Vec S n) (t₁ t₂ : Name)
             (qR : (lookup R γ) .fst ≡ Rs .fst) (qP : (lookup P γ) .fst ≡ Ps .fst)
```

<!--en-->
The entries at `s₁`{.Agda} and `s₂`{.Agda} are the codes of the names `t₁`{.Agda} and `t₂`{.Agda}, by `qs₁`{.Agda} and `qs₂`{.Agda}, and the entries at `a₁`{.Agda} and `a₂`{.Agda} are the numerals of their arities, by `qa₁`{.Agda} and `qa₂`{.Agda}.
<!--zh-->
`s₁`{.Agda} 与 `s₂`{.Agda} 处的条目是名字 `t₁`{.Agda} 与 `t₂`{.Agda} 的码 (`qs₁`{.Agda} 与 `qs₂`{.Agda})，`a₁`{.Agda} 与 `a₂`{.Agda} 处的条目是它们的元数的数码 (`qa₁`{.Agda} 与 `qa₂`{.Agda})。
<!--ja-->
`s₁`{.Agda} と `s₂`{.Agda} の項目は名前 `t₁`{.Agda} と `t₂`{.Agda} の符号であり (`qs₁`{.Agda} と `qs₂`{.Agda})、`a₁`{.Agda} と `a₂`{.Agda} の項目はそれらのアリティの数項である (`qa₁`{.Agda} と `qa₂`{.Agda})。
<!--/-->

```agda
             (qs₁ : (lookup s₁ γ) .fst ≡ (codeOf t₁) .fst)
             (qs₂ : (lookup s₂ γ) .fst ≡ (codeOf t₂) .fst)
             (qa₁ : (lookup a₁ γ) .fst ≡ # (arity t₁))
             (qa₂ : (lookup a₂ γ) .fst ≡ # (arity t₂))
```

<!--en-->
The entries at `e₁`{.Agda} and `e₂`{.Agda} are the environments of their parameters, by `qe₁`{.Agda} and `qe₂`{.Agda}.
<!--zh-->
`e₁`{.Agda} 与 `e₂`{.Agda} 处的条目是它们的参数环境 (`qe₁`{.Agda} 与 `qe₂`{.Agda})。
<!--ja-->
`e₁`{.Agda} と `e₂`{.Agda} の項目はそれらのパラメータの環境である (`qe₁`{.Agda} と `qe₂`{.Agda})。
<!--/-->

```agda
             (qe₁ : (lookup e₁ γ) .fst ≡ env (pfam t₁))
             (qe₂ : (lookup e₂ γ) .fst ≡ env (pfam t₂)) where
```

<!--en-->
**Lemma** (`codeSame`{.Agda}) Equal entries at the two code positions give equal codes of the names. A code is an element of the limit stage, a set together with a proof of membership in `Lset ω`{.Agda}, which is a proposition, so `Σ≡Prop`{.Agda} reduces the equation to the underlying sets.
<!--zh-->
**引理** (`codeSame`{.Agda}) 两个码位置上的条目相等，则名字的码相等。码是极限层的元素，即集合连同属于 `Lset ω`{.Agda} 的证明，而这个证明是命题，所以 `Σ≡Prop`{.Agda} 把等式化归为[底层]{.gloss}集合的等式。
<!--ja-->
**補題** (`codeSame`{.Agda}) 二つの符号の位置の項目が等しければ、名前の符号は等しい。符号は極限段階の要素、すなわち集合と `Lset ω`{.Agda} への所属の証明の対であり、その証明は命題なので、`Σ≡Prop`{.Agda} は等式を基礎となる集合の等式に帰着させる。
<!--/-->

```agda
      private
        codeSame : (lookup s₂ γ) .fst ≡ (lookup s₁ γ) .fst → codeOf t₂ ≡ codeOf t₁
        codeSame q = Σ≡Prop (λ x → (x ∈ Lset ω) .fst .snd) (sym qs₂ ∙ q ∙ qs₁)
```

<!--en-->
**Lemma** (`codeBack`{.Agda}) Conversely, equal codes of the names give equal entries at the code positions.
<!--zh-->
**引理** (`codeBack`{.Agda}) 反过来，名字的码相等，则码位置上的条目相等。
<!--ja-->
**補題** (`codeBack`{.Agda}) 逆に、名前の符号が等しければ、符号の位置の項目は等しい。
<!--/-->

```agda
        codeBack : codeOf t₂ ≡ codeOf t₁ → (lookup s₂ γ) .fst ≡ (lookup s₁ γ) .fst
        codeBack ec = qs₂ ∙ cong (λ p → p .fst) ec ∙ sym qs₁
```

<!--en-->
**Lemma** (`shiftEnv`{.Agda}) When the arities are equal, by `ek`{.Agda}, the entry at `e₂`{.Agda} is the environment of the parameters of `t₂`{.Agda} moved along `ek`{.Agda}. This is the form that `lex-fill`{.Agda} and `lex-read`{.Agda} require. It combines `qe₂`{.Agda} with `envShift`{.Agda}.
<!--zh-->
**引理** (`shiftEnv`{.Agda}) 当元数相等 (`ek`{.Agda}) 时，`e₂`{.Agda} 处的条目是 `t₂`{.Agda} 的参数沿 `ek`{.Agda} 移动后的环境。这正是 `lex-fill`{.Agda} 与 `lex-read`{.Agda} 所要求的形式。它把 `qe₂`{.Agda} 与 `envShift`{.Agda} 结合起来。
<!--ja-->
**補題** (`shiftEnv`{.Agda}) アリティが等しいとき (`ek`{.Agda})、`e₂`{.Agda} の項目は、`t₂`{.Agda} のパラメータを `ek`{.Agda} に沿って移した環境である。これは `lex-fill`{.Agda} と `lex-read`{.Agda} が要求する形である。`qe₂`{.Agda} と `envShift`{.Agda} を組み合わせて得られる。
<!--/-->

```agda
        shiftEnv : (ek : arity t₂ ≡ arity t₁)
                 → (lookup e₂ γ) .fst
                 ≡ env (λ i → ix (lookup i (subst (Vec ⟪ A ⟫) ek (params t₂))))
        shiftEnv ek = qe₂ ∙ sym (envShift t₂ ek)
```

<!--en-->
**Theorem** (`order-in`{.Agda}) If `t₁ ≺ₙ t₂`{.Agda}, then `≺At R P s₁ a₁ e₁ s₂ a₂ e₂`{.Agda} holds. The proof has one clause for each case of the order of names, and each clause ends with `≺At-in`{.Agda}.
<!--zh-->
**定理** (`order-in`{.Agda}) 若 `t₁ ≺ₙ t₂`{.Agda}，则 `≺At R P s₁ a₁ e₁ s₂ a₂ e₂`{.Agda} 成立。证明对名字次序的每种情形各有一条子句，每条子句都以 `≺At-in`{.Agda} 结束。
<!--ja-->
**定理** (`order-in`{.Agda}) `t₁ ≺ₙ t₂`{.Agda} なら、`≺At R P s₁ a₁ e₁ s₂ a₂ e₂`{.Agda} が成り立つ。証明には名前の順序の各場合に一つずつ節があり、どの節も `≺At-in`{.Agda} で終わる。
<!--/-->

```agda
      order-in : t₁ ≺ₙ t₂ → ⟨ γ ⊨ ≺At R P s₁ a₁ e₁ s₂ a₂ e₂ ⟩♯
```

<!--en-->
**Proof** In the first case the codes are ordered. `Rfill`{.Agda} puts the pair of the codes into `Rs`{.Agda}, and transport along `qs₁`{.Agda}, `qs₂`{.Agda} and `qR`{.Agda} puts the pair of the entries into the relation at `R`{.Agda}.
<!--zh-->
**证明** 第一种情形中，码有序。`Rfill`{.Agda} 把码的对放进 `Rs`{.Agda}，沿 `qs₁`{.Agda}、`qs₂`{.Agda} 与 `qR`{.Agda} 传输，就把这两个条目的对放进 `R`{.Agda} 处的关系。
<!--ja-->
**証明** 第一の場合は、符号が順序づけられている。`Rfill`{.Agda} が符号の対を `Rs`{.Agda} に入れ、`qs₁`{.Agda}、`qs₂`{.Agda}、`qR`{.Agda} に沿った輸送が、二つの項目の対を `R`{.Agda} の関係に入れる。
<!--/-->

```agda
      order-in (inl h) = ≺At-in R P s₁ a₁ e₁ s₂ a₂ e₂ γ
        (inl (subst (λ z → pr ((lookup s₁ γ) .fst) ((lookup s₂ γ) .fst) ∈ᵗ z)
                (sym qR)
                (subst2 (λ y z → pr y z ∈ᵗ Rs .fst) (sym qs₁) (sym qs₂)
                  (Rfill (codeOf t₁) (codeOf t₂) h))))
```

<!--en-->
In the second case the codes are equal, and `codeBack`{.Agda} gives the equation between the entries. The arity of `t₁`{.Agda} is smaller than that of `t₂`{.Agda}, so `#mono`{.Agda} puts the numeral of the first into the second, and `qa₁`{.Agda} and `qa₂`{.Agda} move this to the entries.
<!--zh-->
第二种情形中，码相等，`codeBack`{.Agda} 给出条目之间的等式。`t₁`{.Agda} 的元数小于 `t₂`{.Agda} 的元数，所以 `#mono`{.Agda} 把前者的数码放进后者，再由 `qa₁`{.Agda} 与 `qa₂`{.Agda} 移到条目上。
<!--ja-->
第二の場合は、符号が等しく、`codeBack`{.Agda} が項目の間の等式を与える。`t₁`{.Agda} のアリティは `t₂`{.Agda} のものより小さいので、`#mono`{.Agda} が前者の数項を後者に入れ、`qa₁`{.Agda} と `qa₂`{.Agda} がこれを項目へ移す。
<!--/-->

```agda
      order-in (inr (ec , inl h)) = ≺At-in R P s₁ a₁ e₁ s₂ a₂ e₂ γ
        (inr (codeBack ec , inl
          (subst2 (λ y z → y ∈ᵗ z) (sym qa₁) (sym qa₂)
            (#mono (arity t₁) (arity t₂) h))))
```

<!--en-->
In the third case the codes are equal and so are the arities, by `ek`{.Agda}. The entries at `a₂`{.Agda} and `a₁`{.Agda} are therefore equal, by `qa₂`{.Agda}, `ek`{.Agda} and `qa₁`{.Agda}.
<!--zh-->
第三种情形中，码相等，元数也相等 (`ek`{.Agda})。因此由 `qa₂`{.Agda}、`ek`{.Agda} 与 `qa₁`{.Agda}，`a₂`{.Agda} 与 `a₁`{.Agda} 处的条目相等。
<!--ja-->
第三の場合は、符号が等しく、アリティも等しい (`ek`{.Agda})。したがって `qa₂`{.Agda}、`ek`{.Agda}、`qa₁`{.Agda} により、`a₂`{.Agda} と `a₁`{.Agda} の項目は等しい。
<!--/-->

```agda
      order-in (inr (ec , inr (ek , hv))) = ≺At-in R P s₁ a₁ e₁ s₂ a₂ e₂ γ
        (inr (codeBack ec , inr (qa₂ ∙ cong #_ ek ∙ sym qa₁
```

<!--en-->
The parameter vectors are compared by `_≺ᵥ_`{.Agda}. The hypothesis is transported along `ek`{.Agda} by `vecShift`{.Agda}, `vec-lex`{.Agda} turns it into a first difference, and `lex-fill`{.Agda} turns that into `Differs`{.Agda}, using `shiftEnv`{.Agda} for the second environment.
<!--zh-->
参数向量按 `_≺ᵥ_`{.Agda} 比较。假设借助 `vecShift`{.Agda} 沿 `ek`{.Agda} 传输，`vec-lex`{.Agda} 把它变成首次相异，`lex-fill`{.Agda} 再把它变成 `Differs`{.Agda}，其中第二个环境用 `shiftEnv`{.Agda}。
<!--ja-->
パラメータのベクトルは `_≺ᵥ_`{.Agda} で比較される。仮定は `vecShift`{.Agda} により `ek`{.Agda} に沿って輸送され、`vec-lex`{.Agda} がそれを最初の相違に変え、`lex-fill`{.Agda} がそれを `Differs`{.Agda} に変える。第二の環境には `shiftEnv`{.Agda} を用いる。
<!--/-->

```agda
          , lex-fill P a₁ e₁ e₂ γ t₁ t₂ qP qa₁ ek qe₁ (shiftEnv ek)
              (vec-lex (params t₁) (subst (Vec ⟪ A ⟫) ek (params t₂))
                (transport (sym (vecShift ek (params t₁) (params t₂))) hv)))))
```

<!--en-->
**Theorem** (`order-out`{.Agda}) Conversely, if `≺At R P s₁ a₁ e₁ s₂ a₂ e₂`{.Agda} holds, then `t₁ ≺ₙ t₂`{.Agda} holds under a sheaf existential. Together with `order-in`{.Agda}, this says that the formula `≺At`{.Agda} expresses exactly the order of names.
<!--zh-->
**定理** (`order-out`{.Agda}) 反过来，若 `≺At R P s₁ a₁ e₁ s₂ a₂ e₂`{.Agda} 成立，则 `t₁ ≺ₙ t₂`{.Agda} 在层化存在量化之下成立。连同 `order-in`{.Agda}，这说明公式 `≺At`{.Agda} 恰好表达名字的次序。
<!--ja-->
**定理** (`order-out`{.Agda}) 逆に、`≺At R P s₁ a₁ e₁ s₂ a₂ e₂`{.Agda} が成り立つなら、層化存在量化の下で `t₁ ≺ₙ t₂`{.Agda} が成り立つ。`order-in`{.Agda} と合わせると、論理式 `≺At`{.Agda} が名前の順序をちょうど表すことになる。
<!--/-->

```agda
      order-out : ⟨ γ ⊨ ≺At R P s₁ a₁ e₁ s₂ a₂ e₂ ⟩♯ → ∥ t₁ ≺ₙ t₂ ∥♯[ ℓ ]
```

<!--en-->
**Proof** The reading `≺At-out`{.Agda} gives `Below`{.Agda} under a sheaf existential. The goal is again a sheaf existential, so `bind♯`{.Agda} applies the function `read`{.Agda}, which treats the three cases.
<!--zh-->
**证明** 读法 `≺At-out`{.Agda} 在层化存在量化之下给出 `Below`{.Agda}。目标仍是层化存在量化，所以 `bind♯`{.Agda} 应用函数 `read`{.Agda}，它处理三种情形。
<!--ja-->
**証明** 読解 `≺At-out`{.Agda} は、層化存在量化の下で `Below`{.Agda} を与える。目標もまた層化存在量化なので、`bind♯`{.Agda} が三つの場合を扱う関数 `read`{.Agda} を適用する。
<!--/-->

```agda
      order-out h = bind♯ (≺At-out R P s₁ a₁ e₁ s₂ a₂ e₂ γ h) read
        where
        read : Below R P s₁ a₁ e₁ s₂ a₂ e₂ γ → ∥ t₁ ≺ₙ t₂ ∥♯[ ℓ ]
```

<!--en-->
In the first case the pair of the entries lies in the relation at `R`{.Agda}. After transport it is the pair of the codes in `Rs`{.Agda}, and `Rrep`{.Agda} gives that the code of `t₁`{.Agda} is below that of `t₂`{.Agda}.
<!--zh-->
第一种情形中，两个条目的对属于 `R`{.Agda} 处的关系。传输之后它是码的对属于 `Rs`{.Agda}，`Rrep`{.Agda} 给出 `t₁`{.Agda} 的码小于 `t₂`{.Agda} 的码。
<!--ja-->
第一の場合は、二つの項目の対が `R`{.Agda} の関係に属する。輸送すると、それは符号の対が `Rs`{.Agda} に属することになり、`Rrep`{.Agda} が `t₁`{.Agda} の符号が `t₂`{.Agda} の符号より小さいことを与える。
<!--/-->

```agda
        read (inl k) = ∣ inl (Rrep (codeOf t₁) (codeOf t₂)
          (subst2 (λ y z → pr y z ∈ᵗ Rs .fst) qs₁ qs₂
            (subst (λ z → pr ((lookup s₁ γ) .fst) ((lookup s₂ γ) .fst) ∈ᵗ z)
              qR k))) ∣♯
```

<!--en-->
In the second case the equation of the entries gives equal codes by `codeSame`{.Agda}, and the membership of the numerals of the arities gives the inequality of the arities by `#∈#-elim`{.Agda}, the converse of `#mono`{.Agda}.
<!--zh-->
第二种情形中，条目的等式由 `codeSame`{.Agda} 给出码相等，元数的数码之间的成员关系由 `#∈#-elim`{.Agda} (即 `#mono`{.Agda} 的逆) 给出元数的不等式。
<!--ja-->
第二の場合は、項目の等式から `codeSame`{.Agda} により符号が等しいことが得られ、アリティの数項の間の所属から、`#mono`{.Agda} の逆である `#∈#-elim`{.Agda} によりアリティの不等式が得られる。
<!--/-->

```agda
        read (inr (q , inl k)) = ∣ inr (codeSame q , inl
          (#∈#-elim (arity t₁) (arity t₂)
            (subst2 (λ y z → y ∈ᵗ z) qa₁ qa₂ k))) ∣♯
```

<!--en-->
In the third case the codes are equal as before, and `lex-read`{.Agda} turns the difference of the environments into a first difference of the parameter vectors, under a sheaf existential, which `map♯`{.Agda} transforms with `atLex`{.Agda}.
<!--zh-->
第三种情形中，码照前相等，`lex-read`{.Agda} 在层化存在量化之下把环境的相异数据变成参数向量的首次相异，`map♯`{.Agda} 再用 `atLex`{.Agda} 变换它。
<!--ja-->
第三の場合は、符号は先と同様に等しく、`lex-read`{.Agda} が環境の相違を、層化存在量化の下でパラメータのベクトルの最初の相違に変え、`map♯`{.Agda} がそれを `atLex`{.Agda} で変換する。
<!--/-->

```agda
        read (inr (q , inr (q' , dif))) = map♯ atLex
          (lex-read P a₁ e₁ e₂ γ t₁ t₂ qP qa₁ ek qe₁ (shiftEnv ek) dif)
          where
```

<!--en-->
The equation `ek`{.Agda} of the arities follows from the equation of the numerals by injectivity, `#-inj′`{.Agda}.
<!--zh-->
元数的等式 `ek`{.Agda} 由数码的等式经单射性 `#-inj′`{.Agda} 得出。
<!--ja-->
アリティの等式 `ek`{.Agda} は、数項の等式から単射性 `#-inj′`{.Agda} により従う。
<!--/-->

```agda
          ek : arity t₂ ≡ arity t₁
          ek = #-inj′ (sym qa₂ ∙ q' ∙ qa₁)
```

<!--en-->
The function `atLex`{.Agda} turns the first difference into the recursive order by `lex-vec`{.Agda}, moves it back along `ek`{.Agda} by `vecShift`{.Agda}, and assembles the third case of the order of names.
<!--zh-->
函数 `atLex`{.Agda} 用 `lex-vec`{.Agda} 把首次相异变成递归定义的次序，再借助 `vecShift`{.Agda} 沿 `ek`{.Agda} 把它移回去，组装出名字次序的第三种情形。
<!--ja-->
関数 `atLex`{.Agda} は、`lex-vec`{.Agda} で最初の相違を再帰的に定義された順序に変え、`vecShift`{.Agda} で `ek`{.Agda} に沿ってそれを戻し、名前の順序の第三の場合を組み立てる。
<!--/-->

```agda
          atLex : Lex (params t₁) (subst (Vec ⟪ A ⟫) ek (params t₂)) → t₁ ≺ₙ t₂
          atLex lx = inr (codeSame q , inr (ek
            , transport (vecShift ek (params t₁) (params t₂))
                (lex-vec (params t₁) (subst (Vec ⟪ A ⟫) ek (params t₂)) lx)))
```

</div>
</details>

</div>
</details>


<!--en-->
## Summary

The formula `NameAt`{.Agda} describes a set as the denotation of the name given by an arity, the code of a parameter-free formula and a parameter environment. Its parts are recognised by the readings of `FreeAt`{.Agda}, `domAt`{.Agda} and `satGraphAt`{.Agda}, and `NameAt-in`{.Agda} introduces it from explicit data. The formula `≺At`{.Agda} compares two names by code, arity and parameters, and `LexAt`{.Agda} finds the first position at which two parameter environments differ. The formulas `LeastNameAt`{.Agda} and `StepAt`{.Agda} are built from `NameAt`{.Agda} and `≺At`{.Agda}. Finally `order-in`{.Agda} and `order-out`{.Agda} show that `≺At`{.Agda} expresses the order of names defined outside the model: one direction holds outright, and the other under a sheaf existential.
<!--zh-->
## 小结

公式 `NameAt`{.Agda} 把一个集合描述为由元数、无参公式的码与参数环境给出的名字的指称。它的各部分由 `FreeAt`{.Agda}、`domAt`{.Agda} 与 `satGraphAt`{.Agda} 的读法识别，`NameAt-in`{.Agda} 则由明确的数据引入它。公式 `≺At`{.Agda} 按码、元数与参数比较两个名字，`LexAt`{.Agda} 找出两个参数环境首次相异的位置。公式 `LeastNameAt`{.Agda} 与 `StepAt`{.Agda} 由 `NameAt`{.Agda} 与 `≺At`{.Agda} 构成。最后，`order-in`{.Agda} 与 `order-out`{.Agda} 说明 `≺At`{.Agda} 表达模型之外定义的名字次序：一个方向直接成立，另一个方向在层化存在量化之下成立。
<!--ja-->
## まとめ

論理式 `NameAt`{.Agda} は、アリティ、無パラメータ論理式の符号、パラメータ環境で与えられる名前の表示として、集合を記述する。その各部分は `FreeAt`{.Agda}、`domAt`{.Agda}、`satGraphAt`{.Agda} の読解で認識され、`NameAt-in`{.Agda} は明示的なデータからそれを導入する。論理式 `≺At`{.Agda} は二つの名前を符号、アリティ、パラメータの順に比較し、`LexAt`{.Agda} は二つのパラメータ環境が最初に異なる位置を見つける。論理式 `LeastNameAt`{.Agda} と `StepAt`{.Agda} は `NameAt`{.Agda} と `≺At`{.Agda} から作られる。最後に `order-in`{.Agda} と `order-out`{.Agda} は、`≺At`{.Agda} がモデルの外で定義された名前の順序を表すことを示す。一方の向きはそのまま成り立ち、他方の向きは層化存在量化の下で成り立つ。
<!--/-->
