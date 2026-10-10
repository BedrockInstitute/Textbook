```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Coding finite sequences below an infinite ordinal
<!--zh-->
# 在无穷序数以下编码有限序列
<!--ja-->
# 無限順序数の下で有限列をコード化する
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter counts the finite sequences over a constructible set. It collects them as one constructible set (`seqL`{.Agda}) and, for an infinite ordinal, proves an internal coded injection of the set of finite sequences over the ordinal into the ordinal (`seq-count`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing. Neither is used by name in the proofs below. Both are passed on to the imported chapters; `nr`{.Agda} is consumed there wherever a statement quantifies over the whole constructible universe, as in separation by an arbitrary formula (`hasSeparationL`{.Agda}), and `Ω♯r`{.Agda} supplies the small types of members on which the constructible universe is built.
<!--zh-->
本章对可构造集合上的有限序列计数。它把全部有限序列收集成一个可构造集合 (`seqL`{.Agda})，并对无穷序数证明：该序数上的有限序列之集有到该序数的内部编码单射 (`seq-count`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。下文的证明不直接使用这两个参数，而是把它们传给所导入的章节：凡是陈述对整个可构造宇宙量化的地方，例如对任意公式的分离 (`hasSeparationL`{.Agda})，所用的就是那里的 `nr`{.Agda}；`Ω♯r`{.Agda} 则提供构造可构造宇宙所依赖的小成员类型。
<!--ja-->
本章は、構成可能集合上の有限列を数える。すべての有限列を一つの構成可能集合にまとめ (`seqL`{.Agda})、無限順序数に対して、その順序数上の有限列の集合からその順序数への内部の符号化された単射があることを証明する (`seq-count`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。以下の証明はこの二つの引数を直接は使わず、インポートした章へ渡す。構成可能宇宙全体への量化を含む主張、たとえば任意の論理式による分出 (`hasSeparationL`{.Agda}) では、そこで `nr`{.Agda} が使われ、`Ω♯r`{.Agda} は構成可能宇宙の構築が依拠する小さな成員の型を与える。
<!--/-->

```agda
module L.GCH.FiniteSequenceCoding {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯⁺≡; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _≐_; _∧̇_; ∃̇_; ∀̇∈; ∃̇∈ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; trunc; 𝒮ᵥ; nullPath )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj )
open import V.Constructions {ℓ} Ω♯r using ( ω; sucV; #_ )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; #-inj′; #mono )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; IsOrd )
open import L.Ordinal {ℓ} Ω♯r using ( #∈ω; ∈#-elim )
import L.Ordinal.SquareLaw {ℓ} Ω♯r as SQ
open import L.Axioms.Basic {ℓ} Ω♯r using ( extensionalL )
open import L.Axioms.Infinity {ℓ} Ω♯r using ( ωʟ )
open import L.Axioms.Full {ℓ} nr Ω♯r using ( hasSeparationL )
open import L.Coding.Model {ℓ} Ω♯r
  using ( prAtL; prAtL-adequate; prʟ; prʟ-fst; svAt; svAt-out; domAt; domAt-in
        ; domAt-out; domAt-intro; appAt; appAt-adequate; envOverAt; envOver-sv
        ; envOver-dom; envOverAt-transport; appC; appC-adequate )
open import L.Coding.Expressions {ℓ} Ω♯r using ( numL; sucAtL; sucAtL-adequate; i0; i1; i2; i3; i4; i5; i6; i7 )
open import L.Coding.Injection {ℓ} Ω♯r using ( injAt; module Extract )
open import L.Coding.Environment {ℓ} Ω♯r using ( lookup-spec )
open import L.Coding.EnvironmentSet {ℓ} nr Ω♯r
  using ( Ix; envS; envOver; envSet; envSet-in; envSet-out; module Recover )
open import L.Recursion {ℓ} nr Ω♯r using ( Recursion; module Of; mereFunct; smallDom )
open import L.Cardinal {ℓ} Ω♯r using ( InjL; IsCardinalL )
open import L.InjectionComposition {ℓ} nr Ω♯r using ( injl-trans )
open import L.GCH.CardinalRepresentative {ℓ} nr Ω♯r using ( cardOf )
open import L.DefinableInjection {ℓ} nr Ω♯r using ( DefinableMap; module Inj )
open import L.GCH.CardinalSquareLaw {ℓ} nr Ω♯r using ( prodL; prodL-in; prod-inj; no-fin; ω⊆; pair-law )
```

<!--en-->
Finite lists of parameters must be counted by a set that exists inside `L`{.Agda}. We first collect all finite sequences over a constructible set `A`{.Agda} into one constructible set `seqL A`{.Agda}. For an infinite ordinal `α`{.Agda} we then fold every sequence through an internal coded injection of the product `prodL α`{.Agda} into `α`{.Agda}, attach the length as a final tag, and obtain an internal coded injection of `seqL α`{.Agda} into `α`{.Agda}. This bounds the number of sequences from above; it does not say that every element of `α`{.Agda} codes a sequence.
<!--zh-->
有限的参数表必须由 `L`{.Agda} 内部存在的集合来计数。我们先把可构造集合 `A`{.Agda} 上的全部有限序列收集成一个可构造集合 `seqL A`{.Agda}。随后对无穷序数 `α`{.Agda}，借助从乘积 `prodL α`{.Agda} 到 `α`{.Agda} 的内部编码单射逐项折叠序列，再以长度作最终标签，得到从 `seqL α`{.Agda} 到 `α`{.Agda} 的内部编码单射。这给出序列个数的上界，并不是说 `α`{.Agda} 的每个元素都编码一条序列。
<!--ja-->
有限個のパラメータの列を数えるには、その列を集める集合が `L`{.Agda} の内部に存在しなければならない。まず構成可能集合 `A`{.Agda} の上のすべての有限列を、一つの構成可能集合 `seqL A`{.Agda} に集める。次に無限順序数 `α`{.Agda} に対し、積 `prodL α`{.Agda} から `α`{.Agda} への内部の符号化された単射を用いて各列を項ごとに畳み込み、最後に長さをタグとして付けて、`seqL α`{.Agda} から `α`{.Agda} への内部の符号化された単射を得る。これは列の個数の上界を与えるにすぎず、`α`{.Agda} のすべての要素が列を符号化するという主張ではない。
<!--/-->

<!--en-->
Two descriptions of the same sets run side by side. A statement about sets is a statement in `V♯`{.Agda}: membership `x ∈ᵗ y`{.Agda} is the underlying type of a truth value, and `∥ X ∥♯[ ℓ ]`{.Agda} is the [sheaf existential]{.term-ref #sheaf-existential}, which says that a witness of `X`{.Agda} exists without choosing one. Both are [null propositions]{.term-ref #null-proposition}, so a sheaf existential can be eliminated into a membership or into an equality of sets, and every uniqueness argument below does so. The same sets are also described inside `L`{.Agda} by first-order formulas, whose satisfaction in `L`{.Agda} is again a null proposition. The adequacy lemmas of the coding chapters identify each clause of a formula with the intended relation between the underlying sets, and this dictionary turns a recursive fold on sets into the graph of a definable function.
<!--zh-->
同样的集合有两种并行的描述。关于集合的陈述是 `V♯`{.Agda} 中的陈述：成员关系 `x ∈ᵗ y`{.Agda} 是真值的底层类型，`∥ X ∥♯[ ℓ ]`{.Agda} 是[层化存在量化]{.term-ref #sheaf-existential}，它说 `X`{.Agda} 的见证存在，却不选定其中之一。两者都是[零化命题]{.term-ref #null-proposition}，所以层化存在量化可以消去到成员关系或集合的相等中，下文的每个唯一性论证都是这样做的。同样的集合也在 `L`{.Agda} 内部由一阶公式描述，公式在 `L`{.Agda} 中的满足关系同样是零化命题。编码各章的充分性引理把公式的每一条子句与底层集合之间的预期关系等同起来，这部词典把集合上的递归折叠转化为可定义函数的图。
<!--ja-->
同じ集合に対して、二つの記述が並んで使われる。集合についての主張は `V♯`{.Agda} の中の主張であり、所属 `x ∈ᵗ y`{.Agda} は真理値の基礎型、`∥ X ∥♯[ ℓ ]`{.Agda} は[層化存在量化]{.term-ref #sheaf-existential}で、`X`{.Agda} の証人が存在することを、特定の証人を選ばずに述べる。どちらも[零化命題]{.term-ref #null-proposition}なので、層化存在量化は所属や集合の等式の中へ除去でき、以下の一意性の議論はすべてそうしている。同じ集合は `L`{.Agda} の内部でも一階の論理式で記述され、その `L`{.Agda} における充足関係もまた零化命題である。符号化の諸章の妥当性の補題は、論理式の各条件を底の集合の間の意図された関係と同一視し、この対応が集合上の再帰的な畳み込みを定義可能な関数のグラフに変える。
<!--/-->

<!--en-->
## The constructible universe as a structure

An element of the constructible universe is an element of `S`{.Agda}: a set of `V♯`{.Agda} paired with a proof that it is constructible. The structure `𝒮ʟ`{.Agda} interprets membership on `S`{.Agda}, and `x ∈ᵗ y`{.Agda} is the underlying type of the truth value of `x ∈ˢ y`{.Agda}. Truth values are combined by `_∧̃_`{.Agda}. A formula whose constants lie in `S`{.Agda} is evaluated inside the constructible universe by satisfaction, written `γ ⊨ φ`{.Agda} for an environment `γ`{.Agda}; this is the satisfaction of the absoluteness module for the class `isL`{.Agda}, and `⟨ γ ⊨ φ ⟩♯`{.Agda} is its underlying type.
<!--zh-->
## 作为结构的可构造宇宙

可构造宇宙的元素是 `S`{.Agda} 的元素：`V♯`{.Agda} 的一个集合，配上它可构造的证明。结构 `𝒮ʟ`{.Agda} 在 `S`{.Agda} 上解释成员关系，`x ∈ᵗ y`{.Agda} 是 `x ∈ˢ y`{.Agda} 的真值的底层类型。真值的合取是 `_∧̃_`{.Agda}。常元取自 `S`{.Agda} 的公式，在可构造宇宙内部由满足关系求值，对环境 `γ`{.Agda} 记作 `γ ⊨ φ`{.Agda}；它就是绝对性模块针对类 `isL`{.Agda} 的满足关系，`⟨ γ ⊨ φ ⟩♯`{.Agda} 是它的底层类型。
<!--ja-->
## 構造としての構成可能宇宙

構成可能宇宙の要素は `S`{.Agda} の要素、すなわち `V♯`{.Agda} の集合とそれが構成可能であることの証明の対である。構造 `𝒮ʟ`{.Agda} が `S`{.Agda} の上の所属を解釈し、`x ∈ᵗ y`{.Agda} は `x ∈ˢ y`{.Agda} の真理値の基礎型である。真理値の連言は `_∧̃_`{.Agda} である。定数が `S`{.Agda} から取られる論理式は、構成可能宇宙の内部で充足関係によって評価され、環境 `γ`{.Agda} に対して `γ ⊨ φ`{.Agda} と書く。これは絶対性のモジュールがクラス `isL`{.Agda} について与える充足関係であり、`⟨ γ ⊨ φ ⟩♯`{.Agda} がその基礎型である。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ} using ( _∧̃_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

<!--en-->
Lengths are natural numbers, positions are elements of `Fin n`{.Agda}, and the domains of environments inside `L`{.Agda} are numerals. Moving between these three views needs a few facts about the order of the natural numbers, such as `toℕ i < n`{.Agda} for a position `i`{.Agda} and the inverse conversion of a number below `n`{.Agda} into a position. They come from the Cubical library.
<!--zh-->
长度是自然数，位置是 `Fin n`{.Agda} 的元素，`L`{.Agda} 内部环境的定义域则是数码。在这三种视角之间转换，需要自然数序的若干事实，例如位置 `i`{.Agda} 满足 `toℕ i < n`{.Agda}，以及把小于 `n`{.Agda} 的数转回位置的逆转换。这些事实来自 Cubical 库。
<!--ja-->
長さは自然数、位置は `Fin n`{.Agda} の要素であり、`L`{.Agda} の内部の環境の定義域は数項である。この三つの見方を行き来するには、位置 `i`{.Agda} に対する `toℕ i < n`{.Agda} や、`n`{.Agda} 未満の数を位置へ戻す逆の変換など、自然数の順序についていくつかの事実が必要になる。これらは Cubical ライブラリから来る。
<!--/-->

```agda
open import Cubical.Data.Nat.Order
  using ( _<_; ≤-refl; ≤-suc; suc-≤-suc; pred-≤-pred; ¬-<-zero; <-split; zero-≤ )
open import Cubical.Data.FinData.Properties using ( toℕ<n; fromℕ'; toFromId' )
```

<!--en-->
Equality of two elements of `V♯`{.Agda} is a null proposition (`nullPath`{.Agda}), so a sheaf existential `∥ X ∥♯[ ℓ ]`{.Agda} can be eliminated into it. The helper `recPath`{.Agda} packages this: from a function `X → x ≡ y`{.Agda} and a sheaf existential of `X`{.Agda} it produces `x ≡ y`{.Agda}. Below it is the form in which a sheaf existential of witnesses is used to prove an equality.
<!--zh-->
`V♯`{.Agda} 的两个元素相等是零化命题 (`nullPath`{.Agda})，所以可以把层化存在量化 `∥ X ∥♯[ ℓ ]`{.Agda} 消去到相等中。辅助函数 `recPath`{.Agda} 打包了这一点：由函数 `X → x ≡ y`{.Agda} 和 `X`{.Agda} 的层化存在量化，得到 `x ≡ y`{.Agda}。下文正是这样用见证的层化存在量化来证明相等的。
<!--ja-->
`V♯`{.Agda} の二つの要素が等しいことは零化命題 (`nullPath`{.Agda}) なので、層化存在量化 `∥ X ∥♯[ ℓ ]`{.Agda} をその中へ除去できる。補助関数 `recPath`{.Agda} はこれをまとめたもので、関数 `X → x ≡ y`{.Agda} と `X`{.Agda} の層化存在量化から `x ≡ y`{.Agda} を作る。以下では、証人の層化存在量化から等式を証明するときにこの形を使う。
<!--/-->

```agda
private
  recPath : ∀ {ℓx} {X : Type ℓx} {x y : V♯} → (X → x ≡ y) → ∥ X ∥♯[ ℓ ] → x ≡ y
  recPath {x = x} {y} f t = rec♯ ((x ≡ y) , trunc x y) (nullPath x y) f t
```

<!--en-->
The von Neumann numeral `# k`{.Agda} is an element of `V♯`{.Agda}, and `nn k`{.Agda} pairs it with the proof `numL k`{.Agda} that it is constructible, so that it is an element of `S`{.Agda}. Numerals play three roles below. They mark the exact domains of finite environments, zero is the initial value of the fold and the default value of `ext`{.Agda}, and the numeral of the length tags the finished fold.
<!--zh-->
冯·诺伊曼数码 `# k`{.Agda} 是 `V♯`{.Agda} 的元素，`nn k`{.Agda} 把它与其可构造性证明 `numL k`{.Agda} 配成对，成为 `S`{.Agda} 的元素。数码在下文有三种用途：它们标记有限环境的准确定义域；数码零是折叠的初值，也是 `ext`{.Agda} 的默认值；长度的数码则为完成的折叠加上标签。
<!--ja-->
フォン・ノイマン数項 `# k`{.Agda} は `V♯`{.Agda} の要素であり、`nn k`{.Agda} はそれを構成可能であることの証明 `numL k`{.Agda} と対にして `S`{.Agda} の要素にする。数項は以下で三つの役割をもつ。有限環境の正確な定義域を示し、零は畳み込みの初期値と `ext`{.Agda} の既定値になり、長さの数項は完了した畳み込みにタグを付ける。
<!--/-->

```agda
nn : ℕ → S
nn k = # k , numL k
```

<!--en-->
## Collecting all finite sequences over a set

**Definition** (`SeqIx`{.Agda}) A sequence over a constructible set `A`{.Agda} is a length `n`{.Agda} together with an environment `Ix A n`{.Agda}, a function from the positions `Fin n`{.Agda} to the indices of `A`{.Agda}. The type `Ix A n`{.Agda} lives in `Type ℓ`{.Agda}, so the type `SeqIx A`{.Agda} of sequences of all lengths is small. This is the sequence as the metatheory sees it; the set of `L`{.Agda} that codes a sequence is the graph of the environment, defined next.
<!--zh-->
## 收集一个集合上的全部有限序列

**定义** (`SeqIx`{.Agda}) 可构造集合 `A`{.Agda} 上的序列，是长度 `n`{.Agda} 连同环境 `Ix A n`{.Agda}，即从位置 `Fin n`{.Agda} 到 `A`{.Agda} 的指标的函数。类型 `Ix A n`{.Agda} 位于 `Type ℓ`{.Agda}，所以收集各种长度序列的类型 `SeqIx A`{.Agda} 是小类型。这是元理论所看到的序列；在 `L`{.Agda} 中编码序列的集合是环境的图，随后定义。
<!--ja-->
## 集合上のすべての有限列を集める

**定義** (`SeqIx`{.Agda}) 構成可能集合 `A`{.Agda} の上の列とは、長さ `n`{.Agda} と環境 `Ix A n`{.Agda}、すなわち位置 `Fin n`{.Agda} から `A`{.Agda} の添字への関数の対である。型 `Ix A n`{.Agda} は `Type ℓ`{.Agda} にあるので、あらゆる長さの列を集める型 `SeqIx A`{.Agda} は小さい。これはメタ理論から見た列であり、`L`{.Agda} の中で列を符号化する集合は環境のグラフで、この後で定義される。
<!--/-->

```agda
SeqIx : S → Type ℓ
SeqIx A = Σ[ n ∶ ℕ ] Ix A n
```

<!--en-->
The lemma `smallDom`{.Agda} turns the small family of all environment graphs over `A`{.Agda} into one constructible set `amb A`{.Agda} that contains each of them, whatever its length. This is only a common container. The exact collection of finite sequences is carved out of it by separation below.
<!--zh-->
引理 `smallDom`{.Agda} 把 `A`{.Agda} 上全部环境图所成的小族变成一个可构造集合 `amb A`{.Agda}，无论长度多少，每个环境图都属于它。这只是公共容器，准确的有限序列之集由下文的分离从中刻出。
<!--ja-->
補題 `smallDom`{.Agda} は、`A`{.Agda} の上のすべての環境グラフからなる小さな族を、長さにかかわらずそのどれをも含む一つの構成可能集合 `amb A`{.Agda} に変える。これは共通の容器にすぎず、有限列の正確な集まりは、この後の分出によってその中から刻み出される。
<!--/-->

```agda
private
  amb : (A : S) → S
  amb A = smallDom (SeqIx A) (λ p → envS A (p .snd)) .fst
```

<!--en-->
For a particular length `n`{.Agda} and environment `g`{.Agda}, the graph `envS A g`{.Agda} belongs to the container `amb A`{.Agda}. This is the first half of the membership condition of separation; the defining formula will supply the second half, the exact finite-environment condition.
<!--zh-->
对特定的长度 `n`{.Agda} 与环境 `g`{.Agda}，图 `envS A g`{.Agda} 属于容器 `amb A`{.Agda}。这是分离的成员条件的前一半，后一半是准确的有限环境条件，由定义公式提供。
<!--ja-->
特定の長さ `n`{.Agda} と環境 `g`{.Agda} に対し、グラフ `envS A g`{.Agda} は容器 `amb A`{.Agda} に属する。これは分出の所属条件の前半であり、後半である正確な有限環境の条件は定義の論理式が与える。
<!--/-->

```agda
  amb-in : (A : S) (p : SeqIx A) → (envS A (p .snd)) .fst ∈ᵗ (amb A) .fst
  amb-in A = smallDom (SeqIx A) (λ p → envS A (p .snd)) .snd
```

<!--en-->
The formula `seqFo A`{.Agda} has one free variable `x`{.Agda}. It says that for some member `d`{.Agda} of `ω`{.Agda} and some `b`{.Agda} equal to `A`{.Agda}, the set `x`{.Agda} is an environment over `b`{.Agda} with domain `d`{.Agda}, where `envOverAt`{.Agda} is the formula of the environment chapters that expresses this. At this point the length is only known to be an element of `ω`{.Agda}. Recovering a natural number from it is a later step and its result stays inside a sheaf existential.
<!--zh-->
公式 `seqFo A`{.Agda} 有一个自由变元 `x`{.Agda}。它说：对 `ω`{.Agda} 的某个元素 `d`{.Agda} 和某个等于 `A`{.Agda} 的 `b`{.Agda}，集合 `x`{.Agda} 是取值于 `b`{.Agda}、定义域为 `d`{.Agda} 的环境，其中 `envOverAt`{.Agda} 是环境各章中表达这一点的公式。此刻只知道长度是 `ω`{.Agda} 的元素；从中恢复自然数是稍后的一步，其结果仍在层化存在量化之内。
<!--ja-->
論理式 `seqFo A`{.Agda} は自由変数 `x`{.Agda} を一つもつ。`ω`{.Agda} のある要素 `d`{.Agda} と `A`{.Agda} に等しいある `b`{.Agda} について、集合 `x`{.Agda} が `b`{.Agda} 上の環境で定義域が `d`{.Agda} であることを述べる。ここで `envOverAt`{.Agda} は、環境の諸章でこれを表す論理式である。この時点では、長さは `ω`{.Agda} の要素であることしか分かっていない。そこから自然数を復元するのは後の段階であり、その結果は層化存在量化の内側にとどまる。
<!--/-->

```agda
seqFo : S → Formula S 1
seqFo A = ∃̇∈ (con ωʟ) (∃̇ ( (var zero ≐ con A)
                        ∧̇ envOverAt (suc (suc zero)) (suc zero) zero ))
```

<!--en-->
**Definition** (`seqL`{.Agda}) Separation now removes the surplus elements of the container. The formula `seqFo A`{.Agda} quantifies over all of `L`{.Agda}, so this is separation for an arbitrary formula (`hasSeparationL`{.Agda}), where this chapter relies on null resizing through an imported chapter. The set `seqL A`{.Agda} contains exactly those elements of the container that satisfy the description. Keeping the definition opaque affects normalization only; the content is fixed by the membership equation that follows.
<!--zh-->
**定义** (`seqL`{.Agda}) 现在用分离去除容器中的多余元素。公式 `seqFo A`{.Agda} 对整个 `L`{.Agda} 量化，所以这是对任意公式的分离 (`hasSeparationL`{.Agda})，也是本章通过所导入的章节依赖零化命题降级的一处。集合 `seqL A`{.Agda} 恰好包含容器中满足该描述的元素。保持定义不透明只影响归一化；其内容由随后给出的成员关系等式完全确定。
<!--ja-->
**定義** (`seqL`{.Agda}) ここで分出を用いて、容器に含まれる余分な要素を除く。論理式 `seqFo A`{.Agda} は `L`{.Agda} 全体にわたって量化するので、これは任意の論理式による分出 (`hasSeparationL`{.Agda}) であり、本章がインポートした章を通じて零化命題リサイズに依拠する箇所の一つである。集合 `seqL A`{.Agda} は、容器の要素のうちこの記述を満たすものをちょうど含む。定義を不透明に保つことは正規化にだけ影響し、内容は続く所属の等式によって完全に定まる。
<!--/-->

```agda
opaque
  seqL : S → S
  seqL A = hasSeparationL (amb A) (seqFo A) .fst .fst
```

<!--en-->
**Lemma** (`seqL-spec`{.Agda}) An element belongs to `seqL A`{.Agda} precisely when it lies in the container and satisfies `seqFo A`{.Agda}. The container shows that the collection is a set, and the formula makes it exact; neither alone characterizes the finite sequences.
<!--zh-->
**引理** (`seqL-spec`{.Agda}) 一个元素属于 `seqL A`{.Agda}，当且仅当它属于容器，并且满足 `seqFo A`{.Agda}。容器保证这批对象组成集合，公式保证其准确；任何一部分单独都不能刻画有限序列。
<!--ja-->
**補題** (`seqL-spec`{.Agda}) ある要素が `seqL A`{.Agda} に属すのは、それが容器に属し、かつ `seqFo A`{.Agda} を満たすとき、そしてそのときに限る。容器は集まりが集合であることを保証し、論理式がそれを正確にする。どちらか一方だけでは有限列を特徴づけられない。
<!--/-->

```agda
  seqL-spec : (A x : S) → (x ∈ˢ seqL A)
            ≡ ((x ∈ˢ amb A) ∧̃ ((x ∷ []) ⊨ seqFo A))
  seqL-spec A = hasSeparationL (amb A) (seqFo A) .fst .snd
```

<!--en-->
**Lemma** (`seqL-in`{.Agda}) Every member of the environment set `envSet A n`{.Agda} of length `n`{.Agda} belongs to `seqL A`{.Agda}.

**Proof** A member of `envSet A n`{.Agda} is the graph of an environment only under a sheaf existential, so `recΩ`{.Agda} eliminates it into the null proposition `x ∈ seqL A`{.Agda}. It remains to treat one representative: an environment `g`{.Agda} and an equality of `x`{.Agda} with its graph `envS A g`{.Agda}.
<!--zh-->
**引理** (`seqL-in`{.Agda}) 长度为 `n`{.Agda} 的环境集 `envSet A n`{.Agda} 的每个元素都属于 `seqL A`{.Agda}。

**证明** `envSet A n`{.Agda} 的元素只是在层化存在量化之下才是某个环境的图，所以用 `recΩ`{.Agda} 把它消去到零化命题 `x ∈ seqL A`{.Agda} 中。剩下的是处理一个代表：环境 `g`{.Agda}，以及 `x`{.Agda} 与其图 `envS A g`{.Agda} 的相等。
<!--ja-->
**補題** (`seqL-in`{.Agda}) 長さ `n`{.Agda} の環境集合 `envSet A n`{.Agda} のすべての要素は `seqL A`{.Agda} に属する。

**証明** `envSet A n`{.Agda} の要素は、層化存在量化の下でだけ何らかの環境のグラフであるから、`recΩ`{.Agda} で零化命題 `x ∈ seqL A`{.Agda} の中へ除去する。残るのは一つの代表の扱いである。環境 `g`{.Agda} と、`x`{.Agda} がそのグラフ `envS A g`{.Agda} に等しいという等式である。
<!--/-->

```agda
seqL-in : (A : S) (n : ℕ) (x : S)
        → x .fst ∈ᵗ (envSet A n) .fst → x .fst ∈ᵗ (seqL A) .fst
seqL-in A n x hx = recΩ (x .fst ∈ (seqL A) .fst) from (envSet-out A n x hx)
  where
  from : Σ[ g ∶ Ix A n ] (x .fst ≡ (envS A g) .fst) → x .fst ∈ᵗ (seqL A) .fst
```

<!--en-->
The element `x`{.Agda} is replaced by the graph `envS A g`{.Agda} along the equality. For the graph, the specification `seqL-spec`{.Agda} turns membership in `seqL A`{.Agda} into a pair, whose first component is the membership in the container, given by `amb-in`{.Agda}.
<!--zh-->
沿着相等，元素 `x`{.Agda} 被换成图 `envS A g`{.Agda}。对这个图，规格 `seqL-spec`{.Agda} 把属于 `seqL A`{.Agda} 化为一个对，其第一分量是属于容器，由 `amb-in`{.Agda} 给出。
<!--ja-->
等式に沿って、要素 `x`{.Agda} はグラフ `envS A g`{.Agda} に置き換えられる。このグラフに対し、仕様 `seqL-spec`{.Agda} は `seqL A`{.Agda} への所属を対に変え、その第一成分は容器への所属で、`amb-in`{.Agda} が与える。
<!--/-->

```agda
  from (g , e) = subst (λ w → w ∈ᵗ (seqL A) .fst) (sym e) canonical
    where
    canonical : (envS A g) .fst ∈ᵗ (seqL A) .fst
    canonical = subst ⟨_⟩♯ (sym (seqL-spec A (envS A g)))
      ( amb-in A (n , g)
```

<!--en-->
The second component is the formula `seqFo A`{.Agda} at the graph. Its witnesses are the numeral `nn n`{.Agda} of the length, with `#∈ω n`{.Agda} for its membership in `ω`{.Agda}, then `A`{.Agda} itself with `refl`{.Agda}, and finally `envOver A g`{.Agda}, which says that the graph is an environment over `A`{.Agda}. Each existential is introduced by `∣_∣♯`{.Agda}.
<!--zh-->
第二分量是公式 `seqFo A`{.Agda} 在这个图处成立。它的见证依次是：长度的数码 `nn n`{.Agda}，其属于 `ω`{.Agda} 由 `#∈ω n`{.Agda} 给出；然后是 `A`{.Agda} 本身与 `refl`{.Agda}；最后是 `envOver A g`{.Agda}，它说该图是 `A`{.Agda} 上的环境。每个存在量化都由 `∣_∣♯`{.Agda} 引入。
<!--ja-->
第二成分は、このグラフで論理式 `seqFo A`{.Agda} が成り立つことである。その証人は順に、長さの数項 `nn n`{.Agda} (`ω`{.Agda} への所属は `#∈ω n`{.Agda})、`A`{.Agda} 自身と `refl`{.Agda}、そして、グラフが `A`{.Agda} 上の環境であることを述べる `envOver A g`{.Agda} である。各存在量化は `∣_∣♯`{.Agda} で導入される。
<!--/-->

```agda
      , ∣ nn n , (#∈ω n , ∣ A , (refl , envOver A g) ∣♯) ∣♯ )
```

<!--en-->
**Lemma** (`seqL-out`{.Agda}) Membership in `seqL A`{.Agda} gives, under a sheaf existential, a natural number `n`{.Agda} such that the element is a member of `envSet A n`{.Agda}.

**Proof** The proof drops the container component of the separation equation and reads the existential information off the formula; it chooses no length uniformly for all members. The target is again a sheaf existential, so `bind♯`{.Agda} opens the witnesses of the formula one after the other, starting from `step1`{.Agda} below.
<!--zh-->
**引理** (`seqL-out`{.Agda}) 属于 `seqL A`{.Agda} 在层化存在量化之下给出某个自然数 `n`{.Agda}，使该元素属于 `envSet A n`{.Agda}。

**证明** 证明舍去分离等式中的容器分量，从公式读取存在信息，并没有为所有元素一致地选取长度。目标同样是层化存在量化，所以 `bind♯`{.Agda} 依次打开公式的各个见证，起点是下面的 `step1`{.Agda}。
<!--ja-->
**補題** (`seqL-out`{.Agda}) `seqL A`{.Agda} への所属から、層化存在量化の下で、その要素が `envSet A n`{.Agda} に属するような自然数 `n`{.Agda} が得られる。

**証明** 証明は分出の等式のうち容器の成分を捨て、論理式から存在の情報を読み取るもので、すべての要素に対して長さを一様に選ぶわけではない。目標もまた層化存在量化なので、`bind♯`{.Agda} が論理式の証人を一つずつ開き、その出発点が下の `step1`{.Agda} である。
<!--/-->

```agda
seqL-out : (A x : S) → x .fst ∈ᵗ (seqL A) .fst
         → ∥ Σ[ n ∶ ℕ ] x .fst ∈ᵗ (envSet A n) .fst ∥♯[ ℓ ]
seqL-out A x hx = bind♯ (subst ⟨_⟩♯ (seqL-spec A x) hx .snd) step1
  where
  step2 : (d : S) (k : ℕ) → d .fst ≡ # k
```

<!--en-->
Inside one branch, suppose the domain object `d`{.Agda} has been identified with the numeral `# k`{.Agda}, the base object `b`{.Agda} with `A`{.Agda}, and `x`{.Agda} satisfies the environment condition `envOverAt`{.Agda}. For these fixed witnesses the module `Recover`{.Agda} of the environment chapter produces an environment `g`{.Agda} of length `k`{.Agda} and identifies `x`{.Agda} with its graph. The result is wrapped again by `∣_∣♯`{.Agda}, so this local construction does not choose a length for `x`{.Agda}.
<!--zh-->
在一个分支内，设定义域对象 `d`{.Agda} 已与数码 `# k`{.Agda} 等同，底对象 `b`{.Agda} 已与 `A`{.Agda} 等同，且 `x`{.Agda} 满足环境条件 `envOverAt`{.Agda}。对这些固定的见证，环境章节的模块 `Recover`{.Agda} 构造长度为 `k`{.Agda} 的环境 `g`{.Agda}，并把 `x`{.Agda} 与其图等同。结果再次由 `∣_∣♯`{.Agda} 包起，所以这项局部构造并没有为 `x`{.Agda} 选定长度。
<!--ja-->
一つの分岐の中で、定義域の対象 `d`{.Agda} が数項 `# k`{.Agda} と、基礎の対象 `b`{.Agda} が `A`{.Agda} と同一視され、`x`{.Agda} が環境条件 `envOverAt`{.Agda} を満たすとする。これらの固定された証人に対し、環境の章のモジュール `Recover`{.Agda} が長さ `k`{.Agda} の環境 `g`{.Agda} を作り、`x`{.Agda} をそのグラフと同一視する。結果は再び `∣_∣♯`{.Agda} で包まれるので、この局所的な構成は `x`{.Agda} の長さを選ぶものではない。
<!--/-->

```agda
        → Σ[ b ∶ S ] ((b .fst ≡ A .fst)
             × ⟨ (b ∷ d ∷ x ∷ []) ⊨ envOverAt (suc (suc zero)) (suc zero) zero ⟩♯)
        → ∥ Σ[ n ∶ ℕ ] x .fst ∈ᵗ (envSet A n) .fst ∥♯[ ℓ ]
  step2 d k q (b , eb , hov) =
    ∣ k , subst (λ w → w ∈ᵗ (envSet A k) .fst) (sym R.recovers) (envSet-in A R.g) ∣♯
```

<!--en-->
For the fixed length `k`{.Agda}, the environment clauses determine every entry: exactness of the domain gives an entry at each position, single-valuedness makes that entry unique, and the range condition places it in the presentation of `A`{.Agda}. Extensionality, with the clause that every member of the graph is an ordered pair, then identifies the whole set `x`{.Agda} with the graph of the recovered environment.
<!--zh-->
对固定的长度 `k`{.Agda}，环境的各条件决定每个条目：准确的定义域使每个位置都有条目，单值性使该条目唯一，取值条件把它放入 `A`{.Agda} 的呈现中。随后外延性再加上「图的每个元素都是有序对」这一条，就把整个集合 `x`{.Agda} 与恢复出的环境的图等同。
<!--ja-->
長さ `k`{.Agda} を固定すると、環境の各条件が各項目を定める。正確な定義域が各位置に項目を与え、一価性がその項目を一意にし、値の条件がそれを `A`{.Agda} の提示に置く。さらに、グラフのすべての要素が順序対であるという条件を加えて外延性を用いると、集合 `x`{.Agda} 全体が復元された環境のグラフと同一視される。
<!--/-->

```agda
    where
    module R = Recover A k (b ∷ d ∷ x ∷ []) (suc (suc zero)) (suc zero) zero
                 q eb hov using ( g; recovers )
```

<!--en-->
The remaining step eliminates the membership of `d`{.Agda} in `ω`{.Agda}. A member of `ω`{.Agda} is a numeral, but again only under a sheaf existential. `step1`{.Agda} collects the data: the object `d`{.Agda} with its membership in `ω`{.Agda}, and the sheaf existential of a base object `b`{.Agda} equal to `A`{.Agda} that satisfies the environment condition.
<!--zh-->
剩下的一步消去 `d`{.Agda} 属于 `ω`{.Agda} 这一事实。`ω`{.Agda} 的元素是某个数码，但同样只是在层化存在量化之下。`step1`{.Agda} 汇集所需数据：对象 `d`{.Agda} 及其属于 `ω`{.Agda} 的证明，以及等于 `A`{.Agda} 且满足环境条件的底对象 `b`{.Agda} 的层化存在量化。
<!--ja-->
残りの段階は、`d`{.Agda} の `ω`{.Agda} への所属を消去する。`ω`{.Agda} の要素は数項であるが、これも層化存在量化の下でだけである。`step1`{.Agda} は必要なデータをまとめる。対象 `d`{.Agda} とその `ω`{.Agda} への所属、そして `A`{.Agda} に等しく環境条件を満たす基礎の対象 `b`{.Agda} の層化存在量化である。
<!--/-->

```agda
  step1 : Σ[ d ∶ S ] (d .fst ∈ᵗ ω
            × ∥ Σ[ b ∶ S ] ((b .fst ≡ A .fst)
                 × ⟨ (b ∷ d ∷ x ∷ []) ⊨ envOverAt (suc (suc zero)) (suc zero) zero ⟩♯) ∥♯[ ℓ ])
        → ∥ Σ[ n ∶ ℕ ] x .fst ∈ᵗ (envSet A n) .fst ∥♯[ ℓ ]
  step1 (d , d∈ω , h) =
```

<!--en-->
The lemma `SQ.FiniteBase.ω-mem→numeral`{.Agda} turns the membership of `d`{.Agda} in `ω`{.Agda} into a numeral, under a sheaf existential. The numeral feeds `step2`{.Agda}, which completes the reading direction.
<!--zh-->
引理 `SQ.FiniteBase.ω-mem→numeral`{.Agda} 在层化存在量化之下，把 `d`{.Agda} 属于 `ω`{.Agda} 化为一个数码。该数码交给 `step2`{.Agda}，读取方向因此完成。
<!--ja-->
補題 `SQ.FiniteBase.ω-mem→numeral`{.Agda} は、層化存在量化の下で、`d`{.Agda} の `ω`{.Agda} への所属を数項に変える。その数項が `step2`{.Agda} に渡され、読みの方向が完成する。
<!--/-->

```agda
    bind♯ (SQ.FiniteBase.ω-mem→numeral (d .fst) d∈ω) (λ kq → bind♯ h (step2 d (kq .fst) (kq .snd)))
```

<!--en-->
## Folding a finite sequence into one ordinal code

Fix an infinite ordinal `α`{.Agda} and an internal coded injection of `prodL α`{.Agda} into `α`{.Agda}. The module `Code`{.Agda} takes this injection as data: a constructible graph `F`{.Agda} and four clauses about it. The clause `sv`{.Agda} says that `F`{.Agda} is single-valued, `dm`{.Agda} that its domain is exactly the product `prodL α`{.Agda}, `ij`{.Agda} that it is injective, and `ran`{.Agda} that every value recorded by `F`{.Agda} belongs to `α`{.Agda}. The ordinal `α`{.Agda} is given by `oα`{.Agda}, and its infinitude takes the form `α∉ω`{.Agda}, that `α`{.Agda} is not a member of `ω`{.Agda}. Using `F`{.Agda} as a pairing function, the module codes a finite sequence by folding it and tagging the result with its length.
<!--zh-->
## 把有限序列折叠成一个序数码

固定一个无穷序数 `α`{.Agda} 和 `prodL α`{.Agda} 到 `α`{.Agda} 的一条内部编码单射。模块 `Code`{.Agda} 把这条单射作为数据：一个可构造图 `F`{.Agda}，以及关于它的四条子句。子句 `sv`{.Agda} 说 `F`{.Agda} 单值，`dm`{.Agda} 说它的定义域恰为乘积 `prodL α`{.Agda}，`ij`{.Agda} 说它是单射，`ran`{.Agda} 说 `F`{.Agda} 记录的每个值都属于 `α`{.Agda}。序数性由 `oα`{.Agda} 给出，无穷性取 `α∉ω`{.Agda} 的形式，即 `α`{.Agda} 不属于 `ω`{.Agda}。模块把 `F`{.Agda} 当作配对函数，折叠有限序列，再以长度为结果加标签，从而给序列编码。
<!--ja-->
## 有限列を一つの順序数コードへ畳み込む

無限順序数 `α`{.Agda} と、`prodL α`{.Agda} から `α`{.Agda} への内部の符号化された単射を固定する。モジュール `Code`{.Agda} はこの単射をデータとしてとる。すなわち構成可能なグラフ `F`{.Agda} と、それについての四つの条件である。条件 `sv`{.Agda} は `F`{.Agda} が一価であること、`dm`{.Agda} はその定義域がちょうど積 `prodL α`{.Agda} であること、`ij`{.Agda} は単射であること、`ran`{.Agda} は `F`{.Agda} が記録するすべての値が `α`{.Agda} に属することを述べる。順序数であることは `oα`{.Agda} が与え、無限性は `α`{.Agda} が `ω`{.Agda} の要素でないという形 `α∉ω`{.Agda} で与えられる。このモジュールは `F`{.Agda} を対の関数として用いて有限列を畳み込み、結果に長さのタグを付けることで、列を符号化する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Code (α : S) (oα : IsOrd (α .fst)) (α∉ω : α .fst ∈ᵗ ω → ⊥₀)
            (F : S)
            (sv : ⟨ (F ∷ prodL α ∷ []) ⊨ svAt zero ⟩♯)
            (dm : ⟨ (F ∷ prodL α ∷ []) ⊨ domAt zero (suc zero) ⟩♯)
            (ij : ⟨ (F ∷ prodL α ∷ []) ⊨ injAt zero ⟩♯)
            (ran : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst
                 → y .fst ∈ᵗ α .fst) where
```
</summary>
<div class="submodule-fold-content">


<!--en-->
The last hypothesis `ran`{.Agda} is the range condition stated in the metatheory: every value recorded by the graph belongs to `α`{.Agda}. Together, the four clauses say that `F`{.Agda} is an internal coded injection from `prodL α`{.Agda} into `α`{.Agda}.
<!--zh-->
最后一条假设 `ran`{.Agda} 是在元理论中陈述的值域条件：图记录的每个值都属于 `α`{.Agda}。四条子句合起来说：`F`{.Agda} 是从 `prodL α`{.Agda} 到 `α`{.Agda} 的内部编码单射。
<!--ja-->
最後の仮定 `ran`{.Agda} は、メタ理論で述べた値域の条件である。グラフに記録されたすべての値は `α`{.Agda} に属する。四つの条件を合わせて、`F`{.Agda} が `prodL α`{.Agda} から `α`{.Agda} への内部の符号化された単射であることを言う。
<!--/-->

<!--en-->
### Inputs and values of the pairing graph

The inputs and the values of the pairing live in one type `M`{.Agda}: a constructible set together with a proof that it belongs to `α`{.Agda}. An entry of the product must lie in `α`{.Agda}, and so must every value.
<!--zh-->
### 配对图的输入与取值

配对的输入与取值都在同一个类型 `M`{.Agda} 中：一个可构造集合，配上它属于 `α`{.Agda} 的证明。乘积的条目必须落在 `α`{.Agda} 中，每个值也一样。
<!--ja-->
### 対のグラフの入力と値

対の入力も値も一つの型 `M`{.Agda} に属する。構成可能な集合と、それが `α`{.Agda} に属することの証明の対である。積の項目も、すべての値も、`α`{.Agda} の中になければならない。
<!--/-->

```agda
  M : Type (ℓ-suc ℓ)
  M = Σ[ v ∶ S ] (v .fst ∈ᵗ α .fst)
```

<!--en-->
A numeral is an element of `M`{.Agda}. Since `α`{.Agda} is not a member of `ω`{.Agda}, the lemma `ω⊆`{.Agda} shows that `α`{.Agda} contains every numeral. This is the only use of the infinitude of `α`{.Agda} in the fold.
<!--zh-->
数码是 `M`{.Agda} 的元素：由于 `α`{.Agda} 不属于 `ω`{.Agda}，引理 `ω⊆`{.Agda} 表明 `α`{.Agda} 包含每个数码。这是无穷性在折叠中的唯一用场。
<!--ja-->
数項は `M`{.Agda} の要素である。`α`{.Agda} が `ω`{.Agda} の要素でないので、補題 `ω⊆`{.Agda} により `α`{.Agda} はすべての数項を含む。これが、畳み込みにおける `α`{.Agda} の無限性の唯一の用途である。
<!--/-->

```agda
  num : ℕ → M
  num k = nn k , ω⊆ (α .fst) oα α∉ω (# k) (#∈ω k)
```

<!--en-->
An index of the presentation of `α`{.Agda} is also an element of `M`{.Agda}. Its set `⟪ α .fst ⟫↪ m`{.Agda} is constructible because it is a member of the constructible set `α`{.Agda}, by `isL-trans`{.Agda}, and its membership in `α`{.Agda} is `member`{.Agda}.
<!--zh-->
`α`{.Agda} 的呈现指标同样是 `M`{.Agda} 的元素。它所指的集合 `⟪ α .fst ⟫↪ m`{.Agda} 可构造，因为它是可构造集合 `α`{.Agda} 的元素 (由 `isL-trans`{.Agda})；它属于 `α`{.Agda} 由 `member`{.Agda} 给出。
<!--ja-->
`α`{.Agda} の提示の添字も `M`{.Agda} の要素である。それが指す集合 `⟪ α .fst ⟫↪ m`{.Agda} は構成可能集合 `α`{.Agda} の要素なので構成可能であり (`isL-trans`{.Agda})、`α`{.Agda} への所属は `member`{.Agda} が与える。
<!--/-->

```agda
  up : ⟪ α .fst ⟫ → M
  up m = (⟪ α .fst ⟫↪ m , isL-trans {x = α .fst} {y = ⟪ α .fst ⟫↪ m} (member (α .fst) m) (α .snd))
       , member (α .fst) m
```

<!--en-->
### Applying the pairing graph

Single-valuedness and the exact domain turn the graph `F`{.Agda} into a function on the members of `prodL α`{.Agda}. A member of the domain has a value only under a sheaf existential, but the value is unique, and the sheaf existential of a unique element of a sheaf is eliminated by a [definite description]{.term-ref #definite-description}. The module `Extract`{.Agda} does this and yields the function `toFun`{.Agda}, the fact `toFun-graph`{.Agda} that its pairs lie in `F`{.Agda}, and `toFun-inj`{.Agda}. The injectivity of `toFun`{.Agda} is not automatic: it also needs the hypothesis `ij`{.Agda}.
<!--zh-->
### 应用配对图

单值性与准确的定义域把图 `F`{.Agda} 读成 `prodL α`{.Agda} 的元素上的函数。定义域的元素只在层化存在量化之下才有取值，但取值是唯一的，而[层]{.term-ref #sheaf}中唯一元素的层化存在量化可由[限定摹状词]{.term-ref #definite-description}消去。模块 `Extract`{.Agda} 完成这一步，给出函数 `toFun`{.Agda}、事实 `toFun-graph`{.Agda} (它的有序对属于 `F`{.Agda})，以及 `toFun-inj`{.Agda}。`toFun`{.Agda} 的单射性不是自动的：它还需要假设 `ij`{.Agda}。
<!--ja-->
### 対のグラフを適用する

一価性と正確な定義域によって、グラフ `F`{.Agda} は `prodL α`{.Agda} の要素上の関数になる。定義域の要素に値があるのは層化存在量化の下でだけであるが、値は一意であり、[層]{.term-ref #sheaf}の一意な元の層化存在量化は[確定記述]{.term-ref #definite-description}で除去できる。モジュール `Extract`{.Agda} がこれを行い、関数 `toFun`{.Agda}、その対が `F`{.Agda} に属するという事実 `toFun-graph`{.Agda}、そして `toFun-inj`{.Agda} を与える。`toFun`{.Agda} の単射性は自動的ではなく、仮定 `ij`{.Agda} も必要とする。
<!--/-->

```agda
  module E = Extract F (prodL α) sv dm using ( toFun; toFun-graph; toFun-inj )
```

<!--en-->
The pair code of two elements of `M`{.Agda} belongs to the product: both coordinates lie in `α`{.Agda}, and `prodL-in`{.Agda} turns this into membership in `prodL α`{.Agda}. The constructible pair `prʟ`{.Agda} has the ordinary pair `pr`{.Agda} as its underlying set, by `prʟ-fst`{.Agda}, and the equation is used to move the membership along.
<!--zh-->
`M`{.Agda} 的两个元素的对码属于乘积：两个坐标都在 `α`{.Agda} 中，`prodL-in`{.Agda} 把这一点化为属于 `prodL α`{.Agda}。可构造有序对 `prʟ`{.Agda} 的底层集合是通常的对 `pr`{.Agda} (由 `prʟ-fst`{.Agda})，这条等式用来搬运成员关系。
<!--ja-->
`M`{.Agda} の二つの要素の対の符号は積に属する。両方の座標が `α`{.Agda} の中にあり、`prodL-in`{.Agda} がそれを `prodL α`{.Agda} への所属に変える。構成可能な対 `prʟ`{.Agda} の基礎となる集合は通常の対 `pr`{.Agda} であり (`prʟ-fst`{.Agda})、この等式で所属を運ぶ。
<!--/-->

```agda
  opaque
    pairMem : (a u : M) → (prʟ (a .fst) (u .fst)) .fst ∈ᵗ (prodL α) .fst
    pairMem a u = subst (λ w → w ∈ᵗ (prodL α) .fst) (sym (prʟ-fst (a .fst) (u .fst)))
                    (prodL-in α (a .fst) (u .fst) (a .snd) (u .snd))
```

<!--en-->
For an input `x`{.Agda} already known to belong to `prodL α`{.Agda}, the value `val x`{.Agda} is the output that `F`{.Agda} records at `x`{.Agda}. The membership proof is part of the input, because the graph is required to be total on the product exactly, not on every constructible set.
<!--zh-->
对已知属于 `prodL α`{.Agda} 的输入 `x`{.Agda}，`val x`{.Agda} 是 `F`{.Agda} 在 `x`{.Agda} 处记录的输出。成员关系证明是输入数据的一部分，因为图只被要求恰好在该乘积上全域，而非在每个可构造集合上全域。
<!--ja-->
`prodL α`{.Agda} に属すことが分かっている入力 `x`{.Agda} に対し、`val x`{.Agda} は `F`{.Agda} が `x`{.Agda} に記録する出力である。所属の証明も入力データに含めるのは、グラフが全域的であると要求されるのがちょうどこの積の上だけであり、すべての構成可能集合の上ではないからである。
<!--/-->

```agda
  opaque
    val : (x : S) → x .fst ∈ᵗ (prodL α) .fst → S
    val x mx = E.toFun (x , mx)
```

<!--en-->
The pair of the input and the value belongs to `F`{.Agda}. This is the fact that the later lemmas on application consume.
<!--zh-->
输入与取值构成的有序对属于 `F`{.Agda}；后文关于应用的引理使用的正是这一事实。
<!--ja-->
入力と値の対は `F`{.Agda} に属する。これは、後の適用についての補題が使う事実である。
<!--/-->

```agda
    val-graph : (x : S) (mx : x .fst ∈ᵗ (prodL α) .fst)
              → pr (x .fst) ((val x mx) .fst) ∈ᵗ F .fst
    val-graph x mx = E.toFun-graph (x , mx)
```

<!--en-->
The map `val`{.Agda} is injective on the product: if two inputs have equal values, their underlying sets are equal. This is `toFun-inj`{.Agda} with the hypothesis `ij`{.Agda}.
<!--zh-->
`val`{.Agda} 在乘积上是单射：两个输入若取值相等，则它们的底层集合相等。这就是配上假设 `ij`{.Agda} 的 `toFun-inj`{.Agda}。
<!--ja-->
`val`{.Agda} は積の上で単射である。二つの入力の値が等しければ、それらの基礎となる集合も等しい。これは仮定 `ij`{.Agda} を伴う `toFun-inj`{.Agda} である。
<!--/-->

```agda
    val-inj : (x : S) (mx : x .fst ∈ᵗ (prodL α) .fst)
              (x' : S) (mx' : x' .fst ∈ᵗ (prodL α) .fst)
            → (val x mx) .fst ≡ (val x' mx') .fst → x .fst ≡ x' .fst
    val-inj x mx x' mx' = E.toFun-inj ij (x , mx) (x' , mx')
```

<!--en-->
The operation `app a u`{.Agda} evaluates `F`{.Agda} at the internal ordered pair of `a`{.Agda} and `u`{.Agda}. The pair belongs to the product by `pairMem`{.Agda}, and the value is a constructible set because it is produced by `val`{.Agda}. The range clause `ran`{.Agda} adds the proof that it lies in `α`{.Agda}. Hence `app`{.Agda} is closed on the carrier `M`{.Agda}.
<!--zh-->
运算 `app a u`{.Agda} 在 `a`{.Agda} 与 `u`{.Agda} 的内部有序对处求 `F`{.Agda} 的值。该有序对由 `pairMem`{.Agda} 属于乘积；取值由 `val`{.Agda} 给出，所以是可构造集合；值域子句 `ran`{.Agda} 再提供它属于 `α`{.Agda} 的证明。因此 `app`{.Agda} 在载体 `M`{.Agda} 上封闭。
<!--ja-->
演算 `app a u`{.Agda} は、`a`{.Agda} と `u`{.Agda} の内部の順序対における `F`{.Agda} の値を取る。この対は `pairMem`{.Agda} によって積に属し、値は `val`{.Agda} が与えるので構成可能集合であり、値域の条件 `ran`{.Agda} がそれが `α`{.Agda} に属することを証明する。したがって `app`{.Agda} は台 `M`{.Agda} 上で閉じている。
<!--/-->

```agda
  opaque
    app : M → M → M
    app a u = val (prʟ (a .fst) (u .fst)) (pairMem a u)
            , ran (prʟ (a .fst) (u .fst)) (val (prʟ (a .fst) (u .fst)) (pairMem a u))
                (val-graph (prʟ (a .fst) (u .fst)) (pairMem a u))
```

<!--en-->
Evaluation keeps its contact with the internal graph. The lemma `app-graph`{.Agda} says that `F`{.Agda} contains the ordered pair whose first coordinate is the pair code of `a`{.Agda} and `u`{.Agda} and whose second coordinate is `app a u`{.Agda}. The projection equation `prʟ-fst`{.Agda} of the constructible pair identifies the two codes of the input.
<!--zh-->
求值没有失去与内部图的联系。引理 `app-graph`{.Agda} 说：`F`{.Agda} 包含这样的有序对，其第一坐标是 `a`{.Agda} 与 `u`{.Agda} 的对码，第二坐标是 `app a u`{.Agda}。可构造有序对的投影等式 `prʟ-fst`{.Agda} 使输入的两种码得以等同。
<!--ja-->
値を取り出しても、内部グラフとのつながりは失われない。補題 `app-graph`{.Agda} は、第一座標が `a`{.Agda} と `u`{.Agda} の対の符号、第二座標が `app a u`{.Agda} であるような順序対を `F`{.Agda} が含むことを述べる。構成可能な対の射影等式 `prʟ-fst`{.Agda} が、入力の二つの符号を同一視する。
<!--/-->

```agda
    app-graph : (a u : M)
              → pr (pr ((a .fst) .fst) ((u .fst) .fst)) (((app a u) .fst) .fst) ∈ᵗ F .fst
    app-graph a u = subst (λ w → pr w (((app a u) .fst) .fst) ∈ᵗ F .fst)
                      (prʟ-fst (a .fst) (u .fst))
                      (val-graph (prʟ (a .fst) (u .fst)) (pairMem a u))
```

<!--en-->
**Lemma** (`app-inj`{.Agda}) If two applications have equal values, then injectivity of `F`{.Agda} first identifies their inputs, which are the pair codes. Injectivity of the ordered-pair code `pr-inj`{.Agda} then splits that equality into the equality of the first coordinates and the equality of the second coordinates. So one layer of application can be peeled off without constructing an inverse of `F`{.Agda}.
<!--zh-->
**引理** (`app-inj`{.Agda}) 若两次应用的取值相等，`F`{.Agda} 的单射性先使它们的输入，即对码，相等。有序对码的单射性 `pr-inj`{.Agda} 再把这条相等拆成第一坐标的相等与第二坐标的相等。因此可以剥去一层应用，而无需构造 `F`{.Agda} 的逆。
<!--ja-->
**補題** (`app-inj`{.Agda}) 二つの適用の値が等しければ、まず `F`{.Agda} の単射性によって、それらの入力である対の符号が等しくなる。次に順序対の符号の単射性 `pr-inj`{.Agda} が、この等しさを第一座標の等しさと第二座標の等しさに分ける。したがって、`F`{.Agda} の逆を構成せずに、適用を一層ずつ剥がせる。
<!--/-->

```agda
    app-inj : (a u a' u' : M) → ((app a u) .fst) .fst ≡ ((app a' u') .fst) .fst
            → ((a .fst) .fst ≡ (a' .fst) .fst) × ((u .fst) .fst ≡ (u' .fst) .fst)
    app-inj a u a' u' e = pr-inj
      (sym (prʟ-fst (a .fst) (u .fst))
       ∙ val-inj (prʟ (a .fst) (u .fst)) (pairMem a u) (prʟ (a' .fst) (u' .fst)) (pairMem a' u') e
```

<!--en-->
The comparison of the inputs passes from the constructible pair codes to the underlying pairs and back, by `prʟ-fst`{.Agda}. After these transports, `pr-inj`{.Agda} gives exactly the two coordinate equalities that `app-inj`{.Agda} states. No equality of the accompanying membership proofs is needed.
<!--zh-->
对输入的比较先借 `prʟ-fst`{.Agda} 从可构造对码转到底层的对，再转回去。完成这些搬运后，`pr-inj`{.Agda} 恰好给出 `app-inj`{.Agda} 所陈述的两条坐标相等，无需比较随附的成员关系证明。
<!--ja-->
入力の比較では、`prʟ-fst`{.Agda} によって構成可能な対の符号から基礎となる対へ移り、さらに戻る。これらの輸送の後、`pr-inj`{.Agda} が `app-inj`{.Agda} の述べる二つの座標の等しさをちょうど与える。付随する所属の証明を比較する必要はない。
<!--/-->

```agda
       ∙ prʟ-fst (a' .fst) (u' .fst))
```

<!--en-->
**Lemma** (`app-uniq`{.Agda}) If `F`{.Agda} records some value `w`{.Agda} at the pair of `a`{.Agda} and `u`{.Agda}, then `w`{.Agda} is the value `app a u`{.Agda} that was already extracted. This is the single-valuedness of the graph, and it does not use injectivity.
<!--zh-->
**引理** (`app-uniq`{.Agda}) 若 `F`{.Agda} 在 `a`{.Agda} 与 `u`{.Agda} 的对处记录了某个取值 `w`{.Agda}，则 `w`{.Agda} 就是已经提取的取值 `app a u`{.Agda}。这是图的单值性，不用单射性。
<!--ja-->
**補題** (`app-uniq`{.Agda}) `F`{.Agda} が `a`{.Agda} と `u`{.Agda} の対にある値 `w`{.Agda} を記録しているなら、`w`{.Agda} はすでに取り出した値 `app a u`{.Agda} である。これはグラフの一価性であり、単射性は使わない。
<!--/-->

```agda
    app-uniq : (a u : M) (w : S)
             → pr (pr ((a .fst) .fst) ((u .fst) .fst)) (w .fst) ∈ᵗ F .fst
             → w .fst ≡ ((app a u) .fst) .fst
    app-uniq a u w h =
      svAt-out zero (F ∷ prodL α ∷ []) sv (prʟ (a .fst) (u .fst)) w ((app a u) .fst)
```

<!--en-->
To apply the single-valuedness clause `sv`{.Agda}, the given membership is first moved from the pair code to the constructible pair that `val`{.Agda} uses. It is then compared with `val-graph`{.Agda}, the canonical membership of the extracted value. Both entries now have the same input, so `svAt-out`{.Agda} identifies their outputs.
<!--zh-->
为应用单值性子句 `sv`{.Agda}，先把给定的成员关系从对码搬运到 `val`{.Agda} 所用的可构造对，再与 `val-graph`{.Agda} 给出的、所提取取值的典范成员关系比较。此时两条记录有相同的输入，`svAt-out`{.Agda} 便使它们的输出相等。
<!--ja-->
一価性の条件 `sv`{.Agda} を適用するため、まず与えられた所属を、対の符号から `val`{.Agda} が用いる構成可能な対へ運ぶ。次に、それを抽出された値の標準的な所属 `val-graph`{.Agda} と比較する。二つの項目は同じ入力をもつので、`svAt-out`{.Agda} がそれらの出力を同一視する。
<!--/-->

```agda
        (subst (λ z → pr z (w .fst) ∈ᵗ F .fst) (sym (prʟ-fst (a .fst) (u .fst))) h)
        (val-graph (prʟ (a .fst) (u .fst)) (pairMem a u))
```

<!--en-->
### Folding a sequence along the graph

**Definition** (`ext`{.Agda}) The environment reader is extended to a total function on the natural numbers: past the end of the sequence it returns the numeral zero. This default value has no meaning for the sequence, and every later use reads `ext`{.Agda} only at indices below the length.
<!--zh-->
### 沿图折叠序列

**定义** (`ext`{.Agda}) 环境读取被延拓为自然数上的全函数：越过序列末尾后返回数码零。这个默认值对序列没有意义，后文的一切使用都只在长度以下的索引处读取 `ext`{.Agda}。
<!--ja-->
### グラフに沿って列を畳み込む

**定義** (`ext`{.Agda}) 環境の読みは、自然数の上の全域的な関数へ延長される。列の末尾を越えると零の数項を返す。この既定値は列にとって意味をもたず、後の使用はすべて、長さより下の添字でだけ `ext`{.Agda} を読む。
<!--/-->

```agda
  ext : (n : ℕ) → (Fin n → ⟪ α .fst ⟫) → ℕ → M
  ext 0    g k       = num zero
  ext (suc n) g 0    = up (g zero)
  ext (suc n) g (suc k) = ext n (λ i → g (suc i)) k
```

<!--en-->
**Lemma** (`ext-at`{.Agda}) At every position below the length, the extension reads back exactly the entry of the sequence, by recursion on the position.
<!--zh-->
**引理** (`ext-at`{.Agda}) 由对位置的递归，在长度以下的每个位置处，延拓读回的恰是序列的该条目。
<!--ja-->
**補題** (`ext-at`{.Agda}) 位置についての再帰により、長さより下のどの位置でも、延長は列のその項目をちょうど読み戻す。
<!--/-->

```agda
  ext-at : (n : ℕ) (g : Fin n → ⟪ α .fst ⟫) (i : Fin n) → ext n g (toℕ i) ≡ up (g i)
  ext-at (suc n) g zero    = refl
  ext-at (suc n) g (suc i) = ext-at n (λ j → g (suc j)) i
```

<!--en-->
**Definition** (`chain`{.Agda}) For a length `n`{.Agda} and a sequence `g`{.Agda}, the state `chain n g k`{.Agda} is defined by recursion on the step counter `k`{.Agda}. It starts at the numeral zero, and step `k`{.Agda} applies the pairing function to the entry `ext n g k`{.Agda} and the state reached so far. After `n`{.Agda} steps the fold has consumed exactly the `n`{.Agda} entries of the sequence; the steps beyond `n`{.Agda} would only use the default value of `ext`{.Agda} and are never read.
<!--zh-->
**定义** (`chain`{.Agda}) 对长度 `n`{.Agda} 与序列 `g`{.Agda}，状态 `chain n g k`{.Agda} 按步数 `k`{.Agda} 递归定义。初值是数码零，第 `k`{.Agda} 步把配对函数作用于条目 `ext n g k`{.Agda} 与此前到达的状态。经 `n`{.Agda} 步后，折叠恰好消耗序列的 `n`{.Agda} 个条目；超过 `n`{.Agda} 的步骤只会用到 `ext`{.Agda} 的默认值，也从不被读取。
<!--ja-->
**定義** (`chain`{.Agda}) 長さ `n`{.Agda} と列 `g`{.Agda} に対し、状態 `chain n g k`{.Agda} は段階数 `k`{.Agda} についての再帰で定義される。初期値は零の数項であり、第 `k`{.Agda} 段階は対の関数を項 `ext n g k`{.Agda} とそれまでに得た状態に適用する。`n`{.Agda} 段階の後、畳み込みは列の `n`{.Agda} 個の項をちょうど消費している。`n`{.Agda} を越える段階は `ext`{.Agda} の既定値を使うだけで、読まれることはない。
<!--/-->

```agda
  chain : (n : ℕ) → (Fin n → ⟪ α .fst ⟫) → ℕ → M
  chain n g 0    = num zero
  chain n g (suc k) = app (ext n g k) (chain n g k)
```

<!--en-->
**Definition** (`code`{.Agda}) The code of a sequence of length `n`{.Agda} is the final application of the pairing function to the numeral of the length and the state `chain n g n`{.Agda} at the end of the fold. The length is the first coordinate and the folded value the second. Thus `code n g`{.Agda} is an element of `M`{.Agda} for every `n`{.Agda} and `g`{.Agda}.
<!--zh-->
**定义** (`code`{.Agda}) 长度为 `n`{.Agda} 的序列的码，是把配对函数最后一次作用于长度的数码与折叠终点的状态 `chain n g n`{.Agda} 所得：第一坐标是长度，第二坐标是折叠值。于是对任意 `n`{.Agda} 与 `g`{.Agda}，`code n g`{.Agda} 都是 `M`{.Agda} 的元素。
<!--ja-->
**定義** (`code`{.Agda}) 長さ `n`{.Agda} の列の符号は、長さの数項と畳み込みの終点の状態 `chain n g n`{.Agda} に対の関数を最後にもう一度適用したものである。第一座標が長さ、第二座標が畳み込み値である。したがって、任意の `n`{.Agda} と `g`{.Agda} に対し `code n g`{.Agda} は `M`{.Agda} の要素である。
<!--/-->

```agda
  code : (n : ℕ) → (Fin n → ⟪ α .fst ⟫) → M
  code n g = app (num n) (chain n g n)
```

<!--en-->
**Lemma** (`chain-inj`{.Agda}) Suppose the states of two folds agree after `k`{.Agda} steps. Then the entries read at every position `j < k`{.Agda} agree. The proof is an induction on `k`{.Agda} that peels the fold from the end. Equality at stage `suc k`{.Agda} is split by the injectivity of the application into the equality of the entries used at stage `k`{.Agda} and the equality of the preceding states.
<!--zh-->
**引理** (`chain-inj`{.Agda}) 设两条折叠在 `k`{.Agda} 步后的状态相等，则在每个位置 `j < k`{.Agda} 读到的条目相等。证明对 `k`{.Agda} 归纳，从折叠的末端剥起：第 `suc k`{.Agda} 阶段的相等经应用的单射性，拆成第 `k`{.Agda} 阶段所用条目的相等，以及此前状态的相等。
<!--ja-->
**補題** (`chain-inj`{.Agda}) 二つの畳み込みの `k`{.Agda} 段階後の状態が等しいと仮定すると、各位置 `j < k`{.Agda} で読む項も等しい。証明は `k`{.Agda} についての帰納法で、畳み込みを末尾から剥がしていく。段階 `suc k`{.Agda} での等しさは、適用の単射性により、段階 `k`{.Agda} で用いた項の等しさと、一つ前の状態の等しさに分けられる。
<!--/-->

```agda
  chain-inj : (n : ℕ) (g g' : Fin n → ⟪ α .fst ⟫) (k : ℕ)
            → ((chain n g k) .fst) .fst ≡ ((chain n g' k) .fst) .fst
            → (j : ℕ) → j < k → ((ext n g j) .fst) .fst ≡ ((ext n g' j) .fst) .fst
  chain-inj n g g' 0    e j j<0  = ⊥₀-rec (¬-<-zero j<0)
  chain-inj n g g' (suc k) e j j<sk = go (<-split j<sk)
```

<!--en-->
At a successor stage, `app-inj`{.Agda} supplies the two equalities `q`{.Agda}. If the position equals `k`{.Agda}, the first of them is the required equality of entries. If the position is below `k`{.Agda}, the second one lets the induction hypothesis continue with the shorter fold. The case distinction on the position is `<-split`{.Agda}.
<!--zh-->
在后继阶段，`app-inj`{.Agda} 给出两条相等 `q`{.Agda}。若位置等于 `k`{.Agda}，第一条正是所需的条目相等；若位置小于 `k`{.Agda}，第二条使归纳假设可用于更短的折叠。对位置的情形区分由 `<-split`{.Agda} 给出。
<!--ja-->
後者段階では、`app-inj`{.Agda} が二つの等しさ `q`{.Agda} を与える。位置が `k`{.Agda} に等しければ、その第一が求める項の等しさであり、位置が `k`{.Agda} より小さければ、第二によって短い畳み込みへ帰納仮定を適用できる。位置についての場合分けは `<-split`{.Agda} である。
<!--/-->

```agda
    where
    q = app-inj (ext n g k) (chain n g k) (ext n g' k) (chain n g' k) e
    go : (j < k) ⊎ (j ≡ k) → ((ext n g j) .fst) .fst ≡ ((ext n g' j) .fst) .fst
    go (inl j<k) = chain-inj n g g' k (q .snd) j j<k
    go (inr j≡k) = subst (λ j → ((ext n g j) .fst) .fst ≡ ((ext n g' j) .fst) .fst) (sym j≡k) (q .fst)
```

<!--en-->
**Lemma** (`code-inj`{.Agda}) The length tag now does its work. If two codes are equal, injectivity of the outer application gives equal length numerals, hence equal lengths, and equal final states. After transporting the second sequence to the common length, cancelling the fold from the end gives equal entries, so the two environment graphs have the same underlying set.
<!--zh-->
**引理** (`code-inj`{.Agda}) 长度标签在此发挥作用。若两个码相等，外层应用的单射性给出长度数码相等，从而长度相等，且终点状态相等。把第二条序列传输到共同的长度后，从末端消去折叠得到逐项相等，于是两个环境图的底层集合相同。
<!--ja-->
**補題** (`code-inj`{.Agda}) ここで長さのタグが役割を果たす。二つの符号が等しければ、外側の適用の単射性から長さの数項が等しく、したがって長さが等しく、終点の状態も等しい。第二の列を共通の長さへ輸送した後、畳み込みを末尾から消去すると各項が一致し、二つの環境グラフの基礎となる集合は同じになる。
<!--/-->

```agda
  code-inj : (n : ℕ) (g : Fin n → ⟪ α .fst ⟫) (n' : ℕ) (g' : Fin n' → ⟪ α .fst ⟫)
           → ((code n g) .fst) .fst ≡ ((code n' g') .fst) .fst
           → (envS α g) .fst ≡ (envS α g') .fst
  code-inj n g n' g' e = subst P (#-inj′ (q .fst)) same g' (q .snd)
    where
```

<!--en-->
The pair `q`{.Agda} splits the equation of codes into the equation of the numerals and the equation of the final states. The family `P m`{.Agda} states what remains to prove for a sequence of length `m`{.Agda}. Injectivity of numerals, `#-inj′`{.Agda}, transports the second sequence and its equation from length `n'`{.Agda} to length `n`{.Agda}.
<!--zh-->
对 `q`{.Agda} 把码的等式拆成数码的等式与终点状态的等式。族 `P m`{.Agda} 陈述长度为 `m`{.Agda} 的序列尚待证明的结论；数码的单射性 `#-inj′`{.Agda} 把第二条序列及其等式从长度 `n'`{.Agda} 传输到长度 `n`{.Agda}。
<!--ja-->
対 `q`{.Agda} は、符号の等式を数項の等式と終点の状態の等式に分ける。族 `P m`{.Agda} は、長さ `m`{.Agda} の列について残る主張を述べる。数項の単射性 `#-inj′`{.Agda} が、第二の列とその等式を長さ `n'`{.Agda} から長さ `n`{.Agda} へ輸送する。
<!--/-->

```agda
    q = app-inj (num n) (chain n g n) (num n') (chain n' g' n') e
    P : ℕ → Type (ℓ-suc ℓ)
    P m = (h : Fin m → ⟪ α .fst ⟫)
        → ((chain n g n) .fst) .fst ≡ ((chain m h m) .fst) .fst
        → (envS α g) .fst ≡ (envS α h) .fst
```

<!--en-->
Once the lengths agree, equality of the environment graphs follows from function extensionality: it suffices to compare, for every position `i`{.Agda}, the indices `g i`{.Agda} and `h i`{.Agda} of the two sequences. The injectivity `↪-inj`{.Agda} of the presentation embedding reduces this to equality of the underlying sets.
<!--zh-->
长度一致后，环境图的相等由函数外延性推出：只需对每个位置 `i`{.Agda} 比较两条序列的指标 `g i`{.Agda} 与 `h i`{.Agda}。呈现嵌入的单射性 `↪-inj`{.Agda} 把这化为底层集合的相等。
<!--ja-->
長さが一致すれば、環境グラフの等しさは関数外延性から従う。各位置 `i`{.Agda} について、二つの列の添字 `g i`{.Agda} と `h i`{.Agda} を比べれば足りる。提示の埋め込みの単射性 `↪-inj`{.Agda} により、これは基礎となる集合の等しさに帰着する。
<!--/-->

```agda
    same : P n
    same h e' = cong (λ (f : Fin n → ⟪ α .fst ⟫) → (envS α f) .fst) (funExt pt)
      where
      pt : (i : Fin n) → g i ≡ h i
      pt i = ↪-inj {v = α .fst}
```

<!--en-->
The comparison at the position `i`{.Agda} first uses `ext-at`{.Agda} to identify the entry `ext n g (toℕ i)`{.Agda} of the extended reader with the genuine entry `g i`{.Agda}. Because `toℕ i < n`{.Agda}, the lemma `chain-inj`{.Agda} gives equality of the two extended entries. A second use of `ext-at`{.Agda} identifies the entry on the other side with `h i`{.Agda}.
<!--zh-->
位置 `i`{.Agda} 处的比较先用 `ext-at`{.Agda} 把延拓读取的取值 `ext n g (toℕ i)`{.Agda} 认同为真正的条目 `g i`{.Agda}。由于 `toℕ i < n`{.Agda}，引理 `chain-inj`{.Agda} 给出两个延拓取值的相等。再次使用 `ext-at`{.Agda}，便把另一端的取值认同为 `h i`{.Agda}。
<!--ja-->
位置 `i`{.Agda} での比較では、まず `ext-at`{.Agda} によって延長された読みの値 `ext n g (toℕ i)`{.Agda} を本来の項 `g i`{.Agda} と同一視する。`toℕ i < n`{.Agda} なので、補題 `chain-inj`{.Agda} が二つの延長された値の等しさを与える。もう一度 `ext-at`{.Agda} を用いて、他方の値を `h i`{.Agda} と同一視する。
<!--/-->

```agda
        ( sym (cong (λ z → (z .fst) .fst) (ext-at n g i))
        ∙ chain-inj n g h n e' (toℕ i) (toℕ<n i)
        ∙ cong (λ z → (z .fst) .fst) (ext-at n h i) )
```

<!--en-->
### The fold as a first-order graph

**Definition** (`StepAt`{.Agda}) The fold is a recursion on the length. To define a function in `L`{.Agda} from it, as `Recursion`{.Agda} and `DefinableMap`{.Agda} require, we state it as a first-order formula about the sequence, the output and a trace of the states. We first say in the metatheory what one transition of the trace is. For an index `i`{.Agda}, the type `StepAt s C i`{.Agda} is the sheaf existential of objects `j`{.Agda}, `a`{.Agda}, `u`{.Agda} and `w`{.Agda} such that `j`{.Agda} is the successor of `i`{.Agda}, the sequence graph `s`{.Agda} records the entry `a`{.Agda} at `i`{.Agda}, and the trace `C`{.Agda} records the state `u`{.Agda} at `i`{.Agda}.
<!--zh-->
### 作为一阶图的折叠

**定义** (`StepAt`{.Agda}) 折叠是对长度的递归。要由它在 `L`{.Agda} 中定义函数，正如 `Recursion`{.Agda} 与 `DefinableMap`{.Agda} 所要求的，就必须把它表述为关于序列、输出与状态轨迹的一阶公式。我们先在元理论中说明轨迹的一次转移是什么。对索引 `i`{.Agda}，类型 `StepAt s C i`{.Agda} 是对象 `j`{.Agda}、`a`{.Agda}、`u`{.Agda}、`w`{.Agda} 的层化存在量化，满足：`j`{.Agda} 是 `i`{.Agda} 的后继，序列图 `s`{.Agda} 在 `i`{.Agda} 处记录条目 `a`{.Agda}，轨迹 `C`{.Agda} 在 `i`{.Agda} 处记录状态 `u`{.Agda}。
<!--ja-->
### 一階のグラフとしての畳み込み

**定義** (`StepAt`{.Agda}) 畳み込みは長さについての再帰である。そこから `L`{.Agda} の中で関数を定義するには、`Recursion`{.Agda} と `DefinableMap`{.Agda} が求めるように、列、出力、状態の軌跡についての一階の論理式として述べなければならない。まずメタ理論で、軌跡の一回の遷移とは何かを述べる。添字 `i`{.Agda} に対し、型 `StepAt s C i`{.Agda} は、対象 `j`{.Agda}、`a`{.Agda}、`u`{.Agda}、`w`{.Agda} の層化存在量化である。条件は、`j`{.Agda} が `i`{.Agda} の後者であること、列のグラフ `s`{.Agda} が `i`{.Agda} に項 `a`{.Agda} を記録すること、軌跡 `C`{.Agda} が `i`{.Agda} に状態 `u`{.Agda} を記録することである。
<!--/-->

```agda
  StepAt : (s C i : S) → Type (ℓ-suc ℓ)
  StepAt s C i = ∥ Σ[ j ∶ S ] Σ[ a ∶ S ] Σ[ u ∶ S ] Σ[ w ∶ S ]
      ( (j .fst ≡ sucV (i .fst))
      × pr (i .fst) (a .fst) ∈ᵗ s .fst
      × pr (i .fst) (u .fst) ∈ᵗ C .fst
```

<!--en-->
Two clauses complete the transition. The trace `C`{.Agda} records the state `w`{.Agda} at `j`{.Agda}, and `F`{.Agda} maps the pair of `a`{.Agda} and `u`{.Agda} to `w`{.Agda}: the pair of the pair code of `a`{.Agda} and `u`{.Agda} with `w`{.Agda} belongs to `F`{.Agda}. The second clause is the recurrence equation written as a fact about the graph. So `StepAt`{.Agda} is the meaning that the first-order step formula below has to express.
<!--zh-->
再有两条子句完成这次转移。轨迹 `C`{.Agda} 在 `j`{.Agda} 处记录状态 `w`{.Agda}，并且 `F`{.Agda} 把 `a`{.Agda} 与 `u`{.Agda} 的对映到 `w`{.Agda}，即 `a`{.Agda} 与 `u`{.Agda} 的对码同 `w`{.Agda} 构成的有序对属于 `F`{.Agda}。第二条子句就是写成图事实的递推等式。因此 `StepAt`{.Agda} 是下面的一阶步进公式所要表达的含义。
<!--ja-->
さらに二つの条件で遷移が完成する。軌跡 `C`{.Agda} が `j`{.Agda} に状態 `w`{.Agda} を記録し、`F`{.Agda} が `a`{.Agda} と `u`{.Agda} の対を `w`{.Agda} へ写す。すなわち `a`{.Agda} と `u`{.Agda} の対の符号と `w`{.Agda} の順序対が `F`{.Agda} に属する。後者の条件が、漸化式をグラフの事実として書いたものである。したがって `StepAt`{.Agda} は、下の一階のステップ論理式が表すべき意味である。
<!--/-->

```agda
      × pr (j .fst) (w .fst) ∈ᵗ C .fst
      × pr (pr (a .fst) (u .fst)) (w .fst) ∈ᵗ F .fst ) ∥♯[ ℓ ]
```

<!--en-->
**Definition** (`DomIs`{.Agda}) The type `DomIs s n`{.Agda} says that `n`{.Agda} is exactly the domain of the sequence graph `s`{.Agda}. Every member `x`{.Agda} of `n`{.Agda} has some value `y`{.Agda} with the pair of `x`{.Agda} and `y`{.Agda} in `s`{.Agda}, though only under a sheaf existential, and every pair in `s`{.Agda} has its first coordinate in `n`{.Agda}. Uniqueness of the value is not part of this type. It comes from the environment conditions when it is needed.
<!--zh-->
**定义** (`DomIs`{.Agda}) 类型 `DomIs s n`{.Agda} 表示 `n`{.Agda} 恰是序列图 `s`{.Agda} 的定义域。`n`{.Agda} 的每个元素 `x`{.Agda} 都有某个 `y`{.Agda} 使 `x`{.Agda} 与 `y`{.Agda} 的对属于 `s`{.Agda}，但这只在层化存在量化之下成立；`s`{.Agda} 中每个对的第一坐标都属于 `n`{.Agda}。取值的唯一性不在这个类型之内，需要时由环境条件保证。
<!--ja-->
**定義** (`DomIs`{.Agda}) 型 `DomIs s n`{.Agda} は、`n`{.Agda} が列のグラフ `s`{.Agda} のちょうど定義域であることを述べる。`n`{.Agda} の各要素 `x`{.Agda} には、`x`{.Agda} と `y`{.Agda} の対が `s`{.Agda} に属するような値 `y`{.Agda} があるが、それは層化存在量化の下でだけである。逆に `s`{.Agda} の各対の第一座標は `n`{.Agda} に属する。値の一意性はこの型には含まれず、必要な箇所では環境条件から得る。
<!--/-->

```agda
  DomIs : (s n : S) → Type (ℓ-suc ℓ)
  DomIs s n = (x : S)
    → (x .fst ∈ᵗ n .fst → ∥ Σ[ y ∶ S ] pr (x .fst) (y .fst) ∈ᵗ s .fst ∥♯[ ℓ ])
    × ((y : S) → pr (x .fst) (y .fst) ∈ᵗ s .fst → x .fst ∈ᵗ n .fst)
```

<!--en-->
**Definition** (`EnvC`{.Agda}) The type `EnvC m C`{.Agda} says that `C`{.Agda} is an environment over `α`{.Agda} with domain exactly `m`{.Agda}. Through `envOverAt`{.Agda} this includes single-valuedness, the domain condition, the requirement that all values lie in `α`{.Agda}, and the requirement that every member of `C`{.Agda} is an ordered pair. Here `m`{.Agda} will be the successor of the length, so the trace has the positions from zero to the length.
<!--zh-->
**定义** (`EnvC`{.Agda}) 类型 `EnvC m C`{.Agda} 表示 `C`{.Agda} 是取值于 `α`{.Agda}、定义域恰为 `m`{.Agda} 的环境。通过 `envOverAt`{.Agda}，这同时包含单值性、定义域条件、所有取值均属于 `α`{.Agda}，以及 `C`{.Agda} 的每个元素都是有序对。这里 `m`{.Agda} 将是序列长度的后继，因此轨迹具有从零到长度的各个位置。
<!--ja-->
**定義** (`EnvC`{.Agda}) 型 `EnvC m C`{.Agda} は、`C`{.Agda} が `α`{.Agda} に値を取り、ちょうど `m`{.Agda} を定義域とする環境であることを述べる。`envOverAt`{.Agda} には、一価性、定義域の条件、すべての値が `α`{.Agda} に属すること、`C`{.Agda} の各要素が順序対であることが含まれる。ここで `m`{.Agda} は長さの後者になるので、軌跡は零から長さまでの位置をもつ。
<!--/-->

```agda
  EnvC : (m C : S) → Type (ℓ-suc ℓ)
  EnvC m C = ⟨ (α ∷ m ∷ C ∷ []) ⊨ envOverAt (suc (suc zero)) (suc zero) zero ⟩♯
```

<!--en-->
**Definition** (`Wit`{.Agda}) The type `Wit y s`{.Agda} collects, under a sheaf existential, the semantic data of a computation of the code `y`{.Agda} of the sequence graph `s`{.Agda}. It begins with a numeral `n`{.Agda} in `ω`{.Agda}, the length, and its successor `m`{.Agda}, and it requires that `s`{.Agda} has domain exactly `n`{.Agda}.
<!--zh-->
**定义** (`Wit`{.Agda}) 类型 `Wit y s`{.Agda} 在层化存在量化之下，汇集序列图 `s`{.Agda} 的码 `y`{.Agda} 的一次计算的语义数据。它先给出 `ω`{.Agda} 中的数码 `n`{.Agda} (即长度) 及其后继 `m`{.Agda}，并要求 `s`{.Agda} 的定义域恰为 `n`{.Agda}。
<!--ja-->
**定義** (`Wit`{.Agda}) 型 `Wit y s`{.Agda} は、列のグラフ `s`{.Agda} の符号 `y`{.Agda} の一回の計算の意味論的データを、層化存在量化の下でまとめる。まず `ω`{.Agda} の数項 `n`{.Agda} (長さ) とその後者 `m`{.Agda} を与え、`s`{.Agda} の定義域がちょうど `n`{.Agda} であることを要求する。
<!--/-->

```agda
  Wit : (y s : S) → Type (ℓ-suc ℓ)
  Wit y s = ∥ Σ[ n ∶ S ] Σ[ m ∶ S ] Σ[ C ∶ S ]
      ( n .fst ∈ᵗ ω
      × (m .fst ≡ sucV (n .fst))
      × DomIs s n
```

<!--en-->
The trace is an environment `C`{.Agda} over `α`{.Agda} with domain `m`{.Agda}, and it starts with the pair of zero and zero. One transition is supplied for every index `i`{.Agda} in `n`{.Agda}. The last component separates the end of the trace from the length tag. It gives some `v`{.Agda} such that the pair of `n`{.Agda} and `v`{.Agda} belongs to `C`{.Agda} and `F`{.Agda} maps the pair of `n`{.Agda} and `v`{.Agda} to `y`{.Agda}. The transitions determine `v`{.Agda} as the result of `n`{.Agda} folds, and the final application of `F`{.Agda} records the length, so sequences of different lengths cannot share a code.
<!--zh-->
轨迹是取值于 `α`{.Agda}、定义域为 `m`{.Agda} 的环境 `C`{.Agda}，并以零与零的对开始。对 `n`{.Agda} 中的每个索引 `i`{.Agda} 给出一次转移。最后一个分量把轨迹终点与长度标签分开记录：它给出某个 `v`{.Agda}，使 `n`{.Agda} 与 `v`{.Agda} 的对属于 `C`{.Agda}，并且 `F`{.Agda} 把 `n`{.Agda} 与 `v`{.Agda} 的对映到 `y`{.Agda}。转移把 `v`{.Agda} 确定为 `n`{.Agda} 次折叠的结果，最后这次 `F`{.Agda} 的应用再记录长度，因此不同长度的序列不会有相同的码。
<!--ja-->
軌跡は `α`{.Agda} に値をとり定義域が `m`{.Agda} の環境 `C`{.Agda} であり、零と零の対から始まる。`n`{.Agda} の各添字 `i`{.Agda} に遷移を一つ与える。最後の成分は、軌跡の終点と長さのタグを分けて記録する。`n`{.Agda} と `v`{.Agda} の対が `C`{.Agda} に属し、`F`{.Agda} が `n`{.Agda} と `v`{.Agda} の対を `y`{.Agda} へ写すような `v`{.Agda} を与える。遷移が `v`{.Agda} を `n`{.Agda} 回の畳み込みの結果として定め、最後の `F`{.Agda} の適用が長さを記録するため、長さの異なる列が同じ符号をもつことはない。
<!--/-->

```agda
      × EnvC m C
      × pr (# zero) (# zero) ∈ᵗ C .fst
      × ((i : S) → i .fst ∈ᵗ n .fst → StepAt s C i)
      × ∥ Σ[ v ∶ S ] ( pr (n .fst) (v .fst) ∈ᵗ C .fst
                     × pr (pr (n .fst) (v .fst)) (y .fst) ∈ᵗ F .fst ) ∥♯[ ℓ ] ) ∥♯[ ℓ ]
```

<!--en-->
### Writing the graph as a formula

The formulas below are written with de Bruijn indices, so the position of a variable shifts whenever a quantifier is added. The names `i0`{.Agda} to `i7`{.Agda} for the first positions come from the expression chapter. The deeper positions `i8`{.Agda} and `i12`{.Agda} are needed only under the five quantifiers of the step formula, where the original sequence variable has moved to position twelve. The long index is forced by the binding depth and is private to this chapter.
<!--zh-->
### 把图写成公式

下面的公式采用 de Bruijn 索引，所以每增加一个量词，变元的位置就会移动。前几个位置的名称 `i0`{.Agda} 到 `i7`{.Agda} 来自表达式章节。更深的位置 `i8`{.Agda} 与 `i12`{.Agda} 只在步进公式的五个量词之下才需要，那里原来的序列变元移到了第十二位。这个较深的索引由约束深度决定，只在本章内部使用。
<!--ja-->
### グラフを論理式として書く

以下の論理式は de Bruijn 添字で書かれるので、量化子を一つ加えるたびに変数の位置がずれる。最初の位置の名前 `i0`{.Agda} から `i7`{.Agda} は式の章から来る。さらに深い位置 `i8`{.Agda} と `i12`{.Agda} は、ステップ論理式の五つの量化子の内側でだけ必要になり、そこではもとの列の変数が位置十二へ移っている。この深い添字は束縛の深さで決まり、本章の内部でだけ使う。
<!--/-->

```agda
  private
    i8 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc (suc (suc (suc k)))))))))
    i8 = suc i7
    i12 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc k)))))))))))))
    i12 = suc (suc (suc (suc i8)))
```

<!--en-->
The formula `stepFo`{.Agda} in eight free variables is the first-order counterpart of `StepAt`{.Agda}. Its outermost existential chooses the successor `j`{.Agda} of the current index and asserts it with `sucAtL`{.Agda}. The four existentials that follow, shown next, choose the entry `a`{.Agda}, the states `u`{.Agda} and `w`{.Agda}, and a code for the ordered pair of `a`{.Agda} and `u`{.Agda}.
<!--zh-->
含八个自由变元的公式 `stepFo`{.Agda} 是 `StepAt`{.Agda} 的一阶对应物。最外层的存在量词选取当前索引的后继 `j`{.Agda}，并用 `sucAtL`{.Agda} 断言这一点。接下来的四个存在量词 (见下一段代码) 选取条目 `a`{.Agda}、状态 `u`{.Agda} 与 `w`{.Agda}，以及 `a`{.Agda} 与 `u`{.Agda} 的有序对的码。
<!--ja-->
八つの自由変数をもつ論理式 `stepFo`{.Agda} は `StepAt`{.Agda} の一階の対応物である。最も外側の存在量化子が現在の添字の後者 `j`{.Agda} を選び、`sucAtL`{.Agda} でそれを述べる。続く四つの存在量化子 (次のコードに示す) が、項 `a`{.Agda}、状態 `u`{.Agda} と `w`{.Agda}、そして `a`{.Agda} と `u`{.Agda} の順序対の符号を選ぶ。
<!--/-->

```agda
  opaque
    private
      stepFo : Formula S 8
      stepFo = ∃̇ (
            sucAtL i1 i0
```

<!--en-->
The three application clauses `appAt`{.Agda} say that the sequence has the entry `a`{.Agda} at the index, and that the trace has the states `u`{.Agda} and `w`{.Agda} at the index and at its successor. The clause `prAtL`{.Agda} identifies the auxiliary code with the ordered pair of `a`{.Agda} and `u`{.Agda}.
<!--zh-->
三条应用子句 `appAt`{.Agda} 分别说：序列在该索引处有条目 `a`{.Agda}，轨迹在该索引及其后继处有状态 `u`{.Agda} 与 `w`{.Agda}。子句 `prAtL`{.Agda} 把辅助码认同为 `a`{.Agda} 与 `u`{.Agda} 的有序对。
<!--ja-->
三つの適用の条件 `appAt`{.Agda} は、列がその添字に項 `a`{.Agda} をもち、軌跡がその添字と後者にそれぞれ状態 `u`{.Agda} と `w`{.Agda} をもつことを述べる。条件 `prAtL`{.Agda} は補助符号を `a`{.Agda} と `u`{.Agda} の順序対と同一視する。
<!--/-->

```agda
         ∧̇ (∃̇ (∃̇ (∃̇ (∃̇ (
              appAt i12 i5 i3
           ∧̇ appAt i8 i5 i2
           ∧̇ appAt i8 i4 i1
           ∧̇ prAtL i0 i3 i2
```

<!--en-->
The innermost conjunct `appC`{.Agda} is the recurrence fact: the graph `F`{.Agda} takes the auxiliary code to the new state `w`{.Agda}. Together with the clause `prAtL`{.Agda} before it, it says in the object language that `F`{.Agda} maps the pair of `a`{.Agda} and `u`{.Agda} to `w`{.Agda}.
<!--zh-->
最内层的合取项 `appC`{.Agda} 是递推事实：图 `F`{.Agda} 把辅助码映到新状态 `w`{.Agda}。与前面的子句 `prAtL`{.Agda} 一起，它在对象语言中说出 `F`{.Agda} 把 `a`{.Agda} 与 `u`{.Agda} 的对映到 `w`{.Agda}。
<!--ja-->
最も内側の連言項 `appC`{.Agda} が漸化式の事実である。グラフ `F`{.Agda} は補助符号を新しい状態 `w`{.Agda} へ写す。直前の条件 `prAtL`{.Agda} と合わせて、`F`{.Agda} が `a`{.Agda} と `u`{.Agda} の対を `w`{.Agda} へ写すことを対象言語で述べる。
<!--/-->

```agda
           ∧̇ appC F i0 i1 ))))))
```

<!--en-->
The final formula `finFo`{.Agda} says that the trace has a state `v`{.Agda} at the numeral of the length, and that `F`{.Agda} maps the pair of that numeral and `v`{.Agda} to the output.
<!--zh-->
末端公式 `finFo`{.Agda} 说：轨迹在长度的数码处有状态 `v`{.Agda}，并且 `F`{.Agda} 把该数码与 `v`{.Agda} 的对映到输出。
<!--ja-->
終端の論理式 `finFo`{.Agda} は、軌跡が長さの数項に状態 `v`{.Agda} をもち、`F`{.Agda} がその数項と `v`{.Agda} の対を出力へ写すことを述べる。
<!--/-->

```agda
      finFo : Formula S 7
      finFo = ∃̇ (∃̇ (
            appAt i4 i6 i1
         ∧̇ prAtL i0 i6 i1
         ∧̇ appC F i0 i7 ))
```

<!--en-->
The body of the graph formula first keeps two auxiliary variables explicit: `b`{.Agda} is identified with the base `α`{.Agda} and `z`{.Agda} with the zero numeral. It then asserts that `m`{.Agda} is the successor of `n`{.Agda}. The equalities let the generic environment and application formulas be specialized to `α`{.Agda} and zero.
<!--zh-->
图公式的主体先显式保留两个辅助变元：`b`{.Agda} 认同为底集 `α`{.Agda}，`z`{.Agda} 认同为零数码；随后断言 `m`{.Agda} 是 `n`{.Agda} 的后继。这些等式使通用的环境与应用公式能够特化到 `α`{.Agda} 与零。
<!--ja-->
グラフの論理式の本体は、まず二つの補助変数を明示的に保つ。`b`{.Agda} は基礎集合 `α`{.Agda} と、`z`{.Agda} は零の数項と同一視される。続いて `m`{.Agda} が `n`{.Agda} の後者であると述べる。これらの等式により、一般的な環境と適用の論理式を `α`{.Agda} と零に特殊化できる。
<!--/-->

```agda
      body : Formula S 7
      body =
          (var i1 ≐ con α)
       ∧̇ (var i0 ≐ con (nn zero))
       ∧̇ sucAtL i4 i3
```

<!--en-->
The remaining conjuncts state the domain condition for the sequence, the environment condition for the trace, the initial entry, the transition for every index below `n`{.Agda}, and the final clause `finFo`{.Agda}. For the objects named so far, they say that `C`{.Agda} is a finite trace from the initial zero to the output through the pairing function.
<!--zh-->
其余合取项依次是：序列的定义域条件、轨迹的环境条件、初始条目、`n`{.Agda} 以下每个索引处的转移，以及末端子句 `finFo`{.Agda}。对已命名的对象而言，它们说明 `C`{.Agda} 是一条经配对函数从初始零通向输出的有限轨迹。
<!--ja-->
残りの連言項は、列の定義域の条件、軌跡の環境条件、初期の項目、`n`{.Agda} 未満の各添字での遷移、そして終端の条件 `finFo`{.Agda} を述べる。これまでに名前の付いた対象について、これらは `C`{.Agda} が対の関数を通して初期の零から出力へ至る有限な軌跡であることを意味する。
<!--/-->

```agda
       ∧̇ domAt i6 i4
       ∧̇ envOverAt i2 i3 i1
       ∧̇ appAt i2 i0 i0
       ∧̇ ∀̇∈ (var i4) stepFo
       ∧̇ finFo
```

<!--en-->
**Definition** (`fo`{.Agda}) The graph formula `fo`{.Agda} has two free variables, the output and the sequence. It binds the numeral `n`{.Agda} by a quantifier bounded by `ωʟ`{.Agda} and the four auxiliary objects `m`{.Agda}, `C`{.Agda}, `b`{.Agda} and `z`{.Agda} by existentials, and then asserts the body.
<!--zh-->
**定义** (`fo`{.Agda}) 图公式 `fo`{.Agda} 有两个自由变元，即输出与序列。它用以 `ωʟ`{.Agda} 为界的量词约束数码 `n`{.Agda}，用存在量词约束四个辅助对象 `m`{.Agda}、`C`{.Agda}、`b`{.Agda} 与 `z`{.Agda}，然后断言主体。
<!--ja-->
**定義** (`fo`{.Agda}) グラフの論理式 `fo`{.Agda} は、出力と列の二つの自由変数をもつ。`ωʟ`{.Agda} で有界な量化子で数項 `n`{.Agda} を束縛し、存在量化子で四つの補助対象 `m`{.Agda}、`C`{.Agda}、`b`{.Agda}、`z`{.Agda} を束縛して、本体を述べる。
<!--/-->

```agda
    fo : Formula S 2
    fo = ∃̇∈ (con ωʟ) (∃̇ (∃̇ (∃̇ (∃̇ body))))
```

<!--en-->
### Reading the formula in both directions

The proof that `fo`{.Agda} and `Wit`{.Agda} agree is a dictionary between formulas and semantic facts, in two directions. The environment `e7`{.Agda} lists the seven objects that are available before the quantifiers inside `stepFo`{.Agda} and `finFo`{.Agda} are opened. In de Bruijn order they are the auxiliary zero, the base `b`{.Agda}, the trace `C`{.Agda}, the successor `m`{.Agda}, the length `n`{.Agda}, the output `y`{.Agda} and the sequence `s`{.Agda}. Later quantifiers extend the environment at the front.
<!--zh-->
### 双向读取公式

证明 `fo`{.Agda} 与 `Wit`{.Agda} 一致，是在公式与语义事实之间建立两个方向的词典。环境 `e7`{.Agda} 列出进入 `stepFo`{.Agda} 与 `finFo`{.Agda} 的内部量词之前已有的七个对象。按 de Bruijn 次序，它们是辅助零、底集 `b`{.Agda}、轨迹 `C`{.Agda}、后继 `m`{.Agda}、长度 `n`{.Agda}、输出 `y`{.Agda} 与序列 `s`{.Agda}。后续的量词从环境前端继续扩张。
<!--ja-->
### 論理式を両方向に読む

`fo`{.Agda} と `Wit`{.Agda} が一致することの証明は、論理式と意味論的な事実の間の両方向の対応表である。環境 `e7`{.Agda} は、`stepFo`{.Agda} と `finFo`{.Agda} の内側の量化子を開く前に利用できる七つの対象を並べる。de Bruijn 順では、補助の零、基礎集合 `b`{.Agda}、軌跡 `C`{.Agda}、後者 `m`{.Agda}、長さ `n`{.Agda}、出力 `y`{.Agda}、列 `s`{.Agda} である。後の量化子はこの環境の先頭を拡張する。
<!--/-->

```agda
    private
      e7 : S → S → S → S → S → S → S → Vec S 7
      e7 y s n m C b z = z ∷ b ∷ C ∷ m ∷ n ∷ y ∷ s ∷ []
```

<!--en-->
We first read `stepFo`{.Agda} outward. The goal `StepAt s C i`{.Agda} is a sheaf existential, so `bind♯`{.Agda} opens the five existential witnesses of the formula in turn. It obtains the successor `j`{.Agda}, the objects `a`{.Agda}, `u`{.Agda} and `w`{.Agda}, the auxiliary pair code `p`{.Agda}, and the six clauses of the formula about them.
<!--zh-->
我们先向外读取 `stepFo`{.Agda}。目标 `StepAt s C i`{.Agda} 是层化存在量化，所以 `bind♯`{.Agda} 依次打开公式的五个存在见证，得到后继 `j`{.Agda}、对象 `a`{.Agda}、`u`{.Agda}、`w`{.Agda}、辅助对码 `p`{.Agda}，以及公式关于它们的六条子句。
<!--ja-->
まず `stepFo`{.Agda} を外向きに読む。目標 `StepAt s C i`{.Agda} は層化存在量化なので、`bind♯`{.Agda} が論理式の五つの存在証人を順に開く。後者 `j`{.Agda}、対象 `a`{.Agda}、`u`{.Agda}、`w`{.Agda}、補助的な対の符号 `p`{.Agda}、そしてそれらについての論理式の六つの条件が得られる。
<!--/-->

```agda
      stepOut : (y s n m C b z i : S)
              → ⟨ (i ∷ e7 y s n m C b z) ⊨ stepFo ⟩♯ → StepAt s C i
      stepOut y s n m C b z i h = bind♯ h (λ { (j , (ej , ha)) →
        bind♯ ha (λ { (a , hu) → bind♯ hu (λ { (u , hw) →
        bind♯ hw (λ { (w , hp) → bind♯ hp (λ { (p , (h1 , (h2 , (h3 , (h4 , h5))))) →
```

<!--en-->
Each adequacy lemma turns one satisfaction judgment into the intended equality or membership. The lemma `sucAtL-adequate`{.Agda} identifies `j`{.Agda} as the successor of `i`{.Agda}. The lemmas `appAt-adequate`{.Agda} read `a`{.Agda} from `s`{.Agda} and `u`{.Agda} and `w`{.Agda} from `C`{.Agda}. Together with the final fact about `F`{.Agda}, these have exactly the shape required by `StepAt`{.Agda}.
<!--zh-->
每条充分性引理都把一项满足判断化为预期的相等或成员关系。`sucAtL-adequate`{.Agda} 把 `j`{.Agda} 认作 `i`{.Agda} 的后继，`appAt-adequate`{.Agda} 从 `s`{.Agda} 读出 `a`{.Agda}，从 `C`{.Agda} 读出 `u`{.Agda} 与 `w`{.Agda}。连同关于 `F`{.Agda} 的最后一条事实，它们恰好具有 `StepAt`{.Agda} 所要求的形状。
<!--ja-->
各妥当性の補題は、一つの充足判断を意図された等式または所属へ変える。`sucAtL-adequate`{.Agda} は `j`{.Agda} を `i`{.Agda} の後者と同一視し、`appAt-adequate`{.Agda} は `s`{.Agda} から `a`{.Agda}、`C`{.Agda} から `u`{.Agda} と `w`{.Agda} を読み取る。`F`{.Agda} についての最後の事実と合わせると、ちょうど `StepAt`{.Agda} が要求する形になる。
<!--/-->

```agda
          let γ = p ∷ w ∷ u ∷ a ∷ j ∷ i ∷ e7 y s n m C b z in
          ∣ j , a , u , w
          , ( subst ⟨_⟩♯ (sucAtL-adequate i1 i0 (j ∷ i ∷ e7 y s n m C b z)) ej
            , subst ⟨_⟩♯ (appAt-adequate i12 i5 i3 γ) h1
            , subst ⟨_⟩♯ (appAt-adequate i8 i5 i2 γ) h2
```

<!--en-->
The adequacy lemma `prAtL-adequate`{.Agda} identifies the auxiliary object with the ordered pair of `a`{.Agda} and `u`{.Agda}. Moving the membership in `F`{.Agda} along that equality gives the recurrence fact. This completes the passage from the step formula to one semantic transition.
<!--zh-->
充分性引理 `prAtL-adequate`{.Agda} 把辅助对象认同为 `a`{.Agda} 与 `u`{.Agda} 的有序对。沿这条等式搬运属于 `F`{.Agda} 的成员关系，便得到递推事实。至此完成从步进公式到一次语义转移的读取。
<!--ja-->
妥当性の補題 `prAtL-adequate`{.Agda} は補助対象を `a`{.Agda} と `u`{.Agda} の順序対と同一視する。その等式に沿って `F`{.Agda} への所属を運ぶと、漸化式の事実が得られる。これでステップ論理式から一回の意味論的遷移への読み取りが完了する。
<!--/-->

```agda
            , subst ⟨_⟩♯ (appAt-adequate i8 i4 i1 γ) h3
            , subst (λ q → pr q (w .fst) ∈ᵗ F .fst)
                (subst ⟨_⟩♯ (prAtL-adequate i0 i3 i2 γ) h4)
                (subst ⟨_⟩♯ (appC-adequate F i0 i1 γ) h5) ) ∣♯ }) }) }) }) })
```

<!--en-->
The outward reading of `finFo`{.Agda} obtains a state `v`{.Agda} and an auxiliary object `q`{.Agda}, together with three clauses: the trace has the state `v`{.Agda} at the numeral of the length, `q`{.Agda} is the pair of that numeral and `v`{.Agda}, and `F`{.Agda} maps `q`{.Agda} to the output. The target is a sheaf existential, so both existentials are opened and only `v`{.Agda} and the two graph facts needed by `Wit`{.Agda} are kept.
<!--zh-->
向外读取 `finFo`{.Agda} 时，得到状态 `v`{.Agda} 和辅助对象 `q`{.Agda}，以及三条子句：轨迹在长度的数码处有状态 `v`{.Agda}，`q`{.Agda} 是该数码与 `v`{.Agda} 的对，`F`{.Agda} 把 `q`{.Agda} 映到输出。目标是层化存在量化，所以两个存在量词都被打开，只保留 `Wit`{.Agda} 所需的 `v`{.Agda} 与两条图事实。
<!--ja-->
`finFo`{.Agda} を外向きに読むと、状態 `v`{.Agda} と補助対象 `q`{.Agda}、および三つの条件が得られる。軌跡が長さの数項に状態 `v`{.Agda} をもつこと、`q`{.Agda} がその数項と `v`{.Agda} の対であること、`F`{.Agda} が `q`{.Agda} を出力へ写すことである。目標は層化存在量化なので、二つの存在量化子を開き、`Wit`{.Agda} に必要な `v`{.Agda} と二つのグラフの事実だけを残す。
<!--/-->

```agda
      finOut : (y s n m C b z : S) → ⟨ e7 y s n m C b z ⊨ finFo ⟩♯
             → ∥ Σ[ v ∶ S ] ( pr (n .fst) (v .fst) ∈ᵗ C .fst
                            × pr (pr (n .fst) (v .fst)) (y .fst) ∈ᵗ F .fst ) ∥♯[ ℓ ]
      finOut y s n m C b z h = bind♯ h (λ { (v , hq) →
        bind♯ hq (λ { (q , (h1 , (h2 , h3))) →
```

<!--en-->
Adequacy turns the three clauses into the two memberships and the equation for `q`{.Agda}. Moving the membership in `F`{.Agda} along the equation replaces `q`{.Agda} by the pair of the numeral and `v`{.Agda}, which gives the final fact in graph form.
<!--zh-->
充分性把三条子句化为两个成员关系和关于 `q`{.Agda} 的等式。沿这条等式搬运属于 `F`{.Agda} 的成员关系，便以该数码与 `v`{.Agda} 的对替换 `q`{.Agda}，得到图形式的终端事实。
<!--ja-->
妥当性により、三つの条件は二つの所属と `q`{.Agda} についての等式へ移される。その等式に沿って `F`{.Agda} への所属を運ぶと、`q`{.Agda} が数項と `v`{.Agda} の対で置き換えられ、グラフの形の終端の事実が得られる。
<!--/-->

```agda
          let γ = q ∷ v ∷ e7 y s n m C b z in
          ∣ v , ( subst ⟨_⟩♯ (appAt-adequate i4 i6 i1 γ) h1
                , subst (λ r → pr r (y .fst) ∈ᵗ F .fst)
                    (subst ⟨_⟩♯ (prAtL-adequate i0 i6 i1 γ) h2)
                    (subst ⟨_⟩♯ (appC-adequate F i0 i7 γ) h3) ) ∣♯ }) })
```

<!--en-->
The body has eight conjuncts. The first two identify the auxiliaries as `α`{.Agda} and zero, and the other six give the successor, the domain of `s`{.Agda}, the environment condition for `C`{.Agda}, the initial entry, all transitions and the final clause. Together with the separately supplied membership of `n`{.Agda} in `ω`{.Agda}, they form `Wit y s`{.Agda}.
<!--zh-->
主体含有八个合取项。前两项把辅助对象认同为 `α`{.Agda} 与零，其余六项依次给出后继、`s`{.Agda} 的定义域、`C`{.Agda} 的环境条件、初始条目、全部转移与末端子句。再加上另行给出的 `n`{.Agda} 属于 `ω`{.Agda}，它们构成 `Wit y s`{.Agda}。
<!--ja-->
本体には八つの連言項がある。最初の二つは補助対象を `α`{.Agda} と零と同一視し、残りの六つは後者、`s`{.Agda} の定義域、`C`{.Agda} の環境条件、初期の項目、すべての遷移、終端の条件を与える。別に与えられた `n`{.Agda} の `ω`{.Agda} への所属と合わせて、`Wit y s`{.Agda} を構成する。
<!--/-->

```agda
      bodyOut : (y s n m C b z : S) → n .fst ∈ᵗ ω
              → ⟨ e7 y s n m C b z ⊨ body ⟩♯ → Wit y s
      bodyOut y s n m C b z n∈ω (eb , (ez , (em , (hd , (hE , (h0 , (hS , hF))))))) =
        ∣ n , m , C
        , ( n∈ω
```

<!--en-->
The adequacy lemma for the successor gives the relation of `m`{.Agda} to `n`{.Agda}. The two readings `domAt-in`{.Agda} and `domAt-out`{.Agda} give both directions of the exact-domain statement for `s`{.Agda}. The environment formula is moved from the auxiliary base `b`{.Agda} to `α`{.Agda} by the equation for `b`{.Agda}, using `envOverAt-transport`{.Agda}.
<!--zh-->
后继的充分性引理给出 `m`{.Agda} 与 `n`{.Agda} 的关系。两种读法 `domAt-in`{.Agda} 与 `domAt-out`{.Agda} 给出 `s`{.Agda} 的准确定义域陈述的两个方向。环境公式借 `b`{.Agda} 的等式，由 `envOverAt-transport`{.Agda} 从辅助底集 `b`{.Agda} 搬运到 `α`{.Agda}。
<!--ja-->
後者についての妥当性の補題が、`m`{.Agda} と `n`{.Agda} の関係を与える。二つの読み方 `domAt-in`{.Agda} と `domAt-out`{.Agda} が、`s`{.Agda} の正確な定義域の主張の両方向を与える。環境の論理式は、`b`{.Agda} についての等式により、`envOverAt-transport`{.Agda} で補助的な基礎集合 `b`{.Agda} から `α`{.Agda} へ運ばれる。
<!--/-->

```agda
          , subst ⟨_⟩♯ (sucAtL-adequate i4 i3 (e7 y s n m C b z)) em
          , (λ x → domAt-in i6 i4 (e7 y s n m C b z) hd x
                 , domAt-out i6 i4 (e7 y s n m C b z) hd x)
          , envOverAt-transport (e7 y s n m C b z) (α ∷ m ∷ C ∷ [])
              i2 i3 i1 (suc (suc zero)) (suc zero) zero refl refl eb hE
```

<!--en-->
The equation for the auxiliary zero turns the clause that the trace has the state zero at zero into the initial condition. The bounded universal clause is read at each index by `stepOut`{.Agda}, and `finOut`{.Agda} supplies the final clause. These are the remaining components of the witness.
<!--zh-->
辅助零的等式把「轨迹在零处有状态零」这条子句化为初始条件。有界全称子句由 `stepOut`{.Agda} 在每个索引处读取，`finOut`{.Agda} 给出末端子句。这些是见证余下的各个分量。
<!--ja-->
補助の零についての等式は、軌跡が零で状態零をもつという条件を初期条件へ変える。有界全称の条件は各添字で `stepOut`{.Agda} によって読まれ、`finOut`{.Agda} が終端の条件を与える。これらが証人の残りの成分である。
<!--/-->

```agda
          , subst (λ w → pr w w ∈ᵗ C .fst) ez
              (subst ⟨_⟩♯ (appAt-adequate i2 i0 i0 (e7 y s n m C b z)) h0)
          , (λ i i∈n → stepOut y s n m C b z i (hS i i∈n))
          , finOut y s n m C b z hF ) ∣♯
```

<!--en-->
**Lemma** (`fo-out`{.Agda}) The outward reading of the whole formula is the composite. It opens the existential for `n`{.Agda}, which is bounded by `ω`{.Agda}, and the existentials for `m`{.Agda}, `C`{.Agda}, `b`{.Agda} and `z`{.Agda} one by one, each with `bind♯`{.Agda}, and feeds the results into `bodyOut`{.Agda}.
<!--zh-->
**引理** (`fo-out`{.Agda}) 整个公式的向外读取是这些步骤的复合。它依次打开对 `ω`{.Agda} 有界的 `n`{.Agda} 的存在量词，以及 `m`{.Agda}、`C`{.Agda}、`b`{.Agda}、`z`{.Agda} 的存在量词，每一步都用 `bind♯`{.Agda}，再把结果交给 `bodyOut`{.Agda}。
<!--ja-->
**補題** (`fo-out`{.Agda}) 論理式全体の外向きの読み取りは、これらの合成である。`ω`{.Agda} で有界な `n`{.Agda} の存在量化子と、`m`{.Agda}、`C`{.Agda}、`b`{.Agda}、`z`{.Agda} の存在量化子を、それぞれ `bind♯`{.Agda} で一つずつ開き、結果を `bodyOut`{.Agda} に渡す。
<!--/-->

```agda
    fo-out : (y s : S) → ⟨ (y ∷ s ∷ []) ⊨ fo ⟩♯ → Wit y s
    fo-out y s h = bind♯ h (λ { (n , (n∈ω , hm)) →
      bind♯ hm (λ { (m , hC) → bind♯ hC (λ { (C , hb) →
      bind♯ hb (λ { (b , hz) → bind♯ hz (λ { (z , hbody) →
        bodyOut y s n m C b z n∈ω hbody }) }) }) }) })
```

<!--en-->
The converse direction starts from the sheaf existential in `StepAt`{.Agda} and maps it into a satisfaction of `stepFo`{.Agda}, with `map♯`{.Agda}. For representatives `j`{.Agda}, `a`{.Agda}, `u`{.Agda} and `w`{.Agda}, the environment is extended by their pair code `prʟ a u`{.Agda} and by the four objects. The clauses then rebuild the successor and graph assertions in the object language.
<!--zh-->
反方向从 `StepAt`{.Agda} 中的层化存在量化出发，用 `map♯`{.Agda} 把它映到 `stepFo`{.Agda} 的满足。对代表 `j`{.Agda}、`a`{.Agda}、`u`{.Agda}、`w`{.Agda}，环境先以它们的对码 `prʟ a u`{.Agda} 及这四个对象扩张；随后的子句以对象语言重建后继断言与各条图断言。
<!--ja-->
逆向きの構成は、`StepAt`{.Agda} の層化存在量化から出発し、`map♯`{.Agda} でそれを `stepFo`{.Agda} の充足へ写す。代表 `j`{.Agda}、`a`{.Agda}、`u`{.Agda}、`w`{.Agda} に対し、環境をそれらの対の符号 `prʟ a u`{.Agda} と四つの対象で拡張する。続く条件が、後者とグラフに関する主張を対象言語の形で組み立て直す。
<!--/-->

```agda
    private
      stepIn : (y s n m C i : S) → StepAt s C i
             → ⟨ (i ∷ e7 y s n m C α (nn zero)) ⊨ stepFo ⟩♯
      stepIn y s n m C i = map♯ (λ { (j , a , u , w , (ej , ha , hu , hw , hF)) →
        let γ = prʟ a u ∷ w ∷ u ∷ a ∷ j ∷ i ∷ e7 y s n m C α (nn zero) in
```

<!--en-->
The witnesses are introduced in the order in which `stepFo`{.Agda} binds them. The adequacy equations for the successor and for application are used in the reverse direction, so the semantic facts about `j`{.Agda}, `a`{.Agda}, `u`{.Agda} and `w`{.Agda} become satisfaction judgments. Each existential is introduced by `∣_∣♯`{.Agda} and nothing is selected.
<!--zh-->
各见证按 `stepFo`{.Agda} 约束它们的次序引入。后继与应用的充分性等式反向使用，把关于 `j`{.Agda}、`a`{.Agda}、`u`{.Agda}、`w`{.Agda} 的语义事实化为满足判断。每个存在量词都由 `∣_∣♯`{.Agda} 引入，没有作任何选取。
<!--ja-->
各証人は `stepFo`{.Agda} が束縛する順序で導入される。後者と適用に関する妥当性の等式を逆向きに用い、`j`{.Agda}、`a`{.Agda}、`u`{.Agda}、`w`{.Agda} についての意味論的事実を充足判断へ移す。各存在量化は `∣_∣♯`{.Agda} で導入され、何も選ばれない。
<!--/-->

```agda
        j , ( subst ⟨_⟩♯ (sym (sucAtL-adequate i1 i0 (j ∷ i ∷ e7 y s n m C α (nn zero)))) ej
            , ∣ a , ∣ u , ∣ w , ∣ prʟ a u
            , ( subst ⟨_⟩♯ (sym (appAt-adequate i12 i5 i3 γ)) ha
              , ( subst ⟨_⟩♯ (sym (appAt-adequate i8 i5 i2 γ)) hu
              , ( subst ⟨_⟩♯ (sym (appAt-adequate i8 i4 i1 γ)) hw
```

<!--en-->
The constructible pair `prʟ a u`{.Agda} witnesses the auxiliary pair variable. Pair adequacy identifies its underlying set with the pair of `a`{.Agda} and `u`{.Agda}, and moving the membership in `F`{.Agda} along that equation gives the required application clause. This completes the inward reading of one transition.
<!--zh-->
可构造对 `prʟ a u`{.Agda} 充当辅助对变元的见证。配对充分性把其底层集合认同为 `a`{.Agda} 与 `u`{.Agda} 的对，沿这条等式搬运属于 `F`{.Agda} 的成员关系，便得到所需的应用子句。至此完成一次转移的向内读取。
<!--ja-->
構成可能な対 `prʟ a u`{.Agda} が補助的な対変数の証人になる。対の妥当性がその基礎となる集合を `a`{.Agda} と `u`{.Agda} の対と同一視し、その等式に沿って `F`{.Agda} への所属を運ぶと、必要な適用の条件が得られる。これで一回の遷移の内向きの読み取りが完了する。
<!--/-->

```agda
              , ( subst ⟨_⟩♯ (sym (prAtL-adequate i0 i3 i2 γ)) (prʟ-fst a u)
                , subst ⟨_⟩♯ (sym (appC-adequate F i0 i1 γ))
                    (subst (λ q → pr q (w .fst) ∈ᵗ F .fst) (sym (prʟ-fst a u)) hF) )))) ∣♯ ∣♯ ∣♯ ∣♯ ) })
```

<!--en-->
The inward reading of `finFo`{.Agda} starts from a sheaf existential of a state `v`{.Agda} for which the trace has `v`{.Agda} at the numeral of the length and `F`{.Agda} maps the pair of the numeral and `v`{.Agda} to the output. It maps this through the two existentials of `finFo`{.Agda}, one for `v`{.Agda} and one for an explicit code of the pair.
<!--zh-->
向内读取 `finFo`{.Agda} 时，从一个状态 `v`{.Agda} 的层化存在量化出发：轨迹在长度的数码处有 `v`{.Agda}，且 `F`{.Agda} 把该数码与 `v`{.Agda} 的对映到输出。构造把它映过 `finFo`{.Agda} 的两个存在量词，一个对应 `v`{.Agda}，一个对应该对的显式码。
<!--ja-->
`finFo`{.Agda} の内向きの読み取りは、状態 `v`{.Agda} の層化存在量化から始まる。軌跡が長さの数項で `v`{.Agda} をもち、`F`{.Agda} がその数項と `v`{.Agda} の対を出力へ写すような `v`{.Agda} である。これを `finFo`{.Agda} の二つの存在量化子へ写す。一つは `v`{.Agda} のため、もう一つはその対の明示的な符号のためである。
<!--/-->

```agda
      finIn : (y s n m C : S)
            → ∥ Σ[ v ∶ S ] ( pr (n .fst) (v .fst) ∈ᵗ C .fst
                           × pr (pr (n .fst) (v .fst)) (y .fst) ∈ᵗ F .fst ) ∥♯[ ℓ ]
            → ⟨ e7 y s n m C α (nn zero) ⊨ finFo ⟩♯
      finIn y s n m C = map♯ (λ { (v , (hv , hy)) →
```

<!--en-->
The environment is extended by `v`{.Agda} and the canonical pair `prʟ n v`{.Agda}. Reversing application adequacy expresses that the trace has `v`{.Agda} at the numeral. Reversing pair adequacy identifies the pair witness. Reversing the adequacy of application to the constant graph `F`{.Agda} expresses that `F`{.Agda} maps the pair to the output.
<!--zh-->
以 `v`{.Agda} 与典范对 `prʟ n v`{.Agda} 扩张环境。反向使用应用充分性，表达轨迹在该数码处有 `v`{.Agda}；反向使用配对充分性，认同对见证；反向使用常元图 `F`{.Agda} 的应用充分性，表达 `F`{.Agda} 把该对映到输出。
<!--ja-->
環境を `v`{.Agda} と標準的な対 `prʟ n v`{.Agda} で拡張する。適用の妥当性を逆向きに用いて軌跡がその数項で `v`{.Agda} をもつことを表し、対の妥当性を逆向きに用いて対の証人を同一視し、定数グラフ `F`{.Agda} への適用の妥当性を逆向きに用いて `F`{.Agda} がその対を出力へ写すことを表す。
<!--/-->

```agda
        let γ = prʟ n v ∷ v ∷ e7 y s n m C α (nn zero) in
        v , ∣ prʟ n v
            , ( subst ⟨_⟩♯ (sym (appAt-adequate i4 i6 i1 γ)) hv
              , ( subst ⟨_⟩♯ (sym (prAtL-adequate i0 i6 i1 γ)) (prʟ-fst n v)
                , subst ⟨_⟩♯ (sym (appC-adequate F i0 i7 γ))
```

<!--en-->
The final transport changes the membership in `F`{.Agda} of the pair of the numeral and `v`{.Agda} into a satisfaction that uses the constructible representative `prʟ n v`{.Agda}. This rebuilds the terminal clause from the sheaf existential it started with.
<!--zh-->
最后一次搬运把该数码与 `v`{.Agda} 的对属于 `F`{.Agda} 的成员关系，化为使用可构造代表 `prʟ n v`{.Agda} 的满足。这样，末端子句便由原来的层化存在量化重建出来。
<!--ja-->
最後の輸送は、その数項と `v`{.Agda} の対の `F`{.Agda} への所属を、構成可能な代表 `prʟ n v`{.Agda} を用いた充足へ移す。これで終端の条件が、出発点の層化存在量化から再構成される。
<!--/-->

```agda
                    (subst (λ q → pr q (y .fst) ∈ᵗ F .fst) (sym (prʟ-fst n v)) hy) )) ∣♯ })
```

<!--en-->
To rebuild the body, assume the six substantive conditions on the trace: the relation of `m`{.Agda} to `n`{.Agda}, the exact domain of `s`{.Agda}, the environment condition for `C`{.Agda}, the initial entry, all bounded transitions and the final clause. The other two conjuncts are the fixed identifications of the auxiliaries with `α`{.Agda} and zero, which need no hypothesis.
<!--zh-->
为重建主体，假设关于轨迹的六项实质条件：`m`{.Agda} 与 `n`{.Agda} 的关系、`s`{.Agda} 的准确定义域、`C`{.Agda} 的环境条件、初始条目、全部有界转移与末端子句。另外两个合取项是对辅助对象与 `α`{.Agda} 和零的固定认同，不需要假设。
<!--ja-->
本体を再構成するため、軌跡についての六つの実質的な条件を仮定する。`m`{.Agda} と `n`{.Agda} の関係、`s`{.Agda} の正確な定義域、`C`{.Agda} の環境条件、初期の項目、すべての有界な遷移、終端の条件である。残る二つの連言項は、補助対象と `α`{.Agda} および零の固定された同一視であり、仮定を必要としない。
<!--/-->

```agda
      bodyIn : (y s n m C : S) → m .fst ≡ sucV (n .fst) → DomIs s n → EnvC m C
             → pr (# zero) (# zero) ∈ᵗ C .fst
             → ((i : S) → i .fst ∈ᵗ n .fst → StepAt s C i)
             → ∥ Σ[ v ∶ S ] ( pr (n .fst) (v .fst) ∈ᵗ C .fst
                            × pr (pr (n .fst) (v .fst)) (y .fst) ∈ᵗ F .fst ) ∥♯[ ℓ ]
```

<!--en-->
In the chosen environment `e7`{.Agda}, the two auxiliary entries are `α`{.Agda} and zero themselves, so the first two conjuncts hold by `refl`{.Agda}. The rest of the proof converts the supplied semantic conditions into the other six conjuncts.
<!--zh-->
在所选的环境 `e7`{.Agda} 中，两个辅助条目就是 `α`{.Agda} 与零本身，所以前两个合取项由 `refl`{.Agda} 成立。余下的证明把已给的语义条件化为其余六个合取项。
<!--ja-->
選んだ環境 `e7`{.Agda} では、二つの補助項目はそのまま `α`{.Agda} と零であり、最初の二つの連言項は `refl`{.Agda} で成り立つ。残りの証明は、与えられた意味論的条件を他の六つの連言項へ移す。
<!--/-->

```agda
             → ⟨ e7 y s n m C α (nn zero) ⊨ body ⟩♯
      bodyIn y s n m C em hd hE h0 hS hF =
        let γ = e7 y s n m C α (nn zero) in
          refl
        , ( refl
```

<!--en-->
Reversing the adequacy of the successor gives the conjunct for `m`{.Agda}. The introduction `domAt-intro`{.Agda} combines the two directions of `DomIs`{.Agda}. The direction from a value of the graph to membership in `n`{.Agda} uses `recΩ`{.Agda}, because the value is given only under a sheaf existential and the goal is a membership. The direction from membership to the sheaf existential is already given by `DomIs`{.Agda}. The environment condition is then moved to the selected variable positions.
<!--zh-->
反向使用后继的充分性，得到关于 `m`{.Agda} 的合取项。引入规则 `domAt-intro`{.Agda} 组合 `DomIs`{.Agda} 的两个方向。从图中的取值推出属于 `n`{.Agda} 的方向使用 `recΩ`{.Agda}，因为取值只在层化存在量化之下给出，而目标是成员关系；从成员关系推出层化存在量化的方向，`DomIs`{.Agda} 已经给出。随后把环境条件搬运到所选的变元位置。
<!--ja-->
後者についての妥当性を逆向きに用いると、`m`{.Agda} に関する連言項が得られる。導入則 `domAt-intro`{.Agda} は `DomIs`{.Agda} の二方向を組み合わせる。グラフの値から `n`{.Agda} への所属を得る方向は `recΩ`{.Agda} を使う。値は層化存在量化の下でしか与えられず、目標は所属だからである。所属から層化存在量化を得る方向は、`DomIs`{.Agda} がすでに与えている。続いて環境条件を選ばれた変数位置へ運ぶ。
<!--/-->

```agda
        , ( subst ⟨_⟩♯ (sym (sucAtL-adequate i4 i3 γ)) em
        , ( domAt-intro i6 i4 γ (λ x →
              recΩ (x .fst ∈ n .fst) (λ { (yy , p) → hd x .snd yy p })
            , hd x .fst)
        , ( envOverAt-transport (α ∷ m ∷ C ∷ []) γ
```

<!--en-->
The initial membership gives the sixth conjunct through application adequacy. Each transition below `n`{.Agda} is sent inward by `stepIn`{.Agda}, and `finIn`{.Agda} rebuilds the final clause. With the five facts before them, these complete the eight conjuncts of the body.
<!--zh-->
初始成员关系经应用充分性给出第六个合取项。`n`{.Agda} 以下的每次转移由 `stepIn`{.Agda} 向内送入，`finIn`{.Agda} 重建末端子句。连同此前的五项事实，这些补全主体的八个合取项。
<!--ja-->
初期の所属は、適用の妥当性を通して第六の連言項を与える。`n`{.Agda} 未満の各遷移は `stepIn`{.Agda} によって内向きに送られ、`finIn`{.Agda} が終端の条件を再構成する。先の五つの事実と合わせて、本体の八つの連言項がすべて完成する。
<!--/-->

```agda
              (suc (suc zero)) (suc zero) zero i2 i3 i1 refl refl refl hE
        , ( subst ⟨_⟩♯ (sym (appAt-adequate i2 i0 i0 γ)) h0
        , ( (λ i i∈n → stepIn y s n m C i (hS i i∈n))
        , finIn y s n m C hF ))))))
```

<!--en-->
**Lemma** (`fo-in`{.Agda}) The inward reading of the whole formula eliminates the sheaf existential of `Wit y s`{.Agda} with `recΩ`{.Agda}, since the goal is a satisfaction and hence a null proposition. It then supplies the five witnesses through the nested existentials.
<!--zh-->
**引理** (`fo-in`{.Agda}) 整个公式的向内读取用 `recΩ`{.Agda} 消去 `Wit y s`{.Agda} 的层化存在量化，因为目标是满足关系，也就是零化命题。随后沿嵌套的存在量词给出五个见证。
<!--ja-->
**補題** (`fo-in`{.Agda}) 論理式全体の内向きの読み取りは、目標が充足、したがって零化命題なので、`recΩ`{.Agda} で `Wit y s`{.Agda} の層化存在量化を除去する。続いて入れ子の存在量化子を通して五つの証人を与える。
<!--/-->

```agda
    fo-in : (y s : S) → Wit y s → ⟨ (y ∷ s ∷ []) ⊨ fo ⟩♯
    fo-in y s = recΩ ((y ∷ s ∷ []) ⊨ fo)
      (λ { (n , m , C , (n∈ω , em , hd , hE , h0 , hS , hF)) →
        ∣ n , ( n∈ω
              , ∣ m , ∣ C , ∣ α , ∣ nn zero
```

<!--en-->
The five witnesses are `n`{.Agda}, `m`{.Agda}, `C`{.Agda}, `α`{.Agda} and zero. The first is introduced through the existential bounded by `ω`{.Agda}, and the other four through ordinary existentials. The choices `α`{.Agda} and zero make the first two body conjuncts reflexive, and `bodyIn`{.Agda} supplies the other conjuncts. The whole satisfaction is rebuilt by introduction, selecting nothing from the sheaf existential.
<!--zh-->
五个见证是 `n`{.Agda}、`m`{.Agda}、`C`{.Agda}、`α`{.Agda} 与零：第一个通过 `ω`{.Agda} 上的有界存在量词引入，其余四个通过普通存在量词引入。选择 `α`{.Agda} 与零，使主体的前两个合取项成为自反性，其余合取项由 `bodyIn`{.Agda} 提供。整个满足关系由引入规则重建，没有从层化存在量化中选取任何东西。
<!--ja-->
五つの証人は `n`{.Agda}、`m`{.Agda}、`C`{.Agda}、`α`{.Agda}、零である。最初のものは `ω`{.Agda} で有界な存在量化子、残る四つは通常の存在量化子を通して導入される。`α`{.Agda} と零の選択により、本体の最初の二つの連言項は反射律になり、他の連言項は `bodyIn`{.Agda} が与える。充足全体は導入によって再構成され、層化存在量化から何も選ばれない。
<!--/-->

```agda
              , bodyIn y s n m C em hd hE h0 hS hF ∣♯ ∣♯ ∣♯ ∣♯ ) ∣♯ })
```

<!--en-->
### The formula on a genuine sequence

It remains to test the formula on a genuine finite sequence. Fix a length `N`{.Agda}, an environment `g`{.Agda} of that length, a constructible set `s`{.Agda}, and an equation `e`{.Agda} identifying the underlying set of `s`{.Agda} with the graph `envS α g`{.Agda}. The following module proves, for this represented sequence, that the code `code N g`{.Agda} satisfies the graph formula (`wit`{.Agda}) and that no other output does (`only`{.Agda}).
<!--zh-->
### 公式在真实序列上的表现

接下来要在一条真正的有限序列上检验该公式。固定长度 `N`{.Agda}、该长度的环境 `g`{.Agda}、可构造集合 `s`{.Agda}，以及一条把 `s`{.Agda} 的底层集合认同为图 `envS α g`{.Agda} 的等式 `e`{.Agda}。下面的模块对这条被表示的序列证明：码 `code N g`{.Agda} 满足图公式 (`wit`{.Agda})，并且没有其他输出满足它 (`only`{.Agda})。
<!--ja-->
### 実際の列における論理式

次に、この論理式を実際の有限列に適用する。長さ `N`{.Agda}、その長さの環境 `g`{.Agda}、構成可能集合 `s`{.Agda}、そして `s`{.Agda} の基礎となる集合をグラフ `envS α g`{.Agda} と同一視する等式 `e`{.Agda} を固定する。次のモジュールは、この表現された列について、符号 `code N g`{.Agda} がグラフの論理式を満たすこと (`wit`{.Agda}) と、他のどの出力も満たさないこと (`only`{.Agda}) を証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module AtSeq (N : ℕ) (g : Fin N → ⟪ α .fst ⟫) (s : S) (e : s .fst ≡ (envS α g) .fst) where
```
</summary>
<div class="submodule-fold-content">


<!--en-->
For the graph of the environment, three objects suffice to invoke the generic environment formulas: the base `α`{.Agda}, the numeral `nn N`{.Agda} of the length, and the graph `envS α g`{.Agda}. In the environment `δ`{.Agda} the graph is at position two, the numeral at position one and the base at position zero.
<!--zh-->
对环境的图，调用通用的环境公式只需三个对象：底集 `α`{.Agda}、长度的数码 `nn N`{.Agda} 与图 `envS α g`{.Agda}。在环境 `δ`{.Agda} 中，图位于第二位，数码位于第一位，底集位于第零位。
<!--ja-->
環境のグラフについて一般的な環境の論理式を使うには、基礎集合 `α`{.Agda}、長さの数項 `nn N`{.Agda}、グラフ `envS α g`{.Agda} の三対象で十分である。環境 `δ`{.Agda} では、グラフが位置二、数項が位置一、基礎集合が位置零に置かれる。
<!--/-->

```agda
    private
      δ : Vec S 3
      δ = α ∷ nn N ∷ envS α g ∷ []
```

<!--en-->
The graph `envS α g`{.Agda} is an environment over `α`{.Agda} with domain `nn N`{.Agda}, by `envOver`{.Agda}. Projecting the domain clause with `envOver-dom`{.Agda} gives the fact `dom0`{.Agda} that its domain is exactly the numeral of the length. This fact will force every other witness for the same sequence to use the same length.
<!--zh-->
由 `envOver`{.Agda}，图 `envS α g`{.Agda} 是取值于 `α`{.Agda}、定义域为 `nn N`{.Agda} 的环境。用 `envOver-dom`{.Agda} 投影出定义域子句，得到事实 `dom0`{.Agda}：它的定义域恰是长度的数码。稍后，这项事实将迫使同一序列的任何其他见证使用相同的长度。
<!--ja-->
`envOver`{.Agda} により、グラフ `envS α g`{.Agda} は `α`{.Agda} に値をとり定義域が `nn N`{.Agda} の環境である。`envOver-dom`{.Agda} で定義域の条件を取り出すと、その定義域がちょうど長さの数項であるという事実 `dom0`{.Agda} が得られる。後でこの事実により、同じ列に対するどの別の証人も同じ長さを使うことが強制される。
<!--/-->

```agda
      dom0 : ⟨ δ ⊨ domAt (suc (suc zero)) (suc zero) ⟩♯
      dom0 = envOver-dom (suc (suc zero)) (suc zero) zero δ (envOver α g)
```

<!--en-->
To use the lookup specification `lookup-spec`{.Agda}, the environment must be viewed as a family of sets of `V♯`{.Agda}. The map `gV`{.Agda} sends each position to the set named by the index `g i`{.Agda}. Because `g i`{.Agda} is an index of a member of `α`{.Agda}, this is exactly the value recorded at the position.
<!--zh-->
为使用查表规格 `lookup-spec`{.Agda}，要把环境看成 `V♯`{.Agda} 中的一族集合。映射 `gV`{.Agda} 把每个位置送到指标 `g i`{.Agda} 所指名的集合；由于 `g i`{.Agda} 是 `α`{.Agda} 的某个元素的指标，这正是该位置处记录的取值。
<!--ja-->
参照の仕様 `lookup-spec`{.Agda} を使うには、環境を `V♯`{.Agda} の集合族として見る。写像 `gV`{.Agda} は各位置を添字 `g i`{.Agda} が名指す集合へ送る。`g i`{.Agda} は `α`{.Agda} の要素の添字なので、これはその位置に記録される値そのものである。
<!--/-->

```agda
      gV : Fin N → V♯
      gV i = ⟪ α .fst ⟫↪ (g i)
```

<!--en-->
If `k < N`{.Agda}, the graph of the environment contains the pair of the numeral `# k`{.Agda} and the `k`{.Agda}-th entry `ext N g k`{.Agda}. The proof converts `k`{.Agda} to a position `i`{.Agda} of `Fin N`{.Agda}, applies the lookup specification there, and moves the resulting membership back to the natural-number index with `toFromId'`{.Agda}.
<!--zh-->
若 `k < N`{.Agda}，则环境的图包含数码 `# k`{.Agda} 与第 `k`{.Agda} 个条目 `ext N g k`{.Agda} 所成的对。证明先把 `k`{.Agda} 转为 `Fin N`{.Agda} 的位置 `i`{.Agda}，在该处应用查表规格，再用 `toFromId'`{.Agda} 把所得成员关系搬运回自然数索引。
<!--ja-->
`k < N`{.Agda} なら、環境のグラフは数項 `# k`{.Agda} と第 `k`{.Agda} 項 `ext N g k`{.Agda} の対を含む。証明では `k`{.Agda} を `Fin N`{.Agda} の位置 `i`{.Agda} に直し、そこで参照の仕様を適用して、得られた所属を `toFromId'`{.Agda} で自然数の添字へ戻す。
<!--/-->

```agda
      extMem : (k : ℕ) (p : k < N)
             → pr (# k) (((ext N g k) .fst) .fst) ∈ᵗ (envS α g) .fst
      extMem k p = subst (λ k → pr (# k) (((ext N g k) .fst) .fst) ∈ᵗ (envS α g) .fst)
        (toFromId' N k p)
        (subst ⟨_⟩♯ (sym (lookup-spec gV i (((ext N g (toℕ i)) .fst) .fst)))
```

<!--en-->
The equation `ext-at`{.Agda} identifies the reader `ext N g (toℕ i)`{.Agda} at the position `i`{.Agda} with the genuine entry `g i`{.Agda}. Then the conversion identity `toFromId'`{.Agda} between bounded numbers and positions returns both the index and the displayed value to the original `k`{.Agda}.
<!--zh-->
等式 `ext-at`{.Agda} 把位置 `i`{.Agda} 处的读取 `ext N g (toℕ i)`{.Agda} 与真正的条目 `g i`{.Agda} 等同。随后，有界数与位置之间的转换恒等式 `toFromId'`{.Agda} 把索引及所展示的取值都还原到原来的 `k`{.Agda}。
<!--ja-->
等式 `ext-at`{.Agda} は、位置 `i`{.Agda} での読み `ext N g (toℕ i)`{.Agda} を本来の項 `g i`{.Agda} と同一視する。続いて、有界な数と位置の間の変換の等式 `toFromId'`{.Agda} が、添字と表示された値の両方を元の `k`{.Agda} に戻す。
<!--/-->

```agda
          (cong (λ z → (z .fst) .fst) (ext-at N g i)))
        where
        i : Fin N
        i = fromℕ' N k p
```

<!--en-->
The converse statement `s-uniq`{.Agda} expresses single-valuedness at every valid index. If the graph contains the pair of `# k`{.Agda} and `a`{.Agda} for some `k < N`{.Agda}, then `a`{.Agda} has the underlying set of the genuine `k`{.Agda}-th entry, so no second value is recorded at the index.
<!--zh-->
反向的陈述 `s-uniq`{.Agda} 表达每个合法索引处的单值性。若图在某个 `k < N`{.Agda} 时包含 `# k`{.Agda} 与 `a`{.Agda} 的对，则 `a`{.Agda} 的底层集合就是真正第 `k`{.Agda} 个条目的底层集合，该索引处不会记录第二个取值。
<!--ja-->
逆向きの主張 `s-uniq`{.Agda} は、各有効な添字での一価性を表す。ある `k < N`{.Agda} についてグラフが `# k`{.Agda} と `a`{.Agda} の対を含むなら、`a`{.Agda} の基礎となる集合は実際の第 `k`{.Agda} 項のそれであり、その添字に二つ目の値が記録されることはない。
<!--/-->

```agda
      s-uniq : (k : ℕ) (p : k < N) (a : S)
             → pr (# k) (a .fst) ∈ᵗ (envS α g) .fst
             → a .fst ≡ ((ext N g k) .fst) .fst
      s-uniq k p a ha =
          subst ⟨_⟩♯ (lookup-spec gV i (a .fst))
```

<!--en-->
The identification is made at the position `fromℕ' N k p`{.Agda} of `Fin N`{.Agda}. The lookup specification first determines `a`{.Agda}, then `ext-at`{.Agda} replaces the extended entry by the genuine entry, and the conversion identity moves the result back to `k`{.Agda}.
<!--zh-->
这一等同在 `Fin N`{.Agda} 的位置 `fromℕ' N k p`{.Agda} 处建立：查表规格先确定 `a`{.Agda}，`ext-at`{.Agda} 再把延拓的条目换成真正的条目，转换恒等式把结论搬运回 `k`{.Agda}。
<!--ja-->
この同一視は `Fin N`{.Agda} の位置 `fromℕ' N k p`{.Agda} で行う。参照の仕様がまず `a`{.Agda} を決定し、`ext-at`{.Agda} が延長された項を本来の項に置き換え、変換の等式が結論を `k`{.Agda} へ運ぶ。
<!--/-->

```agda
            (subst (λ k → pr (# k) (a .fst) ∈ᵗ (envS α g) .fst) (sym (toFromId' N k p)) ha)
        ∙ sym (cong (λ z → (z .fst) .fst) (ext-at N g i))
        ∙ cong (λ k → ((ext N g k) .fst) .fst) (toFromId' N k p)
        where
        i : Fin N
```

<!--en-->
Here `i`{.Agda} is the position `fromℕ' N k p`{.Agda}, which exists because of the bound `p`{.Agda}. The bound must stay explicit, since `ext`{.Agda} has no meaning for the sequence outside it.
<!--zh-->
这里 `i`{.Agda} 是位置 `fromℕ' N k p`{.Agda}，它的存在由界 `p`{.Agda} 保证。界必须保持显式，因为 `ext`{.Agda} 在界之外对序列没有意义。
<!--ja-->
ここで `i`{.Agda} は位置 `fromℕ' N k p`{.Agda} であり、境界 `p`{.Agda} によってその存在が保証される。`ext`{.Agda} はこの境界の外では列としての意味をもたないので、境界は明示しておく必要がある。
<!--/-->

```agda
        i = fromℕ' N k p
```

<!--en-->
The fold has `suc N`{.Agda} states, from the initial one to the state after all `N`{.Agda} entries. Each state comes with a proof that it belongs to `α`{.Agda}, and `∈-asFiber`{.Agda} turns that membership into an index of the presentation, giving an environment `h`{.Agda} of length `suc N`{.Agda}.
<!--zh-->
折叠共有 `suc N`{.Agda} 个状态，从初始状态一直到处理完全部 `N`{.Agda} 个条目后的状态。每个状态都带有属于 `α`{.Agda} 的证明，`∈-asFiber`{.Agda} 把这份成员关系化为呈现的指标，从而得到长度为 `suc N`{.Agda} 的环境 `h`{.Agda}。
<!--ja-->
畳み込みには、初期状態から `N`{.Agda} 個すべての項を処理した後の状態まで、`suc N`{.Agda} 個の状態がある。各状態には `α`{.Agda} への所属の証明があり、`∈-asFiber`{.Agda} がその所属を提示の添字に変えて、長さ `suc N`{.Agda} の環境 `h`{.Agda} を作る。
<!--/-->

```agda
      h : Fin (suc N) → ⟪ α .fst ⟫
      h i = ∈-asFiber {v = α .fst} ((chain N g (toℕ i)) .snd) .fst
```

<!--en-->
The family `hV`{.Agda} forgets the indices and returns to the sets of `V♯`{.Agda} that they name. The fibre equation of `∈-asFiber`{.Agda}, used below, shows that these sets are the fold states from which `h`{.Agda} was built.
<!--zh-->
族 `hV`{.Agda} 忘去指标，回到它们所指名的 `V♯`{.Agda} 中的集合。下文使用 `∈-asFiber`{.Agda} 的纤维等式，说明这些集合恰是构造 `h`{.Agda} 时所取的折叠状态。
<!--ja-->
族 `hV`{.Agda} は添字を忘れて、それらが名指す `V♯`{.Agda} の集合へ戻る。後で使う `∈-asFiber`{.Agda} のファイバー等式により、これらが `h`{.Agda} のもとになった畳み込み状態そのものであることが分かる。
<!--/-->

```agda
      hV : Fin (suc N) → V♯
      hV i = ⟪ α .fst ⟫↪ (h i)
```

<!--en-->
Let `C`{.Agda} be the graph of the environment `h`{.Agda}. Its domain has length `suc N`{.Agda}, and its entry at `k`{.Agda} records the fold state after the first `k`{.Agda} entries, from the initial state at zero to the final state at `N`{.Agda}.
<!--zh-->
令 `C`{.Agda} 为环境 `h`{.Agda} 的图。它的定义域长度为 `suc N`{.Agda}，在 `k`{.Agda} 处记录处理完前 `k`{.Agda} 个条目后的折叠状态，从零处的初始状态一直到 `N`{.Agda} 处的终点状态。
<!--ja-->
環境 `h`{.Agda} のグラフを `C`{.Agda} とする。その定義域の長さは `suc N`{.Agda} で、`k`{.Agda} 番目には最初の `k`{.Agda} 項を処理した後の畳み込み状態が記録される。零の初期状態から `N`{.Agda} の終点の状態までである。
<!--/-->

```agda
      C : S
      C = envS α h
```

<!--en-->
For every `k < suc N`{.Agda}, `chainMem`{.Agda} shows that the pair of `# k`{.Agda} and the fold state `chain N g k`{.Agda} belongs to `C`{.Agda}. As for the sequence itself, the proof passes through the corresponding position of `Fin (suc N)`{.Agda} and invokes the lookup specification.
<!--zh-->
对每个 `k < suc N`{.Agda}，`chainMem`{.Agda} 证明 `# k`{.Agda} 与折叠状态 `chain N g k`{.Agda} 的对属于 `C`{.Agda}。与序列本身相同，证明先转到 `Fin (suc N)`{.Agda} 中对应的位置，再调用查表规格。
<!--ja-->
各 `k < suc N`{.Agda} に対し、`chainMem`{.Agda} は `# k`{.Agda} と畳み込み状態 `chain N g k`{.Agda} の対が `C`{.Agda} に属することを示す。列そのものの場合と同様に、対応する `Fin (suc N)`{.Agda} の位置へ移り、参照の仕様を使う。
<!--/-->

```agda
      chainMem : (k : ℕ) (p : k < suc N)
               → pr (# k) (((chain N g k) .fst) .fst) ∈ᵗ C .fst
      chainMem k p = subst (λ k → pr (# k) (((chain N g k) .fst) .fst) ∈ᵗ C .fst)
        (toFromId' (suc N) k p)
        (subst ⟨_⟩♯ (sym (lookup-spec hV i (((chain N g (toℕ i)) .fst) .fst)))
```

<!--en-->
The fibre equation identifies the set named by `h i`{.Agda} with the fold state, and `toFromId'`{.Agda} restores the original numeral index. These two identifications complete the proof of the membership.
<!--zh-->
纤维等式把 `h i`{.Agda} 所指名的集合与折叠状态等同，而 `toFromId'`{.Agda} 还原原来的数码索引。这两项等同完成了成员关系的证明。
<!--ja-->
ファイバー等式は `h i`{.Agda} が名指す集合を畳み込み状態と同一視し、`toFromId'`{.Agda} は元の数項の添字を復元する。この二つの同一視で所属の証明が完成する。
<!--/-->

```agda
          (sym (∈-asFiber {v = α .fst} ((chain N g (toℕ i)) .snd) .snd)))
        where
        i : Fin (suc N)
        i = fromℕ' (suc N) k p
```

<!--en-->
The equation `e`{.Agda} lets us use the facts about the graph `envS α g`{.Agda} for the represented sequence `s`{.Agda}. The map `inS`{.Agda} moves a pair of the graph into `s`{.Agda}.
<!--zh-->
等式 `e`{.Agda} 使我们能够把关于图 `envS α g`{.Agda} 的事实用于被表示的序列 `s`{.Agda}。映射 `inS`{.Agda} 把图中的一个对搬运到 `s`{.Agda} 中。
<!--ja-->
等式 `e`{.Agda} により、グラフ `envS α g`{.Agda} についての事実を、表現される列 `s`{.Agda} に使える。`inS`{.Agda} はグラフの対を `s`{.Agda} へ運ぶ。
<!--/-->

```agda
      inS : (k : ℕ) (a : S) → pr (# k) (a .fst) ∈ᵗ (envS α g) .fst → pr (# k) (a .fst) ∈ᵗ s .fst
      inS k a = subst (λ w → pr (# k) (a .fst) ∈ᵗ w) (sym e)
```

<!--en-->
The reverse transport `outS`{.Agda} moves any pair of `s`{.Agda} back to the graph `envS α g`{.Agda}. The uniqueness argument needs this direction, since there an entry supplied by an arbitrary witness has to be compared with the genuine entry.
<!--zh-->
反向搬运 `outS`{.Agda} 把 `s`{.Agda} 的任意对移回图 `envS α g`{.Agda}。唯一性论证需要这个方向，因为那里要把任意见证给出的条目与真正的条目比较。
<!--ja-->
逆向きの輸送 `outS`{.Agda} は、`s`{.Agda} の任意の対をグラフ `envS α g`{.Agda} へ戻す。一意性の議論では、任意の証人が与える項を本来の項と比較する必要があるので、この向きが要る。
<!--/-->

```agda
      outS : (k : ℕ) (a : S) → pr (# k) (a .fst) ∈ᵗ s .fst → pr (# k) (a .fst) ∈ᵗ (envS α g) .fst
      outS k a = subst (λ w → pr (# k) (a .fst) ∈ᵗ w) e
```

<!--en-->
**Lemma** (`wit`{.Agda}) The code satisfies the graph formula. The witness of `Wit`{.Agda} takes the numeral `nn N`{.Agda} of the length, its successor `nn (suc N)`{.Agda} and the trace `C`{.Agda}. The other fields establish the domain of `s`{.Agda}, the trace as an environment over `α`{.Agda}, its initial entry, every transition, and the final application of the pairing graph.
<!--zh-->
**引理** (`wit`{.Agda}) 码满足图公式。`Wit`{.Agda} 的见证取长度的数码 `nn N`{.Agda}、它的后继 `nn (suc N)`{.Agda} 与轨迹 `C`{.Agda}。其余各项依次证明：`s`{.Agda} 的定义域、轨迹是取值于 `α`{.Agda} 的环境、初始条目、每一步转移，以及最后一次配对图的应用。
<!--ja-->
**補題** (`wit`{.Agda}) 符号はグラフの論理式を満たす。`Wit`{.Agda} の証人には、長さの数項 `nn N`{.Agda}、その後者 `nn (suc N)`{.Agda}、軌跡 `C`{.Agda} を選ぶ。残りの成分は、`s`{.Agda} の定義域、`α`{.Agda} 上の環境としての軌跡、その初期の項目、各遷移、そして対のグラフの最後の適用を証明する。
<!--/-->

```agda
    wit : Wit ((code N g) .fst) s
    wit = ∣ nn N , nn (suc N) , C
          , ( #∈ω N
            , refl
            , domIs
```

<!--en-->
The last component is witnessed by the state `chain N g N`{.Agda}. It is recorded in `C`{.Agda} at index `N`{.Agda}, and `app-graph`{.Agda} shows that `F`{.Agda} maps the pair of the numeral of the length and this state to the code `code N g`{.Agda}. The component is introduced by `∣_∣♯`{.Agda}.
<!--zh-->
最后一个分量由状态 `chain N g N`{.Agda} 见证。它记录在 `C`{.Agda} 的索引 `N`{.Agda} 处，`app-graph`{.Agda} 表明 `F`{.Agda} 把长度的数码与该状态的对映到码 `code N g`{.Agda}。这个分量由 `∣_∣♯`{.Agda} 引入。
<!--ja-->
最後の成分は状態 `chain N g N`{.Agda} が証人となる。この状態は `C`{.Agda} の添字 `N`{.Agda} に記録され、`app-graph`{.Agda} により、`F`{.Agda} が長さの数項とこの状態の対を符号 `code N g`{.Agda} へ写す。この成分は `∣_∣♯`{.Agda} で導入される。
<!--/-->

```agda
            , envOver α h
            , chainMem zero (suc-≤-suc zero-≤)
            , step
            , ∣ (chain N g N) .fst
              , ( chainMem N ≤-refl , app-graph (num N) (chain N g N) ) ∣♯ ) ∣♯
```

<!--en-->
To prove that `s`{.Agda} has domain `nn N`{.Agda}, take a member `x`{.Agda} of `nn N`{.Agda}. The environment `dom0`{.Agda} supplies a value for `x`{.Agda}, under a sheaf existential, with `domAt-in`{.Agda}, and the pair is moved from `envS α g`{.Agda} to `s`{.Agda} along `e`{.Agda}. The result is mapped with `map♯`{.Agda}.
<!--zh-->
为证明 `s`{.Agda} 的定义域是 `nn N`{.Agda}，取 `nn N`{.Agda} 的元素 `x`{.Agda}。环境 `dom0`{.Agda} 经 `domAt-in`{.Agda} 在层化存在量化之下给出 `x`{.Agda} 的取值，该对再沿 `e`{.Agda} 从 `envS α g`{.Agda} 搬运到 `s`{.Agda}。结果用 `map♯`{.Agda} 映出。
<!--ja-->
`s`{.Agda} の定義域が `nn N`{.Agda} であることを示すため、`nn N`{.Agda} の要素 `x`{.Agda} を取る。`dom0`{.Agda} が `domAt-in`{.Agda} を通して、層化存在量化の下で `x`{.Agda} の値を与え、その対を `e`{.Agda} に沿って `envS α g`{.Agda} から `s`{.Agda} へ運ぶ。結果は `map♯`{.Agda} で写す。
<!--/-->

```agda
      where
      domIs : DomIs s (nn N)
      domIs x =
          (λ m → map♯ (λ { (yy , p) → yy , subst (λ w → pr (x .fst) (yy .fst) ∈ᵗ w) (sym e) p })
                   (domAt-in (suc (suc zero)) (suc zero) δ dom0 x m))
```

<!--en-->
Conversely, if `s`{.Agda} contains a pair with first coordinate `x`{.Agda}, the pair is moved back to `envS α g`{.Agda} along `e`{.Agda}. The domain `dom0`{.Agda} of the graph, read with `domAt-out`{.Agda}, then gives that `x`{.Agda} is a member of `nn N`{.Agda}. This completes both directions of the domain statement.
<!--zh-->
反过来，若 `s`{.Agda} 包含第一坐标为 `x`{.Agda} 的对，该对沿 `e`{.Agda} 搬运回 `envS α g`{.Agda}。图的定义域 `dom0`{.Agda} 经 `domAt-out`{.Agda} 读取，便得 `x`{.Agda} 属于 `nn N`{.Agda}。至此定义域陈述的两个方向都已完成。
<!--ja-->
逆に、`s`{.Agda} が第一成分 `x`{.Agda} の対を含むなら、その対を `e`{.Agda} に沿って `envS α g`{.Agda} へ戻す。グラフの定義域 `dom0`{.Agda} を `domAt-out`{.Agda} で読むと、`x`{.Agda} が `nn N`{.Agda} の要素であることが従う。これで定義域の主張の両方向がそろう。
<!--/-->

```agda
        , (λ yy p → domAt-out (suc (suc zero)) (suc zero) δ dom0 x yy
                      (subst (λ w → pr (x .fst) (yy .fst) ∈ᵗ w) e p))
```

<!--en-->
For a transition at an index `i`{.Agda} in `nn N`{.Agda}, the lemma `∈#-elim`{.Agda} gives, under a sheaf existential, a number `k < N`{.Agda} whose numeral is `i`{.Agda}. The transition then takes as witnesses the numeral `nn (suc k)`{.Agda} of the successor, the genuine entry `ext N g k`{.Agda}, and the fold states `chain N g k`{.Agda} and `chain N g (suc k)`{.Agda}.
<!--zh-->
对 `nn N`{.Agda} 中的索引 `i`{.Agda} 处的转移，引理 `∈#-elim`{.Agda} 在层化存在量化之下给出数 `k < N`{.Agda}，其数码就是 `i`{.Agda}。转移的见证随后取后继的数码 `nn (suc k)`{.Agda}、真正的条目 `ext N g k`{.Agda}，以及折叠状态 `chain N g k`{.Agda} 与 `chain N g (suc k)`{.Agda}。
<!--ja-->
`nn N`{.Agda} の添字 `i`{.Agda} での遷移については、補題 `∈#-elim`{.Agda} が、層化存在量化の下で、数項が `i`{.Agda} であるような `k < N`{.Agda} を与える。遷移の証人には、後者の数項 `nn (suc k)`{.Agda}、本来の項 `ext N g k`{.Agda}、畳み込み状態 `chain N g k`{.Agda} と `chain N g (suc k)`{.Agda} を選ぶ。
<!--/-->

```agda
      step : (i : S) → i .fst ∈ᵗ # N → StepAt s C i
      step i i∈N = map♯ (λ { (k , p , ei) →
        nn (suc k) , (ext N g k) .fst , (chain N g k) .fst , (chain N g (suc k)) .fst
        , ( cong sucV (sym ei)
          , subst (λ w → pr w (((ext N g k) .fst) .fst) ∈ᵗ s .fst) (sym ei)
```

<!--en-->
The facts required by the transition now follow from the two graphs and the definition of the fold. The entry lies in `s`{.Agda} by `extMem`{.Agda} and `inS`{.Agda}. Both states lie in `C`{.Agda} by `chainMem`{.Agda}. The graph fact `app-graph`{.Agda} shows that `F`{.Agda} sends the entry and the previous state to the next state. Transports only replace `# k`{.Agda} by the index `i`{.Agda} that was given.
<!--zh-->
转移所需的事实现由两个图与折叠的定义给出。条目由 `extMem`{.Agda} 与 `inS`{.Agda} 属于 `s`{.Agda}；两个状态由 `chainMem`{.Agda} 属于 `C`{.Agda}；图事实 `app-graph`{.Agda} 表明 `F`{.Agda} 把条目与前一状态送到下一状态。各次搬运只负责把 `# k`{.Agda} 换回原先给定的索引 `i`{.Agda}。
<!--ja-->
遷移に必要な事実は、二つのグラフと畳み込みの定義から従う。項は `extMem`{.Agda} と `inS`{.Agda} によって `s`{.Agda} に属し、二つの状態は `chainMem`{.Agda} によって `C`{.Agda} に属し、グラフの事実 `app-graph`{.Agda} は `F`{.Agda} が項と一つ前の状態を次の状態へ送ることを示す。輸送は `# k`{.Agda} を最初に与えられた添字 `i`{.Agda} へ戻すためだけに使われる。
<!--/-->

```agda
              (inS k ((ext N g k) .fst) (extMem k p))
          , subst (λ w → pr w (((chain N g k) .fst) .fst) ∈ᵗ C .fst) (sym ei)
              (chainMem k (≤-suc p))
          , chainMem (suc k) (suc-≤-suc p)
          , app-graph (ext N g k) (chain N g k) ) }) (∈#-elim N (i .fst) i∈N)
```

<!--en-->
**Lemma** (`only`{.Agda}) Existence of the output does not yet make `fo`{.Agda} the graph of a function; we also need uniqueness. Every output `y`{.Agda} admitted by a witness `Wit y s`{.Agda} has the same underlying set as the code. This equality is a null proposition, so `recPath`{.Agda} eliminates the sheaf existential of `Wit`{.Agda} before the uniqueness argument starts.
<!--zh-->
**引理** (`only`{.Agda}) 输出的存在还不足以使 `fo`{.Agda} 成为函数的图，还需要唯一性：凡由见证 `Wit y s`{.Agda} 接受的输出 `y`{.Agda}，其底层集合都等于码的底层集合。该等式是零化命题，所以 `recPath`{.Agda} 先消去 `Wit`{.Agda} 的层化存在量化，再开始唯一性论证。
<!--ja-->
**補題** (`only`{.Agda}) 出力が存在するだけでは `fo`{.Agda} は関数のグラフにならず、一意性も必要である。証人 `Wit y s`{.Agda} が認めるどの出力 `y`{.Agda} も、符号と同じ基礎となる集合をもつ。この等式は零化命題なので、一意性の議論に入る前に `recPath`{.Agda} が `Wit`{.Agda} の層化存在量化を除去する。
<!--/-->

```agda
    only : (y : S) → Wit y s → y .fst ≡ ((code N g) .fst) .fst
    only y = recPath (λ { (n , m , C' , (n∈ω , em , hd , hE , h0 , hS , hF)) →
        Only.final n m C' n∈ω em hd hE h0 hS hF })
      where
```

<!--en-->
Fix an arbitrary witness with length `n`{.Agda}, successor `m`{.Agda} and trace `C'`{.Agda}. Its hypotheses say that `s`{.Agda} has domain `n`{.Agda}, that `C'`{.Agda} is an environment over `α`{.Agda} with domain `m`{.Agda}, that its initial entry is the pair of zero and zero, that every index below `n`{.Agda} has a transition, and that the end of the trace is paired with `n`{.Agda} to produce `y`{.Agda}.
<!--zh-->
固定一个任意见证，其中长度为 `n`{.Agda}，后继为 `m`{.Agda}，轨迹为 `C'`{.Agda}。各项假设说明：`s`{.Agda} 的定义域是 `n`{.Agda}，`C'`{.Agda} 是取值于 `α`{.Agda}、定义域为 `m`{.Agda} 的环境，其初始条目是零与零的对，`n`{.Agda} 以下的每个索引都有转移，并且轨迹终点与 `n`{.Agda} 配对后产生 `y`{.Agda}。
<!--ja-->
長さ `n`{.Agda}、後者 `m`{.Agda}、軌跡 `C'`{.Agda} をもつ任意の証人を固定する。仮定は、`s`{.Agda} の定義域が `n`{.Agda} であること、`C'`{.Agda} が `α`{.Agda} に値をとり定義域が `m`{.Agda} の環境であること、初期の項目が零と零の対であること、`n`{.Agda} 未満の各添字に遷移があること、軌跡の終点を `n`{.Agda} と対にすると `y`{.Agda} が得られることを述べる。
<!--/-->

```agda
      module Only (n m C' : S) (n∈ω : n .fst ∈ᵗ ω) (em : m .fst ≡ sucV (n .fst))
                  (hd : DomIs s n) (hE : EnvC m C')
                  (h0 : pr (# zero) (# zero) ∈ᵗ C' .fst)
                  (hS : (i : S) → i .fst ∈ᵗ n .fst → StepAt s C' i)
                  (hF : ∥ Σ[ v ∶ S ] ( pr (n .fst) (v .fst) ∈ᵗ C' .fst
```

<!--en-->
The final clause `hF`{.Agda} is a sheaf existential of a state `v`{.Agda} that the trace records at `n`{.Agda} and that `F`{.Agda} maps together with `n`{.Agda} to `y`{.Agda}. It does not choose a state. Below it is eliminated only into an equality of sets, which is a null proposition.
<!--zh-->
末端子句 `hF`{.Agda} 是状态 `v`{.Agda} 的层化存在量化：轨迹在 `n`{.Agda} 处记录 `v`{.Agda}，`F`{.Agda} 把 `v`{.Agda} 与 `n`{.Agda} 一同映到 `y`{.Agda}。它并没有选定状态；下文只把它消去到集合的相等中，而相等是零化命题。
<!--ja-->
終端の条件 `hF`{.Agda} は、軌跡が `n`{.Agda} に記録し、`F`{.Agda} が `n`{.Agda} とともに `y`{.Agda} へ写すような状態 `v`{.Agda} の層化存在量化である。状態を選ぶものではなく、後では集合の等式、すなわち零化命題の中へだけ除去する。
<!--/-->

```agda
                                     × pr (pr (n .fst) (v .fst)) (y .fst) ∈ᵗ F .fst ) ∥♯[ ℓ ])
                  where
```

<!--en-->
The length `n`{.Agda} of the witness must equal the numeral `nn N`{.Agda} as a set. Both describe the domain of the same sequence `s`{.Agda}: `hd`{.Agda} gives it through the arbitrary witness, and `dom0`{.Agda} gives it through the representation `e`{.Agda}. The axiom of extensionality for `L`{.Agda}, `extensionalL`{.Agda}, reduces the equation to two implications between memberships, and `Ω♯⁺≡`{.Agda} turns them into an equality of truth values.
<!--zh-->
见证中的长度 `n`{.Agda} 作为集合必等于数码 `nn N`{.Agda}。二者都描述同一序列 `s`{.Agda} 的定义域：`hd`{.Agda} 经任意见证给出，`dom0`{.Agda} 经表示 `e`{.Agda} 给出。`L`{.Agda} 的外延公理 `extensionalL`{.Agda} 把该等式化为成员关系之间的两个蕴涵，`Ω♯⁺≡`{.Agda} 再把它们化为真值的相等。
<!--ja-->
証人の長さ `n`{.Agda} は、集合として数項 `nn N`{.Agda} に等しくなければならない。どちらも同じ列 `s`{.Agda} の定義域を表し、`hd`{.Agda} は任意の証人から、`dom0`{.Agda} は表示 `e`{.Agda} からそれを与える。`L`{.Agda} の外延性公理 `extensionalL`{.Agda} により、この等式は所属の間の二つの含意へ帰着し、`Ω♯⁺≡`{.Agda} がそれらを真理値の等式に変える。
<!--/-->

```agda
        n≡ : n .fst ≡ # N
        n≡ = cong (λ p → p .fst) (extensionalL {a = n} {b = nn N} (λ x → Ω♯⁺≡ (fwd x) (bwd x)))
          where
          fwd : (x : S) → x .fst ∈ᵗ n .fst → x .fst ∈ᵗ # N
          fwd x x∈n = recΩ (x .fst ∈ # N)
```

<!--en-->
For the forward implication, let `x`{.Agda} be a member of `n`{.Agda}. By `hd`{.Agda} there is a value for `x`{.Agda} in `s`{.Agda}, under a sheaf existential, so `recΩ`{.Agda} eliminates it into the membership we want. The pair is moved to the graph `envS α g`{.Agda} along `e`{.Agda}, and the known domain `dom0`{.Agda}, read with `domAt-out`{.Agda}, gives that `x`{.Agda} is a member of `nn N`{.Agda}.
<!--zh-->
对向前蕴涵，设 `x`{.Agda} 属于 `n`{.Agda}。由 `hd`{.Agda}，`s`{.Agda} 中在层化存在量化之下有 `x`{.Agda} 的取值，所以用 `recΩ`{.Agda} 把它消去到所求的成员关系。该对沿 `e`{.Agda} 搬运到图 `envS α g`{.Agda}，再读取已知的定义域 `dom0`{.Agda}，由 `domAt-out`{.Agda} 得 `x`{.Agda} 属于 `nn N`{.Agda}。
<!--ja-->
順方向では、`x`{.Agda} を `n`{.Agda} の要素とする。`hd`{.Agda} により、`s`{.Agda} に `x`{.Agda} の値が層化存在量化の下で存在するので、`recΩ`{.Agda} で求める所属へ除去する。その対を `e`{.Agda} に沿ってグラフ `envS α g`{.Agda} へ運び、既知の定義域 `dom0`{.Agda} を `domAt-out`{.Agda} で読むと、`x`{.Agda} が `nn N`{.Agda} の要素であることが従う。
<!--/-->

```agda
            (λ { (yy , p) → domAt-out (suc (suc zero)) (suc zero) δ dom0 x yy
                              (subst (λ w → pr (x .fst) (yy .fst) ∈ᵗ w) e p) })
            (hd x .fst x∈n)
          bwd : (x : S) → x .fst ∈ᵗ # N → x .fst ∈ᵗ n .fst
          bwd x x∈N = recΩ (x .fst ∈ n .fst)
```

<!--en-->
For the reverse implication, a member `x`{.Agda} of `nn N`{.Agda} gives, by `domAt-in`{.Agda}, a pair in the graph `envS α g`{.Agda} under a sheaf existential. After moving it to `s`{.Agda} along `e`{.Agda}, the converse half of `hd`{.Agda} shows that `x`{.Agda} is a member of `n`{.Agda}. Thus the length is recovered from the domain of the sequence, without choosing a representation.
<!--zh-->
对反向蕴涵，`nn N`{.Agda} 的元素 `x`{.Agda} 经 `domAt-in`{.Agda} 在层化存在量化之下给出图 `envS α g`{.Agda} 中的一个对。沿 `e`{.Agda} 把它搬运到 `s`{.Agda} 后，`hd`{.Agda} 的反向部分推出 `x`{.Agda} 属于 `n`{.Agda}。因此，长度由序列的定义域恢复，而无须选定表示。
<!--ja-->
逆方向では、`nn N`{.Agda} の要素 `x`{.Agda} から、`domAt-in`{.Agda} により、グラフ `envS α g`{.Agda} の対が層化存在量化の下で得られる。それを `e`{.Agda} に沿って `s`{.Agda} へ運ぶと、`hd`{.Agda} の逆向きの部分から `x`{.Agda} が `n`{.Agda} の要素であることが従う。したがって、表示を選ぶことなく、列の定義域から長さを復元できる。
<!--/-->

```agda
            (λ { (yy , p) → hd x .snd yy (subst (λ w → pr (x .fst) (yy .fst) ∈ᵗ w) (sym e) p) })
            (domAt-in (suc (suc zero)) (suc zero) δ dom0 x x∈N)
```

<!--en-->
Since `C'`{.Agda} is an environment over `α`{.Agda}, it is single-valued, and `svC`{.Agda} is this fact read with `svAt-out`{.Agda}: two pairs of `C'`{.Agda} with the same first coordinate have equal second coordinates. It will compare the state that an arbitrary trace records with the state forced by the fold.
<!--zh-->
由于 `C'`{.Agda} 是取值于 `α`{.Agda} 的环境，它是单值的，`svC`{.Agda} 就是用 `svAt-out`{.Agda} 读出的这个事实：`C'`{.Agda} 中第一坐标相同的两个对，第二坐标相等。它将用来比较任意轨迹所记录的状态与折叠所强制的状态。
<!--ja-->
`C'`{.Agda} は `α`{.Agda} 上の環境なので一価であり、`svC`{.Agda} は `svAt-out`{.Agda} で読んだこの事実である。`C'`{.Agda} の二つの対の第一成分が同じなら、第二成分は等しい。これを用いて、任意の軌跡が記録する状態を、畳み込みが定める状態と比較する。
<!--/-->

```agda
        svC : (x v v' : S) → pr (x .fst) (v .fst) ∈ᵗ C' .fst → pr (x .fst) (v' .fst) ∈ᵗ C' .fst
            → v .fst ≡ v' .fst
        svC = svAt-out (suc (suc zero)) (α ∷ m ∷ C' ∷ [])
                (envOver-sv (suc (suc zero)) (suc zero) zero (α ∷ m ∷ C' ∷ []) hE)
```

<!--en-->
The central induction `entry`{.Agda} states that every value that `C'`{.Agda} records at an index `k < suc N`{.Agda} is the fold state `chain N g k`{.Agda}. At index zero, the initial entry of the trace and single-valuedness `svC`{.Agda} identify both values with zero.
<!--zh-->
核心的归纳 `entry`{.Agda} 断言：对每个 `k < suc N`{.Agda}，`C'`{.Agda} 在索引 `k`{.Agda} 处记录的任何取值都是折叠状态 `chain N g k`{.Agda}。在索引零处，轨迹的初始条目与单值性 `svC`{.Agda} 使两个取值都等于零。
<!--ja-->
中心となる帰納 `entry`{.Agda} は、各 `k < suc N`{.Agda} について、`C'`{.Agda} が添字 `k`{.Agda} に記録するどの値も畳み込み状態 `chain N g k`{.Agda} であると述べる。添字零では、軌跡の初期の項目と一価性 `svC`{.Agda} により、両方の値が零と等しくなる。
<!--/-->

```agda
        entry : (k : ℕ) → k < suc N → (v : S)
              → pr (# k) (v .fst) ∈ᵗ C' .fst → v .fst ≡ ((chain N g k) .fst) .fst
        entry 0    p v hv = svC (nn zero) v (nn zero) hv h0
        entry (suc k) p v hv = recPath
          (λ { (j , a , u , w , (ej , ha , hu , hw , hFw)) →
```

<!--en-->
In the successor case, the transition at `k`{.Agda} is a sheaf existential, so `recPath`{.Agda} opens it. It supplies an entry `a`{.Agda} of the sequence, a previous state `u`{.Agda} and a new state `w`{.Agda}. The lemma `s-uniq`{.Agda} identifies `a`{.Agda} with the genuine `k`{.Agda}-th entry, the induction hypothesis identifies `u`{.Agda} with `chain N g k`{.Agda}, and `app-uniq`{.Agda} then identifies `w`{.Agda} with the next fold state.
<!--zh-->
在后继情形，`k`{.Agda} 处的转移是层化存在量化，所以用 `recPath`{.Agda} 打开它，得到序列条目 `a`{.Agda}、前一状态 `u`{.Agda} 与新状态 `w`{.Agda}。引理 `s-uniq`{.Agda} 把 `a`{.Agda} 等同于真正的第 `k`{.Agda} 个条目，归纳假设把 `u`{.Agda} 等同于 `chain N g k`{.Agda}，`app-uniq`{.Agda} 再把 `w`{.Agda} 等同于下一个折叠状态。
<!--ja-->
後者の場合、`k`{.Agda} での遷移は層化存在量化なので、`recPath`{.Agda} がそれを開く。列の項 `a`{.Agda}、一つ前の状態 `u`{.Agda}、新しい状態 `w`{.Agda} が得られる。補題 `s-uniq`{.Agda} は `a`{.Agda} を本来の第 `k`{.Agda} 項と同一視し、帰納仮定は `u`{.Agda} を `chain N g k`{.Agda} と同一視し、`app-uniq`{.Agda} が `w`{.Agda} を次の畳み込み状態と同一視する。
<!--/-->

```agda
            let ea : a .fst ≡ ((ext N g k) .fst) .fst
                ea = s-uniq k p' a (outS k a ha)
                eu : u .fst ≡ ((chain N g k) .fst) .fst
                eu = entry k (≤-suc p') u hu
                ew : w .fst ≡ ((chain N g (suc k)) .fst) .fst
```

<!--en-->
The transition is available because `k < N`{.Agda}, which follows from the successor bound. Single-valuedness `svC`{.Agda} equates the value `v`{.Agda} that was given with `w`{.Agda}, and the argument just made equates `w`{.Agda} with `chain N g (suc k)`{.Agda}. The transition itself is taken from `hS`{.Agda} at the numeral of `k`{.Agda}, which is a member of `n`{.Agda} because `n`{.Agda} is the numeral of `N`{.Agda}.
<!--zh-->
由后继索引的界可得 `k < N`{.Agda}，所以转移可用。单值性 `svC`{.Agda} 把原先给定的取值 `v`{.Agda} 与 `w`{.Agda} 等同，前面的论证再把 `w`{.Agda} 与 `chain N g (suc k)`{.Agda} 等同。转移本身取自 `hS`{.Agda} 在 `k`{.Agda} 的数码处的值，因为 `n`{.Agda} 是 `N`{.Agda} 的数码，该数码属于 `n`{.Agda}。
<!--ja-->
後続の境界から `k < N`{.Agda} が得られるので、遷移を使える。一価性 `svC`{.Agda} が最初に与えられた値 `v`{.Agda} を `w`{.Agda} と同一視し、先の議論が `w`{.Agda} を `chain N g (suc k)`{.Agda} と同一視する。遷移そのものは、`k`{.Agda} の数項での `hS`{.Agda} から取る。`n`{.Agda} が `N`{.Agda} の数項なので、その数項は `n`{.Agda} に属する。
<!--/-->

```agda
                ew = app-uniq (ext N g k) (chain N g k) w
                       (subst (λ q → pr q (w .fst) ∈ᵗ F .fst) (cong₂ pr ea eu) hFw)
            in svC (nn (suc k)) v w hv
                 (subst (λ z → pr z (w .fst) ∈ᵗ C' .fst) ej hw) ∙ ew })
          (hS (nn k) (subst (λ z → # k ∈ᵗ z) (sym n≡) (#mono k N p')))
```

<!--en-->
The predecessor bound `p'`{.Agda} is the small arithmetic fact that the induction needs: from `suc k < suc N`{.Agda} we get `k < N`{.Agda}. It ensures that the entry at `k`{.Agda} is genuine and that the step at `k`{.Agda} lies within the sequence.
<!--zh-->
前驱界 `p'`{.Agda} 是归纳所需的小型算术事实：由 `suc k < suc N`{.Agda} 得到 `k < N`{.Agda}。它保证第 `k`{.Agda} 个条目确实存在，并且 `k`{.Agda} 处的折叠步骤位于序列范围内。
<!--ja-->
前者の境界 `p'`{.Agda} は、帰納法に必要な小さな算術事実で、`suc k < suc N`{.Agda} から `k < N`{.Agda} を得る。これにより、`k`{.Agda} での項が本来の項であり、`k`{.Agda} での畳み込み段階が列の範囲内にあることが保証される。
<!--/-->

```agda
          where
          p' : k < N
          p' = pred-≤-pred p
```

<!--en-->
It remains to determine the output `y`{.Agda}. The final clause `hF`{.Agda} is a sheaf existential, opened by `recPath`{.Agda}, of a state `v`{.Agda} recorded at the length `n`{.Agda}. The equation `n≡`{.Agda} carries this membership to the index `# N`{.Agda}, where `entry`{.Agda} identifies `v`{.Agda} with the final fold state `chain N g N`{.Agda}.
<!--zh-->
最后还需确定输出 `y`{.Agda}。末端子句 `hF`{.Agda} 是层化存在量化，由 `recPath`{.Agda} 打开，给出在长度 `n`{.Agda} 处记录的状态 `v`{.Agda}。等式 `n≡`{.Agda} 把该成员关系搬运到索引 `# N`{.Agda}，在那里 `entry`{.Agda} 把 `v`{.Agda} 等同于最终折叠状态 `chain N g N`{.Agda}。
<!--ja-->
残るのは出力 `y`{.Agda} の決定である。終端の条件 `hF`{.Agda} は層化存在量化で、`recPath`{.Agda} が開くと、長さ `n`{.Agda} に記録された状態 `v`{.Agda} が得られる。等式 `n≡`{.Agda} がこの所属を添字 `# N`{.Agda} へ運び、そこで `entry`{.Agda} が `v`{.Agda} を最終の畳み込み状態 `chain N g N`{.Agda} と同一視する。
<!--/-->

```agda
        final : y .fst ≡ ((code N g) .fst) .fst
        final = recPath
          (λ { (v , (hv , hy)) →
            let hv' : pr (# N) (v .fst) ∈ᵗ C' .fst
                hv' = subst (λ z → pr z (v .fst) ∈ᵗ C' .fst) n≡ hv
```

<!--en-->
The final clause also says that `F`{.Agda} maps the pair of `n`{.Agda} and `v`{.Agda} to `y`{.Agda}. After replacing these inputs by `# N`{.Agda} and the final state, `app-uniq`{.Agda} gives `y .fst ≡ ((code N g) .fst) .fst`{.Agda}. This is the uniqueness of the output among those satisfying the graph formula.
<!--zh-->
末端子句还说明 `F`{.Agda} 把 `n`{.Agda} 与 `v`{.Agda} 的对映到 `y`{.Agda}。把这两个输入换成 `# N`{.Agda} 与最终状态后，`app-uniq`{.Agda} 给出 `y .fst ≡ ((code N g) .fst) .fst`{.Agda}。这就是满足图公式的输出的唯一性。
<!--ja-->
終端の条件はさらに、`F`{.Agda} が `n`{.Agda} と `v`{.Agda} の対を `y`{.Agda} へ写すことを述べる。これらの入力を `# N`{.Agda} と最終状態に置き換えると、`app-uniq`{.Agda} から `y .fst ≡ ((code N g) .fst) .fst`{.Agda} が得られる。これが、グラフの論理式を満たす出力の一意性である。
<!--/-->

```agda
                ev : v .fst ≡ ((chain N g N) .fst) .fst
                ev = entry N ≤-refl v hv'
            in app-uniq (num N) (chain N g N) y
                 (subst (λ q → pr q (y .fst) ∈ᵗ F .fst) (cong₂ pr n≡ ev) hy) })
          hF
```

</div>
</details>


<!--en-->
### The coding map and its injectivity

We now put the pieces together. The type `Mem s`{.Agda} is the membership of `s`{.Agda} in `seqL α`{.Agda}, so everything below concerns the sets that are graphs of finite environments over `α`{.Agda}, not arbitrary elements of the universe.
<!--zh-->
### 编码映射及其单射性

现在把各部分拼在一起。类型 `Mem s`{.Agda} 就是 `s`{.Agda} 属于 `seqL α`{.Agda}，因此下文只涉及作为 `α`{.Agda} 上有限环境的图的集合，而不是宇宙中的任意元素。
<!--ja-->
### 符号化の写像とその単射性

ここで各部分をまとめる。型 `Mem s`{.Agda} は `s`{.Agda} が `seqL α`{.Agda} に属するという意味であり、以下は、`α`{.Agda} 上の有限環境のグラフである集合だけを対象とし、宇宙の任意の要素は扱わない。
<!--/-->

```agda
  Mem : S → Type (ℓ-suc ℓ)
  Mem s = s .fst ∈ᵗ (seqL α) .fst
```

<!--en-->
A representation of `s`{.Agda} is a length `n`{.Agda}, an environment `g`{.Agda} of that length, and an equation of `s`{.Agda} with the graph of `g`{.Agda}. The type `Rep s`{.Agda} is the sheaf existential of these data, so it records that a representation exists but chooses none.
<!--zh-->
`s`{.Agda} 的一种表示由长度 `n`{.Agda}、该长度的环境 `g`{.Agda}，以及 `s`{.Agda} 与 `g`{.Agda} 的图的相等组成。类型 `Rep s`{.Agda} 是这些数据的层化存在量化，所以它记录表示存在，却不选定任何一种。
<!--ja-->
`s`{.Agda} の表示は、長さ `n`{.Agda}、その長さの環境 `g`{.Agda}、そして `s`{.Agda} が `g`{.Agda} のグラフに等しいという等式からなる。型 `Rep s`{.Agda} はこれらのデータの層化存在量化で、表示が存在することを記録するが、どれも選ばない。
<!--/-->

```agda
  Rep : S → Type (ℓ-suc ℓ)
  Rep s = ∥ Σ[ n ∶ ℕ ] Σ[ g ∶ Ix α n ] (s .fst ≡ (envS α g) .fst) ∥♯[ ℓ ]
```

<!--en-->
Membership in `seqL α`{.Agda} gives a representation. First `seqL-out`{.Agda} gives, under a sheaf existential, a length at which `s`{.Agda} belongs to an environment set. Then `envSet-out`{.Agda} describes that environment set and gives an environment and the equation of `s`{.Agda} with its graph, again under the sheaf existential. The two steps are chained with `bind♯`{.Agda} and `map♯`{.Agda}.
<!--zh-->
属于 `seqL α`{.Agda} 就给出一种表示。`seqL-out`{.Agda} 先在层化存在量化之下给出某个长度，使 `s`{.Agda} 属于相应的环境集；然后 `envSet-out`{.Agda} 刻画该环境集，仍在层化存在量化之下给出环境以及 `s`{.Agda} 与其图的相等。两步由 `bind♯`{.Agda} 与 `map♯`{.Agda} 衔接。
<!--ja-->
`seqL α`{.Agda} への所属は表示を与える。まず `seqL-out`{.Agda} が、層化存在量化の下で、`s`{.Agda} が環境集合に属するような長さを与える。次に `envSet-out`{.Agda} がその環境集合を記述し、同じく層化存在量化の下で、環境と `s`{.Agda} がそのグラフに等しいという等式を与える。二つの段階は `bind♯`{.Agda} と `map♯`{.Agda} で連ねられる。
<!--/-->

```agda
  rep : (s : S) → Mem s → Rep s
  rep s m = bind♯ (seqL-out α s m) (λ t →
    map♯ (λ { (g , e) → t .fst , g , e }) (envSet-out α (t .fst) s (t .snd)))
```

<!--en-->
The graph formula `fo`{.Agda} now defines a function on `seqL α`{.Agda}. The record `Recursion`{.Agda} needs, for every `s`{.Agda} in `seqL α`{.Agda}, a contractible type of outputs satisfying `fo`{.Agda}. Each representation `(n, g, e)`{.Agda} supplies the candidate `code n g`{.Agda} together with the proof that it is the only output. Mapping the sheaf existential `rep s m`{.Agda} of representations into this unique existence makes it a valid input to `mereFunct`{.Agda}, which concludes contractibility without choosing a representation.
<!--zh-->
图公式 `fo`{.Agda} 现在在 `seqL α`{.Agda} 上定义了一个函数。记录 `Recursion`{.Agda} 要求：对 `seqL α`{.Agda} 中的每个 `s`{.Agda}，满足 `fo`{.Agda} 的输出所成的类型可缩。每个表示 `(n, g, e)`{.Agda} 都给出候选值 `code n g`{.Agda}，以及它是唯一输出的证明。把表示的层化存在量化 `rep s m`{.Agda} 映到这条唯一存在之中，它就成为 `mereFunct`{.Agda} 的合法输入，后者在不选定表示的情况下得出可缩性。
<!--ja-->
こうして論理式 `fo`{.Agda} は `seqL α`{.Agda} の上の関数を定める。レコード `Recursion`{.Agda} は、`seqL α`{.Agda} の各 `s`{.Agda} に対し、`fo`{.Agda} を満たす出力の型が可縮であることを要求する。各表示 `(n, g, e)`{.Agda} は候補 `code n g`{.Agda} と、それが唯一の出力であることの証明を与える。表示の層化存在量化 `rep s m`{.Agda} をこの一意存在へ写すと、`mereFunct`{.Agda} の正しい入力になり、`mereFunct`{.Agda} は表示を選ぶことなく可縮性を結論する。
<!--/-->

```agda
  R : Recursion
  R = record
    { dom   = seqL α
    ; graph = fo
    ; funct = λ s m → mereFunct fo s (map♯ (λ { (n , g , e) →
```

<!--en-->
For one representation, `fo-in`{.Agda} shows that the code lies in the graph. Another output `y'`{.Agda} in the graph is turned into a witness by `fo-out`{.Agda}, and `AtSeq.only`{.Agda} identifies it with the code. Being constructible is a property of a set, so equality of the underlying sets gives equality of the elements of `S`{.Agda}, by `Σ≡Prop`{.Agda}.
<!--zh-->
对一种表示，`fo-in`{.Agda} 证明码属于图。图中的另一个输出 `y'`{.Agda} 由 `fo-out`{.Agda} 转成见证，`AtSeq.only`{.Agda} 再把它与码等同。可构造性是集合的性质，所以底层集合的相等就给出 `S`{.Agda} 的元素的相等，由 `Σ≡Prop`{.Agda} 得出。
<!--ja-->
一つの表示について、`fo-in`{.Agda} は符号がグラフに属することを示す。グラフの別の出力 `y'`{.Agda} は `fo-out`{.Agda} で証人に変えられ、`AtSeq.only`{.Agda} が符号と同一視する。構成可能であることは集合の性質なので、基礎となる集合の等式から `S`{.Agda} の要素の等式が `Σ≡Prop`{.Agda} によって得られる。
<!--/-->

```agda
        (code n g) .fst
        , ( fo-in ((code n g) .fst) s (AtSeq.wit n g s e)
          , λ y' h → Σ≡Prop (λ v → (isL v) .snd) (AtSeq.only n g s e y' (fo-out y' s h)) ) })
        (rep s m)) }
```

<!--en-->
The module `Of`{.Agda} of the recursion chapter turns a recursion into its value operation. We keep the function `val`{.Agda} and the fact `val-uniq`{.Agda} that every output satisfying the graph is that value. These are what the internal injection needs.
<!--zh-->
递归章节的模块 `Of`{.Agda} 把一个递归转成它的取值运算。我们保留函数 `val`{.Agda}，以及「满足图的任何输出都是该值」的事实 `val-uniq`{.Agda}。构造内部单射所需要的正是这两项。
<!--ja-->
再帰の章のモジュール `Of`{.Agda} は、再帰をその値の演算に変える。関数 `val`{.Agda} と、グラフを満たすどの出力もその値であるという事実 `val-uniq`{.Agda} を取り出す。内部単射の構成に必要なのはこの二つである。
<!--/-->

```agda
  module T = Of R using ( funct; val; val-uniq )
```

<!--en-->
The function `fn s m`{.Agda} is this value for the member `s`{.Agda} of `seqL α`{.Agda}. The proof `m`{.Agda} of membership is an argument, but membership is a null proposition, so the value does not depend on which proof is given.
<!--zh-->
函数 `fn s m`{.Agda} 是 `seqL α`{.Agda} 的元素 `s`{.Agda} 的这个取值。成员关系证明 `m`{.Agda} 是参数，但成员关系是零化命题，所以取值不依赖于给出的是哪一个证明。
<!--ja-->
関数 `fn s m`{.Agda} は、`seqL α`{.Agda} の要素 `s`{.Agda} に対するこの値である。所属の証明 `m`{.Agda} は引数であるが、所属は零化命題なので、値はどの証明を与えるかに依存しない。
<!--/-->

```agda
  fn : (s : S) → Mem s → S
  fn = T.val
```

<!--en-->
If `s`{.Agda} is represented by an environment `g`{.Agda} of length `n`{.Agda}, then `code n g`{.Agda} satisfies `fo`{.Agda}, by `fo-in`{.Agda} and `AtSeq.wit`{.Agda}. Uniqueness of the value, `val-uniq`{.Agda}, gives `fn s m ≡ (code n g) .fst`{.Agda}. This holds for every given representation, so no representation needs to be chosen.
<!--zh-->
只要 `s`{.Agda} 由长度为 `n`{.Agda} 的环境 `g`{.Agda} 表示，`code n g`{.Agda} 就满足 `fo`{.Agda}，由 `fo-in`{.Agda} 与 `AtSeq.wit`{.Agda} 得出。取值的唯一性 `val-uniq`{.Agda} 因而给出 `fn s m ≡ (code n g) .fst`{.Agda}。这对每个给定的表示都成立，所以无须选取表示。
<!--ja-->
`s`{.Agda} が長さ `n`{.Agda} の環境 `g`{.Agda} で表示されるなら、`fo-in`{.Agda} と `AtSeq.wit`{.Agda} により `code n g`{.Agda} は `fo`{.Agda} を満たす。値の一意性 `val-uniq`{.Agda} から `fn s m ≡ (code n g) .fst`{.Agda} が得られる。これは与えられたどの表示についても成り立つので、表示を選ぶ必要はない。
<!--/-->

```agda
  fn-code : (s : S) (m : Mem s) (n : ℕ) (g : Ix α n) → s .fst ≡ (envS α g) .fst
          → fn s m ≡ (code n g) .fst
  fn-code s m n g e = T.val-uniq s m ((code n g) .fst) (fo-in ((code n g) .fst) s (AtSeq.wit n g s e))
```

<!--en-->
The value of `fn`{.Agda} lies in `α`{.Agda}. The goal is a membership, hence a null proposition, so `recΩ`{.Agda} eliminates the representation `rep s m`{.Agda}. For a representative `(n, g)`{.Agda}, the second component of `code n g`{.Agda} proves membership in `α`{.Agda}, and `fn-code`{.Agda} moves it to `fn s m`{.Agda}.
<!--zh-->
`fn`{.Agda} 的取值仍位于 `α`{.Agda} 中。目标是成员关系，也就是零化命题，所以 `recΩ`{.Agda} 消去表示 `rep s m`{.Agda}。对代表 `(n, g)`{.Agda}，`code n g`{.Agda} 的第二分量证明它属于 `α`{.Agda}，再由 `fn-code`{.Agda} 搬运到 `fn s m`{.Agda}。
<!--ja-->
`fn`{.Agda} の値は `α`{.Agda} の内部にとどまる。目標は所属、したがって零化命題なので、`recΩ`{.Agda} が表示 `rep s m`{.Agda} を除去する。代表 `(n, g)`{.Agda} については、`code n g`{.Agda} の第二成分が `α`{.Agda} への所属を証し、`fn-code`{.Agda} がそれを `fn s m`{.Agda} へ運ぶ。
<!--/-->

```agda
  into : (s : S) (m : Mem s) → (fn s m) .fst ∈ᵗ α .fst
  into s m = recΩ ((fn s m) .fst ∈ α .fst)
    (λ { (n , g , e) → subst (λ w → w .fst ∈ᵗ α .fst) (sym (fn-code s m n g e)) ((code n g) .snd) })
    (rep s m)
```

<!--en-->
These facts form a `DefinableMap`{.Agda} from `seqL α`{.Agda} to `α`{.Agda}. The record keeps the function `fn`{.Agda}, the proof `into`{.Agda} that its values lie in the codomain, and the formula `fo`{.Agda}, together with two fields tying them. The field `defines`{.Agda} says that the chosen value satisfies the formula and `only`{.Agda} says that every output satisfying it is that value. From a definable map with an injectivity proof, the module `Inj`{.Agda} builds the actual graph in `L`{.Agda}.
<!--zh-->
这些事实组成一个从 `seqL α`{.Agda} 到 `α`{.Agda} 的 `DefinableMap`{.Agda}。该记录保存函数 `fn`{.Agda}、取值落在陪域中的证明 `into`{.Agda}，以及公式 `fo`{.Agda}，另有两个字段把它们联系起来：`defines`{.Agda} 说所取之值满足该公式，`only`{.Agda} 说每个满足公式的输出都是这个值。有了可定义映射和单射性证明，模块 `Inj`{.Agda} 就在 `L`{.Agda} 中构造实际的图。
<!--ja-->
これらの事実から、`seqL α`{.Agda} から `α`{.Agda} への `DefinableMap`{.Agda} が得られる。このレコードは関数 `fn`{.Agda}、その値が終域に属することの証明 `into`{.Agda}、論理式 `fo`{.Agda} を保持し、それらを結ぶ二つのフィールドを持つ。`defines`{.Agda} は選ばれた値が論理式を満たすことを、`only`{.Agda} は論理式を満たすどの出力もその値であることを述べる。定義可能な写像と単射性の証明から、モジュール `Inj`{.Agda} が `L`{.Agda} の中に実際のグラフを作る。
<!--/-->

```agda
  D : DefinableMap
  D = record
    { dom = seqL α ; cod = α ; fn = fn ; into = into ; graph = fo
    ; defines = λ s m → T.funct s m .fst .snd
    ; only    = λ s m y h → sym (T.val-uniq s m y h) }
```

<!--en-->
**Lemma** (`inj`{.Agda}) To prove injectivity, suppose two members of `seqL α`{.Agda} have equal values of `fn`{.Agda}. Their representations are sheaf existentials, but the equality of underlying sets we want is a null proposition, so `recPath`{.Agda} eliminates both and lets us compare arbitrary representatives `(n, g)`{.Agda} and `(n', g')`{.Agda}. The helper `go`{.Agda} does the comparison.
<!--zh-->
**引理** (`inj`{.Agda}) 为证明单射性，设 `seqL α`{.Agda} 的两个元素的 `fn`{.Agda} 取值相等。它们的表示是层化存在量化，但所求的底层集合的相等是零化命题，所以 `recPath`{.Agda} 可以同时消去两份，使我们比较任意代表 `(n, g)`{.Agda} 与 `(n', g')`{.Agda}。比较由辅助函数 `go`{.Agda} 完成。
<!--ja-->
**補題** (`inj`{.Agda}) 単射性を示すため、`seqL α`{.Agda} の二つの要素が同じ `fn`{.Agda} の値をもつと仮定する。それぞれの表示は層化存在量化であるが、求める基礎となる集合の等式は零化命題なので、`recPath`{.Agda} で両方を除去し、任意の代表 `(n, g)`{.Agda} と `(n', g')`{.Agda} を比較できる。比較は補助関数 `go`{.Agda} が行う。
<!--/-->

```agda
  inj : (s : S) (m : Mem s) (s' : S) (m' : Mem s')
      → (fn s m) .fst ≡ (fn s' m') .fst → s .fst ≡ s' .fst
  inj s m s' m' e = recPath (λ t → recPath (λ t' → go t t') (rep s' m')) (rep s m)
    where
    go : (t : Σ[ n ∶ ℕ ] Σ[ g ∶ Ix α n ] (s .fst ≡ (envS α g) .fst))
```

<!--en-->
The type of `go`{.Agda} takes two representatives. A representative of `s`{.Agda} consists of a length, an environment and an equation `es`{.Agda} identifying `s`{.Agda} with the graph of the environment, and `es'`{.Agda} does the same for `s'`{.Agda}. The proof is a chain of equations that starts with `es`{.Agda}.
<!--zh-->
`go`{.Agda} 的类型接受两个代表。`s`{.Agda} 的代表由长度、环境以及把 `s`{.Agda} 同该环境的图等同的等式 `es`{.Agda} 组成，`s'`{.Agda} 的代表以 `es'`{.Agda} 起同样的作用。证明是从 `es`{.Agda} 出发的一串等式。
<!--ja-->
`go`{.Agda} の型は二つの代表を受け取る。`s`{.Agda} の代表は、長さ、環境、そして `s`{.Agda} をその環境のグラフと同一視する等式 `es`{.Agda} からなり、`s'`{.Agda} については `es'`{.Agda} が同じ役割をもつ。証明は `es`{.Agda} から始まる等式の連鎖である。
<!--/-->

```agda
         (t' : Σ[ n ∶ ℕ ] Σ[ g ∶ Ix α n ] (s' .fst ≡ (envS α g) .fst))
       → s .fst ≡ s' .fst
    go (n , g , es) (n' , g' , es') =
        es
```

<!--en-->
The equations `fn-code`{.Agda} turn the equality of the two values of `fn`{.Agda} into an equality of the two codes. Then `code-inj`{.Agda} gives equality of the graphs of the environments, and the second representation equation `es'`{.Agda} closes the chain, so `s .fst ≡ s' .fst`{.Agda}.
<!--zh-->
等式 `fn-code`{.Agda} 把两个 `fn`{.Agda} 取值的相等转为两个码的相等。`code-inj`{.Agda} 随即给出相应环境的图相等，再由第二个表示等式 `es'`{.Agda} 收尾，得到 `s .fst ≡ s' .fst`{.Agda}。
<!--ja-->
等式 `fn-code`{.Agda} により、二つの `fn`{.Agda} の値の等しさは二つの符号の等しさに変わる。次に `code-inj`{.Agda} が対応する環境のグラフの等しさを与え、二つ目の表示の等式 `es'`{.Agda} で連鎖が閉じて、`s .fst ≡ s' .fst`{.Agda} が得られる。
<!--/-->

```agda
      ∙ code-inj n g n' g'
          (sym (cong (λ p → p .fst) (fn-code s m n g es)) ∙ e ∙ cong (λ p → p .fst) (fn-code s' m' n' g' es'))
      ∙ sym es'
```

<!--en-->
The definable map `D`{.Agda} and the injectivity proof `inj`{.Agda} give, through `Inj.injL`{.Agda}, an internal coded injection of `seqL α`{.Agda} into `α`{.Agda}. The type `InjL`{.Agda} is a sheaf existential of a coded injection, so no particular graph is selected, and the construction places the graph it builds back under the sheaf existential.
<!--zh-->
可定义映射 `D`{.Agda} 与单射性证明 `inj`{.Agda} 经 `Inj.injL`{.Agda} 给出从 `seqL α`{.Agda} 到 `α`{.Agda} 的内部编码单射。类型 `InjL`{.Agda} 是编码单射的层化存在量化，所以没有选定具体的图，构造把它所造的图放回层化存在量化之中。
<!--ja-->
定義可能な写像 `D`{.Agda} と単射性の証明 `inj`{.Agda} から、`Inj.injL`{.Agda} を通して `seqL α`{.Agda} から `α`{.Agda} への内部の符号化された単射が得られる。型 `InjL`{.Agda} は符号化された単射の層化存在量化なので、特定のグラフは選ばれず、構成は作ったグラフを層化存在量化の下へ戻す。
<!--/-->

```agda
  injL : InjL (seqL α) α
  injL = Inj.injL D inj
```

</div>
</details>


<!--en-->
## Finite sequences inject into an infinite ordinal

The module `Code`{.Agda} assumed that an internal coded injection of `prodL α`{.Agda} into `α`{.Agda} is given. The theorem below removes this assumption. For an infinite ordinal `α`{.Agda} it constructs such an injection, as a sheaf existential, and applies `Code.injL`{.Agda} to the graph it provides. The single-valuedness, exact domain, injectivity and range of that graph are exactly the four clauses of the module, and the result is an internal coded injection of `seqL α`{.Agda} into `α`{.Agda}.
<!--zh-->
## 有限序列单射到无穷序数

模块 `Code`{.Agda} 假设已经给定 `prodL α`{.Agda} 到 `α`{.Agda} 的内部编码单射。下面的定理去掉这条假设：对无穷序数 `α`{.Agda}，它在层化存在量化之下构造这样一条单射，并把 `Code.injL`{.Agda} 应用于它所提供的图。该图的单值性、准确的定义域、单射性与值域恰是模块的四条子句，结果是从 `seqL α`{.Agda} 到 `α`{.Agda} 的内部编码单射。
<!--ja-->
## 有限列を無限順序数へ単射する

モジュール `Code`{.Agda} は、`prodL α`{.Agda} から `α`{.Agda} への内部の符号化された単射が与えられていると仮定した。次の定理はこの仮定を取り除く。無限順序数 `α`{.Agda} に対し、層化存在量化の下でそのような単射を構成し、それが与えるグラフに `Code.injL`{.Agda} を適用する。そのグラフの一価性、正確な定義域、単射性、値域は、モジュールの四つの条件にちょうど当たり、結果は `seqL α`{.Agda} から `α`{.Agda} への内部の符号化された単射である。
<!--/-->

<!--en-->
**Theorem** (`seq-count`{.Agda}) For every ordinal `α`{.Agda} that is not a member of `ω`{.Agda}, the set `seqL α`{.Agda} has an internal coded injection into `α`{.Agda}.
<!--zh-->
**定理** (`seq-count`{.Agda}) 对每个不属于 `ω`{.Agda} 的序数 `α`{.Agda}，集合 `seqL α`{.Agda} 有到 `α`{.Agda} 的内部编码单射。
<!--ja-->
**定理** (`seq-count`{.Agda}) `ω`{.Agda} の要素でない任意の順序数 `α`{.Agda} に対し、集合 `seqL α`{.Agda} から `α`{.Agda} への内部の符号化された単射が存在する。
<!--/-->

```agda
seq-count :
    (α : S) → IsOrd (α .fst) → (α .fst ∈ᵗ ω → ⊥₀)
  → InjL (seqL α) α
```

<!--en-->
**Proof** The injection `pairing`{.Agda} of `prodL α`{.Agda} into `α`{.Agda} is a sheaf existential of a coded injection, and so is the goal. Thus `bind♯`{.Agda} opens `pairing`{.Agda} to a graph and its four properties, and `Code.injL`{.Agda} takes them as the data of the module.
<!--zh-->
**证明** `prodL α`{.Agda} 到 `α`{.Agda} 的单射 `pairing`{.Agda} 是编码单射的层化存在量化，目标同样如此。因此 `bind♯`{.Agda} 把 `pairing`{.Agda} 打开成一个图及其四条性质，`Code.injL`{.Agda} 把它们当作模块的数据。
<!--ja-->
**証明** `prodL α`{.Agda} から `α`{.Agda} への単射 `pairing`{.Agda} は符号化された単射の層化存在量化であり、目標も同じである。したがって `bind♯`{.Agda} が `pairing`{.Agda} をグラフとその四つの性質へ開き、`Code.injL`{.Agda} がそれらをモジュールのデータとして受け取る。
<!--/-->

```agda
seq-count α oα α∉ω = bind♯ pairing
  (λ t → Code.injL α oα α∉ω (t .fst) (t .snd .fst) (t .snd .snd .fst)
           (t .snd .snd .snd .fst) (t .snd .snd .snd .snd))
```

<!--en-->
To build the pairing injection, we use a cardinal representative `μ`{.Agda} of `α`{.Agda} from `cardOf α oα`{.Agda}. It exists only under a sheaf existential, but `InjL (prodL α) α`{.Agda} is again a sheaf existential, so `bind♯`{.Agda} lets us build the injection for an arbitrary representative and choose none.
<!--zh-->
为构造配对单射，我们使用 `cardOf α oα`{.Agda} 给出的 `α`{.Agda} 的基数代表 `μ`{.Agda}。它只在层化存在量化之下存在，但 `InjL (prodL α) α`{.Agda} 同样是层化存在量化，所以 `bind♯`{.Agda} 使我们可以对任意代表构造这条单射，而无须选定其中之一。
<!--ja-->
対の単射を作るため、`cardOf α oα`{.Agda} が与える `α`{.Agda} の基数代表 `μ`{.Agda} を使う。それは層化存在量化の下でだけ存在するが、`InjL (prodL α) α`{.Agda} もまた層化存在量化なので、`bind♯`{.Agda} により、どの代表も選ばずに任意の代表について単射を構成できる。
<!--/-->

```agda
  where
  pairing : InjL (prodL α) α
  pairing = bind♯ (cardOf α oα) build
    where
    build : Σ[ μ ∶ S ]
```

<!--en-->
The representative `μ`{.Agda} is an ordinal and an internal cardinal, every member of `μ`{.Agda} is a member of `α`{.Agda}, and there are internal coded injections in both directions between `α`{.Agda} and `μ`{.Agda}. The construction uses the cardinal property and the two injections `α↪μ`{.Agda} and `μ↪α`{.Agda}, and does not use the inclusion.
<!--zh-->
代表 `μ`{.Agda} 是序数，也是内部基数；`μ`{.Agda} 的每个成员都是 `α`{.Agda} 的成员；并且 `α`{.Agda} 与 `μ`{.Agda} 之间各有一条内部编码单射。构造使用基数性质与两条单射 `α↪μ`{.Agda} 和 `μ↪α`{.Agda}，不使用这条包含。
<!--ja-->
代表 `μ`{.Agda} は順序数であり内部の基数であり、`μ`{.Agda} のすべての要素は `α`{.Agda} の要素であり、`α`{.Agda} と `μ`{.Agda} の間には両方向の内部の符号化された単射がある。構成は基数であることと二つの単射 `α↪μ`{.Agda}、`μ↪α`{.Agda} を使い、包含は使わない。
<!--/-->

```agda
              ( IsOrd (μ .fst) × IsCardinalL μ
              × ((z : V♯) → z ∈ᵗ μ .fst → z ∈ᵗ α .fst)
              × InjL α μ × InjL μ α )
          → InjL (prodL α) α
    build (μ , oμ , cardμ , _ , α↪μ , μ↪α) =
```

<!--en-->
The pairing is the composite of three injections: the product `prodL α`{.Agda} goes to `prodL μ`{.Agda} by applying `α↪μ`{.Agda} to both coordinates (`prod-inj`{.Agda}), then to `μ`{.Agda} by the square law for the infinite cardinal `μ`{.Agda} (`pair-law`{.Agda}), and then to `α`{.Agda} by `μ↪α`{.Agda}. The composition is `injl-trans`{.Agda}. The square law is applied at the cardinal representative, not directly at an arbitrary infinite ordinal.
<!--zh-->
配对单射是三条单射的复合：乘积 `prodL α`{.Agda} 先对两个坐标应用 `α↪μ`{.Agda} 得到 `prodL μ`{.Agda} (`prod-inj`{.Agda})，再由无穷基数 `μ`{.Agda} 的平方律得到 `μ`{.Agda} (`pair-law`{.Agda})，最后由 `μ↪α`{.Agda} 回到 `α`{.Agda}。复合由 `injl-trans`{.Agda} 完成。平方律施用于基数代表，而不是直接施用于任意无穷序数。
<!--ja-->
対の単射は三つの単射の合成である。積 `prodL α`{.Agda} は、`α↪μ`{.Agda} を両座標に適用して `prodL μ`{.Agda} へ (`prod-inj`{.Agda})、無限基数 `μ`{.Agda} に対する平方律で `μ`{.Agda} へ (`pair-law`{.Agda})、そして `μ↪α`{.Agda} で `α`{.Agda} へ進む。合成は `injl-trans`{.Agda} である。平方律は任意の無限順序数に直接ではなく、基数代表に適用される。
<!--/-->

```agda
      injl-trans (prodL α) (prodL μ) α (prod-inj α μ α↪μ)
        (injl-trans (prodL μ) μ α
          (pair-law μ oμ cardμ μ∉ω)
          μ↪α)
      where
```

<!--en-->
The square law needs `μ`{.Agda} to be infinite, that is, not a member of `ω`{.Agda}. If `μ`{.Agda} were a member of `ω`{.Agda}, it would be a finite ordinal, and the internal injection `α↪μ`{.Agda} would inject the infinite ordinal `α`{.Agda} into it. The lemma `no-fin`{.Agda} excludes this, using that `α`{.Agda} and `μ`{.Agda} are ordinals and that `α`{.Agda} is not in `ω`{.Agda}.
<!--zh-->
平方律要求 `μ`{.Agda} 无穷，即 `μ`{.Agda} 不属于 `ω`{.Agda}。若 `μ`{.Agda} 属于 `ω`{.Agda}，它就是有穷序数，而内部单射 `α↪μ`{.Agda} 会把无穷序数 `α`{.Agda} 单射到其中。引理 `no-fin`{.Agda} 利用 `α`{.Agda} 与 `μ`{.Agda} 是序数、且 `α`{.Agda} 不属于 `ω`{.Agda}，排除了这种情形。
<!--ja-->
平方律は `μ`{.Agda} が無限であること、すなわち `ω`{.Agda} の要素でないことを要求する。もし `μ`{.Agda} が `ω`{.Agda} の要素なら有限順序数であり、内部単射 `α↪μ`{.Agda} は無限順序数 `α`{.Agda} をその中へ単射することになる。補題 `no-fin`{.Agda} は、`α`{.Agda} と `μ`{.Agda} が順序数で `α`{.Agda} が `ω`{.Agda} に属さないことを用いて、これを排除する。
<!--/-->

```agda
      μ∉ω : μ .fst ∈ᵗ ω → ⊥₀
      μ∉ω h = no-fin α μ oα α∉ω oμ h α↪μ
```
