```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Recovering formulas from codes
<!--zh-->
# 从码恢复公式
<!--ja-->
# コードから論理式を復元する
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter proves that a key of a given arity, taken from a well-shaped set closed under subcodes, is the key of a formula over the chosen alphabet of constants. The formula is recovered by induction on the rank of the code, and the conclusion is stated with the sheaf existential. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章证明：取自对子码封闭的良构集合、具有给定元数的键，是某条以所选字母表为常元的公式的键。公式的恢复沿码的秩作归纳，结论用层化存在量化陈述。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は、部分符号について閉じた整形式の集合から取った、与えられたアリティの鍵が、選ばれた定数のアルファベット上の論理式の鍵であることを証明する。論理式は符号の階数に関する帰納法で復元され、結論は層化存在量化で述べられる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Coding.FormulaRecovery {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; ∥_∥♯[_]; squash♯; isNull; null∥∥♯; ∣_∣♯; map♯; bind♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; ∈-induction )
open import V.Constructions {ℓ} Ω♯r using ( #_; sucV )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; module VCode )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; _⊨_ )
open import L.Rank {ℓ} Ω♯r using ( rank )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( numeralL; numeralL-fst )
open import L.Coding.Model {ℓ} Ω♯r using ( prʟ; prʟ-fst )
open import L.Coding.Closure {ℓ} Ω♯r using ( closedAt )
open import L.Coding.Descent {ℓ} Ω♯r using ( payload≺; leftPart; rightPart )
open import L.Coding.CodeShape {ℓ} Ω♯r
  using ( shapedAt; isTmAt-decode; Onto; BinWit; UnWit; bothTm; zeroPay
        ; module Peel )
```

<!--en-->
## What recovery asks for

A recursion over codes is handed a set of keys. The set is closed under subcodes, so that the keys of the immediate parts of any member are members, and it is well shaped, so that every member has one of the ten constructor shapes. Nothing yet says that such a member is the key of a formula. A member could in principle be a key whose payload is junk, and the shape predicate only ever looked one layer deep. This chapter shows that closedness and shapedness together rule that out. Every member is the key of a formula over the chosen alphabet of constants, and the formula is recovered by descending through the parts, one constructor at a time.

Because the formula cannot be chosen from the key, the conclusion is stated under the sheaf existential: a formula merely exists. Formulas are read through their keys in the model `L`, with membership of the hierarchy written `_∈ᵗ_`{.Agda}.
<!--zh-->
## 恢复要求什么

对码的递归被交给一个键的集合。集合对子码封闭，所以任何成员的直接部分的键也是成员；集合又是良构的，所以每个成员都具有十种构造子形状之一。到这里还没有任何东西说明这样的成员是某个公式的键。原则上，成员可能是载荷为杂项的键，而形状谓词只看过一重的深度。本章表明，封闭性与良构性合在一起就排除了这种情形。每个成员都是所选常元字母表上某个公式的键，公式通过逐个构造子地下降到各部分而恢复。

因为公式不能从键中选出，结论用层化存在量化陈述：公式仅仅存在。公式通过它们在模型 `L` 中的键来读取，[层级]{.term-ref #hierarchy}中的成员关系写作 `_∈ᵗ_`{.Agda}。
<!--ja-->
## 復元が求めるもの

符号についての再帰には、鍵の集合が渡される。その集合は部分符号について閉じていて、どの要素についてもその直接の部分の鍵が要素になり、また整形式であって、どの要素も十種類の構成子の形のどれかをもつ。しかし、そのような要素が論理式の鍵であることは、まだ何も述べられていない。原理的には、ペイロードが無意味な鍵が要素になりうるし、形の述語は一段の深さしか見なかった。本章は、閉性と整形式性が合わさればそれが排除されることを示す。どの要素も、選ばれた定数のアルファベット上のある論理式の鍵であり、論理式は部分へ構成子ごとに下降して復元される。

論理式は鍵から選べないので、結論は層化存在量化で述べる。論理式は単に存在する。論理式は、モデル `L` での鍵を通して読まれ、階層の帰属関係を `_∈ᵗ_`{.Agda} と書く。
<!--/-->

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The elements of `L` form the carrier `S`{.Agda}, with membership `_∈ˢ_`{.Agda}. The satisfaction `_⊨_`{.Agda} evaluates a formula at an environment of such elements, and the hypotheses of the recovery theorem are satisfactions of this kind.
<!--zh-->
`L` 的元素构成载体 `S`{.Agda}，其成员关系为 `_∈ˢ_`{.Agda}。满足关系 `_⊨_`{.Agda} 在由这类元素组成的环境中对公式求值，恢复定理的假设就是这种满足关系。
<!--ja-->
`L` の要素は台 `S`{.Agda} をなし、帰属関係 `_∈ˢ_`{.Agda} をもつ。充足関係 `_⊨_`{.Agda} はそのような要素の環境で論理式を評価し、復元定理の仮定はこの種の充足関係である。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
```

<!--en-->
## Keys and coded formulas

The key of arity `n`{.Agda} of a set `x`{.Agda} of `L` pairs the model numeral of `n`{.Agda} with `x`{.Agda}. Keys are the objects that the closed and shaped set contains, while codes are the objects that formulas have.

**Construction** (`keyOf`{.Agda}) The key `keyOf n x`{.Agda} is the pair of `numeralL n`{.Agda} and `x`{.Agda} in `L`.
<!--zh-->
## 键与码化公式

`L` 的集合 `x`{.Agda} 的元数为 `n`{.Agda} 的键，把 `n`{.Agda} 的模型数码与 `x`{.Agda} 配成对。键是封闭且良构的集合所包含的对象，码则是公式所具有的对象。

**构造** (`keyOf`{.Agda}) 键 `keyOf n x`{.Agda} 是 `L` 中 `numeralL n`{.Agda} 与 `x`{.Agda} 的有序对。
<!--ja-->
## 鍵と符号化された論理式

`L` の集合 `x`{.Agda} のアリティ `n`{.Agda} の鍵は、`n`{.Agda} のモデルでの数項と `x`{.Agda} の対である。鍵は閉じていて整形式の集合が含む対象であり、符号は論理式がもつ対象である。

**構成** (`keyOf`{.Agda}) 鍵 `keyOf n x`{.Agda} は、`L` における `numeralL n`{.Agda} と `x`{.Agda} の順序対である。
<!--/-->

```agda
keyOf : ℕ → S → S
keyOf n x = prʟ (numeralL n) x
```

<!--en-->
**Lemma** (`keyOf-fst`{.Agda}) The underlying set of the key is `pr (# n) (x .fst)`{.Agda}. The pair `prʟ`{.Agda} of the model projects to the pair `pr`{.Agda} of the hierarchy by `prʟ-fst`{.Agda}, and `numeralL-fst`{.Agda} identifies the first component with the ambient numeral.
<!--zh-->
**引理** (`keyOf-fst`{.Agda}) 键的[底层]{.gloss}集合是 `pr (# n) (x .fst)`{.Agda}。模型的有序对 `prʟ`{.Agda} 经 `prʟ-fst`{.Agda} 投影为[层级]{.term-ref #hierarchy}的有序对 `pr`{.Agda}，而 `numeralL-fst`{.Agda} 把第一分量等同于周遭数码。
<!--ja-->
**補題** (`keyOf-fst`{.Agda}) 鍵の基礎となる集合は `pr (# n) (x .fst)`{.Agda} である。モデルの順序対 `prʟ`{.Agda} は `prʟ-fst`{.Agda} により階層の順序対 `pr`{.Agda} に射影され、`numeralL-fst`{.Agda} が第一成分を周囲の数項と同一視する。
<!--/-->

```agda
keyOf-fst : (n : ℕ) (x : S) → (keyOf n x) .fst ≡ pr (# n) (x .fst)
keyOf-fst n x = prʟ-fst (numeralL n) x ∙ cong₂ pr (numeralL-fst n) refl
```

<!--en-->
**Definition** (`Coded`{.Agda}) For an alphabet, that is, a type `K`{.Agda} of constants with a map `f`{.Agda} into the hierarchy, a set `x`{.Agda} is coded at arity `n`{.Agda} when it merely is the code of a formula over `K`{.Agda} in `n`{.Agda} variables. The code of a formula `φ`{.Agda} is `VCode.⌜ mapFo f φ ⌝`{.Agda}, the constants being sent into the hierarchy by `f`{.Agda}. The existence is a sheaf existential, so no formula is selected.
<!--zh-->
**定义** (`Coded`{.Agda}) 对一个字母表，即带有到[层级]{.term-ref #hierarchy}的映射 `f`{.Agda} 的常元类型 `K`{.Agda}，集合 `x`{.Agda} 在元数 `n`{.Agda} 处是码化的，当且仅当它仅仅是 `K`{.Agda} 上含 `n`{.Agda} 个变元的某个公式的码。公式 `φ`{.Agda} 的码是 `VCode.⌜ mapFo f φ ⌝`{.Agda}，其中常元由 `f`{.Agda} 送入[层级]{.term-ref #hierarchy}。这里的存在是层化存在量化，所以并不选出某个公式。
<!--ja-->
**定義** (`Coded`{.Agda}) アルファベット、すなわち階層への写像 `f`{.Agda} をもつ定数の型 `K`{.Agda} について、集合 `x`{.Agda} がアリティ `n`{.Agda} で符号化されているとは、それが `n`{.Agda} 個の変数をもつ `K`{.Agda} 上の論理式の符号に単になっていることをいう。論理式 `φ`{.Agda} の符号は `VCode.⌜ mapFo f φ ⌝`{.Agda} で、定数は `f`{.Agda} によって階層へ送られる。この存在は層化存在量化なので、論理式は選ばれない。
<!--/-->

```agda
Coded : {K : Type ℓ} (f : K → V♯) → ℕ → S → Type (ℓ-suc ℓ)
Coded {K} f n x = ∥ Σ[ φ ∶ Formula K n ] (VCode.⌜ mapFo f φ ⌝ ≡ x .fst) ∥♯[ ℓ ]
```

<!--en-->
## The recovery theorem

The theorem is stated in a module whose parameters are the hypotheses. The alphabet is `K`{.Agda} with its map `f`{.Agda}. The environment `γ`{.Agda} has the set of keys at position `C`{.Agda} and the carrier of constants at position `A`{.Agda}. The hypothesis `onto`{.Agda} says that every member of the carrier is the image of a constant, `hcl`{.Agda} says that the set is closed, and `hsh`{.Agda} says that it is shaped over the carrier. The conclusion is that every key of the set is the key of a coded set: if `keyOf n x`{.Agda} belongs to the set, then `x`{.Agda} is coded at arity `n`{.Agda}.
<!--zh-->
## 恢复定理

定理在一个模块中陈述，模块的参数就是假设。字母表是带映射 `f`{.Agda} 的 `K`{.Agda}。环境 `γ`{.Agda} 在位置 `C`{.Agda} 处有键的集合，在位置 `A`{.Agda} 处有常元的载体。假设 `onto`{.Agda} 说载体的每个成员都是某个常元的像，`hcl`{.Agda} 说集合是封闭的，`hsh`{.Agda} 说它在载体上是良构的。结论是：若 `keyOf n x`{.Agda} 属于该集合，则 `x`{.Agda} 在元数 `n`{.Agda} 处是码化的。
<!--ja-->
## 復元定理

定理は、パラメータが仮定であるモジュールの中で述べる。アルファベットは写像 `f`{.Agda} をもつ `K`{.Agda} である。環境 `γ`{.Agda} は、位置 `C`{.Agda} に鍵の集合を、位置 `A`{.Agda} に定数の台をもつ。仮定 `onto`{.Agda} は台のすべての成員が定数の像であることを、`hcl`{.Agda} は集合が閉じていることを、`hsh`{.Agda} は台の上で整形式であることを述べる。結論は、`keyOf n x`{.Agda} が集合に属するなら `x`{.Agda} がアリティ `n`{.Agda} で符号化されている、ということである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Decode {K : Type ℓ} (f : K → V♯)
              {m : ℕ} (C A : Fin m) (γ : Vec S m) (onto : Onto f A γ)
              (hcl : ⟨ γ ⊨ closedAt C ⟩♯) (hsh : ⟨ γ ⊨ shapedAt C A ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Opening `Peel`{.Agda} at these hypotheses brings in the peeled witnesses and `peel`{.Agda}, which turn a member into its parts with the memberships of its subkeys.
<!--zh-->
在这些假设下打开 `Peel`{.Agda}，就引入剥离后的见证与 `peel`{.Agda}，它们把成员化为它的各部分，并带着其子键的成员关系。
<!--ja-->
これらの仮定のもとで `Peel`{.Agda} を開くと、剥がした後の証人と `peel`{.Agda} が使えるようになる。これらは要素を、その部分と部分鍵の所属に分ける。
<!--/-->

```agda
  open Peel C A γ hcl hsh
```

<!--en-->
**Definition** (`Wf`{.Agda}) A set `x`{.Agda} is well formed at arity `n`{.Agda} when its key `keyOf n x`{.Agda} belongs to the set at `C`{.Agda}. Recovery proves that well formed sets are coded.
<!--zh-->
**定义** (`Wf`{.Agda}) 集合 `x`{.Agda} 在元数 `n`{.Agda} 处是合式的，当且仅当它的键 `keyOf n x`{.Agda} 属于位置 `C`{.Agda} 处的集合。恢复要证明合式的集合都是码化的。
<!--ja-->
**定義** (`Wf`{.Agda}) 集合 `x`{.Agda} がアリティ `n`{.Agda} で適格であるとは、その鍵 `keyOf n x`{.Agda} が位置 `C`{.Agda} の集合に属することをいう。復元は、適格な集合が符号化されていることを証明する。
<!--/-->

```agda
  Wf : ℕ → S → Type (ℓ-suc ℓ)
  Wf n x = ⟨ keyOf n x ∈ˢ lookup C γ ⟩♯
```

<!--en-->
The proof is by induction along membership on the rank of the code. The parts of a code have smaller rank, which is the measure that justifies the recursion. The induction principle `∈-induction`{.Agda} needs a predicate valued in null propositions, so we state the claim for all codes of a given rank `r`{.Agda}. It says that every arity `j`{.Agda} and set `z`{.Agda} of rank `r`{.Agda} that are well formed at `j`{.Agda} are coded at `j`{.Agda}.
<!--zh-->
证明沿成员关系对码的秩作归纳。码的各部分有更小的秩，这就是使递归合理的度量。归纳原理 `∈-induction`{.Agda} 需要取值于零化命题的谓词，所以我们对给定秩 `r`{.Agda} 的所有码陈述断言。它说：对每个元数 `j`{.Agda} 和每个秩为 `r`{.Agda}、在 `j`{.Agda} 处合式的集合 `z`{.Agda}，`z`{.Agda} 在 `j`{.Agda} 处是码化的。
<!--ja-->
証明は、符号の階数に関する帰属関係に沿った帰納法による。符号の部分はより小さい階数をもち、これが再帰を正当化する尺度である。帰納法の原理 `∈-induction`{.Agda} は零化命題に値をとる述語を要するので、与えられた階数 `r`{.Agda} のすべての符号について主張を述べる。それは、階数が `r`{.Agda} で `j`{.Agda} で適格なすべての集合 `z`{.Agda} が、すべてのアリティ `j`{.Agda} で符号化されている、という主張である。
<!--/-->

```agda
  private
    P : V♯ → Type (ℓ-suc ℓ)
    P r = (j : ℕ) (z : S) → rank (z .fst) ≡ r → Wf j z → Coded f j z
```

<!--en-->
The claim is a proposition, because its conclusion is a sheaf existential and so a proposition, and the function type into a proposition is again one. We package it with this proof as an element of `hProp`.
<!--zh-->
这个断言是命题，因为它的结论是层化存在量化，从而是命题，而以命题为陪域的函数类型仍是命题。我们把它连同这个证明打包为 `hProp` 的元素。
<!--ja-->
この主張は命題である。結論が層化存在量化であり命題なので、命題への関数型もまた命題だからである。これをその証明とともに `hProp` の要素としてまとめる。
<!--/-->

```agda
    Z : V♯ → hProp (ℓ-suc ℓ)
    Z r = P r , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → squash♯
```

<!--en-->
It is also null. Given an irrefutable proposition `Q`{.Agda} and a family of proofs of the claim over it, the conclusion at each argument is a null sheaf existential, and `null∥∥♯`{.Agda} glues the family.
<!--zh-->
它还是零化命题。给定不可反驳命题 `Q`{.Agda} 和它上面这个断言的证明族，每个论元处的结论是零化的层化存在量化，`null∥∥♯`{.Agda} 把这族粘合起来。
<!--ja-->
これは零化命題でもある。反論不能な命題 `Q`{.Agda} とその上の主張の証明の族が与えられると、各引数での結論は零化的な層化存在量化であり、`null∥∥♯`{.Agda} がその族を貼り合わせる。
<!--/-->

```agda
    nullZ : (r : V♯) → isNull ℓ (Z r)
    nullZ r Q d g j z q w = null∥∥♯ _ Q d (λ p → g p j z q w)
```

<!--en-->
**Theorem** (`recover`{.Agda}) Every set that is well formed at arity `n`{.Agda} is coded at arity `n`{.Agda}.
<!--zh-->
**定理** (`recover`{.Agda}) 每个在元数 `n`{.Agda} 处合式的集合，在元数 `n`{.Agda} 处都是码化的。
<!--ja-->
**定理** (`recover`{.Agda}) アリティ `n`{.Agda} で適格な集合はすべて、アリティ `n`{.Agda} で符号化されている。
<!--/-->

```agda
  recover : (n : ℕ) (x : S) → Wf n x → Coded f n x
```

<!--en-->
**Proof** Apply `∈-induction`{.Agda} to the rank of `x`{.Agda}, starting from the trivial equation of the rank with itself. It remains to prove the induction step `go`{.Agda}.
<!--zh-->
**证明** 对 `x`{.Agda} 的秩应用 `∈-induction`{.Agda}，起点是秩与自身的平凡等式。剩下要证明归纳步 `go`{.Agda}。
<!--ja-->
**証明** `x`{.Agda} の階数に `∈-induction`{.Agda} を適用する。出発点は階数とそれ自身の自明な等式である。残るのは帰納の段 `go`{.Agda} の証明である。
<!--/-->

```agda
  recover n x = ∈-induction Z nullZ go (rank (x .fst)) n x refl
    where
```

<!--en-->
The step takes a rank `r`{.Agda} and the induction hypothesis `IH`{.Agda} for every smaller rank. It also takes the arity `j`{.Agda}, the set `z`{.Agda}, the equation `qr`{.Agda} between the rank of `z`{.Agda} and `r`{.Agda}, and the well-formedness `wz`{.Agda}.
<!--zh-->
这一步接收秩 `r`{.Agda} 和对每个更小的秩的归纳假设 `IH`{.Agda}。它还接收元数 `j`{.Agda}、集合 `z`{.Agda}、`z`{.Agda} 的秩与 `r`{.Agda} 之间的等式 `qr`{.Agda}，以及合式性 `wz`{.Agda}。
<!--ja-->
この段は階数 `r`{.Agda} と、より小さいすべての階数についての帰納法の仮定 `IH`{.Agda} を取る。さらにアリティ `j`{.Agda}、集合 `z`{.Agda}、`z`{.Agda} の階数と `r`{.Agda} の間の等式 `qr`{.Agda}、適格性 `wz`{.Agda} を取る。
<!--/-->

```agda
    go : (r : V♯) → ((y : V♯) → y ∈ᵗ r → P y) → P r
    go r IH j z qr wz = bind♯ (peel (keyOf j z) wz) fill
      where
```

<!--en-->
The well-formedness says that the key of `z`{.Agda} belongs to the set, so `peel`{.Agda} merely produces a peeled witness for the key. The goal is a sheaf existential, so `bind♯`{.Agda} opens the witness, and `fill`{.Agda} below builds the formula from it in each of the ten cases. The name `D`{.Agda} abbreviates the underlying set of the set of keys.
<!--zh-->
合式性说 `z`{.Agda} 的键属于该集合，所以 `peel`{.Agda} 仅仅产生这个键的剥离见证。目标是层化存在量化，所以 `bind♯`{.Agda} 打开见证，下面的 `fill`{.Agda} 在十种情形中分别由它构造公式。名字 `D`{.Agda} 缩写键的集合的[底层]{.gloss}集合。
<!--ja-->
適格性は `z`{.Agda} の鍵が集合に属することを述べるので、`peel`{.Agda} はその鍵の剥がした後の証人を単に生成する。目標は層化存在量化なので、`bind♯`{.Agda} が証人を開き、下の `fill`{.Agda} が十の場合のそれぞれで、それから論理式を作る。名前 `D`{.Agda} は、鍵の集合の基礎となる集合の略記である。
<!--/-->

```agda
      D : V♯
      D = (lookup C γ) .fst
```

<!--en-->
**Construction** (`rec`{.Agda}) The recursive call is on a set `u`{.Agda} whose rank is below the rank of `z`{.Agda}, well formed at some arity `i`{.Agda}. The rank of `z`{.Agda} is `r`{.Agda} by `qr`{.Agda}, so the induction hypothesis applies to the rank of `u`{.Agda}.
<!--zh-->
**构造** (`rec`{.Agda}) 递归调用针对秩低于 `z`{.Agda} 的秩、在某个元数 `i`{.Agda} 处合式的集合 `u`{.Agda}。由 `qr`{.Agda}，`z`{.Agda} 的秩是 `r`{.Agda}，所以归纳假设适用于 `u`{.Agda} 的秩。
<!--ja-->
**構成** (`rec`{.Agda}) 再帰呼び出しは、階数が `z`{.Agda} の階数より小さく、あるアリティ `i`{.Agda} で適格な集合 `u`{.Agda} に対して行う。`qr`{.Agda} により `z`{.Agda} の階数は `r`{.Agda} なので、帰納法の仮定が `u`{.Agda} の階数に適用できる。
<!--/-->

```agda
      rec : (i : ℕ) (u : S) → rank (u .fst) ∈ᵗ rank (z .fst)
          → Wf i u → Coded f i u
      rec i u lt wu = IH (rank (u .fst))
        (subst (λ w → rank (u .fst) ∈ᵗ w) qr lt) i u refl wu
```

<!--en-->
## Reading the key equation

A peeled witness for the key of `z`{.Agda} carries an equation `(keyOf j z) .fst ≡ pr (N .fst) p`{.Agda} with the arity entry `N`{.Agda} and a payload `p`{.Agda}. Three small facts translate between this equation and the data the recursion uses.

**Lemma** (`split`{.Agda}) The equation gives the arity and the code separately: `# j`{.Agda} equals the underlying set of `N`{.Agda}, and the code of `z`{.Agda} equals the payload `p`{.Agda}. The proof is the injectivity `pr-inj`{.Agda} of the pair, applied to the equation after rewriting the key by `keyOf-fst`{.Agda}.
<!--zh-->
## 读取键的等式

键的剥离见证带着等式 `(keyOf j z) .fst ≡ pr (N .fst) p`{.Agda}，其中有元数项 `N`{.Agda} 与载荷 `p`{.Agda}。三个小事实在这条等式与递归所用的数据之间做转换。

**引理** (`split`{.Agda}) 这条等式分别给出元数与码：`# j`{.Agda} 等于 `N`{.Agda} 的[底层]{.gloss}集合，`z`{.Agda} 的码等于载荷 `p`{.Agda}。证明是有序对的单射性 `pr-inj`{.Agda}，作用于用 `keyOf-fst`{.Agda} 改写键之后的等式。
<!--ja-->
## 鍵の等式を読む

鍵 `z`{.Agda} の剥がした後の証人は、アリティの項目 `N`{.Agda} とペイロード `p`{.Agda} について等式 `(keyOf j z) .fst ≡ pr (N .fst) p`{.Agda} を運ぶ。三つの小さな事実が、この等式と再帰が使うデータの間を翻訳する。

**補題** (`split`{.Agda}) この等式からアリティと符号が別々に得られる。`# j`{.Agda} は `N`{.Agda} の基礎となる集合に等しく、`z`{.Agda} の符号はペイロード `p`{.Agda} に等しい。証明は、鍵を `keyOf-fst`{.Agda} で書き直した後の等式への、対の単射性 `pr-inj`{.Agda} の適用である。
<!--/-->

```agda
      split : (N : S) (p : V♯) → (keyOf j z) .fst ≡ pr (N .fst) p
            → (# j ≡ N .fst) × (z .fst ≡ p)
      split N p e = pr-inj (sym (keyOf-fst j z) ∙ e)
```

<!--en-->
**Lemma** (`inD`{.Agda}) If the arity entry `N`{.Agda} is the numeral `# i`{.Agda} and the pair `pr (N .fst) (u .fst)`{.Agda} belongs to `D`{.Agda}, then `u`{.Agda} is well formed at arity `i`{.Agda}. This is the membership of a subkey at the same arity, transported along the equation `keyOf-fst i u`{.Agda}.
<!--zh-->
**引理** (`inD`{.Agda}) 若元数项 `N`{.Agda} 是数码 `# i`{.Agda}，且有序对 `pr (N .fst) (u .fst)`{.Agda} 属于 `D`{.Agda}，则 `u`{.Agda} 在元数 `i`{.Agda} 处合式。这是同一元数下子键的成员关系，沿等式 `keyOf-fst i u`{.Agda} 传输。
<!--ja-->
**補題** (`inD`{.Agda}) アリティの項目 `N`{.Agda} が数項 `# i`{.Agda} であり、対 `pr (N .fst) (u .fst)`{.Agda} が `D`{.Agda} に属するなら、`u`{.Agda} はアリティ `i`{.Agda} で適格である。これは同じアリティでの部分鍵の所属を、等式 `keyOf-fst i u`{.Agda} に沿って輸送したものである。
<!--/-->

```agda
      inD : (i : ℕ) (N u : S) → # i ≡ N .fst → pr (N .fst) (u .fst) ∈ᵗ D
          → Wf i u
      inD i N u qN h = subst (λ w → w ∈ᵗ D)
        (cong₂ pr (sym qN) refl ∙ sym (keyOf-fst i u)) h
```

<!--en-->
**Lemma** (`inDSuc`{.Agda}) The same holds at the successor arity: if `# i`{.Agda} is the arity entry and the pair `pr (sucV (N .fst)) (u .fst)`{.Agda} belongs to `D`{.Agda}, then `u`{.Agda} is well formed at arity `suc i`{.Agda}. Here the numeral `# (suc i)`{.Agda} is `sucV (# i)`{.Agda} by definition.
<!--zh-->
**引理** (`inDSuc`{.Agda}) 在后继元数处同样成立：若 `# i`{.Agda} 是元数项，且有序对 `pr (sucV (N .fst)) (u .fst)`{.Agda} 属于 `D`{.Agda}，则 `u`{.Agda} 在元数 `suc i`{.Agda} 处合式。这里数码 `# (suc i)`{.Agda} 按定义就是 `sucV (# i)`{.Agda}。
<!--ja-->
**補題** (`inDSuc`{.Agda}) 後者のアリティでも同じことが成り立つ。`# i`{.Agda} がアリティの項目であり、対 `pr (sucV (N .fst)) (u .fst)`{.Agda} が `D`{.Agda} に属するなら、`u`{.Agda} はアリティ `suc i`{.Agda} で適格である。ここで数項 `# (suc i)`{.Agda} は定義により `sucV (# i)`{.Agda} である。
<!--/-->

```agda
      inDSuc : (i : ℕ) (N u : S) → # i ≡ N .fst
           → pr (sucV (N .fst)) (u .fst) ∈ᵗ D → Wf (suc i) u
      inDSuc i N u qN h = subst (λ w → w ∈ᵗ D)
        (cong₂ pr (cong sucV (sym qN)) refl ∙ sym (keyOf-fst (suc i) u)) h
```

<!--en-->
## The atoms

There are five kinds of case, and each is written once, generically in the constructor, as the shape frames were. The caller supplies the constructor `op`{.Agda}, the tag `k`{.Agda}, and an equation `qop`{.Agda} that the code of `op`{.Agda} applied to its parts is the tagged pair of their codes. For every constructor the equation is reflexivity, because the code is defined by the constructor. The first kind is the two atoms, tags 0 and 1, whose parts are terms and which need no recursion.

**Construction** (`atom`{.Agda}) For an atom `op`{.Agda}, a peeled binary witness with term codes `a`{.Agda} and `b`{.Agda} yields a coded set.
<!--zh-->
## 原子

情形有五类，每类都对构造子泛化地写一次，正如形状框架那样。调用者提供构造子 `op`{.Agda}、标签 `k`{.Agda}，以及等式 `qop`{.Agda}：`op`{.Agda} 作用于各部分的码，就是各部分的码的带标签对。对每个构造子，这条等式都是自反性，因为码本来就由构造子定义。第一类是两个原子，标签 0 与 1，它们的部分是词项，不需要递归。

**构造** (`atom`{.Agda}) 对原子 `op`{.Agda}，带词项码 `a`{.Agda} 与 `b`{.Agda} 的剥离二元见证给出一个码化的集合。
<!--ja-->
## 原子

場合は五種類あり、各種類は形の枠と同じく、構成子について一般に一度だけ書く。呼び出し側は構成子 `op`{.Agda}、タグ `k`{.Agda}、そして等式 `qop`{.Agda}、すなわち各部分に `op`{.Agda} を適用したものの符号がそれらの部分の符号のタグ付きの対であること、を与える。どの構成子でもこの等式は反射律である。符号が構成子によって定義されているからである。最初の種類は二つの原子、タグ 0 と 1 で、部分は項であり、再帰を要しない。

**構成** (`atom`{.Agda}) 原子 `op`{.Agda} について、項の符号 `a`{.Agda} と `b`{.Agda} をもつ剥がした後の二項の証人から、符号化された集合が得られる。
<!--/-->

```agda
      atom : (k : ℕ) (op : ∀ {i} → Term K i → Term K i → Formula K i)
           → (∀ {i} (t u : Term K i)
              → VCode.⌜ mapFo f (op t u) ⌝
                ≡ VCode.mkTag k (pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapTm f u ⌝ᵗ))
           → BinWit k (bothTm A) γ (keyOf j z) → Coded f j z
```

<!--en-->
**Proof** The witness gives the arity entry `N`{.Agda}, the parts `a`{.Agda} and `b`{.Agda}, the key equation `e`{.Agda}, and the term-code tests `ha`{.Agda} and `hb`{.Agda}. The function `isTmAt-decode`{.Agda}, applied to `ha`{.Agda}, merely yields a term `t`{.Agda} whose code is `a`{.Agda}, at the arity `j`{.Agda} by `sym qN`{.Agda}. The two nested `bind♯`{.Agda} and `map♯`{.Agda} keep the argument under the sheaf existential.
<!--zh-->
**证明** 见证给出元数项 `N`{.Agda}、各部分 `a`{.Agda} 与 `b`{.Agda}、键的等式 `e`{.Agda}，以及词项码检验 `ha`{.Agda} 与 `hb`{.Agda}。对 `ha`{.Agda} 应用 `isTmAt-decode`{.Agda}，得到仅仅存在的词项 `t`{.Agda}，它的码是 `a`{.Agda}，元数由 `sym qN`{.Agda} 为 `j`{.Agda}。嵌套的 `bind♯`{.Agda} 与 `map♯`{.Agda} 使论证保持在层化存在量化之下。
<!--ja-->
**証明** 証人はアリティの項目 `N`{.Agda}、部分 `a`{.Agda} と `b`{.Agda}、鍵の等式 `e`{.Agda}、項の符号の検査 `ha`{.Agda} と `hb`{.Agda} を与える。`ha`{.Agda} に `isTmAt-decode`{.Agda} を適用すると、符号が `a`{.Agda} である項 `t`{.Agda} が単に存在し、アリティは `sym qN`{.Agda} により `j`{.Agda} である。入れ子の `bind♯`{.Agda} と `map♯`{.Agda} が、議論を層化存在量化の下にとどめる。
<!--/-->

```agda
      atom k op qop (N , (a , (b , (e , (ha , hb))))) =
        bind♯
          (isTmAt-decode f (suc zero) (suc (suc zero)) (suc (suc (suc (suc A))))
            (b ∷ a ∷ N ∷ keyOf j z ∷ γ) j (sym qN) onto ha)
```

<!--en-->
With the second term `u`{.Agda}, decoded from `hb`{.Agda}, the coded formula is `op t u`{.Agda}. Its code is the tagged pair of the codes of `t`{.Agda} and `u`{.Agda} by `qop`{.Agda}, hence the tagged pair of `a`{.Agda} and `b`{.Agda}, which is the code of `z`{.Agda} by `qx`{.Agda}.
<!--zh-->
有了由 `hb`{.Agda} 解码得到的第二个词项 `u`{.Agda}，码化的公式就是 `op t u`{.Agda}。它的码由 `qop`{.Agda} 是 `t`{.Agda} 与 `u`{.Agda} 的码的带标签对，也就是 `a`{.Agda} 与 `b`{.Agda} 的带标签对，而这由 `qx`{.Agda} 是 `z`{.Agda} 的码。
<!--ja-->
`hb`{.Agda} から復号した第二の項 `u`{.Agda} とともに、符号化された論理式は `op t u`{.Agda} である。その符号は `qop`{.Agda} により `t`{.Agda} と `u`{.Agda} の符号のタグ付きの対、したがって `a`{.Agda} と `b`{.Agda} のタグ付きの対であり、これは `qx`{.Agda} により `z`{.Agda} の符号である。
<!--/-->

```agda
          (λ { (t , qt) → map♯
            (λ { (u , qu) → op t u
               , ( qop t u
                 ∙ cong (VCode.mkTag k) (cong₂ pr qt qu)
                 ∙ sym qx ) })
```

<!--en-->
The term `u`{.Agda} comes from `isTmAt-decode`{.Agda} applied to `hb`{.Agda}, in the same environment.
<!--zh-->
词项 `u`{.Agda} 来自在同一环境中对 `hb`{.Agda} 应用 `isTmAt-decode`{.Agda}。
<!--ja-->
項 `u`{.Agda} は、同じ環境で `hb`{.Agda} に `isTmAt-decode`{.Agda} を適用して得られる。
<!--/-->

```agda
            (isTmAt-decode f zero (suc (suc zero)) (suc (suc (suc (suc A))))
              (b ∷ a ∷ N ∷ keyOf j z ∷ γ) j (sym qN) onto hb) })
```

<!--en-->
The equations `qN`{.Agda} and `qx`{.Agda} come from `split`{.Agda} applied to the key equation `e`{.Agda}, with the payload `pr (# k) (pr a b)`{.Agda}.
<!--zh-->
等式 `qN`{.Agda} 与 `qx`{.Agda} 来自把 `split`{.Agda} 作用于键的等式 `e`{.Agda}，载荷取 `pr (# k) (pr a b)`{.Agda}。
<!--ja-->
等式 `qN`{.Agda} と `qx`{.Agda} は、鍵の等式 `e`{.Agda} に、ペイロード `pr (# k) (pr a b)`{.Agda} として `split`{.Agda} を適用して得られる。
<!--/-->

```agda
        where
        sp = split N (pr (# k) (pr (a .fst) (b .fst))) e
        qN = sp .fst
        qx = sp .snd
```

<!--en-->
## The binary connectives

The second kind is the three binary connectives, tags 2, 3 and 4, whose parts are formulas. Each part is recovered by recursion, since closedness puts its key in the set and its code has smaller rank.

**Construction** (`binSame`{.Agda}) For a binary connective `op`{.Agda}, a peeled witness of the form `BinSame`{.Agda} yields a coded set.
<!--zh-->
## 二元联结词

第二类是三个二元联结词，标签 2、3、4，它们的部分是公式。每个部分都通过递归恢复，因为封闭性把它的键放进了集合，而它的码有更小的秩。

**构造** (`binSame`{.Agda}) 对二元联结词 `op`{.Agda}，形如 `BinSame`{.Agda} 的剥离见证给出一个码化的集合。
<!--ja-->
## 二項の結合子

第二の種類は三つの二項の結合子、タグ 2、3、4 で、部分は論理式である。各部分は再帰で復元される。閉性がその鍵を集合に入れ、その符号の階数はより小さいからである。

**構成** (`binSame`{.Agda}) 二項の結合子 `op`{.Agda} について、`BinSame`{.Agda} の形の剥がした後の証人から、符号化された集合が得られる。
<!--/-->

```agda
      binSame : (k : ℕ) (op : ∀ {i} → Formula K i → Formula K i → Formula K i)
              → (∀ {i} (φ ψ : Formula K i)
                 → VCode.⌜ mapFo f (op φ ψ) ⌝
                   ≡ VCode.mkTag k (pr VCode.⌜ mapFo f φ ⌝ VCode.⌜ mapFo f ψ ⌝))
              → BinSame k (keyOf j z) → Coded f j z
```

<!--en-->
**Proof** The witness gives the parts `a`{.Agda} and `b`{.Agda}, and the memberships `ha`{.Agda} and `hb`{.Agda} of their keys in `D`{.Agda}. By `inD`{.Agda} these are well-formedness at the arity `j`{.Agda}. The rank of `a`{.Agda} is below that of `z`{.Agda} by `leftPart`{.Agda}, transported along `qx`{.Agda}, so `rec`{.Agda} gives a formula `φ`{.Agda} for `a`{.Agda}.
<!--zh-->
**证明** 见证给出各部分 `a`{.Agda} 与 `b`{.Agda}，以及它们的键属于 `D`{.Agda} 的成员关系 `ha`{.Agda} 与 `hb`{.Agda}。由 `inD`{.Agda}，这就是元数 `j`{.Agda} 处的合式性。`a`{.Agda} 的秩由 `leftPart`{.Agda} 低于 `z`{.Agda} 的秩，沿 `qx`{.Agda} 传输，于是 `rec`{.Agda} 为 `a`{.Agda} 给出公式 `φ`{.Agda}。
<!--ja-->
**証明** 証人は部分 `a`{.Agda} と `b`{.Agda}、およびそれらの鍵が `D`{.Agda} に属するという `ha`{.Agda} と `hb`{.Agda} を与える。`inD`{.Agda} によりこれらはアリティ `j`{.Agda} での適格性である。`a`{.Agda} の階数は `leftPart`{.Agda} により `z`{.Agda} の階数より小さく、`qx`{.Agda} に沿って輸送されるので、`rec`{.Agda} が `a`{.Agda} に対する論理式 `φ`{.Agda} を与える。
<!--/-->

```agda
      binSame k op qop (N , (a , (b , (e , (ha , hb))))) =
        bind♯
          (rec j a (subst (λ w → rank (a .fst) ∈ᵗ rank w) (sym qx)
                     (leftPart (# k) (a .fst) (b .fst)))
                   (inD j N a qN ha))
```

<!--en-->
Under both existentials, the formula `op φ ψ`{.Agda} has the code of `z`{.Agda}, by the same chain of equations as for the atoms.
<!--zh-->
在两个存在量化之下，公式 `op φ ψ`{.Agda} 的码就是 `z`{.Agda} 的码，所用的等式链与原子的相同。
<!--ja-->
二つの存在量化の下で、論理式 `op φ ψ`{.Agda} は、原子と同じ等式の連鎖により `z`{.Agda} の符号をもつ。
<!--/-->

```agda
          (λ { (φ , qφ) → map♯
            (λ { (ψ , qψ) → op φ ψ
               , ( qop φ ψ
                 ∙ cong (VCode.mkTag k) (cong₂ pr qφ qψ)
                 ∙ sym qx ) })
```

<!--en-->
The formula `ψ`{.Agda} comes from `rec`{.Agda} at `b`{.Agda}, whose rank is below that of `z`{.Agda} by `rightPart`{.Agda}.
<!--zh-->
公式 `ψ`{.Agda} 来自在 `b`{.Agda} 处调用 `rec`{.Agda}，`b`{.Agda} 的秩由 `rightPart`{.Agda} 低于 `z`{.Agda} 的秩。
<!--ja-->
論理式 `ψ`{.Agda} は `b`{.Agda} での `rec`{.Agda} から来る。`b`{.Agda} の階数は `rightPart`{.Agda} により `z`{.Agda} の階数より小さい。
<!--/-->

```agda
            (rec j b (subst (λ w → rank (b .fst) ∈ᵗ rank w) (sym qx)
                       (rightPart (# k) (a .fst) (b .fst)))
                     (inD j N b qN hb)) })
```

<!--en-->
The equations `qN`{.Agda} and `qx`{.Agda} are again obtained by `split`{.Agda}.
<!--zh-->
等式 `qN`{.Agda} 与 `qx`{.Agda} 同样由 `split`{.Agda} 得到。
<!--ja-->
等式 `qN`{.Agda} と `qx`{.Agda} も `split`{.Agda} によって得られる。
<!--/-->

```agda
        where
        sp = split N (pr (# k) (pr (a .fst) (b .fst))) e
        qN = sp .fst
        qx = sp .snd
```

<!--en-->
## Falsity and the unbounded quantifiers

The third kind is falsity, tag 5, whose payload is the dummy numeral zero and which has no part to recover.

**Construction** (`konst`{.Agda}) For the constant formula `op`{.Agda}, a peeled unary witness yields a coded set. The formula is `op`{.Agda} itself, and no recursion is needed.
<!--zh-->
## 假与无界量词

第三类是假，标签 5，它的载荷是虚设的数码零，没有需要恢复的部分。

**构造** (`konst`{.Agda}) 对常量公式 `op`{.Agda}，剥离的一元见证给出一个码化的集合。公式就是 `op`{.Agda} 本身，不需要递归。
<!--ja-->
## 偽と有界でない量化子

第三の種類は偽、タグ 5 で、ペイロードはダミーの数項の零であり、復元すべき部分はない。

**構成** (`konst`{.Agda}) 定数の論理式 `op`{.Agda} について、剥がした後の一項の証人から、符号化された集合が得られる。論理式は `op`{.Agda} そのものであり、再帰は要らない。
<!--/-->

```agda
      konst : (k : ℕ) (op : ∀ {i} → Formula K i)
            → (∀ i → VCode.⌜ mapFo f (op {i}) ⌝ ≡ VCode.mkTag k (# 0))
            → UnWit k zeroPay γ (keyOf j z) → Coded f j z
```

<!--en-->
**Proof** The payload test `ha`{.Agda} says that the part `a`{.Agda} is the numeral zero, so the payload of the key is `# 0`{.Agda}. The code of `op`{.Agda} is `VCode.mkTag k (# 0)`{.Agda} by `qop`{.Agda}, which equals the code of `z`{.Agda} by `qx`{.Agda}. The result is introduced under `∣_∣♯`{.Agda}.
<!--zh-->
**证明** 载荷检验 `ha`{.Agda} 说部分 `a`{.Agda} 是数码零，所以键的载荷是 `# 0`{.Agda}。由 `qop`{.Agda}，`op`{.Agda} 的码是 `VCode.mkTag k (# 0)`{.Agda}，由 `qx`{.Agda} 它等于 `z`{.Agda} 的码。结果用 `∣_∣♯`{.Agda} 引入。
<!--ja-->
**証明** ペイロードの検査 `ha`{.Agda} は部分 `a`{.Agda} が数項の零であることを述べるので、鍵のペイロードは `# 0`{.Agda} である。`op`{.Agda} の符号は `qop`{.Agda} により `VCode.mkTag k (# 0)`{.Agda} であり、`qx`{.Agda} によりそれは `z`{.Agda} の符号に等しい。結果は `∣_∣♯`{.Agda} の下で導入される。
<!--/-->

```agda
      konst k op qop (N , (a , (e , ha))) = ∣ op
        , ( qop j ∙ cong (VCode.mkTag k) (sym (ha ∙ numeralL-fst 0))
          ∙ sym qx ) ∣♯
        where
        qx = split N (pr (# k) (a .fst)) e .snd
```

<!--en-->
The fourth kind is the unbounded quantifiers, tags 6 and 7. They have one formula as part, and it lives at the successor arity, since the quantifier binds a variable.

**Construction** (`unSucc`{.Agda}) For an unbounded quantifier `op`{.Agda}, a peeled witness of the form `UnSucc`{.Agda} yields a coded set.
<!--zh-->
第四类是无界量词，标签 6 与 7。它们有一个公式作为部分，这个公式处于后继元数，因为量词约束一个变元。

**构造** (`unSucc`{.Agda}) 对无界量词 `op`{.Agda}，形如 `UnSucc`{.Agda} 的剥离见证给出一个码化的集合。
<!--ja-->
第四の種類は有界でない量化子、タグ 6 と 7 である。部分として論理式を一つもち、量化子が変数を束縛するので、その論理式は後者のアリティにある。

**構成** (`unSucc`{.Agda}) 有界でない量化子 `op`{.Agda} について、`UnSucc`{.Agda} の形の剥がした後の証人から、符号化された集合が得られる。
<!--/-->

```agda
      unSucc : (k : ℕ) (op : ∀ {i} → Formula K (suc i) → Formula K i)
             → (∀ {i} (φ : Formula K (suc i))
                → VCode.⌜ mapFo f (op φ) ⌝ ≡ VCode.mkTag k VCode.⌜ mapFo f φ ⌝)
             → UnSucc k (keyOf j z) → Coded f j z
```

<!--en-->
**Proof** The call `rec`{.Agda} gives a formula `φ`{.Agda} at arity `suc j`{.Agda}, and `op φ`{.Agda} has the code of `z`{.Agda}. The chain is shorter than for the atoms, because the payload is the code of `φ`{.Agda} itself rather than a pair.
<!--zh-->
**证明** 调用 `rec`{.Agda} 在元数 `suc j`{.Agda} 处给出公式 `φ`{.Agda}，而 `op φ`{.Agda} 具有 `z`{.Agda} 的码。这条链比原子的短，因为载荷就是 `φ`{.Agda} 本身的码，而不是有序对。
<!--ja-->
**証明** 呼び出し `rec`{.Agda} がアリティ `suc j`{.Agda} の論理式 `φ`{.Agda} を与え、`op φ`{.Agda} は `z`{.Agda} の符号をもつ。ペイロードが対ではなく `φ`{.Agda} そのものの符号なので、連鎖は原子の場合より短い。
<!--/-->

```agda
      unSucc k op qop (N , (a , (e , ha))) = map♯
        (λ { (φ , qφ) → op φ
           , ( qop φ ∙ cong (VCode.mkTag k) qφ ∙ sym qx ) })
```

<!--en-->
The part `a`{.Agda} has its key at the successor arity in `D`{.Agda}, which `inDSuc`{.Agda} turns into well-formedness at `suc j`{.Agda}. Its rank is below that of `z`{.Agda} by `payload≺`{.Agda}, transported along `qx`{.Agda}.
<!--zh-->
部分 `a`{.Agda} 在后继元数处的键属于 `D`{.Agda}，由 `inDSuc`{.Agda} 化为 `suc j`{.Agda} 处的合式性。由 `payload≺`{.Agda}，沿 `qx`{.Agda} 传输后，它的秩低于 `z`{.Agda} 的秩。
<!--ja-->
部分 `a`{.Agda} の後者のアリティでの鍵は `D`{.Agda} に属し、`inDSuc`{.Agda} がそれを `suc j`{.Agda} での適格性に変える。その階数は `payload≺`{.Agda} により、`qx`{.Agda} に沿って輸送されて、`z`{.Agda} の階数より小さい。
<!--/-->

```agda
        (rec (suc j) a
          (subst (λ w → rank (a .fst) ∈ᵗ rank w) (sym qx)
            (payload≺ (# k) (a .fst)))
          (inDSuc j N a qN ha))
```

<!--en-->
The equations come from `split`{.Agda} as before, with the payload `pr (# k) (a .fst)`{.Agda}.
<!--zh-->
等式同前来自 `split`{.Agda}，载荷取 `pr (# k) (a .fst)`{.Agda}。
<!--ja-->
等式は前と同じく `split`{.Agda} から来る。ペイロードは `pr (# k) (a .fst)`{.Agda} である。
<!--/-->

```agda
        where
        sp = split N (pr (# k) (a .fst)) e
        qN = sp .fst
        qx = sp .snd
```

<!--en-->
## The bounded quantifiers

The fifth kind is the bounded quantifiers, tags 8 and 9. The first part is a term, decoded as for the atoms, and the second is a formula at the successor arity, recovered by recursion as for the unbounded quantifiers.

**Construction** (`bnd`{.Agda}) For a bounded quantifier `op`{.Agda}, a peeled witness of the form `BinSucc`{.Agda} yields a coded set.
<!--zh-->
## 有界量词

第五类是有界量词，标签 8 与 9。第一部分是词项，像原子那样解码；第二部分是后继元数处的公式，像无界量词那样通过递归恢复。

**构造** (`bnd`{.Agda}) 对有界量词 `op`{.Agda}，形如 `BinSucc`{.Agda} 的剥离见证给出一个码化的集合。
<!--ja-->
## 有界量化子

第五の種類は有界量化子、タグ 8 と 9 である。第一の部分は項で、原子と同じく復号される。第二の部分は後者のアリティの論理式で、有界でない量化子と同じく再帰で復元される。

**構成** (`bnd`{.Agda}) 有界量化子 `op`{.Agda} について、`BinSucc`{.Agda} の形の剥がした後の証人から、符号化された集合が得られる。
<!--/-->

```agda
      bnd : (k : ℕ) (op : ∀ {i} → Term K i → Formula K (suc i) → Formula K i)
          → (∀ {i} (t : Term K i) (φ : Formula K (suc i))
             → VCode.⌜ mapFo f (op t φ) ⌝
               ≡ VCode.mkTag k (pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapFo f φ ⌝))
          → BinSucc k (keyOf j z) → Coded f j z
```

<!--en-->
**Proof** The term test `ha`{.Agda} holds in the environment `a ∷ N ∷ keyOf j z ∷ γ`{.Agda}, and `isTmAt-decode`{.Agda} gives a term `t`{.Agda} at arity `j`{.Agda}.
<!--zh-->
**证明** 词项检验 `ha`{.Agda} 在环境 `a ∷ N ∷ keyOf j z ∷ γ`{.Agda} 中成立，`isTmAt-decode`{.Agda} 在元数 `j`{.Agda} 处给出词项 `t`{.Agda}。
<!--ja-->
**証明** 項の検査 `ha`{.Agda} は環境 `a ∷ N ∷ keyOf j z ∷ γ`{.Agda} で成り立ち、`isTmAt-decode`{.Agda} がアリティ `j`{.Agda} の項 `t`{.Agda} を与える。
<!--/-->

```agda
      bnd k op qop (N , (a , (b , (e , (ha , hb))))) =
        bind♯
          (isTmAt-decode f zero (suc zero) (suc (suc (suc A)))
            (a ∷ N ∷ keyOf j z ∷ γ) j (sym qN) onto ha)
```

<!--en-->
The formula `op t φ`{.Agda} has the code of `z`{.Agda}, by the same chain as for the atoms, with the body `φ`{.Agda} in place of the second term.
<!--zh-->
公式 `op t φ`{.Agda} 具有 `z`{.Agda} 的码，所用的链与原子的相同，只是公式体 `φ`{.Agda} 取代了第二个词项。
<!--ja-->
論理式 `op t φ`{.Agda} は、原子と同じ連鎖により `z`{.Agda} の符号をもつ。ただし第二の項の代わりに本体 `φ`{.Agda} が入る。
<!--/-->

```agda
          (λ { (t , qt) → map♯
            (λ { (φ , qφ) → op t φ
               , ( qop t φ
                 ∙ cong (VCode.mkTag k) (cong₂ pr qt qφ)
                 ∙ sym qx ) })
```

<!--en-->
The body `b`{.Agda} has its key at the successor arity in `D`{.Agda}, which `inDSuc`{.Agda} turns into well-formedness at `suc j`{.Agda}, and its rank is below that of `z`{.Agda} by `rightPart`{.Agda}. The call `rec`{.Agda} gives the formula `φ`{.Agda}.
<!--zh-->
公式体 `b`{.Agda} 在后继元数处的键属于 `D`{.Agda}，由 `inDSuc`{.Agda} 化为 `suc j`{.Agda} 处的合式性，而它的秩由 `rightPart`{.Agda} 低于 `z`{.Agda} 的秩。调用 `rec`{.Agda} 给出公式 `φ`{.Agda}。
<!--ja-->
本体 `b`{.Agda} の後者のアリティでの鍵は `D`{.Agda} に属し、`inDSuc`{.Agda} がそれを `suc j`{.Agda} での適格性に変え、その階数は `rightPart`{.Agda} により `z`{.Agda} の階数より小さい。呼び出し `rec`{.Agda} が論理式 `φ`{.Agda} を与える。
<!--/-->

```agda
            (rec (suc j) b (subst (λ w → rank (b .fst) ∈ᵗ rank w) (sym qx)
                             (rightPart (# k) (a .fst) (b .fst)))
                           (inDSuc j N b qN hb)) })
```

<!--en-->
The equations `qN`{.Agda} and `qx`{.Agda} come from `split`{.Agda}, with the payload `pr (# k) (pr a b)`{.Agda}.
<!--zh-->
等式 `qN`{.Agda} 与 `qx`{.Agda} 来自 `split`{.Agda}，载荷取 `pr (# k) (pr a b)`{.Agda}。
<!--ja-->
等式 `qN`{.Agda} と `qx`{.Agda} は、ペイロードを `pr (# k) (pr a b)`{.Agda} として `split`{.Agda} から得られる。
<!--/-->

```agda
        where
        sp = split N (pr (# k) (pr (a .fst) (b .fst))) e
        qN = sp .fst
        qx = sp .snd
```

<!--en-->
## Assembling the ten cases

**Construction** (`fill`{.Agda}) The map `fill`{.Agda} sends a peeled witness to a coded set by the same ten-fold nesting as the witness type, with the tags in order. Each case supplies its constructor and tag, together with the equation that its code is a tagged pair, which holds by `refl`{.Agda}. The atoms are tags 0 and 1.
<!--zh-->
## 装配十种情形

**构造** (`fill`{.Agda}) 映射 `fill`{.Agda} 以与见证类型相同的十重嵌套，按标签顺序把剥离见证送到码化的集合。每种情形提供它的构造子与标签，以及它的码是带标签对这一等式，该等式由 `refl`{.Agda} 成立。原子是标签 0 与 1。
<!--ja-->
## 十の場合を組み立てる

**構成** (`fill`{.Agda}) 写像 `fill`{.Agda} は、証人の型と同じ十重の入れ子により、タグの順に、剥がした後の証人を符号化された集合に送る。各場合は、その構成子とタグに加えて、符号がタグ付きの対であるという等式を与え、これは `refl`{.Agda} で成り立つ。原子はタグ 0 と 1 である。
<!--/-->

```agda
      fill : PeelWit (keyOf j z) → Coded f j z
      fill =
        ⊎-rec (atom 0 _∈̇_ (λ _ _ → refl))
        (⊎-rec (atom 1 _≐_ (λ _ _ → refl))
```

<!--en-->
The connectives are tags 2 to 4. Falsity is tag 5, handled by `konst`{.Agda} because it has no parts to recover.
<!--zh-->
联结词是标签 2 至 4。假是标签 5，由 `konst`{.Agda} 处理，因为它没有需要恢复的部分。
<!--ja-->
結合子はタグ 2 から 4 である。偽はタグ 5 で、復元すべき部分をもたないので `konst`{.Agda} が扱う。
<!--/-->

```agda
        (⊎-rec (binSame 2 _∧̇_ (λ _ _ → refl))
        (⊎-rec (binSame 3 _∨̇_ (λ _ _ → refl))
        (⊎-rec (binSame 4 _⇒̇_ (λ _ _ → refl))
        (⊎-rec (konst 5 ⊥̇ (λ _ → refl))
```

<!--en-->
The unbounded quantifiers are tags 6 and 7, and the bounded quantifiers are tags 8 and 9.
<!--zh-->
无界量词是标签 6 与 7，有界量词是标签 8 与 9。
<!--ja-->
有界でない量化子はタグ 6 と 7、有界量化子はタグ 8 と 9 である。
<!--/-->

```agda
        (⊎-rec (unSucc 6 ∃̇_ (λ _ → refl))
        (⊎-rec (unSucc 7 ∀̇_ (λ _ → refl))
        (⊎-rec (bnd 8 ∀̇∈ (λ _ _ → refl))
        (bnd 9 ∃̇∈ (λ _ _ → refl))))))))))
```
</div>
</details>

<!--en-->
## Recap

A key of a well-formed set is the key of a formula. The theorem `recover`{.Agda} proves this by induction along membership on the rank of the code. The step peels the key with `peel`{.Agda} and treats the five kinds of constructor by `atom`{.Agda}, `binSame`{.Agda}, `konst`{.Agda}, `unSucc`{.Agda} and `bnd`{.Agda}, assembled by `fill`{.Agda}. The term parts are decoded by `isTmAt-decode`{.Agda}, the formula parts are recovered by the induction hypothesis, and the codes are matched with the key by `split`{.Agda}. Thus every member of a closed and shaped set is coded at its arity, which is what a recursion over codes needs in order to read its index set as formulas.
<!--zh-->
## 回顾

良构集合的键是某个公式的键。定理 `recover`{.Agda} 沿成员关系对码的秩作归纳来证明这一点。归纳步用 `peel`{.Agda} 剥离键，并用 `atom`{.Agda}、`binSame`{.Agda}、`konst`{.Agda}、`unSucc`{.Agda} 与 `bnd`{.Agda} 处理五类构造子，由 `fill`{.Agda} 装配。词项部分由 `isTmAt-decode`{.Agda} 解码，公式部分由归纳假设恢复，码与键之间的匹配由 `split`{.Agda} 完成。因此，封闭且良构的集合的每个成员都在它的元数处是码化的，这正是对码的递归把下标集读成公式所需要的。
<!--ja-->
## まとめ

適格な集合の鍵は論理式の鍵である。定理 `recover`{.Agda} はこれを、符号の階数に関する帰属関係に沿った帰納法で証明する。帰納の段は `peel`{.Agda} で鍵を剥がし、五種類の構成子を `atom`{.Agda}、`binSame`{.Agda}、`konst`{.Agda}、`unSucc`{.Agda}、`bnd`{.Agda} で扱い、`fill`{.Agda} で組み立てる。項の部分は `isTmAt-decode`{.Agda} で復号され、論理式の部分は帰納法の仮定で復元され、符号と鍵の照合は `split`{.Agda} が行う。こうして、閉じていて整形式の集合のどの要素も、そのアリティで符号化されており、符号についての再帰が添字の集合を論理式として読むために必要なのはこれである。
<!--/-->
