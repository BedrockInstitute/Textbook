```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Closure under subformulas
<!--zh-->
# 对子公式封闭
<!--ja-->
# 部分式について閉じていること
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter proves that the subformula closure of a formula satisfies `closedAt`{.Agda}. It first proves the seven closure conditions for any set with the property `Peel`{.Agda}, that every member is the key of a formula whose own closure lies in the set, and then obtains the result for the closure itself as `closureClosed`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章证明一条公式的子公式闭包满足 `closedAt`{.Agda}。先对任意具有 `Peel`{.Agda} 性质的集合证明七条封闭条件，该性质说每个成员都是某条公式的键，而这条公式自己的闭包落在该集合之内；再把结果落到闭包本身，得到 `closureClosed`{.Agda}。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は、論理式の部分式の閉包が `closedAt`{.Agda} を満たすことを証明する。まず、`Peel`{.Agda} という性質、すなわちすべての要素がある論理式の鍵であり、その論理式自身の閉包が集合に含まれるという性質を持つ任意の集合について、七つの閉性条件を証明する。そのうえで閉包そのものについての結果を `closureClosed`{.Agda} として得る。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Coding.SubformulaClosure {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( hProp♯; ⟨_⟩♯; ∥_∥♯[_]; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Constructions {ℓ} Ω♯r using ( #_; sucV )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; _⊨_ )
open import L.Coding.Closure {ℓ} Ω♯r
  using ( closedAt; closedAt-in; binShapeAt; unShapeAt; bothSameAt; oneSuccAt; succSndAt; binSameClosed-in; unSuccClosed-in; binSuccClosed-in )
open import L.Coding.CodeConstructibility {ℓ} Ω♯r
  using ( closure; closureL; closure-inv; byTag; Concl; key )
```

<!--en-->
## The demand of the seven constructors

A recursion over formula codes needs a set of keys that contains, together with each key, the keys of the immediate subformulas that its constructor demands. A key has the shape `pr ar (pr (# k) p)`{.Agda}: an arity `ar`{.Agda}, a tag `k`{.Agda} and a payload `p`{.Agda}, and the tag decides what is demanded. The bounded formula `closedAt`{.Agda} states the demand inside `L` as seven conjuncts, one for each constructor that has subformulas. For the three binary connectives (tags 2, 3 and 4) the payload is the pair of the two subformula codes, and the two keys `pr ar a`{.Agda} and `pr ar b`{.Agda} are demanded at the same arity. For the two quantifiers (tags 6 and 7) the payload is the code of the body, which has one more variable, so `pr (sucV ar) p`{.Agda} is demanded. For the two bounded quantifiers (tags 8 and 9) the payload pairs a term code with the body, and only the key `pr (sucV ar) b`{.Agda} of the body `b`{.Agda} is demanded.

The closure of a formula was built to meet this demand. We first isolate what the proof uses about the set, which is the property `Peel`{.Agda}, and prove all seven conjuncts for any set that has it. The closure is then the instance supplied by `closure-inv`{.Agda}.
<!--zh-->
## 七个构造子的要求

对公式码的递归需要一个键集：集合中每个键，连同其构造子所要求的直接子公式的键，也在其中。键的形状是 `pr ar (pr (# k) p)`{.Agda}，由元数 `ar`{.Agda}、标签 `k`{.Agda} 和载荷 `p`{.Agda} 组成，标签决定所要求的内容。有界公式 `closedAt`{.Agda} 在 `L` 内部把这一要求写成七个合取项，每个有子公式的构造子各占一项。对三个二元联结词 (标签 2、3、4)，载荷是两个子公式的码之对，要求同一元数下的两个键 `pr ar a`{.Agda} 与 `pr ar b`{.Agda}。对两个量词 (标签 6 和 7)，载荷是量词体的码，量词体多一个变元，所以要求 `pr (sucV ar) p`{.Agda}。对两个有界量词 (标签 8 和 9)，载荷把一个词项的码与量词体配成对，只要求量词体 `b`{.Agda} 的键 `pr (sucV ar) b`{.Agda}。

公式的闭包正是为满足这一要求而构造的。我们先分离出证明对集合所用到的性质，即 `Peel`{.Agda}，并对任何具有该性质的集合证明七个合取项；闭包则是由 `closure-inv`{.Agda} 提供的实例。
<!--ja-->
## 七つの構成子の要求

論理式の符号に関する再帰には、鍵の集合であって、各鍵とともに、その構成子が要求する直接の部分式の鍵も含むものが必要である。鍵は `pr ar (pr (# k) p)`{.Agda} の形をしており、アリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `p`{.Agda} からなる。何が要求されるかはタグが決める。有界な論理式 `closedAt`{.Agda} は、この要求を `L` の内部で七つの連言肢として述べる。部分式をもつ構成子ごとに一つずつある。三つの二項結合子 (タグ 2、3、4) ではペイロードが二つの部分式の符号の対であり、同じアリティの二つの鍵 `pr ar a`{.Agda} と `pr ar b`{.Agda} が要求される。二つの量化子 (タグ 6 と 7) ではペイロードが本体の符号で、本体は変数が一つ多いので、`pr (sucV ar) p`{.Agda} が要求される。二つの有界量化子 (タグ 8 と 9) ではペイロードが項の符号と本体の対であり、本体 `b`{.Agda} の鍵 `pr (sucV ar) b`{.Agda} だけが要求される。

論理式の閉包はこの要求を満たすように作られている。まず、証明が集合について用いる性質 `Peel`{.Agda} を取り出し、それをもつ任意の集合について七つの連言肢を証明する。閉包は、`closure-inv`{.Agda} が与えるその例である。
<!--/-->

<!--en-->
Membership in the hierarchy is written `_∈ᵗ_`{.Agda}, and the connectives on null propositions come from `Connectives`{.Agda}. The type `S`{.Agda} is the carrier of the constructible universe: a set of the hierarchy together with a proof that it is constructible. Satisfaction in `L` is written `_⊨_`{.Agda}, the shared reading of formulas inside the constructible universe, imported from `L.Constructible`{.Agda}.
<!--zh-->
[层级]{.term-ref #hierarchy}中的成员关系记作 `_∈ᵗ_`{.Agda}，零化命题上的联结词来自 `Connectives`{.Agda}。类型 `S`{.Agda} 是可构造宇宙的载体：[层级]{.term-ref #hierarchy}中的一个集合，连同它可构造的证明。`L` 中的满足关系记作 `_⊨_`{.Agda}，它是从 `L.Constructible`{.Agda} 导入的、各章共用的在可构造宇宙内部读取公式的方式。
<!--ja-->
階層の所属関係は `_∈ᵗ_`{.Agda} と書き、零化命題上の結合子は `Connectives`{.Agda} から来る。型 `S`{.Agda} は構成可能宇宙の台であり、階層の集合とその構成可能性の証明の組である。`L` での充足関係は `_⊨_`{.Agda} と書く。これは `L.Constructible`{.Agda} から取り込む、各章が共有する、構成可能宇宙の内部で論理式を読む方法である。
<!--/-->

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}

open ZFStructure 𝒮ʟ using ( S )
```

<!--en-->
## The closure as an element of the model

Fix a type `K`{.Agda} of constants and an interpretation `f`{.Agda} of the constants as sets of the hierarchy, each of which is constructible by `h`{.Agda}. Formulas then carry constants from `K`{.Agda}, and both the keys `key`{.Agda} and the closures `closure`{.Agda} are computed from `f`{.Agda} and `h`{.Agda}.
<!--zh-->
## 作为模型元素的闭包

固定一个常元的类型 `K`{.Agda}，以及把常元解释为[层级]{.term-ref #hierarchy}中集合的 `f`{.Agda}；`h`{.Agda} 保证每个解释都是可构造的。公式于是携带取自 `K`{.Agda} 的常元，键 `key`{.Agda} 与闭包 `closure`{.Agda} 都由 `f`{.Agda} 和 `h`{.Agda} 算出。
<!--ja-->
## モデルの要素としての閉包

定数の型 `K`{.Agda} と、定数を階層の集合として解釈する `f`{.Agda} を固定する。`h`{.Agda} によって、その解釈はどれも構成可能である。論理式は `K`{.Agda} の定数をもち、鍵 `key`{.Agda} と閉包 `closure`{.Agda} はどちらも `f`{.Agda} と `h`{.Agda} から計算される。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {K : Type ℓ} (f : K → V♯) (h : (k : K) → ⟨ isL (f k) ⟩) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The private abbreviation `Cl`{.Agda} is the closure at the fixed `f`{.Agda} and `h`{.Agda}, and only shortens the statements below.
<!--zh-->
私有的缩写 `Cl`{.Agda} 是在固定的 `f`{.Agda} 与 `h`{.Agda} 下的闭包，只是缩短下面的陈述。
<!--ja-->
非公開の略記 `Cl`{.Agda} は、固定した `f`{.Agda} と `h`{.Agda} での閉包であり、以下の記述を短くするだけである。
<!--/-->

```agda
  private
    Cl : ∀ {n} → Formula K n → V♯
    Cl = closure f h
```

<!--en-->
**Definition** (`clo`{.Agda}) The closure `closure f h φ`{.Agda} of a formula `φ`{.Agda} is a set of the hierarchy, and `closureL f h φ`{.Agda} shows that it is constructible. Paired together they form an element of `S`{.Agda}, which is what `closedAt`{.Agda} can be evaluated against inside `L`.
<!--zh-->
**定义** (`clo`{.Agda}) 公式 `φ`{.Agda} 的闭包 `closure f h φ`{.Agda} 是[层级]{.term-ref #hierarchy}中的一个集合，`closureL f h φ`{.Agda} 说明它可构造。二者配成对，就是 `S`{.Agda} 的一个元素，`closedAt`{.Agda} 正是在 `L` 内部对这样的元素求值。
<!--ja-->
**定義** (`clo`{.Agda}) 論理式 `φ`{.Agda} の閉包 `closure f h φ`{.Agda} は階層の集合であり、`closureL f h φ`{.Agda} がその構成可能性を示す。二つを組にすると `S`{.Agda} の要素になり、`closedAt`{.Agda} は `L` の内部でこの要素について評価される。
<!--/-->

```agda
  clo : ∀ {n} → Formula K n → S
  clo φ = closure f h φ , closureL f h φ
```

<!--en-->
## Peeling a set into keys

A member of the closure is the key of some subformula, and the closure of that subformula is contained in the closure we started from. This is information the closure carries because it was assembled from subformulas, and it is all that the seven conjuncts use. We name it as a property of an arbitrary set of the hierarchy.

**Definition** (`Peel`{.Agda}) A set `C`{.Agda} peels when every member `x`{.Agda} of `C`{.Agda} is the key `key f h ψ`{.Agda} of some formula `ψ`{.Agda}, of some arity `m`{.Agda}, whose own closure `Cl ψ`{.Agda} lies inside `C`{.Agda}. The formula is given by a [sheaf existential]{.term-ref #sheaf-existential}, so `Peel`{.Agda} promises that it exists without choosing it.
<!--zh-->
## 把集合剥离为键

闭包的每个元素都是某个子公式的键，而该子公式的闭包包含在我们出发的那个闭包之中。闭包携带这一信息，是因为它由子公式汇集而成；七个合取项用到的也只有这一点。我们把它命名为任意[层级]{.term-ref #hierarchy}集合的一条性质。

**定义** (`Peel`{.Agda}) 集合 `C`{.Agda} 称为可剥离的，若 `C`{.Agda} 的每个元素 `x`{.Agda} 都是某个公式 `ψ`{.Agda} (某个元数 `m`{.Agda} 的) 的键 `key f h ψ`{.Agda}，并且 `ψ`{.Agda} 自己的闭包 `Cl ψ`{.Agda} 落在 `C`{.Agda} 之内。这个公式由[层化存在量化]{.term-ref #sheaf-existential}给出，所以 `Peel`{.Agda} 只断言它存在，而不选定它。
<!--ja-->
## 集合を鍵へと剥がす

閉包の要素はどれもある部分式の鍵であり、その部分式の閉包は出発点の閉包に含まれる。閉包は部分式から組み立てられているので、この情報を担っており、七つの連言肢が用いるのもこれだけである。これを、階層の任意の集合がもつ性質として名づける。

**定義** (`Peel`{.Agda}) 集合 `C`{.Agda} が剥がせるとは、`C`{.Agda} のどの要素 `x`{.Agda} も、あるアリティ `m`{.Agda} のある論理式 `ψ`{.Agda} の鍵 `key f h ψ`{.Agda} であり、`ψ`{.Agda} 自身の閉包 `Cl ψ`{.Agda} が `C`{.Agda} に含まれることである。論理式は[層化存在量化]{.term-ref #sheaf-existential}で与えられるので、`Peel`{.Agda} はその存在を述べるだけで、論理式を選びはしない。
<!--/-->

```agda
  Peel : V♯ → Type (ℓ-suc ℓ)
  Peel C = (x : V♯) → x ∈ᵗ C
         → ∥ (Σ[ m ∶ ℕ ] Σ[ ψ ∶ Formula K m ]
               ((x ≡ key f h ψ) × ((z : V♯) → z ∈ᵗ Cl ψ → z ∈ᵗ C))) ∥♯[ ℓ ]
```

<!--en-->
## The seven conjuncts for a peeling set

Fix an element `D`{.Agda} of `S`{.Agda} and a proof `peel`{.Agda} that its underlying set peels. Everything below is stated for this pair.
<!--zh-->
## 可剥离集合的七个合取项

固定 `S`{.Agda} 的一个元素 `D`{.Agda}，以及它的[底层]{.gloss}集合可剥离的证明 `peel`{.Agda}。下面的一切都对这一对给出。
<!--ja-->
## 剥がせる集合についての七つの連言肢

`S`{.Agda} の要素 `D`{.Agda} と、その基礎の集合が剥がせることの証明 `peel`{.Agda} を固定する。以下はすべてこの組について述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (D : S) (peel : Peel (D .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Inside a private block we write `C`{.Agda} for the underlying set of `D`{.Agda}, since the helpers speak about its members.
<!--zh-->
在私有块中，我们把 `D`{.Agda} 的[底层]{.gloss}集合记作 `C`{.Agda}，因为下面的辅助引理谈论的是它的元素。
<!--ja-->
非公開のブロックの中で、`D`{.Agda} の基礎の集合を `C`{.Agda} と書く。以下の補助補題はその要素について述べるからである。
<!--/-->

```agda
    private
      C : V♯
      C = D .fst
```

<!--en-->
**Lemma** (`viaKey`{.Agda}) Suppose a member `c`{.Agda} of `C`{.Agda} is a key of the form `pr ar (pr (# k) p)`{.Agda}. Then any null proposition `Q`{.Agda} holds as soon as it follows from the demand `Concl f h C k ar p`{.Agda} that the tag `k`{.Agda} makes of `C`{.Agda}.
<!--zh-->
**引理** (`viaKey`{.Agda}) 设 `C`{.Agda} 的元素 `c`{.Agda} 是形如 `pr ar (pr (# k) p)`{.Agda} 的键。那么只要零化命题 `Q`{.Agda} 能从标签 `k`{.Agda} 对 `C`{.Agda} 提出的要求 `Concl f h C k ar p`{.Agda} 推出，`Q`{.Agda} 就成立。
<!--ja-->
**補題** (`viaKey`{.Agda}) `C`{.Agda} の要素 `c`{.Agda} が `pr ar (pr (# k) p)`{.Agda} の形の鍵であるとする。このとき、タグ `k`{.Agda} が `C`{.Agda} に課す要求 `Concl f h C k ar p`{.Agda} から零化命題 `Q`{.Agda} が従うなら、`Q`{.Agda} が成り立つ。
<!--/-->

```agda
      viaKey : (k : ℕ) (c : S) (ar p : V♯)
             → c .fst ∈ᵗ C → c .fst ≡ pr ar (pr (# k) p)
             → (Q : hProp♯ ℓ (ℓ-suc ℓ))
             → (Concl f h C k ar p → ⟨ Q ⟩♯) → ⟨ Q ⟩♯
```

<!--en-->
**Proof** Peeling the set of `c`{.Agda} gives a formula `ψ`{.Agda} with `c .fst ≡ key f h ψ`{.Agda} and with the closure of `ψ`{.Agda} inside `C`{.Agda}. The goal `⟨ Q ⟩♯`{.Agda} is null, so `recΩ`{.Agda} eliminates the sheaf existential. Then `byTag`{.Agda} turns the equation `key f h ψ ≡ pr ar (pr (# k) p)`{.Agda} and the inclusion into the demand `Concl f h C k ar p`{.Agda}, and the hypothesis `g`{.Agda} concludes.
<!--zh-->
**证明** 对 `c`{.Agda} 的集合作剥离，得到一个公式 `ψ`{.Agda}，使 `c .fst ≡ key f h ψ`{.Agda}，并且 `ψ`{.Agda} 的闭包落在 `C`{.Agda} 之内。目标 `⟨ Q ⟩♯`{.Agda} 是零化的，所以 `recΩ`{.Agda} 可以消去层化存在量化。随后 `byTag`{.Agda} 把等式 `key f h ψ ≡ pr ar (pr (# k) p)`{.Agda} 与这个包含关系变成要求 `Concl f h C k ar p`{.Agda}，由假设 `g`{.Agda} 得出结论。
<!--ja-->
**証明** `c`{.Agda} の集合を剥がすと、`c .fst ≡ key f h ψ`{.Agda} であり `ψ`{.Agda} の閉包が `C`{.Agda} に含まれるような論理式 `ψ`{.Agda} が得られる。ゴール `⟨ Q ⟩♯`{.Agda} は零化命題なので、`recΩ`{.Agda} が層化存在量化を除去する。次に `byTag`{.Agda} が等式 `key f h ψ ≡ pr ar (pr (# k) p)`{.Agda} と包含関係を要求 `Concl f h C k ar p`{.Agda} に変え、仮定 `g`{.Agda} が結論を与える。
<!--/-->

```agda
      viaKey k c ar p c∈ sh Q g = recΩ Q
        (λ t → g (byTag f h C (t .snd .fst) k ar p (t .snd .snd .snd) (sym (t .snd .snd .fst) ∙ sh)))
        (peel (c .fst) c∈)
```

<!--en-->
**Lemma** (`same`{.Agda}) Let `use`{.Agda} derive, from the demand that a binary tag `k`{.Agda} makes, both memberships `pr ar a`{.Agda} and `pr ar b`{.Agda} in `C`{.Agda}. Then `D`{.Agda}, as the first entry of any environment, satisfies the conjunct `binShapeAt zero k (bothSameAt zero)`{.Agda} of `closedAt`{.Agda}.
<!--zh-->
**引理** (`same`{.Agda}) 设 `use`{.Agda} 能从二元标签 `k`{.Agda} 提出的要求推出 `pr ar a`{.Agda} 与 `pr ar b`{.Agda} 都属于 `C`{.Agda}。那么 `D`{.Agda} 作为任意环境的第一个分量，满足 `closedAt`{.Agda} 的合取项 `binShapeAt zero k (bothSameAt zero)`{.Agda}。
<!--ja-->
**補題** (`same`{.Agda}) 二項のタグ `k`{.Agda} が課す要求から、`pr ar a`{.Agda} と `pr ar b`{.Agda} がともに `C`{.Agda} に属することを `use`{.Agda} が導くとする。このとき `D`{.Agda} は、任意の環境の最初の成分として、`closedAt`{.Agda} の連言肢 `binShapeAt zero k (bothSameAt zero)`{.Agda} を満たす。
<!--/-->

```agda
      same : ∀ {m} (γ : Vec S m) (k : ℕ)
           → ((ar a b : V♯) → Concl f h C k ar (pr a b)
              → pr ar a ∈ᵗ C × pr ar b ∈ᵗ C)
           → ⟨ (D ∷ γ) ⊨ binShapeAt zero k (bothSameAt zero) ⟩♯
```

<!--en-->
**Proof** The lemma `binSameClosed-in`{.Agda} reduces the conjunct to a statement about each member `c`{.Agda} of `C`{.Agda} whose set has the form `pr ar (pr (# k) (pr a b))`{.Agda}. For such a `c`{.Agda} the goal is the conjunction of the two memberships, a null proposition, so `viaKey`{.Agda} applies with `use`{.Agda} as the continuation.
<!--zh-->
**证明** 引理 `binSameClosed-in`{.Agda} 把这个合取项归约为关于 `C`{.Agda} 的每个元素 `c`{.Agda} 的陈述，其中 `c`{.Agda} 的集合形如 `pr ar (pr (# k) (pr a b))`{.Agda}。对这样的 `c`{.Agda}，目标是两个成员关系的合取，它是零化命题，所以可以用 `use`{.Agda} 作为后续，应用 `viaKey`{.Agda}。
<!--ja-->
**証明** 補題 `binSameClosed-in`{.Agda} は、この連言肢を `C`{.Agda} の各要素 `c`{.Agda} についての主張へ還元する。ここで `c`{.Agda} の集合は `pr ar (pr (# k) (pr a b))`{.Agda} の形である。そのような `c`{.Agda} についてゴールは二つの所属の連言であり、零化命題なので、`use`{.Agda} を継続として `viaKey`{.Agda} が適用できる。
<!--/-->

```agda
      same γ k use = binSameClosed-in zero k (D ∷ γ)
        (λ c ar a b c∈ sh →
          viaKey k c (ar .fst) (pr (a .fst) (b .fst)) c∈ sh
            ((pr (ar .fst) (a .fst) ∈ C) ∧̃ (pr (ar .fst) (b .fst) ∈ C))
            (use (ar .fst) (a .fst) (b .fst)))
```

<!--en-->
**Lemma** (`up`{.Agda}) For a quantifier tag `k`{.Agda}, let `use`{.Agda} derive `pr (sucV ar) a`{.Agda} in `C`{.Agda} from the demand. Then `D`{.Agda} satisfies the conjunct `unShapeAt zero k (oneSuccAt zero)`{.Agda}.
<!--zh-->
**引理** (`up`{.Agda}) 对量词的标签 `k`{.Agda}，设 `use`{.Agda} 能从要求推出 `pr (sucV ar) a`{.Agda} 属于 `C`{.Agda}。那么 `D`{.Agda} 满足合取项 `unShapeAt zero k (oneSuccAt zero)`{.Agda}。
<!--ja-->
**補題** (`up`{.Agda}) 量化子のタグ `k`{.Agda} について、要求から `pr (sucV ar) a`{.Agda} が `C`{.Agda} に属することを `use`{.Agda} が導くとする。このとき `D`{.Agda} は連言肢 `unShapeAt zero k (oneSuccAt zero)`{.Agda} を満たす。
<!--/-->

```agda
      up : ∀ {m} (γ : Vec S m) (k : ℕ)
         → ((ar a : V♯) → Concl f h C k ar a → pr (sucV ar) a ∈ᵗ C)
         → ⟨ (D ∷ γ) ⊨ unShapeAt zero k (oneSuccAt zero) ⟩♯
```

<!--en-->
**Proof** The argument is the one for `same`{.Agda} with `unSuccClosed-in`{.Agda} in place of `binSameClosed-in`{.Agda}. The goal is the single membership of `pr (sucV (ar .fst)) (a .fst)`{.Agda} in `C`{.Agda}, and `viaKey`{.Agda} reduces it to `use`{.Agda}.
<!--zh-->
**证明** 论证与 `same`{.Agda} 相同，只是用 `unSuccClosed-in`{.Agda} 代替 `binSameClosed-in`{.Agda}。目标是 `pr (sucV (ar .fst)) (a .fst)`{.Agda} 属于 `C`{.Agda} 这一个成员关系，`viaKey`{.Agda} 把它归约为 `use`{.Agda}。
<!--ja-->
**証明** 議論は `same`{.Agda} と同じで、`binSameClosed-in`{.Agda} の代わりに `unSuccClosed-in`{.Agda} を用いる。ゴールは `pr (sucV (ar .fst)) (a .fst)`{.Agda} が `C`{.Agda} に属するという単一の所属であり、`viaKey`{.Agda} がそれを `use`{.Agda} へ還元する。
<!--/-->

```agda
      up γ k use = unSuccClosed-in zero k (D ∷ γ)
        (λ c ar a c∈ sh →
          viaKey k c (ar .fst) (a .fst) c∈ sh
            (pr (sucV (ar .fst)) (a .fst) ∈ C) (use (ar .fst) (a .fst)))
```

<!--en-->
**Lemma** (`sndUp`{.Agda}) For a bounded quantifier tag `k`{.Agda}, let `use`{.Agda} derive `pr (sucV ar) b`{.Agda} in `C`{.Agda} from the demand, where the payload is `pr a b`{.Agda}. Then `D`{.Agda} satisfies the conjunct `binShapeAt zero k (succSndAt zero)`{.Agda}.
<!--zh-->
**引理** (`sndUp`{.Agda}) 对有界量词的标签 `k`{.Agda}，设 `use`{.Agda} 能从要求推出 `pr (sucV ar) b`{.Agda} 属于 `C`{.Agda}，其中载荷是 `pr a b`{.Agda}。那么 `D`{.Agda} 满足合取项 `binShapeAt zero k (succSndAt zero)`{.Agda}。
<!--ja-->
**補題** (`sndUp`{.Agda}) 有界量化子のタグ `k`{.Agda} について、ペイロードが `pr a b`{.Agda} であるとき、要求から `pr (sucV ar) b`{.Agda} が `C`{.Agda} に属することを `use`{.Agda} が導くとする。このとき `D`{.Agda} は連言肢 `binShapeAt zero k (succSndAt zero)`{.Agda} を満たす。
<!--/-->

```agda
      sndUp : ∀ {m} (γ : Vec S m) (k : ℕ)
            → ((ar a b : V♯) → Concl f h C k ar (pr a b)
               → pr (sucV ar) b ∈ᵗ C)
            → ⟨ (D ∷ γ) ⊨ binShapeAt zero k (succSndAt zero) ⟩♯
```

<!--en-->
**Proof** The shape is again that of `same`{.Agda}, but only the second component of the payload is used, so `binSuccClosed-in`{.Agda} replaces `binSameClosed-in`{.Agda} and the goal is the membership of `pr (sucV (ar .fst)) (b .fst)`{.Agda} in `C`{.Agda}.
<!--zh-->
**证明** 形状仍与 `same`{.Agda} 相同，但只用到载荷的第二分量，所以用 `binSuccClosed-in`{.Agda} 代替 `binSameClosed-in`{.Agda}，目标是 `pr (sucV (ar .fst)) (b .fst)`{.Agda} 属于 `C`{.Agda}。
<!--ja-->
**証明** 形は `same`{.Agda} と同じだが、ペイロードの第二成分だけを使うので、`binSameClosed-in`{.Agda} の代わりに `binSuccClosed-in`{.Agda} を用いる。ゴールは `pr (sucV (ar .fst)) (b .fst)`{.Agda} が `C`{.Agda} に属することである。
<!--/-->

```agda
      sndUp γ k use = binSuccClosed-in zero k (D ∷ γ)
        (λ c ar a b c∈ sh →
          viaKey k c (ar .fst) (pr (a .fst) (b .fst)) c∈ sh
            (pr (sucV (ar .fst)) (b .fst) ∈ C)
            (use (ar .fst) (a .fst) (b .fst)))
```

<!--en-->
**Lemma** (`closedOf`{.Agda}) For every environment tail `γ`{.Agda}, the entry `D`{.Agda} satisfies `closedAt zero`{.Agda}, the conjunction of the seven conjuncts.
<!--zh-->
**引理** (`closedOf`{.Agda}) 对每个环境尾部 `γ`{.Agda}，分量 `D`{.Agda} 满足 `closedAt zero`{.Agda}，即七个合取项之合取。
<!--ja-->
**補題** (`closedOf`{.Agda}) 任意の環境の残り `γ`{.Agda} について、成分 `D`{.Agda} は `closedAt zero`{.Agda}、すなわち七つの連言肢の連言を満たす。
<!--/-->

```agda
    closedOf : ∀ {m} (γ : Vec S m) → ⟨ (D ∷ γ) ⊨ closedAt zero ⟩♯
```

<!--en-->
**Proof** The lemma `closedAt-in`{.Agda} turns seven conjuncts into a satisfaction of `closedAt zero`{.Agda}. In each case the demand `Concl f h C k ar p`{.Agda} unfolds, for its tag, to the hypothesis that the helper expects. The first three conjuncts are `same`{.Agda} at the binary connectives, tags 2, 3 and 4. There the demand is a function of two components `u`{.Agda} and `v`{.Agda} and an equation `p ≡ pr u v`{.Agda}, and we apply it to `a`{.Agda}, `b`{.Agda} and `refl`{.Agda}.
<!--zh-->
**证明** 引理 `closedAt-in`{.Agda} 把七个合取项变成 `closedAt zero`{.Agda} 的满足。每一处，要求 `Concl f h C k ar p`{.Agda} 在相应标签下展开后，就是辅助引理所需的假设。前三个合取项是二元联结词 (标签 2、3、4) 处的 `same`{.Agda}。在那里，要求是关于两个分量 `u`{.Agda}、`v`{.Agda} 和一个等式 `p ≡ pr u v`{.Agda} 的函数，我们把它作用于 `a`{.Agda}、`b`{.Agda} 和 `refl`{.Agda}。
<!--ja-->
**証明** 補題 `closedAt-in`{.Agda} が七つの連言肢を `closedAt zero`{.Agda} の充足に変える。どの場合も、要求 `Concl f h C k ar p`{.Agda} はそのタグで展開すると、補助補題が必要とする仮定になる。最初の三つの連言肢は、二項結合子のタグ 2、3、4 での `same`{.Agda} である。そこでは要求は二つの成分 `u`{.Agda}、`v`{.Agda} と等式 `p ≡ pr u v`{.Agda} についての関数であり、`a`{.Agda}、`b`{.Agda}、`refl`{.Agda} に適用する。
<!--/-->

```agda
    closedOf γ = closedAt-in zero (D ∷ γ)
      ( same γ 2 (λ _ a b r → r a b refl)
      , ( same γ 3 (λ _ a b r → r a b refl)
      , ( same γ 4 (λ _ a b r → r a b refl)
```

<!--en-->
Next come `up`{.Agda} at the unbounded quantifiers, tags 6 and 7, where the demand already is the wanted membership.
<!--zh-->
接着是无界量词 (标签 6、7) 处的 `up`{.Agda}，在那里要求本身就是所要的成员关系。
<!--ja-->
続いて、非有界量化子のタグ 6、7 での `up`{.Agda} が来る。そこでは要求そのものが欲しい所属である。
<!--/-->

```agda
      , ( up γ 6 (λ _ _ r → r)
      , ( up γ 7 (λ _ _ r → r)
```

<!--en-->
Last come `sndUp`{.Agda} at the bounded quantifiers, tags 8 and 9, whose demand has the same shape as for the binary connectives.
<!--zh-->
最后是有界量词 (标签 8、9) 处的 `sndUp`{.Agda}，其要求的形状与二元联结词的相同。
<!--ja-->
最後に、有界量化子のタグ 8、9 での `sndUp`{.Agda} が来る。その要求は二項結合子の場合と同じ形である。
<!--/-->

```agda
      , ( sndUp γ 8 (λ _ a b r → r a b refl)
      , sndUp γ 9 (λ _ a b r → r a b refl) ))))))
```

</div>
</details>

<!--en-->
**Theorem** (`closureClosed`{.Agda}) The closure of any formula `φ`{.Agda}, as an element of `S`{.Agda}, satisfies `closedAt zero`{.Agda} in every environment.
<!--zh-->
**定理** (`closureClosed`{.Agda}) 任意公式 `φ`{.Agda} 的闭包，作为 `S`{.Agda} 的元素，在每个环境中满足 `closedAt zero`{.Agda}。
<!--ja-->
**定理** (`closureClosed`{.Agda}) 任意の論理式 `φ`{.Agda} の閉包は、`S`{.Agda} の要素として、すべての環境で `closedAt zero`{.Agda} を満たす。
<!--/-->

```agda
  closureClosed : ∀ {n m} (φ : Formula K n) (γ : Vec S m)
                → ⟨ (clo φ ∷ γ) ⊨ closedAt zero ⟩♯
```

<!--en-->
**Proof** The set `closure f h φ`{.Agda} peels by `closure-inv f h φ`{.Agda}. Indeed, for `C`{.Agda} equal to `closure f h φ`{.Agda} the definition of `Peel`{.Agda} unfolds to the conclusion of that lemma, with `key`{.Agda} and `closure`{.Agda} in place of the general membership predicate for trees. So `closedOf`{.Agda} applies to `clo φ`{.Agda}.
<!--zh-->
**证明** 集合 `closure f h φ`{.Agda} 由 `closure-inv f h φ`{.Agda} 可剥离。事实上，当 `C`{.Agda} 取 `closure f h φ`{.Agda} 时，`Peel`{.Agda} 的定义展开后就是该引理的结论，只是把关于树的一般成员谓词换成了 `key`{.Agda} 与 `closure`{.Agda}。于是 `closedOf`{.Agda} 可作用于 `clo φ`{.Agda}。
<!--ja-->
**証明** 集合 `closure f h φ`{.Agda} は `closure-inv f h φ`{.Agda} によって剥がせる。実際、`C`{.Agda} を `closure f h φ`{.Agda} とすると、`Peel`{.Agda} の定義は展開してこの補題の結論になる。木についての一般的な所属述語が `key`{.Agda} と `closure`{.Agda} に置き換わるだけである。したがって `closedOf`{.Agda} が `clo φ`{.Agda} に適用できる。
<!--/-->

```agda
  closureClosed φ γ = closedOf (clo φ) (closure-inv f h φ) γ
```

</div>
</details>

<!--en-->
## Recap

The lemma `closedOf`{.Agda} proves the seven conjuncts of `closedAt`{.Agda} for any set that peels, and `closureClosed`{.Agda} is the case of a closure. All seven rest on one argument: take a member apart as a key, read its tag, and let `byTag`{.Agda} return what the formula's own closure already contains. Thus the subformula closure of a formula contains, along with each of its keys, the keys of the immediate subformulas that the constructor of that key demands.
<!--zh-->
## 小结

引理 `closedOf`{.Agda} 对任何可剥离的集合证明 `closedAt`{.Agda} 的七个合取项，`closureClosed`{.Agda} 是闭包这一情形。这七项依据同一个论证：把元素拆成键，读出它的标签，再让 `byTag`{.Agda} 交还公式自己的闭包已经包含的内容。因此，公式的子公式闭包在包含每个键的同时，也包含该键的构造子所要求的直接子公式的键。
<!--ja-->
## まとめ

補題 `closedOf`{.Agda} は、剥がせる任意の集合について `closedAt`{.Agda} の七つの連言肢を証明し、`closureClosed`{.Agda} は閉包の場合である。七つはどれも同じ議論に基づく。要素を鍵として分解し、そのタグを読み、論理式自身の閉包がすでに含むものを `byTag`{.Agda} に返してもらう。したがって、論理式の部分式の閉包は、各鍵とともに、その鍵の構成子が要求する直接の部分式の鍵も含む。
<!--/-->
