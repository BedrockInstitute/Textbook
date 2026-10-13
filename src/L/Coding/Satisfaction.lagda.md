```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Satisfaction by recursion on formulas
<!--zh-->
# 沿公式递归构造满足关系
<!--ja-->
# 論理式上の再帰による充足関係
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter defines, by recursion on a formula, the set `Sat`{.Agda} of environments over a constructible set that satisfy the formula, cutting it by separation from the set of all environments of the right length. It states the membership condition of `Sat`{.Agda} for each of the ten formula constructors, with the atoms and falsity handled directly and each compound formula determined by the sets of its immediate subformulas. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章沿公式递归地定义 `Sat`{.Agda}，即某个可构造集合上满足该公式的环境之集，它由分离公理从相应长度的全体环境之集中截出。本章对公式的十种构造子分别陈述 `Sat`{.Agda} 的成员条件：原子公式与假直接处理，复合公式则由其直接子公式的集合决定。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は論理式に関する再帰で、構成可能集合上でその論理式を充足する環境の集合 `Sat`{.Agda} を定義する。この集合は、適切な長さの全環境の集合から分出公理によって切り出される。論理式の十種の構成子のそれぞれについて `Sat`{.Agda} の所属条件を述べる。原子論理式と矛盾は直接扱い、複合論理式はその直接の部分式の集合によって定まる。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.Satisfaction {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; con; var; Formula
        ; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ )
open import V.Constructions {ℓ} Ω♯r using ( #_ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; _⊨̃_ )
open import L.Axioms.Full {ℓ} ds Ω♯r using ( hasSeparationL )
open import L.Coding.Model {ℓ} Ω♯r using ( appAt; appAt-adequate )
open import L.Coding.Expressions {ℓ} Ω♯r using ( consAtL; nn )
open import L.Coding.EnvironmentSet {ℓ} ds Ω♯r using ( envSet )
```

<!--en-->
## Describing satisfaction inside the model

The set of environments that satisfy a formula must be an element of the constructible universe, so it is obtained by separation, and separation needs a formula of the object language that describes the environments to keep. For each formula `φ`{.Agda} of the metatheory we write such a description, a formula with one free variable standing for the environment. The recursion is on `φ`{.Agda} itself, a formula of the metatheory. Agda can inspect it, so the description of a compound formula may name the sets produced for its immediate subformulas as constants, and the object language never quantifies over codes of formulas. For the same reason a term is visibly a variable or a constant, and reading its value is a matter of these two cases.
<!--zh-->
## 在模型内部描述满足关系

满足某条公式的环境之集必须是可构造宇宙的元素，所以它由分离公理得到，而分离需要一条对象语言的公式来描述要保留哪些环境。对元理论中的每条公式 `φ`{.Agda}，我们写出这样的描述，它是带一个自由变元的公式，该变元代表环境。递归作用于 `φ`{.Agda} 本身，它是元理论中的公式。Agda 可以检查它的结构，所以复合公式的描述可以把其直接子公式所产生的集合当作常元来命名，对象语言无需对公式的码量化。同样的原因使一个项显然要么是变元，要么是常元，读取它的值就只需处理这两种情形。
<!--ja-->
## モデルの内部で充足を記述する

論理式を充足する環境の集合は構成可能宇宙の要素でなければならないので、分出によって得られ、分出には残す環境を記述する対象言語の論理式が要る。メタ理論の各論理式 `φ`{.Agda} に対して、そのような記述を書く。それは自由変数を一つもつ論理式で、その変数が環境を表す。再帰は `φ`{.Agda} 自身に関するもので、`φ`{.Agda} はメタ理論の論理式である。Agda はそれを検査できるので、複合論理式の記述は、直接の部分式に対して作った集合を定数として名指してよく、対象言語が論理式の符号を量化することはない。同じ理由で、項は明らかに変数か定数であり、その値を読むにはこの二つの場合を扱えばよい。
<!--/-->

<!--en-->
Descriptions are formulas over the carrier `S`{.Agda} of the constructible structure, whose membership is `_∈ˢ_`{.Agda}. The membership of the hierarchy is `_∈ᵗ_`{.Agda}, and satisfaction in the constructible universe is written `_⊨̃_`{.Agda}, the shared satisfaction relation imported from `L.Constructible`{.Agda}.
<!--zh-->
描述是可构造结构的载体 `S`{.Agda} 上的公式，该结构的成员关系是 `_∈ˢ_`{.Agda}。[层级]{.term-ref #hierarchy}的成员关系是 `_∈ᵗ_`{.Agda}，可构造宇宙中的满足关系记作 `_⊨̃_`{.Agda}，即从 `L.Constructible`{.Agda} 导入的共用满足关系。
<!--ja-->
記述は構成可能構造の台 `S`{.Agda} 上の論理式であり、その構造の所属は `_∈ˢ_`{.Agda} である。階層の所属は `_∈ᵗ_`{.Agda}、構成可能宇宙での充足関係は `_⊨̃_`{.Agda} と書き、これは `L.Constructible`{.Agda} から取り込む共有の充足関係である。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
## Reading a term in an environment

A description must say that a term has a given value in an environment. The environment is a set, the graph of pairs of an index with its value, sitting at a position of the context. A constant has itself as its value. A variable `var i`{.Agda} has the value `v`{.Agda} when the pair of the numeral of `i`{.Agda} and `v`{.Agda} belongs to the graph. The numeral of `i`{.Agda} as an element of the constructible structure is `nn (toℕ i)`{.Agda}, where `nn`{.Agda}, from the chapter on formula expressions, pairs the numeral `# k`{.Agda} with the proof that it is constructible.
<!--zh-->
## 在环境中读取项

描述必须说明一个项在某个环境中取给定的值。环境是一个集合，即「下标与其取值」之对的图，位于语境的某个位置。常元的值就是它自己。变元 `var i`{.Agda} 取值 `v`{.Agda}，当且仅当 `i`{.Agda} 的数码与 `v`{.Agda} 所成的对属于这个图。`i`{.Agda} 的数码作为可构造结构的元素，是 `nn (toℕ i)`{.Agda}；这里公式表达式那一章的 `nn`{.Agda} 把数码 `# k`{.Agda} 与它可构造的证明配成对。
<!--ja-->
## 環境で項を読む

記述は、項が環境で与えられた値をとることを述べなければならない。環境は集合であり、添字とその値の対のグラフで、文脈のある位置にある。定数の値はそれ自身である。変数 `var i`{.Agda} が値 `v`{.Agda} をとるのは、`i`{.Agda} の数項と `v`{.Agda} の対がグラフに属するときである。`i`{.Agda} の数項を構成可能構造の要素として表したものが `nn (toℕ i)`{.Agda} である。ここで論理式表現の章の `nn`{.Agda} は、数項 `# k`{.Agda} とその構成可能性の証明を組にする。
<!--/-->

<!--en-->
**Definition** (`tmIs`{.Agda}) The formula `tmIs t v e`{.Agda} says that the term `t`{.Agda} has, in the environment at position `e`{.Agda}, the value at position `v`{.Agda}. For a variable it is an existential: some `x`{.Agda} equals the numeral of the index, and the pair of `x`{.Agda} and the value belongs to the graph, as `appAt`{.Agda} reads it. The numeral enters through a bound variable because `appAt`{.Agda} takes positions of the context, not terms. For a constant the value position is identified with the constant.
<!--zh-->
**定义** (`tmIs`{.Agda}) 公式 `tmIs t v e`{.Agda} 说，项 `t`{.Agda} 在位置 `e`{.Agda} 处的环境中，取位置 `v`{.Agda} 处的值。对变元，它是一个存在命题：某个 `x`{.Agda} 等于下标的数码，并且 `x`{.Agda} 与该值所成的对属于这个图，对的读法由 `appAt`{.Agda} 给出。数码经由一个约束变元进入，因为 `appAt`{.Agda} 接受的是语境中的位置，而不是项。对常元，值的位置就与该常元等同。
<!--ja-->
**定義** (`tmIs`{.Agda}) 論理式 `tmIs t v e`{.Agda} は、項 `t`{.Agda} が、位置 `e`{.Agda} の環境で、位置 `v`{.Agda} の値をとることを述べる。変数の場合は存在命題であり、ある `x`{.Agda} が添字の数項に等しく、`x`{.Agda} とその値の対がグラフに属する。その読み方は `appAt`{.Agda} が与える。数項が束縛変数を通して入るのは、`appAt`{.Agda} が項ではなく文脈の位置を受け取るからである。定数の場合は、値の位置がその定数と同一視される。
<!--/-->

```agda
tmIs : ∀ {n m} → Term S n → Fin m → Fin m → Formula S m
tmIs (var i) v e =
  ∃̇ ((var zero ≐ con (nn (toℕ i))) ∧̇ appAt (suc e) zero (suc v))
tmIs (con c) v e = var v ≐ con c
```

<!--en-->
The formula is faithful to the membership it expresses, in both directions.

**Lemma** (`tmIs-var-in`{.Agda}) If the pair of the numeral of `i`{.Agda} and the set at position `v`{.Agda} belongs to the set at position `e`{.Agda}, then the environment `γ`{.Agda} satisfies `tmIs (var i) v e`{.Agda}.
<!--zh-->
这条公式在两个方向上都忠实于它所表达的成员关系。

**引理** (`tmIs-var-in`{.Agda}) 若 `i`{.Agda} 的数码与位置 `v`{.Agda} 处的集合所成的对属于位置 `e`{.Agda} 处的集合，则环境 `γ`{.Agda} 满足 `tmIs (var i) v e`{.Agda}。
<!--ja-->
この論理式は、表現する所属に両方向で忠実である。

**補題** (`tmIs-var-in`{.Agda}) `i`{.Agda} の数項と位置 `v`{.Agda} の集合の対が位置 `e`{.Agda} の集合に属するなら、環境 `γ`{.Agda} は `tmIs (var i) v e`{.Agda} を満たす。
<!--/-->

```agda
tmIs-var-in : ∀ {n m} (i : Fin n) (γ : Vec S m) (v e : Fin m)
            → pr (# (toℕ i)) ((lookup v γ) .fst) ∈ᵗ (lookup e γ) .fst
            → ⟨ γ ⊨̃ tmIs {n} (var i) v e ⟩♯
```

<!--en-->
**Proof** The witness is the numeral itself, and the equation with the numeral is `refl`{.Agda}. The membership of the pair is carried to the clause of `appAt`{.Agda} over the extended environment by the adequacy theorem `appAt-adequate`{.Agda}, read in reverse.
<!--zh-->
**证明** 见证就是数码本身，与数码的等式是 `refl`{.Agda}。该对的成员关系由充分性定理 `appAt-adequate`{.Agda} 反向读取，被送到扩张后环境上 `appAt`{.Agda} 的子句。
<!--ja-->
**証明** 証人は数項そのものであり、数項との等式は `refl`{.Agda} である。対の所属は、妥当性定理 `appAt-adequate`{.Agda} を逆向きに読むことで、拡張した環境上の `appAt`{.Agda} の節へ運ばれる。
<!--/-->

```agda
tmIs-var-in i γ v e h = ∣ nn (toℕ i)
  , ( refl
    , subst ⟨_⟩♯ (sym (appAt-adequate (suc e) zero (suc v) (nn (toℕ i) ∷ γ))) h ) ∣♯
```

<!--en-->
**Lemma** (`tmIs-var-out`{.Agda}) Conversely, if `γ`{.Agda} satisfies `tmIs (var i) v e`{.Agda}, then the pair of the numeral of `i`{.Agda} and the set at position `v`{.Agda} belongs to the set at position `e`{.Agda}.
<!--zh-->
**引理** (`tmIs-var-out`{.Agda}) 反过来，若 `γ`{.Agda} 满足 `tmIs (var i) v e`{.Agda}，则 `i`{.Agda} 的数码与位置 `v`{.Agda} 处的集合所成的对属于位置 `e`{.Agda} 处的集合。
<!--ja-->
**補題** (`tmIs-var-out`{.Agda}) 逆に、`γ`{.Agda} が `tmIs (var i) v e`{.Agda} を満たすなら、`i`{.Agda} の数項と位置 `v`{.Agda} の集合の対は位置 `e`{.Agda} の集合に属する。
<!--/-->

```agda
tmIs-var-out : ∀ {n m} (i : Fin n) (γ : Vec S m) (v e : Fin m)
             → ⟨ γ ⊨̃ tmIs {n} (var i) v e ⟩♯
             → pr (# (toℕ i)) ((lookup v γ) .fst) ∈ᵗ (lookup e γ) .fst
```

<!--en-->
**Proof** The goal is a membership, a null proposition, so `recΩ`{.Agda} opens the sheaf existential. The witness `x`{.Agda} equals the numeral by the equation `qx`{.Agda}, and `appAt-adequate`{.Agda} turns the clause over the extended environment into the membership of the pair of `x`{.Agda}. Rewriting `x`{.Agda} to the numeral along `qx`{.Agda} gives the claim.
<!--zh-->
**证明** 目标是一个成员关系，它是零化命题，所以 `recΩ`{.Agda} 可以打开层化存在量化。见证 `x`{.Agda} 由等式 `qx`{.Agda} 等于数码，`appAt-adequate`{.Agda} 把扩张后环境上的子句变成 `x`{.Agda} 所成的对的成员关系。沿 `qx`{.Agda} 把 `x`{.Agda} 改写成数码，即得结论。
<!--ja-->
**証明** ゴールは所属で零化命題なので、`recΩ`{.Agda} が層化存在量化を開く。証人 `x`{.Agda} は等式 `qx`{.Agda} により数項に等しく、`appAt-adequate`{.Agda} が拡張した環境上の節を `x`{.Agda} の対の所属に変える。`qx`{.Agda} に沿って `x`{.Agda} を数項に書き換えれば主張が得られる。
<!--/-->

```agda
tmIs-var-out i γ v e = recΩ
  (pr (# (toℕ i)) ((lookup v γ) .fst) ∈ (lookup e γ) .fst)
  (λ { (x , (qx , m)) →
    subst (λ w → pr w ((lookup v γ) .fst) ∈ᵗ (lookup e γ) .fst) qx
      (subst ⟨_⟩♯ (appAt-adequate (suc e) zero (suc v) (x ∷ γ)) m) })
```

<!--en-->
## Separation as a tool

Every satisfaction set is the separation of the set of environments by a description. We record separation once, as an opaque operation `sep`{.Agda} that produces the subset from a set and a one-variable formula, together with its specification. Both are private, since the sets built below are the only users of separation here.
<!--zh-->
## 作为工具的分离

每个满足集都是用一个描述，对环境之集作分离而得。我们把分离一次性记录下来：不透明的运算 `sep`{.Agda} 由一个集合和一条单变元公式产生子集，并附上它的规约。两者都是私有的，因为这里只有下面构造的集合用到分离。
<!--ja-->
## 道具としての分出

充足を表す集合はどれも、環境の集合を記述で分出したものである。分出を一度だけ記録する。集合と一変数の論理式から部分集合を作る不透明な操作 `sep`{.Agda} と、その規定である。どちらも非公開で、ここで分出を用いるのは以下で作る集合だけである。
<!--/-->

<!--en-->
**Construction** (`sep`{.Agda}) The separation of `a`{.Agda} by `φ`{.Agda} is the set given by `hasSeparationL`{.Agda} for the formula `φ`{.Agda}, which has one free variable.
<!--zh-->
**构造** (`sep`{.Agda}) `a`{.Agda} 被 `φ`{.Agda} 分离所得，是 `hasSeparationL`{.Agda} 对带一个自由变元的公式 `φ`{.Agda} 给出的集合。
<!--ja-->
**構成** (`sep`{.Agda}) `a`{.Agda} を `φ`{.Agda} で分出したものは、自由変数を一つもつ論理式 `φ`{.Agda} に対して `hasSeparationL`{.Agda} が与える集合である。
<!--/-->

```agda
private
  opaque
    sep : (a : S) → Formula S 1 → S
    sep a φ = hasSeparationL a φ .fst .fst
```

<!--en-->
**Lemma** (`sep-mem`{.Agda}) An element belongs to the separation exactly when it belongs to `a`{.Agda} and satisfies `φ`{.Agda}. This is the whole content of separation.
<!--zh-->
**引理** (`sep-mem`{.Agda}) 一个元素属于这个分离，当且仅当它属于 `a`{.Agda} 并且满足 `φ`{.Agda}。这就是分离的全部内容。
<!--ja-->
**補題** (`sep-mem`{.Agda}) 要素が分出に属するのは、それが `a`{.Agda} に属し、かつ `φ`{.Agda} を満たすときであり、そのときに限る。これが分出のすべての内容である。
<!--/-->

```agda
    sep-mem : (a : S) (φ : Formula S 1) (x : S)
            → (x ∈ˢ sep a φ) ≡ ((x ∈ˢ a) ∧̃ ((x ∷ []) ⊨̃ φ))
    sep-mem a φ = hasSeparationL a φ .fst .snd
```

<!--en-->
## The satisfaction set of a formula

Fix a constructible set `B`{.Agda}, the base of the structure in which satisfaction is read. For a formula `φ`{.Agda} with `n`{.Agda} free variables we define the description `cond φ`{.Agda}, a formula with one free variable, and the satisfaction set `Sat φ`{.Agda} as the separation of the environments of length `n`{.Agda} over `B`{.Agda} by this description. The two are defined together: the description of a compound formula names the sets `Sat`{.Agda} of its subformulas, so the signature of `cond`{.Agda} is given first and its clauses follow `Sat`{.Agda}.
<!--zh-->
## 公式的满足集

固定可构造集合 `B`{.Agda}，它是读取满足关系的结构的基集。对含 `n`{.Agda} 个自由变元的公式 `φ`{.Agda}，我们定义描述 `cond φ`{.Agda}，它是带一个自由变元的公式；再定义满足集 `Sat φ`{.Agda}，它是用这个描述去分离取值于 `B`{.Agda}、长度为 `n`{.Agda} 的环境之集所得。两者一起定义：复合公式的描述要命名其子公式的集合 `Sat`{.Agda}，所以先给出 `cond`{.Agda} 的签名，其子句跟在 `Sat`{.Agda} 之后。
<!--ja-->
## 論理式の充足集合

構成可能集合 `B`{.Agda} を固定する。これは充足を読む構造の基底集合である。自由変数を `n`{.Agda} 個もつ論理式 `φ`{.Agda} に対して、記述 `cond φ`{.Agda} と充足集合 `Sat φ`{.Agda} を定義する。記述は自由変数を一つもつ論理式で、充足集合は、`B`{.Agda} 上の長さ `n`{.Agda} の環境の集合をこの記述で分出したものである。二つは一緒に定義される。複合論理式の記述はその部分式の集合 `Sat`{.Agda} を名指すので、`cond`{.Agda} の型を先に与え、その節は `Sat`{.Agda} の後に続ける。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`cond`{.Agda}) The description of a formula `φ`{.Agda} is a formula of the object language with one free variable, the candidate environment. Its clauses follow the definition of `Sat`{.Agda}.
<!--zh-->
**构造** (`cond`{.Agda}) 公式 `φ`{.Agda} 的描述是对象语言的一条公式，带一个自由变元，即候选环境。它的子句跟在 `Sat`{.Agda} 的定义之后。
<!--ja-->
**構成** (`cond`{.Agda}) 論理式 `φ`{.Agda} の記述は、対象言語の論理式で、自由変数を一つ、すなわち候補の環境をもつ。その節は `Sat`{.Agda} の定義の後に続く。
<!--/-->

```agda
  cond : ∀ {n} → Formula S n → Formula S 1
```

<!--en-->
**Definition** (`Sat`{.Agda}) The satisfaction set of `φ`{.Agda} is the separation of `envSet B n`{.Agda}, the set of environments of length `n`{.Agda} over `B`{.Agda}, by the description `cond φ`{.Agda}.
<!--zh-->
**定义** (`Sat`{.Agda}) `φ`{.Agda} 的满足集，是用描述 `cond φ`{.Agda} 分离 `envSet B n`{.Agda} (取值于 `B`{.Agda}、长度为 `n`{.Agda} 的环境之集) 所得。
<!--ja-->
**定義** (`Sat`{.Agda}) `φ`{.Agda} の充足集合は、`B`{.Agda} 上の長さ `n`{.Agda} の環境の集合 `envSet B n`{.Agda} を記述 `cond φ`{.Agda} で分出したものである。
<!--/-->

```agda
  Sat : ∀ {n} → Formula S n → S
  Sat {n} φ = sep (envSet B n) (cond φ)
```

<!--en-->
**Lemma** (`Sat-mem`{.Agda}) An environment belongs to `Sat φ`{.Agda} exactly when it belongs to `envSet B n`{.Agda}, so that it has the right length and values, and satisfies `cond φ`{.Agda}. This is `sep-mem`{.Agda} at the two arguments of the definition.
<!--zh-->
**引理** (`Sat-mem`{.Agda}) 一个环境属于 `Sat φ`{.Agda}，当且仅当它属于 `envSet B n`{.Agda}，即长度与取值合乎要求，并且满足 `cond φ`{.Agda}。这是 `sep-mem`{.Agda} 在定义的两个参数处的情形。
<!--ja-->
**補題** (`Sat-mem`{.Agda}) 環境が `Sat φ`{.Agda} に属するのは、それが `envSet B n`{.Agda} に属して長さと値が適切であり、かつ `cond φ`{.Agda} を満たすときであり、そのときに限る。これは定義の二つの引数での `sep-mem`{.Agda} である。
<!--/-->

```agda
  Sat-mem : ∀ {n} (φ : Formula S n) (x : S)
          → (x ∈ˢ Sat φ) ≡ ((x ∈ˢ envSet B n) ∧̃ ((x ∷ []) ⊨̃ cond φ))
  Sat-mem {n} φ = sep-mem (envSet B n) (cond φ)
```

<!--en-->
In the clauses below the single free variable is `var zero`{.Agda}, the candidate environment. The membership atom introduces two existentials for the values of its terms. The condition says that, in the environment, `t`{.Agda} has the value `v`{.Agda}, `u`{.Agda} has the value `w`{.Agda}, and `v`{.Agda} belongs to `w`{.Agda}. Both values are read by `tmIs`{.Agda} against the environment, which sits at the third position of the context.
<!--zh-->
在下面的子句中，唯一的自由变元是 `var zero`{.Agda}，即候选环境。成员关系原子公式引入两个存在量词，分别对应两个项的值。条件说：在这个环境中，`t`{.Agda} 取值 `v`{.Agda}，`u`{.Agda} 取值 `w`{.Agda}，并且 `v`{.Agda} 属于 `w`{.Agda}。两个值都由 `tmIs`{.Agda} 对照环境读取，环境位于语境的第三个位置。
<!--ja-->
以下の節で、唯一の自由変数は `var zero`{.Agda}、すなわち候補の環境である。所属の原子論理式は、二つの項の値に対応する二つの存在量化子を導入する。条件は、その環境で `t`{.Agda} が値 `v`{.Agda} を、`u`{.Agda} が値 `w`{.Agda} をとり、かつ `v`{.Agda} が `w`{.Agda} に属することを述べる。両方の値は `tmIs`{.Agda} が環境と照らして読み、環境は文脈の三番目の位置にある。
<!--/-->

```agda
  cond (t ∈̇ u) =
    (∃̇ (∃̇ ( tmIs t (suc zero) (suc (suc zero))
          ∧̇ ( tmIs u zero (suc (suc zero))
          ∧̇ (var (suc zero) ∈̇ var zero) ))))
```

<!--en-->
The equality atom has the same shape, with the equality of `v`{.Agda} and `w`{.Agda} in place of membership.
<!--zh-->
等式原子公式形状相同，只是把成员关系换成 `v`{.Agda} 与 `w`{.Agda} 的等式。
<!--ja-->
等式の原子論理式も同じ形で、所属の代わりに `v`{.Agda} と `w`{.Agda} の等しさを置く。
<!--/-->

```agda
  cond (t ≐ u) =
    (∃̇ (∃̇ ( tmIs t (suc zero) (suc (suc zero))
          ∧̇ ( tmIs u zero (suc (suc zero))
          ∧̇ (var (suc zero) ≐ var zero) ))))
```

<!--en-->
A conjunction asks that the environment belong to the satisfaction sets of both operands, and a disjunction that it belong to at least one. The sets are named as constants `con (Sat a)`{.Agda} and `con (Sat b)`{.Agda}.
<!--zh-->
合取要求环境属于两个运算对象的满足集，析取要求它至少属于其中一个。这些集合以常元 `con (Sat a)`{.Agda} 与 `con (Sat b)`{.Agda} 的形式命名。
<!--ja-->
連言は環境が両方のオペランドの充足集合に属することを、選言は少なくとも一方に属することを求める。これらの集合は定数 `con (Sat a)`{.Agda} と `con (Sat b)`{.Agda} として名指される。
<!--/-->

```agda
  cond (a ∧̇ b) =
    ((var zero ∈̇ con (Sat a)) ∧̇ (var zero ∈̇ con (Sat b)))

  cond (a ∨̇ b) =
    ((var zero ∈̇ con (Sat a)) ∨̇ (var zero ∈̇ con (Sat b)))
```

<!--en-->
An implication asks that membership in the satisfaction set of the antecedent imply membership in that of the consequent. Falsity is its own description, since no environment satisfies it.
<!--zh-->
蕴涵要求属于前件的满足集蕴涵属于后件的满足集。假的描述就是假本身，因为没有环境满足它。
<!--ja-->
含意は、前件の充足集合への所属が後件の充足集合への所属を含意することを求める。矛盾の記述は矛盾そのものである。どの環境もそれを充足しないからである。
<!--/-->

```agda
  cond (a ⇒̇ b) =
    ((var zero ∈̇ con (Sat a)) ⇒̇ (var zero ∈̇ con (Sat b)))

  cond ⊥̇ = ⊥̇
```

<!--en-->
The existential quantifier ranges over the base: some element `x`{.Agda} of `B`{.Agda} and some set `e'`{.Agda} such that `e'`{.Agda} is the environment extended by `x`{.Agda}, as `consAtL`{.Agda} reads it, and `e'`{.Agda} belongs to the satisfaction set of the body. The environment of the body is `e'`{.Agda}, which has one more entry than the candidate.
<!--zh-->
存在量词的范围是基集：存在 `B`{.Agda} 的某个元素 `x`{.Agda} 和某个集合 `e'`{.Agda}，使 `e'`{.Agda} 是环境添加 `x`{.Agda} 之后的扩张 (由 `consAtL`{.Agda} 读取)，并且 `e'`{.Agda} 属于量词体的满足集。量词体所用的环境是 `e'`{.Agda}，它比候选环境多一个分量。
<!--ja-->
存在量化子は基底集合を範囲とする。`B`{.Agda} のある要素 `x`{.Agda} と、ある集合 `e'`{.Agda} があって、`e'`{.Agda} が環境を `x`{.Agda} で拡張したもの (`consAtL`{.Agda} が読む) であり、かつ `e'`{.Agda} が本体の充足集合に属する。本体の環境は `e'`{.Agda} であり、候補の環境より成分が一つ多い。
<!--/-->

```agda
  cond (∃̇ a) =
    (∃̇∈ (con B) (∃̇ ( consAtL zero (suc zero) (suc (suc zero))
                  ∧̇ (var zero ∈̇ con (Sat a)) )))
```

<!--en-->
The universal quantifier is its dual: for every element `x`{.Agda} of `B`{.Agda} and every set `e'`{.Agda} that is the environment extended by `x`{.Agda}, the set `e'`{.Agda} belongs to the satisfaction set of the body.
<!--zh-->
全称量词是它的对偶：对 `B`{.Agda} 的每个元素 `x`{.Agda}，以及每个作为环境添加 `x`{.Agda} 之后的扩张的集合 `e'`{.Agda}，集合 `e'`{.Agda} 都属于量词体的满足集。
<!--ja-->
全称量化子はその双対である。`B`{.Agda} のすべての要素 `x`{.Agda} と、環境を `x`{.Agda} で拡張したものであるすべての集合 `e'`{.Agda} について、`e'`{.Agda} は本体の充足集合に属する。
<!--/-->

```agda
  cond (∀̇ a) =
    (∀̇∈ (con B) (∀̇ ( consAtL zero (suc zero) (suc (suc zero))
                  ⇒̇ (var zero ∈̇ con (Sat a)) )))
```

<!--en-->
A bounded universal quantifier has three layers. First `w`{.Agda} ranges over the values of the bounding term `t`{.Agda}, read by `tmIs`{.Agda}. Then `x`{.Agda} ranges over the elements of `B`{.Agda} that belong to `w`{.Agda}. Finally `e'`{.Agda} ranges over the extensions of the environment by `x`{.Agda}, which must belong to the satisfaction set of the body. The set `w`{.Agda} only carries the bound; the environment of the body is `e'`{.Agda}.
<!--zh-->
有界全称量词有三重嵌套。首先 `w`{.Agda} 取遍界项 `t`{.Agda} 的值 (由 `tmIs`{.Agda} 读取)。然后 `x`{.Agda} 取遍 `B`{.Agda} 中属于 `w`{.Agda} 的元素。最后 `e'`{.Agda} 取遍环境添加 `x`{.Agda} 之后的扩张，它们必须属于量词体的满足集。集合 `w`{.Agda} 只承载界；量词体所用的环境是 `e'`{.Agda}。
<!--ja-->
有界全称量化子は三つの段をもつ。まず `w`{.Agda} が上界の項 `t`{.Agda} の値 (`tmIs`{.Agda} が読む) を動く。次に `x`{.Agda} が `B`{.Agda} の要素のうち `w`{.Agda} に属するものを動く。最後に `e'`{.Agda} が環境を `x`{.Agda} で拡張したものを動き、それらは本体の充足集合に属さなければならない。集合 `w`{.Agda} は上界を担うだけで、本体の環境は `e'`{.Agda} である。
<!--/-->

```agda
  cond (∀̇∈ t a) =
    (∀̇ ( tmIs t zero (suc zero)
      ⇒̇ ∀̇∈ (con B) ( (var zero ∈̇ var (suc zero))
                   ⇒̇ ∀̇ ( consAtL zero (suc zero) (suc (suc (suc zero)))
                       ⇒̇ (var zero ∈̇ con (Sat a)) ) ) ))
```

<!--en-->
The bounded existential quantifier composes the same three layers as an existence statement: some value `w`{.Agda} of the bounding term, some element `x`{.Agda} of `B`{.Agda} belonging to `w`{.Agda}, and some extension `e'`{.Agda} that belongs to the satisfaction set of the body. Both guards, membership in `B`{.Agda} and in `w`{.Agda}, are kept.
<!--zh-->
有界存在量词把同样的三重组合成存在命题：界项的某个值 `w`{.Agda}，`B`{.Agda} 中属于 `w`{.Agda} 的某个元素 `x`{.Agda}，以及属于量词体满足集的某个扩张 `e'`{.Agda}。两道限制，即属于 `B`{.Agda} 与属于 `w`{.Agda}，都保留。
<!--ja-->
有界存在量化子は同じ三つの段を存在命題として組み合わせる。上界の項のある値 `w`{.Agda}、`w`{.Agda} に属する `B`{.Agda} のある要素 `x`{.Agda}、本体の充足集合に属するある拡張 `e'`{.Agda} である。`B`{.Agda} への所属と `w`{.Agda} への所属の二つの制限はどちらも保たれる。
<!--/-->

```agda
  cond (∃̇∈ t a) =
    (∃̇ ( tmIs t zero (suc zero)
      ∧̇ ∃̇∈ (con B) ( (var zero ∈̇ var (suc zero))
                   ∧̇ ∃̇ ( consAtL zero (suc zero) (suc (suc (suc zero)))
                       ∧̇ (var zero ∈̇ con (Sat a)) ) ) ))
```

<!--en-->
## Reading the conditions

The description of an atom or a quantifier nests existential quantifiers, and satisfying it is a sheaf existential whose body is again a sheaf existential. The witnesses are easier to use when they are flat. For each such clause we state the flat record of witnesses as a type, and the two maps between the record and the satisfaction of the description. A map whose name ends in -in, such as `cond∈-in`{.Agda}, passes from the record to satisfaction, and one whose name ends in -out, such as `cond∈-out`{.Agda}, passes back. The clauses of conjunction, disjunction, implication and falsity have no quantifier and need no such reading.
<!--zh-->
## 读取描述

原子公式或量词的描述嵌套着存在量词，满足它就是一个层化存在量化，其内部又是层化存在量化。见证摊平之后更便于使用。对每个这样的子句，我们把见证摊平后的记录陈述为一个类型，并给出记录与描述的满足之间的两个映射。名字以 -in 结尾的映射 (如 `cond∈-in`{.Agda}) 由记录通向满足，以 -out 结尾的映射 (如 `cond∈-out`{.Agda}) 则通回来。合取、析取、蕴涵与假的子句不含量词，不需要这样的读取。
<!--ja-->
## 記述を読む

原子論理式や量化子の記述は存在量化子を入れ子にしており、それを充足することは、本体がまた層化存在量化である層化存在量化である。証人は平らな形のほうが扱いやすい。そのような各節について、平らな証人の記録を型として述べ、記録と記述の充足の間の二つの写像を与える。名前が -in で終わる写像 (`cond∈-in`{.Agda} など) は記録から充足へ、-out で終わる写像 (`cond∈-out`{.Agda} など) は充足から記録へ戻る。連言、選言、含意、矛盾の節には量化子がなく、このような読みは要らない。
<!--/-->

<!--en-->
**Definition** (`CondAtom`{.Agda}) For terms `t`{.Agda} and `u`{.Agda}, a relation `R`{.Agda} between constructible sets and an environment `z`{.Agda}, the record consists of a value `v`{.Agda} of `t`{.Agda}, a value `w`{.Agda} of `u`{.Agda}, both read by `tmIs`{.Agda} against `z`{.Agda}, and a proof of `R v w`{.Agda}. The record has no truncation of its own. The truncation appears in the maps below.
<!--zh-->
**定义** (`CondAtom`{.Agda}) 对项 `t`{.Agda} 与 `u`{.Agda}、可构造集合之间的关系 `R`{.Agda} 以及环境 `z`{.Agda}，该记录由 `t`{.Agda} 的值 `v`{.Agda}、`u`{.Agda} 的值 `w`{.Agda} (二者都由 `tmIs`{.Agda} 对照 `z`{.Agda} 读取) 以及 `R v w`{.Agda} 的证明组成。记录本身不带截断，截断出现在下面的映射中。
<!--ja-->
**定義** (`CondAtom`{.Agda}) 項 `t`{.Agda} と `u`{.Agda}、構成可能集合の間の関係 `R`{.Agda}、環境 `z`{.Agda} に対して、記録は `t`{.Agda} の値 `v`{.Agda}、`u`{.Agda} の値 `w`{.Agda} (どちらも `tmIs`{.Agda} が `z`{.Agda} と照らして読む)、および `R v w`{.Agda} の証明からなる。記録自体には切り詰めがなく、切り詰めは以下の写像に現れる。
<!--/-->

```agda
  CondAtom : ∀ {n} → Term S n → Term S n
           → (S → S → Type (ℓ-suc ℓ)) → S → Type (ℓ-suc ℓ)
  CondAtom t u R z = Σ[ v ∶ S ] (Σ[ w ∶ S ]
    (⟨ (w ∷ v ∷ z ∷ []) ⊨̃ tmIs t (suc zero) (suc (suc zero)) ⟩♯
     × (⟨ (w ∷ v ∷ z ∷ []) ⊨̃ tmIs u zero (suc (suc zero)) ⟩♯ × R v w)))
```

<!--en-->
**Lemma** (`cond∈-in`{.Agda}) A sheaf existential of a membership record gives satisfaction of the description of `t ∈̇ u`{.Agda}. The map `map♯`{.Agda} regroups the flat witnesses into the nested ones that the two quantifiers expect.
<!--zh-->
**引理** (`cond∈-in`{.Agda}) 成员关系记录的层化存在量化，给出 `t ∈̇ u`{.Agda} 的描述的满足。映射 `map♯`{.Agda} 把摊平的见证重新分组成两个量词所期望的嵌套见证。
<!--ja-->
**補題** (`cond∈-in`{.Agda}) 所属の記録の層化存在量化は、`t ∈̇ u`{.Agda} の記述の充足を与える。写像 `map♯`{.Agda} が、平らな証人を二つの量化子が期待する入れ子の証人へ組み替える。
<!--/-->

```agda
  cond∈-in : ∀ {n} (t u : Term S n) (z : S)
           → ∥ CondAtom t u (λ v w → v .fst ∈ᵗ w .fst) z ∥♯[ ℓ ]
           → ⟨ (z ∷ []) ⊨̃ cond (t ∈̇ u) ⟩♯
  cond∈-in t u z = map♯ (λ { (v , (w , r)) → v , ∣ w , r ∣♯ })
```

<!--en-->
**Lemma** (`cond∈-out`{.Agda}) Conversely, satisfying the description of `t ∈̇ u`{.Agda} gives a sheaf existential of a membership record. The outer existential is opened by `bind♯`{.Agda}, the inner one by `map♯`{.Agda}, and the result stays inside a sheaf existential throughout.
<!--zh-->
**引理** (`cond∈-out`{.Agda}) 反过来，满足 `t ∈̇ u`{.Agda} 的描述，给出成员关系记录的层化存在量化。外层存在量化由 `bind♯`{.Agda} 打开，内层由 `map♯`{.Agda} 打开，结果始终留在层化存在量化之内。
<!--ja-->
**補題** (`cond∈-out`{.Agda}) 逆に、`t ∈̇ u`{.Agda} の記述を充足することは、所属の記録の層化存在量化を与える。外側の存在量化は `bind♯`{.Agda} が、内側は `map♯`{.Agda} が開き、結果は終始層化存在量化の中にとどまる。
<!--/-->

```agda
  cond∈-out : ∀ {n} (t u : Term S n) (z : S)
            → ⟨ (z ∷ []) ⊨̃ cond (t ∈̇ u) ⟩♯
            → ∥ CondAtom t u (λ v w → v .fst ∈ᵗ w .fst) z ∥♯[ ℓ ]
  cond∈-out t u z h = bind♯ h
    (λ { (v , hv) → map♯ (λ { (w , r) → v , (w , r) }) hv })
```

<!--en-->
**Lemma** (`cond≐-in`{.Agda}) For the equality atom the record carries the equality of the underlying sets of `v`{.Agda} and `w`{.Agda}. The map into satisfaction is the one for membership.
<!--zh-->
**引理** (`cond≐-in`{.Agda}) 对等式原子公式，记录带有 `v`{.Agda} 与 `w`{.Agda} 的[底层]{.gloss}集合的等式。通向满足的映射与成员关系情形相同。
<!--ja-->
**補題** (`cond≐-in`{.Agda}) 等式の原子論理式では、記録は `v`{.Agda} と `w`{.Agda} の基礎の集合の等式を担う。充足への写像は所属の場合と同じである。
<!--/-->

```agda
  cond≐-in : ∀ {n} (t u : Term S n) (z : S)
           → ∥ CondAtom t u (λ v w → v .fst ≡ w .fst) z ∥♯[ ℓ ]
           → ⟨ (z ∷ []) ⊨̃ cond (t ≐ u) ⟩♯
  cond≐-in t u z = map♯ (λ { (v , (w , r)) → v , ∣ w , r ∣♯ })
```

<!--en-->
**Lemma** (`cond≐-out`{.Agda}) The map back is likewise the one for membership, with the relation exchanged.
<!--zh-->
**引理** (`cond≐-out`{.Agda}) 通回来的映射同样是成员关系情形的映射，只是换了关系。
<!--ja-->
**補題** (`cond≐-out`{.Agda}) 戻る写像も所属の場合と同じで、関係だけが入れ替わる。
<!--/-->

```agda
  cond≐-out : ∀ {n} (t u : Term S n) (z : S)
            → ⟨ (z ∷ []) ⊨̃ cond (t ≐ u) ⟩♯
            → ∥ CondAtom t u (λ v w → v .fst ≡ w .fst) z ∥♯[ ℓ ]
  cond≐-out t u z h = bind♯ h
    (λ { (v , hv) → map♯ (λ { (w , r) → v , (w , r) }) hv })
```

<!--en-->
**Definition** (`CondQuant`{.Agda}) For a body `a`{.Agda} and an environment `z`{.Agda}, the record of the quantifiers consists of an element `x`{.Agda} of `B`{.Agda}, a set `e'`{.Agda} that `consAtL`{.Agda} reads as `z`{.Agda} extended by `x`{.Agda}, and the membership of `e'`{.Agda} in the satisfaction set of `a`{.Agda}.
<!--zh-->
**定义** (`CondQuant`{.Agda}) 对量词体 `a`{.Agda} 和环境 `z`{.Agda}，量词的记录由 `B`{.Agda} 的元素 `x`{.Agda}、被 `consAtL`{.Agda} 读作 `z`{.Agda} 添加 `x`{.Agda} 之后的扩张的集合 `e'`{.Agda}，以及 `e'`{.Agda} 属于 `a`{.Agda} 的满足集组成。
<!--ja-->
**定義** (`CondQuant`{.Agda}) 本体 `a`{.Agda} と環境 `z`{.Agda} に対して、量化子の記録は、`B`{.Agda} の要素 `x`{.Agda}、`consAtL`{.Agda} が `z`{.Agda} を `x`{.Agda} で拡張したものと読む集合 `e'`{.Agda}、および `e'`{.Agda} の `a`{.Agda} の充足集合への所属からなる。
<!--/-->

```agda
  CondQuant : ∀ {n} → Formula S (suc n) → S → Type (ℓ-suc ℓ)
  CondQuant a z = Σ[ x ∶ S ] (x .fst ∈ᵗ B .fst
    × (Σ[ e' ∶ S ] (⟨ (e' ∷ x ∷ z ∷ []) ⊨̃ consAtL zero (suc zero) (suc (suc zero)) ⟩♯
                    × e' .fst ∈ᵗ (Sat a) .fst)))
```

<!--en-->
**Lemma** (`cond∃-in`{.Agda}) A sheaf existential of a record gives satisfaction of the description of `∃̇ a`{.Agda}. The map `map♯`{.Agda} folds the extension into the witness of the inner existential.
<!--zh-->
**引理** (`cond∃-in`{.Agda}) 记录的层化存在量化，给出 `∃̇ a`{.Agda} 的描述的满足。映射 `map♯`{.Agda} 把扩张折进内层存在量化的见证中。
<!--ja-->
**補題** (`cond∃-in`{.Agda}) 記録の層化存在量化は、`∃̇ a`{.Agda} の記述の充足を与える。写像 `map♯`{.Agda} が拡張を内側の存在量化の証人に畳み込む。
<!--/-->

```agda
  cond∃-in : ∀ {n} (a : Formula S (suc n)) (z : S)
           → ∥ CondQuant a z ∥♯[ ℓ ] → ⟨ (z ∷ []) ⊨̃ cond (∃̇ a) ⟩♯
  cond∃-in a z = map♯ (λ { (x , (x∈ , (e' , r))) → x , (x∈ , ∣ e' , r ∣♯) })
```

<!--en-->
**Lemma** (`cond∃-out`{.Agda}) Conversely, satisfying the description of `∃̇ a`{.Agda} gives a sheaf existential of a record, by opening the two nested existentials in turn. Both goals are sheaf existentials, so the openings are allowed.
<!--zh-->
**引理** (`cond∃-out`{.Agda}) 反过来，满足 `∃̇ a`{.Agda} 的描述，依次打开两个嵌套的存在量化，便得到记录的层化存在量化。两个目标都是层化存在量化，所以这样打开是允许的。
<!--ja-->
**補題** (`cond∃-out`{.Agda}) 逆に、`∃̇ a`{.Agda} の記述を充足することは、入れ子の二つの存在量化を順に開くことで、記録の層化存在量化を与える。ゴールはどちらも層化存在量化なので、開くことは許される。
<!--/-->

```agda
  cond∃-out : ∀ {n} (a : Formula S (suc n)) (z : S)
            → ⟨ (z ∷ []) ⊨̃ cond (∃̇ a) ⟩♯ → ∥ CondQuant a z ∥♯[ ℓ ]
  cond∃-out a z h = bind♯ h
    (λ { (x , (x∈ , hv)) → map♯ (λ { (e' , r) → x , (x∈ , (e' , r)) }) hv })
```

<!--en-->
**Lemma** (`cond∀-in`{.Agda}) For the universal quantifier no existential occurs, and satisfaction of the description is a function. Given a function that sends each element `x`{.Agda} of `B`{.Agda} and each extension `e'`{.Agda} of `z`{.Agda} by `x`{.Agda} to the membership of `e'`{.Agda} in the satisfaction set of `a`{.Agda}, the environment `z`{.Agda} satisfies the description of `∀̇ a`{.Agda}.
<!--zh-->
**引理** (`cond∀-in`{.Agda}) 对全称量词，没有存在量词出现，描述的满足就是一个函数。给定一个函数，把 `B`{.Agda} 的每个元素 `x`{.Agda} 以及 `z`{.Agda} 添加 `x`{.Agda} 之后的每个扩张 `e'`{.Agda}，送到 `e'`{.Agda} 属于 `a`{.Agda} 的满足集这一成员关系，环境 `z`{.Agda} 就满足 `∀̇ a`{.Agda} 的描述。
<!--ja-->
**補題** (`cond∀-in`{.Agda}) 全称量化子には存在量化子が現れず、記述の充足は関数である。`B`{.Agda} の各要素 `x`{.Agda} と、`z`{.Agda} を `x`{.Agda} で拡張した各 `e'`{.Agda} を、`e'`{.Agda} の `a`{.Agda} の充足集合への所属へ送る関数が与えられると、環境 `z`{.Agda} は `∀̇ a`{.Agda} の記述を充足する。
<!--/-->

```agda
  cond∀-in : ∀ {n} (a : Formula S (suc n)) (z : S)
           → ((x e' : S) → x .fst ∈ᵗ B .fst
              → ⟨ (e' ∷ x ∷ z ∷ []) ⊨̃ consAtL zero (suc zero) (suc (suc zero)) ⟩♯
              → e' .fst ∈ᵗ (Sat a) .fst)
           → ⟨ (z ∷ []) ⊨̃ cond (∀̇ a) ⟩♯
```

<!--en-->
**Proof** The function is the description itself with its arguments in the order the quantifiers expect.
<!--zh-->
**证明** 这个函数就是描述本身，只是参数按量词所期望的次序排列。
<!--ja-->
**証明** この関数は記述そのものであり、引数を量化子が期待する順に並べるだけである。
<!--/-->

```agda
  cond∀-in a z k x x∈ e' hc = k x e' x∈ hc
```

<!--en-->
**Lemma** (`cond∀-out`{.Agda}) Conversely, satisfying the description of `∀̇ a`{.Agda} gives that function.
<!--zh-->
**引理** (`cond∀-out`{.Agda}) 反过来，满足 `∀̇ a`{.Agda} 的描述，给出这个函数。
<!--ja-->
**補題** (`cond∀-out`{.Agda}) 逆に、`∀̇ a`{.Agda} の記述を充足することは、その関数を与える。
<!--/-->

```agda
  cond∀-out : ∀ {n} (a : Formula S (suc n)) (z : S)
            → ⟨ (z ∷ []) ⊨̃ cond (∀̇ a) ⟩♯
            → ((x e' : S) → x .fst ∈ᵗ B .fst
               → ⟨ (e' ∷ x ∷ z ∷ []) ⊨̃ consAtL zero (suc zero) (suc (suc zero)) ⟩♯
               → e' .fst ∈ᵗ (Sat a) .fst)
```

<!--en-->
**Proof** No truncation occurs in either direction. A universal statement is verified by supplying its verifier, and both maps only reorder the arguments.
<!--zh-->
**证明** 两个方向都不出现截断。全称命题通过提供它的验证者来验证，两个映射都只是重排参数。
<!--ja-->
**証明** どちらの方向にも切り詰めは現れない。全称命題はその検証者を与えることで検証され、二つの写像は引数を並べ替えるだけである。
<!--/-->

```agda
  cond∀-out a z h x e' x∈ hc = h x x∈ e' hc
```

<!--en-->
**Definition** (`CondBnd`{.Agda}) For the bounded quantifiers, the inner record belongs to a value `w`{.Agda} of the bounding term. It consists of an element `x`{.Agda} of `B`{.Agda} that also belongs to `w`{.Agda}, a set `e'`{.Agda} that `consAtL`{.Agda} reads as `z`{.Agda} extended by `x`{.Agda}, and the membership of `e'`{.Agda} in the satisfaction set of `a`{.Agda}.
<!--zh-->
**定义** (`CondBnd`{.Agda}) 对有界量词，内层记录属于界项的一个值 `w`{.Agda}。它由 `B`{.Agda} 中也属于 `w`{.Agda} 的元素 `x`{.Agda}、被 `consAtL`{.Agda} 读作 `z`{.Agda} 添加 `x`{.Agda} 之后的扩张的集合 `e'`{.Agda}，以及 `e'`{.Agda} 属于 `a`{.Agda} 的满足集组成。
<!--ja-->
**定義** (`CondBnd`{.Agda}) 有界量化子では、内側の記録は上界の項の値 `w`{.Agda} に属する。それは、`w`{.Agda} にも属する `B`{.Agda} の要素 `x`{.Agda}、`consAtL`{.Agda} が `z`{.Agda} を `x`{.Agda} で拡張したものと読む集合 `e'`{.Agda}、および `e'`{.Agda} の `a`{.Agda} の充足集合への所属からなる。
<!--/-->

```agda
  CondBnd : ∀ {n} → Formula S (suc n) → S → S → Type (ℓ-suc ℓ)
  CondBnd a z w = Σ[ x ∶ S ] ((x .fst ∈ᵗ B .fst × x .fst ∈ᵗ w .fst)
    × (Σ[ e' ∶ S ]
        (⟨ (e' ∷ x ∷ w ∷ z ∷ []) ⊨̃ consAtL zero (suc zero) (suc (suc (suc zero))) ⟩♯
         × e' .fst ∈ᵗ (Sat a) .fst)))
```

<!--en-->
**Lemma** (`cond∃∈-in`{.Agda}) A sheaf existential over a value `w`{.Agda} of the bounding term, read by `tmIs`{.Agda} and paired with a sheaf existential of `CondBnd a z w`{.Agda}, gives satisfaction of the description of `∃̇∈ t a`{.Agda}.
<!--zh-->
**引理** (`cond∃∈-in`{.Agda}) 对界项的值 `w`{.Agda} (由 `tmIs`{.Agda} 读取) 的层化存在量化，连同 `CondBnd a z w`{.Agda} 的层化存在量化，给出 `∃̇∈ t a`{.Agda} 的描述的满足。
<!--ja-->
**補題** (`cond∃∈-in`{.Agda}) 上界の項の値 `w`{.Agda} (`tmIs`{.Agda} が読む) についての層化存在量化と、`CondBnd a z w`{.Agda} の層化存在量化から、`∃̇∈ t a`{.Agda} の記述の充足が得られる。
<!--/-->

```agda
  cond∃∈-in : ∀ {n} (t : Term S n) (a : Formula S (suc n)) (z : S)
            → ∥ (Σ[ w ∶ S ] (⟨ (w ∷ z ∷ []) ⊨̃ tmIs t zero (suc zero) ⟩♯
                             × ∥ CondBnd a z w ∥♯[ ℓ ])) ∥♯[ ℓ ]
            → ⟨ (z ∷ []) ⊨̃ cond (∃̇∈ t a) ⟩♯
```

<!--en-->
**Proof** The outer `map♯`{.Agda} eliminates the existential over `w`{.Agda}, and the nested `map♯`{.Agda} eliminates the one over `CondBnd`{.Agda}, folding the element and the extension into the existential quantifier of the description. Both goals are sheaf existentials, so both eliminations are allowed.
<!--zh-->
**证明** 外层的 `map♯`{.Agda} 消去关于 `w`{.Agda} 的存在量化，嵌套的 `map♯`{.Agda} 消去关于 `CondBnd`{.Agda} 的存在量化，把元素和扩张折进描述的存在量词中。两个目标都是层化存在量化，所以两次消去都是允许的。
<!--ja-->
**証明** 外側の `map♯`{.Agda} が `w`{.Agda} についての存在量化を除去し、入れ子の `map♯`{.Agda} が `CondBnd`{.Agda} についてのものを除去して、要素と拡張を記述の存在量化子に畳み込む。ゴールはどちらも層化存在量化なので、二つの除去は許される。
<!--/-->

```agda
  cond∃∈-in t a z = map♯
    (λ { (w , (hw , hx)) → w , (hw , map♯
      (λ { (x , ((x∈B , x∈w) , (e' , r))) → x , (x∈B , (x∈w , ∣ e' , r ∣♯)) })
      hx) })
```

<!--en-->
**Lemma** (`cond∃∈-out`{.Agda}) Conversely, satisfying the description of `∃̇∈ t a`{.Agda} gives the same two-layer sheaf existential: the value `w`{.Agda} of the bound on the outside, and inside it the sheaf existential of the record `CondBnd a z w`{.Agda}.
<!--zh-->
**引理** (`cond∃∈-out`{.Agda}) 反过来，满足 `∃̇∈ t a`{.Agda} 的描述，给出同样的双重层化存在量化：外层是界的值 `w`{.Agda}，其内是记录 `CondBnd a z w`{.Agda} 的层化存在量化。
<!--ja-->
**補題** (`cond∃∈-out`{.Agda}) 逆に、`∃̇∈ t a`{.Agda} の記述を充足することは、同じ二重の層化存在量化を与える。外側が上界の値 `w`{.Agda}、その内側が記録 `CondBnd a z w`{.Agda} の層化存在量化である。
<!--/-->

```agda
  cond∃∈-out : ∀ {n} (t : Term S n) (a : Formula S (suc n)) (z : S)
             → ⟨ (z ∷ []) ⊨̃ cond (∃̇∈ t a) ⟩♯
             → ∥ (Σ[ w ∶ S ] (⟨ (w ∷ z ∷ []) ⊨̃ tmIs t zero (suc zero) ⟩♯
                              × ∥ CondBnd a z w ∥♯[ ℓ ])) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The two layers are unfolded in turn with `bind♯`{.Agda}, and the result is repacked as a sheaf existential. The goal is a sheaf existential, so the unfolding is allowed.
<!--zh-->
**证明** 依次用 `bind♯`{.Agda} 展开两重，再把结果重新包装成层化存在量化。目标是层化存在量化，所以这样展开是允许的。
<!--ja-->
**証明** 二つの段を `bind♯`{.Agda} で順に展開し、結果を層化存在量化として包み直す。ゴールは層化存在量化なので、展開は許される。
<!--/-->

```agda
  cond∃∈-out t a z h = bind♯ h
    (λ { (w , (hw , hx)) → ∣ w , (hw , bind♯ hx
      (λ { (x , (x∈B , (x∈w , hv))) → map♯
        (λ { (e' , r) → x , ((x∈B , x∈w) , (e' , r)) }) hv })) ∣♯ })
```

<!--en-->
**Lemma** (`cond∀∈-in`{.Agda}) The bounded universal quantifier has a function as its description, over the three layers. Given a function that sends each value `w`{.Agda} of the bounding term, each element `x`{.Agda} of `B`{.Agda} belonging to `w`{.Agda}, and each extension `e'`{.Agda} of the environment by `x`{.Agda} to the membership of `e'`{.Agda} in the satisfaction set of the body, the environment `z`{.Agda} satisfies the description of `∀̇∈ t a`{.Agda}.
<!--zh-->
**引理** (`cond∀∈-in`{.Agda}) 有界全称量词的描述是一个跨三重的函数。给定一个函数，把界项的每个值 `w`{.Agda}、`B`{.Agda} 中属于 `w`{.Agda} 的每个元素 `x`{.Agda}，以及环境添加 `x`{.Agda} 之后的每个扩张 `e'`{.Agda}，送到 `e'`{.Agda} 属于量词体满足集这一成员关系，环境 `z`{.Agda} 就满足 `∀̇∈ t a`{.Agda} 的描述。
<!--ja-->
**補題** (`cond∀∈-in`{.Agda}) 有界全称量化子の記述は、三つの段にわたる関数である。上界の項の各値 `w`{.Agda}、`w`{.Agda} に属する `B`{.Agda} の各要素 `x`{.Agda}、環境を `x`{.Agda} で拡張した各 `e'`{.Agda} を、`e'`{.Agda} の本体の充足集合への所属へ送る関数が与えられると、環境 `z`{.Agda} は `∀̇∈ t a`{.Agda} の記述を充足する。
<!--/-->

```agda
  cond∀∈-in : ∀ {n} (t : Term S n) (a : Formula S (suc n)) (z : S)
            → ((w : S) → ⟨ (w ∷ z ∷ []) ⊨̃ tmIs t zero (suc zero) ⟩♯
               → (x e' : S) → x .fst ∈ᵗ B .fst → x .fst ∈ᵗ w .fst
```

<!--en-->
The extension `e'`{.Agda} is recognized by `consAtL`{.Agda} in the environment `e' ∷ x ∷ w ∷ z ∷ []`{.Agda}. Its positions zero, one and three hold `e'`{.Agda}, `x`{.Agda} and `z`{.Agda}, so the condition says that `e'`{.Agda} is the environment `z`{.Agda} extended by `x`{.Agda}.
<!--zh-->
扩张 `e'`{.Agda} 由 `consAtL`{.Agda} 在环境 `e' ∷ x ∷ w ∷ z ∷ []`{.Agda} 中识别。它的位置零、一、三分别存放 `e'`{.Agda}、`x`{.Agda} 与 `z`{.Agda}，所以该条件说 `e'`{.Agda} 是环境 `z`{.Agda} 添加 `x`{.Agda} 之后的扩张。
<!--ja-->
拡張 `e'`{.Agda} は、環境 `e' ∷ x ∷ w ∷ z ∷ []`{.Agda} で `consAtL`{.Agda} によって認識される。その位置零、一、三には `e'`{.Agda}、`x`{.Agda}、`z`{.Agda} があるので、この条件は `e'`{.Agda} が環境 `z`{.Agda} を `x`{.Agda} で拡張したものであることを述べる。
<!--/-->

```agda
               → ⟨ (e' ∷ x ∷ w ∷ z ∷ [])
                    ⊨̃ consAtL zero (suc zero) (suc (suc (suc zero))) ⟩♯
               → e' .fst ∈ᵗ (Sat a) .fst)
            → ⟨ (z ∷ []) ⊨̃ cond (∀̇∈ t a) ⟩♯
```

<!--en-->
**Proof** The function is supplied layer by layer, for the value, for the element and for the extension, and the description takes the same arguments in the order the quantifiers expect.
<!--zh-->
**证明** 这个函数一重一重地给出：先给值，再给元素，最后给扩张；描述按量词所期望的次序取同样的参数。
<!--ja-->
**証明** 関数は段ごとに、値、要素、拡張の順に与えられ、記述は量化子が期待する順序で同じ引数を取る。
<!--/-->

```agda
  cond∀∈-in t a z k w hw x x∈B x∈w e' hc = k w hw x e' x∈B x∈w hc
```

<!--en-->
**Lemma** (`cond∀∈-out`{.Agda}) Conversely, satisfying the description of `∀̇∈ t a`{.Agda} gives that function.
<!--zh-->
**引理** (`cond∀∈-out`{.Agda}) 反过来，满足 `∀̇∈ t a`{.Agda} 的描述，给出这个函数。
<!--ja-->
**補題** (`cond∀∈-out`{.Agda}) 逆に、`∀̇∈ t a`{.Agda} の記述を充足することは、その関数を与える。
<!--/-->

```agda
  cond∀∈-out : ∀ {n} (t : Term S n) (a : Formula S (suc n)) (z : S)
             → ⟨ (z ∷ []) ⊨̃ cond (∀̇∈ t a) ⟩♯
             → ((w : S) → ⟨ (w ∷ z ∷ []) ⊨̃ tmIs t zero (suc zero) ⟩♯
```

<!--en-->
The values `w`{.Agda} of the bounding term are recognized by `tmIs`{.Agda}, and the extension again by `consAtL`{.Agda}, exactly as in the hypothesis of `cond∀∈-in`{.Agda}.
<!--zh-->
界项的值 `w`{.Agda} 由 `tmIs`{.Agda} 识别，扩张同样由 `consAtL`{.Agda} 识别，与 `cond∀∈-in`{.Agda} 的假设完全相同。
<!--ja-->
上界の項の値 `w`{.Agda} は `tmIs`{.Agda} で、拡張はやはり `consAtL`{.Agda} で認識される。`cond∀∈-in`{.Agda} の仮定とまったく同じである。
<!--/-->

```agda
                → (x e' : S) → x .fst ∈ᵗ B .fst → x .fst ∈ᵗ w .fst
                → ⟨ (e' ∷ x ∷ w ∷ z ∷ [])
                     ⊨̃ consAtL zero (suc zero) (suc (suc (suc zero))) ⟩♯
                → e' .fst ∈ᵗ (Sat a) .fst)
```

<!--en-->
**Proof** As for the unbounded quantifier, no truncation occurs. The description is read back through the three quantifiers, supplying the value, the element and the extension in turn.
<!--zh-->
**证明** 与无界量词一样，不出现截断。把描述穿过三个量词读回，依次供给值、元素和扩张。
<!--ja-->
**証明** 非有界の量化子と同様に、切り詰めは現れない。記述を三つの量化子を通して読み戻し、値、要素、拡張を順に与える。
<!--/-->

```agda
  cond∀∈-out t a z h w hw x e' x∈B x∈w hc = h w hw x x∈B x∈w e' hc
```

</div>
</details>

<!--en-->
## Recap

The satisfaction set `Sat φ`{.Agda} of a formula is the separation of the set of environments of the right length by the description `cond φ`{.Agda}, and `Sat-mem`{.Agda} records the two requirements. The description has one clause for each of the ten constructors. The atoms read their terms with `tmIs`{.Agda}, the connectives name the sets of their operands as constants, and the quantifiers range over the base with extensions read by `consAtL`{.Agda}. For the atoms and quantifiers, the pairs `cond∈-in`{.Agda} and `cond∈-out`{.Agda}, `cond∃-in`{.Agda} and `cond∃-out`{.Agda}, and their analogues give the witnesses of the description in flat form. Thus for every formula the membership of an environment in `Sat φ`{.Agda} unfolds, constructor by constructor, into a statement about the sets of its subformulas. The next chapter proves by induction on the formula that this membership is satisfaction in the structure whose elements are those of the base set.
<!--zh-->
## 小结

公式的满足集 `Sat φ`{.Agda} 是用描述 `cond φ`{.Agda} 去分离相应长度的环境之集所得，`Sat-mem`{.Agda} 记录了其中的两项要求。描述对十个构造子各有一条子句。原子公式用 `tmIs`{.Agda} 读取它们的项，联结词把运算对象的集合当作常元来命名，量词则在基集上取值，扩张由 `consAtL`{.Agda} 读取。对原子公式与量词，成对的 `cond∈-in`{.Agda} 与 `cond∈-out`{.Agda}、`cond∃-in`{.Agda} 与 `cond∃-out`{.Agda}，以及它们的类似物，把描述的见证以摊平的形式给出。因此对每条公式，环境属于 `Sat φ`{.Agda} 这件事，逐个构造子地展开为关于其子公式的集合的陈述。下一章对公式归纳，证明这种成员关系就是在以基集的元素为元素的结构中的满足关系。
<!--ja-->
## まとめ

論理式の充足集合 `Sat φ`{.Agda} は、適切な長さの環境の集合を記述 `cond φ`{.Agda} で分出したものであり、`Sat-mem`{.Agda} はその二つの要求を記録する。記述には十の構成子のそれぞれに一つの節がある。原子論理式は `tmIs`{.Agda} で項を読み、結合子はオペランドの集合を定数として名指し、量化子は基底集合を動いて、拡張は `consAtL`{.Agda} が読む。原子論理式と量化子については、対 `cond∈-in`{.Agda} と `cond∈-out`{.Agda}、`cond∃-in`{.Agda} と `cond∃-out`{.Agda}、およびそれらに類するものが、記述の証人を平らな形で与える。したがって、どの論理式についても、環境が `Sat φ`{.Agda} に属することは、構成子ごとに、その部分式の集合についての主張に展開される。次の章は論理式に関する帰納法で、この所属が基底集合の要素を要素とする構造での充足であることを証明する。
<!--/-->
