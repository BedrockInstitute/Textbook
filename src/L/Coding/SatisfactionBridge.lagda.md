```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# From recursive satisfaction to internal satisfaction
<!--zh-->
# 从递归满足到内部满足
<!--ja-->
# 再帰的充足から内部充足へ
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter proves by induction on the formula, in ten cases, that an environment belongs to `Sat`{.Agda} exactly when the corresponding assignment satisfies the formula in the structure whose elements are the members of the base set (`Sat-spec`{.Agda}). As a consequence the sets `Sat`{.Agda} cut out exactly the definable subsets of the base set (`defSet-Sat`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章对公式作归纳，分十种情形证明：一个环境属于 `Sat`{.Agda}，当且仅当相应的赋值在以基集的成员为元素的结构中满足该公式 (`Sat-spec`{.Agda})。由此，集合 `Sat`{.Agda} 恰好截出基集的可定义子集 (`defSet-Sat`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は論理式に関する帰納法により、十の場合に分けて、環境が `Sat`{.Agda} に属することは、対応する割当てが、基底集合の要素を要素とする構造で論理式を充足することとちょうど同値であると証明する (`Sat-spec`{.Agda})。その帰結として、集合 `Sat`{.Agda} は基底集合の定義可能部分集合をちょうど切り出す (`defSet-Sat`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.SatisfactionBridge {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; con; var; Formula
        ; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo; mapFo-comp )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; PathΩ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( #_ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL-trans; _⊨_ )
open import L.Definability {ℓ} Ω♯r using ( module DefOf )
open import L.Coding.Environment {ℓ} Ω♯r using ( env; cons; lookup-spec )
open import L.Coding.Expressions {ℓ} Ω♯r using ( consAtL; consAtL-adequate )
open import L.Coding.EnvironmentSet {ℓ} ds Ω♯r
  using ( Ix; envS; envSet; envSet-in; envSet-out )
open import L.Coding.Satisfaction {ℓ} ds Ω♯r
  using ( tmIs; tmIs-var-in; tmIs-var-out; cond; Sat; Sat-mem
        ; cond∈-in; cond∈-out; cond≐-in; cond≐-out
        ; cond∃-in; cond∃-out; cond∀-in; cond∀-out
        ; cond∃∈-in; cond∃∈-out; cond∀∈-in; cond∀∈-out )
```

<!--en-->
## Two descriptions of one truth condition

For a constructible set `B`{.Agda}, the set `Sat B φ`{.Agda} collects the coded environments that satisfy `φ`{.Agda}, but its membership condition `cond B φ`{.Agda} is itself a formula about codes. It is assembled from `tmIs`{.Agda}, `consAtL`{.Agda} and the sets `Sat B`{.Agda} of the subformulas, and it never mentions the structure that `φ`{.Agda} is supposed to describe. On the semantic side that structure is the set of members of `B`{.Agda}, with membership and equality inherited from the hierarchy, and an assignment satisfies `φ`{.Agda} in the ordinary way. The bridge shows that the two descriptions agree.

Both descriptions are truth values, that is, null propositions, so agreement is an equation between truth values, and by `hProp♯≡`{.Agda} it suffices to prove an implication in each direction. The elements of the carrier `S`{.Agda} of the constructible universe `𝒮ʟ`{.Agda} are sets together with a proof of constructibility. We write `x ∈ˢ y`{.Agda} for their membership as a truth value and `x ∈ᵗ y`{.Agda} for membership in the hierarchy. The connectives on truth values, `_∧̃_`{.Agda}, `_∨̃_`{.Agda} and `_⇒̃_`{.Agda}, come from `Connectives`{.Agda}.
<!--zh-->
## 同一条真值条件的两种描述

对可构造集合 `B`{.Agda}，集合 `Sat B φ`{.Agda} 收集满足 `φ`{.Agda} 的被编码环境，但它的成员关系条件 `cond B φ`{.Agda} 本身是一条关于码的公式。这条公式由 `tmIs`{.Agda}、`consAtL`{.Agda} 以及各子公式的集合 `Sat B`{.Agda} 拼成，从不提及 `φ`{.Agda} 本应描述的那个结构。语义一侧的结构是 `B`{.Agda} 的成员所成之集，成员关系与相等继承自累积层级，赋值按通常方式满足 `φ`{.Agda}。本章的桥梁证明这两种描述一致。

两种描述都是真值，即零化命题，所以一致就是真值之间的等式，由 `hProp♯≡`{.Agda} 只需在两个方向上各证一个蕴涵。可构造宇宙 `𝒮ʟ`{.Agda} 的载体 `S`{.Agda} 的元素是带有可构造性证明的集合。我们用 `x ∈ˢ y`{.Agda} 表示它们作为真值的成员关系，用 `x ∈ᵗ y`{.Agda} 表示累积层级中的成员关系。真值上的联结词 `_∧̃_`{.Agda}、`_∨̃_`{.Agda} 与 `_⇒̃_`{.Agda} 取自 `Connectives`{.Agda}。
<!--ja-->
## 一つの真理条件の二つの記述

構成可能集合 `B`{.Agda} に対し、集合 `Sat B φ`{.Agda} は `φ`{.Agda} を充足する符号化された環境を集めるが、その帰属条件 `cond B φ`{.Agda} はそれ自体が符号についての論理式である。それは `tmIs`{.Agda}、`consAtL`{.Agda} と各部分式の集合 `Sat B`{.Agda} から組み立てられ、`φ`{.Agda} が記述するはずの構造には一切触れない。意味の側の構造は `B`{.Agda} の要素からなる集合であり、帰属関係と等号は階層から引き継がれ、割当てが通常の仕方で `φ`{.Agda} を充足する。この橋は二つの記述が一致することを示す。

どちらの記述も真理値、すなわち零化命題なので、一致とは真理値の間の等式であり、`hProp♯≡`{.Agda} によって各向きの含意を示せば足りる。構成可能宇宙 `𝒮ʟ`{.Agda} の台 `S`{.Agda} の要素は、構成可能性の証明を伴う集合である。それらの真理値としての帰属関係を `x ∈ˢ y`{.Agda} と書き、階層での帰属関係を `x ∈ᵗ y`{.Agda} と書く。真理値の上の結合子 `_∧̃_`{.Agda}、`_∨̃_`{.Agda}、`_⇒̃_`{.Agda} は `Connectives`{.Agda} による。
<!--/-->

```agda
open import Cubical.Foundations.Prelude using ( funExt⁻ )
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
The formulas `cond B φ`{.Agda} are read by `_⊨_`{.Agda}, satisfaction in the constructible universe, where the quantifiers range over all constructible sets. It is the generic semantics instantiated at the transitive class of constructible sets, the shared instance of `L.Constructible`{.Agda}.
<!--zh-->
公式 `cond B φ`{.Agda} 由 `_⊨_`{.Agda} 读出，它是可构造宇宙中的满足关系，其量词取遍所有可构造集合。它是在可构造集合的传递类上实例化的泛型语义，即 `L.Constructible`{.Agda} 的共用实例。
<!--ja-->
論理式 `cond B φ`{.Agda} は `_⊨_`{.Agda} で読まれる。これは構成可能宇宙での充足関係であり、量化子はすべての構成可能集合を走る。これは構成可能集合の推移的クラスで具体化した汎用の意味論であり、`L.Constructible`{.Agda} の共有の実例である。
<!--/-->

<!--en-->
## The structure on the members of a base set

From here on `B : S`{.Agda} is fixed, and everything up to the end of the chapter lies in the module that this parameter opens. The fold below declares it.
<!--zh-->
## 基集成员上的结构

从这里起 `B : S`{.Agda} 固定，直到本章结束的一切都位于这个参数所打开的模块中。下面的折叠块声明了它。
<!--ja-->
## 基底集合の要素の上の構造

ここから `B : S`{.Agda} を固定し、章の終わりまでのすべてはこの引数が開くモジュールの中にある。次の折りたたみがそれを宣言する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`DB`{.Agda} `SemB`{.Agda})

- `DB`{.Agda} The module `DefOf`{.Agda} applied to the underlying set of `B`{.Agda}. Its carrier `DB.SM`{.Agda} consists of the sets that come with a proof of membership in `B`{.Agda}, and `DB.𝒮M`{.Agda} interprets membership and equality as the hierarchy does.
- `SemB`{.Agda} Ordinary first-order semantics over this structure, with the identity as constant interpretation. It supplies the inner satisfaction `_⊨ᴮ_`{.Agda} and term evaluation `⟦_⟧ᴮ`{.Agda}.

The relations `_⊨ᴮ_`{.Agda} and `⟦_⟧ᴮ`{.Agda} are the very ones used to define `DB.defSet`{.Agda}, so the semantic end of the bridge and the definable subsets of `B`{.Agda} share one structure. Its quantifiers range over `DB.SM`{.Agda}, so an unbounded quantifier is already confined to `B`{.Agda}.
<!--zh-->
**构造** (`DB`{.Agda} `SemB`{.Agda})

- `DB`{.Agda} 把模块 `DefOf`{.Agda} 作用于 `B`{.Agda} 的[底层]{.gloss}集合。它的载体 `DB.SM`{.Agda} 由附带「属于 `B`{.Agda}」的证明的集合构成，`DB.𝒮M`{.Agda} 对成员关系与相等的解释与累积层级相同。
- `SemB`{.Agda} 在这个结构上做通常的一阶语义，取恒等映射作常元解释，得到内部满足关系 `_⊨ᴮ_`{.Agda} 与词项求值 `⟦_⟧ᴮ`{.Agda}。

关系 `_⊨ᴮ_`{.Agda} 与 `⟦_⟧ᴮ`{.Agda} 正是定义 `DB.defSet`{.Agda} 所用的关系，所以桥梁的语义一端与 `B`{.Agda} 的可定义子集共用同一个结构。它的量词取遍 `DB.SM`{.Agda}，因此无界量词本来就限制在 `B`{.Agda} 之内。
<!--ja-->
**構成** (`DB`{.Agda} `SemB`{.Agda})

- `DB`{.Agda} モジュール `DefOf`{.Agda} を `B`{.Agda} の基礎となる集合に適用したもの。その台 `DB.SM`{.Agda} は `B`{.Agda} に属する証明を伴う集合からなり、`DB.𝒮M`{.Agda} は帰属関係と等号を階層と同じに解釈する。
- `SemB`{.Agda} この構造の上の通常の一階の意味論で、定数解釈は恒等写像である。内部の充足関係 `_⊨ᴮ_`{.Agda} と項の評価 `⟦_⟧ᴮ`{.Agda} を与える。

関係 `_⊨ᴮ_`{.Agda} と `⟦_⟧ᴮ`{.Agda} は `DB.defSet`{.Agda} の定義に使われる関係そのものなので、橋の意味側の端と `B`{.Agda} の定義可能部分集合は一つの構造を共有する。その量化子は `DB.SM`{.Agda} を走るので、非有界量化子は初めから `B`{.Agda} に限られている。
<!--/-->

```agda
  module DB = DefOf (B .fst)
  module SemB = FOL.Semantics DB.𝒮M (sheafTruth DB.SM)
  open SemB.At DB.SM id using () renaming ( _⊨_ to _⊨ᴮ_ ; ⟦_⟧ to ⟦_⟧ᴮ )
```

<!--en-->
**Definition** (`intoL`{.Agda}) An element of `DB.SM`{.Agda} is a set `x .fst`{.Agda} together with a proof that it belongs to `B`{.Agda}. Since `B`{.Agda} is constructible and the class of constructible sets is transitive, `x .fst`{.Agda} is constructible as well. The map `intoL`{.Agda} keeps the underlying set and supplies this certificate, which turns an inner element into an element of the carrier `S`{.Agda}. No closure of `B`{.Agda} under membership is used.
<!--zh-->
**定义** (`intoL`{.Agda}) `DB.SM`{.Agda} 的元素是一个集合 `x .fst`{.Agda} 连同它属于 `B`{.Agda} 的证明。因为 `B`{.Agda} 可构造而可构造集合类是传递的，`x .fst`{.Agda} 也可构造。映射 `intoL`{.Agda} 保持[底层]{.gloss}集合，并补上这份证书，把内部元素变成载体 `S`{.Agda} 的元素。这里没有用到 `B`{.Agda} 对成员关系的封闭性。
<!--ja-->
**定義** (`intoL`{.Agda}) `DB.SM`{.Agda} の要素は、集合 `x .fst`{.Agda} と、それが `B`{.Agda} に属する証明の組である。`B`{.Agda} は構成可能で、構成可能集合のクラスは推移的なので、`x .fst`{.Agda} も構成可能である。写像 `intoL`{.Agda} は基礎となる集合を保ったままこの証明書を補い、内部の要素を台 `S`{.Agda} の要素にする。`B`{.Agda} が帰属関係について閉じていることは使わない。
<!--/-->

```agda
  intoL : DB.SM → S
  intoL x = x .fst , isL-trans {x = B .fst} {y = x .fst} (x .snd) (B .snd)
```

<!--en-->
**Definition** (`asConst`{.Agda}) A member of `B`{.Agda} may also be named by an index `m`{.Agda} of its presentation `⟪ B .fst ⟫`{.Agda}. The element `DB.ι m`{.Agda} packages that member with its membership proof, and `intoL`{.Agda} regards the same set as an element of `S`{.Agda}. Their composite `asConst`{.Agda} is the constant map used when a formula whose constants are indices is read by the host semantics. The maps `DB.ι`{.Agda} and `intoL`{.Agda} play different roles even though their composite preserves the named set.
<!--zh-->
**定义** (`asConst`{.Agda}) `B`{.Agda} 的成员也可以由它的呈现 `⟪ B .fst ⟫`{.Agda} 的下标 `m`{.Agda} 来命名。元素 `DB.ι m`{.Agda} 把该成员与它的属于证明打包，`intoL`{.Agda} 再把同一个集合看作 `S`{.Agda} 的元素。它们的复合 `asConst`{.Agda} 是常元映射：以下标为常元的公式要由宿主语义读出时，用的就是它。映射 `DB.ι`{.Agda} 与 `intoL`{.Agda} 的角色不同，尽管它们的复合保持被命名的集合。
<!--ja-->
**定義** (`asConst`{.Agda}) `B`{.Agda} の要素は、その提示 `⟪ B .fst ⟫`{.Agda} の添字 `m`{.Agda} で名指すこともできる。要素 `DB.ι m`{.Agda} はその要素と帰属の証明を一つにまとめ、`intoL`{.Agda} は同じ集合を `S`{.Agda} の要素とみなす。それらの合成 `asConst`{.Agda} は、添字を定数とする論理式をホストの意味論で読むときに使う定数写像である。合成は名指された集合を保つが、`DB.ι`{.Agda} と `intoL`{.Agda} の役割は異なる。
<!--/-->

```agda
  asConst : ⟪ B .fst ⟫ → S
  asConst m = intoL (DB.ι m)
```

<!--en-->
## Coding an inner assignment as an environment

An inner assignment `δ : Vec DB.SM n`{.Agda} stores, at every position, a set together with its membership proof, whereas a coded environment is a single set of the hierarchy: the graph of the assignment, as in the chapter on environments. This section passes from the first to the second and records the equations that the induction below consumes.

**Construction** (`values`{.Agda} `graph`{.Agda})

- `values`{.Agda} The coded environment needs only the sets, so `values δ`{.Agda} projects every entry of `δ`{.Agda} to its first component.
- `graph`{.Agda} The set `graph δ`{.Agda} is the graph of this family: it contains the pair of the numeral of each position with the value there.
<!--zh-->
## 把内部赋值编码为环境

内部赋值 `δ : Vec DB.SM n`{.Agda} 在每个位置存放一个集合及其成员关系证明，而被编码的环境是[层级]{.term-ref #hierarchy}中的单个集合，即赋值的图，如环境一章所述。本节从前者过渡到后者，并记下后面的归纳所要用到的等式。

**构造** (`values`{.Agda} `graph`{.Agda})

- `values`{.Agda} 被编码的环境只需要集合，所以 `values δ`{.Agda} 把 `δ`{.Agda} 的每一项投影到第一分量。
- `graph`{.Agda} 集合 `graph δ`{.Agda} 是这个族的图：它含有每个位置的数码与该位置的取值所成的对。
<!--ja-->
## 内部の割当てを環境として符号化する

内部の割当て `δ : Vec DB.SM n`{.Agda} は各位置に集合とその帰属の証明を保持するが、符号化された環境は階層の単一の集合、すなわち環境の章でのように割当てのグラフである。この節は内部の割当てから符号化された環境へ移り、後の帰納法が使う等式を記録する。

**構成** (`values`{.Agda} `graph`{.Agda})

- `values`{.Agda} 符号化された環境に必要なのは集合だけなので、`values δ`{.Agda} は `δ`{.Agda} の各項を第一成分に射影する。
- `graph`{.Agda} 集合 `graph δ`{.Agda} はこの族のグラフであり、各位置の数項とその位置の値の対を含む。
<!--/-->

```agda
  values : ∀ {n} → Vec DB.SM n → Fin n → V♯
  values δ i = (lookup i δ) .fst

  graph : ∀ {n} → Vec DB.SM n → V♯
  graph δ = env (values δ)
```

<!--en-->
Binding a variable extends an assignment by a new first entry. On families of sets this is `cons (x .fst) (values δ)`{.Agda}, and on inner vectors it is `x ∷ δ`{.Agda}. The equation `cons-values`{.Agda} says that the two agree pointwise: both give `x .fst`{.Agda} at the new first position and the old value at every shifted position. It is used by all four quantifier cases and is kept private because it is only an auxiliary equation.

**Lemma** (`cons-values`{.Agda}) For `x`{.Agda} and `δ`{.Agda}, extending the family `values δ`{.Agda} by `x .fst`{.Agda} gives the family of the extended vector `x ∷ δ`{.Agda}.
<!--zh-->
绑定一个变元，就是给赋值添上新的第一项。对集合的族，这是 `cons (x .fst) (values δ)`{.Agda}；对内部向量，这是 `x ∷ δ`{.Agda}。等式 `cons-values`{.Agda} 说这两者逐点一致：在新的第一个位置都取 `x .fst`{.Agda}，在每个后移的位置都取原来的值。四种量词情形都要用到它，而它只是辅助等式，所以保持私有。

**引理** (`cons-values`{.Agda}) 对 `x`{.Agda} 与 `δ`{.Agda}，用 `x .fst`{.Agda} 扩张族 `values δ`{.Agda}，得到扩张后向量 `x ∷ δ`{.Agda} 的族。
<!--ja-->
変数を束縛することは、割当てに新しい先頭の項を加えることである。集合の族では `cons (x .fst) (values δ)`{.Agda}、内部のベクトルでは `x ∷ δ`{.Agda} である。等式 `cons-values`{.Agda} は、二つが各点で一致すると述べる。どちらも新しい先頭の位置では `x .fst`{.Agda}、ずれた各位置では元の値を与える。四つの量化子の場合のすべてがこれを使い、補助的な等式にすぎないので非公開にしてある。

**補題** (`cons-values`{.Agda}) `x`{.Agda} と `δ`{.Agda} に対し、族 `values δ`{.Agda} を `x .fst`{.Agda} で拡張すると、拡張されたベクトル `x ∷ δ`{.Agda} の族になる。
<!--/-->

```agda
  private
    cons-values : ∀ {n} (x : DB.SM) (δ : Vec DB.SM n)
                → cons (x .fst) (values δ) ≡ values (x ∷ δ)
    cons-values x δ = funExt (λ { zero → refl ; (suc i) → refl })
```

<!--en-->
The coded side must also be able to name the environment of `δ`{.Agda} inside the environment set. The set `envSet B n`{.Agda} is described by index families into the presentation of `B`{.Agda}, so the vector determines such a family. At position `i`{.Agda}, the second component of `lookup i δ`{.Agda} proves that the value belongs to `B`{.Agda}, and `∈-asFiber`{.Agda} turns that proof into an index. Only the membership evidence stored in the vector is used, so nothing is chosen from a truncation.

**Construction** (`index`{.Agda}) The index family of `δ`{.Agda} sends `i`{.Agda} to the index that `∈-asFiber`{.Agda} extracts from the membership proof in `lookup i δ`{.Agda}.
<!--zh-->
编码一侧还须能在环境集内部指称 `δ`{.Agda} 的环境。集合 `envSet B n`{.Agda} 由进入 `B`{.Agda} 的呈现的下标族来描述，所以向量决定这样一个族。在位置 `i`{.Agda}，`lookup i δ`{.Agda} 的第二分量证明该值属于 `B`{.Agda}，`∈-asFiber`{.Agda} 把这个证明变成一个下标。用到的只是向量里存着的成员关系证据，所以没有从截断中做任何选取。

**构造** (`index`{.Agda}) `δ`{.Agda} 的下标族把 `i`{.Agda} 送到 `∈-asFiber`{.Agda} 从 `lookup i δ`{.Agda} 的成员关系证明中取出的下标。
<!--ja-->
符号化の側も、環境集合の中で `δ`{.Agda} の環境を名指せなければならない。集合 `envSet B n`{.Agda} は `B`{.Agda} の提示への添字の族で記述されるので、ベクトルはそのような族を定める。位置 `i`{.Agda} では、`lookup i δ`{.Agda} の第二成分がその値が `B`{.Agda} に属することを証明し、`∈-asFiber`{.Agda} がその証明を添字に変える。使うのはベクトルに保持された帰属の証拠だけなので、切り詰めから何も選ばない。

**構成** (`index`{.Agda}) `δ`{.Agda} の添字の族は、`i`{.Agda} を、`lookup i δ`{.Agda} の帰属の証明から `∈-asFiber`{.Agda} が取り出す添字へ送る。
<!--/-->

```agda
    index : ∀ {n} (δ : Vec DB.SM n) → Ix B n
    index δ i = ∈-asFiber {z = values δ i} {v = B .fst} ((lookup i δ) .snd) .fst
```

<!--en-->
The fibre returns more than an index. It also gives a path from the member presented by the index to the original value, and this is what lets the two families be compared.

**Lemma** (`index-eq`{.Agda}) At every position, the member presented by `index δ i`{.Agda} is the value `values δ i`{.Agda}. Hence the family presented by `index δ`{.Agda} and the family `values δ`{.Agda} agree pointwise.
<!--zh-->
纤维返回的不止一个下标。它还给出一条路径，从该下标所呈现的成员连到原来的值，正是这条路径使两个族可以比较。

**引理** (`index-eq`{.Agda}) 在每个位置，`index δ i`{.Agda} 所呈现的成员就是取值 `values δ i`{.Agda}。因此 `index δ`{.Agda} 所呈现的族与族 `values δ`{.Agda} 逐点一致。
<!--ja-->
ファイバーは添字以上のものを返す。添字が提示する要素から元の値へのパスも与え、これによって二つの族を比較できる。

**補題** (`index-eq`{.Agda}) 各位置で、`index δ i`{.Agda} が提示する要素は値 `values δ i`{.Agda} である。したがって `index δ`{.Agda} が提示する族と族 `values δ`{.Agda} は各点で一致する。
<!--/-->

```agda
    index-eq : ∀ {n} (δ : Vec DB.SM n) (i : Fin n)
             → ⟪ B .fst ⟫↪ (index δ i) ≡ values δ i
    index-eq δ i = ∈-asFiber {z = values δ i} {v = B .fst} ((lookup i δ) .snd) .snd
```

<!--en-->
**Construction** (`envFor`{.Agda}) The canonical environment of `δ`{.Agda} is the element `envS B (index δ)`{.Agda} of the constructible universe built from this index family. It is a particular element of `S`{.Agda}, not a representative chosen from a graph, which is why the quantifier cases can use it as a certified witness.
<!--zh-->
**构造** (`envFor`{.Agda}) `δ`{.Agda} 的典范环境，是由这个下标族构造的可构造宇宙的元素 `envS B (index δ)`{.Agda}。它是 `S`{.Agda} 的一个确定元素，而不是从某个图中选出的代表，所以量词情形可以把它用作有证书的见证。
<!--ja-->
**構成** (`envFor`{.Agda}) `δ`{.Agda} の正準環境は、この添字の族から作られる構成可能宇宙の要素 `envS B (index δ)`{.Agda} である。これはグラフから選んだ代表ではなく `S`{.Agda} の特定の要素なので、量化子の場合はこれを証明書付きの証人として使える。
<!--/-->

```agda
  envFor : ∀ {n} → Vec DB.SM n → S
  envFor δ = envS B (index δ)
```

<!--en-->
**Lemma** (`envFor-graph`{.Agda}) The underlying set of `envFor δ`{.Agda} is `graph δ`{.Agda}. Function extensionality combines the pointwise paths `index-eq δ i`{.Agda} into an equality of the two families of values, and `cong env`{.Agda} turns it into an equality of graphs.
<!--zh-->
**引理** (`envFor-graph`{.Agda}) `envFor δ`{.Agda} 的[底层]{.gloss}集合是 `graph δ`{.Agda}。函数外延性把逐点的路径 `index-eq δ i`{.Agda} 合成两个取值族之间的等式，`cong env`{.Agda} 再把它变成图之间的等式。
<!--ja-->
**補題** (`envFor-graph`{.Agda}) `envFor δ`{.Agda} の基礎となる集合は `graph δ`{.Agda} である。関数外延性が各点のパス `index-eq δ i`{.Agda} を値の二つの族の間の等式にまとめ、`cong env`{.Agda} がそれをグラフの間の等式にする。
<!--/-->

```agda
  envFor-graph : ∀ {n} (δ : Vec DB.SM n) → (envFor δ) .fst ≡ graph δ
  envFor-graph δ = cong env (funExt (index-eq δ))
```

<!--en-->
**Lemma** (`graph-envSet`{.Agda}) Let `z`{.Agda} be an element of `S`{.Agda} whose underlying set is `graph δ`{.Agda}. Then `z`{.Agda} belongs to the environment set `envSet B n`{.Agda}. The canonical environment `envFor δ`{.Agda} belongs to it by `envSet-in`{.Agda}, and the equations `envFor-graph δ`{.Agda} and the hypothesis `q`{.Agda} transport this membership from `envFor δ`{.Agda} to `z`{.Agda}. The converse direction is different in kind: `envSet-out`{.Agda} recovers an index family only under a sheaf existential, so it is postponed to the last section.
<!--zh-->
**引理** (`graph-envSet`{.Agda}) 设 `z`{.Agda} 是 `S`{.Agda} 的元素，其[底层]{.gloss}集合是 `graph δ`{.Agda}。则 `z`{.Agda} 属于环境集 `envSet B n`{.Agda}。典范环境 `envFor δ`{.Agda} 由 `envSet-in`{.Agda} 属于它，等式 `envFor-graph δ`{.Agda} 与假设 `q`{.Agda} 把这个成员关系从 `envFor δ`{.Agda} 传输到 `z`{.Agda}。反方向性质不同：`envSet-out`{.Agda} 只能在层化存在量化之下恢复出下标族，所以留到最后一节。
<!--ja-->
**補題** (`graph-envSet`{.Agda}) `z`{.Agda} を、基礎となる集合が `graph δ`{.Agda} である `S`{.Agda} の要素とする。このとき `z`{.Agda} は環境集合 `envSet B n`{.Agda} に属する。正準環境 `envFor δ`{.Agda} は `envSet-in`{.Agda} によってそれに属し、等式 `envFor-graph δ`{.Agda} と仮定 `q`{.Agda} がこの帰属を `envFor δ`{.Agda} から `z`{.Agda} へ輸送する。逆向きは性質が異なる。`envSet-out`{.Agda} は層化存在量化の下でしか添字の族を復元できないので、最後の節に回す。
<!--/-->

```agda
  graph-envSet : ∀ {n} (δ : Vec DB.SM n) (z : S)
               → z .fst ≡ graph δ → ⟨ z ∈ˢ envSet B n ⟩♯
  graph-envSet {n} δ z q = subst (λ w → w ∈ᵗ (envSet B n) .fst)
    (envFor-graph δ ∙ sym q) (envSet-in B (index δ))
```

<!--en-->
The membership equation `Sat-mem`{.Agda} says that membership in `Sat B φ`{.Agda} is the conjunction of membership in `envSet B n`{.Agda} and satisfaction of `cond B φ`{.Agda}. The graph equation supplies the first conjunct, so the conjunction collapses to its second part.

**Lemma** (`Sat-cond`{.Agda}) For `δ`{.Agda} and `z`{.Agda} with `z .fst ≡ graph δ`{.Agda}, membership of `z`{.Agda} in `Sat B φ`{.Agda} equals satisfaction of the recursive condition `cond B φ`{.Agda} in the environment whose single entry is `z`{.Agda}. This does not yet interpret `φ`{.Agda}. It only removes the common environment requirement, so that the induction can compare the recursive condition with the inner semantics.
<!--zh-->
成员关系等式 `Sat-mem`{.Agda} 说，属于 `Sat B φ`{.Agda} 就是「属于 `envSet B n`{.Agda}」与「满足 `cond B φ`{.Agda}」的合取。图的等式提供了第一个合取支，所以合取就化为它的第二部分。

**引理** (`Sat-cond`{.Agda}) 对满足 `z .fst ≡ graph δ`{.Agda} 的 `δ`{.Agda} 与 `z`{.Agda}，`z`{.Agda} 属于 `Sat B φ`{.Agda}，等于递归条件 `cond B φ`{.Agda} 在唯一一项为 `z`{.Agda} 的环境中被满足。这还没有解释 `φ`{.Agda}，只是去掉了共同的环境要求，使归纳能把递归条件与内部语义相比较。
<!--ja-->
帰属の等式 `Sat-mem`{.Agda} は、`Sat B φ`{.Agda} に属することが、`envSet B n`{.Agda} に属することと `cond B φ`{.Agda} を充足することの連言であると述べる。グラフの等式が第一の連言肢を与えるので、連言は第二の部分に帰着する。

**補題** (`Sat-cond`{.Agda}) `z .fst ≡ graph δ`{.Agda} をみたす `δ`{.Agda} と `z`{.Agda} に対し、`z`{.Agda} が `Sat B φ`{.Agda} に属することは、再帰条件 `cond B φ`{.Agda} が唯一の項が `z`{.Agda} である環境で充足されることに等しい。これはまだ `φ`{.Agda} を解釈していない。共通の環境の要求を取り除くだけで、帰納法が再帰条件を内部の意味論と比較できるようにする。
<!--/-->

```agda
  Sat-cond : ∀ {n} (φ : Formula S n) (δ : Vec DB.SM n) (z : S)
           → z .fst ≡ graph δ
           → (z ∈ˢ Sat B φ) ≡ ((z ∷ []) ⊨ cond B φ)
  Sat-cond φ δ z q =
    Sat-mem B φ z ∙ hProp♯≡ (λ p → p .snd) (λ h → graph-envSet δ z q , h)
```

<!--en-->
## Reading terms and environment extension

The recursive condition does not evaluate terms or extend assignments directly. It asks, through `tmIs`{.Agda} and `consAtL`{.Agda}, whether a slot of an ambient environment `γ`{.Agda} holds the value of a term, or an extension of a graph. Four reading lemmas translate these questions into equations between underlying sets. In each, the slot `ei`{.Agda} or `di`{.Agda} holds the coded environment, whose underlying set is assumed to be `graph δ`{.Agda}.

**Lemma** (`tmIs-out`{.Agda}) Suppose slot `ei`{.Agda} holds `graph δ`{.Agda} and `tmIs (mapTm intoL t) vi ei`{.Agda} is satisfied. Then the set in slot `vi`{.Agda} is the value `(⟦ t ⟧ᴮ δ) .fst`{.Agda} of the term.
<!--zh-->
## 读取词项与环境扩张

递归条件并不直接对词项求值或扩张赋值。它通过 `tmIs`{.Agda} 与 `consAtL`{.Agda} 询问：外围环境 `γ`{.Agda} 的某个槽位是否存着某个词项的值，或是某张图的扩张。四条读引理把这些询问翻译成[底层]{.gloss}集合之间的等式。每一条中，槽位 `ei`{.Agda} 或 `di`{.Agda} 存着被编码的环境，假定其[底层]{.gloss}集合是 `graph δ`{.Agda}。

**引理** (`tmIs-out`{.Agda}) 设槽位 `ei`{.Agda} 存着 `graph δ`{.Agda}，且 `tmIs (mapTm intoL t) vi ei`{.Agda} 被满足。则槽位 `vi`{.Agda} 中的集合就是该词项的值 `(⟦ t ⟧ᴮ δ) .fst`{.Agda}。
<!--ja-->
## 項の読み取りと環境の拡張

再帰条件は項を直接評価することも、割当てを拡張することもしない。`tmIs`{.Agda} と `consAtL`{.Agda} を通して、周囲の環境 `γ`{.Agda} のあるスロットが項の値、あるいはグラフの拡張を保持しているかを問う。四つの読み取りの補題が、これらの問いを基礎となる集合の間の等式に翻訳する。いずれにおいても、スロット `ei`{.Agda} または `di`{.Agda} が符号化された環境を保持し、その基礎となる集合は `graph δ`{.Agda} だと仮定される。

**補題** (`tmIs-out`{.Agda}) スロット `ei`{.Agda} が `graph δ`{.Agda} を保持し、`tmIs (mapTm intoL t) vi ei`{.Agda} が充足されるとする。このときスロット `vi`{.Agda} の集合は項の値 `(⟦ t ⟧ᴮ δ) .fst`{.Agda} である。
<!--/-->

```agda
  tmIs-out : ∀ {n k} (t : Term DB.SM n) (δ : Vec DB.SM n) (γ : Vec S k) (vi ei : Fin k)
           → (lookup ei γ) .fst ≡ graph δ
           → ⟨ γ ⊨ tmIs (mapTm intoL t) vi ei ⟩♯
           → (lookup vi γ) .fst ≡ (⟦ t ⟧ᴮ δ) .fst
```

<!--en-->
**Proof** For a constant, `tmIs`{.Agda} is already the required equation, since relabelling by `intoL`{.Agda} changes only the packaged carrier and not the underlying set. For a variable `i`{.Agda}, `tmIs-var-out`{.Agda} reads satisfaction as membership of the pair of the numeral of `i`{.Agda} and the proposed value in the graph held at `ei`{.Agda}. Transport along `qe`{.Agda} replaces that graph by `graph δ`{.Agda}, and `lookup-spec`{.Agda} turns membership of such a pair into equality with the `i`{.Agda}-th value of `δ`{.Agda}. This is the functionality of the graph, which is exactly the variable case of term evaluation.
<!--zh-->
**证明** 对常元，`tmIs`{.Agda} 本身就是所需的等式，因为用 `intoL`{.Agda} 改名只改变打包的载体，不改变[底层]{.gloss}集合。对变元 `i`{.Agda}，`tmIs-var-out`{.Agda} 把满足关系读作：`i`{.Agda} 的数码与所提议的取值所成的对，属于 `ei`{.Agda} 处的图。沿 `qe`{.Agda} 传输，把该图换成 `graph δ`{.Agda}，再由 `lookup-spec`{.Agda} 把这样的对的成员关系变成与 `δ`{.Agda} 的第 `i`{.Agda} 个取值的相等。这就是图的函数性，也正是词项求值的变元情形。
<!--ja-->
**証明** 定数の場合、`intoL`{.Agda} による改名は包まれた台だけを変え基礎となる集合を変えないので、`tmIs`{.Agda} がそのまま求める等式である。変数 `i`{.Agda} の場合、`tmIs-var-out`{.Agda} は充足を、`i`{.Agda} の数項と提案された値の対が `ei`{.Agda} のグラフに属することとして読む。`qe`{.Agda} に沿った輸送がそのグラフを `graph δ`{.Agda} に置き換え、`lookup-spec`{.Agda} がそのような対の帰属を `δ`{.Agda} の `i`{.Agda} 番目の値との等式に変える。これはグラフの関数性であり、項の評価の変数の場合にほかならない。
<!--/-->

```agda
  tmIs-out (con c) δ γ vi ei qe h = h
  tmIs-out (var i) δ γ vi ei qe h =
    subst ⟨_⟩♯ (lookup-spec (values δ) i ((lookup vi γ) .fst))
      (subst (λ w → pr (# (toℕ i)) ((lookup vi γ) .fst) ∈ᵗ w) qe
        (tmIs-var-out i γ vi ei h))
```

<!--en-->
**Lemma** (`tmIs-in`{.Agda}) The converse constructs the term predicate from the value equation. If slot `ei`{.Agda} holds `graph δ`{.Agda} and the set in slot `vi`{.Agda} is the value of `t`{.Agda} under `δ`{.Agda}, then `tmIs (mapTm intoL t) vi ei`{.Agda} is satisfied. Together with `tmIs-out`{.Agda}, it makes term values available in both directions: the atomic clauses use the pair to compare two evaluated terms, and the bounded quantifier clauses use it to read the value of the bounding term.
<!--zh-->
**引理** (`tmIs-in`{.Agda}) 逆命题由取值等式构造词项谓词。若槽位 `ei`{.Agda} 存着 `graph δ`{.Agda}，且槽位 `vi`{.Agda} 中的集合是 `t`{.Agda} 在 `δ`{.Agda} 下的值，则 `tmIs (mapTm intoL t) vi ei`{.Agda} 被满足。它与 `tmIs-out`{.Agda} 一起，使词项的值在两个方向上都可用：原子子句用这一对比较两个被求值的词项，有界量词子句用它读出界定词项的值。
<!--ja-->
**補題** (`tmIs-in`{.Agda}) 逆は、値の等式から項の述語を構成する。スロット `ei`{.Agda} が `graph δ`{.Agda} を保持し、スロット `vi`{.Agda} の集合が `δ`{.Agda} のもとでの `t`{.Agda} の値であれば、`tmIs (mapTm intoL t) vi ei`{.Agda} は充足される。`tmIs-out`{.Agda} と合わせて、項の値は両方向に使える。原子の節はこの対で二つの評価された項を比較し、有界量化子の節はこれで限定する項の値を読む。
<!--/-->

```agda
  tmIs-in : ∀ {n k} (t : Term DB.SM n) (δ : Vec DB.SM n) (γ : Vec S k) (vi ei : Fin k)
          → (lookup ei γ) .fst ≡ graph δ
          → (lookup vi γ) .fst ≡ (⟦ t ⟧ᴮ δ) .fst
          → ⟨ γ ⊨ tmIs (mapTm intoL t) vi ei ⟩♯
```

<!--en-->
**Proof** The constant case is again immediate, because after relabelling the object-language equation asks for exactly the hypothesis. For a variable, the argument of `tmIs-out`{.Agda} is run backwards. The lemma `lookup-spec`{.Agda} turns the value equation into membership of the keyed pair in `graph δ`{.Agda}, transport along the symmetric graph equation moves it to the graph held at `ei`{.Agda}, and `tmIs-var-in`{.Agda} packages it as satisfaction of the predicate.
<!--zh-->
**证明** 常元情形同样是直接的，因为改名之后对象语言中的等式所要求的正是这个假设。对变元，把 `tmIs-out`{.Agda} 的论证倒过来走。`lookup-spec`{.Agda} 把取值等式变成带键的对属于 `graph δ`{.Agda}，沿对称的图等式传输，把它移到 `ei`{.Agda} 处的图中，`tmIs-var-in`{.Agda} 再把它打包成谓词的满足关系。
<!--ja-->
**証明** 定数の場合はここでも直ちに得られる。改名の後、対象言語の等式が求めるのはまさに仮定だからである。変数の場合は `tmIs-out`{.Agda} の議論を逆にたどる。`lookup-spec`{.Agda} が値の等式を `graph δ`{.Agda} への鍵付きの対の帰属に変え、対称なグラフの等式に沿った輸送がそれを `ei`{.Agda} のグラフに移し、`tmIs-var-in`{.Agda} がそれを述語の充足として包む。
<!--/-->

```agda
  tmIs-in (con c) δ γ vi ei qe q = q
  tmIs-in (var i) δ γ vi ei qe q = tmIs-var-in i γ vi ei
    (subst (λ w → pr (# (toℕ i)) ((lookup vi γ) .fst) ∈ᵗ w) (sym qe)
      (subst ⟨_⟩♯ (sym (lookup-spec (values δ) i ((lookup vi γ) .fst))) q))
```

<!--en-->
**Lemma** (`consAtL-out`{.Agda}) The second pair of readings concerns extension. In `consAtL ei mi di`{.Agda}, slot `di`{.Agda} holds the old graph, slot `mi`{.Agda} the new leading value, and slot `ei`{.Agda} is proposed as the extended graph. If the first two slots hold `graph δ`{.Agda} and `x .fst`{.Agda}, satisfaction of this predicate implies that slot `ei`{.Agda} holds `graph (x ∷ δ)`{.Agda}. This is the equation needed when a quantified formula passes from `δ`{.Agda} to the assignment with one new leading entry.
<!--zh-->
**引理** (`consAtL-out`{.Agda}) 第二对读取涉及扩张。在 `consAtL ei mi di`{.Agda} 中，槽位 `di`{.Agda} 存旧图，槽位 `mi`{.Agda} 存新的首项取值，槽位 `ei`{.Agda} 被提议为扩张后的图。若前两个槽位存着 `graph δ`{.Agda} 与 `x .fst`{.Agda}，则该谓词被满足蕴涵槽位 `ei`{.Agda} 存着 `graph (x ∷ δ)`{.Agda}。量化公式从 `δ`{.Agda} 过渡到多一个首项的赋值时，需要的正是这个等式。
<!--ja-->
**補題** (`consAtL-out`{.Agda}) 二組目の読み取りは拡張に関わる。`consAtL ei mi di`{.Agda} では、スロット `di`{.Agda} が古いグラフ、スロット `mi`{.Agda} が新しい先頭の値を保持し、スロット `ei`{.Agda} が拡張されたグラフとして提案される。最初の二つのスロットが `graph δ`{.Agda} と `x .fst`{.Agda} を保持するなら、この述語の充足はスロット `ei`{.Agda} が `graph (x ∷ δ)`{.Agda} を保持することを含意する。量化された論理式が `δ`{.Agda} から先頭に項を一つ加えた割当てへ移るとき、必要になるのはこの等式である。
<!--/-->

```agda
  consAtL-out : ∀ {n k} (δ : Vec DB.SM n) (x : DB.SM) (γ : Vec S k) (ei mi di : Fin k)
              → (lookup di γ) .fst ≡ graph δ
              → (lookup mi γ) .fst ≡ x .fst
              → ⟨ γ ⊨ consAtL ei mi di ⟩♯
              → (lookup ei γ) .fst ≡ graph (x ∷ δ)
```

<!--en-->
**Proof** The adequacy law `consAtL-adequate`{.Agda} identifies, under the old-graph hypothesis, the satisfaction of the predicate with an equation between the proposed slot and `env (cons ((lookup mi γ) .fst) (values δ))`{.Agda}. The hypothesis `qm`{.Agda} replaces the head by `x .fst`{.Agda}, and `cons-values`{.Agda} identifies the resulting family with the values of `x ∷ δ`{.Agda}. Congruence of `env`{.Agda} gives the announced graph equation. Note that the law yields an equality with the extended graph and no membership statement occurs.
<!--zh-->
**证明** 充分性定律 `consAtL-adequate`{.Agda} 在旧图假设之下，把该谓词的满足关系等同于所提议的槽位与 `env (cons ((lookup mi γ) .fst) (values δ))`{.Agda} 之间的等式。假设 `qm`{.Agda} 把首项换成 `x .fst`{.Agda}，`cons-values`{.Agda} 把所得的族等同于 `x ∷ δ`{.Agda} 的取值族。对 `env`{.Agda} 取同余就得到所宣布的图等式。注意这条定律给出的是与扩张后的图的相等，其中不出现成员关系的陈述。
<!--ja-->
**証明** 妥当性の法則 `consAtL-adequate`{.Agda} は、古いグラフについての仮定のもとで、この述語の充足を、提案されたスロットと `env (cons ((lookup mi γ) .fst) (values δ))`{.Agda} の間の等式と同一視する。仮定 `qm`{.Agda} が先頭を `x .fst`{.Agda} に置き換え、`cons-values`{.Agda} が得られた族を `x ∷ δ`{.Agda} の値の族と同一視する。`env`{.Agda} についての合同が、述べたグラフの等式を与える。この法則は拡張されたグラフとの等式を与えるのであって、帰属の主張は現れないことに注意する。
<!--/-->

```agda
  consAtL-out δ x γ ei mi di qd qm h =
      subst ⟨_⟩♯ (consAtL-adequate ei mi di γ (values δ) qd) h
    ∙ cong env (cong (λ w → cons w (values δ)) qm ∙ cons-values x δ)
```

<!--en-->
**Lemma** (`consAtL-in`{.Agda}) The inward reading assumes all three equations: slot `di`{.Agda} holds `graph δ`{.Agda}, slot `mi`{.Agda} holds `x .fst`{.Agda}, and slot `ei`{.Agda} holds `graph (x ∷ δ)`{.Agda}. From them it constructs satisfaction of `consAtL ei mi di`{.Agda}. This lets each quantifier clause use the canonical environment `envFor (x ∷ δ)`{.Agda} as its certified extension.
<!--zh-->
**引理** (`consAtL-in`{.Agda}) 向内的读取假定三个等式：槽位 `di`{.Agda} 存 `graph δ`{.Agda}，槽位 `mi`{.Agda} 存 `x .fst`{.Agda}，槽位 `ei`{.Agda} 存 `graph (x ∷ δ)`{.Agda}。由它们构造 `consAtL ei mi di`{.Agda} 的满足关系。这使每条量词子句都能把典范环境 `envFor (x ∷ δ)`{.Agda} 用作有证书的扩张。
<!--ja-->
**補題** (`consAtL-in`{.Agda}) 内向きの読み取りは三つの等式を仮定する。スロット `di`{.Agda} が `graph δ`{.Agda}、スロット `mi`{.Agda} が `x .fst`{.Agda}、スロット `ei`{.Agda} が `graph (x ∷ δ)`{.Agda} を保持する。そこから `consAtL ei mi di`{.Agda} の充足を構成する。これにより、各量化子の節は正準環境 `envFor (x ∷ δ)`{.Agda} を証明書付きの拡張として使える。
<!--/-->

```agda
  consAtL-in : ∀ {n k} (δ : Vec DB.SM n) (x : DB.SM) (γ : Vec S k) (ei mi di : Fin k)
             → (lookup di γ) .fst ≡ graph δ
             → (lookup mi γ) .fst ≡ x .fst
             → (lookup ei γ) .fst ≡ graph (x ∷ δ)
             → ⟨ γ ⊨ consAtL ei mi di ⟩♯
```

<!--en-->
**Proof** The argument of `consAtL-out`{.Agda} is followed in reverse. Starting from the equation with `graph (x ∷ δ)`{.Agda}, the symmetric `cons-values`{.Agda} and the head equation rewrite its right side as the graph built from the value at `mi`{.Agda} and the old family. The symmetric adequacy path then transports this equality back to satisfaction of `consAtL`{.Agda}.
<!--zh-->
**证明** 把 `consAtL-out`{.Agda} 的论证倒过来走。从含 `graph (x ∷ δ)`{.Agda} 的等式出发，对称的 `cons-values`{.Agda} 与首项等式把它的右边改写为由 `mi`{.Agda} 处的取值和旧族构成的图。然后对称的充分性路径把这个等式传输回 `consAtL`{.Agda} 的满足关系。
<!--ja-->
**証明** `consAtL-out`{.Agda} の議論を逆にたどる。`graph (x ∷ δ)`{.Agda} についての等式から出発し、対称な `cons-values`{.Agda} と先頭の等式がその右辺を `mi`{.Agda} の値と古い族から作られるグラフに書き換える。対称な妥当性のパスが、この等式を `consAtL`{.Agda} の充足へ輸送し戻す。
<!--/-->

```agda
  consAtL-in δ x γ ei mi di qd qm q =
    subst ⟨_⟩♯ (sym (consAtL-adequate ei mi di γ (values δ) qd))
      (q ∙ sym (cong env (cong (λ w → cons w (values δ)) qm ∙ cons-values x δ)))
```

<!--en-->
## Induction on the formula

The induction is organised by one property. A formula over the members of `B`{.Agda} is adequate when, for every inner assignment `δ`{.Agda}, every constructible `z`{.Agda} and every equation `z .fst ≡ graph δ`{.Agda}, membership of `z`{.Agda} in the satisfaction set of the relabelled formula equals inner satisfaction of the original formula. Quantifying over all such `z`{.Agda} makes the statement independent of a chosen representative of the graph. The formula `mapFo intoL φ`{.Agda} on the left records the change from the constants in the members of `B`{.Agda} to constants of the constructible universe.

**Definition** (`Adequate`{.Agda}) A formula `φ`{.Agda} is adequate when it satisfies the equation of truth values just described.
<!--zh-->
## 对公式的归纳

归纳围绕一条性质组织。以 `B`{.Agda} 的成员为常元的公式是充分的，当且仅当：对每个内部赋值 `δ`{.Agda}、每个可构造的 `z`{.Agda} 以及每个等式 `z .fst ≡ graph δ`{.Agda}，`z`{.Agda} 属于改名后公式的满足集，就等于原公式的内部满足关系。对所有这样的 `z`{.Agda} 量化，使命题不依赖于对图的代表的选取。左边的 `mapFo intoL φ`{.Agda} 记录了从 `B`{.Agda} 的成员中的常元到可构造宇宙的常元的改变。

**定义** (`Adequate`{.Agda}) 公式 `φ`{.Agda} 是充分的，当且仅当它满足刚才描述的真值等式。
<!--ja-->
## 論理式に関する帰納法

帰納法は一つの性質を中心に組み立てられる。`B`{.Agda} の要素を定数とする論理式が妥当であるとは、各内部の割当て `δ`{.Agda}、各構成可能な `z`{.Agda}、各等式 `z .fst ≡ graph δ`{.Agda} に対し、`z`{.Agda} が改名された論理式の充足集合に属することが、元の論理式の内部の充足に等しいことをいう。すべてのそのような `z`{.Agda} について量化することで、主張はグラフの代表の選び方に依らない。左辺の `mapFo intoL φ`{.Agda} は、`B`{.Agda} の要素を定数とする状態から構成可能宇宙の定数への変更を記録している。

**定義** (`Adequate`{.Agda}) 論理式 `φ`{.Agda} が妥当であるとは、いま述べた真理値の等式をみたすことをいう。
<!--/-->

```agda
  Adequate : ∀ {n} → Formula DB.SM n → Type (ℓ-suc (ℓ-suc ℓ))
  Adequate {n} φ = (δ : Vec DB.SM n) (z : S) → z .fst ≡ graph δ
                 → (z ∈ˢ Sat B (mapFo intoL φ)) ≡ (δ ⊨ᴮ φ)
```

<!--en-->
The proof follows the syntax: two atomic constructors, falsity, three connectives, and four quantifiers, ten cases in all. For each constructor, a step lemma shows that adequacy of the immediate subformulas gives adequacy of the compound formula. Falsity is the base case and needs no hypothesis.

**Lemma** (`step⊥`{.Agda}) Falsity is adequate. After `Sat-cond`{.Agda} removes the environment requirement, the recursive condition of `⊥̇`{.Agda} is the false truth value, and so is its inner interpretation. The remaining comparison is definitional.
<!--zh-->
证明跟随语法：两种原子构造子、假、三个联结词和四个量词，共十种情形。对每个构造子，一条步骤引理表明直接子公式的充分性蕴涵复合公式的充分性。假是基础情形，不需要假设。

**引理** (`step⊥`{.Agda}) 假是充分的。`Sat-cond`{.Agda} 去掉环境要求之后，`⊥̇`{.Agda} 的递归条件是假值，它的内部解释也是假值。剩下的比较是定义性的。
<!--ja-->
証明は構文に従う。二つの原子の構成子、偽、三つの結合子、四つの量化子で、全部で十の場合がある。各構成子について、直接の部分式の妥当性から複合論理式の妥当性が従うことをステップ補題が示す。偽は基底の場合で、仮定を要しない。

**補題** (`step⊥`{.Agda}) 偽は妥当である。`Sat-cond`{.Agda} が環境の要求を取り除いた後、`⊥̇`{.Agda} の再帰条件は偽の真理値であり、その内部の解釈も同じである。残る比較は定義による。
<!--/-->

```agda
  step⊥ : ∀ {n} → Adequate {n} ⊥̇
  step⊥ δ z q = Sat-cond ⊥̇ δ z q
```

<!--en-->
**Lemma** (`step∧`{.Agda}) If `a`{.Agda} and `b`{.Agda} are adequate, so is `a ∧̇ b`{.Agda}. By `Sat-cond`{.Agda}, the recursive condition is the conjunction of the two membership conditions in `Sat B a`{.Agda} and `Sat B b`{.Agda}. The induction hypotheses, at the same `δ`{.Agda} and `z`{.Agda}, turn each into inner satisfaction, and `cong₂ _∧̃_`{.Agda} combines the two equations. No witness is handled, because the recursive clause and the inner semantics use the same connective on truth values.
<!--zh-->
**引理** (`step∧`{.Agda}) 若 `a`{.Agda} 与 `b`{.Agda} 充分，则 `a ∧̇ b`{.Agda} 充分。由 `Sat-cond`{.Agda}，递归条件是「属于 `Sat B a`{.Agda}」与「属于 `Sat B b`{.Agda}」两个成员关系条件的合取。归纳假设在同一个 `δ`{.Agda} 与 `z`{.Agda} 之下，把每个条件变成内部满足关系，`cong₂ _∧̃_`{.Agda} 再把两个等式合起来。这里没有处理任何见证，因为递归子句与内部语义对真值使用的是同一个联结词。
<!--ja-->
**補題** (`step∧`{.Agda}) `a`{.Agda} と `b`{.Agda} が妥当なら、`a ∧̇ b`{.Agda} も妥当である。`Sat-cond`{.Agda} により、再帰条件は `Sat B a`{.Agda} と `Sat B b`{.Agda} への二つの帰属条件の連言である。同じ `δ`{.Agda} と `z`{.Agda} での帰納法の仮定が各条件を内部の充足に変え、`cong₂ _∧̃_`{.Agda} が二つの等式を合わせる。再帰の節と内部の意味論が真理値に同じ結合子を用いるので、証人は扱わない。
<!--/-->

```agda
  step∧ : ∀ {n} (a b : Formula DB.SM n)
        → Adequate a → Adequate b → Adequate (a ∧̇ b)
  step∧ a b ia ib δ z q = Sat-cond (mapFo intoL (a ∧̇ b)) δ z q
    ∙ cong₂ _∧̃_ (ia δ z q) (ib δ z q)
```

<!--en-->
**Lemma** (`step∨`{.Agda}) Disjunction has the same shape. The recursive condition combines the two membership conditions with the disjunction of truth values, and `cong₂ _∨̃_`{.Agda} carries the two induction paths through it. The proof compares the truth of the subformulas with the truth of their disjunction. It does not form a union of satisfaction sets.
<!--zh-->
**引理** (`step∨`{.Agda}) 析取形式相同。递归条件用真值的析取把两个成员关系条件合起来，`cong₂ _∨̃_`{.Agda} 把两条归纳路径送过它。证明比较的是子公式的真与它们的析取的真，并不构造满足集的并。
<!--ja-->
**補題** (`step∨`{.Agda}) 論理和も同じ形をとる。再帰条件は二つの帰属条件を真理値の論理和で合わせ、`cong₂ _∨̃_`{.Agda} が二つの帰納法のパスをそれに通す。証明は部分式の真理と論理和の真理を比べるのであって、充足集合の和集合は作らない。
<!--/-->

```agda
  step∨ : ∀ {n} (a b : Formula DB.SM n)
        → Adequate a → Adequate b → Adequate (a ∨̇ b)
  step∨ a b ia ib δ z q = Sat-cond (mapFo intoL (a ∨̇ b)) δ z q
    ∙ cong₂ _∨̃_ (ia δ z q) (ib δ z q)
```

<!--en-->
**Lemma** (`step⇒`{.Agda}) Implication completes the propositional cases. The recursive clause uses the implication of truth values, so `cong₂ _⇒̃_`{.Agda} applied to the two induction paths proves it. Falsity and the three binary connectives therefore need no semantic conversion, since their recursive conditions already have the logical form of the inner semantics.
<!--zh-->
**引理** (`step⇒`{.Agda}) 蕴含完成命题联结词的情形。递归子句使用真值的蕴含，所以对两条归纳路径使用 `cong₂ _⇒̃_`{.Agda} 即证。因此假与三个二元联结词不需要任何语义上的转换，它们的递归条件本来就具有内部语义的逻辑形状。
<!--ja-->
**補題** (`step⇒`{.Agda}) 含意で命題結合子の場合が完結する。再帰の節は真理値の含意を用いるので、二つの帰納法のパスに `cong₂ _⇒̃_`{.Agda} を適用すれば証明できる。したがって偽と三つの二項結合子には意味上の変換が要らない。それらの再帰条件は初めから内部の意味論の論理的な形をもっているからである。
<!--/-->

```agda
  step⇒ : ∀ {n} (a b : Formula DB.SM n)
        → Adequate a → Adequate b → Adequate (a ⇒̇ b)
  step⇒ a b ia ib δ z q = Sat-cond (mapFo intoL (a ⇒̇ b)) δ z q
    ∙ cong₂ _⇒̃_ (ia δ z q) (ib δ z q)
```

<!--en-->
The atomic formulas need the term readings, because their recursive conditions quantify over candidate values for the terms. For a membership atom `t ∈̇ u`{.Agda}, the condition provides, under a sheaf existential, candidate values `v`{.Agda} and `w`{.Agda}, readings of them as the evaluations of `t`{.Agda} and `u`{.Agda}, and a membership from `v .fst`{.Agda} to `w .fst`{.Agda}. The inner semantics states a membership directly between the actual evaluations, which the local names `T`{.Agda} and `U`{.Agda} abbreviate. The two directions of the equation follow.

**Lemma** (`step∈`{.Agda}) For terms `t`{.Agda} and `u`{.Agda}, the atom `t ∈̇ u`{.Agda} is adequate. The equation of truth values is proved by `hProp♯≡`{.Agda}, with a forward map `fwd`{.Agda} and a backward map `bwd`{.Agda}.
<!--zh-->
原子公式需要词项的读取，因为它们的递归条件对词项的候选取值量化。对成员关系原子 `t ∈̇ u`{.Agda}，该条件在层化存在量化之下提供候选取值 `v`{.Agda} 与 `w`{.Agda}、把它们读作 `t`{.Agda} 与 `u`{.Agda} 的求值的读取，以及从 `v .fst`{.Agda} 到 `w .fst`{.Agda} 的成员关系。内部语义则直接陈述实际求值结果之间的成员关系，局部名字 `T`{.Agda} 与 `U`{.Agda} 是这两个求值结果的简写。等式的两个方向随之而来。

**引理** (`step∈`{.Agda}) 对词项 `t`{.Agda} 与 `u`{.Agda}，原子 `t ∈̇ u`{.Agda} 是充分的。真值的等式由 `hProp♯≡`{.Agda} 证明，需要正向映射 `fwd`{.Agda} 与反向映射 `bwd`{.Agda}。
<!--ja-->
原子論理式には項の読み取りが必要である。それらの再帰条件が項の候補の値について量化するからである。帰属の原子 `t ∈̇ u`{.Agda} では、条件は層化存在量化の下で、候補の値 `v`{.Agda} と `w`{.Agda}、それらが `t`{.Agda} と `u`{.Agda} の評価であるという読み取り、`v .fst`{.Agda} から `w .fst`{.Agda} への帰属を与える。内部の意味論は実際の評価の間の帰属を直接述べ、局所名 `T`{.Agda} と `U`{.Agda} がその二つの評価の略記である。等式の二つの向きが続く。

**補題** (`step∈`{.Agda}) 項 `t`{.Agda} と `u`{.Agda} に対し、原子 `t ∈̇ u`{.Agda} は妥当である。真理値の等式は `hProp♯≡`{.Agda} で証明し、順方向の写像 `fwd`{.Agda} と逆方向の写像 `bwd`{.Agda} を要する。
<!--/-->

```agda
  step∈ : ∀ {n} (t u : Term DB.SM n) → Adequate (t ∈̇ u)
  step∈ t u δ z q = Sat-cond (mapFo intoL (t ∈̇ u)) δ z q ∙ hProp♯≡ fwd bwd
    where
    T = ⟦ t ⟧ᴮ δ
    U = ⟦ u ⟧ᴮ δ
```

<!--en-->
**Proof** Forward direction. The target `T .fst ∈ᵗ U .fst`{.Agda} is a truth value, so `recΩ`{.Agda} may open the sheaf existential of candidates and inspect a candidate package. Then `subst2`{.Agda} carries the recorded membership `r`{.Agda} of the candidates to the membership between the evaluations.
<!--zh-->
**证明** 正向。目标 `T .fst ∈ᵗ U .fst`{.Agda} 是真值，所以 `recΩ`{.Agda} 可以打开候选取值的层化存在量化并检视候选组。然后 `subst2`{.Agda} 把候选取值之间已记录的成员关系 `r`{.Agda} 传到两个求值结果之间的成员关系。
<!--ja-->
**証明** 順方向。目標 `T .fst ∈ᵗ U .fst`{.Agda} は真理値なので、`recΩ`{.Agda} は候補の層化存在量化を開いて候補の組を調べられる。そして `subst2`{.Agda} が、候補の間に記録された帰属 `r`{.Agda} を二つの評価の間の帰属へ運ぶ。
<!--/-->

```agda
    fwd : ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (t ∈̇ u)) ⟩♯ → T .fst ∈ᵗ U .fst
    fwd h = recΩ (T .fst ∈ U .fst)
      (λ { (v , (w , (ht , (hu , r)))) → subst2 (λ p s → p ∈ᵗ s)
```

<!--en-->
The two paths of the transport come from the readings. In the environment `w ∷ v ∷ z ∷ []`{.Agda}, two applications of `tmIs-out`{.Agda} identify `v`{.Agda} with the value of `t`{.Agda} and `w`{.Agda} with that of `u`{.Agda}.
<!--zh-->
传输所用的两条路径来自读取。在环境 `w ∷ v ∷ z ∷ []`{.Agda} 中，两次使用 `tmIs-out`{.Agda}，把 `v`{.Agda} 等同于 `t`{.Agda} 的值，把 `w`{.Agda} 等同于 `u`{.Agda} 的值。
<!--ja-->
輸送に使う二つのパスは読み取りから来る。環境 `w ∷ v ∷ z ∷ []`{.Agda} で `tmIs-out`{.Agda} を二度使い、`v`{.Agda} を `t`{.Agda} の値と、`w`{.Agda} を `u`{.Agda} の値と同一視する。
<!--/-->

```agda
        (tmIs-out t δ (w ∷ v ∷ z ∷ []) (suc zero) (suc (suc zero)) q ht)
        (tmIs-out u δ (w ∷ v ∷ z ∷ []) zero (suc (suc zero)) q hu)
        r })
```

<!--en-->
The candidates themselves are exposed under a sheaf existential by the reading `cond∈-out`{.Agda}.
<!--zh-->
候选取值本身由读取 `cond∈-out`{.Agda} 在层化存在量化之下给出。
<!--ja-->
候補そのものは、読み取り `cond∈-out`{.Agda} が層化存在量化の下に取り出す。
<!--/-->

```agda
      (cond∈-out B (mapTm intoL t) (mapTm intoL u) z h)
```

<!--en-->
The backward map `bwd`{.Agda} goes from a membership between the two evaluations to the recursive condition.
<!--zh-->
反向映射 `bwd`{.Agda} 由两个求值结果之间的成员关系得到递归条件。
<!--ja-->
逆方向の写像 `bwd`{.Agda} は、二つの評価の間の帰属から再帰条件を得る。
<!--/-->

```agda
    bwd : T .fst ∈ᵗ U .fst → ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (t ∈̇ u)) ⟩♯
```

<!--en-->
Backward direction. The evaluations themselves are the candidates. The map `intoL`{.Agda} packages `T`{.Agda} and `U`{.Agda} as constructible elements without changing their underlying sets, so `intoL T`{.Agda} and `intoL U`{.Agda} are the two witnesses that `cond∈-in`{.Agda} expects. Each call of `tmIs-in`{.Agda} receives `refl`{.Agda}, because the underlying set of `intoL T`{.Agda} is `T .fst`{.Agda} by definition, and likewise for `U`{.Agda}. The assumed membership is then the relation required between the candidates, and the whole package is inserted into the sheaf existential by `∣_∣♯`{.Agda}.
<!--zh-->
反向。求值结果本身就是候选。映射 `intoL`{.Agda} 把 `T`{.Agda} 与 `U`{.Agda} 打包成可构造元素而不改变其[底层]{.gloss}集合，所以 `intoL T`{.Agda} 与 `intoL U`{.Agda} 正是 `cond∈-in`{.Agda} 所期望的两个见证。每次调用 `tmIs-in`{.Agda} 都传入 `refl`{.Agda}，因为 `intoL T`{.Agda} 的[底层]{.gloss}集合按定义就是 `T .fst`{.Agda}，`U`{.Agda} 同理。于是假设的成员关系正是候选之间所需的关系，整个组再由 `∣_∣♯`{.Agda} 放入层化存在量化。
<!--ja-->
逆方向。評価そのものが候補である。写像 `intoL`{.Agda} は `T`{.Agda} と `U`{.Agda} を基礎となる集合を変えずに構成可能な要素として包むので、`intoL T`{.Agda} と `intoL U`{.Agda} が `cond∈-in`{.Agda} の求める二つの証人である。`tmIs-in`{.Agda} の各呼び出しには `refl`{.Agda} を渡す。`intoL T`{.Agda} の基礎となる集合は定義により `T .fst`{.Agda} であり、`U`{.Agda} も同様だからである。すると仮定した帰属が候補の間に必要な関係であり、組全体を `∣_∣♯`{.Agda} で層化存在量化に入れる。
<!--/-->

```agda
    bwd r = cond∈-in B (mapTm intoL t) (mapTm intoL u) z
      ∣ intoL T , (intoL U
      , ( tmIs-in t δ (intoL U ∷ intoL T ∷ z ∷ []) (suc zero) (suc (suc zero)) q refl
        , ( tmIs-in u δ (intoL U ∷ intoL T ∷ z ∷ []) zero (suc (suc zero)) q refl
          , r ))) ∣♯
```

<!--en-->
**Lemma** (`step≐`{.Agda}) The equality atom `t ≐ u`{.Agda} is adequate by the same plan, with equality as the relation between the candidates. The recursive condition supplies two candidate values, their readings, and a path between their underlying sets. The inner semantics asks for a path `T .fst ≡ U .fst`{.Agda}. As before, `hProp♯≡`{.Agda} reduces adequacy to a forward map from candidates to evaluations and a backward construction that uses the evaluations as candidates.
<!--zh-->
**引理** (`step≐`{.Agda}) 相等原子 `t ≐ u`{.Agda} 按同样的方案是充分的，只是候选取值之间的关系换成相等。递归条件给出两个候选取值、它们的读取，以及它们的[底层]{.gloss}集合之间的一条路径。内部语义要求一条路径 `T .fst ≡ U .fst`{.Agda}。与前面一样，`hProp♯≡`{.Agda} 把充分性化归为两部分：从候选到求值结果的正向映射，以及以求值结果作候选的反向构造。
<!--ja-->
**補題** (`step≐`{.Agda}) 等号の原子 `t ≐ u`{.Agda} は、候補の間の関係を等号として、同じ方針で妥当である。再帰条件は二つの候補の値、それらの読み取り、基礎となる集合の間のパスを与える。内部の意味論はパス `T .fst ≡ U .fst`{.Agda} を求める。前と同様に、`hProp♯≡`{.Agda} は妥当性を、候補から評価への順方向の写像と、評価を候補として使う逆方向の構成に帰着させる。
<!--/-->

```agda
  step≐ : ∀ {n} (t u : Term DB.SM n) → Adequate (t ≐ u)
  step≐ t u δ z q = Sat-cond (mapFo intoL (t ≐ u)) δ z q ∙ hProp♯≡ fwd bwd
    where
    T = ⟦ t ⟧ᴮ δ
    U = ⟦ u ⟧ᴮ δ
```

<!--en-->
The forward map `fwd`{.Agda} goes from the recursive condition to a path between the two evaluations.
<!--zh-->
正向映射 `fwd`{.Agda} 由递归条件得到两个求值结果之间的路径。
<!--ja-->
順方向の写像 `fwd`{.Agda} は、再帰条件から二つの評価の間のパスを得る。
<!--/-->

```agda
    fwd : ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (t ≐ u)) ⟩♯ → T .fst ≡ U .fst
```

<!--en-->
**Proof** Forward direction. The target is the truth value `PathΩ (T .fst) (U .fst)`{.Agda}, so `recΩ`{.Agda} can open the sheaf existential of candidates.
<!--zh-->
**证明** 正向。目标是真值 `PathΩ (T .fst) (U .fst)`{.Agda}，所以 `recΩ`{.Agda} 可以打开候选的层化存在量化。
<!--ja-->
**証明** 順方向。目標は真理値 `PathΩ (T .fst) (U .fst)`{.Agda} なので、`recΩ`{.Agda} は候補の層化存在量化を開ける。
<!--/-->

```agda
    fwd h = recΩ (PathΩ (T .fst) (U .fst))
      (λ { (v , (w , (ht , (hu , r)))) →
```

<!--en-->
If the readings give `ht : v .fst ≡ T .fst`{.Agda} and `hu : w .fst ≡ U .fst`{.Agda}, and the candidate relation is `r : v .fst ≡ w .fst`{.Agda}, then the required path is `sym ht ∙ r ∙ hu`{.Agda}. It travels from the value of `t`{.Agda} back to its candidate, crosses the recorded equation, and then forward to the value of `u`{.Agda}.
<!--zh-->
若两个读取给出 `ht : v .fst ≡ T .fst`{.Agda} 与 `hu : w .fst ≡ U .fst`{.Agda}，而候选间的关系是 `r : v .fst ≡ w .fst`{.Agda}，则所需的路径是 `sym ht ∙ r ∙ hu`{.Agda}。它从 `t`{.Agda} 的值回到它的候选，跨过已记录的等式，再前行到 `u`{.Agda} 的值。
<!--ja-->
読み取りが `ht : v .fst ≡ T .fst`{.Agda} と `hu : w .fst ≡ U .fst`{.Agda} を与え、候補の間の関係が `r : v .fst ≡ w .fst`{.Agda} なら、求めるパスは `sym ht ∙ r ∙ hu`{.Agda} である。それは `t`{.Agda} の値からその候補へ戻り、記録された等式を渡り、さらに `u`{.Agda} の値へ進む。
<!--/-->

```agda
          sym (tmIs-out t δ (w ∷ v ∷ z ∷ []) (suc zero) (suc (suc zero)) q ht)
        ∙ r
        ∙ tmIs-out u δ (w ∷ v ∷ z ∷ []) zero (suc (suc zero)) q hu })
```

<!--en-->
The candidates are exposed by the reading `cond≐-out`{.Agda}, as in the case of membership.
<!--zh-->
候选由读取 `cond≐-out`{.Agda} 给出，与成员关系的情形相同。
<!--ja-->
候補は、帰属の場合と同じく、読み取り `cond≐-out`{.Agda} が取り出す。
<!--/-->

```agda
      (cond≐-out B (mapTm intoL t) (mapTm intoL u) z h)
```

<!--en-->
The backward map `bwd`{.Agda} goes from such a path to the recursive condition.
<!--zh-->
反向映射 `bwd`{.Agda} 由这样的路径得到递归条件。
<!--ja-->
逆方向の写像 `bwd`{.Agda} は、そのようなパスから再帰条件を得る。
<!--/-->

```agda
    bwd : T .fst ≡ U .fst → ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (t ≐ u)) ⟩♯
```

<!--en-->
Backward direction. The map `intoL`{.Agda} again supplies `intoL T`{.Agda} and `intoL U`{.Agda} as the witnesses. They satisfy the two term predicates by `tmIs-in`{.Agda}, with `refl`{.Agda} for both value equations, and the assumed path `T .fst ≡ U .fst`{.Agda} is exactly the candidate equation that `cond≐-in`{.Agda} requires. The membership and equality atoms thus differ only in the relation carried between the same two evaluated terms, and their treatment of candidates is identical.
<!--zh-->
反向。映射 `intoL`{.Agda} 再次提供 `intoL T`{.Agda} 与 `intoL U`{.Agda} 作见证。它们由 `tmIs-in`{.Agda} 满足两个词项谓词，两个取值等式都取 `refl`{.Agda}，而假设的路径 `T .fst ≡ U .fst`{.Agda} 正是 `cond≐-in`{.Agda} 所要求的候选等式。成员关系原子与相等原子因此只在两个相同的被求值词项之间携带的关系上有所不同，它们对候选的处理完全一样。
<!--ja-->
逆方向。写像 `intoL`{.Agda} がここでも `intoL T`{.Agda} と `intoL U`{.Agda} を証人として与える。それらは `tmIs-in`{.Agda} により二つの項の述語を充足し、二つの値の等式には `refl`{.Agda} を渡す。仮定したパス `T .fst ≡ U .fst`{.Agda} は `cond≐-in`{.Agda} が求める候補の等式そのものである。したがって帰属の原子と等号の原子は、同じ二つの評価された項の間に運ばれる関係だけが異なり、候補の扱いは同一である。
<!--/-->

```agda
    bwd r = cond≐-in B (mapTm intoL t) (mapTm intoL u) z
      ∣ intoL T , (intoL U
      , ( tmIs-in t δ (intoL U ∷ intoL T ∷ z ∷ []) (suc zero) (suc (suc zero)) q refl
        , ( tmIs-in u δ (intoL U ∷ intoL T ∷ z ∷ []) zero (suc (suc zero)) q refl
          , r ))) ∣♯
```

<!--en-->
Both atomic leaves are now adequate, and the remaining cases are the quantifiers. The essential task is to relate a witness for the extension in the recursive condition to prefixing an element to the inner assignment.

**Lemma** (`step∃`{.Agda}) If `a`{.Agda} is adequate, so is `∃̇ a`{.Agda}. The recursive condition contains a sheaf existential over a package: an element `x`{.Agda} with a proof that it belongs to `B`{.Agda}, an element `e`{.Agda} proposed as the extended environment, satisfaction of the extension predicate, and membership of `e`{.Agda} in the satisfaction set of the subformula. The inner existential ranges over `DB.SM`{.Agda}, whose elements already pair a set with its membership in `B`{.Agda}.
<!--zh-->
两个原子叶子现在都已充分，剩下的是量词情形。关键任务是把递归条件中扩张的见证与「给内部赋值前置一个元素」联系起来。

**引理** (`step∃`{.Agda}) 若 `a`{.Agda} 充分，则 `∃̇ a`{.Agda} 充分。递归条件含有一个包上的层化存在量化：元素 `x`{.Agda} 及其属于 `B`{.Agda} 的证明，被提议为扩张环境的元素 `e`{.Agda}，扩张谓词的满足关系，以及 `e`{.Agda} 属于子公式满足集的成员关系。内部存在量词取遍 `DB.SM`{.Agda}，其元素本来就是集合与它属于 `B`{.Agda} 的证明的配对。
<!--ja-->
二つの原子の葉はこれで妥当になり、残るのは量化子の場合である。本質的な課題は、再帰条件にある拡張の証人を、内部の割当ての先頭に要素を加えることと結びつけることである。

**補題** (`step∃`{.Agda}) `a`{.Agda} が妥当なら `∃̇ a`{.Agda} も妥当である。再帰条件は組の上の層化存在量化を含む。要素 `x`{.Agda} とそれが `B`{.Agda} に属する証明、拡張された環境として提案された要素 `e`{.Agda}、拡張の述語の充足、`e`{.Agda} が部分式の充足集合に属することである。内部の存在量化は `DB.SM`{.Agda} を走り、その要素は初めから集合とそれが `B`{.Agda} に属する証明の組である。
<!--/-->

```agda
  step∃ : ∀ {n} (a : Formula DB.SM (suc n)) → Adequate a → Adequate (∃̇ a)
  step∃ a ia δ z q = Sat-cond (mapFo intoL (∃̇ a)) δ z q ∙ hProp♯≡ fwd bwd
    where
```

<!--en-->
The forward map `fwd`{.Agda} goes from the recursive condition to inner satisfaction of `∃̇ a`{.Agda}.
<!--zh-->
正向映射 `fwd`{.Agda} 由递归条件得到 `∃̇ a`{.Agda} 的内部满足关系。
<!--ja-->
順方向の写像 `fwd`{.Agda} は、再帰条件から `∃̇ a`{.Agda} の内部の充足を得る。
<!--/-->

```agda
    fwd : ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∃̇ a)) ⟩♯ → ⟨ δ ⊨ᴮ (∃̇ a) ⟩♯
```

<!--en-->
**Proof** Forward direction. The reading `cond∃-out`{.Agda} gives the package, and `bind♯`{.Agda} continues from it, since the target is again a sheaf existential. In the continuation, the ambient witness `x`{.Agda} and its proof `x∈B`{.Agda} form the element `(x .fst , x∈B)`{.Agda} of the restricted carrier. This is the only domain restriction on an unbounded quantified variable. Then `consAtL-out`{.Agda} identifies `e`{.Agda} with the graph of the extended assignment `(x .fst , x∈B) ∷ δ`{.Agda}, the induction hypothesis converts the recorded membership into inner satisfaction there, and the pair is inserted by `∣_∣♯`{.Agda}.
<!--zh-->
**证明** 正向。读取 `cond∃-out`{.Agda} 给出这个包，`bind♯`{.Agda} 由它继续，因为目标同样是层化存在量化。在这个后续中，外围见证 `x`{.Agda} 与它的证明 `x∈B`{.Agda} 构成受限载体的元素 `(x .fst , x∈B)`{.Agda}。这是无界量化变元唯一受到的论域限制。接着 `consAtL-out`{.Agda} 把 `e`{.Agda} 等同于扩张赋值 `(x .fst , x∈B) ∷ δ`{.Agda} 的图，归纳假设把已记录的成员关系在那里转换为内部满足关系，最后用 `∣_∣♯`{.Agda} 放入这个对。
<!--ja-->
**証明** 順方向。読み取り `cond∃-out`{.Agda} が組を与え、`bind♯`{.Agda} がそこから続ける。目標もやはり層化存在量化だからである。その続きの中で、周囲の証人 `x`{.Agda} とその証明 `x∈B`{.Agda} が制限された台の要素 `(x .fst , x∈B)`{.Agda} をなす。これが非有界の量化された変数に課される唯一の論域の制限である。続いて `consAtL-out`{.Agda} が `e`{.Agda} を拡張された割当て `(x .fst , x∈B) ∷ δ`{.Agda} のグラフと同一視し、帰納法の仮定が記録された帰属をそこでの内部の充足に変え、対を `∣_∣♯`{.Agda} で入れる。
<!--/-->

```agda
    fwd h = bind♯ (cond∃-out B (mapFo intoL a) z h)
      (λ { (x , (x∈B , (e , (hc , he)))) → ∣ (x .fst , x∈B)
         , subst ⟨_⟩♯ (ia ((x .fst , x∈B) ∷ δ) e
             (consAtL-out δ (x .fst , x∈B) (e ∷ x ∷ z ∷ [])
               zero (suc zero) (suc (suc zero)) q refl hc)) he ∣♯ })
```

<!--en-->
Backward direction. The semantic witness is available only inside the inner existential, so the construction is mapped over it by `map♯`{.Agda}, and no choice of a witness escapes. A witness `x`{.Agda} is already an element of the restricted carrier, with its set `x .fst`{.Agda} and its membership proof `x .snd`{.Agda}. The recursive condition is witnessed by `intoL x`{.Agda} together with the canonical environment `envFor (x ∷ δ)`{.Agda}.
<!--zh-->
反向。语义见证只在内部存在量化之内可得，所以构造用 `map♯`{.Agda} 施于其上，没有任何见证的选取逃出这个量化。见证 `x`{.Agda} 本来就是受限载体的元素，带有集合 `x .fst`{.Agda} 与成员关系证明 `x .snd`{.Agda}。递归条件的见证是 `intoL x`{.Agda} 加上典范环境 `envFor (x ∷ δ)`{.Agda}。
<!--ja-->
逆方向。意味の側の証人は内部の存在量化の内側でしか得られないので、構成は `map♯`{.Agda} でその上に写され、証人の選択は外に出ない。証人 `x`{.Agda} は初めから制限された台の要素であり、集合 `x .fst`{.Agda} と帰属の証明 `x .snd`{.Agda} をもつ。再帰条件の証人は `intoL x`{.Agda} と正準環境 `envFor (x ∷ δ)`{.Agda} である。
<!--/-->

```agda
    bwd : ⟨ δ ⊨ᴮ (∃̇ a) ⟩♯ → ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∃̇ a)) ⟩♯
    bwd h = cond∃-in B (mapFo intoL a) z (map♯
      (λ { (x , ha) → intoL x , (x .snd , (envFor (x ∷ δ)
```

<!--en-->
The inward reading `consAtL-in`{.Agda} certifies this extension from the three equations of that lemma.
<!--zh-->
向内的读取 `consAtL-in`{.Agda} 由该引理的三个等式证明这个扩张。
<!--ja-->
内向きの読み取り `consAtL-in`{.Agda} が、この補題の三つの等式からこの拡張を保証する。
<!--/-->

```agda
         , ( consAtL-in δ x (envFor (x ∷ δ) ∷ intoL x ∷ z ∷ [])
               zero (suc zero) (suc (suc zero)) q refl (envFor-graph (x ∷ δ))
```

<!--en-->
The induction hypothesis is read backwards to turn inner satisfaction into membership of the canonical environment in the subformula's set.
<!--zh-->
归纳假设则反过来读，把内部满足关系变成典范环境属于子公式之集的成员关系。
<!--ja-->
帰納法の仮定を逆向きに読んで、内部の充足を正準環境が部分式の集合に属することに変える。
<!--/-->

```agda
           , subst ⟨_⟩♯ (sym (ia (x ∷ δ) (envFor (x ∷ δ))
               (envFor-graph (x ∷ δ)))) ha ))) })
      h)
```

<!--en-->
**Lemma** (`step∀`{.Agda}) If `a`{.Agda} is adequate, so is `∀̇ a`{.Agda}. The universal case has a different proof shape, because the inner universal quantifier is a function: for every `x`{.Agda} in the restricted carrier it proves the subformula at `x ∷ δ`{.Agda}. The recursive condition is likewise a function, from every set `x`{.Agda} in `B`{.Agda}, every proposed extension `e`{.Agda} and every proof of the extension predicate to membership of `e`{.Agda} in the set of the subformula. No existential occurs, so no sheaf existential needs to be opened.
<!--zh-->
**引理** (`step∀`{.Agda}) 若 `a`{.Agda} 充分，则 `∀̇ a`{.Agda} 充分。全称情形的证明形状不同，因为内部的全称量词是函数：对受限载体中的每个 `x`{.Agda}，它证明子公式在 `x ∷ δ`{.Agda} 处成立。递归条件同样是函数，它由 `B`{.Agda} 中每个集合 `x`{.Agda}、每个被提议的扩张 `e`{.Agda} 以及扩张谓词的每个证明，给出 `e`{.Agda} 属于子公式之集的成员关系。这里不出现存在量词，所以无需打开任何层化存在量化。
<!--ja-->
**補題** (`step∀`{.Agda}) `a`{.Agda} が妥当なら `∀̇ a`{.Agda} も妥当である。全称の場合は証明の形が異なる。内部の全称量化子は関数であり、制限された台の各 `x`{.Agda} に対して `x ∷ δ`{.Agda} での部分式を証明するからである。再帰条件も同様に関数であり、`B`{.Agda} の各集合 `x`{.Agda}、提案された各拡張 `e`{.Agda}、拡張の述語の各証明から、`e`{.Agda} が部分式の集合に属することを与える。存在量化が現れないので、層化存在量化を開く必要はない。
<!--/-->

```agda
  step∀ : ∀ {n} (a : Formula DB.SM (suc n)) → Adequate a → Adequate (∀̇ a)
  step∀ a ia δ z q = Sat-cond (mapFo intoL (∀̇ a)) δ z q ∙ hProp♯≡ fwd bwd
    where
```

<!--en-->
**Proof** Forward direction. Given the recursive condition `h`{.Agda} and an inner element `x`{.Agda}, apply the condition to `intoL x`{.Agda}, to the canonical environment `envFor (x ∷ δ)`{.Agda} and to the membership proof `x .snd`{.Agda}. The extension predicate is supplied by `consAtL-in`{.Agda}. The result is membership of the canonical environment in the set of the subformula, and the induction hypothesis converts it to inner satisfaction at `x ∷ δ`{.Agda}.
<!--zh-->
**证明** 正向。给定递归条件 `h`{.Agda} 与内部元素 `x`{.Agda}，把该条件作用于 `intoL x`{.Agda}、典范环境 `envFor (x ∷ δ)`{.Agda} 以及成员关系证明 `x .snd`{.Agda}。扩张谓词由 `consAtL-in`{.Agda} 提供。结果是典范环境属于子公式之集，归纳假设再把它转换为 `x ∷ δ`{.Agda} 处的内部满足关系。
<!--ja-->
**証明** 順方向。再帰条件 `h`{.Agda} と内部の要素 `x`{.Agda} が与えられたとき、その条件を `intoL x`{.Agda}、正準環境 `envFor (x ∷ δ)`{.Agda}、帰属の証明 `x .snd`{.Agda} に適用する。拡張の述語は `consAtL-in`{.Agda} が供給する。結果は正準環境が部分式の集合に属することで、帰納法の仮定がそれを `x ∷ δ`{.Agda} での内部の充足に変える。
<!--/-->

```agda
    fwd : ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∀̇ a)) ⟩♯ → ⟨ δ ⊨ᴮ (∀̇ a) ⟩♯
    fwd h x = subst ⟨_⟩♯ (ia (x ∷ δ) (envFor (x ∷ δ)) (envFor-graph (x ∷ δ)))
      (cond∀-out B (mapFo intoL a) z h (intoL x) (envFor (x ∷ δ)) (x .snd)
        (consAtL-in δ x (envFor (x ∷ δ) ∷ intoL x ∷ z ∷ [])
          zero (suc zero) (suc (suc zero)) q refl (envFor-graph (x ∷ δ))))
```

<!--en-->
Backward direction. Given the inner universal statement `k`{.Agda} and an arbitrary `x`{.Agda}, `e`{.Agda}, `x∈B`{.Agda} and proof `hc`{.Agda} of the extension predicate, form the inner element `(x .fst , x∈B)`{.Agda}.
<!--zh-->
反向。给定内部全称命题 `k`{.Agda}，以及任意的 `x`{.Agda}、`e`{.Agda}、`x∈B`{.Agda} 和扩张谓词的证明 `hc`{.Agda}，构造内部元素 `(x .fst , x∈B)`{.Agda}。
<!--ja-->
逆方向。内部の全称命題 `k`{.Agda} と、任意の `x`{.Agda}、`e`{.Agda}、`x∈B`{.Agda}、拡張の述語の証明 `hc`{.Agda} が与えられたとき、内部の要素 `(x .fst , x∈B)`{.Agda} を作る。
<!--/-->

```agda
    bwd : ⟨ δ ⊨ᴮ (∀̇ a) ⟩♯ → ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∀̇ a)) ⟩♯
    bwd k = cond∀-in B (mapFo intoL a) z
      (λ x e x∈B hc → subst ⟨_⟩♯
```

<!--en-->
Then `consAtL-out`{.Agda} shows that `e`{.Agda} has the graph of `(x .fst , x∈B) ∷ δ`{.Agda}. Along this, the induction hypothesis, read backwards, identifies inner satisfaction at that environment with membership of `e`{.Agda} in the set of the subformula.
<!--zh-->
然后 `consAtL-out`{.Agda} 表明 `e`{.Agda} 的图是 `(x .fst , x∈B) ∷ δ`{.Agda} 的图。沿此，反过来读的归纳假设把该环境处的内部满足关系等同于 `e`{.Agda} 属于子公式之集的成员关系。
<!--ja-->
すると `consAtL-out`{.Agda} は `e`{.Agda} が `(x .fst , x∈B) ∷ δ`{.Agda} のグラフをもつことを示す。これに沿って、逆向きに読んだ帰納法の仮定が、その環境での内部の充足を `e`{.Agda} が部分式の集合に属することと同一視する。
<!--/-->

```agda
        (sym (ia ((x .fst , x∈B) ∷ δ) e
          (consAtL-out δ (x .fst , x∈B) (e ∷ x ∷ z ∷ [])
            zero (suc zero) (suc (suc zero)) q refl hc)))
```

<!--en-->
The inner satisfaction is the value of `k`{.Agda} at the inner element.
<!--zh-->
这个内部满足关系就是 `k`{.Agda} 在该内部元素处的值。
<!--ja-->
その内部の充足は、`k`{.Agda} のこの内部の要素での値である。
<!--/-->

```agda
        (k (x .fst , x∈B)))
```

<!--en-->
**Lemma** (`step∃∈`{.Agda}) If `a`{.Agda} is adequate, so is the bounded existential `∃̇∈ t a`{.Agda}. A bounded quantifier keeps two restrictions apart: the new value must belong to the carrier `B`{.Agda}, and it must belong to the value of the bounding term `t`{.Agda}. The recursive condition therefore first finds a set `w`{.Agda} that reads as the value of `t`{.Agda}, then a member `x`{.Agda} of both `B`{.Agda} and `w`{.Agda}, and finally the extended environment `e`{.Agda}. On the inner side the quantifier ranges over `DB.SM`{.Agda}, and the membership in the value `T`{.Agda} of the bounding term is an additional conjunct.
<!--zh-->
**引理** (`step∃∈`{.Agda}) 若 `a`{.Agda} 充分，则有界存在 `∃̇∈ t a`{.Agda} 充分。有界量词把两个限制分开：新取值必须属于载体 `B`{.Agda}，还必须属于界定词项 `t`{.Agda} 的值。因此递归条件先找到读作 `t`{.Agda} 的值的集合 `w`{.Agda}，再找到同时属于 `B`{.Agda} 与 `w`{.Agda} 的成员 `x`{.Agda}，最后找到扩张环境 `e`{.Agda}。在内部一侧，量词取遍 `DB.SM`{.Agda}，属于界定词项的值 `T`{.Agda} 是额外的合取支。
<!--ja-->
**補題** (`step∃∈`{.Agda}) `a`{.Agda} が妥当なら、有界存在量化 `∃̇∈ t a`{.Agda} も妥当である。有界量化子は二つの制限を分けて保つ。新しい値は台 `B`{.Agda} に属さねばならず、かつ限定する項 `t`{.Agda} の値にも属さねばならない。そこで再帰条件はまず `t`{.Agda} の値と読める集合 `w`{.Agda} を見つけ、次に `B`{.Agda} と `w`{.Agda} の両方に属する要素 `x`{.Agda} を見つけ、最後に拡張された環境 `e`{.Agda} を見つける。内部の側では量化子は `DB.SM`{.Agda} を走り、限定する項の値 `T`{.Agda} への帰属が追加の連言肢である。
<!--/-->

```agda
  step∃∈ : ∀ {n} (t : Term DB.SM n) (a : Formula DB.SM (suc n))
         → Adequate a → Adequate (∃̇∈ t a)
  step∃∈ t a ia δ z q = Sat-cond (mapFo intoL (∃̇∈ t a)) δ z q ∙ hProp♯≡ fwd bwd
    where
    T = ⟦ t ⟧ᴮ δ
```

<!--en-->
**Proof** Forward direction. The reading `cond∃∈-out`{.Agda} gives the set `w`{.Agda}, its reading `hw`{.Agda} as the value of `t`{.Agda}, and a further sheaf existential over `x`{.Agda}, `e`{.Agda} and the proofs. The proof continues with `bind♯`{.Agda} and then `map♯`{.Agda}.
<!--zh-->
**证明** 正向。读取 `cond∃∈-out`{.Agda} 给出集合 `w`{.Agda}、它作为 `t`{.Agda} 的值的读取 `hw`{.Agda}，以及关于 `x`{.Agda}、`e`{.Agda} 和各证明的又一重层化存在量化。证明接着用 `bind♯`{.Agda} 再用 `map♯`{.Agda} 继续。
<!--ja-->
**証明** 順方向。読み取り `cond∃∈-out`{.Agda} は集合 `w`{.Agda}、それが `t`{.Agda} の値であるという読み取り `hw`{.Agda}、`x`{.Agda}、`e`{.Agda} と各証明についてのさらなる層化存在量化を与える。証明は `bind♯`{.Agda} に続けて `map♯`{.Agda} で進む。
<!--/-->

```agda
    fwd : ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∃̇∈ t a)) ⟩♯ → ⟨ δ ⊨ᴮ (∃̇∈ t a) ⟩♯
    fwd h = bind♯ (cond∃∈-out B (mapTm intoL t) (mapFo intoL a) z h)
      (λ { (w , (hw , hb)) → map♯
```

<!--en-->
The witness is `(x .fst , x∈B)`{.Agda}. The membership `x∈w`{.Agda} is moved to the value of `t`{.Agda} by `tmIs-out`{.Agda}.
<!--zh-->
见证是 `(x .fst , x∈B)`{.Agda}。成员关系 `x∈w`{.Agda} 由 `tmIs-out`{.Agda} 移到 `t`{.Agda} 的值上。
<!--ja-->
証人は `(x .fst , x∈B)`{.Agda} である。帰属 `x∈w`{.Agda} は `tmIs-out`{.Agda} によって `t`{.Agda} の値に移される。
<!--/-->

```agda
        (λ { (x , ((x∈B , x∈w) , (e , (hc , he)))) → (x .fst , x∈B)
           , ( subst (λ s → x .fst ∈ᵗ s)
                 (tmIs-out t δ (w ∷ z ∷ []) zero (suc zero) q hw) x∈w
```

<!--en-->
As in the unbounded case, `consAtL-out`{.Agda} and the induction hypothesis convert the recorded membership of `e`{.Agda} into inner satisfaction of the subformula.
<!--zh-->
与无界情形一样，`consAtL-out`{.Agda} 与归纳假设把已记录的 `e`{.Agda} 的成员关系转换为子公式的内部满足关系。
<!--ja-->
非有界の場合と同様に、`consAtL-out`{.Agda} と帰納法の仮定が `e`{.Agda} についての記録された帰属を部分式の内部の充足に変える。
<!--/-->

```agda
             , subst ⟨_⟩♯ (ia ((x .fst , x∈B) ∷ δ) e
                 (consAtL-out δ (x .fst , x∈B) (e ∷ x ∷ w ∷ z ∷ [])
                   zero (suc zero) (suc (suc (suc zero))) q refl hc)) he ) })
        hb })
```

<!--en-->
Backward direction. The inner existential is mapped over by `map♯`{.Agda}. Its witness `x`{.Agda} yields the set `intoL T`{.Agda} for the bounding term, read as the value of `t`{.Agda} by `tmIs-in`{.Agda} with `refl`{.Agda}.
<!--zh-->
反向。对内部存在量化用 `map♯`{.Agda}。它的见证 `x`{.Agda} 给出界定词项的集合 `intoL T`{.Agda}，并由 `tmIs-in`{.Agda} 以 `refl`{.Agda} 把它读作 `t`{.Agda} 的值。
<!--ja-->
逆方向。内部の存在量化に `map♯`{.Agda} を適用する。その証人 `x`{.Agda} から、限定する項のための集合 `intoL T`{.Agda} が得られ、`tmIs-in`{.Agda} に `refl`{.Agda} を渡して `t`{.Agda} の値と読まれる。
<!--/-->

```agda
    bwd : ⟨ δ ⊨ᴮ (∃̇∈ t a) ⟩♯ → ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∃̇∈ t a)) ⟩♯
    bwd h = cond∃∈-in B (mapTm intoL t) (mapFo intoL a) z (map♯
      (λ { (x , (hx , ha)) → intoL T
         , ( tmIs-in t δ (intoL T ∷ z ∷ []) zero (suc zero) q refl
```

<!--en-->
The member of the bounded condition is `intoL x`{.Agda}, with the proofs `x .snd`{.Agda} and `hx`{.Agda} of membership in `B`{.Agda} and in `T`{.Agda}, together with the canonical environment `envFor (x ∷ δ)`{.Agda}.
<!--zh-->
有界条件的成员是 `intoL x`{.Agda}，带有它属于 `B`{.Agda} 与属于 `T`{.Agda} 的证明 `x .snd`{.Agda} 和 `hx`{.Agda}，再加上典范环境 `envFor (x ∷ δ)`{.Agda}。
<!--ja-->
有界条件の要素は `intoL x`{.Agda} であり、`B`{.Agda} と `T`{.Agda} への帰属の証明 `x .snd`{.Agda} と `hx`{.Agda}、さらに正準環境 `envFor (x ∷ δ)`{.Agda} を伴う。
<!--/-->

```agda
           , ∣ intoL x , ((x .snd , hx) , (envFor (x ∷ δ)
```

<!--en-->
The reading `consAtL-in`{.Agda} certifies that the canonical environment extends the environment of the free variables by `intoL x`{.Agda}.
<!--zh-->
读取 `consAtL-in`{.Agda} 保证典范环境是自由变元的环境经 `intoL x`{.Agda} 扩张所得。
<!--ja-->
読み取り `consAtL-in`{.Agda} が、正準環境は自由変数の環境を `intoL x`{.Agda} で拡張したものであることを保証する。
<!--/-->

```agda
             , ( consAtL-in δ x (envFor (x ∷ δ) ∷ intoL x ∷ intoL T ∷ z ∷ [])
                   zero (suc zero) (suc (suc (suc zero))) q refl
                   (envFor-graph (x ∷ δ))
```

<!--en-->
The backward induction hypothesis turns the inner satisfaction `ha`{.Agda} into membership of the canonical environment in the set of the subformula.
<!--zh-->
反向使用的归纳假设把内部满足关系 `ha`{.Agda} 变成典范环境属于子公式之集的成员关系。
<!--ja-->
逆向きに使う帰納法の仮定が、内部の充足 `ha`{.Agda} を正準環境が部分式の集合に属することに変える。
<!--/-->

```agda
               , subst ⟨_⟩♯ (sym (ia (x ∷ δ) (envFor (x ∷ δ))
                   (envFor-graph (x ∷ δ)))) ha ))) ∣♯ ) })
      h)
```

<!--en-->
**Lemma** (`step∀∈`{.Agda}) If `a`{.Agda} is adequate, so is the bounded universal `∀̇∈ t a`{.Agda}. As for the unbounded universal, both sides are functions, but the bounded recursive condition first fixes a set `w`{.Agda} that reads as the value of `t`{.Agda} and then quantifies over members of `B`{.Agda} that also belong to `w`{.Agda}.
<!--zh-->
**引理** (`step∀∈`{.Agda}) 若 `a`{.Agda} 充分，则有界全称 `∀̇∈ t a`{.Agda} 充分。与无界全称一样，两侧都是函数，但有界的递归条件先固定一个读作 `t`{.Agda} 的值的集合 `w`{.Agda}，再对同时属于 `B`{.Agda} 与 `w`{.Agda} 的成员量化。
<!--ja-->
**補題** (`step∀∈`{.Agda}) `a`{.Agda} が妥当なら、有界全称量化 `∀̇∈ t a`{.Agda} も妥当である。非有界の全称量化と同様に両側とも関数だが、有界の再帰条件はまず `t`{.Agda} の値と読める集合 `w`{.Agda} を固定し、その上で `B`{.Agda} の要素のうち `w`{.Agda} にも属するものについて量化する。
<!--/-->

```agda
  step∀∈ : ∀ {n} (t : Term DB.SM n) (a : Formula DB.SM (suc n))
         → Adequate a → Adequate (∀̇∈ t a)
  step∀∈ t a ia δ z q = Sat-cond (mapFo intoL (∀̇∈ t a)) δ z q ∙ hProp♯≡ fwd bwd
    where
    T = ⟦ t ⟧ᴮ δ
```

<!--en-->
**Proof** Forward direction. Let the recursive condition `h`{.Agda}, an inner element `x`{.Agda} and its membership `hx`{.Agda} in the value `T`{.Agda} be given. The goal is inner satisfaction, which the induction hypothesis converts from a membership of the canonical environment.
<!--zh-->
**证明** 正向。设给定递归条件 `h`{.Agda}、内部元素 `x`{.Agda} 及其属于值 `T`{.Agda} 的成员关系 `hx`{.Agda}。目标是内部满足关系，归纳假设由典范环境的成员关系把它转换出来。
<!--ja-->
**証明** 順方向。再帰条件 `h`{.Agda}、内部の要素 `x`{.Agda} とその値 `T`{.Agda} への帰属 `hx`{.Agda} が与えられたとする。目標は内部の充足であり、帰納法の仮定が正準環境の帰属からそれへ変換する。
<!--/-->

```agda
    fwd : ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∀̇∈ t a)) ⟩♯ → ⟨ δ ⊨ᴮ (∀̇∈ t a) ⟩♯
    fwd h x hx = subst ⟨_⟩♯ (ia (x ∷ δ) (envFor (x ∷ δ)) (envFor-graph (x ∷ δ)))
```

<!--en-->
That membership comes from `cond∀∈-out`{.Agda}, applied with the set `intoL T`{.Agda}, which `tmIs-in`{.Agda} reads as the value of `t`{.Agda}.
<!--zh-->
这个成员关系来自 `cond∀∈-out`{.Agda}，它以集合 `intoL T`{.Agda} 应用，`tmIs-in`{.Agda} 把该集合读作 `t`{.Agda} 的值。
<!--ja-->
その帰属は、集合 `intoL T`{.Agda} で適用した `cond∀∈-out`{.Agda} から来る。この集合は `tmIs-in`{.Agda} により `t`{.Agda} の値と読める。
<!--/-->

```agda
      (cond∀∈-out B (mapTm intoL t) (mapFo intoL a) z h (intoL T)
        (tmIs-in t δ (intoL T ∷ z ∷ []) zero (suc zero) q refl)
```

<!--en-->
The remaining arguments are `intoL x`{.Agda}, the canonical environment `envFor (x ∷ δ)`{.Agda} and the memberships `x .snd`{.Agda} and `hx`{.Agda}, with the extension predicate supplied by `consAtL-in`{.Agda}.
<!--zh-->
其余的参数是 `intoL x`{.Agda}、典范环境 `envFor (x ∷ δ)`{.Agda} 和成员关系 `x .snd`{.Agda}、`hx`{.Agda}，扩张谓词由 `consAtL-in`{.Agda} 提供。
<!--ja-->
残りの引数は `intoL x`{.Agda}、正準環境 `envFor (x ∷ δ)`{.Agda}、帰属 `x .snd`{.Agda} と `hx`{.Agda} であり、拡張の述語は `consAtL-in`{.Agda} が供給する。
<!--/-->

```agda
        (intoL x) (envFor (x ∷ δ)) (x .snd) hx
        (consAtL-in δ x (envFor (x ∷ δ) ∷ intoL x ∷ intoL T ∷ z ∷ [])
          zero (suc zero) (suc (suc (suc zero))) q refl (envFor-graph (x ∷ δ))))
```

<!--en-->
Backward direction. Let `w`{.Agda} be a set read as the value of `t`{.Agda}, and let `x`{.Agda}, `e`{.Agda}, `x∈B`{.Agda}, `x∈w`{.Agda} and the extension predicate `hc`{.Agda} be given.
<!--zh-->
反向。设 `w`{.Agda} 是读作 `t`{.Agda} 的值的集合，并给定 `x`{.Agda}、`e`{.Agda}、`x∈B`{.Agda}、`x∈w`{.Agda} 与扩张谓词 `hc`{.Agda}。
<!--ja-->
逆方向。`w`{.Agda} を `t`{.Agda} の値と読める集合とし、`x`{.Agda}、`e`{.Agda}、`x∈B`{.Agda}、`x∈w`{.Agda}、拡張の述語 `hc`{.Agda} が与えられたとする。
<!--/-->

```agda
    bwd : ⟨ δ ⊨ᴮ (∀̇∈ t a) ⟩♯ → ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∀̇∈ t a)) ⟩♯
    bwd k = cond∀∈-in B (mapTm intoL t) (mapFo intoL a) z
      (λ w hw x e x∈B x∈w hc → subst ⟨_⟩♯
```

<!--en-->
The backward induction hypothesis, with `consAtL-out`{.Agda} fixing the graph of `e`{.Agda}, gives membership of `e`{.Agda} in the set of the subformula from inner satisfaction.
<!--zh-->
反向使用的归纳假设，配合 `consAtL-out`{.Agda} 确定 `e`{.Agda} 的图，由内部满足关系给出 `e`{.Agda} 属于子公式之集的成员关系。
<!--ja-->
逆向きに使う帰納法の仮定が、`consAtL-out`{.Agda} で `e`{.Agda} のグラフを定めた上で、内部の充足から `e`{.Agda} が部分式の集合に属することを与える。
<!--/-->

```agda
        (sym (ia ((x .fst , x∈B) ∷ δ) e
          (consAtL-out δ (x .fst , x∈B) (e ∷ x ∷ w ∷ z ∷ [])
            zero (suc zero) (suc (suc (suc zero))) q refl hc)))
```

<!--en-->
The inner satisfaction is `k`{.Agda} at `(x .fst , x∈B)`{.Agda}. The reading `tmIs-out`{.Agda} identifies `w`{.Agda} with `T`{.Agda}, which moves `x∈w`{.Agda} to the value of the bounding term, so `k`{.Agda} applies.
<!--zh-->
内部满足关系就是 `k`{.Agda} 在 `(x .fst , x∈B)`{.Agda} 处的值。读取 `tmIs-out`{.Agda} 把 `w`{.Agda} 等同于 `T`{.Agda}，从而把 `x∈w`{.Agda} 移到界定词项的值上，于是 `k`{.Agda} 可以应用。
<!--ja-->
内部の充足は `(x .fst , x∈B)`{.Agda} での `k`{.Agda} である。読み取り `tmIs-out`{.Agda} が `w`{.Agda} を `T`{.Agda} と同一視し、`x∈w`{.Agda} を限定する項の値へ移すので、`k`{.Agda} を適用できる。
<!--/-->

```agda
        (k (x .fst , x∈B) (subst (λ s → x .fst ∈ᵗ s)
          (tmIs-out t δ (w ∷ z ∷ []) zero (suc zero) q hw) x∈w)))
```

<!--en-->
The ten step lemmas combine into the main theorem by recursion on the formula. The two atoms come first.

**Theorem** (`Sat-spec`{.Agda}) Every formula over the members of `B`{.Agda} is adequate: for every assignment `δ`{.Agda} and every `z`{.Agda} whose underlying set is `graph δ`{.Agda}, membership of `z`{.Agda} in the satisfaction set of the relabelled formula equals inner satisfaction of the formula under `δ`{.Agda}.
<!--zh-->
这十条步骤引理通过对公式的递归合成主定理。先处理两种原子。

**定理** (`Sat-spec`{.Agda}) 以 `B`{.Agda} 的成员为常元的每条公式都是充分的：对每个赋值 `δ`{.Agda} 与每个[底层]{.gloss}集合为 `graph δ`{.Agda} 的 `z`{.Agda}，`z`{.Agda} 属于改名后公式的满足集，等于该公式在 `δ`{.Agda} 下的内部满足关系。
<!--ja-->
十個のステップ補題は、論理式に関する再帰によって主定理にまとまる。まず二つの原子から始める。

**定理** (`Sat-spec`{.Agda}) `B`{.Agda} の要素を定数とするすべての論理式は妥当である。すなわち、各割当て `δ`{.Agda} と、基礎となる集合が `graph δ`{.Agda} であるすべての `z`{.Agda} に対し、`z`{.Agda} が改名された論理式の充足集合に属することは、その論理式の `δ`{.Agda} のもとでの内部の充足に等しい。
<!--/-->

```agda
  Sat-spec : ∀ {n} (φ : Formula DB.SM n) → Adequate φ
  Sat-spec (t ∈̇ u)  = step∈ t u
  Sat-spec (t ≐ u)  = step≐ t u
```

<!--en-->
**Proof** The propositional constructors apply the corresponding step lemma to the results of the recursion on the immediate subformulas, and falsity needs no recursion.
<!--zh-->
**证明** 命题构造子把对应的步骤引理作用于对直接子公式递归所得的结果，假则无需递归。
<!--ja-->
**証明** 命題の構成子は、直接の部分式への再帰の結果に対応するステップ補題を適用し、偽は再帰を要しない。
<!--/-->

```agda
  Sat-spec (a ∧̇ b)  = step∧ a b (Sat-spec a) (Sat-spec b)
  Sat-spec (a ∨̇ b)  = step∨ a b (Sat-spec a) (Sat-spec b)
  Sat-spec (a ⇒̇ b)  = step⇒ a b (Sat-spec a) (Sat-spec b)
  Sat-spec ⊥̇        = step⊥
```

<!--en-->
The four quantifiers do the same with their own step lemmas. The bounding term of a bounded quantifier is passed through unchanged, and only its body is a recursive call.
<!--zh-->
四个量词用各自的步骤引理做同样的事。有界量词的界定词项原样传递，只有它的主体是递归调用。
<!--ja-->
四つの量化子は、それぞれのステップ補題で同じことをする。有界量化子の限定する項はそのまま渡され、再帰呼び出しになるのは本体だけである。
<!--/-->

```agda
  Sat-spec (∃̇ a)    = step∃ a (Sat-spec a)
  Sat-spec (∀̇ a)    = step∀ a (Sat-spec a)
  Sat-spec (∀̇∈ t a) = step∀∈ t a (Sat-spec a)
  Sat-spec (∃̇∈ t a) = step∃∈ t a (Sat-spec a)
```

<!--en-->
## Definable subsets

The theorem `Sat-spec`{.Agda} compares membership in `Sat B φ`{.Agda} with inner satisfaction, but only at environments whose underlying set is the graph of an inner assignment. The last step shows that every member of the environment set is of this form, and uses it to identify the definable subsets of `B`{.Agda} with the sets cut out by `Sat`{.Agda}.

**Construction** (`inB`{.Agda}) For an index `m`{.Agda} of the presentation, the member `⟪ B .fst ⟫↪ m`{.Agda} belongs to `B`{.Agda}, by `member`{.Agda}.
<!--zh-->
## 可定义子集

定理 `Sat-spec`{.Agda} 把属于 `Sat B φ`{.Agda} 与内部满足关系相比较，但只针对[底层]{.gloss}集合是某个内部赋值之图的环境。最后一步证明环境集的每个成员都是这种形式，并用它把 `B`{.Agda} 的可定义子集等同于 `Sat`{.Agda} 所截出的集合。

**构造** (`inB`{.Agda}) 对呈现的下标 `m`{.Agda}，成员 `⟪ B .fst ⟫↪ m`{.Agda} 由 `member`{.Agda} 属于 `B`{.Agda}。
<!--ja-->
## 定義可能部分集合

定理 `Sat-spec`{.Agda} は `Sat B φ`{.Agda} への帰属を内部の充足と比べるが、それは基礎となる集合が内部の割当てのグラフである環境に対してだけである。最後の段階では、環境集合のすべての要素がこの形であることを示し、それを使って `B`{.Agda} の定義可能部分集合を `Sat`{.Agda} が切り出す集合と同一視する。

**構成** (`inB`{.Agda}) 提示の添字 `m`{.Agda} に対し、要素 `⟪ B .fst ⟫↪ m`{.Agda} は `member`{.Agda} により `B`{.Agda} に属する。
<!--/-->

```agda
  private
    inB : (m : ⟪ B .fst ⟫) → ⟪ B .fst ⟫↪ m ∈ᵗ B .fst
    inB m = member (B .fst) m
```

<!--en-->
**Construction** (`tab`{.Agda}) An index family into the presentation of `B`{.Agda} tabulates an inner vector, by recursion on the length: the first entry is the member presented by `g zero`{.Agda} with its membership proof `inB (g zero)`{.Agda}, and the tail tabulates the rest of the family.
<!--zh-->
**构造** (`tab`{.Agda}) 进入 `B`{.Agda} 的呈现的下标族，按长度递归地制成一个内部向量：首项是 `g zero`{.Agda} 所呈现的成员，连同成员关系证明 `inB (g zero)`{.Agda}，尾部则对族的其余部分制表。
<!--ja-->
**構成** (`tab`{.Agda}) `B`{.Agda} の提示への添字の族は、長さに関する再帰によって内部のベクトルを表にする。先頭の項は `g zero`{.Agda} が提示する要素とその帰属の証明 `inB (g zero)`{.Agda} であり、残りは族の残りの部分を表にする。
<!--/-->

```agda
    tab : ∀ {n} → Ix B n → Vec DB.SM n
    tab {0} g = []
    tab {suc n} g = (⟪ B .fst ⟫↪ (g zero) , inB (g zero)) ∷ tab (λ i → g (suc i))
```

<!--en-->
**Lemma** (`tab-values`{.Agda}) The values of the tabulated vector are the members presented by the index family. The proof is by induction on the length: the first position holds by `refl`{.Agda}, and the shifted positions follow from the induction hypothesis through `funExt⁻`{.Agda}.
<!--zh-->
**引理** (`tab-values`{.Agda}) 制表所得向量的取值就是下标族所呈现的成员。证明对长度归纳：首位置由 `refl`{.Agda} 成立，后移的位置由归纳假设经 `funExt⁻`{.Agda} 得到。
<!--ja-->
**補題** (`tab-values`{.Agda}) 表にしたベクトルの値は、添字の族が提示する要素である。証明は長さに関する帰納法による。先頭の位置は `refl`{.Agda} で成り立ち、ずれた位置は帰納法の仮定から `funExt⁻`{.Agda} を通して従う。
<!--/-->

```agda
    tab-values : ∀ {n} (g : Ix B n) → values (tab g) ≡ (λ i → ⟪ B .fst ⟫↪ (g i))
    tab-values {0} g = funExt (λ ())
    tab-values {suc n} g = funExt
      (λ { zero → refl
         ; (suc i) → funExt⁻ (tab-values (λ j → g (suc j))) i })
```

<!--en-->
**Lemma** (`tab-graph`{.Agda}) The graph of the tabulated vector is the underlying set of the canonical environment `envS B g`{.Agda} of the index family. This is `cong env`{.Agda} applied to `tab-values`{.Agda}.
<!--zh-->
**引理** (`tab-graph`{.Agda}) 制表所得向量的图，就是该下标族的典范环境 `envS B g`{.Agda} 的[底层]{.gloss}集合。这是把 `cong env`{.Agda} 作用于 `tab-values`{.Agda}。
<!--ja-->
**補題** (`tab-graph`{.Agda}) 表にしたベクトルのグラフは、添字の族の正準環境 `envS B g`{.Agda} の基礎となる集合である。これは `tab-values`{.Agda} に `cong env`{.Agda} を適用したものである。
<!--/-->

```agda
    tab-graph : ∀ {n} (g : Ix B n) → graph (tab g) ≡ (envS B g) .fst
    tab-graph g = cong env (tab-values g)
```

<!--en-->
**Lemma** (`envSet-vectors`{.Agda}) Every member `z`{.Agda} of the environment set `envSet B n`{.Agda} is, under a sheaf existential, the graph of an inner vector. The reading `envSet-out`{.Agda} recovers an index family only under a sheaf existential, since the family is determined by `z`{.Agda} only up to such a quantifier, so `map♯`{.Agda} builds the vector `tab g`{.Agda} from it and `tab-graph`{.Agda} supplies the equation of graphs. This recovery is kept outside the formula induction, whose cases never open it.
<!--zh-->
**引理** (`envSet-vectors`{.Agda}) 环境集 `envSet B n`{.Agda} 的每个成员 `z`{.Agda}，在层化存在量化之下，都是某个内部向量的图。读取 `envSet-out`{.Agda} 只能在层化存在量化之下恢复出下标族，因为 `z`{.Agda} 对这个族的决定只到这种量化为止，所以 `map♯`{.Agda} 由它构造向量 `tab g`{.Agda}，`tab-graph`{.Agda} 提供图的等式。这一恢复步骤放在对公式的归纳之外，归纳的各情形都不会打开它。
<!--ja-->
**補題** (`envSet-vectors`{.Agda}) 環境集合 `envSet B n`{.Agda} の各要素 `z`{.Agda} は、層化存在量化の下で、内部のベクトルのグラフである。読み取り `envSet-out`{.Agda} は添字の族を層化存在量化の下でしか復元せず、族は `z`{.Agda} からそのような量化を除いて定まるにすぎないので、`map♯`{.Agda} がそれからベクトル `tab g`{.Agda} を作り、`tab-graph`{.Agda} がグラフの等式を与える。この復元は論理式に関する帰納法の外に置かれ、帰納法の各場合はそれを開かない。
<!--/-->

```agda
  envSet-vectors : ∀ {n} (z : S) → ⟨ z ∈ˢ envSet B n ⟩♯
                 → ∥ Σ[ δ ∶ Vec DB.SM n ] (z .fst ≡ graph δ) ∥♯[ ℓ ]
  envSet-vectors {n} z h = map♯
    (λ { (g , qg) → tab g , qg ∙ sym (tab-graph g) }) (envSet-out B n z h)
```

<!--en-->
A formula with constants from the presentation `⟪ B .fst ⟫`{.Agda}, the kind that defines a subset in `DefOf`{.Agda}, is read in two stages. Its constants are first sent into the inner structure by `DB.ι`{.Agda} and then into the constructible universe by `intoL`{.Agda}, and the composite of the two relabellings is the single relabelling `asConst`{.Agda}. The first private lemma records this, using the composition law `mapFo-comp`{.Agda} for relabelling.

**Lemma** (`mapFo-fuse`{.Agda}) Relabelling a formula by `DB.ι`{.Agda} and then by `intoL`{.Agda} equals relabelling it by `asConst`{.Agda}.
<!--zh-->
以呈现 `⟪ B .fst ⟫`{.Agda} 的成员为常元的公式，即 `DefOf`{.Agda} 中用来定义子集的那一类，分两步读取。它的常元先经 `DB.ι`{.Agda} 送入内部结构，再经 `intoL`{.Agda} 送入可构造宇宙，两次改名的复合就是单一的改名 `asConst`{.Agda}。第一条私有引理记录这一点，用到改名的复合律 `mapFo-comp`{.Agda}。

**引理** (`mapFo-fuse`{.Agda}) 先用 `DB.ι`{.Agda} 再用 `intoL`{.Agda} 给公式改名，等于用 `asConst`{.Agda} 给它改名。
<!--ja-->
提示 `⟪ B .fst ⟫`{.Agda} の要素を定数とする論理式、つまり `DefOf`{.Agda} で部分集合を定義するのに使う種類の論理式は、二段階で読まれる。その定数はまず `DB.ι`{.Agda} で内部の構造へ送られ、次に `intoL`{.Agda} で構成可能宇宙へ送られる。二つの改名の合成は単一の改名 `asConst`{.Agda} である。最初の非公開補題がこれを記録し、改名の合成則 `mapFo-comp`{.Agda} を用いる。

**補題** (`mapFo-fuse`{.Agda}) 論理式を `DB.ι`{.Agda} で改名してから `intoL`{.Agda} で改名したものは、`asConst`{.Agda} で改名したものに等しい。
<!--/-->

```agda
  private
    mapFo-fuse : ∀ {n} (ψ : Formula ⟪ B .fst ⟫ n)
               → mapFo intoL (mapFo DB.ι ψ) ≡ mapFo asConst ψ
    mapFo-fuse = mapFo-comp DB.ι intoL
```

<!--en-->
**Lemma** (`graph-single`{.Agda}) The canonical environment of the constant family at an index `m`{.Agda} has the graph of the one-entry vector `DB.ι m ∷ []`{.Agda}. The function extensionality argument has two cases, and since the position `zero`{.Agda} is the only position, the case `suc`{.Agda} is empty.
<!--zh-->
**引理** (`graph-single`{.Agda}) 下标 `m`{.Agda} 处的常值族的典范环境，其图就是单项向量 `DB.ι m ∷ []`{.Agda} 的图。函数外延性的论证分两种情形，因为 `zero`{.Agda} 是唯一的位置，`suc`{.Agda} 的情形为空。
<!--ja-->
**補題** (`graph-single`{.Agda}) 添字 `m`{.Agda} での定値の族の正準環境のグラフは、一項のベクトル `DB.ι m ∷ []`{.Agda} のグラフである。関数外延性の議論は二つの場合からなり、位置 `zero`{.Agda} だけが存在するので、`suc`{.Agda} の場合は空である。
<!--/-->

```agda
    graph-single : (m : ⟪ B .fst ⟫)
                 → (envS B (λ _ → m)) .fst ≡ graph (DB.ι m ∷ [])
    graph-single m = cong env (funExt (λ { zero → refl ; (suc ()) }))
```

<!--en-->
**Lemma** (`Sat-small-spec`{.Agda}) The main theorem holds for a formula `ψ`{.Agda} whose constants are indices of the presentation. For every assignment `δ`{.Agda} and every `z`{.Agda} with `z .fst ≡ graph δ`{.Agda}, membership of `z`{.Agda} in the satisfaction set of the formula relabelled by `asConst`{.Agda} equals inner satisfaction of `mapFo DB.ι ψ`{.Agda}. The proof rewrites the left side by `mapFo-fuse`{.Agda} and then applies `Sat-spec`{.Agda} to `mapFo DB.ι ψ`{.Agda}.
<!--zh-->
**引理** (`Sat-small-spec`{.Agda}) 主定理对常元为呈现之下标的公式 `ψ`{.Agda} 成立。对每个赋值 `δ`{.Agda} 与满足 `z .fst ≡ graph δ`{.Agda} 的每个 `z`{.Agda}，`z`{.Agda} 属于经 `asConst`{.Agda} 改名后公式的满足集，等于 `mapFo DB.ι ψ`{.Agda} 的内部满足关系。证明先用 `mapFo-fuse`{.Agda} 改写左边，再把 `Sat-spec`{.Agda} 作用于 `mapFo DB.ι ψ`{.Agda}。
<!--ja-->
**補題** (`Sat-small-spec`{.Agda}) 主定理は、定数が提示の添字である論理式 `ψ`{.Agda} に対して成り立つ。各割当て `δ`{.Agda} と `z .fst ≡ graph δ`{.Agda} をみたす各 `z`{.Agda} について、`z`{.Agda} が `asConst`{.Agda} で改名された論理式の充足集合に属することは、`mapFo DB.ι ψ`{.Agda} の内部の充足に等しい。証明は左辺を `mapFo-fuse`{.Agda} で書き換え、`mapFo DB.ι ψ`{.Agda} に `Sat-spec`{.Agda} を適用する。
<!--/-->

```agda
  Sat-small-spec : ∀ {n} (ψ : Formula ⟪ B .fst ⟫ n) (δ : Vec DB.SM n) (z : S)
                 → z .fst ≡ graph δ
                 → (z ∈ˢ Sat B (mapFo asConst ψ)) ≡ (δ ⊨ᴮ mapFo DB.ι ψ)
  Sat-small-spec ψ δ z q = cong (λ χ → z ∈ˢ Sat B χ) (sym (mapFo-fuse ψ))
    ∙ Sat-spec (mapFo DB.ι ψ) δ z q
```

<!--en-->
The definable subsets of `B`{.Agda} are those of `DefOf`{.Agda}, defined by satisfaction in the inner structure. The next theorem shows that the sets `Sat`{.Agda} cut out exactly these subsets.

**Theorem** (`defSet-Sat`{.Agda}) For a formula `ψ`{.Agda} with one free variable and constants from the presentation, and an index `m`{.Agda}, the member `⟪ B .fst ⟫↪ m`{.Agda} belongs to `DB.defSet ψ`{.Agda} exactly when the canonical environment of the constant family at `m`{.Agda} belongs to the satisfaction set of `ψ`{.Agda} relabelled by `asConst`{.Agda}.
<!--zh-->
`B`{.Agda} 的可定义子集就是 `DefOf`{.Agda} 中由内部结构里的满足关系所定义的子集。下面的定理表明，`Sat`{.Agda} 所截出的集合恰是这些子集。

**定理** (`defSet-Sat`{.Agda}) 对只含一个自由变元、常元取自呈现的公式 `ψ`{.Agda} 以及下标 `m`{.Agda}，成员 `⟪ B .fst ⟫↪ m`{.Agda} 属于 `DB.defSet ψ`{.Agda}，当且仅当下标 `m`{.Agda} 处常值族的典范环境属于经 `asConst`{.Agda} 改名后的 `ψ`{.Agda} 的满足集。
<!--ja-->
`B`{.Agda} の定義可能部分集合は、`DefOf`{.Agda} で内部の構造での充足によって定義されるものである。次の定理は、`Sat`{.Agda} が切り出す集合がちょうどそれらの部分集合であることを示す。

**定理** (`defSet-Sat`{.Agda}) 自由変数が一つで定数が提示から取られた論理式 `ψ`{.Agda} と添字 `m`{.Agda} に対し、要素 `⟪ B .fst ⟫↪ m`{.Agda} が `DB.defSet ψ`{.Agda} に属するのは、添字 `m`{.Agda} での定値の族の正準環境が、`asConst`{.Agda} で改名された `ψ`{.Agda} の充足集合に属するときであり、かつそのときに限る。
<!--/-->

```agda
  defSet-Sat : (ψ : Formula ⟪ B .fst ⟫ 1) (m : ⟪ B .fst ⟫)
             → (⟪ B .fst ⟫↪ m ∈ DB.defSet ψ)
             ≡ (envS B (λ _ → m) ∈ˢ Sat B (mapFo asConst ψ))
```

<!--en-->
**Proof** The equation is a chain of four steps. First `DB.defSet-mem`{.Agda} turns membership in the definable set into satisfaction of `ψ`{.Agda} at the one-entry vector `DB.ι m ∷ []`{.Agda}. Then the relabelling theorem `⊨-map`{.Agda} replaces this by satisfaction of `mapFo DB.ι ψ`{.Agda}, with the constants interpreted by the identity.
<!--zh-->
**证明** 这个等式是四步的链。首先 `DB.defSet-mem`{.Agda} 把属于可定义集合变成 `ψ`{.Agda} 在单项向量 `DB.ι m ∷ []`{.Agda} 处的满足关系。然后改名定理 `⊨-map`{.Agda} 把它换成 `mapFo DB.ι ψ`{.Agda} 的满足关系，其中常元由恒等映射解释。
<!--ja-->
**証明** 等式は四段の連鎖である。まず `DB.defSet-mem`{.Agda} が、定義可能集合への帰属を一項のベクトル `DB.ι m ∷ []`{.Agda} での `ψ`{.Agda} の充足に変える。次に改名の定理 `⊨-map`{.Agda} がこれを、定数を恒等写像で解釈した `mapFo DB.ι ψ`{.Agda} の充足に置き換える。
<!--/-->

```agda
  defSet-Sat ψ m =
      DB.defSet-mem ψ m
    ∙ sym (⊨-map DB.𝒮M DB.ι id ψ (DB.ι m ∷ []))
```

<!--en-->
Reading `Sat-spec`{.Agda} backwards, with the equation `graph-single m`{.Agda}, turns this into membership of the canonical environment in the satisfaction set of `mapFo intoL (mapFo DB.ι ψ)`{.Agda}. Finally `mapFo-fuse`{.Agda} contracts the double relabelling to `asConst`{.Agda}.
<!--zh-->
反向读 `Sat-spec`{.Agda}，配合等式 `graph-single m`{.Agda}，把它变成典范环境属于 `mapFo intoL (mapFo DB.ι ψ)`{.Agda} 的满足集。最后 `mapFo-fuse`{.Agda} 把两次改名收缩为 `asConst`{.Agda}。
<!--ja-->
`Sat-spec`{.Agda} を等式 `graph-single m`{.Agda} とともに逆向きに読むと、これは正準環境が `mapFo intoL (mapFo DB.ι ψ)`{.Agda} の充足集合に属することになる。最後に `mapFo-fuse`{.Agda} が二重の改名を `asConst`{.Agda} に縮める。
<!--/-->

```agda
    ∙ sym (Sat-spec (mapFo DB.ι ψ) (DB.ι m ∷ []) (envS B (λ _ → m))
             (graph-single m))
    ∙ cong (λ χ → envS B (λ _ → m) ∈ˢ Sat B χ) (mapFo-fuse ψ)
```

</div>
</details>

