```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Canonical names for successor-stage members
<!--zh-->
# 后继层元素的典范名字
<!--ja-->
# 後者段階の要素の正準な名前
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
A member of a successor stage is determined by a formula and finitely many parameters from the preceding stage. This chapter packages these data as a [name]{.term-intro #canonical-name}, proves that every definable subset of a stage has a name (`names-complete`{.Agda}), and well-orders the names (`nameOrder`{.Agda}) so that a least representative can be chosen. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.

A definable subset usually has many definitions, so choosing one canonically requires an order on definitions. A definition is a formula with constants taken from the stage. Replacing the constants by fresh variables and listing them in a vector leaves a parameter-free formula and a vector of parameters, and this pair is the name. Names are compared by three keys in turn: the code of the formula, a hereditarily finite set that the order on the limit stage already compares; the number of parameters; and the parameter vector, compared lexicographically by a given well-order of the stage. The chapter answers three questions:

- What does a name denote, and does every definable subset of a stage have a name?
- Do the three keys together form a strict well-order of the names?
- Can a least name be selected among the names of a given set?
<!--zh-->
后继层的元素由一条公式及前一[层]{.term-ref #stage}中的有限多个参数确定。本章把这些数据封装为[名字]{.term-intro #canonical-name}，证明一个[层]{.term-ref #stage}的每个可定义子集都有名字 (`names-complete`{.Agda})，并把名字良序化 (`nameOrder`{.Agda})，以便选出最小代表。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。

一个可定义子集通常有许多定义，所以要典范地选出其中一个，就需要给定义排序。定义是一条常元取自该[层]{.term-ref #stage}的公式。把常元换成新的变元，并把它们列成一个向量，就得到一条无参公式和一个参数向量，这一对就是名字。名字依次按三个键比较：公式的编码，它是一个遗传有限集，极限层上已有的序可以比较它；参数的个数；以及参数向量，后者按该[层]{.term-ref #stage}上给定的良序做字典序比较。本章回答三个问题：

- 名字指称什么？一个[层]{.term-ref #stage}的每个可定义子集都有名字吗？
- 三个键合起来是否构成名字上的严格良序？
- 能否在给定集合的名字中选出一个最小的名字？
<!--ja-->
後者段階の要素は、論理式と前の段階の有限個のパラメータによって定まる。本章はこのデータを[名前]{.term-intro #canonical-name}としてまとめ、段階の各定義可能部分集合が名前をもつことを示し (`names-complete`{.Agda})、名前を整列して (`nameOrder`{.Agda}) 最小の代表を選べるようにする。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。

定義可能部分集合には通常多くの定義があるので、その一つを正準に選ぶには、定義の間に順序が必要になる。定義とは、定数を段階から取る論理式である。定数を新しい変数に置き換えてベクトルに並べると、無パラメータの論理式とパラメータのベクトルが残り、この対が名前である。名前は三つの鍵で順に比較される。論理式の符号は、極限段階上の順序がすでに比較できる遺伝的有限集合である。次にパラメータの個数、最後にパラメータのベクトルであり、ベクトルは段階上に与えられた整列順序による辞書式順序で比較する。本章は三つの問いに答える。

- 名前は何を指し、段階の各定義可能部分集合は名前をもつか。
- 三つの鍵は合わせて、名前の上の狭義整列順序をなすか。
- 与えられた集合の名前の中から、最小の名前を選べるか。
<!--/-->

```agda
module L.Choice.CanonicalNames {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; hProp♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯ )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
import FOL.Semantics
open import FOL.Manipulation.ConstantMapping using ( mapTm; embed )
open import FOL.Manipulation.Relabelling using ( embed-⊨ )
open import FOL.Manipulation.ConstantOccurrences using ( countFo; constantsFo )
open import FOL.Manipulation.ParameterAbstraction using ( absFo; ⊨-abs₁ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; sett; sep; trunc; 𝒮ᵥ; locallySmall )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; ↪-inj )
open import V.Constructions {ℓ} Ω♯r using ( self∈sucV; #_; ω )
open import V.Coding {ℓ} Ω♯r using ( pr; module VCode )
open import L.Constructible {ℓ} Ω♯r using ( Lset; Lset-mono; 𝒟ₒ; 𝒟ₒ-inv )
open import L.Definability {ℓ} Ω♯r using ( module DefOf )
open import L.Ordinal {ℓ} Ω♯r using ( numeral-ord; #∈ω )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( ord∈Lset-suc )
open import L.Axioms.Basic {ℓ} Ω♯r using ( pr∈Lset-suc )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯r using ( Limit; inSome; limitOrder; Tri-map; leastExistsˢ )
open import L.WellOrder.Base {ℓ} using ( Tri; lt; eq; gt; SWO♯; IsLeast )
```

<!--en-->
## Formula codes in the limit stage

The first key of a name is the code of its formula. A parameter-free formula is built from variables and connectives alone, so its code is assembled from numerals by tagging and pairing, and every such set already belongs to the limit stage `Lset ω`{.Agda}, on which `limitOrder`{.Agda} compares. This section proves that membership by induction on the formula. The induction needs three facts about the limit stage: it contains the numerals, it contains the pair of any two of its members, and therefore it contains the tag of any of its members.

We read formulas in the structure `𝒮ᵥ`{.Agda} on the hierarchy `V♯`{.Agda}, whose truth values are the [null propositions]{.term-ref #null-proposition} `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}. Opening it brings the carrier `S`{.Agda} and the membership truth value `x ∈ˢ y`{.Agda} into scope, and `x ∈ᵗ y`{.Agda} is the type underlying that truth value.
<!--zh-->
## 公式编码属于极限层

名字的第一个键是其公式的编码。无参公式只由变元与联结词构成，所以它的编码仅靠加标签与取序对从数码搭成，每一个这样的集合都已属于极限层 `Lset ω`{.Agda}，而 `limitOrder`{.Agda} 正是在这一[层]{.term-ref #stage}上做比较。本节对公式归纳来证明这一归属。归纳需要极限层的三个事实：它含有数码，含有其任意两个元素的序对，因而也含有其任意元素的标签。

我们在累积层级 `V♯`{.Agda} 上的结构 `𝒮ᵥ`{.Agda} 中读公式，它的真值是[零化命题]{.term-ref #null-proposition} `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}。打开这个结构，载体 `S`{.Agda} 与成员关系真值 `x ∈ˢ y`{.Agda} 就进入作用域；`x ∈ᵗ y`{.Agda} 是该真值的底层类型。
<!--ja-->
## 論理式の符号は極限段階に属する

名前の第一の鍵は、その論理式の符号である。無パラメータの論理式は変数と結合子だけからなるので、その符号は数項にタグを付け、対をとることだけで組み立てられる。そのような集合はすべて極限段階 `Lset ω`{.Agda} にすでに属し、`limitOrder`{.Agda} が比較を行うのはこの段階である。本節は、この所属を論理式についての帰納法で証明する。帰納法に必要なのは、極限段階についての三つの事実である。数項を含み、任意の二つの要素の対を含み、したがって任意の要素のタグも含む。

論理式は、累積階層 `V♯`{.Agda} の上の構造 `𝒮ᵥ`{.Agda} で読む。その真理値は[零化命題]{.term-ref #null-proposition} `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} である。この構造を開くと、台 `S`{.Agda} と帰属の真理値 `x ∈ˢ y`{.Agda} が使えるようになり、`x ∈ᵗ y`{.Agda} はその真理値の基礎型である。
<!--/-->

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Stage numbers are natural numbers, and the proofs below add them; addition commutes (`+-comm`{.Agda}) when two stage numbers must be put in the same order. Later, an equality of names will be a path in a dependent pair, built from a path of arities and a path over it (`ΣPathP`{.Agda}, `toPathP`{.Agda}).
<!--zh-->
[层]{.term-ref #stage}的编号是自然数，下面的证明要把它们相加；当两个[层]{.term-ref #stage}编号需要调成同一顺序时，用到加法交换律 (`+-comm`{.Agda})。后面，名字的相等将是依值对中的路径，由元数之间的路径和其上方的路径构成 (`ΣPathP`{.Agda}、`toPathP`{.Agda})。
<!--ja-->
段階の番号は自然数であり、以下の証明はそれらを足す。二つの段階番号を同じ順序にそろえるときには、加法の可換性 (`+-comm`{.Agda}) を用いる。後に、名前の等しさは依存対の中のパスになる。これはアリティの間のパスと、その上のパスから作られる (`ΣPathP`{.Agda}、`toPathP`{.Agda})。
<!--/-->

```agda
open import Cubical.Data.Nat using ( +-comm )
open import Cubical.Foundations.Prelude using ( toPathP )
open import Cubical.Data.Sigma using ( ΣPathP )
```

<!--en-->
Arities are natural numbers, compared by their usual strict order: `_<_`{.Agda} is transitive (`<-trans`{.Agda}), irreflexive (`¬m<m`{.Agda}) and well-founded (`<-wellfounded`{.Agda}), and its trichotomy is decidable (`_≟_`{.Agda}). Well-founded induction on `ℕ`{.Agda} is provided by the module `WFI`{.Agda}. Transport along an equality of arities commutes with any function whose codomain does not depend on the arity (`constSubstCommSlice`{.Agda}). The identity equivalence `idEquiv`{.Agda} will present the type of names as its own small presentation.
<!--zh-->
元数是自然数，按通常的严格序比较：`_<_`{.Agda} 是传递的 (`<-trans`{.Agda})、非自反的 (`¬m<m`{.Agda})、良基的 (`<-wellfounded`{.Agda})，而且它的三分律是可判定的 (`_≟_`{.Agda})。`ℕ`{.Agda} 上的良基归纳由模块 `WFI`{.Agda} 提供。沿元数之间的相等做传输，与任何值域不依赖元数的函数可交换 (`constSubstCommSlice`{.Agda})。恒等等价 `idEquiv`{.Agda} 将把名字的类型作为它自己的小呈现。
<!--ja-->
アリティは自然数であり、通常の狭義順序で比較する。`_<_`{.Agda} は推移的 (`<-trans`{.Agda})、非反射的 (`¬m<m`{.Agda})、整礎 (`<-wellfounded`{.Agda}) であり、その三分律は決定可能である (`_≟_`{.Agda})。`ℕ`{.Agda} 上の整礎帰納法はモジュール `WFI`{.Agda} が与える。アリティの間の等式に沿った輸送は、余域がアリティに依存しない任意の関数と可換である (`constSubstCommSlice`{.Agda})。恒等同値 `idEquiv`{.Agda} は、名前の型をそれ自身の小さな提示として与える。
<!--/-->

```agda
open import Cubical.Foundations.Transport using ( constSubstCommSlice )
open import Cubical.Foundations.Equiv using ( idEquiv )
open import Cubical.Data.Nat.Order using ( _<_; <-trans; ¬m<m; <-wellfounded; _≟_ )
import Cubical.Data.Nat.Order as NatOrder
open import Cubical.Induction.WellFounded using ( module WFI )
```

<!--en-->
**Definition** (`AtStage`{.Agda}) A membership `x ∈ᵗ Lset ω`{.Agda} says, through `inSome`{.Agda}, only that `x`{.Agda} lies in some finite stage, and this is a sheaf existential, so the stage number cannot be read off as data. When the goal is a null proposition, as it will be, the sheaf existential can be eliminated and the number kept as an explicit pair: `AtStage x`{.Agda} is the type of numbers `k`{.Agda} together with a proof of `x ∈ᵗ Lset (# k)`{.Agda}.
<!--zh-->
**定义** (`AtStage`{.Agda}) 成员关系 `x ∈ᵗ Lset ω`{.Agda} 通过 `inSome`{.Agda} 只说明 `x`{.Agda} 属于某个有限层，而这是一个层化存在量化，[层]{.term-ref #stage}的编号不能作为数据读出。当目标是零化命题时 (下面正是如此)，可以消去层化存在量化，并把编号保留为显式的序对：`AtStage x`{.Agda} 是编号 `k`{.Agda} 连同 `x ∈ᵗ Lset (# k)`{.Agda} 的证明所构成的类型。
<!--ja-->
**定義** (`AtStage`{.Agda}) 帰属 `x ∈ᵗ Lset ω`{.Agda} は、`inSome`{.Agda} を通して、`x`{.Agda} がある有限段階に属することしか述べない。これは層化存在量化なので、段階の番号をデータとして取り出すことはできない。目標が零化命題であるとき (以下ではそうである)、層化存在量化を除去して、番号を明示的な対として保つことができる。`AtStage x`{.Agda} は、番号 `k`{.Agda} と `x ∈ᵗ Lset (# k)`{.Agda} の証明の対からなる型である。
<!--/-->

```agda
private
  AtStage : S → Type (ℓ-suc ℓ)
  AtStage x = Σ[ k ∶ ℕ ] (x ∈ᵗ Lset (# k))
```

<!--en-->
**Construction** (`raiseTo`{.Agda}) A member of an early stage stays a member of every later numbered stage. Recursion on the distance `d`{.Agda} moves a certificate from `Lset (# k)`{.Agda} to `Lset (# (d + k))`{.Agda}. Each step uses that the numeral `# (d + k)`{.Agda} belongs to its own successor (`self∈sucV`{.Agda}) and that stages grow along membership (`Lset-mono`{.Agda}).
<!--zh-->
**构造** (`raiseTo`{.Agda}) 较早[层]{.term-ref #stage}的元素仍是每个更晚的有编号[层]{.term-ref #stage}的元素。对距离 `d`{.Agda} 递归，把证明从 `Lset (# k)`{.Agda} 搬到 `Lset (# (d + k))`{.Agda}。每一步用到：数码 `# (d + k)`{.Agda} 属于它自己的后继 (`self∈sucV`{.Agda})，且各[层]{.term-ref #stage}沿成员关系递增 (`Lset-mono`{.Agda})。
<!--ja-->
**構成** (`raiseTo`{.Agda}) 早い段階の要素は、それより後のすべての番号付き段階の要素でもある。距離 `d`{.Agda} についての再帰で、証明を `Lset (# k)`{.Agda} から `Lset (# (d + k))`{.Agda} へ移す。各ステップでは、数項 `# (d + k)`{.Agda} がそれ自身の後者に属すること (`self∈sucV`{.Agda}) と、段階が帰属に沿って増大すること (`Lset-mono`{.Agda}) を用いる。
<!--/-->

```agda
  raiseTo : (x : S) (d k : ℕ) → x ∈ᵗ Lset (# k) → x ∈ᵗ Lset (# (d + k))
  raiseTo x 0       k h = h
  raiseTo x (suc d) k h = Lset-mono (self∈sucV (# (d + k))) (raiseTo x d k h)
```

<!--en-->
**Lemma** (`numeral∈limit`{.Agda}) Every numeral lies in the limit stage. By `numeral-ord`{.Agda} the numeral `# k`{.Agda} is an ordinal, so `ord∈Lset-suc`{.Agda} places it in `Lset (# (suc k))`{.Agda}, the stage numbered `suc k`{.Agda}. Since `# (suc k)`{.Agda} belongs to `ω`{.Agda} (`#∈ω`{.Agda}), `Lset-mono`{.Agda} lifts the membership to `Lset ω`{.Agda}.
<!--zh-->
**引理** (`numeral∈limit`{.Agda}) 每个数码都属于极限层。由 `numeral-ord`{.Agda}，数码 `# k`{.Agda} 是序数，所以 `ord∈Lset-suc`{.Agda} 把它放进 `Lset (# (suc k))`{.Agda}，即编号为 `suc k`{.Agda} 的[层]{.term-ref #stage}。又因为 `# (suc k)`{.Agda} 属于 `ω`{.Agda} (`#∈ω`{.Agda})，`Lset-mono`{.Agda} 把成员关系提升到 `Lset ω`{.Agda}。
<!--ja-->
**補題** (`numeral∈limit`{.Agda}) すべての数項は極限段階に属する。`numeral-ord`{.Agda} により数項 `# k`{.Agda} は順序数なので、`ord∈Lset-suc`{.Agda} がそれを `Lset (# (suc k))`{.Agda}、すなわち番号 `suc k`{.Agda} の段階に置く。`# (suc k)`{.Agda} は `ω`{.Agda} に属する (`#∈ω`{.Agda}) ので、`Lset-mono`{.Agda} が帰属を `Lset ω`{.Agda} へ持ち上げる。
<!--/-->

```agda
numeral∈limit : (k : ℕ) → (# k) ∈ᵗ Lset ω
numeral∈limit k = Lset-mono (#∈ω (suc k)) (ord∈Lset-suc (# k) (numeral-ord k))
```

<!--en-->
**Lemma** (`pr∈limit`{.Agda}) If `x`{.Agda} and `y`{.Agda} lie in the limit stage, so does the pair `pr x y`{.Agda}. The goal is a null proposition, so `rec♯`{.Agda} eliminates the sheaf existentials `inSome x hx`{.Agda} and `inSome y hy`{.Agda} in turn, and the helper `both`{.Agda} receives the two stage numbers.
<!--zh-->
**引理** (`pr∈limit`{.Agda}) 若 `x`{.Agda} 与 `y`{.Agda} 属于极限层，则序对 `pr x y`{.Agda} 也属于极限层。目标是零化命题，所以 `rec♯`{.Agda} 依次消去层化存在量化 `inSome x hx`{.Agda} 与 `inSome y hy`{.Agda}，辅助函数 `both`{.Agda} 接收这两个[层]{.term-ref #stage}编号。
<!--ja-->
**補題** (`pr∈limit`{.Agda}) `x`{.Agda} と `y`{.Agda} が極限段階に属するなら、対 `pr x y`{.Agda} も属する。目標は零化命題なので、`rec♯`{.Agda} が層化存在量化 `inSome x hx`{.Agda} と `inSome y hy`{.Agda} を順に除去し、補助関数 `both`{.Agda} が二つの段階番号を受け取る。
<!--/-->

```agda
pr∈limit : (x y : S) → x ∈ᵗ Lset ω → y ∈ᵗ Lset ω → pr x y ∈ᵗ Lset ω
pr∈limit x y hx hy = rec♯ ((pr x y ∈ Lset ω) .fst) ((pr x y ∈ Lset ω) .snd)
  (λ atX → rec♯ ((pr x y ∈ Lset ω) .fst) ((pr x y ∈ Lset ω) .snd) (both atX) (inSome y hy))
  (inSome x hx)
  where
```

<!--en-->
**Proof** Let `x`{.Agda} lie in the stage numbered `j`{.Agda} and `y`{.Agda} in the stage numbered `k`{.Agda}. Raising `x`{.Agda} by `k`{.Agda} steps and `y`{.Agda} by `j`{.Agda} steps puts both in the stages numbered `k + j`{.Agda} and `j + k`{.Agda}, which agree by `+-comm`{.Agda}. In this common stage `pr∈Lset-suc`{.Agda} puts the pair two stages later, in the stage numbered `suc (suc (k + j))`{.Agda}, and `#∈ω`{.Agda} with `Lset-mono`{.Agda} lifts it into `Lset ω`{.Agda}.
<!--zh-->
**证明** 设 `x`{.Agda} 属于编号为 `j`{.Agda} 的[层]{.term-ref #stage}，`y`{.Agda} 属于编号为 `k`{.Agda} 的[层]{.term-ref #stage}。把 `x`{.Agda} 提升 `k`{.Agda} 步、把 `y`{.Agda} 提升 `j`{.Agda} 步，二者便分别落在编号为 `k + j`{.Agda} 与 `j + k`{.Agda} 的[层]{.term-ref #stage}中，这两个编号由 `+-comm`{.Agda} 相等。在这个共同的[层]{.term-ref #stage}里，`pr∈Lset-suc`{.Agda} 把序对放到两[层]{.term-ref #stage}之后，即编号为 `suc (suc (k + j))`{.Agda} 的[层]{.term-ref #stage}，再由 `#∈ω`{.Agda} 与 `Lset-mono`{.Agda} 提升进 `Lset ω`{.Agda}。
<!--ja-->
**証明** `x`{.Agda} が番号 `j`{.Agda} の段階に、`y`{.Agda} が番号 `k`{.Agda} の段階に属するとする。`x`{.Agda} を `k`{.Agda} ステップ、`y`{.Agda} を `j`{.Agda} ステップ持ち上げると、両者はそれぞれ番号 `k + j`{.Agda} と `j + k`{.Agda} の段階に入る。この二つの番号は `+-comm`{.Agda} により等しい。この共通の段階で、`pr∈Lset-suc`{.Agda} が対を二つ後の段階、すなわち番号 `suc (suc (k + j))`{.Agda} の段階に置き、`#∈ω`{.Agda} と `Lset-mono`{.Agda} がそれを `Lset ω`{.Agda} に持ち上げる。
<!--/-->

```agda
  both : AtStage x → AtStage y → pr x y ∈ᵗ Lset ω
  both (j , hj) (k , hk) = Lset-mono (#∈ω (suc (suc (k + j))))
    (pr∈Lset-suc (# (k + j)) x y (raiseTo x k j hj)
      (subst (λ n → y ∈ᵗ Lset (# n)) (+-comm j k) (raiseTo y j k hk)))
```

<!--en-->
**Lemma** (`tag∈limit`{.Agda}) A tagged set `VCode.mkTag k x`{.Agda} is the pair of the numeral `# k`{.Agda} and `x`{.Agda}, so it lies in the limit stage whenever `x`{.Agda} does: this is `pr∈limit`{.Agda} applied to `numeral∈limit k`{.Agda}.
<!--zh-->
**引理** (`tag∈limit`{.Agda}) 带标签的集合 `VCode.mkTag k x`{.Agda} 是数码 `# k`{.Agda} 与 `x`{.Agda} 的序对，所以只要 `x`{.Agda} 属于极限层，它也属于极限层：这就是 `pr∈limit`{.Agda} 作用于 `numeral∈limit k`{.Agda}。
<!--ja-->
**補題** (`tag∈limit`{.Agda}) タグ付きの集合 `VCode.mkTag k x`{.Agda} は数項 `# k`{.Agda} と `x`{.Agda} の対なので、`x`{.Agda} が極限段階に属するなら、これも属する。これは `pr∈limit`{.Agda} を `numeral∈limit k`{.Agda} に適用したものである。
<!--/-->

```agda
tag∈limit : (k : ℕ) (x : S) → x ∈ᵗ Lset ω → VCode.mkTag k x ∈ᵗ Lset ω
tag∈limit k x h = pr∈limit (# k) x (numeral∈limit k) h
```

<!--en-->
**Lemma** (`codeTm∈limit`{.Agda}) The code of a term over the empty constant domain lies in the limit stage; the term is read in the working syntax through `mapTm ⊥*-rec`{.Agda}. A term is a constant or a variable. The constant case cannot occur, because the constant domain `⊥*`{.Agda} has no elements, and `⊥*-rec c`{.Agda} discharges it. A variable is coded by the tag `1` on the numeral of its index, so `tag∈limit`{.Agda} and `numeral∈limit`{.Agda} apply.
<!--zh-->
**引理** (`codeTm∈limit`{.Agda}) 常元域为空的词项，其编码属于极限层；这里词项经 `mapTm ⊥*-rec`{.Agda} 读入工作语法。词项是常元或变元。常元的情形不会出现，因为常元域 `⊥*`{.Agda} 没有元素，由 `⊥*-rec c`{.Agda} 排除。变元的编码是标签 `1` 加在其下标的数码上，所以 `tag∈limit`{.Agda} 与 `numeral∈limit`{.Agda} 适用。
<!--ja-->
**補題** (`codeTm∈limit`{.Agda}) 定数域が空である項の符号は極限段階に属する。項は `mapTm ⊥*-rec`{.Agda} を通して作業用の構文に読み込まれる。項は定数か変数である。定数域 `⊥*`{.Agda} には要素がないので、定数の場合は起こらず、`⊥*-rec c`{.Agda} がそれを排除する。変数の符号は、その添字の数項にタグ `1` を付けたものなので、`tag∈limit`{.Agda} と `numeral∈limit`{.Agda} が使える。
<!--/-->

```agda
codeTm∈limit : ∀ {n} (t : Term (⊥* {ℓ}) n) → VCode.⌜ mapTm ⊥*-rec t ⌝ᵗ ∈ᵗ Lset ω
codeTm∈limit (con c) = ⊥*-rec c
codeTm∈limit (var i) = tag∈limit 1 (# (toℕ i)) (numeral∈limit (toℕ i))
```

<!--en-->
**Lemma** (`code∈limit`{.Agda}) The code of every parameter-free formula lies in the limit stage. The proof is by induction on the formula: each clause is one application of `tag∈limit`{.Agda}, possibly after `pr∈limit`{.Agda}, to the induction hypotheses. The atomic formulas, membership and equality, carry the tags `0` and `1` on the pair of the codes of their two terms.
<!--zh-->
**引理** (`code∈limit`{.Agda}) 每条无参公式的编码都属于极限层。证明对公式归纳：每个子句都是把 `tag∈limit`{.Agda} (有时先用 `pr∈limit`{.Agda}) 作用于归纳假设。原子公式，即成员关系与相等，在其两个词项编码的序对上加标签 `0` 与 `1`。
<!--ja-->
**補題** (`code∈limit`{.Agda}) すべての無パラメータの論理式の符号は極限段階に属する。証明は論理式についての帰納法である。各節は、帰納法の仮定に `tag∈limit`{.Agda} を (ときには先に `pr∈limit`{.Agda} を) 一度適用するだけである。原子論理式である帰属と等号は、二つの項の符号の対にタグ `0` と `1` を付ける。
<!--/-->

```agda
code∈limit : ∀ {n} (χ : Formula (⊥* {ℓ}) n) → VCode.⌜ embed χ ⌝ ∈ᵗ Lset ω
code∈limit (t ∈̇ u)  = tag∈limit 0 _ (pr∈limit _ _ (codeTm∈limit t) (codeTm∈limit u))
code∈limit (t ≐ u)  = tag∈limit 1 _ (pr∈limit _ _ (codeTm∈limit t) (codeTm∈limit u))
```

<!--en-->
Conjunction, disjunction and implication carry the tags `2`, `3` and `4` on the pair of the codes of their two subformulas.
<!--zh-->
合取、析取与蕴涵在两个子公式编码的序对上加标签 `2`、`3` 与 `4`。
<!--ja-->
連言、選言、含意は、二つの部分論理式の符号の対にタグ `2`、`3`、`4` を付ける。
<!--/-->

```agda
code∈limit (φ ∧̇ ψ)  = tag∈limit 2 _ (pr∈limit _ _ (code∈limit φ) (code∈limit ψ))
code∈limit (φ ∨̇ ψ)  = tag∈limit 3 _ (pr∈limit _ _ (code∈limit φ) (code∈limit ψ))
code∈limit (φ ⇒̇ ψ)  = tag∈limit 4 _ (pr∈limit _ _ (code∈limit φ) (code∈limit ψ))
```

<!--en-->
Falsity `⊥̇`{.Agda} is the tag `5` on the numeral zero, and the quantifiers `∃̇`{.Agda} and `∀̇`{.Agda} carry the tags `6` and `7` on the code of their body.
<!--zh-->
假 `⊥̇`{.Agda} 是数码零上的标签 `5`；量词 `∃̇`{.Agda} 与 `∀̇`{.Agda} 在其辖域公式的编码上加标签 `6` 与 `7`。
<!--ja-->
偽 `⊥̇`{.Agda} は数項ゼロにタグ `5` を付けたものであり、量化子 `∃̇`{.Agda} と `∀̇`{.Agda} は、本体の符号にタグ `6` と `7` を付ける。
<!--/-->

```agda
code∈limit ⊥̇        = tag∈limit 5 _ (numeral∈limit 0)
code∈limit (∃̇ φ)    = tag∈limit 6 _ (code∈limit φ)
code∈limit (∀̇ φ)    = tag∈limit 7 _ (code∈limit φ)
```

<!--en-->
The bounded quantifiers `∀̇∈`{.Agda} and `∃̇∈`{.Agda} carry the tags `8` and `9` on the pair of the code of the bounding term and the code of the body. No clause inspects a constant, the only way an arbitrary set could enter a code.
<!--zh-->
有界量词 `∀̇∈`{.Agda} 与 `∃̇∈`{.Agda} 在「界定词项的编码」与「辖域公式的编码」所成的序对上加标签 `8` 与 `9`。没有任何子句查看常元，而常元正是任意集合进入编码的唯一途径。
<!--ja-->
有界量化子 `∀̇∈`{.Agda} と `∃̇∈`{.Agda} は、有界化する項の符号と本体の符号の対にタグ `8` と `9` を付ける。どの節も定数を調べない。任意の集合が符号に入りうるのは定数を通してだけだからである。
<!--/-->

```agda
code∈limit (∀̇∈ t φ) = tag∈limit 8 _ (pr∈limit _ _ (codeTm∈limit t) (code∈limit φ))
code∈limit (∃̇∈ t φ) = tag∈limit 9 _ (pr∈limit _ _ (codeTm∈limit t) (code∈limit φ))
```

<!--en-->
**Construction** (`limitCode`{.Agda}) The order on the limit stage compares elements of `Limit`{.Agda}, that is, a set together with a certificate that it belongs to `Lset ω`{.Agda}. The first key of a name is therefore the code of the formula paired with the certificate `code∈limit χ`{.Agda}.
<!--zh-->
**构造** (`limitCode`{.Agda}) 极限层上的序比较 `Limit`{.Agda} 的元素，即一个集合连同它属于 `Lset ω`{.Agda} 的证明。因此名字的第一个键，是公式的编码与证明 `code∈limit χ`{.Agda} 所成的对。
<!--ja-->
**構成** (`limitCode`{.Agda}) 極限段階上の順序は `Limit`{.Agda} の要素、すなわち集合と、それが `Lset ω`{.Agda} に属することの証明の対を比較する。したがって名前の第一の鍵は、論理式の符号と証明 `code∈limit χ`{.Agda} の対である。
<!--/-->

```agda
limitCode : ∀ {n} → Formula (⊥* {ℓ}) n → Limit
limitCode χ = VCode.⌜ embed χ ⌝ , code∈limit χ
```

<!--en-->
**Lemma** (`code-shift`{.Agda}) Once two names have equal arities `i`{.Agda} and `j`{.Agda}, their formulas have types `Formula ⊥* (suc i)`{.Agda} and `Formula ⊥* (suc j)`{.Agda}, which are equal only by a path `e : i ≡ j`{.Agda}, so one formula must be transported along `e`{.Agda} before the two can be compared. The code does not notice the transport: the coding takes values in the fixed type `S`{.Agda}, which does not depend on the arity, and a function into a constant family commutes with transport (`constSubstCommSlice`{.Agda}). The equality is stated from the code of the transported formula back to the code of the original.
<!--zh-->
**引理** (`code-shift`{.Agda}) 两个名字的元数 `i`{.Agda} 与 `j`{.Agda} 相等之后，它们的公式分别属于类型 `Formula ⊥* (suc i)`{.Agda} 与 `Formula ⊥* (suc j)`{.Agda}，这两个类型只靠路径 `e : i ≡ j`{.Agda} 相等，所以要先把一条公式沿 `e`{.Agda} 传输，才能比较二者。编码察觉不到这次传输：编码取值于固定的类型 `S`{.Agda}，它不依赖元数，而指向常值族的函数与传输可交换 (`constSubstCommSlice`{.Agda})。等式的方向是从被传输公式的编码回到原公式的编码。
<!--ja-->
**補題** (`code-shift`{.Agda}) 二つの名前のアリティ `i`{.Agda} と `j`{.Agda} が等しいとき、その論理式の型 `Formula ⊥* (suc i)`{.Agda} と `Formula ⊥* (suc j)`{.Agda} はパス `e : i ≡ j`{.Agda} によってしか等しくないので、二つを比較する前に一方の論理式を `e`{.Agda} に沿って輸送しなければならない。符号はこの輸送に気づかない。符号化の値は固定された型 `S`{.Agda} にあってアリティに依存せず、定値族への関数は輸送と可換だからである (`constSubstCommSlice`{.Agda})。等式は、輸送された論理式の符号から元の論理式の符号へ向かう向きで述べる。
<!--/-->

```agda
code-shift : {i j : ℕ} (e : i ≡ j) (χ : Formula (⊥* {ℓ}) (suc i))
           → VCode.⌜ embed (subst (λ k → Formula (⊥* {ℓ}) (suc k)) e χ) ⌝ ≡ VCode.⌜ embed χ ⌝
code-shift e χ = sym (constSubstCommSlice
  (λ k → Formula (⊥* {ℓ}) (suc k)) S (λ _ ψ → VCode.⌜ embed ψ ⌝) e χ)
```

<!--en-->
## A formula is determined by its code

Two names with the same code and the same arity must have the same formula; otherwise the equality case of the trichotomy below could not conclude that the names are equal. The coding of the preceding chapters is injective on formulas over the carrier `S`{.Agda}. For parameter-free formulas we need injectivity after the embedding `embed`{.Agda} into that syntax. We obtain it from an erasure that undoes the embedding: it sends each constant to the variable of index zero, which exists at arity `suc n`{.Agda}, and changes nothing else.
<!--zh-->
## 公式由其编码确定

编码相同且元数相同的两个名字，必须有相同的公式；否则下面三分律的相等情形就无法断定这两个名字相等。前面章节中的编码在载体 `S`{.Agda} 上的公式上是单射。对于无参公式，我们需要的是经 `embed`{.Agda} 嵌入该语法之后的单射性。我们由一个擦除函数得到它，擦除函数撤销这个嵌入：它把每个常元送到下标为零的变元 (在元数 `suc n`{.Agda} 处这个变元存在)，其余一概不变。
<!--ja-->
## 論理式はその符号で定まる

符号が同じでアリティも同じ二つの名前は、同じ論理式をもたなければならない。そうでなければ、後の三分律の等号の場合で、二つの名前が等しいと結論できない。前の章の符号化は、台 `S`{.Agda} 上の論理式について単射である。無パラメータの論理式については、その構文への埋め込み `embed`{.Agda} の後での単射性が必要になる。これは、埋め込みを取り消す消去によって得られる。消去は各定数を添字ゼロの変数へ送り、アリティ `suc n`{.Agda} ではこの変数が存在する。それ以外は何も変えない。
<!--/-->

<!--en-->
**Construction** (`eraseTm`{.Agda}) On terms, erasure sends a constant to the variable `var zero`{.Agda} and leaves a variable alone. The target has arity `suc n`{.Agda}, so the variable of index zero is always available.
<!--zh-->
**构造** (`eraseTm`{.Agda}) 对词项，擦除把常元送到变元 `var zero`{.Agda}，变元则保持不变。目标的元数是 `suc n`{.Agda}，所以下标为零的变元总是可用的。
<!--ja-->
**構成** (`eraseTm`{.Agda}) 項に対して、消去は定数を変数 `var zero`{.Agda} に送り、変数はそのままにする。行き先のアリティは `suc n`{.Agda} なので、添字ゼロの変数はつねに使える。
<!--/-->

```agda
private
  eraseTm : ∀ {n} → Term S (suc n) → Term (⊥* {ℓ}) (suc n)
  eraseTm (con x) = var zero
  eraseTm (var i) = var i
```

<!--en-->
**Construction** (`eraseFo`{.Agda}) On formulas, erasure acts clause by clause, taking each constructor to itself. The atomic formulas erase their two terms.
<!--zh-->
**构造** (`eraseFo`{.Agda}) 对公式，擦除逐个子句作用，把每个构造子送到它自己。原子公式擦除它们的两个词项。
<!--ja-->
**構成** (`eraseFo`{.Agda}) 論理式に対して、消去は節ごとに働き、各構成子をそれ自身に送る。原子論理式は二つの項を消去する。
<!--/-->

```agda
  eraseFo : ∀ {n} → Formula S (suc n) → Formula (⊥* {ℓ}) (suc n)

  eraseFo (t ∈̇ u)  = eraseTm t ∈̇ eraseTm u
  eraseFo (t ≐ u)  = eraseTm t ≐ eraseTm u
```

<!--en-->
The three binary connectives erase both subformulas.
<!--zh-->
三个二元联结词擦除两个子公式。
<!--ja-->
三つの二項結合子は、二つの部分論理式を消去する。
<!--/-->

```agda
  eraseFo (φ ∧̇ ψ)  = eraseFo φ ∧̇ eraseFo ψ
  eraseFo (φ ∨̇ ψ)  = eraseFo φ ∨̇ eraseFo ψ
  eraseFo (φ ⇒̇ ψ)  = eraseFo φ ⇒̇ eraseFo ψ
```

<!--en-->
Falsity is unchanged, and the quantifiers rebuild themselves around the erased body; the bounded quantifiers also erase their bounding term.
<!--zh-->
假保持不变，量词在擦除后的辖域公式外重新搭起自己；有界量词还要擦除它们的界定词项。
<!--ja-->
偽はそのままであり、量化子は消去した本体のまわりに自分自身を作り直す。有界量化子は有界化する項も消去する。
<!--/-->

```agda
  eraseFo ⊥̇        = ⊥̇
  eraseFo (∃̇ φ)    = ∃̇ eraseFo φ
  eraseFo (∀̇ φ)    = ∀̇ eraseFo φ
  eraseFo (∀̇∈ t φ) = ∀̇∈ (eraseTm t) (eraseFo φ)
  eraseFo (∃̇∈ t φ) = ∃̇∈ (eraseTm t) (eraseFo φ)
```

<!--en-->
**Lemma** (`eraseTm-embed`{.Agda}) For a term without constants, erasing its embedding returns the term. The constant case is impossible, since the constant domain is empty, and the variable case is `refl`{.Agda}.
<!--zh-->
**引理** (`eraseTm-embed`{.Agda}) 对不含常元的词项，擦除它的嵌入会还原该词项。常元的情形不可能出现，因为常元域为空；变元的情形是 `refl`{.Agda}。
<!--ja-->
**補題** (`eraseTm-embed`{.Agda}) 定数を含まない項については、その埋め込みを消去すると元の項に戻る。定数域が空なので定数の場合は起こらず、変数の場合は `refl`{.Agda} である。
<!--/-->

```agda
  eraseTm-embed : ∀ {n} (t : Term (⊥* {ℓ}) (suc n))
                → eraseTm (mapTm ⊥*-rec t) ≡ t
  eraseTm-embed (con c) = ⊥*-rec c
  eraseTm-embed (var i) = refl
```

<!--en-->
**Lemma** (`eraseFo-embed`{.Agda}) The same holds for formulas, by induction on the formula. The atomic clauses apply `cong₂`{.Agda} to the equalities for the two terms.
<!--zh-->
**引理** (`eraseFo-embed`{.Agda}) 对公式同样成立，证明对公式归纳。原子子句把 `cong₂`{.Agda} 作用于两个词项的相等。
<!--ja-->
**補題** (`eraseFo-embed`{.Agda}) 論理式についても同じことが成り立つ。証明は論理式についての帰納法である。原子論理式の節は、二つの項についての等式に `cong₂`{.Agda} を適用する。
<!--/-->

```agda
  eraseFo-embed : ∀ {n} (χ : Formula (⊥* {ℓ}) (suc n)) → eraseFo (embed χ) ≡ χ

  eraseFo-embed (t ∈̇ u)  = cong₂ _∈̇_ (eraseTm-embed t) (eraseTm-embed u)
  eraseFo-embed (t ≐ u)  = cong₂ _≐_ (eraseTm-embed t) (eraseTm-embed u)
```

<!--en-->
The binary connectives apply `cong₂`{.Agda} to the equalities for the two subformulas.
<!--zh-->
二元联结词把 `cong₂`{.Agda} 作用于两个子公式的相等。
<!--ja-->
二項結合子は、二つの部分論理式についての等式に `cong₂`{.Agda} を適用する。
<!--/-->

```agda
  eraseFo-embed (φ ∧̇ ψ)  = cong₂ _∧̇_ (eraseFo-embed φ) (eraseFo-embed ψ)
  eraseFo-embed (φ ∨̇ ψ)  = cong₂ _∨̇_ (eraseFo-embed φ) (eraseFo-embed ψ)
  eraseFo-embed (φ ⇒̇ ψ)  = cong₂ _⇒̇_ (eraseFo-embed φ) (eraseFo-embed ψ)
```

<!--en-->
Falsity is `refl`{.Agda}. The quantifiers apply `cong`{.Agda} to the equality for the body, and the bounded quantifiers apply `cong₂`{.Agda} to the equalities for the bounding term and the body.
<!--zh-->
假的情形是 `refl`{.Agda}。量词把 `cong`{.Agda} 作用于辖域公式的相等；有界量词把 `cong₂`{.Agda} 作用于界定词项与辖域公式的相等。
<!--ja-->
偽の場合は `refl`{.Agda} である。量化子は本体についての等式に `cong`{.Agda} を適用し、有界量化子は、有界化する項と本体についての等式に `cong₂`{.Agda} を適用する。
<!--/-->

```agda
  eraseFo-embed ⊥̇        = refl
  eraseFo-embed (∃̇ φ)    = cong ∃̇_ (eraseFo-embed φ)
  eraseFo-embed (∀̇ φ)    = cong ∀̇_ (eraseFo-embed φ)
  eraseFo-embed (∀̇∈ t φ) = cong₂ ∀̇∈ (eraseTm-embed t) (eraseFo-embed φ)
  eraseFo-embed (∃̇∈ t φ) = cong₂ ∃̇∈ (eraseTm-embed t) (eraseFo-embed φ)
```

<!--en-->
**Lemma** (`code-inj`{.Agda}) Parameter-free formulas of the same arity with equal codes are equal.

**Proof** Injectivity of the coding turns equal codes into an equality of the embedded formulas. Erasing both sides keeps the equality, and `eraseFo-embed`{.Agda} returns each side to the original formula, so the three paths compose to `χ ≡ ψ`{.Agda}.
<!--zh-->
**引理** (`code-inj`{.Agda}) 元数相同的无参公式，若编码相等，则公式相等。

**证明** 编码的单射性把相等的编码变成嵌入后公式的相等。对两边做擦除，相等依然成立，而 `eraseFo-embed`{.Agda} 把每一边送回原公式，于是三条路径复合为 `χ ≡ ψ`{.Agda}。
<!--ja-->
**補題** (`code-inj`{.Agda}) アリティが同じ無パラメータの論理式は、符号が等しければ等しい。

**証明** 符号化の単射性により、等しい符号は埋め込まれた論理式の等式になる。両辺を消去しても等式は保たれ、`eraseFo-embed`{.Agda} が各辺を元の論理式に戻すので、三つのパスを合成して `χ ≡ ψ`{.Agda} が得られる。
<!--/-->

```agda
code-inj : ∀ {n} (χ ψ : Formula (⊥* {ℓ}) (suc n))
         → VCode.⌜ embed χ ⌝ ≡ VCode.⌜ embed ψ ⌝ → χ ≡ ψ
code-inj χ ψ e = sym (eraseFo-embed χ)
               ∙ cong eraseFo (VCode.⌜⌝-inj (embed χ) (embed ψ) e)
               ∙ eraseFo-embed ψ
```

<!--en-->
## Names and what they denote

Everything from here on is relative to a stage `A`{.Agda} and a strict well-order `w`{.Agda} of its canonical presentation `⟪ A ⟫`{.Agda}, the small type of indices of its members. The third key of a name compares parameters, so the order on names needs the order `w`{.Agda} on parameters, and both are parameters of the module `Naming`{.Agda}. A name is a number `k`{.Agda}, a parameter-free formula with `suc k`{.Agda} variable positions, and a vector of `k`{.Agda} parameters from `⟪ A ⟫`{.Agda}. The variable of index zero is the one over which a subset is carved, and the other variables receive the parameters.
<!--zh-->
## 名字及其指称

从这里起，一切都相对于一个[层]{.term-ref #stage} `A`{.Agda} 和它的典范呈现 `⟪ A ⟫`{.Agda} (其元素的小索引类型) 上的一个严格良序 `w`{.Agda}。名字的第三个键比较参数，所以名字上的序需要参数上的序 `w`{.Agda}，二者都是模块 `Naming`{.Agda} 的参数。名字由三部分构成：一个数 `k`{.Agda}，一条含 `suc k`{.Agda} 个变元位置的无参公式，以及 `⟪ A ⟫`{.Agda} 中 `k`{.Agda} 个参数的向量。下标为零的变元是用来切出子集的那一个，其余变元接收参数。
<!--ja-->
## 名前とその指すもの

ここから先は、すべて一つの段階 `A`{.Agda} と、その正準な提示 `⟪ A ⟫`{.Agda} (要素の小さな添字の型) 上の狭義整列順序 `w`{.Agda} に相対的である。名前の第三の鍵はパラメータを比較するので、名前の上の順序にはパラメータの上の順序 `w`{.Agda} が必要であり、両者ともモジュール `Naming`{.Agda} の引数である。名前は、数 `k`{.Agda}、変数位置を `suc k`{.Agda} 個もつ無パラメータの論理式、`⟪ A ⟫`{.Agda} のパラメータ `k`{.Agda} 個のベクトルからなる。添字ゼロの変数は部分集合を切り出すための変数であり、他の変数がパラメータを受け取る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Naming (A : S) (w : SWO♯ ⟪ A ⟫) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The semantics of a stage is the inner one. `DefOf A`{.Agda} restricts the structure `𝒮ᵥ`{.Agda} to the members of `A`{.Agda}: its satisfaction relation `_⊨ᵐ_`{.Agda} interprets constants in `⟪ A ⟫`{.Agda} and quantifies only over members of `A`{.Agda}. This is the notion of satisfaction by which the definable power set `𝒟ₒ`{.Agda} is defined, so names will denote exactly the subsets that formulas define.
<!--zh-->
[层]{.term-ref #stage}的语义是内部语义。`DefOf A`{.Agda} 把结构 `𝒮ᵥ`{.Agda} 限制到 `A`{.Agda} 的元素上：它的满足关系 `_⊨ᵐ_`{.Agda} 在 `⟪ A ⟫`{.Agda} 中解释常元，并且只在 `A`{.Agda} 的元素上量化。可定义幂集 `𝒟ₒ`{.Agda} 正是用这一满足关系定义的，所以名字所指称的，恰是公式所定义的那些子集。
<!--ja-->
段階の意味論は内部のものである。`DefOf A`{.Agda} は構造 `𝒮ᵥ`{.Agda} を `A`{.Agda} の要素に制限する。その充足関係 `_⊨ᵐ_`{.Agda} は定数を `⟪ A ⟫`{.Agda} で解釈し、`A`{.Agda} の要素の上だけで量化する。定義可能冪集合 `𝒟ₒ`{.Agda} はこの充足関係で定義されているので、名前が指すのは、論理式が定義する部分集合にちょうど一致する。
<!--/-->

```agda
  module DA = DefOf A
  open DA using ( _⊨ᵐ_ )
```

<!--en-->
**Definition** (`Name`{.Agda}) A name is a number `k`{.Agda}, a parameter-free formula with `suc k`{.Agda} variable positions, and a vector of `k`{.Agda} parameters. The length of the vector is the arity `k`{.Agda}, so a name cannot pair a formula with the wrong number of parameters. Names form a type in `Type ℓ`{.Agda}, so they are small.
<!--zh-->
**定义** (`Name`{.Agda}) 名字由一个数 `k`{.Agda}、一条含 `suc k`{.Agda} 个变元位置的无参公式、以及 `k`{.Agda} 个参数的向量构成。向量的长度就是元数 `k`{.Agda}，所以名字不可能把公式配上个数不对的参数。名字构成 `Type ℓ`{.Agda} 中的类型，因此是小的。
<!--ja-->
**定義** (`Name`{.Agda}) 名前は、数 `k`{.Agda}、変数位置を `suc k`{.Agda} 個もつ無パラメータの論理式、`k`{.Agda} 個のパラメータのベクトルからなる。ベクトルの長さがアリティ `k`{.Agda} なので、名前が論理式に個数の合わないパラメータを組み合わせることはない。名前は `Type ℓ`{.Agda} の型をなし、したがって小さい。
<!--/-->

```agda
  Name : Type ℓ
  Name = Σ[ k ∶ ℕ ] (Formula (⊥* {ℓ}) (suc k) × Vec ⟪ A ⟫ k)
```

<!--en-->
**Construction** (`arity`{.Agda} `formula`{.Agda} `params`{.Agda}) The three components of a name are read off by projections.

- `arity`{.Agda} The number `k`{.Agda}, which is the second key.
- `formula`{.Agda} The formula, at `suc (arity a)`{.Agda} variable positions.
- `params`{.Agda} The vector of parameters, of length `arity a`{.Agda}.

Their types depend on the name itself, and this dependence is the source of every transport in the comparison of names.
<!--zh-->
**构造** (`arity`{.Agda} `formula`{.Agda} `params`{.Agda}) 名字的三个分量由投影读出。

- `arity`{.Agda} 数 `k`{.Agda}，它是第二个键。
- `formula`{.Agda} 公式，含 `suc (arity a)`{.Agda} 个变元位置。
- `params`{.Agda} 参数向量，长度为 `arity a`{.Agda}。

它们的类型依赖于名字本身，这种依赖是名字比较中每一次传输的来源。
<!--ja-->
**構成** (`arity`{.Agda} `formula`{.Agda} `params`{.Agda}) 名前の三つの成分は射影で読み出す。

- `arity`{.Agda} 数 `k`{.Agda}。これが第二の鍵である。
- `formula`{.Agda} 論理式。変数位置を `suc (arity a)`{.Agda} 個もつ。
- `params`{.Agda} パラメータのベクトル。長さは `arity a`{.Agda} である。

これらの型は名前自身に依存し、この依存が、名前の比較に現れるすべての輸送の源である。
<!--/-->

```agda
  arity : Name → ℕ
  arity a = a .fst

  formula : (a : Name) → Formula (⊥* {ℓ}) (suc (arity a))
  formula a = a .snd .fst
```

<!--en-->
The vector of parameters is the third component.
<!--zh-->
参数向量是第三个分量。
<!--ja-->
パラメータのベクトルは第三の成分である。
<!--/-->

```agda
  params : (a : Name) → Vec ⟪ A ⟫ (arity a)
  params a = a .snd .snd
```

<!--en-->
**Construction** (`codeOf`{.Agda}) The first key of a name is the code of its formula, as an element of `Limit`{.Agda}.
<!--zh-->
**构造** (`codeOf`{.Agda}) 名字的第一个键是其公式的编码，作为 `Limit`{.Agda} 的元素。
<!--ja-->
**構成** (`codeOf`{.Agda}) 名前の第一の鍵は、その論理式の符号であり、`Limit`{.Agda} の要素として扱う。
<!--/-->

```agda
  codeOf : Name → Limit
  codeOf a = limitCode (formula a)
```

<!--en-->
Satisfaction of formulas in the restricted structure, with truth values in the null propositions, is given by the semantics of `DA.𝒮M`{.Agda}. We open it privately as `SemM`{.Agda}; it is used below to compare two interpretations of the constants.
<!--zh-->
公式在受限结构中的满足关系，其真值取在零化命题中，由 `DA.𝒮M`{.Agda} 的语义给出。我们把它作为 `SemM`{.Agda} 私有地打开；下面要用它来比较常元的两种解释。
<!--ja-->
制限した構造での論理式の充足関係は、真理値を零化命題にとり、`DA.𝒮M`{.Agda} の意味論が与える。これを `SemM`{.Agda} として非公開に開く。以下では、定数の二つの解釈を比較するために使う。
<!--/-->

```agda
  private module SemM = FOL.Semantics DA.𝒮M (sheafTruth DA.SM)
```

<!--en-->
**Construction** (`subsetOf`{.Agda}) A predicate on `⟪ A ⟫`{.Agda} with values in `hProp ℓ`{.Agda} determines a subset of `A`{.Agda}: the set presented by the pairs of an index `m`{.Agda} and a proof of the predicate at `m`{.Agda}, each pair sent to the member `⟪ A ⟫↪ m`{.Agda}. The index type lies in `Type ℓ`{.Agda}, as `sett`{.Agda} requires; this is why the predicate must be valued in small propositions, not in the null propositions `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}, whose underlying types are one level higher.
<!--zh-->
**构造** (`subsetOf`{.Agda}) `⟪ A ⟫`{.Agda} 上取值于 `hProp ℓ`{.Agda} 的谓词确定 `A`{.Agda} 的一个子集：它是由「索引 `m`{.Agda} 与谓词在 `m`{.Agda} 处的证明」所成的对呈现的集合，每个对送到元素 `⟪ A ⟫↪ m`{.Agda}。索引类型位于 `Type ℓ`{.Agda}，这是 `sett`{.Agda} 所要求的；所以谓词必须取值于小命题，而不能取值于零化命题 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}，后者的底层类型高一等级。
<!--ja-->
**構成** (`subsetOf`{.Agda}) `⟪ A ⟫`{.Agda} 上の `hProp ℓ`{.Agda} に値をとる述語は、`A`{.Agda} の部分集合を定める。それは、添字 `m`{.Agda} と `m`{.Agda} での述語の証明の対によって提示される集合であり、各対は要素 `⟪ A ⟫↪ m`{.Agda} に送られる。添字の型は `sett`{.Agda} が要求するとおり `Type ℓ`{.Agda} にある。述語が小さな命題に値をとらなければならず、零化命題 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} に値をとれないのはこのためである。零化命題の基礎型は一つ上のレベルにある。
<!--/-->

```agda
  private
    subsetOf : (⟪ A ⟫ → hProp ℓ) → S
    subsetOf P = sett (Σ[ m ∶ ⟪ A ⟫ ] ⟨ P m ⟩) (λ p → ⟪ A ⟫↪ (p .fst))
```

<!--en-->
**Construction** (`environment`{.Agda}) The environment of a name `a`{.Agda} at a candidate member `m`{.Agda} assigns `m`{.Agda} to the variable of index zero and the parameters of `a`{.Agda} to the remaining variables. All of them are read through the embedding `DA.ι`{.Agda} into the members of `A`{.Agda} of the restricted structure. Its length is `suc (arity a)`{.Agda}, the number of variable positions of the formula.
<!--zh-->
**构造** (`environment`{.Agda}) 名字 `a`{.Agda} 在候选元素 `m`{.Agda} 处的环境，把 `m`{.Agda} 指派给下标为零的变元，把 `a`{.Agda} 的参数指派给其余变元。它们都经嵌入 `DA.ι`{.Agda} 读成受限结构中 `A`{.Agda} 的元素。环境的长度是 `suc (arity a)`{.Agda}，恰为公式的变元位置数。
<!--ja-->
**構成** (`environment`{.Agda}) 名前 `a`{.Agda} の、候補の要素 `m`{.Agda} での環境は、添字ゼロの変数に `m`{.Agda} を、残りの変数に `a`{.Agda} のパラメータを割り当てる。すべては埋め込み `DA.ι`{.Agda} を通して、制限した構造の `A`{.Agda} の要素として読む。その長さは `suc (arity a)`{.Agda} であり、論理式の変数位置の数に等しい。
<!--/-->

```agda
  environment : (a : Name) → ⟪ A ⟫ → Vec DA.SM (suc (arity a))
  environment a m = DA.ι m ∷ map DA.ι (params a)
```

<!--en-->
**Construction** (`satAt`{.Agda}) The satisfaction of the formula of `a`{.Agda} at the environment of `m`{.Agda} is a null proposition of `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}, one level too large for `subsetOf`{.Agda}. It has a small copy all the same, because every quantifier of the restricted structure ranges over the small type of members of `A`{.Agda}: `DA.⊨ᵐ-small`{.Agda} returns a proposition of level `ℓ`{.Agda} that is equivalent to it, and `satAt a m`{.Agda} is that proposition.
<!--zh-->
**构造** (`satAt`{.Agda}) `a`{.Agda} 的公式在 `m`{.Agda} 的环境中的满足，是 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 中的零化命题，对 `subsetOf`{.Agda} 来说高了一等级。它仍然有小副本，因为受限结构的每个量词都在 `A`{.Agda} 的小成员类型上取值：`DA.⊨ᵐ-small`{.Agda} 返回一个与之等价的等级 `ℓ`{.Agda} 的命题，`satAt a m`{.Agda} 就是这个命题。
<!--ja-->
**構成** (`satAt`{.Agda}) `a`{.Agda} の論理式の `m`{.Agda} の環境での充足は `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の零化命題であり、`subsetOf`{.Agda} には一つレベルが高すぎる。それでも小さな複製をもつ。制限した構造の量化子はどれも `A`{.Agda} の小さな成員の型を動くからである。`DA.⊨ᵐ-small`{.Agda} はそれと同値なレベル `ℓ`{.Agda} の命題を返し、`satAt a m`{.Agda} はその命題である。
<!--/-->

```agda
  satAt : (a : Name) → ⟪ A ⟫ → hProp ℓ
  satAt a m = DA.⊨ᵐ-small (embed (formula a)) (environment a m) .fst
```

<!--en-->
**Construction** (`denote`{.Agda}) The denotation of a name is the subset of `A`{.Agda} of the members that satisfy its formula.
<!--zh-->
**构造** (`denote`{.Agda}) 名字的指称，是 `A`{.Agda} 中满足其公式的那些元素构成的子集。
<!--ja-->
**構成** (`denote`{.Agda}) 名前の指すものは、`A`{.Agda} の要素のうち、その論理式を満たすものからなる部分集合である。
<!--/-->

```agda
  denote : Name → S
  denote a = subsetOf (satAt a)
```

<!--en-->
**Lemma** (`denote-mem`{.Agda}) A member `m`{.Agda} of `A`{.Agda} belongs to the denotation of `a`{.Agda} exactly when the restricted structure satisfies the formula of `a`{.Agda} in the environment of `m`{.Agda}; the two truth values are equal. The small proposition `satAt a m`{.Agda} is only an encoding of this satisfaction, and the equivalence inside `DA.⊨ᵐ-small`{.Agda} carries it back and forth. Null propositions are equal when their underlying types are logically equivalent (`hProp♯≡`{.Agda}), so two implications suffice.
<!--zh-->
**引理** (`denote-mem`{.Agda}) `A`{.Agda} 的元素 `m`{.Agda} 属于 `a`{.Agda} 的指称，当且仅当受限结构在 `m`{.Agda} 的环境中满足 `a`{.Agda} 的公式；这两个真值相等。小命题 `satAt a m`{.Agda} 只是这一满足关系的编码，`DA.⊨ᵐ-small`{.Agda} 内部的等价把它前后搬运。零化命题只要底层类型逻辑等价就相等 (`hProp♯≡`{.Agda})，所以只需两个蕴涵。
<!--ja-->
**補題** (`denote-mem`{.Agda}) `A`{.Agda} の要素 `m`{.Agda} が `a`{.Agda} の指すものに属するのは、制限した構造が `m`{.Agda} の環境で `a`{.Agda} の論理式を満たすときであり、かつそのときに限る。二つの真理値は等しい。小さな命題 `satAt a m`{.Agda} はこの充足の符号化にすぎず、`DA.⊨ᵐ-small`{.Agda} の中の同値がそれを行き来させる。零化命題は基礎型が論理的に同値であれば等しい (`hProp♯≡`{.Agda}) ので、二つの含意で足りる。
<!--/-->

```agda
  denote-mem : (a : Name) (m : ⟪ A ⟫)
             → (⟪ A ⟫↪ m ∈ˢ denote a) ≡ (environment a m ⊨ᵐ embed (formula a))
  denote-mem a m = hProp♯≡ fwd bwd
    where
```

<!--en-->
**Proof** For the forward direction, membership in the set built by `subsetOf`{.Agda} is a sheaf existential and the goal is a null proposition, so `rec♯`{.Agda} yields an index `m'`{.Agda}, a proof of `satAt a m'`{.Agda}, and an equality of the embedded members. The embedding is injective (`↪-inj`{.Agda}), so `m'`{.Agda} is `m`{.Agda}, and the proof can be transported along it. The inverse of the equivalence in `DA.⊨ᵐ-small`{.Agda} then gives satisfaction.
<!--zh-->
**证明** 先看正向。由 `subsetOf`{.Agda} 构造的集合的成员关系是层化存在量化，而目标是零化命题，所以 `rec♯`{.Agda} 给出索引 `m'`{.Agda}、`satAt a m'`{.Agda} 的证明，以及嵌入后元素之间的相等。嵌入是单射 (`↪-inj`{.Agda})，所以 `m'`{.Agda} 就是 `m`{.Agda}，证明可以沿此相等传输。再用 `DA.⊨ᵐ-small`{.Agda} 中等价的逆，就得到满足关系。
<!--ja-->
**証明** 順方向から示す。`subsetOf`{.Agda} が作る集合への帰属は層化存在量化であり、目標は零化命題なので、`rec♯`{.Agda} が添字 `m'`{.Agda}、`satAt a m'`{.Agda} の証明、埋め込まれた要素の間の等式を与える。埋め込みは単射 (`↪-inj`{.Agda}) なので `m'`{.Agda} は `m`{.Agda} であり、証明はこの等式に沿って輸送できる。`DA.⊨ᵐ-small`{.Agda} の中の同値の逆を適用すると、充足が得られる。
<!--/-->

```agda
    fwd : ⟪ A ⟫↪ m ∈ᵗ denote a → ⟨ environment a m ⊨ᵐ embed (formula a) ⟩♯
    fwd = rec♯ ((environment a m ⊨ᵐ embed (formula a)) .fst) ((environment a m ⊨ᵐ embed (formula a)) .snd)
      λ t → invEq (DA.⊨ᵐ-small (embed (formula a)) (environment a m) .snd)
              (subst (λ v → ⟨ satAt a v ⟩) (↪-inj {v = A} (t .snd)) (t .fst .snd))
```

<!--en-->
For the backward direction, the equivalence in `DA.⊨ᵐ-small`{.Agda} turns the satisfaction into a proof `s`{.Agda} of `satAt a m`{.Agda}. The pair `(m , s)`{.Agda} with the trivial equality is a witness, and `∣_∣♯`{.Agda} makes it a membership.
<!--zh-->
反向则相反：`DA.⊨ᵐ-small`{.Agda} 中的等价把满足关系变成 `satAt a m`{.Agda} 的证明 `s`{.Agda}。序对 `(m , s)`{.Agda} 配上平凡的相等就是一个见证，`∣_∣♯`{.Agda} 把它变成成员关系。
<!--ja-->
逆方向では、`DA.⊨ᵐ-small`{.Agda} の中の同値が充足を `satAt a m`{.Agda} の証明 `s`{.Agda} に変える。対 `(m , s)`{.Agda} と自明な等式が証人となり、`∣_∣♯`{.Agda} がそれを帰属にする。
<!--/-->

```agda
    bwd : ⟨ environment a m ⊨ᵐ embed (formula a) ⟩♯ → ⟪ A ⟫↪ m ∈ᵗ denote a
    bwd h = ∣ (m , s) , refl ∣♯
      where
      s : ⟨ satAt a m ⟩
      s = equivFun (DA.⊨ᵐ-small (embed (formula a)) (environment a m) .snd) h
```

<!--en-->
## Every definable subset has a name

By `𝒟ₒ-inv`{.Agda}, a member of `𝒟ₒ A`{.Agda} is merely the set defined by a formula in one variable with constants from `⟪ A ⟫`{.Agda}. To name it we abstract the constants: `countFo`{.Agda} counts the constant occurrences, `absFo`{.Agda} replaces them by consecutive fresh variables placed after the original one, and `constantsFo`{.Agda} lists the constants in the same order. The result is a parameter-free formula whose arity is the number of fresh variables, together with a vector of that length. The fresh variables come after the carved variable, which is why the environment of a name puts the candidate member first. Naming is a function; what has to be proved is that it preserves meaning.
<!--zh-->
## 每个可定义子集都有名字

由 `𝒟ₒ-inv`{.Agda}，`𝒟ₒ A`{.Agda} 的元素仅仅是某条单变元公式所定义的集合，公式的常元取自 `⟪ A ⟫`{.Agda}。要给它起名字，就把常元抽象出来：`countFo`{.Agda} 数出常元的出现次数，`absFo`{.Agda} 把它们换成紧接在原变元之后的连续新变元，`constantsFo`{.Agda} 按同样的顺序列出这些常元。结果是一条无参公式，其元数是新变元的个数，外加一个同样长度的向量。新变元排在被切出的变元之后，这就是名字的环境把候选元素放在最前面的原因。取名是一个函数；需要证明的是它保持含义。
<!--ja-->
## すべての定義可能部分集合は名前をもつ

`𝒟ₒ-inv`{.Agda} により、`𝒟ₒ A`{.Agda} の要素は、単に、`⟪ A ⟫`{.Agda} から定数をとる一変数の論理式が定義する集合である。これに名前を付けるには、定数を抽象する。`countFo`{.Agda} は定数の出現を数え、`absFo`{.Agda} はそれらを元の変数の直後に置いた連続する新しい変数に置き換え、`constantsFo`{.Agda} は定数を同じ順序で並べる。結果は、新しい変数の個数をアリティとする無パラメータの論理式と、その長さのベクトルである。新しい変数は切り出される変数の後に来るので、名前の環境は候補の要素を先頭に置く。名付けは関数であり、証明すべきなのはそれが意味を保つことである。
<!--/-->

<!--en-->
**Construction** (`nameOf`{.Agda}) The name of a formula `φ`{.Agda} with constants in `⟪ A ⟫`{.Agda} has the number of constant occurrences as its arity, the abstracted formula, and the list of constants.
<!--zh-->
**构造** (`nameOf`{.Agda}) 常元取自 `⟪ A ⟫`{.Agda} 的公式 `φ`{.Agda} 的名字，其元数是常元出现的次数，公式是抽象后的公式，参数是常元的列表。
<!--ja-->
**構成** (`nameOf`{.Agda}) 定数を `⟪ A ⟫`{.Agda} からとる論理式 `φ`{.Agda} の名前は、定数の出現回数をアリティとし、抽象した論理式と定数のリストをもつ。
<!--/-->

```agda
  nameOf : Formula ⟪ A ⟫ 1 → Name
  nameOf φ = countFo φ , (absFo φ , constantsFo φ)
```

<!--en-->
The name of `φ`{.Agda} must denote the set `DA.defSet φ`{.Agda} that `φ`{.Agda} defines. The abstraction theorem `⊨-abs₁`{.Agda} compares satisfaction of `φ`{.Agda} with satisfaction of its abstraction over the empty constant domain, whereas the denotation of a name reads the same formula through `embed`{.Agda} into the constant domain `⟪ A ⟫`{.Agda}. We compare the two readings in three steps: as truth values (`absSat`{.Agda}), as small predicates (`satAt-abs`{.Agda}), and as sets (`denote-defSet`{.Agda}).

**Construction** (`emptySat`{.Agda}) Satisfaction of a parameter-free formula `χ`{.Agda} in an environment `γ`{.Agda} depends on an interpretation `f : ⊥* → DA.SM`{.Agda} of the constants. We abbreviate this satisfaction so that the interpretation `f`{.Agda} is an explicit argument, which the comparison below can change with `cong`{.Agda}.
<!--zh-->
`φ`{.Agda} 的名字必须指称 `φ`{.Agda} 所定义的集合 `DA.defSet φ`{.Agda}。抽象定理 `⊨-abs₁`{.Agda} 比较的是：`φ`{.Agda} 的满足，以及它的抽象在空常元域上的满足；而名字的指称是把同一条公式经 `embed`{.Agda} 嵌入常元域 `⟪ A ⟫`{.Agda} 来读。我们分三步比较这两种读法：作为真值 (`absSat`{.Agda})，作为小谓词 (`satAt-abs`{.Agda})，作为集合 (`denote-defSet`{.Agda})。

**构造** (`emptySat`{.Agda}) 无参公式 `χ`{.Agda} 在环境 `γ`{.Agda} 中的满足，依赖于常元的一个解释 `f : ⊥* → DA.SM`{.Agda}。我们把这个满足关系写成缩写，使解释 `f`{.Agda} 成为显式参数，下面的比较就可以用 `cong`{.Agda} 改变它。
<!--ja-->
`φ`{.Agda} の名前は、`φ`{.Agda} が定義する集合 `DA.defSet φ`{.Agda} を指さなければならない。抽象定理 `⊨-abs₁`{.Agda} が比べるのは、`φ`{.Agda} の充足と、その抽象の空の定数域での充足である。一方、名前の指すものは、同じ論理式を `embed`{.Agda} を通して定数域 `⟪ A ⟫`{.Agda} で読んだものである。この二通りの読みを三段階で比較する。真理値として (`absSat`{.Agda})、小さな述語として (`satAt-abs`{.Agda})、集合として (`denote-defSet`{.Agda}) である。

**構成** (`emptySat`{.Agda}) 無パラメータの論理式 `χ`{.Agda} の環境 `γ`{.Agda} での充足は、定数の解釈 `f : ⊥* → DA.SM`{.Agda} に依存する。この充足を略記して解釈 `f`{.Agda} を明示的な引数とし、以下の比較で `cong`{.Agda} によって変えられるようにする。
<!--/-->

```agda
  private
    emptySat : (f : ⊥* {ℓ} → DA.SM) {n : ℕ} → Vec DA.SM n → Formula (⊥* {ℓ}) n → hProp♯ ℓ (ℓ-suc ℓ)
    emptySat f γ χ = γ ⊨ᶠ χ
      where open SemM.At (⊥* {ℓ}) f using () renaming ( _⊨_ to _⊨ᶠ_ )
```

<!--en-->
**Lemma** (`sameReading`{.Agda}) The interpretation that the denotation uses, which sends a constant `b`{.Agda} to `DA.ι (⊥*-rec b)`{.Agda}, equals `⊥*-rec`{.Agda}. Any two functions out of the empty type are equal, by `funExt`{.Agda} and the eliminator.
<!--zh-->
**引理** (`sameReading`{.Agda}) 指称所用的解释把常元 `b`{.Agda} 送到 `DA.ι (⊥*-rec b)`{.Agda}，它等于 `⊥*-rec`{.Agda}。从空类型出发的任意两个函数都相等，由 `funExt`{.Agda} 与消去子即得。
<!--ja-->
**補題** (`sameReading`{.Agda}) 指すものが用いる解釈は、定数 `b`{.Agda} を `DA.ι (⊥*-rec b)`{.Agda} に送るもので、`⊥*-rec`{.Agda} に等しい。空型から出る任意の二つの関数は等しく、`funExt`{.Agda} と除去子から従う。
<!--/-->

```agda
    sameReading : (λ (b : ⊥* {ℓ}) → DA.ι (⊥*-rec b)) ≡ ⊥*-rec
    sameReading = funExt (λ b → ⊥*-rec b)
```

<!--en-->
**Lemma** (`absSat`{.Agda}) For a formula `φ`{.Agda} with constants and a member `m`{.Agda}, satisfaction of the formula of the name `nameOf φ`{.Agda} in the environment of `m`{.Agda} equals satisfaction of `φ`{.Agda} at `m`{.Agda}.
<!--zh-->
**引理** (`absSat`{.Agda}) 对带常元的公式 `φ`{.Agda} 和元素 `m`{.Agda}，名字 `nameOf φ`{.Agda} 的公式在 `m`{.Agda} 的环境中的满足，等于 `φ`{.Agda} 在 `m`{.Agda} 处的满足。
<!--ja-->
**補題** (`absSat`{.Agda}) 定数をもつ論理式 `φ`{.Agda} と要素 `m`{.Agda} について、名前 `nameOf φ`{.Agda} の論理式の `m`{.Agda} の環境での充足は、`φ`{.Agda} の `m`{.Agda} での充足に等しい。
<!--/-->

```agda
    absSat : (φ : Formula ⟪ A ⟫ 1) (m : ⟪ A ⟫)
           → (environment (nameOf φ) m ⊨ᵐ embed (formula (nameOf φ))) ≡ ((DA.ι m ∷ []) ⊨ᵐ φ)
```

<!--en-->
**Proof** Three equalities compose. The relabelling theorem `embed-⊨`{.Agda} says that embedding a parameter-free formula into a larger constant domain preserves satisfaction, which moves the left side to `emptySat`{.Agda}. Then `sameReading`{.Agda} changes the interpretation of the constants to `⊥*-rec`{.Agda}. Finally the abstraction theorem `⊨-abs₁`{.Agda}, read backwards, identifies this with satisfaction of `φ`{.Agda} itself.
<!--zh-->
**证明** 三个相等复合在一起。改名定理 `embed-⊨`{.Agda} 说，把无参公式嵌入更大的常元域不改变满足关系，这把左边移到 `emptySat`{.Agda}。然后 `sameReading`{.Agda} 把常元的解释换成 `⊥*-rec`{.Agda}。最后，抽象定理 `⊨-abs₁`{.Agda} 反过来读，把它与 `φ`{.Agda} 本身的满足等同起来。
<!--ja-->
**証明** 三つの等式を合成する。改名の定理 `embed-⊨`{.Agda} は、無パラメータの論理式をより大きな定数域へ埋め込んでも充足は変わらないと述べ、これが左辺を `emptySat`{.Agda} に移す。次に `sameReading`{.Agda} が定数の解釈を `⊥*-rec`{.Agda} に取り替える。最後に抽象定理 `⊨-abs₁`{.Agda} を逆向きに読むと、これが `φ`{.Agda} 自身の充足と同一視される。
<!--/-->

```agda
    absSat φ m =
        embed-⊨ DA.𝒮M DA.ι (absFo φ) (environment (nameOf φ) m)
      ∙ cong (λ f → emptySat f (environment (nameOf φ) m) (absFo φ)) sameReading
      ∙ sym (⊨-abs₁ DA.𝒮M DA.ι φ (DA.ι m))
```

<!--en-->
**Lemma** (`satAt-abs`{.Agda}) As predicates on `⟪ A ⟫`{.Agda}, the small proposition of the name and the small proposition of `φ`{.Agda} agree: `satAt (nameOf φ) m`{.Agda} equals `DA.smallSat φ m`{.Agda}. Two small propositions are equal when each implies the other (`⇔toPath`{.Agda}).
<!--zh-->
**引理** (`satAt-abs`{.Agda}) 作为 `⟪ A ⟫`{.Agda} 上的谓词，名字的小命题与 `φ`{.Agda} 的小命题一致：`satAt (nameOf φ) m`{.Agda} 等于 `DA.smallSat φ m`{.Agda}。两个小命题只要互相蕴涵就相等 (`⇔toPath`{.Agda})。
<!--ja-->
**補題** (`satAt-abs`{.Agda}) `⟪ A ⟫`{.Agda} 上の述語として、名前の小さな命題と `φ`{.Agda} の小さな命題は一致する。`satAt (nameOf φ) m`{.Agda} は `DA.smallSat φ m`{.Agda} に等しい。二つの小さな命題は、互いに含意し合えば等しい (`⇔toPath`{.Agda})。
<!--/-->

```agda
    satAt-abs : (φ : Formula ⟪ A ⟫ 1) (m : ⟪ A ⟫) → satAt (nameOf φ) m ≡ DA.smallSat φ m
    satAt-abs φ m = ⇔toPath fwd bwd
      where
```

<!--en-->
**Proof** Forward, the equivalence in `DA.⊨ᵐ-small`{.Agda} returns from the small proposition to satisfaction of the formula of the name; the equality `absSat φ m`{.Agda} transports this to satisfaction of `φ`{.Agda}; and `DA.sat←`{.Agda} returns to the small proposition `DA.smallSat φ m`{.Agda}.
<!--zh-->
**证明** 正向：`DA.⊨ᵐ-small`{.Agda} 中的等价从小命题回到名字的公式的满足；等式 `absSat φ m`{.Agda} 把它传输为 `φ`{.Agda} 的满足；再由 `DA.sat←`{.Agda} 回到小命题 `DA.smallSat φ m`{.Agda}。
<!--ja-->
**証明** 順方向では、`DA.⊨ᵐ-small`{.Agda} の中の同値が小さな命題から名前の論理式の充足へ戻し、等式 `absSat φ m`{.Agda} がそれを `φ`{.Agda} の充足へ輸送し、`DA.sat←`{.Agda} が小さな命題 `DA.smallSat φ m`{.Agda} に戻す。
<!--/-->

```agda
      fwd : ⟨ satAt (nameOf φ) m ⟩ → ⟨ DA.smallSat φ m ⟩
      fwd h = DA.sat← φ m (subst ⟨_⟩♯ (absSat φ m)
        (invEq (DA.⊨ᵐ-small (embed (formula (nameOf φ))) (environment (nameOf φ) m) .snd) h))
```

<!--en-->
Backward, the same three steps run in the opposite order, with `DA.sat→`{.Agda} and the reversed equality `sym (absSat φ m)`{.Agda}.
<!--zh-->
反向则以相反的顺序走同样的三步，用 `DA.sat→`{.Agda} 和反向的等式 `sym (absSat φ m)`{.Agda}。
<!--ja-->
逆方向では、同じ三つのステップを逆順に行い、`DA.sat→`{.Agda} と逆向きの等式 `sym (absSat φ m)`{.Agda} を用いる。
<!--/-->

```agda
      bwd : ⟨ DA.smallSat φ m ⟩ → ⟨ satAt (nameOf φ) m ⟩
      bwd h = equivFun (DA.⊨ᵐ-small (embed (formula (nameOf φ))) (environment (nameOf φ) m) .snd)
        (subst ⟨_⟩♯ (sym (absSat φ m)) (DA.sat→ φ m h))
```

<!--en-->
**Lemma** (`denote-defSet`{.Agda}) Both `denote (nameOf φ)`{.Agda} and `DA.defSet φ`{.Agda} are `subsetOf`{.Agda} of a predicate, and the predicates are equal by `satAt-abs`{.Agda}, so the sets are equal by `cong`{.Agda}.
<!--zh-->
**引理** (`denote-defSet`{.Agda}) `denote (nameOf φ)`{.Agda} 与 `DA.defSet φ`{.Agda} 都是某个谓词的 `subsetOf`{.Agda}，而这两个谓词由 `satAt-abs`{.Agda} 相等，所以这两个集合由 `cong`{.Agda} 相等。
<!--ja-->
**補題** (`denote-defSet`{.Agda}) `denote (nameOf φ)`{.Agda} と `DA.defSet φ`{.Agda} はどちらも述語の `subsetOf`{.Agda} であり、述語は `satAt-abs`{.Agda} により等しいので、二つの集合は `cong`{.Agda} により等しい。
<!--/-->

```agda
  denote-defSet : (φ : Formula ⟪ A ⟫ 1) → denote (nameOf φ) ≡ DA.defSet φ
  denote-defSet φ = cong subsetOf (funExt (satAt-abs φ))
```

<!--en-->
**Theorem** (`names-complete`{.Agda}) Every member of `𝒟ₒ A`{.Agda} is denoted by a name. By `𝒟ₒ-inv`{.Agda} the formula `φ`{.Agda} with `DA.defSet φ ≡ x`{.Agda} exists only merely, so the conclusion is a sheaf existential: `map♯`{.Agda} acts under it, sending `φ`{.Agda} to `nameOf φ`{.Agda} and composing `denote-defSet φ`{.Agda} with the given equality. No formula, and hence no name, is chosen.
<!--zh-->
**定理** (`names-complete`{.Agda}) `𝒟ₒ A`{.Agda} 的每个元素都被某个名字指称。由 `𝒟ₒ-inv`{.Agda}，满足 `DA.defSet φ ≡ x`{.Agda} 的公式 `φ`{.Agda} 只是仅仅存在，所以结论是层化存在量化：`map♯`{.Agda} 在它之下作用，把 `φ`{.Agda} 送到 `nameOf φ`{.Agda}，并把 `denote-defSet φ`{.Agda} 与给定的相等复合。没有选取公式，因而也没有选取名字。
<!--ja-->
**定理** (`names-complete`{.Agda}) `𝒟ₒ A`{.Agda} のすべての要素は、ある名前が指すものである。`𝒟ₒ-inv`{.Agda} により、`DA.defSet φ ≡ x`{.Agda} を満たす論理式 `φ`{.Agda} は単に存在するだけなので、結論は層化存在量化である。`map♯`{.Agda} がその下で働き、`φ`{.Agda} を `nameOf φ`{.Agda} に送り、`denote-defSet φ`{.Agda} と与えられた等式を合成する。論理式は選ばれず、したがって名前も選ばれない。
<!--/-->

```agda
  names-complete : (x : S) → x ∈ᵗ 𝒟ₒ A → ∥ Σ[ a ∶ Name ] (denote a ≡ x) ∥♯[ ℓ ]
  names-complete x h = map♯ (λ t → nameOf (t .fst) , (denote-defSet (t .fst) ∙ t .snd)) (𝒟ₒ-inv A x h)
```

<!--en-->
## Lexicographic order on parameter vectors

The third key compares parameter vectors. The relation `w`{.Agda} orders single parameters, so vectors are compared lexicographically: at the first position where they differ, by `w`{.Agda}. The relation is defined on vectors of two possibly different lengths. A name is compared by its parameters only after its arity is found equal to the other's, but equality of arities is a path, not an identification, and allowing two lengths in the relation keeps transitivity free of transport. Trichotomy is stated for one length, where it is meaningful.

Two orders are in play: `limitOrder`{.Agda} compares codes, and `w`{.Agda} compares parameters. Opening each with renamed laws keeps the two sets of laws apart.
<!--zh-->
## 参数向量上的字典序

第三个键比较参数向量。关系 `w`{.Agda} 给单个参数排序，所以向量按字典序比较：在第一个不同的位置上，按 `w`{.Agda} 比较。这个关系定义在两个可能长度不同的向量上。名字只有在元数被发现与另一个相等之后才按参数比较，但元数相等是一条路径，而不是同一；让关系容许两种长度，可以使传递性不必做传输。三分律则只对同一长度陈述，那里它才有意义。

这里有两个序在起作用：`limitOrder`{.Agda} 比较编码，`w`{.Agda} 比较参数。打开它们时把各自的定律改名，可以把两组定律区分开。
<!--ja-->
## パラメータのベクトルの上の辞書式順序

第三の鍵はパラメータのベクトルを比較する。関係 `w`{.Agda} は単独のパラメータを順序づけるので、ベクトルは辞書式に、すなわち最初に異なる位置で `w`{.Agda} により比較する。この関係は、長さが異なりうる二つのベクトルの上に定義する。名前がパラメータで比較されるのは、アリティが相手と等しいと分かった後だけであるが、アリティが等しいことはパスであって同一視ではない。関係が二つの長さを許すことで、推移性が輸送なしに述べられる。三分律は、意味をもつ同じ長さのベクトルについて述べる。

ここでは二つの順序が働く。`limitOrder`{.Agda} が符号を、`w`{.Agda} がパラメータを比較する。それぞれを、法則の名前を付け替えて開くことで、二組の法則を区別する。
<!--/-->

```agda
  open SWO♯ limitOrder using () renaming
    ( _<∙_ to _≺_ ; tri∙ to ≺-tri ; irr∙ to ≺-irr ; trans∙ to ≺-trans ; wf∙ to ≺-wf )
```

<!--en-->
The same renaming for the order `w`{.Agda} on parameters.
<!--zh-->
对参数上的序 `w`{.Agda} 做同样的改名。
<!--ja-->
パラメータの上の順序 `w`{.Agda} にも同じ改名を行う。
<!--/-->

```agda
  open SWO♯ w using () renaming
    ( _<∙_ to _≺ₚ_ ; tri∙ to ≺ₚ-tri ; irr∙ to ≺ₚ-irr ; trans∙ to ≺ₚ-trans ; wf∙ to ≺ₚ-wf )
```

<!--en-->
**Definition** (`_≺ᵥ_`{.Agda}) The comparison is defined by recursion on both vectors. Whenever either vector is empty there is nothing to compare, and the relation is the empty type: an empty vector is below nothing, and nothing is below an exhausted one.
<!--zh-->
**定义** (`_≺ᵥ_`{.Agda}) 比较对两个向量同时递归定义。只要有一个向量为空，就没有可比较之处，关系是空类型：空向量不在任何向量之下，也没有向量在耗尽的向量之下。
<!--ja-->
**定義** (`_≺ᵥ_`{.Agda}) 比較は二つのベクトルについての再帰で定義する。どちらかのベクトルが空であれば比較するものがなく、関係は空型である。空のベクトルはどのベクトルの下にもなく、尽きたベクトルの下にも何もない。
<!--/-->

```agda
  infix 20 _≺ᵥ_
  _≺ᵥ_ : ∀ {j k} → Vec ⟪ A ⟫ j → Vec ⟪ A ⟫ k → Type (ℓ-suc ℓ)
  []      ≺ᵥ []      = ⊥*
  []      ≺ᵥ (y ∷ q) = ⊥*
  (x ∷ p) ≺ᵥ []      = ⊥*
```

<!--en-->
For two nonempty vectors, `x ∷ p`{.Agda} is below `y ∷ q`{.Agda} when the heads satisfy `x ≺ₚ y`{.Agda}, or when the heads are equal and the tails are comparable, `p ≺ᵥ q`{.Agda}. The left summand records that the head decided, and the right summand carries the equality of heads as a path.
<!--zh-->
对两个非空向量，当两个首元素满足 `x ≺ₚ y`{.Agda}，或者首元素相等且尾部可比较，即 `p ≺ᵥ q`{.Agda} 时，`x ∷ p`{.Agda} 在 `y ∷ q`{.Agda} 之下。左加项记录由首元素决定，右加项把首元素的相等作为路径带上。
<!--ja-->
二つの空でないベクトルについては、先頭が `x ≺ₚ y`{.Agda} を満たすか、先頭が等しく末尾が比較可能であるとき、すなわち `p ≺ᵥ q`{.Agda} のとき、`x ∷ p`{.Agda} は `y ∷ q`{.Agda} の下にある。左の直和成分は先頭が決めたことを記録し、右の直和成分は先頭の等しさをパスとして運ぶ。
<!--/-->

```agda
  (x ∷ p) ≺ᵥ (y ∷ q) = (x ≺ₚ y) ⊎ ((x ≡ y) × (p ≺ᵥ q))
```

<!--en-->
**Lemma** (`≺ᵥ-irr`{.Agda}) No vector is below itself. By induction on the vector: for the empty vector the comparison is empty; for `x ∷ p`{.Agda}, a descent at the head contradicts the irreflexivity of `w`{.Agda}, and a descent at the tail is excluded by the induction hypothesis.
<!--zh-->
**引理** (`≺ᵥ-irr`{.Agda}) 没有向量在自身之下。对向量归纳：空向量的比较是空类型；对 `x ∷ p`{.Agda}，在首元素处下降与 `w`{.Agda} 的非自反性矛盾，在尾部下降则被归纳假设排除。
<!--ja-->
**補題** (`≺ᵥ-irr`{.Agda}) どのベクトルも自分自身の下にはない。ベクトルについての帰納法による。空のベクトルでは比較が空型である。`x ∷ p`{.Agda} では、先頭での下降は `w`{.Agda} の非反射性に反し、末尾での下降は帰納法の仮定が排除する。
<!--/-->

```agda
  ≺ᵥ-irr : ∀ {k} (p : Vec ⟪ A ⟫ k) → p ≺ᵥ p → ⊥₀
  ≺ᵥ-irr []      h             = ⊥*-rec h
  ≺ᵥ-irr (x ∷ p) (inl h)       = ≺ₚ-irr x h
  ≺ᵥ-irr (x ∷ p) (inr (_ , h)) = ≺ᵥ-irr p h
```

<!--en-->
**Lemma** (`≺ᵥ-trans`{.Agda}) Comparisons compose, for three vectors of arbitrary lengths. The proof is by cases on the three vectors. If the first or the second vector is empty, the first premise is the empty type, and `⊥*-rec`{.Agda} concludes.
<!--zh-->
**引理** (`≺ᵥ-trans`{.Agda}) 比较可以复合，对三个任意长度的向量成立。证明对三个向量分情形。若第一个或第二个向量为空，第一个前提就是空类型，由 `⊥*-rec`{.Agda} 得出结论。
<!--ja-->
**補題** (`≺ᵥ-trans`{.Agda}) 比較は、任意の長さの三つのベクトルについて合成できる。証明は三つのベクトルについての場合分けによる。第一または第二のベクトルが空なら、第一の前提が空型なので、`⊥*-rec`{.Agda} が結論を与える。
<!--/-->

```agda
  ≺ᵥ-trans : ∀ {i j k} (p : Vec ⟪ A ⟫ i) (q : Vec ⟪ A ⟫ j) (r : Vec ⟪ A ⟫ k)
           → p ≺ᵥ q → q ≺ᵥ r → p ≺ᵥ r
  ≺ᵥ-trans []      []      r       h k = ⊥*-rec h
  ≺ᵥ-trans []      (y ∷ q) r       h k = ⊥*-rec h
  ≺ᵥ-trans (x ∷ p) []      r       h k = ⊥*-rec h
```

<!--en-->
If the third vector is empty, the second premise is the empty type. If all three are nonempty and both premises are decided at the heads, the transitivity `≺ₚ-trans`{.Agda} of `w`{.Agda} composes them.
<!--zh-->
若第三个向量为空，第二个前提是空类型。若三者都非空，且两个前提都由首元素决定，则由 `w`{.Agda} 的传递性 `≺ₚ-trans`{.Agda} 把它们复合。
<!--ja-->
第三のベクトルが空なら、第二の前提が空型である。三つとも空でなく、二つの前提がともに先頭で決まる場合は、`w`{.Agda} の推移性 `≺ₚ-trans`{.Agda} がそれらを合成する。
<!--/-->

```agda
  ≺ᵥ-trans (x ∷ p) (y ∷ q) []      h k = ⊥*-rec k
  ≺ᵥ-trans (x ∷ p) (y ∷ q) (z ∷ r) (inl h) (inl k) = inl (≺ₚ-trans x y z h k)
```

<!--en-->
In the mixed cases one premise is decided at the head and the other has equal heads. The equality of heads is transported into the head comparison.
<!--zh-->
在混合情形中，一个前提由首元素决定，另一个前提的首元素相等。把首元素的相等传输到首元素的比较中。
<!--ja-->
混合の場合では、一方の前提は先頭で決まり、他方の前提は先頭が等しい。先頭の等式を先頭の比較へ輸送する。
<!--/-->

```agda
  ≺ᵥ-trans (x ∷ p) (y ∷ q) (z ∷ r) (inl h) (inr (e , k)) = inl (subst (λ v → x ≺ₚ v) e h)
  ≺ᵥ-trans (x ∷ p) (y ∷ q) (z ∷ r) (inr (e , h)) (inl k) = inl (subst (λ v → v ≺ₚ z) (sym e) k)
```

<!--en-->
If both premises have equal heads, the two equalities concatenate, and the tails are composed by the induction hypothesis, at whatever lengths they have.
<!--zh-->
若两个前提的首元素都相等，则两个相等串接起来，尾部由归纳假设复合，不论它们的长度是多少。
<!--ja-->
二つの前提がともに先頭が等しいなら、二つの等式を連結し、末尾は帰納法の仮定で合成する。長さがいくつであってもよい。
<!--/-->

```agda
  ≺ᵥ-trans (x ∷ p) (y ∷ q) (z ∷ r) (inr (e , h)) (inr (e' , k)) =
    inr (e ∙ e' , ≺ᵥ-trans p q r h k)
```

<!--en-->
**Lemma** (`≺ᵥ-tri`{.Agda}) Two vectors of the same length are comparable: one is below the other, or they are equal. The verdict is a sheaf existential, because the trichotomy of `w`{.Agda} is one, and each step eliminates into a goal of the same form. The empty vectors are equal by `refl`{.Agda}.
<!--zh-->
**引理** (`≺ᵥ-tri`{.Agda}) 长度相同的两个向量可以比较：一个在另一个之下，或者二者相等。判决是层化存在量化，因为 `w`{.Agda} 的三分律就是层化存在量化，每一步都消去到同样形式的目标中。空向量由 `refl`{.Agda} 相等。
<!--ja-->
**補題** (`≺ᵥ-tri`{.Agda}) 同じ長さの二つのベクトルは比較できる。一方が他方の下にあるか、両者が等しい。`w`{.Agda} の三分律が層化存在量化なので、判定も層化存在量化であり、各ステップは同じ形の目標へ除去する。空のベクトルは `refl`{.Agda} により等しい。
<!--/-->

```agda
  ≺ᵥ-tri : ∀ {k} (p q : Vec ⟪ A ⟫ k) → ∥ Tri (p ≺ᵥ q) (p ≡ q) (q ≺ᵥ p) ∥♯[ ℓ ]
  ≺ᵥ-tri []      []      = ∣ eq refl ∣♯
```

<!--en-->
For nonempty vectors, `bind♯`{.Agda} eliminates the trichotomy of the heads, and the helper `decide`{.Agda} turns the verdict on the heads into a verdict on the vectors.
<!--zh-->
对非空向量，`bind♯`{.Agda} 消去首元素的三分律，辅助函数 `decide`{.Agda} 把首元素上的判决变成向量上的判决。
<!--ja-->
空でないベクトルについては、`bind♯`{.Agda} が先頭の三分律を除去し、補助関数 `decide`{.Agda} が先頭についての判定をベクトルについての判定に変える。
<!--/-->

```agda
  ≺ᵥ-tri (x ∷ p) (y ∷ q) = bind♯ (≺ₚ-tri x y) decide
    where
```

<!--en-->
The helper receives the verdict on the heads and returns the verdict on the whole vectors, again as a sheaf existential.
<!--zh-->
辅助函数接收首元素上的判决，返回整个向量上的判决，仍是层化存在量化。
<!--ja-->
補助関数は先頭についての判定を受け取り、ベクトル全体についての判定を、やはり層化存在量化として返す。
<!--/-->

```agda
    decide : Tri (x ≺ₚ y) (x ≡ y) (y ≺ₚ x)
           → ∥ Tri ((x ∷ p) ≺ᵥ (y ∷ q)) ((x ∷ p) ≡ (y ∷ q)) ((y ∷ q) ≺ᵥ (x ∷ p)) ∥♯[ ℓ ]
```

<!--en-->
If a head is strictly smaller, the vector is smaller by the left summand, without consulting the tails. If the heads are equal by `e`{.Agda}, the tails decide: `Tri-map`{.Agda} relabels the three outcomes of `≺ᵥ-tri p q`{.Agda}, attaching `e`{.Agda} to a strict outcome and applying `cong₂ _∷_`{.Agda} to an equality.
<!--zh-->
若首元素严格较小，向量就由左加项更小，不必查看尾部。若首元素由 `e`{.Agda} 相等，则由尾部决定：`Tri-map`{.Agda} 为 `≺ᵥ-tri p q`{.Agda} 的三种结果重新贴标签，给严格结果附上 `e`{.Agda}，给相等结果应用 `cong₂ _∷_`{.Agda}。
<!--ja-->
先頭が真に小さいなら、末尾を調べずに左の直和成分によってベクトルも小さい。先頭が `e`{.Agda} により等しければ末尾が決める。`Tri-map`{.Agda} は `≺ᵥ-tri p q`{.Agda} の三つの結果を付け替え、狭義の結果には `e`{.Agda} を添え、等しい場合には `cong₂ _∷_`{.Agda} を適用する。
<!--/-->

```agda
    decide (lt h) = ∣ lt (inl h) ∣♯
    decide (gt h) = ∣ gt (inl h) ∣♯
    decide (eq e) = map♯ (Tri-map (λ h → inr (e , h)) (cong₂ _∷_ e) (λ h → inr (sym e , h))) (≺ᵥ-tri p q)
```

<!--en-->
Well-foundedness is stated with the sheafified accessibility predicate `Sheafified.Acc♯`{.Agda} of the book: an element is accessible when every element below it is, and accessibility can also be glued along irrefutable propositions. Induction on it eliminates only into null propositions, so every induction below carries a motive together with a proof that it is null. These proofs are routine: a statement about all arguments of a null proposition is null, and `Sheafified.nullAcc♯`{.Agda} is the base case. The module `WV k`{.Agda} instantiates the predicate for vectors of length `k`{.Agda}.
<!--zh-->
良基性用本书的层化可及性谓词 `Sheafified.Acc♯`{.Agda} 陈述：一个元素可及，当且仅当它之下的每个元素都可及；可及性还可以沿不可反驳命题粘合。对它的归纳只能消去到零化命题中，所以下面的每次归纳都带有一个动机，并附上它是零化的证明。这些证明是例行的：关于一个零化命题的所有参数的陈述仍是零化的，`Sheafified.nullAcc♯`{.Agda} 是基本情形。模块 `WV k`{.Agda} 为长度为 `k`{.Agda} 的向量实例化这个谓词。
<!--ja-->
整礎性は、本書の層化された到達可能性述語 `Sheafified.Acc♯`{.Agda} で述べる。要素が到達可能であるとは、その下のすべての要素が到達可能であることであり、到達可能性は反論不能な命題に沿って貼り合わせることもできる。これに関する帰納法は零化命題へしか除去できないので、以下のどの帰納法も、動機と、それが零化的であることの証明をともなう。これらの証明は定型的である。零化命題のすべての引数についての主張は零化的であり、`Sheafified.nullAcc♯`{.Agda} が基本の場合である。モジュール `WV k`{.Agda} は、この述語を長さ `k`{.Agda} のベクトルに対して具体化する。
<!--/-->

```agda
  private module WV (k : ℕ) = Sheafified (_≺ᵥ_ {k} {k}) ℓ
```

<!--en-->
**Lemma** (`consAcc`{.Agda}) Accessibility passes from length `k`{.Agda} to length `suc k`{.Agda}: if every vector of length `k`{.Agda} is accessible (`prev`{.Agda}), so is every `y ∷ q`{.Agda}. The proof is a nested induction. The outer one runs over the head `y`{.Agda} along `≺ₚ`{.Agda}, with the motive `ZY y`{.Agda} that `y ∷ q`{.Agda} is accessible for every tail `q`{.Agda}.
<!--zh-->
**引理** (`consAcc`{.Agda}) 可及性从长度 `k`{.Agda} 传到长度 `suc k`{.Agda}：若长度为 `k`{.Agda} 的每个向量都可及 (`prev`{.Agda})，则每个 `y ∷ q`{.Agda} 也可及。证明是嵌套归纳。外层沿 `≺ₚ`{.Agda} 对首元素 `y`{.Agda} 归纳，动机 `ZY y`{.Agda} 是：对每个尾部 `q`{.Agda}，`y ∷ q`{.Agda} 可及。
<!--ja-->
**補題** (`consAcc`{.Agda}) 到達可能性は長さ `k`{.Agda} から長さ `suc k`{.Agda} へ受け渡される。長さ `k`{.Agda} のすべてのベクトルが到達可能 (`prev`{.Agda}) なら、すべての `y ∷ q`{.Agda} も到達可能である。証明は入れ子の帰納法である。外側は `≺ₚ`{.Agda} に沿った先頭 `y`{.Agda} についての帰納法で、動機 `ZY y`{.Agda} は、すべての末尾 `q`{.Agda} について `y ∷ q`{.Agda} が到達可能であることである。
<!--/-->

```agda
  private
    consAcc : (k : ℕ) → WV.WellFounded♯ k → (y : ⟪ A ⟫) (q : Vec ⟪ A ⟫ k) → WV.Acc♯ (suc k) (y ∷ q)
    consAcc k prev = Sheafified.induction _≺ₚ_ ℓ ≺ₚ-wf ZY nZY stepY
      where
```

<!--en-->
The motive, as a proposition at level `ℓ-suc ℓ`{.Agda}, with its propositionhood proof.
<!--zh-->
动机是等级 `ℓ-suc ℓ`{.Agda} 上的命题，并附有它是命题的证明。
<!--ja-->
動機はレベル `ℓ-suc ℓ`{.Agda} の命題であり、命題であることの証明が付く。
<!--/-->

```agda
      ZY : ⟪ A ⟫ → hProp (ℓ-suc ℓ)
      ZY y = ((q : Vec ⟪ A ⟫ k) → WV.Acc♯ (suc k) (y ∷ q)) , isPropΠ λ _ → WV.isPropAcc♯ (suc k)
```

<!--en-->
The motive is null: given an irrefutable proposition `P`{.Agda} and a family of proofs over `P`{.Agda}, `WV.nullAcc♯`{.Agda} glues the accessibility of `y ∷ q`{.Agda} pointwise.
<!--zh-->
动机是零化的：给定不可反驳命题 `P`{.Agda} 和 `P`{.Agda} 上的一族证明，`WV.nullAcc♯`{.Agda} 逐点粘合 `y ∷ q`{.Agda} 的可及性。
<!--ja-->
動機は零化的である。反論不能な命題 `P`{.Agda} とその上の証明の族が与えられたとき、`WV.nullAcc♯`{.Agda} が `y ∷ q`{.Agda} の到達可能性を各点で貼り合わせる。
<!--/-->

```agda
      nZY : (y : ⟪ A ⟫) → isNull ℓ (ZY y)
      nZY y P d f q = WV.nullAcc♯ (suc k) (y ∷ q) P d λ p → f p q
```

<!--en-->
At the induction step we may assume `ihY`{.Agda}: for every `z ≺ₚ y`{.Agda} and every tail, `z ∷ r`{.Agda} is accessible. The inner induction is on the tail `q`{.Agda} along `≺ᵥ`{.Agda} at length `k`{.Agda}, using well-foundedness at that length (`prev`{.Agda}), with the motive that `y ∷ q`{.Agda} is accessible.
<!--zh-->
在归纳步骤中，可以假设 `ihY`{.Agda}：对每个 `z ≺ₚ y`{.Agda} 和每个尾部，`z ∷ r`{.Agda} 都可及。内层归纳沿长度为 `k`{.Agda} 的 `≺ᵥ`{.Agda} 对尾部 `q`{.Agda} 进行，用的是该长度处的良基性 (`prev`{.Agda})，动机是 `y ∷ q`{.Agda} 可及。
<!--ja-->
帰納段階では `ihY`{.Agda} を仮定してよい。すべての `z ≺ₚ y`{.Agda} とすべての末尾について、`z ∷ r`{.Agda} は到達可能である。内側の帰納法は、長さ `k`{.Agda} での `≺ᵥ`{.Agda} に沿った末尾 `q`{.Agda} についてのものであり、その長さでの整礎性 (`prev`{.Agda}) を用い、動機は `y ∷ q`{.Agda} が到達可能であることである。
<!--/-->

```agda
      stepY : (y : ⟪ A ⟫) → ((z : ⟪ A ⟫) → z ≺ₚ y → ⟨ ZY z ⟩) → ⟨ ZY y ⟩
      stepY y ihY = Sheafified.induction (_≺ᵥ_ {k} {k}) ℓ prev
        (λ q → WV.Acc♯ (suc k) (y ∷ q) , WV.isPropAcc♯ (suc k)) (λ q → WV.nullAcc♯ (suc k) (y ∷ q)) stepQ
        where
```

<!--en-->
Every vector below `y ∷ q`{.Agda} is accessible. If it is below by the head, it has the form `z ∷ r`{.Agda} with `z ≺ₚ y`{.Agda}, and `ihY`{.Agda} applies whatever the tail `r`{.Agda} is. If its head is `y`{.Agda} itself, up to the equality `e`{.Agda}, then `r ≺ᵥ q`{.Agda}, and the inner hypothesis `ihQ`{.Agda} gives the accessibility of `y ∷ r`{.Agda}, transported along `sym e`{.Agda} to `z ∷ r`{.Agda}.
<!--zh-->
`y ∷ q`{.Agda} 之下的每个向量都可及。若它由首元素在其下，则它形如 `z ∷ r`{.Agda} 且 `z ≺ₚ y`{.Agda}，不论尾部 `r`{.Agda} 是什么，`ihY`{.Agda} 都适用。若它的首元素在相等 `e`{.Agda} 之下就是 `y`{.Agda} 本身，则 `r ≺ᵥ q`{.Agda}，内层假设 `ihQ`{.Agda} 给出 `y ∷ r`{.Agda} 的可及性，再沿 `sym e`{.Agda} 传输为 `z ∷ r`{.Agda} 的可及性。
<!--ja-->
`y ∷ q`{.Agda} の下にあるどのベクトルも到達可能である。先頭によって下にあるなら、それは `z ≺ₚ y`{.Agda} を満たす `z ∷ r`{.Agda} の形をしており、末尾 `r`{.Agda} が何であっても `ihY`{.Agda} が使える。先頭が等式 `e`{.Agda} を除いて `y`{.Agda} 自身であるなら `r ≺ᵥ q`{.Agda} であり、内側の仮定 `ihQ`{.Agda} が `y ∷ r`{.Agda} の到達可能性を与え、それを `sym e`{.Agda} に沿って `z ∷ r`{.Agda} の到達可能性へ輸送する。
<!--/-->

```agda
        below : (q : Vec ⟪ A ⟫ k) → ((r : Vec ⟪ A ⟫ k) → r ≺ᵥ q → WV.Acc♯ (suc k) (y ∷ r))
              → (s : Vec ⟪ A ⟫ (suc k)) → s ≺ᵥ (y ∷ q) → WV.Acc♯ (suc k) s
        below q ihQ (z ∷ r) (inl h)       = ihY z h r
        below q ihQ (z ∷ r) (inr (e , h)) = subst (λ v → WV.Acc♯ (suc k) (v ∷ r)) (sym e) (ihQ r h)
```

<!--en-->
The constructor `WV.acc`{.Agda}, applied to `below`{.Agda}, assembles the accessibility of `y ∷ q`{.Agda}.
<!--zh-->
构造子 `WV.acc`{.Agda} 作用于 `below`{.Agda}，装配出 `y ∷ q`{.Agda} 的可及性。
<!--ja-->
構成子 `WV.acc`{.Agda} を `below`{.Agda} に適用して、`y ∷ q`{.Agda} の到達可能性を組み立てる。
<!--/-->

```agda
        stepQ : (q : Vec ⟪ A ⟫ k) → ((r : Vec ⟪ A ⟫ k) → r ≺ᵥ q → WV.Acc♯ (suc k) (y ∷ r))
              → WV.Acc♯ (suc k) (y ∷ q)
        stepQ q ihQ = WV.acc (below q ihQ)
```

<!--en-->
**Lemma** (`nil-acc`{.Agda}) The empty vector is accessible, because nothing is below it: a vector `r ≺ᵥ []`{.Agda} would be an element of the empty type.
<!--zh-->
**引理** (`nil-acc`{.Agda}) 空向量可及，因为没有任何向量在它之下：满足 `r ≺ᵥ []`{.Agda} 的向量会是空类型的元素。
<!--ja-->
**補題** (`nil-acc`{.Agda}) 空のベクトルは到達可能である。その下には何もなく、`r ≺ᵥ []`{.Agda} を満たすベクトルは空型の要素になってしまうからである。
<!--/-->

```agda
    nil-acc : (r : Vec ⟪ A ⟫ 0) → r ≺ᵥ [] → WV.Acc♯ 0 r
    nil-acc [] h = ⊥*-rec h
```

<!--en-->
**Theorem** (`≺ᵥ-wf`{.Agda}) Every vector is accessible, by recursion on the length. The empty vector is accessible by `nil-acc`{.Agda}, and `x ∷ p`{.Agda} by `consAcc`{.Agda} applied to the result at the shorter length.
<!--zh-->
**定理** (`≺ᵥ-wf`{.Agda}) 每个向量都可及，对长度递归。空向量由 `nil-acc`{.Agda} 可及，`x ∷ p`{.Agda} 则由 `consAcc`{.Agda} 作用于较短长度处的结果而可及。
<!--ja-->
**定理** (`≺ᵥ-wf`{.Agda}) すべてのベクトルは到達可能である。長さについての再帰による。空のベクトルは `nil-acc`{.Agda} により到達可能であり、`x ∷ p`{.Agda} は、より短い長さでの結果に `consAcc`{.Agda} を適用して到達可能になる。
<!--/-->

```agda
  ≺ᵥ-wf : (k : ℕ) → WV.WellFounded♯ k
  ≺ᵥ-wf 0       []      = WV.acc nil-acc
  ≺ᵥ-wf (suc k) (x ∷ p) = consAcc k (≺ᵥ-wf k) x p
```

<!--en-->
**Lemma** (`≺ᵥ-subst-left`{.Agda}) Comparison does not notice a transport of a vector along an equality of lengths: `subst (Vec ⟪ A ⟫) e p ≺ᵥ q`{.Agda} is equal to `p ≺ᵥ q`{.Agda}. The family of types being compared does not depend on the length, so this is an instance of `constSubstCommSlice`{.Agda}, reversed to the direction the later proofs need.
<!--zh-->
**引理** (`≺ᵥ-subst-left`{.Agda}) 比较察觉不到沿长度相等对向量做的传输：`subst (Vec ⟪ A ⟫) e p ≺ᵥ q`{.Agda} 等于 `p ≺ᵥ q`{.Agda}。被比较的类型族不依赖长度，所以这是 `constSubstCommSlice`{.Agda} 的一个实例，方向反过来以适应后面证明的需要。
<!--ja-->
**補題** (`≺ᵥ-subst-left`{.Agda}) 比較は、長さの等式に沿ったベクトルの輸送に気づかない。`subst (Vec ⟪ A ⟫) e p ≺ᵥ q`{.Agda} は `p ≺ᵥ q`{.Agda} に等しい。比較される型の族は長さに依存しないので、これは `constSubstCommSlice`{.Agda} の事例であり、後の証明が必要とする向きに反転してある。
<!--/-->

```agda
  private
    ≺ᵥ-subst-left : {i j k : ℕ} (e : i ≡ j) (p : Vec ⟪ A ⟫ i) (q : Vec ⟪ A ⟫ k)
                  → (subst (Vec ⟪ A ⟫) e p ≺ᵥ q) ≡ (p ≺ᵥ q)
    ≺ᵥ-subst-left e p q = sym (constSubstCommSlice (Vec ⟪ A ⟫) (Type (ℓ-suc ℓ)) (λ _ v → v ≺ᵥ q) e p)
```

<!--en-->
**Lemma** (`≺ᵥ-subst-right`{.Agda}) The same holds when the vector on the right is transported. The comparison of names transports parameters in one direction or the other according to which name is smaller, so both orientations are needed. Unlike the left version, this lemma is public: the comparison of names inside the model uses it too.
<!--zh-->
**引理** (`≺ᵥ-subst-right`{.Agda}) 当被传输的是右边的向量时，同样成立。名字的比较根据哪个名字更小，在两个方向之一传输参数，所以两种朝向都需要。与左边的版本不同，这条引理是公开的：模型内部的名字比较也要用到它。
<!--ja-->
**補題** (`≺ᵥ-subst-right`{.Agda}) 右側のベクトルを輸送する場合も同様に成り立つ。名前の比較は、どちらの名前が小さいかに応じて、どちらか一方の向きにパラメータを輸送するので、両方の向きが必要である。左側の版と違い、この補題は公開されている。モデルの内部での名前の比較もこれを使うからである。
<!--/-->

```agda
  ≺ᵥ-subst-right : {i j k : ℕ} (e : i ≡ j) (p : Vec ⟪ A ⟫ k) (q : Vec ⟪ A ⟫ i)
                 → (p ≺ᵥ subst (Vec ⟪ A ⟫) e q) ≡ (p ≺ᵥ q)
  ≺ᵥ-subst-right e p q = sym (constSubstCommSlice (Vec ⟪ A ⟫) (Type (ℓ-suc ℓ)) (λ _ v → p ≺ᵥ v) e q)
```

<!--en-->
## The order on names

A name is below another when its code is below, or the codes are equal and its arity is smaller, or the codes and arities are equal and its parameters are below. Each later key is consulted only when the earlier ones agree, which the relation records by an equality. The equalities are oriented as `codeOf b ≡ codeOf a`{.Agda} and `arity b ≡ arity a`{.Agda}, stated at the larger name. The third summand compares vectors of the lengths `arity a`{.Agda} and `arity b`{.Agda}, and this is where the relation `_≺ᵥ_`{.Agda} on two lengths is used.
<!--zh-->
## 名字上的序

名字 `a`{.Agda} 在名字 `b`{.Agda} 之下，当且仅当：`a`{.Agda} 的编码在下；或者编码相等且 `a`{.Agda} 的元数更小；或者编码与元数都相等且 `a`{.Agda} 的参数在下。后面的键只在前面的键一致时才被查看，关系用一个相等来记录这一点。这些相等的朝向是 `codeOf b ≡ codeOf a`{.Agda} 与 `arity b ≡ arity a`{.Agda}，即在较大的名字处陈述。第三个加项比较长度为 `arity a`{.Agda} 与 `arity b`{.Agda} 的向量，这里用到的就是定义在两种长度上的关系 `_≺ᵥ_`{.Agda}。
<!--ja-->
## 名前の上の順序

名前 `a`{.Agda} が名前 `b`{.Agda} の下にあるとは、符号が下にあるか、符号が等しくアリティが小さいか、符号とアリティが等しくパラメータが下にあることである。後の鍵は、前の鍵が一致するときだけ調べられ、関係はこれを等式として記録する。等式の向きは `codeOf b ≡ codeOf a`{.Agda} と `arity b ≡ arity a`{.Agda} であり、大きいほうの名前で述べる。第三の直和成分は長さ `arity a`{.Agda} と `arity b`{.Agda} のベクトルを比較し、二つの長さの上の関係 `_≺ᵥ_`{.Agda} が使われるのはここである。
<!--/-->

<!--en-->
**Definition** (`_≺ₙ_`{.Agda}) The order on names, with the three keys in the order code, arity, parameters.
<!--zh-->
**定义** (`_≺ₙ_`{.Agda}) 名字上的序，三个键的顺序是编码、元数、参数。
<!--ja-->
**定義** (`_≺ₙ_`{.Agda}) 名前の上の順序。三つの鍵の順序は、符号、アリティ、パラメータである。
<!--/-->

```agda
  infix 20 _≺ₙ_
  _≺ₙ_ : Name → Name → Type (ℓ-suc ℓ)
  a ≺ₙ b = (codeOf a ≺ codeOf b)
         ⊎ ((codeOf b ≡ codeOf a) × ((arity a < arity b) ⊎ ((arity b ≡ arity a) × (params a ≺ᵥ params b))))
```

<!--en-->
**Lemma** (`≺ₙ-irr`{.Agda}) No name is below itself. A descent at the code contradicts the irreflexivity of the code order, a descent at the arity contradicts `¬m<m`{.Agda}, and a descent at the parameters contradicts `≺ᵥ-irr`{.Agda} at the length of `params a`{.Agda}.
<!--zh-->
**引理** (`≺ₙ-irr`{.Agda}) 没有名字在自身之下。在编码处下降与编码序的非自反性矛盾，在元数处下降与 `¬m<m`{.Agda} 矛盾，在参数处下降则与 `params a`{.Agda} 那个长度上的 `≺ᵥ-irr`{.Agda} 矛盾。
<!--ja-->
**補題** (`≺ₙ-irr`{.Agda}) どの名前も自分自身の下にはない。符号での下降は符号の順序の非反射性に反し、アリティでの下降は `¬m<m`{.Agda} に反し、パラメータでの下降は `params a`{.Agda} の長さでの `≺ᵥ-irr`{.Agda} に反する。
<!--/-->

```agda
  ≺ₙ-irr : (a : Name) → a ≺ₙ a → ⊥₀
  ≺ₙ-irr a (inl h)                 = ≺-irr (codeOf a) h
  ≺ₙ-irr a (inr (_ , inl h))       = ¬m<m h
  ≺ₙ-irr a (inr (_ , inr (_ , h))) = ≺ᵥ-irr (params a) h
```

<!--en-->
**Lemma** (`≺ₙ-trans`{.Agda}) The order on names is transitive. The proof is by cases on the key at which each premise was decided. If both are decided at the codes, the transitivity of the code order applies. If one is decided at the codes and the other agrees on the codes, the equality of codes is transported into the comparison.
<!--zh-->
**引理** (`≺ₙ-trans`{.Agda}) 名字上的序是传递的。证明对每个前提由哪个键决定分情形。若二者都由编码决定，用编码序的传递性。若一个由编码决定，另一个在编码上一致，就把编码的相等传输到比较之中。
<!--ja-->
**補題** (`≺ₙ-trans`{.Agda}) 名前の上の順序は推移的である。証明は、各前提がどの鍵で決まったかによる場合分けである。両方が符号で決まるなら、符号の順序の推移性が使える。一方が符号で決まり、他方が符号で一致するなら、符号の等式を比較へ輸送する。
<!--/-->

```agda
  ≺ₙ-trans : (a b c : Name) → a ≺ₙ b → b ≺ₙ c → a ≺ₙ c
  ≺ₙ-trans a b c (inl h) (inl k) = inl (≺-trans (codeOf a) (codeOf b) (codeOf c) h k)
  ≺ₙ-trans a b c (inl h) (inr (q , _)) = inl (subst (λ v → codeOf a ≺ v) (sym q) h)
  ≺ₙ-trans a b c (inr (q , _)) (inl k) = inl (subst (λ v → v ≺ codeOf c) q k)
```

<!--en-->
Suppose the first premise is decided at the arity. If the second is also decided at the arity, `<-trans`{.Agda} composes the two inequalities. If the second only agrees on the arity, its equality is transported into the inequality. In both cases the equalities of codes are concatenated.
<!--zh-->
设第一个前提由元数决定。若第二个前提也由元数决定，用 `<-trans`{.Agda} 复合两个不等式。若第二个前提只是在元数上一致，就把它的相等传输到不等式之中。两种情形都要把编码的相等串接起来。
<!--ja-->
第一の前提がアリティで決まるとする。第二の前提もアリティで決まるなら、`<-trans`{.Agda} が二つの不等式を合成する。第二の前提がアリティで一致するだけなら、その等式を不等式へ輸送する。どちらの場合も符号の等式を連結する。
<!--/-->

```agda
  ≺ₙ-trans a b c (inr (q , inl h)) (inr (q' , inl k)) = inr (q' ∙ q , inl (<-trans h k))
  ≺ₙ-trans a b c (inr (q , inl h)) (inr (q' , inr (e , _))) =
    inr (q' ∙ q , inl (subst (λ j → arity a < j) (sym e) h))
```

<!--en-->
Suppose now that the first premise only agrees on the arity. If the second is decided at the arity, its inequality is transported along the first equality. If both agree on the arity, the parameters are compared, and `≺ᵥ-trans`{.Agda} composes them at three vectors of possibly different lengths; this is the case that required the relation on vectors to be defined across lengths.
<!--zh-->
现在设第一个前提只是在元数上一致。若第二个前提由元数决定，就沿第一个相等传输它的不等式。若二者在元数上都一致，则比较参数，由 `≺ᵥ-trans`{.Agda} 对三个长度可能不同的向量复合；正是这一情形要求向量上的关系跨长度定义。
<!--ja-->
次に、第一の前提がアリティで一致するだけだとする。第二の前提がアリティで決まるなら、その不等式を第一の等式に沿って輸送する。両方がアリティで一致するなら、パラメータを比較し、`≺ᵥ-trans`{.Agda} が長さの異なりうる三つのベクトルについて合成する。ベクトルの上の関係を長さをまたいで定義する必要があったのは、この場合のためである。
<!--/-->

```agda
  ≺ₙ-trans a b c (inr (q , inr (e , _))) (inr (q' , inl k)) =
    inr (q' ∙ q , inl (subst (λ j → j < arity c) e k))
  ≺ₙ-trans a b c (inr (q , inr (e , h))) (inr (q' , inr (e' , k))) =
    inr (q' ∙ q , inr (e' ∙ e , ≺ᵥ-trans (params a) (params b) (params c) h k))
```

<!--en-->
**Lemma** (`≺ₙ-tri`{.Agda}) Any two names are comparable: sheaf-existentially, one is below the other or they are equal. The proof descends the keys. The trichotomy of the code order is eliminated by `bind♯`{.Agda}, and the helper `byCodes`{.Agda} converts a verdict on codes into a verdict on names. The abbreviation `T`{.Agda} names the type of that verdict.
<!--zh-->
**引理** (`≺ₙ-tri`{.Agda}) 任意两个名字可以比较：层化存在地，一个在另一个之下，或者二者相等。证明沿键逐级下降。编码序的三分律由 `bind♯`{.Agda} 消去，辅助函数 `byCodes`{.Agda} 把编码上的判决变成名字上的判决。缩写 `T`{.Agda} 是这一判决的类型。
<!--ja-->
**補題** (`≺ₙ-tri`{.Agda}) 任意の二つの名前は比較できる。層化存在的に、一方が他方の下にあるか、両者が等しい。証明は鍵を順に下りる。符号の順序の三分律を `bind♯`{.Agda} が除去し、補助関数 `byCodes`{.Agda} が符号についての判定を名前についての判定に変える。略記 `T`{.Agda} はその判定の型である。
<!--/-->

```agda
  ≺ₙ-tri : (a b : Name) → ∥ Tri (a ≺ₙ b) (a ≡ b) (b ≺ₙ a) ∥♯[ ℓ ]
  ≺ₙ-tri a b = bind♯ (≺-tri (codeOf a) (codeOf b)) byCodes
    where
```

<!--en-->
The abbreviation for the type of the verdict on names.
<!--zh-->
名字上的判决类型的缩写。
<!--ja-->
名前についての判定の型の略記である。
<!--/-->

```agda
    T : Type (ℓ-suc ℓ)
    T = Tri (a ≺ₙ b) (a ≡ b) (b ≺ₙ a)
```

<!--en-->
If the codes differ, the code summand gives the verdict. If the codes are equal by `ec`{.Agda}, the second key decides: `byArities`{.Agda} is applied to the decidable comparison `arity a ≟ arity b`{.Agda}.
<!--zh-->
若编码不同，由编码加项给出判决。若编码由 `ec`{.Agda} 相等，则由第二个键决定：把 `byArities`{.Agda} 作用于可判定的比较 `arity a ≟ arity b`{.Agda}。
<!--ja-->
符号が異なれば、符号の直和成分が判定を与える。符号が `ec`{.Agda} により等しければ、第二の鍵が決める。`byArities`{.Agda} を決定可能な比較 `arity a ≟ arity b`{.Agda} に適用する。
<!--/-->

```agda
    byCodes : Tri (codeOf a ≺ codeOf b) (codeOf a ≡ codeOf b) (codeOf b ≺ codeOf a) → ∥ T ∥♯[ ℓ ]
    byCodes (lt h) = ∣ lt (inl h) ∣♯
    byCodes (gt h) = ∣ gt (inl h) ∣♯
    byCodes (eq ec) = byArities (arity a ≟ arity b)
      where
```

<!--en-->
If the arities differ, the verdict is in the arity summand and carries the equality of codes, as `sym ec`{.Agda} or `ec`{.Agda} according to the orientation. If the arities are equal by `e`{.Agda}, the parameter vectors still have types of different lengths. The first is transported to the length of the second, and `≺ᵥ-tri`{.Agda} compares them there; `map♯`{.Agda} then converts the verdict by `byParams`{.Agda}.
<!--zh-->
若元数不同，判决在元数加项里，并带有编码的相等，按朝向取 `sym ec`{.Agda} 或 `ec`{.Agda}。若元数由 `e`{.Agda} 相等，两个参数向量的类型仍然是不同的长度。先把第一个传输到第二个的长度上，再由 `≺ᵥ-tri`{.Agda} 在那里比较它们；然后 `map♯`{.Agda} 通过 `byParams`{.Agda} 转换判决。
<!--ja-->
アリティが異なれば、判定はアリティの直和成分にあり、符号の等式を、向きに応じて `sym ec`{.Agda} または `ec`{.Agda} として運ぶ。アリティが `e`{.Agda} により等しいとき、二つのパラメータのベクトルの型はまだ長さが異なる。第一のベクトルを第二の長さへ輸送し、そこで `≺ᵥ-tri`{.Agda} が比較する。その判定を `map♯`{.Agda} が `byParams`{.Agda} で変換する。
<!--/-->

```agda
      byArities : NatOrder.Trichotomy (arity a) (arity b) → ∥ T ∥♯[ ℓ ]
      byArities (NatOrder.lt h) = ∣ lt (inr (sym ec , inl h)) ∣♯
      byArities (NatOrder.gt h) = ∣ gt (inr (ec , inl h)) ∣♯
      byArities (NatOrder.eq e) = map♯ byParams (≺ᵥ-tri shifted (params b))
        where
```

<!--en-->
The transported vector is given a name so that the statements below stay readable.
<!--zh-->
给传输后的向量取一个名字，使下面的陈述保持可读。
<!--ja-->
輸送したベクトルに名前を付け、以下の主張を読みやすく保つ。
<!--/-->

```agda
        shifted : Vec ⟪ A ⟫ (arity b)
        shifted = subst (Vec ⟪ A ⟫) e (params a)
```

<!--en-->
The equality verdict is an equality of names, so the formulas must agree too. Transporting `formula a`{.Agda} along `e`{.Agda} does not change its code (`code-shift`{.Agda}), and `ec`{.Agda} says that the code of `a`{.Agda} equals the code of `b`{.Agda}. The two equal codes give equal formulas by `code-inj`{.Agda}. Without this step, two names could agree in the code, the arity and the parameters, and still differ in syntax.
<!--zh-->
相等的判决是名字的相等，所以公式也必须一致。把 `formula a`{.Agda} 沿 `e`{.Agda} 传输不改变它的编码 (`code-shift`{.Agda})，而 `ec`{.Agda} 说 `a`{.Agda} 的编码等于 `b`{.Agda} 的编码。两个相等的编码由 `code-inj`{.Agda} 给出相等的公式。缺了这一步，两个名字就可能编码、元数、参数都一致，却仍然在语法上不同。
<!--ja-->
等しいという判定は名前の等式なので、論理式も一致しなければならない。`formula a`{.Agda} を `e`{.Agda} に沿って輸送しても符号は変わらず (`code-shift`{.Agda})、`ec`{.Agda} は `a`{.Agda} の符号が `b`{.Agda} の符号に等しいと述べる。二つの等しい符号から、`code-inj`{.Agda} により等しい論理式が得られる。この段階がなければ、二つの名前が符号、アリティ、パラメータで一致しても、構文では異なるということになりうる。
<!--/-->

```agda
        sameFormula : subst (λ k → Formula (⊥* {ℓ}) (suc k)) e (formula a) ≡ formula b
        sameFormula = code-inj (subst (λ k → Formula (⊥* {ℓ}) (suc k)) e (formula a)) (formula b)
          (code-shift e (formula a) ∙ cong (λ p → p .fst) ec)
```

<!--en-->
The function `byParams`{.Agda} converts a verdict on the vectors into a verdict on the names. A strict verdict was obtained at the transported length, so `≺ᵥ-subst-left`{.Agda} or `≺ᵥ-subst-right`{.Agda} moves it back to the original vector, and it is attached to the equalities of codes and arities that the right summand requires. An equality of the vectors becomes an equality of the names through `ΣPathP`{.Agda}: the path `e`{.Agda} of arities, then a path over it for the formula (`toPathP sameFormula`{.Agda}) and a path over it for the vector (`toPathP ep`{.Agda}).
<!--zh-->
函数 `byParams`{.Agda} 把向量上的判决变成名字上的判决。严格判决是在被传输后的长度上得到的，所以由 `≺ᵥ-subst-left`{.Agda} 或 `≺ᵥ-subst-right`{.Agda} 把它搬回原来的向量，并附上右加项所要求的编码与元数的相等。向量的相等通过 `ΣPathP`{.Agda} 变成名字的相等：先是元数的路径 `e`{.Agda}，然后是其上方的公式路径 (`toPathP sameFormula`{.Agda}) 与向量路径 (`toPathP ep`{.Agda})。
<!--ja-->
関数 `byParams`{.Agda} は、ベクトルについての判定を名前についての判定に変える。狭義の判定は輸送した長さで得られたので、`≺ᵥ-subst-left`{.Agda} または `≺ᵥ-subst-right`{.Agda} がそれを元のベクトルへ戻し、右の直和成分が要求する符号とアリティの等式を添える。ベクトルの等式は `ΣPathP`{.Agda} により名前の等式になる。アリティのパス `e`{.Agda} に、その上の論理式のパス (`toPathP sameFormula`{.Agda}) とベクトルのパス (`toPathP ep`{.Agda}) を重ねる。
<!--/-->

```agda
        byParams : Tri (shifted ≺ᵥ params b) (shifted ≡ params b) (params b ≺ᵥ shifted) → T
        byParams (lt h) = lt (inr (sym ec , inr (sym e , transport (≺ᵥ-subst-left e (params a) (params b)) h)))
        byParams (gt h) = gt (inr (ec , inr (e , transport (≺ᵥ-subst-right e (params b) (params a)) h)))
        byParams (eq ep) = eq (ΣPathP (e , ΣPathP (toPathP sameFormula , toPathP ep)))
```

<!--en-->
## Well-foundedness of the order on names

A descent in the order on names passes through the three keys. The code can drop, and then nothing else is constrained. With the code fixed, the arity can drop, and then the parameters are unconstrained. With the code and the arity fixed, the parameters can drop. Accordingly accessibility is proved by three nested inductions, from the innermost: on parameters with code and arity fixed (`accAtParam`{.Agda}), on arities with the code fixed (`accAtArity`{.Agda}), and on codes (`≺ₙ-wf`{.Agda}). Each layer is stated for names with prescribed code and arity, together with equations that say where the keys sit, since a statement about the projections of a name could not be matched against a statement about the name.
<!--zh-->
## 名字上的序的良基性

在名字上的序里下降要经过三个键。编码可以下降，这时其余各处不受约束。编码固定时，元数可以下降，这时参数不受约束。编码与元数都固定时，参数可以下降。相应地，可及性由三重嵌套归纳证明，从最内一重开始：编码与元数固定，对参数归纳 (`accAtParam`{.Agda})；编码固定，对元数归纳 (`accAtArity`{.Agda})；对编码归纳 (`≺ₙ-wf`{.Agda})。每一重都针对「编码和元数被指定的名字」陈述，并附带说明各个键在哪里的等式，因为关于名字投影的陈述，无法与关于名字本身的陈述匹配。
<!--ja-->
## 名前の上の順序の整礎性

名前の上の順序での下降は、三つの鍵を通る。符号は下がることができ、そのとき他は何も制約されない。符号を固定すると、アリティが下がることができ、そのときパラメータは制約されない。符号とアリティを固定すると、パラメータが下がることができる。したがって到達可能性は、内側から三重の入れ子の帰納法で証明する。符号とアリティを固定したパラメータについての帰納法 (`accAtParam`{.Agda})、符号を固定したアリティについての帰納法 (`accAtArity`{.Agda})、符号についての帰納法 (`≺ₙ-wf`{.Agda}) である。各段は、符号とアリティが指定された名前について、鍵の位置を述べる等式とともに述べる。名前の射影についての主張は、名前そのものについての主張と照合できないからである。
<!--/-->

<!--en-->
The sheafified accessibility predicate of the name order, with its constructor `WN.acc`{.Agda} and the base case `WN.nullAcc♯`{.Agda}, is the common vocabulary of the three layers.
<!--zh-->
名字序的层化可及性谓词，连同它的构造子 `WN.acc`{.Agda} 与基本情形 `WN.nullAcc♯`{.Agda}，是三重归纳共用的词汇。
<!--ja-->
名前の順序の層化された到達可能性述語は、構成子 `WN.acc`{.Agda} と基本の場合 `WN.nullAcc♯`{.Agda} とともに、三つの段に共通の語彙である。
<!--/-->

```agda
  private module WN = Sheafified _≺ₙ_ ℓ
```

<!--en-->
**Lemma** (`accAtParam`{.Agda}) The innermost layer fixes a code `c`{.Agda}, the induction hypothesis `ihC`{.Agda} for names with a smaller code, a number `k`{.Agda} with the hypothesis `ihK`{.Agda} for names of code `c`{.Agda} and arity below `k`{.Agda}, and a parameter vector `p`{.Agda} of length `k`{.Agda}. Every name `a`{.Agda} with code `c`{.Agda}, arity `k`{.Agda}, and parameters equal to `p`{.Agda} after transport, is accessible.
<!--zh-->
**引理** (`accAtParam`{.Agda}) 最内层固定：编码 `c`{.Agda}；对编码更小的名字的归纳假设 `ihC`{.Agda}；数 `k`{.Agda} 以及对编码为 `c`{.Agda}、元数低于 `k`{.Agda} 的名字的假设 `ihK`{.Agda}；以及长度为 `k`{.Agda} 的参数向量 `p`{.Agda}。编码为 `c`{.Agda}、元数为 `k`{.Agda}、且参数经传输后等于 `p`{.Agda} 的每个名字 `a`{.Agda} 都可及。
<!--ja-->
**補題** (`accAtParam`{.Agda}) 最も内側の段は、符号 `c`{.Agda}、符号がより小さい名前についての帰納法の仮定 `ihC`{.Agda}、数 `k`{.Agda} と、符号が `c`{.Agda} でアリティが `k`{.Agda} 未満の名前についての仮定 `ihK`{.Agda}、長さ `k`{.Agda} のパラメータのベクトル `p`{.Agda} を固定する。符号が `c`{.Agda}、アリティが `k`{.Agda} で、パラメータが輸送の後 `p`{.Agda} に等しいすべての名前 `a`{.Agda} は到達可能である。
<!--/-->

```agda
  private
    accAtParam : (c : Limit) → ((b : Name) → codeOf b ≺ c → WN.Acc♯ b)
               → (k : ℕ) → ((b : Name) → codeOf b ≡ c → arity b < k → WN.Acc♯ b)
```

<!--en-->
The two induction hypotheses follow the first two layers of the comparison of names: first the code, then the arity. The parameter vector `p`{.Agda} is the third layer. The name `a`{.Agda} is tied to `p`{.Agda} only up to transport along `ek`{.Agda}, because its arity is equal to `k`{.Agda} only by a path.
<!--zh-->
两个归纳假设对应名字比较的前两层：先比较编码，再比较元数。参数向量 `p`{.Agda} 是第三层。名字 `a`{.Agda} 与 `p`{.Agda} 的联系只是沿 `ek`{.Agda} 传输意义下的，因为它的元数只是经由一条路径等于 `k`{.Agda}。
<!--ja-->
二つの帰納法の仮定は、名前の比較の最初の二つの段、すなわち符号、次にアリティに対応する。パラメータのベクトル `p`{.Agda} が第三の段である。名前 `a`{.Agda} は `ek`{.Agda} に沿った輸送を介してのみ `p`{.Agda} と結ばれる。そのアリティは道によってのみ `k`{.Agda} に等しいからである。
<!--/-->

```agda
               → (p : Vec ⟪ A ⟫ k)
               → (a : Name) → codeOf a ≡ c → (ek : arity a ≡ k) → subst (Vec ⟪ A ⟫) ek (params a) ≡ p
               → WN.Acc♯ a
```

<!--en-->
**Proof** Induct on the vector `p`{.Agda} along `≺ᵥ`{.Agda} at length `k`{.Agda}, using `≺ᵥ-wf k`{.Agda}. The motive `Z p`{.Agda} is the statement just made for all such names `a`{.Agda}.
<!--zh-->
**证明** 沿长度为 `k`{.Agda} 的 `≺ᵥ`{.Agda} 对向量 `p`{.Agda} 归纳，用 `≺ᵥ-wf k`{.Agda}。动机 `Z p`{.Agda} 就是刚才对所有这样的名字 `a`{.Agda} 做出的陈述。
<!--ja-->
**証明** 長さ `k`{.Agda} での `≺ᵥ`{.Agda} に沿ってベクトル `p`{.Agda} についての帰納法を行い、`≺ᵥ-wf k`{.Agda} を用いる。動機 `Z p`{.Agda} は、そのような名前 `a`{.Agda} のすべてについて、いま述べた主張である。
<!--/-->

```agda
    accAtParam c ihC k ihK = Sheafified.induction (_≺ᵥ_ {k} {k}) ℓ (≺ᵥ-wf k) Z nZ step
      where
```

<!--en-->
The motive, with its propositionhood proof.
<!--zh-->
动机，附有它是命题的证明。
<!--ja-->
動機であり、命題であることの証明が付く。
<!--/-->

```agda
      Z : Vec ⟪ A ⟫ k → hProp (ℓ-suc ℓ)
      Z p = ((a : Name) → codeOf a ≡ c → (ek : arity a ≡ k) → subst (Vec ⟪ A ⟫) ek (params a) ≡ p → WN.Acc♯ a)
          , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → WN.isPropAcc♯
```

<!--en-->
The motive is null, by `WN.nullAcc♯`{.Agda} applied pointwise.
<!--zh-->
动机是零化的，逐点应用 `WN.nullAcc♯`{.Agda} 即得。
<!--ja-->
動機は零化的であり、`WN.nullAcc♯`{.Agda} を各点に適用して得られる。
<!--/-->

```agda
      nZ : (p : Vec ⟪ A ⟫ k) → isNull ℓ (Z p)
      nZ p P d f a qc ek qp = WN.nullAcc♯ a P d λ x → f x a qc ek qp
```

<!--en-->
At the induction step we may assume the statement for every vector `r ≺ᵥ p`{.Agda}. To show that `a`{.Agda} is accessible we apply `WN.acc`{.Agda}, so it remains to show that every `b ≺ₙ a`{.Agda} is accessible.
<!--zh-->
在归纳步骤中，可以假设对每个 `r ≺ᵥ p`{.Agda} 的向量陈述已成立。要证明 `a`{.Agda} 可及，就应用 `WN.acc`{.Agda}，因此只需证明每个 `b ≺ₙ a`{.Agda} 都可及。
<!--ja-->
帰納段階では、すべての `r ≺ᵥ p`{.Agda} についての主張を仮定してよい。`a`{.Agda} が到達可能であることを示すには `WN.acc`{.Agda} を適用するので、すべての `b ≺ₙ a`{.Agda} が到達可能であることを示せばよい。
<!--/-->

```agda
      step : (p : Vec ⟪ A ⟫ k) → ((r : Vec ⟪ A ⟫ k) → r ≺ᵥ p → ⟨ Z r ⟩) → ⟨ Z p ⟩
      step p ihp a qc ek qp = WN.acc down
        where
```

<!--en-->
A name `b`{.Agda} below `a`{.Agda} was decided at one of the three keys. If its code is smaller, `qc`{.Agda} transports the inequality to `codeOf b ≺ c`{.Agda}, and `ihC`{.Agda} applies. If the codes agree and its arity is smaller, then `arity b < arity a`{.Agda}, which is `arity b < k`{.Agda} by `ek`{.Agda}, and `ihK`{.Agda} applies.
<!--zh-->
`a`{.Agda} 之下的名字 `b`{.Agda}，是由三个键之一决定的。若它的编码更小，则 `qc`{.Agda} 把不等式传输为 `codeOf b ≺ c`{.Agda}，`ihC`{.Agda} 适用。若编码一致而它的元数更小，则 `arity b < arity a`{.Agda}，由 `ek`{.Agda} 即 `arity b < k`{.Agda}，`ihK`{.Agda} 适用。
<!--ja-->
`a`{.Agda} の下にある名前 `b`{.Agda} は、三つの鍵のどれかで決まっている。符号が小さければ、`qc`{.Agda} が不等式を `codeOf b ≺ c`{.Agda} に輸送し、`ihC`{.Agda} が使える。符号が一致してアリティが小さければ、`arity b < arity a`{.Agda} であり、`ek`{.Agda} により `arity b < k`{.Agda} となるので、`ihK`{.Agda} が使える。
<!--/-->

```agda
        down : (b : Name) → b ≺ₙ a → WN.Acc♯ b
        down b (inl h)           = ihC b (subst (λ v → codeOf b ≺ v) qc h)
        down b (inr (q , inl h)) = ihK b (sym q ∙ qc) (subst (λ j → arity b < j) ek h)
```

<!--en-->
The remaining case is the parameter key, and it is the only case that uses the hypothesis for smaller vectors. The code and arity of `b`{.Agda} equal those of `a`{.Agda}, so `b`{.Agda} has arity `k`{.Agda} and its parameters can be transported to length `k`{.Agda}. The recursive call at `pb ≺ᵥ p`{.Agda} then shows that `b`{.Agda} is accessible.
<!--zh-->
剩下的是参数键的情形，也只有这一情形用到关于更小向量的假设。`b`{.Agda} 的编码和元数与 `a`{.Agda} 的相等，所以 `b`{.Agda} 的元数是 `k`{.Agda}，它的参数可以传输到长度 `k`{.Agda}。在 `pb ≺ᵥ p`{.Agda} 处的递归调用于是证明 `b`{.Agda} 可及。
<!--ja-->
残るのはパラメータの鍵の場合であり、より小さなベクトルについての仮定を使うのはこの場合だけである。`b`{.Agda} の符号とアリティは `a`{.Agda} と等しいので、`b`{.Agda} のアリティは `k`{.Agda} であり、そのパラメータを長さ `k`{.Agda} へ輸送できる。`pb ≺ᵥ p`{.Agda} での再帰呼び出しが、`b`{.Agda} の到達可能性を示す。
<!--/-->

```agda
        down b (inr (q , inr (e , h))) = ihp pb hb b (sym q ∙ qc) eb refl
          where
```

<!--en-->
The equality of arities for `b`{.Agda} is assembled from the equality of arities for `a`{.Agda} and the one in the comparison.
<!--zh-->
`b`{.Agda} 的元数相等，由 `a`{.Agda} 的元数相等与比较中的元数相等装配而成。
<!--ja-->
`b`{.Agda} のアリティの等式は、`a`{.Agda} のアリティの等式と、比較に含まれるアリティの等式から組み立てる。
<!--/-->

```agda
          eb : arity b ≡ k
          eb = sym e ∙ ek
```

<!--en-->
The parameters of `b`{.Agda}, transported to length `k`{.Agda}.
<!--zh-->
`b`{.Agda} 的参数，传输到长度 `k`{.Agda}。
<!--ja-->
`b`{.Agda} のパラメータを、長さ `k`{.Agda} へ輸送したもの。
<!--/-->

```agda
          pb : Vec ⟪ A ⟫ k
          pb = subst (Vec ⟪ A ⟫) eb (params b)
```

<!--en-->
The strict comparison was made between the parameters of `b`{.Agda} and of `a`{.Agda} at their own lengths, while the recursive call needs `pb ≺ᵥ p`{.Agda}. Two steps close the gap: `≺ᵥ-subst-left`{.Agda} and `≺ᵥ-subst-right`{.Agda} rewrite the comparison to the common length, and the equation `qp`{.Agda} replaces the transported parameters of `a`{.Agda} by `p`{.Agda}.
<!--zh-->
严格比较是在 `b`{.Agda} 与 `a`{.Agda} 的参数各自的长度上做出的，而递归调用需要 `pb ≺ᵥ p`{.Agda}。两步弥合了这个差距：`≺ᵥ-subst-left`{.Agda} 与 `≺ᵥ-subst-right`{.Agda} 把比较改写到共同的长度上，等式 `qp`{.Agda} 再把 `a`{.Agda} 传输后的参数换成 `p`{.Agda}。
<!--ja-->
狭義の比較は `b`{.Agda} と `a`{.Agda} のパラメータの間で、それぞれの長さのまま行われたが、再帰呼び出しには `pb ≺ᵥ p`{.Agda} が必要である。二つのステップがこの差を埋める。`≺ᵥ-subst-left`{.Agda} と `≺ᵥ-subst-right`{.Agda} が比較を共通の長さへ書き換え、等式 `qp`{.Agda} が `a`{.Agda} の輸送されたパラメータを `p`{.Agda} に置き換える。
<!--/-->

```agda
          hb : pb ≺ᵥ p
          hb = subst (λ v → pb ≺ᵥ v) qp
            (transport (sym (≺ᵥ-subst-right ek pb (params a)))
              (transport (sym (≺ᵥ-subst-left eb (params b) (params a))) h))
```

<!--en-->
**Lemma** (`accAtArity`{.Agda}) The middle layer fixes the code and descends through the arities: if the names below `c`{.Agda} in code are accessible (`ihC`{.Agda}), every name with code `c`{.Agda} and arity `k`{.Agda} is accessible. Induction is on the natural number `k`{.Agda} with `WFI.induction`{.Agda}.
<!--zh-->
**引理** (`accAtArity`{.Agda}) 中间一重固定编码，沿元数下降：若编码低于 `c`{.Agda} 的名字都可及 (`ihC`{.Agda})，则编码为 `c`{.Agda}、元数为 `k`{.Agda} 的每个名字都可及。归纳对自然数 `k`{.Agda} 用 `WFI.induction`{.Agda} 进行。
<!--ja-->
**補題** (`accAtArity`{.Agda}) 中間の段は符号を固定し、アリティを通って下る。符号が `c`{.Agda} より下の名前が到達可能 (`ihC`{.Agda}) なら、符号が `c`{.Agda} でアリティが `k`{.Agda} のすべての名前は到達可能である。帰納法は自然数 `k`{.Agda} についての `WFI.induction`{.Agda} による。
<!--/-->

```agda
    accAtArity : (c : Limit) → ((b : Name) → codeOf b ≺ c → WN.Acc♯ b)
               → (k : ℕ) → (a : Name) → codeOf a ≡ c → arity a ≡ k → WN.Acc♯ a
    accAtArity c ihC = WFI.induction <-wellfounded outer
      where
```

<!--en-->
The body hands everything to the innermost layer. The parameters are transported to length `k`{.Agda}, and their accessibility is supplied by `≺ᵥ-wf`{.Agda}, which needs no recursion here. The only genuine induction is on the arity: the hypothesis `rk`{.Agda} about smaller numbers gives `ihK`{.Agda}, so that a name of code `c`{.Agda} and smaller arity is accessible by a recursive call at its own arity.
<!--zh-->
主体把一切交给最内层。参数被传输到长度 `k`{.Agda}，它们的可及性由 `≺ᵥ-wf`{.Agda} 提供，这里不需要递归。真正的归纳只发生在元数上：关于更小的数的假设 `rk`{.Agda} 给出 `ihK`{.Agda}，于是编码为 `c`{.Agda}、元数更小的名字，由它自己的元数处的递归调用而可及。
<!--ja-->
本体はすべてを最も内側の段に渡す。パラメータは長さ `k`{.Agda} へ輸送され、その到達可能性は `≺ᵥ-wf`{.Agda} が与えるので、ここでは再帰が要らない。本当の帰納法はアリティについてのものだけである。より小さな数についての仮定 `rk`{.Agda} が `ihK`{.Agda} を与え、符号が `c`{.Agda} でアリティがより小さい名前は、自分自身のアリティでの再帰呼び出しによって到達可能になる。
<!--/-->

```agda
      outer : (k : ℕ) → ((m : ℕ) → m < k → (a : Name) → codeOf a ≡ c → arity a ≡ m → WN.Acc♯ a)
            → (a : Name) → codeOf a ≡ c → arity a ≡ k → WN.Acc♯ a
      outer k rk a qc ek = accAtParam c ihC k (λ b q h → rk (arity b) h b q refl)
        (subst (Vec ⟪ A ⟫) ek (params a)) a qc ek refl
```

<!--en-->
**Theorem** (`≺ₙ-wf`{.Agda}) Every name is accessible. The outermost layer is a sheafified induction on the code of `a`{.Agda} along the well-foundedness `≺-wf`{.Agda} of the code order, with the motive `ZC c`{.Agda} that every name of code `c`{.Agda} is accessible.
<!--zh-->
**定理** (`≺ₙ-wf`{.Agda}) 每个名字都可及。最外层是沿编码序的良基性 `≺-wf`{.Agda}、对 `a`{.Agda} 的编码做的层化归纳，动机 `ZC c`{.Agda} 是：编码为 `c`{.Agda} 的每个名字都可及。
<!--ja-->
**定理** (`≺ₙ-wf`{.Agda}) すべての名前は到達可能である。最も外側の段は、符号の順序の整礎性 `≺-wf`{.Agda} に沿った `a`{.Agda} の符号についての層化された帰納法で、動機 `ZC c`{.Agda} は、符号が `c`{.Agda} のすべての名前が到達可能であることである。
<!--/-->

```agda
  ≺ₙ-wf : WN.WellFounded♯
  ≺ₙ-wf a = Sheafified.induction _≺_ ℓ ≺-wf ZC nZC stepC (codeOf a) a refl
    where
```

<!--en-->
The motive and its propositionhood proof.
<!--zh-->
动机及其为命题的证明。
<!--ja-->
動機と、それが命題であることの証明。
<!--/-->

```agda
    ZC : Limit → hProp (ℓ-suc ℓ)
    ZC c = ((a : Name) → codeOf a ≡ c → WN.Acc♯ a) , isPropΠ λ _ → isPropΠ λ _ → WN.isPropAcc♯
```

<!--en-->
The motive is null, again pointwise by `WN.nullAcc♯`{.Agda}.
<!--zh-->
动机是零化的，同样逐点由 `WN.nullAcc♯`{.Agda} 得出。
<!--ja-->
動機は零化的であり、ここでも各点で `WN.nullAcc♯`{.Agda} から従う。
<!--/-->

```agda
    nZC : (c : Limit) → isNull ℓ (ZC c)
    nZC c P d f a q = WN.nullAcc♯ a P d λ p → f p a q
```

<!--en-->
At the induction step, the middle layer `accAtArity`{.Agda} is applied at the arity of `a`{.Agda}. Its hypothesis `ihC`{.Agda} about smaller codes is the induction hypothesis of this layer, applied at the code of the name in question. Thus every name is accessible for the three-key comparison, which is the well-foundedness law of a strict well-order.
<!--zh-->
在归纳步骤中，中间一重 `accAtArity`{.Agda} 在 `a`{.Agda} 的元数处应用。它关于更小编码的假设 `ihC`{.Agda}，就是这一重的归纳假设在相应名字的编码处的应用。于是每个名字对三键比较都可及，这正是严格良序的良基性定律。
<!--ja-->
帰納段階では、中間の段 `accAtArity`{.Agda} を `a`{.Agda} のアリティで適用する。より小さな符号についての仮定 `ihC`{.Agda} は、この段の帰納法の仮定を、当の名前の符号で適用したものである。こうしてすべての名前が三つの鍵による比較について到達可能になり、これが狭義整列順序の整礎性の法則である。
<!--/-->

```agda
    stepC : (c : Limit) → ((c' : Limit) → c' ≺ c → ⟨ ZC c' ⟩) → ⟨ ZC c ⟩
    stepC c ihC a qc = accAtArity c (λ b h → ihC (codeOf b) h b refl) (arity a) a qc refl
```

<!--en-->
## The least name

The four laws are now proved, and a record packages them as a strict well-order of the names. A name denotes a set `x`{.Agda} when its denotation equals `x`{.Agda}; this is a proposition because equality in `V♯`{.Agda} is, and it is null because equality in `V♯`{.Agda} is separated along irrefutable propositions (`sep`{.Agda}). The least-element search of the strict well-order then applies to the names that denote `x`{.Agda}.
<!--zh-->
## 最小名字

四条定律现已证明，用一个记录把它们封装为名字上的严格良序。当名字的指称等于集合 `x`{.Agda} 时，称它指称 `x`{.Agda}；这是命题，因为 `V♯`{.Agda} 中的相等是命题；它还是零化的，因为 `V♯`{.Agda} 中的相等沿不可反驳命题可分离 (`sep`{.Agda})。严格良序的最小元搜索于是适用于指称 `x`{.Agda} 的那些名字。
<!--ja-->
## 最小の名前

四つの法則が証明されたので、レコードがそれらを名前の上の狭義整列順序としてまとめる。名前が集合 `x`{.Agda} を指すとは、その指すものが `x`{.Agda} に等しいことである。これが命題であるのは `V♯`{.Agda} の等しさが命題だからであり、零化的であるのは `V♯`{.Agda} の等しさが反論不能な命題に沿って分離されるからである (`sep`{.Agda})。狭義整列順序の最小要素の探索は、`x`{.Agda} を指す名前に適用される。
<!--/-->

<!--en-->
**Construction** (`nameOrder`{.Agda}) The record collects the comparison `_≺ₙ_`{.Agda}, its trichotomy, irreflexivity, transitivity and well-foundedness. Nothing new is proved here: a later construction can consume a strict well-order of the names without knowing how it was assembled.
<!--zh-->
**构造** (`nameOrder`{.Agda}) 这个记录收集比较 `_≺ₙ_`{.Agda}、它的三分律、非自反性、传递性与良基性。这里没有证明任何新东西：之后的构造可以使用名字上的严格良序，而不必知道它是如何装配的。
<!--ja-->
**構成** (`nameOrder`{.Agda}) このレコードは、比較 `_≺ₙ_`{.Agda} とその三分律、非反射性、推移性、整礎性を集める。ここで新しいことは何も証明されない。後の構成は、名前の上の狭義整列順序を、それがどう組み立てられたかを知らずに使える。
<!--/-->

```agda
  nameOrder : SWO♯ Name
```

<!--en-->
The field `_<∙_`{.Agda} is the comparison `_≺ₙ_`{.Agda}, and its trichotomy is `≺ₙ-tri`{.Agda}.
<!--zh-->
字段 `_<∙_`{.Agda} 是比较 `_≺ₙ_`{.Agda}，它的三分律是 `≺ₙ-tri`{.Agda}。
<!--ja-->
フィールド `_<∙_`{.Agda} は比較 `_≺ₙ_`{.Agda} であり、その三分律は `≺ₙ-tri`{.Agda} である。
<!--/-->

```agda
  nameOrder = record
    { _<∙_   = _≺ₙ_
    ; tri∙   = ≺ₙ-tri
```

<!--en-->
The other fields are the remaining laws proved above, which make the comparison a strict well-order: `≺ₙ-irr`{.Agda}, `≺ₙ-trans`{.Agda} and `≺ₙ-wf`{.Agda}.
<!--zh-->
其余字段是上面证明的其他定律，它们使比较成为严格良序：`≺ₙ-irr`{.Agda}、`≺ₙ-trans`{.Agda} 与 `≺ₙ-wf`{.Agda}。
<!--ja-->
他のフィールドは上で証明した残りの法則であり、比較を狭義の整列順序にする。`≺ₙ-irr`{.Agda}、`≺ₙ-trans`{.Agda}、`≺ₙ-wf`{.Agda} である。
<!--/-->

```agda
    ; irr∙   = ≺ₙ-irr
    ; trans∙ = ≺ₙ-trans
    ; wf∙    = ≺ₙ-wf }
```

<!--en-->
**Construction** (`Denotes`{.Agda}) For a set `x`{.Agda} and a name `a`{.Agda}, the null proposition that `a`{.Agda} denotes `x`{.Agda}. Equality in `V♯`{.Agda} is a proposition by `trunc`{.Agda}, and it is null because `sep`{.Agda} separates equalities along irrefutable propositions.
<!--zh-->
**构造** (`Denotes`{.Agda}) 对集合 `x`{.Agda} 和名字 `a`{.Agda}，「`a`{.Agda} 指称 `x`{.Agda}」是一个零化命题。`V♯`{.Agda} 中的相等由 `trunc`{.Agda} 是命题，而它是零化的，因为 `sep`{.Agda} 沿不可反驳命题分离相等。
<!--ja-->
**構成** (`Denotes`{.Agda}) 集合 `x`{.Agda} と名前 `a`{.Agda} について、`a`{.Agda} が `x`{.Agda} を指すという零化命題である。`V♯`{.Agda} の等しさは `trunc`{.Agda} により命題であり、`sep`{.Agda} が反論不能な命題に沿って等式を分離するので零化的である。
<!--/-->

```agda
  Denotes : S → Name → hProp♯ ℓ (ℓ-suc ℓ)
  Denotes x a = ((denote a ≡ x) , trunc (denote a) x) , λ P d f → sep P d (denote a) x f
```

<!--en-->
**Theorem** (`leastName`{.Agda}) If a set `x`{.Agda} is merely denoted by some name, then it is merely denoted by a least name. The search `leastExistsˢ`{.Agda} descends along the well-foundedness of `nameOrder`{.Agda} and at each name asks whether a smaller name still denotes `x`{.Agda}. The question is answered by the free excluded middle for propositions with small copies. The type of names is small and presented by itself through `idEquiv Name`{.Agda}, and denotation is an equality of sets, which has a small copy because the hierarchy is locally small (`locallySmall`{.Agda}). So no resizing is used.
<!--zh-->
**定理** (`leastName`{.Agda}) 若集合 `x`{.Agda} 仅仅被某个名字指称，则它仅仅被一个最小名字指称。搜索 `leastExistsˢ`{.Agda} 沿 `nameOrder`{.Agda} 的良基性下降，在每个名字处问：是否还有更小的名字指称 `x`{.Agda}。这个问题由对有小副本的命题免费的排中律回答。名字的类型是小的，经由 `idEquiv Name`{.Agda} 以自身为呈现；指称是集合之间的相等，由于[层级]{.term-ref #hierarchy}是局部小的 (`locallySmall`{.Agda})，它有小副本。因此这里不用任何降级。
<!--ja-->
**定理** (`leastName`{.Agda}) 集合 `x`{.Agda} が単にある名前に指されるなら、単にある最小の名前に指される。探索 `leastExistsˢ`{.Agda} は `nameOrder`{.Agda} の整礎性に沿って下り、各名前で、`x`{.Agda} を指すより小さな名前がまだあるかを問う。この問いには、小さな複製をもつ命題についての無償の排中律が答える。名前の型は小さく、`idEquiv Name`{.Agda} によってそれ自身で提示される。指すことは集合の等しさであり、階層は局所的に小さい (`locallySmall`{.Agda}) ので小さな複製をもつ。したがってリサイズは使わない。
<!--/-->

```agda
  leastName : (x : S) → ∥ Σ[ a ∶ Name ] ⟨ Denotes x a ⟩♯ ∥♯[ ℓ ]
            → ∥ Σ[ a ∶ Name ] IsLeast nameOrder (Denotes x) a ∥♯[ ℓ ]
  leastName x = leastExistsˢ nameOrder (idEquiv Name) (Denotes x) (λ b → locallySmall (denote b) x)
```

</div>
</details>

<!--en-->
## Recap

Every definable subset of a stage now has a name, and the names carry a strict well-order, so that a least name denoting a given set can be selected. A `Name`{.Agda} is a number, a parameter-free formula with one more variable position, and a vector of parameters of that length; `denote`{.Agda} is the subset it carves, and `denote-mem`{.Agda} says that its members are exactly those satisfying the formula in the inner semantics by which `𝒟ₒ`{.Agda} was defined. `names-complete`{.Agda} says that every member of `𝒟ₒ A`{.Agda} is denoted by some name, and the existence is a sheaf existential, because `𝒟ₒ-inv`{.Agda} supplies the formula only merely.

The first key is placed in the limit stage by `code∈limit`{.Agda}, and `code-inj`{.Agda} recovers a formula from its code once the arities are aligned. The parameters are compared by `_≺ᵥ_`{.Agda} across lengths, the names by the three-key comparison `_≺ₙ_`{.Agda}, and `nameOrder`{.Agda} collects the four laws. Thus `leastName`{.Agda} answers the third question: a family of subsets of one stage becomes a family of names, and a canonical representative is chosen without choosing a formula. The next chapter uses these orders to well-order all stages at once.
<!--zh-->
## 小结

现在，一个[层]{.term-ref #stage}的每个可定义子集都有名字，名字上有严格良序，所以可以选出指称给定集合的最小名字。`Name`{.Agda} 是一个数、一条多一个变元位置的无参公式、以及同样长度的参数向量；`denote`{.Agda} 是它切出的子集，`denote-mem`{.Agda} 说它的元素恰是在内部语义下满足该公式的元素，`𝒟ₒ`{.Agda} 正是用这种语义定义的。`names-complete`{.Agda} 说 `𝒟ₒ A`{.Agda} 的每个元素都被某个名字指称，这里的存在是层化存在量化，因为 `𝒟ₒ-inv`{.Agda} 只是仅仅提供公式。

第一个键由 `code∈limit`{.Agda} 放入极限层，`code-inj`{.Agda} 在元数对齐之后由编码还原公式。参数按 `_≺ᵥ_`{.Agda} 跨长度比较，名字按三键比较 `_≺ₙ_`{.Agda}，`nameOrder`{.Agda} 收集四条定律。于是 `leastName`{.Agda} 回答了第三个问题：一个[层]{.term-ref #stage}的子集族变成名字族，不必选取公式就能选出典范的代表。下一章用这些序一次性给所有[层]{.term-ref #stage}良序化。
<!--ja-->
## まとめ

段階のすべての定義可能部分集合は名前をもち、名前は狭義整列順序をもつので、与えられた集合を指す最小の名前を選べる。`Name`{.Agda} は、数、変数位置が一つ多い無パラメータの論理式、その長さのパラメータのベクトルであり、`denote`{.Agda} はそれが切り出す部分集合である。`denote-mem`{.Agda} は、その要素がちょうど、`𝒟ₒ`{.Agda} を定義した内部の意味論でその論理式を満たすものであると述べる。`names-complete`{.Agda} は `𝒟ₒ A`{.Agda} のすべての要素がある名前に指されると述べ、この存在は層化存在量化である。`𝒟ₒ-inv`{.Agda} が論理式を単に与えるだけだからである。

第一の鍵は `code∈limit`{.Agda} により極限段階に置かれ、`code-inj`{.Agda} はアリティがそろった後に符号から論理式を復元する。パラメータは `_≺ᵥ_`{.Agda} で長さをまたいで比較され、名前は三つの鍵による比較 `_≺ₙ_`{.Agda} で比較され、`nameOrder`{.Agda} が四つの法則を集める。こうして `leastName`{.Agda} は第三の問いに答える。一つの段階の部分集合の族が名前の族になり、論理式を選ぶことなく、正準な代表が選ばれる。次の章は、これらの順序を用いてすべての段階を一度に整列する。
<!--/-->
