```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Separation and replacement, bounded
<!--zh-->
# 有界分离与替换
<!--ja-->
# 有界な分出公理と置換公理
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter proves separation and replacement in the constructible universe for formulas whose quantifiers are bounded, each giving a unique set (`separateΔ₀`{.Agda}, `replaceΔ₀`{.Agda}). Separation finds one stage that contains the constants of the formula and the source set, and carves the subset out there as a definable subset; replacement bounds the image of a functional relation below an ordinal and then separates it. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章在可构造宇宙中，对量词有界的公式证明分离与替换，各自给出唯一的集合 (`separateΔ₀`{.Agda}、`replaceΔ₀`{.Agda})。分离先找到一个同时包含公式中的常元和源集合的[层]{.term-ref #stage}，并在该[层]{.term-ref #stage}中把子集作为可定义子集截取出来；替换则先把函数式关系的像界定在某个序数之下，再对它作分离。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は構成可能宇宙において、量化子が有界な論理式に対する分出と置換を証明し、それぞれ一意な集合を与える (`separateΔ₀`{.Agda}、`replaceΔ₀`{.Agda})。分出は論理式の定数と元の集合をともに含む一つの段階を見つけ、そこで部分集合を定義可能部分集合として切り出す。置換は関数的な関係の像をある順序数の下に抑え、そのうえで分出する。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Axioms.Separation {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯⁺; ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; rec♯; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇
        ; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-∧; δ-∃∈ )
open import FOL.Manipulation.ConstantBounding
  using ( BoundedTm; BoundedFo; BoundedTm-mono; BoundedFo-mono; module Relabel )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
import FOL.Semantics
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( ∅ )
open import L.Definability {ℓ} Ω♯r using ( module DefOf )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; ∅-ord; boundingOrd; bound2 )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮̃ʟ; isL; isL-trans; Lset; Lset-trans; Lset-mono; 𝒟ₒ; 𝒟ₒ-intro; Lset→isL; _⊨̃_; abs₀ )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS; 𝒟ₒ→isL; uniqueL )
```

<!--en-->
## The setting

Bounded separation takes place in the constructible structure `𝒮̃ʟ`{.Agda}, but it is proved by comparing the constructible universe with its ambient hierarchy `V♯`{.Agda}, so both appear and we keep their notation apart. Opening `𝒮̃ʟ`{.Agda} brings in the carrier `S`{.Agda} of constructible sets and the membership `_∈ˢ_`{.Agda} of the constructible universe. The membership of `V♯`{.Agda} is the corresponding relation of the structure `𝒮̃ᵥ`{.Agda}; we rename it `_∈_`{.Agda}, and `_∈ᵗ_`{.Agda} denotes the type of its proofs. A class is `Transitive`{.Agda} when it is closed under members, and the connectives of the null propositions interpret the logical symbols.
<!--zh-->
## 设置

有界分离发生在可构造结构 `𝒮̃ʟ`{.Agda} 中，但证明靠的是比较可构造宇宙与它的外围[层级]{.term-ref #hierarchy} `V♯`{.Agda}，所以两者都会出现，我们把它们的记号分开。打开 `𝒮̃ʟ`{.Agda} 引入可构造集合的载体 `S`{.Agda} 与可构造宇宙的成员关系 `_∈ˢ_`{.Agda}。`V♯`{.Agda} 的成员关系是结构 `𝒮̃ᵥ`{.Agda} 的相应关系，我们把它改名为 `_∈_`{.Agda}，而 `_∈ᵗ_`{.Agda} 表示它的证明的类型。一个类对元素闭合时称为传递的 (`Transitive`{.Agda})，零化命题的联结词解释各逻辑符号。
<!--ja-->
## 設定

有界な分出は構成可能構造 `𝒮̃ʟ`{.Agda} の中で行われるが、その証明は構成可能宇宙とその周囲の階層 `V♯`{.Agda} を比較して行うので、両者が現れ、記法を区別しておく。`𝒮̃ʟ`{.Agda} を開くと、構成可能集合の台 `S`{.Agda} と構成可能宇宙の帰属関係 `_∈ˢ_`{.Agda} が入る。`V♯`{.Agda} の帰属関係は構造 `𝒮̃ᵥ`{.Agda} の対応する関係であり、これを `_∈_`{.Agda} と改名する。`_∈ᵗ_`{.Agda} はその証明の型を表す。クラスが要素について閉じているとき `Transitive`{.Agda} といい、零化命題の結合子が論理記号を解釈する。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_; Transitive )
  renaming ( _∈ˢ_ to _∈_ )
open Connectives {ℓ}
```

<!--en-->
From `ModelL`{.Agda} we take `SetOf Q`{.Agda}, the type of constructible sets whose members are exactly the elements satisfying `Q`{.Agda}. Each statement below asserts that this type is contractible for a suitable class `Q`{.Agda}.
<!--zh-->
我们从 `ModelL`{.Agda} 取用 `SetOf Q`{.Agda}，即元素恰是满足 `Q`{.Agda} 者的可构造集合所成的类型。下面的每个陈述都断言，对适当的类 `Q`{.Agda}，这个类型可缩。
<!--ja-->
`ModelL`{.Agda} からは `SetOf Q`{.Agda}、すなわち `Q`{.Agda} を満たす要素だけを要素とする構成可能集合の型を使う。以下の各主張は、適切なクラス `Q`{.Agda} についてこの型が可縮であることを述べる。
<!--/-->

```agda
module ModelL = FOL.ZFModel 𝒮̃ʟ sheafTruth
open ModelL using ( SetOf )
```

<!--en-->
Formulas whose constants are sets of `V♯`{.Agda} are interpreted by the semantics `SemV`{.Agda} of the structure `𝒮̃ᵥ`{.Agda}, with every constant read as itself. The satisfaction relation of this ambient reading is written `γ ⊨v φ`{.Agda}.
<!--zh-->
常元是 `V♯`{.Agda} 的集合的公式，由结构 `𝒮̃ᵥ`{.Agda} 的语义 `SemV`{.Agda} 解释，每个常元都取其自身。这种外围读法的满足关系写作 `γ ⊨v φ`{.Agda}。
<!--ja-->
定数が `V♯`{.Agda} の集合である論理式は、構造 `𝒮̃ᵥ`{.Agda} の意味論 `SemV`{.Agda} で解釈され、各定数はそれ自身として読まれる。この周囲の読み方の充足関係を `γ ⊨v φ`{.Agda} と書く。
<!--/-->

```agda
module SemV = FOL.Semantics 𝒮̃ᵥ (sheafTruth V♯)
open SemV.At V♯ id using () renaming ( _⊨_ to _⊨v_ )
```

<!--en-->
Inside the constructible universe, satisfaction `γ ⊨̃ φ`{.Agda} is the reading of formulas over constructible sets that `L.Constructible`{.Agda} obtains from the absoluteness machinery at `isL`{.Agda} and shares with every later chapter. From the same chapter we take `abs₀`{.Agda}, the absoluteness of bounded formulas: for such a formula, the satisfaction inside the constructible universe equals the ambient satisfaction at the environment of underlying sets.
<!--zh-->
在可构造宇宙内部，满足关系 `γ ⊨̃ φ`{.Agda} 是 `L.Constructible`{.Agda} 在类 `isL`{.Agda} 上从绝对性设施得到、并为后续各章共用的、对可构造集合上公式的读法。我们从同一章取用 `abs₀`{.Agda}，即有界公式的绝对性：对这样的公式，可构造宇宙内部的满足等于[底层]{.gloss}集合环境处的外围满足。
<!--ja-->
構成可能宇宙の内部では、充足関係 `γ ⊨̃ φ`{.Agda} は、`L.Constructible`{.Agda} が `isL`{.Agda} で絶対性の仕組みから作り、後の章と共有する、構成可能集合上の論理式の読み方である。同じ章から `abs₀`{.Agda}、すなわち有界な論理式の絶対性を使う。そのような論理式については、構成可能宇宙の内部での充足は、基礎集合の環境での周囲の充足に等しい。
<!--/-->

<!--en-->
## The image of a relation

Replacement forms the set of the values that a formula assigns to the members of a set. We first describe the class of these values. For a formula `φ`{.Agda} with two free variables and a constructible set `a`{.Agda}, `ReplImage a φ z`{.Agda} says that some `x`{.Agda} in `a`{.Agda} is related to `z`{.Agda} by `φ`{.Agda}. The environment is `x ∷ z ∷ []`{.Agda}: the source `x`{.Agda} is in position zero and the candidate value `z`{.Agda} in position one. The existential is the sheaf existential, so it does not retain which `x`{.Agda} is the source. At this point `φ`{.Agda} need not be bounded, and the relation need not be functional.
<!--zh-->
## 关系的像

替换把一个公式指派给集合各元素的值汇集成集合。我们先描述这些值所成的类。对带两个自由变元的公式 `φ`{.Agda} 与可构造集合 `a`{.Agda}，`ReplImage a φ z`{.Agda} 说：`a`{.Agda} 中有某个 `x`{.Agda} 通过 `φ`{.Agda} 与 `z`{.Agda} 相关。环境是 `x ∷ z ∷ []`{.Agda}：来源 `x`{.Agda} 在位置零，候选值 `z`{.Agda} 在位置一。这里的存在量词是层化存在量化，所以并不保留哪个 `x`{.Agda} 是来源。此刻 `φ`{.Agda} 不必有界，关系也不必是函数性的。
<!--ja-->
## 関係の像

置換は、論理式が集合の各要素に割り当てる値を集めて集合にする。まず、これらの値のクラスを記述する。自由変数を二つもつ論理式 `φ`{.Agda} と構成可能集合 `a`{.Agda} に対して、`ReplImage a φ z`{.Agda} は、`a`{.Agda} のある `x`{.Agda} が `φ`{.Agda} によって `z`{.Agda} と関係することを述べる。環境は `x ∷ z ∷ []`{.Agda} であり、元の `x`{.Agda} が位置 0、候補の値 `z`{.Agda} が位置 1 にある。存在量化は層化存在量化なので、どの `x`{.Agda} が元であるかは保持されない。この時点では `φ`{.Agda} が有界である必要も、関係が関数的である必要もない。
<!--/-->

```agda
ReplImage : (a : S) (φ : Formula S 2) → S → Ω♯⁺ ℓ
ReplImage a φ z = ∃̃[ x ∶ S ] (x ∈ˢ a) ∧ ((x ∷ z ∷ []) ⊨̃ φ)
```

<!--en-->
To show that the image is a set we must find one stage that contains all of its values. The module `FunctionalImage`{.Agda} does this for an arbitrary relation `R`{.Agda} that is functional on `a`{.Agda}, that is, for which every member `x`{.Agda} of `a`{.Agda} has a contractible type of values `y`{.Agda} with `R x y`{.Agda}. Contractibility gives the unique value as data, so no choice is involved. The members of `a`{.Agda} are enumerated by the small type `⟪ a .fst ⟫`{.Agda}, and a family of ordinals indexed by a small type has a bounding ordinal; the type of all constructible members of `a`{.Agda} is too large for this.
<!--zh-->
要说明像是集合，必须找到一个包含其所有值的[层]{.term-ref #stage}。模块 `FunctionalImage`{.Agda} 对在 `a`{.Agda} 上函数性的任意关系 `R`{.Agda} 完成这件事，即对 `a`{.Agda} 的每个元素 `x`{.Agda}，满足 `R x y`{.Agda} 的值 `y`{.Agda} 构成的类型可缩。可缩性把唯一的值作为数据交出，所以不涉及选择。`a`{.Agda} 的元素由小类型 `⟪ a .fst ⟫`{.Agda} 枚举，由小类型编号的序数族有上界序数；而 `a`{.Agda} 的全部可构造元素所成的类型对此太大。
<!--ja-->
像が集合であることを示すには、そのすべての値を含む一つの段階を見つけなければならない。モジュール `FunctionalImage`{.Agda} は、`a`{.Agda} 上で関数的な任意の関係 `R`{.Agda}、すなわち `a`{.Agda} の各要素 `x`{.Agda} について `R x y`{.Agda} を満たす値 `y`{.Agda} の型が可縮であるような関係に対して、これを行う。可縮性は一意な値をデータとして与えるので、選択は関与しない。`a`{.Agda} の要素は小さな型 `⟪ a .fst ⟫`{.Agda} で列挙され、小さな型で添字付けられた順序数の族には上界順序数がある。`a`{.Agda} のすべての構成可能な要素の型は、これには大きすぎる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module FunctionalImage (a : S) (R : S → S → Ω♯⁺ ℓ)
                       (fc : (x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ R x y ⟩♯)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The type `Mem`{.Agda} pairs a constructible set `x`{.Agda} with the proof that it belongs to `a`{.Agda}. It has level `ℓ-suc ℓ`{.Agda}, so it is not a small index type.
<!--zh-->
类型 `Mem`{.Agda} 把可构造集合 `x`{.Agda} 与它属于 `a`{.Agda} 的证明配成一对。它的等级是 `ℓ-suc ℓ`{.Agda}，所以不是小的下标类型。
<!--ja-->
型 `Mem`{.Agda} は、構成可能集合 `x`{.Agda} と、それが `a`{.Agda} に属することの証明の対である。そのレベルは `ℓ-suc ℓ`{.Agda} なので、小さな添字の型ではない。
<!--/-->

```agda
  Mem : Type (ℓ-suc ℓ)
  Mem = Σ[ x ∶ S ] ⟨ x ∈ˢ a ⟩♯
```

<!--en-->
For a member `p`{.Agda}, the contractible type of values has a centre, and `img p`{.Agda} is the first component of that centre: the value that the relation assigns to `p`{.Agda}.
<!--zh-->
对元素 `p`{.Agda}，值的可缩类型有一个中心，`img p`{.Agda} 是该中心的第一分量，即关系指派给 `p`{.Agda} 的值。
<!--ja-->
要素 `p`{.Agda} について、値の可縮な型には中心があり、`img p`{.Agda} はその中心の第一成分、すなわち関係が `p`{.Agda} に割り当てる値である。
<!--/-->

```agda
  img : Mem → S
  img p = fc (p .fst) (p .snd) .fst .fst
```

<!--en-->
**Lemma** (`img-uniq`{.Agda}) Every value related to `p`{.Agda} is equal to `img p`{.Agda}. The contraction of the fibre sends the pair `(y , h)`{.Agda} to a path from the centre, and the first projection of that path is the required equality.
<!--zh-->
**引理** (`img-uniq`{.Agda}) 与 `p`{.Agda} 相关的每个值都等于 `img p`{.Agda}。纤维的收缩把对 `(y , h)`{.Agda} 送到一条从中心出发的路径，这条路径的第一投影就是所求的等式。
<!--ja-->
**補題** (`img-uniq`{.Agda}) `p`{.Agda} と関係するすべての値は `img p`{.Agda} に等しい。ファイバーの収縮は対 `(y , h)`{.Agda} を中心からのパスに送り、そのパスの第一射影が求める等式である。
<!--/-->

```agda
  img-uniq : (p : Mem) (y : S) → ⟨ R (p .fst) y ⟩♯ → img p ≡ y
  img-uniq p y h = cong (λ p → p .fst) (fc (p .fst) (p .snd) .snd (y , h))
```

<!--en-->
A presented member `m`{.Agda} of the underlying set of `a`{.Agda} is a member of `a`{.Agda}, and it is constructible by the transitivity `isL-trans`{.Agda} of the constructible class. The function `memS`{.Agda} packages it with these proofs as an element of `Mem`{.Agda}. This is the small family through which the relation is read.
<!--zh-->
`a`{.Agda} 的[底层]{.gloss}集合的呈现中的元素 `m`{.Agda} 属于 `a`{.Agda}，并且由可构造类的传递性 `isL-trans`{.Agda} 知它是可构造的。函数 `memS`{.Agda} 把它连同这些证明打包成 `Mem`{.Agda} 的元素。这就是用来读取关系的小族。
<!--ja-->
`a`{.Agda} の基礎集合の提示の要素 `m`{.Agda} は `a`{.Agda} の要素であり、構成可能なクラスの推移性 `isL-trans`{.Agda} により構成可能である。関数 `memS`{.Agda} は、これをそれらの証明とともに `Mem`{.Agda} の要素として包む。これが関係を読むための小さな族である。
<!--/-->

```agda
  private
    memS : ⟪ a .fst ⟫ → Mem
    memS m = (⟪ a .fst ⟫↪ m , isL-trans (member (a .fst) m) (a .snd)) , member (a .fst) m
```

<!--en-->
For each presented member `m`{.Agda}, the value `img (memS m)`{.Agda} is constructible and has a least stage. The family of these stage indices is indexed by the small type `⟪ a .fst ⟫`{.Agda}, and every index is an ordinal by `stage-ord`{.Agda}, so `boundingOrd`{.Agda} gives an ordinal above all of them.
<!--zh-->
对每个呈现中的元素 `m`{.Agda}，值 `img (memS m)`{.Agda} 是可构造的，因而有最小的[层]{.term-ref #stage}。这些层索引构成的族由小类型 `⟪ a .fst ⟫`{.Agda} 编号，且由 `stage-ord`{.Agda} 知每个索引都是序数，所以 `boundingOrd`{.Agda} 给出一个高于它们全体的序数。
<!--ja-->
提示の各要素 `m`{.Agda} について、値 `img (memS m)`{.Agda} は構成可能であり、最小の段階をもつ。これらの段階の添字の族は小さな型 `⟪ a .fst ⟫`{.Agda} で添字付けられ、`stage-ord`{.Agda} によりどの添字も順序数なので、`boundingOrd`{.Agda} はそれらすべての上にある順序数を与える。
<!--/-->

```agda
    bImg : Σ[ β ∶ V♯ ] (IsOrd β × ((m : ⟪ a .fst ⟫)
             → stage ((img (memS m)) .fst) (img (memS m) .snd) ∈ᵗ β))
    bImg = boundingOrd ⟪ a .fst ⟫
      (λ m → stage ((img (memS m)) .fst) (img (memS m) .snd))
      (λ m → stage-ord ((img (memS m)) .fst) (img (memS m) .snd))
```

<!--en-->
The first component of this result is the stage index `βimg`{.Agda}, and the second component certifies that it is an ordinal. The stage itself is `Lset βimg`{.Agda}.
<!--zh-->
这个结果的第一分量是层索引 `βimg`{.Agda}，第二分量证明它是序数。[层]{.term-ref #stage}本身是 `Lset βimg`{.Agda}。
<!--ja-->
この結果の第一成分が段階の添字 `βimg`{.Agda} であり、第二成分はそれが順序数であることを保証する。段階そのものは `Lset βimg`{.Agda} である。
<!--/-->

```agda
  βimg : V♯
  βimg = bImg .fst

  βimg-ord : IsOrd βimg
  βimg-ord = bImg .snd .fst
```

<!--en-->
**Lemma** (`range∈βimg`{.Agda}) Every value related to a member of `a`{.Agda} lies in the stage `Lset βimg`{.Agda}.
<!--zh-->
**引理** (`range∈βimg`{.Agda}) 与 `a`{.Agda} 的某个元素相关的每个值都属于[层]{.term-ref #stage} `Lset βimg`{.Agda}。
<!--ja-->
**補題** (`range∈βimg`{.Agda}) `a`{.Agda} の要素と関係するすべての値は、段階 `Lset βimg`{.Agda} に属する。
<!--/-->

```agda
  range∈βimg : (x : S) → ⟨ x ∈ˢ a ⟩♯ → (y : S) → ⟨ R x y ⟩♯ → y .fst ∈ᵗ Lset βimg
```

<!--en-->
**Proof** Let `x`{.Agda} be a member of `a`{.Agda} and `y`{.Agda} a value with `R x y`{.Agda}. The member `x`{.Agda} is presented by some index `m`{.Agda}, and functionality identifies `y`{.Agda} with the value `img (memS m)`{.Agda}. That value lies in its own stage by `stage-mem`{.Agda}, the stage index lies below `βimg`{.Agda}, and `Lset-mono`{.Agda} carries the membership up to `Lset βimg`{.Agda}. A transport along the identification of the value with `y`{.Agda} finishes the proof.
<!--zh-->
**证明** 设 `x`{.Agda} 是 `a`{.Agda} 的元素，`y`{.Agda} 是满足 `R x y`{.Agda} 的值。元素 `x`{.Agda} 由某个下标 `m`{.Agda} 呈现，函数性把 `y`{.Agda} 与值 `img (memS m)`{.Agda} 等同起来。该值由 `stage-mem`{.Agda} 属于它自己的[层]{.term-ref #stage}，这个层索引属于 `βimg`{.Agda}，`Lset-mono`{.Agda} 把这一成员关系上推到 `Lset βimg`{.Agda}。最后沿该值与 `y`{.Agda} 的等同作一次传输，证明即告完成。
<!--ja-->
**証明** `x`{.Agda} を `a`{.Agda} の要素、`y`{.Agda} を `R x y`{.Agda} を満たす値とする。要素 `x`{.Agda} はある添字 `m`{.Agda} で提示され、関数性により `y`{.Agda} は値 `img (memS m)`{.Agda} と同一視される。その値は `stage-mem`{.Agda} により自分自身の段階に属し、その段階の添字は `βimg`{.Agda} に属し、`Lset-mono`{.Agda} がこの帰属を `Lset βimg`{.Agda} へ引き上げる。最後に、その値と `y`{.Agda} の同一視に沿って輸送すれば証明が終わる。
<!--/-->

```agda
  range∈βimg x x∈a y h = subst (λ w → w .fst ∈ᵗ Lset βimg) image≡y
    (Lset-mono {α = βimg} {β = stage ((img (memS m)) .fst) (img (memS m) .snd)}
      (bImg .snd .snd m) (stage-mem ((img (memS m)) .fst) (img (memS m) .snd)))
    where
```

<!--en-->
The index `m`{.Agda} of `x`{.Agda} comes from the membership proof by `∈-asFiber`{.Agda}.
<!--zh-->
`x`{.Agda} 的下标 `m`{.Agda} 由成员关系证明经 `∈-asFiber`{.Agda} 得到。
<!--ja-->
`x`{.Agda} の添字 `m`{.Agda} は、帰属の証明から `∈-asFiber`{.Agda} によって得られる。
<!--/-->

```agda
    m : ⟪ a .fst ⟫
    m = ∈-asFiber x∈a .fst
```

<!--en-->
The presented member `memS m`{.Agda} and `x`{.Agda} have the same underlying set. Since constructibility is a proposition, `Σ≡Prop`{.Agda} upgrades this equality of sets to an equality of constructible sets.
<!--zh-->
呈现中的元素 `memS m`{.Agda} 与 `x`{.Agda} 有相同的[底层]{.gloss}集合。由于可构造性是命题，`Σ≡Prop`{.Agda} 把集合的这个等式提升为可构造集合之间的等式。
<!--ja-->
提示の要素 `memS m`{.Agda} と `x`{.Agda} は同じ基礎集合をもつ。構成可能性は命題なので、`Σ≡Prop`{.Agda} が集合のこの等式を構成可能集合の等式に引き上げる。
<!--/-->

```agda
    q : memS m .fst ≡ x
    q = Σ≡Prop (λ z → (isL z) .snd) (∈-asFiber x∈a .snd)
```

<!--en-->
Transporting the proof of `R x y`{.Agda} along the inverse of `q`{.Agda} gives `R (memS m .fst) y`{.Agda}, and `img-uniq`{.Agda} identifies `y`{.Agda} with the centre `img (memS m)`{.Agda}.
<!--zh-->
沿 `q`{.Agda} 的逆传输 `R x y`{.Agda} 的证明，得到 `R (memS m .fst) y`{.Agda}，再由 `img-uniq`{.Agda} 把 `y`{.Agda} 与中心 `img (memS m)`{.Agda} 等同。
<!--ja-->
`R x y`{.Agda} の証明を `q`{.Agda} の逆に沿って輸送すると `R (memS m .fst) y`{.Agda} が得られ、`img-uniq`{.Agda} が `y`{.Agda} を中心 `img (memS m)`{.Agda} と同一視する。
<!--/-->

```agda
    image≡y : img (memS m) ≡ y
    image≡y = img-uniq (memS m) y (subst (λ z → ⟨ R z y ⟩♯) (sym q) h)
```

</div>
</details>

<!--en-->
## Separation at a fixed stage

Fix an ordinal `σ`{.Agda}. A subset of the stage `Lset σ`{.Agda} that is defined by a formula is a constructible set, and we show that a bounded formula defines exactly the subset it should. The stage is a set, so the operator of definable subsets applies to it, and a definable subset of `Lset σ`{.Agda} lies in the next stage. Its defining formulas take their constants from a presentation of the stage, whereas the formula to be separated takes constants from the constructible universe. The bridge between the two is relabelling of constants, which a certificate that the constants lie below `σ`{.Agda} makes possible, followed by the absoluteness of bounded formulas.

**Definition** (`ConstBelow`{.Agda}) A constant `c`{.Agda} of the constructible universe lies below a stage index `σ`{.Agda} when its underlying set belongs to the stage `Lset σ`{.Agda}. The certificate `BoundedFo (ConstBelow σ) φ`{.Agda} asserts this for every constant occurrence of `φ`{.Agda}, and nothing about its free variables or its quantified witnesses.
<!--zh-->
## 在固定[层]{.term-ref #stage}上分离

固定一个序数 `σ`{.Agda}。由公式定义的[层]{.term-ref #stage} `Lset σ`{.Agda} 的子集是可构造集合，我们要证明，有界公式所定义的恰是它应当定义的子集。[层]{.term-ref #stage}是集合，所以可定义子集算子可以作用于它，而 `Lset σ`{.Agda} 的可定义子集落在下一[层]{.term-ref #stage}中。定义这些子集的公式从[层]{.term-ref #stage}的一个呈现中取常元，而待分离的公式从可构造宇宙中取常元。联结两者的是常元改名，常元落在 `σ`{.Agda} 之下的证书使它成为可能，随后是有界公式的绝对性。

**定义** (`ConstBelow`{.Agda}) 可构造宇宙的常元 `c`{.Agda} 在层索引 `σ`{.Agda} 之下，是指它的[底层]{.gloss}集合属于[层]{.term-ref #stage} `Lset σ`{.Agda}。证书 `BoundedFo (ConstBelow σ) φ`{.Agda} 对 `φ`{.Agda} 的每次常元出现断言这一点，而不涉及它的自由变元或被量化的见证。
<!--ja-->
## 固定した段階での分出

順序数 `σ`{.Agda} を固定する。段階 `Lset σ`{.Agda} の部分集合で論理式によって定義されるものは構成可能集合であり、有界な論理式が本来あるべき部分集合をちょうど定義することを示す。段階は集合なので定義可能部分集合の演算子が適用でき、`Lset σ`{.Agda} の定義可能部分集合は次の段階に属する。それらを定義する論理式は定数を段階の提示から取るが、分出したい論理式は定数を構成可能宇宙から取る。両者の橋渡しをするのは定数の改名であり、定数が `σ`{.Agda} の下にあるという証明書がそれを可能にする。その後で有界な論理式の絶対性を使う。

**定義** (`ConstBelow`{.Agda}) 構成可能宇宙の定数 `c`{.Agda} が段階の添字 `σ`{.Agda} の下にあるとは、その基礎集合が段階 `Lset σ`{.Agda} に属することである。証明書 `BoundedFo (ConstBelow σ) φ`{.Agda} は、`φ`{.Agda} のすべての定数の出現についてこれを主張し、自由変数や量化された証人については何も述べない。
<!--/-->

```agda
ConstBelow : V♯ → S → Type (ℓ-suc ℓ)
ConstBelow σ c = c .fst ∈ᵗ Lset σ
```

<!--en-->
The module `AtStage`{.Agda} carries out the construction for a fixed ordinal.
<!--zh-->
模块 `AtStage`{.Agda} 对固定的序数完成这一构造。
<!--ja-->
モジュール `AtStage`{.Agda} は固定した順序数についてこの構成を行う。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module AtStage (σ : V♯) (oσ : IsOrd σ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module `DefC`{.Agda} instantiates the operator of definable subsets at the set `Lset σ`{.Agda}. It provides the class `DefC.M`{.Agda} of members of the stage, formulas whose constants index the presentation of the stage, and `DefC.defSet`{.Agda}, which assigns to each such formula the subset it defines.
<!--zh-->
模块 `DefC`{.Agda} 在集合 `Lset σ`{.Agda} 处实例化可定义子集算子。它提供[层]{.term-ref #stage}的元素类 `DefC.M`{.Agda}、以[层]{.term-ref #stage}的呈现的下标为常元的公式，以及 `DefC.defSet`{.Agda}，后者给每条这样的公式指派它所定义的子集。
<!--ja-->
モジュール `DefC`{.Agda} は、可定義部分集合の演算子を集合 `Lset σ`{.Agda} で実例化する。これは段階の要素のクラス `DefC.M`{.Agda}、段階の提示の添字を定数とする論理式、そしてそのような論理式ごとにそれが定義する部分集合を与える `DefC.defSet`{.Agda} を提供する。
<!--/-->

```agda
  module DefC = DefOf (Lset σ)
```

<!--en-->
The class of members of `Lset σ`{.Agda} is transitive, because stages are transitive by `Lset-trans`{.Agda}. This is the hypothesis that absoluteness requires.
<!--zh-->
`Lset σ`{.Agda} 的元素类是传递的，因为由 `Lset-trans`{.Agda} 知[层]{.term-ref #stage}是传递的。这正是绝对性所要求的前提。
<!--ja-->
`Lset σ`{.Agda} の要素のクラスは、`Lset-trans`{.Agda} により段階が推移的なので、推移的である。これは絶対性が要求する仮定である。
<!--/-->

```agda
  Atrans : Transitive DefC.M
  Atrans = Lset-trans σ
```

<!--en-->
Given transitivity, the refinement `RefC`{.Agda} of `DefC`{.Agda} shows that membership in a subset defined by a bounded formula is the ambient satisfaction of that formula. We write `⊨σ`{.Agda} for this ambient satisfaction of formulas whose constants are members of the stage.
<!--zh-->
有了传递性，`DefC`{.Agda} 的精化 `RefC`{.Agda} 说明：属于由有界公式定义的子集，就是该公式的外围满足。我们把这种常元是[层]{.term-ref #stage}的元素的公式的外围满足写作 `⊨σ`{.Agda}。
<!--ja-->
推移性があれば、`DefC`{.Agda} の精密化 `RefC`{.Agda} は、有界な論理式が定義する部分集合への所属がその論理式の周囲の充足にほかならないことを示す。定数が段階の要素である論理式のこの周囲の充足を `⊨σ`{.Agda} と書く。
<!--/-->

```agda
  module RefC = DefC.Refine Atrans
  open RefC.Abs using () renaming ( _⊨ᵛ_ to _⊨σ_ )
```

<!--en-->
A formula to be separated names its constants by elements of the constructible universe, but `DefC`{.Agda} expects indices of the presentation of the stage. The module `RL`{.Agda} relabels the constants that lie below `σ`{.Agda}. The partial map sends such a constant, with its proof of membership, to the index that `∈-asFiber`{.Agda} extracts, and the path that `∈-asFiber`{.Agda} also returns says that this index presents the same set. These are the two maps into `V♯`{.Agda}, the first projection and the presentation map, and the path is the commuting triangle that relabelling requires.
<!--zh-->
待分离的公式用可构造宇宙的元素命名它的常元，而 `DefC`{.Agda} 期望的是[层]{.term-ref #stage}的呈现的下标。模块 `RL`{.Agda} 对落在 `σ`{.Agda} 之下的常元改名。部分映射把这样的常元连同其属于该[层]{.term-ref #stage}的证明，送到 `∈-asFiber`{.Agda} 取出的下标；`∈-asFiber`{.Agda} 同时返回的路径说明这个下标呈现的是同一个集合。两个映射是指向 `V♯`{.Agda} 的第一投影与呈现映射，而这条路径就是改名所要求的交换三角。
<!--ja-->
分出したい論理式は定数を構成可能宇宙の要素で名指すが、`DefC`{.Agda} が期待するのは段階の提示の添字である。モジュール `RL`{.Agda} は `σ`{.Agda} の下にある定数を改名する。部分写像は、そのような定数を、所属の証明とともに、`∈-asFiber`{.Agda} が取り出す添字に送る。`∈-asFiber`{.Agda} が同時に返すパスは、この添字が同じ集合を提示することを述べる。二つの写像は `V♯`{.Agda} への第一射影と提示の写像であり、このパスが改名の要求する可換な三角形である。
<!--/-->

```agda
  module RL = Relabel {K = S} {K' = ⟪ Lset σ ⟫} {W = V♯}
                (λ p → p .fst) ⟪ Lset σ ⟫↪ (ConstBelow σ)
                (λ c p → ∈-asFiber p .fst)
                (λ c p → ∈-asFiber p .snd)
```

<!--en-->
**Lemma** (`satBridge`{.Agda}) Let `φ`{.Agda} be a bounded formula whose constants lie below `σ`{.Agda}, and let `m`{.Agda} index a member of the stage whose constructibility is witnessed by `xL`{.Agda}. The ambient satisfaction of the relabelled formula at the presented member has the same truth value as the satisfaction of `φ`{.Agda} in the constructible universe at the member packaged with `xL`{.Agda}.
<!--zh-->
**引理** (`satBridge`{.Agda}) 设 `φ`{.Agda} 是常元都在 `σ`{.Agda} 之下的有界公式，`m`{.Agda} 是[层]{.term-ref #stage}的一个元素的下标，`xL`{.Agda} 证明该元素是可构造的。改名后的公式在该呈现元素处的外围满足，与 `φ`{.Agda} 在可构造宇宙中、在连同 `xL`{.Agda} 打包的元素处的满足，具有相同的真值。
<!--ja-->
**補題** (`satBridge`{.Agda}) `φ`{.Agda} を、定数がすべて `σ`{.Agda} の下にある有界な論理式とし、`m`{.Agda} を、構成可能であることが `xL`{.Agda} で保証される段階の要素の添字とする。改名した論理式の提示された要素での周囲の充足は、`xL`{.Agda} とともに包んだ要素での構成可能宇宙における `φ`{.Agda} の充足と同じ真理値をもつ。
<!--/-->

```agda
  satBridge : (φ : Formula S 1) (h : BoundedFo (ConstBelow σ) φ) (dφ : Δ₀ φ)
              (m : ⟪ Lset σ ⟫) (xL : ⟨ isL (⟪ Lset σ ⟫↪ m) ⟩)
            → ((⟪ Lset σ ⟫↪ m ∷ []) ⊨σ (mapFo DefC.ι (RL.relabelFo φ h)))
              ≡ (((⟪ Lset σ ⟫↪ m , xL) ∷ []) ⊨̃ φ)
```

<!--en-->
**Proof** The two sides are connected by five equalities, composed in order. The first two use `⊨-map`{.Agda} to read the constants of the relabelled formula as the sets they present, first through `DefC.ι`{.Agda} and the first projection, then through the presentation map.
<!--zh-->
**证明** 两边由五个等式依次复合相连。前两个用 `⊨-map`{.Agda} 把改名后公式的常元读作它们所呈现的集合，先是经 `DefC.ι`{.Agda} 与第一投影，再是经呈现映射。
<!--ja-->
**証明** 両辺は五つの等式を順に合成して結ばれる。最初の二つは `⊨-map`{.Agda} により、改名した論理式の定数を、それが提示する集合として読む。まず `DefC.ι`{.Agda} と第一射影を通し、次に提示の写像を通す。
<!--/-->

```agda
  satBridge φ h dφ m xL =
      ⊨-map 𝒮̃ᵥ (sheafTruth _) DefC.ι (λ p → p .fst) (RL.relabelFo φ h) (⟪ Lset σ ⟫↪ m ∷ [])
    ∙ sym (⊨-map 𝒮̃ᵥ (sheafTruth _) ⟪ Lset σ ⟫↪ id (RL.relabelFo φ h) (⟪ Lset σ ⟫↪ m ∷ []))
```

<!--en-->
The third replaces the relabelled formula by the formula whose constants are first projections, by `RL.relabelFo-correct`{.Agda}. The fourth is `⊨-map`{.Agda} again, now for the original formula, whose constants and environment are read through the first projection. The last is the absoluteness `abs₀`{.Agda} of the bounded formula, which identifies this ambient satisfaction with the satisfaction inside the constructible universe.
<!--zh-->
第三个由 `RL.relabelFo-correct`{.Agda}，把改名后的公式换成常元为第一投影的公式。第四个仍是 `⊨-map`{.Agda}，这次针对原公式，它的常元与环境都经第一投影读取。最后一个是有界公式的绝对性 `abs₀`{.Agda}，它把这个外围满足与可构造宇宙内部的满足等同起来。
<!--ja-->
三つ目は `RL.relabelFo-correct`{.Agda} により、改名した論理式を、定数が第一射影である論理式に取り替える。四つ目は再び `⊨-map`{.Agda} であり、今度は元の論理式について、その定数と環境を第一射影を通して読む。最後は有界な論理式の絶対性 `abs₀`{.Agda} で、この周囲の充足を構成可能宇宙の内部の充足と同一視する。
<!--/-->

```agda
    ∙ cong (λ ψ → (⟪ Lset σ ⟫↪ m ∷ []) ⊨v ψ) (RL.relabelFo-correct φ h)
    ∙ ⊨-map 𝒮̃ᵥ (sheafTruth _) (λ p → p .fst) id φ (⟪ Lset σ ⟫↪ m ∷ [])
    ∙ sym (abs₀ dφ ((⟪ Lset σ ⟫↪ m , xL) ∷ []))
```

<!--en-->
**Lemma** (`carveSat`{.Agda}) With the same data, the presented member belongs to the subset of the stage defined by the relabelled formula exactly when `φ`{.Agda} is satisfied in the constructible universe at the packaged member.
<!--zh-->
**引理** (`carveSat`{.Agda}) 在同样的数据下，该呈现元素属于由改名后公式所定义的[层]{.term-ref #stage}的子集，当且仅当 `φ`{.Agda} 在可构造宇宙中于打包后的元素处被满足。
<!--ja-->
**補題** (`carveSat`{.Agda}) 同じデータのもとで、提示された要素が、改名した論理式の定義する段階の部分集合に属することは、`φ`{.Agda} が構成可能宇宙において包んだ要素で充足されることと同値である。
<!--/-->

```agda
  carveSat : (φ : Formula S 1) (h : BoundedFo (ConstBelow σ) φ) (dφ : Δ₀ φ)
             (m : ⟪ Lset σ ⟫) (xL : ⟨ isL (⟪ Lset σ ⟫↪ m) ⟩)
           → (⟪ Lset σ ⟫↪ m ∈ DefC.defSet (RL.relabelFo φ h))
             ≡ (((⟪ Lset σ ⟫↪ m , xL) ∷ []) ⊨̃ φ)
```

<!--en-->
**Proof** The relabelled formula is bounded by `RL.Δ₀-relabelFo`{.Agda}, so `RefC.abs-defSet`{.Agda} identifies membership in the defined subset with the ambient satisfaction of the formula with its constants mapped into the stage. By `satBridge`{.Agda} this equals the satisfaction of `φ`{.Agda} in the constructible universe.
<!--zh-->
**证明** 由 `RL.Δ₀-relabelFo`{.Agda}，改名后的公式是有界的，于是 `RefC.abs-defSet`{.Agda} 把属于所定义的子集与「常元映入[层]{.term-ref #stage}之后的公式的外围满足」等同起来。再由 `satBridge`{.Agda}，它等于 `φ`{.Agda} 在可构造宇宙中的满足。
<!--ja-->
**証明** `RL.Δ₀-relabelFo`{.Agda} により改名した論理式は有界なので、`RefC.abs-defSet`{.Agda} は、定義された部分集合への所属を、定数を段階へ写した論理式の周囲の充足と同一視する。`satBridge`{.Agda} により、これは構成可能宇宙における `φ`{.Agda} の充足に等しい。
<!--/-->

```agda
  carveSat φ h dφ m xL =
    RefC.abs-defSet (RL.relabelFo φ h) (RL.Δ₀-relabelFo h dφ) m ∙ satBridge φ h dφ m xL
```

<!--en-->
The subset of the stage defined by a formula `ψ`{.Agda} over the presentation is named `carve ψ`{.Agda}.
<!--zh-->
由[层]{.term-ref #stage}的呈现上的公式 `ψ`{.Agda} 所定义的[层]{.term-ref #stage}的子集，命名为 `carve ψ`{.Agda}。
<!--ja-->
段階の提示の上の論理式 `ψ`{.Agda} が定義する段階の部分集合に、`carve ψ`{.Agda} という名を付ける。
<!--/-->

```agda
  opaque
    carve : Formula ⟪ Lset σ ⟫ 1 → V♯
    carve ψ = DefC.defSet ψ
```

<!--en-->
**Lemma** (`carve∈𝒟ₒ`{.Agda}) The carved subset is a definable subset of the stage, because the formula `ψ`{.Agda} itself witnesses it. Constructibility of `carve ψ`{.Agda} will follow from this membership.
<!--zh-->
**引理** (`carve∈𝒟ₒ`{.Agda}) 被截取的子集是[层]{.term-ref #stage}的可定义子集，因为公式 `ψ`{.Agda} 本身就见证了这一点。`carve ψ`{.Agda} 的可构造性将由这个成员关系推出。
<!--ja-->
**補題** (`carve∈𝒟ₒ`{.Agda}) 截り出した部分集合は段階の定義可能部分集合である。論理式 `ψ`{.Agda} 自身がそれを保証するからである。`carve ψ`{.Agda} の構成可能性はこの帰属から従う。
<!--/-->

```agda
  opaque
    unfolding carve
    carve∈𝒟ₒ : (ψ : Formula ⟪ Lset σ ⟫ 1) → carve ψ ∈ᵗ 𝒟ₒ (Lset σ)
    carve∈𝒟ₒ ψ = 𝒟ₒ-intro (Lset σ) (DefC.defSet ψ) ∣ ψ , refl ∣♯
```

<!--en-->
**Lemma** (`carve⊆`{.Agda}) Every member of a carved subset is a member of the stage.
<!--zh-->
**引理** (`carve⊆`{.Agda}) 被截取的子集的每个元素都属于该[层]{.term-ref #stage}。
<!--ja-->
**補題** (`carve⊆`{.Agda}) 截り出した部分集合のすべての要素は段階に属する。
<!--/-->

```agda
    carve⊆ : (ψ : Formula ⟪ Lset σ ⟫ 1) (y : V♯) → y ∈ᵗ carve ψ → y ∈ᵗ Lset σ
    carve⊆ ψ y mem = DefC.defSet⊆A ψ y mem
```

<!--en-->
**Lemma** (`imageOut`{.Agda}) If the presented member belongs to the carved subset, then `φ`{.Agda} is satisfied in the constructible universe at the packaged member. Transporting along the equality `carveSat`{.Agda} is the whole proof.
<!--zh-->
**引理** (`imageOut`{.Agda}) 若该呈现元素属于被截取的子集，则 `φ`{.Agda} 在可构造宇宙中于打包后的元素处被满足。沿等式 `carveSat`{.Agda} 传输就是整个证明。
<!--ja-->
**補題** (`imageOut`{.Agda}) 提示された要素が截り出した部分集合に属するなら、`φ`{.Agda} は構成可能宇宙において包んだ要素で充足される。等式 `carveSat`{.Agda} に沿って輸送することが証明のすべてである。
<!--/-->

```agda
    imageOut : (φ : Formula S 1) (h : BoundedFo (ConstBelow σ) φ) (dφ : Δ₀ φ)
               (m : ⟪ Lset σ ⟫) (xL : ⟨ isL (⟪ Lset σ ⟫↪ m) ⟩)
             → ⟪ Lset σ ⟫↪ m ∈ᵗ carve (RL.relabelFo φ h)
             → ⟨ ((⟪ Lset σ ⟫↪ m , xL) ∷ []) ⊨̃ φ ⟩♯
    imageOut φ h dφ m xL mem = subst ⟨_⟩♯ (carveSat φ h dφ m xL) mem
```

<!--en-->
**Lemma** (`imageIn`{.Agda}) Conversely, if `φ`{.Agda} is satisfied at the packaged member, the presented member belongs to the carved subset, by transport along the inverse of `carveSat`{.Agda}.
<!--zh-->
**引理** (`imageIn`{.Agda}) 反过来，若 `φ`{.Agda} 在打包后的元素处被满足，则该呈现元素属于被截取的子集，这由沿 `carveSat`{.Agda} 的逆传输得到。
<!--ja-->
**補題** (`imageIn`{.Agda}) 逆に、`φ`{.Agda} が包んだ要素で充足されるなら、提示された要素は截り出した部分集合に属する。これは `carveSat`{.Agda} の逆に沿った輸送による。
<!--/-->

```agda
    imageIn : (φ : Formula S 1) (h : BoundedFo (ConstBelow σ) φ) (dφ : Δ₀ φ)
              (m : ⟪ Lset σ ⟫) (xL : ⟨ isL (⟪ Lset σ ⟫↪ m) ⟩)
            → ⟨ ((⟪ Lset σ ⟫↪ m , xL) ∷ []) ⊨̃ φ ⟩♯
            → ⟪ Lset σ ⟫↪ m ∈ᵗ carve (RL.relabelFo φ h)
    imageIn φ h dφ m xL sat = subst ⟨_⟩♯ (sym (carveSat φ h dφ m xL)) sat
```

<!--en-->
**Lemma** (`⊨-transport`{.Agda}) Satisfaction in the constructible universe depends only on the underlying set of an element: if two elements have the same underlying set, satisfaction of `φ`{.Agda} at one gives satisfaction at the other. Constructibility is a proposition, so `Σ≡Prop`{.Agda} lifts the equality of underlying sets to an equality of elements, and satisfaction is transported along it.
<!--zh-->
**引理** (`⊨-transport`{.Agda}) 可构造宇宙中的满足只依赖元素的[底层]{.gloss}集合：若两个元素有相同的[底层]{.gloss}集合，则 `φ`{.Agda} 在其中一个处被满足，就在另一个处被满足。可构造性是命题，所以 `Σ≡Prop`{.Agda} 把[底层]{.gloss}集合的等式提升为元素的等式，满足关系沿它传输。
<!--ja-->
**補題** (`⊨-transport`{.Agda}) 構成可能宇宙における充足は、要素の基礎集合だけに依存する。二つの要素が同じ基礎集合をもつなら、`φ`{.Agda} が一方で充足されることは他方で充足されることを導く。構成可能性は命題なので、`Σ≡Prop`{.Agda} が基礎集合の等式を要素の等式に引き上げ、充足がそれに沿って輸送される。
<!--/-->

```agda
  opaque
    ⊨-transport : (φ : Formula S 1) (dφ : Δ₀ φ) (u v : S) → u .fst ≡ v .fst
                → ⟨ (u ∷ []) ⊨̃ φ ⟩♯ → ⟨ (v ∷ []) ⊨̃ φ ⟩♯
    ⊨-transport φ dφ u v p =
      subst (λ z → ⟨ (z ∷ []) ⊨̃ φ ⟩♯) (Σ≡Prop (λ x → (isL x) .snd) p)
```

<!--en-->
Because `σ`{.Agda} is an ordinal, every member of the stage is constructible, by `Lset→isL`{.Agda}.
<!--zh-->
[层]{.term-ref #stage}的每个元素都是可构造的，因为 `σ`{.Agda} 是序数，这由 `Lset→isL`{.Agda} 给出。
<!--ja-->
`σ`{.Agda} は順序数なので、`Lset→isL`{.Agda} により、段階のすべての要素は構成可能である。
<!--/-->

```agda
  private
    memberIsL : (m : ⟪ Lset σ ⟫) → ⟨ isL (⟪ Lset σ ⟫↪ m) ⟩
    memberIsL m = Lset→isL σ oσ (⟪ Lset σ ⟫↪ m) (member (Lset σ) m)
```

<!--en-->
**Lemma** (`carveAt`{.Agda}) Let `χ`{.Agda} be a bounded formula with one free variable whose constants lie below `σ`{.Agda}, and suppose that every element satisfying `χ`{.Agda} lies in the stage; we call this hypothesis the cover, written `cover`{.Agda} in the code. Then there is exactly one constructible set whose members are the elements satisfying `χ`{.Agda}.
<!--zh-->
**引理** (`carveAt`{.Agda}) 设 `χ`{.Agda} 是带一个自由变元、常元都在 `σ`{.Agda} 之下的有界公式，并设每个满足 `χ`{.Agda} 的元素都属于该[层]{.term-ref #stage}，这一假设在代码中记作 `cover`{.Agda}，称为覆盖。那么恰有一个可构造集合，其元素是满足 `χ`{.Agda} 的元素。
<!--ja-->
**補題** (`carveAt`{.Agda}) `χ`{.Agda} を、自由変数を一つもち定数がすべて `σ`{.Agda} の下にある有界な論理式とし、`χ`{.Agda} を満たすすべての要素が段階に属すると仮定する。この仮定を被覆と呼び、コードでは `cover`{.Agda} と書く。このとき、`χ`{.Agda} を満たす要素をちょうど要素とする構成可能集合がただ一つ存在する。
<!--/-->

```agda
  carveAt : (χ : Formula S 1) (hχ : BoundedFo (ConstBelow σ) χ) (dχ : Δ₀ χ)
            (cover : (z : S) → ⟨ (z ∷ []) ⊨̃ χ ⟩♯ → z .fst ∈ᵗ Lset σ)
          → isContr (SetOf (λ z → (z ∷ []) ⊨̃ χ))
```

<!--en-->
**Proof** By `uniqueL`{.Agda}, it suffices to give one constructible set `replElt`{.Agda} whose members are exactly the satisfying elements, together with the specification `spec`{.Agda} of its members. We take the carved subset of the relabelled formula.
<!--zh-->
**证明** 由 `uniqueL`{.Agda}，只需给出一个可构造集合 `replElt`{.Agda}，其元素恰是满足该公式的元素，并给出对其元素的规格 `spec`{.Agda}。我们取改名后公式的被截取子集。
<!--ja-->
**証明** `uniqueL`{.Agda} により、満たす要素をちょうど要素とする構成可能集合 `replElt`{.Agda} を一つ、その要素の仕様 `spec`{.Agda} とともに与えれば十分である。改名した論理式の截り出した部分集合を取る。
<!--/-->

```agda
  carveAt χ hχ dχ cover = uniqueL (λ z → (z ∷ []) ⊨̃ χ) (replElt , spec)
    where
```

<!--en-->
The underlying set of `replElt`{.Agda} is the carved subset. It is a definable subset of the stage by `carve∈𝒟ₒ`{.Agda}, and therefore constructible by `𝒟ₒ→isL`{.Agda}.
<!--zh-->
`replElt`{.Agda} 的[底层]{.gloss}集合是被截取的子集。由 `carve∈𝒟ₒ`{.Agda} 它是[层]{.term-ref #stage}的可定义子集，因而由 `𝒟ₒ→isL`{.Agda} 是可构造的。
<!--ja-->
`replElt`{.Agda} の基礎集合は截り出した部分集合である。`carve∈𝒟ₒ`{.Agda} によりそれは段階の定義可能部分集合であり、したがって `𝒟ₒ→isL`{.Agda} により構成可能である。
<!--/-->

```agda
    replElt : S
    replElt = carve (RL.relabelFo χ hχ)
            , 𝒟ₒ→isL σ oσ (carve (RL.relabelFo χ hχ)) (carve∈𝒟ₒ (RL.relabelFo χ hχ))
```

<!--en-->
The specification says that, for every element `z`{.Agda}, membership of `z`{.Agda} in `replElt`{.Agda} and satisfaction of `χ`{.Agda} at `z`{.Agda} are the same truth value. By `Ω♯⁺≡`{.Agda} this is a pair of implications, `fwd`{.Agda} and `bwd`{.Agda}.
<!--zh-->
规格说，对每个元素 `z`{.Agda}，`z`{.Agda} 属于 `replElt`{.Agda} 与 `χ`{.Agda} 在 `z`{.Agda} 处被满足是同一个真值。由 `Ω♯⁺≡`{.Agda}，这是一对蕴涵 `fwd`{.Agda} 与 `bwd`{.Agda}。
<!--ja-->
仕様は、すべての要素 `z`{.Agda} について、`z`{.Agda} が `replElt`{.Agda} に属することと `χ`{.Agda} が `z`{.Agda} で充足されることが同じ真理値だと述べる。`Ω♯⁺≡`{.Agda} により、これは含意の対 `fwd`{.Agda} と `bwd`{.Agda} である。
<!--/-->

```agda
    spec : (z : S) → (z ∈ˢ replElt) ≡ ((z ∷ []) ⊨̃ χ)
    spec z = Ω♯⁺≡ fwd bwd
      where
```

<!--en-->
For `fwd`{.Agda}, suppose `z`{.Agda} belongs to `replElt`{.Agda}. The carved subset lies in the stage, so `z`{.Agda} lies in `Lset σ`{.Agda}, and its presentation gives an index `m`{.Agda}. The membership moves to the presented member, `imageOut`{.Agda} gives the satisfaction there, and `⊨-transport`{.Agda} carries it back to `z`{.Agda} along the equality of underlying sets. The cover is not needed in this direction.
<!--zh-->
对 `fwd`{.Agda}，设 `z`{.Agda} 属于 `replElt`{.Agda}。被截取的子集含于该[层]{.term-ref #stage}，所以 `z`{.Agda} 属于 `Lset σ`{.Agda}，它的呈现给出下标 `m`{.Agda}。成员关系移到呈现元素上，`imageOut`{.Agda} 在那里给出满足，`⊨-transport`{.Agda} 再沿[底层]{.gloss}集合的等式把它带回 `z`{.Agda}。这个方向不需要覆盖。
<!--ja-->
`fwd`{.Agda} では、`z`{.Agda} が `replElt`{.Agda} に属するとする。截り出した部分集合は段階に含まれるので、`z`{.Agda} は `Lset σ`{.Agda} に属し、その提示が添字 `m`{.Agda} を与える。帰属は提示された要素に移り、`imageOut`{.Agda} がそこでの充足を与え、`⊨-transport`{.Agda} が基礎集合の等式に沿ってそれを `z`{.Agda} に戻す。この方向では被覆は要らない。
<!--/-->

```agda
      fwd : ⟨ z ∈ˢ replElt ⟩♯ → ⟨ (z ∷ []) ⊨̃ χ ⟩♯
      fwd z∈ = ⊨-transport χ dχ (⟪ Lset σ ⟫↪ m , memberIsL m) z q
                 (imageOut χ hχ dχ m (memberIsL m) m∈)
        where
```

<!--en-->
The carved subset is contained in the stage, by `carve⊆`{.Agda}.
<!--zh-->
被截取的子集含于该[层]{.term-ref #stage}，这是 `carve⊆`{.Agda}。
<!--ja-->
截り出した部分集合は、`carve⊆`{.Agda} により段階に含まれる。
<!--/-->

```agda
        fz∈Lσ : z .fst ∈ᵗ Lset σ
        fz∈Lσ = carve⊆ (RL.relabelFo χ hχ) (z .fst) z∈
```

<!--en-->
The index `m`{.Agda} and the path `q`{.Agda} from the presented set to `z .fst`{.Agda} are the two components of the membership fibre, so no choice is made.
<!--zh-->
下标 `m`{.Agda} 与从呈现集合到 `z .fst`{.Agda} 的路径 `q`{.Agda} 是成员关系纤维的两个分量，所以并未作选择。
<!--ja-->
添字 `m`{.Agda} と、提示された集合から `z .fst`{.Agda} へのパス `q`{.Agda} は、帰属のファイバーの二つの成分であり、選択は行われていない。
<!--/-->

```agda
        m : ⟪ Lset σ ⟫
        m = ∈-asFiber fz∈Lσ .fst
        q : ⟪ Lset σ ⟫↪ m ≡ z .fst
        q = ∈-asFiber fz∈Lσ .snd
```

<!--en-->
Transporting the membership of `z`{.Agda} along the inverse of `q`{.Agda} puts the presented member in the carved subset.
<!--zh-->
沿 `q`{.Agda} 的逆传输 `z`{.Agda} 的成员关系，就把呈现元素放入被截取的子集。
<!--ja-->
`z`{.Agda} の帰属を `q`{.Agda} の逆に沿って輸送すると、提示された要素が截り出した部分集合に入る。
<!--/-->

```agda
        m∈ : ⟪ Lset σ ⟫↪ m ∈ᵗ carve (RL.relabelFo χ hχ)
        m∈ = subst (_∈ᵗ carve (RL.relabelFo χ hχ)) (sym q) z∈
```

<!--en-->
For `bwd`{.Agda}, suppose `z`{.Agda} satisfies `χ`{.Agda}. The cover places `z`{.Agda} in the stage, the presentation gives an index and a path, and the satisfaction moves to the presented member. Then `imageIn`{.Agda} puts that member in the carved subset, and a transport along the path returns the membership to `z`{.Agda}.
<!--zh-->
对 `bwd`{.Agda}，设 `z`{.Agda} 满足 `χ`{.Agda}。覆盖把 `z`{.Agda} 放入该[层]{.term-ref #stage}，呈现给出下标与路径，满足关系移到呈现元素上。然后 `imageIn`{.Agda} 把该元素放入被截取的子集，沿路径传输再把成员关系送回 `z`{.Agda}。
<!--ja-->
`bwd`{.Agda} では、`z`{.Agda} が `χ`{.Agda} を満たすとする。被覆が `z`{.Agda} を段階に入れ、提示が添字とパスを与え、充足が提示された要素に移る。次に `imageIn`{.Agda} がその要素を截り出した部分集合に入れ、パスに沿った輸送が帰属を `z`{.Agda} に戻す。
<!--/-->

```agda
      bwd : ⟨ (z ∷ []) ⊨̃ χ ⟩♯ → ⟨ z ∈ˢ replElt ⟩♯
      bwd qz = subst (_∈ᵗ carve (RL.relabelFo χ hχ)) q m∈
        where
```

<!--en-->
This is the one place where the cover is used: it puts `z .fst`{.Agda} in the stage.
<!--zh-->
这是唯一用到覆盖的地方：它把 `z .fst`{.Agda} 放入该[层]{.term-ref #stage}。
<!--ja-->
ここが被覆を使う唯一の箇所であり、被覆が `z .fst`{.Agda} を段階に入れる。
<!--/-->

```agda
        fz∈Lσ : z .fst ∈ᵗ Lset σ
        fz∈Lσ = cover z qz
```

<!--en-->
As before, the index `m`{.Agda} and the path `q`{.Agda} are read off the membership fibre.
<!--zh-->
与前面相同，下标 `m`{.Agda} 与路径 `q`{.Agda} 从成员关系纤维中读出。
<!--ja-->
先ほどと同様に、添字 `m`{.Agda} とパス `q`{.Agda} は帰属のファイバーから読み取られる。
<!--/-->

```agda
        m : ⟪ Lset σ ⟫
        m = ∈-asFiber fz∈Lσ .fst
        q : ⟪ Lset σ ⟫↪ m ≡ z .fst
        q = ∈-asFiber fz∈Lσ .snd
```

<!--en-->
Satisfaction at `z`{.Agda} moves to the packaged presented member by `⊨-transport`{.Agda}, along the inverse of `q`{.Agda}.
<!--zh-->
`⊨-transport`{.Agda} 沿 `q`{.Agda} 的逆，把 `z`{.Agda} 处的满足移到打包后的呈现元素上。
<!--ja-->
`z`{.Agda} での充足は、`⊨-transport`{.Agda} により `q`{.Agda} の逆に沿って、包んだ提示された要素に移る。
<!--/-->

```agda
        satz : ⟨ ((⟪ Lset σ ⟫↪ m , memberIsL m) ∷ []) ⊨̃ χ ⟩♯
        satz = ⊨-transport χ dχ z (⟪ Lset σ ⟫↪ m , memberIsL m) (sym q) qz
```

<!--en-->
By `imageIn`{.Agda}, the presented member belongs to the carved subset.
<!--zh-->
由 `imageIn`{.Agda}，该呈现元素属于被截取的子集。
<!--ja-->
`imageIn`{.Agda} により、提示された要素は截り出した部分集合に属する。
<!--/-->

```agda
        m∈ : ⟪ Lset σ ⟫↪ m ∈ᵗ carve (RL.relabelFo χ hχ)
        m∈ = imageIn χ hχ dχ m (memberIsL m) satz
```

<!--en-->
**Lemma** (`separateAt`{.Agda}) Let `a`{.Agda} be a constructible set that lies in the stage, and `φ`{.Agda} a bounded formula with one free variable whose constants lie below `σ`{.Agda}. Then there is exactly one constructible set whose members are the elements of `a`{.Agda} satisfying `φ`{.Agda}.
<!--zh-->
**引理** (`separateAt`{.Agda}) 设 `a`{.Agda} 是属于该[层]{.term-ref #stage}的可构造集合，`φ`{.Agda} 是带一个自由变元、常元都在 `σ`{.Agda} 之下的有界公式。那么恰有一个可构造集合，其元素是 `a`{.Agda} 中满足 `φ`{.Agda} 的元素。
<!--ja-->
**補題** (`separateAt`{.Agda}) `a`{.Agda} を段階に属する構成可能集合とし、`φ`{.Agda} を、自由変数を一つもち定数がすべて `σ`{.Agda} の下にある有界な論理式とする。このとき、`a`{.Agda} の要素のうち `φ`{.Agda} を満たすものをちょうど要素とする構成可能集合がただ一つ存在する。
<!--/-->

```agda
  separateAt : (a : S) (fa∈σ : a .fst ∈ᵗ Lset σ)
               (φ : Formula S 1) (h : BoundedFo (ConstBelow σ) φ) (dφ : Δ₀ φ)
             → isContr (SetOf (λ x → (x ∈ˢ a) ∧ ((x ∷ []) ⊨̃ φ)))
```

<!--en-->
**Proof** Apply `carveAt`{.Agda} to the conjunction of the membership `var zero ∈̇ con a`{.Agda} with `φ`{.Agda}. Its constants are those of `φ`{.Agda} and the constant `a`{.Agda}, which lies below `σ`{.Agda} by `fa∈σ`{.Agda}. The conjunction is bounded because a membership atom is bounded and conjunction preserves boundedness. The cover holds because a member of `a`{.Agda} lies in the stage, which is transitive.
<!--zh-->
**证明** 把 `carveAt`{.Agda} 作用于成员关系 `var zero ∈̇ con a`{.Agda} 与 `φ`{.Agda} 的合取。它的常元是 `φ`{.Agda} 的常元以及常元 `a`{.Agda}，后者由 `fa∈σ`{.Agda} 在 `σ`{.Agda} 之下。这个合取是有界的，因为成员关系原子是有界的，而合取保持有界性。覆盖成立，因为 `a`{.Agda} 的元素属于该[层]{.term-ref #stage}，而[层]{.term-ref #stage}是传递的。
<!--ja-->
**証明** `carveAt`{.Agda} を、帰属 `var zero ∈̇ con a`{.Agda} と `φ`{.Agda} の連言に適用する。その定数は `φ`{.Agda} の定数と定数 `a`{.Agda} であり、`a`{.Agda} は `fa∈σ`{.Agda} により `σ`{.Agda} の下にある。帰属の原子は有界であり、連言は有界性を保つので、この連言は有界である。`a`{.Agda} の要素は段階に属し、段階は推移的なので、被覆が成り立つ。
<!--/-->

```agda
  separateAt a fa∈σ φ h dφ =
    carveAt ((var zero ∈̇ con a) ∧̇ φ) ((tt* , fa∈σ) , h) (δ-∧ δ-∈ dφ)
      (λ z q → Lset-trans σ {x = a .fst} {y = z .fst} (q .fst) fa∈σ)
```

</div>
</details>

<!--en-->
## Finding the stage

The lemma `separateAt`{.Agda} needs a stage `σ`{.Agda} that contains the source set and all constants of the formula. We find it by recursion on the formula. The constants of each part have stage indices, a bound of these indices is an ordinal, and certificates move to a larger index because stages increase. The predicate `ConstBelow σ`{.Agda} takes the stage index as an argument, so certificates for different indices can be compared.
<!--zh-->
## 寻找[层]{.term-ref #stage}

引理 `separateAt`{.Agda} 需要一个[层]{.term-ref #stage} `σ`{.Agda}，它包含源集合以及公式的所有常元。我们对公式递归地找到它。每个部分的常元都有层索引，这些索引的上界是序数，而证书可以移到更大的索引，因为[层]{.term-ref #stage}是递增的。谓词 `ConstBelow σ`{.Agda} 以层索引为参数，所以不同索引上的证书可以相互比较。
<!--ja-->
## 段階を見つける

補題 `separateAt`{.Agda} は、元の集合と論理式のすべての定数を含む段階 `σ`{.Agda} を必要とする。これを論理式についての再帰で見つける。各部分の定数は段階の添字をもち、これらの添字の上界は順序数であり、段階は増大するので証明書はより大きな添字に移せる。述語 `ConstBelow σ`{.Agda} は段階の添字を引数にとるので、異なる添字での証明書を比べられる。
<!--/-->

<!--en-->
**Lemma** (`liftTmTo`{.Agda}) If `σ ∈ᵗ β`{.Agda}, a certificate that the constants of a term lie below `σ`{.Agda} gives one for `β`{.Agda}. Stages increase along membership by `Lset-mono`{.Agda}, so every constant below `σ`{.Agda} is below `β`{.Agda}, and `BoundedTm-mono`{.Agda} transports the certificate along this implication of predicates.
<!--zh-->
**引理** (`liftTmTo`{.Agda}) 若 `σ ∈ᵗ β`{.Agda}，则词项的常元都在 `σ`{.Agda} 之下的证书给出一个关于 `β`{.Agda} 的证书。[层]{.term-ref #stage}沿成员关系递增，这是 `Lset-mono`{.Agda}，所以每个在 `σ`{.Agda} 之下的常元都在 `β`{.Agda} 之下，`BoundedTm-mono`{.Agda} 沿这个谓词间的蕴含传递证书。
<!--ja-->
**補題** (`liftTmTo`{.Agda}) `σ ∈ᵗ β`{.Agda} なら、項の定数がすべて `σ`{.Agda} の下にあるという証明書から、`β`{.Agda} についての証明書が得られる。段階は帰属に沿って増大する (`Lset-mono`{.Agda}) ので、`σ`{.Agda} の下にある定数はすべて `β`{.Agda} の下にあり、`BoundedTm-mono`{.Agda} が述語の間のこの含意に沿って証明書を移す。
<!--/-->

```agda
liftTmTo : {σ β : V♯} → σ ∈ᵗ β → ∀ {n} (t : Term S n)
         → BoundedTm (ConstBelow σ) t → BoundedTm (ConstBelow β) t
liftTmTo {σ} {β} σ∈β t h =
  BoundedTm-mono {P = ConstBelow σ} {Q = ConstBelow β}
    (λ (c : S) h' → Lset-mono {α = β} {β = σ} σ∈β {x = c .fst} h') t h
```

<!--en-->
**Lemma** (`liftFoTo`{.Agda}) The same holds for formulas, by `BoundedFo-mono`{.Agda}.
<!--zh-->
**引理** (`liftFoTo`{.Agda}) 对公式同样成立，由 `BoundedFo-mono`{.Agda} 给出。
<!--ja-->
**補題** (`liftFoTo`{.Agda}) 論理式についても同様であり、`BoundedFo-mono`{.Agda} による。
<!--/-->

```agda
liftFoTo : {σ β : V♯} → σ ∈ᵗ β → ∀ {n} (φ : Formula S n)
         → BoundedFo (ConstBelow σ) φ → BoundedFo (ConstBelow β) φ
liftFoTo {σ} {β} σ∈β φ h =
  BoundedFo-mono {P = ConstBelow σ} {Q = ConstBelow β}
    (λ (c : S) h' → Lset-mono {α = β} {β = σ} σ∈β {x = c .fst} h') φ h
```

<!--en-->
**Construction** (`mkBoundedTm`{.Agda}) Every term has a stage index `σ`{.Agda}, an ordinal, with a certificate that its constants lie below `σ`{.Agda}. A constant is bounded by its own least stage, which is an ordinal by `stage-ord`{.Agda} and contains the constant by `stage-mem`{.Agda}. A variable contains no constant, so the empty set, an ordinal by `∅-ord`{.Agda}, serves with the trivial certificate.
<!--zh-->
**构造** (`mkBoundedTm`{.Agda}) 每个词项都有层索引 `σ`{.Agda}，它是序数，并附有该词项的常元都在 `σ`{.Agda} 之下的证书。常元由它自己的最小[层]{.term-ref #stage}界定，这个[层]{.term-ref #stage}由 `stage-ord`{.Agda} 是序数，并由 `stage-mem`{.Agda} 含有该常元。变元不含常元，所以空集即可，它由 `∅-ord`{.Agda} 是序数，证书是平凡的。
<!--ja-->
**構成** (`mkBoundedTm`{.Agda}) すべての項は、順序数である段階の添字 `σ`{.Agda} と、その定数がすべて `σ`{.Agda} の下にあるという証明書をもつ。定数は自身の最小の段階で上界が与えられる。この段階は `stage-ord`{.Agda} により順序数であり、`stage-mem`{.Agda} によりその定数を含む。変数は定数を含まないので、`∅-ord`{.Agda} により順序数である空集合で足り、証明書は自明である。
<!--/-->

```agda
mkBoundedTm : ∀ {n} (t : Term S n) → Σ[ σ ∶ V♯ ] (IsOrd σ × BoundedTm (ConstBelow σ) t)
mkBoundedTm (con c) = stage (c .fst) (c .snd)
                    , (stage-ord (c .fst) (c .snd) , stage-mem (c .fst) (c .snd))
mkBoundedTm (var i) = ∅ , (∅-ord , _)
```

<!--en-->
Two such results merge into one. The operation `mkBounded`{.Agda} is stated for any two kinds of certificate that can be lifted to a larger stage index, so it serves for two terms, two formulas, or a term and a formula.
<!--zh-->
两个这样的结果可以合并为一个。操作 `mkBounded`{.Agda} 对任意两种可以提升到更大层索引的证书陈述，所以它适用于两个词项、两条公式，或一个词项与一条公式。
<!--ja-->
このような二つの結果は一つに併合できる。操作 `mkBounded`{.Agda} は、より大きな段階の添字へ引き上げられる任意の二種類の証明書について述べられているので、二つの項、二つの論理式、または項と論理式に使える。
<!--/-->

```agda
private
  mkBounded : ∀ {ℓc ℓd} {C : V♯ → Type ℓc} {D : V♯ → Type ℓd}
            → (liftC : {σ β : V♯} → σ ∈ᵗ β → C σ → C β)
            → (liftD : {σ β : V♯} → σ ∈ᵗ β → D σ → D β)
```

<!--en-->
Each result is an ordinal stage index with a certificate at that index. The merged result is a single ordinal index that carries both certificates, after both have been lifted to it.
<!--zh-->
每个结果都是一个序数层索引，连同该索引处的证书。合并后的结果是同一个序数索引，两个证书都提升到它之后由它携带。
<!--ja-->
それぞれの結果は、順序数である段階の添字と、その添字での証明書の組である。併合した結果は、両方の証明書をそこへ引き上げたうえで、それらを担う一つの順序数の添字である。
<!--/-->

```agda
            → (r₁ : Σ[ σ ∶ V♯ ] (IsOrd σ × C σ))
            → (r₂ : Σ[ σ ∶ V♯ ] (IsOrd σ × D σ))
            → Σ[ σ ∶ V♯ ] (IsOrd σ × (C σ × D σ))
```

<!--en-->
The merged result pairs a common bound `b`{.Agda} with both certificates, each lifted along the membership of its index in `b`{.Agda}.
<!--zh-->
合并后的结果把公共上界 `b`{.Agda} 与两份证书配成一对，每份证书沿其索引属于 `b`{.Agda} 而提升。
<!--ja-->
併合した結果は、共通の上界 `b`{.Agda} と二つの証明書の対であり、各証明書はその添字が `b`{.Agda} に属することに沿って引き上げられる。
<!--/-->

```agda
  mkBounded liftC liftD r₁ r₂ = b .fst , (b .snd .fst ,
      ( liftC (b .snd .snd .fst) (r₁ .snd .snd)
      , liftD (b .snd .snd .snd) (r₂ .snd .snd) ))
    where
```

<!--en-->
The common bound is `bound2`{.Agda} of the two indices: an ordinal that has both as members.
<!--zh-->
公共上界是两个索引的 `bound2`{.Agda}：以两者为元素的序数。
<!--ja-->
共通の上界は二つの添字の `bound2`{.Agda} であり、両方を要素とする順序数である。
<!--/-->

```agda
    b : Σ[ β ∶ V♯ ] (IsOrd β × (r₁ .fst ∈ᵗ β) × (r₂ .fst ∈ᵗ β))
    b = bound2 (r₁ .fst) (r₂ .fst) (r₁ .snd .fst) (r₂ .snd .fst)
```

<!--en-->
**Construction** (`mkBoundedFo`{.Agda}) Every formula has a stage index `σ`{.Agda}, an ordinal, with a certificate that its constants lie below `σ`{.Agda}. The proof is a recursion on the formula. This construction does not require the formula to be bounded in the sense of its quantifiers.
<!--zh-->
**构造** (`mkBoundedFo`{.Agda}) 每条公式都有层索引 `σ`{.Agda}，它是序数，并附有该公式的常元都在 `σ`{.Agda} 之下的证书。证明是对公式的递归。这个构造并不要求公式的量词是有界的。
<!--ja-->
**構成** (`mkBoundedFo`{.Agda}) すべての論理式は、順序数である段階の添字 `σ`{.Agda} と、その定数がすべて `σ`{.Agda} の下にあるという証明書をもつ。証明は論理式についての再帰である。この構成は、論理式の量化子が有界であることを要求しない。
<!--/-->

```agda
mkBoundedFo : ∀ {n} (φ : Formula S n) → Σ[ σ ∶ V♯ ] (IsOrd σ × BoundedFo (ConstBelow σ) φ)
```

<!--en-->
The clauses for the atoms merge the results for the two terms.
<!--zh-->
原子公式的子句合并两个词项的结果。
<!--ja-->
原子論理式の節は、二つの項の結果を併合する。
<!--/-->

```agda
mkBoundedFo (t ∈̇ u) = mkBounded (λ σ∈β → liftTmTo σ∈β t) (λ σ∈β → liftTmTo σ∈β u) (mkBoundedTm t) (mkBoundedTm u)
mkBoundedFo (t ≐ u) = mkBounded (λ σ∈β → liftTmTo σ∈β t) (λ σ∈β → liftTmTo σ∈β u) (mkBoundedTm t) (mkBoundedTm u)
```

<!--en-->
A conjunction, a disjunction and an implication merge the results for their two subformulas.
<!--zh-->
合取、析取与蕴涵的子句合并两个子公式的结果。
<!--ja-->
連言、論理和、含意の節は、二つの部分論理式の結果を併合する。
<!--/-->

```agda
mkBoundedFo (φ ∧̇ ψ) = mkBounded (λ σ∈β → liftFoTo σ∈β φ) (λ σ∈β → liftFoTo σ∈β ψ) (mkBoundedFo φ) (mkBoundedFo ψ)
mkBoundedFo (φ ∨̇ ψ) = mkBounded (λ σ∈β → liftFoTo σ∈β φ) (λ σ∈β → liftFoTo σ∈β ψ) (mkBoundedFo φ) (mkBoundedFo ψ)
mkBoundedFo (φ ⇒̇ ψ) = mkBounded (λ σ∈β → liftFoTo σ∈β φ) (λ σ∈β → liftFoTo σ∈β ψ) (mkBoundedFo φ) (mkBoundedFo ψ)
```

<!--en-->
Falsity has no constants, so the empty set bounds it. An unbounded quantifier introduces no constant, so the result for its body is the result for the whole.
<!--zh-->
伪式没有常元，所以空集即为其界。无界量词不引入常元，所以其主体的结果就是整体的结果。
<!--ja-->
偽は定数をもたないので、空集合が上界になる。非有界な量化子は定数を導入しないので、その本体の結果が全体の結果である。
<!--/-->

```agda
mkBoundedFo ⊥̇        = ∅ , (∅-ord , _)
mkBoundedFo (∃̇ φ)    = mkBoundedFo φ
mkBoundedFo (∀̇ φ)    = mkBoundedFo φ
```

<!--en-->
A bounded quantifier carries a bounding term, which may name constants, so the result for the term is merged with the result for the body.
<!--zh-->
有界量词带有界定词项，它可能命名常元，所以词项的结果与主体的结果合并。
<!--ja-->
有界量化子は界の項をもち、それが定数を名指すことがあるので、項の結果と本体の結果を併合する。
<!--/-->

```agda
mkBoundedFo (∀̇∈ t φ) = mkBounded (λ σ∈β → liftTmTo σ∈β t) (λ σ∈β → liftFoTo σ∈β φ) (mkBoundedTm t) (mkBoundedFo φ)
mkBoundedFo (∃̇∈ t φ) = mkBounded (λ σ∈β → liftTmTo σ∈β t) (λ σ∈β → liftFoTo σ∈β φ) (mkBoundedTm t) (mkBoundedFo φ)
```

<!--en-->
## Bounded separation

We now combine the pieces. Given a source set and a bounded formula, we choose a stage that contains both the source set and the constants of the formula, and separation at a fixed stage applies there.

**Theorem** (`separateΔ₀`{.Agda}) For every constructible set `a`{.Agda} and every bounded formula `φ`{.Agda} with one free variable, there is exactly one constructible set whose members are the elements of `a`{.Agda} that satisfy `φ`{.Agda}.
<!--zh-->
## 有界分离

现在把各部分合在一起。给定源集合和有界公式，我们选取同时包含源集合与公式常元的[层]{.term-ref #stage}，在该[层]{.term-ref #stage}上应用固定[层]{.term-ref #stage}上的分离。

**定理** (`separateΔ₀`{.Agda}) 对每个可构造集合 `a`{.Agda} 和带一个自由变元的每个有界公式 `φ`{.Agda}，恰有一个可构造集合，其元素是 `a`{.Agda} 中满足 `φ`{.Agda} 的元素。
<!--ja-->
## 有界な分出

ここまでの部分を合わせる。元の集合と有界な論理式が与えられたとき、元の集合と論理式の定数をともに含む段階を選び、その段階で固定した段階での分出を適用する。

**定理** (`separateΔ₀`{.Agda}) 任意の構成可能集合 `a`{.Agda} と、自由変数を一つもつ任意の有界な論理式 `φ`{.Agda} に対して、`a`{.Agda} の要素のうち `φ`{.Agda} を満たすものをちょうど要素とする構成可能集合がただ一つ存在する。
<!--/-->

```agda
separateΔ₀ : (a : S) (φ : Formula S 1) → Δ₀ φ
           → isContr (SetOf (λ x → (x ∈ˢ a) ∧ ((x ∷ []) ⊨̃ φ)))
```

<!--en-->
**Proof** We choose a stage `σ`{.Agda} above both the stage index for the constants of `φ`{.Agda} and the least stage of `a`{.Agda}, and apply `separateAt`{.Agda} at `σ`{.Agda}. The local definitions supply its hypotheses.
<!--zh-->
**证明** 我们选取[层]{.term-ref #stage} `σ`{.Agda}，它高于 `φ`{.Agda} 的常元的层索引，也高于 `a`{.Agda} 的最小[层]{.term-ref #stage}，并在 `σ`{.Agda} 处应用 `separateAt`{.Agda}。下面的局部定义提供它的前提。
<!--ja-->
**証明** `φ`{.Agda} の定数の段階の添字と `a`{.Agda} の最小の段階の両方より上にある段階 `σ`{.Agda} を選び、`σ`{.Agda} で `separateAt`{.Agda} を適用する。以下の局所定義がその仮定を与える。
<!--/-->

```agda
separateΔ₀ a φ dφ = AtStage.separateAt σ oσ a fa∈σ φ h dφ
  where
```

<!--en-->
The constants of `φ`{.Agda} lie below the stage index that `mkBoundedFo`{.Agda} returns.
<!--zh-->
`φ`{.Agda} 的常元都在 `mkBoundedFo`{.Agda} 所返回的层索引之下。
<!--ja-->
`φ`{.Agda} の定数は、`mkBoundedFo`{.Agda} が返す段階の添字の下にある。
<!--/-->

```agda
  rφ : Σ[ σ ∶ V♯ ] (IsOrd σ × BoundedFo (ConstBelow σ) φ)
  rφ = mkBoundedFo φ
```

<!--en-->
The constructible set `a`{.Agda} has a least stage, whose index is `sa`{.Agda}.
<!--zh-->
可构造集合 `a`{.Agda} 有最小[层]{.term-ref #stage}，其索引是 `sa`{.Agda}。
<!--ja-->
構成可能集合 `a`{.Agda} には最小の段階があり、その添字が `sa`{.Agda} である。
<!--/-->

```agda
  sa : V♯
  sa = stage (a .fst) (a .snd)
```

<!--en-->
The operation `bound2`{.Agda} gives an ordinal that has both indices as members.
<!--zh-->
操作 `bound2`{.Agda} 给出以两个索引为元素的序数。
<!--ja-->
操作 `bound2`{.Agda} は、二つの添字を要素とする順序数を与える。
<!--/-->

```agda
  bb : Σ[ β ∶ V♯ ] (IsOrd β × (rφ .fst ∈ᵗ β) × (sa ∈ᵗ β))
  bb = bound2 (rφ .fst) sa (rφ .snd .fst) (stage-ord (a .fst) (a .snd))
```

<!--en-->
This ordinal is the stage index `σ`{.Agda}, with its certificate `oσ`{.Agda}.
<!--zh-->
这个序数就是层索引 `σ`{.Agda}，其证书是 `oσ`{.Agda}。
<!--ja-->
この順序数が段階の添字 `σ`{.Agda} であり、その証明書が `oσ`{.Agda} である。
<!--/-->

```agda
  σ : V♯
  σ = bb .fst
  oσ : IsOrd σ
  oσ = bb .snd .fst
```

<!--en-->
The certificate for the constants of `φ`{.Agda} is lifted from the first stage index to `σ`{.Agda} by `liftFoTo`{.Agda}.
<!--zh-->
`φ`{.Agda} 的常元的证书由 `liftFoTo`{.Agda} 从第一个层索引提升到 `σ`{.Agda}。
<!--ja-->
`φ`{.Agda} の定数についての証明書は、`liftFoTo`{.Agda} により最初の段階の添字から `σ`{.Agda} へ引き上げられる。
<!--/-->

```agda
  h : BoundedFo (ConstBelow σ) φ
  h = liftFoTo {σ = rφ .fst} {β = σ} (bb .snd .snd .fst) φ (rφ .snd .snd)
```

<!--en-->
The set `a`{.Agda} lies in its least stage by `stage-mem`{.Agda}, and so in `Lset σ`{.Agda}, because `sa`{.Agda} lies below `σ`{.Agda}.
<!--zh-->
集合 `a`{.Agda} 由 `stage-mem`{.Agda} 属于它的最小[层]{.term-ref #stage}，又因为 `sa`{.Agda} 在 `σ`{.Agda} 之下，所以属于 `Lset σ`{.Agda}。
<!--ja-->
集合 `a`{.Agda} は `stage-mem`{.Agda} により最小の段階に属し、`sa`{.Agda} が `σ`{.Agda} の下にあるので、`Lset σ`{.Agda} に属する。
<!--/-->

```agda
  fa∈σ : a .fst ∈ᵗ Lset σ
  fa∈σ = Lset-mono {α = σ} {β = sa} (bb .snd .snd .snd) (stage-mem (a .fst) (a .snd))
```

<!--en-->
## Bounded replacement

Replacement for a bounded formula follows the same pattern. Here the environment of `φ`{.Agda} is `x ∷ y ∷ []`{.Agda}, with the argument first, as in `ReplImage`{.Agda}. By `FunctionalImage`{.Agda} the image lies in one stage. Inside that stage it is cut out by a bounded formula, so bounded separation applies.

**Theorem** (`replaceΔ₀`{.Agda}) For every constructible set `a`{.Agda} and every bounded formula `φ`{.Agda} with two free variables that is functional on `a`{.Agda}, there is exactly one constructible set whose members are the values related to some member of `a`{.Agda}.
<!--zh-->
## 有界替换

有界公式的替换遵循同样的模式。这里 `φ`{.Agda} 的环境是 `x ∷ y ∷ []`{.Agda}，自变元在前，与 `ReplImage`{.Agda} 相同。由 `FunctionalImage`{.Agda}，像落在同一个[层]{.term-ref #stage}中。在该[层]{.term-ref #stage}内部，它由一条有界公式截出，所以有界分离适用。

**定理** (`replaceΔ₀`{.Agda}) 对每个可构造集合 `a`{.Agda} 和在 `a`{.Agda} 上函数性的带两个自由变元的每个有界公式 `φ`{.Agda}，恰有一个可构造集合，其元素是与 `a`{.Agda} 的某个元素相关的那些值。
<!--ja-->
## 有界な置換

有界な論理式の置換も同じ型に従う。ここで `φ`{.Agda} の環境は `x ∷ y ∷ []`{.Agda} であり、`ReplImage`{.Agda} と同じく引数が先である。`FunctionalImage`{.Agda} により像は一つの段階に属し、その段階の中では有界な論理式で切り出されるので、有界な分出が適用できる。

**定理** (`replaceΔ₀`{.Agda}) 任意の構成可能集合 `a`{.Agda} と、`a`{.Agda} 上で関数的で自由変数を二つもつ任意の有界な論理式 `φ`{.Agda} に対して、`a`{.Agda} のある要素と関係する値をちょうど要素とする構成可能集合がただ一つ存在する。
<!--/-->

```agda
replaceΔ₀ : (a : S) (φ : Formula S 2) → Δ₀ φ
          → ((x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ (x ∷ y ∷ []) ⊨̃ φ ⟩♯))
          → isContr (SetOf (ReplImage a φ))
```

<!--en-->
**Proof** The class `ReplImage a φ`{.Agda} equals the class of the elements of `Lset βimg`{.Agda} that satisfy the unary formula `∃̇∈ (con a) φ`{.Agda}, which is bounded by `δ-∃∈ dφ`{.Agda}. Bounded separation applied to the constructible set `LsetS βimg βimg-ord`{.Agda} gives the set, and we transport along the equality `Q≡`{.Agda}.
<!--zh-->
**证明** 类 `ReplImage a φ`{.Agda} 等于 `Lset βimg`{.Agda} 中满足一元公式 `∃̇∈ (con a) φ`{.Agda} 的元素所成的类，而 `δ-∃∈ dφ`{.Agda} 说明该公式是有界的。把有界分离作用于可构造集合 `LsetS βimg βimg-ord`{.Agda}，便得到这个集合，我们沿等式 `Q≡`{.Agda} 传输。
<!--ja-->
**証明** クラス `ReplImage a φ`{.Agda} は、`Lset βimg`{.Agda} の要素のうち一変数の論理式 `∃̇∈ (con a) φ`{.Agda} を満たすものからなるクラスに等しく、この論理式は `δ-∃∈ dφ`{.Agda} により有界である。有界な分出を構成可能集合 `LsetS βimg βimg-ord`{.Agda} に適用すると集合が得られ、等式 `Q≡`{.Agda} に沿って輸送する。
<!--/-->

```agda
replaceΔ₀ a φ dφ fc =
  subst (λ Q → isContr (SetOf Q)) (sym Q≡)
    (separateΔ₀ (LsetS βimg βimg-ord) imageFo (δ-∃∈ dφ))
  where
```

<!--en-->
The module `FunctionalImage`{.Agda} is instantiated at the relation given by `φ`{.Agda}, and we open the stage index, its ordinal certificate, and the containment of every related value in the stage.
<!--zh-->
模块 `FunctionalImage`{.Agda} 在由 `φ`{.Agda} 给出的关系处实例化，我们打开层索引、它的序数证书，以及每个相关值都属于该[层]{.term-ref #stage}这一事实。
<!--ja-->
モジュール `FunctionalImage`{.Agda} を `φ`{.Agda} が与える関係で実例化し、段階の添字、その順序数の証明書、関係するすべての値が段階に属するという事実を開く。
<!--/-->

```agda
  module I = FunctionalImage a (λ x y → (x ∷ y ∷ []) ⊨̃ φ) fc
  open I using ( βimg; βimg-ord; range∈βimg )
```

<!--en-->
The formula `imageFo`{.Agda} has one free variable `y`{.Agda}: some member of `a`{.Agda} is related to `y`{.Agda} by `φ`{.Agda}. It is the bounded existential quantifier over the members of the constant `a`{.Agda}.
<!--zh-->
公式 `imageFo`{.Agda} 带一个自由变元 `y`{.Agda}：`a`{.Agda} 的某个元素通过 `φ`{.Agda} 与 `y`{.Agda} 相关。它是对常元 `a`{.Agda} 的元素作的有界存在量词。
<!--ja-->
論理式 `imageFo`{.Agda} は自由変数 `y`{.Agda} を一つもち、`a`{.Agda} のある要素が `φ`{.Agda} によって `y`{.Agda} と関係することを述べる。これは定数 `a`{.Agda} の要素にわたる有界存在量化である。
<!--/-->

```agda
  imageFo : Formula S 1
  imageFo = ∃̇∈ (con a) φ
```

<!--en-->
The bounded image restricts the same description to the stage: `y`{.Agda} belongs to `Lset βimg`{.Agda} and satisfies `imageFo`{.Agda}.
<!--zh-->
有界的像把同一描述限制在这个[层]{.term-ref #stage}中：`y`{.Agda} 属于 `Lset βimg`{.Agda} 且满足 `imageFo`{.Agda}。
<!--ja-->
有界な像は同じ記述をこの段階に制限したものである。`y`{.Agda} は `Lset βimg`{.Agda} に属し、`imageFo`{.Agda} を満たす。
<!--/-->

```agda
  BoundedImage : S → Ω♯⁺ ℓ
  BoundedImage y = (y ∈ˢ LsetS βimg βimg-ord) ∧ ((y ∷ []) ⊨̃ imageFo)
```

<!--en-->
The two classes are equal by function extensionality and `Ω♯⁺≡`{.Agda}. The direction from the bounded image to the image is its second component, because the satisfaction of `imageFo`{.Agda} unfolds to the definition of `ReplImage`{.Agda}. The other direction is `into`{.Agda}.
<!--zh-->
由函数外延性与 `Ω♯⁺≡`{.Agda}，两个类相等。从有界的像到像的方向就是它的第二分量，因为 `imageFo`{.Agda} 的满足展开后就是 `ReplImage`{.Agda} 的定义。另一个方向是 `into`{.Agda}。
<!--ja-->
二つのクラスは関数外延性と `Ω♯⁺≡`{.Agda} により等しい。有界な像から像への向きは第二成分そのものである。`imageFo`{.Agda} の充足を展開すると `ReplImage`{.Agda} の定義になるからである。もう一方の向きが `into`{.Agda} である。
<!--/-->

```agda
  Q≡ : ReplImage a φ ≡ BoundedImage
  Q≡ = funExt (λ y → Ω♯⁺≡ (into y) (λ p → p .snd))
    where
```

<!--en-->
For `into`{.Agda}, the goal is a null proposition, so the sheaf existential in the hypothesis is eliminated by `rec♯`{.Agda}. A source `x`{.Agda} in `a`{.Agda} related to `y`{.Agda} places `y`{.Agda} in `Lset βimg`{.Agda} by `range∈βimg`{.Agda}, and the same `x`{.Agda} witnesses the satisfaction of `imageFo`{.Agda}.
<!--zh-->
对 `into`{.Agda}，目标是零化命题，所以假设中的层化存在量化可以用 `rec♯`{.Agda} 消去。与 `y`{.Agda} 相关的来源 `x`{.Agda}，经 `range∈βimg`{.Agda} 把 `y`{.Agda} 放入 `Lset βimg`{.Agda}，而同一个 `x`{.Agda} 见证 `imageFo`{.Agda} 的满足。
<!--ja-->
`into`{.Agda} では、ゴールが零化命題なので、仮定の層化存在量化は `rec♯`{.Agda} で除去できる。`y`{.Agda} と関係する `a`{.Agda} の元 `x`{.Agda} は、`range∈βimg`{.Agda} により `y`{.Agda} を `Lset βimg`{.Agda} に入れ、同じ `x`{.Agda} が `imageFo`{.Agda} の充足を保証する。
<!--/-->

```agda
    into : (y : S) → ⟨ ReplImage a φ y ⟩♯ → ⟨ BoundedImage y ⟩♯
    into y = rec♯ (BoundedImage y .fst) (BoundedImage y .snd) λ t →
      range∈βimg (t .fst) (t .snd .fst) y (t .snd .snd) , ∣ t .fst , (t .snd .fst , t .snd .snd) ∣♯
```

<!--en-->
## Recap

Bounded separation is `separateΔ₀`{.Agda}. A bounded formula and its source set lie below a single stage, the subset carved from that stage by the relabelled formula is constructible, and absoluteness shows that its members are exactly the satisfying elements. Bounded replacement is `replaceΔ₀`{.Agda}. A functional relation sends the members of `a`{.Agda} into one stage by `FunctionalImage`{.Agda}, and separation from that stage by the formula "some member of `a`{.Agda} is related to me" gives the image.
<!--zh-->
## 小结

有界分离就是 `separateΔ₀`{.Agda}。有界公式及其源集合落在同一个[层]{.term-ref #stage}之下，由改名后的公式从该[层]{.term-ref #stage}截出的子集是可构造的，绝对性说明它的元素恰是满足该公式的元素。有界替换是 `replaceΔ₀`{.Agda}。函数性关系通过 `FunctionalImage`{.Agda} 把 `a`{.Agda} 的元素送入同一个[层]{.term-ref #stage}中，再从该[层]{.term-ref #stage}中以公式「`a`{.Agda} 中有某个元素与我相关」作分离，便得到像。
<!--ja-->
## まとめ

有界な分出が `separateΔ₀`{.Agda} である。有界な論理式とその元の集合は一つの段階の下にあり、その段階から改名した論理式で截り出した部分集合は構成可能であり、絶対性により、その要素は論理式を満たす要素にほかならない。有界な置換が `replaceΔ₀`{.Agda} である。関数的な関係は `FunctionalImage`{.Agda} により `a`{.Agda} の要素を一つの段階に送り、その段階から論理式「`a`{.Agda} のある要素が自分と関係する」で分出すれば像が得られる。
<!--/-->
