```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The tower of environment sets
<!--zh-->
# 环境集之塔
<!--ja-->
# 環境集合の塔
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter constructs the [environment tower]{.term-intro #environment-tower}, the set of pairs of each numeral with the set of all environments of that length over a fixed constructible set, and describes it by the bounded formula `towerAt`{.Agda}. It reads the zero and successor entries of the tower and proves that satisfying `towerAt`{.Agda} agrees with the construction. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章构造[环境塔]{.term-intro #environment-tower}，即对每个数码，把它与固定可构造集合上该长度的全体环境之集配成对而得的集合，并用有界公式 `towerAt`{.Agda} 描述它。本章读取塔的零项与后继项，并证明满足 `towerAt`{.Agda} 与该构造相一致。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は[環境の塔]{.term-intro #environment-tower}を構成する。これは、各数項について、それと固定した構成可能集合上のその長さの全環境の集合との対を集めた集合であり、有界な論理式 `towerAt`{.Agda} で記述する。塔の零の項目と後者の項目を読み取り、`towerAt`{.Agda} を満たすことがこの構成と一致することを証明する。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.EnvironmentTower {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯⁺≡; isNull; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯; bind♯; null∥∥♯; null⊥
        ; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; ⊥̇; ∃̇_; ∃̇∈; ∀̇∈ )
open import FOL.LevyHierarchy using ( checkΔ₀; Δ₀ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ; ∈-induction; extensionality )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( #_; sucV; self∈sucV )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; isL-trans; _⊨̃_ )
open import L.Coding.Environment {ℓ} Ω♯r using ( env; cons )
open import L.Coding.Model {ℓ} Ω♯r using ( prAtL; prʟ; prʟ-fst; container )
open import L.Coding.Expressions {ℓ} Ω♯r using
  ( envSetAt; sucAtL; consAtL; consAtL-adequate; nn; i0; i1; i2; i3; sh; i4; i5 )
open import L.Coding.Quantification {ℓ} Ω♯r using
  ( pr-out; pr-in; down; suc-out; suc-in; sndEx; bothEx; bothAll; sndEx-out; bothEx-out; bothAll-in; fillSnd; fillBoth; useBoth )
open import L.Coding.EnvironmentSet {ℓ} ds Ω♯r using ( envSet; envSet-in; envSet-out; envS; Ix )
open import L.Coding.EnvironmentAgreement {ℓ} ds Ω♯r using ( module Ambient; module AmbientHolds )
open import L.Recursion {ℓ} ds Ω♯r using ( smallDom )
open import L.Axioms.Basic {ℓ} Ω♯r using ( extensionalL )
open import L.Axioms.Full {ℓ} ds Ω♯r using ( hasSeparationL )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( numeralL; numeralL-fst )
open import L.Axioms.Infinity {ℓ} Ω♯r using ( ωʟ; ω-specL )
```

<!--en-->
## Two descriptions of the tower

The environments of length `n`{.Agda} with values in a constructible set `W`{.Agda} form the set `envSet W n`{.Agda} of the preceding chapters. To treat every length at once, we pair each numeral with its environment set and collect the pairs into one constructible set, the environment tower. The tower has two descriptions. The first is a construction in the model: a bound that contains all the pairs is cut down to the pairs by a separating formula, whose quantifiers are unbounded. The second is a formula `towerAt`{.Agda} in which every quantifier is bounded. It says what a set `E`{.Agda} must contain for the pairs among its members to be exactly the standard entries. This chapter builds the first description, writes the second, and proves that they agree.

The vocabulary is that of the neighbouring chapters. The carrier `S`{.Agda} holds the constructible sets, `_∈ᵗ_`{.Agda} is membership in the hierarchy, `Connectives`{.Agda} supplies the connectives on null propositions, and the satisfaction relation `_⊨̃_`{.Agda} for formulas over `S`{.Agda} is the shared one from `L.Constructible`{.Agda}.
<!--zh-->
## 塔的两种描述

长度为 `n`{.Agda}、取值于可构造集合 `W`{.Agda} 的环境构成前面各章的集合 `envSet W n`{.Agda}。为了一次处理所有长度，我们把每个数码与它的环境集配成对，并把这些对收集为一个可构造集合，即环境塔。塔有两种描述。第一种是模型内的构造：先取一个含有所有这些对的界，再用量词无界的分离公式把它缩小到这些对。第二种是公式 `towerAt`{.Agda}，其中每个量词都有界，它说一个集合 `E`{.Agda} 必须含有什么，才能使它的成员中的有序对恰是标准条目。本章构造第一种描述，写出第二种，并证明两者一致。

词汇与相邻各章相同。载体 `S`{.Agda} 含有可构造集合，`_∈ᵗ_`{.Agda} 是[层级]{.term-ref #hierarchy}中的成员关系，`Connectives`{.Agda} 提供零化命题上的联结词，`S`{.Agda} 上公式的满足关系 `_⊨̃_`{.Agda} 是来自 `L.Constructible`{.Agda} 的共用关系。
<!--ja-->
## 塔の二つの記述

長さ `n`{.Agda} で値が構成可能集合 `W`{.Agda} にある環境は、前の章々の集合 `envSet W n`{.Agda} をなす。すべての長さを一度に扱うために、各数項をその環境集合と対にし、その対を一つの構成可能集合、すなわち環境の塔に集める。塔には二つの記述がある。第一はモデル内の構成で、すべての対を含む上界を、量化子が非有界な分出の論理式によって、それらの対に絞り込む。第二は論理式 `towerAt`{.Agda} で、すべての量化子が有界である。集合 `E`{.Agda} が何を含めば、その要素のうち対であるものがちょうど標準の項目になるかを述べる。本章は第一の記述を構成し、第二の記述を書き、両者が一致することを証明する。

語彙は隣接する章と同じである。台 `S`{.Agda} は構成可能集合を含み、`_∈ᵗ_`{.Agda} は階層での所属であり、`Connectives`{.Agda} は零化命題上の結合子を与え、`S`{.Agda} 上の論理式の充足関係 `_⊨̃_`{.Agda} は `L.Constructible`{.Agda} から来る共有のものである。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
**Lemma** (`recEmpty`{.Agda}) If a type maps to the empty type, then its sheaf existential is empty as well. The elimination `rec♯`{.Agda} applies because the empty type is a null proposition, by `null⊥`{.Agda}. Environments of length zero have no members, and this lemma is the form in which that fact is used below.
<!--zh-->
**引理** (`recEmpty`{.Agda}) 若一个类型映到空类型，则它的层化存在量化也是空的。消去 `rec♯`{.Agda} 可以使用，因为空类型由 `null⊥`{.Agda} 是零化命题。长度为零的环境没有成员，这条引理就是下面使用这一事实的形式。
<!--ja-->
**補題** (`recEmpty`{.Agda}) 型が空型へ写るなら、その層化存在量化もまた空である。空型は `null⊥`{.Agda} により零化命題なので、除去 `rec♯`{.Agda} が使える。長さ 0 の環境は要素をもたず、この補題は以下でその事実が使われる形である。
<!--/-->

```agda
private
  recEmpty : ∀ {ℓx} {X : Type ℓx} → (X → ⊥₀) → ∥ X ∥♯[ ℓ ] → ⊥₀
  recEmpty f t = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ x → lift (f x)) t .lower
```

<!--en-->
## The tower as a constructible set

The module `Tower`{.Agda} fixes the set `W`{.Agda} of values. Its `n`{.Agda}-th entry is the ordered pair of the constructible numeral `n`{.Agda} with `envSet W n`{.Agda}: the first coordinate records the length, and the second collects all environments of exactly that length. The entries are first placed in a common bound by the small-domain principle `smallDom`{.Agda}, and the tower is then cut out of the bound by a formula that recognizes the entries.
<!--zh-->
## 作为可构造集合的塔

模块 `Tower`{.Agda} 固定取值集合 `W`{.Agda}。它的第 `n`{.Agda} 个条目是可构造数码 `n`{.Agda} 与 `envSet W n`{.Agda} 的有序对：第一坐标记录长度，第二坐标收集恰好这一长度的所有环境。这些条目先由小定义域原理 `smallDom`{.Agda} 放入一个共同的界，随后用一条识别条目的公式把塔从界中切出。
<!--ja-->
## 構成可能集合としての塔

モジュール `Tower`{.Agda} は値の集合 `W`{.Agda} を固定する。その第 `n`{.Agda} 項目は、構成可能な数項 `n`{.Agda} と `envSet W n`{.Agda} の順序対である。第一座標は長さを記録し、第二座標はちょうどその長さのすべての環境を集める。項目はまず小さな定義域の原理 `smallDom`{.Agda} で共通の上界に入れられ、次に項目を認識する論理式で塔がその上界から切り出される。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Tower (W : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`entry`{.Agda}) The `n`{.Agda}-th entry pairs the constructible numeral `numeralL n`{.Agda} with `envSet W n`{.Agda} by the pairing `prʟ`{.Agda} of the model. By `prʟ-fst`{.Agda}, its underlying set is the ambient Kuratowski pair of the underlying sets.
<!--zh-->
**定义** (`entry`{.Agda}) 第 `n`{.Agda} 个条目用模型的配对 `prʟ`{.Agda} 把可构造数码 `numeralL n`{.Agda} 与 `envSet W n`{.Agda} 配成对。由 `prʟ-fst`{.Agda}，它的[底层]{.gloss}集合就是两个[底层]{.gloss}集合的外围 Kuratowski 有序对。
<!--ja-->
**定義** (`entry`{.Agda}) 第 `n`{.Agda} 項目は、モデルの対 `prʟ`{.Agda} によって、構成可能な数項 `numeralL n`{.Agda} と `envSet W n`{.Agda} を対にしたものである。`prʟ-fst`{.Agda} により、その基礎集合は二つの基礎集合の周囲の Kuratowski 順序対である。
<!--/-->

```agda
  entry : ℕ → S
  entry n = prʟ (numeralL n) (envSet W n)
```

<!--en-->
**Construction** (`dom`{.Agda}) The entries are indexed by the natural numbers lifted to the level `ℓ`{.Agda}, a type of the right size for `smallDom`{.Agda}. It returns a constructible set `dom`{.Agda} that contains every entry. This set is only a bound, and separation will remove everything in it that is not an entry.
<!--zh-->
**构造** (`dom`{.Agda}) 条目以提升到等级 `ℓ`{.Agda} 的自然数为下标，这个类型的大小恰好适合 `smallDom`{.Agda}。它返回一个含有每个条目的可构造集合 `dom`{.Agda}。这个集合只是一个界，分离将去掉其中不是条目的一切。
<!--ja-->
**構成** (`dom`{.Agda}) 項目はレベル `ℓ`{.Agda} に持ち上げた自然数で添字づけられ、この型の大きさは `smallDom`{.Agda} にちょうど適する。それはすべての項目を含む構成可能集合 `dom`{.Agda} を返す。この集合は上界にすぎず、分出が、項目でないものをすべて取り除く。
<!--/-->

```agda
  private
    dom : Σ[ d ∶ S ] ((k : Lift {ℓ-zero} {ℓ} ℕ) → (entry (lower k)) .fst ∈ᵗ d .fst)
    dom = smallDom (Lift {ℓ-zero} {ℓ} ℕ) (λ k → entry (lower k))
```

<!--en-->
**Construction** (`towerFo`{.Agda}) The separating formula has one free variable, the candidate `x`{.Agda}. It binds three witnesses `b`{.Agda}, `n`{.Agda} and `F`{.Agda} and states four conditions: `b`{.Agda} is the constant `W`{.Agda}; `x`{.Agda} is the pair of `n`{.Agda} with `F`{.Agda}, by `prAtL`{.Agda}; `n`{.Agda} belongs to `ωʟ`{.Agda}, so it is a numeral; and `F`{.Agda} satisfies the description `envSetAt`{.Agda} of the set of environments of length `n`{.Agda} with values in `b`{.Agda}. The three leading quantifiers are unbounded, so the formula is used with full separation, not with the bounded kind.
<!--zh-->
**构造** (`towerFo`{.Agda}) 分离公式有一个自由变元，即候选成员 `x`{.Agda}。它约束三个见证 `b`{.Agda}、`n`{.Agda} 和 `F`{.Agda}，并陈述四个条件：`b`{.Agda} 是常元 `W`{.Agda}；`x`{.Agda} 是 `n`{.Agda} 与 `F`{.Agda} 的有序对，由 `prAtL`{.Agda} 表达；`n`{.Agda} 属于 `ωʟ`{.Agda}，所以它是数码；`F`{.Agda} 满足描述长度为 `n`{.Agda}、取值于 `b`{.Agda} 的环境之集的公式 `envSetAt`{.Agda}。开头的三个量词是无界的，所以这条公式用于一般分离，而不是有界分离。
<!--ja-->
**構成** (`towerFo`{.Agda}) 分出の論理式は自由変数を一つ、候補 `x`{.Agda} だけもつ。三つの証人 `b`{.Agda}、`n`{.Agda}、`F`{.Agda} を束縛し、四つの条件を述べる。`b`{.Agda} が定数 `W`{.Agda} であること、`x`{.Agda} が `n`{.Agda} と `F`{.Agda} の対であること (`prAtL`{.Agda} による)、`n`{.Agda} が `ωʟ`{.Agda} に属し数項であること、そして `F`{.Agda} が、長さ `n`{.Agda} で値が `b`{.Agda} にある環境の集合を記述する論理式 `envSetAt`{.Agda} を満たすことである。先頭の三つの量化子は非有界なので、この論理式は有界な分出ではなく一般の分出に使う。
<!--/-->

```agda
    towerFo : Formula S 1
    towerFo = ∃̇ (∃̇ (∃̇ ( (var i2 ≐ con W)
                      ∧̇ ( prAtL i3 i1 i0
                      ∧̇ ( (var i1 ∈̇ con ωʟ)
                      ∧̇ envSetAt i0 i1 i2 )))))
```

<!--en-->
**Construction** (`tower`{.Agda}) The tower is the set that separation cuts out of `dom`{.Agda} by `towerFo`{.Agda}, by `hasSeparationL`{.Agda}. The definition is opaque, so later arguments use the tower only through its membership specification.
<!--zh-->
**构造** (`tower`{.Agda}) 塔是用 `towerFo`{.Agda}，由 `hasSeparationL`{.Agda} 从 `dom`{.Agda} 中分离出的集合。该定义是不透明的，所以后面的论证只通过它的成员关系规格使用塔。
<!--ja-->
**構成** (`tower`{.Agda}) 塔は、`hasSeparationL`{.Agda} により `towerFo`{.Agda} で `dom`{.Agda} から分出される集合である。定義は不透明なので、以後の議論は塔をその所属の仕様を通してのみ使う。
<!--/-->

```agda
  opaque
    tower : S
    tower = hasSeparationL (dom .fst) towerFo .fst .fst
```

<!--en-->
**Lemma** (`tower-mem`{.Agda}) Membership in the tower is membership in the bound together with satisfaction of `towerFo`{.Agda}. This is the specification that separation returns, and it is exported from the opaque block.
<!--zh-->
**引理** (`tower-mem`{.Agda}) 属于塔，就是属于界并且满足 `towerFo`{.Agda}。这是分离返回的规格，它从不透明块中导出。
<!--ja-->
**補題** (`tower-mem`{.Agda}) 塔への所属は、上界への所属と `towerFo`{.Agda} の充足の連言である。これは分出が返す仕様であり、不透明ブロックから公開される。
<!--/-->

```agda
    tower-mem : (x : S)
              → (x ∈ˢ tower) ≡ ((x ∈ˢ dom .fst) ∧̃ ((x ∷ []) ⊨̃ towerFo))
    tower-mem = hasSeparationL (dom .fst) towerFo .fst .snd
```

<!--en-->
**Lemma** (`holdsAt`{.Agda}) Each environment set satisfies its own description at its own entry. In the four-slot environment that holds the environment set, the numeral, `W`{.Agda} and the entry, the lemma `AmbientHolds.holds`{.Agda} proves `envSetAt i0 i1 i2`{.Agda}. The slots are those of `towerFo`{.Agda}, in the order of its witnesses.
<!--zh-->
**引理** (`holdsAt`{.Agda}) 每个环境集在自己的条目处满足自己的描述。在存放环境集、数码、`W`{.Agda} 与条目的四槽环境中，引理 `AmbientHolds.holds`{.Agda} 证明 `envSetAt i0 i1 i2`{.Agda}。这些槽位就是 `towerFo`{.Agda} 的槽位，次序与它的见证相同。
<!--ja-->
**補題** (`holdsAt`{.Agda}) 各環境集合は、自分の項目で自分の記述を満たす。環境集合、数項、`W`{.Agda}、項目を保持する四つのスロットの環境で、補題 `AmbientHolds.holds`{.Agda} が `envSetAt i0 i1 i2`{.Agda} を証明する。スロットは `towerFo`{.Agda} のものであり、順序もその証人と同じである。
<!--/-->

```agda
  private
    holdsAt : (n : ℕ) → ⟨ (envSet W n ∷ numeralL n ∷ W ∷ entry n ∷ []) ⊨̃ envSetAt i0 i1 i2 ⟩♯
    holdsAt n = AmbientHolds.holds W (envSet W n ∷ numeralL n ∷ W ∷ entry n ∷ [])
                  i0 i1 i2 n refl (numeralL-fst n) refl
```

<!--en-->
**Lemma** (`tower-in`{.Agda}) Every standard entry belongs to the tower.
<!--zh-->
**引理** (`tower-in`{.Agda}) 每个标准条目都属于塔。
<!--ja-->
**補題** (`tower-in`{.Agda}) 各標準項目は塔に属する。
<!--/-->

```agda
  tower-in : (n : ℕ) → (entry n) .fst ∈ᵗ tower .fst
```

<!--en-->
**Proof** By the specification `tower-mem`{.Agda}, we need membership in the bound and satisfaction of `towerFo`{.Agda}. The bound contains the entry by `dom`{.Agda}.
<!--zh-->
**证明** 由规格 `tower-mem`{.Agda}，需要属于界并满足 `towerFo`{.Agda}。界由 `dom`{.Agda} 含有该条目。
<!--ja-->
**証明** 仕様 `tower-mem`{.Agda} により、上界への所属と `towerFo`{.Agda} の充足が要る。上界が項目を含むことは `dom`{.Agda} による。
<!--/-->

```agda
  tower-in n = subst ⟨_⟩♯ (sym (tower-mem (entry n)))
    ( dom .snd (lift n)
```

<!--en-->
For the formula, the witnesses are `W`{.Agda}, the numeral and the environment set, nested as the quantifiers are.
<!--zh-->
对于公式，见证是 `W`{.Agda}、数码与环境集，按量词的嵌套次序给出。
<!--ja-->
論理式については、証人は `W`{.Agda}、数項、環境集合であり、量化子の入れ子の順に与える。
<!--/-->

```agda
    , ∣ W , ∣ numeralL n , ∣ envSet W n
```

<!--en-->
The first two conjuncts concern the constant and the pair. The equation with the constant holds by `refl`{.Agda}, because the first witness is `W`{.Agda} itself. The entry is the pair of the numeral with the environment set by `pr-in`{.Agda}, since its underlying set is the ambient pair by `prʟ-fst`{.Agda}.
<!--zh-->
前两个合取项涉及常元与有序对。与常元相等的等式由 `refl`{.Agda} 给出，因为第一个见证就是 `W`{.Agda} 本身。条目是数码与环境集的有序对，由 `pr-in`{.Agda} 给出，因为由 `prʟ-fst`{.Agda}，它的[底层]{.gloss}集合就是外围有序对。
<!--ja-->
最初の二つの連言項は定数と対にかかわる。定数との等式は `refl`{.Agda} で成り立つ。第一の証人が `W`{.Agda} 自身だからである。項目が数項と環境集合の対であることは `pr-in`{.Agda} による。`prʟ-fst`{.Agda} により、その基礎集合は周囲の順序対だからである。
<!--/-->

```agda
      , ( refl
        , ( pr-in i3 i1 i0 (envSet W n ∷ numeralL n ∷ W ∷ entry n ∷ [])
              (prʟ-fst (numeralL n) (envSet W n))
```

<!--en-->
The last two conjuncts concern the numeral and the environment set. The numeral belongs to `ωʟ`{.Agda} by `ω-specL`{.Agda}, with the number `n`{.Agda} as witness, and the environment set satisfies its description by `holdsAt`{.Agda}.
<!--zh-->
最后两个合取项涉及数码与环境集。数码属于 `ωʟ`{.Agda} 由以数 `n`{.Agda} 为见证的 `ω-specL`{.Agda} 给出，环境集满足它的描述由 `holdsAt`{.Agda} 给出。
<!--ja-->
最後の二つの連言項は数項と環境集合にかかわる。数項が `ωʟ`{.Agda} に属することは数 `n`{.Agda} を証人とする `ω-specL`{.Agda} により、環境集合がその記述を満たすことは `holdsAt`{.Agda} による。
<!--/-->

```agda
          , ( subst ⟨_⟩♯ (sym (ω-specL (numeralL n))) ∣ lift n , refl ∣♯
            , holdsAt n ))) ∣♯ ∣♯ ∣♯ )
```

<!--en-->
**Lemma** (`tower-in′`{.Agda}) The same fact in ambient normal form: the ambient pair of `# n`{.Agda} with the underlying set of `envSet W n`{.Agda} belongs to the tower. The constructible pair has the ambient pair as its underlying set by `prʟ-fst`{.Agda}, and the constructible numeral has `# n`{.Agda} as its underlying set by `numeralL-fst`{.Agda}, so `tower-in`{.Agda} transports along these two equations.
<!--zh-->
**引理** (`tower-in′`{.Agda}) 同一事实的外围标准形式：`# n`{.Agda} 与 `envSet W n`{.Agda} 的[底层]{.gloss}集合的外围有序对属于塔。可构造有序对的[底层]{.gloss}集合是外围有序对，这由 `prʟ-fst`{.Agda} 给出；可构造数码的[底层]{.gloss}集合是 `# n`{.Agda}，这由 `numeralL-fst`{.Agda} 给出，所以 `tower-in`{.Agda} 沿这两个等式搬运。
<!--ja-->
**補題** (`tower-in′`{.Agda}) 同じ事実を周囲の標準形で述べる。`# n`{.Agda} と `envSet W n`{.Agda} の基礎集合の周囲の順序対は塔に属する。構成可能な対の基礎集合は `prʟ-fst`{.Agda} により周囲の順序対であり、構成可能な数項の基礎集合は `numeralL-fst`{.Agda} により `# n`{.Agda} なので、`tower-in`{.Agda} をこの二つの等式に沿って輸送する。
<!--/-->

```agda
  tower-in′ : (n : ℕ) → pr (# n) ((envSet W n) .fst) ∈ᵗ tower .fst
  tower-in′ n = subst (λ u → u ∈ᵗ tower .fst)
    (prʟ-fst (numeralL n) (envSet W n) ∙ cong (λ u → pr u ((envSet W n) .fst)) (numeralL-fst n))
    (tower-in n)
```

<!--en-->
**Lemma** (`tower-out`{.Agda}) Conversely, every member of the tower is merely a standard entry: there is a sheaf existential of a number `n`{.Agda} with an equation of the member and the ambient pair of `# n`{.Agda} with `envSet W n`{.Agda}. Existence holds only in this weak sense, so the lemma chooses no length for a member.
<!--zh-->
**引理** (`tower-out`{.Agda}) 反过来，塔的每个成员仅仅是标准条目：有一个关于数 `n`{.Agda} 的层化存在量化，其内容是该成员等于 `# n`{.Agda} 与 `envSet W n`{.Agda} 的外围有序对。存在只在这种较弱的意义下成立，所以引理并不为成员选定长度。
<!--ja-->
**補題** (`tower-out`{.Agda}) 逆に、塔の各要素は標準項目である。ただし数 `n`{.Agda} についての層化存在量化の意味で、その要素が `# n`{.Agda} と `envSet W n`{.Agda} の周囲の順序対に等しいという等式が成り立つ。存在はこの弱い意味でしか成り立たないので、補題は要素に長さを選ばない。
<!--/-->

```agda
  tower-out : (x : S) → x .fst ∈ᵗ tower .fst
            → ∥ Σ[ n ∶ ℕ ] (x .fst ≡ pr (# n) ((envSet W n) .fst)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The specification `tower-mem`{.Agda} gives the satisfaction of `towerFo`{.Agda}, which is a sheaf existential of the first witness. We open the three quantifiers one at a time with `bind♯`{.Agda}. This is available because the goal is again a sheaf existential.
<!--zh-->
**证明** 规格 `tower-mem`{.Agda} 给出 `towerFo`{.Agda} 的满足关系，它是关于第一个见证的层化存在量化。我们用 `bind♯`{.Agda} 逐个打开三个量词。这样做是可行的，因为目标仍是层化存在量化。
<!--ja-->
**証明** 仕様 `tower-mem`{.Agda} が `towerFo`{.Agda} の充足を与え、それは第一の証人についての層化存在量化である。三つの量化子を `bind♯`{.Agda} で一つずつ開く。目標がやはり層化存在量化なので、これができる。
<!--/-->

```agda
  tower-out x hx = bind♯ (subst ⟨_⟩♯ (tower-mem x) hx .snd) byB
    where
```

<!--en-->
The type `Goal`{.Agda} names the conclusion: a sheaf existential of a number `n`{.Agda} with the member equal to the pair of `# n`{.Agda} and the underlying set of `envSet W n`{.Agda}.
<!--zh-->
类型 `Goal`{.Agda} 为结论命名：关于数 `n`{.Agda} 的层化存在量化，内容是该成员等于 `# n`{.Agda} 与 `envSet W n`{.Agda} 的[底层]{.gloss}集合的有序对。
<!--ja-->
型 `Goal`{.Agda} は結論に名前を与える。数 `n`{.Agda} についての層化存在量化で、その要素が `# n`{.Agda} と `envSet W n`{.Agda} の基礎集合の対に等しいというものである。
<!--/-->

```agda
    Goal : Type (ℓ-suc ℓ)
    Goal = ∥ Σ[ n ∶ ℕ ] (x .fst ≡ pr (# n) ((envSet W n) .fst)) ∥♯[ ℓ ]
```

<!--en-->
The first quantifier binds the base `b`{.Agda}. The type of `byB`{.Agda} records what remains after the base has been named: two further existentials and the four conjuncts.
<!--zh-->
第一个量词约束基 `b`{.Agda}。`byB`{.Agda} 的类型记录基被命名之后剩下的内容：另外两个存在量词和四个合取项。
<!--ja-->
最初の量化子は基底 `b`{.Agda} を束縛する。`byB`{.Agda} の型は、基底に名前が付いた後に残るもの、すなわち二つの存在量化子と四つの連言項を記録する。
<!--/-->

```agda
    byB : Σ[ b ∶ S ] ⟨ (b ∷ x ∷ []) ⊨̃ ∃̇ (∃̇ ( (var i2 ≐ con W)
                    ∧̇ ( prAtL i3 i1 i0
                    ∧̇ ( (var i1 ∈̇ con ωʟ)
                    ∧̇ envSetAt i0 i1 i2 )))) ⟩♯ → Goal
```

<!--en-->
Opening the existential for the base leaves the existential for the arity `n`{.Agda}.
<!--zh-->
打开关于基的存在量化，剩下关于元数 `n`{.Agda} 的存在量化。
<!--ja-->
基底についての存在量化を開くと、アリティ `n`{.Agda} についての存在量化が残る。
<!--/-->

```agda
    byB (b , hb) = bind♯ hb byN
      where
```

<!--en-->
After the arity is named, one existential is left, for the environment set `F`{.Agda}.
<!--zh-->
元数被命名之后，只剩一个关于环境集 `F`{.Agda} 的存在量词。
<!--ja-->
アリティに名前が付くと、環境集合 `F`{.Agda} についての存在量化子が一つ残る。
<!--/-->

```agda
      byN : Σ[ n ∶ S ] ⟨ (n ∷ b ∷ x ∷ []) ⊨̃ ∃̇ ( (var i2 ≐ con W)
                    ∧̇ ( prAtL i3 i1 i0
                    ∧̇ ( (var i1 ∈̇ con ωʟ)
                    ∧̇ envSetAt i0 i1 i2 ))) ⟩♯ → Goal
```

<!--en-->
Opening it names the arity and exposes the environment set.
<!--zh-->
打开它就为元数命名，并露出环境集。
<!--ja-->
これを開くとアリティに名前が付き、環境集合が現れる。
<!--/-->

```agda
      byN (n , hn) = bind♯ hn byE
        where
```

<!--en-->
With all three witnesses named, the satisfaction is the conjunction of the four conditions: the base is `W`{.Agda}, the member is the pair of `n`{.Agda} and `F`{.Agda}, the arity lies in `ωʟ`{.Agda}, and `F`{.Agda} satisfies the description.
<!--zh-->
三个见证都有了名字之后，满足关系就是四个条件的合取：基是 `W`{.Agda}，成员是 `n`{.Agda} 与 `F`{.Agda} 的有序对，元数属于 `ωʟ`{.Agda}，并且 `F`{.Agda} 满足描述。
<!--ja-->
三つの証人すべてに名前が付くと、充足は四つの条件の連言になる。基底が `W`{.Agda} であること、要素が `n`{.Agda} と `F`{.Agda} の対であること、アリティが `ωʟ`{.Agda} に属すること、`F`{.Agda} が記述を満たすことである。
<!--/-->

```agda
        byE : Σ[ F ∶ S ] ⟨ (F ∷ n ∷ b ∷ x ∷ []) ⊨̃ ( (var i2 ≐ con W)
                    ∧̇ ( prAtL i3 i1 i0
                    ∧̇ ( (var i1 ∈̇ con ωʟ)
                    ∧̇ envSetAt i0 i1 i2 ))) ⟩♯ → Goal
```

<!--en-->
The membership of the arity in `ωʟ`{.Agda} is itself a sheaf existential, by `ω-specL`{.Agda}. It gives a number `k`{.Agda} and an identification of the arity with the numeral of `k`{.Agda}. We open it once more, into the local function `byK`{.Agda}.
<!--zh-->
元数属于 `ωʟ`{.Agda} 本身就是层化存在量化，由 `ω-specL`{.Agda} 给出。它给出一个数 `k`{.Agda}，以及元数与 `k`{.Agda} 的数码的等同。我们再次打开它，交给局部函数 `byK`{.Agda}。
<!--ja-->
アリティが `ωʟ`{.Agda} に属することは、`ω-specL`{.Agda} によりそれ自体が層化存在量化である。それは数 `k`{.Agda} と、アリティが `k`{.Agda} の数項に等しいことを与える。これをもう一度開いて、局所関数 `byK`{.Agda} に渡す。
<!--/-->

```agda
        byE (F , (qb , (hp , (hω , hE)))) = bind♯ (subst ⟨_⟩♯ (ω-specL n) hω) byK
          where
```

<!--en-->
The pair atom, read by `pr-out`{.Agda}, gives the first fact: the member is the ambient pair of the arity with `F`{.Agda}.
<!--zh-->
对原子经 `pr-out`{.Agda} 读出，给出第一个事实：成员是元数与 `F`{.Agda} 的外围有序对。
<!--ja-->
対原子を `pr-out`{.Agda} で読むと、第一の事実が得られる。要素は、アリティと `F`{.Agda} の周囲の順序対である。
<!--/-->

```agda
          xq : x .fst ≡ pr (n .fst) (F .fst)
          xq = pr-out i3 i1 i0 (F ∷ n ∷ b ∷ x ∷ []) hp
```

<!--en-->
The function `byK`{.Agda} receives the number and the identification, and its result is `lower k`{.Agda} with the equation `xq`{.Agda} followed by two equations: the arity is the numeral `# (lower k)`{.Agda}, and `F`{.Agda} is the environment set `envSet W (lower k)`{.Agda}. The second equation, called `Eq`{.Agda}, is the substantial one.
<!--zh-->
函数 `byK`{.Agda} 接收这个数和这个等同，其结果是 `lower k`{.Agda}，配上等式 `xq`{.Agda} 以及随后的两个等式：元数是数码 `# (lower k)`{.Agda}，`F`{.Agda} 是环境集 `envSet W (lower k)`{.Agda}。第二个等式记作 `Eq`{.Agda}，它是实质性的一个。
<!--ja-->
関数 `byK`{.Agda} は数とその同一視を受け取り、結果は `lower k`{.Agda} と、等式 `xq`{.Agda} に続く二つの等式である。アリティが数項 `# (lower k)`{.Agda} であること、`F`{.Agda} が環境集合 `envSet W (lower k)`{.Agda} であることである。第二の等式 `Eq`{.Agda} が実質的なものである。
<!--/-->

```agda
          byK : Σ[ k ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] (n .fst ≡ (numeralL (lower k)) .fst) → Goal
          byK (k , qn) = ∣ lower k , xq ∙ cong₂ pr (qn ∙ numeralL-fst (lower k)) Eq ∣♯
            where
```

<!--en-->
To prove `Eq`{.Agda}, we open the agreement module `Ambient`{.Agda} at the four-slot environment. Given that the arity is the numeral of `lower k`{.Agda}, that the base is `W`{.Agda}, and that `F`{.Agda} satisfies the description, it supplies both directions of membership between `F`{.Agda} and `envSet W (lower k)`{.Agda}.
<!--zh-->
为证明 `Eq`{.Agda}，我们在四槽环境中打开一致性模块 `Ambient`{.Agda}。已知元数是 `lower k`{.Agda} 的数码、基是 `W`{.Agda}、`F`{.Agda} 满足描述，它就给出 `F`{.Agda} 与 `envSet W (lower k)`{.Agda} 之间成员关系的两个方向。
<!--ja-->
`Eq`{.Agda} を証明するために、四つのスロットの環境で一致のモジュール `Ambient`{.Agda} を開く。アリティが `lower k`{.Agda} の数項であり、基底が `W`{.Agda} で、`F`{.Agda} が記述を満たすとき、それは `F`{.Agda} と `envSet W (lower k)`{.Agda} の間の所属の二つの向きを与える。
<!--/-->

```agda
            module Am = Ambient W (F ∷ n ∷ b ∷ x ∷ []) i0 i1 i2 (lower k)
                          (qn ∙ numeralL-fst (lower k)) qb hE using (into; outof)
```

<!--en-->
Extensionality inside the constructible universe, `extensionalL`{.Agda}, turns two sets with the same members into an equation. The pair of implications `into`{.Agda} and `outof`{.Agda} becomes an equation of membership truth values by `Ω♯⁺≡`{.Agda}, which is what `extensionalL`{.Agda} asks for.
<!--zh-->
可构造宇宙内部的外延性 `extensionalL`{.Agda} 把成员相同的两个集合变成等式。蕴涵对 `into`{.Agda} 与 `outof`{.Agda} 经 `Ω♯⁺≡`{.Agda} 变成成员关系真值之间的等式，这正是 `extensionalL`{.Agda} 所要求的。
<!--ja-->
構成可能宇宙内部の外延性 `extensionalL`{.Agda} は、同じ要素をもつ二つの集合を等式にする。含意の対 `into`{.Agda} と `outof`{.Agda} は `Ω♯⁺≡`{.Agda} によって所属の真理値の間の等式になり、これが `extensionalL`{.Agda} の求めるものである。
<!--/-->

```agda
            Eq : F .fst ≡ (envSet W (lower k)) .fst
            Eq = cong (λ p → p .fst) (extensionalL {a = F} {b = envSet W (lower k)}
              (λ z → Ω♯⁺≡ (Am.into z) (Am.outof z)))
```

</div>
</details>

<!--en-->
## A bounded description

A formula whose quantifiers are all bounded can describe the tower, because each entry is reached from a set that is already named. The description has three requirements on the pairs that belong to a set `E`{.Agda}. The base entry is present: the numeral zero paired with the singleton of the empty set, the only environment set of length zero. Every entry has an upward successor in `E`{.Agda}, carrying the next numeral and the cons image of its environment set. And every entry is either the base entry or has a predecessor in `E`{.Agda} that it succeeds. This section writes the formulas for these pieces, from the emptiness of a set up to the full description.

**Construction** (`emptyAll`{.Agda}) The formula `emptyAll x`{.Agda} says that the set at `x`{.Agda} has no members: a bounded universal quantifier over its members, each of which would be refuted by falsity.
<!--zh-->
## 有界的描述

只用有界量词的公式就能描述塔，因为每个条目都从一个已被命名的集合出发到达。这个描述对属于集合 `E`{.Agda} 的有序对提出三项要求。基条目存在：数码零与空集的单元素集配成的对，后者是长度为零的唯一环境集。每个条目在 `E`{.Agda} 中有向上的后继，带有下一个数码和它的环境集的 cons 像。每个条目要么是基条目，要么在 `E`{.Agda} 中有一个它所接续的前驱。本节写出这些部分的公式，从集合为空开始，直到完整的描述。

**构造** (`emptyAll`{.Agda}) 公式 `emptyAll x`{.Agda} 说 `x`{.Agda} 处的集合没有成员：对它的成员作有界全称量化，每个成员都会被「假」驳倒。
<!--ja-->
## 有界な記述

量化子がすべて有界な論理式で塔を記述できる。各項目が、すでに名指された集合から到達されるからである。この記述は、集合 `E`{.Agda} に属する対に三つの要求を課す。基底の項目が存在する。数項の零と空集合の一元集合との対であり、この一元集合は長さ 0 の唯一の環境集合である。各項目は `E`{.Agda} に上向きの後続をもち、それは次の数項と、その環境集合の cons 像を運ぶ。そして各項目は基底の項目であるか、それが後続となる前者を `E`{.Agda} にもつ。本節は、集合が空であることから完全な記述まで、これらの部品の論理式を書く。

**構成** (`emptyAll`{.Agda}) 論理式 `emptyAll x`{.Agda} は、`x`{.Agda} の集合が要素をもたないことを述べる。その要素についての有界全称量化で、各要素は偽によって反駁される。
<!--/-->

```agda
emptyAll : ∀ {m} → Fin m → Formula S m
emptyAll x = ∀̇∈ (var x) ⊥̇
```

<!--en-->
**Construction** (`sglEmpty`{.Agda}) The formula `sglEmpty F`{.Agda} says that the set at `F`{.Agda} is the singleton of the empty set. It has two conjuncts: `F`{.Agda} has an empty member, and every member of `F`{.Agda} is empty. Both are needed, since the second conjunct alone also holds of the empty set.
<!--zh-->
**构造** (`sglEmpty`{.Agda}) 公式 `sglEmpty F`{.Agda} 说 `F`{.Agda} 处的集合是空集的单元素集。它有两个合取项：`F`{.Agda} 有一个空成员，且 `F`{.Agda} 的每个成员都是空的。两者都需要，因为单独第二个合取项对空集也成立。
<!--ja-->
**構成** (`sglEmpty`{.Agda}) 論理式 `sglEmpty F`{.Agda} は、`F`{.Agda} の集合が空集合の一元集合であることを述べる。連言項は二つある。`F`{.Agda} が空の要素をもつこと、`F`{.Agda} のすべての要素が空であることである。第二の連言項だけでは空集合にも成り立つので、両方が要る。
<!--/-->

```agda
sglEmpty : ∀ {m} → Fin m → Formula S m
sglEmpty F = ∃̇∈ (var F) (emptyAll i0) ∧̇ ∀̇∈ (var F) (emptyAll i0)
```

<!--en-->
**Construction** (`consImage`{.Agda}) The formula `consImage F' F w`{.Agda} says that `F'`{.Agda} is the set of all extensions of members of `F`{.Agda} by a value from `w`{.Agda}, in front. It has two conjuncts, one for each inclusion. Every member of `F'`{.Agda} is a cons, by `consAtL`{.Agda}, of some value in `w`{.Agda} onto some member of `F`{.Agda}. Conversely, for every member of `F`{.Agda} and every value in `w`{.Agda}, the set `F'`{.Agda} has a member that is the corresponding cons. Together they say that `F'`{.Agda} has exactly the cons extensions, and no other members.
<!--zh-->
**构造** (`consImage`{.Agda}) 公式 `consImage F' F w`{.Agda} 说 `F'`{.Agda} 是 `F`{.Agda} 的成员在前端添上 `w`{.Agda} 中一个取值所得的全部扩张之集。它有两个合取项，各对应一个包含。`F'`{.Agda} 的每个成员都是 `w`{.Agda} 中某个取值加在 `F`{.Agda} 的某个成员之前的 cons，由 `consAtL`{.Agda} 表达。反过来，对 `F`{.Agda} 的每个成员和 `w`{.Agda} 中的每个取值，`F'`{.Agda} 都有一个成员是对应的 cons。两者合起来说明 `F'`{.Agda} 恰有这些 cons 扩张，没有别的成员。
<!--ja-->
**構成** (`consImage`{.Agda}) 論理式 `consImage F' F w`{.Agda} は、`F'`{.Agda} が、`F`{.Agda} の各要素の先頭に `w`{.Agda} の値を一つ加えた拡張の全体であることを述べる。連言項は二つあり、それぞれ一方の包含に対応する。`F'`{.Agda} の各要素は、`w`{.Agda} のある値を `F`{.Agda} のある要素に付けた cons であり、`consAtL`{.Agda} で表される。逆に、`F`{.Agda} の各要素と `w`{.Agda} の各値について、`F'`{.Agda} は対応する cons である要素をもつ。両者はあわせて、`F'`{.Agda} がちょうどこれらの cons の拡張をもち、他の要素をもたないことを述べる。
<!--/-->

```agda
consImage : ∀ {m} → Fin m → Fin m → Fin m → Formula S m
consImage F' F w =
    ∀̇∈ (var F') (∃̇∈ (var (sh 1 w)) (∃̇∈ (var (sh 2 F)) (consAtL i2 i1 i0)))
  ∧̇ ∀̇∈ (var F) (∀̇∈ (var (sh 1 w)) (∃̇∈ (var (sh 2 F')) (consAtL i0 i1 i2)))
```

<!--en-->
**Construction** (`upBody`{.Agda} `downBody`{.Agda}) Both bodies describe one step between two adjacent entries, after the current entry has been split into its numeral `n`{.Agda} and environment set `F`{.Agda}, and the other entry into `n'`{.Agda} and `F'`{.Agda}.

- `upBody`{.Agda} The other entry is the successor: `n'`{.Agda} is the successor of `n`{.Agda}, and `F'`{.Agda} is the cons image of `F`{.Agda}.
- `downBody`{.Agda} The roles are reversed: `n`{.Agda} is the successor of `n'`{.Agda}, and `F`{.Agda} is the cons image of `F'`{.Agda}.

Each lives under eight binders, which bring in the two entries, their two coordinates and the sets that hold them.
<!--zh-->
**构造** (`upBody`{.Agda} `downBody`{.Agda}) 两个主体都描述相邻两个条目之间的一步：当前条目已被拆成数码 `n`{.Agda} 与环境集 `F`{.Agda}，另一条目被拆成 `n'`{.Agda} 与 `F'`{.Agda}。

- `upBody`{.Agda} 另一条目是后继：`n'`{.Agda} 是 `n`{.Agda} 的后继，`F'`{.Agda} 是 `F`{.Agda} 的 cons 像。
- `downBody`{.Agda} 角色相反：`n`{.Agda} 是 `n'`{.Agda} 的后继，`F`{.Agda} 是 `F'`{.Agda} 的 cons 像。

两者各位于八个约束子之下，它们引入两个条目、它们的两个坐标以及保存坐标的集合。
<!--ja-->
**構成** (`upBody`{.Agda} `downBody`{.Agda}) どちらの本体も、隣り合う二つの項目の間の一歩を記述する。現在の項目はすでに数項 `n`{.Agda} と環境集合 `F`{.Agda} に、もう一方の項目は `n'`{.Agda} と `F'`{.Agda} に分けられている。

- `upBody`{.Agda} もう一方の項目が後続である。`n'`{.Agda} は `n`{.Agda} の後者で、`F'`{.Agda} は `F`{.Agda} の cons 像である。
- `downBody`{.Agda} 役割が逆になる。`n`{.Agda} は `n'`{.Agda} の後者で、`F`{.Agda} は `F'`{.Agda} の cons 像である。

どちらも八つの束縛子の下にあり、それらが二つの項目、その二つの座標、座標を保持する集合を導入する。
<!--/-->

```agda
private
  upBody downBody : ∀ {m} → Fin m → Formula S (8 + m)
  upBody w = sucAtL i5 i1 ∧̇ consImage i0 i4 (sh 8 w)
  downBody w = sucAtL i1 i5 ∧̇ consImage i4 i0 (sh 8 w)
```

<!--en-->
**Construction** (`towerUp`{.Agda}) The upward clause says that the current entry has a successor in `E`{.Agda}: a member of `E`{.Agda}, split by `bothEx`{.Agda} into a numeral and a set, that satisfies `upBody`{.Agda}. The formula lives under four binders, the current entry with its two coordinates and the set holding them.
<!--zh-->
**构造** (`towerUp`{.Agda}) 向上的子句说当前条目在 `E`{.Agda} 中有后继：`E`{.Agda} 的一个成员，由 `bothEx`{.Agda} 拆成一个数码和一个集合，并满足 `upBody`{.Agda}。公式位于四个约束子之下，即当前条目、它的两个坐标以及保存它们的集合。
<!--ja-->
**構成** (`towerUp`{.Agda}) 上向きの節は、現在の項目が `E`{.Agda} に後続をもつことを述べる。`E`{.Agda} の要素で、`bothEx`{.Agda} によって数項と集合に分けられ、`upBody`{.Agda} を満たすものである。論理式は四つの束縛子の下にあり、それらは現在の項目、その二つの座標、それらを保持する集合である。
<!--/-->

```agda
towerUp : ∀ {m} → Fin m → Fin m → Formula S (4 + m)
towerUp E w = ∃̇∈ (var (sh 4 E)) (bothEx i0 (upBody w))
```

<!--en-->
**Construction** (`towerDown`{.Agda}) The downward clause is a disjunction. Either the entry is the base entry: its numeral equals the numeral zero held at the position `N0`{.Agda}, and its set satisfies `sglEmpty`{.Agda}. Or some entry of `E`{.Agda}, split by `bothEx`{.Agda}, satisfies `downBody`{.Agda}, so it is a predecessor. This is what supports the reading of the tower by membership induction on the numeral.
<!--zh-->
**构造** (`towerDown`{.Agda}) 向下的子句是一个析取。要么该条目是基条目：它的数码等于位置 `N0`{.Agda} 处保存的数码零，它的集合满足 `sglEmpty`{.Agda}。要么 `E`{.Agda} 的某个条目满足 `downBody`{.Agda}，即它是一个前驱，这个条目由 `bothEx`{.Agda} 拆开。这使得可以沿数码作成员关系归纳来读取塔。
<!--ja-->
**構成** (`towerDown`{.Agda}) 下向きの節は選言である。項目が基底の項目であるか、すなわちその数項が位置 `N0`{.Agda} に保持された数項の零に等しく、その集合が `sglEmpty`{.Agda} を満たすか、そうでなければ、`E`{.Agda} のある項目 (`bothEx`{.Agda} で分ける) が `downBody`{.Agda} を満たし、前者である。これにより、数項についての所属帰納法で塔を読むことができる。
<!--/-->

```agda
towerDown : ∀ {m} → Fin m → Fin m → Fin m → Formula S (4 + m)
towerDown E w N0 =
    ((var i1 ≐ var (sh 4 N0)) ∧̇ sglEmpty i0)
  ∨̇ ∃̇∈ (var (sh 4 E)) (bothEx i0 (downBody w))
```

<!--en-->
**Construction** (`towerAt`{.Agda}) The description of the tower conjoins three conditions on the pair members of `E`{.Agda}. A base pair exists: an entry that `sndEx`{.Agda} splits as the numeral zero held at `N0`{.Agda} with a set satisfying `sglEmpty`{.Agda}. Every pair has an upward successor, by `towerUp`{.Agda}. And every pair is the base pair or has a predecessor, by `towerDown`{.Agda}. The formula speaks only of members that are pairs. It does not exclude other members of `E`{.Agda}, so it identifies the pair members of any satisfying set with the standard entries, which the next sections prove, and it does not say that `E`{.Agda} is the constructed tower.
<!--zh-->
**构造** (`towerAt`{.Agda}) 塔的描述合取 `E`{.Agda} 的有序对成员上的三个条件。基有序对存在：一个条目被 `sndEx`{.Agda} 拆成位置 `N0`{.Agda} 处保存的数码零与一个满足 `sglEmpty`{.Agda} 的集合。每个有序对在 `towerUp`{.Agda} 的意义下有向上的后继。每个有序对要么是基有序对，要么在 `towerDown`{.Agda} 的意义下有前驱。公式只谈论是有序对的成员。它不排除 `E`{.Agda} 的其他成员，所以它所确定的是：任何满足它的集合，其有序对成员就是标准条目，这在后面的几节中证明；它并不说 `E`{.Agda} 就是所构造的塔。
<!--ja-->
**構成** (`towerAt`{.Agda}) 塔の記述は、`E`{.Agda} の対である要素に関する三つの条件の連言である。基底の対が存在する。`sndEx`{.Agda} が、位置 `N0`{.Agda} に保持された数項の零と、`sglEmpty`{.Agda} を満たす集合に分ける項目である。各対は `towerUp`{.Agda} の意味で上向きの後続をもつ。各対は基底の対であるか、`towerDown`{.Agda} の意味で前者をもつ。論理式は対である要素だけを論じる。`E`{.Agda} の他の要素を排除しないので、これが定めるのは、これを満たす任意の集合の対である要素が標準の項目であることであり、それは次の節以降で証明する。`E`{.Agda} が構成された塔であるとは述べない。
<!--/-->

```agda
opaque
  towerAt : ∀ {m} → Fin m → Fin m → Fin m → Formula S m
```

<!--en-->
The definition is opaque, so satisfying the formula at a concrete environment does not evaluate its body; only the readings below unfold it.
<!--zh-->
该定义是不透明的，所以在具体环境中满足这条公式时不会求值其主体；只有下面的读法展开它。
<!--ja-->
この定義は不透明なので、具体的な環境で論理式を充足するときに本体は評価されない。それを展開するのは以下の読み方だけである。
<!--/-->

```agda
  towerAt E w N0 =
      ∃̇∈ (var E) (sndEx i0 (sh 1 N0) (sglEmpty i0))
    ∧̇ ( ∀̇∈ (var E) (bothAll i0 (towerUp E w))
      ∧̇ ∀̇∈ (var E) (bothAll i0 (towerDown E w N0)) )
```

<!--en-->
The readings below unfold the opaque definition of `towerAt`{.Agda}. They state the three conditions as they are used later: the base clause, the upward clause and the downward clause, each a satisfaction in the same environment.
<!--zh-->
下面的读法展开 `towerAt`{.Agda} 的不透明定义。它们按后面使用的形式陈述三个条件：基子句、向上子句与向下子句，每一个都是同一环境中的满足关系。
<!--ja-->
以下の読み方は `towerAt`{.Agda} の不透明な定義を展開する。それらは三つの条件を後で使われる形で述べる。基底の節、上向きの節、下向きの節であり、どれも同じ環境での充足である。
<!--/-->

```agda
opaque
  unfolding towerAt
```

<!--en-->
**Theorem** (`towerAt-out`{.Agda}) A satisfaction of `towerAt E w N0`{.Agda} in an environment `γ`{.Agda} gives the three clauses in `γ`{.Agda}: the base clause, the upward clause and the downward clause.
<!--zh-->
**定理** (`towerAt-out`{.Agda}) 环境 `γ`{.Agda} 中 `towerAt E w N0`{.Agda} 的满足给出 `γ`{.Agda} 中的三个子句：基子句、向上子句与向下子句。
<!--ja-->
**定理** (`towerAt-out`{.Agda}) 環境 `γ`{.Agda} での `towerAt E w N0`{.Agda} の充足は、`γ`{.Agda} での三つの節、すなわち基底の節、上向きの節、下向きの節を与える。
<!--/-->

```agda
  towerAt-out : ∀ {m} (E w N0 : Fin m) (γ : Vec S m) → ⟨ γ ⊨̃ towerAt E w N0 ⟩♯
              → ⟨ γ ⊨̃ ∃̇∈ (var E) (sndEx i0 (sh 1 N0) (sglEmpty i0)) ⟩♯
              × (⟨ γ ⊨̃ ∀̇∈ (var E) (bothAll i0 (towerUp E w)) ⟩♯
              × ⟨ γ ⊨̃ ∀̇∈ (var E) (bothAll i0 (towerDown E w N0)) ⟩♯)
```

<!--en-->
**Proof** Satisfaction of a conjunction is the product of the satisfactions of its conjuncts, so the hypothesis already is the triple.
<!--zh-->
**证明** 合取的满足就是各合取项的满足之积，所以假设本身就是这个三元组。
<!--ja-->
**証明** 連言の充足は各連言項の充足の積なので、仮定がそのままこの三つ組である。
<!--/-->

```agda
  towerAt-out E w N0 γ h = h
```

<!--en-->
**Theorem** (`towerAt-in`{.Agda}) Conversely, the three clauses in an environment `γ`{.Agda} give a satisfaction of `towerAt E w N0`{.Agda} in `γ`{.Agda}.
<!--zh-->
**定理** (`towerAt-in`{.Agda}) 反过来，环境 `γ`{.Agda} 中的三个子句给出 `γ`{.Agda} 中 `towerAt E w N0`{.Agda} 的满足。
<!--ja-->
**定理** (`towerAt-in`{.Agda}) 逆に、環境 `γ`{.Agda} での三つの節は、`γ`{.Agda} での `towerAt E w N0`{.Agda} の充足を与える。
<!--/-->

```agda
  towerAt-in : ∀ {m} (E w N0 : Fin m) (γ : Vec S m)
             → ⟨ γ ⊨̃ ∃̇∈ (var E) (sndEx i0 (sh 1 N0) (sglEmpty i0)) ⟩♯
             → ⟨ γ ⊨̃ ∀̇∈ (var E) (bothAll i0 (towerUp E w)) ⟩♯
             → ⟨ γ ⊨̃ ∀̇∈ (var E) (bothAll i0 (towerDown E w N0)) ⟩♯
             → ⟨ γ ⊨̃ towerAt E w N0 ⟩♯
```

<!--en-->
**Proof** The triple of the three clauses is the satisfaction of the conjunction.
<!--zh-->
**证明** 三个子句组成的三元组就是合取的满足。
<!--ja-->
**証明** 三つの節の三つ組が、そのまま連言の充足である。
<!--/-->

```agda
  towerAt-in E w N0 γ hb hu hd = hb , (hu , hd)
```

<!--en-->
**Theorem** (`Δ₀-towerAt`{.Agda}) The description is a Δ₀ formula. The proof is a computation: `checkΔ₀`{.Agda} traverses `towerAt E w N0`{.Agda} and finds only bounded quantifiers. The certificate speaks of the shape of the formula and nothing else. That the formula describes the tower is the content of the reading lemmas below.
<!--zh-->
**定理** (`Δ₀-towerAt`{.Agda}) 这个描述是 Δ₀ 公式。证明是一次计算：`checkΔ₀`{.Agda} 遍历 `towerAt E w N0`{.Agda}，只发现有界量词。这个证书只涉及公式的形状，别无其他。公式描述了塔，则是下面各个读取引理的内容。
<!--ja-->
**定理** (`Δ₀-towerAt`{.Agda}) この記述は Δ₀ 論理式である。証明は計算であり、`checkΔ₀`{.Agda} が `towerAt E w N0`{.Agda} をたどり、有界量化子しか見つけない。この証明書は論理式の形についてのみ述べる。論理式が塔を記述することは、以下の読み取りの補題の内容である。
<!--/-->

```agda
  Δ₀-towerAt : ∀ {m} (E w N0 : Fin m) → Δ₀ (towerAt E w N0)
  Δ₀-towerAt E w N0 = checkΔ₀ (towerAt E w N0) tt
```

<!--en-->
## Environment sets of length zero and of successor length

The tower begins with the environment set of length zero and advances by one length at a time. The module `EnvFacts`{.Agda} collects what we need to know about the two kinds of set. There is exactly one environment of length zero, the empty graph, so `envSet W 0`{.Agda} is the singleton of the empty set. And a member of `envSet W (suc k)`{.Agda} is the graph of a value from `W`{.Agda} placed in front of an environment of length `k`{.Agda}. The facts are about the constructed sets. The formulas `sglEmpty`{.Agda} and `consImage`{.Agda} are tied to them in the sections that follow.
<!--zh-->
## 长度为零与后继长度的环境集

塔从长度为零的环境集开始，每次前进一个长度。模块 `EnvFacts`{.Agda} 汇集我们需要知道的关于这两类集合的事实。长度为零的环境恰有一个，即空图，所以 `envSet W 0`{.Agda} 是空集的单元素集。而 `envSet W (suc k)`{.Agda} 的成员，是把 `W`{.Agda} 的一个取值放在长度为 `k`{.Agda} 的环境之前所得的图。这些事实是关于所构造的集合的。公式 `sglEmpty`{.Agda} 与 `consImage`{.Agda} 如何与它们联系，见后面几节。
<!--ja-->
## 長さ 0 の環境集合と後者の長さの環境集合

塔は長さ 0 の環境集合から始まり、長さを一つずつ進む。モジュール `EnvFacts`{.Agda} は、この二種類の集合について知るべきことを集める。長さ 0 の環境はちょうど一つ、空のグラフなので、`envSet W 0`{.Agda} は空集合の一元集合である。そして `envSet W (suc k)`{.Agda} の要素は、長さ `k`{.Agda} の環境の前に `W`{.Agda} の値を置いたもののグラフである。これらの事実は構成された集合についてのものである。論理式 `sglEmpty`{.Agda} と `consImage`{.Agda} をそれらに結びつけるのは、以後の節である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module EnvFacts (W : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`ι`{.Agda}) The embedding `ι`{.Agda} presents a member of `W`{.Agda} as a set of the hierarchy. An environment of length `k`{.Agda} is then an element of `Ix W k`{.Agda}, a function from `Fin k`{.Agda} to the presented members, and its graph uses the images under `ι`{.Agda}.
<!--zh-->
**构造** (`ι`{.Agda}) 嵌入 `ι`{.Agda} 把 `W`{.Agda} 的成员呈现为[层级]{.term-ref #hierarchy}中的集合。于是，长度为 `k`{.Agda} 的环境是 `Ix W k`{.Agda} 的元素，即从 `Fin k`{.Agda} 到被呈现成员的函数，它的图使用 `ι`{.Agda} 下的像。
<!--ja-->
**構成** (`ι`{.Agda}) 埋め込み `ι`{.Agda} は `W`{.Agda} の要素を階層の集合として表す。すると長さ `k`{.Agda} の環境は `Ix W k`{.Agda} の要素、すなわち `Fin k`{.Agda} から表された要素への関数であり、そのグラフは `ι`{.Agda} による像を使う。
<!--/-->

```agda
  private
    ι : ⟪ W .fst ⟫ → V♯
    ι = ⟪ W .fst ⟫↪
```

<!--en-->
**Construction** (`g0`{.Agda}) The environment of length zero. A function out of the empty type `Fin 0`{.Agda} is given by its impossible cases.
<!--zh-->
**构造** (`g0`{.Agda}) 长度为零的环境。从空类型 `Fin 0`{.Agda} 出发的函数由它的不可能情形给出。
<!--ja-->
**構成** (`g0`{.Agda}) 長さ 0 の環境。空型 `Fin 0`{.Agda} からの関数は、その不可能な場合によって与えられる。
<!--/-->

```agda
    g0 : Ix W 0
    g0 ()
```

<!--en-->
**Lemma** (`noMembers→env0`{.Agda}) A set with no members is the graph of the environment of length zero. By extensionality it suffices to compare members, and neither side has any: the left side by hypothesis, the right side because its index type `Fin 0`{.Agda} is empty, which `recEmpty`{.Agda} turns into a contradiction.
<!--zh-->
**引理** (`noMembers→env0`{.Agda}) 没有成员的集合是长度为零的环境的图。由外延性只需比较成员，而两边都没有成员：左边由假设，右边因为它的下标类型 `Fin 0`{.Agda} 为空，`recEmpty`{.Agda} 把这一点变成矛盾。
<!--ja-->
**補題** (`noMembers→env0`{.Agda}) 要素をもたない集合は、長さ 0 の環境のグラフである。外延性により要素を比べればよく、どちらの側も要素をもたない。左側は仮定により、右側は添字型 `Fin 0`{.Agda} が空であることにより、そうである。`Fin 0`{.Agda} が空であることは `recEmpty`{.Agda} が矛盾に変える。
<!--/-->

```agda
  noMembers→env0 : (z : V♯) → ((y : V♯) → y ∈ᵗ z → ⊥₀) → z ≡ (envS W g0) .fst
  noMembers→env0 z k = extensionality z ((envS W g0) .fst)
    (λ y hy → ⊥₀-rec (k y hy))
    (λ y hy → ⊥₀-rec (recEmpty (λ { (lift () , _) }) hy))
```

<!--en-->
**Lemma** (`envAny0-noMembers`{.Agda}) Conversely, the graph of any environment of length zero has no members. A member would be the pair of an index in `Fin 0`{.Agda} with a value, and `Fin 0`{.Agda} has no elements.
<!--zh-->
**引理** (`envAny0-noMembers`{.Agda}) 反过来，任何长度为零的环境的图都没有成员。成员会是 `Fin 0`{.Agda} 的一个下标与一个取值的对，而 `Fin 0`{.Agda} 没有元素。
<!--ja-->
**補題** (`envAny0-noMembers`{.Agda}) 逆に、長さ 0 の任意の環境のグラフは要素をもたない。要素があれば、それは `Fin 0`{.Agda} の添字と値の対になるが、`Fin 0`{.Agda} には元がない。
<!--/-->

```agda
  envAny0-noMembers : (g : Ix W 0) (y : V♯) → y ∈ᵗ (envS W g) .fst → ⊥₀
  envAny0-noMembers g y = recEmpty (λ { (lift () , _) })
```

<!--en-->
**Lemma** (`envSet0-out`{.Agda}) Every member of `envSet W 0`{.Agda} has no members. By `envSet-out`{.Agda}, a member is merely the graph of an environment of length zero, and `recEmpty`{.Agda} eliminates this sheaf existential into the empty type, using `envAny0-noMembers`{.Agda}.
<!--zh-->
**引理** (`envSet0-out`{.Agda}) `envSet W 0`{.Agda} 的每个成员都没有成员。由 `envSet-out`{.Agda}，成员仅仅是长度为零的某个环境的图，`recEmpty`{.Agda} 利用 `envAny0-noMembers`{.Agda}，把这个层化存在量化消去到空类型。
<!--ja-->
**補題** (`envSet0-out`{.Agda}) `envSet W 0`{.Agda} の各要素は要素をもたない。`envSet-out`{.Agda} により、要素は長さ 0 のある環境のグラフであり、`recEmpty`{.Agda} が `envAny0-noMembers`{.Agda} を使って、この層化存在量化を空型へ除去する。
<!--/-->

```agda
  envSet0-out : (z : V♯) → z ∈ᵗ (envSet W 0) .fst
              → (y : V♯) → y ∈ᵗ z → ⊥₀
  envSet0-out z hz y hy = recEmpty
    (λ { (g , e) → envAny0-noMembers g y (subst (λ u → y ∈ᵗ u) e hy) })
    (envSet-out W 0 (down (envSet W 0) z hz) hz)
```

<!--en-->
**Lemma** (`envSet0-in`{.Agda}) Conversely, every set without members belongs to `envSet W 0`{.Agda}. Such a set is the graph of `g0`{.Agda} by `noMembers→env0`{.Agda}, and that graph belongs to the environment set by `envSet-in`{.Agda}.
<!--zh-->
**引理** (`envSet0-in`{.Agda}) 反过来，每个没有成员的集合都属于 `envSet W 0`{.Agda}。这样的集合由 `noMembers→env0`{.Agda} 是 `g0`{.Agda} 的图，而这个图由 `envSet-in`{.Agda} 属于该环境集。
<!--ja-->
**補題** (`envSet0-in`{.Agda}) 逆に、要素をもたない各集合は `envSet W 0`{.Agda} に属する。そのような集合は `noMembers→env0`{.Agda} により `g0`{.Agda} のグラフであり、そのグラフは `envSet-in`{.Agda} により環境集合に属する。
<!--/-->

```agda
  envSet0-in : (z : V♯) → ((y : V♯) → y ∈ᵗ z → ⊥₀) → z ∈ᵗ (envSet W 0) .fst
  envSet0-in z k = subst (λ u → u ∈ᵗ (envSet W 0) .fst) (sym (noMembers→env0 z k)) (envSet-in W g0)
```

<!--en-->
**Lemma** (`cons-env`{.Agda}) The coding of environments agrees with cons. Prepending the presented value `ι q`{.Agda} to the images `λ i → ι (g i)`{.Agda} and taking the graph gives the graph of the environment `cons q g`{.Agda} of indices. The two functions agree at every position by computation, so `funExt`{.Agda} and `cong env`{.Agda} give the equation.
<!--zh-->
**引理** (`cons-env`{.Agda}) 环境的编码与 cons 相容。把被呈现的取值 `ι q`{.Agda} 放在像 `λ i → ι (g i)`{.Agda} 之前再取图，得到下标环境 `cons q g`{.Agda} 的图。两个函数在每个位置按计算一致，所以 `funExt`{.Agda} 与 `cong env`{.Agda} 给出这个等式。
<!--ja-->
**補題** (`cons-env`{.Agda}) 環境の符号化は cons と整合する。表された値 `ι q`{.Agda} を像 `λ i → ι (g i)`{.Agda} の前に置いてグラフを取ると、添字の環境 `cons q g`{.Agda} のグラフが得られる。二つの関数はすべての位置で計算によって一致するので、`funExt`{.Agda} と `cong env`{.Agda} が等式を与える。
<!--/-->

```agda
  cons-env : (q : ⟪ W .fst ⟫) {k : ℕ} (g : Ix W k)
           → env (cons (ι q) (λ i → ι (g i))) ≡ (envS W (cons q g)) .fst
  cons-env q g = cong env (funExt (λ { zero → refl ; (suc i) → refl }))
```

<!--en-->
**Lemma** (`envCons∈`{.Agda}) Every value of `W`{.Agda} extends every environment of length `k`{.Agda} to one of length `suc k`{.Agda}: for `x`{.Agda} in `W`{.Agda} and `g : Ix W k`{.Agda}, the graph of `cons x (λ i → ι (g i))`{.Agda} belongs to `envSet W (suc k)`{.Agda}.
<!--zh-->
**引理** (`envCons∈`{.Agda}) `W`{.Agda} 的每个取值都把每个长度为 `k`{.Agda} 的环境扩张为长度 `suc k`{.Agda} 的环境：对 `W`{.Agda} 中的 `x`{.Agda} 和 `g : Ix W k`{.Agda}，`cons x (λ i → ι (g i))`{.Agda} 的图属于 `envSet W (suc k)`{.Agda}。
<!--ja-->
**補題** (`envCons∈`{.Agda}) `W`{.Agda} の各値は、長さ `k`{.Agda} の各環境を長さ `suc k`{.Agda} の環境へ拡張する。`W`{.Agda} の `x`{.Agda} と `g : Ix W k`{.Agda} について、`cons x (λ i → ι (g i))`{.Agda} のグラフは `envSet W (suc k)`{.Agda} に属する。
<!--/-->

```agda
  envCons∈ : {k : ℕ} (x : V♯) → x ∈ᵗ W .fst → (g : Ix W k)
           → env (cons x (λ i → ι (g i))) ∈ᵗ (envSet W (suc k)) .fst
```

<!--en-->
**Proof** The value `x`{.Agda} is presented by an index `fib .fst`{.Agda}, and `cons-env`{.Agda} identifies the graph with the graph of `cons (fib .fst) g`{.Agda}. That graph belongs to the environment set by `envSet-in`{.Agda}, and we transport along the identification.
<!--zh-->
**证明** 取值 `x`{.Agda} 由下标 `fib .fst`{.Agda} 呈现，`cons-env`{.Agda} 把该图等同于 `cons (fib .fst) g`{.Agda} 的图。这个图由 `envSet-in`{.Agda} 属于该环境集，我们沿这个等同搬运。
<!--ja-->
**証明** 値 `x`{.Agda} は添字 `fib .fst`{.Agda} で表され、`cons-env`{.Agda} がこのグラフを `cons (fib .fst) g`{.Agda} のグラフと同一視する。そのグラフは `envSet-in`{.Agda} により環境集合に属し、この同一視に沿って輸送する。
<!--/-->

```agda
  envCons∈ {k} x x∈ g =
    subst (λ u → u ∈ᵗ (envSet W (suc k)) .fst)
      (sym (cong (λ v → env (cons v (λ i → ι (g i)))) (sym (fib .snd)) ∙ cons-env (fib .fst) g))
      (envSet-in W (cons (fib .fst) g))
    where
```

<!--en-->
The presenting index comes from the membership of `x`{.Agda} in `W`{.Agda} by the fibre of the presentation, `∈-asFiber`{.Agda}.
<!--zh-->
呈现的下标由 `x`{.Agda} 属于 `W`{.Agda} 经呈现的纤维 `∈-asFiber`{.Agda} 得到。
<!--ja-->
表す添字は、`x`{.Agda} が `W`{.Agda} に属することから、表示のファイバー `∈-asFiber`{.Agda} によって得られる。
<!--/-->

```agda
    fib : Σ[ q ∶ ⟪ W .fst ⟫ ] (ι q ≡ x)
    fib = ∈-asFiber {z = x} {v = W .fst} x∈
```

<!--en-->
**Lemma** (`envSuc-in`{.Agda}) The same fact for constructible sets: if `e'`{.Agda} has the underlying set of the graph of `cons x (λ i → ι (g i))`{.Agda}, then `e'`{.Agda} belongs to `envSet W (suc k)`{.Agda}. The proof transports `envCons∈`{.Agda} along the given identification.
<!--zh-->
**引理** (`envSuc-in`{.Agda}) 同一事实对可构造集合的版本：若 `e'`{.Agda} 的[底层]{.gloss}集合是 `cons x (λ i → ι (g i))`{.Agda} 的图，则 `e'`{.Agda} 属于 `envSet W (suc k)`{.Agda}。证明沿所给的等同搬运 `envCons∈`{.Agda}。
<!--ja-->
**補題** (`envSuc-in`{.Agda}) 構成可能集合についての同じ事実。`e'`{.Agda} の基礎集合が `cons x (λ i → ι (g i))`{.Agda} のグラフなら、`e'`{.Agda} は `envSet W (suc k)`{.Agda} に属する。証明は、与えられた同一視に沿って `envCons∈`{.Agda} を輸送する。
<!--/-->

```agda
  envSuc-in : {k : ℕ} (x e' : S) → x .fst ∈ᵗ W .fst → (g : Ix W k)
            → e' .fst ≡ env (cons (x .fst) (λ i → ι (g i)))
            → e' .fst ∈ᵗ (envSet W (suc k)) .fst
  envSuc-in {k} x e' x∈ g qe' =
    subst (λ u → u ∈ᵗ (envSet W (suc k)) .fst) (sym qe') (envCons∈ (x .fst) x∈ g)
```

<!--en-->
**Lemma** (`env-split`{.Agda}) An environment of length `suc k`{.Agda} splits into a head and a tail. The graph of `g'`{.Agda} equals the graph of the function whose value at zero is the head `ι (g' zero)`{.Agda} and whose value at `suc i`{.Agda} is `ι (g' (suc i))`{.Agda}. The two functions agree at every position by computation.
<!--zh-->
**引理** (`env-split`{.Agda}) 长度为 `suc k`{.Agda} 的环境分成头和尾。`g'`{.Agda} 的图等于这样一个函数的图：它在零处的值是头 `ι (g' zero)`{.Agda}，在 `suc i`{.Agda} 处的值是 `ι (g' (suc i))`{.Agda}。两个函数在每个位置按计算一致。
<!--ja-->
**補題** (`env-split`{.Agda}) 長さ `suc k`{.Agda} の環境は頭と尾に分かれる。`g'`{.Agda} のグラフは、零での値が頭 `ι (g' zero)`{.Agda}、`suc i`{.Agda} での値が `ι (g' (suc i))`{.Agda} である関数のグラフに等しい。二つの関数はすべての位置で計算によって一致する。
<!--/-->

```agda
  env-split : {k : ℕ} (g' : Ix W (suc k))
            → (envS W g') .fst ≡ env (cons (ι (g' zero)) (λ i → ι (g' (suc i))))
  env-split g' = cong env (funExt (λ { zero → refl ; (suc i) → refl }))
```

<!--en-->
**Lemma** (`envSuc-out`{.Agda}) Reading a member of `envSet W (suc k)`{.Agda} outward gives its head and tail, but only as a sheaf existential: there merely exist an index `q`{.Agda} presenting a value, a tail `g : Ix W k`{.Agda}, and an equation of `e'`{.Agda} with the graph of their cons.
<!--zh-->
**引理** (`envSuc-out`{.Agda}) 向外读取 `envSet W (suc k)`{.Agda} 的成员，得到它的头和尾，但只是层化存在量化：仅仅存在一个呈现某个取值的下标 `q`{.Agda}、一个尾 `g : Ix W k`{.Agda}，以及 `e'`{.Agda} 与它们的 cons 的图相等的等式。
<!--ja-->
**補題** (`envSuc-out`{.Agda}) `envSet W (suc k)`{.Agda} の要素を外向きに読むと頭と尾が得られるが、層化存在量化の形でしか得られない。値を表す添字 `q`{.Agda}、尾 `g : Ix W k`{.Agda}、そして `e'`{.Agda} がそれらの cons のグラフに等しいという等式が存在する。
<!--/-->

```agda
  envSuc-out : {k : ℕ} (e' : S) → e' .fst ∈ᵗ (envSet W (suc k)) .fst
             → ∥ Σ[ q ∶ ⟪ W .fst ⟫ ] Σ[ g ∶ Ix W k ]
                  (e' .fst ≡ env (cons (ι q) (λ i → ι (g i)))) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The outward reading `envSet-out`{.Agda} gives a sheaf existential of a full environment `g'`{.Agda}, and `map♯`{.Agda} splits it by `env-split`{.Agda} into the head index `g' zero`{.Agda} and the tail `λ i → g' (suc i)`{.Agda}.
<!--zh-->
**证明** 向外读取 `envSet-out`{.Agda} 给出关于完整环境 `g'`{.Agda} 的层化存在量化，`map♯`{.Agda} 用 `env-split`{.Agda} 把它拆成头下标 `g' zero`{.Agda} 与尾 `λ i → g' (suc i)`{.Agda}。
<!--ja-->
**証明** 外向きの読み取り `envSet-out`{.Agda} は完全な環境 `g'`{.Agda} についての層化存在量化を与え、`map♯`{.Agda} が `env-split`{.Agda} によってそれを頭の添字 `g' zero`{.Agda} と尾 `λ i → g' (suc i)`{.Agda} に分ける。
<!--/-->

```agda
  envSuc-out {k} e' h = map♯
    (λ { (g' , e) → g' zero , (λ i → g' (suc i)) , (e ∙ env-split g') })
    (envSet-out W (suc k) e' h)
```

</div>
</details>

<!--en-->
## Reading the cons image

The formula `consImage`{.Agda} describes the step from length `k`{.Agda} to length `suc k`{.Agda} using bounded quantifiers only. We show that it is faithful. If the position `F`{.Agda} holds the environment set of length `k`{.Agda}, then a set `F'`{.Agda} satisfies the formula exactly when it is the environment set of length `suc k`{.Agda}. The module `ConsImageRead`{.Agda} fixes an environment `γ`{.Agda} that holds the three sets `F'`{.Agda}, `F`{.Agda} and `w`{.Agda} at the given positions, a constructible set `W`{.Agda}, and the assumption `qw`{.Agda} that the position `w`{.Agda} holds `W`{.Agda}.
<!--zh-->
## 读取 cons 像

公式 `consImage`{.Agda} 只用有界量词描述从长度 `k`{.Agda} 到长度 `suc k`{.Agda} 的一步。我们证明它是忠实的：如果位置 `F`{.Agda} 保存长度为 `k`{.Agda} 的环境集，那么集合 `F'`{.Agda} 满足这条公式，当且仅当它是长度为 `suc k`{.Agda} 的环境集。模块 `ConsImageRead`{.Agda} 固定一个环境 `γ`{.Agda}，它在给定位置保存三个集合 `F'`{.Agda}、`F`{.Agda} 和 `w`{.Agda}；固定一个可构造集合 `W`{.Agda}；并固定假设 `qw`{.Agda}，即位置 `w`{.Agda} 保存 `W`{.Agda}。
<!--ja-->
## cons 像を読む

論理式 `consImage`{.Agda} は、長さ `k`{.Agda} から長さ `suc k`{.Agda} への一歩を、有界量化子だけで記述する。これが忠実であることを示す。位置 `F`{.Agda} が長さ `k`{.Agda} の環境集合を保持するなら、集合 `F'`{.Agda} がこの論理式を満たすことは、それが長さ `suc k`{.Agda} の環境集合であることと同値である。モジュール `ConsImageRead`{.Agda} は、与えられた位置に三つの集合 `F'`{.Agda}、`F`{.Agda}、`w`{.Agda} を保持する環境 `γ`{.Agda}、構成可能集合 `W`{.Agda}、そして位置 `w`{.Agda} が `W`{.Agda} を保持するという仮定 `qw`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module ConsImageRead {m : ℕ} (F' F w : Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module opens the facts of the preceding section, which are about the same set `W`{.Agda}.
<!--zh-->
这个模块打开上一节的事实，它们讨论的是同一个集合 `W`{.Agda}。
<!--ja-->
このモジュールは前の節の事実を開く。それらは同じ集合 `W`{.Agda} についてのものである。
<!--/-->

```agda
  open EnvFacts W
```

<!--en-->
The embedding `ι`{.Agda} is named again, so that each value of `W`{.Agda} can be presented as a set of the hierarchy where the coding needs it.
<!--zh-->
嵌入 `ι`{.Agda} 再次命名，使 `W`{.Agda} 的每个取值在编码需要时都可以呈现为[层级]{.term-ref #hierarchy}中的集合。
<!--ja-->
埋め込み `ι`{.Agda} を改めて名づけ、符号化が必要とするところで `W`{.Agda} の各値を階層の集合として表せるようにする。
<!--/-->

```agda
  private
    ι : ⟪ W .fst ⟫ → V♯
    ι = ⟪ W .fst ⟫↪
```

<!--en-->
Each presented value belongs to `W`{.Agda}, by the presentation of `W`{.Agda} by its own members, `member`{.Agda}.
<!--zh-->
每个被呈现的取值都属于 `W`{.Agda}，这由 `W`{.Agda} 被它自己的成员所呈现的事实 `member`{.Agda} 给出。
<!--ja-->
表された各値は、`W`{.Agda} をその要素自身で表すこと `member`{.Agda} により `W`{.Agda} に属する。
<!--/-->

```agda
    ι∈' : (q : ⟪ W .fst ⟫) → ι q ∈ᵗ W .fst
    ι∈' q = member (W .fst) q
```

<!--en-->
**Lemma** (`consImage-out`{.Agda}) If the position `F`{.Agda} holds `envSet W k`{.Agda} and `consImage F' F w`{.Agda} is satisfied, then the position `F'`{.Agda} holds `envSet W (suc k)`{.Agda}.
<!--zh-->
**引理** (`consImage-out`{.Agda}) 若位置 `F`{.Agda} 保存 `envSet W k`{.Agda}，且 `consImage F' F w`{.Agda} 被满足，则位置 `F'`{.Agda} 保存 `envSet W (suc k)`{.Agda}。
<!--ja-->
**補題** (`consImage-out`{.Agda}) 位置 `F`{.Agda} が `envSet W k`{.Agda} を保持し、`consImage F' F w`{.Agda} が充足されるなら、位置 `F'`{.Agda} は `envSet W (suc k)`{.Agda} を保持する。
<!--/-->

```agda
  consImage-out : (k : ℕ) → (lookup F γ) .fst ≡ (envSet W k) .fst
                → ⟨ γ ⊨̃ consImage F' F w ⟩♯ → (lookup F' γ) .fst ≡ (envSet W (suc k)) .fst
```

<!--en-->
**Proof** The hypothesis is the pair of the two conjuncts `h1`{.Agda} and `h2`{.Agda} of `consImage`{.Agda}. By extensionality we compare members in the two directions, `fwd`{.Agda} and `bwd`{.Agda}.
<!--zh-->
**证明** 假设是 `consImage`{.Agda} 的两个合取项 `h1`{.Agda} 与 `h2`{.Agda} 所成的对。由外延性，我们在两个方向 `fwd`{.Agda} 与 `bwd`{.Agda} 上比较成员。
<!--ja-->
**証明** 仮定は `consImage`{.Agda} の二つの連言項 `h1`{.Agda} と `h2`{.Agda} の対である。外延性により、二つの向き `fwd`{.Agda} と `bwd`{.Agda} で要素を比べる。
<!--/-->

```agda
  consImage-out k qF (h1 , h2) = extensionality ((lookup F' γ) .fst) ((envSet W (suc k)) .fst) fwd bwd
    where
```

<!--en-->
In the forward direction, a member `z`{.Agda} of `F'`{.Agda} must belong to the environment set of length `suc k`{.Agda}.
<!--zh-->
正向时，`F'`{.Agda} 的成员 `z`{.Agda} 必须属于长度为 `suc k`{.Agda} 的环境集。
<!--ja-->
順方向では、`F'`{.Agda} の要素 `z`{.Agda} が長さ `suc k`{.Agda} の環境集合に属さなければならない。
<!--/-->

```agda
    fwd : (z : V♯) → z ∈ᵗ (lookup F' γ) .fst → z ∈ᵗ (envSet W (suc k)) .fst
```

<!--en-->
The first conjunct `h1`{.Agda} makes `z`{.Agda} merely a cons of some value `x`{.Agda} in `w`{.Agda} onto some member `e`{.Agda} of `F`{.Agda}. The goal is a membership, hence a null proposition, so `recΩ`{.Agda} opens these sheaf existentials one after another. The third existential, the environment `g`{.Agda}, will come from `e`{.Agda}.
<!--zh-->
第一个合取项 `h1`{.Agda} 使 `z`{.Agda} 仅仅是 `w`{.Agda} 的某个取值 `x`{.Agda} 加在 `F`{.Agda} 的某个成员 `e`{.Agda} 之前所得的 cons。目标是成员关系，因而是零化命题，所以 `recΩ`{.Agda} 可以逐个打开这些层化存在量化。第三个存在量化，即环境 `g`{.Agda}，将从 `e`{.Agda} 得到。
<!--ja-->
第一の連言項 `h1`{.Agda} により、`z`{.Agda} は `w`{.Agda} のある値 `x`{.Agda} を `F`{.Agda} のある要素 `e`{.Agda} に付けた cons である。目標は所属で零化命題なので、`recΩ`{.Agda} がこれらの層化存在量化を順に開く。第三の存在量化、すなわち環境 `g`{.Agda} は `e`{.Agda} から得られる。
<!--/-->

```agda
    fwd z hz = recΩ (z ∈ (envSet W (suc k)) .fst)
      (λ { (x , (x∈ , hx)) → recΩ (z ∈ (envSet W (suc k)) .fst)
        (λ { (e , (e∈ , hc)) → recΩ (z ∈ (envSet W (suc k)) .fst)
```

<!--en-->
In the innermost case, the adequacy theorem `consAtL-adequate`{.Agda} identifies `z`{.Agda} with the graph of `cons x (λ i → ι (g i))`{.Agda}, and `envSuc-in`{.Agda} puts it in `envSet W (suc k)`{.Agda}. The value `x`{.Agda} belongs to `W`{.Agda} because the position `w`{.Agda} holds `W`{.Agda}, by `qw`{.Agda}.
<!--zh-->
在最内层，充分性定理 `consAtL-adequate`{.Agda} 把 `z`{.Agda} 等同于 `cons x (λ i → ι (g i))`{.Agda} 的图，`envSuc-in`{.Agda} 再把它放入 `envSet W (suc k)`{.Agda}。取值 `x`{.Agda} 属于 `W`{.Agda}，因为由 `qw`{.Agda}，位置 `w`{.Agda} 保存 `W`{.Agda}。
<!--ja-->
最も内側では、妥当性定理 `consAtL-adequate`{.Agda} が `z`{.Agda} を `cons x (λ i → ι (g i))`{.Agda} のグラフと同一視し、`envSuc-in`{.Agda} がそれを `envSet W (suc k)`{.Agda} に入れる。値 `x`{.Agda} が `W`{.Agda} に属するのは、`qw`{.Agda} により位置 `w`{.Agda} が `W`{.Agda} を保持するからである。
<!--/-->

```agda
          (λ { (g , qe) →
            envSuc-in x zS (subst (λ u → x .fst ∈ᵗ u) qw x∈) g
              (subst ⟨_⟩♯ (consAtL-adequate i2 i1 i0 (e ∷ x ∷ zS ∷ γ) (λ i → ι (g i)) qe) hc) })
```

<!--en-->
The environment `g`{.Agda} comes from `e`{.Agda}. Since `F`{.Agda} holds `envSet W k`{.Agda}, the member `e`{.Agda} is merely the graph of an environment `g`{.Agda}, by `envSet-out`{.Agda}. The outermost existential is `h1`{.Agda} applied to `z`{.Agda}.
<!--zh-->
环境 `g`{.Agda} 来自 `e`{.Agda}。因为 `F`{.Agda} 保存 `envSet W k`{.Agda}，由 `envSet-out`{.Agda}，成员 `e`{.Agda} 仅仅是某个环境 `g`{.Agda} 的图。最外层的存在量化是 `h1`{.Agda} 在 `z`{.Agda} 处的应用。
<!--ja-->
環境 `g`{.Agda} は `e`{.Agda} から得られる。`F`{.Agda} が `envSet W k`{.Agda} を保持するので、`envSet-out`{.Agda} により要素 `e`{.Agda} はある環境 `g`{.Agda} のグラフである。最も外側の存在量化は、`h1`{.Agda} を `z`{.Agda} に適用したものである。
<!--/-->

```agda
          (envSet-out W k e (subst (λ u → e .fst ∈ᵗ u) qF e∈)) })
        hx })
      (h1 zS hz)
      where
```

<!--en-->
The member `z`{.Agda} of `F'`{.Agda} becomes a constructible set `zS`{.Agda} by `down`{.Agda}, since the constructible universe is transitive.
<!--zh-->
`F'`{.Agda} 的成员 `z`{.Agda} 由 `down`{.Agda} 成为可构造集合 `zS`{.Agda}，因为可构造宇宙是传递的。
<!--ja-->
`F'`{.Agda} の要素 `z`{.Agda} は、構成可能宇宙が推移的なので、`down`{.Agda} によって構成可能集合 `zS`{.Agda} になる。
<!--/-->

```agda
      zS : S
      zS = down (lookup F' γ) z hz
```

<!--en-->
In the backward direction, a member `z`{.Agda} of `envSet W (suc k)`{.Agda} must belong to `F'`{.Agda}.
<!--zh-->
反向时，`envSet W (suc k)`{.Agda} 的成员 `z`{.Agda} 必须属于 `F'`{.Agda}。
<!--ja-->
逆方向では、`envSet W (suc k)`{.Agda} の要素 `z`{.Agda} が `F'`{.Agda} に属さなければならない。
<!--/-->

```agda
    bwd : (z : V♯) → z ∈ᵗ (envSet W (suc k)) .fst → z ∈ᵗ (lookup F' γ) .fst
```

<!--en-->
By `envSuc-out`{.Agda}, the member `z`{.Agda} is merely the graph of a cons of a presented value `ι q`{.Agda} onto an environment `g`{.Agda}. The second conjunct `h2`{.Agda} then gives a member `e'`{.Agda} of `F'`{.Agda} that is the corresponding cons. The goal is a membership, so `recΩ`{.Agda} opens both existentials.
<!--zh-->
由 `envSuc-out`{.Agda}，成员 `z`{.Agda} 仅仅是被呈现的取值 `ι q`{.Agda} 加在某个环境 `g`{.Agda} 之前所得 cons 的图。随后第二个合取项 `h2`{.Agda} 给出 `F'`{.Agda} 的一个成员 `e'`{.Agda}，它是对应的 cons。目标是成员关系，所以 `recΩ`{.Agda} 打开这两个存在量化。
<!--ja-->
`envSuc-out`{.Agda} により、要素 `z`{.Agda} は、表された値 `ι q`{.Agda} を環境 `g`{.Agda} に付けた cons のグラフである。続いて第二の連言項 `h2`{.Agda} が、対応する cons である `F'`{.Agda} の要素 `e'`{.Agda} を与える。目標は所属なので、`recΩ`{.Agda} が二つの存在量化を開く。
<!--/-->

```agda
    bwd z hz = recΩ (z ∈ (lookup F' γ) .fst)
      (λ { (q , g , qz) → recΩ (z ∈ (lookup F' γ) .fst)
        (λ { (e' , (e'∈ , hc)) →
```

<!--en-->
By `consAtL-adequate`{.Agda}, the underlying set of `e'`{.Agda} is the graph of that cons, and so is `z`{.Agda}, by `qz`{.Agda}. Hence `z`{.Agda} equals `e'`{.Agda}, and the membership of `e'`{.Agda} in `F'`{.Agda} is transported to `z`{.Agda}.
<!--zh-->
由 `consAtL-adequate`{.Agda}，`e'`{.Agda} 的[底层]{.gloss}集合是该 cons 的图，由 `qz`{.Agda}，`z`{.Agda} 也是。因此 `z`{.Agda} 等于 `e'`{.Agda}，`e'`{.Agda} 属于 `F'`{.Agda} 的证明被搬运到 `z`{.Agda}。
<!--ja-->
`consAtL-adequate`{.Agda} により、`e'`{.Agda} の基礎集合はその cons のグラフであり、`qz`{.Agda} により `z`{.Agda} もそうである。したがって `z`{.Agda} は `e'`{.Agda} に等しく、`e'`{.Agda} の `F'`{.Agda} への所属が `z`{.Agda} へ運ばれる。
<!--/-->

```agda
          subst (λ u → u ∈ᵗ (lookup F' γ) .fst)
            (subst ⟨_⟩♯ (consAtL-adequate i0 i1 i2 (e' ∷ xS q ∷ envS W g ∷ γ) (λ i → ι (g i)) refl) hc
             ∙ sym qz)
            e'∈ })
```

<!--en-->
The arguments of `h2`{.Agda} are the environment `envS W g`{.Agda}, which belongs to `F`{.Agda} because `F`{.Agda} holds `envSet W k`{.Agda}, and the value `ι q`{.Agda}, which belongs to `w`{.Agda} because `w`{.Agda} holds `W`{.Agda}. The outermost existential is `envSuc-out`{.Agda} applied to the membership of `z`{.Agda}.
<!--zh-->
`h2`{.Agda} 的参数是环境 `envS W g`{.Agda} 与取值 `ι q`{.Agda}。前一个属于 `F`{.Agda}，因为 `F`{.Agda} 保存 `envSet W k`{.Agda}；后一个属于 `w`{.Agda}，因为 `w`{.Agda} 保存 `W`{.Agda}。最外层的存在量化是 `envSuc-out`{.Agda} 作用于 `z`{.Agda} 的成员关系所得。
<!--ja-->
`h2`{.Agda} の引数は、環境 `envS W g`{.Agda} と値 `ι q`{.Agda} である。環境は `F`{.Agda} が `envSet W k`{.Agda} を保持するので `F`{.Agda} に属し、値は `w`{.Agda} が `W`{.Agda} を保持するので `w`{.Agda} に属する。最も外側の存在量化は、`z`{.Agda} の所属に `envSuc-out`{.Agda} を適用したものである。
<!--/-->

```agda
        (h2 (envS W g) (subst (λ u → (envS W g) .fst ∈ᵗ u) (sym qF) (envSet-in W g))
            (xS q) (subst (λ u → ι q ∈ᵗ u) (sym qw) (ι∈' q))) })
      (envSuc-out zS hz)
      where
```

<!--en-->
Two local definitions prepare the data. The member `z`{.Agda} is made a constructible set `zS`{.Agda} as before, and `xS q`{.Agda} presents the value `ι q`{.Agda} as a constructible set, by transitivity applied to `ι∈'`{.Agda}.
<!--zh-->
两个局部定义准备数据。成员 `z`{.Agda} 像前面一样成为可构造集合 `zS`{.Agda}，而 `xS q`{.Agda} 对 `ι∈'`{.Agda} 应用传递性，把取值 `ι q`{.Agda} 呈现为可构造集合。
<!--ja-->
二つの局所定義がデータを用意する。要素 `z`{.Agda} は先ほどと同様に構成可能集合 `zS`{.Agda} になり、`xS q`{.Agda} は `ι∈'`{.Agda} に推移性を適用して、値 `ι q`{.Agda} を構成可能集合として表す。
<!--/-->

```agda
      zS : S
      zS = down (envSet W (suc k)) z hz
      xS : ⟪ W .fst ⟫ → S
      xS q = ι q , isL-trans {x = W .fst} {y = ι q} (ι∈' q) (W .snd)
```

<!--en-->
**Lemma** (`consImage-in`{.Agda}) Conversely, if the position `F`{.Agda} holds `envSet W k`{.Agda} and the position `F'`{.Agda} holds `envSet W (suc k)`{.Agda}, then `consImage F' F w`{.Agda} is satisfied.
<!--zh-->
**引理** (`consImage-in`{.Agda}) 反过来，若位置 `F`{.Agda} 保存 `envSet W k`{.Agda}，位置 `F'`{.Agda} 保存 `envSet W (suc k)`{.Agda}，则 `consImage F' F w`{.Agda} 被满足。
<!--ja-->
**補題** (`consImage-in`{.Agda}) 逆に、位置 `F`{.Agda} が `envSet W k`{.Agda} を保持し、位置 `F'`{.Agda} が `envSet W (suc k)`{.Agda} を保持するなら、`consImage F' F w`{.Agda} が充足される。
<!--/-->

```agda
  consImage-in : (k : ℕ) → (lookup F γ) .fst ≡ (envSet W k) .fst
               → (lookup F' γ) .fst ≡ (envSet W (suc k)) .fst
               → ⟨ γ ⊨̃ consImage F' F w ⟩♯
```

<!--en-->
**Proof** The satisfaction is the pair of the two conjuncts, which we prove as `h1`{.Agda} and `h2`{.Agda}.
<!--zh-->
**证明** 满足关系是两个合取项所成的对，我们分别证明为 `h1`{.Agda} 与 `h2`{.Agda}。
<!--ja-->
**証明** 充足は二つの連言項の対であり、それらを `h1`{.Agda} と `h2`{.Agda} として証明する。
<!--/-->

```agda
  consImage-in k qF qF' = h1 , h2
    where
```

<!--en-->
The first conjunct says that every member `e'`{.Agda} of `F'`{.Agda} is a cons of a value in `w`{.Agda} onto a member of `F`{.Agda}.
<!--zh-->
第一个合取项说，`F'`{.Agda} 的每个成员 `e'`{.Agda} 都是 `w`{.Agda} 的某个取值加在 `F`{.Agda} 的某个成员之前所得的 cons。
<!--ja-->
第一の連言項は、`F'`{.Agda} の各要素 `e'`{.Agda} が、`w`{.Agda} の値を `F`{.Agda} の要素に付けた cons であることを述べる。
<!--/-->

```agda
    h1 : (e' : S) → e' .fst ∈ᵗ (lookup F' γ) .fst
       → ⟨ (e' ∷ γ) ⊨̃ ∃̇∈ (var (sh 1 w)) (∃̇∈ (var (sh 2 F)) (consAtL i2 i1 i0)) ⟩♯
```

<!--en-->
The member `e'`{.Agda} belongs to `envSet W (suc k)`{.Agda}, so `envSuc-out`{.Agda} gives merely a presented value `ι q`{.Agda}, a tail `g`{.Agda} and an equation `qe'`{.Agda} of `e'`{.Agda} with the graph of their cons. The goal is again a sheaf existential, so `map♯`{.Agda} turns these data into its witness directly. The value is first made a constructible set `xS`{.Agda}, by transitivity.
<!--zh-->
成员 `e'`{.Agda} 属于 `envSet W (suc k)`{.Agda}，所以 `envSuc-out`{.Agda} 仅仅给出被呈现的取值 `ι q`{.Agda}、尾 `g`{.Agda}，以及 `e'`{.Agda} 与它们的 cons 的图相等的等式 `qe'`{.Agda}。目标同样是层化存在量化，所以 `map♯`{.Agda} 直接把这些数据变成它的见证。取值先由传递性成为可构造集合 `xS`{.Agda}。
<!--ja-->
要素 `e'`{.Agda} は `envSet W (suc k)`{.Agda} に属するので、`envSuc-out`{.Agda} は、表された値 `ι q`{.Agda}、尾 `g`{.Agda}、そして `e'`{.Agda} がそれらの cons のグラフに等しいという等式 `qe'`{.Agda} を与える。目標もまた層化存在量化なので、`map♯`{.Agda} がこれらのデータを直接その証人に変える。値はまず推移性により構成可能集合 `xS`{.Agda} になる。
<!--/-->

```agda
    h1 e' he' = map♯
      (λ { (q , g , qe') →
        let xS : S
            xS = ι q , isL-trans {x = W .fst} {y = ι q} (ι∈' q) (W .snd)
```

<!--en-->
The value `xS`{.Agda} is the member of `w`{.Agda}, and the tail is `envS W g`{.Agda}, which belongs to `F`{.Agda}. The cons relation follows from the equation `qe'`{.Agda} by `consAtL-adequate`{.Agda}, read backwards.
<!--zh-->
取值 `xS`{.Agda} 是 `w`{.Agda} 的成员，尾是属于 `F`{.Agda} 的 `envS W g`{.Agda}。cons 关系由等式 `qe'`{.Agda} 经 `consAtL-adequate`{.Agda} 反向读出。
<!--ja-->
値 `xS`{.Agda} は `w`{.Agda} の要素であり、尾は `F`{.Agda} に属する `envS W g`{.Agda} である。cons の関係は、等式 `qe'`{.Agda} から `consAtL-adequate`{.Agda} を逆向きに読んで得られる。
<!--/-->

```agda
        in xS , ( subst (λ u → ι q ∈ᵗ u) (sym qw) (ι∈' q)
              , ∣ envS W g , ( subst (λ u → (envS W g) .fst ∈ᵗ u) (sym qF) (envSet-in W g)
                             , subst ⟨_⟩♯ (sym (consAtL-adequate i2 i1 i0 (envS W g ∷ xS ∷ e' ∷ γ) (λ i → ι (g i)) refl)) qe' ) ∣♯ ) })
```

<!--en-->
The data come from `envSuc-out`{.Agda}, applied to the membership of `e'`{.Agda} in `envSet W (suc k)`{.Agda}, which is obtained from `he'`{.Agda} along `qF'`{.Agda}.
<!--zh-->
这些数据来自 `envSuc-out`{.Agda}，它作用于 `e'`{.Agda} 属于 `envSet W (suc k)`{.Agda} 的证明，而这个证明由 `he'`{.Agda} 沿 `qF'`{.Agda} 得到。
<!--ja-->
これらのデータは `envSuc-out`{.Agda} から来る。その引数は `e'`{.Agda} の `envSet W (suc k)`{.Agda} への所属であり、`he'`{.Agda} を `qF'`{.Agda} に沿って運んで得られる。
<!--/-->

```agda
      (envSuc-out e' (subst (λ u → e' .fst ∈ᵗ u) qF' he'))
```

<!--en-->
The second conjunct says that for every member `e`{.Agda} of `F`{.Agda} and every value `x`{.Agda} in `w`{.Agda}, the set `F'`{.Agda} has a member that is the corresponding cons.
<!--zh-->
第二个合取项说，对 `F`{.Agda} 的每个成员 `e`{.Agda} 和 `w`{.Agda} 中的每个取值 `x`{.Agda}，集合 `F'`{.Agda} 都有一个成员是对应的 cons。
<!--ja-->
第二の連言項は、`F`{.Agda} の各要素 `e`{.Agda} と `w`{.Agda} の各値 `x`{.Agda} について、集合 `F'`{.Agda} が対応する cons である要素をもつことを述べる。
<!--/-->

```agda
    h2 : (e : S) → e .fst ∈ᵗ (lookup F γ) .fst → (x : S) → x .fst ∈ᵗ (lookup w γ) .fst
       → ⟨ (x ∷ e ∷ γ) ⊨̃ ∃̇∈ (var (sh 2 F')) (consAtL i0 i1 i2) ⟩♯
```

<!--en-->
The member `e`{.Agda} is merely the graph of an environment `g`{.Agda}, by `envSet-out`{.Agda}, and `map♯`{.Agda} carries this into the target existential. The extended environment `cons x (λ i → ι (g i))`{.Agda} lies in `envSet W (suc k)`{.Agda} by `envCons∈`{.Agda}.
<!--zh-->
由 `envSet-out`{.Agda}，成员 `e`{.Agda} 仅仅是某个环境 `g`{.Agda} 的图，`map♯`{.Agda} 把它带入目标的存在量化。扩张后的环境 `cons x (λ i → ι (g i))`{.Agda} 由 `envCons∈`{.Agda} 属于 `envSet W (suc k)`{.Agda}。
<!--ja-->
要素 `e`{.Agda} は、`envSet-out`{.Agda} により、ある環境 `g`{.Agda} のグラフであり、`map♯`{.Agda} がこれを目標の存在量化へ運ぶ。拡張した環境 `cons x (λ i → ι (g i))`{.Agda} は `envCons∈`{.Agda} により `envSet W (suc k)`{.Agda} に属する。
<!--/-->

```agda
    h2 e he x hx = map♯
      (λ { (g , qe) →
        let m : env (cons (x .fst) (λ i → ι (g i))) ∈ᵗ (envSet W (suc k)) .fst
            m = envCons∈ (x .fst) (subst (λ u → x .fst ∈ᵗ u) qw hx) g
```

<!--en-->
Being a member of a constructible set, the extended environment is itself constructible, and we take it as a constructible set `e'`{.Agda} by `down`{.Agda}.
<!--zh-->
扩张后的环境是可构造集合的成员，因而本身是可构造的，我们用 `down`{.Agda} 把它取为可构造集合 `e'`{.Agda}。
<!--ja-->
拡張した環境は構成可能集合の要素なので、それ自身も構成可能であり、`down`{.Agda} で構成可能集合 `e'`{.Agda} として取る。
<!--/-->

```agda
            e' : S
            e' = down (envSet W (suc k)) (env (cons (x .fst) (λ i → ι (g i)))) m
```

<!--en-->
The set `e'`{.Agda} belongs to `F'`{.Agda}, because `F'`{.Agda} holds `envSet W (suc k)`{.Agda}. The cons relation between `e'`{.Agda}, `x`{.Agda} and `e`{.Agda} is `consAtL-adequate`{.Agda} read backwards, applied to the reflexivity of the graph, with `qe`{.Agda} identifying `e`{.Agda} with the graph of `g`{.Agda}. The environment `g`{.Agda} itself comes from `envSet-out`{.Agda}, applied to the membership of `e`{.Agda} in `F`{.Agda}.
<!--zh-->
集合 `e'`{.Agda} 属于 `F'`{.Agda}，因为 `F'`{.Agda} 保存 `envSet W (suc k)`{.Agda}。`e'`{.Agda}、`x`{.Agda} 与 `e`{.Agda} 之间的 cons 关系，是对图的自反性作用 `consAtL-adequate`{.Agda} 的反向读出，其中 `qe`{.Agda} 把 `e`{.Agda} 等同于 `g`{.Agda} 的图。环境 `g`{.Agda} 本身来自 `envSet-out`{.Agda}，它作用于 `e`{.Agda} 属于 `F`{.Agda} 的证明。
<!--ja-->
集合 `e'`{.Agda} は、`F'`{.Agda} が `envSet W (suc k)`{.Agda} を保持するので `F'`{.Agda} に属する。`e'`{.Agda}、`x`{.Agda}、`e`{.Agda} の間の cons の関係は、グラフの反射性に `consAtL-adequate`{.Agda} を逆向きに適用して得られ、そこで `qe`{.Agda} が `e`{.Agda} を `g`{.Agda} のグラフと同一視する。環境 `g`{.Agda} 自身は、`e`{.Agda} の `F`{.Agda} への所属に `envSet-out`{.Agda} を適用して得られる。
<!--/-->

```agda
        in e' , ( subst (λ u → e' .fst ∈ᵗ u) (sym qF') m
                , subst ⟨_⟩♯ (sym (consAtL-adequate i0 i1 i2 (e' ∷ x ∷ e ∷ γ) (λ i → ι (g i)) qe)) refl ) })
      (envSet-out W k e (subst (λ u → e .fst ∈ᵗ u) qF he))
```

</div>
</details>

<!--en-->
## The base entry

The base entry pairs the numeral zero with the singleton of the empty set. The formula `sglEmpty`{.Agda} recognizes the second coordinate, and this section shows that it recognizes exactly `envSet W 0`{.Agda}. The numerals that fill the slots of an environment are the elements `nn k`{.Agda} of the carrier, from the chapter on formula expressions.
<!--zh-->
## 基条目

基条目把数码零与空集的单元素集配成对。公式 `sglEmpty`{.Agda} 识别第二坐标，本节证明它恰好识别 `envSet W 0`{.Agda}。填入环境槽位的数码，是公式表达式那一章中载体的元素 `nn k`{.Agda}。
<!--ja-->
## 基底の項目

基底の項目は、数項の零と空集合の一元集合の対である。論理式 `sglEmpty`{.Agda} が第二座標を認識し、本節はそれがちょうど `envSet W 0`{.Agda} を認識することを示す。環境のスロットを満たす数項は、論理式表現の章の台の要素 `nn k`{.Agda} である。
<!--/-->

<!--en-->
The module `SglEmpty`{.Agda} fixes the set `W`{.Agda} and the position `F`{.Agda} of a candidate set in the environment `γ`{.Agda}. It proves the two directions of the agreement between the formula and the environment set of length zero.
<!--zh-->
模块 `SglEmpty`{.Agda} 固定集合 `W`{.Agda} 以及环境 `γ`{.Agda} 中候选集合的位置 `F`{.Agda}。它证明该公式与长度为零的环境集之间一致性的两个方向。
<!--ja-->
モジュール `SglEmpty`{.Agda} は、集合 `W`{.Agda} と、環境 `γ`{.Agda} の中の候補の集合の位置 `F`{.Agda} を固定する。この論理式と長さ 0 の環境集合との一致について、二つの向きを証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module SglEmpty (W : S) {m : ℕ} (F : Fin m) (γ : Vec S m) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module opens the facts about environments of length zero.
<!--zh-->
这个模块打开关于长度为零的环境的事实。
<!--ja-->
このモジュールは長さ 0 の環境についての事実を開く。
<!--/-->

```agda
  open EnvFacts W
```

<!--en-->
**Lemma** (`sglEmpty-out`{.Agda}) If the position `F`{.Agda} satisfies `sglEmpty`{.Agda}, then it holds `envSet W 0`{.Agda}.
<!--zh-->
**引理** (`sglEmpty-out`{.Agda}) 若位置 `F`{.Agda} 满足 `sglEmpty`{.Agda}，则它保存 `envSet W 0`{.Agda}。
<!--ja-->
**補題** (`sglEmpty-out`{.Agda}) 位置 `F`{.Agda} が `sglEmpty`{.Agda} を満たすなら、それは `envSet W 0`{.Agda} を保持する。
<!--/-->

```agda
  sglEmpty-out : ⟨ γ ⊨̃ sglEmpty F ⟩♯ → (lookup F γ) .fst ≡ (envSet W 0) .fst
```

<!--en-->
**Proof** The hypothesis is the pair of the existential conjunct `hex`{.Agda}, which says that `F`{.Agda} has an empty member, and the universal conjunct `hall`{.Agda}, which says that every member of `F`{.Agda} is empty. By extensionality we compare members in two directions.
<!--zh-->
**证明** 假设是存在合取项 `hex`{.Agda} 与全称合取项 `hall`{.Agda} 所成的对：前者说 `F`{.Agda} 有一个空成员，后者说 `F`{.Agda} 的每个成员都是空的。由外延性，我们在两个方向上比较成员。
<!--ja-->
**証明** 仮定は、`F`{.Agda} が空の要素をもつことを述べる存在の連言項 `hex`{.Agda} と、`F`{.Agda} のすべての要素が空であることを述べる全称の連言項 `hall`{.Agda} の対である。外延性により、二つの向きで要素を比べる。
<!--/-->

```agda
  sglEmpty-out (hex , hall) = extensionality Fv ((envSet W 0) .fst) fwd bwd
    where
```

<!--en-->
We write `Fv`{.Agda} for the set at the position `F`{.Agda}.
<!--zh-->
我们把位置 `F`{.Agda} 处的集合记作 `Fv`{.Agda}。
<!--ja-->
位置 `F`{.Agda} の集合を `Fv`{.Agda} と書く。
<!--/-->

```agda
    Fv = (lookup F γ) .fst
```

<!--en-->
**Lemma** (`none`{.Agda}) A set that satisfies `emptyAll`{.Agda} has no members. A member `y`{.Agda} would be refuted by the satisfaction, and `⊥*-rec`{.Agda} eliminates the resulting contradiction.
<!--zh-->
**引理** (`none`{.Agda}) 满足 `emptyAll`{.Agda} 的集合没有成员。一个成员 `y`{.Agda} 会被这个满足关系驳倒，`⊥*-rec`{.Agda} 消去由此得到的矛盾。
<!--ja-->
**補題** (`none`{.Agda}) `emptyAll`{.Agda} を満たす集合は要素をもたない。要素 `y`{.Agda} があれば充足によって反駁され、`⊥*-rec`{.Agda} がそこから得られる矛盾を除去する。
<!--/-->

```agda
    none : (z : S) → ⟨ (z ∷ γ) ⊨̃ emptyAll i0 ⟩♯ → (y : V♯) → y ∈ᵗ z .fst → ⊥₀
    none z k y hy = ⊥*-rec (k (down z y hy) hy)
```

<!--en-->
In the forward direction, a member `z`{.Agda} of `F`{.Agda} is empty by `hall`{.Agda} and `none`{.Agda}, so it belongs to `envSet W 0`{.Agda} by `envSet0-in`{.Agda}.
<!--zh-->
正向时，`F`{.Agda} 的成员 `z`{.Agda} 由 `hall`{.Agda} 与 `none`{.Agda} 是空的，所以由 `envSet0-in`{.Agda} 属于 `envSet W 0`{.Agda}。
<!--ja-->
順方向では、`F`{.Agda} の要素 `z`{.Agda} は `hall`{.Agda} と `none`{.Agda} により空であり、したがって `envSet0-in`{.Agda} により `envSet W 0`{.Agda} に属する。
<!--/-->

```agda
    fwd : (z : V♯) → z ∈ᵗ Fv → z ∈ᵗ (envSet W 0) .fst
    fwd z hz = envSet0-in z (none (down (lookup F γ) z hz) (hall (down (lookup F γ) z hz) hz))
```

<!--en-->
In the backward direction, a member `z`{.Agda} of `envSet W 0`{.Agda} must belong to `F`{.Agda}.
<!--zh-->
反向时，`envSet W 0`{.Agda} 的成员 `z`{.Agda} 必须属于 `F`{.Agda}。
<!--ja-->
逆方向では、`envSet W 0`{.Agda} の要素 `z`{.Agda} が `F`{.Agda} に属さなければならない。
<!--/-->

```agda
    bwd : (z : V♯) → z ∈ᵗ (envSet W 0) .fst → z ∈ᵗ Fv
```

<!--en-->
The existential conjunct `hex`{.Agda} provides an empty member `e`{.Agda} of `F`{.Agda}. The goal is a membership, so `recΩ`{.Agda} can open `hex`{.Agda}.
<!--zh-->
存在合取项 `hex`{.Agda} 提供 `F`{.Agda} 的一个空成员 `e`{.Agda}。目标是成员关系，所以 `recΩ`{.Agda} 可以打开 `hex`{.Agda}。
<!--ja-->
存在の連言項 `hex`{.Agda} が `F`{.Agda} の空の要素 `e`{.Agda} を与える。目標は所属なので、`recΩ`{.Agda} が `hex`{.Agda} を開く。
<!--/-->

```agda
    bwd z hz = recΩ (z ∈ Fv)
      (λ { (e , (e∈ , he)) →
```

<!--en-->
The set `z`{.Agda} is empty by `envSet0-out`{.Agda}, and `e`{.Agda} is empty by `none`{.Agda}. Two empty sets are equal by `noMembers→env0`{.Agda}, so `z`{.Agda} equals `e`{.Agda} and belongs to `F`{.Agda}.
<!--zh-->
集合 `z`{.Agda} 由 `envSet0-out`{.Agda} 为空，`e`{.Agda} 由 `none`{.Agda} 为空。两个空集由 `noMembers→env0`{.Agda} 相等，所以 `z`{.Agda} 等于 `e`{.Agda}，因而属于 `F`{.Agda}。
<!--ja-->
集合 `z`{.Agda} は `envSet0-out`{.Agda} により空であり、`e`{.Agda} は `none`{.Agda} により空である。二つの空集合は `noMembers→env0`{.Agda} により等しいので、`z`{.Agda} は `e`{.Agda} に等しく、`F`{.Agda} に属する。
<!--/-->

```agda
        subst (λ u → u ∈ᵗ Fv)
          (noMembers→env0 (e .fst) (none e he) ∙ sym (noMembers→env0 z (envSet0-out z hz)))
          e∈ })
      hex
```

<!--en-->
**Lemma** (`sglEmpty-in`{.Agda}) Conversely, if the position `F`{.Agda} holds `envSet W 0`{.Agda}, then it satisfies `sglEmpty`{.Agda}.
<!--zh-->
**引理** (`sglEmpty-in`{.Agda}) 反过来，若位置 `F`{.Agda} 保存 `envSet W 0`{.Agda}，则它满足 `sglEmpty`{.Agda}。
<!--ja-->
**補題** (`sglEmpty-in`{.Agda}) 逆に、位置 `F`{.Agda} が `envSet W 0`{.Agda} を保持するなら、それは `sglEmpty`{.Agda} を満たす。
<!--/-->

```agda
  sglEmpty-in : (lookup F γ) .fst ≡ (envSet W 0) .fst → ⟨ γ ⊨̃ sglEmpty F ⟩♯
```

<!--en-->
**Proof** The witness of the existential conjunct is the graph `e0`{.Agda} of the environment of length zero. It belongs to `F`{.Agda}, since `F`{.Agda} holds `envSet W 0`{.Agda} and `envSet-in`{.Agda} puts `e0`{.Agda} there, and it is empty by `envAny0-noMembers`{.Agda}. For the universal conjunct, a member of `F`{.Agda} belongs to `envSet W 0`{.Agda}, so it is empty by `envSet0-out`{.Agda}.
<!--zh-->
**证明** 存在合取项的见证是长度为零的环境的图 `e0`{.Agda}。它属于 `F`{.Agda}，因为 `F`{.Agda} 保存 `envSet W 0`{.Agda}，而 `envSet-in`{.Agda} 把 `e0`{.Agda} 放在其中；它为空，由 `envAny0-noMembers`{.Agda}。对于全称合取项，`F`{.Agda} 的成员属于 `envSet W 0`{.Agda}，所以由 `envSet0-out`{.Agda} 为空。
<!--ja-->
**証明** 存在の連言項の証人は、長さ 0 の環境のグラフ `e0`{.Agda} である。`F`{.Agda} は `envSet W 0`{.Agda} を保持し、`envSet-in`{.Agda} が `e0`{.Agda} をそこに入れるので、`e0`{.Agda} は `F`{.Agda} に属する。また `envAny0-noMembers`{.Agda} により空である。全称の連言項については、`F`{.Agda} の要素は `envSet W 0`{.Agda} に属するので、`envSet0-out`{.Agda} により空である。
<!--/-->

```agda
  sglEmpty-in q =
      ∣ e0 , ( subst (λ u → e0 .fst ∈ᵗ u) (sym q) (envSet-in W (λ ()))
             , (λ y hy → lift (envAny0-noMembers (λ ()) (y .fst) hy)) ) ∣♯
    , (λ z hz y hy → lift (envSet0-out (z .fst) (subst (λ u → z .fst ∈ᵗ u) q hz) (y .fst) hy))
    where
```

<!--en-->
The constructible set `e0`{.Agda} is the graph of the unique environment of length zero.
<!--zh-->
可构造集合 `e0`{.Agda} 是长度为零的唯一环境的图。
<!--ja-->
構成可能集合 `e0`{.Agda} は、長さ 0 の唯一の環境のグラフである。
<!--/-->

```agda
    e0 : S
    e0 = envS W (λ ())
```

</div>
</details>

<!--en-->
## Reading the tower

Suppose that a set `E`{.Agda} satisfies the description `towerAt`{.Agda} in an environment where the position `w`{.Agda} holds `W`{.Agda} and the position `N0`{.Agda} holds the numeral zero. We prove two things. Every pair that is a member of `E`{.Agda} is a standard entry, and every standard entry is a member of `E`{.Agda}. The first is an induction on the numeral of the pair: the downward clause of the description gives either the base entry or a predecessor with a smaller numeral. The second is an induction on the length `k`{.Agda}, with the base entry and the upward clause. Both arguments use the readings of `sglEmpty`{.Agda} and `consImage`{.Agda} proved above.
<!--zh-->
## 读取塔

设集合 `E`{.Agda} 在这样的环境中满足描述 `towerAt`{.Agda}：位置 `w`{.Agda} 保存 `W`{.Agda}，位置 `N0`{.Agda} 保存数码零。我们证明两件事。`E`{.Agda} 的每个是有序对的成员都是标准条目，而每个标准条目都是 `E`{.Agda} 的成员。第一件事是对有序对的数码作归纳：描述的向下子句给出基条目，或给出数码更小的前驱。第二件事是对长度 `k`{.Agda} 作归纳，用基条目和向上的子句。两个论证都使用前面证明的对 `sglEmpty`{.Agda} 与 `consImage`{.Agda} 的读取。
<!--ja-->
## 塔を読む

集合 `E`{.Agda} が、位置 `w`{.Agda} が `W`{.Agda} を、位置 `N0`{.Agda} が数項の零を保持する環境で、記述 `towerAt`{.Agda} を満たすとする。二つのことを証明する。`E`{.Agda} の要素である対はすべて標準項目であり、標準項目はすべて `E`{.Agda} の要素である。第一は対の数項についての帰納法で、記述の下向きの節が、基底の項目か、より小さい数項をもつ前者を与える。第二は長さ `k`{.Agda} についての帰納法で、基底の項目と上向きの節を用いる。どちらの議論も、上で証明した `sglEmpty`{.Agda} と `consImage`{.Agda} の読み取りを使う。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module TowerRead {m : ℕ} (E w N0 : Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (qN0 : (lookup N0 γ) .fst ≡ # 0)
  (h : ⟨ γ ⊨̃ towerAt E w N0 ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We abbreviate the set at the position `E`{.Agda} by `Ev`{.Agda}, and name the three conjuncts of the hypothesis `h`{.Agda}, which `towerAt-out`{.Agda} reads off: the base clause `hbase`{.Agda}, the upward clause `hup`{.Agda}, and the downward clause `hdown`{.Agda}.
<!--zh-->
我们把位置 `E`{.Agda} 处的集合简记为 `Ev`{.Agda}，并为假设 `h`{.Agda} 的三个合取项命名，它们由 `towerAt-out`{.Agda} 读出：基子句 `hbase`{.Agda}、向上子句 `hup`{.Agda} 与向下子句 `hdown`{.Agda}。
<!--ja-->
位置 `E`{.Agda} の集合を `Ev`{.Agda} と略記し、仮定 `h`{.Agda} の三つの連言項に名前を付ける。それらは `towerAt-out`{.Agda} で読み出す。基底の節 `hbase`{.Agda}、上向きの節 `hup`{.Agda}、下向きの節 `hdown`{.Agda} である。
<!--/-->

```agda
  private
    Ev = (lookup E γ) .fst

    hbase = towerAt-out E w N0 γ h .fst
    hup = towerAt-out E w N0 γ h .snd .fst
    hdown = towerAt-out E w N0 γ h .snd .snd
```

<!--en-->
**Definition** (`Entry`{.Agda}) The statement `Entry n F`{.Agda} says that the pair of `n`{.Agda} and `F`{.Agda} is merely a standard entry: a sheaf existential of a number `k`{.Agda} with `n`{.Agda} equal to `# k`{.Agda} and `F`{.Agda} equal to the underlying set of `envSet W k`{.Agda}.
<!--zh-->
**定义** (`Entry`{.Agda}) 陈述 `Entry n F`{.Agda} 说，`n`{.Agda} 与 `F`{.Agda} 的有序对仅仅是标准条目：它是关于数 `k`{.Agda} 的层化存在量化，内容是 `n`{.Agda} 等于 `# k`{.Agda}，`F`{.Agda} 等于 `envSet W k`{.Agda} 的[底层]{.gloss}集合。
<!--ja-->
**定義** (`Entry`{.Agda}) 主張 `Entry n F`{.Agda} は、`n`{.Agda} と `F`{.Agda} の対が標準項目であることを、層化存在量化の意味で述べる。数 `k`{.Agda} が存在して、`n`{.Agda} が `# k`{.Agda} に等しく、`F`{.Agda} が `envSet W k`{.Agda} の基礎集合に等しい。
<!--/-->

```agda
  Entry : V♯ → V♯ → Type (ℓ-suc ℓ)
  Entry n F = ∥ Σ[ k ∶ ℕ ] ((n ≡ # k) × (F ≡ (envSet W k) .fst)) ∥♯[ ℓ ]
```

<!--en-->
The same statement, packaged as a null proposition and named `EntryP`{.Agda}.
<!--zh-->
同一陈述，包装成零化命题，命名为 `EntryP`{.Agda}。
<!--ja-->
同じ主張を零化命題として包み、`EntryP`{.Agda} と名づける。
<!--/-->

```agda
  private
    EntryP : V♯ → V♯ → hProp (ℓ-suc ℓ)
    EntryP n F = ∥ Σ[ k ∶ ℕ ] ((n ≡ # k) × (F ≡ (envSet W k) .fst)) ∥♯ₚ[ ℓ ]
```

<!--en-->
The induction runs over the first coordinate. For a set `nv`{.Agda} of the hierarchy, the statement `Z nv`{.Agda} says that every pair of constructible sets `n`{.Agda} and `F`{.Agda} with `n`{.Agda} equal to `nv`{.Agda} and with the ordered pair in `E`{.Agda} is a standard entry. It is a proposition because `EntryP`{.Agda} is.
<!--zh-->
归纳沿第一坐标进行。对[层级]{.term-ref #hierarchy}中的集合 `nv`{.Agda}，陈述 `Z nv`{.Agda} 说：对每一对可构造集合 `n`{.Agda} 与 `F`{.Agda}，只要 `n`{.Agda} 等于 `nv`{.Agda} 且有序对在 `E`{.Agda} 中，它就是标准条目。它是命题，因为 `EntryP`{.Agda} 是命题。
<!--ja-->
帰納法は第一座標の上で進む。階層の集合 `nv`{.Agda} について、主張 `Z nv`{.Agda} は、`n`{.Agda} が `nv`{.Agda} に等しく順序対が `E`{.Agda} にある構成可能集合の対 `n`{.Agda}、`F`{.Agda} がすべて標準項目であることを述べる。`EntryP`{.Agda} が命題なので、これも命題である。
<!--/-->

```agda
    Z : V♯ → hProp (ℓ-suc ℓ)
    Z nv = ((n F : S) → n .fst ≡ nv → pr (n .fst) (F .fst) ∈ᵗ Ev → Entry (n .fst) (F .fst))
         , isPropΠ (λ n → isPropΠ (λ F → isPropΠ (λ _ → isPropΠ (λ _ →
             EntryP (n .fst) (F .fst) .snd))))
```

<!--en-->
**Lemma** (`nullZ`{.Agda}) The predicate `Z`{.Agda} is null. Membership induction in the hierarchy needs a null predicate, and `Z nv`{.Agda} is a universal quantification whose conclusion is a null proposition, by `null∥∥♯`{.Agda}.
<!--zh-->
**引理** (`nullZ`{.Agda}) 谓词 `Z`{.Agda} 是零化的。[层级]{.term-ref #hierarchy}中的成员关系归纳需要零化谓词，而 `Z nv`{.Agda} 是结论为零化命题的全称量化，由 `null∥∥♯`{.Agda} 得到。
<!--ja-->
**補題** (`nullZ`{.Agda}) 述語 `Z`{.Agda} は零化的である。階層での所属帰納法には零化的な述語が要り、`Z nv`{.Agda} は結論が零化命題である全称量化なので、`null∥∥♯`{.Agda} によりそうである。
<!--/-->

```agda
    nullZ : (nv : V♯) → isNull ℓ (Z nv)
    nullZ nv P d f n F qn p∈ = null∥∥♯ _ P d (λ p → f p n F qn p∈)
```

<!--en-->
**Lemma** (`entry-out`{.Agda}) Every pair that belongs to `E`{.Agda} is a standard entry.
<!--zh-->
**引理** (`entry-out`{.Agda}) 属于 `E`{.Agda} 的每个有序对都是标准条目。
<!--ja-->
**補題** (`entry-out`{.Agda}) `E`{.Agda} に属する各対は標準項目である。
<!--/-->

```agda
  entry-out : (n F : S) → pr (n .fst) (F .fst) ∈ᵗ Ev → Entry (n .fst) (F .fst)
```

<!--en-->
**Proof** We use membership induction `∈-induction`{.Agda} on the first coordinate, with the predicate `Z`{.Agda} and its nullity `nullZ`{.Agda}. The induction step is `step`{.Agda}.
<!--zh-->
**证明** 我们对第一坐标使用成员关系归纳 `∈-induction`{.Agda}，谓词为 `Z`{.Agda}，其零化性为 `nullZ`{.Agda}。归纳步骤是 `step`{.Agda}。
<!--ja-->
**証明** 第一座標について所属帰納法 `∈-induction`{.Agda} を用いる。述語は `Z`{.Agda}、その零化性は `nullZ`{.Agda} である。帰納段階は `step`{.Agda} である。
<!--/-->

```agda
  entry-out n F = ∈-induction Z nullZ step (n .fst) n F refl
    where
```

<!--en-->
The induction hypothesis speaks of every member `y`{.Agda} of `nv`{.Agda}. We must show the statement for `nv`{.Agda} itself.
<!--zh-->
归纳假设涉及 `nv`{.Agda} 的每个成员 `y`{.Agda}。我们必须对 `nv`{.Agda} 自身证明该陈述。
<!--ja-->
帰納法の仮定は `nv`{.Agda} のすべての要素 `y`{.Agda} について述べる。`nv`{.Agda} 自身についての主張を示さなければならない。
<!--/-->

```agda
    step : (nv : V♯) → ((y : V♯) → y ∈ᵗ nv → ⟨ Z y ⟩) → ⟨ Z nv ⟩
```

<!--en-->
Given a pair of `n`{.Agda} and `F`{.Agda} in `E`{.Agda}, the downward clause `hdown`{.Agda} applies to it. The lemma `useBoth`{.Agda} reads the clause at the pair, split into the numeral `n`{.Agda} and the set `F`{.Agda}, and the result is a disjunction, opened by `bind♯`{.Agda} because the goal is a sheaf existential. The two cases are handled by `cases`{.Agda}.
<!--zh-->
给定 `E`{.Agda} 中 `n`{.Agda} 与 `F`{.Agda} 的有序对，向下子句 `hdown`{.Agda} 适用于它。引理 `useBoth`{.Agda} 在拆成数码 `n`{.Agda} 与集合 `F`{.Agda} 的有序对处读取这条子句，结果是一个析取，由于目标是层化存在量化，用 `bind♯`{.Agda} 打开它。两种情形由 `cases`{.Agda} 处理。
<!--ja-->
`E`{.Agda} にある `n`{.Agda} と `F`{.Agda} の対が与えられたら、下向きの節 `hdown`{.Agda} がそれに適用される。補題 `useBoth`{.Agda} は、数項 `n`{.Agda} と集合 `F`{.Agda} に分けた対でこの節を読み、結果は選言になる。目標が層化存在量化なので、`bind♯`{.Agda} でそれを開く。二つの場合は `cases`{.Agda} が扱う。
<!--/-->

```agda
    step nv IH n F qn p∈ = bind♯ (useBoth i0 (pS ∷ γ) n F refl (towerDown E w N0) (hdown pS p∈)) cases
      where
```

<!--en-->
The pair is made a constructible set `pS`{.Agda} by transitivity.
<!--zh-->
有序对由传递性成为可构造集合 `pS`{.Agda}。
<!--ja-->
対は推移性により構成可能集合 `pS`{.Agda} になる。
<!--/-->

```agda
      pS : S
      pS = down (lookup E γ) (pr (n .fst) (F .fst)) p∈
```

<!--en-->
The record `c`{.Agda} supplies the set that holds both coordinates of the pair, from `container`{.Agda}, and `δ`{.Agda} is the environment extended by the four new entries that the clause binds.
<!--zh-->
记录 `c`{.Agda} 由 `container`{.Agda} 提供保存有序对两个坐标的集合，`δ`{.Agda} 则是被子句所约束的四个新条目扩张后的环境。
<!--ja-->
レコード `c`{.Agda} は、`container`{.Agda} によって対の両座標を保持する集合を与え、`δ`{.Agda} は、節が束縛する四つの新しい項目で拡張した環境である。
<!--/-->

```agda
      c = container pS n F refl
      δ : Vec S (4 + m)
      δ = F ∷ n ∷ c .fst ∷ pS ∷ γ
```

<!--en-->
The two cases are those of the disjunction: the pair is the base entry, or it has a predecessor.
<!--zh-->
两种情形就是析取的两个分支：该有序对是基条目，或者它有前驱。
<!--ja-->
二つの場合は選言の二つの枝である。対が基底の項目であるか、前者をもつかである。
<!--/-->

```agda
      cases : ((n .fst ≡ (lookup N0 γ) .fst) × ⟨ δ ⊨̃ sglEmpty i0 ⟩♯)
            ⊎ ⟨ δ ⊨̃ ∃̇∈ (var (sh 4 E)) (bothEx i0 (downBody w)) ⟩♯
            → Entry (n .fst) (F .fst)
```

<!--en-->
In the base case, the numeral equals the numeral zero held at `N0`{.Agda}, and the set satisfies `sglEmpty`{.Agda}. By `sglEmpty-out`{.Agda} the set is `envSet W 0`{.Agda}, so the pair is the standard entry for `k = 0`{.Agda}.
<!--zh-->
在基的情形，数码等于 `N0`{.Agda} 处保存的数码零，集合满足 `sglEmpty`{.Agda}。由 `sglEmpty-out`{.Agda}，这个集合是 `envSet W 0`{.Agda}，所以该有序对是 `k = 0`{.Agda} 的标准条目。
<!--ja-->
基底の場合、数項は `N0`{.Agda} に保持された数項の零に等しく、集合は `sglEmpty`{.Agda} を満たす。`sglEmpty-out`{.Agda} によりその集合は `envSet W 0`{.Agda} なので、対は `k = 0`{.Agda} の標準項目である。
<!--/-->

```agda
      cases (inl (qn0 , hF)) = ∣ 0 , (qn0 ∙ qN0 , SglEmpty.sglEmpty-out W i0 δ hF) ∣♯
```

<!--en-->
In the step case, there is an entry `(n' , F')`{.Agda} of `E`{.Agda} that satisfies `downBody`{.Agda}: the numeral `n`{.Agda} is the successor of `n'`{.Agda}, and `F`{.Agda} is the cons image of `F'`{.Agda}. The first `bind♯`{.Agda} opens the bounded existential over `E`{.Agda}, and `bothEx-out`{.Agda} splits the member `p'`{.Agda} into the numeral `n'`{.Agda}, the set `F'`{.Agda}, their container `s'`{.Agda}, the equation `qp'`{.Agda} of `p'`{.Agda} with their pair, and the two conjuncts `hsuc`{.Agda} and `hci`{.Agda} of the body.
<!--zh-->
在步骤的情形，`E`{.Agda} 中有一个条目 `(n' , F')`{.Agda} 满足 `downBody`{.Agda}：数码 `n`{.Agda} 是 `n'`{.Agda} 的后继，`F`{.Agda} 是 `F'`{.Agda} 的 cons 像。第一个 `bind♯`{.Agda} 打开对 `E`{.Agda} 的有界存在量化，`bothEx-out`{.Agda} 把成员 `p'`{.Agda} 拆成数码 `n'`{.Agda}、集合 `F'`{.Agda}、它们的容器 `s'`{.Agda}、`p'`{.Agda} 与它们的有序对相等的等式 `qp'`{.Agda}，以及公式体的两个合取项 `hsuc`{.Agda} 与 `hci`{.Agda}。
<!--ja-->
段階の場合、`E`{.Agda} に `downBody`{.Agda} を満たす項目 `(n' , F')`{.Agda} がある。数項 `n`{.Agda} は `n'`{.Agda} の後者であり、`F`{.Agda} は `F'`{.Agda} の cons 像である。最初の `bind♯`{.Agda} が `E`{.Agda} 上の有界存在量化を開き、`bothEx-out`{.Agda} が要素 `p'`{.Agda} を、数項 `n'`{.Agda}、集合 `F'`{.Agda}、それらの容器 `s'`{.Agda}、`p'`{.Agda} がそれらの対に等しいという等式 `qp'`{.Agda}、本体の二つの連言項 `hsuc`{.Agda} と `hci`{.Agda} に分ける。
<!--/-->

```agda
      cases (inr hs) = bind♯ hs
        (λ { (p' , (p'∈ , hb)) → bind♯ (bothEx-out i0 (downBody w) (p' ∷ δ) hb)
          (λ { (n' , F' , s' , (qp' , (hsuc , hci))) →
```

<!--en-->
The body is read in the environment `δ'`{.Agda}, which extends `δ`{.Agda} by the four new witnesses. In it, `suc-out`{.Agda} turns the conjunct `hsuc`{.Agda} into the equation `qsuc`{.Agda}: the numeral `n`{.Agda} is the successor of `n'`{.Agda}.
<!--zh-->
公式体在环境 `δ'`{.Agda} 中读出，它把 `δ`{.Agda} 扩展了四个新见证。在其中，`suc-out`{.Agda} 把合取项 `hsuc`{.Agda} 变成等式 `qsuc`{.Agda}：数码 `n`{.Agda} 是 `n'`{.Agda} 的后继。
<!--ja-->
本体は、`δ`{.Agda} を四つの新しい証人で拡張した環境 `δ'`{.Agda} で読まれる。そこで `suc-out`{.Agda} が連言項 `hsuc`{.Agda} を等式 `qsuc`{.Agda} に変える。数項 `n`{.Agda} は `n'`{.Agda} の後者である。
<!--/-->

```agda
            let δ' = F' ∷ n' ∷ s' ∷ p' ∷ δ
                qsuc : n .fst ≡ sucV (n' .fst)
                qsuc = suc-out i1 i5 δ' hsuc
```

<!--en-->
Since `n`{.Agda} equals the successor of `n'`{.Agda}, the numeral `n'`{.Agda} belongs to `n`{.Agda}, whose underlying set is `nv`{.Agda} by `qn`{.Agda}. So `n'`{.Agda} is a smaller set in the sense of the induction.
<!--zh-->
因为 `n`{.Agda} 等于 `n'`{.Agda} 的后继，数码 `n'`{.Agda} 属于 `n`{.Agda}，而由 `qn`{.Agda}，`n`{.Agda} 的[底层]{.gloss}集合是 `nv`{.Agda}。所以在归纳的意义下 `n'`{.Agda} 是更小的集合。
<!--ja-->
`n`{.Agda} が `n'`{.Agda} の後者に等しいので、数項 `n'`{.Agda} は `n`{.Agda} に属し、`qn`{.Agda} により `n`{.Agda} の基礎集合は `nv`{.Agda} である。よって `n'`{.Agda} は帰納法の意味でより小さい集合である。
<!--/-->

```agda
                n'∈ : n' .fst ∈ᵗ nv
                n'∈ = subst (λ u → n' .fst ∈ᵗ u) (sym qsuc ∙ qn) (self∈sucV (n' .fst))
```

<!--en-->
The induction hypothesis makes the pair `(n' , F')`{.Agda} merely a standard entry for some `k`{.Agda}, and `map♯`{.Agda} converts this into the goal. The number is `suc k`{.Agda}. The numeral equation composes `qsuc`{.Agda} with the successor of `qk`{.Agda}, since the numeral of `suc k`{.Agda} is the successor of the numeral of `k`{.Agda} by definition. Then `consImage-out`{.Agda} shows that `F`{.Agda} is `envSet W (suc k)`{.Agda}.
<!--zh-->
归纳假设使有序对 `(n' , F')`{.Agda} 仅仅是某个 `k`{.Agda} 的标准条目，`map♯`{.Agda} 把它转成目标。所用的数是 `suc k`{.Agda}。数码的等式把 `qsuc`{.Agda} 与 `qk`{.Agda} 的后继复合，因为按定义，`suc k`{.Agda} 的数码就是 `k`{.Agda} 的数码的后继。随后 `consImage-out`{.Agda} 说明 `F`{.Agda} 是 `envSet W (suc k)`{.Agda}。
<!--ja-->
帰納法の仮定により、対 `(n' , F')`{.Agda} はある `k`{.Agda} についての標準項目であり、`map♯`{.Agda} がこれを目標に変える。数は `suc k`{.Agda} である。数項の等式は `qsuc`{.Agda} と `qk`{.Agda} の後者を合成したものである。定義により、`suc k`{.Agda} の数項は `k`{.Agda} の数項の後者だからである。次に `consImage-out`{.Agda} が、`F`{.Agda} は `envSet W (suc k)`{.Agda} であることを示す。
<!--/-->

```agda
            in map♯
              (λ { (k , (qk , qF')) →
                suc k , ( qsuc ∙ cong sucV qk
                        , ConsImageRead.consImage-out i4 i0 (sh 8 w) δ' W qw k qF' hci ) })
```

<!--en-->
The induction hypothesis is applied at the smaller set `n'`{.Agda}, to the pair whose membership in `E`{.Agda} is `p'∈`{.Agda}, carried along the equation `qp'`{.Agda}.
<!--zh-->
归纳假设作用于更小的集合 `n'`{.Agda}，以及这样一个有序对：它属于 `E`{.Agda} 的证明是沿等式 `qp'`{.Agda} 搬运的 `p'∈`{.Agda}。
<!--ja-->
帰納法の仮定は、より小さい集合 `n'`{.Agda} と、`E`{.Agda} への所属が等式 `qp'`{.Agda} に沿って運ばれた `p'∈`{.Agda} である対に適用される。
<!--/-->

```agda
              (IH (n' .fst) n'∈ n' F' refl
                (subst (λ u → u ∈ᵗ Ev) qp' p'∈)) }) })
```

<!--en-->
**Lemma** (`entry-in`{.Agda}) Every standard entry belongs to `E`{.Agda}. The proof is by induction on the length `k`{.Agda}, with the base clause for zero and the upward clause for the successor.
<!--zh-->
**引理** (`entry-in`{.Agda}) 每个标准条目都属于 `E`{.Agda}。证明对长度 `k`{.Agda} 作归纳，零用基子句，后继用向上子句。
<!--ja-->
**補題** (`entry-in`{.Agda}) 各標準項目は `E`{.Agda} に属する。証明は長さ `k`{.Agda} についての帰納法で、零には基底の節を、後者には上向きの節を用いる。
<!--/-->

```agda
  entry-in : (k : ℕ) → pr (# k) ((envSet W k) .fst) ∈ᵗ Ev
```

<!--en-->
**Proof** For length zero, the base clause `hbase`{.Agda} gives an entry of `E`{.Agda} whose numeral is the zero held at `N0`{.Agda} and whose set satisfies `sglEmpty`{.Agda}. The goal is a membership, so `recΩ`{.Agda} opens the existentials: first the member `p`{.Agda} of `E`{.Agda}, then its split by `sndEx`{.Agda} into the set `F`{.Agda}, the container `s`{.Agda}, the equation `qp`{.Agda} and the satisfaction `hF`{.Agda}.
<!--zh-->
**证明** 长度为零时，基子句 `hbase`{.Agda} 给出 `E`{.Agda} 的一个条目，它的数码是 `N0`{.Agda} 处保存的零，它的集合满足 `sglEmpty`{.Agda}。目标是成员关系，所以 `recΩ`{.Agda} 打开这些存在量化：先是 `E`{.Agda} 的成员 `p`{.Agda}，然后是由 `sndEx`{.Agda} 拆出的集合 `F`{.Agda}、容器 `s`{.Agda}、等式 `qp`{.Agda} 与满足关系 `hF`{.Agda}。
<!--ja-->
**証明** 長さ 0 では、基底の節 `hbase`{.Agda} が `E`{.Agda} の項目を与える。その数項は `N0`{.Agda} に保持された零であり、その集合は `sglEmpty`{.Agda} を満たす。目標は所属なので、`recΩ`{.Agda} が存在量化を開く。まず `E`{.Agda} の要素 `p`{.Agda} を開き、次に `sndEx`{.Agda} による分解で集合 `F`{.Agda}、容器 `s`{.Agda}、等式 `qp`{.Agda}、充足 `hF`{.Agda} を得る。
<!--/-->

```agda
  entry-in 0 = recΩ (pr (# 0) ((envSet W 0) .fst) ∈ Ev)
    (λ { (p , (p∈ , hs)) → recΩ (pr (# 0) ((envSet W 0) .fst) ∈ Ev)
      (λ { (F , s , (qp , hF)) →
```

<!--en-->
The equation `qp`{.Agda} says that `p`{.Agda} is the pair of the numeral at `N0`{.Agda} with `F`{.Agda}. The hypothesis `qN0`{.Agda} replaces the numeral by `# 0`{.Agda}, and `sglEmpty-out`{.Agda} replaces `F`{.Agda} by `envSet W 0`{.Agda}. Along the composite, the membership `p∈`{.Agda} becomes membership of the standard entry.
<!--zh-->
等式 `qp`{.Agda} 说 `p`{.Agda} 是 `N0`{.Agda} 处的数码与 `F`{.Agda} 的有序对。假设 `qN0`{.Agda} 把数码换成 `# 0`{.Agda}，`sglEmpty-out`{.Agda} 把 `F`{.Agda} 换成 `envSet W 0`{.Agda}。沿这条复合等式，成员关系 `p∈`{.Agda} 成为标准条目的成员关系。
<!--ja-->
等式 `qp`{.Agda} は、`p`{.Agda} が `N0`{.Agda} の数項と `F`{.Agda} の対であることを述べる。仮定 `qN0`{.Agda} が数項を `# 0`{.Agda} に置き換え、`sglEmpty-out`{.Agda} が `F`{.Agda} を `envSet W 0`{.Agda} に置き換える。この合成に沿って、所属 `p∈`{.Agda} は標準項目の所属になる。
<!--/-->

```agda
        subst (λ u → u ∈ᵗ Ev)
          (qp ∙ cong₂ pr qN0 (SglEmpty.sglEmpty-out W i0 (F ∷ s ∷ p ∷ γ) hF))
          p∈ })
```

<!--en-->
The split comes from `sndEx-out`{.Agda} applied to the satisfaction `hs`{.Agda}, and the outermost existential is the base clause `hbase`{.Agda}.
<!--zh-->
拆分来自 `sndEx-out`{.Agda} 作用于满足关系 `hs`{.Agda}，最外层的存在量化就是基子句 `hbase`{.Agda}。
<!--ja-->
分解は充足 `hs`{.Agda} に `sndEx-out`{.Agda} を適用して得られ、最も外側の存在量化は基底の節 `hbase`{.Agda} である。
<!--/-->

```agda
      (sndEx-out i0 (sh 1 N0) (sglEmpty i0) (p ∷ γ) hs) })
    hbase
```

<!--en-->
For the successor, the induction hypothesis puts the standard entry for `k`{.Agda} in `E`{.Agda}. The upward clause `hup`{.Agda}, read at that entry, gives an entry `(n' , F')`{.Agda} of `E`{.Agda} with `n'`{.Agda} the successor of `# k`{.Agda} and `F'`{.Agda} the cons image of `envSet W k`{.Agda}. The goal is a membership, so `recΩ`{.Agda} opens it, and `bothEx-out`{.Agda} splits it as in the step case of `entry-out`{.Agda}.
<!--zh-->
对后继，归纳假设把 `k`{.Agda} 的标准条目放入 `E`{.Agda}。向上子句 `hup`{.Agda} 在该条目处读出，给出 `E`{.Agda} 的一个条目 `(n' , F')`{.Agda}，其中 `n'`{.Agda} 是 `# k`{.Agda} 的后继，`F'`{.Agda} 是 `envSet W k`{.Agda} 的 cons 像。目标是成员关系，所以 `recΩ`{.Agda} 打开它，`bothEx-out`{.Agda} 按 `entry-out`{.Agda} 步骤情形中的方式拆开它。
<!--ja-->
後者については、帰納法の仮定が `k`{.Agda} の標準項目を `E`{.Agda} に入れる。上向きの節 `hup`{.Agda} をその項目で読むと、`n'`{.Agda} が `# k`{.Agda} の後者で `F'`{.Agda} が `envSet W k`{.Agda} の cons 像である `E`{.Agda} の項目 `(n' , F')`{.Agda} が得られる。目標は所属なので `recΩ`{.Agda} がそれを開き、`bothEx-out`{.Agda} が `entry-out`{.Agda} の段階の場合と同じように分解する。
<!--/-->

```agda
  entry-in (suc k) = recΩ (pr (# (suc k)) ((envSet W (suc k)) .fst) ∈ Ev)
    (λ { (p' , (p'∈ , hb)) → recΩ (pr (# (suc k)) ((envSet W (suc k)) .fst) ∈ Ev)
      (λ { (n' , F' , s' , (qp' , (hsuc , hci))) →
```

<!--en-->
By `suc-out`{.Agda}, `n'`{.Agda} is the successor of `# k`{.Agda}, which is `# (suc k)`{.Agda}, and by `consImage-out`{.Agda}, `F'`{.Agda} is `envSet W (suc k)`{.Agda}. The equation `qp'`{.Agda}, followed by these two coordinate equations, carries the membership `p'∈`{.Agda} to the standard entry for `suc k`{.Agda}.
<!--zh-->
由 `suc-out`{.Agda}，`n'`{.Agda} 是 `# k`{.Agda} 的后继，也就是 `# (suc k)`{.Agda}；由 `consImage-out`{.Agda}，`F'`{.Agda} 是 `envSet W (suc k)`{.Agda}。等式 `qp'`{.Agda} 接上这两个坐标的等式，把成员关系 `p'∈`{.Agda} 搬运到 `suc k`{.Agda} 的标准条目。
<!--ja-->
`suc-out`{.Agda} により `n'`{.Agda} は `# k`{.Agda} の後者、すなわち `# (suc k)`{.Agda} であり、`consImage-out`{.Agda} により `F'`{.Agda} は `envSet W (suc k)`{.Agda} である。等式 `qp'`{.Agda} にこの二つの座標の等式を続けると、所属 `p'∈`{.Agda} が `suc k`{.Agda} の標準項目へ運ばれる。
<!--/-->

```agda
        let δ' = F' ∷ n' ∷ s' ∷ p' ∷ δ
        in subst (λ u → u ∈ᵗ Ev)
             (qp' ∙ cong₂ pr (suc-out i5 i1 δ' hsuc)
                             (ConsImageRead.consImage-out i0 i4 (sh 8 w) δ' W qw k refl hci))
             p'∈ })
```

<!--en-->
The split is `bothEx-out`{.Agda} applied to the body `hb`{.Agda}. The existential itself is `useBoth`{.Agda} reading the upward clause `hup`{.Agda} at the standard entry for `k`{.Agda}, taken as the constructible set `pS`{.Agda} and in `E`{.Agda} by the induction hypothesis `entry-in k`{.Agda}.
<!--zh-->
拆分是 `bothEx-out`{.Agda} 作用于公式体 `hb`{.Agda}。存在量化本身来自 `useBoth`{.Agda}：它在 `k`{.Agda} 的标准条目处读出向上子句 `hup`{.Agda}，该条目取为可构造集合 `pS`{.Agda}，并由归纳假设 `entry-in k`{.Agda} 属于 `E`{.Agda}。
<!--ja-->
分解は本体 `hb`{.Agda} に `bothEx-out`{.Agda} を適用したものである。存在量化自体は、`useBoth`{.Agda} が `k`{.Agda} の標準項目で上向きの節 `hup`{.Agda} を読んだものである。その項目は構成可能集合 `pS`{.Agda} として取られ、帰納法の仮定 `entry-in k`{.Agda} により `E`{.Agda} に属する。
<!--/-->

```agda
      (bothEx-out i0 (upBody w) (p' ∷ δ) hb) })
    (useBoth i0 (pS ∷ γ) (nn k) (envSet W k) refl (towerUp E w) (hup pS (entry-in k)))
    where
```

<!--en-->
The local definitions are the standard entry for `k`{.Agda} as a constructible set `pS`{.Agda}, the container `c`{.Agda} of its two coordinates, and the extended environment `δ`{.Agda}.
<!--zh-->
局部定义是：`k`{.Agda} 的标准条目作为可构造集合 `pS`{.Agda}，保存它两个坐标的容器 `c`{.Agda}，以及扩张后的环境 `δ`{.Agda}。
<!--ja-->
局所定義は、構成可能集合としての `k`{.Agda} の標準項目 `pS`{.Agda}、その二つの座標のコンテナ `c`{.Agda}、拡張した環境 `δ`{.Agda} である。
<!--/-->

```agda
    pS : S
    pS = down (lookup E γ) (pr (# k) ((envSet W k) .fst)) (entry-in k)
    c = container pS (nn k) (envSet W k) refl
    δ : Vec S (4 + m)
    δ = envSet W k ∷ nn k ∷ c .fst ∷ pS ∷ γ
```

</div>
</details>

<!--en-->
## The tower satisfies its description

The converse of the previous section asks whether the constructed tower satisfies `towerAt`{.Agda}. Suppose that the position `E`{.Agda} holds the tower of `W`{.Agda}, the position `w`{.Agda} holds `W`{.Agda}, and the position `N0`{.Agda} holds the numeral zero. Then the base clause, the upward clause and the downward clause all hold. The proof uses the two directions of membership in the tower, `tower-in′`{.Agda} and `tower-out`{.Agda}, to pass between members of `E`{.Agda} and standard entries.
<!--zh-->
## 塔满足它的描述

上一节的逆问题是：所构造的塔是否满足 `towerAt`{.Agda}。设位置 `E`{.Agda} 保存 `W`{.Agda} 的塔，位置 `w`{.Agda} 保存 `W`{.Agda}，位置 `N0`{.Agda} 保存数码零。那么基子句、向上子句与向下子句都成立。证明用塔的成员关系的两个方向 `tower-in′`{.Agda} 与 `tower-out`{.Agda}，在 `E`{.Agda} 的成员与标准条目之间往返。
<!--ja-->
## 塔はその記述を満たす

前の節の逆は、構成された塔が `towerAt`{.Agda} を満たすかという問いである。位置 `E`{.Agda} が `W`{.Agda} の塔を、位置 `w`{.Agda} が `W`{.Agda} を、位置 `N0`{.Agda} が数項の零を保持するとする。このとき、基底の節、上向きの節、下向きの節がすべて成り立つ。証明は、塔への所属の二つの向き `tower-in′`{.Agda} と `tower-out`{.Agda} を使って、`E`{.Agda} の要素と標準項目の間を行き来する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module TowerHolds {m : ℕ} (E w N0 : Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (qE : (lookup E γ) .fst ≡ (Tower.tower W) .fst)
  (qN0 : (lookup N0 γ) .fst ≡ # 0) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Every standard entry belongs to `E`{.Agda}, because `E`{.Agda} holds the tower and `tower-in′`{.Agda} puts the entry in the tower. The abbreviation `Ev`{.Agda} is the set at the position `E`{.Agda}.
<!--zh-->
每个标准条目都属于 `E`{.Agda}，因为 `E`{.Agda} 保存塔，而 `tower-in′`{.Agda} 把该条目放入塔中。缩写 `Ev`{.Agda} 是位置 `E`{.Agda} 处的集合。
<!--ja-->
各標準項目は `E`{.Agda} に属する。`E`{.Agda} は塔を保持し、`tower-in′`{.Agda} が項目を塔に入れるからである。略記 `Ev`{.Agda} は位置 `E`{.Agda} の集合である。
<!--/-->

```agda
  private
    Ev = (lookup E γ) .fst

    entry∈ : (k : ℕ) → pr (# k) ((envSet W k) .fst) ∈ᵗ Ev
    entry∈ k = subst (λ u → pr (# k) ((envSet W k) .fst) ∈ᵗ u) (sym qE) (Tower.tower-in′ W k)
```

<!--en-->
The standard entry for `k`{.Agda} becomes a constructible set `entryS k`{.Agda}, by transitivity, so that it can fill a slot of an environment.
<!--zh-->
`k`{.Agda} 的标准条目由传递性成为可构造集合 `entryS k`{.Agda}，使它可以填入环境的槽位。
<!--ja-->
`k`{.Agda} の標準項目は推移性により構成可能集合 `entryS k`{.Agda} になり、環境のスロットを満たせる。
<!--/-->

```agda
    entryS : (k : ℕ) → S
    entryS k = down (lookup E γ) (pr (# k) ((envSet W k) .fst)) (entry∈ k)
```

<!--en-->
Conversely, every member of `E`{.Agda} is merely a standard entry, by `tower-out`{.Agda} and the fact that `E`{.Agda} holds the tower.
<!--zh-->
反过来，`E`{.Agda} 的每个成员仅仅是标准条目，这由 `tower-out`{.Agda} 以及 `E`{.Agda} 保存塔得到。
<!--ja-->
逆に、`E`{.Agda} の各要素は標準項目であり、これは `tower-out`{.Agda} と、`E`{.Agda} が塔を保持することによる。
<!--/-->

```agda
    read : (p : S) → p .fst ∈ᵗ Ev → ∥ Σ[ k ∶ ℕ ] (p .fst ≡ pr (# k) ((envSet W k) .fst)) ∥♯[ ℓ ]
    read p p∈ = Tower.tower-out W p (subst (λ u → p .fst ∈ᵗ u) qE p∈)
```

<!--en-->
**Theorem** (`holds`{.Agda}) Under these hypotheses the environment satisfies `towerAt E w N0`{.Agda}. The satisfaction is the triple of the base clause, the upward clause and the downward clause, which we prove separately as `hbase`{.Agda}, `hup`{.Agda} and `hdown`{.Agda} and combine by `towerAt-in`{.Agda}.
<!--zh-->
**定理** (`holds`{.Agda}) 在这些假设下，环境满足 `towerAt E w N0`{.Agda}。满足关系是基子句、向上子句与向下子句的三元组，我们分别证明为 `hbase`{.Agda}、`hup`{.Agda} 与 `hdown`{.Agda}，再由 `towerAt-in`{.Agda} 合成。
<!--ja-->
**定理** (`holds`{.Agda}) これらの仮定のもとで、環境は `towerAt E w N0`{.Agda} を満たす。充足は、基底の節、上向きの節、下向きの節の三つ組であり、それらを `hbase`{.Agda}、`hup`{.Agda}、`hdown`{.Agda} として別々に証明し、`towerAt-in`{.Agda} で合わせる。
<!--/-->

```agda
  holds : ⟨ γ ⊨̃ towerAt E w N0 ⟩♯
  holds = towerAt-in E w N0 γ hbase hup hdown
    where
```

<!--en-->
The base clause asks for an entry of `E`{.Agda} that is the numeral zero paired with a set satisfying `sglEmpty`{.Agda}.
<!--zh-->
基子句要求 `E`{.Agda} 中有一个条目，它是数码零与一个满足 `sglEmpty`{.Agda} 的集合所成的对。
<!--ja-->
基底の節は、数項の零と、`sglEmpty`{.Agda} を満たす集合との対である `E`{.Agda} の項目を要求する。
<!--/-->

```agda
    hbase : ⟨ γ ⊨̃ ∃̇∈ (var E) (sndEx i0 (sh 1 N0) (sglEmpty i0)) ⟩♯
```

<!--en-->
**Proof** The witness is the standard entry for zero, which belongs to `E`{.Agda} by `entry∈`{.Agda}.
<!--zh-->
**证明** 见证是零的标准条目，它由 `entry∈`{.Agda} 属于 `E`{.Agda}。
<!--ja-->
**証明** 証人は零の標準項目で、`entry∈`{.Agda} により `E`{.Agda} に属する。
<!--/-->

```agda
    hbase = ∣ entryS 0 , ( entry∈ 0
```

<!--en-->
The lemma `fillSnd`{.Agda} supplies the pair structure. The first coordinate is the numeral held at `N0`{.Agda}, the second is the set `envSet W 0`{.Agda}, and the equation of the entry with their pair comes from the hypothesis `qN0`{.Agda}.
<!--zh-->
引理 `fillSnd`{.Agda} 提供有序对的结构。第一坐标是 `N0`{.Agda} 处保存的数码，第二坐标是集合 `envSet W 0`{.Agda}，条目与它们的有序对相等的等式来自假设 `qN0`{.Agda}。
<!--ja-->
補題 `fillSnd`{.Agda} が対の構造を与える。第一座標は `N0`{.Agda} に保持された数項、第二座標は集合 `envSet W 0`{.Agda} であり、項目がそれらの対に等しいという等式は仮定 `qN0`{.Agda} から来る。
<!--/-->

```agda
      , fillSnd i0 (entryS 0 ∷ γ) (lookup N0 γ) (envSet W 0)
          (cong (λ a → pr a ((envSet W 0) .fst)) (sym qN0))
          (sglEmpty i0)
```

<!--en-->
The set satisfies `sglEmpty`{.Agda} by `sglEmpty-in`{.Agda}, in the environment that `fillSnd`{.Agda} prepares: the set, the container of the two coordinates, and the entry. The last two arguments say that the position `sh 1 N0`{.Agda}, which is `N0`{.Agda} moved past the entry, holds the first coordinate, by `refl`{.Agda}.
<!--zh-->
该集合由 `sglEmpty-in`{.Agda} 满足 `sglEmpty`{.Agda}，所在的环境是 `fillSnd`{.Agda} 准备好的：集合、两个坐标的容器，以及条目。最后两个参数说位置 `sh 1 N0`{.Agda}，即越过条目移位后的 `N0`{.Agda}，保存第一坐标，这由 `refl`{.Agda} 成立。
<!--ja-->
その集合は `sglEmpty-in`{.Agda} により `sglEmpty`{.Agda} を満たす。環境は `fillSnd`{.Agda} が用意したもので、集合、二つの座標の容器、項目からなる。最後の二つの引数は、項目を越えてずらした `N0`{.Agda} である位置 `sh 1 N0`{.Agda} が第一座標を保持することを述べ、これは `refl`{.Agda} で成り立つ。
<!--/-->

```agda
          (SglEmpty.sglEmpty-in W i0
            (envSet W 0 ∷ container (lookup i0 (entryS 0 ∷ γ)) (lookup N0 γ) (envSet W 0)
               (cong (λ a → pr a ((envSet W 0) .fst)) (sym qN0)) .fst ∷ entryS 0 ∷ γ) refl)
          (sh 1 N0) refl ) ∣♯
```

<!--en-->
The upward clause says that every pair in `E`{.Agda} has a successor entry in `E`{.Agda}.
<!--zh-->
向上子句说，`E`{.Agda} 中的每个有序对在 `E`{.Agda} 中都有后继条目。
<!--ja-->
上向きの節は、`E`{.Agda} の各対が `E`{.Agda} に後続の項目をもつことを述べる。
<!--/-->

```agda
    hup : (p : S) → p .fst ∈ᵗ Ev → ⟨ (p ∷ γ) ⊨̃ bothAll i0 (towerUp E w) ⟩♯
```

<!--en-->
The lemma `bothAll-in`{.Agda} reduces the claim to a pair `(n , F)`{.Agda} with an equation `e`{.Agda} of `p`{.Agda} with the ambient pair. By `read`{.Agda}, the member `p`{.Agda} is merely a standard entry for some `k`{.Agda}, and `recΩ`{.Agda} opens that, since the goal is a satisfaction, a null proposition.
<!--zh-->
引理 `bothAll-in`{.Agda} 把断言化归为一个有序对 `(n , F)`{.Agda}，连同 `p`{.Agda} 与外围有序对相等的等式 `e`{.Agda}。由 `read`{.Agda}，成员 `p`{.Agda} 仅仅是某个 `k`{.Agda} 的标准条目，`recΩ`{.Agda} 打开它，因为目标是满足关系，是零化命题。
<!--ja-->
補題 `bothAll-in`{.Agda} が主張を、対 `(n , F)`{.Agda} と、`p`{.Agda} が周囲の順序対に等しいという等式 `e`{.Agda} に帰着させる。`read`{.Agda} により、要素 `p`{.Agda} はある `k`{.Agda} の標準項目であり、目標が充足、すなわち零化命題なので、`recΩ`{.Agda} がそれを開く。
<!--/-->

```agda
    hup p p∈ = bothAll-in i0 (towerUp E w) (p ∷ γ) (λ n F s s∈ n∈ F∈ e →
      recΩ ((F ∷ n ∷ s ∷ p ∷ γ) ⊨̃ towerUp E w)
        (λ { (k , qp) →
```

<!--en-->
Then `pr-inj`{.Agda} gives the equations `q`{.Agda} of the numeral and the set with the standard ones. The witness will be the successor entry `entryS (suc k)`{.Agda}. The environment `δ1`{.Agda} puts it in front, `c'`{.Agda} is the container of its two coordinates, and `δ2`{.Agda} is the environment in which the body `upBody`{.Agda} is read.
<!--zh-->
随后 `pr-inj`{.Agda} 给出数码和集合与标准者相等的等式 `q`{.Agda}。见证将是后继条目 `entryS (suc k)`{.Agda}。环境 `δ1`{.Agda} 把它放在最前，`c'`{.Agda} 是它两个坐标的容器，`δ2`{.Agda} 是读出公式体 `upBody`{.Agda} 的环境。
<!--ja-->
次に `pr-inj`{.Agda} が、数項と集合が標準のものに等しいという等式 `q`{.Agda} を与える。証人は後続の項目 `entryS (suc k)`{.Agda} になる。環境 `δ1`{.Agda} はそれを先頭に置き、`c'`{.Agda} はその二つの座標の容器、`δ2`{.Agda} は本体 `upBody`{.Agda} を読む環境である。
<!--/-->

```agda
          let q = pr-inj (sym e ∙ qp)
              δ1 = entryS (suc k) ∷ F ∷ n ∷ s ∷ p ∷ γ
              c' = container (lookup i0 δ1) (nn (suc k)) (envSet W (suc k)) refl
              δ2 = envSet W (suc k) ∷ nn (suc k) ∷ c' .fst ∷ δ1
```

<!--en-->
The successor entry belongs to `E`{.Agda} by `entry∈`{.Agda}, and `fillBoth`{.Agda} reduces the satisfaction of `upBody`{.Agda} to its two conjuncts.
<!--zh-->
后继条目由 `entry∈`{.Agda} 属于 `E`{.Agda}，`fillBoth`{.Agda} 把 `upBody`{.Agda} 的满足关系化归为它的两个合取项。
<!--ja-->
後続の項目は `entry∈`{.Agda} により `E`{.Agda} に属し、`fillBoth`{.Agda} が `upBody`{.Agda} の充足をその二つの連言項に帰着させる。
<!--/-->

```agda
          in ∣ entryS (suc k) , ( entry∈ (suc k)
             , fillBoth i0 δ1 (nn (suc k)) (envSet W (suc k)) refl (upBody w)
```

<!--en-->
The numeral is the successor by `suc-in`{.Agda}, because `n`{.Agda} is `# k`{.Agda} by `q .fst`{.Agda}. The set is the cons image by `consImage-in`{.Agda}, with `q .snd`{.Agda} identifying `F`{.Agda} with `envSet W k`{.Agda}. The pair `(k , qp)`{.Agda} that started the argument comes from `read p p∈`{.Agda}.
<!--zh-->
数码是后继，由 `suc-in`{.Agda} 给出，因为由 `q .fst`{.Agda}，`n`{.Agda} 是 `# k`{.Agda}。集合是 cons 像，由 `consImage-in`{.Agda} 给出，其中 `q .snd`{.Agda} 把 `F`{.Agda} 等同于 `envSet W k`{.Agda}。论证开头的 `(k , qp)`{.Agda} 来自 `read p p∈`{.Agda}。
<!--ja-->
数項が後者であることは `suc-in`{.Agda} による。`q .fst`{.Agda} により `n`{.Agda} は `# k`{.Agda} だからである。集合が cons 像であることは `consImage-in`{.Agda} により、そこで `q .snd`{.Agda} が `F`{.Agda} を `envSet W k`{.Agda} と同一視する。議論の始めの `(k , qp)`{.Agda} は `read p p∈`{.Agda} から来る。
<!--/-->

```agda
                 ( suc-in i5 i1 δ2 (cong sucV (sym (q .fst)))
                 , ConsImageRead.consImage-in i0 i4 (sh 8 w) δ2 W qw k (q .snd) refl ) ) ∣♯ })
        (read p p∈))
```

<!--en-->
The downward clause says that every pair in `E`{.Agda} is the base entry or has a predecessor in `E`{.Agda}.
<!--zh-->
向下子句说，`E`{.Agda} 中的每个有序对要么是基条目，要么在 `E`{.Agda} 中有前驱。
<!--ja-->
下向きの節は、`E`{.Agda} の各対が基底の項目であるか、`E`{.Agda} に前者をもつことを述べる。
<!--/-->

```agda
    hdown : (p : S) → p .fst ∈ᵗ Ev → ⟨ (p ∷ γ) ⊨̃ bothAll i0 (towerDown E w N0) ⟩♯
```

<!--en-->
The reduction to a pair and the opening of `read`{.Agda} are as before, and the proof splits on the number `k`{.Agda} of the standard entry.
<!--zh-->
化归为有序对与打开 `read`{.Agda} 的做法同前，证明对标准条目的数 `k`{.Agda} 分情形。
<!--ja-->
対への帰着と `read`{.Agda} を開くことは先ほどと同じで、証明は標準項目の数 `k`{.Agda} で場合分けする。
<!--/-->

```agda
    hdown p p∈ = bothAll-in i0 (towerDown E w N0) (p ∷ γ) (λ n F s s∈ n∈ F∈ e →
      recΩ ((F ∷ n ∷ s ∷ p ∷ γ) ⊨̃ towerDown E w N0)
```

<!--en-->
If `k`{.Agda} is zero, the pair is the base entry: the numeral equals the one held at `N0`{.Agda}, by `pr-inj`{.Agda}, and the set satisfies `sglEmpty`{.Agda} by `sglEmpty-in`{.Agda}, which gives the left alternative.
<!--zh-->
若 `k`{.Agda} 为零，该有序对是基条目：数码由 `pr-inj`{.Agda} 等于 `N0`{.Agda} 处所保存的数码，集合由 `sglEmpty-in`{.Agda} 满足 `sglEmpty`{.Agda}，得到左分支。
<!--ja-->
`k`{.Agda} が零なら、対は基底の項目である。数項は `pr-inj`{.Agda} により `N0`{.Agda} に保持されたものに等しく、集合は `sglEmpty-in`{.Agda} により `sglEmpty`{.Agda} を満たし、これが左の選択肢を与える。
<!--/-->

```agda
        (λ { (0 , qp) →
          let q = pr-inj (sym e ∙ qp)
          in ∣ inl (q .fst ∙ sym qN0 , SglEmpty.sglEmpty-in W i0 (F ∷ n ∷ s ∷ p ∷ γ) (q .snd)) ∣♯
```

<!--en-->
If `k`{.Agda} is a successor `suc j`{.Agda}, the witness is the predecessor entry `entryS j`{.Agda}. The environments `δ1`{.Agda} and `δ2`{.Agda} and the container `c'`{.Agda} are prepared as in `hup`{.Agda}, now around the predecessor.
<!--zh-->
若 `k`{.Agda} 是后继 `suc j`{.Agda}，见证是前驱条目 `entryS j`{.Agda}。环境 `δ1`{.Agda}、`δ2`{.Agda} 与容器 `c'`{.Agda} 按 `hup`{.Agda} 中的方式准备，只是现在围绕前驱。
<!--ja-->
`k`{.Agda} が後者 `suc j`{.Agda} なら、証人は前者の項目 `entryS j`{.Agda} である。環境 `δ1`{.Agda}、`δ2`{.Agda} と容器 `c'`{.Agda} は `hup`{.Agda} と同じように用意するが、今度は `entryS j`{.Agda} のまわりに置く。
<!--/-->

```agda
           ; (suc j , qp) →
          let q = pr-inj (sym e ∙ qp)
              δ1 = entryS j ∷ F ∷ n ∷ s ∷ p ∷ γ
              c' = container (lookup i0 δ1) (nn j) (envSet W j) refl
              δ2 = envSet W j ∷ nn j ∷ c' .fst ∷ δ1
```

<!--en-->
The predecessor belongs to `E`{.Agda} by `entry∈`{.Agda}, and `fillBoth`{.Agda} reduces `downBody`{.Agda} to its two conjuncts.
<!--zh-->
前驱由 `entry∈`{.Agda} 属于 `E`{.Agda}，`fillBoth`{.Agda} 把 `downBody`{.Agda} 化归为它的两个合取项。
<!--ja-->
項目 `entryS j`{.Agda} は `entry∈`{.Agda} により `E`{.Agda} に属し、`fillBoth`{.Agda} が `downBody`{.Agda} をその二つの連言項に帰着させる。
<!--/-->

```agda
          in ∣ inr ∣ entryS j , ( entry∈ j
             , fillBoth i0 δ1 (nn j) (envSet W j) refl (downBody w)
```

<!--en-->
The numeral `n`{.Agda} is the successor of `# j`{.Agda} by `suc-in`{.Agda}, since `q .fst`{.Agda} identifies it with `# (suc j)`{.Agda}, and `F`{.Agda} is the cons image of `envSet W j`{.Agda} by `consImage-in`{.Agda}. This gives the right alternative, whose witness is wrapped in its own sheaf existential.
<!--zh-->
由 `suc-in`{.Agda}，数码 `n`{.Agda} 是 `# j`{.Agda} 的后继，因为 `q .fst`{.Agda} 把它等同于 `# (suc j)`{.Agda}；由 `consImage-in`{.Agda}，`F`{.Agda} 是 `envSet W j`{.Agda} 的 cons 像。这给出右分支，它的见证包在自己的层化存在量化之中。
<!--ja-->
`suc-in`{.Agda} により、数項 `n`{.Agda} は `# j`{.Agda} の後者である。`q .fst`{.Agda} がそれを `# (suc j)`{.Agda} と同一視するからである。`consImage-in`{.Agda} により、`F`{.Agda} は `envSet W j`{.Agda} の cons 像である。これが右の選択肢を与え、その証人はそれ自身の層化存在量化に包まれる。
<!--/-->

```agda
                 ( suc-in i1 i5 δ2 (q .fst)
                 , ConsImageRead.consImage-in i4 i0 (sh 8 w) δ2 W qw j refl (q .snd) ) ) ∣♯ ∣♯ })
        (read p p∈))
```

</div>
</details>

<!--en-->
## Recap

The environment tower has two descriptions, and they agree. The construction pairs each numeral with its environment set of values in `W`{.Agda} and cuts the pairs out of a bound by an unbounded separating formula. The formula `towerAt`{.Agda} uses only bounded quantifiers and says that a set contains the base entry, the successor of each pair, and a predecessor or the base for each pair. The constructed tower satisfies `towerAt`{.Agda}, and every set that satisfies it has exactly the standard entries among its pair members. The two links between the descriptions are the faithfulness of `sglEmpty`{.Agda} for the environment set of length zero and of `consImage`{.Agda} for the step to the next length. The next chapter constructs the set of all formula codes of every arity.
<!--zh-->
## 小结

环境塔有两种描述，它们一致。构造把每个数码与它在 `W`{.Agda} 上取值的环境集配成对，并用无界的分离公式从界中切出这些对。公式 `towerAt`{.Agda} 只使用有界量词，说一个集合含有基条目、每个有序对的后继，以及每个有序对的前驱或基。所构造的塔满足 `towerAt`{.Agda}，而每个满足它的集合，其有序对成员中恰有标准条目。两种描述之间的两个环节是：`sglEmpty`{.Agda} 对长度为零的环境集的忠实性，以及 `consImage`{.Agda} 对到下一长度的一步的忠实性。下一章构造每个元数下的全体公式码之集。
<!--ja-->
## まとめ

環境の塔には二つの記述があり、両者は一致する。構成は、各数項を `W`{.Agda} に値をもつ環境集合と対にし、非有界な分出の論理式で上界からそれらの対を切り出す。論理式 `towerAt`{.Agda} は有界量化子だけを使い、集合が基底の項目、各対の後続、各対の前者または基底を含むことを述べる。構成された塔は `towerAt`{.Agda} を満たし、これを満たす任意の集合は、対である要素のうちにちょうど標準項目をもつ。二つの記述の間の二つの環は、長さ 0 の環境集合についての `sglEmpty`{.Agda} の忠実性と、次の長さへの一歩についての `consImage`{.Agda} の忠実性である。次の章は、すべてのアリティの論理式の符号全体の集合を構成する。
<!--/-->
