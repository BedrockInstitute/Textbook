```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Injecting an infinite constructible stage into its index
<!--zh-->
# 把无穷可构造层单射到其指标
<!--ja-->
# 無限構成可能段階をその添字へ単射する
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter proves the stage estimate used in GCH: for an infinite constructible ordinal, the corresponding stage admits an internal coded injection into the ordinal (`stage-counted`{.Agda}). The proof combines condensation of a Skolem hull, the counting of hulls and a cardinal representative of the ordinal. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing. It uses neither directly. Both are passed on to the chapters it imports, where null resizing is spent, for instance, on counting a Skolem hull and on finding a cardinal representative (`cardOf`{.Agda}).
<!--zh-->
本章证明 GCH 所用的[层]{.term-ref #stage}估计：对无穷的可构造序数，相应的[层]{.term-ref #stage}有到该序数的内部编码单射 (`stage-counted`{.Agda})。证明结合 Skolem 壳的凝聚、壳的计数与该序数的基数代表。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。本章自身不直接使用它们，而是把两者传给所导入的各章；零化命题降级在那些章中用于计数 Skolem 壳和寻找基数代表 (`cardOf`{.Agda}) 等处。
<!--ja-->
本章は GCH に用いる段階の評価を証明する。無限な構成可能順序数に対して、対応する段階からその順序数への内部の符号化された単射が存在する (`stage-counted`{.Agda})。証明は、Skolem 包の凝縮、包の計数、その順序数の基数代表を組み合わせる。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。本章自身はどちらも直接には使わず、導入する各章へ渡す。それらの章では、零化命題リサイズがたとえば Skolem 包の計数や基数代表の探索 (`cardOf`{.Agda}) に使われる。
<!--/-->

```agda
module L.GCH.StageInjection {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import V.Description using ( NullResizing→Description )
open import Base.DoubleNegationSheaf using ( isNull; null∧; ⟨_⟩♯; rec♯; bind♯; extract )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_ )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; trunc; 𝒮ᵥ; isSheafV♯; nullPath )
open import V.Constructions {ℓ} Ω♯r using ( ∅; ω; sucV; self∈sucV )
open import V.Collapse {ℓ} Ω♯r using ( isExt )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono; Lset-trans; L≡; _⊨_ )
open import L.Ordinal {ℓ} Ω♯r using ( #∈ω; suc-ord )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( ord∈Lset→∈; ordL )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( sucʟ; sucʟ-fst )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem )
open import L.Cardinal {ℓ} Ω♯r using ( InjL; IsCardinalL )
open import L.GCH.Assembly {ℓ} nr Ω♯r using ( StageCountedCoded )
open import L.InjectionComposition {ℓ} (NullResizing→Description nr) Ω♯r using ( inclusion-coded; injl-trans )
open import L.GCH.CardinalRepresentative {ℓ} nr Ω♯r using ( cardOf )
open import L.DefinableInjection {ℓ} (NullResizing→Description nr) Ω♯r using ( DefinableMap; module Inj )
open import L.GCH.SkolemHull {ℓ} Ω♯r
  using ( module Frame; module HullStage; module HullElemDown )
open import L.GCH.ConstructibleHull {ℓ} nr Ω♯r using ( module PiIn; module Condense′ )
open import L.GCH.CardinalSquareLaw {ℓ} nr Ω♯r using ( ω⊆; no-fin; module Shift )
open import L.GCH.AdequateStages {ℓ} nr Ω♯r using ( superadequate-above; Superadequate )
open import L.GCH.StageCountingTools {ℓ} nr Ω♯r using ( move )
open import L.GCH.HullCounting {ℓ} nr Ω♯r using ( ord⊆Lset; module Count )
```

<!--en-->
## Counting a stage by condensing a hull

The stage `Lset δ`{.Agda} of an infinite constructible ordinal `δ`{.Agda} collects the sets that are definable over the earlier stages, and nothing in its construction says how many sets that is. The estimate we need is that `Lset δ`{.Agda} is no larger than `δ`{.Agda}, in the form of a coded injection, an injection that is itself a constructible set. The argument is the classical one by condensation. Take a stage `Lset lam`{.Agda} far above `δ`{.Agda}, and inside it the Skolem hull `M`{.Agda} of a start set `X`{.Agda} that is transitive and has `δ`{.Agda} as a member. The hull is an elementary substructure of the stage, so its Mostowski collapse is again a stage, `Lset β`{.Agda}. The collapse fixes the elements of the transitive set `X`{.Agda}, so `δ`{.Agda} belongs to `β`{.Agda}, the stage `Lset δ`{.Agda} lies inside `Lset β`{.Agda}, and the inverse of the collapse injects `Lset β`{.Agda} into the hull.

It remains to bound the size of the hull. The counting of hulls says that the hull of a start set which injects into an infinite cardinal `μ`{.Agda} injects into `μ`{.Agda} as well. The ordinal `δ`{.Agda} need not be a cardinal, so we use a cardinal representative `μ`{.Agda} of `δ`{.Agda}: an infinite cardinal with coded injections in both directions between it and `δ`{.Agda}, which `cardOf`{.Agda} provides. The stage then injects into `δ`{.Agda} by the chain from `Lset δ`{.Agda} to `Lset β`{.Agda}, to the hull, to `μ`{.Agda} and back to `δ`{.Agda}.

Two submodules carry out the plan. The module `Site`{.Agda} is stated for an arbitrary start set `X`{.Agda}: it turns the collapse of the hull into a coded injection of `Lset β`{.Agda} into the hull. The module `At`{.Agda} chooses the start set `sucV δ`{.Agda} and assembles the chain.
<!--zh-->
## 借助壳的凝聚来计数层

无穷可构造序数 `δ`{.Agda} 的[层]{.term-ref #stage} `Lset δ`{.Agda} 收集的是在更早各层之上可定义的集合，而它的构造本身并不说明这样的集合有多少个。我们需要的估计是：`Lset δ`{.Agda} 不比 `δ`{.Agda} 大，形式是一个编码单射，即本身就是可构造集合的单射。论证是凝聚的经典论证。取一个远高于 `δ`{.Agda} 的层 `Lset lam`{.Agda}，并在其中取起始集合 `X`{.Agda} 的 Skolem 壳 `M`{.Agda}，其中 `X`{.Agda} 是传递集，并以 `δ`{.Agda} 为元素。壳是该层的初等子结构，所以它的 Mostowski 塌缩又是一个层 `Lset β`{.Agda}。塌缩固定传递集 `X`{.Agda} 的每个元素，因此 `δ`{.Agda} 属于 `β`{.Agda}，层 `Lset δ`{.Agda} 包含于 `Lset β`{.Agda}，而塌缩的逆把 `Lset β`{.Agda} 单射到壳中。

剩下的是约束壳的大小。壳的计数说：若起始集合单射到无穷基数 `μ`{.Agda}，则它的壳也单射到 `μ`{.Agda}。序数 `δ`{.Agda} 不一定是基数，所以我们取 `δ`{.Agda} 的基数代表 `μ`{.Agda}：一个无穷基数，它与 `δ`{.Agda} 之间在两个方向上都有编码单射，由 `cardOf`{.Agda} 提供。于是该层经下面这条链单射到 `δ`{.Agda}：从 `Lset δ`{.Agda} 到 `Lset β`{.Agda}，到壳，到 `μ`{.Agda}，再回到 `δ`{.Agda}。

两个子模块执行这一计划。模块 `Site`{.Agda} 对任意的起始集合 `X`{.Agda} 陈述：它把壳的塌缩变成 `Lset β`{.Agda} 到壳中的编码单射。模块 `At`{.Agda} 取起始集合 `sucV δ`{.Agda}，并把整条链装配起来。
<!--ja-->
## 包の凝縮による段階の計数

無限な構成可能順序数 `δ`{.Agda} の[段階]{.term-ref #stage} `Lset δ`{.Agda} は、それ以前の段階の上で定義可能な集合を集めたものであり、その構成自体はそうした集合がいくつあるかを教えない。必要な評価は、`Lset δ`{.Agda} が `δ`{.Agda} より大きくないことであり、その形は符号化された単射、すなわちそれ自身が構成可能集合である単射である。議論は凝縮による古典的なものである。`δ`{.Agda} よりずっと上の段階 `Lset lam`{.Agda} を取り、その中で始集合 `X`{.Agda} の Skolem 包 `M`{.Agda} を取る。ここで `X`{.Agda} は推移的で、`δ`{.Agda} を要素にもつ。包はその段階の初等部分構造なので、Mostowski 崩壊はふたたび段階 `Lset β`{.Agda} になる。崩壊は推移的集合 `X`{.Agda} の各要素を動かさないから、`δ`{.Agda} は `β`{.Agda} に属し、段階 `Lset δ`{.Agda} は `Lset β`{.Agda} に含まれ、崩壊の逆写像が `Lset β`{.Agda} を包の中へ単射に入れる。

残るのは包の大きさの評価である。包の計数は、無限基数 `μ`{.Agda} へ単射に入る始集合の包もまた `μ`{.Agda} へ単射に入ると述べる。順序数 `δ`{.Agda} が基数であるとは限らないので、`δ`{.Agda} の基数代表 `μ`{.Agda} を使う。これは、`δ`{.Agda} との間に両方向の符号化された単射をもつ無限基数であり、`cardOf`{.Agda} が与える。こうして段階は、`Lset δ`{.Agda} から `Lset β`{.Agda}、包、`μ`{.Agda} を経て `δ`{.Agda} へ戻る鎖によって、`δ`{.Agda} へ単射に入る。

二つの部分モジュールがこの計画を実行する。モジュール `Site`{.Agda} は任意の始集合 `X`{.Agda} について述べられ、包の崩壊を `Lset β`{.Agda} から包への符号化された単射に変える。モジュール `At`{.Agda} は始集合 `sucV δ`{.Agda} を選び、鎖全体を組み立てる。
<!--/-->

<!--en-->
The constructible universe has the carrier `S`{.Agda}, whose elements are sets of the cumulative hierarchy together with a proof of constructibility, and `x ∈ᵗ y`{.Agda} is the underlying type of the membership truth value of `V♯`{.Agda}. Formulas with constants from `S`{.Agda} are read by `_⊨_`{.Agda}, the satisfaction of the restriction of `V♯`{.Agda} to the constructible sets, which form a transitive class by `isL-trans`{.Agda}. The module `Ren`{.Agda} supplies the invariance of satisfaction under a renaming of variables, which the inverse of the collapse needs.
<!--zh-->
可构造宇宙的载体是 `S`{.Agda}，它的元素是累积层级中的集合连同其可构造性的证明；`x ∈ᵗ y`{.Agda} 是 `V♯`{.Agda} 中成员关系真值的底层类型。带有 `S`{.Agda} 中常元的公式由 `_⊨_`{.Agda} 解读，它是 `V♯`{.Agda} 限制到可构造集合上的满足关系，而可构造集合构成传递类，由 `isL-trans`{.Agda} 保证。模块 `Ren`{.Agda} 提供满足关系在变元改名下的不变性，塌缩的逆需要用到它。
<!--ja-->
構成可能宇宙の台は `S`{.Agda} であり、その要素は累積階層の集合とその構成可能性の証明の対である。`x ∈ᵗ y`{.Agda} は `V♯`{.Agda} の所属の真理値の基礎型である。`S`{.Agda} の定数をもつ論理式は `_⊨_`{.Agda} で読む。これは `V♯`{.Agda} を構成可能集合へ制限した構造の充足関係であり、構成可能集合が推移的クラスをなすことは `isL-trans`{.Agda} による。モジュール `Ren`{.Agda} は変数の改名のもとでの充足関係の不変性を与え、崩壊の逆写像を定義するときに必要になる。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
module Ren = Sat 𝒮ʟ id using ( Agrees; ⊨-rename )
```

<!--en-->
## The inverse of the collapse as a coded injection

The module `Site`{.Agda} fixes the data of one hull argument: a stage index `lam`{.Agda} that is closed under successor (`succλ`{.Agda}) and superadequate (`sup`{.Agda}); a start set `X`{.Agda} inside `Lset lam`{.Agda}, with `∅`{.Agda} a member of `lam`{.Agda} (`∅∈λ`{.Agda}); the proof `elem`{.Agda} that the Skolem hull of `X`{.Agda} in `Lset lam`{.Agda} is an elementary substructure; and the constructibility `X-isL`{.Agda} of `X`{.Agda}. Its result is an ordinal `β`{.Agda} and a coded injection of `Lset β`{.Agda} into the hull. The step from the collapse to an injection inside the constructible universe is the point of the module. The collapse is defined by recursion in `V♯`{.Agda}, while a coded injection must be a constructible set, so the inverse of the collapse has to be given by a formula that the constructible universe can evaluate.

Two results on constructible hulls start the argument. Condensation, `condenses′`{.Agda}, provides the ordinal `β`{.Agda} and an equation saying that the image of the collapse is the stage `Lset β`{.Agda}. The proof `M-isL`{.Agda} says that the hull `M`{.Agda} is itself constructible, in the sense of the sheaf existential defining `isL`{.Agda}: it lies in `Lset α`{.Agda} for some ordinal `α`{.Agda}.
<!--zh-->
## 把塌缩的逆写成编码单射

模块 `Site`{.Agda} 固定一次壳论证的数据：层索引 `lam`{.Agda}，它对后继封闭 (`succλ`{.Agda}) 且是超充分的 (`sup`{.Agda})；`Lset lam`{.Agda} 之内、以 `∅`{.Agda} 为元素的起始集合 `X`{.Agda}；证明 `elem`{.Agda}，说明 `X`{.Agda} 在 `Lset lam`{.Agda} 中的 Skolem 壳是初等子结构；以及 `X`{.Agda} 的可构造性 `X-isL`{.Agda}。它的结果是序数 `β`{.Agda}，以及 `Lset β`{.Agda} 到壳中的编码单射。本模块的要点，是从塌缩走到可构造宇宙内部的单射。塌缩是在 `V♯`{.Agda} 中递归定义的，而编码单射必须是可构造集合，所以塌缩的逆必须由可构造宇宙能够求值的公式给出。

论证从关于可构造壳的两个结果出发。凝聚 `condenses′`{.Agda} 提供序数 `β`{.Agda} 和一个等式，说塌缩的像就是层 `Lset β`{.Agda}。证明 `M-isL`{.Agda} 说壳 `M`{.Agda} 本身是可构造的，意思是 `isL`{.Agda} 所用的层化存在量化：对某个序数 `α`{.Agda}，`M`{.Agda} 属于 `Lset α`{.Agda}。
<!--ja-->
## 崩壊の逆写像を符号化された単射として書く

モジュール `Site`{.Agda} は、一回の包の議論のデータを固定する。後者について閉じ (`succλ`{.Agda})、強化された十分性をもつ (`sup`{.Agda}) 段階の添字 `lam`{.Agda}、`Lset lam`{.Agda} の中の始集合 `X`{.Agda}、`∅`{.Agda} が `lam`{.Agda} の要素であること (`∅∈λ`{.Agda})、`X`{.Agda} の `Lset lam`{.Agda} における Skolem 包が初等部分構造であるという証明 `elem`{.Agda}、そして `X`{.Agda} の構成可能性 `X-isL`{.Agda} である。結果は順序数 `β`{.Agda} と、`Lset β`{.Agda} から包への符号化された単射である。このモジュールの眼目は、崩壊から構成可能宇宙の内部の単射へ進むことにある。崩壊は `V♯`{.Agda} における再帰で定義されるが、符号化された単射は構成可能集合でなければならない。したがって崩壊の逆写像は、構成可能宇宙が評価できる論理式で与える必要がある。

構成可能な包についての二つの結果から議論が始まる。凝縮 `condenses′`{.Agda} は順序数 `β`{.Agda} と、崩壊の像が段階 `Lset β`{.Agda} であるという等式を与える。証明 `M-isL`{.Agda} は、包 `M`{.Agda} 自身が構成可能であること、すなわち `isL`{.Agda} を定める層化存在量化の意味で、ある順序数 `α`{.Agda} について `M`{.Agda} が `Lset α`{.Agda} に属することを述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Site (lam : V♯) (ordλ : IsOrd lam)
  (succλ : (d : V♯) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : V♯) (X⊆Lλ : (z : V♯) → z ∈ᵗ X → z ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam)
  (elem : Frame.A.Elementary lam ordλ succλ X X⊆Lλ ∅∈λ)
  (sup : Superadequate lam)
  (X-isL : ⟨ isL X ⟩) where
```
</summary>
<div class="submodule-fold-content">

```agda
  condenses′ = Condense′.condenses′ lam ordλ succλ X X⊆Lλ ∅∈λ elem sup X-isL
  M-isL = Condense′.M-isL lam ordλ succλ X X⊆Lλ ∅∈λ elem sup X-isL
```

<!--en-->
We bring in the pieces of the hull and of its collapse that the argument touches: the hull `M`{.Agda}, the inclusion `X⊆M`{.Agda} of the start set into it, the collapse `π`{.Agda} with its image `πX`{.Agda}, the rules `πX-intro`{.Agda} and `πX-member`{.Agda} for membership in the image, and the theorem `fixes`{.Agda} on fixed points. The module `P`{.Agda} presents the collapse inside the constructible universe. The formula `piFo`{.Agda} in two variables says that some correct table of the collapse recursion is complete at `p`{.Agda} and has the value `v`{.Agda} there. The function `up`{.Agda} views a member of the hull as a constructible set. The theorem `good-at`{.Agda} shows that, for every member `q`{.Agda} of the hull lying in `Lset α`{.Agda}, the value `π q`{.Agda} is constructible and satisfies `piFo`{.Agda} together with `q`{.Agda}. Conversely, `piFo-val`{.Agda} shows that any `v`{.Agda} satisfying `piFo`{.Agda} at `q`{.Agda} is the value of the collapse.
<!--zh-->
我们引入论证所涉及的壳及其塌缩的各部分：壳 `M`{.Agda}，起始集合到壳中的包含 `X⊆M`{.Agda}，塌缩 `π`{.Agda} 及其像 `πX`{.Agda}，关于属于该像的规则 `πX-intro`{.Agda} 与 `πX-member`{.Agda}，以及不动点定理 `fixes`{.Agda}。模块 `P`{.Agda} 在可构造宇宙内部呈现塌缩。含两个变元的公式 `piFo`{.Agda} 说：塌缩递归的某张正确的表在 `p`{.Agda} 处是完备的，并在那里取值 `v`{.Agda}。函数 `up`{.Agda} 把壳的元素看作可构造集合。定理 `good-at`{.Agda} 表明，对壳中落在 `Lset α`{.Agda} 内的每个元素 `q`{.Agda}，值 `π q`{.Agda} 是可构造的，并且与 `q`{.Agda} 一起满足 `piFo`{.Agda}。反过来，`piFo-val`{.Agda} 表明，在 `q`{.Agda} 处满足 `piFo`{.Agda} 的任何 `v`{.Agda} 都是塌缩的值。
<!--ja-->
論証が触れる包とその崩壊の部品を導入する。包 `M`{.Agda}、始集合の包への包含 `X⊆M`{.Agda}、崩壊 `π`{.Agda} とその像 `πX`{.Agda}、像への所属に関する規則 `πX-intro`{.Agda} と `πX-member`{.Agda}、不動点の定理 `fixes`{.Agda} である。モジュール `P`{.Agda} は崩壊を構成可能宇宙の内部で提示する。二変数の論理式 `piFo`{.Agda} は、崩壊の再帰の正しい表のどれかが `p`{.Agda} で完全であり、そこで値 `v`{.Agda} をとることを述べる。関数 `up`{.Agda} は包の要素を構成可能集合とみなす。定理 `good-at`{.Agda} は、包の要素で `Lset α`{.Agda} に入る各 `q`{.Agda} について、値 `π q`{.Agda} が構成可能であり、`q`{.Agda} とともに `piFo`{.Agda} を満たすことを示す。逆に `piFo-val`{.Agda} は、`q`{.Agda} で `piFo`{.Agda} を満たす任意の `v`{.Agda} が崩壊の値であることを示す。
<!--/-->

```agda
  module HS = HullStage lam ordλ succλ X X⊆Lλ ∅∈λ using ( M )
  module HSH = HullStage.H lam ordλ succλ X X⊆Lλ ∅∈λ using ( X⊆M )
  module HSC = HullStage.C lam ordλ succλ X X⊆Lλ ∅∈λ
    using ( πX; π; fixes; πX-intro; πX-member )
  module P = PiIn (HS.M , M-isL) using ( piFo; up; good-at; piFo-val )
```

<!--en-->
Condensation provides the ordinal `β`{.Agda}, together with the proof `oβ`{.Agda} that it is an ordinal. It is the index of the stage onto which the hull collapses.
<!--zh-->
凝聚提供序数 `β`{.Agda}，以及它是序数的证明 `oβ`{.Agda}。它是壳所塌缩到的那一层的索引。
<!--ja-->
凝縮は順序数 `β`{.Agda} と、それが順序数であるという証明 `oβ`{.Agda} を与える。これは、包が崩壊して行き着く段階の添字である。
<!--/-->

```agda
  β : V♯
  β = condenses′ .fst

  oβ : IsOrd β
  oβ = condenses′ .snd .fst
```

<!--en-->
The equation `ext`{.Agda} says that the image of the collapse is `Lset β`{.Agda}. Packaging this stage as a constructible set gives `Lβ`{.Agda}, the domain of the injection to be built.
<!--zh-->
等式 `ext`{.Agda} 说塌缩的像是 `Lset β`{.Agda}。把这一层打包成可构造集合，就得到 `Lβ`{.Agda}，即将构造的单射的定义域。
<!--ja-->
等式 `ext`{.Agda} は、崩壊の像が `Lset β`{.Agda} であることを述べる。この段階を構成可能集合にまとめたものが `Lβ`{.Agda} であり、これから作る単射の定義域になる。
<!--/-->

```agda
  ext : HSC.πX ≡ Lset β
  ext = condenses′ .snd .snd

  Lβ : S
  Lβ = LsetS β oβ
```

<!--en-->
Two more packagings are constructible sets. The ordinal `β`{.Agda} itself is `βL`{.Agda}. The hull is `hullL`{.Agda}, the constructible copy of `M`{.Agda} that the chapter on constructible hulls builds by iterating a construction step through the natural numbers. This copy is the codomain of the injection.
<!--zh-->
还有两个打包给出可构造集合。序数 `β`{.Agda} 本身是 `βL`{.Agda}。壳是 `hullL`{.Agda}，即 `M`{.Agda} 的可构造副本，由关于可构造壳的那一章经自然数迭代一个构造步骤得到。这个副本是单射的陪域。
<!--ja-->
さらに二つの対象が構成可能集合としてまとめられる。順序数 `β`{.Agda} 自身が `βL`{.Agda} である。包は `hullL`{.Agda} であり、これは `M`{.Agda} の構成可能な複製として、構成可能な包についての章が一つの構成の段階を自然数にわたって反復して作る。この複製が単射の余域になる。
<!--/-->

```agda
  βL : S
  βL = ordL β oβ

  hullL : S
  hullL = Condense′.hullL lam ordλ succλ X X⊆Lλ ∅∈λ elem sup X-isL
```

<!--en-->
The equation `M≡`{.Agda} identifies the underlying set of `hullL`{.Agda} with `M`{.Agda}. The hull is extensional (`Mext`{.Agda}), and this is what makes the collapse injective on it: `π-inj`{.Agda} says that members of the hull with the same image are equal. It is what will make the inverse of the collapse injective.
<!--zh-->
等式 `M≡`{.Agda} 把 `hullL`{.Agda} 的底层集合等同于 `M`{.Agda}。壳是外延的 (`Mext`{.Agda})，这正是塌缩在其上单射的原因：`π-inj`{.Agda} 说壳中像相同的元素相等。正是它将使塌缩的逆成为单射。
<!--ja-->
等式 `M≡`{.Agda} は、`hullL`{.Agda} の基礎となる集合を `M`{.Agda} と同一視する。包は外延的であり (`Mext`{.Agda})、これが崩壊を包の上で単射にする。`π-inj`{.Agda} は、包の要素で像が等しいものは等しいことを述べる。これが崩壊の逆写像を単射にする。
<!--/-->

```agda
  M≡ : hullL .fst ≡ HS.M
  M≡ = Condense′.hullL-spec lam ordλ succλ X X⊆Lλ ∅∈λ elem sup X-isL

  Mext : isExt HS.M
  Mext = Frame.Mext lam ordλ succλ X X⊆Lλ ∅∈λ

  module CI = HullStage.C.InjExt lam ordλ succλ X X⊆Lλ ∅∈λ Mext using ( π-inj )
```

<!--en-->
Now we invert the collapse. For `v`{.Agda} in the stage, the theorem `πX-member`{.Agda} gives only a sheaf existential of a preimage in the hull, and the metatheory has no choice that could pick one. But a preimage is unique, and a sheaf existential of a unique element of a sheaf yields that element (`extract`{.Agda}). We prepare its hypotheses.

**Construction** (`Pre`{.Agda} `PreP`{.Agda})

- `Pre`{.Agda} The type of the preimages of `v`{.Agda}: elements `x`{.Agda} of the hull with `π x ≡ v`{.Agda}.
- `PreP`{.Agda} The same condition as a proposition about `x`{.Agda}, a conjunction of the membership `x ∈ M`{.Agda} and of the equation.
<!--zh-->
现在对塌缩求逆。对层中的 `v`{.Agda}，定理 `πX-member`{.Agda} 只给出壳中原像的层化存在量化，而元理论中没有可以从中挑出一个原像的选择。但原像是唯一的，而[层]{.term-ref #sheaf}中唯一元素的层化存在量化给出这个元素 (`extract`{.Agda})。我们先准备它的假设。

**构造** (`Pre`{.Agda} `PreP`{.Agda})

- `Pre`{.Agda} `v`{.Agda} 的原像的类型：壳中满足 `π x ≡ v`{.Agda} 的元素 `x`{.Agda}。
- `PreP`{.Agda} 同一个条件，写成关于 `x`{.Agda} 的命题，是成员关系 `x ∈ M`{.Agda} 与该等式的合取。
<!--ja-->
ここで崩壊の逆を作る。段階の要素 `v`{.Agda} について、定理 `πX-member`{.Agda} が与えるのは包の中の逆像の層化存在量化だけであり、メタ理論には、その中から一つを選べる選択はない。しかし逆像は一意であり、[層]{.term-ref #sheaf}の一意な元の層化存在量化はその元を与える (`extract`{.Agda})。まずその仮定を整える。

**構成** (`Pre`{.Agda} `PreP`{.Agda})

- `Pre`{.Agda} `v`{.Agda} の逆像の型。すなわち `π x ≡ v`{.Agda} を満たす包の要素 `x`{.Agda}。
- `PreP`{.Agda} 同じ条件を `x`{.Agda} についての命題として書いたもの。所属 `x ∈ M`{.Agda} と、その等式の連言である。
<!--/-->

```agda
  Pre : S → Type (ℓ-suc ℓ)
  Pre v = Σ[ x ∶ V♯ ] ((x ∈ᵗ HS.M) × (HSC.π x ≡ v .fst))

  PreP : S → V♯ → hProp (ℓ-suc ℓ)
  PreP v x = ((x ∈ HS.M) .fst) ∧ ((HSC.π x ≡ v .fst) , trunc (HSC.π x) (v .fst))
```

<!--en-->
**Construction** (`nullPre`{.Agda} `uniqPre`{.Agda})

- `nullPre`{.Agda} The condition `PreP v x`{.Agda} is a null proposition, since it is a conjunction of a membership and an equation in the sheaf `V♯`{.Agda} (`nullPath`{.Agda}).
- `uniqPre`{.Agda} Any two preimages of `v`{.Agda} are equal. This is the injectivity `π-inj`{.Agda} of the collapse, applied to two elements with the same image.
<!--zh-->
**构造** (`nullPre`{.Agda} `uniqPre`{.Agda})

- `nullPre`{.Agda} 条件 `PreP v x`{.Agda} 是零化命题，因为它是成员关系与[层]{.term-ref #sheaf} `V♯`{.Agda} 中一个等式 (`nullPath`{.Agda}) 的合取。
- `uniqPre`{.Agda} `v`{.Agda} 的任意两个原像相等。这是塌缩的单射性 `π-inj`{.Agda} 用于两个像相同的元素。
<!--ja-->
**構成** (`nullPre`{.Agda} `uniqPre`{.Agda})

- `nullPre`{.Agda} 条件 `PreP v x`{.Agda} は零化命題である。これは所属と、[層]{.term-ref #sheaf} `V♯`{.Agda} における等式 (`nullPath`{.Agda}) の連言だからである。
- `uniqPre`{.Agda} `v`{.Agda} の二つの逆像は等しい。これは、像の等しい二つの要素に崩壊の単射性 `π-inj`{.Agda} を適用したものである。
<!--/-->

```agda
  nullPre : (v : S) (x : V♯) → isNull ℓ (PreP v x)
  nullPre v x = null∧ ℓ ((x ∈ HS.M) .fst) ((HSC.π x ≡ v .fst) , trunc (HSC.π x) (v .fst))
    ((x ∈ HS.M) .snd) (nullPath (HSC.π x) (v .fst))

  uniqPre : (v : S) (x x' : V♯) → ⟨ PreP v x ⟩ → ⟨ PreP v x' ⟩ → x ≡ x'
  uniqPre v x x' (mx , e) (mx' , e') = CI.π-inj x x' mx mx' (e ∙ sym e')
```

<!--en-->
**Definition** (`Mem`{.Agda}) The values for which a preimage must exist are the members of the stage, so `Mem v`{.Agda} says that `v`{.Agda} belongs to `Lβ`{.Agda}.
<!--zh-->
**定义** (`Mem`{.Agda}) 必须有原像的值是层的成员，所以 `Mem v`{.Agda} 说 `v`{.Agda} 属于 `Lβ`{.Agda}。
<!--ja-->
**定義** (`Mem`{.Agda}) 逆像が存在しなければならない値は段階の要素であり、`Mem v`{.Agda} は `v`{.Agda} が `Lβ`{.Agda} に属することを述べる。
<!--/-->

```agda
  Mem : S → Type (ℓ-suc ℓ)
  Mem v = v .fst ∈ᵗ Lβ .fst
```

<!--en-->
**Construction** (`pre`{.Agda}) For `v`{.Agda} in the stage, the equation `ext`{.Agda} moves its membership to the image of the collapse, `πX-member`{.Agda} gives the sheaf existential of a preimage, and `extract`{.Agda} turns it into a preimage, because `V♯`{.Agda} is a sheaf (`isSheafV♯`{.Agda}) and the two lemmas above hold. The definition is `opaque`: the function `fn`{.Agda} below and everything that uses it see only the type of `pre`{.Agda} and never unfold the extraction.
<!--zh-->
**构造** (`pre`{.Agda}) 对层中的 `v`{.Agda}，等式 `ext`{.Agda} 把它的成员关系搬到塌缩的像上，`πX-member`{.Agda} 给出原像的层化存在量化，`extract`{.Agda} 再把它变成一个原像，原因是 `V♯`{.Agda} 是[层]{.term-ref #sheaf} (`isSheafV♯`{.Agda})，且上面两条引理成立。该定义是 `opaque` 的：下面的函数 `fn`{.Agda} 以及一切使用它的地方都只看到 `pre`{.Agda} 的类型，而不会展开这一提取。
<!--ja-->
**構成** (`pre`{.Agda}) 段階の要素 `v`{.Agda} について、等式 `ext`{.Agda} が所属を崩壊の像へ移し、`πX-member`{.Agda} が逆像の層化存在量化を与え、`extract`{.Agda} がそれを逆像そのものに変える。`V♯`{.Agda} が[層]{.term-ref #sheaf} (`isSheafV♯`{.Agda}) であり、上の二つの補題が成り立つからである。この定義は `opaque` であり、次の関数 `fn`{.Agda} とそれを使うものはすべて `pre`{.Agda} の型だけを見て、この取り出しを展開することはない。
<!--/-->

```agda
  opaque
    pre : (v : S) → Mem v → Pre v
    pre v m = extract isSheafV♯ (PreP v) (nullPre v) (uniqPre v)
      (HSC.πX-member (v .fst) (subst (λ w → v .fst ∈ᵗ w) (sym ext) m))
```

<!--en-->
**Definition** (`fn`{.Agda}) The inverse of the collapse sends `v`{.Agda} to its preimage, regarded as a constructible set. The preimage is a member of the constructible set `hullL`{.Agda}, so it is constructible by the transitivity `isL-trans`{.Agda}.
<!--zh-->
**定义** (`fn`{.Agda}) 塌缩的逆把 `v`{.Agda} 送到它的原像，并把原像看作可构造集合。原像是可构造集合 `hullL`{.Agda} 的元素，所以由传递性 `isL-trans`{.Agda} 它是可构造的。
<!--ja-->
**定義** (`fn`{.Agda}) 崩壊の逆写像は `v`{.Agda} をその逆像へ送り、逆像を構成可能集合とみなす。逆像は構成可能集合 `hullL`{.Agda} の要素なので、推移性 `isL-trans`{.Agda} により構成可能である。
<!--/-->

```agda
  fn : (v : S) → Mem v → S
  fn v m = pre v m .fst
         , isL-trans {x = hullL .fst} {y = pre v m .fst}
             (subst (λ w → pre v m .fst ∈ᵗ w) (sym M≡) (pre v m .snd .fst)) (hullL .snd)
```

<!--en-->
The graph of `fn`{.Agda} is a formula in the variables `x`{.Agda} and `v`{.Agda}, in that order. The formula `piFo`{.Agda} takes the value first and the argument second, so we exchange the two positions by the renaming `ρ`{.Agda}.
<!--zh-->
`fn`{.Agda} 的图是以 `x`{.Agda}、`v`{.Agda} 为序的变元上的公式。公式 `piFo`{.Agda} 先取值、后取自变元，所以我们用改名 `ρ`{.Agda} 交换这两个位置。
<!--ja-->
`fn`{.Agda} のグラフは、変数 `x`{.Agda} と `v`{.Agda} をこの順にもつ論理式である。論理式 `piFo`{.Agda} は値を先に、引数を後にとるので、改名 `ρ`{.Agda} で二つの位置を入れ替える。
<!--/-->

```agda
  ρ : Fin 2 → Fin 2
  ρ zero = suc zero
  ρ (suc zero) = zero
```

<!--en-->
The environments `x ∷ v ∷ []`{.Agda} and `v ∷ x ∷ []`{.Agda} agree along `ρ`{.Agda}: each position of the first holds the value of the other at the exchanged position. This is the hypothesis of the theorem `⊨-rename`{.Agda}.
<!--zh-->
环境 `x ∷ v ∷ []`{.Agda} 与 `v ∷ x ∷ []`{.Agda} 沿 `ρ`{.Agda} 相符：前者每个位置上的值，等于后者在交换后位置上的值。这正是定理 `⊨-rename`{.Agda} 的假设。
<!--ja-->
環境 `x ∷ v ∷ []`{.Agda} と `v ∷ x ∷ []`{.Agda} は `ρ`{.Agda} に沿って一致する。一つ目の環境の各位置の値は、二つ目の環境の入れ替えた位置の値に等しい。これが定理 `⊨-rename`{.Agda} の仮定である。
<!--/-->

```agda
  private
    ag : (x v : S) → Ren.Agrees ρ (x ∷ v ∷ []) (v ∷ x ∷ [])
    ag x v zero = refl
    ag x v (suc zero) = refl
```

<!--en-->
**Definition** (`invFo`{.Agda}) By `⊨-rename`{.Agda}, the equation `rn`{.Agda} identifies the satisfaction of the renamed formula at `x ∷ v ∷ []`{.Agda} with that of `piFo`{.Agda} at `v ∷ x ∷ []`{.Agda}. The graph `invFo`{.Agda} of the inverse of the collapse says that `x`{.Agda} belongs to `hullL`{.Agda} and that `x`{.Agda} is a preimage of `v`{.Agda} under the collapse.
<!--zh-->
**定义** (`invFo`{.Agda}) 由 `⊨-rename`{.Agda}，等式 `rn`{.Agda} 把改名后的公式在 `x ∷ v ∷ []`{.Agda} 处的满足关系与 `piFo`{.Agda} 在 `v ∷ x ∷ []`{.Agda} 处的满足关系等同起来。塌缩之逆的图 `invFo`{.Agda} 说：`x`{.Agda} 属于 `hullL`{.Agda}，并且 `x`{.Agda} 是 `v`{.Agda} 在塌缩下的原像。
<!--ja-->
**定義** (`invFo`{.Agda}) `⊨-rename`{.Agda} により、等式 `rn`{.Agda} は、改名した論理式の `x ∷ v ∷ []`{.Agda} での充足と、`piFo`{.Agda} の `v ∷ x ∷ []`{.Agda} での充足を同一視する。崩壊の逆写像のグラフ `invFo`{.Agda} は、`x`{.Agda} が `hullL`{.Agda} に属し、かつ `x`{.Agda} が崩壊による `v`{.Agda} の逆像であることを述べる。
<!--/-->

```agda
    rn : (x v : S) → ⟨ (x ∷ v ∷ []) ⊨ renameFo ρ P.piFo ⟩♯ ≡ ⟨ (v ∷ x ∷ []) ⊨ P.piFo ⟩♯
    rn x v = cong ⟨_⟩♯ (Ren.⊨-rename ρ P.piFo (x ∷ v ∷ []) (v ∷ x ∷ []) (ag x v))

  invFo : Formula S 2
  invFo = (var zero ∈̇ con hullL) ∧̇ renameFo ρ P.piFo
```

<!--en-->
**Lemma** (`π-graph`{.Agda}) If `x`{.Agda} belongs to the hull and `π x`{.Agda} is `v`{.Agda}, then `piFo`{.Agda} holds at `v`{.Agda} and `x`{.Agda}. The formula was defined with the collapse in mind, and this lemma shows that it is right at every actual value. The goal is a null proposition, so the sheaf existential `M-isL`{.Agda} may be opened by `rec♯`{.Agda}.
<!--zh-->
**引理** (`π-graph`{.Agda}) 若 `x`{.Agda} 属于壳且 `π x`{.Agda} 等于 `v`{.Agda}，则 `piFo`{.Agda} 在 `v`{.Agda} 与 `x`{.Agda} 处成立。公式是针对塌缩定义的，这条引理表明它在每个实际的值处都是对的。目标是零化命题，所以可以用 `rec♯`{.Agda} 打开层化存在量化 `M-isL`{.Agda}。
<!--ja-->
**補題** (`π-graph`{.Agda}) `x`{.Agda} が包に属し、`π x`{.Agda} が `v`{.Agda} に等しいなら、`piFo`{.Agda} は `v`{.Agda} と `x`{.Agda} で成り立つ。論理式は崩壊を念頭に定義されており、この補題は、それが実際のどの値でも正しいことを示す。目標は零化命題なので、層化存在量化 `M-isL`{.Agda} を `rec♯`{.Agda} で開いてよい。
<!--/-->

```agda
  π-graph : (x : S) (mx : x .fst ∈ᵗ HS.M) (v : S) → HSC.π (x .fst) ≡ v .fst
          → ⟨ (v ∷ x ∷ []) ⊨ P.piFo ⟩♯
  π-graph x mx v e = rec♯ (((v ∷ x ∷ []) ⊨ P.piFo) .fst) (((v ∷ x ∷ []) ⊨ P.piFo) .snd) read M-isL
    where
```

<!--en-->
**Proof** Opening `M-isL`{.Agda} gives an ordinal `α`{.Agda} with `M`{.Agda} in `Lset α`{.Agda}. Since `x`{.Agda} is a member of `M`{.Agda}, it lies in `Lset α`{.Agda} too, so `good-at`{.Agda} applies to it. It returns the constructible value `π x`{.Agda} with the formula `piFo`{.Agda} satisfied at it and at `up x`{.Agda}. The two equations `e`{.Agda} and `refl`{.Agda}, turned into equations of constructible sets by `L≡`{.Agda}, replace these two arguments by `v`{.Agda} and `x`{.Agda}.
<!--zh-->
**证明** 打开 `M-isL`{.Agda} 得到序数 `α`{.Agda}，使 `M`{.Agda} 属于 `Lset α`{.Agda}。因为 `x`{.Agda} 是 `M`{.Agda} 的元素，它也属于 `Lset α`{.Agda}，所以 `good-at`{.Agda} 适用于它，并返回可构造的值 `π x`{.Agda}，以及 `piFo`{.Agda} 在它和 `up x`{.Agda} 处成立。等式 `e`{.Agda} 与 `refl`{.Agda} 经 `L≡`{.Agda} 化为可构造集合的等式，把这两个自变元换成 `v`{.Agda} 与 `x`{.Agda}。
<!--ja-->
**証明** `M-isL`{.Agda} を開くと、`M`{.Agda} が `Lset α`{.Agda} に属する順序数 `α`{.Agda} が得られる。`x`{.Agda} は `M`{.Agda} の要素なので `Lset α`{.Agda} にも属し、`good-at`{.Agda} が適用できる。これは構成可能な値 `π x`{.Agda} を返し、`piFo`{.Agda} がそれと `up x`{.Agda} で成り立つことを与える。等式 `e`{.Agda} と `refl`{.Agda} を `L≡`{.Agda} で構成可能集合の等式に直すと、この二つの引数が `v`{.Agda} と `x`{.Agda} に置き換わる。
<!--/-->

```agda
    read : Σ[ α ∶ V♯ ] (IsOrd α × (HS.M ∈ᵗ Lset α)) → ⟨ (v ∷ x ∷ []) ⊨ P.piFo ⟩♯
    read (α , oα , M∈Lα) =
      subst2 (λ a b → ⟨ (a ∷ b ∷ []) ⊨ P.piFo ⟩♯)
        (L≡ {x = HSC.π (x .fst) , G .fst} {y = v} e) (L≡ {x = P.up (x .fst) mx} {y = x} refl)
        (G .snd mx)
```

<!--en-->
The call to `good-at`{.Agda} is the term `G`{.Agda}. Its first component says that `π x`{.Agda} is constructible, and its second component holds for every proof that `x`{.Agda} belongs to the hull.
<!--zh-->
对 `good-at`{.Agda} 的调用就是项 `G`{.Agda}。它的第一个分量说 `π x`{.Agda} 是可构造的，第二个分量对 `x`{.Agda} 属于壳的每个证明都成立。
<!--ja-->
`good-at`{.Agda} の呼び出しが項 `G`{.Agda} である。その第一成分は `π x`{.Agda} が構成可能であることを述べ、第二成分は `x`{.Agda} が包に属するどの証明に対しても成り立つ。
<!--/-->

```agda
      where
      G : Σ[ qL ∶ ⟨ isL (HSC.π (x .fst)) ⟩ ]
            ((mq : x .fst ∈ᵗ HS.M) → ⟨ ((HSC.π (x .fst) , qL) ∷ P.up (x .fst) mq ∷ []) ⊨ P.piFo ⟩♯)
      G = P.good-at α oα (x .fst) mx (Lset-trans α {x = HS.M} {y = x .fst} mx M∈Lα)
```

<!--en-->
**Lemma** (`defines`{.Agda}) The graph `invFo`{.Agda} is satisfied by the value `fn v m`{.Agda} and `v`{.Agda}. The preimage belongs to `hullL`{.Agda} through `M≡`{.Agda}, and the second conjunct is `π-graph`{.Agda}, transported along `rn`{.Agda}.
<!--zh-->
**引理** (`defines`{.Agda}) 值 `fn v m`{.Agda} 与 `v`{.Agda} 满足图 `invFo`{.Agda}。原像经 `M≡`{.Agda} 属于 `hullL`{.Agda}，第二个合取项是沿 `rn`{.Agda} 搬运的 `π-graph`{.Agda}。
<!--ja-->
**補題** (`defines`{.Agda}) 値 `fn v m`{.Agda} と `v`{.Agda} はグラフ `invFo`{.Agda} を満たす。逆像は `M≡`{.Agda} を通して `hullL`{.Agda} に属し、第二の連言成分は `rn`{.Agda} に沿って移した `π-graph`{.Agda} である。
<!--/-->

```agda
  defines : (v : S) (m : Mem v) → ⟨ (fn v m ∷ v ∷ []) ⊨ invFo ⟩♯
  defines v m =
      subst (λ w → pre v m .fst ∈ᵗ w) (sym M≡) (pre v m .snd .fst)
    , transport (sym (rn (fn v m) v)) (π-graph (fn v m) (pre v m .snd .fst) v (pre v m .snd .snd))
```

<!--en-->
**Lemma** (`only`{.Agda}) Every `x'`{.Agda} that satisfies `invFo`{.Agda} with `v`{.Agda} equals `fn v m`{.Agda}, so the graph defines a function. **Proof** The element `x'`{.Agda} lies in the hull, by `M≡`{.Agda}, and `piFo-val`{.Agda} shows that `v`{.Agda} is its image under the collapse. The collapse is injective, so `x'`{.Agda} equals the chosen preimage, and `L≡`{.Agda} turns the equation of underlying sets into an equation in `S`{.Agda}.
<!--zh-->
**引理** (`only`{.Agda}) 与 `v`{.Agda} 一起满足 `invFo`{.Agda} 的每个 `x'`{.Agda} 都等于 `fn v m`{.Agda}，所以这个图定义一个函数。**证明** 元素 `x'`{.Agda} 经 `M≡`{.Agda} 属于壳，而 `piFo-val`{.Agda} 表明 `v`{.Agda} 是它在塌缩下的像。塌缩是单射，所以 `x'`{.Agda} 等于所取的原像，再由 `L≡`{.Agda} 把底层集合的等式变成 `S`{.Agda} 中的等式。
<!--ja-->
**補題** (`only`{.Agda}) `v`{.Agda} とともに `invFo`{.Agda} を満たす `x'`{.Agda} はすべて `fn v m`{.Agda} に等しい。したがってこのグラフは関数を定める。**証明** 要素 `x'`{.Agda} は `M≡`{.Agda} により包に属し、`piFo-val`{.Agda} は `v`{.Agda} がその崩壊による像であることを示す。崩壊は単射なので `x'`{.Agda} は選んだ逆像に等しく、`L≡`{.Agda} が基礎となる集合の等式を `S`{.Agda} の等式に直す。
<!--/-->

```agda
  only : (v : S) (m : Mem v) (x' : S) → ⟨ (x' ∷ v ∷ []) ⊨ invFo ⟩♯ → x' ≡ fn v m
  only v m x' (hx , hp) = L≡ (CI.π-inj (x' .fst) (pre v m .fst) mx' (pre v m .snd .fst)
    (sym (P.piFo-val x' mx' v (transport (rn x' v) hp)) ∙ sym (pre v m .snd .snd)))
    where
```

<!--en-->
The membership of `x'`{.Agda} in the hull, used above, comes from the first conjunct of `invFo`{.Agda}, transported along `M≡`{.Agda}.
<!--zh-->
上面用到的 `x'`{.Agda} 属于壳，来自 `invFo`{.Agda} 的第一个合取项，沿 `M≡`{.Agda} 搬运而得。
<!--ja-->
上で用いた `x'`{.Agda} の包への所属は、`invFo`{.Agda} の第一の連言成分を `M≡`{.Agda} に沿って移したものである。
<!--/-->

```agda
    mx' : x' .fst ∈ᵗ HS.M
    mx' = subst (λ w → x' .fst ∈ᵗ w) M≡ hx
```

<!--en-->
**Construction** (`Dmap`{.Agda}) The record `DefinableMap`{.Agda} collects what has been shown: the domain `Lβ`{.Agda}, the codomain `hullL`{.Agda}, the function `fn`{.Agda} with the proof that its values lie in the codomain, the graph `invFo`{.Agda}, and the two lemmas `defines`{.Agda} and `only`{.Agda}.
<!--zh-->
**构造** (`Dmap`{.Agda}) 记录 `DefinableMap`{.Agda} 汇集已经证明的内容：定义域 `Lβ`{.Agda}，陪域 `hullL`{.Agda}，函数 `fn`{.Agda} 及其值落在陪域中的证明，图 `invFo`{.Agda}，以及两条引理 `defines`{.Agda} 与 `only`{.Agda}。
<!--ja-->
**構成** (`Dmap`{.Agda}) レコード `DefinableMap`{.Agda} は、ここまでに示したことを集める。定義域 `Lβ`{.Agda}、余域 `hullL`{.Agda}、関数 `fn`{.Agda} とその値が余域に入る証明、グラフ `invFo`{.Agda}、そして二つの補題 `defines`{.Agda} と `only`{.Agda} である。
<!--/-->

```agda
  Dmap : DefinableMap
  Dmap = record
    { dom = Lβ ; cod = hullL ; fn = fn
    ; into = λ v m → subst (λ w → pre v m .fst ∈ᵗ w) (sym M≡) (pre v m .snd .fst)
    ; graph = invFo ; defines = defines ; only = only }
```

<!--en-->
**Lemma** (`inj`{.Agda}) The function `fn`{.Agda} is injective. Applying the collapse to a preimage returns the original value, so equal preimages come from equal values.
<!--zh-->
**引理** (`inj`{.Agda}) 函数 `fn`{.Agda} 是单射。对原像施行塌缩会得回原来的值，所以相等的原像来自相等的值。
<!--ja-->
**補題** (`inj`{.Agda}) 関数 `fn`{.Agda} は単射である。逆像に崩壊を施すと元の値に戻るので、等しい逆像は等しい値から来る。
<!--/-->

```agda
  inj : (v : S) (m : Mem v) (v' : S) (m' : Mem v') → (fn v m) .fst ≡ (fn v' m') .fst → v .fst ≡ v' .fst
  inj v m v' m' q = sym (pre v m .snd .snd) ∙ cong HSC.π q ∙ pre v' m' .snd .snd
```

<!--en-->
**Lemma** (`Lβ↪M`{.Agda}) The stage `Lβ`{.Agda} injects into the hull `hullL`{.Agda} by a coded injection. **Proof** The function `Inj.injL`{.Agda} turns a definable injection into a coded one: by replacement, the graph of the function is collected into a constructible set. The inputs are `Dmap`{.Agda} and `inj`{.Agda}.
<!--zh-->
**引理** (`Lβ↪M`{.Agda}) 层 `Lβ`{.Agda} 通过编码单射单射到壳 `hullL`{.Agda} 中。**证明** 函数 `Inj.injL`{.Agda} 把可定义的单射变成编码单射：由替换公理，函数的图被收集成一个可构造集合。它的输入是 `Dmap`{.Agda} 与 `inj`{.Agda}。
<!--ja-->
**補題** (`Lβ↪M`{.Agda}) 段階 `Lβ`{.Agda} は、符号化された単射によって包 `hullL`{.Agda} へ単射に入る。**証明** 関数 `Inj.injL`{.Agda} は定義可能な単射を符号化された単射に変える。置換公理により、関数のグラフが一つの構成可能集合に集められる。入力は `Dmap`{.Agda} と `inj`{.Agda} である。
<!--/-->

```agda
  Lβ↪M : InjL Lβ hullL
  Lβ↪M = Inj.injL Dmap inj
```

</div>
</details>

<!--en-->
## The stage of an infinite ordinal as a collapsed hull

Let `δ`{.Agda} be an infinite constructible ordinal, and let `μ`{.Agda} be a cardinal representative of it: an infinite ordinal internal cardinal with coded injections `δ↪μ`{.Agda} and `μ↪δ`{.Agda}. The module `At`{.Agda} takes these data and shows that the stage `Lset δ`{.Agda} injects into `δ`{.Agda}. Its start set is the successor `sucV δ`{.Agda}. It is transitive, because `δ`{.Agda} is an ordinal; it has `δ`{.Agda} as a member, so that the collapse will fix `δ`{.Agda}; and it injects into `δ`{.Agda}, because `δ`{.Agda} is infinite. We begin with the underlying set of `δL`{.Agda}.
<!--zh-->
## 无穷序数的层作为塌缩的壳

设 `δ`{.Agda} 是无穷的可构造序数，设 `μ`{.Agda} 是它的基数代表：一个无穷的序数内部基数，带有编码单射 `δ↪μ`{.Agda} 与 `μ↪δ`{.Agda}。模块 `At`{.Agda} 取这些数据，证明层 `Lset δ`{.Agda} 单射到 `δ`{.Agda} 中。它的起始集合是后继 `sucV δ`{.Agda}。它是传递的，因为 `δ`{.Agda} 是序数；它以 `δ`{.Agda} 为元素，所以塌缩会固定 `δ`{.Agda}；它还单射到 `δ`{.Agda}，因为 `δ`{.Agda} 是无穷的。我们从 `δL`{.Agda} 的底层集合开始。
<!--ja-->
## 無限順序数の段階を崩壊した包として見る

`δ`{.Agda} を無限な構成可能順序数とし、`μ`{.Agda} をその基数代表、すなわち符号化された単射 `δ↪μ`{.Agda} と `μ↪δ`{.Agda} をもつ無限な順序数の内部の基数とする。モジュール `At`{.Agda} はこれらのデータをとり、段階 `Lset δ`{.Agda} が `δ`{.Agda} へ単射に入ることを示す。始集合は後者 `sucV δ`{.Agda} である。これは `δ`{.Agda} が順序数なので推移的であり、`δ`{.Agda} を要素にもつので崩壊が `δ`{.Agda} を動かさず、`δ`{.Agda} が無限なので `δ`{.Agda} へ単射に入る。まず `δL`{.Agda} の基礎となる集合から始める。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module At (δL : S) (oδ : IsOrd (δL .fst)) (δ∉ω : δL .fst ∈ᵗ ω → ⊥₀)
          (μ : S) (oμ : IsOrd (μ .fst)) (cμ : IsCardinalL μ)
          (μ∉ω : μ .fst ∈ᵗ ω → ⊥₀)
          (δ↪μ : InjL δL μ) (μ↪δ : InjL μ δL) where
```
</summary>
<div class="submodule-fold-content">

```agda
  δ : V♯
  δ = δL .fst
```

<!--en-->
To find a stage index above `δ`{.Agda}, we need a stage that contains `δ`{.Agda}. The function `stage`{.Agda} gives, for a constructible set, the index of the least stage containing it, with `stage-ord`{.Agda} saying that this index is an ordinal. We apply it to `δL`{.Agda}; the proofs are kept private, since only their types are used below.
<!--zh-->
要在 `δ`{.Agda} 之上找到层索引，我们先需要一个包含 `δ`{.Agda} 的层。函数 `stage`{.Agda} 对可构造集合给出包含它的最小层的索引，`stage-ord`{.Agda} 说明这个索引是序数。我们把它用于 `δL`{.Agda}；这些证明保持私有，因为下面只用到它们的类型。
<!--ja-->
`δ`{.Agda} より上の段階の添字を見つけるために、まず `δ`{.Agda} を含む段階が必要である。関数 `stage`{.Agda} は構成可能集合に対して、それを含む最小の段階の添字を与え、`stage-ord`{.Agda} はこの添字が順序数であることを述べる。これを `δL`{.Agda} に適用する。証明は非公開にしておく。以下で使うのはその型だけだからである。
<!--/-->

```agda
  private
    α₀ : V♯
    α₀ = stage δ (δL .snd)

    oα₀ : IsOrd α₀
    oα₀ = stage-ord δ (δL .snd)
```

<!--en-->
The theorem `stage-mem`{.Agda} puts `δ`{.Agda} in `Lset α₀`{.Agda}. The function `superadequate-above`{.Agda} then produces a superadequate stage index above `α₀`{.Agda}. It is a tuple `sa`{.Agda} of an index `lam`{.Agda} with `α₀ ∈ lam`{.Agda}, a proof that `lam`{.Agda} satisfies [Adequate](L.GCH.AdequateStages.html#Adequate){.Agda}, which includes closure under successor, and a proof that it satisfies `Superadequate`{.Agda}.
<!--zh-->
定理 `stage-mem`{.Agda} 把 `δ`{.Agda} 放进 `Lset α₀`{.Agda}。函数 `superadequate-above`{.Agda} 随后产生 `α₀`{.Agda} 之上的超充分层索引。它是一个元组 `sa`{.Agda}，含索引 `lam`{.Agda} 及 `α₀ ∈ lam`{.Agda}、`lam`{.Agda} 满足 [Adequate](L.GCH.AdequateStages.html#Adequate){.Agda} 的证明 (其中包括对后继封闭)，以及它满足 `Superadequate`{.Agda} 的证明。
<!--ja-->
定理 `stage-mem`{.Agda} は `δ`{.Agda} を `Lset α₀`{.Agda} に入れる。関数 `superadequate-above`{.Agda} は、`α₀`{.Agda} より上の強化された十分な段階の添字を作る。これは組 `sa`{.Agda} であり、添字 `lam`{.Agda} と `α₀ ∈ lam`{.Agda}、`lam`{.Agda} が [Adequate](L.GCH.AdequateStages.html#Adequate){.Agda} を満たすという証明 (後者についての閉性を含む)、そして `Superadequate`{.Agda} を満たすという証明からなる。
<!--/-->

```agda
    δ∈Lα₀ : δ ∈ᵗ Lset α₀
    δ∈Lα₀ = stage-mem δ (δL .snd)

    sa = superadequate-above α₀ oα₀
```

<!--en-->
We read off the index `lam`{.Agda} and the proof `ordλ`{.Agda} that it is an ordinal. The block is `opaque`, so later code sees only the facts stated about `lam`{.Agda} and never how it was built.
<!--zh-->
我们读出索引 `lam`{.Agda} 以及它是序数的证明 `ordλ`{.Agda}。这一块是 `opaque` 的，所以后面的代码只看到关于 `lam`{.Agda} 所陈述的事实，而看不到它是怎样构造的。
<!--ja-->
添字 `lam`{.Agda} と、それが順序数であるという証明 `ordλ`{.Agda} を取り出す。このブロックは `opaque` であり、後続のコードは `lam`{.Agda} について述べられた事実だけを見て、その構成法は見ない。
<!--/-->

```agda
  opaque
    lam : V♯
    lam = sa .fst

    ordλ : IsOrd lam
    ordλ = sa .snd .fst
```

<!--en-->
The remaining projections are the closure of `lam`{.Agda} under successor, `succλ`{.Agda}, and its superadequacy, `sup`{.Agda}, which says that each member of `lam`{.Agda} lies, in the sheaf-existential sense, below a smaller adequate index.
<!--zh-->
其余的投影是 `lam`{.Agda} 对后继的封闭 `succλ`{.Agda}，以及它的超充分性 `sup`{.Agda}；后者说，`lam`{.Agda} 的每个元素在层化存在量化的意义下，都落在某个更小的充分层索引之下。
<!--ja-->
残りの射影は、`lam`{.Agda} の後者についての閉性 `succλ`{.Agda} と、強化された十分性 `sup`{.Agda} である。強化された十分性は、`lam`{.Agda} の各要素が、層化存在量化の意味で、より小さい十分な添字の下にあることを述べる。
<!--/-->

```agda
    succλ : (d : V♯) → d ∈ᵗ lam → sucV d ∈ᵗ lam
    succλ = sa .snd .snd .snd .fst .snd .fst

    sup : Superadequate lam
    sup = sa .snd .snd .snd .snd
```

<!--en-->
**Lemma** (`δ∈λ`{.Agda}) The ordinal `δ`{.Agda} belongs to `lam`{.Agda}. **Proof** Since `δ`{.Agda} is an ordinal in `Lset α₀`{.Agda}, it belongs to `α₀`{.Agda} (`ord∈Lset→∈`{.Agda}). The index `α₀`{.Agda} belongs to `lam`{.Agda} by the choice of `sa`{.Agda}, and `lam`{.Agda} is transitive.
<!--zh-->
**引理** (`δ∈λ`{.Agda}) 序数 `δ`{.Agda} 属于 `lam`{.Agda}。**证明** 因为 `δ`{.Agda} 是 `Lset α₀`{.Agda} 中的序数，所以它属于 `α₀`{.Agda} (`ord∈Lset→∈`{.Agda})。由 `sa`{.Agda} 的选取，`α₀`{.Agda} 属于 `lam`{.Agda}，而 `lam`{.Agda} 是传递的。
<!--ja-->
**補題** (`δ∈λ`{.Agda}) 順序数 `δ`{.Agda} は `lam`{.Agda} に属する。**証明** `δ`{.Agda} は `Lset α₀`{.Agda} に属する順序数なので、`α₀`{.Agda} に属する (`ord∈Lset→∈`{.Agda})。`α₀`{.Agda} は `sa`{.Agda} の選び方により `lam`{.Agda} に属し、`lam`{.Agda} は推移的である。
<!--/-->

```agda
    δ∈λ : δ ∈ᵗ lam
    δ∈λ = ordλ .fst (ord∈Lset→∈ α₀ oα₀ δ oδ δ∈Lα₀) (sa .snd .snd .fst)
```

<!--en-->
Now the start set. We take `X`{.Agda} to be the successor `sucV δ`{.Agda}. Because `lam`{.Agda} is closed under successor, `X`{.Agda} belongs to `lam`{.Agda}.
<!--zh-->
现在构造起始集合。取 `X`{.Agda} 为后继 `sucV δ`{.Agda}。由于 `lam`{.Agda} 对后继封闭，`X`{.Agda} 属于 `lam`{.Agda}。
<!--ja-->
次に始集合を作る。`X`{.Agda} を後者 `sucV δ`{.Agda} とする。`lam`{.Agda} は後者について閉じているので、`X`{.Agda} は `lam`{.Agda} に属する。
<!--/-->

```agda
  X : V♯
  X = sucV δ

  sucδ∈λ : X ∈ᵗ lam
  sucδ∈λ = succλ δ δ∈λ
```

<!--en-->
The start set lies in the stage, and `∅`{.Agda} belongs to `lam`{.Agda}. A member of `X`{.Agda} is an ordinal below `lam`{.Agda}, by the transitivity of `lam`{.Agda}, and an ordinal below `lam`{.Agda} belongs to `Lset lam`{.Agda} by `ord⊆Lset`{.Agda}. For the empty set we use that `δ`{.Agda} is infinite: `ω`{.Agda} is included in `δ`{.Agda} (`ω⊆`{.Agda}), so `∅`{.Agda}, the numeral `0`{.Agda}, belongs to `δ`{.Agda}, hence to `lam`{.Agda}.
<!--zh-->
起始集合位于该层之内，并且 `∅`{.Agda} 属于 `lam`{.Agda}。`X`{.Agda} 的元素由 `lam`{.Agda} 的传递性是 `lam`{.Agda} 之下的序数，而 `lam`{.Agda} 之下的序数由 `ord⊆Lset`{.Agda} 属于 `Lset lam`{.Agda}。对空集，我们用 `δ`{.Agda} 是无穷的：`ω`{.Agda} 包含于 `δ`{.Agda} (`ω⊆`{.Agda})，所以数码 `0`{.Agda} 即 `∅`{.Agda} 属于 `δ`{.Agda}，从而属于 `lam`{.Agda}。
<!--ja-->
始集合は段階の内部にあり、`∅`{.Agda} は `lam`{.Agda} に属する。`X`{.Agda} の要素は、`lam`{.Agda} の推移性により `lam`{.Agda} より下の順序数であり、`lam`{.Agda} より下の順序数は `ord⊆Lset`{.Agda} により `Lset lam`{.Agda} に属する。空集合については `δ`{.Agda} が無限であることを使う。`ω`{.Agda} は `δ`{.Agda} に含まれ (`ω⊆`{.Agda})、数項 `0`{.Agda} である `∅`{.Agda} は `δ`{.Agda} に属し、したがって `lam`{.Agda} に属する。
<!--/-->

```agda
  X⊆Lλ : (z : V♯) → z ∈ᵗ X → z ∈ᵗ Lset lam
  X⊆Lλ z hz = ord⊆Lset lam ordλ z (ordλ .fst hz sucδ∈λ)

  ∅∈λ : ∅ ∈ᵗ lam
  ∅∈λ = ordλ .fst (ω⊆ δ oδ δ∉ω ∅ (#∈ω zero)) δ∈λ
```

<!--en-->
The start set is constructible: it is the underlying set of the constructible successor `sucʟ δL`{.Agda}, as `sucʟ-fst`{.Agda} records. Pairing `X`{.Agda} with this proof gives the element `XS`{.Agda} of `S`{.Agda}.
<!--zh-->
起始集合是可构造的：它是可构造后继 `sucʟ δL`{.Agda} 的底层集合，`sucʟ-fst`{.Agda} 记录了这一点。把 `X`{.Agda} 与这个证明配成一对，就得到 `S`{.Agda} 的元素 `XS`{.Agda}。
<!--ja-->
始集合は構成可能である。それは構成可能な後者 `sucʟ δL`{.Agda} の基礎となる集合であり、`sucʟ-fst`{.Agda} がこれを記録する。`X`{.Agda} にこの証明を添えて対にすると、`S`{.Agda} の要素 `XS`{.Agda} が得られる。
<!--/-->

```agda
  X-isL : ⟨ isL X ⟩
  X-isL = subst (λ w → ⟨ isL w ⟩) (sucʟ-fst δL) ((sucʟ δL) .snd)

  XS : S
  XS = X , X-isL
```

<!--en-->
**Lemma** (`base`{.Agda}) The start set injects into `μ`{.Agda}. **Proof** Because `δ`{.Agda} is infinite, the shift `Shift.injL`{.Agda} injects its successor into `δ`{.Agda}, and `δ↪μ`{.Agda} continues the chain. The tool `move`{.Agda} carries the first injection from `sucʟ δL`{.Agda} to `XS`{.Agda}, which have the same underlying set, and `injl-trans`{.Agda} composes coded injections.
<!--zh-->
**引理** (`base`{.Agda}) 起始集合单射到 `μ`{.Agda} 中。**证明** 因为 `δ`{.Agda} 是无穷的，移位 `Shift.injL`{.Agda} 把它的后继单射到 `δ`{.Agda} 中，`δ↪μ`{.Agda} 接着延续这条链。工具 `move`{.Agda} 把第一个单射从 `sucʟ δL`{.Agda} 搬到 `XS`{.Agda}，二者的底层集合相同；`injl-trans`{.Agda} 复合编码单射。
<!--ja-->
**補題** (`base`{.Agda}) 始集合は `μ`{.Agda} へ単射に入る。**証明** `δ`{.Agda} が無限なので、シフト `Shift.injL`{.Agda} がその後者を `δ`{.Agda} へ単射に入れ、`δ↪μ`{.Agda} が鎖を続ける。道具 `move`{.Agda} は最初の単射を、基礎となる集合が等しい `sucʟ δL`{.Agda} から `XS`{.Agda} へ運び、`injl-trans`{.Agda} は符号化された単射を合成する。
<!--/-->

```agda
  base : InjL XS μ
  base = injl-trans XS δL μ
    (move (sucʟ δL) XS δL δL (sucʟ-fst δL) refl (Shift.injL δL oδ δ∉ω))
    δ↪μ
```

<!--en-->
Finally, the elementarity `elem`{.Agda} of the hull of `X`{.Agda} in `Lset lam`{.Agda} comes from `HullElemDown`{.Agda}, and the counting of hulls turns `base`{.Agda} into `hull↪μ`{.Agda}, the coded injection of the hull into `μ`{.Agda}. The cardinal `μ`{.Agda} is infinite, and this is what the counting needs.
<!--zh-->
最后，`X`{.Agda} 在 `Lset lam`{.Agda} 中的壳的初等性 `elem`{.Agda} 来自 `HullElemDown`{.Agda}，而壳的计数把 `base`{.Agda} 变成 `hull↪μ`{.Agda}，即壳到 `μ`{.Agda} 的编码单射。基数 `μ`{.Agda} 是无穷的，计数需要的正是这一点。
<!--ja-->
最後に、`X`{.Agda} の `Lset lam`{.Agda} における包の初等性 `elem`{.Agda} は `HullElemDown`{.Agda} から得られ、包の計数が `base`{.Agda} を、包から `μ`{.Agda} への符号化された単射 `hull↪μ`{.Agda} に変える。基数 `μ`{.Agda} は無限であり、計数が必要とするのはこの点である。
<!--/-->

```agda
  elem = HullElemDown.elem lam ordλ X X⊆Lλ ∅∈λ

  hull↪μ = Count.hull↪κ lam ordλ succλ X X⊆Lλ ∅∈λ elem sup X-isL μ oμ cμ μ∉ω base
```

<!--en-->
Now the module `Site`{.Agda} applies to `X`{.Agda}. Its results are the ordinal `β`{.Agda} with the equation `ext`{.Agda}, the stage `Lβ`{.Agda}, the hull `hullL`{.Agda} and the coded injection `Lβ↪M`{.Agda}.
<!--zh-->
现在把模块 `Site`{.Agda} 用于 `X`{.Agda}。它的结果是序数 `β`{.Agda} 及等式 `ext`{.Agda}、层 `Lβ`{.Agda}、壳 `hullL`{.Agda} 和编码单射 `Lβ↪M`{.Agda}。
<!--ja-->
ここでモジュール `Site`{.Agda} を `X`{.Agda} に適用する。結果は、順序数 `β`{.Agda} と等式 `ext`{.Agda}、段階 `Lβ`{.Agda}、包 `hullL`{.Agda}、符号化された単射 `Lβ↪M`{.Agda} である。
<!--/-->

```agda
  module St = Site lam ordλ succλ X X⊆Lλ ∅∈λ elem sup X-isL
    using ( β; oβ; ext; Lβ; hullL; Lβ↪M )
```

<!--en-->
The argument that follows locates `δ`{.Agda} in the collapse, so it needs the hull `M`{.Agda} again, the inclusion `X⊆M`{.Agda}, and the collapse `π`{.Agda} with `fixes`{.Agda} and `πX-intro`{.Agda}.
<!--zh-->
接下来的论证要在塌缩中定位 `δ`{.Agda}，所以再次需要壳 `M`{.Agda}、包含 `X⊆M`{.Agda}，以及带有 `fixes`{.Agda} 和 `πX-intro`{.Agda} 的塌缩 `π`{.Agda}。
<!--ja-->
続く議論は崩壊の中で `δ`{.Agda} の位置を調べるので、包 `M`{.Agda}、包含 `X⊆M`{.Agda}、そして `fixes`{.Agda} と `πX-intro`{.Agda} をもつ崩壊 `π`{.Agda} をふたたび必要とする。
<!--/-->

```agda
  module HS = HullStage lam ordλ succλ X X⊆Lλ ∅∈λ using ( M )
  module HSH = HullStage.H lam ordλ succλ X X⊆Lλ ∅∈λ using ( X⊆M )
  module HSC = HullStage.C lam ordλ succλ X X⊆Lλ ∅∈λ
    using ( π; fixes; πX-intro )
```

<!--en-->
The ordinal `δ`{.Agda} is a member of its successor `X`{.Agda}, and `X`{.Agda} is included in the hull, so `δ`{.Agda} belongs to `M`{.Agda}.
<!--zh-->
序数 `δ`{.Agda} 是它的后继 `X`{.Agda} 的元素，而 `X`{.Agda} 包含于壳，所以 `δ`{.Agda} 属于 `M`{.Agda}。
<!--ja-->
順序数 `δ`{.Agda} は自身の後者 `X`{.Agda} の要素であり、`X`{.Agda} は包に含まれるので、`δ`{.Agda} は `M`{.Agda} に属する。
<!--/-->

```agda
  δ∈X : δ ∈ᵗ X
  δ∈X = self∈sucV δ

  δ∈M : δ ∈ᵗ HS.M
  δ∈M = HSH.X⊆M δ δ∈X
```

<!--en-->
**Lemma** (`πδ`{.Agda}) The collapse fixes `δ`{.Agda}. **Proof** The theorem `fixes`{.Agda} says that the collapse is the identity on any transitive subset of the hull. The set `X`{.Agda} is transitive, because it is the successor of an ordinal (`suc-ord`{.Agda}), and `δ`{.Agda} belongs to it.
<!--zh-->
**引理** (`πδ`{.Agda}) 塌缩固定 `δ`{.Agda}。**证明** 定理 `fixes`{.Agda} 说，塌缩在壳的任何传递子集上是恒等映射。集合 `X`{.Agda} 是传递的，因为它是序数的后继 (`suc-ord`{.Agda})，而 `δ`{.Agda} 属于它。
<!--ja-->
**補題** (`πδ`{.Agda}) 崩壊は `δ`{.Agda} を動かさない。**証明** 定理 `fixes`{.Agda} は、崩壊が包の任意の推移的部分集合の上で恒等写像であることを述べる。集合 `X`{.Agda} は順序数の後者なので推移的であり (`suc-ord`{.Agda})、`δ`{.Agda} はそれに属する。
<!--/-->

```agda
  πδ : HSC.π δ ≡ δ
  πδ = HSC.fixes X HSH.X⊆M (suc-ord oδ .fst) δ δ∈X
```

<!--en-->
**Lemma** (`δ∈Lβ`{.Agda}) The ordinal `δ`{.Agda} belongs to the stage `Lset β`{.Agda}. **Proof** Since `δ`{.Agda} belongs to the hull, its image `π δ`{.Agda} belongs to the image of the collapse (`πX-intro`{.Agda}), which is `Lset β`{.Agda} by `ext`{.Agda}. The previous lemma replaces `π δ`{.Agda} by `δ`{.Agda}.
<!--zh-->
**引理** (`δ∈Lβ`{.Agda}) 序数 `δ`{.Agda} 属于层 `Lset β`{.Agda}。**证明** 因为 `δ`{.Agda} 属于壳，它的像 `π δ`{.Agda} 属于塌缩的像 (`πX-intro`{.Agda})，由 `ext`{.Agda} 这个像就是 `Lset β`{.Agda}。上一条引理把 `π δ`{.Agda} 换成 `δ`{.Agda}。
<!--ja-->
**補題** (`δ∈Lβ`{.Agda}) 順序数 `δ`{.Agda} は段階 `Lset β`{.Agda} に属する。**証明** `δ`{.Agda} は包に属するので、その像 `π δ`{.Agda} は崩壊の像に属し (`πX-intro`{.Agda})、この像は `ext`{.Agda} により `Lset β`{.Agda} である。直前の補題が `π δ`{.Agda} を `δ`{.Agda} に置き換える。
<!--/-->

```agda
  δ∈Lβ : δ ∈ᵗ Lset St.β
  δ∈Lβ = subst (λ w → w ∈ᵗ Lset St.β) πδ
    (subst (λ w → HSC.π δ ∈ᵗ w) St.ext (HSC.πX-intro δ δ∈M))
```

<!--en-->
An ordinal that lies in a stage `Lset β`{.Agda} belongs to the index `β`{.Agda} (`ord∈Lset→∈`{.Agda}), which gives `δ∈β`{.Agda}. We also package the stage `Lset δ`{.Agda} as the constructible set `Lδ`{.Agda}, the domain of the injection we are after.
<!--zh-->
落在层 `Lset β`{.Agda} 中的序数属于索引 `β`{.Agda} (`ord∈Lset→∈`{.Agda})，这给出 `δ∈β`{.Agda}。我们还把层 `Lset δ`{.Agda} 打包成可构造集合 `Lδ`{.Agda}，它是我们要找的单射的定义域。
<!--ja-->
段階 `Lset β`{.Agda} に属する順序数は添字 `β`{.Agda} に属する (`ord∈Lset→∈`{.Agda})。これが `δ∈β`{.Agda} を与える。また段階 `Lset δ`{.Agda} を構成可能集合 `Lδ`{.Agda} にまとめる。これが求める単射の定義域である。
<!--/-->

```agda
  δ∈β : δ ∈ᵗ St.β
  δ∈β = ord∈Lset→∈ St.β St.oβ δ oδ δ∈Lβ

  Lδ : S
  Lδ = LsetS δ oδ
```

<!--en-->
**Lemma** (`result`{.Agda}) The stage `Lδ`{.Agda} injects into `δL`{.Agda} by a coded injection. **Proof** The inclusion of `Lδ`{.Agda} in `Lβ`{.Agda} holds by the monotonicity `Lset-mono`{.Agda} of stages, since `δ`{.Agda} belongs to `β`{.Agda}, and `inclusion-coded`{.Agda} makes it a coded injection. It is followed by `Lβ↪M`{.Agda} into the hull, by `hull↪μ`{.Agda} into `μ`{.Agda}, and by `μ↪δ`{.Agda} back into `δL`{.Agda}.
<!--zh-->
**引理** (`result`{.Agda}) 层 `Lδ`{.Agda} 通过编码单射单射到 `δL`{.Agda} 中。**证明** `Lδ`{.Agda} 包含于 `Lβ`{.Agda}，这由各层的单调性 `Lset-mono`{.Agda} 得到，因为 `δ`{.Agda} 属于 `β`{.Agda}；`inclusion-coded`{.Agda} 把它变成编码单射。随后依次是 `Lβ↪M`{.Agda} 到壳中，`hull↪μ`{.Agda} 到 `μ`{.Agda} 中，以及 `μ↪δ`{.Agda} 回到 `δL`{.Agda} 中。
<!--ja-->
**補題** (`result`{.Agda}) 段階 `Lδ`{.Agda} は、符号化された単射によって `δL`{.Agda} へ単射に入る。**証明** `Lδ`{.Agda} の `Lβ`{.Agda} への包含は、`δ`{.Agda} が `β`{.Agda} に属することから、段階の単調性 `Lset-mono`{.Agda} により成り立ち、`inclusion-coded`{.Agda} がそれを符号化された単射にする。続いて `Lβ↪M`{.Agda} で包へ、`hull↪μ`{.Agda} で `μ`{.Agda} へ、`μ↪δ`{.Agda} で `δL`{.Agda} へ戻る。
<!--/-->

```agda
  result : InjL Lδ δL
  result = injl-trans Lδ St.Lβ δL
    (inclusion-coded Lδ St.Lβ (λ z hz → Lset-mono {α = St.β} {β = δ} δ∈β hz))
    (injl-trans St.Lβ St.hullL δL St.Lβ↪M
      (injl-trans St.hullL μ δL hull↪μ μ↪δ))
```

</div>
</details>

<!--en-->
## The stage estimate

The submodule `At`{.Agda} needs a cardinal representative of `δ`{.Agda}, and what we are given is only an ordinal. The estimate `StageCountedCoded`{.Agda}, assumed by the assembly of GCH, closes this gap.

**Theorem** (`stage-counted`{.Agda}) Every stage of an infinite constructible ordinal injects into the ordinal by a coded injection.
<!--zh-->
## 层的估计

子模块 `At`{.Agda} 需要 `δ`{.Agda} 的基数代表，而我们手头只有一个序数。GCH 的装配所假设的估计 `StageCountedCoded`{.Agda}，补上了这个缺口。

**定理** (`stage-counted`{.Agda}) 无穷可构造序数的每个层都通过编码单射单射到该序数中。
<!--ja-->
## 段階の評価

部分モジュール `At`{.Agda} は `δ`{.Agda} の基数代表を必要とするが、手元にあるのは順序数だけである。GCH の組み立てが仮定する評価 `StageCountedCoded`{.Agda} は、この隔たりを埋める。

**定理** (`stage-counted`{.Agda}) 無限な構成可能順序数の段階は、符号化された単射によってその順序数へ単射に入る。
<!--/-->

```agda
stage-counted : StageCountedCoded
stage-counted δ Lδ oδ δ∉ω q = bind♯ (cardOf δ oδ) build
  where
```

<!--en-->
**Proof** The cardinal representative `cardOf`{.Agda} exists only as a sheaf existential, so `bind♯`{.Agda} lets us work inside a local `μ`{.Agda}. The goal `InjL Lδ δ`{.Agda} is itself a sheaf existential, so no particular representative is selected. The function `build`{.Agda} receives the data of the representative: `μ`{.Agda} is an ordinal and a cardinal, it is included in `δ`{.Agda}, and there are coded injections between `δ`{.Agda} and `μ`{.Agda} in both directions.
<!--zh-->
**证明** 基数代表 `cardOf`{.Agda} 只以层化存在量化的形式存在，所以 `bind♯`{.Agda} 让我们在局部的 `μ`{.Agda} 之内工作。目标 `InjL Lδ δ`{.Agda} 本身是层化存在量化，所以并未选出特定的代表。函数 `build`{.Agda} 接收代表的数据：`μ`{.Agda} 是序数也是基数，它包含于 `δ`{.Agda}，并且 `δ`{.Agda} 与 `μ`{.Agda} 之间在两个方向上都有编码单射。
<!--ja-->
**証明** 基数代表 `cardOf`{.Agda} は層化存在量化としてしか存在しないので、`bind♯`{.Agda} により局所的な `μ`{.Agda} の内側で議論する。目標 `InjL Lδ δ`{.Agda} 自身が層化存在量化なので、特定の代表は選ばれない。関数 `build`{.Agda} は代表のデータを受け取る。`μ`{.Agda} は順序数かつ基数であり、`δ`{.Agda} に含まれ、`δ`{.Agda} と `μ`{.Agda} の間には両方向の符号化された単射がある。
<!--/-->

```agda
  build : Σ[ μ ∶ S ]
            ( IsOrd (μ .fst) × IsCardinalL μ
            × ((z : V♯) → z ∈ᵗ μ .fst → z ∈ᵗ δ .fst)
            × InjL δ μ × InjL μ δ )
        → InjL Lδ δ
```

<!--en-->
Given these data, `At.result`{.Agda} gives the injection of `Lset δ`{.Agda} into `δ`{.Agda}. It concerns the stage packaged as `LsetS δ oδ`{.Agda}, and `move`{.Agda} transfers it to `Lδ`{.Agda}, which has the same underlying set by the hypothesis `q`{.Agda}.
<!--zh-->
有了这些数据，`At.result`{.Agda} 给出 `Lset δ`{.Agda} 到 `δ`{.Agda} 中的单射。它关于打包成 `LsetS δ oδ`{.Agda} 的层，`move`{.Agda} 把它转移到 `Lδ`{.Agda}，二者的底层集合由假设 `q`{.Agda} 相同。
<!--ja-->
これらのデータのもとで、`At.result`{.Agda} は `Lset δ`{.Agda} から `δ`{.Agda} への単射を与える。それは `LsetS δ oδ`{.Agda} としてまとめた段階についてのものであり、`move`{.Agda} がそれを、仮定 `q`{.Agda} により基礎となる集合が等しい `Lδ`{.Agda} へ移す。
<!--/-->

```agda
  build (μ , oμ , cμ , μ⊆δ , δ↪μ , μ↪δ) =
    move (LsetS (δ .fst) oδ) Lδ δ δ (sym q) refl
      (At.result δ oδ δ∉ω μ oμ cμ μ∉ω δ↪μ μ↪δ)
    where
```

<!--en-->
The remaining hypothesis of `At`{.Agda} is that `μ`{.Agda} is not in `ω`{.Agda}. If it were, `δ`{.Agda} would inject into a finite ordinal, and `no-fin`{.Agda} excludes this for an infinite `δ`{.Agda}.
<!--zh-->
`At`{.Agda} 的最后一个假设是 `μ`{.Agda} 不属于 `ω`{.Agda}。若属于，`δ`{.Agda} 就会单射到一个有限序数中，而对无穷的 `δ`{.Agda}，`no-fin`{.Agda} 排除了这种情形。
<!--ja-->
`At`{.Agda} の残りの仮定は、`μ`{.Agda} が `ω`{.Agda} に属さないことである。属するなら `δ`{.Agda} は有限順序数へ単射に入ることになるが、無限な `δ`{.Agda} についてはそれを `no-fin`{.Agda} が排除する。
<!--/-->

```agda
    μ∉ω : μ .fst ∈ᵗ ω → ⊥₀
    μ∉ω h = no-fin δ μ oδ δ∉ω h δ↪μ
```

<!--en-->
## Recap

The chapter counts the stage of an infinite constructible ordinal by its index. The module `Site`{.Agda} turns the collapse of a Skolem hull into a coded injection of a stage `Lset β`{.Agda} into the hull, by inverting the collapse through the formula `piFo`{.Agda}. The module `At`{.Agda} applies it to the hull of the successor of `δ`{.Agda}, counted by a cardinal representative, and condensation places `δ`{.Agda} in `β`{.Agda}. The theorem `stage-counted`{.Agda} supplies the representative and states the result for every infinite `δ`{.Agda}.
<!--zh-->
## 小结

本章用索引来计数无穷可构造序数的层。模块 `Site`{.Agda} 通过公式 `piFo`{.Agda} 对塌缩求逆，把 Skolem 壳的塌缩变成层 `Lset β`{.Agda} 到壳中的编码单射。模块 `At`{.Agda} 把它用于 `δ`{.Agda} 的后继的壳，由基数代表来计数，凝聚则把 `δ`{.Agda} 放进 `β`{.Agda}。定理 `stage-counted`{.Agda} 提供基数代表，并对每个无穷的 `δ`{.Agda} 陈述这一结果。
<!--ja-->
## まとめ

本章は、無限な構成可能順序数の段階をその添字で数えた。モジュール `Site`{.Agda} は、論理式 `piFo`{.Agda} を通して崩壊の逆を作り、Skolem 包の崩壊を、段階 `Lset β`{.Agda} から包への符号化された単射に変える。モジュール `At`{.Agda} はそれを `δ`{.Agda} の後者の包に適用し、包は基数代表で数え、凝縮が `δ`{.Agda} を `β`{.Agda} に置く。定理 `stage-counted`{.Agda} は基数代表を与え、この結果をすべての無限な `δ`{.Agda} について述べる。
<!--/-->
