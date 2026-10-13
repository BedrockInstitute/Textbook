```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Composition and inclusion of coded injections
<!--zh-->
# 编码单射的复合与包含
<!--ja-->
# 符号化された単射の合成と包含
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter shows that coded injections compose (`injl-trans`{.Agda}) and that an inclusion of sets is coded by the identity graph (`inclusion-coded`{.Agda}). It also shows that no injection exists from `ω`{.Agda} into the square of a finite ordinal (`no-inj-finite-ω`{.Agda}), and that internal injections are stable (`stableInjL`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章证明编码单射可以复合 (`injl-trans`{.Agda})，且集合的包含由恒等映射的图编码 (`inclusion-coded`{.Agda})。本章还证明不存在从 `ω`{.Agda} 到有限序数之平方的单射 (`no-inj-finite-ω`{.Agda})，并证明内部单射是稳定的 (`stableInjL`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、符号化された単射が合成できること (`injl-trans`{.Agda}) と、集合の包含が恒等写像のグラフで符号化されること (`inclusion-coded`{.Agda}) を示す。また `ω`{.Agda} から有限順序数の平方への単射が存在しないこと (`no-inj-finite-ω`{.Agda}) と、内部の単射が安定であること (`stableInjL`{.Agda}) も示す。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.InjectionComposition {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( null⊥; hProp♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯; stable→null )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _≐_; _∧̇_; ∃̇_ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; sep; trunc; 𝒮ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj )
open import V.Constructions {ℓ} Ω♯r using ( sucV; #_; ω )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; IsOrd; _⊨_ )
open import L.Ordinal {ℓ} Ω♯r using ( ω-ord; #∈ω )
import L.Ordinal.SquareLaw {ℓ} Ω♯r as SQ
open import L.Recursion {ℓ} ds Ω♯r using ( smallDom )
open import L.Axioms.Full {ℓ} ds Ω♯r using ( hasSeparationL )
open import L.Coding.Model {ℓ} Ω♯r
  using ( prAtL; prAtL-adequate; prʟ; prʟ-fst; svAt; svAt-in; svAt-out
        ; domAt; domAt-in; domAt-out; domAt-intro )
open import L.Coding.Model {ℓ} Ω♯r using ( appC; appC-adequate ) public
open import L.Coding.Injection {ℓ} Ω♯r using ( injAt; injAt-out; injAt-in; module Small )
open import L.Cardinal {ℓ} Ω♯r using ( InjCode; InjL )
open import L.DefinableInjection {ℓ} ds Ω♯r using ( DefinableMap ) renaming ( module Inj to DefinableInj )
open import L.ExistentialReflection {ℓ} ds Ω♯r using ( stable⊨ )
open import L.Stage {ℓ} Ω♯r using ( stable∃L )
import V.Description
```

<!--en-->
## A common constructible bound

Composition and inclusion produce new coded injections, so each of them has to build a new graph. A graph is a set of ordered pairs, and the way to build it inside `L` is to separate it from a set that contains every candidate pair. Separation for a formula of arbitrary complexity is available in `L` by the description principle, which this chapter receives as the parameter `ds`{.Agda}. What it needs from us is a single constructible set that bounds all candidates. The chapter also proves, independently of these constructions, that no injection exists from `ω`{.Agda} into the square of a finite ordinal.

As before, `S`{.Agda} is the carrier of the constructible structure and `x ∈ᵗ y`{.Agda} is the underlying type of membership in the hierarchy. The module `SQ`{.Agda} provides the finite side of the argument, and its submodule `FiniteBase`{.Agda} is opened.
<!--zh-->
## 共同的可构造界

复合与包含都产生新的编码单射，所以各自都要构造一张新的图。图是有序对的集合，在 `L` 内部构造它的办法，是从一个包含所有候选有序对的集合中把它分离出来。`L` 中对任意复杂度的公式都有分离，这依赖描述原理，本章以参数 `ds`{.Agda} 接收它。它要求我们提供的，只是一个界住所有候选者的可构造集合。本章还独立于这些构造证明：不存在从 `ω`{.Agda} 到有限序数之平方的单射。

如前，`S`{.Agda} 是可构造结构的载体，`x ∈ᵗ y`{.Agda} 是[层级]{.term-ref #hierarchy}成员关系的底层类型。模块 `SQ`{.Agda} 提供论证的有限部分，其子模块 `FiniteBase`{.Agda} 被打开。
<!--ja-->
## 構成可能な共通の上界

合成と包含はどちらも新しい符号化された単射を作るので、それぞれ新しいグラフを構成しなければならない。グラフは順序対の集合であり、`L` の内部でそれを作る方法は、すべての候補の対を含む集合から分出することである。`L` では任意の複雑さの論理式について分出が使えるが、それは記述原理によるものであり、本章はそれを引数 `ds`{.Agda} として受け取る。分出が私たちに求めるのは、すべての候補を抑える一つの構成可能集合だけである。本章はまた、これらの構成とは独立に、`ω`{.Agda} から有限順序数の平方への単射が存在しないことも示す。

これまでどおり、`S`{.Agda} は構成可能構造の台であり、`x ∈ᵗ y`{.Agda} は階層の帰属関係の基礎型である。モジュール `SQ`{.Agda} は議論の有限の側を供給し、その部分モジュール `FiniteBase`{.Agda} を開く。
<!--/-->

```agda
open SQ using ( module FiniteBase )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Satisfaction `γ ⊨ φ`{.Agda} is satisfaction in the constructible structure, so the unbounded quantifiers of `φ`{.Agda} range over `S`{.Agda}. It is the shared relation of the constructible universe, imported from `L.Constructible`{.Agda}. Every graph below is described by formulas read against environments of elements of `S`{.Agda}.
<!--zh-->
满足关系 `γ ⊨ φ`{.Agda} 是可构造结构中的满足关系，所以 `φ`{.Agda} 的无界量词取遍 `S`{.Agda}。它是各章共用的可构造宇宙的满足关系，从 `L.Constructible`{.Agda} 导入。下面的每张图都由在 `S` 的元素所成环境中解读的公式描述。
<!--ja-->
充足 `γ ⊨ φ`{.Agda} は構成可能構造での充足であり、`φ`{.Agda} の非有界の量化子は `S`{.Agda} を走る。これは各章が共有する構成可能宇宙の充足関係であり、`L.Constructible`{.Agda} から取り込む。以下のグラフはすべて、`S`{.Agda} の要素の環境で読まれる論理式によって記述される。
<!--/-->

<!--en-->
The finite side is the numeral dictionary of `FiniteBase`{.Agda}. A member of `ω`{.Agda} is a numeral, in the sense of a sheaf existential (`ω-mem→numeral`{.Agda}). The map `fromFin`{.Agda} sends the standard finite set to the presentation of a numeral, injectively (`fromFin-inj`{.Agda}) and surjectively up to a sheaf existential (`fromFin-onto`{.Agda}). The module `AbstractChase`{.Agda} derives the exclusion from these facts.
<!--zh-->
有限部分是 `FiniteBase`{.Agda} 的数码词典。`ω`{.Agda} 的成员是数码，意思是层化存在量化意义下的 (`ω-mem→numeral`{.Agda})。映射 `fromFin`{.Agda} 把标准有限集送到数码的呈现，它是单射 (`fromFin-inj`{.Agda})，并在层化存在量化的意义下是满射 (`fromFin-onto`{.Agda})。模块 `AbstractChase`{.Agda} 由这些事实推出排除结论。
<!--ja-->
有限の側は `FiniteBase`{.Agda} の数項の辞書である。`ω`{.Agda} の要素は数項であり、それは層化存在量化の意味である (`ω-mem→numeral`{.Agda})。写像 `fromFin`{.Agda} は標準の有限集合を数項の提示へ送り、単射であり (`fromFin-inj`{.Agda})、層化存在量化の意味で全射である (`fromFin-onto`{.Agda})。モジュール `AbstractChase`{.Agda} は、これらの事実から排除の結論を導く。
<!--/-->

```agda
open FiniteBase using ( ω-mem→numeral; fromFin; fromFin-inj; fromFin-onto; module AbstractChase )
```

<!--en-->
Two lemmas of the cubical library serve the exclusion below. The map `pathToEquiv`{.Agda} turns a path between types into an equivalence, and the round-trip law `retEq`{.Agda} of an equivalence recovers an input from the output of the inverse.
<!--zh-->
下面的排除结论用到立方库的两个引理。映射 `pathToEquiv`{.Agda} 把类型之间的路径变成类型等价，而类型等价的往返律 `retEq`{.Agda} 从逆的输出恢复出输入。
<!--ja-->
以下の排除の結論には、キュービカルライブラリの二つの補題が使われる。写像 `pathToEquiv`{.Agda} は型の間のパスを型同値に変え、型同値の往復則 `retEq`{.Agda} は逆の出力から入力を取り戻す。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( retEq )
open import Cubical.Foundations.Univalence using ( pathToEquiv )
```

<!--en-->
The shared device accepts any small indexed family `g : I → S` and returns a constructible set that contains every `g i`. It rests on the lemma `smallDom`{.Agda}: the stages of the members of a small family lie below one ordinal, and the stage at that ordinal is the bound. The later module `PairBound`{.Agda} specializes the device to the ordered pairs arising from a chosen domain and codomain.
<!--zh-->
这个共用的装置接受任何小的索引族 `g : I → S`，返回一个含有每个 `g i` 的可构造集合。它依赖引理 `smallDom`{.Agda}：小族各成员所在的[层]{.term-ref #stage}都在某个序数之下，而该序数处的[层]{.term-ref #stage}就是界。后面的模块 `PairBound`{.Agda} 把这个装置专门用于由选定的定义域和余域产生的有序对。
<!--ja-->
共通の仕組みは、小さな添字族 `g : I → S` を受け取り、すべての `g i` を含む構成可能集合を返す。これは補題 `smallDom`{.Agda} に基づく。小さな族の各要素の[段階]{.term-ref #stage}はある順序数の下にあり、その順序数での段階が上界になる。後のモジュール `PairBound`{.Agda} は、この仕組みを、選ばれた定義域と余域から生じる順序対に特化する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module StageBound (I : Type ℓ) (g : I → S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`bnd`{.Agda}) The bound is the constructible set that `smallDom`{.Agda} returns for the family `g`{.Agda}. It is declared `opaque`{.Agda}, because later proofs need only the membership property below, not the way the set was obtained.
<!--zh-->
**构造** (`bnd`{.Agda}) 界是 `smallDom`{.Agda} 对族 `g`{.Agda} 返回的可构造集合。它声明为 `opaque`{.Agda}，因为之后的证明只需要下面的成员关系性质，而不需要这个集合是怎样得到的。
<!--ja-->
**構成** (`bnd`{.Agda}) 上界は、`smallDom`{.Agda} が族 `g`{.Agda} に対して返す構成可能集合である。これは `opaque`{.Agda} と宣言される。以後の証明が必要とするのは次の帰属の性質だけであり、この集合がどう得られたかではないからである。
<!--/-->

```agda
  opaque
    bnd : S
    bnd = smallDom I g .fst
```

<!--en-->
**Lemma** (`below`{.Agda}) Every member of the family, read as an element of the hierarchy, belongs to the bound. Each pair admitted to a relation later reaches the bound through this fact.
<!--zh-->
**引理** (`below`{.Agda}) 族的每个成员，作为[层级]{.term-ref #hierarchy}的元素读出，都属于这个界。之后进入某个关系的每个有序对，都通过这个事实到达界。
<!--ja-->
**補題** (`below`{.Agda}) 族の各要素は、階層の要素として読むと、上界に属する。後で関係に入る各対は、この事実を通して上界に届く。
<!--/-->

```agda
    below : (i : I) → (g i) .fst ∈ᵗ bnd .fst
    below = smallDom I g .snd
```

</div>
</details>

<!--en-->
## Excluding finite targets

The next claim is that no injection exists from `ω`{.Agda} into the square of a finite ordinal. It is independent of the graph constructions that follow. The argument uses three facts. Every member of `ω`{.Agda} is a numeral in the sense of a sheaf existential. Each numeral presents a finite set, with injective dictionaries in both directions. And an abstract chase turns an injection from a fixed type into the square of a finite set, together with injections of all finite presentations into that fixed type, into an injection from a larger finite set into a smaller one.

The first fact about `ω`{.Agda} is that it is closed under successor.

**Lemma** (`ω-limit`{.Agda}) If `γ`{.Agda} belongs to `ω`{.Agda}, so does its successor `sucV γ`{.Agda}. A member of `ω`{.Agda} is a numeral only in the weak sense, but the membership of the successor is a null proposition, so the sheaf existential can be eliminated into it. For a numeral `n`{.Agda} with `γ ≡ # n`{.Agda}, the successor is the numeral `suc n`{.Agda}, which belongs to `ω`{.Agda}, and the identification is transported along the path.
<!--zh-->
## 排除有限的目标

接下来要证明：不存在从 `ω`{.Agda} 到有限序数之平方的单射。这与后面的图的构造无关。论证用到三个事实。`ω`{.Agda} 的每个成员在层化存在量化的意义下是数码。每个数码呈现一个有限集，两个方向都有单射的词典。最后，一个抽象的追逐把「从固定类型到有限集平方的单射」连同「所有有限呈现到该固定类型的单射」变成一个从较大有限集到较小有限集的单射。

关于 `ω`{.Agda} 的第一个事实是它对后继封闭。

**引理** (`ω-limit`{.Agda}) 若 `γ`{.Agda} 属于 `ω`{.Agda}，则它的后继 `sucV γ`{.Agda} 也属于 `ω`{.Agda}。`ω`{.Agda} 的成员只在弱的意义下是数码，但后继的成员关系是零化命题，所以可以把层化存在量化消去到其中。对满足 `γ ≡ # n`{.Agda} 的数码 `n`{.Agda}，后继就是数码 `suc n`{.Agda}，它属于 `ω`{.Agda}，同一性沿路径传输。
<!--ja-->
## 有限の対象の排除

次に、`ω`{.Agda} から有限順序数の平方への単射が存在しないことを示す。これは後に続くグラフの構成とは独立である。議論は三つの事実を使う。`ω`{.Agda} の各要素は、層化存在量化の意味で数項である。各数項は有限集合を提示し、両方向に単射な辞書がある。そして抽象的な追跡が、固定された型から有限集合の平方への単射と、すべての有限な提示からその固定された型への単射から、より大きな有限集合からより小さな有限集合への単射を作る。

`ω`{.Agda} についての第一の事実は、それが後者について閉じていることである。

**補題** (`ω-limit`{.Agda}) `γ`{.Agda} が `ω`{.Agda} に属するなら、その後者 `sucV γ`{.Agda} も `ω`{.Agda} に属する。`ω`{.Agda} の要素が数項であるのは弱い意味でだけだが、後者の帰属は零化命題なので、層化存在量化をその中へ除去できる。`γ ≡ # n`{.Agda} をみたす数項 `n`{.Agda} について、後者は数項 `suc n`{.Agda} であり、それは `ω`{.Agda} に属し、同一視はパスに沿って輸送される。
<!--/-->

```agda
ω-limit : (γ : V♯) → γ ∈ᵗ ω → sucV γ ∈ᵗ ω
ω-limit γ γ∈ω = rec♯ ((sucV γ ∈ ω) .fst) ((sucV γ ∈ ω) .snd) go (ω-mem→numeral γ γ∈ω)
  where
  go : Σ[ n ∶ ℕ ] (γ ≡ # n) → sucV γ ∈ᵗ ω
  go (n , p) = subst (λ w → sucV w ∈ᵗ ω) (sym p) (#∈ω (suc n))
```

<!--en-->
**Construction** (`numeral-into-ω`{.Agda}) The numerals embed into the presentation of `ω`{.Agda}. An index `i`{.Agda} of the presentation of the numeral `# m`{.Agda} names an element of that numeral. The numeral belongs to `ω`{.Agda}, and `ω`{.Agda} is transitive, so the named element belongs to `ω`{.Agda} as well. Its fibre in the presentation of `ω`{.Agda}, given by `∈-asFiber`{.Agda}, returns the index of `⟪ ω ⟫`{.Agda} that presents it.
<!--zh-->
**构造** (`numeral-into-ω`{.Agda}) 数码嵌入 `ω`{.Agda} 的呈现。数码 `# m`{.Agda} 的呈现的指标 `i`{.Agda} 命名该数码的一个元素。这个数码属于 `ω`{.Agda}，而 `ω`{.Agda} 是传递的，所以被命名的元素也属于 `ω`{.Agda}。由 `∈-asFiber`{.Agda} 给出的它在 `ω`{.Agda} 的呈现中的纤维，返回呈现它的 `⟪ ω ⟫`{.Agda} 的指标。
<!--ja-->
**構成** (`numeral-into-ω`{.Agda}) 数項は `ω`{.Agda} の提示に埋め込まれる。数項 `# m`{.Agda} の提示の添字 `i`{.Agda} は、その数項の要素を名指す。数項は `ω`{.Agda} に属し、`ω`{.Agda} は推移的なので、名指された要素も `ω`{.Agda} に属する。`∈-asFiber`{.Agda} が与える `ω`{.Agda} の提示におけるそのファイバーは、それを提示する `⟪ ω ⟫`{.Agda} の添字を返す。
<!--/-->

```agda
numeral-into-ω : (m : ℕ) → ⟪ # m ⟫ → ⟪ ω ⟫
numeral-into-ω m i = ∈-asFiber (ω-ord .fst (member (# m) i) (#∈ω m)) .fst
```

<!--en-->
**Lemma** (`numeral-into-ω-inj`{.Agda}) The embedding is injective. Suppose two indices `i₁`{.Agda} and `i₂`{.Agda} of the same numeral have equal images in the presentation of `ω`{.Agda}.
<!--zh-->
**引理** (`numeral-into-ω-inj`{.Agda}) 这个嵌入是单射。设同一数码的两个指标 `i₁`{.Agda} 与 `i₂`{.Agda} 在 `ω`{.Agda} 的呈现中的像相等。
<!--ja-->
**補題** (`numeral-into-ω-inj`{.Agda}) この埋め込みは単射である。同じ数項の二つの添字 `i₁`{.Agda} と `i₂`{.Agda} の `ω`{.Agda} の提示における像が等しいとする。
<!--/-->

```agda
numeral-into-ω-inj : (m : ℕ) (i₁ i₂ : ⟪ # m ⟫)
                   → numeral-into-ω m i₁ ≡ numeral-into-ω m i₂ → i₁ ≡ i₂
```

<!--en-->
**Proof** The two fibre equations convert the equality of images into an equality of the presented elements inside the numeral. Since the presentation of the numeral is injective, by `↪-inj`{.Agda}, the indices coincide. The only injectivity used on the `ω`{.Agda} side is that of the numeral's own presentation.
<!--zh-->
**证明** 两条纤维等式把像的相等转化为数码内部所呈现元素的相等。数码自己的呈现是单射的，由 `↪-inj`{.Agda}，两个指标重合。在 `ω`{.Agda} 一侧用到的唯一单射性，是数码自己的呈现的单射性。
<!--ja-->
**証明** 二つのファイバーの等式が、像の等しさを数項の内部で提示される要素の等しさに変える。数項自身の提示は単射なので、`↪-inj`{.Agda} により添字は一致する。`ω`{.Agda} の側で使う単射性は、数項自身の提示のそれだけである。
<!--/-->

```agda
numeral-into-ω-inj m i₁ i₂ e = ↪-inj {v = # m}
  (sym (∈-asFiber (ω-ord .fst (member (# m) i₁) (#∈ω m)) .snd)
    ∙ cong (⟪ ω ⟫↪) e
    ∙ ∈-asFiber (ω-ord .fst (member (# m) i₂) (#∈ω m)) .snd)
```

<!--en-->
**Lemma** (`no-inj-finite-ω`{.Agda}) For every numeral `# n`{.Agda}, there is no injective function from the presentation of `ω`{.Agda} to the square of the presentation of `# n`{.Agda}. The statement is about functions between types, not about the internal relation `InjL`{.Agda}.
<!--zh-->
**引理** (`no-inj-finite-ω`{.Agda}) 对每个数码 `# n`{.Agda}，不存在从 `ω`{.Agda} 的呈现到 `# n`{.Agda} 的呈现之平方的单射函数。这个陈述是关于类型之间的函数的，而不是关于内部关系 `InjL`{.Agda} 的。
<!--ja-->
**補題** (`no-inj-finite-ω`{.Agda}) 各数項 `# n`{.Agda} について、`ω`{.Agda} の提示から `# n`{.Agda} の提示の平方への単射な関数は存在しない。主張は型の間の関数についてのものであり、内部の関係 `InjL`{.Agda} についてのものではない。
<!--/-->

```agda
no-inj-finite-ω : (n : ℕ) → (f : ⟪ ω ⟫ → ⟪ # n ⟫ × ⟪ # n ⟫)
                → ((x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y) → ⊥₀
```

<!--en-->
**Proof** The abstract chase takes three kinds of data. First, for each numeral the presentation `⟪ # n ⟫`{.Agda} and the standard finite set are related by `fromFin`{.Agda}, `fromFin-inj`{.Agda} and `fromFin-onto`{.Agda}. Second, the fixed type is `⟪ ω ⟫`{.Agda}, with the injections `numeral-into-ω`{.Agda} of every `⟪ # m ⟫`{.Agda} into it. Third, there is the assumed injection into `⟪ # n ⟫ × ⟪ # n ⟫`{.Agda}. Restricting the assumed injection to the copy of the finite set with `suc (n · n)` points, and choosing preimages for finitely many points, gives an injection from `suc (n · n)` points into `n · n` points, which the pigeonhole principle forbids.
<!--zh-->
**证明** 抽象的追逐取三类数据。第一，对每个数码，呈现 `⟪ # n ⟫`{.Agda} 与标准有限集由 `fromFin`{.Agda}、`fromFin-inj`{.Agda} 和 `fromFin-onto`{.Agda} 相联系。第二，固定类型是 `⟪ ω ⟫`{.Agda}，每个 `⟪ # m ⟫`{.Agda} 通过 `numeral-into-ω`{.Agda} 单射到其中。第三，是被假设的、进入 `⟪ # n ⟫ × ⟪ # n ⟫`{.Agda} 的单射。把假设的单射限制到有 `suc (n · n)` 个点的有限集的那一份拷贝上，并为有限多个点选取原像，就得到从 `suc (n · n)` 个点到 `n · n` 个点的单射，而鸽笼原理禁止这样的单射。
<!--ja-->
**証明** 抽象的な追跡は三種類のデータを取る。第一に、各数項について、提示 `⟪ # n ⟫`{.Agda} と標準の有限集合が `fromFin`{.Agda}、`fromFin-inj`{.Agda}、`fromFin-onto`{.Agda} で結ばれる。第二に、固定された型は `⟪ ω ⟫`{.Agda} であり、各 `⟪ # m ⟫`{.Agda} は `numeral-into-ω`{.Agda} でそこへ単射に入る。第三に、`⟪ # n ⟫ × ⟪ # n ⟫`{.Agda} への仮定された単射がある。仮定された単射を `suc (n · n)` 個の点をもつ有限集合の複製に制限し、有限個の点について原像を選ぶと、`suc (n · n)` 個の点から `n · n` 個の点への単射が得られ、鳩の巣原理がそれを禁じる。
<!--/-->

```agda
no-inj-finite-ω n f finj =
  AbstractChase.NoInj.no-inj
    (λ n → ⟪ # n ⟫) fromFin fromFin-inj fromFin-onto
    (⟪ ω ⟫) numeral-into-ω numeral-into-ω-inj
    n f finj
```

<!--en-->
**Lemma** (`finite-excl-ω`{.Agda}) The exclusion extends to an arbitrary finite ordinal. Let `β`{.Agda} be a member of `ω`{.Agda}, which is a finite ordinal, and let `f`{.Agda} be an injective function from the presentation of `ω`{.Agda} to the square of the presentation of `β`{.Agda}. The claim is a contradiction.
<!--zh-->
**引理** (`finite-excl-ω`{.Agda}) 排除结论推广到任意有限序数。设 `β`{.Agda} 是 `ω`{.Agda} 的成员，即一个有限序数，`f`{.Agda} 是从 `ω`{.Agda} 的呈现到 `β`{.Agda} 的呈现之平方的单射函数。要证的是矛盾。
<!--ja-->
**補題** (`finite-excl-ω`{.Agda}) 排除は任意の有限順序数に拡張される。`β`{.Agda} を `ω`{.Agda} の要素、すなわち有限順序数とし、`f`{.Agda} を `ω`{.Agda} の提示から `β`{.Agda} の提示の平方への単射な関数とする。主張は矛盾である。
<!--/-->

```agda
finite-excl-ω : (β : V♯) → β ∈ᵗ ω
              → (f : ⟪ ω ⟫ → ⟪ β ⟫ × ⟪ β ⟫)
              → ((x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y) → ⊥₀
```

<!--en-->
**Proof** The membership of `β`{.Agda} in `ω`{.Agda} yields a numeral with which `β`{.Agda} is identified, in the weak sense of a sheaf existential. It is enough to refute the numeral case, because the empty type is a null proposition, so the existential can be eliminated into it.
<!--zh-->
**证明** `β`{.Agda} 属于 `ω`{.Agda}，给出一个与 `β`{.Agda} 等同的数码，是层化存在量化意义下的。只需驳斥数码的情形，因为空类型是零化命题，所以可以把存在量化消去到其中。
<!--ja-->
**証明** `β`{.Agda} が `ω`{.Agda} に属することは、`β`{.Agda} と同一視される数項を、層化存在量化の弱い意味で与える。数項の場合を反駁すれば足りる。空型は零化命題なので、存在量化をその中へ除去できるからである。
<!--/-->

```agda
finite-excl-ω β β∈ω f finj =
  rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ t → lift (go t)) (ω-mem→numeral β β∈ω) .lower
  where
```

<!--en-->
The numeral case `go`{.Agda} receives a number `n`{.Agda} and an identification `p : β ≡ # n`{.Agda}. It applies the exclusion for numerals, `no-inj-finite-ω`{.Agda}, to a transported function `f'`{.Agda} together with a proof `finj'`{.Agda} of its injectivity, both defined locally below.
<!--zh-->
数码的情形 `go`{.Agda} 接收自然数 `n`{.Agda} 和等同 `p : β ≡ # n`{.Agda}。它把数码的排除结论 `no-inj-finite-ω`{.Agda} 应用于一个传输得到的函数 `f'`{.Agda} 和它的单射性证明 `finj'`{.Agda}，二者都在下面局部定义。
<!--ja-->
数項の場合 `go`{.Agda} は、自然数 `n`{.Agda} と同一視 `p : β ≡ # n`{.Agda} を受け取る。数項についての排除 `no-inj-finite-ω`{.Agda} を、輸送された関数 `f'`{.Agda} とその単射性の証明 `finj'`{.Agda} に適用する。どちらも以下で局所的に定義される。
<!--/-->

```agda
  go : Σ[ n ∶ ℕ ] (β ≡ # n) → ⊥₀
  go (n , p) = no-inj-finite-ω n f' finj'
    where
```

<!--en-->
The identification `p`{.Agda} is a path between sets. Squaring the presentations along `p`{.Agda} gives an equivalence between the square of the presentation of `β`{.Agda} and that of `# n`{.Agda}.

**Construction** (`e`{.Agda} `f'`{.Agda})

- `e`{.Agda} is the equivalence obtained by `pathToEquiv`{.Agda} from the squared path.
- `f'`{.Agda} is the assumed function composed with `e`{.Agda}, which lands in the square of the presentation of `# n`{.Agda}.
<!--zh-->
同一 `p`{.Agda} 是集合之间的路径。沿 `p`{.Agda} 对呈现取平方，得到 `β`{.Agda} 的呈现之平方与 `# n`{.Agda} 的呈现之平方之间的类型等价。

**构造** (`e`{.Agda} `f'`{.Agda})

- `e`{.Agda} 是由 `pathToEquiv`{.Agda} 从取平方后的路径得到的类型等价。
- `f'`{.Agda} 是假设的函数与 `e`{.Agda} 的复合，它落在 `# n`{.Agda} 的呈现之平方中。
<!--ja-->
同一視 `p`{.Agda} は集合の間のパスである。`p`{.Agda} に沿って提示の平方をとると、`β`{.Agda} の提示の平方と `# n`{.Agda} の提示の平方の間の型同値が得られる。

**構成** (`e`{.Agda} `f'`{.Agda})

- `e`{.Agda} は、平方をとったパスから `pathToEquiv`{.Agda} によって得られる型同値である。
- `f'`{.Agda} は、仮定された関数と `e`{.Agda} の合成であり、`# n`{.Agda} の提示の平方に値をとる。
<!--/-->

```agda
    e : ⟪ β ⟫ × ⟪ β ⟫ ≃ ⟪ # n ⟫ × ⟪ # n ⟫
    e = pathToEquiv (cong (λ w → ⟪ w ⟫ × ⟪ w ⟫) p)
    f' : ⟪ ω ⟫ → ⟪ # n ⟫ × ⟪ # n ⟫
    f' x = equivFun e (f x)
```

<!--en-->
**Proof** The composite `f'`{.Agda} is injective, by the round-trip law of `e`{.Agda}. If `f'`{.Agda} identified two inputs, then `f`{.Agda} would, after applying the inverse of `e`{.Agda}, and `retEq`{.Agda} brings both images back to `f x`{.Agda} and `f y`{.Agda}. The chase of the numeral case then applies to `f'`{.Agda}.
<!--zh-->
**证明** 复合 `f'`{.Agda} 是单射，这由 `e`{.Agda} 的往返律给出。若 `f'`{.Agda} 把两个输入等同，则对它施以 `e`{.Agda} 的逆之后 `f`{.Agda} 也把它们等同，而 `retEq`{.Agda} 把两个像带回 `f x`{.Agda} 与 `f y`{.Agda}。然后数码情形的追逐就适用于 `f'`{.Agda}。
<!--ja-->
**証明** 合成 `f'`{.Agda} は、`e`{.Agda} の往復則によって単射である。`f'`{.Agda} が二つの入力を同一視するなら、`e`{.Agda} の逆を適用して `f`{.Agda} もそれらを同一視し、`retEq`{.Agda} が二つの像を `f x`{.Agda} と `f y`{.Agda} に戻す。そのうえで数項の場合の追跡が `f'`{.Agda} に適用できる。
<!--/-->

```agda
    finj' : (x y : ⟪ ω ⟫) → f' x ≡ f' y → x ≡ y
    finj' x y e' = finj x y (sym (retEq e (f x)) ∙ cong (invEq e) e' ∙ retEq e (f y))
```

<!--en-->
## Relations as bounded pair graphs

A relation between two sets of `L` is a set of coded ordered pairs. The bound enumerates its candidate pairs before any formula appears: the index type is the product of one index of the presentation of the domain and one index of the presentation of the codomain. The module below fixes the domain `D`{.Agda} and the codomain `C`{.Agda}.
<!--zh-->
## 作为有界有序对图的关系

`L` 的两个集合之间的关系，是编码有序对的集合。在任何公式出现之前，界先枚举了它的候选有序对：指标类型是定义域的呈现的一个指标与余域的呈现的一个指标之积。下面的模块固定定义域 `D`{.Agda} 与余域 `C`{.Agda}。
<!--ja-->
## 有界な対のグラフとしての関係

`L` の二つの集合の間の関係は、符号化された順序対の集合である。上界は、論理式が現れる前に候補の対を数え上げる。添字の型は、定義域の提示の添字一つと余域の提示の添字一つの積である。次のモジュールは、定義域 `D`{.Agda} と余域 `C`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PairBound (D C : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Ix`{.Agda}) The index type of the candidate pairs is the product of the two presentations. It is a type at level `ℓ`{.Agda}, as `smallDom`{.Agda} requires.
<!--zh-->
**定义** (`Ix`{.Agda}) 候选有序对的指标类型是两个呈现之积。它是等级 `ℓ`{.Agda} 的类型，正如 `smallDom`{.Agda} 所要求的。
<!--ja-->
**定義** (`Ix`{.Agda}) 候補の対の添字の型は、二つの提示の積である。それはレベル `ℓ`{.Agda} の型であり、`smallDom`{.Agda} が要求するとおりである。
<!--/-->

```agda
  Ix : Type ℓ
  Ix = ⟪ D .fst ⟫ × ⟪ C .fst ⟫
```

<!--en-->
**Construction** (`toD`{.Agda}) Each index of the presentation of `D`{.Agda} is realized as an element of the carrier: the presented set, which is constructible because it is a member of the constructible set `D`{.Agda}. The certificate is `isL-trans`{.Agda}, applied to the explicit membership.
<!--zh-->
**构造** (`toD`{.Agda}) `D`{.Agda} 的呈现的每个指标都被实现为载体的元素：所呈现的集合，它是可构造的，因为它是可构造集合 `D`{.Agda} 的成员。证书由 `isL-trans`{.Agda} 作用于明确的成员关系给出。
<!--ja-->
**構成** (`toD`{.Agda}) `D`{.Agda} の提示の各添字は、台の要素として実現される。それは提示される集合であり、構成可能集合 `D`{.Agda} の要素なので構成可能である。証明書は、明示的な帰属に `isL-trans`{.Agda} を適用して得られる。
<!--/-->

```agda
  private
    toD : ⟪ D .fst ⟫ → S
    toD m = ⟪ D .fst ⟫↪ m , isL-trans {x = D .fst} {y = ⟪ D .fst ⟫↪ m} (member (D .fst) m) (D .snd)
```

<!--en-->
**Construction** (`toC`{.Agda}) The same realization applies to the presentation of `C`{.Agda}. This gives one element of the carrier for each index, on each side.
<!--zh-->
**构造** (`toC`{.Agda}) 对 `C`{.Agda} 的呈现作同样的实现。这样，每一侧的每个指标都对应载体的一个元素。
<!--ja-->
**構成** (`toC`{.Agda}) `C`{.Agda} の提示にも同じ実現を行う。これで、各側の各添字に台の要素が一つずつ対応する。
<!--/-->

```agda
    toC : ⟪ C .fst ⟫ → S
    toC k = ⟪ C .fst ⟫↪ k , isL-trans {x = C .fst} {y = ⟪ C .fst ⟫↪ k} (member (C .fst) k) (C .snd)
```

<!--en-->
**Construction** (`pw`{.Agda}) The family sends each pair of indices to the coded ordered pair of the two realized elements, by the pairing `prʟ`{.Agda} of the model.
<!--zh-->
**构造** (`pw`{.Agda}) 这个族把每对指标送到两个被实现元素的编码有序对，用的是模型的配对 `prʟ`{.Agda}。
<!--ja-->
**構成** (`pw`{.Agda}) この族は、各添字の対を、二つの実現された要素の符号化された順序対へ、モデルの対 `prʟ`{.Agda} によって送る。
<!--/-->

```agda
    pw : Ix → S
    pw (m , k) = prʟ (toD m) (toC k)
```

<!--en-->
The shared device is applied once to this family. The result is one constructible set that contains every coded pair that can arise from `D`{.Agda} and `C`{.Agda}.
<!--zh-->
共用装置对这个族应用一次，得到一个可构造集合，它含有能由 `D`{.Agda} 与 `C`{.Agda} 产生的每个编码有序对。
<!--ja-->
共通の仕組みをこの族に一度適用する。結果は、`D`{.Agda} と `C`{.Agda} から生じうるすべての符号化された順序対を含む一つの構成可能集合である。
<!--/-->

```agda
    module SB = StageBound Ix pw
```

<!--en-->
The bound is read off the device and from here on used only through membership. Nothing below needs its construction.
<!--zh-->
界直接从这个装置读出，此后只通过成员关系使用，下面的任何内容都不需要它的构造。
<!--ja-->
上界はこの仕組みから読み取り、以後は帰属を通してだけ使う。以下のどの部分も、その構成を必要としない。
<!--/-->

```agda
  bnd : S
  bnd = SB.bnd
```

<!--en-->
**Lemma** (`below`{.Agda}) For arbitrary elements `x`{.Agda} of `D`{.Agda} and `z`{.Agda} of `C`{.Agda}, not necessarily given by indices, the coded pair of `x`{.Agda} and `z`{.Agda} still lies in the bound. This is the form in which every later construction touches the bound.
<!--zh-->
**引理** (`below`{.Agda}) 对 `D`{.Agda} 的任意元素 `x`{.Agda} 和 `C`{.Agda} 的任意元素 `z`{.Agda}，它们不必由指标给出，`x`{.Agda} 与 `z`{.Agda} 的编码有序对仍属于界。之后的每个构造都以这种形式接触界。
<!--ja-->
**補題** (`below`{.Agda}) `D`{.Agda} の任意の要素 `x`{.Agda} と `C`{.Agda} の任意の要素 `z`{.Agda} について、それらが添字で与えられていなくても、`x`{.Agda} と `z`{.Agda} の符号化された順序対は上界に属する。後の構成はすべてこの形で上界に触れる。
<!--/-->

```agda
  below : (x z : S) → x .fst ∈ᵗ D .fst → z .fst ∈ᵗ C .fst → pr (x .fst) (z .fst) ∈ᵗ bnd .fst
```

<!--en-->
**Proof** The index of the bound's family is built from the fibres of the two elements, and the coded pair of the realized elements equals the coded pair of `x`{.Agda} and `z`{.Agda}, so membership transports along that equation. We take the fibres first.
<!--zh-->
**证明** 界的族的指标由两个元素的纤维构成，两个被实现元素的编码有序对等于 `x`{.Agda} 与 `z`{.Agda} 的编码有序对，所以成员关系沿这个等式传输。我们先取纤维。
<!--ja-->
**証明** 上界の族の添字は二つの要素のファイバーから作られ、実現された二つの要素の符号化された順序対は `x`{.Agda} と `z`{.Agda} の符号化された順序対に等しいので、帰属はその等式に沿って輸送される。まずファイバーをとる。
<!--/-->

```agda
  below x z mx mz = subst (_∈ᵗ bnd .fst) pa (SB.below i)
    where
```

<!--en-->
Since `D`{.Agda} is presented, the element `x`{.Agda} has a fibre: an index whose presented set is identified with `x`{.Agda}.
<!--zh-->
由于 `D`{.Agda} 有呈现，元素 `x`{.Agda} 有一条纤维：一个所呈现的集合与 `x`{.Agda} 相等的指标。
<!--ja-->
`D`{.Agda} は提示をもつので、要素 `x`{.Agda} にはファイバー、すなわち提示される集合が `x`{.Agda} と同一視される添字がある。
<!--/-->

```agda
    fD : Σ[ m ∶ ⟪ D .fst ⟫ ] (⟪ D .fst ⟫↪ m ≡ x .fst)
    fD = ∈-asFiber mx
```

<!--en-->
The element `z`{.Agda} has a fibre in the presentation of `C`{.Agda} in the same way. The two fibres are taken independently.
<!--zh-->
元素 `z`{.Agda} 在 `C`{.Agda} 的呈现中同样有一条纤维，两条纤维独立地取。
<!--ja-->
要素 `z`{.Agda} も、`C`{.Agda} の提示に同じようにファイバーをもつ。二つのファイバーは独立にとる。
<!--/-->

```agda
    fC : Σ[ k ∶ ⟪ C .fst ⟫ ] (⟪ C .fst ⟫↪ k ≡ z .fst)
    fC = ∈-asFiber mz
```

<!--en-->
The two indices form one index of the product.
<!--zh-->
这两个指标构成积中的一个指标。
<!--ja-->
二つの添字は、積の一つの添字をなす。
<!--/-->

```agda
    i : Ix
    i = fD .fst , fC .fst
```

<!--en-->
The family's value at this index is the coded pair of the realized elements. By the computation of the pairing and the two fibre equations, it equals the coded pair of `x`{.Agda} and `z`{.Agda}. Transporting membership along this equation finishes the proof.
<!--zh-->
族在这个指标处的值是两个被实现元素的编码有序对。由配对的计算和两条纤维等式，它等于 `x`{.Agda} 与 `z`{.Agda} 的编码有序对。沿这个等式传输成员关系，证明即告完成。
<!--ja-->
この添字での族の値は、実現された二つの要素の符号化された順序対である。対の計算と二つのファイバーの等式により、それは `x`{.Agda} と `z`{.Agda} の符号化された順序対に等しい。この等式に沿って帰属を輸送すれば証明が終わる。
<!--/-->

```agda
    pa : (pw i) .fst ≡ pr (x .fst) (z .fst)
    pa = prʟ-fst (toD (fD .fst)) (toC (fC .fst)) ∙ cong₂ pr (fD .snd) (fC .snd)
```

</div>
</details>

<!--en-->
A relation is carved from the bound given three pieces of data: a formula `φ`{.Agda} with three variables, a predicate `P`{.Agda} on pairs of elements, and the adequacy of `φ`{.Agda} for `P`{.Agda} in both directions, `read`{.Agda} and `fill`{.Agda}. The reading order of the formula is value, input, pair: at the environment `y ∷ x ∷ e ∷ []`{.Agda}, the formula is read as `P x y`{.Agda}. The predicate takes its values in the null propositions `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}.
<!--zh-->
关系是从界中雕出的，给定三项数据：一条含三个变元的公式 `φ`{.Agda}，一个作用于元素对的谓词 `P`{.Agda}，以及 `φ`{.Agda} 对 `P`{.Agda} 的双向充分性 `read`{.Agda} 与 `fill`{.Agda}。公式的读取次序是值、输入、序对：在环境 `y ∷ x ∷ e ∷ []`{.Agda} 中，公式读作 `P x y`{.Agda}。谓词的取值在零化命题 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 中。
<!--ja-->
関係は上界から、三つのデータを与えて切り出される。三つの変数をもつ論理式 `φ`{.Agda}、要素の対についての述語 `P`{.Agda}、そして `φ`{.Agda} の `P`{.Agda} に対する両方向の妥当性 `read`{.Agda} と `fill`{.Agda} である。論理式の読み順は値、入力、対であり、環境 `y ∷ x ∷ e ∷ []`{.Agda} では論理式は `P x y`{.Agda} と読まれる。述語は零化命題 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} に値をとる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Relation (D C : S) (φ : Formula S 3) (P : S → S → hProp♯ ℓ (ℓ-suc ℓ))
                (read : (x y e : S) → ⟨ (y ∷ x ∷ e ∷ []) ⊨ φ ⟩♯ → ⟨ P x y ⟩♯)
                (fill : (x y e : S) → ⟨ P x y ⟩♯ → ⟨ (y ∷ x ∷ e ∷ []) ⊨ φ ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`fo`{.Agda}) The carving formula quantifies two slots existentially. Besides the given formula `φ`{.Agda}, it asserts in the object language that the free slot codes the ordered pair of the first two, by the pair atom `prAtL`{.Agda}. The definition is opaque, so the formula is known only through the readings proved below.
<!--zh-->
**构造** (`fo`{.Agda}) 雕刻公式对两个位置作存在量化。除了给定的公式 `φ`{.Agda}，它还在对象语言中用序对原子 `prAtL`{.Agda} 断言：自由位置编码前两个位置的有序对。该定义是 opaque 的，所以这条公式只通过下面证明的读法被了解。
<!--ja-->
**構成** (`fo`{.Agda}) 切り出しの論理式は、二つの位置を存在量化する。与えられた論理式 `φ`{.Agda} のほかに、自由な位置が最初の二つの位置の順序対を符号化していることを、対原子 `prAtL`{.Agda} により対象言語で主張する。この定義は opaque なので、論理式は以下で証明される読みを通してだけ知られる。
<!--/-->

```agda
  opaque
    fo : Formula S 1
    fo = ∃̇ (∃̇ (prAtL (suc (suc zero)) (suc zero) zero ∧̇ φ))
```

<!--en-->
**Construction** (`rel`{.Agda}) Separation at the shared bound, applied to the one-variable formula `fo`{.Agda}, returns the relation as an element of `L`. This uses `hasSeparationL`{.Agda}, separation for a formula of arbitrary complexity, and so the description principle.
<!--zh-->
**构造** (`rel`{.Agda}) 在共用的界上，对单变元公式 `fo`{.Agda} 作分离，把关系作为 `L` 的元素返回。这里用到 `hasSeparationL`{.Agda}，即对任意复杂度公式的分离，因而用到描述原理。
<!--ja-->
**構成** (`rel`{.Agda}) 共通の上界で一変数の論理式 `fo`{.Agda} による分出を行うと、関係が `L` の要素として得られる。ここでは任意の複雑さの論理式に対する分出 `hasSeparationL`{.Agda} を使い、したがって記述原理を使う。
<!--/-->

```agda
    rel : S
    rel = hasSeparationL (PairBound.bnd D C) fo .fst .fst
```

<!--en-->
**Lemma** (`out`{.Agda}) A member of the relation is, in the sense of a sheaf existential, the coded pair of some `x`{.Agda} and `y`{.Agda} with `P x y`{.Agda}.
<!--zh-->
**引理** (`out`{.Agda}) 关系的成员，在层化存在量化的意义下，是某个满足 `P x y`{.Agda} 的 `x`{.Agda} 与 `y`{.Agda} 的编码有序对。
<!--ja-->
**補題** (`out`{.Agda}) 関係の要素は、層化存在量化の意味で、`P x y`{.Agda} をみたすある `x`{.Agda} と `y`{.Agda} の符号化された順序対である。
<!--/-->

```agda
    out : (e : S) → e .fst ∈ᵗ rel .fst
        → ∥ Σ[ x ∶ S ] Σ[ y ∶ S ] ((e .fst ≡ pr (x .fst) (y .fst)) × ⟨ P x y ⟩♯) ∥♯[ ℓ ]
```

<!--en-->
**Proof** A member `e`{.Agda} of the relation satisfies the carving formula by the separation specification. Satisfaction of each existential quantifier is a sheaf existential, and the conclusion is a null proposition, so `rec♯`{.Agda} unwraps them. We eliminate into the null proposition `∥ ... ∥♯ₚ[ ℓ ]`{.Agda}, whose nullity is `null∥∥♯`{.Agda}.
<!--zh-->
**证明** 关系的成员 `e`{.Agda} 由分离的规格满足雕刻公式。每个存在量词的满足关系是层化存在量化，而结论是零化命题，所以 `rec♯`{.Agda} 可以把它们拆开。我们消去到零化命题 `∥ ... ∥♯ₚ[ ℓ ]`{.Agda} 中，其零化性是 `null∥∥♯`{.Agda}。
<!--ja-->
**証明** 関係の要素 `e`{.Agda} は、分出の仕様により切り出しの論理式を満たす。各存在量化子の充足は層化存在量化であり、結論は零化命題なので、`rec♯`{.Agda} がそれらを開く。零化命題 `∥ ... ∥♯ₚ[ ℓ ]`{.Agda} へ除去し、その零化性は `null∥∥♯`{.Agda} である。
<!--/-->

```agda
    out e h = rec♯ ∥ Σ[ x ∶ S ] Σ[ y ∶ S ] ((e .fst ≡ pr (x .fst) (y .fst)) × ⟨ P x y ⟩♯) ∥♯ₚ[ ℓ ]
      (null∥∥♯ _)
```

<!--en-->
For the witnesses `x`{.Agda} and `y`{.Agda} that the two existentials unwrap to, the pair atom is restored to the coding operation's own form by `prAtL-adequate`{.Agda}, and `read`{.Agda} converts the formula part into `P x y`{.Agda}.
<!--zh-->
对两个存在量词拆开所得的见证 `x`{.Agda} 与 `y`{.Agda}，序对原子由 `prAtL-adequate`{.Agda} 还原为编码运算自己的形式，而 `read`{.Agda} 把公式部分转化为 `P x y`{.Agda}。
<!--ja-->
二つの存在量化子を開いて得られる証人 `x`{.Agda} と `y`{.Agda} について、対原子は `prAtL-adequate`{.Agda} によって符号化の演算自身の形に戻され、`read`{.Agda} が論理式の部分を `P x y`{.Agda} に変える。
<!--/-->

```agda
      (λ tx → map♯ (λ ty → tx .fst , ty .fst
         , subst ⟨_⟩♯ (prAtL-adequate (suc (suc zero)) (suc zero) zero (ty .fst ∷ tx .fst ∷ e ∷ []))
                 (ty .snd .fst)
         , read (tx .fst) (ty .fst) e (ty .snd .snd)) (tx .snd))
```

<!--en-->
The membership of `e`{.Agda} in the relation is turned into satisfaction of the carving formula by the separation specification, whose second component is the formula part.
<!--zh-->
`e`{.Agda} 属于关系，由分离的规格变成雕刻公式的满足关系，规格的第二分量就是公式部分。
<!--ja-->
`e`{.Agda} が関係に属することは、分出の仕様により、切り出しの論理式の充足に変わる。仕様の第二成分が論理式の部分である。
<!--/-->

```agda
      (subst ⟨_⟩♯ (hasSeparationL (PairBound.bnd D C) fo .fst .snd e) h .snd)
```

<!--en-->
**Lemma** (`into`{.Agda}) Conversely, if `x`{.Agda} belongs to `D`{.Agda}, `y`{.Agda} belongs to `C`{.Agda} and `P x y`{.Agda} holds, then the coded pair of `x`{.Agda} and `y`{.Agda} belongs to the relation.
<!--zh-->
**引理** (`into`{.Agda}) 反过来，若 `x`{.Agda} 属于 `D`{.Agda}，`y`{.Agda} 属于 `C`{.Agda}，且 `P x y`{.Agda} 成立，则 `x`{.Agda} 与 `y`{.Agda} 的编码有序对属于关系。
<!--ja-->
**補題** (`into`{.Agda}) 逆に、`x`{.Agda} が `D`{.Agda} に、`y`{.Agda} が `C`{.Agda} に属し、`P x y`{.Agda} が成り立つなら、`x`{.Agda} と `y`{.Agda} の符号化された順序対は関係に属する。
<!--/-->

```agda
    into : (x y : S) → x .fst ∈ᵗ D .fst → y .fst ∈ᵗ C .fst → ⟨ P x y ⟩♯
         → pr (x .fst) (y .fst) ∈ᵗ rel .fst
```

<!--en-->
**Proof** The membership is built by the separation specification, from membership in the bound and satisfaction of the carving formula. Transport along the computation `prʟ-fst`{.Agda} of the pairing restates a membership of a constructible set as a membership of the ambient pair.
<!--zh-->
**证明** 成员关系由分离的规格建立，材料是属于界和雕刻公式的满足关系。沿配对的计算 `prʟ-fst`{.Agda} 传输，把可构造集合的成员关系重述为外围有序对的成员关系。
<!--ja-->
**証明** 帰属は分出の仕様により、上界への帰属と切り出しの論理式の充足から建てられる。対の計算 `prʟ-fst`{.Agda} に沿った輸送が、構成可能集合の帰属を、外側の順序対の帰属として言い直す。
<!--/-->

```agda
    into x y mx my h = subst (_∈ᵗ rel .fst) (prʟ-fst x y)
      (subst ⟨_⟩♯ (sym (hasSeparationL (PairBound.bnd D C) fo .fst .snd (prʟ x y)))
```

<!--en-->
The first component is membership in the bound, by `PairBound.below`{.Agda}, transported along the same computation.
<!--zh-->
第一个分量是属于界，由 `PairBound.below`{.Agda} 给出，并沿同一个计算传输。
<!--ja-->
第一成分は上界への帰属であり、`PairBound.below`{.Agda} が与え、同じ計算に沿って輸送される。
<!--/-->

```agda
        ( subst (_∈ᵗ (PairBound.bnd D C) .fst) (sym (prʟ-fst x y)) (PairBound.below D C x y mx my)
```

<!--en-->
The second component is the carving formula. Its two existentials are witnessed by `x`{.Agda} and `y`{.Agda}. The pair atom holds by the computation of the pairing, restored by `prAtL-adequate`{.Agda}, and the given formula holds because `fill`{.Agda} supplies it from `P x y`{.Agda}.
<!--zh-->
第二个分量是雕刻公式。它的两个存在量词由 `x`{.Agda} 与 `y`{.Agda} 见证。序对原子由配对的计算成立，并由 `prAtL-adequate`{.Agda} 还原，给定的公式成立是因为 `fill`{.Agda} 从 `P x y`{.Agda} 提供了它。
<!--ja-->
第二成分は切り出しの論理式である。その二つの存在量化子は `x`{.Agda} と `y`{.Agda} が証人となる。対原子は対の計算により成り立ち、`prAtL-adequate`{.Agda} で戻され、与えられた論理式は `fill`{.Agda} が `P x y`{.Agda} から供給するので成り立つ。
<!--/-->

```agda
        , ∣ x , ∣ y
          , subst ⟨_⟩♯ (sym (prAtL-adequate (suc (suc zero)) (suc zero) zero (y ∷ x ∷ prʟ x y ∷ [])))
              (prʟ-fst x y)
          , fill x y (prʟ x y) h ∣♯ ∣♯ ))
```

<!--en-->
**Lemma** (`pair-out`{.Agda}) For the genuine coded pair of `x`{.Agda} and `y`{.Agda}, the reading of `out`{.Agda} sharpens to an untruncated conclusion: the coded pair of `x`{.Agda} and `y`{.Agda} belongs to the relation only if `P x y`{.Agda} holds.
<!--zh-->
**引理** (`pair-out`{.Agda}) 对 `x`{.Agda} 与 `y`{.Agda} 的真正的编码有序对，`out`{.Agda} 的读法加强为不带层化存在量化的结论：`x`{.Agda} 与 `y`{.Agda} 的编码有序对属于关系，仅当 `P x y`{.Agda} 成立。
<!--ja-->
**補題** (`pair-out`{.Agda}) `x`{.Agda} と `y`{.Agda} の本物の符号化された順序対については、`out`{.Agda} の読みは、層化存在量化を含まない結論へ強まる。`x`{.Agda} と `y`{.Agda} の符号化された順序対が関係に属するのは、`P x y`{.Agda} が成り立つときに限る。
<!--/-->

```agda
  pair-out : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ rel .fst → ⟨ P x y ⟩♯
```

<!--en-->
**Proof** The truth value `P x y`{.Agda} is a null proposition, so `rec♯`{.Agda} eliminates the sheaf existential from `out`{.Agda} into it directly.
<!--zh-->
**证明** 真值 `P x y`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 可以把 `out`{.Agda} 给出的层化存在量化直接消去到其中。
<!--ja-->
**証明** 真理値 `P x y`{.Agda} は零化命題なので、`rec♯`{.Agda} は `out`{.Agda} が与える層化存在量化を、その中へ直接除去する。
<!--/-->

```agda
  pair-out x y h = rec♯ (P x y .fst) (P x y .snd)
```

<!--en-->
Its witness presents the member as the coded pair of some `x'`{.Agda} and `y'`{.Agda}. Injectivity of the coding, `pr-inj`{.Agda}, identifies the underlying sets of `x'`{.Agda} with those of `x`{.Agda}, and of `y'`{.Agda} with those of `y`{.Agda}. Constructibility is a proposition, so these underlying equations lift to equations of carrier elements by `Σ≡Prop`{.Agda}, and `P`{.Agda} is transported to `P x y`{.Agda}.
<!--zh-->
它的见证把该成员呈现为某个 `x'`{.Agda} 与 `y'`{.Agda} 的编码有序对。编码的单射性 `pr-inj`{.Agda} 使 `x'`{.Agda} 与 `x`{.Agda} 的[底层]{.gloss}集合相等，`y'`{.Agda} 与 `y`{.Agda} 的[底层]{.gloss}集合相等。可构造性是命题，所以这些[底层]{.gloss}等式经 `Σ≡Prop`{.Agda} 提升为载体元素的等式，再把 `P`{.Agda} 传输为 `P x y`{.Agda}。
<!--ja-->
その証人は、要素をある `x'`{.Agda} と `y'`{.Agda} の符号化された順序対として提示する。符号化の単射性 `pr-inj`{.Agda} が、`x'`{.Agda} と `x`{.Agda}、`y'`{.Agda} と `y`{.Agda} の基礎となる集合を等しくする。構成可能性は命題なので、これらの基礎となる集合の等式は `Σ≡Prop`{.Agda} によって台の要素の等式へ持ち上がり、`P`{.Agda} が `P x y`{.Agda} へ輸送される。
<!--/-->

```agda
    (λ t → subst2 (λ a b → ⟨ P a b ⟩♯)
        (Σ≡Prop (λ v → (isL v) .snd) (sym (pr-inj (sym (prʟ-fst x y) ∙ t .snd .snd .fst) .fst)))
        (Σ≡Prop (λ v → (isL v) .snd) (sym (pr-inj (sym (prʟ-fst x y) ∙ t .snd .snd .fst) .snd)))
        (t .snd .snd .snd))
```

<!--en-->
The scrutinee is `out`{.Agda} at the constructible pair `prʟ x y`{.Agda}, whose underlying set is the ambient coded pair.
<!--zh-->
被检视的对象是 `out`{.Agda} 在可构造有序对 `prʟ x y`{.Agda} 处的实例，其[底层]{.gloss}集合就是外围的编码有序对。
<!--ja-->
検査される項は、構成可能な対 `prʟ x y`{.Agda} における `out`{.Agda} であり、その基礎となる集合は外側の符号化された順序対である。
<!--/-->

```agda
    (out (prʟ x y) (subst (_∈ᵗ rel .fst) (sym (prʟ-fst x y)) h))
```

</div>
</details>

<!--en-->
## Composing coded injections

Two coded injections compose when the codomain of the first is the domain of the second. The composite is again a graph, and its verification never reruns replacement: both input graphs already exist as sets, and the composite is a relation separated inside the shared bound. The module below receives a domain `D`{.Agda}, a middle set `E`{.Agda} and a codomain `C`{.Agda}, a graph `F`{.Agda} from `D`{.Agda} to `E`{.Agda}, and a graph `H`{.Agda} from `E`{.Agda} to `C`{.Agda}. Each graph arrives with its three formula conditions, single-valuedness, exact domain and injectivity, and with its range clause, which is stated outside the model: every pair of `F`{.Agda} has its value in `E`{.Agda}, and every pair of `H`{.Agda} has its value in `C`{.Agda}.
<!--zh-->
## 复合编码单射

当第一个单射的余域就是第二个单射的定义域时，两个编码单射可以复合。复合仍是一张图，对它的验证从不重新运行替换：两张输入图已经作为集合存在，复合是在共用的界之内分离出的关系。下面的模块接收定义域 `D`{.Agda}、中间集合 `E`{.Agda}、余域 `C`{.Agda}，一张从 `D`{.Agda} 到 `E`{.Agda} 的图 `F`{.Agda}，以及一张从 `E`{.Agda} 到 `C`{.Agda} 的图 `H`{.Agda}。每张图都带着它的三个公式条件，即单值性、定义域恰当和单射性，以及它在模型之外陈述的值域条款：`F`{.Agda} 的每个有序对的取值都在 `E`{.Agda} 中，`H`{.Agda} 的每个有序对的取值都在 `C`{.Agda} 中。
<!--ja-->
## 符号化された単射の合成

最初の単射の余域が二番目の単射の定義域であるとき、二つの符号化された単射は合成できる。合成はやはりグラフであり、その検証は置換を再び走らせない。二つの入力グラフはすでに集合として存在し、合成は共通の上界の内部で分出された関係だからである。次のモジュールは、定義域 `D`{.Agda}、中間の集合 `E`{.Agda}、余域 `C`{.Agda}、`D`{.Agda} から `E`{.Agda} へのグラフ `F`{.Agda}、`E`{.Agda} から `C`{.Agda} へのグラフ `H`{.Agda} を受け取る。各グラフは、一価性、定義域が正確であること、単射性という三つの論理式の条件と、モデルの外側で述べられる値域の条項を伴う。`F`{.Agda} の各対の値は `E`{.Agda} にあり、`H`{.Agda} の各対の値は `C`{.Agda} にある。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Comp (D E C F H : S)
            (svF : ⟨ (F ∷ D ∷ []) ⊨ svAt zero ⟩♯)
            (dmF : ⟨ (F ∷ D ∷ []) ⊨ domAt zero (suc zero) ⟩♯)
            (ijF : ⟨ (F ∷ D ∷ []) ⊨ injAt zero ⟩♯)
            (ranF : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst → y .fst ∈ᵗ E .fst)
            (svH : ⟨ (H ∷ E ∷ []) ⊨ svAt zero ⟩♯)
            (dmH : ⟨ (H ∷ E ∷ []) ⊨ domAt zero (suc zero) ⟩♯)
            (ijH : ⟨ (H ∷ E ∷ []) ⊨ injAt zero ⟩♯)
            (ranH : (y z : S) → pr (y .fst) (z .fst) ∈ᵗ H .fst → z .fst ∈ᵗ C .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`γF`{.Agda} `γH`{.Agda})

- `γF`{.Agda} is the two-slot environment that the three formula conditions of `F`{.Agda} require: slot zero holds the graph and slot one holds its domain `D`{.Agda}.
- `γH`{.Agda} is the same for `H`{.Agda}, with the domain `E`{.Agda}.
<!--zh-->
**构造** (`γF`{.Agda} `γH`{.Agda})

- `γF`{.Agda} 是 `F`{.Agda} 的三个公式条件所要求的双位置环境：位置零是图，位置一是它的定义域 `D`{.Agda}。
- `γH`{.Agda} 对 `H`{.Agda} 同样，其定义域是 `E`{.Agda}。
<!--ja-->
**構成** (`γF`{.Agda} `γH`{.Agda})

- `γF`{.Agda} は、`F`{.Agda} の三つの論理式の条件が要求する二つの位置の環境であり、位置零がグラフ、位置一がその定義域 `D`{.Agda} である。
- `γH`{.Agda} は `H`{.Agda} について同じもので、定義域は `E`{.Agda} である。
<!--/-->

```agda
  private
    γF : Vec S 2
    γF = F ∷ D ∷ []

    γH : Vec S 2
    γH = H ∷ E ∷ []
```

<!--en-->
**Definition** (`Link`{.Agda}) The type `Link x z y`{.Agda} says that `y`{.Agda} links `x`{.Agda} to `z`{.Agda}: the pair of `x`{.Agda} and `y`{.Agda} belongs to `F`{.Agda}, and the pair of `y`{.Agda} and `z`{.Agda} belongs to `H`{.Agda}.
<!--zh-->
**定义** (`Link`{.Agda}) 类型 `Link x z y`{.Agda} 说 `y`{.Agda} 把 `x`{.Agda} 与 `z`{.Agda} 连起来：`x`{.Agda} 与 `y`{.Agda} 的对属于 `F`{.Agda}，`y`{.Agda} 与 `z`{.Agda} 的对属于 `H`{.Agda}。
<!--ja-->
**定義** (`Link`{.Agda}) 型 `Link x z y`{.Agda} は、`y`{.Agda} が `x`{.Agda} と `z`{.Agda} を結ぶことを述べる。`x`{.Agda} と `y`{.Agda} の対が `F`{.Agda} に属し、`y`{.Agda} と `z`{.Agda} の対が `H`{.Agda} に属する。
<!--/-->

```agda
    Link : S → S → S → Type (ℓ-suc ℓ)
    Link x z y = (pr (x .fst) (y .fst) ∈ᵗ F .fst) × (pr (y .fst) (z .fst) ∈ᵗ H .fst)
```

<!--en-->
**Definition** (`Chain`{.Agda}) The truth value `Chain x z`{.Agda} says that some intermediate value links `x`{.Agda} to `z`{.Agda}. The existential is a sheaf existential, so `Chain x z`{.Agda} is a null proposition, and a witness is available only in the weak sense.
<!--zh-->
**定义** (`Chain`{.Agda}) 真值 `Chain x z`{.Agda} 说某个中间值把 `x`{.Agda} 与 `z`{.Agda} 连起来。这个存在量化是层化存在量化，所以 `Chain x z`{.Agda} 是零化命题，见证只在弱的意义下可得。
<!--ja-->
**定義** (`Chain`{.Agda}) 真理値 `Chain x z`{.Agda} は、ある中間の値が `x`{.Agda} と `z`{.Agda} を結ぶことを述べる。存在量化は層化存在量化なので、`Chain x z`{.Agda} は零化命題であり、証人は弱い意味でしか得られない。
<!--/-->

```agda
    Chain : S → S → hProp♯ ℓ (ℓ-suc ℓ)
    Chain x z = ∥ Σ[ y ∶ S ] Link x z y ∥♯ₚ[ ℓ ] , null∥∥♯ _
```

<!--en-->
**Construction** (`body`{.Agda}) The carving formula has a single existential, over the intermediate value. Inside it, two application atoms are conjoined. The first reads `F`{.Agda} with the input in the index slot and the intermediate in the value slot, and the second reads `H`{.Agda} with the intermediate in the index slot and the output in the value slot. This is the object-language shape of "the pair of `x`{.Agda} and `y`{.Agda} lies in `F`{.Agda} and the pair of `y`{.Agda} and `z`{.Agda} lies in `H`{.Agda}". The graphs are named by constants, through `appC`{.Agda}, so the environment holds only the output, the input and the third slot required by `Relation`{.Agda}.
<!--zh-->
**构造** (`body`{.Agda}) 雕刻公式只有一个存在量词，量化中间值。在其内部，合取两个作用原子。第一个读 `F`{.Agda}，输入在索引位置，中间值在取值位置；第二个读 `H`{.Agda}，中间值在索引位置，输出在取值位置。这是「`x`{.Agda} 与 `y`{.Agda} 的对属于 `F`{.Agda}，且 `y`{.Agda} 与 `z`{.Agda} 的对属于 `H`{.Agda}」在对象语言中的形状。两张图通过 `appC`{.Agda} 由常元命名，所以环境里只有输出、输入和 `Relation`{.Agda} 所要求的第三个位置。
<!--ja-->
**構成** (`body`{.Agda}) 切り出しの論理式には、中間の値についての存在量化子が一つだけある。その内側で二つの適用原子が連言される。最初は `F`{.Agda} を、入力を添字の位置、中間の値を値の位置に置いて読み、二番目は `H`{.Agda} を、中間の値を添字の位置、出力を値の位置に置いて読む。これは「`x`{.Agda} と `y`{.Agda} の対が `F`{.Agda} に属し、`y`{.Agda} と `z`{.Agda} の対が `H`{.Agda} に属する」ことの対象言語での形である。グラフは `appC`{.Agda} により定数で名指されるので、環境にあるのは出力、入力、そして `Relation`{.Agda} が要求する第三の位置だけである。
<!--/-->

```agda
    opaque
      body : Formula S 3
      body = ∃̇ (appC F (suc (suc zero)) zero ∧̇ appC H zero (suc zero))
```

<!--en-->
**Lemma** (`read`{.Agda}) Adequacy of the application atoms, `appC-adequate`{.Agda}, moves each conjunct to its intended membership. What remains of a satisfaction of `body`{.Agda} is exactly a witness of `Chain x z`{.Agda}, in the weak form.
<!--zh-->
**引理** (`read`{.Agda}) 作用原子的充分性 `appC-adequate`{.Agda} 把每个合取项移到它所要的成员关系。`body`{.Agda} 的满足关系剩下的，恰好是 `Chain x z`{.Agda} 的一个见证，是弱的形式。
<!--ja-->
**補題** (`read`{.Agda}) 適用原子の妥当性 `appC-adequate`{.Agda} が、各連言項を意図された帰属へ移す。`body`{.Agda} の充足から残るのは、弱い形での `Chain x z`{.Agda} の証人にほかならない。
<!--/-->

```agda
      read : (x z p : S) → ⟨ (z ∷ x ∷ p ∷ []) ⊨ body ⟩♯ → ⟨ Chain x z ⟩♯
      read x z p = map♯ (λ t → t .fst
        , subst ⟨_⟩♯ (appC-adequate F (suc (suc zero)) zero (t .fst ∷ z ∷ x ∷ p ∷ [])) (t .snd .fst)
        , subst ⟨_⟩♯ (appC-adequate H zero (suc zero) (t .fst ∷ z ∷ x ∷ p ∷ [])) (t .snd .snd))
```

<!--en-->
**Lemma** (`fill`{.Agda}) The converse moves a witness of `Chain x z`{.Agda} back into the object language along the same adequacy, reversed. The two directions say that the formula and the linking relation express one another.
<!--zh-->
**引理** (`fill`{.Agda}) 反过来，沿同一个充分性的逆，把 `Chain x z`{.Agda} 的见证移回对象语言。两个方向合起来说明，这条公式与连接关系互相表达。
<!--ja-->
**補題** (`fill`{.Agda}) 逆に、`Chain x z`{.Agda} の証人を、同じ妥当性を逆向きにたどって対象言語へ戻す。二つの向きを合わせると、論理式と結びの関係が互いを表現することが分かる。
<!--/-->

```agda
      fill : (x z p : S) → ⟨ Chain x z ⟩♯ → ⟨ (z ∷ x ∷ p ∷ []) ⊨ body ⟩♯
      fill x z p = map♯ (λ t → t .fst
        , subst ⟨_⟩♯ (sym (appC-adequate F (suc (suc zero)) zero (t .fst ∷ z ∷ x ∷ p ∷ []))) (t .snd .fst)
        , subst ⟨_⟩♯ (sym (appC-adequate H zero (suc zero) (t .fst ∷ z ∷ x ∷ p ∷ []))) (t .snd .snd))
```

<!--en-->
The relation device is instantiated once, with `Chain`{.Agda} as its predicate. Everything below is read off this single instance.
<!--zh-->
关系装置只实例化一次，以 `Chain`{.Agda} 为谓词。下面的一切都从这个唯一的实例读出。
<!--ja-->
関係の仕組みを、述語を `Chain`{.Agda} として一度だけ具体化する。以下はすべてこの唯一の具体例から読み取られる。
<!--/-->

```agda
    module Composite = Relation D C body Chain read fill
```

<!--en-->
The target of later eliminations is an equality of elements of the hierarchy. Equality in `V♯`{.Agda} is a proposition, and it is null because `V♯`{.Agda} is a sheaf, which `sep`{.Agda} expresses. The helper `pathV`{.Agda} packages such an equality as a truth value.
<!--zh-->
后面的消去所针对的目标，是[层级]{.term-ref #hierarchy}元素之间的等式。`V♯`{.Agda} 中的等式是命题，并且是零化的，因为 `V♯`{.Agda} 是[层]{.term-ref #sheaf}，`sep`{.Agda} 表达的正是这一点。辅助定义 `pathV`{.Agda} 把这样的等式包装为真值。
<!--ja-->
以後の除去の目標は、階層の要素の間の等式である。`V♯`{.Agda} の等式は命題であり、`V♯`{.Agda} が層なので零化命題でもあり、`sep`{.Agda} がそれを表す。補助定義 `pathV`{.Agda} は、そのような等式を真理値として包む。
<!--/-->

```agda
    pathV : (a b : V♯) → hProp (ℓ-suc ℓ)
    pathV a b = (a ≡ b) , trunc a b
```

<!--en-->
**Definition** (`K`{.Agda}) The composite graph is the separated relation itself.
<!--zh-->
**定义** (`K`{.Agda}) 复合的图就是分离出的关系本身。
<!--ja-->
**定義** (`K`{.Agda}) 合成のグラフは、分出された関係そのものである。
<!--/-->

```agda
  K : S
  K = Composite.rel
```

<!--en-->
**Lemma** (`K-out`{.Agda}) A coded pair in the composite yields, in the weak sense, an intermediate `y`{.Agda} with the pair of `x`{.Agda} and `y`{.Agda} in the first graph and the pair of `y`{.Agda} and `z`{.Agda} in the second. This one reader, inherited unchanged from the relation device, drives all four verifications below.
<!--zh-->
**引理** (`K-out`{.Agda}) 复合中的编码有序对，在弱的意义下给出一个中间值 `y`{.Agda}：`x`{.Agda} 与 `y`{.Agda} 的对在第一张图中，`y`{.Agda} 与 `z`{.Agda} 的对在第二张图中。这个读取引理原样继承自关系装置，下面四项验证全靠它。
<!--ja-->
**補題** (`K-out`{.Agda}) 合成に含まれる符号化された順序対は、弱い意味で中間の値 `y`{.Agda} を与える。`x`{.Agda} と `y`{.Agda} の対が最初のグラフに、`y`{.Agda} と `z`{.Agda} の対が二番目のグラフにある。関係の仕組みからそのまま引き継ぐこの一つの読み出しが、以下の四つの検証をすべて動かす。
<!--/-->

```agda
  K-out : (x z : S) → pr (x .fst) (z .fst) ∈ᵗ K .fst → ∥ Σ[ y ∶ S ] Link x z y ∥♯[ ℓ ]
  K-out = Composite.pair-out
```

<!--en-->
**Lemma** (`K-in`{.Agda}) The forward reading is the composition law. Given an intermediate `y`{.Agda} with the two pairs in the two graphs, together with the memberships of `x`{.Agda} in `D`{.Agda} and of `z`{.Agda} in `C`{.Agda}, the truncated witness is handed to the device, which places the coded pair of `x`{.Agda} and `z`{.Agda} inside the composite.
<!--zh-->
**引理** (`K-in`{.Agda}) 正向的读法是复合律。给定中间值 `y`{.Agda}，两个对分别在两张图中，再给定 `x`{.Agda} 属于 `D`{.Agda} 和 `z`{.Agda} 属于 `C`{.Agda}，把被截断的见证交给装置，装置就把 `x`{.Agda} 与 `z`{.Agda} 的编码有序对放进复合之中。
<!--ja-->
**補題** (`K-in`{.Agda}) 順方向の読みが合成の法則である。二つのグラフにそれぞれ対をもつ中間の値 `y`{.Agda} と、`x`{.Agda} が `D`{.Agda} に、`z`{.Agda} が `C`{.Agda} に属することが与えられたとき、層化された証人が仕組みに渡され、仕組みが `x`{.Agda} と `z`{.Agda} の符号化された順序対を合成の中に置く。
<!--/-->

```agda
  K-in : (x y z : S) → x .fst ∈ᵗ D .fst → z .fst ∈ᵗ C .fst
       → pr (x .fst) (y .fst) ∈ᵗ F .fst → pr (y .fst) (z .fst) ∈ᵗ H .fst
       → pr (x .fst) (z .fst) ∈ᵗ K .fst
  K-in x y z mx mz hf hh = Composite.into x z mx mz ∣ y , (hf , hh) ∣♯
```

<!--en-->
The composite must now satisfy the four conditions of a code, in the environment that lists the composite graph first and the first domain second.

**Definition** (`γK`{.Agda}) The environment `γK`{.Agda} pairs the composite graph with the first domain.
<!--zh-->
复合现在必须满足编码的四个条件，所在的环境先列出复合的图，再列出第一个定义域。

**定义** (`γK`{.Agda}) 环境 `γK`{.Agda} 把复合的图与第一个定义域配对。
<!--ja-->
合成は、合成のグラフを先に、最初の定義域を後に並べた環境で、符号の四つの条件を満たさなければならない。

**定義** (`γK`{.Agda}) 環境 `γK`{.Agda} は、合成のグラフと最初の定義域を組にする。
<!--/-->

```agda
  γK : Vec S 2
  γK = K ∷ D ∷ []
```

<!--en-->
**Lemma** (`svK`{.Agda}) The composite is single-valued.
<!--zh-->
**引理** (`svK`{.Agda}) 复合是单值的。
<!--ja-->
**補題** (`svK`{.Agda}) 合成は一価である。
<!--/-->

```agda
  svK : ⟨ γK ⊨ svAt zero ⟩♯
```

<!--en-->
**Proof** Suppose the composite pairs `x`{.Agda} with two values `y`{.Agda} and `y'`{.Agda}. The goal is an equality in `V♯`{.Agda}, a null proposition, so both truncated linkings can be unwrapped. By `K-out`{.Agda} they give intermediates `w`{.Agda} and `w'`{.Agda}, with the pairs of `x`{.Agda} and `w`{.Agda}, and of `x`{.Agda} and `w'`{.Agda}, in the first graph.
<!--zh-->
**证明** 设复合把 `x`{.Agda} 与两个值 `y`{.Agda}、`y'`{.Agda} 配对。目标是 `V♯`{.Agda} 中的等式，是零化命题，所以两个被截断的连接都可以拆开。由 `K-out`{.Agda} 得到中间值 `w`{.Agda} 与 `w'`{.Agda}，`x`{.Agda} 与 `w`{.Agda} 的对、`x`{.Agda} 与 `w'`{.Agda} 的对都在第一张图中。
<!--ja-->
**証明** 合成が `x`{.Agda} を二つの値 `y`{.Agda} と `y'`{.Agda} と組にするとする。目標は `V♯`{.Agda} の等式であり零化命題なので、層化された二つの結びを開ける。`K-out`{.Agda} により、中間の値 `w`{.Agda} と `w'`{.Agda} が得られ、`x`{.Agda} と `w`{.Agda} の対、`x`{.Agda} と `w'`{.Agda} の対が最初のグラフにある。
<!--/-->

```agda
  svK = svAt-in zero γK (λ x y y' p q →
    rec♯ (pathV (y .fst) (y' .fst)) (λ P d f → sep P d _ _ f)
      (λ w → rec♯ (pathV (y .fst) (y' .fst)) (λ P d f → sep P d _ _ f)
```

<!--en-->
Single-valuedness of the first graph identifies `w`{.Agda} and `w'`{.Agda}. That identification is transported into the second graph's pair, whose single-valuedness then identifies `y`{.Agda} and `y'`{.Agda}.
<!--zh-->
第一张图的单值性使 `w`{.Agda} 与 `w'`{.Agda} 相等。这个等同被传输到第二张图的对中，再由第二张图的单值性使 `y`{.Agda} 与 `y'`{.Agda} 相等。
<!--ja-->
最初のグラフの一価性が `w`{.Agda} と `w'`{.Agda} を同一視する。この同一視は二番目のグラフの対へ輸送され、その一価性が `y`{.Agda} と `y'`{.Agda} を同一視する。
<!--/-->

```agda
        (λ w' → svAt-out zero γH svH (w .fst) y y' (w .snd .snd)
            (subst (λ t → pr t (y' .fst) ∈ᵗ H .fst)
              (sym (svAt-out zero γF svF x (w .fst) (w' .fst) (w .snd .fst) (w' .snd .fst)))
              (w' .snd .snd)))
```

<!--en-->
The two scrutinees are the readings of the two composite pairs.
<!--zh-->
被检视的是两个复合有序对的读取。
<!--ja-->
検査される項は、二つの合成の対の読みである。
<!--/-->

```agda
        (K-out x y' q))
      (K-out x y p))
```

<!--en-->
**Lemma** (`ijK`{.Agda}) The composite is injective. The order of the two graphs matters: the injectivity of the second graph is used first, and that of the first graph second.
<!--zh-->
**引理** (`ijK`{.Agda}) 复合是单射。两张图的次序很重要：先用第二张图的单射性，后用第一张图的单射性。
<!--ja-->
**補題** (`ijK`{.Agda}) 合成は単射である。二つのグラフの順序が重要であり、二番目のグラフの単射性を先に、最初のグラフの単射性を後に使う。
<!--/-->

```agda
  ijK : ⟨ γK ⊨ injAt zero ⟩♯
```

<!--en-->
**Proof** Suppose `y`{.Agda} receives both `x`{.Agda} and `x'`{.Agda} under the composite. The goal is again an equality in `V♯`{.Agda}, so both truncated linkings can be unwrapped. They give intermediates `w`{.Agda} and `w'`{.Agda}, with the pairs of `x`{.Agda} and `w`{.Agda}, and of `x'`{.Agda} and `w'`{.Agda}, in the first graph, and both pairs of `w`{.Agda} and `y`{.Agda}, and of `w'`{.Agda} and `y`{.Agda}, in the second.
<!--zh-->
**证明** 设在复合之下 `y`{.Agda} 同时接收 `x`{.Agda} 与 `x'`{.Agda}。目标仍是 `V♯`{.Agda} 中的等式，所以两个被截断的连接都可以拆开。它们给出中间值 `w`{.Agda} 与 `w'`{.Agda}：`x`{.Agda} 与 `w`{.Agda} 的对、`x'`{.Agda} 与 `w'`{.Agda} 的对在第一张图中，`w`{.Agda} 与 `y`{.Agda} 的对、`w'`{.Agda} 与 `y`{.Agda} 的对在第二张图中。
<!--ja-->
**証明** 合成のもとで `y`{.Agda} が `x`{.Agda} と `x'`{.Agda} の両方を受け取るとする。目標はやはり `V♯`{.Agda} の等式なので、層化された二つの結びを開ける。それらは中間の値 `w`{.Agda} と `w'`{.Agda} を与え、`x`{.Agda} と `w`{.Agda} の対、`x'`{.Agda} と `w'`{.Agda} の対が最初のグラフに、`w`{.Agda} と `y`{.Agda} の対、`w'`{.Agda} と `y`{.Agda} の対が二番目のグラフにある。
<!--/-->

```agda
  ijK = injAt-in zero γK (λ y x x' p q →
    rec♯ (pathV (x .fst) (x' .fst)) (λ P d f → sep P d _ _ f)
      (λ w → rec♯ (pathV (x .fst) (x' .fst)) (λ P d f → sep P d _ _ f)
```

<!--en-->
Injectivity of the second graph at the common value `y`{.Agda} identifies `w`{.Agda} and `w'`{.Agda}. Injectivity of the first graph at the now common intermediate then identifies `x`{.Agda} and `x'`{.Agda}.
<!--zh-->
第二张图的单射性在共同的值 `y`{.Agda} 处使 `w`{.Agda} 与 `w'`{.Agda} 相等。第一张图的单射性在此时共同的中间值处使 `x`{.Agda} 与 `x'`{.Agda} 相等。
<!--ja-->
二番目のグラフの単射性が、共通の値 `y`{.Agda} で `w`{.Agda} と `w'`{.Agda} を同一視する。最初のグラフの単射性が、いまや共通になった中間の値で `x`{.Agda} と `x'`{.Agda} を同一視する。
<!--/-->

```agda
        (λ w' → injAt-out zero γF ijF (w .fst) x x' (w .snd .fst)
            (subst (λ t → pr (x' .fst) t ∈ᵗ F .fst)
              (sym (injAt-out zero γH ijH y (w .fst) (w' .fst) (w .snd .snd) (w' .snd .snd)))
              (w' .snd .fst)))
```

<!--en-->
The scrutinees are again the readings of the two composite pairs.
<!--zh-->
被检视的仍是两个复合有序对的读取。
<!--ja-->
検査される項は、ここでも二つの合成の対の読みである。
<!--/-->

```agda
        (K-out x' y q))
      (K-out x y p))
```

<!--en-->
**Lemma** (`dmK`{.Agda}) The domain of the composite is exactly `D`{.Agda}. Exactness is an equivalence: `x`{.Agda} belongs to the first domain precisely when it has a composite value. Both directions are supplied to the introduction form `domAt-intro`{.Agda}.
<!--zh-->
**引理** (`dmK`{.Agda}) 复合的定义域恰为 `D`{.Agda}。恰当性是一个等价：`x`{.Agda} 属于第一个定义域，当且仅当它有复合的取值。两个方向都交给引入形式 `domAt-intro`{.Agda}。
<!--ja-->
**補題** (`dmK`{.Agda}) 合成の定義域はちょうど `D`{.Agda} である。正確さは同値である。`x`{.Agda} が最初の定義域に属するのは、合成の値をもつときに限る。両方の向きを導入の形式 `domAt-intro`{.Agda} に与える。
<!--/-->

```agda
  dmK : ⟨ γK ⊨ domAt zero (suc zero) ⟩♯
```

<!--en-->
**Proof** The introduction form takes a pair of implications for each `x`{.Agda}, the forward one named `fwd`{.Agda} and the backward one `bwd`{.Agda}.
<!--zh-->
**证明** 引入形式对每个 `x`{.Agda} 取一对蕴含，正向的记作 `fwd`{.Agda}，反向的记作 `bwd`{.Agda}。
<!--ja-->
**証明** 導入の形式は、各 `x`{.Agda} について一対の含意を取る。順方向を `fwd`{.Agda}、逆方向を `bwd`{.Agda} と呼ぶ。
<!--/-->

```agda
  dmK = domAt-intro zero (suc zero) γK (λ x → fwd x , bwd x)
    where
```

<!--en-->
In the forward direction, a composite value of `x`{.Agda} gives, by `K-out`{.Agda}, an intermediate `w`{.Agda} with the pair of `x`{.Agda} and `w`{.Agda} in the first graph. The domain atom's own elimination, `domAt-out`{.Agda}, places `x`{.Agda} in `D`{.Agda}. The second graph plays no role in this direction.
<!--zh-->
在正向，`x`{.Agda} 的复合取值由 `K-out`{.Agda} 给出中间值 `w`{.Agda}，使 `x`{.Agda} 与 `w`{.Agda} 的对在第一张图中。定义域原子自己的消去 `domAt-out`{.Agda} 把 `x`{.Agda} 放入 `D`{.Agda}。这个方向不涉及第二张图。
<!--ja-->
順方向では、`x`{.Agda} の合成の値が `K-out`{.Agda} により中間の値 `w`{.Agda} を与え、`x`{.Agda} と `w`{.Agda} の対は最初のグラフにある。定義域の原子自身の除去 `domAt-out`{.Agda} が、`x`{.Agda} を `D`{.Agda} に入れる。この向きでは二番目のグラフは働かない。
<!--/-->

```agda
    fwd : (x : S) → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ K .fst) ∥♯[ ℓ ] → x .fst ∈ᵗ D .fst
    fwd x = rec♯ ((x .fst ∈ D .fst) .fst) ((x .fst ∈ D .fst) .snd)
      (λ t → rec♯ ((x .fst ∈ D .fst) .fst) ((x .fst ∈ D .fst) .snd)
        (λ w → domAt-out zero (suc zero) γF dmF x (w .fst) (w .snd .fst))
        (K-out x (t .fst) (t .snd)))
```

<!--en-->
The backward direction chains the two introductions. Given `x`{.Agda} in `D`{.Agda}, the domain of the first graph yields an intermediate `w`{.Agda} with the pair of `x`{.Agda} and `w`{.Agda} in the first graph, and the range clause `ranF`{.Agda} puts `w`{.Agda} in the middle set `E`{.Agda}.
<!--zh-->
反向的蕴含把两个引入相接。给定 `D`{.Agda} 中的 `x`{.Agda}，第一张图的定义域给出中间值 `w`{.Agda}，使 `x`{.Agda} 与 `w`{.Agda} 的对在第一张图中，而值域条款 `ranF`{.Agda} 把 `w`{.Agda} 放进中间集合 `E`{.Agda}。
<!--ja-->
逆方向は二つの導入を連ねる。`D`{.Agda} の `x`{.Agda} が与えられると、最初のグラフの定義域が中間の値 `w`{.Agda} を与え、`x`{.Agda} と `w`{.Agda} の対が最初のグラフにあり、値域の条項 `ranF`{.Agda} が `w`{.Agda} を中間の集合 `E`{.Agda} に入れる。
<!--/-->

```agda
    bwd : (x : S) → x .fst ∈ᵗ D .fst → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ K .fst) ∥♯[ ℓ ]
```

<!--en-->
The domain of the second graph, applied at `w`{.Agda}, produces `z`{.Agda} with the pair of `w`{.Agda} and `z`{.Agda} in the second graph. The range clause `ranH`{.Agda} places `z`{.Agda} in `C`{.Agda}, and the composition law `K-in`{.Agda} pairs `x`{.Agda} with `z`{.Agda} inside the composite. Both steps are sheaf existentials, and so is the conclusion.
<!--zh-->
第二张图的定义域作用于 `w`{.Agda}，产生 `z`{.Agda}，使 `w`{.Agda} 与 `z`{.Agda} 的对在第二张图中。值域条款 `ranH`{.Agda} 把 `z`{.Agda} 放进 `C`{.Agda}，复合律 `K-in`{.Agda} 把 `x`{.Agda} 与 `z`{.Agda} 在复合之中配成对。两步都是层化存在量化，结论也是。
<!--ja-->
二番目のグラフの定義域を `w`{.Agda} に適用すると、`w`{.Agda} と `z`{.Agda} の対が二番目のグラフにある `z`{.Agda} が得られる。値域の条項 `ranH`{.Agda} が `z`{.Agda} を `C`{.Agda} に入れ、合成の法則 `K-in`{.Agda} が `x`{.Agda} と `z`{.Agda} を合成の中で組にする。二つの段階はどちらも層化存在量化であり、結論もそうである。
<!--/-->

```agda
    bwd x mx = rec♯ ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ K .fst) ∥♯ₚ[ ℓ ] (null∥∥♯ _)
      (λ w → map♯
        (λ z → z .fst , K-in x (w .fst) (z .fst) mx (ranH (w .fst) (z .fst) (z .snd)) (w .snd) (z .snd))
        (domAt-in zero (suc zero) γH dmH (w .fst) (ranF x (w .fst) (w .snd))))
```

<!--en-->
The scrutinee is the domain atom of the first graph at `x`{.Agda}.
<!--zh-->
被检视的是第一张图的定义域原子在 `x`{.Agda} 处的实例。
<!--ja-->
検査される項は、最初のグラフの定義域の原子の `x`{.Agda} での実例である。
<!--/-->

```agda
      (domAt-in zero (suc zero) γF dmF x mx)
```

<!--en-->
**Lemma** (`ranK`{.Agda}) The range clause of the composite is the range clause of the second graph, applied at the intermediate.
<!--zh-->
**引理** (`ranK`{.Agda}) 复合的值域条款就是第二张图的值域条款在中间值处的应用。
<!--ja-->
**補題** (`ranK`{.Agda}) 合成の値域の条項は、二番目のグラフの値域の条項を中間の値に適用したものである。
<!--/-->

```agda
  ranK : (x z : S) → pr (x .fst) (z .fst) ∈ᵗ K .fst → z .fst ∈ᵗ C .fst
```

<!--en-->
**Proof** Unwrapping the composite pair gives the linking witness. Its second component pairs the intermediate with `z`{.Agda} in the second graph, and the clause `ranH`{.Agda} places `z`{.Agda} in `C`{.Agda}.
<!--zh-->
**证明** 拆开复合的有序对，得到连接的见证。它的第二分量把中间值与 `z`{.Agda} 在第二张图中配对，条款 `ranH`{.Agda} 把 `z`{.Agda} 放进 `C`{.Agda}。
<!--ja-->
**証明** 合成の対を開くと、結びの証人が得られる。その第二成分は中間の値と `z`{.Agda} を二番目のグラフで組にし、条項 `ranH`{.Agda} が `z`{.Agda} を `C`{.Agda} に入れる。
<!--/-->

```agda
  ranK x z h = rec♯ ((z .fst ∈ C .fst) .fst) ((z .fst ∈ C .fst) .snd)
    (λ w → ranH (w .fst) z (w .snd .snd)) (K-out x z h)
```

<!--en-->
The three formula conditions together with the range clause are exactly what lets a coded injection be read back as a function between presentations, by the module `Small`{.Agda}. The composite admits this reading, which this module carries privately. What it passes on publicly are the graph `K`{.Agda} and its four conditions, and the reading needs nothing beyond them.
<!--zh-->
三个公式条件连同值域条款，恰好使编码单射能被模块 `Small`{.Agda} 读回为呈现之间的函数。复合允许这种读法，本模块私有地承载它。它公开传出的是图 `K`{.Agda} 及其四个条件，读法不需要这之外的任何东西。
<!--ja-->
三つの論理式の条件と値域の条項は、モジュール `Small`{.Agda} によって、符号化された単射を提示の間の関数として読み戻すために必要十分なものである。合成はこの読みを許し、このモジュールはそれを非公開で担う。公開で渡すのはグラフ `K`{.Agda} とその四つの条件であり、読みはそれ以上のものを必要としない。
<!--/-->

```agda
  private module Sm = Small K D C svK dmK ijK ranK
```

</div>
</details>

<!--en-->
## Coding inclusions

An inclusion needs no new construction: when `D`{.Agda} is contained in `C`{.Agda}, the identity map on `D`{.Agda} already maps into `C`{.Agda}. What is coded is the graph of that map, written in the object language as equality between the value slot and the index slot. The module receives the two sets and the pointwise inclusion `sub`{.Agda}.
<!--zh-->
## 编码包含

包含不需要新的构造：当 `D`{.Agda} 包含于 `C`{.Agda} 时，`D`{.Agda} 上的恒等映射已经映射到 `C`{.Agda} 中。被编码的是这个映射的图，在对象语言中写成取值位置与索引位置之间的等式。模块接收两个集合和逐点的包含 `sub`{.Agda}。
<!--ja-->
## 包含の符号化

包含には新しい構成は要らない。`D`{.Agda} が `C`{.Agda} に含まれるなら、`D`{.Agda} 上の恒等写像はすでに `C`{.Agda} への写像である。符号化されるのはその写像のグラフであり、対象言語では値の位置と添字の位置の間の等式として書かれる。モジュールは二つの集合と各点での包含 `sub`{.Agda} を受け取る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module InclGraph (D C : S) (sub : (z : V♯) → z ∈ᵗ D .fst → z ∈ᵗ C .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`M`{.Agda}) The record `DefinableMap`{.Agda} is filled with the identity on the domain. The function sends each element to itself, and the pointwise inclusion certifies that every value lands in `C`{.Agda}.
<!--zh-->
**构造** (`M`{.Agda}) 记录 `DefinableMap`{.Agda} 用定义域上的恒等映射填充。函数把每个元素送到它自己，逐点的包含保证每个取值都落在 `C`{.Agda} 中。
<!--ja-->
**構成** (`M`{.Agda}) レコード `DefinableMap`{.Agda} を、定義域上の恒等写像で埋める。関数は各要素をそれ自身へ送り、各点での包含が、すべての値が `C`{.Agda} に入ることを保証する。
<!--/-->

```agda
  private
    M : DefinableMap
    M = record
      { dom = D ; cod = C
      ; fn = λ x _ → x
```

<!--en-->
The field `into`{.Agda} is the pointwise inclusion itself.
<!--zh-->
字段 `into`{.Agda} 就是逐点的包含本身。
<!--ja-->
フィールド `into`{.Agda} は、各点での包含そのものである。
<!--/-->

```agda
      ; into = λ x mx → sub (x .fst) mx
```

<!--en-->
The graph formula is equality between the two slots, and that it holds of the function's own value is definitional. Uniqueness of solutions uses the underlying equation: any solution satisfies the equation, which is an equality of underlying sets, and since constructibility is a proposition, `Σ≡Prop`{.Agda} lifts it to an equality of carrier elements.
<!--zh-->
图的公式是两个位置之间的等式，它对函数自己的取值成立是按定义的。解的唯一性用到[底层]{.gloss}等式：任何解都满足这个等式，它是[底层]{.gloss}集合的等式，而可构造性是命题，所以 `Σ≡Prop`{.Agda} 把它提升为载体元素的等式。
<!--ja-->
グラフの論理式は二つの位置の間の等式であり、それが関数自身の値について成り立つことは定義による。解の一意性は基礎となる等式を使う。どの解もこの等式を満たし、それは基礎となる集合の等式であり、構成可能性は命題なので、`Σ≡Prop`{.Agda} がそれを台の要素の等式へ持ち上げる。
<!--/-->

```agda
      ; graph = var zero ≐ var (suc zero)
      ; defines = λ _ _ → refl
```

<!--en-->
The field `only`{.Agda} is that uniqueness of solutions.
<!--zh-->
字段 `only`{.Agda} 就是解的这个唯一性。
<!--ja-->
フィールド `only`{.Agda} は、この解の一意性である。
<!--/-->

```agda
      ; only = λ _ _ _ h → Σ≡Prop (λ w → (isL w) .snd) h }
```

<!--en-->
The construction from a definable map to a graph demands one more thing from outside, a proof that the underlying function is injective. For the identity map this is immediate: the hypothesis equates the images of two inputs, and under the identity map equality of images is equality of inputs. The continuation that returns the equation itself is exactly the required proof.
<!--zh-->
从可定义映射到图的构造，还要求从外部给出一份证明：底层函数是单射。对恒等映射这是显然的：假设使两个输入的像相等，而在恒等映射之下，像相等就是输入相等。直接返回该等式的延续恰好就是所需的证明。
<!--ja-->
可定義な写像からグラフを作る構成は、さらに外側から、基礎となる関数が単射であることの証明を求める。恒等写像ではこれは自明である。仮定が二つの入力の像を等しくし、恒等写像のもとでは像の等しさが入力の等しさだからである。等式そのものを返す継続が、求められる証明にちょうどなる。
<!--/-->

```agda
    module I = DefinableInj M (λ _ _ _ _ e → e) using ( F; code )
```

<!--en-->
**Construction** (`G`{.Agda}) The graph of the inclusion is the graph that the definable-map construction produces. It is opaque, since consumers need its four conditions and not its construction.
<!--zh-->
**构造** (`G`{.Agda}) 包含的图，就是可定义映射的构造所产生的图。它是 opaque 的，因为使用者需要的是它的四个条件，而不是它的构造。
<!--ja-->
**構成** (`G`{.Agda}) 包含のグラフは、可定義な写像の構成が作るグラフである。これは opaque である。使用者が必要とするのはその四つの条件であり、構成ではないからである。
<!--/-->

```agda
  opaque
    G : S
    G = I.F
```

<!--en-->
**Construction** (`code`{.Agda}) The graph with all four conditions is delivered together as the code of an injection from `D`{.Agda} to `C`{.Agda}. Consumers receive the package as a unit and never need to open it.
<!--zh-->
**构造** (`code`{.Agda}) 带有全部四个条件的图，作为从 `D`{.Agda} 到 `C`{.Agda} 的单射的编码，整体交付。使用者把它当作一个整体接收，从不需要打开它。
<!--ja-->
**構成** (`code`{.Agda}) 四つの条件をすべて備えたグラフは、`D`{.Agda} から `C`{.Agda} への単射の符号として一括して渡される。使用者はこの一式を一つの単位として受け取り、開く必要がない。
<!--/-->

```agda
  opaque
    unfolding G
    code : InjCode G D C
    code = I.code
```

<!--en-->
The same graph is read back, by the module `Small`{.Agda}, as a function between the presentations of `D`{.Agda} and `C`{.Agda}. The reading is carried privately, because the results passed on publicly are the graph and its four conditions, which are all the reading needs.
<!--zh-->
同一张图由模块 `Small`{.Agda} 读回为 `D`{.Agda} 与 `C`{.Agda} 的呈现之间的函数。这个读法是私有承载的，因为公开传出的是图及其四个条件，读法所需的也就是这些。
<!--ja-->
同じグラフは、モジュール `Small`{.Agda} によって、`D`{.Agda} と `C`{.Agda} の提示の間の関数として読み戻される。この読みは非公開で担われる。公開で渡す結果はグラフとその四つの条件であり、読みが必要とするのもそれだけだからである。
<!--/-->

```agda
  private module Sm = Small G D C (code .fst) (code .snd .fst) (code .snd .snd .fst) (code .snd .snd .snd)
```

</div>
</details>

<!--en-->
## Inclusion and composition as internal existence

The constructions so far produce graphs, while the internal injection relation `InjL`{.Agda} asks only that a graph exist. The lift is immediate for an inclusion: the identity graph is the witness, placed under the sheaf existential.

**Theorem** (`inclusion-coded`{.Agda}) If every element of `a`{.Agda} belongs to `b`{.Agda}, then `InjL a b`{.Agda} holds.
<!--zh-->
## 作为内部存在的包含与复合

目前的构造产生的是图，而内部单射关系 `InjL`{.Agda} 只要求存在一张图。对包含，提升是直接的：恒等图是见证，把它放到层化存在量化之下。

**定理** (`inclusion-coded`{.Agda}) 若 `a`{.Agda} 的每个元素都属于 `b`{.Agda}，则 `InjL a b`{.Agda} 成立。
<!--ja-->
## 内部存在としての包含と合成

ここまでの構成はグラフを作るが、内部の単射の関係 `InjL`{.Agda} が求めるのはグラフが存在することだけである。包含については持ち上げは直接的で、恒等グラフが証人であり、それを層化存在量化の下に置く。

**定理** (`inclusion-coded`{.Agda}) `a`{.Agda} のすべての要素が `b`{.Agda} に属するなら、`InjL a b`{.Agda} が成り立つ。
<!--/-->

```agda
inclusion-coded : (a b : S) → ((z : V♯) → z ∈ᵗ a .fst → z ∈ᵗ b .fst) → InjL a b
```

<!--en-->
**Proof** The witness is the pair of the identity graph `I.G`{.Agda} and its code `I.code`{.Agda}, from the module `InclGraph`{.Agda}.
<!--zh-->
**证明** 见证是恒等图 `I.G`{.Agda} 与它的编码 `I.code`{.Agda} 构成的序对，二者来自模块 `InclGraph`{.Agda}。
<!--ja-->
**証明** 証人は、恒等グラフ `I.G`{.Agda} とその符号 `I.code`{.Agda} の対であり、どちらもモジュール `InclGraph`{.Agda} から来る。
<!--/-->

```agda
inclusion-coded a b sub = ∣ I.G , I.code ∣♯
  where module I = InclGraph a b sub
```

<!--en-->
**Theorem** (`injl-trans`{.Agda}) Coded injections compose: from `InjL a b`{.Agda} and `InjL b c`{.Agda} we obtain `InjL a c`{.Agda}.
<!--zh-->
**定理** (`injl-trans`{.Agda}) 编码单射可以复合：由 `InjL a b`{.Agda} 与 `InjL b c`{.Agda} 得到 `InjL a c`{.Agda}。
<!--ja-->
**定理** (`injl-trans`{.Agda}) 符号化された単射は合成できる。`InjL a b`{.Agda} と `InjL b c`{.Agda} から `InjL a c`{.Agda} が得られる。
<!--/-->

```agda
injl-trans : (a b c : S) → InjL a b → InjL b c → InjL a c
```

<!--en-->
**Proof** The goal is a null proposition, so `rec♯`{.Agda} exposes the two witnesses locally, one after the other. The composite is assembled from them by the verified construction, and the result is placed under the sheaf existential again. No global choice of representatives is made, because the witnesses exist only as hypotheses of the local construction and are never retained.
<!--zh-->
**证明** 目标是零化命题，所以 `rec♯`{.Agda} 依次在局部暴露出两个见证。由它们按已验证的构造装配出复合，再把结果放回层化存在量化之下。这里没有对代表元作全局选择，因为见证只作为局部构造的假设存在，从不被保留。
<!--ja-->
**証明** ゴールは零化命題なので、`rec♯`{.Agda} が二つの証人を局所的に順に取り出す。そこから検証済みの構成によって合成を組み立て、結果をふたたび層化存在量化の下に置く。代表元の大域的な選択は行われない。証人は局所的な構成の仮定としてだけ存在し、保持されないからである。
<!--/-->

```agda
injl-trans a b c u v = rec♯ ∥ Σ[ F ∶ S ] InjCode F a c ∥♯ₚ[ ℓ ] (null∥∥♯ _)
  (λ s → rec♯ ∥ Σ[ F ∶ S ] InjCode F a c ∥♯ₚ[ ℓ ] (null∥∥♯ _) (step s) v) u
  where
```

<!--en-->
The step receives a code for each of the two graphs, and the composite module carries the whole verification.
<!--zh-->
这一步为两张图各接收一个编码，整个验证由复合模块承担。
<!--ja-->
この段階は二つのグラフそれぞれの符号を受け取り、全体の検証は合成のモジュールが担う。
<!--/-->

```agda
  step : Σ[ F ∶ S ] InjCode F a b → Σ[ H ∶ S ] InjCode H b c → InjL a c
```

<!--en-->
The composite graph `K.K`{.Agda} and its four conditions `K.svK`{.Agda}, `K.dmK`{.Agda}, `K.ijK`{.Agda}, `K.ranK`{.Agda} make a code, so at this level the composition law is a single line.
<!--zh-->
复合图 `K.K`{.Agda} 与它的四个条件 `K.svK`{.Agda}、`K.dmK`{.Agda}、`K.ijK`{.Agda}、`K.ranK`{.Agda} 组成一个编码，所以在这一层，复合律只需要一行。
<!--ja-->
合成のグラフ `K.K`{.Agda} とその四つの条件 `K.svK`{.Agda}、`K.dmK`{.Agda}、`K.ijK`{.Agda}、`K.ranK`{.Agda} が符号をなすので、この水準では合成の法則は一行になる。
<!--/-->

```agda
  step (F , svF , dmF , ijF , ranF) (H , svH , dmH , ijH , ranH) =
    ∣ K.K , (K.svK , K.dmK , K.ijK , K.ranK) ∣♯
    where
    module K = Comp a b c F H svF dmF ijF ranF svH dmH ijH ranH
```

<!--en-->
The principal instance of an inclusion starts from a member `D`{.Agda} of an ordinal `C`{.Agda}. Transitivity of `C`{.Agda} says that every member of `D`{.Agda} is a member of `C`{.Agda}, which is exactly the pointwise inclusion the coding requires. The module below opens the inclusion construction for this pair, so that its graph, code and induced function are available under one name.
<!--zh-->
包含的主要实例从序数 `C`{.Agda} 的一个成员 `D`{.Agda} 出发。`C`{.Agda} 的传递性说 `D`{.Agda} 的每个成员都是 `C`{.Agda} 的成员，这恰好就是编码所要求的逐点包含。下面的模块为这一对打开包含的构造，使它的图、编码和诱导的函数都能在同一个名字下使用。
<!--ja-->
包含の主要な具体例は、順序数 `C`{.Agda} の要素 `D`{.Agda} から始まる。`C`{.Agda} の推移性により、`D`{.Agda} のすべての要素は `C`{.Agda} の要素であり、これは符号化が要求する各点での包含そのものである。次のモジュールはこの組について包含の構成を開き、そのグラフ、符号、誘導される関数を一つの名前の下で使えるようにする。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module OrdIncl (C : S) (oC : IsOrd (C .fst)) (D : S) (D∈C : D .fst ∈ᵗ C .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`OrdIncl`{.Agda}) The pointwise inclusion is supplied by the transitivity `oC .fst`{.Agda} of the ordinal, applied to a member of `D`{.Agda} and the membership of `D`{.Agda} in `C`{.Agda}.
<!--zh-->
**构造** (`OrdIncl`{.Agda}) 逐点的包含由序数的传递性 `oC .fst`{.Agda} 提供，作用于 `D`{.Agda} 的一个成员和 `D`{.Agda} 属于 `C`{.Agda} 的事实。
<!--ja-->
**構成** (`OrdIncl`{.Agda}) 各点での包含は、順序数の推移性 `oC .fst`{.Agda} を、`D`{.Agda} の要素と `D`{.Agda} が `C`{.Agda} に属することに適用して得られる。
<!--/-->

```agda
  open InclGraph D C (λ _ z∈D → oC .fst z∈D D∈C) public
```

</div>
</details>

<!--en-->
## Stability of internal injections

Under the description principle an internal injection is a stable proposition: a double negation of `InjL a b`{.Agda} already gives `InjL a b`{.Agda}. The chapters on cardinals use this where a case distinction on an existence statement would otherwise be needed, and where a search over a small presentation asks for small copies of a statement about injections, which stable resizing supplies once the statement is stable. The argument has two steps. The code `InjCode F a b`{.Agda} is stable clause by clause, and `InjL a b`{.Agda} is a sheaf existential over the constructible sets with this stable body, which `stable∃L`{.Agda} of the chapter on stages makes stable. The stable reading of the hierarchy supplies the stability of membership, and the propositionality of a nested dependent function is a library lemma.
<!--zh-->
## 内部单射的稳定性

在描述原理之下，内部单射是稳定命题：`InjL a b`{.Agda} 的双重否定已经给出 `InjL a b`{.Agda}。关于基数的各章在两处用到这一点：一处本来需要对一个存在陈述分情形讨论，另一处是在小呈现上的搜索要求关于单射的陈述有小副本，而陈述一旦稳定，稳定命题降级就提供这样的副本。论证分两步。编码 `InjCode F a b`{.Agda} 逐条款是稳定的，而 `InjL a b`{.Agda} 是可构造集合上以这个稳定命题为主体的层化存在量化，[层]{.term-ref #stage}一章的 `stable∃L`{.Agda} 使它稳定。累积层级的稳定读法提供成员关系的稳定性，嵌套依值函数的命题性则是库中的引理。
<!--ja-->
## 内部の単射の安定性

記述原理のもとでは、内部の単射は安定な命題である。`InjL a b`{.Agda} の二重否定からすでに `InjL a b`{.Agda} が得られる。基数を扱う章はこれを二か所で使う。一つは存在の主張について場合分けが必要になるはずの箇所であり、もう一つは小さな提示の上の探索が単射についての主張の小さな複製を求める箇所である。主張が安定であれば、安定命題リサイズがその複製を与える。議論は二段階からなる。符号 `InjCode F a b`{.Agda} は条項ごとに安定であり、`InjL a b`{.Agda} は、この安定な命題を本体とする構成可能集合上の層化存在量化なので、段階の章の `stable∃L`{.Agda} によって安定になる。累積階層の安定な読み方が帰属の安定性を与え、入れ子の依存関数の命題性はライブラリの補題である。
<!--/-->

```agda
private module SV = V.Description.Stable {ℓ}
open import Cubical.Foundations.HLevels using ( isPropΠ3 )
```

<!--en-->
**Lemma** (`isPropInjCode`{.Agda}) The type `InjCode F a b`{.Agda} is a proposition.
<!--zh-->
**引理** (`isPropInjCode`{.Agda}) 类型 `InjCode F a b`{.Agda} 是命题。
<!--ja-->
**補題** (`isPropInjCode`{.Agda}) 型 `InjCode F a b`{.Agda} は命題である。
<!--/-->

```agda
isPropInjCode : (F a b : S) → isProp (InjCode F a b)
```

<!--en-->
**Proof** The type is a nested product of four propositions. The first three clauses are satisfactions of formulas, which are proofs of truth values and hence propositions. The fourth is a dependent function whose values are membership propositions, so `isPropΠ3`{.Agda} applies. The combinator `isProp×`{.Agda} assembles the product.
<!--zh-->
**证明** 这个类型是四个命题的嵌套积。前三条条款是公式的满足关系，即真值的证明，因而是命题。第四条是取值为成员关系命题的依值函数，所以可用 `isPropΠ3`{.Agda}。组合子 `isProp×`{.Agda} 把积装配起来。
<!--ja-->
**証明** この型は四つの命題の入れ子の積である。最初の三つの条項は論理式の充足、すなわち真理値の証明なので命題である。四つ目は値が帰属の命題である依存関数なので、`isPropΠ3`{.Agda} が使える。結合子 `isProp×`{.Agda} が積を組み立てる。
<!--/-->

```agda
isPropInjCode F a b =
  isProp× (((F ∷ a ∷ []) ⊨ svAt zero) .fst .snd)
    (isProp× (((F ∷ a ∷ []) ⊨ domAt zero (suc zero)) .fst .snd)
      (isProp× (((F ∷ a ∷ []) ⊨ injAt zero) .fst .snd)
        (isPropΠ3 (λ _ y _ → (y .fst ∈ b .fst) .fst .snd))))
```

<!--en-->
**Lemma** (`stableInjCode`{.Agda}) Under the description principle, the code of an injection is stable.
<!--zh-->
**引理** (`stableInjCode`{.Agda}) 在描述原理之下，单射的编码是稳定的。
<!--ja-->
**補題** (`stableInjCode`{.Agda}) 記述原理のもとで、単射の符号は安定である。
<!--/-->

```agda
stableInjCode : (F a b : S) → ((InjCode F a b → ⊥₀) → ⊥₀) → InjCode F a b
```

<!--en-->
**Proof** A double negation of a conjunction gives a double negation of each clause. The three satisfactions are then stable by `stable⊨`{.Agda}, the stability of satisfaction in the constructible universe. The range clause concludes a membership, which is stable by `SV.stable∈`{.Agda}.
<!--zh-->
**证明** 合取的双重否定给出每个条款的双重否定。三个满足关系于是由 `stable⊨`{.Agda}，即可构造宇宙中满足关系的稳定性，得到。值域条款的结论是成员关系，它由 `SV.stable∈`{.Agda} 是稳定的。
<!--ja-->
**証明** 連言の二重否定から各条項の二重否定が得られる。三つの充足は、構成可能宇宙での充足関係の安定性 `stable⊨`{.Agda} により得られる。値域の条項の結論は帰属であり、`SV.stable∈`{.Agda} により安定である。
<!--/-->

```agda
stableInjCode F a b nn =
    stable⊨ (svAt zero) (F ∷ a ∷ []) (λ k → nn λ c → k (c .fst))
  , stable⊨ (domAt zero (suc zero)) (F ∷ a ∷ []) (λ k → nn λ c → k (c .snd .fst))
  , stable⊨ (injAt zero) (F ∷ a ∷ []) (λ k → nn λ c → k (c .snd .snd .fst))
  , λ x y m → SV.stable∈ (y .fst) (b .fst) λ k → nn λ c → k (c .snd .snd .snd x y m)
```

<!--en-->
**Construction** (`InjCodeΩ`{.Agda}) The code of an injection as a truth value of `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}: it is a proposition by `isPropInjCode`{.Agda}, and it is null because it is stable (`stable→null`{.Agda}).
<!--zh-->
**构造** (`InjCodeΩ`{.Agda}) 单射的编码作为 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的真值：由 `isPropInjCode`{.Agda} 它是命题，又因为它稳定，所以是零化的 (`stable→null`{.Agda})。
<!--ja-->
**構成** (`InjCodeΩ`{.Agda}) 単射の符号を `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の真理値としたもの。`isPropInjCode`{.Agda} により命題であり、安定なので零化命題である (`stable→null`{.Agda})。
<!--/-->

```agda
InjCodeΩ : (F a b : S) → hProp♯ ℓ (ℓ-suc ℓ)
InjCodeΩ F a b = (InjCode F a b , isPropInjCode F a b)
               , stable→null ℓ (InjCode F a b , isPropInjCode F a b) (stableInjCode F a b)
```

<!--en-->
**Theorem** (`stableInjL`{.Agda}) Under the description principle, an internal injection is stable: a double negation of `InjL a b`{.Agda} gives `InjL a b`{.Agda}.
<!--zh-->
**定理** (`stableInjL`{.Agda}) 在描述原理之下，内部单射是稳定的：`InjL a b`{.Agda} 的双重否定给出 `InjL a b`{.Agda}。
<!--ja-->
**定理** (`stableInjL`{.Agda}) 記述原理のもとで、内部の単射は安定である。`InjL a b`{.Agda} の二重否定から `InjL a b`{.Agda} が得られる。
<!--/-->

```agda
stableInjL : (a b : S) → ((InjL a b → ⊥₀) → ⊥₀) → InjL a b
```

<!--en-->
**Proof** The internal injection is the sheaf existential of `InjCodeΩ`{.Agda} over the constructible sets, so `stable∃L`{.Agda} applies with the stability `stableInjCode`{.Agda}.
<!--zh-->
**证明** 内部单射就是 `InjCodeΩ`{.Agda} 在可构造集合上的层化存在量化，所以 `stable∃L`{.Agda} 连同稳定性 `stableInjCode`{.Agda} 即可应用。
<!--ja-->
**証明** 内部の単射は、構成可能集合上での `InjCodeΩ`{.Agda} の層化存在量化なので、安定性 `stableInjCode`{.Agda} とともに `stable∃L`{.Agda} が使える。
<!--/-->

```agda
stableInjL a b = stable∃L ds (λ F → InjCodeΩ F a b) (λ F → stableInjCode F a b)
```

<!--en-->
## Recap

The chapter builds coded injections inside `L` and proves a finite exclusion. A graph is carved by separation from a common bound: `StageBound`{.Agda} bounds any small family by one stage, `PairBound`{.Agda} applies it to the pairs of two presentations, and `Relation`{.Agda} separates a relation from that bound for a predicate and a formula that read each other, with separation for an arbitrary formula consuming the description principle. Composition `Comp`{.Agda} builds the composite graph `K`{.Agda} through the linking relation `Chain`{.Agda}, verifies single-valuedness, exact domain, injectivity and the range clause, and `injl-trans`{.Agda} lifts it to `InjL`{.Agda}. An inclusion is coded by the identity graph `InclGraph`{.Agda}, which `inclusion-coded`{.Agda} and `OrdIncl`{.Agda} lift and specialize. The finite exclusion shows that no injection exists from `ω`{.Agda} into the square of a finite ordinal (`no-inj-finite-ω`{.Agda}, `finite-excl-ω`{.Agda}): a member of `ω`{.Agda} is a numeral in the weak sense, and the abstract chase reduces any such injection to a forbidden injection from a larger finite set into a smaller one. Finally, under the description principle an internal injection is stable (`stableInjL`{.Agda}), because its code is stable clause by clause (`stableInjCode`{.Agda}) and `stable∃L`{.Agda} carries the stability through the sheaf existential. Thus cardinal bounds can be built and compared entirely through graphs living inside `L`.
<!--zh-->
## 小结

本章在 `L` 内部构造编码单射，并证明一个有限排除结论。图是从共同的界中用分离雕出的：`StageBound`{.Agda} 用一个[层]{.term-ref #stage}界住任意小族，`PairBound`{.Agda} 把它用于两个呈现的有序对，`Relation`{.Agda} 为互相对读的谓词和公式，从这个界中分离出一个关系，对任意公式的分离要用到描述原理。复合 `Comp`{.Agda} 通过连接关系 `Chain`{.Agda} 构造复合图 `K`{.Agda}，验证单值性、定义域恰当、单射性和值域条款，`injl-trans`{.Agda} 再把它提升到 `InjL`{.Agda}。包含由恒等图 `InclGraph`{.Agda} 编码，`inclusion-coded`{.Agda} 与 `OrdIncl`{.Agda} 对它作提升与特化。有限排除结论说明不存在从 `ω`{.Agda} 到有限序数之平方的单射 (`no-inj-finite-ω`{.Agda}、`finite-excl-ω`{.Agda})：`ω`{.Agda} 的成员在弱的意义下是数码，抽象的追逐把任何这样的单射化为一个从较大有限集到较小有限集的被禁止的单射。最后，在描述原理之下内部单射是稳定的 (`stableInjL`{.Agda})，因为它的编码逐条款稳定 (`stableInjCode`{.Agda})，而 `stable∃L`{.Agda} 把稳定性带过层化存在量化。因此基数的界可以完全通过存在于 `L` 内部的图来构造和比较。
<!--ja-->
## まとめ

本章は `L` の内部で符号化された単射を作り、有限の排除を証明する。グラフは共通の上界から分出で切り出される。`StageBound`{.Agda} は小さな族を一つの[段階]{.term-ref #stage}で抑え、`PairBound`{.Agda} はそれを二つの提示の対に適用し、`Relation`{.Agda} は互いに読み合う述語と論理式について、その上界から関係を分出する。任意の論理式についての分出は記述原理を使う。合成 `Comp`{.Agda} は結びの関係 `Chain`{.Agda} を通して合成のグラフ `K`{.Agda} を作り、一価性、定義域が正確であること、単射性、値域の条項を検証し、`injl-trans`{.Agda} がそれを `InjL`{.Agda} へ持ち上げる。包含は恒等グラフ `InclGraph`{.Agda} で符号化され、`inclusion-coded`{.Agda} と `OrdIncl`{.Agda} がそれを持ち上げ、特化する。有限の排除は、`ω`{.Agda} から有限順序数の平方への単射が存在しないこと (`no-inj-finite-ω`{.Agda}、`finite-excl-ω`{.Agda}) を示す。`ω`{.Agda} の要素は弱い意味で数項であり、抽象的な追跡は、そのような単射を、より大きな有限集合からより小さな有限集合への禁じられた単射に帰着させる。最後に、記述原理のもとで内部の単射は安定である (`stableInjL`{.Agda})。その符号は条項ごとに安定であり (`stableInjCode`{.Agda})、`stable∃L`{.Agda} が安定性を層化存在量化の先へ運ぶからである。こうして基数の上界は、`L` の内部にあるグラフだけを通して作り、比べられる。
<!--/-->
