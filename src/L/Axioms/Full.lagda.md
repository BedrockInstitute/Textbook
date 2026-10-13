```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Separation and replacement, in full
<!--zh-->
# 完整的分离与替换
<!--ja-->
# 完全な分出公理と置換公理
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter proves separation and replacement in the constructible universe for arbitrary first-order formulas (`hasSeparationL`{.Agda}, `hasReplacementL`{.Agda}). Separation relativizes the formula to a stage obtained by reflection, which makes its quantifiers bounded and reduces it to the bounded case; replacement places the image of a functional relation in a stage and then separates it. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章在可构造宇宙中，对任意一阶公式证明分离与替换 (`hasSeparationL`{.Agda}、`hasReplacementL`{.Agda})。分离把公式相对化到由反射得到的某一[层]{.term-ref #stage}，使其量词有界，从而归结为有界的情形；替换则先把函数式关系的像放入某一[层]{.term-ref #stage}，再对它作分离。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は構成可能宇宙において、任意の一階論理式に対する分出と置換を証明する (`hasSeparationL`{.Agda}、`hasReplacementL`{.Agda})。分出は論理式を、反映によって得られる段階へ相対化して量化子を有界にし、有界な場合に帰着させる。置換は関数的な関係の像をある段階に入れ、そのうえで分出する。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Axioms.Full {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( hProp♯; ⟨_⟩♯; hProp♯≡; ∣_∣♯; rec♯; map♯; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( con; Formula; ∃̇∈ )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
open import FOL.Manipulation.Relativization using ( relativize; Δ₀-relativize )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; Lset; Lset-trans; Lset-mono; _⊨_ )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem )
open import L.Axioms.Separation {ℓ} Ω♯r using ( module FunctionalImage; separateΔ₀ )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS )
open import L.FormulaReflection {ℓ} ds Ω♯r using ( mkReflect )
```

<!--en-->
## The setting

Separation and replacement are the two axiom schemas of the theory, and their instances are indexed by formulas. We state them in the constructible structure `𝒮ʟ`{.Agda}, whose carrier `S`{.Agda} consists of the constructible sets and whose membership `_∈ˢ_`{.Agda} takes values in the null propositions. The statements use `SetOf Q`{.Agda}, the type of sets whose members are exactly the elements satisfying `Q`{.Agda}, from the vocabulary `ModelL`{.Agda} of a set-theoretic structure. The axiom for a class `Q`{.Agda} is the contractibility of `SetOf Q`{.Agda}.
<!--zh-->
## 设置

分离与替换是理论中的两个公理模式，其实例由公式编号。我们在可构造结构 `𝒮ʟ`{.Agda} 中陈述它们，其载体 `S`{.Agda} 由可构造集合组成，成员关系 `_∈ˢ_`{.Agda} 取值于零化命题。陈述用到集合论结构的词汇 `ModelL`{.Agda} 中的 `SetOf Q`{.Agda}，即元素恰是满足 `Q`{.Agda} 者的集合所成的类型。类 `Q`{.Agda} 对应的公理是 `SetOf Q`{.Agda} 的可缩性。
<!--ja-->
## 設定

分出と置換は理論の二つの公理図式であり、その実例は論理式で添字付けられる。これらを構成可能構造 `𝒮ʟ`{.Agda} の中で述べる。その台 `S`{.Agda} は構成可能集合からなり、帰属関係 `_∈ˢ_`{.Agda} は零化命題に値をとる。主張には、集合論的構造の語彙 `ModelL`{.Agda} の `SetOf Q`{.Agda}、すなわち `Q`{.Agda} を満たす要素だけを要素とする集合の型を使う。クラス `Q`{.Agda} に対する公理は `SetOf Q`{.Agda} の可縮性である。
<!--/-->

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
Formulas are interpreted in `𝒮ʟ`{.Agda} by the satisfaction relation `γ ⊨ φ`{.Agda} that `L.Constructible`{.Agda} obtains from the absoluteness machinery and shares with every later chapter. The module `Ren`{.Agda} provides the renaming theorem for this structure, which we use to exchange two variables of a formula.
<!--zh-->
公式在 `𝒮ʟ`{.Agda} 中由满足关系 `γ ⊨ φ`{.Agda} 解释，这个关系由 `L.Constructible`{.Agda} 从绝对性设施得到，并为后续各章共用。模块 `Ren`{.Agda} 为这个结构提供改名定理，我们用它交换公式的两个变元。
<!--ja-->
論理式は、充足関係 `γ ⊨ φ`{.Agda} によって `𝒮ʟ`{.Agda} の中で解釈される。この関係は `L.Constructible`{.Agda} が絶対性の仕組みから作り、後の章と共有するものである。モジュール `Ren`{.Agda} はこの構造に対する改名定理を提供し、これを論理式の二つの変数を入れ替えるために使う。
<!--/-->

```agda
module ModelL = FOL.ZFModel 𝒮ʟ sheafTruth
open ModelL using ( SetOf )
module Ren = Sat 𝒮ʟ id
```

<!--en-->
## Two auxiliary facts

A member of a member of a stage lies in the stage, because stages are transitive. This is `Lset-trans`{.Agda}, which we use below under the name `transIn`{.Agda}.
<!--zh-->
## 两个辅助事实

[层]{.term-ref #stage}的元素的元素仍属于该[层]{.term-ref #stage}，因为[层]{.term-ref #stage}是传递的。这就是 `Lset-trans`{.Agda}，下面以名字 `transIn`{.Agda} 使用它。
<!--ja-->
## 二つの補助的な事実

段階は推移的なので、段階の要素の要素はその段階に属する。これが `Lset-trans`{.Agda} であり、以下では名前 `transIn`{.Agda} で使う。
<!--/-->

```agda
private
  transIn : (β : V♯) {x y : V♯} → x ∈ᵗ y → y ∈ᵗ Lset β → x ∈ᵗ Lset β
  transIn β = Lset-trans β
```

<!--en-->
The second fact concerns replacement. A formula with two free variables in the replacement schema reads its environment as `y ∷ x ∷ []`{.Agda}, with the value first and the argument second. The image of `a`{.Agda} will be described by a bounded existential quantifier over the arguments, and in its body the quantified argument occupies the first position. We therefore exchange the two variable positions. The map `swap`{.Agda} on `Fin 2`{.Agda} is this exchange.
<!--zh-->
第二个事实与替换有关。替换模式中带两个自由变元的公式按 `y ∷ x ∷ []`{.Agda} 读取环境，先是值，后是自变元。`a`{.Agda} 的像将由对自变元的有界存在量词描述，而在其主体中，被量化的自变元占据第一个位置。因此我们交换两个变元位置。`Fin 2`{.Agda} 上的映射 `swap`{.Agda} 就是这一交换。
<!--ja-->
二つ目の事実は置換に関わる。置換図式で自由変数を二つもつ論理式は、環境を `y ∷ x ∷ []`{.Agda} と読み、値が先で引数が後である。`a`{.Agda} の像は引数にわたる有界存在量化子で記述され、その本体では量化された引数が最初の位置を占める。そこで二つの変数位置を入れ替える。`Fin 2`{.Agda} 上の写像 `swap`{.Agda} がこの入れ替えである。
<!--/-->

```agda
  swap : Fin 2 → Fin 2
  swap zero    = suc zero
  swap (suc _) = zero
```

<!--en-->
Renaming a formula along `swap`{.Agda} gives the formula `swapFo φ`{.Agda} with the two variables exchanged.
<!--zh-->
沿 `swap`{.Agda} 对公式改名，得到交换了两个变元的公式 `swapFo φ`{.Agda}。
<!--ja-->
論理式を `swap`{.Agda} に沿って改名すると、二つの変数を入れ替えた論理式 `swapFo φ`{.Agda} が得られる。
<!--/-->

```agda
  swapFo : Formula S 2 → Formula S 2
  swapFo = renameFo swap
```

<!--en-->
The environments `x ∷ z ∷ []`{.Agda} and `z ∷ x ∷ []`{.Agda} agree along `swap`{.Agda}: each position of the first holds the value that the other holds at the exchanged position, and both cases are `refl`{.Agda}.
<!--zh-->
环境 `x ∷ z ∷ []`{.Agda} 与 `z ∷ x ∷ []`{.Agda} 沿 `swap`{.Agda} 相符：前者的每个位置所取的值，正是后者在交换后的位置所取的值，两种情形都是 `refl`{.Agda}。
<!--ja-->
環境 `x ∷ z ∷ []`{.Agda} と `z ∷ x ∷ []`{.Agda} は `swap`{.Agda} に沿って一致する。一つ目の環境の各位置の値は、二つ目の環境の入れ替えた位置の値であり、どちらの場合も `refl`{.Agda} である。
<!--/-->

```agda
  swapAgrees : (x z : S) → Ren.Agrees swap (x ∷ z ∷ []) (z ∷ x ∷ [])
  swapAgrees x z zero       = refl
  swapAgrees x z (suc zero) = refl
```

<!--en-->
**Lemma** (`⊨-swap`{.Agda}) The swapped formula is satisfied at `x ∷ z ∷ []`{.Agda} exactly when the original formula is satisfied at `z ∷ x ∷ []`{.Agda}. This is the renaming theorem `Ren.⊨-rename`{.Agda} for the two agreeing environments.
<!--zh-->
**引理** (`⊨-swap`{.Agda}) 交换后的公式在 `x ∷ z ∷ []`{.Agda} 处被满足，当且仅当原公式在 `z ∷ x ∷ []`{.Agda} 处被满足。这是改名定理 `Ren.⊨-rename`{.Agda} 对两个相符环境的应用。
<!--ja-->
**補題** (`⊨-swap`{.Agda}) 入れ替えた論理式が `x ∷ z ∷ []`{.Agda} で充足されることは、元の論理式が `z ∷ x ∷ []`{.Agda} で充足されることと同値である。これは二つの一致する環境に対する改名定理 `Ren.⊨-rename`{.Agda} である。
<!--/-->

```agda
  ⊨-swap : (φ : Formula S 2) (x z : S)
         → ((x ∷ z ∷ []) ⊨ swapFo φ) ≡ ((z ∷ x ∷ []) ⊨ φ)
  ⊨-swap φ x z = Ren.⊨-rename swap φ (x ∷ z ∷ []) (z ∷ x ∷ []) (swapAgrees x z)
```

<!--en-->
## Separation

Bounded separation, `separateΔ₀`{.Agda}, handles formulas whose quantifiers are all bounded. An arbitrary formula `φ`{.Agda} may quantify over the whole constructible universe, so it is not of that kind. Reflection supplies a stage `Lset β`{.Agda} such that, for parameters in the stage, `φ`{.Agda} holds in the universe exactly when its relativization to `Lset β`{.Agda} holds. The relativized formula is bounded, and since the source set `a`{.Agda} lies in the stage, which is transitive, all candidates for membership lie in the stage as well. Separating by the relativized formula therefore separates by `φ`{.Agda}.

**Theorem** (`hasSeparationL`{.Agda}) For every constructible set `a`{.Agda} and every formula `φ`{.Agda} with one free variable, there is exactly one constructible set whose members are the elements of `a`{.Agda} that satisfy `φ`{.Agda}.
<!--zh-->
## 分离

有界分离 `separateΔ₀`{.Agda} 处理量词全部有界的公式。任意公式 `φ`{.Agda} 可以对整个可构造宇宙作量化，所以不属于这一类。反射给出一个[层]{.term-ref #stage} `Lset β`{.Agda}，对该[层]{.term-ref #stage}中的参数，`φ`{.Agda} 在宇宙中成立，当且仅当它相对化到 `Lset β`{.Agda} 后成立。相对化后的公式是有界的；又因为源集合 `a`{.Agda} 属于这个[层]{.term-ref #stage}，而[层]{.term-ref #stage}是传递的，所以所有可能成为元素的对象也都在该[层]{.term-ref #stage}中。因此用相对化后的公式作分离，就是用 `φ`{.Agda} 作分离。

**定理** (`hasSeparationL`{.Agda}) 对每个可构造集合 `a`{.Agda} 和带一个自由变元的每个公式 `φ`{.Agda}，恰有一个可构造集合，其元素是 `a`{.Agda} 中满足 `φ`{.Agda} 的元素。
<!--ja-->
## 分出

有界な分出 `separateΔ₀`{.Agda} は、量化子がすべて有界な論理式を扱う。任意の論理式 `φ`{.Agda} は構成可能宇宙全体にわたって量化しうるので、その種類ではない。反映は段階 `Lset β`{.Agda} を与え、この段階のパラメータについて、`φ`{.Agda} が宇宙で成り立つことと、`Lset β`{.Agda} への相対化が成り立つことが同値になる。相対化した論理式は有界であり、元の集合 `a`{.Agda} はこの段階に属し、段階は推移的なので、要素になりうるものはすべてこの段階にある。したがって相対化した論理式による分出は、`φ`{.Agda} による分出にほかならない。

**定理** (`hasSeparationL`{.Agda}) 任意の構成可能集合 `a`{.Agda} と、自由変数を一つもつ任意の論理式 `φ`{.Agda} に対して、`a`{.Agda} の要素のうち `φ`{.Agda} を満たすものをちょうど要素とする構成可能集合がただ一つ存在する。
<!--/-->

```agda
hasSeparationL : (a : S) (φ : Formula S 1)
               → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
```

<!--en-->
**Proof** Write `c`{.Agda} for the constructible set `Lset β`{.Agda}, where `β`{.Agda} is the stage obtained by reflection below. The relativization `relativize c φ`{.Agda} is bounded by `Δ₀-relativize`{.Agda}, so `separateΔ₀`{.Agda} separates from `a`{.Agda} by it. It remains to show that the class defined by `relativize c φ`{.Agda} equals the class defined by `φ`{.Agda}, which is the equality `Q≡`{.Agda}, and to transport along its inverse.
<!--zh-->
**证明** 记 `c`{.Agda} 为可构造集合 `Lset β`{.Agda}，其中 `β`{.Agda} 是下面由反射得到的[层]{.term-ref #stage}。`Δ₀-relativize`{.Agda} 说明 `relativize c φ`{.Agda} 是有界的，所以 `separateΔ₀`{.Agda} 可用它从 `a`{.Agda} 中分离。剩下要证明由 `relativize c φ`{.Agda} 定义的类等于由 `φ`{.Agda} 定义的类，这就是等式 `Q≡`{.Agda}，然后沿它的逆传输。
<!--ja-->
**証明** 以下で反映によって得られる段階を `β`{.Agda} とし、構成可能集合 `Lset β`{.Agda} を `c`{.Agda} と書く。`Δ₀-relativize`{.Agda} により `relativize c φ`{.Agda} は有界なので、`separateΔ₀`{.Agda} がこれによって `a`{.Agda} から分出する。あとは `relativize c φ`{.Agda} が定めるクラスと `φ`{.Agda} が定めるクラスが等しいこと、すなわち等式 `Q≡`{.Agda} を示し、その逆に沿って輸送すればよい。
<!--/-->

```agda
hasSeparationL a φ =
  subst (λ Q → isContr (SetOf Q)) (sym Q≡)
    (separateΔ₀ a (relativize c φ) (Δ₀-relativize c φ))
  where
```

<!--en-->
The set `a`{.Agda} is constructible, so it has a least stage, whose index we call `sa`{.Agda}.
<!--zh-->
集合 `a`{.Agda} 是可构造的，所以它有最小的[层]{.term-ref #stage}，其索引记作 `sa`{.Agda}。
<!--ja-->
集合 `a`{.Agda} は構成可能なので最小の段階をもち、その添字を `sa`{.Agda} と呼ぶ。
<!--/-->

```agda
  sa : V♯
  sa = stage (a .fst) (a .snd)
```

<!--en-->
Reflection applied to `φ`{.Agda} and the ordinal `sa`{.Agda} gives the data `R`{.Agda}. Its components are an ordinal `β`{.Agda} with `sa ∈ᵗ β`{.Agda}, and for every environment `γ`{.Agda} with entries in `Lset β`{.Agda} the equality of the satisfaction of `φ`{.Agda} and of its relativization to `Lset β`{.Agda}.
<!--zh-->
对 `φ`{.Agda} 与序数 `sa`{.Agda} 应用反射，得到数据 `R`{.Agda}。它的分量是满足 `sa ∈ᵗ β`{.Agda} 的序数 `β`{.Agda}，以及对每个元素都在 `Lset β`{.Agda} 中的环境 `γ`{.Agda}，`φ`{.Agda} 的满足与它相对化到 `Lset β`{.Agda} 后的满足相等。
<!--ja-->
`φ`{.Agda} と順序数 `sa`{.Agda} に反映を適用すると、データ `R`{.Agda} が得られる。その成分は、`sa ∈ᵗ β`{.Agda} を満たす順序数 `β`{.Agda} と、成分がすべて `Lset β`{.Agda} にある各環境 `γ`{.Agda} について、`φ`{.Agda} の充足とそれを `Lset β`{.Agda} へ相対化したものの充足が等しいという主張である。
<!--/-->

```agda
  R : Σ[ β ∶ V♯ ] Σ[ oβ ∶ _ ] ((sa ∈ᵗ β) × _)
  R = mkReflect φ sa (stage-ord (a .fst) (a .snd))
```

<!--en-->
We name the ordinal `β`{.Agda} and the constructible set `c`{.Agda}, which is the stage `Lset β`{.Agda} packaged with the ordinal certificate by `LsetS`{.Agda}.
<!--zh-->
我们给序数命名为 `β`{.Agda}，并把[层]{.term-ref #stage} `Lset β`{.Agda} 连同序数证书经 `LsetS`{.Agda} 打包为可构造集合 `c`{.Agda}。
<!--ja-->
順序数に `β`{.Agda} と名付け、段階 `Lset β`{.Agda} を順序数の証明書とともに `LsetS`{.Agda} で包んだ構成可能集合を `c`{.Agda} とする。
<!--/-->

```agda
  β : V♯
  β = R .fst
  c : S
  c = LsetS β (R .snd .fst)
```

<!--en-->
The stage index `sa`{.Agda} lies below `β`{.Agda}, and `a`{.Agda} lies in `Lset sa`{.Agda} by `stage-mem`{.Agda}. Stages increase along membership by `Lset-mono`{.Agda}, so `a`{.Agda} is a member of `Lset β`{.Agda}.
<!--zh-->
层索引 `sa`{.Agda} 属于 `β`{.Agda}，而 `stage-mem`{.Agda} 说明 `a`{.Agda} 属于 `Lset sa`{.Agda}。[层]{.term-ref #stage}沿成员关系递增，这是 `Lset-mono`{.Agda}，所以 `a`{.Agda} 是 `Lset β`{.Agda} 的元素。
<!--ja-->
段階の添字 `sa`{.Agda} は `β`{.Agda} に属し、`stage-mem`{.Agda} により `a`{.Agda} は `Lset sa`{.Agda} に属する。段階は帰属に沿って増大するので、`Lset-mono`{.Agda} により `a`{.Agda} は `Lset β`{.Agda} の要素である。
<!--/-->

```agda
  fa∈β : a .fst ∈ᵗ Lset β
  fa∈β = Lset-mono {α = β} {β = sa} (R .snd .snd .fst) (stage-mem (a .fst) (a .snd))
```

<!--en-->
Let `x`{.Agda} be an element of `a`{.Agda}. By `transIn`{.Agda}, `x`{.Agda} belongs to `Lset β`{.Agda}, so the environment `x ∷ []`{.Agda} has all its entries in the stage, and the reflection property applies to it. The one-entry environment is completed by `tt*`{.Agda}, the trivial condition on the empty tail. This gives the equality of the satisfaction of `φ`{.Agda} and of `relativize c φ`{.Agda} at `x`{.Agda}, for every element `x`{.Agda} of `a`{.Agda}.
<!--zh-->
设 `x`{.Agda} 是 `a`{.Agda} 的元素。由 `transIn`{.Agda}，`x`{.Agda} 属于 `Lset β`{.Agda}，所以环境 `x ∷ []`{.Agda} 的所有分量都在该[层]{.term-ref #stage}中，反射性质适用于它；这个只有一个分量的环境以 `tt*`{.Agda} 补全，它是空尾部上的平凡条件。这样，对 `a`{.Agda} 的每个元素 `x`{.Agda}，便得到 `φ`{.Agda} 与 `relativize c φ`{.Agda} 在 `x`{.Agda} 处的满足相等。
<!--ja-->
`x`{.Agda} を `a`{.Agda} の要素とする。`transIn`{.Agda} により `x`{.Agda} は `Lset β`{.Agda} に属するので、環境 `x ∷ []`{.Agda} の成分はすべてこの段階にあり、反映の性質が適用できる。成分が一つの環境は、空の尾部に対する自明な条件 `tt*`{.Agda} で完成する。こうして `a`{.Agda} のすべての要素 `x`{.Agda} について、`φ`{.Agda} と `relativize c φ`{.Agda} の `x`{.Agda} での充足が等しいことが得られる。
<!--/-->

```agda
  bridge : (x : S) → ⟨ x ∈ˢ a ⟩♯ → ((x ∷ []) ⊨ φ) ≡ ((x ∷ []) ⊨ relativize c φ)
  bridge x x∈a = R .snd .snd .snd (x ∷ []) (transIn β x∈a fa∈β , tt*)
```

<!--en-->
The two classes both have the form "belongs to `a`{.Agda} and satisfies a formula". Function extensionality and `hProp♯≡`{.Agda} reduce their equality to two implications at each `x`{.Agda}. In both the first component, the membership in `a`{.Agda}, is kept, and the second is transported along `bridge x`{.Agda} forward or backward.
<!--zh-->
两个类的形式相同：「属于 `a`{.Agda} 且满足某个公式」。函数外延性与 `hProp♯≡`{.Agda} 把它们的相等化为每个 `x`{.Agda} 处的两个蕴涵。在两个蕴涵中，第一分量，即属于 `a`{.Agda}，保持不变，第二分量沿 `bridge x`{.Agda} 正向或反向传输。
<!--ja-->
二つのクラスはどちらも「`a`{.Agda} に属し、ある論理式を満たす」という形をしている。関数外延性と `hProp♯≡`{.Agda} により、それらの等式は各 `x`{.Agda} での二つの含意に帰着する。どちらでも第一成分、つまり `a`{.Agda} への所属は保たれ、第二成分は `bridge x`{.Agda} に沿って順方向または逆方向に輸送される。
<!--/-->

```agda
  Q≡ : (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))
     ≡ (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ relativize c φ))
  Q≡ = funExt (λ x → hProp♯≡
    (λ h → h .fst , subst ⟨_⟩♯ (bridge x (h .fst)) (h .snd))
    (λ h → h .fst , subst ⟨_⟩♯ (sym (bridge x (h .fst))) (h .snd)))
```

<!--en-->
## Replacement

Replacement asks for the image of a set `a`{.Agda} under a functional formula `φ`{.Agda}, the formula having the value `y`{.Agda} in its first variable and the argument `x`{.Agda} in its second. The image is a set because all its elements lie in one stage. The module `FunctionalImage`{.Agda} of the chapter on bounded separation finds this stage for an arbitrary relation `R`{.Agda} that is functional on `a`{.Agda}, that is, for which each `x`{.Agda} in `a`{.Agda} has a contractible type of related values. The module `Images`{.Agda} instantiates it with `R x y`{.Agda} the satisfaction of `φ`{.Agda} at `y ∷ x ∷ []`{.Agda}, and re-exports the result, so that the stage index `βimg`{.Agda}, its ordinal certificate `βimg-ord`{.Agda}, and the containment `range∈βimg`{.Agda} of every related value in `Lset βimg`{.Agda} become available.
<!--zh-->
## 替换

替换要求：对集合 `a`{.Agda} 与函数性公式 `φ`{.Agda}，给出 `a`{.Agda} 的像；其中公式 `φ`{.Agda} 的第一个变元是值 `y`{.Agda}，第二个变元是自变元 `x`{.Agda}。像之所以是集合，是因为它的所有元素落在同一个[层]{.term-ref #stage}中。有界分离一章的模块 `FunctionalImage`{.Agda} 对在 `a`{.Agda} 上函数性的任意关系 `R`{.Agda} 找到这个[层]{.term-ref #stage}，所谓函数性，是指 `a`{.Agda} 的每个 `x`{.Agda} 都有一个可缩的相关值类型。模块 `Images`{.Agda} 取 `R x y`{.Agda} 为 `φ`{.Agda} 在 `y ∷ x ∷ []`{.Agda} 处的满足，并重新导出其结果，于是层索引 `βimg`{.Agda}、它的序数证书 `βimg-ord`{.Agda}，以及每个相关值都属于 `Lset βimg`{.Agda} 这一事实 `range∈βimg`{.Agda} 都可使用。
<!--ja-->
## 置換

置換は、集合 `a`{.Agda} と関数的な論理式 `φ`{.Agda} に対して `a`{.Agda} の像を与えることを求める。ここで `φ`{.Agda} の第一の変数が値 `y`{.Agda}、第二の変数が引数 `x`{.Agda} である。像が集合になるのは、そのすべての要素が一つの段階にあるからである。有界な分出の章のモジュール `FunctionalImage`{.Agda} は、`a`{.Agda} 上で関数的な任意の関係 `R`{.Agda}、すなわち `a`{.Agda} の各 `x`{.Agda} に対して関係する値の型が可縮であるような関係について、この段階を見つける。モジュール `Images`{.Agda} は `R x y`{.Agda} を `φ`{.Agda} の `y ∷ x ∷ []`{.Agda} での充足として実例化し、その結果を再公開する。これにより、段階の添字 `βimg`{.Agda}、その順序数の証明書 `βimg-ord`{.Agda}、関係するすべての値が `Lset βimg`{.Agda} に属するという `range∈βimg`{.Agda} が使えるようになる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Images (a : S) (φ : Formula S 2)
              (fc : (x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open FunctionalImage a (λ x y → (y ∷ x ∷ []) ⊨ φ) fc public
```

</div>
</details>

<!--en-->
**Theorem** (`hasReplacementL`{.Agda}) For every constructible set `a`{.Agda} and every formula `φ`{.Agda} with two free variables that is functional on `a`{.Agda}, there is exactly one constructible set whose members are the values `y`{.Agda} such that `φ`{.Agda} holds at `y ∷ x ∷ []`{.Agda} for some `x`{.Agda} in `a`{.Agda}.
<!--zh-->
**定理** (`hasReplacementL`{.Agda}) 对每个可构造集合 `a`{.Agda} 和在 `a`{.Agda} 上函数性的带两个自由变元的每个公式 `φ`{.Agda}，恰有一个可构造集合，其元素是使得 `φ`{.Agda} 在 `y ∷ x ∷ []`{.Agda} 处对 `a`{.Agda} 中某个 `x`{.Agda} 成立的那些值 `y`{.Agda}。
<!--ja-->
**定理** (`hasReplacementL`{.Agda}) 任意の構成可能集合 `a`{.Agda} と、`a`{.Agda} 上で関数的で自由変数を二つもつ任意の論理式 `φ`{.Agda} に対して、`a`{.Agda} のある `x`{.Agda} について `φ`{.Agda} が `y ∷ x ∷ []`{.Agda} で成り立つような値 `y`{.Agda} をちょうど要素とする構成可能集合がただ一つ存在する。
<!--/-->

```agda
opaque
  hasReplacementL : (a : S) (φ : Formula S 2)
                  → ((x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯))
                  → isContr (SetOf (λ y → ∃̃[ x ∶ S ] (x ∈ˢ a) ∧̃ ((y ∷ x ∷ []) ⊨ φ)))
```

<!--en-->
**Proof** The image lies in the stage `Lset βimg`{.Agda}, so it equals the class of the elements of this stage that satisfy the formula "some element of `a`{.Agda} is related to me". Full separation, proved above, separates this class from the constructible set `LsetS βimg βimg-ord`{.Agda}. The equality of the two classes is `Q≡`{.Agda} below, and we transport along its inverse.
<!--zh-->
**证明** 像落在[层]{.term-ref #stage} `Lset βimg`{.Agda} 中，所以它等于该[层]{.term-ref #stage}中满足公式「`a`{.Agda} 中有某个元素与我相关」的元素所成的类。上面证明的完整分离从可构造集合 `LsetS βimg βimg-ord`{.Agda} 中分离出这个类。两个类的相等是下面的 `Q≡`{.Agda}，我们沿它的逆传输。
<!--ja-->
**証明** 像は段階 `Lset βimg`{.Agda} に属するので、この段階の要素のうち、論理式「`a`{.Agda} のある要素が自分と関係する」を満たすものからなるクラスに等しい。上で証明した完全な分出が、構成可能集合 `LsetS βimg βimg-ord`{.Agda} からこのクラスを分出する。二つのクラスの等式が以下の `Q≡`{.Agda} であり、その逆に沿って輸送する。
<!--/-->

```agda
  hasReplacementL a φ fc =
    subst (λ Q → isContr (SetOf Q)) (sym Q≡)
      (hasSeparationL (LsetS βimg βimg-ord) imageFo)
    where
```

<!--en-->
Opening `Images`{.Agda} for these data brings `βimg`{.Agda}, `βimg-ord`{.Agda} and `range∈βimg`{.Agda} into scope.
<!--zh-->
为这些数据打开 `Images`{.Agda}，就把 `βimg`{.Agda}、`βimg-ord`{.Agda} 与 `range∈βimg`{.Agda} 引入作用域。
<!--ja-->
これらのデータに対して `Images`{.Agda} を開くと、`βimg`{.Agda}、`βimg-ord`{.Agda}、`range∈βimg`{.Agda} が使えるようになる。
<!--/-->

```agda
    open Images a φ fc
```

<!--en-->
The class `Image`{.Agda} assigns to `y`{.Agda} the truth value that some `x`{.Agda} in `a`{.Agda} is related to it by `φ`{.Agda}, the sheaf existential of the conjunction of the two conditions.
<!--zh-->
类 `Image`{.Agda} 给 `y`{.Agda} 指派的真值是：`a`{.Agda} 中某个 `x`{.Agda} 通过 `φ`{.Agda} 与它相关；这是两个条件之合取的层化存在量化。
<!--ja-->
クラス `Image`{.Agda} は `y`{.Agda} に、`a`{.Agda} のある `x`{.Agda} が `φ`{.Agda} によって `y`{.Agda} と関係するという真理値を割り当てる。これは二つの条件の連言の層化存在量化である。
<!--/-->

```agda
    Image : S → hProp♯ ℓ (ℓ-suc ℓ)
    Image y = ∃̃[ x ∶ S ] (x ∈ˢ a) ∧̃ ((y ∷ x ∷ []) ⊨ φ)
```

<!--en-->
The formula `imageFo`{.Agda} has the one free variable `y`{.Agda}. It is the bounded existential quantifier over the members of the constant `a`{.Agda}, applied to the swapped formula: in the body the quantified `x`{.Agda} stands first and `y`{.Agda} second, as `swapFo φ`{.Agda} expects.
<!--zh-->
公式 `imageFo`{.Agda} 带一个自由变元 `y`{.Agda}。它是对常元 `a`{.Agda} 的元素作有界存在量化，量化的主体是交换后的公式：在主体中，被量化的 `x`{.Agda} 在前，`y`{.Agda} 在后，正合 `swapFo φ`{.Agda} 的要求。
<!--ja-->
論理式 `imageFo`{.Agda} は自由変数 `y`{.Agda} を一つもつ。これは定数 `a`{.Agda} の要素にわたる有界存在量化であり、その本体は入れ替えた論理式である。本体では量化された `x`{.Agda} が先で `y`{.Agda} が後であり、`swapFo φ`{.Agda} の期待どおりである。
<!--/-->

```agda
    imageFo : Formula S 1
    imageFo = ∃̇∈ (con a) (swapFo φ)
```

<!--en-->
The bounded image restricts the same description to the stage: `y`{.Agda} belongs to `Lset βimg`{.Agda} and satisfies `imageFo`{.Agda}.
<!--zh-->
有界的像把同一描述限制在这个[层]{.term-ref #stage}中：`y`{.Agda} 属于 `Lset βimg`{.Agda} 且满足 `imageFo`{.Agda}。
<!--ja-->
有界な像は同じ記述をこの段階に制限したものである。`y`{.Agda} は `Lset βimg`{.Agda} に属し、`imageFo`{.Agda} を満たす。
<!--/-->

```agda
    BoundedImage : S → hProp♯ ℓ (ℓ-suc ℓ)
    BoundedImage y = (y ∈ˢ LsetS βimg βimg-ord) ∧̃ ((y ∷ []) ⊨ imageFo)
```

<!--en-->
The two classes are equal because they are functions into the null propositions, so function extensionality and `hProp♯≡`{.Agda} reduce the equality to two implications at each `y`{.Agda}, named `into`{.Agda} and `out`{.Agda}.
<!--zh-->
两个类相等，因为它们是到零化命题的函数，于是函数外延性与 `hProp♯≡`{.Agda} 把相等化为每个 `y`{.Agda} 处的两个蕴涵，分别命名为 `into`{.Agda} 与 `out`{.Agda}。
<!--ja-->
二つのクラスは零化命題への関数なので、関数外延性と `hProp♯≡`{.Agda} により等式は各 `y`{.Agda} での二つの含意に帰着する。それらを `into`{.Agda} と `out`{.Agda} と名付ける。
<!--/-->

```agda
    Q≡ : Image ≡ BoundedImage
    Q≡ = funExt (λ y → hProp♯≡ (into y) (out y))
      where
```

<!--en-->
For `into`{.Agda}, the goal is a null proposition, so the sheaf existential in the hypothesis can be eliminated by `rec♯`{.Agda}. Given an `x`{.Agda} in `a`{.Agda} related to `y`{.Agda}, `range∈βimg`{.Agda} places `y`{.Agda} in `Lset βimg`{.Agda}. The same `x`{.Agda} witnesses `imageFo`{.Agda} at `y`{.Agda}, after the transport along `⊨-swap`{.Agda} that exchanges the two variables.
<!--zh-->
对 `into`{.Agda}，目标是零化命题，所以假设中的层化存在量化可以用 `rec♯`{.Agda} 消去。给定与 `y`{.Agda} 相关的 `a`{.Agda} 中元素 `x`{.Agda}，`range∈βimg`{.Agda} 把 `y`{.Agda} 放入 `Lset βimg`{.Agda}。同一个 `x`{.Agda} 见证 `imageFo`{.Agda} 在 `y`{.Agda} 处成立，只需先沿 `⊨-swap`{.Agda} 传输以交换两个变元。
<!--ja-->
`into`{.Agda} では、ゴールが零化命題なので、仮定の層化存在量化を `rec♯`{.Agda} で除去できる。`y`{.Agda} と関係する `a`{.Agda} の要素 `x`{.Agda} が与えられると、`range∈βimg`{.Agda} が `y`{.Agda} を `Lset βimg`{.Agda} に入れる。同じ `x`{.Agda} が `imageFo`{.Agda} の `y`{.Agda} での成立を保証する。ただしその前に、二つの変数を入れ替える `⊨-swap`{.Agda} に沿って輸送する。
<!--/-->

```agda
      into : (y : S) → ⟨ Image y ⟩♯ → ⟨ BoundedImage y ⟩♯
      into y = rec♯ (BoundedImage y .fst) (BoundedImage y .snd) λ t →
          range∈βimg (t .fst) (t .snd .fst) y (t .snd .snd)
        , ∣ t .fst , (t .snd .fst , subst ⟨_⟩♯ (sym (⊨-swap φ (t .fst) y)) (t .snd .snd)) ∣♯
```

<!--en-->
For `out`{.Agda}, the second component of the hypothesis is a sheaf existential, and `map♯`{.Agda} acts under it. Its witness `x`{.Agda} in `a`{.Agda} satisfies the swapped formula at `x ∷ y ∷ []`{.Agda}, and `⊨-swap`{.Agda} returns the satisfaction of `φ`{.Agda} at `y ∷ x ∷ []`{.Agda}.
<!--zh-->
对 `out`{.Agda}，假设的第二分量是层化存在量化，`map♯`{.Agda} 在它之下作用。它的见证 `x`{.Agda} 属于 `a`{.Agda}，且满足交换后的公式在 `x ∷ y ∷ []`{.Agda} 处的条件，`⊨-swap`{.Agda} 则还原出 `φ`{.Agda} 在 `y ∷ x ∷ []`{.Agda} 处的满足。
<!--ja-->
`out`{.Agda} では、仮定の第二成分が層化存在量化であり、その下で `map♯`{.Agda} が作用する。その証人 `x`{.Agda} は `a`{.Agda} に属し、入れ替えた論理式を `x ∷ y ∷ []`{.Agda} で満たす。`⊨-swap`{.Agda} が `φ`{.Agda} の `y ∷ x ∷ []`{.Agda} での充足を取り戻す。
<!--/-->

```agda
      out : (y : S) → ⟨ BoundedImage y ⟩♯ → ⟨ Image y ⟩♯
      out y h = map♯ (λ t → t .fst , (t .snd .fst , subst ⟨_⟩♯ (⊨-swap φ (t .fst) y) (t .snd .snd)))
                     (h .snd)
```

<!--en-->
## Recap

Separation for an arbitrary formula `φ`{.Agda} is `hasSeparationL`{.Agda}. Reflection gives a stage in which `φ`{.Agda} and its relativization agree on the parameters of the source, bounded separation applies to the relativization, and the two classes coincide. Replacement is `hasReplacementL`{.Agda}. The image of a functional formula lies in one stage by `FunctionalImage`{.Agda}, and full separation of the stage by the image formula gives the image, after exchanging the two variables.
<!--zh-->
## 小结

对任意公式 `φ`{.Agda} 的分离是 `hasSeparationL`{.Agda}。反射给出一个[层]{.term-ref #stage}，在其中 `φ`{.Agda} 与它的相对化对源集合的参数取相同的值，有界分离适用于相对化后的公式，两个类重合。替换是 `hasReplacementL`{.Agda}。函数性公式的像由 `FunctionalImage`{.Agda} 落在同一个[层]{.term-ref #stage}中，再对该[层]{.term-ref #stage}用像公式作完整分离，并交换两个变元，便得到这个像。
<!--ja-->
## まとめ

任意の論理式 `φ`{.Agda} に対する分出が `hasSeparationL`{.Agda} である。反映は、`φ`{.Agda} とその相対化が元の集合のパラメータについて一致する段階を与え、有界な分出が相対化した論理式に適用され、二つのクラスが一致する。置換が `hasReplacementL`{.Agda} である。関数的な論理式の像は `FunctionalImage`{.Agda} によって一つの段階に入り、その段階から像の論理式で完全に分出すれば、二つの変数を入れ替えたうえで像が得られる。
<!--/-->
