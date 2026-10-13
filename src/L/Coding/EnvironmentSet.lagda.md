```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The set of fixed-length environments
<!--zh-->
# 定长环境之集
<!--ja-->
# 固定長環境の集合
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
For each constructible set and each length, this chapter constructs `envSet`{.Agda}, the element of the constructible universe whose members are exactly the graphs of environments of that length with values in the set. It cuts the set out by separation from a stage that contains all such graphs (`stageFor`{.Agda}), proves that every environment belongs to it, and recovers an environment from any member. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章对每个可构造集合和每个长度构造 `envSet`{.Agda}，它是可构造宇宙的一个元素，其成员恰是该长度的、取值于该集合的环境的图。它用分离公理从包含全部这类图的一个[层]{.term-ref #stage}中截出 (`stageFor`{.Agda})，证明每个环境都属于它，并能从任一成员恢复出一个环境。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は各構成可能集合と各長さに対して、構成可能宇宙の要素 `envSet`{.Agda} を構成する。その要素は、その長さで値がその集合にある環境のグラフにちょうど一致する。そのような全グラフを含む段階から分出公理によって切り出し (`stageFor`{.Agda})、すべての環境がこれに属することを示し、任意の要素から環境を復元する。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.EnvironmentSet {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; module Connectives; recΩ; extract )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _≐_; _∧̇_; ∃̇_ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ; extensionality; PathΩ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( #_ )
open import V.Coding {ℓ} Ω♯r using ( pr; #-inj′; #mono; pr-inj )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; boundingOrd; ∈#-elim )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮̃ʟ; isL; isL-trans; isSheafL; Lset; Lset-mono; _⊨̃_ )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS )
open import L.Axioms.Full {ℓ} ds Ω♯r using ( hasSeparationL )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( numeralL; numeralL-fst )
open import L.Coding.Environment {ℓ} Ω♯r using ( env )
open import L.Coding.CodeConstructibility {ℓ} Ω♯r using ( envL )
open import L.Coding.Model {ℓ} Ω♯r using ( envOverAt; svAt; domAt; valuesInAt; pairsInAt; inDomAt; prʟ; prʟ-fst; svAt-in; svAt-out; inDomAt-adequate; appAt-adequate; domAt-in; valuesInAt-out; envOver-sv; envOver-dom; envOver-values; envOver-pairs; pairsIn-in; pairsIn-out )
open import L.Coding.Expressions {ℓ} Ω♯r using ( nn )
```

<!--en-->
## Environments as a small family

To quantify over environments inside the constructible universe, as separation does, the set of all environments of a given length over a constructible set `B`{.Agda} must itself be an element of that universe. The route uses only axioms already available. An environment of length `n`{.Agda} over `B`{.Agda} is determined by one presenting index of `B`{.Agda} for each of the `n`{.Agda} positions, so these environments are indexed by a small type. The graph of each environment is a constructible set, so all the graphs lie below one stage, and separating that stage by the description of an environment graph leaves exactly the environments.
<!--zh-->
## 作为小族的环境

要像分离公理那样在可构造宇宙内部对环境量化，给定可构造集合 `B`{.Agda} 之上某个长度的全体环境之集，本身必须是这个宇宙的一个元素。所用的路线只需已有的公理。长度为 `n`{.Agda} 的、取值于 `B`{.Agda} 的环境，由 `n`{.Agda} 个位置上各取 `B`{.Agda} 的一个呈现指标所决定，所以这些环境由一个小类型索引。每个环境的图都是可构造集合，因此所有的图都落在同一[层]{.term-ref #stage}之下；用环境图的描述去分离这一[层]{.term-ref #stage}，留下的恰是这些环境。
<!--ja-->
## 小さい族としての環境

分出公理のように構成可能宇宙の内部で環境を量化するには、構成可能集合 `B`{.Agda} 上の与えられた長さの環境全体の集合が、その宇宙の要素でなければならない。道筋は既存の公理だけを用いる。`B`{.Agda} 上の長さ `n`{.Agda} の環境は、`n`{.Agda} 個の位置のそれぞれに `B`{.Agda} の提示の添字を一つ選ぶことで定まるので、これらの環境は小さい型で添字付けられる。各環境のグラフは構成可能集合だから、すべてのグラフは一つの段階の下にあり、環境のグラフの記述でその段階を分出すると、ちょうど環境が残る。
<!--/-->

<!--en-->
Positions of an environment are elements of `Fin n`{.Agda}, while the indices in the object language are numerals, so we pass between the two. The map `inj-toℕ`{.Agda} says that a position is determined by its number, `toℕ<n`{.Agda} bounds the number of a position by `n`{.Agda}, and `fromℕ'`{.Agda} with `toFromId'`{.Agda} returns from a number below `n`{.Agda} to a position and back.
<!--zh-->
环境的位置是 `Fin n`{.Agda} 的元素，而对象语言中的下标是数码，所以我们要在两者之间来回转换。`inj-toℕ`{.Agda} 说位置由它的数值确定，`toℕ<n`{.Agda} 说位置的数值小于 `n`{.Agda}，`fromℕ'`{.Agda} 与 `toFromId'`{.Agda} 则把小于 `n`{.Agda} 的数变回位置，并保证来回一致。
<!--ja-->
環境の位置は `Fin n`{.Agda} の要素であるが、対象言語の添字は数項なので、両者の間を行き来する。`inj-toℕ`{.Agda} は位置がその番号で定まることを、`toℕ<n`{.Agda} は位置の番号が `n`{.Agda} 未満であることを述べる。`fromℕ'`{.Agda} と `toFromId'`{.Agda} は、`n`{.Agda} 未満の番号から位置へ戻り、往復が一致することを保証する。
<!--/-->

```agda
open import Cubical.Data.FinData using ( inj-toℕ )

open import Cubical.Data.FinData.Properties using ( toℕ<n; fromℕ'; toFromId' )
```

<!--en-->
The carrier `S`{.Agda} and the membership `_∈ˢ_`{.Agda} of the constructible structure are opened, together with the membership `_∈ᵗ_`{.Agda} of the hierarchy and the connectives of null propositions.
<!--zh-->
这里打开可构造结构的载体 `S`{.Agda} 与成员关系 `_∈ˢ_`{.Agda}，以及[层级]{.term-ref #hierarchy}的成员关系 `_∈ᵗ_`{.Agda} 和零化命题上的联结词。
<!--ja-->
構成可能構造の台 `S`{.Agda} と所属 `_∈ˢ_`{.Agda}、階層の所属 `_∈ᵗ_`{.Agda}、零化命題上の結合子を開く。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
The relation `_⊨̃_`{.Agda} is satisfaction in the constructible universe, the shared satisfaction relation imported from `L.Constructible`{.Agda}.
<!--zh-->
关系 `_⊨̃_`{.Agda} 是可构造宇宙中的满足关系，即从 `L.Constructible`{.Agda} 导入的共用满足关系。
<!--ja-->
関係 `_⊨̃_`{.Agda} は構成可能宇宙での充足関係で、`L.Constructible`{.Agda} から取り込む共有の関係である。
<!--/-->

<!--en-->
## A stage below a small family

A single stage must contain every environment graph of a given length. Each constructible set lies in some stage, and a family indexed by a small type has a bounding ordinal for these stage indices.

**Lemma** (`stageFor`{.Agda}) For every family `f`{.Agda} of constructible sets indexed by a type `X`{.Agda} of the universe `Type ℓ`{.Agda}, there is an ordinal `β`{.Agda} such that every `f x`{.Agda} belongs to the stage `Lset β`{.Agda}.
<!--zh-->
## 小族之下的一[层]{.term-ref #stage}

一个[层]{.term-ref #stage}必须包含给定长度的所有环境图。每个可构造集合都落在某一[层]{.term-ref #stage}中，由小类型索引的族，其层索引有上界序数。

**引理** (`stageFor`{.Agda}) 对于由宇宙 `Type ℓ`{.Agda} 中的类型 `X`{.Agda} 索引的每个可构造集合族 `f`{.Agda}，存在序数 `β`{.Agda}，使每个 `f x`{.Agda} 都属于[层]{.term-ref #stage} `Lset β`{.Agda}。
<!--ja-->
## 小さい族を覆う段階

一つの段階が、与えられた長さのすべての環境のグラフを含まなければならない。構成可能集合はどれもある段階に属し、小さい型で添字付けられた族には、それらの段階の添字の上界順序数がある。

**補題** (`stageFor`{.Agda}) 宇宙 `Type ℓ`{.Agda} の型 `X`{.Agda} で添字付けられた構成可能集合の任意の族 `f`{.Agda} に対して、すべての `f x`{.Agda} が段階 `Lset β`{.Agda} に属するような順序数 `β`{.Agda} が存在する。
<!--/-->

```agda
stageFor : (X : Type ℓ) (f : X → S)
         → Σ[ β ∶ V♯ ] (IsOrd β × ((x : X) → (f x) .fst ∈ᵗ Lset β))
```

<!--en-->
**Proof** The stage index `stage`{.Agda} of `f x`{.Agda} is an ordinal, and `f x`{.Agda} belongs to the stage at that ordinal. We take for `β`{.Agda} the bounding ordinal of the family of these stage indices, with its two properties named in the `where` block.
<!--zh-->
**证明** `f x`{.Agda} 的层索引 `stage`{.Agda} 是序数，并且 `f x`{.Agda} 属于该序数处的[层]{.term-ref #stage}。我们取这族层索引的上界序数作 `β`{.Agda}，它的两条性质在 `where` 块中命名。
<!--ja-->
**証明** `f x`{.Agda} の段階の添字 `stage`{.Agda} は順序数であり、`f x`{.Agda} はその順序数での段階に属する。`β`{.Agda} として、これらの段階の添字の族の上界順序数を取る。その二つの性質は `where` ブロックで名づける。
<!--/-->

```agda
stageFor X f = β , (oβ , mem)
  where
```

<!--en-->
The bounding ordinal comes from `boundingOrd`{.Agda}, which uses the smallness of `X`{.Agda}.
<!--zh-->
上界序数来自 `boundingOrd`{.Agda}，它用到 `X`{.Agda} 的小性。
<!--ja-->
上界順序数は `boundingOrd`{.Agda} から得られ、これは `X`{.Agda} の小ささを用いる。
<!--/-->

```agda
  b = boundingOrd X (λ x → stage ((f x) .fst) (f x .snd))
        (λ x → stage-ord ((f x) .fst) (f x .snd))
```

<!--en-->
Its first component is `β`{.Agda}, and its second component states that `β`{.Agda} is an ordinal.
<!--zh-->
它的第一分量是 `β`{.Agda}，第二分量说明 `β`{.Agda} 是序数。
<!--ja-->
その第一成分が `β`{.Agda} であり、第二成分は `β`{.Agda} が順序数であることを述べる。
<!--/-->

```agda
  β = b .fst
  oβ : IsOrd β
  oβ = b .snd .fst
```

<!--en-->
Each `f x`{.Agda} lies in `Lset β`{.Agda}. Its stage index is an element of `β`{.Agda}, so the monotonicity `Lset-mono`{.Agda} of the stages carries the membership of `f x`{.Agda} in its own stage up to `Lset β`{.Agda}.
<!--zh-->
每个 `f x`{.Agda} 都在 `Lset β`{.Agda} 中。它的层索引是 `β`{.Agda} 的元素，所以[层]{.term-ref #stage}的单调性 `Lset-mono`{.Agda} 把 `f x`{.Agda} 属于自己那一[层]{.term-ref #stage}，提升为属于 `Lset β`{.Agda}。
<!--ja-->
各 `f x`{.Agda} は `Lset β`{.Agda} に属する。その段階の添字は `β`{.Agda} の要素なので、段階の単調性 `Lset-mono`{.Agda} が、`f x`{.Agda} が自分の段階に属することを `Lset β`{.Agda} への所属へ持ち上げる。
<!--/-->

```agda
  mem : (x : X) → (f x) .fst ∈ᵗ Lset β
  mem x = Lset-mono {α = β} {β = stage ((f x) .fst) (f x .snd)} (b .snd .snd x)
            (stage-mem ((f x) .fst) (f x .snd))
```

<!--en-->
## One environment as an element of the model

Fix a constructible set `B`{.Agda}. Its elements are presented by an index type: each index `m`{.Agda} of `⟪ B .fst ⟫`{.Agda} names the element `⟪ B .fst ⟫↪ m`{.Agda}, and every element of `B`{.Agda} arises this way. Everything below concerns `B`{.Agda}.
<!--zh-->
## 作为模型元素的单个环境

固定可构造集合 `B`{.Agda}。它的元素由一个指标类型呈现：`⟪ B .fst ⟫`{.Agda} 的每个指标 `m`{.Agda} 命名元素 `⟪ B .fst ⟫↪ m`{.Agda}，而 `B`{.Agda} 的每个元素都这样产生。下面的一切都围绕 `B`{.Agda}。
<!--ja-->
## モデルの要素としての一つの環境

構成可能集合 `B`{.Agda} を固定する。その要素は添字の型で提示される。`⟪ B .fst ⟫`{.Agda} の各添字 `m`{.Agda} が要素 `⟪ B .fst ⟫↪ m`{.Agda} を名指し、`B`{.Agda} のどの要素もこのようにして得られる。以下はすべて `B`{.Agda} についてである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`ix`{.Agda}) The element of `S`{.Agda} named by an index `m`{.Agda}. It is constructible because it is an element of the constructible set `B`{.Agda}, and constructible sets are transitive.
<!--zh-->
**构造** (`ix`{.Agda}) 指标 `m`{.Agda} 所命名的 `S`{.Agda} 的元素。它可构造，因为它是可构造集合 `B`{.Agda} 的元素，而可构造集合是传递的。
<!--ja-->
**構成** (`ix`{.Agda}) 添字 `m`{.Agda} が名指す `S`{.Agda} の要素。それは構成可能集合 `B`{.Agda} の要素であり、構成可能集合は推移的なので、構成可能である。
<!--/-->

```agda
  private
    ix : ⟪ B .fst ⟫ → S
    ix m = ⟪ B .fst ⟫↪ m
         , isL-trans (member (B .fst) m) (B .snd)
```

<!--en-->
**Definition** (`Ix`{.Agda}) An environment of length `n`{.Agda} over `B`{.Agda} is a function from the positions `Fin n`{.Agda} to the indices of `B`{.Agda}. This type lives in `Type ℓ`{.Agda}, so it is small.
<!--zh-->
**定义** (`Ix`{.Agda}) 取值于 `B`{.Agda}、长度为 `n`{.Agda} 的环境，是从位置 `Fin n`{.Agda} 到 `B`{.Agda} 的指标的函数。这个类型位于 `Type ℓ`{.Agda}，所以是小类型。
<!--ja-->
**定義** (`Ix`{.Agda}) `B`{.Agda} 上の長さ `n`{.Agda} の環境は、位置 `Fin n`{.Agda} から `B`{.Agda} の添字への関数である。この型は `Type ℓ`{.Agda} にあるので小さい。
<!--/-->

```agda
  Ix : ℕ → Type ℓ
  Ix n = Fin n → ⟪ B .fst ⟫
```

<!--en-->
**Lemma** (`envSL`{.Agda}) The graph of the environment `g`{.Agda}, whose entries are the sets `(ix (g i)) .fst`{.Agda}, is constructible. The lemma is opaque, so its body is not unfolded where it is used.

**Proof** The graph is constructible once all its pairs lie in one stage, by `envL`{.Agda}. We find that stage in the `where` block.
<!--zh-->
**引理** (`envSL`{.Agda}) 环境 `g`{.Agda} 的图 (其分量是集合 `(ix (g i)) .fst`{.Agda}) 是可构造的。这个引理是不透明的，所以在使用处不会展开它的证明体。

**证明** 只要图的所有有序对落在同一[层]{.term-ref #stage}中，由 `envL`{.Agda} 图就是可构造的。我们在 `where` 块中找到这一[层]{.term-ref #stage}。
<!--ja-->
**補題** (`envSL`{.Agda}) 環境 `g`{.Agda} のグラフ (その成分は集合 `(ix (g i)) .fst`{.Agda}) は構成可能である。この補題は不透明なので、使用箇所で本体は展開されない。

**証明** グラフのすべての対が一つの段階に属すれば、`envL`{.Agda} によりグラフは構成可能である。その段階を `where` ブロックで見つける。
<!--/-->

```agda
  opaque
    envSL : {n : ℕ} (g : Ix n) → ⟨ isL (env (λ i → (ix (g i)) .fst)) ⟩
```

<!--en-->
The clause applies `envL`{.Agda} to a stage `β`{.Agda}, to the proof `oβ`{.Agda} that `β`{.Agda} is an ordinal, and to the membership `mem`{.Agda} of every pair in that stage.
<!--zh-->
这个子句把 `envL`{.Agda} 作用于一[层]{.term-ref #stage} `β`{.Agda}、`β`{.Agda} 是序数的证明 `oβ`{.Agda}，以及每个有序对都属于这一[层]{.term-ref #stage}的 `mem`{.Agda}。
<!--ja-->
この節は、段階 `β`{.Agda}、`β`{.Agda} が順序数であることの証明 `oβ`{.Agda}、すべての対がその段階に属することの `mem`{.Agda} に `envL`{.Agda} を適用する。
<!--/-->

```agda
    envSL {n} g = envL β oβ (λ i → (ix (g i)) .fst) mem
      where
```

<!--en-->
The pair at position `i`{.Agda} is built inside the model by `prʟ`{.Agda} from the numeral of `i`{.Agda} and the element `ix (g i)`{.Agda}, so it is an element of `S`{.Agda}.
<!--zh-->
位置 `i`{.Agda} 处的有序对，由 `prʟ`{.Agda} 在模型内部用 `i`{.Agda} 的数码和元素 `ix (g i)`{.Agda} 构造出来，所以它是 `S`{.Agda} 的元素。
<!--ja-->
位置 `i`{.Agda} の対は、`i`{.Agda} の数項と要素 `ix (g i)`{.Agda} から、モデルの内部で `prʟ`{.Agda} により作られるので、`S`{.Agda} の要素である。
<!--/-->

```agda
      pairs : Lift {ℓ-zero} {ℓ} (Fin n) → S
      pairs i = prʟ (numeralL (toℕ (lower i))) (ix (g (lower i)))
```

<!--en-->
The family of these pairs is indexed by the lifted positions, a small type, so `stageFor`{.Agda} gives a stage that contains all of them.
<!--zh-->
这些有序对的族由提升后的位置索引，这是小类型，所以 `stageFor`{.Agda} 给出包含它们全体的一[层]{.term-ref #stage}。
<!--ja-->
これらの対の族は持ち上げた位置で添字付けられ、これは小さい型なので、`stageFor`{.Agda} がそれらすべてを含む段階を与える。
<!--/-->

```agda
      sf : Σ[ b ∶ V♯ ] (IsOrd b
         × ((i : Lift {ℓ-zero} {ℓ} (Fin n)) → (pairs i) .fst ∈ᵗ Lset b))
      sf = stageFor (Lift {ℓ-zero} {ℓ} (Fin n)) pairs
```

<!--en-->
We name the ordinal of this stage `β`{.Agda}, and its property of being an ordinal `oβ`{.Agda}.
<!--zh-->
我们把这一[层]{.term-ref #stage}的序数记作 `β`{.Agda}，把它是序数这一性质记作 `oβ`{.Agda}。
<!--ja-->
この段階の順序数を `β`{.Agda} と書き、それが順序数であることを `oβ`{.Agda} と書く。
<!--/-->

```agda
      β : V♯
      β = sf .fst

      oβ : IsOrd β
      oβ = sf .snd .fst
```

<!--en-->
The pairs required by `envL`{.Agda} are the sets `pr (# (toℕ i)) ((ix (g i)) .fst)`{.Agda}, while the model's pairs have underlying sets given by `prʟ-fst`{.Agda} and `numeralL-fst`{.Agda}. Transporting along these two equations gives the membership in `Lset β`{.Agda}.
<!--zh-->
`envL`{.Agda} 所要的有序对是集合 `pr (# (toℕ i)) ((ix (g i)) .fst)`{.Agda}，而模型中的有序对的[底层]{.gloss}集合由 `prʟ-fst`{.Agda} 与 `numeralL-fst`{.Agda} 给出。沿这两个等式传输，便得到属于 `Lset β`{.Agda} 的成员关系。
<!--ja-->
`envL`{.Agda} が要求する対は集合 `pr (# (toℕ i)) ((ix (g i)) .fst)`{.Agda} であり、モデルの対の基礎の集合は `prʟ-fst`{.Agda} と `numeralL-fst`{.Agda} が与える。この二つの等式に沿って輸送すると、`Lset β`{.Agda} への所属が得られる。
<!--/-->

```agda
      mem : (i : Fin n) → pr (# (toℕ i)) ((ix (g i)) .fst) ∈ᵗ Lset β
      mem i = subst (_∈ᵗ Lset β)
        (prʟ-fst (numeralL (toℕ i)) (ix (g i))
          ∙ cong₂ pr (numeralL-fst (toℕ i)) refl)
        (sf .snd .snd (lift i))
```

<!--en-->
**Definition** (`envS`{.Agda}) Pairing the graph of `g`{.Agda} with its proof `envSL g`{.Agda} gives the environment as an element of `S`{.Agda}.
<!--zh-->
**定义** (`envS`{.Agda}) 把 `g`{.Agda} 的图与它的证明 `envSL g`{.Agda} 配成对，就得到作为 `S`{.Agda} 的元素的环境。
<!--ja-->
**定義** (`envS`{.Agda}) `g`{.Agda} のグラフとその証明 `envSL g`{.Agda} を組にすると、`S`{.Agda} の要素としての環境が得られる。
<!--/-->

```agda
  envS : {n : ℕ} → Ix n → S
  envS g = env (λ i → (ix (g i)) .fst) , envSL g
```

<!--en-->
## Separating the environments

We now write the description that selects the environment graphs. The numeral `k`{.Agda} as an element of `S`{.Agda}, with its constructibility proof, is `nn k`{.Agda} from the chapter on formula expressions.
<!--zh-->
## 分离出环境

现在写出选出环境图的描述。数码 `k`{.Agda} 连同它可构造的证明，作为 `S`{.Agda} 的元素，就是公式表达式那一章的 `nn k`{.Agda}。
<!--ja-->
## 環境の分出

ここで、環境のグラフを選ぶ記述を書く。数項 `k`{.Agda} とその構成可能性の証明の組が、論理式表現の章の `S`{.Agda} の要素 `nn k`{.Agda} である。
<!--/-->

<!--en-->
**Definition** (`envFo`{.Agda}) The formula `envFo n`{.Agda} has one free variable, the candidate set. Two existential quantifiers introduce the variables for a domain and a base, and equations pin them to the numeral `nn n`{.Agda} and to `B`{.Agda}. The last conjunct is `envOverAt`{.Agda}, which says that the candidate is a single-valued set of pairs with this domain and with values in this base. The three sets are quantified and pinned because `envOverAt`{.Agda} takes them as variables of the context, whereas separation supplies only the candidate.
<!--zh-->
**定义** (`envFo`{.Agda}) 公式 `envFo n`{.Agda} 有一个自由变元，即候选集合。两个存在量词引入定义域与基集的变元，再用等式把它们钉在数码 `nn n`{.Agda} 和 `B`{.Agda} 上。最后一个合取项是 `envOverAt`{.Agda}，它说候选集合是以此为定义域、取值于此基集的单值有序对集。之所以量化再钉住这三个集合，是因为 `envOverAt`{.Agda} 把它们当作语境中的变元，而分离只提供候选集合。
<!--ja-->
**定義** (`envFo`{.Agda}) 論理式 `envFo n`{.Agda} は自由変数を一つ、すなわち候補の集合をもつ。二つの存在量化子が定義域と基底集合の変数を導入し、等式がそれらを数項 `nn n`{.Agda} と `B`{.Agda} に固定する。最後の連言肢は `envOverAt`{.Agda} で、候補がこの定義域をもち、この基底集合に値を取る一価な対の集合であることを述べる。三つの集合を量化して固定するのは、`envOverAt`{.Agda} がそれらを文脈の変数として受け取るのに対し、分出が与えるのは候補だけだからである。
<!--/-->

```agda
  envFo : (n : ℕ) → Formula S 1
  envFo n = ∃̇ (∃̇ ( (var (suc zero) ≐ con (nn n))
                 ∧̇ ((var zero ≐ con B)
                 ∧̇ envOverAt (suc (suc zero)) (suc zero) zero) ))
```

<!--en-->
**Construction** (`sf`{.Agda} `amb`{.Agda}) These private helpers fix the set that is separated.

- `sf`{.Agda} A stage that contains the graphs of all environments of length `n`{.Agda}, obtained from `stageFor`{.Agda} for the small family `envS`{.Agda}.
- `amb`{.Agda} The ambient set of the separation, the constructible set `Lset β`{.Agda} at that stage.
<!--zh-->
**构造** (`sf`{.Agda} `amb`{.Agda}) 这两个私有辅助对象固定被分离的集合。

- `sf`{.Agda} 一个包含长度为 `n`{.Agda} 的所有环境的图的[层]{.term-ref #stage}，由 `stageFor`{.Agda} 作用于小族 `envS`{.Agda} 得到。
- `amb`{.Agda} 分离的外围集合，即该[层]{.term-ref #stage}处的可构造集合 `Lset β`{.Agda}。
<!--ja-->
**構成** (`sf`{.Agda} `amb`{.Agda}) これらの非公開の補助対象が、分出される集合を固定する。

- `sf`{.Agda} 長さ `n`{.Agda} のすべての環境のグラフを含む段階。小さい族 `envS`{.Agda} に `stageFor`{.Agda} を適用して得る。
- `amb`{.Agda} 分出の外側の集合。その段階での構成可能集合 `Lset β`{.Agda} である。
<!--/-->

```agda
  private
    sf : (n : ℕ) → Σ[ β ∶ V♯ ] (IsOrd β × ((g : Ix n) → (envS g) .fst ∈ᵗ Lset β))
    sf n = stageFor (Ix n) envS

    amb : (n : ℕ) → S
    amb n = LsetS (sf n .fst) (sf n .snd .fst)
```

<!--en-->
**Definition** (`envSet`{.Agda}) The set `envSet n`{.Agda} of environments of length `n`{.Agda} over `B`{.Agda} is obtained by separating the ambient set by the formula `envFo n`{.Agda}, with `hasSeparationL`{.Agda}. It is opaque.
<!--zh-->
**定义** (`envSet`{.Agda}) 取值于 `B`{.Agda}、长度为 `n`{.Agda} 的环境之集 `envSet n`{.Agda}，是用 `hasSeparationL`{.Agda}，以公式 `envFo n`{.Agda} 分离外围集合所得。它是不透明的。
<!--ja-->
**定義** (`envSet`{.Agda}) `B`{.Agda} 上の長さ `n`{.Agda} の環境の集合 `envSet n`{.Agda} は、`hasSeparationL`{.Agda} を用いて、外側の集合を論理式 `envFo n`{.Agda} で分出したものである。これは不透明である。
<!--/-->

```agda
  opaque
    envSet : (n : ℕ) → S
    envSet n = hasSeparationL (amb n) (envFo n) .fst .fst
```

<!--en-->
**Lemma** (`envSet-mem`{.Agda}) A set belongs to `envSet n`{.Agda} exactly when it belongs to the ambient set and satisfies `envFo n`{.Agda}. This is the membership specification of the separation.
<!--zh-->
**引理** (`envSet-mem`{.Agda}) 一个集合属于 `envSet n`{.Agda}，当且仅当它属于外围集合并且满足 `envFo n`{.Agda}。这就是分离的成员关系规约。
<!--ja-->
**補題** (`envSet-mem`{.Agda}) 集合が `envSet n`{.Agda} に属するのは、それが外側の集合に属し、かつ `envFo n`{.Agda} を満たすときであり、そのときに限る。これは分出の所属の規定である。
<!--/-->

```agda
    envSet-mem : (n : ℕ) (x : S)
               → (x ∈ˢ envSet n) ≡ ((x ∈ˢ amb n) ∧̃ ((x ∷ []) ⊨̃ envFo n))
    envSet-mem n = hasSeparationL (amb n) (envFo n) .fst .snd
```

<!--en-->
## Every environment belongs to the set

Let `g`{.Agda} be an environment of length `n`{.Agda} over `B`{.Agda}. By `envSet-mem`{.Agda} its graph belongs to `envSet n`{.Agda} when it lies in the ambient stage and satisfies `envFo n`{.Agda}. The first is guaranteed by the choice of the stage. The second is the real work: with `nn n`{.Agda} and `B`{.Agda} as the two witnesses, it asks that the graph satisfy the four conjuncts of `envOverAt`{.Agda}.
<!--zh-->
## 每个环境都属于这个集合

设 `g`{.Agda} 是取值于 `B`{.Agda}、长度为 `n`{.Agda} 的环境。由 `envSet-mem`{.Agda}，当它的图落在外围的[层]{.term-ref #stage}中并且满足 `envFo n`{.Agda} 时，它属于 `envSet n`{.Agda}。前者由[层]{.term-ref #stage}的选取保证。后者才是真正的工作：以 `nn n`{.Agda} 和 `B`{.Agda} 为两个见证，它要求图满足 `envOverAt`{.Agda} 的四个合取项。
<!--ja-->
## すべての環境はこの集合に属する

`g`{.Agda} を `B`{.Agda} 上の長さ `n`{.Agda} の環境とする。`envSet-mem`{.Agda} により、そのグラフが外側の段階に属し、かつ `envFo n`{.Agda} を満たすなら、それは `envSet n`{.Agda} に属する。段階への所属は段階の選び方が保証する。`envFo n`{.Agda} の充足が本来の仕事である。二つの証人を `nn n`{.Agda} と `B`{.Agda} とすると、グラフが `envOverAt`{.Agda} の四つの連言肢を満たすことが要求される。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (g : Ix n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`out`{.Agda}) A member of the graph of `g`{.Agda} is, as a sheaf existential, a pair `pr (# (toℕ i)) ((ix (g i)) .fst)`{.Agda} for some position `i`{.Agda}. This private helper reads the position off a member.
<!--zh-->
**构造** (`out`{.Agda}) `g`{.Agda} 的图的元素，以层化存在量化的形式，是某个位置 `i`{.Agda} 处的有序对 `pr (# (toℕ i)) ((ix (g i)) .fst)`{.Agda}。这个私有辅助对象从元素读出位置。
<!--ja-->
**構成** (`out`{.Agda}) `g`{.Agda} のグラフの要素は、層化存在量化として、ある位置 `i`{.Agda} の対 `pr (# (toℕ i)) ((ix (g i)) .fst)`{.Agda} である。この非公開の補助対象は、要素から位置を読み取る。
<!--/-->

```agda
    private
      out : (s : V♯) → s ∈ᵗ (envS g) .fst
          → ∥ (Σ[ i ∶ Fin n ] (pr (# (toℕ i)) ((ix (g i)) .fst) ≡ s)) ∥♯[ ℓ ]
      out s = map♯ (λ t → lower (t .fst) , t .snd)
```

<!--en-->
**Construction** (`into`{.Agda}) Conversely, the pair of each position `i`{.Agda} is a member of the graph.
<!--zh-->
**构造** (`into`{.Agda}) 反过来，每个位置 `i`{.Agda} 处的有序对都是图的元素。
<!--ja-->
**構成** (`into`{.Agda}) 逆に、各位置 `i`{.Agda} の対はグラフの要素である。
<!--/-->

```agda
      into : (i : Fin n) → pr (# (toℕ i)) ((ix (g i)) .fst) ∈ᵗ (envS g) .fst
      into i = ∣ lift i , refl ∣♯
```

<!--en-->
**Construction** (`val∈`{.Agda}) The value `ix (g i)`{.Agda} at each position lies in `B`{.Agda}, because it is named by an index of `B`{.Agda}.
<!--zh-->
**构造** (`val∈`{.Agda}) 每个位置处的取值 `ix (g i)`{.Agda} 都在 `B`{.Agda} 中，因为它由 `B`{.Agda} 的一个指标命名。
<!--ja-->
**構成** (`val∈`{.Agda}) 各位置での値 `ix (g i)`{.Agda} は、`B`{.Agda} の添字で名指されるので、`B`{.Agda} に属する。
<!--/-->

```agda
      val∈ : (i : Fin n) → (ix (g i)) .fst ∈ᵗ B .fst
      val∈ i = member (B .fst) (g i)
```

<!--en-->
**Construction** (`δ`{.Agda}) The environment of the formula `envOverAt`{.Agda} lists the base `B`{.Agda}, the numeral `nn n`{.Agda} of the length, and the graph `envS g`{.Agda}.
<!--zh-->
**构造** (`δ`{.Agda}) 公式 `envOverAt`{.Agda} 的环境依次列出基集 `B`{.Agda}、长度的数码 `nn n`{.Agda} 和图 `envS g`{.Agda}。
<!--ja-->
**構成** (`δ`{.Agda}) 論理式 `envOverAt`{.Agda} の環境は、基底集合 `B`{.Agda}、長さの数項 `nn n`{.Agda}、グラフ `envS g`{.Agda} をこの順に並べる。
<!--/-->

```agda
      δ : Vec S 3
      δ = B ∷ nn n ∷ envS g ∷ []
```

<!--en-->
**Construction** (`E`{.Agda}) The graph sits at the third position of `δ`{.Agda}, and `E`{.Agda} is that position.
<!--zh-->
**构造** (`E`{.Agda}) 图位于 `δ`{.Agda} 的第三个位置，`E`{.Agda} 就是这个位置。
<!--ja-->
**構成** (`E`{.Agda}) グラフは `δ`{.Agda} の三番目の位置にあり、`E`{.Agda} がその位置である。
<!--/-->

```agda
      E : Fin 3
      E = suc (suc zero)
```

<!--en-->
**Lemma** (`envOver`{.Agda}) The environment `δ`{.Agda} satisfies `envOverAt`{.Agda} for the graph, the length and the base.

**Proof** The four conjuncts of `envOverAt`{.Agda} are single-valuedness `sv`{.Agda}, the domain `dom`{.Agda}, the values `vals`{.Agda} and the pairs `pairs`{.Agda}. We prove them in the `where` block.
<!--zh-->
**引理** (`envOver`{.Agda}) 环境 `δ`{.Agda} 对图、长度和基集满足 `envOverAt`{.Agda}。

**证明** `envOverAt`{.Agda} 的四个合取项是：单值性 `sv`{.Agda}、定义域 `dom`{.Agda}、取值 `vals`{.Agda} 和有序对 `pairs`{.Agda}。我们在 `where` 块中逐一证明。
<!--ja-->
**補題** (`envOver`{.Agda}) 環境 `δ`{.Agda} は、グラフ、長さ、基底集合について `envOverAt`{.Agda} を満たす。

**証明** `envOverAt`{.Agda} の四つの連言肢は、一価性 `sv`{.Agda}、定義域 `dom`{.Agda}、値 `vals`{.Agda}、対 `pairs`{.Agda} である。これらを `where` ブロックで証明する。
<!--/-->

```agda
    envOver : ⟨ δ ⊨̃ envOverAt E (suc zero) zero ⟩♯
    envOver = sv , (dom , (vals , pairs))
      where
```

<!--en-->
Single-valuedness: suppose the pairs `(x , y)`{.Agda} and `(x , y')`{.Agda} both belong to the graph. The goal is a path, a null proposition, so `recΩ`{.Agda} unpacks the two sheaf existentials, which give the positions `i`{.Agda} and `j`{.Agda} the pairs come from.
<!--zh-->
单值性：设有序对 `(x , y)`{.Agda} 与 `(x , y')`{.Agda} 都属于图。目标是路径，它是零化命题，所以 `recΩ`{.Agda} 打开两个层化存在量化，它们给出两个有序对所来自的位置 `i`{.Agda} 与 `j`{.Agda}。
<!--ja-->
一価性。対 `(x , y)`{.Agda} と `(x , y')`{.Agda} がともにグラフに属するとする。ゴールはパスで零化命題なので、`recΩ`{.Agda} が二つの層化存在量化を開き、それらが対の由来する位置 `i`{.Agda} と `j`{.Agda} を与える。
<!--/-->

```agda
      sv : ⟨ δ ⊨̃ svAt E ⟩♯
      sv = svAt-in E δ (λ x y y' p q →
        recΩ (PathΩ (y .fst) (y' .fst))
          (λ ti → recΩ (PathΩ (y .fst) (y' .fst))
```

<!--en-->
The path from `y`{.Agda} to `y'`{.Agda} has three steps. First, `y`{.Agda} is the value at `i`{.Agda}, by the second component of `pr-inj`{.Agda}. Next, the first components are the numerals of `i`{.Agda} and `j`{.Agda}, which are both `x`{.Agda}, so `i`{.Agda} equals `j`{.Agda} by `#-inj′`{.Agda} and `inj-toℕ`{.Agda}, and the values at `i`{.Agda} and `j`{.Agda} agree. Last, the value at `j`{.Agda} is `y'`{.Agda}.
<!--zh-->
从 `y`{.Agda} 到 `y'`{.Agda} 的路径分三步。首先，由 `pr-inj`{.Agda} 的第二分量，`y`{.Agda} 是位置 `i`{.Agda} 处的值。其次，两个第一分量是 `i`{.Agda} 与 `j`{.Agda} 的数码，它们都等于 `x`{.Agda}，所以由 `#-inj′`{.Agda} 与 `inj-toℕ`{.Agda} 得 `i`{.Agda} 等于 `j`{.Agda}，两处的值一致。最后，位置 `j`{.Agda} 处的值是 `y'`{.Agda}。
<!--ja-->
`y`{.Agda} から `y'`{.Agda} へのパスは三段からなる。まず `pr-inj`{.Agda} の第二成分により、`y`{.Agda} は位置 `i`{.Agda} の値である。次に、第一成分は `i`{.Agda} と `j`{.Agda} の数項でどちらも `x`{.Agda} に等しいから、`#-inj′`{.Agda} と `inj-toℕ`{.Agda} により `i`{.Agda} は `j`{.Agda} に等しく、二つの位置の値は一致する。最後に、位置 `j`{.Agda} の値は `y'`{.Agda} である。
<!--/-->

```agda
            (λ tj → sym (pr-inj (ti .snd) .snd)
               ∙ cong (λ k → (ix (g k)) .fst)
                   (inj-toℕ (#-inj′ (pr-inj (ti .snd) .fst ∙ sym (pr-inj (tj .snd) .fst))))
               ∙ pr-inj (tj .snd) .snd)
```

<!--en-->
The two positions come from `out`{.Agda}, applied to the two memberships.
<!--zh-->
两个位置来自对两个成员关系应用 `out`{.Agda}。
<!--ja-->
二つの位置は、二つの所属に `out`{.Agda} を適用して得られる。
<!--/-->

```agda
            (out (pr (x .fst) (y' .fst)) q))
          (out (pr (x .fst) (y .fst)) p))
```

<!--en-->
The domain: an element `x`{.Agda} is the first component of some pair in the graph exactly when it belongs to the numeral `# n`{.Agda}. The two directions are proved in the following block.
<!--zh-->
定义域：元素 `x`{.Agda} 是图中某个有序对的第一分量，当且仅当它属于数码 `# n`{.Agda}。两个方向在下面的块中证明。
<!--ja-->
定義域。要素 `x`{.Agda} がグラフのある対の第一成分であるのは、それが数項 `# n`{.Agda} に属するときであり、そのときに限る。二つの方向は次のブロックで証明する。
<!--/-->

```agda
      dom : ⟨ δ ⊨̃ domAt E (suc zero) ⟩♯
      dom x = fwd , bwd
        where
```

<!--en-->
In the forward direction, the satisfaction of `inDomAt`{.Agda} says, through `inDomAt-adequate`{.Agda}, that some pair `(x , y)`{.Agda} lies in the graph. Membership in `# n`{.Agda} is a null proposition, so `recΩ`{.Agda} opens this existential and then the one for the position `i`{.Agda} the pair comes from.
<!--zh-->
正向：经 `inDomAt-adequate`{.Agda}，`inDomAt`{.Agda} 的满足关系说某个有序对 `(x , y)`{.Agda} 在图中。属于 `# n`{.Agda} 是零化命题，所以 `recΩ`{.Agda} 打开这个存在量化，再打开该有序对所来自的位置 `i`{.Agda} 的存在量化。
<!--ja-->
順方向では、`inDomAt`{.Agda} の充足は、`inDomAt-adequate`{.Agda} を通して、ある対 `(x , y)`{.Agda} がグラフに属することを述べる。`# n`{.Agda} への所属は零化命題なので、`recΩ`{.Agda} がこの存在量化を開き、続いてその対の由来する位置 `i`{.Agda} の存在量化を開く。
<!--/-->

```agda
        fwd : ⟨ (x ∷ δ) ⊨̃ inDomAt (suc E) zero ⟩♯ → x .fst ∈ᵗ (# n)
        fwd hd = recΩ (x .fst ∈ (# n))
          (λ ty → recΩ (x .fst ∈ (# n))
```

<!--en-->
Then `x`{.Agda} equals the numeral of `i`{.Agda}. This numeral belongs to `# n`{.Agda} by `#mono`{.Agda}, because `toℕ<n`{.Agda} bounds the number of `i`{.Agda} by `n`{.Agda}.
<!--zh-->
于是 `x`{.Agda} 等于 `i`{.Agda} 的数码。由 `#mono`{.Agda}，这个数码属于 `# n`{.Agda}，因为 `toℕ<n`{.Agda} 说 `i`{.Agda} 的数值小于 `n`{.Agda}。
<!--ja-->
すると `x`{.Agda} は `i`{.Agda} の数項に等しい。`toℕ<n`{.Agda} が `i`{.Agda} の番号が `n`{.Agda} 未満であることを述べるので、`#mono`{.Agda} によりこの数項は `# n`{.Agda} に属する。
<!--/-->

```agda
            (λ ti → subst (_∈ᵗ (# n)) (pr-inj (ti .snd) .fst)
                   (#mono (toℕ (ti .fst)) n (toℕ<n (ti .fst))))
```

<!--en-->
The position comes from `out`{.Agda}, and the pair from `inDomAt-adequate`{.Agda} applied to `hd`{.Agda}.
<!--zh-->
位置来自 `out`{.Agda}，有序对来自对 `hd`{.Agda} 应用 `inDomAt-adequate`{.Agda}。
<!--ja-->
位置は `out`{.Agda} から、対は `hd`{.Agda} に `inDomAt-adequate`{.Agda} を適用して得られる。
<!--/-->

```agda
            (out (pr (x .fst) (ty .fst .fst)) (ty .snd)))
          (subst ⟨_⟩♯ (inDomAt-adequate (suc E) zero (x ∷ δ)) hd)
```

<!--en-->
In the backward direction an element of `# n`{.Agda} is the numeral of some number `m`{.Agda} below `n`{.Agda}, by `∈#-elim`{.Agda}. The goal is read through `inDomAt-adequate`{.Agda} backwards, and `map♯`{.Agda} builds its witness under the sheaf existential.
<!--zh-->
反向：由 `∈#-elim`{.Agda}，`# n`{.Agda} 的元素是某个小于 `n`{.Agda} 的数 `m`{.Agda} 的数码。目标经反向的 `inDomAt-adequate`{.Agda} 读出，`map♯`{.Agda} 在层化存在量化之下构造它的见证。
<!--ja-->
逆方向では、`∈#-elim`{.Agda} により、`# n`{.Agda} の要素は `n`{.Agda} 未満のある番号 `m`{.Agda} の数項である。ゴールは `inDomAt-adequate`{.Agda} を逆向きに通して読まれ、`map♯`{.Agda} が層化存在量化の下でその証人を作る。
<!--/-->

```agda
        bwd : x .fst ∈ᵗ (# n) → ⟨ (x ∷ δ) ⊨̃ inDomAt (suc E) zero ⟩♯
        bwd hx = subst ⟨_⟩♯ (sym (inDomAt-adequate (suc E) zero (x ∷ δ)))
          (map♯
            (λ t →
```

<!--en-->
Taking the position `fromℕ' n m`{.Agda}, the witness is the value at that position. The pair of that position lies in the graph by `into`{.Agda}, and the numeral of its number is `x`{.Agda} by `toFromId'`{.Agda}.
<!--zh-->
取位置 `fromℕ' n m`{.Agda}，见证就是该位置处的值。该位置处的有序对由 `into`{.Agda} 在图中，而由 `toFromId'`{.Agda}，它的数值的数码就是 `x`{.Agda}。
<!--ja-->
位置 `fromℕ' n m`{.Agda} を取ると、証人はその位置の値である。その位置の対は `into`{.Agda} によりグラフに属し、その番号の数項は `toFromId'`{.Agda} により `x`{.Agda} である。
<!--/-->

```agda
              ix (g (fromℕ' n (t .fst) (t .snd .fst)))
              , subst (λ w → pr w ((ix (g (fromℕ' n (t .fst) (t .snd .fst)))) .fst)
                                 ∈ᵗ (envS g) .fst)
                  (cong #_ (toFromId' n (t .fst) (t .snd .fst)) ∙ sym (t .snd .snd))
                  (into (fromℕ' n (t .fst) (t .snd .fst))))
```

<!--en-->
The number `m`{.Agda} comes from `∈#-elim`{.Agda} applied to `hx`{.Agda}.
<!--zh-->
数 `m`{.Agda} 来自对 `hx`{.Agda} 应用 `∈#-elim`{.Agda}。
<!--ja-->
番号 `m`{.Agda} は `hx`{.Agda} に `∈#-elim`{.Agda} を適用して得られる。
<!--/-->

```agda
            (∈#-elim n (x .fst) hx))
```

<!--en-->
The values: whenever a pair `(x , y)`{.Agda} belongs to the graph, the value `y`{.Agda} lies in `B`{.Agda}.
<!--zh-->
取值：只要有序对 `(x , y)`{.Agda} 属于图，取值 `y`{.Agda} 就在 `B`{.Agda} 中。
<!--ja-->
値。対 `(x , y)`{.Agda} がグラフに属するなら、値 `y`{.Agda} は `B`{.Agda} に属する。
<!--/-->

```agda
      vals : ⟨ δ ⊨̃ valuesInAt E zero ⟩♯
```

<!--en-->
By `out`{.Agda} the pair comes from a position `i`{.Agda}, so `y`{.Agda} is `ix (g i)`{.Agda}, which lies in `B`{.Agda} by `val∈`{.Agda}.
<!--zh-->
由 `out`{.Agda}，这个有序对来自某个位置 `i`{.Agda}，所以 `y`{.Agda} 就是 `ix (g i)`{.Agda}，由 `val∈`{.Agda} 它在 `B`{.Agda} 中。
<!--ja-->
`out`{.Agda} により、この対はある位置 `i`{.Agda} から来るので、`y`{.Agda} は `ix (g i)`{.Agda} であり、`val∈`{.Agda} によって `B`{.Agda} に属する。
<!--/-->

```agda
      vals x y hp = recΩ (y .fst ∈ B .fst)
        (λ t → subst (_∈ᵗ B .fst) (pr-inj (t .snd) .snd) (val∈ (t .fst)))
        (out (pr (x .fst) (y .fst))
          (subst ⟨_⟩♯ (appAt-adequate (suc (suc E)) (suc zero) zero (y ∷ x ∷ δ))
            hp))
```

<!--en-->
The pairs: every member of the graph is a pair of a numeral below `n`{.Agda} with a value in `B`{.Agda}. The introduction `pairsIn-in`{.Agda} reduces this to a single member `s`{.Agda}, and `map♯`{.Agda} works under the existential of its position.
<!--zh-->
有序对：图的每个元素都是一个小于 `n`{.Agda} 的数码与 `B`{.Agda} 中一个取值所成的对。引入 `pairsIn-in`{.Agda} 把它化归为单个元素 `s`{.Agda}，`map♯`{.Agda} 在它的位置的存在量化之下工作。
<!--ja-->
対。グラフのすべての要素は、`n`{.Agda} 未満の数項と `B`{.Agda} の値の対である。導入 `pairsIn-in`{.Agda} がこれを一つの要素 `s`{.Agda} に帰着させ、`map♯`{.Agda} がその位置の存在量化の下で働く。
<!--/-->

```agda
      pairs : ⟨ δ ⊨̃ pairsInAt E (suc zero) zero ⟩♯
      pairs = pairsIn-in E (suc zero) zero δ
        (λ s s∈ → map♯
```

<!--en-->
For the member at position `i`{.Agda} the numeral is `nn (toℕ i)`{.Agda}, which belongs to `# n`{.Agda}, and the value is `ix (g i)`{.Agda}, which belongs to `B`{.Agda}. The last component says that `s`{.Agda} is their pair.
<!--zh-->
对位置 `i`{.Agda} 处的元素，数码是 `nn (toℕ i)`{.Agda}，它属于 `# n`{.Agda}，取值是 `ix (g i)`{.Agda}，它属于 `B`{.Agda}。最后一个分量说 `s`{.Agda} 就是它们的对。
<!--ja-->
位置 `i`{.Agda} の要素については、数項は `nn (toℕ i)`{.Agda} で `# n`{.Agda} に属し、値は `ix (g i)`{.Agda} で `B`{.Agda} に属する。最後の成分は、`s`{.Agda} がそれらの対であることを述べる。
<!--/-->

```agda
          (λ t → nn (toℕ (t .fst))
             , ( ix (g (t .fst))
               , ( #mono (toℕ (t .fst)) n (toℕ<n (t .fst))
                 , (val∈ (t .fst) , sym (t .snd)) ) ))
```

<!--en-->
The position of `s`{.Agda} comes from `out`{.Agda}.
<!--zh-->
`s`{.Agda} 的位置来自 `out`{.Agda}。
<!--ja-->
`s`{.Agda} の位置は `out`{.Agda} から得られる。
<!--/-->

```agda
          (out (s .fst) s∈))
```

<!--en-->
**Lemma** (`envSetIn`{.Agda}) The graph of `g`{.Agda} satisfies `envFo n`{.Agda}. We choose `nn n`{.Agda} and `B`{.Agda} as the two witnesses; the equations pinning them hold by `refl`{.Agda}, and `envOver`{.Agda} supplies the last conjunct.
<!--zh-->
**引理** (`envSetIn`{.Agda}) `g`{.Agda} 的图满足 `envFo n`{.Agda}。我们取 `nn n`{.Agda} 与 `B`{.Agda} 作两个见证；钉住它们的等式由 `refl`{.Agda} 成立，最后一个合取项由 `envOver`{.Agda} 给出。
<!--ja-->
**補題** (`envSetIn`{.Agda}) `g`{.Agda} のグラフは `envFo n`{.Agda} を満たす。二つの証人として `nn n`{.Agda} と `B`{.Agda} を選ぶ。それらを固定する等式は `refl`{.Agda} で成り立ち、最後の連言肢は `envOver`{.Agda} が与える。
<!--/-->

```agda
    envSetIn : ⟨ (envS g ∷ []) ⊨̃ envFo n ⟩♯
    envSetIn = ∣ nn n , ∣ B , (refl , (refl , envOver)) ∣♯ ∣♯
```

</div>
</details>

<!--en-->
## Recovering an environment from a member

Conversely, let `e`{.Agda} be a set that satisfies the four conjuncts of `envOverAt`{.Agda}, with domain the numeral `# n`{.Agda} and base `B`{.Agda}. The module `Recover`{.Agda} constructs from it a function `g`{.Agda} whose graph is `e`{.Agda}. It takes an environment vector `γ`{.Agda} of any length, the positions `Ei`{.Agda}, `di`{.Agda} and `bi`{.Agda} of the three sets in it, equations `qd`{.Agda} and `qb`{.Agda} identifying the domain and the base, and the hypothesis `h`{.Agda}. Stating it for arbitrary `γ`{.Agda} and positions, with the domain and the base constrained by equations, keeps the proof about variables rather than about particular sets.
<!--zh-->
## 从元素恢复环境

反过来，设 `e`{.Agda} 是满足 `envOverAt`{.Agda} 四个合取项的集合，其定义域为数码 `# n`{.Agda}，基集为 `B`{.Agda}。模块 `Recover`{.Agda} 由它构造一个函数 `g`{.Agda}，使 `g`{.Agda} 的图就是 `e`{.Agda}。它以任意长度的环境向量 `γ`{.Agda}、三个集合在其中的位置 `Ei`{.Agda}、`di`{.Agda}、`bi`{.Agda}、把定义域和基集等同起来的等式 `qd`{.Agda} 与 `qb`{.Agda}，以及假设 `h`{.Agda} 为参数。对任意的 `γ`{.Agda} 和位置陈述它，而用等式约束定义域与基集，这样证明谈论的是变量，而不是某些具体的集合。
<!--ja-->
## 要素からの環境の復元

逆に、`e`{.Agda} を `envOverAt`{.Agda} の四つの連言肢を満たす集合とし、その定義域を数項 `# n`{.Agda}、基底集合を `B`{.Agda} とする。モジュール `Recover`{.Agda} は、そこから、グラフが `e`{.Agda} である関数 `g`{.Agda} を構成する。パラメータは、任意の長さの環境ベクトル `γ`{.Agda}、その中での三つの集合の位置 `Ei`{.Agda}、`di`{.Agda}、`bi`{.Agda}、定義域と基底集合を同一視する等式 `qd`{.Agda} と `qb`{.Agda}、および仮定 `h`{.Agda} である。任意の `γ`{.Agda} と位置について述べ、定義域と基底集合を等式で縛ることで、証明は特定の集合ではなく変数についてのものになる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Recover (n : ℕ) {k : ℕ} (γ : Vec S k) (Ei di bi : Fin k)
    (qd : (lookup di γ) .fst ≡ # n) (qb : (lookup bi γ) .fst ≡ B .fst)
    (h : ⟨ γ ⊨̃ envOverAt Ei di bi ⟩♯)
    where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`e`{.Agda}) The candidate graph, found at the position `Ei`{.Agda} of the vector.
<!--zh-->
**构造** (`e`{.Agda}) 候选的图，位于向量的位置 `Ei`{.Agda}。
<!--ja-->
**構成** (`e`{.Agda}) 候補のグラフ。ベクトルの位置 `Ei`{.Agda} にある。
<!--/-->

```agda
    private
      e : S
      e = lookup Ei γ
```

<!--en-->
**Definition** (`Entry`{.Agda}) An entry of `e`{.Agda} at a position `i`{.Agda} is an element `y`{.Agda} of `S`{.Agda} such that the pair of the numeral of `i`{.Agda} with `y`{.Agda} belongs to `e`{.Agda}.
<!--zh-->
**定义** (`Entry`{.Agda}) `e`{.Agda} 在位置 `i`{.Agda} 处的条目，是 `S`{.Agda} 的元素 `y`{.Agda}，使 `i`{.Agda} 的数码与 `y`{.Agda} 所成的有序对属于 `e`{.Agda}。
<!--ja-->
**定義** (`Entry`{.Agda}) 位置 `i`{.Agda} での `e`{.Agda} の項目とは、`i`{.Agda} の数項と `y`{.Agda} の対が `e`{.Agda} に属するような `S`{.Agda} の要素 `y`{.Agda} である。
<!--/-->

```agda
      Entry : Fin n → Type (ℓ-suc ℓ)
      Entry i = Σ[ y ∶ S ] pr (# (toℕ i)) (y .fst) ∈ᵗ e .fst
```

<!--en-->
**Construction** (`EntryP`{.Agda}) The proposition that `y`{.Agda} is an entry at `i`{.Agda}, as a proposition of the universe. It is the form needed to extract a unique entry.
<!--zh-->
**构造** (`EntryP`{.Agda}) 命题「`y`{.Agda} 是位置 `i`{.Agda} 处的条目」，作为宇宙中的命题。抽取唯一条目需要这种形式。
<!--ja-->
**構成** (`EntryP`{.Agda}) 命題「`y`{.Agda} が位置 `i`{.Agda} の項目である」を、宇宙の命題として表したもの。一意な項目を取り出すのにこの形が必要である。
<!--/-->

```agda
      EntryP : Fin n → S → hProp (ℓ-suc ℓ)
      EntryP i y = (pr (# (toℕ i)) (y .fst) ∈ e .fst) .fst
```

<!--en-->
**Lemma** (`entryUnique`{.Agda}) Two entries at the same position are equal. Constructibility is a proposition, so it suffices to compare the underlying sets, and the single-valuedness conjunct `svAt-out`{.Agda} of `h`{.Agda} does so.
<!--zh-->
**引理** (`entryUnique`{.Agda}) 同一位置处的两个条目相等。可构造性是命题，所以只需比较[底层]{.gloss}集合，而 `h`{.Agda} 的单值性合取项 `svAt-out`{.Agda} 做到了这一点。
<!--ja-->
**補題** (`entryUnique`{.Agda}) 同じ位置の二つの項目は等しい。構成可能性は命題なので、基礎の集合を比べれば足りる。それは `h`{.Agda} の一価性の連言肢 `svAt-out`{.Agda} が行う。
<!--/-->

```agda
      entryUnique : (i : Fin n) (y y' : S) → ⟨ EntryP i y ⟩ → ⟨ EntryP i y' ⟩ → y ≡ y'
      entryUnique i y y' p p' =
        Σ≡Prop (λ v → (isL v) .snd)
          (svAt-out Ei γ (envOver-sv Ei di bi γ h)
            (nn (toℕ i)) y y' p p')
```

<!--en-->
**Lemma** (`entry`{.Agda}) Every position `i`{.Agda} has an entry.
<!--zh-->
**引理** (`entry`{.Agda}) 每个位置 `i`{.Agda} 都有条目。
<!--ja-->
**補題** (`entry`{.Agda}) どの位置 `i`{.Agda} にも項目がある。
<!--/-->

```agda
      entry : (i : Fin n) → Entry i
```

<!--en-->
**Proof** The numeral of `i`{.Agda} belongs to the domain `# n`{.Agda}, and the domain conjunct `domAt-in`{.Agda} turns this into a sheaf existential of an entry. By `entryUnique`{.Agda} the entry is unique, and `S`{.Agda} is a sheaf by `isSheafL`{.Agda} of the chapter on constructible sets, so the extraction theorem `extract`{.Agda} returns the entry itself, with no choice involved.
<!--zh-->
**证明** `i`{.Agda} 的数码属于定义域 `# n`{.Agda}，定义域合取项 `domAt-in`{.Agda} 把这一点变成条目的层化存在量化。由 `entryUnique`{.Agda} 条目是唯一的，而由可构造集合那一章的 `isSheafL`{.Agda}，`S`{.Agda} 是[层]{.term-ref #sheaf}，所以抽取定理 `extract`{.Agda} 返回条目本身，其间不涉及任何选取。
<!--ja-->
**証明** `i`{.Agda} の数項は定義域 `# n`{.Agda} に属し、定義域の連言肢 `domAt-in`{.Agda} がこれを項目の層化存在量化に変える。`entryUnique`{.Agda} により項目は一意であり、構成可能集合の章の `isSheafL`{.Agda} により `S`{.Agda} は層なので、取り出し定理 `extract`{.Agda} が項目そのものを返す。選択は一切用いない。
<!--/-->

```agda
      entry i = extract isSheafL (EntryP i) (λ y → (pr (# (toℕ i)) (y .fst) ∈ e .fst) .snd)
        (entryUnique i)
        (domAt-in Ei di γ (envOver-dom Ei di bi γ h)
          (nn (toℕ i)) (subst ((# (toℕ i)) ∈ᵗ_) (sym qd)
            (#mono (toℕ i) n (toℕ<n i))))
```

<!--en-->
**Lemma** (`fib`{.Agda}) The value of the entry at `i`{.Agda} is named by an index of `B`{.Agda}. It belongs to `B`{.Agda} by the values conjunct `valuesInAt-out`{.Agda} and the equation `qb`{.Agda}, and `∈-asFiber`{.Agda} presents an element of `B`{.Agda} as the image of an index.
<!--zh-->
**引理** (`fib`{.Agda}) 位置 `i`{.Agda} 处条目的取值由 `B`{.Agda} 的一个指标命名。由取值合取项 `valuesInAt-out`{.Agda} 和等式 `qb`{.Agda}，它属于 `B`{.Agda}；而 `∈-asFiber`{.Agda} 把 `B`{.Agda} 的一个元素呈现为某个指标的像。
<!--ja-->
**補題** (`fib`{.Agda}) 位置 `i`{.Agda} の項目の値は、`B`{.Agda} の添字で名指される。値の連言肢 `valuesInAt-out`{.Agda} と等式 `qb`{.Agda} により、それは `B`{.Agda} に属し、`∈-asFiber`{.Agda} が `B`{.Agda} の要素を添字の像として提示する。
<!--/-->

```agda
      fib : (i : Fin n) → Σ[ m ∶ ⟪ B .fst ⟫ ] (⟪ B .fst ⟫↪ m ≡ (entry i .fst) .fst)
      fib i = ∈-asFiber
        (subst ((entry i .fst) .fst ∈ᵗ_) qb
          (valuesInAt-out Ei bi γ (envOver-values Ei di bi γ h)
            (nn (toℕ i)) (entry i .fst) (entry i .snd)))
```

<!--en-->
**Definition** (`g`{.Agda}) The recovered environment assigns to each position the index named by `fib`{.Agda}.
<!--zh-->
**定义** (`g`{.Agda}) 恢复出的环境，对每个位置指派由 `fib`{.Agda} 给出的指标。
<!--ja-->
**定義** (`g`{.Agda}) 復元した環境は、各位置に `fib`{.Agda} が与える添字を割り当てる。
<!--/-->

```agda
    g : Ix n
    g i = fib i .fst
```

<!--en-->
**Construction** (`val≡`{.Agda}) The value that `g`{.Agda} names at `i`{.Agda} equals the value of the entry at `i`{.Agda}.
<!--zh-->
**构造** (`val≡`{.Agda}) `g`{.Agda} 在 `i`{.Agda} 处命名的取值，等于位置 `i`{.Agda} 处条目的取值。
<!--ja-->
**構成** (`val≡`{.Agda}) `g`{.Agda} が `i`{.Agda} で名指す値は、位置 `i`{.Agda} の項目の値に等しい。
<!--/-->

```agda
    private
      val≡ : (i : Fin n) → (ix (g i)) .fst ≡ (entry i .fst) .fst
      val≡ i = fib i .snd
```

<!--en-->
**Lemma** (`fwd`{.Agda}) Every member of the graph of `g`{.Agda} belongs to `e`{.Agda}. A member is the pair at some position `i`{.Agda}, with the value named by `g`{.Agda}, which equals the entry at `i`{.Agda} by `val≡`{.Agda}, and the entry's pair belongs to `e`{.Agda} by definition.
<!--zh-->
**引理** (`fwd`{.Agda}) `g`{.Agda} 的图的每个元素都属于 `e`{.Agda}。元素是某个位置 `i`{.Agda} 处的有序对，其取值由 `g`{.Agda} 命名，由 `val≡`{.Agda} 它等于位置 `i`{.Agda} 处的条目，而条目的有序对按定义属于 `e`{.Agda}。
<!--ja-->
**補題** (`fwd`{.Agda}) `g`{.Agda} のグラフのすべての要素は `e`{.Agda} に属する。要素はある位置 `i`{.Agda} の対で、その値は `g`{.Agda} が名指すものである。それは `val≡`{.Agda} により位置 `i`{.Agda} の項目に等しく、項目の対は定義により `e`{.Agda} に属する。
<!--/-->

```agda
      fwd : (w : V♯) → w ∈ᵗ (envS g) .fst → w ∈ᵗ e .fst
      fwd w = recΩ (w ∈ e .fst)
        (λ t → subst (_∈ᵗ e .fst)
               (cong (pr (# (toℕ (lower (t .fst))))) (sym (val≡ (lower (t .fst)))) ∙ t .snd)
               (entry (lower (t .fst)) .snd))
```

<!--en-->
**Lemma** (`bwd`{.Agda}) Every member of `e`{.Agda} belongs to the graph of `g`{.Agda}.
<!--zh-->
**引理** (`bwd`{.Agda}) `e`{.Agda} 的每个元素都属于 `g`{.Agda} 的图。
<!--ja-->
**補題** (`bwd`{.Agda}) `e`{.Agda} のすべての要素は `g`{.Agda} のグラフに属する。
<!--/-->

```agda
      bwd : (w : V♯) → w ∈ᵗ e .fst → w ∈ᵗ (envS g) .fst
```

<!--en-->
**Proof** The goal and the existentials are null, so `recΩ`{.Agda} opens them: first the decomposition `t₁`{.Agda} of the member `w`{.Agda} of `e`{.Agda}, then the number `t₂`{.Agda} of its first component.
<!--zh-->
**证明** 目标和这些存在量化都是零化的，所以 `recΩ`{.Agda} 把它们打开：先是 `e`{.Agda} 的元素 `w`{.Agda} 的拆分 `t₁`{.Agda}，再是它的第一分量的数 `t₂`{.Agda}。
<!--ja-->
**証明** ゴールとこれらの存在量化は零化命題なので、`recΩ`{.Agda} がそれらを開く。まず `e`{.Agda} の要素 `w`{.Agda} の分解 `t₁`{.Agda}、次にその第一成分の番号 `t₂`{.Agda} である。
<!--/-->

```agda
      bwd w hw = recΩ (w ∈ (envS g) .fst)
        (λ t₁ → recΩ (w ∈ (envS g) .fst)
          (λ t₂ →
```

<!--en-->
The pairs conjunct writes `w`{.Agda} as a pair `(u , v)`{.Agda}, with `u`{.Agda} in the domain, `v`{.Agda} in `B`{.Agda}, and the equation `eq`{.Agda} of `w`{.Agda} with their pair.
<!--zh-->
有序对合取项把 `w`{.Agda} 写成有序对 `(u , v)`{.Agda}，其中 `u`{.Agda} 在定义域中，`v`{.Agda} 在 `B`{.Agda} 中，并给出 `w`{.Agda} 与它们的对相等的等式 `eq`{.Agda}。
<!--ja-->
対の連言肢は `w`{.Agda} を対 `(u , v)`{.Agda} として書く。`u`{.Agda} は定義域に、`v`{.Agda} は `B`{.Agda} に属し、`eq`{.Agda} は `w`{.Agda} がそれらの対に等しいという等式である。
<!--/-->

```agda
            let u = t₁ .fst
                v = t₁ .snd .fst
                u∈ = t₁ .snd .snd .fst
                eq = t₁ .snd .snd .snd .snd
```

<!--en-->
The domain is `# n`{.Agda}, so `u`{.Agda} is the numeral of a number `m`{.Agda} below `n`{.Agda}, and we take the position `i`{.Agda} equal to `fromℕ' n m`{.Agda}.
<!--zh-->
定义域是 `# n`{.Agda}，所以 `u`{.Agda} 是某个小于 `n`{.Agda} 的数 `m`{.Agda} 的数码，我们取位置 `i`{.Agda} 为 `fromℕ' n m`{.Agda}。
<!--ja-->
定義域は `# n`{.Agda} なので、`u`{.Agda} は `n`{.Agda} 未満のある番号 `m`{.Agda} の数項であり、位置 `i`{.Agda} を `fromℕ' n m`{.Agda} とする。
<!--/-->

```agda
                m = t₂ .fst
                m<n = t₂ .snd .fst
                um = t₂ .snd .snd
                i = fromℕ' n m m<n
```

<!--en-->
The numeral of `i`{.Agda} is `u`{.Agda}, by `toFromId'`{.Agda}. Transporting `hw`{.Agda} along `eq`{.Agda} and this equation shows that the pair of the numeral of `i`{.Agda} with `v`{.Agda} belongs to `e`{.Agda}.
<!--zh-->
由 `toFromId'`{.Agda}，`i`{.Agda} 的数码是 `u`{.Agda}。沿 `eq`{.Agda} 与这个等式搬运 `hw`{.Agda}，就得到 `i`{.Agda} 的数码与 `v`{.Agda} 的有序对属于 `e`{.Agda}。
<!--ja-->
`toFromId'`{.Agda} により、`i`{.Agda} の数項は `u`{.Agda} である。`hw`{.Agda} を `eq`{.Agda} とこの等式に沿って運ぶと、`i`{.Agda} の数項と `v`{.Agda} の対が `e`{.Agda} に属することが分かる。
<!--/-->

```agda
                iu : # (toℕ i) ≡ u .fst
                iu = cong #_ (toFromId' n m m<n) ∙ sym um
                hv : pr (# (toℕ i)) (v .fst) ∈ᵗ e .fst
                hv = subst (_∈ᵗ e .fst)
                       (eq ∙ cong (λ z → pr z (v .fst)) (sym iu)) hw
```

<!--en-->
By single-valuedness, `v`{.Agda} equals the entry at `i`{.Agda}: both pairs have the first component `nn (toℕ i)`{.Agda}, so `svAt-out`{.Agda} identifies their values.
<!--zh-->
由单值性，`v`{.Agda} 等于位置 `i`{.Agda} 处的条目：两个有序对的第一分量都是 `nn (toℕ i)`{.Agda}，所以 `svAt-out`{.Agda} 把它们的值等同起来。
<!--ja-->
一価性により、`v`{.Agda} は位置 `i`{.Agda} の項目に等しい。二つの対の第一成分はどちらも `nn (toℕ i)`{.Agda} なので、`svAt-out`{.Agda} がそれらの値を同一視する。
<!--/-->

```agda
                same : v .fst ≡ (entry i .fst) .fst
                same = svAt-out Ei γ (envOver-sv Ei di bi γ h)
                         (nn (toℕ i)) v (entry i .fst) hv (entry i .snd)
```

<!--en-->
So `w`{.Agda} is the pair of `i`{.Agda} with the value named by `g`{.Agda}, a member of the graph by definition, with the index `lift i`{.Agda}. The number `m`{.Agda} came from `∈#-elim`{.Agda}, applied to the membership of `u`{.Agda} in the domain, carried to `# n`{.Agda} along `qd`{.Agda}.
<!--zh-->
因此 `w`{.Agda} 是 `i`{.Agda} 与 `g`{.Agda} 命名的取值所成的对，按定义以下标 `lift i`{.Agda} 是图的元素。数 `m`{.Agda} 来自 `∈#-elim`{.Agda}，它作用于 `u`{.Agda} 属于定义域的证明，该证明沿 `qd`{.Agda} 搬到 `# n`{.Agda}。
<!--ja-->
したがって `w`{.Agda} は `i`{.Agda} と `g`{.Agda} が名指す値の対であり、定義により添字 `lift i`{.Agda} でグラフの要素である。番号 `m`{.Agda} は、`u`{.Agda} の定義域への所属を `qd`{.Agda} に沿って `# n`{.Agda} へ運び、`∈#-elim`{.Agda} を適用して得たものである。
<!--/-->

```agda
            in ∣ lift i , cong (pr (# (toℕ i))) (val≡ i ∙ sym same)
                        ∙ cong (λ z → pr z (v .fst)) iu ∙ sym eq ∣♯)
          (∈#-elim n (t₁ .fst .fst) (subst (t₁ .fst .fst ∈ᵗ_) qd (t₁ .snd .snd .fst))))
```

<!--en-->
The decomposition of `w`{.Agda} is `pairsIn-out`{.Agda} applied to the pairs conjunct of `h`{.Agda}, with `w`{.Agda} taken as a constructible set by transitivity.
<!--zh-->
`w`{.Agda} 的拆分是 `pairsIn-out`{.Agda} 作用于 `h`{.Agda} 的有序对合取项，其中 `w`{.Agda} 由传递性取为可构造集合。
<!--ja-->
`w`{.Agda} の分解は、`h`{.Agda} の対の連言肢に `pairsIn-out`{.Agda} を適用したものであり、`w`{.Agda} は推移性により構成可能集合として取られる。
<!--/-->

```agda
        (pairsIn-out Ei di bi γ
          (envOver-pairs Ei di bi γ h)
          (w , isL-trans {x = e .fst} {y = w} hw (e .snd)) hw)
```

<!--en-->
**Lemma** (`recovers`{.Agda}) The set `e`{.Agda} equals the graph of `g`{.Agda}. The two sets have the same members by `fwd`{.Agda} and `bwd`{.Agda}, so extensionality identifies them.
<!--zh-->
**引理** (`recovers`{.Agda}) 集合 `e`{.Agda} 等于 `g`{.Agda} 的图。由 `fwd`{.Agda} 与 `bwd`{.Agda} 两个集合有相同的元素，所以外延性把它们等同起来。
<!--ja-->
**補題** (`recovers`{.Agda}) 集合 `e`{.Agda} は `g`{.Agda} のグラフに等しい。`fwd`{.Agda} と `bwd`{.Agda} により二つの集合は同じ要素をもつので、外延性がそれらを同一視する。
<!--/-->

```agda
    recovers : e .fst ≡ (envS g) .fst
    recovers = extensionality (e .fst) ((envS g) .fst) bwd fwd
```

</div>
</details>

<!--en-->
## Membership in the environment set

The two directions now describe `envSet n`{.Agda}. First, the graph of every environment belongs to it.

**Lemma** (`envSet-in`{.Agda}) For every environment `g`{.Agda} of length `n`{.Agda} over `B`{.Agda}, the set `envS g`{.Agda} belongs to `envSet n`{.Agda}. By `envSet-mem`{.Agda} we give its membership in the ambient stage, from `stageFor`{.Agda}, and the satisfaction of `envFo n`{.Agda}, which is `envSetIn`{.Agda}.
<!--zh-->
## 环境之集的成员关系

两个方向合起来描述 `envSet n`{.Agda}。首先，每个环境的图都属于它。

**引理** (`envSet-in`{.Agda}) 对取值于 `B`{.Agda}、长度为 `n`{.Agda} 的每个环境 `g`{.Agda}，集合 `envS g`{.Agda} 属于 `envSet n`{.Agda}。由 `envSet-mem`{.Agda}，我们给出它属于外围的[层]{.term-ref #stage} (来自 `stageFor`{.Agda}) 以及满足 `envFo n`{.Agda} (即 `envSetIn`{.Agda})。
<!--ja-->
## 環境の集合への所属

二つの方向を合わせると `envSet n`{.Agda} が記述される。まず、すべての環境のグラフはそれに属する。

**補題** (`envSet-in`{.Agda}) `B`{.Agda} 上の長さ `n`{.Agda} のすべての環境 `g`{.Agda} について、集合 `envS g`{.Agda} は `envSet n`{.Agda} に属する。`envSet-mem`{.Agda} により、外側の段階への所属 (`stageFor`{.Agda} から得られる) と `envFo n`{.Agda} の充足 (`envSetIn`{.Agda}) を与える。
<!--/-->

```agda
  envSet-in : {n : ℕ} (g : Ix n) → ⟨ envS g ∈ˢ envSet n ⟩♯
  envSet-in {n} g = subst ⟨_⟩♯ (sym (envSet-mem n (envS g)))
    (sf n .snd .snd g , envSetIn g)
```

<!--en-->
**Lemma** (`recoverFrom`{.Agda}) Let `x`{.Agda} satisfy `envOverAt`{.Agda} in the vector of the base `b`{.Agda}, the domain `d`{.Agda} and `x`{.Agda}, where `d`{.Agda} is the numeral of `n`{.Agda} and `b`{.Agda} is `B`{.Agda}. Then `x`{.Agda} is the graph of some environment `g`{.Agda}.
<!--zh-->
**引理** (`recoverFrom`{.Agda}) 设 `x`{.Agda} 在由基集 `b`{.Agda}、定义域 `d`{.Agda} 与 `x`{.Agda} 组成的向量中满足 `envOverAt`{.Agda}，其中 `d`{.Agda} 是 `n`{.Agda} 的数码，`b`{.Agda} 就是 `B`{.Agda}。那么 `x`{.Agda} 是某个环境 `g`{.Agda} 的图。
<!--ja-->
**補題** (`recoverFrom`{.Agda}) 基底集合 `b`{.Agda}、定義域 `d`{.Agda}、`x`{.Agda} のベクトルで `x`{.Agda} が `envOverAt`{.Agda} を満たし、`d`{.Agda} が `n`{.Agda} の数項、`b`{.Agda} が `B`{.Agda} であるとする。このとき `x`{.Agda} はある環境 `g`{.Agda} のグラフである。
<!--/-->

```agda
  recoverFrom : (n : ℕ) (x d b : S) → d .fst ≡ # n → b .fst ≡ B .fst
              → ⟨ (b ∷ d ∷ x ∷ []) ⊨̃ envOverAt (suc (suc zero)) (suc zero) zero ⟩♯
              → Σ[ g ∶ Ix n ] (x .fst ≡ (envS g) .fst)
```

<!--en-->
**Proof** This is the module `Recover`{.Agda} at this vector, with the three sets at the last three positions. Its function `g`{.Agda} and its equation `recovers`{.Agda} are the two components.
<!--zh-->
**证明** 这就是模块 `Recover`{.Agda} 在这个向量上的实例，三个集合位于最后三个位置。它的函数 `g`{.Agda} 和等式 `recovers`{.Agda} 是两个分量。
<!--ja-->
**証明** これはこのベクトルでのモジュール `Recover`{.Agda} であり、三つの集合は最後の三つの位置にある。その関数 `g`{.Agda} と等式 `recovers`{.Agda} が二つの成分である。
<!--/-->

```agda
  recoverFrom n x d b qd qb hov =
      Recover.g n (b ∷ d ∷ x ∷ []) (suc (suc zero)) (suc zero) zero qd qb hov
    , Recover.recovers n (b ∷ d ∷ x ∷ []) (suc (suc zero)) (suc zero) zero qd qb hov
```

<!--en-->
**Theorem** (`envSet-out`{.Agda}) Every member `x`{.Agda} of `envSet n`{.Agda} is the graph of an environment of length `n`{.Agda} over `B`{.Agda}, as a sheaf existential.
<!--zh-->
**定理** (`envSet-out`{.Agda}) `envSet n`{.Agda} 的每个元素 `x`{.Agda} 都是取值于 `B`{.Agda}、长度为 `n`{.Agda} 的某个环境的图，以层化存在量化的形式给出。
<!--ja-->
**定理** (`envSet-out`{.Agda}) `envSet n`{.Agda} のすべての要素 `x`{.Agda} は、`B`{.Agda} 上の長さ `n`{.Agda} のある環境のグラフである。これは層化存在量化として与えられる。
<!--/-->

```agda
  envSet-out : (n : ℕ) (x : S) → ⟨ x ∈ˢ envSet n ⟩♯
             → ∥ (Σ[ g ∶ Ix n ] (x .fst ≡ (envS g) .fst)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** By `envSet-mem`{.Agda} the satisfaction of `envFo n`{.Agda} is a sheaf existential over a domain and, inside it, over a base. The goal is again a sheaf existential, so `bind♯`{.Agda} opens the first and `map♯`{.Agda} the second, and `recoverFrom`{.Agda} applies to the witnesses with their equations and the conjunct `envOverAt`{.Agda}.
<!--zh-->
**证明** 由 `envSet-mem`{.Agda}，满足 `envFo n`{.Agda} 是关于一个定义域的层化存在量化，其内又是关于一个基集的层化存在量化。目标同样是层化存在量化，所以 `bind♯`{.Agda} 打开第一重，`map♯`{.Agda} 打开第二重，`recoverFrom`{.Agda} 作用于见证、它们的等式以及合取项 `envOverAt`{.Agda}。
<!--ja-->
**証明** `envSet-mem`{.Agda} により、`envFo n`{.Agda} の充足は、定義域についての、さらにその内側の基底集合についての層化存在量化である。ゴールも層化存在量化なので、`bind♯`{.Agda} が外側を、`map♯`{.Agda} が内側を開き、`recoverFrom`{.Agda} が証人とその等式、および連言肢 `envOverAt`{.Agda} に適用される。
<!--/-->

```agda
  envSet-out n x hx = bind♯ (subst ⟨_⟩♯ (envSet-mem n x) hx .snd) (λ t₁ →
    map♯
      (λ t₂ → recoverFrom n x (t₁ .fst) (t₂ .fst)
                (t₂ .snd .fst) (t₂ .snd .snd .fst) (t₂ .snd .snd .snd))
      (t₁ .snd))
```

</div>
</details>

<!--en-->
## Recap

The set `envSet n`{.Agda} is cut out by separation from a stage that contains the graphs of all environments of length `n`{.Agda} over `B`{.Agda}, using the description `envFo n`{.Agda}. The lemma `envSet-in`{.Agda} puts the graph of every environment into it, and `envSet-out`{.Agda} recovers from any member the environment whose graph it is. The recovery uses all four conjuncts of `envOverAt`{.Agda}: the domain gives an entry at every position, single-valuedness makes it unique, so that `extract`{.Agda} returns it, and the pairs conjunct shows that no other member can occur. Thus the members of `envSet n`{.Agda} are exactly the graphs of environments of length `n`{.Agda} over `B`{.Agda}. The next chapter cuts the satisfaction sets of formulas out of this set by separation.
<!--zh-->
## 小结

集合 `envSet n`{.Agda} 是用描述 `envFo n`{.Agda}，从包含取值于 `B`{.Agda}、长度为 `n`{.Agda} 的所有环境的图的一[层]{.term-ref #stage}中分离出来的。引理 `envSet-in`{.Agda} 把每个环境的图放进它，`envSet-out`{.Agda} 则从任一元素恢复出以它为图的环境。恢复用到 `envOverAt`{.Agda} 的全部四个合取项：定义域在每个位置给出条目，单值性使它唯一，从而 `extract`{.Agda} 能把它交还；有序对合取项则说明不会出现别的元素。因此，`envSet n`{.Agda} 的元素恰是取值于 `B`{.Agda}、长度为 `n`{.Agda} 的环境的图。下一章用分离公理，从这个集合中截出各公式的满足集。
<!--ja-->
## まとめ

集合 `envSet n`{.Agda} は、`B`{.Agda} 上の長さ `n`{.Agda} のすべての環境のグラフを含む段階から、記述 `envFo n`{.Agda} による分出で切り出される。補題 `envSet-in`{.Agda} はすべての環境のグラフをそこに入れ、`envSet-out`{.Agda} は任意の要素から、それをグラフとする環境を復元する。復元は `envOverAt`{.Agda} の四つの連言肢をすべて用いる。定義域は各位置に項目を与え、一価性がそれを一意にするので `extract`{.Agda} がそれを返し、対の連言肢は他の要素が現れないことを示す。したがって、`envSet n`{.Agda} の要素は、`B`{.Agda} 上の長さ `n`{.Agda} の環境のグラフにちょうど一致する。次の章は、この集合から分出によって各論理式の充足集合を切り出す。
<!--/-->
