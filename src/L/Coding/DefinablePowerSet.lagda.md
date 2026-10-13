```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# A formula for the definable power set
<!--zh-->
# 可定义幂集的公式
<!--ja-->
# 定義可能な冪集合を表す論理式
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
The stage that follows a stage in the constructible hierarchy is its definable power set, the collection of subsets that formulas cut out of it. To recognize this operation from inside the constructible universe, a first-order formula has to speak about codes of formulas and about satisfaction. This chapter writes `DefAt`{.Agda}, a formula that holds when one set is the definable power set of another, the carrier occupying a variable slot rather than a constant. Its members are the subsets cut out of the carrier by codes of one-variable formulas through uniform satisfaction, and `DefAt-stage`{.Agda} proves that at a stage of the constructible hierarchy the formula expresses exactly the definable power set of that stage. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
可构造层级中，一[层]{.term-ref #stage}之后的那一[层]{.term-ref #stage}是它的可定义幂集，即由公式从它截出的子集所成的集合。要从可构造宇宙内部识别这一运算，一条一阶公式必须谈论公式的码和满足关系。本章写出 `DefAt`{.Agda}，这条公式在一个集合是另一个集合的可定义幂集时成立，其中载体占据变元槽位而不是常元。它的成员是由一元公式的码经一致满足关系从载体中截出的子集，而 `DefAt-stage`{.Agda} 证明：在可构造层级的某一[层]{.term-ref #stage}上，该公式所表达的恰是这一[层]{.term-ref #stage}的可定义幂集。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
構成可能階層で、ある段階の次の段階は、その定義可能な冪集合、すなわち論理式がそこから切り出す部分集合の集まりである。この操作を構成可能宇宙の内側から認識するには、一階の論理式が論理式の符号と充足関係について語らなければならない。本章は論理式 `DefAt`{.Agda} を書き下す。これは、ある集合が別の集合の定義可能な冪集合であるときに成り立ち、台は定数ではなく変数のスロットに置かれる。その要素は、一変数の論理式の符号から一様な充足関係を通して台から切り出される部分集合であり、`DefAt-stage`{.Agda} は、構成可能階層のある段階でこの論理式が表すのがその段階の定義可能な冪集合ちょうどであることを証明する。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.DefinablePowerSet {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯⁺≡; ∥_∥♯[_]; ∣_∣♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∃̇_ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ; extensionality; Path♯; nullPath; recPath )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( #_ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮̃ʟ; isL; isL-trans; Lset; 𝒟ₒ; 𝒟ₒ-intro; 𝒟ₒ-inv; _⊨̃_ )
open import L.Definability {ℓ} Ω♯r using ( module DefOf )
open import L.Axioms.Basic {ℓ} Ω♯r using ( 𝒟ₒ→isL; LsetS )
open import L.Coding.Model {ℓ} Ω♯r using ( domAt-out )
open import L.Coding.Expressions {ℓ} Ω♯r using ( extAt; extAt-out; extAt-in; extAt-in-both; tagAtL; tagAtL-adequate; sh3 )
open import L.Coding.Environment {ℓ} Ω♯r using ( env )
open import L.Coding.FormulaRecovery {ℓ} Ω♯r using ( keyOf; keyOf-fst )
open import L.Coding.CodeSet {ℓ} ds Ω♯r
  using ( keyArityAtL; keyArityAtL-in; keyArityAtL-out; hasWitnessAt
        ; codeS; keyS; witnessAt-in; witnessAt-out )
open import L.Coding.SatisfactionGraph {ℓ} ds Ω♯r
  using ( satGraphAt; GraphWitAt; graphAt-in; graphAt-out
        ; Bi; Ti; Ci; Ei; NN; ev; numν )
open import L.Coding.EnvironmentTower {ℓ} ds Ω♯r using ( module Tower )
open import L.Coding.Quantification {ℓ} Ω♯r using ( f0; f1; f2; f3; f4; f5; f6; f7; f8; f9 )
open import L.Coding.PinnedRecursion {ℓ} ds Ω♯r using ( module SatSoundC; module SlotHolds )
open import L.Coding.SatisfactionTable {ℓ} ds Ω♯r
  using ( keyʟ; slot; satTable; entry-in )
open import L.Coding.SlotClosure {ℓ} ds Ω♯r using ( slotClosed )
open import L.Coding.Satisfaction {ℓ} ds Ω♯r using ( Sat )
open import L.Coding.SatisfactionBridge {ℓ} ds Ω♯r using ( asConst; defSet-Sat )
open import L.Coding.UniformSatisfaction {ℓ} ds Ω♯r using ( keyBridge; fr; frTags; frTow; frDom )
```

<!--en-->
Elements of the constructible universe are sets together with a proof of constructibility, and `S`{.Agda} is their type. Membership in the cumulative hierarchy is `x ∈ᵗ y`{.Agda}, and satisfaction in the constructible universe is `γ ⊨̃ φ`{.Agda}, the shared satisfaction relation imported from `L.Constructible`{.Agda}. The connectives on truth values, among them the conjunction `_∧̃_`{.Agda}, come from the module `Connectives`{.Agda}.
<!--zh-->
可构造宇宙的元素是带有可构造性证明的集合，`S`{.Agda} 是它们的类型。累积层级中的成员关系记作 `x ∈ᵗ y`{.Agda}，可构造宇宙中的满足关系记作 `γ ⊨̃ φ`{.Agda}，即从 `L.Constructible`{.Agda} 导入的共用满足关系。真值上的联结词，包括合取 `_∧̃_`{.Agda}，来自模块 `Connectives`{.Agda}。
<!--ja-->
構成可能宇宙の要素は、構成可能性の証明を伴う集合であり、`S`{.Agda} はその型である。累積階層での帰属関係は `x ∈ᵗ y`{.Agda}、構成可能宇宙での充足関係は `γ ⊨̃ φ`{.Agda} と書く。この充足関係は `L.Constructible`{.Agda} から取り込む共有のものである。真理値の結合子は、連言 `_∧̃_`{.Agda} を含めて、モジュール `Connectives`{.Agda} から来る。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
## One-entry environments

A formula with one free variable is evaluated at an environment that assigns a set to that variable. In the coding, an environment is a set of pairs, each pairing the numeral of a variable with its value, so the environment of a single variable assigned the set `y`{.Agda} has exactly one member, the pair of the numeral 0 and `y`{.Agda}. This section defines that environment and a formula that recognizes it.
<!--zh-->
## 单条目环境

只有一个自由变元的公式，在给该变元指派一个集合的环境中求值。在编码里，环境是由对组成的集合，每个对把一个变元的数码与它的取值配对，所以把集合 `y`{.Agda} 指派给单个变元的环境恰有一个成员，即数码 0 与 `y`{.Agda} 的对。本节定义这个环境，以及识别它的一条公式。
<!--ja-->
## 一項目の環境

自由変数を一つもつ論理式は、その変数に集合を割り当てる環境で評価される。符号化では、環境は対の集合であり、各対は変数の数項とその値を組にするので、単一の変数に集合 `y`{.Agda} を割り当てる環境は、数項 0 と `y`{.Agda} の対というただ一つの要素をもつ。本節ではこの環境と、それを認識する論理式を定義する。
<!--/-->

<!--en-->
**Construction** (`envOne`{.Agda}) The one-entry environment of the set `y`{.Agda} is the environment of the constant assignment on one variable.
<!--zh-->
**构造** (`envOne`{.Agda}) 集合 `y`{.Agda} 的单条目环境，是一个变元上常值指派的环境。
<!--ja-->
**構成** (`envOne`{.Agda}) 集合 `y`{.Agda} の一項目の環境は、一つの変数上の定値の割当ての環境である。
<!--/-->

```agda
envOne : V♯ → V♯
envOne y = env {1} (λ _ → y)
```

<!--en-->
**Construction** (`envOneAt`{.Agda}) The formula `envOneAt e y`{.Agda} says that the set at position `e`{.Agda} is the one-entry environment of the set at position `y`{.Agda}. It describes the set by extension, through `extAt`{.Agda}: a set has exactly the members that are the pair of the numeral 0 with the entry at `y`{.Agda}, as the tag reader `tagAtL`{.Agda} expresses.
<!--zh-->
**构造** (`envOneAt`{.Agda}) 公式 `envOneAt e y`{.Agda} 说位置 `e`{.Agda} 处的集合是位置 `y`{.Agda} 处集合的单条目环境。它通过 `extAt`{.Agda} 按外延描述这个集合：该集合恰以数码 0 与 `y`{.Agda} 处元素的对为成员，这一条件由标签读式 `tagAtL`{.Agda} 表达。
<!--ja-->
**構成** (`envOneAt`{.Agda}) 論理式 `envOneAt e y`{.Agda} は、位置 `e`{.Agda} の集合が位置 `y`{.Agda} の集合の一項目の環境であることを述べる。それは `extAt`{.Agda} を通して集合を外延で記述する。集合の要素は、数項 0 と `y`{.Agda} の要素の対だけであり、これをタグの読解式 `tagAtL`{.Agda} が表現する。
<!--/-->

```agda
envOneAt : ∀ {n} → Fin n → Fin n → Formula S n
envOneAt e y = extAt e (tagAtL zero 0 (suc y))
```

<!--en-->
The two readings of `envOneAt`{.Agda} are proved for fixed positions `e`{.Agda} and `y`{.Agda} and a fixed environment `γ`{.Agda}. We write `E`{.Agda} for the element at `e`{.Agda} and `v`{.Agda} for the underlying set of the element at `y`{.Agda}.
<!--zh-->
`envOneAt`{.Agda} 的两个读法，对固定的位置 `e`{.Agda} 与 `y`{.Agda} 以及固定的环境 `γ`{.Agda} 证明。我们用 `E`{.Agda} 记 `e`{.Agda} 处的元素，用 `v`{.Agda} 记 `y`{.Agda} 处元素的[底层]{.gloss}集合。
<!--ja-->
`envOneAt`{.Agda} の二つの読解は、固定された位置 `e`{.Agda} と `y`{.Agda}、固定された環境 `γ`{.Agda} について証明する。`e`{.Agda} の要素を `E`{.Agda}、`y`{.Agda} の要素の基礎となる集合を `v`{.Agda} と書く。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (e y : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`E`{.Agda} `v`{.Agda}) The two abbreviations of the section.

- `E`{.Agda} The element at `e`{.Agda}.
- `v`{.Agda} The underlying set of the element at `y`{.Agda}.
<!--zh-->
**构造** (`E`{.Agda} `v`{.Agda}) 本节的两个简写。

- `E`{.Agda} `e`{.Agda} 处的元素。
- `v`{.Agda} `y`{.Agda} 处元素的[底层]{.gloss}集合。
<!--ja-->
**構成** (`E`{.Agda} `v`{.Agda}) 本節の二つの略記。

- `E`{.Agda} `e`{.Agda} の要素。
- `v`{.Agda} `y`{.Agda} の要素の基礎となる集合。
<!--/-->

```agda
  private
    E : S
    E = lookup e γ
    v : V♯
    v = (lookup y γ) .fst
```

<!--en-->
**Lemma** (`readEntry`{.Agda}) A member of `envOne v`{.Agda} is the pair of the numeral 0 and `v`{.Agda}. Membership in `envOne v`{.Agda} is a sheaf existential over the single index, so `recPath`{.Agda} opens it, and the only index gives the pair.
<!--zh-->
**引理** (`readEntry`{.Agda}) `envOne v`{.Agda} 的成员是数码 0 与 `v`{.Agda} 的对。属于 `envOne v`{.Agda} 是对唯一下标的层化存在量化，所以 `recPath`{.Agda} 将其打开，唯一的下标给出这个对。
<!--ja-->
**補題** (`readEntry`{.Agda}) `envOne v`{.Agda} の要素は、数項 0 と `v`{.Agda} の対である。`envOne v`{.Agda} への所属は、唯一の添字についての層化存在量化なので、`recPath`{.Agda} がそれを開き、唯一の添字がこの対を与える。
<!--/-->

```agda
    readEntry : (z : S) → z .fst ∈ᵗ envOne v → z .fst ≡ pr (# 0) v
    readEntry z = recPath (z .fst) (pr (# 0) v)
      (λ { (lift zero , q) → sym q ; (lift (suc ()) , _) })
```

<!--en-->
**Lemma** (`entry∈`{.Agda}) Conversely, that pair belongs to `envOne v`{.Agda}, by the single index.
<!--zh-->
**引理** (`entry∈`{.Agda}) 反过来，这个对属于 `envOne v`{.Agda}，由唯一的下标得到。
<!--ja-->
**補題** (`entry∈`{.Agda}) 逆に、この対は唯一の添字により `envOne v`{.Agda} に属する。
<!--/-->

```agda
    entry∈ : (z : S) → z .fst ≡ pr (# 0) v → z .fst ∈ᵗ envOne v
    entry∈ z q = ∣ lift zero , sym q ∣♯
```

<!--en-->
**Lemma** (`envOneAt-in`{.Agda}) If the set at `e`{.Agda} is `envOne v`{.Agda}, then `γ`{.Agda} satisfies `envOneAt e y`{.Agda}.
<!--zh-->
**引理** (`envOneAt-in`{.Agda}) 若 `e`{.Agda} 处的集合是 `envOne v`{.Agda}，则 `γ`{.Agda} 满足 `envOneAt e y`{.Agda}。
<!--ja-->
**補題** (`envOneAt-in`{.Agda}) `e`{.Agda} の集合が `envOne v`{.Agda} なら、`γ`{.Agda} は `envOneAt e y`{.Agda} を充足する。
<!--/-->

```agda
  envOneAt-in : E .fst ≡ envOne v → ⟨ γ ⊨̃ envOneAt e y ⟩♯
```

<!--en-->
**Proof** The lemma `extAt-in-both`{.Agda} asks for the two implications between membership in the set and satisfaction of the tag reader, which we name `fwd`{.Agda} and `bwd`{.Agda}. The adequacy theorem `tagAtL-adequate`{.Agda} identifies the satisfaction of the tag reader with the equation of the entry with the pair, so both implications are transports along it.
<!--zh-->
**证明** 引理 `extAt-in-both`{.Agda} 要求给出集合成员关系与标签读式的满足之间的两个蕴含，记作 `fwd`{.Agda} 与 `bwd`{.Agda}。充分性定理 `tagAtL-adequate`{.Agda} 把标签读式的满足等同于该元素等于这个对，所以两个蕴含都是沿它的传输。
<!--ja-->
**証明** 補題 `extAt-in-both`{.Agda} は、集合への所属とタグの読解式の充足の間の二つの含意を要求する。これを `fwd`{.Agda} と `bwd`{.Agda} と名付ける。妥当性定理 `tagAtL-adequate`{.Agda} がタグの読解式の充足を、要素がこの対に等しいことと同一視するので、どちらの含意もそれに沿った輸送である。
<!--/-->

```agda
  envOneAt-in q = extAt-in-both e (tagAtL zero 0 (suc y)) γ fwd bwd
    where
```

<!--en-->
The direction `fwd`{.Agda} reads the entry with `readEntry`{.Agda}, after rewriting the membership along the hypothesis.
<!--zh-->
方向 `fwd`{.Agda} 在沿假设改写成员关系之后，用 `readEntry`{.Agda} 读出这个元素。
<!--ja-->
向き `fwd`{.Agda} は、仮定に沿って所属を書き換えた後、`readEntry`{.Agda} で要素を読み取る。
<!--/-->

```agda
    fwd : (z : S) → z .fst ∈ᵗ E .fst → ⟨ (z ∷ γ) ⊨̃ tagAtL zero 0 (suc y) ⟩♯
    fwd z z∈ = subst ⟨_⟩♯ (sym (tagAtL-adequate zero 0 (suc y) (z ∷ γ)))
      (readEntry z (subst (λ w → z .fst ∈ᵗ w) q z∈))
```

<!--en-->
The direction `bwd`{.Agda} goes the other way, with `entry∈`{.Agda}.
<!--zh-->
方向 `bwd`{.Agda} 反过来走，用的是 `entry∈`{.Agda}。
<!--ja-->
向き `bwd`{.Agda} は逆向きで、`entry∈`{.Agda} を用いる。
<!--/-->

```agda
    bwd : (z : S) → ⟨ (z ∷ γ) ⊨̃ tagAtL zero 0 (suc y) ⟩♯ → z .fst ∈ᵗ E .fst
    bwd z h = subst (λ w → z .fst ∈ᵗ w) (sym q)
      (entry∈ z (subst ⟨_⟩♯ (tagAtL-adequate zero 0 (suc y) (z ∷ γ)) h))
```

<!--en-->
**Lemma** (`envOneAt-out`{.Agda}) Conversely, if `γ`{.Agda} satisfies `envOneAt e y`{.Agda}, then the set at `e`{.Agda} is `envOne v`{.Agda}.
<!--zh-->
**引理** (`envOneAt-out`{.Agda}) 反过来，若 `γ`{.Agda} 满足 `envOneAt e y`{.Agda}，则 `e`{.Agda} 处的集合是 `envOne v`{.Agda}。
<!--ja-->
**補題** (`envOneAt-out`{.Agda}) 逆に、`γ`{.Agda} が `envOneAt e y`{.Agda} を充足するなら、`e`{.Agda} の集合は `envOne v`{.Agda} である。
<!--/-->

```agda
  envOneAt-out : ⟨ γ ⊨̃ envOneAt e y ⟩♯ → E .fst ≡ envOne v
```

<!--en-->
**Proof** The two sets are equal by extensionality, which leaves an inclusion in each direction, `sub₁`{.Agda} and `sub₂`{.Agda}.
<!--zh-->
**证明** 由外延性，两个集合相等，只需证明两个方向上的包含，记作 `sub₁`{.Agda} 与 `sub₂`{.Agda}。
<!--ja-->
**証明** 外延性により二つの集合は等しく、各向きの包含 `sub₁`{.Agda} と `sub₂`{.Agda} が残る。
<!--/-->

```agda
  envOneAt-out h = extensionality (E .fst) (envOne v) sub₁ sub₂
    where
```

<!--en-->
For `sub₁`{.Agda}, a member `w`{.Agda} of `E`{.Agda} is constructible by transitivity, so `extAt-out`{.Agda} gives the tag reader at the element `wS`{.Agda}, and `entry∈`{.Agda} puts it in `envOne v`{.Agda}.
<!--zh-->
对 `sub₁`{.Agda}：`E`{.Agda} 的成员 `w`{.Agda} 由传递性是可构造的，所以 `extAt-out`{.Agda} 在元素 `wS`{.Agda} 处给出标签读式，而 `entry∈`{.Agda} 把它放进 `envOne v`{.Agda}。
<!--ja-->
`sub₁`{.Agda} については、`E`{.Agda} の要素 `w`{.Agda} は推移性により構成可能なので、`extAt-out`{.Agda} が要素 `wS`{.Agda} でタグの読解式を与え、`entry∈`{.Agda} がそれを `envOne v`{.Agda} に入れる。
<!--/-->

```agda
    sub₁ : (w : V♯) → w ∈ᵗ E .fst → w ∈ᵗ envOne v
    sub₁ w w∈ = entry∈ wS (subst ⟨_⟩♯
        (tagAtL-adequate zero 0 (suc y) (wS ∷ γ))
        (extAt-out e (tagAtL zero 0 (suc y)) γ h wS w∈))
      where
```

<!--en-->
The element `wS`{.Agda} is `w`{.Agda} packaged with its constructibility.
<!--zh-->
元素 `wS`{.Agda} 是 `w`{.Agda} 连同它的可构造性。
<!--ja-->
要素 `wS`{.Agda} は、構成可能性を伴う `w`{.Agda} である。
<!--/-->

```agda
      wS : S
      wS = w , isL-trans {x = E .fst} {y = w} w∈ (E .snd)
```

<!--en-->
The second inclusion, `sub₂`{.Agda}, takes a member of `envOne v`{.Agda} to a member of `E`{.Agda}.
<!--zh-->
第二个包含 `sub₂`{.Agda} 把 `envOne v`{.Agda} 的成员送到 `E`{.Agda} 的成员。
<!--ja-->
第二の包含 `sub₂`{.Agda} は、`envOne v`{.Agda} の要素を `E`{.Agda} の要素へ送る。
<!--/-->

```agda
    sub₂ : (w : V♯) → w ∈ᵗ envOne v → w ∈ᵗ E .fst
```

<!--en-->
A member of `envOne v`{.Agda} is again opened by `recΩ`{.Agda} and is the entry of the single index. That entry is the underlying set of `keyOf 0 (lookup y γ)`{.Agda}, which belongs to `E`{.Agda} by `extAt-in`{.Agda}, since it satisfies the tag reader.
<!--zh-->
`envOne v`{.Agda} 的成员同样由 `recΩ`{.Agda} 打开，是唯一下标处的元素。这个元素是 `keyOf 0 (lookup y γ)`{.Agda} 的[底层]{.gloss}集合，而后者满足标签读式，所以由 `extAt-in`{.Agda} 属于 `E`{.Agda}。
<!--ja-->
`envOne v`{.Agda} の要素を同じく `recΩ`{.Agda} で開くと、それは唯一の添字の項目である。この項目は `keyOf 0 (lookup y γ)`{.Agda} の基礎となる集合であり、それはタグの読解式を満たすので、`extAt-in`{.Agda} により `E`{.Agda} に属する。
<!--/-->

```agda
    sub₂ w = recΩ (w ∈ E .fst)
        (λ { (lift zero , q) →
               subst (λ u → u ∈ᵗ E .fst) (keyOf-fst 0 (lookup y γ) ∙ q) hasKey
           ; (lift (suc ()) , _) })
      where
```

<!--en-->
The membership of that key in `E`{.Agda} is the auxiliary fact `hasKey`{.Agda}.
<!--zh-->
这个键属于 `E`{.Agda}，是辅助事实 `hasKey`{.Agda}。
<!--ja-->
この鍵が `E`{.Agda} に属することが、補助的な事実 `hasKey`{.Agda} である。
<!--/-->

```agda
      hasKey : (keyOf 0 (lookup y γ)) .fst ∈ᵗ E .fst
      hasKey = extAt-in e (tagAtL zero 0 (suc y)) γ h (keyOf 0 (lookup y γ))
        (subst ⟨_⟩♯
          (sym (tagAtL-adequate zero 0 (suc y) (keyOf 0 (lookup y γ) ∷ γ)))
          (keyOf-fst 0 (lookup y γ)))
```

</div>
</details>

<!--en-->
## The set that a value defines

The subset of a set `w`{.Agda} cut out by a formula consists of the members `z`{.Agda} of `w`{.Agda} whose one-entry environment belongs to the satisfaction set of the formula. The formula `DefinesAt`{.Agda} says this about three positions: the candidate subset `x`{.Agda}, the carrier `w`{.Agda} and the value `v`{.Agda}, to be read as a satisfaction set.
<!--zh-->
## 由取值定义的集合

公式从集合 `w`{.Agda} 截出的子集，由 `w`{.Agda} 中那些单条目环境属于该公式满足集的成员 `z`{.Agda} 组成。公式 `DefinesAt`{.Agda} 对三个位置说出这一点：候选子集 `x`{.Agda}、载体 `w`{.Agda} 和取值 `v`{.Agda} (将被读作满足集)。
<!--ja-->
## 値が定義する集合

集合 `w`{.Agda} から論理式が切り出す部分集合は、一項目の環境がその論理式の充足集合に属する `w`{.Agda} の要素 `z`{.Agda} からなる。論理式 `DefinesAt`{.Agda} は、候補の部分集合 `x`{.Agda}、台 `w`{.Agda}、値 `v`{.Agda} (充足集合として読まれる) の三つの位置についてこれを述べる。
<!--/-->

<!--en-->
**Definition** (`DefinesAt`{.Agda}) The formula `DefinesAt x w v`{.Agda} describes the set at `x`{.Agda} by extension. A set `z`{.Agda} is a member when `z`{.Agda} belongs to the set at `w`{.Agda}, and some set that satisfies `envOneAt`{.Agda} for `z`{.Agda}, that is, the one-entry environment of `z`{.Agda}, belongs to the set at `v`{.Agda}.
<!--zh-->
**定义** (`DefinesAt`{.Agda}) 公式 `DefinesAt x w v`{.Agda} 按外延描述 `x`{.Agda} 处的集合。集合 `z`{.Agda} 是成员，当且仅当 `z`{.Agda} 属于 `w`{.Agda} 处的集合，并且某个对 `z`{.Agda} 满足 `envOneAt`{.Agda} 的集合，即 `z`{.Agda} 的单条目环境，属于 `v`{.Agda} 处的集合。
<!--ja-->
**定義** (`DefinesAt`{.Agda}) 論理式 `DefinesAt x w v`{.Agda} は、`x`{.Agda} の集合を外延で記述する。集合 `z`{.Agda} が要素であるのは、`z`{.Agda} が `w`{.Agda} の集合に属し、かつ `z`{.Agda} について `envOneAt`{.Agda} を満たす集合、すなわち `z`{.Agda} の一項目の環境が `v`{.Agda} の集合に属するときである。
<!--/-->

```agda
DefinesAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
DefinesAt x w v = extAt x ( (var zero ∈̇ var (suc w))
                          ∧̇ ∃̇ ( envOneAt zero (suc zero)
                               ∧̇ (var zero ∈̇ var (suc (suc v))) ) )
```

<!--en-->
The readings are proved for fixed positions `x`{.Agda}, `w`{.Agda}, `v`{.Agda} and an environment `γ`{.Agda}. The membership condition on the host side is `Holds`{.Agda}.
<!--zh-->
这些读法对固定的位置 `x`{.Agda}、`w`{.Agda}、`v`{.Agda} 与环境 `γ`{.Agda} 证明。宿主一侧的成员条件是 `Holds`{.Agda}。
<!--ja-->
これらの読解は、固定された位置 `x`{.Agda}、`w`{.Agda}、`v`{.Agda} と環境 `γ`{.Agda} について証明する。ホスト側の所属の条件は `Holds`{.Agda} である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (x w v : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`inner`{.Agda} `body`{.Agda}) The two conditions that the extension `DefinesAt`{.Agda} imposes on each member.

- `inner`{.Agda} Some one-entry environment of the candidate belongs to the set at `v`{.Agda}.
- `body`{.Agda} The candidate belongs to the set at `w`{.Agda}, and `inner`{.Agda} holds.
<!--zh-->
**构造** (`inner`{.Agda} `body`{.Agda}) 外延式 `DefinesAt`{.Agda} 对每个成员所施加的两个条件。

- `inner`{.Agda} 候选元素的某个单条目环境属于 `v`{.Agda} 处的集合。
- `body`{.Agda} 候选元素属于 `w`{.Agda} 处的集合，并且 `inner`{.Agda} 成立。
<!--ja-->
**構成** (`inner`{.Agda} `body`{.Agda}) 外延式 `DefinesAt`{.Agda} が各要素に課す二つの条件。

- `inner`{.Agda} 候補の一項目の環境の一つが `v`{.Agda} の集合に属する。
- `body`{.Agda} 候補が `w`{.Agda} の集合に属し、かつ `inner`{.Agda} が成り立つ。
<!--/-->

```agda
  private
    inner : Formula S (suc n)
    inner = ∃̇ (envOneAt zero (suc zero) ∧̇ (var zero ∈̇ var (suc (suc v))))

    body : Formula S (suc n)
    body = (var zero ∈̇ var (suc w)) ∧̇ inner
```

<!--en-->
**Definition** (`Holds`{.Agda}) The host-level condition on `z`{.Agda}: it belongs to the set at `w`{.Agda}, and its one-entry environment belongs to the set at `v`{.Agda}.
<!--zh-->
**定义** (`Holds`{.Agda}) `z`{.Agda} 的宿主一侧条件：它属于 `w`{.Agda} 处的集合，并且它的单条目环境属于 `v`{.Agda} 处的集合。
<!--ja-->
**定義** (`Holds`{.Agda}) `z`{.Agda} についてのホスト側の条件。`z`{.Agda} は `w`{.Agda} の集合に属し、その一項目の環境は `v`{.Agda} の集合に属する。
<!--/-->

```agda
    Holds : S → Type (ℓ-suc ℓ)
    Holds z = z .fst ∈ᵗ (lookup w γ) .fst
              × envOne (z .fst) ∈ᵗ (lookup v γ) .fst
```

<!--en-->
**Lemma** (`readInner`{.Agda}) A satisfaction of `inner`{.Agda} at `z`{.Agda} gives the membership of the one-entry environment of `z`{.Agda} in the set at `v`{.Agda}.
<!--zh-->
**引理** (`readInner`{.Agda}) `inner`{.Agda} 在 `z`{.Agda} 处的满足，给出 `z`{.Agda} 的单条目环境属于 `v`{.Agda} 处的集合。
<!--ja-->
**補題** (`readInner`{.Agda}) `z`{.Agda} での `inner`{.Agda} の充足は、`z`{.Agda} の一項目の環境が `v`{.Agda} の集合に属することを与える。
<!--/-->

```agda
    readInner : (z : S) → ⟨ (z ∷ γ) ⊨̃ inner ⟩♯
              → envOne (z .fst) ∈ᵗ (lookup v γ) .fst
```

<!--en-->
**Proof** The goal is a membership, hence a null proposition, so `recΩ`{.Agda} opens the existential of `inner`{.Agda}.
<!--zh-->
**证明** 目标是成员关系，因此是零化命题，所以 `recΩ`{.Agda} 打开 `inner`{.Agda} 的存在量词。
<!--ja-->
**証明** ゴールは所属、したがって零化命題なので、`recΩ`{.Agda} が `inner`{.Agda} の存在量化子を開く。
<!--/-->

```agda
    readInner z = recΩ (envOne (z .fst) ∈ (lookup v γ) .fst) step
      where
```

<!--en-->
For a witness `E`{.Agda}, the lemma `envOneAt-out`{.Agda} identifies `E`{.Agda} with the one-entry environment of `z`{.Agda}, and we transport the membership of `E`{.Agda}.
<!--zh-->
对见证 `E`{.Agda}，引理 `envOneAt-out`{.Agda} 把 `E`{.Agda} 等同于 `z`{.Agda} 的单条目环境，我们沿它传输 `E`{.Agda} 的成员关系。
<!--ja-->
証人 `E`{.Agda} について、補題 `envOneAt-out`{.Agda} が `E`{.Agda} を `z`{.Agda} の一項目の環境と同一視し、それに沿って `E`{.Agda} の所属を輸送する。
<!--/-->

```agda
      step : Σ[ E ∶ S ] ⟨ (E ∷ z ∷ γ)
               ⊨̃ (envOneAt zero (suc zero) ∧̇ (var zero ∈̇ var (suc (suc v)))) ⟩♯
           → envOne (z .fst) ∈ᵗ (lookup v γ) .fst
      step (E , (hE , E∈)) = subst (λ u → u ∈ᵗ (lookup v γ) .fst)
        (envOneAt-out zero (suc zero) (E ∷ z ∷ γ) hE) E∈
```

<!--en-->
**Lemma** (`fillInner`{.Agda}) Conversely, the membership of the one-entry environment of `z`{.Agda} in the set at `v`{.Agda} gives a satisfaction of `inner`{.Agda} at `z`{.Agda}.
<!--zh-->
**引理** (`fillInner`{.Agda}) 反过来，`z`{.Agda} 的单条目环境属于 `v`{.Agda} 处的集合，给出 `inner`{.Agda} 在 `z`{.Agda} 处的满足。
<!--ja-->
**補題** (`fillInner`{.Agda}) 逆に、`z`{.Agda} の一項目の環境が `v`{.Agda} の集合に属するなら、`z`{.Agda} での `inner`{.Agda} の充足が得られる。
<!--/-->

```agda
    fillInner : (z : S) → envOne (z .fst) ∈ᵗ (lookup v γ) .fst
              → ⟨ (z ∷ γ) ⊨̃ inner ⟩♯
```

<!--en-->
**Proof** The witness is the one-entry environment itself, with `envOneAt-in`{.Agda} and the hypothesis as its conditions.
<!--zh-->
**证明** 见证是单条目环境本身，条件由 `envOneAt-in`{.Agda} 和假设给出。
<!--ja-->
**証明** 証人は一項目の環境そのものであり、その条件は `envOneAt-in`{.Agda} と仮定が与える。
<!--/-->

```agda
    fillInner z h =
      ∣ E , (envOneAt-in zero (suc zero) (E ∷ z ∷ γ) refl , h) ∣♯
      where
```

<!--en-->
The witness has to be an element of `S`{.Agda}. It is constructible, because it is a member of the constructible set at `v`{.Agda}.
<!--zh-->
见证必须是 `S`{.Agda} 的元素。它是可构造的，因为它是可构造集合 `v`{.Agda} 的成员。
<!--ja-->
証人は `S`{.Agda} の要素でなければならない。それは構成可能集合 `v`{.Agda} の要素なので、構成可能である。
<!--/-->

```agda
      E : S
      E = envOne (z .fst)
        , isL-trans {x = (lookup v γ) .fst} {y = envOne (z .fst)} h
            ((lookup v γ) .snd)
```

<!--en-->
**Lemma** (`DefinesAt-out`{.Agda}) If `γ`{.Agda} satisfies `DefinesAt x w v`{.Agda}, then every member `z`{.Agda} of the set at `x`{.Agda} satisfies `Holds`{.Agda}.
<!--zh-->
**引理** (`DefinesAt-out`{.Agda}) 若 `γ`{.Agda} 满足 `DefinesAt x w v`{.Agda}，则 `x`{.Agda} 处集合的每个成员 `z`{.Agda} 都满足 `Holds`{.Agda}。
<!--ja-->
**補題** (`DefinesAt-out`{.Agda}) `γ`{.Agda} が `DefinesAt x w v`{.Agda} を充足するなら、`x`{.Agda} の集合の各要素 `z`{.Agda} は `Holds`{.Agda} を満たす。
<!--/-->

```agda
  DefinesAt-out : ⟨ γ ⊨̃ DefinesAt x w v ⟩♯
                → (z : S) → z .fst ∈ᵗ (lookup x γ) .fst → Holds z
```

<!--en-->
**Proof** The lemma `extAt-out`{.Agda} gives the body at `z`{.Agda}. Its first conjunct is the membership in the set at `w`{.Agda}, and its second is converted by `readInner`{.Agda}.
<!--zh-->
**证明** 引理 `extAt-out`{.Agda} 给出 `z`{.Agda} 处的主体。它的第一个合取支是属于 `w`{.Agda} 处集合，第二个由 `readInner`{.Agda} 转换。
<!--ja-->
**証明** 補題 `extAt-out`{.Agda} が `z`{.Agda} での本体を与える。その第一の連言の項は `w`{.Agda} の集合への所属であり、第二の項は `readInner`{.Agda} で変換される。
<!--/-->

```agda
  DefinesAt-out h z z∈ = hz .fst , readInner z (hz .snd)
    where
    hz : ⟨ (z ∷ γ) ⊨̃ body ⟩♯
    hz = extAt-out x body γ h z z∈
```

<!--en-->
**Lemma** (`DefinesAt-in`{.Agda}) Conversely, if `γ`{.Agda} satisfies `DefinesAt x w v`{.Agda} and `z`{.Agda} satisfies `Holds`{.Agda}, then `z`{.Agda} belongs to the set at `x`{.Agda}.
<!--zh-->
**引理** (`DefinesAt-in`{.Agda}) 反过来，若 `γ`{.Agda} 满足 `DefinesAt x w v`{.Agda} 且 `z`{.Agda} 满足 `Holds`{.Agda}，则 `z`{.Agda} 属于 `x`{.Agda} 处的集合。
<!--ja-->
**補題** (`DefinesAt-in`{.Agda}) 逆に、`γ`{.Agda} が `DefinesAt x w v`{.Agda} を充足し、`z`{.Agda} が `Holds`{.Agda} を満たすなら、`z`{.Agda} は `x`{.Agda} の集合に属する。
<!--/-->

```agda
  DefinesAt-in : ⟨ γ ⊨̃ DefinesAt x w v ⟩♯
               → (z : S) → Holds z → z .fst ∈ᵗ (lookup x γ) .fst
```

<!--en-->
**Proof** The lemma `extAt-in`{.Agda} asks for the body at `z`{.Agda}, which is the first condition together with `fillInner`{.Agda} applied to the second.
<!--zh-->
**证明** 引理 `extAt-in`{.Agda} 要求 `z`{.Agda} 处的主体，它由第一个条件和对第二个条件施用 `fillInner`{.Agda} 构成。
<!--ja-->
**証明** 補題 `extAt-in`{.Agda} は `z`{.Agda} での本体を要求し、それは第一の条件と、第二の条件に `fillInner`{.Agda} を適用したものからなる。
<!--/-->

```agda
  DefinesAt-in h z (hw , hv) =
    extAt-in x body γ h z (hw , fillInner z hv)
```

<!--en-->
**Lemma** (`DefinesAt-both`{.Agda}) The two implications between membership in the set at `x`{.Agda} and `Holds`{.Agda} give a satisfaction of `DefinesAt x w v`{.Agda}.
<!--zh-->
**引理** (`DefinesAt-both`{.Agda}) `x`{.Agda} 处集合的成员关系与 `Holds`{.Agda} 之间的两个蕴含，给出 `DefinesAt x w v`{.Agda} 的满足。
<!--ja-->
**補題** (`DefinesAt-both`{.Agda}) `x`{.Agda} の集合への所属と `Holds`{.Agda} の間の二つの含意は、`DefinesAt x w v`{.Agda} の充足を与える。
<!--/-->

```agda
  DefinesAt-both : ((z : S) → z .fst ∈ᵗ (lookup x γ) .fst → Holds z)
                 → ((z : S) → Holds z → z .fst ∈ᵗ (lookup x γ) .fst)
                 → ⟨ γ ⊨̃ DefinesAt x w v ⟩♯
```

<!--en-->
**Proof** This is `extAt-in-both`{.Agda}, with `fillInner`{.Agda} and `readInner`{.Agda} converting `Holds`{.Agda} to the body and back.
<!--zh-->
**证明** 这是 `extAt-in-both`{.Agda}，其中 `fillInner`{.Agda} 与 `readInner`{.Agda} 在 `Holds`{.Agda} 和主体之间来回转换。
<!--ja-->
**証明** これは `extAt-in-both`{.Agda} であり、`fillInner`{.Agda} と `readInner`{.Agda} が `Holds`{.Agda} と本体の間を行き来して変換する。
<!--/-->

```agda
  DefinesAt-both f g = extAt-in-both x body γ
    (λ z z∈ → f z z∈ .fst , fillInner z (f z z∈ .snd))
    (λ z h → g z (h .fst , readInner z (h .snd)))
```

</div>
</details>

<!--en-->
## Codes of one-variable formulas

Subsets are cut out by formulas, and the formula is presented to the object language by its key, as in the satisfaction table. The formula `isCodeAt`{.Agda} says that the set at `c`{.Agda} is such a key for a formula with one free variable over the members of the set at `w`{.Agda}.
<!--zh-->
## 一元公式的码

子集由公式截出，而公式以它的键呈现给对象语言，如同在满足关系表中那样。公式 `isCodeAt`{.Agda} 说 `c`{.Agda} 处的集合是一条以 `w`{.Agda} 处集合的成员为常元的一元公式的键。
<!--ja-->
## 一変数の論理式の符号

部分集合は論理式が切り出し、論理式は充足関係表の場合と同じく、その鍵によって対象言語に提示される。論理式 `isCodeAt`{.Agda} は、`c`{.Agda} の集合が、`w`{.Agda} の集合の要素を定数とする一変数の論理式の鍵であることを述べる。
<!--/-->

<!--en-->
**Definition** (`isCodeAt`{.Agda}) The formula `isCodeAt c w`{.Agda} conjoins two conditions: the key at `c`{.Agda} has arity 1, by `keyArityAtL`{.Agda}, and some formula over the members of the set at `w`{.Agda} has that key, by `hasWitnessAt`{.Agda}.
<!--zh-->
**定义** (`isCodeAt`{.Agda}) 公式 `isCodeAt c w`{.Agda} 合取两个条件：`c`{.Agda} 处的键的元数为 1 (由 `keyArityAtL`{.Agda} 表达)，并且存在以 `w`{.Agda} 处集合的成员为常元的公式以它为键 (由 `hasWitnessAt`{.Agda} 表达)。
<!--ja-->
**定義** (`isCodeAt`{.Agda}) 論理式 `isCodeAt c w`{.Agda} は二つの条件の連言である。`c`{.Agda} の鍵のアリティが 1 であること (`keyArityAtL`{.Agda})、そして `w`{.Agda} の集合の要素を定数とするある論理式がその鍵をもつこと (`hasWitnessAt`{.Agda}) である。
<!--/-->

```agda
isCodeAt : ∀ {n} → Fin n → Fin n → Formula S n
isCodeAt c w = keyArityAtL c 1 ∧̇ hasWitnessAt w c
```

<!--en-->
The readings are proved for a fixed set `A`{.Agda}, which is the set that the position `w`{.Agda} holds.
<!--zh-->
这些读法对固定的集合 `A`{.Agda} 证明，位置 `w`{.Agda} 保存的就是这个集合。
<!--ja-->
これらの読解は、固定された集合 `A`{.Agda} について証明する。位置 `w`{.Agda} が保持するのがこの集合である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`codeAt-in`{.Agda}) If the position `w`{.Agda} holds `A`{.Agda} and the position `c`{.Agda} holds the key of a formula `ψ`{.Agda} with one free variable over `A`{.Agda}, then `isCodeAt c w`{.Agda} holds. The arity condition is `keyArityAtL-in`{.Agda} at the code of `ψ`{.Agda}, and the witness condition is `witnessAt-in`{.Agda}.
<!--zh-->
**引理** (`codeAt-in`{.Agda}) 若位置 `w`{.Agda} 保存 `A`{.Agda}，位置 `c`{.Agda} 保存以 `A`{.Agda} 的成员为常元的一元公式 `ψ`{.Agda} 的键，则 `isCodeAt c w`{.Agda} 成立。元数条件是 `ψ`{.Agda} 的码处的 `keyArityAtL-in`{.Agda}，见证条件是 `witnessAt-in`{.Agda}。
<!--ja-->
**補題** (`codeAt-in`{.Agda}) 位置 `w`{.Agda} が `A`{.Agda} を保持し、位置 `c`{.Agda} が `A`{.Agda} の要素を定数とする一変数の論理式 `ψ`{.Agda} の鍵を保持するなら、`isCodeAt c w`{.Agda} が成り立つ。アリティの条件は `ψ`{.Agda} の符号での `keyArityAtL-in`{.Agda}、証人の条件は `witnessAt-in`{.Agda} である。
<!--/-->

```agda
  codeAt-in : ∀ {n} (c w : Fin n) (γ : Vec S n)
            → (lookup w γ) .fst ≡ A .fst
            → (ψ : Formula ⟪ A .fst ⟫ 1) → (lookup c γ) .fst ≡ (keyS A ψ) .fst
            → ⟨ γ ⊨̃ isCodeAt c w ⟩♯
```

<!--en-->
**Proof** The arity condition is `keyArityAtL-in`{.Agda} at the code of `ψ`{.Agda}, and the witness condition is `witnessAt-in`{.Agda}.
<!--zh-->
**证明** 元数条件是 `ψ`{.Agda} 的码处的 `keyArityAtL-in`{.Agda}，见证条件是 `witnessAt-in`{.Agda}。
<!--ja-->
**証明** アリティの条件は `ψ`{.Agda} の符号での `keyArityAtL-in`{.Agda}、証人の条件は `witnessAt-in`{.Agda} である。
<!--/-->

```agda
  codeAt-in c w γ qw ψ qc =
    keyArityAtL-in c 1 γ (codeS A ψ) qc , witnessAt-in A w c γ ψ qw qc
```

<!--en-->
**Lemma** (`codeAt-out`{.Agda}) Conversely, a satisfaction of `isCodeAt c w`{.Agda} gives, under the sheaf existential, a formula `ψ`{.Agda} over `A`{.Agda} with one free variable whose key is the set at `c`{.Agda}. The formula is not chosen.
<!--zh-->
**引理** (`codeAt-out`{.Agda}) 反过来，`isCodeAt c w`{.Agda} 的满足在层化存在量化之下给出一条以 `A`{.Agda} 的成员为常元的一元公式 `ψ`{.Agda}，它的键是 `c`{.Agda} 处的集合。公式并未被选定。
<!--ja-->
**補題** (`codeAt-out`{.Agda}) 逆に、`isCodeAt c w`{.Agda} の充足は、層化存在量化の下で、`A`{.Agda} の要素を定数とする一変数の論理式 `ψ`{.Agda} で、その鍵が `c`{.Agda} の集合であるものを与える。論理式は選ばれない。
<!--/-->

```agda
  codeAt-out : ∀ {n} (c w : Fin n) (γ : Vec S n)
             → (lookup w γ) .fst ≡ A .fst
             → ⟨ γ ⊨̃ isCodeAt c w ⟩♯
             → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ]
                   ((lookup c γ) .fst ≡ (keyS A ψ) .fst)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The arity condition and `keyArityAtL-out`{.Agda} give a set `z`{.Agda} with the key equal to the pair of the numeral 1 and `z`{.Agda}, and `bind♯`{.Agda} opens that sheaf existential. The witness condition then recovers the formula through `witnessAt-out`{.Agda}.
<!--zh-->
**证明** 元数条件和 `keyArityAtL-out`{.Agda} 给出集合 `z`{.Agda}，使键等于数码 1 与 `z`{.Agda} 的对，`bind♯`{.Agda} 打开这个层化存在量化。随后见证条件通过 `witnessAt-out`{.Agda} 恢复出公式。
<!--ja-->
**証明** アリティの条件と `keyArityAtL-out`{.Agda} は、鍵が数項 1 と `z`{.Agda} の対に等しい集合 `z`{.Agda} を与え、`bind♯`{.Agda} がこの層化存在量化を開く。次に、証人の条件が `witnessAt-out`{.Agda} を通して論理式を復元する。
<!--/-->

```agda
  codeAt-out c w γ qw (hk , hw) =
    bind♯ (keyArityAtL-out c 1 γ hk) step
    where
```

<!--en-->
The auxiliary step receives the set `z`{.Agda} that the arity condition provides.
<!--zh-->
辅助的 `step`{.Agda} 接收元数条件所提供的集合 `z`{.Agda}。
<!--ja-->
補助的な `step`{.Agda} は、アリティの条件が与える集合 `z`{.Agda} を受け取る。
<!--/-->

```agda
    step : Σ[ z ∶ S ] ((lookup c γ) .fst ≡ pr (# 1) (z .fst))
         → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ]
               ((lookup c γ) .fst ≡ (keyS A ψ) .fst)) ∥♯[ ℓ ]
    step (z , qz) = witnessAt-out A w c γ qw hw 1 z qz
```

</div>
</details>

<!--en-->
## The satisfaction graph at a variable carrier

The formula `DefAt`{.Agda} must keep its carrier in a slot, so it uses the variable form `satGraphAt`{.Agda} of the satisfaction graph. This section proves for it the two facts that the uniform satisfaction of the preceding chapter proves for a constant carrier: the canonical value satisfies the graph, and any value that satisfies the graph is the canonical one.
<!--zh-->
## 载体为变元时的满足关系图

公式 `DefAt`{.Agda} 必须把载体放在槽位里，所以它用满足关系图的变元形式 `satGraphAt`{.Agda}。本节为它证明前一章对常元载体所证明的两个事实：典范取值满足该图，而满足该图的任何取值都是典范取值。
<!--ja-->
## 変数の台でのグラフ

論理式 `DefAt`{.Agda} は台をスロットに置かなければならないので、充足関係のグラフの変数の形 `satGraphAt`{.Agda} を用いる。本節では、前章が定数の台について証明した二つの事実を、これについて証明する。標準的な値はグラフを満たし、グラフを満たす任意の値は標準的な値である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`toB`{.Agda}) As before, `toB`{.Agda} names the constants of a formula over the alphabet of `B`{.Agda} by the members they index.
<!--zh-->
**构造** (`toB`{.Agda}) 与前面一样，`toB`{.Agda} 把字母表为 `B`{.Agda} 的公式的常元换成它们所指的成员。
<!--ja-->
**構成** (`toB`{.Agda}) 前と同じく、`toB`{.Agda} は `B`{.Agda} のアルファベット上の論理式の定数を、それらが指す要素で名指す。
<!--/-->

```agda
  private
    toB : ∀ {n} → Formula ⟪ B .fst ⟫ n → Formula S n
    toB = mapFo (asConst B)
```

<!--en-->
**Lemma** (`graphAt-holds`{.Agda}) Let `ψ`{.Agda} be a formula over the alphabet of `B`{.Agda}. If the position `w`{.Agda} holds `B`{.Agda}, the position `c`{.Agda} holds the key of `toB ψ`{.Agda}, and the position `v`{.Agda} holds the set `Sat B (toB ψ)`{.Agda}, then `satGraphAt w c v`{.Agda} holds.
<!--zh-->
**引理** (`graphAt-holds`{.Agda}) 设 `ψ`{.Agda} 是字母表为 `B`{.Agda} 的公式。若位置 `w`{.Agda} 保存 `B`{.Agda}，位置 `c`{.Agda} 保存 `toB ψ`{.Agda} 的键，位置 `v`{.Agda} 保存集合 `Sat B (toB ψ)`{.Agda}，则 `satGraphAt w c v`{.Agda} 成立。
<!--ja-->
**補題** (`graphAt-holds`{.Agda}) `ψ`{.Agda} を `B`{.Agda} のアルファベット上の論理式とする。位置 `w`{.Agda} が `B`{.Agda} を保持し、位置 `c`{.Agda} が `toB ψ`{.Agda} の鍵を保持し、位置 `v`{.Agda} が集合 `Sat B (toB ψ)`{.Agda} を保持するなら、`satGraphAt w c v`{.Agda} が成り立つ。
<!--/-->

```agda
  graphAt-holds : ∀ {m n} (ψ : Formula ⟪ B .fst ⟫ m) (w c v : Fin n) (γ : Vec S n)
                → (lookup w γ) .fst ≡ B .fst
                → (lookup c γ) .fst ≡ (keyʟ (toB ψ)) .fst
                → (lookup v γ) .fst ≡ (Sat B (toB ψ)) .fst
                → ⟨ γ ⊨̃ satGraphAt w c v ⟩♯
```

<!--en-->
**Proof** We apply `graphAt-in`{.Agda} to the canonical frame of `toB ψ`{.Agda} over the environment `γ`{.Agda}, built exactly as for the constant carrier: the numerals as tags, the tower over `B`{.Agda}, and the slot and the satisfaction table of `toB ψ`{.Agda}.
<!--zh-->
**证明** 我们把 `graphAt-in`{.Agda} 用于环境 `γ`{.Agda} 之上 `toB ψ`{.Agda} 的典范框架，其构造与常元载体的情形完全相同：标签为数码，塔是 `B`{.Agda} 上的塔，另有 `toB ψ`{.Agda} 的槽与满足关系表。
<!--ja-->
**証明** 環境 `γ`{.Agda} の上の `toB ψ`{.Agda} の標準的なフレームに `graphAt-in`{.Agda} を適用する。フレームは定数の台の場合とまったく同じに作る。タグは数項、塔は `B`{.Agda} 上の塔、それに `toB ψ`{.Agda} のスロットと充足関係表である。
<!--/-->

```agda
  graphAt-holds {m} {n} ψ w c v γ qw qc qv = graphAt-in w c v γ
    ∣ numν
    , (Tower.tower B
    , (slot B φ
    , (satTable B φ
```

<!--en-->
The carrier is `B`{.Agda}, and its equation is the first of two components that differ from the constant case: it is the reverse of the hypothesis on the position `w`{.Agda}.
<!--zh-->
载体是 `B`{.Agda}，它的等式是与常元情形不同的两个分量中的第一个：它是位置 `w`{.Agda} 上假设的反向。
<!--ja-->
台は `B`{.Agda} であり、その等式は定数の場合と異なる二つの成分の一つ目である。それは位置 `w`{.Agda} についての仮定の逆である。
<!--/-->

```agda
    , (B
    , (sym qw
```

<!--en-->
Then come the certificates `frTags`{.Agda}, `frTow`{.Agda}, `slotClosed`{.Agda} and `frDom`{.Agda}, as for the constant carrier.
<!--zh-->
然后是证书 `frTags`{.Agda}、`frTow`{.Agda}、`slotClosed`{.Agda} 和 `frDom`{.Agda}，与常元载体的情形相同。
<!--ja-->
続いて、定数の台の場合と同じく、証明書 `frTags`{.Agda}、`frTow`{.Agda}、`slotClosed`{.Agda}、`frDom`{.Agda} が来る。
<!--/-->

```agda
    , (frTags B φ γ
    , (frTow B φ γ
    , (slotClosed B φ (Tower.tower B ∷ numν f0 ∷ numν f1 ∷ numν f2 ∷ numν f3
         ∷ numν f4 ∷ numν f5 ∷ numν f6 ∷ numν f7 ∷ numν f8 ∷ numν f9 ∷ γ)
    , (frDom B φ γ
```

<!--en-->
The second component that differs is the query entry, which is the entry of `toB ψ`{.Agda} transported along the equations on the positions `c`{.Agda} and `v`{.Agda}. The last component is the table specification `SlotHolds.holds`{.Agda}.
<!--zh-->
另一个不同的分量是查询的条目，它是 `toB ψ`{.Agda} 的条目沿位置 `c`{.Agda} 与 `v`{.Agda} 上的等式传输所得。最后一个分量是表规格 `SlotHolds.holds`{.Agda}。
<!--ja-->
もう一つの異なる成分は問い合わせの項目で、`toB ψ`{.Agda} の項目を位置 `c`{.Agda} と `v`{.Agda} の等式に沿って輸送したものである。最後の成分は表の仕様 `SlotHolds.holds`{.Agda} である。
<!--/-->

```agda
    , (entry
    , SlotHolds.holds B Ti Bi Ci Ei NN (fr B φ γ) refl
        (frTags B φ γ) (frTow B φ γ) ψ refl refl)))))))))) ∣♯
    where
```

<!--en-->
The formula `φ`{.Agda} is the translation of `ψ`{.Agda}, and `entry`{.Agda} is the transported membership of the pair in the table.
<!--zh-->
公式 `φ`{.Agda} 是 `ψ`{.Agda} 的翻译，`entry`{.Agda} 是该对属于表这一成员关系传输后的结果。
<!--ja-->
論理式 `φ`{.Agda} は `ψ`{.Agda} の翻訳であり、`entry`{.Agda} は、対が表に属することを輸送したものである。
<!--/-->

```agda
    φ : Formula S m
    φ = toB ψ
    entry : pr ((lookup c γ) .fst) ((lookup v γ) .fst) ∈ᵗ (satTable B φ) .fst
    entry = subst2 (λ a b → pr a b ∈ᵗ (satTable B φ) .fst)
      (sym qc) (sym qv) (entry-in B φ)
```

<!--en-->
**Lemma** (`graphAt-unique`{.Agda}) With the same hypotheses on `w`{.Agda} and `c`{.Agda}, if `satGraphAt w c v`{.Agda} holds, then the position `v`{.Agda} holds `Sat B (toB ψ)`{.Agda}.
<!--zh-->
**引理** (`graphAt-unique`{.Agda}) 在对 `w`{.Agda} 与 `c`{.Agda} 的同样假设下，若 `satGraphAt w c v`{.Agda} 成立，则位置 `v`{.Agda} 保存 `Sat B (toB ψ)`{.Agda}。
<!--ja-->
**補題** (`graphAt-unique`{.Agda}) `w`{.Agda} と `c`{.Agda} について同じ仮定の下で、`satGraphAt w c v`{.Agda} が成り立つなら、位置 `v`{.Agda} は `Sat B (toB ψ)`{.Agda} を保持する。
<!--/-->

```agda
  graphAt-unique : ∀ {m n} (ψ : Formula ⟪ B .fst ⟫ m) (w c v : Fin n) (γ : Vec S n)
                 → (lookup w γ) .fst ≡ B .fst
                 → (lookup c γ) .fst ≡ (keyʟ (toB ψ)) .fst
                 → ⟨ γ ⊨̃ satGraphAt w c v ⟩♯
                 → (lookup v γ) .fst ≡ (Sat B (toB ψ)) .fst
```

<!--en-->
**Proof** The goal is an equality of hierarchy sets, so `recPath`{.Agda} opens the sheaf existential that `graphAt-out`{.Agda} provides.
<!--zh-->
**证明** 目标是[层级]{.term-ref #hierarchy}集合之间的等式，所以 `recPath`{.Agda} 打开 `graphAt-out`{.Agda} 提供的层化存在量化。
<!--ja-->
**証明** ゴールは階層の集合の間の等式なので、`recPath`{.Agda} が `graphAt-out`{.Agda} の与える層化存在量化を開く。
<!--/-->

```agda
  graphAt-unique {m} {n} ψ w c v γ qw qc h =
    recPath ((lookup v γ) .fst) ((Sat B (toB ψ)) .fst) step
      (graphAt-out w c v γ h)
    where
```

<!--en-->
For a witness, the theorem `SatSoundC.pinned`{.Agda} says that the table it carries records `Sat B (toB ψ)`{.Agda} at the key of `ψ`{.Agda}, provided that this key lies in the key set and the entry of the key and the value lies in the table. Its carrier equation is `eb`{.Agda} followed by the hypothesis `qw`{.Agda}.
<!--zh-->
对一个见证，定理 `SatSoundC.pinned`{.Agda} 说：只要这个键属于键集，并且键与取值所成的对属于表，则它所携带的表在 `ψ`{.Agda} 的键处记录的就是 `Sat B (toB ψ)`{.Agda}。它的载体等式是 `eb`{.Agda} 接上假设 `qw`{.Agda}。
<!--ja-->
証人については、定理 `SatSoundC.pinned`{.Agda} が、その鍵が鍵集合に属し、鍵と値の対が表に属するなら、それが運ぶ表は `ψ`{.Agda} の鍵で `Sat B (toB ψ)`{.Agda} を記録すると述べる。その台の等式は、`eb`{.Agda} に仮定 `qw`{.Agda} を続けたものである。
<!--/-->

```agda
    step : GraphWitAt w c v γ → (lookup v γ) .fst ≡ (Sat B (toB ψ)) .fst
    step (ν , (E , (C , (T , (b , (eb , (tg , (hE , (hc , (hd , (ha , h12)))))))))))
      = SatSoundC.pinned Ti Bi Ci Ei NN (ev ν E C T b γ) B (eb ∙ qw) tg hE hc h12
```

<!--en-->
Both provisos follow from the query entry, with `domAt-out`{.Agda} for the key set, after converting between the two codings of the key by `keyBridge`{.Agda}.
<!--zh-->
这两点都来自查询的条目，键集的部分用 `domAt-out`{.Agda}，并先用 `keyBridge`{.Agda} 在键的两种编码之间转换。
<!--ja-->
どちらの条件も問い合わせの項目から従い、鍵集合については `domAt-out`{.Agda} を用いる。その前に `keyBridge`{.Agda} で鍵の二つの符号化の間を変換する。
<!--/-->

```agda
          ψ (subst (λ u → u ∈ᵗ C .fst) (qc ∙ sym (keyBridge B ψ))
               (domAt-out Ti Ci (ev ν E C T b γ) hd (lookup c γ) (lookup v γ) ha))
          (lookup v γ)
          (subst (λ u → pr u ((lookup v γ) .fst) ∈ᵗ T .fst)
             (qc ∙ sym (keyBridge B ψ)) ha)
```

</div>
</details>

<!--en-->
## The formula DefAt

The members of the definable power set of `w`{.Agda} are the sets `z`{.Agda} for which three data exist: a code `c`{.Agda} of a one-variable formula over `w`{.Agda}, the value `v`{.Agda} of the uniform satisfaction at `c`{.Agda}, and the fact that `z`{.Agda} is the subset of `w`{.Agda} that `v`{.Agda} defines. The body of the formula is written for the environment `v ∷ c ∷ z ∷ γ`{.Agda}, with the carrier moved past three binders by `sh3`{.Agda}.
<!--zh-->
## 公式 DefAt

`w`{.Agda} 的可定义幂集的成员，是这样的集合 `z`{.Agda}：存在三项数据，即 `w`{.Agda} 上一元公式的码 `c`{.Agda}、一致满足关系在 `c`{.Agda} 处的取值 `v`{.Agda}，以及 `z`{.Agda} 是 `v`{.Agda} 所定义的 `w`{.Agda} 的子集这一事实。公式的主体是针对环境 `v ∷ c ∷ z ∷ γ`{.Agda} 写出的，载体经 `sh3`{.Agda} 越过了三个约束子。
<!--ja-->
## 論理式 DefAt

`w`{.Agda} の定義可能な冪集合の要素は、三つのデータが存在するような集合 `z`{.Agda} である。`w`{.Agda} 上の一変数の論理式の符号 `c`{.Agda}、`c`{.Agda} での一様な充足関係の値 `v`{.Agda}、そして `z`{.Agda} が `v`{.Agda} の定義する `w`{.Agda} の部分集合であるという事実である。論理式の本体は環境 `v ∷ c ∷ z ∷ γ`{.Agda} に対して書かれ、台は `sh3`{.Agda} で三つの束縛子を越えて移される。
<!--/-->

<!--en-->
**Definition** (`DefBody`{.Agda}) The body conjoins three conditions on the three new positions, `z`{.Agda} at position 2, `c`{.Agda} at position 1 and `v`{.Agda} at position 0: the set at `c`{.Agda} is a code, the set at `v`{.Agda} is its value in the satisfaction graph, and the set at `z`{.Agda} is defined by `v`{.Agda}.
<!--zh-->
**定义** (`DefBody`{.Agda}) 主体对三个新位置，即位置 2 的 `z`{.Agda}、位置 1 的 `c`{.Agda} 和位置 0 的 `v`{.Agda}，合取三个条件：`c`{.Agda} 处的集合是码，`v`{.Agda} 处的集合是它在满足关系图中的取值，`z`{.Agda} 处的集合由 `v`{.Agda} 定义。
<!--ja-->
**定義** (`DefBody`{.Agda}) 本体は三つの新しい位置、すなわち位置 2 の `z`{.Agda}、位置 1 の `c`{.Agda}、位置 0 の `v`{.Agda} について三つの条件の連言をとる。`c`{.Agda} の集合は符号であり、`v`{.Agda} の集合は充足関係のグラフでのその値であり、`z`{.Agda} の集合は `v`{.Agda} が定義する。
<!--/-->

```agda
DefBody : ∀ {n} → Fin n → Formula S (suc (suc (suc n)))
DefBody w = isCodeAt (suc zero) (sh3 w)
            ∧̇ ( satGraphAt (sh3 w) (suc zero) zero
              ∧̇ DefinesAt (suc (suc zero)) (sh3 w) zero )
```

<!--en-->
**Definition** (`DefAt`{.Agda}) The formula `DefAt u w`{.Agda} describes the set at `u`{.Agda} by extension: its members are the sets `z`{.Agda} for which some `c`{.Agda} and `v`{.Agda} satisfy the body. The definition is opaque, so satisfying the formula at a concrete environment does not evaluate its body; only the readings below unfold it.
<!--zh-->
**定义** (`DefAt`{.Agda}) 公式 `DefAt u w`{.Agda} 按外延描述 `u`{.Agda} 处的集合：它的成员是这样的集合 `z`{.Agda}，使得某些 `c`{.Agda} 与 `v`{.Agda} 满足主体。该定义是不透明的，所以在具体环境中满足这条公式时不会求值其主体；只有下面的读法展开它。
<!--ja-->
**定義** (`DefAt`{.Agda}) 論理式 `DefAt u w`{.Agda} は `u`{.Agda} の集合を外延で記述する。その要素は、ある `c`{.Agda} と `v`{.Agda} が本体を満たすような集合 `z`{.Agda} である。この定義は不透明なので、具体的な環境で論理式を充足するときに本体は評価されない。それを展開するのは以下の読み方だけである。
<!--/-->

```agda
opaque
  DefAt : ∀ {n} → Fin n → Fin n → Formula S n
  DefAt u w = extAt u (∃̇ (∃̇ (DefBody w)))
```

<!--en-->
**Definition** (`DefOK`{.Agda}) The converse direction needs the members of the definable power set of `A`{.Agda} to be constructible, since the quantifiers of the formula range over `S`{.Agda}. The condition `DefOK A`{.Agda} states this.
<!--zh-->
**定义** (`DefOK`{.Agda}) 反方向需要 `A`{.Agda} 的可定义幂集的成员是可构造的，因为公式的量词在 `S`{.Agda} 上取值。条件 `DefOK A`{.Agda} 陈述这一点。
<!--ja-->
**定義** (`DefOK`{.Agda}) 逆向きには、`A`{.Agda} の定義可能な冪集合の要素が構成可能であることが必要である。論理式の量化子が `S`{.Agda} 上を動くからである。条件 `DefOK A`{.Agda} がこれを述べる。
<!--/-->

```agda
DefOK : S → Type (ℓ-suc ℓ)
DefOK A = (x : V♯) → x ∈ᵗ 𝒟ₒ (A .fst) → ⟨ isL x ⟩
```

<!--en-->
The theorems are proved for a fixed set `A`{.Agda}, held at the position `w`{.Agda}. The sets that `A`{.Agda} defines are those of the module `DA`{.Agda}, and the translation `toS`{.Agda} names the constants of a one-variable formula by the members they index.
<!--zh-->
这些定理对固定的集合 `A`{.Agda} 证明，该集合保存在位置 `w`{.Agda}。`A`{.Agda} 所定义的集合取自模块 `DA`{.Agda}，翻译 `toS`{.Agda} 把一元公式的常元换成它们所指的成员。
<!--ja-->
定理は、位置 `w`{.Agda} が保持する固定された集合 `A`{.Agda} について証明する。`A`{.Agda} が定義する集合はモジュール `DA`{.Agda} のもので、翻訳 `toS`{.Agda} は一変数の論理式の定数を、それらが指す要素で名指す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`DA`{.Agda} `toS`{.Agda}) Two private notions for the fixed set `A`{.Agda}.

- `DA`{.Agda} The definable-subset operator `DefOf`{.Agda} at the underlying set of `A`{.Agda}.
- `toS`{.Agda} The translation that names the constants of a one-variable formula over `A`{.Agda} by the members they index.
<!--zh-->
**构造** (`DA`{.Agda} `toS`{.Agda}) 针对固定集合 `A`{.Agda} 的两个私有概念。

- `DA`{.Agda} 可定义子集算子 `DefOf`{.Agda} 在 `A`{.Agda} 的[底层]{.gloss}集合处的取值。
- `toS`{.Agda} 把 `A`{.Agda} 上一元公式的常元换成它们所指的成员的翻译。
<!--ja-->
**構成** (`DA`{.Agda} `toS`{.Agda}) 固定された集合 `A`{.Agda} についての二つの非公開の概念。

- `DA`{.Agda} `A`{.Agda} の基礎となる集合での定義可能部分集合の作用素 `DefOf`{.Agda}。
- `toS`{.Agda} `A`{.Agda} 上の一変数の論理式の定数を、それらが指す要素で名指す翻訳。
<!--/-->

```agda
  private module DA = DefOf (A .fst)
  private
    toS : Formula ⟪ A .fst ⟫ 1 → Formula S 1
    toS ψ = mapFo (asConst A) ψ
```

<!--en-->
**Lemma** (`defined-membership`{.Agda}) For a formula `ψ`{.Agda} over `A`{.Agda} with one free variable, a set `y`{.Agda} belongs to the subset `DA.defSet ψ`{.Agda} exactly when it belongs to `A`{.Agda} and its one-entry environment belongs to `Sat A (toS ψ)`{.Agda}.
<!--zh-->
**引理** (`defined-membership`{.Agda}) 对 `A`{.Agda} 上的一元公式 `ψ`{.Agda}，集合 `y`{.Agda} 属于子集 `DA.defSet ψ`{.Agda}，当且仅当它属于 `A`{.Agda} 且它的单条目环境属于 `Sat A (toS ψ)`{.Agda}。
<!--ja-->
**補題** (`defined-membership`{.Agda}) `A`{.Agda} 上の一変数の論理式 `ψ`{.Agda} について、集合 `y`{.Agda} が部分集合 `DA.defSet ψ`{.Agda} に属するのは、それが `A`{.Agda} に属し、その一項目の環境が `Sat A (toS ψ)`{.Agda} に属するときであり、かつそのときに限る。
<!--/-->

```agda
    defined-membership : (ψ : Formula ⟪ A .fst ⟫ 1) (y : V♯)
                       → (y ∈ DA.defSet ψ)
                       ≡ ((y ∈ A .fst) ∧̃ (envOne y ∈ (Sat A (toS ψ)) .fst))
```

<!--en-->
**Proof** Both sides are truth values, so `Ω♯⁺≡`{.Agda} leaves an implication each way, `out`{.Agda} and `inn`{.Agda}.
<!--zh-->
**证明** 两边都是真值，所以 `Ω♯⁺≡`{.Agda} 留下两个方向上的蕴含 `out`{.Agda} 与 `inn`{.Agda}。
<!--ja-->
**証明** 両辺は真理値なので、`Ω♯⁺≡`{.Agda} は各向きの含意 `out`{.Agda} と `inn`{.Agda} を残す。
<!--/-->

```agda
    defined-membership ψ y = Ω♯⁺≡ out inn
      where
```

<!--en-->
The comparison itself is done for a `y`{.Agda} that belongs to `A`{.Agda}. Then `y`{.Agda} is the member of `A`{.Agda} with some index `m`{.Agda} in its presentation, by `∈-asFiber`{.Agda}, and the theorem `defSet-Sat`{.Agda} at `m`{.Agda} compares membership in the defined subset with membership of the one-entry environment in the satisfaction set.
<!--zh-->
比较本身对属于 `A`{.Agda} 的 `y`{.Agda} 进行。由 `∈-asFiber`{.Agda}，这时 `y`{.Agda} 是 `A`{.Agda} 的呈现中某个下标 `m`{.Agda} 所指的成员，而 `m`{.Agda} 处的定理 `defSet-Sat`{.Agda} 把属于所定义子集与单条目环境属于满足集作了比较。
<!--ja-->
比較そのものは、`A`{.Agda} に属する `y`{.Agda} について行う。このとき `∈-asFiber`{.Agda} により、`y`{.Agda} は `A`{.Agda} の提示のある添字 `m`{.Agda} が指す要素であり、`m`{.Agda} での定理 `defSet-Sat`{.Agda} が、定義された部分集合への所属と、一項目の環境の充足集合への所属を比べる。
<!--/-->

```agda
      at : y ∈ᵗ A .fst → (y ∈ DA.defSet ψ) ≡ (envOne y ∈ (Sat A (toS ψ)) .fst)
      at hy = cong (λ u → u ∈ DA.defSet ψ) (sym e)
        ∙ defSet-Sat A ψ m ∙ cong (λ u → envOne u ∈ (Sat A (toS ψ)) .fst) e
        where
```

<!--en-->
The index `m`{.Agda} and the equation `e`{.Agda} between the indexed member and `y`{.Agda} come from the fibre.
<!--zh-->
下标 `m`{.Agda} 以及被指成员与 `y`{.Agda} 之间的等式 `e`{.Agda}，来自纤维。
<!--ja-->
添字 `m`{.Agda} と、添字が指す要素と `y`{.Agda} の間の等式 `e`{.Agda} は、ファイバーから得られる。
<!--/-->

```agda
        m = ∈-asFiber hy .fst
        e = ∈-asFiber hy .snd
```

<!--en-->
For `out`{.Agda}, membership in `DA.defSet ψ`{.Agda} gives membership in `A`{.Agda} by `DA.defSet⊆A`{.Agda}, and the comparison finishes the claim.
<!--zh-->
对 `out`{.Agda}：属于 `DA.defSet ψ`{.Agda} 由 `DA.defSet⊆A`{.Agda} 给出属于 `A`{.Agda}，再由比较得出结论。
<!--ja-->
`out`{.Agda} については、`DA.defSet ψ`{.Agda} への所属から `DA.defSet⊆A`{.Agda} により `A`{.Agda} への所属が得られ、比較が主張を完成させる。
<!--/-->

```agda
      out : y ∈ᵗ DA.defSet ψ → y ∈ᵗ A .fst × envOne y ∈ᵗ (Sat A (toS ψ)) .fst
      out h = DA.defSet⊆A ψ y h , subst ⟨_⟩♯ (at (DA.defSet⊆A ψ y h)) h
```

<!--en-->
For `inn`{.Agda}, the membership in `A`{.Agda} is part of the hypothesis, and the comparison runs backwards.
<!--zh-->
对 `inn`{.Agda}：属于 `A`{.Agda} 已在假设之中，比较反向进行。
<!--ja-->
`inn`{.Agda} については、`A`{.Agda} への所属は仮定に含まれ、比較は逆向きに行う。
<!--/-->

```agda
      inn : y ∈ᵗ A .fst × envOne y ∈ᵗ (Sat A (toS ψ)) .fst → y ∈ᵗ DA.defSet ψ
      inn (hy , h) = subst ⟨_⟩♯ (sym (at hy)) h
```

<!--en-->
**Lemma** (`fill`{.Agda}) If `z`{.Agda} is the subset defined by a formula `ψ`{.Agda} over `A`{.Agda}, then the body is satisfied at the environment whose code is the key of `ψ`{.Agda} and whose value is `Sat A (toS ψ)`{.Agda}.
<!--zh-->
**引理** (`fill`{.Agda}) 若 `z`{.Agda} 是 `A`{.Agda} 上公式 `ψ`{.Agda} 所定义的子集，则主体在这样的环境中得到满足：其码是 `ψ`{.Agda} 的键，其取值是 `Sat A (toS ψ)`{.Agda}。
<!--ja-->
**補題** (`fill`{.Agda}) `z`{.Agda} が `A`{.Agda} 上の論理式 `ψ`{.Agda} が定義する部分集合なら、符号が `ψ`{.Agda} の鍵であり値が `Sat A (toS ψ)`{.Agda} である環境で、本体が充足される。
<!--/-->

```agda
  fill : ∀ {n} (w : Fin n) (γ : Vec S n) → (lookup w γ) .fst ≡ A .fst
       → (z : S) (ψ : Formula ⟪ A .fst ⟫ 1) → DA.defSet ψ ≡ z .fst
       → ⟨ (Sat A (toS ψ) ∷ keyS A ψ ∷ z ∷ γ) ⊨̃ DefBody w ⟩♯
```

<!--en-->
**Proof** The body is a triple of certificates, one for each conjunct, in the environment `δ`{.Agda}.
<!--zh-->
**证明** 主体是三个证书构成的三元组，每个合取支一个，在环境 `δ`{.Agda} 中。
<!--ja-->
**証明** 本体は、各連言の項に一つずつ対応する三つの証明書の組であり、環境 `δ`{.Agda} の中にある。
<!--/-->

```agda
  fill {n} w γ qw z ψ qz = hcode , (hgraph , hdef)
    where
```

<!--en-->
The environment `δ`{.Agda} is the one in which the body is read, with the value in front, then the code, then `z`{.Agda}.
<!--zh-->
环境 `δ`{.Agda} 是读取主体所用的环境，取值在最前，其次是码，再次是 `z`{.Agda}。
<!--ja-->
環境 `δ`{.Agda} は本体を読む環境であり、先頭に値、次に符号、その次に `z`{.Agda} が並ぶ。
<!--/-->

```agda
    δ : Vec S (suc (suc (suc n)))
    δ = Sat A (toS ψ) ∷ keyS A ψ ∷ z ∷ γ
```

<!--en-->
The code condition is `codeAt-in`{.Agda} at the key of `ψ`{.Agda}.
<!--zh-->
码的条件是 `codeAt-in`{.Agda} 在 `ψ` 的键处的取值。
<!--ja-->
符号の条件は、`ψ` の鍵での `codeAt-in`{.Agda} である。
<!--/-->

```agda
    hcode : ⟨ δ ⊨̃ isCodeAt (suc zero) (sh3 w) ⟩♯
    hcode = codeAt-in A (suc zero) (sh3 w) δ qw ψ refl
```

<!--en-->
The graph condition is `graphAt-holds`{.Agda}, with `keyBridge`{.Agda} converting between the two codings of the key.
<!--zh-->
图的条件是 `graphAt-holds`{.Agda}，其中 `keyBridge`{.Agda} 在键的两种编码之间转换。
<!--ja-->
グラフの条件は `graphAt-holds`{.Agda} であり、`keyBridge`{.Agda} が鍵の二つの符号化の間を変換する。
<!--/-->

```agda
    hgraph : ⟨ δ ⊨̃ satGraphAt (sh3 w) (suc zero) zero ⟩♯
    hgraph = graphAt-holds A ψ (sh3 w) (suc zero) zero δ qw
               (keyBridge A ψ) refl
```

<!--en-->
For the definition condition we compare memberships. The condition `Holds`{.Agda} is its host-level form, for an element `y`{.Agda} of `S`{.Agda}.
<!--zh-->
对定义条件，我们比较成员关系。条件 `Holds`{.Agda} 是它在宿主一侧的形式，针对 `S`{.Agda} 的元素 `y`{.Agda}。
<!--ja-->
定義の条件については、所属を比較する。条件 `Holds`{.Agda} はそのホスト側の形であり、`S`{.Agda} の要素 `y`{.Agda} についてのものである。
<!--/-->

```agda
    Holds : S → Type (ℓ-suc ℓ)
    Holds y = y .fst ∈ᵗ (lookup w γ) .fst
              × envOne (y .fst) ∈ᵗ (Sat A (toS ψ)) .fst
```

<!--en-->
The equation `agrees`{.Agda} compares the membership of an element `y`{.Agda} in `z`{.Agda} with `Holds`{.Agda}. It chains the hypothesis on `z`{.Agda}, the lemma `defined-membership`{.Agda} and the hypothesis on `w`{.Agda}.
<!--zh-->
等式 `agrees`{.Agda} 把元素 `y`{.Agda} 属于 `z`{.Agda} 与 `Holds`{.Agda} 作比较。它把对 `z`{.Agda} 的假设、引理 `defined-membership`{.Agda} 和对 `w`{.Agda} 的假设串联起来。
<!--ja-->
等式 `agrees`{.Agda} は、要素 `y`{.Agda} が `z`{.Agda} に属することと `Holds`{.Agda} を比べる。それは `z`{.Agda} についての仮定、補題 `defined-membership`{.Agda}、`w`{.Agda} についての仮定をつなぐ。
<!--/-->

```agda
    agrees : (y : S) → (y .fst ∈ z .fst)
           ≡ ((y .fst ∈ (lookup w γ) .fst) ∧̃ (envOne (y .fst) ∈ (Sat A (toS ψ)) .fst))
    agrees y = cong (λ X → y .fst ∈ X) (sym qz)
      ∙ defined-membership ψ (y .fst)
      ∙ cong (λ X → (y .fst ∈ X) ∧̃ (envOne (y .fst) ∈ (Sat A (toS ψ)) .fst)) (sym qw)
```

<!--en-->
The two implications `into`{.Agda} and `back`{.Agda} are transports along `agrees`{.Agda}.
<!--zh-->
两个蕴含 `into`{.Agda} 与 `back`{.Agda} 都是沿 `agrees`{.Agda} 的传输。
<!--ja-->
二つの含意 `into`{.Agda} と `back`{.Agda} は `agrees`{.Agda} に沿った輸送である。
<!--/-->

```agda
    into : (y : S) → y .fst ∈ᵗ z .fst → Holds y
    into y = subst ⟨_⟩♯ (agrees y)
    back : (y : S) → Holds y → y .fst ∈ᵗ z .fst
    back y = subst ⟨_⟩♯ (sym (agrees y))
```

<!--en-->
Finally, `DefinesAt-both`{.Agda} turns the two implications into the satisfaction of the definition condition.
<!--zh-->
最后，`DefinesAt-both`{.Agda} 把这两个蕴含变成定义条件的满足。
<!--ja-->
最後に、`DefinesAt-both`{.Agda} が二つの含意を定義の条件の充足に変える。
<!--/-->

```agda
    hdef : ⟨ δ ⊨̃ DefinesAt (suc (suc zero)) (sh3 w) zero ⟩♯
    hdef = DefinesAt-both (suc (suc zero)) (sh3 w) zero δ into back
```

<!--en-->
**Lemma** (`read`{.Agda}) Conversely, if the body is satisfied at the environment `v ∷ c ∷ z ∷ γ`{.Agda}, then under the sheaf existential there is a formula `ψ`{.Agda} over `A`{.Agda} with one free variable that defines `z`{.Agda}.
<!--zh-->
**引理** (`read`{.Agda}) 反过来，若主体在环境 `v ∷ c ∷ z ∷ γ`{.Agda} 中得到满足，则在层化存在量化之下存在 `A`{.Agda} 上定义 `z`{.Agda} 的一元公式 `ψ`{.Agda}。
<!--ja-->
**補題** (`read`{.Agda}) 逆に、本体が環境 `v ∷ c ∷ z ∷ γ`{.Agda} で充足されるなら、層化存在量化の下で、`z`{.Agda} を定義する `A`{.Agda} 上の一変数の論理式 `ψ`{.Agda} が存在する。
<!--/-->

```agda
  read : ∀ {n} (w : Fin n) (γ : Vec S n) → (lookup w γ) .fst ≡ A .fst
       → (z c v : S) → ⟨ (v ∷ c ∷ z ∷ γ) ⊨̃ DefBody w ⟩♯
       → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (DA.defSet ψ ≡ z .fst)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The code condition gives a formula `ψ`{.Agda} and the equation `qc`{.Agda} of the code with its key, by `codeAt-out`{.Agda} under the sheaf existential, which `bind♯`{.Agda} opens.
<!--zh-->
**证明** 码条件由 `codeAt-out`{.Agda} 在层化存在量化之下给出公式 `ψ`{.Agda} 以及码与其键的等式 `qc`{.Agda}，`bind♯`{.Agda} 将其打开。
<!--ja-->
**証明** 符号の条件は、`codeAt-out`{.Agda} により、層化存在量化の下で論理式 `ψ`{.Agda} と、符号がその鍵に等しいという等式 `qc`{.Agda} を与え、`bind♯`{.Agda} がそれを開く。
<!--/-->

```agda
  read {n} w γ qw z c v (hcode , (hgraph , hdef)) =
    bind♯ (codeAt-out A (suc zero) (sh3 w) δ qw hcode) step
    where
```

<!--en-->
The environment `δ`{.Agda} is the one of the statement, with the value in front, then the code, then `z`{.Agda}.
<!--zh-->
环境 `δ`{.Agda} 就是陈述中的环境，取值在最前，其次是码，再次是 `z`{.Agda}。
<!--ja-->
環境 `δ`{.Agda} は主張にある環境で、先頭に値、次に符号、その次に `z`{.Agda} が並ぶ。
<!--/-->

```agda
    δ : Vec S (suc (suc (suc n)))
    δ = v ∷ c ∷ z ∷ γ
```

<!--en-->
For the formula `ψ`{.Agda} that `codeAt-out`{.Agda} provides, the set `z`{.Agda} equals the defined subset by extensionality, which leaves the inclusions `into`{.Agda} and `back`{.Agda}. Both need the value to be known.
<!--zh-->
对 `codeAt-out`{.Agda} 所给的公式 `ψ`{.Agda}，由外延性，`z`{.Agda} 等于所定义的子集，只需证明包含 `into`{.Agda} 与 `back`{.Agda}。两者都需要知道取值。
<!--ja-->
`codeAt-out`{.Agda} が与える論理式 `ψ`{.Agda} について、外延性により `z`{.Agda} は定義された部分集合に等しく、包含 `into`{.Agda} と `back`{.Agda} が残る。どちらも値が分かっていることを要する。
<!--/-->

```agda
    step : Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (c .fst ≡ (keyS A ψ) .fst)
         → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (DA.defSet ψ ≡ z .fst)) ∥♯[ ℓ ]
    step (ψ , qc) = ∣ ψ , extensionality (DA.defSet ψ) (z .fst) into back ∣♯
      where
```

<!--en-->
The value is `Sat A (toS ψ)`{.Agda}, by `graphAt-unique`{.Agda} applied to the graph condition and the key equation.
<!--zh-->
取值是 `Sat A (toS ψ)`{.Agda}，由 `graphAt-unique`{.Agda} 作用于图的条件和键的等式得到。
<!--ja-->
値は `Sat A (toS ψ)`{.Agda} であり、これはグラフの条件と鍵の等式に `graphAt-unique`{.Agda} を適用して得られる。
<!--/-->

```agda
      qv : v .fst ≡ (Sat A (toS ψ)) .fst
      qv = graphAt-unique A ψ (sh3 w) (suc zero) zero δ qw
             (qc ∙ keyBridge A ψ) hgraph
```

<!--en-->
The inclusion `into`{.Agda} takes a member of the defined subset to a member of `z`{.Agda}.
<!--zh-->
包含 `into`{.Agda} 把所定义子集的成员送到 `z`{.Agda} 的成员。
<!--ja-->
包含 `into`{.Agda} は、定義された部分集合の要素を `z`{.Agda} の要素へ送る。
<!--/-->

```agda
      into : (y : V♯) → y ∈ᵗ DA.defSet ψ → y ∈ᵗ z .fst
```

<!--en-->
A member of the defined subset belongs to `A`{.Agda} and has its one-entry environment in `Sat A (toS ψ)`{.Agda} by `defined-membership`{.Agda}. After rewriting along the hypotheses on `w`{.Agda} and on the value, `DefinesAt-in`{.Agda} puts it in `z`{.Agda}.
<!--zh-->
所定义子集的成员，由 `defined-membership`{.Agda} 属于 `A`{.Agda}，且它的单条目环境在 `Sat A (toS ψ)`{.Agda} 中。沿对 `w`{.Agda} 和对取值的假设改写之后，`DefinesAt-in`{.Agda} 把它放进 `z`{.Agda}。
<!--ja-->
定義された部分集合の要素は、`defined-membership`{.Agda} により `A`{.Agda} に属し、その一項目の環境は `Sat A (toS ψ)`{.Agda} に属する。`w`{.Agda} と値についての仮定に沿って書き換えた後、`DefinesAt-in`{.Agda} がそれを `z`{.Agda} に入れる。
<!--/-->

```agda
      into y hy = DefinesAt-in (suc (suc zero)) (sh3 w) zero δ hdef
        (y , isL-trans (DA.defSet⊆A ψ y hy) (A .snd))
        (subst (λ X → y ∈ᵗ X) (sym qw) (h .fst)
        , subst (λ X → envOne y ∈ᵗ X) (sym qv) (h .snd))
        where h = subst ⟨_⟩♯ (defined-membership ψ y) hy
```

<!--en-->
The inclusion `back`{.Agda} takes a member of `z`{.Agda} to a member of the defined subset. A member of `z`{.Agda} is constructible, so `DefinesAt-out`{.Agda} applies. It gives `Holds`{.Agda}, and `defined-membership`{.Agda} then puts the member in the defined subset.
<!--zh-->
包含 `back`{.Agda} 把 `z`{.Agda} 的成员送到所定义子集的成员。`z`{.Agda} 的成员是可构造的，所以 `DefinesAt-out`{.Agda} 适用。它给出 `Holds`{.Agda}，再由 `defined-membership`{.Agda} 把该成员放进所定义的子集。
<!--ja-->
包含 `back`{.Agda} は、`z`{.Agda} の要素を定義された部分集合の要素へ送る。`z`{.Agda} の要素は構成可能なので `DefinesAt-out`{.Agda} が使える。それは `Holds`{.Agda} を与え、`defined-membership`{.Agda} がその要素を定義された部分集合に入れる。
<!--/-->

```agda
      back : (y : V♯) → y ∈ᵗ z .fst → y ∈ᵗ DA.defSet ψ
      back y hy = subst ⟨_⟩♯ (sym (defined-membership ψ y))
        (subst (λ X → y ∈ᵗ X) qw (h .fst)
        , subst (λ X → envOne y ∈ᵗ X) qv (h .snd))
        where
```

<!--en-->
The auxiliary fact `h`{.Agda} is `DefinesAt-out`{.Agda} at the member, which is constructible as a member of `z`{.Agda}.
<!--zh-->
辅助事实 `h`{.Agda} 是 `DefinesAt-out`{.Agda} 在该成员处的取值，该成员作为 `z`{.Agda} 的成员是可构造的。
<!--ja-->
補助的な事実 `h`{.Agda} は、その要素での `DefinesAt-out`{.Agda} であり、その要素は `z`{.Agda} の要素として構成可能である。
<!--/-->

```agda
        h = DefinesAt-out (suc (suc zero)) (sh3 w) zero δ hdef
          (y , isL-trans hy (z .snd)) hy
```

<!--en-->
**Lemma** (`describe`{.Agda}) If the position `w`{.Agda} holds `A`{.Agda} and `z`{.Agda} satisfies the two existentials over the body, then under the sheaf existential some formula over `A`{.Agda} defines `z`{.Agda}. The lemma is private, as is the converse `assemble`{.Agda} below.
<!--zh-->
**引理** (`describe`{.Agda}) 若位置 `w`{.Agda} 保存 `A`{.Agda}，且 `z`{.Agda} 满足主体之上的两个存在量词，则在层化存在量化之下，`A`{.Agda} 上有某条公式定义 `z`{.Agda}。该引理是私有的，下面的逆命题 `assemble`{.Agda} 也是。
<!--ja-->
**補題** (`describe`{.Agda}) 位置 `w`{.Agda} が `A`{.Agda} を保持し、`z`{.Agda} が本体の上の二つの存在量化子を充足するなら、層化存在量化の下で、`A`{.Agda} 上のある論理式が `z`{.Agda} を定義する。この補題は非公開であり、以下の逆の `assemble`{.Agda} もそうである。
<!--/-->

```agda
  private
    describe : ∀ {n} (w : Fin n) (γ : Vec S n) → (lookup w γ) .fst ≡ A .fst
             → (z : S) → ⟨ (z ∷ γ) ⊨̃ ∃̇ (∃̇ (DefBody w)) ⟩♯
             → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (DA.defSet ψ ≡ z .fst)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The two existentials are opened one after the other by `bind♯`{.Agda}, first for the code and then for the value, into the same target. After both are open, `read`{.Agda} finishes.
<!--zh-->
**证明** 两个存在量词由 `bind♯`{.Agda} 依次打开，先是码，再是取值，目标不变。两者都打开之后，由 `read`{.Agda} 完成。
<!--ja-->
**証明** 二つの存在量化子は `bind♯`{.Agda} で順に、まず符号、次に値を、同じ目標へ向けて開く。両方開いた後は `read`{.Agda} が完成させる。
<!--/-->

```agda
    describe w γ qw z h = bind♯ h viaCode
      where
```

<!--en-->
The type `Target`{.Agda} abbreviates the conclusion.
<!--zh-->
类型 `Target`{.Agda} 是结论的简写。
<!--ja-->
型 `Target`{.Agda} は結論の略記である。
<!--/-->

```agda
      Target : Type (ℓ-suc ℓ)
      Target = ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (DA.defSet ψ ≡ z .fst)) ∥♯[ ℓ ]
```

<!--en-->
The step `viaValue`{.Agda} handles the second existential, whose witness is the value, by `read`{.Agda}.
<!--zh-->
步骤 `viaValue`{.Agda} 处理第二个存在量词，其见证是取值，由 `read`{.Agda} 完成。
<!--ja-->
段階 `viaValue`{.Agda} は二番目の存在量化子、すなわち値を証人とするものを扱い、`read`{.Agda} で完成させる。
<!--/-->

```agda
      viaValue : (c : S)
               → Σ[ v ∶ S ] ⟨ (v ∷ c ∷ z ∷ γ) ⊨̃ DefBody w ⟩♯ → Target
      viaValue c (v , hv) = read w γ qw z c v hv
```

<!--en-->
The step `viaCode`{.Agda} opens the first existential, whose witness is the code, and passes to `viaValue`{.Agda}.
<!--zh-->
步骤 `viaCode`{.Agda} 打开第一个存在量词，其见证是码，并交给 `viaValue`{.Agda}。
<!--ja-->
段階 `viaCode`{.Agda} は一番目の存在量化子、すなわち符号を証人とするものを開き、`viaValue`{.Agda} に渡す。
<!--/-->

```agda
      viaCode : Σ[ c ∶ S ] ⟨ (c ∷ z ∷ γ) ⊨̃ ∃̇ (DefBody w) ⟩♯ → Target
      viaCode (c , hc) = bind♯ hc (viaValue c)
```

<!--en-->
**Lemma** (`assemble`{.Agda}) Conversely, if some formula over `A`{.Agda} defines `z`{.Agda} under the sheaf existential, then `z`{.Agda} satisfies the two existentials over the body.
<!--zh-->
**引理** (`assemble`{.Agda}) 反过来，若在层化存在量化之下有 `A`{.Agda} 上某条公式定义 `z`{.Agda}，则 `z`{.Agda} 满足主体之上的两个存在量词。
<!--ja-->
**補題** (`assemble`{.Agda}) 逆に、層化存在量化の下で `A`{.Agda} 上のある論理式が `z`{.Agda} を定義するなら、`z`{.Agda} は本体の上の二つの存在量化子を充足する。
<!--/-->

```agda
    assemble : ∀ {n} (w : Fin n) (γ : Vec S n) → (lookup w γ) .fst ≡ A .fst
             → (z : S)
             → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (DA.defSet ψ ≡ z .fst)) ∥♯[ ℓ ]
             → ⟨ (z ∷ γ) ⊨̃ ∃̇ (∃̇ (DefBody w)) ⟩♯
```

<!--en-->
**Proof** The goal is a satisfaction, hence a null proposition, so `recΩ`{.Agda} opens the sheaf existential. The witnesses are the key of `ψ`{.Agda} and the set `Sat A (toS ψ)`{.Agda}, and `fill`{.Agda} supplies the body.
<!--zh-->
**证明** 目标是满足关系，因此是零化命题，所以 `recΩ`{.Agda} 打开层化存在量化。见证是 `ψ`{.Agda} 的键与集合 `Sat A (toS ψ)`{.Agda}，主体由 `fill`{.Agda} 提供。
<!--ja-->
**証明** ゴールは充足であり、したがって零化命題なので、`recΩ`{.Agda} が層化存在量化を開く。証人は `ψ`{.Agda} の鍵と集合 `Sat A (toS ψ)`{.Agda} であり、本体は `fill`{.Agda} が与える。
<!--/-->

```agda
    assemble w γ qw z = recΩ ((z ∷ γ) ⊨̃ ∃̇ (∃̇ (DefBody w))) step
      where
```

<!--en-->
The step receives the defining formula and the equation that says it defines `z`{.Agda}.
<!--zh-->
步骤接收定义公式，以及说明它定义 `z`{.Agda} 的等式。
<!--ja-->
段階は、定義する論理式と、それが `z`{.Agda} を定義するという等式を受け取る。
<!--/-->

```agda
      step : Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (DA.defSet ψ ≡ z .fst)
           → ⟨ (z ∷ γ) ⊨̃ ∃̇ (∃̇ (DefBody w)) ⟩♯
      step (ψ , qψ) = ∣ keyS A ψ , ∣ Sat A (toS ψ) , fill w γ qw z ψ qψ ∣♯ ∣♯
```

<!--en-->
The readings below unfold the opaque definition of `DefAt`{.Agda}.
<!--zh-->
下面的读法展开 `DefAt`{.Agda} 的不透明定义。
<!--ja-->
以下の読み方は `DefAt`{.Agda} の不透明な定義を展開する。
<!--/-->

```agda
  opaque
    unfolding DefAt
```

<!--en-->
**Theorem** (`DefAt-in`{.Agda}) If the position `w`{.Agda} holds `A`{.Agda} and the position `u`{.Agda} holds the definable power set `𝒟ₒ A`{.Agda}, then `DefAt u w`{.Agda} is satisfied.
<!--zh-->
**定理** (`DefAt-in`{.Agda}) 若位置 `w`{.Agda} 保存 `A`{.Agda}，位置 `u`{.Agda} 保存可定义幂集 `𝒟ₒ A`{.Agda}，则 `DefAt u w`{.Agda} 得到满足。
<!--ja-->
**定理** (`DefAt-in`{.Agda}) 位置 `w`{.Agda} が `A`{.Agda} を保持し、位置 `u`{.Agda} が定義可能な冪集合 `𝒟ₒ A`{.Agda} を保持するなら、`DefAt u w`{.Agda} が充足される。
<!--/-->

```agda
    DefAt-in : ∀ {n} (u w : Fin n) (γ : Vec S n)
             → (lookup w γ) .fst ≡ A .fst
             → (lookup u γ) .fst ≡ 𝒟ₒ (A .fst)
             → ⟨ γ ⊨̃ DefAt u w ⟩♯
```

<!--en-->
**Proof** The lemma `extAt-in-both`{.Agda} asks for two implications, `f`{.Agda} and `g`{.Agda}, between membership in the set at `u`{.Agda} and the two existentials, which we call `Φ`{.Agda}.
<!--zh-->
**证明** 引理 `extAt-in-both`{.Agda} 要求在属于 `u`{.Agda} 处集合与那两个存在量词 `Φ`{.Agda} 之间给出两个蕴含 `f`{.Agda} 与 `g`{.Agda}。
<!--ja-->
**証明** 補題 `extAt-in-both`{.Agda} は、`u`{.Agda} の集合への所属と、二つの存在量化子 (これを `Φ`{.Agda} と呼ぶ) の間の二つの含意 `f`{.Agda} と `g`{.Agda} を要求する。
<!--/-->

```agda
    DefAt-in {n} u w γ qw qu = extAt-in-both u Φ γ f g
      where
```

<!--en-->
The formula `Φ`{.Agda} is the two existentials over the body.
<!--zh-->
公式 `Φ`{.Agda} 是主体之上的两个存在量词。
<!--ja-->
論理式 `Φ`{.Agda} は、本体の上の二つの存在量化子である。
<!--/-->

```agda
      Φ : Formula S (suc n)
      Φ = ∃̇ (∃̇ (DefBody w))
```

<!--en-->
For `f`{.Agda}, a member of `𝒟ₒ A`{.Agda} is merely the set defined by some formula, by `𝒟ₒ-inv`{.Agda}, and `assemble`{.Agda} gives `Φ`{.Agda}.
<!--zh-->
对 `f`{.Agda}：由 `𝒟ₒ-inv`{.Agda}，`𝒟ₒ A`{.Agda} 的成员仅仅是某条公式所定义的集合，而 `assemble`{.Agda} 给出 `Φ`{.Agda}。
<!--ja-->
`f`{.Agda} については、`𝒟ₒ-inv`{.Agda} により、`𝒟ₒ A`{.Agda} の要素は単にある論理式が定義する集合であり、`assemble`{.Agda} が `Φ`{.Agda} を与える。
<!--/-->

```agda
      f : (z : S) → z .fst ∈ᵗ (lookup u γ) .fst → ⟨ (z ∷ γ) ⊨̃ Φ ⟩♯
      f z z∈ = assemble w γ qw z
        (𝒟ₒ-inv (A .fst) (z .fst) (subst (λ X → z .fst ∈ᵗ X) qu z∈))
```

<!--en-->
For `g`{.Agda}, `describe`{.Agda} turns `Φ`{.Agda} into a defining formula, and `𝒟ₒ-intro`{.Agda} puts the set in `𝒟ₒ A`{.Agda}.
<!--zh-->
对 `g`{.Agda}：`describe`{.Agda} 把 `Φ`{.Agda} 变成一条定义公式，`𝒟ₒ-intro`{.Agda} 再把该集合放进 `𝒟ₒ A`{.Agda}。
<!--ja-->
`g`{.Agda} については、`describe`{.Agda} が `Φ`{.Agda} を定義する論理式に変え、`𝒟ₒ-intro`{.Agda} がその集合を `𝒟ₒ A`{.Agda} に入れる。
<!--/-->

```agda
      g : (z : S) → ⟨ (z ∷ γ) ⊨̃ Φ ⟩♯ → z .fst ∈ᵗ (lookup u γ) .fst
      g z hz = subst (λ X → z .fst ∈ᵗ X) (sym qu)
        (𝒟ₒ-intro (A .fst) (z .fst) (describe w γ qw z hz))
```

<!--en-->
**Theorem** (`DefAt-out`{.Agda}) Conversely, suppose that the members of `𝒟ₒ A`{.Agda} are constructible (`DefOK A`{.Agda}) and that the position `w`{.Agda} holds `A`{.Agda}. If `DefAt u w`{.Agda} is satisfied, then the position `u`{.Agda} holds `𝒟ₒ A`{.Agda}.
<!--zh-->
**定理** (`DefAt-out`{.Agda}) 反过来，设 `𝒟ₒ A`{.Agda} 的成员是可构造的 (`DefOK A`{.Agda})，且位置 `w`{.Agda} 保存 `A`{.Agda}。若 `DefAt u w`{.Agda} 得到满足，则位置 `u`{.Agda} 保存 `𝒟ₒ A`{.Agda}。
<!--ja-->
**定理** (`DefAt-out`{.Agda}) 逆に、`𝒟ₒ A`{.Agda} の要素が構成可能 (`DefOK A`{.Agda}) で、位置 `w`{.Agda} が `A`{.Agda} を保持するとする。`DefAt u w`{.Agda} が充足されるなら、位置 `u`{.Agda} は `𝒟ₒ A`{.Agda} を保持する。
<!--/-->

```agda
    DefAt-out : ∀ {n} (u w : Fin n) (γ : Vec S n) → DefOK A
              → (lookup w γ) .fst ≡ A .fst
              → ⟨ γ ⊨̃ DefAt u w ⟩♯
              → (lookup u γ) .fst ≡ 𝒟ₒ (A .fst)
```

<!--en-->
**Proof** The two sets are equal by extensionality, which leaves the inclusions `sub₁`{.Agda} and `sub₂`{.Agda}. In both, we must view a member `y`{.Agda} as an element `yS`{.Agda} of `S`{.Agda}, because the satisfaction is over `S`{.Agda}.
<!--zh-->
**证明** 由外延性，两个集合相等，只需证明包含 `sub₁`{.Agda} 与 `sub₂`{.Agda}。在两者中，我们都必须把成员 `y`{.Agda} 看作 `S`{.Agda} 的元素 `yS`{.Agda}，因为满足关系是在 `S`{.Agda} 上的。
<!--ja-->
**証明** 外延性により二つの集合は等しく、包含 `sub₁`{.Agda} と `sub₂`{.Agda} が残る。どちらでも、充足が `S`{.Agda} 上のものなので、要素 `y`{.Agda} を `S`{.Agda} の要素 `yS`{.Agda} として見る必要がある。
<!--/-->

```agda
    DefAt-out {n} u w γ ok qw h =
      extensionality ((lookup u γ) .fst) (𝒟ₒ (A .fst)) sub₁ sub₂
      where
```

<!--en-->
As before, `Φ`{.Agda} abbreviates the two existentials over the body.
<!--zh-->
与前面一样，`Φ`{.Agda} 是主体之上两个存在量词的简写。
<!--ja-->
前と同じく、`Φ`{.Agda} は本体の上の二つの存在量化子の略記である。
<!--/-->

```agda
      Φ : Formula S (suc n)
      Φ = ∃̇ (∃̇ (DefBody w))
```

<!--en-->
For `sub₁`{.Agda}, a member of the set at `u`{.Agda} is constructible by transitivity of that constructible set. Then `extAt-out`{.Agda} gives `Φ`{.Agda} at it, `describe`{.Agda} gives a defining formula, and `𝒟ₒ-intro`{.Agda} concludes.
<!--zh-->
对 `sub₁`{.Agda}：`u`{.Agda} 处集合的成员，由该可构造集合的传递性是可构造的。然后 `extAt-out`{.Agda} 在它处给出 `Φ`{.Agda}，`describe`{.Agda} 给出一条定义公式，`𝒟ₒ-intro`{.Agda} 得出结论。
<!--ja-->
`sub₁`{.Agda} については、`u`{.Agda} の集合の要素は、その構成可能集合の推移性により構成可能である。そこで `extAt-out`{.Agda} がその要素で `Φ`{.Agda} を与え、`describe`{.Agda} が定義する論理式を与え、`𝒟ₒ-intro`{.Agda} が結論を出す。
<!--/-->

```agda
      sub₁ : (y : V♯) → y ∈ᵗ (lookup u γ) .fst → y ∈ᵗ 𝒟ₒ (A .fst)
      sub₁ y y∈ = 𝒟ₒ-intro (A .fst) y (describe w γ qw yS (extAt-out u Φ γ h yS y∈))
        where
```

<!--en-->
The element `yS`{.Agda} is the member `y`{.Agda} packaged with its constructibility.
<!--zh-->
元素 `yS`{.Agda} 是成员 `y`{.Agda} 连同它的可构造性。
<!--ja-->
要素 `yS`{.Agda} は、構成可能性を伴う要素 `y`{.Agda} である。
<!--/-->

```agda
        yS : S
        yS = y , isL-trans {x = (lookup u γ) .fst} {y = y} y∈ ((lookup u γ) .snd)
```

<!--en-->
For `sub₂`{.Agda}, a member of `𝒟ₒ A`{.Agda} is constructible by `DefOK A`{.Agda}. By `𝒟ₒ-inv`{.Agda} it is merely defined by a formula, and `assemble`{.Agda} gives `Φ`{.Agda}, so `extAt-in`{.Agda} puts it in the set at `u`{.Agda}.
<!--zh-->
对 `sub₂`{.Agda}：`𝒟ₒ A`{.Agda} 的成员由 `DefOK A`{.Agda} 是可构造的。由 `𝒟ₒ-inv`{.Agda}，它仅仅是某条公式所定义的，`assemble`{.Agda} 给出 `Φ`{.Agda}，于是 `extAt-in`{.Agda} 把它放进 `u`{.Agda} 处的集合。
<!--ja-->
`sub₂`{.Agda} については、`𝒟ₒ A`{.Agda} の要素は `DefOK A`{.Agda} により構成可能である。`𝒟ₒ-inv`{.Agda} により、それは単にある論理式で定義されており、`assemble`{.Agda} が `Φ`{.Agda} を与えるので、`extAt-in`{.Agda} がそれを `u`{.Agda} の集合に入れる。
<!--/-->

```agda
      sub₂ : (y : V♯) → y ∈ᵗ 𝒟ₒ (A .fst) → y ∈ᵗ (lookup u γ) .fst
      sub₂ y y∈ = extAt-in u Φ γ h yS (assemble w γ qw yS (𝒟ₒ-inv (A .fst) y y∈))
        where
```

<!--en-->
Here the constructibility of `y`{.Agda} is the hypothesis `DefOK A`{.Agda}.
<!--zh-->
这里 `y`{.Agda} 的可构造性就是假设 `DefOK A`{.Agda}。
<!--ja-->
ここで `y`{.Agda} の構成可能性は仮定 `DefOK A`{.Agda} である。
<!--/-->

```agda
        yS : S
        yS = y , ok y y∈
```

</div>
</details>

<!--en-->
## DefAt at a stage

At a stage of the constructible hierarchy both directions are available, so the formula `DefAt`{.Agda} expresses exactly the definable power set. For an ordinal `β`{.Agda}, the stage `Lset β`{.Agda} is an element of `S`{.Agda} by `LsetS`{.Agda}, and all members of its definable power set are constructible by `𝒟ₒ→isL`{.Agda}, which is the condition `DefOK`{.Agda}.
<!--zh-->
## [层]{.term-ref #stage}上的 DefAt

在可构造层级的一[层]{.term-ref #stage}上，两个方向都可用，所以公式 `DefAt`{.Agda} 表达的恰是可定义幂集。对序数 `β`{.Agda}，[层]{.term-ref #stage} `Lset β`{.Agda} 经 `LsetS`{.Agda} 是 `S`{.Agda} 的元素，而它的可定义幂集的所有成员由 `𝒟ₒ→isL`{.Agda} 是可构造的，这就是条件 `DefOK`{.Agda}。
<!--ja-->
## 段階での DefAt

構成可能階層の段階では両方向が使えるので、論理式 `DefAt`{.Agda} が表すのは定義可能な冪集合ちょうどである。順序数 `β`{.Agda} について、段階 `Lset β`{.Agda} は `LsetS`{.Agda} により `S`{.Agda} の要素であり、その定義可能な冪集合のすべての要素は `𝒟ₒ→isL`{.Agda} により構成可能である。これが条件 `DefOK`{.Agda} である。
<!--/-->

<!--en-->
**Theorem** (`DefAt-stage`{.Agda}) Let `β`{.Agda} be an ordinal and let the position `w`{.Agda} hold `Lset β`{.Agda}. Then the truth value of the satisfaction of `DefAt u w`{.Agda} equals the truth value of the equation of the set at `u`{.Agda} with `𝒟ₒ (Lset β)`{.Agda}.
<!--zh-->
**定理** (`DefAt-stage`{.Agda}) 设 `β`{.Agda} 是序数，位置 `w`{.Agda} 保存 `Lset β`{.Agda}。那么 `DefAt u w`{.Agda} 的满足这一真值，等于 `u`{.Agda} 处集合与 `𝒟ₒ (Lset β)`{.Agda} 相等这一真值。
<!--ja-->
**定理** (`DefAt-stage`{.Agda}) `β`{.Agda} を順序数とし、位置 `w`{.Agda} が `Lset β`{.Agda} を保持するとする。このとき、`DefAt u w`{.Agda} の充足という真理値は、`u`{.Agda} の集合が `𝒟ₒ (Lset β)`{.Agda} に等しいという真理値に等しい。
<!--/-->

```agda
DefAt-stage : (β : V♯) (oβ : IsOrd β) → ∀ {n} (u w : Fin n) (γ : Vec S n)
            → (lookup w γ) .fst ≡ Lset β
            → (γ ⊨̃ DefAt u w)
              ≡ ( Path♯ ((lookup u γ) .fst) (𝒟ₒ (Lset β))
                , nullPath ((lookup u γ) .fst) (𝒟ₒ (Lset β)) )
```

<!--en-->
**Proof** Both sides are truth values, so `Ω♯⁺≡`{.Agda} asks for an implication each way. The direction from satisfaction to the equation is `DefAt-out`{.Agda}, with `𝒟ₒ→isL`{.Agda} as the condition `DefOK`{.Agda}, and the converse is `DefAt-in`{.Agda}.
<!--zh-->
**证明** 两边都是真值，所以 `Ω♯⁺≡`{.Agda} 要求两个方向上的蕴含。从满足到等式的方向是 `DefAt-out`{.Agda}，其中 `𝒟ₒ→isL`{.Agda} 充当条件 `DefOK`{.Agda}；反方向是 `DefAt-in`{.Agda}。
<!--ja-->
**証明** 両辺は真理値なので、`Ω♯⁺≡`{.Agda} は各向きの含意を要求する。充足から等式への向きは `DefAt-out`{.Agda} であり、条件 `DefOK`{.Agda} には `𝒟ₒ→isL`{.Agda} を用いる。逆向きは `DefAt-in`{.Agda} である。
<!--/-->

```agda
DefAt-stage β oβ u w γ qw = Ω♯⁺≡
  (DefAt-out (LsetS β oβ) u w γ (𝒟ₒ→isL β oβ) qw)
  (DefAt-in (LsetS β oβ) u w γ qw)
```

<!--en-->
## Recap

The formula `DefAt u w`{.Agda} is built from three pieces: the codes of one-variable formulas over `w`{.Agda} (`isCodeAt`{.Agda}), the uniform satisfaction at the code (`satGraphAt`{.Agda}), and the subset of `w`{.Agda} that the value defines (`DefinesAt`{.Agda}). The theorems `DefAt-in`{.Agda} and `DefAt-out`{.Agda} identify its satisfaction with the equation of `u`{.Agda} and the definable power set of `w`{.Agda}, and `DefAt-stage`{.Agda} specializes them to the stages of the hierarchy. The next chapter uses this formula to describe a stage by the stages below it.
<!--zh-->
## 小结

公式 `DefAt u w`{.Agda} 由三部分构成：`w`{.Agda} 上一元公式的码 (`isCodeAt`{.Agda})、码处的一致满足关系 (`satGraphAt`{.Agda})，以及取值所定义的 `w`{.Agda} 的子集 (`DefinesAt`{.Agda})。定理 `DefAt-in`{.Agda} 与 `DefAt-out`{.Agda} 把它的满足等同于 `u`{.Agda} 与 `w`{.Agda} 的可定义幂集相等，`DefAt-stage`{.Agda} 再把它们特化到[层级]{.term-ref #hierarchy}的各[层]{.term-ref #stage}。下一章用这条公式，通过较低的各[层]{.term-ref #stage}来描述一[层]{.term-ref #stage}。
<!--ja-->
## まとめ

論理式 `DefAt u w`{.Agda} は三つの部分からなる。`w`{.Agda} 上の一変数の論理式の符号 (`isCodeAt`{.Agda})、その符号での一様な充足関係 (`satGraphAt`{.Agda})、そして値が定義する `w`{.Agda} の部分集合 (`DefinesAt`{.Agda}) である。定理 `DefAt-in`{.Agda} と `DefAt-out`{.Agda} は、その充足を、`u`{.Agda} が `w`{.Agda} の定義可能な冪集合に等しいことと同一視し、`DefAt-stage`{.Agda} はそれらを階層の段階へ特化する。次章では、この論理式を用いて、ある段階をそれより下の段階によって記述する。
<!--/-->
