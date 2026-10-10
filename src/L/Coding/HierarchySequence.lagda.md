```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# A sequence for the constructible hierarchy
<!--zh-->
# 可构造层级的序列
<!--ja-->
# 構成可能階層を表す列
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
A stage of the constructible hierarchy is the union of the definable power sets of the earlier stages. A formula cannot name the function that sends each earlier index to its stage, since the formula is itself part of the description of that function. So we describe the stages relative to an approximation, a function that records a value at each member of a set. This chapter describes the stages of the constructible hierarchy by a first-order condition on approximations: a set is the stage at a given set, relative to a function that approximates the hierarchy below it, when its members are exactly the members of the definable power sets of the values that the function records at members of that set (`StepAt`{.Agda}). It packages the resulting graph formula, exported as `LsetGraphAt`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
可构造层级的一[层]{.term-ref #stage}是更早各[层]{.term-ref #stage}的可定义幂集之并。公式不能点名那个把每个较早的下标送到它的[层]{.term-ref #stage}的函数，因为公式本身就是对该函数的描述的一部分。所以我们相对于一个逼近来描述各[层]{.term-ref #stage}，逼近是在集合的每个成员处记录一个值的函数。本章用一条关于逼近的一阶条件来描述可构造层级的各[层]{.term-ref #stage}：相对于在某个集合之下逼近该[层级]{.term-ref #hierarchy}的函数，一个集合是该集合处的[层]{.term-ref #stage}，当且仅当它的成员恰是该函数在该集合的成员处所记录之值的可定义幂集的成员 (`StepAt`{.Agda})。本章把由此得到的图公式打包，并以 `LsetGraphAt`{.Agda} 之名导出。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
構成可能階層の段階は、それより前の段階の定義可能な冪集合の和集合である。論理式は、各前の添字をその段階へ送る関数を名指すことができない。論理式自身がその関数の記述の一部だからである。そこで、集合の各要素に値を記録する関数である近似に対して、段階を記述する。本章は、構成可能階層の各段階を、近似についての一階の条件で記述する。ある集合より下で階層を近似する関数に対して、ある集合がその集合での段階であるのは、その要素が、関数がその集合の要素で記録する値の定義可能な冪集合の要素にちょうど一致するときである (`StepAt`{.Agda})。結果として得られるグラフの論理式をまとめ、`LsetGraphAt`{.Agda} として公開する。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.HierarchySequence {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; 𝒟ₒ )
open import L.Coding.Model {ℓ} Ω♯r using ( appAt; appAt-adequate; domAt; domAt-in; domAt-out; prAtL; prAtL-adequate )
open import L.Coding.Expressions {ℓ} Ω♯r using ( extAt; extAt-out; extAt-in; extAt-in-both; sh2; sh4 )
open import L.Coding.DefinablePowerSet {ℓ} nr Ω♯r using ( DefAt; DefAt-in; DefAt-out )
```

<!--en-->
Elements of the constructible universe are sets together with a proof of constructibility, and `S`{.Agda} is their type. Membership in the cumulative hierarchy is `x ∈ᵗ y`{.Agda}, and satisfaction in the constructible universe is `γ ⊨ φ`{.Agda}, supplied by the module `AbsL`{.Agda}.
<!--zh-->
可构造宇宙的元素是带有可构造性证明的集合，`S`{.Agda} 是它们的类型。累积层级中的成员关系记作 `x ∈ᵗ y`{.Agda}，可构造宇宙中的满足关系记作 `γ ⊨ φ`{.Agda}，由模块 `AbsL`{.Agda} 提供。
<!--ja-->
構成可能宇宙の要素は、構成可能性の証明を伴う集合であり、`S`{.Agda} はその型である。累積階層での帰属関係は `x ∈ᵗ y`{.Agda}、構成可能宇宙での充足関係は `γ ⊨ φ`{.Agda} と書き、後者はモジュール `AbsL`{.Agda} が与える。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

<!--en-->
## The step from an approximation

The set at `v`{.Agda} is the stage at `b`{.Agda} relative to `f`{.Agda} when its members are exactly the sets in the definable power set of some value that `f`{.Agda} records at some member of `b`{.Agda}. Three existential quantifiers carry this: the index `c`{.Agda}, the value `w`{.Agda} that `f`{.Agda} records at `c`{.Agda}, and the definable power set `d`{.Agda} of `w`{.Agda}. The power set has to be bound by a quantifier, because `DefAt`{.Agda} describes it by a formula and gives no term for it.
<!--zh-->
## 由逼近得到的一步

`v`{.Agda} 处的集合是 `b`{.Agda} 处相对于 `f`{.Agda} 的[层]{.term-ref #stage}，当且仅当它的成员恰是 `f`{.Agda} 在 `b`{.Agda} 的某个成员处所记录之值的可定义幂集中的集合。三个存在量词承担这一点：下标 `c`{.Agda}、`f`{.Agda} 在 `c`{.Agda} 处记录的值 `w`{.Agda}，以及 `w`{.Agda} 的可定义幂集 `d`{.Agda}。幂集必须由量词约束，因为 `DefAt`{.Agda} 用一条公式描述它，而没有给出指称它的项。
<!--ja-->
## 近似から得られる一歩

`v`{.Agda} の集合が、`f`{.Agda} に対する `b`{.Agda} での段階であるのは、その要素が、`f`{.Agda} が `b`{.Agda} のある要素で記録する値の定義可能な冪集合の中の集合にちょうど一致するときである。三つの存在量化子がこれを担う。添字 `c`{.Agda}、`f`{.Agda} が `c`{.Agda} で記録する値 `w`{.Agda}、そして `w`{.Agda} の定義可能な冪集合 `d`{.Agda} である。冪集合は量化子で束縛しなければならない。`DefAt`{.Agda} は論理式でそれを記述するだけで、それを指す項を与えないからである。
<!--/-->

<!--en-->
**Definition** (`StepBody`{.Agda}) The body is read in an environment whose innermost four positions hold the definable power set `d`{.Agda} at position 0, the value `w`{.Agda} at 1, the index `c`{.Agda} at 2 and the candidate member `z`{.Agda} at 3. It conjoins four conditions: `c`{.Agda} belongs to `b`{.Agda}; the pair of `c`{.Agda} and `w`{.Agda} is an entry of `f`{.Agda}; the set `d`{.Agda} is the definable power set of `w`{.Agda}, by `DefAt`{.Agda}; and `z`{.Agda} belongs to `d`{.Agda}. The function `sh4`{.Agda} moves the positions `b`{.Agda} and `f`{.Agda} past the four new binders.
<!--zh-->
**定义** (`StepBody`{.Agda}) 主体在这样的环境中读取：最内层的四个位置保存可定义幂集 `d`{.Agda} (位置 0)、值 `w`{.Agda} (位置 1)、下标 `c`{.Agda} (位置 2) 和候选成员 `z`{.Agda} (位置 3)。它合取四个条件：`c`{.Agda} 属于 `b`{.Agda}；`c`{.Agda} 与 `w`{.Agda} 的对是 `f`{.Agda} 的一项；集合 `d`{.Agda} 是 `w`{.Agda} 的可定义幂集 (由 `DefAt`{.Agda} 表达)；`z`{.Agda} 属于 `d`{.Agda}。函数 `sh4`{.Agda} 把位置 `b`{.Agda} 与 `f`{.Agda} 移过四个新的约束子。
<!--ja-->
**定義** (`StepBody`{.Agda}) 本体は、最も内側の四つの位置が、定義可能な冪集合 `d`{.Agda} (位置 0)、値 `w`{.Agda} (位置 1)、添字 `c`{.Agda} (位置 2)、候補の要素 `z`{.Agda} (位置 3) を保持する環境で読まれる。本体は四つの条件の連言である。`c`{.Agda} が `b`{.Agda} に属する。`c`{.Agda} と `w`{.Agda} の対が `f`{.Agda} の項目である。集合 `d`{.Agda} が `w`{.Agda} の定義可能な冪集合である (`DefAt`{.Agda})。`z`{.Agda} が `d`{.Agda} に属する。関数 `sh4`{.Agda} は、位置 `b`{.Agda} と `f`{.Agda} を四つの新しい束縛子の先へ移す。
<!--/-->

```agda
StepBody : ∀ {n} → Fin n → Fin n → Formula S (suc (suc (suc (suc n))))
StepBody b f = (var (suc (suc zero)) ∈̇ var (sh4 b))
             ∧̇ ( appAt (sh4 f) (suc (suc zero)) (suc zero)
               ∧̇ ( DefAt zero (suc zero)
                 ∧̇ (var (suc (suc (suc zero))) ∈̇ var zero) ) )
```

<!--en-->
**Definition** (`StepAt`{.Agda}) The formula `StepAt v b f`{.Agda} describes the set at `v`{.Agda} by extension: its members are the sets `z`{.Agda} for which some `c`{.Agda}, `w`{.Agda} and `d`{.Agda} satisfy the body. The condition is written once, inside `extAt`{.Agda}, and both readings of the extension are its projections. The definition is opaque, so satisfying the formula at a concrete environment does not evaluate its body; only the readings below unfold it.
<!--zh-->
**定义** (`StepAt`{.Agda}) 公式 `StepAt v b f`{.Agda} 按外延描述 `v`{.Agda} 处的集合：它的成员是这样的集合 `z`{.Agda}，使得某些 `c`{.Agda}、`w`{.Agda} 和 `d`{.Agda} 满足主体。条件只在 `extAt`{.Agda} 之内写一次，外延的两个读法都是它的投影。该定义是不透明的，所以在具体环境中满足这条公式时不会求值其主体；只有下面的读法展开它。
<!--ja-->
**定義** (`StepAt`{.Agda}) 論理式 `StepAt v b f`{.Agda} は `v`{.Agda} の集合を外延で記述する。その要素は、ある `c`{.Agda}、`w`{.Agda}、`d`{.Agda} が本体を満たすような集合 `z`{.Agda} である。条件は `extAt`{.Agda} の中で一度だけ書かれ、外延の二つの読解はその射影である。この定義は不透明なので、具体的な環境で論理式を充足するときに本体は評価されない。それを展開するのは以下の読み方だけである。
<!--/-->

```agda
opaque
  StepAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
  StepAt v b f = extAt v (∃̇ (∃̇ (∃̇ (StepBody b f))))
```

<!--en-->
**Definition** (`Records`{.Agda}) The host-level fact that `f`{.Agda} records `w`{.Agda} at `c`{.Agda}: the set `c`{.Agda} belongs to the set at `b`{.Agda}, and the pair of `c`{.Agda} and `w`{.Agda} belongs to the set at `f`{.Agda}.
<!--zh-->
**定义** (`Records`{.Agda}) 宿主一侧的事实：`f`{.Agda} 在 `c`{.Agda} 处记录 `w`{.Agda}，即集合 `c`{.Agda} 属于 `b`{.Agda} 处的集合，并且 `c`{.Agda} 与 `w`{.Agda} 的对属于 `f`{.Agda} 处的集合。
<!--ja-->
**定義** (`Records`{.Agda}) `f`{.Agda} が `c`{.Agda} で `w`{.Agda} を記録するというホスト側の事実。集合 `c`{.Agda} が `b`{.Agda} の集合に属し、`c`{.Agda} と `w`{.Agda} の対が `f`{.Agda} の集合に属する。
<!--/-->

```agda
Records : ∀ {n} → Fin n → Fin n → Vec S n → S → S → Type (ℓ-suc ℓ)
Records b f γ c w = c .fst ∈ᵗ (lookup b γ) .fst
                  × pr (c .fst) (w .fst) ∈ᵗ (lookup f γ) .fst
```

<!--en-->
**Definition** (`StepOf`{.Agda}) The host-level form of membership in the stage: `z`{.Agda} lies in the definable power set of a value `w`{.Agda} that `f`{.Agda} records at some `c`{.Agda}.
<!--zh-->
**定义** (`StepOf`{.Agda}) 属于该[层]{.term-ref #stage}的宿主一侧形式：`z`{.Agda} 属于 `f`{.Agda} 在某个 `c`{.Agda} 处记录的值 `w`{.Agda} 的可定义幂集。
<!--ja-->
**定義** (`StepOf`{.Agda}) 段階への所属のホスト側の形。`z`{.Agda} は、`f`{.Agda} がある `c`{.Agda} で記録する値 `w`{.Agda} の定義可能な冪集合に属する。
<!--/-->

```agda
StepOf : ∀ {n} → Fin n → Fin n → Vec S n → S → Type (ℓ-suc ℓ)
StepOf b f γ z = Σ[ c ∶ S ] Σ[ w ∶ S ]
                   (Records b f γ c w × z .fst ∈ᵗ 𝒟ₒ (w .fst))
```

<!--en-->
**Definition** (`PowOK`{.Agda}) One side condition accompanies the step: for every value that `f`{.Agda} records, its definable power set is itself constructible. Both directions of the step need it. To satisfy the body one has to supply the definable power set as an element of the model, since the quantifiers range over `S`{.Agda}. To read the body back, the lemma `DefAt-out`{.Agda} needs the members of the power set to be constructible, which follows from the constructibility of the power set by transitivity.
<!--zh-->
**定义** (`PowOK`{.Agda}) 这一步附带一个边界条件：对 `f`{.Agda} 所记录的每个值，它的可定义幂集本身是可构造的。步的两个方向都需要它。要满足主体，必须把可定义幂集作为模型的元素提供出来，因为量词在 `S`{.Agda} 上取值。要读回主体，引理 `DefAt-out`{.Agda} 需要幂集的成员是可构造的，这由幂集的可构造性经传递性得到。
<!--ja-->
**定義** (`PowOK`{.Agda}) この一歩には一つの副条件が伴う。`f`{.Agda} が記録する各値について、その定義可能な冪集合自身が構成可能である。一歩の両方向がこれを必要とする。本体を満たすには、量化子が `S`{.Agda} 上を動くので、定義可能な冪集合をモデルの要素として与えなければならない。本体を読み戻すには、補題 `DefAt-out`{.Agda} が冪集合の要素の構成可能性を要求し、これは冪集合の構成可能性から推移性により従う。
<!--/-->

```agda
PowOK : ∀ {n} → Fin n → Fin n → Vec S n → Type (ℓ-suc ℓ)
PowOK b f γ = (c w : S) → Records b f γ c w → ⟨ isL (𝒟ₒ (w .fst)) ⟩
```

<!--en-->
## Reading and building a step

The two readings of `StepAt`{.Agda} are proved for fixed positions `v`{.Agda}, `b`{.Agda}, `f`{.Agda} and an environment `γ`{.Agda}. The abbreviation `Φ`{.Agda} below is the three existentials over the body, and the helper lemmas are private.
<!--zh-->
## 读取与构造一步

`StepAt`{.Agda} 的两个读法，对固定的位置 `v`{.Agda}、`b`{.Agda}、`f`{.Agda} 与环境 `γ`{.Agda} 证明。下面的简写 `Φ`{.Agda} 是主体之上的三个存在量词，辅助引理是私有的。
<!--ja-->
## 一歩の読み取りと構成

`StepAt`{.Agda} の二つの読解は、固定された位置 `v`{.Agda}、`b`{.Agda}、`f`{.Agda} と環境 `γ`{.Agda} について証明する。以下の略記 `Φ`{.Agda} は本体の上の三つの存在量化子であり、補助的な補題は非公開である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (v b f : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`Φ`{.Agda}) The three existentials over the body, with the candidate member `z`{.Agda} left free.
<!--zh-->
**构造** (`Φ`{.Agda}) 主体之上的三个存在量词，候选成员 `z`{.Agda} 保持自由。
<!--ja-->
**構成** (`Φ`{.Agda}) 本体の上の三つの存在量化子。候補の要素 `z`{.Agda} は自由のままである。
<!--/-->

```agda
  private
    Φ : Formula S (suc n)
    Φ = ∃̇ (∃̇ (∃̇ (StepBody b f)))
```

<!--en-->
**Lemma** (`readBody`{.Agda}) If `PowOK b f γ`{.Agda} holds and the body is satisfied at the environment `d ∷ w ∷ c ∷ z ∷ γ`{.Agda}, then `z`{.Agda} satisfies `StepOf`{.Agda}.
<!--zh-->
**引理** (`readBody`{.Agda}) 若 `PowOK b f γ`{.Agda} 成立，且主体在环境 `d ∷ w ∷ c ∷ z ∷ γ`{.Agda} 中得到满足，则 `z`{.Agda} 满足 `StepOf`{.Agda}。
<!--ja-->
**補題** (`readBody`{.Agda}) `PowOK b f γ`{.Agda} が成り立ち、本体が環境 `d ∷ w ∷ c ∷ z ∷ γ`{.Agda} で充足されるなら、`z`{.Agda} は `StepOf`{.Agda} を満たす。
<!--/-->

```agda
    readBody : PowOK b f γ → (z c w d : S)
             → ⟨ (d ∷ w ∷ c ∷ z ∷ γ) ⊨ StepBody b f ⟩♯ → StepOf b f γ z
```

<!--en-->
**Proof** The four conjuncts supply the membership of `c`{.Agda}, the entry of `f`{.Agda}, the description of `d`{.Agda} and the membership of `z`{.Agda}. The result starts with the witnesses `c`{.Agda} and `w`{.Agda}.
<!--zh-->
**证明** 四个合取支依次给出 `c`{.Agda} 的成员关系、`f`{.Agda} 的表项、`d`{.Agda} 的描述以及 `z`{.Agda} 的成员关系。结果以见证 `c`{.Agda} 与 `w`{.Agda} 开头。
<!--ja-->
**証明** 四つの連言の項は、`c`{.Agda} の所属、`f`{.Agda} の項目、`d`{.Agda} の記述、`z`{.Agda} の所属を与える。結果は証人 `c`{.Agda} と `w`{.Agda} から始まる。
<!--/-->

```agda
    readBody ok z c w d (hb , (ha , (hd , hz))) =
      c , w , rec , subst (λ X → z .fst ∈ᵗ X) qd hz
      where
```

<!--en-->
The record `rec`{.Agda} consists of the membership of `c`{.Agda} and the entry of `f`{.Agda}, after the adequacy theorem `appAt-adequate`{.Agda} converts the entry.
<!--zh-->
记录 `rec`{.Agda} 由 `c`{.Agda} 的成员关系和 `f`{.Agda} 的表项组成，其中表项经充分性定理 `appAt-adequate`{.Agda} 转换。
<!--ja-->
記録 `rec`{.Agda} は、`c`{.Agda} の所属と `f`{.Agda} の項目からなる。項目は妥当性定理 `appAt-adequate`{.Agda} で変換される。
<!--/-->

```agda
      rec : Records b f γ c w
      rec = hb , subst ⟨_⟩♯ (appAt-adequate
        (sh4 f) (suc (suc zero)) (suc zero) (d ∷ w ∷ c ∷ z ∷ γ)) ha
```

<!--en-->
The description of `d`{.Agda} gives `d`{.Agda} the value `𝒟ₒ w`{.Agda}, by `DefAt-out`{.Agda}. Its side condition is that the members of `𝒟ₒ w`{.Agda} are constructible, which follows from `PowOK`{.Agda} and the transitivity of `isL`{.Agda}. The membership of `z`{.Agda} then moves from `d`{.Agda} to `𝒟ₒ w`{.Agda}.
<!--zh-->
由 `DefAt-out`{.Agda}，`d`{.Agda} 的描述使 `d`{.Agda} 取值 `𝒟ₒ w`{.Agda}。它的边界条件是 `𝒟ₒ w`{.Agda} 的成员可构造，这由 `PowOK`{.Agda} 和 `isL`{.Agda} 的传递性得到。随后 `z`{.Agda} 的成员关系从 `d`{.Agda} 转到 `𝒟ₒ w`{.Agda}。
<!--ja-->
`d`{.Agda} の記述は、`DefAt-out`{.Agda} により `d`{.Agda} が `𝒟ₒ w`{.Agda} に等しいことを与える。その副条件は `𝒟ₒ w`{.Agda} の要素が構成可能であることで、これは `PowOK`{.Agda} と `isL`{.Agda} の推移性から従う。すると `z`{.Agda} の所属が `d`{.Agda} から `𝒟ₒ w`{.Agda} へ移る。
<!--/-->

```agda
      qd : d .fst ≡ 𝒟ₒ (w .fst)
      qd = DefAt-out w zero (suc zero) (d ∷ w ∷ c ∷ z ∷ γ)
        (λ x x∈ → isL-trans {x = 𝒟ₒ (w .fst)} {y = x} x∈ (ok c w rec)) refl hd
```

<!--en-->
**Lemma** (`unfold`{.Agda}) Under `PowOK b f γ`{.Agda}, a satisfaction of `Φ`{.Agda} at `z`{.Agda} gives, under the sheaf existential, a witness of `StepOf`{.Agda}.
<!--zh-->
**引理** (`unfold`{.Agda}) 在 `PowOK b f γ`{.Agda} 之下，`Φ`{.Agda} 在 `z`{.Agda} 处的满足，在层化存在量化之下给出 `StepOf`{.Agda} 的见证。
<!--ja-->
**補題** (`unfold`{.Agda}) `PowOK b f γ`{.Agda} の下で、`z`{.Agda} での `Φ`{.Agda} の充足は、層化存在量化の下で `StepOf`{.Agda} の証人を与える。
<!--/-->

```agda
    unfold : PowOK b f γ → (z : S)
           → ⟨ (z ∷ γ) ⊨ Φ ⟩♯ → ∥ StepOf b f γ z ∥♯[ ℓ ]
```

<!--en-->
**Proof** The target is a sheaf existential, so `bind♯`{.Agda} may open the three existentials one after another, for the index, the value and the power set. Each step stays inside the target, so no witness escapes from the sheaf existential.
<!--zh-->
**证明** 目标是层化存在量化，所以 `bind♯`{.Agda} 可以依次打开三个存在量词，分别对应下标、值和幂集。每一步都留在目标之内，因此没有见证逃出层化存在量化。
<!--ja-->
**証明** 目標は層化存在量化なので、`bind♯`{.Agda} は三つの存在量化子を、添字、値、冪集合の順に一つずつ開ける。どの段階も目標の内側にとどまるので、証人は層化存在量化から外へ出ない。
<!--/-->

```agda
    unfold ok z h = bind♯ h viaArg
      where
```

<!--en-->
The innermost step, `viaPow`{.Agda}, reads the body with `readBody`{.Agda} and wraps the result by `∣_∣♯`{.Agda}.
<!--zh-->
最内层的步骤 `viaPow`{.Agda} 用 `readBody`{.Agda} 读取主体，并用 `∣_∣♯`{.Agda} 包起来。
<!--ja-->
最も内側の段階 `viaPow`{.Agda} は、`readBody`{.Agda} で本体を読み、結果を `∣_∣♯`{.Agda} で包む。
<!--/-->

```agda
      viaPow : (c w : S)
             → Σ[ d ∶ S ] ⟨ (d ∷ w ∷ c ∷ z ∷ γ) ⊨ StepBody b f ⟩♯
             → ∥ StepOf b f γ z ∥♯[ ℓ ]
      viaPow c w (d , hd) = ∣ readBody ok z c w d hd ∣♯
```

<!--en-->
The step `viaVal`{.Agda} opens the existential for the power set and hands the body to `viaPow`{.Agda}.
<!--zh-->
步骤 `viaVal`{.Agda} 打开幂集的存在量词，并把主体交给 `viaPow`{.Agda}。
<!--ja-->
段階 `viaVal`{.Agda} は冪集合の存在量化子を開き、本体を `viaPow`{.Agda} に渡す。
<!--/-->

```agda
      viaVal : (c : S)
             → Σ[ w ∶ S ] ⟨ (w ∷ c ∷ z ∷ γ) ⊨ ∃̇ (StepBody b f) ⟩♯
             → ∥ StepOf b f γ z ∥♯[ ℓ ]
      viaVal c (w , hw) = bind♯ hw (viaPow c w)
```

<!--en-->
The step `viaArg`{.Agda} opens the existential for the value and hands the rest to `viaVal`{.Agda}.
<!--zh-->
步骤 `viaArg`{.Agda} 打开值的存在量词，并把其余部分交给 `viaVal`{.Agda}。
<!--ja-->
段階 `viaArg`{.Agda} は値の存在量化子を開き、残りを `viaVal`{.Agda} に渡す。
<!--/-->

```agda
      viaArg : Σ[ c ∶ S ] ⟨ (c ∷ z ∷ γ) ⊨ ∃̇ (∃̇ (StepBody b f)) ⟩♯
             → ∥ StepOf b f γ z ∥♯[ ℓ ]
      viaArg (c , hc) = bind♯ hc (viaVal c)
```

<!--en-->
**Lemma** (`fill`{.Agda}) Conversely, under `PowOK b f γ`{.Agda}, a witness of `StepOf`{.Agda} at `z`{.Agda} gives a satisfaction of `Φ`{.Agda}.
<!--zh-->
**引理** (`fill`{.Agda}) 反过来，在 `PowOK b f γ`{.Agda} 之下，`z`{.Agda} 处 `StepOf`{.Agda} 的见证给出 `Φ`{.Agda} 的满足。
<!--ja-->
**補題** (`fill`{.Agda}) 逆に、`PowOK b f γ`{.Agda} の下で、`z`{.Agda} での `StepOf`{.Agda} の証人は `Φ`{.Agda} の充足を与える。
<!--/-->

```agda
    fill : PowOK b f γ → (z : S) → StepOf b f γ z → ⟨ (z ∷ γ) ⊨ Φ ⟩♯
```

<!--en-->
**Proof** The witnesses are the index `c`{.Agda}, the value `w`{.Agda} and the power set, introduced by `∣_∣♯`{.Agda}. The conjuncts of the body are then the membership of `c`{.Agda}, the entry, the description of the power set, and the membership of `z`{.Agda}.
<!--zh-->
**证明** 见证是下标 `c`{.Agda}、值 `w`{.Agda} 和幂集，由 `∣_∣♯`{.Agda} 引入。主体的各个合取支依次是 `c`{.Agda} 的成员关系、表项、幂集的描述，以及 `z`{.Agda} 的成员关系。
<!--ja-->
**証明** 証人は添字 `c`{.Agda}、値 `w`{.Agda}、冪集合で、`∣_∣♯`{.Agda} で導入する。本体の連言の項は、`c`{.Agda} の所属、項目、冪集合の記述、`z`{.Agda} の所属である。
<!--/-->

```agda
    fill ok z (c , (w , (rec , hz))) =
      ∣ c , ∣ w , ∣ D , (rec .fst , (ha , (hdef , hz))) ∣♯ ∣♯ ∣♯
      where
```

<!--en-->
The power set is an element of `S`{.Agda}, by the constructibility that `PowOK`{.Agda} provides.
<!--zh-->
幂集是 `S`{.Agda} 的元素，由 `PowOK`{.Agda} 提供的可构造性保证。
<!--ja-->
冪集合は `S`{.Agda} の要素であり、その構成可能性は `PowOK`{.Agda} が与える。
<!--/-->

```agda
      D : S
      D = 𝒟ₒ (w .fst) , ok c w rec
```

<!--en-->
The entry is converted back into a satisfaction of the application reader by `appAt-adequate`{.Agda}.
<!--zh-->
表项由 `appAt-adequate`{.Agda} 转换回应用读式的满足。
<!--ja-->
項目は `appAt-adequate`{.Agda} により、適用の読解式の充足に戻される。
<!--/-->

```agda
      ha : ⟨ (D ∷ w ∷ c ∷ z ∷ γ) ⊨ appAt (sh4 f) (suc (suc zero)) (suc zero) ⟩♯
      ha = subst ⟨_⟩♯ (sym (appAt-adequate
        (sh4 f) (suc (suc zero)) (suc zero) (D ∷ w ∷ c ∷ z ∷ γ))) (rec .snd)
```

<!--en-->
The description of the power set is `DefAt-in`{.Agda}, with both equations `refl`{.Agda}.
<!--zh-->
幂集的描述是 `DefAt-in`{.Agda}，两个等式都是 `refl`{.Agda}。
<!--ja-->
冪集合の記述は `DefAt-in`{.Agda} で、二つの等式はどちらも `refl`{.Agda} である。
<!--/-->

```agda
      hdef : ⟨ (D ∷ w ∷ c ∷ z ∷ γ) ⊨ DefAt zero (suc zero) ⟩♯
      hdef = DefAt-in w zero (suc zero) (D ∷ w ∷ c ∷ z ∷ γ) refl refl
```

<!--en-->
The readings below unfold the opaque definition of `StepAt`{.Agda}.
<!--zh-->
下面的读法展开 `StepAt`{.Agda} 的不透明定义。
<!--ja-->
以下の読み方は `StepAt`{.Agda} の不透明な定義を展開する。
<!--/-->

```agda
  opaque
    unfolding StepAt
```

<!--en-->
**Theorem** (`StepAt-out`{.Agda}) If `StepAt v b f`{.Agda} is satisfied and `PowOK b f γ`{.Agda} holds, then every member of the set at `v`{.Agda} is, under the sheaf existential, a witness of `StepOf`{.Agda}.
<!--zh-->
**定理** (`StepAt-out`{.Agda}) 若 `StepAt v b f`{.Agda} 得到满足且 `PowOK b f γ`{.Agda} 成立，则 `v`{.Agda} 处集合的每个成员，在层化存在量化之下，都是 `StepOf`{.Agda} 的一个见证。
<!--ja-->
**定理** (`StepAt-out`{.Agda}) `StepAt v b f`{.Agda} が充足され、`PowOK b f γ`{.Agda} が成り立つなら、`v`{.Agda} の集合の各要素は、層化存在量化の下で、`StepOf`{.Agda} の証人である。
<!--/-->

```agda
    StepAt-out : ⟨ γ ⊨ StepAt v b f ⟩♯ → PowOK b f γ
               → (z : S) → z .fst ∈ᵗ (lookup v γ) .fst → ∥ StepOf b f γ z ∥♯[ ℓ ]
```

<!--en-->
**Proof** The lemma `extAt-out`{.Agda} gives `Φ`{.Agda} at the member, and `unfold`{.Agda} turns it into a witness of `StepOf`{.Agda}.
<!--zh-->
**证明** 引理 `extAt-out`{.Agda} 在该成员处给出 `Φ`{.Agda}，`unfold`{.Agda} 再把它变成 `StepOf`{.Agda} 的见证。
<!--ja-->
**証明** 補題 `extAt-out`{.Agda} がその要素で `Φ`{.Agda} を与え、`unfold`{.Agda} がそれを `StepOf`{.Agda} の証人に変える。
<!--/-->

```agda
    StepAt-out h ok z z∈ = unfold ok z (extAt-out v Φ γ h z z∈)
```

<!--en-->
**Theorem** (`StepAt-back`{.Agda}) Conversely, if `StepAt v b f`{.Agda} is satisfied and `PowOK b f γ`{.Agda} holds, then a witness of `StepOf`{.Agda} at `z`{.Agda} puts `z`{.Agda} in the set at `v`{.Agda}.
<!--zh-->
**定理** (`StepAt-back`{.Agda}) 反过来，若 `StepAt v b f`{.Agda} 得到满足且 `PowOK b f γ`{.Agda} 成立，则 `z`{.Agda} 处 `StepOf`{.Agda} 的见证使 `z`{.Agda} 属于 `v`{.Agda} 处的集合。
<!--ja-->
**定理** (`StepAt-back`{.Agda}) 逆に、`StepAt v b f`{.Agda} が充足され、`PowOK b f γ`{.Agda} が成り立つなら、`z`{.Agda} での `StepOf`{.Agda} の証人は `z`{.Agda} を `v`{.Agda} の集合に入れる。
<!--/-->

```agda
    StepAt-back : ⟨ γ ⊨ StepAt v b f ⟩♯ → PowOK b f γ
                → (z : S) → StepOf b f γ z → z .fst ∈ᵗ (lookup v γ) .fst
```

<!--en-->
**Proof** The lemma `extAt-in`{.Agda} asks for `Φ`{.Agda} at `z`{.Agda}, which is `fill`{.Agda}.
<!--zh-->
**证明** 引理 `extAt-in`{.Agda} 要求 `z`{.Agda} 处的 `Φ`{.Agda}，这就是 `fill`{.Agda}。
<!--ja-->
**証明** 補題 `extAt-in`{.Agda} は `z`{.Agda} での `Φ`{.Agda} を要求し、これが `fill`{.Agda} である。
<!--/-->

```agda
    StepAt-back h ok z s = extAt-in v Φ γ h z (fill ok z s)
```

<!--en-->
**Theorem** (`StepAt-in`{.Agda}) Suppose that `PowOK b f γ`{.Agda} holds, that every member of the set at `v`{.Agda} is under the sheaf existential a witness of `StepOf`{.Agda}, and that every witness of `StepOf`{.Agda} is a member. Then `StepAt v b f`{.Agda} is satisfied.
<!--zh-->
**定理** (`StepAt-in`{.Agda}) 设 `PowOK b f γ`{.Agda} 成立，`v`{.Agda} 处集合的每个成员在层化存在量化之下都是 `StepOf`{.Agda} 的见证，并且 `StepOf`{.Agda} 的每个见证都是成员。那么 `StepAt v b f`{.Agda} 得到满足。
<!--ja-->
**定理** (`StepAt-in`{.Agda}) `PowOK b f γ`{.Agda} が成り立ち、`v`{.Agda} の集合の各要素が層化存在量化の下で `StepOf`{.Agda} の証人であり、`StepOf`{.Agda} の各証人が要素であるとする。このとき `StepAt v b f`{.Agda} が充足される。
<!--/-->

```agda
    StepAt-in : PowOK b f γ
              → ((z : S) → z .fst ∈ᵗ (lookup v γ) .fst → ∥ StepOf b f γ z ∥♯[ ℓ ])
              → ((z : S) → StepOf b f γ z → z .fst ∈ᵗ (lookup v γ) .fst)
              → ⟨ γ ⊨ StepAt v b f ⟩♯
```

<!--en-->
**Proof** The lemma `extAt-in-both`{.Agda} asks for two implications between membership and `Φ`{.Agda}. In each, the goal is a null proposition, so `recΩ`{.Agda} opens the sheaf existential: for the first it comes from the hypothesis on members and is converted by `fill`{.Agda}, and for the second it comes from `unfold`{.Agda} and is converted by the hypothesis on witnesses.
<!--zh-->
**证明** 引理 `extAt-in-both`{.Agda} 要求在成员关系与 `Φ`{.Agda} 之间给出两个蕴含。在两个蕴含中，目标都是零化命题，所以 `recΩ`{.Agda} 打开层化存在量化：第一个中，它来自关于成员的假设，由 `fill`{.Agda} 转换；第二个中，它来自 `unfold`{.Agda}，由关于见证的假设转换。
<!--ja-->
**証明** 補題 `extAt-in-both`{.Agda} は、所属と `Φ`{.Agda} の間の二つの含意を要求する。どちらでもゴールは零化命題なので、`recΩ`{.Agda} が層化存在量化を開く。第一の含意では、それは要素についての仮定から来て、`fill`{.Agda} で変換される。第二の含意では、それは `unfold`{.Agda} から来て、証人についての仮定で変換される。
<!--/-->

```agda
    StepAt-in ok into back = extAt-in-both v Φ γ
      (λ z z∈ → recΩ ((z ∷ γ) ⊨ Φ) (fill ok z) (into z z∈))
      (λ z h → recΩ (z .fst ∈ (lookup v γ) .fst) (back z) (unfold ok z h))
```

</div>
</details>

<!--en-->
## The shape of a recursion

The remaining definitions use the step only through a formula `Step v b f`{.Agda} with the meaning of `StepAt`{.Agda}, so they are stated for an arbitrary step and instantiated at the end of the chapter. An approximation on a set `a`{.Agda} is a function `f`{.Agda} that is defined exactly on the members of `a`{.Agda}, such that every value `z`{.Agda} it records at an argument `c`{.Agda} is the step at `c`{.Agda} computed from `f`{.Agda} itself. The graph then says that a set is the step at `b`{.Agda} computed from some approximation on `b`{.Agda}.
<!--zh-->
## 递归的形状

其余定义只通过一条意义同 `StepAt`{.Agda} 的公式 `Step v b f`{.Agda} 来使用这一步，所以它们对任意的步来陈述，在本章末尾再实例化。集合 `a`{.Agda} 上的逼近是这样的函数 `f`{.Agda}：它恰好在 `a`{.Agda} 的成员上有定义，并且它在参数 `c`{.Agda} 处记录的每个值 `z`{.Agda}，都是由 `f`{.Agda} 自身算出的 `c`{.Agda} 处的步。于是图说的是：一个集合是由 `b`{.Agda} 上某个逼近算出的 `b`{.Agda} 处的步。
<!--ja-->
## 再帰の形

残りの定義は、一歩を `StepAt`{.Agda} と同じ意味の論理式 `Step v b f`{.Agda} を通してのみ用いるので、任意の一歩について述べ、章の最後で具体化する。集合 `a`{.Agda} 上の近似とは、`a`{.Agda} の要素でちょうど定義される関数 `f`{.Agda} で、それが引数 `c`{.Agda} で記録する各値 `z`{.Agda} が、`f`{.Agda} 自身から計算される `c`{.Agda} での一歩であるものである。グラフは、集合が `b`{.Agda} 上のある近似から計算される `b`{.Agda} での一歩であることを述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module RecShape (Step : ∀ {n} → Fin n → Fin n → Fin n → Formula S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Domain₀`{.Agda}) The host-level domain condition on a graph `h`{.Agda}: whenever a pair of `c`{.Agda} and `z`{.Agda} belongs to `h`{.Agda}, the set `c`{.Agda} belongs to `B`{.Agda}.
<!--zh-->
**定义** (`Domain₀`{.Agda}) 图 `h`{.Agda} 在宿主一侧的定义域条件：只要 `c`{.Agda} 与 `z`{.Agda} 的对属于 `h`{.Agda}，集合 `c`{.Agda} 就属于 `B`{.Agda}。
<!--ja-->
**定義** (`Domain₀`{.Agda}) グラフ `h`{.Agda} についてのホスト側の定義域の条件。`c`{.Agda} と `z`{.Agda} の対が `h`{.Agda} に属するなら、集合 `c`{.Agda} は `B`{.Agda} に属する。
<!--/-->

```agda
  Domain₀ : S → V♯ → Type (ℓ-suc ℓ)
  Domain₀ h B = (c z : S) → pr (c .fst) (z .fst) ∈ᵗ h .fst → c .fst ∈ᵗ B
```

<!--en-->
**Definition** (`ApproxAt`{.Agda}) The formula `ApproxAt f a`{.Agda} says that the set at `f`{.Agda} is an approximation on the set at `a`{.Agda}. Its first conjunct is the domain condition `domAt f a`{.Agda}. Its second says that for all `c`{.Agda} and `z`{.Agda}, if the pair is an entry of `f`{.Agda}, then `Step z c f`{.Agda} holds.
<!--zh-->
**定义** (`ApproxAt`{.Agda}) 公式 `ApproxAt f a`{.Agda} 说 `f`{.Agda} 处的集合是 `a`{.Agda} 处集合上的逼近。它的第一个合取支是定义域条件 `domAt f a`{.Agda}。第二个合取支说：对所有 `c`{.Agda} 与 `z`{.Agda}，若这个对是 `f`{.Agda} 的一项，则 `Step z c f`{.Agda} 成立。
<!--ja-->
**定義** (`ApproxAt`{.Agda}) 論理式 `ApproxAt f a`{.Agda} は、`f`{.Agda} の集合が `a`{.Agda} の集合上の近似であることを述べる。第一の連言の項は定義域の条件 `domAt f a`{.Agda} である。第二の項は、すべての `c`{.Agda} と `z`{.Agda} について、その対が `f`{.Agda} の項目なら `Step z c f`{.Agda} が成り立つ、と述べる。
<!--/-->

```agda
  ApproxAt : ∀ {n} → Fin n → Fin n → Formula S n
  ApproxAt f a = domAt f a
               ∧̇ ∀̇ (∀̇ ( appAt (sh2 f) (suc zero) zero
                       ⇒̇ Step zero (suc zero) (sh2 f) ))
```

<!--en-->
**Definition** (`GraphAt`{.Agda}) The formula `GraphAt w b`{.Agda} says that some `f`{.Agda} is an approximation on `b`{.Agda} and `Step w b f`{.Agda} holds. The approximation is bound by the one existential, and the argument and the value stay free.
<!--zh-->
**定义** (`GraphAt`{.Agda}) 公式 `GraphAt w b`{.Agda} 说某个 `f`{.Agda} 是 `b`{.Agda} 上的逼近，并且 `Step w b f`{.Agda} 成立。逼近由这唯一的存在量词约束，参数与取值保持自由。
<!--ja-->
**定義** (`GraphAt`{.Agda}) 論理式 `GraphAt w b`{.Agda} は、ある `f`{.Agda} が `b`{.Agda} 上の近似であり、かつ `Step w b f`{.Agda} が成り立つことを述べる。近似は唯一の存在量化子で束縛され、引数と値は自由のままである。
<!--/-->

```agda
  GraphAt : ∀ {n} → Fin n → Fin n → Formula S n
  GraphAt w b = ∃̇ (ApproxAt zero (suc b) ∧̇ Step (suc w) (suc b) zero)
```

<!--en-->
The four readings of `ApproxAt`{.Agda} are proved for fixed positions `f`{.Agda} and `a`{.Agda} and an environment `γ`{.Agda}. They let a consumer use an approximation without unfolding the formula.
<!--zh-->
`ApproxAt`{.Agda} 的四个读法，对固定的位置 `f`{.Agda} 与 `a`{.Agda} 和环境 `γ`{.Agda} 证明。它们让使用者不必展开公式就能使用逼近。
<!--ja-->
`ApproxAt`{.Agda} の四つの読解は、固定された位置 `f`{.Agda} と `a`{.Agda} と環境 `γ`{.Agda} について証明する。これにより、使う側は論理式を展開せずに近似を使える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (f a : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`ApproxAt-dom`{.Agda}) If `ApproxAt f a`{.Agda} is satisfied, then every entry of the set at `f`{.Agda} has its first coordinate in the set at `a`{.Agda}. This is `domAt-out`{.Agda} on the first conjunct.
<!--zh-->
**引理** (`ApproxAt-dom`{.Agda}) 若 `ApproxAt f a`{.Agda} 得到满足，则 `f`{.Agda} 处集合的每一项，其第一坐标都在 `a`{.Agda} 处的集合中。这是 `domAt-out`{.Agda} 作用于第一个合取支。
<!--ja-->
**補題** (`ApproxAt-dom`{.Agda}) `ApproxAt f a`{.Agda} が充足されるなら、`f`{.Agda} の集合の各項目の第一座標は `a`{.Agda} の集合に属する。これは第一の連言の項への `domAt-out`{.Agda} である。
<!--/-->

```agda
    ApproxAt-dom : ⟨ γ ⊨ ApproxAt f a ⟩♯ → Domain₀ (lookup f γ) ((lookup a γ) .fst)
    ApproxAt-dom h = domAt-out f a γ (h .fst)
```

<!--en-->
**Lemma** (`ApproxAt-value`{.Agda}) Conversely, every member `c`{.Agda} of the set at `a`{.Agda} has, under the sheaf existential, a value recorded in `f`{.Agda}. This is `domAt-in`{.Agda}, and the value is not chosen.
<!--zh-->
**引理** (`ApproxAt-value`{.Agda}) 反过来，`a`{.Agda} 处集合的每个成员 `c`{.Agda}，在层化存在量化之下，在 `f`{.Agda} 中有一个被记录的值。这是 `domAt-in`{.Agda}，取值并未被选定。
<!--ja-->
**補題** (`ApproxAt-value`{.Agda}) 逆に、`a`{.Agda} の集合の各要素 `c`{.Agda} は、層化存在量化の下で、`f`{.Agda} に記録された値をもつ。これは `domAt-in`{.Agda} であり、値は選ばれない。
<!--/-->

```agda
    ApproxAt-value : ⟨ γ ⊨ ApproxAt f a ⟩♯ → (c : S)
                   → c .fst ∈ᵗ (lookup a γ) .fst
                   → ∥ (Σ[ z ∶ S ] pr (c .fst) (z .fst) ∈ᵗ (lookup f γ) .fst) ∥♯[ ℓ ]
    ApproxAt-value h = domAt-in f a γ (h .fst)
```

<!--en-->
**Lemma** (`ApproxAt-step`{.Agda}) If `ApproxAt f a`{.Agda} is satisfied and the pair of `c`{.Agda} and `z`{.Agda} belongs to the set at `f`{.Agda}, then the step holds at the environment `z ∷ c ∷ γ`{.Agda}. The second conjunct gives it after `appAt-adequate`{.Agda} converts the entry into a satisfaction of the application reader.
<!--zh-->
**引理** (`ApproxAt-step`{.Agda}) 若 `ApproxAt f a`{.Agda} 得到满足，且 `c`{.Agda} 与 `z`{.Agda} 的对属于 `f`{.Agda} 处的集合，则步在环境 `z ∷ c ∷ γ`{.Agda} 中成立。在 `appAt-adequate`{.Agda} 把表项转换为应用读式的满足之后，由第二个合取支给出。
<!--ja-->
**補題** (`ApproxAt-step`{.Agda}) `ApproxAt f a`{.Agda} が充足され、`c`{.Agda} と `z`{.Agda} の対が `f`{.Agda} の集合に属するなら、環境 `z ∷ c ∷ γ`{.Agda} で一歩が成り立つ。`appAt-adequate`{.Agda} が項目を適用の読解式の充足に変換した後、第二の連言の項がこれを与える。
<!--/-->

```agda
    ApproxAt-step : ⟨ γ ⊨ ApproxAt f a ⟩♯ → (c z : S)
                  → pr (c .fst) (z .fst) ∈ᵗ (lookup f γ) .fst
                  → ⟨ (z ∷ c ∷ γ) ⊨ Step zero (suc zero) (sh2 f) ⟩♯
    ApproxAt-step h c z p = h .snd c z
      (subst ⟨_⟩♯ (sym (appAt-adequate (sh2 f) (suc zero) zero (z ∷ c ∷ γ))) p)
```

<!--en-->
**Lemma** (`ApproxAt-in`{.Agda}) Conversely, the domain condition together with the step at every recorded entry gives `ApproxAt f a`{.Agda}.
<!--zh-->
**引理** (`ApproxAt-in`{.Agda}) 反过来，定义域条件加上每个被记录的表项处的步，给出 `ApproxAt f a`{.Agda}。
<!--ja-->
**補題** (`ApproxAt-in`{.Agda}) 逆に、定義域の条件と、記録された各項目での一歩から、`ApproxAt f a`{.Agda} が得られる。
<!--/-->

```agda
    ApproxAt-in : ⟨ γ ⊨ domAt f a ⟩♯
                → ((c z : S) → pr (c .fst) (z .fst) ∈ᵗ (lookup f γ) .fst
                   → ⟨ (z ∷ c ∷ γ) ⊨ Step zero (suc zero) (sh2 f) ⟩♯)
                → ⟨ γ ⊨ ApproxAt f a ⟩♯
```

<!--en-->
**Proof** The pair of the two conditions is the satisfaction. For the entries, the hypothesis is applied after `appAt-adequate`{.Agda} converts the satisfaction of the application reader back into membership.
<!--zh-->
**证明** 两个条件配成的对就是满足。对于表项，在 `appAt-adequate`{.Agda} 把应用读式的满足转换回成员关系之后，应用该假设。
<!--ja-->
**証明** 二つの条件の対が充足である。項目については、`appAt-adequate`{.Agda} が適用の読解式の充足を所属に戻した後、仮定を適用する。
<!--/-->

```agda
    ApproxAt-in hd hs = hd , λ c z p → hs c z
      (subst ⟨_⟩♯ (appAt-adequate (sh2 f) (suc zero) zero (z ∷ c ∷ γ)) p)
```

</div>
</details>

<!--en-->
The two readings of `GraphAt`{.Agda} are proved for fixed positions `w`{.Agda} and `b`{.Agda} and an environment `γ`{.Agda}. The host-level data is a record `GraphOf`{.Agda}, consisting of the approximation `f`{.Agda} and the satisfaction of its two conditions.
<!--zh-->
`GraphAt`{.Agda} 的两个读法，对固定的位置 `w`{.Agda} 与 `b`{.Agda} 和环境 `γ`{.Agda} 证明。宿主一侧的数据是记录 `GraphOf`{.Agda}，由逼近 `f`{.Agda} 及其两个条件的满足组成。
<!--ja-->
`GraphAt`{.Agda} の二つの読解は、固定された位置 `w`{.Agda} と `b`{.Agda} と環境 `γ`{.Agda} について証明する。ホスト側のデータは記録 `GraphOf`{.Agda} であり、近似 `f`{.Agda} とその二つの条件の充足からなる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (w b : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`GraphOf`{.Agda}) A record consists of a set `f`{.Agda} that satisfies `ApproxAt`{.Agda} on `b`{.Agda} and `Step`{.Agda} for the value at `w`{.Agda}, both in the environment extended by `f`{.Agda}.
<!--zh-->
**定义** (`GraphOf`{.Agda}) 一个记录由集合 `f`{.Agda} 组成，它在 `f`{.Agda} 扩张后的环境中，既满足 `b`{.Agda} 上的 `ApproxAt`{.Agda}，又对 `w`{.Agda} 处的值满足 `Step`{.Agda}。
<!--ja-->
**定義** (`GraphOf`{.Agda}) 記録は、集合 `f`{.Agda} からなり、`f`{.Agda} で拡張した環境で、`b`{.Agda} 上の `ApproxAt`{.Agda} と、`w`{.Agda} の値についての `Step`{.Agda} の両方を満たす。
<!--/-->

```agda
    GraphOf : Type (ℓ-suc ℓ)
    GraphOf = Σ[ f ∶ S ] ( ⟨ (f ∷ γ) ⊨ ApproxAt zero (suc b) ⟩♯
                         × ⟨ (f ∷ γ) ⊨ Step (suc w) (suc b) zero ⟩♯ )
```

<!--en-->
**Lemma** (`Graph-in`{.Agda}) An approximation `f`{.Agda} with the two conditions gives a satisfaction of `GraphAt w b`{.Agda}. The witness is introduced by `∣_∣♯`{.Agda}.
<!--zh-->
**引理** (`Graph-in`{.Agda}) 满足两个条件的逼近 `f`{.Agda} 给出 `GraphAt w b`{.Agda} 的满足。见证由 `∣_∣♯`{.Agda} 引入。
<!--ja-->
**補題** (`Graph-in`{.Agda}) 二つの条件を満たす近似 `f`{.Agda} は、`GraphAt w b`{.Agda} の充足を与える。証人は `∣_∣♯`{.Agda} で導入する。
<!--/-->

```agda
    Graph-in : (f : S) → ⟨ (f ∷ γ) ⊨ ApproxAt zero (suc b) ⟩♯
             → ⟨ (f ∷ γ) ⊨ Step (suc w) (suc b) zero ⟩♯ → ⟨ γ ⊨ GraphAt w b ⟩♯
    Graph-in f ha hs = ∣ f , (ha , hs) ∣♯
```

<!--en-->
**Lemma** (`Graph-out`{.Agda}) Conversely, a satisfaction of `GraphAt w b`{.Agda} is a sheaf existential of a record `GraphOf`{.Agda}. The satisfaction of the existential quantifier already has this type, so the proof is the identity.
<!--zh-->
**引理** (`Graph-out`{.Agda}) 反过来，`GraphAt w b`{.Agda} 的满足就是记录 `GraphOf`{.Agda} 的层化存在量化。存在量词的满足本来就具有这个类型，所以证明是恒等映射。
<!--ja-->
**補題** (`Graph-out`{.Agda}) 逆に、`GraphAt w b`{.Agda} の充足は、記録 `GraphOf`{.Agda} の層化存在量化である。存在量化子の充足はもともとこの型をもつので、証明は恒等である。
<!--/-->

```agda
    Graph-out : ⟨ γ ⊨ GraphAt w b ⟩♯ → ∥ GraphOf ∥♯[ ℓ ]
    Graph-out h = h
```

</div>
</details>

<!--en-->
**Definition** (`PairGraphAt`{.Agda}) The graph of the sequence is a set of pairs, so we also describe its entries. The formula `PairGraphAt e c`{.Agda} says that the set at `e`{.Agda} is the pair of the set at `c`{.Agda} with some `z`{.Agda} such that `GraphAt`{.Agda} holds for `z`{.Agda} and `c`{.Agda}. The pair is read by `prAtL`{.Agda}.
<!--zh-->
**定义** (`PairGraphAt`{.Agda}) 序列的图是由对组成的集合，所以我们也描述它的项。公式 `PairGraphAt e c`{.Agda} 说 `e`{.Agda} 处的集合是 `c`{.Agda} 处集合与某个 `z`{.Agda} 的对，其中 `GraphAt`{.Agda} 对 `z`{.Agda} 与 `c`{.Agda} 成立。对由 `prAtL`{.Agda} 读取。
<!--ja-->
**定義** (`PairGraphAt`{.Agda}) 列のグラフは対の集合なので、その項目も記述する。論理式 `PairGraphAt e c`{.Agda} は、`e`{.Agda} の集合が `c`{.Agda} の集合とある `z`{.Agda} の対であり、その `z`{.Agda} と `c`{.Agda} について `GraphAt`{.Agda} が成り立つことを述べる。対は `prAtL`{.Agda} で読まれる。
<!--/-->

```agda
  PairGraphAt : ∀ {n} → Fin n → Fin n → Formula S n
  PairGraphAt e c = ∃̇ (prAtL (suc e) (suc c) zero ∧̇ GraphAt zero (suc c))
```

<!--en-->
The readings of `PairGraphAt`{.Agda} are proved for a formula `φ`{.Agda} together with an equation `qφ`{.Agda} identifying it with `PairGraphAt e c`{.Agda}, and for positions `e`{.Agda}, `c`{.Agda} and an environment `γ`{.Agda}.
<!--zh-->
`PairGraphAt`{.Agda} 的读法，对公式 `φ`{.Agda} 连同把它等同于 `PairGraphAt e c`{.Agda} 的等式 `qφ`{.Agda}，以及位置 `e`{.Agda}、`c`{.Agda} 与环境 `γ`{.Agda} 证明。
<!--ja-->
`PairGraphAt`{.Agda} の読解は、論理式 `φ`{.Agda} とそれを `PairGraphAt e c`{.Agda} と同一視する等式 `qφ`{.Agda}、位置 `e`{.Agda}、`c`{.Agda}、環境 `γ`{.Agda} について証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (e c : Fin n) (γ : Vec S n)
           (φ : Formula S n) (qφ : φ ≡ PairGraphAt e c) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`PairOf`{.Agda}) The host-level data: a set `z`{.Agda} such that the set at `e`{.Agda} is the pair of the set at `c`{.Agda} with `z`{.Agda}, and `GraphAt`{.Agda} holds for `z`{.Agda} and `c`{.Agda} in the environment extended by `z`{.Agda}.
<!--zh-->
**定义** (`PairOf`{.Agda}) 宿主一侧的数据：集合 `z`{.Agda}，使 `e`{.Agda} 处的集合是 `c`{.Agda} 处集合与 `z`{.Agda} 的对，并且在 `z`{.Agda} 扩张后的环境中，`GraphAt`{.Agda} 对 `z`{.Agda} 与 `c`{.Agda} 成立。
<!--ja-->
**定義** (`PairOf`{.Agda}) ホスト側のデータ。`e`{.Agda} の集合が `c`{.Agda} の集合と `z`{.Agda} の対であるような集合 `z`{.Agda} で、`z`{.Agda} で拡張した環境で `z`{.Agda} と `c`{.Agda} について `GraphAt`{.Agda} が成り立つもの。
<!--/-->

```agda
    PairOf : Type (ℓ-suc ℓ)
    PairOf = Σ[ z ∶ S ] ( ((lookup e γ) .fst ≡ pr ((lookup c γ) .fst) (z .fst))
                        × ⟨ (z ∷ γ) ⊨ GraphAt zero (suc c) ⟩♯ )
```

<!--en-->
**Lemma** (`PairGraph-in`{.Agda}) A set `z`{.Agda} with the equation of the entry as a pair and the satisfaction of `GraphAt`{.Agda} gives a satisfaction of `φ`{.Agda}.
<!--zh-->
**引理** (`PairGraph-in`{.Agda}) 一个集合 `z`{.Agda}，连同表项是对的等式以及 `GraphAt`{.Agda} 的满足，给出 `φ`{.Agda} 的满足。
<!--ja-->
**補題** (`PairGraph-in`{.Agda}) 集合 `z`{.Agda} と、項目が対であるという等式、`GraphAt`{.Agda} の充足から、`φ`{.Agda} の充足が得られる。
<!--/-->

```agda
    PairGraph-in : (z : S) → (lookup e γ) .fst ≡ pr ((lookup c γ) .fst) (z .fst)
                 → ⟨ (z ∷ γ) ⊨ GraphAt zero (suc c) ⟩♯ → ⟨ γ ⊨ φ ⟩♯
```

<!--en-->
**Proof** The equation `qφ`{.Agda} replaces `φ`{.Agda} by `PairGraphAt e c`{.Agda}. The witness `z`{.Agda} is introduced by `∣_∣♯`{.Agda}, and the equation of the entry is converted into a satisfaction of `prAtL`{.Agda} by `prAtL-adequate`{.Agda}.
<!--zh-->
**证明** 等式 `qφ`{.Agda} 把 `φ`{.Agda} 换成 `PairGraphAt e c`{.Agda}。见证 `z`{.Agda} 由 `∣_∣♯`{.Agda} 引入，表项的等式由 `prAtL-adequate`{.Agda} 转换为 `prAtL`{.Agda} 的满足。
<!--ja-->
**証明** 等式 `qφ`{.Agda} が `φ`{.Agda} を `PairGraphAt e c`{.Agda} に置き換える。証人 `z`{.Agda} は `∣_∣♯`{.Agda} で導入し、項目の等式は `prAtL-adequate`{.Agda} により `prAtL`{.Agda} の充足に変換する。
<!--/-->

```agda
    PairGraph-in z q hg = subst (λ ψ → ⟨ γ ⊨ ψ ⟩♯) (sym qφ)
      ∣ z , (subst ⟨_⟩♯
        (sym (prAtL-adequate (suc e) (suc c) zero (z ∷ γ))) q , hg) ∣♯
```

<!--en-->
**Lemma** (`PairGraph-out`{.Agda}) Conversely, a satisfaction of `φ`{.Agda} gives a sheaf existential of a record `PairOf`{.Agda}.
<!--zh-->
**引理** (`PairGraph-out`{.Agda}) 反过来，`φ`{.Agda} 的满足给出记录 `PairOf`{.Agda} 的层化存在量化。
<!--ja-->
**補題** (`PairGraph-out`{.Agda}) 逆に、`φ`{.Agda} の充足は、記録 `PairOf`{.Agda} の層化存在量化を与える。
<!--/-->

```agda
    PairGraph-out : ⟨ γ ⊨ φ ⟩♯ → ∥ PairOf ∥♯[ ℓ ]
```

<!--en-->
**Proof** After `qφ`{.Agda} replaces `φ`{.Agda}, `map♯`{.Agda} transports the witness inside the sheaf existential, converting the satisfaction of `prAtL`{.Agda} back into the equation by `prAtL-adequate`{.Agda}.
<!--zh-->
**证明** 在 `qφ`{.Agda} 替换 `φ`{.Agda} 之后，`map♯`{.Agda} 在层化存在量化之内传递见证，并用 `prAtL-adequate`{.Agda} 把 `prAtL`{.Agda} 的满足转换回等式。
<!--ja-->
**証明** `qφ`{.Agda} が `φ`{.Agda} を置き換えた後、`map♯`{.Agda} が層化存在量化の内部で証人を運び、`prAtL-adequate`{.Agda} により `prAtL`{.Agda} の充足を等式へ戻す。
<!--/-->

```agda
    PairGraph-out h = map♯
      (λ { (z , (hq , hg)) →
        z , (subst ⟨_⟩♯ (prAtL-adequate (suc e) (suc c) zero (z ∷ γ)) hq , hg) })
      (subst (λ ψ → ⟨ γ ⊨ ψ ⟩♯) qφ h)
```

</div>
</details>

</div>
</details>

<!--en-->
## The graph of the hierarchy

Instantiating the shape at the step `StepAt`{.Agda} gives the formulas and readings for the constructible hierarchy. The graph and its two readings are exported with names that refer to the hierarchy, and the other definitions of the shape keep their names.
<!--zh-->
## [层级]{.term-ref #hierarchy}的图

在步 `StepAt`{.Agda} 处实例化这一形状，就得到可构造层级的公式与读法。图及其两个读法以指向[层级]{.term-ref #hierarchy}的名字导出，形状中的其他定义保留原名。
<!--ja-->
## 階層のグラフ

この形を一歩 `StepAt`{.Agda} で具体化すると、構成可能階層についての論理式と読解が得られる。グラフとその二つの読解は階層を指す名前で公開し、形の他の定義は名前をそのままにする。
<!--/-->

<!--en-->
**Construction** (`LsetGraphAt`{.Agda} `LsetGraph-in`{.Agda} `LsetGraph-out`{.Agda}) The shape opened at `StepAt`{.Agda}, with the graph and its readings renamed.

- `LsetGraphAt`{.Agda} The formula `GraphAt w b`{.Agda} at the step `StepAt`{.Agda}: the set at `w`{.Agda} is the step at `b`{.Agda} computed from some approximation on `b`{.Agda}.
- `LsetGraph-in`{.Agda} The reading `Graph-in`{.Agda}.
- `LsetGraph-out`{.Agda} The reading `Graph-out`{.Agda}.
<!--zh-->
**构造** (`LsetGraphAt`{.Agda} `LsetGraph-in`{.Agda} `LsetGraph-out`{.Agda}) 在 `StepAt`{.Agda} 处打开这一形状，并重命名图及其读法。

- `LsetGraphAt`{.Agda} `GraphAt w b`{.Agda} 在步 `StepAt`{.Agda} 处的取值：`w`{.Agda} 处的集合是由 `b`{.Agda} 上某个逼近算出的 `b`{.Agda} 处的步。
- `LsetGraph-in`{.Agda} 读法 `Graph-in`{.Agda}。
- `LsetGraph-out`{.Agda} 读法 `Graph-out`{.Agda}。
<!--ja-->
**構成** (`LsetGraphAt`{.Agda} `LsetGraph-in`{.Agda} `LsetGraph-out`{.Agda}) 形を `StepAt`{.Agda} で開き、グラフとその読解の名前を付け替える。

- `LsetGraphAt`{.Agda} 一歩 `StepAt`{.Agda} での `GraphAt w b`{.Agda}。`w`{.Agda} の集合は、`b`{.Agda} 上のある近似から計算される `b`{.Agda} での一歩である。
- `LsetGraph-in`{.Agda} 読解 `Graph-in`{.Agda}。
- `LsetGraph-out`{.Agda} 読解 `Graph-out`{.Agda}。
<!--/-->

```agda
open RecShape StepAt public renaming ( GraphAt to LsetGraphAt
                                     ; Graph-in to LsetGraph-in
                                     ; Graph-out to LsetGraph-out )
```

<!--en-->
## Recap

The formula `StepAt v b f`{.Agda} says that a set is the union of the definable power sets of the values that an approximation records at the members of `b`{.Agda}, with the side condition `PowOK`{.Agda} for the power sets, and `StepAt-out`{.Agda}, `StepAt-back`{.Agda} and `StepAt-in`{.Agda} read it. The shape of a recursion adds approximations (`ApproxAt`{.Agda}) and the graph (`GraphAt`{.Agda}), each with readings that avoid unfolding the formulas, and the graph is exported as `LsetGraphAt`{.Agda}. The next chapter takes the stages of the hierarchy, builds the table of the stages up to an ordinal, and shows that it satisfies this graph.
<!--zh-->
## 小结

公式 `StepAt v b f`{.Agda} 说一个集合是一个逼近在 `b`{.Agda} 的成员处所记录之值的可定义幂集之并，幂集带有边界条件 `PowOK`{.Agda}；`StepAt-out`{.Agda}、`StepAt-back`{.Agda} 与 `StepAt-in`{.Agda} 读取它。递归的形状又加上逼近 (`ApproxAt`{.Agda}) 和图 (`GraphAt`{.Agda})，每个都有无需展开公式的读法，图以 `LsetGraphAt`{.Agda} 之名导出。下一章取[层级]{.term-ref #hierarchy}的各[层]{.term-ref #stage}，构造直到某个序数为止的各[层]{.term-ref #stage}之表，并证明它满足这张图。
<!--ja-->
## まとめ

論理式 `StepAt v b f`{.Agda} は、集合が、近似が `b`{.Agda} の要素で記録する値の定義可能な冪集合の和集合であることを述べる。冪集合には副条件 `PowOK`{.Agda} が付き、`StepAt-out`{.Agda}、`StepAt-back`{.Agda}、`StepAt-in`{.Agda} がそれを読む。再帰の形は、近似 (`ApproxAt`{.Agda}) とグラフ (`GraphAt`{.Agda}) を加え、それぞれに論理式を展開しない読解を備える。グラフは `LsetGraphAt`{.Agda} として公開される。次章は階層の各段階をとり、ある順序数までの各段階の表を構成して、それがこのグラフを満たすことを示す。
<!--/-->
