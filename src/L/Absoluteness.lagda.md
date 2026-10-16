```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# From ambient formulas to formulas over L
<!--zh-->
# 外围公式到 L 上公式
<!--ja-->
# 周囲の論理式から L 上の論理式へ
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter turns a formula about the cumulative hierarchy whose constants are all constructible into a formula over the constructible universe. For bounded formulas, `transferFo`{.Agda} shows that the two readings have the same truth value, using the relabelling of constants and the absoluteness of bounded formulas for a transitive class. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章把一个关于累积层级、且常元全为可构造集合的公式，转化为可构造宇宙上的公式。对有界公式，`transferFo`{.Agda} 表明两种读法取相同的真值；证明用到常元改名，以及有界公式对传递类的绝对性。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は、累積階層についての論理式で、定数がすべて構成可能なものを、構成可能宇宙上の論理式に移す。有界な論理式について、`transferFo`{.Agda} は二通りの読み方が同じ真理値をとることを示す。証明には定数の改名と、推移的クラスに対する有界な論理式の絶対性を用いる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Absoluteness {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import FOL.ZFStructure using ( ZFStructure; sheafTruth )
open import FOL.Syntax using ( Formula )
open import FOL.LevyHierarchy using ( Δ₀ )
open import FOL.Manipulation.ConstantBounding using ( BoundedFo; module Relabel )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; isL; _⊨̃_; abs₀ )
```

<!--en-->
## Two readings of a formula

A formula over the constant domain `V♯`{.Agda} can be read in two structures. In the cumulative hierarchy `𝒮̃ᵥ`{.Agda}, a constant denotes itself. In the constructible universe `𝒮̃ʟ`{.Agda}, a constant must be an element of the carrier, that is, a set together with a certificate that it is constructible. We write `S`{.Agda} for this carrier.
<!--zh-->
## 公式的两种读法

定义在常元域 `V♯`{.Agda} 上的公式可以在两个结构中读出。在累积层级 `𝒮̃ᵥ`{.Agda} 中，常元指它自身。在可构造宇宙 `𝒮̃ʟ`{.Agda} 中，常元必须是载体的元素，即一个集合连同它是可构造的证书。我们把这个载体记作 `S`{.Agda}。
<!--ja-->
## 論理式の二通りの読み方

定数域 `V♯`{.Agda} 上の論理式は、二つの構造で読むことができる。累積階層 `𝒮̃ᵥ`{.Agda} では、定数はそれ自身を指す。構成可能宇宙 `𝒮̃ʟ`{.Agda} では、定数は台の要素、すなわち集合とそれが構成可能である証明書との対でなければならない。この台を `S`{.Agda} と書く。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S )
```

<!--en-->
The ambient reading takes `V♯`{.Agda} as the constant domain and the identity as the constant interpretation. Truth values are null propositions, so satisfaction is computed with the truth-value object `sheafTruth V♯`{.Agda}. The module `SemV`{.Agda} collects this semantics, and `_⊨v_`{.Agda} is its satisfaction relation.
<!--zh-->
外围读法以 `V♯`{.Agda} 为常元域，以恒等函数为常元解释。真值是零化命题，所以满足关系借助真值对象 `sheafTruth V♯`{.Agda} 计算。模块 `SemV`{.Agda} 收集这套语义，`_⊨v_`{.Agda} 是它的满足关系。
<!--ja-->
外側の読み方は、`V♯`{.Agda} を定数域とし、恒等関数を定数解釈とする。真理値は零化命題なので、充足関係は真理値対象 `sheafTruth V♯`{.Agda} を使って計算される。モジュール `SemV`{.Agda} がこの意味論をまとめ、`_⊨v_`{.Agda} がその充足関係である。
<!--/-->

```agda
module SemV = FOL.Semantics 𝒮̃ᵥ (sheafTruth V♯)
open SemV.At V♯ id using () renaming ( _⊨_ to _⊨v_ )
```

<!--en-->
The reading in `L` is the satisfaction relation `_⊨̃_`{.Agda} of the restricted structure, with the elements of `S`{.Agda} as constants. It comes from the absoluteness machinery at the structure `𝒮̃ᵥ`{.Agda} and the class `isL`{.Agda}, applied once in `L.Constructible`{.Agda} and shared by all later chapters. That chapter also provides `abs₀`{.Agda}, the absoluteness of Δ₀ formulas: an inner satisfaction equals the outer one, taken at the first projections of the environment.
<!--zh-->
`L` 中的读法是限制结构中的满足关系 `_⊨̃_`{.Agda}，其常元取自 `S`{.Agda} 的元素。它来自绝对性的一般设施在结构 `𝒮̃ᵥ`{.Agda} 与类 `isL`{.Agda} 上的实例，这个实例在 `L.Constructible`{.Agda} 中只应用一次，并为后续各章共用。那一章还提供 `abs₀`{.Agda}，即 Δ₀ 公式的绝对性：内层满足等于外层满足，后者在环境的第一投影处取值。
<!--ja-->
`L` での読み方は、`S`{.Agda} の要素を定数とする制限構造での充足関係 `_⊨̃_`{.Agda} である。これは絶対性の一般的な仕組みを構造 `𝒮̃ᵥ`{.Agda} とクラス `isL`{.Agda} で実例化したものであり、`L.Constructible`{.Agda} で一度だけ適用され、後の章が共有する。その章は `abs₀`{.Agda}、すなわち Δ₀ 論理式の絶対性も与える。内側の充足は、環境の第一射影で取った外側の充足に等しい。
<!--/-->

<!--en-->
## Relabelling the constants

A formula over `V♯`{.Agda} may mention any set, but an inner formula may mention only elements of `S`{.Agda}. The two agree on a formula exactly when each constant it uses comes with a certificate of constructibility. The predicate that supplies such a certificate is the underlying type of `isL c`{.Agda}.
<!--zh-->
## 常元改名

`V♯`{.Agda} 上的公式可以提及任何集合，而内层公式只能提及 `S`{.Agda} 的元素。当且仅当它用到的每个常元都带有可构造性的证书时，二者才对应。提供这种证书的谓词，就是 `isL c`{.Agda} 的底层类型。
<!--ja-->
## 定数の改名

`V♯`{.Agda} 上の論理式はどんな集合にも言及できるが、内側の論理式が言及できるのは `S`{.Agda} の要素だけである。両者が対応するのは、論理式が用いる各定数が構成可能性の証明書を伴っているときに限る。その証明書を与える述語は、`isL c`{.Agda} の基礎型である。
<!--/-->

```agda
InL : V♯ → Type (ℓ-suc ℓ)
InL c = ⟨ isL c ⟩
```

<!--en-->
The relabelling construction of `FOL.Manipulation.ConstantBounding`{.Agda} replaces constants along a partial map. Its data are the projection `id`{.Agda} of the source domain `V♯`{.Agda} and the projection `λ p → p .fst`{.Agda} of the target domain `S`{.Agda} into the common world `V♯`{.Agda}, the bounding predicate `InL`{.Agda}, the map `λ c p → c , p`{.Agda} that turns a constant and its certificate into an element of `S`{.Agda}, and the proof `λ c p → refl`{.Agda} that this map does not change the denoted set. The result is `relabelFo`{.Agda}, which relabels a formula that is bounded by `InL`{.Agda} occurrence by occurrence, and `Δ₀-relabelFo`{.Agda}, which shows that the relabelled formula is again Δ₀.
<!--zh-->
`FOL.Manipulation.ConstantBounding`{.Agda} 中的改名构造沿一个部分映射替换常元。它的数据是：源域 `V♯`{.Agda} 到公共世界 `V♯`{.Agda} 的投影 `id`{.Agda}，目标域 `S`{.Agda} 到 `V♯`{.Agda} 的投影 `λ p → p .fst`{.Agda}，界定谓词 `InL`{.Agda}，把常元及其证书变成 `S`{.Agda} 的元素的映射 `λ c p → c , p`{.Agda}，以及说明这个映射不改变所指集合的证明 `λ c p → refl`{.Agda}。结果是 `relabelFo`{.Agda}，它对受 `InL`{.Agda} 约束的公式逐个出现地改名；还有 `Δ₀-relabelFo`{.Agda}，它说明改名后的公式仍是 Δ₀。
<!--ja-->
`FOL.Manipulation.ConstantBounding`{.Agda} の改名の構成は、部分写像に沿って定数を置き換える。そのデータは、定義域 `V♯`{.Agda} から共通の世界 `V♯`{.Agda} への射影 `id`{.Agda}、目標域 `S`{.Agda} から `V♯`{.Agda} への射影 `λ p → p .fst`{.Agda}、有界性を課す述語 `InL`{.Agda}、定数とその証明書を `S`{.Agda} の要素にする写像 `λ c p → c , p`{.Agda}、そしてこの写像が指す集合を変えないことの証明 `λ c p → refl`{.Agda} である。結果は、`InL`{.Agda} で有界な論理式を出現ごとに改名する `relabelFo`{.Agda} と、改名後の論理式がふたたび Δ₀ であることを示す `Δ₀-relabelFo`{.Agda} である。
<!--/-->

```agda
module ToL = Relabel {K = V♯} {K' = S} {W = V♯}
  id (λ p → p .fst) InL (λ c p → c , p) (λ c p → refl)
open ToL public using ( relabelFo; Δ₀-relabelFo )
```

<!--en-->
## The transfer theorem

Let `φ`{.Agda} be a formula over `V♯`{.Agda} with `n`{.Agda} free variables, let `h`{.Agda} certify that all its constants are constructible, and let it be Δ₀. For an environment `γ`{.Agda} of elements of `S`{.Agda}, the theorem states that the relabelled formula `relabelFo φ h`{.Agda} is satisfied in `L` exactly as `φ`{.Agda} is satisfied in the hierarchy, with the environment read through first projections. The statement is a path of truth values in [Ω♯⁺](Base.DoubleNegationSheaf.html#Ω♯⁺){.Agda} at level `ℓ`{.Agda}, not merely a logical equivalence.
<!--zh-->
## 转移定理

设 `φ`{.Agda} 是 `V♯`{.Agda} 上带 `n`{.Agda} 个自由变元的公式，`h`{.Agda} 证明它的所有常元都是可构造的，并设它是 Δ₀ 的。对 `S`{.Agda} 中元素组成的环境 `γ`{.Agda}，定理断言：改名后的公式 `relabelFo φ h`{.Agda} 在 `L` 中的满足情况，与 `φ`{.Agda} 在[层级]{.term-ref #hierarchy}中的满足情况相同，其中环境经第一投影读出。这个陈述是等级 `ℓ`{.Agda} 上的 [Ω♯⁺](Base.DoubleNegationSheaf.html#Ω♯⁺){.Agda} 中真值之间的路径，而不仅是逻辑等价。
<!--ja-->
## 転送定理

`φ`{.Agda} を `V♯`{.Agda} 上の自由変数 `n`{.Agda} 個の論理式とし、`h`{.Agda} をその定数がすべて構成可能であることの証明書、さらにそれは Δ₀ であるとする。`S`{.Agda} の要素からなる環境 `γ`{.Agda} に対して、定理は次を主張する。改名後の論理式 `relabelFo φ h`{.Agda} の `L` での充足は、`φ`{.Agda} の階層での充足と同じであり、環境は第一射影を通して読まれる。この主張はレベル `ℓ`{.Agda} の [Ω♯⁺](Base.DoubleNegationSheaf.html#Ω♯⁺){.Agda} の真理値の間のパスであり、単なる論理的同値ではない。
<!--/-->

<!--en-->
**Theorem** (`transferFo`{.Agda}) The two readings of a bounded Δ₀ formula have the same truth value.
<!--zh-->
**定理** (`transferFo`{.Agda}) 带界的 Δ₀ 公式的两种读法具有相同的真值。
<!--ja-->
**定理** (`transferFo`{.Agda}) 有界な Δ₀ 論理式の二通りの読み方は同じ真理値をとる。
<!--/-->

```agda
transferFo : ∀ {n} (φ : Formula V♯ n) (h : BoundedFo InL φ) → Δ₀ φ
           → (γ : Vec S n) → (γ ⊨̃ relabelFo φ h) ≡ ((map (λ p → p .fst) γ) ⊨v φ)
```

<!--en-->
**Proof** The proof chains four paths. First, `abs₀`{.Agda} applied to the Δ₀ witness `Δ₀-relabelFo h dφ`{.Agda} equates the inner satisfaction of the relabelled formula with its outer satisfaction, where constants are read by first projection. Second, reading constants by first projection is the same as renaming them by `λ p → p .fst`{.Agda} and then reading them as themselves, which is the lemma `⊨-map`{.Agda} used backwards. Third, `ToL.relabelFo-correct`{.Agda} identifies the formula `relabelFo φ h`{.Agda}, with its constants renamed by first projection, with `φ`{.Agda} renamed by `id`{.Agda}. Fourth, `⊨-map`{.Agda} for `id`{.Agda} removes this last renaming. The proof needs no induction of its own; the inductions are in the results it composes.
<!--zh-->
**证明** 证明把四条路径接起来。第一，对 Δ₀ 见证 `Δ₀-relabelFo h dφ`{.Agda} 应用 `abs₀`{.Agda}，使改名后公式的内层满足等于它的外层满足，后者以第一投影读出常元。第二，以第一投影读出常元，等于先用 `λ p → p .fst`{.Agda} 把常元改名、再把它们读成自身，这是倒着使用的引理 `⊨-map`{.Agda}。第三，`ToL.relabelFo-correct`{.Agda} 把常元经第一投影改名后的 `relabelFo φ h`{.Agda} 与经 `id`{.Agda} 改名后的 `φ`{.Agda} 等同起来。第四，对 `id`{.Agda} 使用 `⊨-map`{.Agda}，去掉最后这次改名。证明自身不需要归纳；归纳都在它所复合的结果之中。
<!--ja-->
**証明** 証明は四つのパスをつなぐ。第一に、Δ₀ の証拠 `Δ₀-relabelFo h dφ`{.Agda} に `abs₀`{.Agda} を適用すると、改名後の論理式の内側の充足が、定数を第一射影で読んだ外側の充足に等しくなる。第二に、定数を第一射影で読むことは、まず `λ p → p .fst`{.Agda} で改名してからそれ自身として読むことと同じであり、これは補題 `⊨-map`{.Agda} を逆向きに使うことである。第三に、`ToL.relabelFo-correct`{.Agda} が、定数を第一射影で改名した `relabelFo φ h`{.Agda} と、`id`{.Agda} で改名した `φ`{.Agda} を等しいとする。第四に、`id`{.Agda} についての `⊨-map`{.Agda} が最後の改名を取り除く。証明自体に帰納法は要らない。帰納法は、合成される結果の中にある。
<!--/-->

```agda
transferFo φ h dφ γ =
    abs₀ (Δ₀-relabelFo h dφ) γ
  ∙ sym (⊨-map 𝒮̃ᵥ (sheafTruth _) (λ p → p .fst) id (relabelFo φ h) (map (λ p → p .fst) γ))
  ∙ cong (λ ψ → (map (λ p → p .fst) γ) ⊨v ψ) (ToL.relabelFo-correct φ h)
  ∙ ⊨-map 𝒮̃ᵥ (sheafTruth _) id id φ (map (λ p → p .fst) γ)
```
