```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Coded injections
<!--zh-->
# 编码单射
<!--ja-->
# 符号化された単射
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter writes `injAt`{.Agda}, a formula saying that a graph is injective, and reads such a graph back as a function. From a single-valued graph with exact domain, `Extract`{.Agda} takes the unique value by definite description and obtains a function into the model, and `Small`{.Agda} transfers an injective graph to an injection between the small member types of its domain and range (`small-inj`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章写出 `injAt`{.Agda}，这条公式说一张图是单射，并把这样的图读回为函数。对单值且定义域恰当的图，`Extract`{.Agda} 通过限定摹状词取出唯一的值，得到进入模型的函数，而 `Small`{.Agda} 把单射图转移为其定义域与值域的小成员类型之间的单射 (`small-inj`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は、グラフが単射であることを述べる論理式 `injAt`{.Agda} を書き下し、そのようなグラフを関数として読み戻す。一価で定義域が正確なグラフから、`Extract`{.Agda} は確定記述によって唯一の値を取り出してモデルへの関数を得、`Small`{.Agda} は単射なグラフを、その定義域と値域の小さな要素の型の間の単射へ移す (`small-inj`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Coding.Injection {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; extract )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _≐_; _⇒̇_; ∀̇_ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; isL; isL-trans; isSheafL; _⊨̃_ )
open import L.Coding.Model {ℓ} Ω♯r
  using ( appAt; appAt-adequate; svAt; svAt-out; domAt; domAt-in )
```

<!--en-->
## Injectivity in the object language

A graph that a formula can quantify over and a function between the member types of two sets are two representations of an injection, and this chapter relates them in three steps. First, injectivity gets a formula of the object language. Second, a single-valued graph with exact domain is read as a function into the model. Third, that function is restricted to the canonical presentations of its domain and range, which are types at level `ℓ`{.Agda}.

An element of the constructible universe is a set of `V♯`{.Agda} together with a certificate that it is constructible, so an assertion about a graph in the model is a statement about the first projections of its entries. Opening the structure `𝒮̃ʟ`{.Agda} makes the carrier `S`{.Agda} available, and `x ∈ᵗ y`{.Agda} is the underlying type of membership in the hierarchy. Satisfaction `γ ⊨̃ φ`{.Agda} is the truth value of the formula `φ`{.Agda} at an environment `γ`{.Agda} of elements of `S`{.Agda}. It comes from the absoluteness machinery instantiated at the hierarchy `𝒮̃ᵥ`{.Agda}, the class `isL`{.Agda} and its transitivity `isL-trans`{.Agda}, an instance that `L.Constructible`{.Agda} applies once and shares with every later chapter.
<!--zh-->
## 对象语言中的单射性

公式可以对之量化的图，与两个集合的元素类型之间的函数，是单射的两种表示，本章分三步把它们联系起来。第一步，为单射性写出对象语言的公式。第二步，把单值且定义域恰当的图读成进入模型的函数。第三步，把这个函数限制到其定义域与值域的典范呈现上，它们是等级 `ℓ`{.Agda} 的类型。

可构造宇宙的元素是 `V♯`{.Agda} 的一个集合连同它可构造的证书，所以关于模型中图的断言，是关于其各项的第一投影的陈述。打开结构 `𝒮̃ʟ`{.Agda} 就得到载体 `S`{.Agda}，`x ∈ᵗ y`{.Agda} 是[层级]{.term-ref #hierarchy}成员关系的底层类型。满足关系 `γ ⊨̃ φ`{.Agda} 是公式 `φ`{.Agda} 在 `S`{.Agda} 的元素所成环境 `γ`{.Agda} 中的真值，它来自绝对性的一般设施，实例化在[层级]{.term-ref #hierarchy} `𝒮̃ᵥ`{.Agda}、类 `isL`{.Agda} 及其传递性 `isL-trans`{.Agda} 上；这个实例由 `L.Constructible`{.Agda} 只应用一次，并为后续各章共用。
<!--ja-->
## 対象言語における単射性

論理式が量化できるグラフと、二つの集合の要素の型の間の関数は、単射の二つの表現であり、本章は三段階でそれらを結びつける。第一に、単射性に対象言語の論理式を与える。第二に、一価で定義域が正確なグラフを、モデルへの関数として読む。第三に、その関数を定義域と値域の正準な提示へ制限する。それらはレベル `ℓ`{.Agda} の型である。

構成可能宇宙の要素は `V♯`{.Agda} の集合と、それが構成可能であることの証明書の対であるから、モデルの中のグラフについての主張は、その項目の第一射影についての陳述になる。構造 `𝒮̃ʟ`{.Agda} を開くと台 `S`{.Agda} が使え、`x ∈ᵗ y`{.Agda} は階層の帰属関係の基礎型である。充足 `γ ⊨̃ φ`{.Agda} は、`S`{.Agda} の要素からなる環境 `γ`{.Agda} での論理式 `φ`{.Agda} の真理値であり、絶対性の一般的な仕組みを階層 `𝒮̃ᵥ`{.Agda}、クラス `isL`{.Agda}、およびその推移性 `isL-trans`{.Agda} で具体化したものから来る。この実例は `L.Constructible`{.Agda} が一度だけ適用し、後の章が共有する。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
A single-valued graph fixes an input and compares outputs: two pairs with the same first component have the same second component. Injectivity is the mirror image. It fixes an output and compares inputs: if the pair of `x`{.Agda} and `y`{.Agda} and the pair of `x'`{.Agda} and `y`{.Agda} both belong to the graph, then `x`{.Agda} and `x'`{.Agda} are equal. Stating this in the object language lets a cardinal argument quantify over injective graphs inside the model.

**Definition** (`injAt`{.Agda}) The formula `injAt f`{.Agda} states that the graph at position `f`{.Agda} is injective. It has three unbounded universal quantifiers, so in the innermost environment `x'`{.Agda} is at position zero, `x`{.Agda} at position one and `y`{.Agda} at position two, and the position of the graph is shifted by three. The two premises are applications `appAt`{.Agda} of that graph, and the conclusion equates `x`{.Agda} and `x'`{.Agda}.
<!--zh-->
单值的图固定一个输入而比较输出：第一分量相同的两个对，其第二分量也相同。单射性是它的镜像：固定一个输出而比较输入，即若 `x`{.Agda} 与 `y`{.Agda} 的对、`x'`{.Agda} 与 `y`{.Agda} 的对都属于该图，则 `x`{.Agda} 与 `x'`{.Agda} 相等。把这一条写成对象语言的公式，基数论证就能在模型内部对单射的图量化。

**定义** (`injAt`{.Agda}) 公式 `injAt f`{.Agda} 说 `f`{.Agda} 处的图是单射。它有三个无界全称量词，所以在最内层的环境中，`x'`{.Agda} 在位置零，`x`{.Agda} 在位置一，`y`{.Agda} 在位置二，图的位置移了三格。两个前提是对该图的作用 `appAt`{.Agda}，结论说 `x`{.Agda} 与 `x'`{.Agda} 相等。
<!--ja-->
一価なグラフは入力を固定して出力を比べる。第一成分が同じ二つの対は、第二成分も同じである。単射性はその鏡像であり、出力を固定して入力を比べる。すなわち、`x`{.Agda} と `y`{.Agda} の対と `x'`{.Agda} と `y`{.Agda} の対がともにグラフに属するなら、`x`{.Agda} と `x'`{.Agda} は等しい。これを対象言語の論理式として述べることで、基数の議論はモデルの内部で単射なグラフに量化できる。

**定義** (`injAt`{.Agda}) 論理式 `injAt f`{.Agda} は、位置 `f`{.Agda} のグラフが単射であることを述べる。三つの非有界の全称量化子をもつので、最も内側の環境では `x'`{.Agda} は位置零、`x`{.Agda} は位置一、`y`{.Agda} は位置二にあり、グラフの位置は三つずれる。二つの前提はそのグラフの適用 `appAt`{.Agda} であり、結論は `x`{.Agda} と `x'`{.Agda} が等しいことである。
<!--/-->

```agda
injAt : ∀ {n} → Fin n → Formula S n
injAt f = ∀̇ (∀̇ (∀̇ (
      appAt (suc (suc (suc f))) (suc zero) (suc (suc zero))
  ⇒̇ (appAt (suc (suc (suc f))) zero (suc (suc zero))
  ⇒̇ (var (suc zero) ≐ var zero)))))
```

<!--en-->
For the readback, fix a position `f`{.Agda} and an environment `γ`{.Agda} of elements of `S`{.Agda}. The two directions below compare satisfaction of `injAt f`{.Agda} at `γ`{.Agda} with a statement about underlying sets. The adequacy of the application formula is the pivot of both.
<!--zh-->
为了把公式读回外围，固定位置 `f`{.Agda} 和 `S`{.Agda} 的元素所成环境 `γ`{.Agda}。下面的两个方向，把 `injAt f`{.Agda} 在 `γ`{.Agda} 处的满足关系与一个关于[底层]{.gloss}集合的陈述相比较，二者都以作用公式的充分性为支点。
<!--ja-->
公式を外側へ読み戻すために、位置 `f`{.Agda} と `S`{.Agda} の要素からなる環境 `γ`{.Agda} を固定する。以下の二つの向きは、`γ`{.Agda} における `injAt f`{.Agda} の充足を、基礎となる集合についての陳述と比べるもので、どちらも適用の論理式の妥当性を支点とする。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (f : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Holds₀`{.Agda}) The proposition `Holds₀ x y`{.Agda} says that the Kuratowski pair of the projections of `x`{.Agda} and `y`{.Agda} belongs to the underlying set of the graph at `f`{.Agda}, the entry that position `f`{.Agda} selects from `γ`{.Agda}. This is the shape that one application of `appAt-adequate`{.Agda} produces.
<!--zh-->
**定义** (`Holds₀`{.Agda}) 命题 `Holds₀ x y`{.Agda} 说 `x`{.Agda}、`y`{.Agda} 的投影所成的 Kuratowski 有序对属于 `f`{.Agda} 处的图的[底层]{.gloss}集合，这个图就是位置 `f`{.Agda} 从 `γ`{.Agda} 中选出的项。这正是一次 `appAt-adequate`{.Agda} 所产生的形状。
<!--ja-->
**定義** (`Holds₀`{.Agda}) 命題 `Holds₀ x y`{.Agda} は、`x`{.Agda} と `y`{.Agda} の射影の Kuratowski 順序対が、位置 `f`{.Agda} が `γ`{.Agda} から選ぶ項目である `f`{.Agda} のグラフの基礎となる集合に属することを述べる。これは `appAt-adequate`{.Agda} を一度適用して得られる形そのものである。
<!--/-->

```agda
  private
    Holds₀ : S → S → Type (ℓ-suc ℓ)
    Holds₀ x y = pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst
```

<!--en-->
**Lemma** (`at₁`{.Agda}) In the environment extended by `y`{.Agda}, `x`{.Agda} and `x'`{.Agda}, the first premise is satisfied exactly when the pair of `x`{.Agda} and `y`{.Agda} belongs to the graph. It is `appAt-adequate`{.Agda} at the shifted positions, an equality of truth values.
<!--zh-->
**引理** (`at₁`{.Agda}) 在被 `y`{.Agda}、`x`{.Agda}、`x'`{.Agda} 扩张后的环境中，第一个前提被满足，当且仅当 `x`{.Agda} 与 `y`{.Agda} 的对属于该图。这是 `appAt-adequate`{.Agda} 在位移后的位置处的实例，是真值之间的等式。
<!--ja-->
**補題** (`at₁`{.Agda}) `y`{.Agda}、`x`{.Agda}、`x'`{.Agda} で拡張された環境で、第一の前提が充足されるのは、`x`{.Agda} と `y`{.Agda} の対がグラフに属するときに限る。これはずらされた位置での `appAt-adequate`{.Agda} であり、真理値の間の等式である。
<!--/-->

```agda
    at₁ : (y x x' : S)
        → ((x' ∷ x ∷ y ∷ γ) ⊨̃ appAt (suc (suc (suc f))) (suc zero) (suc (suc zero)))
        ≡ (pr (x .fst) (y .fst) ∈ (lookup f γ) .fst)
    at₁ y x x' = appAt-adequate (suc (suc (suc f))) (suc zero) (suc (suc zero)) (x' ∷ x ∷ y ∷ γ)
```

<!--en-->
**Lemma** (`at₂`{.Agda}) The second premise is the same statement for the pair of `x'`{.Agda} and `y`{.Agda}. The two equalities differ only in which first component enters the pair, and this is the asymmetry that injectivity exploits.
<!--zh-->
**引理** (`at₂`{.Agda}) 第二个前提对 `x'`{.Agda} 与 `y`{.Agda} 的对给出同样的陈述。两个等式只在进入对的第一分量上不同，单射性利用的正是这种不对称。
<!--ja-->
**補題** (`at₂`{.Agda}) 第二の前提は、`x'`{.Agda} と `y`{.Agda} の対について同じ主張である。二つの等式は対に入る第一成分だけが異なり、単射性が利用するのはこの非対称性である。
<!--/-->

```agda
    at₂ : (y x x' : S)
        → ((x' ∷ x ∷ y ∷ γ) ⊨̃ appAt (suc (suc (suc f))) zero (suc (suc zero)))
        ≡ (pr (x' .fst) (y .fst) ∈ (lookup f γ) .fst)
    at₂ y x x' = appAt-adequate (suc (suc (suc f))) zero (suc (suc zero)) (x' ∷ x ∷ y ∷ γ)
```

<!--en-->
**Lemma** (`injAt-out`{.Agda}) If `injAt f`{.Agda} is satisfied and the pairs of `x`{.Agda} with `y`{.Agda} and of `x'`{.Agda} with `y`{.Agda} both belong to the graph, then the underlying sets of `x`{.Agda} and `x'`{.Agda} are equal.
<!--zh-->
**引理** (`injAt-out`{.Agda}) 若 `injAt f`{.Agda} 被满足，且 `x`{.Agda} 与 `y`{.Agda} 的对、`x'`{.Agda} 与 `y`{.Agda} 的对都属于该图，则 `x`{.Agda} 与 `x'`{.Agda} 的[底层]{.gloss}集合相等。
<!--ja-->
**補題** (`injAt-out`{.Agda}) `injAt f`{.Agda} が充足され、`x`{.Agda} と `y`{.Agda} の対、`x'`{.Agda} と `y`{.Agda} の対がともにグラフに属するなら、`x`{.Agda} と `x'`{.Agda} の基礎となる集合は等しい。
<!--/-->

```agda
  injAt-out : ⟨ γ ⊨̃ injAt f ⟩♯
            → (y x x' : S) → Holds₀ x y → Holds₀ x' y → x .fst ≡ x' .fst
```

<!--en-->
**Proof** Satisfaction of the three quantifiers is a function, which we apply at `y`{.Agda}, `x`{.Agda} and `x'`{.Agda}. The two memberships are first transported backwards along `at₁`{.Agda} and `at₂`{.Agda} into satisfactions of the two premises. The conclusion is an equation of underlying sets, not of elements of the model.
<!--zh-->
**证明** 三个量词的满足关系是一个函数，我们把它作用于 `y`{.Agda}、`x`{.Agda}、`x'`{.Agda}。两个成员关系先沿 `at₁`{.Agda} 与 `at₂`{.Agda} 反向传输，变成两个前提的满足关系。结论是[底层]{.gloss}集合的等式，而不是模型元素的等式。
<!--ja-->
**証明** 三つの量化子の充足は関数であり、これを `y`{.Agda}、`x`{.Agda}、`x'`{.Agda} に適用する。二つの帰属関係は、まず `at₁`{.Agda} と `at₂`{.Agda} に沿って逆向きに輸送され、二つの前提の充足になる。結論は基礎となる集合の等式であり、モデルの要素の等式ではない。
<!--/-->

```agda
  injAt-out h y x x' p q = h y x x'
    (subst ⟨_⟩♯ (sym (at₁ y x x')) p) (subst ⟨_⟩♯ (sym (at₂ y x x')) q)
```

<!--en-->
**Lemma** (`injAt-in`{.Agda}) Conversely, a function that sends any two memberships with the same output to the equality of the underlying sets of the inputs gives the satisfaction of `injAt f`{.Agda}. Together the two directions say that the formula is adequate for injectivity, neither stronger nor weaker.
<!--zh-->
**引理** (`injAt-in`{.Agda}) 反过来，把任何两个输出相同的成员关系送到输入的[底层]{.gloss}集合之等式的函数，给出 `injAt f`{.Agda} 的满足关系。两个方向合起来说明，这条公式对单射性是充分的，既不更强，也不更弱。
<!--ja-->
**補題** (`injAt-in`{.Agda}) 逆に、出力が同じ二つの帰属関係を、入力の基礎となる集合の等式に送る関数は、`injAt f`{.Agda} の充足を与える。二つの向きを合わせると、この論理式は単射性に対して妥当であり、強すぎも弱すぎもしないことが分かる。
<!--/-->

```agda
  injAt-in : ((y x x' : S) → Holds₀ x y → Holds₀ x' y → x .fst ≡ x' .fst)
           → ⟨ γ ⊨̃ injAt f ⟩♯
```

<!--en-->
**Proof** This runs the same transports forward. The function `h`{.Agda} is applied to the data, with each external membership carried along `at₁`{.Agda} or `at₂`{.Agda} into the satisfaction that the quantifiers expect.
<!--zh-->
**证明** 这是同样的传输向前进行。函数 `h`{.Agda} 作用于这些数据，每个外部成员关系沿 `at₁`{.Agda} 或 `at₂`{.Agda} 传输，变成量词所期待的满足关系。
<!--ja-->
**証明** これは同じ輸送を前向きに行うものである。関数 `h`{.Agda} をこれらのデータに適用し、各外側の帰属関係を `at₁`{.Agda} または `at₂`{.Agda} に沿って輸送して、量化子が期待する充足にする。
<!--/-->

```agda
  injAt-in h y x x' p q = h y x x'
    (subst ⟨_⟩♯ (at₁ y x x') p) (subst ⟨_⟩♯ (at₂ y x x') q)
```

</div>
</details>

<!--en-->
## Extracting a function into the model

Take a graph that is single-valued and has an exact domain. Every element of the domain has a value in the graph, but only as a sheaf existential: membership in the domain does not choose a value. Single-valuedness repairs this. For a fixed input, the type of pairs of an output and a proof that the pair belongs to the graph is a proposition, and a sheaf existential of the unique element of a sheaf is eliminated by [definite description]{.term-ref #definite-description}. The graph thus yields a genuine function into the model, and no value is chosen. Only after injectivity of the graph is also assumed does `toFun-inj`{.Agda} show that this function is injective. This layer keeps the values as elements of the carrier `S`{.Agda}.

The module below takes the graph `F`{.Agda} and the domain `D`{.Agda} as elements of the model, together with two satisfaction hypotheses. The hypothesis `sv`{.Agda} says that the graph at position zero is single-valued, and `dm`{.Agda} says that its domain is the set at position one. Both are judged in the environment `F ∷ D ∷ []`{.Agda}, which lists the graph and the domain in the order the formulas expect.
<!--zh-->
## 提取进入模型的函数

取一张单值且定义域恰当的图。定义域的每个元素在图中都有取值，但只是层化存在量化意义下的取值：属于定义域并不挑出一个值。单值性补上了这一点。对固定的输入，由输出和「该对属于图」的证明构成的序对类型是命题，而[层]{.term-ref #sheaf}中唯一元素的层化存在量化，可由[限定摹状词]{.term-ref #definite-description}消去。于是这张图给出一个进入模型的真正的函数，而无需挑选任何值。只有再假设图是单射，`toFun-inj`{.Agda} 才说明这个函数是单射。这一层把取值保留为载体 `S`{.Agda} 的元素。

下面的模块以模型的元素 `F`{.Agda} 为图、`D`{.Agda} 为定义域，并带有两个满足关系的假设。假设 `sv`{.Agda} 说位置零处的图是单值的，`dm`{.Agda} 说它的定义域是位置一处的集合。两者都在环境 `F ∷ D ∷ []`{.Agda} 中判断，该环境按公式期待的次序列出图和定义域。
<!--ja-->
## モデルへの関数の取り出し

一価で定義域が正確なグラフをとる。定義域の各要素はグラフに値をもつが、それは層化存在量化としてにすぎない。定義域に属することは値を選ぶわけではない。一価性がこれを補う。固定した入力について、出力と「その対がグラフに属する」ことの証明との対の型は命題であり、[層]{.term-ref #sheaf}の一意な元の層化存在量化は[確定記述]{.term-ref #definite-description}によって除去できる。こうしてグラフはモデルへの真の関数を与え、どの値も選ばれない。グラフがさらに単射であると仮定して初めて、`toFun-inj`{.Agda} がこの関数の単射性を示す。この段階では、値を台 `S`{.Agda} の要素として保つ。

次のモジュールは、モデルの要素 `F`{.Agda} をグラフ、`D`{.Agda} を定義域としてとり、二つの充足の仮定を伴う。仮定 `sv`{.Agda} は位置零のグラフが一価であることを述べ、`dm`{.Agda} はその定義域が位置一の集合であることを述べる。どちらも環境 `F ∷ D ∷ []`{.Agda} で判断される。この環境は、論理式が期待する順にグラフと定義域を並べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Extract (F D : S)
               (sv : ⟨ (F ∷ D ∷ []) ⊨̃ svAt zero ⟩♯)
               (dm : ⟨ (F ∷ D ∷ []) ⊨̃ domAt zero (suc zero) ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`γ`{.Agda}) The environment `γ`{.Agda} lists the graph and the domain, so that position zero is `F`{.Agda} and position one is `D`{.Agda}.
<!--zh-->
**定义** (`γ`{.Agda}) 环境 `γ`{.Agda} 依次列出图和定义域，所以位置零是 `F`{.Agda}，位置一是 `D`{.Agda}。
<!--ja-->
**定義** (`γ`{.Agda}) 環境 `γ`{.Agda} はグラフと定義域をこの順に並べるので、位置零は `F`{.Agda}、位置一は `D`{.Agda} である。
<!--/-->

```agda
  γ : Vec S 2
  γ = F ∷ D ∷ []
```

<!--en-->
**Construction** (`Holds`{.Agda} `Fib`{.Agda})

- `Holds`{.Agda} is the projected fact: `Holds x y`{.Agda} says that the Kuratowski pair of the underlying sets of `x`{.Agda} and `y`{.Agda} belongs to the underlying set of the graph `F`{.Agda}.
- `Fib`{.Agda} is the type of candidate values: `Fib x`{.Agda} consists of pairs of an output `y`{.Agda} and a proof of `Holds x y`{.Agda}, each carrying a certificate that it really is a value of the graph at `x`{.Agda}.
<!--zh-->
**构造** (`Holds`{.Agda} `Fib`{.Agda})

- `Holds`{.Agda} 是投影后的事实：`Holds x y`{.Agda} 说 `x`{.Agda} 与 `y`{.Agda} 的[底层]{.gloss}集合所成的 Kuratowski 有序对属于图 `F`{.Agda} 的[底层]{.gloss}集合。
- `Fib`{.Agda} 是候选取值的类型：`Fib x`{.Agda} 由输出 `y`{.Agda} 和 `Holds x y`{.Agda} 的证明构成的序对组成，每个都带有「它确实是图在 `x`{.Agda} 处的取值」的证书。
<!--ja-->
**構成** (`Holds`{.Agda} `Fib`{.Agda})

- `Holds`{.Agda} は射影された事実であり、`Holds x y`{.Agda} は、`x`{.Agda} と `y`{.Agda} の基礎となる集合の Kuratowski 順序対がグラフ `F`{.Agda} の基礎となる集合に属することを述べる。
- `Fib`{.Agda} は値の候補の型であり、`Fib x`{.Agda} は出力 `y`{.Agda} と `Holds x y`{.Agda} の証明との対からなる。各対は、それが `x`{.Agda} でのグラフの値であることの証明書を伴う。
<!--/-->

```agda
  Holds : S → S → Type (ℓ-suc ℓ)
  Holds x y = pr (x .fst) (y .fst) ∈ᵗ F .fst

  Fib : S → Type (ℓ-suc ℓ)
  Fib x = Σ[ y ∶ S ] Holds x y
```

<!--en-->
**Lemma** (`unique`{.Agda}) Two values of the graph at the same input are equal as elements of `S`{.Agda}.
<!--zh-->
**引理** (`unique`{.Agda}) 图在同一输入处的两个取值，作为 `S`{.Agda} 的元素相等。
<!--ja-->
**補題** (`unique`{.Agda}) 同じ入力でのグラフの二つの値は、`S`{.Agda} の要素として等しい。
<!--/-->

```agda
  private
    unique : (x y y' : S) → Holds x y → Holds x y' → y ≡ y'
```

<!--en-->
**Proof** Single-valuedness, through `svAt-out`{.Agda}, equates the underlying sets of the two values. An element of `S`{.Agda} is a set together with its certificate `isL`{.Agda}, which is a proposition, so `Σ≡Prop`{.Agda} lifts this equation to an equation of elements. Constructibility adds nothing to an element beyond its underlying set.
<!--zh-->
**证明** 单值性经 `svAt-out`{.Agda} 使两个取值的[底层]{.gloss}集合相等。`S`{.Agda} 的元素是一个集合连同它的证书 `isL`{.Agda}，而证书是命题，所以 `Σ≡Prop`{.Agda} 把这个等式提升为元素的等式。可构造性并不在元素的[底层]{.gloss}集合之外添加任何东西。
<!--ja-->
**証明** 一価性が `svAt-out`{.Agda} を通して二つの値の基礎となる集合を等しくする。`S`{.Agda} の要素は集合とその証明書 `isL`{.Agda} の対であり、証明書は命題なので、`Σ≡Prop`{.Agda} がこの等式を要素の等式へ持ち上げる。構成可能性は、要素に基礎となる集合以上のものを加えない。
<!--/-->

```agda
    unique x y y' p q = Σ≡Prop (λ z → (isL z) .snd) (svAt-out zero γ sv x y y' p q)
```

<!--en-->
**Lemma** (`toVal`{.Agda}) A sheaf existential of a candidate value yields a candidate value.
<!--zh-->
**引理** (`toVal`{.Agda}) 候选取值的层化存在量化，给出一个候选取值。
<!--ja-->
**補題** (`toVal`{.Agda}) 値の候補の層化存在量化は、値の候補を与える。
<!--/-->

```agda
  toVal : (x : S) → ∥ Fib x ∥♯[ ℓ ] → Fib x
```

<!--en-->
**Proof** This is the extraction `extract`{.Agda}, applied to the carrier of the constructible universe, which is a sheaf by `isSheafL`{.Agda}. The property is membership of the pair in the graph. Its values are null propositions, because membership is a truth value, and the uniqueness is `unique x`{.Agda}. No value is chosen: the sheaf existential is eliminated by the uniqueness itself.
<!--zh-->
**证明** 这是对可构造宇宙的载体应用提取 `extract`{.Agda}，由 `isSheafL`{.Agda} 知该载体是[层]{.term-ref #sheaf}。所用性质是「该对属于图」，它的值是零化命题，因为成员关系是真值，而唯一性就是 `unique x`{.Agda}。这里没有挑选任何值：层化存在量化靠唯一性本身消去。
<!--ja-->
**証明** これは、構成可能宇宙の台に取り出し `extract`{.Agda} を適用したものであり、台は `isSheafL`{.Agda} によって層である。用いる性質は「対がグラフに属する」ことである。帰属は真理値なので、その値は零化命題であり、一意性は `unique x`{.Agda} である。どの値も選ばれない。層化存在量化は一意性そのものによって除去される。
<!--/-->

```agda
  toVal x = extract isSheafL (λ y → (pr (x .fst) (y .fst) ∈ F .fst) .fst)
    (λ y → (pr (x .fst) (y .fst) ∈ F .fst) .snd) (unique x)
```

<!--en-->
**Definition** (`Dom`{.Agda}) The domain entries are the pairs of an element `x`{.Agda} of `S`{.Agda} and a proof that the underlying set of `x`{.Agda} belongs to `D`{.Agda}.
<!--zh-->
**定义** (`Dom`{.Agda}) 定义域的项是这样的序对：`S`{.Agda} 的元素 `x`{.Agda}，以及 `x`{.Agda} 的[底层]{.gloss}集合属于 `D`{.Agda} 的证明。
<!--ja-->
**定義** (`Dom`{.Agda}) 定義域の項目は、`S`{.Agda} の要素 `x`{.Agda} と、`x`{.Agda} の基礎となる集合が `D`{.Agda} に属することの証明との対である。
<!--/-->

```agda
  Dom : Type (ℓ-suc ℓ)
  Dom = Σ[ x ∶ S ] (x .fst ∈ᵗ D .fst)
```

<!--en-->
**Lemma** (`fib`{.Agda}) Every domain entry `u`{.Agda} has a value. The exact-domain hypothesis, through `domAt-in`{.Agda}, turns the membership of `u`{.Agda} in `D`{.Agda} into a sheaf existential of a value, and `toVal`{.Agda} removes the existential.
<!--zh-->
**引理** (`fib`{.Agda}) 定义域的每一项 `u`{.Agda} 都有取值。定义域恰当的假设经 `domAt-in`{.Agda}，把 `u`{.Agda} 属于 `D`{.Agda} 变成取值的层化存在量化，再由 `toVal`{.Agda} 消去这个存在量化。
<!--ja-->
**補題** (`fib`{.Agda}) 定義域の各項目 `u`{.Agda} は値をもつ。定義域が正確であるという仮定が `domAt-in`{.Agda} を通して、`u`{.Agda} が `D`{.Agda} に属することを値の層化存在量化に変え、`toVal`{.Agda} がその存在量化を除去する。
<!--/-->

```agda
  fib : (u : Dom) → Fib (u .fst)
  fib u = toVal (u .fst) (domAt-in zero (suc zero) γ dm (u .fst) (u .snd))
```

<!--en-->
**Construction** (`toFun`{.Agda} `toFun-graph`{.Agda})

- `toFun`{.Agda} sends a domain entry to the output in its fiber. It discards only the accompanying proof of graph membership, so the output remains an element of `S`{.Agda} and keeps its certificate of constructibility.
- `toFun-graph`{.Agda} recovers exactly the discarded evidence: the entry and its image are related by `Holds`{.Agda}.
<!--zh-->
**构造** (`toFun`{.Agda} `toFun-graph`{.Agda})

- `toFun`{.Agda} 把定义域的一项送到它的纤维中的输出。它只丢掉随附的图成员关系证明，所以输出仍是 `S`{.Agda} 的元素，并保有可构造性的证书。
- `toFun-graph`{.Agda} 恰好找回被丢掉的证据：这一项与它的像由 `Holds`{.Agda} 相联系。
<!--ja-->
**構成** (`toFun`{.Agda} `toFun-graph`{.Agda})

- `toFun`{.Agda} は定義域の項目を、そのファイバーの出力へ送る。捨てるのはグラフへの帰属に付随する証明だけであり、出力は `S`{.Agda} の要素のままで、構成可能性の証明書を保つ。
- `toFun-graph`{.Agda} は捨てられた証拠をそのまま取り戻す。項目とその像は `Holds`{.Agda} で結ばれる。
<!--/-->

```agda
  toFun : Dom → S
  toFun u = (fib u) .fst

  toFun-graph : (u : Dom) → Holds (u .fst) (toFun u)
  toFun-graph u = (fib u) .snd
```

<!--en-->
With injectivity of the graph also assumed, equal images force equal inputs. The module below fixes the hypothesis `ij`{.Agda} that the graph at position zero is injective in the environment `γ`{.Agda}.
<!--zh-->
再假设图是单射，则相等的像迫使输入相等。下面的模块固定假设 `ij`{.Agda}：位置零处的图在环境 `γ`{.Agda} 中是单射。
<!--ja-->
グラフが単射であることをさらに仮定すると、像が等しければ入力も等しい。次のモジュールは、位置零のグラフが環境 `γ`{.Agda} で単射であるという仮定 `ij`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (ij : ⟨ γ ⊨̃ injAt zero ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`toFun-inj`{.Agda}) If the underlying sets of `toFun u`{.Agda} and `toFun v`{.Agda} agree, then so do the underlying sets of the two inputs. The statement is on the first projections of the entries of `Dom`{.Agda}, the form in which one compares elements of the domain.
<!--zh-->
**引理** (`toFun-inj`{.Agda}) 若 `toFun u`{.Agda} 与 `toFun v`{.Agda} 的[底层]{.gloss}集合一致，则两个输入的[底层]{.gloss}集合也一致。该陈述针对 `Dom`{.Agda} 各项的第一投影，这是比较定义域元素时用的形式。
<!--ja-->
**補題** (`toFun-inj`{.Agda}) `toFun u`{.Agda} と `toFun v`{.Agda} の基礎となる集合が一致するなら、二つの入力の基礎となる集合も一致する。主張は `Dom`{.Agda} の項目の第一射影についてのもので、定義域の要素を比べるときの形である。
<!--/-->

```agda
    toFun-inj : (u v : Dom) → (toFun u) .fst ≡ (toFun v) .fst
              → (u .fst) .fst ≡ (v .fst) .fst
```

<!--en-->
**Proof** Let `e`{.Agda} be the given equation of outputs. Transport the graph membership `toFun-graph u`{.Agda} along `e`{.Agda}, so that both entries speak about the same output `toFun v`{.Agda}. Then `injAt-out`{.Agda}, applied at that output and at the two inputs, compares the inputs and returns the equation of their underlying sets.
<!--zh-->
**证明** 设 `e`{.Agda} 是给定的输出之间的等式。把图成员关系 `toFun-graph u`{.Agda} 沿 `e`{.Agda} 传输，这样两项谈论的是同一个输出 `toFun v`{.Agda}。然后在该输出和两个输入处应用 `injAt-out`{.Agda}，比较输入，得到它们[底层]{.gloss}集合的等式。
<!--ja-->
**証明** `e`{.Agda} を与えられた出力の等式とする。グラフへの帰属 `toFun-graph u`{.Agda} を `e`{.Agda} に沿って輸送すると、二つの項目は同じ出力 `toFun v`{.Agda} について述べることになる。そのうえで、その出力と二つの入力に `injAt-out`{.Agda} を適用して入力を比べ、基礎となる集合の等式を得る。
<!--/-->

```agda
    toFun-inj u v e = injAt-out zero γ ij (toFun v) (u .fst) (v .fst)
      (subst (λ w → pr ((u .fst) .fst) w ∈ᵗ F .fst) e (toFun-graph u))
      (toFun-graph v)
```

</div>
</details>

</div>
</details>

<!--en-->
## Restricting to the small presentations

The function `toFun`{.Agda} acts on domain entries, which are pairs of an element of the model and a membership proof, and lives at level `ℓ-suc ℓ`{.Agda}. A counting argument needs a map between types at level `ℓ`{.Agda}. The final step therefore replaces both endpoints by canonical presentations: the domain becomes the index type `⟪ D .fst ⟫`{.Agda} of `D`{.Agda}, and the range becomes the index type `⟪ C .fst ⟫`{.Agda} of a set `C`{.Agda} supplied by the caller. These presentations are the small types of sets, and they are where Ω♯-resizing enters, through the parameter `Ω♯r`{.Agda} of the imported chapters.

The parameters name three constructible sets: the graph `F`{.Agda}, the domain `D`{.Agda} and the range `C`{.Agda}. The hypotheses `sv`{.Agda}, `dm`{.Agda} and `ij`{.Agda} are the satisfaction statements that `Extract`{.Agda} and `toFun-inj`{.Agda} consumed. The last hypothesis `ran`{.Agda} is new: whenever the pair of `x`{.Agda} and `y`{.Agda} belongs to the graph, the underlying set of `y`{.Agda} belongs to `C`{.Agda}. This is a range restriction stated on the caller's side, so the module never assumes that the graph was built with a particular range.
<!--zh-->
## 限制到小的呈现

函数 `toFun`{.Agda} 作用在定义域的项上，这些项是模型的元素与成员关系证明的序对，处于等级 `ℓ-suc ℓ`{.Agda}。计数论证需要的是等级 `ℓ`{.Agda} 的类型之间的映射。所以最后一步把两个端点都换成典范呈现：定义域换成 `D`{.Agda} 的指标类型 `⟪ D .fst ⟫`{.Agda}，值域换成调用者给出的集合 `C`{.Agda} 的指标类型 `⟪ C .fst ⟫`{.Agda}。这些呈现是集合的小类型，Ω♯ 降级正是通过被导入各章的参数 `Ω♯r`{.Agda} 在此起作用。

参数命名了三个可构造集合：图 `F`{.Agda}、定义域 `D`{.Agda} 和值域 `C`{.Agda}。假设 `sv`{.Agda}、`dm`{.Agda}、`ij`{.Agda} 就是 `Extract`{.Agda} 与 `toFun-inj`{.Agda} 所用的满足关系陈述。最后的假设 `ran`{.Agda} 是新的：只要 `x`{.Agda} 与 `y`{.Agda} 的对属于该图，`y`{.Agda} 的[底层]{.gloss}集合就属于 `C`{.Agda}。这是在调用者一侧陈述的值域限制，所以本模块从不假设图是按某个特定值域构造的。
<!--ja-->
## 小さな提示への制限

関数 `toFun`{.Agda} は定義域の項目に作用する。項目はモデルの要素と帰属の証明の対であり、レベル `ℓ-suc ℓ`{.Agda} にある。数え上げの議論が必要とするのは、レベル `ℓ`{.Agda} の型の間の写像である。そこで最後の段階は、両端を正準な提示に置き換える。定義域は `D`{.Agda} の添字の型 `⟪ D .fst ⟫`{.Agda} になり、値域は呼び出す側が与える集合 `C`{.Agda} の添字の型 `⟪ C .fst ⟫`{.Agda} になる。これらの提示は集合の小さな型であり、Ω♯ リサイズはインポートされる各章の引数 `Ω♯r`{.Agda} を通してここで働く。

引数は三つの構成可能集合に名前を与える。グラフ `F`{.Agda}、定義域 `D`{.Agda}、値域 `C`{.Agda} である。仮定 `sv`{.Agda}、`dm`{.Agda}、`ij`{.Agda} は、`Extract`{.Agda} と `toFun-inj`{.Agda} が使った充足の主張である。最後の仮定 `ran`{.Agda} は新しい。`x`{.Agda} と `y`{.Agda} の対がグラフに属するなら、`y`{.Agda} の基礎となる集合は `C`{.Agda} に属する。これは呼び出す側で述べる値域の制限であり、グラフが特定の値域で作られたことをこのモジュールは仮定しない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Small (F D C : S)
             (sv : ⟨ (F ∷ D ∷ []) ⊨̃ svAt zero ⟩♯)
             (dm : ⟨ (F ∷ D ∷ []) ⊨̃ domAt zero (suc zero) ⟩♯)
             (ij : ⟨ (F ∷ D ∷ []) ⊨̃ injAt zero ⟩♯)
             (ran : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst → y .fst ∈ᵗ C .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Under the single-valuedness and exact-domain hypotheses, `Extract`{.Agda} supplies the unique value at each domain entry. The module `E`{.Agda} is that instance, with its `Dom`{.Agda}, `toFun`{.Agda}, `toFun-graph`{.Agda} and `toFun-inj`{.Agda}.
<!--zh-->
在单值性与定义域恰当的假设下，`Extract`{.Agda} 给出定义域每一项处的唯一取值。模块 `E`{.Agda} 就是这个实例，带有它的 `Dom`{.Agda}、`toFun`{.Agda}、`toFun-graph`{.Agda} 与 `toFun-inj`{.Agda}。
<!--ja-->
一価性と定義域が正確であるという仮定のもとで、`Extract`{.Agda} は定義域の各項目での唯一の値を与える。モジュール `E`{.Agda} はその具体化であり、`Dom`{.Agda}、`toFun`{.Agda}、`toFun-graph`{.Agda}、`toFun-inj`{.Agda} を備える。
<!--/-->

```agda
  module E = Extract F D sv dm
```

<!--en-->
**Construction** (`toS`{.Agda}) An index `m`{.Agda} of the presentation of `D`{.Agda} names the set `⟪ D .fst ⟫↪ m`{.Agda} of the hierarchy. To make it an element of `S`{.Agda}, we need its certificate of constructibility. It comes from `isL-trans`{.Agda}, applied to the explicit membership `member (D .fst) m`{.Agda} and the certificate of `D`{.Agda} itself, because a member of a constructible set is constructible.
<!--zh-->
**构造** (`toS`{.Agda}) `D`{.Agda} 的呈现的指标 `m`{.Agda} 命名[层级]{.term-ref #hierarchy}的集合 `⟪ D .fst ⟫↪ m`{.Agda}。要使它成为 `S`{.Agda} 的元素，还需要它可构造的证书。证书来自 `isL-trans`{.Agda}，作用于明确的成员关系 `member (D .fst) m`{.Agda} 和 `D`{.Agda} 自身的证书，因为可构造集合的成员仍是可构造的。
<!--ja-->
**構成** (`toS`{.Agda}) `D`{.Agda} の提示の添字 `m`{.Agda} は、階層の集合 `⟪ D .fst ⟫↪ m`{.Agda} を名指す。これを `S`{.Agda} の要素にするには、構成可能性の証明書が必要である。それは、明示的な帰属 `member (D .fst) m`{.Agda} と `D`{.Agda} 自身の証明書に `isL-trans`{.Agda} を適用して得られる。構成可能集合の要素は構成可能だからである。
<!--/-->

```agda
  toS : ⟪ D .fst ⟫ → S
  toS m = ⟪ D .fst ⟫↪ m
        , isL-trans {x = D .fst} {y = ⟪ D .fst ⟫↪ m} (member (D .fst) m) (D .snd)
```

<!--en-->
**Construction** (`at`{.Agda}) Each index is also a domain entry in the sense of `Extract`{.Agda}: the element `toS m`{.Agda} of the model together with the membership proof `member (D .fst) m`{.Agda}.
<!--zh-->
**构造** (`at`{.Agda}) 每个指标同时也是 `Extract`{.Agda} 意义下定义域的一项：模型的元素 `toS m`{.Agda} 连同成员关系证明 `member (D .fst) m`{.Agda}。
<!--ja-->
**構成** (`at`{.Agda}) 各添字は、`Extract`{.Agda} の意味での定義域の項目でもある。モデルの要素 `toS m`{.Agda} と帰属の証明 `member (D .fst) m`{.Agda} の対である。
<!--/-->

```agda
  at : ⟪ D .fst ⟫ → E.Dom
  at m = toS m , member (D .fst) m
```

<!--en-->
**Lemma** (`fib`{.Agda}) The graph assigns to `at m`{.Agda} the value `E.toFun (at m)`{.Agda}, and `ran`{.Agda} certifies that this value belongs to `C`{.Agda}. The lemma `∈-asFiber`{.Agda} turns that membership into an actual index `k`{.Agda} of the presentation of `C`{.Agda}, with an equation saying that `k`{.Agda} names the value. No truncated index is involved.
<!--zh-->
**引理** (`fib`{.Agda}) 图赋予 `at m`{.Agda} 的取值是 `E.toFun (at m)`{.Agda}，而 `ran`{.Agda} 保证这个取值属于 `C`{.Agda}。引理 `∈-asFiber`{.Agda} 把这个成员关系变成 `C`{.Agda} 的呈现的一个实际指标 `k`{.Agda}，并附带一个等式，说 `k`{.Agda} 命名的正是该取值。这里不涉及被截断的指标。
<!--ja-->
**補題** (`fib`{.Agda}) グラフが `at m`{.Agda} に割り当てる値は `E.toFun (at m)`{.Agda} であり、`ran`{.Agda} がこの値が `C`{.Agda} に属することを保証する。補題 `∈-asFiber`{.Agda} は、この帰属を `C`{.Agda} の提示の実際の添字 `k`{.Agda} に変え、`k`{.Agda} がその値を名指すという等式を添える。切り詰められた添字は現れない。
<!--/-->

```agda
  fib : (m : ⟪ D .fst ⟫) → Σ[ k ∶ ⟪ C .fst ⟫ ] (⟪ C .fst ⟫↪ k ≡ (E.toFun (at m)) .fst)
  fib m = ∈-asFiber (ran (toS m) (E.toFun (at m)) (E.toFun-graph (at m)))
```

<!--en-->
**Definition** (`small`{.Agda}) Discarding the equation leaves a map from the index type of `D`{.Agda} to the index type of `C`{.Agda}. Each index of the domain is sent to the index that names its image under the graph. This is a map between types at level `ℓ`{.Agda}, the shape a counting argument needs.
<!--zh-->
**定义** (`small`{.Agda}) 丢掉等式后，剩下 `D`{.Agda} 的指标类型到 `C`{.Agda} 的指标类型的映射。定义域的每个指标被送到命名它在图下的像的那个指标。这是等级 `ℓ`{.Agda} 的类型之间的映射，正是计数论证需要的形状。
<!--ja-->
**定義** (`small`{.Agda}) 等式を捨てると、`D`{.Agda} の添字の型から `C`{.Agda} の添字の型への写像が残る。定義域の各添字は、グラフによるその像を名指す添字へ送られる。これはレベル `ℓ`{.Agda} の型の間の写像であり、数え上げの議論が必要とする形である。
<!--/-->

```agda
  small : ⟪ D .fst ⟫ → ⟪ C .fst ⟫
  small m = (fib m) .fst
```

<!--en-->
**Lemma** (`small-inj`{.Agda}) The map `small`{.Agda} is injective.
<!--zh-->
**引理** (`small-inj`{.Agda}) 映射 `small`{.Agda} 是单射。
<!--ja-->
**補題** (`small-inj`{.Agda}) 写像 `small`{.Agda} は単射である。
<!--/-->

```agda
  small-inj : (m n : ⟪ D .fst ⟫) → small m ≡ small n → m ≡ n
```

<!--en-->
**Proof** Let `e`{.Agda} be an equation `small m ≡ small n`{.Agda}. Reverse the equation of `fib m`{.Agda}, apply the embedding `⟪ C .fst ⟫↪`{.Agda} to `e`{.Agda}, and follow the equation of `fib n`{.Agda}. The concatenation equates the underlying sets of the two images under the graph. Then `E.toFun-inj`{.Agda} equates the underlying sets of the two inputs, which are `⟪ D .fst ⟫↪ m`{.Agda} and `⟪ D .fst ⟫↪ n`{.Agda}, and `↪-inj`{.Agda} concludes `m ≡ n`{.Agda}. Two injectivity facts are at work: that of the graph, supplied by `ij`{.Agda}, and that of the presentation of `D`{.Agda}, and neither replaces the other.
<!--zh-->
**证明** 设 `e`{.Agda} 是等式 `small m ≡ small n`{.Agda}。把 `fib m`{.Agda} 的等式反转，对 `e`{.Agda} 应用嵌入 `⟪ C .fst ⟫↪`{.Agda}，再接上 `fib n`{.Agda} 的等式。这个拼接使两个像在图下的[底层]{.gloss}集合相等。然后 `E.toFun-inj`{.Agda} 使两个输入的[底层]{.gloss}集合相等，它们就是 `⟪ D .fst ⟫↪ m`{.Agda} 与 `⟪ D .fst ⟫↪ n`{.Agda}，最后由 `↪-inj`{.Agda} 得到 `m ≡ n`{.Agda}。这里有两个单射性事实在起作用：图的单射性，由 `ij`{.Agda} 提供；`D`{.Agda} 的呈现的单射性。二者不能互相代替。
<!--ja-->
**証明** `e`{.Agda} を等式 `small m ≡ small n`{.Agda} とする。`fib m`{.Agda} の等式を逆にし、`e`{.Agda} に埋め込み `⟪ C .fst ⟫↪`{.Agda} を適用し、`fib n`{.Agda} の等式をたどる。この連結が、グラフによる二つの像の基礎となる集合を等しくする。次に `E.toFun-inj`{.Agda} が二つの入力、すなわち `⟪ D .fst ⟫↪ m`{.Agda} と `⟪ D .fst ⟫↪ n`{.Agda} の基礎となる集合を等しくし、`↪-inj`{.Agda} が `m ≡ n`{.Agda} を結論する。ここでは二つの単射性が働いている。`ij`{.Agda} が与えるグラフの単射性と、`D`{.Agda} の提示の単射性であり、一方が他方の代わりになることはない。
<!--/-->

```agda
  small-inj m n e = ↪-inj {v = D .fst} {m = m} {n = n}
    (E.toFun-inj ij (at m) (at n)
      (sym ((fib m) .snd) ∙ cong ⟪ C .fst ⟫↪ e ∙ (fib n) .snd))
```

</div>
</details>

<!--en-->
## Recap

The formula `injAt`{.Agda} expresses injectivity of a graph inside the model, and `injAt-out`{.Agda} and `injAt-in`{.Agda} show that it is adequate for the projected statement. Single-valuedness and an exact domain let `Extract.toVal`{.Agda} eliminate the sheaf existential of a value by definite description, so `Extract.toFun`{.Agda} reads the graph as a function into the model, and the separate hypothesis `ij`{.Agda} makes `toFun-inj`{.Agda} available. Under a range condition, `Small.small`{.Agda} transfers that injection to the canonical presentations of the domain and the range, and `Small.small-inj`{.Agda} shows that it stays injective. Thus an injective graph in the model gives an injection between types at level `ℓ`{.Agda}.
<!--zh-->
## 小结

公式 `injAt`{.Agda} 在模型内部表达图的单射性，`injAt-out`{.Agda} 与 `injAt-in`{.Agda} 说明它对投影后的陈述是充分的。单值性与定义域恰当使 `Extract.toVal`{.Agda} 能由限定摹状词消去取值的层化存在量化，于是 `Extract.toFun`{.Agda} 把图读成进入模型的函数，而单独的假设 `ij`{.Agda} 使 `toFun-inj`{.Agda} 可用。在值域条件之下，`Small.small`{.Agda} 把这个单射转移到定义域与值域的典范呈现上，`Small.small-inj`{.Agda} 说明它仍是单射。因此模型中的单射图给出等级 `ℓ`{.Agda} 的类型之间的单射。
<!--ja-->
## まとめ

論理式 `injAt`{.Agda} はモデルの内部でグラフの単射性を表し、`injAt-out`{.Agda} と `injAt-in`{.Agda} は、それが射影された主張に対して妥当であることを示す。一価性と定義域が正確であることにより、`Extract.toVal`{.Agda} は値の層化存在量化を確定記述で除去でき、`Extract.toFun`{.Agda} はグラフをモデルへの関数として読む。別個の仮定 `ij`{.Agda} が `toFun-inj`{.Agda} を使えるようにする。値域の条件のもとで、`Small.small`{.Agda} はその単射を定義域と値域の正準な提示へ移し、`Small.small-inj`{.Agda} はそれが単射のままであることを示す。こうして、モデルの中の単射なグラフは、レベル `ℓ`{.Agda} の型の間の単射を与える。
<!--/-->
