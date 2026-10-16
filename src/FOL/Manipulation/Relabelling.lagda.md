```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.Manipulation.Relabelling where
```

<!--en-->
# Constant relabelling
<!--zh-->
# 常元改名
<!--ja-->
# 定数の改名
<!--/-->

```agda
open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure )
open import FOL.Hyperdoctrine using ( TruthValues )
open import FOL.Syntax using
  ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo; embed )
open import FOL.LevyHierarchy using
  ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈
  ; Σₙ; σ-Δ₀; σ-Π; σ-∃; Πₙ; π-Δ₀; π-Σ; π-∀ )
import FOL.Semantics
```

<!--en-->

Mapping the constants of a formula along a function `f : K → K'`{.Agda} relabels it: `mapFo f`{.Agda} turns each constant `con k`{.Agda} into `con (f k)`{.Agda}. Variables, connectives and quantifiers stay in place. This changes how the formula is written. Does it change what the formula says? Let `ι : K' → S`{.Agda} interpret the new constants. The relabelled formula is read under `ι`{.Agda}. The original formula can be read under the composite `λ k → ι (f k)`{.Agda}, which gives each old constant the value of its new name. Do the two readings give the same truth value? Relabelling also leaves every quantifier where it was. Does a formula then keep its class in the Lévy hierarchy?

Both answers are yes. We first show that term evaluation and satisfaction commute with relabelling, and derive the case of parameter-free formulas. We then carry the witnesses of the Lévy hierarchy along `f`{.Agda}. Both proofs follow the constructors of the syntax.
<!--zh-->

沿函数 `f : K → K'`{.Agda} 映射公式中的常元，就是为公式改名：`mapFo f`{.Agda} 把每个常元 `con k`{.Agda} 变为 `con (f k)`{.Agda}，变元、联结词与量词都留在原处。这改变了公式的写法。公式所说的内容是否也随之改变？用 `ι : K' → S`{.Agda} 解释新的常元，改名后的公式就在 `ι`{.Agda} 下读；原公式则可以在复合解释 `λ k → ι (f k)`{.Agda} 下读，它给每个旧常元以其新名字的值。两种读法给出同一个真值吗？此外，常元改名让每个量词留在原处。那么公式在 Lévy 层谱中的分类是否保持不变？

两个答案都是肯定的。我们先证明词项求值与满足关系都与常元改名可交换，并由此得到无参公式的情形，再沿 `f`{.Agda} 搬运 Lévy 层谱的见证。两个证明都沿语法的构造子进行。
<!--ja-->

論理式の定数を関数 `f : K → K'`{.Agda} に沿って写すことは、論理式を改名することである。`mapFo f`{.Agda} は各定数 `con k`{.Agda} を `con (f k)`{.Agda} に変え、変数・結合子・量化子はその場に残す。これは論理式の書き方を変える。では、論理式が述べる内容も変わるだろうか。新しい定数を `ι : K' → S`{.Agda} で解釈する。改名した論理式は `ι`{.Agda} のもとで読まれる。元の論理式は合成した解釈 `λ k → ι (f k)`{.Agda} のもとで読める。この解釈は、古い定数にその新しい名前の値を与える。二つの読み方は同じ真理値を与えるだろうか。また、改名はすべての量化子を元の位置に残す。それなら論理式の Lévy 階層での分類も保たれるだろうか。

答えはどちらも肯定的である。まず、項の評価と充足関係が改名と可換であることを示し、無パラメータ論理式の場合を導く。次に Lévy 階層の証拠を `f`{.Agda} に沿って運ぶ。どちらの証明も構文の構成子に沿って進む。
<!--/-->

<!--en-->
## Satisfaction under relabelling

Fix a [structure]{.term-ref #structure} `𝒮`{.Agda} whose relations take values in a type `Ω`{.Agda}, and a truth-value object `𝒯`{.Agda} over its carrier `S`{.Agda}. The book has two truth-value objects over a carrier. [stableTruth](FOL.ZFStructure.html#stableTruth){.Agda} gives the [stable reading]{.term-ref #stable-reading}, in which the book states set theory; [sheafTruth](FOL.ZFStructure.html#sheafTruth){.Agda} gives the strong form of the same propositions that constructions provide. The results below are proved for an arbitrary `𝒯`{.Agda}, so they hold for both.
<!--zh-->
## 常元改名下的满足关系

固定一个关系取值于类型 `Ω`{.Agda} 的[结构]{.term-ref #structure} `𝒮`{.Agda}，以及其载体 `S`{.Agda} 上的真值对象 `𝒯`{.Agda}。本书在载体上用到两个真值对象：[stableTruth](FOL.ZFStructure.html#stableTruth){.Agda} 给出[稳定读法]{.term-ref #stable-reading}，本书用它陈述集合论；[sheafTruth](FOL.ZFStructure.html#sheafTruth){.Agda} 给出构造所提供的、同一些命题的强形式。下面的结果对任意 `𝒯`{.Agda} 证明，所以对两者都成立。
<!--ja-->
## 定数の改名の下での充足関係

関係が型 `Ω`{.Agda} に値をとる[構造]{.term-ref #structure} `𝒮`{.Agda} と、その台 `S`{.Agda} の上の真理値対象 `𝒯`{.Agda} を固定する。本書は台の上の真理値対象を二つ使う。[stableTruth](FOL.ZFStructure.html#stableTruth){.Agda} は本書が集合論を述べる[安定な読み方]{.term-ref #stable-reading}を与え、[sheafTruth](FOL.ZFStructure.html#sheafTruth){.Agda} は構成が与える、同じ命題の強い形を与える。以下の結果は任意の `𝒯`{.Agda} について証明するので、どちらについても成り立つ。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ ℓΩ ℓT} {Ω : Type ℓΩ} (𝒮 : ZFStructure ℓ Ω)
         (𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We open the structure, so that `S`{.Agda}, `∈ˢ`{.Agda} and `≈ˢ`{.Agda} can be used directly. As in the semantics chapter, `T`{.Agda} stands for the operations of `𝒯`{.Agda}. The submodule `At`{.Agda} of the semantics gives term evaluation and satisfaction for a constant domain and a constant interpretation.
<!--zh-->
我们打开这个结构，以便直接使用 `S`{.Agda}、`∈ˢ`{.Agda} 与 `≈ˢ`{.Agda}，并像语义一章那样把 `𝒯`{.Agda} 的运算记作 `T`{.Agda}。语义一章的子模块 `At`{.Agda} 对给定的常元域与常元解释给出词项求值与满足关系。
<!--ja-->
構造を開いて `S`{.Agda}、`∈ˢ`{.Agda}、`≈ˢ`{.Agda} を直接使えるようにし、意味論の章と同じく `𝒯`{.Agda} の演算を `T`{.Agda} と書く。意味論の章の部分モジュール `At`{.Agda} は、定数域と定数解釈に対して項の評価と充足関係を与える。
<!--/-->

```agda
  open ZFStructure 𝒮
  private module T = TruthValues 𝒯
  open FOL.Semantics 𝒮 𝒯 using ( module At )
```

<!--en-->
The first inner module fixes a relabelling `f : K → K'`{.Agda} and an interpretation `ι : K' → S`{.Agda} of the new constants.
<!--zh-->
第一个内层模块固定一个常元改名 `f : K → K'`{.Agda}，以及新常元的解释 `ι : K' → S`{.Agda}。
<!--ja-->
一つ目の内側のモジュールは、改名 `f : K → K'`{.Agda} と、新しい定数の解釈 `ι : K' → S`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {ℓc ℓd} {K : Type ℓc} {K' : Type ℓd} (f : K → K') (ι : K' → S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Opening `At`{.Agda} at `K'`{.Agda} and `ι`{.Agda} gives the reading of relabelled formulas: satisfaction `_⊨_`{.Agda} and term evaluation `⟦_⟧`{.Agda}. Opening it at `K`{.Agda} and the composite `λ k → ι (f k)`{.Agda} gives the reading of the original formulas. Both openings supply the same names, so we rename the second pair to `_⊨∘_`{.Agda} and `⟦_⟧∘`{.Agda}; the circle recalls the composite.

**Lemma** (`⟦⟧-map`{.Agda}) For a term `t : Term K n`{.Agda} and an environment `γ : Vec S n`{.Agda}, the relabelled term has under `ι`{.Agda} the value that `t`{.Agda} has under the composite: `⟦ mapTm f t ⟧ γ ≡ ⟦ t ⟧∘ γ`{.Agda}.
<!--zh-->
在 `K'`{.Agda} 与 `ι`{.Agda} 处打开 `At`{.Agda}，得到改名后公式的读法：满足关系 `_⊨_`{.Agda} 与词项求值 `⟦_⟧`{.Agda}。在 `K`{.Agda} 与复合解释 `λ k → ι (f k)`{.Agda} 处打开它，得到原公式的读法。两次打开给出同样的名字，所以把第二对改名为 `_⊨∘_`{.Agda} 与 `⟦_⟧∘`{.Agda}，圆圈提示复合。

**引理** (`⟦⟧-map`{.Agda}) 给定词项 `t : Term K n`{.Agda} 与环境 `γ : Vec S n`{.Agda}，改名后的词项在 `ι`{.Agda} 下的值，等于 `t`{.Agda} 在复合解释下的值：`⟦ mapTm f t ⟧ γ ≡ ⟦ t ⟧∘ γ`{.Agda}。
<!--ja-->
`At`{.Agda} を `K'`{.Agda} と `ι`{.Agda} で開くと、改名した論理式の読み方、すなわち充足関係 `_⊨_`{.Agda} と項の評価 `⟦_⟧`{.Agda} が得られる。`K`{.Agda} と合成した解釈 `λ k → ι (f k)`{.Agda} で開くと、元の論理式の読み方が得られる。二度開くと同じ名前が二組できるので、二組目を `_⊨∘_`{.Agda} と `⟦_⟧∘`{.Agda} に改名する。丸印は合成を表す。

**補題** (`⟦⟧-map`{.Agda}) 項 `t : Term K n`{.Agda} と環境 `γ : Vec S n`{.Agda} に対し、改名した項の `ι`{.Agda} のもとでの値は、`t`{.Agda} の合成した解釈のもとでの値に等しい。すなわち `⟦ mapTm f t ⟧ γ ≡ ⟦ t ⟧∘ γ`{.Agda} である。
<!--/-->

```agda
    open At K' ι using ( _⊨_; ⟦_⟧ )
    open At K (λ k → ι (f k)) using () renaming ( _⊨_ to _⊨∘_ ; ⟦_⟧ to ⟦_⟧∘ )

    ⟦⟧-map : ∀ {n} (t : Term K n) (γ : Vec S n)
           → ⟦ mapTm f t ⟧ γ ≡ ⟦ t ⟧∘ γ
```

<!--en-->
**Proof** Both cases hold by `refl`{.Agda}. The constant `con k`{.Agda} becomes `con (f k)`{.Agda}, whose value under `ι`{.Agda} is `ι (f k)`{.Agda}, the value of `con k`{.Agda} under the composite. A variable is unchanged, and both readings look it up in `γ`{.Agda}.
<!--zh-->
**证明** 两种情形都由 `refl`{.Agda} 成立。常元 `con k`{.Agda} 变为 `con (f k)`{.Agda}，它在 `ι`{.Agda} 下的值是 `ι (f k)`{.Agda}，正是 `con k`{.Agda} 在复合解释下的值。变元保持不变，两种读法都在 `γ`{.Agda} 中查找它的值。
<!--ja-->
**証明** 二つの場合はどちらも `refl`{.Agda} で成り立つ。定数 `con k`{.Agda} は `con (f k)`{.Agda} になり、その `ι`{.Agda} のもとでの値 `ι (f k)`{.Agda} は、合成した解釈のもとでの `con k`{.Agda} の値である。変数は変わらず、どちらの読み方もその値を `γ`{.Agda} から取り出す。
<!--/-->

```agda
    ⟦⟧-map (con k) γ = refl
    ⟦⟧-map (var i) γ = refl
```

<!--en-->
For a fixed environment `γ`{.Agda}, each reading sends a formula to a truth value in `Ω`{.Agda}. In the figure, the top map is relabelling, `mapFo f`{.Agda} from `Formula K n`{.Agda} to `Formula K' n`{.Agda}. The right map reads a relabelled formula under `ι`{.Agda}, and the diagonal reads an original formula under the composite. The theorem below says that the two routes from the upper left corner to `Ω`{.Agda} agree.
<!--zh-->
固定环境 `γ`{.Agda} 后，每种读法都把公式送到 `Ω`{.Agda} 中的真值。图中的上方映射是常元改名 `mapFo f`{.Agda}，从 `Formula K n`{.Agda} 到 `Formula K' n`{.Agda}。右侧映射在 `ι`{.Agda} 下读改名后的公式，对角映射在复合解释下读原公式。下面的定理说，从左上角到 `Ω`{.Agda} 的两条路线一致。
<!--ja-->
環境 `γ`{.Agda} を固定すると、どちらの読み方も論理式を `Ω`{.Agda} の真理値へ送る。図中の上の写像は改名 `mapFo f`{.Agda} であり、`Formula K n`{.Agda} から `Formula K' n`{.Agda} へ向かう。右の写像は改名した論理式を `ι`{.Agda} のもとで読み、対角の写像は元の論理式を合成した解釈のもとで読む。次の定理は、左上の隅から `Ω`{.Agda} への二つの経路が一致することを述べる。
<!--/-->

<figure class="book-diagram type-comparison" id="fig-relabelling-satisfaction" aria-describedby="fig-relabelling-satisfaction-caption">
<div class="diagram-framed type-comparison-panel">

$$f : K \to K', \qquad \iota : K' \to S$$

<div class="factorization-stage">
<svg viewBox="0 0 500 230" aria-hidden="true" focusable="false">
<path class="diagram-map-line" d="M160 50 H280"/>
<path class="diagram-map-tip" d="M271 45 L280 50 L271 55"/>
<path class="diagram-map-line" d="M385 76 V160"/>
<path class="diagram-map-tip" d="M380 151 L385 160 L390 151"/>
<path class="diagram-map-line" d="M100 74 L360 180"/>
<path class="diagram-map-tip" d="M348 180 L360 180 L352 171"/>
</svg>
<span class="factorization-label" style="left:14%;top:21.7%">$\mathsf{Formula}\;K\;n$</span>
<span class="factorization-label" style="left:77%;top:21.7%">$\mathsf{Formula}\;K'\;n$</span>
<span class="factorization-label" style="left:77%;top:82.6%">$\Omega$</span>
<span class="factorization-label" style="left:44%;top:12%">$\mathsf{mapFo}\;f$</span>
<span class="factorization-label" style="left:38%;top:66%">$\gamma \models_{\circ} -$</span>
<span class="factorization-label" style="left:88%;top:52%">$\gamma \models -$</span>
</div>

$$\gamma \models \mathsf{mapFo}\;f\;\varphi \;\equiv\; \gamma \models_{\circ} \varphi$$

</div>
<figcaption id="fig-relabelling-satisfaction-caption">
<!--en-->
Relabelling and then reading under `ι`{.Agda} gives the same truth value as reading under the composite
<!--zh-->
先改名再在 `ι`{.Agda} 下读，与在复合解释下读，得到同一个真值
<!--ja-->
改名してから `ι`{.Agda} のもとで読んでも、合成した解釈のもとで読んでも、同じ真理値が得られる
<!--/-->
</figcaption>
</figure>

<!--en-->
**Theorem** (`⊨-map`{.Agda}) For a formula `φ : Formula K n`{.Agda} and an environment `γ : Vec S n`{.Agda}, the relabelled formula has under `ι`{.Agda} the truth value that `φ`{.Agda} has under the composite: `(γ ⊨ mapFo f φ) ≡ (γ ⊨∘ φ)`{.Agda}. The equality is a path between truth values in `Ω`{.Agda}.
<!--zh-->
**定理** (`⊨-map`{.Agda}) 给定公式 `φ : Formula K n`{.Agda} 与环境 `γ : Vec S n`{.Agda}，改名后的公式在 `ι`{.Agda} 下的真值，等于 `φ`{.Agda} 在复合解释下的真值：`(γ ⊨ mapFo f φ) ≡ (γ ⊨∘ φ)`{.Agda}。这里的相等是 `Ω`{.Agda} 中真值之间的路径。
<!--ja-->
**定理** (`⊨-map`{.Agda}) 論理式 `φ : Formula K n`{.Agda} と環境 `γ : Vec S n`{.Agda} に対し、改名した論理式の `ι`{.Agda} のもとでの真理値は、`φ`{.Agda} の合成した解釈のもとでの真理値に等しい。すなわち `(γ ⊨ mapFo f φ) ≡ (γ ⊨∘ φ)`{.Agda} である。この等しさは `Ω`{.Agda} における真理値の間のパスである。
<!--/-->

```agda
    ⊨-map : ∀ {n} (φ : Formula K n) (γ : Vec S n)
          → (γ ⊨ mapFo f φ) ≡ (γ ⊨∘ φ)
```

<!--en-->
**Proof** By induction on `φ`{.Agda}, for an arbitrary `γ`{.Agda}. For an atomic formula `t ∈̇ u`{.Agda}, both sides apply `∈ˢ`{.Agda} to the values of `t`{.Agda} and `u`{.Agda}. The left side takes these values after relabelling, under `ι`{.Agda}; the right side takes them under the composite. So the goal becomes the equality of these values. The lemma `⟦⟧-map`{.Agda} gives it for each term, and `cong₂ _∈ˢ_`{.Agda} joins the two paths. An equation `t ≐ u`{.Agda} is the same with `≈ˢ`{.Agda}.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳，`γ`{.Agda} 任意。对于原子公式 `t ∈̇ u`{.Agda}，两边都把 `∈ˢ`{.Agda} 应用于 `t`{.Agda} 与 `u`{.Agda} 的值：左边是改名后在 `ι`{.Agda} 下的值，右边是复合解释下的值。所以目标化为这些值的相等。引理 `⟦⟧-map`{.Agda} 对每个词项给出这一相等，`cong₂ _∈ˢ_`{.Agda} 再把两条路径合起来。等式 `t ≐ u`{.Agda} 的情形相同，只是换成 `≈ˢ`{.Agda}。
<!--ja-->
**証明** 任意の `γ`{.Agda} について、`φ`{.Agda} についての帰納法で示す。原子論理式 `t ∈̇ u`{.Agda} では、両辺とも `t`{.Agda} と `u`{.Agda} の値に `∈ˢ`{.Agda} を適用する。左辺の値は改名した後に `ι`{.Agda} のもとで読んだもの、右辺の値は合成した解釈のもとで読んだものである。したがってゴールはそれらの値の等しさとなる。補題 `⟦⟧-map`{.Agda} が各項についてそれを与え、`cong₂ _∈ˢ_`{.Agda} が二つのパスを合わせる。等式 `t ≐ u`{.Agda} も `≈ˢ`{.Agda} で同様である。
<!--/-->

```agda
    ⊨-map (t ∈̇ u)  γ = cong₂ _∈ˢ_ (⟦⟧-map t γ) (⟦⟧-map u γ)
    ⊨-map (t ≐ u)  γ = cong₂ _≈ˢ_ (⟦⟧-map t γ) (⟦⟧-map u γ)
```

<!--en-->
For a connective, both sides combine the readings of the two parts with the same operation of `T`{.Agda}, so the induction hypotheses give the goal by `cong₂`{.Agda}. Falsity contains no constant and is `T.⊥`{.Agda} on both sides, so `refl`{.Agda} proves it.
<!--zh-->
对于联结词，两边都用 `T`{.Agda} 的同一个运算组合两部分的读法，所以两部分的归纳假设经 `cong₂`{.Agda} 给出目标。假不含常元，在两边都是 `T.⊥`{.Agda}，由 `refl`{.Agda} 证明。
<!--ja-->
結合子では、両辺とも二つの部分の読みを `T`{.Agda} の同じ演算で組み合わせるので、部分についての帰納法の仮定から `cong₂`{.Agda} によってゴールが得られる。偽は定数を含まず、両辺とも `T.⊥`{.Agda} なので、`refl`{.Agda} で証明できる。
<!--/-->

```agda
    ⊨-map (φ ∧̇ ψ)  γ = cong₂ T._∧_ (⊨-map φ γ) (⊨-map ψ γ)
    ⊨-map (φ ∨̇ ψ)  γ = cong₂ T._∨_ (⊨-map φ γ) (⊨-map ψ γ)
    ⊨-map (φ ⇒̇ ψ)  γ = cong₂ T._⇒_ (⊨-map φ γ) (⊨-map ψ γ)
    ⊨-map ⊥̇        γ = refl
```

<!--en-->
For `∃̇ φ`{.Agda}, both sides apply `T.∃[_]`{.Agda} to a function of `x : S`{.Agda}. By function extensionality, the goal becomes the equality of the two bodies at each `x`{.Agda}, which is the induction hypothesis in the extended environment `x ∷ γ`{.Agda}. Then `cong T.∃[_]`{.Agda} carries the path between the functions to their quantifications. The universal quantifier is the same with `T.∀[_]`{.Agda}.
<!--zh-->
对于 `∃̇ φ`{.Agda}，两边都把 `T.∃[_]`{.Agda} 作用于 `x : S`{.Agda} 的函数。由函数外延性，目标化为两个公式体在每个 `x`{.Agda} 处的相等，这正是扩展环境 `x ∷ γ`{.Agda} 处的归纳假设。`cong T.∃[_]`{.Agda} 再把函数之间的路径带到它们的量化之间。全称量词的情形相同，只是换成 `T.∀[_]`{.Agda}。
<!--ja-->
`∃̇ φ`{.Agda} では、両辺とも `x : S`{.Agda} の関数に `T.∃[_]`{.Agda} を適用する。関数外延性により、ゴールは各 `x`{.Agda} での二つの本体の等しさとなり、これは拡張した環境 `x ∷ γ`{.Agda} での帰納法の仮定である。`cong T.∃[_]`{.Agda} が関数の間のパスをそれらの量化の間へ運ぶ。全称量化子も `T.∀[_]`{.Agda} で同様である。
<!--/-->

```agda
    ⊨-map (∃̇ φ)    γ = cong T.∃[_] (funExt (λ x → ⊨-map φ (x ∷ γ)))
    ⊨-map (∀̇ φ)    γ = cong T.∀[_] (funExt (λ x → ⊨-map φ (x ∷ γ)))
```

<!--en-->
For `∀̇∈ t φ`{.Agda}, the body at each `x`{.Agda} is an implication whose hypothesis is the guard: `x`{.Agda} belongs to the value of the bound `t`{.Agda}. The two values of the bound agree by `⟦⟧-map`{.Agda}, and `cong (x ∈ˢ_)`{.Agda} turns this into a path between the guards. The induction hypothesis gives the conclusions, and `cong₂ T._⇒_`{.Agda} joins the two parts. The bounded existential is the same with `T._∧_`{.Agda}. Thus, for every formula, relabelling along `f`{.Agda} and reading under `ι`{.Agda} is reading under the composite.
<!--zh-->
对于 `∀̇∈ t φ`{.Agda}，每个 `x`{.Agda} 处的公式体是以守卫为前提的蕴涵，守卫说 `x`{.Agda} 属于界限 `t`{.Agda} 的值。由 `⟦⟧-map`{.Agda}，界限的两个值相等，`cong (x ∈ˢ_)`{.Agda} 把它变为两个守卫之间的路径。归纳假设给出结论部分，`cong₂ T._⇒_`{.Agda} 再合并两部分。有界存在量词的情形相同，只是换成 `T._∧_`{.Agda}。因此，对每条公式，沿 `f`{.Agda} 改名再在 `ι`{.Agda} 下读，就是在复合解释下读。
<!--ja-->
`∀̇∈ t φ`{.Agda} では、各 `x`{.Agda} での本体はガードを仮定とする含意であり、ガードは `x`{.Agda} が限界 `t`{.Agda} の値に属することを述べる。`⟦⟧-map`{.Agda} により限界の二つの値は等しく、`cong (x ∈ˢ_)`{.Agda} がそれを二つのガードの間のパスに変える。帰納法の仮定が結論の部分を与え、`cong₂ T._⇒_`{.Agda} が二つの部分を合わせる。有界な存在量化子も `T._∧_`{.Agda} で同様である。したがって、すべての論理式について、`f`{.Agda} に沿って改名してから `ι`{.Agda} のもとで読むことは、合成した解釈のもとで読むことにほかならない。
<!--/-->

```agda
    ⊨-map (∀̇∈ t φ) γ = cong T.∀[_] (funExt (λ x →
      cong₂ T._⇒_ (cong (x ∈ˢ_) (⟦⟧-map t γ)) (⊨-map φ (x ∷ γ))))
    ⊨-map (∃̇∈ t φ) γ = cong T.∃[_] (funExt (λ x →
      cong₂ T._∧_ (cong (x ∈ˢ_) (⟦⟧-map t γ)) (⊨-map φ (x ∷ γ))))
```
</div>
</details>

<!--en-->
A parameter-free formula has the empty constant domain `⊥*`{.Agda}, and `embed`{.Agda}, which is `mapFo ⊥*-rec`{.Agda}, carries it into the formulas over any constant domain. The second inner module fixes a constant domain `K`{.Agda} and an interpretation `ι : K → S`{.Agda}; `ℓe`{.Agda} is the level of the empty type.
<!--zh-->
无参公式的常元域是空类型 `⊥*`{.Agda}，`embed`{.Agda} 即 `mapFo ⊥*-rec`{.Agda}，它把无参公式带到任意常元域上的公式。第二个内层模块固定常元域 `K`{.Agda} 与解释 `ι : K → S`{.Agda}；`ℓe`{.Agda} 是空类型的等级。
<!--ja-->
無パラメータ論理式の定数域は空型 `⊥*`{.Agda} であり、`mapFo ⊥*-rec`{.Agda} にほかならない `embed`{.Agda} が、それを任意の定数域上の論理式へ移す。二つ目の内側のモジュールは、定数域 `K`{.Agda} と解釈 `ι : K → S`{.Agda} を固定する。`ℓe`{.Agda} は空型のレベルである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {ℓe ℓc} {K : Type ℓc} (ι : K → S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Opening `At`{.Agda} at `K`{.Agda} and `ι`{.Agda} gives the reading of formulas over `K`{.Agda}. A parameter-free formula has no constant to interpret, but `At`{.Agda} still asks for an interpretation of `⊥*`{.Agda}. We give it the composite `λ b → ι (⊥*-rec b)`{.Agda} and write the resulting satisfaction as `_⊨∅_`{.Agda}.

**Corollary** (`embed-⊨`{.Agda}) For a parameter-free formula `φ : Formula ⊥* n`{.Agda} and an environment `γ : Vec S n`{.Agda}, embedding does not change the truth value: `(γ ⊨ embed φ) ≡ (γ ⊨∅ φ)`{.Agda}.
<!--zh-->
在 `K`{.Agda} 与 `ι`{.Agda} 处打开 `At`{.Agda}，得到 `K`{.Agda} 上公式的读法。无参公式没有需要解释的常元，但 `At`{.Agda} 仍要求 `⊥*`{.Agda} 的一个解释。我们给它复合 `λ b → ι (⊥*-rec b)`{.Agda}，并把所得的满足关系记作 `_⊨∅_`{.Agda}。

**推论** (`embed-⊨`{.Agda}) 给定无参公式 `φ : Formula ⊥* n`{.Agda} 与环境 `γ : Vec S n`{.Agda}，嵌入不改变真值：`(γ ⊨ embed φ) ≡ (γ ⊨∅ φ)`{.Agda}。
<!--ja-->
`At`{.Agda} を `K`{.Agda} と `ι`{.Agda} で開くと、`K`{.Agda} 上の論理式の読み方が得られる。無パラメータ論理式には解釈すべき定数がないが、`At`{.Agda} は `⊥*`{.Agda} の解釈を要求する。そこに合成 `λ b → ι (⊥*-rec b)`{.Agda} を与え、得られる充足関係を `_⊨∅_`{.Agda} と書く。

**系** (`embed-⊨`{.Agda}) 無パラメータ論理式 `φ : Formula ⊥* n`{.Agda} と環境 `γ : Vec S n`{.Agda} に対し、埋め込みは真理値を変えない。すなわち `(γ ⊨ embed φ) ≡ (γ ⊨∅ φ)`{.Agda} である。
<!--/-->

```agda
    open At K ι using ( _⊨_ )
    open At (⊥* {ℓe}) (λ b → ι (⊥*-rec b)) using () renaming ( _⊨_ to _⊨∅_ )

    embed-⊨ : ∀ {n} (φ : Formula (⊥* {ℓe}) n) (γ : Vec S n)
            → (γ ⊨ embed φ) ≡ (γ ⊨∅ φ)
```

<!--en-->
**Proof** By definition, `embed`{.Agda} is `mapFo ⊥*-rec`{.Agda}, and the interpretation of `_⊨∅_`{.Agda} is the composite of `⊥*-rec`{.Agda} and `ι`{.Agda}. So the corollary is `⊨-map`{.Agda} with `⊥*-rec`{.Agda} as `f`{.Agda}.
<!--zh-->
**证明** 按定义，`embed`{.Agda} 就是 `mapFo ⊥*-rec`{.Agda}，而 `_⊨∅_`{.Agda} 的解释是 `⊥*-rec`{.Agda} 与 `ι`{.Agda} 的复合。所以这个推论就是取 `⊥*-rec`{.Agda} 为 `f`{.Agda} 时的 `⊨-map`{.Agda}。
<!--ja-->
**証明** 定義により `embed`{.Agda} は `mapFo ⊥*-rec`{.Agda} であり、`_⊨∅_`{.Agda} の解釈は `⊥*-rec`{.Agda} と `ι`{.Agda} の合成である。したがってこの系は、`f`{.Agda} を `⊥*-rec`{.Agda} とした `⊨-map`{.Agda} である。
<!--/-->

```agda
    embed-⊨ = ⊨-map ⊥*-rec ι
```
</div>
</details>

</div>
</details>

<!--en-->
## Witnesses under relabelling

Relabelling replaces constants and leaves every connective and quantifier, bounded or not, in its place. A witness for a class of the Lévy hierarchy never inspects a term: its constructors follow the connectives and quantifiers of the formula, and the terms are implicit arguments. A witness for `φ`{.Agda} should therefore give a witness of the same class for `mapFo f φ`{.Agda}. Witnesses are data, so we construct the new witness by recursion on the given one.

**Construction** (`mapΔ₀`{.Agda}) For `f : K → K'`{.Agda} and a Δ₀ witness for `φ`{.Agda}, construct a Δ₀ witness for `mapFo f φ`{.Agda}, by recursion on the witness. An atomic formula has its witness outright, and `mapFo f`{.Agda} sends it to an atomic formula of the same kind, which has the same witness.
<!--zh-->
## 常元改名下的见证

常元改名替换常元，而让每个联结词与量词 (无论有界与否) 留在原处。Lévy 层谱各类的见证从不检查词项：它的构造子跟随公式的联结词与量词，词项都是隐式参数。因此，`φ`{.Agda} 的见证应当给出 `mapFo f φ`{.Agda} 同一类的见证。见证是数据，所以我们对给定的见证递归，构造新的见证。

**构造** (`mapΔ₀`{.Agda}) 给定 `f : K → K'`{.Agda} 与 `φ`{.Agda} 的 Δ₀ 见证，对见证递归，构造 `mapFo f φ`{.Agda} 的 Δ₀ 见证。原子公式直接有见证，而 `mapFo f`{.Agda} 把它送到同类的原子公式，后者有同一个见证。
<!--ja-->
## 定数の改名の下での証拠

定数の改名は定数を置き換え、結合子と量化子を有界かどうかにかかわらずすべて元の位置に残す。Lévy 階層のクラスの証拠は項を調べない。その構成子は論理式の結合子と量化子に従い、項は暗黙の引数である。したがって `φ`{.Agda} の証拠から、`mapFo f φ`{.Agda} の同じクラスの証拠が得られるはずである。証拠はデータなので、与えられた証拠についての再帰で新しい証拠を構成する。

**構成** (`mapΔ₀`{.Agda}) `f : K → K'`{.Agda} と `φ`{.Agda} の Δ₀ の証拠に対し、証拠についての再帰で `mapFo f φ`{.Agda} の Δ₀ の証拠を構成する。原子論理式はそのまま証拠をもち、`mapFo f`{.Agda} はそれを同じ種類の原子論理式へ送るので、同じ証拠がそのまま使える。
<!--/-->

```agda
mapΔ₀ : ∀ {ℓc ℓd} {K : Type ℓc} {K' : Type ℓd} (f : K → K')
        {n} {φ : Formula K n} → Δ₀ φ → Δ₀ (mapFo f φ)
mapΔ₀ f δ-∈ = δ-∈
mapΔ₀ f δ-≐ = δ-≐
```

<!--en-->
Relabelling rebuilds a connective on the relabelled parts, so the constructor of the connective, applied to the two transported witnesses, gives a witness for the result. Falsity is its own image.
<!--zh-->
常元改名在改名后的两部分上重建联结词，所以把该联结词的构造子作用于搬运后的两个见证，就得到结果的见证。假是它自身的像。
<!--ja-->
改名は、改名した二つの部分の上に結合子を組み立て直す。したがって結合子の構成子を、運んだ二つの証拠に適用すれば、結果の証拠が得られる。偽はそれ自身に写る。
<!--/-->

```agda
mapΔ₀ f (δ-∧ c d) = δ-∧ (mapΔ₀ f c) (mapΔ₀ f d)
mapΔ₀ f (δ-∨ c d) = δ-∨ (mapΔ₀ f c) (mapΔ₀ f d)
mapΔ₀ f (δ-⇒ c d) = δ-⇒ (mapΔ₀ f c) (mapΔ₀ f d)
mapΔ₀ f δ-⊥ = δ-⊥
```

<!--en-->
A bounded quantifier stays in place: relabelling changes its bound by `mapTm f`{.Agda} and its body by `mapFo f`{.Agda}. The constructors `δ-∀∈`{.Agda} and `δ-∃∈`{.Agda} take only a witness for the body, so only that witness is transported. There is no clause for `∃̇`{.Agda} or `∀̇`{.Agda}, since no Δ₀ witness has an unbounded quantifier at the top.
<!--zh-->
有界量词留在原处：常元改名用 `mapTm f`{.Agda} 改变其界限，用 `mapFo f`{.Agda} 改变其公式体。构造子 `δ-∀∈`{.Agda} 与 `δ-∃∈`{.Agda} 只接受公式体的见证，所以只需搬运这个见证。`∃̇`{.Agda} 与 `∀̇`{.Agda} 没有对应的子句，因为没有哪个 Δ₀ 见证以无界量词开头。
<!--ja-->
有界量化子は元の位置にとどまり、改名はその限界を `mapTm f`{.Agda} で、本体を `mapFo f`{.Agda} で変える。構成子 `δ-∀∈`{.Agda} と `δ-∃∈`{.Agda} は本体の証拠だけを受け取るので、運ぶのはその証拠だけである。`∃̇`{.Agda} と `∀̇`{.Agda} の節はない。非有界量化子から始まる Δ₀ の証拠は存在しないからである。
<!--/-->

```agda
mapΔ₀ f (δ-∀∈ c) = δ-∀∈ (mapΔ₀ f c)
mapΔ₀ f (δ-∃∈ c) = δ-∃∈ (mapΔ₀ f c)
```

<!--en-->
Above Δ₀, the families `Σₙ`{.Agda} and `Πₙ`{.Agda} record alternating blocks of unbounded quantifiers, at most `k`{.Agda} of them at level `k`{.Agda}. Relabelling keeps these quantifiers as well. The transport for `Σₙ`{.Agda} meets a `Πₙ`{.Agda} witness at the constructor `σ-Π`{.Agda}, and the transport for `Πₙ`{.Agda} meets a `Σₙ`{.Agda} witness at `π-Σ`{.Agda}. So the two are defined together in one `mutual`{.Agda} block, as the families themselves are.

**Construction** (`mapΣₙ`{.Agda} `mapΠₙ`{.Agda}) For `f : K → K'`{.Agda} and a level `k`{.Agda}, construct witnesses for `mapFo f φ`{.Agda} at the same level, by recursion on the given witness.

- `mapΣₙ`{.Agda} sends an element of `Σₙ k φ`{.Agda} to an element of `Σₙ k (mapFo f φ)`{.Agda}.
- `mapΠₙ`{.Agda} sends an element of `Πₙ k φ`{.Agda} to an element of `Πₙ k (mapFo f φ)`{.Agda}.

A witness `σ-Δ₀ d`{.Agda} wraps a Δ₀ witness `d`{.Agda}, which `mapΔ₀`{.Agda} transports. A witness `σ-Π p`{.Agda} wraps a `Πₙ`{.Agda} witness one level down, which `mapΠₙ`{.Agda} transports.
<!--zh-->
在 Δ₀ 之上，族 `Σₙ`{.Agda} 与 `Πₙ`{.Agda} 记录交替的无界量词段，在级别 `k`{.Agda} 上至多 `k`{.Agda} 段。常元改名同样保留这些量词。`Σₙ`{.Agda} 的搬运在构造子 `σ-Π`{.Agda} 处遇到 `Πₙ`{.Agda} 见证，`Πₙ`{.Agda} 的搬运在 `π-Σ`{.Agda} 处遇到 `Σₙ`{.Agda} 见证。所以两者像这两个族本身一样，放在同一个 `mutual`{.Agda} 块中一起定义。

**构造** (`mapΣₙ`{.Agda} `mapΠₙ`{.Agda}) 给定 `f : K → K'`{.Agda} 与级别 `k`{.Agda}，对给定的见证递归，构造 `mapFo f φ`{.Agda} 在同一级别的见证。

- `mapΣₙ`{.Agda} 把 `Σₙ k φ`{.Agda} 的元素送到 `Σₙ k (mapFo f φ)`{.Agda} 的元素。
- `mapΠₙ`{.Agda} 把 `Πₙ k φ`{.Agda} 的元素送到 `Πₙ k (mapFo f φ)`{.Agda} 的元素。

见证 `σ-Δ₀ d`{.Agda} 包装一个 Δ₀ 见证 `d`{.Agda}，由 `mapΔ₀`{.Agda} 搬运。见证 `σ-Π p`{.Agda} 包装低一级的 `Πₙ`{.Agda} 见证，由 `mapΠₙ`{.Agda} 搬运。
<!--ja-->
Δ₀ の上では、族 `Σₙ`{.Agda} と `Πₙ`{.Agda} が、交替する非有界量化子の列を、レベル `k`{.Agda} では `k`{.Agda} 個まで記録する。改名はこれらの量化子も保つ。`Σₙ`{.Agda} の輸送は構成子 `σ-Π`{.Agda} で `Πₙ`{.Agda} の証拠に出会い、`Πₙ`{.Agda} の輸送は `π-Σ`{.Agda} で `Σₙ`{.Agda} の証拠に出会う。そのため二つは、族そのものと同じく一つの `mutual`{.Agda} ブロックでまとめて定義する。

**構成** (`mapΣₙ`{.Agda} `mapΠₙ`{.Agda}) `f : K → K'`{.Agda} とレベル `k`{.Agda} に対し、与えられた証拠についての再帰で、同じレベルの `mapFo f φ`{.Agda} の証拠を構成する。

- `mapΣₙ`{.Agda} は `Σₙ k φ`{.Agda} の元を `Σₙ k (mapFo f φ)`{.Agda} の元へ送る。
- `mapΠₙ`{.Agda} は `Πₙ k φ`{.Agda} の元を `Πₙ k (mapFo f φ)`{.Agda} の元へ送る。

証拠 `σ-Δ₀ d`{.Agda} は Δ₀ の証拠 `d`{.Agda} を包み、`mapΔ₀`{.Agda} がそれを運ぶ。証拠 `σ-Π p`{.Agda} は一段下の `Πₙ`{.Agda} の証拠を包み、`mapΠₙ`{.Agda} がそれを運ぶ。
<!--/-->

```agda
mutual
  mapΣₙ : ∀ {ℓc ℓd} {K : Type ℓc} {K' : Type ℓd} (f : K → K')
          {k n} {φ : Formula K n} → Σₙ k φ → Σₙ k (mapFo f φ)
  mapΣₙ f (σ-Δ₀ d) = σ-Δ₀ (mapΔ₀ f d)
  mapΣₙ f (σ-Π p)  = σ-Π (mapΠₙ f p)
```

<!--en-->
A witness `σ-∃ s`{.Agda} puts an unbounded existential in front of a body with the `Σₙ`{.Agda} witness `s`{.Agda}. Relabelling keeps the quantifier, so `mapΣₙ`{.Agda} transports `s`{.Agda} and `σ-∃`{.Agda} adds the quantifier again. The transport for `Πₙ`{.Agda} has the same form.
<!--zh-->
见证 `σ-∃ s`{.Agda} 在一个带 `Σₙ`{.Agda} 见证 `s`{.Agda} 的公式体前加一个无界存在量词。常元改名保留这个量词，所以 `mapΣₙ`{.Agda} 搬运 `s`{.Agda}，`σ-∃`{.Agda} 再加回量词。`Πₙ`{.Agda} 的搬运具有同样的形式。
<!--ja-->
証拠 `σ-∃ s`{.Agda} は、`Σₙ`{.Agda} の証拠 `s`{.Agda} をもつ本体の前に、非有界な存在量化子を一つ置く。改名はこの量化子を保つので、`mapΣₙ`{.Agda} が `s`{.Agda} を運び、`σ-∃`{.Agda} が量化子を再び加える。`Πₙ`{.Agda} の輸送も同じ形をもつ。
<!--/-->

```agda
  mapΣₙ f (σ-∃ s)  = σ-∃ (mapΣₙ f s)

  mapΠₙ : ∀ {ℓc ℓd} {K : Type ℓc} {K' : Type ℓd} (f : K → K')
          {k n} {φ : Formula K n} → Πₙ k φ → Πₙ k (mapFo f φ)
```

<!--en-->
Its clauses are dual: `π-Δ₀`{.Agda} uses `mapΔ₀`{.Agda}, `π-Σ`{.Agda} uses `mapΣₙ`{.Agda}, and `π-∀`{.Agda} transports the witness for the body. Each recursive call receives a part of the given witness, so the mutual recursion is structural. Thus a witness for any class of the Lévy hierarchy carries over to the relabelled formula.
<!--zh-->
它的子句是对偶的：`π-Δ₀`{.Agda} 用 `mapΔ₀`{.Agda}，`π-Σ`{.Agda} 用 `mapΣₙ`{.Agda}，`π-∀`{.Agda} 搬运公式体的见证。每次递归调用都作用于给定见证的一部分，所以这个互递归是结构递归。因此，Lévy 层谱中任何一类的见证都能带到改名后的公式上。
<!--ja-->
その節は双対である。`π-Δ₀`{.Agda} は `mapΔ₀`{.Agda} を、`π-Σ`{.Agda} は `mapΣₙ`{.Agda} を使い、`π-∀`{.Agda} は本体の証拠を運ぶ。各再帰呼び出しは与えられた証拠の一部に適用されるので、この相互再帰は構造的である。したがって、Lévy 階層のどのクラスの証拠も、改名した論理式へ運ぶことができる。
<!--/-->

```agda
  mapΠₙ f (π-Δ₀ d) = π-Δ₀ (mapΔ₀ f d)
  mapΠₙ f (π-Σ s)  = π-Σ (mapΣₙ f s)
  mapΠₙ f (π-∀ p)  = π-∀ (mapΠₙ f p)
```

<!--en-->
## Recap

Relabelling a formula along `f : K → K'`{.Agda} changes neither its meaning nor its class in the Lévy hierarchy. `⟦⟧-map`{.Agda} and `⊨-map`{.Agda} show, for any truth-value object, that term evaluation and satisfaction under `ι`{.Agda} after relabelling equal those under the composite `λ k → ι (f k)`{.Agda} before it. `embed-⊨`{.Agda} is the case of a parameter-free formula embedded into a constant domain. `mapΔ₀`{.Agda}, `mapΣₙ`{.Agda} and `mapΠₙ`{.Agda} carry Δ₀, Σₙ and Πₙ witnesses along `f`{.Agda}. Thus both questions of the opening have a positive answer, by induction on formulas and on witnesses. The next chapter keeps the constants and changes the quantifiers: it bounds every unbounded quantifier by a constant.
<!--zh-->
## 小结

沿 `f : K → K'`{.Agda} 为公式改名，既不改变它的含义，也不改变它在 Lévy 层谱中的分类。`⟦⟧-map`{.Agda} 与 `⊨-map`{.Agda} 表明：对任意真值对象，改名后在 `ι`{.Agda} 下的词项求值与满足关系，等于改名前在复合解释 `λ k → ι (f k)`{.Agda} 下的词项求值与满足关系；`embed-⊨`{.Agda} 是把无参公式嵌入常元域的情形。`mapΔ₀`{.Agda}、`mapΣₙ`{.Agda} 与 `mapΠₙ`{.Agda} 沿 `f`{.Agda} 搬运 Δ₀、Σₙ 与 Πₙ 见证。因此开头的两个问题的答案都是肯定的，证明分别是对公式的归纳与对见证的归纳。下一章保留常元而改变量词：它用一个常元为每个无界量词加上界限。
<!--ja-->
## まとめ

論理式を `f : K → K'`{.Agda} に沿って改名しても、その意味も Lévy 階層での分類も変わらない。`⟦⟧-map`{.Agda} と `⊨-map`{.Agda} は、任意の真理値対象について、改名した後に `ι`{.Agda} のもとで行う項の評価と充足関係が、改名する前に合成した解釈 `λ k → ι (f k)`{.Agda} のもとで行うものに等しいことを示す。`embed-⊨`{.Agda} は、無パラメータ論理式を定数域へ埋め込む場合である。`mapΔ₀`{.Agda}、`mapΣₙ`{.Agda}、`mapΠₙ`{.Agda} は、Δ₀、Σₙ、Πₙ の証拠を `f`{.Agda} に沿って運ぶ。したがって冒頭の二つの問いの答えはどちらも肯定的であり、証明はそれぞれ論理式についての帰納法と証拠についての帰納法である。次章では定数を保ったまま量化子を変え、各非有界量化子を定数で有界にする。
<!--/-->
