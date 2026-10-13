```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.Manipulation.Renaming where
```

<!--en-->
# Variable renaming
<!--zh-->
# 变元改名
<!--ja-->
# 変数の改名
<!--/-->

```agda
open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure )
open import FOL.Syntax using ( Term; Formula; var )
open import FOL.Hyperdoctrine using ( Subst; _⟨_⟩ₜ; _⟪_⟫; TruthValues; Hyperdoctrine )
import FOL.Semantics
```

<!--en-->
A map between finite variable contexts acts on terms and formulas by renaming free variables, through `renameTm`{.Agda} and `renameFo`{.Agda}. The theorem `⊨-rename`{.Agda} shows that, when two environments agree along the map, the renamed formula and the original have the same truth value in any structure, whatever truth-value object reads its truth values. We first obtain renaming as the special case of substitution in which every assigned term is a variable, and then show that this special case needs no semantic argument of its own: the substitution lemma of hyperdoctrines already says everything.
<!--zh-->
有限变元语境之间的映射通过 `renameTm`{.Agda} 和 `renameFo`{.Agda} 改名自由变元，从而作用于词项与公式。定理 `⊨-rename`{.Agda} 表明：只要两个环境沿该映射相符，改名后的公式与原公式在任何结构中取相同的真值，无论用哪个真值对象来读这些真值。我们先把改名取为代入的特例，即所指派的项都是变元；随后说明这一特例不需要自己的语义论证，语境谓词预层的代入引理已经说明了一切。
<!--ja-->
有限な変数文脈の間の写像は、`renameTm`{.Agda} と `renameFo`{.Agda} によって自由変数を改名し、項と論理式に作用する。定理 `⊨-rename`{.Agda} は、二つの環境がその写像に沿って一致するとき、改名された論理式と元の論理式が、どの構造においても、その真理値をどの真理値対象で読んでも、同じ真理値をもつことを示す。まず改名を、割り当てる項がすべて変数である代入の特別な場合として得る。次に、この特別な場合には固有の意味論的議論が要らないこと、すなわちハイパードクトリンの代入補題がすべてを述べていることを示す。
<!--/-->

<!--en-->
## Renaming as substitution

A substitution assigns a term to each variable of a context. When every assigned term is itself a variable, the substitution only moves variables: a map `ρ : Fin n → Fin m` of variable positions sends the variable at position `i` to the variable at position `ρ i`. Renaming is this special case. It therefore reuses the action of substitutions on terms and formulas, including their treatment of quantifiers, where the bound variable is kept and the other variables are shifted, and it needs no recursion of its own.
<!--zh-->
## 改名即代入

代入给语境中的每个变元指派一个项。当所指派的项本身都是变元时，代入只是在移动变元：变元位置之间的映射 `ρ : Fin n → Fin m` 把位置 `i` 处的变元送到位置 `ρ i` 处的变元。改名就是这一特例。因此它直接沿用代入对词项与公式的作用，包括代入对量词的处理，即保留被约束的变元并移动其余变元，而不需要自己的递归。
<!--ja-->
## 代入としての改名

代入は、文脈の各変数に項を割り当てる。割り当てる項がそれ自身すべて変数であるとき、代入は変数を動かすだけである。変数位置の間の写像 `ρ : Fin n → Fin m` は、位置 `i` の変数を位置 `ρ i` の変数へ送る。改名はこの特別な場合である。したがって改名は、量化子の扱い、すなわち束縛変数を保ち他の変数をずらすことを含めて、代入の項と論理式への作用をそのまま使い、固有の再帰を必要としない。
<!--/-->

<!--en-->
**Construction** (`ren`{.Agda}) The substitution `ren ρ`{.Agda} assigns to position `i`{.Agda} the variable `var (ρ i)`{.Agda}.
<!--zh-->
**构造** (`ren`{.Agda}) 代入 `ren ρ`{.Agda} 给位置 `i`{.Agda} 指派变元 `var (ρ i)`{.Agda}。
<!--ja-->
**構成** (`ren`{.Agda}) 代入 `ren ρ`{.Agda} は、位置 `i`{.Agda} に変数 `var (ρ i)`{.Agda} を割り当てる。
<!--/-->

```agda
ren : ∀ {ℓc} {K : Type ℓc} {n m} → (Fin n → Fin m) → Subst {K = K} n m
ren ρ i = var (ρ i)
```

<!--en-->
**Construction** (`renameTm`{.Agda} `renameFo`{.Agda}) Applying `ren ρ`{.Agda} to terms and to formulas gives the two renaming operations.

- `renameTm`{.Agda} renames the variables of a term by substituting along `ren ρ`{.Agda}.
- `renameFo`{.Agda} renames the free variables of a formula in the same way.
<!--zh-->
**构造** (`renameTm`{.Agda} `renameFo`{.Agda}) 把 `ren ρ`{.Agda} 分别作用于词项与公式，得到两个改名运算。

- `renameTm`{.Agda} 沿 `ren ρ`{.Agda} 代入，改名词项的变元。
- `renameFo`{.Agda} 以同样的方式改名公式的自由变元。
<!--ja-->
**構成** (`renameTm`{.Agda} `renameFo`{.Agda}) `ren ρ`{.Agda} を項と論理式にそれぞれ適用すると、二つの改名の演算が得られる。

- `renameTm`{.Agda} は `ren ρ`{.Agda} に沿った代入によって、項の変数を改名する。
- `renameFo`{.Agda} は同じ仕方で、論理式の自由変数を改名する。
<!--/-->

```agda
renameTm : ∀ {ℓc} {K : Type ℓc} {n m} → (Fin n → Fin m) → Term K n → Term K m
renameTm ρ t = t ⟨ ren ρ ⟩ₜ

renameFo : ∀ {ℓc} {K : Type ℓc} {n m} → (Fin n → Fin m) → Formula K n → Formula K m
renameFo ρ φ = φ ⟪ ren ρ ⟫
```

<!--en-->
**Construction** (`skip`{.Agda}) A common renaming carries a formula with two variables under new quantifiers. Suppose that `φ`{.Agda} reads its variables at positions zero and one, and that it is to be read in a longer context where one new variable sits between these two. The map `skip`{.Agda} keeps position zero and sends position one to position two, so the new variable at position one is skipped. Positions beyond two are never hit, so the longer context may have any length of at least three.
<!--zh-->
**构造** (`skip`{.Agda}) 一种常见的改名把含两个变元的公式带到新的量词之下。设 `φ`{.Agda} 在位置零与位置一读取它的变元，而它要在一个更长的语境中解读，在那里这两个变元之间多出一个新变元。映射 `skip`{.Agda} 保持位置零，并把位置一送到位置二，于是位置一上的新变元被跳过。位置二之后的位置不会被取到，所以更长的语境可以是任意不小于三的长度。
<!--ja-->
**構成** (`skip`{.Agda}) よく使う改名の一つは、変数を二つもつ論理式を新しい量化子の下へ運ぶ。`φ`{.Agda} が位置 0 と位置 1 で変数を読み、この二つの間に新しい変数が一つ入ったより長い文脈で読まれるとする。写像 `skip`{.Agda} は位置 0 を保ち、位置 1 を位置 2 へ送るので、位置 1 の新しい変数は飛ばされる。位置 2 より先には写らないので、より長い文脈の長さは 3 以上なら何でもよい。
<!--/-->

```agda
skip : ∀ {n} → Fin 2 → Fin (suc (suc (suc n)))
skip zero       = zero
skip (suc zero) = suc (suc zero)
```

<!--en-->
## Satisfaction under renaming

Does renaming preserve meaning? The formula `φ` lives in a context of `n` variables and is read in an environment `δ` of length `n`. The renamed formula lives in a context of `m` variables and is read in an environment `γ` of length `m`. The two readings should coincide when each variable of `φ` receives the same value in both: the variable at position `i` receives `lookup i δ` in the original, and after renaming it sits at position `ρ i` and receives `lookup (ρ i) γ`. The module `Sat`{.Agda} below fixes a structure `𝒮` whose relations take values in a type `Ω` of truth values, a truth-value object `𝒯` over its carrier, as in the semantics chapter, and an interpretation `ι` of the constants in the carrier. The book uses two such objects: `stableTruth` gives the [stable reading]{.term-ref #stable-reading}, the logic in which the book states set theory, and `sheafTruth` gives the strong form that constructions provide. The lemmas below hold for both.
<!--zh-->
## 改名下的满足关系

改名保持含义吗？公式 `φ` 位于含 `n` 个变元的语境中，在长度为 `n` 的环境 `δ` 中解读；改名后的公式位于含 `m` 个变元的语境中，在长度为 `m` 的环境 `γ` 中解读。当 `φ` 的每个变元在两边取到相同的值时，两种解读应当一致：位置 `i` 处的变元在原公式中取 `lookup i δ`，改名后它位于位置 `ρ i`，取 `lookup (ρ i) γ`。下面的模块 `Sat`{.Agda} 固定一个关系取值于真值类型 `Ω` 的结构 `𝒮`，与语义一章相同地固定其载体上的真值对象 `𝒯`，再固定常元在载体中的解释 `ι`。本书用到两个这样的对象：`stableTruth` 给出[稳定读法]{.term-ref #stable-reading}，即本书陈述集合论所用的逻辑；`sheafTruth` 给出构造所提供的强形式。下面的引理对两者都成立。
<!--ja-->
## 改名の下での充足関係

改名は意味を保つだろうか。論理式 `φ` は変数 `n` 個の文脈にあり、長さ `n` の環境 `δ` で読まれる。改名された論理式は変数 `m` 個の文脈にあり、長さ `m` の環境 `γ` で読まれる。`φ` の各変数が両側で同じ値を受け取るとき、二つの読み方は一致するはずである。位置 `i` の変数は元の論理式では `lookup i δ` を受け取り、改名後は位置 `ρ i` にあって `lookup (ρ i) γ` を受け取る。次のモジュール `Sat`{.Agda} は、関係が真理値の型 `Ω` に値をとる構造 `𝒮`、意味論の章と同じくその台の上の真理値対象 `𝒯`、そして定数の台への解釈 `ι` を固定する。本書はそのような対象を二つ使う。`stableTruth` は本書が集合論を述べる論理である[安定な読み方]{.term-ref #stable-reading}を与え、`sheafTruth` は構成が与える強い形を与える。以下の補題は両方について成り立つ。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Sat {ℓ ℓΩ ℓT} {Ω : Type ℓΩ} (𝒮 : ZFStructure ℓ Ω)
           (𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT)
           {ℓc} {K : Type ℓc} (ι : K → ZFStructure.S 𝒮) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The proof passes through the semantic hyperdoctrine of the structure. Satisfaction `γ ⊨ φ`{.Agda} is defined by recursion on the formula in an environment given as a vector. The module `A`{.Agda} proves that it equals the interpretation of `φ`{.Agda} in the hyperdoctrine `HD`{.Agda}, read at the environment `A.look γ`{.Agda}. The substitution lemma is a statement about that interpretation, so the argument crosses to the hyperdoctrine, applies the lemma there, and crosses back.
<!--zh-->
证明经过该结构的语义语境谓词预层。满足关系 `γ ⊨ φ`{.Agda} 对公式递归地定义，环境取向量的形式。模块 `A`{.Agda} 证明它等于 `φ`{.Agda} 在语境谓词预层 `HD`{.Agda} 中的解释在环境 `A.look γ`{.Agda} 处的取值。代入引理是关于这一解释的陈述，所以论证先过渡到语境谓词预层，在那里应用引理，再回到满足关系。
<!--ja-->
証明はこの構造の意味論的なハイパードクトリンを経由する。充足関係 `γ ⊨ φ`{.Agda} は、ベクトルとして与えられた環境の中で論理式に関する再帰によって定義される。モジュール `A`{.Agda} は、これが `φ`{.Agda} のハイパードクトリン `HD`{.Agda} での解釈を環境 `A.look γ`{.Agda} で読んだものに等しいことを証明する。代入補題はこの解釈についての主張なので、論証はハイパードクトリンへ渡り、そこで補題を適用し、再び戻ってくる。
<!--/-->

```agda
  open ZFStructure 𝒮

  private module Sem = FOL.Semantics 𝒮 𝒯
  open Sem.At K ι using ( _⊨_ )
  private module A = Sem.Agree K ι
  private module HD = Hyperdoctrine A.H.hyperdoctrine
```

<!--en-->
**Definition** (`Agrees`{.Agda}) Let `ρ : Fin n → Fin m`{.Agda} be a renaming. An environment `δ`{.Agda} of length `n` agrees with an environment `γ`{.Agda} of length `m` along `ρ`{.Agda} when, for every position `i`{.Agda}, the value of `γ`{.Agda} at `ρ i`{.Agda} is the value of `δ`{.Agda} at `i`{.Agda}. Environments are vectors of carrier elements, so the condition is a family of paths in the carrier.
<!--zh-->
**定义** (`Agrees`{.Agda}) 设 `ρ : Fin n → Fin m`{.Agda} 为一个改名。长度为 `n` 的环境 `δ`{.Agda} 沿 `ρ`{.Agda} 与长度为 `m` 的环境 `γ`{.Agda} 相符，是指对每个位置 `i`{.Agda}，`γ`{.Agda} 在 `ρ i`{.Agda} 处的值就是 `δ`{.Agda} 在 `i`{.Agda} 处的值。环境是载体元素的向量，所以这一条件是载体中的一族路径。
<!--ja-->
**定義** (`Agrees`{.Agda}) `ρ : Fin n → Fin m`{.Agda} を改名とする。長さ `n` の環境 `δ`{.Agda} が長さ `m` の環境 `γ`{.Agda} と `ρ`{.Agda} に沿って一致するとは、すべての位置 `i`{.Agda} について、`γ`{.Agda} の `ρ i`{.Agda} での値が `δ`{.Agda} の `i`{.Agda} での値に等しいことである。環境は台の元のベクトルなので、この条件は台における経路の族である。
<!--/-->

```agda
  Agrees : ∀ {n m} → (Fin n → Fin m) → Vec S m → Vec S n → Type ℓ
  Agrees ρ γ δ = ∀ i → lookup (ρ i) γ ≡ lookup i δ
```

<!--en-->
**Theorem** (`⊨-rename`{.Agda}) If `δ`{.Agda} agrees with `γ`{.Agda} along `ρ`{.Agda}, then for every formula `φ`{.Agda} the renamed formula is satisfied in `γ`{.Agda} exactly as `φ`{.Agda} is in `δ`{.Agda}. The statement is a path between the two truth values in `Ω`{.Agda}, which is stronger than a logical equivalence of their underlying types.
<!--zh-->
**定理** (`⊨-rename`{.Agda}) 若 `δ`{.Agda} 沿 `ρ`{.Agda} 与 `γ`{.Agda} 相符，则对每个公式 `φ`{.Agda}，改名后的公式在 `γ`{.Agda} 中被满足的方式，恰如 `φ`{.Agda} 在 `δ`{.Agda} 中。该陈述是 `Ω`{.Agda} 中两个真值之间的路径，比它们的底层类型的逻辑等价更强。
<!--ja-->
**定理** (`⊨-rename`{.Agda}) `δ`{.Agda} が `ρ`{.Agda} に沿って `γ`{.Agda} と一致するなら、すべての論理式 `φ`{.Agda} について、改名された論理式が `γ`{.Agda} で充足されるさまは、`φ`{.Agda} が `δ`{.Agda} で充足されるさまとまったく同じである。主張は `Ω`{.Agda} における二つの真理値の間の経路であり、それらの基礎型の論理的同値より強い。
<!--/-->

```agda
  ⊨-rename : ∀ {n m} (ρ : Fin n → Fin m) (φ : Formula K n)
             (γ : Vec S m) (δ : Vec S n) → Agrees ρ γ δ
           → (γ ⊨ renameFo ρ φ) ≡ (δ ⊨ φ)
```

<!--en-->
**Proof** The proof is a chain of four equalities, read from the left of the displayed expression. First, `sym (A.agree (φ ⟪ ren ρ ⟫) γ)`{.Agda} rewrites the satisfaction of the renamed formula as the interpretation of `φ ⟪ ren ρ ⟫`{.Agda} at `A.look γ`{.Agda}. Second, the substitution lemma `HD.sub-lemma φ (ren ρ)`{.Agda} turns the interpretation of a substituted formula into the interpretation of `φ`{.Agda} reindexed along `ren ρ`{.Agda}, which is the interpretation of `φ`{.Agda} at the environment that sends `i`{.Agda} to the value of `γ`{.Agda} at `ρ i`{.Agda}. Third, `funExt ag`{.Agda} identifies that environment with the one that sends `i`{.Agda} to the value of `δ`{.Agda} at `i`{.Agda}, and `cong`{.Agda} carries the identification through `HD.⟦ φ ⟧`{.Agda}. Fourth, `A.agree φ δ`{.Agda} returns from the hyperdoctrine to satisfaction in `δ`{.Agda}.
<!--zh-->
**证明** 证明是由四个等式串成的链，按所显示的表达式自左向右读。第一，`sym (A.agree (φ ⟪ ren ρ ⟫) γ)`{.Agda} 把改名后公式的满足关系改写为 `φ ⟪ ren ρ ⟫`{.Agda} 在 `A.look γ`{.Agda} 处的解释。第二，代入引理 `HD.sub-lemma φ (ren ρ)`{.Agda} 把代入后公式的解释变为 `φ`{.Agda} 沿 `ren ρ`{.Agda} 重新索引后的解释，也就是 `φ`{.Agda} 在「`i`{.Agda} 取 `γ`{.Agda} 在 `ρ i`{.Agda} 处的值」这个环境上的解释。第三，`funExt ag`{.Agda} 把该环境与「`i`{.Agda} 取 `δ`{.Agda} 在 `i`{.Agda} 处的值」的环境等同起来，`cong`{.Agda} 再使这一等同穿过 `HD.⟦ φ ⟧`{.Agda}。第四，`A.agree φ δ`{.Agda} 从语境谓词预层回到 `δ`{.Agda} 中的满足关系。
<!--ja-->
**証明** 証明は四つの等式をつないだ鎖であり、表示された式を左から読む。第一に、`sym (A.agree (φ ⟪ ren ρ ⟫) γ)`{.Agda} が、改名された論理式の充足関係を `φ ⟪ ren ρ ⟫`{.Agda} の `A.look γ`{.Agda} での解釈に書き換える。第二に、代入補題 `HD.sub-lemma φ (ren ρ)`{.Agda} が、代入された論理式の解釈を `φ`{.Agda} の `ren ρ`{.Agda} に沿った再添字付けの解釈に変える。これは、`i`{.Agda} に `γ`{.Agda} の `ρ i`{.Agda} での値を対応させる環境での `φ`{.Agda} の解釈である。第三に、`funExt ag`{.Agda} がこの環境を、`i`{.Agda} に `δ`{.Agda} の `i`{.Agda} での値を対応させる環境と同一視し、`cong`{.Agda} がその同一視を `HD.⟦ φ ⟧`{.Agda} の中へ通す。第四に、`A.agree φ δ`{.Agda} がハイパードクトリンから `δ`{.Agda} での充足関係へ戻る。
<!--/-->

```agda
  ⊨-rename ρ φ γ δ ag =
      sym (A.agree (φ ⟪ ren ρ ⟫) γ)
    ∙ cong (λ h → h (A.look γ)) (HD.sub-lemma φ (ren ρ))
    ∙ cong HD.⟦ φ ⟧ (funExt ag)
    ∙ A.agree φ δ
```

<!--en-->
**Corollary** (`⊨-skip`{.Agda}) Renaming along `skip`{.Agda} changes nothing in the meaning of a formula with two variables. In the long environment `x ∷ y ∷ z ∷ γ`{.Agda}, the formula renamed along `skip`{.Agda} is satisfied exactly as `φ`{.Agda} is in the short environment `x ∷ z ∷ []`{.Agda}, whatever the skipped entry `y`{.Agda} and the tail `γ`{.Agda} are.
<!--zh-->
**推论** (`⊨-skip`{.Agda}) 沿 `skip`{.Agda} 改名，不改变含两个变元的公式的含义。在长环境 `x ∷ y ∷ z ∷ γ`{.Agda} 中，沿 `skip`{.Agda} 改名后的公式被满足的方式，恰如 `φ`{.Agda} 在短环境 `x ∷ z ∷ []`{.Agda} 中，无论被跳过的项 `y`{.Agda} 与尾部 `γ`{.Agda} 是什么。
<!--ja-->
**系** (`⊨-skip`{.Agda}) `skip`{.Agda} に沿った改名は、変数を二つもつ論理式の意味を何も変えない。長い環境 `x ∷ y ∷ z ∷ γ`{.Agda} で `skip`{.Agda} に沿って改名された論理式が充足されるさまは、短い環境 `x ∷ z ∷ []`{.Agda} で `φ`{.Agda} が充足されるさまに等しい。飛ばされる項目 `y`{.Agda} と末尾 `γ`{.Agda} が何であってもよい。
<!--/-->

```agda
  ⊨-skip : ∀ {n} (φ : Formula K 2) (x y z : S) (γ : Vec S n)
         → ((x ∷ y ∷ z ∷ γ) ⊨ renameFo skip φ) ≡ ((x ∷ z ∷ []) ⊨ φ)
```

<!--en-->
**Proof** It is `⊨-rename`{.Agda} at the map `skip`{.Agda}. The agreement `ag`{.Agda} holds by computation: position zero of the long environment holds `x`{.Agda}, and position two holds `z`{.Agda}, which are the two entries of the short environment.
<!--zh-->
**证明** 这是 `⊨-rename`{.Agda} 在映射 `skip`{.Agda} 处的实例。相符性 `ag`{.Agda} 按计算成立：长环境的位置零放着 `x`{.Agda}，位置二放着 `z`{.Agda}，它们正是短环境的两个项。
<!--ja-->
**証明** これは写像 `skip`{.Agda} での `⊨-rename`{.Agda} である。一致 `ag`{.Agda} は計算で成り立つ。長い環境の位置 0 には `x`{.Agda} が、位置 2 には `z`{.Agda} があり、これらは短い環境の二つの項目である。
<!--/-->

```agda
  ⊨-skip φ x y z γ = ⊨-rename skip φ (x ∷ y ∷ z ∷ γ) (x ∷ z ∷ []) ag
    where
    ag : Agrees skip (x ∷ y ∷ z ∷ γ) (x ∷ z ∷ [])
    ag zero       = refl
    ag (suc zero) = refl
```

</div>
</details>

<!--en-->
## Recap

Renaming is substitution along variables: `ren`{.Agda} turns a map of positions into a substitution, and `renameTm`{.Agda} and `renameFo`{.Agda} apply it to terms and formulas. In any structure, whatever its truth-value object, `⊨-rename`{.Agda} shows that a renamed formula is satisfied in an environment exactly as the original is in any environment that agrees with it along the map. Thus the semantic content of renaming is the substitution lemma of hyperdoctrines read through satisfaction. Particular maps give the usual structural moves of a context: shifting every position by one adds an unused variable, permuting positions exchanges variables, and sending two positions to one identifies two variables. One such map, `skip`{.Agda}, comes with its own reading `⊨-skip`{.Agda}: a formula with two variables keeps its meaning when a new variable is placed between them.
<!--zh-->
## 小结

改名是沿变元的代入：`ren`{.Agda} 把位置之间的映射变为代入，`renameTm`{.Agda} 与 `renameFo`{.Agda} 再把它作用于词项与公式。在任何结构中，无论其真值对象为何，`⊨-rename`{.Agda} 都表明：改名后的公式在某个环境中被满足的方式，恰如原公式在任何沿该映射与之相符的环境中。因此改名的语义内容就是语境谓词预层的代入引理经由满足关系读出的结果。取特定的映射，便得到语境的常见结构操作：把每个位置移动一位，就加入一个未使用的变元；置换位置，就交换变元；把两个位置送到同一位置，就等同两个变元。其中的映射 `skip`{.Agda} 带有自己的读法 `⊨-skip`{.Agda}：在含两个变元的公式的两个变元之间插入一个新变元，公式的含义不变。
<!--ja-->
## まとめ

改名は変数に沿った代入である。`ren`{.Agda} は位置の写像を代入に変え、`renameTm`{.Agda} と `renameFo`{.Agda} がそれを項と論理式に適用する。どの構造においても、その真理値対象が何であれ、`⊨-rename`{.Agda} は、改名された論理式がある環境で充足されるさまが、その写像に沿ってそれと一致する任意の環境で元の論理式が充足されるさまに等しいことを示す。したがって改名の意味論的内容は、ハイパードクトリンの代入補題を充足関係を通して読んだものにほかならない。特定の写像を取れば、文脈の通常の構造的操作が得られる。すべての位置を一つずらせば使われない変数が加わり、位置を置換すれば変数が交換され、二つの位置を一つへ送れば二つの変数が同一視される。そのような写像の一つ `skip`{.Agda} には専用の読み `⊨-skip`{.Agda} がある。変数を二つもつ論理式は、その二つの変数の間に新しい変数を置いても意味を変えない。
<!--/-->
