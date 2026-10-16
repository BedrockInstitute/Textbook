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
Mapping constants leaves every variable where it is. Many arguments need the complementary move: a formula written in one context is read in another, with its variables at new positions. Given a map `ρ : Fin n → Fin m`{.Agda} of variable positions, moving the variable at each position `i`{.Agda} of a formula to position `ρ i`{.Agda} is called **[renaming]{.term-intro #renaming}**. Does renaming preserve what a formula says? The renamed formula is read in an [environment]{.term-ref #variable-environment} of length `m`{.Agda}, the original in one of length `n`{.Agda}, and the two readings should agree when each variable receives the same value in both.
<!--zh-->
映射常元时，每个变元都留在原处。许多论证需要与之互补的操作：在一个语境中写成的公式，要放到另一个语境中解读，其中的变元换到新的位置。给定变元位置之间的映射 `ρ : Fin n → Fin m`{.Agda}，把公式中每个位置 `i`{.Agda} 上的变元移到位置 `ρ i`{.Agda}，称为**[改名]{.term-intro #renaming}**。改名是否保持公式所说的内容？改名后的公式在长度为 `m`{.Agda} 的[环境]{.term-ref #variable-environment}中解读，原公式在长度为 `n`{.Agda} 的环境中解读；当每个变元在两处取到相同的值时，两种解读应当一致。
<!--ja-->
定数を写しても、変数はすべてもとの位置にとどまる。多くの論証では、それと対になる操作が要る。ある文脈で書かれた論理式を別の文脈で読み、その変数を新しい位置へ移すのである。変数位置の間の写像 `ρ : Fin n → Fin m`{.Agda} が与えられたとき、論理式の各位置 `i`{.Agda} の変数を位置 `ρ i`{.Agda} へ移すことを**[改名]{.term-intro #renaming}**と呼ぶ。改名は論理式の述べる内容を保つだろうか。改名した論理式は長さ `m`{.Agda} の[環境]{.term-ref #variable-environment}で、元の論理式は長さ `n`{.Agda} の環境で読まれる。各変数が両方で同じ値を受け取るなら、二つの読みは一致するはずである。
<!--/-->

<!--en-->
We obtain renaming as the [substitution]{.term-ref #substitution} that assigns a variable to each variable, and prove from the substitution lemma, with no induction of its own, that it preserves satisfaction. Finally we read the result for a renaming that places a new variable between the two variables of a formula.
<!--zh-->
我们先把改名取为给每个变元指派一个变元的[代入]{.term-ref #substitution}，再由代入引理证明它保持满足关系，无需另作归纳。最后，对在公式的两个变元之间插入一个新变元的改名，读出这一结果。
<!--ja-->
まず改名を、各変数に変数を割り当てる[代入]{.term-ref #substitution}として得る。次に、改名が充足関係を保つことを、独自の帰納法なしに代入補題から証明する。最後に、論理式の二つの変数の間に新しい変数を一つ置く改名について、この結果を読む。
<!--/-->

<!--en-->
## Renaming as substitution

A substitution `σ : Subst n m`{.Agda} assigns to each of the `n`{.Agda} variables a term in context `m`{.Agda}. When every assigned term is a variable, the substitution only moves variables: the variable at position `i`{.Agda} goes to the variable at position `ρ i`{.Agda}.

**Construction** (`ren`{.Agda}) For a map `ρ : Fin n → Fin m`{.Agda}, define the substitution `ren ρ`{.Agda} that assigns to position `i`{.Agda} the variable `var (ρ i)`{.Agda}.
<!--zh-->
## 改名即代入

代入 `σ : Subst n m`{.Agda} 给 `n`{.Agda} 个变元中的每一个指派一个语境 `m`{.Agda} 中的词项。如果指派的词项都是变元，代入就只移动变元：位置 `i`{.Agda} 上的变元移到位置 `ρ i`{.Agda} 上。

**构造** (`ren`{.Agda}) 给定映射 `ρ : Fin n → Fin m`{.Agda}，定义代入 `ren ρ`{.Agda}，它给位置 `i`{.Agda} 指派变元 `var (ρ i)`{.Agda}。
<!--ja-->
## 代入としての改名

代入 `σ : Subst n m`{.Agda} は、`n`{.Agda} 個の変数のそれぞれに文脈 `m`{.Agda} の項を割り当てる。割り当てる項がすべて変数なら、代入は変数を動かすだけである。位置 `i`{.Agda} の変数は位置 `ρ i`{.Agda} の変数へ移る。

**構成** (`ren`{.Agda}) 写像 `ρ : Fin n → Fin m`{.Agda} に対し、位置 `i`{.Agda} に変数 `var (ρ i)`{.Agda} を割り当てる代入 `ren ρ`{.Agda} を定める。
<!--/-->

```agda
ren : ∀ {ℓc} {K : Type ℓc} {n m} → (Fin n → Fin m) → Subst {K = K} n m
ren ρ i = var (ρ i)
```

<!--en-->
Applying a substitution already passes under quantifiers: under a quantifier it keeps position zero and shifts the other positions by one. Renaming therefore needs no recursion of its own; it substitutes `ren ρ`{.Agda} into terms and formulas.

**Construction** (`renameTm`{.Agda} `renameFo`{.Agda}) For a map `ρ : Fin n → Fin m`{.Agda}, define renaming on terms and on formulas by substitution along `ren ρ`{.Agda}.

- `renameTm`{.Agda} sends a term `t : Term K n`{.Agda} to `t ⟨ ren ρ ⟩ₜ`{.Agda}.
- `renameFo`{.Agda} sends a formula `φ : Formula K n`{.Agda} to `φ ⟪ ren ρ ⟫`{.Agda}.
<!--zh-->
代入的作用本身已经穿过量词：在量词之下，它保留零号位置，并把其余位置后移一位。所以改名不需要自己的递归，只要把 `ren ρ`{.Agda} 代入词项与公式。

**构造** (`renameTm`{.Agda} `renameFo`{.Agda}) 给定映射 `ρ : Fin n → Fin m`{.Agda}，沿 `ren ρ`{.Agda} 代入，定义词项与公式上的改名。

- `renameTm`{.Agda} 把词项 `t : Term K n`{.Agda} 送到 `t ⟨ ren ρ ⟩ₜ`{.Agda}。
- `renameFo`{.Agda} 把公式 `φ : Formula K n`{.Agda} 送到 `φ ⟪ ren ρ ⟫`{.Agda}。
<!--ja-->
代入の適用は、すでに量化子の下へも進む。量化子の下では位置 0 を保ち、他の位置を一つずらす。したがって改名には独自の再帰が要らず、`ren ρ`{.Agda} を項と論理式に代入すればよい。

**構成** (`renameTm`{.Agda} `renameFo`{.Agda}) 写像 `ρ : Fin n → Fin m`{.Agda} に対し、`ren ρ`{.Agda} に沿った代入によって項と論理式の改名を定める。

- `renameTm`{.Agda} は項 `t : Term K n`{.Agda} を `t ⟨ ren ρ ⟩ₜ`{.Agda} へ送る。
- `renameFo`{.Agda} は論理式 `φ : Formula K n`{.Agda} を `φ ⟪ ren ρ ⟫`{.Agda} へ送る。
<!--/-->

```agda
renameTm : ∀ {ℓc} {K : Type ℓc} {n m} → (Fin n → Fin m) → Term K n → Term K m
renameTm ρ t = t ⟨ ren ρ ⟩ₜ

renameFo : ∀ {ℓc} {K : Type ℓc} {n m} → (Fin n → Fin m) → Formula K n → Formula K m
renameFo ρ φ = φ ⟪ ren ρ ⟫
```

<!--en-->
Particular maps give the familiar moves on a context. Sending each position to the next one leaves position zero unused, so renaming along it adds a variable that the formula does not mention. A permutation of positions exchanges variables, and a map that sends two positions to one identifies two variables.

One more map recurs. Suppose that `φ`{.Agda} reads its variables at positions zero and one, and is to be read in a longer context in which a new variable sits at position one, between them. Position zero should stay, and position one should move to position two.

**Construction** (`skip`{.Agda}) Define `skip`{.Agda}, a map from the two positions of `Fin 2`{.Agda} into a context of length at least three, that keeps position zero and sends position one to position two. Positions above two are never reached, so any such length will do.
<!--zh-->
取特定的映射，就得到语境上常见的操作。把每个位置送到下一个位置，零号位置便空出来，沿它改名就加入一个公式不提及的变元。置换位置就交换变元；把两个位置送到同一位置，就等同两个变元。

还有一个映射反复出现。设 `φ`{.Agda} 在零号与一号位置读取它的变元，而要在一个更长的语境中解读，那里的一号位置上有一个新变元，夹在这两个变元之间。零号位置应当不动，一号位置应当移到二号位置。

**构造** (`skip`{.Agda}) 定义映射 `skip`{.Agda}，它把 `Fin 2`{.Agda} 的两个位置送进长度至少为三的语境：保持零号位置，把一号位置送到二号位置。二号之后的位置不会被取到，所以这样的长度都可以。
<!--ja-->
特定の写像を取ると、文脈についてのおなじみの操作が得られる。各位置を次の位置へ送ると位置 0 が空くので、それに沿った改名は論理式が触れない変数を一つ加える。位置の置換は変数を入れ替え、二つの位置を一つへ送る写像は二つの変数を同一視する。

もう一つ、繰り返し現れる写像がある。`φ`{.Agda} が位置 0 と位置 1 で変数を読み、より長い文脈で読まれるとする。その文脈では位置 1 に新しい変数があり、二つの変数の間に入っている。位置 0 はそのままにし、位置 1 は位置 2 へ移すべきである。

**構成** (`skip`{.Agda}) `Fin 2`{.Agda} の二つの位置を長さ 3 以上の文脈へ送る写像 `skip`{.Agda} を、位置 0 を保ち、位置 1 を位置 2 へ送るものとして定める。位置 2 より先には写らないので、長さは 3 以上なら何でもよい。
<!--/-->

```agda
skip : ∀ {n} → Fin 2 → Fin (suc (suc (suc n)))
skip zero       = zero
skip (suc zero) = suc (suc zero)
```

<!--en-->
## Satisfaction under renaming

Satisfaction needs three pieces of data: a [structure]{.term-ref #structure} `𝒮`{.Agda} whose relations take values in a type `Ω`{.Agda}, a truth-value object `𝒯`{.Agda} over its carrier, and a constant interpretation `ι`{.Agda}. The module `Sat`{.Agda} fixes all three, and everything in it holds for any choice of them. In particular it holds for both truth-value objects of the book: [stableTruth](FOL.ZFStructure.html#stableTruth){.Agda} gives the [stable reading]{.term-ref #stable-reading}, in which the book states set theory, and [sheafTruth](FOL.ZFStructure.html#sheafTruth){.Agda} gives the strong form of the same propositions that constructions provide.
<!--zh-->
## 改名下的满足关系

满足关系需要三项数据：关系取值于类型 `Ω`{.Agda} 的[结构]{.term-ref #structure} `𝒮`{.Agda}、其载体上的真值对象 `𝒯`{.Agda}，以及常元解释 `ι`{.Agda}。下面的模块 `Sat`{.Agda} 固定这三项，其中的结果对任何选择都成立。特别地，它们对本书的两个真值对象都成立：[stableTruth](FOL.ZFStructure.html#stableTruth){.Agda} 给出[稳定读法]{.term-ref #stable-reading}，本书用它陈述集合论；[sheafTruth](FOL.ZFStructure.html#sheafTruth){.Agda} 给出构造所提供的、同一些命题的强形式。
<!--ja-->
## 改名の下での充足関係

充足関係には三つのデータが要る。関係が型 `Ω`{.Agda} に値をとる[構造]{.term-ref #structure} `𝒮`{.Agda}、その台の上の真理値対象 `𝒯`{.Agda}、そして定数解釈 `ι`{.Agda} である。次のモジュール `Sat`{.Agda} はこの三つを固定し、その中の結果はどの選び方でも成り立つ。とくに本書の二つの真理値対象のどちらでも成り立つ。[stableTruth](FOL.ZFStructure.html#stableTruth){.Agda} は本書が集合論を述べる[安定な読み方]{.term-ref #stable-reading}を与え、[sheafTruth](FOL.ZFStructure.html#sheafTruth){.Agda} は構成が与える、同じ命題の強い形を与える。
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
Satisfaction `γ ⊨ φ`{.Agda} reads a formula at a vector, while the substitution lemma speaks about the hyperdoctrine's interpretation of formulas as predicates. The agreement module of the semantics chapter connects the two: its lemma `A.agree`{.Agda} says that the interpretation of `φ`{.Agda} at the environment `A.look γ`{.Agda} is `γ ⊨ φ`{.Agda}. We open the structure and satisfaction for `K`{.Agda} and `ι`{.Agda}, and write `A`{.Agda} for the agreement module and `HD`{.Agda} for its hyperdoctrine.
<!--zh-->
满足关系 `γ ⊨ φ`{.Agda} 在向量上解读公式，而代入引理讲的是语境谓词预层把公式解释为谓词的方式。语义一章的一致性模块联系二者：其中的引理 `A.agree`{.Agda} 说，`φ`{.Agda} 的解释在环境 `A.look γ`{.Agda} 处的值就是 `γ ⊨ φ`{.Agda}。我们打开结构，并为 `K`{.Agda} 与 `ι`{.Agda} 打开满足关系，再把一致性模块记作 `A`{.Agda}，把它的语境谓词预层记作 `HD`{.Agda}。
<!--ja-->
充足関係 `γ ⊨ φ`{.Agda} はベクトルで論理式を読むが、代入補題はハイパードクトリンが論理式を述語として解釈したものについての主張である。意味論の章の一致のモジュールが両者をつなぐ。その補題 `A.agree`{.Agda} は、`φ`{.Agda} の解釈の環境 `A.look γ`{.Agda} での値が `γ ⊨ φ`{.Agda} であることを述べる。構造を開き、`K`{.Agda} と `ι`{.Agda} について充足関係を開いて、一致のモジュールを `A`{.Agda}、そのハイパードクトリンを `HD`{.Agda} と書く。
<!--/-->

```agda
  open ZFStructure 𝒮

  private module Sem = FOL.Semantics 𝒮 𝒯
  open Sem.At K ι using ( _⊨_ )
  private module A = Sem.Agree K ι
  private module HD = Hyperdoctrine A.H.hyperdoctrine
```

<!--en-->
When do two environments give the variables the same values? In `φ`{.Agda}, the variable at position `i`{.Agda} receives the entry `lookup i δ`{.Agda} of an environment `δ`{.Agda} of length `n`{.Agda}. After renaming it sits at position `ρ i`{.Agda}, where an environment `γ`{.Agda} of length `m`{.Agda} gives it `lookup (ρ i) γ`{.Agda}.

**Definition** (`Agrees`{.Agda}) For a map `ρ : Fin n → Fin m`{.Agda} and environments `γ : Vec S m`{.Agda} and `δ : Vec S n`{.Agda}, `Agrees ρ γ δ`{.Agda} says that for every position `i`{.Agda}, the entry of `γ`{.Agda} at `ρ i`{.Agda} equals the entry of `δ`{.Agda} at `i`{.Agda}. We then say that `δ`{.Agda} agrees with `γ`{.Agda} along `ρ`{.Agda}. Each equation is a path in the carrier `S`{.Agda}, Agda's equality of elements, not the structure's own equality relation.
<!--zh-->
两个环境何时给变元相同的值？在 `φ`{.Agda} 中，位置 `i`{.Agda} 上的变元取长度为 `n`{.Agda} 的环境 `δ`{.Agda} 的分量 `lookup i δ`{.Agda}。改名后它位于位置 `ρ i`{.Agda}，长度为 `m`{.Agda} 的环境 `γ`{.Agda} 在那里给它 `lookup (ρ i) γ`{.Agda}。

**定义** (`Agrees`{.Agda}) 给定映射 `ρ : Fin n → Fin m`{.Agda} 与环境 `γ : Vec S m`{.Agda}、`δ : Vec S n`{.Agda}，`Agrees ρ γ δ`{.Agda} 说的是：对每个位置 `i`{.Agda}，`γ`{.Agda} 在 `ρ i`{.Agda} 处的分量等于 `δ`{.Agda} 在 `i`{.Agda} 处的分量。此时说 `δ`{.Agda} 沿 `ρ`{.Agda} 与 `γ`{.Agda} 相符。每个等式都是载体 `S`{.Agda} 中的路径，即 Agda 对元素的相等，而不是结构自己的相等关系。
<!--ja-->
二つの環境が変数に同じ値を与えるのはどんなときか。`φ`{.Agda} では、位置 `i`{.Agda} の変数は長さ `n`{.Agda} の環境 `δ`{.Agda} の成分 `lookup i δ`{.Agda} を受け取る。改名後は位置 `ρ i`{.Agda} にあり、長さ `m`{.Agda} の環境 `γ`{.Agda} はそこで `lookup (ρ i) γ`{.Agda} を与える。

**定義** (`Agrees`{.Agda}) 写像 `ρ : Fin n → Fin m`{.Agda} と環境 `γ : Vec S m`{.Agda}、`δ : Vec S n`{.Agda} に対し、`Agrees ρ γ δ`{.Agda} は、すべての位置 `i`{.Agda} について `γ`{.Agda} の `ρ i`{.Agda} での成分が `δ`{.Agda} の `i`{.Agda} での成分に等しいことをいう。このとき `δ`{.Agda} は `ρ`{.Agda} に沿って `γ`{.Agda} と一致するという。各等式は台 `S`{.Agda} のパス、すなわち Agda における元の等しさであり、構造自身の等号関係ではない。
<!--/-->

```agda
  Agrees : ∀ {n m} → (Fin n → Fin m) → Vec S m → Vec S n → Type ℓ
  Agrees ρ γ δ = ∀ i → lookup (ρ i) γ ≡ lookup i δ
```

<!--en-->
**Theorem** (`⊨-rename`{.Agda}) For a map `ρ`{.Agda}, a formula `φ : Formula K n`{.Agda}, and environments `γ`{.Agda} and `δ`{.Agda} such that `δ`{.Agda} agrees with `γ`{.Agda} along `ρ`{.Agda}, the renamed formula has at `γ`{.Agda} the truth value that `φ`{.Agda} has at `δ`{.Agda}. The conclusion is a path in `Ω`{.Agda}: the truth values themselves are equal.
<!--zh-->
**定理** (`⊨-rename`{.Agda}) 给定映射 `ρ`{.Agda}、公式 `φ : Formula K n`{.Agda}，以及沿 `ρ`{.Agda} 相符的环境 `γ`{.Agda} 与 `δ`{.Agda}，改名后的公式在 `γ`{.Agda} 处的真值等于 `φ`{.Agda} 在 `δ`{.Agda} 处的真值。结论是 `Ω`{.Agda} 中的路径：相等的是真值本身。
<!--ja-->
**定理** (`⊨-rename`{.Agda}) 写像 `ρ`{.Agda}、論理式 `φ : Formula K n`{.Agda}、そして `ρ`{.Agda} に沿って一致する環境 `γ`{.Agda} と `δ`{.Agda} に対し、改名した論理式の `γ`{.Agda} での真理値は、`φ`{.Agda} の `δ`{.Agda} での真理値に等しい。結論は `Ω`{.Agda} のパスであり、等しいのは真理値そのものである。
<!--/-->

```agda
  ⊨-rename : ∀ {n m} (ρ : Fin n → Fin m) (φ : Formula K n)
             (γ : Vec S m) (δ : Vec S n) → Agrees ρ γ δ
           → (γ ⊨ renameFo ρ φ) ≡ (δ ⊨ φ)
```

<!--en-->
**Proof** Let `ρ`{.Agda}, `φ`{.Agda}, `γ`{.Agda}, `δ`{.Agda} and the agreement `ag`{.Agda} be given. By definition `renameFo ρ φ`{.Agda} is `φ ⟪ ren ρ ⟫`{.Agda}, so the goal is a path from `γ ⊨ φ ⟪ ren ρ ⟫`{.Agda} to `δ ⊨ φ`{.Agda}. We compose four paths. First, `A.agree`{.Agda} read backwards turns satisfaction at `γ`{.Agda} into the interpretation of `φ ⟪ ren ρ ⟫`{.Agda} at `A.look γ`{.Agda}. Second, the substitution lemma `HD.sub-lemma φ (ren ρ)`{.Agda}, applied at `A.look γ`{.Agda}, turns this into the interpretation of `φ`{.Agda} reindexed along `ren ρ`{.Agda}. By computation, that is the interpretation of `φ`{.Agda} at the environment sending each `i`{.Agda} to `lookup (ρ i) γ`{.Agda}. Third, `funExt ag`{.Agda} identifies this environment with `A.look δ`{.Agda}, which sends `i`{.Agda} to `lookup i δ`{.Agda}, and `cong HD.⟦ φ ⟧`{.Agda} carries the identification into the interpretation. Fourth, `A.agree φ δ`{.Agda} returns to satisfaction at `δ`{.Agda}. Thus the substitution lemma, read through satisfaction, already shows that renaming preserves truth values.
<!--zh-->
**证明** 设已给定 `ρ`{.Agda}、`φ`{.Agda}、`γ`{.Agda}、`δ`{.Agda} 与相符性 `ag`{.Agda}。按定义，`renameFo ρ φ`{.Agda} 就是 `φ ⟪ ren ρ ⟫`{.Agda}，所以目标是从 `γ ⊨ φ ⟪ ren ρ ⟫`{.Agda} 到 `δ ⊨ φ`{.Agda} 的路径。我们把四条路径接起来。第一，反向使用 `A.agree`{.Agda}，把 `γ`{.Agda} 处的满足关系变为 `φ ⟪ ren ρ ⟫`{.Agda} 的解释在 `A.look γ`{.Agda} 处的值。第二，代入引理 `HD.sub-lemma φ (ren ρ)`{.Agda} 在 `A.look γ`{.Agda} 处取值，把它变为 `φ`{.Agda} 沿 `ren ρ`{.Agda} 重新索引后的解释；按计算，这就是 `φ`{.Agda} 的解释在「把 `i`{.Agda} 送到 `lookup (ρ i) γ`{.Agda}」的环境处的值。第三，`funExt ag`{.Agda} 把这个环境等同于把 `i`{.Agda} 送到 `lookup i δ`{.Agda} 的环境 `A.look δ`{.Agda}，`cong HD.⟦ φ ⟧`{.Agda} 再把这一等同带进解释。第四，`A.agree φ δ`{.Agda} 回到 `δ`{.Agda} 处的满足关系。因此，代入引理经由满足关系读出，就已证明改名保持真值。
<!--ja-->
**証明** `ρ`{.Agda}、`φ`{.Agda}、`γ`{.Agda}、`δ`{.Agda} と一致 `ag`{.Agda} が与えられたとする。定義により `renameFo ρ φ`{.Agda} は `φ ⟪ ren ρ ⟫`{.Agda} なので、ゴールは `γ ⊨ φ ⟪ ren ρ ⟫`{.Agda} から `δ ⊨ φ`{.Agda} へのパスである。四つのパスをつなぐ。第一に、`A.agree`{.Agda} を逆向きに使い、`γ`{.Agda} での充足関係を、`φ ⟪ ren ρ ⟫`{.Agda} の解釈の `A.look γ`{.Agda} での値に変える。第二に、代入補題 `HD.sub-lemma φ (ren ρ)`{.Agda} を `A.look γ`{.Agda} で適用し、これを `φ`{.Agda} を `ren ρ`{.Agda} に沿って再添字付けした解釈に変える。計算により、これは `i`{.Agda} を `lookup (ρ i) γ`{.Agda} へ送る環境での `φ`{.Agda} の解釈の値である。第三に、`funExt ag`{.Agda} がこの環境を、`i`{.Agda} を `lookup i δ`{.Agda} へ送る環境 `A.look δ`{.Agda} と同一視し、`cong HD.⟦ φ ⟧`{.Agda} がその同一視を解釈の中へ運ぶ。第四に、`A.agree φ δ`{.Agda} が `δ`{.Agda} での充足関係へ戻る。したがって、代入補題を充足関係を通して読むだけで、改名が真理値を保つことが示される。
<!--/-->

```agda
  ⊨-rename ρ φ γ δ ag =
      sym (A.agree (φ ⟪ ren ρ ⟫) γ)
    ∙ cong (λ h → h (A.look γ)) (HD.sub-lemma φ (ren ρ))
    ∙ cong HD.⟦ φ ⟧ (funExt ag)
    ∙ A.agree φ δ
```

<!--en-->
**Corollary** (`⊨-skip`{.Agda}) For a formula `φ : Formula K 2`{.Agda}, elements `x`{.Agda}, `y`{.Agda} and `z`{.Agda} of `S`{.Agda}, and a vector `γ`{.Agda}, the formula renamed along `skip`{.Agda} has at the long environment `x ∷ y ∷ z ∷ γ`{.Agda} the truth value that `φ`{.Agda} has at `x ∷ z ∷ []`{.Agda}. The skipped entry `y`{.Agda} and the tail `γ`{.Agda} play no part.
<!--zh-->
**推论** (`⊨-skip`{.Agda}) 给定公式 `φ : Formula K 2`{.Agda}、`S`{.Agda} 的元素 `x`{.Agda}、`y`{.Agda}、`z`{.Agda} 与向量 `γ`{.Agda}，沿 `skip`{.Agda} 改名后的公式在长环境 `x ∷ y ∷ z ∷ γ`{.Agda} 处的真值，等于 `φ`{.Agda} 在 `x ∷ z ∷ []`{.Agda} 处的真值。被跳过的分量 `y`{.Agda} 与尾部 `γ`{.Agda} 不起作用。
<!--ja-->
**系** (`⊨-skip`{.Agda}) 論理式 `φ : Formula K 2`{.Agda}、`S`{.Agda} の元 `x`{.Agda}、`y`{.Agda}、`z`{.Agda}、ベクトル `γ`{.Agda} に対し、`skip`{.Agda} に沿って改名した論理式の長い環境 `x ∷ y ∷ z ∷ γ`{.Agda} での真理値は、`φ`{.Agda} の `x ∷ z ∷ []`{.Agda} での真理値に等しい。飛ばされる成分 `y`{.Agda} と末尾 `γ`{.Agda} は関わらない。
<!--/-->

```agda
  ⊨-skip : ∀ {n} (φ : Formula K 2) (x y z : S) (γ : Vec S n)
         → ((x ∷ y ∷ z ∷ γ) ⊨ renameFo skip φ) ≡ ((x ∷ z ∷ []) ⊨ φ)
```

<!--en-->
In the figure, the upper box holds the two variable positions of `φ`{.Agda}, and the lower box the first positions of the long context. Beside each position stands its entry: `x`{.Agda} and `z`{.Agda} in the short environment, `x`{.Agda}, `y`{.Agda} and `z`{.Agda} in the long one, followed by the tail `γ`{.Agda}. The arrows are `skip`{.Agda}. Each arrow joins two positions with the same entry, and position one of the long context, which holds `y`{.Agda}, receives no arrow.
<!--zh-->
图中的上方方框是 `φ`{.Agda} 的两个变元位置，下方方框是长语境的前几个位置。每个位置旁标出它的分量：短环境中是 `x`{.Agda} 与 `z`{.Agda}，长环境中是 `x`{.Agda}、`y`{.Agda}、`z`{.Agda}，其后是尾部 `γ`{.Agda}。箭头表示 `skip`{.Agda}。每支箭头连接分量相同的两个位置；长语境的一号位置存放 `y`{.Agda}，没有箭头指向它。
<!--ja-->
図中の上の枠は `φ`{.Agda} の二つの変数位置、下の枠は長い文脈の最初のいくつかの位置である。各位置の横にはその成分を記す。短い環境では `x`{.Agda} と `z`{.Agda}、長い環境では `x`{.Agda}、`y`{.Agda}、`z`{.Agda} で、その後に末尾 `γ`{.Agda} が続く。矢印は `skip`{.Agda} である。各矢印は同じ成分をもつ二つの位置を結び、`y`{.Agda} を収める長い文脈の位置 1 にはどの矢印も届かない。
<!--/-->

<figure class="book-diagram path-figure" id="fig-skip-renaming" aria-describedby="fig-skip-renaming-caption">
<div class="diagram-framed">
<div class="path-stage diagram-compact-stage" style="aspect-ratio:420/320">
<svg viewBox="0 0 420 320" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="15" y="15" width="390" height="90"/>
<rect class="diagram-space-shape" x="15" y="195" width="390" height="110"/>
<path class="diagram-map-line" d="M90 78 L90 222"/>
<path class="diagram-map-tip" d="M86 215 L90 222 L94 215"/>
<path class="diagram-map-line" d="M290 78 L290 222"/>
<path class="diagram-map-tip" d="M286 215 L290 222 L294 215"/>
<circle class="diagram-point" cx="90" cy="74" r="4"/>
<circle class="diagram-point" cx="290" cy="74" r="4"/>
<circle class="diagram-point" cx="90" cy="226" r="4"/>
<circle class="diagram-point" cx="190" cy="226" r="4"/>
<circle class="diagram-point" cx="290" cy="226" r="4"/>
</svg>
<span class="path-label" style="left:50%;top:10.31%">$\operatorname{Fin}(2)$</span>
<span class="path-label" style="left:21.43%;top:16.25%">$0$</span>
<span class="path-label" style="left:69.05%;top:16.25%">$1$</span>
<span class="path-label" style="left:25.71%;top:23.13%">$x$</span>
<span class="path-label" style="left:73.33%;top:23.13%">$z$</span>
<span class="path-label" style="left:45.24%;top:46.88%">$\mathsf{skip}$</span>
<span class="path-label" style="left:25.71%;top:70.63%">$x$</span>
<span class="path-label" style="left:49.52%;top:70.63%">$y$</span>
<span class="path-label" style="left:73.33%;top:70.63%">$z$</span>
<span class="path-label" style="left:86.9%;top:70.63%">$\gamma$</span>
<span class="path-label" style="left:21.43%;top:78.75%">$0$</span>
<span class="path-label" style="left:45.24%;top:78.75%">$1$</span>
<span class="path-label" style="left:69.05%;top:78.75%">$2$</span>
<span class="path-label" style="left:50%;top:89.06%">$\operatorname{Fin}(n+3)$</span>
</div>

$$\mathsf{lookup}\;(\mathsf{skip}\;i)\;(x ∷ y ∷ z ∷ \gamma) = \mathsf{lookup}\;i\;(x ∷ z ∷ [])$$

</div>
<figcaption id="fig-skip-renaming-caption">
<!--en-->
`skip`{.Agda} keeps position zero and moves position one to position two, so the entry `y`{.Agda} at the skipped position is never read
<!--zh-->
`skip`{.Agda} 保持零号位置，把一号位置移到二号位置，所以被跳过的位置上的分量 `y`{.Agda} 从不被读取
<!--ja-->
`skip`{.Agda} は位置 0 を保ち、位置 1 を位置 2 へ移すので、飛ばされた位置の成分 `y`{.Agda} は読まれない
<!--/-->
</figcaption>
</figure>

<!--en-->
**Proof** Apply `⊨-rename`{.Agda} at `skip`{.Agda}. It remains to give the agreement `ag`{.Agda}, one path for each position of `φ`{.Agda}. Position zero of the long environment holds `x`{.Agda} and position two holds `z`{.Agda}, the two entries of the short environment, so both paths are `refl`{.Agda}.
<!--zh-->
**证明** 在 `skip`{.Agda} 处应用 `⊨-rename`{.Agda}。剩下要给出相符性 `ag`{.Agda}，即对 `φ`{.Agda} 的每个位置各给一条路径。长环境的零号位置存放 `x`{.Agda}，二号位置存放 `z`{.Agda}，正是短环境的两个分量，所以两条路径都是 `refl`{.Agda}。
<!--ja-->
**証明** `skip`{.Agda} で `⊨-rename`{.Agda} を適用する。残るのは一致 `ag`{.Agda}、すなわち `φ`{.Agda} の各位置に一つずつのパスである。長い環境の位置 0 には `x`{.Agda}、位置 2 には `z`{.Agda} があり、これらは短い環境の二つの成分なので、どちらのパスも `refl`{.Agda} である。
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

`ren`{.Agda} turns a map of variable positions into a substitution that assigns only variables, and `renameTm`{.Agda} and `renameFo`{.Agda} apply it to terms and formulas; `skip`{.Agda} keeps position zero of a context of two variables and moves position one to position two. For any structure, truth-value object and constant interpretation, `Agrees`{.Agda} says that two environments give each variable the same value along a renaming, and `⊨-rename`{.Agda} shows that the renamed formula then has the truth value of the original. `⊨-skip`{.Agda} is the case of `skip`{.Agda}, where the agreement holds by computation. Thus renaming preserves what a formula says, and the proof needs no induction of its own: the substitution lemma, read through satisfaction, already contains it. The next chapter asks the same question for mapping constants.
<!--zh-->
## 小结

`ren`{.Agda} 把变元位置之间的映射变为只指派变元的代入，`renameTm`{.Agda} 与 `renameFo`{.Agda} 把它作用于词项与公式；`skip`{.Agda} 保持两变元语境的零号位置，把一号位置移到二号位置。对任何结构、真值对象与常元解释，`Agrees`{.Agda} 说两个环境沿一个改名给每个变元相同的值，`⊨-rename`{.Agda} 表明此时改名后的公式取原公式的真值。`⊨-skip`{.Agda} 是 `skip`{.Agda} 的情形，其中相符性按计算成立。因此，改名保持公式所说的内容，而证明无需另作归纳：代入引理经由满足关系读出，就已包含这一结论。下一章对常元映射提出同样的问题。
<!--ja-->
## まとめ

`ren`{.Agda} は変数位置の写像を、変数だけを割り当てる代入に変え、`renameTm`{.Agda} と `renameFo`{.Agda} がそれを項と論理式に適用する。`skip`{.Agda} は変数が二つの文脈の位置 0 を保ち、位置 1 を位置 2 へ移す。どの構造、真理値対象、定数解釈についても、`Agrees`{.Agda} は二つの環境が改名に沿って各変数に同じ値を与えることを述べ、`⊨-rename`{.Agda} はそのとき改名した論理式が元の論理式の真理値をもつことを示す。`⊨-skip`{.Agda} は `skip`{.Agda} の場合であり、一致は計算で成り立つ。したがって改名は論理式の述べる内容を保ち、その証明に独自の帰納法は要らない。代入補題を充足関係を通して読めば、すでにこの結論が得られる。次章では、定数の写像について同じ問いを立てる。
<!--/-->
