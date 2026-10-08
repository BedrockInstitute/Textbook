```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Graphs of recursive definitions
<!--zh-->
# 递归定义的图
<!--ja-->
# 再帰的定義のグラフ
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter turns the value relation of a recursion into a set. For a `Recursion`{.Agda}, the module `Graph`{.Agda} collects the ordered pairs of an input and its value into the set `F`{.Agda} (`F-in`{.Agda}, `F-out`{.Agda}), and recovers the coordinates of a pair from membership in it (`pair-out`{.Agda}), so that `F`{.Agda} is a function on the original domain. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把递归的取值关系转化为集合。对 `Recursion`{.Agda}，模块 `Graph`{.Agda} 把输入与其值构成的有序对收集为集合 `F`{.Agda}(`F-in`{.Agda}、`F-out`{.Agda})，并由属于该集合恢复有序对的两个坐标 (`pair-out`{.Agda})，从而 `F`{.Agda} 是原论域上的函数。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は再帰の値の関係を集合に変える。`Recursion`{.Agda} に対して、モジュール `Graph`{.Agda} は入力とその値の順序対を集合 `F`{.Agda} に集め (`F-in`{.Agda}、`F-out`{.Agda})、その集合への所属から順序対の座標を復元し (`pair-out`{.Agda})、こうして `F`{.Agda} は元の論域上の関数になる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Recursion.Graph {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯; sepSheaf )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; _∧̇_; ∃̇_ )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; sep; trunc; 𝒮ᵥ )
open import V.Coding {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( pr; pr-inj )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; isL; isL-trans; isSheafL )
open import L.Recursion {ℓ} Ω♯⁺r using ( Recursion; module Of )
open import L.Coding.Model {ℓ} Ω♯⁺r
  using ( prAtL; prAtL-adequate; prʟ; prʟ-fst; svAt; svAt-in; domAt; domAt-intro )
```

<!--en-->
## Reading formulas in the constructible universe

A recursion in the constructible universe gives a unique value at every point of an internal domain, but a value relation is not yet a set. In set theory a function is its graph, the set of ordered pairs of an input with its output, and this chapter builds that set from a recursion and checks that it behaves as the function should. The value relation of a recursion is a formula in two variables, with the value in position zero and the input in position one. It is read by satisfaction in the constructible universe: the elements of `S`{.Agda} are constructible sets, the module `AbsL`{.Agda} supplies the satisfaction relation `_⊨_`{.Agda} whose values are null propositions, and `Ren`{.Agda} supplies the renaming theorem, which lets a formula be moved under a new quantifier.
<!--zh-->
## 在可构造宇宙中读取公式

可构造宇宙中的递归在内部论域的每一点给出唯一取值，但取值关系还不是集合。集合论中的函数就是它的图，即输入与其输出的有序对所成的集合；本章从递归构造这个集合，并检验它具有函数应有的性质。递归的取值关系是一条含两个变元的公式，取值位于零号变元位置，输入位于一号变元位置，它在可构造宇宙中通过满足关系读出：`S`{.Agda} 的元素是可构造集合，模块 `AbsL`{.Agda} 提供满足关系 `_⊨_`{.Agda}，其值是零化命题，`Ren`{.Agda} 则提供改名定理，使公式可以移到新的量词之下。
<!--ja-->
## 構成可能宇宙で論理式を読む

構成可能宇宙の再帰は内部の論域の各点で一意な値を与えるが、値の関係はまだ集合ではない。集合論では関数はそのグラフ、すなわち入力とその出力の順序対の集合であり、本章は再帰からこの集合を作り、それが関数に期待される性質をもつことを確かめる。再帰の値の関係は二つの変数をもつ論理式で、値が変数位置 0、入力が変数位置 1 にある。それは構成可能宇宙で充足関係によって読まれる。`S`{.Agda} の要素は構成可能集合であり、モジュール `AbsL`{.Agda} は値が零化命題である充足関係 `_⊨_`{.Agda} を与え、`Ren`{.Agda} は論理式を新しい量化子の下へ移すための改名定理を与える。
<!--/-->

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
module Ren = Sat 𝒮ʟ id using ( Agrees; ⊨-rename )
```

<!--en-->
## A formula for ordered pairs

Replacement needs a formula, and the formula for the graph relates a candidate member `e`{.Agda} to an input `p`{.Agda}: it says that `e`{.Agda} is the ordered pair of `p`{.Agda} with some value `z`{.Agda} that satisfies the value relation at `p`{.Agda}. The module `PairFo`{.Agda} builds this formula from an arbitrary two-variable formula `φ`{.Agda}, with the value in position zero and the input in position one. It then proves both directions of the formula's meaning, so that later arguments never unfold its definition.
<!--zh-->
## 有序对的公式

替换需要一条公式，而图所对应的公式把候选成员 `e`{.Agda} 与输入 `p`{.Agda} 联系起来：它说 `e`{.Agda} 是 `p`{.Agda} 与某个取值 `z`{.Agda} 的有序对，并且 `z`{.Agda} 在 `p`{.Agda} 处满足取值关系。模块 `PairFo`{.Agda} 由任意一条含两个变元的公式 `φ`{.Agda} 构造这条公式，其中取值位于零号变元位置，输入位于一号变元位置。随后对它的含义证明两个方向，使后文不必展开它的定义。
<!--ja-->
## 順序対の論理式

置換には論理式が必要であり、グラフに対応する論理式は、候補の要素 `e`{.Agda} を入力 `p`{.Agda} に結びつける。それは、`e`{.Agda} が `p`{.Agda} と、`p`{.Agda} で値の関係を満たすある値 `z`{.Agda} との順序対であることを述べる。モジュール `PairFo`{.Agda} は、任意の二変数の論理式 `φ`{.Agda} からこの論理式を作る。値は変数位置 0、入力は変数位置 1 にある。続いてこの論理式の意味を両方向に証明し、以後の議論が定義を展開しなくて済むようにする。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PairFo (φ : Formula S 2) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`ρ`{.Agda}) Under the existential quantifier of the new formula the context has three variables: the bound witness `z`{.Agda}, the candidate `e`{.Agda} and the input `p`{.Agda}. The witness plays the part of the value, so `φ`{.Agda} must still read the value from position zero, and it finds its input at position two. The map `ρ`{.Agda} records this move of the two variable positions of `φ`{.Agda}.
<!--zh-->
**构造** (`ρ`{.Agda}) 在新公式的存在量词之下，语境有三个变元：被约束的见证 `z`{.Agda}、候选成员 `e`{.Agda} 和输入 `p`{.Agda}。见证扮演取值的角色，所以 `φ`{.Agda} 仍从零号位置读取取值，而它的输入在二号位置。映射 `ρ`{.Agda} 记录 `φ`{.Agda} 的两个变元位置的这一移动。
<!--ja-->
**構成** (`ρ`{.Agda}) 新しい論理式の存在量化子の下では、文脈は三つの変数、すなわち束縛された証人 `z`{.Agda}、候補 `e`{.Agda}、入力 `p`{.Agda} をもつ。証人が値の役を担うので、`φ`{.Agda} は値を位置 0 から読み続け、入力は位置 2 に見つかる。写像 `ρ`{.Agda} は、`φ`{.Agda} の二つの変数位置のこの移動を記録する。
<!--/-->

```agda
  ρ : Fin 2 → Fin 3
  ρ zero       = zero
  ρ (suc zero) = suc (suc zero)
```

<!--en-->
**Construction** (`pairFo`{.Agda}) The formula binds a witness `z`{.Agda} by an existential quantifier. Its body conjoins two conditions: the pair atom `prAtL`{.Agda}, which says that the candidate in position one is the ordered pair of the input in position two with the witness in position zero, and the renamed formula `renameFo ρ φ`{.Agda}, which says that the witness satisfies `φ`{.Agda} at the input. The definition is opaque, so outside this block the formula is known only through the characterization proved below.
<!--zh-->
**构造** (`pairFo`{.Agda}) 这条公式用存在量词约束一个见证 `z`{.Agda}。它的主体合取两个条件：对原子 `prAtL`{.Agda} 说一号位置的候选成员是二号位置的输入与零号位置的见证所成的有序对；改名后的公式 `renameFo ρ φ`{.Agda} 说见证在该输入处满足 `φ`{.Agda}。该定义是不透明的，所以在这个块之外，这条公式只通过下面证明的刻画被认识。
<!--ja-->
**構成** (`pairFo`{.Agda}) この論理式は存在量化子で証人 `z`{.Agda} を束縛する。本体は二つの条件の連言である。一つは対原子 `prAtL`{.Agda} で、位置 1 の候補が、位置 2 の入力と位置 0 の証人の順序対であることを述べる。もう一つは改名された論理式 `renameFo ρ φ`{.Agda} で、証人が入力で `φ`{.Agda} を満たすことを述べる。定義は不透明なので、このブロックの外では、論理式は以下で証明する特徴づけを通してのみ知られる。
<!--/-->

```agda
  opaque
    pairFo : Formula S 2
    pairFo = ∃̇ (prAtL (suc zero) (suc (suc zero)) zero ∧̇ renameFo ρ φ)
```

<!--en-->
Three auxiliary facts translate satisfaction in the three-variable context back to the two-variable one. The first says that the environment `(z ∷ e ∷ p ∷ [])`{.Agda} agrees with `(z ∷ p ∷ [])`{.Agda} along `ρ`{.Agda}: position zero holds `z`{.Agda} in both, and the input `p`{.Agda}, which sits at position one of the short environment, is found at position two of the long one. Both cases hold by computation.
<!--zh-->
下面三个辅助事实把三变元语境中的满足关系翻译回两变元语境。第一个事实说，环境 `(z ∷ e ∷ p ∷ [])`{.Agda} 沿 `ρ`{.Agda} 与 `(z ∷ p ∷ [])`{.Agda} 相符：零号位置在两者中都是 `z`{.Agda}，位于短环境一号位置的输入 `p`{.Agda}，在长环境中处于二号位置。两种情形都按计算成立。
<!--ja-->
三つの補助的な事実が、三変数の文脈での充足を二変数の文脈へ翻訳する。第一は、環境 `(z ∷ e ∷ p ∷ [])`{.Agda} が `ρ`{.Agda} に沿って `(z ∷ p ∷ [])`{.Agda} と一致することである。位置 0 はどちらでも `z`{.Agda} であり、短い環境の位置 1 にある入力 `p`{.Agda} は、長い環境では位置 2 に見つかる。どちらの場合も計算によって成り立つ。
<!--/-->

```agda
    private
      ag : (z e p : S) → Ren.Agrees ρ (z ∷ e ∷ p ∷ []) (z ∷ p ∷ [])
      ag z e p zero       = refl
      ag z e p (suc zero) = refl
```

<!--en-->
The second fact is the adequacy of the pair atom. By `prAtL-adequate`{.Agda}, satisfaction of the atom in the long environment is the proposition that the underlying set of `e`{.Agda} is the ordered pair `pr (p .fst) (z .fst)`{.Agda}. Applying `⟨_⟩♯`{.Agda} to this equality of truth values gives an equality of the underlying types.
<!--zh-->
第二个事实是对原子的充分性。由 `prAtL-adequate`{.Agda}，该原子在长环境中的满足关系，就是 `e`{.Agda} 的[底层]{.gloss}集合等于有序对 `pr (p .fst) (z .fst)`{.Agda} 这一命题。对这个真值之间的等式作用 `⟨_⟩♯`{.Agda}，便得到底层类型之间的等式。
<!--ja-->
第二は対原子の妥当性である。`prAtL-adequate`{.Agda} により、長い環境でのこの原子の充足は、`e`{.Agda} の基礎集合が順序対 `pr (p .fst) (z .fst)`{.Agda} に等しいという命題である。この真理値の間の等式に `⟨_⟩♯`{.Agda} を適用すると、基礎型の間の等式が得られる。
<!--/-->

```agda
      at : (z e p : S)
         → ⟨ (z ∷ e ∷ p ∷ []) ⊨ prAtL (suc zero) (suc (suc zero)) zero ⟩♯
         ≡ (e .fst ≡ pr (p .fst) (z .fst))
      at z e p = cong ⟨_⟩♯ (prAtL-adequate (suc zero) (suc (suc zero)) zero (z ∷ e ∷ p ∷ []))
```

<!--en-->
The third fact applies the renaming theorem `Ren.⊨-rename`{.Agda}. Because the two environments agree along `ρ`{.Agda}, satisfaction of `renameFo ρ φ`{.Agda} in the long environment equals satisfaction of `φ`{.Agda} in `(z ∷ p ∷ [])`{.Agda}, again as an equality of underlying types.
<!--zh-->
第三个事实应用改名定理 `Ren.⊨-rename`{.Agda}。由于两个环境沿 `ρ`{.Agda} 相符，`renameFo ρ φ`{.Agda} 在长环境中的满足关系等于 `φ`{.Agda} 在 `(z ∷ p ∷ [])`{.Agda} 中的满足关系，同样是底层类型之间的等式。
<!--ja-->
第三は改名定理 `Ren.⊨-rename`{.Agda} の適用である。二つの環境が `ρ`{.Agda} に沿って一致するので、`renameFo ρ φ`{.Agda} の長い環境での充足は `φ`{.Agda} の `(z ∷ p ∷ [])`{.Agda} での充足に等しく、これも基礎型の間の等式である。
<!--/-->

```agda
      gr : (z e p : S)
         → ⟨ (z ∷ e ∷ p ∷ []) ⊨ renameFo ρ φ ⟩♯ ≡ ⟨ (z ∷ p ∷ []) ⊨ φ ⟩♯
      gr z e p = cong ⟨_⟩♯ (Ren.⊨-rename ρ φ (z ∷ e ∷ p ∷ []) (z ∷ p ∷ []) (ag z e p))
```

<!--en-->
**Lemma** (`pair-out`{.Agda}) If `e`{.Agda} satisfies `pairFo`{.Agda} at the input `p`{.Agda}, then there is a witness `z`{.Agda} such that `e`{.Agda} is the ordered pair of `p`{.Agda} and `z`{.Agda}, and `z`{.Agda} satisfies `φ`{.Agda} at `p`{.Agda}. The conclusion is a sheaf existential: the formula supplies a witness in this weak sense and does not choose one.
<!--zh-->
**引理** (`pair-out`{.Agda}) 若 `e`{.Agda} 在输入 `p`{.Agda} 处满足 `pairFo`{.Agda}，则存在见证 `z`{.Agda}，使 `e`{.Agda} 是 `p`{.Agda} 与 `z`{.Agda} 的有序对，并且 `z`{.Agda} 在 `p`{.Agda} 处满足 `φ`{.Agda}。结论是层化存在量化：公式在这一较弱的意义上提供见证，并不选定某个见证。
<!--ja-->
**補題** (`pair-out`{.Agda}) `e`{.Agda} が入力 `p`{.Agda} で `pairFo`{.Agda} を満たすなら、証人 `z`{.Agda} が存在して、`e`{.Agda} は `p`{.Agda} と `z`{.Agda} の順序対であり、`z`{.Agda} は `p`{.Agda} で `φ`{.Agda} を満たす。結論は層化存在量化である。論理式はこの弱い意味で証人を与えるのであって、一つを選ぶのではない。
<!--/-->

```agda
    pair-out : (e p : S) → ⟨ (e ∷ p ∷ []) ⊨ pairFo ⟩♯
             → ∥ Σ[ z ∶ S ] ((e .fst ≡ pr (p .fst) (z .fst)) × ⟨ (z ∷ p ∷ []) ⊨ φ ⟩♯) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The satisfaction of an existential quantifier is itself a sheaf existential, so `map♯`{.Agda} applies a function to its witness. Given the witness `t`{.Agda}, we keep its first component as `z`{.Agda} and move the two facts about it across: the pair equation along `at`{.Agda} and the satisfaction of `φ`{.Agda} along `gr`{.Agda}, both by `transport`{.Agda}.
<!--zh-->
**证明** 存在量词的满足关系本身就是层化存在量化，所以 `map♯`{.Agda} 可以把函数作用于它的见证。给定见证 `t`{.Agda}，保留它的第一分量作为 `z`{.Agda}，再把关于它的两个事实搬运过去：有序对的等式沿 `at`{.Agda}，`φ`{.Agda} 的满足关系沿 `gr`{.Agda}，都用 `transport`{.Agda}。
<!--ja-->
**証明** 存在量化子の充足はそれ自体が層化存在量化なので、`map♯`{.Agda} によりその証人に関数を適用できる。証人 `t`{.Agda} が与えられたら、その第一成分を `z`{.Agda} として保ち、それに関する二つの事実を移す。順序対の等式は `at`{.Agda} に沿って、`φ`{.Agda} の充足は `gr`{.Agda} に沿って、いずれも `transport`{.Agda} で移す。
<!--/-->

```agda
    pair-out e p = map♯ (λ t →
      t .fst , (transport (at (t .fst) e p) (t .snd .fst) , transport (gr (t .fst) e p) (t .snd .snd)))
```

<!--en-->
**Lemma** (`pair-in`{.Agda}) Conversely, if `e`{.Agda} is the ordered pair of `p`{.Agda} and `z`{.Agda}, and `z`{.Agda} satisfies `φ`{.Agda} at `p`{.Agda}, then `e`{.Agda} satisfies `pairFo`{.Agda} at `p`{.Agda}.
<!--zh-->
**引理** (`pair-in`{.Agda}) 反过来，若 `e`{.Agda} 是 `p`{.Agda} 与 `z`{.Agda} 的有序对，并且 `z`{.Agda} 在 `p`{.Agda} 处满足 `φ`{.Agda}，则 `e`{.Agda} 在 `p`{.Agda} 处满足 `pairFo`{.Agda}。
<!--ja-->
**補題** (`pair-in`{.Agda}) 逆に、`e`{.Agda} が `p`{.Agda} と `z`{.Agda} の順序対であり、`z`{.Agda} が `p`{.Agda} で `φ`{.Agda} を満たすなら、`e`{.Agda} は `p`{.Agda} で `pairFo`{.Agda} を満たす。
<!--/-->

```agda
    pair-in : (e p z : S) → e .fst ≡ pr (p .fst) (z .fst) → ⟨ (z ∷ p ∷ []) ⊨ φ ⟩♯
            → ⟨ (e ∷ p ∷ []) ⊨ pairFo ⟩♯
```

<!--en-->
**Proof** The given `z`{.Agda} is itself the witness, packaged by `∣_∣♯`{.Agda}. The pair equation and the satisfaction of `φ`{.Agda} are transported backwards along `at`{.Agda} and `gr`{.Agda}, which turns the hypotheses into the two conjuncts of the body.
<!--zh-->
**证明** 给定的 `z`{.Agda} 本身就是见证，用 `∣_∣♯`{.Agda} 包装。有序对的等式和 `φ`{.Agda} 的满足关系沿 `at`{.Agda} 与 `gr`{.Agda} 反向搬运，把假设变成主体的两个合取项。
<!--ja-->
**証明** 与えられた `z`{.Agda} 自身が証人であり、`∣_∣♯`{.Agda} で包む。順序対の等式と `φ`{.Agda} の充足を `at`{.Agda} と `gr`{.Agda} に沿って逆向きに移すと、仮定が本体の二つの連言項になる。
<!--/-->

```agda
    pair-in e p z q h = ∣ z , (transport (sym (at z e p)) q , transport (sym (gr z e p)) h) ∣♯
```

</div>
</details>

<!--en-->
## A recursion and its pairs

From now on `R₀`{.Agda} is a fixed recursion: a domain `dom`{.Agda}, a value relation `graph`{.Agda} and a proof `funct`{.Agda} that every input in the domain has exactly one value. Applying `PairFo`{.Agda} to `graph`{.Agda} gives a second recursion `R`{.Agda} on the same domain, whose value at `x`{.Agda} is the ordered pair of `x`{.Agda} with its value under `R₀`{.Agda}. Replacement applied to `R`{.Agda} collects these pairs into a set `F`{.Agda}. The rest of the module shows that `F`{.Agda} contains the pairs of `R₀`{.Agda} and nothing else, and that `F`{.Agda} is a function with domain `dom`{.Agda}.
<!--zh-->
## 递归与它的有序对

此后 `R₀`{.Agda} 是一个固定的递归：一个论域 `dom`{.Agda}、一条取值关系 `graph`{.Agda}，以及一个证明 `funct`{.Agda}，说明论域中每个输入恰有一个取值。把 `PairFo`{.Agda} 作用于 `graph`{.Agda}，得到同一论域上的第二个递归 `R`{.Agda}，它在 `x`{.Agda} 处的取值是 `x`{.Agda} 与它在 `R₀`{.Agda} 下的取值所成的有序对。对 `R`{.Agda} 应用替换，就把这些有序对收集为集合 `F`{.Agda}。本模块余下的部分证明：`F`{.Agda} 含有 `R₀`{.Agda} 的那些有序对，且仅含这些；并且 `F`{.Agda} 是论域为 `dom`{.Agda} 的函数。
<!--ja-->
## 再帰とその順序対

以後 `R₀`{.Agda} は固定された再帰である。論域 `dom`{.Agda}、値の関係 `graph`{.Agda}、そして論域の各入力がちょうど一つの値をもつことの証明 `funct`{.Agda} からなる。`PairFo`{.Agda} を `graph`{.Agda} に適用すると、同じ論域上の第二の再帰 `R`{.Agda} が得られ、その `x`{.Agda} での値は `x`{.Agda} と `R₀`{.Agda} でのその値との順序対である。`R`{.Agda} に置換を適用すると、これらの順序対が集合 `F`{.Agda} に集められる。このモジュールの残りは、`F`{.Agda} が `R₀`{.Agda} の順序対を含み、それ以外を含まないこと、そして `F`{.Agda} が論域 `dom`{.Agda} をもつ関数であることを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Graph (R₀ : Recursion) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module `Of`{.Agda} exposes the data of a recursion together with its value function `val`{.Agda}, which takes the centre of the contractible type of values. We rename it `fn`{.Agda}. For an input `x`{.Agda} and a proof `m`{.Agda} that `x`{.Agda} lies in the domain, `fn x m`{.Agda} is the value of the recursion at `x`{.Agda}.
<!--zh-->
模块 `Of`{.Agda} 暴露递归的数据，以及它的取值函数 `val`{.Agda}，后者取值的可缩类型的中心。我们把它改名为 `fn`{.Agda}。对输入 `x`{.Agda} 和 `x`{.Agda} 属于论域的证明 `m`{.Agda}，`fn x m`{.Agda} 就是递归在 `x`{.Agda} 处的取值。
<!--ja-->
モジュール `Of`{.Agda} は再帰のデータと、値の可縮型の中心を取る値の関数 `val`{.Agda} を公開する。これを `fn`{.Agda} と改名する。入力 `x`{.Agda} と、`x`{.Agda} が論域に属することの証明 `m`{.Agda} に対して、`fn x m`{.Agda} は再帰の `x`{.Agda} での値である。
<!--/-->

```agda
  open Of R₀ public using ( dom; graph; funct ) renaming ( val to fn )
```

<!--en-->
**Definition** (`Mem`{.Agda}) The type `Mem x`{.Agda} says that `x`{.Agda} lies in the domain. It is the underlying type of the membership `x ∈ dom`{.Agda} in the hierarchy, and it lives one universe level above `ℓ`{.Agda}.
<!--zh-->
**定义** (`Mem`{.Agda}) 类型 `Mem x`{.Agda} 说 `x`{.Agda} 属于论域。它是[层级]{.term-ref #hierarchy}中成员关系 `x ∈ dom`{.Agda} 的底层类型，位于 `ℓ`{.Agda} 之上一个宇宙等级。
<!--ja-->
**定義** (`Mem`{.Agda}) 型 `Mem x`{.Agda} は `x`{.Agda} が論域に属することを述べる。これは階層での所属 `x ∈ dom`{.Agda} の基礎型であり、`ℓ`{.Agda} より一つ上の宇宙レベルにある。
<!--/-->

```agda
  Mem : S → Type (ℓ-suc ℓ)
  Mem x = x .fst ∈ᵗ dom .fst
```

<!--en-->
**Fact** (`isPropMem`{.Agda}) Membership is proposition-valued, so `Mem x`{.Agda} is a proposition and any two proofs that `x`{.Agda} lies in the domain are equal. This is what lets `fn x m`{.Agda} ignore which proof `m`{.Agda} was used.
<!--zh-->
**事实** (`isPropMem`{.Agda}) 成员关系取值于命题，因此 `Mem x`{.Agda} 是命题，`x`{.Agda} 属于论域的任意两个证明都相等。正因如此，`fn x m`{.Agda} 不依赖所用的证明 `m`{.Agda}。
<!--ja-->
**事実** (`isPropMem`{.Agda}) 所属は命題値なので、`Mem x`{.Agda} は命題であり、`x`{.Agda} が論域に属することの任意の二つの証明は等しい。このため `fn x m`{.Agda} はどの証明 `m`{.Agda} を使うかによらない。
<!--/-->

```agda
  isPropMem : (x : S) → isProp (Mem x)
  isPropMem x = (x .fst ∈ dom .fst) .fst .snd
```

<!--en-->
The contractibility proof `funct x m`{.Agda} has a centre and a contraction, and they give two facts about the original value relation. The centre says that `fn x m`{.Agda} satisfies `graph`{.Agda} in the environment `(fn x m ∷ x ∷ [])`{.Agda}; this is `defines`{.Agda}.
<!--zh-->
可缩性证明 `funct x m`{.Agda} 有一个中心和一个收缩，它们给出关于原取值关系的两个事实。中心说明 `fn x m`{.Agda} 在环境 `(fn x m ∷ x ∷ [])`{.Agda} 中满足 `graph`{.Agda}，这就是 `defines`{.Agda}。
<!--ja-->
可縮性の証明 `funct x m`{.Agda} は中心と収縮をもち、それらがもとの値の関係についての二つの事実を与える。中心は、`fn x m`{.Agda} が環境 `(fn x m ∷ x ∷ [])`{.Agda} で `graph`{.Agda} を満たすことを述べる。これが `defines`{.Agda} である。
<!--/-->

```agda
  private
    defines : (x : S) (m : Mem x) → ⟨ (fn x m ∷ x ∷ []) ⊨ graph ⟩♯
    defines x m = funct x m .fst .snd
```

<!--en-->
The contraction says that every other `y`{.Agda} satisfying `graph`{.Agda} at `x`{.Agda} equals `fn x m`{.Agda}; this is `only`{.Agda}. We apply the contraction to the pair of `y`{.Agda} with its satisfaction proof and take first components.
<!--zh-->
收缩说明，在 `x`{.Agda} 处满足 `graph`{.Agda} 的其他任何 `y`{.Agda} 都等于 `fn x m`{.Agda}，这就是 `only`{.Agda}。我们把收缩作用于 `y`{.Agda} 与其满足关系证明所成的对，再取第一分量。
<!--ja-->
収縮は、`x`{.Agda} で `graph`{.Agda} を満たす他の任意の `y`{.Agda} が `fn x m`{.Agda} に等しいことを述べる。これが `only`{.Agda} である。`y`{.Agda} とその充足の証明の対に収縮を適用し、第一成分を取る。
<!--/-->

```agda
    only : (x : S) (m : Mem x) (y : S) → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → y ≡ fn x m
    only x m y h = sym (cong (λ p → p .fst) (funct x m .snd (y , h)))
```

<!--en-->
We specialize `PairFo`{.Agda} to `graph`{.Agda}. The submodule `Fo`{.Agda} names the pair formula `fo`{.Agda} and its two directions `out`{.Agda} and `into`{.Agda}.
<!--zh-->
我们把 `PairFo`{.Agda} 特化到 `graph`{.Agda}。子模块 `Fo`{.Agda} 把有序对公式命名为 `fo`{.Agda}，把它的两个方向命名为 `out`{.Agda} 与 `into`{.Agda}。
<!--ja-->
`PairFo`{.Agda} を `graph`{.Agda} に特殊化する。部分モジュール `Fo`{.Agda} は、順序対の論理式を `fo`{.Agda} と、その二つの向きを `out`{.Agda} と `into`{.Agda} と名づける。
<!--/-->

```agda
    module Fo = PairFo graph renaming ( pairFo to fo; pair-out to out; pair-in to into )
```

<!--en-->
Since any two proofs of `Mem x`{.Agda} are equal, the value does not depend on the proof: `fn-irr`{.Agda} follows from `isPropMem`{.Agda} by congruence.
<!--zh-->
由于 `Mem x`{.Agda} 的任意两个证明相等，取值不依赖于证明：`fn-irr`{.Agda} 由 `isPropMem`{.Agda} 经同余得到。
<!--ja-->
`Mem x`{.Agda} の任意の二つの証明は等しいので、値は証明によらない。`fn-irr`{.Agda} は `isPropMem`{.Agda} から合同によって得られる。
<!--/-->

```agda
    fn-irr : (x : S) (m m' : Mem x) → fn x m ≡ fn x m'
    fn-irr x m m' = cong (fn x) (isPropMem x m m')
```

<!--en-->
The pair of an input with its value is a constructible set, built by the pairing `prʟ`{.Agda} of the model. By `prʟ-fst`{.Agda} its underlying set is the ambient ordered pair `pr (x .fst) ((fn x m) .fst)`{.Agda}.
<!--zh-->
输入与其取值所成的有序对是可构造集合，由模型的配对 `prʟ`{.Agda} 构造。由 `prʟ-fst`{.Agda}，它的[底层]{.gloss}集合就是外围的有序对 `pr (x .fst) ((fn x m) .fst)`{.Agda}。
<!--ja-->
入力とその値の順序対は構成可能集合であり、モデルの対 `prʟ`{.Agda} で作る。`prʟ-fst`{.Agda} により、その基礎集合は周囲の順序対 `pr (x .fst) ((fn x m) .fst)`{.Agda} である。
<!--/-->

```agda
    pairOf : (x : S) → Mem x → S
    pairOf x m = prʟ x (fn x m)
```

<!--en-->
**Lemma** (`uniq`{.Agda}) If a candidate `p`{.Agda} satisfies the pair formula at `x`{.Agda}, then `p`{.Agda} is `pairOf x m`{.Agda}. This is the uniqueness half of the contractibility that the new recursion needs.
<!--zh-->
**引理** (`uniq`{.Agda}) 若候选成员 `p`{.Agda} 在 `x`{.Agda} 处满足有序对公式，则 `p`{.Agda} 就是 `pairOf x m`{.Agda}。这是新递归所需的可缩性中的唯一性一半。
<!--ja-->
**補題** (`uniq`{.Agda}) 候補 `p`{.Agda} が `x`{.Agda} で順序対の論理式を満たすなら、`p`{.Agda} は `pairOf x m`{.Agda} である。これは新しい再帰が必要とする可縮性の一意性の半分である。
<!--/-->

```agda
    uniq : (x : S) (m : Mem x) (p : S) → ⟨ (p ∷ x ∷ []) ⊨ Fo.fo ⟩♯ → p ≡ pairOf x m
```

<!--en-->
**Proof** The hypothesis gives, by `Fo.out`{.Agda}, only a sheaf existential: a witness `z`{.Agda} with `p`{.Agda} equal to the pair of `x`{.Agda} and `z`{.Agda}, and `z`{.Agda} satisfying `graph`{.Agda} at `x`{.Agda}. To use it we eliminate with `rec♯`{.Agda}, which needs the target to be a null proposition. The target is an equality in `S`{.Agda}, a proposition because `S`{.Agda} is a set, and it is null because `S`{.Agda} is a sheaf: `sepSheaf`{.Agda} at `isSheafL`{.Agda} says that elements which agree under an irrefutable hypothesis are equal. Given the witness, `only`{.Agda} identifies `z`{.Agda} with `fn x m`{.Agda}, and `prʟ-fst`{.Agda} identifies the resulting pair with `pairOf x m`{.Agda}. Constructibility is a proposition, so `Σ≡Prop`{.Agda} reduces the equality in `S`{.Agda} to the equality of underlying sets.
<!--zh-->
**证明** 由 `Fo.out`{.Agda} 得到的假设只是一个层化存在量化：一个见证 `z`{.Agda}，使 `p`{.Agda} 等于 `x`{.Agda} 与 `z`{.Agda} 的有序对，并且 `z`{.Agda} 在 `x`{.Agda} 处满足 `graph`{.Agda}。要使用它，我们用 `rec♯`{.Agda} 消去，这要求目标是零化命题。目标是 `S`{.Agda} 中的等式；`S`{.Agda} 是集合，所以它是命题，又因为 `S`{.Agda} 是[层]{.term-ref #sheaf}，所以它是零化的：`isSheafL`{.Agda} 处的 `sepSheaf`{.Agda} 说明在不可反驳的假设下一致的元素相等。给定见证后，`only`{.Agda} 把 `z`{.Agda} 等同于 `fn x m`{.Agda}，`prʟ-fst`{.Agda} 再把所得的有序对等同于 `pairOf x m`{.Agda}。可构造性是命题，所以 `Σ≡Prop`{.Agda} 把 `S`{.Agda} 中的等式化归为[底层]{.gloss}集合的等式。
<!--ja-->
**証明** `Fo.out`{.Agda} から得られる仮定は層化存在量化にすぎない。`p`{.Agda} が `x`{.Agda} と `z`{.Agda} の順序対に等しく、`z`{.Agda} が `x`{.Agda} で `graph`{.Agda} を満たすような証人 `z`{.Agda} である。これを使うために `rec♯`{.Agda} で除去する。これには目標が零化命題であることが要る。目標は `S`{.Agda} の等式で、`S`{.Agda} は集合なので命題であり、`S`{.Agda} が層なので零化的でもある。`isSheafL`{.Agda} における `sepSheaf`{.Agda} は、反論不能な仮定のもとで一致する元が等しいことを述べる。証人が与えられたら、`only`{.Agda} が `z`{.Agda} を `fn x m`{.Agda} と同一視し、`prʟ-fst`{.Agda} が得られた順序対を `pairOf x m`{.Agda} と同一視する。構成可能性は命題なので、`Σ≡Prop`{.Agda} が `S`{.Agda} の等式を基礎集合の等式に帰着させる。
<!--/-->

```agda
    uniq x m p h = rec♯ ((p ≡ pairOf x m) , isSetS p (pairOf x m))
      (λ P d f → sepSheaf isSheafL P d p (pairOf x m) f)
      (λ t → Σ≡Prop (λ v → (isL v) .snd)
        (t .snd .fst ∙ cong (λ w → pr (x .fst) (w .fst)) (only x m (t .fst) (t .snd .snd))
                     ∙ sym (prʟ-fst x (fn x m))))
      (Fo.out p x h)
```

<!--en-->
## Collecting the graph

The new recursion has the same domain and the pair formula as its value relation. At an input `x`{.Agda} with a membership proof `m`{.Agda}, the centre is `pairOf x m`{.Agda}: the lemma `Fo.into`{.Agda} shows that it satisfies the pair formula, because its underlying set is the pair of `x`{.Agda} and `fn x m`{.Agda}, and `fn x m`{.Agda} satisfies `graph`{.Agda} by `defines`{.Agda}. The contraction compares an arbitrary candidate, given with its satisfaction proof, to this centre. Equality of the first components is `uniq`{.Agda}, and the satisfaction components are propositions, so `Σ≡Prop`{.Agda} finishes the argument.
<!--zh-->
## 收集函数图

新递归具有同一个论域，并以有序对公式作为取值关系。在带有成员关系证明 `m`{.Agda} 的输入 `x`{.Agda} 处，中心是 `pairOf x m`{.Agda}：引理 `Fo.into`{.Agda} 说明它满足有序对公式，因为它的[底层]{.gloss}集合是 `x`{.Agda} 与 `fn x m`{.Agda} 的有序对，而 `fn x m`{.Agda} 由 `defines`{.Agda} 满足 `graph`{.Agda}。收缩把任意候选成员连同它的满足关系证明与这个中心比较。第一分量的相等就是 `uniq`{.Agda}，而满足关系的分量是命题，所以 `Σ≡Prop`{.Agda} 完成论证。
<!--ja-->
## グラフを集める

新しい再帰は同じ論域をもち、順序対の論理式を値の関係とする。所属の証明 `m`{.Agda} をもつ入力 `x`{.Agda} での中心は `pairOf x m`{.Agda} である。補題 `Fo.into`{.Agda} が、これが順序対の論理式を満たすことを示す。その基礎集合が `x`{.Agda} と `fn x m`{.Agda} の順序対であり、`fn x m`{.Agda} が `defines`{.Agda} により `graph`{.Agda} を満たすからである。収縮は、任意の候補をその充足の証明とともにこの中心と比較する。第一成分の等式が `uniq`{.Agda} であり、充足の成分は命題なので、`Σ≡Prop`{.Agda} が議論を完成させる。
<!--/-->

```agda
    R : Recursion
    R = record
      { dom   = dom
      ; graph = Fo.fo
      ; funct = λ x m →
          ( pairOf x m
          , Fo.into (pairOf x m) x (fn x m) (prʟ-fst x (fn x m)) (defines x m) )
        , λ v → Σ≡Prop (λ w → ((w ∷ x ∷ []) ⊨ Fo.fo) .fst .snd) (sym (uniq x m (v .fst) (v .snd))) }
```

<!--en-->
Replacement applied to this recursion produces its table: the constructible set of all values of `R`{.Agda}, that is, of all the pairs. The module `T`{.Agda} exposes the table and its two membership laws, `table-in`{.Agda} and `table-out`{.Agda}.
<!--zh-->
对这个递归应用替换，得到它的表：由 `R`{.Agda} 的全部取值，即全部有序对，构成的可构造集合。模块 `T`{.Agda} 暴露这张表以及它的两条成员关系规律 `table-in`{.Agda} 与 `table-out`{.Agda}。
<!--ja-->
この再帰に置換を適用すると、その表、すなわち `R`{.Agda} のすべての値、つまりすべての順序対からなる構成可能集合が得られる。モジュール `T`{.Agda} は表とその二つの所属則 `table-in`{.Agda} と `table-out`{.Agda} を公開する。
<!--/-->

```agda
    module T = Of R using ( table; table-in; table-out )
```

<!--en-->
**Definition** (`F`{.Agda}) The graph `F`{.Agda} is the table of the pair recursion. It is a constructible set, and its members are the pairs that the recursion `R`{.Agda} produces.
<!--zh-->
**定义** (`F`{.Agda}) 函数图 `F`{.Agda} 是有序对递归的表。它是可构造集合，其成员是递归 `R`{.Agda} 所产生的有序对。
<!--ja-->
**定義** (`F`{.Agda}) グラフ `F`{.Agda} は順序対の再帰の表である。これは構成可能集合であり、その要素は再帰 `R`{.Agda} が作る順序対である。
<!--/-->

```agda
  F : S
  F = T.table
```

<!--en-->
**Lemma** (`F-in`{.Agda}) For every input `x`{.Agda} in the domain, the ambient ordered pair of `x`{.Agda} and its value belongs to `F`{.Agda}.
<!--zh-->
**引理** (`F-in`{.Agda}) 对论域中的每个输入 `x`{.Agda}，`x`{.Agda} 与其取值的外围有序对属于 `F`{.Agda}。
<!--ja-->
**補題** (`F-in`{.Agda}) 論域の各入力 `x`{.Agda} について、`x`{.Agda} とその値の周囲の順序対は `F`{.Agda} に属する。
<!--/-->

```agda
  F-in : (x : S) (m : Mem x) → pr (x .fst) ((fn x m) .fst) ∈ᵗ F .fst
```

<!--en-->
**Proof** The law `T.table-in`{.Agda} puts `pairOf x m`{.Agda} in the table as soon as it satisfies the pair formula at `x`{.Agda}, which `Fo.into`{.Agda} provides. This is a membership of a constructible set, and transport along `prʟ-fst`{.Agda} restates it as membership of the ambient pair.
<!--zh-->
**证明** 规律 `T.table-in`{.Agda} 把 `pairOf x m`{.Agda} 放入表中，只要它在 `x`{.Agda} 处满足有序对公式，而这由 `Fo.into`{.Agda} 提供。这是一个可构造集合的成员关系，沿 `prʟ-fst`{.Agda} 搬运后，它被重述为外围有序对的成员关系。
<!--ja-->
**証明** 法則 `T.table-in`{.Agda} は、`pairOf x m`{.Agda} が `x`{.Agda} で順序対の論理式を満たしさえすれば、それを表に入れる。この充足は `Fo.into`{.Agda} が与える。これは構成可能集合の所属であり、`prʟ-fst`{.Agda} に沿って輸送すると、周囲の対の所属として述べ直される。
<!--/-->

```agda
  F-in x m = subst (_∈ᵗ F .fst) (prʟ-fst x (fn x m))
    (T.table-in x (pairOf x m) m
      (Fo.into (pairOf x m) x (fn x m) (prʟ-fst x (fn x m)) (defines x m)))
```

<!--en-->
**Lemma** (`F-out`{.Agda}) Every member of `F`{.Agda} is a pair of this form: for a set `p`{.Agda} in `F`{.Agda}, there is a sheaf existential of an input `x`{.Agda}, a membership proof `m`{.Agda}, and an equation of `p`{.Agda} with the ordered pair of `x`{.Agda} and its value. The conclusion is a sheaf existential because the table only records the pair formula's own weak witness.
<!--zh-->
**引理** (`F-out`{.Agda}) `F`{.Agda} 的每个成员都是这种形式的有序对：对 `F`{.Agda} 中的集合 `p`{.Agda}，有一个关于输入 `x`{.Agda}、成员关系证明 `m`{.Agda}，以及 `p`{.Agda} 与 `x`{.Agda} 及其取值的有序对相等的等式的层化存在量化。结论是层化存在量化，因为表只记录有序对公式自身较弱的见证。
<!--ja-->
**補題** (`F-out`{.Agda}) `F`{.Agda} の各要素はこの形の順序対である。`F`{.Agda} に属する集合 `p`{.Agda} に対し、入力 `x`{.Agda}、所属の証明 `m`{.Agda}、そして `p`{.Agda} が `x`{.Agda} とその値の順序対に等しいという等式についての層化存在量化が成り立つ。表は順序対の論理式自身の弱い証人しか記録しないので、結論は層化存在量化である。
<!--/-->

```agda
  F-out : (p : V♯) → p ∈ᵗ F .fst
        → ∥ Σ[ x ∶ S ] Σ[ m ∶ Mem x ] (p ≡ pr (x .fst) ((fn x m) .fst)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The law `T.table-out`{.Agda} reads membership in the table as a sheaf existential. We eliminate it with `rec♯`{.Agda} into the null proposition `∥ ... ∥♯ₚ[ ℓ ]`{.Agda}, whose nullity is `null∥∥♯`{.Agda}. The local definition `pS`{.Agda} first makes `p`{.Agda} a constructible set: it is a member of `F`{.Agda}, and the constructible universe is transitive.
<!--zh-->
**证明** 规律 `T.table-out`{.Agda} 把表中的成员关系读成层化存在量化。我们用 `rec♯`{.Agda} 把它消去到零化命题 `∥ ... ∥♯ₚ[ ℓ ]`{.Agda}，其零化性是 `null∥∥♯`{.Agda}。局部定义 `pS`{.Agda} 首先把 `p`{.Agda} 变成可构造集合：它是 `F`{.Agda} 的成员，而可构造宇宙是传递的。
<!--ja-->
**証明** 法則 `T.table-out`{.Agda} は表への所属を層化存在量化として読む。これを `rec♯`{.Agda} で零化命題 `∥ ... ∥♯ₚ[ ℓ ]`{.Agda} へ除去する。その零化性は `null∥∥♯`{.Agda} である。局所定義 `pS`{.Agda} はまず `p`{.Agda} を構成可能集合にする。`p`{.Agda} は `F`{.Agda} の要素であり、構成可能宇宙は推移的だからである。
<!--/-->

```agda
  F-out p h = rec♯ ∥ Σ[ x ∶ S ] Σ[ m ∶ Mem x ] (p ≡ pr (x .fst) ((fn x m) .fst)) ∥♯ₚ[ ℓ ]
    (null∥∥♯ _) step (T.table-out pS h)
    where
    pS : S
    pS = p , isL-trans {x = F .fst} {y = p} h (F .snd)
```

<!--en-->
The remaining step receives the data of the table: an input `x`{.Agda}, a membership proof `m`{.Agda}, and the satisfaction of the pair formula by `pS`{.Agda}. The lemma `Fo.out`{.Agda} opens this satisfaction to a second sheaf existential, a value `z`{.Agda} with an equation of `p`{.Agda} and the pair of `x`{.Agda} and `z`{.Agda}. By `only`{.Agda} the value `z`{.Agda} is `fn x m`{.Agda}, so `map♯`{.Agda} rewrites the equation into the required form.
<!--zh-->
剩下的一步接收表中的数据：输入 `x`{.Agda}、成员关系证明 `m`{.Agda}，以及 `pS`{.Agda} 满足有序对公式的证明。引理 `Fo.out`{.Agda} 把这个满足关系打开为第二个层化存在量化，即取值 `z`{.Agda} 以及 `p`{.Agda} 与 `x`{.Agda}、`z`{.Agda} 的有序对的等式。由 `only`{.Agda}，取值 `z`{.Agda} 就是 `fn x m`{.Agda}，于是 `map♯`{.Agda} 把等式改写成所需的形式。
<!--ja-->
残りの段階は表のデータ、すなわち入力 `x`{.Agda}、所属の証明 `m`{.Agda}、そして `pS`{.Agda} が順序対の論理式を満たすことを受け取る。補題 `Fo.out`{.Agda} がこの充足を第二の層化存在量化、すなわち値 `z`{.Agda} と、`p`{.Agda} が `x`{.Agda} と `z`{.Agda} の順序対に等しいという等式に開く。`only`{.Agda} により値 `z`{.Agda} は `fn x m`{.Agda} なので、`map♯`{.Agda} が等式を求める形に書き換える。
<!--/-->

```agda
    step : Σ[ x ∶ S ] (Mem x × ⟨ (pS ∷ x ∷ []) ⊨ Fo.fo ⟩♯)
         → ∥ Σ[ x ∶ S ] Σ[ m ∶ Mem x ] (p ≡ pr (x .fst) ((fn x m) .fst)) ∥♯[ ℓ ]
    step (x , (m , g)) = map♯
      (λ t → x , m , (t .snd .fst ∙ cong (λ w → pr (x .fst) (w .fst)) (only x m (t .fst) (t .snd .snd))))
      (Fo.out pS x g)
```

<!--en-->
## Recovering the coordinates

The lemma `F-out`{.Agda} describes the members of `F`{.Agda} only up to a sheaf existential. To read both coordinates of a pair that is already known to lie in `F`{.Agda}, we introduce the type of the data that a coordinate pair must carry: a proof that the input lies in the domain, and an equation of the output with the value at that input. The elimination of the sheaf existential into this type will need it to be a null proposition, and we prove that first.
<!--zh-->
## 恢复两个坐标

引理 `F-out`{.Agda} 只在层化存在量化的意义下描述 `F`{.Agda} 的成员。为了从一个已知属于 `F`{.Agda} 的有序对读出两个坐标，我们引入坐标对必须携带的资料所构成的类型：输入属于论域的证明，以及输出与该输入处的取值相等的等式。把层化存在量化消去到这个类型，要求它是零化命题，我们先证明这一点。
<!--ja-->
## 二つの座標を復元する

補題 `F-out`{.Agda} は `F`{.Agda} の要素を層化存在量化の範囲でしか記述しない。すでに `F`{.Agda} に属すると分かっている順序対から二つの座標を読み取るために、座標の対が担うべきデータの型を導入する。入力が論域に属することの証明と、出力がその入力での値に等しいという等式である。層化存在量化をこの型へ除去するには、それが零化命題であることが要るので、まずそれを示す。
<!--/-->

```agda
  Fib : S → S → Type (ℓ-suc ℓ)
  Fib x y = Σ[ m ∶ Mem x ] (y .fst ≡ (fn x m) .fst)
```

<!--en-->
**Fact** (`isPropFib`{.Agda}) The type `Fib x y`{.Agda} is a proposition. Both components are: `isPropMem`{.Agda} for the membership proof, and `trunc`{.Agda} for the equation, since equality of elements of `V♯`{.Agda} is a proposition.
<!--zh-->
**事实** (`isPropFib`{.Agda}) 类型 `Fib x y`{.Agda} 是命题。它的两个分量都是命题：成员关系证明由 `isPropMem`{.Agda} 给出，等式则由 `trunc`{.Agda} 给出，因为 `V♯`{.Agda} 的元素之间的相等是命题。
<!--ja-->
**事実** (`isPropFib`{.Agda}) 型 `Fib x y`{.Agda} は命題である。二つの成分がともに命題だからである。所属の証明は `isPropMem`{.Agda} により、等式は `trunc`{.Agda} により命題である。`V♯`{.Agda} の元の間の等式は命題だからである。
<!--/-->

```agda
  isPropFib : (x y : S) → isProp (Fib x y)
  isPropFib x y = isPropΣ (isPropMem x) (λ m → trunc (y .fst) ((fn x m) .fst))
```

<!--en-->
**Lemma** (`nullFib`{.Agda}) The proposition `Fib x y`{.Agda} is null. Given an irrefutable proposition `P`{.Agda} and a family of proofs of `Fib x y`{.Agda} over `P`{.Agda}, we must produce one proof outright. The membership part is null because membership is a null proposition, which gives `m`{.Agda}. For the equation we use the constructor `sep`{.Agda} of `V♯`{.Agda}: under a proof of `P`{.Agda}, the given family identifies `y`{.Agda} with `fn x (f p .fst)`{.Agda}, and `isPropMem`{.Agda} moves this to `fn x m`{.Agda}.
<!--zh-->
**引理** (`nullFib`{.Agda}) 命题 `Fib x y`{.Agda} 是零化命题。给定不可反驳命题 `P`{.Agda} 和 `P`{.Agda} 上 `Fib x y`{.Agda} 的证明族，我们必须直接给出一个证明。成员关系部分是零化的，因为成员关系是零化命题，这给出 `m`{.Agda}。对于等式，我们使用 `V♯`{.Agda} 的构造子 `sep`{.Agda}：在 `P`{.Agda} 的证明之下，给定的族把 `y`{.Agda} 等同于 `fn x (f p .fst)`{.Agda}，再由 `isPropMem`{.Agda} 把它改为 `fn x m`{.Agda}。
<!--ja-->
**補題** (`nullFib`{.Agda}) 命題 `Fib x y`{.Agda} は零化命題である。反論不能な命題 `P`{.Agda} と、`P`{.Agda} 上の `Fib x y`{.Agda} の証明の族が与えられたとき、一つの証明をそのまま作らなければならない。所属の部分は、所属が零化命題なので零化的であり、これが `m`{.Agda} を与える。等式には `V♯`{.Agda} の構成子 `sep`{.Agda} を使う。`P`{.Agda} の証明のもとで、与えられた族が `y`{.Agda} を `fn x (f p .fst)`{.Agda} と同一視し、`isPropMem`{.Agda} がこれを `fn x m`{.Agda} に移す。
<!--/-->

```agda
  private
    nullFib : (x y : S) → isNull ℓ (Fib x y , isPropFib x y)
    nullFib x y P d f = m , sep P d (y .fst) ((fn x m) .fst)
        (λ p → f p .snd ∙ cong (λ m' → (fn x m') .fst) (isPropMem x (f p .fst) m))
      where
```

<!--en-->
The local definition `m`{.Agda} is the membership part: the membership `x ∈ dom`{.Agda} is a null proposition, so its nullness turns the family of memberships over `P`{.Agda} into one.
<!--zh-->
局部定义 `m`{.Agda} 是成员关系部分：成员关系 `x ∈ dom`{.Agda} 是零化命题，所以它的零化性把 `P`{.Agda} 上的成员关系族变成一个成员关系。
<!--ja-->
局所定義 `m`{.Agda} は所属の部分である。所属 `x ∈ dom`{.Agda} は零化命題なので、その零化性が `P`{.Agda} 上の所属の族を一つの所属にまとめる。
<!--/-->

```agda
      m : Mem x
      m = (x .fst ∈ dom .fst) .snd P d (λ p → f p .fst)
```

<!--en-->
**Lemma** (`pair-out`{.Agda}) If the ambient pair of `x`{.Agda} and `y`{.Agda} lies in `F`{.Agda}, then `y`{.Agda} is the value at `x`{.Agda}: there is a proof that `x`{.Agda} lies in the domain, and `y`{.Agda} has the same underlying set as `fn x m`{.Agda}.
<!--zh-->
**引理** (`pair-out`{.Agda}) 若 `x`{.Agda} 与 `y`{.Agda} 的外围有序对属于 `F`{.Agda}，则 `y`{.Agda} 是 `x`{.Agda} 处的取值：存在 `x`{.Agda} 属于论域的证明，并且 `y`{.Agda} 与 `fn x m`{.Agda} 有相同的[底层]{.gloss}集合。
<!--ja-->
**補題** (`pair-out`{.Agda}) `x`{.Agda} と `y`{.Agda} の周囲の順序対が `F`{.Agda} に属するなら、`y`{.Agda} は `x`{.Agda} での値である。`x`{.Agda} が論域に属することの証明が存在し、`y`{.Agda} は `fn x m`{.Agda} と同じ基礎集合をもつ。
<!--/-->

```agda
  pair-out : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst → Fib x y
```

<!--en-->
**Proof** The lemma `F-out`{.Agda} gives a sheaf existential, and `rec♯`{.Agda} eliminates it into `Fib x y`{.Agda}, which is a null proposition by `isPropFib`{.Agda} and `nullFib`{.Agda}. The step receives some input `x'`{.Agda} with a proof `m'`{.Agda} and an equation of the pair of `x`{.Agda} and `y`{.Agda} with the pair of `x'`{.Agda} and its value.
<!--zh-->
**证明** 引理 `F-out`{.Agda} 给出一个层化存在量化，`rec♯`{.Agda} 把它消去到 `Fib x y`{.Agda}，后者由 `isPropFib`{.Agda} 与 `nullFib`{.Agda} 是零化命题。这一步接收某个输入 `x'`{.Agda}、证明 `m'`{.Agda}，以及 `x`{.Agda} 与 `y`{.Agda} 的有序对同 `x'`{.Agda} 与其取值的有序对相等的等式。
<!--ja-->
**証明** 補題 `F-out`{.Agda} が層化存在量化を与え、`rec♯`{.Agda} がそれを `Fib x y`{.Agda} へ除去する。`Fib x y`{.Agda} は `isPropFib`{.Agda} と `nullFib`{.Agda} により零化命題である。段階は、ある入力 `x'`{.Agda}、証明 `m'`{.Agda}、そして `x`{.Agda} と `y`{.Agda} の順序対が `x'`{.Agda} とその値の順序対に等しいという等式を受け取る。
<!--/-->

```agda
  pair-out x y h = rec♯ (Fib x y , isPropFib x y) (nullFib x y) step (F-out (pr (x .fst) (y .fst)) h)
    where
```

<!--en-->
Injectivity of the ordered pair, `pr-inj`{.Agda}, splits the equation into an equation of the inputs and an equation of the outputs. The input equation, turned into an equality in `S`{.Agda} by `Σ≡Prop`{.Agda}, transports the proof `m'`{.Agda} from `x'`{.Agda} to `x`{.Agda}. The output equation is the second component of `Fib x y`{.Agda}.
<!--zh-->
有序对的单射性 `pr-inj`{.Agda} 把等式分成输入的等式和输出的等式。输入的等式经 `Σ≡Prop`{.Agda} 变为 `S`{.Agda} 中的等式，把证明 `m'`{.Agda} 从 `x'`{.Agda} 搬运到 `x`{.Agda}。输出的等式则是 `Fib x y`{.Agda} 的第二分量。
<!--ja-->
順序対の単射性 `pr-inj`{.Agda} は、等式を入力の等式と出力の等式に分ける。入力の等式を `Σ≡Prop`{.Agda} で `S`{.Agda} の等式にし、証明 `m'`{.Agda} を `x'`{.Agda} から `x`{.Agda} へ輸送する。出力の等式は `Fib x y`{.Agda} の第二成分である。
<!--/-->

```agda
    step : Σ[ x' ∶ S ] Σ[ m' ∶ Mem x' ] (pr (x .fst) (y .fst) ≡ pr (x' .fst) ((fn x' m') .fst))
         → Fib x y
    step (x' , m' , e) = subst (λ z → Fib z y)
      (Σ≡Prop (λ v → (isL v) .snd) (sym (pr-inj e .fst))) (m' , pr-inj e .snd)
```

<!--en-->
The two facts that make `F`{.Agda} a function with the right domain are statements about formulas, so they are read in an environment: `γ`{.Agda} assigns `F`{.Agda} to position zero and the domain to position one.
<!--zh-->
使 `F`{.Agda} 成为具有正确论域的函数的两个事实是关于公式的陈述，所以要在环境中读出：`γ`{.Agda} 把 `F`{.Agda} 指派给零号位置，把论域指派给一号位置。
<!--ja-->
`F`{.Agda} を正しい論域をもつ関数にする二つの事実は論理式についての主張なので、環境で読む。`γ`{.Agda} は位置 0 に `F`{.Agda} を、位置 1 に論域を割り当てる。
<!--/-->

```agda
  γ : Vec S 2
  γ = F ∷ dom ∷ []
```

<!--en-->
**Lemma** (`sv`{.Agda}) The set `F`{.Agda} is single-valued: the formula `svAt`{.Agda} holds at position zero of `γ`{.Agda}. By `svAt-in`{.Agda} it is enough to show that two pairs in `F`{.Agda} with the same first coordinate `x`{.Agda} have the same second coordinate.
<!--zh-->
**引理** (`sv`{.Agda}) 集合 `F`{.Agda} 是单值的：公式 `svAt`{.Agda} 在 `γ`{.Agda} 的零号位置成立。由 `svAt-in`{.Agda}，只需证明 `F`{.Agda} 中第一坐标同为 `x`{.Agda} 的两个有序对，其第二坐标也相同。
<!--ja-->
**補題** (`sv`{.Agda}) 集合 `F`{.Agda} は一価である。論理式 `svAt`{.Agda} が `γ`{.Agda} の位置 0 で成り立つ。`svAt-in`{.Agda} により、第一座標が同じ `x`{.Agda} である `F`{.Agda} の二つの順序対が同じ第二座標をもつことを示せばよい。
<!--/-->

```agda
  sv : ⟨ γ ⊨ svAt zero ⟩♯
```

<!--en-->
**Proof** Take pairs `p`{.Agda} of `x`{.Agda} with `y`{.Agda} and `q`{.Agda} of `x`{.Agda} with `y'`{.Agda}. By `pair-out`{.Agda} each gives a membership proof and an equation of the output with the value at `x`{.Agda}. The two proofs may differ, but `fn-irr`{.Agda} identifies the two values, and chaining the three equations gives that `y`{.Agda} and `y'`{.Agda} have the same underlying set.
<!--zh-->
**证明** 取 `x`{.Agda} 与 `y`{.Agda} 的有序对 `p`{.Agda}，以及 `x`{.Agda} 与 `y'`{.Agda} 的有序对 `q`{.Agda}。由 `pair-out`{.Agda}，它们各给出一个成员关系证明和输出等于 `x`{.Agda} 处取值的等式。两个证明可以不同，但 `fn-irr`{.Agda} 把两个取值等同起来，把三个等式串联便得到 `y`{.Agda} 与 `y'`{.Agda} 有相同的[底层]{.gloss}集合。
<!--ja-->
**証明** `x`{.Agda} と `y`{.Agda} の対 `p`{.Agda}、および `x`{.Agda} と `y'`{.Agda} の対 `q`{.Agda} を取る。`pair-out`{.Agda} により、それぞれが所属の証明と、出力が `x`{.Agda} での値に等しいという等式を与える。二つの証明は異なってもよいが、`fn-irr`{.Agda} が二つの値を同一視し、三つの等式を連ねると、`y`{.Agda} と `y'`{.Agda} が同じ基礎集合をもつことが得られる。
<!--/-->

```agda
  sv = svAt-in zero γ (λ x y y' p q →
    (pair-out x y p) .snd ∙ cong (λ p → p .fst) (fn-irr x ((pair-out x y p) .fst) ((pair-out x y' q) .fst))
    ∙ sym ((pair-out x y' q) .snd))
```

<!--en-->
**Lemma** (`dm`{.Agda}) The domain of `F`{.Agda} is exactly `dom`{.Agda}: the formula `domAt`{.Agda} holds for `F`{.Agda} at position zero and the domain at position one. By `domAt-intro`{.Agda} we prove, for every `x`{.Agda}, the two implications between "some pair with first coordinate `x`{.Agda} lies in `F`{.Agda}" and "`x`{.Agda} lies in the domain".
<!--zh-->
**引理** (`dm`{.Agda}) `F`{.Agda} 的论域恰是 `dom`{.Agda}：公式 `domAt`{.Agda} 对零号位置的 `F`{.Agda} 与一号位置的论域成立。由 `domAt-intro`{.Agda}，对每个 `x`{.Agda} 证明两个蕴涵，它们联系「`F`{.Agda} 中有第一坐标为 `x`{.Agda} 的有序对」与「`x`{.Agda} 属于论域」。
<!--ja-->
**補題** (`dm`{.Agda}) `F`{.Agda} の論域はちょうど `dom`{.Agda} である。論理式 `domAt`{.Agda} が位置 0 の `F`{.Agda} と位置 1 の論域について成り立つ。`domAt-intro`{.Agda} により、各 `x`{.Agda} について、「第一座標が `x`{.Agda} の対が `F`{.Agda} に属する」と「`x`{.Agda} が論域に属する」の間の二つの含意を示す。
<!--/-->

```agda
  dm : ⟨ γ ⊨ domAt zero (suc zero) ⟩♯
  dm = domAt-intro zero (suc zero) γ (λ x → fwd x , bwd x)
    where
```

<!--en-->
**Proof** In the forward direction, the hypothesis is a sheaf existential of some `y`{.Agda} with a pair in `F`{.Agda}. The goal `Mem x`{.Agda} is a membership, hence a null proposition, so `rec♯`{.Agda} eliminates the existential, and `pair-out`{.Agda} supplies the membership proof from the pair.
<!--zh-->
**证明** 正向时，假设是关于某个 `y`{.Agda} 与 `F`{.Agda} 中一个有序对的层化存在量化。目标 `Mem x`{.Agda} 是成员关系，因而是零化命题，所以 `rec♯`{.Agda} 可以消去这个存在量化，由 `pair-out`{.Agda} 从有序对得到成员关系证明。
<!--ja-->
**証明** 順方向では、仮定は、ある `y`{.Agda} と `F`{.Agda} の中の対についての層化存在量化である。目標 `Mem x`{.Agda} は所属であり零化命題なので、`rec♯`{.Agda} がこの存在量化を除去でき、`pair-out`{.Agda} が対から所属の証明を与える。
<!--/-->

```agda
    fwd : (x : S) → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ F .fst) ∥♯[ ℓ ] → Mem x
    fwd x = rec♯ ((x .fst ∈ dom .fst) .fst) ((x .fst ∈ dom .fst) .snd)
      (λ t → (pair-out x (t .fst) (t .snd)) .fst)
```

<!--en-->
In the backward direction, a proof `m`{.Agda} that `x`{.Agda} lies in the domain gives the witness `fn x m`{.Agda}, and `F-in`{.Agda} shows that the pair of `x`{.Agda} with this value lies in `F`{.Agda}. Thus the first coordinates of the members of `F`{.Agda} are exactly the members of the domain, and `F`{.Agda} is a function on the original domain.
<!--zh-->
反向时，`x`{.Agda} 属于论域的证明 `m`{.Agda} 给出见证 `fn x m`{.Agda}，`F-in`{.Agda} 说明 `x`{.Agda} 与该取值的有序对属于 `F`{.Agda}。因此，`F`{.Agda} 的成员的第一坐标恰是论域的成员，`F`{.Agda} 是原论域上的函数。
<!--ja-->
逆方向では、`x`{.Agda} が論域に属することの証明 `m`{.Agda} が証人 `fn x m`{.Agda} を与え、`F-in`{.Agda} は `x`{.Agda} とこの値の対が `F`{.Agda} に属することを示す。したがって `F`{.Agda} の要素の第一座標はちょうど論域の要素であり、`F`{.Agda} はもとの論域上の関数である。
<!--/-->

```agda
    bwd : (x : S) → Mem x → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ F .fst) ∥♯[ ℓ ]
    bwd x m = ∣ fn x m , F-in x m ∣♯
```

</div>
</details>

<!--en-->
## Recap

The graph of a recursion is a constructible set. Replacement applied to the pair recursion collects, for each input in the domain, the ordered pair of the input with its value (`F-in`{.Agda}), and every member of the set has this form in the sense of the sheaf existential (`F-out`{.Agda}). From a pair known to lie in the set, `pair-out`{.Agda} recovers the membership proof and the value. This gives the two properties of a function: the set is single-valued (`sv`{.Agda}) and its domain is exactly the original domain (`dm`{.Agda}). The next chapter constructs the tower of environment sets.
<!--zh-->
## 小结

递归的图是一个可构造集合。对有序对递归应用替换，为论域中的每个输入收集输入与其取值的有序对 (`F-in`{.Agda})，而该集合的每个成员都在层化存在量化的意义下具有这种形式 (`F-out`{.Agda})。从一个已知属于该集合的有序对出发，`pair-out`{.Agda} 恢复成员关系证明与取值。由此得到函数的两条性质：集合是单值的 (`sv`{.Agda})，且它的论域恰是原来的论域 (`dm`{.Agda})。下一章构造环境集之塔。
<!--ja-->
## まとめ

再帰のグラフは構成可能集合である。順序対の再帰に置換を適用すると、論域の各入力について、入力とその値の順序対が集められ (`F-in`{.Agda})、集合の各要素は層化存在量化の意味でこの形をもつ (`F-out`{.Agda})。集合に属すと分かっている順序対から、`pair-out`{.Agda} は所属の証明と値を復元する。これにより関数の二つの性質、すなわち集合が一価であること (`sv`{.Agda}) と、その論域がちょうどもとの論域であること (`dm`{.Agda}) が得られる。次の章は環境集合の塔を構成する。
<!--/-->
