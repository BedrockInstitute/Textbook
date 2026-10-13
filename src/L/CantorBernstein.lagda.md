```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Cantor–Schröder–Bernstein inside L
<!--zh-->
# L 内部的 Cantor–Schröder–Bernstein 定理
<!--ja-->
# L の内部における Cantor–Schröder–Bernstein の定理
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter proves the Cantor–Schröder–Bernstein theorem inside the constructible universe: if two constructible sets have coded injections in both directions (`InjL`{.Agda}), then `mutual-inj→bijection`{.Agda} gives a bijection between their member types, stated with the sheaf existential. It does so by reading each coded injection as a function of member types (`readL`{.Agda}) and applying the theorem proved for the hierarchy. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章在可构造宇宙内部证明 Cantor–Schröder–Bernstein 定理：若两个可构造集合之间有双向的编码单射 (`InjL`{.Agda})，则 `mutual-inj→bijection`{.Agda} 给出它们成员类型之间的一个双射，以层化存在量化陈述。做法是把每个编码单射读作成员类型之间的函数 (`readL`{.Agda})，再应用为累积层级证明的定理。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は構成可能宇宙の内部で Cantor–Schröder–Bernstein の定理を証明する。二つの構成可能集合の間に両方向の符号化された単射 (`InjL`{.Agda}) があるとき、`mutual-inj→bijection`{.Agda} はそれらの成員の型の間の全単射を層化存在量化で述べて与える。各符号化された単射を成員の型の間の関数として読み (`readL`{.Agda})、累積階層について証明した定理を適用する。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.CantorBernstein {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯ )
open import FOL.ZFStructure using ( ZFStructure )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; isSet⟪⟫; isSheaf⟪⟫ )
open import V.CantorBernstein {ℓ} Ω♯r using ( module MutualInj )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ )
open import L.Cardinal {ℓ} Ω♯r using ( InjCode; InjL )
open import L.Coding.Injection {ℓ} Ω♯r using ( module Small )
```

<!--en-->
## Reading a coded injection as a function

Suppose two constructible sets admit coded injections in both directions. Their member types then admit a bijection, in the sense of the sheaf existential. This is the internal form of the Cantor–Schröder–Bernstein theorem used here: the hypotheses are expressed in the language of `L`, while the resulting bijection compares the ordinary types that present the two sets.

The argument passes through two levels. A set `a`{.Agda} of `L` carries an underlying set `a .fst`{.Agda} of the cumulative hierarchy, and the members of that set form the small type `⟪ a .fst ⟫`{.Agda}. Coded injections belong to the object theory, whereas functions between these member types belong to the metatheory. As before, `S`{.Agda} is the carrier of the constructible structure.
<!--zh-->
## 把编码单射读作函数

设两个可构造集合之间有双向的编码单射。那么它们的成员类型之间有一个双射，这是在层化存在量化的意义下。这是这里所用的 Cantor–Schröder–Bernstein 定理的内部形式：假设用 `L` 的语言表达，而得到的双射比较的是呈现这两个集合的普通类型。

论证经过两个层面。`L` 的集合 `a`{.Agda} 带有累积层级的[底层]{.gloss}集合 `a .fst`{.Agda}，该集合的成员构成小类型 `⟪ a .fst ⟫`{.Agda}。编码单射属于对象理论，而这些成员类型之间的函数属于元理论。如前，`S`{.Agda} 是可构造结构的载体。
<!--ja-->
## 符号化された単射を関数として読む

二つの構成可能集合の間に両方向の符号化された単射があるとする。すると、それらの要素の型の間に、層化存在量化の意味で全単射がある。これはここで用いる Cantor–Schröder–Bernstein の定理の内部の形である。仮定は `L` の言語で表され、得られる全単射は二つの集合を提示する通常の型を比べる。

議論は二つの段を通る。`L` の集合 `a`{.Agda} は累積階層の基礎となる集合 `a .fst`{.Agda} をもち、その集合の要素が小さな型 `⟪ a .fst ⟫`{.Agda} をなす。符号化された単射は対象理論に属し、これらの要素の型の間の関数はメタ理論に属する。これまでどおり、`S`{.Agda} は構成可能構造の台である。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S )
```

<!--en-->
**Definition** (`setPL`{.Agda}) To apply the theorem for the hierarchy, each member type must be a set. The cumulative hierarchy already supplies this: paths between two members carry no higher information, by `isSet⟪⟫`{.Agda}. So `setPL`{.Agda} gives exactly the certificate required for every presentation.
<!--zh-->
**定义** (`setPL`{.Agda}) 要应用为累积层级证明的定理，每个成员类型都必须是集合。累积层级已经提供了这一点：两个成员之间的路径不带有更高的信息，这是 `isSet⟪⟫`{.Agda}。所以 `setPL`{.Agda} 恰好给出每个呈现所要求的证书。
<!--ja-->
**定義** (`setPL`{.Agda}) 累積階層について証明した定理を適用するには、各要素の型が集合でなければならない。累積階層はすでにこれを供給している。二つの要素の間のパスは、より高い情報を運ばない。それが `isSet⟪⟫`{.Agda} である。したがって `setPL`{.Agda} は、各提示に要求される証明書をちょうど与える。
<!--/-->

```agda
setPL : (a : S) → isSet (⟪ a .fst ⟫)
setPL a = isSet⟪⟫ (a .fst)
```

<!--en-->
**Lemma** (`readL`{.Agda}) An injection code consists of a constructible graph together with three satisfaction facts and one range condition. They say that the graph is single-valued, has the prescribed domain, is injective, and sends every input into the prescribed codomain. These conditions contain exactly the information needed to recover a metatheoretic injection. Given a coded graph from `a`{.Agda} to `b`{.Agda}, the lemma returns an actual function from the members of `a`{.Agda} to the members of `b`{.Agda}, with a proof that equal outputs have equal inputs.
<!--zh-->
**引理** (`readL`{.Agda}) 单射编码由一个可构造的图、三个满足关系的事实和一个值域条件组成。它们说这个图是单值的，定义域是给定的集合，是单射，并把每个输入送入给定的余域。这些条件恰好含有恢复元理论中单射所需的信息。给定从 `a`{.Agda} 到 `b`{.Agda} 的编码图，该引理返回一个从 `a`{.Agda} 的成员到 `b`{.Agda} 的成员的实际函数，并附带「输出相同则输入相同」的证明。
<!--ja-->
**補題** (`readL`{.Agda}) 単射の符号は、構成可能なグラフと、三つの充足の事実、一つの値域の条件からなる。それらは、グラフが一価であること、定義域が所定の集合であること、単射であること、すべての入力を所定の余域へ送ることを述べる。これらの条件は、メタ理論の単射を取り戻すのにちょうど必要な情報を含む。`a`{.Agda} から `b`{.Agda} への符号化されたグラフが与えられると、この補題は `a`{.Agda} の要素から `b`{.Agda} の要素への実際の関数と、出力が等しければ入力も等しいことの証明を返す。
<!--/-->

```agda
readL : (a b : S) → Σ[ F ∶ S ] InjCode F a b
      → Σ[ f ∶ (⟪ a .fst ⟫ → ⟪ b .fst ⟫) ] ((x y : ⟪ a .fst ⟫) → f x ≡ f y → x ≡ y)
```

<!--en-->
**Proof** The module `Small`{.Agda} is applied to the graph and its four conditions. It supplies the function `Small.small`{.Agda} between the presentations and its injectivity `Small.small-inj`{.Agda}, which are the two components required.
<!--zh-->
**证明** 把模块 `Small`{.Agda} 应用于该图及其四个条件。它提供呈现之间的函数 `Small.small`{.Agda} 及其单射性 `Small.small-inj`{.Agda}，正是所需的两个分量。
<!--ja-->
**証明** モジュール `Small`{.Agda} を、グラフとその四つの条件に適用する。それが提示の間の関数 `Small.small`{.Agda} とその単射性 `Small.small-inj`{.Agda} を与え、これが求められる二つの成分である。
<!--/-->

```agda
readL a b (F , sv , dm , ij , ran) = SM.small , SM.small-inj
  where
  module SM = Small F a b sv dm ij ran
```

<!--en-->
## Instantiating the abstract theorem

The abstract Cantor–Schröder–Bernstein argument can now be instantiated with constructible sets as the codes, their member types as the presentations, and coded graphs as the relation. The set certificates, the sheaf certificates `isSheaf⟪⟫`{.Agda} and the reading `readL`{.Agda} verify the structural requirements of the module `MutualInj`{.Agda}. The instantiation provides both the version for explicit codes and the version for codes that merely exist.

**Construction** (`MutualInjL`{.Agda}) The module `MutualInjL`{.Agda} is `MutualInj`{.Agda} with the carrier `S`{.Agda}, the presentation `⟪ a .fst ⟫`{.Agda} of each element, and the relation that `a`{.Agda} has a coded graph into `b`{.Agda}.
<!--zh-->
## 实例化抽象定理

抽象的 Cantor–Schröder–Bernstein 论证现在可以实例化：可构造集合作为编码，它们的成员类型作为呈现，编码图作为关系。集合的证书、[层]{.term-ref #sheaf}的证书 `isSheaf⟪⟫`{.Agda} 以及读回 `readL`{.Agda}，验证了模块 `MutualInj`{.Agda} 的结构性要求。这个实例化既给出针对显式编码的版本，也给出针对仅仅存在的编码的版本。

**构造** (`MutualInjL`{.Agda}) 模块 `MutualInjL`{.Agda} 就是 `MutualInj`{.Agda}，其载体为 `S`{.Agda}，每个元素的呈现为 `⟪ a .fst ⟫`{.Agda}，关系为「`a`{.Agda} 有一张进入 `b`{.Agda} 的编码图」。
<!--ja-->
## 抽象的な定理の具体化

抽象的な Cantor–Schröder–Bernstein の議論を、構成可能集合を符号、その要素の型を提示、符号化されたグラフを関係として具体化できる。集合の証明書、層の証明書 `isSheaf⟪⟫`{.Agda}、そして読み戻し `readL`{.Agda} が、モジュール `MutualInj`{.Agda} の構造上の要求を満たす。この具体化は、明示的な符号についての版と、符号が単に存在する場合の版の両方を与える。

**構成** (`MutualInjL`{.Agda}) モジュール `MutualInjL`{.Agda} は、台を `S`{.Agda}、各要素の提示を `⟪ a .fst ⟫`{.Agda}、関係を「`a`{.Agda} から `b`{.Agda} への符号化されたグラフをもつ」こととした `MutualInj`{.Agda} である。
<!--/-->

```agda
module MutualInjL = MutualInj S (λ a → ⟪ a .fst ⟫)
  (λ a b → Σ[ F ∶ S ] InjCode F a b) setPL (λ a → isSheaf⟪⟫ (a .fst)) readL
```

<!--en-->
**Definition** (`Bijection`{.Agda}) A bijection from `a`{.Agda} to `b`{.Agda} is a function between the member types that is injective and is surjective in the sense of the sheaf existential: each element of the target has a preimage that exists in the sheaf existential, not necessarily a chosen one.
<!--zh-->
**定义** (`Bijection`{.Agda}) 从 `a`{.Agda} 到 `b`{.Agda} 的双射，是成员类型之间的一个函数，它是单射，并在层化存在量化的意义下是满射：目标的每个元素都有一个在层化存在量化中存在的原像，而不一定是选定的原像。
<!--ja-->
**定義** (`Bijection`{.Agda}) `a`{.Agda} から `b`{.Agda} への全単射は、要素の型の間の関数で、単射であり、層化存在量化の意味で全射であるものである。終域の各要素は、層化存在量化の中で存在する原像をもつが、選ばれた原像であるとは限らない。
<!--/-->

```agda
Bijection : S → S → Type (ℓ-suc ℓ)
Bijection a b = Σ[ h ∶ (⟪ a .fst ⟫ → ⟪ b .fst ⟫) ]
  (((x y : ⟪ a .fst ⟫) → h x ≡ h y → x ≡ y)
  × ((y : ⟪ b .fst ⟫) → ∥ Σ[ x ∶ ⟪ a .fst ⟫ ] (h x ≡ y) ∥♯[ ℓ ]))
```

<!--en-->
## Mutual coded injections

**Theorem** (`mutual-inj→bijection`{.Agda}) If `InjL a b`{.Agda} and `InjL b a`{.Agda} hold, then a bijection from `a`{.Agda} to `b`{.Agda} exists in the sense of the sheaf existential. The public theorem uses the form for explicit codes, because `InjL`{.Agda} records only the sheaf existential of a code. From the two hypotheses it derives a bijection under the sheaf existential.
<!--zh-->
## 互相的编码单射

**定理** (`mutual-inj→bijection`{.Agda}) 若 `InjL a b`{.Agda} 与 `InjL b a`{.Agda} 成立，则在层化存在量化的意义下存在从 `a`{.Agda} 到 `b`{.Agda} 的双射。公开的定理用的是针对显式编码的形式，因为 `InjL`{.Agda} 只记录编码的层化存在量化。由这两个假设，它在层化存在量化之下推出一个双射。
<!--ja-->
## 相互の符号化された単射

**定理** (`mutual-inj→bijection`{.Agda}) `InjL a b`{.Agda} と `InjL b a`{.Agda} が成り立つなら、層化存在量化の意味で `a`{.Agda} から `b`{.Agda} への全単射が存在する。公開される定理は、明示的な符号についての形を用いる。`InjL`{.Agda} が記録するのは符号の層化存在量化だけだからである。二つの仮定から、層化存在量化の下で全単射を導く。
<!--/-->

```agda
mutual-inj→bijection : (a b : S) → InjL a b → InjL b a → ∥ Bijection a b ∥♯[ ℓ ]
```

<!--en-->
**Proof** The goal is a sheaf existential, which is a null proposition, so `rec♯`{.Agda} can open the hypotheses locally. The target of the eliminations is the null proposition of the bijection under the sheaf existential, with nullness `null∥∥♯`{.Agda}. We first open `fwd`{.Agda}, which is the scrutinee of the outer elimination below.
<!--zh-->
**证明** 目标是层化存在量化，它是零化命题，所以 `rec♯`{.Agda} 可以在局部打开假设。消去的目标是层化存在量化之下的双射这个零化命题，其零化性是 `null∥∥♯`{.Agda}。我们先打开 `fwd`{.Agda}，它是下面外层消去的被检视对象。
<!--ja-->
**証明** 目標は層化存在量化であり零化命題なので、`rec♯`{.Agda} は仮定を局所的に開ける。除去の目標は、層化存在量化の下の全単射という零化命題であり、その零化性は `null∥∥♯`{.Agda} である。まず `fwd`{.Agda} を開く。これは以下の外側の除去の検査される項である。
<!--/-->

```agda
mutual-inj→bijection a b fwd bwd =
  rec♯ ∥ Bijection a b ∥♯ₚ[ ℓ ] (null∥∥♯ _)
```

<!--en-->
Inside, `bwd`{.Agda} is opened in the same way. With both codes `u`{.Agda} and `v`{.Agda} in hand, `MutualInjL.mutual→bijection`{.Agda} of the instantiated module builds the bijection, and `∣_∣♯`{.Agda} places it back under the sheaf existential.
<!--zh-->
在内部以同样的方式打开 `bwd`{.Agda}。有了两个编码 `u`{.Agda} 与 `v`{.Agda}，实例化模块的 `MutualInjL.mutual→bijection`{.Agda} 构造出双射，`∣_∣♯`{.Agda} 把它放回层化存在量化之下。
<!--ja-->
内側で `bwd`{.Agda} を同じように開く。二つの符号 `u`{.Agda} と `v`{.Agda} が手元にあれば、具体化されたモジュールの `MutualInjL.mutual→bijection`{.Agda} が全単射を作り、`∣_∣♯`{.Agda} がそれを層化存在量化の下へ戻す。
<!--/-->

```agda
    (λ u → rec♯ ∥ Bijection a b ∥♯ₚ[ ℓ ] (null∥∥♯ _)
      (λ v → ∣ MutualInjL.mutual→bijection a b u v ∣♯) bwd)
```

<!--en-->
The outer scrutinee is the hypothesis `fwd`{.Agda}.
<!--zh-->
外层被检视的是假设 `fwd`{.Agda}。
<!--ja-->
外側で検査されるのは仮定 `fwd`{.Agda} である。
<!--/-->

```agda
    fwd
```

<!--en-->
## Recap

The chapter proves the Cantor–Schröder–Bernstein theorem inside `L`. A coded injection between constructible sets is read as an injective function between member types by `readL`{.Agda}, and the member types are sets and sheaves, so the abstract theorem `MutualInj`{.Agda} applies. This gives the bijection `Bijection`{.Agda}, which is injective and surjective in the sense of the sheaf existential, and `mutual-inj→bijection`{.Agda} derives it from the two internal injections `InjL a b`{.Agda} and `InjL b a`{.Agda}. Thus two constructible sets with coded injections in both directions have member types in bijection, with no choice of codes made.
<!--zh-->
## 小结

本章在 `L` 内部证明 Cantor–Schröder–Bernstein 定理。可构造集合之间的编码单射由 `readL`{.Agda} 读作成员类型之间的单射函数，而成员类型是集合，也是[层]{.term-ref #sheaf}，所以抽象定理 `MutualInj`{.Agda} 适用。这给出双射 `Bijection`{.Agda}，它是单射，并在层化存在量化的意义下是满射，而 `mutual-inj→bijection`{.Agda} 由两个内部单射 `InjL a b`{.Agda} 与 `InjL b a`{.Agda} 推出它。因此两个有双向编码单射的可构造集合，其成员类型之间有双射，而无需选取编码。
<!--ja-->
## まとめ

本章は `L` の内部で Cantor–Schröder–Bernstein の定理を証明する。構成可能集合の間の符号化された単射は、`readL`{.Agda} によって要素の型の間の単射な関数として読まれ、要素の型は集合であり層でもあるので、抽象的な定理 `MutualInj`{.Agda} が適用できる。これが、単射であり層化存在量化の意味で全射である全単射 `Bijection`{.Agda} を与え、`mutual-inj→bijection`{.Agda} が二つの内部の単射 `InjL a b`{.Agda} と `InjL b a`{.Agda} からそれを導く。こうして、両方向に符号化された単射をもつ二つの構成可能集合は、符号を選ぶことなく、要素の型の間に全単射をもつ。
<!--/-->
