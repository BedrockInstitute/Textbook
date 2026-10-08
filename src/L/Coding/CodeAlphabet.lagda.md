```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The alphabet of formula codes
<!--zh-->
# 公式码的字母表
<!--ja-->
# 論理式符号のアルファベット
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter takes the indices of the members of a constructible set as an alphabet of constants, with an embedding that sends each index to the member it denotes. Relabeling along the embedding gives the code `ct`{.Agda} of a term and the code `cd`{.Agda} of a formula over that alphabet, and `cd-subst`{.Agda} records that the code is unchanged when a formula is transported across an equality of arities. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把可构造集合的成员的下标取作常元的字母表，并给出把每个下标送到它所指成员的嵌入。沿该嵌入重新标注常元，就得到该字母表上项的码 `ct`{.Agda} 与公式的码 `cd`{.Agda}；`cd-subst`{.Agda} 记录了把公式沿元数的相等传送时，其码保持不变。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能集合の要素の添字を定数のアルファベットとして取り、各添字をそれが指す要素に送る埋め込みを与える。この埋め込みに沿って定数を付け替えると、そのアルファベット上の項の符号 `ct`{.Agda} と論理式の符号 `cd`{.Agda} が得られる。`cd-subst`{.Agda} は、論理式をアリティの等式に沿って移しても符号が変わらないことを記録する。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.CodeAlphabet {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; Term )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapTm )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ⟪_⟫; ⟪_⟫↪; member )
open import V.Coding {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( module VCode )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ )
```

<!--en-->
## Naming the members of a constructible set

A statement about a constructible set `W`{.Agda} usually mentions members of `W`{.Agda}, so a formula about `W`{.Agda} carries them as parameters, that is, as constants of the first-order language. The syntax `Formula K n`{.Agda} is generic in its alphabet of constants `K`{.Agda}: it never looks at what the constants are. The coding of syntax by sets, on the other hand, is defined for formulas whose constants are themselves sets of `V♯`{.Agda}. We therefore take for `K`{.Agda} a type of names for the members of `W`{.Agda}, and replace each name by the set it denotes. Three items of the surrounding development are used below: membership in the hierarchy, written `x ∈ᵗ y`{.Agda}, the carrier `S`{.Agda} of the constructible universe, and the path induction `J`{.Agda} together with `substRefl`{.Agda}, which the last lemma needs.
<!--zh-->
## 为可构造集合的元素命名

关于可构造集合 `W`{.Agda} 的陈述通常会提到 `W`{.Agda} 的元素，所以关于 `W`{.Agda} 的公式要把这些元素当作参数携带，也就是一阶语言的常元。句法 `Formula K n`{.Agda} 对常元的字母表 `K`{.Agda} 是泛型的：它从不检查常元是什么。而用集合对句法编码，只对常元本身是 `V♯`{.Agda} 的集合的公式有定义。因此我们取 `K`{.Agda} 为 `W`{.Agda} 的元素的名字的类型，再把每个名字换成它所指的集合。下面要用到周围开发中的三样东西：[层级]{.term-ref #hierarchy}中的成员关系 `x ∈ᵗ y`{.Agda}，可构造宇宙的载体 `S`{.Agda}，以及路径归纳 `J`{.Agda} 与 `substRefl`{.Agda}，最后一条引理需要它们。
<!--ja-->
## 構成可能集合の要素に名前を付ける

構成可能集合 `W`{.Agda} についての主張は通常 `W`{.Agda} の要素に言及するので、`W`{.Agda} についての論理式はそれらの要素を引数として、すなわち一階言語の定数として持つ。構文 `Formula K n`{.Agda} は定数のアルファベット `K`{.Agda} について汎用であり、定数が何であるかを調べることはない。一方、集合による構文の符号化は、定数そのものが `V♯`{.Agda} の集合である論理式に対して定義されている。そこで `K`{.Agda} として `W`{.Agda} の要素の名前の型を取り、各名前をそれが指す集合に置き換える。以下では、周囲の展開から三つのものを使う。階層での帰属関係 `x ∈ᵗ y`{.Agda}、構成可能宇宙の台 `S`{.Agda}、そして最後の補題が必要とするパス帰納法 `J`{.Agda} と `substRefl`{.Agda} である。
<!--/-->

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open import Cubical.Foundations.Prelude using ( J; substRefl )
open ZFStructure 𝒮ʟ using ( S )
```

<!--en-->
Nothing below depends on which `W`{.Agda} is chosen, so the module `Alphabet`{.Agda} fixes an arbitrary `W : S`{.Agda}. Only its underlying set `W .fst`{.Agda} is used; the rest of an element of `S`{.Agda} is the proof that this set is constructible.
<!--zh-->
下面的内容都不依赖于具体选取哪个 `W`{.Agda}，所以模块 `Alphabet`{.Agda} 固定任意的 `W : S`{.Agda}。只用到它的[底层]{.gloss}集合 `W .fst`{.Agda}；`S`{.Agda} 的元素的其余部分，是这个集合可构造的证明。
<!--ja-->
以下のどれも `W`{.Agda} の選び方に依存しないので、モジュール `Alphabet`{.Agda} は任意の `W : S`{.Agda} を固定する。使うのはその基礎となる集合 `W .fst`{.Agda} だけであり、`S`{.Agda} の要素の残りの部分は、この集合が構成可能であることの証明である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Alphabet (W : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Ab`{.Agda}) The alphabet is the canonical presentation `⟪ W .fst ⟫`{.Agda} of the underlying set of `W`{.Agda}. This is a type at the universe level `ℓ`{.Agda}, equivalent to the type of members of `W .fst`{.Agda}, so every member has exactly one name, and an element of `Ab`{.Agda} is a name, not yet a set.
<!--zh-->
**定义** (`Ab`{.Agda}) 字母表是 `W`{.Agda} 的[底层]{.gloss}集合的典范呈现 `⟪ W .fst ⟫`{.Agda}。它是宇宙等级 `ℓ`{.Agda} 上的类型，等价于 `W .fst`{.Agda} 的元素类型，所以每个元素恰有一个名字，而 `Ab`{.Agda} 的元素是名字，还不是集合。
<!--ja-->
**定義** (`Ab`{.Agda}) アルファベットは `W`{.Agda} の基礎となる集合の正準な提示 `⟪ W .fst ⟫`{.Agda} である。これは宇宙レベル `ℓ`{.Agda} の型で、`W .fst`{.Agda} の要素の型と同値なので、各要素はちょうど一つの名前を持ち、`Ab`{.Agda} の元は名前であってまだ集合ではない。
<!--/-->

```agda
  Ab : Type ℓ
  Ab = ⟪ W .fst ⟫
```

<!--en-->
**Construction** (`ι`{.Agda}) The embedding `⟪ W .fst ⟫↪`{.Agda} sends a name to the set it denotes. The two roles stay apart: a name `q : Ab`{.Agda} is only an index, and `ι q : V♯`{.Agda} is the member of `W .fst`{.Agda} that it indexes.
<!--zh-->
**构造** (`ι`{.Agda}) 嵌入 `⟪ W .fst ⟫↪`{.Agda} 把名字送到它所指的集合。两种角色保持分开：名字 `q : Ab`{.Agda} 只是指标，`ι q : V♯`{.Agda} 才是它所编号的 `W .fst`{.Agda} 的元素。
<!--ja-->
**構成** (`ι`{.Agda}) 埋め込み `⟪ W .fst ⟫↪`{.Agda} は名前をそれが指す集合に送る。二つの役割は区別される。名前 `q : Ab`{.Agda} は添字にすぎず、`ι q : V♯`{.Agda} がそれが添字づける `W .fst`{.Agda} の要素である。
<!--/-->

```agda
  ι : Ab → V♯
  ι = ⟪ W .fst ⟫↪
```

<!--en-->
**Lemma** (`ι∈`{.Agda}) Every denotation belongs to the set that was named: `ι q ∈ᵗ W .fst`{.Agda} for each name `q`{.Agda}. This is the lemma `member`{.Agda} of the presentation applied to `W .fst`{.Agda}, and it shows that the constants of the relabeled language really are members of `W`{.Agda}.
<!--zh-->
**引理** (`ι∈`{.Agda}) 每个所指都属于被取名的那个集合：对每个名字 `q`{.Agda} 有 `ι q ∈ᵗ W .fst`{.Agda}。这就是呈现的引理 `member`{.Agda} 作用于 `W .fst`{.Agda}，它说明重新标注后的语言的常元确实是 `W`{.Agda} 的元素。
<!--ja-->
**補題** (`ι∈`{.Agda}) どの指示対象も、名前を付けた集合に属する。すなわち各名前 `q`{.Agda} について `ι q ∈ᵗ W .fst`{.Agda} が成り立つ。これは提示の補題 `member`{.Agda} を `W .fst`{.Agda} に適用したものであり、付け替えた言語の定数が確かに `W`{.Agda} の要素であることを示す。
<!--/-->

```agda
  ι∈ : (q : Ab) → ι q ∈ᵗ W .fst
  ι∈ q = member (W .fst) q
```

<!--en-->
**Construction** (`cd`{.Agda} `ct`{.Agda}) Relabeling along `ι`{.Agda} replaces each constant by the set it denotes and leaves variables, connectives and quantifiers alone. This is `mapTm ι`{.Agda} on terms and `mapFo ι`{.Agda} on formulas. The relabeled syntax has sets of `V♯`{.Agda} as constants, which is the input that the coding brackets of `VCode`{.Agda} expect, so applying them gives the codes of syntax over the alphabet, for every arity `n`{.Agda}.

- `cd`{.Agda} The code of a formula `ψ`{.Agda} over `Ab`{.Agda}.
- `ct`{.Agda} The code of a term `t`{.Agda} over `Ab`{.Agda}.
<!--zh-->
**构造** (`cd`{.Agda} `ct`{.Agda}) 沿 `ι`{.Agda} 重新标注，把每个常元换成它所指的集合，而变元、联结词与量词保持不变；对词项这是 `mapTm ι`{.Agda}，对公式这是 `mapFo ι`{.Agda}。重新标注后的句法以 `V♯`{.Agda} 的集合为常元，这正是 `VCode`{.Agda} 的编码括号所要求的输入，所以对每个元数 `n`{.Agda}，套上括号就得到字母表上句法的码。

- `cd`{.Agda} 字母表 `Ab`{.Agda} 上公式 `ψ`{.Agda} 的码。
- `ct`{.Agda} 字母表 `Ab`{.Agda} 上词项 `t`{.Agda} 的码。
<!--ja-->
**構成** (`cd`{.Agda} `ct`{.Agda}) `ι`{.Agda} に沿って付け替えると、各定数はそれが指す集合に置き換わり、変数、結合子、量化子はそのままである。これは項に対しては `mapTm ι`{.Agda}、論理式に対しては `mapFo ι`{.Agda} である。付け替えた構文は `V♯`{.Agda} の集合を定数とし、これは `VCode`{.Agda} の符号化括弧が要求する入力そのものなので、各アリティ `n`{.Agda} についてそれを施せばアルファベット上の構文の符号が得られる。

- `cd`{.Agda} アルファベット `Ab`{.Agda} 上の論理式 `ψ`{.Agda} の符号。
- `ct`{.Agda} アルファベット `Ab`{.Agda} 上の項 `t`{.Agda} の符号。
<!--/-->

```agda
  cd : ∀ {n} → Formula Ab n → V♯
  cd ψ = VCode.⌜ mapFo ι ψ ⌝

  ct : ∀ {n} → Term Ab n → V♯
  ct t = VCode.⌜ mapTm ι t ⌝ᵗ
```

<!--en-->
**Lemma** (`cd-subst`{.Agda}) A formula of type `Formula Ab n`{.Agda} has its arity in its type. Given a path `e : n ≡ n'`{.Agda} of arities, `subst (Formula Ab) e ψ`{.Agda} is the same formula transported to the other arity, and the lemma says that its code is the code of `ψ`{.Agda}, so the code does not notice how an arity is presented. **Proof** By path induction on `e`{.Agda}, using `J`{.Agda}. When `e`{.Agda} is reflexive, `substRefl`{.Agda} says that transport is the identity, and `cong cd`{.Agda} carries this path to the codes.
<!--zh-->
**引理** (`cd-subst`{.Agda}) 类型为 `Formula Ab n`{.Agda} 的公式把元数写在类型里。给定元数的路径 `e : n ≡ n'`{.Agda}，`subst (Formula Ab) e ψ`{.Agda} 是传送到另一个元数上的同一条公式，引理说它的码就是 `ψ`{.Agda} 的码，所以码不会察觉元数是怎样呈现的。**证明** 对 `e`{.Agda} 作路径归纳，用 `J`{.Agda}。当 `e`{.Agda} 是自反路径时，`substRefl`{.Agda} 说传送是恒等，`cong cd`{.Agda} 把这条路径送到码上。
<!--ja-->
**補題** (`cd-subst`{.Agda}) 型が `Formula Ab n`{.Agda} の論理式は、アリティを型の中に持つ。アリティのパス `e : n ≡ n'`{.Agda} が与えられると、`subst (Formula Ab) e ψ`{.Agda} は同じ論理式を別のアリティへ移したものであり、補題はその符号が `ψ`{.Agda} の符号であることを述べる。したがって符号はアリティがどう提示されているかに影響されない。**証明** `e`{.Agda} についてのパス帰納法により、`J`{.Agda} を用いる。`e`{.Agda} が反射的なとき、`substRefl`{.Agda} は輸送が恒等であることを述べ、`cong cd`{.Agda} がこのパスを符号へ移す。
<!--/-->

```agda
  cd-subst : ∀ {n n'} (e : n ≡ n') (ψ : Formula Ab n) → cd (subst (Formula Ab) e ψ) ≡ cd ψ
  cd-subst {n} e ψ = J (λ n' e' → cd (subst (Formula Ab) e' ψ) ≡ cd ψ)
    (cong cd (substRefl {B = Formula Ab} ψ)) e
```

</div>
</details>

<!--en-->
## Recap

The alphabet `Ab`{.Agda} names the members of a constructible set `W`{.Agda}, the embedding `ι`{.Agda} sends each name to the set it denotes, and `ι∈`{.Agda} certifies that this set belongs to `W`{.Agda}. Relabeling along `ι`{.Agda} turns terms and formulas over `Ab`{.Agda} into syntax over `V♯`{.Agda}, whose codes are `ct`{.Agda} and `cd`{.Agda}, and `cd-subst`{.Agda} shows that these codes do not depend on how an arity is presented.
<!--zh-->
## 小结

字母表 `Ab`{.Agda} 给可构造集合 `W`{.Agda} 的元素取名，嵌入 `ι`{.Agda} 把每个名字送到它所指的集合，`ι∈`{.Agda} 保证这个集合属于 `W`{.Agda}。沿 `ι`{.Agda} 重新标注，把 `Ab`{.Agda} 上的词项与公式变成 `V♯`{.Agda} 上的句法，它们的码是 `ct`{.Agda} 与 `cd`{.Agda}，而 `cd-subst`{.Agda} 说明这些码不依赖于元数是怎样呈现的。
<!--ja-->
## まとめ

アルファベット `Ab`{.Agda} は構成可能集合 `W`{.Agda} の要素に名前を付け、埋め込み `ι`{.Agda} は各名前をそれが指す集合に送り、`ι∈`{.Agda} はこの集合が `W`{.Agda} に属することを保証する。`ι`{.Agda} に沿った付け替えは、`Ab`{.Agda} 上の項と論理式を `V♯`{.Agda} 上の構文に変え、その符号が `ct`{.Agda} と `cd`{.Agda} である。`cd-subst`{.Agda} は、これらの符号がアリティの提示のされ方に依存しないことを示す。
<!--/-->
