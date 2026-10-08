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
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter takes the indices of the members of a constructible set as an alphabet of constants, with an embedding that sends each index to the member it denotes. Relabeling along the embedding gives the code `ct`{.Agda} of a term and the code `cd`{.Agda} of a formula over that alphabet, and `cd-subst`{.Agda} records that the code is unchanged when a formula is transported across an equality of arities. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把可构造集合的成员的下标取作常元的字母表，并给出把每个下标送到它所指成员的嵌入。沿该嵌入重新标注常元，就得到该字母表上项的码 `ct`{.Agda} 与公式的码 `cd`{.Agda}；`cd-subst`{.Agda} 记录了把公式沿元数的相等传送时，其码保持不变。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能集合の要素の添字を定数のアルファベットとして取り、各添字をそれが指す要素に送る埋め込みを与える。この埋め込みに沿って定数を付け替えると、そのアルファベット上の項の符号 `ct`{.Agda} と論理式の符号 `cd`{.Agda} が得られる。`cd-subst`{.Agda} は、論理式をアリティの等式に沿って移しても符号が変わらないことを記録する。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.CodeAlphabet {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; Term )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapTm )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} (Ω♯r→Ω₀r Ωr) using ( ⟪_⟫; ⟪_⟫↪; member )
open import V.Coding {ℓ} (Ω♯r→Ω₀r Ωr) using ( module VCode )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Foundations.Prelude using ( J; substRefl )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Alphabet (W : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Ab : Type ℓ
  Ab = ⟪ W .fst ⟫

  ι : Ab → V♯
  ι = ⟪ W .fst ⟫↪

  ι∈ : (q : Ab) → ι q ∈ᵗ W .fst
  ι∈ q = member (W .fst) q

  cd : ∀ {n} → Formula Ab n → V♯
  cd ψ = VCode.⌜ mapFo ι ψ ⌝

  ct : ∀ {n} → Term Ab n → V♯
  ct t = VCode.⌜ mapTm ι t ⌝ᵗ

  cd-subst : ∀ {n n'} (e : n ≡ n') (ψ : Formula Ab n) → cd (subst (Formula Ab) e ψ) ≡ cd ψ
  cd-subst {n} e ψ = J (λ n' e' → cd (subst (Formula Ab) e' ψ) ≡ cd ψ)
    (cong cd (substRefl {B = Formula Ab} ψ)) e
```

</div>
</details>

