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
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Coding.CodeAlphabet {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; Term )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapTm )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member )
open import V.Coding {ℓ} Ωr using ( module VCode )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Foundations.Prelude using ( J; substRefl )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
```

## Embedding constants and coding syntax

```agda
module Alphabet (W : S) where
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
