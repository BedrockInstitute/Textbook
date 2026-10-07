```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The axiom of infinity in L
<!--zh-->
# L 中的无穷公理
<!--ja-->
# L における無限公理
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Axioms.Infinity {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( Ω♯; hProp♯≡; ∣_∣♯; map♯; module Connectives )
import FOL.ZFModel
open import FOL.ZFStructure using ( ZFStructure )
open import V.Constructions {ℓ} Ωr using ( sucV; ω; ω→; ω← )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL )
open import L.Ordinal {ℓ} Ωr using ( suc-ord; ω-ord )
open import L.Ordinal.Stages {ℓ} Ωr using ( ord∈Lset-suc )
open import L.Axioms.Basic {ℓ} Ωr using ( uniqueL )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
open ZFStructure 𝒮ʟ
open Connectives {ℓ}
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )
```

## Collecting the chain

```agda
ω∈L : ⟨ isL ω ⟩
ω∈L = ∣ sucV ω , (suc-ord ω-ord , ord∈Lset-suc ω ω-ord) ∣♯

ωʟ : S
ωʟ = ω , ω∈L

isNumeralL : S → Ω♯ ℓ
isNumeralL x = ∃̃[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] x ≈ˢ numeralL (lower n)

ω-specL : (x : S) → (x ∈ˢ ωʟ) ≡ isNumeralL x
ω-specL x = hProp♯≡
  (λ h → map♯ (λ t → lift (t .fst) , (t .snd ∙ sym (numeralL-fst (t .fst)))) (ω→ h))
  (λ h → ω← (map♯ (λ t → lower (t .fst) , (t .snd ∙ numeralL-fst (lower (t .fst)))) h))

hasInfinityL : isContr (SetOf isNumeralL)
hasInfinityL = uniqueL isNumeralL (ωʟ , ω-specL)
```
