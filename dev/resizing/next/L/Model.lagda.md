```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The constructible universe models ZFC
<!--zh-->
# 可构造宇宙是 ZFC 的模型
<!--ja-->
# 構成可能宇宙は ZFC のモデル
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Model {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
import FOL.ZFModel
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ )
open import L.Axioms.Basic {ℓ} Ωr using ( extensionalL; foundationL; hasEmptyL; hasPairL; hasUnionL )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-zero; numeralL-suc )
open import L.Axioms.Infinity {ℓ} Ωr using ( hasInfinityL )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL; hasReplacementL )
open import L.Axioms.Power {ℓ} Ωr using ( hasPowerL )
open import L.Choice.Transversal {ℓ} Ωr using ( hasChoiceL )

module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( isZFModel; isZFCModel )
```

```agda
L⊨ZF : isZFModel
L⊨ZF = record
  { extensional    = extensionalL
  ; foundation     = foundationL
  ; hasEmpty       = hasEmptyL
  ; hasPair        = hasPairL
  ; hasUnion       = hasUnionL
  ; hasSeparation  = hasSeparationL
  ; hasReplacement = hasReplacementL
  ; hasPower       = hasPowerL
  ; numeral        = numeralL
  ; numeral-zero   = numeralL-zero
  ; numeral-suc    = numeralL-suc
  ; hasInfinity    = hasInfinityL }

L⊨ZFC : isZFCModel
L⊨ZFC = record { zf = L⊨ZF ; hasChoice = hasChoiceL L⊨ZF }
```
