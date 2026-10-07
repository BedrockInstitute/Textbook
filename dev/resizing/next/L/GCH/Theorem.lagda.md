```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The constructible universe satisfies GCH
<!--zh-->
# 可构造宇宙满足 GCH
<!--ja-->
# 構成可能宇宙は GCH を満たす
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.GCH.Theorem {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import L.Model {ℓ} Ωr using ( L⊨ZF )
open import L.GCH {ℓ} Ωr using ( GCHStatement )
open import L.GCH.Assembly {ℓ} Ωr using ( gch-from-internal-bill )
open import L.GCH.StageInjection {ℓ} Ωr using ( stage-counted )
open import L.GCH.SuccessorIntoPowerSet {ℓ} Ωr using ( succ-into-power )
open import L.GCH.BoundedSubset {ℓ} Ωr using ( internal-bounded-subset )
```

```agda
L⊨GCH : GCHStatement L⊨ZF
L⊨GCH = gch-from-internal-bill L⊨ZF stage-counted internal-bounded-subset
          (succ-into-power L⊨ZF)
```
