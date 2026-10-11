{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe 5 (positive, no resizing).
-- Separation of any set of V♯ by a predicate valued in small ¬¬-stable
-- propositions (Ω₀), defined by direct recursion on the hierarchy, with its
-- membership characterization.  Together with LocallySmall (membership and
-- bounded quantifiers are Ω₀-valued) this gives Δ₀-separation.  Compare
-- V.Constructions.separate, which goes through the presentation ⟪ v ⟫ and
-- therefore through ΩResizing.

open import Base.Prelude

module Separation0 {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isDense; isNull; ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; null∧ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; seteq; glue; glue-β; sep; trunc; _∈_; 𝒮ᵥ; elimProp )
open import LocallySmall {ℓ} using ( Ω₀; isProp∈ )

open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

open import Cubical.Foundations.Equiv using ( fiber )
open import Cubical.Foundations.HLevels using ( isPropΠ; isPropΠ2; isProp× )

module _ (φ : V♯ → Ω₀) where

  -- the subset {x : X | φ (ix x)} of an index type is again an index type
  Sub : (X : Type ℓ) → (X → V♯) → Type ℓ
  Sub X ix = Σ[ x ∶ X ] ⟨ φ (ix x) ⟩♯

  transfer : {X Y : Type ℓ} {ix : X → V♯} {iy : Y → V♯}
           → ((x : X) → ∥ fiber iy (ix x) ∥♯[ ℓ ])
           → (u : Sub X ix) → ∥ fiber (λ (t : Sub Y iy) → iy (t .fst)) (ix (u .fst)) ∥♯[ ℓ ]
  transfer {iy = iy} f u = map♯
    (λ v → (v .fst , subst (λ w → ⟨ φ w ⟩♯) (sym (v .snd)) (u .snd)) , v .snd) (f (u .fst))

  separate : V♯ → V♯
  separate (sett X ix) = sett (Sub X ix) (λ u → ix (u .fst))
  separate (seteq X Y ix iy f g i) =
    seteq (Sub X ix) (Sub Y iy) (λ u → ix (u .fst)) (λ u → iy (u .fst)) (transfer f) (transfer g) i
  separate (glue P d h) = glue P d (λ p → separate (h p))
  separate (glue-β P d h p i) = glue-β P d (λ p → separate (h p)) p i
  separate (sep P d x y k i) = sep P d (separate x) (separate y) (λ p j → separate (k p j)) i
  separate (trunc x y p q i j) =
    trunc (separate x) (separate y) (λ k → separate (p k)) (λ k → separate (q k)) i j

  separate→ : (z v : V♯) → z ∈ᵗ separate v → (z ∈ᵗ v) × ⟨ φ z ⟩♯
  separate→ z = elimProp (λ v → isPropΠ λ _ → isProp× (isProp∈ z v) ⟨ φ z .fst ⟩isProp)
    settCase glueCase
    where
    settCase : (X : Type ℓ) (ix : X → V♯) → _ → z ∈ᵗ separate (sett X ix) → (z ∈ᵗ sett X ix) × ⟨ φ z ⟩♯
    settCase X ix _ = rec♯ ((z ∈ sett X ix) .fst ∧ φ z .fst)
      (null∧ ℓ ((z ∈ sett X ix) .fst) (φ z .fst) ((z ∈ sett X ix) .snd) (φ z .snd))
      λ u → ∣ u .fst .fst , u .snd ∣♯ , subst (λ w → ⟨ φ w ⟩♯) (u .snd) (u .fst .snd)
    glueCase : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → z ∈ᵗ separate (h p) → (z ∈ᵗ h p) × ⟨ φ z ⟩♯)
             → z ∈ᵗ separate (glue P d h) → (z ∈ᵗ glue P d h) × ⟨ φ z ⟩♯
    glueCase P d h ih m = (λ p → ih p (m p) .fst) , φ z .snd P d (λ p → ih p (m p) .snd)

  separate← : (z v : V♯) → z ∈ᵗ v → ⟨ φ z ⟩♯ → z ∈ᵗ separate v
  separate← z = elimProp (λ v → isPropΠ2 λ _ _ → isProp∈ z (separate v)) settCase glueCase
    where
    settCase : (X : Type ℓ) (ix : X → V♯) → _ → z ∈ᵗ sett X ix → ⟨ φ z ⟩♯ → z ∈ᵗ separate (sett X ix)
    settCase X ix _ m q = map♯ (λ u → (u .fst , subst (λ w → ⟨ φ w ⟩♯) (sym (u .snd)) q) , u .snd) m
    glueCase : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → z ∈ᵗ h p → ⟨ φ z ⟩♯ → z ∈ᵗ separate (h p))
             → z ∈ᵗ glue P d h → ⟨ φ z ⟩♯ → z ∈ᵗ separate (glue P d h)
    glueCase P d h ih m q p = ih p (m p) q
