{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, design round): the description principle on the present carrier.
-- Description = isSheaf (ℓ-suc ℓ) V♯ (round 3). Under it, with the stable reading on V♯
-- itself and no completion:
--   (V1) extraction and stable resizing (round 3, restated);
--   (V2) the least ordinal of a ¬¬-inhabited stable class, as data (round 3, LeastV);
--   (V3) replacement in the stable reading: ¬¬-unique values on a presented set collect
--        into a set, with the stable image specification;
--   (V4) classical decisions of stable questions into null goals, from sr alone;
--   (V5) the small copy of the ¬¬-constructible class, from sr alone.
-- Foundation keeps its present statement, since the carrier does not change.
open import Base.Prelude
module DescriptionV {ℓ : Level} where

open import Base.DoubleNegationSheaf using ( isNull; ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; ∥∥♯→¬¬ )
open import Base.InternalClassical using ( hasSize; byCasesˢ )
open import Base.Resizing using ( StableResizing; Ω♯Resizing )
open import V.Hierarchy {ℓ} using ( V♯; sett; foundationV )
open import StableLogic {ℓ}
open import StableTruth {ℓ} using ( ∈⁺ )
open import ExtractionTransfer {ℓ} using ( Extraction; Unique )
open import Description {ℓ} using ( Description; description→E; description→sr; module LeastV )
open import LSheafified {ℓ} using ( module Constructible )

-- the carrier keeps its foundation certificate
foundation = foundationV

module Under (d : Description) where
  -- (V1)
  ex : Extraction V♯
  ex = description→E d
  sr : StableResizing ℓ
  sr = description→sr d

  -- (V2) the least ordinal of a ¬¬-inhabited stable class of ordinals, as data
  module Least = LeastV ex

  -- (V3) replacement for a presented set, in the stable reading
  module Replacement (X : Type ℓ) (ix : X → V♯) (φ : V♯ → V♯ → Ω⁺)
    (unique : (x : X) → Unique (φ (ix x)))
    (exists : (x : X) → ⟨ ¬ ¬ (∃[ y ∶ V♯ ] φ (ix x) y .fst) ⟩) where

    value : X → V♯
    value x = ex (φ (ix x)) (unique x) (exists x) .fst

    value-spec : (x : X) → ⟨ φ (ix x) (value x) ⟩♯
    value-spec x = ex (φ (ix x)) (unique x) (exists x) .snd

    image : V♯
    image = sett X value

    Img : V♯ → Ω⁺
    Img y = ∃⁺ λ x' → ∈⁺ x' (sett X ix) ∧⁺ φ x' y

    image-spec : (y : V♯) → ∈⁺ y image ≡ Img y
    image-spec y = Ω⁺≡ to from
      where
      to : ⟨ ∈⁺ y image ⟩♯ → ⟨ Img y ⟩♯
      to m k = ∥∥♯→¬¬ m (rec₁ isProp⊥ λ { (x , p) →
        k ∣ ix x , ∣ x , refl ∣♯ , subst (λ v → ⟨ φ (ix x) v ⟩♯) p (value-spec x) ∣₁ })
      from : ⟨ Img y ⟩♯ → ⟨ ∈⁺ y image ⟩♯
      from q = stable (∈⁺ y image) λ k → q (rec₁ isProp⊥ λ { (x' , m , f) →
        ∥∥♯→¬¬ m (rec₁ isProp⊥ λ { (x , p) →
          k ∣ x , unique x (value x) y (value-spec x) (subst (λ v → ⟨ φ v y ⟩♯) (sym p) f) ∣♯ }) })

-- (V4) a stable question is decided into any null goal, from sr alone
module Decide (sr : StableResizing ℓ) where
  decide : ∀ {ℓ'} (Q : Ω⁺) (Z : hProp ℓ') → isNull ℓ Z → (⟨ Q ⟩♯ → ⟨ Z ⟩) → (⟨ ¬ Q .fst ⟩ → ⟨ Z ⟩) → ⟨ Z ⟩
  decide Q Z nZ = byCasesˢ (Q .fst) (sr (Q .fst) (Q .snd)) Z nZ

-- (V5) the ¬¬-constructible class and its small copy, from sr and Ω♯r
module Small (sr : StableResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
  open Constructible Ω♯r using ( Ord )
  open import L.Constructible {ℓ} Ω♯r using ( Lset )

  isL₀ : V♯ → Ω⁺
  isL₀ a = ∃⁺ λ α → Ord α ∧⁺ ∈⁺ a (Lset α)

  rsz : (a : V♯) → hasSize ℓ (isL₀ a .fst)
  rsz a = sr (isL₀ a .fst) (isL₀ a .snd)
