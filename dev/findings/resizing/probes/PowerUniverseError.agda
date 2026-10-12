{-# OPTIONS --cubical --safe --guardedness #-}
-- EXPECT: fail
-- Probe 3 (expected to FAIL).
-- The naive power set of `sett X ix` indexes subsets by X → hProp ℓ, a type at
-- level ℓ-suc ℓ.  The constructor `sett` only accepts index types at level ℓ,
-- so the definition is rejected by the universe checker.  V.Constructions.𝒫V
-- avoids this exactly by indexing with ⟪ v ⟫ → Ω, where Ω : Type ℓ comes from
-- ΩResizing (ℓ-suc ℓ) ℓ.

open import Base.Prelude

module PowerUniverseError {ℓ : Level} where

open import V.Hierarchy {ℓ} using ( V♯; sett )

𝒫 : (X : Type ℓ) (ix : X → V♯) → V♯
𝒫 X ix = sett (X → hProp ℓ) (λ φ → sett (Σ[ x ∶ X ] ⟨ φ x ⟩) (λ u → ix (u .fst)))
