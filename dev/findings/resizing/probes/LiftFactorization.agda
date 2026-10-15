{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-13, wave M5a of the route-2 migration): the lift of the small truth
-- values into the sheaf reading Ω♯⁺ ℓ and its factorization through the stable
-- propositions one level up, kept here verbatim from src at 170b61b0 (only the imports
-- changed). The book's chain of truth values now has the two lifts liftHProp and
-- liftΩ♯ (Base.Resizing); the lift ↑⁺ into Ω♯⁺ ℓ and the inclusion Ω⁺♯→Ω♯⁺ left it.
--   (1) ↑⁺ : Ω♯ ℓ → Ω♯⁺ ℓ, from Base.DoubleNegationSheaf;
--   (2) NullResizing↔isEquiv↑⁺: null resizing is the statement that ↑⁺ is an
--       equivalence (from Base.Resizing);
--   (3) Ω⁺♯→Ω♯⁺ and isEmbeddingΩ⁺♯→Ω♯⁺: the stable propositions one level up,
--       written Ω⁺♯ in the retired prose, are a subtype of Ω♯⁺ ℓ (from Base.Resizing);
--   (4) isEquivΩ⁺♯→Ω♯⁺↔NullResizing: the inclusion alone is an equivalence exactly
--       under null resizing, so the collapse of the last link of ↑⁺ = inclusion ∘ liftΩ♯
--       already forces that of the first (from Base.ResizedLEM). The factorization
--       itself is AtomMap.factor.
-- The trilingual prose and the figure fig-chain-atoms are in src/Base/Resizing.lagda.md
-- and src/Base/ResizedLEM.lagda.md at 170b61b0.
open import Base.Prelude
module LiftFactorization where

open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isPropIsNull; isSetHProp♯; stable→null; Ω♯⁺; Ω♯; ⟨_⟩♯; Ω♯≡; Ω♯⁺≡; ∣_∣♯
        ; module Connectives )
open import Base.InternalClassical using ( null→stableˢ )
open import Base.Resizing using ( NullResizing; lowerNull )
open import ExcludedMiddleOneLevelUp using ( LEM♯⁺→NullResizing )

open import Cubical.Foundations.Equiv using ( isEquiv; secEq; propBiimpl→Equiv )
open import Cubical.Functions.Embedding using ( isEmbedding; injEmbedding )

------------------------------------------------------------------------
-- (1) the lift into the sheaf reading

↑⁺ : ∀ {ℓ} → Ω♯ ℓ → Ω♯⁺ ℓ
↑⁺ {ℓ} (Q , n) = (Lift {ℓ} {ℓ-suc ℓ} ⟨ Q ⟩ , isOfHLevelLift 1 ⟨ Q ⟩isProp)
               , λ P d f → lift (n P d λ p → lower (f p))

------------------------------------------------------------------------
-- (2) null resizing as the collapse of ↑⁺

NullResizing→isEquiv↑⁺ : ∀ {ℓ} → NullResizing ℓ → isEquiv (↑⁺ {ℓ})
NullResizing→isEquiv↑⁺ {ℓ} nr = isoToEquiv (iso ↑⁺ down up-down down-up) .snd
  where

  down : Ω♯⁺ ℓ → Ω♯ ℓ
  down (A , nA) = nr A nA .fst
                , λ P d f → equivFun (nr A nA .snd) (nA P d λ p → invEq (nr A nA .snd) (f p))

  up-down : (P : Ω♯⁺ ℓ) → ↑⁺ (down P) ≡ P
  up-down (A , nA) = Ω♯⁺≡ {ℓ} (λ q → invEq (nr A nA .snd) (lower q)) (λ a → lift (equivFun (nr A nA .snd) a))
  down-up : (T : Ω♯ ℓ) → down (↑⁺ T) ≡ T
  down-up T = Ω♯≡ (λ q → lower (invEq (nr (↑⁺ T .fst) (↑⁺ T .snd) .snd) q))
                  (λ q → equivFun (nr (↑⁺ T .fst) (↑⁺ T .snd) .snd) (lift q))

isEquiv↑⁺→NullResizing : ∀ {ℓ} → isEquiv (↑⁺ {ℓ}) → NullResizing ℓ
isEquiv↑⁺→NullResizing {ℓ} h A nA = T .fst , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ T .fst ⟩isProp
    (λ a → lower (subst ⟨_⟩♯ (sym p) a)) (λ t → subst ⟨_⟩♯ p (lift t))
  where

  T : Ω♯ ℓ
  T = invEq (↑⁺ , h) (A , nA)
  p : ↑⁺ T ≡ (A , nA)
  p = secEq (↑⁺ , h) (A , nA)

NullResizing↔isEquiv↑⁺ : ∀ {ℓ} → (NullResizing ℓ → isEquiv (↑⁺ {ℓ})) × (isEquiv (↑⁺ {ℓ}) → NullResizing ℓ)
NullResizing↔isEquiv↑⁺ = NullResizing→isEquiv↑⁺ , isEquiv↑⁺→NullResizing

------------------------------------------------------------------------
-- (3) the stable propositions one level up inside Ω♯⁺ ℓ

Ω⁺♯→Ω♯⁺ : ∀ {ℓ} → Ω♯ (ℓ-suc ℓ) → Ω♯⁺ ℓ
Ω⁺♯→Ω♯⁺ (A , nA) = A , lowerNull A nA

isEmbeddingΩ⁺♯→Ω♯⁺ : ∀ {ℓ} → isEmbedding (Ω⁺♯→Ω♯⁺ {ℓ})
isEmbeddingΩ⁺♯→Ω♯⁺ {ℓ} = injEmbedding (isSetHProp♯ ℓ (ℓ-suc ℓ))
  λ p → Σ≡Prop (isPropIsNull (ℓ-suc ℓ)) (cong (λ A → A .fst) p)

------------------------------------------------------------------------
-- (4) the last link of the chain

NullResizing→isEquivΩ⁺♯→Ω♯⁺ : ∀ {ℓ} → NullResizing ℓ → isEquiv (Ω⁺♯→Ω♯⁺ {ℓ})
NullResizing→isEquivΩ⁺♯→Ω♯⁺ {ℓ} nr = isoToEquiv (iso Ω⁺♯→Ω♯⁺ inv (λ _ → Ω♯⁺≡ (λ a → a) (λ a → a))
                                                            (λ _ → Ω♯≡ {ℓ-suc ℓ} (λ a → a) (λ a → a))) .snd
  where

  inv : Ω♯⁺ ℓ → Ω♯ (ℓ-suc ℓ)
  inv (A , nA) = A , stable→null (ℓ-suc ℓ) A (null→stableˢ A (nr A nA) nA)

isEquivΩ⁺♯→Ω♯⁺→NullResizing : ∀ {ℓ} → isEquiv (Ω⁺♯→Ω♯⁺ {ℓ}) → NullResizing ℓ
isEquivΩ⁺♯→Ω♯⁺→NullResizing {ℓ} h =
  LEM♯⁺→NullResizing λ Q → stable (Q ∨̃ ¬ Q) λ k → k ∣ inr (λ q → ⊥₀-rec (k ∣ inl q ∣♯)) ∣♯
  where
  open Connectives {ℓ} {ℓ-suc ℓ}

  e : Ω♯ (ℓ-suc ℓ) ≃ Ω♯⁺ ℓ
  e = Ω⁺♯→Ω♯⁺ , h

  stable : (A : Ω♯⁺ ℓ) → isIrrefutable ⟨ A ⟩♯ → ⟨ A ⟩♯
  stable A nna = subst ⟨_⟩♯ (secEq e A) (invEq e A .snd (invEq e A .fst) nnb λ b → b)
    where nnb : isIrrefutable ⟨ invEq e A ⟩♯
          nnb nb = nna λ a → nb (subst ⟨_⟩♯ (sym (secEq e A)) a)

isEquivΩ⁺♯→Ω♯⁺↔NullResizing : ∀ {ℓ} → (isEquiv (Ω⁺♯→Ω♯⁺ {ℓ}) → NullResizing ℓ)
                                    × (NullResizing ℓ → isEquiv (Ω⁺♯→Ω♯⁺ {ℓ}))
isEquivΩ⁺♯→Ω♯⁺↔NullResizing = isEquivΩ⁺♯→Ω♯⁺→NullResizing , NullResizing→isEquivΩ⁺♯→Ω♯⁺
