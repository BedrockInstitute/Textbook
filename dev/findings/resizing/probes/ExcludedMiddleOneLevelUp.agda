{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-13, wave M5a of the route-2 migration): the material of the retired
-- chapter Base.ResizedLEM ("Excluded middle one level up") that concerns internal
-- excluded middle in the sheaf reading Ω♯⁺ ℓ, kept here verbatim from src at
-- 170b61b0 (only the imports changed). The book now reads the truth values of its
-- models in the stable reading Ω♯ (ℓ-suc ℓ), where excluded middle is free
-- (Base.InternalClassical.classical); in the sheaf reading it costs an atom:
--   (1) LEM♯⁺ ℓ and WLEM♯⁺ ℓ, internal (weak) excluded middle for Ω♯⁺ ℓ;
--   (2) Classical.excluded-middle: null resizing gives LEM♯⁺, with proof by cases
--       on any proposition one level up (Classical.byCases);
--   (3) LEM♯⁺↔NullResizing: internal excluded middle one level up is null resizing
--       ("resizing cannot be found inside");
--   (4) StableResizing↔WLEM♯⁺: its weak form is stable resizing;
--   (5) LEM↔LEM×LEM♯⁺ and WLEM↔WLEM×WLEM♯⁺: an external principle one level up
--       is the same principle one level down together with the internal principle
--       one level up.
-- The trilingual prose and the figure fig-excluded-middle-atoms are in
-- src/Base/ResizedLEM.lagda.md at 170b61b0.
open import Base.Prelude
module ExcludedMiddleOneLevelUp where

open import Base.DoubleNegationSheaf
  using ( isNull; null⊥; null→; null¬
        ; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯; null∥∥♯; decProp
        ; Ω♯⁺; ⟨_⟩♯; module Connectives )
open import Base.InternalClassical
  using ( null→stableˢ; byCasesˢ; decided-small; LEM; WLEM; LEM→isNull; lowerLEM; lowerWLEM )
open import Base.Resizing using ( NullResizing; StableResizing; lowerNull )

------------------------------------------------------------------------
-- (1) internal excluded middle one level up

LEM♯⁺ WLEM♯⁺ : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
LEM♯⁺ ℓ = (Q : Ω♯⁺ ℓ) → ⟨ Q ∨̃ ¬ Q ⟩♯
  where open Connectives {ℓ} {ℓ-suc ℓ}
WLEM♯⁺ ℓ = (Q : Ω♯⁺ ℓ) → ⟨ ¬ Q ∨̃ ¬ ¬ Q ⟩♯
  where open Connectives {ℓ} {ℓ-suc ℓ}

------------------------------------------------------------------------
-- (2) excluded middle under null resizing: the decision Q ∨̃ ¬ Q is null and
-- irrefutable but too large to be a test; its copy given by nr serves as the test

module Classical {ℓ : Level} (nr : NullResizing ℓ) where

  open Connectives {ℓ} {ℓ-suc ℓ}

  excluded-middle : LEM♯⁺ ℓ
  excluded-middle Q = null→stableˢ (D .fst) (nr (D .fst) (D .snd)) (D .snd)
    λ k → k ∣ inr (λ q → ⊥₀-rec (k ∣ inl q ∣♯)) ∣♯
    where

    D : Ω♯⁺ ℓ
    D = Q ∨̃ ¬ Q

  byCases : ∀ {ℓ'} (Q : hProp (ℓ-suc ℓ)) (Z : hProp ℓ') → isNull ℓ Z
          → (⟨ Q ⟩ → ⟨ Z ⟩) → ((⟨ Q ⟩ → ⊥₀) → ⟨ Z ⟩) → ⟨ Z ⟩
  byCases Q Z nZ f g = rec♯ Z nZ (⊎-rec (rec♯ Z nZ f) (λ n → g λ q → ⊥*-rec (n ∣ q ∣♯)))
    (excluded-middle (∥ ⟨ Q ⟩ ∥♯ₚ[ ℓ ] , null∥∥♯ ⟨ Q ⟩))

------------------------------------------------------------------------
-- (3) resizing cannot be found inside

LEM♯⁺→NullResizing : ∀ {ℓ} → LEM♯⁺ ℓ → NullResizing ℓ
LEM♯⁺→NullResizing iem A nA =
  decided-small A nA (map♯ (⊎-rec inl (λ n → inr λ a → ⊥*-rec (n a))) (iem (A , nA)))

LEM♯⁺↔NullResizing : ∀ {ℓ} → (LEM♯⁺ ℓ → NullResizing ℓ) × (NullResizing ℓ → LEM♯⁺ ℓ)
LEM♯⁺↔NullResizing = LEM♯⁺→NullResizing , Classical.excluded-middle

------------------------------------------------------------------------
-- (4) weak excluded middle is stable resizing

StableResizing→WLEM♯⁺ : ∀ {ℓ} → StableResizing ℓ → WLEM♯⁺ ℓ
StableResizing→WLEM♯⁺ {ℓ} sr Q = byCasesˢ (N .fst) (sr (N .fst) nN) ((¬ Q ∨̃ N) .fst) ((¬ Q ∨̃ N) .snd)
  (λ nnq → ∣ inr nnq ∣♯) (λ n → ∣ inl (λ q → ⊥₀-rec (n λ nq → nq q)) ∣♯)
  where

  open Connectives {ℓ} {ℓ-suc ℓ}
  N : Ω♯⁺ ℓ
  N = ¬ ¬ Q
  nN : isNull (ℓ-suc ℓ) (N .fst)
  nN = null→ (ℓ-suc ℓ) ⟨ (¬ Q) .fst ⟩ (⊥ .fst) (null⊥ (ℓ-suc ℓ))

WLEM♯⁺→StableResizing : ∀ {ℓ} → WLEM♯⁺ ℓ → StableResizing ℓ
WLEM♯⁺→StableResizing {ℓ} w A nA = decided-small A (lowerNull A nA) (map♯ decide (w (A , lowerNull A nA)))
  where

  open Connectives {ℓ} {ℓ-suc ℓ}
  decide : ⟨ ¬ (A , lowerNull A nA) ⟩♯ ⊎ ⟨ ¬ ¬ (A , lowerNull A nA) ⟩♯ → ⟨ A ⟩ ⊎ (⟨ A ⟩ → ⊥₀)
  decide (inl na)  = inr λ a → ⊥*-rec (na a)
  decide (inr nna) = inl (nA A (λ na → ⊥*-rec (nna λ a → ⊥₀-rec (na a))) λ a → a)

StableResizing↔WLEM♯⁺ : ∀ {ℓ} → (StableResizing ℓ → WLEM♯⁺ ℓ) × (WLEM♯⁺ ℓ → StableResizing ℓ)
StableResizing↔WLEM♯⁺ = StableResizing→WLEM♯⁺ , WLEM♯⁺→StableResizing

------------------------------------------------------------------------
-- (5) external excluded middle one level up splits

LEM↔LEM×LEM♯⁺ : ∀ {ℓ} → (LEM (ℓ-suc ℓ) → LEM ℓ × LEM♯⁺ ℓ) × (LEM ℓ × LEM♯⁺ ℓ → LEM (ℓ-suc ℓ))
LEM↔LEM×LEM♯⁺ {ℓ} = fwd , bwd
  where
  fwd : LEM (ℓ-suc ℓ) → LEM ℓ × LEM♯⁺ ℓ
  fwd em = lowerLEM em , λ Q → ∣ ⊎-rec inl (λ nq → inr λ q → ⊥₀-rec (nq q)) (em (Q .fst)) ∣♯

  bwd : LEM ℓ × LEM♯⁺ ℓ → LEM (ℓ-suc ℓ)
  bwd (em , iem) P = rec♯ (decProp P) (LEM→isNull em (decProp P))
    (⊎-rec inl (λ n → inr λ p → ⊥*-rec (n p))) (iem (P , LEM→isNull em P))

WLEM↔WLEM×WLEM♯⁺ : ∀ {ℓ} → (WLEM (ℓ-suc ℓ) → WLEM ℓ × WLEM♯⁺ ℓ) × (WLEM ℓ × WLEM♯⁺ ℓ → WLEM (ℓ-suc ℓ))
WLEM↔WLEM×WLEM♯⁺ {ℓ} = fwd , bwd
  where

  fwd : WLEM (ℓ-suc ℓ) → WLEM ℓ × WLEM♯⁺ ℓ
  fwd wem = lowerWLEM wem , λ Q → ∣ ⊎-rec (λ nq → inl λ q → ⊥₀-rec (nq q))
    (λ nnq → inr λ nq → ⊥₀-rec (nnq λ q → ⊥*-rec (nq q))) (wem (Q .fst)) ∣♯

  bwd : WLEM ℓ × WLEM♯⁺ ℓ → WLEM (ℓ-suc ℓ)
  bwd (wem , w) P = ⊎-rec (λ nc → inr λ np → nc (equivFun (c .snd) np))
    (λ nnc → inl λ p → nnc λ x → invEq (c .snd) x p) (wem (c .fst))
    where c = WLEM♯⁺→StableResizing w ((⟨ P ⟩ → ⊥₀) , isProp→ isProp⊥) (null¬ (ℓ-suc ℓ) ⟨ P ⟩)
