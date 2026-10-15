{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-13, wave M5a of the route-2 migration): the inner and outer parts of a
-- proposition and the two atoms "outside the sheaf", kept here verbatim from src at
-- 170b61b0 (only the imports changed). They left the book because a principle about the
-- outer parts collapses to the top row of the grid (guide, section 4: every top-row
-- principle is equivalent to its restriction to irrefutable propositions).
--   (1) split: every proposition is its inner part ¬ ¬ A together with its outer part
--       (¬ ¬ A) ⇒ A, and irrefutableOuter: the outer part is irrefutable;
--   (2) Ω♭ ℓ, the irrefutable propositions (the outer parts), and hProp≃ΣΩ♭: the
--       propositions of a level are a dependent sum of a small truth value and a family
--       of outer parts over its proofs (Decomposition);
--   (3) CoveredResizing (copies of propositions covered by irrefutable ones; free for
--       null propositions, coveredNull→hasSize) and Ω♭Resizing (the outer parts are
--       essentially small), both from Base.Resizing;
--   (4) LEM→CoveredResizing and LEM→Ω♭Resizing, from Base.ResizedLEM.
-- The trilingual prose and the figures fig-inner-outer-parts and fig-resizing-atoms (the
-- former map of the five atoms) are in src/Base/Resizing.lagda.md at 170b61b0.
open import Base.Prelude
module OuterPart where

-- The logic on hProp that Base.Prelude exported before wave L1 (2026-10-15),
-- imported here so that this probe keeps its original statements.
open import Cubical.HITs.PropositionalTruncation
  using ( ∥_∥₁; ∣_∣₁; squash₁ ) renaming ( rec to rec₁; map to map₁ )
open import Cubical.Functions.Logic
  using ( ∥_∥ₚ; ⊤; ∀[]-syntax; ∀[∶]-syntax; ∃[]-syntax; ∃[∶]-syntax )
  renaming ( _⇒_ to infixr 10 _⇒_; ¬_ to infix 13 ¬_; _⊓_ to infixr 12 _∧_; _⊔_ to infixr 12 _∨_ )
open import Cubical.Foundations.HLevels using ( isSetHProp; inhProp→isContr; Π-contractDom )

⊥ : ∀ {ℓ} → hProp ℓ
⊥ = ⊥* , isProp⊥*


open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isSetHProp♯; ∥_∥♯[_]; map♯; rec♯; null¬; Ω♯; ⟨_⟩♯; Ω♯≡ )
open import Base.InternalClassical using ( hasSize; decided-small; LEM; LEM→isNull )
open import Base.Resizing using ( isEssSmall )

open import Cubical.Foundations.Equiv using ( compEquiv; propBiimpl→Equiv )
open import Cubical.Data.Sigma using ( Σ-cong-equiv-snd )

------------------------------------------------------------------------
-- (1) the inner part and the outer part of a proposition

split : ∀ {ℓ} (A : hProp ℓ) → ⟨ A ⟩ ≃ (⟨ ¬ ¬ A ⟩ × ⟨ (¬ ¬ A) ⇒ A ⟩)
split A = propBiimpl→Equiv ⟨ A ⟩isProp (isProp× ⟨ ¬ ¬ A ⟩isProp ⟨ (¬ ¬ A) ⇒ A ⟩isProp)
  (λ a → (λ na → na a) , (λ _ → a)) (λ u → u .snd (u .fst))

irrefutableOuter : ∀ {ℓ} (A : hProp ℓ) → isIrrefutable ⟨ (¬ ¬ A) ⇒ A ⟩
irrefutableOuter A k = k λ nna → ⊥₀-rec (nna λ a → k λ _ → a)

------------------------------------------------------------------------
-- (2) the outer parts and the decomposition of hProp ℓ

Ω♭ : (ℓ : Level) → Type (ℓ-suc ℓ)
Ω♭ ℓ = Σ[ Q ∶ hProp ℓ ] isIrrefutable ⟨ Q ⟩

private module Decomposition {ℓ : Level} where

  innerPart : hProp ℓ → Ω♯ ℓ
  innerPart Q = (¬ ¬ Q) , null¬ ℓ ⟨ ¬ Q ⟩

  Fibre : Ω♯ ℓ → Type (ℓ-suc ℓ)
  Fibre R = Σ[ Q ∶ hProp ℓ ] (innerPart Q ≡ R)

  open import Cubical.Data.Sigma using ( ΣPathP )
  open import Cubical.Foundations.Prelude using ( isProp→PathP )

  byFibres : hProp ℓ ≃ (Σ[ R ∶ Ω♯ ℓ ] Fibre R)
  byFibres = isoToEquiv (iso (λ Q → innerPart Q , Q , refl) (λ u → u .snd .fst) back (λ _ → refl))
    where

    back : (u : Σ[ R ∶ Ω♯ ℓ ] Fibre R) → (innerPart (u .snd .fst) , u .snd .fst , refl) ≡ u
    back (R , Q , p) = ΣPathP (p , ΣPathP (refl , isProp→PathP (λ i → isSetHProp♯ ℓ ℓ (innerPart Q) (p i)) refl p))

  fibre≃ : (R : Ω♯ ℓ) → Fibre R ≃ (⟨ R ⟩♯ → Ω♭ ℓ)

  fibre≃ R = isoToEquiv (iso to from to-from from-to)
    where
    to : Fibre R → ⟨ R ⟩♯ → Ω♭ ℓ
    to (Q , p) r = Q , subst ⟨_⟩♯ (sym p) r

    gather : (⟨ R ⟩♯ → Ω♭ ℓ) → hProp ℓ
    gather f = (Σ[ r ∶ ⟨ R ⟩♯ ] ⟨ f r .fst ⟩) , isPropΣ ⟨ R .fst ⟩isProp (λ r → ⟨ f r .fst ⟩isProp)

    from : (⟨ R ⟩♯ → Ω♭ ℓ) → Fibre R
    from f = gather f , Ω♯≡ (λ nn → R .snd (R .fst) (λ nr → nn λ s → nr (s .fst)) (λ r → r))
                            (λ r k → f r .snd λ x → k (r , x))

    to-from : (f : ⟨ R ⟩♯ → Ω♭ ℓ) → to (from f) ≡ f
    to-from f = funExt λ r → Σ≡Prop (λ _ → isPropΠ λ _ → isProp⊥)
      (⇔toPath (λ s → subst (λ r' → ⟨ f r' .fst ⟩) (⟨ R .fst ⟩isProp (s .fst) r) (s .snd)) (λ x → r , x))

    from-to : (u : Fibre R) → from (to u) ≡ u
    from-to (Q , p) = Σ≡Prop (λ _ → isSetHProp♯ ℓ ℓ _ _)
      (⇔toPath (λ s → s .snd) (λ q → subst ⟨_⟩♯ p (λ nq → nq q) , q))

hProp≃ΣΩ♭ : ∀ {ℓ} → hProp ℓ ≃ (Σ[ R ∶ Ω♯ ℓ ] (⟨ R ⟩♯ → Ω♭ ℓ))
hProp≃ΣΩ♭ = compEquiv byFibres (Σ-cong-equiv-snd fibre≃)
  where open Decomposition

------------------------------------------------------------------------
-- (3) the two atoms outside the sheaf

CoveredResizing : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
CoveredResizing ℓ = (P : hProp (ℓ-suc ℓ)) → ∥ ⟨ P ⟩ ∥♯[ ℓ ] → hasSize ℓ P

coveredNull→hasSize : ∀ {ℓ ℓp} (P : hProp ℓp) → isNull ℓ P → ∥ ⟨ P ⟩ ∥♯[ ℓ ] → hasSize ℓ P
coveredNull→hasSize P nP t = decided-small P nP (map♯ inl t)

Ω♭Resizing : (ℓ : Level) → Type (ℓ-suc ℓ)
Ω♭Resizing ℓ = isEssSmall (Ω♭ ℓ)

------------------------------------------------------------------------
-- (4) excluded middle gives both

LEM→CoveredResizing : ∀ {ℓ} → LEM ℓ → CoveredResizing ℓ
LEM→CoveredResizing {ℓ} em P t = ⊤ , propBiimpl→Equiv ⟨ P ⟩isProp ⟨ ⊤ {ℓ} ⟩isProp (λ _ → tt*)
  (λ _ → rec♯ P (LEM→isNull em P) (λ p → p) t)

LEM→Ω♭Resizing : ∀ {ℓ} → LEM ℓ → Ω♭Resizing ℓ
LEM→Ω♭Resizing {ℓ} em = ⊤* , isoToEquiv (iso (λ _ → ⊤ , λ k → k tt*) (λ _ → tt*) collapse (λ _ → refl))
  where

  collapse : (D : Ω♭ ℓ) → (⊤ , λ k → k tt*) ≡ D
  collapse (Q , d) = Σ≡Prop (λ _ → isPropΠ λ _ → isProp⊥)
    (⇔toPath (λ _ → ⊎-rec (λ q → q) (λ nq → ⊥₀-rec (d nq)) (em Q)) (λ _ → tt*))
