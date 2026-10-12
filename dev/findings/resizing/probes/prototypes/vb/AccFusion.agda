{-# OPTIONS --cubical --safe #-}
-- Fusion candidate for Foundation: sheafified accessibility.
--
-- Accᶜ has the ordinary accessibility constructor `acc` (structural induction,
-- definitional computation) together with the sheaf constructors of ♯/V𝔅
-- (glue, glue-β, sep, trunc).  Hence:
--   * it is a proposition (isPropAccᶜ) and a sheaf, so it is null;
--   * every set of V𝔅 is Accᶜ-accessible, with no axiom at all (wfᶜ);
--   * its eliminator into null propositions is ∈-induction (Foundation);
--   * structural recursion into any sheaf-set family is available, with the
--     defining equation definitional on `acc` and propositional in general.
module AccFusion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Path using (isProp→SquareP)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Functions.Logic using (isProp⟨⟩)

open import Null
open import Sharp using (isSheafSet)

private variable ℓa ℓr ℓy ℓz : Level

module Sheafified {A : Type ℓa} (_<_ : A → A → Type ℓr) (ℓ₀ : Level) where

  data Accᶜ : A → Type (ℓ-max (ℓ-max ℓa ℓr) (ℓ-suc ℓ₀)) where
    acc    : {x : A} → ((y : A) → y < x → Accᶜ y) → Accᶜ x
    glue   : {x : A} (P : hProp ℓ₀) → ¬¬ ⟨ P ⟩ → (⟨ P ⟩ → Accᶜ x) → Accᶜ x
    glue-β : {x : A} (P : hProp ℓ₀) (d : ¬¬ ⟨ P ⟩) (h : ⟨ P ⟩ → Accᶜ x) (p : ⟨ P ⟩)
           → glue P d h ≡ h p
    sep    : {x : A} (P : hProp ℓ₀) → ¬¬ ⟨ P ⟩ → (a b : Accᶜ x) → (⟨ P ⟩ → a ≡ b) → a ≡ b
    trunc  : {x : A} → isSet (Accᶜ x)

  WellFoundedᶜ : Type (ℓ-max (ℓ-max ℓa ℓr) (ℓ-suc ℓ₀))
  WellFoundedᶜ = (x : A) → Accᶜ x

  -- Structural recursion into a family of sheaf sets.
  module Rec {Y : A → Type ℓy} (S : (x : A) → isSheafSet ℓ₀ (Y x))
             (step : (x : A) → ((y : A) → y < x → Y y) → Y x) where
    private module SY (x : A) = isSheafSet (S x)

    rec : {x : A} → Accᶜ x → Y x
    rec {x} (acc f) = step x (λ y r → rec (f y r))
    rec {x} (glue P d h) = SY.glueY x P d (λ p → rec (h p))
    rec {x} (glue-β P d h p i) = SY.glueYβ x P d (λ p → rec (h p)) p i
    rec {x} (sep P d a b k i) = SY.sepY x P d (rec a) (rec b) (λ p j → rec (k p j)) i
    rec {x} (trunc a b p q i j) = SY.setY x (rec a) (rec b) (cong rec p) (cong rec q) i j

    -- definitional on acc
    rec-acc : {x : A} (f : (y : A) → y < x → Accᶜ y) → rec (acc f) ≡ step x (λ y r → rec (f y r))
    rec-acc f = refl

  -- Elimination into propositions (dependent), the glue case explicit.
  module ElimProp {Z : {x : A} → Accᶜ x → Type ℓz} (pZ : {x : A} (a : Accᶜ x) → isProp (Z a))
    (acc* : {x : A} (f : (y : A) → y < x → Accᶜ y) → ((y : A) (r : y < x) → Z (f y r)) → Z (acc f))
    (glue* : {x : A} (P : hProp ℓ₀) (d : ¬¬ ⟨ P ⟩) (h : ⟨ P ⟩ → Accᶜ x)
           → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h)) where

    elim : {x : A} (a : Accᶜ x) → Z a
    elim (acc f) = acc* f (λ y r → elim (f y r))
    elim (glue P d h) = glue* P d h (λ p → elim (h p))
    elim (glue-β P d h p i) =
      isProp→PathP (λ i → pZ (glue-β P d h p i)) (glue* P d h (λ p → elim (h p))) (elim (h p)) i
    elim (sep P d a b k i) = isProp→PathP (λ i → pZ (sep P d a b k i)) (elim a) (elim b) i
    elim (trunc a b p q i j) =
      isProp→SquareP (λ i j → pZ (trunc a b p q i j))
        (λ _ → elim a) (λ _ → elim b) (cong elim p) (cong elim q) i j

  -- Accᶜ x is a proposition.
  isPropAccᶜ : {x : A} → isProp (Accᶜ x)
  isPropAccᶜ a = ElimProp.elim {Z = λ {y} a → (b : Accᶜ y) → a ≡ b}
    (λ a → isPropΠ λ b → trunc a b) accCase glueCase a
    where
    accCase : {x : A} (f : (y : A) → y < x → Accᶜ y)
            → ((y : A) (r : y < x) (b : Accᶜ y) → f y r ≡ b) → (b : Accᶜ x) → acc f ≡ b
    accCase {x} f ihf = go
      where
      go : (b : Accᶜ x) → acc f ≡ b
      go (acc g) = cong acc (funExt λ y → funExt λ r → ihf y r (g y r))
      go (glue P d k) = sep P d (acc f) (glue P d k) λ p → go (k p) ∙ sym (glue-β P d k p)
      go (glue-β P d k p i) =
        isProp→PathP (λ i → trunc (acc f) (glue-β P d k p i))
          (sep P d (acc f) (glue P d k) λ p → go (k p) ∙ sym (glue-β P d k p)) (go (k p)) i
      go (sep P d a b k i) = isProp→PathP (λ i → trunc (acc f) (sep P d a b k i)) (go a) (go b) i
      go (trunc a b p q i j) =
        isProp→SquareP (λ i j → trunc (acc f) (trunc a b p q i j))
          (λ _ → go a) (λ _ → go b) (cong go p) (cong go q) i j
    glueCase : {x : A} (P : hProp ℓ₀) (d : ¬¬ ⟨ P ⟩) (h : ⟨ P ⟩ → Accᶜ x)
             → ((p : ⟨ P ⟩) (b : Accᶜ x) → h p ≡ b) → (b : Accᶜ x) → glue P d h ≡ b
    glueCase P d h ih b = sep P d (glue P d h) b λ p → glue-β P d h p ∙ ih p b

  Accᶜₚ : A → hProp (ℓ-max (ℓ-max ℓa ℓr) (ℓ-suc ℓ₀))
  Accᶜₚ x = Accᶜ x , isPropAccᶜ

  -- It is null: gluing is a constructor.
  isNullAccᶜ : (x : A) → isNull ℓ₀ (Accᶜₚ x)
  isNullAccᶜ x P d f = glue P d f

  -- Inversion, structurally (the target is again a sheaf set).
  access : {x : A} → Accᶜ x → (y : A) → y < x → Accᶜ y
  access (acc f) y r = f y r
  access (glue P d h) y r = glue P d (λ p → access (h p) y r)
  access (glue-β P d h p i) y r = glue-β P d (λ p → access (h p) y r) p i
  access (sep P d a b k i) y r = sep P d (access a y r) (access b y r) (λ p j → access (k p j) y r) i
  access (trunc a b p q i j) y r =
    trunc (access a y r) (access b y r) (λ k → access (p k) y r) (λ k → access (q k) y r) i j

  -- The general recursion law: every proof computes like acc.
  module RecLaw {Y : A → Type ℓy} (S : (x : A) → isSheafSet ℓ₀ (Y x))
                (step : (x : A) → ((y : A) → y < x → Y y) → Y x) where
    open Rec S step

    rec-eq : {x : A} (a : Accᶜ x) → rec a ≡ step x (λ y r → rec (access a y r))
    rec-eq {x} a = cong rec (isPropAccᶜ a (acc (access a)))

  -- Induction into null propositions: this is Foundation.
  induction : (wf : WellFoundedᶜ) (Z : A → hProp ℓz) → ((x : A) → isNull ℓ₀ (Z x))
            → ((x : A) → ((y : A) → y < x → ⟨ Z y ⟩) → ⟨ Z x ⟩) → (x : A) → ⟨ Z x ⟩
  induction wf Z nZ step x = go (wf x)
    where
    go : {x : A} → Accᶜ x → ⟨ Z x ⟩
    go = ElimProp.elim {Z = λ {x} _ → ⟨ Z x ⟩} (λ {x} _ → isProp⟨⟩ (Z x))
      (λ {x} f ih → step x ih) (λ {x} P d h ih → nZ x P d ih)

  -- Host accessibility implies the sheafified one.
  module FromAcc where
    open import Cubical.Induction.WellFounded using (Acc; acc)
    fromAcc : {x : A} → Acc _<_ x → Accᶜ x
    fromAcc (Acc.acc r) = acc (λ y s → fromAcc (r y s))

  -- No host-level infinite descent.
  no-descent : WellFoundedᶜ → (f : ℕ → A) → ¬ ((n : ℕ) → f (suc n) < f n)
  no-descent wf f desc = induction wf Avoid nullAvoid step (f zero) zero refl
    where
    Avoid : A → hProp ℓa
    Avoid x = ((n : ℕ) → f n ≡ x → ⊥) , isPropΠ2 λ _ _ → ⊥.isProp⊥
    nullAvoid : (x : A) → isNull ℓ₀ (Avoid x)
    nullAvoid x P d g n e = ⊥.rec (d λ p → g p n e)
    step : (x : A) → ((y : A) → y < x → ⟨ Avoid y ⟩) → ⟨ Avoid x ⟩
    step x ih n e = ih (f (suc n)) (subst (f (suc n) <_) e (desc n)) (suc n) refl
