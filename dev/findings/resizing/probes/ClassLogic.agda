{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, round 5): classes of the sheafified carrier V⁺, for class forcing,
-- second-order frameworks (GBC, KM) and the geology targets.  Checked here:
--   (K1) classes V⁺ → Ω⁺ are the classes of V♯: restriction along η is an equivalence;
--   (K2) under StableResizing alone, Ω⁺ ≃ Ω♯ ℓ, so the type of classes is equivalent to the
--        level-(ℓ+1) type V♯ → Ω♯ ℓ: class quantifiers land in Ω⁺ (impredicative, KM-style
--        comprehension is a definition), and a class unique up to ¬¬ is extracted by
--        comprehension; no principle one level up is used;
--   (K3) for host-level descriptions one level up the exact cost is StableResizing (ℓ-suc ℓ):
--        Ω⁺ is a ¬¬-sheaf at level ℓ+2 if and only if StableResizing (ℓ-suc ℓ).
open import Base.Prelude
module ClassLogic {ℓ : Level} where

open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯; isSheaf; isIrrefutable; stable→null )
open import Base.InternalClassical using ( hasSize )
open import Base.Resizing using ( StableResizing; liftΩ♯; StableResizing→isEquivLiftΩ♯ )
open import V.Hierarchy {ℓ} using ( V♯ )
open import StableLogic {ℓ}
open import SheafifiedV {ℓ}
open import LSheafified {ℓ} using ( pull; pull-η )

open import Cubical.Foundations.Equiv using ( secEq; retEq; propBiimpl→Equiv )
import Cubical.HITs.PropositionalTruncation as PT
open PT using ( ∥_∥₁; ∣_∣₁ )

------------------------------------------------------------------------
-- (K1) classes of V⁺ are classes of V♯

Cls : Type (ℓ-suc (ℓ-suc ℓ))
Cls = V⁺ → Ω⁺

restrict : Cls → (V♯ → Ω⁺)
restrict C a = C (η a)

restrict-pull : (c : V♯ → Ω⁺) → restrict (pull c) ≡ c
restrict-pull c = funExt (pull-η c)

pull-restrict : (C : Cls) → pull (restrict C) ≡ C
pull-restrict C = funExt (ptwise (pull (restrict C)) C (pull-η (restrict C)))

Cls≃ : Cls ≃ (V♯ → Ω⁺)
Cls≃ = isoToEquiv (iso restrict pull restrict-pull pull-restrict)

------------------------------------------------------------------------
-- (K2) under StableResizing, classes form a type of level ℓ+1

module WithSR (sr : StableResizing ℓ) where
  Ω≃ : Ω♯ ℓ ≃ Ω⁺
  Ω≃ = liftΩ♯ , StableResizing→isEquivLiftΩ♯ sr

  Cls₀ : Type (ℓ-suc ℓ)
  Cls₀ = V♯ → Ω♯ ℓ

  toCls : Cls₀ → Cls
  toCls c = pull λ a → liftΩ♯ (c a)

  fromCls : Cls → Cls₀
  fromCls C a = invEq Ω≃ (C (η a))

  to-from : (C : Cls) → toCls (fromCls C) ≡ C
  to-from C = funExt (ptwise (toCls (fromCls C)) C λ a →
    pull-η (λ a → liftΩ♯ (fromCls C a)) a ∙ secEq Ω≃ (C (η a)))

  from-to : (c : Cls₀) → fromCls (toCls c) ≡ c
  from-to c = funExt λ a → cong (invEq Ω≃) (pull-η (λ a → liftΩ♯ (c a)) a) ∙ retEq Ω≃ (c a)

  -- class quantifiers with truth values in Ω⁺
  ∀ᶜ ∃ᶜ : (Cls → Ω⁺) → Ω⁺
  ∀ᶜ F = ∀⁺ λ (c : Cls₀) → F (toCls c)
  ∃ᶜ F = ∃⁺ λ (c : Cls₀) → F (toCls c)

  ∀ᶜ-intro : {F : Cls → Ω⁺} → ((C : Cls) → ⟨ F C ⟩♯) → ⟨ ∀ᶜ F ⟩♯
  ∀ᶜ-intro f c = f (toCls c)

  ∀ᶜ-elim : {F : Cls → Ω⁺} → ⟨ ∀ᶜ F ⟩♯ → (C : Cls) → ⟨ F C ⟩♯
  ∀ᶜ-elim {F} h C = subst (λ C → ⟨ F C ⟩♯) (to-from C) (h (fromCls C))

  ∃ᶜ-intro : {F : Cls → Ω⁺} (C : Cls) → ⟨ F C ⟩♯ → ⟨ ∃ᶜ F ⟩♯
  ∃ᶜ-intro {F} C f k = k (fromCls C , subst (λ C → ⟨ F C ⟩♯) (sym (to-from C)) f)

  ∃ᶜ-elim : {F : Cls → Ω⁺} {A : Ω⁺} → ((C : Cls) → ⟨ F C ⟩♯ → ⟨ A ⟩♯) → ⟨ ∃ᶜ F ⟩♯ → ⟨ A ⟩♯
  ∃ᶜ-elim {A = A} g nn = stable A λ na → nn (λ { (c , f) → na (g (toCls c) f) })

  -- impredicative comprehension: a condition quantifying over all classes defines a class
  kmClass : (V⁺ → Cls → Ω⁺) → Cls
  kmClass ψ x = ∀ᶜ λ C → ψ x C

  -- a class unique up to ¬¬ exists, by comprehension
  extractClass : (φ : Cls → Ω⁺) → ((C C' : Cls) → ⟨ φ C ⟩♯ → ⟨ φ C' ⟩♯ → C ≡ C')
               → ((Σ[ C ∶ Cls ] ⟨ φ C ⟩♯ → ⊥₀) → ⊥₀) → Σ[ C ∶ Cls ] ⟨ φ C ⟩♯
  extractClass φ unique nn = C₀ , stable (φ C₀) λ k → nn λ { (C , p) → k (subst (λ C → ⟨ φ C ⟩♯) (fix C p) p) }
    where
    C₀ : Cls
    C₀ x = ∀ᶜ λ C → φ C ⇒⁺ C x
    fix : (C : Cls) → ⟨ φ C ⟩♯ → C ≡ C₀
    fix C p = funExt λ x → Ω⁺≡
      (λ cx → ∀ᶜ-intro {λ C' → φ C' ⇒⁺ C' x} λ C' p' → subst (λ C → ⟨ C x ⟩♯) (unique C C' p p') cx)
      (λ h → ∀ᶜ-elim {λ C' → φ C' ⇒⁺ C' x} h C p)

------------------------------------------------------------------------
-- (K3) descriptions one level up: the sheaf condition for Ω⁺ at level ℓ+2 is sr⁺

Ω⁺-sheaf : Type (ℓ-suc (ℓ-suc (ℓ-suc ℓ)))
Ω⁺-sheaf = isSheaf (ℓ-suc (ℓ-suc ℓ)) Ω⁺

sr⁺→sheaf : StableResizing (ℓ-suc ℓ) → Ω⁺-sheaf
sr⁺→sheaf sr⁺ P d = isoToEquiv (iso (λ Q _ → Q) (λ h → Glue.Q⁺ h) sec ret) .snd
  where
  module Glue (h : ⟨ P ⟩ → Ω⁺) where
    -- all the values at once: a stable proposition of level ℓ+2, resized to ℓ+1
    A : hProp (ℓ-suc (ℓ-suc ℓ))
    A = ((p : ⟨ P ⟩) → ⟨ h p ⟩♯) , isPropΠ λ p → isPropΩ⁺ (h p)
    stA : isIrrefutable ⟨ A ⟩ → ⟨ A ⟩
    stA nn p = stable (h p) λ nhp → nn λ f → nhp (f p)
    sz : hasSize (ℓ-suc ℓ) A
    sz = sr⁺ A (stable→null (ℓ-suc (ℓ-suc ℓ)) A stA)
    e : ⟨ A ⟩ ≃ ⟨ sz .fst ⟩
    e = sz .snd
    Q⁺ : Ω⁺
    Q⁺ = mk (sz .fst) λ nn → equivFun e (stA λ na → nn λ q → na (invEq e q))
  sec : (h : ⟨ P ⟩ → Ω⁺) → (λ _ → Glue.Q⁺ h) ≡ h
  sec h = funExt λ p → Ω⁺≡ (λ q → invEq (Glue.e h) q p)
    (λ hp → equivFun (Glue.e h) λ p' → subst (λ p → ⟨ h p ⟩♯) (P .snd p p') hp)
  ret : (Q : Ω⁺) → Glue.Q⁺ (λ _ → Q) ≡ Q
  ret Q = Ω⁺≡ (λ q → stable Q λ nq → d λ p → nq (invEq (Glue.e (λ _ → Q)) q p))
              (λ q → equivFun (Glue.e (λ _ → Q)) λ _ → q)

sheaf→sr⁺ : Ω⁺-sheaf → StableResizing (ℓ-suc ℓ)
sheaf→sr⁺ sh A nA = Q .fst , propBiimpl→Equiv (A .snd) (isPropΩ⁺ Q) toQ fromQ
  where
  stA : isIrrefutable ⟨ A ⟩ → ⟨ A ⟩
  stA nn = nA A nn λ a → a
  -- the decision of A is irrefutable; glue ⊤ and ⊥ along it
  P : hProp (ℓ-suc (ℓ-suc ℓ))
  P = ∥ ⟨ A ⟩ ⊎ (⟨ A ⟩ → ⊥₀) ∥₁ , PT.squash₁
  d : isIrrefutable ⟨ P ⟩
  d k = k ∣ inr (λ a → k ∣ inl a ∣₁) ∣₁
  f : ⟨ A ⟩ ⊎ (⟨ A ⟩ → ⊥₀) → Ω⁺
  f (inl _) = ⊤⁺
  f (inr _) = ⊥⁺
  f-const : (x y : ⟨ A ⟩ ⊎ (⟨ A ⟩ → ⊥₀)) → f x ≡ f y
  f-const (inl _) (inl _) = refl
  f-const (inr _) (inr _) = refl
  f-const (inl a) (inr na) = ⊥₀-rec (na a)
  f-const (inr na) (inl a) = ⊥₀-rec (na a)
  h : ⟨ P ⟩ → Ω⁺
  h = PT.SetElim.rec→Set isSetΩ⁺ f f-const
  e : Ω⁺ ≃ (⟨ P ⟩ → Ω⁺)
  e = (λ Q _ → Q) , sh P d
  Q : Ω⁺
  Q = invEq e h
  Q-at : (p : ⟨ P ⟩) → Q ≡ h p
  Q-at p = cong (λ g → g p) (secEq e h)
  toQ : ⟨ A ⟩ → ⟨ Q ⟩♯
  toQ a = subst ⟨_⟩♯ (sym (Q-at ∣ inl a ∣₁)) tt*
  fromQ : ⟨ Q ⟩♯ → ⟨ A ⟩
  fromQ q = stA λ na → ⊥*-rec (subst ⟨_⟩♯ (Q-at ∣ inr na ∣₁) q)
