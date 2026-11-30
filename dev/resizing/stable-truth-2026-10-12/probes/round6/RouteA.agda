{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, round 6, route A): the carrier is the present HIT V♯, the one
-- principle is Description = isSheaf (ℓ-suc ℓ) V♯, truth values Ω⁺ = Ω♯ (ℓ-suc ℓ).
-- Checked here:
--   (R1) every stable subclass of V♯ (L, HOD, grounds, the mantle, names) satisfies the
--        description principle, with no further assumption: Description transfers by
--        isSheafΣnull, and its extraction form by restriction (A1);
--   (R2) a ¬¬-unique choice indexed by ANY type, small or class-sized, is a function, as
--        data, under Description alone: no shift principle (DNS♯), no NullResizing, no
--        higher-level Description is involved;
--   (R3) classes of V♯ are V♯ → Ω⁺ (level ℓ+2); under StableResizing alone they are
--        equivalent to V♯ → Ω♯ ℓ (level ℓ+1), class quantifiers land in Ω⁺ (KM-style
--        comprehension is a definition), and a class unique up to ¬¬ is extracted by
--        comprehension (round 5, K2, without the completion V⁺).
open import Base.Prelude
module RouteA {ℓ : Level} where

open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯; isSheaf; isSheafΣnull )
open import Base.Resizing using ( StableResizing; liftΩ♯; StableResizing→isEquivLiftΩ♯ )
open import V.Hierarchy {ℓ} using ( V♯ )
open import StableLogic {ℓ}
open import ExtractionTransfer {ℓ} using ( Extraction; Unique; module Names )
open import Description {ℓ} using ( Description; description→E; description→sr )

open import Cubical.Foundations.Equiv using ( secEq; retEq )

------------------------------------------------------------------------
-- (R1) the description principle on every stable subclass

Sub : (V♯ → Ω⁺) → Type (ℓ-suc ℓ)
Sub P = Σ[ v ∶ V♯ ] ⟨ P v ⟩♯

describesSub : Description → (P : V♯ → Ω⁺) → isSheaf (ℓ-suc ℓ) (Sub P)
describesSub d P = isSheafΣnull d (λ v → P v .fst) (λ v → P v .snd)

E-Sub : Description → (P : V♯ → Ω⁺) → Extraction (Sub P)
E-Sub d P = Names.restrict V♯ P (description→E d)

-- a stable subclass of a stable subclass (names over an inner model, grounds of grounds)
describesSub² : Description → (P : V♯ → Ω⁺) (P' : Sub P → Ω⁺)
              → isSheaf (ℓ-suc ℓ) (Σ[ u ∶ Sub P ] ⟨ P' u ⟩♯)
describesSub² d P P' = isSheafΣnull (describesSub d P) (λ u → P' u .fst) (λ u → P' u .snd)

------------------------------------------------------------------------
-- (R2) ¬¬-unique choices over any index are functions

module Choices (d : Description) where
  ex : Extraction V♯
  ex = description→E d

  choose : ∀ {ℓi} {I : Type ℓi} (φ : I → V♯ → Ω⁺)
         → ((i : I) → Unique (φ i))
         → ((i : I) → ⟨ ¬ ¬ (∃[ y ∶ V♯ ] φ i y .fst) ⟩)
         → Σ[ F ∶ (I → V♯) ] ((i : I) → ⟨ φ i (F i) ⟩♯)
  choose φ u e = (λ i → ex (φ i) (u i) (e i) .fst) , λ i → ex (φ i) (u i) (e i) .snd

  -- the same on a stable subclass (a ground, L, HOD): one principle, restricted
  chooseIn : ∀ {ℓi} {I : Type ℓi} (P : V♯ → Ω⁺) (φ : I → Sub P → Ω⁺)
           → ((i : I) → Unique (φ i))
           → ((i : I) → ⟨ ¬ ¬ (∃[ y ∶ Sub P ] φ i y .fst) ⟩)
           → Σ[ F ∶ (I → Sub P) ] ((i : I) → ⟨ φ i (F i) ⟩♯)
  chooseIn P φ u e = (λ i → E-Sub d P (φ i) (u i) (e i) .fst) , λ i → E-Sub d P (φ i) (u i) (e i) .snd

------------------------------------------------------------------------
-- (R3) classes of V♯ under StableResizing alone

Cls : Type (ℓ-suc (ℓ-suc ℓ))
Cls = V♯ → Ω⁺

module Classes (sr : StableResizing ℓ) where
  Ω≃ : Ω♯ ℓ ≃ Ω⁺
  Ω≃ = liftΩ♯ , StableResizing→isEquivLiftΩ♯ sr

  Cls₀ : Type (ℓ-suc ℓ)
  Cls₀ = V♯ → Ω♯ ℓ

  toCls : Cls₀ → Cls
  toCls c a = liftΩ♯ (c a)

  fromCls : Cls → Cls₀
  fromCls C a = invEq Ω≃ (C a)

  to-from : (C : Cls) → toCls (fromCls C) ≡ C
  to-from C = funExt λ a → secEq Ω≃ (C a)

  from-to : (c : Cls₀) → fromCls (toCls c) ≡ c
  from-to c = funExt λ a → retEq Ω≃ (c a)

  Cls≃ : Cls ≃ Cls₀
  Cls≃ = isoToEquiv (iso fromCls toCls from-to to-from)

  -- class quantifiers with truth values in Ω⁺: the type of classes is at level ℓ+1
  ∀ᶜ ∃ᶜ : (Cls → Ω⁺) → Ω⁺
  ∀ᶜ F = ∀⁺ λ (c : Cls₀) → F (toCls c)
  ∃ᶜ F = ∃⁺ λ (c : Cls₀) → F (toCls c)

  ∀ᶜ-intro : {F : Cls → Ω⁺} → ((C : Cls) → ⟨ F C ⟩♯) → ⟨ ∀ᶜ F ⟩♯
  ∀ᶜ-intro f c = f (toCls c)

  ∀ᶜ-elim : {F : Cls → Ω⁺} → ⟨ ∀ᶜ F ⟩♯ → (C : Cls) → ⟨ F C ⟩♯
  ∀ᶜ-elim {F} h C = subst (λ C → ⟨ F C ⟩♯) (to-from C) (h (fromCls C))

  ∃ᶜ-intro : {F : Cls → Ω⁺} (C : Cls) → ⟨ F C ⟩♯ → ⟨ ∃ᶜ F ⟩♯
  ∃ᶜ-intro {F} C f k = k ∣ fromCls C , subst (λ C → ⟨ F C ⟩♯) (sym (to-from C)) f ∣₁

  ∃ᶜ-elim : {F : Cls → Ω⁺} {A : Ω⁺} → ((C : Cls) → ⟨ F C ⟩♯ → ⟨ A ⟩♯) → ⟨ ∃ᶜ F ⟩♯ → ⟨ A ⟩♯
  ∃ᶜ-elim {A = A} g nn = stable A λ na → nn (rec₁ isProp⊥ λ { (c , f) → na (g (toCls c) f) })

  -- impredicative comprehension: a condition quantifying over all classes defines a class
  kmClass : (V♯ → Cls → Ω⁺) → Cls
  kmClass ψ x = ∀ᶜ λ C → ψ x C

  -- a class unique up to ¬¬ exists, by comprehension; no description principle is used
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

-- under Description the same holds, since Description supplies sr
module ClassesUnderDescription (d : Description) = Classes (description→sr d)
