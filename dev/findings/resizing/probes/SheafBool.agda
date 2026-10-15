{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-08, ported to the current names 2026-10-12): two facts around
-- the sheafified Booleans that the book does not state.
--   (1) nullΩ♯Resizing: "Ω♯ ℓ is essentially small" is a null proposition, so
--       its sheaf-existential form is the principle itself (the small copies
--       over an irrefutable P glue as a Π-type).
--   (2) isSheafBool→WLEM: Bool itself is an ℓ-sheaf only under weak excluded
--       middle at ℓ; its sheafification is Bool♯ ≃ Ω♯ ℓ (SheafifiedBooleans.agda), which
--       is small exactly under Ω♯-resizing.
open import Base.Prelude
module SheafBool {ℓ : Level} where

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
  using ( isNull; isSheaf; glueSheaf; glueSheaf-β; glueHProp♯; glueHProp♯-β; sepHProp♯
        ; Ω♯; decProp; irrefutableDec )
open import Base.Resizing using ( Ω♯Resizing; isPropIsEssSmall )
open import Base.InternalClassical using ( WLEM )
open import Cubical.Data.Bool using ( Bool; true; false; true≢false; false≢true )
open import Cubical.Foundations.Equiv using ( secEq; retEq )

------------------------------------------------------------------------
-- (1) Ω♯-resizing is a null proposition

Ω♯Resizingₚ : hProp (ℓ-suc ℓ)
Ω♯Resizingₚ = Ω♯Resizing ℓ , isPropIsEssSmall (Ω♯ ℓ)

nullΩ♯Resizing : isNull ℓ Ω♯Resizingₚ
nullΩ♯Resizing P d h = X , isoToEquiv (iso to from sec ret)
  where
  X : Type ℓ
  X = (p : ⟨ P ⟩) → h p .fst
  e : (p : ⟨ P ⟩) → h p .fst ≃ Ω♯ ℓ
  e p = h p .snd
  to : X → Ω♯ ℓ
  to f = glueHProp♯ {ℓ} {ℓ} P d (λ p → equivFun (e p) (f p))
  from : Ω♯ ℓ → X
  from Q p = invEq (e p) Q
  sec : (Q : Ω♯ ℓ) → to (from Q) ≡ Q
  sec Q = cong (glueHProp♯ {ℓ} {ℓ} P d) (funExt λ p → secEq (e p) Q)
        ∙ sepHProp♯ {ℓ} {ℓ} P d (glueHProp♯ {ℓ} {ℓ} P d (λ _ → Q)) Q (λ p → glueHProp♯-β {ℓ} {ℓ} P d (λ _ → Q) p)
  ret : (f : X) → from (to f) ≡ f
  ret f = funExt λ p →
    cong (invEq (e p)) (glueHProp♯-β {ℓ} {ℓ} P d (λ p' → equivFun (e p') (f p')) p) ∙ retEq (e p) (f p)

------------------------------------------------------------------------
-- (2) Bool is an ℓ-sheaf only under weak excluded middle at ℓ

isSheafBool→WLEM : isSheaf ℓ Bool → WLEM ℓ
isSheafBool→WLEM s Q = caseBool g refl
  where
  P = decProp Q
  d = irrefutableDec Q
  h : ⟨ P ⟩ → Bool
  h = ⊎-rec (λ _ → true) (λ _ → false)
  g : Bool
  g = glueSheaf s P d h
  β : (x : ⟨ P ⟩) → g ≡ h x
  β = glueSheaf-β s P d h
  caseBool : (b : Bool) → g ≡ b → ⟨ ¬ Q ⟩ ⊎ ⟨ ¬ ¬ Q ⟩
  caseBool true  e = inr λ nq → true≢false (sym e ∙ β (inr nq))
  caseBool false e = inl λ q  → false≢true (sym e ∙ β (inl q))
