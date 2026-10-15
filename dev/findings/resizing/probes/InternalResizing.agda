{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-08, ported to the current names 2026-10-12): internal resizing
-- is not weaker than null resizing.
--
-- The internal statement "every truth value P : Ω♯⁺ ℓ is, in the sheaf
-- existential, equivalent to some small truth value Q : Ω♯ ℓ" (NullResizing♯)
-- is a null proposition, and it is equivalent to null resizing itself:
--   LEM♯⁺ ℓ → NullResizing♯           (decide P, map ⊤ or ⊥ over the decision)
--   NullResizing♯ → NullResizing ℓ    (extraction: Ω♯ ℓ is a sheaf and the small
--                                      copy is unique, so ∃♯ collapses to Σ)
--   NullResizing ℓ → NullResizing♯    (through LEM♯⁺↔NullResizing, ExcludedMiddleOneLevelUp.agda)
-- So "finding resizing inside the sheaf logic" is the same as assuming null
-- resizing. The book kept the cycle LEM♯⁺ ↔ NullResizing (Base.ResizedLEM, until 170b61b0;
-- now ExcludedMiddleOneLevelUp.agda) and no longer states either form.
open import Base.Prelude
module InternalResizing {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isNull; ⟨_⟩♯; Ω♯; Ω♯⁺; Ω♯≡; ∥_∥♯[_]; ∥_∥♯ₚ[_]; squash♯; map♯; null∥∥♯; null×; null→; nullΠ
        ; isSheafHProp♯; extract; module Connectives )
open import Base.Resizing using ( NullResizing )
open import ExcludedMiddleOneLevelUp using ( LEM♯⁺; LEM♯⁺↔NullResizing )
open Connectives {ℓ} {ℓ} using ( ⊤; ⊥ )
open Connectives {ℓ} {ℓ-suc ℓ} using () renaming ( ¬_ to ¬⁺_ )
open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv )

-- implication and conjunction of host propositions, written with their certificates
_⇒ₕ_ : ∀ {a b} → hProp a → hProp b → hProp (ℓ-max a b)
X ⇒ₕ Y = (⟨ X ⟩ → ⟨ Y ⟩) , isProp→ ⟨ Y ⟩isProp

_∧ₕ_ : ∀ {a b} → hProp a → hProp b → hProp (ℓ-max a b)
X ∧ₕ Y = (⟨ X ⟩ × ⟨ Y ⟩) , isProp× ⟨ X ⟩isProp ⟨ Y ⟩isProp

-- "P and Q say the same", a null proposition in P and Q
Same : Ω♯⁺ ℓ → Ω♯ ℓ → hProp (ℓ-suc ℓ)
Same P Q = (P .fst ⇒ₕ Q .fst) ∧ₕ (Q .fst ⇒ₕ P .fst)

-- the internal resizing statement
NullResizing♯ₚ : hProp (ℓ-suc (ℓ-suc ℓ))
NullResizing♯ₚ = ((P : Ω♯⁺ ℓ) → ∥ Σ[ Q ∶ Ω♯ ℓ ] ⟨ Same P Q ⟩ ∥♯[ ℓ ]) , isPropΠ λ _ → squash♯

NullResizing♯ : Type (ℓ-suc (ℓ-suc ℓ))
NullResizing♯ = ⟨ NullResizing♯ₚ ⟩

-- it is itself a null proposition
nullNullResizing♯ : isNull ℓ NullResizing♯ₚ
nullNullResizing♯ = nullΠ ℓ (λ P → ∥ Σ[ Q ∶ Ω♯ ℓ ] ⟨ Same P Q ⟩ ∥♯ₚ[ ℓ ]) λ P → null∥∥♯ _

-- excluded middle one level up gives it
LEM♯⁺→NullResizing♯ : LEM♯⁺ ℓ → NullResizing♯
LEM♯⁺→NullResizing♯ lem P = map♯ which (lem P)
  where
  which : ⟨ P ⟩♯ ⊎ ⟨ ¬⁺ P ⟩♯ → Σ[ Q ∶ Ω♯ ℓ ] ⟨ Same P Q ⟩
  which (inl p)  = ⊤ , (λ _ → tt*) , (λ _ → p)
  which (inr np) = ⊥ , (λ p → ⊥*-rec (np p)) , ⊥*-rec

-- extraction: the sheaf Ω♯ ℓ, the null-valued predicate `Same P`, a unique witness
NullResizing♯→NullResizing : NullResizing♯ → NullResizing ℓ
NullResizing♯→NullResizing ir A nA = Q .fst , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ Q .fst ⟩isProp f g
  where
  P : Ω♯⁺ ℓ
  P = A , nA
  w : Σ[ Q ∶ Ω♯ ℓ ] ⟨ Same P Q ⟩
  w = extract (isSheafHProp♯ {ℓ} {ℓ}) (Same P)
        (λ Q → null× ℓ (A ⇒ₕ Q .fst) (Q .fst ⇒ₕ A)
                 (null→ ℓ ⟨ A ⟩ (Q .fst) (Q .snd)) (null→ ℓ ⟨ Q .fst ⟩ A nA))
        (λ Q Q' s s' → Ω♯≡ (λ q → s' .fst (s .snd q)) (λ q' → s .fst (s' .snd q')))
        (ir P)
  Q = w .fst
  f = w .snd .fst
  g = w .snd .snd

-- the cycle closes through the book's LEM♯⁺ ↔ NullResizing
NullResizing→NullResizing♯ : NullResizing ℓ → NullResizing♯
NullResizing→NullResizing♯ nr = LEM♯⁺→NullResizing♯ (LEM♯⁺↔NullResizing .snd nr)
