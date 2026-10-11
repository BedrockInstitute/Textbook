{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe B (positive, no assumption): the internal resizing statement is not
-- weaker than an external one.
--
-- Four statements about the level shift ℓ+1 versus ℓ are equivalent, with no
-- assumption:
--   IEM  internal excluded middle for (ℓ+1)-propositions in the ℓ-sheaf existential
--   NS   every null (ℓ+1)-proposition is ¬¬-stable  (Classical.null→stable)
--   IR   internal resizing: every Ω♯ ℓ truth value is, in the sheaf existential,
--        equivalent to a small stable proposition Q : Ω₀
--   NR   null resizing: every null (ℓ+1)-proposition has an ℓ-sized copy
-- The step IR → NR is extraction: Ω₀ is a sheaf and the small copy is unique,
-- so the sheaf existential collapses to a Σ.  Hence "finding resizing inside
-- the sheaf logic" is the same as assuming null resizing.

open import Base.Prelude

module InternalResizing {ℓ : Level} where

open import Base.Impredicativity using ( hasSize )
open import Base.DoubleNegationSheaf
  using ( isDense; isNull; hProp♯; ⟨_⟩♯; hProp♯≡; Ω♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; squash♯; rec♯; map♯
        ; null∥∥♯; null∧; null⇒; null⊤; null⊥; nullΠ; isSheafHProp♯; module Connectives )
open import LocallySmall {ℓ} using ( Ω₀; Ω₀≡ )
open import Extract {ℓ} using ( extract♯ )
open Connectives {ℓ} using ( _∨̃_; ¬̃_ )

open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv )
open import Cubical.Foundations.HLevels using ( isOfHLevelLift )

------------------------------------------------------------------------
-- The statements

IEM : Type (ℓ-suc (ℓ-suc ℓ))
IEM = (P : hProp (ℓ-suc ℓ)) → ∥ ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩ ∥♯[ ℓ ]

-- the book's form (Base.InternalClassical.internal-excluded-middle)
IEM♯ : Type (ℓ-suc (ℓ-suc ℓ))
IEM♯ = (Q : Ω♯ ℓ) → ⟨ Q ∨̃ ¬̃ Q ⟩♯

NS : Type (ℓ-suc (ℓ-suc ℓ))
NS = (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → ⟨ ¬ ¬ A ⟩ → ⟨ A ⟩

Same : Ω♯ ℓ → Ω₀ → hProp (ℓ-suc ℓ)
Same P Q = (P .fst ⇒ Q .fst) ∧ (Q .fst ⇒ P .fst)

IRₚ : hProp (ℓ-suc (ℓ-suc ℓ))
IRₚ = ∀[ P ∶ Ω♯ ℓ ] ∥ Σ[ Q ∶ Ω₀ ] ⟨ Same P Q ⟩ ∥♯ₚ[ ℓ ]

IR : Type (ℓ-suc (ℓ-suc ℓ))
IR = ⟨ IRₚ ⟩

NR : Type (ℓ-suc (ℓ-suc ℓ))
NR = (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → hasSize ℓ A

-- the internal statement is itself a null proposition
nullIR : isNull ℓ IRₚ
nullIR = nullΠ ℓ (λ P → ∥ Σ[ Q ∶ Ω₀ ] ⟨ Same P Q ⟩ ∥♯ₚ[ ℓ ]) λ P → null∥∥♯ _

------------------------------------------------------------------------
-- The cycle IEM → IR → NR → NS → IEM, and IEM ↔ IEM♯

⊤♭ ⊥♭ : Ω₀
⊤♭ = ⊤ , null⊤ ℓ
⊥♭ = ⊥ , null⊥ ℓ

IEM→IR : IEM → IR
IEM→IR iem P = map♯ which (iem (P .fst))
  where
  which : ⟨ P ⟩♯ ⊎ ⟨ ¬ P .fst ⟩ → Σ[ Q ∶ Ω₀ ] ⟨ Same P Q ⟩
  which (inl p)  = ⊤♭ , (λ _ → tt*) , (λ _ → p)
  which (inr np) = ⊥♭ , (λ p → ⊥₀-rec (np p)) , ⊥*-rec

-- extraction: Ω₀ is a sheaf, `Same P` is null-valued, and its witness is unique
IR→NR : IR → NR
IR→NR ir A nA = Q .fst , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ Q .fst ⟩isProp f g
  where
  P : Ω♯ ℓ
  P = A , nA
  w : Σ[ Q ∶ Ω₀ ] ⟨ Same P Q ⟩
  w = extract♯ (isSheafHProp♯ {ℓ} {ℓ}) (Same P)
        (λ Q → null∧ ℓ (A ⇒ Q .fst) (Q .fst ⇒ A)
                 (null⇒ ℓ A (Q .fst) (Q .snd)) (null⇒ ℓ (Q .fst) A nA))
        (λ Q Q' s s' → Ω₀≡ (λ q → s' .fst (s .snd q)) (λ q' → s .fst (s' .snd q')))
        (ir P)
  Q = w .fst
  f = w .snd .fst
  g = w .snd .snd

-- the book's proof of Classical.null→stable, which only resizes a null proposition
NR→NS : NR → NS
NR→NS nr A nA nna = nA (r .fst) (λ nq → nna λ a → nq (equivFun (r .snd) a)) (invEq (r .snd))
  where r = nr A nA

NS→IEM : NS → IEM
NS→IEM ns P = ns ∥ ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩ ∥♯ₚ[ ℓ ] (null∥∥♯ _) λ k → k ∣ inr (λ p → k ∣ inl p ∣♯) ∣♯

IEM→IEM♯ : IEM → IEM♯
IEM→IEM♯ iem Q = map♯ (⊎-rec inl (λ nq → inr λ q → ⊥₀-rec (nq q))) (iem (Q .fst))

IEM♯→NS : IEM♯ → NS
IEM♯→NS iem A nA nna =
  rec♯ A nA (⊎-rec (λ a → a) (λ na → ⊥₀-rec (nna λ a → ⊥*-rec (na a)))) (iem (A , nA))

------------------------------------------------------------------------
-- Consequence: under NR the sheaf classifier Ω♯ ℓ is the small stable classifier Ω₀

private
  nullRespect : (A : hProp (ℓ-suc ℓ)) (Q : hProp ℓ) → ⟨ A ⟩ ≃ ⟨ Q ⟩ → isNull ℓ A → isNull ℓ Q
  nullRespect A Q e nA P d f = equivFun e (nA P d λ p → invEq e (f p))

  up : Ω₀ → Ω♯ ℓ
  up Q = (Lift {ℓ} {ℓ-suc ℓ} ⟨ Q ⟩♯ , isOfHLevelLift 1 ⟨ Q .fst ⟩isProp)
       , λ P d f → lift (Q .snd P d λ p → lower (f p))

Ω♯≃Ω₀ : NR → Ω♯ ℓ ≃ Ω₀
Ω♯≃Ω₀ nr = isoToEquiv (iso down up sec ret)
  where
  down : Ω♯ ℓ → Ω₀
  down (A , nA) = nr A nA .fst , nullRespect A (nr A nA .fst) (nr A nA .snd) nA
  sec : (Q : Ω₀) → down (up Q) ≡ Q
  sec Q = Ω₀≡ (λ q → lower (invEq (nr _ _ .snd) q)) (λ q → equivFun (nr _ _ .snd) (lift q))
  ret : (P : Ω♯ ℓ) → up (down P) ≡ P
  ret P = hProp♯≡ {ℓ} {ℓ-suc ℓ} (λ q → invEq (nr _ _ .snd) (lower q)) (λ p → lift (equivFun (nr _ _ .snd) p))

------------------------------------------------------------------------
-- Excluded middle at level ℓ+1 gives NR outright (every proposition is ⊤ or ⊥)

LEM₁→NR : ((P : hProp (ℓ-suc ℓ)) → ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩) → NR
LEM₁→NR lem A nA with lem A
... | inl a  = ⊤ , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ ⊤ {ℓ} ⟩isProp (λ _ → tt*) (λ _ → a)
... | inr na = ⊥ , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ ⊥ {ℓ} ⟩isProp (λ a → ⊥₀-rec (na a)) ⊥*-rec
