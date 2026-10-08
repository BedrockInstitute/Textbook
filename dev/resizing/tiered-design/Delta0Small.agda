{-# OPTIONS --cubical --safe --guardedness #-}
-- Tier T₁ probe: with Ω¬¬-resizing at ℓ (isEssSmall Ω₀) and nothing else,
-- every Δ₀ formula of the book's syntax (constants from S, variables over S)
-- has an ℓ-small truth value, hence Separation for Δ₀ formulas follows from
-- the resizing-free Ω₀-separation (Separation0).  Null resizing NR is not
-- used anywhere; the bounded quantifiers range over the presentations ⟪ v ⟫
-- of SharpPresentation, which need only isEssSmall Ω₀.

open import Base.Prelude
open import LocallySmall using ( Ω₀ )
open import BoolSheaf using ( isEssSmall )

module Delta0Small {ℓ : Level} (Ω₀r : isEssSmall (Ω₀ {ℓ})) where

open import Base.Impredicativity using ( hasSize )
open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; null¬; nullΠ; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Term; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
import FOL.Semantics
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; extensionalV )
open import LocallySmall {ℓ} using ( locallySmall; ∈-small; isProp∈ )
open import SameLevel {ℓ} using ( ¬¬→∥∥♯₀; ∥∥♯≃¬¬ )
open import Separation0 {ℓ} using ( separate; separate→; separate← )
open import SharpPresentation {ℓ} Ω₀r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import ZF0Model 𝒮ᵥ using ( ↑₀ )
open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv )
open import Cubical.Foundations.HLevels using ( isProp× )

open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
open FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
open At S id using ( _⊨_; ⟦_⟧ )
module Model = FOL.ZFModel 𝒮ᵥ
open Model using ( SetOf; setOf-unique )

-- a small code for a sheaf truth value, by biimplication of propositions
small : (A : Ω♯ ℓ) (Q : hProp ℓ) → (⟨ A ⟩♯ → ⟨ Q ⟩) → (⟨ Q ⟩ → ⟨ A ⟩♯) → hasSize ℓ (A .fst)
small A Q f g = Q , propBiimpl→Equiv ⟨ A .fst ⟩isProp ⟨ Q ⟩isProp f g

Δ₀-small : ∀ {n} {φ : Formula S n} → Δ₀ φ → (γ : Vec S n) → hasSize ℓ ((γ ⊨ φ) .fst)
Δ₀-small (δ-∈ {t = t} {u}) γ = ∈-small (⟦ t ⟧ γ) (⟦ u ⟧ γ)
Δ₀-small (δ-≐ {t = t} {u}) γ = locallySmall (⟦ t ⟧ γ) (⟦ u ⟧ γ)
Δ₀-small (δ-∧ {φ = φ} {ψ} dφ dψ) γ = small ((γ ⊨ φ) ∧̃ (γ ⊨ ψ)) (Qφ .fst ∧ Qψ .fst)
  (λ h → equivFun (Qφ .snd) (h .fst) , equivFun (Qψ .snd) (h .snd))
  (λ q → invEq (Qφ .snd) (q .fst) , invEq (Qψ .snd) (q .snd))
  where
  Qφ = Δ₀-small dφ γ
  Qψ = Δ₀-small dψ γ
Δ₀-small (δ-∨ {φ = φ} {ψ} dφ dψ) γ = small ((γ ⊨ φ) ∨̃ (γ ⊨ ψ)) (¬ ¬ (Qφ .fst ∨ Qψ .fst))
  (λ h → equivFun (∥∥♯≃¬¬ _) (map♯ (⊎-rec (λ a → inl (equivFun (Qφ .snd) a)) (λ b → inr (equivFun (Qψ .snd) b))) h))
  (λ nn → map♯ (⊎-rec (λ a → inl (invEq (Qφ .snd) a)) (λ b → inr (invEq (Qψ .snd) b)))
               (invEq (∥∥♯≃¬¬ _) nn))
  where
  Qφ = Δ₀-small dφ γ
  Qψ = Δ₀-small dψ γ
Δ₀-small (δ-⇒ {φ = φ} {ψ} dφ dψ) γ = small ((γ ⊨ φ) ⇒̃ (γ ⊨ ψ)) (Qφ .fst ⇒ Qψ .fst)
  (λ h q → equivFun (Qψ .snd) (h (invEq (Qφ .snd) q)))
  (λ k a → invEq (Qψ .snd) (k (equivFun (Qφ .snd) a)))
  where
  Qφ = Δ₀-small dφ γ
  Qψ = Δ₀-small dψ γ
Δ₀-small δ-⊥ γ = small ⊥̃ ⊥ (λ b → ⊥*-rec b) (λ b → ⊥*-rec b)
Δ₀-small (δ-∀∈ {t = t} {φ} dφ) γ = small (γ ⊨ ∀̇∈ t φ) (∀[ m ∶ ⟪ v ⟫ ] Q m .fst)
  (λ H m → equivFun (Q m .snd) (H (⟪ v ⟫↪ m) (member v m)))
  (λ K x r → subst (λ x → ⟨ (x ∷ γ) ⊨ φ ⟩♯) (∈-asFiber r .snd)
               (invEq (Q (∈-asFiber r .fst) .snd) (K (∈-asFiber r .fst))))
  where
  v : S
  v = ⟦ t ⟧ γ
  Q : (m : ⟪ v ⟫) → hasSize ℓ (((⟪ v ⟫↪ m ∷ γ) ⊨ φ) .fst)
  Q m = Δ₀-small dφ (⟪ v ⟫↪ m ∷ γ)
Δ₀-small (δ-∃∈ {t = t} {φ} dφ) γ = small (γ ⊨ ∃̇∈ t φ) (¬ ¬ W)
  (rec♯ (¬ ¬ W) (null¬ ℓ (¬ W)) λ u → λ k →
     k ∣ ∈-asFiber (u .snd .fst) .fst
       , equivFun (Q (∈-asFiber (u .snd .fst) .fst) .snd)
           (subst (λ x → ⟨ (x ∷ γ) ⊨ φ ⟩♯) (sym (∈-asFiber (u .snd .fst) .snd)) (u .snd .snd)) ∣₁)
  (λ nn → map♯ (λ w → ⟪ v ⟫↪ (w .fst) , member v (w .fst) , invEq (Q (w .fst) .snd) (w .snd))
               (¬¬→∥∥♯₀ nn))
  where
  v : S
  v = ⟦ t ⟧ γ
  Q : (m : ⟪ v ⟫) → hasSize ℓ (((⟪ v ⟫↪ m ∷ γ) ⊨ φ) .fst)
  Q m = Δ₀-small dφ (⟪ v ⟫↪ m ∷ γ)
  W : hProp ℓ
  W = ∃[ m ∶ ⟪ v ⟫ ] Q m .fst

-- Δ₀-Separation in the book's record form, from Ω₀-separation alone
realize : (Q : S → Ω♯ ℓ) (b : S)
        → ((x : S) → x ∈ᵗ b → ⟨ Q x ⟩♯) → ((x : S) → ⟨ Q x ⟩♯ → x ∈ᵗ b)
        → isContr (SetOf Q)
realize Q b to from = setOf-unique extensionalV Q (b , λ x → hProp♯≡ (to x) (from x))

separationΔ₀ : (a : S) (φ : Formula S 1) → Δ₀ φ
             → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
separationΔ₀ a φ dφ = realize _ (separate Q a)
  (λ x m → separate→ Q x a m .fst , invEq (Δ₀-small dφ (x ∷ []) .snd) (separate→ Q x a m .snd))
  (λ x h → separate← Q x a (h .fst) (equivFun (Δ₀-small dφ (x ∷ []) .snd) (h .snd)))
  where
  Q : S → Ω₀
  Q x = Δ₀-small dφ (x ∷ []) .fst
      , λ P d f → equivFun (Δ₀-small dφ (x ∷ []) .snd)
                    (((x ∷ []) ⊨ φ) .snd P d λ p → invEq (Δ₀-small dφ (x ∷ []) .snd) (f p))
