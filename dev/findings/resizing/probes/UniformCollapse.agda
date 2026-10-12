{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, round 3, item 1): every UNIFORM extraction principle collapses to
-- NullResizing.  Checked here, all without any atom:
--   (U1) NullDenseTrue (every proposition of level ℓ+1 that is null for ℓ is ¬¬-stable)
--        ⟺ NullResizing  (the owner's claim);
--   (U2) UniformLift ("every ℓ-sheaf set of level ℓ+1 with stable identity is an
--        (ℓ+1)-sheaf") ⟺ NullResizing;
--   (U3) UniformE ("E for every such carrier") ⟺ NullResizing.
-- The collapse needs only the one-element carriers ⟨ Q ⟩ for null Q, with φ = const ⊤.
open import Base.Prelude
module UniformCollapse {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isNull; isSheaf; null→isSheaf; isSheaf→null; isSheafΣnull; ∣_∣♯; ⟨_⟩♯; module Connectives )
open import Base.InternalClassical using ( null→stableˢ )
open import Base.Resizing using ( NullResizing; lowerNull )
open import ExcludedMiddleOneLevelUp using ( LEM♯⁺; LEM♯⁺→NullResizing )
open import StableLogic {ℓ} using ( Ω⁺; ⊤⁺; Stable≡; isPropΩ⁺ )
open import ExtractionTransfer {ℓ} using ( Extraction; Sheaf⁺; sheaf→extraction; extraction→sheaf )

open import Cubical.Foundations.Equiv using ( invEq; secEq )

------------------------------------------------------------------------
-- The three uniform principles

NullDenseTrue : Type (ℓ-suc (ℓ-suc ℓ))
NullDenseTrue = (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → ⟨ ¬ ¬ A ⟩ → ⟨ A ⟩

UniformLift : Type (ℓ-suc (ℓ-suc ℓ))
UniformLift = (X : Type (ℓ-suc ℓ)) → isSet X → isSheaf ℓ X → Stable≡ X → isSheaf (ℓ-suc ℓ) X

UniformE : Type (ℓ-suc (ℓ-suc ℓ))
UniformE = (X : Type (ℓ-suc ℓ)) → isSet X → isSheaf ℓ X → Stable≡ X → Extraction X

------------------------------------------------------------------------
-- (U1) NullDenseTrue ⟺ NullResizing

nr→ndt : NullResizing ℓ → NullDenseTrue
nr→ndt nr A nA = null→stableˢ A (nr A nA) nA

-- the decision Q ∨̃ ¬̃ Q is null for ℓ and irrefutable, so dense truth makes it true
ndt→lem : NullDenseTrue → LEM♯⁺ ℓ
ndt→lem ndt Q = ndt (D .fst) (D .snd) λ k → k ∣ inr (λ q → ⊥₀-rec (k ∣ inl q ∣♯)) ∣♯
  where
  open Connectives {ℓ} {ℓ-suc ℓ}
  D = Q ∨̃ ¬̃ Q

ndt→nr : NullDenseTrue → NullResizing ℓ
ndt→nr ndt = LEM♯⁺→NullResizing (ndt→lem ndt)

------------------------------------------------------------------------
-- NullResizing gives E on every ℓ-sheaf carrier (no stable identity needed)

nr→extraction : NullResizing ℓ → (X : Type (ℓ-suc ℓ)) → isSheaf ℓ X → Extraction X
nr→extraction nr X sX φ u nn = null→stableˢ W (nr W nW) nW λ k → nn (rec₁ isProp⊥ k)
  where
  W : hProp (ℓ-suc ℓ)
  W = (Σ[ y ∶ X ] ⟨ φ y ⟩♯) , λ { (y , p) (y' , p') → Σ≡Prop (λ y → isPropΩ⁺ (φ y)) (u y y' p p') }
  nW : isNull ℓ W
  nW = isSheaf→null W (isSheafΣnull sX (λ y → φ y .fst) (λ y → lowerNull (φ y .fst) (φ y .snd)))

------------------------------------------------------------------------
-- The one-element carriers: a null proposition as a set

module Carrier (A : hProp (ℓ-suc ℓ)) (nA : isNull ℓ A) where
  X : Type (ℓ-suc ℓ)
  X = ⟨ A ⟩
  setX : isSet X
  setX = isProp→isSet (A .snd)
  sheafX : isSheaf ℓ X
  sheafX = null→isSheaf A nA
  stableX : Stable≡ X
  stableX x y _ = A .snd x y

------------------------------------------------------------------------
-- (U3) UniformE ⟺ NullResizing

uniformE→ndt : UniformE → NullDenseTrue
uniformE→ndt ue A nA nn = ue X setX sheafX stableX (λ _ → ⊤⁺) (λ y y' _ _ → A .snd y y')
  (λ k → nn λ a → k ∣ a , tt* ∣₁) .fst
  where open Carrier A nA

uniformE→nr : UniformE → NullResizing ℓ
uniformE→nr ue = ndt→nr (uniformE→ndt ue)

nr→uniformE : NullResizing ℓ → UniformE
nr→uniformE nr X _ sX _ = nr→extraction nr X sX

------------------------------------------------------------------------
-- (U2) UniformLift ⟺ NullResizing

uniformLift→ndt : UniformLift → NullDenseTrue
uniformLift→ndt ul A nA nn = isSheaf→null A (ul X setX sheafX stableX) A nn (λ a → a)
  where open Carrier A nA

uniformLift→nr : UniformLift → NullResizing ℓ
uniformLift→nr ul = ndt→nr (uniformLift→ndt ul)

-- a Sheaf⁺ structure on a set with stable identity is the sheaf condition at level ℓ+1
sheaf⁺→isSheaf : (X : Type (ℓ-suc ℓ)) → isSet X → Stable≡ X → Sheaf⁺ X → isSheaf (ℓ-suc ℓ) X
sheaf⁺→isSheaf X setX st s P d = isoToEquiv (iso (λ y _ → y) (λ h → s P d h .fst)
  (λ h → funExt λ p → s P d h .snd p)
  (λ y → st _ y λ k → d λ p → k (s P d (λ _ → y) .snd p))) .snd

nr→uniformLift : NullResizing ℓ → UniformLift
nr→uniformLift nr X setX sX st =
  sheaf⁺→isSheaf X setX st (extraction→sheaf X setX st (nr→extraction nr X sX))
