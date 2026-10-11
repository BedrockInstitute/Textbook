{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe 2 (positive theorem, no resizing).
-- In the sheaf hierarchy V♯, the type of members of the two-element set
-- {∅, {∅}} is equivalent to Ω₀, the type of ¬¬-stable ℓ-propositions.
-- Hence the book's lemma `V.Presentation.small` ("every set has a small type
-- of members", proved there from ΩResizing (ℓ-suc ℓ) ℓ) already implies
-- Ω¬¬-resizing: the ¬¬-stable ℓ-propositions form an essentially ℓ-small type.
-- Small presentations are therefore not available predicatively, and with
-- them go V.Constructions.⋃_, sucV, separate and 𝒫V as implemented.

open import Base.Prelude

module PresentationNeedsResizing {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isDense; isNull; hProp♯; ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; squash♯; dense♯; rec♯ )
open import Base.InternalClassical using ( decProp; denseDec )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; glue; glue-β; sep; trunc; _∈_; 𝒮ᵥ; Path♯; nullPath )
open import LocallySmall {ℓ}
  using ( Ω₀; Ω₀≡; stable₀; ⊥ₚ; null⊥₀; ∈-small; ∈-smallNull; isProp∈ )

open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

open import Cubical.Foundations.Equiv using ( fiber; compEquiv )

Mem : V♯ → Type (ℓ-suc ℓ)
Mem v = Σ[ z ∶ V♯ ] z ∈ᵗ v

isEssSmall : Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
isEssSmall A = Σ[ X ∶ Type ℓ ] (X ≃ A)

------------------------------------------------------------------------
-- ∅, {∅} and {∅, {∅}}

∅ one two : V♯
∅ = sett (⊥* {ℓ}) (λ ())
one = sett (⊤* {ℓ}) (λ _ → ∅)
two = sett (⊤* {ℓ} ⊎ ⊤* {ℓ}) (⊎-rec (λ _ → ∅) (λ _ → one))

∅∉∅ : ∅ ∈ᵗ ∅ → ⊥₀
∅∉∅ = rec♯ ⊥ₚ null⊥₀ λ u → ⊥*-rec (u .fst)

∅∈one : ∅ ∈ᵗ one
∅∈one = ∣ tt* , refl ∣♯

------------------------------------------------------------------------
-- From a ¬¬-stable proposition Q to the member {∅ | Q} of two

-- glue over the dense proposition Q ∨ ¬Q: {∅} if Q holds, ∅ if it fails
sub : Ω₀ → V♯
sub Q = glue (decProp (Q .fst)) (denseDec (Q .fst)) (⊎-rec (λ _ → one) (λ _ → ∅))

sub∈two : (Q : Ω₀) → sub Q ∈ᵗ two
sub∈two Q = dense♯ P d which
  where
  P = decProp (Q .fst)
  d = denseDec (Q .fst)
  h = ⊎-rec (λ _ → one) (λ _ → ∅)
  which : ⟨ P ⟩ → ∥ fiber (⊎-rec (λ _ → ∅) (λ _ → one)) (sub Q) ∥♯[ ℓ ]
  which (inl q)  = ∣ inr tt* , sym (glue-β P d h (inl q)) ∣♯
  which (inr nq) = ∣ inl tt* , sym (glue-β P d h (inr nq)) ∣♯

∈sub→ : (Q : Ω₀) → ∅ ∈ᵗ sub Q → ⟨ Q ⟩♯
∈sub→ Q m = stable₀ Q λ nq → ∅∉∅ (m (inr nq))

∈sub← : (Q : Ω₀) → ⟨ Q ⟩♯ → ∅ ∈ᵗ sub Q
∈sub← Q q (inl _)  = ∅∈one
∈sub← Q q (inr nq) = ⊥₀-rec (nq q)

------------------------------------------------------------------------
-- From a member z of two to the small stable proposition "∅ ∈ z"

has∅ : V♯ → Ω₀
has∅ z = ∈-small ∅ z .fst , ∈-smallNull ∅ z

e∅ : (z : V♯) → (∅ ∈ᵗ z) ≃ ⟨ has∅ z ⟩♯
e∅ z = ∈-small ∅ z .snd

member→one : (z : V♯) → z ∈ᵗ two → ∅ ∈ᵗ z → one ≡ z
member→one z m h = rec♯ (Path♯ one z) (nullPath one z) which m
  where
  which : fiber (⊎-rec (λ _ → ∅) (λ _ → one)) z → one ≡ z
  which (inl _ , p) = ⊥₀-rec (∅∉∅ (subst (∅ ∈ᵗ_) (sym p) h))
  which (inr _ , p) = p

member→∅ : (z : V♯) → z ∈ᵗ two → (∅ ∈ᵗ z → ⊥₀) → ∅ ≡ z
member→∅ z m nh = rec♯ (Path♯ ∅ z) (nullPath ∅ z) which m
  where
  which : fiber (⊎-rec (λ _ → ∅) (λ _ → one)) z → ∅ ≡ z
  which (inl _ , p) = p
  which (inr _ , p) = ⊥₀-rec (nh (subst (∅ ∈ᵗ_) p ∅∈one))

------------------------------------------------------------------------
-- The equivalence

Φ : Ω₀ → Mem two
Φ Q = sub Q , sub∈two Q

Ψ : Mem two → Ω₀
Ψ (z , _) = has∅ z

ΨΦ : (Q : Ω₀) → Ψ (Φ Q) ≡ Q
ΨΦ Q = Ω₀≡ (λ h → ∈sub→ Q (invEq (e∅ (sub Q)) h))
                (λ q → equivFun (e∅ (sub Q)) (∈sub← Q q))

ΦΨ : (w : Mem two) → Φ (Ψ w) ≡ w
ΦΨ (z , m) = Σ≡Prop (λ z → isProp∈ z two) (sep P d (sub Q) z k)
  where
  Q = has∅ z
  P = decProp (Q .fst)
  d = denseDec (Q .fst)
  h = ⊎-rec (λ _ → one) (λ _ → ∅)
  k : ⟨ P ⟩ → sub Q ≡ z
  k (inl q)  = glue-β P d h (inl q) ∙ member→one z m (invEq (e∅ z) q)
  k (inr nq) = glue-β P d h (inr nq) ∙ member→∅ z m (λ h' → nq (equivFun (e∅ z) h'))

Mem-two≃Ω₀ : Mem two ≃ Ω₀
Mem-two≃Ω₀ = isoToEquiv (iso Ψ Φ ΨΦ ΦΨ)

-- Theorem.  Small presentations force Ω¬¬-resizing.
smallMembers→Ω¬¬Resizing : isEssSmall (Mem two) → isEssSmall Ω₀
smallMembers→Ω¬¬Resizing (X , e) = X , compEquiv e Mem-two≃Ω₀
