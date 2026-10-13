{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, question G, the "ImageShift only" route): the decisive internal
-- patterns for proving the milestones from (sr)(Ω♯r)(ImageShift) without Description.
--   (G1) the internal least-ordinal principle on V♯ in the stable reading holds with no
--        assumption: a ¬¬-inhabited stable class of ordinals ¬¬-has a least member
--        (∃⁺, not data) (`LeastInternal.leastOrd⁺`).  Instance for the book's ordinals,
--        with trichotomy from V.Ordinal.Linear, under Ω♯r (module `LeastL`).
--   (G2) an internal reflection step from ImageShift: for a set a and a stable relation
--        "σ answers x" with ¬¬-existing answering ordinals, the set of least answering
--        ordinals of the members of a exists in the ∃⁺ sense (`Reflect.collectLeast`).
--        Nothing is extracted; the stages stay inside ¬¬.
--   (G3) in the sheaf reading the orthodox internal forms specialize to the present
--        record for free: an internal ∃! hypothesis gives the isContr hypothesis
--        (`Orthodox.orthodox→data`), and an internal ∃ b. ∀ x. (x ∈ b ⇔ Q x) conclusion
--        gives isContr (SetOf Q) (`Orthodox.orthodox→setOf`), both by the free extraction
--        on the ℓ-sheaf V♯.
open import Base.Prelude
module ImageShiftOnly {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isNull; ⟨_⟩♯; Ω♯⁺; Ω♯⁺≡; ∥∥♯→¬¬; nullΠ; null∧; null¬; extract; module Connectives )
open import Base.Resizing using ( Ω♯Resizing )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ; PathΩ; nullPath; isSheafV♯; ∈-induction; extensionalV )
open import StableLogic {ℓ}
open import Description {ℓ} using ( stableV♯ )
open import ExtractionTransfer {ℓ} using ( Unique )
open import SheafifiedV {ℓ}
open import Completion {ℓ} using ( _⇔⁺_ )
open import LSheafified {ℓ} using ( ᵗ→mem; module Constructible )
open import Replacement {ℓ} using ( ImageShift )
open import ImageShiftForms {ℓ} using ( Replacement⁺; imageShift→replacement⁺ )

open import Cubical.Foundations.HLevels using ( inhProp→isContr )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

------------------------------------------------------------------------
-- (G1) the internal least-element principle, with no assumption

module LeastInternal (Ord : V♯ → Ω⁺)
  (tri : (x y : V♯) → ⟨ Ord x ⟩♯ → ⟨ Ord y ⟩♯
       → (((x ∈ᵗ y) ⊎ ((x ≡ y) ⊎ (y ∈ᵗ x))) → ⊥₀) → ⊥₀) where

  IsLeast : (V♯ → Ω⁺) → V♯ → Ω⁺
  IsLeast φ x = φ x ∧⁺ ∀⁺ λ y → φ y ⇒⁺ ¬⁺ ((y ∈ x) .fst)

  unique : (φ : V♯ → Ω⁺) → ((x : V♯) → ⟨ φ x ⟩♯ → ⟨ Ord x ⟩♯) → Unique (IsLeast φ)
  unique φ ord x x' (p , m) (p' , m') = stableV♯ x x' λ k →
    tri x x' (ord x p) (ord x' p') (⊎-rec (m' x p) (⊎-rec k (m x' p')))

  -- if no least member existed, membership induction would empty the class
  none : (φ : V♯ → Ω⁺) → ((Σ[ x ∶ V♯ ] ⟨ IsLeast φ x ⟩♯) → ⊥₀) → (x : V♯) → ⟨ φ x ⟩♯ → ⊥₀
  none φ k = ∈-induction (λ x → ¬ (φ x .fst)) (λ x → null¬ ℓ (φ x .fst))
    λ x ih p → k (x , p , λ y q l → ih y l q)

  -- the internal principle: ∃⁺ x. φ x  →  ∃⁺ x. IsLeast φ x
  leastOrd⁺ : (φ : V♯ → Ω⁺) → ((x : V♯) → ⟨ φ x ⟩♯ → ⟨ Ord x ⟩♯)
            → ⟨ ∃⁺ φ ⟩♯ → ⟨ ∃⁺ (IsLeast φ) ⟩♯
  leastOrd⁺ φ ord nn k = nn (rec₁ isProp⊥ λ v → none φ (λ l → k ∣ l ∣₁) (v .fst) (v .snd))

-- the instance for the book's ordinals: trichotomy from V.Ordinal.Linear, read in ¬¬
module LeastL (Ω♯r : Ω♯Resizing ℓ) where
  open Constructible Ω♯r using ( Ord )
  open import V.Ordinal.Linear {ℓ} Ω♯r using ( Tri; ord-tri )

  tri : (x y : V♯) → ⟨ Ord x ⟩♯ → ⟨ Ord y ⟩♯ → (((x ∈ᵗ y) ⊎ ((x ≡ y) ⊎ (y ∈ᵗ x))) → ⊥₀) → ⊥₀
  tri x y ox oy k = ∥∥♯→¬¬ (ord-tri x ox y oy) (rec₁ isProp⊥ k)

  open LeastInternal Ord tri public

------------------------------------------------------------------------
-- (G2) the internal reflection step: collect the least answering ordinals

module Reflect (Ord : V♯ → Ω⁺)
  (tri : (x y : V♯) → ⟨ Ord x ⟩♯ → ⟨ Ord y ⟩♯
       → (((x ∈ᵗ y) ⊎ ((x ≡ y) ⊎ (y ∈ᵗ x))) → ⊥₀) → ⊥₀)
  (sh : ImageShift) where

  open LeastInternal Ord tri

  -- Q x σ: "the ordinal σ answers the parameter x"
  collectLeast : (a : V♯) (Q : V♯ → V♯ → Ω⁺)
    → ((x σ : V♯) → ⟨ Q x σ ⟩♯ → ⟨ Ord σ ⟩♯)
    → ((x : V♯) → x ∈ᵗ a → ⟨ ∃⁺ (Q x) ⟩♯)
    → ⟨ ∃⁺ (λ b → ∀⁺ λ σ → memᵥ σ b ⇔⁺ ∃⁺ λ x → memᵥ x a ∧⁺ IsLeast (Q x) σ) ⟩♯
  collectLeast a Q ord ex = imageShift→replacement⁺ sh a (λ x → IsLeast (Q x))
    (λ x _ → unique (Q x) (ord x))
    (λ x m → leastOrd⁺ (Q x) (ord x) (ex x m))

------------------------------------------------------------------------
-- (G3) the sheaf reading: orthodox internal forms give the record's data forms for free

module Orthodox where
  open Connectives {ℓ} {ℓ-suc ℓ}

  ∃!̃ : (V♯ → Ω♯⁺ ℓ) → Ω♯⁺ ℓ
  ∃!̃ φ = ∃̃[ y ∶ V♯ ] (φ y ∧̃ (∀̃[ y' ∶ V♯ ] (φ y' ⇒̃ PathΩ y' y)))

  -- the internal ∃! hypothesis of Replacement gives the isContr hypothesis of the record
  orthodox→data : (φ : V♯ → Ω♯⁺ ℓ) → ⟨ ∃!̃ φ ⟩♯ → isContr (Σ[ y ∶ V♯ ] ⟨ φ y ⟩♯)
  orthodox→data φ t = inhProp→isContr (w .fst , w .snd .fst) λ { (y , p) (y' , p') →
    Σ≡Prop (λ y → ⟨ φ y .fst ⟩isProp) (w .snd .snd y p ∙ sym (w .snd .snd y' p')) }
    where
    ψ : V♯ → hProp (ℓ-suc ℓ)
    ψ y = (φ y ∧̃ (∀̃[ y' ∶ V♯ ] (φ y' ⇒̃ PathΩ y' y))) .fst
    nψ : (y : V♯) → isNull ℓ (ψ y)
    nψ y = (φ y ∧̃ (∀̃[ y' ∶ V♯ ] (φ y' ⇒̃ PathΩ y' y))) .snd
    uψ : (y y' : V♯) → ⟨ ψ y ⟩ → ⟨ ψ y' ⟩ → y ≡ y'
    uψ y y' (p , _) (_ , u') = u' y p
    w : Σ[ y ∶ V♯ ] ⟨ ψ y ⟩
    w = extract isSheafV♯ ψ nψ uψ t

  -- the internal "∃ b. ∀ x. x ∈ b ⇔ Q x" gives the set as data, unique by extensionality
  SetOf : (V♯ → Ω♯⁺ ℓ) → Type (ℓ-suc (ℓ-suc ℓ))
  SetOf Q = Σ[ b ∶ V♯ ] ((x : V♯) → (x ∈ b) ≡ Q x)

  orthodox→setOf : (Q : V♯ → Ω♯⁺ ℓ)
    → ⟨ ∃̃[ b ∶ V♯ ] ∀̃[ x ∶ V♯ ] (((x ∈ b) ⇒̃ Q x) ∧̃ (Q x ⇒̃ (x ∈ b))) ⟩♯
    → isContr (SetOf Q)
  orthodox→setOf Q t = inhProp→isContr (w .fst , λ x → Ω♯⁺≡ (w .snd x .fst) (w .snd x .snd))
    λ { (b , s) (b' , s') → Σ≡Prop (λ b → isPropΠ λ x → isSetΩ♯⁺ _ _)
          (extensionalV λ x → s x ∙ sym (s' x)) }
    where
    open import Base.DoubleNegationSheaf using ( isSetHProp♯ )
    isSetΩ♯⁺ : isSet (Ω♯⁺ ℓ)
    isSetΩ♯⁺ = isSetHProp♯ ℓ (ℓ-suc ℓ)
    ψ : V♯ → hProp (ℓ-suc ℓ)
    ψ b = (∀̃[ x ∶ V♯ ] (((x ∈ b) ⇒̃ Q x) ∧̃ (Q x ⇒̃ (x ∈ b)))) .fst
    nψ : (b : V♯) → isNull ℓ (ψ b)
    nψ b = (∀̃[ x ∶ V♯ ] (((x ∈ b) ⇒̃ Q x) ∧̃ (Q x ⇒̃ (x ∈ b)))) .snd
    uψ : (b b' : V♯) → ⟨ ψ b ⟩ → ⟨ ψ b' ⟩ → b ≡ b'
    uψ b b' s s' = extensionalV λ x → Ω♯⁺≡ (λ m → s' x .snd (s x .fst m)) (λ m → s x .snd (s' x .fst m))
    w : Σ[ b ∶ V♯ ] ⟨ ψ b ⟩
    w = extract isSheafV♯ ψ nψ uψ t
