{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.BooleanValueGraphs {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; con; var; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( instantiate; instantiate-reading; Fits )
open import Forcing.AtomicValueGraphs 𝒮
  using ( EqualityValue; MembershipValue; equalityValueAt; membershipValueAt )
open import Forcing.BooleanSupremum 𝒮 using ( Supremum; supremumAt )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; CodedComplete )
import Forcing.AtomicValueGraphs
import Forcing.BooleanSupremum

open hPropView 𝒮
open At S id using ( _⊨_ )

EqualityBooleanValue : S → S → S → S → S → S → hProp ℓ
EqualityBooleanValue B R z v s t = ∃[ E ∶ S ] EqualityValue B R z E s t ⊓ Supremum B E v

MembershipBooleanValue : S → S → S → S → S → S → hProp ℓ
MembershipBooleanValue B R z v s t = ∃[ E ∶ S ] MembershipValue B R z E s t ⊓ Supremum B E v

equalityBooleanAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
equalityBooleanAt B R z v s t = ∃̇ (equalityValueAt (suc B) (suc R) (suc z) zero (suc s) (suc t)
  ∧̇ supremumAt (suc B) zero (suc v))

membershipBooleanAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
membershipBooleanAt B R z v s t = ∃̇ (membershipValueAt (suc B) (suc R) (suc z) zero (suc s) (suc t)
  ∧̇ supremumAt (suc B) zero (suc v))

equalityBoolean-reading : ∀ {n} (B R z v s t : Fin n) (γ : Vec S n)
  → (γ ⊨ equalityBooleanAt B R z v s t)
    ≡ EqualityBooleanValue (lookup B γ) (lookup R γ) (lookup z γ)
      (lookup v γ) (lookup s γ) (lookup t γ)
equalityBoolean-reading B R z v s t γ = refl

membershipBoolean-reading : ∀ {n} (B R z v s t : Fin n) (γ : Vec S n)
  → (γ ⊨ membershipBooleanAt B R z v s t)
    ≡ MembershipBooleanValue (lookup B γ) (lookup R γ) (lookup z γ)
      (lookup v γ) (lookup s γ) (lookup t γ)
membershipBoolean-reading B R z v s t γ = refl

private
  i₀ i₁ i₂ i₃ i₄ i₅ : Fin 6
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))
  i₅ = suc (suc (suc (suc (suc zero))))

  parameters : (B R z : S) → Fin 6 → Term S 3
  parameters B R z zero = var zero
  parameters B R z (suc zero) = var (suc zero)
  parameters B R z (suc (suc zero)) = var (suc (suc zero))
  parameters B R z (suc (suc (suc zero))) = con z
  parameters B R z (suc (suc (suc (suc zero)))) = con R
  parameters B R z (suc (suc (suc (suc (suc zero))))) = con B

  parameters-fits : (B R z v s t : S)
    → Fits (parameters B R z) (v ∷ s ∷ t ∷ []) (v ∷ s ∷ t ∷ z ∷ R ∷ B ∷ [])
  parameters-fits B R z v s t zero = refl
  parameters-fits B R z v s t (suc zero) = refl
  parameters-fits B R z v s t (suc (suc zero)) = refl
  parameters-fits B R z v s t (suc (suc (suc zero))) = refl
  parameters-fits B R z v s t (suc (suc (suc (suc zero)))) = refl
  parameters-fits B R z v s t (suc (suc (suc (suc (suc zero))))) = refl

equalityGraph : (B R z : S) → Formula S 3
equalityGraph B R z = instantiate (parameters B R z) (equalityBooleanAt i₅ i₄ i₃ i₀ i₁ i₂)

membershipGraph : (B R z : S) → Formula S 3
membershipGraph B R z = instantiate (parameters B R z) (membershipBooleanAt i₅ i₄ i₃ i₀ i₁ i₂)

equalityGraph-reading : (B R z v s t : S)
  → ((v ∷ s ∷ t ∷ []) ⊨ equalityGraph B R z) ≡ EqualityBooleanValue B R z v s t
equalityGraph-reading B R z v s t = instantiate-reading (parameters B R z)
  (equalityBooleanAt i₅ i₄ i₃ i₀ i₁ i₂) (v ∷ s ∷ t ∷ [])
  (v ∷ s ∷ t ∷ z ∷ R ∷ B ∷ []) (parameters-fits B R z v s t)

membershipGraph-reading : (B R z v s t : S)
  → ((v ∷ s ∷ t ∷ []) ⊨ membershipGraph B R z) ≡ MembershipBooleanValue B R z v s t
membershipGraph-reading B R z v s t = instantiate-reading (parameters B R z)
  (membershipBooleanAt i₅ i₄ i₃ i₀ i₁ i₂) (v ∷ s ∷ t ∷ [])
  (v ∷ s ∷ t ∷ z ∷ R ∷ B ∷ []) (parameters-fits B R z v s t)

module WithSeparation
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ)))) where

  module Sets = Forcing.AtomicValueGraphs.WithSeparation 𝒮 extensional separate using ( equalityConditions; equalityConditions-bounded; equalityGraph-only; equalityGraph-total; membershipConditions; membershipConditions-bounded; membershipGraph-only; membershipGraph-total )

  module AtComplete (B R z : S) (L : Lattice B) (complete : CodedComplete B L) where

    open CodedComplete complete
    module Suprema = Forcing.BooleanSupremum.AtComplete 𝒮 extensional B L complete using ( supremum-only; supremum-total )

    equalitySet : S → S → S
    equalitySet = Sets.equalityConditions B R z

    membershipSet : S → S → S
    membershipSet = Sets.membershipConditions B R z

    equalitySet-bounded : (s t : S) → ⟨ equalitySet s t ⊆ˢ B ⟩
    equalitySet-bounded = Sets.equalityConditions-bounded B R z

    membershipSet-bounded : (s t : S) → ⟨ membershipSet s t ⊆ˢ B ⟩
    membershipSet-bounded = Sets.membershipConditions-bounded B R z

    equality : S → S → S
    equality s t = fst (supᴮ (equalitySet s t) (equalitySet-bounded s t))

    membership : S → S → S
    membership s t = fst (supᴮ (membershipSet s t) (membershipSet-bounded s t))

    equality-total : (s t : S) → ⟨ (equality s t ∷ s ∷ t ∷ []) ⊨ equalityGraph B R z ⟩
    equality-total s t = subst ⟨_⟩ (sym (equalityGraph-reading B R z (equality s t) s t))
      ∣ equalitySet s t ,
        subst ⟨_⟩ (Forcing.AtomicValueGraphs.equalityGraph-reading 𝒮 B R z (equalitySet s t) s t)
          (Sets.equalityGraph-total B R z s t) ,
        Suprema.supremum-total (equalitySet s t) (equalitySet-bounded s t) ∣₁

    membership-total : (s t : S) → ⟨ (membership s t ∷ s ∷ t ∷ []) ⊨ membershipGraph B R z ⟩
    membership-total s t = subst ⟨_⟩ (sym (membershipGraph-reading B R z (membership s t) s t))
      ∣ membershipSet s t ,
        subst ⟨_⟩ (Forcing.AtomicValueGraphs.membershipGraph-reading 𝒮 B R z (membershipSet s t) s t)
          (Sets.membershipGraph-total B R z s t) ,
        Suprema.supremum-total (membershipSet s t) (membershipSet-bounded s t) ∣₁

    equality-bounded : (v s t : S) → ⟨ (v ∷ s ∷ t ∷ []) ⊨ equalityGraph B R z ⟩ → ⟨ v ∈ˢ B ⟩
    equality-bounded v s t h = rec₁ ⟨ v ∈ˢ B ⟩isProp
      (λ { (E , hE , hv) → fst hv }) (subst ⟨_⟩ (equalityGraph-reading B R z v s t) h)

    membership-bounded : (v s t : S) → ⟨ (v ∷ s ∷ t ∷ []) ⊨ membershipGraph B R z ⟩ → ⟨ v ∈ˢ B ⟩
    membership-bounded v s t h = rec₁ ⟨ v ∈ˢ B ⟩isProp
      (λ { (E , hE , hv) → fst hv }) (subst ⟨_⟩ (membershipGraph-reading B R z v s t) h)

    equality-only : (v s t : S) → ⟨ (v ∷ s ∷ t ∷ []) ⊨ equalityGraph B R z ⟩ → v ≡ equality s t
    equality-only v s t h = rec₁ (isSetS v (equality s t))
      (λ { (E , hE , hsup) → Suprema.supremum-only (equalitySet s t) (equalitySet-bounded s t) v
        (subst (λ X → ⟨ Supremum B X v ⟩)
          (Sets.equalityGraph-only B R z E s t (subst ⟨_⟩
            (sym (Forcing.AtomicValueGraphs.equalityGraph-reading 𝒮 B R z E s t)) hE)) hsup) })
      (subst ⟨_⟩ (equalityGraph-reading B R z v s t) h)

    membership-only : (v s t : S) → ⟨ (v ∷ s ∷ t ∷ []) ⊨ membershipGraph B R z ⟩ → v ≡ membership s t
    membership-only v s t h = rec₁ (isSetS v (membership s t))
      (λ { (E , hE , hsup) → Suprema.supremum-only (membershipSet s t) (membershipSet-bounded s t) v
        (subst (λ X → ⟨ Supremum B X v ⟩)
          (Sets.membershipGraph-only B R z E s t (subst ⟨_⟩
            (sym (Forcing.AtomicValueGraphs.membershipGraph-reading 𝒮 B R z E s t)) hE)) hsup) })
      (subst ⟨_⟩ (membershipGraph-reading B R z v s t) h)

    equality-unique : (s t : S)
      → isContr (Σ[ v ∶ S ] ⟨ (v ∷ s ∷ t ∷ []) ⊨ equalityGraph B R z ⟩)
    equality-unique s t = (equality s t , equality-total s t) ,
      λ { (v , h) → Σ≡Prop (λ v → ⟨ (v ∷ s ∷ t ∷ []) ⊨ equalityGraph B R z ⟩isProp)
        (sym (equality-only v s t h)) }

    membership-unique : (s t : S)
      → isContr (Σ[ v ∶ S ] ⟨ (v ∷ s ∷ t ∷ []) ⊨ membershipGraph B R z ⟩)
    membership-unique s t = (membership s t , membership-total s t) ,
      λ { (v , h) → Σ≡Prop (λ v → ⟨ (v ∷ s ∷ t ∷ []) ⊨ membershipGraph B R z ⟩isProp)
        (sym (membership-only v s t h)) }
