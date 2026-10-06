{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K11.LWitness {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
import FOL.Semantics
open import L.Constructible {ℓ} using ( 𝒮ʟ; Lset; isL; Lset→isL )
open import L.ExistentialReflection {ℓ} lem
  using ( SatEx; pickStage; pickStage-ord; pickWitness )
open import L.Choice.StageOrders {ℓ} lem using ( stageOrder )
open import L.WellOrder.Base {ℓ-suc ℓ} using ( leastOfFormula )
open import Cubical.HITs.CumulativeHierarchy.Base using ( _∈_ )
open import Cubical.HITs.CumulativeHierarchy.Properties
  using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber; ∈∈ₛ; ∈ₛ⟪_⟫↪_ )
import Cubical.HITs.PropositionalTruncation as Truncation

open hPropView 𝒮ʟ
private module Semantics = FOL.Semantics 𝒮ʟ using ( FormulaPredicate; module At )
open Semantics.At S id using ( _⊨_ )

module For {n : ℕ} (φ : Formula S (suc n)) (γ : Vec S n) where

  private
    α = pickStage φ γ
    oα = pickStage-ord φ γ

  Candidate : Type ℓ
  Candidate = ⟪ Lset α ⟫

  element : Candidate → S
  element x = ⟪ Lset α ⟫↪ x
    , Lset→isL α oα (⟪ Lset α ⟫↪ x)
        (∈∈ₛ {a = ⟪ Lset α ⟫↪ x} {b = Lset α} .snd
          (∈ₛ⟪ Lset α ⟫↪ x))

  predicate : Candidate → hProp (ℓ-suc ℓ)
  predicate x = (element x ∷ γ) ⊨ φ

  presented : Semantics.FormulaPredicate Candidate S id predicate
  presented = record
    { arity = suc n
    ; formula = φ
    ; environment = λ x → element x ∷ γ
    ; reading = λ _ → refl }

  nonempty : ⟨ SatEx φ γ ⟩
    → Truncation.∥ Σ[ x ∶ Candidate ] ⟨ predicate x ⟩ ∥₁
  nonempty h = Truncation.map into (pickWitness φ γ h)
    where
    into : Σ[ x ∶ S ] (⟨ fst x ∈ Lset α ⟩ × ⟨ (x ∷ γ) ⊨ φ ⟩)
      → Σ[ x ∶ Candidate ] ⟨ predicate x ⟩
    into (x , hx , hφ) = fst f
      , subst (λ y → ⟨ (y ∷ γ) ⊨ φ ⟩) (sym q) hφ
      where
      f = ∈-asFiber {a = fst x} {b = Lset α} hx
      q : element (fst f) ≡ x
      q = Σ≡Prop (λ y → ⟨ isL y ⟩isProp) (snd f)

  witness : ⟨ SatEx φ γ ⟩ → Σ[ x ∶ S ] ⟨ (x ∷ γ) ⊨ φ ⟩
  witness h = element (fst selected) , fst (snd selected)
    where
    selected = leastOfFormula (stageOrder α oα) presented lem (nonempty h)

  witness-independent : (h k : ⟨ SatEx φ γ ⟩)
    → fst (witness h) ≡ fst (witness k)
  witness-independent h k = cong (λ t → fst (witness t))
    (⟨ SatEx φ γ ⟩isProp h k)

select : ∀ {n} (φ : Formula S (suc n)) (γ : Vec S n)
  → ⟨ SatEx φ γ ⟩ → Σ[ x ∶ S ] ⟨ (x ∷ γ) ⊨ φ ⟩
select φ γ = For.witness φ γ
