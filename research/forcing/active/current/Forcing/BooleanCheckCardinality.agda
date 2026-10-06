{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.BooleanCheckCardinality {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; ∃̇_ )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE; injectionAt; cardinalLEAt )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
import Forcing.ConditionOrder
import Forcing.FormulaRenaming
import Forcing.BooleanModelTransfer
open import FOL.Manipulation.Renaming using ( renameFo )
open import Forcing.Generic 𝒮 using ( Positive )
import Forcing.BooleanCheckFunctions

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Functions = Forcing.BooleanCheckFunctions.FromZFC 𝒮 model lem using ( module AtAlgebra; module Checks )
  module Checks = Functions.Checks using ( check; check-name )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private
      z : S
      z = fst (Lattice.⊥ᴮ L)

    private module CheckFunctions = Functions.AtAlgebra B L Cm Kc R reading using ( module Order; module WithBase )
    module Order = CheckFunctions.Order using ( order )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z Order.order

    module WithBase (b : S) (hb : ⟨ b ∈ˢ B ⟩) where

      module WithConstants {κ} (K : Type κ) (ν : K → Σ[ t ∶ S ] ⟨ Name B t ⟩) where

        private module Checked = CheckFunctions.WithBase.WithConstants b hb K ν using ( module Compiled; check-injection )
        private module Renaming = Forcing.FormulaRenaming.AtParameters.WithConstants 𝒮 B R z K (λ c → fst (ν c)) using ( forces-rename )
        private module Transfer = Forcing.BooleanModelTransfer.FromZFC.AtAlgebra.WithConstants 𝒮 model lem B L Cm Kc R reading K ν using ( Consequence; forcing-on-names )
        module Compiled = Checked.Compiled using ( Forces )
        open Compiled using ( Forces )

        Named : ∀ {n} → Vec S n → Type ℓ
        Named {n} γ = (i : Fin n) → ⟨ Name B (lookup i γ) ⟩

        private
          named-cons : ∀ {n} (γ : Vec S n) → Named γ → (x : S) → ⟨ Name B x ⟩ → Named (x ∷ γ)
          named-cons γ named x hx zero = hx
          named-cons γ named x hx (suc i) = named i

          cardinal-renaming : ∀ {n m} (ρ : Fin n → Fin m) (A D : Fin n)
            → renameFo ρ (cardinalLEAt {K = K} A D) ≡ cardinalLEAt (ρ A) (ρ D)
          cardinal-renaming ρ A D = refl

          injection-consequence : ∀ {n} (A D F : Fin n)
            → Transfer.Consequence (injectionAt A D F) (cardinalLEAt A D)
          injection-consequence A D F 𝒯 target ι η injection = ∣ lookup F η , injection ∣₁

          consequence : ∀ {n} (φ ψ : Formula K n) → Transfer.Consequence φ ψ
            → (γ : Vec S n) → Named γ → (p : S) → ⟨ Positive B z p ⟩
            → ⟨ Forces φ γ p ⟩ → ⟨ Forces ψ γ p ⟩
          consequence φ ψ law γ named p positive = Transfer.forcing-on-names φ ψ law γ named p positive

          bound-on-injection : ∀ {n} (A D F : Fin n) (γ : Vec S n) → Named γ → (X Y f p : S)
            → ⟨ Injection X Y f ⟩ → lookup A γ ≡ Checks.check b X
            → lookup D γ ≡ Checks.check b Y → lookup F γ ≡ Checks.check b f
            → ⟨ Below B R z p b ⟩ → ⟨ Forces (cardinalLEAt A D) γ p ⟩
          bound-on-injection A D F γ named X Y f p injection atA atD atF below =
            consequence (injectionAt A D F) (cardinalLEAt A D) (injection-consequence A D F)
              γ named p (fst below , fst (snd below))
              (Checked.check-injection A D F γ named X Y f p injection atA atD atF below)

          drop-environment : ∀ {n} (φ : Formula K n) (ψ : Formula K (suc n))
            → renameFo suc φ ≡ ψ → (γ : Vec S n) (δ : Vec S (suc n))
            → ((i : Fin n) → lookup (suc i) δ ≡ lookup i γ) → (p : S)
            → ⟨ Forces ψ δ p ⟩ → ⟨ Forces φ γ p ⟩
          drop-environment φ ψ same γ δ agree p = subst
            {x = Forces ψ δ p} {y = Forces φ γ p} ⟨_⟩
            (cong (λ χ → Forces χ δ p) (sym same)
              ∙ Renaming.forces-rename suc φ δ γ agree p)

          lifted-bound : ∀ {n} (A D : Fin n) (γ : Vec S n) (δ : Vec S (suc n)) → Named δ
            → (X Y f p : S) → ⟨ Injection X Y f ⟩
            → lookup (suc A) δ ≡ Checks.check b X → lookup (suc D) δ ≡ Checks.check b Y
            → lookup zero δ ≡ Checks.check b f
            → ((i : Fin n) → lookup (suc i) δ ≡ lookup i γ) → ⟨ Below B R z p b ⟩
            → ⟨ Forces (cardinalLEAt A D) γ p ⟩
          lifted-bound A D γ δ named X Y f p injection atA atD atF agree below =
            drop-environment (cardinalLEAt A D) (cardinalLEAt (suc A) (suc D))
              (cardinal-renaming suc A D) γ δ agree p
              (bound-on-injection (suc A) (suc D) zero δ named X Y f p injection atA atD atF below)

          with-injection : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (X Y f p : S)
            → ⟨ Injection X Y f ⟩ → lookup A γ ≡ Checks.check b X
            → lookup D γ ≡ Checks.check b Y → ⟨ Below B R z p b ⟩
            → ⟨ Forces (cardinalLEAt A D) γ p ⟩
          with-injection A D γ named X Y f p injection atA atD below =
            lifted-bound A D γ (Checks.check b f ∷ γ)
              (named-cons γ named (Checks.check b f) (Checks.check-name B b f hb))
              X Y f p injection atA atD refl (λ i → refl) below

          eliminate-bound : (X Y : S) (P : hProp ℓ)
            → ((f : S) → ⟨ Injection X Y f ⟩ → ⟨ P ⟩) → ⟨ CardinalLE X Y ⟩ → ⟨ P ⟩
          eliminate-bound X Y P step = rec₁ ⟨ P ⟩isProp (λ { (f , injection) → step f injection })

        abstract
          check-cardinality : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (X Y p : S)
            → ⟨ CardinalLE X Y ⟩ → lookup A γ ≡ Checks.check b X
            → lookup D γ ≡ Checks.check b Y → ⟨ Below B R z p b ⟩
            → ⟨ Forces (cardinalLEAt A D) γ p ⟩
          check-cardinality A D γ named X Y p bound atA atD below =
            eliminate-bound X Y (Forces (cardinalLEAt A D) γ p)
              (λ f injection → with-injection A D γ named X Y f p injection atA atD below) bound
