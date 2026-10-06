{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.BooleanModelTransfer {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete; _≤ᴮ_; ⊆ˢ-trans )
import FOL.Semantics
import Forcing.OrdinaryTheory
import Forcing.OrdinaryUltrafilter
import Forcing.OrdinaryQuotient
import Forcing.FormulaBoolean
import Forcing.BooleanOrderReflection

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private module Reflection = Forcing.BooleanOrderReflection.FromZFC.AtAlgebra 𝒮 model lem B L Cm using ( order-from-ultrafilters; module Supplier )
    private module Supplier = Reflection.Supplier using ( Predicate; decides; module AtRelation )
    private module Decoding = Supplier.AtRelation R reading using ( decoded )

    ValidName : Type ℓ
    ValidName = Σ[ t ∶ S ] ⟨ Name B t ⟩

    names : ∀ {n} → Vec ValidName n → Vec S n
    names [] = []
    names (t ∷ γ) = fst t ∷ names γ

    named : ∀ {n} (γ : Vec ValidName n) (i : Fin n) → ⟨ Name B (lookup i (names γ)) ⟩
    named [] ()
    named (t ∷ γ) zero = snd t
    named (t ∷ γ) (suc i) = named γ i

    pack : ∀ {n} (γ : Vec S n) → ((i : Fin n) → ⟨ Name B (lookup i γ) ⟩) → Vec ValidName n
    pack [] valid = []
    pack (t ∷ γ) valid = (t , valid zero) ∷ pack γ (λ i → valid (suc i))

    names-pack : ∀ {n} (γ : Vec S n) (valid : (i : Fin n) → ⟨ Name B (lookup i γ) ⟩)
      → names (pack γ valid) ≡ γ
    names-pack [] valid = refl
    names-pack (t ∷ γ) valid = cong (t ∷_) (names-pack γ (λ i → valid (suc i)))

    module AtUltrafilter (U : S) (good : ⟨ Supplier.Predicate U ⟩) where

      module Quotient = Forcing.OrdinaryUltrafilter.FromZFC.AtAlgebra.AtUltrafilter 𝒮 model lem B L Cm Kc R reading (λ p → p ∈ˢ U) (Decoding.decoded U good) (Supplier.decides U good)

      opaque
        unfolding Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.structure

        ordinaryZFC : Forcing.OrdinaryTheory.OrdinaryZFC Quotient.structure
        ordinaryZFC = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.ordinaryZFC
          𝒮 model lem B L Cm Kc R reading (λ p → p ∈ˢ U) (Decoding.decoded U good) (Supplier.decides U good)

      names-agreement : ∀ {n} (γ : Vec ValidName n) → Quotient.names γ ≡ names γ
      names-agreement [] = refl
      names-agreement (t ∷ γ) = cong (fst t ∷_) (names-agreement γ)

    module WithConstants {κ} (K : Type κ) (ν : K → ValidName) where

      module Values = Forcing.FormulaBoolean.FromZFC.AtAlgebra.WithConstants 𝒮 model lem B L Cm Kc R reading K (λ c → fst (ν c)) (λ c → snd (ν c)) using ( value; value-reading; module Compiled; module Formulas )
      module Compiled = Values.Compiled

      Consequence : ∀ {n} → Formula K n → Formula K n → Type (ℓ-max (ℓ-suc ℓ) κ)
      Consequence {n} φ ψ = (𝒯 : ZFStructureₕ ℓ) → Forcing.OrdinaryTheory.OrdinaryZFC 𝒯
        → (ι : K → ZFStructure.S 𝒯) → (η : Vec (ZFStructure.S 𝒯) n)
        → ⟨ FOL.Semantics.At._⊨_ 𝒯 K ι η φ ⟩ → ⟨ FOL.Semantics.At._⊨_ 𝒯 K ι η ψ ⟩

      module Interpreted (U : S) (good : ⟨ Supplier.Predicate U ⟩) where

        private module Supplied = AtUltrafilter U good using ( names-agreement; ordinaryZFC; module Quotient )
        module Quotient = Supplied.Quotient using ( Carrier; inhabitant; names; structure; values; module Sentences; module WithConstants; value )
        module Formulas = Quotient.WithConstants K ν using ( boolean-truth; module Model )
        open Supplied using ( ordinaryZFC )

        abstract
          truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n)
            → (fst (Values.value φ (names γ)) ∈ˢ U)
              ≡ Formulas.Model._⊨_ (Quotient.values γ) φ
          truth φ γ = cong (λ δ → fst (Values.value φ δ) ∈ˢ U) (sym (Supplied.names-agreement γ))
            ∙ Formulas.boolean-truth φ γ

      abstract
        value-consequence : ∀ {n} (φ ψ : Formula K n) → Consequence φ ψ
          → (γ : Vec ValidName n) → ⟨ Values.value φ (names γ) ≤ᴮ Values.value ψ (names γ) ⟩
        value-consequence φ ψ consequence γ = Reflection.order-from-ultrafilters
          (Values.value φ (names γ)) (Values.value ψ (names γ)) transfer
          where
          transfer : (U : S) → ⟨ Supplier.Predicate U ⟩
            → ⟨ fst (Values.value φ (names γ)) ∈ˢ U ⟩ → ⟨ fst (Values.value ψ (names γ)) ∈ˢ U ⟩
          transfer U good antecedent = subst ⟨_⟩ (sym (Target.truth ψ γ))
            (consequence Target.Quotient.structure (AtUltrafilter.ordinaryZFC U good)
              (λ c → Target.Quotient.value (ν c)) (Target.Quotient.values γ)
              (subst ⟨_⟩ (Target.truth φ γ) antecedent))
            where
            module Target = Interpreted U good using ( truth; module Quotient )

        forcing-consequence : ∀ {n} (φ ψ : Formula K n) → Consequence φ ψ
          → (γ : Vec ValidName n) (p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩
          → ⟨ Compiled.Forces φ (names γ) p ⟩ → ⟨ Compiled.Forces ψ (names γ) p ⟩
        forcing-consequence φ ψ consequence γ p positive antecedent = subst ⟨_⟩
          (Values.value-reading ψ (names γ) (named γ) point nonzero)
          (⊆ˢ-trans (subst ⟨_⟩ (sym (Values.value-reading φ (names γ) (named γ) point nonzero)) antecedent)
            (value-consequence φ ψ consequence γ))
          where
          point : Pt B
          point = p , fst positive

          nonzero : point ≡ Lattice.⊥ᴮ L → ⟨ ⊥ {ℓ} ⟩
          nonzero equal = snd positive (OrdinaryZFC.equality-realizes model p (fst (Lattice.⊥ᴮ L)) (cong fst equal))

        forcing-on-names : ∀ {n} (φ ψ : Formula K n) → Consequence φ ψ
          → (γ : Vec S n) → Values.Formulas.Named γ
          → (p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩
          → ⟨ Compiled.Forces φ γ p ⟩ → ⟨ Compiled.Forces ψ γ p ⟩
        forcing-on-names φ ψ consequence γ valid p positive antecedent = subst
          (λ δ → ⟨ Compiled.Forces ψ δ p ⟩) (names-pack γ valid)
          (forcing-consequence φ ψ consequence (pack γ valid) p positive
            (subst (λ δ → ⟨ Compiled.Forces φ δ p ⟩) (sym (names-pack γ valid)) antecedent))
