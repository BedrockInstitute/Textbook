{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.RegularOpenRelation {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ⊥̇; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( Entry; instantiate; instantiate-reading; Fits )
open import Forcing.AtomicSyntax 𝒮 using ( Below; MemForce )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ChainCondition 𝒮 using ( Compatible )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice )
import Forcing.ConditionOrder
import Forcing.RegularOpenDensity
import Forcing.CheckRelationForcing
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  graphParameters : Fin 2 → Term S 3
  graphParameters zero = var zero
  graphParameters (suc zero) = var (suc zero)

  bodyParameters : Fin 2 → Term S 3
  bodyParameters zero = var zero
  bodyParameters (suc zero) = var (suc (suc zero))

  graph-fits : (p v a : S) → Fits graphParameters (p ∷ v ∷ a ∷ []) (p ∷ v ∷ [])
  graph-fits p v a zero = refl
  graph-fits p v a (suc zero) = refl

  body-fits : (p v a : S) → Fits bodyParameters (p ∷ v ∷ a ∷ []) (p ∷ a ∷ [])
  body-fits p v a zero = refl
  body-fits p v a (suc zero) = refl

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Densities = Forcing.RegularOpenDensity.FromZFC 𝒮 model describes using ( module AtOrder )
  private module Constructors = Forcing.CheckRelationForcing.FromZFC 𝒮 model describes using ( module AtOrder; module Checks )
  module Checks = Constructors.Checks using ( check; check-name )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Density = Densities.AtOrder P T w given using ( B; R; compatible-from-below; order; principal; principal-member; principal-positive; reading; transfer-density; z; module Completion )
    module Completion = Density.Completion using ( graphFormula; principal-only; principal-total; module Algebra )
    open Density using ( B; R; z; order; principal; principal-member; reading )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl; below-trans )
    private module Relations = Constructors.AtOrder B R z order using ( module OnRelation )

    b : S
    b = fst (Lattice.⊤ᴮ Completion.Algebra.lattice)

    hb : ⟨ b ∈ˢ B ⟩♯
    hb = snd (Lattice.⊤ᴮ Completion.Algebra.lattice)

    below-top : (p : S) → ⟨ Positive B z p ⟩♯ → ⟨ Below B R z p b ⟩♯
    below-top p positive = fst positive , snd positive , subst ⟨_⟩♯ (sym (reading p b))
      (fst positive , hb , Lattice.⊤-greatest Completion.Algebra.lattice (p , fst positive))

    coefficientFormula : Formula S 2 → Formula S 2
    coefficientFormula φ = ∃̇ (((var zero ∈̇ con P) ∧̇ ((var zero ≐ con w) ⇒̇ ⊥̇)) ∧̇
      (instantiate graphParameters Completion.graphFormula ∧̇ instantiate bodyParameters φ))

    CoefficientSource : Formula S 2 → S → S → Ω♯ (ℓ-suc ℓ)
    CoefficientSource φ v a = ∃̄[ p ∶ S ] Positive P w p ∧̃
      ((v ≈ˢ principal p) ∧̃ ((p ∷ a ∷ []) ⊨ φ))

    abstract
      coefficient-reading : (φ : Formula S 2) (v a : S)
        → ((v ∷ a ∷ []) ⊨ coefficientFormula φ) ≡ CoefficientSource φ v a
      coefficient-reading φ v a = cong (λ Q → ∃̄[ p ∶ S ] Positive P w p ∧̃ Q p)
        (funExt (λ p → cong₂ _∧̃_
          (instantiate-reading graphParameters Completion.graphFormula (p ∷ v ∷ a ∷ [])
            (p ∷ v ∷ []) (graph-fits p v a) ∙ Ω♯≡
              {A = (p ∷ v ∷ []) ⊨ Completion.graphFormula} {B = v ≈ˢ principal p}
              (λ graph → equality-realizes v (principal p) (Completion.principal-only p v graph))
              (λ equal → subst (λ c → ⟨ (p ∷ c ∷ []) ⊨ Completion.graphFormula ⟩♯)
                (sym (equality-reflects v (principal p) equal)) (Completion.principal-total p)))
          (instantiate-reading bodyParameters φ (p ∷ v ∷ a ∷ [])
            (p ∷ a ∷ []) (body-fits p v a))))

    module OnRelation (A : S) (φ : Formula S 2) where

      module Relation = Relations.OnRelation b A hb (coefficientFormula φ) using ( Coefficient; checked-membership-reading; coefficient-member; module Data; bounded-member )
      open Relation.Data public using ( name; name-valid )

      abstract
        principal-entry : (a p : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ Positive P w p ⟩♯
          → ⟨ (p ∷ a ∷ []) ⊨ φ ⟩♯ → ⟨ Entry (Checks.check b a) (principal p) name ⟩♯
        principal-entry a p ha hp body = Relation.Data.entry-in a (principal p) ha (principal-member p)
          (subst ⟨_⟩♯ (sym (coefficient-reading φ (principal p) a))
            ∣ p , hp , equality-realizes (principal p) (principal p) refl , body ∣¬¬)

        principal-membership : (a p : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ Positive P w p ⟩♯
          → ⟨ (p ∷ a ∷ []) ⊨ φ ⟩♯ → ⟨ MemForce B R z (principal p) (Checks.check b a) name ⟩♯
        principal-membership a p ha hp body = Relation.coefficient-member a (principal p) (principal-member p)
          (ha , ∣ principal p , principal-member p ,
            subst ⟨_⟩♯ (sym (coefficient-reading φ (principal p) a))
              ∣ p , hp , equality-realizes (principal p) (principal p) refl , body ∣¬¬ ,
            ConditionOrder.reflexive order (principal p) (principal-member p) ∣¬¬)

        coefficient-origin : (a u : S) → ⟨ Relation.Coefficient a u ⟩♯
          → ⟨ ∃̄[ p ∶ S ] Positive P w p ∧̃
            (((p ∷ a ∷ []) ⊨ φ) ∧̃ Entry u (principal p) R) ⟩♯
        coefficient-origin a u (ha , coefficients) = rec¬¬ target
          (λ { (v , hv , body , huv) → map¬¬ (λ { (p , hp , same , source) → p , hp , source ,
            subst (λ c → ⟨ Entry u c R ⟩♯) (equality-reflects v (principal p) same) huv })
            (subst ⟨_⟩♯ (coefficient-reading φ v a) body) }) coefficients
          where
          target : Ω♯ (ℓ-suc ℓ)
          target = ∃̄[ p ∶ S ] Positive P w p ∧̃ (((p ∷ a ∷ []) ⊨ φ) ∧̃ Entry u (principal p) R)

        incompatible-nonmember : (a p : S) → ⟨ Positive P w p ⟩♯
          → ((q : S) → ⟨ Positive P w q ⟩♯ → ⟨ (q ∷ a ∷ []) ⊨ φ ⟩♯
            → ⟨ Compatible P T w p q ⇒̃ ⊥̃ ⟩♯)
          → (u : S) → ⟨ Below B R z u (principal p) ⟩♯
          → ⟨ MemForce B R z u (Checks.check b a) name ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
        incompatible-nonmember a p hp incompatible u hu member = rec¬¬ ⊥̃
          (λ { (v , hv , coefficient) → rec¬¬ ⊥̃
            (λ { (q , hq , body , hvq) → incompatible q hq body
              (Density.compatible-from-below p q v hp hq
                (Conditions.below-trans (principal p) u v (principal-member p) hv hu)
                (fst hv , fst (snd hv) , hvq)) }) (coefficient-origin a v coefficient) })
          (subst ⟨_⟩♯ (Relation.checked-membership-reading a u (below-top u (fst hu , fst (snd hu))))
            member u (Conditions.below-refl u (fst hu) (fst (snd hu))))
