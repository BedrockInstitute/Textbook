{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.InternalBooleanSupplier {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( null⇒; null⊥; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Generic 𝒮 using ( Filter )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; isSetPt; Lattice; Complement )
import Forcing.InternalBooleanFilter
import Forcing.InternalBooleanDecision
import Forcing.InternalBooleanUltrafilter
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) where

    formula : Formula S 1
    formula = Forcing.InternalBooleanDecision.FromZFC.AtAlgebra.ultrafilterFormula 𝒮 model describes B L Cm

    Predicate : S → Ω♯ (ℓ-suc ℓ)
    Predicate U = (U ∷ []) ⊨ formula

    IsFilter : S → Ω♯ (ℓ-suc ℓ)
    IsFilter = Forcing.InternalBooleanFilter.FromZFC.AtAlgebra.IsFilter 𝒮 model describes B L Cm

    Proper : S → Ω♯ (ℓ-suc ℓ)
    Proper U = (fst (Lattice.⊥ᴮ L) ∈ˢ U) ⇒̃ ⊥̃

    Nontrivial : Ω♯ (ℓ-suc ℓ)
    Nontrivial = (Trivial ⇒ ⊥ {ℓ-suc ℓ}) , null⇒ (ℓ-suc ℓ) Trivial ⊥ (null⊥ (ℓ-suc ℓ))
      where
      Trivial : hProp (ℓ-suc ℓ)
      Trivial = (Lattice.⊤ᴮ L ≡ Lattice.⊥ᴮ L) , isSetPt B (Lattice.⊤ᴮ L) (Lattice.⊥ᴮ L)

    abstract
      exists : ⟨ Nontrivial ⟩♯ → ⟨ ∃̄[ U ∶ S ] Predicate U ⟩♯
      exists nontrivial = map¬¬ (λ { (U , good , extension) → U , good })
        (Forcing.InternalBooleanUltrafilter.FromZFC.AtAlgebra.OnSeed.extend
          𝒮 model describes B L Cm seed seed-filter seed-proper)
        where
        seed : S
        seed = Forcing.InternalBooleanFilter.FromZFC.AtAlgebra.principal 𝒮 model describes B L Cm (Lattice.⊤ᴮ L)

        seed-filter : ⟨ IsFilter seed ⟩♯
        seed-filter = Forcing.InternalBooleanFilter.FromZFC.AtAlgebra.principal-filter 𝒮 model describes B L Cm (Lattice.⊤ᴮ L)

        seed-proper : ⟨ Proper seed ⟩♯
        seed-proper = subst ⟨_⟩♯
          (sym (Forcing.InternalBooleanFilter.FromZFC.AtAlgebra.principal-proper
            𝒮 model describes B L Cm (Lattice.⊤ᴮ L))) nontrivial

      filter : (U : S) → ⟨ Predicate U ⟩♯ → ⟨ IsFilter U ⟩♯
      filter U good = fst good

      proper : (U : S) → ⟨ Predicate U ⟩♯ → ⟨ Proper U ⟩♯
      proper U good = fst (snd good)

      decides : (U : S) → ⟨ Predicate U ⟩♯ → (b : Pt B)
        → ⟨ (fst b ∈ˢ U) ∨̄ (fst (Complement.¬ᴮ_ Cm b) ∈ˢ U) ⟩♯
      decides U good b = Forcing.InternalBooleanDecision.FromZFC.AtAlgebra.ultrafilter-decides 𝒮 model describes B L Cm U good b

    module AtRelation (R : S)
      (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

      abstract
        decoded : (U : S) → ⟨ Predicate U ⟩♯
          → Filter B R (fst (Lattice.⊥ᴮ L)) (λ p → p ∈ˢ U)
        decoded U good = Forcing.InternalBooleanFilter.FromZFC.AtAlgebra.AtRelation.OnFilter.decoded
          𝒮 model describes B L Cm R reading U (filter U good) (proper U good)
