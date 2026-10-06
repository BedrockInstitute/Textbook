{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.InternalBooleanSupplier {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Generic 𝒮 using ( Filter )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; isSetPt; Lattice; Complement )
import Forcing.InternalBooleanFilter
import Forcing.InternalBooleanDecision
import Forcing.InternalBooleanUltrafilter

open hPropView 𝒮
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) where

    formula : Formula S 1
    formula = Forcing.InternalBooleanDecision.FromZFC.AtAlgebra.ultrafilterFormula 𝒮 model B L Cm

    Predicate : S → hProp ℓ
    Predicate U = (U ∷ []) ⊨ formula

    IsFilter : S → hProp ℓ
    IsFilter = Forcing.InternalBooleanFilter.FromZFC.AtAlgebra.IsFilter 𝒮 model B L Cm

    Proper : S → hProp ℓ
    Proper U = (fst (Lattice.⊥ᴮ L) ∈ˢ U) ⇒ ⊥ {ℓ}

    Nontrivial : hProp ℓ
    Nontrivial = ((Lattice.⊤ᴮ L ≡ Lattice.⊥ᴮ L) ,
      isSetPt B (Lattice.⊤ᴮ L) (Lattice.⊥ᴮ L)) ⇒ ⊥ {ℓ}

    abstract
      exists : ⟨ Nontrivial ⟩ → ⟨ ∃[ U ∶ S ] Predicate U ⟩
      exists nontrivial = map₁ (λ { (U , good , extension) → U , good })
        (Forcing.InternalBooleanUltrafilter.FromZFC.AtAlgebra.OnSeed.extend
          𝒮 model lem B L Cm seed seed-filter seed-proper)
        where
        seed : S
        seed = Forcing.InternalBooleanFilter.FromZFC.AtAlgebra.principal 𝒮 model B L Cm (Lattice.⊤ᴮ L)

        seed-filter : ⟨ IsFilter seed ⟩
        seed-filter = Forcing.InternalBooleanFilter.FromZFC.AtAlgebra.principal-filter 𝒮 model B L Cm (Lattice.⊤ᴮ L)

        seed-proper : ⟨ Proper seed ⟩
        seed-proper = subst ⟨_⟩
          (sym (Forcing.InternalBooleanFilter.FromZFC.AtAlgebra.principal-proper
            𝒮 model B L Cm (Lattice.⊤ᴮ L))) nontrivial

      filter : (U : S) → ⟨ Predicate U ⟩ → ⟨ IsFilter U ⟩
      filter U good = fst good

      proper : (U : S) → ⟨ Predicate U ⟩ → ⟨ Proper U ⟩
      proper U good = fst (snd good)

      decides : (U : S) → ⟨ Predicate U ⟩ → (b : Pt B)
        → ⟨ (fst b ∈ˢ U) ⊔ (fst (Complement.¬ᴮ_ Cm b) ∈ˢ U) ⟩
      decides U good b = Forcing.InternalBooleanDecision.FromZFC.AtAlgebra.ultrafilter-decides 𝒮 model B L Cm U good b

    module AtRelation (R : S)
      (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

      abstract
        decoded : (U : S) → ⟨ Predicate U ⟩
          → Filter B R (fst (Lattice.⊥ᴮ L)) (λ p → p ∈ˢ U)
        decoded U good = Forcing.InternalBooleanFilter.FromZFC.AtAlgebra.AtRelation.OnFilter.decoded
          𝒮 model B L Cm R reading U (filter U good) (proper U good)
