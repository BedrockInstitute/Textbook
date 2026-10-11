{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.BooleanOrderReflection {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; map♯; recΩ; module Connectives )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; _≤ᴮ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOperations
import Forcing.BooleanImplication
import Forcing.InternalBooleanFilter
import Forcing.InternalBooleanSupplier
import Forcing.InternalBooleanUltrafilter

open import Forcing.ClassicalSheaf using ( byCases♯ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model sheafS using ( extensional )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) where

    private module Algebra = Forcing.BooleanImplication 𝒮 Sets.extensional B L Cm using ( _⊓ᴮ_; ¬-∧̃; ¬ᴮ_; ∧̃-lb₁; ∧̃-lb₂; ⊥-as-≤; ⊥ᴮ )
    private module Filters = Forcing.InternalBooleanFilter.FromZFC.AtAlgebra 𝒮 model sheafS B L Cm using ( Nonzero; principal; principal-filter; principal-proper; principal-self; module OnSet )
    private module Extensions = Forcing.InternalBooleanUltrafilter.FromZFC.AtAlgebra 𝒮 model sheafS nr B L Cm using ( module OnSeed )
    module Supplier = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra 𝒮 model sheafS nr B L Cm using ( Predicate; decides; filter; proper; module AtRelation )
    open Algebra using ( ⊥ᴮ; _⊓ᴮ_; ¬ᴮ_; ∧̃-lb₁; ∧̃-lb₂; ¬-∧̃; ⊥-as-≤ )

    abstract
      contains-point : (p : Pt B) → ⟨ Filters.Nonzero p ⟩♯
        → ⟨ ∃̃[ U ∶ S ] Supplier.Predicate U ∧̃ (fst p ∈ˢ U) ⟩♯
      contains-point p nonzero = map♯
        (λ { (U , good , extends) → U , good , extends (fst p) (Filters.principal-self p) })
        (Extensions.OnSeed.extend (Filters.principal p) (Filters.principal-filter p)
          (subst ⟨_⟩♯ (sym (Filters.principal-proper p)) nonzero))

      order-from-ultrafilters : (p q : Pt B)
        → ((U : S) → ⟨ Supplier.Predicate U ⟩♯ → ⟨ fst p ∈ˢ U ⟩♯ → ⟨ fst q ∈ˢ U ⟩♯)
        → ⟨ p ≤ᴮ q ⟩♯
      order-from-ultrafilters p q transfer = byCases♯ nr (p ≤ᴮ q) (p ≤ᴮ q)
        (λ below → below)
        λ missing → recΩ (p ≤ᴮ q) reject
          (contains-point difference (λ equal → ⊥*-rec (missing (⊥-as-≤ p q equal))))
        where
        difference : Pt B
        difference = p ⊓ᴮ (¬ᴮ q)

        reject : Σ[ U ∶ S ] ⟨ Supplier.Predicate U ∧̃ (fst difference ∈ˢ U) ⟩♯
          → ⟨ p ≤ᴮ q ⟩♯
        reject (U , good , member) = ⊥*-rec
          (Supplier.proper U good (subst (λ r → ⟨ fst r ∈ˢ U ⟩♯) (¬-∧̃ q)
            (Accepted.contains-meet q (¬ᴮ q)
              (transfer U good (Accepted.contains-upward difference p member (∧̃-lb₁ p (¬ᴮ q))))
              (Accepted.contains-upward difference (¬ᴮ q) member (∧̃-lb₂ p (¬ᴮ q))))))
          where
          module Accepted = Filters.OnSet U (Supplier.filter U good) using ( contains-meet; contains-upward )
