{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenTruth {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import Forcing.Generic 𝒮 using ( Filter; Truth )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.RegularOpenFilterComparison
import Forcing.RegularOpenFormulas

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module FormulaSupplier = Forcing.RegularOpenFormulas.FromZFC 𝒮 model lem using ( module AtOrder )
  private module FilterSupplier = Forcing.RegularOpenFilterComparison.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Formulas = FormulaSupplier.AtOrder P T w given using ( Named; image; image-named; module Logic; module Names; module WithConstants )
    private module Filters = FilterSupplier.AtOrder P T w given using ( module AtFilter; module Generics )
    module Generics = Filters.Generics using ( forward; to-generic )
    module Names = Formulas.Names
    module Logic = Formulas.Logic
    open Names using ( B; R; z )
    open Names.Density using ( principal; principal-member )

    module AtFilter (U : S → hProp ℓ) (filter : Filter P T w U) where

      open Filters.AtFilter U filter public using ( truth )

      module WithConstants {κ} (K : Type κ) (ι : K → S)
        (constants : (c : K) → ⟨ Name P (ι c) ⟩) where

        module Compiled = Formulas.WithConstants K ι constants using ( agreement; forcing-lower; module New; module Old )

        agreement : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Formulas.Named P γ
          → Truth U (Compiled.Old.Forces φ γ)
            ≡ Truth (Generics.forward U) (Compiled.New.Forces φ (Formulas.image γ))
        agreement φ γ named = truth (Compiled.Old.Forces φ γ) (Compiled.New.Forces φ (Formulas.image γ))
          (Compiled.forcing-lower φ (Formulas.image γ) (Formulas.image-named γ)) (Compiled.agreement φ γ named)
