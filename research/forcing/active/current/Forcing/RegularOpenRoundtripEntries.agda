{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenRoundtripEntries {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.RegularOpenNames

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Constructions = Forcing.RegularOpenNames.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Names = Constructions.AtOrder P T w given
    open Names using ( B; R; z; to-boolean; from-boolean; forward-entry; backward-entry )
    open Names.Density using ( principal )

    roundtrip : S → S
    roundtrip x = to-boolean (from-boolean x)

    RoundtripEntry : S → S → S → hProp ℓ
    RoundtripEntry x s u = ∃[ a ∶ S ] ∃[ b ∶ S ] ∃[ p ∶ S ] Entry a b x
      ⊓ ((s ≈ˢ roundtrip a) ⊓ ((b ∈ˢ B) ⊓ (Positive P w p ⊓ ((p ∈ˢ b) ⊓ (u ≈ˢ principal p)))))

    abstract
      entry-out : (x s u : S) → ⟨ Entry s u (roundtrip x) ⟩ → ⟨ RoundtripEntry x s u ⟩
      entry-out x s u entry = rec₁ ⟨ RoundtripEntry x s u ⟩isProp
        (λ { (m , coefficients) → rec₁ ⟨ RoundtripEntry x s u ⟩isProp
          (λ { (p , hmp , sameS , hp , sameU) → map₁ (λ { (a , originalCoefficients) → a ,
            map₁ (λ { (b , hab , sameM , hb , positive , member) → b , ∣ p , hab ,
              equality-realizes s (roundtrip a)
                (equality-reflects s (to-boolean m) sameS
                  ∙ cong to-boolean (equality-reflects m (from-boolean a) sameM)) ,
              hb , positive , member , sameU ∣₁ }) originalCoefficients })
            (subst ⟨_⟩ (backward-entry x m p) hmp) }) coefficients })
        (subst ⟨_⟩ (forward-entry (from-boolean x) s u) entry)

      entry-in : (x a b p : S) → ⟨ Entry a b x ⟩ → ⟨ b ∈ˢ B ⟩
        → ⟨ Positive P w p ⟩ → ⟨ p ∈ˢ b ⟩
        → ⟨ Entry (roundtrip a) (principal p) (roundtrip x) ⟩
      entry-in x a b p entry hb hp member = subst ⟨_⟩
        (sym (forward-entry (from-boolean x) (roundtrip a) (principal p)))
        ∣ from-boolean a , ∣ p ,
          subst ⟨_⟩ (sym (backward-entry x (from-boolean a) p))
            ∣ a , ∣ b , entry , equality-realizes (from-boolean a) (from-boolean a) refl , hb , hp , member ∣₁ ∣₁ ,
          equality-realizes (roundtrip a) (roundtrip a) refl , fst hp ,
          equality-realizes (principal p) (principal p) refl ∣₁ ∣₁
