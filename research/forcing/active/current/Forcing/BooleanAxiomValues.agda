{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.BooleanAxiomValues {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Coding 𝒮 using ( Entry )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
open import Forcing.AxiomSyntax
  using ( PureFormula; ZFAxiom; ZFCAxiom; zfSentence; zfcSentence; choiceSentence; foundationSentence; extensionalitySentence; emptySentence; pairingSentence; unionSentence; powerSentence; infinitySentence; separationCore; collectionCore; replacementCore; close )
import Forcing.FormulaBoolean
import Forcing.BooleanFoundation
import Forcing.BooleanExtensionality
import Forcing.BooleanEmpty
import Forcing.BooleanPairing
import Forcing.BooleanUnion
import Forcing.BooleanPower
import Forcing.BooleanInfinity
import Forcing.BooleanSeparation
import Forcing.BooleanCollection
import Forcing.BooleanReplacement
import Forcing.BooleanChoice
import Forcing.AxiomSyntax
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

open hPropView 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    opaque
      value : ∀ {n} → PureFormula n → Vec S n → Pt B
      value = Forcing.FormulaBoolean.FromZFC.AtAlgebra.WithConstants.value
        𝒮 model lem B L Cm Kc R reading ⊥₀ ⊥₀-rec ⊥₀-elim

    opaque
      unfolding value

      foundation-top : value foundationSentence [] ≡ Lattice.⊤ᴮ L
      foundation-top = Forcing.BooleanFoundation.FromZFC.AtAlgebra.foundation-top
        𝒮 model lem B L Cm Kc R reading

      extensionality-top : value extensionalitySentence [] ≡ Lattice.⊤ᴮ L
      extensionality-top = Forcing.BooleanExtensionality.FromZFC.AtAlgebra.extensionality-top
        𝒮 model lem B L Cm Kc R reading

      empty-top : value emptySentence [] ≡ Lattice.⊤ᴮ L
      empty-top = Forcing.BooleanEmpty.FromZFC.AtAlgebra.empty-top
        𝒮 model lem B L Cm Kc R reading

      pairing-top : value pairingSentence [] ≡ Lattice.⊤ᴮ L
      pairing-top = Forcing.BooleanPairing.FromZFC.AtAlgebra.pairing-top
        𝒮 model lem B L Cm Kc R reading

      union-top : value unionSentence [] ≡ Lattice.⊤ᴮ L
      union-top = Forcing.BooleanUnion.FromZFC.AtAlgebra.union-top
        𝒮 model lem B L Cm Kc R reading

      separation-top : ∀ {n} (φ : PureFormula (suc n))
        → value (close (separationCore φ)) [] ≡ Lattice.⊤ᴮ L
      separation-top φ = Forcing.BooleanSeparation.FromZFC.AtAlgebra.separation-top
        𝒮 model lem B L Cm Kc R reading φ

      power-top : value powerSentence [] ≡ Lattice.⊤ᴮ L
      power-top = Forcing.BooleanPower.FromZFC.AtAlgebra.power-top
        𝒮 model lem B L Cm Kc R reading

      infinity-top : value infinitySentence [] ≡ Lattice.⊤ᴮ L
      infinity-top = Forcing.BooleanInfinity.FromZFC.AtAlgebra.infinity-top
        𝒮 model lem B L Cm Kc R reading

      collection-top : ∀ {n} (φ : PureFormula (2 + n))
        → value (close (collectionCore φ)) [] ≡ Lattice.⊤ᴮ L
      collection-top φ = Forcing.BooleanCollection.FromZFC.AtAlgebra.collection-top
        𝒮 model lem B L Cm Kc R reading φ

      replacement-top : ∀ {n} (φ : PureFormula (2 + n))
        → value (close (replacementCore φ)) [] ≡ Lattice.⊤ᴮ L
      replacement-top φ = Forcing.BooleanReplacement.FromZFC.AtAlgebra.replacement-top
        𝒮 model lem B L Cm Kc R reading φ

      choice-top : value choiceSentence [] ≡ Lattice.⊤ᴮ L
      choice-top = Forcing.BooleanChoice.FromZFC.AtAlgebra.choice-top
        𝒮 model lem B L Cm Kc R reading

    private module Syntax = Forcing.AxiomSyntax using ( choice; collection; empty; extensionality; foundation; infinity; pairing; power; replacement; separation; union; zf )

    abstract
      zf-top : (axiom : ZFAxiom) → value (zfSentence axiom) [] ≡ Lattice.⊤ᴮ L
      zf-top Syntax.extensionality = extensionality-top
      zf-top Syntax.empty = empty-top
      zf-top Syntax.pairing = pairing-top
      zf-top Syntax.union = union-top
      zf-top Syntax.power = power-top
      zf-top Syntax.infinity = infinity-top
      zf-top Syntax.foundation = foundation-top
      zf-top (Syntax.separation n φ) = separation-top φ
      zf-top (Syntax.collection n φ) = collection-top φ
      zf-top (Syntax.replacement n φ) = replacement-top φ

      zfc-top : (axiom : ZFCAxiom) → value (zfcSentence axiom) [] ≡ Lattice.⊤ᴮ L
      zfc-top (Syntax.zf axiom) = zf-top axiom
      zfc-top Syntax.choice = choice-top
