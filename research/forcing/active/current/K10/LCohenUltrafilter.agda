{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenUltrafilter {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropStructure )
import FOL.ZFModel
open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.OrdinaryTheory 𝒮ʟ using ( OrdinaryZFC )
open import Forcing.Coding 𝒮ʟ using ( Entry )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Pt; Lattice; Complement )
open import Forcing.Generic 𝒮ʟ using ( Filter )
open import FOL.Syntax using ( Formula )
import K10.LCohenCompletion
import K10.LOrdinaryZFC
import K11.LWitness
import Forcing.OrdinaryOperations
import Forcing.BooleanOrder
import Forcing.InternalBooleanSupplier

open hPropStructure 𝒮ʟ
open FOL.ZFModel 𝒮ʟ using ( _⊆ˢ_ )

private
  model : OrdinaryZFC
  model = K10.LOrdinaryZFC.ordinaryZFC lem

B : S
B = K10.LCohenCompletion.B lem

R : S
R = K10.LCohenCompletion.R lem

lattice : Lattice B
lattice = K10.LCohenCompletion.lattice lem

complement : Complement B lattice
complement = K10.LCohenCompletion.complement lem

formula : Formula S 1
formula = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.formula 𝒮ʟ model lem B lattice complement

Predicate : S → hProp (ℓ-suc ℓ)
Predicate = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.Predicate 𝒮ʟ model lem B lattice complement

abstract
  exists : ⟨ ∃[ U ∶ S ] Predicate U ⟩
  exists = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.exists 𝒮ʟ model lem B lattice complement
    (K10.LCohenCompletion.nontrivial lem)

  selected : Σ[ U ∈ S ] ⟨ Predicate U ⟩
  selected = K11.LWitness.select lem formula [] exists

U : S
U = fst selected

U-valid : ⟨ Predicate U ⟩
U-valid = snd selected

predicate : S → hProp (ℓ-suc ℓ)
predicate p = p ∈ˢ U

abstract
  order-reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))
  order-reading p q = Forcing.BooleanOrder.WithOperations.entry-reading 𝒮ʟ
    (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
    (Forcing.OrdinaryOperations.FromZFC.hasPair 𝒮ʟ model)
    (Forcing.OrdinaryOperations.FromZFC.hasSeparation 𝒮ʟ model)
    (Forcing.OrdinaryOperations.FromZFC.hasUnion 𝒮ʟ model)
    (Forcing.OrdinaryOperations.FromZFC.hasPower 𝒮ʟ model) B p q

  filter : Filter B R (fst (Lattice.⊥ᴮ lattice)) predicate
  filter = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.AtRelation.decoded
    𝒮ʟ model lem B lattice complement R order-reading U U-valid

  proper : ⟨ (fst (Lattice.⊥ᴮ lattice) ∈ˢ U) ⇒ ⊥ {ℓ-suc ℓ} ⟩
  proper = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.proper 𝒮ʟ model lem B lattice complement U U-valid

  decides : (b : Pt B)
    → ⟨ (fst b ∈ˢ U) ⊔ (fst (Complement.¬ᴮ_ complement b) ∈ˢ U) ⟩
  decides b = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.decides 𝒮ʟ model lem B lattice complement U U-valid b
