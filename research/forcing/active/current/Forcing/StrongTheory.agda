{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.StrongTheory {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( isZFCModel; ℩; ℩-spec )
open import Forcing.Collection 𝒮 using ( HasCollection )
import Forcing.EntryInduction
import Forcing.Foundation
import Forcing.Infinity
import Forcing.Choice
import Forcing.OrdinaryTheory
open import Cubical.Induction.WellFounded using ( module WFI )

open hPropView 𝒮
private module Induction = Forcing.EntryInduction 𝒮 using ( MembershipInduction )
private module Foundation = Forcing.Foundation 𝒮 using ( module WithInduction )
private module Infinity = Forcing.Infinity 𝒮 using ( module WithChain )
private module Choice = Forcing.Choice 𝒮 using ( HasChoice; Transversal )
private module Theory = Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; ModelsZFC; OrdinaryZFC; module FromOperations )

module FromModel
  (strong : isZFCModel)
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (lem : LEM ℓ) (collection : HasCollection) where

  private module Strong = isZFCModel strong using ( _∩_; extensional; hasChoice; hasEmpty; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion; numeral; numeral-suc; numeral-zero; regularity; ω; ∩-spec )

  membership-induction : Induction.MembershipInduction
  membership-induction φ step = WFI.induction Strong.regularity step

  private module Minimal = Foundation.WithInduction membership-induction lem using ( hasFoundation )
  private module Chain = Infinity.WithChain reflect realize Strong.numeral Strong.numeral-zero Strong.numeral-suc Strong.ω (℩-spec Strong.hasInfinity) using ( hasInfinity )
  private module Operations = Theory.FromOperations reflect realize Strong.extensional Strong.hasEmpty Strong.hasPair Strong.hasUnion Strong.hasPower Strong.hasSeparation collection Chain.hasInfinity Minimal.hasFoundation using ( modelsZF; modelsZFC; ordinaryZFC )

  hasChoice : Choice.HasChoice
  hasChoice A nonempty disjoint = map₁ convert (Strong.hasChoice A nonempty overlap-equal)
    where
    overlap-equal : (a b : S) → ⟨ a ∈ˢ A ⟩ → ⟨ b ∈ˢ A ⟩
      → ∥ Σ[ x ∶ S ] (⟨ x ∈ˢ a ⟩ × ⟨ x ∈ˢ b ⟩) ∥₁ → a ≡ b
    overlap-equal a b ha hb = rec₁ (isSetS a b)
      (λ { (x , hx , hy) → reflect a b (disjoint a ha b hb x hx hy) })

    convert : Σ[ C ∶ S ] ((a : S) → ⟨ a ∈ˢ A ⟩
        → isContr (Σ[ x ∶ S ] ⟨ x ∈ˢ Strong._∩_ C a ⟩))
      → Σ[ C ∶ S ] ⟨ Choice.Transversal A C ⟩
    convert (C , fibers) = C , cell
      where
      cell : (a : S) → ⟨ a ∈ˢ A ⟩ → ⟨ ∃[ x ∶ S ] ((x ∈ˢ C) ⊓ (x ∈ˢ a))
        ⊓ (∀[ y ∶ S ] ((y ∈ˢ C) ⊓ (y ∈ˢ a)) ⇒ (y ≈ˢ x)) ⟩
      cell a ha = ∣ fst (fst fiber) ,
        subst ⟨_⟩ (Strong.∩-spec C a (fst (fst fiber))) (snd (fst fiber)) ,
        (λ y hy → realize y (fst (fst fiber))
          (sym (cong fst (snd fiber
            (y , subst ⟨_⟩ (sym (Strong.∩-spec C a y)) hy))))) ∣₁
        where fiber = fibers a ha

  modelsZF : Theory.ModelsZF
  modelsZF = Operations.modelsZF

  modelsZFC : Theory.ModelsZFC
  modelsZFC = Operations.modelsZFC hasChoice

  ordinaryZFC : Theory.OrdinaryZFC
  ordinaryZFC = Operations.ordinaryZFC (℩ Strong.hasEmpty) hasChoice
