{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.StrongTheory {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; module Connectives )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( isZFCModel; ℩; ℩-spec )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.Extraction 𝒮 using ( rec≡ )
import Forcing.EntryInduction
import Forcing.Foundation
import Forcing.Infinity
import Forcing.Choice
import Forcing.OrdinaryTheory
open import Base.SheafAccessibility using ( module Sheafified )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )
private module Induction = Forcing.EntryInduction 𝒮 using ( MembershipInduction )
private module Foundation = Forcing.Foundation 𝒮 using ( module WithInduction )
private module Infinity = Forcing.Infinity 𝒮 using ( module WithChain )
private module Choice = Forcing.Choice 𝒮 using ( HasChoice; Transversal )
private module Theory = Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; ModelsZFC; OrdinaryZFC; module FromOperations )

module FromModel
  (strong : isZFCModel)
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (nr : NullResizing ℓ) (collection : HasCollection) where

  private module Strong = isZFCModel strong using ( _∩_; extensional; hasChoice; hasEmpty; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion; numeral; numeral-suc; numeral-zero; foundation; ω; ∩-spec )

  membership-induction : Induction.MembershipInduction
  membership-induction φ = Sheafified.induction (TruthView._∈ᵗ_ 𝒮 (sheafTruth _)) ℓ Strong.foundation
    (λ t → fst ((t ∷ []) ⊨ φ)) (λ t → snd ((t ∷ []) ⊨ φ))

  private module Minimal = Foundation.WithInduction membership-induction nr using ( hasFoundation )
  private module Chain = Infinity.WithChain reflect realize Strong.numeral Strong.numeral-zero Strong.numeral-suc Strong.ω (℩-spec Strong.hasInfinity) using ( hasInfinity )
  private module Operations = Theory.FromOperations reflect realize Strong.extensional Strong.hasEmpty Strong.hasPair Strong.hasUnion Strong.hasPower Strong.hasSeparation collection Chain.hasInfinity Minimal.hasFoundation using ( modelsZF; modelsZFC; ordinaryZFC )

  hasChoice : Choice.HasChoice
  hasChoice A nonempty disjoint = map♯ convert (Strong.hasChoice A nonempty overlap-equal)
    where
    overlap-equal : (a b : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ b ∈ˢ A ⟩♯
      → ∥ Σ[ x ∶ S ] (⟨ x ∈ˢ a ⟩♯ × ⟨ x ∈ˢ b ⟩♯) ∥♯[ ℓ ] → a ≡ b
    overlap-equal a b ha hb = rec≡ reflect realize
      (λ { (x , hx , hy) → reflect a b (disjoint a ha b hb x hx hy) })

    convert : Σ[ C ∶ S ] ((a : S) → ⟨ a ∈ˢ A ⟩♯
        → isContr (Σ[ x ∶ S ] ⟨ x ∈ˢ Strong._∩_ C a ⟩♯))
      → Σ[ C ∶ S ] ⟨ Choice.Transversal A C ⟩♯
    convert (C , fibers) = C , cell
      where
      cell : (a : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ ∃̃[ x ∶ S ] ((x ∈ˢ C) ∧̃ (x ∈ˢ a))
        ∧̃ (∀̃[ y ∶ S ] ((y ∈ˢ C) ∧̃ (y ∈ˢ a)) ⇒̃ (y ≈ˢ x)) ⟩♯
      cell a ha = ∣ fst (fst fiber) ,
        subst ⟨_⟩♯ (Strong.∩-spec C a (fst (fst fiber))) (snd (fst fiber)) ,
        (λ y hy → realize y (fst (fst fiber))
          (sym (cong fst (snd fiber
            (y , subst ⟨_⟩♯ (sym (Strong.∩-spec C a y)) hy))))) ∣♯
        where fiber = fibers a ha

  modelsZF : Theory.ModelsZF
  modelsZF = Operations.modelsZF

  modelsZFC : Theory.ModelsZFC
  modelsZFC = Operations.modelsZFC hasChoice

  ordinaryZFC : Theory.OrdinaryZFC
  ordinaryZFC = Operations.ordinaryZFC (℩ Strong.hasEmpty) hasChoice
