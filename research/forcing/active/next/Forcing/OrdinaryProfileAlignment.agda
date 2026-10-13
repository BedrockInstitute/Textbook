{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinaryProfileAlignment {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( Transversal )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Compatibility.OrdinaryTheory
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
private module Old = Compatibility.OrdinaryTheory 𝒮 using ( ChoiceSet; Infinity; OrdinaryZF; OrdinaryZFC; Separation; spec-to-iff )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( axioms ) renaming ( equality-reflects to reflect; equality-realizes to realize )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasChoice; hasCollection; hasInfinity; hasSeparation )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( membership-induction )

  infinity : Old.Infinity
  infinity = map¬¬ (λ { (I , empty , next) → I , empty , λ x hx → map¬¬
    (λ { (s , hs , law) → s , hs , snd (law x) ∣ inr (realize x x refl) ∣¬¬ }) (next x hx) })
    Sets.hasInfinity

  separation : Old.Separation
  separation a φ = ∣ ℩ supplier , Old.spec-to-iff (℩ supplier)
    (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)) (℩-spec supplier) ∣¬¬
    where supplier = Sets.hasSeparation a φ

  private
    choice-reading : (A C : S) → ⟨ Transversal A C ⟩♯ → (x : S) → ⟨ x ∈ˢ A ⟩♯
      → ⟨ (∃̄[ z ∶ S ] (z ∈ˢ C) ∧̃ (z ∈ˢ x))
        ∧̃ (∀̃[ z ∶ S ] ∀̃[ t ∶ S ] (((z ∈ˢ C) ∧̃ (z ∈ˢ x)) ∧̃ ((t ∈ˢ C) ∧̃ (t ∈ˢ x))) ⇒̃ (z ≈ˢ t)) ⟩♯
    choice-reading A C transversal x hx =
      map¬¬ (λ { (z , member , unique) → z , member }) (transversal x hx) ,
      λ z t (first , second) → rec¬¬ (z ≈ˢ t)
        (λ { (w , member , unique) → realize z t
          (reflect z w (unique z first) ∙ sym (reflect t w (unique t second))) }) (transversal x hx)

  choice : Old.ChoiceSet
  choice A inhabited disjoint = map¬¬ (λ { (C , transversal) → C , choice-reading A C transversal })
    (Sets.hasChoice A inhabited (λ x hx y hy z first second →
      realize x y (disjoint x y hx hy ∣ z , first , second ∣¬¬)))

  ordinaryZF : Old.OrdinaryZF
  ordinaryZF = record
    { extensional = axioms (Forcing.AxiomSyntax.zf Forcing.AxiomSyntax.extensionality)
    ; hasPair = axioms (Forcing.AxiomSyntax.zf Forcing.AxiomSyntax.pairing)
    ; hasUnion = axioms (Forcing.AxiomSyntax.zf Forcing.AxiomSyntax.union)
    ; hasPower = axioms (Forcing.AxiomSyntax.zf Forcing.AxiomSyntax.power)
    ; hasInfinity = infinity
    ; hasSeparation = separation
    ; hasReplacement = Sets.hasCollection
    ; foundation = Induction.membership-induction
    }

  ordinaryZFC : Old.OrdinaryZFC
  ordinaryZFC = record { zf = ordinaryZF ; hasChoice = choice }
