{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinalPredicateAlignment {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; con; var; _≐_; _∧̇_; _⇒̇_; ⊥̇ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.OrdinalSyntax 𝒮
  using ( Ordinal; RelationTransitive; Comparable; ordinal-comparable )
open import Forcing.CardinalSyntax 𝒮 using ( Cardinal; SuccessorCardinal )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryInduction
import Compatibility.CardinalSyntax
import Forcing.CardinalPredicateAlignment
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
private module Old = Compatibility.CardinalSyntax 𝒮 using ( injectable; isCardinal; isOrdinal; isSuccCardinal; ¬-as-⇒⊥ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using () renaming ( equality-reflects to reflect; equality-realizes to realize )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasFoundation )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( no-self-member )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( membership-induction )
  private module Cardinal = Forcing.CardinalPredicateAlignment.FromZFC 𝒮 model describes using ( cardinal-agreement )

  no-two-cycle : (x y : S) → ⟨ x ∈ˢ y ⟩♯ → ⟨ y ∈ˢ x ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
  no-two-cycle x y xy yx = fst (Induction.membership-induction φ step x) (realize x x refl)
    where
    φ : Formula S 1
    φ = ((var zero ≐ con x) ⇒̇ ⊥̇) ∧̇ ((var zero ≐ con y) ⇒̇ ⊥̇)

    step : (t : S) → ((a : S) → ⟨ a ∈ˢ t ⟩♯ → ⟨ (a ∷ []) ⊨ φ ⟩♯) → ⟨ (t ∷ []) ⊨ φ ⟩♯
    step t ih =
      (λ same → snd (ih y (subst (λ a → ⟨ y ∈ˢ a ⟩♯) (sym (reflect t x same)) yx)) (realize y y refl)) ,
      (λ same → fst (ih x (subst (λ a → ⟨ x ∈ˢ a ⟩♯) (sym (reflect t y same)) xy)) (realize x x refl))

  no-three-cycle : (x y z : S) → ⟨ x ∈ˢ y ⟩♯ → ⟨ y ∈ˢ z ⟩♯ → ⟨ z ∈ˢ x ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
  no-three-cycle x y z xy yz zx = fst (Induction.membership-induction φ step x) (realize x x refl)
    where
    φ : Formula S 1
    φ = ((var zero ≐ con x) ⇒̇ ⊥̇) ∧̇
      (((var zero ≐ con y) ⇒̇ ⊥̇) ∧̇ ((var zero ≐ con z) ⇒̇ ⊥̇))

    step : (t : S) → ((a : S) → ⟨ a ∈ˢ t ⟩♯ → ⟨ (a ∷ []) ⊨ φ ⟩♯) → ⟨ (t ∷ []) ⊨ φ ⟩♯
    step t ih =
      (λ same → snd (snd (ih z (subst (λ a → ⟨ z ∈ˢ a ⟩♯) (sym (reflect t x same)) zx))) (realize z z refl)) ,
      (λ same → fst (ih x (subst (λ a → ⟨ x ∈ˢ a ⟩♯) (sym (reflect t y same)) xy)) (realize x x refl)) ,
      (λ same → fst (snd (ih y (subst (λ a → ⟨ y ∈ˢ a ⟩♯) (sym (reflect t z same)) yz))) (realize y y refl))

  ordinal-from-old : (A : S) → ⟨ Old.isOrdinal A ⟩♯ → ⟨ Ordinal A ⟩♯
  ordinal-from-old A old = fst old ,
    ((λ x hx → Naturals.no-self-member x) , transitive , comparable) ,
    λ D premise → Sets.hasFoundation D (snd premise)
    where
    transitive : ⟨ RelationTransitive A ⟩♯
    transitive x hx y hy z hz xy yz = rec¬¬ (x ∈ˢ z)
      (λ { (inl xz) → xz
         ; (inr other) → rec¬¬ (x ∈ˢ z)
           (λ { (inl equal) → ⊥*-rec (no-two-cycle x y xy
             (subst (λ a → ⟨ y ∈ˢ a ⟩♯) (sym (reflect x z equal)) yz))
              ; (inr zx) → ⊥*-rec (no-three-cycle x y z xy yz zx) }) other }) (snd old x hx z hz)

    comparable : ⟨ Comparable A ⟩♯
    comparable x hx y hy = rec¬¬ ((x ≈ˢ y) ∨̄ ((x ∈ˢ y) ∨̄ (y ∈ˢ x)))
      (λ { (inl xy) → ∣ inr ∣ inl xy ∣¬¬ ∣¬¬
         ; (inr other) → map¬¬ (λ { (inl equal) → inl equal ; (inr yx) → inr ∣ inr yx ∣¬¬ }) other })
      (snd old x hx y hy)

  ordinal-to-old : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ Old.isOrdinal A ⟩♯
  ordinal-to-old A ordinal = fst ordinal , λ x hx y hy →
    rec¬¬ ((x ∈ˢ y) ∨̄ ((x ≈ˢ y) ∨̄ (y ∈ˢ x)))
      (λ { (inl equal) → ∣ inr ∣ inl equal ∣¬¬ ∣¬¬
         ; (inr other) → map¬¬ (λ { (inl xy) → inl xy ; (inr yx) → inr ∣ inr yx ∣¬¬ }) other })
      (ordinal-comparable A ordinal x hx y hy)

  ordinal-agreement : (A : S) → Old.isOrdinal A ≡ Ordinal A
  ordinal-agreement A = Ω♯≡ (ordinal-from-old A) (ordinal-to-old A)

  cardinal-agreement : (A : S) → Old.isCardinal A ≡ Cardinal A
  cardinal-agreement A = cong₂ _∧̃_ (ordinal-agreement A)
    (cong (λ P → ∀̃[ β ∶ S ] (β ∈ˢ A) ⇒̃ P β)
      (funExt (λ β → Old.¬-as-⇒⊥ (Old.injectable A β)
        ∙ cong (_⇒̃ ⊥̃) (Cardinal.cardinal-agreement A β))))

  successor-cardinal-agreement : (D A : S) → Old.isSuccCardinal D A ≡ SuccessorCardinal D A
  successor-cardinal-agreement D A = cong
    (λ P → P D ∧̃ ((A ∈ˢ D) ∧̃
      (∀̃[ B ∶ S ] (P B ∧̃ (A ∈ˢ B)) ⇒̃ ((D ≈ˢ B) ∨̄ (D ∈ˢ B)))))
    (funExt cardinal-agreement)
