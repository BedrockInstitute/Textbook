{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenNames {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _⇒̇_; ⊥̇ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.NameMapSyntax 𝒮 using ( Mapped )
import Forcing.OrdinaryOperations
import Forcing.BinaryRelations
import Forcing.RegularOpenDensity
import Forcing.NameMapConstruction
import Forcing.NameMapProperties

open hPropView 𝒮
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasPair; hasPower; hasSeparation; hasUnion )
  private module Relations = Forcing.BinaryRelations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module FromFormula )
  private module Densities = Forcing.RegularOpenDensity.FromZFC 𝒮 model lem using ( module AtOrder )
  module Maps = Forcing.NameMapConstruction.FromZFC 𝒮 model lem using ( transform; transform-name; transform-reading; unique )
  private module Properties = Forcing.NameMapProperties.FromZFC 𝒮 model lem using ( entry-reading )

  abstract
    mapped-as-equality : (K x s : S) → Mapped K x s ≡ (s ≈ˢ Maps.transform K x)
    mapped-as-equality K x s = ⇔toPath
      (λ mapped → equality-realizes s (Maps.transform K x)
        (Maps.unique K x s (Maps.transform K x) mapped (Maps.transform-reading K x)))
      (λ equal → subst (λ v → ⟨ Mapped K x v ⟩)
        (sym (equality-reflects s (Maps.transform K x) equal)) (Maps.transform-reading K x))

    transformed-entry : (K x s c : S) → Entry s c (Maps.transform K x)
      ≡ (∃[ a ∶ S ] ∃[ b ∶ S ] Entry a b x ⊓ ((s ≈ˢ Maps.transform K a) ⊓ Entry b c K))
    transformed-entry K x s c = Properties.entry-reading K x (Maps.transform K x) s c (Maps.transform-reading K x)
      ∙ cong (λ Q → ∃[ a ∶ S ] ∃[ b ∶ S ] Entry a b x ⊓ (Q a ⊓ Entry b c K))
        (funExt (λ a → mapped-as-equality K a s))

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Density = Densities.AtOrder P T w given
    module Completion = Density.Completion
    open Density public using ( B; R; z; order; principal )
    private module Forward = Relations.FromFormula P B Completion.graphFormula using ( entry-reading; relation )

    private
      backwardFormula : Formula S 2
      backwardFormula = (var (suc zero) ∈̇ var zero)
        ∧̇ ((var (suc zero) ∈̇ con P) ∧̇ ((var (suc zero) ≐ con w) ⇒̇ ⊥̇))

    private module Backward = Relations.FromFormula B P backwardFormula using ( entry-reading; relation )

    forward-graph backward-graph : S
    forward-graph = Forward.relation
    backward-graph = Backward.relation

    abstract
      forward-tag-reading : (p u : S)
        → Entry p u forward-graph ≡ ((p ∈ˢ P) ⊓ (u ≈ˢ principal p))
      forward-tag-reading p u = Forward.entry-reading p u ∙ ⇔toPath
        (λ { (hp , hu , graph) → hp , equality-realizes u (principal p) (Completion.principal-only p u graph) })
        (λ { (hp , equal) → hp ,
          subst (λ v → ⟨ v ∈ˢ B ⟩) (sym (equality-reflects u (principal p) equal)) (Density.principal-member p) ,
          subst (λ v → ⟨ (p ∷ v ∷ []) ⊨ Completion.graphFormula ⟩)
            (sym (equality-reflects u (principal p) equal)) (Completion.principal-total p) })

    to-boolean from-boolean : S → S
    to-boolean = Maps.transform forward-graph
    from-boolean = Maps.transform backward-graph

    to-boolean-reading : (x : S) → ⟨ Mapped forward-graph x (to-boolean x) ⟩
    to-boolean-reading = Maps.transform-reading forward-graph

    from-boolean-reading : (x : S) → ⟨ Mapped backward-graph x (from-boolean x) ⟩
    from-boolean-reading = Maps.transform-reading backward-graph

    to-boolean-valid : (x : S) → ⟨ Name B (to-boolean x) ⟩
    to-boolean-valid x = Maps.transform-name forward-graph B x
      (λ p u entry → fst (snd (subst ⟨_⟩ (Forward.entry-reading p u) entry)))

    from-boolean-valid : (x : S) → ⟨ Name P (from-boolean x) ⟩
    from-boolean-valid x = Maps.transform-name backward-graph P x
      (λ u p entry → fst (snd (subst ⟨_⟩ (Backward.entry-reading u p) entry)))

    abstract
      backward-tag-reading : (u p : S)
        → Entry u p backward-graph ≡ ((u ∈ˢ B) ⊓ (Positive P w p ⊓ (p ∈ˢ u)))
      backward-tag-reading u p = Backward.entry-reading u p ∙ ⇔toPath
        (λ { (hu , hp , member , positive) → hu , positive , member })
        (λ { (hu , positive , member) → hu , fst positive , member , positive })

      forward-entry : (x s c : S) → Entry s c (to-boolean x)
        ≡ (∃[ a ∶ S ] ∃[ p ∶ S ] Entry a p x ⊓ ((s ≈ˢ to-boolean a) ⊓ ((p ∈ˢ P) ⊓ (c ≈ˢ principal p))))
      forward-entry x s c = transformed-entry forward-graph x s c
        ∙ cong (λ Q → ∃[ a ∶ S ] ∃[ p ∶ S ] Entry a p x ⊓ ((s ≈ˢ to-boolean a) ⊓ Q p))
          (funExt (λ p → forward-tag-reading p c))

      backward-entry : (x s p : S) → Entry s p (from-boolean x)
        ≡ (∃[ a ∶ S ] ∃[ u ∶ S ] Entry a u x ⊓ ((s ≈ˢ from-boolean a) ⊓ ((u ∈ˢ B) ⊓ (Positive P w p ⊓ (p ∈ˢ u)))))
      backward-entry x s p = transformed-entry backward-graph x s p
        ∙ cong (λ Q → ∃[ a ∶ S ] ∃[ u ∶ S ] Entry a u x ⊓ ((s ≈ˢ from-boolean a) ⊓ Q u))
          (funExt (λ u → backward-tag-reading u p))
