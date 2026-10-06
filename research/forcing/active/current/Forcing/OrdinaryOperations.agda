{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.OrdinaryOperations {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; setOf-unique; _⊆ˢ_ )
open import Forcing.AxiomSyntax using ( separationCore; collectionCore; replacementCore )
open import Forcing.OrdinaryTheory 𝒮
  using ( ModelsZF; ModelsZFC; OrdinaryZFC; close-out; separation-reading; collection-reading; replacement-reading )
import Forcing.ParameterSyntax
open Forcing.ParameterSyntax.Semantics 𝒮 using ( parameterize; parameters )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.Infinity 𝒮 using ( HasInfinity )
open import Forcing.Foundation 𝒮 using ( HasFoundation )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Cubical.Foundations.Prelude using ( isPropIsContr )
import Forcing.AxiomSyntax
import Forcing.Collection

open hPropView 𝒮
private module Syntax = Forcing.AxiomSyntax using ( choice; collection; empty; extensionality; foundation; infinity; pairing; power; replacement; separation; union; zf )
private module Literal = At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (models : ModelsZF) where

  abstract

    extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b
    extensional {a} {b} agree = reflect a b (models Syntax.extensionality a b
      (λ x → subst ⟨_⟩ (agree x) , subst ⟨_⟩ (sym (agree x))))

    private
      uniquely : (Q : S → hProp ℓ) → ∥ SetOf Q ∥₁ → isContr (SetOf Q)
      uniquely Q = rec₁ isPropIsContr (setOf-unique extensional Q)

    hasEmpty : isContr (SetOf (λ _ → ⊥ {ℓ}))
    hasEmpty = uniquely (λ _ → ⊥ {ℓ}) (map₁
      (λ { (b , empty) → b , λ x → ⇔toPath (empty x) ⊥*-rec }) (models Syntax.empty))

    hasPair : (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) ⊔ (x ≈ˢ b)))
    hasPair a b = uniquely _ (map₁
      (λ { (c , specification) → c , λ x → ⇔toPath (fst (specification x)) (snd (specification x)) })
      (models Syntax.pairing a b))

    hasUnion : (a : S) → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y)))
    hasUnion a = uniquely _ (map₁
      (λ { (b , specification) → b , λ x → ⇔toPath (fst (specification x)) (snd (specification x)) })
      (models Syntax.union a))

    hasPower : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))
    hasPower a = uniquely _ (map₁
      (λ { (b , specification) → b , λ x → ⇔toPath (fst (specification x)) (snd (specification x)) })
      (models Syntax.power a))

    separateWithConstants : ∀ {κ} {K : Type κ} (ι : K → S) (a : S) (φ : Formula K 1)
      → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ At._⊨_ K ι (x ∷ []) φ))
    separateWithConstants ι a φ with parameterize ι φ
    ... | parameters m δ ψ reading = uniquely _ (map₁
      (λ { (b , specification) → b , λ x → ⇔toPath
        (λ hx → let body = fst (specification x) hx
                in fst body , subst ⟨_⟩ (reading (x ∷ [])) (snd body))
        (λ { (hx , body) → snd (specification x)
          (hx , subst ⟨_⟩ (sym (reading (x ∷ []))) body) }) })
      (subst ⟨_⟩ (separation-reading ψ δ)
        (close-out (separationCore ψ) (models (Syntax.separation m ψ)) δ) a))

    hasSeparation : (a : S) (φ : Formula S 1)
      → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ Literal._⊨_ (x ∷ []) φ))
    hasSeparation = separateWithConstants id

    collectWithConstants : ∀ {κ} {K : Type κ} (ι : K → S) (a : S) (φ : Formula K 2)
      → ⟨ Forcing.Collection.WithConstants.Total 𝒮 K ι φ a ⟩
      → ⟨ ∃[ b ∶ S ] Forcing.Collection.WithConstants.Collects 𝒮 K ι φ a b ⟩
    collectWithConstants ι a φ total with parameterize ι φ
    ... | parameters m δ ψ reading = map₁
      (λ { (b , covered) → b , λ x hx → map₁
        (λ { (y , hy , body) → y , hy , subst ⟨_⟩ (reading (y ∷ x ∷ [])) body })
        (covered x hx) })
      (subst ⟨_⟩ (collection-reading ψ δ)
        (close-out (collectionCore ψ) (models (Syntax.collection m ψ)) δ) a
        (λ x hx → map₁ (λ { (y , body) → y , subst ⟨_⟩ (sym (reading (y ∷ x ∷ []))) body })
          (total x hx)))

    replaceWithConstants : ∀ {κ} {K : Type κ} (ι : K → S) (a : S) (φ : Formula K 2)
      → ((x y z : S) → ⟨ At._⊨_ K ι (y ∷ x ∷ []) φ ⟩
        → ⟨ At._⊨_ K ι (z ∷ x ∷ []) φ ⟩ → ⟨ y ≈ˢ z ⟩)
      → isContr (SetOf (λ y → ∃[ x ∶ S ] (x ∈ˢ a) ⊓ At._⊨_ K ι (y ∷ x ∷ []) φ))
    replaceWithConstants ι a φ functional with parameterize ι φ
    ... | parameters m δ ψ reading = uniquely _ (map₁
      (λ { (b , specification) → b , λ y → ⇔toPath
        (λ hy → map₁ (λ { (x , hx , body) → x , hx ,
          subst ⟨_⟩ (reading (y ∷ x ∷ [])) body }) (fst (specification y) hy))
        (λ image → snd (specification y) (map₁ (λ { (x , hx , body) → x , hx ,
          subst ⟨_⟩ (sym (reading (y ∷ x ∷ []))) body }) image)) })
      (subst ⟨_⟩ (replacement-reading ψ δ)
        (close-out (replacementCore ψ) (models (Syntax.replacement m ψ)) δ)
        (λ x y z (hy , hz) → functional x y z
          (subst ⟨_⟩ (reading (y ∷ x ∷ [])) hy)
          (subst ⟨_⟩ (reading (z ∷ x ∷ [])) hz)) a))

    hasReplacement : (a : S) (φ : Formula S 2)
      → ((x y z : S) → ⟨ Literal._⊨_ (y ∷ x ∷ []) φ ⟩
        → ⟨ Literal._⊨_ (z ∷ x ∷ []) φ ⟩ → ⟨ y ≈ˢ z ⟩)
      → isContr (SetOf (λ y → ∃[ x ∶ S ] (x ∈ˢ a) ⊓ Literal._⊨_ (y ∷ x ∷ []) φ))
    hasReplacement = replaceWithConstants id

    hasCollection : HasCollection
    hasCollection = collectWithConstants id

    hasInfinity : HasInfinity
    hasInfinity = models Syntax.infinity

    hasFoundation : HasFoundation
    hasFoundation = models Syntax.foundation

module FromZFC (model : OrdinaryZFC) where

  open OrdinaryZFC model using ( equality-reflects; axioms )
  open FromTheory equality-reflects (λ axiom → axioms (Syntax.zf axiom)) public

  hasChoice : HasChoice
  hasChoice = axioms Syntax.choice
