{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.ExistentialExamples {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; ∃̇_ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic; Truth )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import FOL.ZFModel
import FOL.Semantics
import Forcing.NameValueGraphs

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Models = Forcing.NameValueGraphs.FromZFC 𝒮 model lem using ( module AtGeneric )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    module Extension = Models.AtGeneric.Extension B R z order U generic using ( Carrier; EnvVal; ValidName; hasEmpty; hasPair; literal-truth; membership; names; structure; value; module WithConstants )
    private module Target = hPropView Extension.structure using ( _≈ˢ_ )
    private module Sets = FOL.ZFModel Extension.structure using ( ℩; ℩-spec )
    private module Literal = FOL.Semantics.At Extension.structure Extension.Carrier id using ( _⊨_ )
    module Named = Extension.WithConstants Extension.ValidName id using ( module Compiled )

    abstract
      empty : Extension.Carrier
      empty = Sets.℩ Extension.hasEmpty

      empty-reading : (x : Extension.Carrier) → Extension.membership x empty ≡ ⊥ {ℓ}
      empty-reading x = Sets.℩-spec Extension.hasEmpty x

      singleton : Extension.Carrier
      singleton = Sets.℩ (Extension.hasPair empty empty)

      singleton-reading : (x : Extension.Carrier)
        → Extension.membership x singleton ≡ Target._≈ˢ_ x empty ⊔ Target._≈ˢ_ x empty
      singleton-reading x = Sets.℩-spec (Extension.hasPair empty empty) x

    nonempty : Formula Extension.Carrier zero
    nonempty = ∃̇ (var zero ∈̇ con singleton)

    empty-existential : Formula Extension.Carrier zero
    empty-existential = ∃̇ (var zero ∈̇ con empty)

    exists : ⟨ Literal._⊨_ [] nonempty ⟩
    exists = ∣ empty , subst ⟨_⟩ (sym (singleton-reading empty)) ∣ inl refl ∣₁ ∣₁

    empty-refuted : ⟨ Literal._⊨_ [] empty-existential ⇒ ⊥ {ℓ} ⟩
    empty-refuted = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
      (λ { (x , member) → subst ⟨_⟩ (empty-reading x) member })

    compiled-exists : ∥ Σ[ ψ ∶ Formula Extension.ValidName zero ] Σ[ γ ∶ Vec Extension.ValidName zero ]
      (mapFo Extension.value ψ ≡ nonempty) × Extension.EnvVal γ []
      × ⟨ Truth U (Named.Compiled.Forces ψ (Extension.names γ)) ⟩ ∥₁
    compiled-exists = map₁ (λ { (ψ , γ , translated , environment , agreement) →
      ψ , γ , translated , environment , subst ⟨_⟩ (sym agreement) exists })
      (Extension.literal-truth nonempty [])

    compiled-empty-refuted : ∥ Σ[ ψ ∶ Formula Extension.ValidName zero ] Σ[ γ ∶ Vec Extension.ValidName zero ]
      (mapFo Extension.value ψ ≡ empty-existential) × Extension.EnvVal γ []
      × ⟨ Truth U (Named.Compiled.Forces ψ (Extension.names γ)) ⇒ ⊥ {ℓ} ⟩ ∥₁
    compiled-empty-refuted = map₁ (λ { (ψ , γ , translated , environment , agreement) →
      ψ , γ , translated , environment , (λ forced → empty-refuted (subst ⟨_⟩ agreement forced)) })
      (Extension.literal-truth empty-existential [])
