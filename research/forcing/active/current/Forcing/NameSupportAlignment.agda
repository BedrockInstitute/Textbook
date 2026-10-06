{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.NameSupportAlignment {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.LevyHierarchy using ( Δ₀; checkΔ₀ )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; unary; unary-reading )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; CodedComplete )
open import Compatibility.CardinalSyntax 𝒮 using ( Ω; ⋁ )
open import Compatibility.CodedRelations 𝒮 using ( prAtˢ; isKPairΔ )
import Forcing.OrdinaryOperations
import Forcing.NameWeights
import Forcing.Names

open hPropView 𝒮
open At S id using ( _⊨_ )

childAtˢ : ∀ {k} → Fin k → Fin k → Fin k → Formula S k
childAtˢ x n w = ∃̇∈ (var n) (∃̇∈ (var (suc w)) (prAtˢ (suc zero) (suc (suc x)) zero))

childΔ : S → S → S → Ω
childΔ w n x =
  ⋁ S (λ e → (e ∈ˢ n) ⊓ (⋁ S (λ b → (b ∈ˢ w) ⊓ isKPairΔ e x b)))

Δ₀-childAtˢ : ∀ {k} (x n w : Fin k) → Δ₀ (childAtˢ x n w)
Δ₀-childAtˢ x n w = checkΔ₀ (childAtˢ x n w) tt

childAtˢ-reading : ∀ {k} (x n w : Fin k) (γ : Vec S k)
                 → (γ ⊨ childAtˢ x n w)
                 ≡ childΔ (lookup w γ) (lookup n γ) (lookup x γ)
childAtˢ-reading x n w γ = refl


weightAtˢ : ∀ {k} → Fin k → Fin k → Fin k → Formula S k
weightAtˢ b n x = ∃̇∈ (var n) (prAtˢ zero (suc x) (suc b))

weightΔ : S → S → S → Ω
weightΔ n x b = ⋁ S (λ e → (e ∈ˢ n) ⊓ isKPairΔ e x b)

Δ₀-weightAtˢ : ∀ {k} (b n x : Fin k) → Δ₀ (weightAtˢ b n x)
Δ₀-weightAtˢ b n x = checkΔ₀ (weightAtˢ b n x) tt

weightAtˢ-reading : ∀ {k} (b n x : Fin k) (γ : Vec S k)
                  → (γ ⊨ weightAtˢ b n x)
                  ≡ weightΔ (lookup n γ) (lookup x γ) (lookup b γ)
weightAtˢ-reading b n x γ = refl

module FromZFC (model : OrdinaryZFC) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasSeparation; hasUnion )
  module Native = Forcing.NameWeights.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasSeparation Sets.hasUnion using ( children; children-reading; coefficients; coefficients-reading; entry-child-bound; union; module AtComplete )
  private module Names = Forcing.Names.WithEquality 𝒮 equality-reflects equality-realizes using ( name-weights )

  module AtWeights (W : S) where

    supportFo : S → Formula S 1
    supportFo n = unary (childAtˢ zero (suc zero) (suc (suc zero))) (n ∷ W ∷ [])

    weightsFo : S → S → Formula S 1
    weightsFo n x = unary (weightAtˢ zero (suc zero) (suc (suc zero))) (n ∷ x ∷ [])

    support : S → S
    support n = ℩ (Sets.hasSeparation (Native.union (Native.union n)) (supportFo n))

    support-spec : (n x : S)
      → (x ∈ˢ support n) ≡ ((x ∈ˢ Native.union (Native.union n)) ⊓ childΔ W n x)
    support-spec n x = ℩-spec (Sets.hasSeparation (Native.union (Native.union n)) (supportFo n)) x
      ∙ cong ((x ∈ˢ Native.union (Native.union n)) ⊓_)
        (unary-reading (childAtˢ zero (suc zero) (suc (suc zero))) (n ∷ W ∷ []) x)

    support-reading : (n x : S)
      → (x ∈ˢ support n) ≡ (∃[ b ∶ S ] (b ∈ˢ W) ⊓ Entry x b n)
    support-reading n x = support-spec n x ∙ ⇔toPath
      (λ { (_ , members) → rec₁ ⟨ ∃[ b ∶ S ] (b ∈ˢ W) ⊓ Entry x b n ⟩isProp
        (λ { (q , hq , values) → map₁ (λ { (b , hb , pair) → b , hb , ∣ q , hq , pair ∣₁ }) values }) members })
      (λ members → rec₁ ⟨ (x ∈ˢ Native.union (Native.union n)) ⊓ childΔ W n x ⟩isProp
        (λ { (b , hb , entry) → Native.entry-child-bound n x b entry ,
          map₁ (λ { (q , hq , pair) → q , hq , ∣ b , hb , pair ∣₁ }) entry }) members)

    support-out : (n x : S) → ⟨ x ∈ˢ support n ⟩ → ⟨ Forcing.NameWeights.Child 𝒮 n x ⟩
    support-out n x member = map₁ (λ { (b , hb , entry) → b , entry }) (subst ⟨_⟩ (support-reading n x) member)

    support-in : (n : S) → ⟨ Name W n ⟩ → (x : S) → ⟨ Forcing.NameWeights.Child 𝒮 n x ⟩ → ⟨ x ∈ˢ support n ⟩
    support-in n hn x child = subst ⟨_⟩ (sym (support-reading n x))
      (map₁ (λ { (b , entry) → b , Names.name-weights W n hn x b entry , entry }) child)

    support-agreement : (n : S) → ⟨ Name W n ⟩ → support n ≡ Native.children n
    support-agreement n hn = Sets.extensional (λ x → ⇔toPath
      (λ h → subst ⟨_⟩ (sym (Native.children-reading n x)) (support-out n x h))
      (λ h → support-in n hn x (subst ⟨_⟩ (Native.children-reading n x) h)))

    weightsAt : S → S → S
    weightsAt n x = ℩ (Sets.hasSeparation W (weightsFo n x))

    weightsAt-spec : (n x b : S) → (b ∈ˢ weightsAt n x) ≡ ((b ∈ˢ W) ⊓ weightΔ n x b)
    weightsAt-spec n x b = ℩-spec (Sets.hasSeparation W (weightsFo n x)) b
      ∙ cong ((b ∈ˢ W) ⊓_)
        (unary-reading (weightAtˢ zero (suc zero) (suc (suc zero))) (n ∷ x ∷ []) b)

    weightsAt-sub : (n x : S) → ⟨ weightsAt n x ⊆ˢ W ⟩
    weightsAt-sub n x b member = fst (subst ⟨_⟩ (weightsAt-spec n x b) member)

    coefficients-agreement : (n x : S) → weightsAt n x ≡ Native.coefficients W n x
    coefficients-agreement n x = Sets.extensional (λ b → weightsAt-spec n x b ∙ sym (Native.coefficients-reading W n x b))

    module AtAlgebra (L : Lattice W) (complete : CodedComplete W L) where

      weight : S → S → Pt W
      weight n x = CodedComplete.supᴮ complete (weightsAt n x) (weightsAt-sub n x)

      weight-agreement : (n x : S) → weight n x ≡ Native.AtComplete.weight W L complete n x
      weight-agreement n x = cong join
        (Σ≡Prop (λ A → ⟨ A ⊆ˢ W ⟩isProp) (coefficients-agreement n x))
        where
        join : (Σ[ A ∶ S ] ⟨ A ⊆ˢ W ⟩) → Pt W
        join (A , bounded) = CodedComplete.supᴮ complete A bounded
