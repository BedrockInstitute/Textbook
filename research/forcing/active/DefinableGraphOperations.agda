{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Truth
open import FOL.ZFStructure using ( ZFStructure )
import OrdinaryProfile

module DefinableGraphOperations
  {ℓ} (𝒮 : ZFStructure (hPropAlgebra ℓ))
  (ext : OrdinaryProfile.Extensionality 𝒮)
  (paths : (x y : ZFStructure.S 𝒮)
    → ZFStructure._≈ˢ_ 𝒮 x y ≡ ((x ≡ y) , ZFStructure.isSetS 𝒮 x y))
  where

open import FOL.ZFStructure using ( module hPropStructure )
open import FOL.Syntax using ( Formula; Term; var; _∧̇_; ∃̇_ )
open import FOL.Semantics (hPropAlgebra ℓ) 𝒮 using ( module At )
open import CodedVocabulary 𝒮 using ( instFo; ⊨-inst )
import Cubical.HITs.PropositionalTruncation as PT
open PT using ( ∣_∣₁ )
open import NameImage 𝒮 ext paths using ( DefinableGraph )

open hPropStructure 𝒮
open At S id using ( _⊨_ )

record BinaryGraph (f : S → S → S) : Type ℓ where
  field
    graph : Formula S 3
    defines : (x y : S) → ⟨ (f x y ∷ x ∷ y ∷ []) ⊨ graph ⟩
    only : (x y z : S) → ⟨ (z ∷ x ∷ y ∷ []) ⊨ graph ⟩ → z ≡ f x y

at₂ : ∀ {n} → Formula S 2 → Fin n → Fin n → Formula S n
at₂ φ i j = instFo (λ { zero → var i; (suc zero) → var j }) φ

at₂-reading : ∀ {n} (φ : Formula S 2) (i j : Fin n) (γ : Vec S n)
  → (γ ⊨ at₂ φ i j) ≡ ((lookup i γ ∷ lookup j γ ∷ []) ⊨ φ)
at₂-reading φ i j γ = ⊨-inst _ φ γ (lookup i γ ∷ lookup j γ ∷ [])
  λ { zero → refl; (suc zero) → refl }

at₃ : ∀ {n} → Formula S 3 → Fin n → Fin n → Fin n → Formula S n
at₃ φ i j k = instFo
  (λ { zero → var i; (suc zero) → var j; (suc (suc zero)) → var k }) φ

at₃-reading : ∀ {n} (φ : Formula S 3) (i j k : Fin n) (γ : Vec S n)
  → (γ ⊨ at₃ φ i j k) ≡ ((lookup i γ ∷ lookup j γ ∷ lookup k γ ∷ []) ⊨ φ)
at₃-reading φ i j k γ = ⊨-inst _ φ γ
  (lookup i γ ∷ lookup j γ ∷ lookup k γ ∷ [])
  λ { zero → refl; (suc zero) → refl; (suc (suc zero)) → refl }

combine : {f g : S → S} {h : S → S → S}
  → BinaryGraph h → DefinableGraph f → DefinableGraph g
  → DefinableGraph (λ x → h (f x) (g x))
combine {f} {g} {h} H F G = record
  { graph = ∃̇ (∃̇ (at₂ F.graph i1 i3 ∧̇ (at₂ G.graph i0 i3 ∧̇ at₃ H.graph i2 i1 i0)))
  ; defines = λ x → ∣ f x , ∣ g x ,
      subst ⟨_⟩ (sym (at₂-reading F.graph i1 i3 (γ (g x) (f x) (h (f x) (g x)) x))) (F.defines x) ,
      subst ⟨_⟩ (sym (at₂-reading G.graph i0 i3 (γ (g x) (f x) (h (f x) (g x)) x))) (G.defines x) ,
      subst ⟨_⟩ (sym (at₃-reading H.graph i2 i1 i0 (γ (g x) (f x) (h (f x) (g x)) x)))
        (H.defines (f x) (g x)) ∣₁ ∣₁
  ; only = λ x z → PT.rec (isSetS z (h (f x) (g x))) λ { (u , vs) →
      PT.rec (isSetS z (h (f x) (g x))) (λ { (v , fu , gv , huv) →
        H.only u v z (subst ⟨_⟩ (at₃-reading H.graph i2 i1 i0 (γ v u z x)) huv) ∙
        cong₂ h
          (F.only x u (subst ⟨_⟩ (at₂-reading F.graph i1 i3 (γ v u z x)) fu))
          (G.only x v (subst ⟨_⟩ (at₂-reading G.graph i0 i3 (γ v u z x)) gv)) }) vs }
  }
  where
  module H = BinaryGraph H
  module F = DefinableGraph F
  module G = DefinableGraph G
  i0 i1 i2 i3 : Fin 4
  i0 = zero
  i1 = suc zero
  i2 = suc (suc zero)
  i3 = suc (suc (suc zero))
  γ : S → S → S → S → Vec S 4
  γ v u z x = v ∷ u ∷ z ∷ x ∷ []
