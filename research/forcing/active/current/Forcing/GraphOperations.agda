{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.GraphOperations {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
import Forcing.NameWeights
import Forcing.PairProperties
import Forcing.Names

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y)))) where

  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing pairing using ( ordered; ordered-pair; unordered; unordered-spec )
  private module Combined = Forcing.Names.WithEquality.WithOperations 𝒮 reflect realize pairing unite using ( combine; combine-reading )
  private module Values = Forcing.NameWeights.WithOperations 𝒮 reflect realize separate unite using ( entry-range; range; range-reading; union; union-reading )
  open Values public using ( union; union-reading; range; range-reading; entry-range )

  union-entry-out : (C x t : S) → ⟨ Entry x t (union C) ⟩
    → ⟨ ∃[ F ∶ S ] (F ∈ˢ C) ⊓ Entry x t F ⟩
  union-entry-out C x t = rec₁ ⟨ ∃[ F ∶ S ] (F ∈ˢ C) ⊓ Entry x t F ⟩isProp
    (λ { (p , hp , pair) → map₁ (λ { (F , hF , hp) → F , hF , ∣ p , hp , pair ∣₁ })
      (subst ⟨_⟩ (union-reading C p) hp) })

  union-entry-in : (C x t : S) → ⟨ ∃[ F ∶ S ] (F ∈ˢ C) ⊓ Entry x t F ⟩
    → ⟨ Entry x t (union C) ⟩
  union-entry-in C x t = rec₁ ⟨ Entry x t (union C) ⟩isProp
    (λ { (F , hF , entry) → map₁ (λ { (p , hp , pair) → p ,
      subst ⟨_⟩ (sym (union-reading C p)) ∣ F , hF , hp ∣₁ , pair }) entry })

  insert : S → S → S
  insert F p = Combined.combine F (Pairing.unordered p p)

  insert-reading : (F p q : S) → (q ∈ˢ insert F p) ≡ ((q ∈ˢ F) ⊔ (q ≈ˢ p))
  insert-reading F p q = Combined.combine-reading F (Pairing.unordered p p) q
    ∙ cong ((q ∈ˢ F) ⊔_) (Pairing.unordered-spec p p q)
    ∙ cong ((q ∈ˢ F) ⊔_) (⇔toPath {P = (q ≈ˢ p) ⊔ (q ≈ˢ p)} {Q = q ≈ˢ p}
      (rec₁ ⟨ q ≈ˢ p ⟩isProp (λ { (inl h) → h ; (inr h) → h })) (λ h → ∣ inl h ∣₁))

  inserted-entry : (F x t y s : S)
    → Entry y s (insert F (Pairing.ordered x t))
      ≡ (Entry y s F ⊔ ((y ≈ˢ x) ⊓ (s ≈ˢ t)))
  inserted-entry F x t y s = ⇔toPath
    (rec₁ ⟨ Entry y s F ⊔ ((y ≈ˢ x) ⊓ (s ≈ˢ t)) ⟩isProp
      (λ { (p , hp , pair) → map₁
        (λ { (inl hp) → inl ∣ p , hp , pair ∣₁
           ; (inr equal) →
              let e = Equality.kPair-injective (Pairing.ordered x t) y s x t
                        (subst (λ q → ⟨ KPair q y s ⟩) (reflect p (Pairing.ordered x t) equal) pair)
                        (Pairing.ordered-pair x t)
              in inr (realize y x (fst e) , realize s t (snd e)) })
        (subst ⟨_⟩ (insert-reading F (Pairing.ordered x t) p) hp) }))
    (rec₁ ⟨ Entry y s (insert F (Pairing.ordered x t)) ⟩isProp
      (λ { (inl entry) → map₁ (λ { (p , hp , pair) → p ,
          subst ⟨_⟩ (sym (insert-reading F (Pairing.ordered x t) p)) ∣ inl hp ∣₁ , pair }) entry
         ; (inr (yx , st)) → ∣ Pairing.ordered x t ,
            subst ⟨_⟩ (sym (insert-reading F (Pairing.ordered x t) (Pairing.ordered x t)))
              ∣ inr (realize (Pairing.ordered x t) (Pairing.ordered x t) refl) ∣₁ ,
            subst2 (λ a v → ⟨ KPair (Pairing.ordered x t) a v ⟩)
              (sym (reflect y x yx)) (sym (reflect s t st)) (Pairing.ordered-pair x t) ∣₁ }))
