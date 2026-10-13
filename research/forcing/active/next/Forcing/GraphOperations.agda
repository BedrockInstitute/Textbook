{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.GraphOperations {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
import Forcing.NameWeights
import Forcing.PairProperties
import Forcing.Names
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)))) where

  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing pairing using ( ordered; ordered-pair; unordered; unordered-spec )
  private module Combined = Forcing.Names.WithEquality.WithOperations 𝒮 reflect realize pairing unite using ( combine; combine-reading )
  private module Values = Forcing.NameWeights.WithOperations 𝒮 reflect realize separate unite using ( entry-range; range; range-reading; union; union-reading )
  open Values public using ( union; union-reading; range; range-reading; entry-range )

  union-entry-out : (C x t : S) → ⟨ Entry x t (union C) ⟩♯
    → ⟨ ∃̄[ F ∶ S ] (F ∈ˢ C) ∧̃ Entry x t F ⟩♯
  union-entry-out C x t = rec¬¬ (∃̄[ F ∶ S ] (F ∈ˢ C) ∧̃ Entry x t F)
    (λ { (p , hp , pair) → map¬¬ (λ { (F , hF , hp) → F , hF , ∣ p , hp , pair ∣¬¬ })
      (subst ⟨_⟩♯ (union-reading C p) hp) })

  union-entry-in : (C x t : S) → ⟨ ∃̄[ F ∶ S ] (F ∈ˢ C) ∧̃ Entry x t F ⟩♯
    → ⟨ Entry x t (union C) ⟩♯
  union-entry-in C x t = rec¬¬ (Entry x t (union C))
    (λ { (F , hF , entry) → map¬¬ (λ { (p , hp , pair) → p ,
      subst ⟨_⟩♯ (sym (union-reading C p)) ∣ F , hF , hp ∣¬¬ , pair }) entry })

  insert : S → S → S
  insert F p = Combined.combine F (Pairing.unordered p p)

  insert-reading : (F p q : S) → (q ∈ˢ insert F p) ≡ ((q ∈ˢ F) ∨̄ (q ≈ˢ p))
  insert-reading F p q = Combined.combine-reading F (Pairing.unordered p p) q
    ∙ cong ((q ∈ˢ F) ∨̄_) (Pairing.unordered-spec p p q)
    ∙ cong ((q ∈ˢ F) ∨̄_) (Ω♯≡ {A = (q ≈ˢ p) ∨̄ (q ≈ˢ p)} {B = q ≈ˢ p}
      (rec¬¬ (q ≈ˢ p) (λ { (inl h) → h ; (inr h) → h })) (λ h → ∣ inl h ∣¬¬))

  inserted-entry : (F x t y s : S)
    → Entry y s (insert F (Pairing.ordered x t))
      ≡ (Entry y s F ∨̄ ((y ≈ˢ x) ∧̃ (s ≈ˢ t)))
  inserted-entry F x t y s = Ω♯≡
    (rec¬¬ (Entry y s F ∨̄ ((y ≈ˢ x) ∧̃ (s ≈ˢ t)))
      (λ { (p , hp , pair) → map¬¬
        (λ { (inl hp) → inl ∣ p , hp , pair ∣¬¬
           ; (inr equal) →
              let e = Equality.kPair-injective (Pairing.ordered x t) y s x t
                        (subst (λ q → ⟨ KPair q y s ⟩♯) (reflect p (Pairing.ordered x t) equal) pair)
                        (Pairing.ordered-pair x t)
              in inr (realize y x (fst e) , realize s t (snd e)) })
        (subst ⟨_⟩♯ (insert-reading F (Pairing.ordered x t) p) hp) }))
    (rec¬¬ (Entry y s (insert F (Pairing.ordered x t)))
      (λ { (inl entry) → map¬¬ (λ { (p , hp , pair) → p ,
          subst ⟨_⟩♯ (sym (insert-reading F (Pairing.ordered x t) p)) ∣ inl hp ∣¬¬ , pair }) entry
         ; (inr (yx , st)) → ∣ Pairing.ordered x t ,
            subst ⟨_⟩♯ (sym (insert-reading F (Pairing.ordered x t) (Pairing.ordered x t)))
              ∣ inr (realize (Pairing.ordered x t) (Pairing.ordered x t) refl) ∣¬¬ ,
            subst2 (λ a v → ⟨ KPair (Pairing.ordered x t) a v ⟩♯)
              (sym (reflect y x yx)) (sym (reflect s t st)) (Pairing.ordered-pair x t) ∣¬¬ }))
