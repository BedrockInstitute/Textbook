{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.BinaryRelations {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; var; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; kPairAt; instantiate; instantiate-reading; Fits )
import Forcing.PairProperties
import Forcing.Products
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Decoded : Formula S 2 → S → Ω♯ (ℓ-suc ℓ)
Decoded φ q = ∃̄[ x ∶ S ] ∃̄[ y ∶ S ] KPair q x y ∧̃ ((x ∷ y ∷ []) ⊨ φ)

private
  positions : Fin 2 → Term S 3
  positions zero = var (suc zero)
  positions (suc zero) = var zero

  positions-fits : (q x y : S) → Fits positions (y ∷ x ∷ q ∷ []) (x ∷ y ∷ [])
  positions-fits q x y zero = refl
  positions-fits q x y (suc zero) = refl

decodedFormula : Formula S 2 → Formula S 1
decodedFormula φ = ∃̇ (∃̇
  (kPairAt (suc (suc zero)) (suc zero) zero ∧̇ instantiate positions φ))

decoded-reading : (φ : Formula S 2) (q : S) → ((q ∷ []) ⊨ decodedFormula φ) ≡ Decoded φ q
decoded-reading φ q = cong (λ P → ∃̄[ x ∶ S ] ∃̄[ y ∶ S ] KPair q x y ∧̃ P x y)
  (funExt (λ x → funExt (λ y → instantiate-reading positions φ
    (y ∷ x ∷ q ∷ []) (x ∷ y ∷ []) (positions-fits q x y))))

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing pairing using ( ordered; ordered-pair; unordered )
  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize pairing separate unite power using ( cartesian-components; cartesian-reading; cartesian )
  module FromFormula (A B : S) (φ : Formula S 2) where

    X : S
    X = Products.cartesian A B

    relation : S
    relation = ℩ (separate X (decodedFormula φ))

    relation-reading : (q : S) → (q ∈ˢ relation) ≡ ((q ∈ˢ X) ∧̃ Decoded φ q)
    relation-reading q = ℩-spec (separate X (decodedFormula φ)) q
      ∙ cong ((q ∈ˢ X) ∧̃_) (decoded-reading φ q)

    bounded : ⟨ relation ⊆ˢ X ⟩♯
    bounded q hq = fst (subst ⟨_⟩♯ (relation-reading q) hq)

    entry-reading : (x y : S)
      → Entry x y relation ≡ ((x ∈ˢ A) ∧̃ ((y ∈ˢ B) ∧̃ ((x ∷ y ∷ []) ⊨ φ)))
    entry-reading x y = Ω♯≡ forward backward
      where
      Target = (x ∈ˢ A) ∧̃ ((y ∈ˢ B) ∧̃ ((x ∷ y ∷ []) ⊨ φ))

      forward : ⟨ Entry x y relation ⟩♯ → ⟨ Target ⟩♯
      forward = rec¬¬ Target (λ { (q , hq , pair) →
        let body = subst ⟨_⟩♯ (relation-reading q) hq
            members = Products.cartesian-components A B q x y pair (fst body)
        in fst members , snd members , rec¬¬ ((x ∷ y ∷ []) ⊨ φ)
          (λ { (u , values) → rec¬¬ ((x ∷ y ∷ []) ⊨ φ)
            (λ { (v , pairUV , satisfied) →
              let equal = Equality.kPair-injective q x y u v pair pairUV
              in subst (λ γ → ⟨ γ ⊨ φ ⟩♯)
                (λ i → sym (fst equal) i ∷ sym (snd equal) i ∷ []) satisfied }) values }) (snd body) })

      backward : ⟨ Target ⟩♯ → ⟨ Entry x y relation ⟩♯
      backward (hx , hy , satisfied) = ∣ q , subst ⟨_⟩♯ (sym (relation-reading q))
        (subst ⟨_⟩♯ (sym (Products.cartesian-reading A B q)) ∣ x , hx , ∣ y , hy , pair ∣¬¬ ∣¬¬ ,
          ∣ x , ∣ y , pair , satisfied ∣¬¬ ∣¬¬) , pair ∣¬¬
        where
        q = Pairing.ordered x y
        pair = Pairing.ordered-pair x y
