{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Relations {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; var; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( instantiate; instantiate-reading; Fits )
open import Forcing.AtomicSyntax 𝒮 using ( Triple; Rel; tripleAt )
import Forcing.PairProperties
import Forcing.Products
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Decoded : Formula S 3 → S → Ω♯ (ℓ-suc ℓ)
Decoded φ q = ∃̄[ p ∶ S ] ∃̄[ s ∶ S ] ∃̄[ t ∶ S ] Triple q p s t ∧̃ ((p ∷ s ∷ t ∷ []) ⊨ φ)

private
  positions : Fin 3 → Term S 4
  positions zero = var (suc (suc zero))
  positions (suc zero) = var (suc zero)
  positions (suc (suc zero)) = var zero

  positions-fits : (q p s t : S) → Fits positions (t ∷ s ∷ p ∷ q ∷ []) (p ∷ s ∷ t ∷ [])
  positions-fits q p s t zero = refl
  positions-fits q p s t (suc zero) = refl
  positions-fits q p s t (suc (suc zero)) = refl

decodedFormula : Formula S 3 → Formula S 1
decodedFormula φ = ∃̇ (∃̇ (∃̇
  (tripleAt (suc (suc (suc zero))) (suc (suc zero)) (suc zero) zero ∧̇ instantiate positions φ)))

decoded-reading : (φ : Formula S 3) (q : S) → ((q ∷ []) ⊨ decodedFormula φ) ≡ Decoded φ q
decoded-reading φ q = cong (λ P → ∃̄[ p ∶ S ] ∃̄[ s ∶ S ] ∃̄[ t ∶ S ] Triple q p s t ∧̃ P p s t)
  (funExt (λ p → funExt (λ s → funExt (λ t → instantiate-reading positions φ
    (t ∷ s ∷ p ∷ q ∷ []) (p ∷ s ∷ t ∷ []) (positions-fits q p s t)))))

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; triple-injective; module WithPairing )
  module Pairing = Equality.WithPairing pairing using ( ordered; ordered-pair; triple; triple-spec; module WithExtensionality )
  module Products = Forcing.Products.WithOperations 𝒮 reflect realize pairing separate unite power using ( cartesian; cartesian-reading; tripleCarrier-components; tripleCarrier-in; tripleCarrier )
  module FromFormula (B A : S) (φ : Formula S 3) where

    X : S
    X = Products.tripleCarrier B A

    relation : S
    relation = ℩ (separate X (decodedFormula φ))

    relation-reading : (q : S) → (q ∈ˢ relation) ≡ ((q ∈ˢ X) ∧̃ Decoded φ q)
    relation-reading q = ℩-spec (separate X (decodedFormula φ)) q
      ∙ cong ((q ∈ˢ X) ∧̃_) (decoded-reading φ q)

    bounded : ⟨ relation ⊆ˢ X ⟩♯
    bounded q h = fst (subst ⟨_⟩♯ (relation-reading q) h)

    rel-reading : (p s t : S) → Rel relation p s t
      ≡ ((p ∈ˢ B) ∧̃ ((s ∈ˢ A) ∧̃ ((t ∈ˢ A) ∧̃ ((p ∷ s ∷ t ∷ []) ⊨ φ))))
    rel-reading p s t = Ω♯≡ forward backward
      where
      Target = (p ∈ˢ B) ∧̃ ((s ∈ˢ A) ∧̃ ((t ∈ˢ A) ∧̃ ((p ∷ s ∷ t ∷ []) ⊨ φ)))

      forward : ⟨ Rel relation p s t ⟩♯ → ⟨ Target ⟩♯
      forward = rec¬¬ Target (λ { (q , hq , hrel) →
        let decoded = subst ⟨_⟩♯ (relation-reading q) hrel
            members = Products.tripleCarrier-components B A q p s t hq (fst decoded)
        in fst members , fst (snd members) , snd (snd members) ,
          rec¬¬ ((p ∷ s ∷ t ∷ []) ⊨ φ)
            (λ { (p′ , hs′) → rec¬¬ ((p ∷ s ∷ t ∷ []) ⊨ φ)
              (λ { (s′ , ht′) → rec¬¬ ((p ∷ s ∷ t ∷ []) ⊨ φ)
                (λ { (t′ , hq′ , hφ) →
                  let e = Equality.triple-injective q p s t p′ s′ t′ hq hq′
                  in subst (λ γ → ⟨ γ ⊨ φ ⟩♯) (λ i → sym (fst e) i ∷
                    sym (fst (snd e)) i ∷ sym (snd (snd e)) i ∷ []) hφ }) ht′ }) hs′ }) (snd decoded) })

      backward : ⟨ Target ⟩♯ → ⟨ Rel relation p s t ⟩♯
      backward (hp , hs , ht , hφ) = ∣ q , hq ,
        subst ⟨_⟩♯ (sym (relation-reading q))
          (Products.tripleCarrier-in B A q p s t hp hs ht hq , ∣ p , ∣ s , ∣ t , hq , hφ ∣¬¬ ∣¬¬ ∣¬¬) ∣¬¬
        where
        q = Pairing.triple p s t
        hq = Pairing.triple-spec p s t
