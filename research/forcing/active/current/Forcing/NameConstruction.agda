{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.NameConstruction {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; con; var; _∧̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( KPair; Entry; kPairAt; instantiate; instantiate-reading; Fits )
open import Forcing.Names 𝒮 using ( Name; Support; SupportEntry )
open import Forcing.Products 𝒮 using ( Product )
import Forcing.Products
import Forcing.Names

open hPropView 𝒮
open At S id using ( _⊨_ )

private
  relationParameters : Fin 2 → Term S 3
  relationParameters zero = var zero
  relationParameters (suc zero) = var (suc zero)

  relation-fits : (q a b : S) → Fits relationParameters (b ∷ a ∷ q ∷ []) (b ∷ a ∷ [])
  relation-fits q a b zero = refl
  relation-fits q a b (suc zero) = refl

comprehensionFormula : (A B : S) → Formula S 2 → Formula S 1
comprehensionFormula A B C = ∃̇∈ (con A) (∃̇∈ (con B)
  (kPairAt (suc (suc zero)) (suc zero) zero ∧̇ instantiate relationParameters C))

Comprehension : S → S → Formula S 2 → S → hProp ℓ
Comprehension A B C q = ∃[ a ∶ S ] (a ∈ˢ A) ⊓
  (∃[ b ∶ S ] (b ∈ˢ B) ⊓ (KPair q a b ⊓ ((b ∷ a ∷ []) ⊨ C)))

comprehension-reading : (A B : S) (C : Formula S 2) (q : S)
  → ((q ∷ []) ⊨ comprehensionFormula A B C) ≡ Comprehension A B C q
comprehension-reading A B C q = cong (λ P → ∃[ a ∶ S ] (a ∈ˢ A) ⊓
  (∃[ b ∶ S ] (b ∈ˢ B) ⊓ (KPair q a b ⊓ P a b)))
  (funExt (λ a → funExt (λ b → instantiate-reading relationParameters C
    (b ∷ a ∷ q ∷ []) (b ∷ a ∷ []) (relation-fits q a b))))

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize pairing separate unite power using ( cartesian; cartesian-reading; module Equality; module Pairing )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( module WithOperations )
  private module Supports = Names.WithOperations pairing unite using ( combine; combine-reading; combine-left; combine-right )

  comprehend : S → S → Formula S 2 → S
  comprehend A B C = ℩ (separate (Products.cartesian A B) (comprehensionFormula A B C))

  member-reading : (A B : S) (C : Formula S 2) (q : S)
    → (q ∈ˢ comprehend A B C) ≡ Comprehension A B C q
  member-reading A B C q = ℩-spec
    (separate (Products.cartesian A B) (comprehensionFormula A B C)) q
    ∙ cong ((q ∈ˢ Products.cartesian A B) ⊓_) (comprehension-reading A B C q)
    ∙ ⇔toPath snd (λ h → subst ⟨_⟩ (sym (Products.cartesian-reading A B q))
      (map₁ (λ { (a , ha , hb) → a , ha , map₁
        (λ { (b , hb , pair , body) → b , hb , pair }) hb }) h) , h)

  entry-reading : (A B : S) (C : Formula S 2) (a b : S)
    → Entry a b (comprehend A B C)
      ≡ ((a ∈ˢ A) ⊓ ((b ∈ˢ B) ⊓ ((b ∷ a ∷ []) ⊨ C)))
  entry-reading A B C a b = ⇔toPath forward backward
    where
    P : S → S → hProp ℓ
    P a b = (a ∈ˢ A) ⊓ ((b ∈ˢ B) ⊓ ((b ∷ a ∷ []) ⊨ C))

    forward : ⟨ Entry a b (comprehend A B C) ⟩ → ⟨ P a b ⟩
    forward = rec₁ ⟨ P a b ⟩isProp
      (λ { (q , hq , pair) → rec₁ ⟨ P a b ⟩isProp
        (λ { (a′ , ha′ , hb′) → rec₁ ⟨ P a b ⟩isProp
          (λ { (b′ , hb′ , pair′ , body) →
            let equal = Products.Equality.kPair-injective q a b a′ b′ pair pair′
            in subst ⟨_⟩ (cong₂ P (sym (fst equal)) (sym (snd equal))) (ha′ , hb′ , body) }) hb′ })
        (subst ⟨_⟩ (member-reading A B C q) hq) })

    backward : ⟨ P a b ⟩ → ⟨ Entry a b (comprehend A B C) ⟩
    backward (ha , hb , body) = ∣ Products.Pairing.ordered a b ,
      subst ⟨_⟩ (sym (member-reading A B C (Products.Pairing.ordered a b)))
        ∣ a , ha , ∣ b , hb , Products.Pairing.ordered-pair a b , body ∣₁ ∣₁ ,
      Products.Pairing.ordered-pair a b ∣₁

  member-product : (A B : S) (C : Formula S 2) (q : S)
    → ⟨ q ∈ˢ comprehend A B C ⟩ → ⟨ Product A B q ⟩
  member-product A B C q h = map₁ (λ { (a , ha , hb) → a , ha , map₁
    (λ { (b , hb , pair , body) → b , hb , pair }) hb })
    (subst ⟨_⟩ (member-reading A B C q) h)

  adjoin : S → S → S
  adjoin = Supports.combine

  adjoin-left : (A D x : S) → ⟨ x ∈ˢ A ⟩ → ⟨ x ∈ˢ adjoin A D ⟩
  adjoin-left = Supports.combine-left

  adjoin-right : (A D x : S) → ⟨ x ∈ˢ D ⟩ → ⟨ x ∈ˢ adjoin A D ⟩
  adjoin-right = Supports.combine-right

  adjoin-support : (A B D : S) → ⟨ Support B A ⟩
    → ((t q : S) → ⟨ t ∈ˢ D ⟩ → ⟨ q ∈ˢ t ⟩ → ⟨ Product A B q ⟩)
    → ⟨ Support B (adjoin A D) ⟩
  adjoin-support A B D supported bounded t ht q hq = rec₁ ⟨ SupportEntry B (adjoin A D) q ⟩isProp
    (λ { (inl hA) → map₁ (λ { (a , hb) → a , map₁
        (λ { (b , pair , ha , hb) → b , pair , adjoin-left A D a ha , hb }) hb })
        (supported t hA q hq)
       ; (inr hD) → rec₁ ⟨ SupportEntry B (adjoin A D) q ⟩isProp
         (λ { (a , ha , hb) → map₁
           (λ { (b , hb , pair) → a , ∣ b , pair , adjoin-left A D a ha , hb ∣₁ }) hb })
         (bounded t q hD hq) }) (subst ⟨_⟩ (Supports.combine-reading A D t) ht)

  name-bounded : (A B t : S) → ⟨ Support B A ⟩
    → ((q : S) → ⟨ q ∈ˢ t ⟩ → ⟨ Product A B q ⟩) → ⟨ Name B t ⟩
  name-bounded A B t supported bounded = ∣ adjoin A singleton ,
    adjoin-right A singleton t (fst (Products.Pairing.unordered-singleton t)) ,
    adjoin-support A B singleton supported
      (λ v q hv hq → bounded q (subst (λ w → ⟨ q ∈ˢ w ⟩)
        (reflect v t (snd (Products.Pairing.unordered-singleton t) v hv)) hq)) ∣₁
    where
    singleton = Products.Pairing.unordered t t

  name-comprehension : (A B : S) (C : Formula S 2) → ⟨ Support B A ⟩
    → ⟨ Name B (comprehend A B C) ⟩
  name-comprehension A B C supported = name-bounded A B (comprehend A B C) supported
    (member-product A B C)
