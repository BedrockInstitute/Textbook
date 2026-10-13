{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.BooleanOrder {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∃̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( KPair; Entry; kPairAt; unary; unary-reading )
open import Forcing.Products 𝒮 using ( Product )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; ⊆ˢ-trans )
import Forcing.Products
import Forcing.PairProperties
import Forcing.BinaryRelations
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

subsetAt : ∀ {n} → Fin n → Fin n → Formula S n
subsetAt p q = ∀̇∈ (var p) (var zero ∈̇ var (suc q))

subset-reading : ∀ {n} (p q : Fin n) (γ : Vec S n)
  → (γ ⊨ subsetAt p q) ≡ (lookup p γ ⊆ˢ lookup q γ)
subset-reading p q γ = Ω♯≡ (λ h → h) (λ h → h)

SubsetPair : S → S → Ω♯ (ℓ-suc ℓ)
SubsetPair B q = ∃̄[ p ∶ S ] ∃̄[ r ∶ S ]
  (p ∈ˢ B) ∧̃ ((r ∈ˢ B) ∧̃ (KPair q p r ∧̃ (p ⊆ˢ r)))

subsetPairAt : ∀ {n} → Fin n → Fin n → Formula S n
subsetPairAt B q = ∃̇ (∃̇ ((var (suc zero) ∈̇ var (suc (suc B)))
  ∧̇ ((var zero ∈̇ var (suc (suc B)))
  ∧̇ (kPairAt (suc (suc q)) (suc zero) zero ∧̇ subsetAt (suc zero) zero))))

subsetPair-reading : ∀ {n} (B q : Fin n) (γ : Vec S n)
  → (γ ⊨ subsetPairAt B q) ≡ SubsetPair (lookup B γ) (lookup q γ)
subsetPair-reading B q γ = Ω♯≡ (λ h → h) (λ h → h)

relationFormula : S → Formula S 1
relationFormula B = unary (subsetPairAt (suc zero) zero) (B ∷ [])

relationFormula-reading : (B q : S) → ((q ∷ []) ⊨ relationFormula B) ≡ SubsetPair B q
relationFormula-reading B q = unary-reading (subsetPairAt (suc zero) zero) (B ∷ []) q

module FromReading (B R : S) (L : Lattice B)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

  open Lattice L

  order : ConditionOrder B R (fst ⊥ᴮ)
  order = record
    { reflexive = λ p hp → subst ⟨_⟩♯ (sym (reading p p)) (hp , hp , λ x h → h)
    ; transitive = λ p q r hp hq hr hpq hqr → subst ⟨_⟩♯ (sym (reading p r))
        (hp , hr , ⊆ˢ-trans (snd (snd (subst ⟨_⟩♯ (reading p q) hpq)))
          (snd (snd (subst ⟨_⟩♯ (reading q r) hqr))))
    ; zero-only = λ p hp hz → realize p (fst ⊥ᴮ) (extensional (λ x → Ω♯≡
        (snd (snd (subst ⟨_⟩♯ (reading p (fst ⊥ᴮ)) hz)) x) (⊥-least (p , hp) x)))
    }

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  module Products = Forcing.Products.WithOperations 𝒮 reflect realize pairing separate unite power using ( cartesian; cartesian-components; cartesian-reading )
  module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( module WithPairing )
  module Pairing = Equality.WithPairing pairing using ( ordered-pair; module WithExtensionality )

  private module Relations = Forcing.BinaryRelations.WithOperations 𝒮 reflect realize pairing separate unite power using ( module FromFormula )
  private module Constructed (B : S) = Relations.FromFormula B B (subsetAt zero (suc zero))

  relation : S → S
  relation B = Constructed.relation B

  relation-reading : (B q : S) → (q ∈ˢ relation B) ≡ SubsetPair B q
  relation-reading B q = Constructed.relation-reading B q ∙ Ω♯≡ forward backward
    where
    Target = (q ∈ˢ Products.cartesian B B) ∧̃ Forcing.BinaryRelations.Decoded 𝒮 (subsetAt zero (suc zero)) q

    forward : ⟨ Target ⟩♯ → ⟨ SubsetPair B q ⟩♯
    forward (bound , body) = map¬¬ (λ { (p , values) → p , map¬¬
      (λ { (r , pair , subset) →
        let members = Products.cartesian-components B B q p r pair bound
        in r , fst members , snd members , pair , subset }) values }) body

    backward : ⟨ SubsetPair B q ⟩♯ → ⟨ Target ⟩♯
    backward = rec¬¬ Target (λ { (p , values) → rec¬¬ Target
      (λ { (r , hp , hr , pair , subset) →
        subst ⟨_⟩♯ (sym (Products.cartesian-reading B B q)) ∣ p , hp , ∣ r , hr , pair ∣¬¬ ∣¬¬ ,
          ∣ p , ∣ r , pair , subset ∣¬¬ ∣¬¬ }) values })

  entry-reading : (B p q : S)
    → Entry p q (relation B) ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))
  entry-reading B = Constructed.entry-reading B

  module AtLattice (B : S) (L : Lattice B)
    (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b) where

    open FromReading B (relation B) L extensional realize (entry-reading B) public using ( order )
