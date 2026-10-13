{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NameWeights {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; CodedComplete; _≤ᴮ_ )
import Forcing.Names
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Child : S → S → Ω♯ (ℓ-suc ℓ)
Child n a = ∃̄[ b ∶ S ] Entry a b n

Range : S → S → Ω♯ (ℓ-suc ℓ)
Range n b = ∃̄[ a ∶ S ] Entry a b n

rangeSchema : Formula S 2
rangeSchema = ∃̇ (entryAt zero (suc zero) (suc (suc zero)))

rangeFormula : S → Formula S 1
rangeFormula n = unary rangeSchema (n ∷ [])

rangeFormula-reading : (n b : S) → ((b ∷ []) ⊨ rangeFormula n) ≡ Range n b
rangeFormula-reading n b = unary-reading rangeSchema (n ∷ []) b

childSchema : Formula S 2
childSchema = ∃̇ (entryAt (suc zero) zero (suc (suc zero)))

childFormula : S → Formula S 1
childFormula n = unary childSchema (n ∷ [])

childFormula-reading : (n a : S) → ((a ∷ []) ⊨ childFormula n) ≡ Child n a
childFormula-reading n a = unary-reading childSchema (n ∷ []) a

coefficientSchema : Formula S 3
coefficientSchema = entryAt (suc zero) zero (suc (suc zero))

coefficientFormula : S → S → Formula S 1
coefficientFormula n a = unary coefficientSchema (a ∷ n ∷ [])

coefficientFormula-reading : (n a b : S)
  → ((b ∷ []) ⊨ coefficientFormula n a) ≡ Entry a b n
coefficientFormula-reading n a b = unary-reading coefficientSchema (a ∷ n ∷ []) b

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)))) where

  module Names = Forcing.Names.WithEquality 𝒮 reflect realize

  union : S → S
  union n = ℩ (unite n)

  union-reading : (n a : S) → (a ∈ˢ union n) ≡ (∃̄[ q ∶ S ] (q ∈ˢ n) ∧̃ (a ∈ˢ q))
  union-reading n a = ℩-spec (unite n) a

  entry-child-bound : (n a b : S) → ⟨ Entry a b n ⟩♯ → ⟨ a ∈ˢ union (union n) ⟩♯
  entry-child-bound n a b = rec¬¬ (a ∈ˢ union (union n))
    (λ { (q , hq , hp) → rec¬¬ (a ∈ˢ union (union n))
      (λ { (w , hw , ha , _) → subst ⟨_⟩♯ (sym (union-reading (union n) a))
        ∣ w , subst ⟨_⟩♯ (sym (union-reading n w)) ∣ q , hq , hw ∣¬¬ , ha ∣¬¬ }) (fst hp) })

  child-bound : (n a : S) → ⟨ Child n a ⟩♯ → ⟨ a ∈ˢ union (union n) ⟩♯
  child-bound n a = rec¬¬ (a ∈ˢ union (union n))
    (λ { (b , hab) → entry-child-bound n a b hab })

  entry-coefficient-bound : (n a b : S) → ⟨ Entry a b n ⟩♯ → ⟨ b ∈ˢ union (union n) ⟩♯
  entry-coefficient-bound n a b = rec¬¬ (b ∈ˢ union (union n))
    (λ { (q , hq , hp) → rec¬¬ (b ∈ˢ union (union n))
      (λ { (w , hw , pair) → subst ⟨_⟩♯ (sym (union-reading (union n) b))
        ∣ w , subst ⟨_⟩♯ (sym (union-reading n w)) ∣ q , hq , hw ∣¬¬ , fst (snd pair) ∣¬¬ })
      (fst (snd hp)) })

  range : S → S
  range n = ℩ (separate (union (union n)) (rangeFormula n))

  range-reading : (n b : S) → (b ∈ˢ range n) ≡ Range n b
  range-reading n b = ℩-spec (separate (union (union n)) (rangeFormula n)) b
    ∙ cong ((b ∈ˢ union (union n)) ∧̃_) (rangeFormula-reading n b)
    ∙ Ω♯≡ snd (λ h → rec¬¬ (b ∈ˢ union (union n))
      (λ { (a , entry) → entry-coefficient-bound n a b entry }) h , h)

  entry-range : (n a b : S) → ⟨ Entry a b n ⟩♯ → ⟨ b ∈ˢ range n ⟩♯
  entry-range n a b entry = subst ⟨_⟩♯ (sym (range-reading n b)) ∣ a , entry ∣¬¬

  children : S → S
  children n = ℩ (separate (union (union n)) (childFormula n))

  children-reading : (n a : S) → (a ∈ˢ children n) ≡ Child n a
  children-reading n a = ℩-spec (separate (union (union n)) (childFormula n)) a
    ∙ cong ((a ∈ˢ union (union n)) ∧̃_) (childFormula-reading n a)
    ∙ Ω♯≡ snd (λ h → child-bound n a h , h)

  entry-child : (n a b : S) → ⟨ Entry a b n ⟩♯ → ⟨ a ∈ˢ children n ⟩♯
  entry-child n a b h = subst ⟨_⟩♯ (sym (children-reading n a)) ∣ b , h ∣¬¬

  child-name : (B n a : S) → ⟨ Name B n ⟩♯ → ⟨ a ∈ˢ children n ⟩♯ → ⟨ Name B a ⟩♯
  child-name B n a hn ha = rec¬¬ (Name B a)
    (λ { (b , hab) → fst (Names.name-entry B n a b hn hab) })
    (subst ⟨_⟩♯ (children-reading n a) ha)

  coefficients : S → S → S → S
  coefficients B n a = ℩ (separate B (coefficientFormula n a))

  coefficients-reading : (B n a b : S)
    → (b ∈ˢ coefficients B n a) ≡ ((b ∈ˢ B) ∧̃ Entry a b n)
  coefficients-reading B n a b = ℩-spec (separate B (coefficientFormula n a)) b
    ∙ cong ((b ∈ˢ B) ∧̃_) (coefficientFormula-reading n a b)

  coefficients-bounded : (B n a : S) → ⟨ coefficients B n a ⊆ˢ B ⟩♯
  coefficients-bounded B n a b h = fst (subst ⟨_⟩♯ (coefficients-reading B n a b) h)

  module AtComplete (B : S) (L : Lattice B) (complete : CodedComplete B L) where

    weight : S → S → Pt B
    weight n a = CodedComplete.supᴮ complete (coefficients B n a) (coefficients-bounded B n a)

    weight-upper : (n a : S) (b : Pt B) → ⟨ Entry a (fst b) n ⟩♯ → ⟨ b ≤ᴮ weight n a ⟩♯
    weight-upper n a b h = CodedComplete.sup-ub complete
      (coefficients B n a) (coefficients-bounded B n a) b
      (subst ⟨_⟩♯ (sym (coefficients-reading B n a (fst b))) (snd b , h))

    weight-least : (n a : S) (u : Pt B)
      → ((b : Pt B) → ⟨ Entry a (fst b) n ⟩♯ → ⟨ b ≤ᴮ u ⟩♯) → ⟨ weight n a ≤ᴮ u ⟩♯
    weight-least n a u bounds = CodedComplete.sup-lub complete
      (coefficients B n a) (coefficients-bounded B n a) u
      (λ b hb → bounds b (snd (subst ⟨_⟩♯ (coefficients-reading B n a (fst b)) hb)))
