{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NamePairs {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _∨̇_; _⇒̇_; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( KPair; Entry; kPairAt )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Products 𝒮 using ( Product )
import Forcing.Products
import Forcing.Names
import Forcing.NameConstruction
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

PairMembers : (B a b q : S) → Ω♯ (ℓ-suc ℓ)
PairMembers B a b q = ∃̄[ p ∶ S ] (p ∈ˢ B) ∧̃ (KPair q a p ∨̄ KPair q b p)

pairMembersAt : ∀ {n} → (B a b q : Fin n) → Formula S n
pairMembersAt B a b q = ∃̇ ((var zero ∈̇ var (suc B)) ∧̇
  (kPairAt (suc q) (suc a) zero ∨̇ kPairAt (suc q) (suc b) zero))

PairName : (B a b t : S) → Ω♯ (ℓ-suc ℓ)
PairName B a b t = ∀̃[ q ∶ S ] ((q ∈ˢ t) ⇒̃ PairMembers B a b q)
  ∧̃ (PairMembers B a b q ⇒̃ (q ∈ˢ t))

pairNameAt : ∀ {n} → (B a b t : Fin n) → Formula S n
pairNameAt B a b t = ∀̇ (((var zero ∈̇ var (suc t))
  ⇒̇ pairMembersAt (suc B) (suc a) (suc b) zero)
  ∧̇ (pairMembersAt (suc B) (suc a) (suc b) zero
    ⇒̇ (var zero ∈̇ var (suc t))))

pair-name-reading : ∀ {n} (B a b t : Fin n) (γ : Vec S n)
  → (γ ⊨ pairNameAt B a b t)
    ≡ PairName (lookup B γ) (lookup a γ) (lookup b γ) (lookup t γ)
pair-name-reading B a b t γ = Ω♯≡ (λ h → h) (λ h → h)

OrderedName : (B a b t : S) → Ω♯ (ℓ-suc ℓ)
OrderedName B a b t = ∃̄[ s ∶ S ] ∃̄[ v ∶ S ] PairName B a a s
  ∧̃ (PairName B a b v ∧̃ PairName B s v t)

orderedNameAt : ∀ {n} → (B a b t : Fin n) → Formula S n
orderedNameAt B a b t = ∃̇ (∃̇
  (pairNameAt (suc (suc B)) (suc (suc a)) (suc (suc a)) (suc zero)
  ∧̇ (pairNameAt (suc (suc B)) (suc (suc a)) (suc (suc b)) zero
  ∧̇ pairNameAt (suc (suc B)) (suc zero) zero (suc (suc t)))))

ordered-name-reading : ∀ {n} (B a b t : Fin n) (γ : Vec S n)
  → (γ ⊨ orderedNameAt B a b t)
    ≡ OrderedName (lookup B γ) (lookup a γ) (lookup b γ) (lookup t γ)
ordered-name-reading B a b t γ = Ω♯≡ (λ h → h) (λ h → h)

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize pairing separate unite power using ( cartesian; cartesian-reading; module Equality; module Pairing )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( module WithOperations )
  private module Supports = Names.WithOperations pairing unite using ( common-support )
  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 reflect realize pairing separate unite power using ( name-bounded )

  pairRoot : (B a b : S) → S
  pairRoot B a b = Products.cartesian (Products.Pairing.unordered a b) B

  pair-root-reading : (B a b q : S) → (q ∈ˢ pairRoot B a b) ≡ PairMembers B a b q
  pair-root-reading B a b q = Products.cartesian-reading (Products.Pairing.unordered a b) B q
    ∙ Ω♯≡ forward backward
    where
    forward : ⟨ Product (Products.Pairing.unordered a b) B q ⟩♯ → ⟨ PairMembers B a b q ⟩♯
    forward = rec¬¬ (PairMembers B a b q)
      (λ { (s , hs , hp) → rec¬¬ (PairMembers B a b q)
        (λ { (p , hp , pair) → map¬¬
          (λ { (inl equal) → p , hp , ∣ inl
              (subst (λ v → ⟨ KPair q v p ⟩♯) (reflect s a equal) pair) ∣¬¬
             ; (inr equal) → p , hp , ∣ inr
              (subst (λ v → ⟨ KPair q v p ⟩♯) (reflect s b equal) pair) ∣¬¬ })
          (subst ⟨_⟩♯ (Products.Pairing.unordered-spec a b s) hs) }) hp })

    backward : ⟨ PairMembers B a b q ⟩♯ → ⟨ Product (Products.Pairing.unordered a b) B q ⟩♯
    backward = rec¬¬ (Product (Products.Pairing.unordered a b) B q)
      (λ { (p , hp , pair) → map¬¬
        (λ { (inl h) → a , fst (Products.Pairing.unordered-pair a b) , ∣ p , hp , h ∣¬¬
           ; (inr h) → b , fst (snd (Products.Pairing.unordered-pair a b)) , ∣ p , hp , h ∣¬¬ }) pair })

  pair-root-spec : (B a b : S) → ⟨ PairName B a b (pairRoot B a b) ⟩♯
  pair-root-spec B a b q = subst ⟨_⟩♯ (pair-root-reading B a b q) ,
    subst ⟨_⟩♯ (sym (pair-root-reading B a b q))

  pair-root-entry : (B a b s p : S)
    → Entry s p (pairRoot B a b) ≡ ((p ∈ˢ B) ∧̃ ((s ≈ˢ a) ∨̄ (s ≈ˢ b)))
  pair-root-entry B a b s p = Ω♯≡ forward backward
    where
    target = (p ∈ˢ B) ∧̃ ((s ≈ˢ a) ∨̄ (s ≈ˢ b))

    forward : ⟨ Entry s p (pairRoot B a b) ⟩♯ → ⟨ target ⟩♯
    forward = rec¬¬ target
      (λ { (q , hq , pair) → rec¬¬ target
        (λ { (r , hr , h) → rec¬¬ target
          (λ { (inl ha) →
            let equal = Products.Equality.kPair-injective q s p a r pair ha
            in subst (λ v → ⟨ v ∈ˢ B ⟩♯) (sym (snd equal)) hr ,
              ∣ inl (realize s a (fst equal)) ∣¬¬
             ; (inr hb) →
            let equal = Products.Equality.kPair-injective q s p b r pair hb
            in subst (λ v → ⟨ v ∈ˢ B ⟩♯) (sym (snd equal)) hr ,
              ∣ inr (realize s b (fst equal)) ∣¬¬ }) h })
        (subst ⟨_⟩♯ (pair-root-reading B a b q) hq) })

    backward : ⟨ target ⟩♯ → ⟨ Entry s p (pairRoot B a b) ⟩♯
    backward (hp , h) = ∣ Products.Pairing.ordered s p ,
      subst ⟨_⟩♯ (sym (pair-root-reading B a b (Products.Pairing.ordered s p)))
        ∣ p , hp , map¬¬
          (λ { (inl ha) → inl (subst (λ v → ⟨ KPair (Products.Pairing.ordered s p) v p ⟩♯)
              (reflect s a ha) (Products.Pairing.ordered-pair s p))
             ; (inr hb) → inr (subst (λ v → ⟨ KPair (Products.Pairing.ordered s p) v p ⟩♯)
              (reflect s b hb) (Products.Pairing.ordered-pair s p)) }) h ∣¬¬ ,
      Products.Pairing.ordered-pair s p ∣¬¬

  pair-root-name : (B a b : S) → ⟨ Name B a ⟩♯ → ⟨ Name B b ⟩♯ → ⟨ Name B (pairRoot B a b) ⟩♯
  pair-root-name B a b ha hb = rec¬¬ (Name B (pairRoot B a b))
    (λ { (A , haA , hbA , supported) → Construction.name-bounded A B (pairRoot B a b) supported
      (λ q hq → rec¬¬ (Product A B q)
        (λ { (p , hp , pair) → map¬¬
          (λ { (inl h) → a , haA , ∣ p , hp , h ∣¬¬
             ; (inr h) → b , hbA , ∣ p , hp , h ∣¬¬ }) pair })
        (subst ⟨_⟩♯ (pair-root-reading B a b q) hq)) }) (Supports.common-support B a b ha hb)

  orderedRoot : (B a b : S) → S
  orderedRoot B a b = pairRoot B (pairRoot B a a) (pairRoot B a b)

  ordered-root-spec : (B a b : S) → ⟨ OrderedName B a b (orderedRoot B a b) ⟩♯
  ordered-root-spec B a b = ∣ pairRoot B a a , ∣ pairRoot B a b ,
    pair-root-spec B a a , pair-root-spec B a b , pair-root-spec B (pairRoot B a a) (pairRoot B a b) ∣¬¬ ∣¬¬

  ordered-root-name : (B a b : S) → ⟨ Name B a ⟩♯ → ⟨ Name B b ⟩♯
    → ⟨ Name B (orderedRoot B a b) ⟩♯
  ordered-root-name B a b ha hb = pair-root-name B (pairRoot B a a) (pairRoot B a b)
    (pair-root-name B a a ha ha) (pair-root-name B a b ha hb)
