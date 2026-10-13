{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Products {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∀̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( KPair; kPairAt; unary; unary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( Triple )
import Forcing.PairProperties
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Product : S → S → S → Ω♯ (ℓ-suc ℓ)
Product a b q = ∃̄[ u ∶ S ] (u ∈ˢ a) ∧̃ (∃̄[ v ∶ S ] (v ∈ˢ b) ∧̃ KPair q u v)

productAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
productAt a b q = ∃̇∈ (var a) (∃̇∈ (var (suc b))
  (kPairAt (suc (suc q)) (suc zero) zero))

product-reading : ∀ {n} (a b q : Fin n) (γ : Vec S n)
  → (γ ⊨ productAt a b q) ≡ Product (lookup a γ) (lookup b γ) (lookup q γ)
product-reading a b q γ = refl

Cartesian : S → S → S → Ω♯ (ℓ-suc ℓ)
Cartesian a b P = ∀̃[ q ∶ S ]
  (((q ∈ˢ P) ⇒̃ Product a b q) ∧̃ (Product a b q ⇒̃ (q ∈ˢ P)))

cartesianAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
cartesianAt a b P = ∀̇
  (((var zero ∈̇ var (suc P)) ⇒̇ productAt (suc a) (suc b) zero)
    ∧̇ (productAt (suc a) (suc b) zero ⇒̇ (var zero ∈̇ var (suc P))))

cartesian-at-reading : ∀ {n} (a b P : Fin n) (γ : Vec S n)
  → (γ ⊨ cartesianAt a b P) ≡ Cartesian (lookup a γ) (lookup b γ) (lookup P γ)
cartesian-at-reading a b P γ = refl

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  product-constant-reading : ∀ {n} (a b q : Fin n) (γ : Vec S n)
    → At._⊨_ K ι γ (productAt a b q) ≡ Product (lookup a γ) (lookup b γ) (lookup q γ)
  product-constant-reading a b q γ = refl

  cartesian-constant-reading : ∀ {n} (a b P : Fin n) (γ : Vec S n)
    → At._⊨_ K ι γ (cartesianAt a b P) ≡ Cartesian (lookup a γ) (lookup b γ) (lookup P γ)
  cartesian-constant-reading a b P γ = refl

productFormula : (a b : S) → Formula S 1
productFormula a b = unary (productAt (suc (suc zero)) (suc zero) zero) (b ∷ a ∷ [])

productFormula-reading : (a b q : S)
  → ((q ∷ []) ⊨ productFormula a b) ≡ Product a b q
productFormula-reading a b q = unary-reading
  (productAt (suc (suc zero)) (suc zero) zero) (b ∷ a ∷ []) q

TripleCarrier : S → S → S → Ω♯ (ℓ-suc ℓ)
TripleCarrier B A X = ∀̃[ q ∶ S ] ((q ∈ˢ X) ⇒̃
  (∃̄[ p ∶ S ] ∃̄[ s ∶ S ] ∃̄[ t ∶ S ] (p ∈ˢ B) ∧̃ ((s ∈ˢ A) ∧̃ ((t ∈ˢ A) ∧̃ Triple q p s t))))
  ∧̃ ((∃̄[ p ∶ S ] ∃̄[ s ∶ S ] ∃̄[ t ∶ S ] (p ∈ˢ B) ∧̃ ((s ∈ˢ A) ∧̃ ((t ∈ˢ A) ∧̃ Triple q p s t)))
    ⇒̃ (q ∈ˢ X))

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
  module Pairing = Equality.WithPairing pairing using ( ordered; ordered-pair; triple; triple-spec; unordered; unordered-pair; unordered-singleton; unordered-spec; module WithExtensionality )
  open Pairing using ( unordered; unordered-pair )

  bound : S → S → S
  bound a b = ℩ (unite (unordered a b))

  bound-left : (a b x : S) → ⟨ x ∈ˢ a ⟩♯ → ⟨ x ∈ˢ bound a b ⟩♯
  bound-left a b x hx = subst ⟨_⟩♯ (sym (℩-spec (unite (unordered a b)) x))
    ∣ a , fst (unordered-pair a b) , hx ∣¬¬

  bound-right : (a b x : S) → ⟨ x ∈ˢ b ⟩♯ → ⟨ x ∈ˢ bound a b ⟩♯
  bound-right a b x hx = subst ⟨_⟩♯ (sym (℩-spec (unite (unordered a b)) x))
    ∣ b , fst (snd (unordered-pair a b)) , hx ∣¬¬

  pair-bound : S → S
  pair-bound a = ℩ (power (℩ (power a)))

  kPair-bounded : (a q u v : S) → ⟨ u ∈ˢ a ⟩♯ → ⟨ v ∈ˢ a ⟩♯ → ⟨ KPair q u v ⟩♯
    → ⟨ q ∈ˢ pair-bound a ⟩♯
  kPair-bounded a q u v hu hv h = subst ⟨_⟩♯ (sym (℩-spec (power (℩ (power a))) q))
    (λ w hw → subst ⟨_⟩♯ (sym (℩-spec (power a) w))
      (λ x hx → rec¬¬ (x ∈ˢ a)
        (λ { (inl hs) → subst (λ z → ⟨ z ∈ˢ a ⟩♯) (sym (reflect x u (snd hs x hx))) hu
           ; (inr hp) → rec¬¬ (x ∈ˢ a)
             (λ { (inl xu) → subst (λ z → ⟨ z ∈ˢ a ⟩♯) (sym (reflect x u xu)) hu
                ; (inr xv) → subst (λ z → ⟨ z ∈ˢ a ⟩♯) (sym (reflect x v xv)) hv })
             (snd (snd hp) x hx) }) (snd (snd h) w hw)))

  product-bounded : (a b q : S) → ⟨ Product a b q ⟩♯ → ⟨ q ∈ˢ pair-bound (bound a b) ⟩♯
  product-bounded a b q = rec¬¬ (q ∈ˢ pair-bound (bound a b))
    (λ { (u , hu , hv) → rec¬¬ (q ∈ˢ pair-bound (bound a b))
      (λ { (v , hv , hq) → kPair-bounded (bound a b) q u v
        (bound-left a b u hu) (bound-right a b v hv) hq }) hv })

  cartesian : S → S → S
  cartesian a b = ℩ (separate (pair-bound (bound a b)) (productFormula a b))

  cartesian-reading : (a b q : S) → (q ∈ˢ cartesian a b) ≡ Product a b q
  cartesian-reading a b q = ℩-spec (separate (pair-bound (bound a b)) (productFormula a b)) q
    ∙ cong ((q ∈ˢ pair-bound (bound a b)) ∧̃_) (productFormula-reading a b q)
    ∙ Ω♯≡ snd (λ h → product-bounded a b q h , h)

  cartesian-law : (a b : S) → ⟨ Cartesian a b (cartesian a b) ⟩♯
  cartesian-law a b q = subst ⟨_⟩♯ (cartesian-reading a b q) , subst ⟨_⟩♯ (sym (cartesian-reading a b q))

  cartesian-components : (a b q u v : S) → ⟨ KPair q u v ⟩♯ → ⟨ q ∈ˢ cartesian a b ⟩♯
    → ⟨ (u ∈ˢ a) ∧̃ (v ∈ˢ b) ⟩♯
  cartesian-components a b q u v pair member = rec¬¬ ((u ∈ˢ a) ∧̃ (v ∈ˢ b))
    (λ { (x , hx , values) → rec¬¬ ((u ∈ˢ a) ∧̃ (v ∈ˢ b))
      (λ { (y , hy , pairXY) →
        let equal = Equality.kPair-injective q u v x y pair pairXY
        in subst (λ z → ⟨ z ∈ˢ a ⟩♯) (sym (fst equal)) hx ,
           subst (λ z → ⟨ z ∈ˢ b ⟩♯) (sym (snd equal)) hy }) values })
    (subst ⟨_⟩♯ (cartesian-reading a b q) member)

  tripleCarrier : S → S → S
  tripleCarrier B A = cartesian B (cartesian A A)

  tripleCarrier-reading : (B A q : S)
    → (q ∈ˢ tripleCarrier B A)
      ≡ (∃̄[ p ∶ S ] ∃̄[ s ∶ S ] ∃̄[ t ∶ S ]
        (p ∈ˢ B) ∧̃ ((s ∈ˢ A) ∧̃ ((t ∈ˢ A) ∧̃ Triple q p s t)))
  tripleCarrier-reading B A q = cartesian-reading B (cartesian A A) q ∙ Ω♯≡ forward backward
    where
    Target : Ω♯ (ℓ-suc ℓ)
    Target = ∃̄[ p ∶ S ] ∃̄[ s ∶ S ] ∃̄[ t ∶ S ]
      (p ∈ˢ B) ∧̃ ((s ∈ˢ A) ∧̃ ((t ∈ˢ A) ∧̃ Triple q p s t))

    forward : ⟨ Product B (cartesian A A) q ⟩♯ → ⟨ Target ⟩♯
    forward = rec¬¬ (Target) (λ { (p , hp , hw) →
      rec¬¬ (Target) (λ { (w , hw , hq) →
        rec¬¬ (Target) (λ { (s , hs , ht) →
          map¬¬ (λ { (t , ht , hst) → p , ∣ s , ∣ t , hp , hs , ht , ∣ w , hst , hq ∣¬¬ ∣¬¬ ∣¬¬ }) ht })
          (subst ⟨_⟩♯ (cartesian-reading A A w) hw) }) hw })

    backward : ⟨ Target ⟩♯ → ⟨ Product B (cartesian A A) q ⟩♯
    backward = rec¬¬ (Product B (cartesian A A) q) (λ { (p , hs) →
      rec¬¬ (Product B (cartesian A A) q) (λ { (s , ht) →
        rec¬¬ (Product B (cartesian A A) q) (λ { (t , hp , hs , ht , hq) →
          map¬¬ (λ { (w , hst , hpw) → p , hp , ∣ w ,
            subst ⟨_⟩♯ (sym (cartesian-reading A A w)) ∣ s , hs , ∣ t , ht , hst ∣¬¬ ∣¬¬ , hpw ∣¬¬ }) hq }) ht }) hs })

  tripleCarrier-in : (B A q p s t : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ s ∈ˢ A ⟩♯ → ⟨ t ∈ˢ A ⟩♯
    → ⟨ Triple q p s t ⟩♯ → ⟨ q ∈ˢ tripleCarrier B A ⟩♯
  tripleCarrier-in B A q p s t hp hs ht hq = subst ⟨_⟩♯ (sym (tripleCarrier-reading B A q))
    ∣ p , ∣ s , ∣ t , hp , hs , ht , hq ∣¬¬ ∣¬¬ ∣¬¬

  tripleCarrier-components : (B A q p s t : S) → ⟨ Triple q p s t ⟩♯
    → ⟨ q ∈ˢ tripleCarrier B A ⟩♯ → ⟨ (p ∈ˢ B) ∧̃ ((s ∈ˢ A) ∧̃ (t ∈ˢ A)) ⟩♯
  tripleCarrier-components B A q p s t hq hx = rec¬¬ Target
    (λ { (p′ , hs) → rec¬¬ Target (λ { (s′ , ht) → rec¬¬ Target
      (λ { (t′ , hp′ , hs′ , ht′ , hq′) →
        let e = Equality.triple-injective q p s t p′ s′ t′ hq hq′
        in subst (λ a → ⟨ a ∈ˢ B ⟩♯) (sym (fst e)) hp′ ,
           subst (λ a → ⟨ a ∈ˢ A ⟩♯) (sym (fst (snd e))) hs′ ,
           subst (λ a → ⟨ a ∈ˢ A ⟩♯) (sym (snd (snd e))) ht′ }) ht }) hs })
    (subst ⟨_⟩♯ (tripleCarrier-reading B A q) hx)
    where
    Target : Ω♯ (ℓ-suc ℓ)
    Target = (p ∈ˢ B) ∧̃ ((s ∈ˢ A) ∧̃ (t ∈ˢ A))
