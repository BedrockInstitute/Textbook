{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Names {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∃̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec )
open import Forcing.Coding 𝒮 using ( KPair; Entry; kPairAt )
open import Forcing.AtomicLocality 𝒮 using ( ClosedNames )
open import Forcing.AtomicRegularity 𝒮 using ( WeightsIn )
import Forcing.PairProperties
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

SupportEntry : S → S → S → Ω♯ (ℓ-suc ℓ)
SupportEntry B A q = ∃̄[ a ∶ S ] ∃̄[ b ∶ S ] KPair q a b ∧̃ ((a ∈ˢ A) ∧̃ (b ∈ˢ B))

Support : S → S → Ω♯ (ℓ-suc ℓ)
Support B A = ∀̃[ t ∶ S ] (t ∈ˢ A) ⇒̃ (∀̃[ q ∶ S ] (q ∈ˢ t) ⇒̃ SupportEntry B A q)

Name : S → S → Ω♯ (ℓ-suc ℓ)
Name B t = ∃̄[ A ∶ S ] (t ∈ˢ A) ∧̃ Support B A

supportAt : ∀ {n} → Fin n → Fin n → Formula S n
supportAt B A = ∀̇∈ (var A) (∀̇∈ (var zero) (∃̇ (∃̇
  (kPairAt (suc (suc zero)) (suc zero) zero
  ∧̇ ((var (suc zero) ∈̇ var (suc (suc (suc (suc A)))))
  ∧̇ (var zero ∈̇ var (suc (suc (suc (suc B))))))))))

support-reading : ∀ {n} (B A : Fin n) (γ : Vec S n)
  → (γ ⊨ supportAt B A) ≡ Support (lookup B γ) (lookup A γ)
support-reading B A γ = refl

nameAt : ∀ {n} → Fin n → Fin n → Formula S n
nameAt B t = ∃̇ ((var (suc t) ∈̇ var zero) ∧̇ supportAt (suc B) zero)

name-reading : ∀ {n} (B t : Fin n) (γ : Vec S n)
  → (γ ⊨ nameAt B t) ≡ Name (lookup B γ) (lookup t γ)
name-reading B t γ = refl

CommonSupport : S → S → S → Ω♯ (ℓ-suc ℓ)
CommonSupport B s t = ∃̄[ A ∶ S ] (s ∈ˢ A) ∧̃ ((t ∈ˢ A) ∧̃ Support B A)

module WithEquality
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯) where

  module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  support-entry : (B A t a b : S) → ⟨ Support B A ⟩♯ → ⟨ t ∈ˢ A ⟩♯
    → ⟨ Entry a b t ⟩♯ → ⟨ (a ∈ˢ A) ∧̃ (b ∈ˢ B) ⟩♯
  support-entry B A t a b supported ht = rec¬¬ ((a ∈ˢ A) ∧̃ (b ∈ˢ B))
    (λ { (q , hq , hp) → rec¬¬ ((a ∈ˢ A) ∧̃ (b ∈ˢ B))
      (λ { (a′ , hb′) → rec¬¬ ((a ∈ˢ A) ∧̃ (b ∈ˢ B))
        (λ { (b′ , hp′ , ha′ , hb′) →
          let e = Equality.kPair-injective q a b a′ b′ hp hp′
          in subst (λ x → ⟨ x ∈ˢ A ⟩♯) (sym (fst e)) ha′ ,
             subst (λ x → ⟨ x ∈ˢ B ⟩♯) (sym (snd e)) hb′ }) hb′ }) (supported t ht q hq) })

  support-closed : (B A : S) → ⟨ Support B A ⟩♯ → ⟨ ClosedNames A ⟩♯
  support-closed B A supported t ht a b hab = fst (support-entry B A t a b supported ht hab)

  support-weights : (B A t : S) → ⟨ Support B A ⟩♯ → ⟨ t ∈ˢ A ⟩♯ → ⟨ WeightsIn B t ⟩♯
  support-weights B A t supported ht a b hab = snd (support-entry B A t a b supported ht hab)

  name-entry : (B t a b : S) → ⟨ Name B t ⟩♯ → ⟨ Entry a b t ⟩♯
    → ⟨ Name B a ∧̃ (b ∈ˢ B) ⟩♯
  name-entry B t a b ht hab = rec¬¬ (Name B a ∧̃ (b ∈ˢ B))
    (λ { (A , ht , supported) →
      let entry = support-entry B A t a b supported ht hab
      in ∣ A , fst entry , supported ∣¬¬ , snd entry }) ht

  name-weights : (B t : S) → ⟨ Name B t ⟩♯ → ⟨ WeightsIn B t ⟩♯
  name-weights B t ht a b hab = snd (name-entry B t a b ht hab)

  module WithOperations
    (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
    (unite : (a : S)
      → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)))) where

    module Pairing = Equality.WithPairing pairing using ( ordered; ordered-pair; unordered; unordered-pair; unordered-spec; module WithExtensionality )

    combine : S → S → S
    combine A D = ℩ (unite (Pairing.unordered A D))

    combine-reading : (A D x : S) → (x ∈ˢ combine A D) ≡ ((x ∈ˢ A) ∨̄ (x ∈ˢ D))
    combine-reading A D x = ℩-spec (unite (Pairing.unordered A D)) x ∙ Ω♯≡
      (rec¬¬ ((x ∈ˢ A) ∨̄ (x ∈ˢ D))
        (λ { (V , hV , hx) → map¬¬
          (λ { (inl h) → inl (subst (λ W → ⟨ x ∈ˢ W ⟩♯) (reflect V A h) hx)
             ; (inr h) → inr (subst (λ W → ⟨ x ∈ˢ W ⟩♯) (reflect V D h) hx) })
          (subst ⟨_⟩♯ (Pairing.unordered-spec A D V) hV) }))
      (map¬¬ (λ { (inl hx) → A , fst (Pairing.unordered-pair A D) , hx
                 ; (inr hx) → D , fst (snd (Pairing.unordered-pair A D)) , hx }))

    combine-left : (A D x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ x ∈ˢ combine A D ⟩♯
    combine-left A D x hx = subst ⟨_⟩♯ (sym (combine-reading A D x)) ∣ inl hx ∣¬¬

    combine-right : (A D x : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ x ∈ˢ combine A D ⟩♯
    combine-right A D x hx = subst ⟨_⟩♯ (sym (combine-reading A D x)) ∣ inr hx ∣¬¬

    combine-support : (B A D : S) → ⟨ Support B A ⟩♯ → ⟨ Support B D ⟩♯
      → ⟨ Support B (combine A D) ⟩♯
    combine-support B A D left right t ht q hq = rec¬¬ (SupportEntry B (combine A D) q)
      (λ { (inl htA) → map¬¬ (λ { (a , hb) → a , map¬¬
          (λ { (b , hp , ha , hb) → b , hp , combine-left A D a ha , hb }) hb }) (left t htA q hq)
         ; (inr htD) → map¬¬ (λ { (a , hb) → a , map¬¬
          (λ { (b , hp , ha , hb) → b , hp , combine-right A D a ha , hb }) hb }) (right t htD q hq) })
      (subst ⟨_⟩♯ (combine-reading A D t) ht)

    common-support : (B s t : S) → ⟨ Name B s ⟩♯ → ⟨ Name B t ⟩♯ → ⟨ CommonSupport B s t ⟩♯
    common-support B s t hs ht = rec¬¬ (CommonSupport B s t)
      (λ { (A , hs , hA) → map¬¬ (λ { (D , ht , hD) → combine A D ,
        combine-left A D s hs , combine-right A D t ht , combine-support B A D hA hD }) ht }) hs

    name-empty : (B e : S) → ((q : S) → ⟨ q ∈ˢ e ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) → ⟨ Name B e ⟩♯
    name-empty B e empty = ∣ Pairing.unordered e e , fst singleton ,
      (λ t ht q hq → rec¬¬ (SupportEntry B (Pairing.unordered e e) q)
        (λ { (inl h) → ⊥*-rec (empty q (subst (λ x → ⟨ q ∈ˢ x ⟩♯) (reflect t e h) hq))
           ; (inr h) → ⊥*-rec (empty q (subst (λ x → ⟨ q ∈ˢ x ⟩♯) (reflect t e h) hq)) })
        (subst ⟨_⟩♯ (Pairing.unordered-spec e e t) ht)) ∣¬¬
      where
      singleton = Pairing.unordered-pair e e
