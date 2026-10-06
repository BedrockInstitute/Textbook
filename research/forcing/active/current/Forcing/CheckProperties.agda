{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CheckProperties {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _≐_; _∧̇_; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf )
open import Forcing.Coding 𝒮 using ( Entry; KPair; unary; unary-reading )
open import Forcing.CheckSyntax 𝒮 using ( Check; checkAt; child )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
import Forcing.CheckRecursion
import Forcing.PairProperties

open hPropView 𝒮
open At S id using ( _⊨_ )

CheckedEntry : S → S → S → S → hProp ℓ
CheckedEntry b x s c = (c ≈ˢ b) ⊓ (∃[ y ∶ S ] (y ∈ˢ x) ⊓ Check b y s)

Injective : S → S → hProp ℓ
Injective b x = ∀[ y ∶ S ] ∀[ t ∶ S ] (Check b x t ⊓ Check b y t) ⇒ (x ≈ˢ y)

private
  i₀ i₁ i₂ i₃ : Fin 4
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))

  injectiveSchema : Formula S 2
  injectiveSchema = ∀̇ (∀̇ ((checkAt i₃ i₂ i₀ ∧̇ checkAt i₃ i₁ i₀) ⇒̇ (var i₂ ≐ var i₁)))

injectiveFormula : S → Formula S 1
injectiveFormula b = unary injectiveSchema (b ∷ [])

injective-reading : (b x : S) → ((x ∷ []) ⊨ injectiveFormula b) ≡ Injective b x
injective-reading b x = unary-reading injectiveSchema (b ∷ []) x

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (induction : MembershipInduction)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v)))) where

  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 reflect realize extensional induction using ( member-in; member-out )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing pairing using ( ordered; ordered-pair )

  entry-out : (b x t s c : S) → ⟨ Check b x t ⟩ → ⟨ Entry s c t ⟩ → ⟨ CheckedEntry b x s c ⟩
  entry-out b x t s c checked = rec₁ ⟨ CheckedEntry b x s c ⟩isProp
    (λ { (p , hp , pair) → rec₁ ⟨ CheckedEntry b x s c ⟩isProp
      (λ { (y , hy , outputs) → rec₁ ⟨ CheckedEntry b x s c ⟩isProp
        (λ { (a , ha , pair′) → let e = Equality.kPair-injective p s c a b pair pair′
          in realize c b (snd e) , ∣ y , hy ,
            subst (λ v → ⟨ Check b y v ⟩) (sym (fst e)) ha ∣₁ }) outputs })
      (Recursion.member-out b x t p checked hp) })

  entry-in : (b x t s c : S) → ⟨ Check b x t ⟩ → ⟨ CheckedEntry b x s c ⟩ → ⟨ Entry s c t ⟩
  entry-in b x t s c checked (cb , children) = map₁
    (λ { (y , hy , hs) → Pairing.ordered s c ,
      Recursion.member-in b x t (Pairing.ordered s c) checked
        ∣ y , hy , ∣ s , hs , subst (λ v → ⟨ KPair (Pairing.ordered s c) s v ⟩)
          (reflect c b cb) (Pairing.ordered-pair s c) ∣₁ ∣₁ , Pairing.ordered-pair s c }) children

  entry-reading : (b x t s c : S) → ⟨ Check b x t ⟩ → Entry s c t ≡ CheckedEntry b x s c
  entry-reading b x t s c checked = ⇔toPath
    (entry-out b x t s c checked) (entry-in b x t s c checked)

  injective : (b x y t : S) → ⟨ Check b x t ⟩ → ⟨ Check b y t ⟩ → x ≡ y
  injective b x y t hx hy = reflect x y (all x y t (hx , hy))
    where
    step : (x : S) → ((z : S) → ⟨ z ∈ˢ x ⟩ → ⟨ Injective b z ⟩) → ⟨ Injective b x ⟩
    step x ih y t (hx , hy) = realize x y (extensional (λ z → ⇔toPath (forward z) (backward z)))
      where
      forward : (z : S) → ⟨ z ∈ˢ x ⟩ → ⟨ z ∈ˢ y ⟩
      forward z hz = rec₁ ⟨ z ∈ˢ y ⟩isProp (λ { (s , hs) → rec₁ ⟨ z ∈ˢ y ⟩isProp
        (λ { (w , hw , hs′) → subst (λ v → ⟨ v ∈ˢ y ⟩)
          (sym (reflect z w (ih z hz w s (hs , hs′)))) hw })
        (snd (entry-out b y t s b hy (entry-in b x t s b hx (realize b b refl , ∣ z , hz , hs ∣₁)))) })
        (child b x t z hx hz)

      backward : (z : S) → ⟨ z ∈ˢ y ⟩ → ⟨ z ∈ˢ x ⟩
      backward z hz = rec₁ ⟨ z ∈ˢ x ⟩isProp (λ { (s , hs) → rec₁ ⟨ z ∈ˢ x ⟩isProp
        (λ { (w , hw , hs′) → subst (λ v → ⟨ v ∈ˢ x ⟩)
          (reflect w z (ih w hw z s (hs′ , hs))) hw })
        (snd (entry-out b x t s b hx (entry-in b y t s b hy (realize b b refl , ∣ z , hz , hs ∣₁)))) })
        (child b y t z hy hz)

    all : (x : S) → ⟨ Injective b x ⟩
    all x = subst ⟨_⟩ (injective-reading b x)
      (induction (injectiveFormula b) (λ y ih → subst ⟨_⟩ (sym (injective-reading b y))
        (step y (λ z hz → subst ⟨_⟩ (injective-reading b z) (ih z hz)))) x)

  membership-reading : (b x y s t : S) → ⟨ Check b x s ⟩ → ⟨ Check b y t ⟩
    → Entry s b t ≡ (x ∈ˢ y)
  membership-reading b x y s t hs ht = ⇔toPath
    (λ entry → rec₁ ⟨ x ∈ˢ y ⟩isProp (λ { (z , hz , hs′) →
      subst (λ v → ⟨ v ∈ˢ y ⟩) (sym (injective b x z s hs hs′)) hz }) (snd (entry-out b y t s b ht entry)))
    (λ hx → entry-in b y t s b ht (realize b b refl , ∣ x , hx , hs ∣₁))
