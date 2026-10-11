{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CollectionWitnesses {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf
  using ( null∥∥♯; ⟨_⟩♯; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; Term; con; var; _∧̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( KPair; kPairAt; unary; unary-reading; instantiate; instantiate-reading; Fits )
open import Forcing.Names 𝒮 using ( Name; nameAt )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.NameFamilies 𝒮 using ( FamilySupport )
import Forcing.Products
import Forcing.Names
import Forcing.NameFamilies
import Forcing.FormulaCode

open import Forcing.ClassicalSheaf using ( byCases♯ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

private
  i₀ i₁ i₂ i₃ : ∀ {n} → Fin (4 + n)
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))

  nameFormula : S → Formula S 1
  nameFormula B = unary (nameAt (suc zero) zero) (B ∷ [])

  name-formula-reading : (B t : S) → ((t ∷ []) ⊨ nameFormula B) ≡ Name B t
  name-formula-reading B t = unary-reading (nameAt (suc zero) zero) (B ∷ []) t

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̃ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (collect : HasCollection) where

  module Products = Forcing.Products.WithOperations 𝒮 reflect realize pairing separate unite power using ( cartesian; cartesian-reading; module Pairing; module Equality )
  private module Supports = Forcing.Names.WithEquality.WithOperations 𝒮 reflect realize pairing unite using ( name-empty )
  private module Families = Forcing.NameFamilies.WithOperations 𝒮 separate unite collect using ( family-support )

  module AtParameters (B R z : S) where

    private
      e : S
      e = ℩ (separate B ⊥̇)

      empty : (q : S) → ⟨ q ∈ˢ e ⟩♯ → ⟨ ⊥̃ ⟩♯
      empty q member = snd (subst ⟨_⟩♯ (℩-spec (separate B ⊥̇) q) member)

      empty-name : ⟨ Name B e ⟩♯
      empty-name = Supports.name-empty B e empty

    module WithConstants {κ} (K : Type κ) (ι : K → S) where

      module Compiled = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z K ι

      module AtFormula {n} (φ : Formula K (2 + n)) (η : Vec S n) where

        private
          forceParameters : ∀ {m} → Fin m → Fin m → Fin m → Fin (6 + n) → Term S m
          forceParameters v a p zero = var p
          forceParameters v a p (suc zero) = con z
          forceParameters v a p (suc (suc zero)) = con R
          forceParameters v a p (suc (suc (suc zero))) = con B
          forceParameters v a p (suc (suc (suc (suc zero)))) = var v
          forceParameters v a p (suc (suc (suc (suc (suc zero))))) = var a
          forceParameters v a p (suc (suc (suc (suc (suc (suc i)))))) = con (lookup i η)

          force-fits : ∀ {m} (v a p : Fin m) (γ : Vec S m)
            → Fits (forceParameters v a p) γ
              (lookup p γ ∷ z ∷ R ∷ B ∷ lookup v γ ∷ lookup a γ ∷ η)
          force-fits v a p γ zero = refl
          force-fits v a p γ (suc zero) = refl
          force-fits v a p γ (suc (suc zero)) = refl
          force-fits v a p γ (suc (suc (suc zero))) = refl
          force-fits v a p γ (suc (suc (suc (suc zero)))) = refl
          force-fits v a p γ (suc (suc (suc (suc (suc zero))))) = refl
          force-fits v a p γ (suc (suc (suc (suc (suc (suc i)))))) = refl

          forceFormula : ∀ {m} → Fin m → Fin m → Fin m → Formula S m
          forceFormula v a p = instantiate (forceParameters v a p) (Compiled.forceCode φ)

          opaque
           force-formula-reading : ∀ {m} (v a p : Fin m) (γ : Vec S m)
             → (γ ⊨ forceFormula v a p)
               ≡ Compiled.Forces φ (lookup v γ ∷ lookup a γ ∷ η) (lookup p γ)
           force-formula-reading v a p γ = instantiate-reading (forceParameters v a p)
             (Compiled.forceCode φ) γ
             (lookup p γ ∷ z ∷ R ∷ B ∷ lookup v γ ∷ lookup a γ ∷ η) (force-fits v a p γ)
             ∙ Compiled.code-reading φ (lookup v γ ∷ lookup a γ ∷ η) (lookup p γ)

          namedParameters : ∀ {m} → Fin m → Fin 2 → Term S m
          namedParameters v zero = var v
          namedParameters v (suc zero) = con B

          namedFormula : ∀ {m} → Fin m → Formula S m
          namedFormula v = instantiate (namedParameters v) (nameAt (suc zero) zero)

          named-reading : ∀ {m} (v : Fin m) (γ : Vec S m)
            → (γ ⊨ namedFormula v) ≡ Name B (lookup v γ)
          named-reading v γ = instantiate-reading (namedParameters v) (nameAt (suc zero) zero)
            γ (lookup v γ ∷ B ∷ []) (λ { zero → refl ; (suc zero) → refl })

        Witness : S → S → Ω♯⁺ ℓ
        Witness k v = ∃̃[ a ∶ S ] ∃̃[ p ∶ S ] KPair k a p ∧̃ (Name B v ∧̃
          (∀̃[ w ∶ S ] Name B w ⇒̃ (Compiled.Forces φ (w ∷ a ∷ η) p
            ⇒̃ Compiled.Forces φ (v ∷ a ∷ η) p)))

        witnessFormula : Formula S 2
        witnessFormula = ∃̇ (∃̇ (kPairAt i₃ i₁ i₀ ∧̇ (namedFormula i₂
          ∧̇ (∀̇ (namedFormula zero ⇒̇ (forceFormula zero (suc i₁) (suc i₀)
            ⇒̇ forceFormula (suc i₂) (suc i₁) (suc i₀)))))))

        witness-reading : (k v : S) → ((v ∷ k ∷ []) ⊨ witnessFormula) ≡ Witness k v
        witness-reading k v = cong (λ P → ∃̃[ a ∶ S ] ∃̃[ p ∶ S ] KPair k a p ∧̃ P a p)
          (funExt (λ a → funExt (λ p → cong₂ _∧̃_
            (named-reading i₂ (p ∷ a ∷ v ∷ k ∷ []))
            (cong (λ Q → ∀̃[ w ∶ S ] Q w)
              (funExt (λ w → cong₂ _⇒̃_ (named-reading zero (w ∷ p ∷ a ∷ v ∷ k ∷ []))
                (cong₂ _⇒̃_ (force-formula-reading zero (suc i₁) (suc i₀) (w ∷ p ∷ a ∷ v ∷ k ∷ []))
                  (force-formula-reading (suc i₂) (suc i₁) (suc i₀) (w ∷ p ∷ a ∷ v ∷ k ∷ [])))))))))

        witness-total : (nr : NullResizing ℓ) (A k : S)
          → ⟨ k ∈ˢ Products.cartesian A B ⟩♯ → ⟨ ∃̃[ v ∶ S ] ((v ∷ k ∷ []) ⊨ witnessFormula) ⟩♯
        witness-total nr A k member = rec♯ ∥ _ ∥♯ₚ[ ℓ ] (null∥∥♯ _)
          (λ { (a , ha , hp) → rec♯ ∥ _ ∥♯ₚ[ ℓ ] (null∥∥♯ _)
            (λ { (p , hp , pair) → choose a p pair }) hp })
          (subst ⟨_⟩♯ (Products.cartesian-reading A B k) member)
          where
          choose : (a p : S) → ⟨ KPair k a p ⟩♯
            → ⟨ ∃̃[ v ∶ S ] ((v ∷ k ∷ []) ⊨ witnessFormula) ⟩♯
          choose a p pair = byCases♯ nr (∃̃[ v ∶ S ] Name B v ∧̃ Compiled.Forces φ (v ∷ a ∷ η) p) (∃̃[ v ∶ S ] ((v ∷ k ∷ []) ⊨ witnessFormula))
            (λ found → map♯ (λ { (v , hv , body) → v , subst ⟨_⟩♯
              (sym (witness-reading k v)) ∣ a , ∣ p , pair , hv , (λ w hw forced → body) ∣♯ ∣♯ }) found)
            λ absent → ∣ e , subst ⟨_⟩♯ (sym (witness-reading k e))
              ∣ a , ∣ p , pair , empty-name ,
                (λ w hw forced → ⊥*-rec (absent ∣ w , hw , forced ∣♯)) ∣♯ ∣♯ ∣♯

        Pool : S → S → Ω♯⁺ ℓ
        Pool A F = (∀̃[ v ∶ S ] (v ∈ˢ F) ⇒̃ Name B v)
          ∧̃ (∀̃[ k ∶ S ] (k ∈ˢ Products.cartesian A B) ⇒̃
            (∃̃[ v ∶ S ] (v ∈ˢ F) ∧̃ Witness k v))

        pool-exists : (nr : NullResizing ℓ) (A : S) → ⟨ ∃̃[ F ∶ S ] Pool A F ⟩♯
        pool-exists nr A = map♯ build (collect (Products.cartesian A B) witnessFormula (witness-total nr A))
          where
          build : Σ[ T ∶ S ] ((k : S) → ⟨ k ∈ˢ Products.cartesian A B ⟩♯
            → ⟨ ∃̃[ v ∶ S ] (v ∈ˢ T) ∧̃ ((v ∷ k ∷ []) ⊨ witnessFormula) ⟩♯)
            → Σ[ F ∶ S ] ⟨ Pool A F ⟩♯
          build (T , collected) = F , names , covered
            where
            F : S
            F = ℩ (separate T (nameFormula B))

            member : (v : S) → (v ∈ˢ F) ≡ ((v ∈ˢ T) ∧̃ Name B v)
            member v = ℩-spec (separate T (nameFormula B)) v
              ∙ cong ((v ∈ˢ T) ∧̃_) (name-formula-reading B v)

            names : (v : S) → ⟨ v ∈ˢ F ⟩♯ → ⟨ Name B v ⟩♯
            names v hv = snd (subst ⟨_⟩♯ (member v) hv)

            covered : (k : S) → ⟨ k ∈ˢ Products.cartesian A B ⟩♯
              → ⟨ ∃̃[ v ∶ S ] (v ∈ˢ F) ∧̃ Witness k v ⟩♯
            covered k hk = map♯ (λ { (v , hv , body) →
              let witness = subst ⟨_⟩♯ (witness-reading k v) body
                  named = recΩ (Name B v) (λ { (a , found) → recΩ (Name B v)
                    (λ { (p , pair , name , selected) → name }) found }) witness
              in v , subst ⟨_⟩♯ (sym (member v)) (hv , named) , witness }) (collected k hk)

        supported-pool : (nr : NullResizing ℓ) (A : S) → ⟨ ∃̃[ F ∶ S ] Pool A F ∧̃ FamilySupport B F ⟩♯
        supported-pool nr A = map♯ (λ { (F , pool) → F , pool , Families.family-support B F (fst pool) })
          (pool-exists nr A)

        pool-witness : (A F : S) → ⟨ Pool A F ⟩♯ → (a p w : S)
          → ⟨ a ∈ˢ A ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Name B w ⟩♯
          → ⟨ Compiled.Forces φ (w ∷ a ∷ η) p ⟩♯
          → ⟨ ∃̃[ v ∶ S ] (v ∈ˢ F) ∧̃ (Name B v ∧̃ Compiled.Forces φ (v ∷ a ∷ η) p) ⟩♯
        pool-witness A F pool a p w ha hp hw forced = recΩ target
          (λ { (v , hv , witness) → recΩ target
            (λ { (a′ , found) → recΩ target
              (λ { (p′ , pair , named , selected) → finish v hv a′ p′ pair named selected }) found }) witness })
          (snd pool k (subst ⟨_⟩♯ (sym (Products.cartesian-reading A B k))
            ∣ a , ha , ∣ p , hp , Products.Pairing.ordered-pair a p ∣♯ ∣♯))
          where
          target : Ω♯⁺ ℓ
          target = ∃̃[ v ∶ S ] (v ∈ˢ F) ∧̃ (Name B v ∧̃ Compiled.Forces φ (v ∷ a ∷ η) p)
          k : S
          k = Products.Pairing.ordered a p

          finish : (v : S) → ⟨ v ∈ˢ F ⟩♯ → (a′ p′ : S) → ⟨ KPair k a′ p′ ⟩♯
            → ⟨ Name B v ⟩♯ → ((u : S) → ⟨ Name B u ⟩♯
              → ⟨ Compiled.Forces φ (u ∷ a′ ∷ η) p′ ⟩♯ → ⟨ Compiled.Forces φ (v ∷ a′ ∷ η) p′ ⟩♯)
            → ⟨ target ⟩♯
          finish v hv a′ p′ pair named selected = ∣ v , hv , named ,
            subst (λ q → ⟨ Compiled.Forces φ (v ∷ a ∷ η) q ⟩♯) (sym (snd identity))
              (subst (λ x → ⟨ Compiled.Forces φ (v ∷ x ∷ η) p′ ⟩♯) (sym (fst identity))
                (selected w hw (subst (λ q → ⟨ Compiled.Forces φ (w ∷ a′ ∷ η) q ⟩♯) (snd identity)
                  (subst (λ x → ⟨ Compiled.Forces φ (w ∷ x ∷ η) p ⟩♯) (fst identity) forced)))) ∣♯
            where
            identity : (a ≡ a′) × (p ≡ p′)
            identity = Products.Equality.kPair-injective k a p a′ p′ (Products.Pairing.ordered-pair a p) pair
