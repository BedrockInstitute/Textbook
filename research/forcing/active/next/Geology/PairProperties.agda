{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.PairProperties {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
open import Forcing.FunctionSyntax 𝒮 using ( Injection )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.PairProperties
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

Small : S → S → Ω♯ (ℓ-suc ℓ)
Small δ B = ∃̄[ γ ∶ S ] ∃̄[ f ∶ S ] (γ ∈ˢ δ) ∧̃ Injection B γ f

SmallIn : S → S → S → Ω♯ (ℓ-suc ℓ)
SmallIn M δ B = ∃̄[ γ ∶ S ] ∃̄[ f ∶ S ] (f ∈ˢ M) ∧̃ ((γ ∈ˢ δ) ∧̃ Injection B γ f)

Bounded : S → S → Ω♯ (ℓ-suc ℓ)
Bounded θ A = ∃̄[ α ∶ S ] (α ∈ˢ θ) ∧̃ (A ⊆ˢ α)

Intersection : S → S → S → Ω♯ (ℓ-suc ℓ)
Intersection A C D = ∀̃[ x ∶ S ]
  ((x ∈ˢ D) ⇒̃ ((x ∈ˢ A) ∧̃ (x ∈ˢ C))) ∧̃ (((x ∈ˢ A) ∧̃ (x ∈ˢ C)) ⇒̃ (x ∈ˢ D))

Cover : S → S → S → Ω♯ (ℓ-suc ℓ)
Cover M δ θ = ∀̃[ A ∶ S ] Bounded θ A ⇒̃ (Small δ A
  ⇒̃ (∃̄[ C ∶ S ] (C ∈ˢ M) ∧̃ ((A ⊆ˢ C) ∧̃ SmallIn M δ C)))

Approximation : S → S → S → Ω♯ (ℓ-suc ℓ)
Approximation M δ θ = ∀̃[ A ∶ S ] Bounded θ A
  ⇒̃ ((∀̃[ C ∶ S ] (C ∈ˢ M) ⇒̃ (SmallIn M δ C ⇒̃ (∃̄[ D ∶ S ] (D ∈ˢ M) ∧̃ Intersection A C D)))
    ⇒̃ (A ∈ˢ M))

Starts : S → S → Ω♯ (ℓ-suc ℓ)
Starts p A = ∃̄[ x ∶ S ] ∃̄[ y ∶ S ] KPair p x y ∧̃ (x ∈ˢ A)

Restriction : S → S → S → Ω♯ (ℓ-suc ℓ)
Restriction F A G = ∀̃[ p ∶ S ]
  ((p ∈ˢ G) ⇒̃ ((p ∈ˢ F) ∧̃ Starts p A)) ∧̃ (((p ∈ˢ F) ∧̃ Starts p A) ⇒̃ (p ∈ˢ G))

IntersectionClosed : S → Ω♯ (ℓ-suc ℓ)
IntersectionClosed M = ∀̃[ A ∶ S ] ∀̃[ C ∶ S ] (A ∈ˢ M) ⇒̃ ((C ∈ˢ M)
  ⇒̃ (∃̄[ D ∶ S ] (D ∈ˢ M) ∧̃ Intersection A C D))

SmallAgreement : S → S → S → S → Ω♯ (ℓ-suc ℓ)
SmallAgreement M N δ θ = ∀̃[ A ∶ S ] Bounded θ A ⇒̃ ((A ∈ˢ M) ⇒̃ (Small δ A ⇒̃ (A ∈ˢ N)))

RestrictionClosed : S → Ω♯ (ℓ-suc ℓ)
RestrictionClosed M = ∀̃[ F ∶ S ] ∀̃[ A ∶ S ] (F ∈ˢ M) ⇒̃ ((A ∈ˢ M)
  ⇒̃ (∃̄[ G ∶ S ] (G ∈ˢ M) ∧̃ Restriction F A G))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Pairs = Forcing.PairProperties.WithEquality 𝒮 equality-reflects equality-realizes using ( kPair-injective )

  small-in : (M δ B : S) → ⟨ SmallIn M δ B ⟩♯ → ⟨ Small δ B ⟩♯
  small-in M δ B = map¬¬ (λ { (γ , rest) → γ , map¬¬ (λ { (f , _ , inside) → f , inside }) rest })

  module Restricted (C γ g A G : S) (injection : ⟨ Injection C γ g ⟩♯) (sub : ⟨ A ⊆ˢ C ⟩♯)
    (restricted : ⟨ Restriction g A G ⟩♯) where

    private
      relation = fst (fst injection)
      coverage = fst (snd (fst injection))
      functional = snd (snd (fst injection))
      injective = snd injection

    entry-out : (x y : S) → ⟨ Entry x y G ⟩♯ → ⟨ Entry x y g ⟩♯
    entry-out x y = map¬¬ (λ { (p , hp , pair) → p , fst (fst (restricted p) hp) , pair })

    entry-in : (x y : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ Entry x y g ⟩♯ → ⟨ Entry x y G ⟩♯
    entry-in x y hx = map¬¬ (λ { (p , hp , pair) →
      p , snd (restricted p) (hp , ∣ x , ∣ y , pair , hx ∣¬¬ ∣¬¬) , pair })

    injection-restricted : ⟨ Injection A γ G ⟩♯
    injection-restricted = ((typed , covered , functional-restricted) , injective-restricted)
      where
      typed : (p : S) → ⟨ p ∈ˢ G ⟩♯
        → ⟨ ∃̄[ x ∶ S ] ∃̄[ y ∶ S ] (x ∈ˢ A) ∧̃ ((y ∈ˢ γ) ∧̃ KPair p x y) ⟩♯
      typed p hp = rec¬¬ target
        (λ { (x , rest) → rec¬¬ target
          (λ { (y , pair , hx) → rec¬¬ target
            (λ { (x′ , rest′) → rec¬¬ target
              (λ { (y′ , hx′ , hy′ , pair′) →
                ∣ x , ∣ y , hx , subst (λ w → ⟨ w ∈ˢ γ ⟩♯)
                  (sym (snd (Pairs.kPair-injective p x y x′ y′ pair pair′))) hy′ , pair ∣¬¬ ∣¬¬ })
              rest′ })
            (relation p (fst inside)) })
          rest })
        (snd inside)
        where
        target = ∃̄[ x ∶ S ] ∃̄[ y ∶ S ] (x ∈ˢ A) ∧̃ ((y ∈ˢ γ) ∧̃ KPair p x y)
        inside = fst (restricted p) hp

      covered : (x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ ∃̄[ s ∶ S ] Entry x s G ⟩♯
      covered x hx = map¬¬ (λ { (s , entry) → s , entry-in x s hx entry }) (coverage x (sub x hx))

      functional-restricted : (x s t : S) → ⟨ Entry x s G ∧̃ Entry x t G ⟩♯ → ⟨ s ≈ˢ t ⟩♯
      functional-restricted x s t (es , et) = functional x s t (entry-out x s es , entry-out x t et)

      injective-restricted : (x y t : S) → ⟨ Entry x t G ∧̃ Entry y t G ⟩♯ → ⟨ x ≈ˢ y ⟩♯
      injective-restricted x y t (ex , ey) = injective x y t (entry-out x t ex , entry-out y t ey)

  small-from-cover : (M δ θ A : S) → ⟨ Cover M δ θ ⟩♯ → ⟨ RestrictionClosed M ⟩♯
    → ⟨ A ∈ˢ M ⟩♯ → ⟨ Bounded θ A ⟩♯ → ⟨ Small δ A ⟩♯ → ⟨ SmallIn M δ A ⟩♯
  small-from-cover M δ θ A cover closed hA bounded small = rec¬¬ target
    (λ { (C , hC , sub , smallC) → rec¬¬ target
      (λ { (γ , rest) → rec¬¬ target
        (λ { (g , hg , hγ , injection) → rec¬¬ target
          (λ { (G , hG , restricted) → ∣ γ , ∣ G , hG , hγ ,
            Restricted.injection-restricted C γ g A G injection sub restricted ∣¬¬ ∣¬¬ })
          (closed g A hg hA) })
        rest })
      smallC })
    (cover A bounded small)
    where
    target = SmallIn M δ A
