{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.Uniqueness {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Geology.PairProperties 𝒮
  using ( Small; SmallIn; Bounded; Intersection; Approximation; IntersectionClosed; SmallAgreement )
import Forcing.SetFunctions
import Geology.PairProperties
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( restrict )
  private module Pairs = Geology.PairProperties.FromZFC 𝒮 model describes using ( small-in )

  small-subset : (δ A C : S) → ⟨ A ⊆ˢ C ⟩♯ → ⟨ Small δ C ⟩♯ → ⟨ Small δ A ⟩♯
  small-subset δ A C sub = rec¬¬ target
    (λ { (γ , rest) → rec¬¬ target
      (λ { (f , hγ , injection) → map¬¬ (λ { (g , restricted) → γ , ∣ g , hγ , restricted ∣¬¬ })
        (Functions.restrict A C γ f sub injection) })
      rest })
    where
    target = Small δ A

  bounded-agreement : (M N δ θ : S) → ⟨ Approximation N δ θ ⟩♯
    → ⟨ IntersectionClosed M ⟩♯ → ⟨ IntersectionClosed N ⟩♯ → ⟨ θ ⊆ˢ N ⟩♯
    → ⟨ SmallAgreement M N δ θ ⟩♯ → ⟨ SmallAgreement N M δ θ ⟩♯
    → (A : S) → ⟨ Bounded θ A ⟩♯ → ⟨ A ∈ˢ M ⟩♯ → ⟨ A ∈ˢ N ⟩♯
  bounded-agreement M N δ θ approximation closedM closedN height forward backward A bounded hA =
    rec¬¬ (A ∈ˢ N)
      (λ { (α , hα , subA) → approximation A bounded (tests α hα subA) })
      bounded
    where
    tests : (α : S) → ⟨ α ∈ˢ θ ⟩♯ → ⟨ A ⊆ˢ α ⟩♯ → (C : S) → ⟨ C ∈ˢ N ⟩♯ → ⟨ SmallIn N δ C ⟩♯
      → ⟨ ∃̄[ D ∶ S ] (D ∈ˢ N) ∧̃ Intersection A C D ⟩♯
    tests α hα subA C hC smallC = rec¬¬ target
      (λ { (C′ , hC′ , cut) → rec¬¬ target
        (λ { (D , hD , meet) → ∣ D ,
          forward D (bounded-meet C′ D meet) hD (small-meet C′ cut D meet) ,
          exact C′ cut D meet ∣¬¬ })
        (closedM A C′ hA (backward C′ (bounded-cut C′ cut) hC′ (small-cut C′ cut)))
        })
      (closedN C α hC (height α hα))
      where
      target = ∃̄[ D ∶ S ] (D ∈ˢ N) ∧̃ Intersection A C D
      small = Pairs.small-in N δ C smallC

      sub-cut : (C′ : S) → ⟨ Intersection C α C′ ⟩♯ → ⟨ C′ ⊆ˢ C ⟩♯
      sub-cut C′ cut x hx = fst (fst (cut x) hx)

      bounded-cut : (C′ : S) → ⟨ Intersection C α C′ ⟩♯ → ⟨ Bounded θ C′ ⟩♯
      bounded-cut C′ cut = ∣ α , hα , (λ x hx → snd (fst (cut x) hx)) ∣¬¬

      small-cut : (C′ : S) → ⟨ Intersection C α C′ ⟩♯ → ⟨ Small δ C′ ⟩♯
      small-cut C′ cut = small-subset δ C′ C (sub-cut C′ cut) small

      bounded-meet : (C′ D : S) → ⟨ Intersection A C′ D ⟩♯ → ⟨ Bounded θ D ⟩♯
      bounded-meet C′ D meet = ∣ α , hα , (λ x hx → subA x (fst (fst (meet x) hx))) ∣¬¬

      small-meet : (C′ : S) → ⟨ Intersection C α C′ ⟩♯ → (D : S) → ⟨ Intersection A C′ D ⟩♯
        → ⟨ Small δ D ⟩♯
      small-meet C′ cut D meet = small-subset δ D C′ (λ x hx → snd (fst (meet x) hx)) (small-cut C′ cut)

      exact : (C′ : S) → ⟨ Intersection C α C′ ⟩♯ → (D : S) → ⟨ Intersection A C′ D ⟩♯
        → ⟨ Intersection A C D ⟩♯
      exact C′ cut D meet x = (λ hx → fst (fst (meet x) hx) , sub-cut C′ cut x (snd (fst (meet x) hx))) ,
        (λ { (inA , inC) → snd (meet x) (inA , snd (cut x) (inC , subA x inA)) })
