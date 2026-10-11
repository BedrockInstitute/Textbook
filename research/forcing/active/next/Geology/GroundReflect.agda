{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.GroundReflect {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf
  using ( isSheaf; ⟨_⟩♯; ∣_∣♯; map♯; recΩ; module Connectives )
open import FOL.Syntax using ( var; _∈̇_; ∀̇∈ )
open import FOL.LevyHierarchy using ( checkΔ₀ )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import FOL.ZFModel
import Forcing.Coding
import Geology.GroundTransfer

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module Transfers = Geology.GroundTransfer.FromZFC 𝒮 model sheafS nr using ( module AtGeneric )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯⁺ ℓ) (generic : Generic B R z U) where

    private module Transfer = Transfers.AtGeneric B R z order U generic using ( module Truth; module AtBase )
    open Transfer public using ( module Truth )

    𝒱 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)
    𝒱 = Transfer.Truth.structure

    module V = ZFStructure 𝒱 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
    module VC = Forcing.Coding 𝒱 using ( Entry; KPair; Singleton; Pair )
    open FOL.ZFModel 𝒱 using () renaming ( _⊆ˢ_ to _⊆ᵛ_ )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      private module Base = Transfer.AtBase b hb using ( transfer; module Ground )
      open Base public using ( transfer )
      module Ground = Base.Ground
      open Ground using ( embed )

      membership : (a : S) (v : V.S) → ⟨ v V.∈ˢ embed a ⟩♯ → ⟨ ∃̃[ c ∶ S ] (c ∈ˢ a) ∧̃ (embed c V.≈ˢ v) ⟩♯
      membership a v = subst ⟨_⟩♯ (Ground.membership-reading a v)

      ground-membership : (x y : S) → (embed x V.∈ˢ embed y) ≡ (x ∈ˢ y)
      ground-membership x y = transfer (var zero ∈̇ var (suc zero)) (checkΔ₀ _ tt) (x ∷ y ∷ [])

      kpair-transfer : (p x y : S) → VC.KPair (embed p) (embed x) (embed y) ≡ KPair p x y
      kpair-transfer p x y = transfer (kPairAt zero (suc zero) (suc (suc zero))) (checkΔ₀ _ tt) (p ∷ x ∷ y ∷ [])

      entry-transfer : (x y F : S) → VC.Entry (embed x) (embed y) (embed F) ≡ Entry x y F
      entry-transfer x y F = transfer (entryAt zero (suc zero) (suc (suc zero))) (checkΔ₀ _ tt) (x ∷ y ∷ F ∷ [])

      subset-transfer : (x y : S) → (embed x ⊆ᵛ embed y) ≡ (x ⊆ˢ y)
      subset-transfer x y = transfer (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc zero)))) (checkΔ₀ _ tt) (x ∷ y ∷ [])

      image-member : (x y : S) → ⟨ x ∈ˢ y ⟩♯ → ⟨ embed x V.∈ˢ embed y ⟩♯
      image-member x y = subst ⟨_⟩♯ (sym (ground-membership x y))

      private
        element : (a : S) (v : V.S) → ⟨ v V.∈ˢ embed a ⟩♯ → ⟨ ∃̃[ c ∶ S ] (embed c V.≈ˢ v) ⟩♯
        element a v hv = map♯ (λ { (c , _ , same) → c , same }) (membership a v hv)

      kpair-reflect : (p : S) (x y : V.S) → ⟨ VC.KPair (embed p) x y ⟩♯
        → ⟨ ∃̃[ a ∶ S ] ∃̃[ c ∶ S ] (embed a V.≈ˢ x) ∧̃ ((embed c V.≈ˢ y) ∧̃ KPair p a c) ⟩♯
      kpair-reflect p x y pair@(single , double , _) = recΩ target
        (λ { (w , hw , (xw , _)) → recΩ target
          (λ { (w′ , hw′ , (_ , yw′ , _)) → recΩ target
            (λ { (w₀ , w₀same) → recΩ target
              (λ { (w₁ , w₁same) → recΩ target
                (λ { (a , ax) → map♯
                  (λ { (c , cy) → a , ∣ c , ax , cy , subst ⟨_⟩♯ (kpair-transfer p a c)
                    (subst (λ u → ⟨ VC.KPair (embed p) u (embed c) ⟩♯) (sym ax)
                      (subst (λ u → ⟨ VC.KPair (embed p) x u ⟩♯) (sym cy) pair)) ∣♯ })
                  (element w₁ y (subst (λ u → ⟨ y V.∈ˢ u ⟩♯) (sym w₁same) yw′)) })
                (element w₀ x (subst (λ u → ⟨ x V.∈ˢ u ⟩♯) (sym w₀same) xw)) })
              (element p w′ hw′) })
            (element p w hw) })
          double })
        single
        where
        target : Ω♯⁺ ℓ
        target = ∃̃[ a ∶ S ] ∃̃[ c ∶ S ] (embed a V.≈ˢ x) ∧̃ ((embed c V.≈ˢ y) ∧̃ KPair p a c)

      entry-reflect : (x y : V.S) (F : S) → ⟨ VC.Entry x y (embed F) ⟩♯
        → ⟨ ∃̃[ a ∶ S ] ∃̃[ c ∶ S ] (embed a V.≈ˢ x) ∧̃ ((embed c V.≈ˢ y) ∧̃ Entry a c F) ⟩♯
      entry-reflect x y F = recΩ target
        (λ { (q , hq , pair) → recΩ target
          (λ { (p , hp , same) → map♯
            (λ { (a , rest) → a , map♯ (λ { (c , ax , cy , kp) → c , ax , cy , ∣ p , hp , kp ∣♯ }) rest })
            (kpair-reflect p x y (subst (λ u → ⟨ VC.KPair u x y ⟩♯) (sym same) pair)) })
          (membership F q hq) })
        where
        target : Ω♯⁺ ℓ
        target = ∃̃[ a ∶ S ] ∃̃[ c ∶ S ] (embed a V.≈ˢ x) ∧̃ ((embed c V.≈ˢ y) ∧̃ Entry a c F)
