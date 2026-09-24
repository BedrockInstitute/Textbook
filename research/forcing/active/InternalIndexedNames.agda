{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Truth
open import FOL.ZFStructure using ( ZFStructure )
import NameKernel
import OrdinaryProfile

module InternalIndexedNames
  {ℓ} (𝒮 : ZFStructure (hPropAlgebra ℓ))
  (families : NameKernel.Families 𝒮)
  (accessible : NameKernel.Accessibility 𝒮)
  (pow : OrdinaryProfile.PowerSet 𝒮)
  (W : ZFStructure.S 𝒮)
  where

open import FOL.ZFStructure using ( module hPropStructure )
open import Cubical.Functions.Logic using ( ⇔toPath )
import Cubical.HITs.PropositionalTruncation as PT
open PT using ( ∣_∣₁ )
import K8.GroundSets
import NameImage

open TruthAlgebra (hPropAlgebra ℓ)
open hPropStructure 𝒮
open NameKernel.Families families using ( sets; hasCollect )
open NameKernel.Sets sets using ( core; hasUnion; hasSeparation )
open NameKernel.Core core using ( extensional; hasPair; ≈ˢ-paths )

module K = NameKernel.Kernel 𝒮 core accessible W
  using ( entry; entry-inj; entry-isKPair; IsName; Name; Shape; Child; name-intro )
private module GS = K8.GroundSets.Ground 𝒮 extensional ≈ˢ-paths
          hasPair hasUnion pow hasSeparation W
          using ( product; product-in; product-out; ordered; ordered-unique; ≈→≡ )
module NI = NameImage 𝒮 extensional ≈ˢ-paths
  using ( InternalImage; DefinableGraph; graph→internal )

private
  entry-agrees : (x p : S) → GS.ordered x p ≡ K.entry x p
  entry-agrees x p = sym (GS.ordered-unique (K.entry x p) x p (K.entry-isKPair x p))

module WithImage (f : S → S) (image : NI.InternalImage f) where
  private module Image = NI.InternalImage image

  supportBound : S → S
  supportBound = Image.img

  indexedCode : S → S
  indexedCode A = GS.product (supportBound A) W

  indexed-spec : (A e : S) → (e ∈ˢ indexedCode A) ≡
    ⋁ S (λ a → (a ∈ˢ A) ⊓ ⋁ S (λ p → (p ∈ˢ W) ⊓ (e ≈ˢ K.entry (f a) p)))
  indexed-spec A e = ⇔toPath forward backward
    where
    Target : Ω
    Target = ⋁ S (λ a → (a ∈ˢ A) ⊓ ⋁ S (λ p → (p ∈ˢ W) ⊓ (e ≈ˢ K.entry (f a) p)))

    forward : ⟨ e ∈ˢ indexedCode A ⟩ → ⟨ Target ⟩
    forward h = PT.rec (snd Target) (λ { (x , p , hx , hp , kp) →
      PT.map (λ { (a , ha , eq) → a , ha , ∣ p , hp ,
        subst ⟨_⟩ (sym (≈ˢ-paths e (K.entry (f a) p)))
          (GS.ordered-unique e x p kp ∙
            cong (λ t → GS.ordered t p) (GS.≈→≡ eq) ∙ entry-agrees (f a) p) ∣₁ })
        (subst ⟨_⟩ (Image.img-spec A x) hx) })
      (GS.product-out (supportBound A) W e h)

    backward : ⟨ Target ⟩ → ⟨ e ∈ˢ indexedCode A ⟩
    backward = PT.rec (snd (e ∈ˢ indexedCode A)) λ { (a , ha , ps) →
      PT.rec (snd (e ∈ˢ indexedCode A)) (λ { (p , hp , eq) →
        subst (λ t → ⟨ t ∈ˢ indexedCode A ⟩)
          (entry-agrees (f a) p ∙ sym (GS.≈→≡ eq))
          (GS.product-in (supportBound A) W (f a) p
            (subst ⟨_⟩ (sym (Image.img-spec A (f a)))
              ∣ a , ha , subst ⟨_⟩ (sym (≈ˢ-paths (f a) (f a))) refl ∣₁) hp) }) ps }

  indexed-entry : (A a p : S) → ⟨ a ∈ˢ A ⟩ → ⟨ p ∈ˢ W ⟩
    → ⟨ K.entry (f a) p ∈ˢ indexedCode A ⟩
  indexed-entry A a p ha hp = subst ⟨_⟩ (sym (indexed-spec A (K.entry (f a) p)))
    ∣ a , ha , ∣ p , hp , subst ⟨_⟩
      (sym (≈ˢ-paths (K.entry (f a) p) (K.entry (f a) p))) refl ∣₁ ∣₁

  indexed-support : (A x : S) → K.Child x (indexedCode A) → ⟨ x ∈ˢ supportBound A ⟩
  indexed-support A x = PT.rec (snd (x ∈ˢ supportBound A)) λ { (b , hb) →
    PT.rec (snd (x ∈ˢ supportBound A)) (λ { (a , ha , ps) →
      PT.rec (snd (x ∈ˢ supportBound A)) (λ { (p , hp , eq) →
        subst ⟨_⟩ (sym (Image.img-spec A x)) ∣ a , ha ,
          subst ⟨_⟩ (sym (≈ˢ-paths x (f a))) (K.entry-inj (GS.≈→≡ eq) .fst) ∣₁ }) ps })
      (subst ⟨_⟩ (indexed-spec A (K.entry x b)) hb) }

  indexed-name : (A : S) → ((a : S) → ⟨ a ∈ˢ A ⟩ → ⟨ K.IsName (f a) ⟩)
    → ⟨ K.IsName (indexedCode A) ⟩
  indexed-name A valid = K.name-intro (indexedCode A) shape hereditary
    where
    shape : ⟨ K.Shape (indexedCode A) ⟩
    shape e he = PT.rec PT.squash₁ (λ { (a , ha , ps) →
      PT.map (λ { (p , hp , eq) → f a , p , GS.≈→≡ eq , hp }) ps })
      (subst ⟨_⟩ (indexed-spec A e) he)

    hereditary : (x : S) → K.Child x (indexedCode A) → ⟨ K.IsName x ⟩
    hereditary x h = PT.rec (snd (K.IsName x))
      (λ { (a , ha , eq) → subst (λ t → ⟨ K.IsName t ⟩) (sym (GS.≈→≡ eq)) (valid a ha) })
      (subst ⟨_⟩ (Image.img-spec A x) (indexed-support A x h))

  indexed : (A : S) → ((a : S) → ⟨ a ∈ˢ A ⟩ → ⟨ K.IsName (f a) ⟩) → K.Name
  indexed A valid = indexedCode A , indexed-name A valid

module Definable (f : S → S) (graph : NI.DefinableGraph f) where
  open WithImage f (NI.graph→internal hasCollect hasSeparation f graph) public
