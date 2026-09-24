{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Truth
open import FOL.ZFStructure using ( ZFStructure )
import NameKernel
import OrdinaryProfile

module InternalNamePairs
  {ℓ} (𝒮 : ZFStructure (hPropAlgebra ℓ))
  (families : NameKernel.Families 𝒮)
  (accessible : NameKernel.Accessibility 𝒮)
  (pow : OrdinaryProfile.PowerSet 𝒮)
  (κ w : ZFStructure.S 𝒮)
  where

open import FOL.ZFStructure using ( module hPropStructure )
open import Cubical.Functions.Logic using ( ⇔toPath )
open import Cubical.Data.Sum using ( inl; inr )
import Cubical.HITs.PropositionalTruncation as PT
open PT using ( ∣_∣₁ )
import K8.Cohen
import K8.GroundSets
import K8.FiniteUnion
import InternalWeightedCheck
import DefinableGraphOperations
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; _∨̇_; _⇒̇_; ∀̇_; ∃̇∈ )
open import FOL.Semantics (hPropAlgebra ℓ) 𝒮 using ( module At )
open import CodedVocabulary 𝒮 using ( prAtˢ; isKPairΔ )

open TruthAlgebra (hPropAlgebra ℓ)
open hPropStructure 𝒮
open At S id using ( _⊨_ )
open NameKernel.Families families using ( sets )
open NameKernel.Sets sets using ( core; hasUnion; hasSeparation )
open NameKernel.Core core using ( extensional; hasPair; ≈ˢ-paths )

module C = K8.Cohen 𝒮 extensional ≈ˢ-paths hasPair hasUnion pow hasSeparation κ w
  using ( carrier )
module K = NameKernel.Kernel 𝒮 core accessible C.carrier
  using ( entry; entry-inj; entry-isKPair; IsName; Name; Shape; Child; name-intro )
private module GS = K8.GroundSets.Ground 𝒮 extensional ≈ˢ-paths
          hasPair hasUnion pow hasSeparation κ
          using ( pairOf; pairOf-inˡ; pairOf-inʳ; pairOf-out; ordered-unique; ≈→≡ )
private module Union = K8.FiniteUnion 𝒮 extensional ≈ˢ-paths
          hasPair hasUnion pow hasSeparation κ using ( bigUnion; bigUnion-spec )
private module Check = InternalWeightedCheck 𝒮 families accessible pow C.carrier
          using ( spread; spread-spec )
module Graphs = DefinableGraphOperations 𝒮 extensional ≈ˢ-paths
  using ( BinaryGraph; combine )
open import GroundDescription 𝒮 extensional ≈ˢ-paths using ( ext-path )

private
  entries-name : (n : S)
    → ((e : S) → ⟨ e ∈ˢ n ⟩
      → PT.∥ Σ[ x ∈ S ] Σ[ p ∈ S ] ((e ≡ K.entry x p) × (⟨ p ∈ˢ C.carrier ⟩ × ⟨ K.IsName x ⟩)) ∥₁)
    → ⟨ K.IsName n ⟩
  entries-name n listing = K.name-intro n
    (λ e he → PT.map (λ { (x , p , eq , hp , valid) → x , p , eq , hp }) (listing e he))
    λ x → PT.rec (snd (K.IsName x)) λ { (b , hb) →
      PT.rec (snd (K.IsName x)) (λ { (y , p , eq , hp , valid) →
        subst (λ t → ⟨ K.IsName t ⟩) (sym (K.entry-inj eq .fst)) valid })
        (listing (K.entry x b) hb) }

layer : S → S → Ω
layer x e = ⋁ S (λ p → (p ∈ˢ C.carrier) ⊓ (e ≈ˢ K.entry x p))

opaque
  singleCode : S → S
  singleCode = Check.spread

  single-spec : (x e : S) → (e ∈ˢ singleCode x) ≡ layer x e
  single-spec = Check.spread-spec

single-name : (σ : K.Name) → ⟨ K.IsName (singleCode (fst σ)) ⟩
single-name σ = entries-name (singleCode (fst σ)) λ e he →
  PT.map (λ { (p , hp , eq) → fst σ , p , GS.≈→≡ eq , hp , snd σ })
    (subst ⟨_⟩ (single-spec (fst σ) e) he)

singleNm : K.Name → K.Name
singleNm σ = singleCode (fst σ) , single-name σ

opaque
  pairLayers : S → S → S
  pairLayers m n = GS.pairOf (Check.spread m) (Check.spread n)

  pairCode : S → S → S
  pairCode m n = Union.bigUnion (pairLayers m n)

  pair-spec : (m n e : S) → (e ∈ˢ pairCode m n) ≡ (layer m e ⊔ layer n e)
  pair-spec m n e = ⇔toPath forward backward
    where
    target : Ω
    target = layer m e ⊔ layer n e

    forward : ⟨ e ∈ˢ pairCode m n ⟩ → ⟨ target ⟩
    forward he = PT.rec (snd target)
      (λ { (u , hu , eu) → PT.rec (snd target)
        (λ { (inl eq) → ∣ inl (subst ⟨_⟩ (Check.spread-spec m e)
                (subst (λ j → ⟨ e ∈ˢ j ⟩) (GS.≈→≡ eq) eu)) ∣₁
           ; (inr eq) → ∣ inr (subst ⟨_⟩ (Check.spread-spec n e)
                (subst (λ j → ⟨ e ∈ˢ j ⟩) (GS.≈→≡ eq) eu)) ∣₁ })
        (GS.pairOf-out (Check.spread m) (Check.spread n) u hu) })
      (subst ⟨_⟩ (Union.bigUnion-spec (pairLayers m n) e) he)

    backward : ⟨ target ⟩ → ⟨ e ∈ˢ pairCode m n ⟩
    backward = PT.rec (snd (e ∈ˢ pairCode m n)) λ
      { (inl hm) → subst ⟨_⟩ (sym (Union.bigUnion-spec (pairLayers m n) e))
          ∣ Check.spread m , GS.pairOf-inˡ (Check.spread m) (Check.spread n) ,
            subst ⟨_⟩ (sym (Check.spread-spec m e)) hm ∣₁
      ; (inr hn) → subst ⟨_⟩ (sym (Union.bigUnion-spec (pairLayers m n) e))
          ∣ Check.spread n , GS.pairOf-inʳ (Check.spread m) (Check.spread n) ,
            subst ⟨_⟩ (sym (Check.spread-spec n e)) hn ∣₁ }

pair-name : (σ τ : K.Name) → ⟨ K.IsName (pairCode (fst σ) (fst τ)) ⟩
pair-name σ τ = entries-name (pairCode (fst σ) (fst τ)) λ e he →
  PT.rec PT.squash₁
    (λ { (inl hm) → PT.map
            (λ { (p , hp , eq) → fst σ , p , GS.≈→≡ eq , hp , snd σ }) hm
       ; (inr hn) → PT.map
            (λ { (p , hp , eq) → fst τ , p , GS.≈→≡ eq , hp , snd τ }) hn })
    (subst ⟨_⟩ (pair-spec (fst σ) (fst τ) e) he)

pairNm : K.Name → K.Name → K.Name
pairNm σ τ = pairCode (fst σ) (fst τ) , pair-name σ τ

orderedNm : K.Name → K.Name → K.Name
orderedNm σ τ = pairNm (singleNm σ) (pairNm σ τ)


private
  i0 : ∀ {n} → Fin (suc n)
  i0 = zero
  i1 : ∀ {n} → Fin (suc (suc n))
  i1 = suc i0
  i2 : ∀ {n} → Fin (suc (suc (suc n)))
  i2 = suc i1
  i3 : ∀ {n} → Fin (suc (suc (suc (suc n))))
  i3 = suc i2
  i4 : ∀ {n} → Fin (suc (suc (suc (suc (suc n)))))
  i4 = suc i3

  layerAt : Fin 4 → Formula S 4
  layerAt i = ∃̇∈ (con C.carrier) (prAtˢ i1 (suc i) i0)

  layer-reading : (e z x y : S) (i : Fin 4)
    → ((e ∷ z ∷ x ∷ y ∷ []) ⊨ layerAt i) ≡ layer (lookup i (e ∷ z ∷ x ∷ y ∷ [])) e
  layer-reading e z x y i = ⇔toPath
    (PT.map λ { (p , hp , kp) → p , hp , subst ⟨_⟩ (sym (≈ˢ-paths e (K.entry t p)))
      (GS.ordered-unique e t p kp ∙ sym (GS.ordered-unique (K.entry t p) t p (K.entry-isKPair t p))) })
    (PT.map λ { (p , hp , eq) → p , hp ,
      subst (λ u → ⟨ isKPairΔ u t p ⟩) (sym (GS.≈→≡ eq)) (K.entry-isKPair t p) })
    where
    t : S
    t = lookup i (e ∷ z ∷ x ∷ y ∷ [])

  body : Formula S 4
  body = layerAt i2 ∨̇ layerAt i3

  body-reading : (e z x y : S) → ((e ∷ z ∷ x ∷ y ∷ []) ⊨ body) ≡ (layer x e ⊔ layer y e)
  body-reading e z x y = cong₂ _⊔_ (layer-reading e z x y i2) (layer-reading e z x y i3)

pair-graph : Graphs.BinaryGraph pairCode
pair-graph = record
  { graph = ∀̇ (((var i0 ∈̇ var i1) ⇒̇ body) ∧̇ (body ⇒̇ (var i0 ∈̇ var i1)))
  ; defines = λ x y e →
      (λ h → subst ⟨_⟩ (sym (body-reading e (pairCode x y) x y)) (subst ⟨_⟩ (pair-spec x y e) h)) ,
      (λ h → subst ⟨_⟩ (sym (pair-spec x y e)) (subst ⟨_⟩ (body-reading e (pairCode x y) x y) h))
  ; only = λ x y z h → ext-path λ e →
      ⇔toPath (h e .fst) (h e .snd) ∙ body-reading e z x y ∙ sym (pair-spec x y e)
  }

pair-diagonal : (x : S) → pairCode x x ≡ singleCode x
pair-diagonal x = ext-path λ e → pair-spec x x e ∙
  ⇔toPath (PT.rec (snd (layer x e)) λ { (inl h) → h; (inr h) → h })
    (λ h → ∣ inl h ∣₁) ∙ sym (single-spec x e)
