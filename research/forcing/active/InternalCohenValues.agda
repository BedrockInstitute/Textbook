{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Truth
open import FOL.ZFStructure using ( ZFStructure )
import NameKernel
import OrdinaryProfile

module InternalCohenValues
  {ℓ} (𝒮 : ZFStructure (hPropAlgebra ℓ))
  (families : NameKernel.Families 𝒮)
  (accessible : NameKernel.Accessibility 𝒮)
  (pow : OrdinaryProfile.PowerSet 𝒮)
  (κ w : ZFStructure.S 𝒮)
  where

open import FOL.ZFStructure using ( module hPropStructure )
open import Cubical.Functions.Logic using ( ⇔toPath )
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open PT using ( ∣_∣₁ )
import K8.Cohen
import K8.GroundSets
import CodedCompletion
import ForcingNotion
import K5.Structures
import InternalCohenGraph

open TruthAlgebra (hPropAlgebra ℓ)
open hPropStructure 𝒮
open NameKernel.Families families using ( sets )
open NameKernel.Sets sets using ( core; hasUnion; hasSeparation )
open NameKernel.Core core using ( extensional; hasPair; ≈ˢ-paths )
private module C = K8.Cohen 𝒮 extensional ≈ˢ-paths
          hasPair hasUnion pow hasSeparation κ w using ( carrier; presentation; laws )
private module GS = K8.GroundSets.Ground 𝒮 extensional ≈ˢ-paths
          hasPair hasUnion pow hasSeparation κ using ( empty; empty-out; ≈→≡ )
private module K = NameKernel.Kernel 𝒮 core accessible C.carrier
          using ( entry; entry-inj; Child; isPropChild; child-wf; IsName; child-is-name )
module Graph = InternalCohenGraph 𝒮 families accessible pow κ w
  using ( vertex; graph; graphCode; graph-spec; graph-entry )
private module Coded = CodedCompletion.Coded 𝒮 C.presentation using ( decode )
private module Order = ForcingNotion.ForcingNotion (Coded.decode C.laws)
module P = ForcingNotion.Structure (Coded.decode C.laws)

private
  empty-spec : (e : S) → (e ∈ˢ GS.empty) ≡ ⊥
  empty-spec e = ⇔toPath (GS.empty-out e) Empty.rec*

private module Kernel = K5.Structures.Kernel 𝒮 K.entry K.Child K.isPropChild
          (λ x p n h → ∣ p , h ∣₁) K.child-wf GS.empty empty-spec
module PS = Kernel.PosetSide C.carrier Order._≼_ Order.≼-refl
  (λ {p} {q} {r} → Order.≼-trans {p} {q} {r}) Order.nonempty
  K.IsName K.child-is-name using ( 𝒮ᴾ[_]; module P )

module AtGeneric (G : P.Sub) (positive : ⟨ P.positive G ⟩) where
  module E = PS.P.Ext G using ( _≈[G]_; _∈[G]_; entry-value; ∈-congˡ; ≈-sym )
  open E using ( _≈[G]_; _∈[G]_ )

  graph-value : (χ : S) → (χ ∈[G] Graph.graphCode) ≡
    ⋁ S (λ α → (α ∈ˢ κ) ⊓ (χ ≈[G] fst (Graph.vertex α)))
  graph-value χ = ⇔toPath forward backward
    where
    Target : Ω
    Target = ⋁ S (λ α → (α ∈ˢ κ) ⊓ (χ ≈[G] fst (Graph.vertex α)))

    forward : ⟨ χ ∈[G] Graph.graphCode ⟩ → ⟨ Target ⟩
    forward = PT.rec (snd Target)
      (λ { (x , active , eq) → PT.rec (snd Target)
        (λ { (b , hb , member , gb) → PT.rec (snd Target)
          (λ { (α , hα , ps) → PT.map
            (λ { (p , hp , ep) → α , hα , subst (λ y → ⟨ χ ≈[G] y ⟩)
              (fst (K.entry-inj (GS.≈→≡ ep))) eq }) ps })
          (subst ⟨_⟩ (Graph.graph-spec (K.entry x b)) member) }) active })

    backward : ⟨ Target ⟩ → ⟨ χ ∈[G] Graph.graphCode ⟩
    backward = PT.rec (snd (χ ∈[G] Graph.graphCode))
      (λ { (α , hα , eq) → PT.rec (snd (χ ∈[G] Graph.graphCode))
        (λ { (p , gp) → E.∈-congˡ (E.≈-sym eq)
          (E.entry-value Graph.graphCode (fst (Graph.vertex α)) (fst p) (snd p) gp
            (Graph.graph-entry α (fst p) hα (snd p))) }) positive })
