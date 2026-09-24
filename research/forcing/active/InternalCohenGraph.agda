{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Truth
open import FOL.ZFStructure using ( ZFStructure )
import NameKernel
import OrdinaryProfile

module InternalCohenGraph
  {ℓ} (𝒮 : ZFStructure (hPropAlgebra ℓ))
  (families : NameKernel.Families 𝒮)
  (accessible : NameKernel.Accessibility 𝒮)
  (pow : OrdinaryProfile.PowerSet 𝒮)
  (κ w : ZFStructure.S 𝒮)
  where

open import FOL.ZFStructure using ( module hPropStructure )
import InternalCohenReals
import InternalNamePairs
import InternalWeightedCheck
import InternalIndexedNames
import NameImage
import DefinableGraphOperations

open TruthAlgebra (hPropAlgebra ℓ)
open hPropStructure 𝒮
open NameKernel.Families families using ( sets )
open NameKernel.Sets sets using ( core )
open NameKernel.Core core using ( extensional; ≈ˢ-paths )

module Real = InternalCohenReals 𝒮 families accessible pow κ w
  using ( realCode; real; real-graph; module C; module K )
private module K = Real.K
module Check = InternalWeightedCheck 𝒮 families accessible pow Real.C.carrier
  using ( check; chk; module C )
module Pair = InternalNamePairs 𝒮 families accessible pow κ w
  using ( singleCode; pairCode; orderedNm; pair-graph; pair-diagonal )
private module NI = NameImage 𝒮 extensional ≈ˢ-paths using ( DefinableGraph )
private module Graphs = DefinableGraphOperations 𝒮 extensional ≈ˢ-paths using ( combine )
private module Indexed = InternalIndexedNames 𝒮 families accessible pow Real.C.carrier

checkNm : S → K.Name
checkNm = Check.check

vertex : S → K.Name
vertex α = Pair.orderedNm (checkNm α) (Real.real α)

private
  single-check-graph : NI.DefinableGraph (λ α → Pair.singleCode (Check.chk α))
  single-check-graph = subst NI.DefinableGraph (funExt λ α → Pair.pair-diagonal (Check.chk α))
    (Graphs.combine Pair.pair-graph Check.C.check-graph Check.C.check-graph)

vertex-graph : NI.DefinableGraph (λ α → fst (vertex α))
vertex-graph = Graphs.combine Pair.pair-graph single-check-graph
  (Graphs.combine Pair.pair-graph Check.C.check-graph Real.real-graph)

module Family = Indexed.Definable (λ α → fst (vertex α)) vertex-graph
  using ( indexedCode; indexed; indexed-spec; indexed-entry; supportBound; indexed-support )

graph : K.Name
graph = Family.indexed κ (λ α _ → snd (vertex α))

graphCode : S
graphCode = fst graph

graph-spec : (e : S) → (e ∈ˢ graphCode) ≡
  ⋁ S (λ α → (α ∈ˢ κ) ⊓ ⋁ S (λ p → (p ∈ˢ Real.C.carrier) ⊓ (e ≈ˢ K.entry (fst (vertex α)) p)))
graph-spec = Family.indexed-spec κ

graph-entry : (α p : S) → ⟨ α ∈ˢ κ ⟩ → ⟨ p ∈ˢ Real.C.carrier ⟩
  → ⟨ K.entry (fst (vertex α)) p ∈ˢ graphCode ⟩
graph-entry = Family.indexed-entry κ

graphSupport : S
graphSupport = Family.supportBound κ

graph-support : (x : S) → K.Child x graphCode → ⟨ x ∈ˢ graphSupport ⟩
graph-support = Family.indexed-support κ
