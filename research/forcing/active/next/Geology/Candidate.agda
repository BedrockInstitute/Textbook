{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.Candidate {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( KPair )
open import Forcing.Infinity 𝒮 using ( Successor )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal )
open import Forcing.CardinalSyntax 𝒮 using ( SuccessorCardinal )
open import Geology.PairProperties 𝒮 using ( Cover; Approximation; IntersectionClosed; RestrictionClosed )
open import Geology.Relations 𝒮
  using ( ImageClosed; ConverseClosed; CompositeClosed; MembershipClosed; CollapseClosed; SubsetAgreement; SuccessorWitnesses; Closed )
open import Geology.BoundedSets 𝒮 using ( Base; Coded )
open import Geology.Codes 𝒮 using ( Codes )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

Limit : S → Ω♯ (ℓ-suc ℓ)
Limit θ = ∀̃[ β ∶ S ] (β ∈ˢ θ) ⇒̃ (∃̄[ s ∶ S ] (s ∈ˢ θ) ∧̃ Successor β s)

ClosedP : S → S → Ω♯ (ℓ-suc ℓ)
ClosedP M δ = ImageClosed M ∧̃ (ConverseClosed M ∧̃ (CompositeClosed M ∧̃ (MembershipClosed M
  ∧̃ (CollapseClosed M δ ∧̃ (IntersectionClosed M ∧̃ RestrictionClosed M)))))

BaseP : S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
BaseP M δ θ r D = (θ ⊆ˢ M) ∧̃ (ClosedP M δ ∧̃ (Cover M δ θ ∧̃ (Approximation M δ θ
  ∧̃ (SubsetAgreement M δ r ∧̃ SuccessorWitnesses M δ D))))

Candidate : S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Candidate M θ δ r D = Ordinal θ ∧̃ (Limit θ ∧̃ (SuccessorCardinal D δ ∧̃ ((D ∈ˢ θ)
  ∧̃ (BaseP M δ θ r D ∧̃ Coded Codes M θ))))

GroundPredicate : S → S → Ω♯ (ℓ-suc ℓ)
GroundPredicate x r = ∃̄[ θ ∶ S ] ∃̄[ M ∶ S ] ∃̄[ δ ∶ S ] ∃̄[ r₀ ∶ S ] ∃̄[ D ∶ S ]
  KPair r δ r₀ ∧̃ (Candidate M θ δ r₀ D ∧̃ (x ∈ˢ M))

closed-record : (M δ : S) → ⟨ ClosedP M δ ⟩♯ → Closed M δ
closed-record M δ (images , converses , composites , memberships , collapses , intersections , restrictions) = record
  { images = images ; converses = converses ; composites = composites ; memberships = memberships
  ; collapses = collapses ; intersections = intersections ; restrictions = restrictions }

closed-predicate : (M δ : S) → Closed M δ → ⟨ ClosedP M δ ⟩♯
closed-predicate M δ closed = Closed.images closed , Closed.converses closed , Closed.composites closed ,
  Closed.memberships closed , Closed.collapses closed , Closed.intersections closed , Closed.restrictions closed

base-record : (M δ θ r D : S) → ⟨ BaseP M δ θ r D ⟩♯ → Base M δ θ r D
base-record M δ θ r D (height , closed , cover , approximation , subsets , witnesses) = record
  { height = height ; closed = closed-record M δ closed ; cover = cover ; approximation = approximation
  ; subsets = subsets ; witnesses = witnesses }

base-predicate : (M δ θ r D : S) → Base M δ θ r D → ⟨ BaseP M δ θ r D ⟩♯
base-predicate M δ θ r D base = Base.height base , closed-predicate M δ (Base.closed base) , Base.cover base ,
  Base.approximation base , Base.subsets base , Base.witnesses base
