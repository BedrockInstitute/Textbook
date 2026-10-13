{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.Relations {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.OrderTypeSyntax 𝒮 using ( Collapse )
open import Geology.PairProperties 𝒮 using ( IntersectionClosed; RestrictionClosed; Bounded; Small )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

Pairs : S → Ω♯ (ℓ-suc ℓ)
Pairs X = ∀̃[ p ∶ S ] (p ∈ˢ X) ⇒̃ (∃̄[ x ∶ S ] ∃̄[ y ∶ S ] KPair p x y)

PairsOver : S → S → Ω♯ (ℓ-suc ℓ)
PairsOver δ X = ∀̃[ p ∶ S ] (p ∈ˢ X)
  ⇒̃ (∃̄[ x ∶ S ] ∃̄[ y ∶ S ] (x ∈ˢ δ) ∧̃ ((y ∈ˢ δ) ∧̃ KPair p x y))

Image : S → S → S → Ω♯ (ℓ-suc ℓ)
Image F X Y = ∀̃[ y ∶ S ]
  ((y ∈ˢ Y) ⇒̃ (∃̄[ x ∶ S ] (x ∈ˢ X) ∧̃ Entry x y F))
  ∧̃ ((∃̄[ x ∶ S ] (x ∈ˢ X) ∧̃ Entry x y F) ⇒̃ (y ∈ˢ Y))

Converse : S → S → Ω♯ (ℓ-suc ℓ)
Converse F G = Pairs G ∧̃ (∀̃[ x ∶ S ] ∀̃[ y ∶ S ]
  (Entry x y G ⇒̃ Entry y x F) ∧̃ (Entry y x F ⇒̃ Entry x y G))

Composite : S → S → S → Ω♯ (ℓ-suc ℓ)
Composite F G H = Pairs H ∧̃ (∀̃[ x ∶ S ] ∀̃[ z ∶ S ]
  (Entry x z H ⇒̃ (∃̄[ y ∶ S ] Entry x y F ∧̃ Entry y z G))
  ∧̃ ((∃̄[ y ∶ S ] Entry x y F ∧̃ Entry y z G) ⇒̃ Entry x z H))

MembershipOn : S → S → Ω♯ (ℓ-suc ℓ)
MembershipOn C E = Pairs E ∧̃ (∀̃[ x ∶ S ] ∀̃[ y ∶ S ]
  (Entry x y E ⇒̃ ((x ∈ˢ C) ∧̃ ((y ∈ˢ C) ∧̃ (x ∈ˢ y))))
  ∧̃ (((x ∈ˢ C) ∧̃ ((y ∈ˢ C) ∧̃ (x ∈ˢ y))) ⇒̃ Entry x y E))

ImageClosed : S → Ω♯ (ℓ-suc ℓ)
ImageClosed M = ∀̃[ F ∶ S ] ∀̃[ X ∶ S ] (F ∈ˢ M) ⇒̃ ((X ∈ˢ M)
  ⇒̃ (∃̄[ Y ∶ S ] (Y ∈ˢ M) ∧̃ Image F X Y))

ConverseClosed : S → Ω♯ (ℓ-suc ℓ)
ConverseClosed M = ∀̃[ F ∶ S ] (F ∈ˢ M) ⇒̃ (∃̄[ G ∶ S ] (G ∈ˢ M) ∧̃ Converse F G)

CompositeClosed : S → Ω♯ (ℓ-suc ℓ)
CompositeClosed M = ∀̃[ F ∶ S ] ∀̃[ G ∶ S ] (F ∈ˢ M) ⇒̃ ((G ∈ˢ M)
  ⇒̃ (∃̄[ H ∶ S ] (H ∈ˢ M) ∧̃ Composite F G H))

MembershipClosed : S → Ω♯ (ℓ-suc ℓ)
MembershipClosed M = ∀̃[ C ∶ S ] (C ∈ˢ M) ⇒̃ (∃̄[ E ∶ S ] (E ∈ˢ M) ∧̃ MembershipOn C E)

CollapseClosed : S → S → Ω♯ (ℓ-suc ℓ)
CollapseClosed M δ = ∀̃[ D ∶ S ] ∀̃[ W ∶ S ] (D ∈ˢ M) ⇒̃ ((W ∈ˢ M)
  ⇒̃ (WellOrder D W ⇒̃ (CardinalLE D δ ⇒̃ (∃̄[ F ∶ S ] (F ∈ˢ M) ∧̃ Collapse D W F))))

SubsetAgreement : S → S → S → Ω♯ (ℓ-suc ℓ)
SubsetAgreement M δ r = ∀̃[ x ∶ S ] ((x ⊆ˢ δ) ∨̄ PairsOver δ x)
  ⇒̃ (((x ∈ˢ M) ⇒̃ (x ∈ˢ r)) ∧̃ ((x ∈ˢ r) ⇒̃ (x ∈ˢ M)))

SuccessorWitnesses : S → S → S → Ω♯ (ℓ-suc ℓ)
SuccessorWitnesses M δ D = ∀̃[ β ∶ S ] (β ∈ˢ D) ⇒̃ (∃̄[ f ∶ S ] (f ∈ˢ M) ∧̃ Injection β δ f)

SimultaneousCover : S → S → S → S → Ω♯ (ℓ-suc ℓ)
SimultaneousCover M N δ θ = ∀̃[ A ∶ S ] Bounded θ A ⇒̃ (Small δ A
  ⇒̃ (∃̄[ C ∶ S ] (C ∈ˢ M) ∧̃ ((C ∈ˢ N) ∧̃ ((A ⊆ˢ C) ∧̃ (Bounded θ C ∧̃ CardinalLE C δ)))))

record Closed (M δ : S) : Type (ℓ-suc ℓ) where
  field
    images : ⟨ ImageClosed M ⟩♯
    converses : ⟨ ConverseClosed M ⟩♯
    composites : ⟨ CompositeClosed M ⟩♯
    memberships : ⟨ MembershipClosed M ⟩♯
    collapses : ⟨ CollapseClosed M δ ⟩♯
    intersections : ⟨ IntersectionClosed M ⟩♯
    restrictions : ⟨ RestrictionClosed M ⟩♯

module Orders where

  well-order-subset : (A W C E : S) → ⟨ WellOrder A W ⟩♯ → ⟨ C ⊆ˢ A ⟩♯
    → ((x y : S) → ⟨ x ∈ˢ C ⟩♯ → ⟨ y ∈ˢ C ⟩♯ → Entry x y E ≡ Entry x y W)
    → ⟨ WellOrder C E ⟩♯
  well-order-subset A W C E (irreflexive , transitive , comparable , minimum) sub same =
    (λ x hx entry → irreflexive x (sub x hx) (subst ⟨_⟩♯ (same x x hx hx) entry)) ,
    (λ x hx y hy v hv xy yv → subst ⟨_⟩♯ (sym (same x v hx hv))
      (transitive x (sub x hx) y (sub y hy) v (sub v hv)
        (subst ⟨_⟩♯ (same x y hx hy) xy) (subst ⟨_⟩♯ (same y v hy hv) yv))) ,
    (λ x hx y hy → map¬¬
      (λ { (inl equal) → inl equal
         ; (inr comparison) → inr (map¬¬
           (λ { (inl xy) → inl (subst ⟨_⟩♯ (sym (same x y hx hy)) xy)
              ; (inr yx) → inr (subst ⟨_⟩♯ (sym (same y x hy hx)) yx) }) comparison) })
      (comparable x (sub x hx) y (sub y hy))) ,
    λ D (subD , inhabited) → map¬¬
      (λ { (x , hx , least) → x , hx , λ y hy entry → least y hy
        (subst ⟨_⟩♯ (same y x (subD y hy) (subD x hx)) entry) })
      (minimum D ((λ x hx → sub x (subD x hx)) , inhabited))
