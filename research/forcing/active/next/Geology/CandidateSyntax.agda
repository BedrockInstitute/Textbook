{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.CandidateSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( Ω♯⁺≡; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.AxiomSyntax using ( PureFormula; successorAt )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt )
open import Forcing.Infinity 𝒮 using ( Successor )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE; injectionAt; cardinalLEAt )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.OrderTypeSyntax 𝒮 using ( Collapse )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinalAt )
open import Forcing.CardinalSyntax 𝒮 using ( SuccessorCardinal; successorCardinalAt )
open import Forcing.Products 𝒮 using ( Cartesian; cartesianAt )
open import Forcing.OrdinalPairSyntax 𝒮 using ( CanonicalLess; canonicalAt )
open import Forcing.RecursionSyntax 𝒮 using ( Coverage )
open import Geology.PairProperties 𝒮
  using ( Small; SmallIn; Bounded; Intersection; Cover; Approximation; Starts; Restriction; IntersectionClosed; RestrictionClosed )
open import Geology.Relations 𝒮
  using ( Pairs; PairsOver; Image; Converse; Composite; MembershipOn; ImageClosed; ConverseClosed; CompositeClosed
        ; MembershipClosed; CollapseClosed; SubsetAgreement; SuccessorWitnesses )
open import Geology.BoundedSets 𝒮 using ( Coded )
open import Geology.Codes 𝒮 using ( Mark; DecodeStep; DecodingGraph; CanonicalOn; Codes )
open import Geology.Candidate 𝒮 using ( Limit; ClosedP; BaseP; Candidate; GroundPredicate )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

Sat : ∀ {κ} {K : Type κ} → (K → S) → ∀ {n} → Vec S n → Formula K n → Ω♯⁺ ℓ
Sat {K = K} ι γ φ = At._⊨_ K ι γ φ

private
  one : ∀ {n} → Fin (2 + n)
  one = suc zero
  two : ∀ {n} → Fin (3 + n)
  two = suc one
  three : ∀ {n} → Fin (4 + n)
  three = suc two
  four : ∀ {n} → Fin (5 + n)
  four = suc three

  s2 : ∀ {n} → Fin n → Fin (2 + n)
  s2 a = suc (suc a)
  s3 : ∀ {n} → Fin n → Fin (3 + n)
  s3 a = suc (suc (suc a))
  s5 : ∀ {n} → Fin n → Fin (5 + n)
  s5 a = suc (suc (suc (suc (suc a))))

module Syntax {κ} {K : Type κ} where

  subsetAt′ : ∀ {n} → Fin n → Fin n → Formula K n
  subsetAt′ D A = ∀̇∈ (var D) (var zero ∈̇ var (suc A))

  wellOrderAt′ : ∀ {n} → Fin n → Fin n → Formula K n
  wellOrderAt′ A W =
    (∀̇∈ (var A) (¬̇ entryAt zero zero (suc W))) ∧̇
    ((∀̇∈ (var A) (∀̇∈ (var (suc A)) (∀̇∈ (var (suc (suc A)))
      (entryAt (suc (suc zero)) (suc zero) (suc (suc (suc W))) ⇒̇
        (entryAt (suc zero) zero (suc (suc (suc W))) ⇒̇
          entryAt (suc (suc zero)) zero (suc (suc (suc W)))))))) ∧̇
    ((∀̇∈ (var A) (∀̇∈ (var (suc A))
      ((var (suc zero) ≐ var zero) ∨̇
        (entryAt (suc zero) zero (suc (suc W)) ∨̇
          entryAt zero (suc zero) (suc (suc W)))))) ∧̇
    (∀̇ ((subsetAt′ zero (suc A) ∧̇ ∃̇ (var zero ∈̇ var (suc zero))) ⇒̇
      ∃̇ ((var zero ∈̇ var (suc zero)) ∧̇
        ∀̇∈ (var (suc zero)) (¬̇ entryAt zero (suc zero) (suc (suc (suc W)))))))))

  orderBoundedAt : ∀ {n} → Fin n → Fin n → Formula K n
  orderBoundedAt D F = ∀̇∈ (var F) (∃̇ (∃̇
    ((var one ∈̇ var (s3 D)) ∧̇ kPairAt two one zero)))

  coverageAt′ : ∀ {n} → Fin n → Fin n → Formula K n
  coverageAt′ F D = ∀̇∈ (var D) (∃̇ (entryAt one zero (s2 F)))

  bodyAt′ : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula K n
  bodyAt′ D W F x z = ∃̇ ((var zero ∈̇ var (suc D))
    ∧̇ (entryAt zero (suc x) (suc W) ∧̇ entryAt zero (suc z) (suc F)))

  stepsAt′ : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
  stepsAt′ D W F = ∀̇ (∀̇ (entryAt one zero (s2 F) ⇒̇
    ∀̇ (((var zero ∈̇ var one) ⇒̇ bodyAt′ (s3 D) (s3 W) (s3 F) two zero)
      ∧̇ (bodyAt′ (s3 D) (s3 W) (s3 F) two zero ⇒̇ (var zero ∈̇ var one)))))

  collapseAt′ : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
  collapseAt′ D W F = orderBoundedAt D F ∧̇ (coverageAt′ F D ∧̇ stepsAt′ D W F)

  limitAt : ∀ {n} → Fin n → Formula K n
  limitAt θ = ∀̇∈ (var θ) (∃̇∈ (var (suc θ)) (successorAt one zero))

  pairsAt : ∀ {n} → Fin n → Formula K n
  pairsAt X = ∀̇∈ (var X) (∃̇ (∃̇ (kPairAt two one zero)))

  pairsOverAt : ∀ {n} → Fin n → Fin n → Formula K n
  pairsOverAt δ X = ∀̇∈ (var X) (∃̇ (∃̇ ((var one ∈̇ var (s3 δ))
    ∧̇ ((var zero ∈̇ var (s3 δ)) ∧̇ kPairAt two one zero))))

  imageAt : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
  imageAt F X Y = ∀̇
    (((var zero ∈̇ var (suc Y)) ⇒̇ ∃̇∈ (var (suc X)) (entryAt zero one (s2 F)))
    ∧̇ (∃̇∈ (var (suc X)) (entryAt zero one (s2 F)) ⇒̇ (var zero ∈̇ var (suc Y))))

  converseAt : ∀ {n} → Fin n → Fin n → Formula K n
  converseAt F G = pairsAt G ∧̇ ∀̇ (∀̇
    ((entryAt one zero (s2 G) ⇒̇ entryAt zero one (s2 F))
    ∧̇ (entryAt zero one (s2 F) ⇒̇ entryAt one zero (s2 G))))

  compositeAt : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
  compositeAt F G H = pairsAt H ∧̇ ∀̇ (∀̇
    ((entryAt one zero (s2 H) ⇒̇ ∃̇ (entryAt two zero (s3 F) ∧̇ entryAt zero one (s3 G)))
    ∧̇ (∃̇ (entryAt two zero (s3 F) ∧̇ entryAt zero one (s3 G)) ⇒̇ entryAt one zero (s2 H))))

  membershipOnAt : ∀ {n} → Fin n → Fin n → Formula K n
  membershipOnAt C E = pairsAt E ∧̇ ∀̇ (∀̇
    ((entryAt one zero (s2 E) ⇒̇ ((var one ∈̇ var (s2 C)) ∧̇ ((var zero ∈̇ var (s2 C)) ∧̇ (var one ∈̇ var zero))))
    ∧̇ (((var one ∈̇ var (s2 C)) ∧̇ ((var zero ∈̇ var (s2 C)) ∧̇ (var one ∈̇ var zero))) ⇒̇ entryAt one zero (s2 E))))

  imageClosedAt : ∀ {n} → Fin n → Formula K n
  imageClosedAt M = ∀̇ (∀̇ ((var one ∈̇ var (s2 M)) ⇒̇ ((var zero ∈̇ var (s2 M))
    ⇒̇ ∃̇∈ (var (s2 M)) (imageAt two one zero))))

  converseClosedAt : ∀ {n} → Fin n → Formula K n
  converseClosedAt M = ∀̇∈ (var M) (∃̇∈ (var (suc M)) (converseAt one zero))

  compositeClosedAt : ∀ {n} → Fin n → Formula K n
  compositeClosedAt M = ∀̇ (∀̇ ((var one ∈̇ var (s2 M)) ⇒̇ ((var zero ∈̇ var (s2 M))
    ⇒̇ ∃̇∈ (var (s2 M)) (compositeAt two one zero))))

  membershipClosedAt : ∀ {n} → Fin n → Formula K n
  membershipClosedAt M = ∀̇∈ (var M) (∃̇∈ (var (suc M)) (membershipOnAt one zero))

  collapseClosedAt : ∀ {n} → Fin n → Fin n → Formula K n
  collapseClosedAt M δ = ∀̇ (∀̇ ((var one ∈̇ var (s2 M)) ⇒̇ ((var zero ∈̇ var (s2 M))
    ⇒̇ (wellOrderAt′ one zero ⇒̇ (cardinalLEAt one (s2 δ)
      ⇒̇ ∃̇∈ (var (s2 M)) (collapseAt′ two one zero))))))

  intersectionAt : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
  intersectionAt A C D = ∀̇
    (((var zero ∈̇ var (suc D)) ⇒̇ ((var zero ∈̇ var (suc A)) ∧̇ (var zero ∈̇ var (suc C))))
    ∧̇ (((var zero ∈̇ var (suc A)) ∧̇ (var zero ∈̇ var (suc C))) ⇒̇ (var zero ∈̇ var (suc D))))

  intersectionClosedAt : ∀ {n} → Fin n → Formula K n
  intersectionClosedAt M = ∀̇ (∀̇ ((var one ∈̇ var (s2 M)) ⇒̇ ((var zero ∈̇ var (s2 M))
    ⇒̇ ∃̇∈ (var (s2 M)) (intersectionAt two one zero))))

  startsAt : ∀ {n} → Fin n → Fin n → Formula K n
  startsAt p A = ∃̇ (∃̇ (kPairAt (s2 p) one zero ∧̇ (var one ∈̇ var (s2 A))))

  restrictionAt : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
  restrictionAt F A G = ∀̇
    (((var zero ∈̇ var (suc G)) ⇒̇ ((var zero ∈̇ var (suc F)) ∧̇ startsAt zero (suc A)))
    ∧̇ (((var zero ∈̇ var (suc F)) ∧̇ startsAt zero (suc A)) ⇒̇ (var zero ∈̇ var (suc G))))

  restrictionClosedAt : ∀ {n} → Fin n → Formula K n
  restrictionClosedAt M = ∀̇ (∀̇ ((var one ∈̇ var (s2 M)) ⇒̇ ((var zero ∈̇ var (s2 M))
    ⇒̇ ∃̇∈ (var (s2 M)) (restrictionAt two one zero))))

  closedAt : ∀ {n} → Fin n → Fin n → Formula K n
  closedAt M δ = imageClosedAt M ∧̇ (converseClosedAt M ∧̇ (compositeClosedAt M ∧̇ (membershipClosedAt M
    ∧̇ (collapseClosedAt M δ ∧̇ (intersectionClosedAt M ∧̇ restrictionClosedAt M)))))

  smallAt : ∀ {n} → Fin n → Fin n → Formula K n
  smallAt δ B = ∃̇ (∃̇ ((var one ∈̇ var (s2 δ)) ∧̇ injectionAt (s2 B) one zero))

  smallInAt : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
  smallInAt M δ B = ∃̇ (∃̇ ((var zero ∈̇ var (s2 M))
    ∧̇ ((var one ∈̇ var (s2 δ)) ∧̇ injectionAt (s2 B) one zero)))

  boundedAt′ : ∀ {n} → Fin n → Fin n → Formula K n
  boundedAt′ θ A = ∃̇∈ (var θ) (subsetAt′ (suc A) zero)

  coverAt : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
  coverAt M δ θ = ∀̇ (boundedAt′ (suc θ) zero ⇒̇ (smallAt (suc δ) zero
    ⇒̇ ∃̇∈ (var (suc M)) (subsetAt′ one zero ∧̇ smallInAt (s2 M) (s2 δ) zero)))

  approximationAt : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
  approximationAt M δ θ = ∀̇ (boundedAt′ (suc θ) zero
    ⇒̇ ((∀̇ ((var zero ∈̇ var (s2 M)) ⇒̇ (smallInAt (s2 M) (s2 δ) zero
        ⇒̇ ∃̇∈ (var (s2 M)) (intersectionAt two one zero))))
      ⇒̇ (var zero ∈̇ var (suc M))))

  subsetAgreementAt : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
  subsetAgreementAt M δ r = ∀̇ ((subsetAt′ zero (suc δ) ∨̇ pairsOverAt (suc δ) zero)
    ⇒̇ (((var zero ∈̇ var (suc M)) ⇒̇ (var zero ∈̇ var (suc r)))
      ∧̇ ((var zero ∈̇ var (suc r)) ⇒̇ (var zero ∈̇ var (suc M)))))

  successorWitnessesAt : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
  successorWitnessesAt M δ D = ∀̇∈ (var D) (∃̇∈ (var (suc M)) (injectionAt one (s2 δ) zero))

  basePAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula K n
  basePAt M δ θ r D = subsetAt′ θ M ∧̇ (closedAt M δ ∧̇ (coverAt M δ θ ∧̇ (approximationAt M δ θ
    ∧̇ (subsetAgreementAt M δ r ∧̇ successorWitnessesAt M δ D))))

  markAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula K n
  markAt c A γ β = ∃̇ (∃̇ (kPairAt one (s2 γ) (s2 β) ∧̇ (entryAt one zero (s2 c) ∧̇ (var zero ∈̇ var (s2 A)))))

  memberAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula K n
  memberAt c A G β w = ∃̇∈ (var β) (markAt (suc c) (suc A) zero (suc β) ∧̇ entryAt zero (suc w) (suc G))

  decodeStepAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula K n
  decodeStepAt c A G β v = ∀̇
    (((var zero ∈̇ var (suc v)) ⇒̇ memberAt (suc c) (suc A) (suc G) (suc β) zero)
    ∧̇ (memberAt (suc c) (suc A) (suc G) (suc β) zero ⇒̇ (var zero ∈̇ var (suc v))))

  decodingGraphAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula K n
  decodingGraphAt κ′ c A G =
    ∀̇∈ (var G) (∃̇ (∃̇ ((var one ∈̇ var (s3 κ′)) ∧̇ kPairAt two one zero)))
    ∧̇ (coverageAt′ G κ′ ∧̇ ∀̇ (∀̇ (entryAt one zero (s2 G) ⇒̇ decodeStepAt (s2 c) (s2 A) (s2 G) one zero)))

  canonicalOnAt : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
  canonicalOnAt κ′ P Wc = cartesianAt κ′ κ′ P ∧̇ (pairsAt Wc ∧̇ ∀̇ (∀̇
    ((entryAt one zero (s2 Wc) ⇒̇ ((var one ∈̇ var (s2 P)) ∧̇ ((var zero ∈̇ var (s2 P)) ∧̇ canonicalAt one zero)))
    ∧̇ (((var one ∈̇ var (s2 P)) ∧̇ ((var zero ∈̇ var (s2 P)) ∧̇ canonicalAt one zero)) ⇒̇ entryAt one zero (s2 Wc)))))

  codesAt : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
  codesAt A κ′ x = ∃̇ (∃̇ (∃̇ (∃̇ (∃̇
    (canonicalOnAt (s5 κ′) four three ∧̇ (collapseAt′ four three two
      ∧̇ (decodingGraphAt (s5 κ′) two (s5 A) one ∧̇ ((var zero ∈̇ var (s5 κ′)) ∧̇ entryAt zero (s5 x) one))))))))

  codedAt : ∀ {n} → Fin n → Fin n → Formula K n
  codedAt M θ = ∀̇∈ (var M) (∃̇ (∃̇ ((var one ∈̇ var (s3 M))
    ∧̇ ((var zero ∈̇ var (s3 θ)) ∧̇ (boundedAt′ (s3 θ) one ∧̇ codesAt one zero two)))))

  candidateAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula K n
  candidateAt M θ δ r D = ordinalAt θ ∧̇ (limitAt θ ∧̇ (successorCardinalAt D δ
    ∧̇ ((var D ∈̇ var θ) ∧̇ (basePAt M δ θ r D ∧̇ codedAt M θ))))

  groundAt : ∀ {n} → Fin n → Fin n → Formula K n
  groundAt x r = ∃̇ (∃̇ (∃̇ (∃̇ (∃̇
    (kPairAt (s5 r) two one ∧̇ (candidateAt three four two one zero ∧̇ (var (s5 x) ∈̇ var three)))))))

open Syntax public

module Readings {κ} {K : Type κ} (ι : K → S) where

  subset-reading : ∀ {n} (D A : Fin n) (γ : Vec S n) → Sat ι γ (subsetAt′ D A) ≡ (lookup D γ ⊆ˢ lookup A γ)
  subset-reading D A γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  well-order-reading′ : ∀ {n} (A W : Fin n) (γ : Vec S n) → Sat ι γ (wellOrderAt′ A W) ≡ WellOrder (lookup A γ) (lookup W γ)
  well-order-reading′ A W γ = refl

  collapse-reading′ : ∀ {n} (D W F : Fin n) (γ : Vec S n) → Sat ι γ (collapseAt′ D W F) ≡ Collapse (lookup D γ) (lookup W γ) (lookup F γ)
  collapse-reading′ D W F γ = refl

  limit-reading : ∀ {n} (θ : Fin n) (γ : Vec S n) → Sat ι γ (limitAt θ) ≡ Limit (lookup θ γ)
  limit-reading θ γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  pairs-reading : ∀ {n} (X : Fin n) (γ : Vec S n) → Sat ι γ (pairsAt X) ≡ Pairs (lookup X γ)
  pairs-reading X γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  pairs-over-reading : ∀ {n} (δ X : Fin n) (γ : Vec S n) → Sat ι γ (pairsOverAt δ X) ≡ PairsOver (lookup δ γ) (lookup X γ)
  pairs-over-reading δ X γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  image-reading : ∀ {n} (F X Y : Fin n) (γ : Vec S n) → Sat ι γ (imageAt F X Y) ≡ Image (lookup F γ) (lookup X γ) (lookup Y γ)
  image-reading F X Y γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  converse-reading : ∀ {n} (F G : Fin n) (γ : Vec S n) → Sat ι γ (converseAt F G) ≡ Converse (lookup F γ) (lookup G γ)
  converse-reading F G γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  composite-reading : ∀ {n} (F G H : Fin n) (γ : Vec S n) → Sat ι γ (compositeAt F G H) ≡ Composite (lookup F γ) (lookup G γ) (lookup H γ)
  composite-reading F G H γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  membership-on-reading : ∀ {n} (C E : Fin n) (γ : Vec S n) → Sat ι γ (membershipOnAt C E) ≡ MembershipOn (lookup C γ) (lookup E γ)
  membership-on-reading C E γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  image-closed-reading : ∀ {n} (M : Fin n) (γ : Vec S n) → Sat ι γ (imageClosedAt M) ≡ ImageClosed (lookup M γ)
  image-closed-reading M γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  converse-closed-reading : ∀ {n} (M : Fin n) (γ : Vec S n) → Sat ι γ (converseClosedAt M) ≡ ConverseClosed (lookup M γ)
  converse-closed-reading M γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  composite-closed-reading : ∀ {n} (M : Fin n) (γ : Vec S n) → Sat ι γ (compositeClosedAt M) ≡ CompositeClosed (lookup M γ)
  composite-closed-reading M γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  membership-closed-reading : ∀ {n} (M : Fin n) (γ : Vec S n) → Sat ι γ (membershipClosedAt M) ≡ MembershipClosed (lookup M γ)
  membership-closed-reading M γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  collapse-closed-reading : ∀ {n} (M δ : Fin n) (γ : Vec S n) → Sat ι γ (collapseClosedAt M δ) ≡ CollapseClosed (lookup M γ) (lookup δ γ)
  collapse-closed-reading M δ γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  intersection-reading : ∀ {n} (A C D : Fin n) (γ : Vec S n) → Sat ι γ (intersectionAt A C D) ≡ Intersection (lookup A γ) (lookup C γ) (lookup D γ)
  intersection-reading A C D γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  intersection-closed-reading : ∀ {n} (M : Fin n) (γ : Vec S n) → Sat ι γ (intersectionClosedAt M) ≡ IntersectionClosed (lookup M γ)
  intersection-closed-reading M γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  starts-reading : ∀ {n} (p A : Fin n) (γ : Vec S n) → Sat ι γ (startsAt p A) ≡ Starts (lookup p γ) (lookup A γ)
  starts-reading p A γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  restriction-reading : ∀ {n} (F A G : Fin n) (γ : Vec S n) → Sat ι γ (restrictionAt F A G) ≡ Restriction (lookup F γ) (lookup A γ) (lookup G γ)
  restriction-reading F A G γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  restriction-closed-reading : ∀ {n} (M : Fin n) (γ : Vec S n) → Sat ι γ (restrictionClosedAt M) ≡ RestrictionClosed (lookup M γ)
  restriction-closed-reading M γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  closed-reading : ∀ {n} (M δ : Fin n) (γ : Vec S n) → Sat ι γ (closedAt M δ) ≡ ClosedP (lookup M γ) (lookup δ γ)
  closed-reading M δ γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  small-reading : ∀ {n} (δ B : Fin n) (γ : Vec S n) → Sat ι γ (smallAt δ B) ≡ Small (lookup δ γ) (lookup B γ)
  small-reading δ B γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  small-in-reading : ∀ {n} (M δ B : Fin n) (γ : Vec S n) → Sat ι γ (smallInAt M δ B) ≡ SmallIn (lookup M γ) (lookup δ γ) (lookup B γ)
  small-in-reading M δ B γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  bounded-reading : ∀ {n} (θ A : Fin n) (γ : Vec S n) → Sat ι γ (boundedAt′ θ A) ≡ Bounded (lookup θ γ) (lookup A γ)
  bounded-reading θ A γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  cover-reading : ∀ {n} (M δ θ : Fin n) (γ : Vec S n) → Sat ι γ (coverAt M δ θ) ≡ Cover (lookup M γ) (lookup δ γ) (lookup θ γ)
  cover-reading M δ θ γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  approximation-reading : ∀ {n} (M δ θ : Fin n) (γ : Vec S n) → Sat ι γ (approximationAt M δ θ) ≡ Approximation (lookup M γ) (lookup δ γ) (lookup θ γ)
  approximation-reading M δ θ γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  subset-agreement-reading : ∀ {n} (M δ r : Fin n) (γ : Vec S n) → Sat ι γ (subsetAgreementAt M δ r) ≡ SubsetAgreement (lookup M γ) (lookup δ γ) (lookup r γ)
  subset-agreement-reading M δ r γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  successor-witnesses-reading : ∀ {n} (M δ D : Fin n) (γ : Vec S n) → Sat ι γ (successorWitnessesAt M δ D) ≡ SuccessorWitnesses (lookup M γ) (lookup δ γ) (lookup D γ)
  successor-witnesses-reading M δ D γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  base-reading : ∀ {n} (M δ θ r D : Fin n) (γ : Vec S n)
    → Sat ι γ (basePAt M δ θ r D) ≡ BaseP (lookup M γ) (lookup δ γ) (lookup θ γ) (lookup r γ) (lookup D γ)
  base-reading M δ θ r D γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  mark-reading : ∀ {n} (c A γ′ β : Fin n) (γ : Vec S n) → Sat ι γ (markAt c A γ′ β) ≡ Mark (lookup c γ) (lookup A γ) (lookup γ′ γ) (lookup β γ)
  mark-reading c A γ′ β γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  decode-step-reading : ∀ {n} (c A G β v : Fin n) (γ : Vec S n)
    → Sat ι γ (decodeStepAt c A G β v) ≡ DecodeStep (lookup c γ) (lookup A γ) (lookup G γ) (lookup β γ) (lookup v γ)
  decode-step-reading c A G β v γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  decoding-graph-reading : ∀ {n} (κ′ c A G : Fin n) (γ : Vec S n)
    → Sat ι γ (decodingGraphAt κ′ c A G) ≡ DecodingGraph (lookup κ′ γ) (lookup c γ) (lookup A γ) (lookup G γ)
  decoding-graph-reading κ′ c A G γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  canonical-on-reading : ∀ {n} (κ′ P Wc : Fin n) (γ : Vec S n)
    → Sat ι γ (canonicalOnAt κ′ P Wc) ≡ CanonicalOn (lookup κ′ γ) (lookup P γ) (lookup Wc γ)
  canonical-on-reading κ′ P Wc γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  codes-reading : ∀ {n} (A κ′ x : Fin n) (γ : Vec S n) → Sat ι γ (codesAt A κ′ x) ≡ Codes (lookup A γ) (lookup κ′ γ) (lookup x γ)
  codes-reading A κ′ x γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  coded-reading : ∀ {n} (M θ : Fin n) (γ : Vec S n) → Sat ι γ (codedAt M θ) ≡ Coded Codes (lookup M γ) (lookup θ γ)
  coded-reading M θ γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  candidate-reading : ∀ {n} (M θ δ r D : Fin n) (γ : Vec S n)
    → Sat ι γ (candidateAt M θ δ r D) ≡ Candidate (lookup M γ) (lookup θ γ) (lookup δ γ) (lookup r γ) (lookup D γ)
  candidate-reading M θ δ r D γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  ground-at-reading : ∀ {n} (x r : Fin n) (γ : Vec S n) → Sat ι γ (groundAt x r) ≡ GroundPredicate (lookup x γ) (lookup r γ)
  ground-at-reading x r γ = Ω♯⁺≡ (λ h → h) (λ h → h)

open Readings public

groundFormula : PureFormula 2
groundFormula = groundAt zero (suc zero)

ground-reading : (ι : ⊥₀ → S) (x r : S)
  → At._⊨_ ⊥₀ ι (x ∷ r ∷ []) groundFormula ≡ GroundPredicate x r
ground-reading ι x r = Ω♯⁺≡ (λ h → h) (λ h → h)
