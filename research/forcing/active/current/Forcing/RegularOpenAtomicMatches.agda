{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenAtomicMatches {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce )
open import Forcing.AtomicLocality 𝒮 using ( OrientedEq; EqMatch; EqWitness )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOperations
import Forcing.ConditionOrder
import Forcing.AtomicEquivalence
import Forcing.RegularOpenNames
import Forcing.RegularOpenRefinement

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasPair; hasPower; hasSeparation; hasUnion )
  module Atomic = Forcing.AtomicEquivalence.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtOrder; module Names )
  private module Constructions = Forcing.RegularOpenNames.FromZFC 𝒮 model lem using ( module AtOrder )
  private module Refinements = Forcing.RegularOpenRefinement.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Names = Constructions.AtOrder P T w given
    module Refinement = Refinements.AtOrder P T w given using ( below-member; refine-two; member-below; refine )
    module Density = Names.Density using ( principal; principal-dense; principal-member; principal-monotone; principal-positive; module Completion )
    module Completion = Density.Completion
    open Names using ( B; R; z; order; to-boolean; forward-entry; to-boolean-valid )
    open Density using ( principal; principal-member; principal-positive; principal-monotone; principal-dense )
    module Source = Forcing.ConditionOrder.AtOrder 𝒮 P T w given using ( Neg; below-refl )
    module Target = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Lower; Neg; below-refl; below-trans; neg-lower )
    module SourceAtomic = Atomic.AtOrder P T w given
    module TargetAtomic = Atomic.AtOrder B R z order using ( equality-lower; unfold; reflexive )

    positive-above : (p q : S) → ⟨ p ∈ˢ P ⟩ → ⟨ Below P T w q p ⟩ → ⟨ Positive P w p ⟩
    positive-above p q hp hq = hp , λ equal → fst (snd hq)
      (ConditionOrder.zero-only given q (fst hq)
        (subst (λ v → ⟨ Entry q v T ⟩) (equality-reflects p w equal) (snd (snd hq))))

    principal-member-positive : (p q : S) → ⟨ p ∈ˢ P ⟩
      → ⟨ q ∈ˢ principal p ⟩ → ⟨ Positive P w p ⟩
    principal-member-positive p q hp member = hp , λ equal → snd parsed q
      (Source.below-refl q (fst (fst parsed)) (snd (fst parsed)))
      (λ r hr hrp → snd (positive-above p r hp hrp) equal)
      where
      parsed = subst ⟨_⟩ (Completion.principal-reading p q) member

    positive-from-image : (p u : S) → ⟨ p ∈ˢ P ⟩
      → ⟨ Below B R z u (principal p) ⟩ → ⟨ Positive P w p ⟩
    positive-from-image p u hp below = rec₁ ⟨ Positive P w p ⟩isProp
      (λ { (q , hq , hqu) → principal-member-positive p q hp
        (Refinement.below-member q (principal p) hq
          (Target.below-trans (principal p) u (principal q) (principal-member p) hqu below)) })
      (principal-dense u (fst below , fst (snd below)))

    forward-entry-in : (s a b : S) → ⟨ Entry a b s ⟩ → ⟨ b ∈ˢ P ⟩
      → ⟨ Entry (to-boolean a) (principal b) (to-boolean s) ⟩
    forward-entry-in s a b entry hb = subst ⟨_⟩
      (sym (forward-entry s (to-boolean a) (principal b)))
      ∣ a , ∣ b , entry , equality-realizes (to-boolean a) (to-boolean a) refl , hb ,
        equality-realizes (principal b) (principal b) refl ∣₁ ∣₁

    oriented-lower : (k : Bool) (a d u v : S) → ⟨ u ∈ˢ B ⟩ → ⟨ Below B R z v u ⟩
      → ⟨ OrientedEq k B R z u (to-boolean a) (to-boolean d) ⟩
      → ⟨ OrientedEq k B R z v (to-boolean a) (to-boolean d) ⟩
    oriented-lower false a d u v = TargetAtomic.equality-lower
      (to-boolean a) (to-boolean d) (to-boolean-valid a) (to-boolean-valid d) u v
    oriented-lower true a d u v = TargetAtomic.equality-lower
      (to-boolean d) (to-boolean a) (to-boolean-valid d) (to-boolean-valid a) u v

    ChildComparison : Bool → S → S → Type (ℓ-suc ℓ)
    ChildComparison k s t = (a b d c : S) → ⟨ Entry a b s ⟩ → ⟨ Entry d c t ⟩
      → (p : S) → ⟨ Positive P w p ⟩
      → OrientedEq k P T w p a d
        ≡ OrientedEq k B R z (principal p) (to-boolean a) (to-boolean d)

    abstract
      forward-match : (k : Bool) (s t : S) → ⟨ Name P s ⟩ → ⟨ Name P t ⟩
        → ChildComparison k s t → (p : S) → ⟨ Positive P w p ⟩
        → ⟨ EqMatch k P T w p s t ⟩
        → ⟨ EqMatch k B R z (principal p) (to-boolean s) (to-boolean t) ⟩
      forward-match k s t hs ht compare p hp match a′ b′ entry q hq hqb = rec₁
        ⟨ EqWitness k B R z q a′ (to-boolean t) ⟩isProp
        (λ { (a , coefficients) → rec₁ ⟨ EqWitness k B R z q a′ (to-boolean t) ⟩isProp
          (λ { (b , hab , equalA , hb , equalB) → subst
            (λ v → ⟨ EqWitness k B R z q v (to-boolean t) ⟩)
            (sym (equality-reflects a′ (to-boolean a) equalA))
            (from-entry a b hab hb
              (subst (λ v → ⟨ Entry q v R ⟩) (equality-reflects b′ (principal b) equalB) hqb)) })
          coefficients }) (subst ⟨_⟩ (forward-entry s a′ b′) entry)
        where
        from-entry : (a b : S) → ⟨ Entry a b s ⟩ → ⟨ b ∈ˢ P ⟩
          → ⟨ Entry q (principal b) R ⟩ → ⟨ EqWitness k B R z q (to-boolean a) (to-boolean t) ⟩
        from-entry a b hab hb bound = rec₁
          ⟨ EqWitness k B R z q (to-boolean a) (to-boolean t) ⟩isProp
          (λ { (r , hrp , hrb , image) → map₁ (λ { (v , names) → principal v ,
            map₁ (λ { (d , coefficients) → to-boolean d , map₁
              (λ { (c , hvr , hdc , hvc , equal) → principal c ,
                Target.below-trans q (principal r) (principal v) (fst hq)
                  (principal-monotone v r (fst hvr , fst (snd hvr))
                    (fst hrp , fst (snd hrp)) (snd (snd hvr))) image ,
                forward-entry-in t d c hdc (snd (Atomic.Names.name-entry P t d c ht hdc)) ,
                snd (snd (principal-monotone v c (fst hvr , fst (snd hvr))
                  (positive-above c v (snd (Atomic.Names.name-entry P t d c ht hdc))
                    (fst hvr , fst (snd hvr) , hvc)) hvc)) ,
                subst ⟨_⟩ (compare a b d c hab hdc v (fst hvr , fst (snd hvr))) equal })
              coefficients }) names }) (match a b hab r hrp (snd (snd hrb))) })
          (Refinement.refine-two p b q hp
            (positive-from-image b q hb (fst hq , fst (snd hq) , bound))
            hq (fst hq , fst (snd hq) , bound))

      backward-match : (k : Bool) (s t : S) → ⟨ Name P s ⟩ → ⟨ Name P t ⟩
        → ChildComparison k s t → (p : S) → ⟨ Positive P w p ⟩
        → ⟨ EqMatch k B R z (principal p) (to-boolean s) (to-boolean t) ⟩
        → ⟨ EqMatch k P T w p s t ⟩
      backward-match k s t hs ht compare p hp match a b hab q hq hqb = rec₁
        ⟨ EqWitness k P T w q a t ⟩isProp
        (λ { (u , names) → rec₁ ⟨ EqWitness k P T w q a t ⟩isProp
          (λ { (d′ , coefficients) → rec₁ ⟨ EqWitness k P T w q a t ⟩isProp
            (λ { (c′ , huq , entry , bound , equal) → rec₁ ⟨ EqWitness k P T w q a t ⟩isProp
              (λ { (d , sourceCoefficients) → rec₁ ⟨ EqWitness k P T w q a t ⟩isProp
                (λ { (c , hdc , equalD , hc , equalC) → from-entry u d c huq hdc hc
                  (subst (λ v → ⟨ Entry u v R ⟩) (equality-reflects c′ (principal c) equalC) bound)
                  (subst (λ v → ⟨ OrientedEq k B R z u (to-boolean a) v ⟩)
                    (equality-reflects d′ (to-boolean d) equalD) equal) }) sourceCoefficients })
              (subst ⟨_⟩ (forward-entry t d′ c′) entry) }) coefficients }) names })
        (match (to-boolean a) (principal b) (forward-entry-in s a b hab hb)
          (principal q) (principal-monotone q p positiveQ hp (snd (snd hq)))
          (snd (snd (principal-monotone q b positiveQ
            (positive-above b q hb (fst hq , fst (snd hq) , hqb)) hqb))))
        where
        hb : ⟨ b ∈ˢ P ⟩
        hb = snd (Atomic.Names.name-entry P s a b hs hab)
        positiveQ : ⟨ Positive P w q ⟩
        positiveQ = fst hq , fst (snd hq)

        from-entry : (u d c : S) → ⟨ Below B R z u (principal q) ⟩
          → ⟨ Entry d c t ⟩ → ⟨ c ∈ˢ P ⟩ → ⟨ Entry u (principal c) R ⟩
          → ⟨ OrientedEq k B R z u (to-boolean a) (to-boolean d) ⟩
          → ⟨ EqWitness k P T w q a t ⟩
        from-entry u d c hu hdc hc bound equal = map₁
          (λ { (r , hrq , hrc , image) → r , ∣ d , ∣ c , hrq , hdc , snd (snd hrc) ,
            subst ⟨_⟩ (sym (compare a b d c hab hdc r (fst hrq , fst (snd hrq))))
              (oriented-lower k a d u (principal r) (fst hu) image equal) ∣₁ ∣₁ })
          (Refinement.refine-two q c u positiveQ
            (positive-from-image c u hc (fst hu , fst (snd hu) , bound))
            hu (fst hu , fst (snd hu) , bound))
