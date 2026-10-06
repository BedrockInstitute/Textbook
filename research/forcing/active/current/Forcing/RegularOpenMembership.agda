{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenMembership {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.Names
import Forcing.RegularOpenEquality

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects )
  private module Valid = Forcing.Names.WithEquality 𝒮 equality-reflects (OrdinaryZFC.equality-realizes model) using ( name-entry )
  private module Equality = Forcing.RegularOpenEquality.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Comparison = Equality.AtOrder P T w given
    module Match = Comparison.Match using ( forward-entry-in; positive-above; positive-from-image; module Density; module Names; module Refinement; module Target; module TargetAtomic )
    module Names = Match.Names
    open Names using ( B; R; z; to-boolean; to-boolean-valid; forward-entry )
    open Match.Density using ( principal; principal-member; principal-monotone )

    abstract
      forward : (s t : S) → ⟨ Name P s ⟩ → ⟨ Name P t ⟩
        → (p : S) → ⟨ Positive P w p ⟩ → ⟨ MemForce P T w p s t ⟩
        → ⟨ MemForce B R z (principal p) (to-boolean s) (to-boolean t) ⟩
      forward s t hs ht p hp forced = principal-member p , λ q hq → rec₁
        ⟨ ∃[ u ∶ S ] ∃[ a ∶ S ] ∃[ b ∶ S ] Below B R z u q
          ⊓ (Entry a b (to-boolean t) ⊓ (Entry u b R ⊓ EqForce B R z u (to-boolean s) a)) ⟩isProp
        (λ { (r , hrp , image) → map₁ (λ { (v , names) → principal v ,
          map₁ (λ { (a , coefficients) → to-boolean a , map₁
            (λ { (b , hvr , hab , hvb , equal) → principal b ,
              Match.Target.below-trans q (principal r) (principal v) (fst hq)
                (principal-monotone v r (fst hvr , fst (snd hvr)) (fst hrp , fst (snd hrp))
                  (snd (snd hvr))) image ,
              Match.forward-entry-in t a b hab (snd (Valid.name-entry P t a b ht hab)) ,
              snd (snd (principal-monotone v b (fst hvr , fst (snd hvr))
                (Match.positive-above b v (snd (Valid.name-entry P t a b ht hab))
                  (fst hvr , fst (snd hvr) , hvb)) hvb)) ,
              subst ⟨_⟩ (Comparison.equality s a hs
                (fst (Valid.name-entry P t a b ht hab)) v (fst hvr , fst (snd hvr))) equal })
            coefficients }) names }) (snd forced r hrp) })
        (Match.Refinement.refine p q hp hq)

      backward : (s t : S) → ⟨ Name P s ⟩ → ⟨ Name P t ⟩
        → (p : S) → ⟨ Positive P w p ⟩
        → ⟨ MemForce B R z (principal p) (to-boolean s) (to-boolean t) ⟩
        → ⟨ MemForce P T w p s t ⟩
      backward s t hs ht p hp forced = fst hp , λ q hq → rec₁
        ⟨ ∃[ r ∶ S ] ∃[ a ∶ S ] ∃[ b ∶ S ] Below P T w r q
          ⊓ (Entry a b t ⊓ (Entry r b T ⊓ EqForce P T w r s a)) ⟩isProp
        (λ { (u , names) → rec₁ ⟨ goal q ⟩isProp
          (λ { (a′ , coefficients) → rec₁ ⟨ goal q ⟩isProp
            (λ { (b′ , hu , entry , bound , equal) → rec₁ ⟨ goal q ⟩isProp
              (λ { (a , originalCoefficients) → rec₁ ⟨ goal q ⟩isProp
                (λ { (b , hab , equalA , hb , equalB) → from-entry q hq u a b hu hab hb
                  (subst (λ v → ⟨ Entry u v R ⟩) (equality-reflects b′ (principal b) equalB) bound)
                  (subst (λ v → ⟨ EqForce B R z u (to-boolean s) v ⟩)
                    (equality-reflects a′ (to-boolean a) equalA) equal) }) originalCoefficients })
              (subst ⟨_⟩ (forward-entry t a′ b′) entry) }) coefficients }) names })
        (snd forced (principal q) (principal-monotone q p (fst hq , fst (snd hq)) hp (snd (snd hq))))
        where
        goal : S → hProp ℓ
        goal q = ∃[ r ∶ S ] ∃[ a ∶ S ] ∃[ b ∶ S ] Below P T w r q
          ⊓ (Entry a b t ⊓ (Entry r b T ⊓ EqForce P T w r s a))

        from-entry : (q : S) → ⟨ Below P T w q p ⟩ → (u a b : S)
          → ⟨ Below B R z u (principal q) ⟩ → ⟨ Entry a b t ⟩ → ⟨ b ∈ˢ P ⟩
          → ⟨ Entry u (principal b) R ⟩ → ⟨ EqForce B R z u (to-boolean s) (to-boolean a) ⟩
          → ⟨ goal q ⟩
        from-entry q hq u a b hu hab hb bound equal = map₁
          (λ { (r , hrq , hrb , image) → r , ∣ a , ∣ b , hrq , hab , snd (snd hrb) ,
            subst ⟨_⟩ (sym (Comparison.equality s a hs
              (fst (Valid.name-entry P t a b ht hab)) r (fst hrq , fst (snd hrq))))
              (Match.TargetAtomic.equality-lower (to-boolean s) (to-boolean a)
                (to-boolean-valid s) (to-boolean-valid a) u (principal r) (fst hu) image equal) ∣₁ ∣₁ })
          (Match.Refinement.refine-two q b u (fst hq , fst (snd hq))
            (Match.positive-from-image b u hb (fst hu , fst (snd hu) , bound))
            hu (fst hu , fst (snd hu) , bound))

      membership : (s t : S) → ⟨ Name P s ⟩ → ⟨ Name P t ⟩
        → (p : S) → ⟨ Positive P w p ⟩
        → MemForce P T w p s t ≡ MemForce B R z (principal p) (to-boolean s) (to-boolean t)
      membership s t hs ht p hp = ⇔toPath (forward s t hs ht p hp) (backward s t hs ht p hp)
