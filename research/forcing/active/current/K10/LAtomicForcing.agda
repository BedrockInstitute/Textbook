{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LAtomicForcing {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropView; ↾-reflects )
open import V.Hierarchy {ℓ} using ( 𝒮ᵥ )
open import L.Constructible {ℓ} using ( 𝒮ʟ; isL; Lset; Lset-layer; layer-trans; Lset-mono )
open import L.Axioms.Basic {ℓ} using ( hasPairL; hasUnionL; LsetS; extensionalL; regularityL )
open import L.Axioms.Full {ℓ} lem using ( hasSeparationL )
open import L.Axioms.Power {ℓ} lem using ( hasPowerL )
open import L.Stage {ℓ} lem using ( stage; stage-ord; stage-mem )
open import L.Ordinal {ℓ} using ( bound2 )
open import Forcing.AtomicSyntax 𝒮ʟ using ( EqForce )
open import Forcing.AtomicLocality 𝒮ʟ using ( ClosedNames; transitive-closed; EqMatch )
open import Forcing.AtomicAgreement 𝒮ʟ using ( Supports )
import Forcing.AtomicValueGraphs
import Forcing.AtomicLocality
import Forcing.AtomicAgreement

open hPropView 𝒮ʟ
reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y
reflect x y = ↾-reflects {𝒮 = 𝒮ᵥ} {M = isL} {a = x} {b = y}

realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩
realize x y = cong fst

module Conditions = Forcing.AtomicValueGraphs.WithSeparation 𝒮ʟ
  (λ {a} {b} → extensionalL {a = a} {b = b}) hasSeparationL
open Conditions public
  using ( equalityConditions; equalityConditions-reading; membershipConditions; membershipConditions-reading )


module Locality = Forcing.AtomicLocality.WithOperations 𝒮ʟ reflect realize
  hasPairL hasSeparationL hasUnionL hasPowerL using ( module OnClosedNames )

module ForSets (s t : S) where

  private
    common = bound2 (stage (fst s) (snd s)) (stage (fst t) (snd t))
      (stage-ord (fst s) (snd s)) (stage-ord (fst t) (snd t))

  support : S
  support = LsetS (fst common) (fst (snd common))

  left-supported : ⟨ s ∈ˢ support ⟩
  left-supported = Lset-mono (fst (snd (snd common))) (stage-mem (fst s) (snd s))

  right-supported : ⟨ t ∈ˢ support ⟩
  right-supported = Lset-mono (snd (snd (snd common))) (stage-mem (fst t) (snd t))

  support-transitive : Transitive (λ x → x ∈ˢ support)
  support-transitive {x} {y} = layer-trans (Lset-layer (fst common)) {x = fst x} {y = fst y}

  support-closed : ⟨ ClosedNames support ⟩
  support-closed = transitive-closed support
    (λ {x} {y} hy hx → support-transitive {x = x} {y = y} hy hx)


supports : (s t : S) → ⟨ Supports s t ⟩
supports s t = ∣ Sets.support , Sets.support-closed , Sets.left-supported , Sets.right-supported ∣₁
  where
  module Sets = ForSets s t using ( left-supported; right-supported; support; support-closed )

module Recursive = Forcing.AtomicAgreement.WithOperations 𝒮ʟ reflect realize
  hasPairL hasSeparationL hasUnionL hasPowerL regularityL supports using ( module AtOrder )

module ForNames (B R z s t : S) where

  open ForSets s t public
  module Equation = Locality.OnClosedNames B R z support support-closed using ( eqForce-unfold )
  module Agreement = Recursive.AtOrder B R z using ( equality-agreement; module Evaluation )

  eqForce-unfold : (p : S) → EqForce B R z p s t
    ≡ ((p ∈ˢ B) ⊓ (EqMatch false B R z p s t ⊓ EqMatch true B R z p t s))
  eqForce-unfold p = Equation.eqForce-unfold p s t left-supported right-supported

  equality-agreement : (p : S)
    → EqForce B R z p s t ≡ Agreement.Evaluation.equality p s t
  equality-agreement p = Agreement.equality-agreement p s t
