{-# OPTIONS --cubical --safe --guardedness #-}

module Forcing.QuotientNameEquivalence where

open import Base.Prelude
open import Cubical.HITs.SetQuotients.Base using ( _/_; [_]; eq/; squash/ )
open import Cubical.HITs.SetQuotients.Properties using ( rec; elimProp; elimProp2 )

module FromNames {ℓ} (A B : Type ℓ) (R : A → A → Type ℓ) (T : B → B → Type ℓ)
  (f : A → B) (g : B → A)
  (respects-f : (a b : A) → R a b → T (f a) (f b))
  (respects-g : (a b : B) → T a b → R (g a) (g b))
  (roundtrip-A : (a : A) → R (g (f a)) a)
  (roundtrip-B : (b : B) → T (f (g b)) b) where

  forward : A / R → B / T
  forward = rec {R = R} squash/ (λ a → [ f a ]) (λ a b equal → eq/ (f a) (f b) (respects-f a b equal))

  backward : B / T → A / R
  backward = rec {R = T} squash/ (λ b → [ g b ]) (λ a b equal → eq/ (g a) (g b) (respects-g a b equal))

  source-roundtrip : (a : A / R) → backward (forward a) ≡ a
  source-roundtrip = elimProp (λ a → squash/ (backward (forward a)) a)
    (λ a → eq/ (g (f a)) a (roundtrip-A a))

  target-roundtrip : (b : B / T) → forward (backward b) ≡ b
  target-roundtrip = elimProp (λ b → squash/ (forward (backward b)) b)
    (λ b → eq/ (f (g b)) b (roundtrip-B b))

  equivalence : A / R ≃ B / T
  equivalence = isoToEquiv (iso forward backward target-roundtrip source-roundtrip)

  equality-agreement : (a b : A / R)
    → ((a ≡ b) , squash/ a b) ≡ ((forward a ≡ forward b) , squash/ (forward a) (forward b))
  equality-agreement a b = ⇔toPath (cong forward)
    (λ equal → sym (source-roundtrip a) ∙ cong backward equal ∙ source-roundtrip b)

  module WithMembership (M : A / R → A / R → hProp ℓ) (N : B / T → B / T → hProp ℓ)
    (on-names : (a b : A) → M [ a ] [ b ] ≡ N [ f a ] [ f b ]) where

    membership-agreement : (a b : A / R) → M a b ≡ N (forward a) (forward b)
    membership-agreement = elimProp2
      (λ a b → isSetHProp (M a b) (N (forward a) (forward b))) on-names
