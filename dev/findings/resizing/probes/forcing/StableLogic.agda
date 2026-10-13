{-# OPTIONS --cubical --safe --guardedness #-}
-- NOT CHECKED IN THIS TREE. Needs the forcing doctrine modules Forcing.Doctrine.Frame,
-- Forcing.Doctrine.Regular and Forcing.Doctrine.Generic of branch research/forcing (staging
-- tree research/forcing/active/next/, src at ff21a89c), which this branch does not have.
-- Last checked 2026-10-12 against a copy of that src (round 3 of the stable-truth study).
-- Probe support (2026-10-12): the stable reading for an arbitrary carrier of level ℓ+1.
-- Truth values Ω⁺ = Ω♯ (ℓ-suc ℓ) are propositions at level ℓ+1 that are stable under
-- double negation; ∨ = ¬¬⊎ and ∃ = ¬¬Σ.  Nothing in this file assumes a resizing atom.
open import Base.Prelude
module StableLogic {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; hProp♯≡; isSetHProp♯; stable→null; nullΠ; null∧; null⇒; null⊤; null⊥; null¬ )
open import FOL.Hyperdoctrine using ( TruthValues )
open import FOL.ZFStructure using ( ZFStructure )
open import Forcing.Doctrine.Frame using ( NegLogic )
open import Cubical.Foundations.HLevels using ( isSetΠ )
import Cubical.HITs.SetQuotients as SQ
open import Cubical.Relation.Binary.Base using ( module BinaryRelation )

Ω⁺ : Type (ℓ-suc (ℓ-suc ℓ))
Ω⁺ = Ω♯ (ℓ-suc ℓ)

-- a proposition null at its own level is stable: test nullness on itself
stable : (Q : Ω⁺) → ⟨ ¬ ¬ Q .fst ⟩ → ⟨ Q ⟩♯
stable Q nn = Q .snd (Q .fst) nn (λ q → q)

mk : (Q : hProp (ℓ-suc ℓ)) → (⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩) → Ω⁺
mk Q st = Q , stable→null (ℓ-suc ℓ) Q st

Ω⁺≡ : {A B : Ω⁺} → (⟨ A ⟩♯ → ⟨ B ⟩♯) → (⟨ B ⟩♯ → ⟨ A ⟩♯) → A ≡ B
Ω⁺≡ = hProp♯≡ {ℓ-suc ℓ} {ℓ-suc ℓ}

isSetΩ⁺ : isSet Ω⁺
isSetΩ⁺ = isSetHProp♯ (ℓ-suc ℓ) (ℓ-suc ℓ)

isPropΩ⁺ : (A : Ω⁺) → isProp ⟨ A ⟩♯
isPropΩ⁺ A = A .fst .snd

⊤⁺ ⊥⁺ : Ω⁺
⊤⁺ = ⊤ , null⊤ (ℓ-suc ℓ)
⊥⁺ = ⊥ , null⊥ (ℓ-suc ℓ)

infixr 12 _∧⁺_ _∨⁺_
infixr 10 _⇒⁺_
infix  13 ¬⁺_

_∧⁺_ _⇒⁺_ _∨⁺_ : Ω⁺ → Ω⁺ → Ω⁺
A ∧⁺ B = (A .fst ∧ B .fst) , null∧ (ℓ-suc ℓ) (A .fst) (B .fst) (A .snd) (B .snd)
A ⇒⁺ B = (A .fst ⇒ B .fst) , null⇒ (ℓ-suc ℓ) (A .fst) (B .fst) (B .snd)
A ∨⁺ B = (¬ ¬ (A .fst ∨ B .fst)) , null¬ (ℓ-suc ℓ) (¬ (A .fst ∨ B .fst))

-- the negation of any proposition of level ℓ+1 is stable
¬⁺_ : hProp (ℓ-suc ℓ) → Ω⁺
¬⁺ P = (¬ P) , null¬ (ℓ-suc ℓ) P

∀⁺ ∃⁺ : {X : Type (ℓ-suc ℓ)} → (X → Ω⁺) → Ω⁺
∀⁺ {X} F = (∀[ x ∶ X ] F x .fst) , nullΠ (ℓ-suc ℓ) (λ x → F x .fst) (λ x → F x .snd)
∃⁺ {X} F = (¬ ¬ (∃[ x ∶ X ] F x .fst)) , null¬ (ℓ-suc ℓ) (¬ (∃[ x ∶ X ] F x .fst))

-- stable identity of a set, packaged as a truth value
Stable≡ : Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
Stable≡ X = (x y : X) → ((x ≡ y → ⊥₀) → ⊥₀) → x ≡ y

module Identity {X : Type (ℓ-suc ℓ)} (setX : isSet X) (st : Stable≡ X) where
  infix 20 _≈⁺_
  _≈⁺_ : X → X → Ω⁺
  x ≈⁺ y = mk ((x ≡ y) , setX x y) (st x y)

-- the truth-value object of the stable reading over a carrier X
stableTruth : (X : Type (ℓ-suc ℓ)) → TruthValues X Ω⁺ (ℓ-suc ℓ)
stableTruth X = record
  { isSetΩ = isSetΩ⁺
  ; ⟨_⟩ = ⟨_⟩♯ ; ⟨_⟩isProp = isPropΩ⁺
  ; Ω-ext = Ω⁺≡
  ; ⊤ = ⊤⁺ ; ⊥ = ⊥⁺ ; _∧_ = _∧⁺_ ; _∨_ = _∨⁺_ ; _⇒_ = _⇒⁺_
  ; ⊤-in = tt* ; ⊥-out = ⊥*-rec
  ; ∧-in = _,_ ; ∧-fst = fst ; ∧-snd = snd
  ; ∨-inl = λ a k → k ∣ inl a ∣₁ ; ∨-inr = λ b k → k ∣ inr b ∣₁
  ; ∨-elim = λ {a} {b} {c} f g nn → stable c λ nc →
      nn (rec₁ isProp⊥ (⊎-rec (λ x → nc (f x)) (λ y → nc (g y))))
  ; ⇒-intro = λ f → f ; ⇒-elim = λ f → f
  ; ∃[_] = ∃⁺ ; ∀[_] = ∀⁺
  ; ∃-intro = λ x fx k → k ∣ x , fx ∣₁
  ; ∃-elim = λ {f} {c} g nn → stable c λ nc → nn (rec₁ isProp⊥ λ u → nc (g (u .fst) (u .snd)))
  ; ∀-intro = λ f → f ; ∀-elim = λ f → f }

-- internal excluded middle for every truth value, with no assumption
classical : (X : Type (ℓ-suc ℓ)) → TruthValues.isClassical (stableTruth X)
classical X a k = k ∣ inr (λ x → ⊥₀-rec (k ∣ inl x ∣₁)) ∣₁

-- the negative logic of the D3 doctrine, read with stable truth values
stableLogic : NegLogic (ℓ-suc (ℓ-suc ℓ)) (ℓ-suc ℓ) (ℓ-suc ℓ)
stableLogic = record
  { Ω = Ω⁺ ; isSetΩ = isSetΩ⁺ ; ⟨_⟩ = ⟨_⟩♯ ; ⟨_⟩isProp = isPropΩ⁺
  ; Ω-ext = Ω⁺≡ ; ⊤ = ⊤⁺ ; ⊥ = ⊥⁺ ; _∧_ = _∧⁺_ ; _⇒_ = _⇒⁺_
  ; ⊤-in = tt* ; ⊥-out = ⊥*-rec ; ∧-in = _,_ ; ∧-fst = fst ; ∧-snd = snd
  ; ⇒-intro = λ f → f ; ⇒-elim = λ f → f
  ; Π = ∀⁺ ; Π-intro = λ f → f ; Π-elim = λ f → f }

------------------------------------------------------------------------
-- The carrier of a generic extension in the stable reading: a set quotient of names by
-- a stable equivalence relation (forced equality at a filter).  The stable reading asks
-- only for a set with stable identity and Ω⁺-valued membership, so no sheaf constructor
-- (glue, sep of Forcing.SheafQuotient) is needed and the carrier stays at level ℓ+1.

module Quotient (N : Type (ℓ-suc ℓ)) (isSetN : isSet N) (R : N → N → Ω⁺)
  (equiv : BinaryRelation.isEquivRel (λ x y → ⟨ R x y ⟩♯)) where

  Q : Type (ℓ-suc ℓ)
  Q = N SQ./ (λ x y → ⟨ R x y ⟩♯)

  cls : N → Q
  cls = SQ.[_]

  isSetQ : isSet Q
  isSetQ = SQ.squash/

  related : (x y : N) → ⟨ R x y ⟩♯ → cls x ≡ cls y
  related = SQ.eq/

  effective⁺ : (x y : N) → cls x ≡ cls y → ⟨ R x y ⟩♯
  effective⁺ = SQ.effective (λ x y → isPropΩ⁺ (R x y)) equiv

  -- identity of the quotient is stable because the relation is
  stable≡Q : Stable≡ Q
  stable≡Q = SQ.elimProp2 (λ u v → isPropΠ λ _ → SQ.squash/ u v)
    λ x y nn → SQ.eq/ x y (stable (R x y) λ k → nn λ p → k (effective⁺ x y p))

  surjective : (u : Q) → ∥ Σ[ x ∶ N ] (cls x ≡ u) ∥₁
  surjective = SQ.[]surjective

  -- every class has a representative, in the ¬¬ sense of the stable existential
  representative : (u : Q) → ((Σ[ x ∶ N ] (cls x ≡ u)) → ⊥₀) → ⊥₀
  representative u k = rec₁ isProp⊥ k (surjective u)

  open Identity isSetQ stable≡Q public renaming ( _≈⁺_ to _≈Q_ )

  module Membership (M : N → N → Ω⁺)
    (M-left  : {x x' y : N} → ⟨ R x x' ⟩♯ → ⟨ M x y ⟩♯ → ⟨ M x' y ⟩♯)
    (M-right : {x y y' : N} → ⟨ R y y' ⟩♯ → ⟨ M x y ⟩♯ → ⟨ M x y' ⟩♯) where

    open BinaryRelation.isEquivRel equiv using ( symmetric )

    private
      memˡ : N → Q → Ω⁺
      memˡ x = SQ.rec isSetΩ⁺ (M x) λ y y' r → Ω⁺≡ (M-right r) (M-right (symmetric y y' r))

      memˡ-resp : (x x' : N) → ⟨ R x x' ⟩♯ → memˡ x ≡ memˡ x'
      memˡ-resp x x' r = funExt (SQ.elimProp (λ _ → isSetΩ⁺ _ _)
        λ y → Ω⁺≡ (M-left r) (M-left (symmetric x x' r)))

    infix 20 _∈Q_
    _∈Q_ : Q → Q → Ω⁺
    _∈Q_ = SQ.rec (isSetΠ λ _ → isSetΩ⁺) memˡ memˡ-resp

    𝒬 : ZFStructure (ℓ-suc ℓ) Ω⁺
    𝒬 = record { S = Q ; isSetS = isSetQ ; _≈ˢ_ = _≈Q_ ; _∈ˢ_ = _∈Q_ }
