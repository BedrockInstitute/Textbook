{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.GenericQuotient {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Filter; Generic )
import Forcing.Doctrine.Frame
import Forcing.AtomicEquivalence
import Forcing.AtomicRegularity
import Forcing.Names
import Forcing.Logic
import Forcing.Doctrine.Quotient
import Forcing.QuotientCarrier
open import Forcing.Stable using ( ⊥̃; _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯ )
open import Base.InternalClassical using ( Stable≡ )
open import Cubical.HITs.SetQuotients using ( [_] )
open import Cubical.Relation.Binary.Base using ( module BinaryRelation )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry; module WithOperations )
  module Supports = Names.WithOperations pairing unite using ( name-empty )

  module AtFilter (B R z : S) (order : ConditionOrder B R z) (U : S → Ω♯ (ℓ-suc ℓ)) (filter : Filter B R z U) where

    module Equality = Equivalence.AtOrder B R z order using ( equality-lower; membership-left; membership-right; reflexive; symmetric; transitive; membership-entry )
    module Regularity = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-lower )
    module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Cond; Name♯; Below♯; memF; eqF; site; filter )

    ValidName : Type (ℓ-suc ℓ)
    ValidName = Logic.Name♯

    isSetValidName : isSet ValidName
    isSetValidName = isSetΣ isSetS λ x → isProp→isSet ⟨ Name B x .fst ⟩isProp

    𝒻 = Logic.filter U filter
    open Forcing.Doctrine.Frame.Filter 𝒻 using ( G-inh; G-dir; gt-in; gt-out )
    module Q = Forcing.Doctrine.Quotient.AtFilter {ℓ} Logic.site isSetValidName 𝒻 using ( _≈ᴳ_; _∈ᴳ_; Congruence; module Congruence )

    NameEquality NameMembership : ValidName → ValidName → Ω♯ (ℓ-suc ℓ)
    NameEquality = Q._≈ᴳ_
    NameMembership = Q._∈ᴳ_

    private
      lower≈ : (s t : ValidName) (p q : Logic.Cond) → ⟨ Logic.Below♯ q p ⟩♯ → ⟨ Logic.eqF s t p ⟩♯ → ⟨ Logic.eqF s t q ⟩♯
      lower≈ s t p q = Equality.equality-lower (fst s) (fst t) (snd s) (snd t) (fst p) (fst q) (fst (snd p))

      lower∈ : (s t : ValidName) (p q : Logic.Cond) → ⟨ Logic.Below♯ q p ⟩♯ → ⟨ Logic.memF s t p ⟩♯ → ⟨ Logic.memF s t q ⟩♯
      lower∈ s t p q = Regularity.membership-lower (fst s) (fst t) (fst p) (fst q) (fst (snd p))

    congruence : Q.Congruence
    congruence = record
      { equivalence = BinaryRelation.equivRel
        (λ a → gt-in {f = eqF a a} λ H → G-inh λ c g → H c g (Equality.reflexive (fst c) (fst a) (fst (snd c)) (snd a)))
        (λ a b h → gt-in {f = eqF b a} λ H → gt-out {f = eqF a b} h λ c g e →
          H c g (Equality.symmetric (fst c) (fst a) (fst b) (snd a) (snd b) e))
        (λ a b d h k → gt-in {f = eqF a d} λ H → gt-out {f = eqF a b} h λ p gp e →
          gt-out {f = eqF b d} k λ q gq f → G-dir {p} {q} gp gq λ r gr rp rq →
            H r gr (Equality.transitive (fst r) (fst a) (fst b) (fst d) (snd a) (snd b) (snd d)
              (lower≈ a b p r rp e) (lower≈ b d q r rq f)))
      ; ∈-left = λ {x} {x'} {y} h k → gt-in {f = memF x' y} λ H → gt-out {f = eqF x x'} h λ p gp e →
          gt-out {f = memF x y} k λ q gq m → G-dir {p} {q} gp gq λ r gr rp rq →
            H r gr (Equality.membership-left (fst r) (fst x) (fst x') (fst y) (snd x) (snd x') (snd y)
              (lower≈ x x' p r rp e) (lower∈ x y q r rq m))
      ; ∈-right = λ {x} {y} {y'} h k → gt-in {f = memF x y'} λ H → gt-out {f = eqF y y'} h λ p gp e →
          gt-out {f = memF x y} k λ q gq m → G-dir {p} {q} gp gq λ r gr rp rq →
            H r gr (Equality.membership-right (fst r) (fst x) (fst y) (fst y') (snd x) (snd y) (snd y')
              (lower≈ y y' p r rp e) (lower∈ x y q r rq m)) }
      where open Logic using ( memF; eqF )

    private module Classes = Forcing.QuotientCarrier ValidName NameEquality (Q.Congruence.equivalence congruence) using ( Q; stable≡Q; representative; Rel; rel-lookup; module Structure )
    private module Carried = Classes.Structure NameMembership (λ {x} {x'} {y} → Q.Congruence.∈-left congruence {x} {x'} {y}) (λ {x} {y} {y'} → Q.Congruence.∈-right congruence {x} {y} {y'}) using ( membership; structure; value-equality; value-membership; Sat; module WithIota )
    open Carried public using ( Sat; module WithIota )
    open Classes public using ( Rel; rel-lookup )

    Carrier : Type (ℓ-suc ℓ)
    Carrier = Classes.Q

    value : ValidName → Carrier
    value = [_]

    membership : Carrier → Carrier → Ω♯ (ℓ-suc ℓ)
    membership = Carried.membership

    structure : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))
    structure = Carried.structure

    value-membership : (s t : ValidName) → membership (value s) (value t) ≡ NameMembership s t
    value-membership = Carried.value-membership

    value-equality : (s t : ValidName) → ZFStructure._≈ˢ_ structure (value s) (value t) ≡ NameEquality s t
    value-equality = Carried.value-equality

    stable-identity : Stable≡ Carrier
    stable-identity = Classes.stable≡Q

    representative : (x : Carrier) → ⟨ ¬¬♯ (Σ[ s ∶ ValidName ] (value s ≡ x)) ⟩♯
    representative = Classes.representative

    point : (e : S) → ((q : S) → ⟨ q ∈ˢ e ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) → Carrier
    point e empty = value (e , Supports.name-empty B e empty)

  module AtGeneric (B R z : S) (order : ConditionOrder B R z) (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) =
    AtFilter B R z order U (Generic.filter generic)
