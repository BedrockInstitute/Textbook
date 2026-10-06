{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LBooleanForcing {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropView )
open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import L.Axioms.Basic {ℓ} using ( hasPairL; hasUnionL; extensionalL )
open import L.Axioms.Full {ℓ} lem using ( hasSeparationL )
open import L.Axioms.Power {ℓ} lem using ( hasPowerL )
open import K10.LAtomicForcing lem using ( reflect; realize; module ForSets; module Recursive )
open import Forcing.AtomicSyntax 𝒮ʟ using ( EqForce; MemForce )
open import Forcing.AtomicRegularity 𝒮ʟ using ( WeightsIn )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Pt; Lattice; Complement; CodedComplete; _≤ᴮ_ )
import Forcing.BooleanOrder
import Forcing.AtomicBoolean
import Forcing.BooleanValueGraphs
import Forcing.DefinableValueImages
import Forcing.BooleanAtomicLaws
import Forcing.FormulaBoolean
import Forcing.FormulaBooleanClauses

open hPropView 𝒮ʟ

extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b
extensional {a} {b} = extensionalL {a = a} {b = b}

module Orders = Forcing.BooleanOrder.WithOperations 𝒮ʟ reflect realize
  hasPairL hasSeparationL hasUnionL hasPowerL using ( entry-reading; relation )

module Values = Forcing.AtomicBoolean.WithOperations 𝒮ʟ reflect realize extensional
  hasPairL hasSeparationL hasUnionL hasPowerL using ( module AtAlgebra )

module ValueGraphs = Forcing.BooleanValueGraphs.WithSeparation 𝒮ʟ extensional hasSeparationL using ( module AtComplete )

module Images = Forcing.DefinableValueImages.WithSeparation 𝒮ʟ hasSeparationL using ( module AtGraph )

module AtomicLaws = Forcing.BooleanAtomicLaws.WithOperations 𝒮ʟ reflect realize extensional
  hasPairL hasSeparationL hasUnionL hasPowerL using ( module AtAlgebra )

module FormulaValues = Forcing.FormulaBoolean.WithOperations 𝒮ʟ reflect realize extensional
  hasPairL hasSeparationL hasUnionL hasPowerL using ( module AtAlgebra )

module FormulaClauses = Forcing.FormulaBooleanClauses.WithOperations 𝒮ʟ reflect realize extensional
  hasPairL hasSeparationL hasUnionL hasPowerL using ( module AtAlgebra )

module WithCodedAlgebra (B : S) (L : Lattice B)
  (Cm : Complement B L) (complete : CodedComplete B L) where

  open Lattice L using ( ⊥ᴮ )

  R : S
  R = Orders.relation B

  module Atomic = Values.AtAlgebra lem B L Cm complete R (Orders.entry-reading B) using ( equality; membership; membership-reading; name-equality-reading; module OnClosedNames )
  module Graphs = ValueGraphs.AtComplete B R (fst ⊥ᴮ) L complete using ( equality; equality-bounded; equality-unique; membership; membership-bounded; membership-unique )
  module Evaluation = Recursive.AtOrder B R (fst ⊥ᴮ) using ( equality-agreement; membership-agreement; module Evaluation )
  module Laws = AtomicLaws.AtAlgebra lem B L Cm complete R (Orders.entry-reading B)
  module Formulas = FormulaValues.AtAlgebra lem B L Cm complete R (Orders.entry-reading B)
  module Logical = FormulaClauses.AtAlgebra lem B L Cm complete R (Orders.entry-reading B)

  module EqualityImages = Images.AtGraph B
    (Forcing.BooleanValueGraphs.equalityGraph 𝒮ʟ B R (fst ⊥ᴮ))
    Graphs.equality-bounded Graphs.equality-unique using ( value )

  module MembershipImages = Images.AtGraph B
    (Forcing.BooleanValueGraphs.membershipGraph 𝒮ʟ B R (fst ⊥ᴮ))
    Graphs.membership-bounded Graphs.membership-unique using ( value )

  open Atomic public using ( equality; membership; membership-reading; name-equality-reading )
  open Laws public
    using ( equality-reflexive; equality-symmetric; equality-transitive
          ; membership-left; membership-right; equality-left-bound; equality-right-bound
          ; equality-greatest; equality-implication-left; equality-implication-right
          ; equality-implication-greatest; membership-upper; membership-least
          ; children; children-reading; child-name; weight
          ; weighted-equality-left; weighted-equality-right; weighted-equality-greatest
          ; weighted-membership-upper; weighted-membership-least )

  equality-graph-value : (s t : S) → fst (equality s t) ≡ Graphs.equality s t
  equality-graph-value s t = refl

  membership-graph-value : (s t : S) → fst (membership s t) ≡ Graphs.membership s t
  membership-graph-value s t = refl

  equality-image-value : (s t : S) → EqualityImages.value s t ≡ fst (equality s t)
  equality-image-value s t = refl

  membership-image-value : (s t : S) → MembershipImages.value s t ≡ fst (membership s t)
  membership-image-value s t = refl

  membership-recursive : (s t : S) (p : Pt B)
    → (_≤ᴮ_ {a = B} p (membership s t)) ≡ Evaluation.Evaluation.membership (fst p) s t
  membership-recursive s t p = membership-reading s t p
    ∙ Evaluation.membership-agreement (fst p) s t

  module ForNames (s t : S) (left-weights : ⟨ WeightsIn B s ⟩)
    (right-weights : ⟨ WeightsIn B t ⟩) where

    module Support = ForSets s t using ( left-supported; right-supported; support; support-closed )
    module Reading = Atomic.OnClosedNames.ForNames Support.support Support.support-closed
      s t Support.left-supported Support.right-supported left-weights right-weights using ( equality-reading )

    open Reading public using ( equality-reading )

    equality-recursive : (p : Pt B)
      → (_≤ᴮ_ {a = B} p (equality s t)) ≡ Evaluation.Evaluation.equality (fst p) s t
    equality-recursive p = equality-reading p ∙ Evaluation.equality-agreement (fst p) s t
