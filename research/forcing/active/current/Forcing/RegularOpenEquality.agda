{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenEquality {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.NameMapSyntax 𝒮 using ( Mapped )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.NameAtomicComparison 𝒮
  using ( EqualityComparison; comparisonFormula; formula-reading )
import Forcing.OrdinaryInduction
import Forcing.EntryInduction
import Forcing.RegularOpenNames
import Forcing.RegularOpenAtomicMatches

open hPropView 𝒮
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model lem using ( membership-induction )
  private module Entries = Forcing.EntryInduction.WithInduction 𝒮 Induction.membership-induction using ( entry-induction )
  private module Transport = Forcing.RegularOpenAtomicMatches.FromZFC 𝒮 model lem using ( module AtOrder; module Atomic )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Match = Transport.AtOrder P T w given using ( ChildComparison; backward-match; forward-entry-in; forward-match; positive-above; positive-from-image; module Density; module Names; module Refinement; module SourceAtomic; module Target; module TargetAtomic )
    module Names = Match.Names
    open Names using ( B; R; z; to-boolean; forward-graph; to-boolean-valid; to-boolean-reading )
    open Match.Density using ( principal; principal-member )

    Comparison : S → Type (ℓ-suc ℓ)
    Comparison s = (t : S) → ⟨ Name P s ⟩ → ⟨ Name P t ⟩ → (p : S) → ⟨ Positive P w p ⟩
      → EqForce P T w p s t ≡ EqForce B R z (principal p) (to-boolean s) (to-boolean t)

    decode : (s : S) → ⟨ EqualityComparison P T w B R z forward-graph s ⟩ → Comparison s
    decode s code t hs ht p hp = ⇔toPath (fst pair) (snd pair)
      where
      pair = code t (to-boolean s) (to-boolean t) p (principal p) hs ht
        (to-boolean-reading s) (to-boolean-reading t) hp
        (subst ⟨_⟩ (sym (Names.forward-tag-reading p (principal p)))
          (fst hp , OrdinaryZFC.equality-realizes model (principal p) (principal p) refl))

    encode : (s : S) → Comparison s → ⟨ EqualityComparison P T w B R z forward-graph s ⟩
    encode s compare t s′ t′ p u hs ht mappedS mappedT hp tag =
      (λ equal → subst ⟨_⟩ (sym target-reading) (subst ⟨_⟩ (compare t hs ht p hp) equal)) ,
      (λ equal → subst ⟨_⟩ (sym (compare t hs ht p hp)) (subst ⟨_⟩ target-reading equal))
      where
      sameS : s′ ≡ to-boolean s
      sameS = equality-reflects s′ (to-boolean s)
        (subst ⟨_⟩ (Forcing.RegularOpenNames.FromZFC.mapped-as-equality 𝒮 model lem forward-graph s s′) mappedS)

      sameT : t′ ≡ to-boolean t
      sameT = equality-reflects t′ (to-boolean t)
        (subst ⟨_⟩ (Forcing.RegularOpenNames.FromZFC.mapped-as-equality 𝒮 model lem forward-graph t t′) mappedT)

      sameU : u ≡ principal p
      sameU = equality-reflects u (principal p) (snd (subst ⟨_⟩ (Names.forward-tag-reading p u) tag))

      target-reading : EqForce B R z u s′ t′ ≡ EqForce B R z (principal p) (to-boolean s) (to-boolean t)
      target-reading i = EqForce B R z (sameU i) (sameS i) (sameT i)

    abstract
      from-children : (s t : S) → ⟨ Name P s ⟩ → ⟨ Name P t ⟩
        → Match.ChildComparison false s t → Match.ChildComparison true t s
        → (p : S) → ⟨ Positive P w p ⟩
        → EqForce P T w p s t ≡ EqForce B R z (principal p) (to-boolean s) (to-boolean t)
      from-children s t hs ht left right p hp = ⇔toPath
        (λ equal → let unfolded = subst ⟨_⟩ (Match.SourceAtomic.unfold p s t hs ht) equal
          in subst ⟨_⟩ (sym (Match.TargetAtomic.unfold (principal p) (to-boolean s) (to-boolean t)
            (to-boolean-valid s) (to-boolean-valid t)))
            (principal-member p ,
              Match.forward-match false s t hs ht left p hp (fst (snd unfolded)) ,
              Match.forward-match true t s ht hs right p hp (snd (snd unfolded))))
        (λ equal → let unfolded = subst ⟨_⟩ (Match.TargetAtomic.unfold (principal p) (to-boolean s) (to-boolean t) (to-boolean-valid s) (to-boolean-valid t)) equal
          in subst ⟨_⟩ (sym (Match.SourceAtomic.unfold p s t hs ht))
            (fst hp ,
              Match.backward-match false s t hs ht left p hp (fst (snd unfolded)) ,
              Match.backward-match true t s ht hs right p hp (snd (snd unfolded))))

      StepType : Type ℓ
      StepType = (s : S) → ((a b : S) → ⟨ Entry a b s ⟩
        → ⟨ (a ∷ []) ⊨ comparisonFormula P T w B R z forward-graph ⟩)
        → ⟨ (s ∷ []) ⊨ comparisonFormula P T w B R z forward-graph ⟩

      equality : (s : S) → Comparison s
      equality s = decode s (subst ⟨_⟩ (formula-reading P T w B R z forward-graph s)
        (Entries.entry-induction (comparisonFormula P T w B R z forward-graph) step s))
        where
        step : StepType
        step s ih = subst ⟨_⟩ (sym (formula-reading P T w B R z forward-graph s))
          (encode s (λ t hs ht → from-children s t hs ht
            (λ a b d c hab hdc → decode a
              (subst ⟨_⟩ (formula-reading P T w B R z forward-graph a) (ih a b hab)) d
              (fst (Transport.Atomic.Names.name-entry P s a b hs hab))
              (fst (Transport.Atomic.Names.name-entry P t d c ht hdc)))
            (λ a b d c hab hdc → decode d
              (subst ⟨_⟩ (formula-reading P T w B R z forward-graph d) (ih d c hdc)) a
              (fst (Transport.Atomic.Names.name-entry P s d c hs hdc))
              (fst (Transport.Atomic.Names.name-entry P t a b ht hab)))))
