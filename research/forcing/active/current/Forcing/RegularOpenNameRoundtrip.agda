{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenNameRoundtrip {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce )
open import Forcing.AtomicLocality 𝒮 using ( EqMatch; EqWitness )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.NameRoundtripSyntax 𝒮 using ( Roundtrip; roundtripFormula; roundtrip-reading )
import Forcing.Names
import Forcing.OrdinaryInduction
import Forcing.EntryInduction
import Forcing.RegularOpenNames
import Forcing.RegularOpenAtomicMatches
import Forcing.RegularOpenRoundtripEntries

open hPropView 𝒮
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Valid = Forcing.Names.WithEquality 𝒮 equality-reflects equality-realizes using ( name-entry )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model lem using ( membership-induction )
  private module Entries = Forcing.EntryInduction.WithInduction 𝒮 Induction.membership-induction using ( entry-induction )
  private module Constructions = Forcing.RegularOpenNames.FromZFC 𝒮 model lem using ( mapped-as-equality )
  private module Transports = Forcing.RegularOpenAtomicMatches.FromZFC 𝒮 model lem using ( module AtOrder )
  private module Roundtrips = Forcing.RegularOpenRoundtripEntries.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Match = Transports.AtOrder P T w given using ( module Refinement; module Source; module Target; module TargetAtomic )
    module Stages = Roundtrips.AtOrder P T w given using ( entry-in; entry-out; roundtrip; module Names )
    module Names = Stages.Names
    open Stages using ( roundtrip )
    open Names using ( B; R; z; order; to-boolean; from-boolean; forward-graph; backward-graph
      ; to-boolean-reading; from-boolean-reading; to-boolean-valid )
    open Names.Density using ( principal; principal-member; principal-dense )

    Computed : S → Type ℓ
    Computed x = ⟨ Name B x ⟩ → (p : S) → ⟨ p ∈ˢ B ⟩ → ⟨ EqForce B R z p (roundtrip x) x ⟩

    decode : (x : S) → ⟨ Roundtrip B R z forward-graph backward-graph x ⟩ → Computed x
    decode x h hx p hp = h p (from-boolean x) (roundtrip x) hx hp
      (from-boolean-reading x) (to-boolean-reading (from-boolean x))

    encode : (x : S) → Computed x → ⟨ Roundtrip B R z forward-graph backward-graph x ⟩
    encode x h p m t hx hp mappedJ mappedK = subst
      (λ v → ⟨ EqForce B R z p v x ⟩) (sym sameT) (h hx p hp)
      where
      sameM : m ≡ from-boolean x
      sameM = equality-reflects m (from-boolean x)
        (subst ⟨_⟩ (Constructions.mapped-as-equality backward-graph x m) mappedJ)

      sameT : t ≡ roundtrip x
      sameT = equality-reflects t (to-boolean m)
        (subst ⟨_⟩ (Constructions.mapped-as-equality forward-graph m t) mappedK)
        ∙ cong to-boolean sameM

    abstract
      from-children : (x : S) → ((a b : S) → ⟨ Entry a b x ⟩ → Computed a) → Computed x
      from-children x ih hx p hp = subst ⟨_⟩
        (sym (Match.TargetAtomic.unfold p (roundtrip x) x (to-boolean-valid (from-boolean x)) hx))
        (hp , left , right)
        where
        left : ⟨ EqMatch false B R z p (roundtrip x) x ⟩
        left s u entry q hq bound = rec₁ ⟨ EqWitness false B R z q s x ⟩isProp
          (λ { (a , coefficients) → rec₁ ⟨ EqWitness false B R z q s x ⟩isProp
            (λ { (b , conditions) → rec₁ ⟨ EqWitness false B R z q s x ⟩isProp
              (λ { (r , hab , sameS , hb , positive , member , sameU) → subst
                (λ v → ⟨ EqWitness false B R z q v x ⟩)
                (sym (equality-reflects s (roundtrip a) sameS))
                ∣ q , ∣ a , ∣ b , Match.Target.below-refl q (fst hq) (fst (snd hq)) , hab ,
                  ConditionOrder.transitive order q (principal r) b (fst hq) (principal-member r) hb
                    (subst (λ v → ⟨ Entry q v R ⟩) (equality-reflects u (principal r) sameU) bound)
                    (snd (snd (Match.Refinement.member-below r b positive hb member))) ,
                  ih a b hab (fst (Valid.name-entry B x a b hx hab)) q (fst hq) ∣₁ ∣₁ ∣₁ })
              conditions }) coefficients }) (Stages.entry-out x s u entry)

        right : ⟨ EqMatch true B R z p x (roundtrip x) ⟩
        right a b hab q hq bound = map₁
          (λ { (r , positive , image) → principal r , ∣ roundtrip a , ∣ principal r , image ,
            Stages.entry-in x a b r hab (snd (Valid.name-entry B x a b hx hab)) positive
              (Match.Refinement.below-member r b positive
                (Match.Target.below-trans b q (principal r) (snd (Valid.name-entry B x a b hx hab))
                  image (fst hq , fst (snd hq) , bound))) ,
            ConditionOrder.reflexive order (principal r) (principal-member r) ,
            ih a b hab (fst (Valid.name-entry B x a b hx hab)) (principal r) (principal-member r) ∣₁ ∣₁ })
          (principal-dense q (fst hq , fst (snd hq)))

      StepType : Type ℓ
      StepType = (x : S) → ((a b : S) → ⟨ Entry a b x ⟩
        → ⟨ (a ∷ []) ⊨ roundtripFormula B R z forward-graph backward-graph ⟩)
        → ⟨ (x ∷ []) ⊨ roundtripFormula B R z forward-graph backward-graph ⟩

      equality : (x : S) → Computed x
      equality x = decode x (subst ⟨_⟩ (roundtrip-reading B R z forward-graph backward-graph x)
        (Entries.entry-induction (roundtripFormula B R z forward-graph backward-graph) step x))
        where
        step : StepType
        step x ih = subst ⟨_⟩ (sym (roundtrip-reading B R z forward-graph backward-graph x))
          (encode x (from-children x (λ a b hab → decode a
            (subst ⟨_⟩ (roundtrip-reading B R z forward-graph backward-graph a) (ih a b hab)))))
