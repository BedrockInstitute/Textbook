{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenPredicateTransport {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.RegularOpenNameRoundtrip

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Roundtrips = Forcing.RegularOpenNameRoundtrip.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Roundtrip = Roundtrips.AtOrder P T w given using ( module Match; module Names; module Stages; equality )
    module Names = Roundtrip.Names
    module Match = Roundtrip.Match using ( module Refinement; module Source; module Target; module TargetAtomic )
    module Source = Match.Source using ( Neg )
    module Target = Match.Target using ( Lower; Neg; below-refl; neg-lower )
    open Names using ( B; R; z; to-boolean; from-boolean; to-boolean-valid; from-boolean-valid )
    open Names.Density using ( principal; principal-monotone )

    Agreement : (S → hProp ℓ) → (S → hProp ℓ) → Type (ℓ-suc ℓ)
    Agreement F G = (p : S) → ⟨ Positive P w p ⟩ → F p ≡ G (principal p)

    conjunction : (F G H I : S → hProp ℓ) → Agreement F G → Agreement H I
      → Agreement (λ p → F p ⊓ H p) (λ p → G p ⊓ I p)
    conjunction F G H I left right p hp = cong₂ _⊓_ (left p hp) (right p hp)

    conjunction-lower : (F G : S → hProp ℓ) → ⟨ Target.Lower F ⟩ → ⟨ Target.Lower G ⟩
      → ⟨ Target.Lower (λ p → F p ⊓ G p) ⟩
    conjunction-lower F G left right p q hp hq (hf , hg) = left p q hp hq hf , right p q hp hq hg

    abstract
      negative : (F G : S → hProp ℓ) → ⟨ Target.Lower G ⟩ → Agreement F G
        → Agreement (Source.Neg F) (Target.Neg G)
      negative F G lower agree p hp = ⇔toPath
        (λ absent u hu forced → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (q , hq , image) → absent q hq
            (subst ⟨_⟩ (sym (agree q (fst hq , fst (snd hq))))
              (lower u (principal q) (fst hu) image forced)) })
          (Match.Refinement.refine p u hp hu))
        (λ absent q hq forced → absent (principal q)
          (principal-monotone q p (fst hq , fst (snd hq)) hp (snd (snd hq)))
          (subst ⟨_⟩ (agree q (fst hq , fst (snd hq))) forced))

    AllSource AllTarget : (S → S → hProp ℓ) → S → hProp ℓ
    AllSource F p = ∀[ x ∶ S ] Name P x ⇒ F x p
    AllTarget G p = ∀[ x ∶ S ] Name B x ⇒ G x p

    Invariant : (S → S → hProp ℓ) → Type (ℓ-suc ℓ)
    Invariant G = (x : S) → ⟨ Name B x ⟩ → (p : S) → ⟨ Positive B z p ⟩
      → G (Roundtrip.Stages.roundtrip x) p ≡ G x p

    all-lower : (G : S → S → hProp ℓ) → ((x : S) → ⟨ Name B x ⟩ → ⟨ Target.Lower (G x) ⟩)
      → ⟨ Target.Lower (AllTarget G) ⟩
    all-lower G lower p q hp hq all x hx = lower x hx p q hp hq (all x hx)

    negative-invariant : (G : S → S → hProp ℓ) → Invariant G → Invariant (λ x → Target.Neg (G x))
    negative-invariant G agree x hx p hp = ⇔toPath
      (λ absent q hq forced → absent q hq (subst ⟨_⟩ (sym (agree x hx q (fst hq , fst (snd hq)))) forced))
      (λ absent q hq forced → absent q hq (subst ⟨_⟩ (agree x hx q (fst hq , fst (snd hq))) forced))

    all : (F G : S → S → hProp ℓ)
      → ((x : S) → ⟨ Name P x ⟩ → Agreement (F x) (G (to-boolean x)))
      → Invariant G → Agreement (AllSource F) (AllTarget G)
    all F G agree invariant p hp = ⇔toPath
      (λ forced x hx → subst ⟨_⟩ (invariant x hx (principal p) (Names.Density.principal-positive p hp))
        (subst ⟨_⟩ (agree (from-boolean x) (from-boolean-valid x) p hp)
          (forced (from-boolean x) (from-boolean-valid x))))
      (λ forced x hx → subst ⟨_⟩ (sym (agree x hx p hp)) (forced (to-boolean x) (to-boolean-valid x)))
