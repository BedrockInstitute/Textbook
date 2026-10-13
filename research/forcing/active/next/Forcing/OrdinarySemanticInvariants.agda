{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯; Ω♯≡; ⟨_⟩♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinarySemanticInvariants {ℓ} (𝒜 ℬ : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ)))
  (f : ZFStructure.S 𝒜 → ZFStructure.S ℬ)
  (g : ZFStructure.S ℬ → ZFStructure.S 𝒜)
  (source-roundtrip : (a : ZFStructure.S 𝒜) → g (f a) ≡ a)
  (target-roundtrip : (b : ZFStructure.S ℬ) → f (g b) ≡ b)
  (equality : (a b : ZFStructure.S 𝒜)
    → ZFStructure._≈ˢ_ 𝒜 a b ≡ ZFStructure._≈ˢ_ ℬ (f a) (f b))
  (membership : (a b : ZFStructure.S 𝒜)
    → ZFStructure._∈ˢ_ 𝒜 a b ≡ ZFStructure._∈ˢ_ ℬ (f a) (f b)) where

import Forcing.OrdinaryTheory
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs
import Forcing.HartogsSyntax
import Forcing.PowerSyntax
import Forcing.FunctionSyntax
import Forcing.OrdinaryModelTransport
import Forcing.Extraction

private
  A = ZFStructure.S 𝒜

  carried : {P Q : Ω♯ (ℓ-suc ℓ)} → ⟨ P ⟩♯ ≡ ⟨ Q ⟩♯ → P ≡ Q
  carried e = Ω♯≡ (transport e) (transport (sym e))
private module Transfer = Forcing.OrdinaryModelTransport 𝒜 ℬ f g source-roundtrip target-roundtrip equality membership using ( pure-agreement; module FromZFC )

natural : (ω : A) → Forcing.OrdinaryNaturals.NaturalNumbers 𝒜 ω
  ≡ Forcing.OrdinaryNaturals.NaturalNumbers ℬ (f ω)
natural ω = Transfer.pure-agreement (Forcing.OrdinaryNaturals.naturalAt 𝒜 zero) (ω ∷ [])

hartogs : (H X : A) → Forcing.HartogsSyntax.Hartogs 𝒜 H X
  ≡ Forcing.HartogsSyntax.Hartogs ℬ (f H) (f X)
hartogs H X = carried (cong ⟨_⟩♯ (Transfer.pure-agreement (Forcing.HartogsSyntax.hartogsAt 𝒜 zero (suc zero)) (H ∷ X ∷ [])))

power : (P X : A) → Forcing.PowerSyntax.Power 𝒜 P X ≡ Forcing.PowerSyntax.Power ℬ (f P) (f X)
power P X = Transfer.pure-agreement (Forcing.PowerSyntax.powerAt 𝒜 zero (suc zero)) (P ∷ X ∷ [])

TargetInjection : (X Y F : A) → Ω♯ (ℓ-suc ℓ)
TargetInjection X Y F = Forcing.FunctionSyntax.Injection ℬ (f X) (f Y) (f F)

injection : (X Y F : A) → Forcing.FunctionSyntax.Injection 𝒜 X Y F ≡ TargetInjection X Y F
injection X Y F = carried (cong ⟨_⟩♯ (Transfer.pure-agreement
  (Forcing.FunctionSyntax.injectionAt 𝒜 zero (suc zero) (suc (suc zero))) (X ∷ Y ∷ F ∷ [])))

function : (X Y F : A) → Forcing.FunctionSyntax.Function 𝒜 X Y F
  ≡ Forcing.FunctionSyntax.Function ℬ (f X) (f Y) (f F)
function X Y F = carried (cong ⟨_⟩♯ (Transfer.pure-agreement
  (Forcing.FunctionSyntax.functionAt 𝒜 zero (suc zero) (suc (suc zero))) (X ∷ Y ∷ F ∷ [])))

injective : (F : A) → Forcing.FunctionSyntax.Injective 𝒜 F ≡ Forcing.FunctionSyntax.Injective ℬ (f F)
injective F = Transfer.pure-agreement (Forcing.FunctionSyntax.injectiveAt 𝒜 zero) (F ∷ [])

cardinal-le : (X Y : A) → Forcing.FunctionSyntax.CardinalLE 𝒜 X Y
  ≡ Forcing.FunctionSyntax.CardinalLE ℬ (f X) (f Y)
cardinal-le X Y = Transfer.pure-agreement (Forcing.FunctionSyntax.cardinalLEAt 𝒜 zero (suc zero)) (X ∷ Y ∷ [])

module FromZFC (model : Forcing.OrdinaryTheory.OrdinaryZFC 𝒜) (describes : Forcing.Extraction.DefinableDescription 𝒜)
  (target-sheaf : Forcing.Extraction.DefinableDescription ℬ) where

  target-model : Forcing.OrdinaryTheory.OrdinaryZFC ℬ
  target-model = Transfer.FromZFC.ordinaryZFC model

  private module SourceNaturals = Forcing.OrdinaryNaturals.FromZFC 𝒜 model describes using ( omega-natural; ω )
  private module TargetNaturals = Forcing.OrdinaryNaturals.FromZFC ℬ target-model target-sheaf using ( natural-unique; omega-natural; ω )
  private module SourceHartogs = Forcing.OrdinaryHartogs.FromZFC 𝒜 model describes using ( hartogs; hartogs-law )
  private module TargetHartogs = Forcing.OrdinaryHartogs.FromZFC ℬ target-model target-sheaf using ( hartogs; hartogs-law; hartogs-unique )

  omega : f SourceNaturals.ω ≡ TargetNaturals.ω
  omega = TargetNaturals.natural-unique (f SourceNaturals.ω) TargetNaturals.ω
    (subst ⟨_⟩♯ (natural SourceNaturals.ω) SourceNaturals.omega-natural) TargetNaturals.omega-natural

  hartogs-value : (X : A) → f (SourceHartogs.hartogs X) ≡ TargetHartogs.hartogs (f X)
  hartogs-value X = TargetHartogs.hartogs-unique (f (SourceHartogs.hartogs X))
    (TargetHartogs.hartogs (f X)) (f X)
    (subst ⟨_⟩♯ (hartogs (SourceHartogs.hartogs X) X) (SourceHartogs.hartogs-law X))
    (TargetHartogs.hartogs-law (f X))

  first-hartogs : f (SourceHartogs.hartogs SourceNaturals.ω) ≡ TargetHartogs.hartogs TargetNaturals.ω
  first-hartogs = hartogs-value SourceNaturals.ω ∙ cong TargetHartogs.hartogs omega

  second-hartogs : f (SourceHartogs.hartogs (SourceHartogs.hartogs SourceNaturals.ω))
    ≡ TargetHartogs.hartogs (TargetHartogs.hartogs TargetNaturals.ω)
  second-hartogs = hartogs-value (SourceHartogs.hartogs SourceNaturals.ω)
    ∙ cong TargetHartogs.hartogs first-hartogs
