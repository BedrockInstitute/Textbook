{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinaryCardinals {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; recΩ; module Connectives )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.CardinalSyntax 𝒮 using ( Cardinal; SuccessorCardinal )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
open import Forcing.Choice 𝒮 using ( HasChoice )
import Forcing.AxiomSyntax
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryHartogs
import Forcing.SetFunctions
import Forcing.OrdinaryWellOrder
import Forcing.WellOrderCollapse
import Forcing.OrderTypeFunctions
import Forcing.WellOrder
import Forcing.OrderTypeSyntax

open import Forcing.Extraction 𝒮 using ( rec≡ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models sheafS using ( no-self-member; natural-unique )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models sheafS nr using ( trichotomy )
  private module Hartogs = Forcing.OrdinaryHartogs.FromTheory 𝒮 reflect realize models sheafS nr using ( cardinal-above; hartogs; hartogs-law; hartogs-unique )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models sheafS using ( compose; inclusion )

  compose-le : (A B C : S) → ⟨ CardinalLE A B ⟩♯ → ⟨ CardinalLE B C ⟩♯ → ⟨ CardinalLE A C ⟩♯
  compose-le A B C first second = recΩ (CardinalLE A C)
    (λ { (F , injection) → recΩ (CardinalLE A C)
      (λ { (G , other) → Functions.compose A B C F G injection other }) second }) first

  order-injection : (A B : S) → ⟨ Ordinal B ⟩♯ → ⟨ (A ≈ˢ B) ∨̃ (A ∈ˢ B) ⟩♯ → ⟨ CardinalLE A B ⟩♯
  order-injection A B ordinal = recΩ (CardinalLE A B)
    (λ { (inl same) → subst (λ x → ⟨ CardinalLE x B ⟩♯) (sym (reflect A B same))
      (Functions.inclusion B B (λ x hx → hx))
       ; (inr below) → Functions.inclusion A B (ordinal-transitive B ordinal A below) })

  cardinal-injection-order : (A B : S) → ⟨ Cardinal A ⟩♯ → ⟨ Ordinal B ⟩♯
    → ⟨ CardinalLE A B ⟩♯ → ⟨ (A ≈ˢ B) ∨̃ (A ∈ˢ B) ⟩♯
  cardinal-injection-order A B cardinal ordinal injection = recΩ ((A ≈ˢ B) ∨̃ (A ∈ˢ B))
    (λ { (inl same) → ∣ inl same ∣♯
       ; (inr comparison) → recΩ ((A ≈ˢ B) ∨̃ (A ∈ˢ B))
         (λ { (inl below) → ∣ inr below ∣♯
            ; (inr above) → ⊥*-rec (snd cardinal B above injection) }) comparison })
    (Ordinals.trichotomy A B (fst cardinal) ordinal)

  cardinal-comparison : (A B : S) → ⟨ Cardinal A ⟩♯ → ⟨ Ordinal B ⟩♯
    → CardinalLE A B ≡ ((A ≈ˢ B) ∨̃ (A ∈ˢ B))
  cardinal-comparison A B cardinal ordinal = Ω♯⁺≡
    (cardinal-injection-order A B cardinal ordinal) (order-injection A B ordinal)

  hartogs-bound : (H A : S) → ⟨ Ordinal H ⟩♯
    → ((α : S) → ⟨ α ∈ˢ H ⟩♯ → ⟨ CardinalLE α A ⟩♯)
    → ⟨ CardinalLE H A ⇒̃ ⊥̃ ⟩♯ → ⟨ Hartogs H A ⟩♯
  hartogs-bound H A ordinal small excluded = ordinal , λ α ord → small α , upper α ord
    where
    upper : (α : S) → ⟨ Ordinal α ⟩♯ → ⟨ CardinalLE α A ⟩♯ → ⟨ α ∈ˢ H ⟩♯
    upper α ord injection = recΩ (α ∈ˢ H)
      (λ { (inl same) → ⊥*-rec (excluded (subst (λ x → ⟨ CardinalLE x A ⟩♯) (reflect α H same) injection))
         ; (inr comparison) → recΩ (α ∈ˢ H)
           (λ { (inl below) → below
              ; (inr above) → ⊥*-rec (excluded (compose-le H α A
                (Functions.inclusion H α (ordinal-transitive α ord H above)) injection)) }) comparison })
      (Ordinals.trichotomy α H ord ordinal)

  hartogs-dichotomy : HasChoice → (H A X : S) → ⟨ Hartogs H A ⟩♯
    → ⟨ CardinalLE X A ∨̃ CardinalLE H X ⟩♯
  hartogs-dichotomy choice H A X law = recΩ (CardinalLE X A ∨̃ CardinalLE H X)
    (λ { (W , order) → recΩ (CardinalLE X A ∨̃ CardinalLE H X)
      (λ { (β , type) → split W order β type }) (Collapses.On.hasOrderType X W order) })
    (WellOrders.hasWellOrder X)
    where
    module WellOrders = Forcing.OrdinaryWellOrder.FromTheory 𝒮 reflect realize models sheafS choice nr using ( hasWellOrder )
    module Collapses = Forcing.WellOrderCollapse.FromTheory 𝒮 reflect realize models sheafS nr using ( module On )
    module Types = Forcing.OrderTypeFunctions.FromTheory 𝒮 reflect realize models sheafS nr using ( forward-injection; inverse-injection )

    split : (W : S) → ⟨ Forcing.WellOrder.WellOrder 𝒮 X W ⟩♯ → (β : S)
      → ⟨ Forcing.OrderTypeSyntax.OrderType 𝒮 X W β ⟩♯ → ⟨ CardinalLE X A ∨̃ CardinalLE H X ⟩♯
    split W order β type = recΩ (CardinalLE X A ∨̃ CardinalLE H X)
      (λ { (inl same) → ∣ inr (compose-le H β X
        (order-injection H β (fst type) ∣ inl (realize H β (sym (reflect β H same))) ∣♯) inverse) ∣♯
         ; (inr comparison) → recΩ (CardinalLE X A ∨̃ CardinalLE H X)
           (λ { (inl below) → ∣ inl (compose-le X β A forward (fst (snd law β (fst type)) below)) ∣♯
              ; (inr above) → ∣ inr (compose-le H β X
                (order-injection H β (fst type) ∣ inr above ∣♯) inverse) ∣♯ }) comparison })
      (Ordinals.trichotomy β H (fst type) (fst law))
      where
      forward = Types.forward-injection X W β order type
      inverse = Types.inverse-injection X W β X order (λ x hx → hx) type

  hartogs-successor : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ SuccessorCardinal (Hartogs.hartogs A) A ⟩♯
  hartogs-successor A ordinal = snd bounds , fst bounds , least
    where
    bounds = Hartogs.cardinal-above A ordinal
    law = Hartogs.hartogs-law A
    H = Hartogs.hartogs A

    least : (B : S) → ⟨ Cardinal B ∧̃ (A ∈ˢ B) ⟩♯ → ⟨ (H ≈ˢ B) ∨̃ (H ∈ˢ B) ⟩♯
    least B (cardinal , above) = recΩ ((H ≈ˢ B) ∨̃ (H ∈ˢ B))
      (λ { (inl same) → ∣ inl same ∣♯
         ; (inr comparison) → recΩ ((H ≈ˢ B) ∨̃ (H ∈ˢ B))
           (λ { (inl below) → ∣ inr below ∣♯
              ; (inr smaller) → ⊥*-rec (snd cardinal A above
                (fst (snd law B (fst cardinal)) smaller)) }) comparison })
      (Ordinals.trichotomy H B (fst law) (fst cardinal))

  successor-unique : (D E A : S) → ⟨ SuccessorCardinal D A ⟩♯ → ⟨ SuccessorCardinal E A ⟩♯ → D ≡ E
  successor-unique D E A first second = rec≡ reflect realize
    (λ { (inl same) → reflect D E same
       ; (inr below) → rec≡ reflect realize
         (λ { (inl same) → sym (reflect E D same)
            ; (inr above) → ⊥*-rec (Naturals.no-self-member E
              (ordinal-transitive E (fst (fst second)) D below E above)) })
         (snd (snd second) D (fst first , fst (snd first))) })
    (snd (snd first) E (fst second , fst (snd second)))

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) sheafS nr public
