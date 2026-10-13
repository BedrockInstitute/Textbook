{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CCCCardinals {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.CardinalSyntax 𝒮 using ( Cardinal )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
import Forcing.AxiomSyntax
import Forcing.CCCSetCover
import Forcing.GroundOrdinals
import Forcing.OrdinaryHartogs
import Forcing.OrdinaryOrdinals
import Forcing.CountableBounds
import Forcing.GroundFunctions
import Forcing.SetFunctions
import Forcing.OrdinaryTheory
import Forcing.OrdinaryCardinals
import Forcing.HartogsSyntax
import Forcing.FirstHartogsProducts
import Forcing.FunctionSyntax
import Forcing.CardinalSyntax
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Covers = Forcing.CCCSetCover.FromTheory 𝒮 reflect realize models describes choice using ( cartesian; cartesian-reading; module AtGeneric )
  private module Hartogs = Forcing.OrdinaryHartogs.FromTheory 𝒮 reflect realize models describes using ( hartogs; hartogs-cardinal; hartogs-law; not-injection; hartogs-unique )
  private module OldOrdinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models describes using ( member-ordinal )
  private module Countable = Forcing.CountableBounds.FromTheory 𝒮 reflect realize models describes choice using ( module OnNaturals )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( inclusion )
  private module Squares = Forcing.FirstHartogsProducts.FromTheory 𝒮 reflect realize models describes choice using ( module OnNaturals )
  open Covers public using ( cartesian; cartesian-reading )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    private module Cover = Covers.AtGeneric B R z order U generic using ( module AtBase; module Extension )
    module Extension = Cover.Extension using ( describesQ; Carrier; ValidName; extensional; hasCollection; hasEmpty; hasFoundation; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion; membership; representative; structure; value; value-membership )
    private module Model = ZFStructure Extension.structure using ( S; _∈ˢ_ )
    private module Targets = Forcing.FunctionSyntax Extension.structure using ( CardinalLE )
    private module Cardinals = Forcing.CardinalSyntax Extension.structure using ( Cardinal )
    private module TargetTheory = Forcing.OrdinaryTheory Extension.structure using ( module FromOperations )
    private module Actual = TargetTheory.FromOperations (λ x y equal → equal) (λ x y equal → equal) (λ {a} {b} agree → Extension.extensional a b agree) Extension.hasEmpty Extension.hasPair Extension.hasUnion Extension.hasPower Extension.hasSeparation Extension.hasCollection Extension.hasInfinity Extension.hasFoundation using ( modelsZF )
    private module TargetCardinals = Forcing.OrdinaryCardinals.FromTheory Extension.structure (λ x y equal → equal) (λ x y equal → equal) Actual.modelsZF Extension.describesQ using ( hartogs-bound )
    private module TargetHartogs = Forcing.HartogsSyntax Extension.structure using ( Hartogs )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      private module Bounds = Cover.AtBase b hb using ( compressed-injection-bound; module Ground )
      module Ground = Bounds.Ground
      open Ground using ( embed; checked-value )
      private module Ordinals = Forcing.GroundOrdinals.WithFoundation 𝒮 Extension.structure reflect (λ x y equal → equal) (λ x y equal → equal) Extension.hasFoundation embed Ground.injective Ground.membership-reading using ( image-ordinal )
      private module OldFunctions = Forcing.GroundFunctions.WithEmbedding 𝒮 Extension.structure reflect (λ x y equal → equal) (λ x y equal → equal) embed Ground.injective Ground.membership-reading Ground.image-kpair using ( image-cardinal-bound )

      image-cardinal : (μ K : S) → ⟨ CountableChainCondition μ B R z ⟩♯ → ⟨ Cardinal K ⟩♯
        → ((α : S) → ⟨ α ∈ˢ K ⟩♯
          → ⟨ ∃̄[ C ∶ S ] CardinalLE α C ∧̃ (CardinalLE (cartesian C μ) C ∧̃ (CardinalLE K C ⇒̃ ⊥̃)) ⟩♯)
        → ⟨ Cardinals.Cardinal (embed K) ⟩♯
      image-cardinal μ K chain cardinal small = Ordinals.image-ordinal K (fst cardinal) , excluded
        where
        excluded : (v : Model.S) → ⟨ Model._∈ˢ_ v (embed K) ⟩♯
          → ⟨ Targets.CardinalLE (embed K) v ⇒̃ ⊥̃ ⟩♯
        excluded v hv injection = rec¬¬ ⊥̃
          (λ { (α , hα , same) → rec¬¬ ⊥̃
            (λ { (C , indexed , compressed , impossible) → impossible
              (Bounds.compressed-injection-bound μ C α K C chain indexed
                (subst (λ V → ⟨ Targets.CardinalLE (embed K) V ⟩♯) (sym same) injection) compressed) })
            (small α hα) }) (subst ⟨_⟩♯ (Ground.membership-reading K v) hv)

      bounded-cardinal : (μ K C : S) → ⟨ CountableChainCondition μ B R z ⟩♯ → ⟨ Cardinal K ⟩♯
        → ((α : S) → ⟨ α ∈ˢ K ⟩♯ → ⟨ CardinalLE α C ⟩♯)
        → ⟨ CardinalLE (cartesian C μ) C ⟩♯ → ⟨ CardinalLE K C ⇒̃ ⊥̃ ⟩♯
        → ⟨ Cardinals.Cardinal (embed K) ⟩♯
      bounded-cardinal μ K C chain cardinal small compressed impossible =
        image-cardinal μ K chain cardinal (λ α hα → ∣ C , small α hα , compressed , impossible ∣¬¬)

      preserves-hartogs-cardinal : (μ H A : S) → ⟨ CountableChainCondition μ B R z ⟩♯
        → ⟨ Hartogs H A ⟩♯ → ⟨ CardinalLE (cartesian A μ) A ⟩♯
        → ⟨ Cardinals.Cardinal (embed H) ⟩♯
      preserves-hartogs-cardinal μ H A chain law compressed = bounded-cardinal μ H A chain
        (Hartogs.hartogs-cardinal H A law)
        (λ α hα → fst (snd law α (OldOrdinals.member-ordinal H α (fst law) hα)) hα)
        compressed (Hartogs.not-injection H A law)

      preserves-first-hartogs-cardinal : (ω : S) → ⟨ NaturalNumbers ω ⟩♯
        → ⟨ CountableChainCondition ω B R z ⟩♯
        → ⟨ Cardinals.Cardinal (embed (Hartogs.hartogs ω)) ⟩♯
      preserves-first-hartogs-cardinal ω natural chain = preserves-hartogs-cardinal ω (Hartogs.hartogs ω) ω
        chain (Hartogs.hartogs-law ω) (Countable.OnNaturals.omega-square-bound ω natural)

      preserves-hartogs : (μ H A : S) → ⟨ CountableChainCondition μ B R z ⟩♯
        → ⟨ Hartogs H A ⟩♯ → ⟨ CardinalLE (cartesian A μ) A ⟩♯
        → ⟨ TargetHartogs.Hartogs (embed H) (embed A) ⟩♯
      preserves-hartogs μ H A chain law compressed = TargetCardinals.hartogs-bound (embed H) (embed A)
        (Ordinals.image-ordinal H (fst law)) small excluded
        where
        small : (v : Model.S) → ⟨ Model._∈ˢ_ v (embed H) ⟩♯ → ⟨ Targets.CardinalLE v (embed A) ⟩♯
        small v hv = rec¬¬ (Targets.CardinalLE v (embed A))
          (λ { (α , hα , same) → subst (λ V → ⟨ Targets.CardinalLE V (embed A) ⟩♯) same
            (OldFunctions.image-cardinal-bound α A
              (fst (snd law α (OldOrdinals.member-ordinal H α (fst law) hα)) hα)) })
          (subst ⟨_⟩♯ (Ground.membership-reading H v) hv)

        excluded : ⟨ Targets.CardinalLE (embed H) (embed A) ⇒̃ ⊥̃ ⟩♯
        excluded incoming = Hartogs.not-injection H A law
          (Bounds.compressed-injection-bound μ A A H A chain (Functions.inclusion A A (λ x hx → hx)) incoming compressed)

      preserves-first-hartogs : (ω : S) → ⟨ NaturalNumbers ω ⟩♯
        → ⟨ CountableChainCondition ω B R z ⟩♯
        → ⟨ TargetHartogs.Hartogs (embed (Hartogs.hartogs ω)) (embed ω) ⟩♯
      preserves-first-hartogs ω natural chain = preserves-hartogs ω (Hartogs.hartogs ω) ω
        chain (Hartogs.hartogs-law ω) (Countable.OnNaturals.omega-square-bound ω natural)

      preserves-second-hartogs : (ω : S) → ⟨ NaturalNumbers ω ⟩♯
        → ⟨ CountableChainCondition ω B R z ⟩♯
        → ⟨ TargetHartogs.Hartogs (embed (Hartogs.hartogs (Hartogs.hartogs ω)))
          (embed (Hartogs.hartogs ω)) ⟩♯
      preserves-second-hartogs ω natural chain = preserves-hartogs ω
        (Hartogs.hartogs (Hartogs.hartogs ω)) (Hartogs.hartogs ω)
        chain (Hartogs.hartogs-law (Hartogs.hartogs ω))
        (Squares.OnNaturals.OnHartogs.mixed-bound ω natural (Hartogs.hartogs ω) (Hartogs.hartogs-law ω))

      preserves-second-hartogs-cardinal : (ω : S) → ⟨ NaturalNumbers ω ⟩♯
        → ⟨ CountableChainCondition ω B R z ⟩♯
        → ⟨ Cardinals.Cardinal (embed (Hartogs.hartogs (Hartogs.hartogs ω))) ⟩♯
      preserves-second-hartogs-cardinal ω natural chain = preserves-hartogs-cardinal ω
        (Hartogs.hartogs (Hartogs.hartogs ω)) (Hartogs.hartogs ω)
        chain (Hartogs.hartogs-law (Hartogs.hartogs ω))
        (Squares.OnNaturals.OnHartogs.mixed-bound ω natural (Hartogs.hartogs ω) (Hartogs.hartogs-law ω))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
