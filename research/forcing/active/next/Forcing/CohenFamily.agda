{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenFamily {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; _∧̇_; ∃̇_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
open import Forcing.Generic 𝒮 using ( Generic )
import FOL.Semantics
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.OrdinaryNaturals
import Forcing.PowerSyntax
import Forcing.OrdinaryWellOrder
import Forcing.Cohen
import Forcing.CohenCoordinates
import Forcing.GenericFunction
import Forcing.GroundNaturals
import Forcing.PairProperties
import Forcing.Coding
import Forcing.FunctionSyntax
import Forcing.Fibers
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasCollection; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( membership-induction )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( omega-natural; ω; natural-unique )
  private module WellOrders = Forcing.OrdinaryWellOrder.FromZFC 𝒮 model describes using ( hasWellOrder )
  private module Application = Forcing.Cohen.FromZFC 𝒮 model describes using ( bit-distinct; bits; one-bit; zero-bit; zero-member; module OnCardinal )
  private module Coordinates = Forcing.CohenCoordinates.FromZFC 𝒮 model describes using ( module OnCardinal )
  private module Functions = Forcing.GenericFunction.FromZFC 𝒮 model describes using ( module AtGeneric )

  module OnCardinal (κ : S) where

    module Cohen = Application.OnCardinal κ
    private module Rows = Coordinates.OnCardinal κ using ( module AtGeneric )

    module AtGeneric (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      private module Constructor = Functions.AtGeneric Cohen.carrier Cohen.relation Cohen.carrier Cohen.order U generic using ( module AtBase; module Extension )
      module Extension = Constructor.Extension using ( describesQ; Carrier; FoundationWitness; ValidName; extensional; hasCollection; hasEmpty; hasFoundation; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion; membership; modelsZF; point; representative; structure; value; value-membership; module Theory; module WithConstants )
      module Choice = Constructor.Extension.WithChoice WellOrders.hasWellOrder using ( hasChoice; hasUniqueChoice; modelsZFC; ordinaryZFC )
      private module Model = ZFStructure Extension.structure using ( _≈ˢ_ ) renaming ( _∈ˢ_ to _∈ᴱ_ )
      private module Codes = Forcing.Coding Extension.structure using ( Entry; KPair; binary; binary-reading; entryAt; kPairAt )
      private module FunctionSyntax = Forcing.FunctionSyntax Extension.structure using ( Function; Injection; Injective )
      private module Semantics = FOL.Semantics.At Extension.structure (stableTruth (ZFStructure.S Extension.structure)) (ZFStructure.S Extension.structure) id using ( _⊨_ )
      private module Fibers = Forcing.Fibers.FromZFC Extension.structure Choice.ordinaryZFC Extension.describesQ using ( module Family )
      private module Fibered = Forcing.Fibers Extension.structure using ( Fiber )
      private module Equality = Forcing.PairProperties.WithEquality Extension.structure (λ x y equal → equal) (λ x y equal → equal) using ( module WithPairing )
      private module Pairing = Equality.WithPairing Extension.hasPair using ( module WithExtensionality )
      private module Unique = Pairing.WithExtensionality (λ {s} {t} agree → Extension.extensional s t agree) using ( kpair-unique )
      private module Input = Cohen.AtGeneric U generic using ( coordinate-value )
      private module Splitting = Rows.AtGeneric U generic using ( rows-split )
      open Generic generic using ( inhabited; proper; upward )

      base-generic : ⟨ U Cohen.base ⟩♯
      base-generic = rec¬¬ (U Cohen.base)
        (λ { (p , hp) → upward p Cohen.base hp Cohen.base-positive (Cohen.greatest p (fst (proper p hp))) }) inhabited

      module Function = Constructor.AtBase Cohen.base base-generic Cohen.coordinates Application.bits
        (λ p hp → fst (subst ⟨_⟩♯ (Cohen.carrier-reading p) (fst (proper p hp))))
        (λ p q entry → snd (snd (subst ⟨_⟩♯ (Cohen.entry-reading p q) entry)))
        (λ a ha → Input.coordinate-value a Application.zero-bit ha Application.zero-member) using ( entry-reading; function; graph; module Ground )

      module Ground = Function.Ground
      open Ground using ( embed; checked-value )
      private
        members : (a : S) (v : Extension.Carrier)
          → Extension.membership v (embed a)
            ≡ (∃̄[ c ∶ S ] (c ∈ˢ a) ∧̃ Model._≈ˢ_ (embed c) v)
        members a v = Ground.membership-reading a v

        image-kpair : (a i n : S) → ⟨ KPair a i n ⟩♯ → ⟨ Codes.KPair (embed a) (embed i) (embed n) ⟩♯
        image-kpair a i n pair = Ground.image-kpair a i n pair

      ground-membership : (a b : S) → Extension.membership (embed a) (embed b) ≡ (a ∈ˢ b)
      ground-membership a b = Ground.ground-membership a b

      GenericFunctionLaw : Type _
      GenericFunctionLaw = ⟨ FunctionSyntax.Function (embed Cohen.coordinates) (embed Application.bits) Function.graph ⟩♯

      generic-function : GenericFunctionLaw
      generic-function = Function.function

      private
        rowSchema : Formula Extension.Carrier 4
        rowSchema = ∃̇ (Codes.kPairAt zero (suc zero) (suc (suc zero))
          ∧̇ Codes.entryAt zero (suc (suc (suc zero))) (suc (suc (suc (suc zero)))))

      rowFormula : Extension.Carrier → Extension.Carrier → Formula Extension.Carrier 2
      rowFormula o F = Codes.binary rowSchema (o ∷ F ∷ [])

      row-reading : (o F i n : Extension.Carrier)
        → Semantics._⊨_ (i ∷ n ∷ []) (rowFormula o F) ≡
          (∃̄[ a ∶ Extension.Carrier ] Codes.KPair a i n ∧̃ Codes.Entry a o F)
      row-reading o F i n = Ω♯≡ (λ h → h) (λ h → h)

      module Family = Fibers.Family (embed κ) (embed Naturals.ω) (rowFormula (embed Application.one-bit) Function.graph) using ( entry-reading; function; graph; power; power-law )

      EmbeddedOmegaNatural : Type _
      EmbeddedOmegaNatural = ⟨ Forcing.OrdinaryNaturals.NaturalNumbers Extension.structure (embed Naturals.ω) ⟩♯

      embedded-omega-natural : EmbeddedOmegaNatural
      embedded-omega-natural = Forcing.GroundNaturals.FromTheory.image-natural
        𝒮 Extension.structure (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
        (λ axiom → OrdinaryZFC.axioms model (Forcing.AxiomSyntax.zf axiom)) describes
        (λ x y equal → equal) (λ x y equal → equal) Extension.modelsZF Extension.describesQ
        Naturals.ω Naturals.omega-natural embed
        members

      FamilyPowerLaw : Type _
      FamilyPowerLaw = ⟨ Forcing.PowerSyntax.Power Extension.structure Family.power (embed Naturals.ω) ⟩♯

      power-law : FamilyPowerLaw
      power-law = Family.power-law

      private
        RowFiber : Extension.Carrier → Extension.Carrier → Ω♯ (ℓ-suc ℓ)
        RowFiber x D = Model._∈ᴱ_ x (embed κ) ∧̃ Fibered.Fiber (rowFormula (embed Application.one-bit) Function.graph) (embed Naturals.ω) x D

        entry-law : (x D : Extension.Carrier) → ⟨ Codes.Entry x D Family.graph ⟩♯ → ⟨ RowFiber x D ⟩♯
        entry-law x D = subst {x = Codes.Entry x D Family.graph} {y = RowFiber x D} ⟨_⟩♯ (Family.entry-reading x D)

        member-at : (o F W x y z D : Extension.Carrier) → ⟨ Fibered.Fiber (rowFormula o F) W x D ⟩♯
          → ⟨ Model._∈ᴱ_ y W ⟩♯ → ⟨ Codes.KPair z x y ⟩♯ → Extension.membership y D ≡ Codes.Entry z o F
        member-at o F W x y z D law hy pair = Ω♯≡ forward backward
          where
          forward : ⟨ Extension.membership y D ⟩♯ → ⟨ Codes.Entry z o F ⟩♯
          forward member = rec¬¬ (Codes.Entry z o F)
            (λ { (q , hq , edge) → subst (λ w → ⟨ Codes.Entry w o F ⟩♯) (Unique.kpair-unique q z x y hq pair) edge })
            (subst ⟨_⟩♯ (row-reading o F x y) (snd (fst (law y) member)))
          backward : ⟨ Codes.Entry z o F ⟩♯ → ⟨ Extension.membership y D ⟩♯
          backward edge = snd (law y) (hy , subst ⟨_⟩♯ (sym (row-reading o F x y)) ∣ z , pair , edge ∣¬¬)

      row-member : (i n a : S) → ⟨ n ∈ˢ Naturals.ω ⟩♯ → ⟨ KPair a i n ⟩♯
        → (D : Extension.Carrier) → ⟨ Codes.Entry (embed i) D Family.graph ⟩♯
        → Extension.membership (embed n) D ≡ Codes.Entry (embed a) (embed Application.one-bit) Function.graph
      row-member i n a hn pair D entry = member-at (embed Application.one-bit) Function.graph (embed Naturals.ω) (embed i) (embed n) (embed a) D
        (snd (entry-law (embed i) D entry)) (subst ⟨_⟩♯ (sym (ground-membership n Naturals.ω)) hn) (image-kpair a i n pair)

      edge : (p a c : S) → ⟨ U p ⟩♯ → ⟨ Entry a c p ⟩♯ → ⟨ Codes.Entry (embed a) (embed c) Function.graph ⟩♯
      edge p a c hp entry = subst ⟨_⟩♯ (sym (Function.entry-reading (embed a) (embed c)))
        ∣ p , hp , ∣ a , ∣ c , entry , refl , refl ∣¬¬ ∣¬¬ ∣¬¬

      private
        split-contradiction : (i j n a c p : S) → ⟨ n ∈ˢ Naturals.ω ⟩♯
          → ⟨ KPair a i n ⟩♯ → ⟨ KPair c j n ⟩♯ → ⟨ U p ⟩♯
          → ⟨ Entry a Application.zero-bit p ⟩♯ → ⟨ Entry c Application.one-bit p ⟩♯
          → (D : Extension.Carrier) → ⟨ Codes.Entry (embed i) D Family.graph ⟩♯
          → ⟨ Codes.Entry (embed j) D Family.graph ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
        split-contradiction i j n a c p hn pairI pairJ hp zeroEntry oneEntry D first second =
          Application.bit-distinct (OrdinaryZFC.equality-realizes model Application.zero-bit Application.one-bit
            (Ground.injective Application.zero-bit Application.one-bit same))
          where
          one-member : ⟨ Extension.membership (embed n) D ⟩♯
          one-member = subst ⟨_⟩♯ (sym (row-member j n c hn pairJ D second))
            (edge p c Application.one-bit hp oneEntry)

          one-edge : ⟨ Codes.Entry (embed a) (embed Application.one-bit) Function.graph ⟩♯
          one-edge = subst ⟨_⟩♯ (row-member i n a hn pairI D first) one-member

          same : embed Application.zero-bit ≡ embed Application.one-bit
          same = snd (snd generic-function) (embed a) (embed Application.zero-bit) (embed Application.one-bit)
            (edge p a Application.zero-bit hp zeroEntry , one-edge)

        split-impossible : (i j : S) (D : Extension.Carrier)
          → ⟨ Codes.Entry (embed i) D Family.graph ⟩♯ → ⟨ Codes.Entry (embed j) D Family.graph ⟩♯
          → ⟨ ∃̄[ p ∶ S ] U p ∧̃ Forcing.CohenCoordinates.Split 𝒮
            Naturals.ω i j Application.zero-bit Application.one-bit p ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
        split-impossible i j D first second = rec¬¬ ⊥̃
          (λ { (p , hp , split) → at-condition p hp split })
          where
          at-condition : (p : S) → ⟨ U p ⟩♯ → ⟨ Forcing.CohenCoordinates.Split 𝒮
            Naturals.ω i j Application.zero-bit Application.one-bit p ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
          at-condition p hp = rec¬¬ ⊥̃ (λ { (n , rest) → at-natural n rest })
            where
            at-natural : (n : S) → ⟨ ∃̄[ a ∶ S ] ∃̄[ c ∶ S ]
              (n ∈ˢ Naturals.ω) ∧̃ (KPair a i n ∧̃ (KPair c j n ∧̃
                (Entry a Application.zero-bit p ∧̃ Entry c Application.one-bit p))) ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
            at-natural n = rec¬¬ ⊥̃ (λ { (a , rest) → at-coordinate a rest })
              where
              at-coordinate : (a : S) → ⟨ ∃̄[ c ∶ S ] (n ∈ˢ Naturals.ω) ∧̃
                (KPair a i n ∧̃ (KPair c j n ∧̃
                  (Entry a Application.zero-bit p ∧̃ Entry c Application.one-bit p))) ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
              at-coordinate a = rec¬¬ ⊥̃
                (λ { (c , hn , pairI , pairJ , zeroEntry , oneEntry) →
                  split-contradiction i j n a c p hn pairI pairJ hp zeroEntry oneEntry D first second })

        row-injective : (i j : S) → ⟨ i ∈ˢ κ ⟩♯ → ⟨ j ∈ˢ κ ⟩♯
          → (D : Extension.Carrier) → ⟨ Codes.Entry (embed i) D Family.graph ⟩♯
          → ⟨ Codes.Entry (embed j) D Family.graph ⟩♯ → i ≡ j
        row-injective i j hi hj D first second = OrdinaryZFC.equality-reflects model i j
          (byCases (i ≈ˢ j) (i ≈ˢ j) (λ same → same)
            (λ different → ⊥*-rec (split-impossible i j D first second (Splitting.rows-split i j hi hj different))))

        injective : ⟨ FunctionSyntax.Injective Family.graph ⟩♯
        injective x y D (first , second) = rec¬¬ (Model._≈ˢ_ x y)
          (λ { (i , hi , ix) → rec¬¬ (Model._≈ˢ_ x y)
            (λ { (j , hj , jy) → sym ix ∙ cong embed (row-injective i j hi hj D
              (subst (λ v → ⟨ Codes.Entry v D Family.graph ⟩♯) (sym ix) first)
              (subst (λ v → ⟨ Codes.Entry v D Family.graph ⟩♯) (sym jy) second)) ∙ jy })
            (subst ⟨_⟩♯ (members κ y)
              (fst (entry-law y D second))) })
          (subst ⟨_⟩♯ (members κ x)
            (fst (entry-law x D first)))

      FamilyInjection : Type _
      FamilyInjection = ⟨ FunctionSyntax.Injection (embed κ) Family.power Family.graph ⟩♯

      injection : FamilyInjection
      injection = Family.function , injective
