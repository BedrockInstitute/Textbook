{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenFamily {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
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
import Forcing.ExtensionTheory
import Forcing.QuotientPresentation
import Forcing.PairProperties
import Forcing.Coding
import Forcing.FunctionSyntax
import Forcing.Fibers

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasCollection; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model lem using ( membership-induction )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model using ( omega-natural; ω; natural-unique )
  private module WellOrders = Forcing.OrdinaryWellOrder.FromZFC 𝒮 model lem using ( hasWellOrder )
  private module Application = Forcing.Cohen.FromZFC 𝒮 model lem using ( bit-distinct; bits; one-bit; zero-bit; zero-member; module OnCardinal )
  private module Coordinates = Forcing.CohenCoordinates.FromZFC 𝒮 model lem using ( module OnCardinal )
  private module Functions = Forcing.GenericFunction.FromZFC 𝒮 model lem using ( module AtGeneric )
  private module Quotients = Forcing.ExtensionTheory.WithOperations 𝒮 (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model) Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection Sets.hasInfinity WellOrders.hasWellOrder using ( module AtGeneric )

  module OnCardinal (κ : S) where

    module Cohen = Application.OnCardinal κ
    private module Rows = Coordinates.OnCardinal κ using ( module AtGeneric )

    module AtGeneric (U : S → hProp ℓ) (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      module Extension = Quotients.AtGeneric lem Cohen.carrier Cohen.relation Cohen.carrier Cohen.order U generic using ( Carrier; FoundationWitness; ValidName; extensional; hasChoice; hasCollection; hasEmpty; hasFoundation; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion; hasUniqueChoice; membership; modelsZF; modelsZFC; ordinaryZFC; point; representative; structure; value; value-membership; module Theory; module WithConstants )
      private module Model = hPropView Extension.structure using ( _≈ˢ_; isSetS )
      private module Codes = Forcing.Coding Extension.structure using ( Entry; KPair; binary; binary-reading; entryAt; kPairAt )
      private module FunctionSyntax = Forcing.FunctionSyntax Extension.structure using ( Function; Injection; Injective )
      private module Semantics = FOL.Semantics.At Extension.structure Extension.Carrier id using ( _⊨_ )
      private module Fibers = Forcing.Fibers.FromZFC Extension.structure Extension.ordinaryZFC using ( module Family )
      private module Equality = Forcing.PairProperties.WithEquality Extension.structure (λ x y equal → equal) (λ x y equal → equal) using ( module WithPairing )
      private module Pairing = Equality.WithPairing Extension.hasPair using ( module WithExtensionality )
      private module Unique = Pairing.WithExtensionality (λ {s} {t} agree → Extension.extensional s t agree) using ( kpair-unique )
      private module Input = Cohen.AtGeneric U generic using ( coordinate-value )
      private module Splitting = Rows.AtGeneric U generic using ( rows-split )
      private module Constructor = Functions.AtGeneric Cohen.carrier Cohen.relation Cohen.carrier Cohen.order U generic using ( module AtBase; module Extension )
      open Generic generic using ( inhabited; proper; upward )

      base-generic : ⟨ U Cohen.base ⟩
      base-generic = rec₁ ⟨ U Cohen.base ⟩isProp
        (λ { (p , hp) → upward p Cohen.base hp Cohen.base-positive (Cohen.greatest p (fst (proper p hp))) }) inhabited

      module Function = Constructor.AtBase Cohen.base base-generic Cohen.coordinates Application.bits
        (λ p hp → fst (subst ⟨_⟩ (Cohen.carrier-reading p) (fst (proper p hp))))
        (λ p q entry → snd (snd (subst ⟨_⟩ (Cohen.entry-reading p q) entry)))
        (λ a ha → Input.coordinate-value a Application.zero-bit ha Application.zero-member) using ( entry-reading; function; graph; module Ground )

      module Ground = Function.Ground
      open Ground using ( embed; checked-value )
      private module Presentation = Forcing.QuotientPresentation Extension.structure Extension.ValidName Extension.value Extension.representative using ( with-membership; module Along )
      private module Agreement = Presentation.Along Constructor.Extension.membership (λ s t → Extension.value-membership s t ∙ sym (Constructor.Extension.value-membership s t)) using ( agreement; membership-path )

      private
        with-membership : (Extension.Carrier → Extension.Carrier → hProp ℓ) → ZFStructureₕ ℓ
        with-membership = Presentation.with-membership

        membership-agreement : (x y : Extension.Carrier)
          → Extension.membership x y ≡ Constructor.Extension.membership x y
        membership-agreement = Agreement.agreement

        membership-path : Extension.membership ≡ Constructor.Extension.membership
        membership-path = Agreement.membership-path

        members : (a : S) (v : Extension.Carrier)
          → Extension.membership v (embed a)
            ≡ (∃[ c ∶ S ] (c ∈ˢ a) ⊓ Model._≈ˢ_ (embed c) v)
        members a v = membership-agreement v (embed a) ∙ Ground.membership-reading a v

        image-kpair : (a i n : S) → ⟨ KPair a i n ⟩ → ⟨ Codes.KPair (embed a) (embed i) (embed n) ⟩
        image-kpair a i n pair = subst ⟨_⟩
          (cong (λ member → Forcing.Coding.KPair (with-membership member) (embed a) (embed i) (embed n))
            (sym membership-path)) (Ground.image-kpair a i n pair)

        entry-agreement : (x y : Extension.Carrier)
          → Codes.Entry x y Function.graph
            ≡ Forcing.Coding.Entry Constructor.Extension.structure x y Function.graph
        entry-agreement x y = cong
          (λ member → Forcing.Coding.Entry (with-membership member) x y Function.graph) membership-path

      ground-membership : (a b : S) → Extension.membership (embed a) (embed b) ≡ (a ∈ˢ b)
      ground-membership a b = membership-agreement (embed a) (embed b) ∙ Ground.ground-membership a b

      GenericFunctionLaw : Type _
      GenericFunctionLaw = ⟨ FunctionSyntax.Function (embed Cohen.coordinates) (embed Application.bits) Function.graph ⟩

      generic-function : GenericFunctionLaw
      generic-function = subst ⟨_⟩
        (cong (λ member → Forcing.FunctionSyntax.Function (with-membership member)
          (embed Cohen.coordinates) (embed Application.bits) Function.graph) (sym membership-path)) Function.function

      private
        rowSchema : Formula Extension.Carrier 4
        rowSchema = ∃̇ (Codes.kPairAt zero (suc zero) (suc (suc zero))
          ∧̇ Codes.entryAt zero (suc (suc (suc zero))) (suc (suc (suc (suc zero)))))

      rowFormula : Extension.Carrier → Extension.Carrier → Formula Extension.Carrier 2
      rowFormula o F = Codes.binary rowSchema (o ∷ F ∷ [])

      row-reading : (o F i n : Extension.Carrier)
        → Semantics._⊨_ (i ∷ n ∷ []) (rowFormula o F) ≡
          (∃[ a ∶ Extension.Carrier ] Codes.KPair a i n ⊓ Codes.Entry a o F)
      row-reading o F i n = Codes.binary-reading rowSchema (o ∷ F ∷ []) i n

      module Family = Fibers.Family (embed κ) (embed Naturals.ω) (rowFormula (embed Application.one-bit) Function.graph) using ( entry-reading; function; graph; power; power-law )

      EmbeddedOmegaNatural : Type _
      EmbeddedOmegaNatural = ⟨ Forcing.OrdinaryNaturals.NaturalNumbers Extension.structure (embed Naturals.ω) ⟩

      embedded-omega-natural : EmbeddedOmegaNatural
      embedded-omega-natural = Forcing.GroundNaturals.FromTheory.image-natural
        𝒮 Extension.structure (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
        (λ axiom → OrdinaryZFC.axioms model (Forcing.AxiomSyntax.zf axiom))
        (λ x y equal → equal) (λ x y equal → equal) Extension.modelsZF lem
        Naturals.ω Naturals.omega-natural embed
        members

      FamilyPowerLaw : Type _
      FamilyPowerLaw = ⟨ Forcing.PowerSyntax.Power Extension.structure Family.power (embed Naturals.ω) ⟩

      power-law : FamilyPowerLaw
      power-law = Family.power-law

      row-member : (i n a : S) → ⟨ n ∈ˢ Naturals.ω ⟩ → ⟨ KPair a i n ⟩
        → (D : Extension.Carrier) → ⟨ Codes.Entry (embed i) D Family.graph ⟩
        → Extension.membership (embed n) D ≡ Codes.Entry (embed a) (embed Application.one-bit) Function.graph
      row-member i n a hn pair D entry = ⇔toPath forward backward
        where
        law : ⟨ Forcing.Fibers.Fiber Extension.structure
          (rowFormula (embed Application.one-bit) Function.graph) (embed Naturals.ω) (embed i) D ⟩
        law = snd (subst ⟨_⟩ (Family.entry-reading (embed i) D) entry)

        forward : ⟨ Extension.membership (embed n) D ⟩
          → ⟨ Codes.Entry (embed a) (embed Application.one-bit) Function.graph ⟩
        forward member = rec₁ ⟨ Codes.Entry (embed a) (embed Application.one-bit) Function.graph ⟩isProp
          (λ { (q , hq , edge) → subst
            (λ x → ⟨ Codes.Entry x (embed Application.one-bit) Function.graph ⟩)
            (Unique.kpair-unique q (embed a) (embed i) (embed n) hq (image-kpair a i n pair)) edge })
          (subst ⟨_⟩ (row-reading (embed Application.one-bit) Function.graph (embed i) (embed n)) (snd (fst (law (embed n)) member)))

        backward : ⟨ Codes.Entry (embed a) (embed Application.one-bit) Function.graph ⟩
          → ⟨ Extension.membership (embed n) D ⟩
        backward edge = snd (law (embed n))
          (subst ⟨_⟩ (sym (ground-membership n Naturals.ω)) hn ,
            subst ⟨_⟩ (sym (row-reading (embed Application.one-bit) Function.graph (embed i) (embed n)))
              ∣ embed a , image-kpair a i n pair , edge ∣₁)

      edge : (p a c : S) → ⟨ U p ⟩ → ⟨ Entry a c p ⟩ → ⟨ Codes.Entry (embed a) (embed c) Function.graph ⟩
      edge p a c hp entry = subst ⟨_⟩ (sym (entry-agreement (embed a) (embed c) ∙ Function.entry-reading (embed a) (embed c)))
        ∣ p , hp , ∣ a , ∣ c , entry , refl , refl ∣₁ ∣₁ ∣₁

      private
        split-contradiction : (i j n a c p : S) → ⟨ n ∈ˢ Naturals.ω ⟩
          → ⟨ KPair a i n ⟩ → ⟨ KPair c j n ⟩ → ⟨ U p ⟩
          → ⟨ Entry a Application.zero-bit p ⟩ → ⟨ Entry c Application.one-bit p ⟩
          → (D : Extension.Carrier) → ⟨ Codes.Entry (embed i) D Family.graph ⟩
          → ⟨ Codes.Entry (embed j) D Family.graph ⟩ → ⟨ ⊥ {ℓ} ⟩
        split-contradiction i j n a c p hn pairI pairJ hp zeroEntry oneEntry D first second =
          Application.bit-distinct (OrdinaryZFC.equality-realizes model Application.zero-bit Application.one-bit
            (Ground.injective Application.zero-bit Application.one-bit same))
          where
          one-member : ⟨ Extension.membership (embed n) D ⟩
          one-member = subst ⟨_⟩ (sym (row-member j n c hn pairJ D second))
            (edge p c Application.one-bit hp oneEntry)

          one-edge : ⟨ Codes.Entry (embed a) (embed Application.one-bit) Function.graph ⟩
          one-edge = subst ⟨_⟩ (row-member i n a hn pairI D first) one-member

          same : embed Application.zero-bit ≡ embed Application.one-bit
          same = snd (snd generic-function) (embed a) (embed Application.zero-bit) (embed Application.one-bit)
            (edge p a Application.zero-bit hp zeroEntry , one-edge)

        split-impossible : (i j : S) (D : Extension.Carrier)
          → ⟨ Codes.Entry (embed i) D Family.graph ⟩ → ⟨ Codes.Entry (embed j) D Family.graph ⟩
          → ⟨ ∃[ p ∶ S ] U p ⊓ Forcing.CohenCoordinates.Split 𝒮
            Naturals.ω i j Application.zero-bit Application.one-bit p ⟩ → ⟨ ⊥ {ℓ} ⟩
        split-impossible i j D first second = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (p , hp , split) → at-condition p hp split })
          where
          at-condition : (p : S) → ⟨ U p ⟩ → ⟨ Forcing.CohenCoordinates.Split 𝒮
            Naturals.ω i j Application.zero-bit Application.one-bit p ⟩ → ⟨ ⊥ {ℓ} ⟩
          at-condition p hp = rec₁ ⟨ ⊥ {ℓ} ⟩isProp (λ { (n , rest) → at-natural n rest })
            where
            at-natural : (n : S) → ⟨ ∃[ a ∶ S ] ∃[ c ∶ S ]
              (n ∈ˢ Naturals.ω) ⊓ (KPair a i n ⊓ (KPair c j n ⊓
                (Entry a Application.zero-bit p ⊓ Entry c Application.one-bit p))) ⟩ → ⟨ ⊥ {ℓ} ⟩
            at-natural n = rec₁ ⟨ ⊥ {ℓ} ⟩isProp (λ { (a , rest) → at-coordinate a rest })
              where
              at-coordinate : (a : S) → ⟨ ∃[ c ∶ S ] (n ∈ˢ Naturals.ω) ⊓
                (KPair a i n ⊓ (KPair c j n ⊓
                  (Entry a Application.zero-bit p ⊓ Entry c Application.one-bit p))) ⟩ → ⟨ ⊥ {ℓ} ⟩
              at-coordinate a = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                (λ { (c , hn , pairI , pairJ , zeroEntry , oneEntry) →
                  split-contradiction i j n a c p hn pairI pairJ hp zeroEntry oneEntry D first second })

        row-injective : (i j : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ j ∈ˢ κ ⟩
          → (D : Extension.Carrier) → ⟨ Codes.Entry (embed i) D Family.graph ⟩
          → ⟨ Codes.Entry (embed j) D Family.graph ⟩ → i ≡ j
        row-injective i j hi hj D first second = decide (lem (i ≈ˢ j))
          where
          decide : Dec ⟨ i ≈ˢ j ⟩ → i ≡ j
          decide (yes same) = OrdinaryZFC.equality-reflects model i j same
          decide (no different) = ⊥*-rec (split-impossible i j D first second
            (Splitting.rows-split i j hi hj (λ same → ⊥₀-rec (different same))))

        injective : ⟨ FunctionSyntax.Injective Family.graph ⟩
        injective x y D (first , second) = rec₁ (Model.isSetS x y)
          (λ { (i , hi , ix) → rec₁ (Model.isSetS x y)
            (λ { (j , hj , jy) → sym ix ∙ cong embed (row-injective i j hi hj D
              (subst (λ v → ⟨ Codes.Entry v D Family.graph ⟩) (sym ix) first)
              (subst (λ v → ⟨ Codes.Entry v D Family.graph ⟩) (sym jy) second)) ∙ jy })
            (subst ⟨_⟩ (members κ y)
              (fst (subst ⟨_⟩ (Family.entry-reading y D) second))) })
          (subst ⟨_⟩ (members κ x)
            (fst (subst ⟨_⟩ (Family.entry-reading x D) first)))

      FamilyInjection : Type _
      FamilyInjection = ⟨ FunctionSyntax.Injection (embed κ) Family.power Family.graph ⟩

      injection : FamilyInjection
      injection = Family.function , injective
