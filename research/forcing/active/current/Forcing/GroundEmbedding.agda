{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.GroundEmbedding {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.CheckSyntax 𝒮 using ( Check )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Coding 𝒮 using ( Singleton; Pair; KPair; Entry )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.Infinity 𝒮 using ( HasInfinity )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
import Forcing.AxiomSyntax
import Forcing.OrdinaryTheory
import Forcing.OrdinaryNaturals
import Forcing.GroundNaturals
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.CheckRecursion
import Forcing.CheckForcing
import Forcing.Coding
import Forcing.AtomicEquivalence
import Forcing.ExtensionInfinity

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) (collect : HasCollection) (infinity : HasInfinity) where

  private module Checks = Forcing.CheckForcing.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect using ( check; check-name; checked; module AtOrder )
  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 reflect realize extensional induction using ( unique )
  private module Equality = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Quotients = Forcing.ExtensionInfinity.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect infinity using ( module AtGeneric )

  module AtGeneric (lem : LEM ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    module Extension = Quotients.AtGeneric lem B R z order U generic
    private module Model = hPropView Extension.structure using ( _≈ˢ_; isSetS )
    private module Codes = Forcing.Coding Extension.structure using ( Entry; KPair; Pair; Singleton )
    private module Atomic = Equality.AtOrder B R z order using ( equality-lower )
    private module Reflection = Checks.AtOrder B R z order using ( equality-reflects )
    open Generic generic using ( proper; directed )

    module AtBase (b : S) (hb : ⟨ U b ⟩) where

      private
        hbB = fst (proper b hb)

      checkName : S → Extension.ValidName
      checkName x = Checks.check b x , Checks.check-name B b x hbB

      abstract
        embed : S → Extension.Carrier
        embed x = Extension.value (checkName x)

        checked-value : (x : S) → ⟨ Extension.CheckedValue b x (embed x) ⟩
        checked-value x = ∣ checkName x , Checks.checked b x , refl ∣₁

        value-reading : (x : S) (s : Extension.ValidName) → ⟨ Check b x (fst s) ⟩
          → Extension.value s ≡ embed x
        value-reading x s checked = cong Extension.value
          (Σ≡Prop (λ t → ⟨ Name B t ⟩isProp)
            (Recursion.unique b x (fst s) (Checks.check b x) checked (Checks.checked b x)))

        private
          checked-value-reading : (x : S) (v : Extension.Carrier)
            → Extension.CheckedValue b x v ≡ Model._≈ˢ_ (embed x) v
          checked-value-reading x v = ⇔toPath
            (rec₁ (Model.isSetS (embed x) v)
              (λ { (s , checked , equal) → sym (value-reading x s checked) ∙ equal }))
            (λ equal → ∣ checkName x , Checks.checked b x , equal ∣₁)

        membership-reading : (a : S) (v : Extension.Carrier)
          → Extension.membership v (embed a)
            ≡ (∃[ c ∶ S ] (c ∈ˢ a) ⊓ Model._≈ˢ_ (embed c) v)
        membership-reading a v = Extension.checked-membership b hb a (checkName a) (Checks.checked b a) v
          ∙ cong (λ P → ∃[ c ∶ S ] (c ∈ˢ a) ⊓ P c)
            (funExt (λ c → checked-value-reading c v))

        injective : (x y : S) → embed x ≡ embed y → x ≡ y
        injective x y equal = rec₁ (isSetS x y)
          (λ { (p , hp , forced) → rec₁ (isSetS x y)
            (λ { (r , hr , hrp , hrb) → Reflection.equality-reflects b hbB x y
              (Checks.check b x) (Checks.check b y) r (Checks.checked b x) (Checks.checked b y) hrb
              (Atomic.equality-lower (Checks.check b x) (Checks.check b y)
                (snd (checkName x)) (snd (checkName y)) p r (fst forced) hrp forced) })
            (directed p b hp hb) })
          (subst ⟨_⟩ (Extension.value-equality (checkName x) (checkName y)) equal)

        ground-membership : (x y : S) → Extension.membership (embed x) (embed y) ≡ (x ∈ˢ y)
        ground-membership x y = membership-reading y (embed x) ∙ ⇔toPath
          (rec₁ ⟨ x ∈ˢ y ⟩isProp (λ { (c , hc , equal) →
            subst (λ v → ⟨ v ∈ˢ y ⟩) (injective c x equal) hc }))
          (λ member → ∣ x , member , refl ∣₁)

        image-singleton : (w u : S) → ⟨ Singleton w u ⟩ → ⟨ Codes.Singleton (embed w) (embed u) ⟩
        image-singleton w u (member , only) =
          subst ⟨_⟩ (sym (ground-membership u w)) member ,
          λ v hv → rec₁ (Model.isSetS v (embed u))
            (λ { (c , hc , equal) → sym equal ∙ cong embed (reflect c u (only c hc)) })
            (subst ⟨_⟩ (membership-reading w v) hv)

        image-pair : (w u v : S) → ⟨ Pair w u v ⟩ → ⟨ Codes.Pair (embed w) (embed u) (embed v) ⟩
        image-pair w u v (hu , hv , only) =
          subst ⟨_⟩ (sym (ground-membership u w)) hu ,
          subst ⟨_⟩ (sym (ground-membership v w)) hv ,
          λ t ht → rec₁ ⟨ Model._≈ˢ_ t (embed u) ⊔ Model._≈ˢ_ t (embed v) ⟩isProp
            (λ { (c , hc , equal) → map₁
              (λ { (inl same) → inl (sym equal ∙ cong embed (reflect c u same))
                 ; (inr same) → inr (sym equal ∙ cong embed (reflect c v same)) }) (only c hc) })
            (subst ⟨_⟩ (membership-reading w t) ht)

        image-kpair : (q u v : S) → ⟨ KPair q u v ⟩ → ⟨ Codes.KPair (embed q) (embed u) (embed v) ⟩
        image-kpair q u v (single , pair , only) =
          map₁ (λ { (w , hw , h) → embed w , subst ⟨_⟩ (sym (ground-membership w q)) hw ,
            image-singleton w u h }) single ,
          map₁ (λ { (w , hw , h) → embed w , subst ⟨_⟩ (sym (ground-membership w q)) hw ,
            image-pair w u v h }) pair ,
          λ t ht → rec₁ ⟨ Codes.Singleton t (embed u) ⊔ Codes.Pair t (embed u) (embed v) ⟩isProp
            (λ { (w , hw , equal) → map₁
              (λ { (inl h) → inl (subst (λ a → ⟨ Codes.Singleton a (embed u) ⟩) equal (image-singleton w u h))
                 ; (inr h) → inr (subst (λ a → ⟨ Codes.Pair a (embed u) (embed v) ⟩) equal (image-pair w u v h)) })
              (only w hw) }) (subst ⟨_⟩ (membership-reading q t) ht)

        image-entry : (x y F : S) → ⟨ Entry x y F ⟩ → ⟨ Codes.Entry (embed x) (embed y) (embed F) ⟩
        image-entry x y F = map₁ (λ { (q , hq , pair) → embed q ,
          subst ⟨_⟩ (sym (ground-membership q F)) hq , image-kpair q x y pair })

      omega-natural : (ground-models : ModelsZF)
        → (target-models : Forcing.OrdinaryTheory.ModelsZF Extension.structure)
        → (ω : S) → ⟨ Forcing.OrdinaryNaturals.NaturalNumbers 𝒮 ω ⟩
        → ⟨ Forcing.OrdinaryNaturals.NaturalNumbers Extension.structure (embed ω) ⟩
      omega-natural ground-models target-models ω hω = Forcing.GroundNaturals.FromTheory.image-natural
        𝒮 Extension.structure reflect realize ground-models (λ x y equal → equal) (λ x y equal → equal)
        target-models lem ω hω embed membership-reading

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( extensional; hasCollection; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion; hasReplacement )
  private module Induction = Forcing.OrdinaryInduction.FromTheory 𝒮 reflect realize models lem using ( membership-induction )
  open WithOperations reflect realize Sets.extensional Sets.hasPair Sets.hasSeparation
    Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection Sets.hasInfinity public

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) lem public
