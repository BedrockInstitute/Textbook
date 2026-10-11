{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.GroundEmbedding {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf
  using ( isSheaf; ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; map♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.CheckSyntax 𝒮 using ( Check )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Coding 𝒮 using ( Singleton; Pair; KPair; Entry )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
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
import Forcing.ExtensionModel
import Forcing.GenericQuotient
import Forcing.Doctrine.Frame
open import Forcing.ClassicalSheaf using ( stable♯ )
import Forcing.CheckProperties

open import Forcing.Extraction 𝒮 using ( rec≡ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̃ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) (collect : HasCollection) (infinity : HasInfinity) (sheafS : isSheaf ℓ S) where

  private module Checks = Forcing.CheckForcing.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect sheafS using ( check; check-name; checked; module AtOrder )
  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 reflect realize extensional induction using ( unique )
  private module Equality = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Quotients = Forcing.ExtensionModel.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect infinity sheafS using ( module AtGeneric )
  private module Properties = Forcing.CheckProperties.WithOperations 𝒮 reflect realize extensional induction pairing using ( entry-in; entry-out )

  module AtGeneric (nr : NullResizing ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯⁺ ℓ) (generic : Generic B R z U) where

    module Extension = Quotients.AtGeneric nr B R z order U generic
      using ( ValidName; Carrier; value; membership; structure; value-equality; value-membership
            ; representative; point; extensional; value-entry-reading; names; values; EnvVal; env-cons
            ; env-values; lift-environment; names-vec; lift-formula; literal-truth; module WithConstants
            ; module Theory; sheafQ; GT-⊤; modelsZF; hasEmpty; hasPair; hasUnion; hasPower; hasSeparation
            ; hasReplacement; hasCollection; hasInfinity; hasFoundation; FoundationWitness; module WithChoice )
    private module Model = ZFStructure Extension.structure using ( _≈ˢ_ )
    private module Codes = Forcing.Coding Extension.structure using ( Entry; KPair; Pair; Singleton )
    private module Atomic = Equality.AtOrder B R z order using ( equality-lower )
    private module Reflection = Checks.AtOrder B R z order using ( equality-reflects )
    open Generic generic using ( proper; directed )
    private module Names = Forcing.GenericQuotient.WithOperations.AtGeneric 𝒮 reflect realize pairing separate unite power B R z order U generic using ( 𝒻; module Logic )
    open Forcing.Doctrine.Frame.Filter Names.𝒻 using ( gt-in; gt-out )

    member-at : (s t : Extension.ValidName) (p : S) → ⟨ U p ⟩♯ → ⟨ MemForce B R z p (fst s) (fst t) ⟩♯
      → ⟨ Extension.membership (Extension.value s) (Extension.value t) ⟩♯
    member-at s t p hp forced = gt-in {f = Names.Logic.memF s t} λ H → H (p , proper p hp) hp forced

    member-witness : (s t : Extension.ValidName) (T : Ω♯⁺ ℓ)
      → ⟨ Extension.membership (Extension.value s) (Extension.value t) ⟩♯
      → ((p : S) → ⟨ U p ⟩♯ → ⟨ MemForce B R z p (fst s) (fst t) ⟩♯ → ⟨ T ⟩♯) → ⟨ T ⟩♯
    member-witness s t T member k = stable♯ nr T λ no →
      gt-out {f = Names.Logic.memF s t} member λ c hc forced → no (k (fst c) hc forced)

    equal-witness : (s t : Extension.ValidName) (T : Ω♯⁺ ℓ) → Extension.value s ≡ Extension.value t
      → ((p : S) → ⟨ U p ⟩♯ → ⟨ EqForce B R z p (fst s) (fst t) ⟩♯ → ⟨ T ⟩♯) → ⟨ T ⟩♯
    equal-witness s t T equal k = stable♯ nr T λ no →
      gt-out {f = Names.Logic.eqF s t} (subst ⟨_⟩♯ (Extension.value-equality s t) equal)
        λ c hc forced → no (k (fst c) hc forced)

    CheckedValue : S → S → Extension.Carrier → Ω♯⁺ ℓ
    CheckedValue b x v = ∃̃[ t ∶ Extension.ValidName ] Check b x (fst t) ∧̃ Model._≈ˢ_ (Extension.value t) v

    checked-membership : (b : S) → ⟨ U b ⟩♯ → (x : S) (t : Extension.ValidName) → ⟨ Check b x (fst t) ⟩♯
      → (v : Extension.Carrier) → Extension.membership v (Extension.value t) ≡ (∃̃[ y ∶ S ] (y ∈ˢ x) ∧̃ CheckedValue b y v)
    checked-membership b hb x t checked v = Ω♯⁺≡ forward backward
      where
      target : Ω♯⁺ ℓ
      target = ∃̃[ y ∶ S ] (y ∈ˢ x) ∧̃ CheckedValue b y v

      forward : ⟨ Extension.membership v (Extension.value t) ⟩♯ → ⟨ target ⟩♯
      forward member = recΩ target (λ { (s , entries) → recΩ target
        (λ { (c , entry , hc , equal) → map♯ (λ { (y , hy , child) → y , hy , ∣ s , child , equal ∣♯ })
          (snd (Properties.entry-out b x (fst t) (fst s) c checked entry)) }) entries })
        (subst ⟨_⟩♯ (Extension.value-entry-reading t v) member)

      backward : ⟨ target ⟩♯ → ⟨ Extension.membership v (Extension.value t) ⟩♯
      backward = recΩ (Extension.membership v (Extension.value t)) (λ { (y , hy , valueY) →
        subst ⟨_⟩♯ (sym (Extension.value-entry-reading t v))
          (map♯ (λ { (s , child , equal) → s , ∣ b , Properties.entry-in b x (fst t) (fst s) b checked
            (realize b b refl , ∣ y , hy , child ∣♯) , hb , equal ∣♯ }) valueY) })

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      private
        hbB = fst (proper b hb)

      checkName : S → Extension.ValidName
      checkName x = Checks.check b x , Checks.check-name B b x hbB

      abstract
        embed : S → Extension.Carrier
        embed x = Extension.value (checkName x)

        checked-value : (x : S) → ⟨ CheckedValue b x (embed x) ⟩♯
        checked-value x = ∣ checkName x , Checks.checked b x , refl ∣♯

        value-reading : (x : S) (s : Extension.ValidName) → ⟨ Check b x (fst s) ⟩♯
          → Extension.value s ≡ embed x
        value-reading x s checked = cong Extension.value
          (Σ≡Prop (λ t → snd (fst (Name B t)))
            (Recursion.unique b x (fst s) (Checks.check b x) checked (Checks.checked b x)))

        private
          cv-to : (x : S) (v : Extension.Carrier) → ⟨ CheckedValue b x v ⟩♯ → ⟨ Model._≈ˢ_ (embed x) v ⟩♯
          cv-to x v = recΩ (Model._≈ˢ_ (embed x) v)
              (λ { (s , checked , equal) → sym (value-reading x s checked) ∙ equal })

          cv-from : (x : S) (v : Extension.Carrier) → ⟨ Model._≈ˢ_ (embed x) v ⟩♯ → ⟨ CheckedValue b x v ⟩♯
          cv-from x v equal = ∣ checkName x , Checks.checked b x , equal ∣♯

          checked-value-reading : (x : S) (v : Extension.Carrier)
            → CheckedValue b x v ≡ Model._≈ˢ_ (embed x) v
          checked-value-reading x v = Ω♯⁺≡ (cv-to x v) (cv-from x v)

        membership-reading : (a : S) (v : Extension.Carrier)
          → Extension.membership v (embed a)
            ≡ (∃̃[ c ∶ S ] (c ∈ˢ a) ∧̃ Model._≈ˢ_ (embed c) v)
        membership-reading a v = checked-membership b hb a (checkName a) (Checks.checked b a) v
          ∙ cong (λ P → ∃̃[ c ∶ S ] (c ∈ˢ a) ∧̃ P c)
            (funExt (λ c → checked-value-reading c v))

        injective : (x y : S) → embed x ≡ embed y → x ≡ y
        injective x y equal = reflect x y (equal-witness (checkName x) (checkName y) (x ≈ˢ y) equal
          λ p hp forced → recΩ (x ≈ˢ y)
            (λ { (r , hr , hrp , hrb) → realize x y (Reflection.equality-reflects b hbB x y
              (Checks.check b x) (Checks.check b y) r (Checks.checked b x) (Checks.checked b y) hrb
              (Atomic.equality-lower (Checks.check b x) (Checks.check b y)
                (snd (checkName x)) (snd (checkName y)) p r (fst (proper p hp)) hrp forced)) })
            (directed p b hp hb))

        ground-membership : (x y : S) → Extension.membership (embed x) (embed y) ≡ (x ∈ˢ y)
        ground-membership x y = membership-reading y (embed x) ∙ Ω♯⁺≡
          (recΩ (x ∈ˢ y) (λ { (c , hc , equal) →
            subst (λ v → ⟨ v ∈ˢ y ⟩♯) (injective c x equal) hc }))
          (λ member → ∣ x , member , refl ∣♯)

        image-singleton : (w u : S) → ⟨ Singleton w u ⟩♯ → ⟨ Codes.Singleton (embed w) (embed u) ⟩♯
        image-singleton w u (member , only) =
          subst ⟨_⟩♯ (sym (ground-membership u w)) member ,
          λ v hv → recΩ (Model._≈ˢ_ v (embed u))
            (λ { (c , hc , equal) → sym equal ∙ cong embed (reflect c u (only c hc)) })
            (subst ⟨_⟩♯ (membership-reading w v) hv)

        image-pair : (w u v : S) → ⟨ Pair w u v ⟩♯ → ⟨ Codes.Pair (embed w) (embed u) (embed v) ⟩♯
        image-pair w u v (hu , hv , only) =
          subst ⟨_⟩♯ (sym (ground-membership u w)) hu ,
          subst ⟨_⟩♯ (sym (ground-membership v w)) hv ,
          λ t ht → recΩ (Model._≈ˢ_ t (embed u) ∨̃ Model._≈ˢ_ t (embed v))
            (λ { (c , hc , equal) → map♯
              (λ { (inl same) → inl (sym equal ∙ cong embed (reflect c u same))
                 ; (inr same) → inr (sym equal ∙ cong embed (reflect c v same)) }) (only c hc) })
            (subst ⟨_⟩♯ (membership-reading w t) ht)

        image-kpair : (q u v : S) → ⟨ KPair q u v ⟩♯ → ⟨ Codes.KPair (embed q) (embed u) (embed v) ⟩♯
        image-kpair q u v (single , pair , only) =
          map♯ (λ { (w , hw , h) → embed w , subst ⟨_⟩♯ (sym (ground-membership w q)) hw ,
            image-singleton w u h }) single ,
          map♯ (λ { (w , hw , h) → embed w , subst ⟨_⟩♯ (sym (ground-membership w q)) hw ,
            image-pair w u v h }) pair ,
          λ t ht → recΩ (Codes.Singleton t (embed u) ∨̃ Codes.Pair t (embed u) (embed v))
            (λ { (w , hw , equal) → map♯
              (λ { (inl h) → inl (subst (λ a → ⟨ Codes.Singleton a (embed u) ⟩♯) equal (image-singleton w u h))
                 ; (inr h) → inr (subst (λ a → ⟨ Codes.Pair a (embed u) (embed v) ⟩♯) equal (image-pair w u v h)) })
              (only w hw) }) (subst ⟨_⟩♯ (membership-reading q t) ht)

        image-entry : (x y F : S) → ⟨ Entry x y F ⟩♯ → ⟨ Codes.Entry (embed x) (embed y) (embed F) ⟩♯
        image-entry x y F = map♯ (λ { (q , hq , pair) → embed q ,
          subst ⟨_⟩♯ (sym (ground-membership q F)) hq , image-kpair q x y pair })

      omega-natural : (ground-models : ModelsZF)
        → (target-models : Forcing.OrdinaryTheory.ModelsZF Extension.structure)
        → (ω : S) → ⟨ Forcing.OrdinaryNaturals.NaturalNumbers 𝒮 ω ⟩♯
        → ⟨ Forcing.OrdinaryNaturals.NaturalNumbers Extension.structure (embed ω) ⟩♯
      omega-natural ground-models target-models ω hω = Forcing.GroundNaturals.FromTheory.image-natural
        𝒮 Extension.structure reflect realize ground-models
        sheafS (λ x y equal → equal) (λ x y equal → equal) target-models Extension.sheafQ nr ω hω embed membership-reading

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models sheafS using ( extensional; hasCollection; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromTheory 𝒮 reflect realize models sheafS nr using ( membership-induction )
  open WithOperations reflect realize Sets.extensional Sets.hasPair Sets.hasSeparation
    Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection Sets.hasInfinity sheafS public

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) sheafS nr public
