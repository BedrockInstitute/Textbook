{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinaryHartogs {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( KPair; unary; unary-reading; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Relation; Injection; CardinalLE )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.Infinity 𝒮 using ( Successor )
open import Forcing.HartogsSyntax 𝒮
  using ( Code; SuccessorValue; Hartogs; codeAt; code-reading; successorValueAt; successor-value-reading )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.PairProperties
import Forcing.Products
import Forcing.GraphOperations
import Forcing.SetFunctions
import Forcing.OrdinalInjection
import Forcing.WellOrderCollapse
import Forcing.OrderTypeFunctions
import Forcing.OrderTypeSyntax
import Forcing.CardinalSyntax

open import Forcing.Extraction 𝒮 using ( rec≡; DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
private module Types = Forcing.OrderTypeSyntax 𝒮 using ( OrderType )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( hasPair; hasPower; hasReplacement; hasSeparation; hasUnion )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( no-self-member; successor; successor-law; successor-spec; successor-unique; natural-unique )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models describes using ( member-ordinal; successor-ordinal; trichotomy; union-ordinal )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair )
  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( cartesian; cartesian-reading )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( union; union-reading )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( compose; inclusion; restrict )
  private module Realizations = Forcing.OrdinalInjection.FromTheory 𝒮 reflect realize models describes using ( module On )
  private module Collapses = Forcing.WellOrderCollapse.FromTheory 𝒮 reflect realize models describes using ( module On )
  private module Inverses = Forcing.OrderTypeFunctions.FromTheory 𝒮 reflect realize models describes using ( inverse-injection )

  not-injection : (H A : S) → ⟨ Hartogs H A ⟩♯ → ⟨ CardinalLE H A ⇒̃ ⊥̃ ⟩♯
  not-injection H A law injection = Naturals.no-self-member H (snd (snd law H (fst law)) injection)

  hartogs-cardinal : (H A : S) → ⟨ Hartogs H A ⟩♯ → ⟨ Forcing.CardinalSyntax.Cardinal 𝒮 H ⟩♯
  hartogs-cardinal H A law = fst law , λ α member incoming → rec¬¬ ⊥̃
    (λ { (F , first) → rec¬¬ ⊥̃
      (λ { (G , second) → not-injection H A law (Functions.compose H α A F G first second) })
      (fst (snd law α (Ordinals.member-ordinal H α (fst law) member)) member) }) incoming

  hartogs-unique : (H J A : S) → ⟨ Hartogs H A ⟩♯ → ⟨ Hartogs J A ⟩♯ → H ≡ J
  hartogs-unique H J A first second = rec≡ reflect realize
    (λ { (inl same) → reflect H J same
       ; (inr comparison) → rec≡ reflect realize
         (λ { (inl below) → ⊥*-rec (not-injection H A first (fst (snd second H (fst first)) below))
            ; (inr below) → ⊥*-rec (not-injection J A second (fst (snd first J (fst second)) below)) }) comparison })
    (Ordinals.trichotomy H J (fst first) (fst second))

  module AtSet (A : S) where

    private
      P = ℩ (Sets.hasPower A)
      X = Products.cartesian A A
      Q = ℩ (Sets.hasPower X)
      space = Products.cartesian P Q

      codeSchema : Formula S 2
      codeSchema = codeAt (suc zero) zero
      codeFormula : Formula S 1
      codeFormula = unary codeSchema (A ∷ [])
      codesSupplier = Sets.hasSeparation space codeFormula
      codes = ℩ codesSupplier

      codeFormula-reading : (q : S) → ((q ∷ []) ⊨ codeFormula) ≡ Code A q
      codeFormula-reading q = unary-reading codeSchema (A ∷ []) q ∙ code-reading (suc zero) zero (q ∷ A ∷ [])

      codes-reading : (q : S) → (q ∈ˢ codes) ≡ ((q ∈ˢ space) ∧̃ Code A q)
      codes-reading q = ℩-spec codesSupplier q ∙ cong ((q ∈ˢ space) ∧̃_) (codeFormula-reading q)

      valueSchema : Formula S 3
      valueSchema = successorValueAt (suc (suc zero)) (suc zero) zero
      valueFormula : Formula S 2
      valueFormula = binary valueSchema (A ∷ [])

      valueFormula-reading : (t q : S) → ((t ∷ q ∷ []) ⊨ valueFormula) ≡ SuccessorValue A q t
      valueFormula-reading t q = binary-reading valueSchema (A ∷ []) t q
        ∙ successor-value-reading (suc (suc zero)) (suc zero) zero (t ∷ q ∷ A ∷ [])

      value-unique : (q s t : S) → ⟨ SuccessorValue A q s ⟩♯ → ⟨ SuccessorValue A q t ⟩♯ → ⟨ s ≈ˢ t ⟩♯
      value-unique q s t hs ht = rec¬¬ (s ≈ˢ t)
        (λ { (D , relations) → rec¬¬ (s ≈ˢ t)
          (λ { (W , types) → rec¬¬ (s ≈ˢ t)
            (λ { (α , pair , subset , order , type , successor) → compare D W α pair order type successor }) types }) relations }) hs
        where
        compare : (D W α : S) → ⟨ KPair q D W ⟩♯ → ⟨ WellOrder D W ⟩♯
          → ⟨ Types.OrderType D W α ⟩♯ → ⟨ Successor α s ⟩♯ → ⟨ s ≈ˢ t ⟩♯
        compare D W α pair order type successor = rec¬¬ (s ≈ˢ t)
          (λ { (E , relations) → rec¬¬ (s ≈ˢ t)
            (λ { (V , types) → rec¬¬ (s ≈ˢ t)
              (λ { (β , pairEV , subset , otherOrder , otherType , otherSuccessor) →
                let equal = Equality.kPair-injective q D W E V pair pairEV
                    same = Collapses.On.order-type-unique D W order α β type
                      (subst2 (λ d w → ⟨ Types.OrderType d w β ⟩♯) (sym (fst equal)) (sym (snd equal)) otherType)
                in realize s t (Naturals.successor-unique α s successor
                  ∙ cong Naturals.successor same ∙ sym (Naturals.successor-unique β t otherSuccessor)) }) types }) relations }) ht

      successorsSupplier = Sets.hasReplacement codes valueFormula
        (λ q s t hs ht → value-unique q s t
          (subst ⟨_⟩♯ (valueFormula-reading s q) hs) (subst ⟨_⟩♯ (valueFormula-reading t q) ht))
      successors = ℩ successorsSupplier

      successors-reading : (t : S) → (t ∈ˢ successors) ≡ (∃̄[ q ∶ S ] (q ∈ˢ codes) ∧̃ SuccessorValue A q t)
      successors-reading t = ℩-spec successorsSupplier t
        ∙ cong (λ P → ∃̄[ q ∶ S ] (q ∈ˢ codes) ∧̃ P q) (funExt (valueFormula-reading t))

      value-ordinal : (q t : S) → ⟨ SuccessorValue A q t ⟩♯ → ⟨ Ordinal t ⟩♯
      value-ordinal q t = rec¬¬ (Ordinal t)
        (λ { (D , relations) → rec¬¬ (Ordinal t)
          (λ { (W , types) → rec¬¬ (Ordinal t)
            (λ { (α , pair , subset , order , type , successor) →
              subst (λ v → ⟨ Ordinal v ⟩♯) (sym (Naturals.successor-unique α t successor))
                (Ordinals.successor-ordinal α (fst type)) }) types }) relations })

      successors-ordinal : (t : S) → ⟨ t ∈ˢ successors ⟩♯ → ⟨ Ordinal t ⟩♯
      successors-ordinal t member = rec¬¬ (Ordinal t)
        (λ { (q , hq , value) → value-ordinal q t value }) (subst ⟨_⟩♯ (successors-reading t) member)

    number : S
    number = Operations.union successors

    number-ordinal : ⟨ Ordinal number ⟩♯
    number-ordinal = Ordinals.union-ordinal successors successors-ordinal

    private
      code-in : (D W q : S) → ⟨ KPair q D W ⟩♯ → ⟨ D ⊆ˢ A ⟩♯
        → ⟨ WellOrder D W ⟩♯ → ⟨ Relation D D W ⟩♯ → ⟨ q ∈ˢ codes ⟩♯
      code-in D W q pair subset order typed = subst ⟨_⟩♯ (sym (codes-reading q))
        (member , ∣ D , ∣ W , pair , subset , order ∣¬¬ ∣¬¬)
        where
        relation-subset : ⟨ W ⊆ˢ X ⟩♯
        relation-subset p hp = subst ⟨_⟩♯ (sym (Products.cartesian-reading A A p))
          (map¬¬ (λ { (x , values) → x , subset x (rec¬¬ (x ∈ˢ D)
              (λ { (y , hx , hy , pairXY) → hx }) values) ,
            map¬¬ (λ { (y , hx , hy , pairXY) → y , subset y hy , pairXY }) values }) (typed p hp))

        member : ⟨ q ∈ˢ space ⟩♯
        member = subst ⟨_⟩♯ (sym (Products.cartesian-reading P Q q))
          ∣ D , subst ⟨_⟩♯ (sym (℩-spec (Sets.hasPower A) D)) subset ,
            ∣ W , subst ⟨_⟩♯ (sym (℩-spec (Sets.hasPower X) W)) relation-subset , pair ∣¬¬ ∣¬¬

    forward : (α : S) → ⟨ Ordinal α ⟩♯ → ⟨ CardinalLE α A ⟩♯ → ⟨ α ∈ˢ number ⟩♯
    forward α ordinal = rec¬¬ (α ∈ˢ number) build
      where
      build : Σ[ F ∶ S ] ⟨ Injection α A F ⟩♯ → ⟨ α ∈ˢ number ⟩♯
      build (F , injection) = subst ⟨_⟩♯ (sym (Operations.union-reading successors α))
        ∣ Naturals.successor α , subst ⟨_⟩♯ (sym (successors-reading (Naturals.successor α)))
          ∣ q , code-in Image.image Image.order q pair Image.image-subset Image.well-order Image.order-typed ,
            ∣ Image.image , ∣ Image.order , ∣ α , pair , Image.image-subset , Image.well-order ,
              Image.order-type , Naturals.successor-law α ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ ,
          subst ⟨_⟩♯ (sym (Naturals.successor-spec α α)) ∣ inr (realize α α refl) ∣¬¬ ∣¬¬
        where
        module Image = Realizations.On α A F ordinal injection using ( image; image-subset; order; order-type; order-typed; well-order )
        q = Pairing.ordered Image.image Image.order
        pair = Pairing.ordered-pair Image.image Image.order

    backward : (α : S) → ⟨ Ordinal α ⟩♯ → ⟨ α ∈ˢ number ⟩♯ → ⟨ CardinalLE α A ⟩♯
    backward α ordinal member = rec¬¬ (CardinalLE α A)
      (λ { (t , ht , member) → rec¬¬ (CardinalLE α A)
        (λ { (q , hq , value) → below q t value member }) (subst ⟨_⟩♯ (successors-reading t) ht) })
      (subst ⟨_⟩♯ (Operations.union-reading successors α) member)
      where
      below : (q t : S) → ⟨ SuccessorValue A q t ⟩♯ → ⟨ α ∈ˢ t ⟩♯ → ⟨ CardinalLE α A ⟩♯
      below q t value member = rec¬¬ (CardinalLE α A)
        (λ { (D , relations) → rec¬¬ (CardinalLE α A)
          (λ { (W , types) → rec¬¬ (CardinalLE α A)
            (λ { (β , pair , subset , order , type , successor) → rec¬¬ (CardinalLE α A)
              (λ { (inl smaller) → rec¬¬ (CardinalLE α A)
                (λ { (F , injection) → Functions.restrict α β A F
                  (ordinal-transitive β (fst type) α smaller) injection })
                (Inverses.inverse-injection D W β A order subset type)
                 ; (inr same) → subst (λ v → ⟨ CardinalLE v A ⟩♯) (sym (reflect α β same))
                   (Inverses.inverse-injection D W β A order subset type) })
              (subst ⟨_⟩♯ (Naturals.successor-spec β α)
                (subst (λ v → ⟨ α ∈ˢ v ⟩♯) (Naturals.successor-unique β t successor) member)) }) types }) relations }) value

    specification : ⟨ Hartogs number A ⟩♯
    specification = number-ordinal , λ α ordinal → backward α ordinal , forward α ordinal

  opaque
    hartogs : S → S
    hartogs = AtSet.number

  opaque
    unfolding hartogs

    hartogs-law : (A : S) → ⟨ Hartogs (hartogs A) A ⟩♯
    hartogs-law = AtSet.specification

  cardinal-above : (α : S) → ⟨ Ordinal α ⟩♯ → ⟨ (α ∈ˢ hartogs α) ∧̃ Forcing.CardinalSyntax.Cardinal 𝒮 (hartogs α) ⟩♯
  cardinal-above α ordinal = snd (snd (hartogs-law α) α ordinal)
    (Functions.inclusion α α (λ x hx → hx)) , hartogs-cardinal (hartogs α) α (hartogs-law α)

  hasHartogs : (A : S) → ⟨ ∃̄[ H ∶ S ] Hartogs H A ⟩♯
  hasHartogs A = ∣ hartogs A , hartogs-law A ∣¬¬

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
