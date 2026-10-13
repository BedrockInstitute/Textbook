{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.WellOrderCollapse {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading )
open import Forcing.OrdinalSyntax 𝒮
  using ( Ordinal; ordinalAt; ordinal-transitive; module WithConstants )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.RecursionSyntax 𝒮 using ( Coverage; module WithRelation )
open import Forcing.WellOrderRecursion 𝒮 using ( predecessorFormula; predecessor-reading )
import Forcing.AxiomSyntax
import Forcing.Transitivity
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.GraphOperations
import Forcing.RecursionRange
import Forcing.OrderTypeSyntax
import Forcing.WellOrderInduction
import Forcing.WellOrderRecursion

open import Forcing.Extraction 𝒮 using ( rec≡; DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
private module Types = Forcing.OrderTypeSyntax 𝒮 using ( Body; Collapse; OrderType; Range )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair; hasSeparation; hasUnion )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( no-self-member; natural-unique )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models describes using ( from-ordinal-members )
  private module Induction = Forcing.WellOrderInduction.FromTheory 𝒮 reflect models describes using ( formula-induction )
  private module Recursion = Forcing.WellOrderRecursion.FromTheory 𝒮 reflect realize models describes using ( module On )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; range; range-reading )
  open Operations public using ( range; range-reading; entry-range )

  module On (D W : S) (order : ⟨ WellOrder D W ⟩♯) where

    module Syntax = WithRelation (predecessorFormula D W) using ( Graph )
    module Range = Forcing.RecursionRange.WithPredecessors 𝒮 (predecessorFormula D W) using ( Body; RangeStep; range-step-reading; rangeStep; module FromTheory )
    private module ActualRange = Range.FromTheory reflect realize models describes using ( operator )
    private module ActualRecursion = Recursion.On D W order Range.rangeStep (ActualRange.operator D) using ( complete; unique; graph-domain )
    private
      body-forward : (F x z : S) → ⟨ Range.Body F x z ⟩♯ → ⟨ Types.Body D W F x z ⟩♯
      body-forward F x z = map¬¬ (λ { (y , before , entry) → y ,
        fst (subst ⟨_⟩♯ (predecessor-reading D W y x) before) ,
        snd (subst ⟨_⟩♯ (predecessor-reading D W y x) before) , entry })

      body-backward : (F x z : S) → ⟨ Types.Body D W F x z ⟩♯ → ⟨ Range.Body F x z ⟩♯
      body-backward F x z = map¬¬ (λ { (y , hy , before , entry) → y ,
        subst ⟨_⟩♯ (sym (predecessor-reading D W y x)) (hy , before) , entry })

    graph-from-collapse : (F : S) → ⟨ Types.Collapse D W F ⟩♯ → ⟨ Syntax.Graph D Range.rangeStep F ⟩♯
    graph-from-collapse F collapsed = fst collapsed , λ x t root →
      (λ y before → fst (snd collapsed) y (fst (subst ⟨_⟩♯ (predecessor-reading D W y x) before))) ,
      subst ⟨_⟩♯ (sym (Range.range-step-reading F x t))
        (λ z → (λ member → body-backward F x z (fst (snd (snd collapsed) x t root z) member)) ,
          (λ body → snd (snd (snd collapsed) x t root z) (body-forward F x z body)))

    collapse-unique : (F G x s t : S) → ⟨ Types.Collapse D W F ⟩♯ → ⟨ Types.Collapse D W G ⟩♯
      → ⟨ Entry x s F ⟩♯ → ⟨ Entry x t G ⟩♯ → s ≡ t
    collapse-unique F G x s t collapseF collapseG hs ht = ActualRecursion.unique x s t
      ∣ F , graph-from-collapse F collapseF , hs ∣¬¬ ∣ G , graph-from-collapse G collapseG , ht ∣¬¬

    module FromGraph (F : S) (good : ⟨ Syntax.Graph D Range.rangeStep F ⟩♯)
      (coverage : ⟨ Coverage F D ⟩♯) where

      domain : (x t : S) → ⟨ Entry x t F ⟩♯ → ⟨ x ∈ˢ D ⟩♯
      domain x t = ActualRecursion.graph-domain F x t good

      functional : (x s t : S) → ⟨ Entry x s F ⟩♯ → ⟨ Entry x t F ⟩♯ → s ≡ t
      functional x s t hs ht = ActualRecursion.unique x s t ∣ F , good , hs ∣¬¬ ∣ F , good , ht ∣¬¬

      private
        result : (x t : S) → ⟨ Entry x t F ⟩♯ → ⟨ Range.RangeStep F x t ⟩♯
        result x t root = subst ⟨_⟩♯ (Range.range-step-reading F x t) (snd (snd good x t root))

      member-out : (x t z : S) → ⟨ Entry x t F ⟩♯ → ⟨ z ∈ˢ t ⟩♯
        → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ D) ∧̃ (Entry y x W ∧̃ Entry y z F) ⟩♯
      member-out x t z root member = map¬¬
        (λ { (y , before , entry) → y , fst (subst ⟨_⟩♯ (predecessor-reading D W y x) before) ,
          snd (subst ⟨_⟩♯ (predecessor-reading D W y x) before) , entry })
        (fst (result x t root z) member)

      member-in : (x t z : S) → ⟨ Entry x t F ⟩♯ → (y : S) → ⟨ y ∈ˢ D ⟩♯
        → ⟨ Entry y x W ⟩♯ → ⟨ Entry y z F ⟩♯ → ⟨ z ∈ˢ t ⟩♯
      member-in x t z root y hy before entry = snd (result x t root z)
        ∣ y , subst ⟨_⟩♯ (sym (predecessor-reading D W y x)) (hy , before) , entry ∣¬¬

      private
        AllOrdinal : S → Ω♯ (ℓ-suc ℓ)
        AllOrdinal x = ∀̃[ t ∶ S ] Entry x t F ⇒̃ Ordinal t

        ordinalSchema : Formula S 2
        ordinalSchema = ∀̇ (entryAt (suc zero) zero (suc (suc zero)) ⇒̇ ordinalAt zero)

        ordinalFormula : Formula S 1
        ordinalFormula = unary ordinalSchema (F ∷ [])

        ordinal-reading : (x : S) → ((x ∷ []) ⊨ ordinalFormula) ≡ AllOrdinal x
        ordinal-reading x = unary-reading ordinalSchema (F ∷ []) x
          ∙ cong (λ P → ∀̃[ t ∶ S ] P t)
            (funExt (λ t → cong (Entry x t F ⇒̃_) (WithConstants.ordinal-reading S id zero (t ∷ x ∷ F ∷ []))))

      value-ordinal : (x : S) → ⟨ x ∈ˢ D ⟩♯ → (t : S) → ⟨ Entry x t F ⟩♯ → ⟨ Ordinal t ⟩♯
      value-ordinal x hx = subst ⟨_⟩♯ (ordinal-reading x)
        (Induction.formula-induction D W order ordinalFormula
          (λ y hy ih → subst ⟨_⟩♯ (sym (ordinal-reading y))
            (step y hy (λ z hz before → subst ⟨_⟩♯ (ordinal-reading z) (ih z hz before)))) x hx)
        where
        step : (x : S) → ⟨ x ∈ˢ D ⟩♯
          → ((y : S) → ⟨ y ∈ˢ D ⟩♯ → ⟨ Entry y x W ⟩♯ → ⟨ AllOrdinal y ⟩♯)
          → ⟨ AllOrdinal x ⟩♯
        step x hx ih t root = Ordinals.from-ordinal-members t trans members
          where
          members : (z : S) → ⟨ z ∈ˢ t ⟩♯ → ⟨ Ordinal z ⟩♯
          members z hz = rec¬¬ (Ordinal z)
            (λ { (y , hy , before , entry) → ih y hy before z entry }) (member-out x t z root hz)

          trans : ⟨ Forcing.Transitivity.Transitive 𝒮 t ⟩♯
          trans z hz v hv = rec¬¬ (v ∈ˢ t)
            (λ { (y , hy , before , entry) → rec¬¬ (v ∈ˢ t)
              (λ { (a , ha , ay , value) → member-in x t v root a ha
                (fst (snd order) a ha y hy x hx ay before) value })
              (member-out y z v entry hv) }) (member-out x t z root hz)

      injective : (x y s t : S) → ⟨ Entry x s F ⟩♯ → ⟨ Entry y t F ⟩♯ → s ≡ t → x ≡ y
      injective x y s t hs ht equal = rec≡ reflect realize
        (λ { (inl same) → reflect x y same
           ; (inr comparison) → rec≡ reflect realize
             (λ { (inl before) → ⊥*-rec (Naturals.no-self-member s
               (subst (λ v → ⟨ s ∈ˢ v ⟩♯) (sym equal) (member-in y t s ht x (domain x s hs) before hs)))
                ; (inr before) → ⊥*-rec (Naturals.no-self-member t
                  (subst (λ v → ⟨ t ∈ˢ v ⟩♯) equal (member-in x s t hs y (domain y t ht) before ht))) }) comparison })
        (fst (snd (snd order)) x (domain x s hs) y (domain y t ht))

      order-reading : (x y s t : S) → ⟨ Entry x s F ⟩♯ → ⟨ Entry y t F ⟩♯
        → Entry x y W ≡ (s ∈ˢ t)
      order-reading x y s t hs ht = Ω♯≡
        (λ before → member-in y t s ht x (domain x s hs) before hs)
        (λ member → rec¬¬ (Entry x y W)
          (λ { (a , ha , before , entry) → subst (λ v → ⟨ Entry v y W ⟩♯)
            (sym (injective x a s s hs entry refl)) before }) (member-out y t s ht member))

      collapse : ⟨ Types.Collapse D W F ⟩♯
      collapse = fst good , coverage , λ x t root z → member-out x t z root ,
        rec¬¬ (z ∈ˢ t) (λ { (y , hy , before , entry) → member-in x t z root y hy before entry })

      range-ordinal : ⟨ Ordinal (range F) ⟩♯
      range-ordinal = Ordinals.from-ordinal-members (range F) trans members
        where
        members : (t : S) → ⟨ t ∈ˢ range F ⟩♯ → ⟨ Ordinal t ⟩♯
        members t ht = rec¬¬ (Ordinal t)
          (λ { (x , root) → value-ordinal x (domain x t root) t root })
          (subst ⟨_⟩♯ (range-reading F t) ht)

        trans : ⟨ Forcing.Transitivity.Transitive 𝒮 (range F) ⟩♯
        trans t ht z hz = rec¬¬ (z ∈ˢ range F)
          (λ { (x , root) → rec¬¬ (z ∈ˢ range F)
            (λ { (y , hy , before , entry) → entry-range F y z entry }) (member-out x t z root hz) })
          (subst ⟨_⟩♯ (range-reading F t) ht)

    hasCollapse : ⟨ ∃̄[ F ∶ S ] Syntax.Graph D Range.rangeStep F
      ∧̃ (Coverage F D ∧̃ Ordinal (range F)) ⟩♯
    hasCollapse = map¬¬ (λ { (F , good , coverage) → F , good , coverage ,
      FromGraph.range-ordinal F good coverage }) ActualRecursion.complete

    hasOrderType : ⟨ ∃̄[ A ∶ S ] Types.OrderType D W A ⟩♯
    hasOrderType = map¬¬ build hasCollapse
      where
      build : Σ[ F ∶ S ] ⟨ Syntax.Graph D Range.rangeStep F ∧̃ (Coverage F D ∧̃ Ordinal (range F)) ⟩♯
        → Σ[ A ∶ S ] ⟨ Types.OrderType D W A ⟩♯
      build (F , good , coverage , ordinal) = range F , ordinal ,
        ∣ F , FromGraph.collapse F good coverage , actual-range ∣¬¬
        where
        actual-range : ⟨ Types.Range (range F) F ⟩♯
        actual-range t = (λ member → subst ⟨_⟩♯ (range-reading F t) member) ,
          (λ entries → subst ⟨_⟩♯ (sym (range-reading F t)) entries)

    private
      include-range : (F G B : S) → ⟨ Types.Collapse D W F ⟩♯ → ⟨ Types.Collapse D W G ⟩♯
        → ⟨ Types.Range B G ⟩♯ → (t : S) → ⟨ ∃̄[ x ∶ S ] Entry x t F ⟩♯ → ⟨ t ∈ˢ B ⟩♯
      include-range F G B collapseF collapseG target t = rec¬¬ (t ∈ˢ B)
        (λ { (x , entryF) → rec¬¬ (t ∈ˢ B)
          (λ { (u , entryG) → subst (λ v → ⟨ v ∈ˢ B ⟩♯)
            (sym (ActualRecursion.unique x t u ∣ F , goodF , entryF ∣¬¬ ∣ G , goodG , entryG ∣¬¬))
            (snd (target u) ∣ x , entryG ∣¬¬) })
          (fst (snd collapseG) x (ActualRecursion.graph-domain F x t goodF entryF)) })
        where
        goodF = graph-from-collapse F collapseF
        goodG = graph-from-collapse G collapseG

    order-type-unique : (A B : S) → ⟨ Types.OrderType D W A ⟩♯ → ⟨ Types.OrderType D W B ⟩♯ → A ≡ B
    order-type-unique A B typeA typeB = rec≡ reflect realize
      (λ { (F , collapseF , rangeA) → rec≡ reflect realize
        (λ { (G , collapseG , rangeB) → Sets.extensional (λ t → Ω♯≡
          (λ member → include-range F G B collapseF collapseG rangeB t (fst (rangeA t) member))
          (λ member → include-range G F A collapseG collapseF rangeA t (fst (rangeB t) member))) })
        (snd typeB) }) (snd typeA)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
