{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NoNewOrdinals {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _⇒̇_; ∀̇_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.Transitivity 𝒮 using ( Transitive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.FunctionSyntax 𝒮 using ( Relation )
import FOL.Semantics
import FOL.ZFModel
import Forcing.Coding
import Forcing.Names
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.OrdinaryOrdinals
import Forcing.OrdinalSyntax
import Forcing.OrdinaryTheory
import Forcing.EntryInduction
import Forcing.GraphOperations
import Forcing.GroundFunctions
import Forcing.GroundOrdinals
import Forcing.WellOrder
import Forcing.OrdinalSubsetCases
import Forcing.OrdinalRanks
import Forcing.NameValueGraphs
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
private module SourceOrdinals = Forcing.OrdinalSyntax 𝒮 using ( Ordinal )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( hasHulls )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( member-ordinal )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; range )
  private module Names = Forcing.Names.WithEquality 𝒮 equality-reflects equality-realizes using ( support-entry )
  private module Ranks = Forcing.OrdinalRanks.FromZFC 𝒮 model describes using ( module AtHull )
  private module Values = Forcing.NameValueGraphs.FromZFC 𝒮 model describes using ( module AtGeneric )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    private module Sequences = Values.AtGeneric B R z order U generic using ( Value; module AtBase; module Choice; module Extension )
    module Extension = Sequences.Extension using ( describesQ; Carrier; ValidName; membership; modelsZF; representative; structure; value; value-entry-reading; value-membership )
    private module Model = ZFStructure Extension.structure using ( _∈ˢ_; _≈ˢ_ )
    private module Codes = Forcing.Coding Extension.structure using ( Entry; entryAt; unary; unary-reading )
    private module TargetOrdinals = Forcing.OrdinalSyntax Extension.structure using ( Ordinal; ordinal-transitive; ordinalAt )
    abstract
      target-model : Forcing.OrdinaryTheory.OrdinaryZFC Extension.structure
      target-model = Sequences.Choice.ordinaryZFC

      target-ZF : Forcing.OrdinaryTheory.ModelsZF Extension.structure
      target-ZF = Extension.modelsZF

    private module Target = Forcing.OrdinaryOrdinals.FromZFC Extension.structure target-model Extension.describesQ using ( member-ordinal )
    private module TargetInduction = Forcing.OrdinaryInduction.FromZFC Extension.structure target-model Extension.describesQ using ( membership-induction )
    private module Entries = Forcing.EntryInduction.WithInduction Extension.structure TargetInduction.membership-induction using ( entry-induction )
    private module Semantics = FOL.Semantics.At Extension.structure (stableTruth _) Extension.Carrier id using ( _⊨_ )
    private module TargetSets = FOL.ZFModel Extension.structure stableTruth using ( _⊆ˢ_ )

    private
      subset-cases : (x y : Extension.Carrier) → ⟨ TargetOrdinals.Ordinal x ⟩♯
        → ⟨ TargetOrdinals.Ordinal y ⟩♯ → ⟨ TargetSets._⊆ˢ_ x y ⟩♯
        → ⟨ Model._≈ˢ_ x y ∨̄ Model._∈ˢ_ x y ⟩♯
      subset-cases = Forcing.OrdinalSubsetCases.FromZFC.subset-cases Extension.structure target-model Extension.describesQ

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      module Ground = Sequences.AtBase.Ground b hb using ( embed; image-kpair; injective; membership-reading; value-reading; checked-value )
      open Ground using ( embed )
      private module Maps = Forcing.GroundFunctions.WithEmbedding 𝒮 Extension.structure equality-reflects (λ x y equal → equal) (λ x y equal → equal) embed Ground.injective Ground.membership-reading Ground.image-kpair using ( entry-reading; image-entry; image-member )
      private module Images = Forcing.GroundOrdinals.WithEmbedding 𝒮 Extension.structure equality-reflects (λ x y equal → equal) (λ x y equal → equal) target-ZF Extension.describesQ embed Ground.injective Ground.membership-reading using ( image-ordinal )

      private
        boundSchema : Formula Extension.Carrier 4
        boundSchema = (var zero ∈̇ var (suc zero)) ⇒̇ ∀̇ (∀̇
          (Codes.entryAt (suc (suc zero)) (suc zero) (suc (suc (suc (suc zero)))) ⇒̇
            (Codes.entryAt (suc (suc zero)) zero (suc (suc (suc (suc (suc zero))))) ⇒̇
              (TargetOrdinals.ordinalAt (suc zero) ⇒̇ Forcing.WellOrder.subsetAt Extension.structure (suc zero) zero))))

        Bound : (A F : S) → Extension.Carrier → Extension.Carrier → Ω♯ (ℓ-suc ℓ)
        Bound A F V a = (Model._∈ˢ_ a (embed A)) ⇒̃ (∀̃[ y ∶ Extension.Carrier ] ∀̃[ β ∶ Extension.Carrier ]
          Codes.Entry a y V ⇒̃ (Codes.Entry a β (embed F) ⇒̃
            (TargetOrdinals.Ordinal y ⇒̃ TargetSets._⊆ˢ_ y β)))

        boundFormula : (A F : S) → Extension.Carrier → Formula Extension.Carrier 1
        boundFormula A F V = Codes.unary boundSchema (embed A ∷ V ∷ embed F ∷ [])

        bound-reading : (A F : S) (V a : Extension.Carrier)
          → Semantics._⊨_ (a ∷ []) (boundFormula A F V) ≡ Bound A F V a
        bound-reading A F V a = Codes.unary-reading boundSchema (embed A ∷ V ∷ embed F ∷ []) a

      module AtRankGraph (D : S) (trans : ⟨ Transitive D ⟩♯) (F : S)
        (complete : ⟨ Ranks.AtHull.CompleteGraph D trans F ⟩♯) where

        private module Rank = Ranks.AtHull D trans using ( entry-drop; ordinal-output )

        private
          typed : ⟨ Relation D (Operations.range F) F ⟩♯
          typed q hq = map¬¬ (λ { (x , rest) → x , map¬¬ (λ { (r , hx , pair) → r , hx ,
            Operations.entry-range F x r ∣ q , hq , pair ∣¬¬ , pair }) rest }) (fst (fst complete) q hq)

        module AtSupport (A : S) (includes : (s : S) → ⟨ s ∈ˢ A ⟩♯ → ⟨ s ∈ˢ D ⟩♯)
          (supported : ⟨ Support B A ⟩♯) (V : Extension.Carrier)
          (reading : Sequences.AtBase.AtSupport.GraphReading b hb A supported V) where

          private
            value-entry : (s : S) → ⟨ s ∈ˢ A ⟩♯ → (y : Extension.Carrier)
              → ⟨ Sequences.Value s y ⟩♯ → ⟨ Codes.Entry (embed s) y V ⟩♯
            value-entry s hs y valued = subst ⟨_⟩♯ (sym (reading (embed s) y)) ∣ s , hs , refl , valued ∣¬¬

            recover-value : (s : S) (y : Extension.Carrier)
              → ⟨ Codes.Entry (embed s) y V ⟩♯ → ⟨ Sequences.Value s y ⟩♯
            recover-value s y entry = rec¬¬ (Sequences.Value s y)
              (λ { (t , ht , same , valued) → subst (λ t → ⟨ Sequences.Value t y ⟩♯)
                (Ground.injective t s same) valued }) (subst ⟨_⟩♯ (reading (embed s) y) entry)

            step : (a : Extension.Carrier)
              → ((v c : Extension.Carrier) → ⟨ Codes.Entry v c a ⟩♯ → ⟨ Bound A F V v ⟩♯)
              → ⟨ Bound A F V a ⟩♯
            step a ih ha y β ay aβ ordinal = rec¬¬ (TargetSets._⊆ˢ_ y β)
              (λ { (s , hs , same) → rec¬¬ (TargetSets._⊆ˢ_ y β)
                (λ { (t , rest) → rec¬¬ (TargetSets._⊆ˢ_ y β)
                  (λ { (γ , rankT , input , output) → subst
                    (λ β → ⟨ TargetSets._⊆ˢ_ y β ⟩♯) output
                    (bound s hs y (recover-value s y (subst (λ a → ⟨ Codes.Entry a y V ⟩♯) (sym same) ay))
                      γ (subst (λ t → ⟨ Entry t γ F ⟩♯) (Ground.injective t s (input ∙ sym same)) rankT) ordinal
                      (λ v c entry → ih v c (subst (λ s → ⟨ Codes.Entry v c s ⟩♯) same entry))) }) rest })
                (subst ⟨_⟩♯ (Maps.entry-reading D (Operations.range F) F typed a β) aβ) })
              (subst ⟨_⟩♯ (Ground.membership-reading A a) ha)
              where
              bound : (s : S) (hs : ⟨ s ∈ˢ A ⟩♯) (y : Extension.Carrier)
                → ⟨ Sequences.Value s y ⟩♯ → (γ : S) → ⟨ Entry s γ F ⟩♯ → ⟨ TargetOrdinals.Ordinal y ⟩♯
                → ((v c : Extension.Carrier) → ⟨ Codes.Entry v c (embed s) ⟩♯ → ⟨ Bound A F V v ⟩♯)
                → ⟨ TargetSets._⊆ˢ_ y (embed γ) ⟩♯
              bound s hs y valued γ rankS ordinalY below δ member = rec¬¬ (Model._∈ˢ_ δ (embed γ))
                (λ { (d , code , same) → rec¬¬ (Model._∈ˢ_ δ (embed γ))
                  (λ { (v , rest) → rec¬¬ (Model._∈ˢ_ δ (embed γ))
                    (λ { (c , edge , accepted , equal) → descend v c
                      (subst (λ s → ⟨ Entry (fst v) c s ⟩♯) code edge) equal }) rest })
                  (subst ⟨_⟩♯ (Extension.value-entry-reading d δ)
                    (subst (λ y → ⟨ Model._∈ˢ_ δ y ⟩♯) (sym same) member)) }) valued
                where
                ordinalδ = Target.member-ordinal y δ ordinalY member

                descend : (v : Extension.ValidName) (c : S) → ⟨ Entry (fst v) c s ⟩♯
                  → Extension.value v ≡ δ → ⟨ Model._∈ˢ_ δ (embed γ) ⟩♯
                descend v c edge equal = rec¬¬ (Model._∈ˢ_ δ (embed γ)) from-rank
                  (snd complete (fst v) (includes (fst v) child))
                  where
                  child = fst (Names.support-entry B A s (fst v) c supported hs edge)
                  ordinalγ = Images.image-ordinal γ (Rank.ordinal-output F complete s γ rankS)

                  from-rank : Σ[ ε ∶ S ] ⟨ Entry (fst v) ε F ⟩♯ → ⟨ Model._∈ˢ_ δ (embed γ) ⟩♯
                  from-rank (ε , rankV) = rec¬¬ (Model._∈ˢ_ δ (embed γ))
                    (λ { (inl same) → subst (λ x → ⟨ Model._∈ˢ_ x (embed γ) ⟩♯) (sym same) rankBelow
                       ; (inr smaller) → TargetOrdinals.ordinal-transitive (embed γ) ordinalγ
                         (embed ε) rankBelow δ smaller })
                    (subset-cases δ (embed ε) ordinalδ
                      (Images.image-ordinal ε (Rank.ordinal-output F complete (fst v) ε rankV)) subset)
                    where
                    rankBelow = Maps.image-member ε γ
                      (Rank.entry-drop F complete (fst v) c s ε γ edge rankV rankS)

                    subset : ⟨ TargetSets._⊆ˢ_ δ (embed ε) ⟩♯
                    subset = below (embed (fst v)) (embed c) (Maps.image-entry (fst v) c s edge)
                      (subst ⟨_⟩♯ (sym (Ground.membership-reading A (embed (fst v))))
                        ∣ fst v , child , refl ∣¬¬) δ (embed ε)
                      (value-entry (fst v) child δ ∣ v , refl , equal ∣¬¬)
                      (Maps.image-entry (fst v) ε F rankV) ordinalδ

          all : (a : Extension.Carrier) → ⟨ Bound A F V a ⟩♯
          all a = subst ⟨_⟩♯ (bound-reading A F V a)
            (Entries.entry-induction (boundFormula A F V)
              (λ x ih → subst ⟨_⟩♯ (sym (bound-reading A F V x))
                (step x (λ v c entry → subst ⟨_⟩♯ (bound-reading A F V v) (ih v c entry)))) a)

          ordinal-bound : (s : S) → ⟨ s ∈ˢ A ⟩♯ → (γ : S) → ⟨ Entry s γ F ⟩♯
            → (y : Extension.Carrier) → ⟨ Sequences.Value s y ⟩♯ → ⟨ TargetOrdinals.Ordinal y ⟩♯
            → ⟨ TargetSets._⊆ˢ_ y (embed γ) ⟩♯
          ordinal-bound s hs γ rankS y valued ordinal = all (embed s)
            (subst ⟨_⟩♯ (sym (Ground.membership-reading A (embed s))) ∣ s , hs , refl ∣¬¬)
            y (embed γ) (value-entry s hs y valued) (Maps.image-entry s γ F rankS) ordinal

      no-new-ordinals : (y : Extension.Carrier) → ⟨ TargetOrdinals.Ordinal y ⟩♯
        → ⟨ ∃̄[ α ∶ S ] SourceOrdinals.Ordinal α ∧̃ Model._≈ˢ_ (embed α) y ⟩♯
      no-new-ordinals y ordinal = rec¬¬ Result
        (λ { (t , same) → rec¬¬ Result
          (λ { (A , ht , supported) → rec¬¬ Result
            (λ { (D , hA , trans) → with-hull t same A ht supported D hA trans }) (Induction.hasHulls A) })
          (snd t) }) (Extension.representative y)
        where
        Result : Ω♯ (ℓ-suc ℓ)
        Result = ∃̄[ α ∶ S ] SourceOrdinals.Ordinal α ∧̃ Model._≈ˢ_ (embed α) y

        with-hull : (t : Extension.ValidName) → Extension.value t ≡ y
          → (A : S) → ⟨ fst t ∈ˢ A ⟩♯ → ⟨ Support B A ⟩♯
          → (D : S) → ⟨ A ∈ˢ D ⟩♯ → ⟨ Transitive D ⟩♯ → ⟨ Result ⟩♯
        with-hull t same A ht supported D hA trans = rec¬¬ Result
          (λ { (F , complete) → rec¬¬ Result
            (λ { (V , reading) → finish F complete V reading }) (Sequences.AtBase.AtSupport.exists b hb A supported) })
          (Ranks.AtHull.exists D trans)
          where
          includes : (s : S) → ⟨ s ∈ˢ A ⟩♯ → ⟨ s ∈ˢ D ⟩♯
          includes s hs = trans A hA s hs

          finish : (F : S) → ⟨ Ranks.AtHull.CompleteGraph D trans F ⟩♯ → (V : Extension.Carrier)
            → Sequences.AtBase.AtSupport.GraphReading b hb A supported V → ⟨ Result ⟩♯
          finish F complete V reading = rec¬¬ Result with-rank
            (snd complete (fst t) (includes (fst t) ht))
            where
            with-rank : Σ[ γ ∶ S ] ⟨ Entry (fst t) γ F ⟩♯ → ⟨ Result ⟩♯
            with-rank (γ , rankT) = rec¬¬ Result
              (λ { (inl equal) → ∣ γ , groundOrdinal , sym equal ∣¬¬
                 ; (inr member) → map¬¬ (λ { (α , hα , same) → α ,
                   Ordinals.member-ordinal γ α groundOrdinal hα , same })
                   (subst ⟨_⟩♯ (Ground.membership-reading γ y) member) })
              (subset-cases y (embed γ) ordinal (Images.image-ordinal γ groundOrdinal) bound)
              where
              groundOrdinal : ⟨ SourceOrdinals.Ordinal γ ⟩♯
              groundOrdinal = Ranks.AtHull.ordinal-output D trans F complete (fst t) γ rankT

              bound : ⟨ TargetSets._⊆ˢ_ y (embed γ) ⟩♯
              bound = AtRankGraph.AtSupport.ordinal-bound D trans F complete A includes supported V reading
                (fst t) ht γ rankT y ∣ t , refl , same ∣¬¬ ordinal
