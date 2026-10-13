{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.InternalBooleanUltrafilter {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; kPairAt; instantiate )
open import Forcing.WellOrder 𝒮 using ( WellOrder; subsetAt )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; ⊆ˢ-trans )
open import Forcing.WellOrderRecursion 𝒮 using ( predecessorFormula; predecessor-reading )
open import Forcing.RecursionSyntax 𝒮 using ( Coverage; module WithRelation )
import Forcing.OrdinaryOperations
import Forcing.GraphOperations
import Forcing.InternalBooleanDecision
import Forcing.InternalBooleanRecursion
import Forcing.WellOrderRecursion
import Forcing.WellOrderInduction
import Forcing.OrdinaryWellOrder
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasSeparation; hasUnion )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; range-reading; range )
  private module Induction = Forcing.WellOrderInduction.FromZFC 𝒮 model describes using ( formula-induction )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) where

    module Decisions = Forcing.InternalBooleanDecision.FromZFC.AtAlgebra 𝒮 model describes B L Cm using ( ComplementOf; Decides; IsUltrafilter; Next; coded-complement-unique; complementAt; module Extension )
    open Decisions.Extension.Filters using ( IsFilter; Proper )
    open Decisions using ( IsUltrafilter )

    module OnSeed (seed : S) (seed-filter : ⟨ IsFilter seed ⟩♯) (seed-proper : ⟨ Proper seed ⟩♯) where

      ExtensionExists : Ω♯ (ℓ-suc ℓ)
      ExtensionExists = ∃̄[ U ∶ S ] IsUltrafilter U ∧̃ (seed ⊆ˢ U)

      module OnOrder (W : S) (order : ⟨ WellOrder B W ⟩♯) where

        private ρ = predecessorFormula B W
        open WithRelation ρ using ( Before; beforeAt; Graph )
        module Rec = Forcing.InternalBooleanRecursion.FromZFC.WithPredecessors 𝒮 model describes ρ B L Cm seed using ( Joined; joined-equality; operator; step-reading; stepFormula; module Chains; module Decisions; module Ranges )
        module Computed = Forcing.WellOrderRecursion.FromZFC.On 𝒮 model describes B W order Rec.stepFormula Rec.operator using ( complete; graph-domain; unique )

        module OnGraph (F : S) (graph : ⟨ Graph B Rec.stepFormula F ⟩♯) where

          Nested : S → S → Ω♯ (ℓ-suc ℓ)
          Nested x t = ∀̃[ y ∶ S ] Before y x ⇒̃
            (∀̃[ s ∶ S ] Entry y s F ⇒̃ (s ⊆ˢ t))

          PointDecision : S → S → Ω♯ (ℓ-suc ℓ)
          PointDecision x t = ∀̃[ c ∶ S ] Decisions.ComplementOf x c ⇒̃ ((x ∈ˢ t) ∨̄ (c ∈ˢ t))

          Stage : S → S → Ω♯ (ℓ-suc ℓ)
          Stage x t = IsFilter t ∧̃ (Proper t ∧̃ ((seed ⊆ˢ t) ∧̃ (Nested x t ∧̃ PointDecision x t)))

          private
            entryInAt : ∀ {n} → Fin n → Fin n → Formula S n
            entryInAt x t = ∃̇∈ (con F) (kPairAt zero (suc x) (suc t))

            filterAt : ∀ {n} → Fin n → Formula S n
            filterAt t = instantiate (λ { zero → var t }) Decisions.Extension.Filters.filterFormula

            nestedAt : ∀ {n} → Fin n → Fin n → Formula S n
            nestedAt x t = ∀̇ (beforeAt zero (suc x) ⇒̇
              (∀̇ (entryInAt (suc zero) zero ⇒̇ subsetAt zero (suc (suc t)))))

            pointAt : ∀ {n} → Fin n → Fin n → Formula S n
            pointAt x t = ∀̇ (Decisions.complementAt (suc x) zero ⇒̇
              ((var (suc x) ∈̇ var (suc t)) ∨̇ (var zero ∈̇ var (suc t))))

            stageAt : ∀ {n} → Fin n → Fin n → Formula S n
            stageAt x t = filterAt t ∧̇ ((¬̇ (con (fst (Lattice.⊥ᴮ L)) ∈̇ var t)) ∧̇
              ((∀̇∈ (con seed) (var zero ∈̇ var (suc t))) ∧̇ (nestedAt x t ∧̇ pointAt x t)))

            propertyFormula : Formula S 1
            propertyFormula = ∀̇ (entryInAt (suc zero) zero ⇒̇ stageAt (suc zero) zero)

            property-reading : (x : S)
              → ((x ∷ []) ⊨ propertyFormula) ≡ (∀̃[ t ∶ S ] Entry x t F ⇒̃ Stage x t)
            property-reading x = Ω♯≡ (λ h → h) (λ h → h)

          compare-values : (y z s t : S) → ⟨ y ∈ˢ B ⟩♯ → ⟨ z ∈ˢ B ⟩♯
            → ⟨ Entry y s F ⟩♯ → ⟨ Entry z t F ⟩♯ → ⟨ Stage y s ⟩♯ → ⟨ Stage z t ⟩♯
            → ⟨ (s ⊆ˢ t) ∨̄ (t ⊆ˢ s) ⟩♯
          compare-values y z s t hy hz ys zt goodS goodT = rec¬¬ ((s ⊆ˢ t) ∨̄ (t ⊆ˢ s))
            (λ { (inl same) → ∣ inl (λ p hp → subst (λ A → ⟨ p ∈ˢ A ⟩♯)
                  (Computed.unique y s t ∣ F , graph , ys ∣¬¬
                    ∣ F , graph , subst (λ a → ⟨ Entry a t F ⟩♯) (sym (equality-reflects y z same)) zt ∣¬¬) hp) ∣¬¬
               ; (inr orders) → map¬¬
                   (λ { (inl yz) → inl (fst (snd (snd (snd goodT))) y
                       (subst ⟨_⟩♯ (sym (predecessor-reading B W y z)) (hy , yz)) s ys)
                      ; (inr zy) → inr (fst (snd (snd (snd goodS))) z
                          (subst ⟨_⟩♯ (sym (predecessor-reading B W z y)) (hz , zy)) t zt) }) orders })
            (fst (snd (snd order)) y hy z hz)

          private
            stage-step : (x : S) → ⟨ x ∈ˢ B ⟩♯
              → ((y : S) → ⟨ y ∈ˢ B ⟩♯ → ⟨ Entry y x W ⟩♯ → ⟨ (y ∷ []) ⊨ propertyFormula ⟩♯)
              → ⟨ (x ∷ []) ⊨ propertyFormula ⟩♯
            stage-step x hx ih = subst ⟨_⟩♯ (sym (property-reading x)) next
              where
              prior : (y : S) → ⟨ Before y x ⟩♯ → (s : S) → ⟨ Entry y s F ⟩♯ → ⟨ Stage y s ⟩♯
              prior y before s root = subst ⟨_⟩♯ (property-reading y)
                (ih y (fst reading) (snd reading)) s root
                where
                reading = subst ⟨_⟩♯ (predecessor-reading B W y x) before

              next : (t : S) → ⟨ Entry x t F ⟩♯ → ⟨ Stage x t ⟩♯
              next t root = rec¬¬ (Stage x t)
                (λ { (C , range , rest) → rec¬¬ (Stage x t)
                  (λ { (H , joined , decision) → finish C range H joined decision }) rest })
                (subst ⟨_⟩♯ (Rec.step-reading F x t) (snd (snd graph x t root)))
                where
                finish : (C : S) → ⟨ Rec.Ranges.RangeStep F x C ⟩♯
                  → (H : S) → ⟨ Rec.Joined C H ⟩♯ → ⟨ Decisions.Next H x t ⟩♯ → ⟨ Stage x t ⟩♯
                finish C range H joined decision =
                  fst good , fst (snd good) , seed-in , nested , decided
                  where
                  members : (G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ IsFilter G ⟩♯
                  members G hG = rec¬¬ (IsFilter G)
                    (λ { (y , before , root) → fst (prior y before G root) }) (fst (range G) hG)

                  proper : (G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ Proper G ⟩♯
                  proper G hG = rec¬¬ (Proper G)
                    (λ { (y , before , root) → fst (snd (prior y before G root)) }) (fst (range G) hG)

                  contains : (G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ seed ⊆ˢ G ⟩♯
                  contains G hG = rec¬¬ (seed ⊆ˢ G)
                    (λ { (y , before , root) → fst (snd (snd (prior y before G root))) }) (fst (range G) hG)

                  chain : ⟨ Rec.Chains.Chain C ⟩♯
                  chain G hG H hH = rec¬¬ ((G ⊆ˢ H) ∨̄ (H ⊆ˢ G))
                    (λ { (y , beforeY , rootY) → rec¬¬ ((G ⊆ˢ H) ∨̄ (H ⊆ˢ G))
                      (λ { (z , beforeZ , rootZ) → compare-values y z G H
                        (fst (subst ⟨_⟩♯ (predecessor-reading B W y x) beforeY))
                        (fst (subst ⟨_⟩♯ (predecessor-reading B W z x) beforeZ))
                        rootY rootZ (prior y beforeY G rootY) (prior z beforeZ H rootZ) })
                      (fst (range H) hH) }) (fst (range G) hG)

                  module Prefix = Rec.Chains.OnChain seed C seed-filter seed-proper chain members proper contains using ( contains-member; contains-seed; join-filter; join-proper )

                  sameH : H ≡ Rec.Chains.join seed C
                  sameH = Rec.joined-equality C H joined

                  good : ⟨ Rec.Decisions.StepGood H (x , hx) t ⟩♯
                  good = Rec.Decisions.next-good H
                    (subst (λ A → ⟨ IsFilter A ⟩♯) (sym sameH) Prefix.join-filter)
                    (subst (λ A → ⟨ Proper A ⟩♯) (sym sameH) Prefix.join-proper)
                    (x , hx) t decision

                  seed-in : ⟨ seed ⊆ˢ t ⟩♯
                  seed-in = ⊆ˢ-trans
                    (subst (λ A → ⟨ seed ⊆ˢ A ⟩♯) (sym sameH) Prefix.contains-seed)
                    (fst (snd (snd good)))

                  nested : ⟨ Nested x t ⟩♯
                  nested y before s root = ⊆ˢ-trans
                    (subst (λ A → ⟨ s ⊆ˢ A ⟩♯) (sym sameH)
                      (Prefix.contains-member s (snd (range s) ∣ y , before , root ∣¬¬)))
                    (fst (snd (snd good)))

                  decided : ⟨ PointDecision x t ⟩♯
                  decided c complement = subst (λ a → ⟨ (x ∈ˢ t) ∨̄ (a ∈ˢ t) ⟩♯)
                    (sym (Decisions.coded-complement-unique (x , hx) c complement))
                    (snd (snd (snd good)))

          stages : (x : S) → ⟨ x ∈ˢ B ⟩♯ → (t : S) → ⟨ Entry x t F ⟩♯ → ⟨ Stage x t ⟩♯
          stages x hx = subst ⟨_⟩♯ (property-reading x)
            (Induction.formula-induction B W order propertyFormula stage-step x hx)

          module OnCoverage (coverage : ⟨ Coverage F B ⟩♯) where

            C : S
            C = Graphs.range F

            private
              members : (G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ IsFilter G ⟩♯
              members G hG = rec¬¬ (IsFilter G)
                (λ { (x , root) → fst (stages x (Computed.graph-domain F x G graph root) G root) })
                (subst ⟨_⟩♯ (Graphs.range-reading F G) hG)

              proper : (G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ Proper G ⟩♯
              proper G hG = rec¬¬ (Proper G)
                (λ { (x , root) → fst (snd (stages x (Computed.graph-domain F x G graph root) G root)) })
                (subst ⟨_⟩♯ (Graphs.range-reading F G) hG)

              contains : (G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ seed ⊆ˢ G ⟩♯
              contains G hG = rec¬¬ (seed ⊆ˢ G)
                (λ { (x , root) → fst (snd (snd (stages x (Computed.graph-domain F x G graph root) G root))) })
                (subst ⟨_⟩♯ (Graphs.range-reading F G) hG)

              chain : ⟨ Rec.Chains.Chain C ⟩♯
              chain G hG H hH = rec¬¬ ((G ⊆ˢ H) ∨̄ (H ⊆ˢ G))
                (λ { (x , rootX) → rec¬¬ ((G ⊆ˢ H) ∨̄ (H ⊆ˢ G))
                  (λ { (y , rootY) → compare-values x y G H
                    (Computed.graph-domain F x G graph rootX) (Computed.graph-domain F y H graph rootY)
                    rootX rootY (stages x (Computed.graph-domain F x G graph rootX) G rootX)
                    (stages y (Computed.graph-domain F y H graph rootY) H rootY) })
                  (subst ⟨_⟩♯ (Graphs.range-reading F H) hH) })
                (subst ⟨_⟩♯ (Graphs.range-reading F G) hG)

            module AllStages = Rec.Chains.OnChain seed C seed-filter seed-proper chain members proper contains using ( contains-member; contains-seed; join-filter; join-proper )

            U : S
            U = Rec.Chains.join seed C

            ultrafilter : ⟨ IsUltrafilter U ⟩♯
            ultrafilter = AllStages.join-filter , AllStages.join-proper , decides
              where
              decides : ⟨ Decisions.Decides U ⟩♯
              decides b hb c complement = rec¬¬ ((b ∈ˢ U) ∨̄ (c ∈ˢ U))
                (λ { (t , root) → map¬¬
                  (λ { (inl member) → inl (AllStages.contains-member t (Graphs.entry-range F b t root) b member)
                     ; (inr member) → inr (AllStages.contains-member t (Graphs.entry-range F b t root) c member) })
                  (snd (snd (snd (snd (stages b hb t root)))) c complement) })
                (coverage b hb)

            extends : ⟨ seed ⊆ˢ U ⟩♯
            extends = AllStages.contains-seed

        exists : ⟨ ExtensionExists ⟩♯
        exists = rec¬¬ ExtensionExists
          (λ { (F , graph , coverage) → ∣ OnGraph.OnCoverage.U F graph coverage ,
            OnGraph.OnCoverage.ultrafilter F graph coverage , OnGraph.OnCoverage.extends F graph coverage ∣¬¬ })
          Computed.complete

      abstract
        extend : ⟨ ExtensionExists ⟩♯
        extend = rec¬¬ ExtensionExists
          (λ { (W , order) → OnOrder.exists W order })
          (Forcing.OrdinaryWellOrder.FromZFC.hasWellOrder 𝒮 model describes B)
