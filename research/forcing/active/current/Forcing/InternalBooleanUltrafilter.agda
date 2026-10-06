{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.InternalBooleanUltrafilter {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; kPairAt; instantiate; instantiate-reading )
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

open hPropView 𝒮
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasPair; hasSeparation; hasUnion )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; range-reading; range )
  private module Induction = Forcing.WellOrderInduction.FromZFC 𝒮 model lem using ( formula-induction )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) where

    module Decisions = Forcing.InternalBooleanDecision.FromZFC.AtAlgebra 𝒮 model B L Cm using ( ComplementOf; Decides; IsUltrafilter; Next; coded-complement-unique; complementAt; module Extension )
    open Decisions.Extension.Filters using ( IsFilter; Proper )
    open Decisions using ( IsUltrafilter )

    module OnSeed (seed : S) (seed-filter : ⟨ IsFilter seed ⟩) (seed-proper : ⟨ Proper seed ⟩) where

      ExtensionExists : hProp ℓ
      ExtensionExists = ∃[ U ∶ S ] IsUltrafilter U ⊓ (seed ⊆ˢ U)

      module OnOrder (W : S) (order : ⟨ WellOrder B W ⟩) where

        private ρ = predecessorFormula B W
        open WithRelation ρ using ( Before; beforeAt; before-reading; Graph )
        module Rec = Forcing.InternalBooleanRecursion.FromZFC.WithPredecessors 𝒮 model lem ρ B L Cm seed using ( Joined; joined-equality; operator; step-reading; stepFormula; module Chains; module NextValues; module Ranges )
        module Computed = Forcing.WellOrderRecursion.FromZFC.On 𝒮 model lem B W order Rec.stepFormula Rec.operator using ( complete; graph-domain; unique )

        module OnGraph (F : S) (graph : ⟨ Graph B Rec.stepFormula F ⟩) where

          Nested : S → S → hProp ℓ
          Nested x t = ∀[ y ∶ S ] Before y x ⇒
            (∀[ s ∶ S ] Entry y s F ⇒ (s ⊆ˢ t))

          PointDecision : S → S → hProp ℓ
          PointDecision x t = ∀[ c ∶ S ] Decisions.ComplementOf x c ⇒ ((x ∈ˢ t) ⊔ (c ∈ˢ t))

          Stage : S → S → hProp ℓ
          Stage x t = IsFilter t ⊓ (Proper t ⊓ ((seed ⊆ˢ t) ⊓ (Nested x t ⊓ PointDecision x t)))

          private
            entryInAt : ∀ {n} → Fin n → Fin n → Formula S n
            entryInAt x t = ∃̇∈ (con F) (kPairAt zero (suc x) (suc t))

            filterAt : ∀ {n} → Fin n → Formula S n
            filterAt t = instantiate (λ { zero → var t }) Decisions.Extension.Filters.filterFormula

            filterAt-reading : ∀ {n} (t : Fin n) (γ : Vec S n)
              → (γ ⊨ filterAt t) ≡ IsFilter (lookup t γ)
            filterAt-reading t γ = instantiate-reading (λ { zero → var t })
              Decisions.Extension.Filters.filterFormula γ (lookup t γ ∷ []) (λ { zero → refl })

            nestedAt : ∀ {n} → Fin n → Fin n → Formula S n
            nestedAt x t = ∀̇ (beforeAt zero (suc x) ⇒̇
              (∀̇ (entryInAt (suc zero) zero ⇒̇ subsetAt zero (suc (suc t)))))

            nested-reading : ∀ {n} (x t : Fin n) (γ : Vec S n)
              → (γ ⊨ nestedAt x t) ≡ Nested (lookup x γ) (lookup t γ)
            nested-reading x t γ = cong (λ P → ∀[ y ∶ S ] P y)
              (funExt (λ y → cong (_⇒ (∀[ s ∶ S ] Entry y s F ⇒ (s ⊆ˢ lookup t γ)))
                (before-reading zero (suc x) (y ∷ γ))))

            pointAt : ∀ {n} → Fin n → Fin n → Formula S n
            pointAt x t = ∀̇ (Decisions.complementAt (suc x) zero ⇒̇
              ((var (suc x) ∈̇ var (suc t)) ∨̇ (var zero ∈̇ var (suc t))))

            stageAt : ∀ {n} → Fin n → Fin n → Formula S n
            stageAt x t = filterAt t ∧̇ ((¬̇ (con (fst (Lattice.⊥ᴮ L)) ∈̇ var t)) ∧̇
              ((∀̇∈ (con seed) (var zero ∈̇ var (suc t))) ∧̇ (nestedAt x t ∧̇ pointAt x t)))

            stage-reading : ∀ {n} (x t : Fin n) (γ : Vec S n)
              → (γ ⊨ stageAt x t) ≡ Stage (lookup x γ) (lookup t γ)
            stage-reading x t γ = cong₂ _⊓_ (filterAt-reading t γ)
              (cong (Proper (lookup t γ) ⊓_) (cong ((seed ⊆ˢ lookup t γ) ⊓_)
                (cong (_⊓ PointDecision (lookup x γ) (lookup t γ)) (nested-reading x t γ))))

            propertyFormula : Formula S 1
            propertyFormula = ∀̇ (entryInAt (suc zero) zero ⇒̇ stageAt (suc zero) zero)

            property-reading : (x : S)
              → ((x ∷ []) ⊨ propertyFormula) ≡ (∀[ t ∶ S ] Entry x t F ⇒ Stage x t)
            property-reading x = cong (λ P → ∀[ t ∶ S ] P t)
              (funExt (λ t → cong (Entry x t F ⇒_) (stage-reading (suc zero) zero (t ∷ x ∷ []))))

          compare-values : (y z s t : S) → ⟨ y ∈ˢ B ⟩ → ⟨ z ∈ˢ B ⟩
            → ⟨ Entry y s F ⟩ → ⟨ Entry z t F ⟩ → ⟨ Stage y s ⟩ → ⟨ Stage z t ⟩
            → ⟨ (s ⊆ˢ t) ⊔ (t ⊆ˢ s) ⟩
          compare-values y z s t hy hz ys zt goodS goodT = rec₁ ⟨ (s ⊆ˢ t) ⊔ (t ⊆ˢ s) ⟩isProp
            (λ { (inl same) → ∣ inl (λ p hp → subst (λ A → ⟨ p ∈ˢ A ⟩)
                  (Computed.unique y s t ∣ F , graph , ys ∣₁
                    ∣ F , graph , subst (λ a → ⟨ Entry a t F ⟩) (sym (equality-reflects y z same)) zt ∣₁) hp) ∣₁
               ; (inr orders) → map₁
                   (λ { (inl yz) → inl (fst (snd (snd (snd goodT))) y
                       (subst ⟨_⟩ (sym (predecessor-reading B W y z)) (hy , yz)) s ys)
                      ; (inr zy) → inr (fst (snd (snd (snd goodS))) z
                          (subst ⟨_⟩ (sym (predecessor-reading B W z y)) (hz , zy)) t zt) }) orders })
            (fst (snd (snd order)) y hy z hz)

          private
            stage-step : (x : S) → ⟨ x ∈ˢ B ⟩
              → ((y : S) → ⟨ y ∈ˢ B ⟩ → ⟨ Entry y x W ⟩ → ⟨ (y ∷ []) ⊨ propertyFormula ⟩)
              → ⟨ (x ∷ []) ⊨ propertyFormula ⟩
            stage-step x hx ih = subst ⟨_⟩ (sym (property-reading x)) next
              where
              prior : (y : S) → ⟨ Before y x ⟩ → (s : S) → ⟨ Entry y s F ⟩ → ⟨ Stage y s ⟩
              prior y before s root = subst ⟨_⟩ (property-reading y)
                (ih y (fst reading) (snd reading)) s root
                where
                reading = subst ⟨_⟩ (predecessor-reading B W y x) before

              next : (t : S) → ⟨ Entry x t F ⟩ → ⟨ Stage x t ⟩
              next t root = rec₁ ⟨ Stage x t ⟩isProp
                (λ { (C , range , rest) → rec₁ ⟨ Stage x t ⟩isProp
                  (λ { (H , joined , decision) → finish C range H joined decision }) rest })
                (subst ⟨_⟩ (Rec.step-reading F x t) (snd (snd graph x t root)))
                where
                finish : (C : S) → ⟨ Rec.Ranges.RangeStep F x C ⟩
                  → (H : S) → ⟨ Rec.Joined C H ⟩ → ⟨ Decisions.Next H x t ⟩ → ⟨ Stage x t ⟩
                finish C range H joined decision =
                  fst good , fst (snd good) , seed-in , nested , decided
                  where
                  members : (G : S) → ⟨ G ∈ˢ C ⟩ → ⟨ IsFilter G ⟩
                  members G hG = rec₁ ⟨ IsFilter G ⟩isProp
                    (λ { (y , before , root) → fst (prior y before G root) }) (fst (range G) hG)

                  proper : (G : S) → ⟨ G ∈ˢ C ⟩ → ⟨ Proper G ⟩
                  proper G hG = rec₁ ⟨ Proper G ⟩isProp
                    (λ { (y , before , root) → fst (snd (prior y before G root)) }) (fst (range G) hG)

                  contains : (G : S) → ⟨ G ∈ˢ C ⟩ → ⟨ seed ⊆ˢ G ⟩
                  contains G hG = rec₁ ⟨ seed ⊆ˢ G ⟩isProp
                    (λ { (y , before , root) → fst (snd (snd (prior y before G root))) }) (fst (range G) hG)

                  chain : ⟨ Rec.Chains.Chain C ⟩
                  chain G hG H hH = rec₁ ⟨ (G ⊆ˢ H) ⊔ (H ⊆ˢ G) ⟩isProp
                    (λ { (y , beforeY , rootY) → rec₁ ⟨ (G ⊆ˢ H) ⊔ (H ⊆ˢ G) ⟩isProp
                      (λ { (z , beforeZ , rootZ) → compare-values y z G H
                        (fst (subst ⟨_⟩ (predecessor-reading B W y x) beforeY))
                        (fst (subst ⟨_⟩ (predecessor-reading B W z x) beforeZ))
                        rootY rootZ (prior y beforeY G rootY) (prior z beforeZ H rootZ) })
                      (fst (range H) hH) }) (fst (range G) hG)

                  module Prefix = Rec.Chains.OnChain seed C seed-filter seed-proper chain members proper contains using ( contains-member; contains-seed; join-filter; join-proper )

                  sameH : H ≡ Rec.Chains.join seed C
                  sameH = Rec.joined-equality C H joined

                  good : ⟨ Rec.NextValues.StepGood H (x , hx) t ⟩
                  good = Rec.NextValues.next-good H
                    (subst (λ A → ⟨ IsFilter A ⟩) (sym sameH) Prefix.join-filter)
                    (subst (λ A → ⟨ Proper A ⟩) (sym sameH) Prefix.join-proper)
                    (x , hx) t decision

                  seed-in : ⟨ seed ⊆ˢ t ⟩
                  seed-in = ⊆ˢ-trans
                    (subst (λ A → ⟨ seed ⊆ˢ A ⟩) (sym sameH) Prefix.contains-seed)
                    (fst (snd (snd good)))

                  nested : ⟨ Nested x t ⟩
                  nested y before s root = ⊆ˢ-trans
                    (subst (λ A → ⟨ s ⊆ˢ A ⟩) (sym sameH)
                      (Prefix.contains-member s (snd (range s) ∣ y , before , root ∣₁)))
                    (fst (snd (snd good)))

                  decided : ⟨ PointDecision x t ⟩
                  decided c complement = subst (λ a → ⟨ (x ∈ˢ t) ⊔ (a ∈ˢ t) ⟩)
                    (sym (Decisions.coded-complement-unique (x , hx) c complement))
                    (snd (snd (snd good)))

          stages : (x : S) → ⟨ x ∈ˢ B ⟩ → (t : S) → ⟨ Entry x t F ⟩ → ⟨ Stage x t ⟩
          stages x hx = subst ⟨_⟩ (property-reading x)
            (Induction.formula-induction B W order propertyFormula stage-step x hx)

          module OnCoverage (coverage : ⟨ Coverage F B ⟩) where

            C : S
            C = Graphs.range F

            private
              members : (G : S) → ⟨ G ∈ˢ C ⟩ → ⟨ IsFilter G ⟩
              members G hG = rec₁ ⟨ IsFilter G ⟩isProp
                (λ { (x , root) → fst (stages x (Computed.graph-domain F x G graph root) G root) })
                (subst ⟨_⟩ (Graphs.range-reading F G) hG)

              proper : (G : S) → ⟨ G ∈ˢ C ⟩ → ⟨ Proper G ⟩
              proper G hG = rec₁ ⟨ Proper G ⟩isProp
                (λ { (x , root) → fst (snd (stages x (Computed.graph-domain F x G graph root) G root)) })
                (subst ⟨_⟩ (Graphs.range-reading F G) hG)

              contains : (G : S) → ⟨ G ∈ˢ C ⟩ → ⟨ seed ⊆ˢ G ⟩
              contains G hG = rec₁ ⟨ seed ⊆ˢ G ⟩isProp
                (λ { (x , root) → fst (snd (snd (stages x (Computed.graph-domain F x G graph root) G root))) })
                (subst ⟨_⟩ (Graphs.range-reading F G) hG)

              chain : ⟨ Rec.Chains.Chain C ⟩
              chain G hG H hH = rec₁ ⟨ (G ⊆ˢ H) ⊔ (H ⊆ˢ G) ⟩isProp
                (λ { (x , rootX) → rec₁ ⟨ (G ⊆ˢ H) ⊔ (H ⊆ˢ G) ⟩isProp
                  (λ { (y , rootY) → compare-values x y G H
                    (Computed.graph-domain F x G graph rootX) (Computed.graph-domain F y H graph rootY)
                    rootX rootY (stages x (Computed.graph-domain F x G graph rootX) G rootX)
                    (stages y (Computed.graph-domain F y H graph rootY) H rootY) })
                  (subst ⟨_⟩ (Graphs.range-reading F H) hH) })
                (subst ⟨_⟩ (Graphs.range-reading F G) hG)

            module AllStages = Rec.Chains.OnChain seed C seed-filter seed-proper chain members proper contains using ( contains-member; contains-seed; join-filter; join-proper )

            U : S
            U = Rec.Chains.join seed C

            ultrafilter : ⟨ IsUltrafilter U ⟩
            ultrafilter = AllStages.join-filter , AllStages.join-proper , decides
              where
              decides : ⟨ Decisions.Decides U ⟩
              decides b hb c complement = rec₁ ⟨ (b ∈ˢ U) ⊔ (c ∈ˢ U) ⟩isProp
                (λ { (t , root) → map₁
                  (λ { (inl member) → inl (AllStages.contains-member t (Graphs.entry-range F b t root) b member)
                     ; (inr member) → inr (AllStages.contains-member t (Graphs.entry-range F b t root) c member) })
                  (snd (snd (snd (snd (stages b hb t root)))) c complement) })
                (coverage b hb)

            extends : ⟨ seed ⊆ˢ U ⟩
            extends = AllStages.contains-seed

        exists : ⟨ ExtensionExists ⟩
        exists = rec₁ ⟨ ExtensionExists ⟩isProp
          (λ { (F , graph , coverage) → ∣ OnGraph.OnCoverage.U F graph coverage ,
            OnGraph.OnCoverage.ultrafilter F graph coverage , OnGraph.OnCoverage.extends F graph coverage ∣₁ })
          Computed.complete

      abstract
        extend : ⟨ ExtensionExists ⟩
        extend = rec₁ ⟨ ExtensionExists ⟩isProp
          (λ { (W , order) → OnOrder.exists W order })
          (Forcing.OrdinaryWellOrder.FromZFC.hasWellOrder 𝒮 model lem B)
