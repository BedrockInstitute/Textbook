{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.GroundCoding {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt; unary; unary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.Transitivity 𝒮 using ( Transitive )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.OrderTypeSyntax 𝒮 using ( Collapse; OrderType; Range )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.OrdinalRanks 𝒮 using ( rankStep )
open import Geology.Codes 𝒮 using ( Mark; DecodeStep; DecodingGraph; CanonicalOn; Codes )
open import Geology.PairProperties 𝒮 using ( Bounded )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryCardinals
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryWellOrder
import Forcing.OrdinalRanks
import Forcing.BoundedRecursion
import Forcing.BoundedInduction
import Forcing.SetFunctions
import Forcing.ProductBounds
import Forcing.PairProperties
import Forcing.WellOrderCollapse
import Forcing.OrderTypeFunctions
import Geology.Codes
import Geology.CodeUniqueness
import Geology.Lexicographic
import Forcing.GroundHierarchy
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  one : ∀ {n} → Fin (2 + n)
  one = suc zero
  two : ∀ {n} → Fin (3 + n)
  two = suc one
  three : ∀ {n} → Fin (4 + n)
  three = suc two
  four : ∀ {n} → Fin (5 + n)
  four = suc three
  five : ∀ {n} → Fin (6 + n)
  five = suc four
  six : ∀ {n} → Fin (7 + n)
  six = suc five
  seven : ∀ {n} → Fin (8 + n)
  seven = suc six

Source : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Source t e c n = ∃̄[ u ∶ S ] (u ∈ˢ t) ∧̃ (∃̄[ w ∶ S ] (w ∈ˢ u) ∧̃ (∃̄[ a ∶ S ] ∃̄[ b ∶ S ] ∃̄[ q ∶ S ]
  Entry w a e ∧̃ (Entry u b e ∧̃ (KPair q a b ∧̃ Entry q n c))))

private
  sourceSchema : Formula S 4
  sourceSchema = ∃̇∈ (var one) (∃̇∈ (var zero) (∃̇ (∃̇ (∃̇
    (entryAt three two seven ∧̇ (entryAt four one seven ∧̇ (kPairAt zero two one ∧̇ entryAt zero five (suc seven))))))))

  pointSchema : Formula S 3
  pointSchema = ∀̇ (entryAt one zero two ⇒̇ entryAt zero one three)

CodingClosed : S → S → Ω♯ (ℓ-suc ℓ)
CodingClosed θ F = ∀̃[ β ∶ S ] (β ∈ˢ θ) ⇒̃ (∀̃[ s ∶ S ] Entry β s F
  ⇒̃ (∀̃[ α ∶ S ] Ordinal α ⇒̃ (CardinalLE α s ⇒̃ (α ∈ˢ θ))))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPair; hasSeparation )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( member-ordinal )
  private module Cards = Forcing.OrdinaryCardinals.FromZFC 𝒮 model describes using ( compose-le )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( successor )
  private module Orders = Forcing.OrdinaryWellOrder.FromZFC 𝒮 model describes using ( hasWellOrder )
  private module Ranks = Forcing.OrdinalRanks.FromZFC 𝒮 model describes using ( module AtHull )
  private module Induction = Forcing.BoundedInduction.FromZFC 𝒮 model describes using ( formula-induction )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( inclusion )
  private module Products = Forcing.ProductBounds.FromZFC 𝒮 model describes using ( cartesian; cartesian-reading )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 equality-reflects equality-realizes using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair )
  private module Collapses = Forcing.WellOrderCollapse.FromZFC 𝒮 model describes using ( module On )
  private module Types = Forcing.OrderTypeFunctions.FromZFC 𝒮 model describes using ( inverse-injection )
  private module Witnesses = Geology.CodeUniqueness.FromZFC 𝒮 model describes using ( canonical; canonical-on; canonical-order )
  private module Decoding = Geology.Codes.FromZFC 𝒮 model describes using ( module OnOrdinal )
  private module Lex = Geology.Lexicographic.FromZFC 𝒮 model describes using ( module OnOrder )
  private module Hierarchy = Forcing.GroundHierarchy.FromZFC 𝒮 model describes using ( module OnOrdinal )

  private
    absurd : {A : Type ℓ} → ⟨ ⊥̃ {ℓ} ⟩♯ → A
    absurd = ⊥*-rec

  module OnHierarchy (θ : S) (ordinal : ⟨ Ordinal θ ⟩♯) (F : S)
    (stages : ⟨ Hierarchy.OnOrdinal.Stages θ ordinal F ⟩♯)
    (limit : (β : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ Naturals.successor β ∈ˢ θ ⟩♯)
    (closure : ⟨ CodingClosed θ F ⟩♯) where

    private module Stage = Hierarchy.OnOrdinal.AtStages θ ordinal F stages using ( transitive; value )
    private module Levels = Hierarchy.OnOrdinal.AtLimit θ ordinal F stages limit using ( InV; subset; ordinal-in; cartesian-in; raise )
    open Levels using ( InV )

    Coded : S → Ω♯ (ℓ-suc ℓ)
    Coded y = ∃̄[ A ∶ S ] ∃̄[ κ ∶ S ] InV A ∧̃ ((κ ∈ˢ θ) ∧̃ (Bounded θ A ∧̃ Codes A κ y))

    private
      bounded-ordinal : (α σ s : S) → ⟨ σ ∈ˢ θ ⟩♯ → ⟨ Entry σ s F ⟩♯ → ⟨ Ordinal α ⟩♯ → (X : S) → ⟨ X ⊆ˢ s ⟩♯
        → ⟨ CardinalLE α X ⟩♯ → ⟨ α ∈ˢ θ ⟩♯
      bounded-ordinal α σ s hσ es ordα X sub le = closure σ hσ s es α ordα
        (Cards.compose-le α X s le (Functions.inclusion X s sub))

    module InStage (σ t : S) (hσ : ⟨ σ ∈ˢ θ ⟩♯) (et : ⟨ Entry σ t F ⟩♯) where

      private
        trans : ⟨ Transitive t ⟩♯
        trans = Stage.transitive σ t et
      module Rank = Ranks.AtHull t trans using ( CompleteGraph; exists; ordinal-output; rank-drop; module Recursion )

      module WithRank (R : S) (complete : ⟨ Rank.CompleteGraph R ⟩♯) (W₀ : S) (order₀ : ⟨ WellOrder t W₀ ⟩♯) where

        private
          rank-total : (u : S) → ⟨ u ∈ˢ t ⟩♯ → ⟨ ∃̄[ α ∶ S ] Entry u α R ⟩♯
          rank-total = snd complete
          rank-functional : (u α β : S) → ⟨ Entry u α R ⟩♯ → ⟨ Entry u β R ⟩♯ → α ≡ β
          rank-functional u α β eα eβ = Rank.Recursion.unique u α β ∣ R , fst complete , eα ∣¬¬ ∣ R , fst complete , eβ ∣¬¬
          rank-ordinal : (u α : S) → ⟨ Entry u α R ⟩♯ → ⟨ Ordinal α ⟩♯
          rank-ordinal = Rank.ordinal-output R complete
        module Order = Lex.OnOrder t W₀ R order₀ rank-total rank-functional rank-ordinal using ( L; entry-in; well-order )

        private
          respects : (w u : S) → ⟨ u ∈ˢ t ⟩♯ → ⟨ w ∈ˢ u ⟩♯ → ⟨ Entry w u Order.L ⟩♯
          respects w u hu hw = rec¬¬ (Entry w u Order.L)
            (λ { (α , eα) → rec¬¬ (Entry w u Order.L)
              (λ { (β , eβ) → Order.entry-in w u (trans u hu w hw) hu
                ∣ α , ∣ β , eα , eβ , ∣ inl (Rank.rank-drop R complete u w α β hw eα eβ) ∣¬¬ ∣¬¬ ∣¬¬ })
              (rank-total u hu) })
            (rank-total w (trans u hu w hw))

        module WithCollapse (κ e : S) (type : ⟨ OrderType t Order.L κ ⟩♯) (collapse : ⟨ Collapse t Order.L e ⟩♯) (range : ⟨ Range κ e ⟩♯) where

          private module Enumeration = Collapses.On.FromGraph t Order.L Order.well-order e (Collapses.On.graph-from-collapse t Order.L Order.well-order e collapse) (fst (snd collapse)) using ( domain; functional; injective )

          ordκ : ⟨ Ordinal κ ⟩♯
          ordκ = fst type

          κθ : ⟨ κ ∈ˢ θ ⟩♯
          κθ = bounded-ordinal κ σ t hσ et ordκ t (λ x hx → hx) (Types.inverse-injection t Order.L κ t Order.well-order (λ x hx → hx) type)

          value-in : (u a : S) → ⟨ Entry u a e ⟩♯ → ⟨ a ∈ˢ κ ⟩♯
          value-in u a entry = snd (range a) ∣ u , entry ∣¬¬

          preserves : (w u a b : S) → ⟨ u ∈ˢ t ⟩♯ → ⟨ w ∈ˢ u ⟩♯ → ⟨ Entry w a e ⟩♯ → ⟨ Entry u b e ⟩♯ → ⟨ a ∈ˢ b ⟩♯
          preserves w u a b hu hw ea eb = snd (snd (snd collapse) u b eb a) ∣ w , trans u hu w hw , respects w u hu hw , ea ∣¬¬

          module WithPairing (γ c : S) (typeᶜ : ⟨ OrderType (Products.cartesian κ κ) (Witnesses.canonical κ) γ ⟩♯)
            (collapseᶜ : ⟨ Collapse (Products.cartesian κ κ) (Witnesses.canonical κ) c ⟩♯) (rangeᶜ : ⟨ Range γ c ⟩♯) where

            private
              P = Products.cartesian κ κ
              canon = Witnesses.canonical-on κ
              orderᶜ = Witnesses.canonical-order κ P (Witnesses.canonical κ) ordκ canon
            private module Pairs = Collapses.On.FromGraph P (Witnesses.canonical κ) orderᶜ c (Collapses.On.graph-from-collapse P (Witnesses.canonical κ) orderᶜ c collapseᶜ) (fst (snd collapseᶜ)) using ( injective; functional )

            γθ : ⟨ γ ∈ˢ θ ⟩♯
            γθ = rec¬¬ (γ ∈ˢ θ)
              (λ { (ρ , hρ , rest) → rec¬¬ (γ ∈ˢ θ)
                (λ { (s , es , sub) → bounded-ordinal γ ρ s hρ es (fst typeᶜ) P sub
                  (Types.inverse-injection P (Witnesses.canonical κ) γ P orderᶜ (λ x hx → hx) typeᶜ) })
                rest })
              (Levels.cartesian-in κ κ (Levels.ordinal-in κ κθ) (Levels.ordinal-in κ κθ))

            private
              supplier = Sets.hasSeparation γ (unary sourceSchema (t ∷ e ∷ c ∷ []))

            A : S
            A = ℩ supplier

            A-reading : (n : S) → (n ∈ˢ A) ≡ ((n ∈ˢ γ) ∧̃ Source t e c n)
            A-reading n = ℩-spec supplier n ∙ cong ((n ∈ˢ γ) ∧̃_) (unary-reading sourceSchema (t ∷ e ∷ c ∷ []) n)

            A-inside : ⟨ InV A ⟩♯
            A-inside = Levels.subset γ A (Levels.ordinal-in γ γθ) (λ n hn → fst (subst ⟨_⟩♯ (A-reading n) hn))

            A-bounded : ⟨ Bounded θ A ⟩♯
            A-bounded = ∣ γ , γθ , (λ n hn → fst (subst ⟨_⟩♯ (A-reading n) hn)) ∣¬¬

            module WithGraph (G : S) (graph : ⟨ DecodingGraph κ c A G ⟩♯) where

              private
                pairs = fst graph
                coverage = fst (snd graph)
                steps = snd (snd graph)

                G-functional : (β x y : S) → ⟨ β ∈ˢ κ ⟩♯ → ⟨ Entry β x G ⟩♯ → ⟨ Entry β y G ⟩♯ → x ≡ y
                G-functional β x y hβ ex ey = Decoding.OnOrdinal.decode-unique κ c A ordκ G G graph graph β x y hβ ex ey

                Point : S → Ω♯ (ℓ-suc ℓ)
                Point u = ∀̃[ β ∶ S ] Entry u β e ⇒̃ Entry β u G

                point-reading : (u : S) → ((u ∷ []) ⊨ unary pointSchema (e ∷ G ∷ [])) ≡ Point u
                point-reading u = unary-reading pointSchema (e ∷ G ∷ []) u

                mark-in : (w u a b : S) → ⟨ u ∈ˢ t ⟩♯ → ⟨ w ∈ˢ u ⟩♯ → ⟨ Entry w a e ⟩♯ → ⟨ Entry u b e ⟩♯ → ⟨ Mark c A a b ⟩♯
                mark-in w u a b hu hw ea eb = rec¬¬ (Mark c A a b)
                  (λ { (n , en) → ∣ q , ∣ n , Pairing.ordered-pair a b , en ,
                    subst ⟨_⟩♯ (sym (A-reading n)) (snd (rangeᶜ n) ∣ q , en ∣¬¬ ,
                      ∣ u , hu , ∣ w , hw , ∣ a , ∣ b , ∣ q , ea , eb , Pairing.ordered-pair a b , en ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬) ∣¬¬ ∣¬¬ })
                  (fst (snd collapseᶜ) q (subst ⟨_⟩♯ (sym (Products.cartesian-reading κ κ q))
                    ∣ a , value-in w a ea , ∣ b , value-in u b eb , Pairing.ordered-pair a b ∣¬¬ ∣¬¬))
                  where
                  q = Pairing.ordered a b

                mark-out : (u b γ′ : S) → ⟨ Entry u b e ⟩♯ → ⟨ Mark c A γ′ b ⟩♯
                  → ⟨ ∃̄[ w ∶ S ] (w ∈ˢ u) ∧̃ Entry w γ′ e ⟩♯
                mark-out u b γ′ eb = rec¬¬ target
                  (λ { (q , rest) → rec¬¬ target
                    (λ { (n , pair , en , hn) → rec¬¬ target
                      (λ { (u₀ , hu₀ , rest′) → rec¬¬ target
                        (λ { (w₀ , hw₀ , rest″) → rec¬¬ target
                          (λ { (a , rest‴) → rec¬¬ target
                            (λ { (b′ , rest⁗) → rec¬¬ target
                              (λ { (q₀ , ea , eb′ , pair₀ , en₀) → let
                                  qq = Pairs.injective q q₀ n n en en₀ refl
                                  sides = Equality.kPair-injective q γ′ b a b′ pair (subst (λ x → ⟨ KPair x a b′ ⟩♯) (sym qq) pair₀)
                                  uu = Enumeration.injective u u₀ b b′ eb eb′ (snd sides)
                                in ∣ w₀ , subst (λ x → ⟨ w₀ ∈ˢ x ⟩♯) (sym uu) hw₀ , subst (λ x → ⟨ Entry w₀ x e ⟩♯) (sym (fst sides)) ea ∣¬¬ })
                              rest⁗ })
                            rest‴ })
                          rest″ })
                        rest′ })
                      (snd (subst ⟨_⟩♯ (A-reading n) hn)) })
                    rest })
                  where
                  target = ∃̄[ w ∶ S ] (w ∈ˢ u) ∧̃ Entry w γ′ e

              decoded : (u : S) → ⟨ u ∈ˢ t ⟩♯ → ⟨ Point u ⟩♯
              decoded u hu = subst ⟨_⟩♯ (point-reading u)
                (Induction.formula-induction t trans (unary pointSchema (e ∷ G ∷ []))
                  (λ u hu ih → subst ⟨_⟩♯ (sym (point-reading u)) (step u hu (λ w hw → subst ⟨_⟩♯ (point-reading w) (ih w hw))))
                  u hu)
                where
                step : (u : S) → ⟨ u ∈ˢ t ⟩♯ → ((w : S) → ⟨ w ∈ˢ u ⟩♯ → ⟨ Point w ⟩♯) → ⟨ Point u ⟩♯
                step u hu ih b eb = rec¬¬ (Entry b u G)
                  (λ { (v , ev) → subst (λ x → ⟨ Entry b x G ⟩♯) (Sets.extensional (λ w → Ω♯≡ (out v ev w) (into v ev w))) ev })
                  (coverage b (value-in u b eb))
                  where
                  out : (v : S) → ⟨ Entry b v G ⟩♯ → (w : S) → ⟨ w ∈ˢ v ⟩♯ → ⟨ w ∈ˢ u ⟩♯
                  out v ev w hw = rec¬¬ (w ∈ˢ u)
                    (λ { (γ′ , hγ′ , mark , eγ) → rec¬¬ (w ∈ˢ u)
                      (λ { (w₀ , hw₀ , ew₀) → subst (λ x → ⟨ x ∈ˢ u ⟩♯)
                        (G-functional γ′ w₀ w (ordinal-transitive κ ordκ b (value-in u b eb) γ′ hγ′) (ih w₀ hw₀ γ′ ew₀) eγ) hw₀ })
                      (mark-out u b γ′ eb mark) })
                    (fst (steps b v ev w) hw)
                  into : (v : S) → ⟨ Entry b v G ⟩♯ → (w : S) → ⟨ w ∈ˢ u ⟩♯ → ⟨ w ∈ˢ v ⟩♯
                  into v ev w hw = rec¬¬ (w ∈ˢ v)
                    (λ { (a , ea) → snd (steps b v ev w) ∣ a , preserves w u a b hu hw ea eb , mark-in w u a b hu hw ea eb , ih w hw a ea ∣¬¬ })
                    (fst (snd collapse) w (trans u hu w hw))

              coded : (y : S) → ⟨ y ∈ˢ t ⟩♯ → ⟨ Coded y ⟩♯
              coded y hy = map¬¬
                (λ { (β₀ , ey) → A , ∣ κ , A-inside , κθ , A-bounded ,
                  ∣ P , ∣ Witnesses.canonical κ , ∣ c , ∣ G , ∣ β₀ , canon , collapseᶜ , graph , value-in y β₀ ey ,
                    decoded y hy β₀ ey ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ })
                (fst (snd collapse) y hy)

    coding : (y : S) → ⟨ InV y ⟩♯ → ⟨ Coded y ⟩♯
    coding y = rec¬¬ (Coded y)
      (λ { (β , hβ , rest) → rec¬¬ (Coded y)
        (λ { (s , es , sub) → rec¬¬ (Coded y)
          (λ { (t , et , yt) → in-stage (Naturals.successor β) t (limit β hβ) et y yt })
          (Levels.raise β s y hβ es sub) })
        rest })
      where
      in-stage : (σ t : S) → ⟨ σ ∈ˢ θ ⟩♯ → ⟨ Entry σ t F ⟩♯ → (y : S) → ⟨ y ∈ˢ t ⟩♯ → ⟨ Coded y ⟩♯
      in-stage σ t hσ et y hy = rec¬¬ (Coded y)
        (λ { (R , complete) → rec¬¬ (Coded y)
          (λ { (W₀ , order₀) → with-order R complete W₀ order₀ })
          (Orders.hasWellOrder t) })
        (Here.Rank.exists)
        where
        module Here = InStage σ t hσ et
        with-order : (R : S) (complete : _) (W₀ : S) (order₀ : ⟨ WellOrder t W₀ ⟩♯) → ⟨ Coded y ⟩♯
        with-order R complete W₀ order₀ = rec¬¬ (Coded y)
          (λ { (κ , type) → rec¬¬ (Coded y)
            (λ { (e , collapse , range) → with-collapse κ e type collapse range }) (snd type) })
          (Collapses.On.hasOrderType t Ranked.Order.L Ranked.Order.well-order)
          where
          module Ranked = Here.WithRank R complete W₀ order₀
          with-collapse : (κ e : S) (type : _) (collapse : _) (range : _) → ⟨ Coded y ⟩♯
          with-collapse κ e type collapse range = rec¬¬ (Coded y)
            (λ { (γ , typeᶜ) → rec¬¬ (Coded y)
              (λ { (c , collapseᶜ , rangeᶜ) → rec¬¬ (Coded y)
                (λ { (G , graph) → Paired.WithPairing.WithGraph.coded γ c typeᶜ collapseᶜ rangeᶜ G graph y hy })
                (Decoding.OnOrdinal.decode-exists κ c (Paired.WithPairing.A γ c typeᶜ collapseᶜ rangeᶜ) Paired.ordκ) })
              (snd typeᶜ) })
            (Collapses.On.hasOrderType (Products.cartesian κ κ) (Witnesses.canonical κ)
              (Witnesses.canonical-order κ _ _ Paired.ordκ (Witnesses.canonical-on κ)))
            where
            module Paired = Ranked.WithCollapse κ e type collapse range
