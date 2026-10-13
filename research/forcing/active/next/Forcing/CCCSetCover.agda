{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CCCSetCover {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.PossibleValueSyntax 𝒮 using ( Value; Collision; Possible )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic; Truth )
open import Forcing.Definability 𝒮 using ( from-reading )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.SetFunctions
import Forcing.CCCPossibleCover
open import Forcing.PossibleCoverSyntax 𝒮 public
  using ( collisionFormula; collision-reading; possibleFormula; possible-reading; coverFormula; cover-reading )
import Forcing.PossibleValueTruth
import Forcing.PossibleValueSyntax
import Forcing.ConditionOrder
import Forcing.Definability
import Forcing.Coding
import Forcing.FunctionSyntax
import Forcing.PairProperties
import FOL.ZFModel
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( hasSeparation )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( compose; restrict )
  private module Covers = Forcing.CCCPossibleCover.FromTheory 𝒮 reflect realize models describes choice using ( cartesian; cartesian-reading; module AtOrder )
  private module Readings = Forcing.PossibleValueTruth.FromTheory 𝒮 reflect realize models describes using ( module AtGeneric )
  open Covers public using ( cartesian; cartesian-reading )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    private module Reading = Readings.AtGeneric B R z order U generic using ( module AtBase; module Extension )
    module Extension = Reading.Extension using ( describesQ; Carrier; ValidName; extensional; hasCollection; hasEmpty; hasFoundation; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion; membership; representative; structure; value; value-membership )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Neg )
    private module Bounds = Covers.AtOrder B R z order using ( module AtCondition )
    private module Values = Forcing.PossibleValueSyntax.AtOrder 𝒮 B R z order using ( value-lower )
    private module Definitions = Forcing.Definability.AtOrder.WithSeparation.AtGeneric 𝒮 B R z order Sets.hasSeparation U generic using ( generic-decide )
    private module Model = ZFStructure Extension.structure using ( _∈ˢ_ )
    private module Codes = Forcing.Coding Extension.structure using ( Entry )
    private module Targets = Forcing.FunctionSyntax Extension.structure using ( CardinalLE; Injection )
    private module Pairs = Forcing.PairProperties.WithEquality Extension.structure (λ x y equal → equal) (λ x y equal → equal) using ( kPair-injective )
    open Generic generic using ( proper; directed )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      private module Entries = Reading.AtBase b hb using ( entry-reading; module Ground )
      module Ground = Entries.Ground
      open Ground using ( embed; checked-value )

      set-cover : (μ κ A X : S) (T : Extension.Carrier)
        → ⟨ CountableChainCondition μ B R z ⟩♯ → ⟨ CardinalLE A κ ⟩♯
        → ⟨ FOL.ZFModel._⊆ˢ_ Extension.structure stableTruth T (embed X) ⟩♯
        → ⟨ Targets.CardinalLE T (embed A) ⟩♯
        → ⟨ ∃̄[ Y ∶ S ] (Y ⊆ˢ X) ∧̃ (CardinalLE Y (cartesian κ μ)
          ∧̃ FOL.ZFModel._⊆ˢ_ Extension.structure stableTruth T (embed Y)) ⟩♯
      set-cover μ κ A X T chain indexed subset small = rec¬¬ Result
        (λ { (F , injection) → rec¬¬ Result
          (λ { (f , equal) → at-name F injection f equal }) (Extension.representative F) }) small
        where
        Result : Ω♯ (ℓ-suc ℓ)
        Result = ∃̄[ Y ∶ S ] (Y ⊆ˢ X) ∧̃ (CardinalLE Y (cartesian κ μ)
          ∧̃ FOL.ZFModel._⊆ˢ_ Extension.structure stableTruth T (embed Y))

        at-name : (F : Extension.Carrier) → ⟨ Targets.Injection T (embed A) F ⟩♯
          → (f : Extension.ValidName) → Extension.value f ≡ F → ⟨ Result ⟩♯
        at-name F injection f equal = rec¬¬ Result
          (λ { (p , hp , absent) → at-condition p hp absent }) no-collision
          where
          CollisionOf : S → Ω♯ (ℓ-suc ℓ)
          CollisionOf = Collision B R z b (fst f) A X

          entry : (p y x : S) → ⟨ U p ⟩♯ → ⟨ Value B R z b (fst f) p y x ⟩♯
            → ⟨ Codes.Entry (embed y) (embed x) F ⟩♯
          entry p y x hp value = subst (λ V → ⟨ Codes.Entry (embed y) (embed x) V ⟩♯) equal
            (subst ⟨_⟩♯ (Entries.entry-reading f y x) ∣ p , hp , value ∣¬¬)

          impossible : ⟨ Truth U CollisionOf ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
          impossible = rec¬¬ ⊥̃ (λ { (p , hp , collision) → rec¬¬ ⊥̃
            (λ { (x , rest) → rec¬¬ ⊥̃
              (λ { (y , rest) → rec¬¬ ⊥̃
                (λ { (v , hx , hy , hv , distinct , left , right) → distinct
                  (realize y v (Ground.injective y v
                    (snd injection (embed y) (embed v) (embed x)
                      (entry p y x hp left , entry p v x hp right)))) }) rest }) rest }) collision })

          no-collision : ⟨ Truth U (Conditions.Neg CollisionOf) ⟩♯
          no-collision = rec¬¬ (Truth U (Conditions.Neg CollisionOf))
            (λ { (inl witness) → ⊥*-rec (impossible witness) ; (inr absent) → absent })
            (Definitions.generic-decide CollisionOf
              (from-reading CollisionOf (collisionFormula B R z b (fst f) A X)
                (collision-reading B R z b (fst f) A X)))

          target-bound : (y v : Extension.Carrier) → ⟨ Codes.Entry y v F ⟩♯ → ⟨ Model._∈ˢ_ v (embed A) ⟩♯
          target-bound y v = rec¬¬ (Model._∈ˢ_ v (embed A))
            (λ { (q , hq , pair) → rec¬¬ (Model._∈ˢ_ v (embed A))
              (λ { (u , rest) → rec¬¬ (Model._∈ˢ_ v (embed A))
                (λ { (w , hu , hw , other) → subst (λ a → ⟨ Model._∈ˢ_ a (embed A) ⟩♯)
                  (sym (snd (Pairs.kPair-injective q y v u w pair other))) hw }) rest })
              (fst (fst injection) q hq) })

          at-condition : (p : S) → ⟨ U p ⟩♯ → ⟨ Conditions.Neg CollisionOf p ⟩♯ → ⟨ Result ⟩♯
          at-condition p hp absent = ∣ Y , (λ y hy → fst (subst ⟨_⟩♯ (reading y) hy)) , bound , covers ∣¬¬
            where
            module Pool = Bounds.AtCondition b (fst f) p A X using ( bound; cover; reading )
            Y = Pool.cover

            reading : (y : S) → (y ∈ˢ Y)
              ≡ ((y ∈ˢ X) ∧̃ (∃̄[ x ∶ S ] (x ∈ˢ A) ∧̃ Possible B R z b (fst f) p y x))
            reading = Pool.reading

            bound : ⟨ CardinalLE Y (cartesian κ μ) ⟩♯
            bound = Pool.bound μ κ chain indexed (fst (proper p hp)) absent

            covers : ⟨ FOL.ZFModel._⊆ˢ_ Extension.structure stableTruth T (embed Y) ⟩♯
            covers v hv = rec¬¬ (Model._∈ˢ_ v (embed Y))
              (λ { (y , hy , same) → subst (λ w → ⟨ Model._∈ˢ_ w (embed Y) ⟩♯) same
                (cover-old y hy (subst (λ w → ⟨ Model._∈ˢ_ w T ⟩♯) (sym same) hv)) })
              (subst ⟨_⟩♯ (Ground.membership-reading X v) (subset v hv))
              where
              cover-old : (y : S) → ⟨ y ∈ˢ X ⟩♯ → ⟨ Model._∈ˢ_ (embed y) T ⟩♯
                → ⟨ Model._∈ˢ_ (embed y) (embed Y) ⟩♯
              cover-old y hy hT = rec¬¬ (Model._∈ˢ_ (embed y) (embed Y))
                (λ { (w , entryYW) → rec¬¬ (Model._∈ˢ_ (embed y) (embed Y))
                  (λ { (a , ha , same) → rec¬¬ (Model._∈ˢ_ (embed y) (embed Y))
                    (λ { (q , hq , value) → rec¬¬ (Model._∈ˢ_ (embed y) (embed Y))
                      (λ { (r , hr , hrp , hrq) → subst ⟨_⟩♯ (sym (Ground.ground-membership y Y))
                        (subst ⟨_⟩♯ (sym (reading y)) (hy , ∣ a , ha ,
                          ∣ r , hrp , Values.value-lower b (fst f) y a q r
                            (fst (proper q hq)) hrq value ∣¬¬ ∣¬¬)) }) (directed p q hp hq) })
                    (subst ⟨_⟩♯ (sym (Entries.entry-reading f y a))
                      (subst (λ V → ⟨ Codes.Entry (embed y) (embed a) V ⟩♯) (sym equal)
                        (subst (λ u → ⟨ Codes.Entry (embed y) u F ⟩♯) (sym same) entryYW))) })
                  (subst ⟨_⟩♯ (Ground.membership-reading A w) (target-bound (embed y) w entryYW)) })
                (fst (snd (fst injection)) (embed y) hT)

      injection-bound : (μ κ A Y : S)
        → ⟨ CountableChainCondition μ B R z ⟩♯ → ⟨ CardinalLE A κ ⟩♯
        → ⟨ Targets.CardinalLE (embed Y) (embed A) ⟩♯
        → ⟨ CardinalLE Y (cartesian κ μ) ⟩♯
      injection-bound μ κ A Y chain indexed small = rec¬¬ (CardinalLE Y (cartesian κ μ))
        (λ { (Z , subset , bound , covers) → rec¬¬ (CardinalLE Y (cartesian κ μ))
          (λ { (F , injection) → Functions.restrict Y Z (cartesian κ μ) F
            (λ y hy → subst ⟨_⟩♯ (Ground.ground-membership y Z)
              (covers (embed y) (subst ⟨_⟩♯ (sym (Ground.ground-membership y Y)) hy))) injection }) bound })
        (set-cover μ κ A Y (embed Y) chain indexed (λ v hv → hv) small)

      compressed-injection-bound : (μ κ A Y C : S)
        → ⟨ CountableChainCondition μ B R z ⟩♯ → ⟨ CardinalLE A κ ⟩♯
        → ⟨ Targets.CardinalLE (embed Y) (embed A) ⟩♯
        → ⟨ CardinalLE (cartesian κ μ) C ⟩♯ → ⟨ CardinalLE Y C ⟩♯
      compressed-injection-bound μ κ A Y C chain indexed small compressed = rec¬¬ (CardinalLE Y C)
        (λ { (F , first) → rec¬¬ (CardinalLE Y C)
          (λ { (G , second) → Functions.compose Y (cartesian κ μ) C F G first second }) compressed })
        (injection-bound μ κ A Y chain indexed small)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
