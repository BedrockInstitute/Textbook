{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.RegularOpenCCC {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.ChainCondition 𝒮 using ( Compatible; CountableChainCondition )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.RegularOpenCompletion
import Forcing.BooleanOrder
import Forcing.ChainConditionTransfer
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Completions = Forcing.RegularOpenCompletion.WithOperations 𝒮 Sets.extensional Sets.hasSeparation Sets.hasPower using ( module AtOrder )
  private module Orders = Forcing.BooleanOrder.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( entry-reading; relation )
  private module Transfer = Forcing.ChainConditionTransfer.FromTheory 𝒮 reflect realize models describes choice using ( module AlongRelation )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Completion = Completions.AtOrder B R z order using ( principal; principal-bound; principal-nonzero; principal-self; module Algebra; module WithClassical )
    private module Algebra = Completion.Algebra using ( bottom; completion; positive-member; regular )
    private module Density = Completion.WithClassical using ( principal-dense )

    private
      C : S
      C = Algebra.completion

      T : S
      T = Orders.relation C

      w : S
      w = fst Algebra.bottom

      memberFormula : Formula S 2
      memberFormula = var (suc zero) ∈̇ var zero

      total : (u : S) → ⟨ Positive C w u ⟩♯
        → ⟨ ∃̄[ p ∶ S ] (p ∈ˢ B) ∧̃ ((u ∷ p ∷ []) ⊨ memberFormula) ⟩♯
      total u hu = map¬¬ (λ { (p , hp , bound) → p , fst hp ,
        bound p (Completion.principal-self p hp) })
        (Density.principal-dense (u , fst hu)
          (λ same → snd hu (realize u w (cong fst same))))

      positive : (u p : S) → ⟨ Positive C w u ⟩♯
        → ⟨ (u ∷ p ∷ []) ⊨ memberFormula ⟩♯ → ⟨ Positive B z p ⟩♯
      positive u p hu member = Algebra.positive-member (u , fst hu) p member

      compatible : (u v p q : S) → ⟨ Positive C w u ⟩♯ → ⟨ Positive C w v ⟩♯
        → ⟨ (u ∷ p ∷ []) ⊨ memberFormula ⟩♯ → ⟨ (v ∷ q ∷ []) ⊨ memberFormula ⟩♯
        → ⟨ Compatible B R z p q ⟩♯ → ⟨ Compatible C T w u v ⟩♯
      compatible u v p q hu hv memberU memberV = map¬¬ common
        where
        hp = positive u p hu memberU
        hq = positive v q hv memberV

        common : Σ[ r ∶ S ] ⟨ Below B R z r p ∧̃ Below B R z r q ⟩♯
          → Σ[ s ∶ S ] ⟨ Below C T w s u ∧̃ Below C T w s v ⟩♯
        common (r , hrp , hrq) = fst (Completion.principal r) ,
          (snd (Completion.principal r) , nonzero , belowU) ,
          (snd (Completion.principal r) , nonzero , belowV)
          where
          hr = fst hrp , fst (snd hrp)

          nonzero : ⟨ (fst (Completion.principal r) ≈ˢ w) ⇒̃ ⊥̃ ⟩♯
          nonzero equal = Completion.principal-nonzero r hr
            (Σ≡Prop (λ s → snd (fst (s ∈ˢ C))) (reflect (fst (Completion.principal r)) w equal))

          belowU : ⟨ Entry (fst (Completion.principal r)) u T ⟩♯
          belowU = subst ⟨_⟩♯ (sym (Orders.entry-reading C (fst (Completion.principal r)) u))
            (snd (Completion.principal r) , fst hu ,
              subst ⟨_⟩♯ (sym (Completion.principal-bound r hr (u , fst hu)))
                (fst (Algebra.regular (u , fst hu)) p r (fst hp) hrp memberU))

          belowV : ⟨ Entry (fst (Completion.principal r)) v T ⟩♯
          belowV = subst ⟨_⟩♯ (sym (Orders.entry-reading C (fst (Completion.principal r)) v))
            (snd (Completion.principal r) , fst hv ,
              subst ⟨_⟩♯ (sym (Completion.principal-bound r hr (v , fst hv)))
                (fst (Algebra.regular (v , fst hv)) q r (fst hq) hrq memberV))

    abstract
      countable-chain-condition : (μ : S) → ⟨ CountableChainCondition μ B R z ⟩♯
        → ⟨ CountableChainCondition μ Algebra.completion
            (Orders.relation Algebra.completion) (fst Algebra.bottom) ⟩♯
      countable-chain-condition = Transfer.AlongRelation.countable-chain-condition
        B R z order C T w memberFormula total positive compatible

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
