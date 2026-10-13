{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CCCEquivalence {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; con; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Function; CardinalLE )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Compatibility.ChainConditions
import Forcing.CardinalPredicateAlignment
import Forcing.OrdinaryOperations
import Forcing.SetFunctions
import Forcing.Uniformization
import Forcing.SurjectionBounds
import Forcing.MaximalAntichains
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
private module Old = Compatibility.ChainConditions 𝒮 using ( CCC₁ᴵ; CCC₂ᴵ; CCC₃ᴵ; antichainΔ; compatibleΔ; countableΔ; predenseΔ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasSeparation )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( compose; entry-bounds; restrict )
  private module Cardinals = Forcing.CardinalPredicateAlignment.FromZFC 𝒮 model describes using ( cardinal-agreement )
  private module Selection = Forcing.Uniformization.FromZFC 𝒮 model describes using ( uniformize-formula )
  private module Images = Forcing.SurjectionBounds.FromZFC 𝒮 model describes using ( range-bound; range-reading; range )

  private
    compose-le : (A B C : S) → ⟨ CardinalLE A B ⟩♯ → ⟨ CardinalLE B C ⟩♯ → ⟨ CardinalLE A C ⟩♯
    compose-le A B C first second = rec¬¬ (CardinalLE A C)
      (λ { (F , hf) → rec¬¬ (CardinalLE A C)
        (λ { (G , hg) → Functions.compose A B C F G hf hg }) second }) first

    countable-subset : (A D ω : S) → ⟨ A ⊆ˢ D ⟩♯ → ⟨ Old.countableΔ ω D ⟩♯ → ⟨ Old.countableΔ ω A ⟩♯
    countable-subset A D ω subset count = subst ⟨_⟩♯ (sym (Cardinals.cardinal-agreement A ω))
      (rec¬¬ (CardinalLE A ω) (λ { (F , injection) → Functions.restrict A D ω F subset injection })
        (subst ⟨_⟩♯ (Cardinals.cardinal-agreement D ω) count))

  module AtPreorder (B R : S)
    (reflexive : (p : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p p R ⟩♯)
    (transitive : (p q r : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ q ∈ˢ B ⟩♯ → ⟨ r ∈ˢ B ⟩♯
      → ⟨ Entry p q R ⟩♯ → ⟨ Entry q r R ⟩♯ → ⟨ Entry p r R ⟩♯) where

    private module Maximal = Forcing.MaximalAntichains.FromZFC.AtPreorder 𝒮 model describes B R reflexive using ( PredenseIn; hasAntichain; maximal-extension )

    ccc₂→ccc₁ : (ω : S) → ⟨ Old.CCC₂ᴵ B R ω ⟩♯ → ⟨ Old.CCC₁ᴵ B R ω ⟩♯
    ccc₂→ccc₁ ω ccc A (subset , chain , dense) = ccc A (subset , chain)

    ccc₁→ccc₂ : (ω : S) → ⟨ Old.CCC₁ᴵ B R ω ⟩♯ → ⟨ Old.CCC₂ᴵ B R ω ⟩♯
    ccc₁→ccc₂ ω ccc A (subset , chain) = rec¬¬ (Old.countableΔ ω A)
      (λ { (E , extends , bounded , maximal) → countable-subset A E ω extends (ccc E (bounded , maximal)) })
      (Maximal.maximal-extension A subset chain)

    ccc₃→ccc₁ : (ω : S) → ⟨ Old.CCC₃ᴵ B R ω ⟩♯ → ⟨ Old.CCC₁ᴵ B R ω ⟩♯
    ccc₃→ccc₁ ω ccc A (subset , chain , dense) = rec¬¬ (Old.countableΔ ω A)
      (λ { (E , (bounded , predense) , count) → countable-subset A E ω
        (λ q hq → rec¬¬ (q ∈ˢ E) (λ { (p , hp , compatible) →
          subst (λ x → ⟨ x ∈ˢ E ⟩♯)
            (equality-reflects p q (chain p (subset p (bounded p hp)) (bounded p hp) q (subset q hq) hq compatible)) hp })
          (predense q (subset q hq))) count }) (ccc A (subset , dense))

    private
      refinement : Formula S 2
      refinement = binary (entryAt zero (suc zero) (suc (suc zero))) (R ∷ [])

      refinement-reading : (p q : S) → ((p ∷ q ∷ []) ⊨ refinement) ≡ Entry p q R
      refinement-reading p q = binary-reading (entryAt zero (suc zero) (suc (suc zero))) (R ∷ []) p q

    module BelowPredense (D : S) (subsetD : ⟨ D ⊆ˢ B ⟩♯) (denseD : ⟨ Old.predenseΔ B R D ⟩♯) where

      private
        lowerClosureFormula : Formula S 1
        lowerClosureFormula = ∃̇∈ (con D) (binary (entryAt (suc zero) zero (suc (suc zero))) (R ∷ []))

      lowerClosure : S
      lowerClosure = ℩ (Sets.hasSeparation B lowerClosureFormula)

      lowerClosure-reading : (p : S) → (p ∈ˢ lowerClosure) ≡ ((p ∈ˢ B) ∧̃ (∃̄[ d ∶ S ] (d ∈ˢ D) ∧̃ Entry p d R))
      lowerClosure-reading p = ℩-spec (Sets.hasSeparation B lowerClosureFormula) p
        ∙ cong ((p ∈ˢ B) ∧̃_) (cong (λ P → ∃̄[ d ∶ S ] (d ∈ˢ D) ∧̃ P d)
          (funExt (λ d → binary-reading (entryAt (suc zero) zero (suc (suc zero))) (R ∷ []) d p)))

      lowerClosure-bounded : ⟨ lowerClosure ⊆ˢ B ⟩♯
      lowerClosure-bounded p hp = fst (subst ⟨_⟩♯ (lowerClosure-reading p) hp)

      module FromAntichain (A : S) (subsetA : ⟨ A ⊆ˢ lowerClosure ⟩♯)
        (chainA : ⟨ Old.antichainΔ B R A ⟩♯) (dominatesA : ⟨ Maximal.PredenseIn lowerClosure A ⟩♯) where

        antichain-bounded : ⟨ A ⊆ˢ B ⟩♯
        antichain-bounded p hp = lowerClosure-bounded p (subsetA p hp)

        antichain-predense : ⟨ Old.predenseΔ B R A ⟩♯
        antichain-predense q hq = rec¬¬ (∃̄[ a ∶ S ] (a ∈ˢ A) ∧̃ Old.compatibleΔ B R a q)
          (λ { (d , hd , compatible) → rec¬¬ (∃̄[ a ∶ S ] (a ∈ˢ A) ∧̃ Old.compatibleΔ B R a q)
            (λ { (r , hr , rd , rq) → map¬¬ (λ { (a , ha , joined) → a , ha ,
              map¬¬ (λ { (s , hs , sa , sr) → s , hs , sa , transitive s r q hs hr hq sr rq }) joined })
              (dominatesA r (subst ⟨_⟩♯ (sym (lowerClosure-reading r)) (hr , ∣ d , hd , rd ∣¬¬))) }) compatible }) (denseD q hq)

        total : (a : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ ∃̄[ d ∶ S ] (d ∈ˢ D) ∧̃ ((a ∷ d ∷ []) ⊨ refinement) ⟩♯
        total a ha = map¬¬ (λ { (d , hd , below) → d , hd , subst ⟨_⟩♯ (sym (refinement-reading a d)) below })
          (snd (subst ⟨_⟩♯ (lowerClosure-reading a) (subsetA a ha)))

        module FromSelection (F : S) (function : ⟨ Function A D F ⟩♯)
          (correct : (a d : S) → ⟨ Entry a d F ⟩♯ → ⟨ (a ∷ d ∷ []) ⊨ refinement ⟩♯) where

          selected : S
          selected = Images.range F

          selected-subset : ⟨ selected ⊆ˢ D ⟩♯
          selected-subset d hd = rec¬¬ (d ∈ˢ D)
            (λ { (a , entry) → snd (Functions.entry-bounds A D F a d (fst function) entry) })
            (subst ⟨_⟩♯ (Images.range-reading F d) hd)

          selected-predense : ⟨ Old.predenseΔ B R selected ⟩♯
          selected-predense q hq = rec¬¬ (∃̄[ d ∶ S ] (d ∈ˢ selected) ∧̃ Old.compatibleΔ B R d q)
            (λ { (a , ha , compatible) → map¬¬ (λ { (d , entry) → d ,
              subst ⟨_⟩♯ (sym (Images.range-reading F d)) ∣ a , entry ∣¬¬ ,
              map¬¬ (λ { (r , hr , ra , rq) → r , hr ,
                transitive r a d hr (antichain-bounded a ha)
                  (subsetD d (snd (Functions.entry-bounds A D F a d (fst function) entry))) ra
                  (subst ⟨_⟩♯ (refinement-reading a d) (correct a d entry)) , rq }) compatible })
              (fst (snd function) a ha) }) (antichain-predense q hq)

          selected-countable : (ω : S) → ⟨ Old.countableΔ ω A ⟩♯ → ⟨ Old.countableΔ ω selected ⟩♯
          selected-countable ω count = subst ⟨_⟩♯ (sym (Cardinals.cardinal-agreement selected ω))
            (compose-le selected A ω (Images.range-bound A D F function)
              (subst ⟨_⟩♯ (Cardinals.cardinal-agreement A ω) count))

        hasSelection : (ω : S) → ⟨ Old.countableΔ ω A ⟩♯
          → ⟨ ∃̄[ E ∶ S ] ((E ⊆ˢ D) ∧̃ Old.predenseΔ B R E) ∧̃ Old.countableΔ ω E ⟩♯
        hasSelection ω count = map¬¬ (λ { (F , function , correct) → FromSelection.selected F function correct ,
          (FromSelection.selected-subset F function correct , FromSelection.selected-predense F function correct) ,
          FromSelection.selected-countable F function correct ω count })
          (Selection.uniformize-formula A D refinement total)

      countable-refinement : (ω : S) → ⟨ Old.CCC₂ᴵ B R ω ⟩♯
        → ⟨ ∃̄[ E ∶ S ] ((E ⊆ˢ D) ∧̃ Old.predenseΔ B R E) ∧̃ Old.countableΔ ω E ⟩♯
      countable-refinement ω ccc = rec¬¬ (∃̄[ E ∶ S ] ((E ⊆ˢ D) ∧̃ Old.predenseΔ B R E) ∧̃ Old.countableΔ ω E)
        (λ { (A , bounded , chain , dominates) → FromAntichain.hasSelection A bounded chain dominates ω
          (ccc A ((λ p hp → lowerClosure-bounded p (bounded p hp)) , chain)) }) (Maximal.hasAntichain lowerClosure lowerClosure-bounded)

    ccc₂→ccc₃ : (ω : S) → ⟨ Old.CCC₂ᴵ B R ω ⟩♯ → ⟨ Old.CCC₃ᴵ B R ω ⟩♯
    ccc₂→ccc₃ ω ccc D (subset , dense) = BelowPredense.countable-refinement D subset dense ω ccc

    ccc₁≡ccc₂ : (ω : S) → Old.CCC₁ᴵ B R ω ≡ Old.CCC₂ᴵ B R ω
    ccc₁≡ccc₂ ω = Ω♯≡ (ccc₁→ccc₂ ω) (ccc₂→ccc₁ ω)

    ccc₂≡ccc₃ : (ω : S) → Old.CCC₂ᴵ B R ω ≡ Old.CCC₃ᴵ B R ω
    ccc₂≡ccc₃ ω = Ω♯≡ (ccc₂→ccc₃ ω) (λ h → ccc₁→ccc₂ ω (ccc₃→ccc₁ ω h))

    ccc₁≡ccc₃ : (ω : S) → Old.CCC₁ᴵ B R ω ≡ Old.CCC₃ᴵ B R ω
    ccc₁≡ccc₃ ω = ccc₁≡ccc₂ ω ∙ ccc₂≡ccc₃ ω
