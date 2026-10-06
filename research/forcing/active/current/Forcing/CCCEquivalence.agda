{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CCCEquivalence {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; con; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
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

open hPropView 𝒮
open At S id using ( _⊨_ )
private module Old = Compatibility.ChainConditions 𝒮 using ( CCC₁ᴵ; CCC₂ᴵ; CCC₃ᴵ; antichainΔ; compatibleΔ; countableΔ; predenseΔ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasSeparation )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model using ( compose; entry-bounds; restrict )
  private module Cardinals = Forcing.CardinalPredicateAlignment.FromZFC 𝒮 model using ( cardinal-agreement )
  private module Selection = Forcing.Uniformization.FromZFC 𝒮 model using ( uniformize-formula )
  private module Images = Forcing.SurjectionBounds.FromZFC 𝒮 model using ( range-bound; range-reading; range )

  private
    compose-le : (A B C : S) → ⟨ CardinalLE A B ⟩ → ⟨ CardinalLE B C ⟩ → ⟨ CardinalLE A C ⟩
    compose-le A B C first second = rec₁ ⟨ CardinalLE A C ⟩isProp
      (λ { (F , hf) → rec₁ ⟨ CardinalLE A C ⟩isProp
        (λ { (G , hg) → Functions.compose A B C F G hf hg }) second }) first

    countable-subset : (A D ω : S) → ⟨ A ⊆ˢ D ⟩ → ⟨ Old.countableΔ ω D ⟩ → ⟨ Old.countableΔ ω A ⟩
    countable-subset A D ω subset count = subst ⟨_⟩ (sym (Cardinals.cardinal-agreement A ω))
      (rec₁ ⟨ CardinalLE A ω ⟩isProp (λ { (F , injection) → Functions.restrict A D ω F subset injection })
        (subst ⟨_⟩ (Cardinals.cardinal-agreement D ω) count))

  module AtPreorder (B R : S)
    (reflexive : (p : S) → ⟨ p ∈ˢ B ⟩ → ⟨ Entry p p R ⟩)
    (transitive : (p q r : S) → ⟨ p ∈ˢ B ⟩ → ⟨ q ∈ˢ B ⟩ → ⟨ r ∈ˢ B ⟩
      → ⟨ Entry p q R ⟩ → ⟨ Entry q r R ⟩ → ⟨ Entry p r R ⟩) where

    private module Maximal = Forcing.MaximalAntichains.FromZFC.AtPreorder 𝒮 model lem B R reflexive using ( PredenseIn; hasAntichain; maximal-extension )

    ccc₂→ccc₁ : (ω : S) → ⟨ Old.CCC₂ᴵ B R ω ⟩ → ⟨ Old.CCC₁ᴵ B R ω ⟩
    ccc₂→ccc₁ ω ccc A (subset , chain , dense) = ccc A (subset , chain)

    ccc₁→ccc₂ : (ω : S) → ⟨ Old.CCC₁ᴵ B R ω ⟩ → ⟨ Old.CCC₂ᴵ B R ω ⟩
    ccc₁→ccc₂ ω ccc A (subset , chain) = rec₁ ⟨ Old.countableΔ ω A ⟩isProp
      (λ { (E , extends , bounded , maximal) → countable-subset A E ω extends (ccc E (bounded , maximal)) })
      (Maximal.maximal-extension A subset chain)

    ccc₃→ccc₁ : (ω : S) → ⟨ Old.CCC₃ᴵ B R ω ⟩ → ⟨ Old.CCC₁ᴵ B R ω ⟩
    ccc₃→ccc₁ ω ccc A (subset , chain , dense) = rec₁ ⟨ Old.countableΔ ω A ⟩isProp
      (λ { (E , (bounded , predense) , count) → countable-subset A E ω
        (λ q hq → rec₁ ⟨ q ∈ˢ E ⟩isProp (λ { (p , hp , compatible) →
          subst (λ x → ⟨ x ∈ˢ E ⟩)
            (equality-reflects p q (chain p (subset p (bounded p hp)) (bounded p hp) q (subset q hq) hq compatible)) hp })
          (predense q (subset q hq))) count }) (ccc A (subset , dense))

    private
      refinement : Formula S 2
      refinement = binary (entryAt zero (suc zero) (suc (suc zero))) (R ∷ [])

      refinement-reading : (p q : S) → ((p ∷ q ∷ []) ⊨ refinement) ≡ Entry p q R
      refinement-reading p q = binary-reading (entryAt zero (suc zero) (suc (suc zero))) (R ∷ []) p q

    module BelowPredense (D : S) (subsetD : ⟨ D ⊆ˢ B ⟩) (denseD : ⟨ Old.predenseΔ B R D ⟩) where

      private
        lowerClosureFormula : Formula S 1
        lowerClosureFormula = ∃̇∈ (con D) (binary (entryAt (suc zero) zero (suc (suc zero))) (R ∷ []))

      lowerClosure : S
      lowerClosure = ℩ (Sets.hasSeparation B lowerClosureFormula)

      lowerClosure-reading : (p : S) → (p ∈ˢ lowerClosure) ≡ ((p ∈ˢ B) ⊓ (∃[ d ∶ S ] (d ∈ˢ D) ⊓ Entry p d R))
      lowerClosure-reading p = ℩-spec (Sets.hasSeparation B lowerClosureFormula) p
        ∙ cong ((p ∈ˢ B) ⊓_) (cong (λ P → ∃[ d ∶ S ] (d ∈ˢ D) ⊓ P d)
          (funExt (λ d → binary-reading (entryAt (suc zero) zero (suc (suc zero))) (R ∷ []) d p)))

      lowerClosure-bounded : ⟨ lowerClosure ⊆ˢ B ⟩
      lowerClosure-bounded p hp = fst (subst ⟨_⟩ (lowerClosure-reading p) hp)

      module FromAntichain (A : S) (subsetA : ⟨ A ⊆ˢ lowerClosure ⟩)
        (chainA : ⟨ Old.antichainΔ B R A ⟩) (dominatesA : ⟨ Maximal.PredenseIn lowerClosure A ⟩) where

        antichain-bounded : ⟨ A ⊆ˢ B ⟩
        antichain-bounded p hp = lowerClosure-bounded p (subsetA p hp)

        antichain-predense : ⟨ Old.predenseΔ B R A ⟩
        antichain-predense q hq = rec₁ ⟨ ∃[ a ∶ S ] (a ∈ˢ A) ⊓ Old.compatibleΔ B R a q ⟩isProp
          (λ { (d , hd , compatible) → rec₁ ⟨ ∃[ a ∶ S ] (a ∈ˢ A) ⊓ Old.compatibleΔ B R a q ⟩isProp
            (λ { (r , hr , rd , rq) → map₁ (λ { (a , ha , joined) → a , ha ,
              map₁ (λ { (s , hs , sa , sr) → s , hs , sa , transitive s r q hs hr hq sr rq }) joined })
              (dominatesA r (subst ⟨_⟩ (sym (lowerClosure-reading r)) (hr , ∣ d , hd , rd ∣₁))) }) compatible }) (denseD q hq)

        total : (a : S) → ⟨ a ∈ˢ A ⟩ → ⟨ ∃[ d ∶ S ] (d ∈ˢ D) ⊓ ((a ∷ d ∷ []) ⊨ refinement) ⟩
        total a ha = map₁ (λ { (d , hd , below) → d , hd , subst ⟨_⟩ (sym (refinement-reading a d)) below })
          (snd (subst ⟨_⟩ (lowerClosure-reading a) (subsetA a ha)))

        module FromSelection (F : S) (function : ⟨ Function A D F ⟩)
          (correct : (a d : S) → ⟨ Entry a d F ⟩ → ⟨ (a ∷ d ∷ []) ⊨ refinement ⟩) where

          selected : S
          selected = Images.range F

          selected-subset : ⟨ selected ⊆ˢ D ⟩
          selected-subset d hd = rec₁ ⟨ d ∈ˢ D ⟩isProp
            (λ { (a , entry) → snd (Functions.entry-bounds A D F a d (fst function) entry) })
            (subst ⟨_⟩ (Images.range-reading F d) hd)

          selected-predense : ⟨ Old.predenseΔ B R selected ⟩
          selected-predense q hq = rec₁ ⟨ ∃[ d ∶ S ] (d ∈ˢ selected) ⊓ Old.compatibleΔ B R d q ⟩isProp
            (λ { (a , ha , compatible) → map₁ (λ { (d , entry) → d ,
              subst ⟨_⟩ (sym (Images.range-reading F d)) ∣ a , entry ∣₁ ,
              map₁ (λ { (r , hr , ra , rq) → r , hr ,
                transitive r a d hr (antichain-bounded a ha)
                  (subsetD d (snd (Functions.entry-bounds A D F a d (fst function) entry))) ra
                  (subst ⟨_⟩ (refinement-reading a d) (correct a d entry)) , rq }) compatible })
              (fst (snd function) a ha) }) (antichain-predense q hq)

          selected-countable : (ω : S) → ⟨ Old.countableΔ ω A ⟩ → ⟨ Old.countableΔ ω selected ⟩
          selected-countable ω count = subst ⟨_⟩ (sym (Cardinals.cardinal-agreement selected ω))
            (compose-le selected A ω (Images.range-bound A D F function)
              (subst ⟨_⟩ (Cardinals.cardinal-agreement A ω) count))

        hasSelection : (ω : S) → ⟨ Old.countableΔ ω A ⟩
          → ⟨ ∃[ E ∶ S ] ((E ⊆ˢ D) ⊓ Old.predenseΔ B R E) ⊓ Old.countableΔ ω E ⟩
        hasSelection ω count = map₁ (λ { (F , function , correct) → FromSelection.selected F function correct ,
          (FromSelection.selected-subset F function correct , FromSelection.selected-predense F function correct) ,
          FromSelection.selected-countable F function correct ω count })
          (Selection.uniformize-formula A D refinement total)

      countable-refinement : (ω : S) → ⟨ Old.CCC₂ᴵ B R ω ⟩
        → ⟨ ∃[ E ∶ S ] ((E ⊆ˢ D) ⊓ Old.predenseΔ B R E) ⊓ Old.countableΔ ω E ⟩
      countable-refinement ω ccc = rec₁ ⟨ ∃[ E ∶ S ] ((E ⊆ˢ D) ⊓ Old.predenseΔ B R E) ⊓ Old.countableΔ ω E ⟩isProp
        (λ { (A , bounded , chain , dominates) → FromAntichain.hasSelection A bounded chain dominates ω
          (ccc A ((λ p hp → lowerClosure-bounded p (bounded p hp)) , chain)) }) (Maximal.hasAntichain lowerClosure lowerClosure-bounded)

    ccc₂→ccc₃ : (ω : S) → ⟨ Old.CCC₂ᴵ B R ω ⟩ → ⟨ Old.CCC₃ᴵ B R ω ⟩
    ccc₂→ccc₃ ω ccc D (subset , dense) = BelowPredense.countable-refinement D subset dense ω ccc

    ccc₁≡ccc₂ : (ω : S) → Old.CCC₁ᴵ B R ω ≡ Old.CCC₂ᴵ B R ω
    ccc₁≡ccc₂ ω = ⇔toPath (ccc₁→ccc₂ ω) (ccc₂→ccc₁ ω)

    ccc₂≡ccc₃ : (ω : S) → Old.CCC₂ᴵ B R ω ≡ Old.CCC₃ᴵ B R ω
    ccc₂≡ccc₃ ω = ⇔toPath (ccc₂→ccc₃ ω) (λ h → ccc₁→ccc₂ ω (ccc₃→ccc₁ ω h))

    ccc₁≡ccc₃ : (ω : S) → Old.CCC₁ᴵ B R ω ≡ Old.CCC₃ᴵ B R ω
    ccc₁≡ccc₃ ω = ccc₁≡ccc₂ ω ∙ ccc₂≡ccc₃ ω
