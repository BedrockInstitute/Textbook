{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.MaximalAntichains {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _∨̇_; ¬̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; binary; binary-reading )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Compatibility.ChainConditions
import Forcing.OrdinaryOperations
import Forcing.OrdinaryWellOrder
import Forcing.GreedyIndependent
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
private module Old = Compatibility.ChainConditions 𝒮 using ( antichainΔ; compatAtˢ; compatibleΔ; maximalΔ; predenseΔ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasSeparation )
  private module WellOrders = Forcing.OrdinaryWellOrder.FromZFC 𝒮 model describes using ( hasWellOrder )

  module AtPreorder (B R : S) (reflexive : (p : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p p R ⟩♯) where

    private
      ψ : Formula S 2
      ψ = binary (Old.compatAtˢ (suc (suc zero)) (suc (suc (suc zero))) zero (suc zero)) (B ∷ R ∷ [])
    private module Relation = Forcing.GreedyIndependent.AtRelation 𝒮 ψ using ( Related; related-reading; relatedAt; module FromZFC )

    related-reading : (p q : S) → Relation.Related p q ≡ Old.compatibleΔ B R p q
    related-reading p q = binary-reading
      (Old.compatAtˢ (suc (suc zero)) (suc (suc (suc zero))) zero (suc zero)) (B ∷ R ∷ []) p q

    compatible-refl : (p : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ Old.compatibleΔ B R p p ⟩♯
    compatible-refl p hp = ∣ p , hp , reflexive p hp , reflexive p hp ∣¬¬

    compatible-sym : (p q : S) → ⟨ Old.compatibleΔ B R p q ⟩♯ → ⟨ Old.compatibleΔ B R q p ⟩♯
    compatible-sym p q = map¬¬ (λ { (r , hr , first , second) → r , hr , second , first })

    PredenseIn : S → S → Ω♯ (ℓ-suc ℓ)
    PredenseIn D E = ∀̃[ q ∶ S ] (q ∈ˢ D) ⇒̃
      (∃̄[ p ∶ S ] (p ∈ˢ E) ∧̃ Old.compatibleΔ B R p q)

    hasAntichain : (D : S) → ⟨ D ⊆ˢ B ⟩♯
      → ⟨ ∃̄[ E ∶ S ] (E ⊆ˢ D) ∧̃ (Old.antichainΔ B R E ∧̃ PredenseIn D E) ⟩♯
    hasAntichain D subset = rec¬¬ (∃̄[ E ∶ S ] (E ⊆ˢ D) ∧̃ (Old.antichainΔ B R E ∧̃ PredenseIn D E))
      (λ { (W , well) → map¬¬ (λ { (E , bounded , independent , dominates) → E , bounded ,
        (λ p bp hp q bq hq compatible → independent p hp q hq
          (subst ⟨_⟩♯ (sym (related-reading p q)) compatible)) ,
        (λ q hq → map¬¬ (λ { (p , hp , related) → p , hp , subst ⟨_⟩♯ (related-reading p q) related }) (dominates q hq)) })
        (Relation.FromZFC.hasIndependent model describes D W well
          (λ p hp → subst ⟨_⟩♯ (sym (related-reading p p)) (compatible-refl p (subset p hp)))
          (λ p q related → subst ⟨_⟩♯ (sym (related-reading q p))
            (compatible-sym p q (subst ⟨_⟩♯ (related-reading p q) related)))) }) (WellOrders.hasWellOrder D)

    module Above (A : S) (subsetA : ⟨ A ⊆ˢ B ⟩♯) (chainA : ⟨ Old.antichainΔ B R A ⟩♯) where

      Covered : S → Ω♯ (ℓ-suc ℓ)
      Covered p = ∃̄[ a ∶ S ] (a ∈ˢ A) ∧̃ Old.compatibleΔ B R a p

      private
        uncoveredFormula : Formula S 1
        uncoveredFormula = ¬̇ (∃̇∈ (con A) (Relation.relatedAt zero (suc zero)))

        uncovered-reading : (p : S) → ((p ∷ []) ⊨ uncoveredFormula) ≡ (Covered p ⇒̃ ⊥̃)
        uncovered-reading p = cong (_⇒̃ ⊥̃)
          (cong (λ P → ∃̄[ a ∶ S ] (a ∈ˢ A) ∧̃ P a)
            (funExt (λ a → Relation.related-reading zero (suc zero) (a ∷ p ∷ []) ∙ related-reading a p)))

      remaining : S
      remaining = ℩ (Sets.hasSeparation B uncoveredFormula)

      remaining-reading : (p : S) → (p ∈ˢ remaining) ≡ ((p ∈ˢ B) ∧̃ (Covered p ⇒̃ ⊥̃))
      remaining-reading p = ℩-spec (Sets.hasSeparation B uncoveredFormula) p
        ∙ cong ((p ∈ˢ B) ∧̃_) (uncovered-reading p)

      remaining-bounded : ⟨ remaining ⊆ˢ B ⟩♯
      remaining-bounded p hp = fst (subst ⟨_⟩♯ (remaining-reading p) hp)

      module OnAntichain (Q : S) (subsetQ : ⟨ Q ⊆ˢ remaining ⟩♯)
        (chainQ : ⟨ Old.antichainΔ B R Q ⟩♯) (dominatesQ : ⟨ PredenseIn remaining Q ⟩♯) where

        extension : S
        extension = ℩ (Sets.hasSeparation B ((var zero ∈̇ con A) ∨̇ (var zero ∈̇ con Q)))

        reading : (p : S) → (p ∈ˢ extension) ≡ ((p ∈ˢ A) ∨̄ (p ∈ˢ Q))
        reading p = ℩-spec (Sets.hasSeparation B ((var zero ∈̇ con A) ∨̇ (var zero ∈̇ con Q))) p
          ∙ Ω♯≡ snd (λ h → rec¬¬ (p ∈ˢ B)
            (λ { (inl hp) → subsetA p hp ; (inr hp) → remaining-bounded p (subsetQ p hp) }) h , h)

        bounded : ⟨ extension ⊆ˢ B ⟩♯
        bounded p hp = fst (subst ⟨_⟩♯
          (℩-spec (Sets.hasSeparation B ((var zero ∈̇ con A) ∨̇ (var zero ∈̇ con Q))) p) hp)

        extends : ⟨ A ⊆ˢ extension ⟩♯
        extends p hp = subst ⟨_⟩♯ (sym (reading p)) ∣ inl hp ∣¬¬

        private
          disjoint : (a q : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ q ∈ˢ Q ⟩♯
            → ⟨ Old.compatibleΔ B R a q ⇒̃ ⊥̃ ⟩♯
          disjoint a q ha hq compatible = snd (subst ⟨_⟩♯ (remaining-reading q) (subsetQ q hq)) ∣ a , ha , compatible ∣¬¬

        antichain : ⟨ Old.antichainΔ B R extension ⟩♯
        antichain p bp hp q bq hq compatible = rec¬¬ (p ≈ˢ q)
          (λ { (inl pa) → rec¬¬ (p ≈ˢ q)
            (λ { (inl qa) → chainA p bp pa q bq qa compatible
               ; (inr qq) → ⊥*-rec (disjoint p q pa qq compatible) }) (subst ⟨_⟩♯ (reading q) hq)
             ; (inr pq) → rec¬¬ (p ≈ˢ q)
            (λ { (inl qa) → ⊥*-rec (disjoint q p qa pq (compatible-sym p q compatible))
               ; (inr qq) → chainQ p bp pq q bq qq compatible }) (subst ⟨_⟩♯ (reading q) hq) })
          (subst ⟨_⟩♯ (reading p) hp)

        predense : ⟨ Old.predenseΔ B R extension ⟩♯
        predense q hq = byCases (Covered q) (∃̄[ p ∶ S ] (p ∈ˢ extension) ∧̃ Old.compatibleΔ B R p q)
          (λ covered → map¬¬ (λ { (a , ha , compatible) → a , extends a ha , compatible }) covered)
          λ absent → map¬¬ (λ { (a , ha , compatible) → a ,
            subst ⟨_⟩♯ (sym (reading a)) ∣ inr ha ∣¬¬ , compatible })
            (dominatesQ q (subst ⟨_⟩♯ (sym (remaining-reading q)) (hq , absent)))

      hasExtension : ⟨ ∃̄[ E ∶ S ] (A ⊆ˢ E) ∧̃ ((E ⊆ˢ B) ∧̃ Old.maximalΔ B R E) ⟩♯
      hasExtension = map¬¬ (λ { (Q , bounded , chain , dense) → OnAntichain.extension Q bounded chain dense ,
        OnAntichain.extends Q bounded chain dense , OnAntichain.bounded Q bounded chain dense ,
        OnAntichain.antichain Q bounded chain dense , OnAntichain.predense Q bounded chain dense })
        (hasAntichain remaining remaining-bounded)

    maximal-extension : (A : S) → ⟨ A ⊆ˢ B ⟩♯ → ⟨ Old.antichainΔ B R A ⟩♯
      → ⟨ ∃̄[ E ∶ S ] (A ⊆ˢ E) ∧̃ ((E ⊆ˢ B) ∧̃ Old.maximalΔ B R E) ⟩♯
    maximal-extension = Above.hasExtension
