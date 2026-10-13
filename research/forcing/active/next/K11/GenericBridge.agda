{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯; isSheaf; ⟨_⟩♯ )
open import FOL.ZFStructure using ( ZFStructure )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; rec¬¬; ∣_∣¬¬; map¬¬ )

module K11.GenericBridge {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) (describesHost : isSheaf (ℓ-suc ℓ) (ZFStructure.S 𝒮))
  (enumeration : ℕ → ZFStructure.S 𝒮)
  (covers : (x : ZFStructure.S 𝒮) → ⟨ ¬¬♯ (Σ[ n ∶ ℕ ] (enumeration n ≡ x)) ⟩♯) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Positive; GlobalDense; Generic )
import Forcing.Generic
import Forcing.Definability
import K11.CountablePoset

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithSeparation
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))) where

  module PositiveSets = Forcing.Generic.WithSeparation 𝒮 separate using ( positiveCarrier-reading; positiveCarrier )

  module AtOrder (B R z : S) (order : ConditionOrder B R z)
    (base : S) (base-positive : ⟨ Positive B z base ⟩♯) where

    carrier : S
    carrier = PositiveSets.positiveCarrier B z

    carrier-reading : (p : S) → (p ∈ˢ carrier) ≡ Positive B z p
    carrier-reading = PositiveSets.positiveCarrier-reading B z

    module Poset = K11.CountablePoset 𝒮 describesHost enumeration covers carrier using ( Condition; module WithOrder )

    condition-order : Poset.Condition → Poset.Condition → Ω♯ (ℓ-suc ℓ)
    condition-order p q = Entry (fst p) (fst q) R

    reflexive : (p : Poset.Condition) → ⟨ condition-order p p ⟩♯
    reflexive p = ConditionOrder.reflexive order (fst p)
      (fst (subst ⟨_⟩♯ (carrier-reading (fst p)) (snd p)))

    transitive : (p q r : Poset.Condition) → ⟨ condition-order p q ⟩♯
      → ⟨ condition-order q r ⟩♯ → ⟨ condition-order p r ⟩♯
    transitive p q r = ConditionOrder.transitive order (fst p) (fst q) (fst r)
      (fst (subst ⟨_⟩♯ (carrier-reading (fst p)) (snd p)))
      (fst (subst ⟨_⟩♯ (carrier-reading (fst q)) (snd q)))
      (fst (subst ⟨_⟩♯ (carrier-reading (fst r)) (snd r)))

    base-condition : Poset.Condition
    base-condition = base , subst ⟨_⟩♯ (sym (carrier-reading base)) base-positive

    module Chain = Poset.WithOrder condition-order reflexive transitive base-condition using ( directed; generic; inhabited; meets; upward )

    abstract
      filter : S → Ω♯ (ℓ-suc ℓ)
      filter p = ∃̄[ hp ∶ ⟨ p ∈ˢ carrier ⟩♯ ] Chain.generic (p , hp)

      filter-reading : (p : S) → filter p ≡ (∃̄[ hp ∶ ⟨ p ∈ˢ carrier ⟩♯ ] Chain.generic (p , hp))
      filter-reading p = Ω♯≡ (λ h → h) (λ h → h)

      proper : (p : S) → ⟨ filter p ⟩♯ → ⟨ Positive B z p ⟩♯
      proper p = rec¬¬ (Positive B z p)
        (λ { (hp , hg) → subst ⟨_⟩♯ (carrier-reading p) hp })

      inhabited : ⟨ ∃̄[ p ∶ S ] filter p ⟩♯
      inhabited = map¬¬ (λ { (p , hp) → fst p , ∣ snd p , hp ∣¬¬ }) Chain.inhabited

      upward : (p q : S) → ⟨ filter p ⟩♯ → ⟨ Positive B z q ⟩♯ → ⟨ Entry p q R ⟩♯ → ⟨ filter q ⟩♯
      upward p q hp hq hpq = map¬¬ (λ { (hp , hg) → hq′ , Chain.upward (p , hp) (q , hq′) hg hpq }) hp
        where
        hq′ : ⟨ q ∈ˢ carrier ⟩♯
        hq′ = subst ⟨_⟩♯ (sym (carrier-reading q)) hq

      below : (p q : Poset.Condition) → ⟨ condition-order p q ⟩♯ → ⟨ Below B R z (fst p) (fst q) ⟩♯
      below p q h = fst positive , snd positive , h
        where
        positive : ⟨ Positive B z (fst p) ⟩♯
        positive = subst ⟨_⟩♯ (carrier-reading (fst p)) (snd p)

      directed : (p q : S) → ⟨ filter p ⟩♯ → ⟨ filter q ⟩♯
        → ⟨ ∃̄[ r ∶ S ] filter r ∧̃ (Below B R z r p ∧̃ Below B R z r q) ⟩♯
      directed p q hp hq = rec¬¬ Target
        (λ { (hp , hg) → rec¬¬ Target
          (λ { (hq , hk) → map¬¬ (λ { (r , hr , hrp , hrq) → fst r , ∣ snd r , hr ∣¬¬ ,
            below r (p , hp) hrp , below r (q , hq) hrq }) (Chain.directed (p , hp) (q , hq) hg hk) }) hq }) hp
        where
        Target : Ω♯ (ℓ-suc ℓ)
        Target = ∃̄[ r ∶ S ] filter r ∧̃ (Below B R z r p ∧̃ Below B R z r q)

      meets : (D : S) → ⟨ GlobalDense B R z D ⟩♯ → ⟨ ∃̄[ p ∶ S ] filter p ∧̃ (p ∈ˢ D) ⟩♯
      meets D dense = map¬¬ (λ { (p , hp , hD) → fst p , ∣ snd p , hp ∣¬¬ , hD })
        (Chain.meets D (λ p → map¬¬ (λ { (q , hq , hD) →
          (q , subst ⟨_⟩♯ (sym (carrier-reading q)) (fst hq , fst (snd hq))) , snd (snd hq) , hD })
          (dense (fst p) (subst ⟨_⟩♯ (carrier-reading (fst p)) (snd p)))))

      generic : Generic B R z filter
      generic = record
        { filter = record
          { inhabited = inhabited
          ; proper = proper
          ; upward = upward
          ; directed = directed
          }
        ; meets = meets
        }

    module Definitions = Forcing.Definability.AtOrder 𝒮 B R z order using ( module WithSeparation )
    module Sets = Definitions.WithSeparation separate using ( module AtGeneric )
    module Truth = Sets.AtGeneric filter generic using ( generic-conjunction; generic-decide; generic-dense; generic-negative; generic-pick )

    open Truth public using ( generic-pick; generic-decide; generic-negative; generic-dense; generic-conjunction )
