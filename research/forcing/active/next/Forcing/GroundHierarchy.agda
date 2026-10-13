{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.GroundHierarchy {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; Pair; Singleton; entryAt; unary; unary-reading )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive; ordinalAt; module WithConstants )
open import Forcing.Transitivity 𝒮 using ( Transitive )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC; ModelsZF )
open import Forcing.RecursionSyntax 𝒮 using ( Domain; Result; Graph; Coverage; Compatible; Operator; graphAt; graph-reading )
open import Forcing.OrderTypeSyntax 𝒮 using ( coverageAt )
open import Forcing.Infinity 𝒮 using ( Successor; successorAt; successor-reading )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryNaturals
import Forcing.BoundedRecursion
import Forcing.BoundedInduction
import Forcing.GraphOperations
import Forcing.PairProperties
import Forcing.ProductBounds
import Forcing.OrdinaryInduction
open import Forcing.Extraction 𝒮 using ( rec≡; DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; byCases; rec¬¬; ∣_∣¬¬; map¬¬; bind¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
private module OrdinalReading = WithConstants S id using ( ordinal-reading )

Layer : S → S → S → Ω♯ (ℓ-suc ℓ)
Layer F x z = ∃̄[ β ∶ S ] (β ∈ˢ x) ∧̃ (∃̄[ s ∶ S ] Entry β s F ∧̃ (z ⊆ˢ s))

CumulativeStep : S → S → S → Ω♯ (ℓ-suc ℓ)
CumulativeStep F x t = ∀̃[ z ∶ S ] ((z ∈ˢ t) ⇒̃ Layer F x z) ∧̃ (Layer F x z ⇒̃ (z ∈ˢ t))

private
  one : ∀ {n} → Fin (2 + n)
  one = suc zero
  two : ∀ {n} → Fin (3 + n)
  two = suc one
  three : ∀ {n} → Fin (4 + n)
  three = suc two

  levelAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
  levelAt F x z = ∃̇∈ (var x) (∃̇ (entryAt one zero (suc (suc F))
    ∧̇ ∀̇∈ (var (suc (suc z))) (var zero ∈̇ var one)))

  levelSchema : Formula S 3
  levelSchema = levelAt one two zero

  valueSchema : Formula S 3
  valueSchema = ∃̇∈ (var two) (entryAt zero one two)

cumulativeStep : Formula S 3
cumulativeStep = ∀̇ (((var zero ∈̇ var one) ⇒̇ levelAt three two zero)
  ∧̇ (levelAt three two zero ⇒̇ (var zero ∈̇ var one)))

cumulative-step-reading : (F x t : S) → Result cumulativeStep F x t ≡ CumulativeStep F x t
cumulative-step-reading F x t = Ω♯≡ (λ h → h) (λ h → h)

VStage : S → S → Ω♯ (ℓ-suc ℓ)
VStage β v = ∃̄[ D ∶ S ] ∃̄[ G ∶ S ] Successor β D ∧̃ ((Graph D cumulativeStep G ∧̃ Coverage G D) ∧̃ Entry β v G)

private
  four : ∀ {n} → Fin (5 + n)
  four = suc three

  agreeSchema : Formula S 3
  agreeSchema = ∀̇ (∀̇ (entryAt two one three ⇒̇ (entryAt two zero four ⇒̇ (var one ≐ var zero))))


vstageAt : ∀ {n} → Fin n → Fin n → Formula S n
vstageAt β v = ∃̇ (∃̇ (successorAt (suc (suc β)) one ∧̇ ((graphAt one cumulativeStep zero ∧̇ coverageAt zero one)
  ∧̇ entryAt (suc (suc β)) (suc (suc v)) zero)))

vstage-reading : ∀ {n} (β v : Fin n) (γ : Vec S n) → (γ ⊨ vstageAt β v) ≡ VStage (lookup β γ) (lookup v γ)
vstage-reading β v γ = cong (λ P → ∃̄[ D ∶ S ] ∃̄[ G ∶ S ] P D G) (funExt (λ D → funExt (λ G →
  cong₂ _∧̃_ (successor-reading (suc (suc β)) one (G ∷ D ∷ γ))
    (cong (_∧̃ Entry (lookup β γ) (lookup v γ) G)
      (cong (_∧̃ Coverage G D) (graph-reading one cumulativeStep zero (G ∷ D ∷ γ)))))))
module FromTheory
  (equality-reflects : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (equality-realizes : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 equality-reflects models describes using ( extensional; hasPair; hasPower; hasSeparation; hasUnion; hasCollection )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( range; range-reading; entry-range; union; union-reading )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 equality-reflects equality-realizes models describes using ( member-ordinal; trichotomy; successor-ordinal; union-ordinal; proper-subset-member )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 equality-reflects equality-realizes models describes using ( successor; successor-spec; successor-law; successor-unique )
  private module Induction = Forcing.BoundedInduction.FromTheory 𝒮 equality-reflects models describes using ( formula-induction )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 equality-reflects equality-realizes using ( module WithPairing )
  private module Products = Forcing.ProductBounds.FromTheory 𝒮 equality-reflects equality-realizes models describes using ( cartesian; cartesian-reading )
  private module Inductions = Forcing.OrdinaryInduction.FromTheory 𝒮 equality-reflects equality-realizes models describes using ( membership-induction )
  open Naturals using ( successor )

  private
    absurd : {A : Type ℓ} → ⟨ ⊥̃ {ℓ} ⟩♯ → A
    absurd = ⊥*-rec

    values : S → S → S
    values F x = ℩ (Sets.hasSeparation (Graphs.range F) (unary valueSchema (F ∷ x ∷ [])))

    values-spec : (F x s : S) → ⟨ s ∈ˢ values F x ⟩♯ → ⟨ ∃̄[ β ∶ S ] (β ∈ˢ x) ∧̃ Entry β s F ⟩♯
    values-spec F x s hs = subst ⟨_⟩♯ (unary-reading valueSchema (F ∷ x ∷ []) s)
      (snd (subst ⟨_⟩♯ (℩-spec (Sets.hasSeparation (Graphs.range F) (unary valueSchema (F ∷ x ∷ []))) s) hs))

    values-in : (F x β s : S) → ⟨ β ∈ˢ x ⟩♯ → ⟨ Entry β s F ⟩♯ → ⟨ s ∈ˢ values F x ⟩♯
    values-in F x β s hβ entry = subst ⟨_⟩♯ (sym (℩-spec (Sets.hasSeparation (Graphs.range F) (unary valueSchema (F ∷ x ∷ []))) s))
      (Graphs.entry-range F β s entry , subst ⟨_⟩♯ (sym (unary-reading valueSchema (F ∷ x ∷ []) s)) ∣ β , hβ , entry ∣¬¬)

    next : S → S → S
    next F x = ℩ (Sets.hasSeparation (℩ (Sets.hasPower (Graphs.union (values F x)))) (unary levelSchema (F ∷ x ∷ [])))

    next-spec : (F x : S) → ⟨ CumulativeStep F x (next F x) ⟩♯
    next-spec F x z = forward , backward
      where
      U = Graphs.union (values F x)
      P = ℩ (Sets.hasPower U)
      supplier = Sets.hasSeparation P (unary levelSchema (F ∷ x ∷ []))
      reading : (z ∈ˢ next F x) ≡ ((z ∈ˢ P) ∧̃ Layer F x z)
      reading = ℩-spec supplier z ∙ cong ((z ∈ˢ P) ∧̃_) (unary-reading levelSchema (F ∷ x ∷ []) z)
      forward : ⟨ z ∈ˢ next F x ⟩♯ → ⟨ Layer F x z ⟩♯
      forward hz = snd (subst ⟨_⟩♯ reading hz)
      backward : ⟨ Layer F x z ⟩♯ → ⟨ z ∈ˢ next F x ⟩♯
      backward level = subst ⟨_⟩♯ (sym reading)
        (subst ⟨_⟩♯ (sym (℩-spec (Sets.hasPower U) z)) inside , level)
        where
        inside : ⟨ z ⊆ˢ U ⟩♯
        inside y hy = rec¬¬ (y ∈ˢ U)
          (λ { (β , hβ , rest) → rec¬¬ (y ∈ˢ U)
            (λ { (s , entry , sub) → subst ⟨_⟩♯ (sym (Graphs.union-reading (values F x) y))
              ∣ s , values-in F x β s hβ entry , sub y hy ∣¬¬ }) rest })
          level

    level-transfer : (F G x z : S) → ⟨ Domain G x ⟩♯ → ⟨ Compatible F G x ⟩♯ → ⟨ Layer F x z ⟩♯ → ⟨ Layer G x z ⟩♯
    level-transfer F G x z domain agrees = rec¬¬ (Layer G x z)
      (λ { (β , hβ , rest) → rec¬¬ (Layer G x z)
        (λ { (s , entry , sub) → map¬¬ (λ { (t , found) → β , hβ , ∣ t , found ,
          subst (λ w → ⟨ z ⊆ˢ w ⟩♯) (equality-reflects s t (agrees β hβ s t (entry , found))) sub ∣¬¬ })
          (domain β hβ) }) rest })

  cumulative-operator : (D : S) → Operator D cumulativeStep
  cumulative-operator D = record
    { total = λ F x hx domain → ∣ next F x , next-spec F x ∣¬¬
    ; relocate = λ F G x t hx domainF domainG agrees result → λ z →
        (λ hz → level-transfer F G x z domainG agrees (fst (result z) hz)) ,
        (λ level → snd (result z) (level-transfer G F x z domainF
          (λ y hy s r (hs , hr) → equality-realizes s r
            (sym (equality-reflects r s (agrees y hy r s (hr , hs))))) level))
    ; functional = λ F x s t hx domain hs ht → equality-realizes s t (Sets.extensional
        (λ z → Ω♯≡ (λ hz → snd (ht z) (fst (hs z) hz))
          (λ hz → snd (hs z) (fst (ht z) hz))))
    }

  module OnOrdinal (θ : S) (ordinal : ⟨ Ordinal θ ⟩♯) where

    module Recursion = Forcing.BoundedRecursion.FromTheory 𝒮 equality-reflects equality-realizes
      models describes θ (ordinal-transitive θ ordinal)
      cumulativeStep (cumulative-operator θ) using ( complete; graph-domain; unique )

    Stages : S → Ω♯ (ℓ-suc ℓ)
    Stages F = Graph θ cumulativeStep F ∧̃ Coverage F θ

    module AtStages (F : S) (stages : ⟨ Stages F ⟩♯) where

      private
        graph = fst stages
        coverage = snd stages

      stage : (β s : S) → ⟨ Entry β s F ⟩♯ → ⟨ CumulativeStep F β s ⟩♯
      stage β s entry = snd (snd graph β s entry)

      in-stage : (β s z : S) → ⟨ Entry β s F ⟩♯ → ⟨ Layer F β z ⟩♯ → ⟨ z ∈ˢ s ⟩♯
      in-stage β s z entry = snd (stage β s entry z)

      out-stage : (β s z : S) → ⟨ Entry β s F ⟩♯ → ⟨ z ∈ˢ s ⟩♯ → ⟨ Layer F β z ⟩♯
      out-stage β s z entry = fst (stage β s entry z)

      domain : (β s : S) → ⟨ Entry β s F ⟩♯ → ⟨ β ∈ˢ θ ⟩♯
      domain β s entry = Recursion.graph-domain F β s graph entry

      functional : (β s t : S) → ⟨ Entry β s F ⟩♯ → ⟨ Entry β t F ⟩♯ → s ≡ t
      functional β s t es et = Recursion.unique β s t ∣ F , graph , es ∣¬¬ ∣ F , graph , et ∣¬¬

      below : (γ β t z : S) → ⟨ γ ∈ˢ β ⟩♯ → ⟨ Entry β t F ⟩♯ → (s : S) → ⟨ Entry γ s F ⟩♯ → ⟨ z ⊆ˢ s ⟩♯ → ⟨ z ∈ˢ t ⟩♯
      below γ β t z hγ et s es sub = in-stage β t z et ∣ γ , hγ , ∣ s , es , sub ∣¬¬ ∣¬¬

      transitive : (β s : S) → ⟨ Entry β s F ⟩♯ → ⟨ Transitive s ⟩♯
      transitive β s entry z hz y hy = rec¬¬ (y ∈ˢ s)
        (λ { (γ , hγ , rest) → rec¬¬ (y ∈ˢ s)
          (λ { (t , et , sub) → rec¬¬ (y ∈ˢ s)
            (λ { (γ′ , hγ′ , rest′) → rec¬¬ (y ∈ˢ s)
              (λ { (t′ , et′ , sub′) → below γ′ β s y
                (ordinal-transitive β (Ordinals.member-ordinal θ β ordinal (domain β s entry)) γ hγ γ′ hγ′)
                entry t′ et′ sub′ })
              rest′ })
            (out-stage γ t y et (sub y hy)) })
          rest })
        (out-stage β s z entry hz)

      monotone : (γ β s t : S) → ⟨ γ ∈ˢ β ⟩♯ → ⟨ Entry γ s F ⟩♯ → ⟨ Entry β t F ⟩♯ → ⟨ s ⊆ˢ t ⟩♯
      monotone γ β s t hγ es et z hz = rec¬¬ (z ∈ˢ t)
        (λ { (γ′ , hγ′ , rest) → rec¬¬ (z ∈ˢ t)
          (λ { (s′ , es′ , sub) → below γ′ β t z
            (ordinal-transitive β (Ordinals.member-ordinal θ β ordinal (domain β t et)) γ hγ γ′ hγ′)
            et s′ es′ sub })
          rest })
        (out-stage γ s z es hz)

      value : (β : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ ∃̄[ s ∶ S ] Entry β s F ⟩♯
      value = coverage

      private
        ordinalSchema : Formula S 2
        ordinalSchema = ∀̇ (entryAt one zero two ⇒̇ ∀̇∈ (var one) (var zero ∈̇ var one))

        ordinal-reading : (β : S) → ((β ∷ []) ⊨ unary ordinalSchema (F ∷ []))
          ≡ (∀̃[ s ∶ S ] Entry β s F ⇒̃ (β ⊆ˢ s))
        ordinal-reading β = unary-reading ordinalSchema (F ∷ []) β

      ordinal-stage : (β s : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ Entry β s F ⟩♯ → ⟨ β ⊆ˢ s ⟩♯
      ordinal-stage β s hβ = subst ⟨_⟩♯ (ordinal-reading β)
        (Induction.formula-induction θ (ordinal-transitive θ ordinal) (unary ordinalSchema (F ∷ []))
          (λ β hβ ih → subst ⟨_⟩♯ (sym (ordinal-reading β))
            (λ s es γ hγ → rec¬¬ (γ ∈ˢ s)
              (λ { (t , et) → below γ β s γ hγ es t et
                (subst ⟨_⟩♯ (ordinal-reading γ) (ih γ hγ) t et) })
              (value γ (ordinal-transitive θ ordinal β hβ γ hγ))))
          β hβ) s

    module AtLimit (F : S) (stages : ⟨ Stages F ⟩♯)
      (limit : (β : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ successor β ∈ˢ θ ⟩♯) where

      open AtStages F stages

      InV : S → Ω♯ (ℓ-suc ℓ)
      InV z = ∃̄[ β ∶ S ] (β ∈ˢ θ) ∧̃ (∃̄[ s ∶ S ] Entry β s F ∧̃ (z ⊆ˢ s))

      private
        successor-in : (β : S) → ⟨ β ∈ˢ successor β ⟩♯
        successor-in β = subst ⟨_⟩♯ (sym (Naturals.successor-spec β β)) ∣ inr (equality-realizes β β refl) ∣¬¬

      raise : (β s z : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ Entry β s F ⟩♯ → ⟨ z ⊆ˢ s ⟩♯
        → ⟨ ∃̄[ t ∶ S ] Entry (successor β) t F ∧̃ (z ∈ˢ t) ⟩♯
      raise β s z hβ es sub = map¬¬ (λ { (t , et) → t , et , below β (successor β) t z (successor-in β) et s es sub })
        (value (successor β) (limit β hβ))

      element : (z y : S) → ⟨ InV z ⟩♯ → ⟨ y ∈ˢ z ⟩♯ → ⟨ InV y ⟩♯
      element z y inside hy = rec¬¬ (InV y)
        (λ { (β , hβ , rest) → rec¬¬ (InV y)
          (λ { (s , es , sub) → rec¬¬ (InV y)
            (λ { (γ , hγ , rest′) → map¬¬ (λ { (t , et , sub′) → γ ,
              ordinal-transitive θ ordinal β hβ γ hγ , ∣ t , et , sub′ ∣¬¬ }) rest′ })
            (out-stage β s y es (sub y hy)) })
          rest })
        inside

      subset : (z y : S) → ⟨ InV z ⟩♯ → ⟨ y ⊆ˢ z ⟩♯ → ⟨ InV y ⟩♯
      subset z y inside sub = map¬¬ (λ { (β , hβ , rest) → β , hβ ,
        map¬¬ (λ { (s , es , sub′) → s , es , (λ w hw → sub′ w (sub w hw)) }) rest }) inside

      ordinal-in : (β : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ InV β ⟩♯
      ordinal-in β hβ = map¬¬ (λ { (s , es) → β , hβ , ∣ s , es , ordinal-stage β s hβ es ∣¬¬ }) (value β hβ)

      Joint : S → S → Ω♯ (ℓ-suc ℓ)
      Joint a b = ∃̄[ β ∶ S ] (β ∈ˢ θ) ∧̃ (∃̄[ t ∶ S ] Entry β t F ∧̃ ((a ∈ˢ t) ∧̃ (b ∈ˢ t)))

      join : (a b : S) → ⟨ InV a ⟩♯ → ⟨ InV b ⟩♯ → ⟨ Joint a b ⟩♯
      join a b ha hb = rec¬¬ (Joint a b)
        (λ { (β , hβ , rest) → rec¬¬ (Joint a b)
          (λ { (s , es , sa) → rec¬¬ (Joint a b)
            (λ { (γ , hγ , rest′) → rec¬¬ (Joint a b)
              (λ { (s′ , es′ , sb) → combine β γ hβ hγ s s′ es es′ sa sb }) rest′ })
            hb })
          rest })
        ha
        where
        combine : (β γ : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ γ ∈ˢ θ ⟩♯ → (s s′ : S) → ⟨ Entry β s F ⟩♯ → ⟨ Entry γ s′ F ⟩♯
          → ⟨ a ⊆ˢ s ⟩♯ → ⟨ b ⊆ˢ s′ ⟩♯ → ⟨ Joint a b ⟩♯
        combine β γ hβ hγ s s′ es es′ sa sb = rec¬¬ (Joint a b)
          (λ { (inl same) → map¬¬ (λ { (t , et , at) → successor β , limit β hβ , ∣ t , et , at ,
                 below γ (successor β) t b (subst (λ w → ⟨ w ∈ˢ successor β ⟩♯) (equality-reflects β γ same) (successor-in β)) et s′ es′ sb ∣¬¬ })
                 (raise β s a hβ es sa)
             ; (inr (inl less)) → map¬¬ (λ { (t , et , bt) → successor γ , limit γ hγ , ∣ t , et ,
                 below β (successor γ) t a (subst ⟨_⟩♯ (sym (Naturals.successor-spec γ β)) ∣ inl less ∣¬¬) et s es sa , bt ∣¬¬ })
                 (raise γ s′ b hγ es′ sb)
             ; (inr (inr more)) → map¬¬ (λ { (t , et , at) → successor β , limit β hβ , ∣ t , et , at ,
                 below γ (successor β) t b (subst ⟨_⟩♯ (sym (Naturals.successor-spec β γ)) ∣ inl more ∣¬¬) et s′ es′ sb ∣¬¬ })
                 (raise β s a hβ es sa) })
          (rec¬¬ (¬¬♯ _) (λ { (inl e) → ∣ inl e ∣¬¬ ; (inr r) → map¬¬ inr r })
            (Ordinals.trichotomy β γ (Ordinals.member-ordinal θ β ordinal hβ) (Ordinals.member-ordinal θ γ ordinal hγ)))

      pair-in : (a b p : S) → ⟨ InV a ⟩♯ → ⟨ InV b ⟩♯ → ⟨ KPair p a b ⟩♯ → ⟨ InV p ⟩♯
      pair-in a b p ha hb (_ , _ , only) = rec¬¬ (InV p)
        (λ { (β , hβ , rest) → rec¬¬ (InV p)
          (λ { (t , et , at , bt) → map¬¬ (λ { (t′ , et′) → successor β , limit β hβ , ∣ t′ , et′ ,
            (λ w hw → below β (successor β) t′ w (successor-in β) et′ t et (inside t at bt w hw)) ∣¬¬ })
            (value (successor β) (limit β hβ)) })
          rest })
        (join a b ha hb)
        where
        inside : (t : S) → ⟨ a ∈ˢ t ⟩♯ → ⟨ b ∈ˢ t ⟩♯ → (w : S) → ⟨ w ∈ˢ p ⟩♯ → ⟨ w ⊆ˢ t ⟩♯
        inside t at bt w hw v hv = rec¬¬ (v ∈ˢ t)
          (λ { (inl (_ , single)) → subst (λ u → ⟨ u ∈ˢ t ⟩♯) (sym (equality-reflects v a (single v hv))) at
             ; (inr (_ , _ , pairs)) → rec¬¬ (v ∈ˢ t)
               (λ { (inl va) → subst (λ u → ⟨ u ∈ˢ t ⟩♯) (sym (equality-reflects v a va)) at
                  ; (inr vb) → subst (λ u → ⟨ u ∈ˢ t ⟩♯) (sym (equality-reflects v b vb)) bt })
               (pairs v hv) })
          (only w hw)

      pair-out : (a b p : S) → ⟨ InV p ⟩♯ → ⟨ KPair p a b ⟩♯ → ⟨ InV a ⟩♯ × ⟨ InV b ⟩♯
      pair-out a b p hp (single , pair , _) =
        rec¬¬ (InV a) (λ { (w , hw , (aw , _)) → element w a (element p w hp hw) aw }) single ,
        rec¬¬ (InV b) (λ { (w , hw , (_ , bw , _)) → element w b (element p w hp hw) bw }) pair

      entry-out : (x y G : S) → ⟨ InV G ⟩♯ → ⟨ Entry x y G ⟩♯ → ⟨ InV x ⟩♯ × ⟨ InV y ⟩♯
      entry-out x y G hG entry =
        rec¬¬ (InV x) (λ { (q , hq , pair) → fst (pair-out x y q (element G q hG hq) pair) }) entry ,
        rec¬¬ (InV y) (λ { (q , hq , pair) → snd (pair-out x y q (element G q hG hq) pair) }) entry

      pair-inside : (t a b p : S) → ⟨ a ∈ˢ t ⟩♯ → ⟨ b ∈ˢ t ⟩♯ → ⟨ KPair p a b ⟩♯ → (w : S) → ⟨ w ∈ˢ p ⟩♯ → ⟨ w ⊆ˢ t ⟩♯
      pair-inside t a b p at bt (_ , _ , only) w hw v hv = rec¬¬ (v ∈ˢ t)
        (λ { (inl (_ , single)) → subst (λ u → ⟨ u ∈ˢ t ⟩♯) (sym (equality-reflects v a (single v hv))) at
           ; (inr (_ , _ , pairs)) → rec¬¬ (v ∈ˢ t)
             (λ { (inl va) → subst (λ u → ⟨ u ∈ˢ t ⟩♯) (sym (equality-reflects v a va)) at
                ; (inr vb) → subst (λ u → ⟨ u ∈ˢ t ⟩♯) (sym (equality-reflects v b vb)) bt })
             (pairs v hv) })
        (only w hw)

      union-in : (z : S) → ⟨ InV z ⟩♯ → ⟨ InV (Graphs.union z) ⟩♯
      union-in z = map¬¬ (λ { (β , hβ , rest) → β , hβ , map¬¬ (λ { (s , es , sub) → s , es ,
        (λ y hy → rec¬¬ (y ∈ˢ s)
          (λ { (w , hw , yw) → transitive β s es w (sub w hw) y yw })
          (subst ⟨_⟩♯ (Graphs.union-reading z y) hy)) }) rest })

      cartesian-in : (X Y : S) → ⟨ InV X ⟩♯ → ⟨ InV Y ⟩♯ → ⟨ InV (Products.cartesian X Y) ⟩♯
      cartesian-in X Y hX hY = rec¬¬ (InV (Products.cartesian X Y))
        (λ { (β , hβ , rest) → rec¬¬ (InV (Products.cartesian X Y))
          (λ { (t , et , Xt , Yt) → rec¬¬ (InV (Products.cartesian X Y))
            (λ { (t₁ , et₁) → map¬¬
              (λ { (t₂ , et₂) → successor (successor β) , limit (successor β) (limit β hβ) , ∣ t₂ , et₂ ,
                (λ q hq → rec¬¬ (q ∈ˢ t₂)
                  (λ { (u , hu , rest′) → rec¬¬ (q ∈ˢ t₂)
                    (λ { (v , hv , pair) → below (successor β) (successor (successor β)) t₂ q
                      (successor-in (successor β)) et₂ t₁ et₁
                      (λ w hw → below β (successor β) t₁ w (successor-in β) et₁ t et
                        (pair-inside t u v q (transitive β t et X Xt u hu) (transitive β t et Y Yt v hv) pair w hw)) })
                    rest′ })
                  (subst ⟨_⟩♯ (Products.cartesian-reading X Y q) hq)) ∣¬¬ })
              (value (successor (successor β)) (limit (successor β) (limit β hβ))) })
            (value (successor β) (limit β hβ)) })
          rest })
        (join X Y hX hY)

      private
        pool = ℩ (Sets.hasPower (Graphs.union (Graphs.range F)))
        supplier = Sets.hasSeparation pool (unary levelSchema (F ∷ θ ∷ []))

      whole : S
      whole = ℩ supplier

      whole-reading : (z : S) → (z ∈ˢ whole) ≡ InV z
      whole-reading z = Ω♯≡
        (λ hz → subst ⟨_⟩♯ (unary-reading levelSchema (F ∷ θ ∷ []) z) (snd (subst ⟨_⟩♯ (℩-spec supplier z) hz)))
        (λ inside → subst ⟨_⟩♯ (sym (℩-spec supplier z))
          (subst ⟨_⟩♯ (sym (℩-spec (Sets.hasPower (Graphs.union (Graphs.range F))) z))
            (λ y hy → rec¬¬ (y ∈ˢ Graphs.union (Graphs.range F))
              (λ { (β , hβ , rest) → rec¬¬ (y ∈ˢ Graphs.union (Graphs.range F))
                (λ { (s , es , sub) → subst ⟨_⟩♯ (sym (Graphs.union-reading (Graphs.range F) y))
                  ∣ s , Graphs.entry-range F β s es , sub y hy ∣¬¬ }) rest })
              inside) ,
           subst ⟨_⟩♯ (sym (unary-reading levelSchema (F ∷ θ ∷ []) z)) inside))

  stages-agree : (D₁ D₂ F₁ F₂ : S) → ⟨ Ordinal D₁ ⟩♯ → ⟨ D₁ ⊆ˢ D₂ ⟩♯ → ⟨ Graph D₁ cumulativeStep F₁ ∧̃ Coverage F₁ D₁ ⟩♯ → ⟨ Graph D₂ cumulativeStep F₂ ∧̃ Coverage F₂ D₂ ⟩♯
    → (β s s′ : S) → ⟨ β ∈ˢ D₁ ⟩♯ → ⟨ Entry β s F₁ ⟩♯ → ⟨ Entry β s′ F₂ ⟩♯ → s ≡ s′
  stages-agree D₁ D₂ F₁ F₂ ord₁ sub (graph₁ , cover₁) (graph₂ , cover₂) β s s′ hβ es es′ =
    equality-reflects s s′ (subst ⟨_⟩♯ (reading β)
      (Induction.formula-induction D₁ (ordinal-transitive D₁ ord₁) (unary agreeSchema (F₁ ∷ F₂ ∷ []))
        (λ β hβ ih → subst ⟨_⟩♯ (sym (reading β)) (at β hβ (λ γ hγ → subst ⟨_⟩♯ (reading γ) (ih γ hγ)))) β hβ) s s′ es es′)
    where
    Agree : S → Ω♯ (ℓ-suc ℓ)
    Agree β = ∀̃[ s ∶ S ] ∀̃[ s′ ∶ S ] Entry β s F₁ ⇒̃ (Entry β s′ F₂ ⇒̃ (s ≈ˢ s′))
    reading : (β : S) → ((β ∷ []) ⊨ unary agreeSchema (F₁ ∷ F₂ ∷ [])) ≡ Agree β
    reading β = unary-reading agreeSchema (F₁ ∷ F₂ ∷ []) β
    layer : (G₁ G₂ T : S) (β : S) → ⟨ β ∈ˢ D₁ ⟩♯ → ⟨ Coverage G₂ T ⟩♯ → ⟨ D₁ ⊆ˢ T ⟩♯
      → ((γ t t′ : S) → ⟨ γ ∈ˢ β ⟩♯ → ⟨ Entry γ t G₁ ⟩♯ → ⟨ Entry γ t′ G₂ ⟩♯ → t ≡ t′)
      → (z : S) → ⟨ Layer G₁ β z ⟩♯ → ⟨ Layer G₂ β z ⟩♯
    layer G₁ G₂ T β hβ cover₂′ sub′ agree z = rec¬¬ (Layer G₂ β z)
      (λ { (γ , hγ , rest) → rec¬¬ (Layer G₂ β z)
        (λ { (t , et , zt) → map¬¬ (λ { (t′ , et′) → γ , hγ , ∣ t′ , et′ , subst (λ w → ⟨ z ⊆ˢ w ⟩♯) (agree γ t t′ hγ et et′) zt ∣¬¬ })
          (cover₂′ γ (sub′ γ (ordinal-transitive D₁ ord₁ β hβ γ hγ))) })
        rest })
    at : (β : S) → ⟨ β ∈ˢ D₁ ⟩♯ → ((γ : S) → ⟨ γ ∈ˢ β ⟩♯ → ⟨ Agree γ ⟩♯) → ⟨ Agree β ⟩♯
    at β hβ ih s s′ es es′ = equality-realizes s s′ (Sets.extensional (λ z → Ω♯≡
      (λ hz → snd (step₂ z) (layer F₁ F₂ D₂ β hβ cover₂ sub (λ γ t t′ hγ et et′ → equality-reflects t t′ (ih γ hγ t t′ et et′)) z (fst (step₁ z) hz)))
      (λ hz → snd (step₁ z) (layer F₂ F₁ D₁ β hβ cover₁ (λ x hx → hx) (λ γ t t′ hγ et et′ → sym (equality-reflects t′ t (ih γ hγ t′ t et′ et))) z (fst (step₂ z) hz)))))
      where
      step₁ = snd (snd graph₁ β s es)
      step₂ = snd (snd graph₂ β s′ es′)

  vstage-total : (β : S) → ⟨ Ordinal β ⟩♯ → ⟨ ∃̄[ v ∶ S ] VStage β v ⟩♯
  vstage-total β ordinal = rec¬¬ target
    (λ { (G , graph , coverage) → map¬¬ (λ { (v , ev) → v , ∣ D , ∣ G , Naturals.successor-law β , (graph , coverage) , ev ∣¬¬ ∣¬¬ })
      (coverage β (subst ⟨_⟩♯ (sym (Naturals.successor-spec β β)) ∣ inr (equality-realizes β β refl) ∣¬¬)) })
    (OnOrdinal.Recursion.complete D (Ordinals.successor-ordinal β ordinal))
    where
    target = ∃̄[ v ∶ S ] VStage β v
    D = Naturals.successor β

  vstage-unique : (β v v′ : S) → ⟨ Ordinal β ⟩♯ → ⟨ VStage β v ⟩♯ → ⟨ VStage β v′ ⟩♯ → v ≡ v′
  vstage-unique β v v′ ordinal first second = rec≡ equality-reflects equality-realizes
    (λ { (D , rest) → rec≡ equality-reflects equality-realizes
      (λ { (G , succ , stages , ev) → rec≡ equality-reflects equality-realizes
        (λ { (D′ , rest′) → rec≡ equality-reflects equality-realizes
          (λ { (G′ , succ′ , stages′ , ev′) → let
              DD′ = Naturals.successor-unique β D succ ∙ sym (Naturals.successor-unique β D′ succ′)
              ordD = subst (λ w → ⟨ Ordinal w ⟩♯) (sym (Naturals.successor-unique β D succ)) (Ordinals.successor-ordinal β ordinal)
            in stages-agree D D′ G G′ ordD (subst (λ w → ⟨ D ⊆ˢ w ⟩♯) DD′ (λ x hx → hx)) stages stages′ β v v′
              (snd (succ β) ∣ inr (equality-realizes β β refl) ∣¬¬) ev ev′ })
          rest′ })
        second })
      rest })
    first

  vstage-match : (θ F β s v : S) → ⟨ Ordinal θ ⟩♯ → ⟨ Graph θ cumulativeStep F ∧̃ Coverage F θ ⟩♯ → ⟨ β ∈ˢ θ ⟩♯ → ⟨ Entry β s F ⟩♯ → ⟨ VStage β v ⟩♯ → v ≡ s
  vstage-match θ F β s v ordinal stages hβ es = rec≡ equality-reflects equality-realizes
    (λ { (D , rest) → rec≡ equality-reflects equality-realizes
      (λ { (G , succ , stagesG , ev) → let
          ordβ = Ordinals.member-ordinal θ β ordinal hβ
          ordD = subst (λ w → ⟨ Ordinal w ⟩♯) (sym (Naturals.successor-unique β D succ)) (Ordinals.successor-ordinal β ordβ)
          sub : ⟨ D ⊆ˢ θ ⟩♯
          sub x hx = rec¬¬ (x ∈ˢ θ)
            (λ { (inl below) → ordinal-transitive θ ordinal β hβ x below
               ; (inr same) → subst (λ w → ⟨ w ∈ˢ θ ⟩♯) (sym (equality-reflects x β same)) hβ })
            (fst (succ x) hx)
        in stages-agree D θ G F ordD sub stagesG stages β v s (snd (succ β) ∣ inr (equality-realizes β β refl) ∣¬¬) ev es })
      rest })

  private
    rankedBody : Formula S 2
    rankedBody = ordinalAt zero ∧̇ ∃̇ (vstageAt (suc zero) zero ∧̇ ∀̇∈ (var (suc (suc zero))) (var zero ∈̇ var (suc zero)))

    Ranked : S → S → Ω♯ (ℓ-suc ℓ)
    Ranked y ρ = Ordinal ρ ∧̃ (∃̄[ v ∶ S ] VStage ρ v ∧̃ (y ⊆ˢ v))

    ranked-reading : (ρ y : S) → ((ρ ∷ y ∷ []) ⊨ rankedBody) ≡ Ranked y ρ
    ranked-reading ρ y = cong₂ _∧̃_ (OrdinalReading.ordinal-reading zero (ρ ∷ y ∷ []))
      (cong (λ (P : S → Ω♯ (ℓ-suc ℓ)) → ∃̄[ v ∶ S ] P v ∧̃ (y ⊆ˢ v)) (funExt λ v → vstage-reading (suc zero) zero (v ∷ ρ ∷ y ∷ [])))

    ranked-step : (x : S) → ((y : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ (y ∷ []) ⊨ ∃̇ rankedBody ⟩♯) → ⟨ (x ∷ []) ⊨ ∃̇ rankedBody ⟩♯
    ranked-step x ih = bind¬¬ (Sets.hasCollection x rankedBody ih) λ { (C , collects) → let
        O = ℩ (Sets.hasSeparation C (ordinalAt zero))
        O-spec = ℩-spec (Sets.hasSeparation C (ordinalAt zero))
        oσ = Ordinals.union-ordinal O λ ρ h → subst ⟨_⟩♯ (OrdinalReading.ordinal-reading zero (ρ ∷ [])) (snd (subst ⟨_⟩♯ (O-spec ρ) h))
        σ = Graphs.union O
        Λ = Naturals.successor σ
        oΛ = Ordinals.successor-ordinal σ oσ
        inside : (w : S) → ⟨ VStage Λ w ⟩♯ → ⟨ x ⊆ˢ w ⟩♯
        inside w hw y hy = rec¬¬ (y ∈ˢ w) (λ { (ρ , hρC , body) → let
            oρ = fst (subst ⟨_⟩♯ (ranked-reading ρ y) body)
            ρO = subst ⟨_⟩♯ (sym (O-spec ρ)) (hρC , subst ⟨_⟩♯ (sym (OrdinalReading.ordinal-reading zero (ρ ∷ []))) oρ)
            ρΛ = subst ⟨_⟩♯ (sym (Naturals.successor-spec σ ρ)) (byCases (ρ ≈ˢ σ) ((ρ ∈ˢ σ) ∨̄ (ρ ≈ˢ σ)) (λ e → ∣ inr e ∣¬¬)
              λ ne → ∣ inl (Ordinals.proper-subset-member ρ σ oρ oσ (λ z hz → subst ⟨_⟩♯ (sym (Graphs.union-reading O z)) ∣ ρ , ρO , hz ∣¬¬) ne) ∣¬¬)
          in rec¬¬ (y ∈ˢ w) (λ { (v , hv , yv) → rec¬¬ (y ∈ˢ w) (λ { (D , rest) → rec¬¬ (y ∈ˢ w) (λ { (G , succ , stages , ew) → let
              ordD = subst (λ u → ⟨ Ordinal u ⟩♯) (sym (Naturals.successor-unique Λ D succ)) (Ordinals.successor-ordinal Λ oΛ)
              ρD = snd (succ ρ) ∣ inl ρΛ ∣¬¬
            in rec¬¬ (y ∈ˢ w) (λ { (s , es) → OnOrdinal.AtStages.in-stage D ordD G stages Λ w y ew
              ∣ ρ , ρΛ , ∣ s , es , subst (λ u → ⟨ y ⊆ˢ u ⟩♯) (vstage-match D G ρ s v ordD stages ρD es hv) yv ∣¬¬ ∣¬¬ }) (snd stages ρ ρD) })
              rest }) hw }) (snd (subst ⟨_⟩♯ (ranked-reading ρ y) body)) }) (collects y hy)
      in map¬¬ (λ { (w , hw) → Λ , subst ⟨_⟩♯ (sym (ranked-reading Λ x)) (oΛ , ∣ w , hw , inside w hw ∣¬¬) }) (vstage-total Λ oΛ) }

  rank-stage : (a : S) → ⟨ ∃̄[ ρ ∶ S ] Ordinal ρ ∧̃ (∃̄[ v ∶ S ] VStage ρ v ∧̃ (a ⊆ˢ v)) ⟩♯
  rank-stage a = map¬¬ (λ { (ρ , h) → ρ , subst ⟨_⟩♯ (ranked-reading ρ a) h }) (Inductions.membership-induction (∃̇ rankedBody) ranked-step a)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
