{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.GroundHierarchy {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; Pair; Singleton; entryAt; unary; unary-reading )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.Transitivity 𝒮 using ( Transitive )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.RecursionSyntax 𝒮 using ( Domain; Result; Graph; Coverage; Compatible; Operator )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryNaturals
import Forcing.BoundedRecursion
import Forcing.BoundedInduction
import Forcing.GraphOperations
import Forcing.PairProperties
import Forcing.ProductBounds
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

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

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( range; range-reading; entry-range; union; union-reading )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( member-ordinal; trichotomy )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( successor; successor-spec )
  private module Induction = Forcing.BoundedInduction.FromZFC 𝒮 model describes using ( formula-induction )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 equality-reflects equality-realizes using ( module WithPairing )
  private module Products = Forcing.ProductBounds.FromZFC 𝒮 model describes using ( cartesian; cartesian-reading )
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
      (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes θ (ordinal-transitive θ ordinal)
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
