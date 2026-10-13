{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.IotaName {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import Base.InternalClassical using ( Unique )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import FOL.Manipulation.Renaming using ( renameFo ) renaming ( module Sat to Renaming )
open import Forcing.AxiomSyntax using ( extensionalitySentence )
open import Forcing.Extraction 𝒮 using ( DefinableDescription; describe; rec≡ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC; ModelsZF )
open import Forcing.Coding 𝒮 using ( Entry; instantiate; instantiate-reading; Fits )
open import Forcing.Names 𝒮 using ( Name; Support; SupportEntry; nameAt )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinalAt; ordinal-transitive; module WithConstants )
open import Forcing.Transitivity 𝒮 using ( Transitive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Filter; Generic; Positive; Truth )
open import Forcing.GroundHierarchy 𝒮 using ( VStage; vstageAt; vstage-reading )
import FOL.Semantics
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryNaturals
import Forcing.GroundHierarchy
import Forcing.FormulaCode
import Forcing.NameConstruction
import Forcing.Names
import Forcing.ConditionOrder
import Forcing.AtomicEquivalence
import Forcing.AtomicRegularity
import Forcing.FormulaRegularity
import Forcing.FormulaCongruence
import Forcing.ExtensionalityForcing
import Forcing.Validity
import Forcing.Point
import Forcing.Extraction
import Forcing.Truth
import Forcing.Logic
import Forcing.GenericQuotient
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; stable; rec¬¬; ∣_∣¬¬; map¬¬; bind¬¬ )

open ZFStructure 𝒮 using ( S; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
open WithConstants S id using ( ordinal-reading )

private
  top : ∀ {n} → Fin 1 → Fin (suc n)
  top zero = zero

  body : ∀ {k} → Formula (Fin k) 1 → Formula (Fin k) 2
  body ψ = (renameFo top ψ ∧̇ ∀̇ (renameFo top ψ ⇒̇ (var zero ≐ var (suc zero)))) ∧̇ (var (suc zero) ∈̇ var zero)

θ : ∀ {k} → Formula (Fin k) 1 → Formula (Fin k) 1
θ ψ = ∃̇ body ψ

module WithOperations
  (equality-reflects : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (equality-realizes : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 equality-reflects models describes using ( hasCollection; hasFoundation )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 equality-reflects equality-realizes models describes using ( member-ordinal; successor-ordinal; trichotomy )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 equality-reflects equality-realizes models describes using ( successor; successor-spec; successor-unique )
  private module Hierarchy = Forcing.GroundHierarchy.FromTheory 𝒮 equality-reflects equality-realizes models describes using ( module OnOrdinal; rank-stage; vstage-unique )
  private module Names = Forcing.Names.WithEquality 𝒮 equality-reflects equality-realizes using ( name-entry )
  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 equality-reflects equality-realizes pairing separate unite power using ( comprehend; entry-reading; name-comprehension )
  private module Equivalences = Forcing.AtomicEquivalence.WithOperations 𝒮 equality-reflects equality-realizes pairing separate unite power using ( module AtOrder )
  private module Regularities = Forcing.FormulaRegularity.WithOperations 𝒮 equality-reflects equality-realizes pairing separate unite power using ( module AtOrder )
  private module Congruences = Forcing.FormulaCongruence.WithOperations 𝒮 equality-reflects equality-realizes pairing separate unite power using ( module AtOrder )
  private module Extensionality = Forcing.ExtensionalityForcing.WithOperations 𝒮 equality-reflects equality-realizes pairing separate unite power using ( module AtOrder )
  private module Truths = Forcing.Truth.WithOperations 𝒮 equality-reflects equality-realizes pairing separate unite power using ( module AtMeets )

  vstage-transitive : (β v : S) → ⟨ Ordinal β ⟩♯ → ⟨ VStage β v ⟩♯ → ⟨ Transitive v ⟩♯
  vstage-transitive β v oβ = rec¬¬ (Transitive v) λ { (D , rest) → rec¬¬ (Transitive v)
    (λ { (G , succ , stages , ev) → Hierarchy.OnOrdinal.AtStages.transitive D
      (subst (λ w → ⟨ Ordinal w ⟩♯) (sym (Naturals.successor-unique β D succ)) (Ordinals.successor-ordinal β oβ))
      G stages β v ev }) rest }

  entry-in : (v a b t : S) → ⟨ Transitive v ⟩♯ → ⟨ t ∈ˢ v ⟩♯ → ⟨ Entry a b t ⟩♯ → ⟨ a ∈ˢ v ⟩♯
  entry-in v a b t tr ht = rec¬¬ (a ∈ˢ v) λ { (q , hq , pair) → rec¬¬ (a ∈ˢ v)
    (λ { (w , hw , single) → tr w (tr q (tr t ht q hq) w hw) a (fst single) }) (fst pair) }

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private
      module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl; below-trans )
      module Equality = Equivalences.AtOrder B R z order using ( symmetric; membership-left; membership-right; membership-entry )
      module Membership = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-dense )
      module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Name♯; Regular; module Regular )

      frameAt : ∀ {n} → Fin n → Fin n → Fin 5 → Term S n
      frameAt p a zero = var p
      frameAt p a (suc zero) = con z
      frameAt p a (suc (suc zero)) = con R
      frameAt p a (suc (suc (suc zero))) = con B
      frameAt p a (suc (suc (suc (suc zero)))) = var a

      frame-fits : ∀ {n} (p a : Fin n) (γ : Vec S n) → Fits (frameAt p a) γ (lookup p γ ∷ z ∷ R ∷ B ∷ lookup a γ ∷ [])
      frame-fits p a γ zero = refl
      frame-fits p a γ (suc zero) = refl
      frame-fits p a γ (suc (suc zero)) = refl
      frame-fits p a γ (suc (suc (suc zero))) = refl
      frame-fits p a γ (suc (suc (suc (suc zero)))) = refl

      nameSub : ∀ {n} → Fin n → Fin 2 → Term S n
      nameSub t zero = con B
      nameSub t (suc zero) = var t

      named : ∀ {n} → Fin n → Formula S n
      named t = instantiate (nameSub t) (nameAt zero (suc zero))

      named-reading : ∀ {n} (t : Fin n) (γ : Vec S n) → (γ ⊨ named t) ≡ Name B (lookup t γ)
      named-reading t γ = instantiate-reading (nameSub t) (nameAt zero (suc zero)) γ (B ∷ lookup t γ ∷ []) λ { zero → refl ; (suc zero) → refl }

    module Iota {k} (ψ : Formula (Fin k) 1) (ν : Vec Logic.Name♯ k) where

      private
        module Compiled = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z (Fin k) (λ i → fst (lookup i ν))
          using ( Forces; forceCode; code-reading; mem-reading; eq-reading; conjunction-reading; existential-reading; universal-reading; implication-reading; forces-rename )
        module Regularity = Regularities.AtOrder.WithConstants B R z order (Fin k) (λ i → fst (lookup i ν)) (λ i → snd (lookup i ν)) using ( regular )
        module Congruence = Congruences.AtOrder.WithConstants B R z order (Fin k) (λ i → fst (lookup i ν)) (λ i → snd (lookup i ν)) using ( forces-congr-below )
        open Compiled using ( Forces )

      opaque
        forceAt : ∀ {n} → Formula (Fin k) 1 → Fin n → Fin n → Formula S n
        forceAt φ p a = instantiate (frameAt p a) (Compiled.forceCode φ)

      opaque
        unfolding forceAt
        force-reading : ∀ {n} (φ : Formula (Fin k) 1) (p a : Fin n) (γ : Vec S n)
                      → (γ ⊨ forceAt φ p a) ≡ Forces φ (lookup a γ ∷ []) (lookup p γ)
        force-reading φ p a γ = instantiate-reading (frameAt p a) (Compiled.forceCode φ) γ _ (frame-fits p a γ)
          ∙ Compiled.code-reading φ (lookup a γ ∷ []) (lookup p γ)

      private
        Wit : S → S → Ω♯ (ℓ-suc ℓ)
        Wit r y = Name B y ∧̃ Forces ψ (y ∷ []) r

        wit : ∀ {n} → Fin n → Fin n → Formula S n
        wit r y = named y ∧̇ forceAt ψ r y

        wit-reading : ∀ {n} (r y : Fin n) (γ : Vec S n) → (γ ⊨ wit r y) ≡ Wit (lookup r γ) (lookup y γ)
        wit-reading r y γ = cong₂ _∧̃_ (named-reading y γ) (force-reading ψ r y γ)

        domainFormula : Formula S 1
        domainFormula = ∃̇ wit (suc zero) zero

        Dom : S
        Dom = ℩ (separate B domainFormula)

        Cov : S → Ω♯ (ℓ-suc ℓ)
        Cov v = ∀̃[ r ∶ S ] (r ∈ˢ Dom) ⇒̃ (∃̄[ y ∶ S ] (y ∈ˢ v) ∧̃ Wit r y)

        cov : ∀ {n} → Fin n → Formula S n
        cov u = ∀̇∈ (con Dom) (∃̇∈ (var (suc u)) (wit (suc zero) zero))

        cov-reading : ∀ {n} (u : Fin n) (γ : Vec S n) → (γ ⊨ cov u) ≡ Cov (lookup u γ)
        cov-reading u γ = cong (λ (P : S → S → Ω♯ (ℓ-suc ℓ)) → ∀̃[ r ∶ S ] (r ∈ˢ Dom) ⇒̃ (∃̄[ y ∶ S ] (y ∈ˢ lookup u γ) ∧̃ P r y))
          (funExt λ r → funExt λ y → wit-reading (suc zero) zero (y ∷ r ∷ γ))

        Good : S → Ω♯ (ℓ-suc ℓ)
        Good β = ∃̄[ v ∶ S ] VStage β v ∧̃ Cov v

        goodAt : ∀ {n} → Fin n → Formula S n
        goodAt β = ∃̇ (vstageAt (suc β) zero ∧̇ cov zero)

        good-reading : ∀ {n} (β : Fin n) (γ : Vec S n) → (γ ⊨ goodAt β) ≡ Good (lookup β γ)
        good-reading β γ = cong (λ (P : S → Ω♯ (ℓ-suc ℓ)) → ∃̄[ v ∶ S ] P v)
          (funExt λ v → cong₂ _∧̃_ (vstage-reading (suc β) zero (v ∷ γ)) (cov-reading zero (v ∷ γ)))

        LeastStage : S → Ω♯ (ℓ-suc ℓ)
        LeastStage v = ∃̄[ m ∶ S ] Ordinal m ∧̃ ((VStage m v ∧̃ Cov v) ∧̃ (∀̃[ β ∶ S ] (β ∈ˢ m) ⇒̃ (Good β ⇒̃ ⊥̃)))

        leastFormula : Formula S 1
        leastFormula = ∃̇ (ordinalAt zero ∧̇ ((vstageAt zero (suc zero) ∧̇ cov (suc zero)) ∧̇ ∀̇∈ (var zero) (goodAt zero ⇒̇ ⊥̇)))

        least-reading : (v : S) → ((v ∷ []) ⊨ leastFormula) ≡ LeastStage v
        least-reading v = cong (λ (P : S → Ω♯ (ℓ-suc ℓ)) → ∃̄[ m ∶ S ] P m) (funExt λ m →
          cong₂ _∧̃_ (ordinal-reading zero (m ∷ v ∷ []))
            (cong₂ _∧̃_ (cong₂ _∧̃_ (vstage-reading zero (suc zero) (m ∷ v ∷ [])) (cov-reading (suc zero) (m ∷ v ∷ [])))
              (cong (λ (G : S → Ω♯ (ℓ-suc ℓ)) → ∀̃[ β ∶ S ] (β ∈ˢ m) ⇒̃ (G β ⇒̃ ⊥̃))
                (funExt λ β → good-reading zero (β ∷ m ∷ v ∷ [])))))

        good-exists : ⟨ ∃̄[ ρ ∶ S ] Ordinal ρ ∧̃ Good ρ ⟩♯
        good-exists = bind¬¬ (Sets.hasCollection Dom (wit (suc zero) zero)
            (λ r hr → snd (subst ⟨_⟩♯ (℩-spec (separate B domainFormula) r) hr)))
          λ { (C , collects) → map¬¬ (λ { (ρ , oρ , rest) → ρ , oρ , map¬¬ (λ { (v , sv , sub) → v , sv ,
            λ r hr → map¬¬ (λ { (y , hy , w) → y , sub y hy , subst ⟨_⟩♯ (wit-reading (suc zero) zero (y ∷ r ∷ [])) w })
              (collects r hr) }) rest }) (Hierarchy.rank-stage C) }

        least-exists : ⟨ ∃̄[ v ∶ S ] LeastStage v ⟩♯
        least-exists = bind¬¬ good-exists λ { (ρ , oρ , gρ) → let
            Λ = Naturals.successor ρ
            oΛ = Ordinals.successor-ordinal ρ oρ
            X = ℩ (separate Λ (goodAt zero))
            into : (β : S) → ⟨ β ∈ˢ Λ ⟩♯ → ⟨ Good β ⟩♯ → ⟨ β ∈ˢ X ⟩♯
            into β hβ gβ = subst ⟨_⟩♯ (sym (℩-spec (separate Λ (goodAt zero)) β))
              (hβ , subst ⟨_⟩♯ (sym (good-reading zero (β ∷ []))) gβ)
          in bind¬¬ (Sets.hasFoundation X ∣ ρ , into ρ (subst ⟨_⟩♯ (sym (Naturals.successor-spec ρ ρ))
              ∣ inr (equality-realizes ρ ρ refl) ∣¬¬) gρ ∣¬¬)
            λ { (m , hm , minimal) → let
                out = subst ⟨_⟩♯ (℩-spec (separate Λ (goodAt zero)) m) hm
                mΛ = fst out
              in map¬¬ (λ { (v , sv , cv) → v , ∣ m , Ordinals.member-ordinal Λ m oΛ mΛ , (sv , cv) ,
                  (λ β hβ gβ → minimal β (into β (ordinal-transitive Λ oΛ m mΛ β hβ) gβ) hβ) ∣¬¬ })
                (subst ⟨_⟩♯ (good-reading zero (m ∷ [])) (snd out)) } }

        least-unique : (v v′ : S) → ⟨ LeastStage v ⟩♯ → ⟨ LeastStage v′ ⟩♯ → v ≡ v′
        least-unique v v′ h h′ = rec≡ equality-reflects equality-realizes (λ { (m , om , (sv , cv) , mm) →
          rec≡ equality-reflects equality-realizes (λ { (m′ , om′ , (sv′ , cv′) , mm′) →
            rec≡ equality-reflects equality-realizes
              (λ { (inl e) → Hierarchy.vstage-unique m v v′ om sv (subst (λ w → ⟨ VStage w v′ ⟩♯) (sym (equality-reflects m m′ e)) sv′)
                 ; (inr r) → rec≡ equality-reflects equality-realizes
                   (λ { (inl less) → ⊥*-rec (mm′ m less ∣ v , sv , cv ∣¬¬)
                      ; (inr more) → ⊥*-rec (mm m′ more ∣ v′ , sv′ , cv′ ∣¬¬) }) r })
              (Ordinals.trichotomy m m′ om om′) }) h′ }) h

      opaque
        stage : Σ[ v ∶ S ] ⟨ LeastStage v ⟩♯
        stage = fst found , subst ⟨_⟩♯ (least-reading (fst found)) (snd found)
          where
          found : Σ[ v ∶ S ] ⟨ (v ∷ []) ⊨ leastFormula ⟩♯
          found = describe describes leastFormula
            (λ v v′ h h′ → least-unique v v′ (subst ⟨_⟩♯ (least-reading v) h) (subst ⟨_⟩♯ (least-reading v′) h′))
            (map¬¬ (λ (w : Σ[ v ∶ S ] ⟨ LeastStage v ⟩♯) → fst w , subst ⟨_⟩♯ (sym (least-reading (fst w))) (snd w)) least-exists)

      private
        top-stage : S
        top-stage = fst stage

        stage-cov : ⟨ Cov top-stage ⟩♯
        stage-cov = rec¬¬ (Cov top-stage) (λ { (m , om , (sv , cv) , _) → cv }) (snd stage)

        stage-transitive : ⟨ Transitive top-stage ⟩♯
        stage-transitive = rec¬¬ (Transitive top-stage) (λ { (m , om , (sv , cv) , _) → vstage-transitive m top-stage om sv }) (snd stage)

        W : S
        W = ℩ (separate top-stage (named zero))

        W-spec : (t : S) → (t ∈ˢ W) ≡ ((t ∈ˢ top-stage) ∧̃ Name B t)
        W-spec t = ℩-spec (separate top-stage (named zero)) t ∙ cong ((t ∈ˢ top-stage) ∧̃_) (named-reading zero (t ∷ []))

        support : ⟨ Support B W ⟩♯
        support t ht q hq = rec¬¬ (SupportEntry B W q) (λ { (A , tA , sA) → map¬¬ (λ { (a , rest) → a , map¬¬
            (λ { (b , pair , aA , bB) → b , pair , subst ⟨_⟩♯ (sym (W-spec a))
              (entry-in top-stage a b t stage-transitive (fst inW) ∣ q , hq , pair ∣¬¬ , ∣ A , aA , sA ∣¬¬) , bB }) rest })
            (sA t tA q hq) }) (snd inW)
          where inW = subst ⟨_⟩♯ (W-spec t) ht

        entry-E : (a p : S) → Entry a p (Construction.comprehend W B (forceAt (θ ψ) zero (suc zero))) ≡ ((a ∈ˢ W) ∧̃ ((p ∈ˢ B) ∧̃ Forces (θ ψ) (a ∷ []) p))
        entry-E a p = Construction.entry-reading W B (forceAt (θ ψ) zero (suc zero)) a p
          ∙ λ i → (a ∈ˢ W) ∧̃ ((p ∈ˢ B) ∧̃ force-reading (θ ψ) zero (suc zero) (p ∷ a ∷ []) i)

      E : Logic.Name♯
      E = Construction.comprehend W B (forceAt (θ ψ) zero (suc zero)) , Construction.name-comprehension W B (forceAt (θ ψ) zero (suc zero)) support

      private
        Goal : S → S → Ω♯ (ℓ-suc ℓ)
        Goal x q = ∃̄[ s ∶ S ] Below B R z s q ∧̃ MemForce B R z s x (fst E)

        regular : (x : S) → ⟨ Name B x ⟩♯ → Logic.Regular (Forces (θ ψ) (x ∷ []))
        regular x hx = Regularity.regular (θ ψ) (x ∷ []) λ { zero → hx }

        swap : (x a : S) → ⟨ Name B x ⟩♯ → ⟨ Name B a ⟩♯ → (s : S) → ⟨ Positive B z s ⟩♯ → ⟨ EqForce B R z s x a ⟩♯
             → Forces (θ ψ) (x ∷ []) s ≡ Forces (θ ψ) (a ∷ []) s
        swap x a hx ha s hs e = Congruence.forces-congr-below (θ ψ) (x ∷ []) (a ∷ []) (λ { zero → hx }) (λ { zero → ha })
          s (fst hs) (λ { zero → e }) s (Conditions.below-refl s (fst hs) (snd hs))

        unwrap : (y′ y x : S) → ⟨ Name B y′ ⟩♯ → (r : S) → ⟨ Positive B z r ⟩♯ → ⟨ Forces ψ (y′ ∷ []) r ⟩♯
               → ⟨ Forces (∀̇ (renameFo top ψ ⇒̇ (var zero ≐ var (suc zero)))) (y ∷ x ∷ []) r ⟩♯ → ⟨ EqForce B R z r y′ y ⟩♯
        unwrap y′ y x ny′ r hr fy′ u = subst ⟨_⟩♯ (Compiled.eq-reading (var zero) (var (suc zero)) (y′ ∷ y ∷ x ∷ []) r)
          (subst ⟨_⟩♯ (Compiled.implication-reading (renameFo top ψ) (var zero ≐ var (suc zero)) (y′ ∷ y ∷ x ∷ []) r)
            (subst ⟨_⟩♯ (Compiled.universal-reading _ (y ∷ x ∷ []) r) u y′ ny′) r (Conditions.below-refl r (fst hr) (snd hr))
            (subst ⟨_⟩♯ (sym (Compiled.forces-rename top ψ (y′ ∷ y ∷ x ∷ []) (y′ ∷ []) (λ { zero → refl }) r)) fy′))

        forward : (x : S) → ⟨ Name B x ⟩♯ → (p : S) → ⟨ Positive B z p ⟩♯
                → ⟨ MemForce B R z p x (fst E) ⟩♯ → ⟨ Forces (θ ψ) (x ∷ []) p ⟩♯
        forward x hx p hp h = Logic.Regular.closed (regular x hx) p hp λ q hq →
          bind¬¬ (snd h q hq) λ { (r , rest) → bind¬¬ rest λ { (a , rest′) → map¬¬ (λ { (b , hr , hab , hrb , he) → let
              entry = subst ⟨_⟩♯ (entry-E a b) hab
              ha = fst (Names.name-entry B (fst E) a b (snd E) hab)
              lowered = Logic.Regular.lower (regular a ha) b r (fst (snd entry)) (fst hr , fst (snd hr) , hrb) (snd (snd entry))
            in r , hr , subst ⟨_⟩♯ (sym (swap x a hx ha r (fst hr , fst (snd hr)) he)) lowered }) rest′ } }

        found : (x : S) → ⟨ Name B x ⟩♯ → (p : S) → ⟨ Positive B z p ⟩♯ → ⟨ Forces (θ ψ) (x ∷ []) p ⟩♯
              → (q : S) → ⟨ Below B R z q p ⟩♯ → (y : S) → ⟨ Name B y ⟩♯ → (r : S) → ⟨ Below B R z r q ⟩♯
              → ⟨ Forces (body ψ) (y ∷ x ∷ []) r ⟩♯ → ⟨ Goal x q ⟩♯
        found x hx p hp f q hq y hy r hr fb = bind¬¬ (stage-cov r inDom) λ { (y′ , hy′ , ny′ , fy′) → let
            mem′ = Equality.membership-right r x y y′ hx hy ny′
              (Equality.symmetric r y′ y ny′ hy (unwrap y′ y x ny′ r (fst hr , fst (snd hr)) fy′ (snd parts))) mem
          in bind¬¬ (snd mem′ r (Conditions.below-refl r (fst hr) (fst (snd hr)))) λ { (s , rest) → bind¬¬ rest λ { (a , rest′) →
            map¬¬ (λ { (b , hs , hab , hsb , hxa) → let
                ha = fst (Names.name-entry B y′ a b ny′ hab)
                sq = Conditions.below-trans q r s (fst hq) hs hr
                fa = subst ⟨_⟩♯ (swap x a hx ha s (fst hs , fst (snd hs)) hxa)
                  (Logic.Regular.lower (regular x hx) p s (fst hp) (Conditions.below-trans p q s (fst hp) sq hq) f)
                entry = subst ⟨_⟩♯ (sym (entry-E a s))
                  (subst ⟨_⟩♯ (sym (W-spec a)) (entry-in top-stage a b y′ stage-transitive hy′ hab , ha) , fst hs , fa)
              in s , sq , Equality.membership-left s a x (fst E) ha hx (snd E) (Equality.symmetric s x a hx ha hxa)
                (Equality.membership-entry s a (fst E) s (fst hs) ha (fst hs) entry (ConditionOrder.reflexive order s (fst hs))) })
              rest′ } } }
          where
          whole = subst ⟨_⟩♯ (Compiled.conjunction-reading _ _ (y ∷ x ∷ []) r) fb
          parts = subst ⟨_⟩♯ (Compiled.conjunction-reading _ _ (y ∷ x ∷ []) r) (fst whole)
          mem : ⟨ MemForce B R z r x y ⟩♯
          mem = subst ⟨_⟩♯ (Compiled.mem-reading (var (suc zero)) (var zero) (y ∷ x ∷ []) r) (snd whole)
          inDom : ⟨ r ∈ˢ Dom ⟩♯
          inDom = subst ⟨_⟩♯ (sym (℩-spec (separate B domainFormula) r)) (fst hr , ∣ y ,
            subst ⟨_⟩♯ (sym (wit-reading (suc zero) zero (y ∷ r ∷ []))) (hy ,
              subst ⟨_⟩♯ (Compiled.forces-rename top ψ (y ∷ x ∷ []) (y ∷ []) (λ { zero → refl }) r) (fst parts)) ∣¬¬)

        backward : (x : S) → ⟨ Name B x ⟩♯ → (p : S) → ⟨ Positive B z p ⟩♯
                 → ⟨ Forces (θ ψ) (x ∷ []) p ⟩♯ → ⟨ MemForce B R z p x (fst E) ⟩♯
        backward x hx p hp f = Membership.membership-dense x (fst E) p (fst hp) λ q hq → stable (Goal x q) λ k →
          ⊥*-rec (subst ⟨_⟩♯ (Compiled.existential-reading (body ψ) (x ∷ []) q)
            (Logic.Regular.lower (regular x hx) p q (fst hp) hq f) q (Conditions.below-refl q (fst hq) (fst (snd hq)))
            λ y hy r hr fb → ⊥₀-rec (k (found x hx p hp f q hq y hy r hr fb)))

      membership-forced : (x : S) → ⟨ Name B x ⟩♯ → (p : S) → ⟨ Positive B z p ⟩♯
                        → MemForce B R z p x (fst E) ≡ Forces (θ ψ) (x ∷ []) p
      membership-forced x hx p hp = Ω♯≡ (forward x hx p hp) (backward x hx p hp)

  module AtMeets (B R z : S) (order : ConditionOrder B R z) (U : S → Ω♯ (ℓ-suc ℓ)) (filter : Filter B R z U)
    (m : Forcing.Point.AtOrder.Meets 𝒮 B R z order U filter) where

    private module Quotient = Forcing.GenericQuotient.WithOperations.AtFilter 𝒮 equality-reflects equality-realizes pairing separate unite power B R z order U filter using ( ValidName; Carrier; value; membership; structure; value-equality; representative; NameEquality; Sat; Rel; rel-lookup; module WithIota )
    open Quotient public using ( ValidName; Carrier; structure )
    open Quotient using ( value; membership; value-equality; representative; NameEquality; Sat; Rel; rel-lookup )
    private module Extension = Truths.AtMeets B R z order U filter m using ( module WithConstants )
    private module Sentences = Extension.WithConstants ⊥₀ ⊥₀-rec using ( forcing-truth )
    private module Order = AtOrder B R z order using ( module Iota )
    private module Model = FOL.Semantics structure (stableTruth _) using ( module At )
    open Filter filter using ( proper )
    open ZFStructure structure using () renaming ( _≈ˢ_ to _≈ᶜ_ )

    Sol : ∀ {k} → Formula (Fin k) 1 → (Fin k → Carrier) → Carrier → Ω♯ (ℓ-suc ℓ)
    Sol {k} ψ c x = Model.At._⊨_ (Fin k) c (x ∷ []) ψ

    Θ : ∀ {k} → Formula (Fin k) 1 → (Fin k → Carrier) → Carrier → Ω♯ (ℓ-suc ℓ)
    Θ ψ c w = ∃̄[ x ∶ Carrier ] (Sol ψ c x ∧̃ (∀̃[ y ∶ Carrier ] Sol ψ c y ⇒̃ (y ≈ᶜ x))) ∧̃ membership w x

    θ-reading : ∀ {k} (ψ : Formula (Fin k) 1) (c : Fin k → Carrier) (w : Carrier) → Model.At._⊨_ (Fin k) c (w ∷ []) (θ ψ) ≡ Θ ψ c w
    θ-reading {k} ψ c w = cong₂ (λ (A : Carrier → Ω♯ (ℓ-suc ℓ)) (C : Carrier → Carrier → Ω♯ (ℓ-suc ℓ))
        → ∃̄[ x ∶ Carrier ] (A x ∧̃ (∀̃[ y ∶ Carrier ] C x y ⇒̃ (y ≈ᶜ x))) ∧̃ membership w x)
      (funExt λ x → ren x (w ∷ [])) (funExt λ x → funExt λ y → ren y (x ∷ w ∷ []))
      where
      ren : ∀ {n} (x : Carrier) (γ : Vec Carrier n) → Model.At._⊨_ (Fin k) c (x ∷ γ) (renameFo top ψ) ≡ Sol ψ c x
      ren x γ = Renaming.⊨-rename structure (stableTruth _) c top ψ (x ∷ γ) (x ∷ []) λ { zero → refl }

    extensional : (x y : Carrier) → ((v : Carrier) → membership v x ≡ membership v y) → x ≡ y
    extensional x y same = sentence x y λ v → subst ⟨_⟩♯ (same v) , subst ⟨_⟩♯ (sym (same v))
      where
      sentence = subst ⟨_⟩♯ (Sentences.forcing-truth extensionalitySentence [] [] (λ ()))
        (Forcing.Validity.AtOrder.valid-true 𝒮 B R z U filter extensionalitySentence
          (Extensionality.AtOrder.extensionality-forcing B R z order))

    private
      truth-congr : (P Q : S → Ω♯ (ℓ-suc ℓ)) → ((p : S) → ⟨ Positive B z p ⟩♯ → P p ≡ Q p) → Truth U P ≡ Truth U Q
      truth-congr P Q e = Ω♯≡ (map¬¬ λ { (p , up , x) → p , up , subst ⟨_⟩♯ (e p (proper p up)) x })
        (map¬¬ λ { (p , up , x) → p , up , subst ⟨_⟩♯ (sym (e p (proper p up))) x })

    module Iota {k} (ψ : Formula (Fin k) 1) (ν : Vec ValidName k) where

      private
        module Spec = Order.Iota ψ ν using ( E; membership-forced )
        module Named = Extension.WithConstants (Fin k) (λ i → lookup i ν) using ( canonical-truth; module Compiled )

        c : Fin k → Carrier
        c i = value (lookup i ν)

      E : ValidName
      E = Spec.E

      membership-E : (w : Carrier) → membership w (value E) ≡ Θ ψ c w
      membership-E w = Ω♯≡
        (λ h → rec¬¬ (Θ ψ c w) (λ { (d , ed) → subst (λ v → ⟨ Θ ψ c v ⟩♯) ed
          (subst ⟨_⟩♯ (at d) (subst (λ v → ⟨ membership v (value E) ⟩♯) (sym ed) h)) }) (representative w))
        (λ t → rec¬¬ (membership w (value E)) (λ { (d , ed) → subst (λ v → ⟨ membership v (value E) ⟩♯) ed
          (subst ⟨_⟩♯ (sym (at d)) (subst (λ v → ⟨ Θ ψ c v ⟩♯) (sym ed) t)) }) (representative w))
        where
        at : (d : ValidName) → membership (value d) (value E) ≡ Θ ψ c (value d)
        at d = sym (Named.canonical-truth (var zero ∈̇ var (suc zero)) (d ∷ E ∷ []))
          ∙ truth-congr _ _ (λ p hp → Named.Compiled.mem-reading (var zero) (var (suc zero)) (fst d ∷ fst E ∷ []) p
            ∙ Spec.membership-forced (fst d) (snd d) p hp)
          ∙ Named.canonical-truth (θ ψ) (d ∷ [])
          ∙ θ-reading ψ c (value d)

    ι-name : ∀ {k} → Formula (Fin k) 1 → Vec ValidName k → ValidName
    ι-name ψ ν = Iota.E ψ ν

    ι-resp : ∀ {k} (ψ : Formula (Fin k) 1) (ν ν′ : Vec ValidName k) → Rel ν ν′
           → ⟨ NameEquality (ι-name ψ ν) (ι-name ψ ν′) ⟩♯
    ι-resp ψ ν ν′ r = subst ⟨_⟩♯ (value-equality (ι-name ψ ν) (ι-name ψ ν′)) (extensional _ _ λ w →
      Iota.membership-E ψ ν w ∙ cong (λ c → Θ ψ c w) (funExt same) ∙ sym (Iota.membership-E ψ ν′ w))
      where
      same : (i : Fin _) → value (lookup i ν) ≡ value (lookup i ν′)
      same i = subst ⟨_⟩♯ (sym (value-equality (lookup i ν) (lookup i ν′))) (rel-lookup ν ν′ r i)

    ι-spec : ∀ {k} (ψ : Formula (Fin k) 1) (ν : Vec ValidName k) → Unique (Sat ψ ν)
           → ⟨ ¬¬♯ (Σ[ x ∶ Carrier ] ⟨ Sat ψ ν x ⟩♯) ⟩♯ → ⟨ Sat ψ ν (value (ι-name ψ ν)) ⟩♯
    ι-spec ψ ν u = rec¬¬ (Sat ψ ν (value (ι-name ψ ν))) λ { (x , sx) →
      subst (λ v → ⟨ Sat ψ ν v ⟩♯) (sym (equal x sx)) sx }
      where
      equal : (x : Carrier) → ⟨ Sat ψ ν x ⟩♯ → value (ι-name ψ ν) ≡ x
      equal x sx = extensional _ x λ w → Iota.membership-E ψ ν w ∙ Ω♯≡
        (rec¬¬ (membership w x) λ { (x′ , (sx′ , _) , m) → subst (λ v → ⟨ membership w v ⟩♯) (u x′ x sx′ sx) m })
        (λ m → ∣ x , (sx , λ y sy → u y x sy sx) , m ∣¬¬)

    definable : Forcing.Extraction.DefinableDescription structure
    definable = Quotient.WithIota.definable ι-name ι-resp ι-spec

  module AtGeneric (B R z : S) (order : ConditionOrder B R z) (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) =
    AtMeets B R z order U (Generic.filter generic) (Forcing.Point.AtOrder.FromGeneric.meets 𝒮 B R z order separate U generic)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasSeparation; hasUnion; hasPower )
  open WithOperations equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
