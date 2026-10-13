{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinalRanks {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _≐_; _∨̇_; _∧̇_; _⇒̇_; ∃̇_; ∃̇∈; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Transitivity 𝒮 using ( Transitive )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinalAt; ordinal-transitive )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; unary; unary-reading )
open import Forcing.RecursionSyntax 𝒮 using ( Domain; Result; Graph; Coverage; Compatible; Operator )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.GraphOperations
import Forcing.Names
import Forcing.OrdinaryOrdinals
import Forcing.BoundedInduction
import Forcing.BoundedRecursion
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Body : S → S → S → Ω♯ (ℓ-suc ℓ)
Body F x z = ∃̄[ y ∶ S ] (y ∈ˢ x) ∧̃ (∃̄[ r ∶ S ] Entry y r F ∧̃ ((z ∈ˢ r) ∨̄ (z ≈ˢ r)))

bodyAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
bodyAt F x z = ∃̇∈ (var x) (∃̇ (entryAt (suc zero) zero (suc (suc F))
  ∧̇ ((var (suc (suc z)) ∈̇ var zero) ∨̇ (var (suc (suc z)) ≐ var zero))))

RankStep : S → S → S → Ω♯ (ℓ-suc ℓ)
RankStep F x t = ∀̃[ z ∶ S ] ((z ∈ˢ t) ⇒̃ Body F x z) ∧̃ (Body F x z ⇒̃ (z ∈ˢ t))

rankStep : Formula S 3
rankStep = ∀̇ (((var zero ∈̇ var (suc zero))
  ⇒̇ bodyAt (suc (suc (suc zero))) (suc (suc zero)) zero)
  ∧̇ (bodyAt (suc (suc (suc zero))) (suc (suc zero)) zero
    ⇒̇ (var zero ∈̇ var (suc zero))))

rank-step-reading : (F x t : S) → Result rankStep F x t ≡ RankStep F x t
rank-step-reading F x t = Ω♯≡ (λ h → h) (λ h → h)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPair; hasSeparation; hasUnion )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; range; range-reading; union; union-reading )
  private module Combined = Forcing.Names.WithEquality.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasUnion using ( combine; combine-reading )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( from-ordinal-members; member-ordinal )
  private module Induction = Forcing.BoundedInduction.FromZFC 𝒮 model describes using ( formula-induction )
  open Operations using ( range; range-reading; entry-range; union; union-reading )

  private
    restrictedSchema : Formula S 3
    restrictedSchema = ∃̇∈ (var (suc zero)) (entryAt zero (suc zero) (suc (suc (suc zero))))

    restrictedFormula : S → S → Formula S 1
    restrictedFormula F x = unary restrictedSchema (x ∷ F ∷ [])

    restricted-reading : (F x r : S) → ((r ∷ []) ⊨ restrictedFormula F x)
      ≡ (∃̄[ y ∶ S ] (y ∈ˢ x) ∧̃ Entry y r F)
    restricted-reading F x r = unary-reading restrictedSchema (x ∷ F ∷ []) r

    restricted : S → S → S
    restricted F x = ℩ (Sets.hasSeparation (range F) (restrictedFormula F x))

    restricted-spec : (F x r : S) → (r ∈ˢ restricted F x)
      ≡ (∃̄[ y ∶ S ] (y ∈ˢ x) ∧̃ Entry y r F)
    restricted-spec F x r = Ω♯≡
      (λ hr → subst ⟨_⟩♯ (restricted-reading F x r)
        (snd (subst ⟨_⟩♯ (℩-spec supplier r) hr)))
      (λ body → subst ⟨_⟩♯ (sym (℩-spec supplier r))
        (rec¬¬ (r ∈ˢ range F) (λ { (y , hy , entry) → entry-range F y r entry }) body ,
          subst ⟨_⟩♯ (sym (restricted-reading F x r)) body))
      where
      supplier = Sets.hasSeparation (range F) (restrictedFormula F x)

    next : S → S → S
    next F x = Combined.combine (union (restricted F x)) (restricted F x)

    next-spec : (F x : S) → ⟨ RankStep F x (next F x) ⟩♯
    next-spec F x z = forward , backward
      where
      R = restricted F x

      forward : ⟨ z ∈ˢ next F x ⟩♯ → ⟨ Body F x z ⟩♯
      forward hz = rec¬¬ (Body F x z)
        (λ { (inl below) → rec¬¬ (Body F x z)
          (λ { (r , hr , hz) → map¬¬ (λ { (y , hy , entry) → y , hy ,
            ∣ r , entry , ∣ inl hz ∣¬¬ ∣¬¬ }) (subst ⟨_⟩♯ (restricted-spec F x r) hr) })
          (subst ⟨_⟩♯ (union-reading R z) below)
           ; (inr hr) → map¬¬ (λ { (y , hy , entry) → y , hy ,
             ∣ z , entry , ∣ inr (equality-realizes z z refl) ∣¬¬ ∣¬¬ })
             (subst ⟨_⟩♯ (restricted-spec F x z) hr) })
        (subst ⟨_⟩♯ (Combined.combine-reading (union R) R z) hz)

      backward : ⟨ Body F x z ⟩♯ → ⟨ z ∈ˢ next F x ⟩♯
      backward = rec¬¬ (z ∈ˢ next F x)
        (λ { (y , hy , outputs) → rec¬¬ (z ∈ˢ next F x)
          (λ { (r , entry , below) → rec¬¬ (z ∈ˢ next F x)
            (λ { (inl hz) → subst ⟨_⟩♯ (sym (Combined.combine-reading (union R) R z))
              ∣ inl (subst ⟨_⟩♯ (sym (union-reading R z))
                ∣ r , subst ⟨_⟩♯ (sym (restricted-spec F x r)) ∣ y , hy , entry ∣¬¬ , hz ∣¬¬) ∣¬¬
               ; (inr equal) → subst ⟨_⟩♯ (sym (Combined.combine-reading (union R) R z))
                 ∣ inr (subst (λ r → ⟨ r ∈ˢ R ⟩♯) (sym (equality-reflects z r equal))
                   (subst ⟨_⟩♯ (sym (restricted-spec F x r)) ∣ y , hy , entry ∣¬¬)) ∣¬¬ }) below })
          outputs })

    body-transfer : (F G x z : S) → ⟨ Domain G x ⟩♯ → ⟨ Compatible F G x ⟩♯
      → ⟨ Body F x z ⟩♯ → ⟨ Body G x z ⟩♯
    body-transfer F G x z domain agrees = rec¬¬ (Body G x z)
      (λ { (y , hy , outputs) → rec¬¬ (Body G x z)
        (λ { (r , entry , below) → map¬¬ (λ { (s , found) → y , hy ,
          ∣ s , found , subst (λ r → ⟨ (z ∈ˢ r) ∨̄ (z ≈ˢ r) ⟩♯)
            (equality-reflects r s (agrees y hy r s (entry , found))) below ∣¬¬ }) (domain y hy) })
        outputs })

    rank-operator : (D : S) → Operator D rankStep
    rank-operator D = record
      { total = λ F x hx domain → ∣ next F x , next-spec F x ∣¬¬
      ; relocate = λ F G x t hx domainF domainG agrees result → λ z →
          (λ hz → body-transfer F G x z domainG agrees (fst (result z) hz)) ,
          (λ body → snd (result z) (body-transfer G F x z domainF
            (λ y hy s r (hs , hr) → equality-realizes s r
              (sym (equality-reflects r s (agrees y hy r s (hr , hs))))) body))
      ; functional = λ F x s t hx domain hs ht → equality-realizes s t (Sets.extensional
          (λ z → Ω♯≡ (λ hz → snd (ht z) (fst (hs z) hz))
            (λ hz → snd (hs z) (fst (ht z) hz))))
      }

    result-ordinal : (F x t : S) → ⟨ RankStep F x t ⟩♯
      → ((y r : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ Entry y r F ⟩♯ → ⟨ Ordinal r ⟩♯)
      → ⟨ Ordinal t ⟩♯
    result-ordinal F x t result predecessors = Ordinals.from-ordinal-members t trans hereditary
      where
      hereditary : (z : S) → ⟨ z ∈ˢ t ⟩♯ → ⟨ Ordinal z ⟩♯
      hereditary z hz = rec¬¬ (Ordinal z)
        (λ { (y , hy , outputs) → rec¬¬ (Ordinal z)
          (λ { (r , entry , below) → rec¬¬ (Ordinal z)
            (λ { (inl hz) → Ordinals.member-ordinal r z (predecessors y r hy entry) hz
               ; (inr equal) → subst (λ r → ⟨ Ordinal r ⟩♯) (sym (equality-reflects z r equal))
                 (predecessors y r hy entry) }) below }) outputs }) (fst (result z) hz)

      trans : ⟨ Transitive t ⟩♯
      trans z hz w hw = rec¬¬ (w ∈ˢ t)
        (λ { (y , hy , outputs) → rec¬¬ (w ∈ˢ t)
          (λ { (r , entry , below) → rec¬¬ (w ∈ˢ t)
            (λ { (inl hz) → snd (result w) ∣ y , hy , ∣ r , entry ,
              ∣ inl (ordinal-transitive r (predecessors y r hy entry) z hz w hw) ∣¬¬ ∣¬¬ ∣¬¬
               ; (inr equal) → snd (result w) ∣ y , hy , ∣ r , entry ,
                 ∣ inl (subst (λ z → ⟨ w ∈ˢ z ⟩♯) (equality-reflects z r equal) hw) ∣¬¬ ∣¬¬ ∣¬¬ }) below })
          outputs }) (fst (result z) hz)

  module AtHull (D : S) (trans : ⟨ Transitive D ⟩♯) where

    module Recursion = Forcing.BoundedRecursion.FromTheory 𝒮 equality-reflects equality-realizes (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes D trans rankStep (rank-operator D) using ( complete; graph-domain; unique )

    CompleteGraph : S → Ω♯ (ℓ-suc ℓ)
    CompleteGraph F = Graph D rankStep F ∧̃ Coverage F D

    ordinal-output : (F : S) → ⟨ CompleteGraph F ⟩♯
      → (x r : S) → ⟨ Entry x r F ⟩♯ → ⟨ Ordinal r ⟩♯
    ordinal-output F (graph , coverage) x r entry = all x
      (Recursion.graph-domain F x r graph entry) r entry
      where
      φ : Formula S 2
      φ = ∀̇ (entryAt (suc zero) zero (suc (suc zero)) ⇒̇ ordinalAt zero)

      predicate : Formula S 1
      predicate = unary φ (F ∷ [])

      reading : (x : S) → ((x ∷ []) ⊨ predicate)
        ≡ (∀̃[ r ∶ S ] Entry x r F ⇒̃ Ordinal r)
      reading x = unary-reading φ (F ∷ []) x

      all : (x : S) → ⟨ x ∈ˢ D ⟩♯ → (r : S) → ⟨ Entry x r F ⟩♯ → ⟨ Ordinal r ⟩♯
      all x hx = subst ⟨_⟩♯ (reading x)
        (Induction.formula-induction D trans predicate
          (λ y hy ih → subst ⟨_⟩♯ (sym (reading y))
            (λ s root → result-ordinal F y s (snd (snd graph y s root))
              (λ z r hz → subst ⟨_⟩♯ (reading z) (ih z hz) r))) x hx)

    rank-drop : (F : S) → ⟨ CompleteGraph F ⟩♯
      → (x y r t : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ Entry y r F ⟩♯ → ⟨ Entry x t F ⟩♯ → ⟨ r ∈ˢ t ⟩♯
    rank-drop F (graph , coverage) x y r t member left right = snd (snd (snd graph x t right) r)
      ∣ y , member , ∣ r , left , ∣ inr (equality-realizes r r refl) ∣¬¬ ∣¬¬ ∣¬¬

    entry-drop : (F : S) → ⟨ CompleteGraph F ⟩♯
      → (a b t α β : S) → ⟨ Entry a b t ⟩♯ → ⟨ Entry a α F ⟩♯ → ⟨ Entry t β F ⟩♯ → ⟨ α ∈ˢ β ⟩♯
    entry-drop F complete@(graph , coverage) a b t α β entry left right =
      rec¬¬ (α ∈ˢ β) (λ { (q , hq , pair) → through q hq pair }) entry
      where
      tD = Recursion.graph-domain F t β graph right

      through : (q : S) → ⟨ q ∈ˢ t ⟩♯ → ⟨ KPair q a b ⟩♯ → ⟨ α ∈ˢ β ⟩♯
      through q hq pair = rec¬¬ (α ∈ˢ β)
        (λ { (w , hw , singleton) → rec¬¬ (α ∈ˢ β)
          (λ { (γ , qrank) → rec¬¬ (α ∈ˢ β)
            (λ { (δ , wrank) → ordinal-transitive β (ordinal-output F complete t β right)
              γ (rank-drop F complete t q γ β hq qrank right) α
              (ordinal-transitive γ (ordinal-output F complete q γ qrank)
                δ (rank-drop F complete q w δ γ hw wrank qrank) α
                (rank-drop F complete w a α δ (fst singleton) left wrank)) })
            (coverage w (trans q qD w hw)) }) (coverage q qD) }) (fst pair)
        where
        qD = trans t tD q hq

    exists : ⟨ ∃̄[ F ∶ S ] CompleteGraph F ⟩♯
    exists = Recursion.complete
