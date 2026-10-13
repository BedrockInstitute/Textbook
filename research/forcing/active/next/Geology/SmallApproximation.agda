{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.SmallApproximation {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; binary; binary-reading; unary; unary-reading )
open import Forcing.CheckSyntax 𝒮 using ( Check; checkAt )
open import Forcing.AtomicSyntax 𝒮 using ( Below; MemForce; belowAt; memForceAt )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic; Truth )
open import Forcing.Definability 𝒮 using ( Defined; from-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Function; CardinalLE )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.OrdinaryCardinals
import Forcing.SetFunctions
import Forcing.Uniformization
import Forcing.SurjectionBounds
import Forcing.CheckRecursion
import Forcing.CheckForcing
import Forcing.GroundEmbedding
import Forcing.Definability
import Forcing.AtomicRegularity
import Forcing.ConditionOrder
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ¬̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; stable; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Forced : S → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Forced B R z b f q ξ = ∃̄[ s ∶ S ] Check b ξ s ∧̃ MemForce B R z q s f

Out : S → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Out B R z b f q ξ = ∀̃[ r ∶ S ] Below B R z r q ⇒̃ (Forced B R z b f r ξ ⇒̃ ⊥̃)

Decides : S → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Decides B R z b f α q = ∀̃[ ξ ∶ S ] (ξ ∈ˢ α) ⇒̃ (Forced B R z b f q ξ ∨̄ Out B R z b f q ξ)

Undecided : S → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Undecided B R z b f q ξ = (Forced B R z b f q ξ ⇒̃ ⊥̃) ∧̃ (Out B R z b f q ξ ⇒̃ ⊥̃)

Contradicts : S → S → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Contradicts B R z b f X Z q = ∃̄[ ξ ∶ S ] (ξ ∈ˢ X)
  ∧̃ (((ξ ∈ˢ Z) ∧̃ Out B R z b f q ξ) ∨̄ (((ξ ∈ˢ Z) ⇒̃ ⊥̃) ∧̃ Forced B R z b f q ξ))

private
  one : ∀ {n} → Fin (2 + n)
  one = suc zero
  two : ∀ {n} → Fin (3 + n)
  two = suc one
  three : ∀ {n} → Fin (4 + n)
  three = suc two
  four : ∀ {n} → Fin (5 + n)
  four = suc three
  five : ∀ {n} → Fin (6 + n)
  five = suc four
  six : ∀ {n} → Fin (7 + n)
  six = suc five
  seven : ∀ {n} → Fin (8 + n)
  seven = suc six

  forcedAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
  forcedAt B R z b f q ξ = ∃̇ (checkAt (suc b) (suc ξ) zero
    ∧̇ memForceAt (suc B) (suc R) (suc z) (suc q) zero (suc f))

  outAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
  outAt B R z b f q ξ = ∀̇ (belowAt (suc B) (suc R) (suc z) zero (suc q)
    ⇒̇ (forcedAt (suc B) (suc R) (suc z) (suc b) (suc f) zero (suc ξ) ⇒̇ ⊥̇))

  decidesSchema : Formula S 7
  decidesSchema = ∀̇∈ (var six)
    (forcedAt two three four five six one zero ∨̇ outAt two three four five six one zero)

  undecidedSchema : Formula S 7
  undecidedSchema = (forcedAt two three four five six zero one ⇒̇ ⊥̇)
    ∧̇ (outAt two three four five six zero one ⇒̇ ⊥̇)

  contradictsSchema : Formula S 8
  contradictsSchema = ∃̇∈ (var six)
    (((var zero ∈̇ var (suc seven)) ∧̇ outAt two three four five six one zero)
      ∨̇ (((var zero ∈̇ var (suc seven)) ⇒̇ ⊥̇) ∧̇ forcedAt two three four five six one zero))

  forcedSchema : Formula S 7
  forcedSchema = forcedAt one two three four five six zero

  lowerSchema : Formula S 5
  lowerSchema = belowAt one two three zero four

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasSeparation )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( membership-induction )
  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 equality-reflects equality-realizes Sets.extensional Induction.membership-induction using ( unique )
  private module Checks = Forcing.CheckForcing.FromZFC 𝒮 model describes using ( check; checked )
  private module Cardinals = Forcing.OrdinaryCardinals.FromZFC 𝒮 model describes using ( compose-le )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( inclusion; entry-bounds )
  private module Selection = Forcing.Uniformization.FromZFC 𝒮 model describes using ( uniformize-formula )
  private module Ranges = Forcing.SurjectionBounds.FromZFC 𝒮 model describes using ( range; range-reading; range-bound )
  private module Embeddings = Forcing.GroundEmbedding.FromZFC 𝒮 model describes using ( module AtGeneric )

  private
    absurd : ∀ {ℓa} {A : Type ℓa} → ⟨ ⊥̃ {ℓ} ⟩♯ → A
    absurd = ⊥*-rec

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    private module Maps = Embeddings.AtGeneric B R z order U generic using ( member-at; member-witness; module AtBase; module Extension )
    module Extension = Maps.Extension using ( Carrier; ValidName; membership; value )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Neg; Dense; below-trans )
    private module Membership = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-lower; membership-dense )
    private module Definitions = Forcing.Definability.AtOrder.WithSeparation.AtGeneric 𝒮 B R z order Sets.hasSeparation U generic using ( generic-decide )
    open Generic generic using ( proper; directed )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      module Ground = Maps.AtBase b hb using ( embed; checkName; value-reading )
      open Ground using ( embed )

      Agrees : Extension.ValidName → S → S → Ω♯ (ℓ-suc ℓ)
      Agrees f X Z = ∀̃[ ξ ∶ S ] (ξ ∈ˢ X)
        ⇒̃ ((Extension.membership (embed ξ) (Extension.value f) ⇒̃ (ξ ∈ˢ Z))
          ∧̃ ((ξ ∈ˢ Z) ⇒̃ Extension.membership (embed ξ) (Extension.value f)))

      module AtName (α κ : S) (size : ⟨ CardinalLE B κ ⟩♯) (f : Extension.ValidName)
        (approximations : (X : S) → ⟨ X ⊆ˢ α ⟩♯ → ⟨ CardinalLE X κ ⟩♯ → ⟨ ∃̄[ Z ∶ S ] Agrees f X Z ⟩♯) where

        private
          F = fst f
          hbB = fst (proper b hb)

          In : S → Ω♯ (ℓ-suc ℓ)
          In ξ = Extension.membership (embed ξ) (Extension.value f)

          P : S → S → Ω♯ (ℓ-suc ℓ)
          P q ξ = Forced B R z b F q ξ

          O : S → S → Ω♯ (ℓ-suc ℓ)
          O q ξ = Out B R z b F q ξ

          parameters = B ∷ R ∷ z ∷ b ∷ F ∷ []

        private
          canonical : (q ξ : S) → ⟨ P q ξ ⟩♯ → ⟨ MemForce B R z q (Checks.check b ξ) F ⟩♯
          canonical q ξ = rec¬¬ (MemForce B R z q (Checks.check b ξ) F)
            (λ { (s , checked , member) → subst (λ t → ⟨ MemForce B R z q t F ⟩♯)
              (Recursion.unique b ξ s (Checks.check b ξ) checked (Checks.checked b ξ)) member })

        member-reading : (ξ : S) → ⟨ ∃̄[ p ∶ S ] U p ∧̃ P p ξ ⟩♯ → ⟨ In ξ ⟩♯
        member-reading ξ = rec¬¬ (In ξ)
          (λ { (p , hp , forced) → subst (λ v → ⟨ Extension.membership v (Extension.value f) ⟩♯)
            (Ground.value-reading ξ name (Checks.checked b ξ))
            (Maps.member-at name f p hp (canonical p ξ forced)) })
          where
          name = Ground.checkName ξ

        member-out : (ξ : S) → ⟨ In ξ ⟩♯ → ⟨ ∃̄[ p ∶ S ] U p ∧̃ P p ξ ⟩♯
        member-out ξ inside = Maps.member-witness name f (∃̄[ p ∶ S ] U p ∧̃ P p ξ)
          (subst (λ v → ⟨ Extension.membership v (Extension.value f) ⟩♯)
            (sym (Ground.value-reading ξ name (Checks.checked b ξ))) inside)
          (λ p hp member → ∣ p , hp , ∣ Checks.check b ξ , Checks.checked b ξ , member ∣¬¬ ∣¬¬)
          where
          name = Ground.checkName ξ

        forced-lower : (ξ p q : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ Below B R z q p ⟩♯ → ⟨ P p ξ ⟩♯ → ⟨ P q ξ ⟩♯
        forced-lower ξ p q hp hq = map¬¬ (λ { (s , checked , member) →
          s , checked , Membership.membership-lower s F p q hp hq member })

        out-false : (q ξ : S) → ⟨ U q ⟩♯ → ⟨ O q ξ ⟩♯ → ⟨ In ξ ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
        out-false q ξ hq out inside = rec¬¬ ⊥̃
          (λ { (p , hp , forced) → rec¬¬ ⊥̃
            (λ { (r , hr , rp , rq) → out r rq (forced-lower ξ p r (fst (proper p hp)) rp forced) })
            (directed p q hp hq) })
          (member-out ξ inside)

        out-from : (q ξ : S) → ⟨ q ∈ˢ B ⟩♯ → (⟨ P q ξ ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯)
          → ⟨ ∃̄[ r ∶ S ] Below B R z r q ∧̃ O r ξ ⟩♯
        out-from q ξ hq absent = stable (∃̄[ r ∶ S ] Below B R z r q ∧̃ O r ξ)
          (λ none → absurd (absent ∣ Checks.check b ξ , Checks.checked b ξ ,
            Membership.membership-dense (Checks.check b ξ) F q hq (dense none) ∣¬¬))
          where
          dense : (⟨ ∃̄[ r ∶ S ] Below B R z r q ∧̃ O r ξ ⟩♯ → ⊥₀)
            → ⟨ Conditions.Dense (λ r → MemForce B R z r (Checks.check b ξ) F) q ⟩♯
          dense none r hr = stable (∃̄[ r′ ∶ S ] Below B R z r′ r ∧̃ MemForce B R z r′ (Checks.check b ξ) F)
            (λ nothing → none ∣ r , hr ,
              (λ r′ hr′ forced → lift (nothing ∣ r′ , hr′ , canonical r′ ξ forced ∣¬¬)) ∣¬¬)

        forced-from : (q ξ : S) → (⟨ O q ξ ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯)
          → ⟨ ∃̄[ r ∶ S ] Below B R z r q ∧̃ P r ξ ⟩♯
        forced-from q ξ undecided = stable (∃̄[ r ∶ S ] Below B R z r q ∧̃ P r ξ)
          (λ none → absurd (undecided (λ r hr forced → lift (none ∣ r , hr , forced ∣¬¬))))

        private
          decides-defined : Defined (Decides B R z b F α)
          decides-defined = from-reading (Decides B R z b F α)
            (unary decidesSchema (B ∷ R ∷ z ∷ b ∷ F ∷ α ∷ []))
            (λ q → unary-reading decidesSchema (B ∷ R ∷ z ∷ b ∷ F ∷ α ∷ []) q)

          contradicts-defined : (X Z : S) → Defined (Contradicts B R z b F X Z)
          contradicts-defined X Z = from-reading (Contradicts B R z b F X Z)
            (unary contradictsSchema (B ∷ R ∷ z ∷ b ∷ F ∷ X ∷ Z ∷ []))
            (λ q → unary-reading contradictsSchema (B ∷ R ∷ z ∷ b ∷ F ∷ X ∷ Z ∷ []) q)

        decided : (q : S) → ⟨ U q ⟩♯ → ⟨ Decides B R z b F α q ⟩♯ → ⟨ ∃̄[ a ∶ S ] Agrees f α a ⟩♯
        decided q hq decision = ∣ a , agree ∣¬¬
          where
          supplier = Sets.hasSeparation α (unary forcedSchema (B ∷ R ∷ z ∷ b ∷ F ∷ q ∷ []))
          a = ℩ supplier
          reading : (ξ : S) → (ξ ∈ˢ a) ≡ ((ξ ∈ˢ α) ∧̃ P q ξ)
          reading ξ = ℩-spec supplier ξ
            ∙ cong ((ξ ∈ˢ α) ∧̃_) (unary-reading forcedSchema (B ∷ R ∷ z ∷ b ∷ F ∷ q ∷ []) ξ)
          agree : ⟨ Agrees f α a ⟩♯
          agree ξ hξ =
            (λ inside → rec¬¬ (ξ ∈ˢ a)
              (λ { (inl forced) → subst ⟨_⟩♯ (sym (reading ξ)) (hξ , forced)
                 ; (inr out) → absurd (out-false q ξ hq out inside) })
              (decision ξ hξ)) ,
            (λ ha → member-reading ξ ∣ q , hq , snd (subst ⟨_⟩♯ (reading ξ) ha) ∣¬¬)

        module Stuck (p : S) (hp : ⟨ U p ⟩♯) (never : ⟨ Conditions.Neg (Decides B R z b F α) p ⟩♯) where

          private
            hpB = fst (proper p hp)
            supplier = Sets.hasSeparation B (unary lowerSchema (B ∷ R ∷ z ∷ p ∷ []))

          L : S
          L = ℩ supplier

          L-reading : (q : S) → (q ∈ˢ L) ≡ ((q ∈ˢ B) ∧̃ Below B R z q p)
          L-reading q = ℩-spec supplier q
            ∙ cong ((q ∈ˢ B) ∧̃_) (unary-reading lowerSchema (B ∷ R ∷ z ∷ p ∷ []) q)

          witness : (q : S) → ⟨ q ∈ˢ L ⟩♯
            → ⟨ ∃̄[ ξ ∶ S ] (ξ ∈ˢ α) ∧̃ ((q ∷ ξ ∷ []) ⊨ binary undecidedSchema parameters) ⟩♯
          witness q hq = byCases (∃̄[ ξ ∶ S ] (ξ ∈ˢ α) ∧̃ Undecided B R z b F q ξ) target
            (map¬¬ (λ { (ξ , hξ , undecided) → ξ , hξ ,
              subst ⟨_⟩♯ (sym (binary-reading undecidedSchema parameters q ξ)) undecided }))
            (λ none → absurd (never q (snd (subst ⟨_⟩♯ (L-reading q) hq)) (decision none)))
            where
            target : Ω♯ (ℓ-suc ℓ)
            target = ∃̄[ ξ ∶ S ] (ξ ∈ˢ α) ∧̃ ((q ∷ ξ ∷ []) ⊨ binary undecidedSchema parameters)

            decision : ⟨ ¬̃ (∃̄[ ξ ∶ S ] (ξ ∈ˢ α) ∧̃ Undecided B R z b F q ξ) ⟩♯ → ⟨ Decides B R z b F α q ⟩♯
            decision none ξ hξ = byCases (P q ξ) (P q ξ ∨̄ O q ξ) (λ forced → ∣ inl forced ∣¬¬)
              (λ unforced → byCases (O q ξ) (P q ξ ∨̄ O q ξ) (λ out → ∣ inr out ∣¬¬)
                (λ undecided → absurd (none ∣ ξ , hξ , unforced , undecided ∣¬¬)))

          module Chosen (h : S) (function : ⟨ Function L α h ⟩♯)
            (correct : ⟨ ∀̃[ q ∶ S ] ∀̃[ ξ ∶ S ] Entry q ξ h ⇒̃ ((q ∷ ξ ∷ []) ⊨ binary undecidedSchema parameters) ⟩♯) where

            X : S
            X = Ranges.range h

            X-below : ⟨ X ⊆ˢ α ⟩♯
            X-below ξ hξ = rec¬¬ (ξ ∈ˢ α)
              (λ { (q , entry) → snd (Functions.entry-bounds L α h q ξ (fst function) entry) })
              (subst ⟨_⟩♯ (Ranges.range-reading h ξ) hξ)

            X-size : ⟨ CardinalLE X κ ⟩♯
            X-size = Cardinals.compose-le X L κ (Ranges.range-bound L α h function)
              (Cardinals.compose-le L B κ
                (Functions.inclusion L B (λ q hq → fst (subst ⟨_⟩♯ (L-reading q) hq))) size)

            module AtAgreement (Z : S) (agree : ⟨ Agrees f X Z ⟩♯) where

              never-contradicts : (q : S) → ⟨ U q ⟩♯ → ⟨ Contradicts B R z b F X Z q ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
              never-contradicts q hq = rec¬¬ ⊥̃
                (λ { (ξ , hξ , which) → rec¬¬ ⊥̃
                  (λ { (inl (hZ , out)) → out-false q ξ hq out (snd (agree ξ hξ) hZ)
                     ; (inr (outside , forced)) → outside
                       (fst (agree ξ hξ) (member-reading ξ ∣ q , hq , forced ∣¬¬)) })
                  which })

              impossible : ⟨ ⊥̃ {ℓ} ⟩♯
              impossible = rec¬¬ ⊥̃
                (λ { (inl met) → rec¬¬ ⊥̃
                       (λ { (q , hq , contradiction) → never-contradicts q hq contradiction }) met
                   ; (inr avoided) → rec¬¬ ⊥̃
                       (λ { (p′ , hp′ , negative) → rec¬¬ ⊥̃
                         (λ { (q , hq , qp , qp′) → at p′ hp′ negative q hq qp qp′ }) (directed p p′ hp hp′) })
                       avoided })
                (Definitions.generic-decide (Contradicts B R z b F X Z) (contradicts-defined X Z))
                where
                at : (p′ : S) → ⟨ U p′ ⟩♯ → ⟨ Conditions.Neg (Contradicts B R z b F X Z) p′ ⟩♯
                  → (q : S) → ⟨ U q ⟩♯ → ⟨ Below B R z q p ⟩♯ → ⟨ Below B R z q p′ ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
                at p′ hp′ negative q hq qp qp′ = rec¬¬ ⊥̃
                  (λ { (ξ , entry) → decide ξ
                    (subst ⟨_⟩♯ (sym (Ranges.range-reading h ξ)) ∣ q , entry ∣¬¬)
                    (subst ⟨_⟩♯ (binary-reading undecidedSchema parameters q ξ) (correct q ξ entry)) })
                  (fst (snd function) q (subst ⟨_⟩♯ (sym (L-reading q)) (fst qp , qp)))
                  where
                  p′B = fst (proper p′ hp′)
                  decide : (ξ : S) → ⟨ ξ ∈ˢ X ⟩♯ → ⟨ Undecided B R z b F q ξ ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
                  decide ξ hξ (unforced , unout) = byCases (ξ ∈ˢ Z) ⊥̃
                    (λ hZ → rec¬¬ ⊥̃
                      (λ { (r , rq , out) → negative r (Conditions.below-trans p′ q r p′B rq qp′)
                        ∣ ξ , hξ , ∣ inl (hZ , out) ∣¬¬ ∣¬¬ })
                      (out-from q ξ (fst qp) unforced))
                    (λ outside → rec¬¬ ⊥̃
                      (λ { (r , rq , forced) → negative r (Conditions.below-trans p′ q r p′B rq qp′)
                        ∣ ξ , hξ , ∣ inr (outside , forced) ∣¬¬ ∣¬¬ })
                      (forced-from q ξ unout))

            impossible : ⟨ ⊥̃ {ℓ} ⟩♯
            impossible = rec¬¬ ⊥̃
              (λ { (Z , agree) → AtAgreement.impossible Z agree })
              (approximations X X-below X-size)

          impossible : ⟨ ⊥̃ {ℓ} ⟩♯
          impossible = rec¬¬ ⊥̃
            (λ { (h , function , correct) → Chosen.impossible h function correct })
            (Selection.uniformize-formula L α (binary undecidedSchema parameters) witness)

        approximated : ⟨ ∃̄[ a ∶ S ] Agrees f α a ⟩♯
        approximated = rec¬¬ target
          (λ { (inl met) → rec¬¬ target (λ { (q , hq , decision) → decided q hq decision }) met
             ; (inr avoided) → rec¬¬ target
               (λ { (p , hp , never) → absurd (Stuck.impossible p hp never) }) avoided })
          (Definitions.generic-decide (Decides B R z b F α) decides-defined)
          where
          target : Ω♯ (ℓ-suc ℓ)
          target = ∃̄[ a ∶ S ] Agrees f α a
