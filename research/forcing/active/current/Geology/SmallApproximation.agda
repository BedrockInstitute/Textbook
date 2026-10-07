{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Geology.SmallApproximation {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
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
import Forcing.PossibleValueTruth
import Forcing.Definability
import Forcing.AtomicRegularity
import Forcing.ConditionOrder

open hPropView 𝒮
open At S id using ( _⊨_ )

Forced : S → S → S → S → S → S → S → hProp ℓ
Forced B R z b f q ξ = ∃[ s ∶ S ] Check b ξ s ⊓ MemForce B R z q s f

Out : S → S → S → S → S → S → S → hProp ℓ
Out B R z b f q ξ = ∀[ r ∶ S ] Below B R z r q ⇒ (Forced B R z b f r ξ ⇒ ⊥ {ℓ})

Decides : S → S → S → S → S → S → S → hProp ℓ
Decides B R z b f α q = ∀[ ξ ∶ S ] (ξ ∈ˢ α) ⇒ (Forced B R z b f q ξ ⊔ Out B R z b f q ξ)

Undecided : S → S → S → S → S → S → S → hProp ℓ
Undecided B R z b f q ξ = (Forced B R z b f q ξ ⇒ ⊥ {ℓ}) ⊓ (Out B R z b f q ξ ⇒ ⊥ {ℓ})

Contradicts : S → S → S → S → S → S → S → S → hProp ℓ
Contradicts B R z b f X Z q = ∃[ ξ ∶ S ] (ξ ∈ˢ X)
  ⊓ (((ξ ∈ˢ Z) ⊓ Out B R z b f q ξ) ⊔ (((ξ ∈ˢ Z) ⇒ ⊥ {ℓ}) ⊓ Forced B R z b f q ξ))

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

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasSeparation )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model lem using ( membership-induction )
  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 equality-reflects equality-realizes Sets.extensional Induction.membership-induction using ( unique )
  private module Checks = Forcing.CheckForcing.FromZFC 𝒮 model lem using ( check; checked )
  private module Cardinals = Forcing.OrdinaryCardinals.FromZFC 𝒮 model lem using ( compose-le )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model using ( inclusion; entry-bounds )
  private module Selection = Forcing.Uniformization.FromZFC 𝒮 model using ( uniformize-formula )
  private module Ranges = Forcing.SurjectionBounds.FromZFC 𝒮 model using ( range; range-reading; range-bound )
  private module Readings = Forcing.PossibleValueTruth.FromZFC 𝒮 model lem using ( module AtGeneric )

  private
    absurd : {A : Type ℓ} → ⟨ ⊥ {ℓ} ⟩ → A
    absurd = ⊥*-rec

    by-cases : {A : Type ℓ} {C : Type ℓ} → Dec A → (A → C) → ((A → ⊥₀) → C) → C
    by-cases (yes a) left right = left a
    by-cases (no a) left right = right a

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    private module Reading = Readings.AtGeneric B R z order U generic using ( module AtBase; module Extension )
    module Extension = Reading.Extension using ( Carrier; ValidName; membership; value; value-membership )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Neg; Dense; below-trans )
    private module Membership = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-lower; membership-dense )
    private module Definitions = Forcing.Definability.AtOrder.WithSeparation.AtGeneric 𝒮 B R z order Sets.hasSeparation lem U generic using ( generic-decide )
    open Generic generic using ( proper; directed )

    module AtBase (b : S) (hb : ⟨ U b ⟩) where

      module Ground = Reading.AtBase.Ground b hb
      open Ground using ( embed )

      Agrees : Extension.ValidName → S → S → hProp ℓ
      Agrees f X Z = ∀[ ξ ∶ S ] (ξ ∈ˢ X)
        ⇒ ((Extension.membership (embed ξ) (Extension.value f) ⇒ (ξ ∈ˢ Z))
          ⊓ ((ξ ∈ˢ Z) ⇒ Extension.membership (embed ξ) (Extension.value f)))

      module AtName (α κ : S) (size : ⟨ CardinalLE B κ ⟩) (f : Extension.ValidName)
        (approximations : (X : S) → ⟨ X ⊆ˢ α ⟩ → ⟨ CardinalLE X κ ⟩ → ⟨ ∃[ Z ∶ S ] Agrees f X Z ⟩) where

        private
          F = fst f
          hbB = fst (proper b hb)

          In : S → hProp ℓ
          In ξ = Extension.membership (embed ξ) (Extension.value f)

          P : S → S → hProp ℓ
          P q ξ = Forced B R z b F q ξ

          O : S → S → hProp ℓ
          O q ξ = Out B R z b F q ξ

          parameters = B ∷ R ∷ z ∷ b ∷ F ∷ []

        private
          canonical : (q ξ : S) → ⟨ P q ξ ⟩ → ⟨ MemForce B R z q (Checks.check b ξ) F ⟩
          canonical q ξ = rec₁ ⟨ MemForce B R z q (Checks.check b ξ) F ⟩isProp
            (λ { (s , checked , member) → subst (λ t → ⟨ MemForce B R z q t F ⟩)
              (Recursion.unique b ξ s (Checks.check b ξ) checked (Checks.checked b ξ)) member })

        member-reading : (ξ : S) → ⟨ ∃[ p ∶ S ] U p ⊓ P p ξ ⟩ → ⟨ In ξ ⟩
        member-reading ξ = rec₁ ⟨ In ξ ⟩isProp
          (λ { (p , hp , forced) → subst (λ v → ⟨ Extension.membership v (Extension.value f) ⟩)
            (Ground.value-reading ξ name (Checks.checked b ξ))
            (subst ⟨_⟩ (sym (Extension.value-membership name f)) ∣ p , hp , canonical p ξ forced ∣₁) })
          where
          name = Ground.checkName ξ

        member-out : (ξ : S) → ⟨ In ξ ⟩ → ⟨ ∃[ p ∶ S ] U p ⊓ P p ξ ⟩
        member-out ξ inside = map₁
          (λ { (p , hp , member) → p , hp , ∣ Checks.check b ξ , Checks.checked b ξ , member ∣₁ })
          (subst ⟨_⟩ (Extension.value-membership name f)
            (subst (λ v → ⟨ Extension.membership v (Extension.value f) ⟩)
              (sym (Ground.value-reading ξ name (Checks.checked b ξ))) inside))
          where
          name = Ground.checkName ξ

        forced-lower : (ξ p q : S) → ⟨ p ∈ˢ B ⟩ → ⟨ Below B R z q p ⟩ → ⟨ P p ξ ⟩ → ⟨ P q ξ ⟩
        forced-lower ξ p q hp hq = map₁ (λ { (s , checked , member) →
          s , checked , Membership.membership-lower s F p q hp hq member })

        out-false : (q ξ : S) → ⟨ U q ⟩ → ⟨ O q ξ ⟩ → ⟨ In ξ ⟩ → ⟨ ⊥ {ℓ} ⟩
        out-false q ξ hq out inside = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (p , hp , forced) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
            (λ { (r , hr , rp , rq) → out r rq (forced-lower ξ p r (fst (proper p hp)) rp forced) })
            (directed p q hp hq) })
          (member-out ξ inside)

        out-from : (q ξ : S) → ⟨ q ∈ˢ B ⟩ → (⟨ P q ξ ⟩ → ⟨ ⊥ {ℓ} ⟩)
          → ⟨ ∃[ r ∶ S ] Below B R z r q ⊓ O r ξ ⟩
        out-from q ξ hq absent = by-cases (lem (∃[ r ∶ S ] Below B R z r q ⊓ O r ξ)) (λ found → found)
          (λ none → absurd (absent ∣ Checks.check b ξ , Checks.checked b ξ ,
            Membership.membership-dense (Checks.check b ξ) F q hq (dense none) ∣₁))
          where
          dense : (⟨ ∃[ r ∶ S ] Below B R z r q ⊓ O r ξ ⟩ → ⊥₀)
            → ⟨ Conditions.Dense (λ r → MemForce B R z r (Checks.check b ξ) F) q ⟩
          dense none r hr = by-cases (lem (∃[ r′ ∶ S ] Below B R z r′ r ⊓ MemForce B R z r′ (Checks.check b ξ) F))
            (λ some → some)
            (λ nothing → absurd (lift (none ∣ r , hr ,
              (λ r′ hr′ forced → lift (nothing ∣ r′ , hr′ , canonical r′ ξ forced ∣₁)) ∣₁)))

        forced-from : (q ξ : S) → (⟨ O q ξ ⟩ → ⟨ ⊥ {ℓ} ⟩)
          → ⟨ ∃[ r ∶ S ] Below B R z r q ⊓ P r ξ ⟩
        forced-from q ξ undecided = by-cases (lem (∃[ r ∶ S ] Below B R z r q ⊓ P r ξ)) (λ found → found)
          (λ none → absurd (undecided (λ r hr forced → lift (none ∣ r , hr , forced ∣₁))))

        private
          decides-defined : Defined (Decides B R z b F α)
          decides-defined = from-reading (Decides B R z b F α)
            (unary decidesSchema (B ∷ R ∷ z ∷ b ∷ F ∷ α ∷ []))
            (λ q → unary-reading decidesSchema (B ∷ R ∷ z ∷ b ∷ F ∷ α ∷ []) q)

          contradicts-defined : (X Z : S) → Defined (Contradicts B R z b F X Z)
          contradicts-defined X Z = from-reading (Contradicts B R z b F X Z)
            (unary contradictsSchema (B ∷ R ∷ z ∷ b ∷ F ∷ X ∷ Z ∷ []))
            (λ q → unary-reading contradictsSchema (B ∷ R ∷ z ∷ b ∷ F ∷ X ∷ Z ∷ []) q)

        decided : (q : S) → ⟨ U q ⟩ → ⟨ Decides B R z b F α q ⟩ → ⟨ ∃[ a ∶ S ] Agrees f α a ⟩
        decided q hq decision = ∣ a , agree ∣₁
          where
          supplier = Sets.hasSeparation α (unary forcedSchema (B ∷ R ∷ z ∷ b ∷ F ∷ q ∷ []))
          a = ℩ supplier
          reading : (ξ : S) → (ξ ∈ˢ a) ≡ ((ξ ∈ˢ α) ⊓ P q ξ)
          reading ξ = ℩-spec supplier ξ
            ∙ cong ((ξ ∈ˢ α) ⊓_) (unary-reading forcedSchema (B ∷ R ∷ z ∷ b ∷ F ∷ q ∷ []) ξ)
          agree : ⟨ Agrees f α a ⟩
          agree ξ hξ =
            (λ inside → rec₁ ⟨ ξ ∈ˢ a ⟩isProp
              (λ { (inl forced) → subst ⟨_⟩ (sym (reading ξ)) (hξ , forced)
                 ; (inr out) → absurd (out-false q ξ hq out inside) })
              (decision ξ hξ)) ,
            (λ ha → member-reading ξ ∣ q , hq , snd (subst ⟨_⟩ (reading ξ) ha) ∣₁)

        module Stuck (p : S) (hp : ⟨ U p ⟩) (never : ⟨ Conditions.Neg (Decides B R z b F α) p ⟩) where

          private
            hpB = fst (proper p hp)
            supplier = Sets.hasSeparation B (unary lowerSchema (B ∷ R ∷ z ∷ p ∷ []))

          L : S
          L = ℩ supplier

          L-reading : (q : S) → (q ∈ˢ L) ≡ ((q ∈ˢ B) ⊓ Below B R z q p)
          L-reading q = ℩-spec supplier q
            ∙ cong ((q ∈ˢ B) ⊓_) (unary-reading lowerSchema (B ∷ R ∷ z ∷ p ∷ []) q)

          witness : (q : S) → ⟨ q ∈ˢ L ⟩
            → ⟨ ∃[ ξ ∶ S ] (ξ ∈ˢ α) ⊓ ((q ∷ ξ ∷ []) ⊨ binary undecidedSchema parameters) ⟩
          witness q hq = by-cases (lem (∃[ ξ ∶ S ] (ξ ∈ˢ α) ⊓ Undecided B R z b F q ξ))
            (map₁ (λ { (ξ , hξ , undecided) → ξ , hξ ,
              subst ⟨_⟩ (sym (binary-reading undecidedSchema parameters q ξ)) undecided }))
            (λ none → absurd (never q (snd (subst ⟨_⟩ (L-reading q) hq)) (decision none)))
            where
            decision : (⟨ ∃[ ξ ∶ S ] (ξ ∈ˢ α) ⊓ Undecided B R z b F q ξ ⟩ → ⊥₀) → ⟨ Decides B R z b F α q ⟩
            decision none ξ hξ = by-cases (lem (P q ξ)) (λ forced → ∣ inl forced ∣₁)
              (λ unforced → by-cases (lem (O q ξ)) (λ out → ∣ inr out ∣₁)
                (λ undecided → absurd (lift (none ∣ ξ , hξ ,
                  (λ forced → lift (unforced forced)) , (λ out → lift (undecided out)) ∣₁))))

          module Chosen (h : S) (function : ⟨ Function L α h ⟩)
            (correct : ⟨ ∀[ q ∶ S ] ∀[ ξ ∶ S ] Entry q ξ h ⇒ ((q ∷ ξ ∷ []) ⊨ binary undecidedSchema parameters) ⟩) where

            X : S
            X = Ranges.range h

            X-below : ⟨ X ⊆ˢ α ⟩
            X-below ξ hξ = rec₁ ⟨ ξ ∈ˢ α ⟩isProp
              (λ { (q , entry) → snd (Functions.entry-bounds L α h q ξ (fst function) entry) })
              (subst ⟨_⟩ (Ranges.range-reading h ξ) hξ)

            X-size : ⟨ CardinalLE X κ ⟩
            X-size = Cardinals.compose-le X L κ (Ranges.range-bound L α h function)
              (Cardinals.compose-le L B κ
                (Functions.inclusion L B (λ q hq → fst (subst ⟨_⟩ (L-reading q) hq))) size)

            module AtAgreement (Z : S) (agree : ⟨ Agrees f X Z ⟩) where

              never-contradicts : (q : S) → ⟨ U q ⟩ → ⟨ Contradicts B R z b F X Z q ⟩ → ⟨ ⊥ {ℓ} ⟩
              never-contradicts q hq = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                (λ { (ξ , hξ , which) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                  (λ { (inl (hZ , out)) → out-false q ξ hq out (snd (agree ξ hξ) hZ)
                     ; (inr (outside , forced)) → outside
                       (fst (agree ξ hξ) (member-reading ξ ∣ q , hq , forced ∣₁)) })
                  which })

              impossible : ⟨ ⊥ {ℓ} ⟩
              impossible = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                (λ { (inl met) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                       (λ { (q , hq , contradiction) → never-contradicts q hq contradiction }) met
                   ; (inr avoided) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                       (λ { (p′ , hp′ , negative) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                         (λ { (q , hq , qp , qp′) → at p′ hp′ negative q hq qp qp′ }) (directed p p′ hp hp′) })
                       avoided })
                (Definitions.generic-decide (Contradicts B R z b F X Z) (contradicts-defined X Z))
                where
                at : (p′ : S) → ⟨ U p′ ⟩ → ⟨ Conditions.Neg (Contradicts B R z b F X Z) p′ ⟩
                  → (q : S) → ⟨ U q ⟩ → ⟨ Below B R z q p ⟩ → ⟨ Below B R z q p′ ⟩ → ⟨ ⊥ {ℓ} ⟩
                at p′ hp′ negative q hq qp qp′ = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                  (λ { (ξ , entry) → decide ξ
                    (subst ⟨_⟩ (sym (Ranges.range-reading h ξ)) ∣ q , entry ∣₁)
                    (subst ⟨_⟩ (binary-reading undecidedSchema parameters q ξ) (correct q ξ entry)) })
                  (fst (snd function) q (subst ⟨_⟩ (sym (L-reading q)) (fst qp , qp)))
                  where
                  p′B = fst (proper p′ hp′)
                  decide : (ξ : S) → ⟨ ξ ∈ˢ X ⟩ → ⟨ Undecided B R z b F q ξ ⟩ → ⟨ ⊥ {ℓ} ⟩
                  decide ξ hξ (unforced , unout) = by-cases (lem (ξ ∈ˢ Z))
                    (λ hZ → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                      (λ { (r , rq , out) → negative r (Conditions.below-trans p′ q r p′B rq qp′)
                        ∣ ξ , hξ , ∣ inl (hZ , out) ∣₁ ∣₁ })
                      (out-from q ξ (fst qp) unforced))
                    (λ outside → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                      (λ { (r , rq , forced) → negative r (Conditions.below-trans p′ q r p′B rq qp′)
                        ∣ ξ , hξ , ∣ inr ((λ h → lift (outside h)) , forced) ∣₁ ∣₁ })
                      (forced-from q ξ unout))

            impossible : ⟨ ⊥ {ℓ} ⟩
            impossible = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
              (λ { (Z , agree) → AtAgreement.impossible Z agree })
              (approximations X X-below X-size)

          impossible : ⟨ ⊥ {ℓ} ⟩
          impossible = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
            (λ { (h , function , correct) → Chosen.impossible h function correct })
            (Selection.uniformize-formula L α (binary undecidedSchema parameters) witness)

        approximated : ⟨ ∃[ a ∶ S ] Agrees f α a ⟩
        approximated = rec₁ squash₁
          (λ { (inl met) → rec₁ squash₁ (λ { (q , hq , decision) → decided q hq decision }) met
             ; (inr avoided) → rec₁ squash₁
               (λ { (p , hp , never) → absurd (Stuck.impossible p hp never) }) avoided })
          (Definitions.generic-decide (Decides B R z b F α) decides-defined)
