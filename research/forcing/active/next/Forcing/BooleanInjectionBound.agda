{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.BooleanInjectionBound {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∧̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.Renaming using ( renameFo )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce )
open import Forcing.PossibleValueSyntax 𝒮 using ( Value; Collision )
open import Forcing.FunctionSyntax 𝒮 using ( functionAt; injectionAt; injectiveAt; CardinalLE )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.FormulaRegularity
open import Forcing.FunctionRenaming 𝒮 using ( injection-renaming )
import Forcing.FormulaCode
import Forcing.ConditionOrder
import Forcing.CCCDenseBound
import Forcing.CheckForcing
import Forcing.CheckBounded
open import Forcing.BooleanFunctionRules 𝒮 using ( typedTotalAt )
import Forcing.BooleanEntryValues
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; _∈ˢ_; _≈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( membership-induction )
  private module Bounded = Forcing.CheckBounded.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection describes using ( module AtOrder )
  private module RawChecks = Forcing.CheckForcing.FromZFC 𝒮 model describes using ( module AtOrder )
  private module EntryValues = Forcing.BooleanEntryValues.FromZFC 𝒮 model describes using ( module AtAlgebra; module Checks )
  private module DenseBounds = Forcing.CCCDenseBound.FromZFC 𝒮 model describes using ( cartesian; module AtOrder )
  module Checks = EntryValues.Checks using ( check; check-name; checked )
  open DenseBounds public using ( cartesian )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    private
      z : S
      z = fst (Lattice.⊥ᴮ L)

    private module Entries = EntryValues.AtAlgebra B L Cm Kc R reading using ( module Order; module WithBase )
    module Order = Entries.Order using ( order )
    module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z Order.order using ( Dense; Neg; below-refl; below-trans )
    private module CheckOrder = RawChecks.AtOrder B R z Order.order using ( equality-reflects )
    private module BoundOrder = Bounded.AtOrder B R z Order.order using ( module WithConstants )
    private module Regularity = Forcing.FormulaRegularity.FromZFC.AtOrder 𝒮 model describes B R z Order.order using ( module Logic; module WithConstants )
    private module Covers = DenseBounds.AtOrder B R z Order.order using ( module AtCondition )
    open Regularity.Logic using ( Regular )

    module WithBase (b : S) (hb : ⟨ b ∈ˢ B ⟩♯) where

      module WithConstants {κ} (K : Type κ) (ν : K → Σ[ t ∶ S ] ⟨ Name B t ⟩♯) where

        module Values = Entries.WithBase.WithConstants b hb K ν using ( entry-reading; module Compiled; module Functions )
        module Functions = Values.Functions using ( injective; typed-total )
        module Compiled = Values.Compiled using ( Forces )
        open Compiled using ( Forces )
        private module Bounds = BoundOrder.WithConstants K (λ c → fst (ν c)) (λ c → snd (ν c)) using ( module AtTerm )
        private module Formulas = Regularity.WithConstants K (λ c → fst (ν c)) (λ c → snd (ν c)) using ( Named; regular )
        private module Renaming = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z K (λ c → fst (ν c)) using ( forces-rename )
        open Formulas using ( Named )

        private
          shift₂ : ∀ {n} → Fin n → Fin (suc (suc n))
          shift₂ i = suc (suc i)

          shift₃ : ∀ {n} → Fin n → Fin (suc (suc (suc n)))
          shift₃ i = suc (shift₂ i)

          named-cons : ∀ {n} (γ : Vec S n) → Named γ → (x : S) → ⟨ Name B x ⟩♯ → Named (x ∷ γ)
          named-cons γ named x hx zero = hx
          named-cons γ named x hx (suc i) = named i

          named-check : ∀ {n} (γ : Vec S n) → Named γ → (x : S) → Named (Checks.check b x ∷ γ)
          named-check γ named x = named-cons γ named (Checks.check b x) (Checks.check-name B b x hb)

        private
          lower-formula : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Named γ → (p q : S)
            → ⟨ p ∈ˢ B ⟩♯ → ⟨ Below B R z q p ⟩♯ → ⟨ Forces φ γ p ⟩♯ → ⟨ Forces φ γ q ⟩♯
          lower-formula φ γ named p q hp hq = Regular.lower (Formulas.regular φ γ named) p q hp hq

        private
          opaque
           unfolding Forces
           conjunction-first : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
             → ⟨ Forces (φ ∧̇ ψ) γ p ⟩♯ → ⟨ Forces φ γ p ⟩♯
           conjunction-first φ ψ γ p = fst

          injection-spelling : ∀ {n} (A D F : Fin n)
            → injectionAt {K = K} A D F ≡ functionAt A D F ∧̇ injectiveAt F
          injection-spelling A D F = refl

          function-component : ∀ {n} (A D F : Fin n) (γ : Vec S n) (p : S)
            → ⟨ Forces (injectionAt A D F) γ p ⟩♯ → ⟨ Forces (functionAt A D F) γ p ⟩♯
          function-component A D F γ p injection = conjunction-first (functionAt A D F) (injectiveAt F) γ p
            (subst {x = Forces (injectionAt A D F) γ p}
              {y = Forces (functionAt A D F ∧̇ injectiveAt F) γ p} ⟨_⟩♯
              (cong (λ φ → Forces φ γ p) (injection-spelling A D F)) injection)

        opaque
          value-formula : ∀ {n} → Fin n → Formula K (suc (suc n))
          value-formula F = entryAt (suc zero) zero (shift₂ F)

          value-formula-reading : ∀ {n} (F : Fin n)
            → value-formula F ≡ entryAt (suc zero) zero (shift₂ F)
          value-formula-reading F = refl

        opaque
          injection-formula : ∀ {n} → Fin n → Fin n → Fin n → Formula K n
          injection-formula A D F = injectionAt A D F

          injection-formula-reading : ∀ {n} (A D F : Fin n)
            → injection-formula A D F ≡ injectionAt A D F
          injection-formula-reading A D F = refl

        private
          total-spelling : ∀ {n} (A D F : Fin n)
            → typedTotalAt {K = K} A D F
              ≡ ∀̇∈ (var A) (∃̇∈ (var (suc D)) (entryAt (suc zero) zero (shift₂ F)))
          total-spelling A D F = refl

        private
          bounded-instance : ∀ {n} (A : Fin n) (γ : Vec S n) → Named γ → (X p : S)
            → lookup A γ ≡ Checks.check b X → ⟨ Below B R z p b ⟩♯
            → (φ : Formula K (suc n)) → ⟨ Forces (∀̇∈ (var A) φ) γ p ⟩♯
            → (y : S) → ⟨ y ∈ˢ X ⟩♯ → ⟨ Forces φ (Checks.check b y ∷ γ) p ⟩♯
          bounded-instance A γ named X p atA below φ all y hy =
            Bounds.AtTerm.universal-out γ named (var A) b X hb atA φ p
              (fst below , fst (snd below)) (snd (snd below)) all y hy

        private
          bounded-witnesses : ∀ {n} (D : Fin n) (γ : Vec S n) → Named γ → (Y p : S)
            → lookup D γ ≡ Checks.check b Y → (φ : Formula K (suc n))
            → ⟨ Forces (∃̇∈ (var D) φ) γ p ⟩♯
            → ⟨ Conditions.Dense (λ q → ∃̄[ x ∶ S ] (x ∈ˢ Y) ∧̃ Forces φ (Checks.check b x ∷ γ) q) p ⟩♯
          bounded-witnesses D γ named Y p atD φ forced =
            Bounds.AtTerm.existential-density γ named (var D) b Y hb atD φ p forced

        private
          dense-map : (p : S) → ⟨ p ∈ˢ B ⟩♯ → (P Q : S → Ω♯ (ℓ-suc ℓ))
            → ((r : S) → ⟨ Below B R z r p ⟩♯ → ⟨ P r ⟩♯ → ⟨ Q r ⟩♯)
            → ⟨ Conditions.Dense P p ⟩♯ → ⟨ Conditions.Dense Q p ⟩♯
          dense-map p hp P Q step dense q hq = map¬¬
            (λ { (r , hr , value) → r , hr , step r (Conditions.below-trans p q r hp hr hq) value })
            (dense q hq)

          bounded-map : (Y : S) (P Q : S → Ω♯ (ℓ-suc ℓ))
            → ((x : S) → ⟨ P x ⟩♯ → ⟨ Q x ⟩♯)
            → ⟨ ∃̄[ x ∶ S ] (x ∈ˢ Y) ∧̃ P x ⟩♯ → ⟨ ∃̄[ x ∶ S ] (x ∈ˢ Y) ∧̃ Q x ⟩♯
          bounded-map Y P Q step = map¬¬ (λ { (x , hx , value) → x , hx , step x value })

        private
          nested-density : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (X Y p : S)
            → lookup A γ ≡ Checks.check b X → lookup D γ ≡ Checks.check b Y
            → ⟨ Below B R z p b ⟩♯ → (φ : Formula K (suc (suc n)))
            → ⟨ Forces (∀̇∈ (var A) (∃̇∈ (var (suc D)) φ)) γ p ⟩♯
            → (y : S) → ⟨ y ∈ˢ X ⟩♯
            → ⟨ Conditions.Dense (λ q → ∃̄[ x ∶ S ] (x ∈ˢ Y) ∧̃ Forces φ
              (Checks.check b x ∷ Checks.check b y ∷ γ) q) p ⟩♯
          nested-density A D γ named X Y p atA atD below φ all y hy =
            bounded-witnesses (suc D) (Checks.check b y ∷ γ) (named-check γ named y) Y p atD φ
              (bounded-instance A γ named X p atA below (∃̇∈ (var (suc D)) φ) all y hy)

        abstract
          total-instances : ∀ {n} (A D F : Fin n) (γ : Vec S n) → Named γ → (X p : S)
            → lookup A γ ≡ Checks.check b X → ⟨ Below B R z p b ⟩♯
            → ⟨ Forces (functionAt A D F) γ p ⟩♯ → (y : S) → ⟨ y ∈ˢ X ⟩♯
            → ⟨ Forces (∃̇∈ (var (suc D)) (entryAt (suc zero) zero (shift₂ F))) (Checks.check b y ∷ γ) p ⟩♯
          total-instances {n} A D F γ named X p atA below function y hy =
            bounded-instance A γ named X p atA below body
              (subst ⟨_⟩♯ (cong (λ φ → Forces φ γ p) (total-spelling A D F))
                (Functions.typed-total A D F γ named p (fst below , fst (snd below)) function)) y hy
            where
            body : Formula K (suc n)
            body = ∃̇∈ (var (suc D)) (entryAt (suc zero) zero (shift₂ F))

          total-density : ∀ {n} (A D F : Fin n) (γ : Vec S n) → Named γ → (X Y p : S)
            → lookup A γ ≡ Checks.check b X → lookup D γ ≡ Checks.check b Y
            → ⟨ Below B R z p b ⟩♯ → ⟨ Forces (functionAt A D F) γ p ⟩♯
            → (y : S) → ⟨ y ∈ˢ X ⟩♯
            → ⟨ Conditions.Dense (λ q → ∃̄[ x ∶ S ] (x ∈ˢ Y) ∧̃ Value B R z b (lookup F γ) q y x) p ⟩♯
          total-density {n} A D F γ named X Y p atA atD below function y hy =
            dense-map p (fst below) source target step
              (nested-density A D γ named X Y p atA atD below (value-formula F)
                (subst ⟨_⟩♯ (cong (λ φ → Forces φ γ p) (total-spelling A D F
                    ∙ cong (λ φ → ∀̇∈ (var A) (∃̇∈ (var (suc D)) φ)) (sym (value-formula-reading F))))
                  (Functions.typed-total A D F γ named p (fst below , fst (snd below)) function)) y hy)
            where
            at-source : S → S → Ω♯ (ℓ-suc ℓ)
            at-source r x = Forces (value-formula F)
              (Checks.check b x ∷ Checks.check b y ∷ γ) r

            at-target : S → S → Ω♯ (ℓ-suc ℓ)
            at-target r x = Value B R z b (lookup F γ) r y x

            source target : S → Ω♯ (ℓ-suc ℓ)
            source r = ∃̄[ x ∶ S ] (x ∈ˢ Y) ∧̃ at-source r x
            target r = ∃̄[ x ∶ S ] (x ∈ˢ Y) ∧̃ at-target r x

            step : (r : S) → ⟨ Below B R z r p ⟩♯ → ⟨ source r ⟩♯ → ⟨ target r ⟩♯
            step r hr = bounded-map Y (at-source r) (at-target r) (λ x → subst {x = at-source r x} {y = at-target r x} ⟨_⟩♯
              (cong (λ φ → Forces φ (Checks.check b x ∷ Checks.check b y ∷ γ) r)
                (value-formula-reading F)
              ∙ Values.entry-reading (suc zero) zero (shift₂ F)
                (Checks.check b x ∷ Checks.check b y ∷ γ)
                (named-check (Checks.check b y ∷ γ) (named-check γ named y) x)
                y x r refl refl (Conditions.below-trans b p r hb hr below)))

          ground-injective : ∀ {n} (A D F i j k : Fin n) (γ : Vec S n) → Named γ → (u v w p : S)
            → lookup i γ ≡ Checks.check b u → lookup j γ ≡ Checks.check b v → lookup k γ ≡ Checks.check b w
            → ⟨ Below B R z p b ⟩♯ → ⟨ Forces (injectionAt A D F) γ p ⟩♯
            → ⟨ Value B R z b (lookup F γ) p u w ⟩♯ → ⟨ Value B R z b (lookup F γ) p v w ⟩♯ → u ≡ v
          ground-injective A D F i j k γ named u v w p atI atJ atK below injection left right =
            CheckOrder.equality-reflects b hb u v (Checks.check b u) (Checks.check b v) p
              (Checks.checked b u) (Checks.checked b v) below
              (subst {x = EqForce B R z p (lookup i γ) (lookup j γ)}
                {y = EqForce B R z p (Checks.check b u) (Checks.check b v)} ⟨_⟩♯
                (cong₂ (EqForce B R z p) atI atJ)
                (Functions.injective A D F i j k γ named p (fst below , fst (snd below)) injection
                  (subst {x = Value B R z b (lookup F γ) p u w}
                    {y = Forces (entryAt i k F) γ p} ⟨_⟩♯
                    (sym (Values.entry-reading i k F γ named u w p atI atK below)) left)
                  (subst {x = Value B R z b (lookup F γ) p v w}
                    {y = Forces (entryAt j k F) γ p} ⟨_⟩♯
                    (sym (Values.entry-reading j k F γ named v w p atJ atK below)) right)))

          lifted-ground-injective : ∀ {n m} (ρ : Fin n → Fin m) (A D F : Fin n) (i j k : Fin m)
            → (γ : Vec S n) → Named γ → (δ : Vec S m) → Named δ
            → ((a : Fin n) → lookup (ρ a) δ ≡ lookup a γ) → (u v w p q : S)
            → lookup i δ ≡ Checks.check b u → lookup j δ ≡ Checks.check b v → lookup k δ ≡ Checks.check b w
            → ⟨ Below B R z p b ⟩♯ → ⟨ Below B R z q p ⟩♯ → ⟨ Forces (injectionAt A D F) γ p ⟩♯
            → ⟨ Value B R z b (lookup F γ) q u w ⟩♯ → ⟨ Value B R z b (lookup F γ) q v w ⟩♯ → u ≡ v
          lifted-ground-injective ρ A D F i j k γ named δ valid agree u v w p q atI atJ atK below hq injection left right =
            ground-injective (ρ A) (ρ D) (ρ F) i j k δ valid u v w q atI atJ atK
              (Conditions.below-trans b p q hb hq below) transported
              (subst ⟨_⟩♯ (cong (λ f → Value B R z b f q u w) (sym (agree F))) left)
              (subst ⟨_⟩♯ (cong (λ f → Value B R z b f q v w) (sym (agree F))) right)
            where
            transported : ⟨ Forces (injectionAt (ρ A) (ρ D) (ρ F)) δ q ⟩♯
            transported = subst {x = Forces (injection-formula A D F) γ q}
              {y = Forces (injectionAt (ρ A) (ρ D) (ρ F)) δ q} ⟨_⟩♯
              (sym (Renaming.forces-rename ρ (injection-formula A D F) δ γ agree q)
                ∙ cong (λ φ → Forces φ δ q)
                  (cong (renameFo ρ) (injection-formula-reading A D F) ∙ injection-renaming ρ A D F))
              (lower-formula (injection-formula A D F) γ named p q (fst below) hq
                (subst {x = Forces (injectionAt A D F) γ p}
                  {y = Forces (injection-formula A D F) γ p} ⟨_⟩♯
                  (cong (λ φ → Forces φ γ p) (sym (injection-formula-reading A D F))) injection))

          no-collision : ∀ {n} (A D F : Fin n) (γ : Vec S n) → Named γ → (X Y p : S)
            → ⟨ Below B R z p b ⟩♯ → ⟨ Forces (injectionAt A D F) γ p ⟩♯
            → ⟨ Conditions.Neg (Collision B R z b (lookup F γ) Y X) p ⟩♯
          no-collision {n} A D F γ named X Y p below injection q hq =
            rec¬¬ ⊥̃ (λ { (x , ys) → rec¬¬ ⊥̃
              (λ { (y , vs) → rec¬¬ ⊥̃
                (λ { (v , hx , hy , hv , distinct , left , right) → collision x y v distinct left right }) vs }) ys })
            where
            atBase : ⟨ Below B R z q b ⟩♯
            atBase = Conditions.below-trans b p q hb hq below

            collision : (x y v : S) → (⟨ y ≈ˢ v ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯)
              → ⟨ Value B R z b (lookup F γ) q y x ⟩♯ → ⟨ Value B R z b (lookup F γ) q v x ⟩♯
              → ⟨ ⊥̃ {ℓ} ⟩♯
            collision x y v distinct left right = distinct (equality-realizes y v
              (lifted-ground-injective shift₃ A D F (suc zero) zero (shift₂ zero)
                γ named δ valid (λ i → refl) y v x p q refl refl refl below hq injection left right))
              where
              δ : Vec S (suc (suc (suc n)))
              δ = Checks.check b v ∷ Checks.check b y ∷ Checks.check b x ∷ γ

              valid : Named δ
              valid = named-check (Checks.check b y ∷ Checks.check b x ∷ γ)
                (named-check (Checks.check b x ∷ γ) (named-check γ named x) y) v


          injection-bound : ∀ {n} (A D F : Fin n) (γ : Vec S n) → Named γ → (X Y p μ κ : S)
            → lookup A γ ≡ Checks.check b X → lookup D γ ≡ Checks.check b Y
            → ⟨ Below B R z p b ⟩♯ → ⟨ Forces (injectionAt A D F) γ p ⟩♯
            → ⟨ CountableChainCondition μ B R z ⟩♯ → ⟨ CardinalLE Y κ ⟩♯
            → ⟨ CardinalLE X (cartesian κ μ) ⟩♯
          injection-bound A D F γ named X Y p μ κ atA atD below injection chain indexed =
            Bound.injection-bound μ κ chain indexed (no-collision A D F γ named X Y p below injection)
            where
            module Bound = Covers.AtCondition b (lookup F γ) p Y X (fst below , fst (snd below)) (total-density A D F γ named X Y p atA atD below (function-component A D F γ p injection)) using ( injection-bound )
