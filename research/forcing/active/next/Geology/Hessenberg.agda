{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.Hessenberg {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; binary; binary-reading; unary; unary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE; cardinalLEAt )
open import Forcing.CardinalSyntax 𝒮 using ( Cardinal )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Products 𝒮 using ( Product; Cartesian; cartesianAt )
open import Forcing.SurjectionBounds 𝒮 using ( inverseFormula; inverse-formula-reading )
open import Forcing.RecursionSyntax 𝒮 using ( Coverage )
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryOperations
import Forcing.OrdinaryCardinals
import Forcing.SetFunctions
import Forcing.CountableInsert
import Forcing.OmegaCardinal
import Forcing.FiniteProducts
import Forcing.ProductBounds
import Forcing.CanonicalPairOrder
import Forcing.InitialOrderBounds
import Forcing.WellOrderCollapse
import Forcing.BoundedInduction
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  one : ∀ {n} → Fin (2 + n)
  one = suc zero
  two : ∀ {n} → Fin (3 + n)
  two = suc one
  three : ∀ {n} → Fin (4 + n)
  three = suc two
  four : ∀ {n} → Fin (5 + n)
  four = suc three

Shift : S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Shift ω m g x y = (((x ∈ˢ ω) ⇒̃ ⊥̃) ∧̃ (((x ≈ˢ m) ⇒̃ ⊥̃) ∧̃ (y ≈ˢ x)))
  ∨̄ (((x ∈ˢ ω) ∧̃ Entry x y g) ∨̄ ((x ≈ˢ m) ∧̃ Entry ω y g))

Square : S → S → Ω♯ (ℓ-suc ℓ)
Square ω β = (ω ⊆ˢ β) ⇒̃ (∀̃[ P ∶ S ] Cartesian β β P ⇒̃ CardinalLE P β)

private
  shiftSchema : Formula S 5
  shiftSchema = (((var zero ∈̇ var two) ⇒̇ ⊥̇) ∧̇ (((var zero ≐ var three) ⇒̇ ⊥̇) ∧̇ (var one ≐ var zero)))
    ∨̇ (((var zero ∈̇ var two) ∧̇ entryAt zero one four) ∨̇ ((var zero ≐ var three) ∧̇ entryAt two one four))

  squareSchema : Formula S 2
  squareSchema = ∀̇∈ (var one) (var zero ∈̇ var one)
    ⇒̇ ∀̇ (cartesianAt one one zero ⇒̇ cardinalLEAt zero one)

shiftFormula : S → S → S → Formula S 2
shiftFormula ω m g = binary shiftSchema (ω ∷ m ∷ g ∷ [])

shift-reading : (ω m g x y : S) → ((x ∷ y ∷ []) ⊨ shiftFormula ω m g) ≡ Shift ω m g x y
shift-reading ω m g x y = binary-reading shiftSchema (ω ∷ m ∷ g ∷ []) x y

squareFormula : S → Formula S 1
squareFormula ω = unary squareSchema (ω ∷ [])

square-reading : (ω β : S) → ((β ∷ []) ⊨ squareFormula ω) ≡ Square ω β
square-reading ω β = unary-reading squareSchema (ω ∷ []) β

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( ω; omega-natural; successor; successor-spec; no-self-member; omega-successor )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( trichotomy; member-ordinal; successor-ordinal; omega-ordinal )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional )
  private module Cardinals = Forcing.OrdinaryCardinals.FromZFC 𝒮 model describes using ( compose-le; order-injection )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( inclusion; entry-bounds; module Defined )
  private module Inserts = Forcing.CountableInsert.FromZFC 𝒮 model describes using ( module OnNaturals )
  private module Omega = Forcing.OmegaCardinal.FromZFC 𝒮 model describes using ( module OnNaturals )
  private module Finites = Forcing.FiniteProducts.FromZFC 𝒮 model describes using ( module OnNaturals )
  private module Products = Forcing.ProductBounds.FromZFC 𝒮 model describes using ( cartesian; cartesian-reading; product-bound )
  private module PairOrders = Forcing.CanonicalPairOrder.FromZFC 𝒮 model describes using ( module OnOrdinal )
  private module Initial = Forcing.InitialOrderBounds.FromZFC 𝒮 model describes using ( predecessors; predecessor-reading )
  private module Collapses = Forcing.WellOrderCollapse.FromZFC 𝒮 model describes using ( module On )
  private module Induction = Forcing.BoundedInduction.FromZFC 𝒮 model describes using ( formula-induction )
  private module Countable = Inserts.OnNaturals Naturals.ω Naturals.omega-natural using ( successor-bound )
  private module Infinite = Omega.OnNaturals Naturals.ω Naturals.omega-natural using ( no-finite-injection )
  private module Squares = Finites.OnNaturals Naturals.ω Naturals.omega-natural using ( finite-square-bound )
  open Naturals using ( ω; successor )
  open Products using ( cartesian; cartesian-reading )

  private
    successor-in : (x y : S) → ⟨ (y ∈ˢ x) ∨̄ (y ≈ˢ x) ⟩♯ → ⟨ y ∈ˢ successor x ⟩♯
    successor-in x y = subst ⟨_⟩♯ (sym (Naturals.successor-spec x y))

    successor-out : (x y : S) → ⟨ y ∈ˢ successor x ⟩♯ → ⟨ (y ∈ˢ x) ∨̄ (y ≈ˢ x) ⟩♯
    successor-out x y = subst ⟨_⟩♯ (Naturals.successor-spec x y)

    absurd : ∀ {ℓa} {A : Type ℓa} → ⟨ ⊥̃ {ℓ} ⟩♯ → A
    absurd = ⊥*-rec

    trichotomy : (A B : S) → ⟨ Ordinal A ⟩♯ → ⟨ Ordinal B ⟩♯
      → ⟨ ¬¬♯ (⟨ A ≈ˢ B ⟩♯ ⊎ (⟨ A ∈ˢ B ⟩♯ ⊎ ⟨ B ∈ˢ A ⟩♯)) ⟩♯
    trichotomy A B ordinalA ordinalB = rec¬¬ (¬¬♯ _)
      (λ { (inl same) → ∣ inl same ∣¬¬ ; (inr rest) → map¬¬ inr rest })
      (Ordinals.trichotomy A B ordinalA ordinalB)

  module Shifted (m g : S) (sub : ⟨ ω ⊆ˢ m ⟩♯) (injection : ⟨ Injection (successor ω) ω g ⟩♯) where

    private
      φ = shiftFormula ω m g
      coverage = fst (snd (fst injection))
      functional = snd (snd (fst injection))
      injective = snd injection

      value : (x : S) → ⟨ x ∈ˢ successor ω ⟩♯ → ⟨ ∃̄[ y ∶ S ] Entry x y g ⟩♯
      value = coverage

      typed : (x y : S) → ⟨ Entry x y g ⟩♯ → ⟨ y ∈ˢ ω ⟩♯
      typed x y entry = snd (Functions.entry-bounds (successor ω) ω g x y (fst (fst injection)) entry)

      top : ⟨ ω ∈ˢ successor ω ⟩♯
      top = successor-in ω ω ∣ inr (equality-realizes ω ω refl) ∣¬¬

      natural-in : (x : S) → ⟨ x ∈ˢ ω ⟩♯ → ⟨ x ∈ˢ successor ω ⟩♯
      natural-in x hx = successor-in ω x ∣ inl hx ∣¬¬

      self : (x : S) → ⟨ x ∈ˢ ω ⟩♯ → ⟨ x ≈ˢ m ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      self x hx same = Naturals.no-self-member m
        (sub m (subst (λ w → ⟨ w ∈ˢ ω ⟩♯) (equality-reflects x m same) hx))

    module Graph = Functions.Defined (successor m) m φ using ( graph; entry-reading; function )

    total : (x : S) → ⟨ x ∈ˢ successor m ⟩♯ → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ m) ∧̃ ((x ∷ y ∷ []) ⊨ φ) ⟩♯
    total x hx = byCases (x ≈ˢ m) target
      (λ same → map¬¬ (λ { (y , entry) → y , sub y (typed ω y entry) ,
        subst ⟨_⟩♯ (sym (shift-reading ω m g x y)) ∣ inr ∣ inr (same , entry) ∣¬¬ ∣¬¬ }) (value ω top))
      λ different → byCases (x ∈ˢ ω) target
        (λ hω → map¬¬ (λ { (y , entry) → y , sub y (typed x y entry) ,
          subst ⟨_⟩♯ (sym (shift-reading ω m g x y)) ∣ inr ∣ inl (hω , entry) ∣¬¬ ∣¬¬ }) (value x (natural-in x hω)))
        λ outside → rec¬¬ target
          (λ { (inl hm) → ∣ x , hm , subst ⟨_⟩♯ (sym (shift-reading ω m g x x))
                 ∣ inl (outside , different , equality-realizes x x refl) ∣¬¬ ∣¬¬
             ; (inr same) → absurd (different same) })
          (successor-out m x hx)
      where
      target = ∃̄[ y ∶ S ] (y ∈ˢ m) ∧̃ ((x ∷ y ∷ []) ⊨ φ)

    unique : (x y z : S) → ⟨ x ∈ˢ successor m ⟩♯ → ⟨ (x ∷ y ∷ []) ⊨ φ ⟩♯ → ⟨ (x ∷ z ∷ []) ⊨ φ ⟩♯ → ⟨ y ≈ˢ z ⟩♯
    unique x y z _ hy hz = rec¬¬ (y ≈ˢ z)
      (λ { (inl (outside , different , yx)) → rec¬¬ (y ≈ˢ z)
             (λ { (inl (_ , _ , zx)) → equality-realizes y z
                    (equality-reflects y x yx ∙ sym (equality-reflects z x zx))
                ; (inr rest) → rec¬¬ (y ≈ˢ z)
                  (λ { (inl (hω , _)) → absurd (outside hω)
                     ; (inr (same , _)) → absurd (different same) }) rest })
             (subst ⟨_⟩♯ (shift-reading ω m g x z) hz)
         ; (inr rest) → rec¬¬ (y ≈ˢ z)
           (λ { (inl (hω , ey)) → rec¬¬ (y ≈ˢ z)
                  (λ { (inl (outside , _ , _)) → absurd (outside hω)
                     ; (inr rest′) → rec¬¬ (y ≈ˢ z)
                       (λ { (inl (_ , ez)) → functional x y z (ey , ez)
                          ; (inr (same , _)) → absurd (self x hω same) }) rest′ })
                  (subst ⟨_⟩♯ (shift-reading ω m g x z) hz)
              ; (inr (same , ey)) → rec¬¬ (y ≈ˢ z)
                  (λ { (inl (_ , different , _)) → absurd (different same)
                     ; (inr rest′) → rec¬¬ (y ≈ˢ z)
                       (λ { (inl (hω , _)) → absurd (self x hω same)
                          ; (inr (_ , ez)) → functional ω y z (ey , ez) }) rest′ })
                  (subst ⟨_⟩♯ (shift-reading ω m g x z) hz) })
           rest })
      (subst ⟨_⟩♯ (shift-reading ω m g x y) hy)

    private
      reading : (x y : S) → ⟨ Entry x y Graph.graph ⟩♯ → ⟨ Shift ω m g x y ⟩♯
      reading x y entry = subst ⟨_⟩♯ (shift-reading ω m g x y)
        (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading x y) entry)))

    injectiveShift : (x x′ y : S) → ⟨ Entry x y Graph.graph ⟩♯ → ⟨ Entry x′ y Graph.graph ⟩♯ → ⟨ x ≈ˢ x′ ⟩♯
    injectiveShift x x′ y ex ex′ = rec¬¬ (x ≈ˢ x′)
      (λ { (inl (outside , _ , yx)) → rec¬¬ (x ≈ˢ x′)
             (λ { (inl (_ , _ , yx′)) → equality-realizes x x′
                    (sym (equality-reflects y x yx) ∙ equality-reflects y x′ yx′)
                ; (inr rest) → rec¬¬ (x ≈ˢ x′)
                  (λ { (inl (_ , e)) → absurd (outside (subst (λ w → ⟨ w ∈ˢ ω ⟩♯)
                         (equality-reflects y x yx) (typed x′ y e)))
                     ; (inr (_ , e)) → absurd (outside (subst (λ w → ⟨ w ∈ˢ ω ⟩♯)
                         (equality-reflects y x yx) (typed ω y e))) }) rest })
             (reading x′ y ex′)
         ; (inr rest) → rec¬¬ (x ≈ˢ x′)
           (λ { (inl (hω , e)) → rec¬¬ (x ≈ˢ x′)
                  (λ { (inl (outside′ , _ , yx′)) → absurd (outside′ (subst (λ w → ⟨ w ∈ˢ ω ⟩♯)
                         (equality-reflects y x′ yx′) (typed x y e)))
                     ; (inr rest′) → rec¬¬ (x ≈ˢ x′)
                       (λ { (inl (_ , e′)) → injective x x′ y (e , e′)
                          ; (inr (same′ , e′)) → absurd (Naturals.no-self-member ω
                              (subst (λ w → ⟨ w ∈ˢ ω ⟩♯) (equality-reflects x ω (injective x ω y (e , e′))) hω)) })
                       rest′ })
                  (reading x′ y ex′)
              ; (inr (same , e)) → rec¬¬ (x ≈ˢ x′)
                  (λ { (inl (outside′ , _ , yx′)) → absurd (outside′ (subst (λ w → ⟨ w ∈ˢ ω ⟩♯)
                         (equality-reflects y x′ yx′) (typed ω y e)))
                     ; (inr rest′) → rec¬¬ (x ≈ˢ x′)
                       (λ { (inl (hω′ , e′)) → absurd (Naturals.no-self-member ω
                              (subst (λ w → ⟨ w ∈ˢ ω ⟩♯) (equality-reflects x′ ω (injective x′ ω y (e′ , e))) hω′))
                          ; (inr (same′ , _)) → equality-realizes x x′
                              (equality-reflects x m same ∙ sym (equality-reflects x′ m same′)) })
                       rest′ })
                  (reading x′ y ex′) })
           rest })
      (reading x y ex)

    shifted : ⟨ Injection (successor m) m Graph.graph ⟩♯
    shifted = Graph.function total unique , λ x x′ y (ex , ex′) → injectiveShift x x′ y ex ex′

  shift : (m : S) → ⟨ ω ⊆ˢ m ⟩♯ → ⟨ CardinalLE (successor m) m ⟩♯
  shift m sub = map¬¬ (λ { (g , injection) → Shifted.Graph.graph m g sub injection , Shifted.shifted m g sub injection })
    (Countable.successor-bound ω (Functions.inclusion ω ω (λ x hx → hx)))

  infinite-limit : (D β : S) → ⟨ Cardinal D ⟩♯ → ⟨ ω ⊆ˢ D ⟩♯ → ⟨ β ∈ˢ D ⟩♯ → ⟨ successor β ∈ˢ D ⟩♯
  infinite-limit D β (ordinal , least) sub hβ = rec¬¬ (successor β ∈ˢ D)
    (λ { (inl same) → absurd (least β hβ (subst (λ w → ⟨ CardinalLE w β ⟩♯)
           (equality-reflects (successor β) D same) (shift β (omega-below same))))
       ; (inr (inl below) ) → below
       ; (inr (inr above)) → rec¬¬ (successor β ∈ˢ D)
         (λ { (inl hD) → absurd (Naturals.no-self-member D (ordinal-transitive D ordinal β hβ D hD))
            ; (inr same) → absurd (Naturals.no-self-member D
                (subst (λ w → ⟨ w ∈ˢ D ⟩♯) (sym (equality-reflects D β same)) hβ)) })
         (successor-out β D above) })
    (trichotomy (successor β) D (Ordinals.successor-ordinal β ordinalβ) ordinal)
    where
    ordinalβ = Ordinals.member-ordinal D β ordinal hβ
    omega-below : ⟨ successor β ≈ˢ D ⟩♯ → ⟨ ω ⊆ˢ β ⟩♯
    omega-below same n hn = rec¬¬ (n ∈ˢ β)
      (λ { (inl hn′) → hn′
         ; (inr nβ) → absurd (Naturals.no-self-member D (sub D
             (subst (λ w → ⟨ w ∈ˢ ω ⟩♯) (equality-reflects (successor β) D same)
               (Naturals.omega-successor β (subst (λ w → ⟨ w ∈ˢ ω ⟩♯) (equality-reflects n β nβ) hn))))) })
      (successor-out β n (subst (λ w → ⟨ n ∈ˢ w ⟩♯) (sym (equality-reflects (successor β) D same)) (sub n hn)))

  module Bound (κ X W : S) (cardinal : ⟨ Cardinal κ ⟩♯) (order : ⟨ WellOrder X W ⟩♯)
    (small : (x : S) → ⟨ x ∈ˢ X ⟩♯
      → ⟨ ∃̄[ α ∶ S ] (α ∈ˢ κ) ∧̃ CardinalLE (Initial.predecessors X W x) α ⟩♯) where

    private module Order = Collapses.On X W order using ( hasCollapse; module FromGraph; module Syntax; module Range )

    module AtGraph (F : S) (good : ⟨ Order.Syntax.Graph X Order.Range.rangeStep F ⟩♯) (coverage : ⟨ Coverage F X ⟩♯) where

      private module Original = Order.FromGraph F good coverage using ( domain; functional; injective; member-out; value-ordinal; collapse )

      module AtValue (x t : S) (root : ⟨ Entry x t F ⟩♯) where

        private
          P = Initial.predecessors X W x
        private module Inverse = Functions.Defined t P (inverseFormula F) using ( entry-reading; function; graph )

        private
          total : (z : S) → ⟨ z ∈ˢ t ⟩♯
            → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ P) ∧̃ ((z ∷ y ∷ []) ⊨ inverseFormula F) ⟩♯
          total z hz = map¬¬ (λ { (y , hy , before , entry) → y ,
            subst ⟨_⟩♯ (sym (Initial.predecessor-reading X W x y)) (hy , before) ,
            subst ⟨_⟩♯ (sym (inverse-formula-reading F z y)) entry }) (Original.member-out x t z root hz)

          unique : (z y v : S) → ⟨ z ∈ˢ t ⟩♯ → ⟨ (z ∷ y ∷ []) ⊨ inverseFormula F ⟩♯
            → ⟨ (z ∷ v ∷ []) ⊨ inverseFormula F ⟩♯ → ⟨ y ≈ˢ v ⟩♯
          unique z y v hz hy hv = equality-realizes y v (Original.injective y v z z
            (subst ⟨_⟩♯ (inverse-formula-reading F z y) hy)
            (subst ⟨_⟩♯ (inverse-formula-reading F z v) hv) refl)

          inverse-injection : ⟨ Injection t P Inverse.graph ⟩♯
          inverse-injection = Inverse.function total unique , λ z v y (hz , hv) → equality-realizes z v
            (Original.functional y z v
              (subst ⟨_⟩♯ (inverse-formula-reading F z y)
                (snd (snd (subst ⟨_⟩♯ (Inverse.entry-reading z y) hz))))
              (subst ⟨_⟩♯ (inverse-formula-reading F v y)
                (snd (snd (subst ⟨_⟩♯ (Inverse.entry-reading v y) hv)))))

          hx = Original.domain x t root
          ordinal = Original.value-ordinal x hx t root

        below : ⟨ t ∈ˢ κ ⟩♯
        below = rec¬¬ (t ∈ˢ κ)
          (λ { (α , hα , bound) → let tα = Cardinals.compose-le t P α ∣ Inverse.graph , inverse-injection ∣¬¬ bound
            in rec¬¬ (t ∈ˢ κ)
              (λ { (inl same) → absurd (snd cardinal α hα
                     (subst (λ w → ⟨ CardinalLE w α ⟩♯) (equality-reflects t κ same) tα))
                 ; (inr (inl hκ)) → hκ
                 ; (inr (inr above)) → absurd (snd cardinal α hα (Cardinals.compose-le κ t α
                     (Cardinals.order-injection κ t ordinal ∣ inr above ∣¬¬) tα)) })
              (trichotomy t κ ordinal (fst cardinal)) })
          (small x hx)

      injection : ⟨ Injection X κ F ⟩♯
      injection =
        ((λ p hp → rec¬¬ (¬¬♯ _)
            (λ { (x , rest) → map¬¬ (λ { (t , hx , pair) → x , ∣ t , hx ,
              AtValue.below x t ∣ p , hp , pair ∣¬¬ , pair ∣¬¬ }) rest })
            (fst Original.collapse p hp)) ,
         coverage ,
         λ x s t (es , et) → equality-realizes s t (Original.functional x s t es et)) ,
        λ x y t (ex , ey) → equality-realizes x y (Original.injective x y t t ex ey refl)

    bound : ⟨ CardinalLE X κ ⟩♯
    bound = map¬¬ (λ { (F , good , coverage , _) → F , AtGraph.injection F good coverage }) Order.hasCollapse

  cardinal-order-bound : (κ X W : S) → ⟨ Cardinal κ ⟩♯ → ⟨ WellOrder X W ⟩♯
    → ((x : S) → ⟨ x ∈ˢ X ⟩♯ → ⟨ ∃̄[ α ∶ S ] (α ∈ˢ κ) ∧̃ CardinalLE (Initial.predecessors X W x) α ⟩♯)
    → ⟨ CardinalLE X κ ⟩♯
  cardinal-order-bound κ X W cardinal order small = Bound.bound κ X W cardinal order small

  private
    cartesian-law : (β : S) → ⟨ Cartesian β β (cartesian β β) ⟩♯
    cartesian-law β q = subst ⟨_⟩♯ (cartesian-reading β β q) , subst ⟨_⟩♯ (sym (cartesian-reading β β q))

    cartesian-unique : (β P : S) → ⟨ Cartesian β β P ⟩♯ → P ≡ cartesian β β
    cartesian-unique β P law = Sets.extensional (λ q → Ω♯≡
      (λ hq → snd (cartesian-law β q) (fst (law q) hq))
      (λ hq → snd (law q) (fst (cartesian-law β q) hq)))

    infinite-from : (β γ : S) → ⟨ Ordinal γ ⟩♯ → ⟨ ω ⊆ˢ β ⟩♯ → ⟨ CardinalLE β γ ⟩♯ → ⟨ ω ⊆ˢ γ ⟩♯
    infinite-from β γ ordinal sub le = rec¬¬ (ω ⊆ˢ γ)
      (λ { (inl same) → λ n hn → subst (λ w → ⟨ n ∈ˢ w ⟩♯) (sym (equality-reflects γ ω same)) hn
         ; (inr (inl finite)) → absurd (Infinite.no-finite-injection γ finite
             (Cardinals.compose-le ω β γ (Functions.inclusion ω β sub) le))
         ; (inr (inr hω)) → ordinal-transitive γ ordinal ω hω })
      (trichotomy γ ω ordinal Ordinals.omega-ordinal)

  module Step (β : S) (ordinal : ⟨ Ordinal β ⟩♯) (sub : ⟨ ω ⊆ˢ β ⟩♯)
    (ih : (γ : S) → ⟨ γ ∈ˢ β ⟩♯ → ⟨ ω ⊆ˢ γ ⟩♯ → ⟨ CardinalLE (cartesian γ γ) γ ⟩♯) where

    private
      predecessors-small : (cardinal : ⟨ Cardinal β ⟩♯) → (p : S)
        → ⟨ p ∈ˢ PairOrders.OnOrdinal.carrier β ordinal ⟩♯
        → ⟨ ∃̄[ α ∶ S ] (α ∈ˢ β) ∧̃ CardinalLE (Initial.predecessors
          (PairOrders.OnOrdinal.carrier β ordinal) (PairOrders.OnOrdinal.relation β ordinal) p) α ⟩♯
      predecessors-small cardinal p hp = rec¬¬ target
        (λ { (m , hm , square) → let
            ordinalm = Ordinals.member-ordinal β m ordinal hm
            m⁺ = successor m
            included = Functions.inclusion (Initial.predecessors carrier relation p) (cartesian m⁺ m⁺)
              (λ r hr → let body = subst ⟨_⟩♯ (Initial.predecessor-reading carrier relation p r) hr
                in subst ⟨_⟩♯ (sym (cartesian-reading m⁺ m⁺ r)) (square r (fst body) (snd body)))
          in rec¬¬ target
            (λ { (inl same) → infinite m hm ordinalm included
                   (λ n hn → subst (λ w → ⟨ n ∈ˢ w ⟩♯) (sym (equality-reflects m ω same)) hn)
               ; (inr (inl finite)) → map¬¬
                   (λ { (k , hk , le) → k , sub k hk , Cardinals.compose-le _ _ k included le })
                   (Squares.finite-square-bound m⁺ (Naturals.omega-successor m finite))
               ; (inr (inr hω)) → infinite m hm ordinalm included (ordinal-transitive m ordinalm ω hω) })
            (trichotomy m ω ordinalm Ordinals.omega-ordinal) })
        (PairOrders.OnOrdinal.predecessor-square β ordinal p hp)
        where
        target = ∃̄[ α ∶ S ] (α ∈ˢ β) ∧̃ CardinalLE (Initial.predecessors (PairOrders.OnOrdinal.carrier β ordinal) (PairOrders.OnOrdinal.relation β ordinal) p) α
        carrier = PairOrders.OnOrdinal.carrier β ordinal
        relation = PairOrders.OnOrdinal.relation β ordinal
        infinite : (m : S) → ⟨ m ∈ˢ β ⟩♯ → ⟨ Ordinal m ⟩♯
          → ⟨ CardinalLE (Initial.predecessors carrier relation p) (cartesian (successor m) (successor m)) ⟩♯
          → ⟨ ω ⊆ˢ m ⟩♯
          → ⟨ ∃̄[ α ∶ S ] (α ∈ˢ β) ∧̃ CardinalLE (Initial.predecessors carrier relation p) α ⟩♯
        infinite m hm ordinalm included subm = ∣ m , hm ,
          Cardinals.compose-le _ _ m included
            (Cardinals.compose-le _ (cartesian m m) m
              (Products.product-bound (successor m) (successor m) m m (shift m subm) (shift m subm))
              (ih m hm subm)) ∣¬¬

    square : ⟨ CardinalLE (cartesian β β) β ⟩♯
    square = byCases (Cardinal β) (CardinalLE (cartesian β β) β)
      (λ cardinal → cardinal-order-bound β (PairOrders.OnOrdinal.carrier β ordinal)
        (PairOrders.OnOrdinal.relation β ordinal)
        cardinal (PairOrders.OnOrdinal.well-order β ordinal) (predecessors-small cardinal))
      λ noncardinal → byCases (∃̄[ γ ∶ S ] (γ ∈ˢ β) ∧̃ CardinalLE β γ) (CardinalLE (cartesian β β) β)
        (rec¬¬ (CardinalLE (cartesian β β) β)
          (λ { (γ , hγ , le) → let
              ordinalγ = Ordinals.member-ordinal β γ ordinal hγ
              subγ = infinite-from β γ ordinalγ sub le
            in Cardinals.compose-le _ (cartesian γ γ) β (Products.product-bound β β γ γ le le)
              (Cardinals.compose-le _ γ β (ih γ hγ subγ)
                (Cardinals.order-injection γ β ordinal ∣ inr hγ ∣¬¬)) }))
        λ none → absurd (noncardinal (ordinal , λ γ hγ le → none ∣ γ , hγ , le ∣¬¬))

  hessenberg : (α : S) → ⟨ Ordinal α ⟩♯ → ⟨ ω ⊆ˢ α ⟩♯ → ⟨ CardinalLE (cartesian α α) α ⟩♯
  hessenberg α ordinal sub = subst (λ w → ⟨ CardinalLE w α ⟩♯) (cartesian-unique α (cartesian α α) (cartesian-law α))
    (subst ⟨_⟩♯ (square-reading ω α) all sub (cartesian α α) (cartesian-law α))
    where
    D = successor α
    ordinalD = Ordinals.successor-ordinal α ordinal

    all : ⟨ (α ∷ []) ⊨ squareFormula ω ⟩♯
    all = Induction.formula-induction D (ordinal-transitive D ordinalD) (squareFormula ω)
      (λ β hβ ih → subst ⟨_⟩♯ (sym (square-reading ω β))
        (λ subβ P law → subst (λ w → ⟨ CardinalLE w β ⟩♯) (sym (cartesian-unique β P law))
          (Step.square β (Ordinals.member-ordinal D β ordinalD hβ) subβ
            (λ γ hγ subγ → subst ⟨_⟩♯ (square-reading ω γ) (ih γ hγ) subγ (cartesian γ γ) (cartesian-law γ)))))
      α (successor-in α α ∣ inr (equality-realizes α α refl) ∣¬¬)
