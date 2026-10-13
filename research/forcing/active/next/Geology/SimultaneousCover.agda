{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.SimultaneousCover {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; instantiate; instantiate-reading; unary; unary-reading; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Function; CardinalLE; injectionAt )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.RecursionSyntax 𝒮 using ( Result; module WithRelation )
open import Forcing.WellOrderRecursion 𝒮 using ( predecessorFormula; predecessor-reading )
open import Geology.PairProperties 𝒮 using ( Small; Bounded; Cover; Approximation; Intersection; IntersectionClosed )
open import Geology.Relations 𝒮 using ( SimultaneousCover )
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryOperations
import Forcing.Uniformization
import Forcing.WellOrderRecursion
import Geology.PairProperties
import Geology.Uniqueness
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Covered : S → S → S → Ω♯ (ℓ-suc ℓ)
Covered G ζ x = ∃̄[ ξ ∶ S ] (ξ ∈ˢ ζ) ∧̃ (∃̄[ s ∶ S ] Entry ξ s G ∧̃ (x ∈ˢ s))

coveredAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
coveredAt G ζ x = ∃̇∈ (var ζ)
  (∃̇ (entryAt (suc zero) zero (suc (suc G)) ∧̇ (var (suc (suc x)) ∈̇ var zero)))

covered-reading : ∀ {n} (G ζ x : Fin n) (γ : Vec S n)
  → (γ ⊨ coveredAt G ζ x) ≡ Covered (lookup G γ) (lookup ζ γ) (lookup x γ)
covered-reading G ζ x γ = Ω♯≡ (λ h → h) (λ h → h)

FunctionalBelow : S → S → Ω♯ (ℓ-suc ℓ)
FunctionalBelow G ζ = ∀̃[ ξ ∶ S ] ∀̃[ s ∶ S ] ∀̃[ t ∶ S ]
  (ξ ∈ˢ ζ) ⇒̃ ((Entry ξ s G ∧̃ Entry ξ t G) ⇒̃ (s ≈ˢ t))

SmallBelow : S → S → S → Ω♯ (ℓ-suc ℓ)
SmallBelow δ G ζ = ∀̃[ ξ ∶ S ] ∀̃[ s ∶ S ] (ξ ∈ˢ ζ) ⇒̃ (Entry ξ s G ⇒̃ Small δ s)

Cofinal : S → Ω♯ (ℓ-suc ℓ)
Cofinal δ = ∀̃[ C ∶ S ] ∀̃[ G ∶ S ] ∀̃[ Y ∶ S ] Small δ C
  ⇒̃ ((∀̃[ x ∶ S ] (x ∈ˢ C) ⇒̃ ((x ∈ˢ Y) ⇒̃ Covered G δ x))
    ⇒̃ (∃̄[ ζ ∶ S ] (ζ ∈ˢ δ) ∧̃ (∀̃[ x ∶ S ] (x ∈ˢ C) ⇒̃ ((x ∈ˢ Y) ⇒̃ Covered G ζ x))))

UnionSmall : S → Ω♯ (ℓ-suc ℓ)
UnionSmall δ = ∀̃[ ζ ∶ S ] ∀̃[ G ∶ S ] ∀̃[ B ∶ S ] ∀̃[ U ∶ S ] (ζ ∈ˢ δ)
  ⇒̃ (FunctionalBelow G ζ ⇒̃ (SmallBelow δ G ζ ⇒̃ (Small δ B
    ⇒̃ ((∀̃[ x ∶ S ] (x ∈ˢ U) ⇒̃ ((x ∈ˢ B) ∨̄ Covered G ζ x)) ⇒̃ Small δ U))))

UnionBounded : S → Ω♯ (ℓ-suc ℓ)
UnionBounded δ = ∀̃[ G ∶ S ] ∀̃[ U ∶ S ] FunctionalBelow G δ ⇒̃ (SmallBelow δ G δ
  ⇒̃ ((∀̃[ x ∶ S ] (x ∈ˢ U) ⇒̃ Covered G δ x) ⇒̃ CardinalLE U δ))

record Regular (δ : S) : Type (ℓ-suc ℓ) where
  field
    ordinal : ⟨ Ordinal δ ⟩♯
    cofinal : ⟨ Cofinal δ ⟩♯
    unions : ⟨ UnionSmall δ ⟩♯
    bounded : ⟨ UnionBounded δ ⟩♯

Good : S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Good M N δ α U Y = (Y ⊆ˢ α) ∧̃ ((Y ∈ˢ N) ∧̃ (Small δ Y
  ∧̃ (∃̄[ X ∶ S ] (X ∈ˢ M) ∧̃ ((U ⊆ˢ X) ∧̃ (X ⊆ˢ Y)))))

Choose : S → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Choose M N δ α A U Y = (Small δ U ⇒̃ Good M N δ α U Y) ∧̃ ((Small δ U ⇒̃ ⊥̃) ⇒̃ (Y ≈ˢ A))

Stage : S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Stage A α G ζ U = ∀̃[ u ∶ S ] ((u ∈ˢ U) ⇒̃ ((u ∈ˢ α) ∧̃ ((u ∈ˢ A) ∨̄ Covered G ζ u)))
  ∧̃ (((u ∈ˢ α) ∧̃ ((u ∈ˢ A) ∨̄ Covered G ζ u)) ⇒̃ (u ∈ˢ U))

Value : S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Value A α H G ζ t = ∃̄[ U ∶ S ] Stage A α G ζ U ∧̃ Entry U t H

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

private
  subsetAt : ∀ {n} → Fin n → Fin n → Formula S n
  subsetAt p q = ∀̇∈ (var p) (var zero ∈̇ var (suc q))

  smallAt : ∀ {n} → Fin n → Fin n → Formula S n
  smallAt δ B = ∃̇ (∃̇ ((var (suc zero) ∈̇ var (suc (suc δ)))
    ∧̇ injectionAt (suc (suc B)) (suc zero) zero))

  goodAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
  goodAt M N δ α U Y = subsetAt Y α ∧̇ ((var Y ∈̇ var N) ∧̇ (smallAt δ Y
    ∧̇ ∃̇ ((var zero ∈̇ var (suc M)) ∧̇ (subsetAt (suc U) zero ∧̇ subsetAt zero (suc Y)))))

  chooseSchema : Formula S 7
  chooseSchema = (smallAt four zero ⇒̇ goodAt two three four five zero one)
    ∧̇ ((smallAt four zero ⇒̇ ⊥̇) ⇒̇ (var one ≐ var six))

  stageAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
  stageAt A α G ζ U = ∀̇ (((var zero ∈̇ var (suc U)) ⇒̇ body) ∧̇ (body ⇒̇ (var zero ∈̇ var (suc U))))
    where
    body = (var zero ∈̇ var (suc α))
      ∧̇ ((var zero ∈̇ var (suc A)) ∨̇ coveredAt (suc G) (suc ζ) zero)

  valueSchema : Formula S 6
  valueSchema = ∃̇ (stageAt four five three two zero ∧̇ entryAt zero one six)

  memberSchema : Formula S 4
  memberSchema = (var zero ∈̇ var (suc zero))
    ∨̇ coveredAt (suc (suc zero)) (suc (suc (suc zero))) zero

  unionSchema : Formula S 3
  unionSchema = coveredAt (suc zero) (suc (suc zero)) zero

chooseFormula : S → S → S → S → S → Formula S 2
chooseFormula M N δ α A = binary chooseSchema (M ∷ N ∷ δ ∷ α ∷ A ∷ [])

choose-reading : (M N δ α A U Y : S)
  → ((U ∷ Y ∷ []) ⊨ chooseFormula M N δ α A) ≡ Choose M N δ α A U Y
choose-reading M N δ α A U Y = binary-reading chooseSchema (M ∷ N ∷ δ ∷ α ∷ A ∷ []) U Y

private
  positions : S → S → S → Fin 6 → Term S 3
  positions A α H zero = var zero
  positions A α H (suc zero) = var (suc zero)
  positions A α H (suc (suc zero)) = var (suc (suc zero))
  positions A α H (suc (suc (suc zero))) = con A
  positions A α H (suc (suc (suc (suc zero)))) = con α
  positions A α H (suc (suc (suc (suc (suc zero))))) = con H

stepFormula : S → S → S → Formula S 3
stepFormula A α H = instantiate (positions A α H) valueSchema

step-reading : (A α H G ζ t : S) → Result (stepFormula A α H) G ζ t ≡ Value A α H G ζ t
step-reading A α H G ζ t = instantiate-reading (positions A α H) valueSchema
  (t ∷ ζ ∷ G ∷ []) (t ∷ ζ ∷ G ∷ A ∷ α ∷ H ∷ [])
  (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl
     ; (suc (suc (suc zero))) → refl ; (suc (suc (suc (suc zero)))) → refl
     ; (suc (suc (suc (suc (suc zero))))) → refl })

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( membership-graph; membership-reading; coded-well-order )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasSeparation; hasPower; extensional )
  private module Selection = Forcing.Uniformization.FromZFC 𝒮 model describes using ( uniformize-formula )
  private module Recursion = Forcing.WellOrderRecursion.FromZFC 𝒮 model describes using ( module On )
  private module Sizes = Geology.PairProperties.FromZFC 𝒮 model describes using ( small-in )
  private module Subsets = Geology.Uniqueness.FromZFC 𝒮 model describes using ( small-subset )

  cut : (M δ θ α U : S) → ⟨ Cover M δ θ ⟩♯ → ⟨ IntersectionClosed M ⟩♯
    → ⟨ α ∈ˢ θ ⟩♯ → ⟨ α ∈ˢ M ⟩♯ → ⟨ U ⊆ˢ α ⟩♯ → ⟨ Small δ U ⟩♯
    → ⟨ ∃̄[ X ∶ S ] (X ∈ˢ M) ∧̃ (Small δ X ∧̃ ((U ⊆ˢ X) ∧̃ (X ⊆ˢ α))) ⟩♯
  cut M δ θ α U cover meets hα hαM sub small = rec¬¬ target
    (λ { (C , hC , inside , smallC) → map¬¬
      (λ { (X , hX , meet) → X , hX ,
        Subsets.small-subset δ X C (λ x hx → fst (fst (meet x) hx)) (Sizes.small-in M δ C smallC) ,
        (λ u hu → snd (meet u) (inside u hu , sub u hu)) ,
        (λ x hx → snd (fst (meet x) hx)) })
      (meets C α hC hαM) })
    (cover U ∣ α , hα , sub ∣¬¬ small)
    where
    target = ∃̄[ X ∶ S ] (X ∈ˢ M) ∧̃ (Small δ X ∧̃ ((U ⊆ˢ X) ∧̃ (X ⊆ˢ α)))

  module Construction (M N δ θ α A : S) (regular : Regular δ)
    (coverM : ⟨ Cover M δ θ ⟩♯) (coverN : ⟨ Cover N δ θ ⟩♯)
    (approximateM : ⟨ Approximation M δ θ ⟩♯) (approximateN : ⟨ Approximation N δ θ ⟩♯)
    (meetsM : ⟨ IntersectionClosed M ⟩♯) (meetsN : ⟨ IntersectionClosed N ⟩♯)
    (hα : ⟨ α ∈ˢ θ ⟩♯) (hαM : ⟨ α ∈ˢ M ⟩♯) (hαN : ⟨ α ∈ˢ N ⟩♯)
    (subA : ⟨ A ⊆ˢ α ⟩♯) (smallA : ⟨ Small δ A ⟩♯) where

    open Regular regular

    private
      powers = Sets.hasPower α

    P : S
    P = ℩ powers

    power-reading : (U : S) → (U ∈ˢ P) ≡ (U ⊆ˢ α)
    power-reading = ℩-spec powers

    choice-total : (U : S) → ⟨ U ∈ˢ P ⟩♯
      → ⟨ ∃̄[ Y ∶ S ] (Y ∈ˢ P) ∧̃ ((U ∷ Y ∷ []) ⊨ chooseFormula M N δ α A) ⟩♯
    choice-total U hU = byCases (Small δ U) (∃̄[ Y ∶ S ] (Y ∈ˢ P) ∧̃ ((U ∷ Y ∷ []) ⊨ chooseFormula M N δ α A))
      (λ small → rec¬¬ (¬¬♯ _)
        (λ { (X , hX , smallX , UX , Xα) → map¬¬
          (λ { (Y , hY , smallY , XY , Yα) → Y , subst ⟨_⟩♯ (sym (power-reading Y)) Yα ,
            subst ⟨_⟩♯ (sym (choose-reading M N δ α A U Y))
              ((λ _ → Yα , hY , smallY , ∣ X , hX , UX , XY ∣¬¬) ,
               (λ no → ⊥*-rec (no small))) })
          (cut N δ θ α X coverN meetsN hα hαN Xα smallX) })
        (cut M δ θ α U coverM meetsM hα hαM (subst ⟨_⟩♯ (power-reading U) hU) small))
      λ large → ∣ A , subst ⟨_⟩♯ (sym (power-reading A)) subA ,
        subst ⟨_⟩♯ (sym (choose-reading M N δ α A U A))
          ((λ small → ⊥*-rec (large small)) , (λ _ → equality-realizes A A refl)) ∣¬¬

    module Chosen (H : S) (function : ⟨ Function P P H ⟩♯)
      (correct : (U Y : S) → ⟨ Entry U Y H ⟩♯ → ⟨ Choose M N δ α A U Y ⟩♯) where

      private
        E = Ordinals.membership-graph δ
        ρ = predecessorFormula δ E
        φ = stepFormula A α H

      before : (y x : S) → ⟨ x ∈ˢ δ ⟩♯ → ⟨ y ∈ˢ x ⟩♯ → ⟨ WithRelation.Before ρ y x ⟩♯
      before y x hx hy = subst ⟨_⟩♯ (sym (predecessor-reading δ E y x))
        (hyδ , subst ⟨_⟩♯ (sym (Ordinals.membership-reading δ y x)) (hyδ , hx , hy))
        where
        hyδ = ordinal-transitive δ ordinal x hx y hy

      relocate-covered : (F G x u : S) → ⟨ x ∈ˢ δ ⟩♯
        → ⟨ WithRelation.Domain ρ G x ⟩♯ → ⟨ WithRelation.Compatible ρ F G x ⟩♯
        → ⟨ Covered F x u ⟩♯ → ⟨ Covered G x u ⟩♯
      relocate-covered F G x u hx domain compatible = rec¬¬ target
        (λ { (ξ , hξ , rest) → rec¬¬ target
          (λ { (s , es , us) → map¬¬
            (λ { (t , et) → ξ , hξ , ∣ t , et ,
              subst (λ w → ⟨ u ∈ˢ w ⟩♯)
                (equality-reflects s t (compatible ξ (before ξ x hx hξ) s t (es , et))) us ∣¬¬ })
            (domain ξ (before ξ x hx hξ)) })
          rest })
        where
        target = Covered G x u

      relocate-covered′ : (F G x u : S) → ⟨ x ∈ˢ δ ⟩♯
        → ⟨ WithRelation.Domain ρ F x ⟩♯ → ⟨ WithRelation.Compatible ρ F G x ⟩♯
        → ⟨ Covered G x u ⟩♯ → ⟨ Covered F x u ⟩♯
      relocate-covered′ F G x u hx domain compatible = rec¬¬ target
        (λ { (ξ , hξ , rest) → rec¬¬ target
          (λ { (t , et , ut) → map¬¬
            (λ { (s , es) → ξ , hξ , ∣ s , es ,
              subst (λ w → ⟨ u ∈ˢ w ⟩♯)
                (sym (equality-reflects s t (compatible ξ (before ξ x hx hξ) s t (es , et)))) ut ∣¬¬ })
            (domain ξ (before ξ x hx hξ)) })
          rest })
        where
        target = Covered F x u

      total : (F x : S) → ⟨ x ∈ˢ δ ⟩♯ → ⟨ WithRelation.Domain ρ F x ⟩♯
        → ⟨ ∃̄[ t ∶ S ] Result φ F x t ⟩♯
      total F x hx _ = map¬¬
        (λ { (t , entry) → t , subst ⟨_⟩♯ (sym (step-reading A α H F x t)) ∣ U , stage , entry ∣¬¬ })
        (fst (snd function) U inside)
        where
        supplier = Sets.hasSeparation α (unary memberSchema (A ∷ F ∷ x ∷ []))
        U = ℩ supplier
        reading : (u : S) → (u ∈ˢ U) ≡ ((u ∈ˢ α) ∧̃ ((u ∈ˢ A) ∨̄ Covered F x u))
        reading u = ℩-spec supplier u ∙ cong ((u ∈ˢ α) ∧̃_) (unary-reading memberSchema (A ∷ F ∷ x ∷ []) u)
        stage : ⟨ Stage A α F x U ⟩♯
        stage u = subst ⟨_⟩♯ (reading u) , subst ⟨_⟩♯ (sym (reading u))
        inside : ⟨ U ∈ˢ P ⟩♯
        inside = subst ⟨_⟩♯ (sym (power-reading U)) (λ u hu → fst (subst ⟨_⟩♯ (reading u) hu))

      same-stage : (F x U U′ : S) → ⟨ Stage A α F x U ⟩♯ → ⟨ Stage A α F x U′ ⟩♯ → U ≡ U′
      same-stage F x U U′ stage stage′ = Sets.extensional (λ u → Ω♯≡
        (λ hu → snd (stage′ u) (fst (stage u) hu))
        (λ hu → snd (stage u) (fst (stage′ u) hu)))

      functional : (F x s t : S) → ⟨ x ∈ˢ δ ⟩♯ → ⟨ WithRelation.Domain ρ F x ⟩♯
        → ⟨ Result φ F x s ⟩♯ → ⟨ Result φ F x t ⟩♯ → ⟨ s ≈ˢ t ⟩♯
      functional F x s t _ _ rs rt = rec¬¬ (s ≈ˢ t)
        (λ { (U , stage , es) → rec¬¬ (s ≈ˢ t)
          (λ { (U′ , stage′ , et) → snd (snd function) U s t
            (es , subst (λ w → ⟨ Entry w t H ⟩♯) (sym (same-stage F x U U′ stage stage′)) et) })
          (subst ⟨_⟩♯ (step-reading A α H F x t) rt) })
        (subst ⟨_⟩♯ (step-reading A α H F x s) rs)

      relocate : (F G x t : S) → ⟨ x ∈ˢ δ ⟩♯ → ⟨ WithRelation.Domain ρ F x ⟩♯
        → ⟨ WithRelation.Domain ρ G x ⟩♯ → ⟨ WithRelation.Compatible ρ F G x ⟩♯
        → ⟨ Result φ F x t ⟩♯ → ⟨ Result φ G x t ⟩♯
      relocate F G x t hx domainF domainG compatible result = subst ⟨_⟩♯ (sym (step-reading A α H G x t))
        (map¬¬ (λ { (U , stage , entry) → U , moved stage , entry })
          (subst ⟨_⟩♯ (step-reading A α H F x t) result))
        where
        moved : {U : S} → ⟨ Stage A α F x U ⟩♯ → ⟨ Stage A α G x U ⟩♯
        moved stage u =
          (λ hu → fst (fst (stage u) hu) , map¬¬
            (λ { (inl here) → inl here
               ; (inr there) → inr (relocate-covered F G x u hx domainG compatible there) })
            (snd (fst (stage u) hu))) ,
          (λ { (hα′ , which) → snd (stage u) (hα′ , map¬¬
            (λ { (inl here) → inl here
               ; (inr there) → inr (relocate-covered′ F G x u hx domainF compatible there) })
            which) })

      operator : WithRelation.Operator ρ δ φ
      operator = record { total = total ; relocate = relocate ; functional = functional }

      private module Values = Recursion.On δ E (Ordinals.coded-well-order δ ordinal) φ operator using ( complete; unique; graph-domain )

      module Completed (F : S) (graph : ⟨ WithRelation.Graph ρ δ φ F ⟩♯)
        (coverage : (ζ : S) → ⟨ ζ ∈ˢ δ ⟩♯ → ⟨ ∃̄[ s ∶ S ] Entry ζ s F ⟩♯) where

        value : (ξ s : S) → ⟨ Entry ξ s F ⟩♯ → ⟨ Value A α H F ξ s ⟩♯
        value ξ s entry = subst ⟨_⟩♯ (step-reading A α H F ξ s) (snd (snd graph ξ s entry))

        functional-values : (ζ : S) → ⟨ FunctionalBelow F ζ ⟩♯
        functional-values ζ ξ s t _ (es , et) = equality-realizes s t
          (Values.unique ξ s t ∣ F , graph , es ∣¬¬ ∣ F , graph , et ∣¬¬)

        small-values : (ζ : S) → ⟨ SmallBelow δ F ζ ⟩♯
        small-values ζ ξ s _ entry = rec¬¬ (Small δ s)
          (λ { (U , stage , eU) → chosen U (correct U s eU) })
          (value ξ s entry)
          where
          chosen : (U : S) → ⟨ Choose M N δ α A U s ⟩♯ → ⟨ Small δ s ⟩♯
          chosen U (good , default) = byCases (Small δ U) (Small δ s)
            (λ small → fst (snd (snd (good small))))
            λ large → subst (λ w → ⟨ Small δ w ⟩♯)
              (sym (equality-reflects s A (default (λ small → (large small))))) smallA

        Stratum : S → Ω♯ (ℓ-suc ℓ)
        Stratum ζ = ∃̄[ s ∶ S ] ∃̄[ U ∶ S ] Entry ζ s F ∧̃ (Stage A α F ζ U ∧̃ Good M N δ α U s)

        level : (ζ : S) → ⟨ ζ ∈ˢ δ ⟩♯ → ⟨ Stratum ζ ⟩♯
        level ζ hζ = rec¬¬ target
          (λ { (s , entry) → map¬¬
            (λ { (U , stage , eU) → s , ∣ U , entry , stage ,
              fst (correct U s eU) (unions ζ F A U hζ (functional-values ζ) (small-values ζ) smallA
                (λ x hx → snd (fst (stage x) hx))) ∣¬¬ })
            (value ζ s entry) })
          (coverage ζ hζ)
          where
          target = Stratum ζ

        private
          supplier = Sets.hasSeparation α (unary unionSchema (F ∷ δ ∷ []))

        B : S
        B = ℩ supplier

        B-reading : (u : S) → (u ∈ˢ B) ≡ ((u ∈ˢ α) ∧̃ Covered F δ u)
        B-reading u = ℩-spec supplier u ∙ cong ((u ∈ˢ α) ∧̃_) (unary-reading unionSchema (F ∷ δ ∷ []) u)

        B-below : ⟨ B ⊆ˢ α ⟩♯
        B-below u hu = fst (subst ⟨_⟩♯ (B-reading u) hu)

        B-bounded : ⟨ Bounded θ B ⟩♯
        B-bounded = ∣ α , hα , B-below ∣¬¬

        B-size : ⟨ CardinalLE B δ ⟩♯
        B-size = bounded F B (functional-values δ) (small-values δ)
          (λ x hx → snd (subst ⟨_⟩♯ (B-reading x) hx))

        meet-level : (C ζ s U Z D : S) → ⟨ ζ ∈ˢ δ ⟩♯ → ⟨ Entry ζ s F ⟩♯ → ⟨ Stage A α F ζ U ⟩♯
          → ⟨ s ⊆ˢ α ⟩♯ → ⟨ U ⊆ˢ Z ⟩♯ → ⟨ Z ⊆ˢ s ⟩♯
          → (∀ x → ⟨ x ∈ˢ C ⟩♯ → ⟨ x ∈ˢ B ⟩♯ → ⟨ Covered F ζ x ⟩♯)
          → ⟨ Intersection Z C D ⟩♯ → ⟨ Intersection B C D ⟩♯
        meet-level C ζ s U Z D hζ entry stage sα UZ Zs below meet x =
          (λ hx → let (xZ , xC) = fst (meet x) hx
                      xs = Zs x xZ
                  in subst ⟨_⟩♯ (sym (B-reading x)) (sα x xs , ∣ ζ , hζ , ∣ s , entry , xs ∣¬¬ ∣¬¬) , xC) ,
          (λ { (xB , xC) → snd (meet x)
            (UZ x (snd (stage x) (B-below x xB , ∣ inr (below x xC xB) ∣¬¬)) , xC) })

        cofinal-level : (C : S) → ⟨ Small δ C ⟩♯
          → ⟨ ∃̄[ ζ ∶ S ] (ζ ∈ˢ δ) ∧̃ (∀̃[ x ∶ S ] (x ∈ˢ C) ⇒̃ ((x ∈ˢ B) ⇒̃ Covered F ζ x)) ⟩♯
        cofinal-level C small = cofinal C F B small (λ x _ hx → snd (subst ⟨_⟩♯ (B-reading x) hx))

        B-in-M : ⟨ B ∈ˢ M ⟩♯
        B-in-M = approximateM B B-bounded λ C hC smallC → rec¬¬ (target C)
          (λ { (ζ , hζ , below) → rec¬¬ (target C)
            (λ { (s , rest) → rec¬¬ (target C)
              (λ { (U , entry , stage , sα , _ , _ , between) → rec¬¬ (target C)
                (λ { (X , hX , UX , Xs) → map¬¬
                  (λ { (D , hD , meet) → D , hD ,
                    meet-level C ζ s U X D hζ entry stage sα UX Xs below meet })
                  (meetsM X C hX hC) })
                between })
              rest })
            (level ζ hζ) })
          (cofinal-level C (Sizes.small-in M δ C smallC))
          where
          target : S → Ω♯ (ℓ-suc ℓ)
          target C = ∃̄[ D ∶ S ] (D ∈ˢ M) ∧̃ Intersection B C D

        B-in-N : ⟨ B ∈ˢ N ⟩♯
        B-in-N = approximateN B B-bounded λ C hC smallC → rec¬¬ (target C)
          (λ { (ζ , hζ , below) → rec¬¬ (target C)
            (λ { (s , rest) → rec¬¬ (target C)
              (λ { (U , entry , stage , sα , hs , _ , between) → rec¬¬ (target C)
                (λ { (X , hX , UX , Xs) → map¬¬
                  (λ { (D , hD , meet) → D , hD ,
                    meet-level C ζ s U s D hζ entry stage sα (λ u hu → Xs u (UX u hu)) (λ u hu → hu) below meet })
                  (meetsN s C hs hC) })
                between })
              rest })
            (level ζ hζ) })
          (cofinal-level C (Sizes.small-in N δ C smallC))
          where
          target : S → Ω♯ (ℓ-suc ℓ)
          target C = ∃̄[ D ∶ S ] (D ∈ˢ N) ∧̃ Intersection B C D

        A-below : ⟨ A ⊆ˢ B ⟩♯
        A-below u hu = rec¬¬ (u ∈ˢ B)
          (λ { (γ , rest) → rec¬¬ (u ∈ˢ B)
            (λ { (_ , hγ , _) → rec¬¬ (u ∈ˢ B)
              (λ { (s , rest′) → rec¬¬ (u ∈ˢ B)
                (λ { (U , entry , stage , sα , _ , _ , between) → rec¬¬ (u ∈ˢ B)
                  (λ { (X , _ , UX , Xs) →
                    let us = Xs u (UX u (snd (stage u) (subA u hu , ∣ inl hu ∣¬¬)))
                    in subst ⟨_⟩♯ (sym (B-reading u)) (sα u us , ∣ γ , hγ , ∣ s , entry , us ∣¬¬ ∣¬¬) })
                  between })
                rest′ })
              (level γ hγ) })
            rest })
          smallA

      cover : ⟨ ∃̄[ C ∶ S ] (C ∈ˢ M) ∧̃ ((C ∈ˢ N) ∧̃ ((A ⊆ˢ C) ∧̃ (Bounded θ C ∧̃ CardinalLE C δ))) ⟩♯
      cover = map¬¬
        (λ { (F , graph , coverage) → let module Done = Completed F graph coverage in
          Done.B , Done.B-in-M , Done.B-in-N , Done.A-below , Done.B-bounded , Done.B-size })
        Values.complete

    cover : ⟨ ∃̄[ C ∶ S ] (C ∈ˢ M) ∧̃ ((C ∈ˢ N) ∧̃ ((A ⊆ˢ C) ∧̃ (Bounded θ C ∧̃ CardinalLE C δ))) ⟩♯
    cover = rec¬¬ (¬¬♯ _)
      (λ { (H , function , correct) → Chosen.cover H function
        (λ U Y entry → subst ⟨_⟩♯ (choose-reading M N δ α A U Y) (correct U Y entry)) })
      (Selection.uniformize-formula P P (chooseFormula M N δ α A) choice-total)

  simultaneous-cover : (M N δ θ : S) → Regular δ → ⟨ θ ⊆ˢ M ⟩♯ → ⟨ θ ⊆ˢ N ⟩♯
    → ⟨ Cover M δ θ ⟩♯ → ⟨ Cover N δ θ ⟩♯ → ⟨ Approximation M δ θ ⟩♯ → ⟨ Approximation N δ θ ⟩♯
    → ⟨ IntersectionClosed M ⟩♯ → ⟨ IntersectionClosed N ⟩♯ → ⟨ SimultaneousCover M N δ θ ⟩♯
  simultaneous-cover M N δ θ regular θM θN coverM coverN approximateM approximateN meetsM meetsN A bounded small =
    rec¬¬ (¬¬♯ _)
      (λ { (α , hα , sub) → Construction.cover M N δ θ α A regular coverM coverN
        approximateM approximateN meetsM meetsN hα (θM α hα) (θN α hα) sub small })
      bounded
