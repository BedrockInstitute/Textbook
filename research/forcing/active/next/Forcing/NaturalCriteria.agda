{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NaturalCriteria {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; ⊥̇; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; checkΔ₀ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Renaming using ( renameFo )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Infinity 𝒮 using ( Empty; Successor; Inductive )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal )
open import Forcing.OrdinalCriteria 𝒮 using ( BoundedOrdinal; boundedOrdinalAt )
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.OrdinalCriteria
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

BoundedSuccessor : S → S → Ω♯ (ℓ-suc ℓ)
BoundedSuccessor x s = (x ∈ˢ s) ∧̃ ((x ⊆ˢ s) ∧̃
  (∀̃[ y ∶ S ] (y ∈ˢ s) ⇒̃ ((y ∈ˢ x) ∨̄ (y ≈ˢ x))))

BoundedInductive : S → Ω♯ (ℓ-suc ℓ)
BoundedInductive W = (∃̄[ e ∶ S ] (e ∈ˢ W) ∧̃ Empty e) ∧̃
  (∀̃[ x ∶ S ] (x ∈ˢ W) ⇒̃ (∃̄[ s ∶ S ] (s ∈ˢ W) ∧̃ BoundedSuccessor x s))

Discrete : S → Ω♯ (ℓ-suc ℓ)
Discrete W = ∀̃[ x ∶ S ] (x ∈ˢ W) ⇒̃
  (Empty x ∨̄ (∃̄[ y ∶ S ] (y ∈ˢ x) ∧̃ BoundedSuccessor y x))

BoundedNatural : S → Ω♯ (ℓ-suc ℓ)
BoundedNatural W = BoundedOrdinal W ∧̃ (BoundedInductive W ∧̃ Discrete W)

boundedEmptyAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
boundedEmptyAt e = ∀̇∈ (var e) ⊥̇

boundedSuccessorAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
boundedSuccessorAt x s = (var x ∈̇ var s) ∧̇
  ((∀̇∈ (var x) (var zero ∈̇ var (suc s))) ∧̇
    (∀̇∈ (var s) ((var zero ∈̇ var (suc x)) ∨̇ (var zero ≐ var (suc x)))))

boundedInductiveAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
boundedInductiveAt W = (∃̇∈ (var W) (boundedEmptyAt zero)) ∧̇
  ∀̇∈ (var W) (∃̇∈ (var (suc W)) (boundedSuccessorAt (suc zero) zero))

discreteAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
discreteAt W = ∀̇∈ (var W) (boundedEmptyAt zero ∨̇
  ∃̇∈ (var zero) (boundedSuccessorAt zero (suc zero)))

boundedNaturalAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
boundedNaturalAt W = boundedOrdinalAt W ∧̇ (boundedInductiveAt W ∧̇ discreteAt W)

natural-formula-bounded : ∀ {κ} {K : Type κ} {n} (W : Fin n) → Δ₀ (boundedNaturalAt {K = K} W)
natural-formula-bounded W = checkΔ₀ (boundedNaturalAt W) tt

natural-renaming : ∀ {κ} {K : Type κ} {n m} (ρ : Fin n → Fin m) (W : Fin n)
  → renameFo ρ (boundedNaturalAt {K = K} W) ≡ boundedNaturalAt (ρ W)
natural-renaming ρ W = refl

natural-mapping : ∀ {κ κ'} {K : Type κ} {K' : Type κ'} (f : K → K')
  → ∀ {n} (W : Fin n) → mapFo f (boundedNaturalAt W) ≡ boundedNaturalAt {K = K'} W
natural-mapping f W = refl

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using ( _⊨_ )

  natural-reading : ∀ {n} (W : Fin n) (γ : Vec S n)
    → (γ ⊨ boundedNaturalAt W) ≡ BoundedNatural (lookup W γ)
  natural-reading W γ = Ω♯≡ (λ h → h) (λ h → h)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( natural-unique; no-self-member; omega-least; omega-natural; omega-successor; omega-zero; successor-unique; zero-or-successor; zero-set; ω )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( omega-ordinal; trichotomy )
  private module Criteria = Forcing.OrdinalCriteria.FromZFC 𝒮 model describes using ( ordinal-from-bounded; ordinal-to-bounded )

  successor-in : (x s : S) → ⟨ Successor x s ⟩♯ → ⟨ BoundedSuccessor x s ⟩♯
  successor-in x s law = snd (law x) ∣ inr (equality-realizes x x refl) ∣¬¬ ,
    (λ y hy → snd (law y) ∣ inl hy ∣¬¬) , λ y hy → fst (law y) hy

  successor-out : (x s : S) → ⟨ BoundedSuccessor x s ⟩♯ → ⟨ Successor x s ⟩♯
  successor-out x s bounded y = snd (snd bounded) y , rec¬¬ (y ∈ˢ s)
    (λ { (inl hy) → fst (snd bounded) y hy
       ; (inr equal) → subst (λ t → ⟨ t ∈ˢ s ⟩♯) (sym (equality-reflects y x equal)) (fst bounded) })

  inductive-in : (W : S) → ⟨ Inductive W ⟩♯ → ⟨ BoundedInductive W ⟩♯
  inductive-in W law = fst law , λ x hx → map¬¬
    (λ { (s , hs , successor) → s , hs , successor-in x s successor }) (snd law x hx)

  inductive-out : (W : S) → ⟨ BoundedInductive W ⟩♯ → ⟨ Inductive W ⟩♯
  inductive-out W bounded = fst bounded , λ x hx → map¬¬
    (λ { (s , hs , successor) → s , hs , successor-out x s successor }) (snd bounded x hx)

  private
    canonical-bounded : ⟨ BoundedNatural Naturals.ω ⟩♯
    canonical-bounded = Criteria.ordinal-to-bounded Naturals.ω Ordinals.omega-ordinal ,
      inductive-in Naturals.ω (fst Naturals.omega-natural) , λ x hx → map¬¬
        (λ { (inl empty) → inl empty
           ; (inr found) → inr (map¬¬ (λ { (y , hy , successor) →
               y , fst (successor-in y x successor) , successor-in y x successor }) found) })
        (Naturals.zero-or-successor x hx)

  abstract
    natural-to-bounded : (W : S) → ⟨ NaturalNumbers W ⟩♯ → ⟨ BoundedNatural W ⟩♯
    natural-to-bounded W natural = subst (λ X → ⟨ BoundedNatural X ⟩♯)
      (sym (Naturals.natural-unique W Naturals.ω natural Naturals.omega-natural)) canonical-bounded

    natural-from-bounded : (W : S) → ⟨ BoundedNatural W ⟩♯ → ⟨ NaturalNumbers W ⟩♯
    natural-from-bounded W bounded = rec¬¬ (NaturalNumbers W)
      (λ { (inl equal) → subst (λ X → ⟨ NaturalNumbers X ⟩♯)
          (sym (equality-reflects W Naturals.ω equal)) Naturals.omega-natural
         ; (inr cases) → rec¬¬ (NaturalNumbers W)
           (λ { (inl member) → ⊥*-rec (Naturals.no-self-member W (Naturals.omega-least W inductiveness W member))
              ; (inr member) → ⊥*-rec (no-omega-member member) }) cases })
      (Ordinals.trichotomy W Naturals.ω (Criteria.ordinal-from-bounded W (fst bounded)) Ordinals.omega-ordinal)
      where
      inductiveness : ⟨ Inductive W ⟩♯
      inductiveness = inductive-out W (fst (snd bounded))

      no-omega-member : ⟨ Naturals.ω ∈ˢ W ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      no-omega-member member = rec¬¬ ⊥̃
        (λ { (inl empty) → empty Naturals.zero-set Naturals.omega-zero
           ; (inr found) → rec¬¬ ⊥̃
             (λ { (x , hx , successor) → Naturals.no-self-member Naturals.ω
               (subst (λ t → ⟨ t ∈ˢ Naturals.ω ⟩♯)
                 (sym (Naturals.successor-unique x Naturals.ω (successor-out x Naturals.ω successor)))
                 (Naturals.omega-successor x hx)) }) found })
        (snd (snd bounded) Naturals.ω member)
