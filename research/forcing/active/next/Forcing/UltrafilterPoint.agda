{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.UltrafilterPoint {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Positive; Filter; Truth )
open import Forcing.Definability 𝒮 using ( Defined )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Pt≡; Lattice; Complement; CodedComplete; _≤ᴮ_; ≤ᴮ-refl; ⊆ˢ-trans )
import Forcing.BooleanOrder
import Forcing.BooleanDensity
import Forcing.BooleanImplication
import Forcing.ConditionOrder
import Forcing.FormulaCode
import Forcing.Logic
import Forcing.Point
open import Forcing.Doctrine.Frame using ( Env; cons )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module AtAlgebra
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (B : S) (L : Lattice B) (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
  (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

  open Forcing.BooleanImplication 𝒮 extensional B L Cm using ( ⊥ᴮ; ¬ᴮ_; ≤-both-⊥ )
  open Forcing.BooleanOrder.FromReading 𝒮 B R L extensional realize reading public using ( order )
  open CodedComplete Kc using ( supᴮ; sup-ub )

  z : S
  z = fst ⊥ᴮ

  module Points = Forcing.Point.AtOrder 𝒮 B R z order using ( Meets; Point; mkPoint; NamedEnv )
  private
    module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Name♯; Regular; vec )
    module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Neg )
    module Named = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z Logic.Name♯ fst using ( Forces )

    under : {q p : S} → ⟨ Below B R z q p ⟩♯ → ⟨ q ⊆ˢ p ⟩♯
    under {q} {p} b = snd (snd (subst ⟨_⟩♯ (reading q p) (snd (snd b))))

    nonzero : {q : S} → ⟨ (q ≈ˢ z) ⇒̃ ⊥̃ ⟩♯ → (hq : ⟨ q ∈ˢ B ⟩♯) → (q , hq) ≡ ⊥ᴮ → ⊥₀
    nonzero {q} h hq e = ⊥*-rec (h (realize q z (cong fst e)))

  module Principal (P : S → Ω♯ (ℓ-suc ℓ)) (h : Defined P) (regular : Logic.Regular P) where

    private
      X : S
      X = ℩ (separate B (Defined.formula h))

      members : (p : Pt B) → (fst p ∈ˢ X) ≡ P (fst p)
      members p = ℩-spec (separate B (Defined.formula h)) (fst p) ∙ Ω♯≡ (λ w → Defined.forward h (fst p) (snd w)) (λ x → snd p , Defined.backward h (fst p) x)

      sub : ⟨ X ⊆ˢ B ⟩♯
      sub q m = fst (subst ⟨_⟩♯ (℩-spec (separate B (Defined.formula h)) q) m)

      module Density = Forcing.BooleanDensity.AtRelation.OnSet 𝒮 reflect realize extensional B L Cm Kc R reading X sub P members using ( sup-dense )

    ⋁P : Pt B
    ⋁P = supᴮ X sub

    upper : (q : S) (hq : ⟨ q ∈ˢ B ⟩♯) → ⟨ P q ⟩♯ → ⟨ (q , hq) ≤ᴮ ⋁P ⟩♯
    upper q hq x = sup-ub X sub (q , hq) (subst ⟨_⟩♯ (sym (members (q , hq))) x)

    attained : ⟨ Positive B z (fst ⋁P) ⟩♯ → ⟨ P (fst ⋁P) ⟩♯
    attained positive = Logic.Regular.closed regular (fst ⋁P) positive (Density.sup-dense (Logic.Regular.lower regular) ⋁P (≤ᴮ-refl ⋁P))

  decide : (U : S → Ω♯ (ℓ-suc ℓ)) → Filter B R z U → ((b : Pt B) → ⟨ U (fst b) ∨̄ U (fst (¬ᴮ b)) ⟩♯)
    → (P : S → Ω♯ (ℓ-suc ℓ)) → Defined P → Logic.Regular P → ⟨ Truth U P ∨̄ Truth U (Conditions.Neg P) ⟩♯
  decide U filter decides P h regular = map¬¬
    (λ { (inl accepted) → inl ∣ fst ⋁P , accepted , attained (Filter.proper filter (fst ⋁P) accepted) ∣¬¬
       ; (inr rejected) → inr ∣ fst (¬ᴮ ⋁P) , rejected , (λ q b x → ⊥₀-rec (nonzero (fst (snd b)) (fst b)
           (≤-both-⊥ (q , fst b) ⋁P (upper q (fst b) x) (under b)))) ∣¬¬ }) (decides ⋁P)
    where open Principal P h regular using ( ⋁P; upper; attained )

  Fullness : Type (ℓ-suc ℓ)
  Fullness = ∀ {n} (φ : Formula Logic.Name♯ (suc n)) (γ : Vec S n) → Points.NamedEnv γ
    → ⟨ ∃̄[ t ∶ S ] Name B t ∧̃ (∀̃[ p ∶ S ] Positive B z p ⇒̃ (Named.Forces (∃̇ φ) γ p ⇒̃ Named.Forces φ (t ∷ γ) p)) ⟩♯

  module AtUltrafilter (U : S → Ω♯ (ℓ-suc ℓ)) (filter : Filter B R z U)
    (decides : (b : Pt B) → ⟨ U (fst b) ∨̄ U (fst (¬ᴮ b)) ⟩♯) (fullness : Fullness) where

    meets : Points.Meets U filter
    meets = record
      { decide = decide U filter decides
      ; meets = λ φ γ named p hp forced → map¬¬ (λ { (t , ht , f) → t , ht , ∣ p , hp , f p (Filter.proper filter p hp) forced ∣¬¬ })
          (fullness φ γ named) }

    point : Points.Point
    point = Points.mkPoint U filter meets

  module FromValues
    (value : ∀ {n} → Formula Logic.Name♯ n → Env (λ (x : Logic.Name♯) → x) n → Pt B)
    (value-reading : ∀ {n} (φ : Formula Logic.Name♯ n) (ρ : Env (λ (x : Logic.Name♯) → x) n) (p : S) (hp : ⟨ Positive B z p ⟩♯)
      → ((p , fst hp) ≤ᴮ value φ ρ) ≡ Named.Forces φ (Logic.vec ρ) p) where

    private
      env : ∀ {n} (γ : Vec S n) → Points.NamedEnv γ → Env (λ (x : Logic.Name♯) → x) n
      env γ named i = lookup i γ , named i

      env-vec : ∀ {n} (γ : Vec S n) (named : Points.NamedEnv γ) → Logic.vec (env γ named) ≡ γ
      env-vec [] named = refl
      env-vec (x ∷ γ) named = cong (x ∷_) (env-vec γ (λ i → named (suc i)))

    fullness : (∀ {n} (φ : Formula Logic.Name♯ (suc n)) (ρ : Env (λ (x : Logic.Name♯) → x) n)
        → ⟨ ¬¬♯ (Σ[ x ∶ Logic.Name♯ ] value φ (cons (λ (x : Logic.Name♯) → x) x ρ) ≡ value (∃̇ φ) ρ) ⟩♯) → Fullness
    fullness full φ γ named = map¬¬ (λ { (x , e) → fst x , snd x , λ p hp f →
        subst (λ δ → ⟨ Named.Forces φ (fst x ∷ δ) p ⟩♯) (env-vec γ named) (subst ⟨_⟩♯ (value-reading φ (cons (λ (x : Logic.Name♯) → x) x (env γ named)) p hp)
          (subst (λ v → ⟨ (p , fst hp) ≤ᴮ v ⟩♯) (sym e) (subst ⟨_⟩♯ (sym (value-reading (∃̇ φ) (env γ named) p hp))
            (subst (λ δ → ⟨ Named.Forces (∃̇ φ) δ p ⟩♯) (sym (env-vec γ named)) f)))) })
      (full φ (env γ named))
