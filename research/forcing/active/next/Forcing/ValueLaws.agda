{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.ValueLaws {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below; MemForce; EqForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Pt≡; Lattice; Complement; CodedComplete; _≤ᴮ_; ⊆ˢ-trans )
open import Forcing.Doctrine.Frame using ( cons )
import Forcing.AtomicBoolean
import Forcing.BooleanImplication
import Forcing.BooleanPredicateClauses
import Forcing.Doctrine.Regular
import Forcing.Values.Boolean
import Compatibility.FormulaLaws
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private
    module Booleans = Forcing.Values.Boolean.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )
    module Atomics = Forcing.AtomicBoolean.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    open Forcing.BooleanImplication 𝒮 extensional B L Cm
      using ( ⊥ᴮ; _⊓ᴮ_; _⊔ᴮ_; ¬ᴮ_; _⇒̃ᴮ_; ∧̃-lb₁; ∧̃-lb₂; ∧̃-glb; ≤⊥→≡⊥; ≤-both-⊥; ∧̃⊥→≤¬; De-Morgan-∨̃; ¬ᴮ-invol; ⇒̃ᴮ-curry; ⇒̃ᴮ-mp )
    module Atomic = Atomics.AtAlgebra B L Cm Kc R reading using ( equality; membership; membership-reading; name-equality-reading )
    module Interface = Compatibility.FormulaLaws.AtAlgebra 𝒮 extensional B L Cm (Name B) using ( Name; Src; Env; module AtValues )
    open Interface using ( Src; Env )

    noName : ⊥* {ℓ} → Interface.Name
    noName ()

    private
      module Predicates = Forcing.BooleanPredicateClauses 𝒮 reflect realize extensional B L Cm Kc R reading using ( positive-bound; module Density; module Relation )
      module Algebra = Booleans.AtAlgebra B L Cm Kc R reading using ( module WithConstants )
      module Coded = Algebra.WithConstants (⊥* {ℓ}) noName using ( ⟦_⟧ᴾ; _∋_; value; value-in; value-out; code-ext; codes; value-∃-ub; value-∃-lub; value-∀-lb; value-∀-glb; module G )
      module D = Forcing.Doctrine.Regular (Coded.G.Logic.Ground.frame (⊥* {ℓ}) noName) using ( ∃ᶠ; ∀ᶠ )
      open Coded.G.Logic using ( Cond )
      open Coded using ( ⟦_⟧ᴾ; _∋_; value-in; value-out )
      open Predicates.Relation using ( below-nonzero; below-order; positive-below )

    open Coded public using ( codes )

    private
      pt : Cond → Pt B
      pt c = fst c , fst (snd c)

      nonzero : (c : Cond) → ⟨ Predicates.Density.Nonzero (pt c) ⟩♯
      nonzero c e = snd (snd c) (realize (fst c) (fst ⊥ᴮ) (cong fst e))

      le : (u v : Pt B) → ((c : Cond) → ⟨ u ∋ c ⟩♯ → ⟨ v ∋ c ⟩♯) → ⟨ u ≤ᴮ v ⟩♯
      le u v h = Predicates.positive-bound u v λ p hp → h (fst p , snd p , λ e → hp (Pt≡ (reflect (fst p) (fst ⊥ᴮ) e)))

      clash : (w : Pt B) (d c : Cond) → ⟨ Below B R (fst ⊥ᴮ) (fst d) (fst c) ⟩♯ → ⟨ w ∋ d ⟩♯ → ⟨ pt d ≤ᴮ (¬ᴮ w) ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      clash w d c b m k = below-nonzero (pt d) (pt c) b (≤-both-⊥ (pt d) w m k)

      refute : (u : Pt B) (c : Cond) → ((d : Cond) → ⟨ Below B R (fst ⊥ᴮ) (fst d) (fst c) ⟩♯ → ⟨ u ∋ d ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯)
        → ⟨ pt c ≤ᴮ (¬ᴮ u) ⟩♯
      refute u c h = ∧̃⊥→≤¬ (pt c) u (≤⊥→≡⊥ (pt c ⊓ᴮ u) (le (pt c ⊓ᴮ u) ⊥ᴮ λ d m → ⊥*-rec
        (h d (positive-below (pt d) (pt c) (nonzero d) (⊆ˢ-trans m (∧̃-lb₁ (pt c) u))) (⊆ˢ-trans m (∧̃-lb₂ (pt c) u)))))

      env : ∀ {k} → Env k → Fin k → Interface.Name
      env [] ()
      env (σ ∷ ν) i = cons noName σ (env ν) i

      env-lookup : ∀ {k} (i : Fin k) (ν : Env k) → fst (env ν i) ≡ fst (lookup i ν)
      env-lookup zero (σ ∷ ν) = refl
      env-lookup (suc i) (σ ∷ ν) = env-lookup i ν

    value : ∀ {k} → Src k → Env k → Pt B
    value φ ν = Coded.value ⟦ φ ⟧ᴾ (env ν)

    private
      atomic : ∀ {k} (φ : Src k) (ν : Env k) (u : Pt B) → ((c : Cond) → (pt c ≤ᴮ u) ≡ ⟦ φ ⟧ᴾ .fst (env ν) c) → value φ ν ≡ u
      atomic φ ν u r = Coded.code-ext (λ c m → subst ⟨_⟩♯ (sym (r c)) (value-out ⟦ φ ⟧ᴾ (env ν) {c} m))
        λ c m → value-in ⟦ φ ⟧ᴾ (env ν) {c} (subst ⟨_⟩♯ (r c) m)

      member : ∀ {k} (i j : Fin k) (ν : Env k) (s t : S) → fst (env ν i) ≡ s → fst (env ν j) ≡ t → value (var i ∈̇ var j) ν ≡ Atomic.membership s t
      member i j ν s t p q = atomic (var i ∈̇ var j) ν (Atomic.membership s t) λ c →
        Atomic.membership-reading s t (pt c) ∙ cong₂ (MemForce B R (fst ⊥ᴮ) (fst c)) (sym p) (sym q)

      law-∧ : ∀ {k} (φ ψ : Src k) (ν : Env k) → value (φ ∧̇ ψ) ν ≡ (value φ ν ⊓ᴮ value ψ ν)
      law-∧ φ ψ ν = Coded.code-ext
        (λ c m → ∧̃-glb (value φ ν) (value ψ ν) (pt c) (value-in ⟦ φ ⟧ᴾ (env ν) {c} (fst (value-out ⟦ φ ∧̇ ψ ⟧ᴾ (env ν) {c} m)))
          (value-in ⟦ ψ ⟧ᴾ (env ν) {c} (snd (value-out ⟦ φ ∧̇ ψ ⟧ᴾ (env ν) {c} m))))
        λ c m → value-in ⟦ φ ∧̇ ψ ⟧ᴾ (env ν) {c} (value-out ⟦ φ ⟧ᴾ (env ν) {c} (⊆ˢ-trans m (∧̃-lb₁ (value φ ν) (value ψ ν))) ,
          value-out ⟦ ψ ⟧ᴾ (env ν) {c} (⊆ˢ-trans m (∧̃-lb₂ (value φ ν) (value ψ ν))))

      law-⇒ : ∀ {k} (φ ψ : Src k) (ν : Env k) → value (φ ⇒̇ ψ) ν ≡ (value φ ν ⇒̃ᴮ value ψ ν)
      law-⇒ φ ψ ν = Coded.code-ext
        (λ c m → ⇒̃ᴮ-curry (pt c) u v (le (pt c ⊓ᴮ u) v λ d k → value-in ⟦ ψ ⟧ᴾ (env ν) {d} (value-out ⟦ φ ⇒̇ ψ ⟧ᴾ (env ν) {c} m d
          (positive-below (pt d) (pt c) (nonzero d) (⊆ˢ-trans k (∧̃-lb₁ (pt c) u))) (value-out ⟦ φ ⟧ᴾ (env ν) {d} (⊆ˢ-trans k (∧̃-lb₂ (pt c) u))))))
        λ c m → value-in ⟦ φ ⇒̇ ψ ⟧ᴾ (env ν) {c} λ d b x → value-out ⟦ ψ ⟧ᴾ (env ν) {d}
          (⊆ˢ-trans (∧̃-glb (u ⇒̃ᴮ v) u (pt d) (⊆ˢ-trans (below-order (pt d) (pt c) b) m) (value-in ⟦ φ ⟧ᴾ (env ν) {d} x)) (⇒̃ᴮ-mp u v))
        where
        u = value φ ν
        v = value ψ ν

      row-∃ : ∀ {k} (i : Fin k) (φ : Src (suc k)) (ν : Env k) (σ : Interface.Name)
        → value ((var zero ∈̇ var (suc i)) ∧̇ φ) (σ ∷ ν) ≡ (Atomic.membership (fst σ) (fst (lookup i ν)) ⊓ᴮ value φ (σ ∷ ν))
      row-∃ i φ ν σ = law-∧ (var zero ∈̇ var (suc i)) φ (σ ∷ ν) ∙ cong (_⊓ᴮ value φ (σ ∷ ν))
        (member zero (suc i) (σ ∷ ν) (fst σ) (fst (lookup i ν)) refl (env-lookup i ν))

      row-∀ : ∀ {k} (i : Fin k) (φ : Src (suc k)) (ν : Env k) (σ : Interface.Name)
        → value ((var zero ∈̇ var (suc i)) ⇒̇ φ) (σ ∷ ν) ≡ (Atomic.membership (fst σ) (fst (lookup i ν)) ⇒̃ᴮ value φ (σ ∷ ν))
      row-∀ i φ ν σ = law-⇒ (var zero ∈̇ var (suc i)) φ (σ ∷ ν) ∙ cong (_⇒̃ᴮ value φ (σ ∷ ν))
        (member zero (suc i) (σ ∷ ν) (fst σ) (fst (lookup i ν)) refl (env-lookup i ν))

    laws : Interface.AtValues.InterpLaws Atomic.equality Atomic.membership value
    laws = record
      { law-∈ = λ i j ν → member i j ν (fst (lookup i ν)) (fst (lookup j ν)) (env-lookup i ν) (env-lookup j ν)
      ; law-≐ = λ i j ν → atomic (var i ≐ var j) ν (Atomic.equality (fst (lookup i ν)) (fst (lookup j ν))) λ c →
          Atomic.name-equality-reading (fst (lookup i ν)) (fst (lookup j ν)) (snd (lookup i ν)) (snd (lookup j ν)) (pt c)
          ∙ cong₂ (EqForce B R (fst ⊥ᴮ) (fst c)) (sym (env-lookup i ν)) (sym (env-lookup j ν))
      ; law-∧ = law-∧
      ; law-∨ = λ φ ψ ν → let u = value φ ν ; v = value ψ ν in Coded.code-ext {value (φ ∨̇ ψ) ν} {u ⊔ᴮ v}
          (λ c m → subst (λ w → ⟨ pt c ≤ᴮ w ⟩♯) (cong ¬ᴮ_ (sym (De-Morgan-∨̃ u v)) ∙ ¬ᴮ-invol (u ⊔ᴮ v))
            (refute ((¬ᴮ u) ⊓ᴮ (¬ᴮ v)) c λ d b k → value-out ⟦ φ ∨̇ ψ ⟧ᴾ (env ν) {c} m d b
              ( (λ e b' x → clash u e d b' (value-in ⟦ φ ⟧ᴾ (env ν) {e} x) (⊆ˢ-trans (below-order (pt e) (pt d) b') (⊆ˢ-trans k (∧̃-lb₁ (¬ᴮ u) (¬ᴮ v)))))
              , (λ e b' x → clash v e d b' (value-in ⟦ ψ ⟧ᴾ (env ν) {e} x) (⊆ˢ-trans (below-order (pt e) (pt d) b') (⊆ˢ-trans k (∧̃-lb₂ (¬ᴮ u) (¬ᴮ v))))))))
          λ c m → value-in ⟦ φ ∨̇ ψ ⟧ᴾ (env ν) {c} λ d b n → clash (u ⊔ᴮ v) d c b (⊆ˢ-trans (below-order (pt d) (pt c) b) m)
            (subst (λ w → ⟨ pt d ≤ᴮ w ⟩♯) (sym (De-Morgan-∨̃ u v)) (∧̃-glb (¬ᴮ u) (¬ᴮ v) (pt d)
              (refute u d λ e b' x → fst n e b' (value-out ⟦ φ ⟧ᴾ (env ν) {e} x)) (refute v d λ e b' x → snd n e b' (value-out ⟦ ψ ⟧ᴾ (env ν) {e} x))))
      ; law-⇒ = law-⇒
      ; law-⊥ = λ ν → Coded.code-ext {value ⊥̇ ν} {⊥ᴮ}
          (λ c m → ⊥*-rec (value-out ⟦ ⊥̇ ⟧ᴾ (env ν) {c} m c (positive-below (pt c) (pt c) (nonzero c) (λ x h → h)) tt*))
          λ c m → ⊥*-rec (nonzero c (≤⊥→≡⊥ (pt c) m))
      ; law-∃-ub = λ φ ν σ → le (value φ (σ ∷ ν)) (value (∃̇ φ) ν) λ c m →
          value-in ⟦ ∃̇ φ ⟧ᴾ (env ν) {c} (value-out (D.∃ᶠ ⟦ φ ⟧ᴾ) (env ν) {c} (Coded.value-∃-ub ⟦ φ ⟧ᴾ (env ν) σ c m))
      ; law-∃-lub = λ φ ν w bound → le (value (∃̇ φ) ν) w λ c m → Coded.value-∃-lub ⟦ φ ⟧ᴾ (env ν) w (λ x d k → ⊆ˢ-trans k (bound x)) c
          (value-in (D.∃ᶠ ⟦ φ ⟧ᴾ) (env ν) {c} (value-out ⟦ ∃̇ φ ⟧ᴾ (env ν) {c} m))
      ; law-∀-lb = λ φ ν σ → le (value (∀̇ φ) ν) (value φ (σ ∷ ν)) λ c m →
          Coded.value-∀-lb ⟦ φ ⟧ᴾ (env ν) σ c (value-in (D.∀ᶠ ⟦ φ ⟧ᴾ) (env ν) {c} (value-out ⟦ ∀̇ φ ⟧ᴾ (env ν) {c} m))
      ; law-∀-glb = λ φ ν w bound → le w (value (∀̇ φ) ν) λ c m → value-in ⟦ ∀̇ φ ⟧ᴾ (env ν) {c}
          (value-out (D.∀ᶠ ⟦ φ ⟧ᴾ) (env ν) {c} (Coded.value-∀-glb ⟦ φ ⟧ᴾ (env ν) w (λ x d k → ⊆ˢ-trans k (bound x)) c m))
      ; law-∃∈-ub = λ i φ ν σ → le (Atomic.membership (fst σ) (fst (lookup i ν)) ⊓ᴮ value φ (σ ∷ ν)) (value (∃̇∈ (var i) φ) ν) λ c m →
          value-in ⟦ ∃̇∈ (var i) φ ⟧ᴾ (env ν) {c} (value-out (D.∃ᶠ ⟦ (var zero ∈̇ var (suc i)) ∧̇ φ ⟧ᴾ) (env ν) {c}
            (Coded.value-∃-ub ⟦ (var zero ∈̇ var (suc i)) ∧̇ φ ⟧ᴾ (env ν) σ c (subst (λ w → ⟨ pt c ≤ᴮ w ⟩♯) (sym (row-∃ i φ ν σ)) m)))
      ; law-∃∈-lub = λ i φ ν w bound → le (value (∃̇∈ (var i) φ) ν) w λ c m → Coded.value-∃-lub ⟦ (var zero ∈̇ var (suc i)) ∧̇ φ ⟧ᴾ (env ν) w
          (λ x d k → ⊆ˢ-trans k (subst (λ a → ⟨ a ≤ᴮ w ⟩♯) (sym (row-∃ i φ ν x)) (bound x))) c
          (value-in (D.∃ᶠ ⟦ (var zero ∈̇ var (suc i)) ∧̇ φ ⟧ᴾ) (env ν) {c} (value-out ⟦ ∃̇∈ (var i) φ ⟧ᴾ (env ν) {c} m))
      ; law-∀∈-lb = λ i φ ν σ → le (value (∀̇∈ (var i) φ) ν) (Atomic.membership (fst σ) (fst (lookup i ν)) ⇒̃ᴮ value φ (σ ∷ ν)) λ c m →
          subst (λ w → ⟨ pt c ≤ᴮ w ⟩♯) (row-∀ i φ ν σ) (Coded.value-∀-lb ⟦ (var zero ∈̇ var (suc i)) ⇒̇ φ ⟧ᴾ (env ν) σ c
            (value-in (D.∀ᶠ ⟦ (var zero ∈̇ var (suc i)) ⇒̇ φ ⟧ᴾ) (env ν) {c} (value-out ⟦ ∀̇∈ (var i) φ ⟧ᴾ (env ν) {c} m)))
      ; law-∀∈-glb = λ i φ ν w bound → le w (value (∀̇∈ (var i) φ) ν) λ c m → value-in ⟦ ∀̇∈ (var i) φ ⟧ᴾ (env ν) {c}
          (value-out (D.∀ᶠ ⟦ (var zero ∈̇ var (suc i)) ⇒̇ φ ⟧ᴾ) (env ν) {c} (Coded.value-∀-glb ⟦ (var zero ∈̇ var (suc i)) ⇒̇ φ ⟧ᴾ (env ν) w
            (λ x d k → ⊆ˢ-trans k (subst (λ a → ⟨ w ≤ᴮ a ⟩♯) (sym (row-∀ i φ ν x)) (bound x))) c m))
      }
