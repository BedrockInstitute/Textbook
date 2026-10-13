{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.TransitiveHull {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _≐_; _∨̇_; _∧̇_; _⇒̇_; ∃̇_; ∃̇∈; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Transitivity 𝒮 using ( Transitive )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading )
open import Forcing.RecursionSyntax 𝒮 using ( Domain; Result; Graph; Compatible; Operator )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.GraphOperations
import Forcing.BoundedRecursion
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Body : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Body a F i z = (z ≈ˢ a) ∨̄ (∃̄[ j ∶ S ] (j ∈ˢ i) ∧̃
  (∃̄[ t ∶ S ] Entry j t F ∧̃ (∃̄[ y ∶ S ] (y ∈ˢ t) ∧̃ (z ∈ˢ y))))

bodyAt : ∀ {n} → S → Fin n → Fin n → Fin n → Formula S n
bodyAt a F i z = (var z ≐ con a) ∨̇ (∃̇∈ (var i) (∃̇
  (entryAt (suc zero) zero (suc (suc F))
    ∧̇ (∃̇∈ (var zero) (var (suc (suc (suc z))) ∈̇ var zero)))))

body-reading : ∀ {n} (a : S) (F i z : Fin n) (γ : Vec S n)
  → (γ ⊨ bodyAt a F i z) ≡ Body a (lookup F γ) (lookup i γ) (lookup z γ)
body-reading a F i z γ = Ω♯≡ (λ h → h) (λ h → h)

HullStep : S → S → S → S → Ω♯ (ℓ-suc ℓ)
HullStep a F i v = ∀̃[ z ∶ S ]
  ((z ∈ˢ v) ⇒̃ Body a F i z) ∧̃ (Body a F i z ⇒̃ (z ∈ˢ v))

hullStep : S → Formula S 3
hullStep a = ∀̇ (((var zero ∈̇ var (suc zero))
    ⇒̇ bodyAt a (suc (suc (suc zero))) (suc (suc zero)) zero)
  ∧̇ (bodyAt a (suc (suc (suc zero))) (suc (suc zero)) zero
    ⇒̇ (var zero ∈̇ var (suc zero))))

hull-step-reading : (a F i v : S) → Result (hullStep a) F i v ≡ HullStep a F i v
hull-step-reading a F i v = Ω♯≡ (λ h → h) (λ h → h)

HasHulls : Type (ℓ-suc ℓ)
HasHulls = (a : S) → ⟨ ∃̄[ H ∶ S ] (a ∈ˢ H) ∧̃ Transitive H ⟩♯

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair; hasSeparation; hasUnion; hasReplacement )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( omega-successor; omega-transitive; omega-zero; successor; successor-spec; zero-set; ω; natural-unique )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; insert; insert-reading; range; range-reading; union; union-reading )
  open Operations using ( union; union-reading; range; range-reading; entry-range; insert; insert-reading )

  private
    restrictedSchema : Formula S 3
    restrictedSchema = ∃̇∈ (var (suc zero)) (entryAt zero (suc zero) (suc (suc (suc zero))))

    restrictedFormula : S → S → Formula S 1
    restrictedFormula F i = unary restrictedSchema (i ∷ F ∷ [])

    restricted-reading : (F i t : S) → ((t ∷ []) ⊨ restrictedFormula F i)
      ≡ (∃̄[ j ∶ S ] (j ∈ˢ i) ∧̃ Entry j t F)
    restricted-reading F i t = unary-reading restrictedSchema (i ∷ F ∷ []) t

    restricted : S → S → S
    restricted F i = ℩ (Sets.hasSeparation (range F) (restrictedFormula F i))

    restricted-spec : (F i t : S) → (t ∈ˢ restricted F i)
      ≡ (∃̄[ j ∶ S ] (j ∈ˢ i) ∧̃ Entry j t F)
    restricted-spec F i t = Ω♯≡
      (λ ht → subst ⟨_⟩♯ (restricted-reading F i t)
        (snd (subst ⟨_⟩♯ (℩-spec supplier t) ht)))
      (λ body → subst ⟨_⟩♯ (sym (℩-spec supplier t))
        (rec¬¬ (t ∈ˢ range F) (λ { (j , hj , entry) → entry-range F j t entry }) body ,
          subst ⟨_⟩♯ (sym (restricted-reading F i t)) body))
      where
      supplier = Sets.hasSeparation (range F) (restrictedFormula F i)

    value : S → S → S → S
    value a F i = insert (union (union (restricted F i))) a

    value-spec : (a F i : S) → ⟨ HullStep a F i (value a F i) ⟩♯
    value-spec a F i z = forward , backward
      where
      R = restricted F i
      T = union (union R)

      forward : ⟨ z ∈ˢ value a F i ⟩♯ → ⟨ Body a F i z ⟩♯
      forward hz = rec¬¬ (Body a F i z)
        (λ { (inr equal) → ∣ inl equal ∣¬¬
           ; (inl member) → rec¬¬ (Body a F i z)
             (λ { (y , hy , hz) → rec¬¬ (Body a F i z)
               (λ { (t , ht , hy) → map¬¬
                 (λ { (j , hj , entry) → inr ∣ j , hj , ∣ t , entry , ∣ y , hy , hz ∣¬¬ ∣¬¬ ∣¬¬ })
                 (subst ⟨_⟩♯ (restricted-spec F i t) ht) })
               (subst ⟨_⟩♯ (union-reading R y) hy) })
             (subst ⟨_⟩♯ (union-reading (union R) z) member) })
        (subst ⟨_⟩♯ (insert-reading T a z) hz)

      backward : ⟨ Body a F i z ⟩♯ → ⟨ z ∈ˢ value a F i ⟩♯
      backward = rec¬¬ (z ∈ˢ value a F i)
        (λ { (inl equal) → subst ⟨_⟩♯ (sym (insert-reading T a z)) ∣ inr equal ∣¬¬
           ; (inr descendants) → rec¬¬ (z ∈ˢ value a F i)
             (λ { (j , hj , outputs) → rec¬¬ (z ∈ˢ value a F i)
               (λ { (t , entry , children) → rec¬¬ (z ∈ˢ value a F i)
                 (λ { (y , hy , hz) → subst ⟨_⟩♯ (sym (insert-reading T a z)) ∣ inl
                   (subst ⟨_⟩♯ (sym (union-reading (union R) z)) ∣ y ,
                     subst ⟨_⟩♯ (sym (union-reading R y)) ∣ t ,
                       subst ⟨_⟩♯ (sym (restricted-spec F i t)) ∣ j , hj , entry ∣¬¬ , hy ∣¬¬ , hz ∣¬¬) ∣¬¬ })
                 children }) outputs }) descendants })

    body-transfer : (a F G i z : S) → ⟨ Domain G i ⟩♯ → ⟨ Compatible F G i ⟩♯
      → ⟨ Body a F i z ⟩♯ → ⟨ Body a G i z ⟩♯
    body-transfer a F G i z domain agrees = rec¬¬ (Body a G i z)
      (λ { (inl equal) → ∣ inl equal ∣¬¬
         ; (inr descendants) → rec¬¬ (Body a G i z)
           (λ { (j , hj , outputs) → rec¬¬ (Body a G i z)
             (λ { (t , entry , children) → map¬¬ (λ { (u , hu) → inr ∣ j , hj ,
               ∣ u , hu , subst (λ v → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ v) ∧̃ (z ∈ˢ y) ⟩♯)
                 (reflect t u (agrees j hj t u (entry , hu))) children ∣¬¬ ∣¬¬ }) (domain j hj) })
             outputs }) descendants })

    hull-operator : (a D : S) → Operator D (hullStep a)
    hull-operator a D = record
      { total = λ F i hi domain → ∣ value a F i , value-spec a F i ∣¬¬
      ; relocate = λ F G i v hi domainF domainG agrees result → λ z →
          (λ hz → body-transfer a F G i z domainG agrees (fst (result z) hz)) ,
          (λ body → snd (result z) (body-transfer a G F i z domainF
            (λ j hj s t (hs , ht) → realize s t (sym (reflect t s (agrees j hj t s (ht , hs))))) body))
      ; functional = λ F i s t hi domain hs ht → realize s t (Sets.extensional
          (λ z → Ω♯≡ (λ hz → snd (ht z) (fst (hs z) hz))
            (λ hz → snd (hs z) (fst (ht z) hz))))
      }

  hasHulls : HasHulls
  hasHulls a = map¬¬ build Recursion.complete
    where
    module Recursion = Forcing.BoundedRecursion.FromTheory 𝒮 reflect realize models describes
      Naturals.ω Naturals.omega-transitive (hullStep a) (hull-operator a Naturals.ω) using ( complete; graph-domain; unique )

    build : Σ[ F ∶ S ] ⟨ Graph Naturals.ω (hullStep a) F ∧̃ Domain F Naturals.ω ⟩♯
      → Σ[ H ∶ S ] ⟨ (a ∈ˢ H) ∧̃ Transitive H ⟩♯
    build (F , graph , domain) = H , contains , transitive
      where
      H = union (range F)

      into-hull : (i t z : S) → ⟨ Entry i t F ⟩♯ → ⟨ z ∈ˢ t ⟩♯ → ⟨ z ∈ˢ H ⟩♯
      into-hull i t z entry member = subst ⟨_⟩♯ (sym (union-reading (range F) z))
        ∣ t , entry-range F i t entry , member ∣¬¬

      contains : ⟨ a ∈ˢ H ⟩♯
      contains = rec¬¬ (a ∈ˢ H)
        (λ { (t , entry) → into-hull Naturals.zero-set t a entry
          (snd (snd (snd graph Naturals.zero-set t entry) a) ∣ inl (realize a a refl) ∣¬¬) })
        (domain Naturals.zero-set Naturals.omega-zero)

      transitive : ⟨ Transitive H ⟩♯
      transitive z hz y hy = rec¬¬ (y ∈ˢ H)
        (λ { (t , ht , hz) → rec¬¬ (y ∈ˢ H)
          (λ { (i , entry) → later i t entry hz }) (subst ⟨_⟩♯ (range-reading F t) ht) })
        (subst ⟨_⟩♯ (union-reading (range F) z) hz)
        where
        later : (i t : S) → ⟨ Entry i t F ⟩♯ → ⟨ z ∈ˢ t ⟩♯ → ⟨ y ∈ˢ H ⟩♯
        later i t entry hz = rec¬¬ (y ∈ˢ H)
          (λ { (v , root) → into-hull j v y root
            (snd (snd (snd graph j v root) y) ∣ inr ∣ i , before ,
              ∣ t , entry , ∣ z , hz , hy ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬) }) (domain j hj)
          where
          j = Naturals.successor i
          hj = Naturals.omega-successor i (Recursion.graph-domain F i t graph entry)
          before = subst ⟨_⟩♯ (sym (Naturals.successor-spec i i)) ∣ inr (realize i i refl) ∣¬¬

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
