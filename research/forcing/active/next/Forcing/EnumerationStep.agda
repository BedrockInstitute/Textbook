{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.EnumerationStep {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∃̇∈; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading; instantiate; instantiate-reading )
open import Forcing.Infinity 𝒮 using ( Empty; emptyAt )
open import Forcing.OrdinaryChoice 𝒮 using ( Selected )
open import Forcing.RecursionSyntax 𝒮 using ( Domain; Compatible; Operator; Result )
import Forcing.OrdinaryOperations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Covered : S → S → S → Ω♯ (ℓ-suc ℓ)
Covered F i y = ∃̄[ j ∶ S ] (j ∈ˢ i) ∧̃ Entry j y F

Body : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Body A F i y = (y ∈ˢ A) ∧̃ (Covered F i y ⇒̃ ⊥̃)

Residual : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Residual A F i T = ∀̃[ y ∶ S ] ((y ∈ˢ T) ⇒̃ Body A F i y) ∧̃ (Body A F i y ⇒̃ (y ∈ˢ T))

Choice : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Choice C a T y = ((y ∈ˢ T) ∧̃ Entry T y C) ∨̄ (Empty T ∧̃ (y ≈ˢ a))

Step : S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Step A C a F i y = ∃̄[ T ∶ S ] Residual A F i T ∧̃ Choice C a T y

bodyAt : ∀ {n} → S → Fin n → Fin n → Fin n → Formula S n
bodyAt A F i y = (var y ∈̇ con A) ∧̇
  ((∃̇∈ (var i) (entryAt zero (suc y) (suc F))) ⇒̇ ⊥̇)

residualAt : ∀ {n} → S → Fin n → Fin n → Fin n → Formula S n
residualAt A F i T = ∀̇ (((var zero ∈̇ var (suc T)) ⇒̇ bodyAt A (suc F) (suc i) zero)
  ∧̇ (bodyAt A (suc F) (suc i) zero ⇒̇ (var zero ∈̇ var (suc T))))

body-reading : ∀ {n} (A : S) (F i y : Fin n) (γ : Vec S n)
  → (γ ⊨ bodyAt A F i y) ≡ Body A (lookup F γ) (lookup i γ) (lookup y γ)
body-reading A F i y γ = Ω♯≡ (λ h → h) (λ h → h)

private
  stepSchema : S → Formula S 5
  stepSchema A = ∃̇ (residualAt A (suc (suc (suc zero))) (suc (suc zero)) zero
    ∧̇ (((var (suc zero) ∈̇ var zero) ∧̇ entryAt zero (suc zero) (suc (suc (suc (suc zero)))))
      ∨̇ (emptyAt zero ∧̇ (var (suc zero) ≐ var (suc (suc (suc (suc (suc zero)))))))))

  positions : S → S → Fin 5 → Term S 3
  positions C a zero = var zero
  positions C a (suc zero) = var (suc zero)
  positions C a (suc (suc zero)) = var (suc (suc zero))
  positions C a (suc (suc (suc zero))) = con C
  positions C a (suc (suc (suc (suc zero)))) = con a

enumStep : S → S → S → Formula S 3
enumStep A C a = instantiate (positions C a) (stepSchema A)

step-reading : (A C a F i y : S) → Result (enumStep A C a) F i y ≡ Step A C a F i y
step-reading A C a F i y = instantiate-reading (positions C a) (stepSchema A) (y ∷ i ∷ F ∷ [])
  (y ∷ i ∷ F ∷ C ∷ a ∷ [])
  (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl
     ; (suc (suc (suc zero))) → refl ; (suc (suc (suc (suc zero)))) → refl })

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription)
  (A C a : S) (selector : ⟨ Selected A C ⟩♯) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasSeparation )

  private
    residualSchema : Formula S 3
    residualSchema = (∃̇∈ (var (suc (suc zero))) (entryAt zero (suc zero) (suc (suc zero)))) ⇒̇ ⊥̇

  residual : S → S → S
  residual F i = ℩ (Sets.hasSeparation A (unary residualSchema (F ∷ i ∷ [])))

  residual-law : (F i : S) → ⟨ Residual A F i (residual F i) ⟩♯
  residual-law F i y = forward , backward
    where
    supplier = Sets.hasSeparation A (unary residualSchema (F ∷ i ∷ []))
    reading : (y ∈ˢ residual F i) ≡ Body A F i y
    reading = ℩-spec supplier y ∙ cong ((y ∈ˢ A) ∧̃_) (unary-reading residualSchema (F ∷ i ∷ []) y)
    forward = subst ⟨_⟩♯ reading
    backward = subst ⟨_⟩♯ (sym reading)

  private
    residual-unique : (F i T U : S) → ⟨ Residual A F i T ⟩♯ → ⟨ Residual A F i U ⟩♯ → T ≡ U
    residual-unique F i T U first second = Sets.extensional (λ y → Ω♯≡
      (λ member → snd (second y) (fst (first y) member)) (λ member → snd (first y) (fst (second y) member)))

    covered-transfer : (F G i y : S) → ⟨ Domain G i ⟩♯ → ⟨ Compatible F G i ⟩♯
      → ⟨ Covered F i y ⟩♯ → ⟨ Covered G i y ⟩♯
    covered-transfer F G i y domain agrees = rec¬¬ (Covered G i y)
      (λ { (j , hj , entry) → map¬¬ (λ { (t , target) → j , hj ,
        subst (λ v → ⟨ Entry j v G ⟩♯) (sym (reflect y t (agrees j hj y t (entry , target)))) target }) (domain j hj) })

    relocated : (F G i T : S) → ⟨ Domain F i ⟩♯ → ⟨ Domain G i ⟩♯ → ⟨ Compatible F G i ⟩♯
      → ⟨ Residual A F i T ⟩♯ → ⟨ Residual A G i T ⟩♯
    relocated F G i T domainF domainG agrees original y =
      (λ member → fst (fst (original y) member) , λ covered → snd (fst (original y) member)
        (covered-transfer G F i y domainF reversed covered)) ,
      (λ body → snd (original y) (fst body , λ covered → snd body (covered-transfer F G i y domainG agrees covered)))
      where
      reversed : ⟨ Compatible G F i ⟩♯
      reversed j hj s t (hs , ht) = realize s t (sym (reflect t s (agrees j hj t s (ht , hs))))

    choice-total : (F i : S) → ⟨ ∃̄[ y ∶ S ] Step A C a F i y ⟩♯
    choice-total F i = byCases (∃̄[ y ∶ S ] y ∈ˢ residual F i) (∃̄[ y ∶ S ] Step A C a F i y)
      (λ inhabited → map¬¬ (λ { (y , hy , entry , unique) → y ,
        ∣ residual F i , residual-law F i , ∣ inl (hy , entry) ∣¬¬ ∣¬¬ })
        (selector (residual F i) ((λ y hy → fst (fst (residual-law F i y) hy)) , inhabited)))
      λ empty → ∣ a , ∣ residual F i , residual-law F i ,
        ∣ inr ((λ y hy → empty ∣ y , hy ∣¬¬) , realize a a refl) ∣¬¬ ∣¬¬ ∣¬¬

    choice-functional : (T x y : S) → ⟨ T ⊆ˢ A ⟩♯ → ⟨ Choice C a T x ⟩♯ → ⟨ Choice C a T y ⟩♯ → ⟨ x ≈ˢ y ⟩♯
    choice-functional T x y subset first second = rec¬¬ (x ≈ˢ y) compare first
      where
      compare : ⟨ (x ∈ˢ T) ∧̃ Entry T x C ⟩♯ ⊎ ⟨ Empty T ∧̃ (x ≈ˢ a) ⟩♯ → ⟨ x ≈ˢ y ⟩♯
      compare (inl (hx , entryX)) = rec¬¬ (x ≈ˢ y)
        (λ { (inl (hy , entryY)) → rec¬¬ (x ≈ˢ y)
          (λ { (z , hz , selected , unique) → realize x y (reflect x z (unique x entryX) ∙ sym (reflect y z (unique y entryY))) })
          (selector T (subset , ∣ x , hx ∣¬¬))
           ; (inr (empty , same)) → ⊥*-rec (empty x hx) }) second
      compare (inr (empty , sameX)) = rec¬¬ (x ≈ˢ y)
        (λ { (inl (hy , entry)) → ⊥*-rec (empty y hy)
           ; (inr (otherEmpty , sameY)) → realize x y (reflect x a sameX ∙ sym (reflect y a sameY)) }) second

  operator : (D : S) → Operator D (enumStep A C a)
  operator D = record
    { total = λ F i hi domain → map¬¬ (λ { (y , step) → y , subst ⟨_⟩♯ (sym (step-reading A C a F i y)) step }) (choice-total F i)
    ; relocate = λ F G i y hi domainF domainG agrees result → subst ⟨_⟩♯ (sym (step-reading A C a G i y))
        (map¬¬ (λ { (T , law , choice) → T , relocated F G i T domainF domainG agrees law , choice })
          (subst ⟨_⟩♯ (step-reading A C a F i y) result))
    ; functional = λ F i x y hi domain first second → rec¬¬ (x ≈ˢ y)
        (λ { (T , lawT , choiceX) → rec¬¬ (x ≈ˢ y)
          (λ { (U , lawU , choiceY) → choice-functional T x y (λ z hz → fst (fst (lawT z) hz)) choiceX
            (subst (λ V → ⟨ Choice C a V y ⟩♯) (sym (residual-unique F i T U lawT lawU)) choiceY) })
          (subst ⟨_⟩♯ (step-reading A C a F i y) second) }) (subst ⟨_⟩♯ (step-reading A C a F i x) first)
    }
