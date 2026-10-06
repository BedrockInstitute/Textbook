{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaBooleanQuantifiers {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; var; con; _∧̇_; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; instantiate; instantiate-reading; Fits )
open import Forcing.Names 𝒮 using ( Name; nameAt )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.NameFamilies 𝒮 using ( FamilySupport )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Pt≡; Lattice; Complement; CodedComplete; _≤ᴮ_ )
import Forcing.FormulaBooleanClauses
import Forcing.BooleanImplication
import Forcing.NameFamilies
import Forcing.OrdinaryOperations

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Clauses = Forcing.FormulaBooleanClauses.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )

  module AtAlgebra (lem : LEM ℓ) (B : S) (L : Lattice B)
    (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private module Logic = Clauses.AtAlgebra lem B L Cm Kc R reading using ( module WithConstants )
    open Forcing.BooleanImplication 𝒮 extensional B L Cm using ( ≤ᴮ-antisym )
    open CodedComplete Kc

    private
      nameParameters : ∀ {n} → Fin n → Fin 2 → Term S n
      nameParameters i zero = con B
      nameParameters i (suc zero) = var i

      name-fits : ∀ {n} (i : Fin n) (γ : Vec S n)
        → Fits (nameParameters i) γ (B ∷ lookup i γ ∷ [])
      name-fits i γ zero = refl
      name-fits i γ (suc zero) = refl

    nameFormula : ∀ {n} → Fin n → Formula S n
    nameFormula i = instantiate (nameParameters i) (nameAt zero (suc zero))

    name-formula-reading : ∀ {n} (i : Fin n) (γ : Vec S n)
      → (γ ⊨ nameFormula i) ≡ Name B (lookup i γ)
    name-formula-reading i γ = instantiate-reading (nameParameters i)
      (nameAt zero (suc zero)) γ (B ∷ lookup i γ ∷ []) (name-fits i γ)

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩) where

      module Logical = Logic.WithConstants K ι constants using ( existential-least; existential-upper; universal-greatest; universal-lower; module Values )
      module Values = Logical.Values using ( value; value-bounded; value-only; value-reading; value-total; valueFormula; module Compiled; module Formulas )
      open Values using ( value; valueFormula; value-bounded; value-total; value-only )
      open Values.Formulas using ( Named )

      private
        valueParameters : ∀ {n} → Vec S n → Fin (2 + n) → Term S 2
        valueParameters γ zero = var (suc zero)
        valueParameters γ (suc zero) = var zero
        valueParameters γ (suc (suc i)) = con (lookup i γ)

        value-fits : ∀ {n} (γ : Vec S n) (x v : S)
          → Fits (valueParameters γ) (x ∷ v ∷ []) (v ∷ x ∷ γ)
        value-fits γ x v zero = refl
        value-fits γ x v (suc zero) = refl
        value-fits γ x v (suc (suc i)) = refl

      familyFormula : ∀ {n} → Formula K (suc n) → Vec S n → Formula S 2
      familyFormula φ γ = nameFormula zero ∧̇ instantiate (valueParameters γ) (valueFormula φ)

      family-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (x v : S)
        → ((x ∷ v ∷ []) ⊨ familyFormula φ γ)
          ≡ (Name B x ⊓ ((v ∷ x ∷ γ) ⊨ valueFormula φ))
      family-reading φ γ x v = cong₂ _⊓_ (name-formula-reading zero (x ∷ v ∷ []))
        (instantiate-reading (valueParameters γ) (valueFormula φ)
          (x ∷ v ∷ []) (v ∷ x ∷ γ) (value-fits γ x v))

      imageFormula : ∀ {n} → Formula K (suc n) → Vec S n → Formula S 1
      imageFormula φ γ = ∃̇ familyFormula φ γ

      image-formula-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (v : S)
        → ((v ∷ []) ⊨ imageFormula φ γ)
          ≡ (∃[ x ∶ S ] Name B x ⊓ ((v ∷ x ∷ γ) ⊨ valueFormula φ))
      image-formula-reading φ γ v = cong (λ P → ∃[ x ∶ S ] P x)
        (funExt (λ x → family-reading φ γ x v))

      image : ∀ {n} → Formula K (suc n) → Vec S n → S
      image φ γ = ℩ (separate B (imageFormula φ γ))

      image-bounded : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → ⟨ image φ γ ⊆ˢ B ⟩
      image-bounded φ γ v hv = fst (subst ⟨_⟩ (℩-spec (separate B (imageFormula φ γ)) v) hv)

      image-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (v : S)
        → (v ∈ˢ image φ γ) ≡ (∃[ x ∶ S ] Name B x ⊓ ((v ∷ x ∷ γ) ⊨ valueFormula φ))
      image-reading φ γ v = ℩-spec (separate B (imageFormula φ γ)) v
        ∙ cong ((v ∈ˢ B) ⊓_) (image-formula-reading φ γ v)
        ∙ ⇔toPath snd (λ found → rec₁ ⟨ v ∈ˢ B ⟩isProp
          (λ { (x , hx , graph) → value-bounded φ (x ∷ γ) v graph }) found , found)

      graph-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (v x : S)
        → ((v ∷ x ∷ γ) ⊨ valueFormula φ)
          ≡ ((v ≡ fst (value φ (x ∷ γ))) , isSetS v (fst (value φ (x ∷ γ))))
      graph-reading φ γ v x = ⇔toPath (value-only φ (x ∷ γ) v)
        (λ same → subst (λ w → ⟨ (w ∷ x ∷ γ) ⊨ valueFormula φ ⟩) (sym same) (value-total φ (x ∷ γ)))

      image-value-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (v : S)
        → (v ∈ˢ image φ γ) ≡ (∃[ x ∶ S ] Name B x
          ⊓ ((v ≡ fst (value φ (x ∷ γ))) , isSetS v (fst (value φ (x ∷ γ)))))
      image-value-reading φ γ v = image-reading φ γ v
        ∙ cong (λ P → ∃[ x ∶ S ] Name B x ⊓ P x) (funExt (graph-reading φ γ v))

      image-in : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (x : S)
        → ⟨ Name B x ⟩ → ⟨ fst (value φ (x ∷ γ)) ∈ˢ image φ γ ⟩
      image-in φ γ x hx = subst ⟨_⟩ (sym (image-reading φ γ (fst (value φ (x ∷ γ)))))
        ∣ x , hx , value-total φ (x ∷ γ) ∣₁

      universal-value : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
        → value (∀̇ φ) γ ≡ infᴮ (image φ γ) (image-bounded φ γ)
      universal-value φ γ named = ≤ᴮ-antisym
        (inf-glb (image φ γ) (image-bounded φ γ) (value (∀̇ φ) γ) (λ u hu →
          rec₁ ⟨ value (∀̇ φ) γ ≤ᴮ u ⟩isProp
            (λ { (x , hx , same) → subst (λ w → ⟨ value (∀̇ φ) γ ≤ᴮ w ⟩)
              (sym (Pt≡ {u = u} {v = value φ (x ∷ γ)} same)) (Logical.universal-lower φ γ named x hx) })
            (subst ⟨_⟩ (image-value-reading φ γ (fst u)) hu)))
        (Logical.universal-greatest φ γ named (infᴮ (image φ γ) (image-bounded φ γ))
          (λ x hx → inf-lb (image φ γ) (image-bounded φ γ) (value φ (x ∷ γ)) (image-in φ γ x hx)))

      existential-value : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
        → value (∃̇ φ) γ ≡ supᴮ (image φ γ) (image-bounded φ γ)
      existential-value φ γ named = ≤ᴮ-antisym
        (Logical.existential-least φ γ named (supᴮ (image φ γ) (image-bounded φ γ))
          (λ x hx → sup-ub (image φ γ) (image-bounded φ γ) (value φ (x ∷ γ)) (image-in φ γ x hx)))
        (sup-lub (image φ γ) (image-bounded φ γ) (value (∃̇ φ) γ) (λ u hu →
          rec₁ ⟨ u ≤ᴮ value (∃̇ φ) γ ⟩isProp
            (λ { (x , hx , same) → subst (λ w → ⟨ w ≤ᴮ value (∃̇ φ) γ ⟩)
              (sym (Pt≡ {u = u} {v = value φ (x ∷ γ)} same)) (Logical.existential-upper φ γ named x hx) })
            (subst ⟨_⟩ (image-value-reading φ γ (fst u)) hu)))

      Pool : ∀ {n} → Formula K (suc n) → Vec S n → S → hProp ℓ
      Pool φ γ A = (∀[ x ∶ S ] (x ∈ˢ A) ⇒ Name B x)
        ⊓ (∀[ v ∶ S ] (v ∈ˢ image φ γ) ⇒
          (∃[ x ∶ S ] (x ∈ˢ A) ⊓ ((v ∷ x ∷ γ) ⊨ valueFormula φ)))

      module WithCollection (collect : HasCollection) where

        private module Families = Forcing.NameFamilies.WithOperations 𝒮 separate unite collect using ( family-support )

        pool-exists : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → ⟨ ∃[ A ∶ S ] Pool φ γ A ⟩
        pool-exists φ γ = rec₁ ⟨ ∃[ A ∶ S ] Pool φ γ A ⟩isProp build
          (collect (image φ γ) (familyFormula φ γ) (λ v hv → map₁
            (λ { (x , hx , graph) → x , subst ⟨_⟩ (sym (family-reading φ γ x v)) (hx , graph) })
            (subst ⟨_⟩ (image-reading φ γ v) hv)))
          where
          build : Σ[ D ∶ S ] ((v : S) → ⟨ v ∈ˢ image φ γ ⟩
            → ⟨ ∃[ x ∶ S ] (x ∈ˢ D) ⊓ ((x ∷ v ∷ []) ⊨ familyFormula φ γ) ⟩)
            → ⟨ ∃[ A ∶ S ] Pool φ γ A ⟩
          build (D , covered) = ∣ A , names , complete ∣₁
            where
            A = ℩ (separate D (nameFormula zero))
            member : (x : S) → (x ∈ˢ A) ≡ ((x ∈ˢ D) ⊓ Name B x)
            member x = ℩-spec (separate D (nameFormula zero)) x
              ∙ cong ((x ∈ˢ D) ⊓_) (name-formula-reading zero (x ∷ []))
            names : (x : S) → ⟨ x ∈ˢ A ⟩ → ⟨ Name B x ⟩
            names x hx = snd (subst ⟨_⟩ (member x) hx)
            complete : (v : S) → ⟨ v ∈ˢ image φ γ ⟩
              → ⟨ ∃[ x ∶ S ] (x ∈ˢ A) ⊓ ((v ∷ x ∷ γ) ⊨ valueFormula φ) ⟩
            complete v hv = map₁ (λ { (x , hx , body) →
              let relation = subst ⟨_⟩ (family-reading φ γ x v) body
              in x , subst ⟨_⟩ (sym (member x)) (hx , fst relation) , snd relation }) (covered v hv)

        supported-pool : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n)
          → ⟨ ∃[ A ∶ S ] Pool φ γ A ⊓ FamilySupport B A ⟩
        supported-pool φ γ = rec₁ ⟨ ∃[ A ∶ S ] Pool φ γ A ⊓ FamilySupport B A ⟩isProp
          (λ { (A , names , covered) → ∣ A , (names , covered) ,
            Families.family-support B A names ∣₁ }) (pool-exists φ γ)

module FromZFC (model : OrdinaryZFC) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  open WithOperations (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
    Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower public
