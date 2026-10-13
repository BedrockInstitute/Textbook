{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinaryTheory {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _∧̇_; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import Forcing.AxiomSyntax
  using ( PureFormula; ZFAxiom; ZFCAxiom; zfSentence; zfcSentence; close
        ; separationCore; collectionCore; replacementCore; unaryUnderTwo; binaryUnderOne; binaryUnderTwo
        ; firstOutput; secondOutput; imageBody )
open import FOL.Manipulation.Renaming using ( renameFo )
open import Forcing.Coding 𝒮 using ( unary; unary-reading; binary; binary-reading )
open import Forcing.Foundation 𝒮 using ( HasFoundation )
open import Forcing.Infinity 𝒮 using ( HasInfinity )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
import FOL.Manipulation.Renaming
import Forcing.AxiomSyntax
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
private module Pure = At ⊥₀ (⊥₀-rec {A = S}) using ( _⊨_ )
private module Literal = At S id using ( _⊨_ )
private module Renaming = FOL.Manipulation.Renaming.Sat 𝒮 (stableTruth _) (⊥₀-rec {A = S}) using ( ⊨-rename )
private module LiteralRenaming = FOL.Manipulation.Renaming.Sat 𝒮 (stableTruth _) id using ( ⊨-rename )
private module Syntax = Forcing.AxiomSyntax using ( choice; collection; empty; extensionality; foundation; infinity; pairing; power; replacement; separation; union; zf )
open Pure using ( _⊨_ )

ModelsZF : Type (ℓ-suc ℓ)
ModelsZF = (axiom : ZFAxiom) → ⟨ [] ⊨ zfSentence axiom ⟩♯

ModelsZFC : Type (ℓ-suc ℓ)
ModelsZFC = (axiom : ZFCAxiom) → ⟨ [] ⊨ zfcSentence axiom ⟩♯

record OrdinaryZFC : Type (ℓ-suc ℓ) where
  field
    point : S
    equality-reflects : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y
    equality-realizes : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯
    axioms : ModelsZFC

close-in : ∀ {n} (φ : PureFormula n) → ((γ : Vec S n) → ⟨ γ ⊨ φ ⟩♯) → ⟨ [] ⊨ close φ ⟩♯
close-in {zero} φ all = all []
close-in {suc n} φ all = close-in (∀̇ φ) (λ γ x → all (x ∷ γ))

close-out : ∀ {n} (φ : PureFormula n) → ⟨ [] ⊨ close φ ⟩♯ → (γ : Vec S n) → ⟨ γ ⊨ φ ⟩♯
close-out {zero} φ h [] = h
close-out {suc n} φ h (x ∷ γ) = close-out (∀̇ φ) h γ x

unaryFormula : ∀ {n} → PureFormula (suc n) → Vec S n → Formula S 1
unaryFormula φ γ = unary (mapFo ⊥₀-rec φ) γ

unaryFormula-reading : ∀ {n} (φ : PureFormula (suc n)) (γ : Vec S n) (x : S)
  → Literal._⊨_ (x ∷ []) (unaryFormula φ γ) ≡ ((x ∷ γ) ⊨ φ)
unaryFormula-reading φ γ x = unary-reading (mapFo ⊥₀-rec φ) γ x
  ∙ ⊨-map 𝒮 (stableTruth _) ⊥₀-rec id φ (x ∷ γ)

binaryFormula : ∀ {n} → PureFormula (2 + n) → Vec S n → Formula S 2
binaryFormula φ γ = binary (mapFo ⊥₀-rec φ) γ

binaryFormula-reading : ∀ {n} (φ : PureFormula (2 + n)) (γ : Vec S n) (y x : S)
  → Literal._⊨_ (y ∷ x ∷ []) (binaryFormula φ γ) ≡ ((y ∷ x ∷ γ) ⊨ φ)
binaryFormula-reading φ γ y x = binary-reading (mapFo ⊥₀-rec φ) γ y x
  ∙ ⊨-map 𝒮 (stableTruth _) ⊥₀-rec id φ (y ∷ x ∷ γ)

Separation : ∀ {n} → PureFormula (suc n) → Vec S n → Ω♯ (ℓ-suc ℓ)
Separation φ γ = ∀̃[ a ∶ S ] ∃̄[ b ∶ S ] ∀̃[ x ∶ S ]
  ((x ∈ˢ b) ⇒̃ ((x ∈ˢ a) ∧̃ ((x ∷ γ) ⊨ φ)))
    ∧̃ (((x ∈ˢ a) ∧̃ ((x ∷ γ) ⊨ φ)) ⇒̃ (x ∈ˢ b))

Total : ∀ {n} → PureFormula (2 + n) → Vec S n → S → Ω♯ (ℓ-suc ℓ)
Total φ γ a = ∀̃[ x ∶ S ] (x ∈ˢ a) ⇒̃ (∃̄[ y ∶ S ] ((y ∷ x ∷ γ) ⊨ φ))

Collects : ∀ {n} → PureFormula (2 + n) → Vec S n → S → S → Ω♯ (ℓ-suc ℓ)
Collects φ γ a b = ∀̃[ x ∶ S ] (x ∈ˢ a) ⇒̃ (∃̄[ y ∶ S ] (y ∈ˢ b) ∧̃ ((y ∷ x ∷ γ) ⊨ φ))

Functional : ∀ {n} → PureFormula (2 + n) → Vec S n → Ω♯ (ℓ-suc ℓ)
Functional φ γ = ∀̃[ x ∶ S ] ∀̃[ y ∶ S ] ∀̃[ z ∶ S ]
  (((y ∷ x ∷ γ) ⊨ φ) ∧̃ ((z ∷ x ∷ γ) ⊨ φ)) ⇒̃ (y ≈ˢ z)

Image : ∀ {n} → PureFormula (2 + n) → Vec S n → S → S → Ω♯ (ℓ-suc ℓ)
Image φ γ a y = ∃̄[ x ∶ S ] (x ∈ˢ a) ∧̃ ((y ∷ x ∷ γ) ⊨ φ)

Replacement : ∀ {n} → PureFormula (2 + n) → Vec S n → Ω♯ (ℓ-suc ℓ)
Replacement φ γ = Functional φ γ ⇒̃ (∀̃[ a ∶ S ] ∃̄[ b ∶ S ] ∀̃[ y ∶ S ]
  ((y ∈ˢ b) ⇒̃ Image φ γ a y) ∧̃ (Image φ γ a y ⇒̃ (y ∈ˢ b)))

separation-reading : ∀ {n} (φ : PureFormula (suc n)) (γ : Vec S n)
  → (γ ⊨ separationCore φ) ≡ Separation φ γ
separation-reading φ γ = cong (λ P → ∀̃[ a ∶ S ] ∃̄[ b ∶ S ] ∀̃[ x ∶ S ]
    ((x ∈ˢ b) ⇒̃ ((x ∈ˢ a) ∧̃ P a b x)) ∧̃ (((x ∈ˢ a) ∧̃ P a b x) ⇒̃ (x ∈ˢ b)))
  (funExt (λ a → funExt (λ b → funExt (λ x →
    Renaming.⊨-rename unaryUnderTwo φ (x ∷ b ∷ a ∷ γ) (x ∷ γ)
      (λ { zero → refl ; (suc i) → refl })))))

collection-reading : ∀ {n} (φ : PureFormula (2 + n)) (γ : Vec S n)
  → (γ ⊨ collectionCore φ) ≡
    (∀̃[ a ∶ S ] Total φ γ a ⇒̃ (∃̄[ b ∶ S ] Collects φ γ a b))
collection-reading φ γ = cong (λ P → ∀̃[ a ∶ S ] P a)
  (funExt (λ a → cong₂ _⇒̃_
    (cong (λ P → ∀̃[ x ∶ S ] (x ∈ˢ a) ⇒̃ (∃̄[ y ∶ S ] P x y))
      (funExt (λ x → funExt (λ y → Renaming.⊨-rename binaryUnderOne φ
        (y ∷ x ∷ a ∷ γ) (y ∷ x ∷ γ)
        (λ { zero → refl ; (suc zero) → refl ; (suc (suc i)) → refl })))))
    (cong (λ P → ∃̄[ b ∶ S ] ∀̃[ x ∶ S ] (x ∈ˢ a) ⇒̃ (∃̄[ y ∶ S ] (y ∈ˢ b) ∧̃ P b x y))
      (funExt (λ b → funExt (λ x → funExt (λ y → Renaming.⊨-rename binaryUnderTwo φ
        (y ∷ x ∷ b ∷ a ∷ γ) (y ∷ x ∷ γ)
        (λ { zero → refl ; (suc zero) → refl ; (suc (suc i)) → refl }))))))))

replacement-reading : ∀ {n} (φ : PureFormula (2 + n)) (γ : Vec S n)
  → (γ ⊨ replacementCore φ) ≡ Replacement φ γ
replacement-reading φ γ = cong₂ _⇒̃_
  (cong (λ P → ∀̃[ x ∶ S ] ∀̃[ y ∶ S ] ∀̃[ z ∶ S ] P x y z ⇒̃ (y ≈ˢ z))
    (funExt (λ x → funExt (λ y → funExt (λ z → cong₂ _∧̃_
      (Renaming.⊨-rename firstOutput φ (z ∷ y ∷ x ∷ γ) (y ∷ x ∷ γ)
        (λ { zero → refl ; (suc zero) → refl ; (suc (suc i)) → refl }))
      (Renaming.⊨-rename secondOutput φ (z ∷ y ∷ x ∷ γ) (z ∷ x ∷ γ)
        (λ { zero → refl ; (suc zero) → refl ; (suc (suc i)) → refl })))))))
  (cong (λ P → ∀̃[ a ∶ S ] ∃̄[ b ∶ S ] ∀̃[ y ∶ S ]
      ((y ∈ˢ b) ⇒̃ P a b y) ∧̃ (P a b y ⇒̃ (y ∈ˢ b)))
    (funExt (λ a → funExt (λ b → funExt (λ y →
      cong (λ P → ∃̄[ x ∶ S ] (x ∈ˢ a) ∧̃ P x)
        (funExt (λ x → Renaming.⊨-rename imageBody φ
          (x ∷ y ∷ b ∷ a ∷ γ) (y ∷ x ∷ γ)
          (λ { zero → refl ; (suc zero) → refl ; (suc (suc i)) → refl }))))))))

private
  swap : Fin 2 → Fin 2
  swap zero = suc zero
  swap (suc zero) = zero

imageFormula : ∀ {n} → PureFormula (2 + n) → Vec S n → S → Formula S 1
imageFormula φ γ a = ∃̇ ((var zero ∈̇ con a) ∧̇ renameFo swap (binaryFormula φ γ))

imageFormula-reading : ∀ {n} (φ : PureFormula (2 + n)) (γ : Vec S n) (a y : S)
  → Literal._⊨_ (y ∷ []) (imageFormula φ γ a) ≡ Image φ γ a y
imageFormula-reading φ γ a y = cong (λ P → ∃̄[ x ∶ S ] (x ∈ˢ a) ∧̃ P x)
  (funExt (λ x → LiteralRenaming.⊨-rename swap (binaryFormula φ γ)
    (x ∷ y ∷ []) (y ∷ x ∷ []) (λ { zero → refl ; (suc zero) → refl })
    ∙ binaryFormula-reading φ γ y x))

module FromOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (empty : isContr (SetOf (λ _ → ⊥̃)))
  (pairing : (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) ∨̄ (x ≈ˢ b))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ Literal._⊨_ (x ∷ []) φ)))
  (collect : HasCollection) (infinity : HasInfinity) (foundation : HasFoundation) where

  replacement : ∀ {n} (φ : PureFormula (2 + n)) (γ : Vec S n) → ⟨ Replacement φ γ ⟩♯
  replacement φ γ functional a = map¬¬ construct
    (collect domain (binaryFormula φ γ) total)
    where
    domain-supplier = separate a (∃̇ binaryFormula φ γ)
    domain = ℩ domain-supplier

    total : (x : S) → ⟨ x ∈ˢ domain ⟩♯
      → ⟨ ∃̄[ y ∶ S ] Literal._⊨_ (y ∷ x ∷ []) (binaryFormula φ γ) ⟩♯
    total x hx = snd (subst ⟨_⟩♯ (℩-spec domain-supplier x) hx)

    construct : Σ[ c ∶ S ] ((x : S) → ⟨ x ∈ˢ domain ⟩♯
        → ⟨ ∃̄[ z ∶ S ] (z ∈ˢ c) ∧̃ Literal._⊨_ (z ∷ x ∷ []) (binaryFormula φ γ) ⟩♯)
      → Σ[ b ∶ S ] ((y : S) → ⟨ ((y ∈ˢ b) ⇒̃ Image φ γ a y)
        ∧̃ (Image φ γ a y ⇒̃ (y ∈ˢ b)) ⟩♯)
    construct (c , covered) = b , λ y → forward y , backward y
      where
      supplier = separate c (imageFormula φ γ a)
      b = ℩ supplier

      forward : (y : S) → ⟨ y ∈ˢ b ⟩♯ → ⟨ Image φ γ a y ⟩♯
      forward y hy = subst ⟨_⟩♯ (imageFormula-reading φ γ a y)
        (snd (subst ⟨_⟩♯ (℩-spec supplier y) hy))

      bounded : (y : S) → ⟨ Image φ γ a y ⟩♯ → ⟨ y ∈ˢ c ⟩♯
      bounded y = rec¬¬ (y ∈ˢ c) (λ { (x , hx , body) →
        rec¬¬ (y ∈ˢ c) (λ { (z , hz , value) →
          subst (λ v → ⟨ v ∈ˢ c ⟩♯)
            (sym (reflect y z (functional x y z
              (body , subst ⟨_⟩♯ (binaryFormula-reading φ γ z x) value)))) hz })
          (covered x (subst ⟨_⟩♯ (sym (℩-spec domain-supplier x))
            (hx , ∣ y , subst ⟨_⟩♯ (sym (binaryFormula-reading φ γ y x)) body ∣¬¬))) })

      backward : (y : S) → ⟨ Image φ γ a y ⟩♯ → ⟨ y ∈ˢ b ⟩♯
      backward y image = subst ⟨_⟩♯ (sym (℩-spec supplier y))
        (bounded y image , subst ⟨_⟩♯ (sym (imageFormula-reading φ γ a y)) image)

  modelsZF : ModelsZF
  modelsZF Syntax.extensionality a b same = realize a b
    (extensional (λ x → Ω♯≡ (fst (same x)) (snd (same x))))
  modelsZF Syntax.empty = ∣ ℩ empty , (λ x hx → subst ⟨_⟩♯ (℩-spec empty x) hx) ∣¬¬
  modelsZF Syntax.pairing a b = ∣ ℩ supplier , (λ x →
    subst ⟨_⟩♯ (℩-spec supplier x) , subst ⟨_⟩♯ (sym (℩-spec supplier x))) ∣¬¬
    where supplier = pairing a b
  modelsZF Syntax.union a = ∣ ℩ (unite a) , (λ x →
    subst ⟨_⟩♯ (℩-spec (unite a) x) , subst ⟨_⟩♯ (sym (℩-spec (unite a) x))) ∣¬¬
  modelsZF Syntax.power a = ∣ ℩ (power a) , (λ x →
    subst ⟨_⟩♯ (℩-spec (power a) x) , subst ⟨_⟩♯ (sym (℩-spec (power a) x))) ∣¬¬
  modelsZF Syntax.infinity = infinity
  modelsZF Syntax.foundation = foundation
  modelsZF (Syntax.separation n φ) = close-in (separationCore φ)
    (λ γ → subst ⟨_⟩♯ (sym (separation-reading φ γ)) (actual γ))
    where
    actual : (γ : Vec S n) → ⟨ Separation φ γ ⟩♯
    actual γ a = ∣ ℩ supplier , (λ x →
      (λ hx → let body = subst ⟨_⟩♯ (℩-spec supplier x) hx
              in fst body , subst ⟨_⟩♯ (unaryFormula-reading φ γ x) (snd body)) ,
      (λ { (hx , body) → subst ⟨_⟩♯ (sym (℩-spec supplier x))
        (hx , subst ⟨_⟩♯ (sym (unaryFormula-reading φ γ x)) body) })) ∣¬¬
      where supplier = separate a (unaryFormula φ γ)
  modelsZF (Syntax.collection n φ) = close-in (collectionCore φ)
    (λ γ → subst ⟨_⟩♯ (sym (collection-reading φ γ)) (actual γ))
    where
    actual : (γ : Vec S n) → ⟨ ∀̃[ a ∶ S ] Total φ γ a ⇒̃ (∃̄[ b ∶ S ] Collects φ γ a b) ⟩♯
    actual γ a total = map¬¬ (λ { (b , covered) → b , λ x hx → map¬¬
      (λ { (y , hy , body) → y , hy , subst ⟨_⟩♯ (binaryFormula-reading φ γ y x) body }) (covered x hx) })
      (collect a (binaryFormula φ γ) (λ x hx → map¬¬
        (λ { (y , body) → y , subst ⟨_⟩♯ (sym (binaryFormula-reading φ γ y x)) body }) (total x hx)))
  modelsZF (Syntax.replacement n φ) = close-in (replacementCore φ)
    (λ γ → subst ⟨_⟩♯ (sym (replacement-reading φ γ)) (replacement φ γ))

  modelsZFC : HasChoice → ModelsZFC
  modelsZFC choice (Syntax.zf axiom) = modelsZF axiom
  modelsZFC choice Syntax.choice = choice

  ordinaryZFC : S → HasChoice → OrdinaryZFC
  ordinaryZFC point choice = record
    { point = point
    ; equality-reflects = reflect
    ; equality-realizes = realize
    ; axioms = modelsZFC choice
    }
