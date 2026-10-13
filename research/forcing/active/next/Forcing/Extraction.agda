{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Extraction {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( isNull; isSheaf; stable→null; ⟨_⟩♯; Ω♯≡ )
open import Base.InternalClassical using ( Stable≡; Unique; sheaf→extraction )
open import FOL.ZFStructure using ( stableTruth; Extracts )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; Extensionality; setOf-unique )
open import Forcing.Stable using ( stable; map¬¬; ¬¬♯; _∧̃_; _⇒̃_; ∀̃[∶]-syntax )
open ZFStructure 𝒮 using ( S; isSetS; _≈ˢ_; _∈ˢ_ )
private module Literal = At S id using ( _⊨_ )

stable≡ : ((x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y) → ((x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯) → Stable≡ S
stable≡ reflect realize x y nn = reflect x y (stable (x ≈ˢ y) λ k → nn λ e → k (realize x y e))

rec≡ : ((x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y) → ((x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
     → ∀ {ℓx} {X : Type ℓx} {x y : S} → (X → x ≡ y) → ⟨ ¬¬♯ X ⟩♯ → x ≡ y
rec≡ reflect realize {x = x} {y} f nn = stable≡ reflect realize x y λ ne → nn (rec₁ isProp⊥ λ v → ne (f v))

null≡ : ((x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y) → ((x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
      → (x y : S) → isNull (ℓ-suc ℓ) ((x ≡ y) , isSetS x y)
null≡ reflect realize x y = stable→null (ℓ-suc ℓ) ((x ≡ y) , isSetS x y) (stable≡ reflect realize x y)

Describes : (S → Ω♯ (ℓ-suc ℓ)) → S → Ω♯ (ℓ-suc ℓ)
Describes Q b = ∀̃[ x ∶ S ] ((x ∈ˢ b) ⇒̃ Q x) ∧̃ (Q x ⇒̃ (x ∈ˢ b))

Describing : Type (ℓ-suc ℓ)
Describing = (φ : Formula S 1) → Unique (λ x → Literal._⊨_ (x ∷ []) φ)
  → ⟨ ¬¬♯ (Σ[ x ∶ S ] ⟨ Literal._⊨_ (x ∷ []) φ ⟩♯) ⟩♯ → Σ[ x ∶ S ] ⟨ Literal._⊨_ (x ∷ []) φ ⟩♯

record DefinableDescription : Type (ℓ-suc ℓ) where
  constructor describing
  field describe : Describing

open DefinableDescription public

private
  ρ₀ : Fin 1 → Fin 2
  ρ₀ zero = zero

describesFormula : Formula S 1 → Formula S 1
describesFormula φ = ∀̇ (((var zero ∈̇ var (suc zero)) ⇒̇ renameFo ρ₀ φ)
                       ∧̇ (renameFo ρ₀ φ ⇒̇ (var zero ∈̇ var (suc zero))))

describes-reading : (φ : Formula S 1) (b : S)
                  → Literal._⊨_ (b ∷ []) (describesFormula φ) ≡ Describes (λ x → Literal._⊨_ (x ∷ []) φ) b
describes-reading φ b = Ω♯≡
  (λ h x → (λ m → subst ⟨_⟩♯ (ren x) (h x .fst m)) , (λ p → h x .snd (subst ⟨_⟩♯ (sym (ren x)) p)))
  (λ h x → (λ m → subst ⟨_⟩♯ (sym (ren x)) (h x .fst m)) , (λ p → h x .snd (subst ⟨_⟩♯ (ren x) p)))
  where
  ren : (x : S) → Literal._⊨_ (x ∷ b ∷ []) (renameFo ρ₀ φ) ≡ Literal._⊨_ (x ∷ []) φ
  ren x = Sat.⊨-rename 𝒮 (stableTruth _) id ρ₀ φ (x ∷ b ∷ []) (x ∷ []) λ { zero → refl }

opaque
  extracts : isSheaf (ℓ-suc ℓ) S → Extracts (stableTruth S)
  extracts describes = sheaf→extraction S describes

  fromSheaf : isSheaf (ℓ-suc ℓ) S → DefinableDescription
  fromSheaf describes .describe φ = sheaf→extraction S describes (λ x → Literal._⊨_ (x ∷ []) φ)

  uniquely : DefinableDescription → Extensionality → (Q : S → Ω♯ (ℓ-suc ℓ)) (φ : Formula S 1)
           → ((x : S) → Literal._⊨_ (x ∷ []) φ ≡ Q x) → ⟨ ¬¬♯ (SetOf Q) ⟩♯ → isContr (SetOf Q)
  uniquely describes ext Q φ reading nn = setOf-unique ext Q (w .fst , λ x → Ω♯≡ (d x .fst) (d x .snd))
    where
    read : (b : S) → Literal._⊨_ (b ∷ []) (describesFormula φ) ≡ Describes Q b
    read b = describes-reading φ b ∙ cong (λ P → Describes P b) (funExt reading)
    unique : Unique (λ b → Literal._⊨_ (b ∷ []) (describesFormula φ))
    unique b b′ h h′ = ext λ x → Ω♯≡
      (λ m → subst ⟨_⟩♯ (read b′) h′ x .snd (subst ⟨_⟩♯ (read b) h x .fst m))
      (λ m → subst ⟨_⟩♯ (read b) h x .snd (subst ⟨_⟩♯ (read b′) h′ x .fst m))
    shift : SetOf Q → Σ[ b ∶ S ] ⟨ Literal._⊨_ (b ∷ []) (describesFormula φ) ⟩♯
    shift (b , sp) = b , subst ⟨_⟩♯ (sym (read b)) (λ x → subst ⟨_⟩♯ (sp x) , subst ⟨_⟩♯ (sym (sp x)))
    w : Σ[ b ∶ S ] ⟨ Literal._⊨_ (b ∷ []) (describesFormula φ) ⟩♯
    w = describe describes (describesFormula φ) unique (map¬¬ shift nn)
    d : ⟨ Describes Q (w .fst) ⟩♯
    d = subst ⟨_⟩♯ (read (w .fst)) (w .snd)
