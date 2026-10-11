{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude hiding ( map )
open import Base.DoubleNegationSheaf using ( Ω♯⁺; ⟨_⟩♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Compatibility.CompletionCertificate
  {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ))
  (ext : {a b : ZFStructure.S 𝒮}
    → ((x : ZFStructure.S 𝒮) → ZFStructure._∈ˢ_ 𝒮 x a ≡ ZFStructure._∈ˢ_ 𝒮 x b) → a ≡ b)
  (reflect : (x y : ZFStructure.S 𝒮) → ⟨ ZFStructure._≈ˢ_ 𝒮 x y ⟩♯ → x ≡ y)
  (realize : (x y : ZFStructure.S 𝒮) → x ≡ y → ⟨ ZFStructure._≈ˢ_ 𝒮 x y ⟩♯) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( null⇒; null⊥; Ω♯⁺≡; ∣_∣♯; map♯; recΩ; module Connectives )
open import Base.Resizing using ( NullResizing )
open import Base.ResizedLEM using ( module Classical )
open Classical using ( byCases )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _≐_; _∧̇_; ¬̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_; SetOf; ℩; ℩-spec )
open import Forcing.ClassicalSheaf using ( byCases♯ )
open import Cubical.Foundations.HLevels using ( isSetΣSndProp )
open import Cubical.Foundations.Equiv using ( _≃_; propBiimpl→Equiv )
open import Cubical.Data.Sigma using ( Σ≡Prop )
import Compatibility.ForcingNotion as FN

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ} using ( _∧̃_; _⇒̃_; ¬̃_; ⊥̃ )
open FN {ℓ} using ( Ω; ⋀; ⋁ )
open At S id using ( _⊨_ )

iff : Ω → Ω → Ω
iff P Q = (P ⇒̃ Q) ∧̃ (Q ⇒̃ P)

Separation : Type (ℓ-suc (ℓ-suc ℓ))
Separation = (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))

ext-path : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b
ext-path = ext

separateOf : Separation → S → Formula S 1 → S
separateOf sep a φ = ℩ (sep a φ)

separateOf-spec : (sep : Separation) (a : S) (φ : Formula S 1) (x : S)
  → (x ∈ˢ separateOf sep a φ) ≡ ((x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))
separateOf-spec sep a φ x = ℩-spec (sep a φ) x



Pt : S → Type (ℓ-suc ℓ)
Pt a = Σ[ x ∶ S ] ⟨ x ∈ˢ a ⟩♯

isSetPt : (a : S) → isSet (Pt a)
isSetPt a = isSetΣSndProp isSetS (λ x → snd (fst (x ∈ˢ a)))


Pt≡ : {a : S} {u v : Pt a} → fst u ≡ fst v → u ≡ v
Pt≡ {a} = Σ≡Prop (λ x → snd (fst (x ∈ˢ a)))



infix 20 _≤ᴮ_
_≤ᴮ_ : {a : S} → Pt a → Pt a → Ω
u ≤ᴮ v = fst u ⊆ˢ fst v

≤ᴮ-refl : {a : S} (u : Pt a) → ⟨ u ≤ᴮ u ⟩♯
≤ᴮ-refl u x h = h


⊆ˢ-trans : {x y z : S} → ⟨ x ⊆ˢ y ⟩♯ → ⟨ y ⊆ˢ z ⟩♯ → ⟨ x ⊆ˢ z ⟩♯
⊆ˢ-trans h k w m = k w (h w m)


≤ᴮ-antisym : {a : S} {u v : Pt a} → ⟨ u ≤ᴮ v ⟩♯ → ⟨ v ≤ᴮ u ⟩♯ → u ≡ v
≤ᴮ-antisym h k = Pt≡ (ext-path (λ x → Ω♯⁺≡ (h x) (k x)))



record BoundedLattice (B : S) : Type (ℓ-suc ℓ) where
  field
    ⊤ᴮ ⊥ᴮ      : Pt B
    _⊓ᴮ_ _⊔ᴮ_  : Pt B → Pt B → Pt B
    ⊓-lb₁      : (u v : Pt B) → ⟨ (u ⊓ᴮ v) ≤ᴮ u ⟩♯
    ⊓-lb₂      : (u v : Pt B) → ⟨ (u ⊓ᴮ v) ≤ᴮ v ⟩♯
    ⊓-glb      : (u v w : Pt B) → ⟨ w ≤ᴮ u ⟩♯ → ⟨ w ≤ᴮ v ⟩♯ → ⟨ w ≤ᴮ (u ⊓ᴮ v) ⟩♯
    ⊔-ub₁      : (u v : Pt B) → ⟨ u ≤ᴮ (u ⊔ᴮ v) ⟩♯
    ⊔-ub₂      : (u v : Pt B) → ⟨ v ≤ᴮ (u ⊔ᴮ v) ⟩♯
    ⊔-lub      : (u v w : Pt B) → ⟨ u ≤ᴮ w ⟩♯ → ⟨ v ≤ᴮ w ⟩♯ → ⟨ (u ⊔ᴮ v) ≤ᴮ w ⟩♯
    ⊥-least    : (u : Pt B) → ⟨ ⊥ᴮ ≤ᴮ u ⟩♯
    ⊤-greatest : (u : Pt B) → ⟨ u ≤ᴮ ⊤ᴮ ⟩♯

  infixr 12 _⊓ᴮ_ _⊔ᴮ_


record IsBoolean (B : S) (L : BoundedLattice B) : Type (ℓ-suc ℓ) where
  open BoundedLattice L
  field
    ¬ᴮ_      : Pt B → Pt B
    ¬-⊓      : (u : Pt B) → (u ⊓ᴮ (¬ᴮ u)) ≡ ⊥ᴮ
    ¬-⊔      : (u : Pt B) → (u ⊔ᴮ (¬ᴮ u)) ≡ ⊤ᴮ
    ⊓-⊔-dist : (u v w : Pt B) → (u ⊓ᴮ (v ⊔ᴮ w)) ≡ ((u ⊓ᴮ v) ⊔ᴮ (u ⊓ᴮ w))

  infix 13 ¬ᴮ_


record CompleteForCoded (B : S) : Type (ℓ-suc ℓ) where
  field
    supᴮ    : (X : S) → ⟨ X ⊆ˢ B ⟩♯ → Pt B
    sup-ub  : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (u : Pt B)
            → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ u ≤ᴮ supᴮ X h ⟩♯
    sup-lub : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (v : Pt B)
            → ((u : Pt B) → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ u ≤ᴮ v ⟩♯)
            → ⟨ supᴮ X h ≤ᴮ v ⟩♯
    infᴮ    : (X : S) → ⟨ X ⊆ˢ B ⟩♯ → Pt B
    inf-lb  : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (u : Pt B)
            → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ infᴮ X h ≤ᴮ u ⟩♯
    inf-glb : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (v : Pt B)
            → ((u : Pt B) → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ v ≤ᴮ u ⟩♯)
            → ⟨ v ≤ᴮ infᴮ X h ⟩♯


Nontrivial : (B : S) → BoundedLattice B → Type (ℓ-suc ℓ)
Nontrivial B L = (BoundedLattice.⊥ᴮ L ≡ BoundedLattice.⊤ᴮ L) → ⟨ ⊥̃ ⟩♯


module LatticeTheory (B : S) (L : BoundedLattice B) where
  open BoundedLattice L public

  ⊓-idem : (u : Pt B) → (u ⊓ᴮ u) ≡ u
  ⊓-idem u = ≤ᴮ-antisym (⊓-lb₁ u u) (⊓-glb u u u (≤ᴮ-refl u) (≤ᴮ-refl u))

  ⊓-comm : (u v : Pt B) → (u ⊓ᴮ v) ≡ (v ⊓ᴮ u)
  ⊓-comm u v =
    ≤ᴮ-antisym (⊓-glb v u (u ⊓ᴮ v) (⊓-lb₂ u v) (⊓-lb₁ u v))
               (⊓-glb u v (v ⊓ᴮ u) (⊓-lb₂ v u) (⊓-lb₁ v u))

  ⊓-⊤ : (u : Pt B) → (u ⊓ᴮ ⊤ᴮ) ≡ u
  ⊓-⊤ u = ≤ᴮ-antisym (⊓-lb₁ u ⊤ᴮ)
                     (⊓-glb u ⊤ᴮ u (≤ᴮ-refl u) (⊤-greatest u))

  ⊓-⊥ : (u : Pt B) → (u ⊓ᴮ ⊥ᴮ) ≡ ⊥ᴮ
  ⊓-⊥ u = ≤ᴮ-antisym (⊓-lb₂ u ⊥ᴮ) (⊥-least (u ⊓ᴮ ⊥ᴮ))

  ⊔-⊥ : (u : Pt B) → (u ⊔ᴮ ⊥ᴮ) ≡ u
  ⊔-⊥ u = ≤ᴮ-antisym (⊔-lub u ⊥ᴮ u (≤ᴮ-refl u) (⊥-least u)) (⊔-ub₁ u ⊥ᴮ)

  ⊔-⊥ˡ : (u : Pt B) → (⊥ᴮ ⊔ᴮ u) ≡ u
  ⊔-⊥ˡ u = ≤ᴮ-antisym (⊔-lub ⊥ᴮ u u (⊥-least u) (≤ᴮ-refl u)) (⊔-ub₂ ⊥ᴮ u)


  ≤→⊓ : (u v : Pt B) → ⟨ u ≤ᴮ v ⟩♯ → (u ⊓ᴮ v) ≡ u
  ≤→⊓ u v h = ≤ᴮ-antisym (⊓-lb₁ u v) (⊓-glb u v u (≤ᴮ-refl u) h)

  ⊓→≤ : (u v : Pt B) → (u ⊓ᴮ v) ≡ u → ⟨ u ≤ᴮ v ⟩♯
  ⊓→≤ u v p = subst (λ z → ⟨ z ≤ᴮ v ⟩♯) p (⊓-lb₂ u v)

  ≤⊥→≡⊥ : (u : Pt B) → ⟨ u ≤ᴮ ⊥ᴮ ⟩♯ → u ≡ ⊥ᴮ
  ≤⊥→≡⊥ u h = ≤ᴮ-antisym h (⊥-least u)


  positiveᴮ : Pt B → Ω
  positiveᴮ u = (Zero ⇒ ⊥ {ℓ-suc ℓ}) , null⇒ ℓ Zero ⊥ (null⊥ ℓ)
    where
    Zero : hProp (ℓ-suc ℓ)
    Zero = (u ≡ ⊥ᴮ) , isSetPt B u ⊥ᴮ

  positive-mono : (u v : Pt B) → ⟨ u ≤ᴮ v ⟩♯ → ⟨ positiveᴮ u ⟩♯ → ⟨ positiveᴮ v ⟩♯
  positive-mono u v h pu e =
    pu (≤⊥→≡⊥ u (subst (λ z → ⟨ u ≤ᴮ z ⟩♯) e h))


  ⊓-unique : (L' : BoundedLattice B) (u v : Pt B)
           → (u ⊓ᴮ v) ≡ (BoundedLattice._⊓ᴮ_ L' u v)
  ⊓-unique L' u v = ≤ᴮ-antisym
    (M.⊓-glb u v (u ⊓ᴮ v) (⊓-lb₁ u v) (⊓-lb₂ u v))
    (⊓-glb u v (M._⊓ᴮ_ u v) (M.⊓-lb₁ u v) (M.⊓-lb₂ u v))
    where module M = BoundedLattice L'

module BooleanTheory (B : S) (L : BoundedLattice B) (b : IsBoolean B L) where
  open LatticeTheory B L public
  open IsBoolean b public


  ≤-as-⊥ : (u v : Pt B) → ⟨ u ≤ᴮ v ⟩♯ → (u ⊓ᴮ (¬ᴮ v)) ≡ ⊥ᴮ
  ≤-as-⊥ u v h = ≤⊥→≡⊥ (u ⊓ᴮ (¬ᴮ v))
    (subst (λ z → ⟨ (u ⊓ᴮ (¬ᴮ v)) ≤ᴮ z ⟩♯) (¬-⊓ v)
      (⊓-glb v (¬ᴮ v) (u ⊓ᴮ (¬ᴮ v))
        (⊆ˢ-trans (⊓-lb₁ u (¬ᴮ v)) h) (⊓-lb₂ u (¬ᴮ v))))

  ⊥-as-≤ : (u v : Pt B) → (u ⊓ᴮ (¬ᴮ v)) ≡ ⊥ᴮ → ⟨ u ≤ᴮ v ⟩♯
  ⊥-as-≤ u v e = ⊓→≤ u v (sym decomp)
    where
      decomp : u ≡ (u ⊓ᴮ v)
      decomp =
          sym (⊓-⊤ u)
        ∙ cong (u ⊓ᴮ_) (sym (¬-⊔ v))
        ∙ ⊓-⊔-dist u v (¬ᴮ v)
        ∙ cong ((u ⊓ᴮ v) ⊔ᴮ_) e
        ∙ ⊔-⊥ (u ⊓ᴮ v)


  ⊓⊥→≤¬ : (u v : Pt B) → (u ⊓ᴮ v) ≡ ⊥ᴮ → ⟨ u ≤ᴮ (¬ᴮ v) ⟩♯
  ⊓⊥→≤¬ u v e = subst (λ z → ⟨ z ≤ᴮ (¬ᴮ v) ⟩♯) (sym decomp) (⊓-lb₂ u (¬ᴮ v))
    where
      decomp : u ≡ (u ⊓ᴮ (¬ᴮ v))
      decomp =
          sym (⊓-⊤ u)
        ∙ cong (u ⊓ᴮ_) (sym (¬-⊔ v))
        ∙ ⊓-⊔-dist u v (¬ᴮ v)
        ∙ cong (_⊔ᴮ (u ⊓ᴮ (¬ᴮ v))) e
        ∙ ⊔-⊥ˡ (u ⊓ᴮ (¬ᴮ v))

  ≤¬→⊓⊥ : (u v : Pt B) → ⟨ u ≤ᴮ (¬ᴮ v) ⟩♯ → (u ⊓ᴮ v) ≡ ⊥ᴮ
  ≤¬→⊓⊥ u v h = ≤⊥→≡⊥ (u ⊓ᴮ v)
    (subst (λ z → ⟨ (u ⊓ᴮ v) ≤ᴮ z ⟩♯) (⊓-comm (¬ᴮ v) v ∙ ¬-⊓ v)
      (⊓-glb (¬ᴮ v) v (u ⊓ᴮ v)
        (⊆ˢ-trans (⊓-lb₁ u v) h) (⊓-lb₂ u v)))


  disjoint-of-≤ : (u v w : Pt B) → ⟨ u ≤ᴮ w ⟩♯ → ⟨ v ≤ᴮ (¬ᴮ w) ⟩♯ → (u ⊓ᴮ v) ≡ ⊥ᴮ
  disjoint-of-≤ u v w hu hv = ≤⊥→≡⊥ (u ⊓ᴮ v)
    (subst (λ z → ⟨ (u ⊓ᴮ v) ≤ᴮ z ⟩♯) (¬-⊓ w)
      (⊓-glb w (¬ᴮ w) (u ⊓ᴮ v)
        (⊆ˢ-trans (⊓-lb₁ u v) hu) (⊆ˢ-trans (⊓-lb₂ u v) hv)))


  complement-unique : (u x y : Pt B)
    → (u ⊓ᴮ x) ≡ ⊥ᴮ → (u ⊔ᴮ x) ≡ ⊤ᴮ → (u ⊓ᴮ y) ≡ ⊥ᴮ → (u ⊔ᴮ y) ≡ ⊤ᴮ → x ≡ y
  complement-unique u x y ux uX uy uY = xy ∙ ⊓-comm x y ∙ sym yx
    where
      xy : x ≡ (x ⊓ᴮ y)
      xy = sym (⊓-⊤ x) ∙ cong (x ⊓ᴮ_) (sym uY) ∙ ⊓-⊔-dist x u y
         ∙ cong (_⊔ᴮ (x ⊓ᴮ y)) (⊓-comm x u ∙ ux) ∙ ⊔-⊥ˡ (x ⊓ᴮ y)
      yx : y ≡ (y ⊓ᴮ x)
      yx = sym (⊓-⊤ y) ∙ cong (y ⊓ᴮ_) (sym uX) ∙ ⊓-⊔-dist y u x
         ∙ cong (_⊔ᴮ (y ⊓ᴮ x)) (⊓-comm y u ∙ uy) ∙ ⊔-⊥ˡ (y ⊓ᴮ x)



record Presentation : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    carrier   : S
    _≼_       : Pt carrier → Pt carrier → Ω
    ≼-refl    : (p : Pt carrier) → ⟨ p ≼ p ⟩♯
    ≼-trans   : {p q r : Pt carrier} → ⟨ p ≼ q ⟩♯ → ⟨ q ≼ r ⟩♯ → ⟨ p ≼ r ⟩♯
    inhabited : ⟨ ⋁ S (λ x → x ∈ˢ carrier) ⟩♯

  infix 20 _≼_


notion : Presentation → FN.ForcingNotion {ℓ}
notion 𝔓 = record
  { Cond     = Pt carrier
  ; isSetC   = isSetPt carrier
  ; _≼_      = _≼_
  ; ≼-refl   = ≼-refl
  ; ≼-trans  = ≼-trans
  ; nonempty = map♯ (λ { (x , hx) → x , hx }) inhabited }
  where open Presentation 𝔓


module Over (𝔓 : Presentation) where

  open Presentation 𝔓 public
  open FN.Structure (notion 𝔓) public
    using ( compatible; compatibleData; incompatible; witness
          ; separativelyEqual; separative; antisymmetric; Top
          ; compatible-refl; compatible-sym; ≼-compatible; compatible-mono )


  record Embedding (B : S) (L : BoundedLattice B) (C : CompleteForCoded B)
    : Type (ℓ-suc (ℓ-suc ℓ)) where
    open LatticeTheory B L
    open CompleteForCoded C
    field
      i         : Pt carrier → Pt B
      i-mono    : {p q : Pt carrier} → ⟨ q ≼ p ⟩♯ → ⟨ i q ≤ᴮ i p ⟩♯
      i-pos     : (p : Pt carrier) → ⟨ positiveᴮ (i p) ⟩♯
      i-compat→ : (p q : Pt carrier)
                → ⟨ compatible p q ⟩♯ → ⟨ positiveᴮ ((i p) ⊓ᴮ (i q)) ⟩♯
      i-compat← : (p q : Pt carrier)
                → ⟨ positiveᴮ ((i p) ⊓ᴮ (i q)) ⟩♯ → ⟨ compatible p q ⟩♯
      below      : Pt B → S
      below-sub  : (b : Pt B) → ⟨ below b ⊆ˢ carrier ⟩♯
      below-spec : (b : Pt B) (p : Pt carrier) → (fst p ∈ˢ below b) ≡ (i p ≤ᴮ b)
      iImage      : S → S
      iImage-sub  : (d : S) → ⟨ d ⊆ˢ carrier ⟩♯ → ⟨ iImage d ⊆ˢ B ⟩♯
      iImage-spec : (d : S) (u : Pt B)
                  → (fst u ∈ˢ iImage d)
                  ≡ ⋁ (Pt carrier) (λ p → (fst p ∈ˢ d) ∧̃ (fst u ≈ˢ fst (i p)))
      recover : (b : Pt B)
              → supᴮ (iImage (below b)) (iImage-sub (below b) (below-sub b)) ≡ b


  record CertifiedCompletion : Type (ℓ-suc (ℓ-suc ℓ)) where
    field
      B          : S
      lattice    : BoundedLattice B
      boolean    : IsBoolean B lattice
      complete   : CompleteForCoded B
      nontrivial : Nontrivial B lattice
      embedding  : Embedding B lattice complete


  regularOpenᴾ : S → Ω
  regularOpenᴾ U = ⋀ (Pt carrier) (λ q → iff (fst q ∈ˢ U)
    (⋀ (Pt carrier) (λ r → (r ≼ q) ⇒̃
      (⋁ (Pt carrier) (λ s → (s ≼ r) ∧̃ (fst s ∈ˢ U))))))


  record Completion : Type (ℓ-suc (ℓ-suc ℓ)) where
    field
      certified : CertifiedCompletion
      B-spec    : (U : S) → (U ∈ˢ CertifiedCompletion.B certified)
                ≡ ((U ⊆ˢ carrier) ∧̃ regularOpenᴾ U)


  module Theory (c : CertifiedCompletion) where
    open CertifiedCompletion c public
    open BooleanTheory B lattice boolean public
    open CompleteForCoded complete public
    open Embedding embedding public


    ⊤-positive : ⟨ positiveᴮ ⊤ᴮ ⟩♯
    ⊤-positive e = nontrivial (sym e)


    empty-below : (b : Pt B)
                → (⟨ ⋁ (Pt carrier) (λ p → i p ≤ᴮ b) ⟩♯ → ⟨ ⊥̃ ⟩♯)
                → b ≡ ⊥ᴮ
    empty-below b n = sym (recover b) ∙
      ≤⊥→≡⊥ (supᴮ (iImage (below b)) (iImage-sub (below b) (below-sub b)))
            (sup-lub (iImage (below b))
                     (iImage-sub (below b) (below-sub b)) ⊥ᴮ step)
      where
        step : (u : Pt B) → ⟨ fst u ∈ˢ iImage (below b) ⟩♯ → ⟨ u ≤ᴮ ⊥ᴮ ⟩♯
        step u hu = ⊥*-rec
          (n (map♯ pick (subst ⟨_⟩♯ (iImage-spec (below b) u) hu)))
          where
            pick : Σ[ p ∶ Pt carrier ]
                     (⟨ fst p ∈ˢ below b ⟩♯ × ⟨ fst u ≈ˢ fst (i p) ⟩♯)
                 → Σ[ p ∶ Pt carrier ] ⟨ i p ≤ᴮ b ⟩♯
            pick (p , hp , _) = p , subst ⟨_⟩♯ (below-spec b p) hp


    dense-form : NullResizing ℓ → (b : Pt B) → ⟨ positiveᴮ b ⟩♯
               → ⟨ ⋁ (Pt carrier) (λ p → i p ≤ᴮ b) ⟩♯
    dense-form nr b pos = byCases♯ nr (⋁ (Pt carrier) (λ p → i p ≤ᴮ b)) (⋁ (Pt carrier) (λ p → i p ≤ᴮ b))
      (λ h → h)
      λ n → ⊥*-rec (pos (empty-below b n))


    i-meet-pos : (p q : Pt carrier) → ⟨ i p ≤ᴮ i q ⟩♯
               → ⟨ positiveᴮ ((i p) ⊓ᴮ (i q)) ⟩♯
    i-meet-pos p q h =
      subst (λ z → ⟨ positiveᴮ z ⟩♯) (sym (≤→⊓ (i p) (i q) h)) (i-pos p)

    ≤→compatible : (p q : Pt carrier) → ⟨ i p ≤ᴮ i q ⟩♯ → ⟨ compatible p q ⟩♯
    ≤→compatible p q h = i-compat← p q (i-meet-pos p q h)


    semantic-order : NullResizing ℓ → (p q : Pt carrier)
      → (i q ≤ᴮ i p) ≡ (⋀ (Pt carrier) (λ r → (r ≼ q) ⇒̃ compatible r p))
    semantic-order nr p q = Ω♯⁺≡ forward backward
      where
        forward : ⟨ i q ≤ᴮ i p ⟩♯
                → ⟨ ⋀ (Pt carrier) (λ r → (r ≼ q) ⇒̃ compatible r p) ⟩♯
        forward le r r≼q = ≤→compatible r p (⊆ˢ-trans (i-mono r≼q) le)

        backward : ⟨ ⋀ (Pt carrier) (λ r → (r ≼ q) ⇒̃ compatible r p) ⟩♯
                 → ⟨ i q ≤ᴮ i p ⟩♯
        backward h = byCases nr (((i q) ⊓ᴮ (¬ᴮ (i p)) ≡ ⊥ᴮ) , isSetPt B _ _)
          ((i q ≤ᴮ i p) .fst) ((i q ≤ᴮ i p) .snd) (⊥-as-≤ (i q) (i p))
          λ ne → recΩ (i q ≤ᴮ i p) step (dense-form nr ((i q) ⊓ᴮ (¬ᴮ (i p))) λ e → ⊥₀-rec (ne e))
          where

            step : Σ[ r ∶ Pt carrier ] ⟨ i r ≤ᴮ ((i q) ⊓ᴮ (¬ᴮ (i p))) ⟩♯
                 → ⟨ i q ≤ᴮ i p ⟩♯
            step (r , hr) = ⊥*-rec (i-compat→ r p comp-rp disjoint)
              where
                r≤q : ⟨ i r ≤ᴮ i q ⟩♯
                r≤q = ⊆ˢ-trans hr (⊓-lb₁ (i q) (¬ᴮ (i p)))

                disjoint : ((i r) ⊓ᴮ (i p)) ≡ ⊥ᴮ
                disjoint = ≤¬→⊓⊥ (i r) (i p)
                  (⊆ˢ-trans hr (⊓-lb₂ (i q) (¬ᴮ (i p))))

                inner2 : (t : Pt carrier) → ⟨ t ≼ r ⟩♯
                       → Σ[ u ∶ Pt carrier ] (⟨ u ≼ t ⟩♯ × ⟨ u ≼ p ⟩♯)
                       → ⟨ compatible r p ⟩♯
                inner2 t t≼r (u , u≼t , u≼p) = ∣ u , ≼-trans u≼t t≼r , u≼p ∣♯

                inner : Σ[ t ∶ Pt carrier ] (⟨ t ≼ r ⟩♯ × ⟨ t ≼ q ⟩♯)
                      → ⟨ compatible r p ⟩♯
                inner (t , t≼r , t≼q) =
                  recΩ ((compatible r p)) (inner2 t t≼r) (h t t≼q)

                comp-rp : ⟨ compatible r p ⟩♯
                comp-rp = recΩ ((compatible r p)) inner
                                 (≤→compatible r q r≤q)


    i-kernelᴮ : NullResizing ℓ → (p q : Pt carrier)
              → (i p ≡ i q) ≃ ⟨ separativelyEqual p q ⟩♯
    i-kernelᴮ nr p q = propBiimpl→Equiv
      (isSetPt B (i p) (i q)) (separativelyEqual p q .fst .snd) fwd bwd
      where
        fwd : i p ≡ i q → ⟨ separativelyEqual p q ⟩♯
        fwd e r =
            (λ crp → i-compat← r q
               (subst (λ z → ⟨ positiveᴮ ((i r) ⊓ᴮ z) ⟩♯) e (i-compat→ r p crp)))
          , (λ crq → i-compat← r p
               (subst (λ z → ⟨ positiveᴮ ((i r) ⊓ᴮ z) ⟩♯) (sym e)
                      (i-compat→ r q crq)))

        bwd : ⟨ separativelyEqual p q ⟩♯ → i p ≡ i q
        bwd se = ≤ᴮ-antisym
          (subst ⟨_⟩♯ (sym (semantic-order nr q p))
            (λ r r≼p → fst (se r) (≼-compatible r p r≼p)))
          (subst ⟨_⟩♯ (sym (semantic-order nr p q))
            (λ r r≼q → snd (se r) (≼-compatible r q r≼q)))



  module _ (c : CertifiedCompletion) where
    open Theory c

    record CompleteSubalgebra (A : S) : Type (ℓ-suc ℓ) where
      field
        A-sub   : ⟨ A ⊆ˢ B ⟩♯
        has-⊤   : ⟨ fst ⊤ᴮ ∈ˢ A ⟩♯
        has-⊥   : ⟨ fst ⊥ᴮ ∈ˢ A ⟩♯
        has-⊓   : (u v : Pt B) → ⟨ fst u ∈ˢ A ⟩♯ → ⟨ fst v ∈ˢ A ⟩♯
                → ⟨ fst (u ⊓ᴮ v) ∈ˢ A ⟩♯
        has-⊔   : (u v : Pt B) → ⟨ fst u ∈ˢ A ⟩♯ → ⟨ fst v ∈ˢ A ⟩♯
                → ⟨ fst (u ⊔ᴮ v) ∈ˢ A ⟩♯
        has-¬   : (u : Pt B) → ⟨ fst u ∈ˢ A ⟩♯ → ⟨ fst (¬ᴮ u) ∈ˢ A ⟩♯
        has-sup : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) → ⟨ X ⊆ˢ A ⟩♯
                → ⟨ fst (supᴮ X h) ∈ˢ A ⟩♯
        has-inf : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) → ⟨ X ⊆ˢ A ⟩♯
                → ⟨ fst (infᴮ X h) ∈ˢ A ⟩♯



  module _ (c c′ : CertifiedCompletion) where
    module C = Theory c using ( B; _⊓ᴮ_; below; below-spec; below-sub; boolean; complete; dense-form; disjoint-of-≤; i; i-compat←; i-compat→; i-mono; i-pos; iImage; iImage-spec; iImage-sub; lattice; nontrivial; positiveᴮ; recover; semantic-order; sup-lub; sup-ub; supᴮ; ¬ᴮ_; ≤¬→⊓⊥; ≤→⊓; ≤⊥→≡⊥; ⊓-glb; ⊓-lb₁; ⊓-lb₂; ⊤-greatest; ⊤-positive; ⊤ᴮ; ⊥-as-≤; ⊥ᴮ )
    module D = Theory c′ using ( B; _⊓ᴮ_; i; i-compat←; i-pos; iImage; iImage-spec; iImage-sub; semantic-order; sup-lub; sup-ub; supᴮ; ¬ᴮ_; ≤¬→⊓⊥; ⊓-idem; ⊓⊥→≤¬; ⊥ᴮ )

    compare : Pt C.B → Pt D.B
    compare b = D.supᴮ (D.iImage (C.below b))
                       (D.iImage-sub (C.below b) (C.below-sub b))


    compare-ub : (b : Pt C.B) (p : Pt carrier)
               → ⟨ C.i p ≤ᴮ b ⟩♯ → ⟨ D.i p ≤ᴮ compare b ⟩♯
    compare-ub b p le =
      D.sup-ub (D.iImage (C.below b))
               (D.iImage-sub (C.below b) (C.below-sub b)) (D.i p) mem
      where
        mem : ⟨ fst (D.i p) ∈ˢ D.iImage (C.below b) ⟩♯
        mem = subst ⟨_⟩♯ (sym (D.iImage-spec (C.below b) (D.i p)))
          ∣ p , subst ⟨_⟩♯ (sym (C.below-spec b p)) le
              , realize (fst (D.i p)) (fst (D.i p)) refl ∣♯

    compare-lub : (b : Pt C.B) (v : Pt D.B)
                → ((p : Pt carrier) → ⟨ C.i p ≤ᴮ b ⟩♯ → ⟨ D.i p ≤ᴮ v ⟩♯)
                → ⟨ compare b ≤ᴮ v ⟩♯
    compare-lub b v h =
      D.sup-lub (D.iImage (C.below b))
                (D.iImage-sub (C.below b) (C.below-sub b)) v step
      where
        step : (u : Pt D.B) → ⟨ fst u ∈ˢ D.iImage (C.below b) ⟩♯ → ⟨ u ≤ᴮ v ⟩♯
        step u hu = recΩ ((u ≤ᴮ v)) pick
          (subst ⟨_⟩♯ (D.iImage-spec (C.below b) u) hu)
          where
            pick : Σ[ p ∶ Pt carrier ]
                     (⟨ fst p ∈ˢ C.below b ⟩♯ × ⟨ fst u ≈ˢ fst (D.i p) ⟩♯)
                 → ⟨ u ≤ᴮ v ⟩♯
            pick (p , hp , heq) =
              subst (λ z → ⟨ z ⊆ˢ fst v ⟩♯)
                (sym (reflect (fst u) (fst (D.i p)) heq))
                (h p (subst ⟨_⟩♯ (C.below-spec b p) hp))

    compare-mono : (b b' : Pt C.B) → ⟨ b ≤ᴮ b' ⟩♯ → ⟨ compare b ≤ᴮ compare b' ⟩♯
    compare-mono b b' le =
      compare-lub b (compare b') (λ p h → compare-ub b' p (⊆ˢ-trans h le))


    i-transfer : NullResizing ℓ → (p q : Pt carrier)
               → ⟨ C.i q ≤ᴮ C.i p ⟩♯ → ⟨ D.i q ≤ᴮ D.i p ⟩♯
    i-transfer nr p q le =
      subst ⟨_⟩♯ (sym (D.semantic-order nr p q))
        (subst ⟨_⟩♯ (C.semantic-order nr p q) le)


    compare-below : NullResizing ℓ → (b : Pt C.B) (p : Pt carrier)
                  → ⟨ D.i p ≤ᴮ compare b ⟩♯ → ⟨ C.i p ≤ᴮ b ⟩♯
    compare-below nr b p hp = byCases♯ nr (C.i p ≤ᴮ b) (C.i p ≤ᴮ b)
      (λ h → h)
      λ n → recΩ ((C.i p ≤ᴮ b)) (step n)
        (C.dense-form nr ((C.i p) C.⊓ᴮ (C.¬ᴮ b)) (posd n))
      where
        posd : ⟨ ¬̃ (C.i p ≤ᴮ b) ⟩♯ → ⟨ C.positiveᴮ ((C.i p) C.⊓ᴮ (C.¬ᴮ b)) ⟩♯
        posd n e = ⊥*-rec (n (C.⊥-as-≤ (C.i p) b e))

        step : ⟨ ¬̃ (C.i p ≤ᴮ b) ⟩♯ → Σ[ r ∶ Pt carrier ] ⟨ C.i r ≤ᴮ ((C.i p) C.⊓ᴮ (C.¬ᴮ b)) ⟩♯
             → ⟨ C.i p ≤ᴮ b ⟩♯
        step n (r , hr) = ⊥*-rec (D.i-pos r rzero)
          where
            r≤p : ⟨ C.i r ≤ᴮ C.i p ⟩♯
            r≤p = ⊆ˢ-trans hr (C.⊓-lb₁ (C.i p) (C.¬ᴮ b))

            r≤¬b : ⟨ C.i r ≤ᴮ (C.¬ᴮ b) ⟩♯
            r≤¬b = ⊆ˢ-trans hr (C.⊓-lb₂ (C.i p) (C.¬ᴮ b))

            ncomp : (s : Pt carrier) → ⟨ C.i s ≤ᴮ b ⟩♯
                  → ⟨ compatible s r ⟩♯ → ⟨ ⊥̃ ⟩♯
            ncomp s hs cm = ⊥*-rec
              (C.i-compat→ s r cm (C.disjoint-of-≤ (C.i s) (C.i r) b hs r≤¬b))

            sdisj : (s : Pt carrier) → ⟨ C.i s ≤ᴮ b ⟩♯
                  → ⟨ D.i s ≤ᴮ (D.¬ᴮ (D.i r)) ⟩♯
            sdisj s hs = byCases nr (((D.i s) D.⊓ᴮ (D.i r) ≡ D.⊥ᴮ) , isSetPt D.B _ _)
              ((D.i s ≤ᴮ (D.¬ᴮ (D.i r))) .fst) ((D.i s ≤ᴮ (D.¬ᴮ (D.i r))) .snd) (D.⊓⊥→≤¬ (D.i s) (D.i r))
              λ nz → ⊥*-rec (ncomp s hs (D.i-compat← s r (λ e → ⊥₀-rec (nz e))))

            rzero : D.i r ≡ D.⊥ᴮ
            rzero = sym (D.⊓-idem (D.i r)) ∙ D.≤¬→⊓⊥ (D.i r) (D.i r)
              (⊆ˢ-trans (⊆ˢ-trans (i-transfer nr p r r≤p) hp)
                        (compare-lub b (D.¬ᴮ (D.i r)) sdisj))


    compare-i : NullResizing ℓ → (p : Pt carrier) → compare (C.i p) ≡ D.i p
    compare-i nr p = ≤ᴮ-antisym
      (compare-lub (C.i p) (D.i p) (λ r h → i-transfer nr p r h))
      (compare-ub (C.i p) p (≤ᴮ-refl (C.i p)))


  compare-id : (c : CertifiedCompletion) (b : Pt (CertifiedCompletion.B c))
             → compare c c b ≡ b
  compare-id c b = Theory.recover c b


  module _ (c c′ c″ : CertifiedCompletion) where

    compare-comp : NullResizing ℓ → (b : Pt (CertifiedCompletion.B c))
                 → compare c′ c″ (compare c c′ b) ≡ compare c c″ b
    compare-comp nr b = ≤ᴮ-antisym
      (compare-lub c′ c″ (compare c c′ b) (compare c c″ b)
        (λ p hp → compare-ub c c″ b p (compare-below c c′ nr b p hp)))
      (compare-lub c c″ b (compare c′ c″ (compare c c′ b))
        (λ p hp → compare-ub c′ c″ (compare c c′ b) p (compare-ub c c′ b p hp)))


  compare-inv : (c c′ : CertifiedCompletion) → NullResizing ℓ
              → (b : Pt (CertifiedCompletion.B c))
              → compare c′ c (compare c c′ b) ≡ b
  compare-inv c c′ nr b = compare-comp c c′ c nr b ∙ compare-id c b


  module _ (c c′ : CertifiedCompletion) where
    module G = Theory c using ( B; i )
    module H = Theory c′ using ( B; i )

    compare-unique :
        (f : Pt G.B → Pt H.B) (g : Pt H.B → Pt G.B)
      → ((u v : Pt G.B) → ⟨ u ≤ᴮ v ⟩♯ → ⟨ f u ≤ᴮ f v ⟩♯)
      → ((u v : Pt H.B) → ⟨ u ≤ᴮ v ⟩♯ → ⟨ g u ≤ᴮ g v ⟩♯)
      → ((u : Pt G.B) → g (f u) ≡ u)
      → ((v : Pt H.B) → f (g v) ≡ v)
      → ((p : Pt carrier) → f (G.i p) ≡ H.i p)
      → (b : Pt G.B) → f b ≡ compare c c′ b
    compare-unique f g mf mg gf fg fi b = ≤ᴮ-antisym above below
      where
        below : ⟨ compare c c′ b ≤ᴮ f b ⟩♯
        below = compare-lub c c′ b (f b)
          (λ p hp → subst (λ z → ⟨ z ≤ᴮ f b ⟩♯) (fi p) (mf (G.i p) b hp))

        below-g : ⟨ b ≤ᴮ g (compare c c′ b) ⟩♯
        below-g = subst (λ z → ⟨ z ≤ᴮ g (compare c c′ b) ⟩♯) (compare-id c b)
          (compare-lub c c b (g (compare c c′ b))
            (λ p hp → subst (λ z → ⟨ z ≤ᴮ g (compare c c′ b) ⟩♯)
              (cong g (sym (fi p)) ∙ gf (G.i p))
              (mg (H.i p) (compare c c′ b) (compare-ub c c′ b p hp))))

        above : ⟨ f b ≤ᴮ compare c c′ b ⟩♯
        above = subst (λ z → ⟨ f b ≤ᴮ z ⟩♯) (fg (compare c c′ b))
                      (mf b (g (compare c c′ b)) below-g)


  module _ (c c′ : CertifiedCompletion) (nr : NullResizing ℓ) where
    module E = Theory c using ( B; _⊓ᴮ_; _⊔ᴮ_; ¬-⊓; ¬-⊔; ¬ᴮ_; ⊓-glb; ⊓-lb₁; ⊓-lb₂; ⊔-lub; ⊔-ub₁; ⊔-ub₂; ⊤-greatest; ⊤ᴮ; ⊥-least; ⊥ᴮ )
    module F = Theory c′ using ( _⊓ᴮ_; _⊔ᴮ_; complement-unique; ¬-⊓; ¬-⊔; ¬ᴮ_; ⊓-glb; ⊓-lb₁; ⊓-lb₂; ⊔-lub; ⊔-ub₁; ⊔-ub₂; ⊤-greatest; ⊤ᴮ; ⊥-least; ⊥ᴮ )

    compare-⊓ : (u v : Pt E.B)
      → compare c c′ (u E.⊓ᴮ v) ≡ ((compare c c′ u) F.⊓ᴮ (compare c c′ v))
    compare-⊓ u v = ≤ᴮ-antisym
      (F.⊓-glb (compare c c′ u) (compare c c′ v) (compare c c′ (u E.⊓ᴮ v))
        (compare-mono c c′ (u E.⊓ᴮ v) u (E.⊓-lb₁ u v))
        (compare-mono c c′ (u E.⊓ᴮ v) v (E.⊓-lb₂ u v)))
      (subst (λ z → ⟨ z ≤ᴮ compare c c′ (u E.⊓ᴮ v) ⟩♯)
        (compare-inv c′ c nr ((compare c c′ u) F.⊓ᴮ (compare c c′ v)))
        (compare-mono c c′
          (compare c′ c ((compare c c′ u) F.⊓ᴮ (compare c c′ v))) (u E.⊓ᴮ v) gw))
      where
        gw : ⟨ compare c′ c ((compare c c′ u) F.⊓ᴮ (compare c c′ v))
              ≤ᴮ (u E.⊓ᴮ v) ⟩♯
        gw = E.⊓-glb u v
          (compare c′ c ((compare c c′ u) F.⊓ᴮ (compare c c′ v)))
          (subst (λ z → ⟨ compare c′ c
                            ((compare c c′ u) F.⊓ᴮ (compare c c′ v)) ≤ᴮ z ⟩♯)
            (compare-inv c c′ nr u)
            (compare-mono c′ c ((compare c c′ u) F.⊓ᴮ (compare c c′ v))
              (compare c c′ u) (F.⊓-lb₁ (compare c c′ u) (compare c c′ v))))
          (subst (λ z → ⟨ compare c′ c
                            ((compare c c′ u) F.⊓ᴮ (compare c c′ v)) ≤ᴮ z ⟩♯)
            (compare-inv c c′ nr v)
            (compare-mono c′ c ((compare c c′ u) F.⊓ᴮ (compare c c′ v))
              (compare c c′ v) (F.⊓-lb₂ (compare c c′ u) (compare c c′ v))))

    compare-⊔ : (u v : Pt E.B)
      → compare c c′ (u E.⊔ᴮ v) ≡ ((compare c c′ u) F.⊔ᴮ (compare c c′ v))
    compare-⊔ u v = ≤ᴮ-antisym
      (subst (λ z → ⟨ compare c c′ (u E.⊔ᴮ v) ≤ᴮ z ⟩♯)
        (compare-inv c′ c nr ((compare c c′ u) F.⊔ᴮ (compare c c′ v)))
        (compare-mono c c′ (u E.⊔ᴮ v)
          (compare c′ c ((compare c c′ u) F.⊔ᴮ (compare c c′ v))) gw))
      (F.⊔-lub (compare c c′ u) (compare c c′ v) (compare c c′ (u E.⊔ᴮ v))
        (compare-mono c c′ u (u E.⊔ᴮ v) (E.⊔-ub₁ u v))
        (compare-mono c c′ v (u E.⊔ᴮ v) (E.⊔-ub₂ u v)))
      where
        gw : ⟨ (u E.⊔ᴮ v)
              ≤ᴮ compare c′ c ((compare c c′ u) F.⊔ᴮ (compare c c′ v)) ⟩♯
        gw = E.⊔-lub u v
          (compare c′ c ((compare c c′ u) F.⊔ᴮ (compare c c′ v)))
          (subst (λ z → ⟨ z ≤ᴮ compare c′ c
                            ((compare c c′ u) F.⊔ᴮ (compare c c′ v)) ⟩♯)
            (compare-inv c c′ nr u)
            (compare-mono c′ c (compare c c′ u)
              ((compare c c′ u) F.⊔ᴮ (compare c c′ v))
              (F.⊔-ub₁ (compare c c′ u) (compare c c′ v))))
          (subst (λ z → ⟨ z ≤ᴮ compare c′ c
                            ((compare c c′ u) F.⊔ᴮ (compare c c′ v)) ⟩♯)
            (compare-inv c c′ nr v)
            (compare-mono c′ c (compare c c′ v)
              ((compare c c′ u) F.⊔ᴮ (compare c c′ v))
              (F.⊔-ub₂ (compare c c′ u) (compare c c′ v))))

    compare-⊤ : compare c c′ E.⊤ᴮ ≡ F.⊤ᴮ
    compare-⊤ = ≤ᴮ-antisym (F.⊤-greatest (compare c c′ E.⊤ᴮ))
      (subst (λ z → ⟨ z ≤ᴮ compare c c′ E.⊤ᴮ ⟩♯) (compare-inv c′ c nr F.⊤ᴮ)
        (compare-mono c c′ (compare c′ c F.⊤ᴮ) E.⊤ᴮ
          (E.⊤-greatest (compare c′ c F.⊤ᴮ))))

    compare-⊥ : compare c c′ E.⊥ᴮ ≡ F.⊥ᴮ
    compare-⊥ = ≤ᴮ-antisym
      (subst (λ z → ⟨ compare c c′ E.⊥ᴮ ≤ᴮ z ⟩♯) (compare-inv c′ c nr F.⊥ᴮ)
        (compare-mono c c′ E.⊥ᴮ (compare c′ c F.⊥ᴮ)
          (E.⊥-least (compare c′ c F.⊥ᴮ))))
      (F.⊥-least (compare c c′ E.⊥ᴮ))

    compare-¬ : (u : Pt E.B)
      → compare c c′ (E.¬ᴮ u) ≡ (F.¬ᴮ (compare c c′ u))
    compare-¬ u = F.complement-unique (compare c c′ u)
      (compare c c′ (E.¬ᴮ u)) (F.¬ᴮ (compare c c′ u))
      (sym (compare-⊓ u (E.¬ᴮ u)) ∙ cong (compare c c′) (E.¬-⊓ u) ∙ compare-⊥)
      (sym (compare-⊔ u (E.¬ᴮ u)) ∙ cong (compare c c′) (E.¬-⊔ u) ∙ compare-⊤)
      (F.¬-⊓ (compare c c′ u))
      (F.¬-⊔ (compare c c′ u))



module Nonzero (𝔓 : Presentation) (c : Over.CertifiedCompletion 𝔓)
               (sep : Separation) where

  module P = Over 𝔓 using ( CertifiedCompletion; Embedding; _≼_; carrier; compatible; module Theory )
  module C = P.Theory c using ( B; _⊓ᴮ_; below; below-spec; below-sub; boolean; complete; dense-form; disjoint-of-≤; i; i-compat←; i-compat→; i-mono; i-pos; iImage; iImage-spec; iImage-sub; lattice; nontrivial; positiveᴮ; recover; semantic-order; sup-lub; sup-ub; supᴮ; ¬ᴮ_; ≤¬→⊓⊥; ≤→⊓; ≤⊥→≡⊥; ⊓-glb; ⊓-lb₁; ⊓-lb₂; ⊤-greatest; ⊤-positive; ⊤ᴮ; ⊥-as-≤; ⊥ᴮ )


  botCode : S
  botCode = fst C.⊥ᴮ

  nonzeroFo : Formula S 1
  nonzeroFo = ¬̇ (var zero ≐ con botCode)

  B⁺set : S
  B⁺set = separateOf sep C.B nonzeroFo

  B⁺spec : (x : S) → (x ∈ˢ B⁺set) ≡ ((x ∈ˢ C.B) ∧̃ ((x ≈ˢ botCode) ⇒̃ ⊥̃))
  B⁺spec = separateOf-spec sep C.B nonzeroFo

  toEl : Pt B⁺set → Pt C.B
  toEl u = fst u , fst (subst ⟨_⟩♯ (B⁺spec (fst u)) (snd u))

  toEl-pos : (u : Pt B⁺set) → ⟨ C.positiveᴮ (toEl u) ⟩♯
  toEl-pos u e = snd (subst ⟨_⟩♯ (B⁺spec (fst u)) (snd u))
                     (realize (fst u) botCode (cong fst e))

  fromEl : (u : Pt C.B) → ⟨ C.positiveᴮ u ⟩♯ → Pt B⁺set
  fromEl u pu = fst u , subst ⟨_⟩♯ (sym (B⁺spec (fst u)))
    (snd u , λ h → pu (Pt≡ (reflect (fst u) botCode h)))


  B⁺ : Presentation
  B⁺ = record
    { carrier   = B⁺set
    ; _≼_       = λ u v → fst u ⊆ˢ fst v
    ; ≼-refl    = λ u → ≤ᴮ-refl u
    ; ≼-trans   = ⊆ˢ-trans
    ; inhabited = ∣ fromEl C.⊤ᴮ C.⊤-positive ∣♯ }

  module Q = Over B⁺ using ( CertifiedCompletion; Embedding; Top; _≼_; carrier; compatible; incompatible; separative; module Theory )


  B⁺-separative : Q.separative
  B⁺-separative u v nle = ∣ w⁺ , C.⊓-lb₁ (toEl v) (C.¬ᴮ (toEl u)) , winc ∣♯
    where
      w : Pt C.B
      w = (toEl v) C.⊓ᴮ (C.¬ᴮ (toEl u))

      wpos : ⟨ C.positiveᴮ w ⟩♯
      wpos e = nle (C.⊥-as-≤ (toEl v) (toEl u) e)

      w⁺ : Pt B⁺set
      w⁺ = fromEl w wpos

      winc : ⟨ Q.incompatible w⁺ u ⟩♯
      winc = recΩ ⊥̃ collide
        where
          collide : Σ[ t ∶ Pt B⁺set ]
                      (⟨ fst t ⊆ˢ fst w⁺ ⟩♯ × ⟨ fst t ⊆ˢ fst u ⟩♯) → ⟨ ⊥̃ ⟩♯
          collide (t , t≼w , t≼u) = toEl-pos t
            (sym (C.≤→⊓ (toEl t) (toEl u) t≼u)
             ∙ C.≤¬→⊓⊥ (toEl t) (toEl u)
                 (⊆ˢ-trans t≼w (C.⊓-lb₂ (toEl v) (C.¬ᴮ (toEl u)))))


  B⁺-top : Q.Top
  B⁺-top = fromEl C.⊤ᴮ C.⊤-positive , λ v → C.⊤-greatest (toEl v)



  below⁺ : Pt C.B → S
  below⁺ b = separateOf sep B⁺set (∀̇∈ (var zero) (var zero ∈̇ con (fst b)))

  below⁺spec : (b : Pt C.B) (x : S)
             → (x ∈ˢ below⁺ b) ≡ ((x ∈ˢ B⁺set) ∧̃ (x ⊆ˢ fst b))
  below⁺spec b = separateOf-spec sep B⁺set
    (∀̇∈ (var zero) (var zero ∈̇ con (fst b)))

  iImage⁺ : S → S
  iImage⁺ d = separateOf sep C.B ((var zero ∈̇ con d) ∧̇ (var zero ∈̇ con B⁺set))

  iImage⁺spec : (d x : S)
              → (x ∈ˢ iImage⁺ d)
              ≡ ((x ∈ˢ C.B) ∧̃ ((x ∈ˢ d) ∧̃ (x ∈ˢ B⁺set)))
  iImage⁺spec d = separateOf-spec sep C.B
    ((var zero ∈̇ con d) ∧̇ (var zero ∈̇ con B⁺set))

  iImage⁺sub : (d : S) → ⟨ d ⊆ˢ B⁺set ⟩♯ → ⟨ iImage⁺ d ⊆ˢ C.B ⟩♯
  iImage⁺sub d _ x h = fst (subst ⟨_⟩♯ (iImage⁺spec d x) h)

  below⁺sub : (b : Pt C.B) → ⟨ below⁺ b ⊆ˢ B⁺set ⟩♯
  below⁺sub b x h = fst (subst ⟨_⟩♯ (below⁺spec b x) h)

  unitEmbedding : Q.Embedding C.B C.lattice C.complete
  unitEmbedding = record
    { i         = toEl
    ; i-mono    = λ h → h
    ; i-pos     = toEl-pos
    ; i-compat→ = compat→
    ; i-compat← = compat←
    ; below      = below⁺
    ; below-sub  = below⁺sub
    ; below-spec = bspec
    ; iImage      = iImage⁺
    ; iImage-sub  = iImage⁺sub
    ; iImage-spec = ispec
    ; recover     = rec }
    where
      compat→ : (u v : Pt B⁺set) → ⟨ Q.compatible u v ⟩♯
              → ⟨ C.positiveᴮ ((toEl u) C.⊓ᴮ (toEl v)) ⟩♯
      compat→ u v cm e = recΩ ⊥̃ step cm
        where
          step : Σ[ t ∶ Pt B⁺set ]
                   (⟨ fst t ⊆ˢ fst u ⟩♯ × ⟨ fst t ⊆ˢ fst v ⟩♯) → ⟨ ⊥̃ ⟩♯
          step (t , t≼u , t≼v) = toEl-pos t
            (C.≤⊥→≡⊥ (toEl t)
              (subst (λ z → ⟨ fst (toEl t) ⊆ˢ fst z ⟩♯) e
                (C.⊓-glb (toEl u) (toEl v) (toEl t) t≼u t≼v)))

      compat← : (u v : Pt B⁺set)
              → ⟨ C.positiveᴮ ((toEl u) C.⊓ᴮ (toEl v)) ⟩♯ → ⟨ Q.compatible u v ⟩♯
      compat← u v pos =
        ∣ fromEl ((toEl u) C.⊓ᴮ (toEl v)) pos
        , C.⊓-lb₁ (toEl u) (toEl v)
        , C.⊓-lb₂ (toEl u) (toEl v) ∣♯

      bspec : (b : Pt C.B) (u : Pt B⁺set)
            → (fst u ∈ˢ below⁺ b) ≡ (toEl u ≤ᴮ b)
      bspec b u = below⁺spec b (fst u) ∙ Ω♯⁺≡ snd (λ h → snd u , h)

      ispec : (d : S) (u : Pt C.B)
            → (fst u ∈ˢ iImage⁺ d)
            ≡ ⋁ (Pt B⁺set) (λ p → (fst p ∈ˢ d) ∧̃ (fst u ≈ˢ fst (toEl p)))
      ispec d u = iImage⁺spec d (fst u) ∙ Ω♯⁺≡ fwd bwd
        where
          fwd : ⟨ (fst u ∈ˢ C.B) ∧̃ ((fst u ∈ˢ d) ∧̃ (fst u ∈ˢ B⁺set)) ⟩♯
              → ⟨ ⋁ (Pt B⁺set)
                    (λ p → (fst p ∈ˢ d) ∧̃ (fst u ≈ˢ fst (toEl p))) ⟩♯
          fwd (_ , hd , hb) =
            ∣ (fst u , hb) , hd , realize (fst u) (fst u) refl ∣♯

          bwd : ⟨ ⋁ (Pt B⁺set)
                    (λ p → (fst p ∈ˢ d) ∧̃ (fst u ≈ˢ fst (toEl p))) ⟩♯
              → ⟨ (fst u ∈ˢ C.B) ∧̃ ((fst u ∈ˢ d) ∧̃ (fst u ∈ˢ B⁺set)) ⟩♯
          bwd = recΩ (((fst u ∈ˢ C.B) ∧̃ ((fst u ∈ˢ d) ∧̃ (fst u ∈ˢ B⁺set))))
            (λ { (p , hd , heq) →
                 let e = reflect (fst u) (fst p) heq in
                 snd u
               , subst (λ z → ⟨ z ∈ˢ d ⟩♯) (sym e) hd
               , subst (λ z → ⟨ z ∈ˢ B⁺set ⟩♯) (sym e) (snd p) })

      rec : (b : Pt C.B)
          → C.supᴮ (iImage⁺ (below⁺ b))
                   (iImage⁺sub (below⁺ b) (below⁺sub b)) ≡ b
      rec b = ≤ᴮ-antisym down up
        where
          h⁺ : ⟨ iImage⁺ (below⁺ b) ⊆ˢ C.B ⟩♯
          h⁺ = iImage⁺sub (below⁺ b) (below⁺sub b)

          down : ⟨ C.supᴮ (iImage⁺ (below⁺ b)) h⁺ ≤ᴮ b ⟩♯
          down = C.sup-lub (iImage⁺ (below⁺ b)) h⁺ b step
            where
              step : (u : Pt C.B) → ⟨ fst u ∈ˢ iImage⁺ (below⁺ b) ⟩♯
                   → ⟨ u ≤ᴮ b ⟩♯
              step u hu =
                snd (subst ⟨_⟩♯ (below⁺spec b (fst u))
                  (fst (snd (subst ⟨_⟩♯ (iImage⁺spec (below⁺ b) (fst u)) hu))))

          up : ⟨ b ≤ᴮ C.supᴮ (iImage⁺ (below⁺ b)) h⁺ ⟩♯
          up = subst (λ z → ⟨ fst z ⊆ˢ fst (C.supᴮ (iImage⁺ (below⁺ b)) h⁺) ⟩♯)
            (C.recover b)
            (C.sup-lub (C.iImage (C.below b))
              (C.iImage-sub (C.below b) (C.below-sub b))
              (C.supᴮ (iImage⁺ (below⁺ b)) h⁺) step)
            where
              step : (u : Pt C.B) → ⟨ fst u ∈ˢ C.iImage (C.below b) ⟩♯
                   → ⟨ u ≤ᴮ C.supᴮ (iImage⁺ (below⁺ b)) h⁺ ⟩♯
              step u hu = recΩ ((u ≤ᴮ C.supᴮ (iImage⁺ (below⁺ b)) h⁺))
                pick (subst ⟨_⟩♯ (C.iImage-spec (C.below b) u) hu)
                where
                  pick : Σ[ p ∶ Pt P.carrier ]
                           (⟨ fst p ∈ˢ C.below b ⟩♯ × ⟨ fst u ≈ˢ fst (C.i p) ⟩♯)
                       → ⟨ u ≤ᴮ C.supᴮ (iImage⁺ (below⁺ b)) h⁺ ⟩♯
                  pick (p , hp , heq) =
                    subst (λ z → ⟨ z ⊆ˢ fst (C.supᴮ (iImage⁺ (below⁺ b)) h⁺) ⟩♯)
                      (sym (reflect (fst u) (fst (C.i p)) heq))
                      (C.sup-ub (iImage⁺ (below⁺ b)) h⁺ (C.i p) mem)
                    where
                      q : Pt B⁺set
                      q = fromEl (C.i p) (C.i-pos p)

                      inbelow : ⟨ fst (C.i p) ∈ˢ below⁺ b ⟩♯
                      inbelow = subst ⟨_⟩♯ (sym (below⁺spec b (fst (C.i p))))
                        (snd q , subst ⟨_⟩♯ (C.below-spec b p) hp)

                      mem : ⟨ fst (C.i p) ∈ˢ iImage⁺ (below⁺ b) ⟩♯
                      mem = subst ⟨_⟩♯ (sym (iImage⁺spec (below⁺ b) (fst (C.i p))))
                        (snd (C.i p) , inbelow , snd q)

  unit : Q.CertifiedCompletion
  unit = record
    { B          = C.B
    ; lattice    = C.lattice
    ; boolean    = C.boolean
    ; complete   = C.complete
    ; nontrivial = C.nontrivial
    ; embedding  = unitEmbedding }



module Maps (𝔓 𝔔 : Presentation) where

  module P = Over 𝔓 using ( CertifiedCompletion; Embedding; _≼_; carrier; compatible; module Theory )
  module Q = Over 𝔔 using ( CertifiedCompletion; Embedding; Top; _≼_; carrier; compatible; incompatible; separative; module Theory )

  record DenseMap : Type (ℓ-suc (ℓ-suc ℓ)) where
    field
      map     : Pt P.carrier → Pt Q.carrier
      mono    : (p q : Pt P.carrier) → ⟨ p P.≼ q ⟩♯ → ⟨ map p Q.≼ map q ⟩♯
      compat→ : (p q : Pt P.carrier)
              → ⟨ P.compatible p q ⟩♯ → ⟨ Q.compatible (map p) (map q) ⟩♯
      compat← : (p q : Pt P.carrier)
              → ⟨ Q.compatible (map p) (map q) ⟩♯ → ⟨ P.compatible p q ⟩♯
      dense   : (q : Pt Q.carrier)
              → ⟨ ⋁ (Pt P.carrier) (λ p → map p Q.≼ q) ⟩♯
      image      : S → S
      image-sub  : (d : S) → ⟨ d ⊆ˢ P.carrier ⟩♯ → ⟨ image d ⊆ˢ Q.carrier ⟩♯
      image-spec : (d : S) (q : Pt Q.carrier)
                 → (fst q ∈ˢ image d)
                 ≡ ⋁ (Pt P.carrier) (λ p → (fst p ∈ˢ d) ∧̃ (fst q ≈ˢ fst (map p)))
      preimage      : S → S
      preimage-sub  : (e : S) → ⟨ e ⊆ˢ Q.carrier ⟩♯
                    → ⟨ preimage e ⊆ˢ P.carrier ⟩♯
      preimage-spec : (e : S) → ⟨ e ⊆ˢ Q.carrier ⟩♯ → (p : Pt P.carrier)
                    → (fst p ∈ˢ preimage e) ≡ (fst (map p) ∈ˢ e)


id-dense : (𝔓 : Presentation) → Maps.DenseMap 𝔓 𝔓
id-dense 𝔓 = record
  { map     = λ p → p
  ; mono    = λ p q h → h
  ; compat→ = λ p q h → h
  ; compat← = λ p q h → h
  ; dense   = λ q → ∣ q , Over.≼-refl 𝔓 q ∣♯
  ; image         = λ d → d
  ; image-sub     = λ d h → h
  ; image-spec    = ispec
  ; preimage      = λ e → e
  ; preimage-sub  = λ e h → h
  ; preimage-spec = λ e h p → refl }
  where
    open Over 𝔓
    ispec : (d : S) (q : Pt carrier)
          → (fst q ∈ˢ d)
          ≡ ⋁ (Pt carrier) (λ p → (fst p ∈ˢ d) ∧̃ (fst q ≈ˢ fst p))
    ispec d q = Ω♯⁺≡
      (λ h → ∣ q , h , realize (fst q) (fst q) refl ∣♯)
      (recΩ ((fst q ∈ˢ d))
        (λ { (p , hp , heq) →
             subst (λ z → ⟨ z ∈ˢ d ⟩♯)
               (sym (reflect (fst q) (fst p) heq)) hp }))


_∘ᴰ_ : {𝔓 𝔔 ℛ : Presentation}
     → Maps.DenseMap 𝔔 ℛ → Maps.DenseMap 𝔓 𝔔 → Maps.DenseMap 𝔓 ℛ
_∘ᴰ_ {𝔓} {𝔔} {ℛ} g f = record
  { map     = λ p → G.map (F.map p)
  ; mono    = λ p q h → G.mono (F.map p) (F.map q) (F.mono p q h)
  ; compat→ = λ p q h → G.compat→ (F.map p) (F.map q) (F.compat→ p q h)
  ; compat← = λ p q h → F.compat← p q (G.compat← (F.map p) (F.map q) h)
  ; dense   = dns
  ; image         = λ d → G.image (F.image d)
  ; image-sub     = λ d h → G.image-sub (F.image d) (F.image-sub d h)
  ; image-spec    = ispec
  ; preimage      = λ e → F.preimage (G.preimage e)
  ; preimage-sub  = λ e h →
      F.preimage-sub (G.preimage e) (G.preimage-sub e h)
  ; preimage-spec = λ e h p →
      F.preimage-spec (G.preimage e) (G.preimage-sub e h) p
      ∙ G.preimage-spec e h (F.map p) }
  where
    module F = Maps.DenseMap {𝔓} {𝔔} f using ( compat←; compat→; dense; image; image-spec; image-sub; map; mono; preimage; preimage-spec; preimage-sub )
    module G = Maps.DenseMap {𝔔} {ℛ} g using ( compat←; compat→; dense; image; image-spec; image-sub; map; mono; preimage; preimage-spec; preimage-sub )
    module R = Over ℛ using ( _≼_; ≼-trans )

    dns : (r : Pt (Over.carrier ℛ))
        → ⟨ ⋁ (Pt (Over.carrier 𝔓)) (λ p → G.map (F.map p) R.≼ r) ⟩♯
    dns r = recΩ (⋁ (Pt (Over.carrier 𝔓)) (λ p → G.map (F.map p) R.≼ r))
      (λ { (q , hq) → map♯
             (λ { (p , hp) →
                  p , R.≼-trans (G.mono (F.map p) q hp) hq })
             (F.dense q) })
      (G.dense r)

    ispec : (d : S) (r : Pt (Over.carrier ℛ))
          → (fst r ∈ˢ G.image (F.image d))
          ≡ ⋁ (Pt (Over.carrier 𝔓))
              (λ p → (fst p ∈ˢ d) ∧̃ (fst r ≈ˢ fst (G.map (F.map p))))
    ispec d r = G.image-spec (F.image d) r ∙ Ω♯⁺≡ fwd bwd
      where
        target : Ω
        target = ⋁ (Pt (Over.carrier 𝔓))
                   (λ p → (fst p ∈ˢ d) ∧̃ (fst r ≈ˢ fst (G.map (F.map p))))

        fwd : ⟨ ⋁ (Pt (Over.carrier 𝔔))
                  (λ q → (fst q ∈ˢ F.image d) ∧̃ (fst r ≈ˢ fst (G.map q))) ⟩♯
            → ⟨ target ⟩♯
        fwd = recΩ target
          (λ { (q , hq , heq) → map♯
                 (λ { (p , hp , heq') →
                      p , hp , subst (λ z → ⟨ fst r ≈ˢ fst (G.map z) ⟩♯)
                                 (Pt≡ (reflect (fst q) (fst (F.map p)) heq'))
                                 heq })
                 (subst ⟨_⟩♯ (F.image-spec d q) hq) })

        bwd : ⟨ target ⟩♯
            → ⟨ ⋁ (Pt (Over.carrier 𝔔))
                  (λ q → (fst q ∈ˢ F.image d) ∧̃ (fst r ≈ˢ fst (G.map q))) ⟩♯
        bwd = map♯
          (λ { (p , hp , heq) →
               F.map p
             , subst ⟨_⟩♯ (sym (F.image-spec d (F.map p)))
                 ∣ p , hp , realize (fst (F.map p)) (fst (F.map p)) refl ∣♯
             , heq })



module Transport (𝔓 𝔔 : Presentation) (m : Maps.DenseMap 𝔓 𝔔)
                 (c : Over.CertifiedCompletion 𝔔) where

  module P = Over 𝔓 using ( CertifiedCompletion; Embedding; _≼_; carrier; compatible; module Theory )
  module Q = Over 𝔔 using ( CertifiedCompletion; Embedding; Top; _≼_; carrier; compatible; incompatible; separative; module Theory )
  module M = Maps.DenseMap {𝔓} {𝔔} m using ( compat←; compat→; dense; image; image-spec; image-sub; map; mono; preimage; preimage-spec; preimage-sub )
  module C = Q.Theory c using ( B; _⊓ᴮ_; below; below-spec; below-sub; boolean; complete; dense-form; disjoint-of-≤; i; i-compat←; i-compat→; i-mono; i-pos; iImage; iImage-spec; iImage-sub; lattice; nontrivial; positiveᴮ; recover; semantic-order; sup-lub; sup-ub; supᴮ; ¬ᴮ_; ≤¬→⊓⊥; ≤→⊓; ≤⊥→≡⊥; ⊓-glb; ⊓-lb₁; ⊓-lb₂; ⊤-greatest; ⊤-positive; ⊤ᴮ; ⊥-as-≤; ⊥ᴮ )

  private
    imgOf : Pt C.B → S
    imgOf b = M.image (M.preimage (C.below b))

    subOf : (b : Pt C.B) → ⟨ imgOf b ⊆ˢ Q.carrier ⟩♯
    subOf b = M.image-sub (M.preimage (C.below b))
                (M.preimage-sub (C.below b) (C.below-sub b))

  transported-embedding : NullResizing ℓ → P.Embedding C.B C.lattice C.complete
  transported-embedding nr = record
    { i         = λ p → C.i (M.map p)
    ; i-mono    = λ {p} {q} h → C.i-mono (M.mono q p h)
    ; i-pos     = λ p → C.i-pos (M.map p)
    ; i-compat→ = λ p q h →
        C.i-compat→ (M.map p) (M.map q) (M.compat→ p q h)
    ; i-compat← = λ p q h →
        M.compat← p q (C.i-compat← (M.map p) (M.map q) h)
    ; below      = λ b → M.preimage (C.below b)
    ; below-sub  = λ b → M.preimage-sub (C.below b) (C.below-sub b)
    ; below-spec = λ b p →
        M.preimage-spec (C.below b) (C.below-sub b) p ∙ C.below-spec b (M.map p)
    ; iImage      = λ d → C.iImage (M.image d)
    ; iImage-sub  = λ d h → C.iImage-sub (M.image d) (M.image-sub d h)
    ; iImage-spec = ispec
    ; recover     = rec }
    where
      ispec : (d : S) (u : Pt C.B)
            → (fst u ∈ˢ C.iImage (M.image d))
            ≡ ⋁ (Pt P.carrier)
                (λ p → (fst p ∈ˢ d) ∧̃ (fst u ≈ˢ fst (C.i (M.map p))))
      ispec d u = C.iImage-spec (M.image d) u ∙ Ω♯⁺≡ fwd bwd
        where
          target : Ω
          target = ⋁ (Pt P.carrier)
                     (λ p → (fst p ∈ˢ d) ∧̃ (fst u ≈ˢ fst (C.i (M.map p))))

          fwd : ⟨ ⋁ (Pt Q.carrier)
                    (λ q → (fst q ∈ˢ M.image d) ∧̃ (fst u ≈ˢ fst (C.i q))) ⟩♯
              → ⟨ target ⟩♯
          fwd = recΩ target
            (λ { (q , hq , heq) → map♯
                   (λ { (p , hp , heq') →
                        p , hp
                      , subst (λ z → ⟨ fst u ≈ˢ fst (C.i z) ⟩♯)
                          (Pt≡ (reflect (fst q) (fst (M.map p)) heq')) heq })
                   (subst ⟨_⟩♯ (M.image-spec d q) hq) })

          bwd : ⟨ target ⟩♯
              → ⟨ ⋁ (Pt Q.carrier)
                    (λ q → (fst q ∈ˢ M.image d) ∧̃ (fst u ≈ˢ fst (C.i q))) ⟩♯
          bwd = map♯
            (λ { (p , hp , heq) →
                 M.map p
               , subst ⟨_⟩♯ (sym (M.image-spec d (M.map p)))
                   ∣ p , hp , realize (fst (M.map p)) (fst (M.map p)) refl ∣♯
               , heq })

      rec : (b : Pt C.B)
          → C.supᴮ (C.iImage (imgOf b))
                   (C.iImage-sub (imgOf b) (subOf b)) ≡ b
      rec b = ≤ᴮ-antisym down up
        where
          hB : ⟨ C.iImage (imgOf b) ⊆ˢ C.B ⟩♯
          hB = C.iImage-sub (imgOf b) (subOf b)

          sup : Pt C.B
          sup = C.supᴮ (C.iImage (imgOf b)) hB

          down : ⟨ sup ≤ᴮ b ⟩♯
          down = C.sup-lub (C.iImage (imgOf b)) hB b step
            where
              step : (u : Pt C.B) → ⟨ fst u ∈ˢ C.iImage (imgOf b) ⟩♯
                   → ⟨ u ≤ᴮ b ⟩♯
              step u hu = recΩ ((u ≤ᴮ b)) pick
                (subst ⟨_⟩♯ (ispec (M.preimage (C.below b)) u) hu)
                where
                  pick : Σ[ p ∶ Pt P.carrier ]
                           (⟨ fst p ∈ˢ M.preimage (C.below b) ⟩♯
                            × ⟨ fst u ≈ˢ fst (C.i (M.map p)) ⟩♯)
                       → ⟨ u ≤ᴮ b ⟩♯
                  pick (p , hp , heq) =
                    subst (λ z → ⟨ z ⊆ˢ fst b ⟩♯)
                      (sym (reflect (fst u) (fst (C.i (M.map p))) heq))
                      (subst ⟨_⟩♯ (C.below-spec b (M.map p))
                        (subst ⟨_⟩♯
                          (M.preimage-spec (C.below b) (C.below-sub b) p) hp))


          inSup : (p : Pt P.carrier) → ⟨ C.i (M.map p) ≤ᴮ b ⟩♯
                → ⟨ C.i (M.map p) ≤ᴮ sup ⟩♯
          inSup p hle = C.sup-ub (C.iImage (imgOf b)) hB (C.i (M.map p)) mem
            where
              inPre : ⟨ fst p ∈ˢ M.preimage (C.below b) ⟩♯
              inPre = subst ⟨_⟩♯
                (sym (M.preimage-spec (C.below b) (C.below-sub b) p))
                (subst ⟨_⟩♯ (sym (C.below-spec b (M.map p))) hle)

              inImg : ⟨ fst (M.map p) ∈ˢ imgOf b ⟩♯
              inImg = subst ⟨_⟩♯
                (sym (M.image-spec (M.preimage (C.below b)) (M.map p)))
                ∣ p , inPre , realize (fst (M.map p)) (fst (M.map p)) refl ∣♯

              mem : ⟨ fst (C.i (M.map p)) ∈ˢ C.iImage (imgOf b) ⟩♯
              mem = subst ⟨_⟩♯ (sym (C.iImage-spec (imgOf b) (C.i (M.map p))))
                ∣ M.map p , inImg
                , realize (fst (C.i (M.map p))) (fst (C.i (M.map p))) refl ∣♯


          dominate : (q : Pt Q.carrier) → ⟨ C.i q ≤ᴮ b ⟩♯ → ⟨ C.i q ≤ᴮ sup ⟩♯
          dominate q hq = byCases♯ nr (C.i q ≤ᴮ sup) (C.i q ≤ᴮ sup)
            (λ h → h)
            λ n → recΩ ((C.i q ≤ᴮ sup)) (escape n)
              (C.dense-form nr ((C.i q) C.⊓ᴮ (C.¬ᴮ sup)) (posd n))
            where
              posd : ⟨ ¬̃ (C.i q ≤ᴮ sup) ⟩♯ → ⟨ C.positiveᴮ ((C.i q) C.⊓ᴮ (C.¬ᴮ sup)) ⟩♯
              posd n e = ⊥*-rec (n (C.⊥-as-≤ (C.i q) sup e))

              escape : ⟨ ¬̃ (C.i q ≤ᴮ sup) ⟩♯ → Σ[ r ∶ Pt Q.carrier ]
                         ⟨ C.i r ≤ᴮ ((C.i q) C.⊓ᴮ (C.¬ᴮ sup)) ⟩♯
                     → ⟨ C.i q ≤ᴮ sup ⟩♯
              escape n (r , hr) = recΩ ((C.i q ≤ᴮ sup)) below-r (M.dense r)
                where
                  below-r : Σ[ p ∶ Pt P.carrier ] ⟨ M.map p Q.≼ r ⟩♯
                          → ⟨ C.i q ≤ᴮ sup ⟩♯
                  below-r (p , hp) = ⊥*-rec (C.i-pos (M.map p) zeroed)
                    where
                      ir≤ : ⟨ C.i (M.map p) ≤ᴮ C.i r ⟩♯
                      ir≤ = C.i-mono hp

                      ≤b : ⟨ C.i (M.map p) ≤ᴮ b ⟩♯
                      ≤b = ⊆ˢ-trans ir≤
                        (⊆ˢ-trans (⊆ˢ-trans hr
                          (C.⊓-lb₁ (C.i q) (C.¬ᴮ sup))) hq)

                      ≤¬sup : ⟨ C.i (M.map p) ≤ᴮ (C.¬ᴮ sup) ⟩♯
                      ≤¬sup = ⊆ˢ-trans ir≤
                        (⊆ˢ-trans hr (C.⊓-lb₂ (C.i q) (C.¬ᴮ sup)))

                      zeroed : C.i (M.map p) ≡ C.⊥ᴮ
                      zeroed =
                          sym (C.≤→⊓ (C.i (M.map p)) sup (inSup p ≤b))
                        ∙ C.≤¬→⊓⊥ (C.i (M.map p)) sup ≤¬sup

          up : ⟨ b ≤ᴮ sup ⟩♯
          up = subst (λ z → ⟨ fst z ⊆ˢ fst sup ⟩♯) (C.recover b)
            (C.sup-lub (C.iImage (C.below b))
              (C.iImage-sub (C.below b) (C.below-sub b)) sup step)
            where
              step : (u : Pt C.B) → ⟨ fst u ∈ˢ C.iImage (C.below b) ⟩♯
                   → ⟨ u ≤ᴮ sup ⟩♯
              step u hu = recΩ ((u ≤ᴮ sup)) pick
                (subst ⟨_⟩♯ (C.iImage-spec (C.below b) u) hu)
                where
                  pick : Σ[ q ∶ Pt Q.carrier ]
                           (⟨ fst q ∈ˢ C.below b ⟩♯ × ⟨ fst u ≈ˢ fst (C.i q) ⟩♯)
                       → ⟨ u ≤ᴮ sup ⟩♯
                  pick (q , hq , heq) =
                    subst (λ z → ⟨ z ⊆ˢ fst sup ⟩♯)
                      (sym (reflect (fst u) (fst (C.i q)) heq))
                      (dominate q (subst ⟨_⟩♯ (C.below-spec b q) hq))

  transport-certificate : NullResizing ℓ → P.CertifiedCompletion
  transport-certificate nr = record
    { B          = C.B
    ; lattice    = C.lattice
    ; boolean    = C.boolean
    ; complete   = C.complete
    ; nontrivial = C.nontrivial
    ; embedding  = transported-embedding nr }



module Property (𝔓 : Presentation) (c : Over.CertifiedCompletion 𝔓)
                (sep : Separation) (Φ Ψ : Presentation → Ω) where

  record PropertyTransfer : Type (ℓ-suc (ℓ-suc ℓ)) where
    field
      hypotheses : Type (ℓ-suc ℓ)
      transfer   : hypotheses → ⟨ Φ 𝔓 ⟩♯ → ⟨ Ψ (Nonzero.B⁺ 𝔓 c sep) ⟩♯
