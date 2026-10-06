{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.InternalBooleanDecision {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.WellOrder 𝒮 using ( subsetAt )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; _≤ᴮ_; ≤ᴮ-refl )
import Forcing.BooleanImplication
import Forcing.InternalBooleanExtension
import Forcing.OrdinaryOperations

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithSeparation
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ)))) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) where

    open Forcing.BooleanImplication 𝒮 extensional B L Cm
    module Extension = Forcing.InternalBooleanExtension.WithSeparation.AtAlgebra
      𝒮 reflect extensional separate B L Cm using ( AdjoinMember; Maximal; MeetBelow; adjoin; adjoin-reading; adjoinAt; decides-maximal; meetBelow-bound; meetBelow-from-bound; module Filters; module OnFilter; module WithLEM )
    open Extension using ( MeetBelow; AdjoinMember; adjoinAt; adjoin; adjoin-reading; Maximal )
    open Extension.Filters using ( IsFilter; Proper; filterFormula; properFormula )

    ComplementOf : S → S → hProp ℓ
    ComplementOf b c = (c ∈ˢ B) ⊓ (MeetBelow b c (fst ⊥ᴮ) ⊓
      (∀[ t ∶ S ] (t ∈ˢ B) ⇒ (MeetBelow b t (fst ⊥ᴮ) ⇒ (t ⊆ˢ c))))

    disjointAt : ∀ {n} → Fin n → Fin n → Formula S n
    disjointAt b c = ∀̇∈ (con B)
      (subsetAt zero (suc b) ⇒̇ (subsetAt zero (suc c) ⇒̇
        (∀̇∈ (var zero) (var zero ∈̇ con (fst ⊥ᴮ)))))

    complementAt : ∀ {n} → Fin n → Fin n → Formula S n
    complementAt b c = (var c ∈̇ con B) ∧̇ (disjointAt b c ∧̇
      (∀̇∈ (con B) (disjointAt (suc b) zero ⇒̇ subsetAt zero (suc c))))

    complement-reading : ∀ {n} (b c : Fin n) (γ : Vec S n)
      → (γ ⊨ complementAt b c) ≡ ComplementOf (lookup b γ) (lookup c γ)
    complement-reading b c γ = refl

    complement-good : (b : Pt B) → ⟨ ComplementOf (fst b) (fst (¬ᴮ b)) ⟩
    complement-good b = snd (¬ᴮ b) , below , greatest
      where
      below : ⟨ MeetBelow (fst b) (fst (¬ᴮ b)) (fst ⊥ᴮ) ⟩
      below = Extension.meetBelow-from-bound b (¬ᴮ b) ⊥ᴮ
        (subst (λ u → ⟨ u ≤ᴮ ⊥ᴮ ⟩) (sym (¬-⊓ b)) (≤ᴮ-refl ⊥ᴮ))

      greatest : (t : S) → ⟨ t ∈ˢ B ⟩ → ⟨ MeetBelow (fst b) t (fst ⊥ᴮ) ⟩
        → ⟨ t ⊆ˢ fst (¬ᴮ b) ⟩
      greatest t ht disjoint = ⊓⊥→≤¬ (t , ht) b
        (⊓-comm (t , ht) b ∙ ≤⊥→≡⊥ (b ⊓ᴮ (t , ht))
          (Extension.meetBelow-bound b (t , ht) ⊥ᴮ disjoint))

    coded-complement-unique : (b : Pt B) (c : S) → ⟨ ComplementOf (fst b) c ⟩ → c ≡ fst (¬ᴮ b)
    coded-complement-unique b c good = cong fst
      (≤ᴮ-antisym {u = c′} {v = ¬ᴮ b}
        (⊓⊥→≤¬ c′ b (⊓-comm c′ b ∙ ≤⊥→≡⊥ (b ⊓ᴮ c′)
          (Extension.meetBelow-bound b c′ ⊥ᴮ (fst (snd good)))))
        (snd (snd good) (fst (¬ᴮ b)) (snd (¬ᴮ b)) (fst (snd (complement-good b)))))
      where
      c′ = c , fst good

    Decides : S → hProp ℓ
    Decides F = ∀[ b ∶ S ] (b ∈ˢ B) ⇒
      (∀[ c ∶ S ] ComplementOf b c ⇒ ((b ∈ˢ F) ⊔ (c ∈ˢ F)))

    decidesAt : ∀ {n} → Fin n → Formula S n
    decidesAt F = ∀̇∈ (con B) (∀̇
      (complementAt (suc zero) zero ⇒̇
        ((var (suc zero) ∈̇ var (suc (suc F))) ∨̇ (var zero ∈̇ var (suc (suc F))))))

    decides-reading : ∀ {n} (F : Fin n) (γ : Vec S n)
      → (γ ⊨ decidesAt F) ≡ Decides (lookup F γ)
    decides-reading F γ = refl

    IsUltrafilter : S → hProp ℓ
    IsUltrafilter F = IsFilter F ⊓ (Proper F ⊓ Decides F)

    ultrafilterFormula : Formula S 1
    ultrafilterFormula = filterFormula ∧̇ (properFormula ∧̇ decidesAt zero)

    ultrafilter-reading : (F : S) → ((F ∷ []) ⊨ ultrafilterFormula) ≡ IsUltrafilter F
    ultrafilter-reading F = refl

    ultrafilter-decides : (F : S) → ⟨ IsUltrafilter F ⟩
      → (b : Pt B) → ⟨ (fst b ∈ˢ F) ⊔ (fst (¬ᴮ b) ∈ˢ F) ⟩
    ultrafilter-decides F good b = snd (snd good) (fst b) (snd b) (fst (¬ᴮ b)) (complement-good b)

    Adjoined : S → S → S → hProp ℓ
    Adjoined F b G = ∀[ p ∶ S ]
      (((p ∈ˢ G) ⇒ ((p ∈ˢ B) ⊓ AdjoinMember F b p)) ⊓
        (((p ∈ˢ B) ⊓ AdjoinMember F b p) ⇒ (p ∈ˢ G)))

    adjoinedAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
    adjoinedAt F b G = ∀̇
      (((var zero ∈̇ var (suc G)) ⇒̇ ((var zero ∈̇ con B) ∧̇ adjoinAt (suc F) (suc b) zero)) ∧̇
        (((var zero ∈̇ con B) ∧̇ adjoinAt (suc F) (suc b) zero) ⇒̇ (var zero ∈̇ var (suc G))))

    adjoined-reading : ∀ {n} (F b G : Fin n) (γ : Vec S n)
      → (γ ⊨ adjoinedAt F b G) ≡ Adjoined (lookup F γ) (lookup b γ) (lookup G γ)
    adjoined-reading F b G γ = refl

    adjoined-self : (F : S) (b : Pt B) → ⟨ Adjoined F (fst b) (adjoin F b) ⟩
    adjoined-self F b p = subst ⟨_⟩ (adjoin-reading F b p) , subst ⟨_⟩ (sym (adjoin-reading F b p))

    adjoined-equality : (F : S) (b : Pt B) (G : S)
      → ⟨ Adjoined F (fst b) G ⟩ → G ≡ adjoin F b
    adjoined-equality F b G good = extensional (λ p → ⇔toPath
      (λ hp → subst ⟨_⟩ (sym (adjoin-reading F b p)) (fst (good p) hp))
      (λ hp → snd (good p) (subst ⟨_⟩ (adjoin-reading F b p) hp)))

    Next : S → S → S → hProp ℓ
    Next F b G = ∃[ c ∶ S ] ComplementOf b c ⊓
      (((c ∈ˢ F) ⊓ (G ≈ˢ F)) ⊔ (((c ∈ˢ F) ⇒ ⊥ {ℓ}) ⊓ Adjoined F b G))

    nextFormula : Formula S 3
    nextFormula = ∃̇ (complementAt (suc (suc zero)) zero ∧̇
      (((var zero ∈̇ var (suc (suc (suc zero)))) ∧̇
          (var (suc zero) ≐ var (suc (suc (suc zero))))) ∨̇
        ((¬̇ (var zero ∈̇ var (suc (suc (suc zero))))) ∧̇
          adjoinedAt (suc (suc (suc zero))) (suc (suc zero)) (suc zero))))

    next-reading : (F b G : S) → ((G ∷ b ∷ F ∷ []) ⊨ nextFormula) ≡ Next F b G
    next-reading F b G = refl

    module WithLEM (lem : LEM ℓ) where

      maximal-ultrafilter : (F : S) → Maximal F ≡ IsUltrafilter F
      maximal-ultrafilter F = ⇔toPath
        (λ maximal → fst maximal , fst (snd maximal) ,
          (λ b hb c complement → subst
            (λ t → ⟨ (b ∈ˢ F) ⊔ (t ∈ˢ F) ⟩)
            (sym (coded-complement-unique (b , hb) c complement))
            (Extension.WithLEM.maximal-decides lem F maximal (b , hb))))
        (λ good → Extension.decides-maximal F (fst good) (fst (snd good)) (ultrafilter-decides F good))

      decision : S → Pt B → S
      decision F b with lem (fst (¬ᴮ b) ∈ˢ F)
      ... | yes member = F
      ... | no absent = adjoin F b

      decision-next : (F : S) (b : Pt B) → ⟨ Next F (fst b) (decision F b) ⟩
      decision-next F b with lem (fst (¬ᴮ b) ∈ˢ F)
      ... | yes member = ∣ fst (¬ᴮ b) , complement-good b , ∣ inl (member , realize F F refl) ∣₁ ∣₁
      ... | no absent = ∣ fst (¬ᴮ b) , complement-good b ,
        ∣ inr ((λ hc → ⊥₀-rec (absent hc)) , adjoined-self F b) ∣₁ ∣₁

      next-value : (F : S) (b : Pt B) (G : S) → ⟨ Next F (fst b) G ⟩ → G ≡ decision F b
      next-value F b G next with lem (fst (¬ᴮ b) ∈ˢ F)
      ... | yes member = rec₁ (isSetS G F)
        (λ { (c , complement , branches) → rec₁ (isSetS G F)
          (λ { (inl (hc , same)) → reflect G F same
             ; (inr (absent , generated)) → ⊥*-rec
                 (absent (subst (λ t → ⟨ t ∈ˢ F ⟩)
                   (sym (coded-complement-unique b c complement)) member)) }) branches }) next
      ... | no absent = rec₁ (isSetS G (adjoin F b))
        (λ { (c , complement , branches) → rec₁ (isSetS G (adjoin F b))
          (λ { (inl (hc , same)) → ⊥₀-rec
                 (absent (subst (λ t → ⟨ t ∈ˢ F ⟩) (coded-complement-unique b c complement) hc))
             ; (inr (missing , generated)) → adjoined-equality F b G generated }) branches }) next

      next-unique : (F : S) (b : Pt B) (G H : S)
        → ⟨ Next F (fst b) G ⟩ → ⟨ Next F (fst b) H ⟩ → G ≡ H
      next-unique F b G H goodG goodH = next-value F b G goodG ∙ sym (next-value F b H goodH)

      StepGood : S → Pt B → S → hProp ℓ
      StepGood F b G = IsFilter G ⊓ (Proper G ⊓ ((F ⊆ˢ G) ⊓
        ((fst b ∈ˢ G) ⊔ (fst (¬ᴮ b) ∈ˢ G))))

      decision-good : (F : S) → ⟨ IsFilter F ⟩ → ⟨ Proper F ⟩
        → (b : Pt B) → ⟨ StepGood F b (decision F b) ⟩
      decision-good F filter proper b with lem (fst (¬ᴮ b) ∈ˢ F)
      ... | yes member = filter , proper , (λ p hp → hp) , ∣ inr member ∣₁
      ... | no absent = Generated.adjoin-filter b ,
        subst ⟨_⟩ (sym (Generated.adjoin-proper b)) (λ hc → ⊥₀-rec (absent hc)) ,
        Generated.adjoin-contains b , ∣ inl (Generated.adjoin-generator b) ∣₁
        where
        module Generated = Extension.OnFilter F filter using ( adjoin-contains; adjoin-filter; adjoin-generator; adjoin-proper )

      next-good : (F : S) → ⟨ IsFilter F ⟩ → ⟨ Proper F ⟩
        → (b : Pt B) (G : S) → ⟨ Next F (fst b) G ⟩ → ⟨ StepGood F b G ⟩
      next-good F filter proper b G next = subst
        (λ H → ⟨ StepGood F b H ⟩) (sym (next-value F b G next))
        (decision-good F filter proper b)

module FromZFC (model : OrdinaryZFC) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasSeparation )
  open WithSeparation (OrdinaryZFC.equality-reflects model)
    (OrdinaryZFC.equality-realizes model) Sets.extensional Sets.hasSeparation public
