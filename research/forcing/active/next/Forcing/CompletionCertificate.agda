{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CompletionCertificate {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_; ℩; ℩-spec )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Positive; positiveFormula; positiveFormula-reading )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Pt≡; Lattice; Complement; CodedComplete; _≤ᴮ_ )
import Forcing.RegularOpenCompletion
import Forcing.OrdinaryOperations
import Compatibility.CompletionCertificate
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  module Certificates = Compatibility.CompletionCertificate 𝒮 extensional reflect realize using ( BoundedLattice; CompleteForCoded; IsBoolean; Nontrivial; Presentation; Pt; module Nonzero; module Over )
  private module Completions = Forcing.RegularOpenCompletion.WithOperations 𝒮 extensional separate power using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w)
    (inhabited : ⟨ ∃̄[ p ∶ S ] Positive P w p ⟩♯) where

    module Completion = Completions.AtOrder P T w given using ( compatible-meet; graphFormula; principal; principal-bound; principal-monotone; principal-nonzero; principal-only; principal-self; principal-total; module Algebra; module WithClassical )
    module Algebra = Completion.Algebra using ( bottom; complement; complete; completion; lattice; positive-member; ≤-antisym )
    private module Classical = Completion.WithClassical using ( compatibility-reading )

    positive-carrier : S
    positive-carrier = ℩ (separate P (positiveFormula P w))

    positive-reading : (p : S) → (p ∈ˢ positive-carrier) ≡ Positive P w p
    positive-reading p = ℩-spec (separate P (positiveFormula P w)) p
      ∙ cong ((p ∈ˢ P) ∧̃_) (positiveFormula-reading P w p)
      ∙ Ω♯≡ snd (λ h → fst h , h)

    presentation : Certificates.Presentation
    presentation = record
      { carrier = positive-carrier
      ; _≼_ = λ p q → Entry (fst p) (fst q) T
      ; ≼-refl = λ p → ConditionOrder.reflexive given (fst p)
          (fst (subst ⟨_⟩♯ (positive-reading (fst p)) (snd p)))
      ; ≼-trans = λ {p} {q} {r} first second → ConditionOrder.transitive given
          (fst p) (fst q) (fst r)
          (fst (subst ⟨_⟩♯ (positive-reading (fst p)) (snd p)))
          (fst (subst ⟨_⟩♯ (positive-reading (fst q)) (snd q)))
          (fst (subst ⟨_⟩♯ (positive-reading (fst r)) (snd r))) first second
      ; inhabited = map¬¬ (λ { (p , hp) → p , subst ⟨_⟩♯ (sym (positive-reading p)) hp }) inhabited
      }

    module Source = Certificates.Over presentation using ( CertifiedCompletion; Embedding; compare; compare-id; module CertifiedCompletion )

    lattice : Certificates.BoundedLattice Algebra.completion
    lattice = record
      { ⊤ᴮ = Lattice.⊤ᴮ Algebra.lattice
      ; ⊥ᴮ = Lattice.⊥ᴮ Algebra.lattice
      ; _⊓ᴮ_ = Lattice._⊓ᴮ_ Algebra.lattice
      ; _⊔ᴮ_ = Lattice._⊔ᴮ_ Algebra.lattice
      ; ⊓-lb₁ = Lattice.∧̃-lb₁ Algebra.lattice
      ; ⊓-lb₂ = Lattice.∧̃-lb₂ Algebra.lattice
      ; ⊓-glb = Lattice.∧̃-glb Algebra.lattice
      ; ⊔-ub₁ = Lattice.∨̃-ub₁ Algebra.lattice
      ; ⊔-ub₂ = Lattice.∨̃-ub₂ Algebra.lattice
      ; ⊔-lub = Lattice.∨̃-lub Algebra.lattice
      ; ⊥-least = Lattice.⊥-least Algebra.lattice
      ; ⊤-greatest = Lattice.⊤-greatest Algebra.lattice
      }

    boolean : Certificates.IsBoolean Algebra.completion lattice
    boolean = record
      { ¬ᴮ_ = Complement.¬ᴮ_ Algebra.complement
      ; ¬-⊓ = Complement.¬-∧̃ Algebra.complement
      ; ¬-⊔ = Complement.¬-∨̃ Algebra.complement
      ; ⊓-⊔-dist = Complement.∧̃-∨̃-dist Algebra.complement
      }

    complete : Certificates.CompleteForCoded Algebra.completion
    complete = record
      { supᴮ = CodedComplete.supᴮ Algebra.complete
      ; sup-ub = CodedComplete.sup-ub Algebra.complete
      ; sup-lub = CodedComplete.sup-lub Algebra.complete
      ; infᴮ = CodedComplete.infᴮ Algebra.complete
      ; inf-lb = CodedComplete.inf-lb Algebra.complete
      ; inf-glb = CodedComplete.inf-glb Algebra.complete
      }

    private
      positive : (p : Pt positive-carrier) → ⟨ Positive P w (fst p) ⟩♯
      positive p = subst ⟨_⟩♯ (positive-reading (fst p)) (snd p)

    below : Pt Algebra.completion → S
    below b = ℩ (separate positive-carrier (var zero ∈̇ con (fst b)))

    below-sub : (b : Pt Algebra.completion) → ⟨ below b ⊆ˢ positive-carrier ⟩♯
    below-sub b p hp = fst (subst ⟨_⟩♯ (℩-spec (separate positive-carrier (var zero ∈̇ con (fst b))) p) hp)

    below-spec : (b : Pt Algebra.completion) (p : Pt positive-carrier)
      → (fst p ∈ˢ below b) ≡ (Completion.principal (fst p) ≤ᴮ b)
    below-spec b p = Ω♯≡
      (λ member → subst ⟨_⟩♯ (sym (Completion.principal-bound (fst p) (positive p) b))
        (snd (subst ⟨_⟩♯ (℩-spec (separate positive-carrier (var zero ∈̇ con (fst b))) (fst p)) member)))
      (λ bound → subst ⟨_⟩♯ (sym (℩-spec (separate positive-carrier (var zero ∈̇ con (fst b))) (fst p)))
        (snd p , subst ⟨_⟩♯ (Completion.principal-bound (fst p) (positive p) b) bound))

    imageFormula : S → Formula S 1
    imageFormula d = ∃̇∈ (con d) ((var zero ∈̇ con positive-carrier) ∧̇ Completion.graphFormula)

    image : S → S
    image d = ℩ (separate Algebra.completion (imageFormula d))

    image-sub : (d : S) → ⟨ d ⊆ˢ positive-carrier ⟩♯ → ⟨ image d ⊆ˢ Algebra.completion ⟩♯
    image-sub d bound u hu = fst (subst ⟨_⟩♯ (℩-spec (separate Algebra.completion (imageFormula d)) u) hu)

    image-spec : (d : S) (u : Pt Algebra.completion)
      → (fst u ∈ˢ image d) ≡ (∃̄[ p ∶ Pt positive-carrier ] (fst p ∈ˢ d) ∧̃ (fst u ≈ˢ fst (Completion.principal (fst p))))
    image-spec d u = Ω♯≡
      (λ member → map¬¬ (λ { (p , hd , hp , graph) → (p , hp) , hd ,
        realize (fst u) (fst (Completion.principal p)) (Completion.principal-only p (fst u) graph) })
        (snd (subst ⟨_⟩♯ (℩-spec (separate Algebra.completion (imageFormula d)) (fst u)) member)))
      (λ values → subst ⟨_⟩♯ (sym (℩-spec (separate Algebra.completion (imageFormula d)) (fst u)))
        (snd u , map¬¬ (λ { (p , hd , equal) → fst p , hd , snd p ,
          subst (λ v → ⟨ (fst p ∷ v ∷ []) ⊨ Completion.graphFormula ⟩♯)
            (sym (reflect (fst u) (fst (Completion.principal (fst p))) equal))
            (Completion.principal-total (fst p)) }) values))

    recover : (b : Pt Algebra.completion)
      → CodedComplete.supᴮ Algebra.complete (image (below b)) (image-sub (below b) (below-sub b)) ≡ b
    recover b = Algebra.≤-antisym supremum b down up
      where
      supremum = CodedComplete.supᴮ Algebra.complete (image (below b)) (image-sub (below b) (below-sub b))
      down : ⟨ supremum ≤ᴮ b ⟩♯
      down = CodedComplete.sup-lub Algebra.complete (image (below b)) (image-sub (below b) (below-sub b)) b
        (λ u member → rec¬¬ (u ≤ᴮ b)
          (λ { (p , hp , equal) → subst (λ v → ⟨ v ≤ᴮ b ⟩♯)
            (sym (Pt≡ {a = Algebra.completion} {u = u} {v = Completion.principal (fst p)} (reflect (fst u) (fst (Completion.principal (fst p))) equal)))
            (subst ⟨_⟩♯ (below-spec b p) hp) })
          (subst ⟨_⟩♯ (image-spec (below b) u) member))
      up : ⟨ b ≤ᴮ supremum ⟩♯
      up r member = CodedComplete.sup-ub Algebra.complete (image (below b))
        (image-sub (below b) (below-sub b)) (Completion.principal r)
        (subst ⟨_⟩♯ (sym (image-spec (below b) (Completion.principal r)))
          ∣ p , subst ⟨_⟩♯ (sym (below-spec b p))
            (subst ⟨_⟩♯ (sym (Completion.principal-bound r hp b)) member) , realize (fst (Completion.principal r)) (fst (Completion.principal r)) refl ∣¬¬)
        r (Completion.principal-self r hp)
        where
        hp = Algebra.positive-member b r member
        p : Pt positive-carrier
        p = r , subst ⟨_⟩♯ (sym (positive-reading r)) hp

    embedding : Source.Embedding Algebra.completion lattice complete
    embedding = record
      { i = λ p → Completion.principal (fst p)
      ; i-mono = λ {p} {q} edge → Completion.principal-monotone (fst q) (fst p) (positive q) (positive p) edge
      ; i-pos = λ p → Completion.principal-nonzero (fst p) (positive p)
      ; i-compat→ = λ p q common → Completion.compatible-meet (fst p) (fst q) (positive p) (positive q)
          (map¬¬ (λ { (r , first , second) → fst r ,
            (fst (positive r) , snd (positive r) , first) , (fst (positive r) , snd (positive r) , second) }) common)
      ; i-compat← = λ p q nonzero → map¬¬ (λ { (r , first , second) →
          (r , subst ⟨_⟩♯ (sym (positive-reading r)) (fst first , fst (snd first))) ,
          snd (snd first) , snd (snd second) })
          (subst ⟨_⟩♯ (Classical.compatibility-reading (fst p) (fst q) (positive p) (positive q)) nonzero)
      ; below = below
      ; below-sub = below-sub
      ; below-spec = below-spec
      ; iImage = image
      ; iImage-sub = image-sub
      ; iImage-spec = image-spec
      ; recover = recover
      }

    nontrivial : Certificates.Nontrivial Algebra.completion lattice
    nontrivial equal = rec¬¬ ⊥̃
      (λ { (p , hp) → Completion.principal-nonzero p hp
        (Algebra.≤-antisym (Completion.principal p) Algebra.bottom
          (subst (λ v → ⟨ Completion.principal p ≤ᴮ v ⟩♯) (sym equal)
            (Lattice.⊤-greatest Algebra.lattice (Completion.principal p)))
          (Lattice.⊥-least Algebra.lattice (Completion.principal p))) }) inhabited

    certificate : Source.CertifiedCompletion
    certificate = record
      { B = Algebra.completion
      ; lattice = lattice
      ; boolean = boolean
      ; complete = complete
      ; nontrivial = nontrivial
      ; embedding = embedding
      }

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPower; hasSeparation )
  open WithOperations (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
    Sets.extensional Sets.hasSeparation Sets.hasPower public
