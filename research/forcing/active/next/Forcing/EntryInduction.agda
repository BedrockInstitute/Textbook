{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.EntryInduction {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _∧̇_; _⇒̇_; ⊥̇; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.Manipulation.Renaming using ( renameFo )
open import Forcing.Coding 𝒮 using ( Entry )
import FOL.Manipulation.Renaming
open import Forcing.ClassicalSheaf using ( stable♯ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )
private module Renaming = FOL.Manipulation.Renaming.Sat 𝒮 id using ( ⊨-rename )

memberIndex : Fin 1 → Fin 2
memberIndex zero = zero

memberFormula : Formula S 1 → Formula S 1
memberFormula φ = ∀̇∈ (var zero) (renameFo memberIndex φ)

member-reading : (φ : Formula S 1) (t : S)
  → ((t ∷ []) ⊨ memberFormula φ) ≡ (∀̃[ a ∶ S ] (a ∈ˢ t) ⇒̃ ((a ∷ []) ⊨ φ))
member-reading φ t = cong (λ P → ∀̃[ a ∶ S ] (a ∈ˢ t) ⇒̃ P a)
  (funExt (λ a → Renaming.⊨-rename memberIndex φ (a ∷ t ∷ []) (a ∷ []) (λ { zero → refl })))

inductionSentence : Formula S 1 → Formula S zero
inductionSentence φ = (∀̇ (memberFormula φ ⇒̇ φ)) ⇒̇ (∀̇ φ)

MembershipInduction : Type (ℓ-suc ℓ)
MembershipInduction = (φ : Formula S 1)
  → ((t : S) → ((a : S) → ⟨ a ∈ˢ t ⟩♯ → ⟨ (a ∷ []) ⊨ φ ⟩♯) → ⟨ (t ∷ []) ⊨ φ ⟩♯)
  → (t : S) → ⟨ (t ∷ []) ⊨ φ ⟩♯

module WithInduction (induction : MembershipInduction) where

  private
    strengthened : Formula S 1 → Formula S 1
    strengthened φ = φ ∧̇ (memberFormula φ ∧̇ memberFormula (memberFormula φ))

    strengthened-reading : (φ : Formula S 1) (t : S)
      → ((t ∷ []) ⊨ strengthened φ) ≡ (((t ∷ []) ⊨ φ)
        ∧̃ ((∀̃[ a ∶ S ] (a ∈ˢ t) ⇒̃ ((a ∷ []) ⊨ φ))
        ∧̃ (∀̃[ a ∶ S ] (a ∈ˢ t) ⇒̃ (∀̃[ b ∶ S ] (b ∈ˢ a) ⇒̃ ((b ∷ []) ⊨ φ)))))
    strengthened-reading φ t = cong (((t ∷ []) ⊨ φ) ∧̃_)
      (cong₂ _∧̃_ (member-reading φ t)
        (member-reading (memberFormula φ) t ∙ cong
          (λ P → ∀̃[ a ∶ S ] (a ∈ˢ t) ⇒̃ P a) (funExt (member-reading φ))))

  entry-induction : (φ : Formula S 1)
    → ((t : S) → ((a b : S) → ⟨ Entry a b t ⟩♯ → ⟨ (a ∷ []) ⊨ φ ⟩♯) → ⟨ (t ∷ []) ⊨ φ ⟩♯)
    → (t : S) → ⟨ (t ∷ []) ⊨ φ ⟩♯
  entry-induction φ step t = fst (subst ⟨_⟩♯ (strengthened-reading φ t) (all t))
    where
    all : (t : S) → ⟨ (t ∷ []) ⊨ strengthened φ ⟩♯
    all = induction (strengthened φ) (λ t ih → subst ⟨_⟩♯ (sym (strengthened-reading φ t))
      (step t (λ a b → recΩ ((a ∷ []) ⊨ φ)
        (λ { (q , hq , pair) → recΩ ((a ∷ []) ⊨ φ)
          (λ { (w , hw , singleton) → snd (snd
            (subst ⟨_⟩♯ (strengthened-reading φ q) (ih q hq))) w hw a (fst singleton) }) (fst pair) })) ,
      (λ a ha → fst (subst ⟨_⟩♯ (strengthened-reading φ a) (ih a ha))) ,
      (λ a ha b hb → fst (snd (subst ⟨_⟩♯ (strengthened-reading φ a) (ih a ha))) b hb)))

  EntryMinimum : S → S → Ω♯⁺ ℓ
  EntryMinimum D t = (t ∈ˢ D) ∧̃ (∀̃[ a ∶ S ] ∀̃[ b ∶ S ] Entry a b t ⇒̃ ((a ∈ˢ D) ⇒̃ ⊥̃))

  entry-minimum : (nr : NullResizing ℓ) (D : S) → ⟨ ∃̃[ t ∶ S ] t ∈ˢ D ⟩♯
    → ⟨ ∃̃[ t ∶ S ] EntryMinimum D t ⟩♯
  entry-minimum nr D nonempty = stable♯ nr (∃̃[ t ∶ S ] EntryMinimum D t) λ absent →
    ⊥*-rec (recΩ ⊥̃ (λ { (t , ht) → none absent t ht }) nonempty)
    where
    φ : Formula S 1
    φ = (var zero ∈̇ con D) ⇒̇ ⊥̇

    none : (⟨ ∃̃[ t ∶ S ] EntryMinimum D t ⟩♯ → ⊥₀) → (t : S) → ⟨ t ∈ˢ D ⟩♯ → ⟨ ⊥̃ ⟩♯
    none absent = entry-induction φ (λ t ih ht → ⊥₀-rec (absent ∣ t , ht , ih ∣♯))
