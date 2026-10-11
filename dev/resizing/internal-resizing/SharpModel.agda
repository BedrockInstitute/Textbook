{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe F3 (positive).  V♯ ⊨ ZF from the split assumption
--     isEssSmall Ω₀   (Ω¬¬-resizing at ℓ)   and   NR  (null resizing ℓ+1 → ℓ),
-- equivalently from ΩResizing♯ ℓ = "Ω♯ ℓ is ℓ-small" (SharpResizing), which the
-- book's ΩResizing (ℓ-suc ℓ) ℓ implies.  The statement proved is the book's
-- own FOL.ZFModel.isZFModel for the book's structure 𝒮ᵥ; only the assumption
-- changes.  NR enters through `separate` alone.

open import Base.Prelude

module SharpModel {ℓ : Level} where

open import Base.Impredicativity using ( ΩResizing )
open import Base.DoubleNegationSheaf using ( isNull; Ω♯; ⟨_⟩♯; hProp♯≡; map♯; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Semantics
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; sett; 𝒮ᵥ; extensionalV; foundationV )
open import LocallySmall {ℓ} using ( Ω₀ )
open import BoolSheaf {ℓ} using ( isEssSmall )
open import InternalResizing {ℓ} using ( NR )
open import SharpResizing {ℓ} using ( ΩResizing♯; Ωr→Ω♯r; Ω♯r→NR; Ω♯r→essSmallΩ₀ )
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
module Model = FOL.ZFModel 𝒮ᵥ
open Model using ( SetOf; setOf-unique; isZFModel; _⊆ˢ_ )
open FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
open At S id using ( _⊨_ )

realize : (Q : S → Ω♯ ℓ) (b : S)
        → ((x : S) → x ∈ᵗ b → ⟨ Q x ⟩♯) → ((x : S) → ⟨ Q x ⟩♯ → x ∈ᵗ b)
        → isContr (SetOf Q)
realize Q b to from = setOf-unique extensionalV Q (b , λ x → hProp♯≡ (to x) (from x))

module VModel (Ω₀r : isEssSmall Ω₀) (nr : NR) where
  open import SharpPresentation {ℓ} Ω₀r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
  open import SharpConstructions {ℓ} Ω₀r
    using ( ∅; ∅-empty; ⁅_,_⁆; pair→; pair←; ⋃_; ⋃→; ⋃←
          ; separate; separate→; separate←; 𝒫V; power→; power←
          ; #_; ∈sucV→; ∈sucV←; ω; ω→; ω← )

  emptyZ : isContr (SetOf (λ _ → ⊥̃))
  emptyZ = realize _ ∅ (λ x m → ⊥₀-rec (∅-empty x m)) λ x ()

  pairZ : (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) ∨̃ (x ≈ˢ b)))
  pairZ a b = realize _ ⁅ a , b ⁆ (λ x → pair→) (λ x → pair←)

  unionZ : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)))
  unionZ a = realize _ (⋃ a) (λ x → ⋃→) (λ x → ⋃←)

  powerZ : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))
  powerZ a = realize _ (𝒫V a) (λ x → power→) (λ x → power←)

  separationZ : (a : S) (φ : Formula S 1)
              → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
  separationZ a φ = realize _ (separate nr a P nP)
    (λ x → separate→ nr a P nP) (λ x h → separate← nr a P nP (h .fst) (h .snd))
    where
    P : S → hProp (ℓ-suc ℓ)
    P x = ((x ∷ []) ⊨ φ) .fst
    nP : (x : S) → isNull ℓ (P x)
    nP x = ((x ∷ []) ⊨ φ) .snd

  module _ (a : S) (φ : Formula S 2)
           (fc : (x : S) → x ∈ᵗ a → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯)) where
    private
      F : ⟪ a ⟫ → S
      F m = fc (⟪ a ⟫↪ m) (member a m) .fst .fst
      image : S
      image = sett ⟪ a ⟫ F
      Witness : S → Type (ℓ-suc ℓ)
      Witness y = Σ[ x ∶ S ] (x ∈ᵗ a) × ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯
      out : (y : S) → Σ[ m ∶ ⟪ a ⟫ ] F m ≡ y → Witness y
      out y u = ⟪ a ⟫↪ (u .fst) , member a (u .fst)
              , subst (λ v → ⟨ (v ∷ ⟪ a ⟫↪ (u .fst) ∷ []) ⊨ φ ⟩♯) (u .snd)
                      (fc (⟪ a ⟫↪ (u .fst)) (member a (u .fst)) .fst .snd)
      inn : (y : S) → Witness y → Σ[ m ∶ ⟪ a ⟫ ] F m ≡ y
      inn y w = m , cong (λ p → p .fst) (fc (⟪ a ⟫↪ m) (member a m) .snd (y , hφ))
        where
        m : ⟪ a ⟫
        m = ∈-asFiber (w .snd .fst) .fst
        hφ : ⟨ (y ∷ ⟪ a ⟫↪ m ∷ []) ⊨ φ ⟩♯
        hφ = subst (λ v → ⟨ (y ∷ v ∷ []) ⊨ φ ⟩♯) (sym (∈-asFiber (w .snd .fst) .snd))
                   (w .snd .snd)
    replacementZ : isContr (SetOf (λ y → ∃̃[ x ∶ S ] (x ∈ˢ a) ∧̃ ((y ∷ x ∷ []) ⊨ φ)))
    replacementZ = realize _ image (λ y → map♯ (out y)) (λ y → map♯ (inn y))

  infinityZ : isContr (SetOf (λ x → ∃̃[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] x ≈ˢ # (lower n)))
  infinityZ = realize _ ω
    (λ x m → map♯ (λ u → lift (u .fst) , u .snd) (ω→ m))
    (λ x t → ω← (map♯ (λ u → lower (u .fst) , u .snd) t))

  V⊨ZF : isZFModel
  V⊨ZF = record
    { extensional    = extensionalV
    ; foundation     = foundationV
    ; hasEmpty       = emptyZ
    ; hasPair        = pairZ
    ; hasUnion       = unionZ
    ; hasSeparation  = separationZ
    ; hasReplacement = replacementZ
    ; hasPower       = powerZ
    ; numeral        = #_
    ; numeral-zero   = ∅-empty
    ; numeral-suc    = λ n z → ∈sucV→ , ∈sucV←
    ; hasInfinity    = infinityZ }

-- the split assumption
V⊨ZF-split : isEssSmall Ω₀ → NR → isZFModel
V⊨ZF-split Ω₀r nr = VModel.V⊨ZF Ω₀r nr

-- the single sheaf assumption
V⊨ZF♯ : ΩResizing♯ → isZFModel
V⊨ZF♯ Ω♯r = V⊨ZF-split (Ω♯r→essSmallΩ₀ Ω♯r) (Ω♯r→NR Ω♯r)

-- and the book's assumption, through Ωr→Ω♯r
V⊨ZF-fromΩr : ΩResizing (ℓ-suc ℓ) ℓ → isZFModel
V⊨ZF-fromΩr Ωr = V⊨ZF♯ (Ωr→Ω♯r Ωr)
