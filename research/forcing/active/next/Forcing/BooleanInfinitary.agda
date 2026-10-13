{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )
import Forcing.BooleanAlgebra
import Forcing.BooleanImplication

module Forcing.BooleanInfinitary
  {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ)))
  (extensional : {a b : ZFStructure.S 𝒮}
    → ((x : ZFStructure.S 𝒮) → ZFStructure._∈ˢ_ 𝒮 x a ≡ ZFStructure._∈ˢ_ 𝒮 x b)
    → a ≡ b)
  (B : ZFStructure.S 𝒮)
  (L : Forcing.BooleanAlgebra.Lattice 𝒮 B)
  (Cm : Forcing.BooleanAlgebra.Complement 𝒮 B L)
  (Kc : Forcing.BooleanAlgebra.CodedComplete 𝒮 B L)
  where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Stable using ( ⊥̃ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

open Forcing.BooleanAlgebra 𝒮
  using ( Pt; isSetPt; Pt≡; _≤ᴮ_; ≤ᴮ-refl; ⊆ˢ-trans
        ; Lattice; Complement; CodedComplete )

open Forcing.BooleanImplication 𝒮 extensional B L Cm public
open CodedComplete Kc public

sup-mono : (X Y : S) (hX : ⟨ X ⊆ˢ B ⟩♯) (hY : ⟨ Y ⊆ˢ B ⟩♯)
         → ⟨ X ⊆ˢ Y ⟩♯ → ⟨ supᴮ X hX ≤ᴮ supᴮ Y hY ⟩♯
sup-mono X Y hX hY sub =
  sup-lub X hX (supᴮ Y hY) (λ u hu → sup-ub Y hY u (sub (fst u) hu))

inf-mono : (X Y : S) (hX : ⟨ X ⊆ˢ B ⟩♯) (hY : ⟨ Y ⊆ˢ B ⟩♯)
         → ⟨ X ⊆ˢ Y ⟩♯ → ⟨ infᴮ Y hY ≤ᴮ infᴮ X hX ⟩♯
inf-mono X Y hX hY sub =
  inf-glb X hX (infᴮ Y hY) (λ u hu → inf-lb Y hY u (sub (fst u) hu))

sup-cong : (X Y : S) (hX : ⟨ X ⊆ˢ B ⟩♯) (hY : ⟨ Y ⊆ˢ B ⟩♯)
         → ((b : S) → (b ∈ˢ X) ≡ (b ∈ˢ Y)) → supᴮ X hX ≡ supᴮ Y hY
sup-cong X Y hX hY e =
  ≤ᴮ-antisym (sup-mono X Y hX hY (λ x h → subst ⟨_⟩♯ (e x) h))
             (sup-mono Y X hY hX (λ x h → subst ⟨_⟩♯ (sym (e x)) h))

inf-cong : (X Y : S) (hX : ⟨ X ⊆ˢ B ⟩♯) (hY : ⟨ Y ⊆ˢ B ⟩♯)
         → ((b : S) → (b ∈ˢ X) ≡ (b ∈ˢ Y)) → infᴮ X hX ≡ infᴮ Y hY
inf-cong X Y hX hY e =
  ≤ᴮ-antisym (inf-mono Y X hY hX (λ x h → subst ⟨_⟩♯ (sym (e x)) h))
             (inf-mono X Y hX hY (λ x h → subst ⟨_⟩♯ (e x) h))

sup-irr : (X : S) (h h' : ⟨ X ⊆ˢ B ⟩♯) → supᴮ X h ≡ supᴮ X h'
sup-irr X h h' = sup-cong X X h h' (λ b → refl)

inf-irr : (X : S) (h h' : ⟨ X ⊆ˢ B ⟩♯) → infᴮ X h ≡ infᴮ X h'
inf-irr X h h' = inf-cong X X h h' (λ b → refl)

sup-empty : (X : S) (hX : ⟨ X ⊆ˢ B ⟩♯)
          → ((b : S) → ⟨ b ∈ˢ X ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) → supᴮ X hX ≡ ⊥ᴮ
sup-empty X hX e =
  ≤ᴮ-antisym (sup-lub X hX ⊥ᴮ (λ u hu → ⊥*-rec (e (fst u) hu)))
             (⊥-least (supᴮ X hX))

inf-empty : (X : S) (hX : ⟨ X ⊆ˢ B ⟩♯)
          → ((b : S) → ⟨ b ∈ˢ X ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) → infᴮ X hX ≡ ⊤ᴮ
inf-empty X hX e =
  ≤ᴮ-antisym (⊤-greatest (infᴮ X hX))
             (inf-glb X hX ⊤ᴮ (λ u hu → ⊥*-rec (e (fst u) hu)))

sup-residual : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (a v : Pt B)
             → ((u : Pt B) → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ (a ⊓ᴮ u) ≤ᴮ v ⟩♯)
             → ⟨ (a ⊓ᴮ supᴮ X h) ≤ᴮ v ⟩♯
sup-residual X h a v f =
  subst (λ z → ⟨ z ≤ᴮ v ⟩♯) (∧̃-comm (supᴮ X h) a)
    (⇒̃ᴮ-uncurry (supᴮ X h) a v
      (sup-lub X h (a ⇒̃ᴮ v)
        (λ u hu → ⇒̃ᴮ-curry u a v
                    (subst (λ z → ⟨ z ≤ᴮ v ⟩♯) (∧̃-comm a u) (f u hu)))))

sup-residual-⇒ : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (a v : Pt B)
               → ((u : Pt B) → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ a ≤ᴮ (u ⇒̃ᴮ v) ⟩♯)
               → ⟨ a ≤ᴮ (supᴮ X h ⇒̃ᴮ v) ⟩♯
sup-residual-⇒ X h a v f =
  ⇒̃ᴮ-curry a (supᴮ X h) v
    (sup-residual X h a v (λ u hu → ⇒̃ᴮ-uncurry a u v (f u hu)))

inf-residual : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (a v : Pt B)
             → ((u : Pt B) → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ a ≤ᴮ (v ⇒̃ᴮ u) ⟩♯)
             → ⟨ a ≤ᴮ (v ⇒̃ᴮ infᴮ X h) ⟩♯
inf-residual X h a v f =
  ⇒̃ᴮ-curry a v (infᴮ X h)
    (inf-glb X h (a ⊓ᴮ v) (λ u hu → ⇒̃ᴮ-uncurry a v u (f u hu)))

inf-residual-witnessed : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (a v w : Pt B)
                       → ⟨ fst w ∈ˢ X ⟩♯
                       → ((u : Pt B) → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ a ≤ᴮ (u ⇒̃ᴮ v) ⟩♯)
                       → ⟨ a ≤ᴮ (infᴮ X h ⇒̃ᴮ v) ⟩♯
inf-residual-witnessed X h a v w hw f =
  ⊆ˢ-trans (f w hw) (⇒̃ᴮ-antitoneˡ w (infᴮ X h) v (inf-lb X h w hw))

inf-below : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (u v : Pt B)
          → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ u ≤ᴮ v ⟩♯ → ⟨ infᴮ X h ≤ᴮ v ⟩♯
inf-below X h u v hu k = ⊆ˢ-trans (inf-lb X h u hu) k

sup-above : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (u v : Pt B)
          → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ v ≤ᴮ u ⟩♯ → ⟨ v ≤ᴮ supᴮ X h ⟩♯
sup-above X h u v hu k = ⊆ˢ-trans k (sup-ub X h u hu)

ArchInfResidual : Type (ℓ-suc ℓ)
ArchInfResidual = (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (a v : Pt B)
                → ((u : Pt B) → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ a ≤ᴮ (u ⇒̃ᴮ v) ⟩♯)
                → ⟨ a ≤ᴮ (infᴮ X h ⇒̃ᴮ v) ⟩♯

arch-collapses : ArchInfResidual
               → (X : S) (h : ⟨ X ⊆ˢ B ⟩♯)
               → ((b : S) → ⟨ b ∈ˢ X ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯)
               → (a v : Pt B) → ⟨ a ≤ᴮ v ⟩♯
arch-collapses ir X h e a v =
  subst (λ z → ⟨ a ≤ᴮ z ⟩♯)
        (cong (_⇒̃ᴮ v) (inf-empty X h e) ∙ ⇒̃ᴮ-⊤ˡ v)
        (ir X h a v (λ u hu → ⊥*-rec (e (fst u) hu)))

arch-inf-residual-degenerate : ArchInfResidual
                             → (X : S) (h : ⟨ X ⊆ˢ B ⟩♯)
                             → ((b : S) → ⟨ b ∈ˢ X ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯)
                             → ⊥ᴮ ≡ ⊤ᴮ
arch-inf-residual-degenerate ir X h e =
  sym (≤⊥→≡⊥ ⊤ᴮ (arch-collapses ir X h e ⊤ᴮ ⊥ᴮ))
