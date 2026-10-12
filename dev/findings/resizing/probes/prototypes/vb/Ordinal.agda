{-# OPTIONS --cubical --safe #-}
-- von Neumann ordinals in V𝔅: ranks are ordinals, trichotomy holds
-- (proved classically inside 𝔅, by stability of null propositions), and
-- every ¬¬-inhabited null class of ordinals has a least element as data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Functions.Logic using (isProp⟨⟩)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)

open import Null
open import VB
open import VBExt
open import Resizing
open import Logic

module Ordinal {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where

open import Constructions Ωr
open import Recursion Ωr
open Codes Ωr using (rsz)
open WithResizing rsz using (null→stable; extract)

private
  V = V𝔅 ℓ

  -- classical reasoning towards a null goal
  byContra : (Q : TV ℓ) → (¬ T Q → ⊥) → T Q
  byContra Q = null→stable (fst Q) (snd Q)

------------------------------------------------------------------------

isTransᶜ : V → TV ℓ
isTransᶜ x = ∀ᶜ λ y → ∀ᶜ λ z → (z ∈ y) ⇒ᶜ (y ∈ x) ⇒ᶜ (z ∈ x)

isOrdᶜ : V → TV ℓ
isOrdᶜ x = isTransᶜ x ∧ᶜ (∀ᶜ λ y → (y ∈ x) ⇒ᶜ isTransᶜ y)

isOrd : V → Type (ℓ-suc ℓ)
isOrd x = T (isOrdᶜ x)

ord∈ : (α y : V) → isOrd α → y ∈ₜ α → isOrd y
ord∈ α y (tα , mα) m = mα y m , λ z z∈y → mα z (tα y z z∈y m)

rank-ord : ∀ v → isOrd (rank v)
rank-ord = ∈-indᶜ (λ v → isOrdᶜ (rank v)) λ v ih →
  (λ z w w∈z z∈r → recᶜ (fst (w ∈ rank v)) (snd (w ∈ rank v))
     (λ (y , yv , zs) → recᶜ (fst (w ∈ rank v)) (snd (w ∈ rank v))
        (λ { (inl z∈ry) → back {v} {w} y yv (fst (ih y yv) z w w∈z z∈ry)
           ; (inr z≡ry) → back {v} {w} y yv (subst (w ∈ₜ_) z≡ry w∈z) })
        (succ→ zs))
     (TRec.R→ succ {v} {z} z∈r)) ,
  (λ z z∈r → recᶜ (fst (isTransᶜ z)) (snd (isTransᶜ z))
     (λ (y , yv , zs) → recᶜ (fst (isTransᶜ z)) (snd (isTransᶜ z))
        (λ { (inl z∈ry) → snd (ih y yv) z z∈ry
           ; (inr z≡ry) → subst (λ u → T (isTransᶜ u)) (sym z≡ry) (fst (ih y yv)) })
        (succ→ zs))
     (TRec.R→ succ {v} {z} z∈r))
  where
  back : {v w : V} (y : V) → y ∈ₜ v → w ∈ₜ rank y → w ∈ₜ rank v
  back {v} {w} y yv w∈ry = TRec.R← succ {v} {w} ∣ y , yv , succ← ∣ inl w∈ry ∣ᶜ ∣ᶜ

------------------------------------------------------------------------
-- Trichotomy.

Triᶜ : V → V → TV ℓ
Triᶜ α β = (α ∈ β) ∨ᶜ ((α ≈ᶜ β) ∨ᶜ (β ∈ α))

private
  tri-step : (α β : V) → isOrd α → isOrd β
           → (∀ α' → α' ∈ₜ α → ∀ β' → isOrd α' → isOrd β' → T (Triᶜ α' β'))
           → (∀ β' → β' ∈ₜ β → isOrd β' → T (Triᶜ α β'))
           → T (Triᶜ α β)
  tri-step α β oα oβ ihα ihβ = byContra (Triᶜ α β) λ ¬tri →
    let n∈ : ¬ (α ∈ₜ β)
        n∈ a = ¬tri ∣ inl a ∣ᶜ
        n≡ : ¬ (α ≡ β)
        n≡ e = ¬tri ∣ inr ∣ inl e ∣ᶜ ∣ᶜ
        n∋ : ¬ (β ∈ₜ α)
        n∋ b = ¬tri ∣ inr ∣ inr b ∣ᶜ ∣ᶜ
        sub : ∀ z → z ∈ₜ α → z ∈ₜ β
        sub z zα = recᶜ (fst (z ∈ β)) (snd (z ∈ β))
          (λ { (inl zβ) → zβ
             ; (inr t) → recᶜ (fst (z ∈ β)) (snd (z ∈ β))
                 (λ { (inl z≡β) → ⊥.rec (n∋ (subst (_∈ₜ α) z≡β zα))
                    ; (inr βz) → ⊥.rec (n∋ (fst oα z β βz zα)) }) t })
          (ihα z zα β (ord∈ α z oα zα) oβ)
        sup : ∀ z → z ∈ₜ β → z ∈ₜ α
        sup z zβ = recᶜ (fst (z ∈ α)) (snd (z ∈ α))
          (λ { (inl αz) → ⊥.rec (n∈ (fst oβ z α αz zβ))
             ; (inr t) → recᶜ (fst (z ∈ α)) (snd (z ∈ α))
                 (λ { (inl α≡z) → ⊥.rec (n∈ (subst (_∈ₜ β) (sym α≡z) zβ))
                    ; (inr zα) → zα }) t })
          (ihβ z zβ (ord∈ β z oβ zβ))
    in n≡ (extensionality α β sub sup)

tri : (α β : V) → isOrd α → isOrd β → T (Triᶜ α β)
tri = ∈-indᶜ (λ α → ∀ᶜ λ β → isOrdᶜ α ⇒ᶜ isOrdᶜ β ⇒ᶜ Triᶜ α β) λ α ihα →
  ∈-indᶜ (λ β → isOrdᶜ α ⇒ᶜ isOrdᶜ β ⇒ᶜ Triᶜ α β) λ β ihβ oα oβ →
    tri-step α β oα oβ (λ α' m β' → ihα α' m β') (λ β' m oβ' → ihβ β' m oα oβ')

------------------------------------------------------------------------
-- Least ordinal in a null class: the LEM-free replacement of hostLeastOf.

module LeastOrd (S : V → TV ℓ) where

  S' : V → TV ℓ
  S' x = isOrdᶜ x ∧ᶜ S x

  Minimalᶜ : V → TV ℓ
  Minimalᶜ x = S' x ∧ᶜ (∀ᶜ λ y → (y ∈ x) ⇒ᶜ ((T (S' y) → ⊥) , isPropΠ λ _ → ⊥.isProp⊥) , null¬ _)

  ¬¬minimal : ¬¬ (Σ[ x ∈ V ] T (S' x)) → ¬¬ (Σ[ x ∈ V ] T (Minimalᶜ x))
  ¬¬minimal nn noMin = nn λ (x , sx) → none x sx
    where
    none : ∀ x → ¬ T (S' x)
    none = ∈-ind (λ x → (¬ T (S' x)) , isPropΠ λ _ → ⊥.isProp⊥) (λ x → null¬ _)
      λ x ih sx → noMin (x , sx , ih)

  uniq : ∀ x y → T (Minimalᶜ x) → T (Minimalᶜ y) → x ≡ y
  uniq x y mx my = recᶜ ((x ≡ y) , trunc x y) (isNull≡ x y)
    (λ { (inl xy) → ⊥.rec (snd my x xy (fst mx))
       ; (inr t) → recᶜ ((x ≡ y) , trunc x y) (isNull≡ x y)
           (λ { (inl e) → e ; (inr yx) → ⊥.rec (snd mx y yx (fst my)) }) t })
    (tri x y (fst (fst mx)) (fst (fst my)))

  least : ¬¬ (Σ[ x ∈ V ] T (S' x)) → Σ[ x ∈ V ] T (Minimalᶜ x)
  least nn = extract (λ x → fst (Minimalᶜ x)) (λ x → snd (Minimalᶜ x)) uniq (¬¬minimal nn)
