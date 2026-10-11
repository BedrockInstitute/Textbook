{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )
import Forcing.BooleanAlgebra

module Forcing.BooleanImplication
  {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ))
  (extensional : {a b : ZFStructure.S 𝒮}
    → ((x : ZFStructure.S 𝒮) → ZFStructure._∈ˢ_ 𝒮 x a ≡ ZFStructure._∈ˢ_ 𝒮 x b)
    → a ≡ b)
  (B : ZFStructure.S 𝒮)
  (L : Forcing.BooleanAlgebra.Lattice 𝒮 B)
  (Cm : Forcing.BooleanAlgebra.Complement 𝒮 B L)
  where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; module Connectives )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

open Forcing.BooleanAlgebra 𝒮
  using ( Pt; isSetPt; Pt≡; _≤ᴮ_; ≤ᴮ-refl; ⊆ˢ-trans
        ; Lattice; Complement; CodedComplete )

open Lattice L public
open Complement Cm public

≤ᴮ-antisym : {a : S} {u v : Pt a} → ⟨ u ≤ᴮ v ⟩♯ → ⟨ v ≤ᴮ u ⟩♯ → u ≡ v
≤ᴮ-antisym h k = Pt≡ (extensional (λ x → Ω♯⁺≡ (h x) (k x)))

∧̃-idem : (u : Pt B) → (u ⊓ᴮ u) ≡ u
∧̃-idem u = ≤ᴮ-antisym (∧̃-lb₁ u u) (∧̃-glb u u u (≤ᴮ-refl u) (≤ᴮ-refl u))

∧̃-comm : (u v : Pt B) → (u ⊓ᴮ v) ≡ (v ⊓ᴮ u)
∧̃-comm u v =
  ≤ᴮ-antisym (∧̃-glb v u (u ⊓ᴮ v) (∧̃-lb₂ u v) (∧̃-lb₁ u v))
             (∧̃-glb u v (v ⊓ᴮ u) (∧̃-lb₂ v u) (∧̃-lb₁ v u))

∨̃-comm : (u v : Pt B) → (u ⊔ᴮ v) ≡ (v ⊔ᴮ u)
∨̃-comm u v =
  ≤ᴮ-antisym (∨̃-lub u v (v ⊔ᴮ u) (∨̃-ub₂ v u) (∨̃-ub₁ v u))
             (∨̃-lub v u (u ⊔ᴮ v) (∨̃-ub₂ u v) (∨̃-ub₁ u v))

∧̃-⊤ : (u : Pt B) → (u ⊓ᴮ ⊤ᴮ) ≡ u
∧̃-⊤ u = ≤ᴮ-antisym (∧̃-lb₁ u ⊤ᴮ) (∧̃-glb u ⊤ᴮ u (≤ᴮ-refl u) (⊤-greatest u))

∧̃-⊥ : (u : Pt B) → (u ⊓ᴮ ⊥ᴮ) ≡ ⊥ᴮ
∧̃-⊥ u = ≤ᴮ-antisym (∧̃-lb₂ u ⊥ᴮ) (⊥-least (u ⊓ᴮ ⊥ᴮ))

∨̃-⊥ : (u : Pt B) → (u ⊔ᴮ ⊥ᴮ) ≡ u
∨̃-⊥ u = ≤ᴮ-antisym (∨̃-lub u ⊥ᴮ u (≤ᴮ-refl u) (⊥-least u)) (∨̃-ub₁ u ⊥ᴮ)

∨̃-⊥ˡ : (u : Pt B) → (⊥ᴮ ⊔ᴮ u) ≡ u
∨̃-⊥ˡ u = ≤ᴮ-antisym (∨̃-lub ⊥ᴮ u u (⊥-least u) (≤ᴮ-refl u)) (∨̃-ub₂ ⊥ᴮ u)

∨̃-⊤ : (u : Pt B) → (u ⊔ᴮ ⊤ᴮ) ≡ ⊤ᴮ
∨̃-⊤ u = ≤ᴮ-antisym (∨̃-lub u ⊤ᴮ ⊤ᴮ (⊤-greatest u) (≤ᴮ-refl ⊤ᴮ)) (∨̃-ub₂ u ⊤ᴮ)

≤→∧̃ : (u v : Pt B) → ⟨ u ≤ᴮ v ⟩♯ → (u ⊓ᴮ v) ≡ u
≤→∧̃ u v h = ≤ᴮ-antisym (∧̃-lb₁ u v) (∧̃-glb u v u (≤ᴮ-refl u) h)

∧̃→≤ : (u v : Pt B) → (u ⊓ᴮ v) ≡ u → ⟨ u ≤ᴮ v ⟩♯
∧̃→≤ u v p = subst (λ z → ⟨ z ≤ᴮ v ⟩♯) p (∧̃-lb₂ u v)

≤⊥→≡⊥ : (u : Pt B) → ⟨ u ≤ᴮ ⊥ᴮ ⟩♯ → u ≡ ⊥ᴮ
≤⊥→≡⊥ u h = ≤ᴮ-antisym h (⊥-least u)

⊓ᴮ-mono : (u u' v v' : Pt B) → ⟨ u ≤ᴮ u' ⟩♯ → ⟨ v ≤ᴮ v' ⟩♯
        → ⟨ (u ⊓ᴮ v) ≤ᴮ (u' ⊓ᴮ v') ⟩♯
⊓ᴮ-mono u u' v v' h k =
  ∧̃-glb u' v' (u ⊓ᴮ v) (⊆ˢ-trans (∧̃-lb₁ u v) h) (⊆ˢ-trans (∧̃-lb₂ u v) k)

⊔ᴮ-mono : (u u' v v' : Pt B) → ⟨ u ≤ᴮ u' ⟩♯ → ⟨ v ≤ᴮ v' ⟩♯
        → ⟨ (u ⊔ᴮ v) ≤ᴮ (u' ⊔ᴮ v') ⟩♯
⊔ᴮ-mono u u' v v' h k =
  ∨̃-lub u v (u' ⊔ᴮ v') (⊆ˢ-trans h (∨̃-ub₁ u' v')) (⊆ˢ-trans k (∨̃-ub₂ u' v'))

≤-as-⊥ : (u v : Pt B) → ⟨ u ≤ᴮ v ⟩♯ → (u ⊓ᴮ (¬ᴮ v)) ≡ ⊥ᴮ
≤-as-⊥ u v h = ≤⊥→≡⊥ (u ⊓ᴮ (¬ᴮ v))
  (subst (λ z → ⟨ (u ⊓ᴮ (¬ᴮ v)) ≤ᴮ z ⟩♯) (¬-∧̃ v)
    (∧̃-glb v (¬ᴮ v) (u ⊓ᴮ (¬ᴮ v))
      (⊆ˢ-trans (∧̃-lb₁ u (¬ᴮ v)) h) (∧̃-lb₂ u (¬ᴮ v))))

⊥-as-≤ : (u v : Pt B) → (u ⊓ᴮ (¬ᴮ v)) ≡ ⊥ᴮ → ⟨ u ≤ᴮ v ⟩♯
⊥-as-≤ u v e = ∧̃→≤ u v (sym decomp)
  where
    decomp : u ≡ (u ⊓ᴮ v)
    decomp =
        sym (∧̃-⊤ u)
      ∙ cong (u ⊓ᴮ_) (sym (¬-∨̃ v))
      ∙ ∧̃-∨̃-dist u v (¬ᴮ v)
      ∙ cong ((u ⊓ᴮ v) ⊔ᴮ_) e
      ∙ ∨̃-⊥ (u ⊓ᴮ v)

∧̃⊥→≤¬ : (u v : Pt B) → (u ⊓ᴮ v) ≡ ⊥ᴮ → ⟨ u ≤ᴮ (¬ᴮ v) ⟩♯
∧̃⊥→≤¬ u v e = subst (λ z → ⟨ z ≤ᴮ (¬ᴮ v) ⟩♯) (sym decomp) (∧̃-lb₂ u (¬ᴮ v))
  where
    decomp : u ≡ (u ⊓ᴮ (¬ᴮ v))
    decomp =
        sym (∧̃-⊤ u)
      ∙ cong (u ⊓ᴮ_) (sym (¬-∨̃ v))
      ∙ ∧̃-∨̃-dist u v (¬ᴮ v)
      ∙ cong (_⊔ᴮ (u ⊓ᴮ (¬ᴮ v))) e
      ∙ ∨̃-⊥ˡ (u ⊓ᴮ (¬ᴮ v))

≤¬→∧̃⊥ : (u v : Pt B) → ⟨ u ≤ᴮ (¬ᴮ v) ⟩♯ → (u ⊓ᴮ v) ≡ ⊥ᴮ
≤¬→∧̃⊥ u v h = ≤⊥→≡⊥ (u ⊓ᴮ v)
  (subst (λ z → ⟨ (u ⊓ᴮ v) ≤ᴮ z ⟩♯) (∧̃-comm (¬ᴮ v) v ∙ ¬-∧̃ v)
    (∧̃-glb (¬ᴮ v) v (u ⊓ᴮ v)
      (⊆ˢ-trans (∧̃-lb₁ u v) h) (∧̃-lb₂ u v)))

≤-both-⊥ : (w v : Pt B) → ⟨ w ≤ᴮ v ⟩♯ → ⟨ w ≤ᴮ (¬ᴮ v) ⟩♯ → w ≡ ⊥ᴮ
≤-both-⊥ w v h k = sym (≤→∧̃ w v h) ∙ ≤¬→∧̃⊥ w v k

complement-unique : (u x y : Pt B)
  → (u ⊓ᴮ x) ≡ ⊥ᴮ → (u ⊔ᴮ x) ≡ ⊤ᴮ → (u ⊓ᴮ y) ≡ ⊥ᴮ → (u ⊔ᴮ y) ≡ ⊤ᴮ → x ≡ y
complement-unique u x y ux uX uy uY = xy ∙ ∧̃-comm x y ∙ sym yx
  where
    xy : x ≡ (x ⊓ᴮ y)
    xy = sym (∧̃-⊤ x) ∙ cong (x ⊓ᴮ_) (sym uY) ∙ ∧̃-∨̃-dist x u y
       ∙ cong (_⊔ᴮ (x ⊓ᴮ y)) (∧̃-comm x u ∙ ux) ∙ ∨̃-⊥ˡ (x ⊓ᴮ y)
    yx : y ≡ (y ⊓ᴮ x)
    yx = sym (∧̃-⊤ y) ∙ cong (y ⊓ᴮ_) (sym uX) ∙ ∧̃-∨̃-dist y u x
       ∙ cong (_⊔ᴮ (y ⊓ᴮ x)) (∧̃-comm y u ∙ uy) ∙ ∨̃-⊥ˡ (y ⊓ᴮ x)

¬ᴮ-invol : (u : Pt B) → (¬ᴮ (¬ᴮ u)) ≡ u
¬ᴮ-invol u = sym (complement-unique (¬ᴮ u) u (¬ᴮ (¬ᴮ u))
  (∧̃-comm (¬ᴮ u) u ∙ ¬-∧̃ u)
  (∨̃-comm (¬ᴮ u) u ∙ ¬-∨̃ u)
  (¬-∧̃ (¬ᴮ u))
  (¬-∨̃ (¬ᴮ u)))

¬ᴮ-anti : (u v : Pt B) → ⟨ u ≤ᴮ v ⟩♯ → ⟨ (¬ᴮ v) ≤ᴮ (¬ᴮ u) ⟩♯
¬ᴮ-anti u v h = ∧̃⊥→≤¬ (¬ᴮ v) u
  (≤-both-⊥ ((¬ᴮ v) ⊓ᴮ u) v
    (⊆ˢ-trans (∧̃-lb₂ (¬ᴮ v) u) h)
    (∧̃-lb₁ (¬ᴮ v) u))

De-Morgan-∨̃ : (u v : Pt B) → (¬ᴮ (u ⊔ᴮ v)) ≡ ((¬ᴮ u) ⊓ᴮ (¬ᴮ v))
De-Morgan-∨̃ u v = ≤ᴮ-antisym le ge
  where
    w : Pt B
    w = (¬ᴮ u) ⊓ᴮ (¬ᴮ v)
    le : ⟨ (¬ᴮ (u ⊔ᴮ v)) ≤ᴮ w ⟩♯
    le = ∧̃-glb (¬ᴮ u) (¬ᴮ v) (¬ᴮ (u ⊔ᴮ v))
           (¬ᴮ-anti u (u ⊔ᴮ v) (∨̃-ub₁ u v))
           (¬ᴮ-anti v (u ⊔ᴮ v) (∨̃-ub₂ u v))
    e₁ : (w ⊓ᴮ u) ≡ ⊥ᴮ
    e₁ = ≤-both-⊥ (w ⊓ᴮ u) u (∧̃-lb₂ w u)
           (⊆ˢ-trans (∧̃-lb₁ w u) (∧̃-lb₁ (¬ᴮ u) (¬ᴮ v)))
    e₂ : (w ⊓ᴮ v) ≡ ⊥ᴮ
    e₂ = ≤-both-⊥ (w ⊓ᴮ v) v (∧̃-lb₂ w v)
           (⊆ˢ-trans (∧̃-lb₁ w v) (∧̃-lb₂ (¬ᴮ u) (¬ᴮ v)))
    e : (w ⊓ᴮ (u ⊔ᴮ v)) ≡ ⊥ᴮ
    e = ∧̃-∨̃-dist w u v
      ∙ cong (_⊔ᴮ (w ⊓ᴮ v)) e₁
      ∙ cong (⊥ᴮ ⊔ᴮ_) e₂
      ∙ ∨̃-⊥ ⊥ᴮ
    ge : ⟨ w ≤ᴮ (¬ᴮ (u ⊔ᴮ v)) ⟩♯
    ge = ∧̃⊥→≤¬ w (u ⊔ᴮ v) e

dn-meet : (u v : Pt B) → (¬ᴮ ((¬ᴮ u) ⊔ᴮ (¬ᴮ v))) ≡ (u ⊓ᴮ v)
dn-meet u v =
    De-Morgan-∨̃ (¬ᴮ u) (¬ᴮ v)
  ∙ cong (_⊓ᴮ (¬ᴮ (¬ᴮ v))) (¬ᴮ-invol u)
  ∙ cong (u ⊓ᴮ_) (¬ᴮ-invol v)

De-Morgan-∧̃ : (u v : Pt B) → (¬ᴮ (u ⊓ᴮ v)) ≡ ((¬ᴮ u) ⊔ᴮ (¬ᴮ v))
De-Morgan-∧̃ u v =
  complement-unique (u ⊓ᴮ v) (¬ᴮ (u ⊓ᴮ v)) y
    (¬-∧̃ (u ⊓ᴮ v)) (¬-∨̃ (u ⊓ᴮ v)) e∧̃ e∨̃
  where
    y : Pt B
    y = (¬ᴮ u) ⊔ᴮ (¬ᴮ v)
    e∧̃ : ((u ⊓ᴮ v) ⊓ᴮ y) ≡ ⊥ᴮ
    e∧̃ = subst (λ z → (z ⊓ᴮ y) ≡ ⊥ᴮ) (dn-meet u v) (∧̃-comm (¬ᴮ y) y ∙ ¬-∧̃ y)
    e∨̃ : ((u ⊓ᴮ v) ⊔ᴮ y) ≡ ⊤ᴮ
    e∨̃ = subst (λ z → (z ⊔ᴮ y) ≡ ⊤ᴮ) (dn-meet u v) (∨̃-comm (¬ᴮ y) y ∙ ¬-∨̃ y)

infixr 10 _⇒̃ᴮ_

_⇒̃ᴮ_ : Pt B → Pt B → Pt B
u ⇒̃ᴮ v = (¬ᴮ u) ⊔ᴮ v

⇒̃ᴮ-curry : (x a b : Pt B) → ⟨ (x ⊓ᴮ a) ≤ᴮ b ⟩♯ → ⟨ x ≤ᴮ (a ⇒̃ᴮ b) ⟩♯
⇒̃ᴮ-curry x a b h = subst (λ z → ⟨ z ≤ᴮ (a ⇒̃ᴮ b) ⟩♯) (sym decomp) bound
  where
    decomp : x ≡ ((x ⊓ᴮ a) ⊔ᴮ (x ⊓ᴮ (¬ᴮ a)))
    decomp = sym (∧̃-⊤ x) ∙ cong (x ⊓ᴮ_) (sym (¬-∨̃ a)) ∙ ∧̃-∨̃-dist x a (¬ᴮ a)
    bound : ⟨ ((x ⊓ᴮ a) ⊔ᴮ (x ⊓ᴮ (¬ᴮ a))) ≤ᴮ (a ⇒̃ᴮ b) ⟩♯
    bound = ∨̃-lub (x ⊓ᴮ a) (x ⊓ᴮ (¬ᴮ a)) (a ⇒̃ᴮ b)
              (⊆ˢ-trans h (∨̃-ub₂ (¬ᴮ a) b))
              (⊆ˢ-trans (∧̃-lb₂ x (¬ᴮ a)) (∨̃-ub₁ (¬ᴮ a) b))

⇒̃ᴮ-uncurry : (x a b : Pt B) → ⟨ x ≤ᴮ (a ⇒̃ᴮ b) ⟩♯ → ⟨ (x ⊓ᴮ a) ≤ᴮ b ⟩♯
⇒̃ᴮ-uncurry x a b h =
  ⊆ˢ-trans (subst (λ z → ⟨ (x ⊓ᴮ a) ≤ᴮ z ⟩♯) reduce inner) (∧̃-lb₂ a b)
  where
    inner : ⟨ (x ⊓ᴮ a) ≤ᴮ (a ⊓ᴮ (a ⇒̃ᴮ b)) ⟩♯
    inner = ∧̃-glb a (a ⇒̃ᴮ b) (x ⊓ᴮ a) (∧̃-lb₂ x a) (⊆ˢ-trans (∧̃-lb₁ x a) h)
    reduce : (a ⊓ᴮ (a ⇒̃ᴮ b)) ≡ (a ⊓ᴮ b)
    reduce = ∧̃-∨̃-dist a (¬ᴮ a) b
           ∙ cong (_⊔ᴮ (a ⊓ᴮ b)) (¬-∧̃ a)
           ∙ ∨̃-⊥ˡ (a ⊓ᴮ b)

⇒̃ᴮ-mp : (u v : Pt B) → ⟨ ((u ⇒̃ᴮ v) ⊓ᴮ u) ≤ᴮ v ⟩♯
⇒̃ᴮ-mp u v = ⇒̃ᴮ-uncurry (u ⇒̃ᴮ v) u v (≤ᴮ-refl (u ⇒̃ᴮ v))

⇒̃ᴮ-antitoneˡ : (u u' v : Pt B) → ⟨ u' ≤ᴮ u ⟩♯ → ⟨ (u ⇒̃ᴮ v) ≤ᴮ (u' ⇒̃ᴮ v) ⟩♯
⇒̃ᴮ-antitoneˡ u u' v h = ⇒̃ᴮ-curry (u ⇒̃ᴮ v) u' v
  (⊆ˢ-trans
    (∧̃-glb (u ⇒̃ᴮ v) u ((u ⇒̃ᴮ v) ⊓ᴮ u')
      (∧̃-lb₁ (u ⇒̃ᴮ v) u') (⊆ˢ-trans (∧̃-lb₂ (u ⇒̃ᴮ v) u') h))
    (⇒̃ᴮ-mp u v))

⇒̃ᴮ-monotoneʳ : (u v v' : Pt B) → ⟨ v ≤ᴮ v' ⟩♯ → ⟨ (u ⇒̃ᴮ v) ≤ᴮ (u ⇒̃ᴮ v') ⟩♯
⇒̃ᴮ-monotoneʳ u v v' h = ⇒̃ᴮ-curry (u ⇒̃ᴮ v) u v' (⊆ˢ-trans (⇒̃ᴮ-mp u v) h)

⇒̃ᴮ-⊤ : (u : Pt B) → (u ⇒̃ᴮ ⊤ᴮ) ≡ ⊤ᴮ
⇒̃ᴮ-⊤ u = ≤ᴮ-antisym (⊤-greatest (u ⇒̃ᴮ ⊤ᴮ))
                    (⇒̃ᴮ-curry ⊤ᴮ u ⊤ᴮ (⊤-greatest (⊤ᴮ ⊓ᴮ u)))

⇒̃ᴮ-⊤ˡ : (v : Pt B) → (⊤ᴮ ⇒̃ᴮ v) ≡ v
⇒̃ᴮ-⊤ˡ v = ≤ᴮ-antisym
  (subst (λ z → ⟨ z ≤ᴮ v ⟩♯) (∧̃-⊤ (⊤ᴮ ⇒̃ᴮ v)) (⇒̃ᴮ-mp ⊤ᴮ v))
  (⇒̃ᴮ-curry v ⊤ᴮ v (∧̃-lb₁ v ⊤ᴮ))

⇒̃ᴮ-mono : (u u' v v' : Pt B) → ⟨ u' ≤ᴮ u ⟩♯ → ⟨ v ≤ᴮ v' ⟩♯
        → ⟨ (u ⇒̃ᴮ v) ≤ᴮ (u' ⇒̃ᴮ v') ⟩♯
⇒̃ᴮ-mono u u' v v' h k =
  ⊆ˢ-trans (⇒̃ᴮ-antitoneˡ u u' v h) (⇒̃ᴮ-monotoneʳ u' v v' k)
