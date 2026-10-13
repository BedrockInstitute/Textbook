{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )

module K15.OrdinalComparison {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡; stable→null )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; ∈-induction )
open import V.Description using ( ∈→; ∈←; ≈→; ≈← )
open import Cubical.Foundations.HLevels using ( isPropΠ3 )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ; isL-trans )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; IsOrdₚ; isTransV; mem-ord )
open import V.Ordinal.Linear {ℓ} Ω♯r using ( Tri; ord-tri )
open V.Description.LeastOrdinal {ℓ} Ω♯r using ( stableIsOrd )

open import Compatibility.CardinalSyntax 𝒮̄ʟ using ( isOrdinal; isTransitiveSet )
open import Forcing.Stable using ( _∨̄_; rec¬¬; ∣_∣¬¬; map¬¬; strong→weak )

open ZFStructure 𝒮̄ʟ using ( S; _∈ˢ_; _≈ˢ_ )

no2 : (x y : V♯) → ⟨ x ∈ y ⟩♯ → ⟨ y ∈ x ⟩♯ → ⊥₀
no2 = ∈-induction Cyc2 (λ x P d f y a b → d λ p → f p y a b) step
  where
  Cyc2 : V♯ → hProp (ℓ-suc ℓ)
  Cyc2 x = ((y : V♯) → ⟨ x ∈ y ⟩♯ → ⟨ y ∈ x ⟩♯ → ⊥₀) , isPropΠ3 λ _ _ _ → isProp⊥

  step : (x : V♯) → ((w : V♯) → ⟨ w ∈ x ⟩♯ → ⟨ Cyc2 w ⟩) → ⟨ Cyc2 x ⟩
  step x ih y x∈y y∈x = ih y y∈x x y∈x x∈y

no3 : (x y z : V♯) → ⟨ x ∈ y ⟩♯ → ⟨ y ∈ z ⟩♯ → ⟨ z ∈ x ⟩♯ → ⊥₀
no3 = ∈-induction Cyc3 (λ x P d f y z a b c → d λ p → f p y z a b c) step
  where
  Cyc3 : V♯ → hProp (ℓ-suc ℓ)
  Cyc3 x = ((y z : V♯) → ⟨ x ∈ y ⟩♯ → ⟨ y ∈ z ⟩♯ → ⟨ z ∈ x ⟩♯ → ⊥₀)
         , isPropΠ2 λ _ _ → isPropΠ3 λ _ _ _ → isProp⊥

  step : (x : V♯) → ((w : V♯) → ⟨ w ∈ x ⟩♯ → ⟨ Cyc3 w ⟩) → ⟨ Cyc3 x ⟩
  step x ih y z x∈y y∈z z∈x = ih z z∈x x y z∈x x∈y y∈z

memᴸ : (a : S) (x : V♯) → ⟨ x ∈ fst a ⟩♯ → S
memᴸ a x x∈a = x , isL-trans x∈a (snd a)

ord-to : (α : S) → ⟨ isOrdinal α ⟩♯ → IsOrd (fst α)
ord-to α (tr , lin) = trans-α , mem-trans
  where
  trans-α : isTransV (fst α)
  trans-α {x} {y} y∈x x∈α = ∈→ (tr xᴸ (∈← x∈α) yᴸ (∈← y∈x))
    where
    xᴸ : S
    xᴸ = memᴸ α x x∈α

    yᴸ : S
    yᴸ = memᴸ xᴸ y y∈x

  mem-trans : (x : V♯) → ⟨ x ∈ fst α ⟩♯ → isTransV x
  mem-trans x x∈α {y} {z} z∈y y∈x = ∈→ (rec¬¬ (zᴸ ∈ˢ xᴸ) outer compared)
    where
    y∈α : ⟨ y ∈ fst α ⟩♯
    y∈α = trans-α y∈x x∈α

    z∈α : ⟨ z ∈ fst α ⟩♯
    z∈α = trans-α z∈y y∈α

    xᴸ : S
    xᴸ = memᴸ α x x∈α

    zᴸ : S
    zᴸ = memᴸ α z z∈α

    inner : ⟨ zᴸ ≈ˢ xᴸ ⟩♯ ⊎ ⟨ xᴸ ∈ˢ zᴸ ⟩♯ → ⟨ zᴸ ∈ˢ xᴸ ⟩♯
    inner (inl z≡x) = ⊥₀-rec (no2 x y (subst (λ t → ⟨ t ∈ y ⟩♯) (≈→ z≡x) z∈y) y∈x)
    inner (inr x∈z) = ⊥₀-rec (no3 x z y (∈→ x∈z) z∈y y∈x)

    outer : ⟨ zᴸ ∈ˢ xᴸ ⟩♯ ⊎ ⟨ (zᴸ ≈ˢ xᴸ) ∨̄ (xᴸ ∈ˢ zᴸ) ⟩♯ → ⟨ zᴸ ∈ˢ xᴸ ⟩♯
    outer (inl z∈x) = z∈x
    outer (inr rest) = rec¬¬ (zᴸ ∈ˢ xᴸ) inner rest

    compared = lin zᴸ (∈← z∈α) xᴸ (∈← x∈α)

ord-from : (α : S) → IsOrd (fst α) → ⟨ isOrdinal α ⟩♯
ord-from α ordα = trans-int , lin-int
  where
  trans-int : ⟨ isTransitiveSet α ⟩♯
  trans-int x x∈α y y∈x = ∈← (fst ordα (∈→ y∈x) (∈→ x∈α))

  lin-int : (x : S) → ⟨ x ∈ˢ α ⟩♯ → (y : S) → ⟨ y ∈ˢ α ⟩♯
          → ⟨ (x ∈ˢ y) ∨̄ ((x ≈ˢ y) ∨̄ (y ∈ˢ x)) ⟩♯
  lin-int x x∈α y y∈α = map¬¬ inject (strong→weak (ord-tri (fst x) ordx (fst y) ordy))
    where
    ordx : IsOrd (fst x)
    ordx = mem-ord {A = fst α} ordα (fst x) (∈→ x∈α)

    ordy : IsOrd (fst y)
    ordy = mem-ord {A = fst α} ordα (fst y) (∈→ y∈α)

    inject : Tri (fst x) (fst y) → ⟨ x ∈ˢ y ⟩♯ ⊎ ⟨ (x ≈ˢ y) ∨̄ (y ∈ˢ x) ⟩♯
    inject (inl x∈y)       = inl (∈← x∈y)
    inject (inr (inl x≡y)) = inr ∣ inl (≈← x≡y) ∣¬¬
    inject (inr (inr y∈x)) = inr ∣ inr (∈← y∈x) ∣¬¬

ord-agrees : (α : S)
  → isOrdinal α ≡ (IsOrdₚ (fst α) , stable→null (ℓ-suc ℓ) (IsOrdₚ (fst α)) (stableIsOrd (fst α)))
ord-agrees α = Ω♯≡ (ord-to α) (ord-from α)
