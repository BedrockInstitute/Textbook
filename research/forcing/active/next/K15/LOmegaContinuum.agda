{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K15.LOmegaContinuum {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; stableTruth )
import FOL.ZFModel
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; ∈-irrefl )
open import V.Description using ( ≈→ )
open import V.Constructions {ℓ} Ω♯r using ( ω )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ; L≡ )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; ω-ord )
open import L.Cardinal {ℓ} Ω♯r public using ( IsCardinalL; InjL; SuccCardL )
open import L.Axioms.Infinity {ℓ} Ω♯r using ( ωʟ )
open import L.Model {ℓ} using ( L⊨ZF )
open import L.GCH {ℓ} Ω♯r using ( GCHStatement )
open import L.GCH.Theorem {ℓ} ds Ω♯r using ( L⊨GCH )

open import Compatibility.CardinalSyntax 𝒮̄ʟ
  using ( Ω; ⋁; isOmega; isPowerSet; isSuccCardinal; injectable )
open import Compatibility.ContinuumSyntax 𝒮̄ʟ using ( GCHωsent; gchωValue; GCHω-agrees )
import K15.PairComparison
import K15.OrdinalComparison
import K15.InjectionComparison
import K15.OmegaPowerComparison
open import Forcing.Stable using ( _∧̃_; map¬¬; strong→weak )

open ZFStructure 𝒮̄ʟ using ( S )

module ModelL = FOL.ZFModel 𝒮̄ʟ stableTruth using ( module isZFModel; isZFModel )

open import FOL.Semantics 𝒮̄ʟ (stableTruth _) using ( module At )
open At S (λ x → x) using ( _⊨_ )

private module PC = K15.PairComparison {ℓ} Ω♯r using ( pair-to-pr; pr-to-pair )
private module OC = K15.OrdinalComparison {ℓ} Ω♯r using ( ord-to; ord-from )
private module Inj = K15.InjectionComparison {ℓ} ds Ω♯r using ( module Compare )
private module Cmp = Inj.Compare PC.pair-to-pr PC.pr-to-pair OC.ord-to OC.ord-from using ( injectable-from; succ-from )

zfL : ModelL.isZFModel
zfL = L⊨ZF ds Ω♯r

open ModelL.isZFModel zfL using ( 𝒫; hasPower )
open K15.OmegaPowerComparison {ℓ} Ω♯r public using ( ωʟ-fst; isOmega-pins )
open K15.OmegaPowerComparison.Power {ℓ} Ω♯r hasPower public using ( isPowerSet-pins )

injectable-from : (a b : S) → InjL a b → ⟨ injectable a b ⟩♯
injectable-from = Cmp.injectable-from

succ-from : (δ κ : S) → SuccCardL δ κ → ⟨ isSuccCardinal δ κ ⟩♯
succ-from = Cmp.succ-from

gch : GCHStatement zfL
gch = L⊨GCH

ωʟ-ord : IsOrd (fst ωʟ)
ωʟ-ord = subst IsOrd (sym ωʟ-fst) ω-ord

ωʟ-infinite : ⟨ fst ωʟ ∈ ω ⟩♯ → ⊥₀
ωʟ-infinite h = ∈-irrefl ω (subst (λ v → ⟨ v ∈ ω ⟩♯) ωʟ-fst h)

omega-pin : (w : S) → ⟨ isOmega w ⟩♯ → w ≡ ωʟ
omega-pin w h = L≡ {w} {ωʟ} (isOmega-pins w h ∙ sym ωʟ-fst)

power-pin : (q a : S) → ⟨ isPowerSet q a ⟩♯ → q ≡ 𝒫 a
power-pin q a h = L≡ {q} {𝒫 a} (≈→ (isPowerSet-pins q a h))

Target : S → S → Ω
Target κ p = ⋁ S (λ d → (isSuccCardinal d κ) ∧̃ ((injectable p d) ∧̃ (injectable d p)))

translate : (κ : S) → IsOrd (fst κ) → IsCardinalL κ → (⟨ fst κ ∈ ω ⟩♯ → ⊥₀) → ⟨ Target κ (𝒫 κ) ⟩♯
translate κ oκ card infinite = map¬¬ step (strong→weak (gch κ oκ card infinite))
  where
  step : Σ[ δ ∶ S ] (SuccCardL δ κ × InjL (𝒫 κ) δ × InjL δ (𝒫 κ))
       → Σ[ d ∶ S ] ⟨ (isSuccCardinal d κ) ∧̃ ((injectable (𝒫 κ) d) ∧̃ (injectable d (𝒫 κ))) ⟩♯
  step (δ , sc , i₁ , i₂) =
    δ , succ-from δ κ sc , injectable-from (𝒫 κ) δ i₁ , injectable-from δ (𝒫 κ) i₂

L-gchω : IsCardinalL ωʟ → ⟨ gchωValue ⟩♯
L-gchω card w p (w-omega , p-power) =
  subst (λ q → ⟨ Target w q ⟩♯) (sym p≡𝒫w) (translate w w-ord w-card w-infinite)
  where
  w≡ωʟ : w ≡ ωʟ
  w≡ωʟ = omega-pin w w-omega

  w-ord : IsOrd (fst w)
  w-ord = subst (λ t → IsOrd (fst t)) (sym w≡ωʟ) ωʟ-ord

  w-card : IsCardinalL w
  w-card = subst IsCardinalL (sym w≡ωʟ) card

  w-infinite : ⟨ fst w ∈ ω ⟩♯ → ⊥₀
  w-infinite = subst (λ t → ⟨ fst t ∈ ω ⟩♯ → ⊥₀) (sym w≡ωʟ) ωʟ-infinite

  p≡𝒫w : p ≡ 𝒫 w
  p≡𝒫w = power-pin p w p-power

L-GCHωsent : IsCardinalL ωʟ → ⟨ [] ⊨ GCHωsent ⟩♯
L-GCHωsent card = subst ⟨_⟩♯ (sym GCHω-agrees) (L-gchω card)
