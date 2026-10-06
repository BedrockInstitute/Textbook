{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K15.LOmegaContinuum {ℓ : Level} where

open import FOL.ZFStructure using ( module hPropView; ↾-reflects )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( 𝒮ᵥ; ∈-irrefl )
open import L.Constructible {ℓ} using ( 𝒮ʟ; isL; IsOrd )
open import L.Ordinal {ℓ} using ( ω-ord )
import L.Cardinal
import L.GCH
import L.Model
import L.GCH.Theorem

open import Cubical.HITs.CumulativeHierarchy.Constructions
  using ( module InfinitySet )
open InfinitySet {ℓ} using ( ω )
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT

open import Compatibility.CardinalSyntax 𝒮ʟ
  using ( Ω; ⋁; isOmega; isPowerSet; isSuccCardinal; injectable )
open import Compatibility.ContinuumSyntax 𝒮ʟ using ( GCHωsent; gchωValue; GCHω-agrees )
import K15.PairComparison
import K15.OrdinalComparison
import K15.InjectionComparison
import K15.OmegaPowerComparison

open hPropView 𝒮ʟ using ( S )
open hPropView 𝒮ᵥ using () renaming ( _∈ˢ_ to _∈ᵥ_ )

module ModelL = FOL.ZFModel 𝒮ʟ using ( module isZFModel; isZFModel )

open import FOL.Semantics 𝒮ʟ using ( module At )
open At S id using ( _⊨_ )

module Main (lem : LEM (ℓ-suc ℓ)) where

  open L.Cardinal {ℓ} lem public using ( IsCardinalL; InjL; SuccCardL )
  open L.GCH {ℓ} lem using ( GCHStatement )

  module PC  = K15.PairComparison {ℓ}
  module OC  = K15.OrdinalComparison {ℓ}
  module Inj = K15.InjectionComparison {ℓ} lem using ( module Compare )
  module Om  = K15.OmegaPowerComparison {ℓ} lem

  open Om public using ( ωʟ; ωʟ-fst; isOmega-pins; isPowerSet-pins )

  injectable-from : (a b : S) → InjL a b → ⟨ injectable a b ⟩
  injectable-from = Inj.Compare.injectable-from PC.pair-to-pr PC.pr-to-pair
                      OC.ord-to (OC.ord-from lem)

  succ-from : (δ κ : S) → SuccCardL δ κ → ⟨ isSuccCardinal δ κ ⟩
  succ-from = Inj.Compare.succ-from PC.pair-to-pr PC.pr-to-pair
                OC.ord-to (OC.ord-from lem)

  zfL : ModelL.isZFModel
  zfL = L.Model.L⊨ZF lem

  open ModelL.isZFModel zfL using ( 𝒫 )

  gch : GCHStatement zfL
  gch = L.GCH.Theorem.L⊨GCH {ℓ} lem

  ωʟ-ord : IsOrd (fst ωʟ)
  ωʟ-ord = subst IsOrd (sym ωʟ-fst) ω-ord

  ωʟ-infinite : ⟨ fst ωʟ ∈ᵥ ω ⟩ → Empty.⊥
  ωʟ-infinite h = ∈-irrefl ω (subst (λ t → ⟨ t ∈ᵥ ω ⟩) ωʟ-fst h)

  omega-pin : (w : S) → ⟨ isOmega w ⟩ → w ≡ ωʟ
  omega-pin w h = ↾-reflects {𝒮 = 𝒮ᵥ} {M = isL} {a = w} {b = ωʟ}
                    (isOmega-pins w h ∙ sym ωʟ-fst)

  power-pin : (q a : S) → ⟨ isPowerSet q a ⟩ → q ≡ 𝒫 a
  power-pin q a h = ↾-reflects {𝒮 = 𝒮ᵥ} {M = isL} {a = q} {b = 𝒫 a}
                      (isPowerSet-pins q a h)

  Target : S → S → Ω
  Target κ p =
    ⋁ S (λ d → (isSuccCardinal d κ) ⊓ ((injectable p d) ⊓ (injectable d p)))

  translate : (κ : S) → IsOrd (fst κ) → IsCardinalL κ
            → (⟨ fst κ ∈ᵥ ω ⟩ → Empty.⊥)
            → ⟨ Target κ (𝒫 κ) ⟩
  translate κ oκ card infinite = PT.map step (gch κ oκ card infinite)
    where
    step : Σ[ δ ∶ S ]
             ( SuccCardL δ κ × InjL (𝒫 κ) δ × InjL δ (𝒫 κ) )
         → Σ[ d ∶ S ]
             ⟨ (isSuccCardinal d κ)
               ⊓ ((injectable (𝒫 κ) d) ⊓ (injectable d (𝒫 κ))) ⟩
    step (δ , sc , i₁ , i₂) =
        δ
      , succ-from δ κ sc
      , injectable-from (𝒫 κ) δ i₁
      , injectable-from δ (𝒫 κ) i₂

  gchω : IsCardinalL ωʟ → ⟨ gchωValue ⟩
  gchω card w p (w-omega , p-power) =
    subst (λ q → ⟨ Target w q ⟩) (sym p≡𝒫w)
      (translate w w-ord w-card w-infinite)
    where
    w≡ωʟ : w ≡ ωʟ
    w≡ωʟ = omega-pin w w-omega

    w-ord : IsOrd (fst w)
    w-ord = subst (λ t → IsOrd (fst t)) (sym w≡ωʟ) ωʟ-ord

    w-card : IsCardinalL w
    w-card = subst IsCardinalL (sym w≡ωʟ) card

    w-infinite : ⟨ fst w ∈ᵥ ω ⟩ → Empty.⊥
    w-infinite = subst (λ t → ⟨ fst t ∈ᵥ ω ⟩ → Empty.⊥) (sym w≡ωʟ) ωʟ-infinite

    p≡𝒫w : p ≡ 𝒫 w
    p≡𝒫w = power-pin p w p-power

  gchSent : IsCardinalL ωʟ → ⟨ [] ⊨ GCHωsent ⟩
  gchSent card = subst ⟨_⟩ (sym GCHω-agrees) (gchω card)

L-gchω : (lem : LEM (ℓ-suc ℓ))
       → L.Cardinal.IsCardinalL {ℓ} lem (K15.OmegaPowerComparison.ωʟ {ℓ} lem)
       → ⟨ gchωValue ⟩
L-gchω lem = Main.gchω lem

L-GCHωsent : (lem : LEM (ℓ-suc ℓ))
           → L.Cardinal.IsCardinalL {ℓ} lem (K15.OmegaPowerComparison.ωʟ {ℓ} lem)
           → ⟨ [] ⊨ GCHωsent ⟩
L-GCHωsent lem = Main.gchSent lem
