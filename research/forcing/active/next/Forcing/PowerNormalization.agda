{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.PowerNormalization {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.NamePowers 𝒮 using ( SubName )
import Forcing.SeparationForcing
import Forcing.NamePowers
import Forcing.AtomicExtensionality
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Separations = Forcing.SeparationForcing.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module PowerNames = Forcing.NamePowers.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtParameters )
  private module Extensionalities = Forcing.AtomicExtensionality.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Separation = Separations.AtOrder.WithConstants B R z order ⊥₀ ⊥₀-rec ⊥₀-elim using ( separation-member; module Formulas; module Separation )
    private module Roots = Separation.Separation using ( separation-root-bound; separation-root-entry; separation-root-name; separationRoot )
    private module Compiled = Separation.Formulas.Compiled using ( mem-reading )
    private module Equality = Extensionalities.AtOrder B R z order using ( equality-from-members )
    module Powers = PowerNames.AtParameters B R z using ( pool; pool-intro; pool-member-name; power-root-entry; power-root-name; powerRoot )

    private
      memberFormula : Formula ⊥₀ 2
      memberFormula = var zero ∈̇ var (suc zero)

      named-one : (s : S) → ⟨ Name B s ⟩♯ → Separation.Formulas.Named (s ∷ [])
      named-one s hs zero = hs

    normalize : (A t s : S) → S
    normalize A t s = Roots.separationRoot A t memberFormula (s ∷ [])

    normalize-name : (A t s : S) → ⟨ Support B A ⟩♯ → ⟨ Name B (normalize A t s) ⟩♯
    normalize-name A t s = Roots.separation-root-name A t memberFormula (s ∷ [])

    normalize-in-pool : (A t s : S) → ⟨ normalize A t s ∈ˢ Powers.pool A ⟩♯
    normalize-in-pool A t s = Powers.pool-intro A (normalize A t s)
      (Roots.separation-root-bound A t memberFormula (s ∷ []))

    normalize-subname : (A t s : S) → ⟨ SubName B R z t (normalize A t s) ⟩♯
    normalize-subname A t s a p entry = fst (snd (snd
      (subst ⟨_⟩♯ (Roots.separation-root-entry A t memberFormula (s ∷ []) a p) entry)))

    normalize-member : (A t s : S) → ⟨ Support B A ⟩♯ → ⟨ t ∈ˢ A ⟩♯
      → ⟨ Name B t ⟩♯ → ⟨ Name B s ⟩♯ → (p a : S)
      → ⟨ Positive B z p ⟩♯ → ⟨ Name B a ⟩♯
      → MemForce B R z p a (normalize A t s)
        ≡ (MemForce B R z p a t ∧̃ MemForce B R z p a s)
    normalize-member A t s supported htA ht hs p a positive ha =
      Separation.separation-member A t memberFormula (s ∷ []) (named-one s hs)
        supported htA p a positive ha ht
      ∙ cong (MemForce B R z p a t ∧̃_)
        (Compiled.mem-reading (var zero) (var (suc zero)) (a ∷ s ∷ []) p)

    opaque
      normalize-equality : (A t s : S) → ⟨ Support B A ⟩♯ → ⟨ t ∈ˢ A ⟩♯
        → ⟨ Name B t ⟩♯ → ⟨ Name B s ⟩♯ → (p : S) → ⟨ p ∈ˢ B ⟩♯
        → ((a : S) → ⟨ Name B a ⟩♯ → (q : S) → ⟨ Below B R z q p ⟩♯
          → ⟨ MemForce B R z q a s ⟩♯ → ⟨ MemForce B R z q a t ⟩♯)
        → ⟨ EqForce B R z p s (normalize A t s) ⟩♯
      normalize-equality A t s supported htA ht hs p hp subset =
        Equality.equality-from-members p s (normalize A t s) hp hs
          (normalize-name A t s supported)
          (λ a ha q hq → Ω♯≡ (λ member → subset a ha q hq member , member) snd
            ∙ sym (normalize-member A t s supported htA ht hs q a (fst hq , fst (snd hq)) ha))
