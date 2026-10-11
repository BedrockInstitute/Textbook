{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Point {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯; map♯; recΩ; module Connectives )
open import Base.Resizing using ( NullResizing )
open import FOL.Syntax using ( Formula; ∃̇_ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Filter; Generic; Truth )
open import Forcing.Definability 𝒮 using ( Defined; defined-congr )
open import Forcing.FormulaCode 𝒮 using ( someCode )
open import Forcing.ClassicalSheaf using ( stable♯ )
import Forcing.ConditionOrder
import Forcing.Definability
import Forcing.FormulaCode
import Forcing.Logic

open ZFStructure 𝒮 using ( S; _∈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

module AtOrder (B R z : S) (order : ConditionOrder B R z) where

  private
    module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Name♯; Regular )
    module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Neg; Dense )
    module Codes = Forcing.FormulaCode.Parameters 𝒮 B R z using ( defined-code; some-reading; module WithConstants )
    module Named = Codes.WithConstants Logic.Name♯ fst using ( Forces; forceCode; code-reading; existential-reading )

  NamedEnv : ∀ {n} → Vec S n → Type (ℓ-suc ℓ)
  NamedEnv {n} γ = (i : Fin n) → ⟨ Name B (lookup i γ) ⟩♯

  Meeting : (U : S → Ω♯⁺ ℓ) → Type (ℓ-suc ℓ)
  Meeting U = ∀ {n} (φ : Formula Logic.Name♯ (suc n)) (γ : Vec S n) → NamedEnv γ → (p : S) → ⟨ U p ⟩♯
    → ⟨ Named.Forces (∃̇ φ) γ p ⟩♯ → ⟨ ∃̃[ x ∶ S ] Name B x ∧̃ Truth U (Named.Forces φ (x ∷ γ)) ⟩♯

  record Meets (U : S → Ω♯⁺ ℓ) (filter : Filter B R z U) : Type (ℓ-suc (ℓ-suc ℓ)) where
    field
      decide : (P : S → Ω♯⁺ ℓ) → Defined P → Logic.Regular P → ⟨ Truth U P ∨̃ Truth U (Conditions.Neg P) ⟩♯
      meets  : Meeting U

  record Point : Type (ℓ-suc (ℓ-suc ℓ)) where
    constructor mkPoint
    field
      U      : S → Ω♯⁺ ℓ
      filter : Filter B R z U
      meets  : Meets U filter

  module FromGeneric
    (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
    (nr : NullResizing ℓ) (U : S → Ω♯⁺ ℓ) (generic : Generic B R z U) where

    private module Decisions = Forcing.Definability.AtOrder.WithSeparation.AtGeneric 𝒮 B R z order separate nr U generic using ( generic-pick; generic-decide )

    pick : Meeting U
    pick φ γ _ p hp forced = recΩ (∃̃[ x ∶ S ] Name B x ∧̃ Truth U (Named.Forces φ (x ∷ γ)))
      (λ { (r , hr , w) → map♯ (λ { (x , hx , f) → x , hx , ∣ r , hr , f ∣♯ }) w })
      (Decisions.generic-pick P defined p hp dense)
      where
      P : S → Ω♯⁺ ℓ
      P q = ∃̃[ x ∶ S ] Name B x ∧̃ Named.Forces φ (x ∷ γ) q

      defined : Defined P
      defined = defined-congr _ P (Codes.defined-code (someCode (Named.forceCode φ)) γ) λ q →
        Codes.some-reading (Named.forceCode φ) γ q
        ∙ cong (λ F → ∃̃[ x ∶ S ] Name B x ∧̃ F x) (funExt λ x → Named.code-reading φ (x ∷ γ) q)

      dense : ⟨ Conditions.Dense P p ⟩♯
      dense q hq = stable♯ nr (∃̃[ r ∶ S ] Below B R z r q ∧̃ P r) λ k →
        ⊥*-rec (subst ⟨_⟩♯ (Named.existential-reading φ γ p) forced q hq λ x hx r hr f → ⊥₀-rec (k ∣ r , hr , ∣ x , hx , f ∣♯ ∣♯))

    meets : Meets U (Generic.filter generic)
    meets = record { decide = λ P h _ → Decisions.generic-decide P h ; meets = pick }
