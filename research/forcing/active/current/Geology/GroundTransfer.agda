{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Geology.GroundTransfer {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.LevyHierarchy using ( Δ₀ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic; Truth )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import FOL.Semantics
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.Truth
import Forcing.CheckAbsoluteness
import Forcing.FormulaRegularity
import Forcing.FormulaCode
import Forcing.GroundEmbedding
import Forcing.ConditionOrder
import Forcing.Logic

open hPropView 𝒮

private
  empty : ⊥₀ → S
  empty ()

module Source = At ⊥₀ empty using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model lem using ( membership-induction )
  private module Absolute = Forcing.CheckAbsoluteness.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection using ( module AtOrder; module Checks )
  private module Regularities = Forcing.FormulaRegularity.FromZFC 𝒮 model using ( module AtOrder )
  private module Embeddings = Forcing.GroundEmbedding.FromZFC 𝒮 model lem using ( module AtGeneric )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    module Embedding = Embeddings.AtGeneric lem B R z order U generic using ( module AtBase; module Extension )
    module Truth = Embedding.Extension using ( module WithConstants; ValidName; Carrier; value; structure; names; EnvVal; extensional; representative; membership )
    private module Codes = Forcing.FormulaCode.Parameters 𝒮 B R z using ( module WithConstants )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )
    private module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Regular )
    open Generic generic using ( proper; directed )

    private
      emptyName : ⊥₀ → Truth.ValidName
      emptyName ()

    module Target = FOL.Semantics.At Truth.structure ⊥₀ (λ c → Truth.value (emptyName c)) using ( _⊨_ )

    module AtBase (b : S) (hb : ⟨ U b ⟩) where

      module Ground = Embedding.AtBase b hb using ( embed; checkName; value-reading; membership-reading; injective; image-kpair; image-entry; omega-natural )
      open Ground using ( embed )

      private
        hbB = fst (proper b hb)
        module Delta = Absolute.AtOrder B R z order b hbB using ( names; named; module WithConstants )
        module Lifted = Truth.WithConstants ⊥₀ emptyName using ( forcing-truth )
        module Checked = Delta.WithConstants ⊥₀ empty using ( agreement )
        module Regular = Regularities.AtOrder B R z order using ( module WithConstants )
        module Formulas = Regular.WithConstants ⊥₀ (λ c → Absolute.Checks.check b (empty c)) (λ ()) using ( regular )

        TF : ∀ {n} → Formula ⊥₀ n → Vec S n → S → hProp ℓ
        TF = Codes.WithConstants.Forces ⊥₀ (λ c → fst (emptyName c))

        AF : ∀ {n} → Formula ⊥₀ n → Vec S n → S → hProp ℓ
        AF = Codes.WithConstants.Forces ⊥₀ (λ c → Absolute.Checks.check b (empty c))

        same-forces : ∀ {n} (φ : Formula ⊥₀ n) (γ : Vec S n) (p : S) → TF φ γ p ≡ AF φ γ p
        same-forces φ γ p = cong (λ j → Codes.WithConstants.Forces ⊥₀ j φ γ p) (funExt (λ ()))

        names-map : ∀ {n} (η : Vec S n) → Truth.names (map Ground.checkName η) ≡ Delta.names η
        names-map [] = refl
        names-map (x ∷ η) = cong (Absolute.Checks.check b x ∷_) (names-map η)

        environment : ∀ {n} (η : Vec S n) → Truth.EnvVal (map Ground.checkName η) (map embed η)
        environment (x ∷ η) zero = Ground.value-reading x (Ground.checkName x) (Absolute.Checks.checked b x)
        environment (x ∷ η) (suc i) = environment η i

      transfer : ∀ {n} (φ : Formula ⊥₀ n) → Δ₀ φ → (η : Vec S n)
        → Target._⊨_ (map embed η) φ ≡ Source._⊨_ η φ
      transfer φ bounded η = ⇔toPath forward backward
        where
        γ = map Ground.checkName η

        truth : Truth U (TF φ (Truth.names γ)) ≡ Target._⊨_ (map embed η) φ
        truth = Lifted.forcing-truth φ γ (map embed η) (environment η)

        at : (p : S) → TF φ (Truth.names γ) p ≡ AF φ (Delta.names η) p
        at p = same-forces φ (Truth.names γ) p ∙ cong (λ v → AF φ v p) (names-map η)

        downward = Logic.Regular.lower (Formulas.regular φ (Delta.names η) (Delta.named η))

        forward : ⟨ Target._⊨_ (map embed η) φ ⟩ → ⟨ Source._⊨_ η φ ⟩
        forward holds = rec₁ ⟨ Source._⊨_ η φ ⟩isProp
          (λ { (p , hp , forced) → rec₁ ⟨ Source._⊨_ η φ ⟩isProp
            (λ { (r , hr , rp , rb) → subst ⟨_⟩ (Checked.agreement lem φ bounded η r rb)
              (downward p r (fst (proper p hp)) rp (subst ⟨_⟩ (at p) forced)) })
            (directed p b hp hb) })
          (subst ⟨_⟩ (sym truth) holds)

        backward : ⟨ Source._⊨_ η φ ⟩ → ⟨ Target._⊨_ (map embed η) φ ⟩
        backward holds = subst ⟨_⟩ truth ∣ b , hb ,
          subst ⟨_⟩ (sym (at b)) (subst ⟨_⟩ (sym (Checked.agreement lem φ bounded η b
            (Conditions.below-refl b hbB (snd (proper b hb))))) holds) ∣₁
