{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.OrdinaryModelTransport {ℓ} (𝒜 ℬ : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ)))
  (f : ZFStructure.S 𝒜 → ZFStructure.S ℬ)
  (g : ZFStructure.S ℬ → ZFStructure.S 𝒜)
  (source-roundtrip : (a : ZFStructure.S 𝒜) → g (f a) ≡ a)
  (target-roundtrip : (b : ZFStructure.S ℬ) → f (g b) ≡ b)
  (equality : (a b : ZFStructure.S 𝒜)
    → ZFStructure._≈ˢ_ 𝒜 a b ≡ ZFStructure._≈ˢ_ ℬ (f a) (f b))
  (membership : (a b : ZFStructure.S 𝒜)
    → ZFStructure._∈ˢ_ 𝒜 a b ≡ ZFStructure._∈ˢ_ ℬ (f a) (f b)) where

open import Forcing.AxiomSyntax using ( PureFormula; zfcSentence )
import FOL.Semantics
import Forcing.OrdinaryTheory
import K11.SemanticTransport
open import Forcing.Stable using ( ¬¬♯; ∣_∣¬¬ )

private
  A = ZFStructure.S 𝒜
  B = ZFStructure.S ℬ
private module Source = Forcing.OrdinaryTheory 𝒜 using ( module OrdinaryZFC; OrdinaryZFC )
private module Target = Forcing.OrdinaryTheory ℬ using ( OrdinaryZFC )
private module SourcePure = FOL.Semantics.At 𝒜 (stableTruth _) ⊥₀ ⊥₀-rec using ( _⊨_ )
private module TargetPure = FOL.Semantics.At ℬ (stableTruth _) ⊥₀ ⊥₀-rec using ( _⊨_ )

onto : (b : B) → ⟨ ¬¬♯ (Σ[ a ∶ A ] (f a ≡ b)) ⟩♯
onto b = ∣ g b , target-roundtrip b ∣¬¬

module Semantics = K11.SemanticTransport 𝒜 ℬ f onto equality membership

pure-agreement : ∀ {n} (φ : PureFormula n) (γ : Vec A n)
  → SourcePure._⊨_ γ φ ≡ TargetPure._⊨_ (map f γ) φ
pure-agreement φ γ = Semantics.At.agree ⊥₀ ⊥₀-rec φ γ
  ∙ cong (λ ι → FOL.Semantics.At._⊨_ ℬ (stableTruth _) ⊥₀ ι (map f γ) φ) (funExt (λ ()))

SourceSentence TargetSentence : PureFormula zero → Ω♯ (ℓ-suc ℓ)
SourceSentence φ = FOL.Semantics.At._⊨_ 𝒜 (stableTruth _) ⊥₀ ⊥₀-rec [] φ
TargetSentence φ = FOL.Semantics.At._⊨_ ℬ (stableTruth _) ⊥₀ ⊥₀-rec [] φ

pure-sentence-agreement : (φ : PureFormula zero) → SourceSentence φ ≡ TargetSentence φ
pure-sentence-agreement φ = pure-agreement φ []

module FromZFC (model : Source.OrdinaryZFC) where

  private module Ground = Source.OrdinaryZFC model using ( axioms; equality-realizes; equality-reflects; point )

  equality-reflects : (b c : B) → ⟨ ZFStructure._≈ˢ_ ℬ b c ⟩♯ → b ≡ c
  equality-reflects b c equal = sym (target-roundtrip b)
    ∙ cong f (Ground.equality-reflects (g b) (g c)
      (subst ⟨_⟩♯ (sym (equality (g b) (g c)))
        (subst2 (λ x y → ⟨ ZFStructure._≈ˢ_ ℬ x y ⟩♯)
          (sym (target-roundtrip b)) (sym (target-roundtrip c)) equal)))
    ∙ target-roundtrip c

  equality-realizes : (b c : B) → b ≡ c → ⟨ ZFStructure._≈ˢ_ ℬ b c ⟩♯
  equality-realizes b c path = subst2 (λ x y → ⟨ ZFStructure._≈ˢ_ ℬ x y ⟩♯)
    (target-roundtrip b) (target-roundtrip c)
    (subst ⟨_⟩♯ (equality (g b) (g c)) (Ground.equality-realizes (g b) (g c) (cong g path)))

  ordinaryZFC : Target.OrdinaryZFC
  ordinaryZFC = record
    { point = f Ground.point
    ; equality-reflects = equality-reflects
    ; equality-realizes = equality-realizes
    ; axioms = λ axiom → subst ⟨_⟩♯ (pure-sentence-agreement (zfcSentence axiom)) (Ground.axioms axiom)
    }
