{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinaryOperations {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.AxiomSyntax using ( separationCore; collectionCore; replacementCore )
open import Forcing.OrdinaryTheory 𝒮
  using ( ModelsZF; ModelsZFC; OrdinaryZFC; close-out; separation-reading; collection-reading; replacement-reading )
import Forcing.ParameterSyntax
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; map¬¬ )
open Forcing.ParameterSyntax.Semantics 𝒮 using ( parameterize; module Parameters )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.Infinity 𝒮 using ( HasInfinity )
open import Forcing.Foundation 𝒮 using ( HasFoundation )
open import Forcing.Choice 𝒮 using ( HasChoice )
import Forcing.AxiomSyntax
import Forcing.Collection
import Forcing.Extraction as Extraction

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
private module Syntax = Forcing.AxiomSyntax using ( choice; collection; empty; extensionality; foundation; infinity; pairing; power; replacement; separation; union; zf )
private module Literal = At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (models : ModelsZF) (describes : DefinableDescription) where

  abstract

    extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b
    extensional {a} {b} agree = reflect a b (models Syntax.extensionality a b
      (λ x → subst ⟨_⟩♯ (agree x) , subst ⟨_⟩♯ (sym (agree x))))

    private
      uniquely : (Q : S → Ω♯ (ℓ-suc ℓ)) (φ : Formula S 1) → ((x : S) → Literal._⊨_ (x ∷ []) φ ≡ Q x)
               → ⟨ ¬¬♯ (SetOf Q) ⟩♯ → isContr (SetOf Q)
      uniquely = Extraction.uniquely 𝒮 describes extensional

      swap : Fin 2 → Fin 2
      swap zero = suc zero
      swap (suc zero) = zero

    hasEmpty : isContr (SetOf (λ _ → ⊥̃))
    hasEmpty = uniquely (λ _ → ⊥̃) ⊥̇ (λ _ → refl) (map¬¬
      (λ { (b , empty) → b , λ x → Ω♯≡ (empty x) ⊥*-rec }) (models Syntax.empty))

    hasPair : (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) ∨̄ (x ≈ˢ b)))
    hasPair a b = uniquely _ ((var zero ≐ con a) ∨̇ (var zero ≐ con b)) (λ _ → refl) (map¬¬
      (λ { (c , specification) → c , λ x → Ω♯≡ (fst (specification x)) (snd (specification x)) })
      (models Syntax.pairing a b))

    hasUnion : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)))
    hasUnion a = uniquely _ (∃̇ ((var zero ∈̇ con a) ∧̇ (var (suc zero) ∈̇ var zero))) (λ _ → refl) (map¬¬
      (λ { (b , specification) → b , λ x → Ω♯≡ (fst (specification x)) (snd (specification x)) })
      (models Syntax.union a))

    hasPower : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))
    hasPower a = uniquely _ (∀̇ ((var zero ∈̇ var (suc zero)) ⇒̇ (var zero ∈̇ con a))) (λ _ → refl) (map¬¬
      (λ { (b , specification) → b , λ x → Ω♯≡ (fst (specification x)) (snd (specification x)) })
      (models Syntax.power a))

    separateWithConstants : ∀ {κ} {K : Type κ} (ι : K → S) (a : S) (φ : Formula K 1)
      → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ At._⊨_ K ι (x ∷ []) φ))
    separateWithConstants ι a φ = uniquely _ ((var zero ∈̇ con a) ∧̇ mapFo ι φ)
      (λ x → cong ((x ∈ˢ a) ∧̃_) (⊨-map 𝒮 (stableTruth _) ι id φ (x ∷ []))) (map¬¬
      (λ { (b , specification) → b , λ x → Ω♯≡
        (λ hx → let body = fst (specification x) hx
                in fst body , subst ⟨_⟩♯ (reading (x ∷ [])) (snd body))
        (λ { (hx , body) → snd (specification x)
          (hx , subst ⟨_⟩♯ (sym (reading (x ∷ []))) body) }) })
      (subst ⟨_⟩♯ (separation-reading ψ δ)
        (close-out (separationCore ψ) (models (Syntax.separation m ψ)) δ) a))
      where open Parameters (parameterize ι φ) renaming ( size to m; values to δ; body to ψ )

    hasSeparation : (a : S) (φ : Formula S 1)
      → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ Literal._⊨_ (x ∷ []) φ))
    hasSeparation = separateWithConstants id

    collectWithConstants : ∀ {κ} {K : Type κ} (ι : K → S) (a : S) (φ : Formula K 2)
      → ⟨ Forcing.Collection.WithConstants.Total 𝒮 K ι φ a ⟩♯
      → ⟨ ∃̄[ b ∶ S ] Forcing.Collection.WithConstants.Collects 𝒮 K ι φ a b ⟩♯
    collectWithConstants ι a φ total = map¬¬
      (λ { (b , covered) → b , λ x hx → map¬¬
        (λ { (y , hy , body) → y , hy , subst ⟨_⟩♯ (reading (y ∷ x ∷ [])) body })
        (covered x hx) })
      (subst ⟨_⟩♯ (collection-reading ψ δ)
        (close-out (collectionCore ψ) (models (Syntax.collection m ψ)) δ) a
        (λ x hx → map¬¬ (λ { (y , body) → y , subst ⟨_⟩♯ (sym (reading (y ∷ x ∷ []))) body })
          (total x hx)))
      where open Parameters (parameterize ι φ) renaming ( size to m; values to δ; body to ψ )

    replaceWithConstants : ∀ {κ} {K : Type κ} (ι : K → S) (a : S) (φ : Formula K 2)
      → ((x y z : S) → ⟨ At._⊨_ K ι (y ∷ x ∷ []) φ ⟩♯
        → ⟨ At._⊨_ K ι (z ∷ x ∷ []) φ ⟩♯ → ⟨ y ≈ˢ z ⟩♯)
      → isContr (SetOf (λ y → ∃̄[ x ∶ S ] (x ∈ˢ a) ∧̃ At._⊨_ K ι (y ∷ x ∷ []) φ))
    replaceWithConstants ι a φ functional = uniquely _ (∃̇ ((var zero ∈̇ con a) ∧̇ renameFo swap (mapFo ι φ)))
      (λ y → cong (λ P → ∃̄[ x ∶ S ] P x) (funExt λ x → cong ((x ∈ˢ a) ∧̃_)
        (Sat.⊨-rename 𝒮 (stableTruth _) id swap (mapFo ι φ) (x ∷ y ∷ []) (y ∷ x ∷ []) (λ { zero → refl ; (suc zero) → refl })
          ∙ ⊨-map 𝒮 (stableTruth _) ι id φ (y ∷ x ∷ [])))) (map¬¬
      (λ { (b , specification) → b , λ y → Ω♯≡
        (λ hy → map¬¬ (λ { (x , hx , body) → x , hx ,
          subst ⟨_⟩♯ (reading (y ∷ x ∷ [])) body }) (fst (specification y) hy))
        (λ image → snd (specification y) (map¬¬ (λ { (x , hx , body) → x , hx ,
          subst ⟨_⟩♯ (sym (reading (y ∷ x ∷ []))) body }) image)) })
      (subst ⟨_⟩♯ (replacement-reading ψ δ)
        (close-out (replacementCore ψ) (models (Syntax.replacement m ψ)) δ)
        (λ x y z (hy , hz) → functional x y z
          (subst ⟨_⟩♯ (reading (y ∷ x ∷ [])) hy)
          (subst ⟨_⟩♯ (reading (z ∷ x ∷ [])) hz)) a))
      where open Parameters (parameterize ι φ) renaming ( size to m; values to δ; body to ψ )

    hasReplacement : (a : S) (φ : Formula S 2)
      → ((x y z : S) → ⟨ Literal._⊨_ (y ∷ x ∷ []) φ ⟩♯
        → ⟨ Literal._⊨_ (z ∷ x ∷ []) φ ⟩♯ → ⟨ y ≈ˢ z ⟩♯)
      → isContr (SetOf (λ y → ∃̄[ x ∶ S ] (x ∈ˢ a) ∧̃ Literal._⊨_ (y ∷ x ∷ []) φ))
    hasReplacement = replaceWithConstants id

    hasCollection : HasCollection
    hasCollection = collectWithConstants id

    hasInfinity : HasInfinity
    hasInfinity = models Syntax.infinity

    hasFoundation : HasFoundation
    hasFoundation = models Syntax.foundation

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; axioms )
  open FromTheory equality-reflects (λ axiom → axioms (Syntax.zf axiom)) describes public

  hasChoice : HasChoice
  hasChoice = axioms Syntax.choice
