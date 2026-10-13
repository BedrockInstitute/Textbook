{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CheckForcing {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _≐_; _∧̇_; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; unary; unary-reading )
open import Forcing.CheckSyntax 𝒮 using ( Check; checkAt; child )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce; belowAt; eqForceAt )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.CheckRecursion
import Forcing.CheckProperties
import Forcing.AtomicEquivalence
import Forcing.ConditionOrder
open import Forcing.Extraction 𝒮 using ( DefinableDescription; describe )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Reflection : S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Reflection B R z b x = ∀̃[ y ∶ S ] ∀̃[ s ∶ S ] ∀̃[ t ∶ S ] ∀̃[ p ∶ S ]
  (Check b x s ∧̃ (Check b y t ∧̃ (Below B R z p b ∧̃ EqForce B R z p s t))) ⇒̃ (x ≈ˢ y)

private
  i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ : Fin 9
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))
  i₅ = suc (suc (suc (suc (suc zero))))
  i₆ = suc (suc (suc (suc (suc (suc zero)))))
  i₇ = suc (suc (suc (suc (suc (suc (suc zero))))))
  i₈ = suc (suc (suc (suc (suc (suc (suc (suc zero)))))))

  reflectionSchema : Formula S 5
  reflectionSchema = ∀̇ (∀̇ (∀̇ (∀̇
    ((checkAt i₅ i₄ i₂ ∧̇ (checkAt i₅ i₃ i₁ ∧̇
      (belowAt i₈ i₇ i₆ i₀ i₅ ∧̇ eqForceAt i₈ i₇ i₆ i₀ i₂ i₁)))
      ⇒̇ (var i₄ ≐ var i₃)))))

reflectionFormula : S → S → S → S → Formula S 1
reflectionFormula B R z b = unary reflectionSchema (b ∷ z ∷ R ∷ B ∷ [])

reflection-reading : (B R z b x : S)
  → ((x ∷ []) ⊨ reflectionFormula B R z b) ≡ Reflection B R z b x
reflection-reading B R z b x = unary-reading reflectionSchema (b ∷ z ∷ R ∷ B ∷ []) x

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) (collect : HasCollection) (describes : DefinableDescription) where

  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 reflect realize extensional induction using ( unique; module WithOperations )
  private module Checks = Recursion.WithOperations pairing separate unite power collect using ( exists; name )
  private module Properties = Forcing.CheckProperties.WithOperations 𝒮 reflect realize extensional induction pairing using ( entry-in; entry-out )
  private module Equality = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  opaque
    checkWitness : (b x : S) → Σ[ t ∶ S ] ⟨ Check b x t ⟩♯
    checkWitness b x = describe describes (unary (checkAt (suc (suc zero)) (suc zero) zero) (x ∷ b ∷ []))
      (Recursion.unique b x) (Checks.exists b x)

    check : S → S → S
    check b x = fst (checkWitness b x)

    checked : (b x : S) → ⟨ Check b x (check b x) ⟩♯
    checked b x = snd (checkWitness b x)

    check-name : (B b x : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ Name B (check b x) ⟩♯
    check-name B b x hb = Checks.name B b x (check b x) hb (checked b x)

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Atomic = Equality.AtOrder B R z order using ( membership-entry; unfold )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl; below-trans )

    equality-reflects : (b : S) → ⟨ b ∈ˢ B ⟩♯ → (x y s t p : S)
      → ⟨ Check b x s ⟩♯ → ⟨ Check b y t ⟩♯
      → ⟨ Below B R z p b ⟩♯ → ⟨ EqForce B R z p s t ⟩♯ → x ≡ y
    equality-reflects b hb x y s t p hs ht hp equal = reflect x y (all x y s t p (hs , ht , hp , equal))
      where
      step : (x : S) → ((a : S) → ⟨ a ∈ˢ x ⟩♯ → ⟨ Reflection B R z b a ⟩♯)
        → ⟨ Reflection B R z b x ⟩♯
      step x ih y s t p (hs , ht , hp , equal) = realize x y (extensional
        (λ a → Ω♯≡ (forward a) (backward a)))
        where
        expanded = subst ⟨_⟩♯ (Atomic.unfold p s t
          (Checks.name B b x s hb hs) (Checks.name B b y t hb ht)) equal

        forward : (a : S) → ⟨ a ∈ˢ x ⟩♯ → ⟨ a ∈ˢ y ⟩♯
        forward a ha = rec¬¬ (a ∈ˢ y)
          (λ { (v , hv) → rec¬¬ (a ∈ˢ y)
            (λ { (r , rest) → rec¬¬ (a ∈ˢ y)
              (λ { (w , rest) → rec¬¬ (a ∈ˢ y)
                (λ { (c , hr , hw , hrc , same) → rec¬¬ (a ∈ˢ y)
                  (λ { (d , hd , checkedW) → subst (λ k → ⟨ k ∈ˢ y ⟩♯)
                    (sym (reflect a d (ih a ha d v w r (hv , checkedW ,
                      Conditions.below-trans b p r hb hr hp , same)))) hd })
                  (snd (Properties.entry-out b y t w c ht hw)) }) rest }) rest })
            (fst (snd expanded) v b
              (Properties.entry-in b x s v b hs (realize b b refl , ∣ a , ha , hv ∣¬¬))
              p (Conditions.below-refl p (fst hp) (fst (snd hp))) (snd (snd hp))) }) (child b x s a hs ha)

        backward : (a : S) → ⟨ a ∈ˢ y ⟩♯ → ⟨ a ∈ˢ x ⟩♯
        backward a ha = rec¬¬ (a ∈ˢ x)
          (λ { (v , hv) → rec¬¬ (a ∈ˢ x)
            (λ { (r , rest) → rec¬¬ (a ∈ˢ x)
              (λ { (w , rest) → rec¬¬ (a ∈ˢ x)
                (λ { (c , hr , hw , hrc , same) → rec¬¬ (a ∈ˢ x)
                  (λ { (d , hd , checkedW) → subst (λ k → ⟨ k ∈ˢ x ⟩♯)
                    (reflect d a (ih d hd a w v r (checkedW , hv ,
                      Conditions.below-trans b p r hb hr hp , same))) hd })
                  (snd (Properties.entry-out b x s w c hs hw)) }) rest }) rest })
            (snd (snd expanded) v b
              (Properties.entry-in b y t v b ht (realize b b refl , ∣ a , ha , hv ∣¬¬))
              p (Conditions.below-refl p (fst hp) (fst (snd hp))) (snd (snd hp))) }) (child b y t a ht ha)

      all : (x : S) → ⟨ Reflection B R z b x ⟩♯
      all x = subst ⟨_⟩♯ (reflection-reading B R z b x)
        (induction (reflectionFormula B R z b) (λ a ih → subst ⟨_⟩♯
          (sym (reflection-reading B R z b a))
          (step a (λ c hc → subst ⟨_⟩♯ (reflection-reading B R z b c) (ih c hc)))) x)

    membership-forces : (b : S) → ⟨ b ∈ˢ B ⟩♯ → (x y s t p : S)
      → ⟨ Check b x s ⟩♯ → ⟨ Check b y t ⟩♯ → ⟨ p ∈ˢ B ⟩♯
      → ⟨ Entry p b R ⟩♯ → ⟨ x ∈ˢ y ⟩♯ → ⟨ MemForce B R z p s t ⟩♯
    membership-forces b hb x y s t p hs ht hp hpb hxy = Atomic.membership-entry p s t b hp
      (Checks.name B b x s hb hs) hb
      (Properties.entry-in b y t s b ht (realize b b refl , ∣ x , hxy , hs ∣¬¬)) hpb

    membership-reflects : (b : S) → ⟨ b ∈ˢ B ⟩♯ → (x y s t p : S)
      → ⟨ Check b x s ⟩♯ → ⟨ Check b y t ⟩♯ → ⟨ Below B R z p b ⟩♯
      → ⟨ MemForce B R z p s t ⟩♯ → ⟨ x ∈ˢ y ⟩♯
    membership-reflects b hb x y s t p hs ht hp member = rec¬¬ (x ∈ˢ y)
      (λ { (r , rest) → rec¬¬ (x ∈ˢ y)
        (λ { (a , rest) → rec¬¬ (x ∈ˢ y)
          (λ { (c , hr , entry , hrc , equal) → rec¬¬ (x ∈ˢ y)
            (λ { (v , hv , checkedA) → subst (λ k → ⟨ k ∈ˢ y ⟩♯)
              (sym (equality-reflects b hb x v s a r hs checkedA
                (Conditions.below-trans b p r hb hr hp) equal)) hv })
            (snd (Properties.entry-out b y t a c ht entry)) }) rest }) rest })
      (snd member p (Conditions.below-refl p (fst hp) (fst (snd hp))))

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion; hasReplacement )
  private module Induction = Forcing.OrdinaryInduction.FromTheory 𝒮 reflect realize models describes using ( membership-induction )
  open WithOperations reflect realize Sets.extensional Sets.hasPair Sets.hasSeparation
    Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection describes public

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
