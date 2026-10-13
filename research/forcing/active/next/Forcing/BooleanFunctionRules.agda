{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.BooleanFunctionRules {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; ∀̇∈; ∃̇∈ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; kPairAt )
open import Forcing.FunctionSyntax 𝒮 using ( functionAt; injectionAt )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
import Forcing.OrdinaryTheory
import Forcing.OrdinaryOperations
import Forcing.PairProperties
import Forcing.SetFunctions
import Forcing.UltrafilterConsequence
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

typedTotalAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
typedTotalAt A D F = ∀̇∈ (var A) (∃̇∈ (var (suc D)) (entryAt (suc zero) zero (suc (suc F))))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    private module Models = Forcing.UltrafilterConsequence.FromZFC.AtAlgebra 𝒮 model describes B L Cm Kc R reading using ( ValidName; module WithConstants )

    module WithConstants {κ} (K : Type κ) (ν : K → Models.ValidName) where

      private module Transfer = Models.WithConstants K ν using ( Consequence; forcing-on-names; Named; module Compiled )
      module Compiled = Transfer.Compiled using ( Forces; eq-reading; mem-reading )
      open Compiled using ( Forces )
      open Transfer using ( Named )

      private
        pair-consequence : ∀ {n} (s t x y : Fin n)
          → Transfer.Consequence (kPairAt s x y ∧̇ kPairAt t x y) (var s ≐ var t)
        pair-consequence s t x y 𝒯 theory sheafT ι η (left , right) = Equality.equality-realizes
          (lookup s η) (lookup t η)
          (Pairs.kpair-unique (lookup s η) (lookup t η) (lookup x η) (lookup y η) left right)
          where
          module Equality = Forcing.OrdinaryTheory.OrdinaryZFC theory using ( equality-realizes; equality-reflects )
          module Sets = Forcing.OrdinaryOperations.FromZFC 𝒯 theory sheafT using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
          module Pairs = Forcing.PairProperties.WithEquality.WithPairing.WithExtensionality 𝒯 Equality.equality-reflects Equality.equality-realizes Sets.hasPair Sets.extensional using ( kpair-unique; ordered-unique )

        entry-member-consequence : ∀ {n} (a x y F : Fin n)
          → Transfer.Consequence (kPairAt a x y ∧̇ entryAt x y F) (var a ∈̇ var F)
        entry-member-consequence a x y F 𝒯 theory sheafT ι η (pair , entry) = rec¬¬ (ZFStructure._∈ˢ_ 𝒯 (lookup a η) (lookup F η))
          (λ { (q , member , other) → subst
            (λ v → ⟨ ZFStructure._∈ˢ_ 𝒯 v (lookup F η) ⟩♯)
            (Pairs.kpair-unique q (lookup a η) (lookup x η) (lookup y η) other pair) member }) entry
          where
          module Equality = Forcing.OrdinaryTheory.OrdinaryZFC theory using ( equality-realizes; equality-reflects )
          module Sets = Forcing.OrdinaryOperations.FromZFC 𝒯 theory sheafT using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
          module Pairs = Forcing.PairProperties.WithEquality.WithPairing.WithExtensionality 𝒯 Equality.equality-reflects Equality.equality-realizes Sets.hasPair Sets.extensional using ( kpair-unique; ordered-unique )

        member-entry-consequence : ∀ {n} (a x y F : Fin n)
          → Transfer.Consequence (kPairAt a x y ∧̇ (var a ∈̇ var F)) (entryAt x y F)
        member-entry-consequence a x y F 𝒯 theory sheafT ι η (pair , member) = ∣ lookup a η , member , pair ∣¬¬

        typed-consequence : ∀ {n} (A D F : Fin n)
          → Transfer.Consequence (functionAt A D F) (typedTotalAt A D F)
        typed-consequence A D F 𝒯 theory sheafT ι η function x hx = map¬¬
          (λ { (y , entry) → y , snd (Functions.entry-bounds
            (lookup A η) (lookup D η) (lookup F η) x y (fst function) entry) , entry })
          (fst (snd function) x hx)
          where
          module Functions = Forcing.SetFunctions.FromZFC 𝒯 theory sheafT using ( entry-bounds; inclusion )

        injective-consequence : ∀ {n} (A D F x y v : Fin n)
          → Transfer.Consequence
              (injectionAt A D F ∧̇ (entryAt x v F ∧̇ entryAt y v F)) (var x ≐ var y)
        injective-consequence A D F x y v 𝒯 theory sheafT ι η (injection , left , right) =
          snd injection (lookup x η) (lookup y η) (lookup v η) (left , right)

      abstract
        opaque
         unfolding Forces
         pair-unique : ∀ {n} (s t x y : Fin n) (γ : Vec S n) → Named γ
           → (p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩♯
           → ⟨ Forces (kPairAt s x y) γ p ⟩♯ → ⟨ Forces (kPairAt t x y) γ p ⟩♯
           → ⟨ EqForce B R (fst (Lattice.⊥ᴮ L)) p (lookup s γ) (lookup t γ) ⟩♯
         pair-unique s t x y γ named p positive left right = subst ⟨_⟩♯
           (Compiled.eq-reading (var s) (var t) γ p)
           (Transfer.forcing-on-names (kPairAt s x y ∧̇ kPairAt t x y) (var s ≐ var t)
             (pair-consequence s t x y) γ named p positive (left , right))

        opaque
         unfolding Forces
         entry-membership : ∀ {n} (a x y F : Fin n) (γ : Vec S n) → Named γ
           → (p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩♯
           → ⟨ Forces (kPairAt a x y) γ p ⟩♯
           → Forces (entryAt x y F) γ p
             ≡ MemForce B R (fst (Lattice.⊥ᴮ L)) p (lookup a γ) (lookup F γ)
         entry-membership a x y F γ named p positive pair = Ω♯≡
           {A = Forces (entryAt x y F) γ p}
           {B = MemForce B R (fst (Lattice.⊥ᴮ L)) p (lookup a γ) (lookup F γ)}
           (λ entry → subst ⟨_⟩♯ (Compiled.mem-reading (var a) (var F) γ p)
             (Transfer.forcing-on-names (kPairAt a x y ∧̇ entryAt x y F) (var a ∈̇ var F)
               (entry-member-consequence a x y F) γ named p positive (pair , entry)))
           (λ member → Transfer.forcing-on-names (kPairAt a x y ∧̇ (var a ∈̇ var F))
             (entryAt x y F) (member-entry-consequence a x y F) γ named p positive
             (pair , subst ⟨_⟩♯ (sym (Compiled.mem-reading (var a) (var F) γ p)) member))

        typed-total : ∀ {n} (A D F : Fin n) (γ : Vec S n) → Named γ
          → (p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩♯
          → ⟨ Forces (functionAt A D F) γ p ⟩♯ → ⟨ Forces (typedTotalAt A D F) γ p ⟩♯
        typed-total A D F γ named p positive = Transfer.forcing-on-names
          (functionAt A D F) (typedTotalAt A D F) (typed-consequence A D F) γ named p positive

        opaque
         unfolding Forces
         injective : ∀ {n} (A D F x y v : Fin n) (γ : Vec S n) → Named γ
           → (p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩♯
           → ⟨ Forces (injectionAt A D F) γ p ⟩♯
           → ⟨ Forces (entryAt x v F) γ p ⟩♯ → ⟨ Forces (entryAt y v F) γ p ⟩♯
           → ⟨ EqForce B R (fst (Lattice.⊥ᴮ L)) p (lookup x γ) (lookup y γ) ⟩♯
         injective A D F x y v γ named p positive injection left right = subst ⟨_⟩♯
           (Compiled.eq-reading (var x) (var y) γ p)
           (Transfer.forcing-on-names (injectionAt A D F ∧̇ (entryAt x v F ∧̇ entryAt y v F))
             (var x ≐ var y) (injective-consequence A D F x y v) γ named p positive
             (injection , left , right))
