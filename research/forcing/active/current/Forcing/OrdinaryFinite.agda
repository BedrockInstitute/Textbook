{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.OrdinaryFinite {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE )
open import Forcing.FiniteSets 𝒮 using ( Finite )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.Infinity 𝒮 using ( Empty )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.GraphOperations
import Forcing.SetFunctions

open hPropView 𝒮
open At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( hasPair; hasSeparation; hasUnion; hasReplacement )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models using ( inductive-successor; inductive-zero; natural-unique; no-self-member; omega-natural; successor; successor-spec; zero-set; ω )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models lem using ( omega-ordinal )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models using ( compose; entry-bounds; inclusion; restrict; module Defined )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( insert; insert-reading )
  open Operations public using ( insert; insert-reading )

  private
    insertSchema : Formula S 5
    insertSchema = ((var zero ≐ var (suc (suc zero))) ∧̇ (var (suc zero) ≐ var (suc (suc (suc zero)))))
      ∨̇ (((var zero ≐ var (suc (suc zero))) ⇒̇ ⊥̇) ∧̇ entryAt zero (suc zero) (suc (suc (suc (suc zero)))))

    insertFormula : S → S → S → Formula S 2
    insertFormula a n F = binary insertSchema (a ∷ n ∷ F ∷ [])

    Selected : S → S → S → S → S → hProp ℓ
    Selected a n F x y = ((x ≈ˢ a) ⊓ (y ≈ˢ n)) ⊔ (((x ≈ˢ a) ⇒ ⊥ {ℓ}) ⊓ Entry x y F)

    selected-reading : (a n F x y : S) → ((x ∷ y ∷ []) ⊨ insertFormula a n F) ≡ Selected a n F x y
    selected-reading a n F x y = binary-reading insertSchema (a ∷ n ∷ F ∷ []) x y

  module InsertBound (X a n F : S) (injection : ⟨ Injection X n F ⟩) where

    private
      Y = insert X a
      m = Naturals.successor n
    private module Graph = Functions.Defined Y m (insertFormula a n F) using ( entry-reading; function; graph )
    private
      original = fst injection

      n-in : ⟨ n ∈ˢ m ⟩
      n-in = subst ⟨_⟩ (sym (Naturals.successor-spec n n)) ∣ inr (realize n n refl) ∣₁

      total : (x : S) → ⟨ x ∈ˢ Y ⟩ → ⟨ ∃[ y ∶ S ] (y ∈ˢ m) ⊓ ((x ∷ y ∷ []) ⊨ insertFormula a n F) ⟩
      total x hx with lem (x ≈ˢ a)
      ... | yes same = ∣ n , n-in , subst ⟨_⟩ (sym (selected-reading a n F x n))
        ∣ inl (same , realize n n refl) ∣₁ ∣₁
      ... | no different = map₁ (λ { (y , entry) → y ,
        subst ⟨_⟩ (sym (Naturals.successor-spec n y)) ∣ inl
          (snd (Functions.entry-bounds X n F x y (fst original) entry)) ∣₁ ,
        subst ⟨_⟩ (sym (selected-reading a n F x y)) ∣ inr ((λ h → ⊥₀-rec (different h)) , entry) ∣₁ })
        (fst (snd original) x old)
        where
        old : ⟨ x ∈ˢ X ⟩
        old = rec₁ ⟨ x ∈ˢ X ⟩isProp
          (λ { (inl member) → member ; (inr same) → ⊥₀-rec (different same) })
          (subst ⟨_⟩ (insert-reading X a x) hx)

      unique-selected : (x y z : S) → ⟨ Selected a n F x y ⟩ → ⟨ Selected a n F x z ⟩ → ⟨ y ≈ˢ z ⟩
      unique-selected x y z first second = rec₁ ⟨ y ≈ˢ z ⟩isProp
        (λ { (inl (same , yn)) → rec₁ ⟨ y ≈ˢ z ⟩isProp
          (λ { (inl (other , zn)) → realize y z (reflect y n yn ∙ sym (reflect z n zn))
             ; (inr (different , entry)) → ⊥*-rec (different same) }) second
           ; (inr (different , entry)) → rec₁ ⟨ y ≈ˢ z ⟩isProp
             (λ { (inl (same , zn)) → ⊥*-rec (different same)
                ; (inr (other , incoming)) → snd (snd original) x y z (entry , incoming) }) second }) first

      injective-selected : (x y t : S) → ⟨ Selected a n F x t ⟩ → ⟨ Selected a n F y t ⟩ → ⟨ x ≈ˢ y ⟩
      injective-selected x y t first second = rec₁ ⟨ x ≈ˢ y ⟩isProp
        (λ { (inl (same , tn)) → rec₁ ⟨ x ≈ˢ y ⟩isProp
          (λ { (inl (other , equal)) → realize x y (reflect x a same ∙ sym (reflect y a other))
             ; (inr (different , entry)) → ⊥*-rec (last-impossible y t entry tn) }) second
           ; (inr (different , entry)) → rec₁ ⟨ x ≈ˢ y ⟩isProp
             (λ { (inl (same , tn)) → ⊥*-rec (last-impossible x t entry tn)
                ; (inr (other , incoming)) → snd injection x y t (entry , incoming) }) second }) first
        where
        last-impossible : (x t : S) → ⟨ Entry x t F ⟩ → ⟨ t ≈ˢ n ⟩ → ⟨ ⊥ {ℓ} ⟩
        last-impossible x t entry same = Naturals.no-self-member n
          (subst (λ v → ⟨ v ∈ˢ n ⟩) (reflect t n same)
            (snd (Functions.entry-bounds X n F x t (fst original) entry)))

    graph : S
    graph = Graph.graph

    graph-injection : ⟨ Injection Y m graph ⟩
    graph-injection = Graph.function total
      (λ x y z hx hy hz → unique-selected x y z
        (subst ⟨_⟩ (selected-reading a n F x y) hy) (subst ⟨_⟩ (selected-reading a n F x z) hz)) ,
      λ x y t (hx , hy) → injective-selected x y t
        (subst ⟨_⟩ (selected-reading a n F x t) (snd (snd (subst ⟨_⟩ (Graph.entry-reading x t) hx))))
        (subst ⟨_⟩ (selected-reading a n F y t) (snd (snd (subst ⟨_⟩ (Graph.entry-reading y t) hy))))

  insert-bound : (X a n : S) → ⟨ CardinalLE X n ⟩ → ⟨ CardinalLE (insert X a) (Naturals.successor n) ⟩
  insert-bound X a n = rec₁ ⟨ CardinalLE (insert X a) (Naturals.successor n) ⟩isProp
    (λ { (F , injection) → ∣ InsertBound.graph X a n F injection , InsertBound.graph-injection X a n F injection ∣₁ })

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩) where

    finite-empty : (E : S) → ⟨ Empty E ⟩ → ⟨ Finite ω E ⟩
    finite-empty E empty = ∣ Naturals.zero-set , Naturals.inductive-zero ω (fst natural) ,
      Functions.inclusion E Naturals.zero-set (λ x hx → ⊥*-rec (empty x hx)) ∣₁

    finite-insert : (X a : S) → ⟨ Finite ω X ⟩ → ⟨ Finite ω (insert X a) ⟩
    finite-insert X a = rec₁ ⟨ Finite ω (insert X a) ⟩isProp
      (λ { (n , hn , injection) → ∣ Naturals.successor n , Naturals.inductive-successor ω (fst natural) n hn ,
        insert-bound X a n injection ∣₁ })

    finite-subset : (X Y : S) → ⟨ Y ⊆ˢ X ⟩ → ⟨ Finite ω X ⟩ → ⟨ Finite ω Y ⟩
    finite-subset X Y subset = rec₁ ⟨ Finite ω Y ⟩isProp
      (λ { (n , hn , graphs) → ∣ n , hn , rec₁ ⟨ CardinalLE Y n ⟩isProp
        (λ { (F , injection) → Functions.restrict Y X n F subset injection }) graphs ∣₁ })

    finite-bound : (X Y : S) → ⟨ CardinalLE X Y ⟩ → ⟨ Finite ω Y ⟩ → ⟨ Finite ω X ⟩
    finite-bound X Y bound = rec₁ ⟨ Finite ω X ⟩isProp
      (λ { (n , hn , target) → ∣ n , hn , rec₁ ⟨ CardinalLE X n ⟩isProp
        (λ { (F , first) → rec₁ ⟨ CardinalLE X n ⟩isProp
          (λ { (G , second) → Functions.compose X Y n F G first second }) target }) bound ∣₁ })

    finite-countable : (X : S) → ⟨ Finite ω X ⟩ → ⟨ CardinalLE X ω ⟩
    finite-countable X = rec₁ ⟨ CardinalLE X ω ⟩isProp
      (λ { (n , hn , graphs) → rec₁ ⟨ CardinalLE X ω ⟩isProp
        (λ { (F , first) → rec₁ ⟨ CardinalLE X ω ⟩isProp
          (λ { (G , second) → Functions.compose X n ω F G first second })
          (Functions.inclusion n ω (ordinal-transitive ω
            (subst (λ w → ⟨ Ordinal w ⟩)
              (Naturals.natural-unique Naturals.ω ω Naturals.omega-natural natural) Ordinals.omega-ordinal) n hn)) }) graphs })

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) lem public
