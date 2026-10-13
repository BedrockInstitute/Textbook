{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.PartialFunctions {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _≐_; _∧̇_; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_; ℩; ℩-spec )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; unary; unary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Relation; Functional; relationAt; functionalAt )
open import Forcing.FiniteSets 𝒮 using ( Finite; finiteAt )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.Infinity 𝒮 using ( Empty )
open import Forcing.FiniteDeletion 𝒮 using ( Erase )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryFinite
import Forcing.GraphOperations
import Forcing.Products
import Forcing.PairProperties
import Forcing.FiniteUnions
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ¬̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

PartialFunction : S → S → S → Ω♯ (ℓ-suc ℓ)
PartialFunction X Y F = Relation X Y F ∧̃ Functional F

FiniteFunction : S → S → S → S → Ω♯ (ℓ-suc ℓ)
FiniteFunction ω X Y F = PartialFunction X Y F ∧̃ Finite ω F

Agree : S → S → Ω♯ (ℓ-suc ℓ)
Agree F G = ∀̃[ x ∶ S ] ∀̃[ y ∶ S ] ∀̃[ z ∶ S ] Entry x y F ⇒̃ (Entry x z G ⇒̃ (y ≈ˢ z))

agreeAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
agreeAt F G = ∀̇ (∀̇ (∀̇
  (entryAt (suc (suc zero)) (suc zero) (suc (suc (suc F))) ⇒̇
    (entryAt (suc (suc zero)) zero (suc (suc (suc G))) ⇒̇ (var (suc zero) ≐ var zero)))))

agree-reading : ∀ {n} (F G : Fin n) (γ : Vec S n)
  → (γ ⊨ agreeAt F G) ≡ Agree (lookup F γ) (lookup G γ)
agree-reading F G γ = Ω♯≡ (λ h → h) (λ h → h)

partialFunctionAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
partialFunctionAt X Y F = relationAt X Y F ∧̇ functionalAt F

finiteFunctionAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Fin n → Formula K n
finiteFunctionAt ω X Y F = partialFunctionAt X Y F ∧̇ finiteAt ω F

finiteFunction-reading : ∀ {n} (ω X Y F : Fin n) (γ : Vec S n)
  → (γ ⊨ finiteFunctionAt ω X Y F) ≡ FiniteFunction (lookup ω γ) (lookup X γ) (lookup Y γ) (lookup F γ)
finiteFunction-reading ω X Y F γ = Ω♯≡ (λ h → h) (λ h → h)

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using () renaming ( _⊨_ to _⊨ᵏ_ )

  finiteFunction-constant-reading : ∀ {n} (ω X Y F : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ finiteFunctionAt ω X Y F) ≡ FiniteFunction (lookup ω γ) (lookup X γ) (lookup Y γ) (lookup F γ)
  finiteFunction-constant-reading ω X Y F γ = Ω♯≡ (λ h → h) (λ h → h)

  agree-constant-reading : ∀ {n} (F G : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ agreeAt F G) ≡ Agree (lookup F γ) (lookup G γ)
  agree-constant-reading F G γ = Ω♯≡ (λ h → h) (λ h → h)

finiteFunctionFormula : S → S → S → Formula S 1
finiteFunctionFormula ω X Y = unary
  (finiteFunctionAt (suc zero) (suc (suc zero)) (suc (suc (suc zero))) zero) (ω ∷ X ∷ Y ∷ [])

finiteFunction-formula-reading : (ω X Y F : S)
  → ((F ∷ []) ⊨ finiteFunctionFormula ω X Y) ≡ FiniteFunction ω X Y F
finiteFunction-formula-reading ω X Y F = unary-reading
  (finiteFunctionAt (suc zero) (suc (suc zero)) (suc (suc (suc zero))) zero) (ω ∷ X ∷ Y ∷ []) F

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( hasPair; hasPower; hasSeparation; hasUnion; hasReplacement )
  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( cartesian; cartesian-reading )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( insert-reading; inserted-entry; insert )
  private module FiniteSets = Forcing.OrdinaryFinite.FromTheory 𝒮 reflect realize models describes using ( module OnNaturals )
  private module Unions = Forcing.FiniteUnions.FromTheory 𝒮 reflect realize models describes using ( combine-left; combine-reading; combine-right; module OnNaturals; combine )

  partial-bounded : (X Y F : S) → ⟨ PartialFunction X Y F ⟩♯ → ⟨ F ⊆ˢ Products.cartesian X Y ⟩♯
  partial-bounded X Y F partial p hp = subst ⟨_⟩♯ (sym (Products.cartesian-reading X Y p))
    (map¬¬ (λ { (x , values) → x , rec¬¬ (x ∈ˢ X) (λ { (y , hx , hy , pair) → hx }) values ,
      map¬¬ (λ { (y , hx , hy , pair) → y , hy , pair }) values }) (fst partial p hp))

  partial-subset : (X Y F G : S) → ⟨ PartialFunction X Y F ⟩♯ → ⟨ G ⊆ˢ F ⟩♯ → ⟨ PartialFunction X Y G ⟩♯
  partial-subset X Y F G partial subset = (λ p hp → fst partial p (subset p hp)) ,
    λ x y z (first , second) → snd partial x y z (into x y first , into x z second)
    where
    into : (x y : S) → ⟨ Entry x y G ⟩♯ → ⟨ Entry x y F ⟩♯
    into x y = map¬¬ (λ { (p , hp , pair) → p , subset p hp , pair })

  agree-restore : (F G R T a x y : S) → ⟨ KPair a x y ⟩♯ → ⟨ Functional F ⟩♯ → ⟨ Functional G ⟩♯
    → ⟨ a ∈ˢ F ⟩♯ → ⟨ a ∈ˢ G ⟩♯ → ⟨ Erase a F R ⟩♯ → ⟨ Erase a G T ⟩♯
    → ⟨ Agree R T ⟩♯ → ⟨ Agree F G ⟩♯
  agree-restore F G R T a x y pair functionF functionG ha hb erasedF erasedG agreeing u v w first second = byCases (u ≈ˢ x) (v ≈ˢ w)
    (λ same → realize v w
      (reflect v y (functionF x v y
        (subst (λ i → ⟨ Entry i v F ⟩♯) (reflect u x same) first , ∣ a , ha , pair ∣¬¬))
        ∙ sym (reflect w y (functionG x w y
          (subst (λ i → ⟨ Entry i w G ⟩♯) (reflect u x same) second , ∣ a , hb , pair ∣¬¬)))))
    λ different → agreeing u v w ((restricted different) F R erasedF v first) ((restricted different) G T erasedG w second)
    where
    restricted : ⟨ ¬̃ (u ≈ˢ x) ⟩♯ → (H J : S) → ⟨ Erase a H J ⟩♯ → (z : S) → ⟨ Entry u z H ⟩♯ → ⟨ Entry u z J ⟩♯
    restricted different H J erased z = map¬¬ (λ { (p , hp , incoming) → p ,
      snd (erased p) (hp , λ same → (different (realize u x
        (fst (Equality.kPair-injective a u z x y
          (subst (λ q → ⟨ KPair q u z ⟩♯) (reflect p a same) incoming) pair))))) , incoming })

  module OnSets (ω X Y : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    private module Finite = FiniteSets.OnNaturals ω natural using ( finite-empty; finite-insert; finite-subset )
    private module FiniteUnions = Unions.OnNaturals ω natural using ( finite-combine )
    private
      product = Products.cartesian X Y
      bound = ℩ (Sets.hasPower product)

    carrier : S
    carrier = ℩ (Sets.hasSeparation bound (finiteFunctionFormula ω X Y))

    carrier-reading : (F : S) → (F ∈ˢ carrier) ≡ FiniteFunction ω X Y F
    carrier-reading F = ℩-spec (Sets.hasSeparation bound (finiteFunctionFormula ω X Y)) F
      ∙ cong ((F ∈ˢ bound) ∧̃_) (finiteFunction-formula-reading ω X Y F)
      ∙ Ω♯≡ {A = (F ∈ˢ bound) ∧̃ FiniteFunction ω X Y F} {B = FiniteFunction ω X Y F}
        snd (λ h → subst ⟨_⟩♯ (sym (℩-spec (Sets.hasPower product) F)) (partial-bounded X Y F (fst h)) , h)

    empty-function : (E : S) → ⟨ Empty E ⟩♯ → ⟨ FiniteFunction ω X Y E ⟩♯
    empty-function E empty = ((λ p hp → ⊥*-rec (empty p hp)) ,
      λ x y z (hy , hz) → rec¬¬ (y ≈ˢ z) (λ { (p , hp , pair) → ⊥*-rec (empty p hp) }) hy) ,
      Finite.finite-empty E empty

    finite-subset : (F G : S) → ⟨ FiniteFunction ω X Y F ⟩♯ → ⟨ G ⊆ˢ F ⟩♯ → ⟨ FiniteFunction ω X Y G ⟩♯
    finite-subset F G finite subset = partial-subset X Y F G (fst finite) subset ,
      Finite.finite-subset F G subset (snd finite)

    module Merge (F G : S) (finiteF : ⟨ FiniteFunction ω X Y F ⟩♯)
      (finiteG : ⟨ FiniteFunction ω X Y G ⟩♯) (agreeing : ⟨ Agree F G ⟩♯) where

      graph : S
      graph = Unions.combine F G

      graph-reading : (p : S) → (p ∈ˢ graph) ≡ ((p ∈ˢ F) ∨̄ (p ∈ˢ G))
      graph-reading = Unions.combine-reading F G

      extends-left : ⟨ F ⊆ˢ graph ⟩♯
      extends-left = Unions.combine-left F G

      extends-right : ⟨ G ⊆ˢ graph ⟩♯
      extends-right = Unions.combine-right F G

      entry-reading : (x y : S) → Entry x y graph ≡ (Entry x y F ∨̄ Entry x y G)
      entry-reading x y = Ω♯≡
        (rec¬¬ (Entry x y F ∨̄ Entry x y G)
          (λ { (p , hp , pair) → map¬¬
            (λ { (inl old) → inl ∣ p , old , pair ∣¬¬ ; (inr old) → inr ∣ p , old , pair ∣¬¬ })
            (subst ⟨_⟩♯ (graph-reading p) hp) }))
        (rec¬¬ (Entry x y graph)
          (λ { (inl entry) → map¬¬ (λ { (p , hp , pair) → p , extends-left p hp , pair }) entry
             ; (inr entry) → map¬¬ (λ { (p , hp , pair) → p , extends-right p hp , pair }) entry }))

      private
        typed : ⟨ Relation X Y graph ⟩♯
        typed p hp = rec¬¬ (∃̄[ x ∶ S ] ∃̄[ y ∶ S ] (x ∈ˢ X) ∧̃ ((y ∈ˢ Y) ∧̃ KPair p x y))
          (λ { (inl old) → fst (fst finiteF) p old ; (inr old) → fst (fst finiteG) p old })
          (subst ⟨_⟩♯ (graph-reading p) hp)

        functional : ⟨ Functional graph ⟩♯
        functional x y z (first , second) = rec¬¬ (y ≈ˢ z)
          (λ { (inl old) → rec¬¬ (y ≈ˢ z)
            (λ { (inl other) → snd (fst finiteF) x y z (old , other)
               ; (inr other) → agreeing x y z old other })
            (subst ⟨_⟩♯ (entry-reading x z) second)
             ; (inr old) → rec¬¬ (y ≈ˢ z)
               (λ { (inl other) → realize y z (sym (reflect z y (agreeing x z y other old)))
                  ; (inr other) → snd (fst finiteG) x y z (old , other) })
               (subst ⟨_⟩♯ (entry-reading x z) second) })
          (subst ⟨_⟩♯ (entry-reading x y) first)

      finite-function : ⟨ FiniteFunction ω X Y graph ⟩♯
      finite-function = (typed , functional) , FiniteUnions.finite-combine F G (snd finiteF) (snd finiteG)

      member : ⟨ graph ∈ˢ carrier ⟩♯
      member = subst ⟨_⟩♯ (sym (carrier-reading graph)) finite-function

    module Insert (F x y : S) (finite : ⟨ FiniteFunction ω X Y F ⟩♯)
      (hx : ⟨ x ∈ˢ X ⟩♯) (hy : ⟨ y ∈ˢ Y ⟩♯)
      (fresh : (t : S) → ⟨ Entry x t F ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) where

      graph : S
      graph = Operations.insert F (Pairing.ordered x y)

      graph-reading : (p : S) → (p ∈ˢ graph) ≡ ((p ∈ˢ F) ∨̄ (p ≈ˢ Pairing.ordered x y))
      graph-reading = Operations.insert-reading F (Pairing.ordered x y)

      entry-reading : (u v : S) → Entry u v graph ≡ (Entry u v F ∨̄ ((u ≈ˢ x) ∧̃ (v ≈ˢ y)))
      entry-reading = Operations.inserted-entry F x y

      extends : ⟨ F ⊆ˢ graph ⟩♯
      extends p hp = subst ⟨_⟩♯ (sym (graph-reading p)) ∣ inl hp ∣¬¬

      inserted : ⟨ Entry x y graph ⟩♯
      inserted = subst ⟨_⟩♯ (sym (entry-reading x y)) ∣ inr (realize x x refl , realize y y refl) ∣¬¬

      private
        typed : ⟨ Relation X Y graph ⟩♯
        typed p hp = rec¬¬ (∃̄[ u ∶ S ] ∃̄[ v ∶ S ] (u ∈ˢ X) ∧̃ ((v ∈ˢ Y) ∧̃ KPair p u v))
          (λ { (inl old) → fst (fst finite) p old
             ; (inr equal) → ∣ x , ∣ y , hx , hy ,
               subst (λ q → ⟨ KPair q x y ⟩♯) (sym (reflect p (Pairing.ordered x y) equal)) (Pairing.ordered-pair x y) ∣¬¬ ∣¬¬ })
          (subst ⟨_⟩♯ (graph-reading p) hp)

        functional : ⟨ Functional graph ⟩♯
        functional u v t (first , second) = rec¬¬ (v ≈ˢ t)
          (λ { (inl old) → rec¬¬ (v ≈ˢ t)
            (λ { (inl other) → snd (fst finite) u v t (old , other)
               ; (inr (same , ty)) → ⊥*-rec (fresh v
                 (subst (λ a → ⟨ Entry a v F ⟩♯) (reflect u x same) old)) })
            (subst ⟨_⟩♯ (entry-reading u t) second)
             ; (inr (same , vy)) → rec¬¬ (v ≈ˢ t)
               (λ { (inl old) → ⊥*-rec (fresh t
                 (subst (λ a → ⟨ Entry a t F ⟩♯) (reflect u x same) old))
                  ; (inr (other , ty)) → realize v t (reflect v y vy ∙ sym (reflect t y ty)) })
               (subst ⟨_⟩♯ (entry-reading u t) second) })
          (subst ⟨_⟩♯ (entry-reading u v) first)

      finite-function : ⟨ FiniteFunction ω X Y graph ⟩♯
      finite-function = (typed , functional) , Finite.finite-insert F (Pairing.ordered x y) (snd finite)

      member : ⟨ graph ∈ˢ carrier ⟩♯
      member = subst ⟨_⟩♯ (sym (carrier-reading graph)) finite-function

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
