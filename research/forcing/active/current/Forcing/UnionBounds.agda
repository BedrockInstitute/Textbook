{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.UnionBounds {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Function; Injection; CardinalLE; injectionAt )
open import Forcing.Products 𝒮 using ( Product )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.SetFunctions
import Forcing.Uniformization
import Forcing.Products
import Forcing.PairProperties
import Forcing.GraphOperations

open hPropView 𝒮
open At S id using ( _⊨_ )

Index : S → S → S → S → hProp ℓ
Index F G x q = ∃[ n ∶ S ] ∃[ k ∶ S ] ∃[ T ∶ S ] ∃[ j ∶ S ]
  KPair q n k ⊓ (Entry T n F ⊓ (Entry T j G ⊓ Entry x k j))

indexAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Fin n → Formula K n
indexAt F G x q = ∃̇ (∃̇ (∃̇ (∃̇
  (kPairAt (suc (suc (suc (suc q)))) (suc (suc (suc zero))) (suc (suc zero))
    ∧̇ (entryAt (suc zero) (suc (suc (suc zero))) (suc (suc (suc (suc F))))
      ∧̇ (entryAt (suc zero) zero (suc (suc (suc (suc G))))
        ∧̇ entryAt (suc (suc (suc (suc x)))) (suc (suc zero)) zero))))))

index-at-reading : ∀ {n} (F G x q : Fin n) (γ : Vec S n)
  → (γ ⊨ indexAt F G x q) ≡ Index (lookup F γ) (lookup G γ) (lookup x γ) (lookup q γ)
index-at-reading F G x q γ = refl

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  index-constant-reading : ∀ {n} (F G x q : Fin n) (γ : Vec S n)
    → At._⊨_ K ι γ (indexAt F G x q)
      ≡ Index (lookup F γ) (lookup G γ) (lookup x γ) (lookup q γ)
  index-constant-reading F G x q γ = refl

private
  injectionSchema : Formula S 3
  injectionSchema = injectionAt zero (suc (suc zero)) (suc zero)

  indexSchema : Formula S 4
  indexSchema = indexAt (suc (suc zero)) (suc (suc (suc zero))) zero (suc zero)

injectionFormula : S → Formula S 2
injectionFormula μ = binary injectionSchema (μ ∷ [])

injection-formula-reading : (μ T j : S)
  → ((T ∷ j ∷ []) ⊨ injectionFormula μ) ≡ Injection T μ j
injection-formula-reading μ T j = binary-reading injectionSchema (μ ∷ []) T j

indexFormula : S → S → Formula S 2
indexFormula F G = binary indexSchema (F ∷ G ∷ [])

index-formula-reading : (F G x q : S)
  → ((x ∷ q ∷ []) ⊨ indexFormula F G) ≡ Index F G x q
index-formula-reading F G x q = binary-reading indexSchema (F ∷ G ∷ []) x q

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (choice : HasChoice) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( hasPair; hasPower; hasSeparation; hasUnion )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models using ( compose; entry-bounds )
  private module Selection = Forcing.Uniformization.FromTheory 𝒮 reflect realize models choice using ( uniformize-formula )
  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( cartesian; cartesian-reading )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( union; union-reading )
  open Products public using ( cartesian; cartesian-reading )
  open Graphs public using ( union; union-reading )

  module AtFamily (A U κ μ W F : S)
    (indexed : ⟨ Injection A κ F ⟩)
    (united : (x : S) → (x ∈ˢ U) ≡ (∃[ T ∶ S ] (T ∈ˢ A) ⊓ (x ∈ˢ T)))
    (small : (T : S) → ⟨ T ∈ˢ A ⟩ → ⟨ CardinalLE T μ ⟩)
    (product : (q : S) → (q ∈ˢ W) ≡ Product κ μ q) where

    candidates : S
    candidates = ℩ (Sets.hasPower (cartesian U μ))

    private
      candidate-total : (T : S) → ⟨ T ∈ˢ A ⟩
        → ⟨ ∃[ j ∶ S ] (j ∈ˢ candidates) ⊓ ((T ∷ j ∷ []) ⊨ injectionFormula μ) ⟩
      candidate-total T hT = map₁ (λ { (j , injection) → j ,
        subst ⟨_⟩ (sym (℩-spec (Sets.hasPower (cartesian U μ)) j))
          (λ p hp → rec₁ ⟨ p ∈ˢ cartesian U μ ⟩isProp
            (λ { (x , values) → map-in x values }) (fst (fst injection) p hp)) ,
        subst ⟨_⟩ (sym (injection-formula-reading μ T j)) injection }) (small T hT)
        where
        map-in : (x : S) {p : S}
          → ⟨ ∃[ n ∶ S ] (x ∈ˢ T) ⊓ ((n ∈ˢ μ) ⊓ KPair p x n) ⟩
          → ⟨ p ∈ˢ cartesian U μ ⟩
        map-in x {p} = rec₁ ⟨ p ∈ˢ cartesian U μ ⟩isProp
          (λ { (n , hx , hn , pair) → subst ⟨_⟩ (sym (cartesian-reading U μ p))
            ∣ x , subst ⟨_⟩ (sym (united x)) ∣ T , hT , hx ∣₁ , ∣ n , hn , pair ∣₁ ∣₁ })

    selectors : ⟨ ∃[ G ∶ S ] Function A candidates G ⊓
      (∀[ T ∶ S ] ∀[ j ∶ S ] Entry T j G ⇒ Injection T μ j) ⟩
    selectors = map₁ (λ { (G , function , correct) → G , function ,
      λ T j entry → subst ⟨_⟩ (injection-formula-reading μ T j) (correct T j entry) })
      (Selection.uniformize-formula A candidates (injectionFormula μ) candidate-total)

    module AtSelectors (G : S) (functionG : ⟨ Function A candidates G ⟩)
      (selected : (T j : S) → ⟨ Entry T j G ⟩ → ⟨ Injection T μ j ⟩) where

      private
        total : (x : S) → ⟨ x ∈ˢ U ⟩
          → ⟨ ∃[ q ∶ S ] (q ∈ˢ W) ⊓ ((x ∷ q ∷ []) ⊨ indexFormula F G) ⟩
        total x hx = rec₁ ⟨ ∃[ q ∶ S ] (q ∈ˢ W) ⊓ ((x ∷ q ∷ []) ⊨ indexFormula F G) ⟩isProp
          (λ { (T , hT , hxT) → rec₁ ⟨ ∃[ q ∶ S ] (q ∈ˢ W) ⊓ ((x ∷ q ∷ []) ⊨ indexFormula F G) ⟩isProp
            (λ { (n , hnT) → rec₁ ⟨ ∃[ q ∶ S ] (q ∈ˢ W) ⊓ ((x ∷ q ∷ []) ⊨ indexFormula F G) ⟩isProp
              (λ { (j , hTj) → map₁ (λ { (k , hxk) →
                let q = Pairing.ordered n k
                    pair = Pairing.ordered-pair n k
                    hn = snd (Functions.entry-bounds A κ F T n (fst (fst indexed)) hnT)
                    hk = snd (Functions.entry-bounds T μ j x k (fst (fst (selected T j hTj))) hxk)
                in q , subst ⟨_⟩ (sym (product q)) ∣ n , hn , ∣ k , hk , pair ∣₁ ∣₁ ,
                  subst ⟨_⟩ (sym (index-formula-reading F G x q))
                    ∣ n , ∣ k , ∣ T , ∣ j , pair , hnT , hTj , hxk ∣₁ ∣₁ ∣₁ ∣₁ })
                (fst (snd (fst (selected T j hTj))) x hxT) }) (fst (snd functionG) T hT) })
            (fst (snd (fst indexed)) T hT) }) (subst ⟨_⟩ (united x) hx)

        matching : (x y q n k T j m l V e : S)
          → ⟨ KPair q n k ⟩ → ⟨ Entry T n F ⟩ → ⟨ Entry T j G ⟩ → ⟨ Entry x k j ⟩
          → ⟨ KPair q m l ⟩ → ⟨ Entry V m F ⟩ → ⟨ Entry V e G ⟩ → ⟨ Entry y l e ⟩
          → ⟨ x ≈ˢ y ⟩
        matching x y q n k T j m l V e pair hnT hTj hxk other hmV hVe hyl =
          snd (selected T j hTj) x y k (hxk ,
            subst (λ a → ⟨ Entry y k a ⟩) (sym sameGraph)
              (subst (λ a → ⟨ Entry y a e ⟩) (sym (snd samePair)) hyl))
          where
          samePair = Equality.kPair-injective q n k m l pair other
          sameSource = reflect T V (snd indexed T V n
            (hnT , subst (λ a → ⟨ Entry V a F ⟩) (sym (fst samePair)) hmV))
          sameGraph = reflect j e (snd (snd functionG) T j e
            (hTj , subst (λ a → ⟨ Entry a e G ⟩) (sym sameSource) hVe))

        equal-inputs : (x y q : S) → ⟨ Index F G x q ⟩ → ⟨ Index F G y q ⟩ → ⟨ x ≈ˢ y ⟩
        equal-inputs x y q first second = rec₁ ⟨ x ≈ˢ y ⟩isProp
          (λ { (n , restN) → rec₁ ⟨ x ≈ˢ y ⟩isProp
            (λ { (k , restK) → rec₁ ⟨ x ≈ˢ y ⟩isProp
              (λ { (T , restT) → rec₁ ⟨ x ≈ˢ y ⟩isProp
                (λ { (j , pair , hnT , hTj , hxk) → rec₁ ⟨ x ≈ˢ y ⟩isProp
                  (λ { (m , restM) → rec₁ ⟨ x ≈ˢ y ⟩isProp
                    (λ { (l , restL) → rec₁ ⟨ x ≈ˢ y ⟩isProp
                      (λ { (V , restV) → rec₁ ⟨ x ≈ˢ y ⟩isProp
                        (λ { (e , other , hmV , hVe , hyl) →
                          matching x y q n k T j m l V e pair hnT hTj hxk other hmV hVe hyl }) restV }) restL })
                    restM }) second }) restT }) restK }) restN }) first

      bound : ⟨ CardinalLE U W ⟩
      bound = map₁ (λ { (H , function , correct) → H , function ,
        λ x y q (hx , hy) → equal-inputs x y q
          (subst ⟨_⟩ (index-formula-reading F G x q) (correct x q hx))
          (subst ⟨_⟩ (index-formula-reading F G y q) (correct y q hy)) })
        (Selection.uniformize-formula U W (indexFormula F G) total)

    bound : ⟨ CardinalLE U W ⟩
    bound = rec₁ ⟨ CardinalLE U W ⟩isProp
      (λ { (G , function , correct) → AtSelectors.bound G function correct }) selectors

  union-bound : (A U κ μ W : S) → ⟨ CardinalLE A κ ⟩
    → ((x : S) → (x ∈ˢ U) ≡ (∃[ T ∶ S ] (T ∈ˢ A) ⊓ (x ∈ˢ T)))
    → ((T : S) → ⟨ T ∈ˢ A ⟩ → ⟨ CardinalLE T μ ⟩)
    → ((q : S) → (q ∈ˢ W) ≡ Product κ μ q) → ⟨ CardinalLE U W ⟩
  union-bound A U κ μ W indexed united small product = rec₁ ⟨ CardinalLE U W ⟩isProp
    (λ { (F , injection) → AtFamily.bound A U κ μ W F injection united small product }) indexed

  actual-union-bound : (A κ μ : S) → ⟨ CardinalLE A κ ⟩
    → ((T : S) → ⟨ T ∈ˢ A ⟩ → ⟨ CardinalLE T μ ⟩)
    → ⟨ CardinalLE (union A) (cartesian κ μ) ⟩
  actual-union-bound A κ μ indexed small = union-bound A (union A) κ μ (cartesian κ μ)
    indexed (union-reading A) small (cartesian-reading κ μ)

  compressed-union-bound : (A κ μ C : S) → ⟨ CardinalLE A κ ⟩
    → ((T : S) → ⟨ T ∈ˢ A ⟩ → ⟨ CardinalLE T μ ⟩)
    → ⟨ CardinalLE (cartesian κ μ) C ⟩ → ⟨ CardinalLE (union A) C ⟩
  compressed-union-bound A κ μ C indexed small compressed = rec₁ ⟨ CardinalLE (union A) C ⟩isProp
    (λ { (F , first) → rec₁ ⟨ CardinalLE (union A) C ⟩isProp
      (λ { (G , second) → Functions.compose (union A) (cartesian κ μ) C F G first second }) compressed })
    (actual-union-bound A κ μ indexed small)

module FromZFC (model : OrdinaryZFC) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) (axioms Forcing.AxiomSyntax.choice) public
