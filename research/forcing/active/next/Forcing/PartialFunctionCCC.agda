{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.PartialFunctionCCC {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; con; var; _≐_; _∧̇_; _⇒̇_; ∀̇_; ∀̇∈; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.Coding 𝒮 using ( Entry; KPair; kPairAt; entryAt; unary; unary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE; cardinalLEAt )
open import Forcing.PartialFunctions 𝒮 using ( PartialFunction; FiniteFunction; Agree; agreeAt; partialFunctionAt )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.FiniteDeletion 𝒮 using ( Erase )
open import Forcing.Fibers 𝒮 using ( Fiber )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.SetFunctions
import Forcing.PairProperties
import Forcing.PartialFunctions
import Forcing.FiniteFunctionOrder
import Forcing.FiniteDeletion
import Forcing.CountableBounds
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ¬̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

FunctionAntichain : S → Ω♯ (ℓ-suc ℓ)
FunctionAntichain A = ∀̃[ p ∶ S ] (p ∈ˢ A) ⇒̃
  (∀̃[ q ∶ S ] (q ∈ˢ A) ⇒̃ (Agree p q ⇒̃ (p ≈ˢ q)))

Bounded : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Bounded X Y n A = (∀̃[ p ∶ S ] (p ∈ˢ A) ⇒̃ (PartialFunction X Y p ∧̃ CardinalLE p n))
  ∧̃ FunctionAntichain A

CountableBound : S → S → S → S → Ω♯ (ℓ-suc ℓ)
CountableBound ω X Y n = ∀̃[ A ∶ S ] Bounded X Y n A ⇒̃ CardinalLE A ω

functionAntichainAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
functionAntichainAt A = ∀̇∈ (var A) (∀̇∈ (var (suc A))
  (agreeAt (suc zero) zero ⇒̇ (var (suc zero) ≐ var zero)))

boundedAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Fin n → Formula K n
boundedAt X Y n A = (∀̇∈ (var A)
  (partialFunctionAt (suc X) (suc Y) zero ∧̇ cardinalLEAt zero (suc n))) ∧̇ functionAntichainAt A

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using () renaming ( _⊨_ to _⊨ᵏ_ )

  antichain-reading : ∀ {n} (A : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ functionAntichainAt A) ≡ FunctionAntichain (lookup A γ)
  antichain-reading A γ = Ω♯≡ (λ h → h) (λ h → h)

  bounded-reading : ∀ {n} (X Y k A : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ boundedAt X Y k A) ≡ Bounded (lookup X γ) (lookup Y γ) (lookup k γ) (lookup A γ)
  bounded-reading X Y k A γ = Ω♯≡ (λ h → h) (λ h → h)

private
  boundSchema : Formula S 4
  boundSchema = ∀̇ (boundedAt (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) (suc zero) zero
    ⇒̇ cardinalLEAt zero (suc (suc zero)))

boundFormula : S → S → S → Formula S 1
boundFormula ω X Y = unary boundSchema (ω ∷ X ∷ Y ∷ [])

bound-reading : (ω X Y n : S) → ((n ∷ []) ⊨ boundFormula ω X Y) ≡ CountableBound ω X Y n
bound-reading ω X Y n = unary-reading boundSchema (ω ∷ X ∷ Y ∷ []) n

Cover : S → S → Ω♯ (ℓ-suc ℓ)
Cover j q = ∃̄[ c ∶ S ] ∃̄[ v ∶ S ] ∃̄[ x ∶ S ] ∃̄[ w ∶ S ]
  KPair j c v ∧̃ (KPair c x w ∧̃ Entry x v q)

coverAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
coverAt j q = ∃̇ (∃̇ (∃̇ (∃̇
  (kPairAt (suc (suc (suc (suc j)))) (suc (suc (suc zero))) (suc (suc zero)) ∧̇
    (kPairAt (suc (suc (suc zero))) (suc zero) zero ∧̇
      entryAt (suc zero) (suc (suc zero)) (suc (suc (suc (suc q)))))))))

cover-reading : (j q : S) → ((j ∷ q ∷ []) ⊨ coverAt zero (suc zero)) ≡ Cover j q
cover-reading j q = Ω♯≡ (λ h → h) (λ h → h)

private
  foldCover : {P : Ω♯ (ℓ-suc ℓ)} (j q : S)
    → ((c v x w : S) → ⟨ KPair j c v ⟩♯ → ⟨ KPair c x w ⟩♯ → ⟨ Entry x v q ⟩♯ → ⟨ P ⟩♯)
    → ⟨ Cover j q ⟩♯ → ⟨ P ⟩♯
  foldCover {P} j q use = rec¬¬ P (λ { (c , rest) → rec¬¬ P
    (λ { (v , rest) → rec¬¬ P (λ { (x , rest) → rec¬¬ P
      (λ { (w , pairJ , pairC , entry) → use c v x w pairJ pairC entry }) rest }) rest }) rest })

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( formula-induction; inductive-successor; inductive-zero; natural-unique; omega-natural; successor; zero-empty; zero-set; ω )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( compose; entry-bounds; inclusion; module Defined )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair; module WithExtensionality )
  private module Unique = Pairing.WithExtensionality Sets.extensional using ( ordered-unique )
  private module Maps = Forcing.PartialFunctions.FromTheory 𝒮 reflect realize models describes using ( agree-restore; partial-subset )
  private module Orders = Forcing.FiniteFunctionOrder.FromTheory 𝒮 reflect realize models describes using ( module OnSets )
  private module Deletion = Forcing.FiniteDeletion.FromTheory 𝒮 reflect realize models describes using ( delete-bound; erase-unique; module FamilyImage )
  private module CountableSets = Forcing.CountableBounds.FromTheory 𝒮 reflect realize models describes choice using ( cartesian-reading; module OnNaturals; cartesian )

  module OnSets (ω X Y : S) (natural : ⟨ NaturalNumbers ω ⟩♯) (smallY : ⟨ CardinalLE Y ω ⟩♯) where

    private module Countable = CountableSets.OnNaturals ω natural using ( countable-cover-bound; countable-product-bound; finite-countable-bound )
    private module Order = Orders.OnSets ω X Y natural using ( carrier; carrier-reading; common-extension; relation )

    private module Subsingleton (A : S) (same : (p q : S) → ⟨ p ∈ˢ A ⟩♯ → ⟨ q ∈ˢ A ⟩♯ → ⟨ p ≈ˢ q ⟩♯) where

      private module Graph = Functions.Defined A ω (var (suc zero) ≐ con Naturals.zero-set) using ( entry-reading; function; graph )

      bound : ⟨ CardinalLE A ω ⟩♯
      bound = ∣ Graph.graph , Graph.function
        (λ p hp → ∣ Naturals.zero-set , Naturals.inductive-zero ω (fst natural) , realize Naturals.zero-set Naturals.zero-set refl ∣¬¬)
        (λ p y z hp hy hz → realize y z
          (reflect y Naturals.zero-set hy ∙ sym (reflect z Naturals.zero-set hz))) ,
        (λ p q y (hp , hq) → same p q
          (fst (subst ⟨_⟩♯ (Graph.entry-reading p y) hp)) (fst (subst ⟨_⟩♯ (Graph.entry-reading q y) hq))) ∣¬¬

    private
      zero-case : ⟨ CountableBound ω X Y Naturals.zero-set ⟩♯
      zero-case A bounded = Subsingleton.bound A (λ p q hp hq → realize p q
        (Sets.extensional (λ c → Ω♯≡ (λ hc → ⊥*-rec (empty p hp c hc)) (λ hc → ⊥*-rec (empty q hq c hc)))))
        where
        empty : (p : S) → ⟨ p ∈ˢ A ⟩♯ → (c : S) → ⟨ c ∈ˢ p ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
        empty p hp c hc = rec¬¬ ⊥̃
          (λ { (F , injection) → rec¬¬ ⊥̃
            (λ { (v , entry) → Naturals.zero-empty v
              (snd (Functions.entry-bounds p Naturals.zero-set F c v (fst (fst injection)) entry)) })
            (fst (snd (fst injection)) c hc) }) (snd (fst bounded p hp))

    private module SharedEntry (n D a x v : S) (previous : ⟨ CountableBound ω X Y n ⟩♯) (bounded : ⟨ Bounded X Y (Naturals.successor n) D ⟩♯) (pair : ⟨ KPair a x v ⟩♯) (contains : (q : S) → ⟨ q ∈ˢ D ⟩♯ → ⟨ a ∈ˢ q ⟩♯) where

      private module Image = Deletion.FamilyImage D a contains using ( family-bound; image; image-reading )

      private
        image-bounded : ⟨ Bounded X Y n Image.image ⟩♯
        image-bounded = typed-bound , antichain
          where
          typed-bound : (r : S) → ⟨ r ∈ˢ Image.image ⟩♯ → ⟨ PartialFunction X Y r ∧̃ CardinalLE r n ⟩♯
          typed-bound r hr = rec¬¬ (PartialFunction X Y r ∧̃ CardinalLE r n)
            (λ { (q , hq , erased) → Maps.partial-subset X Y q r (fst (fst bounded q hq))
                (λ c hc → fst (fst (erased c) hc)) ,
              Deletion.delete-bound q r a n (snd (fst bounded q hq)) (contains q hq) erased })
            (subst ⟨_⟩♯ (Image.image-reading r) hr)

          antichain : ⟨ FunctionAntichain Image.image ⟩♯
          antichain r hr t ht agreeing = rec¬¬ (r ≈ˢ t)
            (λ { (q , hq , erasedR) → rec¬¬ (r ≈ˢ t)
              (λ { (p , hp , erasedT) →
                let same = snd bounded q hq p hp
                      (Maps.agree-restore q p r t a x v pair (snd (fst (fst bounded q hq)))
                        (snd (fst (fst bounded p hp))) (contains q hq) (contains p hp) erasedR erasedT agreeing)
                in realize r t (Deletion.erase-unique a q r erasedR
                  ∙ sym (Deletion.erase-unique a q t
                    (subst (λ z → ⟨ Erase a z t ⟩♯) (sym (reflect q p same)) erasedT))) })
              (subst ⟨_⟩♯ (Image.image-reading t) ht) }) (subst ⟨_⟩♯ (Image.image-reading r) hr)

      bound : ⟨ CardinalLE D ω ⟩♯
      bound = rec¬¬ (CardinalLE D ω)
        (λ { (F , first) → rec¬¬ (CardinalLE D ω)
          (λ { (G , second) → Functions.compose D Image.image ω F G first second }) (previous Image.image image-bounded) })
        Image.family-bound

    private module Successor (n : S) (hn : ⟨ n ∈ˢ ω ⟩♯) (previous : ⟨ CountableBound ω X Y n ⟩♯) where

      private module InFamily (A : S) (bounded : ⟨ Bounded X Y (Naturals.successor n) A ⟩♯) where

        private module NonemptyPoint (p : S) (hp : ⟨ p ∈ˢ A ⟩♯) (nonempty : ⟨ ∃̄[ c ∶ S ] c ∈ˢ p ⟩♯) where

          private
            J = CountableSets.cartesian p Y

            indexed : ⟨ CardinalLE J ω ⟩♯
            indexed = Countable.countable-product-bound p Y
              (Countable.finite-countable-bound p ∣ Naturals.successor n ,
                Naturals.inductive-successor ω (fst natural) n hn , snd (fst bounded p hp) ∣¬¬) smallY

          private module AtIndex (j c v x w : S) (pairJ : ⟨ KPair j c v ⟩♯) (pairC : ⟨ KPair c x w ⟩♯) where

            module AtFiber (D : S) (law : ⟨ Fiber (coverAt zero (suc zero)) A j D ⟩♯) where

              private
                reading : (q : S) → (q ∈ˢ D) ≡ ((q ∈ˢ A) ∧̃ Entry x v q)
                reading q = Ω♯≡ forward backward
                  where
                  forward : ⟨ q ∈ˢ D ⟩♯ → ⟨ (q ∈ˢ A) ∧̃ Entry x v q ⟩♯
                  forward hq = fst body , foldCover {P = Entry x v q} j q
                    (λ u t z y otherJ otherC entry →
                      let equalJ = Equality.kPair-injective j c v u t pairJ otherJ
                          equalC = Equality.kPair-injective c x w z y pairC
                            (subst (λ a → ⟨ KPair a z y ⟩♯) (sym (fst equalJ)) otherC)
                      in subst (λ a → ⟨ Entry a v q ⟩♯) (sym (fst equalC))
                        (subst (λ b → ⟨ Entry z b q ⟩♯) (sym (snd equalJ)) entry))
                    (subst ⟨_⟩♯ (cover-reading j q) (snd body))
                    where
                    body = fst (law q) hq

                  backward : ⟨ (q ∈ˢ A) ∧̃ Entry x v q ⟩♯ → ⟨ q ∈ˢ D ⟩♯
                  backward (hq , entry) = snd (law q) (hq , subst ⟨_⟩♯ (sym (cover-reading j q))
                    ∣ c , ∣ v , ∣ x , ∣ w , pairJ , pairC , entry ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬)

                a = Pairing.ordered x v

                contains : (q : S) → ⟨ q ∈ˢ D ⟩♯ → ⟨ a ∈ˢ q ⟩♯
                contains q hq = rec¬¬ (a ∈ˢ q)
                  (λ { (b , hb , pair) → subst (λ z → ⟨ z ∈ˢ q ⟩♯) (Unique.ordered-unique b x v pair) hb })
                  (snd (subst ⟨_⟩♯ (reading q) hq))

                reduced : ⟨ Bounded X Y (Naturals.successor n) D ⟩♯
                reduced = (λ q hq → fst bounded q (fst (subst ⟨_⟩♯ (reading q) hq))) ,
                  λ q hq r hr → snd bounded q (fst (subst ⟨_⟩♯ (reading q) hq)) r
                    (fst (subst ⟨_⟩♯ (reading r) hr))

              bound : ⟨ CardinalLE D ω ⟩♯
              bound = SharedEntry.bound n D a x v previous reduced (Pairing.ordered-pair x v) contains

          private
            small : (j : S) → ⟨ j ∈ˢ J ⟩♯ → (D : S) → ⟨ Fiber (coverAt zero (suc zero)) A j D ⟩♯
              → ⟨ CardinalLE D ω ⟩♯
            small j hj D law = rec¬¬ (CardinalLE D ω)
              (λ { (c , hc , rest) → rec¬¬ (CardinalLE D ω)
                (λ { (v , hv , pairJ) → rec¬¬ (CardinalLE D ω)
                  (λ { (x , values) → rec¬¬ (CardinalLE D ω)
                    (λ { (w , hx , hw , pairC) → AtIndex.AtFiber.bound j c v x w pairJ pairC D law }) values })
                  (fst (fst (fst bounded p hp)) c hc) }) rest })
              (subst ⟨_⟩♯ (CountableSets.cartesian-reading p Y j) hj)

            Hit : S → Ω♯ (ℓ-suc ℓ)
            Hit q = ∃̄[ c ∶ S ] ∃̄[ v ∶ S ] ∃̄[ x ∶ S ] ∃̄[ w ∶ S ]
              (c ∈ˢ p) ∧̃ ((v ∈ˢ Y) ∧̃ (KPair c x w ∧̃ Entry x v q))

            self-hit : ⟨ Hit p ⟩♯
            self-hit = rec¬¬ (Hit p)
              (λ { (c , hc) → rec¬¬ (Hit p)
                (λ { (x , rest) → map¬¬ (λ { (w , hx , hw , pair) →
                  c , ∣ w , ∣ x , ∣ w , hc , hw , pair , ∣ c , hc , pair ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ }) rest })
                (fst (fst (fst bounded p hp)) c hc) }) nonempty

            hit : (q : S) → ⟨ q ∈ˢ A ⟩♯ → ⟨ Hit q ⟩♯
            hit q hq = byCases (Hit q) (Hit q)
              (λ found → found)
              λ absent → ⊥*-rec (absent
                (subst (λ z → ⟨ Hit z ⟩♯) (reflect p q (same absent)) self-hit))
              where
              agreeing : ⟨ ¬̃ (Hit q) ⟩♯ → ⟨ Agree p q ⟩♯
              agreeing absent x y v first second = rec¬¬ (y ≈ˢ v)
                (λ { (c , hc , pair) → ⊥*-rec (absent ∣ c , ∣ v , ∣ x , ∣ y , hc ,
                  snd (Functions.entry-bounds X Y q x v (fst (fst (fst bounded q hq))) second) ,
                  pair , second ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬) }) first

              same : ⟨ ¬̃ (Hit q) ⟩♯ → ⟨ p ≈ˢ q ⟩♯
              same absent = snd bounded p hp q hq (agreeing absent)

            covered : (q : S) → ⟨ q ∈ˢ A ⟩♯
              → ⟨ ∃̄[ j ∶ S ] (j ∈ˢ J) ∧̃ ((j ∷ q ∷ []) ⊨ coverAt zero (suc zero)) ⟩♯
            covered q hq = rec¬¬ (∃̄[ j ∶ S ] (j ∈ˢ J) ∧̃ ((j ∷ q ∷ []) ⊨ coverAt zero (suc zero)))
              (λ { (c , rest) → rec¬¬ (∃̄[ j ∶ S ] (j ∈ˢ J) ∧̃ ((j ∷ q ∷ []) ⊨ coverAt zero (suc zero)))
                (λ { (v , rest) → rec¬¬ (∃̄[ j ∶ S ] (j ∈ˢ J) ∧̃ ((j ∷ q ∷ []) ⊨ coverAt zero (suc zero)))
                  (λ { (x , rest) → map¬¬ (λ { (w , hc , hv , pairC , entry) → Pairing.ordered c v ,
                    subst ⟨_⟩♯ (sym (CountableSets.cartesian-reading p Y (Pairing.ordered c v)))
                      ∣ c , hc , ∣ v , hv , Pairing.ordered-pair c v ∣¬¬ ∣¬¬ ,
                    subst ⟨_⟩♯ (sym (cover-reading (Pairing.ordered c v) q))
                      ∣ c , ∣ v , ∣ x , ∣ w , Pairing.ordered-pair c v , pairC , entry ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ }) rest }) rest }) rest })
              (hit q hq)

          bound : ⟨ CardinalLE A ω ⟩♯
          bound = Countable.countable-cover-bound J A (coverAt zero (suc zero)) indexed small covered

        private module AtPoint (p : S) (hp : ⟨ p ∈ˢ A ⟩♯) where

          bound : ⟨ CardinalLE A ω ⟩♯
          bound = byCases (∃̄[ c ∶ S ] c ∈ˢ p) (CardinalLE A ω)
            (λ nonempty → NonemptyPoint.bound p hp nonempty)
            λ absent → Subsingleton.bound A (λ q r hq hr → realize q r
              (sym (reflect p q ((same absent) q hq)) ∙ reflect p r ((same absent) r hr)))
            where
            same : ⟨ ¬̃ (∃̄[ c ∶ S ] c ∈ˢ p) ⟩♯ → (q : S) → ⟨ q ∈ˢ A ⟩♯ → ⟨ p ≈ˢ q ⟩♯
            same absent q hq = snd bounded p hp q hq (λ x y v first second → rec¬¬ (y ≈ˢ v)
              (λ { (c , hc , pair) → ⊥*-rec (absent ∣ c , hc ∣¬¬) }) first)

        bound : ⟨ CardinalLE A ω ⟩♯
        bound = byCases (∃̄[ p ∶ S ] p ∈ˢ A) (CardinalLE A ω)
          (λ nonempty → rec¬¬ (CardinalLE A ω) (λ { (p , hp) → AtPoint.bound p hp }) nonempty)
          λ absent → Subsingleton.bound A (λ p q hp hq → ⊥*-rec (absent ∣ p , hp ∣¬¬))

      result : ⟨ CountableBound ω X Y (Naturals.successor n) ⟩♯
      result A bounded = InFamily.bound A bounded

    bounded-countable : (n : S) → ⟨ n ∈ˢ ω ⟩♯ → ⟨ CountableBound ω X Y n ⟩♯
    bounded-countable n hn = subst ⟨_⟩♯ (bound-reading ω X Y n)
      (Naturals.formula-induction (boundFormula ω X Y)
        (subst ⟨_⟩♯ (sym (bound-reading ω X Y Naturals.zero-set)) zero-case)
        (λ k hk previous → subst ⟨_⟩♯ (sym (bound-reading ω X Y (Naturals.successor k)))
          (Successor.result k (subst (λ z → ⟨ k ∈ˢ z ⟩♯) same hk)
            (subst ⟨_⟩♯ (bound-reading ω X Y k) previous))) n
        (subst (λ z → ⟨ n ∈ˢ z ⟩♯) (sym same) hn))
      where
      same : Naturals.ω ≡ ω
      same = Naturals.natural-unique Naturals.ω ω Naturals.omega-natural natural

    antichain-countable : (A : S)
      → ((p : S) → ⟨ p ∈ˢ A ⟩♯ → ⟨ FiniteFunction ω X Y p ⟩♯)
      → ⟨ FunctionAntichain A ⟩♯ → ⟨ CardinalLE A ω ⟩♯
    antichain-countable A finite antichain = Countable.countable-cover-bound ω A
      (cardinalLEAt (suc zero) zero) (Functions.inclusion ω ω (λ n hn → hn)) small covered
      where
      small : (n : S) → ⟨ n ∈ˢ ω ⟩♯ → (D : S) → ⟨ Fiber (cardinalLEAt (suc zero) zero) A n D ⟩♯
        → ⟨ CardinalLE D ω ⟩♯
      small n hn D law = bounded-countable n hn D
        ((λ p hp → fst (finite p (fst (fst (law p) hp))) , snd (fst (law p) hp)) ,
          λ p hp q hq → antichain p (fst (fst (law p) hp)) q (fst (fst (law q) hq)))

      covered : (p : S) → ⟨ p ∈ˢ A ⟩♯
        → ⟨ ∃̄[ n ∶ S ] (n ∈ˢ ω) ∧̃ ((n ∷ p ∷ []) ⊨ cardinalLEAt (suc zero) zero) ⟩♯
      covered p hp = snd (finite p hp)

    countable-chain-condition : ⟨ CountableChainCondition ω Order.carrier Order.relation Order.carrier ⟩♯
    countable-chain-condition A (positive , antichain) = antichain-countable A
      (λ p hp → subst ⟨_⟩♯ (Order.carrier-reading p) (fst (positive p hp)))
      (λ p hp q hq agreeing → antichain p hp q hq
        (Order.common-extension p q (fst (positive p hp)) (fst (positive q hq)) agreeing))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
