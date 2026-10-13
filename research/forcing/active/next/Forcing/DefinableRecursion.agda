{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.DefinableRecursion {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; unary; unary-reading; binary; binary-reading )
open import Forcing.RecursionSyntax 𝒮 using ( Result; Coverage; module WithRelation )
import Forcing.OrdinaryOperations
import Forcing.GraphOperations
import Forcing.PairProperties

open import Forcing.Extraction 𝒮 using ( rec≡; DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Induction : (D : S) → Formula S 2 → Type (ℓ-suc ℓ)
Induction D ρ = (ψ : Formula S 1)
  → ((x : S) → ⟨ x ∈ˢ D ⟩♯
    → ((y : S) → ⟨ WithRelation.Before ρ y x ⟩♯ → ⟨ (y ∷ []) ⊨ ψ ⟩♯)
    → ⟨ (x ∷ []) ⊨ ψ ⟩♯)
  → (x : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ (x ∷ []) ⊨ ψ ⟩♯

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (D : S) (ρ : Formula S 2)
  (bounded : (x : S) → ⟨ x ∈ˢ D ⟩♯ → (y : S) → ⟨ WithRelation.Before ρ y x ⟩♯ → ⟨ y ∈ˢ D ⟩♯)
  (induction : Induction D ρ)
  (φ : Formula S 3) (operator : WithRelation.Operator ρ D φ) where

  open WithRelation ρ

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( hasCollection; hasPair; hasSeparation; hasUnion; hasReplacement )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( insert; insert-reading; inserted-entry; union; union-entry-in; union-entry-out; union-reading )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair )
  open Operations using ( union; union-reading; union-entry-in; union-entry-out; insert; insert-reading; inserted-entry )

  graph-domain : (F x t : S) → ⟨ Graph D φ F ⟩♯ → ⟨ Entry x t F ⟩♯ → ⟨ x ∈ˢ D ⟩♯
  graph-domain F x t good = rec¬¬ (x ∈ˢ D)
    (λ { (p , hp , pair) → rec¬¬ (x ∈ˢ D)
      (λ { (y , outputs) → rec¬¬ (x ∈ˢ D)
        (λ { (s , hy , pair′) → subst (λ a → ⟨ a ∈ˢ D ⟩♯)
          (sym (fst (Equality.kPair-injective p x t y s pair pair′))) hy }) outputs })
      (fst good p hp) })

  private
    uniqueFormula : Formula S 1
    uniqueFormula = unary (uniqueAt (suc zero) φ zero) (D ∷ [])

    uniqueFormula-reading : (x : S) → ((x ∷ []) ⊨ uniqueFormula) ≡ Unique D φ x
    uniqueFormula-reading x = unary-reading (uniqueAt (suc zero) φ zero) (D ∷ []) x
      ∙ unique-reading (suc zero) φ zero (x ∷ D ∷ [])

    all-unique : (x : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ Unique D φ x ⟩♯
    all-unique x hx = subst ⟨_⟩♯ (uniqueFormula-reading x)
      (induction uniqueFormula
        (λ y hy ih → subst ⟨_⟩♯ (sym (uniqueFormula-reading y))
          (step y hy (λ z hz → subst ⟨_⟩♯ (uniqueFormula-reading z) (ih z hz)))) x hx)
      where
      step : (x : S) → ⟨ x ∈ˢ D ⟩♯ → ((y : S) → ⟨ Before y x ⟩♯ → ⟨ Unique D φ y ⟩♯)
        → ⟨ Unique D φ x ⟩♯
      step x hx ih s t (hs , ht) = rec¬¬ (s ≈ˢ t)
        (λ { (F , goodF , rootF) → rec¬¬ (s ≈ˢ t)
          (λ { (G , goodG , rootG) → Operator.functional operator F x s t hx
            (fst (snd goodF x s rootF)) (snd (snd goodF x s rootF))
            (Operator.relocate operator G F x t hx
              (fst (snd goodG x t rootG)) (fst (snd goodF x s rootF))
              (λ y hy a b (ha , hb) → ih y hy a b
                (∣ G , goodG , ha ∣¬¬ , ∣ F , goodF , hb ∣¬¬))
              (snd (snd goodG x t rootG))) }) ht }) hs

  unique : (x s t : S) → ⟨ Check D φ x s ⟩♯ → ⟨ Check D φ x t ⟩♯ → s ≡ t
  unique x s t hs ht = reflect s t (all-unique x bound s t (hs , ht))
    where
    bound = rec¬¬ (x ∈ˢ D)
      (λ { (F , good , root) → graph-domain F x s good root }) hs

  union-good : (C : S) → ((F : S) → ⟨ F ∈ˢ C ⟩♯ → ⟨ Graph D φ F ⟩♯)
    → ⟨ Graph D φ (union C) ⟩♯
  union-good C good =
    (λ p hp → rec¬¬ (∃̄[ x ∶ S ] ∃̄[ t ∶ S ] (x ∈ˢ D) ∧̃ KPair p x t)
      (λ { (F , hF , hp) → fst (good F hF) p hp }) (subst ⟨_⟩♯ (union-reading C p) hp)) ,
    λ x t root → rec¬¬ (Step φ (union C) x t)
      (λ { (F , hF , rootF) → domain F hF (good F hF) x t rootF ,
        Operator.relocate operator F (union C) x t (graph-domain F x t (good F hF) rootF)
          (fst (snd (good F hF) x t rootF)) (domain F hF (good F hF) x t rootF)
          (λ y hy s a (hs , ha) → rec¬¬ (s ≈ˢ a)
            (λ { (G , hG , rootG) → realize s a (unique y s a
              ∣ F , good F hF , hs ∣¬¬ ∣ G , good G hG , rootG ∣¬¬) }) (union-entry-out C y a ha))
          (snd (snd (good F hF) x t rootF)) }) (union-entry-out C x t root)
    where
    domain : (F : S) → ⟨ F ∈ˢ C ⟩♯ → ⟨ Graph D φ F ⟩♯
      → (x t : S) → ⟨ Entry x t F ⟩♯ → ⟨ Domain (union C) x ⟩♯
    domain F hF goodF x t root y hy = map¬¬
      (λ { (s , hs) → s , union-entry-in C y s ∣ F , hF , hs ∣¬¬ })
      (fst (snd goodF x t root) y hy)

  adjoin : (F x t : S) → ⟨ Graph D φ F ⟩♯ → ⟨ x ∈ˢ D ⟩♯ → ⟨ Step φ F x t ⟩♯
    → ⟨ Check D φ x t ⟩♯
  adjoin F x t good hx next = ∣ G , graph ,
    subst ⟨_⟩♯ (sym (inserted-entry F x t x t))
      ∣ inr (realize x x refl , realize t t refl) ∣¬¬ ∣¬¬
    where
    p = Pairing.ordered x t
    G = insert F p

    old : (y s : S) → ⟨ Entry y s F ⟩♯ → ⟨ Entry y s G ⟩♯
    old y s entry = subst ⟨_⟩♯ (sym (inserted-entry F x t y s)) ∣ inl entry ∣¬¬

    agrees : (y s a : S) → ⟨ Entry y s G ⟩♯ → ⟨ Entry y a F ⟩♯ → s ≡ a
    agrees y s a hs ha = rec≡ reflect realize
      (λ { (inl entry) → unique y s a ∣ F , good , entry ∣¬¬ ∣ F , good , ha ∣¬¬
         ; (inr (yx , st)) → reflect s t st ∙ reflect t a
           (Operator.functional operator F x t a hx (fst next) (snd next)
             (snd (snd good x a (subst (λ v → ⟨ Entry v a F ⟩♯) (reflect y x yx) ha)))) })
      (subst ⟨_⟩♯ (inserted-entry F x t y s) hs)

    lifted : (y s : S) → ⟨ y ∈ˢ D ⟩♯ → ⟨ Step φ F y s ⟩♯ → ⟨ Step φ G y s ⟩♯
    lifted y s hy local = domain , Operator.relocate operator F G y s hy (fst local) domain
      (λ z hz a b (ha , hb) → realize a b (sym (agrees z b a hb ha))) (snd local)
      where
      domain : ⟨ Domain G y ⟩♯
      domain z hz = map¬¬ (λ { (a , ha) → a , old z a ha }) (fst local z hz)

    graph : ⟨ Graph D φ G ⟩♯
    graph =
      (λ q hq → rec¬¬ (∃̄[ y ∶ S ] ∃̄[ s ∶ S ] (y ∈ˢ D) ∧̃ KPair q y s)
        (λ { (inl hq) → fst good q hq
           ; (inr equal) → ∣ x , ∣ t , hx , subst (λ w → ⟨ KPair w x t ⟩♯)
             (sym (reflect q p equal)) (Pairing.ordered-pair x t) ∣¬¬ ∣¬¬ })
        (subst ⟨_⟩♯ (insert-reading F p q) hq)) ,
      λ y s entry → rec¬¬ (Step φ G y s)
        (λ { (inl oldEntry) → lifted y s (graph-domain F y s good oldEntry) (snd good y s oldEntry)
           ; (inr (yx , st)) → subst2 (λ a v → ⟨ Step φ G a v ⟩♯)
             (sym (reflect y x yx)) (sym (reflect s t st)) (lifted x t hx next) })
        (subst ⟨_⟩♯ (inserted-entry F x t y s) entry)

  private
    graphFormula : Formula S 1
    graphFormula = unary (graphAt (suc zero) φ zero) (D ∷ [])

    graphFormula-reading : (F : S) → ((F ∷ []) ⊨ graphFormula) ≡ Graph D φ F
    graphFormula-reading F = unary-reading (graphAt (suc zero) φ zero) (D ∷ []) F
      ∙ graph-reading (suc zero) φ zero (F ∷ D ∷ [])

    graphsSchema : Formula S 3
    graphsSchema = graphAt (suc (suc zero)) φ zero
      ∧̇ ∃̇ (entryAt (suc (suc zero)) zero (suc zero))

    graphsFormula : Formula S 2
    graphsFormula = binary graphsSchema (D ∷ [])

    graphs-reading : (F y : S) → ((F ∷ y ∷ []) ⊨ graphsFormula)
      ≡ (Graph D φ F ∧̃ (∃̄[ t ∶ S ] Entry y t F))
    graphs-reading F y = binary-reading graphsSchema (D ∷ []) F y
      ∙ cong (_∧̃ (∃̄[ t ∶ S ] Entry y t F))
        (graph-reading (suc (suc zero)) φ zero (F ∷ y ∷ D ∷ []))

    existsFormula : Formula S 1
    existsFormula = unary (existsAt (suc zero) φ zero) (D ∷ [])

    existsFormula-reading : (x : S) → ((x ∷ []) ⊨ existsFormula) ≡ (∃̄[ t ∶ S ] Check D φ x t)
    existsFormula-reading x = unary-reading (existsAt (suc zero) φ zero) (D ∷ []) x
      ∙ exists-reading (suc zero) φ zero (x ∷ D ∷ [])

    assemble : (A : S) → ((y : S) → ⟨ y ∈ˢ A ⟩♯
        → ⟨ ∃̄[ F ∶ S ] ((F ∷ y ∷ []) ⊨ graphsFormula) ⟩♯)
      → ⟨ ∃̄[ F ∶ S ] Graph D φ F ∧̃ Coverage F A ⟩♯
    assemble A total = map¬¬ build (Sets.hasCollection A graphsFormula total)
      where
      build : Σ[ C ∶ S ] ((y : S) → ⟨ y ∈ˢ A ⟩♯
          → ⟨ ∃̄[ F ∶ S ] (F ∈ˢ C) ∧̃ ((F ∷ y ∷ []) ⊨ graphsFormula) ⟩♯)
        → Σ[ F ∶ S ] ⟨ Graph D φ F ∧̃ Coverage F A ⟩♯
      build (C , collected) = F , union-good filtered good , domain
        where
        supplier = Sets.hasSeparation C graphFormula
        filtered = ℩ supplier
        F = union filtered

        good : (G : S) → ⟨ G ∈ˢ filtered ⟩♯ → ⟨ Graph D φ G ⟩♯
        good G hG = subst ⟨_⟩♯ (graphFormula-reading G) (snd (subst ⟨_⟩♯ (℩-spec supplier G) hG))

        domain : ⟨ Coverage F A ⟩♯
        domain y hy = rec¬¬ (∃̄[ t ∶ S ] Entry y t F)
          (λ { (G , hG , body) → include G hG (subst ⟨_⟩♯ (graphs-reading G y) body) }) (collected y hy)
          where
          include : (G : S) → ⟨ G ∈ˢ C ⟩♯
            → ⟨ Graph D φ G ∧̃ (∃̄[ t ∶ S ] Entry y t G) ⟩♯
            → ⟨ ∃̄[ t ∶ S ] Entry y t F ⟩♯
          include G hG (graph , entries) = map¬¬
            (λ { (t , entry) → t , union-entry-in filtered y t
              ∣ G , subst ⟨_⟩♯ (sym (℩-spec supplier G))
                (hG , subst ⟨_⟩♯ (sym (graphFormula-reading G)) graph) , entry ∣¬¬ }) entries

    predecessors : S → S
    predecessors x = ℩ (Sets.hasSeparation D (unary (beforeAt zero (suc zero)) (x ∷ [])))

    predecessor-reading : (x y : S) → (y ∈ˢ predecessors x)
      ≡ ((y ∈ˢ D) ∧̃ Before y x)
    predecessor-reading x y = ℩-spec supplier y
      ∙ cong ((y ∈ˢ D) ∧̃_) (unary-reading schema (x ∷ []) y
        ∙ before-reading zero (suc zero) (y ∷ x ∷ []))
      where
      schema = beforeAt zero (suc zero)
      supplier = Sets.hasSeparation D (unary schema (x ∷ []))

  exists : (x : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ ∃̄[ t ∶ S ] Check D φ x t ⟩♯
  exists x hx = subst ⟨_⟩♯ (existsFormula-reading x)
    (induction existsFormula
      (λ y hy ih → subst ⟨_⟩♯ (sym (existsFormula-reading y))
        (step y hy (λ z hz → subst ⟨_⟩♯ (existsFormula-reading z) (ih z hz)))) x hx)
    where
    step : (x : S) → ⟨ x ∈ˢ D ⟩♯
      → ((y : S) → ⟨ Before y x ⟩♯ → ⟨ ∃̄[ t ∶ S ] Check D φ y t ⟩♯)
      → ⟨ ∃̄[ t ∶ S ] Check D φ x t ⟩♯
    step x hx ih = rec¬¬ (∃̄[ t ∶ S ] Check D φ x t)
      (λ { (F , good , coverage) → next F good coverage }) (assemble (predecessors x) total)
      where
      next : (F : S) → ⟨ Graph D φ F ⟩♯ → ⟨ Coverage F (predecessors x) ⟩♯
        → ⟨ ∃̄[ t ∶ S ] Check D φ x t ⟩♯
      next F good coverage = map¬¬ (λ { (t , result) → t , adjoin F x t good hx (domain , result) })
        (Operator.total operator F x hx domain)
        where
        domain : ⟨ Domain F x ⟩♯
        domain y hy = coverage y (subst ⟨_⟩♯ (sym (predecessor-reading x y)) (bounded x hx y hy , hy))

      total : (y : S) → ⟨ y ∈ˢ predecessors x ⟩♯ → ⟨ ∃̄[ F ∶ S ] ((F ∷ y ∷ []) ⊨ graphsFormula) ⟩♯
      total y hy = rec¬¬ (∃̄[ F ∶ S ] ((F ∷ y ∷ []) ⊨ graphsFormula))
        (λ { (t , checked) → map¬¬ (λ { (F , good , entry) → F ,
          subst ⟨_⟩♯ (sym (graphs-reading F y)) (good , ∣ t , entry ∣¬¬) }) checked })
        (ih y (snd (subst ⟨_⟩♯ (predecessor-reading x y) hy)))

  complete : ⟨ ∃̄[ F ∶ S ] Graph D φ F ∧̃ Coverage F D ⟩♯
  complete = assemble D (λ x hx → rec¬¬ (∃̄[ F ∶ S ] ((F ∷ x ∷ []) ⊨ graphsFormula))
    (λ { (t , checked) → map¬¬ (λ { (F , good , entry) → F ,
      subst ⟨_⟩♯ (sym (graphs-reading F x)) (good , ∣ t , entry ∣¬¬) }) checked }) (exists x hx))
