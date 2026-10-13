{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CheckRecursion {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _≐_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; unary; unary-reading; binary; binary-reading )
open import Forcing.CheckSyntax 𝒮 using ( Weighted; Step; Graph; Check; weightedAt; graphAt; checkAt )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.Names 𝒮 using ( Name; SupportEntry )
import Forcing.PairProperties
import Forcing.Products
import Forcing.GraphOperations
import Forcing.NameWeights

open import Forcing.Extraction 𝒮 using ( rec≡ )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Body : S → S → S → Ω♯ (ℓ-suc ℓ)
Body b x p = ∃̄[ y ∶ S ] (y ∈ˢ x) ∧̃ (∃̄[ s ∶ S ] Check b y s ∧̃ KPair p s b)

Unique : S → S → Ω♯ (ℓ-suc ℓ)
Unique b x = ∀̃[ s ∶ S ] ∀̃[ t ∶ S ] (Check b x s ∧̃ Check b x t) ⇒̃ (s ≈ˢ t)

private
  i₀ i₁ i₂ i₃ : Fin 4
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))

  uniqueSchema : Formula S 2
  uniqueSchema = ∀̇ (∀̇ ((checkAt i₃ i₂ i₁ ∧̇ checkAt i₃ i₂ i₀) ⇒̇ (var i₁ ≐ var i₀)))

uniqueFormula : S → Formula S 1
uniqueFormula b = unary uniqueSchema (b ∷ [])

unique-reading : (b x : S) → ((x ∷ []) ⊨ uniqueFormula b) ≡ Unique b x
unique-reading b x = unary-reading uniqueSchema (b ∷ []) x

module WithInduction
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (induction : MembershipInduction) where

  unique : (b x s t : S) → ⟨ Check b x s ⟩♯ → ⟨ Check b x t ⟩♯ → s ≡ t
  unique b x s t hs ht = reflect s t (all x s t (hs , ht))
    where
    step : (x : S) → ((y : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ Unique b y ⟩♯) → ⟨ Unique b x ⟩♯
    step x ih s t (hs , ht) = rec¬¬ (s ≈ˢ t)
      (λ { (F , goodF , rootF) → rec¬¬ (s ≈ˢ t)
        (λ { (G , goodG , rootG) → realize s t (extensional
          (λ p → Ω♯≡ (into F G s t goodF goodG rootF rootG p)
            (into G F t s goodG goodF rootG rootF p))) }) ht }) hs
      where
      into : (F G s t : S) → ⟨ Graph b F ⟩♯ → ⟨ Graph b G ⟩♯
        → ⟨ Entry x s F ⟩♯ → ⟨ Entry x t G ⟩♯ → (p : S) → ⟨ p ∈ˢ s ⟩♯ → ⟨ p ∈ˢ t ⟩♯
      into F G s t goodF goodG rootF rootG p hp = rec¬¬ (p ∈ˢ t)
        (λ { (y , hy , outputs) → rec¬¬ (p ∈ˢ t)
          (λ { (a , ha , pair) → rec¬¬ (p ∈ˢ t)
            (λ { (c , hc) → snd (snd (snd goodG x t rootG) p)
              ∣ y , hy , ∣ c , hc , subst (λ w → ⟨ KPair p w b ⟩♯)
                (reflect a c (ih y hy a c (∣ F , goodF , ha ∣¬¬ , ∣ G , goodG , hc ∣¬¬))) pair ∣¬¬ ∣¬¬ })
            (fst (snd goodG x t rootG) y hy) }) outputs })
        (fst (snd (snd goodF x s rootF) p) hp)

    all : (x : S) → ⟨ Unique b x ⟩♯
    all x = subst ⟨_⟩♯ (unique-reading b x)
      (induction (uniqueFormula b) (λ y ih → subst ⟨_⟩♯ (sym (unique-reading b y))
        (step y (λ z hz → subst ⟨_⟩♯ (unique-reading b z) (ih z hz)))) x)

  member-out : (b x t p : S) → ⟨ Check b x t ⟩♯ → ⟨ p ∈ˢ t ⟩♯ → ⟨ Body b x p ⟩♯
  member-out b x t p c hp = rec¬¬ (Body b x p)
    (λ { (F , good , root) → map¬¬ (λ { (y , hy , outputs) → y , hy ,
      map¬¬ (λ { (s , entry , pair) → s , ∣ F , good , entry ∣¬¬ , pair }) outputs })
      (fst (snd (snd good x t root) p) hp) }) c

  member-in : (b x t p : S) → ⟨ Check b x t ⟩♯ → ⟨ Body b x p ⟩♯ → ⟨ p ∈ˢ t ⟩♯
  member-in b x t p c body = rec¬¬ (p ∈ˢ t)
    (λ { (F , good , root) → rec¬¬ (p ∈ˢ t)
      (λ { (y , hy , outputs) → rec¬¬ (p ∈ˢ t)
        (λ { (s , checked , pair) → rec¬¬ (p ∈ˢ t)
          (λ { (a , entry) → snd (snd (snd good x t root) p)
            ∣ y , hy , ∣ a , entry , subst (λ w → ⟨ KPair p w b ⟩♯)
              (unique b y s a checked ∣ F , good , entry ∣¬¬) pair ∣¬¬ ∣¬¬ })
          (fst (snd good x t root) y hy) }) outputs }) body }) c

  member-reading : (b x t p : S) → ⟨ Check b x t ⟩♯ → (p ∈ˢ t) ≡ Body b x p
  member-reading b x t p checked = Ω♯≡
    (member-out b x t p checked) (member-in b x t p checked)

  module WithOperations
    (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
    (separate : (a : S) (φ : Formula S 1)
      → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
    (unite : (a : S)
      → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
    (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
    (collect : HasCollection) where

    private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( module WithPairing )
    private module Pairing = Equality.WithPairing pairing using ( ordered; ordered-pair; unordered; unordered-pair )
    private module Sets = Forcing.NameWeights.WithOperations 𝒮 reflect realize separate unite using ( entry-range; range; range-reading; union; union-reading )
    private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 reflect realize pairing separate unite using ( insert; insert-reading; inserted-entry; union-entry-in; union-entry-out )
    private module Products = Forcing.Products.WithOperations 𝒮 reflect realize pairing separate unite power using ( cartesian; cartesian-reading )

    open Graphs public using ( union-entry-out; union-entry-in )

    union-good : (b C : S) → ((F : S) → ⟨ F ∈ˢ C ⟩♯ → ⟨ Graph b F ⟩♯)
      → ⟨ Graph b (Sets.union C) ⟩♯
    union-good b C good =
      (λ p hp → rec¬¬ (∃̄[ x ∶ S ] ∃̄[ t ∶ S ] KPair p x t)
        (λ { (F , hF , hp) → fst (good F hF) p hp }) (subst ⟨_⟩♯ (Sets.union-reading C p) hp)) ,
      λ x t root → rec¬¬ (Step b (Sets.union C) x t)
        (λ { (F , hF , rootF) →
          (λ y hy → map¬¬ (λ { (s , entry) → s , union-entry-in C y s ∣ F , hF , entry ∣¬¬ })
            (fst (snd (good F hF) x t rootF) y hy)) ,
          (λ p →
            (λ hp → map¬¬ (λ { (y , hy , outputs) → y , hy , map¬¬
              (λ { (s , entry , pair) → s , union-entry-in C y s ∣ F , hF , entry ∣¬¬ , pair }) outputs })
              (fst (snd (snd (good F hF) x t rootF) p) hp)) ,
            rec¬¬ (p ∈ˢ t) (λ { (y , hy , outputs) → rec¬¬ (p ∈ˢ t)
              (λ { (s , entry , pair) → rec¬¬ (p ∈ˢ t)
                (λ { (H , hH , entryH) → rec¬¬ (p ∈ˢ t)
                  (λ { (a , entryF) → snd (snd (snd (good F hF) x t rootF) p)
                    ∣ y , hy , ∣ a , entryF , subst (λ w → ⟨ KPair p w b ⟩♯)
                      (unique b y s a ∣ H , good H hH , entryH ∣¬¬ ∣ F , good F hF , entryF ∣¬¬)
                      pair ∣¬¬ ∣¬¬ }) (fst (snd (good F hF) x t rootF) y hy) })
                (union-entry-out C y s entry) }) outputs })) })
        (union-entry-out C x t root)

    private
      open Graphs using ( insert; insert-reading; inserted-entry )

      step-unique : (b F x s t : S) → ⟨ Step b F x s ⟩♯ → ⟨ Step b F x t ⟩♯ → s ≡ t
      step-unique b F x s t hs ht = extensional (λ p → Ω♯≡
        (λ hp → snd (snd ht p) (fst (snd hs p) hp))
        (λ hp → snd (snd hs p) (fst (snd ht p) hp)))

    adjoin : (b F x t : S) → ⟨ Graph b F ⟩♯ → ⟨ Step b F x t ⟩♯ → ⟨ Check b x t ⟩♯
    adjoin b F x t good next = ∣ G , graph ,
      subst ⟨_⟩♯ (sym (inserted-entry F x t x t))
        ∣ inr (realize x x refl , realize t t refl) ∣¬¬ ∣¬¬
      where
      p = Pairing.ordered x t
      G = insert F p

      old : (y s : S) → ⟨ Entry y s F ⟩♯ → ⟨ Entry y s G ⟩♯
      old y s entry = subst ⟨_⟩♯ (sym (inserted-entry F x t y s)) ∣ inl entry ∣¬¬

      agrees : (y s a : S) → ⟨ Entry y s G ⟩♯ → ⟨ Entry y a F ⟩♯ → s ≡ a
      agrees y s a hs ha = rec≡ reflect realize
        (λ { (inl entry) → unique b y s a ∣ F , good , entry ∣¬¬ ∣ F , good , ha ∣¬¬
           ; (inr (yx , st)) → reflect s t st ∙ step-unique b F x t a next
               (snd good x a (subst (λ v → ⟨ Entry v a F ⟩♯) (reflect y x yx) ha)) })
        (subst ⟨_⟩♯ (inserted-entry F x t y s) hs)

      lifted : (y s : S) → ⟨ Step b F y s ⟩♯ → ⟨ Step b G y s ⟩♯
      lifted y s local =
        (λ z hz → map¬¬ (λ { (a , ha) → a , old z a ha }) (fst local z hz)) ,
        λ q →
          (λ hq → map¬¬ (λ { (z , hz , outputs) → z , hz , map¬¬
            (λ { (a , ha , pair) → a , old z a ha , pair }) outputs }) (fst (snd local q) hq)) ,
          rec¬¬ (q ∈ˢ s) (λ { (z , hz , outputs) → rec¬¬ (q ∈ˢ s)
            (λ { (a , ha , pair) → rec¬¬ (q ∈ˢ s)
              (λ { (c , hc) → snd (snd local q) ∣ z , hz , ∣ c , hc ,
                subst (λ w → ⟨ KPair q w b ⟩♯) (agrees z a c ha hc) pair ∣¬¬ ∣¬¬ })
              (fst local z hz) }) outputs })

      graph : ⟨ Graph b G ⟩♯
      graph =
        (λ q hq → rec¬¬ (∃̄[ y ∶ S ] ∃̄[ s ∶ S ] KPair q y s)
          (λ { (inl hq) → fst good q hq
             ; (inr equal) → ∣ x , ∣ t , subst (λ w → ⟨ KPair w x t ⟩♯)
                 (sym (reflect q p equal)) (Pairing.ordered-pair x t) ∣¬¬ ∣¬¬ })
          (subst ⟨_⟩♯ (insert-reading F p q) hq)) ,
        λ y s entry → rec¬¬ (Step b G y s)
          (λ { (inl oldEntry) → lifted y s (snd good y s oldEntry)
             ; (inr (yx , st)) → subst2 (λ a v → ⟨ Step b G a v ⟩♯)
                 (sym (reflect y x yx)) (sym (reflect s t st)) (lifted x t next) })
          (subst ⟨_⟩♯ (inserted-entry F x t y s) entry)

    private
      graphFormula : S → Formula S 1
      graphFormula b = unary (graphAt (suc zero) zero) (b ∷ [])

      graphFormula-reading : (b F : S) → ((F ∷ []) ⊨ graphFormula b) ≡ Graph b F
      graphFormula-reading b F = unary-reading (graphAt (suc zero) zero) (b ∷ []) F

      graphsSchema : Formula S 3
      graphsSchema = graphAt (suc (suc zero)) zero
        ∧̇ ∃̇ (entryAt (suc (suc zero)) zero (suc zero))

      graphsFormula : S → Formula S 2
      graphsFormula b = binary graphsSchema (b ∷ [])

      graphs-reading : (b F y : S)
        → ((F ∷ y ∷ []) ⊨ graphsFormula b) ≡ (Graph b F ∧̃ (∃̄[ t ∶ S ] Entry y t F))
      graphs-reading b F y = binary-reading graphsSchema (b ∷ []) F y

      weightedFormula : S → S → S → Formula S 1
      weightedFormula b F x = unary (weightedAt i₃ i₂ i₁ i₀) (x ∷ F ∷ b ∷ [])

      weightedFormula-reading : (b F x p : S)
        → ((p ∷ []) ⊨ weightedFormula b F x) ≡ Weighted b F x p
      weightedFormula-reading b F x p = unary-reading (weightedAt i₃ i₂ i₁ i₀) (x ∷ F ∷ b ∷ []) p

    stepName : S → S → S → S
    stepName b F x = ℩ (separate (Products.cartesian (Sets.range F) (Pairing.unordered b b))
      (weightedFormula b F x))

    step-name-reading : (b F x p : S) → (p ∈ˢ stepName b F x) ≡ Weighted b F x p
    step-name-reading b F x p = ℩-spec supplier p
      ∙ cong ((p ∈ˢ pool) ∧̃_) (weightedFormula-reading b F x p)
      ∙ Ω♯≡ snd (λ h → bounded h , h)
      where
      pool = Products.cartesian (Sets.range F) (Pairing.unordered b b)
      supplier = separate pool (weightedFormula b F x)

      bounded : ⟨ Weighted b F x p ⟩♯ → ⟨ p ∈ˢ pool ⟩♯
      bounded = rec¬¬ (p ∈ˢ pool) (λ { (y , hy , outputs) →
        subst ⟨_⟩♯ (sym (Products.cartesian-reading (Sets.range F) (Pairing.unordered b b) p))
          (map¬¬ (λ { (s , entry , pair) → s , Sets.entry-range F y s entry ,
            ∣ b , fst (Pairing.unordered-pair b b) , pair ∣¬¬ }) outputs) })

    private
      existsSchema : Formula S 2
      existsSchema = ∃̇ (checkAt (suc (suc zero)) (suc zero) zero)

      existsFormula : S → Formula S 1
      existsFormula b = unary existsSchema (b ∷ [])

      exists-reading : (b x : S)
        → ((x ∷ []) ⊨ existsFormula b) ≡ (∃̄[ t ∶ S ] Check b x t)
      exists-reading b x = unary-reading existsSchema (b ∷ []) x

    exists : (b x : S) → ⟨ ∃̄[ t ∶ S ] Check b x t ⟩♯
    exists b x = subst ⟨_⟩♯ (exists-reading b x)
      (induction (existsFormula b) (λ y ih → subst ⟨_⟩♯ (sym (exists-reading b y))
        (step y (λ z hz → subst ⟨_⟩♯ (exists-reading b z) (ih z hz)))) x)
      where
      step : (x : S) → ((y : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ ∃̄[ t ∶ S ] Check b y t ⟩♯)
        → ⟨ ∃̄[ t ∶ S ] Check b x t ⟩♯
      step x ih = rec¬¬ (∃̄[ t ∶ S ] Check b x t) assembled
        (collect x (graphsFormula b) total)
        where
        total : (y : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ ∃̄[ F ∶ S ] ((F ∷ y ∷ []) ⊨ graphsFormula b) ⟩♯
        total y hy = rec¬¬ (∃̄[ F ∶ S ] ((F ∷ y ∷ []) ⊨ graphsFormula b))
          (λ { (t , checked) → map¬¬ (λ { (F , good , entry) → F ,
            subst ⟨_⟩♯ (sym (graphs-reading b F y)) (good , ∣ t , entry ∣¬¬) }) checked }) (ih y hy)

        assembled : Σ[ D ∶ S ] ((y : S) → ⟨ y ∈ˢ x ⟩♯
          → ⟨ ∃̄[ F ∶ S ] (F ∈ˢ D) ∧̃ ((F ∷ y ∷ []) ⊨ graphsFormula b) ⟩♯)
          → ⟨ ∃̄[ t ∶ S ] Check b x t ⟩♯
        assembled (D , collected) = ∣ t , adjoin b F x t good (domain , description) ∣¬¬
          where
          C = ℩ (separate D (graphFormula b))
          F = Sets.union C
          t = stepName b F x

          goodC : (G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ Graph b G ⟩♯
          goodC G hG = subst ⟨_⟩♯ (graphFormula-reading b G)
            (snd (subst ⟨_⟩♯ (℩-spec (separate D (graphFormula b)) G) hG))

          good : ⟨ Graph b F ⟩♯
          good = union-good b C goodC

          domain : (y : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ ∃̄[ s ∶ S ] Entry y s F ⟩♯
          domain y hy = rec¬¬ (∃̄[ s ∶ S ] Entry y s F)
            (λ { (G , hG , body) → let decoded = subst ⟨_⟩♯ (graphs-reading b G y) body
              in map¬¬ (λ { (s , entry) → s , union-entry-in C y s
              ∣ G , subst ⟨_⟩♯ (sym (℩-spec (separate D (graphFormula b)) G))
                (hG , subst ⟨_⟩♯ (sym (graphFormula-reading b G)) (fst decoded)) , entry ∣¬¬ })
                (snd decoded) }) (collected y hy)

          description : (p : S) → ⟨ ((p ∈ˢ t) ⇒̃ Weighted b F x p) ∧̃ (Weighted b F x p ⇒̃ (p ∈ˢ t)) ⟩♯
          description p = subst ⟨_⟩♯ (step-name-reading b F x p) ,
            subst ⟨_⟩♯ (sym (step-name-reading b F x p))

    name : (B b x t : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ Check b x t ⟩♯ → ⟨ Name B t ⟩♯
    name B b x t hb = rec¬¬ (Name B t) (λ { (F , good , root) →
      ∣ Sets.range F , Sets.entry-range F x t root ,
        (λ s hs p hp → rec¬¬ (SupportEntry B (Sets.range F) p)
          (λ { (y , entry) → rec¬¬ (SupportEntry B (Sets.range F) p)
            (λ { (z , hz , outputs) → map¬¬ (λ { (a , child , pair) → a ,
              ∣ b , pair , Sets.entry-range F z a child , hb ∣¬¬ }) outputs })
            (fst (snd (snd good y s entry) p) hp) })
          (subst ⟨_⟩♯ (Sets.range-reading F s) hs)) ∣¬¬ })
