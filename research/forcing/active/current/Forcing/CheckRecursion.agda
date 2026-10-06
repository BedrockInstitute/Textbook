{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CheckRecursion {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _≐_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; unary; unary-reading; binary; binary-reading )
open import Forcing.CheckSyntax 𝒮 using ( Weighted; Step; Graph; Check; weightedAt; graphAt; checkAt )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.Names 𝒮 using ( Name; SupportEntry )
import Forcing.PairProperties
import Forcing.Products
import Forcing.GraphOperations
import Forcing.NameWeights

open hPropView 𝒮
open At S id using ( _⊨_ )

Body : S → S → S → hProp ℓ
Body b x p = ∃[ y ∶ S ] (y ∈ˢ x) ⊓ (∃[ s ∶ S ] Check b y s ⊓ KPair p s b)

Unique : S → S → hProp ℓ
Unique b x = ∀[ s ∶ S ] ∀[ t ∶ S ] (Check b x s ⊓ Check b x t) ⇒ (s ≈ˢ t)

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
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (induction : MembershipInduction) where

  unique : (b x s t : S) → ⟨ Check b x s ⟩ → ⟨ Check b x t ⟩ → s ≡ t
  unique b x s t hs ht = reflect s t (all x s t (hs , ht))
    where
    step : (x : S) → ((y : S) → ⟨ y ∈ˢ x ⟩ → ⟨ Unique b y ⟩) → ⟨ Unique b x ⟩
    step x ih s t (hs , ht) = rec₁ ⟨ s ≈ˢ t ⟩isProp
      (λ { (F , goodF , rootF) → rec₁ ⟨ s ≈ˢ t ⟩isProp
        (λ { (G , goodG , rootG) → realize s t (extensional
          (λ p → ⇔toPath (into F G s t goodF goodG rootF rootG p)
            (into G F t s goodG goodF rootG rootF p))) }) ht }) hs
      where
      into : (F G s t : S) → ⟨ Graph b F ⟩ → ⟨ Graph b G ⟩
        → ⟨ Entry x s F ⟩ → ⟨ Entry x t G ⟩ → (p : S) → ⟨ p ∈ˢ s ⟩ → ⟨ p ∈ˢ t ⟩
      into F G s t goodF goodG rootF rootG p hp = rec₁ ⟨ p ∈ˢ t ⟩isProp
        (λ { (y , hy , outputs) → rec₁ ⟨ p ∈ˢ t ⟩isProp
          (λ { (a , ha , pair) → rec₁ ⟨ p ∈ˢ t ⟩isProp
            (λ { (c , hc) → snd (snd (snd goodG x t rootG) p)
              ∣ y , hy , ∣ c , hc , subst (λ w → ⟨ KPair p w b ⟩)
                (reflect a c (ih y hy a c (∣ F , goodF , ha ∣₁ , ∣ G , goodG , hc ∣₁))) pair ∣₁ ∣₁ })
            (fst (snd goodG x t rootG) y hy) }) outputs })
        (fst (snd (snd goodF x s rootF) p) hp)

    all : (x : S) → ⟨ Unique b x ⟩
    all x = subst ⟨_⟩ (unique-reading b x)
      (induction (uniqueFormula b) (λ y ih → subst ⟨_⟩ (sym (unique-reading b y))
        (step y (λ z hz → subst ⟨_⟩ (unique-reading b z) (ih z hz)))) x)

  member-out : (b x t p : S) → ⟨ Check b x t ⟩ → ⟨ p ∈ˢ t ⟩ → ⟨ Body b x p ⟩
  member-out b x t p = rec₁ (isPropΠ (λ _ → ⟨ Body b x p ⟩isProp))
    (λ { (F , good , root) → λ hp → map₁ (λ { (y , hy , outputs) → y , hy ,
      map₁ (λ { (s , entry , pair) → s , ∣ F , good , entry ∣₁ , pair }) outputs })
      (fst (snd (snd good x t root) p) hp) })

  member-in : (b x t p : S) → ⟨ Check b x t ⟩ → ⟨ Body b x p ⟩ → ⟨ p ∈ˢ t ⟩
  member-in b x t p = rec₁ (isPropΠ (λ _ → ⟨ p ∈ˢ t ⟩isProp))
    (λ { (F , good , root) → rec₁ ⟨ p ∈ˢ t ⟩isProp
      (λ { (y , hy , outputs) → rec₁ ⟨ p ∈ˢ t ⟩isProp
        (λ { (s , checked , pair) → rec₁ ⟨ p ∈ˢ t ⟩isProp
          (λ { (a , entry) → snd (snd (snd good x t root) p)
            ∣ y , hy , ∣ a , entry , subst (λ w → ⟨ KPair p w b ⟩)
              (unique b y s a checked ∣ F , good , entry ∣₁) pair ∣₁ ∣₁ })
          (fst (snd good x t root) y hy) }) outputs }) })

  member-reading : (b x t p : S) → ⟨ Check b x t ⟩ → (p ∈ˢ t) ≡ Body b x p
  member-reading b x t p checked = ⇔toPath
    (member-out b x t p checked) (member-in b x t p checked)

  module WithOperations
    (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
    (separate : (a : S) (φ : Formula S 1)
      → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
    (unite : (a : S)
      → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
    (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
    (collect : HasCollection) where

    private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( module WithPairing )
    private module Pairing = Equality.WithPairing pairing using ( ordered; ordered-pair; unordered; unordered-pair )
    private module Sets = Forcing.NameWeights.WithOperations 𝒮 reflect realize separate unite using ( entry-range; range; range-reading; union; union-reading )
    private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 reflect realize pairing separate unite using ( insert; insert-reading; inserted-entry; union-entry-in; union-entry-out )
    private module Products = Forcing.Products.WithOperations 𝒮 reflect realize pairing separate unite power using ( cartesian; cartesian-reading )

    open Graphs public using ( union-entry-out; union-entry-in )

    union-good : (b C : S) → ((F : S) → ⟨ F ∈ˢ C ⟩ → ⟨ Graph b F ⟩)
      → ⟨ Graph b (Sets.union C) ⟩
    union-good b C good =
      (λ p hp → rec₁ ⟨ ∃[ x ∶ S ] ∃[ t ∶ S ] KPair p x t ⟩isProp
        (λ { (F , hF , hp) → fst (good F hF) p hp }) (subst ⟨_⟩ (Sets.union-reading C p) hp)) ,
      λ x t root → rec₁ ⟨ Step b (Sets.union C) x t ⟩isProp
        (λ { (F , hF , rootF) →
          (λ y hy → map₁ (λ { (s , entry) → s , union-entry-in C y s ∣ F , hF , entry ∣₁ })
            (fst (snd (good F hF) x t rootF) y hy)) ,
          (λ p →
            (λ hp → map₁ (λ { (y , hy , outputs) → y , hy , map₁
              (λ { (s , entry , pair) → s , union-entry-in C y s ∣ F , hF , entry ∣₁ , pair }) outputs })
              (fst (snd (snd (good F hF) x t rootF) p) hp)) ,
            rec₁ ⟨ p ∈ˢ t ⟩isProp (λ { (y , hy , outputs) → rec₁ ⟨ p ∈ˢ t ⟩isProp
              (λ { (s , entry , pair) → rec₁ ⟨ p ∈ˢ t ⟩isProp
                (λ { (H , hH , entryH) → rec₁ ⟨ p ∈ˢ t ⟩isProp
                  (λ { (a , entryF) → snd (snd (snd (good F hF) x t rootF) p)
                    ∣ y , hy , ∣ a , entryF , subst (λ w → ⟨ KPair p w b ⟩)
                      (unique b y s a ∣ H , good H hH , entryH ∣₁ ∣ F , good F hF , entryF ∣₁)
                      pair ∣₁ ∣₁ }) (fst (snd (good F hF) x t rootF) y hy) })
                (union-entry-out C y s entry) }) outputs })) })
        (union-entry-out C x t root)

    private
      open Graphs using ( insert; insert-reading; inserted-entry )

      step-unique : (b F x s t : S) → ⟨ Step b F x s ⟩ → ⟨ Step b F x t ⟩ → s ≡ t
      step-unique b F x s t hs ht = extensional (λ p → ⇔toPath
        (λ hp → snd (snd ht p) (fst (snd hs p) hp))
        (λ hp → snd (snd hs p) (fst (snd ht p) hp)))

    adjoin : (b F x t : S) → ⟨ Graph b F ⟩ → ⟨ Step b F x t ⟩ → ⟨ Check b x t ⟩
    adjoin b F x t good next = ∣ G , graph ,
      subst ⟨_⟩ (sym (inserted-entry F x t x t))
        ∣ inr (realize x x refl , realize t t refl) ∣₁ ∣₁
      where
      p = Pairing.ordered x t
      G = insert F p

      old : (y s : S) → ⟨ Entry y s F ⟩ → ⟨ Entry y s G ⟩
      old y s entry = subst ⟨_⟩ (sym (inserted-entry F x t y s)) ∣ inl entry ∣₁

      agrees : (y s a : S) → ⟨ Entry y s G ⟩ → ⟨ Entry y a F ⟩ → s ≡ a
      agrees y s a hs ha = rec₁ (isSetS s a)
        (λ { (inl entry) → unique b y s a ∣ F , good , entry ∣₁ ∣ F , good , ha ∣₁
           ; (inr (yx , st)) → reflect s t st ∙ step-unique b F x t a next
               (snd good x a (subst (λ v → ⟨ Entry v a F ⟩) (reflect y x yx) ha)) })
        (subst ⟨_⟩ (inserted-entry F x t y s) hs)

      lifted : (y s : S) → ⟨ Step b F y s ⟩ → ⟨ Step b G y s ⟩
      lifted y s local =
        (λ z hz → map₁ (λ { (a , ha) → a , old z a ha }) (fst local z hz)) ,
        λ q →
          (λ hq → map₁ (λ { (z , hz , outputs) → z , hz , map₁
            (λ { (a , ha , pair) → a , old z a ha , pair }) outputs }) (fst (snd local q) hq)) ,
          rec₁ ⟨ q ∈ˢ s ⟩isProp (λ { (z , hz , outputs) → rec₁ ⟨ q ∈ˢ s ⟩isProp
            (λ { (a , ha , pair) → rec₁ ⟨ q ∈ˢ s ⟩isProp
              (λ { (c , hc) → snd (snd local q) ∣ z , hz , ∣ c , hc ,
                subst (λ w → ⟨ KPair q w b ⟩) (agrees z a c ha hc) pair ∣₁ ∣₁ })
              (fst local z hz) }) outputs })

      graph : ⟨ Graph b G ⟩
      graph =
        (λ q hq → rec₁ ⟨ ∃[ y ∶ S ] ∃[ s ∶ S ] KPair q y s ⟩isProp
          (λ { (inl hq) → fst good q hq
             ; (inr equal) → ∣ x , ∣ t , subst (λ w → ⟨ KPair w x t ⟩)
                 (sym (reflect q p equal)) (Pairing.ordered-pair x t) ∣₁ ∣₁ })
          (subst ⟨_⟩ (insert-reading F p q) hq)) ,
        λ y s entry → rec₁ ⟨ Step b G y s ⟩isProp
          (λ { (inl oldEntry) → lifted y s (snd good y s oldEntry)
             ; (inr (yx , st)) → subst2 (λ a v → ⟨ Step b G a v ⟩)
                 (sym (reflect y x yx)) (sym (reflect s t st)) (lifted x t next) })
          (subst ⟨_⟩ (inserted-entry F x t y s) entry)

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
        → ((F ∷ y ∷ []) ⊨ graphsFormula b) ≡ (Graph b F ⊓ (∃[ t ∶ S ] Entry y t F))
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
      ∙ cong ((p ∈ˢ pool) ⊓_) (weightedFormula-reading b F x p)
      ∙ ⇔toPath snd (λ h → bounded h , h)
      where
      pool = Products.cartesian (Sets.range F) (Pairing.unordered b b)
      supplier = separate pool (weightedFormula b F x)

      bounded : ⟨ Weighted b F x p ⟩ → ⟨ p ∈ˢ pool ⟩
      bounded = rec₁ ⟨ p ∈ˢ pool ⟩isProp (λ { (y , hy , outputs) →
        subst ⟨_⟩ (sym (Products.cartesian-reading (Sets.range F) (Pairing.unordered b b) p))
          (map₁ (λ { (s , entry , pair) → s , Sets.entry-range F y s entry ,
            ∣ b , fst (Pairing.unordered-pair b b) , pair ∣₁ }) outputs) })

    private
      existsSchema : Formula S 2
      existsSchema = ∃̇ (checkAt (suc (suc zero)) (suc zero) zero)

      existsFormula : S → Formula S 1
      existsFormula b = unary existsSchema (b ∷ [])

      exists-reading : (b x : S)
        → ((x ∷ []) ⊨ existsFormula b) ≡ (∃[ t ∶ S ] Check b x t)
      exists-reading b x = unary-reading existsSchema (b ∷ []) x

    exists : (b x : S) → ⟨ ∃[ t ∶ S ] Check b x t ⟩
    exists b x = subst ⟨_⟩ (exists-reading b x)
      (induction (existsFormula b) (λ y ih → subst ⟨_⟩ (sym (exists-reading b y))
        (step y (λ z hz → subst ⟨_⟩ (exists-reading b z) (ih z hz)))) x)
      where
      step : (x : S) → ((y : S) → ⟨ y ∈ˢ x ⟩ → ⟨ ∃[ t ∶ S ] Check b y t ⟩)
        → ⟨ ∃[ t ∶ S ] Check b x t ⟩
      step x ih = rec₁ ⟨ ∃[ t ∶ S ] Check b x t ⟩isProp assembled
        (collect x (graphsFormula b) total)
        where
        total : (y : S) → ⟨ y ∈ˢ x ⟩ → ⟨ ∃[ F ∶ S ] ((F ∷ y ∷ []) ⊨ graphsFormula b) ⟩
        total y hy = rec₁ ⟨ ∃[ F ∶ S ] ((F ∷ y ∷ []) ⊨ graphsFormula b) ⟩isProp
          (λ { (t , checked) → map₁ (λ { (F , good , entry) → F ,
            subst ⟨_⟩ (sym (graphs-reading b F y)) (good , ∣ t , entry ∣₁) }) checked }) (ih y hy)

        assembled : Σ[ D ∶ S ] ((y : S) → ⟨ y ∈ˢ x ⟩
          → ⟨ ∃[ F ∶ S ] (F ∈ˢ D) ⊓ ((F ∷ y ∷ []) ⊨ graphsFormula b) ⟩)
          → ⟨ ∃[ t ∶ S ] Check b x t ⟩
        assembled (D , collected) = ∣ t , adjoin b F x t good (domain , description) ∣₁
          where
          C = ℩ (separate D (graphFormula b))
          F = Sets.union C
          t = stepName b F x

          goodC : (G : S) → ⟨ G ∈ˢ C ⟩ → ⟨ Graph b G ⟩
          goodC G hG = subst ⟨_⟩ (graphFormula-reading b G)
            (snd (subst ⟨_⟩ (℩-spec (separate D (graphFormula b)) G) hG))

          good : ⟨ Graph b F ⟩
          good = union-good b C goodC

          domain : (y : S) → ⟨ y ∈ˢ x ⟩ → ⟨ ∃[ s ∶ S ] Entry y s F ⟩
          domain y hy = rec₁ ⟨ ∃[ s ∶ S ] Entry y s F ⟩isProp
            (λ { (G , hG , body) → let decoded = subst ⟨_⟩ (graphs-reading b G y) body
              in map₁ (λ { (s , entry) → s , union-entry-in C y s
              ∣ G , subst ⟨_⟩ (sym (℩-spec (separate D (graphFormula b)) G))
                (hG , subst ⟨_⟩ (sym (graphFormula-reading b G)) (fst decoded)) , entry ∣₁ })
                (snd decoded) }) (collected y hy)

          description : (p : S) → ⟨ ((p ∈ˢ t) ⇒ Weighted b F x p) ⊓ (Weighted b F x p ⇒ (p ∈ˢ t)) ⟩
          description p = subst ⟨_⟩ (step-name-reading b F x p) ,
            subst ⟨_⟩ (sym (step-name-reading b F x p))

    name : (B b x t : S) → ⟨ b ∈ˢ B ⟩ → ⟨ Check b x t ⟩ → ⟨ Name B t ⟩
    name B b x t hb = rec₁ ⟨ Name B t ⟩isProp (λ { (F , good , root) →
      ∣ Sets.range F , Sets.entry-range F x t root ,
        (λ s hs p hp → rec₁ ⟨ SupportEntry B (Sets.range F) p ⟩isProp
          (λ { (y , entry) → rec₁ ⟨ SupportEntry B (Sets.range F) p ⟩isProp
            (λ { (z , hz , outputs) → map₁ (λ { (a , child , pair) → a ,
              ∣ b , pair , Sets.entry-range F z a child , hb ∣₁ }) outputs })
            (fst (snd (snd good y s entry) p) hp) })
          (subst ⟨_⟩ (Sets.range-reading F s) hs)) ∣₁ })
