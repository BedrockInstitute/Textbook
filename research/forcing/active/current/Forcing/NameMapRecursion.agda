{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.NameMapRecursion {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _≐_; _∧̇_; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf )
open import Forcing.Coding 𝒮 using ( Entry; KPair; unary; unary-reading )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.NameMapSyntax 𝒮
import Forcing.EntryInduction
import Forcing.PairProperties
import Forcing.GraphOperations

open hPropView 𝒮
open At S id using ( _⊨_ )

Unique : S → S → hProp ℓ
Unique K x = ∀[ s ∶ S ] ∀[ t ∶ S ] (Mapped K x s ⊓ Mapped K x t) ⇒ (s ≈ˢ t)

private
  uniqueSchema : Formula S 2
  uniqueSchema = ∀̇ (∀̇ ((mappedAt (suc (suc (suc zero))) (suc (suc zero)) (suc zero)
    ∧̇ mappedAt (suc (suc (suc zero))) (suc (suc zero)) zero) ⇒̇ (var (suc zero) ≐ var zero)))

uniqueFormula : S → Formula S 1
uniqueFormula K = unary uniqueSchema (K ∷ [])

unique-reading : (K x : S) → ((x ∷ []) ⊨ uniqueFormula K) ≡ Unique K x
unique-reading K x = unary-reading uniqueSchema (K ∷ []) x

module WithInduction
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (induction : MembershipInduction) where

  private module Induction = Forcing.EntryInduction.WithInduction 𝒮 induction using ( entry-induction )

  abstract
    unique : (K x s t : S) → ⟨ Mapped K x s ⟩ → ⟨ Mapped K x t ⟩ → s ≡ t
    unique K x s t hs ht = reflect s t (all x s t (hs , ht))
      where
      step : (x : S) → ((a b : S) → ⟨ Entry a b x ⟩ → ⟨ Unique K a ⟩) → ⟨ Unique K x ⟩
      step x ih s t (hs , ht) = rec₁ ⟨ s ≈ˢ t ⟩isProp
        (λ { (F , goodF , rootF) → rec₁ ⟨ s ≈ˢ t ⟩isProp
          (λ { (G , goodG , rootG) → realize s t (extensional (λ p → ⇔toPath
            (into F G s t goodF goodG rootF rootG p)
            (into G F t s goodG goodF rootG rootF p))) }) ht }) hs
        where
        into : (F G s t : S) → ⟨ Graph K F ⟩ → ⟨ Graph K G ⟩
          → ⟨ Entry x s F ⟩ → ⟨ Entry x t G ⟩ → (p : S) → ⟨ p ∈ˢ s ⟩ → ⟨ p ∈ˢ t ⟩
        into F G s t goodF goodG rootF rootG p member = snd (snd (snd goodG x t rootG) p)
          (relabelling K (λ a c → Entry a c F) (λ a c → Entry a c G) x p
            (λ a b hab c hc → rec₁ ⟨ Entry a c G ⟩isProp
              (λ { (d , hd) → subst (λ v → ⟨ Entry a v G ⟩)
                (sym (reflect c d (ih a b hab c d (∣ F , goodF , hc ∣₁ , ∣ G , goodG , hd ∣₁)))) hd })
              (fst (snd goodG x t rootG) a b hab)) (fst (snd (snd goodF x s rootF) p) member))

      all : (x : S) → ⟨ Unique K x ⟩
      all x = subst ⟨_⟩ (unique-reading K x)
        (Induction.entry-induction (uniqueFormula K)
          (λ y ih → subst ⟨_⟩ (sym (unique-reading K y))
            (step y (λ a b hab → subst ⟨_⟩ (unique-reading K a) (ih a b hab)))) x)

    member-out : (K x t p : S) → ⟨ Mapped K x t ⟩ → ⟨ p ∈ˢ t ⟩ → ⟨ Body K x p ⟩
    member-out K x t p = rec₁ (isPropΠ (λ _ → ⟨ Body K x p ⟩isProp))
      (λ { (F , good , root) → λ member →
        relabelling K (λ a c → Entry a c F) (Mapped K) x p
          (λ a b hab c hc → ∣ F , good , hc ∣₁) (fst (snd (snd good x t root) p) member) })

    member-in : (K x t p : S) → ⟨ Mapped K x t ⟩ → ⟨ Body K x p ⟩ → ⟨ p ∈ˢ t ⟩
    member-in K x t p = rec₁ (isPropΠ (λ _ → ⟨ p ∈ˢ t ⟩isProp))
      (λ { (F , good , root) → λ body → snd (snd (snd good x t root) p)
        (relabelling K (Mapped K) (λ a c → Entry a c F) x p
          (λ a b hab c hc → rec₁ ⟨ Entry a c F ⟩isProp
            (λ { (d , hd) → subst (λ v → ⟨ Entry a v F ⟩)
              (sym (unique K a c d hc ∣ F , good , hd ∣₁)) hd })
            (fst (snd good x t root) a b hab)) body) })

    member-reading : (K x t p : S) → ⟨ Mapped K x t ⟩ → (p ∈ˢ t) ≡ Body K x p
    member-reading K x t p mapped = ⇔toPath (member-out K x t p mapped) (member-in K x t p mapped)

  module WithOperations
    (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
    (separate : (a : S) (φ : Formula S 1)
      → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
    (unite : (a : S) → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y)))) where

    private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( module WithPairing )
    private module Pairing = Equality.WithPairing pairing using ( ordered; ordered-pair )
    private module Sets = Forcing.GraphOperations.WithOperations 𝒮 reflect realize pairing separate unite using ( insert; insert-reading; inserted-entry; union; union-entry-in; union-entry-out; union-reading )
    open Sets using ( union; union-reading; union-entry-in; union-entry-out; insert; insert-reading; inserted-entry )

    abstract
      union-good : (K C : S) → ((F : S) → ⟨ F ∈ˢ C ⟩ → ⟨ Graph K F ⟩) → ⟨ Graph K (union C) ⟩
      union-good K C good =
        (λ p hp → rec₁ ⟨ ∃[ x ∶ S ] ∃[ t ∶ S ] KPair p x t ⟩isProp
          (λ { (F , hF , member) → fst (good F hF) p member }) (subst ⟨_⟩ (union-reading C p) hp)) ,
        λ x t root → rec₁ ⟨ Step K (union C) x t ⟩isProp
          (λ { (F , hF , rootF) →
            (λ a b hab → map₁ (λ { (c , hc) → c , union-entry-in C a c ∣ F , hF , hc ∣₁ })
              (fst (snd (good F hF) x t rootF) a b hab)) ,
            λ p →
              (λ hp → relabelling K (λ a c → Entry a c F) (λ a c → Entry a c (union C)) x p
                (λ a b hab c hc → union-entry-in C a c ∣ F , hF , hc ∣₁)
                (fst (snd (snd (good F hF) x t rootF) p) hp)) ,
              λ body → snd (snd (snd (good F hF) x t rootF) p)
                (relabelling K (λ a c → Entry a c (union C)) (λ a c → Entry a c F) x p
                  (λ a b hab c hc → rec₁ ⟨ Entry a c F ⟩isProp
                    (λ { (G , hG , hcG) → rec₁ ⟨ Entry a c F ⟩isProp
                      (λ { (d , hd) → subst (λ v → ⟨ Entry a v F ⟩)
                        (sym (unique K a c d ∣ G , good G hG , hcG ∣₁ ∣ F , good F hF , hd ∣₁)) hd })
                      (fst (snd (good F hF) x t rootF) a b hab) }) (union-entry-out C a c hc)) body) })
          (union-entry-out C x t root)

      adjoin : (K F x t : S) → ⟨ Graph K F ⟩ → ⟨ Step K F x t ⟩ → ⟨ Mapped K x t ⟩
      adjoin K F x t good next = ∣ G , graph , subst ⟨_⟩ (sym (inserted-entry F x t x t))
        ∣ inr (realize x x refl , realize t t refl) ∣₁ ∣₁
        where
        p : S
        p = Pairing.ordered x t

        G : S
        G = insert F p

        old : (y s : S) → ⟨ Entry y s F ⟩ → ⟨ Entry y s G ⟩
        old y s entry = subst ⟨_⟩ (sym (inserted-entry F x t y s)) ∣ inl entry ∣₁

        step-unique : (s t : S) → ⟨ Step K F x s ⟩ → ⟨ Step K F x t ⟩ → s ≡ t
        step-unique s t hs ht = extensional (λ q → ⇔toPath
          (λ hq → snd (snd ht q) (fst (snd hs q) hq))
          (λ hq → snd (snd hs q) (fst (snd ht q) hq)))

        agrees : (y s a : S) → ⟨ Entry y s G ⟩ → ⟨ Entry y a F ⟩ → s ≡ a
        agrees y s a hs ha = rec₁ (isSetS s a)
          (λ { (inl entry) → unique K y s a ∣ F , good , entry ∣₁ ∣ F , good , ha ∣₁
             ; (inr (yx , st)) → reflect s t st ∙ step-unique t a next
               (snd good x a (subst (λ v → ⟨ Entry v a F ⟩) (reflect y x yx) ha)) })
          (subst ⟨_⟩ (inserted-entry F x t y s) hs)

        lifted : (y s : S) → ⟨ Step K F y s ⟩ → ⟨ Step K G y s ⟩
        lifted y s local =
          (λ a b hab → map₁ (λ { (c , hc) → c , old a c hc }) (fst local a b hab)) ,
          λ q →
            (λ hq → relabelling K (λ a c → Entry a c F) (λ a c → Entry a c G) y q
              (λ a b hab c hc → old a c hc) (fst (snd local q) hq)) ,
            λ body → snd (snd local q)
              (relabelling K (λ a c → Entry a c G) (λ a c → Entry a c F) y q
                (λ a b hab c hc → rec₁ ⟨ Entry a c F ⟩isProp
                  (λ { (d , hd) → subst (λ v → ⟨ Entry a v F ⟩) (sym (agrees a c d hc hd)) hd })
                  (fst local a b hab)) body)

        graph : ⟨ Graph K G ⟩
        graph =
          (λ q hq → rec₁ ⟨ ∃[ y ∶ S ] ∃[ s ∶ S ] KPair q y s ⟩isProp
            (λ { (inl member) → fst good q member
               ; (inr equal) → ∣ x , ∣ t , subst (λ v → ⟨ KPair v x t ⟩)
                   (sym (reflect q p equal)) (Pairing.ordered-pair x t) ∣₁ ∣₁ })
            (subst ⟨_⟩ (insert-reading F p q) hq)) ,
          λ y s entry → rec₁ ⟨ Step K G y s ⟩isProp
            (λ { (inl previous) → lifted y s (snd good y s previous)
               ; (inr (yx , st)) → subst2 (λ a c → ⟨ Step K G a c ⟩)
                   (sym (reflect y x yx)) (sym (reflect s t st)) (lifted x t next) })
            (subst ⟨_⟩ (inserted-entry F x t y s) entry)
