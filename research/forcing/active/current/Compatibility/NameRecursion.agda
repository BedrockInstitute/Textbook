{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Compatibility.NameRecursion {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Compatibility.CardinalSyntax 𝒮 using ( Ω )
open import Cubical.Induction.WellFounded using ( Acc; acc; WellFounded; isPropAcc; module WFI )

open hPropView 𝒮

module WithPairing
  (pairOf : S → S → S)
  (pairOf-spec : (a b x : S) → (x ∈ˢ pairOf a b) ≡ ((x ≈ˢ a) ⊔ (x ≈ˢ b)))
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (acc∈ : WellFounded _∈ᵗ_) (W : S) where

  singleOf : S → S
  singleOf a = pairOf a a

  entry : S → S → S
  entry x b = pairOf (pairOf x x) (pairOf x b)

  pairOf-left : (a b : S) → ⟨ a ∈ˢ pairOf a b ⟩
  pairOf-left a b = subst ⟨_⟩ (sym (pairOf-spec a b a)) ∣ inl (realize a a refl) ∣₁

  singleOf-member : (a : S) → ⟨ a ∈ˢ singleOf a ⟩
  singleOf-member a = pairOf-left a a

  entry-left : (x b : S) → ⟨ singleOf x ∈ˢ entry x b ⟩
  entry-left x b = pairOf-left (singleOf x) (pairOf x b)

  Child : S → S → Type ℓ
  Child x n = ∥ Σ[ b ∶ S ] ⟨ entry x b ∈ˢ n ⟩ ∥₁

  isPropChild : (x n : S) → isProp (Child x n)
  isPropChild x n = squash₁


  mutual
    descend : (n : S) → Acc _∈ᵗ_ n → Acc Child n
    descend n (acc below) = acc (λ x edge → rec₁ (isPropAcc x)
      (λ { (b , member) → throughEntry x b (below (entry x b) member) }) edge)

    throughEntry : (x b : S) → Acc _∈ᵗ_ (entry x b) → Acc Child x
    throughEntry x b (acc below) =
      throughSingle x (below (singleOf x) (entry-left x b))

    throughSingle : (x : S) → Acc _∈ᵗ_ (singleOf x) → Acc Child x
    throughSingle x (acc below) = descend x (below x (singleOf-member x))

  child-wf : WellFounded Child
  child-wf n = descend n (acc∈ n)


  module RawRec {ℓp} (P : S → Type ℓp)
    (step : (n : S) → ((x : S) → Child x n → P x) → P n) where

    result : (n : S) → P n
    result = WFI.induction child-wf step

    computation : (n : S) → result n ≡ step n (λ x _ → result x)
    computation = WFI.induction-compute child-wf step


  Entryᴺ : S → Type ℓ
  Entryᴺ e = Σ[ x ∶ S ] Σ[ b ∶ S ] (e ≡ entry x b) × ⟨ b ∈ˢ W ⟩

  Shape : S → Ω
  Shape n = ((e : S) → ⟨ e ∈ˢ n ⟩ → ∥ Entryᴺ e ∥₁) ,
    isPropΠ (λ e → isPropΠ (λ _ → squash₁))

  nameStep : (n : S) → ((x : S) → Child x n → Ω) → Ω
  nameStep n below =
    (⟨ Shape n ⟩ × ((x : S) (edge : Child x n) → ⟨ below x edge ⟩)) ,
    isProp× (snd (Shape n))
      (isPropΠ (λ x → isPropΠ (λ edge → snd (below x edge))))

  module NameDefinition = RawRec (λ _ → Ω) nameStep using ( computation; result )


  opaque
    IsName : S → Ω
    IsName = NameDefinition.result

    unfold : (n : S) → IsName n ≡ nameStep n (λ x _ → IsName x)
    unfold = NameDefinition.computation

  name-shape : (n : S) → ⟨ IsName n ⟩ → ⟨ Shape n ⟩
  name-shape n proof = fst (subst ⟨_⟩ (unfold n) proof)

  child-is-name : (n : S) → ⟨ IsName n ⟩ → (x : S) → Child x n → ⟨ IsName x ⟩
  child-is-name n proof = snd (subst ⟨_⟩ (unfold n) proof)

  name-intro : (n : S) → ⟨ Shape n ⟩
             → ((x : S) → Child x n → ⟨ IsName x ⟩) → ⟨ IsName n ⟩
  name-intro n sh her = subst ⟨_⟩ (sym (unfold n)) (sh , her)
