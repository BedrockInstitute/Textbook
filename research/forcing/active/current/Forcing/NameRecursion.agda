{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.NameRecursion {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Coding 𝒮 using ( Entry; KPair; Singleton )
open import Cubical.Induction.WellFounded
  using ( Acc; acc; WellFounded; isPropAcc; module WFI )

open hPropView 𝒮

Child : S → S → Type ℓ
Child a s = ⟨ ∃[ b ∶ S ] Entry a b s ⟩

isPropChild : (a s : S) → isProp (Child a s)
isPropChild a s = ⟨ ∃[ b ∶ S ] Entry a b s ⟩isProp

entry-child : (a b s : S) → ⟨ Entry a b s ⟩ → Child a s
entry-child a b s h = ∣ b , h ∣₁

module WithAccessibility (accessible : WellFounded _∈ᵗ_) where

  mutual
    descend : (s : S) → Acc _∈ᵗ_ s → Acc Child s
    descend s (acc below) = acc (λ a edge → rec₁ (isPropAcc a)
      (λ { (b , hab) → rec₁ (isPropAcc a)
        (λ { (q , hq , hp) → throughPair a b q hp (below q hq) }) hab }) edge)

    throughPair : (a b q : S) → ⟨ KPair q a b ⟩ → Acc _∈ᵗ_ q → Acc Child a
    throughPair a b q hp (acc below) = rec₁ (isPropAcc a)
      (λ { (w , hw , hs) → throughSingleton a w hs (below w hw) }) (fst hp)

    throughSingleton : (a w : S) → ⟨ Singleton w a ⟩ → Acc _∈ᵗ_ w → Acc Child a
    throughSingleton a w hs (acc below) = descend a (below a (fst hs))

  child-accessible : WellFounded Child
  child-accessible s = descend s (accessible s)

  module Recursion {ℓp} (P : S → Type ℓp)
    (step : (s : S) → ((a : S) → Child a s → P a) → P s) where

    result : (s : S) → P s
    result = WFI.induction child-accessible step

    computation : (s : S) → result s ≡ step s (λ a _ → result a)
    computation = WFI.induction-compute child-accessible step

  module PairRecursion {ℓp} (P : S → S → Type ℓp)
    (step : (s t : S) → ((a d : S) → Child a s → Child d t → P a d) → P s t) where

    private
      firstStep : (s : S) → ((a : S) → Child a s → (d : S) → P a d)
        → (t : S) → P s t
      firstStep s below t = step s t (λ a d left right → below a left d)

    private module First = Recursion (λ s → (t : S) → P s t) firstStep using ( computation; result )

    result : (s t : S) → P s t
    result = First.result

    computation : (s t : S) → result s t ≡ step s t (λ a d _ _ → result a d)
    computation s t = cong (λ f → f t) (First.computation s)
