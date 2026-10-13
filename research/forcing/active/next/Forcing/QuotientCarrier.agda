{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯ )
open import Cubical.Relation.Binary.Base using ( module BinaryRelation )

module Forcing.QuotientCarrier {ℓ} (N : Type (ℓ-suc ℓ)) (R : N → N → Ω♯ (ℓ-suc ℓ))
  (equiv : BinaryRelation.isEquivRel (λ x y → ⟨ R x y ⟩♯)) where

open import Base.DoubleNegationSheaf using ( stable→null; isSetHProp♯; Ω♯≡ )
open import Base.InternalClassical using ( Stable≡; Unique; null→stable )
open import FOL.Syntax using ( Formula )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import Forcing.ParameterSyntax using ( formula; module FormulaPresentation )
open import Forcing.Stable using ( ¬¬♯; map¬¬ )
import FOL.Semantics
import Forcing.Extraction
open import Cubical.HITs.SetQuotients using ( _/_; [_]; eq/; squash/; rec; rec2; elimProp; effective; []surjective )
open import Cubical.Foundations.HLevels using ( isSetΠ; isPropΠ; isPropΠ2 )
open import Cubical.Data.Unit using ( Unit*; tt* )

open BinaryRelation.isEquivRel equiv using ( reflexive; symmetric )

R₀ : N → N → Type (ℓ-suc ℓ)
R₀ x y = ⟨ R x y ⟩♯

Q : Type (ℓ-suc ℓ)
Q = N / R₀

isSetQ : isSet Q
isSetQ = squash/

private
  propR : BinaryRelation.isPropValued R₀
  propR x y = R x y .fst .snd

stable≡Q : Stable≡ Q
stable≡Q = elimProp (λ u → isPropΠ2 λ _ _ → isSetQ _ _)
  λ x → elimProp (λ v → isPropΠ λ _ → isSetQ _ _)
  λ y nn → eq/ x y (null→stable (R x y) λ k → nn λ e → k (effective propR equiv x y e))

representative : (u : Q) → (∥ Σ[ x ∶ N ] ([ x ] ≡ u) ∥₁ → ⊥₀) → ⊥₀
representative u k = k ([]surjective u)

Rel : ∀ {k} → Vec N k → Vec N k → Type (ℓ-suc ℓ)
Rel [] [] = Unit*
Rel (x ∷ ν) (y ∷ ν') = R₀ x y × Rel ν ν'

rel-lookup : ∀ {k} (ν ν′ : Vec N k) → Rel ν ν′ → (i : Fin k) → R₀ (lookup i ν) (lookup i ν′)
rel-lookup (x ∷ ν) (y ∷ ν′) (r , _) zero = r
rel-lookup (x ∷ ν) (y ∷ ν′) (_ , rs) (suc i) = rel-lookup ν ν′ rs i

private
  reflRel : ∀ {k} (ν : Vec N k) → Rel ν ν
  reflRel [] = tt*
  reflRel (x ∷ ν) = reflexive x , reflRel ν

classes : ∀ {k} → Vec N k → Vec Q k
classes = map [_]

elimPropVec : ∀ {ℓp} {k} (P : Vec Q k → Type ℓp) → ((η : Vec Q k) → isProp (P η))
            → ((ν : Vec N k) → P (classes ν)) → (η : Vec Q k) → P η
elimPropVec {k = zero} P pP b [] = b []
elimPropVec {k = suc k} P pP b (u ∷ η) =
  elimProp {P = λ u → (η : Vec Q k) → P (u ∷ η)} (λ u → isPropΠ λ η → pP (u ∷ η))
    (λ x η → elimPropVec (λ η → P ([ x ] ∷ η)) (λ η → pP ([ x ] ∷ η)) (λ ν → b (x ∷ ν)) η) u η

module Rec {ℓy} {Y : Type ℓy} (setY : isSet Y) where

  recVec : ∀ {k} (f : Vec N k → Y) → ((ν ν' : Vec N k) → Rel ν ν' → f ν ≡ f ν')
         → Σ[ g ∶ (Vec Q k → Y) ] ((ν : Vec N k) → g (classes ν) ≡ f ν)
  recVec {zero} f c = (λ _ → f []) , λ { [] → refl }
  recVec {suc k} f c = g , λ { (x ∷ ν) → sub x .snd ν }
    where
    sub : (x : N) → Σ[ g ∶ (Vec Q k → Y) ] ((ν : Vec N k) → g (classes ν) ≡ f (x ∷ ν))
    sub x = recVec (λ ν → f (x ∷ ν)) (λ ν ν' r → c (x ∷ ν) (x ∷ ν') (reflexive x , r))
    sub-resp : (x y : N) → R₀ x y → sub x .fst ≡ sub y .fst
    sub-resp x y r = funExt (elimPropVec (λ η → sub x .fst η ≡ sub y .fst η) (λ _ → setY _ _)
      λ ν → sub x .snd ν ∙ c (x ∷ ν) (y ∷ ν) (r , reflRel ν) ∙ sym (sub y .snd ν))
    g : Vec Q (suc k) → Y
    g (u ∷ η) = rec (isSetΠ λ _ → setY) (λ x → sub x .fst) sub-resp u η

module Structure (mem : N → N → Ω♯ (ℓ-suc ℓ))
  (left : {x x' y : N} → R₀ x x' → ⟨ mem x y ⟩♯ → ⟨ mem x' y ⟩♯)
  (right : {x y y' : N} → R₀ y y' → ⟨ mem x y ⟩♯ → ⟨ mem x y' ⟩♯) where

  membership : Q → Q → Ω♯ (ℓ-suc ℓ)
  membership = rec2 (isSetHProp♯ (ℓ-suc ℓ) (ℓ-suc ℓ)) mem
    (λ x x' y r → Ω♯≡ (left r) (left (symmetric x x' r)))
    (λ x y y' r → Ω♯≡ (right r) (right (symmetric y y' r)))

  identity : Q → Q → Ω♯ (ℓ-suc ℓ)
  identity u v = ((u ≡ v) , isSetQ u v) , stable→null (ℓ-suc ℓ) ((u ≡ v) , isSetQ u v) (stable≡Q u v)

  structure : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))
  structure = record { S = Q ; isSetS = isSetQ ; _∈ˢ_ = membership ; _≈ˢ_ = identity }

  value-membership : (x y : N) → membership [ x ] [ y ] ≡ mem x y
  value-membership x y = refl

  value-equality : (x y : N) → identity [ x ] [ y ] ≡ R x y
  value-equality x y = Ω♯≡ (effective propR equiv x y) (eq/ x y)

  open FOL.Semantics structure (stableTruth _) using ( module At )
  open Forcing.Extraction structure using ( DefinableDescription; describe )

  Sat : ∀ {k} → Formula (Fin k) 1 → Vec N k → Q → Ω♯ (ℓ-suc ℓ)
  Sat {k} ψ ν x = At._⊨_ (Fin k) (λ i → [ lookup i ν ]) (x ∷ []) ψ

  module WithIota
    (ι-name : ∀ {k} → Formula (Fin k) 1 → Vec N k → N)
    (ι-resp : ∀ {k} (ψ : Formula (Fin k) 1) (ν ν' : Vec N k) → Rel ν ν' → R₀ (ι-name ψ ν) (ι-name ψ ν'))
    (ι-spec : ∀ {k} (ψ : Formula (Fin k) 1) (ν : Vec N k) → Unique (Sat ψ ν)
            → ⟨ ¬¬♯ (Σ[ x ∶ Q ] ⟨ Sat ψ ν x ⟩♯) ⟩♯ → ⟨ Sat ψ ν [ ι-name ψ ν ] ⟩♯) where

    private
      SatQ : ∀ {k} → Formula (Fin k) 1 → Vec Q k → Q → Ω♯ (ℓ-suc ℓ)
      SatQ {k} ψ η x = At._⊨_ (Fin k) (λ i → lookup i η) (x ∷ []) ψ

      lookup-classes : ∀ {k} (ν : Vec N k) (i : Fin k) → lookup i (classes ν) ≡ [ lookup i ν ]
      lookup-classes (x ∷ ν) zero = refl
      lookup-classes (x ∷ ν) (suc i) = lookup-classes ν i

      sat-classes : ∀ {k} (ψ : Formula (Fin k) 1) (ν : Vec N k) (x : Q) → SatQ ψ (classes ν) x ≡ Sat ψ ν x
      sat-classes {k} ψ ν x = cong (λ f → At._⊨_ (Fin k) f (x ∷ []) ψ) (funExt (lookup-classes ν))

      ι-class : ∀ {k} (ψ : Formula (Fin k) 1)
              → Σ[ g ∶ (Vec Q k → Q) ] ((ν : Vec N k) → g (classes ν) ≡ [ ι-name ψ ν ])
      ι-class ψ = Rec.recVec isSetQ (λ ν → [ ι-name ψ ν ]) (λ ν ν' r → eq/ _ _ (ι-resp ψ ν ν' r))

      ι-class-spec : ∀ {k} (ψ : Formula (Fin k) 1) (η : Vec Q k) → Unique (SatQ ψ η)
                   → ⟨ ¬¬♯ (Σ[ x ∶ Q ] ⟨ SatQ ψ η x ⟩♯) ⟩♯ → ⟨ SatQ ψ η (ι-class ψ .fst η) ⟩♯
      ι-class-spec ψ = elimPropVec
        (λ η → Unique (SatQ ψ η) → ⟨ ¬¬♯ (Σ[ x ∶ Q ] ⟨ SatQ ψ η x ⟩♯) ⟩♯ → ⟨ SatQ ψ η (ι-class ψ .fst η) ⟩♯)
        (λ η → isPropΠ2 λ _ _ → SatQ ψ η _ .fst .snd)
        λ ν u nn → subst (λ y → ⟨ SatQ ψ (classes ν) y ⟩♯) (sym (ι-class ψ .snd ν))
          (subst ⟨_⟩♯ (sym (sat-classes ψ ν _)) (ι-spec ψ ν
            (λ y y′ h h′ → u y y′ (subst ⟨_⟩♯ (sym (sat-classes ψ ν y)) h) (subst ⟨_⟩♯ (sym (sat-classes ψ ν y′)) h′))
            (map¬¬ (λ (w : Σ[ y ∶ Q ] ⟨ SatQ ψ (classes ν) y ⟩♯) → w .fst , subst ⟨_⟩♯ (sat-classes ψ ν (w .fst)) (w .snd)) nn)))

    definable : DefinableDescription
    definable .describe φ u nn = x , subst ⟨_⟩♯ (path x) (ι-class-spec ψ η u′ (map¬¬ shift nn))
      where
      open FormulaPresentation (formula φ) renaming ( constants to η ; body to ψ ; decoding to dec )
      path : (y : Q) → SatQ ψ η y ≡ At._⊨_ Q id (y ∷ []) φ
      path y = sym (⊨-map structure (stableTruth _) (λ i → lookup i η) id ψ (y ∷ [])) ∙ cong (λ χ → At._⊨_ Q id (y ∷ []) χ) dec
      x : Q
      x = ι-class ψ .fst η
      u′ : Unique (SatQ ψ η)
      u′ y y′ h h′ = u y y′ (subst ⟨_⟩♯ (path y) h) (subst ⟨_⟩♯ (path y′) h′)
      shift : Σ[ y ∶ Q ] ⟨ At._⊨_ Q id (y ∷ []) φ ⟩♯ → Σ[ y ∶ Q ] ⟨ SatQ ψ η y ⟩♯
      shift (y , h) = y , subst ⟨_⟩♯ (sym (path y)) h
