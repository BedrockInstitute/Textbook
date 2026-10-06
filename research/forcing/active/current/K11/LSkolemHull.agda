{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K11.LSkolemHull {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ; _↾_; module hPropView )
open import FOL.Syntax
open import FOL.Manipulation.ConstantMapping using ( mapFo; embed )
open import FOL.Manipulation.Relabelling using ( embed-⊨ )
open import FOL.Manipulation.ConstantOccurrences using ( countFo; constantsFo )
open import FOL.Manipulation.ParameterAbstraction using ( absFo; ⊨-abs )
import FOL.Coding
import FOL.Semantics
import K11.Elementarity
open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import L.Axioms.Basic {ℓ} using ( hasEmptyL; regularityL )
import FOL.ZFModel
open import K11.LWitness {ℓ} lem using ( select )
open import K11.NatCoding
open import Cubical.Data.Nat using ( isSetℕ )
open import Cubical.Data.Vec using ( replicate; _++_ )
open import Cubical.Induction.WellFounded using ( Acc; acc; WellFounded )

open hPropView 𝒮ʟ using ( S )
private module SemL = FOL.Semantics 𝒮ʟ using ( module At )
open SemL.At S id using () renaming ( _⊨_ to _⊨ᴸ_ )

private
  syntaxCarrier : ZFStructureₕ ℓ-zero
  syntaxCarrier = record
    { S = ℕ
    ; isSetS = isSetℕ
    ; _≈ˢ_ = λ a b → (a ≡ b) , isSetℕ a b
    ; _∈ˢ_ = λ _ _ → ⊥ }

private module Coding = FOL.Coding syntaxCarrier pair (λ {a} {b} {c} {d} → pair-inj a b c d) id (λ p → p) using ( ⌜_⌝; ⌜_⌝ᵗ; ⌜⌝-inj )
private module FormulaDecoder (n : ℕ) = Decoder lem (Coding.⌜_⌝ {n = suc n}) (Coding.⌜⌝-inj {n = suc n}) ⊥̇
private module Enumeration = Trees lem using ( covers; enumerate )

private
  map-concat : ∀ {ℓa ℓb} {A : Type ℓa} {B : Type ℓb} {n m}
    (f : A → B) (xs : Vec A n) (ys : Vec A m)
    → map f (xs ++ ys) ≡ map f xs ++ map f ys
  map-concat f [] ys = refl
  map-concat f (x ∷ xs) ys = cong (f x ∷_) (map-concat f xs ys)

  map-compose : ∀ {ℓa ℓb ℓc} {A : Type ℓa} {B : Type ℓb} {C : Type ℓc} {n}
    (f : A → B) (g : B → C) (xs : Vec A n)
    → map g (map f xs) ≡ map (λ x → g (f x)) xs
  map-compose f g [] = refl
  map-compose f g (x ∷ xs) = cong (g (f x) ∷_) (map-compose f g xs)

module FromSeed (seed : ℕ → S) where

  matrix : ∀ {n} → Formula ℕ n → Formula S n
  matrix = mapFo seed

  choose : ∀ {n} → Formula ℕ (suc n) → Vec S n → S
  choose φ γ with lem (γ ⊨ᴸ ∃̇ matrix φ)
  ... | yes h = fst (select (matrix φ) γ h)
  ... | no _ = seed zero

  choose-spec : ∀ {n} (φ : Formula ℕ (suc n)) (γ : Vec S n)
    → ⟨ γ ⊨ᴸ ∃̇ matrix φ ⟩
    → ⟨ (choose φ γ ∷ γ) ⊨ᴸ matrix φ ⟩
  choose-spec φ γ h with lem (γ ⊨ᴸ ∃̇ matrix φ)
  ... | yes h' = snd (select (matrix φ) γ h')
  ... | no nh = ⊥₀-rec (nh h)

  mutual
    value : Tree → S
    value (leaf n) = seed n
    value (fork (leaf code) args) = choose
      (FormulaDecoder.decode (fst (unpair code)) (snd (unpair code)))
      (values (fst (unpair code)) args)
    value (fork (fork _ _) _) = seed zero

    values : (n : ℕ) → Tree → Vec S n
    values zero _ = []
    values (suc n) (leaf _) = replicate (seed zero)
    values (suc n) (fork a args) = value a ∷ values n args

  pack : ∀ {n} → Vec Tree n → Tree
  pack [] = leaf zero
  pack (a ∷ args) = fork a (pack args)

  values-pack : ∀ {n} (args : Vec Tree n) → values n (pack args) ≡ map value args
  values-pack [] = refl
  values-pack (a ∷ args) = cong₂ _∷_ refl (values-pack args)

  skolem : ∀ {n} → Formula ℕ (suc n) → Vec Tree n → Tree
  skolem {n} φ args = fork (leaf (pair n Coding.⌜ φ ⌝)) (pack args)

  value-skolem : ∀ {n} (φ : Formula ℕ (suc n)) (args : Vec Tree n)
    → value (skolem φ args) ≡ choose φ (map value args)
  value-skolem {n} φ args =
    cong (λ code → choose
      (FormulaDecoder.decode (fst code) (snd code))
      (values (fst code) (pack args))) (unpair-pair n Coding.⌜ φ ⌝)
    ∙ cong₂ (choose {n}) (FormulaDecoder.decode-encode n φ) (values-pack args)

  Hull : S → hProp (ℓ-suc ℓ)
  Hull x = (∥ Σ[ t ∶ Tree ] (value t ≡ x) ∥₁) , squash₁

  structure : ZFStructureₕ (ℓ-suc ℓ)
  structure = 𝒮ʟ ↾ Hull

  Carrier : Type (ℓ-suc ℓ)
  Carrier = ZFStructure.S structure

  element : Tree → Carrier
  element t = value t , ∣ t , refl ∣₁

  enumeration : ℕ → Carrier
  enumeration n = element (Enumeration.enumerate n)

  covers : (x : Carrier) → ∥ Σ[ n ∶ ℕ ] (enumeration n ≡ x) ∥₁
  covers (x , hx) = map₁ into hx
    where
    into : Σ[ t ∶ Tree ] (value t ≡ x)
      → Σ[ n ∶ ℕ ] (enumeration n ≡ (x , hx))
    into (t , h) = encodeTree t , Σ≡Prop (λ _ → squash₁)
      (cong value (Enumeration.covers t) ∙ h)

  contains-seed : (n : ℕ) → ⟨ Hull (seed n) ⟩
  contains-seed n = ∣ leaf n , refl ∣₁

  environment-codes : ∀ {n} (γ : Vec Carrier n)
    → ∥ Σ[ args ∶ Vec Tree n ] (map value args ≡ map fst γ) ∥₁
  environment-codes [] = ∣ [] , refl ∣₁
  environment-codes ((x , hx) ∷ γ) = rec₁ squash₁
    (λ { (t , ht) → map₁ (λ { (args , hs) →
      (t ∷ args) , cong₂ _∷_ ht hs }) (environment-codes γ) }) hx

  witness : ∀ {n} (φ : Formula ℕ (suc n)) (γ : Vec Carrier n)
    → ⟨ map fst γ ⊨ᴸ ∃̇ matrix φ ⟩
    → ∥ Σ[ x ∶ Carrier ] ⟨ (fst x ∷ map fst γ) ⊨ᴸ matrix φ ⟩ ∥₁
  witness φ γ h = rec₁ squash₁ into (environment-codes γ)
    where
    into : Σ[ args ∶ Vec Tree _ ] (map value args ≡ map fst γ)
      → ∥ Σ[ x ∶ Carrier ] ⟨ (fst x ∷ map fst γ) ⊨ᴸ matrix φ ⟩ ∥₁
    into (args , path) = ∣ element (skolem φ args) , result ∣₁
      where
      found = choose-spec φ (map value args)
        (subst (λ δ → ⟨ δ ⊨ᴸ ∃̇ matrix φ ⟩) (sym path) h)
      result = subst (λ δ → ⟨ (value (skolem φ args) ∷ δ) ⊨ᴸ matrix φ ⟩) path
        (subst (λ x → ⟨ (x ∷ map value args) ⊨ᴸ matrix φ ⟩)
          (sym (value-skolem φ args)) found)

  pure-witness : ∀ {n} (φ : Formula (⊥* {ℓ-zero}) (suc n)) (γ : Vec Carrier n)
    → ⟨ SemL.At._⊨_ _ ⊥*-rec (map fst γ) (∃̇ φ) ⟩
    → ∥ Σ[ x ∶ Carrier ]
      ⟨ SemL.At._⊨_ _ ⊥*-rec (fst x ∷ map fst γ) φ ⟩ ∥₁
  pure-witness φ γ h = map₁ (λ { (x , hx) → x , subst ⟨_⟩ (path φ _) hx })
    (witness (embed φ) γ (subst ⟨_⟩ (sym (path (∃̇ φ) _)) h))
    where
    path : ∀ {n} (ψ : Formula (⊥* {ℓ-zero}) n) (δ : Vec S n)
      → (δ ⊨ᴸ matrix (embed ψ)) ≡ SemL.At._⊨_ _ ⊥*-rec δ ψ
    path ψ δ =
      FOL.Manipulation.Relabelling.⊨-map 𝒮ʟ seed id (embed ψ) δ
      ∙ embed-⊨ 𝒮ʟ seed ψ δ
      ∙ cong (λ ι → SemL.At._⊨_ _ ι δ ψ) (funExt (λ ()))

  module At {ℓc} (K : Type ℓc) (ι : K → Carrier) where

    private
      ιᴸ : K → S
      ιᴸ k = fst (ι k)

    private module Criterion = K11.Elementarity 𝒮ʟ Hull lem using ( module At )
    private module C = Criterion.At K ι using ( Witness; module FromWitness )

    witnesses : C.Witness
    witnesses {n} φ γ h = map₁ (λ { (x , hx) → x
      , subst ⟨_⟩ (body-path (fst x)) hx })
      (pure-witness (absFo φ) parameters
        (map₁ (λ { (x , hx) → x , subst ⟨_⟩ (sym (body-path x)) hx }) h))
      where
      parameters : Vec Carrier (n + countFo φ)
      parameters = γ ++ map ι (constantsFo φ)

      parameters-path : map fst parameters
        ≡ map fst γ ++ map ιᴸ (constantsFo φ)
      parameters-path = map-concat fst γ (map ι (constantsFo φ))
        ∙ cong (map fst γ ++_) (map-compose ι fst (constantsFo φ))

      body-path : (x : S)
        → SemL.At._⊨_ _ ⊥*-rec (x ∷ map fst parameters) (absFo φ)
          ≡ SemL.At._⊨_ K ιᴸ (x ∷ map fst γ) φ
      body-path x = cong
        (λ δ → SemL.At._⊨_ _ ⊥*-rec (x ∷ δ) (absFo φ)) parameters-path
        ∙ sym (⊨-abs 𝒮ʟ ιᴸ φ (x ∷ map fst γ))

    private module E = C.FromWitness witnesses using ( agree )

    elementary : ∀ {n} (φ : Formula K n) (γ : Vec Carrier n)
      → FOL.Semantics.At._⊨_ structure K ι γ φ
        ≡ SemL.At._⊨_ K ιᴸ (map fst γ) φ
    elementary = E.agree

    transfer : ∀ {n} (φ : Formula K n) (γ : Vec Carrier n)
      → ⟨ SemL.At._⊨_ K ιᴸ (map fst γ) φ ⟩
      → ⟨ FOL.Semantics.At._⊨_ structure K ι γ φ ⟩
    transfer φ γ = subst ⟨_⟩ (sym (elementary φ γ))

  private
    accessibility : (x : Carrier)
      → Acc (hPropView._∈ᵗ_ 𝒮ʟ) (fst x)
      → Acc (hPropView._∈ᵗ_ structure) x
    accessibility x (acc below) = acc
      (λ y hy → accessibility y (below (fst y) hy))

  well-founded : WellFounded (hPropView._∈ᵗ_ structure)
  well-founded x = accessibility x (regularityL (fst x))

private module ModelL = FOL.ZFModel 𝒮ʟ using ( ℩ )

emptyL : S
emptyL = ModelL.℩ hasEmptyL

module Canonical = FromSeed (λ _ → emptyL)
