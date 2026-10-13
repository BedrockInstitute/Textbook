{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K11.LSkolemHull {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; stableTruth; module TruthView; _↾_ )
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; isSheafΣnull; caseSheaf; caseSheaf-yes )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.Syntax
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo; embed )
open import FOL.Manipulation.Relabelling using ( ⊨-map; embed-⊨ )
open import FOL.Manipulation.ConstantOccurrences using ( countFo; constantsFo )
open import FOL.Manipulation.ParameterAbstraction using ( absFo; ⊨-abs )
import FOL.Coding
import FOL.Semantics
import K11.Elementarity
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ; isSheafL; _⊨̄_ )
open import L.Axioms.Basic {ℓ} Ω♯r using ( ∅ʟ; foundationL )
open import K11.LWitness {ℓ} ds Ω♯r using ( select )
open import K11.NatCoding
open import Cubical.Foundations.Equiv using ( invEq; equivFun )
open import Cubical.Data.Nat using ( isSetℕ )
open import Cubical.Data.Vec using ( replicate; _++_ )
open import Forcing.Stable using ( ⊥̃; ¬¬♯; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮̄ʟ using ( S )

private
  Seed : Type₁
  Seed = Lift {ℓ-zero} {ℓ-suc ℓ-zero} ℕ

  codeCarrier : ZFStructure (ℓ-suc ℓ-zero) (Ω♯ (ℓ-suc ℓ-zero))
  codeCarrier = record { S = Seed ; isSetS = isOfHLevelLift 2 isSetℕ ; _≈ˢ_ = λ _ _ → ⊥̃ ; _∈ˢ_ = λ _ _ → ⊥̃ }

  private module Coding = FOL.Coding codeCarrier (λ a b → lift (pair (lower a) (lower b))) (λ {a} {b} {c} {d} p → let q = pair-inj (lower a) (lower b) (lower c) (lower d) (cong lower p) in cong lift (fst q) , cong lift (snd q)) lift (cong lower) using ( ⌜_⌝; ⌜⌝-inj )

  up : ℕ → Seed
  up = lift

  down : Seed → ℕ
  down = lower

  lowerTm : ∀ {m} (t : Term ℕ m) → mapTm down (mapTm up t) ≡ t
  lowerTm (con k) = refl
  lowerTm (var i) = refl

  lowerFo : ∀ {m} (χ : Formula ℕ m) → mapFo down (mapFo up χ) ≡ χ
  lowerFo (t ∈̇ u) = cong₂ _∈̇_ (lowerTm t) (lowerTm u)
  lowerFo (t ≐ u) = cong₂ _≐_ (lowerTm t) (lowerTm u)
  lowerFo (φ ∧̇ ψ) = cong₂ _∧̇_ (lowerFo φ) (lowerFo ψ)
  lowerFo (φ ∨̇ ψ) = cong₂ _∨̇_ (lowerFo φ) (lowerFo ψ)
  lowerFo (φ ⇒̇ ψ) = cong₂ _⇒̇_ (lowerFo φ) (lowerFo ψ)
  lowerFo ⊥̇ = refl
  lowerFo (∃̇ φ) = cong ∃̇_ (lowerFo φ)
  lowerFo (∀̇ φ) = cong ∀̇_ (lowerFo φ)
  lowerFo (∀̇∈ t φ) = cong₂ ∀̇∈ (lowerTm t) (lowerFo φ)
  lowerFo (∃̇∈ t φ) = cong₂ ∃̇∈ (lowerTm t) (lowerFo φ)

  code : (n : ℕ) → Formula ℕ (suc n) → ℕ
  code n φ = down (Coding.⌜ mapFo up φ ⌝)

  code-inj : (n : ℕ) (φ ψ : Formula ℕ (suc n)) → code n φ ≡ code n ψ → φ ≡ ψ
  code-inj n φ ψ p = sym (lowerFo φ)
    ∙ cong (mapFo down) (Coding.⌜⌝-inj (mapFo up φ) (mapFo up ψ) (cong up p))
    ∙ lowerFo ψ

  small : (Q : Ω♯ (ℓ-suc ℓ)) → Σ[ R ∶ hProp ℓ ] (⟨ Q ⟩♯ ≃ ⟨ R ⟩)
  small Q = nr (Q .fst) (Q .snd)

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
  choose φ γ = caseSheaf (small (γ ⊨̄ ∃̇ matrix φ) .fst) isSheafL
    (λ h → fst (select (matrix φ) γ (invEq (small (γ ⊨̄ ∃̇ matrix φ) .snd) h))) (λ _ → seed zero)

  choose-spec : ∀ {n} (φ : Formula ℕ (suc n)) (γ : Vec S n)
    → ⟨ γ ⊨̄ ∃̇ matrix φ ⟩♯
    → ⟨ (choose φ γ ∷ γ) ⊨̄ matrix φ ⟩♯
  choose-spec φ γ h = subst (λ x → ⟨ (x ∷ γ) ⊨̄ matrix φ ⟩♯)
    (sym (caseSheaf-yes (small (γ ⊨̄ ∃̇ matrix φ) .fst) isSheafL _ _ (equivFun (small (γ ⊨̄ ∃̇ matrix φ) .snd) h)))
    (snd (select (matrix φ) γ _))

  apply : (n : ℕ) → ℕ → Vec S n → S
  apply n c γ = Decoder.Into.decode (code n) (code-inj n) isSheafL (λ φ → choose φ γ) (seed zero) c

  mutual
    value : Tree → S
    value (leaf n) = seed n
    value (fork (leaf c) args) = apply (fst (unpair c)) (snd (unpair c)) (values (fst (unpair c)) args)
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
  skolem {n} φ args = fork (leaf (pair n (code n φ))) (pack args)

  value-skolem : ∀ {n} (φ : Formula ℕ (suc n)) (args : Vec Tree n)
    → value (skolem φ args) ≡ choose φ (map value args)
  value-skolem {n} φ args =
    cong (λ c → apply (fst c) (snd c) (values (fst c) (pack args))) (unpair-pair n (code n φ))
    ∙ Decoder.Into.decode-encode (code n) (code-inj n) isSheafL (λ ψ → choose ψ (values n (pack args))) (seed zero) φ
    ∙ cong (choose φ) (values-pack args)

  Hull : S → Ω♯ (ℓ-suc ℓ)
  Hull x = ¬¬♯ (Σ[ t ∶ Tree ] (value t ≡ x))

  structure : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))
  structure = 𝒮̄ʟ ↾ (λ x → fst (Hull x))

  Carrier : Type (ℓ-suc ℓ)
  Carrier = ZFStructure.S structure

  element : Tree → Carrier
  element t = value t , ∣ t , refl ∣¬¬

  private module Enumeration = Decoder.Into encodeTree encodeTree-inj (isSheafΣnull isSheafL (λ x → fst (Hull x)) (λ x → snd (Hull x))) element (element (leaf zero)) using ( decode; decode-encode )

  enumeration : ℕ → Carrier
  enumeration = Enumeration.decode

  covers : (x : Carrier) → ⟨ ¬¬♯ (Σ[ n ∶ ℕ ] (enumeration n ≡ x)) ⟩♯
  covers (x , hx) = map¬¬ into hx
    where
    into : Σ[ t ∶ Tree ] (value t ≡ x) → Σ[ n ∶ ℕ ] (enumeration n ≡ (x , hx))
    into (t , h) = encodeTree t , Enumeration.decode-encode t ∙ Σ≡Prop (λ y → snd (fst (Hull y))) h

  contains-seed : (n : ℕ) → ⟨ Hull (seed n) ⟩♯
  contains-seed n = ∣ leaf n , refl ∣¬¬

  environment-codes : ∀ {n} (γ : Vec Carrier n)
    → ⟨ ¬¬♯ (Σ[ args ∶ Vec Tree n ] (map value args ≡ map fst γ)) ⟩♯
  environment-codes [] = ∣ [] , refl ∣¬¬
  environment-codes {suc n} ((x , hx) ∷ γ) = rec¬¬ target
    (λ { (t , ht) → map¬¬ (λ { (args , hs) → (t ∷ args) , cong₂ _∷_ ht hs }) (environment-codes γ) }) hx
    where
    target = ¬¬♯ (Σ[ args ∶ Vec Tree (suc n) ] (map value args ≡ x ∷ map fst γ))

  witness : ∀ {n} (φ : Formula ℕ (suc n)) (γ : Vec Carrier n)
    → ⟨ map fst γ ⊨̄ ∃̇ matrix φ ⟩♯
    → ⟨ ¬¬♯ (Σ[ x ∶ Carrier ] ⟨ (fst x ∷ map fst γ) ⊨̄ matrix φ ⟩♯) ⟩♯
  witness φ γ h = map¬¬ into (environment-codes γ)
    where
    into : Σ[ args ∶ Vec Tree _ ] (map value args ≡ map fst γ)
      → Σ[ x ∶ Carrier ] ⟨ (fst x ∷ map fst γ) ⊨̄ matrix φ ⟩♯
    into (args , path) = element (skolem φ args) , result
      where
      found = choose-spec φ (map value args)
        (subst (λ δ → ⟨ δ ⊨̄ ∃̇ matrix φ ⟩♯) (sym path) h)
      result = subst (λ δ → ⟨ (value (skolem φ args) ∷ δ) ⊨̄ matrix φ ⟩♯) path
        (subst (λ x → ⟨ (x ∷ map value args) ⊨̄ matrix φ ⟩♯)
          (sym (value-skolem φ args)) found)

  private module SemL = FOL.Semantics 𝒮̄ʟ (stableTruth _) using ( module At )

  pure-witness : ∀ {n} (φ : Formula (⊥* {ℓ-zero}) (suc n)) (γ : Vec Carrier n)
    → ⟨ SemL.At._⊨_ _ ⊥*-rec (map fst γ) (∃̇ φ) ⟩♯
    → ⟨ ¬¬♯ (Σ[ x ∶ Carrier ] ⟨ SemL.At._⊨_ _ ⊥*-rec (fst x ∷ map fst γ) φ ⟩♯) ⟩♯
  pure-witness φ γ h = map¬¬ (λ { (x , hx) → x , subst ⟨_⟩♯ (path φ _) hx })
    (witness (embed φ) γ (subst ⟨_⟩♯ (sym (path (∃̇ φ) _)) h))
    where
    path : ∀ {n} (ψ : Formula (⊥* {ℓ-zero}) n) (δ : Vec S n)
      → (δ ⊨̄ matrix (embed ψ)) ≡ SemL.At._⊨_ _ ⊥*-rec δ ψ
    path ψ δ = ⊨-map 𝒮̄ʟ seed (λ x → x) (embed ψ) δ
      ∙ embed-⊨ 𝒮̄ʟ seed ψ δ
      ∙ cong (λ ι → SemL.At._⊨_ _ ι δ ψ) (funExt (λ ()))

  module At {ℓc} (K : Type ℓc) (ι : K → Carrier) where

    private
      ιᴸ : K → S
      ιᴸ k = fst (ι k)

    private module Criterion = K11.Elementarity 𝒮̄ʟ Hull using ( module At )
    private module C = Criterion.At K ι using ( Witness; module FromWitness )

    witnesses : C.Witness
    witnesses {n} φ γ h = map¬¬ (λ { (x , hx) → x
      , subst ⟨_⟩♯ (body-path (fst x)) hx })
      (pure-witness (absFo φ) parameters
        (map¬¬ (λ { (x , hx) → x , subst ⟨_⟩♯ (sym (body-path x)) hx }) h))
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
        ∙ sym (⊨-abs 𝒮̄ʟ ιᴸ φ (x ∷ map fst γ))

    private module E = C.FromWitness witnesses using ( agree )
    private module SemH = FOL.Semantics structure (stableTruth _) using ( module At )

    elementary : ∀ {n} (φ : Formula K n) (γ : Vec Carrier n)
      → SemH.At._⊨_ K ι γ φ ≡ SemL.At._⊨_ K ιᴸ (map fst γ) φ
    elementary = E.agree

    transfer : ∀ {n} (φ : Formula K n) (γ : Vec Carrier n)
      → ⟨ SemL.At._⊨_ K ιᴸ (map fst γ) φ ⟩♯
      → ⟨ SemH.At._⊨_ K ι γ φ ⟩♯
    transfer φ γ = subst ⟨_⟩♯ (sym (elementary φ γ))

  private module WL = Sheafified (TruthView._∈ᵗ_ 𝒮̄ʟ (stableTruth _)) ℓ using ( induction )
  private module WH = Sheafified (TruthView._∈ᵗ_ structure (stableTruth _)) ℓ using ( WellFounded♯; Acc♯; acc; isPropAcc♯; nullAcc♯ )

  well-founded : WH.WellFounded♯
  well-founded (x , hx) = WL.induction foundationL Z nullZ step x hx
    where
    Z : S → hProp (ℓ-suc ℓ)
    Z y = ((h : ⟨ Hull y ⟩♯) → WH.Acc♯ (y , h)) , isPropΠ λ _ → WH.isPropAcc♯
    nullZ : (y : S) → _
    nullZ y P d f h = WH.nullAcc♯ (y , h) P d λ p → f p h
    step : (y : S) → ((z : S) → TruthView._∈ᵗ_ 𝒮̄ʟ (stableTruth _) z y → ⟨ Z z ⟩) → ⟨ Z y ⟩
    step y IH h = WH.acc (λ z z∈ → IH (fst z) z∈ (snd z))

module Canonical = FromSeed (λ _ → ∅ʟ)
