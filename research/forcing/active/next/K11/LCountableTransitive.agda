{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K11.LCountableTransitive {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; stableTruth; _↾_ )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _∧̇_; _⇒̇_; ∀̇_ )
import FOL.Semantics
import FOL.ZFModel
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; Ω♯≡; rec♯; ∣_∣♯; isSheaf; sepSheaf; isSheafΣnull; stable→null )
open import Base.InternalClassical using ( sheaf→extraction )
open import V.Hierarchy {ℓ} using ( V♯; sett; _∈_ )
open import V.Description using ( 𝒮̄ᵥ; ∈→; ∈←; ≈→; ≈←; stable∈ )
open import V.Collapse {ℓ} Ω♯r using ( module Collapse; isExt; isTrans )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ; isL; nullIsL; L≡ )
open import L.Model {ℓ} using ( L⊨Basic )
open import K10.LDescribes {ℓ} Ω♯r using ( describesL )
open import K11.NatCoding using ( Tree )
import K11.LSkolemHull
import K11.SemanticTransport
import Forcing.Extraction
open import Forcing.Stable using ( ¬¬♯; rec¬¬; map¬¬; absurd¬¬; strong→weak )

open FOL.ZFModel 𝒮̄ʟ stableTruth using ( module isBasicModel )
open isBasicModel (L⊨Basic Ω♯r) using ( extensional )

module Hull = K11.LSkolemHull.Canonical {ℓ} ds Ω♯r using ( Carrier; Hull; covers; enumeration; structure; value; module At )

private
  underlying : Hull.Carrier → V♯
  underlying a = fst (fst a)

  index : Lift {ℓ-zero} {ℓ} Tree → V♯
  index t = fst (Hull.value (lower t))

uncollapsed : V♯
uncollapsed = sett (Lift {ℓ-zero} {ℓ} Tree) index

member-constructible : (x : V♯) → ⟨ x ∈ uncollapsed ⟩♯ → ⟨ isL x ⟩
member-constructible x = rec♯ (isL x) (nullIsL x)
  (λ { (t , ht) → subst (λ y → ⟨ isL y ⟩) ht (snd (Hull.value (lower t))) })

member-hull : (x : V♯) → ⟨ x ∈ uncollapsed ⟩♯ → Hull.Carrier
member-hull x hx = a , map¬¬ into (strong→weak hx)
  where
  a = x , member-constructible x hx
  into : Σ[ t ∶ Lift {ℓ-zero} {ℓ} Tree ] (index t ≡ x) → Σ[ t ∶ Tree ] (Hull.value t ≡ a)
  into (t , ht) = lower t , L≡ ht

hull-member : (a : Hull.Carrier) → ⟨ underlying a ∈ uncollapsed ⟩♯
hull-member a = stable∈ (underlying a) uncollapsed λ k →
  absurd¬¬ (λ { (t , ht) → k ∣ lift t , cong fst ht ∣♯ }) (snd a)

private module SemH = FOL.Semantics Hull.structure (stableTruth _) using ( module At )

uncollapsed-extensional : isExt uncollapsed
uncollapsed-extensional x y hx hy xy yx = cong fst
  (extensional {a = fst a} {b = fst b} (λ z → Ω♯≡ (outer z .fst) (outer z .snd)))
  where
  a = member-hull x hx
  b = member-hull y hy
  φ : Formula Hull.Carrier zero
  φ = ∀̇ (((var zero ∈̇ con a) ⇒̇ (var zero ∈̇ con b))
    ∧̇ ((var zero ∈̇ con b) ⇒̇ (var zero ∈̇ con a)))
  inner : ⟨ SemH.At._⊨_ Hull.Carrier (λ c → c) [] φ ⟩♯
  inner c = (λ m → ∈← (xy (underlying c) (hull-member c) (∈→ m)))
          , (λ m → ∈← (yx (underlying c) (hull-member c) (∈→ m)))
  outer = subst ⟨_⟩♯ (Hull.At.elementary Hull.Carrier (λ c → c) φ []) inner

private module C = Collapse uncollapsed using ( π; πX; πX-intro; πX-member; πX-trans; π∈-fwd; module InjExt )
private module I = C.InjExt uncollapsed-extensional using ( π-inj; π∈-bwd )

ground : V♯
ground = C.πX

ground-transitive : isTrans ground
ground-transitive = C.πX-trans

structure : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))
structure = 𝒮̄ᵥ ↾ (λ x → fst (x ∈ ground))

Carrier : Type (ℓ-suc ℓ)
Carrier = ZFStructure.S structure

describesHost : isSheaf (ℓ-suc ℓ) Carrier
describesHost = isSheafΣnull ds (λ x → fst (x ∈ ground)) λ x → stable→null (ℓ-suc ℓ) (fst (x ∈ ground)) (stable∈ x ground)

describes : Forcing.Extraction.DefinableDescription structure
describes = Forcing.Extraction.fromSheaf structure describesHost

embedding : Hull.Carrier → Carrier
embedding a = C.π (underlying a) , C.πX-intro (underlying a) (hull-member a)

embedding-injective : (a b : Hull.Carrier) → embedding a ≡ embedding b → a ≡ b
embedding-injective a b h = Σ≡Prop (λ x → snd (fst (Hull.Hull x)))
  (L≡ (I.π-inj (underlying a) (underlying b) (hull-member a) (hull-member b) (cong fst h)))

embedding-onto : (b : Carrier) → ⟨ ¬¬♯ (Σ[ a ∶ Hull.Carrier ] (embedding a ≡ b)) ⟩♯
embedding-onto (b , hb) = map¬¬ (λ { (x , hx , path) → member-hull x hx
  , Σ≡Prop (λ y → snd (fst (y ∈ ground))) path }) (strong→weak (C.πX-member b hb))

membership : (a b : Hull.Carrier)
  → ZFStructure._∈ˢ_ Hull.structure a b
    ≡ ZFStructure._∈ˢ_ structure (embedding a) (embedding b)
membership a b = Ω♯≡
  (λ h → ∈← (C.π∈-fwd (underlying b) (underlying a) (∈→ h) (hull-member a)))
  (λ h → ∈← (I.π∈-bwd (underlying b) (underlying a) (hull-member b) (hull-member a) (∈→ h)))

enumeration : ℕ → Carrier
enumeration n = embedding (Hull.enumeration n)

covers : (b : Carrier) → ⟨ ¬¬♯ (Σ[ n ∶ ℕ ] (enumeration n ≡ b)) ⟩♯
covers b = rec¬¬ target (λ { (a , path) → map¬¬
  (λ { (n , hn) → n , cong embedding hn ∙ path }) (Hull.covers a) })
  (embedding-onto b)
  where
  target : Ω♯ (ℓ-suc ℓ)
  target = ¬¬♯ (Σ[ n ∶ ℕ ] (enumeration n ≡ b))

equality : (a b : Hull.Carrier)
  → ZFStructure._≈ˢ_ Hull.structure a b
    ≡ ZFStructure._≈ˢ_ structure (embedding a) (embedding b)
equality a b = Ω♯≡ (λ e → ≈← (cong C.π (≈→ e)))
  (λ e → ≈← (I.π-inj (underlying a) (underlying b) (hull-member a) (hull-member b) (≈→ e)))

opaque
  inverse-data : (b : Carrier) → Σ[ a ∶ Hull.Carrier ] (embedding a ≡ b)
  inverse-data b = sheaf→extraction Hull.Carrier
    (isSheafΣnull (describesL ds) (λ x → fst (Hull.Hull x)) (λ x → snd (Hull.Hull x)))
    (λ a → ((embedding a ≡ b) , ZFStructure.isSetS structure _ _) , λ P d f → sepSheaf describesHost P d _ _ f)
    (λ a a' p p' → embedding-injective a a' (p ∙ sym p'))
    (embedding-onto b)

inverse : Carrier → Hull.Carrier
inverse b = fst (inverse-data b)

inverse-hit : (b : Carrier) → embedding (inverse b) ≡ b
inverse-hit b = snd (inverse-data b)

intoL : Carrier → ZFStructure.S 𝒮̄ʟ
intoL b = fst (inverse b)

private module Transport = K11.SemanticTransport Hull.structure structure embedding embedding-onto equality membership using ( module At )
private module SemG = FOL.Semantics structure (stableTruth _) using ( module At )
private module SemL = FOL.Semantics 𝒮̄ʟ (stableTruth _) using ( module At )

private
  environment-hit : ∀ {n} (γ : Vec Carrier n)
    → map embedding (map inverse γ) ≡ γ
  environment-hit [] = refl
  environment-hit (x ∷ γ) = cong₂ _∷_ (inverse-hit x) (environment-hit γ)

  environment-L : ∀ {n} (γ : Vec Carrier n)
    → map fst (map inverse γ) ≡ map intoL γ
  environment-L [] = refl
  environment-L (x ∷ γ) = cong₂ _∷_ refl (environment-L γ)

module At {ℓc} (K : Type ℓc) (ι : K → Carrier) where

  private
    ιHull : K → Hull.Carrier
    ιHull k = inverse (ι k)

  private module T = Transport.At K ιHull using ( agree )
  private module H = Hull.At K ιHull using ( elementary )

  elementary : ∀ {n} (φ : Formula K n) (γ : Vec Carrier n)
    → SemG.At._⊨_ K ι γ φ ≡ SemL.At._⊨_ K (λ k → intoL (ι k)) (map intoL γ) φ
  elementary φ γ =
    sym (cong (λ ν → SemG.At._⊨_ K ν γ φ) (funExt (λ k → inverse-hit (ι k))))
    ∙ sym (cong (λ δ → SemG.At._⊨_ K (λ k → embedding (ιHull k)) δ φ) (environment-hit γ))
    ∙ sym (T.agree φ (map inverse γ))
    ∙ H.elementary φ (map inverse γ)
    ∙ cong (λ δ → SemL.At._⊨_ K (λ k → intoL (ι k)) δ φ) (environment-L γ)

  transfer : ∀ {n} (φ : Formula K n) (γ : Vec Carrier n)
    → ⟨ SemL.At._⊨_ K (λ k → intoL (ι k)) (map intoL γ) φ ⟩♯
    → ⟨ SemG.At._⊨_ K ι γ φ ⟩♯
  transfer φ γ = subst ⟨_⟩♯ (sym (elementary φ γ))

sentence-reading : (φ : Formula (⊥* {ℓ-zero}) zero)
  → SemG.At._⊨_ _ ⊥*-rec [] φ ≡ SemL.At._⊨_ _ ⊥*-rec [] φ
sentence-reading φ = At.elementary _ ⊥*-rec φ []
  ∙ cong (λ ι → SemL.At._⊨_ _ ι [] φ) (funExt (λ ()))

models-L-theory : (φ : Formula (⊥* {ℓ-zero}) zero)
  → ⟨ SemL.At._⊨_ _ ⊥*-rec [] φ ⟩♯
  → ⟨ SemG.At._⊨_ _ ⊥*-rec [] φ ⟩♯
models-L-theory φ = subst ⟨_⟩♯ (sym (sentence-reading φ))
