```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Turning a definable injection into an internal code
<!--zh-->
# 把可定义单射化为内部编码
<!--ja-->
# 定義可能な単射を内部コードにする
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.DefinableInjection {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯; rec♯; map♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Recursion {ℓ} Ωr using ( Recursion )
open import L.Recursion.Graph {ℓ} Ωr using () renaming ( module Graph to RecursionGraph )
open import L.Coding.Model {ℓ} Ωr
  using ( svAt; svAt-in; svAt-out; domAt; domAt-in; domAt-out; domAt-intro
        ; valuesInAt; valuesInAt-in; valuesInAt-out )
open import L.Coding.Injection {ℓ} Ωr using ( injAt; injAt-in; injAt-out )
open import L.Cardinal {ℓ} Ωr using ( InjCode; InjL; IsCardinalL )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

## Reading injection codes as one formula

```agda
injCodeAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
injCodeAt f A B = svAt f ∧̇ domAt f A ∧̇ injAt f ∧̇ valuesInAt f B

module InjCodeAt {n : ℕ} (f A B : Fin n) (γ : Vec S n) where
  private
    F D C : S
    F = lookup f γ
    D = lookup A γ
    C = lookup B γ

  read : ⟨ γ ⊨ injCodeAt f A B ⟩♯ → InjCode F D C
  read (sv , dm , ij , ran) =
      svAt-in zero (F ∷ D ∷ []) (λ x y y' p q → svAt-out f γ sv x y y' p q)
    , domAt-intro zero (suc zero) (F ∷ D ∷ []) (λ x →
          rec♯ ((x .fst ∈ D .fst) .fst) ((x .fst ∈ D .fst) .snd)
            (λ t → domAt-out f A γ dm x (t .fst) (t .snd))
        , domAt-in f A γ dm x)
    , injAt-in zero (F ∷ D ∷ []) (λ y x x' p q → injAt-out f γ ij y x x' p q)
    , valuesInAt-out f B γ ran

  fill : InjCode F D C → ⟨ γ ⊨ injCodeAt f A B ⟩♯
  fill (sv , dm , ij , ran) =
      svAt-in f γ (λ x y y' p q → svAt-out zero (F ∷ D ∷ []) sv x y y' p q)
    , domAt-intro f A γ (λ x →
          rec♯ ((x .fst ∈ D .fst) .fst) ((x .fst ∈ D .fst) .snd)
            (λ t → domAt-out zero (suc zero) (F ∷ D ∷ []) dm x (t .fst) (t .snd))
        , domAt-in zero (suc zero) (F ∷ D ∷ []) dm x)
    , injAt-in f γ (λ y x x' p q → injAt-out zero (F ∷ D ∷ []) ij y x x' p q)
    , valuesInAt-in f B γ ran

injLAt : ∀ {n} → Fin n → Fin n → Formula S n
injLAt A B = ∃̇ (injCodeAt zero (suc A) (suc B))

module InjLAt {n : ℕ} (A B : Fin n) (γ : Vec S n) where
  private
    D C : S
    D = lookup A γ
    C = lookup B γ

  read : ⟨ γ ⊨ injLAt A B ⟩♯ → InjL D C
  read = map♯ (λ t → t .fst , InjCodeAt.read zero (suc A) (suc B) (t .fst ∷ γ) (t .snd))

  fill : InjL D C → ⟨ γ ⊨ injLAt A B ⟩♯
  fill = map♯ (λ t → t .fst , InjCodeAt.fill zero (suc A) (suc B) (t .fst ∷ γ) (t .snd))

cardinalAt : ∀ {n} → Fin n → Formula S n
cardinalAt K = ∀̇ ((var zero ∈̇ var (suc K)) ⇒̇ ¬̇ injLAt (suc K) zero)

module CardinalAt {n : ℕ} (K : Fin n) (γ : Vec S n) where
  private
    κ : S
    κ = lookup K γ

  read : ⟨ γ ⊨ cardinalAt K ⟩♯ → IsCardinalL κ
  read h δ δ∈κ inj = lower (h δ δ∈κ (InjLAt.fill (suc K) zero (δ ∷ γ) inj))

  fill : IsCardinalL κ → ⟨ γ ⊨ cardinalAt K ⟩♯
  fill c δ δ∈κ sat = lift (c δ δ∈κ (InjLAt.read (suc K) zero (δ ∷ γ) sat))
```

## What it means for a function to be definable

```agda
record DefinableMap : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    dom cod : S
    fn      : (x : S) → x .fst ∈ᵗ dom .fst → S
    into    : (x : S) (m : x .fst ∈ᵗ dom .fst) → (fn x m) .fst ∈ᵗ cod .fst
    graph   : Formula S 2
    defines : (x : S) (m : x .fst ∈ᵗ dom .fst) → ⟨ (fn x m ∷ x ∷ []) ⊨ graph ⟩♯
    only    : (x : S) (m : x .fst ∈ᵗ dom .fst) (y : S)
            → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → y ≡ fn x m
```

## Constructing the graph inside L

```agda
module Graph (M : DefinableMap) where
  open DefinableMap M public

  private
    R : Recursion
    R = record
      { dom = dom ; graph = graph
      ; funct = λ x m → (fn x m , defines x m)
          , λ v → Σ≡Prop (λ w → ((w ∷ x ∷ []) ⊨ graph) .fst .snd) (sym (only x m (v .fst) (v .snd))) }

  open RecursionGraph R public
    using ( Mem; isPropMem; F; F-in; F-out; Fib; isPropFib; pair-out; γ; sv; dm )

  ran : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst → y .fst ∈ᵗ cod .fst
  ran x y h = subst (_∈ᵗ cod .fst) (sym ((pair-out x y h) .snd)) (into x ((pair-out x y h) .fst))
```

## From external injectivity to a coded injection

```agda
module Inj (M : DefinableMap)
           (inj : (x : S) (m : x .fst ∈ᵗ (DefinableMap.dom M) .fst)
                  (x' : S) (m' : x' .fst ∈ᵗ (DefinableMap.dom M) .fst)
                → (DefinableMap.fn M x m) .fst ≡ (DefinableMap.fn M x' m') .fst
                → x .fst ≡ x' .fst) where
  open Graph M public

  ij : ⟨ γ ⊨ injAt zero ⟩♯
  ij = injAt-in zero γ (λ y x x' p q →
    inj x ((pair-out x y p) .fst) x' ((pair-out x' y q) .fst)
      (sym ((pair-out x y p) .snd) ∙ (pair-out x' y q) .snd))

  code : InjCode F dom cod
  code = sv , dm , ij , ran

  injL : InjL dom cod
  injL = ∣ F , code ∣♯
```
