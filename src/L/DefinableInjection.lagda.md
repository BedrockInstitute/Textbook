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

<!--en-->
This chapter turns an injection that is definable in the metatheory into an injection coded inside the constructible universe. The notions of coded injection and cardinal are first written as formulas (`injCodeAt`{.Agda}, `injLAt`{.Agda}, `cardinalAt`{.Agda}); then, for a `DefinableMap`{.Agda}, replacement collects the graph as a constructible set and yields the coded injection `injL`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把元理论中可定义的单射转化为在可构造宇宙内部编码的单射。编码单射与基数这两个概念先被写成公式 (`injCodeAt`{.Agda}、`injLAt`{.Agda}、`cardinalAt`{.Agda})；随后对 `DefinableMap`{.Agda}，由替换把图收集为可构造集合，得到编码单射 `injL`{.Agda}。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章はメタ理論で定義可能な単射を、構成可能宇宙の内部で符号化された単射に変える。符号化された単射と基数という概念をまず論理式として書き (`injCodeAt`{.Agda}、`injLAt`{.Agda}、`cardinalAt`{.Agda})、次に `DefinableMap`{.Agda} に対して、置換によってグラフを構成可能集合として集め、符号化された単射 `injL`{.Agda} を得る。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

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
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
injCodeAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
injCodeAt f A B = svAt f ∧̇ domAt f A ∧̇ injAt f ∧̇ valuesInAt f B
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module InjCodeAt {n : ℕ} (f A B : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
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
```

</div>
</details>

```agda
injLAt : ∀ {n} → Fin n → Fin n → Formula S n
injLAt A B = ∃̇ (injCodeAt zero (suc A) (suc B))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module InjLAt {n : ℕ} (A B : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    D C : S
    D = lookup A γ
    C = lookup B γ

  read : ⟨ γ ⊨ injLAt A B ⟩♯ → InjL D C
  read = map♯ (λ t → t .fst , InjCodeAt.read zero (suc A) (suc B) (t .fst ∷ γ) (t .snd))

  fill : InjL D C → ⟨ γ ⊨ injLAt A B ⟩♯
  fill = map♯ (λ t → t .fst , InjCodeAt.fill zero (suc A) (suc B) (t .fst ∷ γ) (t .snd))
```

</div>
</details>

```agda
cardinalAt : ∀ {n} → Fin n → Formula S n
cardinalAt K = ∀̇ ((var zero ∈̇ var (suc K)) ⇒̇ ¬̇ injLAt (suc K) zero)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module CardinalAt {n : ℕ} (K : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    κ : S
    κ = lookup K γ

  read : ⟨ γ ⊨ cardinalAt K ⟩♯ → IsCardinalL κ
  read h δ δ∈κ inj = lower (h δ δ∈κ (InjLAt.fill (suc K) zero (δ ∷ γ) inj))

  fill : IsCardinalL κ → ⟨ γ ⊨ cardinalAt K ⟩♯
  fill c δ δ∈κ sat = lift (c δ δ∈κ (InjLAt.read (suc K) zero (δ ∷ γ) sat))
```

</div>
</details>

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

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Graph (M : DefinableMap) where
```
</summary>
<div class="submodule-fold-content">

```agda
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

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Inj (M : DefinableMap)
           (inj : (x : S) (m : x .fst ∈ᵗ (DefinableMap.dom M) .fst)
                  (x' : S) (m' : x' .fst ∈ᵗ (DefinableMap.dom M) .fst)
                → (DefinableMap.fn M x m) .fst ≡ (DefinableMap.fn M x' m') .fst
                → x .fst ≡ x' .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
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

</div>
</details>

