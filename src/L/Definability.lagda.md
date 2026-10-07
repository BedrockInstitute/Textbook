```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Definable subsets of a set
<!--zh-->
# 集合的可定义子集
<!--ja-->
# 集合の定義可能な部分集合
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing; hasSize )
```

<!--en-->
This chapter defines the operator `Def`{.Agda}, which collects the definable subsets of a set: those that a first-order formula defines, with parameters from the set, in the structure that membership induces on it. Satisfaction is read inside that structure and is small, so the result is again a set; the chapter proves the membership theorem `defSet-mem`{.Agda} and, for transitive sets, that a set is included in its `Def`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章定义算子 `Def`{.Agda}，它收集一个集合的可定义子集，即以该集合的元素为参数、由一阶公式在成员关系诱导的结构内所定义的子集。满足关系在该结构内部读取，并且是小的，因此结果仍是一个集合；本章证明成员关系定理 `defSet-mem`{.Agda}，并证明对传递集，集合包含于它的 `Def`{.Agda}。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は作用素 `Def`{.Agda} を定義する。これは集合の定義可能部分集合、すなわちその集合の元をパラメータとし、帰属関係が誘導する構造の中で一階論理式によって定義される部分集合を集める。充足関係はその構造の内部で読まれ、小さいので、結果もまた集合である。帰属関係の定理 `defSet-mem`{.Agda} を示し、推移的集合がその `Def`{.Agda} に含まれることを示す。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Definability {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; hProp♯≡; ∣_∣♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView; _↾_ )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; ⊤̇ )
open import FOL.LevyHierarchy using ( Δ₀ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Relabelling using ( mapΔ₀; ⊨-map )
import FOL.Semantics
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; sett; 𝒮ᵥ; extensionality )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj )
open import V.Constructions {ℓ} Ωr using ( sett-out )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_; Transitive )
```

```agda
private
  rsz : (P : hProp (ℓ-suc ℓ)) → hasSize ℓ P
  rsz = ΩResizing→Resizing Ωr
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module DefOf (A : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  M : S → hProp (ℓ-suc ℓ)
  M x = (x ∈ˢ A) .fst

  SM : Type (ℓ-suc ℓ)
  SM = Σ[ x ∶ S ] (x ∈ᶜ M)

  𝒮M : ZFStructure (ℓ-suc ℓ) _
  𝒮M = 𝒮ᵥ ↾ M

  ι : ⟪ A ⟫ → SM
  ι m = ⟪ A ⟫↪ m , member A m

  module SemanticsM = FOL.Semantics 𝒮M (sheafTruth SM)
  open SemanticsM.At ⟪ A ⟫ ι renaming ( _⊨_ to _⊨ᵐ_ ; ⟦_⟧ to ⟦_⟧ᵐ ) public

  ⊨ᵐ-small : ∀ {n} (φ : Formula ⟪ A ⟫ n) (δ : Vec SM n) → hasSize ℓ ((δ ⊨ᵐ φ) .fst)
  ⊨ᵐ-small φ δ = rsz ((δ ⊨ᵐ φ) .fst)

  smallSat : Formula ⟪ A ⟫ 1 → ⟪ A ⟫ → hProp ℓ
  smallSat φ m = ⊨ᵐ-small φ (ι m ∷ []) .fst

  sat→ : (φ : Formula ⟪ A ⟫ 1) (m : ⟪ A ⟫) → ⟨ smallSat φ m ⟩ → ⟨ (ι m ∷ []) ⊨ᵐ φ ⟩♯
  sat→ φ m = invEq (⊨ᵐ-small φ (ι m ∷ []) .snd)

  sat← : (φ : Formula ⟪ A ⟫ 1) (m : ⟪ A ⟫) → ⟨ (ι m ∷ []) ⊨ᵐ φ ⟩♯ → ⟨ smallSat φ m ⟩
  sat← φ m = equivFun (⊨ᵐ-small φ (ι m ∷ []) .snd)

  defSet : Formula ⟪ A ⟫ 1 → S
  defSet φ = sett (Σ[ m ∶ ⟪ A ⟫ ] ⟨ smallSat φ m ⟩) (λ p → ⟪ A ⟫↪ (p .fst))

  Def : S
  Def = sett (Formula ⟪ A ⟫ 1) defSet
```

```agda
  defSet⊆A : (φ : Formula ⟪ A ⟫ 1) (y : S) → y ∈ᵗ defSet φ → y ∈ᵗ A
  defSet⊆A φ y = sett-out (M y) ((y ∈ˢ A) .snd) λ t q → subst (_∈ᵗ A) q (member A (t .fst))

  defSet-mem : (φ : Formula ⟪ A ⟫ 1) (m : ⟪ A ⟫)
             → (⟪ A ⟫↪ m ∈ˢ defSet φ) ≡ ((ι m ∷ []) ⊨ᵐ φ)
  defSet-mem φ m = hProp♯≡ fwd bwd
    where
    fwd : ⟪ A ⟫↪ m ∈ᵗ defSet φ → ⟨ (ι m ∷ []) ⊨ᵐ φ ⟩♯
    fwd = sett-out (((ι m ∷ []) ⊨ᵐ φ) .fst) (((ι m ∷ []) ⊨ᵐ φ) .snd) λ t q →
      sat→ φ m (subst (λ k → ⟨ smallSat φ k ⟩) (↪-inj q) (t .snd))
    bwd : ⟨ (ι m ∷ []) ⊨ᵐ φ ⟩♯ → ⟪ A ⟫↪ m ∈ᵗ defSet φ
    bwd hφ = ∣ (m , s) , refl ∣♯
      where
      s : ⟨ smallSat φ m ⟩
      s = sat← φ m hφ
```

```agda
  defSet⊤≡A : defSet ⊤̇ ≡ A
  defSet⊤≡A = extensionality (defSet ⊤̇) A (defSet⊆A ⊤̇) sub
    where
    sub : (y : S) → y ∈ᵗ A → y ∈ᵗ defSet ⊤̇
    sub y y∈A = ∣ (m , s) , q ∣♯
      where
      m : ⟪ A ⟫
      m = ∈-asFiber y∈A .fst
      q : ⟪ A ⟫↪ m ≡ y
      q = ∈-asFiber y∈A .snd
      s : ⟨ smallSat ⊤̇ m ⟩
      s = sat← ⊤̇ m (λ z → z)

  Def∋⊆A : (x : S) → x ∈ᵗ Def → (y : S) → y ∈ᵗ x → y ∈ᵗ A
  Def∋⊆A x x∈ y y∈x = sett-out (M y) ((y ∈ˢ A) .snd)
    (λ φ q → defSet⊆A φ y (subst (y ∈ᵗ_) (sym q) y∈x)) x∈
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Refine (Atrans : Transitive M) where
```
</summary>
<div class="submodule-fold-content">

```agda
    atom : ⟪ A ⟫ → Formula ⟪ A ⟫ 1
    atom mₐ = var zero ∈̇ con mₐ

    atom-mem : (mₐ m : ⟪ A ⟫)
             → (⟪ A ⟫↪ m ∈ˢ defSet (atom mₐ)) ≡ (⟪ A ⟫↪ m ∈ˢ ⟪ A ⟫↪ mₐ)
    atom-mem mₐ m = defSet-mem (atom mₐ) m

    defSet-atom≡ : (mₐ : ⟪ A ⟫) → defSet (atom mₐ) ≡ ⟪ A ⟫↪ mₐ
    defSet-atom≡ mₐ = extensionality (defSet (atom mₐ)) (⟪ A ⟫↪ mₐ) sub₁ sub₂
      where
      sub₁ : (y : S) → y ∈ᵗ defSet (atom mₐ) → y ∈ᵗ ⟪ A ⟫↪ mₐ
      sub₁ y = sett-out ((y ∈ˢ ⟪ A ⟫↪ mₐ) .fst) ((y ∈ˢ ⟪ A ⟫↪ mₐ) .snd) λ t q →
        subst (_∈ᵗ ⟪ A ⟫↪ mₐ) q (sat→ (atom mₐ) (t .fst) (t .snd))
      sub₂ : (y : S) → y ∈ᵗ ⟪ A ⟫↪ mₐ → y ∈ᵗ defSet (atom mₐ)
      sub₂ y y∈a = ∣ (m , s) , q ∣♯
        where
        y∈A : y ∈ᵗ A
        y∈A = Atrans {x = ⟪ A ⟫↪ mₐ} {y = y} y∈a (member A mₐ)
        m : ⟪ A ⟫
        m = ∈-asFiber y∈A .fst
        q : ⟪ A ⟫↪ m ≡ y
        q = ∈-asFiber y∈A .snd
        s : ⟨ smallSat (atom mₐ) m ⟩
        s = sat← (atom mₐ) m (subst (_∈ᵗ ⟪ A ⟫↪ mₐ) (sym q) y∈a)

    A⊆Def : (a : S) → a ∈ᵗ A → a ∈ᵗ Def
    A⊆Def a a∈ = ∣ atom (∈-asFiber a∈ .fst) , defSet-atom≡ (∈-asFiber a∈ .fst) ∙ ∈-asFiber a∈ .snd ∣♯
```

```agda
    module Abs = FOL.Absoluteness.Single 𝒮ᵥ M Atrans

    abs-defSet : (φ : Formula ⟪ A ⟫ 1) → Δ₀ φ → (m : ⟪ A ⟫)
               → (⟪ A ⟫↪ m ∈ˢ defSet φ)
                 ≡ ((⟪ A ⟫↪ m ∷ []) Abs.⊨ᵛ (mapFo ι φ))
    abs-defSet φ d m =
        defSet-mem φ m
      ∙ sym (⊨-map Abs.𝒮M ι id φ (ι m ∷ []))
      ∙ Abs.abs₀ (mapΔ₀ ι d) (ι m ∷ [])
```

</div>
</details>

</div>
</details>

