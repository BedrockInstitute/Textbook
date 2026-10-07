```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The comparison formulas mean what the names say
<!--zh-->
# 比较公式的含义即名字所言
<!--ja-->
# 比較の論理式は名前の言うとおりの意味をもつ
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter proves that the formulas for name comparison are adequate: a concrete name can be inserted into the formulas (`NameAt-fill`{.Agda}), whereas a satisfying assignment is read back only as the sheaf existential statement that suitable names exist (`NameAt-read`{.Agda}). The same holds for leastness among the names of one set and for the comparison of least names. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明名字比较的公式是充分的：具体的名字可以填入公式 (`NameAt-fill`{.Agda})，而由一个满足的赋值反向读取，只得到适当名字存在这一层化存在量化的断言 (`NameAt-read`{.Agda})。对同一集合的名字中的最小性，以及对两个最小名字的比较，情形相同。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、名前の比較を表す論理式が妥当であることを証明する。具体的な名前は論理式に代入できる (`NameAt-fill`{.Agda}) が、充足する割り当てから読み戻せるのは、適切な名前が存在するという層化存在量化の主張だけである (`NameAt-read`{.Agda})。同じ集合を指示する名前の中での最小性と、二つの最小の名前の比較についても同様である。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.NameComparisonAdequacy {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; map♯; bind♯; recΩ; absurd♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Absoluteness
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapFo-comp; embed )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; extensionality )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( #_; ω; ω→ )
open import V.Coding {ℓ} Ωr using ( pr; module VCode )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Ordinal {ℓ} Ωr using ( #∈ω; ω-ord )
open import L.Axioms.Basic {ℓ} Ωr using ( ∅ʟ; LsetS )
open import L.Coding.Environment {ℓ} Ωr using ( env )
open import L.Coding.Model {ℓ} Ωr using ( envOverAt; envOverAt-transport; domAt )
open import L.Coding.Expressions {ℓ} Ωr using ( extAt-in; extAt-out; numL; consAtL )
open import L.Coding.EnvironmentSet {ℓ} Ωr using ( module Recover; envS; envOver )
open import L.Coding.SatisfactionGraph {ℓ} Ωr using ( satGraphAt )
open import L.Coding.Satisfaction {ℓ} Ωr using ( Sat )
open import L.Coding.SatisfactionBridge {ℓ} Ωr
  using ( consAtL-in; consAtL-out; asConst; values; envFor; envFor-graph )
  renaming ( graph to envGraph )
open import L.Coding.CodeSet {ℓ} Ωr using ( keyS; AllCodes )
open import L.Coding.UniformSatisfaction {ℓ} Ωr
  using ( val-at; val-sat; keyIn; keyIn≡; keyIn∈; module Table )
open import L.Choice.CanonicalNames {ℓ} Ωr using ( module Naming; limitCode )
open import L.Choice.FiniteStageOrders {ℓ} Ωr using ( Limit; limitOrder )
open import L.Choice.NameComparison {ℓ} Ωr
  using ( NameAt; NameAt-in; LeastNameAt; ≺At; StepAt; StepOf; StepAt-in; StepAt-out; DenoteOf; DenoteBody; DenoteBody-in; DenoteBody-out
        ; FreeAt; codeFree-in; codeFree-out
        ; graphAt-value; graphAt-only
        ; domAt-numeral; domAt-fill; module Adequacy )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯ )
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Data.Vec.Properties using ( FinVec→Vec; FinVec→Vec→FinVec )
open import Cubical.Foundations.Transport using ( constSubstCommSlice )
```

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  sh2 : ∀ {n} → Fin n → Fin (suc (suc n))
  sh2 i = suc (suc i)

  sh3 : ∀ {n} → Fin n → Fin (suc (suc (suc n)))
  sh3 i = suc (suc (suc i))

  sh5 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc (suc n)))))
  sh5 i = suc (suc (suc (suc (suc i))))

  sh6 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc (suc (suc n))))))
  sh6 i = suc (suc (suc (suc (suc (suc i)))))

  s6a a6a e6a s6b a6b e6b : ∀ {n} → Fin (suc (suc (suc (suc (suc (suc n))))))
  s6a = suc (suc (suc (suc (suc zero))))
  a6a = suc (suc (suc (suc zero)))
  e6a = suc (suc (suc zero))
  s6b = suc (suc zero)
  a6b = suc zero
  e6b = zero

lookup-map : {ℓ' ℓ'' : Level} {X : Type ℓ'} {Y : Type ℓ''} (f : X → Y)
             {k : ℕ} (v : Vec X k) (i : Fin k)
           → lookup i (map f v) ≡ f (lookup i v)
lookup-map f (x ∷ v) zero    = refl
lookup-map f (x ∷ v) (suc i) = lookup-map f v i

lookup-tab : {ℓ' : Level} {X : Type ℓ'} {k : ℕ} (g : Fin k → X) (i : Fin k)
           → lookup i (FinVec→Vec g) ≡ g i
lookup-tab g i j = FinVec→Vec→FinVec g j i
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module At (A : V♯) (pA : ⟨ isL A ⟩) (w : SWO♯ ⟪ A ⟫) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Aʟ : S
    Aʟ = A , pA

    module NM = Naming A w

  open Adequacy A pA w using ( ix; pfam; module Keys )
  open NM using
    ( Name; arity; formula; params; codeOf; denote; environment
    ; _≺ₙ_ )
```

```agda
  paramSeq-in : ∀ {n} (e a B : Fin n) (γ : Vec S n) (k : ℕ) (g : Fin k → ⟪ A ⟫)
              → (lookup e γ) .fst ≡ env (λ i → ix (g i))
              → (lookup a γ) .fst ≡ # k
              → (lookup B γ) .fst ≡ A
              → ⟨ γ ⊨ envOverAt e a B ⟩♯
  paramSeq-in e a B γ k g qe qa qB =
    envOverAt-transport (Aʟ ∷ (# k , numL k) ∷ envS Aʟ g ∷ []) γ
      (suc (suc zero)) (suc zero) zero e a B
      (sym qe) (sym qa) (sym qB) (envOver Aʟ g)
```

```agda
  private
    ix-tab : {k : ℕ} (g : Fin k → ⟪ A ⟫)
           → env (λ i → ix (g i)) ≡ env (λ i → ix (lookup i (FinVec→Vec g)))
    ix-tab g = cong env (funExt (λ i → cong ix (sym (lookup-tab g i))))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (e a B : Fin n) (γ : Vec S n) (k : ℕ)
           (qa : (lookup a γ) .fst ≡ # k) (qB : (lookup B γ) .fst ≡ A)
           (h : ⟨ γ ⊨ envOverAt e a B ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private module R = Recover Aʟ k γ e a B qa qB h

    paramSeq-out : Vec ⟪ A ⟫ k
    paramSeq-out = FinVec→Vec R.g

    paramSeq-rec : (lookup e γ) .fst ≡ env (λ i → ix (R.g i))
    paramSeq-rec = R.recovers

    paramSeq-tab : env (λ i → ix (R.g i)) ≡ env (λ i → ix (lookup i paramSeq-out))
    paramSeq-tab = ix-tab R.g

    paramSeq-graph : (lookup e γ) .fst
                   ≡ env (λ i → ix (lookup i paramSeq-out))
    paramSeq-graph = paramSeq-rec ∙ paramSeq-tab
```

</div>
</details>

```agda
  opaque
    envAt : Name → ⟪ A ⟫ → S
    envAt t m = envFor Aʟ (environment t m)

    envAt-fst : (t : Name) (m : ⟪ A ⟫)
              → (envAt t m) .fst ≡ envGraph Aʟ (environment t m)
    envAt-fst t m = envFor-graph Aʟ (environment t m)

    numAt : ℕ → S
    numAt j = # j , numL j

    numAt-fst : (j : ℕ) → (numAt j) .fst ≡ # j
    numAt-fst j = refl

    keyAt : Name → S
    keyAt t = keyIn Aʟ (embed (formula t))

    keyAt-fst : (t : Name)
              → (keyAt t) .fst ≡ (keyS Aʟ (embed (formula t))) .fst
    keyAt-fst t = keyIn≡ Aʟ (embed (formula t))

    keyAt-∈ : (t : Name) → ⟨ keyAt t ∈ˢ AllCodes Aʟ ⟩♯
    keyAt-∈ t = keyIn∈ Aʟ (embed (formula t))

    valOf : (x : S) → ⟨ x ∈ˢ AllCodes Aʟ ⟩♯ → S
    valOf x x∈ = Table.val Aʟ Aʟ x x∈

  opaque
    unfolding valOf

    valOf-at : ∀ {m} (ψ : Formula ⟪ A ⟫ m) (x : S) (x∈ : ⟨ x ∈ˢ AllCodes Aʟ ⟩♯)
             → x .fst ≡ (keyS Aʟ ψ) .fst
             → valOf x x∈ ≡ Sat Aʟ (mapFo (asConst Aʟ) ψ)
    valOf-at ψ x x∈ q = val-at Aʟ Aʟ ψ x x∈ q

    valOf-sat : ∀ {m} (ψ : Formula ⟪ A ⟫ m) (x : S) (x∈ : ⟨ x ∈ˢ AllCodes Aʟ ⟩♯)
              → x .fst ≡ (keyS Aʟ ψ) .fst
              → (δ : Vec NM.DA.SM m) (z : S) → z .fst ≡ envGraph Aʟ δ
              → (z ∈ˢ valOf x x∈) ≡ (δ NM.DA.⊨ᵐ ψ)
    valOf-sat ψ x x∈ q δ z qz = val-sat Aʟ ψ x x∈ q δ z qz

  opaque
    valAt : Name → S
    valAt t = valOf (keyAt t) (keyAt-∈ t)

    valAt-val : (t : Name) → valAt t ≡ valOf (keyAt t) (keyAt-∈ t)
    valAt-val t = refl
```

```agda
  private
    sameEmbed : ∀ {m} (χ : Formula (⊥* {ℓ}) m)
              → mapFo ⟪ A ⟫↪ (embed χ) ≡ embed χ
    sameEmbed χ = mapFo-comp ⊥*-rec ⟪ A ⟫↪ χ
                ∙ cong (λ f → mapFo f χ) (funExt (λ b → ⊥*-rec b))

    keyCode : ∀ {m} (χ : Formula (⊥* {ℓ}) m)
            → (keyS Aʟ (embed χ)) .fst ≡ pr (# m) ((limitCode χ) .fst)
    keyCode χ = cong (λ u → pr (# _) VCode.⌜ u ⌝) (sameEmbed χ)

    valuesOf : (t : Name)
             → env (pfam t) ≡ envGraph Aʟ (map NM.DA.ι (params t))
    valuesOf t = cong env (funExt (λ i →
      sym (cong (λ p → p .fst) (lookup-map NM.DA.ι (params t) i))))

    valuesL : (t : Name) (m : ⟪ A ⟫) (i : Fin (suc (arity t)))
            → ⟨ isL (values Aʟ (environment t m) i) ⟩
    valuesL t m i =
      isL-trans ((lookup i (environment t m)) .snd) pA
```

```agda
  private
    denoteMem : (t : Name) (y : V♯) → y ∈ᵗ denote t → y ∈ᵗ A
    denoteMem t y = recΩ (y ∈ A) step
      where
      step : Σ[ p ∶ Σ[ mm ∶ ⟪ A ⟫ ] ⟨ NM.satAt t mm ⟩ ] (⟪ A ⟫↪ (p .fst) ≡ y)
           → y ∈ᵗ A
      step (p , q) = subst (λ u → u ∈ᵗ A) q (member A (p .fst))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Named {n : ℕ} (B C C₀ s a e d : Fin n) (γ : Vec S n)
               (qB : lookup B γ ≡ Aʟ)
               (qC : (lookup C γ) .fst ≡ (AllCodes Aʟ) .fst)
               (q₀ : (lookup C₀ γ) .fst ≡ (AllCodes ∅ʟ) .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      Fo : S → ℕ → Type ℓ
      Fo X j = Formula ⟪ X .fst ⟫ j

      ψAt : (t : Name) → Fo (lookup B γ) (suc (arity t))
      ψAt t = subst (λ X → Fo X (suc (arity t))) (sym qB) (embed (formula t))

      keyψ : (t : Name)
           → (keyS (lookup B γ) (ψAt t)) .fst
           ≡ (keyS Aʟ (embed (formula t))) .fst
      keyψ t = sym (constSubstCommSlice (λ X → Fo X (suc (arity t))) V♯
        (λ X ψ → (keyS X ψ) .fst) (sym qB) (embed (formula t)))

      satψ : (t : Name)
           → (Sat (lookup B γ) (mapFo (asConst (lookup B γ)) (ψAt t))) .fst
           ≡ (Sat Aʟ (mapFo (asConst Aʟ) (embed (formula t)))) .fst
      satψ t = sym (constSubstCommSlice (λ X → Fo X (suc (arity t))) V♯
        (λ X ψ → (Sat X (mapFo (asConst X) ψ)) .fst)
        (sym qB) (embed (formula t)))

    Data : Name → Type (ℓ-suc ℓ)
    Data t = ((lookup s γ) .fst ≡ (codeOf t) .fst)
           × ( ((lookup a γ) .fst ≡ # (arity t))
             × ( ((lookup e γ) .fst ≡ env (pfam t))
               × ((lookup d γ) .fst ≡ denote t) ) )

    module Body (t : Name) (qs : (lookup s γ) .fst ≡ (codeOf t) .fst)
                (qa : (lookup a γ) .fst ≡ # (arity t))
                (qe : (lookup e γ) .fst ≡ env (pfam t)) where
      private
        δp : Vec NM.DA.SM (arity t)
        δp = map NM.DA.ι (params t)

        qd' : (lookup e γ) .fst ≡ envGraph Aʟ δp
        qd' = qe ∙ valuesOf t

        qkey : (keyAt t) .fst
             ≡ pr ((numAt (suc (arity t))) .fst) ((lookup s γ) .fst)
        qkey = keyAt-fst t ∙ keyCode (formula t)
             ∙ cong (pr (# (suc (arity t)))) (sym qs)
             ∙ cong (λ u → pr u ((lookup s γ) .fst))
                 (sym (numAt-fst (suc (arity t))))

      denote-fill : (z : S) (m : ⟪ A ⟫) → ⟪ A ⟫↪ m ≡ z .fst
                  → ⟪ A ⟫↪ m ∈ᵗ denote t → DenoteOf B C s e γ z
      denote-fill z m qm hz =
        envAt t m , (numAt (suc (arity t)) , (keyAt t , (valAt t
        , ( hcons , (hdom , (hkey , (qkey , (hgraph , hmem))))))))
        where
        hcons : ⟨ (envAt t m ∷ z ∷ γ) ⊨ consAtL zero (suc zero) (sh2 e) ⟩♯
        hcons = consAtL-in Aʟ δp (NM.DA.ι m) (envAt t m ∷ z ∷ γ)
                  zero (suc zero) (sh2 e) qd' (sym qm) (envAt-fst t m)

        hdom : ⟨ (numAt (suc (arity t)) ∷ envAt t m ∷ z ∷ γ)
                 ⊨ domAt (suc zero) zero ⟩♯
        hdom = domAt-fill (suc zero) zero
                 (numAt (suc (arity t)) ∷ envAt t m ∷ z ∷ γ)
                 (suc (arity t)) (values Aʟ (environment t m)) (valuesL t m)
                 (envAt-fst t m) (numAt-fst (suc (arity t)))

        hkey : (keyAt t) .fst ∈ᵗ (lookup C γ) .fst
        hkey = subst (λ u → (keyAt t) .fst ∈ᵗ u) (sym qC) (keyAt-∈ t)

        hgraph : ⟨ (valAt t ∷ keyAt t ∷ numAt (suc (arity t)) ∷ envAt t m
                    ∷ z ∷ γ) ⊨ satGraphAt (sh5 B) (suc zero) zero ⟩♯
        hgraph = graphAt-value (sh5 B) (suc zero) zero
                   (valAt t ∷ keyAt t ∷ numAt (suc (arity t)) ∷ envAt t m
                    ∷ z ∷ γ) (ψAt t)
                   (keyAt-fst t ∙ sym (keyψ t))
                   ( cong (λ p → p .fst) (valAt-val t)
                   ∙ cong (λ p → p .fst) (valOf-at (embed (formula t))
                                 (keyAt t) (keyAt-∈ t) (keyAt-fst t))
                   ∙ sym (satψ t) )

        hmem : (envAt t m) .fst ∈ᵗ (valAt t) .fst
        hmem = subst (λ u → ⟨ envAt t m ∈ˢ u ⟩♯) (sym (valAt-val t)) inTable
          where
          inner : ⟨ environment t m NM.DA.⊨ᵐ embed (formula t) ⟩♯
          inner = subst ⟨_⟩♯ (NM.denote-mem t m) hz

          inTable : ⟨ envAt t m ∈ˢ valOf (keyAt t) (keyAt-∈ t) ⟩♯
          inTable = subst ⟨_⟩♯
            (sym (valOf-sat (embed (formula t)) (keyAt t) (keyAt-∈ t)
                    (keyAt-fst t) (environment t m) (envAt t m)
                    (envAt-fst t m))) inner

      denote-read : (z : S) (m : ⟪ A ⟫) → ⟪ A ⟫↪ m ≡ z .fst
                  → DenoteOf B C s e γ z → ⟪ A ⟫↪ m ∈ᵗ denote t
      denote-read z m qm (c , (k , (key , (v , (hc , (hk , (hi , (hp , (hg , hm)))))))))
        = subst ⟨_⟩♯ (sym (NM.denote-mem t m)) inner
        where
        qcg : c .fst ≡ envGraph Aʟ (environment t m)
        qcg = consAtL-out Aʟ δp (NM.DA.ι m) (c ∷ z ∷ γ)
                zero (suc zero) (sh2 e) qd' (sym qm) hc

        qk : k .fst ≡ # (suc (arity t))
        qk = domAt-numeral (suc zero) zero (k ∷ c ∷ z ∷ γ) (suc (arity t))
               (values Aʟ (environment t m)) (valuesL t m) qcg hk

        qkey' : key .fst ≡ (keyS Aʟ (embed (formula t))) .fst
        qkey' = hp ∙ cong (λ u → pr u ((lookup s γ) .fst)) qk
              ∙ cong (pr (# (suc (arity t)))) qs ∙ sym (keyCode (formula t))

        key∈ : ⟨ key ∈ˢ AllCodes Aʟ ⟩♯
        key∈ = subst (λ u → key .fst ∈ᵗ u) qC hi

        qval₁ : v .fst ≡ (Sat (lookup B γ) (mapFo (asConst (lookup B γ)) (ψAt t))) .fst
        qval₁ = graphAt-only (sh5 B) (suc zero) zero
                 (v ∷ key ∷ k ∷ c ∷ z ∷ γ) (ψAt t) (qkey' ∙ sym (keyψ t)) hg

        qval : v .fst ≡ (valOf key key∈) .fst
        qval = (qval₁ ∙ satψ t)
             ∙ sym (cong (λ p → p .fst) (valOf-at (embed (formula t)) key key∈ qkey'))

        inTable : ⟨ c ∈ˢ valOf key key∈ ⟩♯
        inTable = subst (λ u → c .fst ∈ᵗ u) qval hm

        inner : ⟨ environment t m NM.DA.⊨ᵐ embed (formula t) ⟩♯
        inner = subst ⟨_⟩♯
          (valOf-sat (embed (formula t)) key key∈ qkey'
             (environment t m) c qcg) inTable

      member-fill : (z : S) → z .fst ∈ᵗ denote t
                  → z .fst ∈ᵗ (lookup B γ) .fst × DenoteOf B C s e γ z
      member-fill z hz = subst (λ u → z .fst ∈ᵗ u) (sym (cong (λ p → p .fst) qB)) hA
        , denote-fill z (fib .fst) (fib .snd)
            (subst (λ u → u ∈ᵗ denote t) (sym (fib .snd)) hz)
        where
        hA : z .fst ∈ᵗ A
        hA = denoteMem t (z .fst) hz
        fib : Σ[ mm ∶ ⟪ A ⟫ ] (⟪ A ⟫↪ mm ≡ z .fst)
        fib = ∈-asFiber {z = z .fst} {v = A} hA

      member-read : (z : S) → z .fst ∈ᵗ (lookup B γ) .fst
                  → DenoteOf B C s e γ z → z .fst ∈ᵗ denote t
      member-read z hz hDen = subst (λ u → u ∈ᵗ denote t) (fib .snd)
        (denote-read z (fib .fst) (fib .snd) hDen)
        where
        fib : Σ[ mm ∶ ⟪ A ⟫ ] (⟪ A ⟫↪ mm ≡ z .fst)
        fib = ∈-asFiber {z = z .fst} {v = A}
          (subst (λ u → z .fst ∈ᵗ u) (cong (λ p → p .fst) qB) hz)
```

```agda
    NameAt-fill : (t : Name) → Data t → ⟨ γ ⊨ NameAt B C C₀ s a e d ⟩♯
    NameAt-fill t (qs , (qa , (qe , qd))) =
      NameAt-in B C C₀ s a e d γ hf ha he into back
      where
      module Bt = Body t qs qa qe

      hf : ⟨ γ ⊨ FreeAt C₀ s a ⟩♯
      hf = codeFree-in C₀ s a γ (arity t) q₀ qa (formula t) qs

      ha : (lookup a γ) .fst ∈ᵗ ω
      ha = subst (λ u → u ∈ᵗ ω) (sym qa) (#∈ω (arity t))

      he : ⟨ γ ⊨ envOverAt e a B ⟩♯
      he = paramSeq-in e a B γ (arity t) (λ i → lookup i (params t)) qe qa
             (cong (λ p → p .fst) qB)

      into : (z : S) → z .fst ∈ᵗ (lookup d γ) .fst
           → z .fst ∈ᵗ (lookup B γ) .fst × DenoteOf B C s e γ z
      into z hz = Bt.member-fill z (subst (λ u → z .fst ∈ᵗ u) qd hz)

      back : (z : S) → z .fst ∈ᵗ (lookup B γ) .fst → DenoteOf B C s e γ z
           → z .fst ∈ᵗ (lookup d γ) .fst
      back z hzB hDen = subst (λ u → z .fst ∈ᵗ u) (sym qd)
        (Bt.member-read z hzB hDen)

    NameAt-read : ⟨ γ ⊨ NameAt B C C₀ s a e d ⟩♯ → ∥ Σ[ t ∶ Name ] Data t ∥♯[ ℓ ]
    NameAt-read (hf , (ha , (he , hd))) =
      bind♯ (ω→ ha) atArity
      where
      atCode : (k : ℕ) (qa : (lookup a γ) .fst ≡ # k)
             → Σ[ χ ∶ Formula (⊥* {ℓ}) (suc k) ]
                 ((lookup s γ) .fst ≡ (limitCode χ) .fst)
             → Σ[ t ∶ Name ] Data t
      atCode k qa (χ , qs) = t , (qs , (qa , (qe , qd)))
        where
        t : Name
        t = k , (χ , paramSeq-out e a B γ k qa (cong (λ p → p .fst) qB) he)

        qe : (lookup e γ) .fst ≡ env (pfam t)
        qe = paramSeq-graph e a B γ k qa (cong (λ p → p .fst) qB) he

        module Bt = Body t qs qa qe

        fwd : (y : V♯) → y ∈ᵗ (lookup d γ) .fst → y ∈ᵗ denote t
        fwd y hy = recΩ (y ∈ denote t)
          (Bt.member-read z (body .fst)) (body .snd)
          where
          z : S
          z = y , isL-trans hy ((lookup d γ) .snd)
          body : z .fst ∈ᵗ (lookup B γ) .fst × ∥ DenoteOf B C s e γ z ∥♯[ ℓ ]
          body = DenoteBody-out B C s e γ z
                   (extAt-out d (DenoteBody B C s e) γ hd z hy)

        bwd : (y : V♯) → y ∈ᵗ denote t → y ∈ᵗ (lookup d γ) .fst
        bwd y hy = extAt-in d (DenoteBody B C s e) γ hd z
          (DenoteBody-in B C s e γ z (body .fst) (body .snd))
          where
          z : S
          z = y , isL-trans (denoteMem t y hy) pA
          body : z .fst ∈ᵗ (lookup B γ) .fst × DenoteOf B C s e γ z
          body = Bt.member-fill z hy

        qd : (lookup d γ) .fst ≡ denote t
        qd = extensionality ((lookup d γ) .fst) (denote t) fwd bwd

      atArity : Σ[ k ∶ ℕ ] ((lookup a γ) .fst ≡ # k)
              → ∥ Σ[ t ∶ Name ] Data t ∥♯[ ℓ ]
      atArity (k , qk) = map♯ (atCode k qk)
        (codeFree-out C₀ s a γ k q₀ qk hf)
```

</div>
</details>

```agda
  opaque
    codeEl : Name → S
    codeEl t = (codeOf t) .fst
             , isL-trans ((codeOf t) .snd) ((LsetS ω ω-ord) .snd)

    codeEl-fst : (t : Name) → (codeEl t) .fst ≡ (codeOf t) .fst
    codeEl-fst t = refl

    envEl : Name → S
    envEl t = envS Aʟ (λ i → lookup i (params t))

    envEl-fst : (t : Name) → (envEl t) .fst ≡ env (pfam t)
    envEl-fst t = refl
```

```agda
  open SWO♯ limitOrder using () renaming ( _<∙_ to _≺ˡ_ )
  open SWO♯ w using () renaming ( _<∙_ to _≺ₚ_ )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Least (Rs Ps : S)
               (Rrep : (u v : Limit) → pr (u .fst) (v .fst) ∈ᵗ Rs .fst → u ≺ˡ v)
               (Rfill : (u v : Limit) → u ≺ˡ v → pr (u .fst) (v .fst) ∈ᵗ Rs .fst)
               (Prep : (u v : ⟪ A ⟫) → pr (ix u) (ix v) ∈ᵗ Ps .fst → u ≺ₚ v)
               (Pfill : (u v : ⟪ A ⟫) → u ≺ₚ v → pr (ix u) (ix v) ∈ᵗ Ps .fst)
               where
```
</summary>
<div class="submodule-fold-content">

```agda
    private module K = Keys Rs Ps Rrep Rfill Prep Pfill

    module Min {n : ℕ} (R P B C C₀ s a e d : Fin n) (γ : Vec S n)
               (qR : (lookup R γ) .fst ≡ Rs .fst)
               (qP : (lookup P γ) .fst ≡ Ps .fst)
               (qB : lookup B γ ≡ Aʟ)
               (qC : (lookup C γ) .fst ≡ (AllCodes Aʟ) .fst)
               (q₀ : (lookup C₀ γ) .fst ≡ (AllCodes ∅ʟ) .fst) where
      private module N = Named B C C₀ s a e d γ qB qC q₀

      IsMin : Name → Type (ℓ-suc ℓ)
      IsMin t = (t' : Name) → (lookup d γ) .fst ≡ denote t'
              → t' ≺ₙ t → ⊥₀

      Least : Name → Type (ℓ-suc ℓ)
      Least t = N.Data t × IsMin t

      LeastAt-fill : (t : Name) → Least t
                   → ⟨ γ ⊨ LeastNameAt R P B C C₀ s a e d ⟩♯
      LeastAt-fill t (dt , mt) = N.NameAt-fill t dt , univ
        where
        univ : (s' a' e' : S)
             → ⟨ (e' ∷ a' ∷ s' ∷ γ) ⊨ NameAt (sh3 B) (sh3 C) (sh3 C₀)
                   (suc (suc zero)) (suc zero) zero (sh3 d) ⟩♯
             → ⟨ (e' ∷ a' ∷ s' ∷ γ) ⊨ ≺At (sh3 R) (sh3 P)
                   (suc (suc zero)) (suc zero) zero (sh3 s) (sh3 a) (sh3 e) ⟩♯
             → Lift {j = ℓ-suc ℓ} ⊥₀
        univ s' a' e' hn hlt = lift (absurd♯ step
          (Named.NameAt-read (sh3 B) (sh3 C) (sh3 C₀) (suc (suc zero))
             (suc zero) zero (sh3 d) (e' ∷ a' ∷ s' ∷ γ) qB qC q₀ hn))
          where
          step : Σ[ t' ∶ Name ] Named.Data (sh3 B) (sh3 C) (sh3 C₀)
                   (suc (suc zero)) (suc zero) zero (sh3 d)
                   (e' ∷ a' ∷ s' ∷ γ) qB qC q₀ t'
               → ⊥₀
          step (t' , (qs' , (qa' , (qe' , qd')))) =
            absurd♯ (mt t' qd')
              (K.order-out (sh3 R) (sh3 P) (suc (suc zero)) (suc zero) zero
                 (sh3 s) (sh3 a) (sh3 e) (e' ∷ a' ∷ s' ∷ γ) t' t
                 qR qP qs' (dt .fst) qa' (dt .snd .fst)
                 qe' (dt .snd .snd .fst) hlt)

      LeastAt-read : ⟨ γ ⊨ LeastNameAt R P B C C₀ s a e d ⟩♯
                   → ∥ Σ[ t ∶ Name ] Least t ∥♯[ ℓ ]
      LeastAt-read (hn , hu) = map♯ step (N.NameAt-read hn)
        where
        step : Σ[ t ∶ Name ] N.Data t → Σ[ t ∶ Name ] Least t
        step (t , dt) = t , (dt , mt)
          where
          mt : IsMin t
          mt t' qd' lt = lower (hu (codeEl t') (numAt (arity t')) (envEl t')
            (Named.NameAt-fill (sh3 B) (sh3 C) (sh3 C₀) (suc (suc zero))
               (suc zero) zero (sh3 d)
               (envEl t' ∷ numAt (arity t') ∷ codeEl t' ∷ γ) qB qC q₀ t'
               (codeEl-fst t' , (numAt-fst (arity t')
                              , (envEl-fst t' , qd'))))
            (K.order-in (sh3 R) (sh3 P) (suc (suc zero)) (suc zero) zero
               (sh3 s) (sh3 a) (sh3 e)
               (envEl t' ∷ numAt (arity t') ∷ codeEl t' ∷ γ) t' t
               qR qP (codeEl-fst t') (dt .fst) (numAt-fst (arity t'))
               (dt .snd .fst) (envEl-fst t') (dt .snd .snd .fst) lt))
```

```agda
    module Step {n : ℕ} (R P B C C₀ x y : Fin n) (γ : Vec S n)
                (qR : (lookup R γ) .fst ≡ Rs .fst)
                (qP : (lookup P γ) .fst ≡ Ps .fst)
                (qB : lookup B γ ≡ Aʟ)
                (qC : (lookup C γ) .fst ≡ (AllCodes Aʟ) .fst)
                (q₀ : (lookup C₀ γ) .fst ≡ (AllCodes ∅ʟ) .fst) where
      LeastOf : Fin n → Name → Type (ℓ-suc ℓ)
      LeastOf i t = ((lookup i γ) .fst ≡ denote t)
                  × ((t' : Name) → (lookup i γ) .fst ≡ denote t'
                     → t' ≺ₙ t → ⊥₀)

      StepAt-fill : (t₁ t₂ : Name) → LeastOf x t₁ → LeastOf y t₂ → t₁ ≺ₙ t₂
                  → ⟨ γ ⊨ StepAt R P B C C₀ x y ⟩♯
      StepAt-fill t₁ t₂ l₁ l₂ lt = StepAt-in R P B C C₀ x y γ
        ( codeEl t₁ , (numAt (arity t₁) , (envEl t₁
        , ( codeEl t₂ , (numAt (arity t₂) , (envEl t₂
        , ( ln₁ , (ln₂ , cmp) )))))))
        where
        ln₁ = Min.LeastAt-fill (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀)
                s6a a6a e6a (sh6 x)
                (envEl t₂ ∷ numAt (arity t₂) ∷ codeEl t₂
                 ∷ envEl t₁ ∷ numAt (arity t₁) ∷ codeEl t₁ ∷ γ)
                qR qP qB qC q₀ t₁
                ( (codeEl-fst t₁ , (numAt-fst (arity t₁)
                                 , (envEl-fst t₁ , l₁ .fst)))
                , l₁ .snd )

        ln₂ = Min.LeastAt-fill (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀)
                s6b a6b e6b (sh6 y)
                (envEl t₂ ∷ numAt (arity t₂) ∷ codeEl t₂
                 ∷ envEl t₁ ∷ numAt (arity t₁) ∷ codeEl t₁ ∷ γ)
                qR qP qB qC q₀ t₂
                ( (codeEl-fst t₂ , (numAt-fst (arity t₂)
                                 , (envEl-fst t₂ , l₂ .fst)))
                , l₂ .snd )

        cmp = K.order-in (sh6 R) (sh6 P) s6a a6a e6a s6b a6b e6b
                (envEl t₂ ∷ numAt (arity t₂) ∷ codeEl t₂
                 ∷ envEl t₁ ∷ numAt (arity t₁) ∷ codeEl t₁ ∷ γ) t₁ t₂
                qR qP (codeEl-fst t₁) (codeEl-fst t₂)
                (numAt-fst (arity t₁)) (numAt-fst (arity t₂))
                (envEl-fst t₁) (envEl-fst t₂) lt

      StepAt-read : ⟨ γ ⊨ StepAt R P B C C₀ x y ⟩♯
                  → ∥ Σ[ t₁ ∶ Name ] Σ[ t₂ ∶ Name ]
                      (LeastOf x t₁ × (LeastOf y t₂ × (t₁ ≺ₙ t₂))) ∥♯[ ℓ ]
      StepAt-read h = bind♯ (StepAt-out R P B C C₀ x y γ h) atSix
        where
        Goal : Type (ℓ-suc ℓ)
        Goal = ∥ Σ[ t₁ ∶ Name ] Σ[ t₂ ∶ Name ]
                 (LeastOf x t₁ × (LeastOf y t₂ × (t₁ ≺ₙ t₂))) ∥♯[ ℓ ]

        atSix : StepOf R P B C C₀ x y γ → Goal
        atSix (s₁ , (k₁ , (p₁ , (s₂ , (k₂ , (p₂ , hb)))))) =
          bind♯
            (Min.LeastAt-read (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀)
               s6a a6a e6a (sh6 x)
               (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) qR qP qB qC q₀ h₁) atFirst
          where
          h₁ = hb .fst
          h₂ = hb .snd .fst
          hc = hb .snd .snd

          atSecond : (t₁ : Name)
                   → Min.Least (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀)
                       s6a a6a e6a (sh6 x)
               (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) qR qP qB qC q₀ t₁
                   → Σ[ t₂ ∶ Name ] Min.Least (sh6 R) (sh6 P) (sh6 B) (sh6 C)
                       (sh6 C₀) s6b a6b e6b (sh6 y)
               (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) qR qP qB qC q₀ t₂
                   → Goal
          atSecond t₁ (d₁ , m₁) (t₂ , (d₂ , m₂)) =
            map♯ (λ lt → t₁ , (t₂ , ( (d₁ .snd .snd .snd , m₁)
                                      , ( (d₂ .snd .snd .snd , m₂) , lt ))))
              (K.order-out (sh6 R) (sh6 P) s6a a6a e6a s6b a6b e6b
                 (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) t₁ t₂
                 qR qP (d₁ .fst) (d₂ .fst) (d₁ .snd .fst) (d₂ .snd .fst)
                 (d₁ .snd .snd .fst) (d₂ .snd .snd .fst) hc)

          atFirst : Σ[ t₁ ∶ Name ] Min.Least (sh6 R) (sh6 P) (sh6 B) (sh6 C)
                      (sh6 C₀) s6a a6a e6a (sh6 x)
               (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) qR qP qB qC q₀ t₁
                  → Goal
          atFirst (t₁ , l₁) = bind♯
            (Min.LeastAt-read (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀)
               s6b a6b e6b (sh6 y)
               (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) qR qP qB qC q₀ h₂) (atSecond t₁ l₁)
```

</div>
</details>

</div>
</details>

