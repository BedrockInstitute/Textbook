```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# A sequence for the constructible hierarchy
<!--zh-->
# 可构造层级的序列
<!--ja-->
# 構成可能階層を表す列
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter describes the stages of the constructible hierarchy by a first-order condition on approximations: a set is the stage at a given set, relative to a function that approximates the hierarchy below it, when its members are exactly the members of the definable power sets of the values that the function records at members of that set (`StepAt`{.Agda}). It packages the resulting graph formula, exported as `LsetGraphAt`{.Agda}, which a later recursion uses to recognize initial segments of the hierarchy. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章用一条关于逼近的一阶条件来描述可构造层级的各层：相对于在某个集合之下逼近该层级的函数，一个集合是该集合处的层，当且仅当它的成员恰是该函数在该集合的成员处所记录之值的可定义幂集的成员 (`StepAt`{.Agda})。本章把由此得到的图公式打包，并以 `LsetGraphAt`{.Agda} 之名导出，后文的递归用它来识别层级的初始段。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能階層の各段階を、近似についての一階の条件で記述する。ある集合より下で階層を近似する関数に対して、ある集合がその集合での段階であるのは、その要素が、関数がその集合の要素で記録する値の定義可能な冪集合の要素にちょうど一致するときである (`StepAt`{.Agda})。結果として得られるグラフの論理式をまとめ、`LsetGraphAt`{.Agda} として公開する。後の再帰はこれを用いて階層の始切片を認識する。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.HierarchySequence {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; 𝒟ₒ )
open import L.Coding.Model {ℓ} Ωr using ( appAt; appAt-adequate; domAt; domAt-in; domAt-out; prAtL; prAtL-adequate )
open import L.Coding.Expressions {ℓ} Ωr using ( extAt; extAt-out; extAt-in; extAt-in-both )
open import L.Coding.DefinablePowerSet {ℓ} Ωr using ( DefAt; DefAt-in; DefAt-out )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  sh4 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc n))))
  sh4 i = suc (suc (suc (suc i)))

StepBody : ∀ {n} → Fin n → Fin n → Formula S (suc (suc (suc (suc n))))
StepBody b f = (var (suc (suc zero)) ∈̇ var (sh4 b))
             ∧̇ ( appAt (sh4 f) (suc (suc zero)) (suc zero)
               ∧̇ ( DefAt zero (suc zero)
                 ∧̇ (var (suc (suc (suc zero))) ∈̇ var zero) ) )

StepAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
StepAt v b f = extAt v (∃̇ (∃̇ (∃̇ (StepBody b f))))

Records : ∀ {n} → Fin n → Fin n → Vec S n → S → S → Type (ℓ-suc ℓ)
Records b f γ c w = c .fst ∈ᵗ (lookup b γ) .fst
                  × pr (c .fst) (w .fst) ∈ᵗ (lookup f γ) .fst

StepOf : ∀ {n} → Fin n → Fin n → Vec S n → S → Type (ℓ-suc ℓ)
StepOf b f γ z = Σ[ c ∶ S ] Σ[ w ∶ S ]
                   (Records b f γ c w × z .fst ∈ᵗ 𝒟ₒ (w .fst))

PowOK : ∀ {n} → Fin n → Fin n → Vec S n → Type (ℓ-suc ℓ)
PowOK b f γ = (c w : S) → Records b f γ c w → ⟨ isL (𝒟ₒ (w .fst)) ⟩
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (v b f : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Φ : Formula S (suc n)
    Φ = ∃̇ (∃̇ (∃̇ (StepBody b f)))

    readBody : PowOK b f γ → (z c w d : S)
             → ⟨ (d ∷ w ∷ c ∷ z ∷ γ) ⊨ StepBody b f ⟩♯ → StepOf b f γ z
    readBody ok z c w d (hb , (ha , (hd , hz))) =
      c , w , rec , subst (λ X → z .fst ∈ᵗ X) qd hz
      where
```

```agda
      rec : Records b f γ c w
      rec = hb , subst ⟨_⟩♯ (appAt-adequate
        (sh4 f) (suc (suc zero)) (suc zero) (d ∷ w ∷ c ∷ z ∷ γ)) ha

      qd : d .fst ≡ 𝒟ₒ (w .fst)
      qd = DefAt-out w zero (suc zero) (d ∷ w ∷ c ∷ z ∷ γ)
        (λ x x∈ → isL-trans {x = 𝒟ₒ (w .fst)} {y = x} x∈ (ok c w rec)) refl hd

    unfold : PowOK b f γ → (z : S)
           → ⟨ (z ∷ γ) ⊨ Φ ⟩♯ → ∥ StepOf b f γ z ∥♯[ ℓ ]
    unfold ok z h = bind♯ h viaArg
      where
      viaPow : (c w : S)
             → Σ[ d ∶ S ] ⟨ (d ∷ w ∷ c ∷ z ∷ γ) ⊨ StepBody b f ⟩♯
             → ∥ StepOf b f γ z ∥♯[ ℓ ]
      viaPow c w (d , hd) = ∣ readBody ok z c w d hd ∣♯

      viaVal : (c : S)
             → Σ[ w ∶ S ] ⟨ (w ∷ c ∷ z ∷ γ) ⊨ ∃̇ (StepBody b f) ⟩♯
             → ∥ StepOf b f γ z ∥♯[ ℓ ]
      viaVal c (w , hw) = bind♯ hw (viaPow c w)

      viaArg : Σ[ c ∶ S ] ⟨ (c ∷ z ∷ γ) ⊨ ∃̇ (∃̇ (StepBody b f)) ⟩♯
             → ∥ StepOf b f γ z ∥♯[ ℓ ]
      viaArg (c , hc) = bind♯ hc (viaVal c)

    fill : PowOK b f γ → (z : S) → StepOf b f γ z → ⟨ (z ∷ γ) ⊨ Φ ⟩♯
    fill ok z (c , (w , (rec , hz))) =
      ∣ c , ∣ w , ∣ D , (rec .fst , (ha , (hdef , hz))) ∣♯ ∣♯ ∣♯
      where
```

```agda
      D : S
      D = 𝒟ₒ (w .fst) , ok c w rec

      ha : ⟨ (D ∷ w ∷ c ∷ z ∷ γ) ⊨ appAt (sh4 f) (suc (suc zero)) (suc zero) ⟩♯
      ha = subst ⟨_⟩♯ (sym (appAt-adequate
        (sh4 f) (suc (suc zero)) (suc zero) (D ∷ w ∷ c ∷ z ∷ γ))) (rec .snd)

      hdef : ⟨ (D ∷ w ∷ c ∷ z ∷ γ) ⊨ DefAt zero (suc zero) ⟩♯
      hdef = DefAt-in w zero (suc zero) (D ∷ w ∷ c ∷ z ∷ γ) refl refl

  StepAt-out : ⟨ γ ⊨ StepAt v b f ⟩♯ → PowOK b f γ
             → (z : S) → z .fst ∈ᵗ (lookup v γ) .fst → ∥ StepOf b f γ z ∥♯[ ℓ ]
  StepAt-out h ok z z∈ = unfold ok z (extAt-out v Φ γ h z z∈)

  StepAt-back : ⟨ γ ⊨ StepAt v b f ⟩♯ → PowOK b f γ
              → (z : S) → StepOf b f γ z → z .fst ∈ᵗ (lookup v γ) .fst
  StepAt-back h ok z s = extAt-in v Φ γ h z (fill ok z s)

  StepAt-in : PowOK b f γ
            → ((z : S) → z .fst ∈ᵗ (lookup v γ) .fst → ∥ StepOf b f γ z ∥♯[ ℓ ])
            → ((z : S) → StepOf b f γ z → z .fst ∈ᵗ (lookup v γ) .fst)
            → ⟨ γ ⊨ StepAt v b f ⟩♯
  StepAt-in ok into back = extAt-in-both v Φ γ
    (λ z z∈ → recΩ ((z ∷ γ) ⊨ Φ) (fill ok z) (into z z∈))
    (λ z h → recΩ (z .fst ∈ (lookup v γ) .fst) (back z) (unfold ok z h))
```
</div>
</details>

```agda
private
  sh2 : ∀ {n} → Fin n → Fin (suc (suc n))
  sh2 i = suc (suc i)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module RecShape (Step : ∀ {n} → Fin n → Fin n → Fin n → Formula S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Domain₀ : S → V♯ → Type (ℓ-suc ℓ)
  Domain₀ h B = (c z : S) → pr (c .fst) (z .fst) ∈ᵗ h .fst → c .fst ∈ᵗ B

  ApproxAt : ∀ {n} → Fin n → Fin n → Formula S n
  ApproxAt f a = domAt f a
               ∧̇ ∀̇ (∀̇ ( appAt (sh2 f) (suc zero) zero
                       ⇒̇ Step zero (suc zero) (sh2 f) ))

  GraphAt : ∀ {n} → Fin n → Fin n → Formula S n
  GraphAt w b = ∃̇ (ApproxAt zero (suc b) ∧̇ Step (suc w) (suc b) zero)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (f a : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
    ApproxAt-dom : ⟨ γ ⊨ ApproxAt f a ⟩♯ → Domain₀ (lookup f γ) ((lookup a γ) .fst)
    ApproxAt-dom h = domAt-out f a γ (h .fst)

    ApproxAt-value : ⟨ γ ⊨ ApproxAt f a ⟩♯ → (c : S)
                   → c .fst ∈ᵗ (lookup a γ) .fst
                   → ∥ (Σ[ z ∶ S ] pr (c .fst) (z .fst) ∈ᵗ (lookup f γ) .fst) ∥♯[ ℓ ]
    ApproxAt-value h = domAt-in f a γ (h .fst)

    ApproxAt-step : ⟨ γ ⊨ ApproxAt f a ⟩♯ → (c z : S)
                  → pr (c .fst) (z .fst) ∈ᵗ (lookup f γ) .fst
                  → ⟨ (z ∷ c ∷ γ) ⊨ Step zero (suc zero) (sh2 f) ⟩♯
    ApproxAt-step h c z p = h .snd c z
      (subst ⟨_⟩♯ (sym (appAt-adequate (sh2 f) (suc zero) zero (z ∷ c ∷ γ))) p)

    ApproxAt-in : ⟨ γ ⊨ domAt f a ⟩♯
                → ((c z : S) → pr (c .fst) (z .fst) ∈ᵗ (lookup f γ) .fst
                   → ⟨ (z ∷ c ∷ γ) ⊨ Step zero (suc zero) (sh2 f) ⟩♯)
                → ⟨ γ ⊨ ApproxAt f a ⟩♯
    ApproxAt-in hd hs = hd , λ c z p → hs c z
      (subst ⟨_⟩♯ (appAt-adequate (sh2 f) (suc zero) zero (z ∷ c ∷ γ)) p)
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (w b : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
    GraphOf : Type (ℓ-suc ℓ)
    GraphOf = Σ[ f ∶ S ] ( ⟨ (f ∷ γ) ⊨ ApproxAt zero (suc b) ⟩♯
                         × ⟨ (f ∷ γ) ⊨ Step (suc w) (suc b) zero ⟩♯ )

    Graph-in : (f : S) → ⟨ (f ∷ γ) ⊨ ApproxAt zero (suc b) ⟩♯
             → ⟨ (f ∷ γ) ⊨ Step (suc w) (suc b) zero ⟩♯ → ⟨ γ ⊨ GraphAt w b ⟩♯
    Graph-in f ha hs = ∣ f , (ha , hs) ∣♯

    Graph-out : ⟨ γ ⊨ GraphAt w b ⟩♯ → ∥ GraphOf ∥♯[ ℓ ]
    Graph-out h = h
```
</div>
</details>
```agda
  PairGraphAt : ∀ {n} → Fin n → Fin n → Formula S n
  PairGraphAt e c = ∃̇ (prAtL (suc e) (suc c) zero ∧̇ GraphAt zero (suc c))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (e c : Fin n) (γ : Vec S n)
           (φ : Formula S n) (qφ : φ ≡ PairGraphAt e c) where
```
</summary>
<div class="submodule-fold-content">

```agda
    PairOf : Type (ℓ-suc ℓ)
    PairOf = Σ[ z ∶ S ] ( ((lookup e γ) .fst ≡ pr ((lookup c γ) .fst) (z .fst))
                        × ⟨ (z ∷ γ) ⊨ GraphAt zero (suc c) ⟩♯ )

    PairGraph-in : (z : S) → (lookup e γ) .fst ≡ pr ((lookup c γ) .fst) (z .fst)
                 → ⟨ (z ∷ γ) ⊨ GraphAt zero (suc c) ⟩♯ → ⟨ γ ⊨ φ ⟩♯
    PairGraph-in z q hg = subst (λ ψ → ⟨ γ ⊨ ψ ⟩♯) (sym qφ)
      ∣ z , (subst ⟨_⟩♯
        (sym (prAtL-adequate (suc e) (suc c) zero (z ∷ γ))) q , hg) ∣♯

    PairGraph-out : ⟨ γ ⊨ φ ⟩♯ → ∥ PairOf ∥♯[ ℓ ]
    PairGraph-out h = map♯
      (λ { (z , (hq , hg)) →
        z , (subst ⟨_⟩♯ (prAtL-adequate (suc e) (suc c) zero (z ∷ γ)) hq , hg) })
      (subst (λ ψ → ⟨ γ ⊨ ψ ⟩♯) qφ h)
```
</div>
</details>

</div>
</details>
```agda
open RecShape StepAt public renaming ( GraphAt to LsetGraphAt
                                     ; Graph-in to LsetGraph-in
                                     ; Graph-out to LsetGraph-out )
```

