```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The Mostowski collapse
<!--zh-->
# Mostowski 塌缩
<!--ja-->
# Mostowski 崩壊
<!--/-->

```agda
open import Base.Prelude hiding ( iso )
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter constructs the Mostowski collapse inside the cumulative hierarchy. For a set of `V♯`{.Agda}, the map `π`{.Agda}, defined by recursion on membership, sends each set to the set of the collapses of its members that lie in the given set; its range `πX`{.Agda} is a transitive set, and when the given set is extensional `π`{.Agda} is injective and reflects membership, which gives an [isomorphism of structures]{.term-intro #structure-isomorphism} between them. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在累积层级内部构造 Mostowski 塌缩。对 `V♯`{.Agda} 中的一个集合，沿成员关系递归地定义映射 `π`{.Agda}，它把每个集合送到其属于给定集合的那些成员的塌缩所构成的集合；它的值域 `πX`{.Agda} 是传递集，而当给定集合满足外延性时，`π`{.Agda} 是单射并且反映成员关系，从而给出两个结构之间的[结构同构]{.term-intro #structure-isomorphism}。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は累積階層の内部で Mostowski 崩壊を構成する。`V♯`{.Agda} の集合に対して、帰属関係に沿った再帰で写像 `π`{.Agda} を定義し、各集合を、与えられた集合に属するその成員たちの崩壊からなる集合に送る。その値域 `πX`{.Agda} は推移的集合であり、与えられた集合が外延的であれば `π`{.Agda} は単射で帰属関係を反映するので、二つの構造の間の[構造の同型]{.term-intro #structure-isomorphism}が得られる。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module V.Collapse {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; hProp♯≡ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; sep; trunc; _∈_; 𝒮ᵥ; isSheafV♯; extensionalV; ∈-rec; ∈-rec-eq; ∈-induction
        ; Path♯; nullPath )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; _∈ₛ_; ∈∈ₛ )
open import V.Constructions {ℓ} Ωr using ( _⊆ᵗ_ )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_; Transitive )
```

```agda
private
  S : Type (ℓ-suc ℓ)
  S = V♯

isTrans : S → Type (ℓ-suc ℓ)
isTrans u = Transitive (λ x → (x ∈ u) .fst)

isExt : S → Type (ℓ-suc ℓ)
isExt X = (x y : S) → x ∈ᵗ X → y ∈ᵗ X
        → ((z : S) → z ∈ᵗ X → z ∈ᵗ x → z ∈ᵗ y)
        → ((z : S) → z ∈ᵗ X → z ∈ᵗ y → z ∈ᵗ x)
        → x ≡ y
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Collapse (X : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Fiber : S → Type ℓ
  Fiber x = Σ[ m ∶ ⟪ x ⟫ ] ⟨ ⟪ x ⟫↪ m ∈ₛ X ⟩

  step : (x : S) → (∀ y → y ∈ᵗ x → S) → S
  step x rec = sett (Fiber x) (λ p → rec (⟪ x ⟫↪ (p .fst)) (member x (p .fst)))
```

```agda
  opaque
    π : S → S
    π = ∈-rec (λ _ → trunc) (λ _ → isSheafV♯) step

  opaque
    unfolding π
    π-compute : (x : S) → π x ≡ step x (λ y _ → π y)
    π-compute = ∈-rec-eq (λ _ → trunc) (λ _ → isSheafV♯) step
```

```agda
  π-member : (x z : S) → z ∈ᵗ π x → ∥ Σ[ y ∶ S ] ((y ∈ᵗ X) × (π y ≡ z)) ∥♯[ ℓ ]
  π-member x z z∈ = map♯ mk (subst (z ∈ᵗ_) (π-compute x) z∈)
    where
    mk : Σ[ p ∶ Fiber x ] (π (⟪ x ⟫↪ (p .fst)) ≡ z) → Σ[ y ∶ S ] ((y ∈ᵗ X) × (π y ≡ z))
    mk u = ⟪ x ⟫↪ (u .fst .fst) , ∈∈ₛ {a = ⟪ x ⟫↪ (u .fst .fst)} {b = X} .snd (u .fst .snd) , u .snd

  πX : S
  πX = sett ⟪ X ⟫ (λ m → π (⟪ X ⟫↪ m))

  πX-member : (z : S) → z ∈ᵗ πX → ∥ Σ[ y ∶ S ] ((y ∈ᵗ X) × (π y ≡ z)) ∥♯[ ℓ ]
  πX-member z = map♯ λ u → ⟪ X ⟫↪ (u .fst) , member X (u .fst) , u .snd

  πX-intro : (y : S) → y ∈ᵗ X → π y ∈ᵗ πX
  πX-intro y y∈X = ∣ ∈-asFiber y∈X .fst , cong π (∈-asFiber y∈X .snd) ∣♯
```

```agda
  πX-trans : isTrans πX
  πX-trans {x} {y} y∈x x∈πX =
    rec♯ ((y ∈ πX) .fst) ((y ∈ πX) .snd) go (πX-member x x∈πX)
    where
    go : Σ[ z ∶ S ] ((z ∈ᵗ X) × (π z ≡ x)) → y ∈ᵗ πX
    go u = rec♯ ((y ∈ πX) .fst) ((y ∈ πX) .snd) go₂
             (π-member (u .fst) y (subst (y ∈ᵗ_) (sym (u .snd .snd)) y∈x))
      where
      go₂ : Σ[ w ∶ S ] ((w ∈ᵗ X) × (π w ≡ y)) → y ∈ᵗ πX
      go₂ w = subst (_∈ᵗ πX) (w .snd .snd) (πX-intro (w .fst) (w .snd .fst))

  π∈-fwd : (x y : S) → y ∈ᵗ x → y ∈ᵗ X → π y ∈ᵗ π x
  π∈-fwd x y yx yu = subst (π y ∈ᵗ_) (sym (π-compute x)) wit
    where
    m : ⟪ x ⟫
    m = ∈-asFiber yx .fst
    p : ⟪ x ⟫↪ m ≡ y
    p = ∈-asFiber yx .snd
    wit : π y ∈ᵗ sett (Fiber x) (λ q → π (⟪ x ⟫↪ (q .fst)))
    wit = ∣ (m , ∈∈ₛ {a = ⟪ x ⟫↪ m} {b = X} .fst (subst (_∈ᵗ X) (sym p) yu)) , cong π p ∣♯
```

```agda
  private
    π∈-recover : (x z : S) → π z ∈ᵗ π x
               → ((b : S) → b ∈ᵗ x → b ∈ᵗ X → π b ≡ π z → b ≡ z)
               → z ∈ᵗ x
    π∈-recover x z h same = rec♯ ((z ∈ x) .fst) ((z ∈ x) .snd) back
      (subst (π z ∈ᵗ_) (π-compute x) h)
      where
      back : Σ[ p ∶ Fiber x ] (π (⟪ x ⟫↪ (p .fst)) ≡ π z) → z ∈ᵗ x
      back u = subst (_∈ᵗ x)
        (same (⟪ x ⟫↪ (u .fst .fst)) (member x (u .fst .fst)) (∈∈ₛ {a = ⟪ x ⟫↪ (u .fst .fst)} {b = X} .snd (u .fst .snd)) (u .snd))
        (member x (u .fst .fst))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module InjExt (Xext : isExt X) where
```
</summary>
<div class="submodule-fold-content">

```agda
    P : S → hProp (ℓ-suc ℓ)
    P x = ((y : S) → x ∈ᵗ X → y ∈ᵗ X → π x ≡ π y → x ≡ y)
        , isPropΠ λ y → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → trunc x y

    nullP : (x : S) → isNull ℓ (P x)
    nullP x Q d f y xu yu e = sep Q d x y λ q → f q y xu yu e

    in⊆ : (x y z : S) → x ∈ᵗ X → y ∈ᵗ X → z ∈ᵗ x → z ∈ᵗ X
        → π x ≡ π y → ((a : S) → a ∈ᵗ x → ⟨ P a ⟩) → z ∈ᵗ y
    in⊆ x y z xu yu zx zu e IH = π∈-recover y z
      (subst (π z ∈ᵗ_) e (π∈-fwd x z zx zu))
      (λ b by bu q → sym (IH z zx b zu bu (sym q)))

    out⊆ : (x y z : S) → x ∈ᵗ X → y ∈ᵗ X → z ∈ᵗ y → z ∈ᵗ X
         → π y ≡ π x → ((a : S) → a ∈ᵗ x → ⟨ P a ⟩) → z ∈ᵗ x
    out⊆ x y z xu yu zy zu e IH = π∈-recover x z
      (subst (π z ∈ᵗ_) e (π∈-fwd y z zy zu))
      (λ b bx bu q → IH b bx z bu zu q)

    step-inj : (x : S) → ((a : S) → a ∈ᵗ x → ⟨ P a ⟩) → ⟨ P x ⟩
    step-inj x IH y xu yu e = Xext x y xu yu
      (λ z zu zx → in⊆ x y z xu yu zx zu e IH)
      (λ z zu zy → out⊆ x y z xu yu zy zu (sym e) IH)

    π-inj : (x y : S) → x ∈ᵗ X → y ∈ᵗ X → π x ≡ π y → x ≡ y
    π-inj = ∈-induction P nullP step-inj

    π∈-bwd : (x y : S) → x ∈ᵗ X → y ∈ᵗ X → π y ∈ᵗ π x → y ∈ᵗ x
    π∈-bwd x y xu yu h = π∈-recover x y h (λ b bx bu q → π-inj b y bu yu q)

    iso : (x y : S) → x ∈ᵗ X → y ∈ᵗ X
        → (y ∈ᵗ x → π y ∈ᵗ π x) × (π y ∈ᵗ π x → y ∈ᵗ x)
    iso x y xu yu = (λ yx → π∈-fwd x y yx yu) , π∈-bwd x y xu yu
```

</div>
</details>

```agda
  unique : (f : S → S)
         → ((x : S) → f x ≡ sett (Fiber x) (λ p → f (⟪ x ⟫↪ (p .fst))))
         → (x : S) → π x ≡ f x
  unique f h = ∈-induction (λ x → Path♯ (π x) (f x)) (λ x → nullPath (π x) (f x)) stepU
    where
    stepU : (x : S) → ((y : S) → y ∈ᵗ x → π y ≡ f y) → π x ≡ f x
    stepU x IH = π-compute x
      ∙ cong (sett (Fiber x)) (funExt λ p → IH (⟪ x ⟫↪ (p .fst)) (member x (p .fst)))
      ∙ sym (h x)
```

```agda
  fixes : (Y : S) → Y ⊆ᵗ X → isTrans Y → (y : S) → y ∈ᵗ Y → π y ≡ y
  fixes Y YX Ytr = ∈-induction F nullF stepF
    where
    F : S → hProp (ℓ-suc ℓ)
    F y = (y ∈ᵗ Y → π y ≡ y) , isPropΠ λ _ → trunc _ _
    nullF : (y : S) → isNull ℓ (F y)
    nullF y Q d f yY = sep Q d (π y) y λ q → f q yY
    stepF : (y : S) → ((m : S) → m ∈ᵗ y → m ∈ᵗ Y → π m ≡ m) → y ∈ᵗ Y → π y ≡ y
    stepF y IH yY = extensionalV λ x → hProp♯≡ (to x) (from x)
      where
      to : (x : S) → x ∈ᵗ π y → x ∈ᵗ y
      to x xπ = rec♯ ((x ∈ y) .fst) ((x ∈ y) .snd) go (subst (x ∈ᵗ_) (π-compute y) xπ)
        where
        go : Σ[ p ∶ Fiber y ] (π (⟪ y ⟫↪ (p .fst)) ≡ x) → x ∈ᵗ y
        go u = subst (_∈ᵗ y) (sym ih' ∙ u .snd) (member y (u .fst .fst))
          where
          ih' : π (⟪ y ⟫↪ (u .fst .fst)) ≡ ⟪ y ⟫↪ (u .fst .fst)
          ih' = IH (⟪ y ⟫↪ (u .fst .fst)) (member y (u .fst .fst))
                   (Ytr {x = y} {y = ⟪ y ⟫↪ (u .fst .fst)} (member y (u .fst .fst)) yY)
      from : (x : S) → x ∈ᵗ y → x ∈ᵗ π y
      from x xy = subst (_∈ᵗ π y) (IH x xy x∈Y) (π∈-fwd y x xy (YX x x∈Y))
        where
        x∈Y : x ∈ᵗ Y
        x∈Y = Ytr {x = y} {y = x} xy yY
```

</div>
</details>

