```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# An ordinal L-cardinal above every L-cardinal
<!--zh-->
# 任意 L 基数之上的序数 L 基数
<!--ja-->
# 任意の L 基数より大きい順序数 L 基数
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter proves that above every infinite cardinal of the constructible universe that is an ordinal there is a larger one that is also an ordinal (`CardAboveL`{.Agda}), stated with the sheaf existential. The larger cardinal is built from the Hartogs ordinal of the given one, an ordinal that does not inject into it, by separating the smaller cardinals, and ambient cardinals are transferred to internal ones (`ambient→internal`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明：在可构造宇宙中，任何作为序数的无穷基数之上，都有一个更大的、同样是序数的基数 (`CardAboveL`{.Agda})，该结论以层化存在量化陈述。较大的基数由给定序数的 Hartogs 序数构造，即不能单射到给定序数中的序数，并通过分离较小的基数得到；累积层级中的基数则被转移为内部的基数 (`ambient→internal`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能宇宙において、順序数である任意の無限基数の上に、同じく順序数であるより大きい基数が存在すること (`CardAboveL`{.Agda}) を、層化存在量化で述べて証明する。より大きい基数は、与えられた順序数の Hartogs 順序数、すなわちそれへ単射に入らない順序数から、より小さい基数を分出して作られ、累積階層の基数は内部の基数へ移される (`ambient→internal`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.CardinalAbove {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; isSheaf; sepSheaf; isSheafΣnull; isSheaf→null; Ω♯; ⟨_⟩♯
        ; null⊥; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯ )
open import Base.InternalClassical using ( module Encoding; Ω♯⁺Resizing→Ω♯Resizing; Ω♯⁺Resizing→NullResizing )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; _∈_; sep; sett; trunc; 𝒮ᵥ; ∈-irrefl; foundationV; extensionality; ∈-smallNull )
open import V.Presentation {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r)
  using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj; _∈ₛ_; ∈∈ₛ; isSet⟪⟫; isSheaf⟪⟫ )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( sucV; self∈sucV; ω; separate; separate→; separate← )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; IsOrd; isTransV; isTransVₚ; nullIsTransV )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( mem-ord; suc-ord; boundingOrd )
open import L.Ordinal.Stages {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ordL )
open import L.Ordinal.Linear {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( Tri; ord-tri )
open import L.Cardinal {ℓ} Ω♯⁺r using ( IsCardinalL; _↪_ )
open import L.CantorBernstein {ℓ} Ω♯⁺r using ( readL )
open import L.Mostowski {ℓ} Ω♯⁺r using ( module Mostowski )
```

```agda
module SV = ZFStructure 𝒮ᵥ
module SL = ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Foundations.HLevels using ( isPropImplicitΠ )
open import Cubical.Functions.Embedding using ( isEmbedding; injEmbedding; isEmbedding→hasPropFibers )
```

```agda
IsCardinal : V♯ → Type (ℓ-suc ℓ)
IsCardinal κ = (δ : V♯) → δ ∈ᵗ κ → (⟪ κ ⟫ ↪ ⟪ δ ⟫ → ⊥₀)

comp-inj : {A B C : Type ℓ} → A ↪ B → B ↪ C → A ↪ C
comp-inj (f , injf) (g , injg) = (λ x → g (f x)) , λ x y e → injf x y (injg (f x) (f y) e)

ord-emb : (a b : V♯) → IsOrd b → a ∈ᵗ b → ⟪ a ⟫ ↪ ⟪ b ⟫
ord-emb a b ob a∈b = f , inj
  where
  f : ⟪ a ⟫ → ⟪ b ⟫
  f m = ∈-asFiber (ob .fst (member a m) a∈b) .fst
  inj : (m n : ⟪ a ⟫) → f m ≡ f n → m ≡ n
  inj m n e = ↪-inj {v = a}
    (sym (∈-asFiber (ob .fst (member a m) a∈b) .snd)
      ∙ cong (⟪ b ⟫↪) e
      ∙ ∈-asFiber (ob .fst (member a n) a∈b) .snd)

CardAboveLᵀ : Type (ℓ-suc ℓ)
CardAboveLᵀ =
    (κ : SL.S) → IsOrd (κ .fst) → IsCardinalL κ
  → (κ .fst ∈ᵗ ω → ⊥₀)
  → ∥ Σ[ θ ∶ SL.S ] (IsOrd (θ .fst) × IsCardinalL θ × (κ .fst ∈ᵗ θ .fst)) ∥♯[ ℓ ]
```

```agda
ambient→internal : (κ : SL.S) → IsCardinal (κ .fst) → IsCardinalL κ
ambient→internal κ c δ δ∈κ h =
  rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ w → lift (c (δ .fst) δ∈κ (readL κ δ w))) h .lower
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Sep (a : V♯) (β : V♯) (oβ : IsOrd β) where
```
</summary>
<div class="submodule-fold-content">

```agda
  ϕ : V♯ → hProp (ℓ-suc ℓ)
  ϕ x = ∥ ⟪ x ⟫ ↪ ⟪ a ⟫ ∥♯ₚ[ ℓ ]

  θ : V♯
  θ = separate (Ω♯⁺Resizing→NullResizing Ω♯⁺r) β ϕ (λ _ → null∥∥♯ _)

  θ-in : (x : V♯) → x ∈ᵗ β → ∥ ⟪ x ⟫ ↪ ⟪ a ⟫ ∥♯[ ℓ ] → x ∈ᵗ θ
  θ-in x x∈β h = separate← (Ω♯⁺Resizing→NullResizing Ω♯⁺r) β ϕ (λ _ → null∥∥♯ _) x∈β h

  θ⊆β : (x : V♯) → x ∈ᵗ θ → x ∈ᵗ β
  θ⊆β x x∈θ = separate→ (Ω♯⁺Resizing→NullResizing Ω♯⁺r) β ϕ (λ _ → null∥∥♯ _) x∈θ .fst

  θ-inj : (x : V♯) → x ∈ᵗ θ → ∥ ⟪ x ⟫ ↪ ⟪ a ⟫ ∥♯[ ℓ ]
  θ-inj x x∈θ = separate→ (Ω♯⁺Resizing→NullResizing Ω♯⁺r) β ϕ (λ _ → null∥∥♯ _) x∈θ .snd

  θ-ord : IsOrd θ
  θ-ord = trans , (λ x x∈θ → oβ .snd x (θ⊆β x x∈θ))
    where
    trans : isTransV θ
    trans {x} {y} y∈x x∈θ =
      θ-in y (oβ .fst y∈x (θ⊆β x x∈θ))
        (map♯ (comp-inj (ord-emb y x (mem-ord {A = β} oβ x (θ⊆β x x∈θ)) y∈x)) (θ-inj x x∈θ))

  a∈θ : a ∈ᵗ β → a ∈ᵗ θ
  a∈θ a∈β = θ-in a a∈β ∣ (λ m → m) , (λ m n e → e) ∣♯

  θ-card : θ ∈ᵗ β → IsCardinal θ
  θ-card θ∈β δ δ∈θ f = ∈-irrefl θ (θ-in θ θ∈β (map♯ (comp-inj f) (θ-inj δ δ∈θ)))

  θ∈β : (γ : V♯) → γ ∈ᵗ β → (⟪ γ ⟫ ↪ ⟪ a ⟫ → ⊥₀) → θ ∈ᵗ β
  θ∈β γ γ∈β noinj = rec♯ ((θ ∈ β) .fst) ((θ ∈ β) .snd) go (ord-tri θ θ-ord β oβ)
    where
    go : Tri θ β → θ ∈ᵗ β
    go (inl θ∈β')      = θ∈β'
    go (inr (inl e))   = ⊥₀-rec (rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ i → lift (noinj i))
                           (θ-inj γ (subst (γ ∈ᵗ_) (sym e) γ∈β)) .lower)
    go (inr (inr β∈θ)) = ⊥₀-rec (∈-irrefl β (θ⊆β β β∈θ))
```

</div>
</details>

```agda
NoInjOrd : Type (ℓ-suc ℓ)
NoInjOrd = (x : V♯) → IsOrd x → ∥ Σ[ γ ∶ V♯ ] (IsOrd γ × (⟪ γ ⟫ ↪ ⟪ x ⟫ → ⊥₀)) ∥♯[ ℓ ]

above : (a γ : V♯) → IsOrd a → IsOrd γ → (⟪ γ ⟫ ↪ ⟪ a ⟫ → ⊥₀) → a ∈ᵗ γ
above a γ oa oγ noinj = rec♯ ((a ∈ γ) .fst) ((a ∈ γ) .snd) go (ord-tri γ oγ a oa)
  where
  idInj : ⟪ γ ⟫ ↪ ⟪ γ ⟫
  idInj = (λ m → m) , (λ m n e → e)
  go : Tri γ a → a ∈ᵗ γ
  go (inl γ∈a)       = ⊥₀-rec (noinj (ord-emb γ a oa γ∈a))
  go (inr (inl e))   = ⊥₀-rec (noinj (subst (λ v → ⟪ γ ⟫ ↪ ⟪ v ⟫) e idInj))
  go (inr (inr a∈γ)) = a∈γ

cardAboveAt : (a : V♯) → IsOrd a
  → Σ[ γ ∶ V♯ ] (IsOrd γ × (⟪ γ ⟫ ↪ ⟪ a ⟫ → ⊥₀))
  → Σ[ θ ∶ V♯ ] (IsOrd θ × IsCardinal θ × (a ∈ᵗ θ))
cardAboveAt a oa (γ , oγ , noinj) = S.θ , S.θ-ord , S.θ-card θ∈sγ , S.a∈θ a∈sγ
  where
  module S = Sep a (sucV γ) (suc-ord oγ)
  γ∈sγ : γ ∈ᵗ sucV γ
  γ∈sγ = self∈sucV γ
  a∈sγ : a ∈ᵗ sucV γ
  a∈sγ = suc-ord oγ .fst (above a γ oa oγ noinj) γ∈sγ
  θ∈sγ : S.θ ∈ᵗ sucV γ
  θ∈sγ = S.θ∈β γ γ∈sγ noinj

ambientCardAbove : NoInjOrd → (a : V♯) → IsOrd a
  → ∥ Σ[ θ ∶ V♯ ] (IsOrd θ × IsCardinal θ × (a ∈ᵗ θ)) ∥♯[ ℓ ]
ambientCardAbove ni a oa = map♯ (cardAboveAt a oa) (ni a oa)

noInjOrd→CardAboveLᵀ : NoInjOrd → CardAboveLᵀ
noInjOrd→CardAboveLᵀ ni κ oκ cκ κ∉ω = map♯ build (ambientCardAbove ni (κ .fst) oκ)
  where
  build : Σ[ θ ∶ V♯ ] (IsOrd θ × IsCardinal θ × (κ .fst ∈ᵗ θ))
        → Σ[ θ ∶ SL.S ] (IsOrd (θ .fst) × IsCardinalL θ × (κ .fst ∈ᵗ θ .fst))
  build (θ , oθ , cθ , κ∈θ) = ordL θ oθ , oθ , ambient→internal (ordL θ oθ) cθ , κ∈θ
```

```agda
opaque
  small : (P : hProp (ℓ-suc ℓ)) → isNull ℓ P → hProp ℓ
  small P nP = Ω♯⁺Resizing→NullResizing Ω♯⁺r P nP .fst

  smallEquiv : (X : hProp (ℓ-suc ℓ)) (nX : isNull ℓ X) → ⟨ X ⟩ ≃ ⟨ small X nX ⟩
  smallEquiv X nX = Ω♯⁺Resizing→NullResizing Ω♯⁺r X nX .snd

  toSmall : (X : hProp (ℓ-suc ℓ)) (nX : isNull ℓ X) → ⟨ X ⟩ → ⟨ small X nX ⟩
  toSmall X nX = equivFun (smallEquiv X nX)

  fromSmall : (X : hProp (ℓ-suc ℓ)) (nX : isNull ℓ X) → ⟨ small X nX ⟩ → ⟨ X ⟩
  fromSmall X nX = invEq (smallEquiv X nX)

open Encoding (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Hartogs (a : V♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Rel : Type ℓ
  Rel = ⟪ a ⟫ → ⟪ a ⟫ → Ω

  Holds : Rel → ⟪ a ⟫ → ⟪ a ⟫ → Type ℓ
  Holds R x y = ⟨ decode (R x y) ⟩♯

  private
    Good : Rel → hProp (ℓ-suc ℓ)
    Good R = (({x y z : ⟪ a ⟫} → Holds R x y → Holds R y z → Holds R x z)
             × Sheafified.WellFounded♯ (Holds R) ℓ)
           , isProp× (isPropImplicitΠ λ x → isPropImplicitΠ λ y → isPropImplicitΠ λ z →
                        isPropΠ λ (_ : Holds R x y) → isPropΠ λ (_ : Holds R y z) → decode (R x z) .fst .snd)
                     (isPropΠ λ x → Sheafified.isPropAcc♯ (Holds R) ℓ {x})

    nullGood : (R : Rel) → isNull ℓ (Good R)
    nullGood R P d f =
        (λ {x} {y} {z} hxy hyz → decode (R x z) .snd P d λ p → f p .fst hxy hyz)
      , λ x → Sheafified.nullAcc♯ (Holds R) ℓ x P d λ p → f p .snd x

  WFR : Type ℓ
  WFR = Σ[ R ∶ Rel ] ⟨ small (Good R) (nullGood R) ⟩
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Col (w : WFR) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      good : ⟨ Good (w .fst) ⟩
      good = fromSmall (Good (w .fst)) (nullGood (w .fst)) (w .snd)

    _≺_ : ⟪ a ⟫ → ⟪ a ⟫ → Type ℓ
    x ≺ y = Holds (w .fst) x y

    ≺-trans : {x y z : ⟪ a ⟫} → x ≺ y → y ≺ z → x ≺ z
    ≺-trans = good .fst

    ≺-wf : Sheafified.WellFounded♯ _≺_ ℓ
    ≺-wf = good .snd

    open Mostowski ⟪ a ⟫ _≺_ ≺-wf ≺-trans public using ( col; col-eq; col-in; col-out; col-ord )

    ot : V♯
    ot = sett ⟪ a ⟫ col

    ot-in : (p : ⟪ a ⟫) → col p ∈ᵗ ot
    ot-in p = ∣ p , refl ∣♯

    ot-ord : IsOrd ot
    ot-ord = tr , mem
      where
      mem : (x : V♯) → x ∈ᵗ ot → isTransV x
      mem x x∈ = rec♯ (isTransVₚ x) (nullIsTransV x)
        (λ z → subst isTransV (z .snd) (col-ord (z .fst) .fst)) x∈
      tr : isTransV ot
      tr {x} {y} y∈x x∈ot = rec♯ ((y ∈ ot) .fst) ((y ∈ ot) .snd) outer x∈ot
        where
        outer : Σ[ p ∶ ⟪ a ⟫ ] (col p ≡ x) → y ∈ᵗ ot
        outer (p , e) = rec♯ ((y ∈ ot) .fst) ((y ∈ ot) .snd)
          (λ z → subst (_∈ᵗ ot) ((z .snd) .snd) (ot-in (z .fst)))
          (col-out p y (subst (y ∈ᵗ_) (sym e) y∈x))
```

</div>
</details>

```agda
  private
    bound : Σ[ β ∶ V♯ ] (IsOrd β × ((w : WFR) → Col.ot w ∈ᵗ β))
    bound = boundingOrd WFR Col.ot Col.ot-ord

  μ : V♯
  μ = bound .fst

  μ-ord : IsOrd μ
  μ-ord = bound .snd .fst

  ot∈μ : (w : WFR) → Col.ot w ∈ᵗ μ
  ot∈μ = bound .snd .snd
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module NoInj (f : ⟪ μ ⟫ ↪ ⟪ a ⟫) where
```
</summary>
<div class="submodule-fold-content">

```agda
    F : ⟪ μ ⟫ → ⟪ a ⟫
    F = f .fst

    F-emb : isEmbedding F
    F-emb = injEmbedding (isSet⟪⟫ a) (λ {x} {y} e → f .snd x y e)

    Fib : ⟪ a ⟫ → Type ℓ
    Fib x = Σ[ m ∶ ⟪ μ ⟫ ] (F m ≡ x)

    isPropFib : (x : ⟪ a ⟫) → isProp (Fib x)
    isPropFib = isEmbedding→hasPropFibers F-emb

    PreT : ⟪ a ⟫ → ⟪ a ⟫ → Type ℓ
    PreT x y = Σ[ p ∶ Fib x ] Σ[ q ∶ Fib y ] ⟨ ⟪ μ ⟫↪ (p .fst) ∈ₛ ⟪ μ ⟫↪ (q .fst) ⟩

    isPropPreT : (x y : ⟪ a ⟫) → isProp (PreT x y)
    isPropPreT x y = isPropΣ (isPropFib x) λ p → isPropΣ (isPropFib y) λ q →
                       (⟪ μ ⟫↪ (p .fst) ∈ₛ ⟪ μ ⟫↪ (q .fst)) .snd

    isSheafFib : (x : ⟪ a ⟫) → isSheaf ℓ (Fib x)
    isSheafFib x = isSheafΣnull (isSheaf⟪⟫ μ) (λ m → (F m ≡ x) , isSet⟪⟫ a _ _)
      λ m P d → sepSheaf (isSheaf⟪⟫ a) P d (F m) x

    PreT₀ : ⟪ a ⟫ → ⟪ a ⟫ → Ω♯ ℓ
    PreT₀ x y = (PreT x y , isPropPreT x y)
              , isSheaf→null (PreT x y , isPropPreT x y)
                  (isSheafΣnull (isSheafFib x) Above λ p →
                    isSheaf→null (Above p) (isSheafΣnull (isSheafFib y) (In p)
                      λ q → ∈-smallNull (⟪ μ ⟫↪ (p .fst)) (⟪ μ ⟫↪ (q .fst))))
      where
      In : Fib x → Fib y → hProp ℓ
      In p q = ⟪ μ ⟫↪ (p .fst) ∈ₛ ⟪ μ ⟫↪ (q .fst)
      Above : Fib x → hProp ℓ
      Above p = (Σ[ q ∶ Fib y ] ⟨ In p q ⟩) , isPropΣ (isPropFib y) λ q → In p q .snd

    opaque
      R : Rel
      R x y = code (PreT₀ x y)

      R→Pre : (x y : ⟪ a ⟫) → Holds R x y → PreT x y
      R→Pre x y e = subst ⟨_⟩♯ (decode-code (PreT₀ x y)) e

      Pre→R : (x y : ⟪ a ⟫) → PreT x y → Holds R x y
      Pre→R x y h = subst ⟨_⟩♯ (sym (decode-code (PreT₀ x y))) h

    R-trans : {x y z : ⟪ a ⟫} → Holds R x y → Holds R y z → Holds R x z
    R-trans {x} {y} {z} e1 e2 = Pre→R x z (p , r , goal)
      where
      d1 : PreT x y
      d1 = R→Pre x y e1
      d2 : PreT y z
      d2 = R→Pre y z e2
      p : Fib x
      p = d1 .fst
      q q' : Fib y
      q = (d1 .snd) .fst
      q' = d2 .fst
      r : Fib z
      r = (d2 .snd) .fst
      h1' : ⟨ ⟪ μ ⟫↪ (p .fst) ∈ₛ ⟪ μ ⟫↪ (q' .fst) ⟩
      h1' = subst (λ t → ⟨ ⟪ μ ⟫↪ (p .fst) ∈ₛ ⟪ μ ⟫↪ (t .fst) ⟩) (isPropFib y q q') ((d1 .snd) .snd)
      rTr : isTransV (⟪ μ ⟫↪ (r .fst))
      rTr = μ-ord .snd (⟪ μ ⟫↪ (r .fst)) (member μ (r .fst))
      goal : ⟨ ⟪ μ ⟫↪ (p .fst) ∈ₛ ⟪ μ ⟫↪ (r .fst) ⟩
      goal = ∈∈ₛ {a = ⟪ μ ⟫↪ (p .fst)} {b = ⟪ μ ⟫↪ (r .fst)} .fst
        (rTr (∈∈ₛ {a = ⟪ μ ⟫↪ (p .fst)} {b = ⟪ μ ⟫↪ (q' .fst)} .snd h1')
             (∈∈ₛ {a = ⟪ μ ⟫↪ (q' .fst)} {b = ⟪ μ ⟫↪ (r .fst)} .snd ((d2 .snd) .snd)))

    private module WR = Sheafified (Holds R) ℓ

    private

      below : (r : ⟪ a ⟫) (m : ⟪ μ ⟫) → Holds R r (F m) → (p : Fib r)
            → ⟪ μ ⟫↪ (p .fst) ∈ᵗ ⟪ μ ⟫↪ m
      below r m rr p = ∈∈ₛ {a = ⟪ μ ⟫↪ (p .fst)} {b = ⟪ μ ⟫↪ m} .snd
        (subst2 (λ s t → ⟨ ⟪ μ ⟫↪ (s .fst) ∈ₛ ⟪ μ ⟫↪ (t .fst) ⟩)
          (isPropFib r ((R→Pre r (F m) rr) .fst) p)
          (isPropFib (F m) ((R→Pre r (F m) rr) .snd .fst) (m , refl))
          ((R→Pre r (F m) rr) .snd .snd))

      wfAux : (m : ⟪ μ ⟫) → WR.Acc♯ (F m)
      wfAux m = Sheafified.induction _∈ᵗ_ ℓ foundationV Z nZ step (⟪ μ ⟫↪ m) m refl
        where
        Z : V♯ → hProp (ℓ-suc ℓ)
        Z v = ((m : ⟪ μ ⟫) → ⟪ μ ⟫↪ m ≡ v → WR.Acc♯ (F m))
            , isPropΠ λ _ → isPropΠ λ _ → WR.isPropAcc♯
        nZ : (v : V♯) → _
        nZ v P d g m e = WR.nullAcc♯ (F m) P d λ p → g p m e
        step : (v : V♯) → ((u : V♯) → u ∈ᵗ v → ⟨ Z u ⟩) → ⟨ Z v ⟩
        step v ih m e = WR.acc λ r rr →
          subst WR.Acc♯ (p r rr .snd)
            (ih (⟪ μ ⟫↪ (p r rr .fst)) (subst (λ t → ⟪ μ ⟫↪ (p r rr .fst) ∈ᵗ t) e (below r m rr (p r rr))) (p r rr .fst) refl)
          where
          p : (r : ⟪ a ⟫) → Holds R r (F m) → Fib r
          p r rr = (R→Pre r (F m) rr) .fst

    R-wf : WR.WellFounded♯
    R-wf x = WR.acc λ r rr → subst WR.Acc♯ ((R→Pre r x rr) .fst .snd) (wfAux ((R→Pre r x rr) .fst .fst))

    w : WFR
    w = R , toSmall (Good R) (nullGood R) (R-trans , R-wf)

    open Col w using ( col; col-in; col-out; ot; ot-in )

    key' : (m : ⟪ μ ⟫) → col (F m) ≡ ⟪ μ ⟫↪ m
    key' m = Sheafified.induction _∈ᵗ_ ℓ foundationV Z nZ step (⟪ μ ⟫↪ m) m refl
      where
      Z : V♯ → hProp (ℓ-suc ℓ)
      Z v = ((m : ⟪ μ ⟫) → ⟪ μ ⟫↪ m ≡ v → col (F m) ≡ ⟪ μ ⟫↪ m)
          , isPropΠ λ _ → isPropΠ λ _ → trunc _ _
      nZ : (v : V♯) → _
      nZ v P d g m e = sep P d _ _ λ p → g p m e
      step : (v : V♯) → ((u : V♯) → u ∈ᵗ v → ⟨ Z u ⟩) → ⟨ Z v ⟩
      step v ih m e = extensionality (col (F m)) (⟪ μ ⟫↪ m) fwd bwd
        where
        fwd : (b : V♯) → b ∈ᵗ col (F m) → b ∈ᵗ ⟪ μ ⟫↪ m
        fwd b b∈ = rec♯ ((b ∈ ⟪ μ ⟫↪ m) .fst) ((b ∈ ⟪ μ ⟫↪ m) .snd) go (col-out (F m) b b∈)
          where
          go : Σ[ r ∶ ⟪ a ⟫ ] ((Holds R r (F m)) × (col r ≡ b)) → b ∈ᵗ ⟪ μ ⟫↪ m
          go (r , rr , cr) = subst (_∈ᵗ ⟪ μ ⟫↪ m) (cpr ∙ cr) hh
            where
            p : Fib r
            p = (R→Pre r (F m) rr) .fst
            hh : ⟪ μ ⟫↪ (p .fst) ∈ᵗ ⟪ μ ⟫↪ m
            hh = below r m rr p
            ih' : col (F (p .fst)) ≡ ⟪ μ ⟫↪ (p .fst)
            ih' = ih (⟪ μ ⟫↪ (p .fst)) (subst (λ t → ⟪ μ ⟫↪ (p .fst) ∈ᵗ t) e hh) (p .fst) refl
            cpr : ⟪ μ ⟫↪ (p .fst) ≡ col r
            cpr = sym ih' ∙ cong col (p .snd)
        bwd : (b : V♯) → b ∈ᵗ ⟪ μ ⟫↪ m → b ∈ᵗ col (F m)
        bwd b b∈ = subst (_∈ᵗ col (F m)) (ihk ∙ ek) inCol
          where
          b∈μ : b ∈ᵗ μ
          b∈μ = μ-ord .fst b∈ (member μ m)
          k : ⟪ μ ⟫
          k = ∈-asFiber b∈μ .fst
          ek : ⟪ μ ⟫↪ k ≡ b
          ek = ∈-asFiber b∈μ .snd
          k∈m : ⟪ μ ⟫↪ k ∈ᵗ ⟪ μ ⟫↪ m
          k∈m = subst (_∈ᵗ ⟪ μ ⟫↪ m) (sym ek) b∈
          pre : PreT (F k) (F m)
          pre = (k , refl) , ((m , refl) , ∈∈ₛ {a = ⟪ μ ⟫↪ k} {b = ⟪ μ ⟫↪ m} .fst k∈m)
          inCol : col (F k) ∈ᵗ col (F m)
          inCol = col-in (F m) (F k) (Pre→R (F k) (F m) pre)
          ihk : col (F k) ≡ ⟪ μ ⟫↪ k
          ihk = ih (⟪ μ ⟫↪ k) (subst (λ t → ⟪ μ ⟫↪ k ∈ᵗ t) e k∈m) k refl

    μ⊆ot : (b : V♯) → b ∈ᵗ μ → b ∈ᵗ ot
    μ⊆ot b b∈μ = subst (_∈ᵗ ot) (key' (∈-asFiber b∈μ .fst) ∙ ∈-asFiber b∈μ .snd)
      (ot-in (F (∈-asFiber b∈μ .fst)))

    absurd : ⊥₀
    absurd = ∈-irrefl ot (μ⊆ot ot (ot∈μ w))
```

</div>
</details>

```agda
  noInj : (⟪ μ ⟫ ↪ ⟪ a ⟫) → ⊥₀
  noInj f = NoInj.absurd f
```

</div>
</details>

```agda
noInjOrd : NoInjOrd
noInjOrd x ox = ∣ Hartogs.μ x , Hartogs.μ-ord x , Hartogs.noInj x ∣♯

CardAboveL : CardAboveLᵀ
CardAboveL = noInjOrd→CardAboveLᵀ noInjOrd
```
