```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Adequate stages for the GCH argument
<!--zh-->
# GCH 论证所需的充分层
<!--ja-->
# GCH の議論に必要な十分な段階
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter defines [adequate stages]{.term-intro #adequate-stage} (`Adequate`{.Agda}): an ordinal index is adequate when it is closed under successor, contains the ordinal of natural numbers and, for each of its members, has in its stage the four witness sets used by the internal descriptions (the hierarchy graph, the codes, the satisfaction table and the tower of environments). It constructs an adequate stage above any ordinal (`adequate-above`{.Agda}) and a [superadequate stage]{.term-intro #superadequate-stage}, whose members are all locally covered by smaller adequate stages (`superadequate-above`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章定义[充分层]{.term-intro #adequate-stage} (`Adequate`{.Agda})：序数索引是充分的，当且仅当它对后继封闭、包含自然数的序数，并且对它的每个元素，其[层]{.term-ref #stage}中都含有内部描述所用的四个见证集合，即[层级]{.term-ref #hierarchy}图、码集、满足关系表与环境塔。本章在任意序数之上构造一个充分层 (`adequate-above`{.Agda})，并构造一个[超充分层]{.term-intro #superadequate-stage}，其索引的每个元素都被更小的充分层局部覆盖 (`superadequate-above`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、後者について閉じ、自然数の順序数を含み、添字の各要素について内部記述で使う四つの証人集合 (階層のグラフ、コードの集合、充足関係表、環境の塔) を自らの段階にもつ順序数の添字として、[十分な段階]{.term-intro #adequate-stage}を定義する (`Adequate`{.Agda})。さらに、任意の順序数より上の十分な段階 (`adequate-above`{.Agda}) と、その添字の各要素がより小さい十分な段階によって局所的に覆われる[強化された十分な段階]{.term-intro #superadequate-stage} (`superadequate-above`{.Agda}) を構成する。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.AdequateStages {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( ⊤̇ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Presentation {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ⋃ᶠ; ⋃ᶠ→; ⋃ᶠ←; sucV; ω )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using
  ( 𝒮ʟ; isL; IsOrd; isPropIsOrd; Lset; Lset-mono; Lset→isL; 𝒟ₒ-intro )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( boundingOrd; bound2; setUnion-ord; mem-ord; suc-ord; ω-ord )
open import L.Ordinal.Stages {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ord∈Lset-suc )
open import L.Stage {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( stage; stage-ord; stage-mem )
open import L.Hierarchy {ℓ} Ω♯⁺r using ( hierL )
open import L.Axioms.Basic {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( LsetS; Lset-suc )
open import L.Coding.CodeSet {ℓ} Ω♯⁺r using ( AllCodes )
open import L.Definability {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( module DefOf )
open import L.Coding.EnvironmentTower {ℓ} Ω♯⁺r using ( module Tower )
open import L.Coding.SatisfactionGraphSet {ℓ} Ω♯⁺r using ( module SatGraph )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module At (c : V♯) (oc : IsOrd c) where
```
</summary>
<div class="submodule-fold-content">

```agda
  A : S
  A = LsetS c oc
```

```agda
  cL : ⟨ isL c ⟩
  cL = Lset→isL (sucV c) (suc-ord oc) c (ord∈Lset-suc c oc)
```

```agda
  hier : S
  hier = hierL c cL oc
```

```agda
  codes : S
  codes = AllCodes A
```

```agda
  table : S
  table = SatGraph.pairs A
```

```agda
  tower : S
  tower = Tower.tower A
```

</div>
</details>

```agda
Witnesses : V♯ → V♯ → Type (ℓ-suc ℓ)
Witnesses K c = (oc : IsOrd c)
  → (At.hier c oc) .fst ∈ᵗ K
  × (At.codes c oc) .fst ∈ᵗ K
  × (At.table c oc) .fst ∈ᵗ K
```

```agda
  × (At.tower c oc) .fst ∈ᵗ K
```

```agda
isPropWitnesses : (K c : V♯) → isProp (Witnesses K c)
isPropWitnesses K c = isPropΠ λ oc →
  isProp× (((At.hier c oc) .fst ∈ K) .fst .snd)
    (isProp× (((At.codes c oc) .fst ∈ K) .fst .snd)
      (isProp× (((At.table c oc) .fst ∈ K) .fst .snd) (((At.tower c oc) .fst ∈ K) .fst .snd)))

Witnessesₚ : V♯ → V♯ → hProp (ℓ-suc ℓ)
Witnessesₚ K c = Witnesses K c , isPropWitnesses K c

nullWitnesses : (K c : V♯) → isNull ℓ (Witnessesₚ K c)
nullWitnesses K c P d f oc =
    ((At.hier c oc) .fst ∈ K) .snd P d (λ p → f p oc .fst)
  , ( ((At.codes c oc) .fst ∈ K) .snd P d (λ p → f p oc .snd .fst)
    , ( ((At.table c oc) .fst ∈ K) .snd P d (λ p → f p oc .snd .snd .fst)
      , ((At.tower c oc) .fst ∈ K) .snd P d (λ p → f p oc .snd .snd .snd) ))
```

```agda
Adequate : V♯ → Type (ℓ-suc ℓ)
Adequate γ =
    IsOrd γ
  × ((x : V♯) → x ∈ᵗ γ → sucV x ∈ᵗ γ)
  × ω ∈ᵗ γ
```

```agda
  × ((c : V♯) → c ∈ᵗ γ → Witnesses (Lset γ) c)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Adequate (γ : V♯) (ad : Adequate γ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  ord = ad .fst
  succ = ad .snd .fst
  ω∈ = ad .snd .snd .fst
  wit = ad .snd .snd .snd
```

</div>
</details>

```agda
private
  ι : (α : V♯) → ⟪ α ⟫ → V♯
  ι α = ⟪ α ⟫↪
```

```agda
  ι∈ : (α : V♯) (m : ⟪ α ⟫) → ι α m ∈ᵗ α
  ι∈ α m = member α m
```

```agda
  tr : (β : V♯) → IsOrd β → (x y : V♯) → x ∈ᵗ β → y ∈ᵗ x → y ∈ᵗ β
  tr β oβ x y x∈ y∈ = oβ .fst y∈ x∈
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Bound1 (α : V♯) (oα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
```

```agda
    oc : (m : ⟪ α ⟫) → IsOrd (ι α m)
    oc m = mem-ord {A = α} oα (ι α m) (ι∈ α m)
```

```agda
    st : (f : (c : V♯) (o : IsOrd c) → S) → ⟪ α ⟫ → V♯
    st f m = stage ((f (ι α m) (oc m)) .fst) ((f (ι α m) (oc m)) .snd)
```

```agda
    st-ord : (f : (c : V♯) (o : IsOrd c) → S) (m : ⟪ α ⟫) → IsOrd (st f m)
    st-ord f m = stage-ord ((f (ι α m) (oc m)) .fst) ((f (ι α m) (oc m)) .snd)
```

```agda
    b1 = boundingOrd ⟪ α ⟫ (st At.hier) (st-ord At.hier)
    b2 = boundingOrd ⟪ α ⟫ (st At.codes) (st-ord At.codes)
    b3 = boundingOrd ⟪ α ⟫ (st At.table) (st-ord At.table)
    b4 = boundingOrd ⟪ α ⟫ (st At.tower) (st-ord At.tower)
    b5 = boundingOrd ⟪ α ⟫ (λ m → sucV (ι α m)) (λ m → suc-ord (oc m))
```

```agda
    b6 = bound2 α ω oα ω-ord
    b7 = bound2 (b1 .fst) (b2 .fst) (b1 .snd .fst) (b2 .snd .fst)
    b8 = bound2 (b3 .fst) (b4 .fst) (b3 .snd .fst) (b4 .snd .fst)
    b9 = bound2 (b5 .fst) (b6 .fst) (b5 .snd .fst) (b6 .snd .fst)
    b10 = bound2 (b7 .fst) (b8 .fst) (b7 .snd .fst) (b8 .snd .fst)
```

```agda
    b11 = bound2 (b9 .fst) (b10 .fst) (b9 .snd .fst) (b10 .snd .fst)
```

```agda
  β : V♯
  β = b11 .fst
```

```agda
  oβ : IsOrd β
  oβ = b11 .snd .fst
```

```agda
  private
    b9∈ : b9 .fst ∈ᵗ β
    b9∈ = b11 .snd .snd .fst
    b10∈ : b10 .fst ∈ᵗ β
    b10∈ = b11 .snd .snd .snd
```

```agda
    b5∈ : b5 .fst ∈ᵗ β
    b5∈ = tr β oβ (b9 .fst) (b5 .fst) b9∈ (b9 .snd .snd .fst)
    b6∈ : b6 .fst ∈ᵗ β
    b6∈ = tr β oβ (b9 .fst) (b6 .fst) b9∈ (b9 .snd .snd .snd)
    b7∈ : b7 .fst ∈ᵗ β
```

```agda
    b7∈ = tr β oβ (b10 .fst) (b7 .fst) b10∈ (b10 .snd .snd .fst)
    b8∈ : b8 .fst ∈ᵗ β
    b8∈ = tr β oβ (b10 .fst) (b8 .fst) b10∈ (b10 .snd .snd .snd)
    b1∈ : b1 .fst ∈ᵗ β
    b1∈ = tr β oβ (b7 .fst) (b1 .fst) b7∈ (b7 .snd .snd .fst)
```

```agda
    b2∈ : b2 .fst ∈ᵗ β
    b2∈ = tr β oβ (b7 .fst) (b2 .fst) b7∈ (b7 .snd .snd .snd)
    b3∈ : b3 .fst ∈ᵗ β
    b3∈ = tr β oβ (b8 .fst) (b3 .fst) b8∈ (b8 .snd .snd .fst)
    b4∈ : b4 .fst ∈ᵗ β
```

```agda
    b4∈ = tr β oβ (b8 .fst) (b4 .fst) b8∈ (b8 .snd .snd .snd)
```

```agda
  α∈β : α ∈ᵗ β
  α∈β = tr β oβ (b6 .fst) α b6∈ (b6 .snd .snd .fst)
```

```agda
  suc∈β : (x : V♯) → x ∈ᵗ α → sucV x ∈ᵗ β
  suc∈β x x∈ = subst (λ u → sucV u ∈ᵗ β) (fib .snd)
    (tr β oβ (b5 .fst) (sucV (ι α (fib .fst))) b5∈ (b5 .snd .snd (fib .fst)))
    where
    fib : Σ[ m ∶ ⟪ α ⟫ ] (ι α m ≡ x)
```

```agda
    fib = ∈-asFiber x∈
```

```agda
  private
```

```agda
    land : (f : (c : V♯) (o : IsOrd c) → S)
           (b : Σ[ σ ∶ V♯ ] (IsOrd σ × ((m : ⟪ α ⟫) → st f m ∈ᵗ σ)))
         → b .fst ∈ᵗ β
         → (m : ⟪ α ⟫) → (f (ι α m) (oc m)) .fst ∈ᵗ Lset β
    land f b b∈ m =
```

```agda
      Lset-mono {α = β} {β = b .fst} b∈
        (Lset-mono {α = b .fst} {β = st f m} (b .snd .snd m)
          (stage-mem ((f (ι α m) (oc m)) .fst) ((f (ι α m) (oc m)) .snd)))

    witAt : (m : ⟪ α ⟫) → Witnesses (Lset β) (ι α m)
    witAt m o =
        subst (λ u → (At.hier (ι α m) u) .fst ∈ᵗ Lset β) (isPropIsOrd (ι α m) (oc m) o)
          (land At.hier b1 b1∈ m)
      , ( subst (λ u → (At.codes (ι α m) u) .fst ∈ᵗ Lset β) (isPropIsOrd (ι α m) (oc m) o)

            (land At.codes b2 b2∈ m)
        , ( subst (λ u → (At.table (ι α m) u) .fst ∈ᵗ Lset β) (isPropIsOrd (ι α m) (oc m) o)
              (land At.table b3 b3∈ m)
          , subst (λ u → (At.tower (ι α m) u) .fst ∈ᵗ Lset β) (isPropIsOrd (ι α m) (oc m) o)
              (land At.tower b4 b4∈ m) ))

  wit : (c : V♯) → c ∈ᵗ α → Witnesses (Lset β) c
  wit c c∈ = subst (Witnesses (Lset β)) (fib .snd) (witAt (fib .fst))
    where
    fib : Σ[ m ∶ ⟪ α ⟫ ] (ι α m ≡ c)
    fib = ∈-asFiber c∈
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Union (ch : ℕ → V♯) (och : (n : ℕ) → IsOrd (ch n)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    F : Lift {ℓ-zero} {ℓ} ℕ → V♯
    F n = ch (lower n)

  γ : V♯
  γ = ⋃ᶠ (Lift {ℓ-zero} {ℓ} ℕ) F

  oγ : IsOrd γ
  oγ = setUnion-ord (Lift {ℓ-zero} {ℓ} ℕ) F (λ n → och (lower n))

  into : (n : ℕ) (x : V♯) → x ∈ᵗ ch n → x ∈ᵗ γ
  into n x h = ⋃ᶠ← ∣ lift n , h ∣♯

  outof : (x : V♯) → x ∈ᵗ γ → ∥ Σ[ n ∶ ℕ ] x ∈ᵗ ch n ∥♯[ ℓ ]
  outof x h = map♯ (λ t → lower (t .fst) , t .snd) (⋃ᶠ→ h)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Above (p : V♯) (op : IsOrd p) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    base = bound2 p ω op ω-ord

  ch : ℕ → Σ[ β ∶ V♯ ] IsOrd β
  ch 0 = base .fst , base .snd .fst
  ch (suc n) = Bound1.β (ch n .fst) (ch n .snd) , Bound1.oβ (ch n .fst) (ch n .snd)

  module C = Union (λ n → ch n .fst) (λ n → ch n .snd) using (into; outof; oγ; γ)

  γ : V♯
  γ = C.γ

  oγ : IsOrd γ
  oγ = C.oγ

  private
    up : (n : ℕ) → ch n .fst ∈ᵗ ch (suc n) .fst
    up n = Bound1.α∈β (ch n .fst) (ch n .snd)

    ch∈γ : (n : ℕ) → ch n .fst ∈ᵗ γ
    ch∈γ n = C.into (suc n) (ch n .fst) (up n)

  p∈γ : p ∈ᵗ γ
  p∈γ = C.into zero p (base .snd .snd .fst)

  ω∈γ : ω ∈ᵗ γ
  ω∈γ = C.into zero ω (base .snd .snd .snd)

  succ : (x : V♯) → x ∈ᵗ γ → sucV x ∈ᵗ γ
  succ x x∈ = rec♯ ((sucV x ∈ γ) .fst) ((sucV x ∈ γ) .snd) step (C.outof x x∈)
    where
    step : Σ[ n ∶ ℕ ] x ∈ᵗ ch n .fst → sucV x ∈ᵗ γ
    step (n , x∈n) = C.into (suc n) (sucV x) (Bound1.suc∈β (ch n .fst) (ch n .snd) x x∈n)

  wit : (c : V♯) → c ∈ᵗ γ → Witnesses (Lset γ) c
  wit c c∈ = rec♯ (Witnessesₚ (Lset γ) c) (nullWitnesses (Lset γ) c) step (C.outof c c∈)
    where
    step : Σ[ n ∶ ℕ ] c ∈ᵗ ch n .fst → Witnesses (Lset γ) c
    step (n , c∈n) oc = mono (w .fst) , ( mono (w .snd .fst) , ( mono (w .snd .snd .fst) , mono (w .snd .snd .snd) ))
      where
      w : _
      w = Bound1.wit (ch n .fst) (ch n .snd) c c∈n oc
      mono : {x : V♯} → x ∈ᵗ Lset (ch (suc n) .fst) → x ∈ᵗ Lset γ
      mono = Lset-mono {α = γ} {β = ch (suc n) .fst} (ch∈γ (suc n))

  adequate : Adequate γ
  adequate = oγ , ( succ , ( ω∈γ , wit ))
```

</div>
</details>

```agda
adequate-above : (p : V♯) → IsOrd p
               → Σ[ γ ∶ V♯ ] (IsOrd γ × p ∈ᵗ γ × Adequate γ)
adequate-above p op = Above.γ p op , ( Above.oγ p op , ( Above.p∈γ p op , Above.adequate p op ))
```

```agda
Superadequate : V♯ → Type (ℓ-suc ℓ)
Superadequate lam = (d : V♯) → d ∈ᵗ lam
  → ∥ Σ[ γ ∶ V♯ ] (γ ∈ᵗ lam × d ∈ᵗ γ × Adequate γ) ∥♯[ ℓ ]
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Super (α : V♯) (oα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

```agda
  next : (p : V♯) → IsOrd p → Σ[ γ ∶ V♯ ] (IsOrd γ × Adequate γ)
  next p op = adequate-above p op .fst
    , ( adequate-above p op .snd .fst , adequate-above p op .snd .snd .snd )

  ch : ℕ → Σ[ γ ∶ V♯ ] (IsOrd γ × Adequate γ)
  ch 0 = next α oα
  ch (suc n) = next (ch n .fst) (ch n .snd .fst)

  module U = Union (λ n → ch n .fst) (λ n → ch n .snd .fst) using (into; outof; oγ; γ)

  lam : V♯
  lam = U.γ

  olam : IsOrd lam
  olam = U.oγ

  private
    up : (n : ℕ) → ch n .fst ∈ᵗ ch (suc n) .fst
    up n = adequate-above (ch n .fst) (ch n .snd .fst) .snd .snd .fst

    ch∈λ : (n : ℕ) → ch n .fst ∈ᵗ lam
    ch∈λ n = U.into (suc n) (ch n .fst) (up n)

  α∈λ : α ∈ᵗ lam
  α∈λ = U.into zero α (adequate-above α oα .snd .snd .fst)

  succ : (x : V♯) → x ∈ᵗ lam → sucV x ∈ᵗ lam
  succ x x∈ = rec♯ ((sucV x ∈ lam) .fst) ((sucV x ∈ lam) .snd) step (U.outof x x∈)
    where
    step : Σ[ n ∶ ℕ ] x ∈ᵗ ch n .fst → sucV x ∈ᵗ lam
    step (n , x∈n) = U.into n (sucV x) (Adequate.succ (ch n .fst) (ch n .snd .snd) x x∈n)

  ω∈λ : ω ∈ᵗ lam
  ω∈λ = U.into zero ω (Adequate.ω∈ (ch zero .fst) (ch zero .snd .snd))

  wit : (c : V♯) → c ∈ᵗ lam → Witnesses (Lset lam) c
  wit c c∈ = rec♯ (Witnessesₚ (Lset lam) c) (nullWitnesses (Lset lam) c) step (U.outof c c∈)
    where
    step : Σ[ n ∶ ℕ ] c ∈ᵗ ch n .fst → Witnesses (Lset lam) c
    step (n , c∈n) oc =
        mono (w .fst) , ( mono (w .snd .fst) , ( mono (w .snd .snd .fst) , mono (w .snd .snd .snd) ))
      where
      w : _
      w = Adequate.wit (ch n .fst) (ch n .snd .snd) c c∈n oc
      mono : {x : V♯} → x ∈ᵗ Lset (ch n .fst) → x ∈ᵗ Lset lam
      mono = Lset-mono {α = lam} {β = ch n .fst} (ch∈λ n)

  adequate : Adequate lam
  adequate = olam , ( succ , ( ω∈λ , wit ))

  super : Superadequate lam
  super d d∈ = map♯
    (λ t → ch (t .fst) .fst , ( ch∈λ (t .fst) , ( t .snd , ch (t .fst) .snd .snd )))
    (U.outof d d∈)
```

</div>
</details>

```agda
superadequate-above : (α : V♯) → IsOrd α
                    → Σ[ lam ∶ V♯ ] (IsOrd lam × α ∈ᵗ lam × Adequate lam × Superadequate lam)
superadequate-above α oα =
  Super.lam α oα , ( Super.olam α oα , ( Super.α∈λ α oα , ( Super.adequate α oα , Super.super α oα )))
```

```agda
Lset∈suc : (β : V♯) → Lset β ∈ᵗ Lset (sucV β)
Lset∈suc β = subst (λ w → Lset β ∈ᵗ w) (sym (Lset-suc β))
  (𝒟ₒ-intro (Lset β) (Lset β) ∣ ⊤̇ , DefOf.defSet⊤≡A (Lset β) ∣♯)
```
