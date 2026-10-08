```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Assembling the generalized continuum hypothesis
<!--zh-->
# 组装广义连续统假设
<!--ja-->
# 一般連続体仮説の組み立て
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter reduces the generalized continuum hypothesis for the constructible universe to four internal estimates: the counting of infinite stages (`StageCountedCoded`{.Agda}), the placement of bounded subsets in controlled stages (`InternalBoundedSubset`{.Agda}), the injection of a successor cardinal into the power set (`SuccIntoPower`{.Agda}) and the existence of successor cardinals (`SuccCardExists`{.Agda}). It proves the last of them and derives `GCHStatement`{.Agda} from the four (`gch-from-internal-bill`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把可构造宇宙的广义连续统假设归结为四条内部估计：无穷[层]{.term-ref #stage}的计数 (`StageCountedCoded`{.Agda})、有界子集落在受控[层]{.term-ref #stage} (`InternalBoundedSubset`{.Agda})、后继基数单射到幂集 (`SuccIntoPower`{.Agda})、后继基数的存在 (`SuccCardExists`{.Agda})。本章证明其中最后一条，并由这四条推出 `GCHStatement`{.Agda}(`gch-from-internal-bill`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能宇宙に対する一般連続体仮説を四つの内部評価に帰着させる。無限段階の計数 (`StageCountedCoded`{.Agda})、有界部分集合が制御された段階に現れること (`InternalBoundedSubset`{.Agda})、後続基数の冪集合への単射 (`SuccIntoPower`{.Agda})、後続基数の存在 (`SuccCardExists`{.Agda}) である。最後の一つを本章で証明し、四つから `GCHStatement`{.Agda} を導く (`gch-from-internal-bill`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.Assembly {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯⁺; ⟨_⟩♯; isNull; null∧; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; recΩ )
open import Base.Resizing using ( Ω♯⁺Resizing→Ω♯Resizing; Ω♯⁺Resizing→NullResizing )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Presentation {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( sucV; ω )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r)
  using ( 𝒮ʟ; IsOrd; Lset; Lset-mono; isL; isL-trans )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( mem-ord; suc-ord; ω-ord )
open import L.Ordinal.Linear {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( Tri; ord-tri )
open import L.WellOrder.Base {ℓ} using ( SWO♯; IsLeast; leastExists; module SWO♯ )
open import L.Axioms.Basic {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( isL-Lset )
open import L.Cardinal {ℓ} Ω♯⁺r
  using ( InjL; SuccCardL; IsCardinalL; module LeastCardInjL )
open import L.CardinalAbove {ℓ} Ω♯⁺r using ( CardAboveL )
open import L.GCH {ℓ} Ω♯⁺r using ( GCHStatement )
open import L.InjectionComposition {ℓ} Ω♯⁺r using ( inclusion-coded; injl-trans )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module SV = ZFStructure 𝒮ᵥ

module SL = ZFStructure 𝒮ʟ

module ModelL = FOL.ZFModel 𝒮ʟ
```

```agda
StageCountedCoded : Type (ℓ-suc ℓ)
StageCountedCoded =
    (δ Lδ : SL.S) → IsOrd (δ .fst) → (δ .fst ∈ᵗ ω → ⊥₀)
  → Lδ .fst ≡ Lset (δ .fst) → InjL Lδ δ

InternalBoundedSubset : Type (ℓ-suc ℓ)
InternalBoundedSubset =
    (κ : SL.S) → IsOrd (κ .fst) → IsCardinalL κ → (κ .fst ∈ᵗ ω → ⊥₀)
  → (y : SL.S) → ((z : V♯) → z ∈ᵗ y .fst → z ∈ᵗ κ .fst)
  → ∥ Σ[ β ∶ SL.S ]

       (IsOrd (β .fst) × y .fst ∈ᵗ Lset (β .fst) × InjL β κ) ∥♯[ ℓ ]

SuccIntoPower : ModelL.isZFModel → Type (ℓ-suc ℓ)
SuccIntoPower zf =
    (κ δ : SL.S) → (κ .fst ∈ᵗ ω → ⊥₀) → SuccCardL δ κ
  → InjL (𝒫 κ) δ → InjL δ (𝒫 κ)
  where open ModelL.isZFModel zf using ( 𝒫 )

SuccCardExists : Type (ℓ-suc ℓ)
SuccCardExists =
    (κ : SL.S) → IsOrd (κ .fst) → IsCardinalL κ
  → (κ .fst ∈ᵗ ω → ⊥₀)
  → ∥ Σ[ δ ∶ SL.S ] SuccCardL δ κ ∥♯[ ℓ ]
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Reduce (κ : SL.S) (oκ : IsOrd (κ .fst))
              (θ : SL.S) (oθ : IsOrd (θ .fst))
              (cθ : IsCardinalL θ) (κ∈θ : κ .fst ∈ᵗ θ .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module LC = LeastCardInjL θ oθ
  open LeastCardInjL θ oθ using ( up; self; self-eq )

  A : Type ℓ
  A = ⟪ sucV (θ .fst) ⟫

  w : SWO♯ A
  w = LC.w

  w-lt : (m n : A) → let module W = SWO♯ w in (m W.<∙ n)
       ≡ (⟪ sucV (θ .fst) ⟫↪ m ∈ᵗ ⟪ sucV (θ .fst) ⟫↪ n)
  w-lt = LC.w-lt

  isPropIsCardinalL : (x : SL.S) → isProp (IsCardinalL x)
  isPropIsCardinalL x =
    isPropΠ (λ _ → isPropΠ (λ _ → isPropΠ (λ _ → isProp⊥)))

  nullIsCardinalL : (x : SL.S) → isNull ℓ (IsCardinalL x , isPropIsCardinalL x)
  nullIsCardinalL x P d f δ δ∈x inj = d (λ p → f p δ δ∈x inj)

  Good : A → Ω♯⁺ ℓ
  Good b = ( (IsCardinalL (up b) × κ .fst ∈ᵗ (up b) .fst)
           , isProp× (isPropIsCardinalL (up b)) ((κ .fst ∈ (up b) .fst) .fst .snd) )
         , null∧ ℓ (IsCardinalL (up b) , isPropIsCardinalL (up b)) ((κ .fst ∈ (up b) .fst) .fst)
             (nullIsCardinalL (up b)) ((κ .fst ∈ (up b) .fst) .snd)

  upSelf : up self ≡ θ
  upSelf = Σ≡Prop (λ x → (isL x) .snd) self-eq

  nonempty : ∥ Σ[ b ∶ A ] ⟨ Good b ⟩♯ ∥♯[ ℓ ]
  nonempty = ∣ self
            , subst (λ z → IsCardinalL z × κ .fst ∈ᵗ z .fst)
                (sym upSelf) (cθ , κ∈θ) ∣♯

  least : ∥ Σ[ b ∶ A ] IsLeast w Good b ∥♯[ ℓ ]
  least = leastExists w (Classical.excluded-middle (Ω♯⁺Resizing→NullResizing Ω♯⁺r)) Good nonempty
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module At (m : A) (lm : IsLeast w Good m) where
```
</summary>
<div class="submodule-fold-content">

```agda
    δ : SL.S
    δ = up m

    δ∈sθ : δ .fst ∈ᵗ sucV (θ .fst)
    δ∈sθ = member (sucV (θ .fst)) m

    oδ : IsOrd (δ .fst)
    oδ = mem-ord {A = sucV (θ .fst)} (suc-ord oθ) (δ .fst) δ∈sθ

    cδ : IsCardinalL δ
    cδ = lm .fst .fst

    κ∈δ : κ .fst ∈ᵗ δ .fst
    κ∈δ = lm .fst .snd

    δ-min : (b : A) → ⟨ Good b ⟩♯ → let module W = SWO♯ w in (b W.<∙ m → ⊥₀)
    δ-min = lm .snd

    leastness : (c : SL.S) → IsOrd (c .fst) → IsCardinalL c
              → κ .fst ∈ᵗ c .fst
              → (x : SL.S) → x .fst ∈ᵗ δ .fst → x .fst ∈ᵗ c .fst
    leastness c oc cc κ∈c = recΩ (δ ModelL.⊆ˢ c) go (ord-tri (δ .fst) oδ (c .fst) oc)
      where
```

```agda
      go : Tri (δ .fst) (c .fst)
         → ⟨ δ ModelL.⊆ˢ c ⟩♯
      go (inl δ∈c)       x x∈δ = oc .fst x∈δ δ∈c
      go (inr (inl e))   x x∈δ = subst (λ v → x .fst ∈ᵗ v) e x∈δ
      go (inr (inr c∈δ)) x x∈δ = ⊥₀-rec (δ-min b bGood b<δ)

        where
        c∈sθ : c .fst ∈ᵗ sucV (θ .fst)
        c∈sθ = suc-ord oθ .fst c∈δ δ∈sθ
        b : A
        b = ∈-asFiber c∈sθ .fst

        be : ⟪ sucV (θ .fst) ⟫↪ b ≡ c .fst
        be = ∈-asFiber c∈sθ .snd
        upb : up b ≡ c
        upb = Σ≡Prop (λ v → (isL v) .snd) be
        bGood : ⟨ Good b ⟩♯

        bGood = subst (λ z → IsCardinalL z × κ .fst ∈ᵗ z .fst)
                  (sym upb) (cc , κ∈c)
        b<δ : let module W = SWO♯ w in b W.<∙ m
        b<δ = transport (λ i → sym (w-lt b m) i)
                (subst (λ v → v ∈ᵗ δ .fst) (sym be) c∈δ)
```

</div>
</details>

</div>
</details>

```agda
succCardExists : SuccCardExists
succCardExists κ oκ cκ κ∉ω = bind♯ (CardAboveL κ oκ cκ κ∉ω) build
  where
  build : Σ[ θ ∶ SL.S ]
            (IsOrd (θ .fst) × IsCardinalL θ × κ .fst ∈ᵗ θ .fst)

        → ∥ Σ[ δ ∶ SL.S ] SuccCardL δ κ ∥♯[ ℓ ]
  build (θ , oθ , cθ , κ∈θ) = map♯ pick R.least
    where
    module R = Reduce κ oκ θ oθ cθ κ∈θ

    pick : Σ[ b ∶ R.A ] IsLeast R.w R.Good b → Σ[ δ ∶ SL.S ] SuccCardL δ κ
    pick (b , lb) = A.δ , A.oδ , A.cδ , A.κ∈δ , A.leastness
      where module A = R.At b lb
```

```agda
stage-is-L : (δ : SL.S) → IsOrd (δ .fst) → ⟨ isL (Lset (δ .fst)) ⟩
stage-is-L δ ordδ = isL-Lset (δ .fst) ordδ

zStrongest : ModelL.isZFModel → Type (ℓ-suc ℓ)
zStrongest zf =
    (κ y : SL.S) → IsOrd (κ .fst) → y .fst ∈ᵗ (𝒫 κ) .fst
  → (z : V♯) → z ∈ᵗ y .fst
  → (⟨ isL z ⟩ × z ∈ᵗ κ .fst × IsOrd z)

  where open ModelL.isZFModel zf using ( 𝒫 )

z-strongest : (zf : ModelL.isZFModel) → zStrongest zf
z-strongest zf κ y ordκ y∈𝒫κ z z∈y = isLz , z∈κ , mem-ord {A = κ .fst} ordκ z z∈κ
  where
  open ModelL.isZFModel zf using ( 𝒫; hasPower )

  isLz : ⟨ isL z ⟩
  isLz = isL-trans z∈y (y .snd)

  y⊆κ : ⟨ y ModelL.⊆ˢ κ ⟩♯
  y⊆κ = subst ⟨_⟩♯ (ModelL.℩-spec (hasPower κ) y) y∈𝒫κ

  z∈κ : z ∈ᵗ κ .fst
  z∈κ = y⊆κ (z , isLz) z∈y
```

```agda
stage-landing :
    (zf : ModelL.isZFModel) → InternalBoundedSubset
  → (κ : SL.S) → IsOrd (κ .fst) → IsCardinalL κ → (κ .fst ∈ᵗ ω → ⊥₀)
  → (δ : SL.S) → SuccCardL δ κ
  → (y : SL.S) → y .fst ∈ᵗ (ModelL.isZFModel.𝒫 zf κ) .fst

  → y .fst ∈ᵗ Lset (δ .fst)
stage-landing zf ibs κ ordκ cardκ κ∉ω δ (ordδ , cardδ , κ∈δ , _) y y∈𝒫κ =
  recΩ (y .fst ∈ Lset (δ .fst)) place (ibs κ ordκ cardκ κ∉ω y y⊆κ)
  where
  y⊆κ : (z : V♯) → z ∈ᵗ y .fst → z ∈ᵗ κ .fst

  y⊆κ z z∈y = z-strongest zf κ y ordκ y∈𝒫κ z z∈y .snd .fst

  no-δ↪κ : InjL δ κ → ⊥₀
  no-δ↪κ = cardδ κ κ∈δ

  place : Σ[ β ∶ SL.S ]
            (IsOrd (β .fst) × y .fst ∈ᵗ Lset (β .fst) × InjL β κ)
        → y .fst ∈ᵗ Lset (δ .fst)
  place (β , ordβ , y∈Lβ , β↪κ) =
    recΩ (y .fst ∈ Lset (δ .fst)) go (ord-tri (β .fst) ordβ (δ .fst) ordδ)
    where

    go : Tri (β .fst) (δ .fst) → y .fst ∈ᵗ Lset (δ .fst)
    go (inl β∈δ)       = Lset-mono β∈δ y∈Lβ
    go (inr (inl e))   = ⊥₀-rec (no-δ↪κ (subst (λ b → InjL b κ) β≡δ β↪κ))
      where
      β≡δ : β ≡ δ

      β≡δ = Σ≡Prop (λ x → (isL x) .snd) e
    go (inr (inr δ∈β)) = ⊥₀-rec (no-δ↪κ
      (injl-trans δ β κ (inclusion-coded δ β δ⊆β) β↪κ))
      where
      δ⊆β : (z : V♯) → z ∈ᵗ δ .fst → z ∈ᵗ β .fst

      δ⊆β z z∈δ = ordβ .fst z∈δ δ∈β
```

```agda
power-into-succ :
    (zf : ModelL.isZFModel) → StageCountedCoded → InternalBoundedSubset
  → (κ : SL.S) → IsOrd (κ .fst) → IsCardinalL κ → (κ .fst ∈ᵗ ω → ⊥₀)
  → (δ : SL.S) → SuccCardL δ κ
  → InjL (ModelL.isZFModel.𝒫 zf κ) δ

power-into-succ zf scc ibs κ ordκ cardκ κ∉ω δ sc@(ordδ , _ , κ∈δ , _) =
  injl-trans (𝒫 κ) Lδ δ (inclusion-coded (𝒫 κ) Lδ into)
    (scc δ Lδ ordδ δ∉ω refl)
  where
  open ModelL.isZFModel zf using ( 𝒫 )

  Lδ : SL.S
  Lδ = Lset (δ .fst) , stage-is-L δ ordδ

  δ∉ω : δ .fst ∈ᵗ ω → ⊥₀
  δ∉ω δ∈ω = κ∉ω (ω-ord .fst κ∈δ δ∈ω)

  into : (z : V♯) → z ∈ᵗ (𝒫 κ) .fst → z ∈ᵗ Lδ .fst
  into z z∈ =
    stage-landing zf ibs κ ordκ cardκ κ∉ω δ sc (z , isL-trans z∈ ((𝒫 κ) .snd)) z∈
```

```agda
gch-from-internal-bill :
    (zf : ModelL.isZFModel)
  → StageCountedCoded → InternalBoundedSubset → SuccIntoPower zf
  → GCHStatement zf
gch-from-internal-bill zf scc ibs sip κ ordκ cardκ κ∉ω =

  map♯ step (succCardExists κ ordκ cardκ κ∉ω)
  where
  open ModelL.isZFModel zf using ( 𝒫 )
  step : Σ[ δ ∶ SL.S ] SuccCardL δ κ
       → Σ[ δ ∶ SL.S ] (SuccCardL δ κ × InjL (𝒫 κ) δ × InjL δ (𝒫 κ))

  step (δ , sc) = δ , sc , pis , sip κ δ κ∉ω sc pis
    where
    pis : InjL (𝒫 κ) δ
    pis = power-into-succ zf scc ibs κ ordκ cardκ κ∉ω δ sc
```
