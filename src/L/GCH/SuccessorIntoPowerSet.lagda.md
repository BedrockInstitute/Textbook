```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Injecting the successor cardinal into the power set
<!--zh-->
# 把后继基数单射到幂集
<!--ja-->
# 後続基数を冪集合へ単射する
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter proves inside the constructible universe that, given a cardinal, its successor cardinal and a coded injection of the power set into the successor cardinal, there is a coded injection of the successor cardinal into the power set (`succ-into-power`{.Agda}). The proof pulls the order of ordinals back to the power set, collapses it to an ordinal and uses Cantor's diagonal argument to show that this ordinal does not belong to the successor cardinal. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙内部证明：给定一个基数、它的后继基数，以及幂集到后继基数的编码单射，就有后继基数到幂集的编码单射 (`succ-into-power`{.Agda})。证明把序数的序沿给定单射拉回到幂集，塌缩为一个序数，再用 Cantor 对角线论证说明这个序数不属于该后继基数。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能宇宙の内部で次を証明する。基数、その後続基数、冪集合から後続基数への符号化された単射が与えられたとき、後続基数から冪集合への符号化された単射が存在する (`succ-into-power`{.Agda})。証明では、順序数の順序を与えられた単射に沿って冪集合へ引き戻し、それを順序数へ崩壊させ、Cantor の対角線論法によってその順序数が後続基数に属さないことを示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.SuccessorIntoPowerSet {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯⁺; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯; bind♯
        ; module Connectives; absurd♯ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing; extract )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _∧̇_; ¬̇_; ∃̇_; ∃̇∈ )
import FOL.ZFModel
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; trunc; sep; foundationV )
open import V.Presentation {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( extract⟪⟫ )
open import V.Coding {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( pr )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r)
  using ( 𝒮ʟ; IsOrd; isL; isL-trans; isTransV; nullIsTransV; isTransVₚ; isSheafL; L≡ )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( mem-ord )
open import L.Ordinal.Linear {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( Tri; ord-tri )
open import L.Axioms.Full {ℓ} Ω♯⁺r using ( hasSeparationL )
open import L.Cardinal {ℓ} Ω♯⁺r using ( InjCode; InjL; SuccCardL )
open import L.InjectionComposition {ℓ} Ω♯⁺r using ( appC; appC-adequate; inclusion-coded; injl-trans; module Relation )
open import L.Coding.Model {ℓ} Ω♯⁺r using ( svAt-out; domAt-in )
open import L.Coding.Injection {ℓ} Ω♯⁺r using ( injAt-out )
open import L.GCH.BelowSuccessorCardinal {ℓ} Ω♯⁺r using ( below-succ-injects )
open import L.GCH.Assembly {ℓ} Ω♯⁺r using ( SuccIntoPower )
open import L.DefinableInjection {ℓ} Ω♯⁺r using ( module Inj )
open import L.GCH.OrderType {ℓ} Ω♯⁺r using ( Holds; module Code )
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ} using ( _∧̃_ )
```

```agda
module ModelL = FOL.ZFModel 𝒮ʟ using ( isZFModel; module isZFModel; ℩-spec )
```

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
into-power :
    (zf : ModelL.isZFModel) (κ y : S)
  → ((z : S) → z .fst ∈ᵗ y .fst → z .fst ∈ᵗ κ .fst)
  → y .fst ∈ᵗ (ModelL.isZFModel.𝒫 zf κ) .fst
into-power zf κ y sub =
```

```agda
  subst ⟨_⟩♯ (sym (ModelL.℩-spec (hasPower κ) y)) sub
  where open ModelL.isZFModel zf using ( hasPower )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Cantor (zf : ModelL.isZFModel) (κ : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open ModelL.isZFModel zf using ( 𝒫 )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Diag (F : S) (code : InjCode F (𝒫 κ) κ) where
```
</summary>
<div class="submodule-fold-content">

```agda
    γF : Vec S 2
    γF = F ∷ 𝒫 κ ∷ []
```

```agda
    ranF : (x y : S) → Holds F x y → y .fst ∈ᵗ κ .fst
    ranF = code .snd .snd .snd
```

```agda
    valF : (x : S) → x .fst ∈ᵗ (𝒫 κ) .fst
         → ∥ Σ[ y ∶ S ] Holds F x y ∥♯[ ℓ ]
    valF = domAt-in zero (suc zero) γF (code .snd .fst)
```

```agda
    injF : (y x x' : S) → Holds F x y → Holds F x' y → x .fst ≡ x' .fst
    injF = injAt-out zero γF (code .snd .snd .fst)
```

```agda
    Diagonal : S → Type (ℓ-suc ℓ)
    Diagonal ξ = ∥ Σ[ A ∶ S ] ( A .fst ∈ᵗ (𝒫 κ) .fst × Holds F A ξ
                              × (ξ .fst ∈ᵗ A .fst → ⊥₀) ) ∥♯[ ℓ ]
```

```agda
    private
      a1 : (ξ A : S)
         → ⟨ (A ∷ ξ ∷ []) ⊨ appC F zero (suc zero) ⟩♯ ≡ Holds F A ξ
      a1 ξ A = cong ⟨_⟩♯ (appC-adequate F zero (suc zero) (A ∷ ξ ∷ []))
```

```agda
    opaque
      φD : Formula S 1
      φD = ∃̇∈ (con (𝒫 κ))
             (appC F zero (suc zero) ∧̇ ¬̇ (var (suc zero) ∈̇ var zero))
```

```agda
      φD-out : (ξ : S) → ⟨ (ξ ∷ []) ⊨ φD ⟩♯ → Diagonal ξ
      φD-out ξ = map♯ (λ { (A , (mA , (h , n))) →
        A , mA , transport (a1 ξ A) h , (λ k → lower (n k)) })
```

```agda
      φD-in : (ξ A : S) → A .fst ∈ᵗ (𝒫 κ) .fst → Holds F A ξ
            → (ξ .fst ∈ᵗ A .fst → ⊥₀) → ⟨ (ξ ∷ []) ⊨ φD ⟩♯
      φD-in ξ A mA h n =
        ∣ A , (mA , (transport (sym (a1 ξ A)) h , (λ k → lift (n k)))) ∣♯
```

```agda
    D₀ : S
    D₀ = ((hasSeparationL κ φD) .fst) .fst
```

```agda
    D₀-spec : (ξ : S) → (ξ ∈ˢ D₀) ≡ ((ξ ∈ˢ κ) ∧̃ ((ξ ∷ []) ⊨ φD))
    D₀-spec = ((hasSeparationL κ φD) .fst) .snd
```

```agda
    D₀∈𝒫κ : D₀ .fst ∈ᵗ (𝒫 κ) .fst
    D₀∈𝒫κ = into-power zf κ D₀ (λ z h → (subst ⟨_⟩♯ (D₀-spec z) h) .fst)
```

```agda
    absurd : Σ[ ξ ∶ S ] Holds F D₀ ξ → ⊥₀
    absurd (ξ , h₀) = out inside
      where
```

```agda
      out : ξ .fst ∈ᵗ D₀ .fst → ⊥₀
      out hm = absurd♯
        (λ { (A , _ , hA , n) →
          n (subst (λ w → ξ .fst ∈ᵗ w) (injF ξ D₀ A h₀ hA) hm) })
        (φD-out ξ ((subst ⟨_⟩♯ (D₀-spec ξ) hm) .snd))
```

```agda
      inside : ξ .fst ∈ᵗ D₀ .fst
      inside = subst ⟨_⟩♯ (sym (D₀-spec ξ))
        (ranF D₀ ξ h₀ , φD-in ξ D₀ D₀∈𝒫κ h₀ out)
```

</div>
</details>

```agda
  no-inj : InjL (𝒫 κ) κ → ⊥₀
  no-inj = absurd♯ step
    where
    step : Σ[ F ∶ S ] InjCode F (𝒫 κ) κ → ⊥₀
    step (F , code) = absurd♯ D.absurd (D.valF D.D₀ D.D₀∈𝒫κ)
```

```agda
      where module D = Diag F code
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Build (zf : ModelL.isZFModel) (κ δ : S) (sc : SuccCardL δ κ)
             (G : S)
             (code : InjCode G (ModelL.isZFModel.𝒫 zf κ) δ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open ModelL.isZFModel zf using ( 𝒫 )
```

```agda
  ordδ : IsOrd (δ .fst)
  ordδ = sc .fst
```

```agda
  P : S
  P = 𝒫 κ
```

```agda
  γG : Vec S 2
  γG = G ∷ P ∷ []
```

```agda
  ranG : (x y : S) → Holds G x y → y .fst ∈ᵗ δ .fst
  ranG = code .snd .snd .snd
```

```agda
  svG : (x y y' : S) → Holds G x y → Holds G x y' → y .fst ≡ y' .fst
  svG = svAt-out zero γG (code .fst)
```

```agda
  valG : (x : S) → x .fst ∈ᵗ P .fst → ∥ Σ[ y ∶ S ] Holds G x y ∥♯[ ℓ ]
  valG = domAt-in zero (suc zero) γG (code .snd .fst)
```

```agda
  injG : (y x x' : S) → Holds G x y → Holds G x' y → x .fst ≡ x' .fst
  injG = injAt-out zero γG (code .snd .snd .fst)
```

```agda
  Readₚ : S → S → Ω♯⁺ ℓ
  Readₚ a b = ∥ Σ[ x ∶ S ] Σ[ y ∶ S ]
                ( a .fst ∈ᵗ P .fst × b .fst ∈ᵗ P .fst
                × Holds G a x × Holds G b y × x .fst ∈ᵗ y .fst ) ∥♯ₚ[ ℓ ]
            , null∥∥♯ _

  Read : S → S → Type (ℓ-suc ℓ)
  Read a b = ⟨ Readₚ a b ⟩♯
```

```agda
  private
    env5 : S → S → S → S → S → Vec S 5
    env5 p A B x y = y ∷ x ∷ B ∷ A ∷ p ∷ []
```

```agda
    b1 : (p A B x y : S)
       → ⟨ env5 p A B x y ⊨ appC G (suc (suc (suc zero))) (suc zero) ⟩♯
       ≡ Holds G A x
    b1 p A B x y = cong ⟨_⟩♯
      (appC-adequate G (suc (suc (suc zero))) (suc zero) (env5 p A B x y))
```

```agda
    b2 : (p A B x y : S)
       → ⟨ env5 p A B x y ⊨ appC G (suc (suc zero)) zero ⟩♯ ≡ Holds G B y
    b2 p A B x y = cong ⟨_⟩♯
      (appC-adequate G (suc (suc zero)) zero (env5 p A B x y))
```

```agda
  private
    opaque
      φR : Formula S 3
      φR = (var (suc zero) ∈̇ con P) ∧̇ ((var zero ∈̇ con P) ∧̇ ∃̇ (∃̇
        (appC G (suc (suc (suc zero))) (suc zero)
```

```agda
          ∧̇ (appC G (suc (suc zero)) zero ∧̇ (var (suc zero) ∈̇ var zero)))))
```

```agda
      read : (a b p : S) → ⟨ (b ∷ a ∷ p ∷ []) ⊨ φR ⟩♯ → Read a b
      read a b p (ma , mb , h) = bind♯ h
        (λ { (x , hx) → map♯ (λ { (y , ha , hb , hxy) → x , y , ma , mb
          , transport (b1 p a b x y) ha , transport (b2 p a b x y) hb , hxy }) hx })
```

```agda
      fill : (a b p : S) → Read a b → ⟨ (b ∷ a ∷ p ∷ []) ⊨ φR ⟩♯
      fill a b p = rec♯ (((b ∷ a ∷ p ∷ []) ⊨ φR) .fst) (((b ∷ a ∷ p ∷ []) ⊨ φR) .snd)
        (λ { (x , y , ma , mb , ha , hb , hxy) → ma , mb , ∣ x , ∣ y
          , transport (sym (b1 p a b x y)) ha
          , transport (sym (b2 p a b x y)) hb , hxy ∣♯ ∣♯ })
```

```agda
    module Pullback = Relation P P φR Readₚ read fill
```

```agda
  R : S
  R = Pullback.rel
```

```agda
  R-out : (a b : S) → Holds R a b → Read a b
  R-out = Pullback.pair-out
```

```agda
  R-in : (a b x y : S) → a .fst ∈ᵗ P .fst → b .fst ∈ᵗ P .fst
       → Holds G a x → Holds G b y → x .fst ∈ᵗ y .fst → Holds R a b
  R-in a b x y ma mb ha hb hxy = Pullback.into a b ma mb ∣ x , y , ma , mb , ha , hb , hxy ∣♯
```

```agda
  Rsub : (a b : S) → Holds R a b
       → (a .fst ∈ᵗ P .fst) × (b .fst ∈ᵗ P .fst)
  Rsub a b h = rec♯ (((a .fst ∈ P .fst) ∧̃ (b .fst ∈ P .fst)) .fst)
    (((a .fst ∈ P .fst) ∧̃ (b .fst ∈ P .fst)) .snd)
    (λ { (_ , _ , ma , mb , _) → ma , mb })
```

```agda
    (R-out a b h)
```

```agda
  module OT = Code P R Rsub
    using ( Dom; Dom≡; toDom; up; up-mem; up-toDom; ↪; _≺_; ≺-in; ≺-out; module Conjuncts )
```

```agda
  opaque
    val : (x : S) → x .fst ∈ᵗ P .fst → Σ[ y ∶ S ] Holds G x y
    val x m = extract isSheafL (λ y → ((pr (x .fst) (y .fst)) ∈ G .fst) .fst)
      (λ y → ((pr (x .fst) (y .fst)) ∈ G .fst) .snd)
      (λ y y' h h' → L≡ (svG x y y' h h')) (valG x m)

    v : OT.Dom → S
    v b = (val (OT.up b) (OT.up-mem b)) .fst

    v-holds : (b : OT.Dom) → Holds G (OT.up b) (v b)
    v-holds b = (val (OT.up b) (OT.up-mem b)) .snd
```

```agda
  v∈δ : (b : OT.Dom) → (v b) .fst ∈ᵗ δ .fst
  v∈δ b = ranG (OT.up b) (v b) (v-holds b)
```

```agda
  ord-v : (b : OT.Dom) → IsOrd ((v b) .fst)
  ord-v b = mem-ord {A = δ .fst} ordδ ((v b) .fst) (v∈δ b)
```

```agda
  ≺-fwd : (a b : OT.Dom) → a OT.≺ b → (v a) .fst ∈ᵗ (v b) .fst
  ≺-fwd a b k = rec♯ (((v a) .fst ∈ (v b) .fst) .fst) (((v a) .fst ∈ (v b) .fst) .snd)
    (λ { (x , y , _ , _ , ha , hb , hxy) →
      subst2 (λ s t → s ∈ᵗ t)
        (svG (OT.up a) x (v a) ha (v-holds a))
```

```agda
        (svG (OT.up b) y (v b) hb (v-holds b)) hxy })
    (R-out (OT.up a) (OT.up b) (OT.≺-out a b k))
```

```agda
  ≺-bwd : (a b : OT.Dom) → (v a) .fst ∈ᵗ (v b) .fst → a OT.≺ b
  ≺-bwd a b h = OT.≺-in a b
    (R-in (OT.up a) (OT.up b) (v a) (v b)
      (OT.up-mem a) (OT.up-mem b) (v-holds a) (v-holds b) h)
```

`-- perf:` `wf`, `≺-trans` and `tri` are sealed, as in `Coll` of the cardinal square law, so that no consumer unfolds the well-founded transfer along `v`.

```agda
  private module WD = Sheafified OT._≺_ ℓ

  opaque
    wf : WD.WellFounded♯
    wf b = Sheafified.induction _∈ᵗ_ ℓ foundationV Z nZ step ((v b) .fst) b refl
      where
      Z : V♯ → hProp (ℓ-suc ℓ)
      Z u = ((b' : OT.Dom) → (v b') .fst ≡ u → WD.Acc♯ b')
          , isPropΠ λ _ → isPropΠ λ _ → WD.isPropAcc♯

      nZ : (u : V♯) → isNull ℓ (Z u)
      nZ u Q d g b' e = WD.nullAcc♯ b' Q d λ p → g p b' e

      step : (u : V♯) → ((w : V♯) → w ∈ᵗ u → ⟨ Z w ⟩) → ⟨ Z u ⟩
      step u ih b' e = WD.acc λ a k →
        ih ((v a) .fst) (subst (λ w → (v a) .fst ∈ᵗ w) e (≺-fwd a b' k)) a refl
```

```agda
  opaque
    ≺-trans : {a b c : OT.Dom} → a OT.≺ b → b OT.≺ c → a OT.≺ c
    ≺-trans {a} {b} {c} k k' = ≺-bwd a c
      (ordδ .snd ((v c) .fst) (v∈δ c) (≺-fwd a b k) (≺-fwd b c k'))
```

```agda
    tri : (a b : OT.Dom) → ∥ (a OT.≺ b) ⊎ ((a ≡ b) ⊎ (b OT.≺ a)) ∥♯[ ℓ ]
    tri a b = map♯ go (ord-tri ((v a) .fst) (ord-v a) ((v b) .fst) (ord-v b))
      where
      go : Tri ((v a) .fst) ((v b) .fst)
         → (a OT.≺ b) ⊎ ((a ≡ b) ⊎ (b OT.≺ a))
```

```agda
      go (inl h)       = inl (≺-bwd a b h)
      go (inr (inl e)) = inr (inl (OT.Dom≡
        (injG (v a) (OT.up a) (OT.up b) (v-holds a)
          (subst (λ w → pr (OT.↪ b) w ∈ᵗ G .fst) (sym e) (v-holds b)))))
      go (inr (inr h)) = inr (inr (≺-bwd b a h))
```

```agda
  module C = OT.Conjuncts wf ≺-trans
    using ( module Inj; col; col-ord; col-out; colTable; colTable-in
          ; colTable-pair; otL; otL-in; otL-out )
  module I = C.Inj tri using ( code; col-inj; module Inverse )
```

```agda
  power-into-ot : InjL P C.otL
  power-into-ot = ∣ C.colTable , I.code ∣♯
```

```agda
  ot-ord : IsOrd (C.otL .fst)
  ot-ord = tr , mem
    where
    mem : (x : V♯) → x ∈ᵗ C.otL .fst → isTransV x
    mem x h = rec♯ (isTransVₚ x) (nullIsTransV x)
```

```agda
      (λ { (b , e) → subst isTransV e (C.col-ord b .fst) })
      (C.otL-out x h)
```

```agda
    tr : isTransV (C.otL .fst)
    tr {x} {y} y∈x x∈ot =
      rec♯ ((y ∈ C.otL .fst) .fst) ((y ∈ C.otL .fst) .snd) outer (C.otL-out x x∈ot)
      where
      outer : Σ[ b ∶ OT.Dom ] (C.col b ≡ x) → y ∈ᵗ C.otL .fst
```

```agda
      outer (b , e) = rec♯ ((y ∈ C.otL .fst) .fst) ((y ∈ C.otL .fst) .snd) inner
        (C.col-out b y (subst (λ w → y ∈ᵗ w) (sym e) y∈x))
        where
        inner : Σ[ r ∶ OT.Dom ] ((r OT.≺ b) × (C.col r ≡ y))
              → y ∈ᵗ C.otL .fst
```

```agda
        inner (r , _ , e2) =
          subst (λ w → w ∈ᵗ C.otL .fst) e2 (C.otL-in r)
```

`-- perf:` `fib` extracts the preimage through `extract⟪⟫`, which is sealed, so the inverse never meets the glued element.

```agda
  fib : (w : S) → w .fst ∈ᵗ C.otL .fst → Σ[ b ∶ OT.Dom ] (C.col b ≡ w .fst)
  fib w h = extract⟪⟫ (P .fst) Φ nΦ uΦ (C.otL-out (w .fst) h)
    where
    Φ : OT.Dom → hProp (ℓ-suc ℓ)
    Φ b = (C.col b ≡ w .fst) , trunc (C.col b) (w .fst)

    nΦ : (b : OT.Dom) → isNull ℓ (Φ b)
    nΦ b Q d g = sep Q d (C.col b) (w .fst) g

    uΦ : (b b' : OT.Dom) → ⟨ Φ b ⟩ → ⟨ Φ b' ⟩ → b ≡ b'
    uΦ b b' e e' = I.col-inj b b' (e ∙ sym e')
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Back where
```
</summary>
<div class="submodule-fold-content">

```agda
    open I.Inverse C.otL P fib (λ w mw → OT.up-mem (fib w mw .fst)) public
      using ( fn; graph; at; only; M; inj; injL ) renaming ( SourceMem to Mem )
```

</div>
</details>

```agda
  result : InjL δ P
  result = bind♯ (ord-tri (C.otL .fst) ot-ord (δ .fst) ordδ) go
    where
    from-sub : ((z : V♯) → z ∈ᵗ δ .fst → z ∈ᵗ C.otL .fst)
             → InjL δ P
```

```agda
    from-sub sub =
      injl-trans δ C.otL P (inclusion-coded δ C.otL sub) Back.injL
```

```agda
    go : Tri (C.otL .fst) (δ .fst) → InjL δ P
    go (inl ot∈δ)       = ⊥₀-rec (Cantor.no-inj zf κ
      (injl-trans P C.otL κ power-into-ot
        (below-succ-injects κ δ sc C.otL ot-ord ot∈δ)))
    go (inr (inl e))    =
```

```agda
      from-sub (λ z h → subst (λ w → z ∈ᵗ w) (sym e) h)
    go (inr (inr δ∈ot)) =
      from-sub (λ z h → ot-ord .fst h δ∈ot)
```

</div>
</details>

```agda
succ-into-power : (zf : ModelL.isZFModel) → SuccIntoPower zf
succ-into-power zf κ δ κ∉ω sc pis =
  bind♯ pis (λ { (G , code) → Build.result zf κ δ sc G code })
```
