```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Soundness and completeness of the closed code domain
<!--zh-->
# 封闭码定义域的可靠性与完备性
<!--ja-->
# 閉じた符号の定義域の健全性と完全性
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter proves that the description `codesAt`{.Agda} of the closed code domain is adequate in both directions. Sets satisfying its shape half have members that decode to formula keys (`CodesSound`{.Agda}), the key of every formula over the alphabet belongs to any set satisfying its closure half (`CodesComplete`{.Agda}), and the set `AllCodes`{.Agda} satisfies `codesAt`{.Agda} (`CodesHolds`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明描述封闭公式码定义域的 `codesAt`{.Agda} 在两个方向上都是充分的。满足其形状部分的集合，其成员都能解码为公式的键 (`CodesSound`{.Agda})；以该字母表为常元的每条公式的键都属于任何满足其封闭部分的集合 (`CodesComplete`{.Agda})；集合 `AllCodes`{.Agda} 则满足 `codesAt`{.Agda}(`CodesHolds`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、閉じた符号の定義域を記述する `codesAt`{.Agda} が両方向で妥当であることを証明する。その形の部分を満たす集合の要素は論理式の鍵へ復号される (`CodesSound`{.Agda})。そのアルファベット上のすべての論理式の鍵は、閉包の部分を満たす任意の集合に属する (`CodesComplete`{.Agda})。そして集合 `AllCodes`{.Agda} は `codesAt`{.Agda} を満たす (`CodesHolds`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.CodeDomainAdequacy {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯⁺; ⟨_⟩♯; ∥_∥♯[_]; isNull; null∥∥♯; squash♯; ∣_∣♯; map♯; bind♯; null⊥
        ; module Connectives; recΩ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; Term; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∃̇∈; ∀̇∈ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; trunc; sep; _∈_; 𝒮ᵥ )
open import V.Presentation {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ⟪_⟫; ∈-asFiber )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( #_; sucV )
open import V.Coding {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( pr; pr-inj; #-inj′; #mono )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; isL; isL-trans )
open import L.Coding.Environment {ℓ} Ω♯⁺r using ( env )
open import L.Coding.EnvironmentSet {ℓ} Ω♯⁺r using ( envSet )
open import L.Axioms.Numerals {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( numeralL-fst; sucʟ; sucʟ-fst )
open import L.Coding.Model {ℓ} Ω♯⁺r using ( appAt; appAt-adequate; container )
open import L.Coding.Expressions {ℓ} Ω♯⁺r using
  ( sucAtL; tagAtL-adequate; i0; i1; i2; i3; i4; i5; i6; i7; i8; sh )
import L.Coding.Expressions {ℓ} Ω♯⁺r as CodingExpressions
open import L.Coding.Quantification {ℓ} Ω♯⁺r using
  ( pr-out; pr-in; down; fstS; sndS; suc-out; suc-in; sndEx; sndAll; bothEx; sndEx-out; sndAll-in; bothEx-out; bothAll-in; fillSnd; fillBoth; useSnd; useBoth; f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; bigOr-in; bigOr-out )
open import L.Coding.EnvironmentTower {ℓ} Ω♯⁺r using ( module Tower; nn )
open import L.Coding.CodeDomain {ℓ} Ω♯⁺r using
  ( isTm; keyUp; keyExpr; atomKeyExpr; bndKeyExpr
  ; unKey; binKey; atomKey; bndKey
  ; Tags; shN; module Shape; shapeAt; module Close; closeAt; codesAt )
open import L.Coding.CodeAlphabet {ℓ} Ω♯⁺r using ( module Alphabet )
open import L.Coding.Closure {ℓ} Ω♯⁺r using ( closedAt; binSameClosed-in; unSuccClosed-in; binSuccClosed-in )
open import L.Coding.CodeShape {ℓ} Ω♯⁺r using
  ( shapedAt; shaped-in; ShapeWit; BinWit; bothTm; fstTm; noneB; isTmAt )
open import L.Coding.CodeSet {ℓ} Ω♯⁺r using
  ( AllCodes; AllCodes-out; key∈AllCodes; keyS; codeS; witnessAt-out )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ∈#-elim )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
module E = CodingExpressions.PairExpression
open import Cubical.Data.FinData.Properties using ( toℕ<n; fromℕ'; toFromId' )
open ZFStructure 𝒮ʟ using ( S )
open Connectives {ℓ} using ( _∧̃_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
IsTmV : V♯ → V♯ → V♯ → Type (ℓ-suc ℓ)
IsTmV Wv t ar = ∥ (Σ[ x ∶ V♯ ] ((t ≡ pr (# 0) x) × (x ∈ᵗ Wv)))
                ⊎ (Σ[ i ∶ V♯ ] ((t ≡ pr (# 1) i) × (i ∈ᵗ ar))) ∥♯[ ℓ ]
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module CodesSem (Wv Cv : V♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  AtomP BinP ConP QuP BqP : V♯ → V♯ → Type (ℓ-suc ℓ)
  AtomP ar r = ∥ Σ[ t ∶ V♯ ] Σ[ u ∶ V♯ ] ((r ≡ pr t u) × (IsTmV Wv t ar × IsTmV Wv u ar)) ∥♯[ ℓ ]
  BinP ar r = ∥ Σ[ a ∶ V♯ ] Σ[ b ∶ V♯ ] ((r ≡ pr a b) × ((pr ar a ∈ᵗ Cv) × (pr ar b ∈ᵗ Cv))) ∥♯[ ℓ ]
  ConP ar r = r ≡ # 0
```

```agda
  QuP ar r = pr (sucV ar) r ∈ᵗ Cv
  BqP ar r = ∥ Σ[ t ∶ V♯ ] Σ[ a ∶ V♯ ] ((r ≡ pr t a) × (IsTmV Wv t ar × (pr (sucV ar) a ∈ᵗ Cv))) ∥♯[ ℓ ]
```

```agda
  PayN : ℕ → V♯ → V♯ → Type (ℓ-suc ℓ)
  PayN 0 = AtomP
  PayN 1 = AtomP
  PayN 2 = BinP
  PayN 3 = BinP
```

```agda
  PayN 4 = BinP
  PayN 5 = ConP
  PayN 6 = QuP
  PayN 7 = QuP
  PayN 8 = BqP
```

```agda
  PayN 9 = BqP
  PayN (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) _ _ = ⊥*
```

```agda
  Key : V♯ → V♯ → Type (ℓ-suc ℓ)
  Key ar p = ∥ Σ[ k ∶ Fin 10 ] Σ[ r ∶ V♯ ] ((p ≡ pr (# (toℕ k)) r) × PayN (toℕ k) ar r) ∥♯[ ℓ ]
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {k : ℕ} (t ar w N0 N1 : Fin k) (δ : Vec S k)
  (q0 : (lookup N0 δ) .fst ≡ # 0) (q1 : (lookup N1 δ) .fst ≡ # 1) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Wv = (lookup w δ) .fst
```

```agda
  isTm-out : ⟨ δ ⊨ isTm t ar w N0 N1 ⟩♯ → IsTmV Wv ((lookup t δ) .fst) ((lookup ar δ) .fst)
  isTm-out h₀ = bind♯ h₀
    (λ { (inl h) → map♯
           (λ { (v , s , (e , v∈)) → inl (v .fst , (e ∙ cong (λ a → pr a (v .fst)) q0 , v∈)) })
           (sndEx-out t N0 (var i0 ∈̇ var (sh 2 w)) δ h)
```

```agda
       ; (inr h) → map♯
           (λ { (v , s , (e , v∈)) → inr (v .fst , (e ∙ cong (λ a → pr a (v .fst)) q1 , v∈)) })
           (sndEx-out t N1 (var i0 ∈̇ var (sh 2 ar)) δ h) })
```

```agda
  isTm-in : IsTmV Wv ((lookup t δ) .fst) ((lookup ar δ) .fst) → ⟨ δ ⊨ isTm t ar w N0 N1 ⟩♯
  isTm-in = recΩ (δ ⊨ isTm t ar w N0 N1)
    (λ { (inl (x , (e , x∈))) →
           ∣ inl (fillSnd t δ (lookup N0 δ) (down (lookup w δ) x x∈)
                    (e ∙ cong (λ a → pr a x) (sym q0)) (var i0 ∈̇ var (sh 2 w)) x∈ N0 refl) ∣♯
```

```agda
       ; (inr (i , (e , i∈))) →
           ∣ inr (fillSnd t δ (lookup N1 δ) (down (lookup ar δ) i i∈)
                    (e ∙ cong (λ a → pr a i) (sym q1)) (var i0 ∈̇ var (sh 2 ar)) i∈ N1 refl) ∣♯ })
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {k : ℕ} (C ar r : Fin k) (δ : Vec S k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  keyUp-out : ⟨ δ ⊨ keyUp C ar r ⟩♯ → pr (sucV ((lookup ar δ) .fst)) ((lookup r δ) .fst) ∈ᵗ (lookup C δ) .fst
  keyUp-out = recΩ (pr (sucV ((lookup ar δ) .fst)) ((lookup r δ) .fst) ∈ (lookup C δ) .fst)
    (λ { (c' , (c'∈ , h)) → recΩ (pr (sucV ((lookup ar δ) .fst)) ((lookup r δ) .fst) ∈ (lookup C δ) .fst)
      (λ { (s , (s∈ , h')) → recΩ (pr (sucV ((lookup ar δ) .fst)) ((lookup r δ) .fst) ∈ (lookup C δ) .fst)
```

```agda
        (λ { (ar' , (ar'∈ , (e , hs))) →
          subst (λ u → u ∈ᵗ (lookup C δ) .fst)
            (pr-out i2 i0 (sh 3 r) (ar' ∷ s ∷ c' ∷ δ) e
             ∙ cong (λ a → pr a ((lookup r δ) .fst)) (suc-out (sh 3 ar) i0 (ar' ∷ s ∷ c' ∷ δ) hs))
            c'∈ })
```

```agda
        h' })
      h })
```

```agda
  keyUp-in : pr (sucV ((lookup ar δ) .fst)) ((lookup r δ) .fst) ∈ᵗ (lookup C δ) .fst → ⟨ δ ⊨ keyUp C ar r ⟩♯
  keyUp-in h = ∣ c' , (h , ∣ c .fst , (c .snd .fst , ∣ ar' , (c .snd .snd .fst
    , ( pr-in i2 i0 (sh 3 r) (ar' ∷ c .fst ∷ c' ∷ δ) (sym (cong (λ a → pr a ((lookup r δ) .fst)) (sucʟ-fst (lookup ar δ))))
      , suc-in (sh 3 ar) i0 (ar' ∷ c .fst ∷ c' ∷ δ) (sucʟ-fst (lookup ar δ)) )) ∣♯) ∣♯) ∣♯
    where
```

```agda
    ar' : S
    ar' = sucʟ (lookup ar δ)
    c' : S
    c' = down (lookup C δ) (pr (sucV ((lookup ar δ) .fst)) ((lookup r δ) .fst)) h
    c = container c' ar' (lookup r δ) (cong (λ a → pr a ((lookup r δ) .fst)) (sym (sucʟ-fst (lookup ar δ))))
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {k : ℕ} (C ar N a : Fin k) (δ : Vec S k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup C δ) .fst
    A = (lookup ar δ) .fst
    Nv = (lookup N δ) .fst
```

```agda
  unKey-out : ⟨ δ ⊨ unKey C ar N a ⟩♯ → pr A (pr Nv ((lookup a δ) .fst)) ∈ᵗ Cv
  unKey-out = E.member-out (keyExpr ar N (E.slot a)) (var C) δ
```

```agda
  unKey-in : pr A (pr Nv ((lookup a δ) .fst)) ∈ᵗ Cv → ⟨ δ ⊨ unKey C ar N a ⟩♯
  unKey-in = E.member-in (keyExpr ar N (E.slot a)) (var C) δ
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {k : ℕ} (C ar N a b : Fin k) (δ : Vec S k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup C δ) .fst
    A = (lookup ar δ) .fst
    Nv = (lookup N δ) .fst
```

```agda
    P = pr ((lookup a δ) .fst) ((lookup b δ) .fst)
```

```agda
  binKey-out : ⟨ δ ⊨ binKey C ar N a b ⟩♯ → pr A (pr Nv P) ∈ᵗ Cv
  binKey-out = E.member-out (keyExpr ar N (E.pair (E.slot a) (E.slot b))) (var C) δ
```

```agda
  binKey-in : pr A (pr Nv P) ∈ᵗ Cv → ⟨ δ ⊨ binKey C ar N a b ⟩♯
  binKey-in = E.member-in (keyExpr ar N (E.pair (E.slot a) (E.slot b))) (var C) δ
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {k : ℕ} (C ar N Nx x Ny y : Fin k) (δ : Vec S k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup C δ) .fst
    A = (lookup ar δ) .fst
    Nv = (lookup N δ) .fst
```

```agda
    T = pr ((lookup Nx δ) .fst) ((lookup x δ) .fst)
    U = pr ((lookup Ny δ) .fst) ((lookup y δ) .fst)
```

```agda
  atomKey-out : ⟨ δ ⊨ atomKey C ar N Nx x Ny y ⟩♯ → pr A (pr Nv (pr T U)) ∈ᵗ Cv
  atomKey-out = E.member-out (atomKeyExpr ar N Nx x Ny y) (var C) δ
```

```agda
  atomKey-in : pr A (pr Nv (pr T U)) ∈ᵗ Cv → ⟨ δ ⊨ atomKey C ar N Nx x Ny y ⟩♯
  atomKey-in = E.member-in (atomKeyExpr ar N Nx x Ny y) (var C) δ
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {k : ℕ} (C ar N Nx x a : Fin k) (δ : Vec S k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup C δ) .fst
    A = (lookup ar δ) .fst
    Nv = (lookup N δ) .fst
```

```agda
    T = pr ((lookup Nx δ) .fst) ((lookup x δ) .fst)
    Av = (lookup a δ) .fst
```

```agda
  bndKey-out : ⟨ δ ⊨ bndKey C ar N Nx x a ⟩♯ → pr A (pr Nv (pr T Av)) ∈ᵗ Cv
  bndKey-out = E.member-out (bndKeyExpr ar N Nx x a) (var C) δ
```

```agda
  bndKey-in : pr A (pr Nv (pr T Av)) ∈ᵗ Cv → ⟨ δ ⊨ bndKey C ar N Nx x a ⟩♯
  bndKey-in = E.member-in (bndKeyExpr ar N Nx x a) (var C) δ
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PayRead {m : ℕ} (C w : Fin m) (N : Fin 10 → Fin m) (δ : Vec S (9 + m))
  (tg : Tags δ (shN 9 N)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup (sh 9 C) δ) .fst
    Wv = (lookup (sh 9 w) δ) .fst
```

```agda
    A = (lookup i5 δ) .fst
    R = (lookup i0 δ) .fst
    q0 = tg f0
    q1 = tg f1
    rS = lookup i0 δ
```

```agda
    module Sh = Shape C w N
  open CodesSem Wv Cv
```

```agda
  private
    tmBody : Formula S (12 + m)
    tmBody = isTm i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) ∧̇ isTm i0 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1))
    binBody : Formula S (12 + m)
    binBody = appAt (sh 12 C) i8 i1 ∧̇ appAt (sh 12 C) i8 i0
```

```agda
    bqBody : Formula S (12 + m)
    bqBody = isTm i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) ∧̇ keyUp (sh 12 C) i8 i0
```

```agda
  atom-out : ⟨ δ ⊨ Sh.atomPay ⟩♯ → AtomP A R
  atom-out h = map♯
    (λ { (t , u , s , (e , (ht , hu))) → t .fst , u .fst
       , ( e , ( isTm-out i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) (u ∷ t ∷ s ∷ δ) q0 q1 ht
               , isTm-out i0 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) (u ∷ t ∷ s ∷ δ) q0 q1 hu ) ) })
```

```agda
    (bothEx-out i0 tmBody δ h)
```

```agda
  atom-in : AtomP A R → ⟨ δ ⊨ Sh.atomPay ⟩♯
  atom-in = recΩ (δ ⊨ Sh.atomPay)
    (λ { (t , u , (e , (ht , hu))) →
      fillBoth i0 δ (fstS rS t u e) (sndS rS t u e) e tmBody
        ( isTm-in i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) (δ12 t u e) q0 q1 ht
```

```agda
        , isTm-in i0 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) (δ12 t u e) q0 q1 hu ) })
    where
    δ12 : (t u : V♯) (e : R ≡ pr t u) → Vec S (12 + m)
    δ12 t u e = sndS rS t u e ∷ fstS rS t u e ∷ container rS (fstS rS t u e) (sndS rS t u e) e .fst ∷ δ
```

```agda
  bin-out : ⟨ δ ⊨ Sh.binPay ⟩♯ → BinP A R
  bin-out h = map♯
    (λ { (a , b , s , (e , (ha , hb))) → a .fst , b .fst
       , ( e , ( subst ⟨_⟩♯ (appAt-adequate (sh 12 C) i8 i1 (b ∷ a ∷ s ∷ δ)) ha
               , subst ⟨_⟩♯ (appAt-adequate (sh 12 C) i8 i0 (b ∷ a ∷ s ∷ δ)) hb ) ) })
```

```agda
    (bothEx-out i0 binBody δ h)
```

```agda
  bin-in : BinP A R → ⟨ δ ⊨ Sh.binPay ⟩♯
  bin-in = recΩ (δ ⊨ Sh.binPay)
    (λ { (a , b , (e , (ha , hb))) →
      fillBoth i0 δ (fstS rS a b e) (sndS rS a b e) e binBody
        ( subst ⟨_⟩♯ (sym (appAt-adequate (sh 12 C) i8 i1 (δ12 a b e))) ha
```

```agda
        , subst ⟨_⟩♯ (sym (appAt-adequate (sh 12 C) i8 i0 (δ12 a b e))) hb ) })
    where
    δ12 : (a b : V♯) (e : R ≡ pr a b) → Vec S (12 + m)
    δ12 a b e = sndS rS a b e ∷ fstS rS a b e ∷ container rS (fstS rS a b e) (sndS rS a b e) e .fst ∷ δ
```

```agda
  con-out : ⟨ δ ⊨ Sh.conPay ⟩♯ → ConP A R
  con-out h = h ∙ q0
```

```agda
  con-in : ConP A R → ⟨ δ ⊨ Sh.conPay ⟩♯
  con-in h = h ∙ sym q0
```

```agda
  qu-out : ⟨ δ ⊨ Sh.quPay ⟩♯ → QuP A R
  qu-out = keyUp-out (sh 9 C) i5 i0 δ
```

```agda
  qu-in : QuP A R → ⟨ δ ⊨ Sh.quPay ⟩♯
  qu-in = keyUp-in (sh 9 C) i5 i0 δ
```

```agda
  bq-out : ⟨ δ ⊨ Sh.bqPay ⟩♯ → BqP A R
  bq-out h = map♯
    (λ { (t , a , s , (e , (ht , ha))) → t .fst , a .fst
       , ( e , ( isTm-out i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) (a ∷ t ∷ s ∷ δ) q0 q1 ht
               , keyUp-out (sh 12 C) i8 i0 (a ∷ t ∷ s ∷ δ) ha ) ) })
```

```agda
    (bothEx-out i0 bqBody δ h)
```

```agda
  bq-in : BqP A R → ⟨ δ ⊨ Sh.bqPay ⟩♯
  bq-in = recΩ (δ ⊨ Sh.bqPay)
    (λ { (t , a , (e , (ht , ha))) →
      fillBoth i0 δ (fstS rS t a e) (sndS rS t a e) e bqBody
        ( isTm-in i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) (δ12 t a e) q0 q1 ht
```

```agda
        , keyUp-in (sh 12 C) i8 i0 (δ12 t a e) ha ) })
    where
    δ12 : (t a : V♯) (e : R ≡ pr t a) → Vec S (12 + m)
    δ12 t a e = sndS rS t a e ∷ fstS rS t a e ∷ container rS (fstS rS t a e) (sndS rS t a e) e .fst ∷ δ
```

```agda
  payN-out : (k : ℕ) → ⟨ δ ⊨ Sh.payN k ⟩♯ → PayN k A R
  payN-out 0 = atom-out
  payN-out 1 = atom-out
  payN-out 2 = bin-out
  payN-out 3 = bin-out
```

```agda
  payN-out 4 = bin-out
  payN-out 5 = con-out
  payN-out 6 = qu-out
  payN-out 7 = qu-out
  payN-out 8 = bq-out
```

```agda
  payN-out 9 = bq-out
  payN-out (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) h = h
```

```agda
  payN-in : (k : ℕ) → PayN k A R → ⟨ δ ⊨ Sh.payN k ⟩♯
  payN-in 0 = atom-in
  payN-in 1 = atom-in
  payN-in 2 = bin-in
  payN-in 3 = bin-in
```

```agda
  payN-in 4 = bin-in
  payN-in 5 = con-in
  payN-in 6 = qu-in
  payN-in 7 = qu-in
  payN-in 8 = bq-in
```

```agda
  payN-in 9 = bq-in
  payN-in (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) h = h
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module TenRead {m : ℕ} (C w : Fin m) (N : Fin 10 → Fin m) (δ : Vec S (7 + m))
  (tg : Tags δ (shN 7 N)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup (sh 7 C) δ) .fst
    Wv = (lookup (sh 7 w) δ) .fst
```

```agda
    A = (lookup i3 δ) .fst
    P = (lookup i0 δ) .fst
    pS = lookup i0 δ
    module Sh = Shape C w N
  open CodesSem Wv Cv
```

```agda
  at-out : (j : Fin 10) → ⟨ δ ⊨ Sh.at j ⟩♯ → Key A P
  at-out j h = map♯
    (λ { (r , s , (e , hp)) → j , r .fst
       , ( e ∙ cong (λ a → pr a (r .fst)) (tg j)
         , PayRead.payN-out C w N (r ∷ s ∷ δ) tg (toℕ j) hp ) })
```

```agda
    (sndEx-out i0 (sh 7 (N j)) (Sh.pay j) δ h)
```

```agda
  at-in : (j : Fin 10) (r : V♯) (e : P ≡ pr (# (toℕ j)) r) → PayN (toℕ j) A r → ⟨ δ ⊨ Sh.at j ⟩♯
  at-in j r e pay =
    fillSnd i0 δ (lookup (sh 7 (N j)) δ) rS e' (Sh.pay j)
      (PayRead.payN-in C w N (rS ∷ container pS (lookup (sh 7 (N j)) δ) rS e' .fst ∷ δ) tg (toℕ j) pay)
      (sh 7 (N j)) refl
```

```agda
    where
    rS : S
    rS = sndS pS (# (toℕ j)) r e
    e' : P ≡ pr ((lookup (sh 7 (N j)) δ) .fst) (rS .fst)
    e' = e ∙ cong (λ a → pr a r) (sym (tg j))
```

```agda
  ten-out : ⟨ δ ⊨ Sh.ten ⟩♯ → Key A P
  ten-out h = bind♯ (bigOr-out δ 9 Sh.at h) (λ { (j , hj) → at-out j hj })
```

```agda
  ten-in : Key A P → ⟨ δ ⊨ Sh.ten ⟩♯
  ten-in = recΩ (δ ⊨ Sh.ten)
    (λ { (j , r , (e , pay)) → bigOr-in δ 9 Sh.at j (at-in j r e pay) })
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module ShapeRead {m : ℕ} (C w E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup C γ) .fst
    Wv = (lookup w γ) .fst
    Ev = (lookup E γ) .fst
```

```agda
    module Sh = Shape C w N
    inner : Formula S (5 + m)
    inner = sndEx i4 i1 Sh.ten
  open CodesSem Wv Cv
```

```agda
  Shaped : V♯ → Type (ℓ-suc ℓ)
  Shaped c = ∥ Σ[ ar ∶ V♯ ] Σ[ F ∶ V♯ ] Σ[ p ∶ V♯ ]
               ((pr ar F ∈ᵗ Ev) × ((c ≡ pr ar p) × Key ar p)) ∥♯[ ℓ ]
```

```agda
  shape-out : ⟨ γ ⊨ shapeAt C w E N ⟩♯ → (c : S) → c .fst ∈ᵗ Cv → Shaped (c .fst)
  shape-out h c c∈ = bind♯ (h c c∈)
    (λ { (q , (q∈ , hb)) → bind♯ (bothEx-out i0 inner (q ∷ c ∷ γ) hb)
      (λ { (ar , F , s , (eq , hs)) → map♯
        (λ { (p , s' , (ec , ht)) →
```

```agda
          ar .fst , F .fst , p .fst
          , ( subst (λ u → u ∈ᵗ Ev) eq q∈
            , ( ec , TenRead.ten-out C w N (p ∷ s' ∷ F ∷ ar ∷ s ∷ q ∷ c ∷ γ) tg ht ) ) })
        (sndEx-out i4 i1 Sh.ten (F ∷ ar ∷ s ∷ q ∷ c ∷ γ) hs) }) })
```

```agda
  shape-in : ((c : S) → c .fst ∈ᵗ Cv → Shaped (c .fst)) → ⟨ γ ⊨ shapeAt C w E N ⟩♯
  shape-in k c c∈ = recΩ ((c ∷ γ) ⊨ ∃̇∈ (var (sh 1 E)) (bothEx i0 inner))
    (λ { (ar , F , p , (q∈ , (ec , key))) →
      let qS = down (lookup E γ) (pr ar F) q∈
          arS = fstS qS ar F refl
```

```agda
          FS = sndS qS ar F refl
          δ2 = qS ∷ c ∷ γ
          cq = container qS arS FS refl
          δ5 = FS ∷ arS ∷ cq .fst ∷ δ2
          pS = sndS c ar p ec
```

```agda
          cp = container c arS pS ec
          δ7 = pS ∷ cp .fst ∷ δ5
      in ∣ qS , ( q∈ , fillBoth i0 δ2 arS FS refl inner
            (fillSnd i4 δ5 arS pS ec Sh.ten
              (TenRead.ten-in C w N δ7 tg key) i1 refl) ) ∣♯ })
```

```agda
    (k c c∈)
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module CloseRead {m : ℕ} (C w : Fin m) (N : Fin 10 → Fin m) (δ : Vec S (4 + m)) (tg : Tags δ (shN 4 N)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Cv = (lookup (sh 4 C) δ) .fst
    A = (lookup i1 δ) .fst
    arS = lookup i1 δ
```

```agda
    module Cl = Close C w N
```

```agda
  atomClose-out : (k Nx Ny : Fin 10) (X : Fin (4 + m)) (Y : Fin (5 + m))
                → ⟨ δ ⊨ Cl.atomClose k Nx Ny X Y ⟩♯
                → (x y : S) → x .fst ∈ᵗ (lookup X δ) .fst → y .fst ∈ᵗ (lookup Y (x ∷ δ)) .fst
                → pr A (pr (# (toℕ k)) (pr (pr (# (toℕ Nx)) (x .fst)) (pr (# (toℕ Ny)) (y .fst)))) ∈ᵗ Cv
  atomClose-out k Nx Ny X Y h x y x∈ y∈ =
```

```agda
    subst (λ u → u ∈ᵗ Cv)
      (cong (pr A) (cong₂ pr (tg k) (cong₂ pr (cong (λ a → pr a (x .fst)) (tg Nx)) (cong (λ a → pr a (y .fst)) (tg Ny)))))
      (atomKey-out (sh 6 C) i3 (sh 6 (N k)) (sh 6 (N Nx)) i1 (sh 6 (N Ny)) i0 (y ∷ x ∷ δ) (h x x∈ y y∈))
```

```agda
  atomClose-in : (k Nx Ny : Fin 10) (X : Fin (4 + m)) (Y : Fin (5 + m))
               → ((x y : S) → x .fst ∈ᵗ (lookup X δ) .fst → y .fst ∈ᵗ (lookup Y (x ∷ δ)) .fst
                  → pr A (pr (# (toℕ k)) (pr (pr (# (toℕ Nx)) (x .fst)) (pr (# (toℕ Ny)) (y .fst)))) ∈ᵗ Cv)
               → ⟨ δ ⊨ Cl.atomClose k Nx Ny X Y ⟩♯
  atomClose-in k Nx Ny X Y g x x∈ y y∈ =
```

```agda
    atomKey-in (sh 6 C) i3 (sh 6 (N k)) (sh 6 (N Nx)) i1 (sh 6 (N Ny)) i0 (y ∷ x ∷ δ)
      (subst (λ u → u ∈ᵗ Cv)
        (sym (cong (pr A) (cong₂ pr (tg k) (cong₂ pr (cong (λ a → pr a (x .fst)) (tg Nx)) (cong (λ a → pr a (y .fst)) (tg Ny))))))
        (g x y x∈ y∈))
```

```agda
  binClose-out : (k : Fin 10) → ⟨ δ ⊨ Cl.binClose k ⟩♯
               → (c₁ c₂ a b : S) → c₁ .fst ∈ᵗ Cv → c₂ .fst ∈ᵗ Cv
               → c₁ .fst ≡ pr A (a .fst) → c₂ .fst ≡ pr A (b .fst)
               → pr A (pr (# (toℕ k)) (pr (a .fst) (b .fst))) ∈ᵗ Cv
  binClose-out k h c₁ c₂ a b c₁∈ c₂∈ e₁ e₂ =
```

```agda
    subst (λ u → u ∈ᵗ Cv) (cong (pr A) (cong (λ v → pr v (pr (a .fst) (b .fst))) (tg k)))
      (binKey-out (sh 10 C) i7 (sh 10 (N k)) i3 i0 δ10
        (useSnd i0 δ8 arS b e₂ (binKey (sh 10 C) i7 (sh 10 (N k)) i3 i0) i5 refl
          (useSnd i0 (c₁ ∷ δ) arS a e₁ inner i2 refl (h c₁ c₁∈) c₂ c₂∈)))
    where
```

```agda
    inner : Formula S (7 + m)
    inner = ∀̇∈ (var (sh 7 C)) (sndAll i0 i5 (binKey (sh 10 C) i7 (sh 10 (N k)) i3 i0))
    δ7 : Vec S (7 + m)
    δ7 = a ∷ container c₁ arS a e₁ .fst ∷ c₁ ∷ δ
    δ8 : Vec S (8 + m)
```

```agda
    δ8 = c₂ ∷ δ7
    δ10 : Vec S (10 + m)
    δ10 = b ∷ container c₂ arS b e₂ .fst ∷ δ8
```

```agda
  binClose-in : (k : Fin 10)
              → ((c₁ c₂ a b : S) → c₁ .fst ∈ᵗ Cv → c₂ .fst ∈ᵗ Cv
                 → c₁ .fst ≡ pr A (a .fst) → c₂ .fst ≡ pr A (b .fst)
                 → pr A (pr (# (toℕ k)) (pr (a .fst) (b .fst))) ∈ᵗ Cv)
              → ⟨ δ ⊨ Cl.binClose k ⟩♯
```

```agda
  binClose-in k g c₁ c₁∈ = sndAll-in i0 i2 (∀̇∈ (var (sh 7 C)) (sndAll i0 i5 (binKey (sh 10 C) i7 (sh 10 (N k)) i3 i0))) (c₁ ∷ δ) (λ a s s∈ a∈ e₁ c₂ c₂∈ →
    sndAll-in i0 i5 (binKey (sh 10 C) i7 (sh 10 (N k)) i3 i0) (c₂ ∷ a ∷ s ∷ c₁ ∷ δ) (λ b s' s'∈ b∈ e₂ →
      binKey-in (sh 10 C) i7 (sh 10 (N k)) i3 i0 (b ∷ s' ∷ c₂ ∷ a ∷ s ∷ c₁ ∷ δ)
        (subst (λ u → u ∈ᵗ Cv) (sym (cong (pr A) (cong (λ v → pr v (pr (a .fst) (b .fst))) (tg k))))
          (g c₁ c₂ a b c₁∈ c₂∈ e₁ e₂))))
```

```agda
  conClose-out : (k : Fin 10) → ⟨ δ ⊨ Cl.conClose k ⟩♯ → pr A (pr (# (toℕ k)) (# 0)) ∈ᵗ Cv
  conClose-out k h =
    subst (λ u → u ∈ᵗ Cv) (cong (pr A) (cong₂ pr (tg k) (tg f0)))
      (unKey-out (sh 4 C) i1 (sh 4 (N k)) (sh 4 (N f0)) δ h)
```

```agda
  conClose-in : (k : Fin 10) → pr A (pr (# (toℕ k)) (# 0)) ∈ᵗ Cv → ⟨ δ ⊨ Cl.conClose k ⟩♯
  conClose-in k h =
    unKey-in (sh 4 C) i1 (sh 4 (N k)) (sh 4 (N f0)) δ
      (subst (λ u → u ∈ᵗ Cv) (sym (cong (pr A) (cong₂ pr (tg k) (tg f0)))) h)
```

```agda
  quClose-out : (k : Fin 10) → ⟨ δ ⊨ Cl.quClose k ⟩♯
              → (c₁ ar' a : S) → c₁ .fst ∈ᵗ Cv → c₁ .fst ≡ pr (ar' .fst) (a .fst) → ar' .fst ≡ sucV A
              → pr A (pr (# (toℕ k)) (a .fst)) ∈ᵗ Cv
  quClose-out k h c₁ ar' a c₁∈ e₁ es =
    subst (λ u → u ∈ᵗ Cv) (cong (pr A) (cong (λ v → pr v (a .fst)) (tg k)))
```

```agda
      (unKey-out (sh 8 C) i5 (sh 8 (N k)) i0 δ8
        (useBoth i0 (c₁ ∷ δ) ar' a e₁ (sucAtL i5 i1 ⇒̇ unKey (sh 8 C) i5 (sh 8 (N k)) i0) (h c₁ c₁∈)
          (suc-in i5 i1 δ8 es)))
    where
    δ8 : Vec S (8 + m)
```

```agda
    δ8 = a ∷ ar' ∷ container c₁ ar' a e₁ .fst ∷ c₁ ∷ δ
```

```agda
  quClose-in : (k : Fin 10)
             → ((c₁ ar' a : S) → c₁ .fst ∈ᵗ Cv → c₁ .fst ≡ pr (ar' .fst) (a .fst) → ar' .fst ≡ sucV A
                → pr A (pr (# (toℕ k)) (a .fst)) ∈ᵗ Cv)
             → ⟨ δ ⊨ Cl.quClose k ⟩♯
  quClose-in k g c₁ c₁∈ = bothAll-in i0 (sucAtL i5 i1 ⇒̇ unKey (sh 8 C) i5 (sh 8 (N k)) i0) (c₁ ∷ δ) (λ ar' a s s∈ ar'∈ a∈ e₁ hs →
```

```agda
    unKey-in (sh 8 C) i5 (sh 8 (N k)) i0 (a ∷ ar' ∷ s ∷ c₁ ∷ δ)
      (subst (λ u → u ∈ᵗ Cv) (sym (cong (pr A) (cong (λ v → pr v (a .fst)) (tg k))))
        (g c₁ ar' a c₁∈ e₁ (suc-out i5 i1 (a ∷ ar' ∷ s ∷ c₁ ∷ δ) hs))))
```

```agda
  bqClose-out : (k Nx : Fin 10) (X : Fin (8 + m)) → ⟨ δ ⊨ Cl.bqClose k Nx X ⟩♯
              → (c₁ ar' a : S) → c₁ .fst ∈ᵗ Cv → (e₁ : c₁ .fst ≡ pr (ar' .fst) (a .fst)) → ar' .fst ≡ sucV A
              → (x : S) → x .fst ∈ᵗ (lookup X (a ∷ ar' ∷ container c₁ ar' a e₁ .fst ∷ c₁ ∷ δ)) .fst
              → pr A (pr (# (toℕ k)) (pr (pr (# (toℕ Nx)) (x .fst)) (a .fst))) ∈ᵗ Cv
  bqClose-out k Nx X h c₁ ar' a c₁∈ e₁ es x x∈ =
```

```agda
    subst (λ u → u ∈ᵗ Cv)
      (cong (pr A) (cong₂ pr (tg k) (cong (λ v → pr v (a .fst)) (cong (λ v → pr v (x .fst)) (tg Nx)))))
      (bndKey-out (sh 9 C) i6 (sh 9 (N k)) (sh 9 (N Nx)) i0 i1 (x ∷ δ8)
        (useBoth i0 (c₁ ∷ δ) ar' a e₁ (sucAtL i5 i1 ⇒̇ ∀̇∈ (var X) (bndKey (sh 9 C) i6 (sh 9 (N k)) (sh 9 (N Nx)) i0 i1))
          (h c₁ c₁∈) (suc-in i5 i1 δ8 es) x x∈))
```

```agda
    where
    δ8 : Vec S (8 + m)
    δ8 = a ∷ ar' ∷ container c₁ ar' a e₁ .fst ∷ c₁ ∷ δ
```

```agda
  bqClose-in : (k Nx : Fin 10) (X : Fin (8 + m))
             → ((c₁ ar' a s : S) → c₁ .fst ∈ᵗ Cv → c₁ .fst ≡ pr (ar' .fst) (a .fst) → ar' .fst ≡ sucV A
                → (x : S) → x .fst ∈ᵗ (lookup X (a ∷ ar' ∷ s ∷ c₁ ∷ δ)) .fst
                → pr A (pr (# (toℕ k)) (pr (pr (# (toℕ Nx)) (x .fst)) (a .fst))) ∈ᵗ Cv)
             → ⟨ δ ⊨ Cl.bqClose k Nx X ⟩♯
```

```agda
  bqClose-in k Nx X g c₁ c₁∈ = bothAll-in i0 (sucAtL i5 i1 ⇒̇ ∀̇∈ (var X) (bndKey (sh 9 C) i6 (sh 9 (N k)) (sh 9 (N Nx)) i0 i1)) (c₁ ∷ δ) (λ ar' a s s∈ ar'∈ a∈ e₁ hs x x∈ →
    bndKey-in (sh 9 C) i6 (sh 9 (N k)) (sh 9 (N Nx)) i0 i1 (x ∷ a ∷ ar' ∷ s ∷ c₁ ∷ δ)
      (subst (λ u → u ∈ᵗ Cv)
        (sym (cong (pr A) (cong₂ pr (tg k) (cong (λ v → pr v (a .fst)) (cong (λ v → pr v (x .fst)) (tg Nx))))))
        (g c₁ ar' a s c₁∈ e₁ (suc-out i5 i1 (a ∷ ar' ∷ s ∷ c₁ ∷ δ) hs) x x∈)))
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (Wv Cv : V♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open CodesSem Wv Cv
```

```agda
  isPropPayN : (n : ℕ) (ar r : V♯) → isProp (PayN n ar r)
  isPropPayN 0 ar r = squash♯
  isPropPayN 1 ar r = squash♯
  isPropPayN 2 ar r = squash♯
  isPropPayN 3 ar r = squash♯
```

```agda
  isPropPayN 4 ar r = squash♯
  isPropPayN 5 ar r = trunc r (# 0)
  isPropPayN 6 ar r = (pr (sucV ar) r ∈ Cv) .fst .snd
  isPropPayN 7 ar r = (pr (sucV ar) r ∈ Cv) .fst .snd
  isPropPayN 8 ar r = squash♯
```

```agda
  isPropPayN 9 ar r = squash♯
  isPropPayN (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) ar r = isProp⊥*
```

```agda
  nullPayN : (n : ℕ) (ar r : V♯) → isNull ℓ (PayN n ar r , isPropPayN n ar r)
  nullPayN 0 ar r = null∥∥♯ _
  nullPayN 1 ar r = null∥∥♯ _
  nullPayN 2 ar r = null∥∥♯ _
  nullPayN 3 ar r = null∥∥♯ _
  nullPayN 4 ar r = null∥∥♯ _
```

```agda
  nullPayN 5 ar r = λ P d f → sep P d r (# 0) f
  nullPayN 6 ar r = (pr (sucV ar) r ∈ Cv) .snd
  nullPayN 7 ar r = (pr (sucV ar) r ∈ Cv) .snd
  nullPayN 8 ar r = null∥∥♯ _
  nullPayN 9 ar r = null∥∥♯ _
  nullPayN (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) ar r = null⊥ ℓ
```

```agda
  PayΩ : ℕ → V♯ → V♯ → Ω♯⁺ ℓ
  PayΩ n ar r = (PayN n ar r , isPropPayN n ar r) , nullPayN n ar r
```

```agda
  keyAt : (ar p : V♯) → Key ar p → (n : ℕ) (r : V♯) → p ≡ pr (# n) r → PayN n ar r
  keyAt ar p key n r e = recΩ (PayΩ n ar r)
    (λ { (k , r' , (e' , pay)) →
      let q = pr-inj (sym e ∙ e')
      in subst2 (λ j x → PayN j ar x) (sym (#-inj′ (q .fst))) (sym (q .snd)) pay })
```

```agda
    key
```

</div>
</details>

```agda
tmWit : ∀ {j} (ti Ni Ai : Fin j) (env : Vec S j)
      → IsTmV ((lookup Ai env) .fst) ((lookup ti env) .fst) ((lookup Ni env) .fst)
      → ⟨ env ⊨ isTmAt ti Ni Ai ⟩♯
tmWit ti Ni Ai env = recΩ (env ⊨ isTmAt ti Ni Ai)
  (λ { (inl (x , (e , x∈))) →
```

```agda
         ∣ inl ∣ down (lookup Ai env) x x∈
           , ( subst ⟨_⟩♯ (sym (tagAtL-adequate (suc ti) 0 zero (down (lookup Ai env) x x∈ ∷ env))) e
             , x∈ ) ∣♯ ∣♯
     ; (inr (i , (e , i∈))) →
         ∣ inr ∣ down (lookup Ni env) i i∈
```

```agda
           , ( subst ⟨_⟩♯ (sym (tagAtL-adequate (suc ti) 1 zero (down (lookup Ni env) i i∈ ∷ env))) e
             , i∈ ) ∣♯ ∣♯ })
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module CodesSound {m : ℕ} (C w E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N)
  (arity : (n F : S) → pr (n .fst) (F .fst) ∈ᵗ (lookup E γ) .fst → ∥ Σ[ k ∶ ℕ ] (n .fst ≡ # k) ∥♯[ ℓ ])
  (hs : ⟨ γ ⊨ shapeAt C w E N ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
```

```agda
    Cv = (lookup C γ) .fst
    CS = lookup C γ
    Wv = (lookup w γ) .fst
    module SR = ShapeRead C w E N γ tg
```

```agda
  open CodesSem Wv Cv
```

```agda
  private
```

```agda
    δ' : S → Vec S (2 + m)
    δ' c = CS ∷ c ∷ γ
```

```agda
    at : (c : S) → c .fst ∈ᵗ Cv → (n : ℕ) (ar r : V♯) → c .fst ≡ pr ar (pr (# n) r)
       → PayN n ar r
    at c c∈ n ar r e = recΩ (PayΩ Wv Cv n ar r)
      (λ { (ar' , F , p , (q∈ , (ec , key))) →
        let q = pr-inj (sym ec ∙ e)
```

```agda
        in subst (λ a → PayN n a r) (q .fst) (keyAt Wv Cv ar' p key n r (q .snd)) })
      (SR.shape-out hs c c∈)
```

```agda
    binAt : (k : ℕ) → PayN k ≡ BinP → (c ar a b : S) → c .fst ∈ᵗ Cv
          → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
          → (pr (ar .fst) (a .fst) ∈ᵗ Cv) × (pr (ar .fst) (b .fst) ∈ᵗ Cv)
    binAt k eq c ar a b c∈ e = recΩ ((pr (ar .fst) (a .fst) ∈ Cv) ∧̃ (pr (ar .fst) (b .fst) ∈ Cv))
      (λ { (a' , b' , (er , (ha , hb))) →
```

```agda
        let q = pr-inj er
        in subst (λ u → pr (ar .fst) u ∈ᵗ Cv) (sym (q .fst)) ha
         , subst (λ u → pr (ar .fst) u ∈ᵗ Cv) (sym (q .snd)) hb })
      (subst (λ P → P (ar .fst) (pr (a .fst) (b .fst))) eq (at c c∈ k (ar .fst) (pr (a .fst) (b .fst)) e))
```

```agda
    bqAt : (k : ℕ) → PayN k ≡ BqP → (c ar a b : S) → c .fst ∈ᵗ Cv
         → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
         → pr (sucV (ar .fst)) (b .fst) ∈ᵗ Cv
    bqAt k eq c ar a b c∈ e = recΩ (pr (sucV (ar .fst)) (b .fst) ∈ Cv)
      (λ { (t , a' , (er , (ht , ha))) →
```

```agda
        subst (λ u → pr (sucV (ar .fst)) u ∈ᵗ Cv) (sym (pr-inj er .snd)) ha })
      (subst (λ P → P (ar .fst) (pr (a .fst) (b .fst))) eq (at c c∈ k (ar .fst) (pr (a .fst) (b .fst)) e))
```

```agda
    hcl : (c : S) → ⟨ δ' c ⊨ closedAt zero ⟩♯
    hcl c =
        binSameClosed-in zero 2 (δ' c) (binAt 2 refl)
      , ( binSameClosed-in zero 3 (δ' c) (binAt 3 refl)
      , ( binSameClosed-in zero 4 (δ' c) (binAt 4 refl)
```

```agda
      , ( unSuccClosed-in zero 6 (δ' c) (λ c' ar a c'∈ e → at c' c'∈ 6 (ar .fst) (a .fst) e)
      , ( unSuccClosed-in zero 7 (δ' c) (λ c' ar a c'∈ e → at c' c'∈ 7 (ar .fst) (a .fst) e)
      , ( binSuccClosed-in zero 8 (δ' c) (bqAt 8 refl)
      ,   binSuccClosed-in zero 9 (δ' c) (bqAt 9 refl) )))))
```

```agda
    wit : (c c' : S) → c' .fst ∈ᵗ Cv → ∥ ShapeWit (sh 2 w) (δ' c) c' ∥♯[ ℓ ]
    wit c c' c'∈ = bind♯ (SR.shape-out hs c' c'∈)
      (λ { (ar , F , p , (q∈ , (ec , key))) → bind♯ key
        (λ { (k , r , (e' , pay)) →
          let qS = down (lookup E γ) (pr ar F) q∈
```

```agda
              arS = fstS qS ar F refl
              pS = sndS c' ar p ec
              rS = sndS pS (# (toℕ k)) r e'
              ek : c' .fst ≡ pr (arS .fst) (pr (# (toℕ k)) (rS .fst))
              ek = ec ∙ cong (pr ar) e'
```

```agda
          in fill k c' arS rS pay ek }) })
      where
      env4 : (c' arS b a : S) → Vec S (6 + m)
```

```agda
      env4 c' arS b a = b ∷ a ∷ arS ∷ c' ∷ δ' c
```

```agda
      pairWit : (k : ℕ) (rel : Formula S (4 + (2 + m))) (c' arS rS : S)
              → c' .fst ≡ pr (arS .fst) (pr (# k) (rS .fst))
              → (t u : V♯) → rS .fst ≡ pr t u
              → ((tS uS : S) → tS .fst ≡ t → uS .fst ≡ u → ⟨ env4 c' arS uS tS ⊨ rel ⟩♯)
              → BinWit k rel (δ' c) c'
```

```agda
      pairWit k rel c' arS rS ek t u er g =
        arS , (fstS rS t u er , (sndS rS t u er
        , ( ek ∙ cong (λ v → pr (arS .fst) (pr (# k) v)) er
          , g (fstS rS t u er) (sndS rS t u er) refl refl )))
```

```agda
      both : (c' arS : S) (t u : V♯) → IsTmV Wv t (arS .fst) → IsTmV Wv u (arS .fst)
           → (tS uS : S) → tS .fst ≡ t → uS .fst ≡ u → ⟨ env4 c' arS uS tS ⊨ bothTm (sh 2 w) ⟩♯
      both c' arS t u ht hu tS uS qt qu =
          tmWit (suc zero) (suc (suc zero)) (sh 4 (sh 2 w)) (env4 c' arS uS tS)
            (subst (λ x → IsTmV Wv x (arS .fst)) (sym qt) ht)
```

```agda
        , tmWit zero (suc (suc zero)) (sh 4 (sh 2 w)) (env4 c' arS uS tS)
            (subst (λ x → IsTmV Wv x (arS .fst)) (sym qu) hu)
```

```agda
      first : (c' arS : S) (t u : V♯) → IsTmV Wv t (arS .fst)
            → (tS uS : S) → tS .fst ≡ t → uS .fst ≡ u → ⟨ env4 c' arS uS tS ⊨ fstTm (sh 2 w) ⟩♯
      first c' arS t u ht tS uS qt qu =
        tmWit (suc zero) (suc (suc zero)) (sh 4 (sh 2 w)) (env4 c' arS uS tS)
          (subst (λ x → IsTmV Wv x (arS .fst)) (sym qt) ht)
```

```agda
      fill : (k : Fin 10) (c' arS rS : S) → PayN (toℕ k) (arS .fst) (rS .fst)
           → c' .fst ≡ pr (arS .fst) (pr (# (toℕ k)) (rS .fst))
           → ∥ ShapeWit (sh 2 w) (δ' c) c' ∥♯[ ℓ ]
      fill zero c' arS rS pay ek = map♯
        (λ { (t , u , (er , (ht , hu))) → inl (pairWit 0 (bothTm (sh 2 w)) c' arS rS ek t u er (both c' arS t u ht hu)) })
```

```agda
        pay
      fill (suc zero) c' arS rS pay ek = map♯
        (λ { (t , u , (er , (ht , hu))) → inr (inl (pairWit 1 (bothTm (sh 2 w)) c' arS rS ek t u er (both c' arS t u ht hu))) })
        pay
      fill (suc (suc zero)) c' arS rS pay ek = map♯
```

```agda
        (λ { (a , b , (er , _)) → inr (inr (inl (pairWit 2 noneB c' arS rS ek a b er (λ _ _ _ _ b → b)))) })
        pay
      fill (suc (suc (suc zero))) c' arS rS pay ek = map♯
        (λ { (a , b , (er , _)) → inr (inr (inr (inl (pairWit 3 noneB c' arS rS ek a b er (λ _ _ _ _ b → b))))) })
        pay
```

```agda
      fill (suc (suc (suc (suc zero)))) c' arS rS pay ek = map♯
        (λ { (a , b , (er , _)) → inr (inr (inr (inr (inl (pairWit 4 noneB c' arS rS ek a b er (λ _ _ _ _ b → b)))))) })
        pay
      fill (suc (suc (suc (suc (suc zero))))) c' arS rS pay ek =
        ∣ inr (inr (inr (inr (inr (inl (arS , (rS , (ek , pay ∙ sym (numeralL-fst 0))))))))) ∣♯
```

```agda
      fill (suc (suc (suc (suc (suc (suc zero)))))) c' arS rS pay ek =
        ∣ inr (inr (inr (inr (inr (inr (inl (arS , (rS , (ek , (λ b → b)))))))))) ∣♯
      fill (suc (suc (suc (suc (suc (suc (suc zero))))))) c' arS rS pay ek =
        ∣ inr (inr (inr (inr (inr (inr (inr (inl (arS , (rS , (ek , (λ b → b))))))))))) ∣♯
      fill (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) c' arS rS pay ek = map♯
```

```agda
        (λ { (t , a , (er , (ht , _))) → inr (inr (inr (inr (inr (inr (inr (inr (inl
          (pairWit 8 (fstTm (sh 2 w)) c' arS rS ek t a er (first c' arS t a ht)))))))))) })
        pay
      fill (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) c' arS rS pay ek = map♯
        (λ { (t , a , (er , (ht , _))) → inr (inr (inr (inr (inr (inr (inr (inr (inr
```

```agda
          (pairWit 9 (fstTm (sh 2 w)) c' arS rS ek t a er (first c' arS t a ht)))))))))) })
        pay
```

```agda
    hsh : (c : S) → ⟨ δ' c ⊨ shapedAt zero (sh 2 w) ⟩♯
    hsh c = shaped-in zero (sh 2 w) (δ' c) (wit c)
```

```agda
  closed : ⟨ γ ⊨ closedAt C ⟩♯
  closed =
      binSameClosed-in C 2 γ (binAt 2 refl)
    , ( binSameClosed-in C 3 γ (binAt 3 refl)
    , ( binSameClosed-in C 4 γ (binAt 4 refl)
```

```agda
    , ( unSuccClosed-in C 6 γ (λ c' ar a c'∈ e → at c' c'∈ 6 (ar .fst) (a .fst) e)
    , ( unSuccClosed-in C 7 γ (λ c' ar a c'∈ e → at c' c'∈ 7 (ar .fst) (a .fst) e)
    , ( binSuccClosed-in C 8 γ (bqAt 8 refl)
    ,   binSuccClosed-in C 9 γ (bqAt 9 refl) )))))
```

```agda
  key-out : (c : S) → c .fst ∈ᵗ Cv
          → ∥ Σ[ k ∶ ℕ ] Σ[ ψ ∶ Formula ⟪ W .fst ⟫ k ] (c .fst ≡ (keyS W ψ) .fst) ∥♯[ ℓ ]
  key-out c c∈ = bind♯ (SR.shape-out hs c c∈)
    (λ { (ar , F , p , (q∈ , (ec , key))) → bind♯
      (arity (fstS (down (lookup E γ) (pr ar F) q∈) ar F refl)
             (sndS (down (lookup E γ) (pr ar F) q∈) ar F refl) q∈)
      (λ { (k , qk) → map♯ (λ { (ψ , e) → k , ψ , e })
```

```agda
        (witnessAt-out W (suc w) zero (c ∷ γ) qw
          ∣ CS , (c∈ , (hcl c , hsh c)) ∣♯
          k (sndS c ar p ec) (ec ∙ cong (λ a → pr a p) qk)) }) })
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module CodesComplete {m : ℕ} (C w E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N)
  (arity∈ : (n : ℕ) → pr (# n) ((envSet W n) .fst) ∈ᵗ (lookup E γ) .fst)
  (hc : ⟨ γ ⊨ closeAt C w E N ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Alphabet W
```

```agda
  private
    Cv = (lookup C γ) .fst
```

```agda
    ι∈w : (q : Ab) → ι q ∈ᵗ (lookup w γ) .fst
    ι∈w q = subst (λ u → ι q ∈ᵗ u) (sym qw) (ι∈ q)
```

```agda
    ιS : Ab → S
    ιS q = down (lookup w γ) (ι q) (ι∈w q)
```

```agda
    qS : ℕ → S
    qS n = down (lookup E γ) (pr (# n) ((envSet W n) .fst)) (arity∈ n)
```

```agda
    δ4 : ℕ → Vec S (4 + m)
    δ4 n = envSet W n ∷ nn n ∷ container (qS n) (nn n) (envSet W n) refl .fst ∷ qS n ∷ γ
```

```agda
    frame : (n : ℕ) → ⟨ δ4 n ⊨ Close.all C w N ⟩♯
    frame n = useBoth i0 (qS n ∷ γ) (nn n) (envSet W n) refl (Close.all C w N) (hc (qS n) (arity∈ n))
```

```agda
    module CR (n : ℕ) = CloseRead C w N (δ4 n) tg
```

```agda
    var∈ : (n : ℕ) (i : Fin n) → # (toℕ i) ∈ᵗ # n
    var∈ n i = #mono (toℕ i) n (toℕ<n i)
```

```agda
  key-in : ∀ {n} (ψ : Formula Ab n) → (keyS W ψ) .fst ∈ᵗ Cv
  key-in {n} (con x ∈̇ con y) = CR.atomClose-out n f0 f0 f0 (sh 4 w) (sh 5 w) (frame n .fst) (ιS x) (ιS y) (ι∈w x) (ι∈w y)
  key-in {n} (con x ∈̇ var j) = CR.atomClose-out n f0 f0 f1 (sh 4 w) i2 (frame n .snd .fst) (ιS x) (nn (toℕ j)) (ι∈w x) (var∈ n j)
  key-in {n} (var i ∈̇ con y) = CR.atomClose-out n f0 f1 f0 i1 (sh 5 w) (frame n .snd .snd .fst) (nn (toℕ i)) (ιS y) (var∈ n i) (ι∈w y)
  key-in {n} (var i ∈̇ var j) = CR.atomClose-out n f0 f1 f1 i1 i2 (frame n .snd .snd .snd .fst) (nn (toℕ i)) (nn (toℕ j)) (var∈ n i) (var∈ n j)
```

```agda
  key-in {n} (con x ≐ con y) = CR.atomClose-out n f1 f0 f0 (sh 4 w) (sh 5 w) (frame n .snd .snd .snd .snd .fst) (ιS x) (ιS y) (ι∈w x) (ι∈w y)
  key-in {n} (con x ≐ var j) = CR.atomClose-out n f1 f0 f1 (sh 4 w) i2 (frame n .snd .snd .snd .snd .snd .fst) (ιS x) (nn (toℕ j)) (ι∈w x) (var∈ n j)
  key-in {n} (var i ≐ con y) = CR.atomClose-out n f1 f1 f0 i1 (sh 5 w) (frame n .snd .snd .snd .snd .snd .snd .fst) (nn (toℕ i)) (ιS y) (var∈ n i) (ι∈w y)
  key-in {n} (var i ≐ var j) = CR.atomClose-out n f1 f1 f1 i1 i2 (frame n .snd .snd .snd .snd .snd .snd .snd .fst) (nn (toℕ i)) (nn (toℕ j)) (var∈ n i) (var∈ n j)
  key-in {n} (a ∧̇ b) = CR.binClose-out n f2 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (keyS W b) (codeS W a) (codeS W b) (key-in a) (key-in b) refl refl
```

```agda
  key-in {n} (a ∨̇ b) = CR.binClose-out n f3 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (keyS W b) (codeS W a) (codeS W b) (key-in a) (key-in b) refl refl
  key-in {n} (a ⇒̇ b) = CR.binClose-out n f4 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (keyS W b) (codeS W a) (codeS W b) (key-in a) (key-in b) refl refl
  key-in {n} ⊥̇ = CR.conClose-out n f5 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst)
  key-in {n} (∃̇ a) = CR.quClose-out n f6 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (nn (suc n)) (codeS W a) (key-in a) refl refl
  key-in {n} (∀̇ a) = CR.quClose-out n f7 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (nn (suc n)) (codeS W a) (key-in a) refl refl
```

```agda
  key-in {n} (∀̇∈ (con x) a) =
    CR.bqClose-out n f8 f0 (sh 8 w) (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (nn (suc n)) (codeS W a) (key-in a) refl refl (ιS x) (ι∈w x)
  key-in {n} (∀̇∈ (var i) a) =
    CR.bqClose-out n f8 f1 i5 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (nn (suc n)) (codeS W a) (key-in a) refl refl (nn (toℕ i)) (var∈ n i)
  key-in {n} (∃̇∈ (con x) a) =
```

```agda
    CR.bqClose-out n f9 f0 (sh 8 w) (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .fst) (keyS W a) (nn (suc n)) (codeS W a) (key-in a) refl refl (ιS x) (ι∈w x)
  key-in {n} (∃̇∈ (var i) a) =
    CR.bqClose-out n f9 f1 i5 (frame n .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd .snd) (keyS W a) (nn (suc n)) (codeS W a) (key-in a) refl refl (nn (toℕ i)) (var∈ n i)
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module CodesHolds {m : ℕ} (C w E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (qC : (lookup C γ) .fst ≡ (AllCodes W) .fst)
  (qE : (lookup E γ) .fst ≡ (Tower.tower W) .fst) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Alphabet W
  private
```

```agda
    Cv = (lookup C γ) .fst
    Wv = (lookup w γ) .fst
    Ev = (lookup E γ) .fst
    open CodesSem Wv Cv
```

```agda
    tmV : ∀ {n} (Wv′ : V♯) → ((q : Ab) → ι q ∈ᵗ Wv′) → (t : Term Ab n) → IsTmV Wv′ (ct t) (# n)
    tmV Wv′ into (con q) = ∣ inl (ι q , (refl , into q)) ∣♯
    tmV {n} Wv′ into (var i) = ∣ inr (# (toℕ i) , (refl , #mono (toℕ i) n (toℕ<n i))) ∣♯
```

```agda
    ι∈w : (q : Ab) → ι q ∈ᵗ Wv
    ι∈w q = subst (λ u → ι q ∈ᵗ u) (sym qw) (ι∈ q)
```

```agda
    mem : ∀ {n} (ψ : Formula Ab n) → (keyS W ψ) .fst ∈ᵗ Cv
    mem ψ = subst (λ u → (keyS W ψ) .fst ∈ᵗ u) (sym qC) (key∈AllCodes W ψ)
```

```agda
    entry∈ : (n : ℕ) → pr (# n) ((envSet W n) .fst) ∈ᵗ Ev
    entry∈ n = subst (λ u → pr (# n) ((envSet W n) .fst) ∈ᵗ u) (sym qE) (Tower.tower-in′ W n)
```

```agda
    tm : ∀ {n} (t : Term Ab n) → IsTmV Wv (ct t) (# n)
    tm = tmV Wv ι∈w
```

```agda
    keyOf : ∀ {n} (ψ : Formula Ab n) → Key (# n) (cd ψ)
    keyOf (t ∈̇ u) = ∣ f0 , pr (ct t) (ct u) , (refl , ∣ ct t , ct u , (refl , (tm t , tm u)) ∣♯) ∣♯
    keyOf (t ≐ u) = ∣ f1 , pr (ct t) (ct u) , (refl , ∣ ct t , ct u , (refl , (tm t , tm u)) ∣♯) ∣♯
    keyOf (a ∧̇ b) = ∣ f2 , pr (cd a) (cd b) , (refl , ∣ cd a , cd b , (refl , (mem a , mem b)) ∣♯) ∣♯
    keyOf (a ∨̇ b) = ∣ f3 , pr (cd a) (cd b) , (refl , ∣ cd a , cd b , (refl , (mem a , mem b)) ∣♯) ∣♯
```

```agda
    keyOf (a ⇒̇ b) = ∣ f4 , pr (cd a) (cd b) , (refl , ∣ cd a , cd b , (refl , (mem a , mem b)) ∣♯) ∣♯
    keyOf ⊥̇ = ∣ f5 , # 0 , (refl , refl) ∣♯
    keyOf (∃̇ a) = ∣ f6 , cd a , (refl , mem a) ∣♯
    keyOf (∀̇ a) = ∣ f7 , cd a , (refl , mem a) ∣♯
    keyOf (∀̇∈ t a) = ∣ f8 , pr (ct t) (cd a) , (refl , ∣ ct t , cd a , (refl , (tm t , mem a)) ∣♯) ∣♯
```

```agda
    keyOf (∃̇∈ t a) = ∣ f9 , pr (ct t) (cd a) , (refl , ∣ ct t , cd a , (refl , (tm t , mem a)) ∣♯) ∣♯
```

```agda
    shape : ⟨ γ ⊨ shapeAt C w E N ⟩♯
    shape = ShapeRead.shape-in C w E N γ tg (λ c c∈ → map♯
      (λ { (n , ψ , e) → # n , (envSet W n) .fst , cd ψ , (entry∈ n , (e , keyOf ψ)) })
      (AllCodes-out W c (subst (λ u → c .fst ∈ᵗ u) qC c∈)))
```

```agda
    decodeAt : (c : S) → c .fst ∈ᵗ Cv → (n : ℕ) (z : V♯) → c .fst ≡ pr (# n) z
             → ∥ Σ[ ψ ∶ Formula Ab n ] (z ≡ cd ψ) ∥♯[ ℓ ]
    decodeAt c c∈ n z e = map♯
      (λ { (n₁ , ψ₁ , e₁) →
        let q = pr-inj (sym e₁ ∙ e)
```

```agda
            nq = #-inj′ (q .fst)
        in subst (Formula Ab) nq ψ₁ , (sym (q .snd) ∙ sym (cd-subst nq ψ₁)) })
      (AllCodes-out W c (subst (λ u → c .fst ∈ᵗ u) qC c∈))
```

```agda
    TmDec : ∀ {n} → Fin 10 → V♯ → Type (ℓ-suc ℓ)
    TmDec {n} Nx bound = (x : V♯) → x ∈ᵗ bound → ∥ Σ[ t ∶ Term Ab n ] (ct t ≡ pr (# (toℕ Nx)) x) ∥♯[ ℓ ]
```

```agda
    conDec : ∀ {n} → TmDec {n} f0 Wv
    conDec x x∈ = ∣ con (fib .fst) , cong (pr (# 0)) (fib .snd) ∣♯
      where
      fib : Σ[ q ∶ Ab ] (ι q ≡ x)
      fib = ∈-asFiber {z = x} {v = W .fst} (subst (λ u → x ∈ᵗ u) qw x∈)
```

```agda
    varDec : (n : ℕ) (A : V♯) → A ≡ # n → TmDec {n} f1 A
    varDec n A qa x x∈ = map♯
      (λ { (j , (p , ex)) → var (fromℕ' n j p) , cong (pr (# 1)) (cong #_ (toFromId' n j p) ∙ sym ex) })
      (∈#-elim n x (subst (λ u → x ∈ᵗ u) qa x∈))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
    module At (q : S) (q∈ : q .fst ∈ᵗ Ev) (ar F s : S) (n : ℕ) (qa : ar .fst ≡ # n) where
```
</summary>
<div class="submodule-fold-content">

```agda
      private
        δ4 : Vec S (4 + m)
        δ4 = F ∷ ar ∷ s ∷ q ∷ γ
        A = ar .fst
```

```agda
        module CR = CloseRead C w N δ4 tg
        module Cl = Close C w N
```

```agda
        in-key : ∀ {k} (ψ : Formula Ab k) (x : V♯) → x ≡ (keyS W ψ) .fst → x ∈ᵗ Cv
        in-key ψ x e = subst (λ u → u ∈ᵗ Cv) (sym e) (mem ψ)
```

```agda
        TmAt : (Nx : Fin 10) (x : V♯) → Type (ℓ-suc ℓ)
        TmAt Nx x = Σ[ t ∶ Term Ab n ] (ct t ≡ pr (# (toℕ Nx)) x)
```

```agda
        FoAt : (k : ℕ) (z : V♯) → Type (ℓ-suc ℓ)
        FoAt k z = Σ[ ψ ∶ Formula Ab k ] (z ≡ cd ψ)
```

```agda
        atomIn : (k Nx Ny : Fin 10) (X : Fin (4 + m)) (Y : Fin (5 + m))
               → (op : Term Ab n → Term Ab n → Formula Ab n)
               → ((t u : Term Ab n) → cd (op t u) ≡ pr (# (toℕ k)) (pr (ct t) (ct u)))
               → TmDec Nx ((lookup X δ4) .fst) → ((x : S) → TmDec Ny ((lookup Y (x ∷ δ4)) .fst))
               → ⟨ δ4 ⊨ Cl.atomClose k Nx Ny X Y ⟩♯
```

```agda
        atomIn k Nx Ny X Y op code dx dy = CR.atomClose-in k Nx Ny X Y (λ x y x∈ y∈ →
          let d1 : ∥ TmAt Nx (x .fst) ∥♯[ ℓ ]
              d1 = dx (x .fst) x∈
              d2 : ∥ TmAt Ny (y .fst) ∥♯[ ℓ ]
              d2 = dy x (y .fst) y∈
```

```agda
              G : V♯
              G = pr A (pr (# (toℕ k)) (pr (pr (# (toℕ Nx)) (x .fst)) (pr (# (toℕ Ny)) (y .fst))))
          in recΩ (G ∈ Cv)
            (λ { (t , et) → recΩ (G ∈ Cv)
              (λ { (u , eu) → in-key (op t u) G
```

```agda
                (cong₂ pr qa (cong (pr (# (toℕ k))) (cong₂ pr (sym et) (sym eu)) ∙ sym (code t u))) })
              d2 })
            d1)
```

```agda
        binIn : (k : Fin 10) (op : Formula Ab n → Formula Ab n → Formula Ab n)
              → ((a b : Formula Ab n) → cd (op a b) ≡ pr (# (toℕ k)) (pr (cd a) (cd b)))
              → ⟨ δ4 ⊨ Cl.binClose k ⟩♯
        binIn k op code = CR.binClose-in k (λ c₁ c₂ a b c₁∈ c₂∈ e₁ e₂ →
          let d1 : ∥ FoAt n (a .fst) ∥♯[ ℓ ]
```

```agda
              d1 = decodeAt c₁ c₁∈ n (a .fst) (e₁ ∙ cong (λ v → pr v (a .fst)) qa)
              d2 : ∥ FoAt n (b .fst) ∥♯[ ℓ ]
              d2 = decodeAt c₂ c₂∈ n (b .fst) (e₂ ∙ cong (λ v → pr v (b .fst)) qa)
              G : V♯
              G = pr A (pr (# (toℕ k)) (pr (a .fst) (b .fst)))
```

```agda
          in recΩ (G ∈ Cv)
            (λ { (ψ₁ , ea) → recΩ (G ∈ Cv)
              (λ { (ψ₂ , eb) → in-key (op ψ₁ ψ₂) G
                (cong₂ pr qa (cong (pr (# (toℕ k))) (cong₂ pr ea eb) ∙ sym (code ψ₁ ψ₂))) })
              d2 })
```

```agda
            d1)
```

```agda
        conIn : (k : Fin 10) (c₀ : Formula Ab n) → cd c₀ ≡ pr (# (toℕ k)) (# 0) → ⟨ δ4 ⊨ Cl.conClose k ⟩♯
        conIn k c₀ code = CR.conClose-in k (in-key c₀ (pr A (pr (# (toℕ k)) (# 0))) (cong₂ pr qa (sym code)))
```

```agda
        quIn : (k : Fin 10) (op : Formula Ab (suc n) → Formula Ab n)
             → ((a : Formula Ab (suc n)) → cd (op a) ≡ pr (# (toℕ k)) (cd a))
             → ⟨ δ4 ⊨ Cl.quClose k ⟩♯
        quIn k op code = CR.quClose-in k (λ c₁ ar' a c₁∈ e₁ es →
          let d1 : ∥ FoAt (suc n) (a .fst) ∥♯[ ℓ ]
```

```agda
              d1 = decodeAt c₁ c₁∈ (suc n) (a .fst) (e₁ ∙ cong (λ v → pr v (a .fst)) (es ∙ cong sucV qa))
              G : V♯
              G = pr A (pr (# (toℕ k)) (a .fst))
          in recΩ (G ∈ Cv)
            (λ { (ψ₁ , ea) → in-key (op ψ₁) G (cong₂ pr qa (cong (pr (# (toℕ k))) ea ∙ sym (code ψ₁))) })
```

```agda
            d1)
```

```agda
        bqIn : (k Nx : Fin 10) (X : Fin (8 + m))
             → (op : Term Ab n → Formula Ab (suc n) → Formula Ab n)
             → ((t : Term Ab n) (a : Formula Ab (suc n)) → cd (op t a) ≡ pr (# (toℕ k)) (pr (ct t) (cd a)))
             → ((ar' a s' c₁ : S) → TmDec Nx ((lookup X (a ∷ ar' ∷ s' ∷ c₁ ∷ δ4)) .fst))
             → ⟨ δ4 ⊨ Cl.bqClose k Nx X ⟩♯
```

```agda
        bqIn k Nx X op code dx = CR.bqClose-in k Nx X (λ c₁ ar' a s' c₁∈ e₁ es x x∈ →
          let d1 : ∥ TmAt Nx (x .fst) ∥♯[ ℓ ]
              d1 = dx ar' a s' c₁ (x .fst) x∈
              d2 : ∥ FoAt (suc n) (a .fst) ∥♯[ ℓ ]
              d2 = decodeAt c₁ c₁∈ (suc n) (a .fst) (e₁ ∙ cong (λ v → pr v (a .fst)) (es ∙ cong sucV qa))
```

```agda
              G : V♯
              G = pr A (pr (# (toℕ k)) (pr (pr (# (toℕ Nx)) (x .fst)) (a .fst)))
          in recΩ (G ∈ Cv)
            (λ { (t , et) → recΩ (G ∈ Cv)
              (λ { (ψ₁ , ea) → in-key (op t ψ₁) G
```

```agda
                (cong₂ pr qa (cong (pr (# (toℕ k))) (cong₂ pr (sym et) ea) ∙ sym (code t ψ₁))) })
              d2 })
            d1)
```

```agda
      all : ⟨ δ4 ⊨ Cl.all ⟩♯
      all =
          atomIn f0 f0 f0 (sh 4 w) (sh 5 w) _∈̇_ (λ _ _ → refl) conDec (λ _ → conDec)
        , ( atomIn f0 f0 f1 (sh 4 w) i2 _∈̇_ (λ _ _ → refl) conDec (λ _ → varDec n A qa)
        , ( atomIn f0 f1 f0 i1 (sh 5 w) _∈̇_ (λ _ _ → refl) (varDec n A qa) (λ _ → conDec)
```

```agda
        , ( atomIn f0 f1 f1 i1 i2 _∈̇_ (λ _ _ → refl) (varDec n A qa) (λ _ → varDec n A qa)
        , ( atomIn f1 f0 f0 (sh 4 w) (sh 5 w) _≐_ (λ _ _ → refl) conDec (λ _ → conDec)
        , ( atomIn f1 f0 f1 (sh 4 w) i2 _≐_ (λ _ _ → refl) conDec (λ _ → varDec n A qa)
        , ( atomIn f1 f1 f0 i1 (sh 5 w) _≐_ (λ _ _ → refl) (varDec n A qa) (λ _ → conDec)
        , ( atomIn f1 f1 f1 i1 i2 _≐_ (λ _ _ → refl) (varDec n A qa) (λ _ → varDec n A qa)
```

```agda
        , ( binIn f2 _∧̇_ (λ _ _ → refl)
        , ( binIn f3 _∨̇_ (λ _ _ → refl)
        , ( binIn f4 _⇒̇_ (λ _ _ → refl)
        , ( conIn f5 ⊥̇ refl
        , ( quIn f6 ∃̇_ (λ _ → refl)
```

```agda
        , ( quIn f7 ∀̇_ (λ _ → refl)
        , ( bqIn f8 f0 (sh 8 w) ∀̇∈ (λ _ _ → refl) (λ _ _ _ _ → conDec)
        , ( bqIn f8 f1 i5 ∀̇∈ (λ _ _ → refl) (λ _ _ _ _ → varDec n A qa)
        , ( bqIn f9 f0 (sh 8 w) ∃̇∈ (λ _ _ → refl) (λ _ _ _ _ → conDec)
        ,   bqIn f9 f1 i5 ∃̇∈ (λ _ _ → refl) (λ _ _ _ _ → varDec n A qa) ))))))))))))))))
```

</div>
</details>

```agda
    close : ⟨ γ ⊨ closeAt C w E N ⟩♯
    close q q∈ = bothAll-in i0 (Close.all C w N) (q ∷ γ) (λ ar F s s∈ ar∈ F∈ e →
      recΩ ((F ∷ ar ∷ s ∷ q ∷ γ) ⊨ Close.all C w N)
        (λ { (n , qp) → At.all q q∈ ar F s n (pr-inj (sym e ∙ qp) .fst) })
        (Tower.tower-out W q (subst (λ u → q .fst ∈ᵗ u) qE q∈)))
```

```agda
  holds : ⟨ γ ⊨ codesAt C w E N ⟩♯
  holds = shape , close
```
</div>
</details>
