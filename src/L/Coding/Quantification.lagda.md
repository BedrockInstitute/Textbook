```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Quantifying over coded pairs and finite formula families
<!--zh-->
# 对码化有序对分量与有穷公式族量化
<!--ja-->
# 符号化された順序対の成分と有限論理式族を量化する
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter supplies the shared finite-slot machinery of coded formulas: names for deeply nested variable positions, finite conjunctions and disjunctions (`bigAnd`{.Agda}, `bigOr`{.Agda}), and the bounded quantifiers `sndEx`{.Agda}, `sndAll`{.Agda}, `bothEx`{.Agda} and `bothAll`{.Agda} over the components of a coded pair. Each quantifier is shown to stay bounded and comes with introduction and elimination lemmas that hide the container witnesses. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章提供码化公式共用的有穷槽位机制：深层嵌套变元位置的命名，有穷合取与有穷析取 (`bigAnd`{.Agda}、`bigOr`{.Agda})，以及对码化有序对的分量作量化的有界量词 `sndEx`{.Agda}、`sndAll`{.Agda}、`bothEx`{.Agda} 和 `bothAll`{.Agda}。每个量词都证明保持有界，并附有隐藏容器见证的引入与消去引理。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は符号化された論理式が共通して用いる有限スロットの仕組みを与える。深く入れ子になった変数位置の名前、有限個の連言と選言 (`bigAnd`{.Agda}、`bigOr`{.Agda})、そして符号化された順序対の成分についての有界量化子 `sndEx`{.Agda}、`sndAll`{.Agda}、`bothEx`{.Agda}、`bothAll`{.Agda} である。各量化子が有界のままであることを示し、容器の証人を隠す導入補題と除去補題を添える。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.Quantification {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; var; _∧̇_; _∨̇_; _⇒̇_; ∃̇∈; ∀̇∈ )
open import FOL.LevyHierarchy using
  ( Δ₀; δ-∧; δ-⇒; δ-∀∈; δ-∃∈ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Constructions {ℓ} Ωr using ( ⁅_,_⁆; ⁅_⁆s; sucV )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Absoluteness {ℓ} Ωr using ( Δ₀-liftFo )
open import L.Coding.PairFormulas {ℓ} Ωr using ( Δ₀-prAt; ∈pair-introL; ∈pair-introR )
open import L.Coding.Environment {ℓ} Ωr using ( Δ₀-sucAt )
open import L.Coding.Model {ℓ} Ωr using ( prAtL; prAtL-adequate; container )
open import L.Coding.Expressions {ℓ} Ωr using ( sucAtL; sucAtL-adequate )
import L.Coding.Expressions {ℓ} Ωr as CodingExpressions
```

```agda
module E = CodingExpressions.PairExpression
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

open ZFStructure 𝒮ʟ using ( S )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
i0 : ∀ {j} → Fin (suc j)
i0 = zero
i1 : ∀ {j} → Fin (2 + j)
i1 = suc i0
i2 : ∀ {j} → Fin (3 + j)
i2 = suc i1
i3 : ∀ {j} → Fin (4 + j)
i3 = suc i2

pr-out : ∀ {m} (q u v : Fin m) (γ : Vec S m) → ⟨ γ ⊨ prAtL q u v ⟩♯
       → (lookup q γ) .fst ≡ pr ((lookup u γ) .fst) ((lookup v γ) .fst)
pr-out q u v γ h = subst ⟨_⟩♯ (prAtL-adequate q u v γ) h

pr-in : ∀ {m} (q u v : Fin m) (γ : Vec S m)
      → (lookup q γ) .fst ≡ pr ((lookup u γ) .fst) ((lookup v γ) .fst)
      → ⟨ γ ⊨ prAtL q u v ⟩♯
pr-in q u v γ e = subst ⟨_⟩♯ (sym (prAtL-adequate q u v γ)) e

down : (x : S) (y : V♯) → y ∈ᵗ x .fst → S
down x y h = y , isL-trans {x = x .fst} {y = y} h (x .snd)
fstS sndS : (x : S) (u v : V♯) → x .fst ≡ pr u v → S
fstS x u v e = down (down x ⁅ u , v ⁆ (subst (⁅ u , v ⁆ ∈ᵗ_) (sym e) (∈pair-introR {u = ⁅ u ⁆s} {v = ⁅ u , v ⁆} refl))) u (∈pair-introL {u = u} {v = v} refl)
sndS x u v e = down (down x ⁅ u , v ⁆ (subst (⁅ u , v ⁆ ∈ᵗ_) (sym e) (∈pair-introR {u = ⁅ u ⁆s} {v = ⁅ u , v ⁆} refl))) v (∈pair-introR {u = u} {v = v} refl)
sh : ∀ {m} (k : ℕ) → Fin m → Fin (k + m)
sh 0 i = i
sh (suc k) i = suc (sh k i)

i4 : ∀ {j} → Fin (5 + j)
i4 = suc i3
i5 : ∀ {j} → Fin (6 + j)
i5 = suc i4
i6 : ∀ {j} → Fin (7 + j)
i6 = suc i5
i7 : ∀ {j} → Fin (8 + j)
i7 = suc i6
i8 : ∀ {j} → Fin (9 + j)
i8 = suc i7
i9 : ∀ {j} → Fin (10 + j)
i9 = suc i8
i10 : ∀ {j} → Fin (11 + j)
i10 = suc i9
i11 : ∀ {j} → Fin (12 + j)
i11 = suc i10
i12 : ∀ {j} → Fin (13 + j)
i12 = suc i11
i13 : ∀ {j} → Fin (14 + j)
i13 = suc i12
i14 : ∀ {j} → Fin (15 + j)
i14 = suc i13
i15 : ∀ {j} → Fin (16 + j)
i15 = suc i14
i16 : ∀ {j} → Fin (17 + j)
i16 = suc i15
i17 : ∀ {j} → Fin (18 + j)
i17 = suc i16
i18 : ∀ {j} → Fin (19 + j)
i18 = suc i17
i19 : ∀ {j} → Fin (20 + j)
i19 = suc i18
```

```agda
pattern f0 = zero
pattern f1 = suc f0
pattern f2 = suc f1
pattern f3 = suc f2
pattern f4 = suc f3
pattern f5 = suc f4
pattern f6 = suc f5
pattern f7 = suc f6
pattern f8 = suc f7
pattern f9 = suc f8

bigOr bigAnd : ∀ {m} (n : ℕ) → (Fin (suc n) → Formula S m) → Formula S m
bigOr 0 φ = φ zero
bigOr (suc n) φ = φ zero ∨̇ bigOr n (λ k → φ (suc k))
bigAnd 0 φ = φ zero
bigAnd (suc n) φ = φ zero ∧̇ bigAnd n (λ k → φ (suc k))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {m : ℕ} (γ : Vec S m) where
```
</summary>
<div class="submodule-fold-content">

```agda
  bigOr-in : (n : ℕ) (φ : Fin (suc n) → Formula S m) (k : Fin (suc n))
           → ⟨ γ ⊨ φ k ⟩♯ → ⟨ γ ⊨ bigOr n φ ⟩♯
  bigOr-in 0 φ zero h = h
  bigOr-in (suc n) φ zero h = ∣ inl h ∣♯
  bigOr-in (suc n) φ (suc k) h = ∣ inr (bigOr-in n (λ j → φ (suc j)) k h) ∣♯

  bigOr-out : (n : ℕ) (φ : Fin (suc n) → Formula S m) → ⟨ γ ⊨ bigOr n φ ⟩♯
            → ∥ Σ[ k ∶ Fin (suc n) ] ⟨ γ ⊨ φ k ⟩♯ ∥♯[ ℓ ]
  bigOr-out 0 φ h = ∣ zero , h ∣♯
  bigOr-out (suc n) φ h₀ = bind♯ h₀
    (⊎-rec (λ h → ∣ zero , h ∣♯)
           (λ h → map♯ (λ t → suc (t .fst) , t .snd) (bigOr-out n (λ j → φ (suc j)) h)))

  bigAnd-in : (n : ℕ) (φ : Fin (suc n) → Formula S m)
            → ((k : Fin (suc n)) → ⟨ γ ⊨ φ k ⟩♯) → ⟨ γ ⊨ bigAnd n φ ⟩♯
  bigAnd-in 0 φ h = h zero
  bigAnd-in (suc n) φ h = h zero , bigAnd-in n (λ j → φ (suc j)) (λ k → h (suc k))

  bigAnd-out : (n : ℕ) (φ : Fin (suc n) → Formula S m) → ⟨ γ ⊨ bigAnd n φ ⟩♯
             → (k : Fin (suc n)) → ⟨ γ ⊨ φ k ⟩♯
  bigAnd-out 0 φ h zero = h
  bigAnd-out (suc n) φ h zero = h .fst
  bigAnd-out (suc n) φ h (suc k) = bigAnd-out n (λ j → φ (suc j)) (h .snd) k
```

</div>
</details>

```agda
Δ₀-prAtL : ∀ {m} (q u v : Fin m) → Δ₀ (prAtL q u v)
Δ₀-prAtL q u v = Δ₀-liftFo _ (Δ₀-prAt q u v)

Δ₀-sucAtL : ∀ {m} (i j : Fin m) → Δ₀ (sucAtL i j)
Δ₀-sucAtL i j = Δ₀-liftFo _ (Δ₀-sucAt i j)
suc-out : ∀ {m} (i j : Fin m) (γ : Vec S m) → ⟨ γ ⊨ sucAtL i j ⟩♯
        → (lookup j γ) .fst ≡ sucV ((lookup i γ) .fst)
suc-out i j γ h = subst ⟨_⟩♯ (sucAtL-adequate i j γ) h

suc-in : ∀ {m} (i j : Fin m) (γ : Vec S m)
       → (lookup j γ) .fst ≡ sucV ((lookup i γ) .fst) → ⟨ γ ⊨ sucAtL i j ⟩♯
suc-in i j γ e = subst ⟨_⟩♯ (sym (sucAtL-adequate i j γ)) e
```

```agda
sndEx : ∀ {m} → Fin m → Fin m → Formula S (2 + m) → Formula S m
sndEx x u body =
  ∃̇∈ (var x) (∃̇∈ (var i0) (prAtL (sh 2 x) (sh 2 u) i0 ∧̇ body))

sndAll : ∀ {m} → Fin m → Fin m → Formula S (2 + m) → Formula S m
sndAll x u body =
  ∀̇∈ (var x) (∀̇∈ (var i0) (prAtL (sh 2 x) (sh 2 u) i0 ⇒̇ body))

bothEx : ∀ {m} → Fin m → Formula S (3 + m) → Formula S m
bothEx x body =
  ∃̇∈ (var x) (∃̇∈ (var i0) (∃̇∈ (var i1) (prAtL (sh 3 x) i1 i0 ∧̇ body)))

bothAll : ∀ {m} → Fin m → Formula S (3 + m) → Formula S m
bothAll x body =
  ∀̇∈ (var x) (∀̇∈ (var i0) (∀̇∈ (var i1) (prAtL (sh 3 x) i1 i0 ⇒̇ body)))

Δ₀-sndEx : ∀ {m} (x u : Fin m) (body : Formula S (2 + m)) → Δ₀ body → Δ₀ (sndEx x u body)
Δ₀-sndEx x u body d = δ-∃∈ (δ-∃∈ (δ-∧ (Δ₀-prAtL (sh 2 x) (sh 2 u) i0) d))

Δ₀-sndAll : ∀ {m} (x u : Fin m) (body : Formula S (2 + m)) → Δ₀ body → Δ₀ (sndAll x u body)
Δ₀-sndAll x u body d = δ-∀∈ (δ-∀∈ (δ-⇒ (Δ₀-prAtL (sh 2 x) (sh 2 u) i0) d))

Δ₀-bothAll : ∀ {m} (x : Fin m) (body : Formula S (3 + m)) → Δ₀ body → Δ₀ (bothAll x body)
Δ₀-bothAll x body d = δ-∀∈ (δ-∀∈ (δ-∀∈ (δ-⇒ (Δ₀-prAtL (sh 3 x) i1 i0) d)))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {m : ℕ} (x u : Fin m) (body : Formula S (2 + m)) (γ : Vec S m) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    X = (lookup x γ) .fst
    U = (lookup u γ) .fst
```

```agda
  sndEx-out : ⟨ γ ⊨ sndEx x u body ⟩♯
            → ∥ Σ[ v ∶ S ] Σ[ s ∶ S ] ((X ≡ pr U (v .fst)) × ⟨ (v ∷ s ∷ γ) ⊨ body ⟩♯) ∥♯[ ℓ ]
  sndEx-out h₀ = bind♯ h₀ (λ t → map♯
    (λ r → r .fst , t .fst
         , (pr-out (sh 2 x) (sh 2 u) i0 (r .fst ∷ t .fst ∷ γ) (r .snd .snd .fst)
           , r .snd .snd .snd))
    (t .snd .snd))

  sndEx-in : (v s : S) → s .fst ∈ᵗ X → v .fst ∈ᵗ s .fst → X ≡ pr U (v .fst)
           → ⟨ (v ∷ s ∷ γ) ⊨ body ⟩♯ → ⟨ γ ⊨ sndEx x u body ⟩♯
  sndEx-in v s s∈ v∈ e hb = ∣ s , (s∈ , ∣ v , (v∈ , (pr-in (sh 2 x) (sh 2 u) i0 (v ∷ s ∷ γ) e , hb)) ∣♯) ∣♯

  sndAll-out : ⟨ γ ⊨ sndAll x u body ⟩♯
             → (v s : S) → s .fst ∈ᵗ X → v .fst ∈ᵗ s .fst → X ≡ pr U (v .fst)
             → ⟨ (v ∷ s ∷ γ) ⊨ body ⟩♯
  sndAll-out h v s s∈ v∈ e = h s s∈ v v∈ (pr-in (sh 2 x) (sh 2 u) i0 (v ∷ s ∷ γ) e)

  sndAll-in : ((v s : S) → s .fst ∈ᵗ X → v .fst ∈ᵗ s .fst → X ≡ pr U (v .fst)
               → ⟨ (v ∷ s ∷ γ) ⊨ body ⟩♯)
            → ⟨ γ ⊨ sndAll x u body ⟩♯
  sndAll-in k s s∈ v v∈ e = k v s s∈ v∈ (pr-out (sh 2 x) (sh 2 u) i0 (v ∷ s ∷ γ) e)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {m : ℕ} (x : Fin m) (body : Formula S (3 + m)) (γ : Vec S m) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    X = (lookup x γ) .fst

  bothEx-out : ⟨ γ ⊨ bothEx x body ⟩♯
             → ∥ Σ[ u ∶ S ] Σ[ v ∶ S ] Σ[ s ∶ S ]
                 ((X ≡ pr (u .fst) (v .fst)) × ⟨ (v ∷ u ∷ s ∷ γ) ⊨ body ⟩♯) ∥♯[ ℓ ]
  bothEx-out h₀ = bind♯ h₀ (λ t₁ → bind♯ (t₁ .snd .snd) (λ t₂ → map♯
    (λ r → t₂ .fst , r .fst , t₁ .fst
         , (pr-out (sh 3 x) i1 i0 (r .fst ∷ t₂ .fst ∷ t₁ .fst ∷ γ) (r .snd .snd .fst)
           , r .snd .snd .snd))
    (t₂ .snd .snd)))

  bothEx-in : (u v s : S) → s .fst ∈ᵗ X → u .fst ∈ᵗ s .fst → v .fst ∈ᵗ s .fst
            → X ≡ pr (u .fst) (v .fst) → ⟨ (v ∷ u ∷ s ∷ γ) ⊨ body ⟩♯ → ⟨ γ ⊨ bothEx x body ⟩♯
  bothEx-in u v s s∈ u∈ v∈ e hb =
    ∣ s , (s∈ , ∣ u , (u∈ , ∣ v , (v∈ , (pr-in (sh 3 x) i1 i0 (v ∷ u ∷ s ∷ γ) e , hb)) ∣♯) ∣♯) ∣♯

  bothAll-out : ⟨ γ ⊨ bothAll x body ⟩♯
              → (u v s : S) → s .fst ∈ᵗ X → u .fst ∈ᵗ s .fst → v .fst ∈ᵗ s .fst
              → X ≡ pr (u .fst) (v .fst) → ⟨ (v ∷ u ∷ s ∷ γ) ⊨ body ⟩♯
  bothAll-out h u v s s∈ u∈ v∈ e = h s s∈ u u∈ v v∈ (pr-in (sh 3 x) i1 i0 (v ∷ u ∷ s ∷ γ) e)

  bothAll-in : ((u v s : S) → s .fst ∈ᵗ X → u .fst ∈ᵗ s .fst → v .fst ∈ᵗ s .fst
                → X ≡ pr (u .fst) (v .fst) → ⟨ (v ∷ u ∷ s ∷ γ) ⊨ body ⟩♯)
             → ⟨ γ ⊨ bothAll x body ⟩♯
  bothAll-in k s s∈ u u∈ v v∈ e = k u v s s∈ u∈ v∈ (pr-out (sh 3 x) i1 i0 (v ∷ u ∷ s ∷ γ) e)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {m : ℕ} (x : Fin m) (γ : Vec S m) (u v : S)
         (e : (lookup x γ) .fst ≡ pr (u .fst) (v .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    c = container (lookup x γ) u v e

  fillSnd : (body : Formula S (2 + m)) → ⟨ (v ∷ c .fst ∷ γ) ⊨ body ⟩♯
          → (ui : Fin m) → (lookup ui γ) .fst ≡ u .fst → ⟨ γ ⊨ sndEx x ui body ⟩♯
  fillSnd body hb ui qu = sndEx-in x ui body γ v (c .fst) (c .snd .fst) (c .snd .snd .snd)
    (e ∙ cong (λ w → pr w (v .fst)) (sym qu)) hb

  fillBoth : (body : Formula S (3 + m)) → ⟨ (v ∷ u ∷ c .fst ∷ γ) ⊨ body ⟩♯
           → ⟨ γ ⊨ bothEx x body ⟩♯
  fillBoth body hb = bothEx-in x body γ u v (c .fst) (c .snd .fst) (c .snd .snd .fst)
    (c .snd .snd .snd) e hb

  useSnd : (body : Formula S (2 + m)) (ui : Fin m) → (lookup ui γ) .fst ≡ u .fst
         → ⟨ γ ⊨ sndAll x ui body ⟩♯ → ⟨ (v ∷ c .fst ∷ γ) ⊨ body ⟩♯
  useSnd body ui qu h = sndAll-out x ui body γ h v (c .fst) (c .snd .fst) (c .snd .snd .snd)
    (e ∙ cong (λ w → pr w (v .fst)) (sym qu))

  useBoth : (body : Formula S (3 + m)) → ⟨ γ ⊨ bothAll x body ⟩♯
          → ⟨ (v ∷ u ∷ c .fst ∷ γ) ⊨ body ⟩♯
  useBoth body h = bothAll-out x body γ h u v (c .fst) (c .snd .fst) (c .snd .snd .fst)
    (c .snd .snd .snd) e
```

</div>
</details>

