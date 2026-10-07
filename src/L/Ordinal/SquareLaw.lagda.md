```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Ordinal indices, the Gödel pair order, and finite indices
<!--zh-->
# 序数指标、Gödel 对序与有穷指标
<!--ja-->
# 順序数の添字、Gödel 対順序、有限添字
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter supplies the orders and conversions used by the later counting arguments. It makes the index type of an ordinal a well-order by membership (`ordSWO`{.Agda}), orders pairs of indices by the Gödel order, which compares the maximum coordinate first and then lexicographically, and proves it well-founded (`wf≺`{.Agda}). It also relates the finite ordinals to initial segments of the natural numbers (`fromFin`{.Agda}) and proves that pairs inject into a block of size `n · n`{.Agda} (`factor-inj`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章提供后面计数论证所用的序与转换。它使序数的索引类型按成员关系成为良序 (`ordSWO`{.Agda})，按 Gödel 序对索引的有序对排序，即先比较较大的坐标，再按字典序比较，并证明该序良基 (`wf≺`{.Agda})。本章还把有限序数与自然数的初始段联系起来 (`fromFin`{.Agda})，并证明有序对可单射到大小为 `n · n`{.Agda} 的块中 (`factor-inj`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、後の数え上げの議論で用いる順序と変換を与える。順序数の添字の型を帰属関係による整列順序にし (`ordSWO`{.Agda})、添字の対を、最大の座標を先に比べ、次に辞書式で比べる Gödel の順序で並べて、それが整礎であることを示す (`wf≺`{.Agda})。また有限順序数を自然数の始切片と結びつけ (`fromFin`{.Agda})、対が大きさ `n · n`{.Agda} のブロックへ単射に入ることを示す (`factor-inj`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Ordinal.SquareLaw {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isSheaf; sepSheaf; null⊥; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯ )
open import Base.InternalClassical using ( denseDec; caseSheaf; caseSheaf-yes; caseSheaf-no )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; foundationV; ∈-irrefl )
open import V.Presentation {ℓ} Ωr
  using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj; _∈ₛ_; ∈∈ₛ; isSheaf⟪⟫; isSet⟪⟫ )
open import V.Constructions {ℓ} Ωr using ( #_; ω; ω→ )
open import V.Coding {ℓ} Ωr using ( #-inj′; #mono )
open import L.Constructible {ℓ} Ωr using ( IsOrd )
open import L.Ordinal {ℓ} Ωr using ( mem-ord; ∈#-elim )
open import L.Ordinal.Linear {ℓ} Ωr using ( ord-tri )
open import L.WellOrder.Base {ℓ} using ( SWO♯; Tri; lt; eq; gt; module SWO♯ )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Data.Nat using ( _·_ )
import Cubical.Data.Fin.Base as FB
open import Cubical.Data.Fin.Properties using ( factorEquiv; pigeonhole )
open import Cubical.Data.Nat.Order using ( _<_; isProp≤; ≤-refl; ≤-suc; <-split; ¬-<-zero )
open import Cubical.Foundations.Equiv using ( retEq )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓc : Level} {A : Type ℓc} (w : SWO♯ A) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open SWO♯ w

  connex : isSet A → isSheaf ℓ A → (a b : A) → (a <∙ b → ⊥₀) → (b <∙ a → ⊥₀) → a ≡ b
  connex setA sA a b ¬ab ¬ba =
    rec♯ ((a ≡ b) , setA a b) (λ P d f → sepSheaf sA P d a b f) decide (tri∙ a b)
    where
    decide : Tri (a <∙ b) (a ≡ b) (b <∙ a) → a ≡ b
    decide (lt h) = ⊥₀-rec (¬ab h)
    decide (eq p) = p
    decide (gt h) = ⊥₀-rec (¬ba h)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Lexicographic {ℓx ℓy : Level} {X : Type ℓx} {Y : Type ℓy} (u : SWO♯ X)
         (setX : isSet X) (sX : isSheaf ℓ X)
         (_<ᵥ_ : Y → Y → Type (ℓ-suc ℓ)) (wfv : Sheafified.WellFounded♯ _<ᵥ_ ℓ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private module U = SWO♯ u

  _≺×_ : X × Y → X × Y → Type (ℓ-suc ℓ)
  (a , x) ≺× (b , y) =
    (a U.<∙ b) ⊎ (((a U.<∙ b) → ⊥₀) × ((b U.<∙ a) → ⊥₀) × (x <ᵥ y))

  private module W = Sheafified _≺×_ ℓ

  private
    Z : X → hProp _
    Z a = ((x : Y) → W.Acc♯ (a , x)) , isPropΠ λ _ → W.isPropAcc♯

    stepA : (a : X) → ((b : X) → b U.<∙ a → ⟨ Z b ⟩) → ⟨ Z a ⟩
    stepA a ihA = Sheafified.induction _<ᵥ_ ℓ wfv
      (λ x → W.Acc♯ (a , x) , W.isPropAcc♯) (λ x → W.isNullAcc♯ (a , x)) stepX
      where
      below : (x : Y) → ((y : Y) → y <ᵥ x → W.Acc♯ (a , y))
            → (q : X × Y) → q ≺× (a , x) → W.Acc♯ q
      below x ihX (b , y) (inl h) = ihA b h y
      below x ihX (b , y) (inr (¬ba , ¬ab , h)) =
        subst (λ z → W.Acc♯ (z , y)) (sym (connex u setX sX b a ¬ba ¬ab)) (ihX y h)
      stepX : (x : Y) → ((y : Y) → y <ᵥ x → W.Acc♯ (a , y)) → W.Acc♯ (a , x)
      stepX x ihX = W.acc (below x ihX)

  prodWF : W.WellFounded♯
  prodWF (a , x) = Sheafified.induction U._<∙_ ℓ U.wf∙ Z
    (λ a P d f x → W.isNullAcc♯ (a , x) P d λ p → f p x) stepA a x
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module OnOrdinal (α : S) (oα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

```agda
  _≺₁_ : ⟪ α ⟫ → ⟪ α ⟫ → Type (ℓ-suc ℓ)
  m ≺₁ n = ⟪ α ⟫↪ m ∈ᵗ ⟪ α ⟫↪ n

  ord-inord : (m : ⟪ α ⟫) → IsOrd (⟪ α ⟫↪ m)
  ord-inord m = mem-ord {A = α} oα (⟪ α ⟫↪ m) (member α m)

  tri₁ : (m n : ⟪ α ⟫) → ∥ Tri (m ≺₁ n) (m ≡ n) (n ≺₁ m) ∥♯[ ℓ ]
  tri₁ m n = map♯ go (ord-tri (⟪ α ⟫↪ m) (ord-inord m) (⟪ α ⟫↪ n) (ord-inord n))
    where
    go : (m ≺₁ n) ⊎ ((⟪ α ⟫↪ m ≡ ⟪ α ⟫↪ n) ⊎ (n ≺₁ m)) → Tri (m ≺₁ n) (m ≡ n) (n ≺₁ m)
    go (inl h)       = lt h
    go (inr (inl p)) = eq (↪-inj {v = α} p)
    go (inr (inr h)) = gt h

  irr₁ : (m : ⟪ α ⟫) → (m ≺₁ m → ⊥₀)
  irr₁ m h = ∈-irrefl (⟪ α ⟫↪ m) h

  trans₁ : (m n k : ⟪ α ⟫) → m ≺₁ n → n ≺₁ k → m ≺₁ k
  trans₁ m n k h h' = ord-inord k .fst h h'

  private module W₁ = Sheafified _≺₁_ ℓ

  wf₁ : W₁.WellFounded♯
  wf₁ m = Sheafified.induction _∈ᵗ_ ℓ foundationV Z nZ step (⟪ α ⟫↪ m) m refl
    where
    Z : V♯ → hProp _
    Z v = ((n : ⟪ α ⟫) → ⟪ α ⟫↪ n ≡ v → W₁.Acc♯ n) , isPropΠ λ _ → isPropΠ λ _ → W₁.isPropAcc♯
    nZ : (v : V♯) → _
    nZ v P d f n e = W₁.isNullAcc♯ n P d λ p → f p n e
    step : (v : V♯) → ((w : V♯) → w ∈ᵗ v → ⟨ Z w ⟩) → ⟨ Z v ⟩
    step v ih n e = W₁.acc λ k k≺n → ih (⟪ α ⟫↪ k) (subst (⟪ α ⟫↪ k ∈ᵗ_) e k≺n) k refl

  ordSWO : SWO♯ ⟪ α ⟫
  ordSWO = record
    { _<∙_   = _≺₁_
    ; tri∙   = tri₁
    ; irr∙   = irr₁
    ; trans∙ = trans₁
    ; wf∙    = wf₁ }
```

`-- perf:` `maxOrd` is sealed with `max-lt` and `max-nlt`: its `caseSheaf` body unfolds into the equivalence behind `isSheaf⟪⟫`, and a consumer comparing `↑ (mx p)` with `↑ (maxOrd …)` ran past 40 s per definition; sealed, it checks in under 0.2 s.

```agda
  _≤₁_ : ⟪ α ⟫ → ⟪ α ⟫ → Type (ℓ-suc ℓ)
  m ≤₁ n = n ≺₁ m → ⊥₀

  opaque
    maxOrd : ⟪ α ⟫ → ⟪ α ⟫ → ⟪ α ⟫
    maxOrd m n = caseSheaf (⟪ α ⟫↪ m ∈ₛ ⟪ α ⟫↪ n) (isSheaf⟪⟫ α) (λ _ → n) (λ _ → m)

    max-lt : (m n : ⟪ α ⟫) → m ≺₁ n → maxOrd m n ≡ n
    max-lt m n h = caseSheaf-yes (⟪ α ⟫↪ m ∈ₛ ⟪ α ⟫↪ n) (isSheaf⟪⟫ α) (λ _ → n) (λ _ → m)
      (∈∈ₛ {a = ⟪ α ⟫↪ m} {b = ⟪ α ⟫↪ n} .fst h)

    max-nlt : (m n : ⟪ α ⟫) → (m ≺₁ n → ⊥₀) → maxOrd m n ≡ m
    max-nlt m n h = caseSheaf-no (⟪ α ⟫↪ m ∈ₛ ⟪ α ⟫↪ n) (isSheaf⟪⟫ α) (λ _ → n) (λ _ → m)
      (λ s → h (∈∈ₛ {a = ⟪ α ⟫↪ m} {b = ⟪ α ⟫↪ n} .snd s))

  max-spec : (m n : ⟪ α ⟫) → (m ≤₁ maxOrd m n) × (n ≤₁ maxOrd m n)
  max-spec m n = left , right
    where
    Q : hProp ℓ
    Q = ⟪ α ⟫↪ m ∈ₛ ⟪ α ⟫↪ n
    toLt : ⟨ Q ⟩ → m ≺₁ n
    toLt = ∈∈ₛ {a = ⟪ α ⟫↪ m} {b = ⟪ α ⟫↪ n} .snd
    left : maxOrd m n ≺₁ m → ⊥₀
    left h = denseDec Q (⊎-rec
      (λ q → irr₁ m (trans₁ m n m (toLt q) (subst (_≺₁ m) (max-lt m n (toLt q)) h)))
      (λ nq → irr₁ m (subst (_≺₁ m) (max-nlt m n (λ l → nq (∈∈ₛ {a = ⟪ α ⟫↪ m} {b = ⟪ α ⟫↪ n} .fst l))) h)))
    right : maxOrd m n ≺₁ n → ⊥₀
    right h = denseDec Q (⊎-rec
      (λ q → irr₁ n (subst (_≺₁ n) (max-lt m n (toLt q)) h))
      (λ nq → nq (∈∈ₛ {a = ⟪ α ⟫↪ m} {b = ⟪ α ⟫↪ n} .fst
         (subst (_≺₁ n) (max-nlt m n (λ l → nq (∈∈ₛ {a = ⟪ α ⟫↪ m} {b = ⟪ α ⟫↪ n} .fst l))) h))))
```

```agda
  Pair : Type ℓ
  Pair = ⟪ α ⟫ × ⟪ α ⟫

  _≺_ : Pair → Pair → Type (ℓ-suc ℓ)
  (a , b) ≺ (c , d) =
    (maxOrd a b ≺₁ maxOrd c d)
      ⊎ ((maxOrd a b ≡ maxOrd c d) × ((a ≺₁ c) ⊎ ((a ≡ c) × (b ≺₁ d))))

  tri≺ : (p q : Pair) → ∥ Tri (p ≺ q) (p ≡ q) (q ≺ p) ∥♯[ ℓ ]
  tri≺ (a , b) (c , d) = bind♯ (tri₁ (maxOrd a b) (maxOrd c d)) M-case
    where
    T : Type (ℓ-suc ℓ)
    T = Tri ((a , b) ≺ (c , d)) ((a , b) ≡ (c , d)) ((c , d) ≺ (a , b))

    Y-case : (e : maxOrd a b ≡ maxOrd c d) (f : a ≡ c)
           → Tri (b ≺₁ d) (b ≡ d) (d ≺₁ b) → T
    Y-case e f (lt h) = lt (inr (e , inr (f , h)))
    Y-case e f (gt h) = gt (inr (sym e , inr (sym f , h)))
    Y-case e f (eq g) = eq (λ i → f i , g i)

    X-case : (e : maxOrd a b ≡ maxOrd c d) → Tri (a ≺₁ c) (a ≡ c) (c ≺₁ a) → ∥ T ∥♯[ ℓ ]
    X-case e (lt h) = ∣ lt (inr (e , inl h)) ∣♯
    X-case e (gt h) = ∣ gt (inr (sym e , inl h)) ∣♯
    X-case e (eq f) = map♯ (Y-case e f) (tri₁ b d)

    M-case : Tri (maxOrd a b ≺₁ maxOrd c d) (maxOrd a b ≡ maxOrd c d) (maxOrd c d ≺₁ maxOrd a b)
           → ∥ T ∥♯[ ℓ ]
    M-case (lt h) = ∣ lt (inl h) ∣♯
    M-case (gt h) = ∣ gt (inl h) ∣♯
    M-case (eq e) = bind♯ (tri₁ a c) (X-case e)

  irr≺ : (p : Pair) → (p ≺ p → ⊥₀)
  irr≺ (a , b) (inl h)                 = irr₁ (maxOrd a b) h
  irr≺ (a , b) (inr (e , inl h))       = irr₁ a h
  irr≺ (a , b) (inr (e , inr (f , h))) = irr₁ b h

  trans≺ : (p q r : Pair) → p ≺ q → q ≺ r → p ≺ r
  trans≺ (a , b) (c , d) (e , f) = goM
    where
    M₁ M₂ M₃ : ⟪ α ⟫
    M₁ = maxOrd a b
    M₂ = maxOrd c d
    M₃ = maxOrd e f

    goY : (b ≺₁ d) → (d ≺₁ f) → (b ≺₁ f)
    goY = trans₁ b d f

    goX : ((a ≺₁ c) ⊎ ((a ≡ c) × (b ≺₁ d)))
        → ((c ≺₁ e) ⊎ ((c ≡ e) × (d ≺₁ f)))
        → ((a ≺₁ e) ⊎ ((a ≡ e) × (b ≺₁ f)))
    goX (inl h) (inl h') = inl (trans₁ a c e h h')
    goX (inl h) (inr (e₂ , _)) = inl (subst (λ w → a ≺₁ w) e₂ h)
    goX (inr (e₁ , _)) (inl h') = inl (subst (λ w → w ≺₁ e) (sym e₁) h')
    goX (inr (e₁ , s₁)) (inr (e₂ , s₂)) = inr (e₁ ∙ e₂ , goY s₁ s₂)

    goM : ((M₁ ≺₁ M₂) ⊎ ((M₁ ≡ M₂) × ((a ≺₁ c) ⊎ ((a ≡ c) × (b ≺₁ d)))))
        → ((M₂ ≺₁ M₃) ⊎ ((M₂ ≡ M₃) × ((c ≺₁ e) ⊎ ((c ≡ e) × (d ≺₁ f)))))
        → ((M₁ ≺₁ M₃) ⊎ ((M₁ ≡ M₃) × ((a ≺₁ e) ⊎ ((a ≡ e) × (b ≺₁ f)))))
    goM (inl h) (inl h') = inl (trans₁ M₁ M₂ M₃ h h')
    goM (inl h) (inr (e₂ , _)) = inl (subst (λ w → M₁ ≺₁ w) e₂ h)
    goM (inr (e₁ , _)) (inl h') = inl (subst (λ w → w ≺₁ M₃) (sym e₁) h')
    goM (inr (e₁ , s₁)) (inr (e₂ , s₂)) = inr (e₁ ∙ e₂ , goX s₁ s₂)
```

```agda
  f : Pair → ⟪ α ⟫ × (⟪ α ⟫ × ⟪ α ⟫)
  f (a , b) = maxOrd a b , (a , b)

  f-inj : {p q : Pair} → f p ≡ f q → p ≡ q
  f-inj {a , b} {c , d} e = cong (λ p → p .snd) e

  private module Lex² = Lexicographic ordSWO (isSet⟪⟫ α) (isSheaf⟪⟫ α) _≺₁_ wf₁

  _≺²_ : (⟪ α ⟫ × ⟪ α ⟫) → (⟪ α ⟫ × ⟪ α ⟫) → Type (ℓ-suc ℓ)
  _≺²_ = Lex²._≺×_

  wf² : Sheafified.WellFounded♯ _≺²_ ℓ
  wf² = Lex².prodWF

  private module Lex³ = Lexicographic ordSWO (isSet⟪⟫ α) (isSheaf⟪⟫ α) _≺²_ wf²

  _≺³_ : (⟪ α ⟫ × (⟪ α ⟫ × ⟪ α ⟫)) → (⟪ α ⟫ × (⟪ α ⟫ × ⟪ α ⟫)) → Type (ℓ-suc ℓ)
  _≺³_ = Lex³._≺×_

  wf³ : Sheafified.WellFounded♯ _≺³_ ℓ
  wf³ = Lex³.prodWF

  ¬<₁ : (m : ⟪ α ⟫) {n : ⟪ α ⟫} → m ≡ n → (m ≺₁ n → ⊥₀)
  ¬<₁ m {n} q h = irr₁ m (subst (λ w → m ≺₁ w) (sym q) h)

  subrel : {p q : Pair} → p ≺ q → f p ≺³ f q
  subrel {a , b} {c , d} (inl h) = inl h
  subrel {a , b} {c , d} (inr (e , inl h)) =
    inr (¬<₁ (maxOrd a b) e , ¬<₁ (maxOrd c d) (sym e) , inl h)
  subrel {a , b} {c , d} (inr (e , inr (f , h))) =
    inr (¬<₁ (maxOrd a b) e , ¬<₁ (maxOrd c d) (sym e)
       , inr (¬<₁ a f , ¬<₁ c (sym f) , h))

  private module W≺ = Sheafified _≺_ ℓ

  wf≺ : W≺.WellFounded♯
  wf≺ p = Sheafified.induction _≺³_ ℓ wf³ Z nZ step (f p) p refl
    where
    Z : ⟪ α ⟫ × (⟪ α ⟫ × ⟪ α ⟫) → hProp _
    Z t = ((q : Pair) → f q ≡ t → W≺.Acc♯ q) , isPropΠ λ _ → isPropΠ λ _ → W≺.isPropAcc♯
    nZ : (t : ⟪ α ⟫ × (⟪ α ⟫ × ⟪ α ⟫)) → _
    nZ t P d g q e = W≺.isNullAcc♯ q P d λ p → g p q e
    step : (t : ⟪ α ⟫ × (⟪ α ⟫ × ⟪ α ⟫)) → ((s : _) → s ≺³ t → ⟨ Z s ⟩) → ⟨ Z t ⟩
    step t ih q e = W≺.acc λ q' r → ih (f q') (subst (f q' ≺³_) e (subrel {q'} {q} r)) q' refl
```

</div>
</details>

```agda
open OnOrdinal public
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module FiniteBase where
```
</summary>
<div class="submodule-fold-content">

```agda
  ω-mem→numeral : (β : S) → β ∈ᵗ ω → ∥ Σ[ n ∶ ℕ ] (β ≡ # n) ∥♯[ ℓ ]
  ω-mem→numeral β = ω→

  fromFin : (n : ℕ) → FB.Fin n → ⟪ # n ⟫
  fromFin n (k , k<n) = ∈-asFiber (#mono k n k<n) .fst

  fromFin-spec : (n : ℕ) (i : FB.Fin n) → ⟪ # n ⟫↪ (fromFin n i) ≡ # (i .fst)
  fromFin-spec n (k , k<n) = ∈-asFiber (#mono k n k<n) .snd

  fromFin-inj : (n : ℕ) (i₁ i₂ : FB.Fin n) → fromFin n i₁ ≡ fromFin n i₂ → i₁ ≡ i₂
  fromFin-inj n i₁ i₂ e = Σ≡Prop (λ _ → isProp≤)
    (#-inj′ (sym (fromFin-spec n i₁) ∙ cong (⟪ # n ⟫↪) e ∙ fromFin-spec n i₂))

  fromFin-onto : (n : ℕ) (m : ⟪ # n ⟫) → ∥ Σ[ i ∶ FB.Fin n ] (fromFin n i ≡ m) ∥♯[ ℓ ]
  fromFin-onto n m = map♯ hit (∈#-elim n (⟪ # n ⟫↪ m) (member (# n) m))
    where
    hit : Σ[ k ∶ ℕ ] ((k < n) × (⟪ # n ⟫↪ m ≡ # k)) → Σ[ i ∶ FB.Fin n ] (fromFin n i ≡ m)
    hit t = (t .fst , t .snd .fst)
          , ↪-inj {v = # n} (fromFin-spec n (t .fst , t .snd .fst) ∙ sym (t .snd .snd))
```

```agda
  factor : (n : ℕ) → FB.Fin n × FB.Fin n → FB.Fin (n · n)
  factor n = equivFun (factorEquiv {n = n} {m = n})

  factor-inj : (n : ℕ) (x y : FB.Fin n × FB.Fin n) → factor n x ≡ factor n y → x ≡ y
  factor-inj n x y e =
    sym (retEq (factorEquiv {n = n} {m = n}) x)
      ∙ cong (invEq (factorEquiv {n = n} {m = n})) e
      ∙ retEq (factorEquiv {n = n} {m = n}) y

  no-inj-Fin : (n : ℕ) → (f : FB.Fin (suc n) → FB.Fin n)
             → ((x y : FB.Fin (suc n)) → f x ≡ f y → x ≡ y) → ⊥₀
  no-inj-Fin n f finj = i#j (finj i j feq)
    where
    i = (pigeonhole (≤-refl {m = suc n}) f) .fst
    j = ((pigeonhole (≤-refl {m = suc n}) f) .snd) .fst
    prf = ((pigeonhole (≤-refl {m = suc n}) f) .snd) .snd
    i#j = prf .fst
    feq : f i ≡ f j
    feq = prf .snd
```

```agda
  finChoice : ∀ {ℓb} (N : ℕ) (B : (k : ℕ) → k < N → Type ℓb)
            → ((k : ℕ) (p : k < N) → ∥ B k p ∥♯[ ℓ ])
            → ∥ ((k : ℕ) (p : k < N) → B k p) ∥♯[ ℓ ]
  finChoice zero    B h = ∣ (λ k p → ⊥₀-rec (¬-<-zero p)) ∣♯
  finChoice (suc N) B h =
    bind♯ (finChoice N (λ k p → B k (≤-suc p)) (λ k p → h k (≤-suc p))) λ g →
      map♯ (combine g) (h N ≤-refl)
    where
    combine : ((k : ℕ) (p : k < N) → B k (≤-suc p)) → B N ≤-refl
            → (k : ℕ) (p : k < suc N) → B k p
    combine g top k p = ⊎-rec
      (λ q → subst (B k) (isProp≤ _ _) (g k q))
      (λ e → subst (λ (kp : Σ[ k ∶ ℕ ] (k < suc N)) → B (kp .fst) (kp .snd))
                   (Σ≡Prop (λ _ → isProp≤) (sym e)) top)
      (<-split p)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module AbstractChase (E : ℕ → Type ℓ)
                       (fromFinE : (n : ℕ) → FB.Fin n → E n)
                       (fromFinE-inj : (n : ℕ) (i₁ i₂ : FB.Fin n) → fromFinE n i₁ ≡ fromFinE n i₂ → i₁ ≡ i₂)
                       (fromFinE-onto : (n : ℕ) (m : E n) → ∥ Σ[ i ∶ FB.Fin n ] (fromFinE n i ≡ m) ∥♯[ ℓ ])
                       where
```
</summary>
<div class="submodule-fold-content">

```agda
    module NoInj (A : Type ℓ) (into : (m : ℕ) → E m → A)
                 (into-inj : (m : ℕ) (i₁ i₂ : E m) → into m i₁ ≡ into m i₂ → i₁ ≡ i₂) where

      no-inj : (n : ℕ) → (f : A → E n × E n) → ((x y : A) → f x ≡ f y → x ≡ y) → ⊥₀
      no-inj n f finj = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ k → lift (no-inj-Fin (n · n) (g k) (g-inj k)))
        (finChoice N B onto) .lower
        where
        N : ℕ
        N = suc (n · n)
        h : FB.Fin N → E n × E n
        h i = f (into N (fromFinE N i))
        B : (k : ℕ) → k < N → Type ℓ
        B k p = Σ[ j ∶ FB.Fin n × FB.Fin n ] ((fromFinE n (j .fst) , fromFinE n (j .snd)) ≡ h (k , p))
        onto : (k : ℕ) (p : k < N) → ∥ B k p ∥♯[ ℓ ]
        onto k p = bind♯ (fromFinE-onto n (h (k , p) .fst)) λ a →
          map♯ (λ b → (a .fst , b .fst) , (λ i → a .snd i , b .snd i)) (fromFinE-onto n (h (k , p) .snd))
        g : ((k : ℕ) (p : k < N) → B k p) → FB.Fin N → FB.Fin (n · n)
        g c i = factor n (c (i .fst) (i .snd) .fst)
        g-inj : (c : (k : ℕ) (p : k < N) → B k p) (x y : FB.Fin N) → g c x ≡ g c y → x ≡ y
        g-inj c x y e = fromFinE-inj N x y (into-inj N _ _ (finj _ _ hxy))
          where
          jeq : c (x .fst) (x .snd) .fst ≡ c (y .fst) (y .snd) .fst
          jeq = factor-inj n _ _ e
          hxy : h x ≡ h y
          hxy = sym (c (x .fst) (x .snd) .snd)
              ∙ cong (λ j → (fromFinE n (j .fst) , fromFinE n (j .snd))) jeq
              ∙ c (y .fst) (y .snd) .snd
```

</div>
</details>

</div>
</details>

