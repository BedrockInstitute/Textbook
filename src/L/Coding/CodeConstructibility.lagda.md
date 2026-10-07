```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Constructible codes and subformula trees
<!--zh-->
# 可构造编码与子公式树
<!--ja-->
# 構成可能なコードと部分式の木
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter proves by induction on syntax that the codes of terms and formulas (`codeTmL`{.Agda}, `codeL`{.Agda}) and the graphs of finite environments (`envL`{.Agda}) belong to the constructible universe. It then gathers data over all subformulas of a formula into a constructible tree, the subformula closure, and characterizes its members as the keys of subformulas. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章对语法作归纳，证明项与公式的码 (`codeTmL`{.Agda}、`codeL`{.Agda}) 以及有穷环境的图 (`envL`{.Agda}) 都属于可构造宇宙。随后把一条公式的所有子公式上的数据汇集成一棵可构造的树，即子公式闭包，并把它的成员刻画为各子公式的键。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構文に関する帰納法で、項と論理式の符号 (`codeTmL`{.Agda}、`codeL`{.Agda}) および有限環境のグラフ (`envL`{.Agda}) が構成可能宇宙に属することを証明する。続いて、論理式のすべての部分式にわたるデータを構成可能な木、すなわち部分式の閉包にまとめ、その要素を各部分式の鍵として特徴づける。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.CodeConstructibility {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇
        ; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; extensionality )
open import V.Constructions {ℓ} Ωr
  using ( ⁅_⁆s; singl→; singl←; ⁅_,_⁆; pair→; pair←; ⋃_; ⋃→; ⋃←; #_; sucV )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; module VCode )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; IsOrd; Lset )
open import L.Coding.Model {ℓ} Ωr using ( prʟ; prʟ-fst )
open import L.Coding.Expressions {ℓ} Ωr using ( numL )
open import L.Axioms.Numerals {ℓ} Ωr using ( pairʟ; pairʟ-fst; unionʟ; unionʟ-fst )
open import L.Coding.Environment {ℓ} Ωr using ( env )
open import L.Axioms.Basic {ℓ} Ωr using ( finSet; module FinOf )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
private
  pair-singleton : (a : V♯) → ⁅ a , a ⁆ ≡ ⁅ a ⁆s
  pair-singleton a = extensionality ⁅ a , a ⁆ ⁅ a ⁆s sub₁ sub₂
    where
    sub₁ : (z : V♯) → z ∈ᵗ ⁅ a , a ⁆ → z ∈ᵗ ⁅ a ⁆s
    sub₁ z h = recΩ (z ∈ ⁅ a ⁆s) (⊎-rec singl← singl←) (pair→ h)
    sub₂ : (z : V♯) → z ∈ᵗ ⁅ a ⁆s → z ∈ᵗ ⁅ a , a ⁆
    sub₂ z h = pair← ∣ inl (singl→ h) ∣♯

infixr 6 _∪_
_∪_ : V♯ → V♯ → V♯
A ∪ B = ⋃ ⁅ A , B ⁆
```

```agda
prL : {a b : V♯} → ⟨ isL a ⟩ → ⟨ isL b ⟩ → ⟨ isL (pr a b) ⟩
prL {a} {b} pa pb =
  subst (λ w → ⟨ isL w ⟩) (prʟ-fst (a , pa) (b , pb))
    (prʟ (a , pa) (b , pb) .snd)

tagL : (k : ℕ) {x : V♯} → ⟨ isL x ⟩ → ⟨ isL (VCode.mkTag k x) ⟩
tagL k px = prL (numL k) px
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {K : Type ℓ} (f : K → V♯) (h : (k : K) → ⟨ isL (f k) ⟩) where
```
</summary>
<div class="submodule-fold-content">

```agda
  codeTmL : ∀ {n} (t : Term K n) → ⟨ isL VCode.⌜ mapTm f t ⌝ᵗ ⟩
  codeTmL (con c) = tagL 0 (h c)
  codeTmL (var i) = tagL 1 (numL _)

  codeL : ∀ {n} (φ : Formula K n) → ⟨ isL VCode.⌜ mapFo f φ ⌝ ⟩
  codeL (t ∈̇ u)  = tagL 0  (prL (codeTmL t) (codeTmL u))
  codeL (t ≐ u)  = tagL 1  (prL (codeTmL t) (codeTmL u))
  codeL (φ ∧̇ ψ)  = tagL 2  (prL (codeL φ) (codeL ψ))
  codeL (φ ∨̇ ψ)  = tagL 3  (prL (codeL φ) (codeL ψ))
  codeL (φ ⇒̇ ψ)  = tagL 4  (prL (codeL φ) (codeL ψ))
  codeL ⊥̇        = tagL 5 (numL 0)
  codeL (∃̇ φ)    = tagL 6 (codeL φ)
  codeL (∀̇ φ)    = tagL 7 (codeL φ)
  codeL (∀̇∈ t φ) = tagL 8 (prL (codeTmL t) (codeL φ))
  codeL (∃̇∈ t φ) = tagL 9 (prL (codeTmL t) (codeL φ))
```

</div>
</details>

```agda
envIsFinSet : ∀ {n} (g : Fin n → V♯)
            → env g ≡ finSet n (λ i → pr (# (toℕ i)) (g i))
envIsFinSet g = refl

envL : (σ : V♯) (oσ : IsOrd σ) {n : ℕ} (g : Fin n → V♯)
     → ((i : Fin n) → pr (# (toℕ i)) (g i) ∈ᵗ Lset σ)
     → ⟨ isL (env g) ⟩
envL σ oσ {n} g h =
  subst (λ w → ⟨ isL w ⟩) (sym (envIsFinSet g))
    (FinOf.finSetL σ oσ n (λ i → pr (# (toℕ i)) (g i)) h)
```

```agda
sgl-out : (a x : V♯) → x ∈ᵗ ⁅ a ⁆s → x ≡ a
sgl-out a x h = singl→ h

sgl-in : (a x : V♯) → x ≡ a → x ∈ᵗ ⁅ a ⁆s
sgl-in a x e = singl← e

cup-out : (A B x : V♯) → x ∈ᵗ (A ∪ B) → ∥ (x ∈ᵗ A) ⊎ (x ∈ᵗ B) ∥♯[ ℓ ]
cup-out A B x h = bind♯ (⋃→ h) (λ t →
  map♯ (⊎-rec (λ e → inl (subst (x ∈ᵗ_) e (t .snd .snd)))
              (λ e → inr (subst (x ∈ᵗ_) e (t .snd .snd))))
       (pair→ (t .snd .fst)))

cup-inl : (A B x : V♯) → x ∈ᵗ A → x ∈ᵗ (A ∪ B)
cup-inl A B x h = ⋃← ∣ A , (pair← ∣ inl refl ∣♯ , h) ∣♯

cup-inr : (A B x : V♯) → x ∈ᵗ B → x ∈ᵗ (A ∪ B)
cup-inr A B x h = ⋃← ∣ B , (pair← ∣ inr refl ∣♯ , h) ∣♯

sglʟ : S → S
sglʟ a = pairʟ a a

sglʟ-fst : (a : S) → (sglʟ a) .fst ≡ ⁅ a .fst ⁆s
sglʟ-fst a = pairʟ-fst a a ∙ pair-singleton (a .fst)

cupʟ : S → S → S
cupʟ a b = unionʟ (pairʟ a b)

cupʟ-fst : (a b : S) → (cupʟ a b) .fst ≡ (a .fst ∪ b .fst)
cupʟ-fst a b = unionʟ-fst (pairʟ a b) ∙ cong (⋃_) (pairʟ-fst a b)

sglʟ-in : (a : S) (x : V♯) → x ≡ a .fst → x ∈ᵗ (sglʟ a) .fst
sglʟ-in a x e = subst (x ∈ᵗ_) (sym (sglʟ-fst a)) (sgl-in (a .fst) x e)

sglʟ-out : (a : S) (x : V♯) → x ∈ᵗ (sglʟ a) .fst → x ≡ a .fst
sglʟ-out a x h = sgl-out (a .fst) x (subst (x ∈ᵗ_) (sglʟ-fst a) h)

cupʟ-inl : (a b : S) (x : V♯) → x ∈ᵗ a .fst → x ∈ᵗ (cupʟ a b) .fst
cupʟ-inl a b x h = subst (x ∈ᵗ_) (sym (cupʟ-fst a b))
  (cup-inl (a .fst) (b .fst) x h)

cupʟ-inr : (a b : S) (x : V♯) → x ∈ᵗ b .fst → x ∈ᵗ (cupʟ a b) .fst
cupʟ-inr a b x h = subst (x ∈ᵗ_) (sym (cupʟ-fst a b))
  (cup-inr (a .fst) (b .fst) x h)

cupʟ-out : (a b : S) (x : V♯) → x ∈ᵗ (cupʟ a b) .fst
         → ∥ (x ∈ᵗ a .fst) ⊎ (x ∈ᵗ b .fst) ∥♯[ ℓ ]
cupʟ-out a b x h = cup-out (a .fst) (b .fst) x
  (subst (x ∈ᵗ_) (cupʟ-fst a b) h)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ' : Level} {K : Type ℓ'} where
```
</summary>
<div class="submodule-fold-content">

```agda
  tree : (∀ {m} → Formula K m → S) → ∀ {n} → Formula K n → S
  tree f φ@(t ∈̇ u)  = sglʟ (f φ)
  tree f φ@(t ≐ u)  = sglʟ (f φ)
  tree f φ@⊥̇        = sglʟ (f φ)
  tree f φ@(a ∧̇ b)  = cupʟ (sglʟ (f φ)) (cupʟ (tree f a) (tree f b))
  tree f φ@(a ∨̇ b)  = cupʟ (sglʟ (f φ)) (cupʟ (tree f a) (tree f b))
  tree f φ@(a ⇒̇ b)  = cupʟ (sglʟ (f φ)) (cupʟ (tree f a) (tree f b))
  tree f φ@(∃̇ a)    = cupʟ (sglʟ (f φ)) (tree f a)
  tree f φ@(∀̇ a)    = cupʟ (sglʟ (f φ)) (tree f a)
  tree f φ@(∀̇∈ t a) = cupʟ (sglʟ (f φ)) (tree f a)
  tree f φ@(∃̇∈ t a) = cupʟ (sglʟ (f φ)) (tree f a)

  Of : (f g : ∀ {m} → Formula K m → S) {n : ℕ} → Formula K n → V♯
     → Type (ℓ-max (ℓ-suc ℓ) ℓ')
  Of f g φ x = ∥ (Σ[ m ∶ ℕ ] Σ[ χ ∶ Formula K m ]
                   ((x ≡ (f χ) .fst)
                    × ((z : V♯) → z ∈ᵗ (tree g χ) .fst
                       → z ∈ᵗ (tree g φ) .fst))) ∥♯[ ℓ ]
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  private module _ (f g : ∀ {m} → Formula K m → S) where
```
</summary>
<div class="submodule-fold-content">

```agda
    one : ∀ {n} (φ : Formula K n) (x : V♯)
        → x ∈ᵗ (sglʟ (f φ)) .fst → Of f g φ x
    one {n} φ x h = ∣ n , φ , sglʟ-out (f φ) x h , (λ _ hz → hz) ∣♯

    wider : ∀ {n m} (φ : Formula K n) (χ : Formula K m) {x : V♯}
          → ((z : V♯) → z ∈ᵗ (tree g χ) .fst → z ∈ᵗ (tree g φ) .fst)
          → Of f g χ x → Of f g φ x
    wider _ _ s = map♯
      (λ t → t .fst , t .snd .fst , t .snd .snd .fst
           , (λ z hz → s z (t .snd .snd .snd z hz)))

    un : ∀ {n m} (φ : Formula K n) (a : Formula K m)
       → ((z : V♯) → z ∈ᵗ (cupʟ (sglʟ (g φ)) (tree g a)) .fst
          → z ∈ᵗ (tree g φ) .fst)
       → ((x : V♯) → x ∈ᵗ (tree f a) .fst → Of f g a x)
       → (x : V♯) → x ∈ᵗ (cupʟ (sglʟ (f φ)) (tree f a)) .fst → Of f g φ x
    un φ a into ra x h = bind♯ (cupʟ-out (sglʟ (f φ)) (tree f a) x h)
      (⊎-rec (λ e → one φ x e)
         (λ e → wider φ a
             (λ z hz → into z (cupʟ-inr (sglʟ (g φ)) (tree g a) z hz))
             (ra x e)))

    bin : ∀ {n m} (φ : Formula K n) (a b : Formula K m)
        → ((z : V♯)
           → z ∈ᵗ (cupʟ (sglʟ (g φ)) (cupʟ (tree g a) (tree g b))) .fst
           → z ∈ᵗ (tree g φ) .fst)
        → ((x : V♯) → x ∈ᵗ (tree f a) .fst → Of f g a x)
        → ((x : V♯) → x ∈ᵗ (tree f b) .fst → Of f g b x)
        → (x : V♯)
        → x ∈ᵗ (cupʟ (sglʟ (f φ)) (cupʟ (tree f a) (tree f b))) .fst
        → Of f g φ x
    bin φ a b into ra rb x h = bind♯ (cupʟ-out (sglʟ (f φ)) (cupʟ (tree f a) (tree f b)) x h)
      (⊎-rec (λ e → one φ x e)
         (λ e → bind♯ (cupʟ-out (tree f a) (tree f b) x e)
             (⊎-rec (λ ea → wider φ a (λ z hz → into z
                    (cupʟ-inr (sglʟ (g φ)) (cupʟ (tree g a) (tree g b)) z
                      (cupʟ-inl (tree g a) (tree g b) z hz)))
                    (ra x ea))
                (λ eb → wider φ b (λ z hz → into z
                    (cupʟ-inr (sglʟ (g φ)) (cupʟ (tree g a) (tree g b)) z
                      (cupʟ-inr (tree g a) (tree g b) z hz)))
                    (rb x eb)))))
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Parts (f : ∀ {m} → Formula K m → S) where
```
</summary>
<div class="submodule-fold-content">

```agda
    self : ∀ {n} (φ : Formula K n) → (f φ) .fst ∈ᵗ (tree f φ) .fst
    self φ@(t ∈̇ u)  = sglʟ-in (f φ) _ refl
    self φ@(t ≐ u)  = sglʟ-in (f φ) _ refl
    self φ@⊥̇        = sglʟ-in (f φ) _ refl
    self φ@(a ∧̇ b)  = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)
    self φ@(a ∨̇ b)  = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)
    self φ@(a ⇒̇ b)  = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)
    self φ@(∃̇ a)    = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)
    self φ@(∀̇ a)    = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)
    self φ@(∀̇∈ t a) = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)
    self φ@(∃̇∈ t a) = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)

    left : ∀ {n m} (χ : Formula K n) (a b : Formula K m) (z : V♯)
         → z ∈ᵗ (tree f a) .fst
         → z ∈ᵗ (cupʟ (sglʟ (f χ)) (cupʟ (tree f a) (tree f b))) .fst
    left χ a b z h = cupʟ-inr (sglʟ (f χ)) (cupʟ (tree f a) (tree f b)) z
                       (cupʟ-inl (tree f a) (tree f b) z h)

    right : ∀ {n m} (χ : Formula K n) (a b : Formula K m) (z : V♯)
          → z ∈ᵗ (tree f b) .fst
          → z ∈ᵗ (cupʟ (sglʟ (f χ)) (cupʟ (tree f a) (tree f b))) .fst
    right χ a b z h = cupʟ-inr (sglʟ (f χ)) (cupʟ (tree f a) (tree f b)) z
                        (cupʟ-inr (tree f a) (tree f b) z h)

    only : ∀ {n m} (χ : Formula K n) (a : Formula K m) (z : V♯)
         → z ∈ᵗ (tree f a) .fst
         → z ∈ᵗ (cupʟ (sglʟ (f χ)) (tree f a)) .fst
    only χ a z h = cupʟ-inr (sglʟ (f χ)) (tree f a) z h
```

</div>
</details>

```agda
  tree-inv : (f g : ∀ {m} → Formula K m → S)
           → ∀ {n} (φ : Formula K n) (x : V♯)
           → x ∈ᵗ (tree f φ) .fst → Of f g φ x
  tree-inv f g φ@(t ∈̇ u) = one f g φ
  tree-inv f g φ@(t ≐ u) = one f g φ
  tree-inv f g φ@⊥̇       = one f g φ
  tree-inv f g φ@(a ∧̇ b) = bin f g φ a b (λ _ hz → hz)
                             (tree-inv f g a) (tree-inv f g b)
  tree-inv f g φ@(a ∨̇ b) = bin f g φ a b (λ _ hz → hz)
                             (tree-inv f g a) (tree-inv f g b)
  tree-inv f g φ@(a ⇒̇ b) = bin f g φ a b (λ _ hz → hz)
                             (tree-inv f g a) (tree-inv f g b)
  tree-inv f g φ@(∃̇ a)    = un f g φ a (λ _ hz → hz) (tree-inv f g a)
  tree-inv f g φ@(∀̇ a)    = un f g φ a (λ _ hz → hz) (tree-inv f g a)
  tree-inv f g φ@(∀̇∈ t a) = un f g φ a (λ _ hz → hz) (tree-inv f g a)
  tree-inv f g φ@(∃̇∈ t a) = un f g φ a (λ _ hz → hz) (tree-inv f g a)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {K : Type ℓ} (f : K → V♯) (h : (k : K) → ⟨ isL (f k) ⟩) where
```
</summary>
<div class="submodule-fold-content">

```agda
  key : ∀ {n} → Formula K n → V♯
  key {n} φ = pr (# n) VCode.⌜ mapFo f φ ⌝

  keyL : ∀ {n} (φ : Formula K n) → ⟨ isL (key φ) ⟩
  keyL φ = prL (numL _) (codeL f h φ)

  private
    keyS : ∀ {m} → Formula K m → S
    keyS φ = key φ , keyL φ

  closure : ∀ {n} → Formula K n → V♯
  closure φ = (tree keyS φ) .fst

  closureL : ∀ {n} (φ : Formula K n) → ⟨ isL (closure φ) ⟩
  closureL φ = (tree keyS φ) .snd
```

```agda
  Inv : ∀ {n} → Formula K n → V♯ → Type (ℓ-suc ℓ)
  Inv φ x = Of keyS keyS φ x

  closure-inv : ∀ {n} (φ : Formula K n) (x : V♯)
              → x ∈ᵗ closure φ → Inv φ x
  closure-inv φ x hx = tree-inv keyS keyS φ x hx

  key∈closure : ∀ {n} (φ : Formula K n) → key φ ∈ᵗ closure φ
  key∈closure φ = Parts.self keyS φ
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (C : V♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
    BothSame : V♯ → V♯ → Type (ℓ-suc ℓ)
    BothSame ar p = (u v : V♯) → p ≡ pr u v
                  → pr ar u ∈ᵗ C × pr ar v ∈ᵗ C

    SecondSucc : V♯ → V♯ → Type (ℓ-suc ℓ)
    SecondSucc ar p = (u v : V♯) → p ≡ pr u v → pr (sucV ar) v ∈ᵗ C

    Concl : ℕ → V♯ → V♯ → Type (ℓ-suc ℓ)
    Concl 2  ar p = BothSame ar p
    Concl 3  ar p = BothSame ar p
    Concl 4  ar p = BothSame ar p
    Concl 6 ar p = pr (sucV ar) p ∈ᵗ C
    Concl 7 ar p = pr (sucV ar) p ∈ᵗ C
    Concl 8 ar p = SecondSucc ar p
    Concl 9 ar p = SecondSucc ar p
    Concl _  _  _ = ⊤*

    private
      Below : ∀ {n} → Formula K n → Type (ℓ-suc ℓ)
      Below φ = (z : V♯) → z ∈ᵗ closure φ → z ∈ᵗ C

      inC : ∀ {n m} (φ : Formula K n) (a : Formula K m)
          → Below φ → key a ∈ᵗ closure φ → {w : V♯} → key a ≡ w → w ∈ᵗ C
      inC φ a below mem q = subst (_∈ᵗ C) q (below (key a) mem)

      atTag : ∀ {m k : ℕ} {ar p : V♯} (j : ℕ) (q : V♯)
            → pr (# m) (VCode.mkTag j q) ≡ pr ar (pr (# k) p)
            → (j ≡ k) × ((# m ≡ ar) × (q ≡ p))
      atTag j q e = VCode.mkTag-inj (pr-inj e .snd) .fst
                  , (pr-inj e .fst , VCode.mkTag-inj (pr-inj e .snd) .snd)

      bothOf : ∀ {n m'} (φ' : Formula K n) (a b : Formula K m')
             → Below φ' → key a ∈ᵗ closure φ' → key b ∈ᵗ closure φ'
             → (ar p : V♯) → # m' ≡ ar
             → pr VCode.⌜ mapFo f a ⌝ VCode.⌜ mapFo f b ⌝ ≡ p
             → BothSame ar p
      bothOf φ' a b below ma mb ar p qa qp u v qu =
          inC φ' a below ma (cong₂ pr qa (pr-inj (qp ∙ qu) .fst))
        , inC φ' b below mb (cong₂ pr qa (pr-inj (qp ∙ qu) .snd))

      oneOf : ∀ {n m'} (φ' : Formula K n) (a : Formula K m')
            → Below φ' → key a ∈ᵗ closure φ'
            → (ar p : V♯) → # m' ≡ ar → VCode.⌜ mapFo f a ⌝ ≡ p
            → pr ar p ∈ᵗ C
      oneOf φ' a below ma ar p qa qp = inC φ' a below ma (cong₂ pr qa qp)

      upOf : ∀ {n m'} (φ' : Formula K n) (a : Formula K (suc m'))
           → Below φ' → key a ∈ᵗ closure φ'
           → (ar p : V♯) → # m' ≡ ar → VCode.⌜ mapFo f a ⌝ ≡ p
           → pr (sucV ar) p ∈ᵗ C
      upOf φ' a below ma ar p qa qp =
        inC φ' a below ma (cong₂ pr (cong sucV qa) qp)

      sndUpOf : ∀ {n m'} (φ' : Formula K n) (t : Term K m')
                (a : Formula K (suc m'))
              → Below φ' → key a ∈ᵗ closure φ'
              → (ar p : V♯) → # m' ≡ ar
              → pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapFo f a ⌝ ≡ p
              → SecondSucc ar p
      sndUpOf φ' t a below ma ar p qa qp u v qu =
        inC φ' a below ma (cong₂ pr (cong sucV qa) (pr-inj (qp ∙ qu) .snd))

      left : ∀ {n m'} (φ' : Formula K n) (a b : Formula K m')
           → key a ∈ᵗ (cupʟ (sglʟ (keyS φ'))
                              (cupʟ (tree keyS a) (tree keyS b))) .fst
      left φ' a b = Parts.left keyS φ' a b (key a) (key∈closure a)

      right : ∀ {n m'} (φ' : Formula K n) (a b : Formula K m')
            → key b ∈ᵗ (cupʟ (sglʟ (keyS φ'))
                               (cupʟ (tree keyS a) (tree keyS b))) .fst
      right φ' a b = Parts.right keyS φ' a b (key b) (key∈closure b)

      only : ∀ {n m'} (φ' : Formula K n) (a : Formula K m')
           → key a ∈ᵗ (cupʟ (sglʟ (keyS φ')) (tree keyS a)) .fst
      only φ' a = Parts.only keyS φ' a (key a) (key∈closure a)

    byTag : ∀ {m} (φ : Formula K m) (k : ℕ) (ar p : V♯)
          → Below φ → key φ ≡ pr ar (pr (# k) p) → Concl k ar p
    byTag (t ∈̇ u) k ar p below eq = subst (λ j → Concl j ar p)
      (atTag 0 (pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapTm f u ⌝ᵗ) eq .fst) tt*
    byTag (t ≐ u) k ar p below eq = subst (λ j → Concl j ar p)
      (atTag 1 (pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapTm f u ⌝ᵗ) eq .fst) tt*
    byTag ⊥̇ k ar p below eq = subst (λ j → Concl j ar p)
      (atTag 5 (# 0) eq .fst) tt*
    byTag φ@(a ∧̇ b) k ar p below eq =
      let r = atTag 2 (pr VCode.⌜ mapFo f a ⌝ VCode.⌜ mapFo f b ⌝) eq in
      subst (λ j → Concl j ar p) (r .fst)
        (bothOf φ a b below (left φ a b) (right φ a b) ar p
          (r .snd .fst) (r .snd .snd))
    byTag φ@(a ∨̇ b) k ar p below eq =
      let r = atTag 3 (pr VCode.⌜ mapFo f a ⌝ VCode.⌜ mapFo f b ⌝) eq in
      subst (λ j → Concl j ar p) (r .fst)
        (bothOf φ a b below (left φ a b) (right φ a b) ar p
          (r .snd .fst) (r .snd .snd))
    byTag φ@(a ⇒̇ b) k ar p below eq =
      let r = atTag 4 (pr VCode.⌜ mapFo f a ⌝ VCode.⌜ mapFo f b ⌝) eq in
      subst (λ j → Concl j ar p) (r .fst)
        (bothOf φ a b below (left φ a b) (right φ a b) ar p
          (r .snd .fst) (r .snd .snd))
    byTag φ@(∃̇ a) k ar p below eq =
      let r = atTag 6 VCode.⌜ mapFo f a ⌝ eq in
      subst (λ j → Concl j ar p) (r .fst)
        (upOf φ a below (only φ a) ar p (r .snd .fst) (r .snd .snd))
    byTag φ@(∀̇ a) k ar p below eq =
      let r = atTag 7 VCode.⌜ mapFo f a ⌝ eq in
      subst (λ j → Concl j ar p) (r .fst)
        (upOf φ a below (only φ a) ar p (r .snd .fst) (r .snd .snd))
    byTag φ@(∀̇∈ t a) k ar p below eq =
      let r = atTag 8 (pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapFo f a ⌝) eq in
      subst (λ j → Concl j ar p) (r .fst)
        (sndUpOf φ t a below (only φ a) ar p (r .snd .fst) (r .snd .snd))
    byTag φ@(∃̇∈ t a) k ar p below eq =
      let r = atTag 9 (pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapFo f a ⌝) eq in
      subst (λ j → Concl j ar p) (r .fst)
        (sndUpOf φ t a below (only φ a) ar p (r .snd .fst) (r .snd .snd))
```

</div>
</details>

</div>
</details>

