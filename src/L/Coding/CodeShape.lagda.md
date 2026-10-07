```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Recognizing well-formed constructor keys
<!--zh-->
# 良构构造子键的识别
<!--ja-->
# 整形式な構成子キーの認識
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter defines `shapedAt`{.Agda}, a bounded formula saying that every member of a set is a well-formed key, an arity paired with one of the ten constructor tags and the data that the tag calls for. It proves in both directions that satisfying `shapedAt`{.Agda} is equivalent to an explicit description of each member, recovers and constructs term codes, and shows that the subformula closure of a formula is well shaped. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章定义 `shapedAt`{.Agda}，这是一条有界公式，说一个集合的每个成员都是良构的键，即元数与十种构造子标签之一以及该标签所需数据配成的对。本章对两个方向证明：满足 `shapedAt`{.Agda} 等价于对每个成员的显式刻画；本章还恢复并构造项的码，并证明一条公式的子公式闭包是良构的。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は有界な論理式 `shapedAt`{.Agda} を定義する。これは、集合のすべての要素が整形式の鍵、すなわちアリティと十個の構成子のタグの一つ、およびそのタグが求めるデータとの対であることを述べる。`shapedAt`{.Agda} を満たすことが各要素の明示的な記述と同値であることを両方向に証明し、項の符号を復元し構成し、論理式の部分式の閉包が整形式であることを示す。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.CodeShape {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊤̇; ⊥̇
        ; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Constructions {ℓ} Ωr using ( #_; sucV )
open import V.Coding {ℓ} Ωr using ( pr; #mono; module VCode )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Coding.Expressions {ℓ} Ωr using ( tagAtL; tagAtL-adequate; arityTagAtL; arityTagAtL-adequate; arityTagPairAtL; arityTagPairAtL-adequate; numL )
open import L.Coding.Closure {ℓ} Ωr using ( closedAt; binShapeAt; unShapeAt; bothSameAt; oneSameAt; oneSuccAt; succSndAt; binSameClosed-out; unSameClosed-out; unSuccClosed-out; binSuccClosed-out )
open import L.Coding.CodeConstructibility {ℓ} Ωr using ( key; codeL; codeTmL; closure-inv )
open import L.Coding.SubformulaClosure {ℓ} Ωr using ( clo )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
open import L.Ordinal {ℓ} Ωr using ( ∈#-elim )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Data.Sum using () renaming ( map to sumMap )
open import Cubical.Data.FinData.Properties using ( fromℕ'; toFromId'; toℕ<n )

open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} where
```
</summary>
<div class="submodule-fold-content">

```agda
  binForm : ℕ → Formula S (4 + n) → Formula S (suc n)
  binForm k rel = ∃̇ (∃̇ (∃̇ (arityTagPairAtL
    (suc (suc (suc zero))) (suc (suc zero)) k (suc zero) zero ∧̇ rel)))

  unForm : ℕ → Formula S (3 + n) → Formula S (suc n)
  unForm k rel = ∃̇ (∃̇ (arityTagAtL (suc (suc zero)) (suc zero) k zero ∧̇ rel))
```
</div>
</details>

```agda
isTmAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
isTmAt t N A = ∃̇ (tagAtL (suc t) 0 zero ∧̇ (var zero ∈̇ var (suc A)))
            ∨̇ ∃̇ (tagAtL (suc t) 1 zero ∧̇ (var zero ∈̇ var (suc N)))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} where
```
</summary>
<div class="submodule-fold-content">

```agda
  bothTm fstTm : Fin n → Formula S (4 + n)
  bothTm A = isTmAt (suc zero) (suc (suc zero)) (suc (suc (suc (suc A))))
          ∧̇ isTmAt zero (suc (suc zero)) (suc (suc (suc (suc A))))
  fstTm  A = isTmAt (suc zero) (suc (suc zero)) (suc (suc (suc (suc A))))

  noneB : Formula S (4 + n)
  noneB = ⊤̇ {n = 4 + n}

  zeroPay noneU : Formula S (3 + n)
  zeroPay = var zero ≐ con (numeralL 0)
  noneU   = ⊤̇ {n = 3 + n}

  shapes : Fin n → Formula S (suc n)
  shapes A = binForm 0 (bothTm A) ∨̇ (binForm 1 (bothTm A)
           ∨̇ (binForm 2 noneB ∨̇ (binForm 3 noneB ∨̇ (binForm 4 noneB
           ∨̇ (unForm 5 zeroPay ∨̇ (unForm 6 noneU ∨̇ (unForm 7 noneU
           ∨̇ (binForm 8 (fstTm A) ∨̇ binForm 9 (fstTm A)))))))))

  shapedAt : Fin n → Fin n → Formula S n
  shapedAt C A = ∀̇∈ (var C) (shapes A)
```
</div>
</details>

```agda
BinWit : ∀ {n} → ℕ → Formula S (4 + n) → Vec S n → S → Type (ℓ-suc ℓ)
BinWit k rel γ c = Σ[ N ∶ S ] (Σ[ a ∶ S ] (Σ[ b ∶ S ]
  ((c .fst ≡ pr (N .fst) (pr (# k) (pr (a .fst) (b .fst))))
   × ⟨ (b ∷ a ∷ N ∷ c ∷ γ) ⊨ rel ⟩♯)))

UnWit : ∀ {n} → ℕ → Formula S (3 + n) → Vec S n → S → Type (ℓ-suc ℓ)
UnWit k rel γ c = Σ[ N ∶ S ] (Σ[ a ∶ S ]
  ((c .fst ≡ pr (N .fst) (pr (# k) (a .fst))) × ⟨ (a ∷ N ∷ c ∷ γ) ⊨ rel ⟩♯))

binForm-out : ∀ {n} (k : ℕ) (rel : Formula S (4 + n)) (γ : Vec S n) (c : S)
            → ⟨ (c ∷ γ) ⊨ binForm k rel ⟩♯ → ∥ BinWit k rel γ c ∥♯[ ℓ ]
binForm-out k rel γ c h = bind♯ h (λ hN → bind♯ (hN .snd) (λ ha → map♯
    (λ hb → hN .fst , (ha .fst , (hb .fst , (subst ⟨_⟩♯
       (arityTagPairAtL-adequate (suc (suc (suc zero))) (suc (suc zero)) k
          (suc zero) zero (hb .fst ∷ ha .fst ∷ hN .fst ∷ c ∷ γ)) (hb .snd .fst)
       , hb .snd .snd))))
    (ha .snd)))

unForm-out : ∀ {n} (k : ℕ) (rel : Formula S (3 + n)) (γ : Vec S n) (c : S)
           → ⟨ (c ∷ γ) ⊨ unForm k rel ⟩♯ → ∥ UnWit k rel γ c ∥♯[ ℓ ]
unForm-out k rel γ c h = bind♯ h (λ hN → map♯
  (λ ha → hN .fst , (ha .fst , (subst ⟨_⟩♯
     (arityTagAtL-adequate (suc (suc zero)) (suc zero) k zero
        (ha .fst ∷ hN .fst ∷ c ∷ γ)) (ha .snd .fst) , ha .snd .snd)))
  (hN .snd))

ShapeWit : ∀ {n} → Fin n → Vec S n → S → Type (ℓ-suc ℓ)
ShapeWit A γ c =
    BinWit 0 (bothTm A) γ c ⊎ (BinWit 1 (bothTm A) γ c
  ⊎ (BinWit 2 noneB γ c ⊎ (BinWit 3 noneB γ c ⊎ (BinWit 4 noneB γ c
  ⊎ (UnWit 5 zeroPay γ c ⊎ (UnWit 6 noneU γ c ⊎ (UnWit 7 noneU γ c
  ⊎ (BinWit 8 (fstTm A) γ c ⊎ BinWit 9 (fstTm A) γ c))))))))

private
  sum-out : {A B C D : Type (ℓ-suc ℓ)}
          → (A → ∥ C ∥♯[ ℓ ]) → (B → ∥ D ∥♯[ ℓ ]) → ∥ A ⊎ B ∥♯[ ℓ ] → ∥ C ⊎ D ∥♯[ ℓ ]
  sum-out f g t = bind♯ t
    (⊎-rec (λ x → map♯ inl (f x)) (λ y → map♯ inr (g y)))

  sum-in : {A B C D : Type (ℓ-suc ℓ)}
         → (A → C) → (B → D) → A ⊎ B → ∥ C ⊎ D ∥♯[ ℓ ]
  sum-in f g x = ∣ sumMap f g x ∣♯

shaped-out : ∀ {n} (C A : Fin n) (γ : Vec S n) → ⟨ γ ⊨ shapedAt C A ⟩♯
           → (c : S) → ⟨ c ∈ˢ lookup C γ ⟩♯ → ∥ ShapeWit A γ c ∥♯[ ℓ ]
shaped-out C A γ h c c∈ = read (h c c∈)
  where
  read : ⟨ (c ∷ γ) ⊨ shapes A ⟩♯ → ∥ ShapeWit A γ c ∥♯[ ℓ ]
  read =
    sum-out (binForm-out 0 (bothTm A) γ c)
    (sum-out (binForm-out 1 (bothTm A) γ c)
    (sum-out (binForm-out 2 noneB γ c)
    (sum-out (binForm-out 3 noneB γ c)
    (sum-out (binForm-out 4 noneB γ c)
    (sum-out (unForm-out 5 zeroPay γ c)
    (sum-out (unForm-out 6 noneU γ c)
    (sum-out (unForm-out 7 noneU γ c)
    (sum-out (binForm-out 8 (fstTm A) γ c)
    (binForm-out 9 (fstTm A) γ c)))))))))
```

```agda
binForm-in : ∀ {n} (k : ℕ) (rel : Formula S (4 + n)) (γ : Vec S n) (c : S)
           → BinWit k rel γ c → ⟨ (c ∷ γ) ⊨ binForm k rel ⟩♯
binForm-in k rel γ c (N , (a , (b , (e , hr)))) =
  ∣ N , ∣ a , ∣ b , (subst ⟨_⟩♯ (sym (arityTagPairAtL-adequate
     (suc (suc (suc zero))) (suc (suc zero)) k (suc zero) zero
     (b ∷ a ∷ N ∷ c ∷ γ))) e , hr) ∣♯ ∣♯ ∣♯

unForm-in : ∀ {n} (k : ℕ) (rel : Formula S (3 + n)) (γ : Vec S n) (c : S)
          → UnWit k rel γ c → ⟨ (c ∷ γ) ⊨ unForm k rel ⟩♯
unForm-in k rel γ c (N , (a , (e , hr))) =
  ∣ N , ∣ a , (subst ⟨_⟩♯ (sym (arityTagAtL-adequate
     (suc (suc zero)) (suc zero) k zero (a ∷ N ∷ c ∷ γ))) e , hr) ∣♯ ∣♯
```

```agda
shaped-in : ∀ {n} (C A : Fin n) (γ : Vec S n)
          → ((c : S) → ⟨ c ∈ˢ lookup C γ ⟩♯ → ∥ ShapeWit A γ c ∥♯[ ℓ ])
          → ⟨ γ ⊨ shapedAt C A ⟩♯
shaped-in C A γ g c c∈ = recΩ ((c ∷ γ) ⊨ shapes A) fill (g c c∈)
  where
  fill : ShapeWit A γ c → ⟨ (c ∷ γ) ⊨ shapes A ⟩♯
  fill =
    sum-in (binForm-in 0 (bothTm A) γ c)
    (sum-in (binForm-in 1 (bothTm A) γ c)
    (sum-in (binForm-in 2 noneB γ c)
    (sum-in (binForm-in 3 noneB γ c)
    (sum-in (binForm-in 4 noneB γ c)
    (sum-in (unForm-in 5 zeroPay γ c)
    (sum-in (unForm-in 6 noneU γ c)
    (sum-in (unForm-in 7 noneU γ c)
    (sum-in (binForm-in 8 (fstTm A) γ c)
    (binForm-in 9 (fstTm A) γ c)))))))))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {K : Type ℓ} (f : K → V♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  TmWit : ℕ → V♯ → Type (ℓ-suc ℓ)
  TmWit n x = Σ[ t ∶ Term K n ] (VCode.⌜ mapTm f t ⌝ᵗ ≡ x)

  Onto : ∀ {m} → Fin m → Vec S m → Type (ℓ-suc ℓ)
  Onto A γ = (y : V♯) → y ∈ᵗ (lookup A γ) .fst → ∥ Σ[ c ∶ K ] (f c ≡ y) ∥♯[ ℓ ]

  tmCon : ∀ {m} (t N A : Fin m) (γ : Vec S m) (n : ℕ) → Onto A γ
        → ⟨ γ ⊨ ∃̇ (tagAtL (suc t) 0 zero ∧̇ (var zero ∈̇ var (suc A))) ⟩♯
        → ∥ TmWit n ((lookup t γ) .fst) ∥♯[ ℓ ]
  tmCon t N A γ n onto h = bind♯ h go
    where
    go : Σ[ y ∶ S ] (⟨ (y ∷ γ) ⊨ tagAtL (suc t) 0 zero ⟩♯ × (y .fst ∈ᵗ (lookup A γ) .fst))
       → ∥ TmWit n ((lookup t γ) .fst) ∥♯[ ℓ ]
    go (y , (hy , y∈)) = map♯
      (λ { (c , qc) → con c
         , ( cong (VCode.mkTag 0) qc ∙ sym
             (subst ⟨_⟩♯ (tagAtL-adequate (suc t) 0 zero (y ∷ γ)) hy) ) })
      (onto (y .fst) y∈)

  tmVar : ∀ {m} (t N A : Fin m) (γ : Vec S m) (n : ℕ)
        → (lookup N γ) .fst ≡ # n
        → ⟨ γ ⊨ ∃̇ (tagAtL (suc t) 1 zero ∧̇ (var zero ∈̇ var (suc N))) ⟩♯
        → ∥ TmWit n ((lookup t γ) .fst) ∥♯[ ℓ ]
  tmVar t N A γ n qN h = bind♯ h go
    where
    go : Σ[ z ∶ S ] (⟨ (z ∷ γ) ⊨ tagAtL (suc t) 1 zero ⟩♯ × (z .fst ∈ᵗ (lookup N γ) .fst))
       → ∥ TmWit n ((lookup t γ) .fst) ∥♯[ ℓ ]
    go (z , (hz , z∈)) = map♯
      (λ { (j , (j<n , ez)) →
        var (fromℕ' n j j<n)
        , ( cong (VCode.mkTag 1) (cong #_ (toFromId' n j j<n) ∙ sym ez)
          ∙ sym (subst ⟨_⟩♯ (tagAtL-adequate (suc t) 1 zero (z ∷ γ)) hz) ) })
      (∈#-elim n (z .fst) (subst (λ w → z .fst ∈ᵗ w) qN z∈))

  isTmAt-decode : ∀ {m} (t N A : Fin m) (γ : Vec S m) (n : ℕ)
                → (lookup N γ) .fst ≡ # n → Onto A γ
                → ⟨ γ ⊨ isTmAt t N A ⟩♯ → ∥ TmWit n ((lookup t γ) .fst) ∥♯[ ℓ ]
  isTmAt-decode t N A γ n qN onto h = bind♯ h
    (⊎-rec (λ h₀ → tmCon t N A γ n onto h₀)
           (λ h₁ → tmVar t N A γ n qN h₁))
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
  isTmAt-in : ∀ {m} (t N A : Fin m) (γ : Vec S m) (n : ℕ)
            → (lookup N γ) .fst ≡ # n
            → ((c : K) → f c ∈ᵗ (lookup A γ) .fst)
            → TmWit f n ((lookup t γ) .fst) → ⟨ γ ⊨ isTmAt t N A ⟩♯
  isTmAt-in t N A γ n qN into (con c , e) = ∣ inl ∣ y
    , ( subst ⟨_⟩♯ (sym (tagAtL-adequate (suc t) 0 zero (y ∷ γ))) (sym e)
      , into c ) ∣♯ ∣♯
    where
    y : S
    y = f c , h c
  isTmAt-in t N A γ n qN into (var i , e) = ∣ inr ∣ z
    , ( subst ⟨_⟩♯ (sym (tagAtL-adequate (suc t) 1 zero (z ∷ γ)))
          (sym e ∙ cong (VCode.mkTag 1) (sym (numeralL-fst (toℕ i))))
      , subst (λ w → z .fst ∈ᵗ w) (sym qN)
          (subst (λ w → w ∈ᵗ (# n)) (sym (numeralL-fst (toℕ i)))
            (#mono (toℕ i) n (toℕ<n i))) ) ∣♯ ∣♯
    where
    z : S
    z = numeralL (toℕ i)
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Peel {m : ℕ} (C A : Fin m) (γ : Vec S m)
            (hcl : ⟨ γ ⊨ closedAt C ⟩♯) (hsh : ⟨ γ ⊨ shapedAt C A ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    D : V♯
    D = (lookup C γ) .fst

  BinSame BinSucc : ℕ → S → Type (ℓ-suc ℓ)
  BinSame k c = Σ[ N ∶ S ] (Σ[ a ∶ S ] (Σ[ b ∶ S ]
    ((c .fst ≡ pr (N .fst) (pr (# k) (pr (a .fst) (b .fst))))
     × (pr (N .fst) (a .fst) ∈ᵗ D × pr (N .fst) (b .fst) ∈ᵗ D))))
  BinSucc k c = Σ[ N ∶ S ] (Σ[ a ∶ S ] (Σ[ b ∶ S ]
    ((c .fst ≡ pr (N .fst) (pr (# k) (pr (a .fst) (b .fst))))
     × (⟨ (a ∷ N ∷ c ∷ γ) ⊨ isTmAt zero (suc zero) (suc (suc (suc A))) ⟩♯
        × (pr (sucV (N .fst)) (b .fst) ∈ᵗ D)))))

  UnSame UnSucc : ℕ → S → Type (ℓ-suc ℓ)
  UnSame k c = Σ[ N ∶ S ] (Σ[ a ∶ S ]
    ((c .fst ≡ pr (N .fst) (pr (# k) (a .fst))) × (pr (N .fst) (a .fst) ∈ᵗ D)))
  UnSucc k c = Σ[ N ∶ S ] (Σ[ a ∶ S ]
    ((c .fst ≡ pr (N .fst) (pr (# k) (a .fst))) × (pr (sucV (N .fst)) (a .fst) ∈ᵗ D)))

  PeelWit : S → Type (ℓ-suc ℓ)
  PeelWit c =
      BinWit 0 (bothTm A) γ c ⊎ (BinWit 1 (bothTm A) γ c
    ⊎ (BinSame 2 c ⊎ (BinSame 3 c ⊎ (BinSame 4 c
    ⊎ (UnWit 5 zeroPay γ c ⊎ (UnSucc 6 c ⊎ (UnSucc 7 c
    ⊎ (BinSucc 8 c ⊎ BinSucc 9 c))))))))

  peel : (c : S) → ⟨ c ∈ˢ lookup C γ ⟩♯ → ∥ PeelWit c ∥♯[ ℓ ]
  peel c c∈ = map♯ fill (shaped-out C A γ hsh c c∈)
    where
    bs : (k : ℕ) → ⟨ γ ⊨ binShapeAt C k (bothSameAt C) ⟩♯ → BinWit k noneB γ c
       → BinSame k c
    bs k h (N , (a , (b , (e , _)))) =
      N , (a , (b , (e , binSameClosed-out C k γ h c N a b c∈ e)))

    us : (k : ℕ) → ⟨ γ ⊨ unShapeAt C k (oneSameAt C) ⟩♯ → UnWit k noneU γ c
       → UnSame k c
    us k h (N , (a , (e , _))) =
      N , (a , (e , unSameClosed-out C k γ h c N a c∈ e))

    uz : (k : ℕ) → ⟨ γ ⊨ unShapeAt C k (oneSuccAt C) ⟩♯ → UnWit k noneU γ c
       → UnSucc k c
    uz k h (N , (a , (e , _))) =
      N , (a , (e , unSuccClosed-out C k γ h c N a c∈ e))

    bz : (k : ℕ) → ⟨ γ ⊨ binShapeAt C k (succSndAt C) ⟩♯ → BinWit k (fstTm A) γ c
       → BinSucc k c
    bz k h (N , (a , (b , (e , hr)))) =
      N , (a , (b , (e , (hr , binSuccClosed-out C k γ h c N a b c∈ e))))

    fill : ShapeWit A γ c → PeelWit c
    fill =
      sumMap id
      (sumMap id
      (sumMap (bs 2 (hcl .fst))
      (sumMap (bs 3 (hcl .snd .fst))
      (sumMap (bs 4 (hcl .snd .snd .fst))
      (sumMap id
      (sumMap (uz 6 (hcl .snd .snd .snd .fst))
      (sumMap (uz 7 (hcl .snd .snd .snd .snd .fst))
      (sumMap (bz 8 (hcl .snd .snd .snd .snd .snd .fst))
      (bz 9 (hcl .snd .snd .snd .snd .snd .snd))))))))))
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
  private
    cd : ∀ {n} → Formula K n → S
    cd φ = VCode.⌜ mapFo f φ ⌝ , codeL f h φ

    ct : ∀ {n} → Term K n → S
    ct t = VCode.⌜ mapTm f t ⌝ᵗ , codeTmL f h t

    nn : ℕ → S
    nn n = # n , numL n

    tw : ∀ {n} (t : Term K n) → TmWit f n ((ct t) .fst)
    tw t = t , refl

  closureShaped : ∀ {n m} (φ : Formula K n) (A : Fin m) (γ : Vec S m)
                → ((k : K) → f k ∈ᵗ (lookup A γ) .fst)
                → ⟨ (clo f h φ ∷ γ) ⊨ shapedAt zero (suc A) ⟩♯
  closureShaped φ A γ into = shaped-in zero (suc A) (clo f h φ ∷ γ)
    (λ c c∈ → map♯ (λ { (_ , ψ , q , _) → go ψ c q })
      (closure-inv f h φ (c .fst) c∈))
    where
    tm1 : ∀ {k} (t : Term K k) (b c : S)
        → ⟨ (b ∷ ct t ∷ nn k ∷ c ∷ clo f h φ ∷ γ)
            ⊨ isTmAt (suc zero) (suc (suc zero))
                (suc (suc (suc (suc (suc A))))) ⟩♯
    tm1 {k} t b c = isTmAt-in f h (suc zero) (suc (suc zero))
      (suc (suc (suc (suc (suc A)))))
      (b ∷ ct t ∷ nn k ∷ c ∷ clo f h φ ∷ γ) k refl into (tw t)

    tm0 : ∀ {k} (u : Term K k) (a c : S)
        → ⟨ (ct u ∷ a ∷ nn k ∷ c ∷ clo f h φ ∷ γ)
            ⊨ isTmAt zero (suc (suc zero))
                (suc (suc (suc (suc (suc A))))) ⟩♯
    tm0 {k} u a c = isTmAt-in f h zero (suc (suc zero))
      (suc (suc (suc (suc (suc A)))))
      (ct u ∷ a ∷ nn k ∷ c ∷ clo f h φ ∷ γ) k refl into (tw u)

    go : ∀ {k} (ψ : Formula K k) (c : S) → c .fst ≡ key f h ψ
       → ShapeWit (suc A) (clo f h φ ∷ γ) c
    go {k} (t ∈̇ u) c q =
      inl (nn k , (ct t , (ct u , (q , (tm1 t (ct u) c , tm0 u (ct t) c)))))
    go {k} (t ≐ u) c q =
      inr (inl
        (nn k , (ct t , (ct u , (q , (tm1 t (ct u) c , tm0 u (ct t) c))))))
    go {k} (a ∧̇ b) c q = inr (inr (inl (nn k , (cd a , (cd b , (q , (λ z → z)))))))
    go {k} (a ∨̇ b) c q =
      inr (inr (inr (inl (nn k , (cd a , (cd b , (q , (λ z → z))))))))
    go {k} (a ⇒̇ b) c q =
      inr (inr (inr (inr (inl (nn k , (cd a , (cd b , (q , (λ z → z)))))))))
    go {k} ⊥̇ c q =
      inr (inr (inr (inr (inr (inl (nn k , (nn 0 , (q , sym (numeralL-fst 0)))))))))
    go {k} (∃̇ a) c q =
      inr (inr (inr (inr (inr (inr (inl (nn k , (cd a , (q , (λ z → z))))))))))
    go {k} (∀̇ a) c q =
      inr (inr (inr (inr (inr (inr (inr (inl (nn k , (cd a , (q , (λ z → z)))))))))))
    go {k} (∀̇∈ t a) c q =
      inr (inr (inr (inr (inr (inr (inr (inr (inl
        (nn k , (ct t , (cd a , (q , tm1 t (cd a) c))))))))))))
    go {k} (∃̇∈ t a) c q =
      inr (inr (inr (inr (inr (inr (inr (inr (inr
        (nn k , (ct t , (cd a , (q , tm1 t (cd a) c))))))))))))
```
</div>
</details>
