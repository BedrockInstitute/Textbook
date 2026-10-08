```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Formula expressions for coded recursion
<!--zh-->
# 码化递归所用的公式表达式
<!--ja-->
# 符号化再帰のための論理式表現
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter builds inside the constructible universe the bounded formulas that a coded satisfaction recursion needs: readers for tagged pairs (`tagAtL`{.Agda}, `tagPairAtL`{.Agda}) and for two-layer arity keys, the description `extAt`{.Agda} of a set by extension, and the formulas `envSetAt`{.Agda}, `sucAtL`{.Agda} and `consAtL`{.Agda} for environment sets, successors and environment extension. Each comes with an adequacy theorem identifying its satisfaction in the model with the corresponding fact about ambient pairs. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙内部构造码化满足关系递归所需的有界公式：带标签之对的读式 (`tagAtL`{.Agda}、`tagPairAtL`{.Agda}) 与两层元数键的读式，按外延描述集合的 `extAt`{.Agda}，以及分别对应环境集、后继与环境扩张的 `envSetAt`{.Agda}、`sucAtL`{.Agda} 和 `consAtL`{.Agda}。每条公式都附有充分性定理，把它在模型中的满足关系等同于关于外围有序对的相应事实。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能宇宙の内部で、符号化された充足関係の再帰が必要とする有界な論理式を構成する。タグ付きの対の読解式 (`tagAtL`{.Agda}、`tagPairAtL`{.Agda}) と二層のアリティ鍵の読解式、集合を外延で記述する `extAt`{.Agda}、そして環境の集合、後者、環境の拡張にそれぞれ対応する `envSetAt`{.Agda}、`sucAtL`{.Agda}、`consAtL`{.Agda} である。いずれも、モデルでのその充足関係を周囲の対についての対応する事実と同一視する妥当性定理を伴う。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.Expressions {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; hProp♯≡; ∣_∣♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; Formula; var; con; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∀̇_; ∃̇∈ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Constructions {ℓ} Ωr using ( #_; sucV )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import FOL.Manipulation.ConstantBounding using ( BoundedFo )
open import L.Absoluteness {ℓ} Ωr using ( InL; liftFo; transferFo )
open import L.Coding.Environment {ℓ} Ωr
  using ( sucAt; Δ₀-sucAt; sucAt-adequate; consAt; Δ₀-consAt; consAt-adequate
        ; env; cons; shiftPairAt; sgl0At; pair0At; tag0At )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
open import L.Coding.Model {ℓ} Ωr
  using ( PairIs; lookup-fst; prʟ; prʟ-fst; prAtL; prAtL-adequate; envOverAt
        ; Container; container )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open ZFStructure 𝒮ʟ using ( S )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ ; ⟦_⟧ᵐ to ⟦_⟧ )
```

```agda
i0 : ∀ {k} → Fin (suc k)
i0 = zero
i1 : ∀ {k} → Fin (suc (suc k))
i1 = suc i0
i2 : ∀ {k} → Fin (suc (suc (suc k)))
i2 = suc i1
i3 : ∀ {k} → Fin (suc (suc (suc (suc k))))
i3 = suc i2
i4 : ∀ {k} → Fin (suc (suc (suc (suc (suc k)))))
i4 = suc i3
i5 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc k))))))
i5 = suc i4
i6 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc (suc k)))))))
i6 = suc i5
i7 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc (suc (suc k))))))))
i7 = suc i6

sh2 : ∀ {n} → Fin n → Fin (suc (suc n))
sh2 i = suc (suc i)
sh3 : ∀ {n} → Fin n → Fin (suc (suc (suc n)))
sh3 i = suc (suc (suc i))
sh4 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc n))))
sh4 i = suc (suc (suc (suc i)))
sh5 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc (suc n)))))
sh5 i = suc (suc (suc (suc (suc i))))
sh6 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc (suc (suc n))))))
sh6 i = suc (suc (suc (suc (suc (suc i)))))

sh : ∀ {m} (k : ℕ) → Fin m → Fin (k + m)
sh 0 i = i
sh (suc k) i = suc (sh k i)

i8 : ∀ {j} → Fin (9 + j)
i8 = suc i7
i9 : ∀ {j} → Fin (10 + j)
i9 = suc i8
i10 : ∀ {j} → Fin (11 + j)
i10 = suc i9
i11 : ∀ {j} → Fin (12 + j)
i11 = suc i10
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PairExpression where
```
</summary>
<div class="submodule-fold-content">

```agda
  data Expr (n : ℕ) : Type (ℓ-suc ℓ) where
    slot : Fin n → Expr n
    literal : S → Expr n
    numeral : ℕ → Expr n
    pair : Expr n → Expr n → Expr n

  value : ∀ {n} → Expr n → (Fin n → V♯) → V♯
  value (slot i) γ = γ i
  value (literal a) γ = a .fst
  value (numeral k) γ = # k
  value (pair a b) γ = pr (value a γ) (value b γ)

  element : ∀ {n} → Expr n → (Fin n → S) → S
  element (slot i) γ = γ i
  element (literal a) γ = a
  element (numeral k) γ = numeralL k
  element (pair a b) γ = prʟ (element a γ) (element b γ)

  element-fst : ∀ {n} (e : Expr n) (γ : Fin n → S)
              → (element e γ) .fst ≡ value e (λ i → (γ i) .fst)
  element-fst (slot i) γ = refl
  element-fst (literal a) γ = refl
  element-fst (numeral k) γ = numeralL-fst k
  element-fst (pair a b) γ = prʟ-fst (element a γ) (element b γ)
    ∙ cong₂ pr (element-fst a γ) (element-fst b γ)

  lift3 : ∀ {n m} → (Fin n → Fin m) → Fin n → Fin (3 + m)
  lift3 ρ i = suc (suc (suc (ρ i)))

  read : ∀ {n m} → Expr n → (Fin n → Fin m) → Fin m → Formula S m
  read (slot i) ρ q = var q ≐ var (ρ i)
  read (literal a) ρ q = var q ≐ con a
  read (numeral k) ρ q = var q ≐ con (numeralL k)
  read (pair a b) ρ q = ∃̇∈ (var q) (∃̇∈ (var zero) (∃̇∈ (var (suc zero))
    (prAtL (suc (suc (suc q))) (suc zero) zero
      ∧̇ (read a (lift3 ρ) (suc zero) ∧̇ read b (lift3 ρ) zero))))

  out : ∀ {n m} (e : Expr n) (ρ : Fin n → Fin m) (q : Fin m) (γ : Vec S m)
       → ⟨ γ ⊨ read e ρ q ⟩♯ → (lookup q γ) .fst ≡ value e (λ i → (lookup (ρ i) γ) .fst)
  out (slot i) ρ q γ h = h
  out (literal a) ρ q γ h = h
  out (numeral k) ρ q γ h = h ∙ numeralL-fst k
  out (pair a b) ρ q γ h = recΩ
    (PairIs ((lookup q γ) .fst) (value (pair a b) (λ i → (lookup (ρ i) γ) .fst)))
    (λ t₁ → recΩ
      (PairIs ((lookup q γ) .fst) (value (pair a b) (λ i → (lookup (ρ i) γ) .fst)))
      (λ t₂ → recΩ
        (PairIs ((lookup q γ) .fst) (value (pair a b) (λ i → (lookup (ρ i) γ) .fst)))
        (λ t₃ →
          subst ⟨_⟩♯ (prAtL-adequate (suc (suc (suc q))) (suc zero) zero
                        (t₃ .fst ∷ t₂ .fst ∷ t₁ .fst ∷ γ)) (t₃ .snd .snd .fst)
          ∙ cong₂ pr (out a (lift3 ρ) (suc zero) (t₃ .fst ∷ t₂ .fst ∷ t₁ .fst ∷ γ)
                        (t₃ .snd .snd .snd .fst))
                     (out b (lift3 ρ) zero (t₃ .fst ∷ t₂ .fst ∷ t₁ .fst ∷ γ)
                        (t₃ .snd .snd .snd .snd)))
        (t₂ .snd .snd))
      (t₁ .snd .snd))
    h

  into : ∀ {n m} (e : Expr n) (ρ : Fin n → Fin m) (q : Fin m) (γ : Vec S m)
        → (lookup q γ) .fst ≡ value e (λ i → (lookup (ρ i) γ) .fst) → ⟨ γ ⊨ read e ρ q ⟩♯
  into (slot i) ρ q γ h = h
  into (literal a) ρ q γ h = h
  into (numeral k) ρ q γ h = h ∙ sym (numeralL-fst k)
  into {n} {m} (pair a b) ρ q γ h = ∣ s , c .snd .fst , ∣ u , c .snd .snd .fst ,
    ∣ v , c .snd .snd .snd ,
      subst ⟨_⟩♯ (sym (prAtL-adequate (suc (suc (suc q))) (suc zero) zero δ)) e
      , into a (lift3 ρ) (suc zero) δ (element-fst a η)
      , into b (lift3 ρ) zero δ (element-fst b η) ∣♯ ∣♯ ∣♯
    where
    η : Fin n → S
    η i = lookup (ρ i) γ
    u v : S
    u = element a η
    v = element b η
    e : (lookup q γ) .fst ≡ pr (u .fst) (v .fst)
    e = h ∙ sym (cong₂ pr (element-fst a η) (element-fst b η))
    c : Container (lookup q γ) u v
    c = container (lookup q γ) u v e
    s : S
    s = c .fst
    δ : Vec S (suc (suc (suc m)))
    δ = v ∷ u ∷ s ∷ γ

  adequate : ∀ {n m} (e : Expr n) (ρ : Fin n → Fin m) (q : Fin m) (γ : Vec S m)
            → (γ ⊨ read e ρ q) ≡ PairIs ((lookup q γ) .fst) (value e (λ i → (lookup (ρ i) γ) .fst))
  adequate e ρ q γ = hProp♯≡ (out e ρ q γ) (into e ρ q γ)

  member : ∀ {n} → Expr n → Term S n → Formula S n
  member e C = ∃̇∈ C (read e suc zero)

  member-out : ∀ {n} (e : Expr n) (C : Term S n) (γ : Vec S n)
              → ⟨ γ ⊨ member e C ⟩♯ → value e (λ i → (lookup i γ) .fst) ∈ᵗ (⟦ C ⟧ γ) .fst
  member-out e C γ = recΩ (value e (λ i → (lookup i γ) .fst) ∈ (⟦ C ⟧ γ) .fst)
    (λ t → subst (_∈ᵗ (⟦ C ⟧ γ) .fst) (out e suc zero (t .fst ∷ γ) (t .snd .snd)) (t .snd .fst))

  member-in : ∀ {n} (e : Expr n) (C : Term S n) (γ : Vec S n)
             → value e (λ i → (lookup i γ) .fst) ∈ᵗ (⟦ C ⟧ γ) .fst → ⟨ γ ⊨ member e C ⟩♯
  member-in e C γ h = ∣ x , h , into e suc zero (x ∷ γ) refl ∣♯
    where
    x : S
    x = value e (λ i → (lookup i γ) .fst) , isL-trans h ((⟦ C ⟧ γ) .snd)
```

</div>
</details>

```agda
tagAtL : ∀ {n} → Fin n → ℕ → Fin n → Formula S n
tagAtL s k x = PairExpression.read
  (PairExpression.pair (PairExpression.numeral k) (PairExpression.slot x)) id s

tagAtL-adequate : ∀ {n} (s : Fin n) (k : ℕ) (x : Fin n) (γ : Vec S n)
  → (γ ⊨ tagAtL s k x)
  ≡ PairIs ((lookup s γ) .fst) (pr (# k) ((lookup x γ) .fst))
tagAtL-adequate s k x γ = PairExpression.adequate
  (PairExpression.pair (PairExpression.numeral k) (PairExpression.slot x)) id s γ

tagPairAtL : ∀ {n} → Fin n → ℕ → Fin n → Fin n → Formula S n
tagPairAtL s k a b = PairExpression.read
  (PairExpression.pair (PairExpression.numeral k)
    (PairExpression.pair (PairExpression.slot a) (PairExpression.slot b))) id s

tagPairAtL-adequate : ∀ {n} (s : Fin n) (k : ℕ) (a b : Fin n) (γ : Vec S n)
  → (γ ⊨ tagPairAtL s k a b)
  ≡ PairIs ((lookup s γ) .fst)
      (pr (# k) (pr ((lookup a γ) .fst) ((lookup b γ) .fst)))
tagPairAtL-adequate s k a b γ = PairExpression.adequate
  (PairExpression.pair (PairExpression.numeral k)
    (PairExpression.pair (PairExpression.slot a) (PairExpression.slot b))) id s γ
```

```agda
extAt : ∀ {n} → Fin n → Formula S (suc n) → Formula S n
extAt y φ = ∀̇ ((var zero ∈̇ var (suc y)) ⇒̇ φ)
         ∧̇ ∀̇ (φ ⇒̇ (var zero ∈̇ var (suc y)))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (y : Fin n) (φ : Formula S (suc n)) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  extAt-out : ⟨ γ ⊨ extAt y φ ⟩♯ → (z : S)
            → z .fst ∈ᵗ (lookup y γ) .fst → ⟨ (z ∷ γ) ⊨ φ ⟩♯
  extAt-out h = h .fst

  extAt-in : ⟨ γ ⊨ extAt y φ ⟩♯ → (z : S)
           → ⟨ (z ∷ γ) ⊨ φ ⟩♯ → z .fst ∈ᵗ (lookup y γ) .fst
  extAt-in h = h .snd

  extAt-in-both : ((z : S) → z .fst ∈ᵗ (lookup y γ) .fst → ⟨ (z ∷ γ) ⊨ φ ⟩♯)
                → ((z : S) → ⟨ (z ∷ γ) ⊨ φ ⟩♯ → z .fst ∈ᵗ (lookup y γ) .fst)
                → ⟨ γ ⊨ extAt y φ ⟩♯
  extAt-in-both f g = f , g
```

</div>
</details>

```agda
arityTagPairAtL : ∀ {n} → Fin n → Fin n → ℕ → Fin n → Fin n → Formula S n
arityTagPairAtL c ar k a b = PairExpression.read
  (PairExpression.pair (PairExpression.slot ar)
    (PairExpression.pair (PairExpression.numeral k)
      (PairExpression.pair (PairExpression.slot a) (PairExpression.slot b)))) id c

arityTagPairAtL-adequate : ∀ {n} (c ar : Fin n) (k : ℕ) (a b : Fin n) (γ : Vec S n)
  → (γ ⊨ arityTagPairAtL c ar k a b)
  ≡ PairIs ((lookup c γ) .fst)
      (pr ((lookup ar γ) .fst)
        (pr (# k) (pr ((lookup a γ) .fst) ((lookup b γ) .fst))))
arityTagPairAtL-adequate c ar k a b γ = PairExpression.adequate
  (PairExpression.pair (PairExpression.slot ar)
    (PairExpression.pair (PairExpression.numeral k)
      (PairExpression.pair (PairExpression.slot a) (PairExpression.slot b)))) id c γ

arityTagAtL : ∀ {n} → Fin n → Fin n → ℕ → Fin n → Formula S n
arityTagAtL c ar k a = PairExpression.read
  (PairExpression.pair (PairExpression.slot ar)
    (PairExpression.pair (PairExpression.numeral k) (PairExpression.slot a))) id c

arityTagAtL-adequate : ∀ {n} (c ar : Fin n) (k : ℕ) (a : Fin n) (γ : Vec S n)
  → (γ ⊨ arityTagAtL c ar k a)
  ≡ PairIs ((lookup c γ) .fst)
      (pr ((lookup ar γ) .fst) (pr (# k) ((lookup a γ) .fst)))
arityTagAtL-adequate c ar k a γ = PairExpression.adequate
  (PairExpression.pair (PairExpression.slot ar)
    (PairExpression.pair (PairExpression.numeral k) (PairExpression.slot a))) id c γ
```

```agda
envSetAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
envSetAt E ar B = extAt E (envOverAt zero (suc ar) (suc B))
```

```agda
sucAtL : ∀ {n} → Fin n → Fin n → Formula S n
sucAtL i j = liftFo (sucAt i j) _

sucAtL-adequate : ∀ {n} (i j : Fin n) (γ : Vec S n)
  → (γ ⊨ sucAtL i j) ≡ PairIs ((lookup j γ) .fst) (sucV ((lookup i γ) .fst))
sucAtL-adequate i j γ =
    transferFo (sucAt i j) _ (Δ₀-sucAt i j) γ
  ∙ sucAt-adequate i j (map (λ p → p .fst) γ)
  ∙ cong₂ PairIs (lookup-fst j γ) (cong sucV (lookup-fst i γ))
```

```agda
numL : (k : ℕ) → InL (# k)
numL k = subst (λ w → ⟨ isL w ⟩) (numeralL-fst k) (numeralL k .snd)

numS : ℕ → S
numS k = # k , numL k

numS-fst : (k : ℕ) → (numS k) .fst ≡ # k
numS-fst k = refl

memS : (A : S) (z : V♯) → z ∈ᵗ A .fst → S
memS A z h = z , isL-trans h (A .snd)

memS-fst : (A : S) (z : V♯) (h : z ∈ᵗ A .fst) → (memS A z h) .fst ≡ z
memS-fst A z h = refl

private
  bddSgl0 : ∀ {n} (k : Fin n) → BoundedFo InL (sgl0At k)
  bddSgl0 k = (_ , (_ , _)) , (_ , (_ , _))

  bddPair0 : ∀ {n} (k j : Fin n) → BoundedFo InL (pair0At k j)
  bddPair0 k j = (_ , (_ , _)) , ((_ , _) , (_ , ((_ , _) , (_ , _))))

  bddTag0 : ∀ {n} (s x : Fin n) → BoundedFo InL (tag0At s x)
  bddTag0 {n} s x =
      (_ , bddSgl0 {suc n} zero)
    , ( (_ , bddPair0 {suc n} zero (suc x))
      , (_ , (bddSgl0 {suc n} zero , bddPair0 {suc n} zero (suc x))) )

  bddShift : ∀ {n} (p' p : Fin n) → BoundedFo InL (shiftPairAt p' p)
  bddShift p' p = _

  bddCons : ∀ {n} (e' m e : Fin n) → BoundedFo InL (consAt e' m e)
  bddCons {n} e' m e =
      (_ , bddTag0 {suc n} zero (suc m))
    , ( (_ , (_ , bddShift {suc (suc n)} zero (suc zero)))
      , (_ , ( bddTag0 {suc n} zero (suc m)
             , (_ , bddShift {suc (suc n)} (suc zero) zero) )) )

consAtL : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
consAtL e' m e = liftFo (consAt e' m e) (bddCons e' m e)

consAtL-adequate : ∀ {n} (e' m e : Fin n) (γ : Vec S n)
  {k : ℕ} (g : Fin k → V♯)
  → (lookup e γ) .fst ≡ env g
  → (γ ⊨ consAtL e' m e)
  ≡ PairIs ((lookup e' γ) .fst) (env (cons ((lookup m γ) .fst) g))
consAtL-adequate e' m e γ g hE =
    transferFo (consAt e' m e) (bddCons e' m e) (Δ₀-consAt e' m e) γ
  ∙ consAt-adequate e' m e (map (λ p → p .fst) γ) g
      (lookup-fst e γ ∙ hE)
  ∙ cong₂ PairIs (lookup-fst e' γ)
      (cong (λ w → env (cons w g)) (lookup-fst m γ))
```
