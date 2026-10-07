```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Coding formulas over the constructible model
<!--zh-->
# 可构造模型上的公式符号化
<!--ja-->
# 構成可能モデル上の論理式の符号化
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter carries the pair and graph readers over to the constructible universe, whose elements are sets paired with a proof of constructibility, and proves adequacy for `prAtL`{.Agda}, graph application, single-valuedness and domain. It assembles `envOverAt`{.Agda}, the predicate saying that a set is an environment over a given domain into a given range, and shows with `codeBridge`{.Agda} that coding a formula inside the model projects to coding it in the cumulative hierarchy. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把配对与图的读式搬到可构造宇宙上，其元素是带有可构造性证明的集合，并对 `prAtL`{.Agda}、图的作用、单值性和定义域证明充分性定理。本章还组装出 `envOverAt`{.Agda}，即「某个集合是给定定义域到给定值域上的环境」这一谓词，并用 `codeBridge`{.Agda} 证明在模型内部对公式的编码，投影后就是在累积层级中对它的编码。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は対とグラフの読解式を構成可能宇宙へ移す。構成可能宇宙の要素は、構成可能性の証明を伴う集合である。`prAtL`{.Agda}、グラフの適用、一価性、定義域について妥当性定理を示す。さらに、ある集合が与えられた定義域から与えられた値域への環境であることを述べる述語 `envOverAt`{.Agda} を組み立て、モデル内部での論理式の符号化が射影すると累積階層での符号化になることを `codeBridge`{.Agda} で示す。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.Model {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇
        ; ∀̇_; ∀̇∈; ∃̇_; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo )
import FOL.Absoluteness
import FOL.Coding
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; extensionality; Path♯; nullPath )
open import V.Constructions {ℓ} Ωr using ( ⁅_,_⁆; pair→; pair←; ⁅_⁆s; singl→; singl← )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; #-inj′; module VCode )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Absoluteness {ℓ} Ωr using ( liftFo; transferFo )
open import L.Coding.PairFormulas {ℓ} Ωr
  using ( prAt; Δ₀-prAt; prAt-adequate; ∈pair-introL; ∈pair-introR )
open import L.Axioms.Numerals {ℓ} Ωr
  using ( numeralL; numeralL-fst; pairʟ; pairʟ-fst )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ ; ⟦_⟧ᵐ to ⟦_⟧ )
```

```agda
lookup-fst : ∀ {n} (i : Fin n) (γ : Vec S n)
           → lookup i (map (λ p → p .fst) γ) ≡ (lookup i γ) .fst
lookup-fst zero    (x ∷ γ) = refl
lookup-fst (suc i) (x ∷ γ) = lookup-fst i γ
```

```agda
PairIs : V♯ → V♯ → Ω♯ ℓ
PairIs a p = Path♯ a p , nullPath a p

prAtL : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
prAtL q u v = liftFo (prAt q u v) _

prAtL-adequate : ∀ {n} (q u v : Fin n) (γ : Vec S n)
  → (γ ⊨ prAtL q u v)
  ≡ PairIs ((lookup q γ) .fst) (pr ((lookup u γ) .fst) ((lookup v γ) .fst))
prAtL-adequate q u v γ =
    transferFo (prAt q u v) _ (Δ₀-prAt q u v) γ
  ∙ prAt-adequate q u v (map (λ p → p .fst) γ)
  ∙ cong₂ PairIs (lookup-fst q γ)
      (cong₂ pr (lookup-fst u γ) (lookup-fst v γ))
```

```agda
private
  appTerm : ∀ {n} → Term S n → Fin n → Fin n → Formula S n
  appTerm F x y = ∃̇∈ F (prAtL zero (suc x) (suc y))

  appTerm-adequate : ∀ {n} (F : Term S n) (x y : Fin n) (γ : Vec S n)
    → (γ ⊨ appTerm F x y)
    ≡ (pr ((lookup x γ) .fst) ((lookup y γ) .fst) ∈ (⟦ F ⟧ γ) .fst)
  appTerm-adequate F x y γ = hProp♯≡ fwd bwd
    where
    a : V♯
    a = (lookup x γ) .fst
    b : V♯
    b = (lookup y γ) .fst
    G : S
    G = ⟦ F ⟧ γ

    read : (z : S) → ⟨ (z ∷ γ) ⊨ prAtL zero (suc x) (suc y) ⟩♯ → z .fst ≡ pr a b
    read z h = subst ⟨_⟩♯ (prAtL-adequate zero (suc x) (suc y) (z ∷ γ)) h

    fwd : ⟨ γ ⊨ appTerm F x y ⟩♯ → pr a b ∈ᵗ G .fst
    fwd = recΩ (pr a b ∈ G .fst)
      (λ t → subst (_∈ᵗ G .fst) (read (t .fst) (t .snd .snd)) (t .snd .fst))

    zS : pr a b ∈ᵗ G .fst → S
    zS h = pr a b , isL-trans {x = G .fst} {y = pr a b} h (G .snd)

    bwd : pr a b ∈ᵗ G .fst → ⟨ γ ⊨ appTerm F x y ⟩♯
    bwd h = ∣ zS h , (h , subst ⟨_⟩♯
        (sym (prAtL-adequate zero (suc x) (suc y) (zS h ∷ γ))) refl) ∣♯

appAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
appAt f = appTerm (var f)

appAt-adequate : ∀ {n} (f x y : Fin n) (γ : Vec S n)
  → (γ ⊨ appAt f x y)
  ≡ (pr ((lookup x γ) .fst) ((lookup y γ) .fst) ∈ (lookup f γ) .fst)
appAt-adequate f = appTerm-adequate (var f)
```

```agda
appC : ∀ {n} → S → Fin n → Fin n → Formula S n
appC F = appTerm (con F)

appC-adequate : ∀ {n} (F : S) (x y : Fin n) (γ : Vec S n)
  → (γ ⊨ appC F x y)
  ≡ (pr ((lookup x γ) .fst) ((lookup y γ) .fst) ∈ F .fst)
appC-adequate F = appTerm-adequate (con F)
```

```agda
svAt : ∀ {n} → Fin n → Formula S n
svAt f = ∀̇ (∀̇ (∀̇ (
      appAt (suc (suc (suc f))) (suc (suc zero)) (suc zero)
  ⇒̇ (appAt (suc (suc (suc f))) (suc (suc zero)) zero
  ⇒̇ (var (suc zero) ≐ var zero)))))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (f : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Holds : S → S → Type (ℓ-suc ℓ)
    Holds x y = pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst

    at : (x y y' : S)
       → ((y' ∷ y ∷ x ∷ γ) ⊨ appAt (suc (suc (suc f))) (suc (suc zero)) (suc zero))
       ≡ (pr (x .fst) (y .fst) ∈ (lookup f γ) .fst)
    at x y y' = appAt-adequate (suc (suc (suc f))) (suc (suc zero)) (suc zero)
                  (y' ∷ y ∷ x ∷ γ)

    at' : (x y y' : S)
        → ((y' ∷ y ∷ x ∷ γ) ⊨ appAt (suc (suc (suc f))) (suc (suc zero)) zero)
        ≡ (pr (x .fst) (y' .fst) ∈ (lookup f γ) .fst)
    at' x y y' = appAt-adequate (suc (suc (suc f))) (suc (suc zero)) zero
                   (y' ∷ y ∷ x ∷ γ)

  svAt-out : ⟨ γ ⊨ svAt f ⟩♯
           → (x y y' : S) → Holds x y → Holds x y' → y .fst ≡ y' .fst
  svAt-out h x y y' p q = h x y y'
    (subst ⟨_⟩♯ (sym (at x y y')) p) (subst ⟨_⟩♯ (sym (at' x y y')) q)

  svAt-in : ((x y y' : S) → Holds x y → Holds x y' → y .fst ≡ y' .fst)
          → ⟨ γ ⊨ svAt f ⟩♯
  svAt-in h x y y' p q = h x y y'
    (subst ⟨_⟩♯ (at x y y') p) (subst ⟨_⟩♯ (at' x y y') q)
```

</div>
</details>

```agda
inDomAt : ∀ {n} → Fin n → Fin n → Formula S n
inDomAt f x = ∃̇ (appAt (suc f) (suc x) zero)

inDomAt-adequate : ∀ {n} (f x : Fin n) (γ : Vec S n)
  → (γ ⊨ inDomAt f x)
  ≡ (∃̃[ y ∶ S ] (pr ((lookup x γ) .fst) (y .fst) ∈ (lookup f γ) .fst))
inDomAt-adequate f x γ =
  cong (λ (P : S → Ω♯ ℓ) → ∃̃[ y ∶ S ] P y)
       (funExt (λ y → appAt-adequate (suc f) (suc x) zero (y ∷ γ)))

domAt : ∀ {n} → Fin n → Fin n → Formula S n
domAt f d = ∀̇ ( (inDomAt (suc f) zero ⇒̇ (var zero ∈̇ var (suc d)))
             ∧̇ ((var zero ∈̇ var (suc d)) ⇒̇ inDomAt (suc f) zero) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (f d : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    step : (x : S)
         → ((x ∷ γ) ⊨ inDomAt (suc f) zero)
         ≡ (∃̃[ y ∶ S ] (pr (x .fst) (y .fst) ∈ (lookup f γ) .fst))
    step x = inDomAt-adequate (suc f) zero (x ∷ γ)

  domAt-out : ⟨ γ ⊨ domAt f d ⟩♯ → (x y : S)
            → pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst
            → x .fst ∈ᵗ (lookup d γ) .fst
  domAt-out h x y p = h x .fst (subst ⟨_⟩♯ (sym (step x)) ∣ y , p ∣♯)

  domAt-in : ⟨ γ ⊨ domAt f d ⟩♯ → (x : S) → x .fst ∈ᵗ (lookup d γ) .fst
           → ∥ (Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst)) ∥♯[ ℓ ]
  domAt-in h x m = subst ⟨_⟩♯ (step x) (h x .snd m)

  domAt-intro : ((x : S)
                 → (∥ (Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst)) ∥♯[ ℓ ]
                    → x .fst ∈ᵗ (lookup d γ) .fst)
                 × (x .fst ∈ᵗ (lookup d γ) .fst
                    → ∥ (Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst)) ∥♯[ ℓ ]))
              → ⟨ γ ⊨ domAt f d ⟩♯
  domAt-intro g x = (λ h → g x .fst (subst ⟨_⟩♯ (step x) h))
                  , (λ m → subst ⟨_⟩♯ (sym (step x)) (g x .snd m))
```

</div>
</details>

```agda
private
  pair-singleton : (a : V♯) → ⁅ a , a ⁆ ≡ ⁅ a ⁆s
  pair-singleton a = extensionality ⁅ a , a ⁆ ⁅ a ⁆s sub₁ sub₂
    where
    sub₁ : (z : V♯) → z ∈ᵗ ⁅ a , a ⁆ → z ∈ᵗ ⁅ a ⁆s
    sub₁ z h = recΩ (z ∈ ⁅ a ⁆s) (⊎-rec singl← singl←) (pair→ h)
    sub₂ : (z : V♯) → z ∈ᵗ ⁅ a ⁆s → z ∈ᵗ ⁅ a , a ⁆
    sub₂ z h = pair← ∣ inl (singl→ h) ∣♯
```

```agda
prʟ : S → S → S
prʟ a b = pairʟ (pairʟ a a) (pairʟ a b)

prʟ-fst : (a b : S) → (prʟ a b) .fst ≡ pr (a .fst) (b .fst)
prʟ-fst a b =
    pairʟ-fst (pairʟ a a) (pairʟ a b)
  ∙ cong₂ ⁅_,_⁆ (pairʟ-fst a a ∙ pair-singleton (a .fst)) (pairʟ-fst a b)
```

```agda
prʟ-inj : {a b c d : S} → prʟ a b ≡ prʟ c d → (a ≡ c) × (b ≡ d)
prʟ-inj {a} {b} {c} {d} e =
    Σ≡Prop (λ v → (isL v) .snd) (pr-inj q .fst)
  , Σ≡Prop (λ v → (isL v) .snd) (pr-inj q .snd)
  where
  q : pr (a .fst) (b .fst) ≡ pr (c .fst) (d .fst)
  q = sym (prʟ-fst a b) ∙ cong (λ p → p .fst) e ∙ prʟ-fst c d

numeralL-inj : {j k : ℕ} → numeralL j ≡ numeralL k → j ≡ k
numeralL-inj {j} {k} e =
  #-inj′ (sym (numeralL-fst j) ∙ cong (λ p → p .fst) e ∙ numeralL-fst k)
```

```agda
module LCode = FOL.Coding {ℓ} 𝒮ʟ prʟ prʟ-inj numeralL numeralL-inj

tagBridge : (k : ℕ) (x : S) → (LCode.mkTag k x) .fst ≡ VCode.mkTag k (x .fst)
tagBridge k x = prʟ-fst (numeralL k) x ∙ cong₂ pr (numeralL-fst k) refl

codeBridgeTm : ∀ {n} (t : Term S n) → (LCode.⌜ t ⌝ᵗ) .fst ≡ VCode.⌜ mapTm (λ p → p .fst) t ⌝ᵗ
codeBridgeTm (con c) = tagBridge 0 c
codeBridgeTm (var i) =
  tagBridge 1 (numeralL (toℕ i)) ∙ cong (VCode.mkTag 1) (numeralL-fst (toℕ i))

codeBridge : ∀ {n} (φ : Formula S n) → (LCode.⌜ φ ⌝) .fst ≡ VCode.⌜ mapFo (λ p → p .fst) φ ⌝
codeBridge (t ∈̇ u) = tagBridge 0 _ ∙ cong (VCode.mkTag 0)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridgeTm t) (codeBridgeTm u))
codeBridge (t ≐ u) = tagBridge 1 _ ∙ cong (VCode.mkTag 1)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridgeTm t) (codeBridgeTm u))
codeBridge (a ∧̇ b) = tagBridge 2 _ ∙ cong (VCode.mkTag 2)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridge a) (codeBridge b))
codeBridge (a ∨̇ b) = tagBridge 3 _ ∙ cong (VCode.mkTag 3)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridge a) (codeBridge b))
codeBridge (a ⇒̇ b) = tagBridge 4 _ ∙ cong (VCode.mkTag 4)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridge a) (codeBridge b))
codeBridge ⊥̇       = tagBridge 5 _ ∙ cong (VCode.mkTag 5) (numeralL-fst 0)
codeBridge (∃̇ a)   = tagBridge 6 _ ∙ cong (VCode.mkTag 6) (codeBridge a)
codeBridge (∀̇ a)   = tagBridge 7 _ ∙ cong (VCode.mkTag 7) (codeBridge a)
codeBridge (∀̇∈ t a) = tagBridge 8 _ ∙ cong (VCode.mkTag 8)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridgeTm t) (codeBridge a))
codeBridge (∃̇∈ t a) = tagBridge 9 _ ∙ cong (VCode.mkTag 9)
  (prʟ-fst _ _ ∙ cong₂ pr (codeBridgeTm t) (codeBridge a))
```

```agda
valuesInAt : ∀ {n} → Fin n → Fin n → Formula S n
valuesInAt f B = ∀̇ (∀̇ ( appAt (suc (suc f)) (suc zero) zero
                     ⇒̇ (var zero ∈̇ var (suc (suc B))) ))

valuesInAt-out : ∀ {n} (f B : Fin n) (γ : Vec S n)
               → ⟨ γ ⊨ valuesInAt f B ⟩♯ → (x y : S)
               → pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst
               → y .fst ∈ᵗ (lookup B γ) .fst
valuesInAt-out f B γ h x y p = h x y
  (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc f)) (suc zero) zero (y ∷ x ∷ γ))) p)

pairsInAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
pairsInAt e d B =
  ∀̇∈ (var e) (∃̇∈ (var (suc d)) (∃̇∈ (var (suc (suc B)))
    (prAtL (suc (suc zero)) (suc zero) zero)))

pairsIn-out : ∀ {n} (e d B : Fin n) (γ : Vec S n) → ⟨ γ ⊨ pairsInAt e d B ⟩♯
            → (s : S) → s .fst ∈ᵗ (lookup e γ) .fst
            → ∥ (Σ[ u ∶ S ] (Σ[ v ∶ S ]
                  ((u .fst ∈ᵗ (lookup d γ) .fst)
                   × ((v .fst ∈ᵗ (lookup B γ) .fst)
                      × (s .fst ≡ pr (u .fst) (v .fst)))))) ∥♯[ ℓ ]
pairsIn-out e d B γ h s s∈ = bind♯ (h s s∈) (λ t →
  map♯ (λ r → t .fst , (r .fst , (t .snd .fst , (r .snd .fst ,
         subst ⟨_⟩♯ (prAtL-adequate (suc (suc zero)) (suc zero) zero
                       (r .fst ∷ t .fst ∷ s ∷ γ)) (r .snd .snd)))))
       (t .snd .snd))

pairsIn-in : ∀ {n} (e d B : Fin n) (γ : Vec S n)
           → ((s : S) → s .fst ∈ᵗ (lookup e γ) .fst
              → ∥ (Σ[ u ∶ S ] (Σ[ v ∶ S ]
                    ((u .fst ∈ᵗ (lookup d γ) .fst)
                     × ((v .fst ∈ᵗ (lookup B γ) .fst)
                        × (s .fst ≡ pr (u .fst) (v .fst)))))) ∥♯[ ℓ ])
           → ⟨ γ ⊨ pairsInAt e d B ⟩♯
pairsIn-in e d B γ k s s∈ = map♯
  (λ t → t .fst , (t .snd .snd .fst , ∣ t .snd .fst , (t .snd .snd .snd .fst ,
     subst ⟨_⟩♯ (sym (prAtL-adequate (suc (suc zero)) (suc zero) zero
                        (t .snd .fst ∷ t .fst ∷ s ∷ γ))) (t .snd .snd .snd .snd)) ∣♯))
  (k s s∈)

envOverAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
envOverAt e d B =
  svAt e ∧̇ (domAt e d ∧̇ (valuesInAt e B ∧̇ pairsInAt e d B))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (e d B : Fin n) (γ : Vec S n) (h : ⟨ γ ⊨ envOverAt e d B ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  envOver-sv     : ⟨ γ ⊨ svAt e ⟩♯
  envOver-sv     = h .fst
  envOver-dom    : ⟨ γ ⊨ domAt e d ⟩♯
  envOver-dom    = h .snd .fst
  envOver-values : ⟨ γ ⊨ valuesInAt e B ⟩♯
  envOver-values = h .snd .snd .fst
  envOver-pairs  : ⟨ γ ⊨ pairsInAt e d B ⟩♯
  envOver-pairs  = h .snd .snd .snd
```

</div>
</details>

```agda
valuesInAt-in : ∀ {n} (f B : Fin n) (γ : Vec S n)
              → ((x y : S) → pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst
                 → y .fst ∈ᵗ (lookup B γ) .fst)
              → ⟨ γ ⊨ valuesInAt f B ⟩♯
valuesInAt-in f B γ k x y hp = k x y
  (subst ⟨_⟩♯ (appAt-adequate (suc (suc f)) (suc zero) zero (y ∷ x ∷ γ)) hp)

envOverAt-transport : ∀ {n n'} (γ : Vec S n) (γ' : Vec S n')
                      (e d B : Fin n) (e' d' B' : Fin n')
                    → (lookup e γ) .fst ≡ (lookup e' γ') .fst
                    → (lookup d γ) .fst ≡ (lookup d' γ') .fst
                    → (lookup B γ) .fst ≡ (lookup B' γ') .fst
                    → ⟨ γ ⊨ envOverAt e d B ⟩♯ → ⟨ γ' ⊨ envOverAt e' d' B' ⟩♯
envOverAt-transport γ γ' e d B e' d' B' qe qd qb h =
    svAt-in e' γ' (λ x y y' p q →
      svAt-out e γ (envOver-sv e d B γ h) x y y'
        (subst ⟨_⟩♯ (sym (at x y)) p) (subst ⟨_⟩♯ (sym (at x y')) q))
  , ( domAt-intro e' d' γ'
      (λ x → (λ m → subst (x .fst ∈ᵗ_) qd
                (recΩ (x .fst ∈ (lookup d γ) .fst)
                  (λ t → domAt-out e d γ (envOver-dom e d B γ h) x (t .fst)
                           (subst ⟨_⟩♯ (sym (at x (t .fst))) (t .snd)))
                  m))
            , (λ hx → map♯ (λ t → t .fst , subst ⟨_⟩♯ (at x (t .fst)) (t .snd))
                (domAt-in e d γ (envOver-dom e d B γ h) x
                  (subst (x .fst ∈ᵗ_) (sym qd) hx))))
    , ( valuesInAt-in e' B' γ'
        (λ x y p → subst (y .fst ∈ᵗ_) qb
          (valuesInAt-out e B γ (envOver-values e d B γ h) x y
            (subst ⟨_⟩♯ (sym (at x y)) p)))
      , pairsIn-in e' d' B' γ'
        (λ s s∈ → map♯
          (λ t → t .fst , (t .snd .fst ,
                   (subst (t .fst .fst ∈ᵗ_) qd (t .snd .snd .fst)
                   , (subst ((t .snd .fst) .fst ∈ᵗ_) qb (t .snd .snd .snd .fst)
                   , t .snd .snd .snd .snd))))
          (pairsIn-out e d B γ (envOver-pairs e d B γ h) s
            (subst (s .fst ∈ᵗ_) (sym qe) s∈))) ) )
  where
  at : (x y : S) → (pr (x .fst) (y .fst) ∈ (lookup e γ) .fst)
                 ≡ (pr (x .fst) (y .fst) ∈ (lookup e' γ') .fst)
  at x y = cong (λ w → pr (x .fst) (y .fst) ∈ w) qe
```

```agda
Container : (x u v : S) → Type (ℓ-suc ℓ)
Container x u v =
  Σ[ s ∶ S ] ((s .fst ∈ᵗ x .fst) × ((u .fst ∈ᵗ s .fst) × (v .fst ∈ᵗ s .fst)))

opaque
  container : (x u v : S) → x .fst ≡ pr (u .fst) (v .fst) → Container x u v
  container x u v e = s , (s∈ , (∈pair-introL refl , ∈pair-introR refl))
    where
    s∈ : ⁅ u .fst , v .fst ⁆ ∈ᵗ x .fst
    s∈ = subst (⁅ u .fst , v .fst ⁆ ∈ᵗ_) (sym e) (∈pair-introR refl)
    s : S
    s = ⁅ u .fst , v .fst ⁆ , isL-trans s∈ (x .snd)
```
