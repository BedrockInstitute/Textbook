```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Recovering formulas from codes
<!--zh-->
# 从码恢复公式
<!--ja-->
# コードから論理式を復元する
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter proves that a key of a given arity, taken from a well-shaped set closed under subcodes, is the key of a formula over the chosen alphabet of constants. The formula is recovered by induction on the rank of the code, and the conclusion is stated with the sheaf existential. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明：取自对子码封闭的良构集合、具有给定元数的键，是某条以所选字母表为常元的公式的键。公式的恢复沿码的秩作归纳，结论用层化存在量化陈述。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、部分符号について閉じた整形式の集合から取った、与えられたアリティの鍵が、選ばれた定数のアルファベット上の論理式の鍵であることを証明する。論理式は符号の階数に関する帰納法で復元され、結論は層化存在量化で述べられる。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.FormulaRecovery {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; ∥_∥♯[_]; squash♯; isNull; isNull∥∥♯; ∣_∣♯; map♯; bind♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; ∈-induction )
open import V.Constructions {ℓ} Ωr using ( #_; sucV )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; module VCode )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Rank {ℓ} Ωr using ( rank )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
open import L.Coding.Model {ℓ} Ωr using ( prʟ; prʟ-fst )
open import L.Coding.Closure {ℓ} Ωr using ( closedAt )
open import L.Coding.Descent {ℓ} Ωr using ( payload≺; leftPart; rightPart )
open import L.Coding.CodeShape {ℓ} Ωr
  using ( shapedAt; isTmAt-decode; Onto; BinWit; UnWit; bothTm; zeroPay
        ; module Peel )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
keyOf : ℕ → S → S
keyOf n x = prʟ (numeralL n) x

keyOf-fst : (n : ℕ) (x : S) → (keyOf n x) .fst ≡ pr (# n) (x .fst)
keyOf-fst n x = prʟ-fst (numeralL n) x ∙ cong₂ pr (numeralL-fst n) refl

Coded : {K : Type ℓ} (f : K → V♯) → ℕ → S → Type (ℓ-suc ℓ)
Coded {K} f n x = ∥ Σ[ φ ∶ Formula K n ] (VCode.⌜ mapFo f φ ⌝ ≡ x .fst) ∥♯[ ℓ ]
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Decode {K : Type ℓ} (f : K → V♯)
              {m : ℕ} (C A : Fin m) (γ : Vec S m) (onto : Onto f A γ)
              (hcl : ⟨ γ ⊨ closedAt C ⟩♯) (hsh : ⟨ γ ⊨ shapedAt C A ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Peel C A γ hcl hsh

  Wf : ℕ → S → Type (ℓ-suc ℓ)
  Wf n x = ⟨ keyOf n x ∈ˢ lookup C γ ⟩♯

  private
    P : V♯ → Type (ℓ-suc ℓ)
    P r = (j : ℕ) (z : S) → rank (z .fst) ≡ r → Wf j z → Coded f j z

    Z : V♯ → hProp (ℓ-suc ℓ)
    Z r = P r , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → squash♯

    nullZ : (r : V♯) → isNull ℓ (Z r)
    nullZ r Q d g j z q w = isNull∥∥♯ _ Q d (λ p → g p j z q w)

  recover : (n : ℕ) (x : S) → Wf n x → Coded f n x
  recover n x = ∈-induction Z nullZ go (rank (x .fst)) n x refl
    where
    go : (r : V♯) → ((y : V♯) → y ∈ᵗ r → P y) → P r
    go r IH j z qr wz = bind♯ (peel (keyOf j z) wz) fill
      where
      D : V♯
      D = (lookup C γ) .fst

      rec : (i : ℕ) (u : S) → rank (u .fst) ∈ᵗ rank (z .fst)
          → Wf i u → Coded f i u
      rec i u lt wu = IH (rank (u .fst))
        (subst (λ w → rank (u .fst) ∈ᵗ w) qr lt) i u refl wu
```

```agda
      split : (N : S) (p : V♯) → (keyOf j z) .fst ≡ pr (N .fst) p
            → (# j ≡ N .fst) × (z .fst ≡ p)
      split N p e = pr-inj (sym (keyOf-fst j z) ∙ e)

      inD : (i : ℕ) (N u : S) → # i ≡ N .fst → pr (N .fst) (u .fst) ∈ᵗ D
          → Wf i u
      inD i N u qN h = subst (λ w → w ∈ᵗ D)
        (cong₂ pr (sym qN) refl ∙ sym (keyOf-fst i u)) h

      inD⁺ : (i : ℕ) (N u : S) → # i ≡ N .fst
           → pr (sucV (N .fst)) (u .fst) ∈ᵗ D → Wf (suc i) u
      inD⁺ i N u qN h = subst (λ w → w ∈ᵗ D)
        (cong₂ pr (cong sucV (sym qN)) refl ∙ sym (keyOf-fst (suc i) u)) h
```

```agda
      atom : (k : ℕ) (op : ∀ {i} → Term K i → Term K i → Formula K i)
           → (∀ {i} (t u : Term K i)
              → VCode.⌜ mapFo f (op t u) ⌝
                ≡ VCode.mkTag k (pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapTm f u ⌝ᵗ))
           → BinWit k (bothTm A) γ (keyOf j z) → Coded f j z
      atom k op qop (N , (a , (b , (e , (ha , hb))))) =
        bind♯
          (isTmAt-decode f (suc zero) (suc (suc zero)) (suc (suc (suc (suc A))))
            (b ∷ a ∷ N ∷ keyOf j z ∷ γ) j (sym qN) onto ha)
          (λ { (t , qt) → map♯
            (λ { (u , qu) → op t u
               , ( qop t u
                 ∙ cong (VCode.mkTag k) (cong₂ pr qt qu)
                 ∙ sym qx ) })
            (isTmAt-decode f zero (suc (suc zero)) (suc (suc (suc (suc A))))
              (b ∷ a ∷ N ∷ keyOf j z ∷ γ) j (sym qN) onto hb) })
        where
        sp = split N (pr (# k) (pr (a .fst) (b .fst))) e
        qN = sp .fst
        qx = sp .snd

      binSame : (k : ℕ) (op : ∀ {i} → Formula K i → Formula K i → Formula K i)
              → (∀ {i} (φ ψ : Formula K i)
                 → VCode.⌜ mapFo f (op φ ψ) ⌝
                   ≡ VCode.mkTag k (pr VCode.⌜ mapFo f φ ⌝ VCode.⌜ mapFo f ψ ⌝))
              → BinSame k (keyOf j z) → Coded f j z
      binSame k op qop (N , (a , (b , (e , (ha , hb))))) =
        bind♯
          (rec j a (subst (λ w → rank (a .fst) ∈ᵗ rank w) (sym qx)
                     (leftPart (# k) (a .fst) (b .fst)))
                   (inD j N a qN ha))
          (λ { (φ , qφ) → map♯
            (λ { (ψ , qψ) → op φ ψ
               , ( qop φ ψ
                 ∙ cong (VCode.mkTag k) (cong₂ pr qφ qψ)
                 ∙ sym qx ) })
            (rec j b (subst (λ w → rank (b .fst) ∈ᵗ rank w) (sym qx)
                       (rightPart (# k) (a .fst) (b .fst)))
                     (inD j N b qN hb)) })
        where
        sp = split N (pr (# k) (pr (a .fst) (b .fst))) e
        qN = sp .fst
        qx = sp .snd

      unSame : (k : ℕ) (op : ∀ {i} → Formula K i → Formula K i)
             → (∀ {i} (φ : Formula K i)
                → VCode.⌜ mapFo f (op φ) ⌝ ≡ VCode.mkTag k VCode.⌜ mapFo f φ ⌝)
             → UnSame k (keyOf j z) → Coded f j z
      unSame k op qop (N , (a , (e , ha))) = map♯
        (λ { (φ , qφ) → op φ
           , ( qop φ ∙ cong (VCode.mkTag k) qφ ∙ sym qx ) })
        (rec j a (subst (λ w → rank (a .fst) ∈ᵗ rank w) (sym qx)
                   (payload≺ (# k) (a .fst)))
                 (inD j N a qN ha))
        where
        sp = split N (pr (# k) (a .fst)) e
        qN = sp .fst
        qx = sp .snd

      konst : (k : ℕ) (op : ∀ {i} → Formula K i)
            → (∀ i → VCode.⌜ mapFo f (op {i}) ⌝ ≡ VCode.mkTag k (# 0))
            → UnWit k zeroPay γ (keyOf j z) → Coded f j z
      konst k op qop (N , (a , (e , ha))) = ∣ op
        , ( qop j ∙ cong (VCode.mkTag k) (sym (ha ∙ numeralL-fst 0))
          ∙ sym qx ) ∣♯
        where
        qx = split N (pr (# k) (a .fst)) e .snd

      unSucc : (k : ℕ) (op : ∀ {i} → Formula K (suc i) → Formula K i)
             → (∀ {i} (φ : Formula K (suc i))
                → VCode.⌜ mapFo f (op φ) ⌝ ≡ VCode.mkTag k VCode.⌜ mapFo f φ ⌝)
             → UnSucc k (keyOf j z) → Coded f j z
      unSucc k op qop (N , (a , (e , ha))) = map♯
        (λ { (φ , qφ) → op φ
           , ( qop φ ∙ cong (VCode.mkTag k) qφ ∙ sym qx ) })
        (rec (suc j) a
          (subst (λ w → rank (a .fst) ∈ᵗ rank w) (sym qx)
            (payload≺ (# k) (a .fst)))
          (inD⁺ j N a qN ha))
        where
        sp = split N (pr (# k) (a .fst)) e
        qN = sp .fst
        qx = sp .snd

      bnd : (k : ℕ) (op : ∀ {i} → Term K i → Formula K (suc i) → Formula K i)
          → (∀ {i} (t : Term K i) (φ : Formula K (suc i))
             → VCode.⌜ mapFo f (op t φ) ⌝
               ≡ VCode.mkTag k (pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapFo f φ ⌝))
          → BinSucc k (keyOf j z) → Coded f j z
      bnd k op qop (N , (a , (b , (e , (ha , hb))))) =
        bind♯
          (isTmAt-decode f zero (suc zero) (suc (suc (suc A)))
            (a ∷ N ∷ keyOf j z ∷ γ) j (sym qN) onto ha)
          (λ { (t , qt) → map♯
            (λ { (φ , qφ) → op t φ
               , ( qop t φ
                 ∙ cong (VCode.mkTag k) (cong₂ pr qt qφ)
                 ∙ sym qx ) })
            (rec (suc j) b (subst (λ w → rank (b .fst) ∈ᵗ rank w) (sym qx)
                             (rightPart (# k) (a .fst) (b .fst)))
                           (inD⁺ j N b qN hb)) })
        where
        sp = split N (pr (# k) (pr (a .fst) (b .fst))) e
        qN = sp .fst
        qx = sp .snd

      fill : PeelWit (keyOf j z) → Coded f j z
      fill =
        ⊎-rec (atom 0 _∈̇_ (λ _ _ → refl))
        (⊎-rec (atom 1 _≐_ (λ _ _ → refl))
        (⊎-rec (binSame 2 _∧̇_ (λ _ _ → refl))
        (⊎-rec (binSame 3 _∨̇_ (λ _ _ → refl))
        (⊎-rec (binSame 4 _⇒̇_ (λ _ _ → refl))
        (⊎-rec (konst 5 ⊥̇ (λ _ → refl))
        (⊎-rec (unSucc 6 ∃̇_ (λ _ → refl))
        (⊎-rec (unSucc 7 ∀̇_ (λ _ → refl))
        (⊎-rec (bnd 8 ∀̇∈ (λ _ _ → refl))
        (bnd 9 ∃̇∈ (λ _ _ → refl))))))))))
```
</div>
</details>
