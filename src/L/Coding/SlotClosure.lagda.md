```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Closure of the satisfaction slot
<!--zh-->
# 满足关系槽位的封闭性
<!--ja-->
# 充足関係スロットの閉包性
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter proves that the slot of a formula, the set of keys of the formula and of all its subformulas, satisfies `closedAt`{.Agda}, with one clause for each of the seven constructors that carry subformulas. This is the closure premise needed to define a recursion over those keys. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明一条公式的槽位，即该公式及其所有子公式的键所成之集，满足 `closedAt`{.Agda}；对带有子公式的七种构造子各有一条子句。这是在这些键上定义递归所需的封闭性前提。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、論理式のスロット、すなわちその論理式とそのすべての部分式の鍵からなる集合が `closedAt`{.Agda} を満たすことを証明する。部分式を持つ七つの構成子のそれぞれに一つの節がある。これは、それらの鍵の上で再帰を定義するために必要な閉包の前提である。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.SlotClosure {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; Formula; _∧̇_; _∨̇_; _⇒̇_; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Constructions {ℓ} Ωr using ( #_; sucV )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Coding.Model {ℓ} Ωr using ( module LCode; prʟ; prʟ-fst )
open import L.Coding.Closure {ℓ} Ωr
  using ( closedAt; binSameClosed-in; unSameClosed-in; unSuccClosed-in; binSuccClosed-in
        ; binShapeAt; unShapeAt; bothSameAt; oneSameAt; oneSuccAt; succSndAt )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
open import L.Coding.SatisfactionTable {ℓ} Ωr
  using ( keyʟ; keyʟ-shape; slot; satTable; slot-inv; module Parts )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Sl : ∀ {n} → Formula S n → S
    Sl = slot B
  key≡ : ∀ {j} (χ : Formula S j) (ar p : V♯) → # j ≡ ar
       → p ≡ (LCode.⌜ χ ⌝) .fst → pr ar p ≡ (keyʟ χ) .fst
  key≡ {j} χ ar p qa qp =
      cong₂ pr (sym qa) qp
    ∙ cong (λ w → pr w ((LCode.⌜ χ ⌝) .fst)) (sym (numeralL-fst j))
    ∙ sym (prʟ-fst (numeralL j) LCode.⌜ χ ⌝)
  keyS≡ : ∀ {j} (χ : Formula S (suc j)) (ar p : V♯) → # j ≡ ar
        → p ≡ (LCode.⌜ χ ⌝) .fst → pr (sucV ar) p ≡ (keyʟ χ) .fst
  keyS≡ {j} χ ar p qa qp =
      cong₂ pr (cong sucV (sym qa)) qp
    ∙ cong (λ w → pr w ((LCode.⌜ χ ⌝) .fst)) (sym (numeralL-fst (suc j)))
    ∙ sym (prʟ-fst (numeralL (suc j)) LCode.⌜ χ ⌝)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (φ : Formula S n) {k : ℕ} (γ : Vec S k) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      δ : Vec S (suc (suc (suc k)))
      δ = B ∷ satTable B φ ∷ Sl φ ∷ γ
      Ci : Fin (suc (suc (suc k)))
      Ci = suc (suc zero)
    binSame : (k' : ℕ) (op : ∀ {m} → Formula S m → Formula S m → Formula S m)
            → (∀ {m} (ψ : Formula S m) → LCode.Match k' ψ
               → Σ[ a' ∶ Formula S m ] (Σ[ b' ∶ Formula S m ] (ψ ≡ op a' b')))
            → (∀ {m} (a' b' : Formula S m)
               → LCode.payOf (op a' b') ≡ prʟ LCode.⌜ a' ⌝ LCode.⌜ b' ⌝)
            → (∀ {m} (a' b' : Formula S m) (z : V♯)
               → z ∈ᵗ (Sl a') .fst → z ∈ᵗ (Sl (op a' b')) .fst)
            → (∀ {m} (a' b' : Formula S m) (z : V♯)
               → z ∈ᵗ (Sl b') .fst → z ∈ᵗ (Sl (op a' b')) .fst)
            → ⟨ δ ⊨ binShapeAt Ci k' (bothSameAt Ci) ⟩♯
    binSame k' op get payOp inL inR = binSameClosed-in Ci k' δ
      (λ c ar a b c∈ sh → recΩ
        ((pr (ar .fst) (a .fst) ∈ (Sl φ) .fst) ∧̃ (pr (ar .fst) (b .fst) ∈ (Sl φ) .fst))
        (λ { (m , ψ , (q , incl)) →
          let r  = keyʟ-shape ψ k' (ar .fst) (pr (a .fst) (b .fst)) (sym q ∙ sh)
              g  = get ψ (r .fst)
              a' = g .fst
              b' = g .snd .fst
              eψ = g .snd .snd
              pay = sym (prʟ-fst LCode.⌜ a' ⌝ LCode.⌜ b' ⌝)
                  ∙ cong (λ p → p .fst) (sym (payOp a' b'))
                  ∙ cong (λ w → (LCode.payOf w) .fst) (sym eψ) ∙ r .snd .snd
              inψ : (χ : Formula S m) → (keyʟ χ) .fst ∈ᵗ (Sl ψ) .fst
                  → (keyʟ χ) .fst ∈ᵗ (Sl φ) .fst
              inψ χ h = incl ((keyʟ χ) .fst) h
          in subst (λ w → w ∈ᵗ (Sl φ) .fst)
               (sym (key≡ a' (ar .fst) (a .fst) (r .snd .fst) (sym (pr-inj pay .fst))))
               (inψ a' (subst (λ w → (keyʟ a') .fst ∈ᵗ (Sl w) .fst) (sym eψ)
                 (inL a' b' _ (Parts.self B keyʟ a'))))
           , subst (λ w → w ∈ᵗ (Sl φ) .fst)
               (sym (key≡ b' (ar .fst) (b .fst) (r .snd .fst) (sym (pr-inj pay .snd))))
               (inψ b' (subst (λ w → (keyʟ b') .fst ∈ᵗ (Sl w) .fst) (sym eψ)
                 (inR a' b' _ (Parts.self B keyʟ b')))) })
        (slot-inv B φ (c .fst) c∈))
    andC : ⟨ δ ⊨ binShapeAt Ci 2 (bothSameAt Ci) ⟩♯
    andC = binSame 2 _∧̇_ (λ _ m → m) (λ _ _ → refl)
             (λ a' b' → Parts.left B keyʟ (a' ∧̇ b') a' b')
             (λ a' b' → Parts.right B keyʟ (a' ∧̇ b') a' b')
    orC : ⟨ δ ⊨ binShapeAt Ci 3 (bothSameAt Ci) ⟩♯
    orC = binSame 3 _∨̇_ (λ _ m → m) (λ _ _ → refl)
            (λ a' b' → Parts.left B keyʟ (a' ∨̇ b') a' b')
            (λ a' b' → Parts.right B keyʟ (a' ∨̇ b') a' b')
    impC : ⟨ δ ⊨ binShapeAt Ci 4 (bothSameAt Ci) ⟩♯
    impC = binSame 4 _⇒̇_ (λ _ m → m) (λ _ _ → refl)
             (λ a' b' → Parts.left B keyʟ (a' ⇒̇ b') a' b')
             (λ a' b' → Parts.right B keyʟ (a' ⇒̇ b') a' b')
    unSame : (k' : ℕ) (op : ∀ {m} → Formula S m → Formula S m)
           → (∀ {m} (ψ : Formula S m) → LCode.Match k' ψ
              → Σ[ a' ∶ Formula S m ] (ψ ≡ op a'))
           → (∀ {m} (a' : Formula S m) → LCode.payOf (op a') ≡ LCode.⌜ a' ⌝)
           → (∀ {m} (a' : Formula S m) (z : V♯)
              → z ∈ᵗ (Sl a') .fst → z ∈ᵗ (Sl (op a')) .fst)
           → ⟨ δ ⊨ unShapeAt Ci k' (oneSameAt Ci) ⟩♯
    unSame k' op get payOp inA = unSameClosed-in Ci k' δ
      (λ c ar a c∈ sh → recΩ (pr (ar .fst) (a .fst) ∈ (Sl φ) .fst)
        (λ { (m , ψ , (q , incl)) →
          let r  = keyʟ-shape ψ k' (ar .fst) (a .fst) (sym q ∙ sh)
              g  = get ψ (r .fst)
              a' = g .fst
              eψ = g .snd
              pay = cong (λ p → p .fst) (sym (payOp a'))
                  ∙ cong (λ w → (LCode.payOf w) .fst) (sym eψ) ∙ r .snd .snd
          in subst (λ w → w ∈ᵗ (Sl φ) .fst)
               (sym (key≡ a' (ar .fst) (a .fst) (r .snd .fst) (sym pay)))
               (incl ((keyʟ a') .fst)
                 (subst (λ w → (keyʟ a') .fst ∈ᵗ (Sl w) .fst) (sym eψ)
                   (inA a' _ (Parts.self B keyʟ a')))) })
        (slot-inv B φ (c .fst) c∈))
    unSucc : (k' : ℕ) (op : ∀ {m} → Formula S (suc m) → Formula S m)
           → (∀ {m} (ψ : Formula S m) → LCode.Match k' ψ
              → Σ[ a' ∶ Formula S (suc m) ] (ψ ≡ op a'))
           → (∀ {m} (a' : Formula S (suc m)) → LCode.payOf (op a') ≡ LCode.⌜ a' ⌝)
           → (∀ {m} (a' : Formula S (suc m)) (z : V♯)
              → z ∈ᵗ (Sl a') .fst → z ∈ᵗ (Sl (op a')) .fst)
           → ⟨ δ ⊨ unShapeAt Ci k' (oneSuccAt Ci) ⟩♯
    unSucc k' op get payOp inA = unSuccClosed-in Ci k' δ
      (λ c ar a c∈ sh → recΩ (pr (sucV (ar .fst)) (a .fst) ∈ (Sl φ) .fst)
        (λ { (m , ψ , (q , incl)) →
          let r  = keyʟ-shape ψ k' (ar .fst) (a .fst) (sym q ∙ sh)
              g  = get ψ (r .fst)
              a' = g .fst
              eψ = g .snd
              pay = cong (λ p → p .fst) (sym (payOp a'))
                  ∙ cong (λ w → (LCode.payOf w) .fst) (sym eψ) ∙ r .snd .snd
          in subst (λ w → w ∈ᵗ (Sl φ) .fst)
               (sym (keyS≡ a' (ar .fst) (a .fst) (r .snd .fst) (sym pay)))
               (incl ((keyʟ a') .fst)
                 (subst (λ w → (keyʟ a') .fst ∈ᵗ (Sl w) .fst) (sym eψ)
                   (inA a' _ (Parts.self B keyʟ a')))) })
        (slot-inv B φ (c .fst) c∈))
    binSucc : (k' : ℕ)
            → (op : ∀ {m} → Term S m → Formula S (suc m) → Formula S m)
            → (∀ {m} (ψ : Formula S m) → LCode.Match k' ψ
               → Σ[ t ∶ Term S m ] (Σ[ a' ∶ Formula S (suc m) ] (ψ ≡ op t a')))
            → (∀ {m} (t : Term S m) (a' : Formula S (suc m))
               → LCode.payOf (op t a') ≡ prʟ LCode.⌜ t ⌝ᵗ LCode.⌜ a' ⌝)
            → (∀ {m} (t : Term S m) (a' : Formula S (suc m)) (z : V♯)
               → z ∈ᵗ (Sl a') .fst → z ∈ᵗ (Sl (op t a')) .fst)
            → ⟨ δ ⊨ binShapeAt Ci k' (succSndAt Ci) ⟩♯
    binSucc k' op get payOp inA = binSuccClosed-in Ci k' δ
      (λ c ar a b c∈ sh → recΩ (pr (sucV (ar .fst)) (b .fst) ∈ (Sl φ) .fst)
        (λ { (m , ψ , (q , incl)) →
          let r  = keyʟ-shape ψ k' (ar .fst) (pr (a .fst) (b .fst)) (sym q ∙ sh)
              g  = get ψ (r .fst)
              t  = g .fst
              a' = g .snd .fst
              eψ = g .snd .snd
              pay = sym (prʟ-fst LCode.⌜ t ⌝ᵗ LCode.⌜ a' ⌝)
                  ∙ cong (λ p → p .fst) (sym (payOp t a'))
                  ∙ cong (λ w → (LCode.payOf w) .fst) (sym eψ) ∙ r .snd .snd
          in subst (λ w → w ∈ᵗ (Sl φ) .fst)
               (sym (keyS≡ a' (ar .fst) (b .fst) (r .snd .fst)
                 (sym (pr-inj pay .snd))))
               (incl ((keyʟ a') .fst)
                 (subst (λ w → (keyʟ a') .fst ∈ᵗ (Sl w) .fst) (sym eψ)
                   (inA t a' _ (Parts.self B keyʟ a')))) })
        (slot-inv B φ (c .fst) c∈))
    exC : ⟨ δ ⊨ unShapeAt Ci 6 (oneSuccAt Ci) ⟩♯
    exC = unSucc 6 ∃̇_ (λ _ m → m) (λ _ → refl)
            (λ a' → Parts.only B keyʟ (∃̇ a') a')
    allC : ⟨ δ ⊨ unShapeAt Ci 7 (oneSuccAt Ci) ⟩♯
    allC = unSucc 7 ∀̇_ (λ _ m → m) (λ _ → refl)
             (λ a' → Parts.only B keyʟ (∀̇ a') a')
    allInC : ⟨ δ ⊨ binShapeAt Ci 8 (succSndAt Ci) ⟩♯
    allInC = binSucc 8 ∀̇∈ (λ _ m → m) (λ _ _ → refl)
               (λ t a' → Parts.only B keyʟ (∀̇∈ t a') a')
    exInC : ⟨ δ ⊨ binShapeAt Ci 9 (succSndAt Ci) ⟩♯
    exInC = binSucc 9 ∃̇∈ (λ _ m → m) (λ _ _ → refl)
              (λ t a' → Parts.only B keyʟ (∃̇∈ t a') a')
    slotClosed : ⟨ δ ⊨ closedAt Ci ⟩♯
    slotClosed = andC , (orC , (impC
               , (exC , (allC , (allInC , exInC)))))
```

</div>
</details>

</div>
</details>

