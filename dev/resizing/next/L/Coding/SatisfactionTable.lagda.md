```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Satisfaction tables over subformulas
<!--zh-->
# 子公式上的满足关系表
<!--ja-->
# 部分式上の充足関係表
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Coding.SatisfactionTable {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; ∥_∥♯[_]; rec♯; map♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Constructions {ℓ} Ωr using ( Path♯; nullPath; #_ )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; #-inj′ )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
open import L.Coding.Model {ℓ} Ωr using ( module LCode; prʟ; prʟ-fst )
open import L.Coding.CodeConstructibility {ℓ} Ωr
  using ( tree; Of; tree-inv )
  renaming ( module Parts to TreeParts )
open import L.Coding.Satisfaction {ℓ} Ωr using ( Sat )
open import Cubical.Foundations.Prelude using ( J )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
private
  recΩ : ∀ {ℓx} {X : Type ℓx} (Q : Ω♯ ℓ) → (X → ⟨ Q ⟩♯) → ∥ X ∥♯[ ℓ ] → ⟨ Q ⟩♯
  recΩ (Q , nQ) f t = rec♯ Q nQ f t

  PathΩ : V♯ → V♯ → Ω♯ ℓ
  PathΩ x y = Path♯ x y , nullPath x y
```

## Keys and entries

```agda
keyʟ : ∀ {n} → Formula S n → S
keyʟ {n} φ = prʟ (numeralL n) LCode.⌜ φ ⌝

module _ (B : S) where
  ent : ∀ {n} → Formula S n → S
  ent φ = prʟ (keyʟ φ) (Sat B φ)

  satTable : ∀ {n} → Formula S n → S
  satTable = tree ent

  slot : ∀ {n} → Formula S n → S
  slot = tree keyʟ
```

## Inverting tables and slots

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Parts (f : ∀ {m} → Formula S m → S) where
```
</summary>
<div class="submodule-fold-content">

```agda
    open TreeParts f public
```
</div>
</details>

```agda
  satTable-inv : ∀ {n} (φ : Formula S n) (x : V♯)
               → x ∈ᵗ (satTable φ) .fst → Of ent ent φ x
  satTable-inv = tree-inv ent ent

  slot-inv : ∀ {n} (φ : Formula S n) (x : V♯)
           → x ∈ᵗ (slot φ) .fst → Of keyʟ keyʟ φ x
  slot-inv = tree-inv keyʟ keyʟ

  slot-ent : ∀ {n} (φ : Formula S n) (x : V♯)
           → x ∈ᵗ (slot φ) .fst → Of keyʟ ent φ x
  slot-ent = tree-inv keyʟ ent

  ent-slot : ∀ {n} (φ : Formula S n) (x : V♯)
           → x ∈ᵗ (satTable φ) .fst → Of ent keyʟ φ x
  ent-slot = tree-inv ent keyʟ
```

## Uniqueness of the value at a key

```agda
  private
    same : ∀ {n} (ψ χ : Formula S n)
         → (LCode.⌜ ψ ⌝) .fst ≡ (LCode.⌜ χ ⌝) .fst → Sat B ψ ≡ Sat B χ
    same ψ χ e =
      cong (Sat B) (LCode.⌜⌝-inj ψ χ (Σ≡Prop (λ v → (isL v) .snd) e))

    cross : ∀ {n m} (ψ : Formula S n) (χ : Formula S m) → n ≡ m
          → (LCode.⌜ ψ ⌝) .fst ≡ (LCode.⌜ χ ⌝) .fst → Sat B ψ ≡ Sat B χ
    cross {n} ψ χ p = J
      (λ m' p' → (χ' : Formula S m')
               → (LCode.⌜ ψ ⌝) .fst ≡ (LCode.⌜ χ' ⌝) .fst → Sat B ψ ≡ Sat B χ')
      (same ψ) p χ

  total : ∀ {n} (φ : Formula S n) (x : V♯) → x ∈ᵗ (slot φ) .fst
        → ∥ (Σ[ y ∶ S ] (pr x (y .fst) ∈ᵗ (satTable φ) .fst)) ∥♯[ ℓ ]
  total φ x h = map♯
    (λ { (m , χ , (q , incl)) → Sat B χ
       , subst (λ w → pr w ((Sat B χ) .fst) ∈ᵗ (satTable φ) .fst) (sym q)
           (incl (pr ((keyʟ χ) .fst) ((Sat B χ) .fst))
             (subst (λ w → w ∈ᵗ (tree ent χ) .fst)
               (prʟ-fst (keyʟ χ) (Sat B χ)) (Parts.self ent χ))) })
    (slot-ent φ x h)

  inSlot : ∀ {n} (φ : Formula S n) (x y : V♯)
         → pr x y ∈ᵗ (satTable φ) .fst → x ∈ᵗ (slot φ) .fst
  inSlot φ x y h = recΩ (x ∈ (slot φ) .fst)
    (λ { (m , χ , (q , incl)) →
      subst (λ w → w ∈ᵗ (slot φ) .fst)
        (sym (pr-inj (q ∙ prʟ-fst (keyʟ χ) (Sat B χ)) .fst))
        (incl ((keyʟ χ) .fst) (Parts.self keyʟ χ)) })
    (ent-slot φ (pr x y) h)

  key-determines : ∀ {n m} (ψ : Formula S n) (χ : Formula S m)
                 → (keyʟ ψ) .fst ≡ (keyʟ χ) .fst → Sat B ψ ≡ Sat B χ
  key-determines {n} {m} ψ χ e = cross ψ χ
    (#-inj′ (sym (numeralL-fst n) ∙ pr-inj q .fst ∙ numeralL-fst m))
    (pr-inj q .snd)
    where
    q : pr ((numeralL n) .fst) ((LCode.⌜ ψ ⌝) .fst)
      ≡ pr ((numeralL m) .fst) ((LCode.⌜ χ ⌝) .fst)
    q = sym (prʟ-fst (numeralL n) LCode.⌜ ψ ⌝)
      ∙ e ∙ prʟ-fst (numeralL m) LCode.⌜ χ ⌝

  entry-out : ∀ {n m} (φ : Formula S n) (ψ : Formula S m) (y : V♯)
            → pr ((keyʟ ψ) .fst) y ∈ᵗ (satTable φ) .fst
            → y ≡ (Sat B ψ) .fst
  entry-out φ ψ y h = recΩ (PathΩ y ((Sat B ψ) .fst))
    (λ { (m , χ , (q , _)) →
      let r = pr-inj (q ∙ prʟ-fst (keyʟ χ) (Sat B χ)) in
      r .snd ∙ cong (λ p → p .fst) (sym (key-determines ψ χ (r .fst))) })
    (satTable-inv φ (pr ((keyʟ ψ) .fst) y) h)

  entry-in : ∀ {n} (φ : Formula S n)
           → pr ((keyʟ φ) .fst) ((Sat B φ) .fst) ∈ᵗ (satTable φ) .fst
  entry-in φ = subst (λ w → w ∈ᵗ (satTable φ) .fst)
    (prʟ-fst (keyʟ φ) (Sat B φ)) (Parts.self ent φ)
```

## Subkeys determined by a constructor tag

```agda
keyʟ-shape : ∀ {m} (ψ : Formula S m) (k : ℕ) (ar p : V♯)
           → (keyʟ ψ) .fst ≡ pr ar (pr (# k) p)
           → LCode.Match k ψ
           × ((# m ≡ ar) × ((LCode.payOf ψ) .fst ≡ p))
keyʟ-shape {m} ψ k ar p e =
    subst (λ j → LCode.Match j ψ) tag≡ (LCode.matches ψ)
  , ( sym (numeralL-fst m) ∙ pr-inj e' .fst
    , pr-inj inner .snd )
  where
  e' : pr ((numeralL m) .fst) ((LCode.⌜ ψ ⌝) .fst) ≡ pr ar (pr (# k) p)
  e' = sym (prʟ-fst (numeralL m) LCode.⌜ ψ ⌝) ∙ e

  inner : pr ((numeralL (LCode.tagOf ψ)) .fst) ((LCode.payOf ψ) .fst)
        ≡ pr (# k) p
  inner = sym (prʟ-fst (numeralL (LCode.tagOf ψ)) (LCode.payOf ψ))
        ∙ sym (cong (λ p → p .fst) (LCode.shape ψ))
        ∙ pr-inj e' .snd

  tag≡ : LCode.tagOf ψ ≡ k
  tag≡ = #-inj′ (sym (numeralL-fst (LCode.tagOf ψ)) ∙ pr-inj inner .fst)
```
