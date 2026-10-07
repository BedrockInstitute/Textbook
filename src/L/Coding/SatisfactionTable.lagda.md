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

<!--en-->
This chapter builds, for each formula, the table `satTable`{.Agda} whose entries pair the key of each subformula with its set `Sat`{.Agda}, together with the slot `slot`{.Agda} of keys that indexes it. It proves that a key determines the value recorded beside it and computes which subkeys each constructor tag determines. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章对每条公式构造表 `satTable`{.Agda}，其条目把各子公式的键与它的集合 `Sat`{.Agda} 配成对，并构造给它编号的键槽位 `slot`{.Agda}。本章证明一个键决定记在它旁边的取值，并算出每个构造子标签所决定的子键。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は各論理式に対して表 `satTable`{.Agda} を構成する。その項目は、各部分式の鍵とその集合 `Sat`{.Agda} の対であり、これに添字を与える鍵のスロット `slot`{.Agda} も構成する。ひとつの鍵がその横に記録された値を決定することを証明し、各構成子のタグが定める部分鍵を求める。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.SatisfactionTable {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( Ω♯; ∥_∥♯[_]; map♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; Path♯; nullPath )
open import V.Constructions {ℓ} Ωr using ( #_ )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; #-inj′ )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
open import L.Coding.Model {ℓ} Ωr using ( module LCode; prʟ; prʟ-fst )
open import L.Coding.CodeConstructibility {ℓ} Ωr
  using ( tree; Of; tree-inv )
  renaming ( module Parts to TreeParts )
open import L.Coding.Satisfaction {ℓ} Ωr using ( Sat )
```

```agda
open import Cubical.Foundations.Prelude using ( J )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
private
  PathΩ : V♯ → V♯ → Ω♯ ℓ
  PathΩ x y = Path♯ x y , nullPath x y
```

```agda
keyʟ : ∀ {n} → Formula S n → S
keyʟ {n} φ = prʟ (numeralL n) LCode.⌜ φ ⌝
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  ent : ∀ {n} → Formula S n → S
  ent φ = prʟ (keyʟ φ) (Sat B φ)

  satTable : ∀ {n} → Formula S n → S
  satTable = tree ent

  slot : ∀ {n} → Formula S n → S
  slot = tree keyʟ
```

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

</div>
</details>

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
