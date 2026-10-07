```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Formulas for singletons and pairs
<!--zh-->
# 单点集与有序对的公式
<!--ja-->
# 単集合と対を表す論理式
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Coding.PairFormulas {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( hProp♯≡; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯ )
open import FOL.Syntax
  using ( var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; checkΔ₀ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; extensionality )
open import V.Constructions {ℓ} Ωr
  using ( Path♯; nullPath; ⁅_,_⁆; pair→; pair←; ⁅_⁆s; singl→; singl← )
open import V.Coding {ℓ} Ωr using ( pr )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Data.Sum using () renaming ( map to sumMap )
```

```agda
module Sem = FOL.Semantics 𝒮ᵥ (sheafTruth V♯)
open Sem.At V♯ id using ( _⊨_; ⟦_⟧ )
```

## Singletons and pairs, characterized

```agda
∈sgl-elim : {u y : V♯} → y ∈ᵗ ⁅ u ⁆s → y ≡ u
∈sgl-elim = singl→

∈sgl-intro : {u y : V♯} → y ≡ u → y ∈ᵗ ⁅ u ⁆s
∈sgl-intro = singl←

∈pair-elim : {u v y : V♯} → y ∈ᵗ ⁅ u , v ⁆ → ∥ (y ≡ u) ⊎ (y ≡ v) ∥♯[ ℓ ]
∈pair-elim = pair→

∈pair-introL : {u v y : V♯} → y ≡ u → y ∈ᵗ ⁅ u , v ⁆
∈pair-introL e = pair← ∣ inl e ∣♯

∈pair-introR : {u v y : V♯} → y ≡ v → y ∈ᵗ ⁅ u , v ⁆
∈pair-introR e = pair← ∣ inr e ∣♯

sgl-char : (x u : V♯) → u ∈ᵗ x → ((y : V♯) → y ∈ᵗ x → y ≡ u) → x ≡ ⁅ u ⁆s
sgl-char x u hu hall = extensionality x ⁅ u ⁆s sub₁ sub₂
  where
  sub₁ : (y : V♯) → y ∈ᵗ x → y ∈ᵗ ⁅ u ⁆s
  sub₁ y hy = ∈sgl-intro (hall y hy)
  sub₂ : (y : V♯) → y ∈ᵗ ⁅ u ⁆s → y ∈ᵗ x
  sub₂ y hy = subst (_∈ᵗ x) (sym (∈sgl-elim hy)) hu

pair-char : (x u v : V♯) → u ∈ᵗ x → v ∈ᵗ x
          → ((y : V♯) → y ∈ᵗ x → ∥ (y ≡ u) ⊎ (y ≡ v) ∥♯[ ℓ ])
          → x ≡ ⁅ u , v ⁆
pair-char x u v hu hv hall = extensionality x ⁅ u , v ⁆ sub₁ sub₂
  where
  sub₁ : (y : V♯) → y ∈ᵗ x → y ∈ᵗ ⁅ u , v ⁆
  sub₁ y hy = rec♯ ((y ∈ ⁅ u , v ⁆) .fst) ((y ∈ ⁅ u , v ⁆) .snd)
    (⊎-rec (∈pair-introL {u = u} {v = v}) (∈pair-introR {u = u} {v = v})) (hall y hy)
  sub₂ : (y : V♯) → y ∈ᵗ ⁅ u , v ⁆ → y ∈ᵗ x
  sub₂ y hy = rec♯ ((y ∈ x) .fst) ((y ∈ x) .snd)
    (⊎-rec (λ e → subst (_∈ᵗ x) (sym e) hu)
           (λ e → subst (_∈ᵗ x) (sym e) hv)) (∈pair-elim hy)
```

## The Kuratowski pair, at the meta level

```agda
private
  SglOf : V♯ → V♯ → Type (ℓ-suc ℓ)
  SglOf U w = (U ∈ᵗ w) × ((z : V♯) → z ∈ᵗ w → z ≡ U)

  PairOf : V♯ → V♯ → V♯ → Type (ℓ-suc ℓ)
  PairOf U W w =
    (U ∈ᵗ w) × ((W ∈ᵗ w) × ((z : V♯) → z ∈ᵗ w → ∥ (z ≡ U) ⊎ (z ≡ W) ∥♯[ ℓ ]))

  sglOf→≡ : {U w : V♯} → SglOf U w → w ≡ ⁅ U ⁆s
  sglOf→≡ {U} {w} (hu , hall) = sgl-char w U hu hall

  pairOf→≡ : {U W w : V♯} → PairOf U W w → w ≡ ⁅ U , W ⁆
  pairOf→≡ {U} {W} {w} (hu , hv , hall) = pair-char w U W hu hv hall

  sglOf⁅⁆ : (U : V♯) → SglOf U ⁅ U ⁆s
  sglOf⁅⁆ U = ∈sgl-intro refl , (λ z z∈ → ∈sgl-elim z∈)

  pairOf⁅⁆ : (U W : V♯) → PairOf U W ⁅ U , W ⁆
  pairOf⁅⁆ U W = ∈pair-introL refl , ∈pair-introR refl , (λ z z∈ → ∈pair-elim z∈)

  sglOf-subst : {U w : V♯} → w ≡ ⁅ U ⁆s → SglOf U w
  sglOf-subst {U} e = subst (SglOf U) (sym e) (sglOf⁅⁆ U)

  pairOf-subst : {U W w : V♯} → w ≡ ⁅ U , W ⁆ → PairOf U W w
  pairOf-subst {U} {W} e = subst (PairOf U W) (sym e) (pairOf⁅⁆ U W)

prChar-fwd : (Q U W : V♯)
  → ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × SglOf U w) ∥♯[ ℓ ]
  → ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × PairOf U W w) ∥♯[ ℓ ]
  → ((y : V♯) → y ∈ᵗ Q → ∥ SglOf U y ⊎ PairOf U W y ∥♯[ ℓ ])
  → Q ≡ pr U W
prChar-fwd Q U W h₁ h₂ h₃ = pair-char Q ⁅ U ⁆s ⁅ U , W ⁆
  (rec♯ ((⁅ U ⁆s ∈ Q) .fst) ((⁅ U ⁆s ∈ Q) .snd)
    (λ t → subst (_∈ᵗ Q) (sglOf→≡ (t .snd .snd)) (t .snd .fst)) h₁)
  (rec♯ ((⁅ U , W ⁆ ∈ Q) .fst) ((⁅ U , W ⁆ ∈ Q) .snd)
    (λ t → subst (_∈ᵗ Q) (pairOf→≡ (t .snd .snd)) (t .snd .fst)) h₂)
  (λ y hy → map♯ (sumMap sglOf→≡ pairOf→≡) (h₃ y hy))

prChar-bwd : (Q U W : V♯) → Q ≡ pr U W
  → (∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × SglOf U w) ∥♯[ ℓ ])
  × ((∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × PairOf U W w) ∥♯[ ℓ ])
  × ((y : V♯) → y ∈ᵗ Q → ∥ SglOf U y ⊎ PairOf U W y ∥♯[ ℓ ]))
prChar-bwd Q U W e = h₁ , h₂ , h₃
  where
  inQ : {z : V♯} → z ∈ᵗ pr U W → z ∈ᵗ Q
  inQ {z} h = subst (z ∈ᵗ_) (sym e) h
  h₁ : ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × SglOf U w) ∥♯[ ℓ ]
  h₁ = ∣ ⁅ U ⁆s , (inQ (∈pair-introL refl) , sglOf⁅⁆ U) ∣♯
  h₂ : ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × PairOf U W w) ∥♯[ ℓ ]
  h₂ = ∣ ⁅ U , W ⁆ , (inQ (∈pair-introR refl) , pairOf⁅⁆ U W) ∣♯
  h₃ : (y : V♯) → y ∈ᵗ Q → ∥ SglOf U y ⊎ PairOf U W y ∥♯[ ℓ ]
  h₃ y y∈Q = map♯ (⊎-rec (λ q → inl (sglOf-subst q)) (λ q → inr (pairOf-subst q)))
    (∈pair-elim (subst (y ∈ᵗ_) e y∈Q))
```

## The readers

```agda
sglAt : ∀ {n} → Fin n → Fin n → Formula V♯ n
sglAt k i = (var i ∈̇ var k) ∧̇ (∀̇∈ (var k) (var zero ≐ var (suc i)))

pairAt : ∀ {n} → Fin n → Fin n → Fin n → Formula V♯ n
pairAt k i j = (var i ∈̇ var k) ∧̇ ((var j ∈̇ var k)
            ∧̇ (∀̇∈ (var k) ((var zero ≐ var (suc i)) ∨̇ (var zero ≐ var (suc j)))))

prAt : ∀ {n} → Fin n → Fin n → Fin n → Formula V♯ n
prAt q u v = (∃̇∈ (var q) (sglAt zero (suc u)))
          ∧̇ ((∃̇∈ (var q) (pairAt zero (suc u) (suc v)))
          ∧̇ (∀̇∈ (var q) (sglAt zero (suc u) ∨̇ pairAt zero (suc u) (suc v))))

Δ₀-prAt : ∀ {n} (q u v : Fin n) → Δ₀ (prAt q u v)
Δ₀-prAt q u v = checkΔ₀ (prAt q u v) tt
```

## Adequacy

```agda
prAt-adequate : ∀ {n} (q u v : Fin n) (γ : Vec V♯ n)
              → (γ ⊨ prAt q u v)
              ≡ (Path♯ (⟦ var q ⟧ γ) (pr (⟦ var u ⟧ γ) (⟦ var v ⟧ γ))
                , nullPath (⟦ var q ⟧ γ) (pr (⟦ var u ⟧ γ) (⟦ var v ⟧ γ)))
prAt-adequate q u v γ = hProp♯≡
  (λ h → prChar-fwd (⟦ var q ⟧ γ) (⟦ var u ⟧ γ) (⟦ var v ⟧ γ) (h .fst) (h .snd .fst) (h .snd .snd))
  (λ e → prChar-bwd (⟦ var q ⟧ γ) (⟦ var u ⟧ γ) (⟦ var v ⟧ γ) e)
```
