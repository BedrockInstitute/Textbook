```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Coding inside the cumulative hierarchy
<!--zh-->
# 累积层级内的符号化
<!--ja-->
# 累積階層の内部での符号化
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω₀ )
open import Base.InternalClassical using ( isEssSmall )
```

<!--en-->
This chapter supplies the two injective operations that the generic coding of syntax requires over the carrier of the cumulative hierarchy: the numerals `#_`{.Agda}, injective by `#-inj`{.Agda}, and the Kuratowski ordered pair `pr`{.Agda}, injective by `pr-inj`{.Agda}. Feeding them to the generic construction yields `VCode`{.Agda}, the coding of terms and formulas as elements of `V♯`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω₀r`{.Agda}, an instance of Ω¬¬-resizing, one half of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在累积层级的载体上提供通用语法编码所需的两个单射运算：数码 `#_`{.Agda}，其单射性为 `#-inj`{.Agda}；以及 Kuratowski 有序对 `pr`{.Agda}，其单射性为 `pr-inj`{.Agda}。把它们交给通用构造，便得到 `VCode`{.Agda}，即把词项与公式编码为 `V♯`{.Agda} 的元素。本章以宇宙层级 `ℓ`{.Agda} 和稳定命题宇宙换级 `Ω₀r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理层化命题宇宙换级的一半。
<!--ja-->
本章は累積階層の台の上に、構文の一般的な符号化が要求する二つの単射な操作を与える。すなわち、単射性が `#-inj`{.Agda} で示される数項 `#_`{.Agda} と、単射性が `pr-inj`{.Agda} で示される Kuratowski の順序対 `pr`{.Agda} である。これらを一般的な構成に渡して、項と論理式を `V♯`{.Agda} の元として符号化する `VCode`{.Agda} を得る。本章は宇宙レベル `ℓ`{.Agda} と安定命題宇宙リサイズ `Ω₀r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である層化命題宇宙リサイズの半分である。
<!--/-->

```agda
module V.Coding {ℓ : Level} (Ω₀r : isEssSmall (Ω₀ ℓ)) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∣_∣♯; rec♯ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
import FOL.Coding
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; ∈-irrefl; Path♯; nullPath )
open import V.Constructions {ℓ} Ω₀r
  using ( ⁅_⁆s; singl→; singl←; ⁅_,_⁆; pair→; pair←; #_; self∈sucV; ∈sucV-inl )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Data.Nat.Order using ( _<_; <-split; ¬-<-zero; _≟_; lt; eq; gt )
```

```agda
#mono : (m n : ℕ) → m < n → # m ∈ᵗ # n
#mono m zero    m<0    = ⊥₀-rec (¬-<-zero m<0)
#mono m (suc n) m<sucn = ⊎-rec
  (λ m<n → ∈sucV-inl (#mono m n m<n))
  (λ m≡n → subst (λ M → # M ∈ᵗ # suc n) (sym m≡n) (self∈sucV (# n)))
  (<-split m<sucn)

#-inj : (m n : ℕ) → # m ≡ # n → m ≡ n
#-inj m n #m≡#n with m ≟ n
... | eq m≡n = m≡n
... | lt m<n = ⊥₀-rec (∈-irrefl (# n) (subst (_∈ᵗ # n) #m≡#n (#mono m n m<n)))
... | gt n<m = ⊥₀-rec (∈-irrefl (# m) (subst (_∈ᵗ # m) (sym #m≡#n) (#mono n m n<m)))

#-inj′ : ∀ {m n} → # m ≡ # n → m ≡ n
#-inj′ {m} {n} = #-inj m n
```

```agda
private
  inl∈⁅,⁆ : {a b x : V♯} → x ≡ a → x ∈ᵗ ⁅ a , b ⁆
  inl∈⁅,⁆ e = pair← ∣ inl e ∣♯

  inr∈⁅,⁆ : {a b x : V♯} → x ≡ b → x ∈ᵗ ⁅ a , b ⁆
  inr∈⁅,⁆ e = pair← ∣ inr e ∣♯

  singl-inj : {a c : V♯} → ⁅ a ⁆s ≡ ⁅ c ⁆s → a ≡ c
  singl-inj {a} q = singl→ (subst (a ∈ᵗ_) q (singl← refl))

  singl≡pair : {a c d : V♯} → ⁅ a ⁆s ≡ ⁅ c , d ⁆ → (c ≡ a) × (d ≡ a)
  singl≡pair {a} {c} {d} q =
      singl→ (subst (c ∈ᵗ_) (sym q) (inl∈⁅,⁆ {a = c} {b = d} refl))
    , singl→ (subst (d ∈ᵗ_) (sym q) (inr∈⁅,⁆ {a = c} {b = d} refl))
```

```agda
pr : V♯ → V♯ → V♯
pr a b = ⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆

pr-inj : ∀ {a b c d} → pr a b ≡ pr c d → (a ≡ c) × (b ≡ d)
pr-inj {a} {b} {c} {d} p = a≡c , b≡d
  where
  a≡c : a ≡ c
  a≡c = rec♯ (Path♯ a c) (nullPath a c) (⊎-rec singl-inj (λ e → sym (singl≡pair e .fst)))
    (pair→ (subst (⁅ a ⁆s ∈ᵗ_) p (inl∈⁅,⁆ {b = ⁅ a , b ⁆} refl)))

  d≡b-from-K : a ≡ b → d ≡ b
  d≡b-from-K a≡b = rec♯ (Path♯ d b) (nullPath d b)
    (⊎-rec
      (λ e → singl≡pair (sym e) .snd ∙ a≡b)
      (λ e → rec♯ (Path♯ d b) (nullPath d b)
        (⊎-rec (λ d≡a → d≡a ∙ a≡b) (λ d≡b → d≡b))
        (pair→ (subst (d ∈ᵗ_) e (inr∈⁅,⁆ {a = c} refl)))))
    (pair→ (subst (⁅ c , d ⁆ ∈ᵗ_) (sym p) (inr∈⁅,⁆ {a = ⁅ c ⁆s} refl)))

  b≡d : b ≡ d
  b≡d = rec♯ (Path♯ b d) (nullPath b d)
    (⊎-rec
      (λ e → sym (d≡b-from-K (a≡c ∙ sym (singl≡pair (sym e) .snd))))
      (λ e → rec♯ (Path♯ b d) (nullPath b d)
        (⊎-rec (λ b≡c → sym (d≡b-from-K (a≡c ∙ sym b≡c))) (λ b≡d → b≡d))
        (pair→ (subst (b ∈ᵗ_) e (inr∈⁅,⁆ {a = a} refl)))))
    (pair→ (subst (⁅ a , b ⁆ ∈ᵗ_) p (inr∈⁅,⁆ {a = ⁅ a ⁆s} refl)))
```

```agda
module VCode = FOL.Coding {ℓ} 𝒮ᵥ pr pr-inj #_ #-inj′
```
