```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Cantor–Schröder–Bernstein inside L
<!--zh-->
# L 内部的 Cantor–Schröder–Bernstein 定理
<!--ja-->
# L の内部における Cantor–Schröder–Bernstein の定理
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter proves the Cantor–Schröder–Bernstein theorem inside the constructible universe: if two constructible sets have coded injections in both directions (`InjL`{.Agda}), then `mutual-inj→bijection`{.Agda} gives a bijection between their member types, stated with the sheaf existential. It does so by reading each coded injection as a function of member types (`readL`{.Agda}) and applying the theorem proved for the hierarchy. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙内部证明 Cantor–Schröder–Bernstein 定理：若两个可构造集合之间有双向的编码单射 (`InjL`{.Agda})，则 `mutual-inj→bijection`{.Agda} 给出它们成员类型之间的一个双射，以层化存在量化陈述。做法是把每个编码单射读作成员类型之间的函数 (`readL`{.Agda})，再应用为累积层级证明的定理。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能宇宙の内部で Cantor–Schröder–Bernstein の定理を証明する。二つの構成可能集合の間に両方向の符号化された単射 (`InjL`{.Agda}) があるとき、`mutual-inj→bijection`{.Agda} はそれらの成員の型の間の全単射を層化存在量化で述べて与える。各符号化された単射を成員の型の間の関数として読み (`readL`{.Agda})、累積階層について証明した定理を適用する。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.CantorBernstein {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure )
open import V.Presentation {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ⟪_⟫; isSet⟪⟫; isSheaf⟪⟫ )
open import V.CantorBernstein {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( module MutualInj )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ )
open import L.Cardinal {ℓ} Ω♯⁺r using ( InjCode; InjL )
open import L.Coding.Injection {ℓ} Ω♯⁺r using ( module Small )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
```

```agda
setPL : (a : S) → isSet (⟪ a .fst ⟫)
setPL a = isSet⟪⟫ (a .fst)

readL : (a b : S) → Σ[ F ∶ S ] InjCode F a b
      → Σ[ f ∶ (⟪ a .fst ⟫ → ⟪ b .fst ⟫) ] ((x y : ⟪ a .fst ⟫) → f x ≡ f y → x ≡ y)
readL a b (F , sv , dm , ij , ran) = SM.small , SM.small-inj
  where
  module SM = Small F a b sv dm ij ran

module MutualInjL = MutualInj S (λ a → ⟪ a .fst ⟫)
  (λ a b → Σ[ F ∶ S ] InjCode F a b) setPL (λ a → isSheaf⟪⟫ (a .fst)) readL

Bijection : S → S → Type (ℓ-suc ℓ)
Bijection a b = Σ[ h ∶ (⟪ a .fst ⟫ → ⟪ b .fst ⟫) ]
  (((x y : ⟪ a .fst ⟫) → h x ≡ h y → x ≡ y)
  × ((y : ⟪ b .fst ⟫) → ∥ Σ[ x ∶ ⟪ a .fst ⟫ ] (h x ≡ y) ∥♯[ ℓ ]))

mutual-inj→bijection : (a b : S) → InjL a b → InjL b a → ∥ Bijection a b ∥♯[ ℓ ]
mutual-inj→bijection a b fwd bwd =
  rec♯ ∥ Bijection a b ∥♯ₚ[ ℓ ] (null∥∥♯ _)
    (λ u → rec♯ ∥ Bijection a b ∥♯ₚ[ ℓ ] (null∥∥♯ _)
      (λ v → ∣ MutualInjL.mutual→bijection a b u v ∣♯) bwd)
    fwd
```
