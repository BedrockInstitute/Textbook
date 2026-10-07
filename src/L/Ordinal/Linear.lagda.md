```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Ordinals are linearly ordered by membership
<!--zh-->
# 序数由成员关系线性排序
<!--ja-->
# 順序数は所属によって線形に順序付けられる
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

<!--en-->
This chapter proves that ordinals are linearly ordered by membership: of any two ordinals, one belongs to the other or the two are equal (`ord-tri`{.Agda}), stated with the sheaf existential. The proof reasons classically inside the logic of sheaves, by induction along membership into null propositions, together with extensionality. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明序数按成员关系线性有序：任意两个序数中，一个属于另一个，或者二者相等 (`ord-tri`{.Agda})，该结论以层化存在量化陈述。证明在层的逻辑内部作经典推理，借助到零化命题的沿成员关系归纳，并使用外延性。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、順序数が帰属関係によって線型順序をなすこと、すなわち任意の二つの順序数について一方が他方に属するか二つが等しいこと (`ord-tri`{.Agda}) を示す。この結論は層化存在量化で述べられる。証明は層の論理の内部で古典的に推論し、零化命題への帰属関係に沿った帰納と外延性を用いる。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Ordinal.Linear {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯ )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; extensionality; ∈-induction )
open import V.Presentation {ℓ} Ωr using ( isProp∈ᵗ )
open import L.Constructible {ℓ} Ωr using ( IsOrd )
open import L.Ordinal {ℓ} Ωr using ( mem-ord )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Classical (ΩResizing→Resizing Ωr) using ( null→stable; byCases )
```

```agda
_⊆ᵇ_ : S → S → Type (ℓ-suc ℓ)
A ⊆ᵇ B = (x : S) → x ∈ᵗ A → x ∈ᵗ B

⊆ᵇ-prop : (A B : S) → hProp (ℓ-suc ℓ)
⊆ᵇ-prop A B = (A ⊆ᵇ B) , isPropΠ (λ x → isPropΠ (λ _ → isProp∈ᵗ x B))

ext-⊆ᵇ : {A B : S} → A ⊆ᵇ B → B ⊆ᵇ A → A ≡ B
ext-⊆ᵇ {A} {B} = extensionality A B

¬⊆ᵇ→witness : (A B : S) → (A ⊆ᵇ B → ⊥₀)
            → ∥ Σ[ a ∶ S ] ((a ∈ᵗ A) × (a ∈ᵗ B → ⊥₀)) ∥♯[ ℓ ]
¬⊆ᵇ→witness A B ¬sub = null→stable Witness (isNull∥∥♯ _) λ ¬wit → ¬sub λ x x∈A →
  null→stable ((x ∈ˢ B) .fst) ((x ∈ˢ B) .snd) λ ¬x∈B → ¬wit ∣ x , (x∈A , ¬x∈B) ∣♯
  where
  Witness : hProp (ℓ-suc ℓ)
  Witness = ∥ Σ[ a ∶ S ] ((a ∈ᵗ A) × (a ∈ᵗ B → ⊥₀)) ∥♯ₚ[ ℓ ]
```

```agda
Tri : S → S → Type (ℓ-suc ℓ)
Tri A B = (A ∈ᵗ B) ⊎ ((A ≡ B) ⊎ (B ∈ᵗ A))

Tri♯ : S → S → hProp (ℓ-suc ℓ)
Tri♯ A B = ∥ Tri A B ∥♯ₚ[ ℓ ]

ord-tri : (A : S) → IsOrd A → (B : S) → IsOrd B → ∥ Tri A B ∥♯[ ℓ ]
ord-tri = ∈-induction ZA nullZA stepA
  where
  ZA : S → hProp (ℓ-suc ℓ)
  ZA A = (IsOrd A → (B : S) → IsOrd B → ∥ Tri A B ∥♯[ ℓ ])
       , isPropΠ λ _ → isPropΠ λ B → isPropΠ λ _ → Tri♯ A B .snd
  nullZA : (A : S) → isNull ℓ (ZA A)
  nullZA A P d f o B o' = isNull∥∥♯ _ P d λ p → f p o B o'

  stepA : (A : S) → (∀ A' → A' ∈ᵗ A → ⟨ ZA A' ⟩) → ⟨ ZA A ⟩
  stepA A IHA ordA = ∈-induction ZB nullZB stepB
    where
    ZB : S → hProp (ℓ-suc ℓ)
    ZB B = (IsOrd B → ∥ Tri A B ∥♯[ ℓ ]) , isPropΠ λ _ → Tri♯ A B .snd
    nullZB : (B : S) → isNull ℓ (ZB B)
    nullZB B P d f o = isNull∥∥♯ _ P d λ p → f p o

    stepB : (B : S) → (∀ B' → B' ∈ᵗ B → IsOrd B' → ∥ Tri A B' ∥♯[ ℓ ])
          → IsOrd B → ∥ Tri A B ∥♯[ ℓ ]
    stepB B IHB ordB =
      byCases (⊆ᵇ-prop A B) (Tri♯ A B) (isNull∥∥♯ _)
        (λ A⊆B → byCases (⊆ᵇ-prop B A) (Tri♯ A B) (isNull∥∥♯ _)
          (λ B⊆A → ∣ inr (inl (ext-⊆ᵇ A⊆B B⊆A)) ∣♯)
          (λ ¬B⊆A → ∣ inl (rec♯ ((A ∈ˢ B) .fst) ((A ∈ˢ B) .snd) fromB
                                (¬⊆ᵇ→witness B A ¬B⊆A)) ∣♯))
        (λ ¬A⊆B → ∣ inr (inr (rec♯ ((B ∈ˢ A) .fst) ((B ∈ˢ A) .snd) fromA
                                   (¬⊆ᵇ→witness A B ¬A⊆B))) ∣♯)
      where
      fromB : Σ[ b ∶ S ] ((b ∈ᵗ B) × (b ∈ᵗ A → ⊥₀)) → A ∈ᵗ B
      fromB (b , (b∈B , ¬b∈A)) = rec♯ ((A ∈ˢ B) .fst) ((A ∈ˢ B) .snd) at
        (IHB b b∈B (mem-ord {A = B} ordB b b∈B))
        where
        at : Tri A b → A ∈ᵗ B
        at (inl A∈b)       = ordB .fst A∈b b∈B
        at (inr (inl A≡b)) = subst (_∈ᵗ B) (sym A≡b) b∈B
        at (inr (inr b∈A)) = ⊥₀-rec (¬b∈A b∈A)

      fromA : Σ[ a ∶ S ] ((a ∈ᵗ A) × (a ∈ᵗ B → ⊥₀)) → B ∈ᵗ A
      fromA (a , (a∈A , ¬a∈B)) = rec♯ ((B ∈ˢ A) .fst) ((B ∈ˢ A) .snd) at
        (IHA a a∈A (mem-ord {A = A} ordA a a∈A) B ordB)
        where
        at : Tri a B → B ∈ᵗ A
        at (inl a∈B)       = ⊥₀-rec (¬a∈B a∈B)
        at (inr (inl a≡B)) = subst (_∈ᵗ A) a≡B a∈A
        at (inr (inr B∈a)) = ordA .fst B∈a a∈A
```
