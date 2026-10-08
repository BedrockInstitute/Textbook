```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Locating ordinals in the constructible hierarchy
<!--zh-->
# 在可构造层级中定位序数
<!--ja-->
# 構成可能階層の中で順序数を位置付ける
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter locates the ordinals within the stages of the constructible hierarchy: an ordinal in a stage belongs to the stage's index (`ord∈Lset→∈`{.Agda}), and every ordinal appears at its successor stage (`ord∈Lset-suc`{.Agda}). It also gives a bounded formula `φ-ord`{.Agda} that recognizes ordinals, and shows that every ordinal lies in the constructible universe (`isL-ord`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章确定序数在可构造层级各层中的位置：出现在某一层中的序数属于该层的索引 (`ord∈Lset→∈`{.Agda})，而每个序数都在它的后继层中出现 (`ord∈Lset-suc`{.Agda})。本章还给出识别序数的有界公式 `φ-ord`{.Agda}，并证明每个序数都属于可构造宇宙 (`isL-ord`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、順序数が構成可能階層の各段階のどこに現れるかを定める。段階に現れる順序数はその段階の添字に属し (`ord∈Lset→∈`{.Agda})、すべての順序数はその後者の段階に現れる (`ord∈Lset-suc`{.Agda})。また順序数を認識する有界な論理式 `φ-ord`{.Agda} を与え、すべての順序数が構成可能宇宙に属すること (`isL-ord`{.Agda}) を示す。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Ordinal.Stages {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null⊥; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯ )
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∀̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-∧; δ-∀∈ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; extensionality; ∈-induction; ∈-irrefl )
open import V.Presentation {ℓ} (Ω♯r→Ω₀r Ωr) using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber; isProp∈ᵗ )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr) using ( sucV; ∈sucV→; ∈sucV-inl; self∈sucV )
open import L.Definability {ℓ} Ωr using ( module DefOf )
open import L.Constructible {ℓ} Ωr
  using ( IsOrd; isTransV; Lset; Lset-trans; 𝒟ₒ; 𝒟ₒ-intro; 𝒟ₒ-inv; Lset-mono; Lset-in; Lset-out
        ; isL; Lset→isL )
open import L.Ordinal {ℓ} Ωr using ( mem-ord; suc-ord )
open import L.Ordinal.Linear {ℓ} Ωr using ( Tri; ord-tri )
open import L.Rank {ℓ} Ωr using ( rank; rank-upper; rank-ord; rank-fix )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
private
  ∈-case : (a b : S) → a ∈ᵗ b → a ∈ᵗ sucV b
  ∈-case a b a∈b = ∈sucV-inl a∈b

  ≡-case : (a b : S) → a ≡ b → a ∈ᵗ sucV b
  ≡-case a b a≡b = subst (_∈ᵗ sucV b) (sym a≡b) (self∈sucV b)

  wit-case : (a b : S) → ((y : S) → y ∈ᵗ a → y ∈ᵗ b) → b ∈ᵗ a → a ∈ᵗ sucV b
  wit-case a b a⊆b b∈a = ⊥₀-rec (∈-irrefl b (a⊆b b b∈a))

⊆→∈suc : (a b : S) → IsOrd a → IsOrd b
       → ((y : S) → y ∈ᵗ a → y ∈ᵗ b) → a ∈ᵗ sucV b
⊆→∈suc a b orda ordb a⊆b = rec♯ ((a ∈ˢ sucV b) .fst) ((a ∈ˢ sucV b) .snd)
  (⊎-rec (∈-case a b) (⊎-rec (≡-case a b) (wit-case a b a⊆b)))
  (ord-tri a orda b ordb)
```

```agda
private
  Out : S → S → Type (ℓ-suc ℓ)
  Out β α = (sucV β ∈ᵗ α) ⊎ (sucV β ≡ α)

  overshoot : (β α : S) → IsOrd α → β ∈ᵗ α → α ∈ᵗ sucV β → ⊥₀
  overshoot β α ordα β∈α α∈sβ = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ)
    (⊎-rec (λ α∈β → lift (∈-irrefl α (ordα .fst α∈β β∈α)))
           (λ α≡β → lift (∈-irrefl α (subst (_∈ᵗ α) (sym α≡β) β∈α))))
    (∈sucV→ α∈sβ) .lower

suc∈or≡ : (β α : S) → IsOrd β → IsOrd α → β ∈ᵗ α
        → ∥ (sucV β ∈ᵗ α) ⊎ (sucV β ≡ α) ∥♯[ ℓ ]
suc∈or≡ β α ordβ ordα β∈α =
  rec♯ ∥ Out β α ∥♯ₚ[ ℓ ] (null∥∥♯ _) go (ord-tri (sucV β) (suc-ord ordβ) α ordα)
  where
  go : Tri (sucV β) α → ∥ Out β α ∥♯[ ℓ ]
  go (inl s∈α)        = ∣ inl s∈α ∣♯
  go (inr (inl s≡α))  = ∣ inr s≡α ∣♯
  go (inr (inr α∈sβ)) = ⊥₀-rec (overshoot β α ordα β∈α α∈sβ)
```

```agda
Lset-cumul : (β α : S) → IsOrd β → IsOrd α → β ∈ᵗ α
           → β ∈ᵗ Lset (sucV β) → β ∈ᵗ Lset α
Lset-cumul β α ordβ ordα β∈α β∈Lsβ =
  rec♯ ((β ∈ˢ Lset α) .fst) ((β ∈ˢ Lset α) .snd)
    (⊎-rec (λ s∈α → Lset-mono {α = α} {β = sucV β} s∈α {x = β} β∈Lsβ)
           (λ s≡α → subst (λ w → β ∈ᵗ Lset w) s≡α β∈Lsβ))
    (suc∈or≡ β α ordβ ordα β∈α)
```

```agda
rank-Lset : (α : S) → IsOrd α → (x : S) → x ∈ᵗ Lset α → rank x ∈ᵗ α
rank-Lset = ∈-induction Z nullZ step
  where
  Z : S → hProp (ℓ-suc ℓ)
  Z α = (IsOrd α → (x : S) → x ∈ᵗ Lset α → rank x ∈ᵗ α)
      , isPropΠ λ _ → isPropΠ λ x → isPropΠ λ _ → isProp∈ᵗ (rank x) α
  nullZ : (α : S) → isNull ℓ (Z α)
  nullZ α P d f o x r = (rank x ∈ˢ α) .snd P d λ p → f p o x r

  step : (α : S)
       → (∀ β → β ∈ᵗ α → IsOrd β → (x : S) → x ∈ᵗ Lset β → rank x ∈ᵗ β)
       → IsOrd α → (x : S) → x ∈ᵗ Lset α → rank x ∈ᵗ α
  step α IH ordα x x∈Lα =
    rec♯ ((rank x ∈ˢ α) .fst) ((rank x ∈ˢ α) .snd) fromStage (Lset-out α x x∈Lα)
    where
    fromStage : Σ[ β ∶ S ] ((β ∈ᵗ α) × (x ∈ᵗ 𝒟ₒ (Lset β))) → rank x ∈ᵗ α
    fromStage (β , β∈α , x∈𝒟ₒLβ) = rankx∈α
      where
      ordβ : IsOrd β
      ordβ = mem-ord {A = α} ordα β β∈α
      x⊆Lβ : (y : S) → y ∈ᵗ x → y ∈ᵗ Lset β
      x⊆Lβ = DefOf.Def∋⊆A (Lset β) x (𝒟ₒ-inv (Lset β) x x∈𝒟ₒLβ)
      ry∈β : (y : S) → y ∈ᵗ x → rank y ∈ᵗ β
      ry∈β y y∈x = IH β β∈α ordβ y (x⊆Lβ y y∈x)
      rankx⊆β : (z : S) → z ∈ᵗ rank x → z ∈ᵗ β
      rankx⊆β = rank-upper x β ordβ ry∈β
      rankx∈α : rank x ∈ᵗ α
      rankx∈α = rec♯ ((rank x ∈ˢ α) .fst) ((rank x ∈ˢ α) .snd)
        (⊎-rec (λ rx∈β → ordα .fst rx∈β β∈α)
               (λ rx≡β → subst (_∈ᵗ α) (sym rx≡β) β∈α))
        (∈sucV→ (⊆→∈suc (rank x) β (rank-ord x) ordβ rankx⊆β))

ord∈Lset→∈ : (α : S) → IsOrd α → (x : S) → IsOrd x → x ∈ᵗ Lset α → x ∈ᵗ α
ord∈Lset→∈ α ordα x ordx x∈Lα =
  subst (_∈ᵗ α) (rank-fix x ordx) (rank-Lset α ordα x x∈Lα)
```

```agda
φ-ord : ∀ {ℓk} {K : Type ℓk} → Formula K 1
φ-ord =
  (∀̇∈ (var zero) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc zero)))))
  ∧̇
  (∀̇∈ (var zero)
    (∀̇∈ (var zero) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc zero))))))

φ-ord-Δ₀ : ∀ {ℓk} {K : Type ℓk} → Δ₀ (φ-ord {K = K})
φ-ord-Δ₀ = δ-∧ (δ-∀∈ (δ-∀∈ δ-∈)) (δ-∀∈ (δ-∀∈ (δ-∀∈ δ-∈)))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module OrdAt (α : S) (ordα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    A : S
    A = Lset α
    module DefA = DefOf A
    module RefA = DefA.Refine (Lset-trans α)
    open RefA.Abs using ( _⊨ᵛ_ )

    φ : Formula ⟪ A ⟫ 1
    φ = φ-ord {K = ⟪ A ⟫}

  ⊨ᵛ→ord : (m : ⟪ A ⟫) → ⟨ (⟪ A ⟫↪ m ∷ []) ⊨ᵛ (mapFo DefA.ι φ) ⟩♯
         → IsOrd (⟪ A ⟫↪ m)
  ⊨ᵛ→ord m sat = transB , memTransB
    where
    transB : isTransV (⟪ A ⟫↪ m)
    transB {x} {y} y∈x x∈B = sat .fst x x∈B y y∈x
    memTransB : (x : S) → x ∈ᵗ ⟪ A ⟫↪ m → isTransV x
    memTransB x x∈B {y} {z} z∈y y∈x = sat .snd x x∈B y y∈x z z∈y

  ord→⊨ᵛ : (m : ⟪ A ⟫) → IsOrd (⟪ A ⟫↪ m)
         → ⟨ (⟪ A ⟫↪ m ∷ []) ⊨ᵛ (mapFo DefA.ι φ) ⟩♯
  ord→⊨ᵛ m ord = c1 , c2
    where
    c1 : (x : S) → x ∈ᵗ ⟪ A ⟫↪ m → (y : S) → y ∈ᵗ x → y ∈ᵗ ⟪ A ⟫↪ m
    c1 x x∈B y y∈x = ord .fst y∈x x∈B
    c2 : (x : S) → x ∈ᵗ ⟪ A ⟫↪ m → (y : S) → y ∈ᵗ x
       → (z : S) → z ∈ᵗ y → z ∈ᵗ x
    c2 x x∈B y y∈x z z∈y = ord .snd x x∈B z∈y y∈x

  defSet-φ-ord : ((β : S) → β ∈ᵗ α → β ∈ᵗ A) → DefA.defSet φ ≡ α
  defSet-φ-ord α⊆A = extensionality (DefA.defSet φ) α sub₁ sub₂
    where
    sub₁ : (y : S) → y ∈ᵗ DefA.defSet φ → y ∈ᵗ α
    sub₁ y y∈def = ord∈Lset→∈ α ordα y ordy y∈A
      where
      y∈A : y ∈ᵗ A
      y∈A = DefA.defSet⊆A φ y y∈def
      m : ⟪ A ⟫
      m = ∈-asFiber y∈A .fst
      q : ⟪ A ⟫↪ m ≡ y
      q = ∈-asFiber y∈A .snd
      sat : ⟨ (⟪ A ⟫↪ m ∷ []) ⊨ᵛ (mapFo DefA.ι φ) ⟩♯
      sat = subst ⟨_⟩♯ (RefA.abs-defSet φ φ-ord-Δ₀ m)
              (subst (_∈ᵗ DefA.defSet φ) (sym q) y∈def)
      ordy : IsOrd y
      ordy = subst IsOrd q (⊨ᵛ→ord m sat)

    sub₂ : (y : S) → y ∈ᵗ α → y ∈ᵗ DefA.defSet φ
    sub₂ y y∈α = subst (_∈ᵗ DefA.defSet φ) q
      (subst ⟨_⟩♯ (sym (RefA.abs-defSet φ φ-ord-Δ₀ m)) sat)
      where
      ordy : IsOrd y
      ordy = mem-ord {A = α} ordα y y∈α
      y∈A : y ∈ᵗ A
      y∈A = α⊆A y y∈α
      m : ⟪ A ⟫
      m = ∈-asFiber y∈A .fst
      q : ⟪ A ⟫↪ m ≡ y
      q = ∈-asFiber y∈A .snd
      sat : ⟨ (⟪ A ⟫↪ m ∷ []) ⊨ᵛ (mapFo DefA.ι φ) ⟩♯
      sat = ord→⊨ᵛ m (subst IsOrd (sym q) ordy)
```

</div>
</details>

```agda
private
  𝒟ₒ→Lset-suc : (α : S) → α ∈ᵗ 𝒟ₒ (Lset α) → α ∈ᵗ Lset (sucV α)
  𝒟ₒ→Lset-suc α α∈𝒟ₒ = Lset-in (sucV α) α α (self∈sucV α) α∈𝒟ₒ

ord∈Lset-suc : (α : S) → IsOrd α → α ∈ᵗ Lset (sucV α)
ord∈Lset-suc = ∈-induction Z nullZ step
  where
  Z : S → hProp (ℓ-suc ℓ)
  Z α = (IsOrd α → α ∈ᵗ Lset (sucV α)) , isPropΠ λ _ → isProp∈ᵗ α (Lset (sucV α))
  nullZ : (α : S) → isNull ℓ (Z α)
  nullZ α P d f o = (α ∈ˢ Lset (sucV α)) .snd P d λ p → f p o

  step : (α : S) → (∀ β → β ∈ᵗ α → IsOrd β → β ∈ᵗ Lset (sucV β))
       → IsOrd α → α ∈ᵗ Lset (sucV α)
  step α IH ordα = 𝒟ₒ→Lset-suc α α∈𝒟ₒ
    where
    α⊆A : (β : S) → β ∈ᵗ α → β ∈ᵗ Lset α
    α⊆A β β∈α = Lset-cumul β α ordβ ordα β∈α (IH β β∈α ordβ)
      where
      ordβ : IsOrd β
      ordβ = mem-ord {A = α} ordα β β∈α
    α∈𝒟ₒ : α ∈ᵗ 𝒟ₒ (Lset α)
    α∈𝒟ₒ = 𝒟ₒ-intro (Lset α) α
      ∣ φ-ord {K = ⟪ Lset α ⟫} , OrdAt.defSet-φ-ord α ordα α⊆A ∣♯
```

```agda
opaque
  isL-ord : (x : V♯) → IsOrd x → ⟨ isL x ⟩
  isL-ord x ox = Lset→isL (sucV x) (suc-ord ox) x (ord∈Lset-suc x ox)

ordL : (x : V♯) → IsOrd x → Σ[ x ∶ V♯ ] ⟨ isL x ⟩
ordL x ox = x , isL-ord x ox
```
