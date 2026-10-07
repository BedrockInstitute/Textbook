```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The basic axioms
<!--zh-->
# 基本公理
<!--ja-->
# 基本公理
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter proves the first axioms of set theory in the constructible universe, with its structure `𝒮ʟ`{.Agda}: extensionality (`extensionalL`{.Agda}), foundation (`foundationL`{.Agda}), and the existence of the empty set, pairs and unions (`hasEmptyL`{.Agda}, `hasPairL`{.Agda}, `hasUnionL`{.Agda}). The tools are that a definable subset of a stage is constructible (`𝒟ₒ→isL`{.Agda}), that the next stage consists of the definable subsets of the present one (`Lset-suc`{.Agda}), and that two ordinals have a common strict upper bound. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙及其结构 `𝒮ʟ`{.Agda} 中证明集合论的最初几条公理：外延性 (`extensionalL`{.Agda})、基础 (`foundationL`{.Agda})，以及空集、配对与并集的存在 (`hasEmptyL`{.Agda}、`hasPairL`{.Agda}、`hasUnionL`{.Agda})。所用的工具是：某一层的可定义子集是可构造的 (`𝒟ₒ→isL`{.Agda})，下一层恰由本层的可定义子集组成 (`Lset-suc`{.Agda})，以及两个序数有共同的严格上界。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能宇宙とその構造 `𝒮ʟ`{.Agda} において、集合論の最初のいくつかの公理を証明する。外延性 (`extensionalL`{.Agda})、基礎 (`foundationL`{.Agda})、および空集合、対、和集合の存在 (`hasEmptyL`{.Agda}、`hasPairL`{.Agda}、`hasUnionL`{.Agda}) である。用いる道具は、段階の定義可能部分集合が構成可能であること (`𝒟ₒ→isL`{.Agda})、次の段階が現在の段階の定義可能部分集合からなること (`Lset-suc`{.Agda})、そして二つの順序数が共通の真の上界をもつことである。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Axioms.Basic {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯; ⟨_⟩♯; hProp♯≡; sepHProp♯; glueSheaf; glueSheaf-β
        ; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯; isNull∥∥♯; module Connectives )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.Syntax using ( Formula; var; con; _≐_; _∈̇_; _∨̇_; ⊤̇; ⊥̇; ∃̇∈ )
open import FOL.ZFStructure
  using ( ZFStructure; sheafTruth; module TruthView; ↾-reflects )
import FOL.ZFModel
open import V.Hierarchy {ℓ}
  using ( V♯; sett; _∈_; 𝒮ᵥ; isSheafV♯; extensionality; extensionalV; ∈-induction )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber )
open import V.Constructions {ℓ} Ωr
  using ( ∅; ∅-empty; ⁅_,_⁆; pair→; pair←; ⁅_⁆s; singl→; singl←; ⋃_; ⋃→; ⋃←
        ; sucV; ∈sucV→; self∈sucV; sett-out )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Definability {ℓ} Ωr using ( module DefOf )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; nullIsL; isL-trans; IsOrd; Lset; Lset-trans
        ; 𝒟ₒ; 𝒟ₒ-intro; Lset-in; Lset-out; Lset⊆𝒟ₒ
        ; Lset-mono; Lset→isL )
open import L.Ordinal {ℓ} Ωr using ( ∅-ord; suc-ord; bound2 )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open ZFStructure 𝒮ʟ
private module LT = TruthView 𝒮ʟ (sheafTruth _)
open Connectives {ℓ}

module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf; setOf-unique )
```

```agda
𝒟ₒ→isL : (σ : V♯) → IsOrd σ → (x : V♯) → x ∈ᵗ 𝒟ₒ (Lset σ) → ⟨ isL x ⟩
𝒟ₒ→isL σ oσ x x∈𝒟ₒσ = Lset→isL (sucV σ) (suc-ord oσ) x
  (Lset-in (sucV σ) σ x (self∈sucV σ) x∈𝒟ₒσ)

defSet→isL : (σ : V♯) → IsOrd σ → (x : V♯)
           → ∥ Σ[ φ ∶ Formula ⟪ Lset σ ⟫ 1 ] (DefOf.defSet (Lset σ) φ ≡ x) ∥♯[ ℓ ]
           → ⟨ isL x ⟩
defSet→isL σ oσ x p = 𝒟ₒ→isL σ oσ x (𝒟ₒ-intro (Lset σ) x p)

opaque
  isL-Lset : (β : V♯) → IsOrd β → ⟨ isL (Lset β) ⟩
  isL-Lset β oβ = 𝒟ₒ→isL β oβ (Lset β)
    (𝒟ₒ-intro (Lset β) (Lset β) ∣ ⊤̇ , DefOf.defSet⊤≡A (Lset β) ∣♯)

LsetS : (β : V♯) → IsOrd β → S
LsetS β oβ = Lset β , isL-Lset β oβ
```

```agda
Lset-suc : (σ : V♯) → Lset (sucV σ) ≡ 𝒟ₒ (Lset σ)
Lset-suc σ = extensionality (Lset (sucV σ)) (𝒟ₒ (Lset σ)) sub₁ sub₂
  where
  fromEarlier : (x : V♯)
              → Σ[ δ ∶ V♯ ] ((δ ∈ᵗ sucV σ) × (x ∈ᵗ 𝒟ₒ (Lset δ)))
              → x ∈ᵗ 𝒟ₒ (Lset σ)
  fromEarlier x t =
    rec♯ ((x ∈ 𝒟ₒ (Lset σ)) .fst) ((x ∈ 𝒟ₒ (Lset σ)) .snd)
      (⊎-rec (λ δ∈σ → Lset⊆𝒟ₒ σ x (Lset-in σ (t .fst) x δ∈σ (t .snd .snd)))
             (λ δ≡σ → subst (λ w → x ∈ᵗ 𝒟ₒ (Lset w)) δ≡σ (t .snd .snd)))
      (∈sucV→ (t .snd .fst))

  sub₁ : (x : V♯) → x ∈ᵗ Lset (sucV σ) → x ∈ᵗ 𝒟ₒ (Lset σ)
  sub₁ x x∈ = rec♯ ((x ∈ 𝒟ₒ (Lset σ)) .fst) ((x ∈ 𝒟ₒ (Lset σ)) .snd)
    (fromEarlier x) (Lset-out (sucV σ) x x∈)

  sub₂ : (x : V♯) → x ∈ᵗ 𝒟ₒ (Lset σ) → x ∈ᵗ Lset (sucV σ)
  sub₂ x x∈ = Lset-in (sucV σ) σ x (self∈sucV σ) x∈

opaque
  isL-𝒟ₒ : (σ : V♯) → IsOrd σ → ⟨ isL (𝒟ₒ (Lset σ)) ⟩
  isL-𝒟ₒ σ oσ = subst (λ w → ⟨ isL w ⟩) (Lset-suc σ)
    (isL-Lset (sucV σ) (suc-ord oσ))

𝒟ₒS : (σ : V♯) → IsOrd σ → S
𝒟ₒS σ oσ = 𝒟ₒ (Lset σ) , isL-𝒟ₒ σ oσ
```

```agda
finSet : (n : ℕ) → (Fin n → V♯) → V♯
finSet n h = sett (Lift {ℓ-zero} {ℓ} (Fin n)) (λ i → h (lower i))

finSet-in : (n : ℕ) (h : Fin n → V♯) (y : V♯)
          → ∥ Σ[ i ∶ Fin n ] (h i ≡ y) ∥♯[ ℓ ] → y ∈ᵗ finSet n h
finSet-in n h y = map♯ (λ t → lift (t .fst) , t .snd)

finSet-out : (n : ℕ) (h : Fin n → V♯) (y : V♯)
           → y ∈ᵗ finSet n h → ∥ Σ[ i ∶ Fin n ] (h i ≡ y) ∥♯[ ℓ ]
finSet-out n h y = map♯ (λ t → lower (t .fst) , t .snd)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module FinOf (σ : V♯) (oσ : IsOrd σ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module DefC = DefOf (Lset σ)

  finDisj : (n : ℕ) → (Fin n → ⟪ Lset σ ⟫) → Formula ⟪ Lset σ ⟫ 1
  finDisj 0    g = ⊥̇
  finDisj (suc n) g =
    (var zero ≐ con (g zero)) ∨̇ finDisj n (λ i → g (suc i))

  private
    Hitsₚ : (n : ℕ) (g : Fin n → ⟪ Lset σ ⟫) (y : V♯) → hProp (ℓ-suc ℓ)
    Hitsₚ n g y = ∥ Σ[ i ∶ Fin n ] (⟪ Lset σ ⟫↪ (g i) ≡ y) ∥♯ₚ[ ℓ ]

    Hits : (n : ℕ) (g : Fin n → ⟪ Lset σ ⟫) (y : V♯) → Type (ℓ-suc ℓ)
    Hits n g y = ⟨ Hitsₚ n g y ⟩

    sat→hits : (n : ℕ) (g : Fin n → ⟪ Lset σ ⟫) (m : ⟪ Lset σ ⟫)
             → ⟨ (DefC.ι m ∷ []) DefC.⊨ᵐ finDisj n g ⟩♯
             → Hits n g (⟪ Lset σ ⟫↪ m)
    sat→hits 0    g m bot = ⊥*-rec bot
    sat→hits (suc n) g m = rec♯ (Hitsₚ (suc n) g (⟪ Lset σ ⟫↪ m)) (isNull∥∥♯ _)
      (⊎-rec (λ e → ∣ zero , sym e ∣♯)
             (λ sat → map♯ (λ t → suc (t .fst) , t .snd)
                         (sat→hits n (λ i → g (suc i)) m sat)))

    hits→sat : (n : ℕ) (g : Fin n → ⟪ Lset σ ⟫) (m : ⟪ Lset σ ⟫)
             → Hits n g (⟪ Lset σ ⟫↪ m)
             → ⟨ (DefC.ι m ∷ []) DefC.⊨ᵐ finDisj n g ⟩♯
    hits→sat 0 g m =
      rec♯ (((DefC.ι m ∷ []) DefC.⊨ᵐ finDisj zero g) .fst)
           (((DefC.ι m ∷ []) DefC.⊨ᵐ finDisj zero g) .snd) (λ { (() , _) })
    hits→sat (suc n) g m =
      rec♯ (((DefC.ι m ∷ []) DefC.⊨ᵐ finDisj (suc n) g) .fst)
           (((DefC.ι m ∷ []) DefC.⊨ᵐ finDisj (suc n) g) .snd)
        (λ { (zero  , q) → ∣ inl (sym q) ∣♯
           ; (suc i , q) →
             ∣ inr (hits→sat n (λ j → g (suc j)) m ∣ i , q ∣♯) ∣♯ })

  defSet≡ : (n : ℕ) (g : Fin n → ⟪ Lset σ ⟫)
          → DefC.defSet (finDisj n g) ≡ finSet n (λ i → ⟪ Lset σ ⟫↪ (g i))
  defSet≡ n g = extensionality _ _ sub₁ sub₂
    where
    F : V♯
    F = finSet n (λ i → ⟪ Lset σ ⟫↪ (g i))
    D : V♯
    D = DefC.defSet (finDisj n g)

    sub₁ : (y : V♯) → y ∈ᵗ D → y ∈ᵗ F
    sub₁ y = sett-out ((y ∈ F) .fst) ((y ∈ F) .snd) λ t q →
      subst (_∈ᵗ F) q
        (finSet-in n (λ i → ⟪ Lset σ ⟫↪ (g i)) (⟪ Lset σ ⟫↪ (t .fst))
          (sat→hits n g (t .fst) (DefC.sat→ (finDisj n g) (t .fst) (t .snd))))

    memD : (i : Fin n) → ⟪ Lset σ ⟫↪ (g i) ∈ᵗ D
    memD i = ∣ (g i , s) , refl ∣♯
      where
      s : ⟨ DefC.smallSat (finDisj n g) (g i) ⟩
      s = DefC.sat← (finDisj n g) (g i) (hits→sat n g (g i) ∣ i , refl ∣♯)

    sub₂ : (y : V♯) → y ∈ᵗ F → y ∈ᵗ D
    sub₂ y y∈F = rec♯ ((y ∈ D) .fst) ((y ∈ D) .snd)
      (λ t → subst (_∈ᵗ D) (t .snd) (memD (t .fst)))
      (finSet-out n (λ i → ⟪ Lset σ ⟫↪ (g i)) y y∈F)

  finSet∈𝒟ₒ : (n : ℕ) (g : Fin n → ⟪ Lset σ ⟫)
            → finSet n (λ i → ⟪ Lset σ ⟫↪ (g i)) ∈ᵗ 𝒟ₒ (Lset σ)
  finSet∈𝒟ₒ n g = 𝒟ₒ-intro (Lset σ) _ ∣ finDisj n g , defSet≡ n g ∣♯

  finSetL : (n : ℕ) (h : Fin n → V♯) → ((i : Fin n) → h i ∈ᵗ Lset σ)
          → ⟨ isL (finSet n h) ⟩
  finSetL n h hσ = defSet→isL σ oσ (finSet n h)
    ∣ finDisj n g , (defSet≡ n g ∙ cong (finSet n) (funExt qg)) ∣♯
    where
    g : Fin n → ⟪ Lset σ ⟫
    g i = ∈-asFiber (hσ i) .fst
    qg : (i : Fin n) → ⟪ Lset σ ⟫↪ (g i) ≡ h i
    qg i = ∈-asFiber (hσ i) .snd
```

</div>
</details>

```agda
isL-directed : (x y : V♯) → ⟨ isL x ⟩ → ⟨ isL y ⟩
             → ∥ Σ[ σ ∶ V♯ ] (IsOrd σ × ((x ∈ᵗ Lset σ) × (y ∈ᵗ Lset σ))) ∥♯[ ℓ ]
isL-directed x y px py =
  rec♯ ∥ Bound ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
    (λ p → rec♯ ∥ Bound ∥♯ₚ[ ℓ ] (isNull∥∥♯ _) (go p) py) px
  where
  Bound : Type (ℓ-suc ℓ)
  Bound = Σ[ σ ∶ V♯ ] (IsOrd σ × ((x ∈ᵗ Lset σ) × (y ∈ᵗ Lset σ)))
  go : Σ[ α ∶ V♯ ] (IsOrd α × (x ∈ᵗ Lset α))
     → Σ[ β ∶ V♯ ] (IsOrd β × (y ∈ᵗ Lset β)) → ∥ Bound ∥♯[ ℓ ]
  go (α , (oα , x∈Lα)) (β , (oβ , y∈Lβ)) =
    ∣ bnd .fst , (bnd .snd .fst , ( Lset-mono (bnd .snd .snd .fst) x∈Lα
                                  , Lset-mono (bnd .snd .snd .snd) y∈Lβ )) ∣♯
    where bnd = bound2 α β oα oβ
```

```agda
extensionalL : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b
extensionalL {a} {b} h =
  ↾-reflects {𝒮 = 𝒮ᵥ} {M = isL} (extensionalV {a = a .fst} {b = b .fst} vwise)
  where
  vwise : (v : V♯) → (v ∈ a .fst) ≡ (v ∈ b .fst)
  vwise v = hProp♯≡ fwd bwd
    where
    fwd : ⟨ v ∈ a .fst ⟩♯ → ⟨ v ∈ b .fst ⟩♯
    fwd v∈a = subst ⟨_⟩♯ (h (v , isL-trans v∈a (a .snd))) v∈a
    bwd : ⟨ v ∈ b .fst ⟩♯ → ⟨ v ∈ a .fst ⟩♯
    bwd v∈b = subst ⟨_⟩♯ (sym (h (v , isL-trans v∈b (b .snd)))) v∈b

private module WL = Sheafified LT._∈ᵗ_ ℓ

foundationL : WL.WellFounded♯
foundationL (v , p) = ∈-induction Z nullZ step v p
  where
  Z : V♯ → hProp (ℓ-suc ℓ)
  Z u = ((q : ⟨ isL u ⟩) → WL.Acc♯ (u , q)) , isPropΠ λ _ → WL.isPropAcc♯
  nullZ : (u : V♯) → isNull ℓ (Z u)
  nullZ u P d f q = WL.isNullAcc♯ (u , q) P d λ p → f p q
  step : (u : V♯) → ((y : V♯) → y ∈ᵗ u → ⟨ Z y ⟩) → ⟨ Z u ⟩
  step u IH q = WL.acc (λ yr y∈ → IH (yr .fst) y∈ (yr .snd))
```

```agda
uniqueL : (Q : S → Ω♯ ℓ) → SetOf Q → isContr (SetOf Q)
uniqueL = setOf-unique extensionalL

private
  isPropSetOf : (Q : S → Ω♯ ℓ) → isProp (SetOf Q)
  isPropSetOf Q u v = uniqueL Q u .snd v

  nullSetOf : (Q : S → Ω♯ ℓ) → isNull ℓ (SetOf Q , isPropSetOf Q)
  nullSetOf Q P d f = (v , q) , spec
    where
    g : ⟨ P ⟩ → V♯
    g p = f p .fst .fst
    v : V♯
    v = glueSheaf isSheafV♯ P d g
    vp : (p : ⟨ P ⟩) → v ≡ g p
    vp = glueSheaf-β isSheafV♯ P d g
    q : ⟨ isL v ⟩
    q = nullIsL v P d λ p → subst (λ w → ⟨ isL w ⟩) (sym (vp p)) (f p .fst .snd)
    spec : (x : S) → (x .fst ∈ v) ≡ Q x
    spec x = sepHProp♯ P d (x .fst ∈ v) (Q x) λ p →
      cong (λ w → x .fst ∈ w) (vp p) ∙ f p .snd x

mere→uniqueL : (Q : S → Ω♯ ℓ) → ∥ SetOf Q ∥♯[ ℓ ] → isContr (SetOf Q)
mere→uniqueL Q t = uniqueL Q (rec♯ (SetOf Q , isPropSetOf Q) (nullSetOf Q) (λ s → s) t)

realizeL : (Q : S → Ω♯ ℓ) (b : S)
         → ((x : S) → x LT.∈ᵗ b → ⟨ Q x ⟩♯) → ((x : S) → ⟨ Q x ⟩♯ → x LT.∈ᵗ b)
         → isContr (SetOf Q)
realizeL Q b to from = uniqueL Q (b , λ x → hProp♯≡ (to x) (from x))
```

```agda
∅∈𝒟ₒ : (σ : V♯) → ∅ ∈ᵗ 𝒟ₒ (Lset σ)
∅∈𝒟ₒ σ = 𝒟ₒ-intro (Lset σ) ∅ ∣ ⊥̇ , defSet⊥≡∅ ∣♯
  where
  module DefC = DefOf (Lset σ)
  defSet⊥≡∅ : DefC.defSet ⊥̇ ≡ ∅
  defSet⊥≡∅ = extensionality (DefC.defSet ⊥̇) ∅ sub₁ sub₂
    where
    sub₁ : (y : V♯) → y ∈ᵗ DefC.defSet ⊥̇ → y ∈ᵗ ∅
    sub₁ y = sett-out ((y ∈ ∅) .fst) ((y ∈ ∅) .snd) λ t q →
      ⊥*-rec (DefC.sat→ ⊥̇ (t .fst) (t .snd))
    sub₂ : (y : V♯) → y ∈ᵗ ∅ → y ∈ᵗ DefC.defSet ⊥̇
    sub₂ y y∈ = ⊥₀-rec (∅-empty y y∈)

∅∈L : ⟨ isL ∅ ⟩
∅∈L = 𝒟ₒ→isL ∅ ∅-ord ∅ (∅∈𝒟ₒ ∅)

∅ʟ : S
∅ʟ = ∅ , ∅∈L

hasEmptyL : isContr (SetOf (λ _ → ⊥̃))
hasEmptyL = realizeL _ ∅ʟ (λ x m → ⊥₀-rec (∅-empty (x .fst) m)) λ x ()
```

```agda
private
  pair-singleton : (a : V♯) → ⁅ a , a ⁆ ≡ ⁅ a ⁆s
  pair-singleton a = extensionality ⁅ a , a ⁆ ⁅ a ⁆s sub₁ sub₂
    where
    sub₁ : (z : V♯) → z ∈ᵗ ⁅ a , a ⁆ → z ∈ᵗ ⁅ a ⁆s
    sub₁ z h = rec♯ ((z ∈ ⁅ a ⁆s) .fst) ((z ∈ ⁅ a ⁆s) .snd)
      (⊎-rec singl← singl←) (pair→ h)
    sub₂ : (z : V♯) → z ∈ᵗ ⁅ a ⁆s → z ∈ᵗ ⁅ a , a ⁆
    sub₂ z h = pair← ∣ inl (singl→ h) ∣♯

pair∈𝒟ₒ : (σ x y : V♯) → x ∈ᵗ Lset σ → y ∈ᵗ Lset σ
        → ⁅ x , y ⁆ ∈ᵗ 𝒟ₒ (Lset σ)
pair∈𝒟ₒ σ x y x∈ y∈ = 𝒟ₒ-intro (Lset σ) ⁅ x , y ⁆ ∣ φ , defSet≡ ∣♯
  where
  module DefC = DefOf (Lset σ)
  mₓ : ⟪ Lset σ ⟫
  mₓ = ∈-asFiber x∈ .fst
  qₓ : ⟪ Lset σ ⟫↪ mₓ ≡ x
  qₓ = ∈-asFiber x∈ .snd
  mᵧ : ⟪ Lset σ ⟫
  mᵧ = ∈-asFiber y∈ .fst
  qᵧ : ⟪ Lset σ ⟫↪ mᵧ ≡ y
  qᵧ = ∈-asFiber y∈ .snd

  φ : Formula ⟪ Lset σ ⟫ 1
  φ = (var zero ≐ con mₓ) ∨̇ (var zero ≐ con mᵧ)

  P : V♯
  P = ⁅ ⟪ Lset σ ⟫↪ mₓ , ⟪ Lset σ ⟫↪ mᵧ ⁆
  D : V♯
  D = DefC.defSet φ

  defSet≡ : DefC.defSet φ ≡ ⁅ x , y ⁆
  defSet≡ = extensionality D P sub₁ sub₂ ∙ cong₂ ⁅_,_⁆ qₓ qᵧ
    where
    sub₁ : (w : V♯) → w ∈ᵗ D → w ∈ᵗ P
    sub₁ w = sett-out ((w ∈ P) .fst) ((w ∈ P) .snd) λ t q →
      subst (_∈ᵗ P) q (pair← (DefC.sat→ φ (t .fst) (t .snd)))

    memOf : (w : V♯) (mᵢ : ⟪ Lset σ ⟫) → ⟨ (DefC.ι mᵢ ∷ []) DefC.⊨ᵐ φ ⟩♯
          → w ≡ ⟪ Lset σ ⟫↪ mᵢ → w ∈ᵗ D
    memOf w mᵢ sat p = subst (_∈ᵗ D) (sym p) ∣ (mᵢ , DefC.sat← φ mᵢ sat) , refl ∣♯

    sub₂ : (w : V♯) → w ∈ᵗ P → w ∈ᵗ D
    sub₂ w w∈ = rec♯ ((w ∈ D) .fst) ((w ∈ D) .snd)
      (⊎-rec (λ p → memOf w mₓ ∣ inl refl ∣♯ p)
             (λ p → memOf w mᵧ ∣ inr refl ∣♯ p))
      (pair→ w∈)

pair∈Lset-suc : (σ x y : V♯) → x ∈ᵗ Lset σ → y ∈ᵗ Lset σ
              → ⁅ x , y ⁆ ∈ᵗ Lset (sucV σ)
pair∈Lset-suc σ x y x∈ y∈ =
  subst (λ w → ⁅ x , y ⁆ ∈ᵗ w) (sym (Lset-suc σ)) (pair∈𝒟ₒ σ x y x∈ y∈)

sgl∈Lset-suc : (σ x : V♯) → x ∈ᵗ Lset σ → ⁅ x ⁆s ∈ᵗ Lset (sucV σ)
sgl∈Lset-suc σ x x∈ = subst (λ w → w ∈ᵗ Lset (sucV σ)) (pair-singleton x)
  (pair∈Lset-suc σ x x x∈ x∈)

pr∈Lset-suc : (σ x y : V♯) → x ∈ᵗ Lset σ → y ∈ᵗ Lset σ
            → pr x y ∈ᵗ Lset (sucV (sucV σ))
pr∈Lset-suc σ x y x∈ y∈ = pair∈Lset-suc (sucV σ) ⁅ x ⁆s ⁅ x , y ⁆
  (sgl∈Lset-suc σ x x∈) (pair∈Lset-suc σ x y x∈ y∈)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PairOf (a b : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Q : S → Ω♯ ℓ
  Q x = (x ≈ˢ a) ∨̃ (x ≈ˢ b)

  mkPair : (σ : V♯) → IsOrd σ → a .fst ∈ᵗ Lset σ → b .fst ∈ᵗ Lset σ
         → SetOf Q
  mkPair σ oσ fa∈ fb∈ = pairElt , (λ z → hProp♯≡ pair→ pair←)
    where
    pairElt : S
    pairElt = ⁅ a .fst , b .fst ⁆
            , 𝒟ₒ→isL σ oσ ⁅ a .fst , b .fst ⁆ (pair∈𝒟ₒ σ (a .fst) (b .fst) fa∈ fb∈)

  build : ∥ SetOf Q ∥♯[ ℓ ]
  build = rec♯ ∥ SetOf Q ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
    (λ t → ∣ mkPair (t .fst) (t .snd .fst) (t .snd .snd .fst) (t .snd .snd .snd) ∣♯)
    (isL-directed (a .fst) (b .fst) (a .snd) (b .snd))
```

</div>
</details>

```agda
hasPairL : (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) ∨̃ (x ≈ˢ b)))
hasPairL a b = mere→uniqueL (PairOf.Q a b) (PairOf.build a b)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module UnionOf (a : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Q : S → Ω♯ ℓ
  Q x = ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)

  mkUnion : (σ : V♯) → IsOrd σ → a .fst ∈ᵗ Lset σ → SetOf Q
  mkUnion σ oσ fa∈ = unionElt , spec
    where
    module DefA = DefOf (Lset σ)
    mₐ : ⟪ Lset σ ⟫
    mₐ = ∈-asFiber fa∈ .fst
    qₐ : ⟪ Lset σ ⟫↪ mₐ ≡ a .fst
    qₐ = ∈-asFiber fa∈ .snd

    φ : Formula ⟪ Lset σ ⟫ 1
    φ = ∃̇∈ (con mₐ) (var (suc zero) ∈̇ var zero)

    D : V♯
    D = DefA.defSet φ

    defSet≡ : D ≡ ⋃ (a .fst)
    defSet≡ = extensionality D (⋃ (a .fst)) sub₁ sub₂
      where
      sub₁ : (y : V♯) → y ∈ᵗ D → y ∈ᵗ ⋃ (a .fst)
      sub₁ y = sett-out ((y ∈ ⋃ (a .fst)) .fst) ((y ∈ ⋃ (a .fst)) .snd) λ t q →
        subst (_∈ᵗ ⋃ (a .fst)) q
          (rec♯ ((⟪ Lset σ ⟫↪ (t .fst) ∈ ⋃ (a .fst)) .fst)
                ((⟪ Lset σ ⟫↪ (t .fst) ∈ ⋃ (a .fst)) .snd)
            (λ u → ⋃← ∣ u .fst .fst
                      , ( subst (λ w → u .fst .fst ∈ᵗ w) qₐ (u .snd .fst)
                        , u .snd .snd ) ∣♯)
            (DefA.sat→ φ (t .fst) (t .snd)))

      member : (y v : V♯) → v ∈ᵗ a .fst → y ∈ᵗ v → y ∈ᵗ D
      member y v v∈fa y∈v = subst (_∈ᵗ D) q' ∣ (m' , s) , refl ∣♯
        where
        v∈A : v ∈ᵗ Lset σ
        v∈A = Lset-trans σ v∈fa fa∈
        y∈A : y ∈ᵗ Lset σ
        y∈A = Lset-trans σ y∈v v∈A
        m' : ⟪ Lset σ ⟫
        m' = ∈-asFiber y∈A .fst
        q' : ⟪ Lset σ ⟫↪ m' ≡ y
        q' = ∈-asFiber y∈A .snd
        sat : ⟨ (DefA.ι m' ∷ []) DefA.⊨ᵐ φ ⟩♯
        sat = ∣ (v , v∈A)
              , ( subst (λ w → v ∈ᵗ w) (sym qₐ) v∈fa
                , subst (λ w → w ∈ᵗ v) (sym q') y∈v ) ∣♯
        s : ⟨ DefA.smallSat φ m' ⟩
        s = DefA.sat← φ m' sat

      sub₂ : (y : V♯) → y ∈ᵗ ⋃ (a .fst) → y ∈ᵗ D
      sub₂ y y∈ = rec♯ ((y ∈ D) .fst) ((y ∈ D) .snd)
        (λ u → member y (u .fst) (u .snd .fst) (u .snd .snd)) (⋃→ y∈)

    union∈𝒟ₒ : ⋃ (a .fst) ∈ᵗ 𝒟ₒ (Lset σ)
    union∈𝒟ₒ = 𝒟ₒ-intro (Lset σ) (⋃ (a .fst)) ∣ φ , defSet≡ ∣♯

    unionElt : S
    unionElt = ⋃ (a .fst) , 𝒟ₒ→isL σ oσ (⋃ (a .fst)) union∈𝒟ₒ

    spec : (z : S) → (z ∈ˢ unionElt) ≡ Q z
    spec z = hProp♯≡ fwd bwd
      where
      fwd : ⟨ z ∈ˢ unionElt ⟩♯ → ⟨ Q z ⟩♯
      fwd t = map♯ (λ u → (u .fst , isL-trans {x = a .fst} {y = u .fst} (u .snd .fst) (a .snd))
                         , (u .snd .fst , u .snd .snd)) (⋃→ t)
      bwd : ⟨ Q z ⟩♯ → ⟨ z ∈ˢ unionElt ⟩♯
      bwd t = ⋃← (map♯ (λ u → u .fst .fst , u .snd) t)

  build : ∥ SetOf Q ∥♯[ ℓ ]
  build = rec♯ ∥ SetOf Q ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
    (λ t → ∣ mkUnion (t .fst) (t .snd .fst) (t .snd .snd) ∣♯) (a .snd)
```

</div>
</details>

```agda
hasUnionL : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)))
hasUnionL a = mere→uniqueL (UnionOf.Q a) (UnionOf.build a)
```
