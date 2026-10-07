```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The first stage meeting a set
<!--zh-->
# 首次与集合相交的层
<!--ja-->
# 集合と交わる最初の段階
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

<!--en-->
This chapter shows that the least stage at which a property of ordinals holds is a successor with a unique predecessor, provided that an ordinal below it at whose successor the property holds is known to exist as a sheaf existential (`predOf`{.Agda}), and it gives every constructible set a bounding ordinal whose stage contains the set, its members and their members (`stageBound`{.Agda}). Together these make the stage at which a set is born a definite object and place a whole family of candidates in one common stage. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明：若在层化存在量化的意义下存在一个低于最小层的序数，使序数性质在其后继处成立，则使该性质成立的最小层是后继，且其前一层唯一 (`predOf`{.Agda})；本章还为每个可构造集合给出一个上界序数，其层包含该集合、它的元素以及元素的元素 (`stageBound`{.Agda})。二者合起来，使集合的诞生层成为确定的对象，并使一整族候选者落在同一个层中。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、序数の性質が成り立つ最小の段階について、それより小さい順序数でその後者において性質が成り立つものが層化存在量化の意味で存在するならば、その段階は後者であり、前の段階は一意であることを示す (`predOf`{.Agda})。また、各構成可能集合に対し、その段階がこの集合、その要素、要素の要素を含む上界順序数を与える (`stageBound`{.Agda})。この二つにより、集合が誕生する段階は確定した対象となり、候補の族全体が一つの共通の段階に収まる。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.FirstIntersectionStage {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( isNull; null∧; Ω♯; ⟨_⟩♯; ∥_∥♯[_]; rec♯; map♯ )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; sep; trunc; 𝒮ᵥ; isSheafV♯; ∈-irrefl )
open import V.Constructions {ℓ} Ωr using ( sucV; ∈sucV→; self∈sucV; ω )
open import L.Constructible {ℓ} Ωr
  using ( IsOrd; IsOrdₚ; isPropIsOrd; nullIsOrd; isL; Lset; Lset-trans; Lset-out; Lset-mono )
open import L.Ordinal {ℓ} Ωr using ( mem-ord; suc-ord; bound2; ω-ord )
open import L.Ordinal.Stages {ℓ} Ωr using ( suc∈or≡ )
open import L.Stage {ℓ} Ωr using ( isLeastOrd; stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ωr using ( Lset-suc )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Classical (ΩResizing→Resizing Ωr) using ( extract )
```

```agda
IsPredOf : S → S → Type (ℓ-suc ℓ)
IsPredOf σ δ = IsOrd δ × (sucV δ ≡ σ)

private
  cycle₂ : (a b : S) → IsOrd a → a ∈ᵗ b → b ∈ᵗ a → ⊥₀
  cycle₂ a b orda a∈b b∈a = ∈-irrefl a (orda .fst a∈b b∈a)

  mem-branch : (δ δ' : S) → IsOrd δ → δ' ∈ᵗ sucV δ → δ ∈ᵗ δ' → δ ≡ δ'
  mem-branch δ δ' ordδ δ'∈sδ δ∈δ' = rec♯ ((δ ≡ δ') , trunc δ δ') (λ P d f → sep P d δ δ' f)
    (⊎-rec (λ δ'∈δ → ⊥₀-rec (cycle₂ δ δ' ordδ δ∈δ' δ'∈δ)) (λ δ'≡δ → sym δ'≡δ))
    (∈sucV→ δ'∈sδ)

ord-suc-inj : (δ δ' : S) → IsOrd δ → sucV δ ≡ sucV δ' → δ ≡ δ'
ord-suc-inj δ δ' ordδ e = rec♯ ((δ ≡ δ') , trunc δ δ') (λ P d f → sep P d δ δ' f)
  (⊎-rec (mem-branch δ δ' ordδ δ'∈sδ) (λ δ≡δ' → δ≡δ'))
  (∈sucV→ δ∈sδ')
  where
  δ∈sδ' : δ ∈ᵗ sucV δ'
  δ∈sδ' = subst (δ ∈ᵗ_) e (self∈sucV δ)
  δ'∈sδ : δ' ∈ᵗ sucV δ
  δ'∈sδ = subst (δ' ∈ᵗ_) (sym e) (self∈sucV δ')

IsPredOfₚ : S → S → hProp (ℓ-suc ℓ)
IsPredOfₚ σ δ = IsPredOf σ δ , isProp× (isPropIsOrd δ) (trunc (sucV δ) σ)

nullIsPredOf : (σ δ : S) → isNull ℓ (IsPredOfₚ σ δ)
nullIsPredOf σ δ = null∧ ℓ (IsOrdₚ δ) ((sucV δ ≡ σ) , trunc (sucV δ) σ) (nullIsOrd δ)
  (λ P d f → sep P d (sucV δ) σ f)

isPropPredOf : (σ : S) → isProp (Σ[ δ ∶ S ] IsPredOf σ δ)
isPropPredOf σ (δ , (ordδ , e)) (δ' , (ordδ' , e')) =
  Σ≡Prop (λ d → IsPredOfₚ σ d .snd) (ord-suc-inj δ δ' ordδ (e ∙ sym e'))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (P : S → Ω♯ ℓ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Carved : S → Type (ℓ-suc ℓ)
  Carved σ = Σ[ δ ∶ S ] ((δ ∈ᵗ σ) × ⟨ P (sucV δ) ⟩♯)

  private
    atCarve : (σ : S) → IsOrd σ → isLeastOrd P σ → Carved σ → Σ[ δ ∶ S ] IsPredOf σ δ
    atCarve σ ordσ least (δ , (δ∈σ , m)) = δ , (ordδ , suc≡σ)
      where
      ordδ : IsOrd δ
      ordδ = mem-ord {A = σ} ordσ δ δ∈σ
      suc≡σ : sucV δ ≡ σ
      suc≡σ = rec♯ ((sucV δ ≡ σ) , trunc (sucV δ) σ) (λ P d f → sep P d (sucV δ) σ f)
        (⊎-rec (λ s∈σ → ⊥₀-rec (least (sucV δ) (suc-ord ordδ) m s∈σ)) (λ e → e))
        (suc∈or≡ δ σ ordδ ordσ δ∈σ)

  predOf : (σ : S) → IsOrd σ → isLeastOrd P σ → ∥ Carved σ ∥♯[ ℓ ] → Σ[ δ ∶ S ] IsPredOf σ δ
  predOf σ ordσ least t = extract isSheafV♯ (IsPredOfₚ σ) (nullIsPredOf σ)
    (λ δ δ' p p' → cong (λ u → u .fst) (isPropPredOf σ (δ , p) (δ' , p')))
    (map♯ (atCarve σ ordσ least) t)

  carveAt : (σ z : S) → z ∈ᵗ Lset σ
          → ((δ : S) → z ∈ᵗ Lset (sucV δ) → ⟨ P (sucV δ) ⟩♯)
          → ∥ Carved σ ∥♯[ ℓ ]
  carveAt σ z z∈Lσ k = map♯
    (λ t → t .fst , (t .snd .fst , k (t .fst) (subst (z ∈ᵗ_) (sym (Lset-suc (t .fst))) (t .snd .snd))))
    (Lset-out σ z z∈Lσ)
```

</div>
</details>

```agda
stage-below : (a : S) (p : ⟨ isL a ⟩) (x : S) → x ∈ᵗ a → x ∈ᵗ Lset (stage a p)
stage-below a p x x∈a = Lset-trans (stage a p) x∈a (stage-mem a p)

stage-below₂ : (a : S) (p : ⟨ isL a ⟩) (x y : S) → y ∈ᵗ x → x ∈ᵗ a → y ∈ᵗ Lset (stage a p)
stage-below₂ a p x y y∈x x∈a = Lset-trans (stage a p) y∈x (stage-below a p x x∈a)

stageBound : (a : S) (p : ⟨ isL a ⟩) → Σ[ β ∶ S ] (IsOrd β × (ω ∈ᵗ β) × (stage a p ∈ᵗ β))
stageBound a p = bound2 ω (stage a p) ω-ord (stage-ord a p)

bound-below₂ : (a : S) (p : ⟨ isL a ⟩) (x y : S) → y ∈ᵗ x → x ∈ᵗ a
             → y ∈ᵗ Lset (stageBound a p .fst)
bound-below₂ a p x y y∈x x∈a =
  Lset-mono (stageBound a p .snd .snd .snd) (stage-below₂ a p x y y∈x x∈a)
```
