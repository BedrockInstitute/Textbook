```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Collapsing a transitive well-founded relation
<!--zh-->
# 传递良基关系的塌缩
<!--ja-->
# 推移的な整礎関係の崩壊
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter forms the Mostowski collapse of a small type with a well-founded transitive relation. The function `col`{.Agda}, defined by recursion on the relation, sends each point to the set of the collapse values of its predecessors; the chapter shows that membership between collapse values is exactly the relation (`col-in`{.Agda}, `col-out`{.Agda}) and that every collapse value is an ordinal (`col-ord`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章对带有良基传递关系的小类型构造 Mostowski 塌缩。函数 `col`{.Agda} 沿该关系递归地定义，把每个点送到其各前驱的塌缩值所构成的集合；本章证明塌缩值之间的成员关系恰好就是该关系 (`col-in`{.Agda}、`col-out`{.Agda})，并证明每个塌缩值都是序数 (`col-ord`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、整礎で推移的な関係をもつ小さい型に対して Mostowski 崩壊を構成する。関数 `col`{.Agda} はその関係に沿った再帰で定義され、各点をその前者たちの崩壊値の集合に送る。崩壊値の間の帰属関係がちょうどその関係であること (`col-in`{.Agda}、`col-out`{.Agda}) と、すべての崩壊値が順序数であること (`col-ord`{.Agda}) を示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Mostowski {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_]; ∣_∣♯; rec♯; map♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import Base.SheafAccessibility using ( module Sheafified )
open import V.Hierarchy {ℓ} using ( V♯; sett; trunc; 𝒮ᵥ; isSheafV♯ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r)
  using ( IsOrd; IsOrdₚ; nullIsOrd; isTransV; isTransVₚ; nullIsTransV )
```

```agda
open ZFStructure 𝒮ᵥ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Mostowski (A : Type ℓ) (_≺_ : A → A → Type ℓ)
                 (wf : Sheafified.WellFounded♯ _≺_ ℓ)
                 (≺-trans : {x y z : A} → x ≺ y → y ≺ z → x ≺ z) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private module W = Sheafified _≺_ ℓ

  colStep : (p : A) → (∀ r → r ≺ p → S) → S
  colStep p rec = sett (Σ[ r ∶ A ] (r ≺ p)) (λ z → rec (z .fst) (z .snd))

  private module R = W.Rec (λ _ → trunc) (λ _ → isSheafV♯) colStep

  opaque
    col : A → S
    col p = R.rec (wf p)

    col-eq : (p : A) → col p ≡ sett (Σ[ r ∶ A ] (r ≺ p)) (λ z → col (z .fst))
    col-eq p = W.RecLaw.rec-eq (λ _ → trunc) (λ _ → isSheafV♯) colStep (wf p)
      ∙ cong (sett (Σ[ r ∶ A ] (r ≺ p))) (funExt λ z →
          cong (R.rec {z .fst}) (W.isPropAcc♯ (W.access (wf p) (z .fst) (z .snd)) (wf (z .fst))))

  col-in : (p r : A) → r ≺ p → col r ∈ᵗ col p
  col-in p r rp = subst (col r ∈ᵗ_) (sym (col-eq p)) ∣ (r , rp) , refl ∣♯

  col-out : (p : A) (b : S) → b ∈ᵗ col p
          → ∥ Σ[ r ∶ A ] ((r ≺ p) × (col r ≡ b)) ∥♯[ ℓ ]
  col-out p b b∈ =
    map♯ (λ z → (z .fst) .fst , (z .fst) .snd , z .snd)
      (subst (b ∈ᵗ_) (col-eq p) b∈)

  col-ord : (p : A) → IsOrd (col p)
  col-ord = W.induction wf (λ p → IsOrdₚ (col p)) (λ p → nullIsOrd (col p)) ih
    where
    ih : (p : A) → (∀ r → r ≺ p → IsOrd (col r)) → IsOrd (col p)
    ih p rec = tr , mem
      where
      mem : (x : S) → x ∈ᵗ col p → isTransV x
      mem x x∈ = rec♯ (isTransVₚ x) (nullIsTransV x)
        (λ z → subst isTransV ((z .snd) .snd) (rec (z .fst) ((z .snd) .fst) .fst))
        (col-out p x x∈)
      tr : isTransV (col p)
      tr {x} {y} y∈x x∈col = rec♯ ((y ∈ˢ col p) .fst) ((y ∈ˢ col p) .snd) outer (col-out p x x∈col)
        where
        outer : Σ[ r ∶ A ] ((r ≺ p) × (col r ≡ x)) → y ∈ᵗ col p
        outer (r , rp , e) =
          rec♯ ((y ∈ˢ col p) .fst) ((y ∈ˢ col p) .snd) inner
            (col-out r y (subst (y ∈ᵗ_) (sym e) y∈x))
          where
          inner : Σ[ s ∶ A ] ((s ≺ r) × (col s ≡ y)) → y ∈ᵗ col p
          inner (s , sr , e2) = subst (_∈ᵗ col p) e2 (col-in p s (≺-trans sr rp))
```

</div>
</details>

