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
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Mostowski {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_]; ∣_∣♯; rec♯; map♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import Base.SheafAccessibility using ( module Sheafified )
open import V.Hierarchy {ℓ} using ( V♯; sett; trunc; 𝒮ᵥ; isSheafV♯ )
open import L.Constructible {ℓ} Ωr
  using ( IsOrd; IsOrdₚ; nullIsOrd; isTransV; isTransVₚ; nullIsTransV )
open ZFStructure 𝒮ᵥ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
module Mostowski (A : Type ℓ) (_≺_ : A → A → Type ℓ)
                 (wf : Sheafified.WellFounded♯ _≺_ ℓ)
                 (≺-trans : {x y z : A} → x ≺ y → y ≺ z → x ≺ z) where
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
